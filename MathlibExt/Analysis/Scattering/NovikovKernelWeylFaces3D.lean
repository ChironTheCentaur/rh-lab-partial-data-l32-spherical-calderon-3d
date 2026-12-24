/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D
public import MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum

/-!
# Free-wave (Weyl) expansion of the Novikov kernel across the six faces of a cube (NB-2b)

Rung NB-2a (`NovikovKernelCutoff3D`) represents the Novikov kernel `q = G_ζ - Φ_k` against a test
function `ψ` through its values on a shell only:
`∫ q ψ = ∫ q(y) · cutoffSource k χ ψ y dy`, where
`cutoffSource k χ ψ y = ∫ (2 ∇χ(y) · ∇ψ(x) + Δχ(y) ψ(x)) Φ_k(y - x) dx`.

Here `Φ_k(y - x)` is expanded in free plane waves in `x` (the Weyl / angular-spectrum formula of
`HelmholtzVolumeAngularSpectrum`), face by face of a cube `[-a, a]³` around `supp ψ ⊆ B̄(0, R)`,
`R < a`. On each face one coordinate of `y` exceeds `R + (a - R)` in absolute value, so after the
isometry `σ` of `ℝ³` that moves that coordinate to `+e₃`, the separation
`σy₃ - σx₃ ≥ a - R > 0` makes the Weyl integral absolutely convergent.

## Main results

* `integral_mul_helmholtzGreen3D_eq_weyl`: for any linear isometry `σ` and `g ∈ L¹` vanishing off
  `B̄(0, R)`, with `(σ y)₃ ≥ R + d`, `d > 0`:
  `∫ g(x) Φ_k(y - x) dx = ∫_{ℝ²} weylOut k σ y ξ · faceSpectral k σ g ξ dξ`.
* `faceSpectral_eq`: `faceSpectral k σ g ξ = ∫ g(x) e^{-2πi⟨ξ, (σx)'⟩} e^{(σx)₃ t(ξ)} dx`, the
  pairing of `g` with a free Helmholtz plane wave in `x` (independent of `y`).
* `integrable_weylOut_mul_faceSpectral`: the `ξ` integrand is absolutely integrable.
* `integrable_cutoffWeylIntegrand`: the integrand of `cutoffSource_eq_weyl` is absolutely
  integrable.
* `cutoffSource_eq_weyl`: the shell source as one Weyl integral, linear in the `x`-pairings of `ψ`
  and `∇ψ` with `y`-dependent coefficients `∇χ(y)`, `Δχ(y)`.
* `faceIso`, `facePiece`: six isometries and a measurable partition of the complement of the open
  cube `(-a, a)³` (`iUnion_facePiece`, `pairwise_disjoint_facePiece`).
* `cutoff_representation_faces_of_free`, `novikovKernel_cutoff_representation_faces`:
  `∫ q ψ = Σ_{i < 6} ∫_{facePiece a i} q(y) ∫_{ℝ²} weylOut k σᵢ y ξ ·
      (2 Σ_j ∂_jχ(y) · faceSpectral k σᵢ (∂_jψ) ξ + Δχ(y) · faceSpectral k σᵢ ψ ξ) dξ dy`.

The density in `ξ` of the `x`-pairings is independent of `q` (hence of the contrast `η`); only the
outgoing factor `weylOut` and the cutoff coefficients depend on `y`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D

open MeasureTheory Filter Topology Set _root_.Complex
open scoped Laplacian Convolution RealInnerProductSpace

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.YukawaAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D
open MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D
open MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D

/-! ### Section 1: the Weyl expansion through an isometry -/

section Weyl

/-- The outgoing kernel only sees the norm: `Φ_k(σ z) = Φ_k(z)` for a linear isometry `σ`. -/
theorem helmholtzGreen3D_isometry (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) (z : R3) :
    helmholtzGreen3D k (σ z) = helmholtzGreen3D k z := by
  simp only [helmholtzGreen3D, LinearIsometryEquiv.norm_map]

theorem apply_two_le_norm (x : R3) : x 2 ≤ ‖x‖ :=
  (le_abs_self _).trans (by simpa using PiLp.norm_apply_le x 2)

theorem abs_apply_le_norm (x : R3) (j : Fin 3) : |x j| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x j

/-- The outgoing `y`-factor of the face expansion:
`e^{2πi⟨ξ, (σy)'⟩} e^{-(σy)₃ t(ξ)} / (2 t(ξ))`. -/
def weylOut (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) (y : R3) (ξ : R2) : ℂ :=
  Complex.exp (((2 * Real.pi * ⟪ξ, horiz (σ y)⟫ : ℝ) : ℂ) * I) *
    (Complex.exp (-((σ y 2 : ℝ) : ℂ) * rate0 k ξ) / (2 * rate0 k ξ))

/-- The `x`-pairing of the face expansion: the spectral factor of `g ∘ σ⁻¹`. -/
def faceSpectral (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) (g : R3 → ℂ) (ξ : R2) : ℂ :=
  spectralFactor k (fun x => g (σ.symm x)) ξ

/-- `faceSpectral k σ g ξ = ∫ g(x) e^{-2πi⟨ξ, (σx)'⟩} e^{(σx)₃ t(ξ)} dx`: `g` paired with a free
plane wave in `x`. -/
theorem faceSpectral_eq (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) (g : R3 → ℂ) (ξ : R2) :
    faceSpectral k σ g ξ = ∫ x : R3, g x *
      Complex.exp (-(((2 * Real.pi * ⟪ξ, horiz (σ x)⟫ : ℝ) : ℂ) * I)) *
        Complex.exp (((σ x 2 : ℝ) : ℂ) * rate0 k ξ) := by
  rw [faceSpectral, spectralFactor]
  have hmp : MeasurePreserving σ volume volume := σ.measurePreserving
  rw [← hmp.integral_comp σ.toHomeomorph.measurableEmbedding]
  simp only [LinearIsometryEquiv.symm_apply_apply]

/-- **Weyl expansion through an isometry.** For `k > 0`, a linear isometry `σ`, `g ∈ L¹(ℝ³)`
vanishing off `B̄(0, R)` and `(σ y)₃ ≥ R + d`, `d > 0`:
`∫ g(x) Φ_k(y - x) dx = ∫_{ℝ²} weylOut k σ y ξ · faceSpectral k σ g ξ dξ`. -/
theorem integral_mul_helmholtzGreen3D_eq_weyl {k : ℝ} (hk : 0 < k) (σ : R3 ≃ₗᵢ[ℝ] R3)
    {g : R3 → ℂ} (hg : Integrable g) {R d : ℝ} (hd : 0 < d)
    (hsupp : ∀ x : R3, R < ‖x‖ → g x = 0) {y : R3} (hy : R + d ≤ σ y 2) :
    ∫ x, g x * helmholtzGreen3D k (y - x) =
      ∫ ξ : R2, weylOut k σ y ξ * faceSpectral k σ g ξ := by
  have hmp : MeasurePreserving σ.symm volume volume := σ.symm.measurePreserving
  have h1 : ∫ x, g x * helmholtzGreen3D k (y - x) =
      ∫ x, helmholtzGreen3D k (σ y - x) * g (σ.symm x) := by
    rw [← hmp.integral_comp σ.symm.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [mul_comm, ← helmholtzGreen3D_isometry k σ (y - σ.symm x), map_sub,
      LinearIsometryEquiv.apply_symm_apply]
  have hgi : Integrable (fun x => g (σ.symm x)) :=
    (hmp.integrable_comp_emb σ.symm.toHomeomorph.measurableEmbedding).mpr hg
  have hs : ∀ x : R3, R < x 2 → g (σ.symm x) = 0 := fun x hx => by
    refine hsupp _ ?_
    rw [LinearIsometryEquiv.norm_map]
    exact hx.trans_le (apply_two_le_norm x)
  rw [h1, integral_helmholtzGreen3D_mul_eq hk hgi hd hs hy]
  rfl

/-- Exponential bookkeeping for the dominating function of the face expansion. -/
theorem helmholtzBoundRadial_mul_exp_le {k R d x₃ : ℝ} (hR : 0 ≤ R) (hd : 0 < d)
    (hx : R + d ≤ x₃) (r : ℝ) :
    helmholtzBoundRadial k x₃ r * Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)) ≤
      helmholtzBoundRadial k d r := by
  unfold helmholtzBoundRadial
  rw [div_mul_eq_mul_div, ← Real.exp_add]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [abs_of_nonneg (by linarith), abs_of_pos hd]
  have := Real.sqrt_nonneg (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)
  nlinarith

theorem norm_weylOut {k : ℝ} (σ : R3 ≃ₗᵢ[ℝ] R3) {y : R3} (hy : 0 ≤ σ y 2) (ξ : R2) :
    ‖weylOut k σ y ξ‖ = helmholtzBoundRadial k (σ y 2) ‖ξ‖ := by
  rw [weylOut, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← norm_angularSpectrum0,
    angularSpectrum0, abs_of_nonneg hy]

/-- The `ξ` integrand of the face expansion is absolutely integrable (`g` continuous, `R ≥ 0`). -/
theorem integrable_weylOut_mul_faceSpectral {k : ℝ} (hk : 0 < k) (σ : R3 ≃ₗᵢ[ℝ] R3)
    {g : R3 → ℂ} (hg : Integrable g) (hgc : Continuous g) {R d : ℝ} (hR : 0 ≤ R) (hd : 0 < d)
    (hsupp : ∀ x : R3, R < ‖x‖ → g x = 0) {y : R3} (hy : R + d ≤ σ y 2) :
    Integrable (fun ξ : R2 => weylOut k σ y ξ * faceSpectral k σ g ξ) := by
  have hmp : MeasurePreserving σ.symm volume volume := σ.symm.measurePreserving
  have hgi : Integrable (fun x => g (σ.symm x)) :=
    (hmp.integrable_comp_emb σ.symm.toHomeomorph.measurableEmbedding).mpr hg
  have hs : ∀ x : R3, R < x 2 → g (σ.symm x) = 0 := fun x hx => by
    refine hsupp _ ?_
    rw [LinearIsometryEquiv.norm_map]
    exact hx.trans_le (apply_two_le_norm x)
  have hmeasW : Measurable (fun ξ : R2 => weylOut k σ y ξ) := by
    unfold weylOut rate0; fun_prop
  have hmeasS : StronglyMeasurable (fun ξ : R2 => faceSpectral k σ g ξ) := by
    have hgm : Measurable (fun x : R3 => g (σ.symm x)) :=
      (hgc.comp σ.symm.continuous).measurable
    have hF : Measurable (Function.uncurry fun (ξ : R2) (x : R3) =>
        g (σ.symm x) * Complex.exp (-(((2 * Real.pi * ⟪ξ, horiz x⟫ : ℝ) : ℂ) * I)) *
          Complex.exp (((x 2 : ℝ) : ℂ) * rate0 k ξ)) := by
      have h2 : Measurable (fun p : R2 × R3 =>
          Complex.exp (-(((2 * Real.pi * ⟪p.1, horiz p.2⟫ : ℝ) : ℂ) * I)) *
            Complex.exp (((p.2 2 : ℝ) : ℂ) * rate0 k p.1)) := by
        unfold horiz rate0; fun_prop
      have := (hgm.comp measurable_snd).mul h2
      convert this using 1
      funext p
      simp only [Function.uncurry, Function.comp, Pi.mul_apply]
      ring
    exact hF.stronglyMeasurable.integral_prod_right
  refine Integrable.mono' ((integrable_helmholtzBound hk hd.ne').mul_const
    (∫ x, ‖g (σ.symm x)‖)) (hmeasW.aestronglyMeasurable.mul hmeasS.aestronglyMeasurable)
    (Eventually.of_forall fun ξ => ?_)
  rw [norm_mul, norm_weylOut σ (by linarith) ξ]
  calc helmholtzBoundRadial k (σ y 2) ‖ξ‖ * ‖faceSpectral k σ g ξ‖
      ≤ helmholtzBoundRadial k (σ y 2) ‖ξ‖ *
          (Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) *
            ∫ x, ‖g (σ.symm x)‖) :=
        mul_le_mul_of_nonneg_left (norm_spectralFactor_le k hgi hs ξ) (by
          unfold helmholtzBoundRadial; positivity)
    _ = (helmholtzBoundRadial k (σ y 2) ‖ξ‖ *
          Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) *
            ∫ x, ‖g (σ.symm x)‖ := by ring
    _ ≤ helmholtzBoundRadial k d ‖ξ‖ * ∫ x, ‖g (σ.symm x)‖ :=
        mul_le_mul_of_nonneg_right (helmholtzBoundRadial_mul_exp_le hR hd hy _)
          (integral_nonneg fun _ => norm_nonneg _)

end Weyl

/-! ### Section 2: the shell source on one face -/

section Face

theorem continuous_horiz : Continuous horiz := by
  unfold horiz; fun_prop

/-- The integrand of a spectral factor of a continuous compactly supported function is
integrable. -/
theorem integrable_spectralIntegrand (k : ℝ) {f : R3 → ℂ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (ξ : R2) :
    Integrable (fun y : R3 => f y * Complex.exp (-(((2 * Real.pi * ⟪ξ, horiz y⟫ : ℝ) : ℂ) * I)) *
      Complex.exp (((y 2 : ℝ) : ℂ) * rate0 k ξ)) := by
  have hh := continuous_horiz
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  exact (hfc.mul_right).mul_right

/-- Linearity of the spectral factor on the combinations of the shell source. -/
theorem spectralFactor_combo (k : ℝ) (c : Fin 3 → ℂ) (c₀ : ℂ) {F : Fin 3 → R3 → ℂ}
    {G : R3 → ℂ} (hF : ∀ j, Continuous (F j)) (hFc : ∀ j, HasCompactSupport (F j))
    (hG : Continuous G) (hGc : HasCompactSupport G) (ξ : R2) :
    spectralFactor k (fun x => 2 * ∑ j : Fin 3, c j * F j x + c₀ * G x) ξ =
      2 * ∑ j : Fin 3, c j * spectralFactor k (F j) ξ + c₀ * spectralFactor k G ξ := by
  have hI := fun j => integrable_spectralIntegrand k (hF j) (hFc j) ξ
  have hI0 := integrable_spectralIntegrand k hG hGc ξ
  simp only [spectralFactor]
  have hcongr : (fun y : R3 => (2 * ∑ j : Fin 3, c j * F j y + c₀ * G y) *
      Complex.exp (-(((2 * Real.pi * ⟪ξ, horiz y⟫ : ℝ) : ℂ) * I)) *
        Complex.exp (((y 2 : ℝ) : ℂ) * rate0 k ξ)) =
      fun y => ∑ j : Fin 3, (2 * c j) * (F j y *
        Complex.exp (-(((2 * Real.pi * ⟪ξ, horiz y⟫ : ℝ) : ℂ) * I)) *
          Complex.exp (((y 2 : ℝ) : ℂ) * rate0 k ξ)) +
        c₀ * (G y * Complex.exp (-(((2 * Real.pi * ⟪ξ, horiz y⟫ : ℝ) : ℂ) * I)) *
          Complex.exp (((y 2 : ℝ) : ℂ) * rate0 k ξ)) := by
    funext y
    simp only [Fin.sum_univ_three]
    ring
  rw [hcongr, integral_add (integrable_finsetSum _ fun j _ => (hI j).const_mul _)
      (hI0.const_mul _), integral_finsetSum _ fun j _ => (hI j).const_mul _]
  simp only [integral_const_mul, Fin.sum_univ_three]
  ring

/-- **NB-2b on one face.** For `k > 0`, a linear isometry `σ`, `ψ ∈ C²_c` supported in `B̄(0, R)`
and `(σ y)₃ ≥ R + d`, `d > 0`, the shell source is one absolutely convergent Weyl integral:
`cutoffSource k χ ψ y = ∫_{ℝ²} weylOut k σ y ξ ·
   (2 Σ_j ∂_jχ(y) · faceSpectral k σ (∂_jψ) ξ + Δχ(y) · faceSpectral k σ ψ ξ) dξ`. -/
theorem cutoffSource_eq_weyl {k : ℝ} (hk : 0 < k) (σ : R3 ≃ₗᵢ[ℝ] R3) (χ : R3 → ℂ)
    {ψ : R3 → ℂ} (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) {R d : ℝ} (hd : 0 < d)
    (hψs : tsupport ψ ⊆ Metric.closedBall 0 R) {y : R3} (hy : R + d ≤ σ y 2) :
    cutoffSource k χ ψ y = ∫ ξ : R2, weylOut k σ y ξ *
      (2 * ∑ j : Fin 3, dirDeriv e3 j χ y * faceSpectral k σ (dirDeriv e3 j ψ) ξ +
        Δ χ y * faceSpectral k σ ψ ξ) := by
  set g : R3 → ℂ := fun x => 2 * ∑ j : Fin 3, dirDeriv e3 j χ y * dirDeriv e3 j ψ x +
    Δ χ y * ψ x with hgdef
  have hgc : Continuous g := by
    simp only [hgdef]
    exact (continuous_const.mul (continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_dirDeriv e3 j hψ))).add
        (continuous_const.mul hψ.continuous)
  have hzero : ∀ x : R3, x ∉ tsupport ψ → g x = 0 := fun x hx' => by
    simp only [hgdef, image_eq_zero_of_notMem_tsupport hx',
      dirDeriv_eq_zero_of_notMem_tsupport e3 _ hx', mul_zero, Finset.sum_const_zero, add_zero]
  have hgcs : HasCompactSupport g :=
    hψc.mono' fun x hx => by
      by_contra h
      exact hx (hzero x h)
  have hsupp : ∀ x : R3, R < ‖x‖ → g x = 0 := fun x hx => by
    refine hzero x fun h => ?_
    have := hψs h
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  rw [cutoffSource_eq k χ hψ hψc y,
    integral_mul_helmholtzGreen3D_eq_weyl hk σ (hgc.integrable_of_hasCompactSupport hgcs) hd
      hsupp hy]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [faceSpectral, hgdef]
  rw [spectralFactor_combo k (fun j => dirDeriv e3 j χ y) (Δ χ y)
    (F := fun j x => dirDeriv e3 j ψ (σ.symm x)) (G := fun x => ψ (σ.symm x))
    (fun j => (continuous_dirDeriv e3 j hψ).comp σ.symm.continuous)
    (fun j => (hasCompactSupport_dirDeriv e3 j hψc).comp_homeomorph σ.symm.toHomeomorph)
    (hψ.continuous.comp σ.symm.continuous) (hψc.comp_homeomorph σ.symm.toHomeomorph)]

/-- The `ξ` integrand of `cutoffSource_eq_weyl` is absolutely integrable (`R ≥ 0`). -/
theorem integrable_cutoffWeylIntegrand {k : ℝ} (hk : 0 < k) (σ : R3 ≃ₗᵢ[ℝ] R3) (χ : R3 → ℂ)
    {ψ : R3 → ℂ} (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) {R d : ℝ} (hR : 0 ≤ R)
    (hd : 0 < d) (hψs : tsupport ψ ⊆ Metric.closedBall 0 R) {y : R3} (hy : R + d ≤ σ y 2) :
    Integrable (fun ξ : R2 => weylOut k σ y ξ *
      (2 * ∑ j : Fin 3, dirDeriv e3 j χ y * faceSpectral k σ (dirDeriv e3 j ψ) ξ +
        Δ χ y * faceSpectral k σ ψ ξ)) := by
  have hout : ∀ x : R3, R < ‖x‖ → x ∉ tsupport ψ := fun x hx h => by
    have := hψs h
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  have hI : ∀ j : Fin 3, Integrable (fun ξ : R2 =>
      weylOut k σ y ξ * faceSpectral k σ (dirDeriv e3 j ψ) ξ) := fun j =>
    integrable_weylOut_mul_faceSpectral hk σ
      ((continuous_dirDeriv e3 j hψ).integrable_of_hasCompactSupport
        (hasCompactSupport_dirDeriv e3 j hψc)) (continuous_dirDeriv e3 j hψ) hR hd
      (fun x hx => dirDeriv_eq_zero_of_notMem_tsupport e3 j (hout x hx)) hy
  have hI0 : Integrable (fun ξ : R2 => weylOut k σ y ξ * faceSpectral k σ ψ ξ) :=
    integrable_weylOut_mul_faceSpectral hk σ (hψ.continuous.integrable_of_hasCompactSupport hψc)
      hψ.continuous hR hd (fun x hx => image_eq_zero_of_notMem_tsupport (hout x hx)) hy
  have hcongr : (fun ξ : R2 => weylOut k σ y ξ *
      (2 * ∑ j : Fin 3, dirDeriv e3 j χ y * faceSpectral k σ (dirDeriv e3 j ψ) ξ +
        Δ χ y * faceSpectral k σ ψ ξ)) =
      fun ξ => ∑ j : Fin 3, (2 * dirDeriv e3 j χ y) *
        (weylOut k σ y ξ * faceSpectral k σ (dirDeriv e3 j ψ) ξ) +
        Δ χ y * (weylOut k σ y ξ * faceSpectral k σ ψ ξ) := by
    funext ξ
    simp only [Fin.sum_univ_three]
    ring
  rw [hcongr]
  exact (integrable_finsetSum _ fun j _ => (hI j).const_mul _).add (hI0.const_mul _)

end Face

/-! ### Section 3: the six faces of a cube -/

section Cube

/-- The coordinate swap `j ↔ 2` as a linear isometry of `ℝ³`. -/
def swapIso (j : Fin 3) : R3 ≃ₗᵢ[ℝ] R3 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap j 2)

theorem swapIso_apply_two (j : Fin 3) (y : R3) : swapIso j y 2 = y j := by
  simp [swapIso, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

/-- The six face isometries: face `2m` sends `+e_m` to `+e₃`, face `2m + 1` sends `-e_m`
to `+e₃`. -/
def faceIso : Fin 6 → (R3 ≃ₗᵢ[ℝ] R3) :=
  ![swapIso 0, (swapIso 0).trans (LinearIsometryEquiv.neg ℝ),
    swapIso 1, (swapIso 1).trans (LinearIsometryEquiv.neg ℝ),
    swapIso 2, (swapIso 2).trans (LinearIsometryEquiv.neg ℝ)]

/-- The outward coordinate of face `i`: `±y_m`. -/
def faceCoord (i : Fin 6) (y : R3) : ℝ :=
  ![y 0, -y 0, y 1, -y 1, y 2, -y 2] i

theorem faceIso_apply_two (i : Fin 6) (y : R3) : faceIso i y 2 = faceCoord i y := by
  fin_cases i <;> simp [faceIso, faceCoord, swapIso_apply_two]

theorem continuous_coord (j : Fin 3) : Continuous fun y : R3 => y j := by
  fun_prop

theorem continuous_faceCoord (i : Fin 6) : Continuous (faceCoord i) := by
  fin_cases i
  exacts [continuous_coord 0, (continuous_coord 0).neg, continuous_coord 1,
    (continuous_coord 1).neg, continuous_coord 2, (continuous_coord 2).neg]

/-- The open cube `(-a, a)³`. -/
def openCube (a : ℝ) : Set R3 := {y | ∀ j : Fin 3, |y j| < a}

theorem isOpen_openCube (a : ℝ) : IsOpen (openCube a) := by
  have : openCube a = ⋂ j : Fin 3, {y : R3 | |y j| < a} := by
    ext y; simp [openCube]
  rw [this]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt (continuous_abs.comp (continuous_coord j)) continuous_const

theorem closedBall_subset_openCube {R a : ℝ} (hRa : R < a) :
    Metric.closedBall (0 : R3) R ⊆ openCube a := fun y hy j => by
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  exact ((abs_apply_le_norm y j).trans hy).trans_lt hRa

theorem mem_openCube_of_forall_faceCoord_lt {a : ℝ} {y : R3} (h : ∀ i, faceCoord i y < a) :
    y ∈ openCube a := by
  intro j
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5
  simp only [faceCoord] at h0 h1 h2 h3 h4 h5
  simp at h0 h1 h2 h3 h4 h5
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- The `i`-th face piece of the complement of the open cube: `±y_m ≥ a` for face `i` and for no
earlier face. -/
def facePiece (a : ℝ) (i : Fin 6) : Set R3 :=
  {y | a ≤ faceCoord i y ∧ ∀ j < i, faceCoord j y < a}

theorem measurableSet_facePiece (a : ℝ) (i : Fin 6) : MeasurableSet (facePiece a i) := by
  have : facePiece a i =
      {y | a ≤ faceCoord i y} ∩ ⋂ j : Fin 6, {y | j < i → faceCoord j y < a} := by
    ext y; simp [facePiece]
  rw [this]
  refine (measurableSet_le measurable_const (continuous_faceCoord i).measurable).inter
    (MeasurableSet.iInter fun j => ?_)
  by_cases hj : j < i
  · simp only [hj, true_implies]
    exact measurableSet_lt (continuous_faceCoord j).measurable measurable_const
  · simp only [hj, false_implies, ofPred_true, MeasurableSet.univ]

theorem pairwise_disjoint_facePiece (a : ℝ) : Pairwise (Function.onFun Disjoint (facePiece a)) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun y hi hj => ?_
  rcases lt_or_gt_of_ne hij with h | h
  · exact absurd hi.1 (not_le.mpr (hj.2 i h))
  · exact absurd hj.1 (not_le.mpr (hi.2 j h))

theorem mem_iUnion_facePiece {a : ℝ} {y : R3} :
    y ∈ ⋃ i, facePiece a i ↔ ∃ i, a ≤ faceCoord i y := by
  constructor
  · intro hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    exact ⟨i, hi.1⟩
  · rintro ⟨i, hi⟩
    obtain ⟨m, hm, hmin⟩ :=
      (wellFounded_lt (α := Fin 6)).has_min {i | a ≤ faceCoord i y} ⟨i, hi⟩
    exact mem_iUnion.mpr ⟨m, hm, fun j hj => not_le.mp fun h => hmin j h hj⟩

/-- The face pieces cover the complement of the open cube. -/
theorem mem_openCube_of_notMem_iUnion {a : ℝ} {y : R3} (hy : y ∉ ⋃ i, facePiece a i) :
    y ∈ openCube a := by
  rw [mem_iUnion_facePiece] at hy
  push Not at hy
  exact mem_openCube_of_forall_faceCoord_lt hy

theorem faceIso_apply_two_ge {a : ℝ} {i : Fin 6} {y : R3} (hy : y ∈ facePiece a i) :
    a ≤ faceIso i y 2 := by
  rw [faceIso_apply_two]; exact hy.1

end Cube

/-! ### Section 4: the face expansion of the cutoff representation -/

section Faces

theorem cutoffSource_eq_zero_of_eq_one_on (k : ℝ) {χ : R3 → ℂ} (ψ : R3 → ℂ) {U : Set R3}
    (hU : IsOpen U) (hχU : ∀ y ∈ U, χ y = 1) {y : R3} (hy : y ∈ U) :
    cutoffSource k χ ψ y = 0 := by
  have hev : χ =ᶠ[𝓝 y] fun _ => (1 : ℂ) :=
    Filter.eventually_of_mem (hU.mem_nhds hy) hχU
  have hd : ∀ j : Fin 3, dirDeriv e3 j χ y = 0 := fun j => by
    simp [dirDeriv, hev.fderiv_eq]
  have hl : Δ χ y = 0 := by
    rw [(_root_.InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds,
      _root_.InnerProductSpace.laplacian_const]
    rfl
  simp only [cutoffSource, hd, hl, zero_mul, Finset.sum_const_zero, mul_zero, add_zero]

/-- **NB-2b.** For `q` integrable and Helmholtz-free on `B(0, r)`, a cutoff `χ` supported in
`B(0, r)` and equal to `1` on the open cube `(-a, a)³`, and a test function `ψ` supported in
`B̄(0, R)`, `R < a`:
`∫ q ψ = Σ_{i < 6} ∫_{facePiece a i} q(y) ∫_{ℝ²} weylOut k σᵢ y ξ ·
    (2 Σ_j ∂_jχ(y) faceSpectral k σᵢ (∂_jψ) ξ + Δχ(y) faceSpectral k σᵢ ψ ξ) dξ dy`,
every inner `ξ` integral absolutely convergent (`integrable_weylOut_mul_faceSpectral`). -/
theorem cutoff_representation_faces_of_free {k : ℝ} (hk : 0 < k) {q : R3 → ℂ} {r : ℝ}
    (hq : IntegrableOn q (Metric.ball 0 r))
    (hfree : ∀ φ : R3 → ℂ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball 0 r → ∫ z, q z * (Δ φ z + (k : ℂ) ^ 2 * φ z) = 0)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ Metric.ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1)
    {ψ : R3 → ℂ} (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hψc : HasCompactSupport ψ) {R : ℝ}
    (hRa : R < a) (hψs : tsupport ψ ⊆ Metric.closedBall 0 R) :
    ∫ x, q x * ψ x = ∑ i : Fin 6, ∫ y in facePiece a i, q y *
      ∫ ξ : R2, weylOut k (faceIso i) y ξ *
        (2 * ∑ j : Fin 3, dirDeriv e3 j χ y * faceSpectral k (faceIso i) (dirDeriv e3 j ψ) ξ +
          Δ χ y * faceSpectral k (faceIso i) ψ ξ) := by
  have hψ2 : ContDiff ℝ 2 ψ := contDiff_two_of_top hψ
  have hχ2 : ContDiff ℝ 2 χ := contDiff_two_of_top hχ
  rw [cutoff_representation_of_free hq hfree hχ hχc hχs hψ hψc
    fun x hx => hχa x (closedBall_subset_openCube hRa (hψs hx))]
  have hint : Integrable (fun y => q y * cutoffSource k χ ψ y) :=
    integrable_mul_of_integrableOn_ball hq (continuous_cutoffSource k hχ2 hψ2 hψc)
      (hχc.mono' ((subset_tsupport _).trans (tsupport_cutoffSource_subset k χ ψ)))
      ((tsupport_cutoffSource_subset k χ ψ).trans hχs)
  have hzero : ∀ y ∉ ⋃ i, facePiece a i, q y * cutoffSource k χ ψ y = 0 := fun y hy => by
    rw [cutoffSource_eq_zero_of_eq_one_on k ψ (isOpen_openCube a) hχa
      (mem_openCube_of_notMem_iUnion hy), mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    integral_iUnion (measurableSet_facePiece a) (pairwise_disjoint_facePiece a)
      hint.integrableOn, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ =>
    setIntegral_congr_fun (measurableSet_facePiece a i) fun y hy => ?_
  rw [cutoffSource_eq_weyl hk (faceIso i) χ hψ2 hψc (sub_pos.mpr hRa) hψs
    (by have := faceIso_apply_two_ge hy; linarith)]

end Faces

/-! ### Section 5: the Novikov kernel -/

section NovikovKernel

variable {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}

/-- **NB-2b for the Novikov kernel.** For `ζ · ζ = k²`, `k > 0`, the kernel `q = G_ζ - Φ_k` of
NB-1, a cutoff `χ` supported in `B(0, r)`, `r < L/2`, equal to `1` on the open cube `(-a, a)³`,
and `ψ` supported in `B̄(0, R)`, `R < a`: `q` against `ψ` is a sum over the six faces of the
cube of `y`-integrals of `q` against absolutely convergent free-wave (Weyl) integrals, whose
`x`-pairings `faceSpectral k σᵢ ψ`, `faceSpectral k σᵢ (∂_jψ)` do not depend on `q`. -/
theorem novikovKernel_cutoff_representation_faces {k : ℝ} (hk : 0 < k)
    (hζ : cdot ζ ζ = (k : ℂ) ^ 2) (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) {r : ℝ}
    (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ Metric.ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1)
    {ψ : R3 → ℂ} (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hψc : HasCompactSupport ψ) {R : ℝ}
    (hRa : R < a) (hψs : tsupport ψ ⊆ Metric.closedBall 0 R) :
    ∫ x, (faddeevKernelR h hL x - helmholtzGreen3D k x) * ψ x =
      ∑ i : Fin 6, ∫ y in facePiece a i, (faddeevKernelR h hL y - helmholtzGreen3D k y) *
        ∫ ξ : R2, weylOut k (faceIso i) y ξ *
          (2 * ∑ j : Fin 3, dirDeriv e3 j χ y * faceSpectral k (faceIso i) (dirDeriv e3 j ψ) ξ +
            Δ χ y * faceSpectral k (faceIso i) ψ ξ) :=
  cutoff_representation_faces_of_free hk (integrableOn_novikovKernel_ball h hL hr hrL.le)
    (fun _ hφ hφc hφs =>
      faddeevKernelR_sub_green_helmholtz_free hk.ne' hζ h hL hr.le hrL hφ hφc hφs)
    hχ hχc hχs hχa hψ hψc hRa hψs

end NovikovKernel

end MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D
