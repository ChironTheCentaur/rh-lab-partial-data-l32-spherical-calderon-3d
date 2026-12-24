/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D

/-!
# Face densities of the Novikov kernel and its free-wave product form (NB-3a, NB-3b)

Rung NB-2b (`NovikovKernelWeylFaces3D`) writes the Novikov kernel `q = G_ζ - Φ_k` against a test
function `ψ` supported in `B̄(0, R)` as
`∫ q ψ = Σ_{i < 6} ∫_{facePiece a i} q(y) ∫_{ℝ²} weylOut k σᵢ y ξ ·
    (2 Σ_j ∂_jχ(y) · faceSpectral k σᵢ (∂_jψ) ξ + Δχ(y) · faceSpectral k σᵢ ψ ξ) dξ dy`.

Here the `y` and `ξ` integrals are swapped (Fubini; the dominating function is
`|q(y)| |coefficient(y)| · helmholtzBoundRadial k (a - R) |ξ|`), which puts all of the `y`
dependence into kernel densities
`faceKer k a i f ξ = ∫_{facePiece a i} f(y) weylOut k σᵢ y ξ dy`
of the products `f = q ∂_jχ`, `f = q Δχ`. These densities depend on `q` and the cutoff only, never
on the test function (and, for the Novikov kernel, never on the contrast `η`).

## Main results

* `integral_face_mul_weyl_swap`: the swap on one face piece, for any `f` integrable on the piece
  and any measurable `G` with `‖G ξ‖ ≤ e^{R √(4π²|ξ|² - k²)} C`.
* `integrableOn_face_mul_weyl`, `integrable_faceKer_mul`: both iterated integrands are integrable.
* `norm_faceSpectral_le`, `stronglyMeasurable_faceSpectral`: the `x`-pairings satisfy that bound.
* `cutoff_representation_faceKer_of_free`:
  `∫ q ψ = Σ_{i < 6} ∫_{ℝ²} (2 Σ_j faceKer k a i (q ∂_jχ) ξ · faceSpectral k σᵢ (∂_jψ) ξ +
      faceKer k a i (q Δχ) ξ · faceSpectral k σᵢ ψ ξ) dξ`, every `ξ` integrand integrable.
* `faceSpectral_dirDeriv` (integration by parts): `faceSpectral (∂_jψ) = -ℓ(e_j) faceSpectral ψ`,
  where `faceSpectral k σ ψ ξ = ∫ ψ e^{ℓ}`, `ℓ = facePhase k σ ξ` complex-linear
  (`faceSpectral_eq_faceWave`).
* `cutoff_representation_faceDensity_of_free`: one density per face,
  `∫ q ψ = Σ_{i < 6} ∫_{ℝ²} faceDensity k a i q χ ξ · faceSpectral k σᵢ ψ ξ dξ`.
* `faceSpectral_corr`, `integral_mul_corr`, `kernel_product_form_of_free` (product form):
  `∫ T(x) ∫ q(x - y) S(y) dy dx =
     Σ_{i < 6} ∫_{ℝ²} faceDensity k a i q χ ξ · (∫ T e^{ℓᵢ,ξ}) · (∫ S e^{-ℓᵢ,ξ}) dξ`
  for `T` continuous, `S ∈ C^∞`, both supported in `B̄(0, R₀)`, `2R₀ < a`.
* `novikovKernel_faceKer_representation`, `novikovKernel_faceDensity_representation`,
  `novikovKernel_product_form`: the same for the Novikov kernel `q = G_ζ - Φ_k` of NB-1.

Not done here (next rung): the extension of the product form from smooth `S` to `S ∈ L²(X)`
(`S = η U₀ V`), and the resulting linear equation for `h(ζ', ζ) = ∫_X e^{-iζ'x} η U₀ V_ζ` with
complex far-field coefficients.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D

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
open MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D

/-! ### Section 1: the face density and the swap -/

section Swap

/-- The face density of `f`: `faceKer k a i f ξ = ∫_{facePiece a i} f(y) weylOut k σᵢ y ξ dy`. -/
def faceKer (k a : ℝ) (i : Fin 6) (f : R3 → ℂ) (ξ : R2) : ℂ :=
  ∫ y in facePiece a i, f y * weylOut k (faceIso i) y ξ

theorem measurable_weylOut_uncurry (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) :
    Measurable (fun p : R3 × R2 => weylOut k σ p.1 p.2) := by
  have hσ : Measurable (fun p : R3 × R2 => σ p.1) := σ.continuous.measurable.comp measurable_fst
  have h2 : Measurable (fun p : R3 × R2 => σ p.1 2) :=
    (continuous_apply 2).measurable.comp ((PiLp.continuous_ofLp 2 _).measurable.comp hσ)
  have hh : Measurable (fun p : R3 × R2 => horiz (σ p.1)) :=
    continuous_horiz.measurable.comp hσ
  have hin : Measurable (fun p : R3 × R2 => ⟪p.2, horiz (σ p.1)⟫) :=
    measurable_snd.inner hh
  have hr : Measurable (fun p : R3 × R2 => rate0 k p.2) := by
    unfold rate0; fun_prop
  unfold weylOut
  exact (((measurable_const.mul hin).complex_ofReal.mul_const I).cexp).mul
    (((h2.complex_ofReal.neg.mul hr).cexp).div (measurable_const.mul hr))

/-- Pointwise domination of the swapped integrand on a face piece. -/
theorem norm_face_mul_weyl_le {k : ℝ} {a R d : ℝ} (hR : 0 ≤ R) (hd : 0 < d) (hRa : R + d ≤ a)
    {i : Fin 6} {f : R3 → ℂ} {G : R2 → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ ξ, ‖G ξ‖ ≤ Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) * C)
    {y : R3} (hy : y ∈ facePiece a i) (ξ : R2) :
    ‖f y * (weylOut k (faceIso i) y ξ * G ξ)‖ ≤ ‖f y‖ * (helmholtzBoundRadial k d ‖ξ‖ * C) := by
  have hya : R + d ≤ faceIso i y 2 := hRa.trans (faceIso_apply_two_ge hy)
  rw [norm_mul, norm_mul, norm_weylOut _ (by linarith) ξ]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc helmholtzBoundRadial k (faceIso i y 2) ‖ξ‖ * ‖G ξ‖
      ≤ helmholtzBoundRadial k (faceIso i y 2) ‖ξ‖ *
          (Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) * C) :=
        mul_le_mul_of_nonneg_left (hF ξ) (by unfold helmholtzBoundRadial; positivity)
    _ = (helmholtzBoundRadial k (faceIso i y 2) ‖ξ‖ *
          Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) * C := by ring
    _ ≤ helmholtzBoundRadial k d ‖ξ‖ * C :=
        mul_le_mul_of_nonneg_right (helmholtzBoundRadial_mul_exp_le hR hd hya _) hC

/-- The swapped integrand is integrable for the product of the restricted measure on a face
piece and Lebesgue measure on `ℝ²`. -/
theorem integrable_face_mul_weyl {k : ℝ} (hk : 0 < k) {a R d : ℝ} (hR : 0 ≤ R) (hd : 0 < d)
    (hRa : R + d ≤ a) (i : Fin 6) {f : R3 → ℂ} (hf : IntegrableOn f (facePiece a i))
    {G : R2 → ℂ} (hGm : AEStronglyMeasurable G volume) {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ ξ, ‖G ξ‖ ≤ Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) * C) :
    Integrable (fun p : R3 × R2 => f p.1 * (weylOut k (faceIso i) p.1 p.2 * G p.2))
      ((volume.restrict (facePiece a i)).prod volume) := by
  have hbound : Integrable (fun p : R3 × R2 => ‖f p.1‖ * (helmholtzBoundRadial k d ‖p.2‖ * C))
      ((volume.restrict (facePiece a i)).prod volume) :=
    hf.norm.mul_prod ((integrable_helmholtzBound hk hd.ne').mul_const C)
  refine hbound.mono' ((hf.aestronglyMeasurable.comp_fst).mul
    ((measurable_weylOut_uncurry k (faceIso i)).aestronglyMeasurable.mul hGm.comp_snd)) ?_
  have hmem : ∀ᵐ p : R3 × R2 ∂((volume.restrict (facePiece a i)).prod volume),
      p.1 ∈ facePiece a i :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (measurableSet_facePiece a i))
  filter_upwards [hmem] with p hp
  exact norm_face_mul_weyl_le hR hd hRa hC hG hp p.2

/-- **The swap on one face piece.**
`∫_{piece} f(y) ∫_{ℝ²} weylOut k σᵢ y ξ · G ξ dξ dy = ∫_{ℝ²} faceKer k a i f ξ · G ξ dξ`. -/
theorem integral_face_mul_weyl_swap {k : ℝ} (hk : 0 < k) {a R d : ℝ} (hR : 0 ≤ R) (hd : 0 < d)
    (hRa : R + d ≤ a) (i : Fin 6) {f : R3 → ℂ} (hf : IntegrableOn f (facePiece a i))
    {G : R2 → ℂ} (hGm : AEStronglyMeasurable G volume) {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ ξ, ‖G ξ‖ ≤ Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) * C) :
    ∫ y in facePiece a i, f y * ∫ ξ : R2, weylOut k (faceIso i) y ξ * G ξ =
      ∫ ξ : R2, faceKer k a i f ξ * G ξ := by
  have H := integrable_face_mul_weyl hk hR hd hRa i hf hGm hC hG
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap H]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [faceKer, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  ring

/-- The outer `y` integrand before the swap is integrable on the face piece. -/
theorem integrableOn_face_mul_weyl {k : ℝ} (hk : 0 < k) {a R d : ℝ} (hR : 0 ≤ R) (hd : 0 < d)
    (hRa : R + d ≤ a) (i : Fin 6) {f : R3 → ℂ} (hf : IntegrableOn f (facePiece a i))
    {G : R2 → ℂ} (hGm : AEStronglyMeasurable G volume) {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ ξ, ‖G ξ‖ ≤ Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) * C) :
    IntegrableOn (fun y => f y * ∫ ξ : R2, weylOut k (faceIso i) y ξ * G ξ) (facePiece a i) := by
  have H := (integrable_face_mul_weyl hk hR hd hRa i hf hGm hC hG).integral_prod_left
  refine H.congr (Eventually.of_forall fun y => ?_)
  simp only
  rw [integral_const_mul]

/-- The `ξ` integrand after the swap is integrable. -/
theorem integrable_faceKer_mul {k : ℝ} (hk : 0 < k) {a R d : ℝ} (hR : 0 ≤ R) (hd : 0 < d)
    (hRa : R + d ≤ a) (i : Fin 6) {f : R3 → ℂ} (hf : IntegrableOn f (facePiece a i))
    {G : R2 → ℂ} (hGm : AEStronglyMeasurable G volume) {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ ξ, ‖G ξ‖ ≤ Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) * C) :
    Integrable (fun ξ : R2 => faceKer k a i f ξ * G ξ) := by
  have H := (integrable_face_mul_weyl hk hR hd hRa i hf hGm hC hG).integral_prod_right
  refine H.congr (Eventually.of_forall fun ξ => ?_)
  simp only [faceKer, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  ring

end Swap

/-! ### Section 2: the `x`-pairings -/

section Pairings

theorem stronglyMeasurable_faceSpectral (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) {g : R3 → ℂ}
    (hgc : Continuous g) : StronglyMeasurable (fun ξ : R2 => faceSpectral k σ g ξ) := by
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

/-- `‖faceSpectral k σ g ξ‖ ≤ e^{R √(4π²|ξ|² - k²)} ∫ |g|` for `g` vanishing off `B̄(0, R)`. -/
theorem norm_faceSpectral_le (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) {g : R3 → ℂ} (hg : Integrable g)
    {R : ℝ} (hsupp : ∀ x : R3, R < ‖x‖ → g x = 0) (ξ : R2) :
    ‖faceSpectral k σ g ξ‖ ≤
      Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) * ∫ x, ‖g x‖ := by
  have hmp : MeasurePreserving σ.symm volume volume := σ.symm.measurePreserving
  have hgi : Integrable (fun x => g (σ.symm x)) :=
    (hmp.integrable_comp_emb σ.symm.toHomeomorph.measurableEmbedding).mpr hg
  have hs : ∀ x : R3, R < x 2 → g (σ.symm x) = 0 := fun x hx => by
    refine hsupp _ ?_
    rw [LinearIsometryEquiv.norm_map]
    exact hx.trans_le (apply_two_le_norm x)
  have hn : ∫ x, ‖g (σ.symm x)‖ = ∫ x, ‖g x‖ :=
    hmp.integral_comp σ.symm.toHomeomorph.measurableEmbedding (fun x => ‖g x‖)
  rw [← hn]
  exact norm_spectralFactor_le k hgi hs ξ

end Pairings

/-! ### Section 3: integration by parts in the pairings -/

section IBP

theorem horiz_add (u v : R3) : horiz (u + v) = horiz u + horiz v := by
  ext m; fin_cases m <;> simp [horiz]

theorem horiz_smul (t : ℝ) (v : R3) : horiz (t • v) = t • horiz v := by
  ext m; fin_cases m <;> simp [horiz]

/-- The complex-linear phase of a face wave: `ℓ(v) = -2πi⟨ξ, (σv)'⟩ + (σv)₃ t(ξ)`. -/
def facePhase (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) (ξ : R2) : R3 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => -(((2 * Real.pi * ⟪ξ, horiz (σ v)⟫ : ℝ) : ℂ) * I) +
        ((σ v 2 : ℝ) : ℂ) * rate0 k ξ
      map_add' := fun u v => by
        simp only [map_add, horiz_add, inner_add_right, PiLp.add_apply]
        push_cast
        ring
      map_smul' := fun t v => by
        simp only [map_smul, horiz_smul, real_inner_smul_right, PiLp.smul_apply, smul_eq_mul,
          RingHom.id_apply, Complex.real_smul]
        push_cast
        ring }

theorem facePhase_apply (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) (ξ : R2) (v : R3) :
    facePhase k σ ξ v = -(((2 * Real.pi * ⟪ξ, horiz (σ v)⟫ : ℝ) : ℂ) * I) +
      ((σ v 2 : ℝ) : ℂ) * rate0 k ξ := rfl

/-- The face wave `e^{ℓ(x)} = e^{-2πi⟨ξ, (σx)'⟩} e^{(σx)₃ t(ξ)}`. -/
def faceWave (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) (ξ : R2) (x : R3) : ℂ :=
  Complex.exp (facePhase k σ ξ x)

theorem faceSpectral_eq_faceWave (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) (g : R3 → ℂ) (ξ : R2) :
    faceSpectral k σ g ξ = ∫ x : R3, g x * faceWave k σ ξ x := by
  rw [faceSpectral_eq]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [faceWave, facePhase_apply, Complex.exp_add]
  ring

theorem continuous_faceWave (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) (ξ : R2) :
    Continuous (faceWave k σ ξ) :=
  Complex.continuous_exp.comp (facePhase k σ ξ).continuous

theorem hasFDerivAt_faceWave (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) (ξ : R2) (x : R3) :
    HasFDerivAt (faceWave k σ ξ) (faceWave k σ ξ x • facePhase k σ ξ) x :=
  (facePhase k σ ξ).hasFDerivAt.cexp

theorem fderiv_faceWave_apply (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) (ξ : R2) (x v : R3) :
    fderiv ℝ (faceWave k σ ξ) x v = faceWave k σ ξ x * facePhase k σ ξ v := by
  rw [(hasFDerivAt_faceWave k σ ξ x).fderiv, smul_apply, smul_eq_mul]

/-- **Integration by parts in a pairing.** For `ψ ∈ C¹_c`:
`faceSpectral k σ (∂_jψ) ξ = -ℓ(e_j) · faceSpectral k σ ψ ξ`. -/
theorem faceSpectral_dirDeriv (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) {ψ : R3 → ℂ} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (j : Fin 3) (ξ : R2) :
    faceSpectral k σ (dirDeriv e3 j ψ) ξ = -facePhase k σ ξ (e3 j) * faceSpectral k σ ψ ξ := by
  have hW := continuous_faceWave k σ ξ
  have hdψ : Continuous (fun x => fderiv ℝ ψ x (e3 j)) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdψc : HasCompactSupport (fun x => fderiv ℝ ψ x (e3 j)) := hψc.fderiv_apply (𝕜 := ℝ) _
  have h1 : Integrable (fun x => fderiv ℝ (faceWave k σ ξ) x (e3 j) * ψ x) := by
    simp only [fderiv_faceWave_apply]
    exact ((hW.mul continuous_const).mul hψ.continuous).integrable_of_hasCompactSupport
      hψc.mul_left
  have h2 : Integrable (fun x => faceWave k σ ξ x * fderiv ℝ ψ x (e3 j)) :=
    (hW.mul hdψ).integrable_of_hasCompactSupport hdψc.mul_left
  have h3 : Integrable (fun x => faceWave k σ ξ x * ψ x) :=
    (hW.mul hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun x _ => (hasFDerivAt_faceWave k σ ξ x).differentiableAt)
    (fun x _ => (hψ.differentiable one_ne_zero) x)
  rw [faceSpectral_eq_faceWave, faceSpectral_eq_faceWave]
  simp only [dirDeriv]
  have e1 : ∫ x, fderiv ℝ ψ x (e3 j) * faceWave k σ ξ x =
      ∫ x, faceWave k σ ξ x * fderiv ℝ ψ x (e3 j) := by
    congr 1; funext x; ring
  rw [e1, hibp, ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [fderiv_faceWave_apply]
  ring

/-- The full face density: `K_i(ξ) = faceKer(q Δχ) - 2 Σ_j ℓ_i(e_j) faceKer(q ∂_jχ)`. -/
def faceDensity (k a : ℝ) (i : Fin 6) (q χ : R3 → ℂ) (ξ : R2) : ℂ :=
  faceKer k a i (fun y => q y * Δ χ y) ξ -
    2 * ∑ j : Fin 3, facePhase k (faceIso i) ξ (e3 j) *
      faceKer k a i (fun y => q y * dirDeriv e3 j χ y) ξ

end IBP

/-! ### Section 4: the face-density representation -/

section Representation

theorem tsupport_dirDeriv_subset (j : Fin 3) (χ : R3 → ℂ) :
    tsupport (dirDeriv e3 j χ) ⊆ tsupport χ :=
  tsupport_fderiv_apply_subset ℝ (e3 j)

theorem tsupport_laplacian_subset (χ : R3 → ℂ) : tsupport (Δ χ) ⊆ tsupport χ :=
  closure_minimal (fun x hx => by
    by_contra h
    exact hx (laplacian_eq_zero_of_notMem_tsupport h)) (isClosed_tsupport χ)

/-- One face, all four terms: the inner `ξ` integral split into its pieces, then swapped. -/
theorem face_term_swap {k : ℝ} (hk : 0 < k) {q : R3 → ℂ} {r : ℝ}
    (hq : IntegrableOn q (Metric.ball 0 r))
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ Metric.ball 0 r) {a : ℝ}
    {ψ : R3 → ℂ} (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hψc : HasCompactSupport ψ) {R : ℝ}
    (hR : 0 ≤ R) (hRa : R < a) (hψs : tsupport ψ ⊆ Metric.closedBall 0 R) (i : Fin 6) :
    ∫ y in facePiece a i, q y *
      ∫ ξ : R2, weylOut k (faceIso i) y ξ *
        (2 * ∑ j : Fin 3, dirDeriv e3 j χ y * faceSpectral k (faceIso i) (dirDeriv e3 j ψ) ξ +
          Δ χ y * faceSpectral k (faceIso i) ψ ξ) =
      ∫ ξ : R2, (2 * ∑ j : Fin 3, faceKer k a i (fun y => q y * dirDeriv e3 j χ y) ξ *
          faceSpectral k (faceIso i) (dirDeriv e3 j ψ) ξ +
        faceKer k a i (fun y => q y * Δ χ y) ξ * faceSpectral k (faceIso i) ψ ξ) := by
  have hψ2 : ContDiff ℝ 2 ψ := contDiff_two_of_top hψ
  have hχ2 : ContDiff ℝ 2 χ := contDiff_two_of_top hχ
  set σ := faceIso i
  have hd : 0 < a - R := sub_pos.mpr hRa
  have hRda : R + (a - R) ≤ a := by linarith
  have hout : ∀ x : R3, R < ‖x‖ → x ∉ tsupport ψ := fun x hx h => by
    have := hψs h
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  -- the four `x`-pairings and their data
  set G : Option (Fin 3) → R2 → ℂ := fun o => match o with
    | none => faceSpectral k σ ψ
    | some j => faceSpectral k σ (dirDeriv e3 j ψ) with hGdef
  set g : Option (Fin 3) → R3 → ℂ := fun o => match o with
    | none => ψ
    | some j => dirDeriv e3 j ψ with hgdef
  have hgc : ∀ o, Continuous (g o) := fun o => by
    cases o with
    | none => exact hψ2.continuous
    | some j => exact continuous_dirDeriv e3 j hψ2
  have hgcs : ∀ o, HasCompactSupport (g o) := fun o => by
    cases o with
    | none => exact hψc
    | some j => exact hasCompactSupport_dirDeriv e3 j hψc
  have hgz : ∀ o, ∀ x : R3, R < ‖x‖ → g o x = 0 := fun o x hx => by
    cases o with
    | none => exact image_eq_zero_of_notMem_tsupport (hout x hx)
    | some j => exact dirDeriv_eq_zero_of_notMem_tsupport e3 j (hout x hx)
  have hGg : ∀ o, G o = faceSpectral k σ (g o) := fun o => by cases o <;> rfl
  have hGm : ∀ o, AEStronglyMeasurable (G o) volume := fun o => by
    rw [hGg]; exact (stronglyMeasurable_faceSpectral k σ (hgc o)).aestronglyMeasurable
  have hGb : ∀ o ξ, ‖G o ξ‖ ≤ Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) *
      ∫ x, ‖g o x‖ := fun o ξ => by
    rw [hGg]
    exact norm_faceSpectral_le k σ ((hgc o).integrable_of_hasCompactSupport (hgcs o)) (hgz o) ξ
  have hC : ∀ o, 0 ≤ ∫ x, ‖g o x‖ := fun o => integral_nonneg fun _ => norm_nonneg _
  -- the coefficients
  set c : Option (Fin 3) → R3 → ℂ := fun o => match o with
    | none => Δ χ
    | some j => fun y => 2 * dirDeriv e3 j χ y with hcdef
  have hcc : ∀ o, Continuous (c o) := fun o => by
    cases o with
    | none => exact continuous_laplacian hχ2
    | some j => exact continuous_const.mul (continuous_dirDeriv e3 j hχ2)
  have hcs : ∀ o, tsupport (c o) ⊆ tsupport χ := fun o => by
    cases o with
    | none => exact tsupport_laplacian_subset χ
    | some j =>
      exact (tsupport_mul_subset_right (f := fun _ => (2 : ℂ))).trans
        (tsupport_dirDeriv_subset j χ)
  have hf : ∀ o, IntegrableOn (fun y => q y * c o y) (facePiece a i) := fun o =>
    (integrable_mul_of_integrableOn_ball hq (hcc o)
      (hχc.mono' ((subset_tsupport _).trans (hcs o))) ((hcs o).trans hχs)).integrableOn
  have hIξ : ∀ o y, Integrable (fun ξ : R2 => weylOut k σ y ξ * G o ξ) ∨
      ¬ y ∈ facePiece a i := fun o y => by
    by_cases hy : y ∈ facePiece a i
    · left
      rw [hGg]
      exact integrable_weylOut_mul_faceSpectral hk σ
        ((hgc o).integrable_of_hasCompactSupport (hgcs o)) (hgc o) hR hd (hgz o)
        (hRda.trans (faceIso_apply_two_ge hy))
    · exact Or.inr hy
  -- split the inner integral on the face piece
  have hsplit : ∀ y ∈ facePiece a i, q y *
      ∫ ξ : R2, weylOut k σ y ξ *
        (2 * ∑ j : Fin 3, dirDeriv e3 j χ y * faceSpectral k σ (dirDeriv e3 j ψ) ξ +
          Δ χ y * faceSpectral k σ ψ ξ) =
      ∑ j : Fin 3, (q y * c (some j) y) * (∫ ξ : R2, weylOut k σ y ξ * G (some j) ξ) +
        (q y * c none y) * (∫ ξ : R2, weylOut k σ y ξ * G none ξ) := fun y hy => by
    have hI : ∀ o, Integrable (fun ξ : R2 => weylOut k σ y ξ * G o ξ) := fun o =>
      (hIξ o y).resolve_right (not_not.mpr hy)
    have hcongr : (fun ξ : R2 => weylOut k σ y ξ *
        (2 * ∑ j : Fin 3, dirDeriv e3 j χ y * faceSpectral k σ (dirDeriv e3 j ψ) ξ +
          Δ χ y * faceSpectral k σ ψ ξ)) =
        fun ξ => ∑ j : Fin 3, c (some j) y * (weylOut k σ y ξ * G (some j) ξ) +
          c none y * (weylOut k σ y ξ * G none ξ) := by
      funext ξ
      simp only [hcdef, hGdef, Fin.sum_univ_three]
      ring
    rw [hcongr, integral_add (integrable_finsetSum _ fun j _ => (hI (some j)).const_mul _)
      ((hI none).const_mul _), integral_finsetSum _ fun j _ => (hI (some j)).const_mul _]
    simp only [integral_const_mul, Fin.sum_univ_three]
    ring
  have hIy : ∀ o, IntegrableOn (fun y => (q y * c o y) *
      ∫ ξ : R2, weylOut k σ y ξ * G o ξ) (facePiece a i) := fun o =>
    integrableOn_face_mul_weyl hk hR hd hRda i (hf o) (hGm o) (hC o) (hGb o)
  have hIk : ∀ o, Integrable (fun ξ : R2 => faceKer k a i (fun y => q y * c o y) ξ * G o ξ) :=
    fun o => integrable_faceKer_mul hk hR hd hRda i (hf o) (hGm o) (hC o) (hGb o)
  rw [setIntegral_congr_fun (measurableSet_facePiece a i) hsplit,
    integral_add (integrable_finsetSum _ fun j _ => hIy (some j)) (hIy none),
    integral_finsetSum _ fun j _ => hIy (some j)]
  have hsw : ∀ o, ∫ y in facePiece a i, (q y * c o y) * ∫ ξ : R2, weylOut k σ y ξ * G o ξ =
      ∫ ξ : R2, faceKer k a i (fun y => q y * c o y) ξ * G o ξ := fun o =>
    integral_face_mul_weyl_swap hk hR hd hRda i (hf o) (hGm o) (hC o) (hGb o)
  simp only [hsw]
  rw [← integral_finsetSum _ fun j _ => hIk (some j),
    ← integral_add (integrable_finsetSum _ fun j _ => hIk (some j)) (hIk none)]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have hk2 : ∀ j : Fin 3, faceKer k a i (fun y => q y * c (some j) y) ξ =
      2 * faceKer k a i (fun y => q y * dirDeriv e3 j χ y) ξ := fun j => by
    simp only [faceKer, hcdef, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    ring
  simp only [Fin.sum_univ_three]
  rw [hk2 0, hk2 1, hk2 2]
  simp only [hGdef]
  ring

/-- **NB-3a.** For `q` integrable and Helmholtz-free on `B(0, r)`, a cutoff `χ` supported in
`B(0, r)` and equal to `1` on the open cube `(-a, a)³`, and a test function `ψ` supported in
`B̄(0, R)`, `0 ≤ R < a`:
`∫ q ψ = Σ_{i < 6} ∫_{ℝ²} (2 Σ_j faceKer k a i (q ∂_jχ) ξ · faceSpectral k σᵢ (∂_jψ) ξ +
    faceKer k a i (q Δχ) ξ · faceSpectral k σᵢ ψ ξ) dξ`.
The densities `faceKer` do not depend on `ψ`. -/
theorem cutoff_representation_faceKer_of_free {k : ℝ} (hk : 0 < k) {q : R3 → ℂ} {r : ℝ}
    (hq : IntegrableOn q (Metric.ball 0 r))
    (hfree : ∀ φ : R3 → ℂ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball 0 r → ∫ z, q z * (Δ φ z + (k : ℂ) ^ 2 * φ z) = 0)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ Metric.ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1)
    {ψ : R3 → ℂ} (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hψc : HasCompactSupport ψ) {R : ℝ}
    (hR : 0 ≤ R) (hRa : R < a) (hψs : tsupport ψ ⊆ Metric.closedBall 0 R) :
    ∫ x, q x * ψ x = ∑ i : Fin 6, ∫ ξ : R2,
      (2 * ∑ j : Fin 3, faceKer k a i (fun y => q y * dirDeriv e3 j χ y) ξ *
          faceSpectral k (faceIso i) (dirDeriv e3 j ψ) ξ +
        faceKer k a i (fun y => q y * Δ χ y) ξ * faceSpectral k (faceIso i) ψ ξ) := by
  rw [cutoff_representation_faces_of_free hk hq hfree hχ hχc hχs hχa hψ hψc hRa hψs]
  exact Finset.sum_congr rfl fun i _ =>
    face_term_swap hk hq hχ hχc hχs hψ hψc hR hRa hψs i

/-- **NB-3a, one density per face.** Under the hypotheses of
`cutoff_representation_faceKer_of_free`:
`∫ q ψ = Σ_{i < 6} ∫_{ℝ²} faceDensity k a i q χ ξ · faceSpectral k σᵢ ψ ξ dξ`,
with `faceSpectral k σᵢ ψ ξ = ∫ ψ(x) e^{ℓᵢ,ξ(x)} dx` the pairing of `ψ` with a free face wave. -/
theorem cutoff_representation_faceDensity_of_free {k : ℝ} (hk : 0 < k) {q : R3 → ℂ} {r : ℝ}
    (hq : IntegrableOn q (Metric.ball 0 r))
    (hfree : ∀ φ : R3 → ℂ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball 0 r → ∫ z, q z * (Δ φ z + (k : ℂ) ^ 2 * φ z) = 0)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ Metric.ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1)
    {ψ : R3 → ℂ} (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hψc : HasCompactSupport ψ) {R : ℝ}
    (hR : 0 ≤ R) (hRa : R < a) (hψs : tsupport ψ ⊆ Metric.closedBall 0 R) :
    ∫ x, q x * ψ x = ∑ i : Fin 6, ∫ ξ : R2,
      faceDensity k a i q χ ξ * faceSpectral k (faceIso i) ψ ξ := by
  rw [cutoff_representation_faceKer_of_free hk hq hfree hχ hχc hχs hχa hψ hψc hR hRa hψs]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have h1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  simp only [faceSpectral_dirDeriv k _ h1 hψc, faceDensity, Fin.sum_univ_three]
  ring

end Representation

/-! ### Section 5: the product form -/

section Product

/-- The correlation `corr T S z = ∫ T(t) S(t - z) dt`, so that
`∫ q(z) corr T S z dz = ∫ T(x) ∫ q(x - y) S(y) dy dx`. -/
def corr (T S : R3 → ℂ) (z : R3) : ℂ := ∫ t, T t * S (t - z)

theorem corr_eq_convolution (T S : R3 → ℂ) :
    corr T S = T ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] (fun w => S (-w)) := by
  funext z
  rw [convolution_def, corr]
  simp [neg_sub]

theorem norm_sub_gt_of_norm_gt {R₀ : ℝ} {t z : R3} (ht : ‖t‖ ≤ R₀) (hz : 2 * R₀ < ‖z‖) :
    R₀ < ‖t - z‖ := by
  have := norm_sub_norm_le z t
  rw [norm_sub_rev] at this
  linarith

theorem corr_eq_zero {T S : R3 → ℂ} {R₀ : ℝ} (hT : ∀ x, R₀ < ‖x‖ → T x = 0)
    (hS : ∀ x, R₀ < ‖x‖ → S x = 0) {z : R3} (hz : 2 * R₀ < ‖z‖) : corr T S z = 0 := by
  rw [corr, ← integral_zero R3 ℂ]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : ‖t‖ ≤ R₀
  · simp [hS _ (norm_sub_gt_of_norm_gt ht hz)]
  · simp [hT t (not_le.mp ht)]

theorem eq_zero_of_tsupport {f : R3 → ℂ} {R₀ : ℝ} (hf : tsupport f ⊆ Metric.closedBall 0 R₀)
    (x : R3) (hx : R₀ < ‖x‖) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => by
    have := hf h
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith

theorem tsupport_corr_subset {T S : R3 → ℂ} {R₀ : ℝ} (hT : tsupport T ⊆ Metric.closedBall 0 R₀)
    (hS : tsupport S ⊆ Metric.closedBall 0 R₀) :
    tsupport (corr T S) ⊆ Metric.closedBall 0 (2 * R₀) :=
  closure_minimal (fun z hz => by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h
    exact hz (corr_eq_zero (eq_zero_of_tsupport hT) (eq_zero_of_tsupport hS) (not_le.mp h)))
    Metric.isClosed_closedBall

theorem hasCompactSupport_corr {T S : R3 → ℂ} {R₀ : ℝ}
    (hT : tsupport T ⊆ Metric.closedBall 0 R₀) (hS : tsupport S ⊆ Metric.closedBall 0 R₀) :
    HasCompactSupport (corr T S) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R₀))
    ((subset_tsupport _).trans (tsupport_corr_subset hT hS))

theorem contDiff_corr {T S : R3 → ℂ} (hT : Continuous T) (hS : ContDiff ℝ (↑(⊤ : ℕ∞)) S)
    (hSc : HasCompactSupport S) : ContDiff ℝ (↑(⊤ : ℕ∞)) (corr T S) := by
  rw [corr_eq_convolution]
  exact (hSc.comp_homeomorph (Homeomorph.neg R3)).contDiff_convolution_right _
    hT.locallyIntegrable (hS.comp contDiff_neg)

theorem faceWave_sub (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) (ξ : R2) (x y : R3) :
    faceWave k σ ξ (x - y) = faceWave k σ ξ x * faceWave k σ ξ (-y) := by
  rw [faceWave, faceWave, faceWave, map_sub, map_neg, sub_eq_add_neg, Complex.exp_add]

theorem hasCompactSupport_prod_of {F : R3 × R3 → ℂ} {ρ : ℝ}
    (hF : ∀ p : R3 × R3, F p ≠ 0 → ‖p.1‖ ≤ ρ ∧ ‖p.2‖ ≤ ρ) : HasCompactSupport F :=
  HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : R3) ρ).prod (isCompact_closedBall (0 : R3) ρ)) fun p hp => by
      obtain ⟨h1, h2⟩ := hF p hp
      exact ⟨by simpa using h1, by simpa using h2⟩

/-- **Factorisation of the pairing.** For `T, S` continuous and supported in `B̄(0, R₀)`:
`faceSpectral k σ (corr T S) ξ = (∫ T e^{ℓ}) · (∫ S e^{-ℓ})`. -/
theorem faceSpectral_corr (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) {T S : R3 → ℂ} (hT : Continuous T)
    (hS : Continuous S) {R₀ : ℝ} (hTs : tsupport T ⊆ Metric.closedBall 0 R₀)
    (hSs : tsupport S ⊆ Metric.closedBall 0 R₀) (ξ : R2) :
    faceSpectral k σ (corr T S) ξ =
      (∫ x, T x * faceWave k σ ξ x) * ∫ y, S y * faceWave k σ ξ (-y) := by
  have hW := continuous_faceWave k σ ξ
  have hT0 := eq_zero_of_tsupport hTs
  have hS0 := eq_zero_of_tsupport hSs
  have hint : Integrable (fun p : R3 × R3 => T p.2 * S (p.2 - p.1) * faceWave k σ ξ p.1)
      (volume.prod volume) := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (hasCompactSupport_prod_of (ρ := 2 * |R₀| + 2 * |R₀|) fun p hp => ?_)
    have hTp : ‖p.2‖ ≤ R₀ := not_lt.mp fun h => hp (by simp [hT0 _ h])
    have hSp : ‖p.2 - p.1‖ ≤ R₀ := not_lt.mp fun h => hp (by simp [hS0 _ h])
    have h1 : ‖p.1‖ ≤ ‖p.2‖ + ‖p.2 - p.1‖ := by
      have := norm_sub_le p.2 (p.2 - p.1)
      simp only [sub_sub_cancel] at this
      linarith
    have := le_abs_self R₀
    have := abs_nonneg R₀
    constructor <;> linarith
  rw [faceSpectral_eq_faceWave]
  simp only [corr, ← integral_mul_const]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have hsub := integral_sub_left_eq_self
    (fun y => S y * faceWave k σ ξ (t - y)) (volume : Measure R3) t
  simp only [sub_sub_cancel] at hsub
  calc ∫ z, T t * S (t - z) * faceWave k σ ξ z
      = T t * ∫ z, S (t - z) * faceWave k σ ξ z := by
        rw [← integral_const_mul]; congr 1; funext z; ring
    _ = T t * ∫ y, S y * faceWave k σ ξ (t - y) := by rw [hsub]
    _ = T t * faceWave k σ ξ t * ∫ y, S y * faceWave k σ ξ (-y) := by
        rw [mul_assoc, ← integral_const_mul (faceWave k σ ξ t)]
        congr 2; funext y; rw [faceWave_sub]; ring

/-- **Kernel side.** For `q` integrable on `B̄(0, 2R₀)` and `T, S` continuous, supported in
`B̄(0, R₀)`: `∫ q(z) corr T S z dz = ∫ T(x) ∫ q(x - y) S(y) dy dx`. -/
theorem integral_mul_corr {q : R3 → ℂ} {R₀ : ℝ} (hq : IntegrableOn q (Metric.closedBall 0 (2 * R₀)))
    {T S : R3 → ℂ} (hT : Continuous T) (hS : Continuous S)
    (hTs : tsupport T ⊆ Metric.closedBall 0 R₀) (hSs : tsupport S ⊆ Metric.closedBall 0 R₀) :
    ∫ z, q z * corr T S z = ∫ x, T x * ∫ y, q (x - y) * S y := by
  have hT0 := eq_zero_of_tsupport hTs
  have hS0 := eq_zero_of_tsupport hSs
  have hTc : HasCompactSupport T :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R₀)
      ((subset_tsupport _).trans hTs)
  obtain ⟨M, hM⟩ := hS.bounded_above_of_compact_support
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R₀)
      ((subset_tsupport _).trans hSs))
  obtain ⟨qB, hqB⟩ : ∃ qB : R3 → ℂ, qB = (Metric.closedBall (0 : R3) (2 * R₀)).indicator q :=
    ⟨_, rfl⟩
  have hqBi : Integrable qB := by
    rw [hqB]; exact (integrable_indicator_iff measurableSet_closedBall).mpr hq
  have hrepl : ∀ z t : R3, q z * (T t * S (t - z)) = qB z * (T t * S (t - z)) := fun z t => by
    by_cases hz : ‖z‖ ≤ 2 * R₀
    · rw [hqB, indicator_of_mem (by simpa using hz)]
    · by_cases ht : ‖t‖ ≤ R₀
      · simp [hS0 _ (norm_sub_gt_of_norm_gt ht (not_le.mp hz))]
      · simp [hT0 t (not_le.mp ht)]
  have hint : Integrable (fun p : R3 × R3 => qB p.1 * (T p.2 * S (p.2 - p.1)))
      (volume.prod volume) := by
    have hTi := (hT.integrable_of_hasCompactSupport (μ := volume) hTc).norm
    refine Integrable.mono' ((hqBi.norm.mul_prod hTi).mul_const M)
      ((hqBi.aestronglyMeasurable.comp_fst).mul (by fun_prop : Continuous fun p : R3 × R3 =>
        T p.2 * S (p.2 - p.1)).aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_mul]
    have := hM (p.2 - p.1)
    have h0 := norm_nonneg (qB p.1)
    have h1 := norm_nonneg (T p.2)
    calc ‖qB p.1‖ * (‖T p.2‖ * ‖S (p.2 - p.1)‖) ≤ ‖qB p.1‖ * (‖T p.2‖ * M) := by gcongr
      _ = ‖qB p.1‖ * ‖T p.2‖ * M := by ring
  simp only [corr, ← integral_const_mul, hrepl]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  have hsub := integral_sub_left_eq_self (fun z => q z * S (t - z)) (volume : Measure R3) t
  simp only [sub_sub_cancel] at hsub
  calc ∫ x, qB x * (T t * S (t - x)) = ∫ x, q x * (T t * S (t - x)) := by
        simp only [hrepl]
    _ = T t * ∫ x, q x * S (t - x) := by
        rw [← integral_const_mul]; congr 1; funext x; ring
    _ = T t * ∫ a, q (t - a) * S a := by rw [hsub]
    _ = ∫ a, T t * (q (t - a) * S a) := by rw [integral_const_mul]

theorem openCube_subset_ball {r a : ℝ} {χ : R3 → ℂ} (hχs : tsupport χ ⊆ Metric.ball 0 r)
    (hχa : ∀ y ∈ openCube a, χ y = 1) : openCube a ⊆ Metric.ball 0 r := fun y hy =>
  hχs (subset_tsupport _ (by simp [Function.mem_support, hχa y hy]))

/-- **NB-3b, product form.** Under the hypotheses of `cutoff_representation_faceDensity_of_free`,
for `T` continuous and `S ∈ C^∞`, both supported in `B̄(0, R₀)`, `0 ≤ R₀`, `2R₀ < a`:
`∫ T(x) ∫ q(x - y) S(y) dy dx =
   Σ_{i < 6} ∫_{ℝ²} faceDensity k a i q χ ξ · (∫ T e^{ℓᵢ,ξ}) · (∫ S e^{-ℓᵢ,ξ}) dξ`.
The kernel is a superposition of products of free waves `e^{ℓ(x)} e^{-ℓ(y)}` (each
`ℓ(x) = -2πi⟨ξ, (σᵢx)'⟩ + (σᵢx)₃ t(ξ)` solves `(Δ + k²) e^{ℓ} = 0`), with a density that depends
on neither `T` nor `S`. -/
theorem kernel_product_form_of_free {k : ℝ} (hk : 0 < k) {q : R3 → ℂ} {r : ℝ}
    (hq : IntegrableOn q (Metric.ball 0 r))
    (hfree : ∀ φ : R3 → ℂ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball 0 r → ∫ z, q z * (Δ φ z + (k : ℂ) ^ 2 * φ z) = 0)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ Metric.ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1)
    {T S : R3 → ℂ} (hT : Continuous T) (hS : ContDiff ℝ (↑(⊤ : ℕ∞)) S) {R₀ : ℝ}
    (hR₀ : 0 ≤ R₀) (hR₀a : 2 * R₀ < a) (hTs : tsupport T ⊆ Metric.closedBall 0 R₀)
    (hSs : tsupport S ⊆ Metric.closedBall 0 R₀) :
    ∫ x, T x * ∫ y, q (x - y) * S y = ∑ i : Fin 6, ∫ ξ : R2, faceDensity k a i q χ ξ *
      ((∫ x, T x * faceWave k (faceIso i) ξ x) * ∫ y, S y * faceWave k (faceIso i) ξ (-y)) := by
  have hSc : HasCompactSupport S :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R₀)
      ((subset_tsupport _).trans hSs)
  have hqB : IntegrableOn q (Metric.closedBall 0 (2 * R₀)) :=
    hq.mono_set ((closedBall_subset_openCube hR₀a).trans (openCube_subset_ball hχs hχa))
  rw [← integral_mul_corr hqB hT hS.continuous hTs hSs,
    cutoff_representation_faceDensity_of_free hk hq hfree hχ hχc hχs hχa
      (contDiff_corr hT hS hSc) (hasCompactSupport_corr hTs hSs) (by positivity) hR₀a
      (tsupport_corr_subset hTs hSs)]
  simp only [faceSpectral_corr k _ hT hS.continuous hTs hSs]

end Product

/-! ### Section 6: the Novikov kernel -/

section NovikovKernel

variable {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}

/-- **NB-3a for the Novikov kernel.** For `ζ · ζ = k²`, `k > 0`, the kernel `q = G_ζ - Φ_k`, a
cutoff `χ` supported in `B(0, r)`, `r < L/2`, equal to `1` on `(-a, a)³`, and `ψ` supported in
`B̄(0, R)`, `0 ≤ R < a`: `∫ q ψ` is a finite sum of absolutely convergent `ξ` integrals of the
densities `faceKer` (of `q ∂_jχ`, `q Δχ`; independent of `ψ` and of any contrast) against the
free-wave pairings `faceSpectral` of `ψ` and `∂_jψ`. -/
theorem novikovKernel_faceKer_representation {k : ℝ} (hk : 0 < k)
    (hζ : cdot ζ ζ = (k : ℂ) ^ 2) (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) {r : ℝ}
    (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ Metric.ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1)
    {ψ : R3 → ℂ} (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hψc : HasCompactSupport ψ) {R : ℝ}
    (hR : 0 ≤ R) (hRa : R < a) (hψs : tsupport ψ ⊆ Metric.closedBall 0 R) :
    ∫ x, (faddeevKernelR h hL x - helmholtzGreen3D k x) * ψ x =
      ∑ i : Fin 6, ∫ ξ : R2,
        (2 * ∑ j : Fin 3, faceKer k a i
            (fun y => (faddeevKernelR h hL y - helmholtzGreen3D k y) * dirDeriv e3 j χ y) ξ *
            faceSpectral k (faceIso i) (dirDeriv e3 j ψ) ξ +
          faceKer k a i (fun y => (faddeevKernelR h hL y - helmholtzGreen3D k y) * Δ χ y) ξ *
            faceSpectral k (faceIso i) ψ ξ) :=
  cutoff_representation_faceKer_of_free hk (integrableOn_novikovKernel_ball h hL hr hrL.le)
    (fun _ hφ hφc hφs =>
      faddeevKernelR_sub_green_helmholtz_free hk.ne' hζ h hL hr.le hrL hφ hφc hφs)
    hχ hχc hχs hχa hψ hψc hR hRa hψs

/-- **NB-3a for the Novikov kernel, one density per face.**
`∫ (G_ζ - Φ_k) ψ = Σ_{i < 6} ∫_{ℝ²} faceDensity k a i (G_ζ - Φ_k) χ ξ · faceSpectral k σᵢ ψ ξ dξ`;
the density depends on `ζ, k, L`, the frame and the cutoff only. -/
theorem novikovKernel_faceDensity_representation {k : ℝ} (hk : 0 < k)
    (hζ : cdot ζ ζ = (k : ℂ) ^ 2) (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) {r : ℝ}
    (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ Metric.ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1)
    {ψ : R3 → ℂ} (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hψc : HasCompactSupport ψ) {R : ℝ}
    (hR : 0 ≤ R) (hRa : R < a) (hψs : tsupport ψ ⊆ Metric.closedBall 0 R) :
    ∫ x, (faddeevKernelR h hL x - helmholtzGreen3D k x) * ψ x =
      ∑ i : Fin 6, ∫ ξ : R2,
        faceDensity k a i (fun y => faddeevKernelR h hL y - helmholtzGreen3D k y) χ ξ *
          faceSpectral k (faceIso i) ψ ξ :=
  cutoff_representation_faceDensity_of_free hk (integrableOn_novikovKernel_ball h hL hr hrL.le)
    (fun _ hφ hφc hφs =>
      faddeevKernelR_sub_green_helmholtz_free hk.ne' hζ h hL hr.le hrL hφ hφc hφs)
    hχ hχc hχs hχa hψ hψc hR hRa hψs

/-- **NB-3b for the Novikov kernel, product form.** For `ζ · ζ = k²`, `k > 0`, the kernel
`q = G_ζ - Φ_k`, a cutoff `χ` supported in `B(0, r)`, `r < L/2`, equal to `1` on `(-a, a)³`, and
`T` continuous, `S ∈ C^∞`, both supported in `B̄(0, R₀)`, `2R₀ < a`:
`∫ T(x) ∫ q(x - y) S(y) dy dx =
   Σ_{i < 6} ∫_{ℝ²} faceDensity k a i q χ ξ · (∫ T e^{ℓᵢ,ξ}) · (∫ S e^{-ℓᵢ,ξ}) dξ`. -/
theorem novikovKernel_product_form {k : ℝ} (hk : 0 < k)
    (hζ : cdot ζ ζ = (k : ℂ) ^ 2) (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) {r : ℝ}
    (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ Metric.ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1)
    {T S : R3 → ℂ} (hT : Continuous T) (hS : ContDiff ℝ (↑(⊤ : ℕ∞)) S) {R₀ : ℝ}
    (hR₀ : 0 ≤ R₀) (hR₀a : 2 * R₀ < a) (hTs : tsupport T ⊆ Metric.closedBall 0 R₀)
    (hSs : tsupport S ⊆ Metric.closedBall 0 R₀) :
    ∫ x, T x * ∫ y, (faddeevKernelR h hL (x - y) - helmholtzGreen3D k (x - y)) * S y =
      ∑ i : Fin 6, ∫ ξ : R2,
        faceDensity k a i (fun y => faddeevKernelR h hL y - helmholtzGreen3D k y) χ ξ *
          ((∫ x, T x * faceWave k (faceIso i) ξ x) *
            ∫ y, S y * faceWave k (faceIso i) ξ (-y)) :=
  kernel_product_form_of_free hk (integrableOn_novikovKernel_ball h hL hr hrL.le)
    (fun _ hφ hφc hφs =>
      faddeevKernelR_sub_green_helmholtz_free hk.ne' hζ h hL hr.le hrL hφ hφc hφs)
    hχ hχc hχs hχa hT hS hR₀ hR₀a hTs hSs

end NovikovKernel

end MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D
