/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D
public import MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN

/-!
# Novikov's kernel operator gives free Helmholtz fields; Herglotz pairings are far-field data (3D)

`NovikovVolumeEquation3D` writes the CGO data as the solution of
`V = e^{iζ·x} + Q_ζ(η U₀ V)` with `Q_ζ = G_ζ - G₀` (periodic Faddeev potential minus the
outgoing one). This file proves that `Q_ζ` maps every `L²(X)` source to a **free** Helmholtz
field near the scatterer: both potentials have the same distributional source, so their
difference solves `(Δ + k²) u = 0` with no right-hand side.

## Main results

1. `integral_mul_laplacian_eq`: `∫ E Δφ = ∫ (ΔE) φ` for `C²` functions `E` and `φ` with `φ`
   compactly supported (integration by parts twice in each coordinate).
2. `physPot_distributional`: `∫ G₀(ηF) (Δφ + k²φ) = -k² ∫_X η F φ` for every `C^∞` compactly
   supported `φ` (from `helmholtz_volumeRaw_distributional`).
3. `faddeevPot_distributional`: the same identity for the periodic Faddeev potential `G_ζ(ηF)`,
   for every test function supported in the box `Q_L(b)` (`L > 2R`). Route: change variables to
   the torus, test each Hähner mode `e^{iζ·x} φ_n` (an eigenfunction of `Δ + k²` with eigenvalue
   `-λ_n`) by parts, and transfer through the Fourier multiplier `λ_n⁻¹` (Parseval).
4. `novikovQ_distributional` and `novikovQ_weak_helmholtz_ball`: `Q_ζ(ηF)` is a weak solution of
   `(Δ + k²) u = 0` on the box, in particular on the open ball `B(0, L/2)`, an open
   neighbourhood of `closedBall 0 R`.

5. `physTotal_add`, `physTotal_smul`, `physTotal_herglotzL2`: the physical forward map `U₀` is
   linear on `L²(X)` incident fields, and on a finite Herglotz field
   `V = ∑_j g_j e^{ik⟨·,θ_j⟩}` it is the same superposition of physical total fields.
6. `herglotz_pairing_eq_farField`, `herglotz_double_pairing_eq_farField`: the pairings the Novikov
   equation needs are far-field data whenever both fields are finite plane-wave superpositions:
   `(k²/4π) ∫_X (∑_i d_i e^{-ik⟨·,ω_i⟩}) η U₀(∑_j g_j e^{ik⟨·,θ_j⟩}) = ∑_i ∑_j d_i g_j A(ω_i; θ_j)`.

## Not proved here

Smoothness of `Q_ζ(ηF)` (Weyl's lemma for `Δ + k²`); the statements are distributional. The
fields the Novikov equation feeds to `U₀` (`e^{iζ·x}` and `Q_ζ(η U₀ V)`) are free Helmholtz
fields near the ball but not finite plane-wave sums, so turning every coefficient into far-field
data still needs `L²(X)`-approximation of free fields by Herglotz fields (a Runge/Weck density
theorem) together with continuity of the pairings; that is the next rung.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D

open MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate ENNReal RealInnerProductSpace Laplacian

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.RellichVolumePotential3DND
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D

variable {X : Set R3}

/-! ### Section 1: integration by parts for the Laplacian -/

section IBP

/-- The standard orthonormal frame of `ℝ³`. -/
abbrev e3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ

theorem hasFDerivAt_dirDeriv (b : OrthonormalBasis (Fin 3) ℝ R3) (j : Fin 3) {f : R3 → ℂ}
    (hf : ContDiff ℝ 2 f) (x : R3) :
    HasFDerivAt (dirDeriv b j f)
      ((ContinuousLinearMap.apply ℝ ℂ (b j)).comp (fderiv ℝ (fderiv ℝ f) x)) x := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := (contDiff_succ_iff_fderiv.mp hf).2.2
  exact (ContinuousLinearMap.apply ℝ ℂ (b j)).hasFDerivAt.comp x
    (hf1.differentiable (by norm_num) x).hasFDerivAt

theorem fderiv_dirDeriv_apply (b : OrthonormalBasis (Fin 3) ℝ R3) (j : Fin 3) {f : R3 → ℂ}
    (hf : ContDiff ℝ 2 f) (x : R3) :
    fderiv ℝ (dirDeriv b j f) x (b j) = dirDeriv2 b j f x := by
  rw [(hasFDerivAt_dirDeriv b j hf x).fderiv]
  unfold dirDeriv2
  rw [iteratedFDeriv_two_apply]
  simp

theorem hasCompactSupport_dirDeriv (b : OrthonormalBasis (Fin 3) ℝ R3) (j : Fin 3)
    {f : R3 → ℂ} (hf : HasCompactSupport f) : HasCompactSupport (dirDeriv b j f) :=
  hf.fderiv_apply (𝕜 := ℝ) (b j)

theorem hasCompactSupport_dirDeriv2 (b : OrthonormalBasis (Fin 3) ℝ R3) (j : Fin 3)
    {f : R3 → ℂ} (hf : HasCompactSupport f) : HasCompactSupport (dirDeriv2 b j f) := by
  have h := (hf.iteratedFDeriv (𝕜 := ℝ) 2).comp_left
    (g := fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => R3) ℂ => T ![b j, b j])
    (by simp)
  exact h

/-- One coordinate of the symmetric integration by parts. -/
theorem integral_mul_dirDeriv2_eq (b : OrthonormalBasis (Fin 3) ℝ R3) (j : Fin 3)
    {E φ : R3 → ℂ} (hE : ContDiff ℝ 2 E) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ x, E x * dirDeriv2 b j φ x = ∫ x, dirDeriv2 b j E x * φ x := by
  have hc1 := hasCompactSupport_dirDeriv b j hφc
  have hc2 := hasCompactSupport_dirDeriv2 b j hφc
  have hEc := hE.continuous
  have hφc' := hφ.continuous
  have hdE := continuous_dirDeriv b j hE
  have hdφ := continuous_dirDeriv b j hφ
  have hd2E := continuous_dirDeriv2 b j hE
  have hd2φ := continuous_dirDeriv2 b j hφ
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hE1 : ContDiff ℝ 1 E := hE.of_le (by norm_num)
  -- first integration by parts: `f = E`, `g = ∂_j φ`
  have h1 : ∫ x, E x * fderiv ℝ (dirDeriv b j φ) x (b j) =
      -∫ x, fderiv ℝ E x (b j) * dirDeriv b j φ x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (hdE.mul hdφ |>.integrable_of_hasCompactSupport hc1.mul_left)
      (by
        have : (fun x => E x * fderiv ℝ (dirDeriv b j φ) x (b j)) =
            fun x => E x * dirDeriv2 b j φ x := funext fun x => by
          rw [fderiv_dirDeriv_apply b j hφ x]
        rw [this]
        exact (hEc.mul hd2φ).integrable_of_hasCompactSupport hc2.mul_left)
      ((hEc.mul hdφ).integrable_of_hasCompactSupport hc1.mul_left)
      (fun x _ => (hE1.differentiable (by norm_num)) x)
      (fun x _ => (hasFDerivAt_dirDeriv b j hφ x).differentiableAt)
  -- second integration by parts: `f = ∂_j E`, `g = φ`
  have h2 : ∫ x, dirDeriv b j E x * fderiv ℝ φ x (b j) =
      -∫ x, fderiv ℝ (dirDeriv b j E) x (b j) * φ x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (by
        have : (fun x => fderiv ℝ (dirDeriv b j E) x (b j) * φ x) =
            fun x => dirDeriv2 b j E x * φ x := funext fun x => by
          rw [fderiv_dirDeriv_apply b j hE x]
        rw [this]
        exact (hd2E.mul hφc').integrable_of_hasCompactSupport hφc.mul_left)
      ((hdE.mul hdφ).integrable_of_hasCompactSupport hc1.mul_left)
      ((hdE.mul hφc').integrable_of_hasCompactSupport hφc.mul_left)
      (fun x _ => (hasFDerivAt_dirDeriv b j hE x).differentiableAt)
      (fun x _ => (hφ1.differentiable (by norm_num)) x)
  have h1' : ∫ x, E x * dirDeriv2 b j φ x = -∫ x, dirDeriv b j E x * dirDeriv b j φ x := by
    have h := h1
    simp only [fderiv_dirDeriv_apply b j hφ] at h
    exact h
  have h2' : ∫ x, dirDeriv b j E x * dirDeriv b j φ x = -∫ x, dirDeriv2 b j E x * φ x := by
    have : ∫ x, fderiv ℝ (dirDeriv b j E) x (b j) * φ x = ∫ x, dirDeriv2 b j E x * φ x := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [fderiv_dirDeriv_apply b j hE x]
    rw [← this]
    exact h2
  rw [h1', h2', neg_neg]

theorem laplacian_eq_sum (f : R3 → ℂ) : Δ f = fun x => ∑ j : Fin 3, dirDeriv2 e3 j f x :=
  funext fun x => laplacian_eq_sum_dirDeriv2 e3 f x

theorem continuous_laplacian {f : R3 → ℂ} (hf : ContDiff ℝ 2 f) : Continuous (Δ f) := by
  rw [laplacian_eq_sum]
  exact continuous_finsetSum _ fun j _ => continuous_dirDeriv2 e3 j hf

theorem laplacian_eq_zero_of_notMem_tsupport {f : R3 → ℂ} {x : R3} (hx : x ∉ tsupport f) :
    Δ f x = 0 := by
  rw [(_root_.InnerProductSpace.laplacian_congr_nhds
      (notMem_tsupport_iff_eventuallyEq.mp hx)).eq_of_nhds, laplacian_eq_sum_dirDeriv2 e3]
  simp [dirDeriv2]

theorem hasCompactSupport_laplacian {f : R3 → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (Δ f) :=
  hf.mono' fun x hx => by
    by_contra h
    exact hx (laplacian_eq_zero_of_notMem_tsupport h)

/-- **Symmetric integration by parts:** `∫ E Δφ = ∫ (ΔE) φ` for `C²` functions, `φ` compactly
supported. -/
theorem integral_mul_laplacian_eq {E φ : R3 → ℂ} (hE : ContDiff ℝ 2 E) (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, E x * Δ φ x = ∫ x, Δ E x * φ x := by
  rw [laplacian_eq_sum φ, laplacian_eq_sum E]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum (f := fun j x => E x * dirDeriv2 e3 j φ x) _
      fun j _ => (hE.continuous.mul
      (continuous_dirDeriv2 e3 j hφ)).integrable_of_hasCompactSupport
      (hasCompactSupport_dirDeriv2 e3 j hφc).mul_left,
    integral_finsetSum (f := fun j x => dirDeriv2 e3 j E x * φ x) _
      fun j _ => ((continuous_dirDeriv2 e3 j hE).mul
      hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left]
  exact Finset.sum_congr rfl fun j _ => integral_mul_dirDeriv2_eq e3 j hE hφ hφc

/-- **Testing a Helmholtz eigenfunction:** if `(Δ + k²) E = -λ E`, then
`∫ E (Δφ + k²φ) = -λ ∫ E φ` for every compactly supported `C²` test function `φ`. -/
theorem integral_mul_helmholtz_of_eig {E φ : R3 → ℂ} (hE : ContDiff ℝ 2 E)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (k : ℝ) (lam : ℂ)
    (hEig : ∀ x, Δ E x + (k : ℂ) ^ 2 * E x = -lam * E x) :
    ∫ x, E x * (Δ φ x + (k : ℂ) ^ 2 * φ x) = -lam * ∫ x, E x * φ x := by
  have hi1 : Integrable (fun x => E x * Δ φ x) :=
    (hE.continuous.mul (continuous_laplacian hφ)).integrable_of_hasCompactSupport
      (hasCompactSupport_laplacian hφc).mul_left
  have hi2 : Integrable (fun x => E x * ((k : ℂ) ^ 2 * φ x)) :=
    (hE.continuous.mul (continuous_const.mul hφ.continuous)).integrable_of_hasCompactSupport
      (hφc.mul_left (f := fun _ => (k : ℂ) ^ 2)).mul_left
  have hi3 : Integrable (fun x => Δ E x * φ x) :=
    ((continuous_laplacian hE).mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
  have hi4 : Integrable (fun x => (k : ℂ) ^ 2 * E x * φ x) :=
    ((continuous_const.mul hE.continuous).mul hφ.continuous).integrable_of_hasCompactSupport
      hφc.mul_left
  calc ∫ x, E x * (Δ φ x + (k : ℂ) ^ 2 * φ x)
      = ∫ x, (E x * Δ φ x + E x * ((k : ℂ) ^ 2 * φ x)) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_); simp only; ring
    _ = (∫ x, E x * Δ φ x) + ∫ x, E x * ((k : ℂ) ^ 2 * φ x) := integral_add hi1 hi2
    _ = (∫ x, Δ E x * φ x) + ∫ x, (k : ℂ) ^ 2 * E x * φ x := by
        rw [integral_mul_laplacian_eq hE hφ hφc]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun x => ?_); simp only; ring
    _ = ∫ x, (Δ E x + (k : ℂ) ^ 2 * E x) * φ x := by
        rw [← integral_add hi3 hi4]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_); simp only; ring
    _ = -lam * ∫ x, E x * φ x := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only
        rw [hEig x]
        ring

end IBP

/-! ### Section 2: the outgoing potential `G₀(ηF)` -/

section Phys

theorem contDiff_two_of_top {φ : R3 → ℂ} (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) : ContDiff ℝ 2 φ :=
  hφ.of_le (WithTop.coe_le_coe.2 le_top)

/-- **Distributional equation of the outgoing potential:**
`∫ G₀(ηF) (Δφ + k²φ) = -k² ∫_X η F φ` for every smooth compactly supported `φ`. -/
theorem physPot_distributional (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {F : R3 → ℂ}
    (hF : MemLp F 2 ((volume : Measure R3).restrict X)) {φ : R3 → ℂ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hφc : HasCompactSupport φ) :
    ∫ x, physPot k η F x * (Δ φ x + (k : ℂ) ^ 2 * φ x) =
      -((k : ℂ) ^ 2) * ∫ y in X, η y * F y * φ y := by
  let φS : SchwartzMap R3 ℂ := hφc.toSchwartzMap hφ
  have hcoe : (φS : R3 → ℂ) = φ := rfl
  have hd := helmholtz_volumeRaw_distributional k hR hXsub (srcOf hX η F hF) (oneX X) φS
  simp only [SchwartzMap.laplacian_apply, hcoe] at hd
  have hL : ∫ x, physPot k η F x * (Δ φ x + (k : ℂ) ^ 2 * φ x) =
      ∫ x, helmholtzVolumeRaw k (srcOf hX η F hF) (oneX X) x * (Δ φ x + (k : ℂ) ^ 2 * φ x) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [physPot_eq_raw k hX η hF x]
  have hR' : ∫ y in X, ((srcOf hX η F hF : SupportedL2 X hX) : L2R 3) y * oneX X y * φ y =
      ∫ y in X, η y * F y * φ y := by
    refine integral_congr_ae ?_
    filter_upwards [srcOf_ae hX η hF] with y hy
    rw [hy]
  rw [hL, hd, hR']

end Phys

/-! ### Section 3: the periodic Faddeev potential `G_ζ(ηF)` -/

section Faddeev

theorem integral_eq_setIntegral_box {b : OrthonormalBasis (Fin 3) ℝ R3} {L : ℝ} {f : R3 → ℂ}
    (hf : ∀ x, x ∉ boxSet b L → f x = 0) :
    ∫ x, f x = ∫ x in boxSet b L, f x :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero hf).symm

/-- **Distributional equation of the periodic Faddeev potential:** for every smooth test function
supported in the box `Q_L(b)`, `∫ G_ζ(ηF) (Δφ + k²φ) = -k² ∫_X η F φ`. -/
theorem faddeevPot_distributional {k : ℝ} (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {ζ : ComplexVec3}
    (hζ : cdot ζ ζ = (k : ℂ) ^ 2) {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}
    (hadm : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (hRL : 2 * R < L) {F : R3 → ℂ}
    (hF : MemLp F 2 ((volume : Measure R3).restrict X)) {φ : R3 → ℂ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (hφb : tsupport φ ⊆ boxSet b L) :
    ∫ x, faddeevPot k X η ζ b hadm hL F x * (Δ φ x + (k : ℂ) ^ 2 * φ x) =
      -((k : ℂ) ^ 2) * ∫ y in X, η y * F y * φ y := by
  set μ := torusMeasure3 with hμ
  have hXbox : X ⊆ boxSet b L := hXsub.trans (closedBall_subset_boxSet hRL b)
  have hL3 : ((L ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos hL 3).ne'
  obtain ⟨ψ, hψ⟩ : ∃ ψ : R3 → ℂ, ψ = fun x => Δ φ x + (k : ℂ) ^ 2 * φ x := ⟨_, rfl⟩
  have hψc : Continuous ψ := by
    rw [hψ]; exact (continuous_laplacian hφ).add (continuous_const.mul hφ.continuous)
  have hψcs : HasCompactSupport ψ := by
    rw [hψ]
    exact (hasCompactSupport_laplacian hφc).add (hφc.mul_left (f := fun _ => (k : ℂ) ^ 2))
  have hφ0 : ∀ x, x ∉ boxSet b L → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hφb h)
  have hψ0 : ∀ x, x ∉ boxSet b L → ψ x = 0 := fun x hx => by
    have h : x ∉ tsupport φ := fun h => hx (hφb h)
    simp only [hψ]
    rw [laplacian_eq_zero_of_notMem_tsupport h, image_eq_zero_of_notMem_tsupport h]
    ring
  obtain ⟨Cψ, hCψ⟩ := ((continuous_cgoPlaneWave ζ).mul hψc).bounded_above_of_compact_support
    hψcs.mul_left
  obtain ⟨Cφ, hCφ⟩ :=
    ((continuous_cgoPlaneWave ζ).mul hφ.continuous).bounded_above_of_compact_support hφc.mul_left
  have hmeasE : Measurable (fun x => cgoPlaneWave ζ x * halfPhase b L x) :=
    (continuous_cgoPlaneWave ζ).measurable.mul (measurable_halfPhase b L)
  -- the test pair on the torus
  obtain ⟨A, hA⟩ : ∃ A : UnitAddTorus (Fin 3) → ℂ, A = fun τ =>
      cgoPlaneWave ζ (torusToBox b L τ) * halfPhase b L (torusToBox b L τ) *
        ψ (torusToBox b L τ) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : UnitAddTorus (Fin 3) → ℂ, K = fun τ =>
      -(cgoPlaneWave ζ (torusToBox b L τ) * halfPhase b L (torusToBox b L τ) *
        φ (torusToBox b L τ)) := ⟨_, rfl⟩
  have hAmem : MemLp A 2 μ := by
    refine MemLp.of_bound ?_ Cψ (Eventually.of_forall fun τ => ?_)
    · rw [hA]
      exact ((hmeasE.mul hψc.measurable).comp (measurable_torusToBox b L)).aestronglyMeasurable
    · simp only [hA]
      rw [norm_mul, norm_mul, norm_halfPhase, mul_one, ← norm_mul]
      exact hCψ _
  have hKmem : MemLp K 2 μ := by
    refine MemLp.of_bound ?_ Cφ (Eventually.of_forall fun τ => ?_)
    · rw [hK]
      exact ((hmeasE.mul hφ.continuous.measurable).comp
        (measurable_torusToBox b L)).neg.aestronglyMeasurable
    · simp only [hK]
      rw [norm_neg, norm_mul, norm_mul, norm_halfPhase, mul_one, ← norm_mul]
      exact hCφ _
  have hmode : ∀ n, ∫ τ, UnitAddTorus.mFourier n τ * A τ ∂μ =
      faddeevEigG ζ b L n * ∫ τ, UnitAddTorus.mFourier n τ * K τ ∂μ := by
    intro n
    obtain ⟨En, hEn⟩ : ∃ En : R3 → ℂ, En = fun y => cgoPlaneWave ζ y * shiftedMode b L n y :=
      ⟨_, rfl⟩
    have hEnS : ContDiff ℝ 2 En := by
      rw [hEn]; exact (contDiff_cgoPlaneWave_mul_shiftedMode ζ b L n).of_le
        (WithTop.coe_le_coe.2 le_top)
    have hEnc : Continuous En := hEnS.continuous
    have hAn : ∫ τ, UnitAddTorus.mFourier n τ * A τ ∂μ =
        (L ^ 3)⁻¹ • ∫ y, En y * ψ y := by
      have hpt : ∀ τ, UnitAddTorus.mFourier n τ * A τ =
          (fun y => En y * ψ y) (torusToBox b L τ) := by
        intro τ
        simp only [hA, hEn, shiftedMode_torusToBox hL]
        ring
      simp_rw [hpt]
      rw [integral_torusToBox b hL (f := fun y => En y * ψ y)
          (hEnc.mul hψc).aestronglyMeasurable,
        ← integral_eq_setIntegral_box (fun x hx => by simp only [hψ0 x hx, mul_zero])]
    have hKn : ∫ τ, UnitAddTorus.mFourier n τ * K τ ∂μ =
        (L ^ 3)⁻¹ • -∫ y, En y * φ y := by
      have hpt : ∀ τ, UnitAddTorus.mFourier n τ * K τ =
          (fun y => -(En y * φ y)) (torusToBox b L τ) := by
        intro τ
        simp only [hK, hEn, shiftedMode_torusToBox hL]
        ring
      simp_rw [hpt]
      rw [integral_torusToBox b hL (f := fun y => -(En y * φ y))
          (hEnc.mul hφ.continuous).neg.aestronglyMeasurable,
        ← integral_eq_setIntegral_box (f := fun y => -(En y * φ y))
          (fun x hx => by simp only [hφ0 x hx, mul_zero, neg_zero]),
        integral_neg]
    have hEig := integral_mul_helmholtz_of_eig hEnS hφ hφc k (faddeevEigG ζ b L n)
      (fun x => by rw [hEn]; exact helmholtz_planeWave_mul_shiftedModeG ζ b hζ L n x)
    simp only [hψ] at hAn
    rw [hAn, hKn, hEig, Complex.real_smul, Complex.real_smul]
    ring
  set f := faddeevSrc k X η ζ b L F with hf
  set g := faddeevTorusOpG ζ b hadm hL f with hg
  have hPars := integral_mul_faddeevTorusOpG hadm hL hAmem hKmem hmode f
  -- left side: back to the box
  have hgbox : AEStronglyMeasurable (fun x => g (boxToTorus b L x))
      ((volume : Measure R3).restrict (boxSet b L)) :=
    (memLp_comp_boxToTorus hL (Lp.memLp g)).aestronglyMeasurable
  have hLHS : ∫ x, faddeevPot k X η ζ b hadm hL F x * ψ x =
      ((L ^ 3 : ℝ) : ℂ) * ∫ τ, A τ * g τ ∂μ := by
    have hpt : ∀ τ, A τ * g τ =
        (fun x => faddeevPot k X η ζ b hadm hL F x * ψ x) (torusToBox b L τ) := by
      intro τ
      simp only [hA, faddeevPot, boxToTorus_torusToBox hL, ← hg, ← hf]
      ring
    simp_rw [hpt]
    rw [integral_torusToBox b hL (f := fun x => faddeevPot k X η ζ b hadm hL F x * ψ x)
        ((hmeasE.aestronglyMeasurable.restrict.mul hgbox).mul hψc.aestronglyMeasurable.restrict),
      ← integral_eq_setIntegral_box (fun x hx => by simp only [hψ0 x hx, mul_zero]),
      Complex.real_smul, ← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ hL3, one_mul]
  -- right side: the source
  have hRHS : ∫ τ, K τ * f τ ∂μ =
      ((L ^ 3)⁻¹ : ℝ) • (-((k : ℂ) ^ 2) * ∫ y in X, η y * F y * φ y) := by
    have hpt : ∀ᵐ τ ∂μ, K τ * f τ =
        (fun y => -((k : ℂ) ^ 2) * X.indicator (fun y => η y * F y * φ y) y)
          (torusToBox b L τ) := by
      filter_upwards [faddeevSrc_coeFn k hX hXsub η ζ b hL hF] with τ hτ
      rw [hτ]
      have hH := halfPhase_mul_conj b L (torusToBox b L τ)
      have hE := cgoPlaneWave_negVec_mul ζ (torusToBox b L τ)
      by_cases hx : torusToBox b L τ ∈ X
      · simp only [hK, faddeevSrcFun, Set.indicator_of_mem hx]
        push_cast
        linear_combination (-((k : ℂ) ^ 2 * (η (torusToBox b L τ) * F (torusToBox b L τ)) *
          φ (torusToBox b L τ)) * halfPhase b L (torusToBox b L τ) *
          conj (halfPhase b L (torusToBox b L τ))) * hE +
          (-((k : ℂ) ^ 2 * (η (torusToBox b L τ) * F (torusToBox b L τ)) *
            φ (torusToBox b L τ))) * hH
      · simp only [hK, faddeevSrcFun, Set.indicator_of_notMem hx]
        ring
    have hmeasX : AEStronglyMeasurable (X.indicator fun y => η y * F y * φ y)
        ((volume : Measure R3).restrict (boxSet b L)) :=
      aestronglyMeasurable_indicator_box hX hXbox
        (((Lp.aestronglyMeasurable η).mul hF.aestronglyMeasurable).mul
          hφ.continuous.aestronglyMeasurable)
    rw [integral_congr_ae hpt, integral_torusToBox b hL
      (f := fun y => -((k : ℂ) ^ 2) * X.indicator (fun y => η y * F y * φ y) y)
      (aestronglyMeasurable_const.mul hmeasX), integral_const_mul,
      setIntegral_indicator hX, Set.inter_eq_right.mpr hXbox]
  simp only [hψ] at hLHS
  rw [hLHS, hPars, hRHS, Complex.real_smul, ← mul_assoc, Complex.ofReal_inv,
    mul_inv_cancel₀ hL3, one_mul]

end Faddeev

/-! ### Section 4: `Q_ζ(ηF)` is a free Helmholtz field near the ball -/

section Free

theorem integrable_faddeevPot_mul {k : ℝ} (η : LInfR3 X) {ζ : ComplexVec3}
    {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ} (hadm : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) {F : R3 → ℂ} {ψ : R3 → ℂ} (hψc : Continuous ψ) (hψcs : HasCompactSupport ψ)
    (hψb : tsupport ψ ⊆ boxSet b L) :
    Integrable (fun x => faddeevPot k X η ζ b hadm hL F x * ψ x) := by
  set T := tsupport ψ
  have hT : IsCompact T := hψcs
  have hTfin : volume T ≠ ⊤ := hT.measure_lt_top.ne
  have : IsFiniteMeasure ((volume : Measure R3).restrict T) := isFiniteMeasure_restrict.mpr hTfin
  set g := faddeevTorusOpG ζ b hadm hL (faddeevSrc k X η ζ b L F)
  have hg2 : MemLp (fun x => g (boxToTorus b L x)) 2 ((volume : Measure R3).restrict T) :=
    (memLp_comp_boxToTorus hL (Lp.memLp g)).mono_measure (Measure.restrict_mono hψb le_rfl)
  obtain ⟨C, hC⟩ := ((continuous_cgoPlaneWave ζ).mul hψc).bounded_above_of_compact_support
    hψcs.mul_left
  have hint : IntegrableOn (fun x => faddeevPot k X η ζ b hadm hL F x * ψ x) T := by
    have h1 : Integrable (fun x => g (boxToTorus b L x)) ((volume : Measure R3).restrict T) :=
      hg2.integrable (by norm_num)
    have h2 := h1.bdd_mul (c := C)
      (f := fun x => cgoPlaneWave ζ x * halfPhase b L x * ψ x)
      (((continuous_cgoPlaneWave ζ).measurable.mul (measurable_halfPhase b L)).mul
        hψc.measurable).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [norm_mul, norm_mul, norm_halfPhase, mul_one, ← norm_mul]; exact hC x)
    refine h2.congr (Eventually.of_forall fun x => ?_)
    simp only [faddeevPot]
    ring
  exact hint.integrable_of_forall_notMem_eq_zero fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

theorem integrable_physPot_mul (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {F : R3 → ℂ}
    (hF : MemLp F 2 ((volume : Measure R3).restrict X)) {ψ : R3 → ℂ} (hψc : Continuous ψ)
    (hψcs : HasCompactSupport ψ) :
    Integrable (fun x => physPot k η F x * ψ x) := by
  obtain ⟨R₁, hR₁⟩ := (hψcs : IsCompact (tsupport ψ)).isBounded.subset_closedBall (0 : R3)
  set R' := max R R₁
  have hR' : 0 < R' := lt_max_of_lt_left hR
  have hXsub' : X ⊆ closedBall (0 : R3) R' := hXsub.trans (closedBall_subset_closedBall
    (le_max_left _ _))
  set h := srcOf hX η F hF
  set CW : ℝ := k ^ 2 * (Real.sqrt (R' / (2 * Real.pi)) * ‖h‖ * ‖oneX X‖)
  set T := tsupport ψ
  have hψi : Integrable ψ := hψc.integrable_of_hasCompactSupport hψcs
  have hfun : physPot k η F = helmholtzVolumeRaw k h (oneX X) :=
    funext (physPot_eq_raw k hX η hF)
  have hint : IntegrableOn (fun x => physPot k η F x * ψ x) T := by
    rw [hfun]
    refine hψi.integrableOn.bdd_mul (c := CW)
      (aestronglyMeasurable_helmholtzVolumeRaw_volume k h (oneX X)).restrict ?_
    filter_upwards [ae_restrict_mem (isClosed_tsupport ψ).measurableSet] with x hx
    have hxR : ‖x‖ ≤ R' := by
      have := hR₁ hx
      rw [mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_right _ _)
    exact helmholtzVolumeRaw_norm_le_of_norm_le k hR' hXsub' h (oneX X) hxR
  exact hint.integrable_of_forall_notMem_eq_zero fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

/-- **`Q_ζ(ηF)` solves the free Helmholtz equation in the box:** for every smooth test function
`φ` supported in `Q_L(b)`, `∫ Q_ζ(ηF) (Δφ + k²φ) = 0`. The sources of `G_ζ(ηF)` and `G₀(ηF)`
cancel exactly. -/
theorem novikovQ_distributional {k : ℝ} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {ζ : ComplexVec3}
    (hζ : cdot ζ ζ = (k : ℂ) ^ 2) {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}
    (hadm : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (hRL : 2 * R < L) {F : R3 → ℂ}
    (hF : MemLp F 2 ((volume : Measure R3).restrict X)) {φ : R3 → ℂ}
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hφc : HasCompactSupport φ) (hφb : tsupport φ ⊆ boxSet b L) :
    ∫ x, novikovQ k X η ζ b hadm hL F x * (Δ φ x + (k : ℂ) ^ 2 * φ x) = 0 := by
  have hφ2 := contDiff_two_of_top hφ
  obtain ⟨ψ, hψ⟩ : ∃ ψ : R3 → ℂ, ψ = fun x => Δ φ x + (k : ℂ) ^ 2 * φ x := ⟨_, rfl⟩
  have hψc : Continuous ψ := by
    rw [hψ]; exact (continuous_laplacian hφ2).add (continuous_const.mul hφ.continuous)
  have hψcs : HasCompactSupport ψ := by
    rw [hψ]
    exact (hasCompactSupport_laplacian hφc).add (hφc.mul_left (f := fun _ => (k : ℂ) ^ 2))
  have hψsub : tsupport ψ ⊆ tsupport φ := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)
    by_contra h
    apply hx
    simp only [hψ]
    rw [laplacian_eq_zero_of_notMem_tsupport h, image_eq_zero_of_notMem_tsupport h]
    ring
  have h1 := integrable_faddeevPot_mul (k := k) η hadm hL (F := F) hψc hψcs (hψsub.trans hφb)
  have h2 := integrable_physPot_mul k hX hR hXsub η hF hψc hψcs
  have hsplit : ∫ x, novikovQ k X η ζ b hadm hL F x * ψ x =
      (∫ x, faddeevPot k X η ζ b hadm hL F x * ψ x) - ∫ x, physPot k η F x * ψ x := by
    rw [← integral_sub h1 h2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [novikovQ]
    ring
  simp only [hψ] at hsplit
  rw [hsplit, faddeevPot_distributional hX hXsub η hζ hadm hL hRL hF hφ2 hφc hφb,
    physPot_distributional k hX hR hXsub η hF hφ hφc, sub_self]

theorem ball_subset_boxSet (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) :
    ball (0 : R3) (L / 2) ⊆ boxSet b L := by
  intro x hx j
  rw [mem_ball, dist_zero_right] at hx
  have habs : |⟪b j, x⟫| < L / 2 :=
    calc |⟪b j, x⟫| ≤ ‖b j‖ * ‖x‖ := abs_real_inner_le_norm (b j) x
      _ = ‖x‖ := by rw [b.orthonormal.1 j, one_mul]
      _ < L / 2 := hx
  rw [abs_lt] at habs
  exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

theorem closedBall_subset_ball_half {R L : ℝ} (hRL : 2 * R < L) :
    closedBall (0 : R3) R ⊆ ball (0 : R3) (L / 2) :=
  closedBall_subset_ball (by linarith)

/-- **Free Helmholtz field on an open neighbourhood of the ball:** `Q_ζ(ηF)` is a weak solution of
`(Δ + k²) u = 0` on the open ball `B(0, L/2) ⊇ closedBall 0 R`, for every `L²` source `F`. -/
theorem novikovQ_weak_helmholtz_ball {k : ℝ} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {ζ : ComplexVec3}
    (hζ : cdot ζ ζ = (k : ℂ) ^ 2) {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}
    (hadm : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (hRL : 2 * R < L) {F : R3 → ℂ}
    (hF : MemLp F 2 ((volume : Measure R3).restrict X)) :
    IsOpen (ball (0 : R3) (L / 2)) ∧ closedBall (0 : R3) R ⊆ ball (0 : R3) (L / 2) ∧
      ∀ φ : R3 → ℂ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
        tsupport φ ⊆ ball (0 : R3) (L / 2) →
        ∫ x, novikovQ k X η ζ b hadm hL F x * (Δ φ x + (k : ℂ) ^ 2 * φ x) = 0 :=
  ⟨isOpen_ball, closedBall_subset_ball_half hRL, fun _ hφ hφc hφb =>
    novikovQ_distributional hX hR hXsub η hζ hadm hL hRL hF hφ hφc
      (hφb.trans (ball_subset_boxSet b L))⟩

end Free

/-! ### Section 5: plane-wave superpositions are read off the far field -/

section FarField

variable {k : ℝ} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
  (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)

theorem physPot_const_mul (a : ℂ) (F : R3 → ℂ) (x : R3) :
    physPot k η (fun y => a * F y) x = a * physPot k η F x := by
  unfold physPot
  have h : ∫ y in X, helmholtzGreen3D k (x - y) * (η y * (a * F y)) =
      a * ∫ y in X, helmholtzGreen3D k (x - y) * (η y * F y) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    ring
  rw [h]
  ring

theorem physPot_zero (x : R3) : physPot k η (fun _ => (0 : ℂ)) x = 0 := by
  simp [physPot]

/-- `U₀` is additive. -/
theorem physTotal_add
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (V₁ V₂ : L2X X) :
    physTotal k hX hR hXsub η (V₁ + V₂) =ᵐ[(volume : Measure R3).restrict X]
      fun x => physTotal k hX hR hXsub η V₁ x + physTotal k hX hR hXsub η V₂ x := by
  have h₁ := memLp_physTotal k hX hR hXsub η V₁
  have h₂ := memLp_physTotal k hX hR hXsub η V₂
  refine physTotal_eq_of_ls hX hR hXsub η hunit _
    (W := fun x => physTotal k hX hR hXsub η V₁ x + physTotal k hX hR hXsub η V₂ x)
    (h₁.add h₂) ?_
  filter_upwards [ae_restrict_mem hX, Lp.coeFn_add V₁ V₂, physTotal_ls hX hR hXsub η hunit V₁,
    physTotal_ls hX hR hXsub η hunit V₂] with x hx h0 h1 h2
  rw [h0, Pi.add_apply, physPot_add k hX hR hXsub η h₁ h₂ hx, h1, h2]
  ring

/-- `U₀` is homogeneous. -/
theorem physTotal_smul
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (a : ℂ) (V : L2X X) :
    physTotal k hX hR hXsub η (a • V) =ᵐ[(volume : Measure R3).restrict X]
      fun x => a * physTotal k hX hR hXsub η V x := by
  have h₁ := memLp_physTotal k hX hR hXsub η V
  refine physTotal_eq_of_ls hX hR hXsub η hunit _
    (W := fun x => a * physTotal k hX hR hXsub η V x) (h₁.const_mul a) ?_
  filter_upwards [Lp.coeFn_smul a V, physTotal_ls hX hR hXsub η hunit V] with x h0 h1
  rw [h0, Pi.smul_apply, smul_eq_mul, physPot_const_mul η a, h1]
  ring

theorem physTotal_zero
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η))) :
    physTotal k hX hR hXsub η 0 =ᵐ[(volume : Measure R3).restrict X] fun _ => 0 := by
  refine physTotal_eq_of_ls hX hR hXsub η hunit _ (W := fun _ => (0 : ℂ)) MemLp.zero' ?_
  filter_upwards [Lp.coeFn_zero ℂ 2 ((volume : Measure R3).restrict X)] with x h0
  rw [h0, physPot_zero η x]
  simp

/-- A finite Herglotz incident field `∑_{j ∈ S} g_j e^{ik⟨·,θ_j⟩}` in `L²(X)`. -/
def herglotzL2 (k : ℝ) {ι : Type*} (S : Finset ι) (θ : ι → R3) (g : ι → ℂ)
    (hXsub : X ⊆ closedBall (0 : R3) R) : L2X X :=
  ∑ j ∈ S, g j • planeWaveL2 k (θ j) hXsub

/-- **`U₀` on a finite Herglotz field is the same superposition of physical total fields.** -/
theorem physTotal_herglotzL2
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    {ι : Type*} (S : Finset ι) (θ : ι → R3) (g : ι → ℂ) :
    physTotal k hX hR hXsub η (herglotzL2 k S θ g hXsub) =ᵐ[(volume : Measure R3).restrict X]
      fun x => ∑ j ∈ S, g j *
        totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) (θ j) x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [herglotzL2, Finset.sum_empty]
    exact physTotal_zero hX hR hXsub η hunit
  | insert j S hj ih =>
    simp only [herglotzL2] at ih ⊢
    rw [Finset.sum_insert hj]
    filter_upwards [physTotal_add hX hR hXsub η hunit (g j • planeWaveL2 k (θ j) hXsub)
        (∑ i ∈ S, g i • planeWaveL2 k (θ i) hXsub),
      physTotal_smul hX hR hXsub η hunit (g j) (planeWaveL2 k (θ j) hXsub),
      physTotal_planeWaveL2 hX hR hXsub η hunit (θ j), ih] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4, Finset.sum_insert hj]

theorem norm_exp_neg_I_mul (k : ℝ) (y ω : R3) :
    ‖Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

theorem integrable_farFieldPairing (V : L2X X) (ω : R3) :
    Integrable (fun y => Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) *
      (η y * physTotal k hX hR hXsub η V y)) ((volume : Measure R3).restrict X) := by
  have := isFiniteMeasure_restrict_X hXsub
  have hU := (memLp_physTotal k hX hR hXsub η V).integrable (by norm_num)
  have hmeas : AEStronglyMeasurable
      (fun y => Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * η y)
      ((volume : Measure R3).restrict X) := by
    refine (Continuous.aestronglyMeasurable ?_).mul (Lp.aestronglyMeasurable η)
    fun_prop
  refine (hU.bdd_mul (c := ‖η‖) hmeas ?_).congr (Eventually.of_forall fun y => ?_)
  · filter_upwards [ae_norm_le_LInfR3_norm η] with y hy
    rw [norm_mul, norm_exp_neg_I_mul, one_mul]
    exact hy
  · simp only
    ring

/-- **Finite Herglotz pairings are far-field data:** for a test direction `ω` and a finite
Herglotz incident field `V = ∑_j g_j e^{ik⟨·,θ_j⟩}`,
`(k²/4π) ∫_X e^{-ik⟨y,ω⟩} η (U₀ V) = ∑_j g_j A(ω; θ_j)`. -/
theorem herglotz_pairing_eq_farField
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    {ι : Type*} (S : Finset ι) (θ : ι → R3) (g : ι → ℂ) (ω : R3) :
    ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * ∫ y in X,
        Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) *
          (η y * physTotal k hX hR hXsub η (herglotzL2 k S θ g hXsub) y) =
      ∑ j ∈ S, g j * farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η)
        (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) (θ j)) ω := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [herglotzL2, Finset.sum_empty]
    have h0 : ∫ y in X, Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) *
        (η y * physTotal k hX hR hXsub η 0 y) = 0 := by
      rw [← integral_zero R3 ℂ]
      refine integral_congr_ae ?_
      filter_upwards [physTotal_zero hX hR hXsub η hunit] with y hy
      rw [hy]; simp
    rw [h0, mul_zero]
  | insert j S hj ih =>
    have hH : herglotzL2 k (insert j S) θ g hXsub =
        g j • planeWaveL2 k (θ j) hXsub + herglotzL2 k S θ g hXsub := by
      simp only [herglotzL2]
      rw [Finset.sum_insert hj]
    have hsplit : (∫ y in X, Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) *
          (η y * physTotal k hX hR hXsub η (herglotzL2 k (insert j S) θ g hXsub) y)) =
        g j * (∫ y in X, Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) *
          (η y * physTotal k hX hR hXsub η (planeWaveL2 k (θ j) hXsub) y)) +
        ∫ y in X, Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) *
          (η y * physTotal k hX hR hXsub η (herglotzL2 k S θ g hXsub) y) := by
      rw [← integral_const_mul, ← integral_add
        ((integrable_farFieldPairing hX hR hXsub η (planeWaveL2 k (θ j) hXsub) ω).const_mul
          (g j))
        (integrable_farFieldPairing hX hR hXsub η (herglotzL2 k S θ g hXsub) ω), hH]
      refine integral_congr_ae ?_
      filter_upwards [physTotal_add hX hR hXsub η hunit (g j • planeWaveL2 k (θ j) hXsub)
          (herglotzL2 k S θ g hXsub),
        physTotal_smul hX hR hXsub η hunit (g j) (planeWaveL2 k (θ j) hXsub)] with y h1 h2
      rw [h1, h2]
      ring
    rw [hsplit, mul_add, ih, Finset.sum_insert hj,
      farField_eq_physTotal_pairing hX hR hXsub η hunit (θ j) ω]
    ring

/-- **Two-sided finite Herglotz pairings are far-field data:** with test field
`w = ∑_i d_i e^{-ik⟨·,ω_i⟩}` and incident field `V = ∑_j g_j e^{ik⟨·,θ_j⟩}`,
`(k²/4π) ∫_X w η (U₀ V) = ∑_i ∑_j d_i g_j A(ω_i; θ_j)`. -/
theorem herglotz_double_pairing_eq_farField
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    {ι κ : Type*} (T : Finset κ) (ω : κ → R3) (d : κ → ℂ)
    (S : Finset ι) (θ : ι → R3) (g : ι → ℂ) :
    ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * ∫ y in X,
        (∑ i ∈ T, d i * Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω i⟫ : ℂ)))) *
          (η y * physTotal k hX hR hXsub η (herglotzL2 k S θ g hXsub) y) =
      ∑ i ∈ T, ∑ j ∈ S, d i * g j * farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η)
        (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) (θ j)) (ω i) := by
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ =>
    ((integrable_farFieldPairing hX hR hXsub η (herglotzL2 k S θ g hXsub) (ω i)).const_mul
      (d i)).congr (Eventually.of_forall fun y => by simp only; ring),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := herglotz_pairing_eq_farField hX hR hXsub η hunit S θ g (ω i)
  have hc : ∫ y in X, d i * Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω i⟫ : ℂ))) *
      (η y * physTotal k hX hR hXsub η (herglotzL2 k S θ g hXsub) y) =
      d i * ∫ y in X, Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω i⟫ : ℂ))) *
        (η y * physTotal k hX hR hXsub η (herglotzL2 k S θ g hXsub) y) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    ring
  rw [hc, mul_left_comm, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end FarField

end MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D
