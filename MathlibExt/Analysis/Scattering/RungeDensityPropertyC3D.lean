/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
public import MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
public import MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
public import MathlibExt.Analysis.Scattering.RellichVolumePotential3DND

/-!
# Runge Density in Dual Form and Ramm's Property C (3D)

`PlaneWaveFarFieldToCGOData3D` reduces uniqueness from physical plane-wave far-field data to
Ramm's Property C (`RammPropertyC`: products of total fields of the two contrasts are complete in
`L^∞(X)`), and `CGOProductsCompleteness3D` proves that products of Faddeev–Hähner CGO solutions
are complete. The missing link is **Runge density**: total fields of plane waves approximate the
CGO solutions on the scatterer. This file proves it in the dual (Hahn–Banach) form that
Property C needs, and with it proves Property C itself.

## Main results

1. **Dual Runge density (`integral_mul_cgoWaveR_eq_zero`):** let `η ∈ L^∞(X)` be non-resonant at
   `k > 0` (`IsUnit (1 - G η)`). If `g ∈ L²(X)` is orthogonal, `∫_X g u^θ = 0`, to the total
   fields `u^θ = (1 - G η)⁻¹ e^{i k ⟨·, θ⟩}` of ALL unit plane waves, then `g` is orthogonal to
   every Faddeev–Hähner CGO solution `w = e^{iζ·x} (1 + e^{iπ⟨b₂, x⟩/L} r)` of the same contrast
   (`ζ · ζ = k²`, `ζ` admissible for the frame `b`, box `L > 2R`, `r = cgoRemainderG`).
2. **Ramm's Property C (`rammPropertyC_holds`):** for every pair of non-resonant bounded contrasts
   at `k > 0`, `RammPropertyC` holds. Applying item 1 twice moves the orthogonality from
   `u₂^ω u₁^θ` to `w₂ w₁`; `eq_zero_of_cgoProducts_orthogonal` then gives `f = 0`.
3. **Plane-wave uniqueness without a Property C hypothesis (`planeWave_farField_uniqueness`,
   `planeWave_farField_determines_cgo_data_uncond`):** two bounded contrasts, non-resonant at one
   `k > 0`, with equal plane-wave far fields on `S² × S²` coincide, hence have equal CGO data.

## Route (all steps on `main`-style objects; no spherical harmonics, no Green formula)

* **Transposed Lippmann–Schwinger equation:** with `T = G η` on `L^∞(X)` and `T' g = G g` (the
  volume potential of `g` on `X`), `h = g + η (1 - T)⁻¹ T' g ∈ L²(X)` solves the transposed
  equation `h - η G h = g` (the `1 - AB` / `1 - BA` trick; no Fredholm theory). The two-contrast
  volume symmetry then turns `∫_X g u^θ = 0` into `∫_X h e^{ik⟨·,θ⟩} = 0`: the far field of the
  volume potential `W = G h` vanishes on `S²`.
* **Rellich (`helmholtzVolumeRaw_eq_zero_of_farField_eq_zero`, PR #744):** `W = 0` outside
  `closedBall 0 R`.
* **Test identity (`eigen_pairing_volumeRaw`):** for any smooth `E` with `(Δ + k²) E = -λ E`,
  `λ ∫ W E = k² ∫_X h E`, from the distributional Helmholtz equation of the volume potential
  with the Schwartz test function `χ E` (`χ` a bump equal to `1` near the ball).
* **Torus Parseval transfer (`integral_mul_faddeevTorusOpG`):** the Faddeev resolvent is the
  Fourier multiplier `λ_n⁻¹`, and the test identity for the modes `E_n = e^{iζ·x} φ_n` gives
  exactly the coefficient relation it needs, so `∫ h e^{iζ·x} φ r = ∫ η W w` for the CGO
  remainder `r`. Since `W = (1 - T)⁻¹ T' g` on `X`, the two terms cancel and `∫_X g w = 0`.

## Scope

Unique continuation (PR #740) is not used: it is needed only to prove the non-resonance
hypothesis `IsUnit (1 - G η)` (link 1), which is an explicit hypothesis here, as it is in
`RammPropertyC` and in the master theorem. The CGO solutions are the box-chart objects of
`CGOProductsCompleteness3D`; `cgoWaveR` is the same wave written on `ℝ³` through the inverse
chart `boxToTorus`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D

open MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate ENNReal RealInnerProductSpace Laplacian
  SchwartzMap

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND
open MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.RellichVolumePotential3DND

/-! ### Section 1: `L²(X)` elements from functions, and bounds on the volume potential -/

section Helpers

variable {X : Set R3}

theorem mem_supportedL2_toLp (hX : MeasurableSet X) {F : R3 → ℂ}
    (hF : MemLp F 2 (volume : Measure R3)) (hsupp : ∀ x, x ∉ X → F x = 0) :
    hF.toLp F ∈ SupportedL2 X hX := by
  rw [mem_supportedL2_iff]
  apply Lp.ext
  filter_upwards [spatialProj_coeFn X hX (hF.toLp F), hF.coeFn_toLp] with x h1 h2
  rw [h1]
  by_cases hx : x ∈ X
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, h2, hsupp x hx]

/-- The `L²(X)` element of a square-integrable function vanishing off `X`. -/
def supportedOf (hX : MeasurableSet X) (F : R3 → ℂ) (hF : MemLp F 2 (volume : Measure R3))
    (hsupp : ∀ x, x ∉ X → F x = 0) : SupportedL2 X hX :=
  ⟨hF.toLp F, mem_supportedL2_toLp hX hF hsupp⟩

theorem supportedOf_coeFn (hX : MeasurableSet X) (F : R3 → ℂ)
    (hF : MemLp F 2 (volume : Measure R3)) (hsupp : ∀ x, x ∉ X → F x = 0) :
    ((supportedOf hX F hF hsupp : SupportedL2 X hX) : L2R 3) =ᵐ[volume] F :=
  hF.coeFn_toLp

theorem indicator_notMem_eq_zero (F : R3 → ℂ) : ∀ x, x ∉ X → X.indicator F x = 0 :=
  fun _ hx => Set.indicator_of_notMem hx _

/-- `1_X (η u) ∈ L²(ℝ³)` for `η ∈ L²(X)`, `u ∈ L^∞(X)`. -/
theorem memLp_indicator_eta_mul {hX : MeasurableSet X} (η : SupportedL2 X hX) (u : LInfR3 X) :
    MemLp (X.indicator (fun y => (η : L2R 3) y * u y)) 2 (volume : Measure R3) := by
  have hmeas : AEStronglyMeasurable (X.indicator (fun y => (η : L2R 3) y * u y)) volume := by
    rw [aestronglyMeasurable_indicator_iff hX]
    exact (Lp.aestronglyMeasurable (η : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u)
  have hbound : ∀ᵐ y ∂(volume : Measure R3),
      ‖X.indicator (fun y => (η : L2R 3) y * u y) y‖ ≤ ‖‖u‖ • (η : L2R 3) y‖ := by
    have h := ae_norm_le_LInfR3_norm u
    rw [ae_restrict_iff' hX] at h
    filter_upwards [h] with y hy
    rw [norm_smul, norm_norm]
    by_cases hyX : y ∈ X
    · rw [Set.indicator_of_mem hyX, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hy hyX) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hyX, norm_zero]; positivity
  exact ((Lp.memLp (η : L2R 3)).const_smul ‖u‖).of_le hmeas hbound

/-- The constant `1 ∈ L^∞(X)` (the zero-direction plane wave). -/
def oneX (X : Set R3) : LInfR3 X := incidentPlaneWave 0 0 X

theorem oneX_coeFn (X : Set R3) :
    (oneX X : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X] fun _ => 1 := by
  filter_upwards [incidentPlaneWave_coeFn 0 0 X] with y hy
  rw [oneX, hy, planeWaveFun]
  simp

theorem lintegral_eNorm_sq_helmholtzGreen3D_sub_le' (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {x : R3} (hxR : ‖x‖ ≤ R) :
    ∫⁻ y in X, ‖helmholtzGreen3D k (x - y)‖ₑ ^ 2 ≤
      ENNReal.ofReal (R / (2 * Real.pi)) := by
  calc ∫⁻ y in X, ‖helmholtzGreen3D k (x - y)‖ₑ ^ 2
      = ∫⁻ y : R3, X.indicator (fun y => ‖helmholtzGreen3D k (x - y)‖ₑ ^ 2) y :=
        (lintegral_indicator hX _).symm
    _ ≤ ∫⁻ y : R3, (Metric.closedBall (0 : R3) (2 * R)).indicator
          (fun z => ‖helmholtzGreen3D k z‖ₑ ^ 2) (x - y) := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ X
        · have hyR : ‖y‖ ≤ R := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
          have hxy : x - y ∈ Metric.closedBall (0 : R3) (2 * R) := by
            rw [Metric.mem_closedBall, dist_zero_right]
            calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
              _ ≤ R + R := add_le_add hxR hyR
              _ = 2 * R := by ring
          rw [Set.indicator_of_mem hy, Set.indicator_of_mem hxy]
        · rw [Set.indicator_of_notMem hy]
          exact bot_le
    _ = ∫⁻ z : R3, (Metric.closedBall (0 : R3) (2 * R)).indicator
          (fun z => ‖helmholtzGreen3D k z‖ₑ ^ 2) z :=
        ((volume : Measure R3).measurePreserving_sub_left x).lintegral_comp_emb
          (MeasurableEquiv.subLeft x).measurableEmbedding _
    _ = ∫⁻ z in Metric.closedBall (0 : R3) (2 * R), ‖helmholtzGreen3D k z‖ₑ ^ 2 :=
        lintegral_indicator measurableSet_closedBall _
    _ = ENNReal.ofReal ((2 * R) / (4 * Real.pi)) :=
        lintegral_eNorm_sq_helmholtzGreen3D_closedBall k (by positivity)
    _ = ENNReal.ofReal (R / (2 * Real.pi)) := by congr 1; ring

/-- The volume potential is bounded on the whole ball `‖x‖ ≤ R` (not only on `X`). -/
theorem helmholtzVolumeRaw_norm_le_of_norm_le (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) {x : R3} (hxR : ‖x‖ ≤ R) :
    ‖helmholtzVolumeRaw k η u x‖ ≤ k ^ 2 * (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖) := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hG_mble : Measurable (fun y : R3 => helmholtzGreen3D k (x - y)) :=
    (measurable_helmholtzGreen3D k).comp (measurable_const.sub measurable_id)
  have hηu_mble : AEStronglyMeasurable (fun y : R3 => (η : L2R 3) y * u y) μX :=
    (Lp.aestronglyMeasurable (η : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u)
  have hprod_mble : AEStronglyMeasurable
      (fun y : R3 => helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)) μX :=
    hG_mble.aestronglyMeasurable.mul hηu_mble
  have hHolder : ∫⁻ y, ‖helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)‖ₑ ∂μX ≤
      ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖) := by
    have hmul_eq : (fun y : R3 => ‖helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)‖ₑ) =
        (fun y : R3 => ‖helmholtzGreen3D k (x - y)‖ₑ) *
        (fun y : R3 => ‖(η : L2R 3) y * u y‖ₑ) := by
      ext y; simp
    rw [hmul_eq]
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μX Real.HolderConjugate.two_two
      hG_mble.eNorm.aemeasurable hηu_mble.eNorm
    have hG_sq : (∫⁻ y, ‖helmholtzGreen3D k (x - y)‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi))) := by
      have hr2 : (fun y : R3 => ‖helmholtzGreen3D k (x - y)‖ₑ ^ (2 : ℝ)) =
          fun y : R3 => ‖helmholtzGreen3D k (x - y)‖ₑ ^ (2 : ℕ) := by
        ext y; exact ENNReal.rpow_two _
      rw [hr2]
      calc (∫⁻ y, ‖helmholtzGreen3D k (x - y)‖ₑ ^ (2 : ℕ) ∂μX) ^ (1 / 2 : ℝ)
          ≤ (ENNReal.ofReal (R / (2 * Real.pi))) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow
              (lintegral_eNorm_sq_helmholtzGreen3D_sub_le' k hX hR hXsub hxR) (by norm_num)
        _ = ENNReal.ofReal ((R / (2 * Real.pi)) ^ (1 / 2 : ℝ)) :=
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        _ = ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi))) := by
            rw [Real.sqrt_eq_rpow]
    have hηu_sq := lintegral_eNorm_sq_mul_le η u
    calc ∫⁻ y, ((fun y => ‖helmholtzGreen3D k (x - y)‖ₑ) *
          (fun y => ‖(η : L2R 3) y * u y‖ₑ)) y ∂μX
        ≤ (∫⁻ y, ‖helmholtzGreen3D k (x - y)‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) *
            (∫⁻ y, ‖(η : L2R 3) y * u y‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) := h1
      _ ≤ ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi))) *
            (ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u‖) :=
          mul_le_mul' hG_sq hηu_sq
      _ = ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖) := by
          rw [← ENNReal.ofReal_mul (norm_nonneg η), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
            mul_assoc]
  have hbd : ‖∫ y in X, helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)‖ ≤
      Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖ := by
    calc ‖∫ y in X, helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)‖
        ≤ ∫ y in X, ‖helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)‖ :=
          norm_integral_le_integral_norm _
      _ = (∫⁻ y, ‖helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)‖ₑ ∂μX).toReal :=
          integral_norm_eq_lintegral_eNorm hprod_mble
      _ ≤ (ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hHolder
      _ = Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖ :=
          ENNReal.toReal_ofReal (by positivity)
  unfold helmholtzVolumeRaw
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k)]
  exact mul_le_mul_of_nonneg_left hbd (sq_nonneg k)

/-- The volume potential is a.e.-strongly measurable on all of `ℝ³`. -/
theorem aestronglyMeasurable_helmholtzVolumeRaw_volume (k : ℝ) {X : Set R3}
    {hX : MeasurableSet X} (η : SupportedL2 X hX) (u : LInfR3 X) :
    AEStronglyMeasurable (helmholtzVolumeRaw k η u) (volume : Measure R3) := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hG_prod : Measurable (fun p : R3 × R3 => helmholtzGreen3D k (p.1 - p.2)) :=
    (measurable_helmholtzGreen3D k).comp (measurable_fst.sub measurable_snd)
  have hηu_prod : AEStronglyMeasurable (fun p : R3 × R3 => (η : L2R 3) p.2 * u p.2)
      ((volume : Measure R3).prod μX) :=
    ((Lp.aestronglyMeasurable (η : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u)).comp_snd
  have hint_mble : AEStronglyMeasurable
      (fun x : R3 => ∫ y, helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y) ∂μX)
      (volume : Measure R3) :=
    (hG_prod.aestronglyMeasurable.mul hηu_prod).integral_prod_right'
  exact aestronglyMeasurable_const.mul hint_mble

/-- `‖e^{iζ·x}‖ ≤ e^{‖Im ζ‖ ‖x‖}`. -/
theorem norm_cgoPlaneWave_le (ζ : ComplexVec3) (x : R3) :
    ‖cgoPlaneWave ζ x‖ ≤ Real.exp (‖ζ.im‖ * ‖x‖) := by
  unfold cgoPlaneWave evalR
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hre : (Complex.I * ((⟪ζ.re, x⟫ : ℂ) + Complex.I * (⟪ζ.im, x⟫ : ℂ))).re = -⟪ζ.im, x⟫ := by
    simp [Complex.mul_re, Complex.add_im, Complex.mul_im]
  rw [hre]
  calc -⟪ζ.im, x⟫ ≤ |⟪ζ.im, x⟫| := neg_le_abs _
    _ ≤ ‖ζ.im‖ * ‖x‖ := abs_real_inner_le_norm _ _

theorem norm_cgoPlaneWave_le_of_mem {X : Set R3} {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (ζ : ComplexVec3) {y : R3} (hy : y ∈ X) :
    ‖cgoPlaneWave ζ y‖ ≤ Real.exp (‖ζ.im‖ * R) := by
  have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
  exact (norm_cgoPlaneWave_le ζ y).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hyR (norm_nonneg _)))

theorem aestronglyMeasurable_div_const' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : AEStronglyMeasurable f μ) (c : ℂ) :
    AEStronglyMeasurable (fun x => f x / c) μ := by
  simpa only [div_eq_mul_inv] using hf.mul_const c⁻¹

theorem contDiff_ofReal_aux {n : WithTop ℕ∞} : ContDiff ℝ n (fun x : ℝ => (x : ℂ)) :=
  Complex.ofRealCLM.contDiff

theorem contDiff_inner_const_aux {n : WithTop ℕ∞} (v : R3) :
    ContDiff ℝ n (fun x : R3 => ⟪v, x⟫) :=
  contDiff_const.inner ℝ contDiff_id

attribute [local fun_prop] contDiff_ofReal_aux contDiff_inner_const_aux

theorem continuous_cgoPlaneWave (ζ : ComplexVec3) : Continuous (cgoPlaneWave ζ) := by
  unfold cgoPlaneWave evalR
  fun_prop

theorem contDiff_cgoPlaneWave_mul_shiftedMode (ζ : ComplexVec3)
    (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (n : Fin 3 → ℤ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y : R3 => cgoPlaneWave ζ y * shiftedMode b L n y) := by
  unfold cgoPlaneWave shiftedMode evalR
  fun_prop

theorem contDiff_cgoPlaneWave (ζ : ComplexVec3) : ContDiff ℝ (↑(⊤ : ℕ∞)) (cgoPlaneWave ζ) := by
  unfold cgoPlaneWave evalR
  fun_prop

end Helpers

/-! ### Section 2: testing the volume potential against Helmholtz eigenfunctions -/

section TestIdentity

/-- **Test identity for a compactly supported volume potential:** if `W = G(η u)` vanishes
outside `closedBall 0 R`, then for every smooth `E` with `(Δ + k²) E = -λ E` on `ℝ³`,
`λ ∫ W E = k² ∫_X η u E`. (Distributional Helmholtz equation of `W` tested with the Schwartz
function `χ E`, `χ` a bump equal to `1` on `closedBall 0 (R + 1)`.) -/
theorem eigen_pairing_volumeRaw (k : ℝ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (u : LInfR3 X) (hW : ∀ x : R3, R < ‖x‖ → helmholtzVolumeRaw k η u x = 0)
    {E : R3 → ℂ} (hE : ContDiff ℝ (↑(⊤ : ℕ∞)) E) (lam : ℂ)
    (hEig : ∀ x, Δ E x + (k : ℂ) ^ 2 * E x = -lam * E x) :
    lam * ∫ x, helmholtzVolumeRaw k η u x * E x =
      (k : ℂ) ^ 2 * ∫ y in X, ((η : L2R 3) y * u y) * E y := by
  let χ : ContDiffBump (0 : R3) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  have hφs : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : R3 => ((χ x : ℝ) : ℂ) * E x) :=
    (Complex.ofRealCLM.contDiff.comp χ.contDiff).mul hE
  have hφc : HasCompactSupport (fun x : R3 => ((χ x : ℝ) : ℂ) * E x) := by
    have h1 : HasCompactSupport (fun x : R3 => ((χ x : ℝ) : ℂ)) :=
      χ.hasCompactSupport.comp_left Complex.ofReal_zero
    exact h1.mul_right
  let φ : 𝓢(R3, ℂ) := hφc.toSchwartzMap hφs
  have hφ : ∀ x, φ x = ((χ x : ℝ) : ℂ) * E x := fun x => rfl
  have hloc : ∀ x : R3, ‖x‖ ≤ R → (φ : R3 → ℂ) =ᶠ[𝓝 x] E := by
    intro x hx
    have hmem : Metric.ball (0 : R3) (R + 1) ∈ 𝓝 x :=
      isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith)
    filter_upwards [hmem] with y hy
    rw [hφ, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]
    simp
  have hdist := helmholtz_volumeRaw_distributional k hR hXsub η u φ
  have hL : ∫ x, helmholtzVolumeRaw k η u x * (Δ φ x + (k : ℂ) ^ 2 * φ x) =
      -lam * ∫ x, helmholtzVolumeRaw k η u x * E x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hx : ‖x‖ ≤ R
    · rw [SchwartzMap.laplacian_apply,
        (_root_.InnerProductSpace.laplacian_congr_nhds (hloc x hx)).eq_of_nhds,
        (hloc x hx).eq_of_nhds, hEig x]
      ring
    · rw [hW x (lt_of_not_ge hx)]
      ring
  have hRhs : ∫ y in X, ((η : L2R 3) y * u y) * φ y =
      ∫ y in X, ((η : L2R 3) y * u y) * E y := by
    refine setIntegral_congr_fun hX fun y hy => ?_
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
    rw [(hloc y hyR).eq_of_nhds]
  rw [hL, hRhs] at hdist
  linear_combination -hdist

end TestIdentity

/-! ### Section 3: the inverse box chart and Hähner modes in the chart -/

section Chart

variable (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ)

/-- Inverse of the box chart `torusToBox`: `x ↦ (⟨b j, x⟩ / L mod 1)_j`. -/
def boxToTorus (x : R3) : UnitAddTorus (Fin 3) :=
  fun j => ((⟪b j, x⟫ / L : ℝ) : UnitAddCircle)

theorem continuous_boxToTorus : Continuous (boxToTorus b L) := by
  unfold boxToTorus
  refine continuous_pi fun j => ?_
  exact (continuous_quotient_mk'.comp
    ((continuous_const.inner continuous_id).div_const L))

theorem measurable_boxToTorus : Measurable (boxToTorus b L) :=
  (continuous_boxToTorus b L).measurable

/-- Coordinates of the box chart. -/
theorem inner_torusToBox (τ : UnitAddTorus (Fin 3)) (j : Fin 3) :
    ⟪b j, torusToBox b L τ⟫ =
      L * (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1 j := by
  unfold torusToBox
  rw [← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]

theorem coe_measurableEquivPiIoc (τ : UnitAddTorus (Fin 3)) (j : Fin 3) :
    (((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1 j : ℝ) :
      UnitAddCircle) = τ j := by
  rw [UnitAddTorus.coe_measurableEquivPiIoc_apply]
  exact AddCircle.coe_equivIoc

variable {b L}

theorem boxToTorus_torusToBox (hL : 0 < L) (τ : UnitAddTorus (Fin 3)) :
    boxToTorus b L (torusToBox b L τ) = τ := by
  funext j
  simp only [boxToTorus, inner_torusToBox]
  rw [mul_div_cancel_left₀ _ hL.ne']
  exact coe_measurableEquivPiIoc τ j

theorem map_boxToTorus_eq (hL : 0 < L) :
    Measure.map (boxToTorus b L) ((volume : Measure R3).restrict (boxSet b L)) =
      ENNReal.ofReal (L ^ 3) • torusMeasure3 := by
  have h1 : (volume : Measure R3).restrict (boxSet b L) =
      ENNReal.ofReal (L ^ 3) • Measure.map (torusToBox b L) torusMeasure3 := by
    rw [map_torusToBox_eq b hL, smul_smul, ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_smul]
  have hid : boxToTorus b L ∘ torusToBox b L = id := funext (boxToTorus_torusToBox hL)
  rw [h1, Measure.map_smul,
    Measure.map_map (measurable_boxToTorus b L) (measurable_torusToBox b L)]
  · rw [hid, Measure.map_id]
  · exact (measurable_boxToTorus b L).aemeasurable

theorem quasiMeasurePreserving_boxToTorus (hL : 0 < L) :
    QuasiMeasurePreserving (boxToTorus b L)
      ((volume : Measure R3).restrict (boxSet b L)) torusMeasure3 :=
  ⟨(measurable_boxToTorus b L).aemeasurable, by
    rw [map_boxToTorus_eq hL]; exact Measure.smul_absolutelyContinuous⟩

theorem quasiMeasurePreserving_torusToBox (hL : 0 < L) :
    QuasiMeasurePreserving (torusToBox b L) torusMeasure3 (volume : Measure R3) :=
  ⟨(measurable_torusToBox b L).aemeasurable, by
    rw [map_torusToBox_eq b hL]
    exact Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous⟩

theorem memLp_comp_boxToTorus (hL : 0 < L) {r : UnitAddTorus (Fin 3) → ℂ}
    (hr : MemLp r 2 torusMeasure3) :
    MemLp (r ∘ boxToTorus b L) 2 ((volume : Measure R3).restrict (boxSet b L)) := by
  have h1 : MemLp r 2 (Measure.map (boxToTorus b L)
      ((volume : Measure R3).restrict (boxSet b L))) := by
    rw [map_boxToTorus_eq hL]; exact hr.smul_measure ENNReal.ofReal_ne_top
  exact (memLp_map_measure_iff h1.aestronglyMeasurable
    (measurable_boxToTorus b L).aemeasurable).mp h1

theorem memLp_comp_torusToBox (hL : 0 < L) {F : R3 → ℂ}
    (hF : MemLp F 2 ((volume : Measure R3).restrict (boxSet b L))) :
    MemLp (F ∘ torusToBox b L) 2 torusMeasure3 := by
  have h1 : MemLp F 2 (Measure.map (torusToBox b L) torusMeasure3) := by
    rw [map_torusToBox_eq b hL]; exact hF.smul_measure ENNReal.ofReal_ne_top
  exact (memLp_map_measure_iff h1.aestronglyMeasurable
    (measurable_torusToBox b L).aemeasurable).mp h1

/-- **Hähner modes in the box chart:** `φ_n(x) = e^{iπ⟨b₂,x⟩/L} e_n(τ)` at `x = Q_L(τ)`. -/
theorem shiftedMode_torusToBox (hL : 0 < L) (n : Fin 3 → ℤ) (τ : UnitAddTorus (Fin 3)) :
    shiftedMode b L n (torusToBox b L τ) =
      halfPhase b L (torusToBox b L τ) * UnitAddTorus.mFourier n τ := by
  set t := (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1
  have hmF : UnitAddTorus.mFourier n τ =
      ∏ j : Fin 3, Complex.exp (2 * Real.pi * Complex.I * (n j : ℂ) * (t j : ℂ)) := by
    change ∏ j : Fin 3, fourier (n j) (τ j) = _
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← coe_measurableEquivPiIoc τ j, fourier_coe_apply]
    simp only [Complex.ofReal_one, div_one]
    rfl
  rw [hmF, ← Complex.exp_sum]
  simp only [shiftedMode, halfPhase, inner_torusToBox, shiftedFreq, ← Complex.exp_add]
  congr 1
  simp only [Fin.sum_univ_three, Fin.isValue]
  simp only [show ((0 : Fin 3) = 2) = False by decide, show ((1 : Fin 3) = 2) = False by decide,
    ite_false, ite_true, add_zero]
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  push_cast
  field_simp
  ring

end Chart

/-! ### Section 4: the Faddeev resolvent as a Fourier multiplier against a test pair -/

section ParsevalTransfer

/-- **Parseval transfer through the Faddeev resolvent:** if `A, K ∈ L²(𝕋³)` satisfy the mode
relations `∫ e_n A = λ_n ∫ e_n K` for every `n` (`λ_n` the Faddeev symbol), then
`∫ A · G_{ζ,b} f = ∫ K · f` for every `f ∈ L²(𝕋³)`. -/
theorem integral_mul_faddeevTorusOpG {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3}
    {c : ℝ} (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L)
    {A K : UnitAddTorus (Fin 3) → ℂ} (hA : MemLp A 2 torusMeasure3)
    (hK : MemLp K 2 torusMeasure3)
    (hmode : ∀ n, ∫ τ, UnitAddTorus.mFourier n τ * A τ ∂torusMeasure3 =
      faddeevEigG ζ b L n * ∫ τ, UnitAddTorus.mFourier n τ * K τ ∂torusMeasure3)
    (f : L2Torus3) :
    ∫ τ, A τ * faddeevTorusOpG ζ b h hL f τ ∂torusMeasure3 =
      ∫ τ, K τ * f τ ∂torusMeasure3 := by
  have hlam : ∀ n, faddeevEigG ζ b L n ≠ 0 := fun n => by
    have h1 := norm_faddeevEigG_ge h hL n
    have h2 : 0 < 2 * Real.pi * c / L := by have := h.pos; positivity
    exact norm_pos_iff.mp (h2.trans_le h1)
  set A2 : L2Torus3 := hA.star.toLp (star A)
  set K2 : L2Torus3 := hK.star.toLp (star K)
  have hA2 : ∀ᵐ τ ∂torusMeasure3, A2 τ = conj (A τ) := hA.star.coeFn_toLp
  have hK2 : ∀ᵐ τ ∂torusMeasure3, K2 τ = conj (K τ) := hK.star.coeFn_toLp
  have hcoef : ∀ (F : UnitAddTorus (Fin 3) → ℂ) (F2 : L2Torus3),
      (∀ᵐ τ ∂torusMeasure3, F2 τ = conj (F τ)) → ∀ n,
      conj (UnitAddTorus.mFourierCoeff (F2 : UnitAddTorus (Fin 3) → ℂ) n) =
        ∫ τ, UnitAddTorus.mFourier n τ * F τ ∂torusMeasure3 := by
    intro F F2 hF2 n
    unfold UnitAddTorus.mFourierCoeff
    rw [← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [hF2] with τ hτ
    rw [hτ, smul_eq_mul, UnitAddTorus.mFourier_neg, map_mul, Complex.conj_conj,
      Complex.conj_conj]
  have hP1 := UnitAddTorus.hasSum_prod_mFourierCoeff (d := Fin 3) A2
    (faddeevTorusOpG ζ b h hL f)
  have hP2 := UnitAddTorus.hasSum_prod_mFourierCoeff (d := Fin 3) K2 f
  have hterm : (fun n => conj (UnitAddTorus.mFourierCoeff (A2 : UnitAddTorus (Fin 3) → ℂ) n) *
      UnitAddTorus.mFourierCoeff (faddeevTorusOpG ζ b h hL f : UnitAddTorus (Fin 3) → ℂ) n) =
      fun n => conj (UnitAddTorus.mFourierCoeff (K2 : UnitAddTorus (Fin 3) → ℂ) n) *
        UnitAddTorus.mFourierCoeff (f : UnitAddTorus (Fin 3) → ℂ) n := by
    funext n
    have hG := faddeevTorusOpG_repr h hL f n
    rw [UnitAddTorus.mFourierBasis_repr, UnitAddTorus.mFourierBasis_repr] at hG
    rw [hG, hcoef A A2 hA2 n, hcoef K K2 hK2 n, hmode n]
    field_simp [hlam n]
  rw [hterm] at hP1
  have huniq := hP1.unique hP2
  have hl : ∫ τ, A τ * faddeevTorusOpG ζ b h hL f τ ∂torusMeasure3 =
      ∫ τ, conj (A2 τ) * faddeevTorusOpG ζ b h hL f τ ∂torusMeasure3 := by
    refine integral_congr_ae ?_
    filter_upwards [hA2] with τ hτ
    rw [hτ, Complex.conj_conj]
  have hr : ∫ τ, K τ * f τ ∂torusMeasure3 = ∫ τ, conj (K2 τ) * f τ ∂torusMeasure3 := by
    refine integral_congr_ae ?_
    filter_upwards [hK2] with τ hτ
    rw [hτ, Complex.conj_conj]
  rw [hl, hr]
  exact huniq

end ParsevalTransfer


/-! ### Section 5: the transposed Lippmann–Schwinger equation and the vanishing far field -/

section Transpose

variable {k : ℝ} {X : Set R3} {hX : MeasurableSet X} {R : ℝ}

theorem lsResolvent_spec (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η))
    (v : LInfR3 X) :
    lsResolvent k hX hR hXsub η v -
        helmholtzVolumeBilin k hX hR hXsub η (lsResolvent k hX hR hXsub η v) = v := by
  have hmul : (1 - helmholtzVolumeBilin k hX hR hXsub η) * lsResolvent k hX hR hXsub η = 1 :=
    Ring.mul_inverse_cancel _ hunit
  have h1 : (1 - helmholtzVolumeBilin k hX hR hXsub η) (lsResolvent k hX hR hXsub η v) = v := by
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hmul]; rfl
  simpa using h1

/-- `U = (1 - G η)⁻¹ (G g)`: the bounded part of the transposed solution. -/
def transposeU (k : ℝ) (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η g : SupportedL2 X hX) : LInfR3 X :=
  lsResolvent k hX hR hXsub η (helmholtzVolumeBilin k hX hR hXsub g (oneX X))

/-- `h = g + η U ∈ L²(X)`, the solution of the transposed equation `h - η G h = g`. -/
def transposeH (k : ℝ) (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η g : SupportedL2 X hX) : SupportedL2 X hX :=
  g + supportedOf hX _ (memLp_indicator_eta_mul η (transposeU k hR hXsub η g))
    (indicator_notMem_eq_zero _)

theorem helmholtzVolumeBilin_supportedOf_one (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (u : LInfR3 X) :
    helmholtzVolumeBilin k hX hR hXsub
        (supportedOf hX _ (memLp_indicator_eta_mul η u) (indicator_notMem_eq_zero _)) (oneX X) =
      helmholtzVolumeBilin k hX hR hXsub η u := by
  rw [helmholtzVolumeBilin_apply, helmholtzVolumeBilin_apply]
  apply Lp.ext
  filter_upwards [helmholtzVolumeOp_coeFn k hX hR hXsub
      (supportedOf hX _ (memLp_indicator_eta_mul η u) (indicator_notMem_eq_zero _)) (oneX X),
    helmholtzVolumeOp_coeFn k hX hR hXsub η u] with x h1 h2
  rw [h1, h2]
  unfold helmholtzVolumeRaw
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (supportedOf_coeFn hX _ (memLp_indicator_eta_mul η u)
      (indicator_notMem_eq_zero _)), oneX_coeFn X, ae_restrict_mem hX] with y hy1 hy2 hyX
  rw [hy1, hy2, Set.indicator_of_mem hyX, mul_one]

theorem helmholtzVolumeBilin_transposeH (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η)) (g : SupportedL2 X hX) :
    helmholtzVolumeBilin k hX hR hXsub (transposeH k hR hXsub η g) (oneX X) =
      transposeU k hR hXsub η g := by
  have hspec := lsResolvent_spec hR hXsub η hunit
    (helmholtzVolumeBilin k hX hR hXsub g (oneX X))
  unfold transposeH
  rw [map_add, add_apply, helmholtzVolumeBilin_supportedOf_one]
  rw [sub_eq_iff_eq_add] at hspec
  unfold transposeU
  exact hspec.symm

theorem transposeH_coeFn (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η g : SupportedL2 X hX) :
    ((transposeH k hR hXsub η g : SupportedL2 X hX) : L2R 3) =ᵐ[volume]
      fun y => (g : L2R 3) y +
        X.indicator (fun y => (η : L2R 3) y * transposeU k hR hXsub η g y) y := by
  unfold transposeH
  rw [Submodule.coe_add]
  filter_upwards [Lp.coeFn_add (g : L2R 3) ((supportedOf hX _ (memLp_indicator_eta_mul η
      (transposeU k hR hXsub η g)) (indicator_notMem_eq_zero _) : SupportedL2 X hX) : L2R 3),
    supportedOf_coeFn hX _ (memLp_indicator_eta_mul η (transposeU k hR hXsub η g))
      (indicator_notMem_eq_zero _)] with y h1 h2
  rw [h1, Pi.add_apply, h2]

/-- On `X`, the volume potential of `h` is `U`. -/
theorem helmholtzVolumeRaw_transposeH_ae (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η)) (g : SupportedL2 X hX) :
    helmholtzVolumeRaw k (transposeH k hR hXsub η g) (oneX X) =ᵐ[(volume : Measure R3).restrict X]
      transposeU k hR hXsub η g := by
  have h1 := helmholtzVolumeOp_coeFn k hX hR hXsub (transposeH k hR hXsub η g) (oneX X)
  rw [← helmholtzVolumeBilin_apply, helmholtzVolumeBilin_transposeH hR hXsub η hunit g] at h1
  exact h1.symm

/-- Integrating `h = g + η U` against a bounded `u` on `X`. -/
theorem integral_transposeH_mul (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η g : SupportedL2 X hX) (u : LInfR3 X) :
    ∫ y in X, (transposeH k hR hXsub η g : L2R 3) y * u y =
      (∫ y in X, (g : L2R 3) y * u y) +
        ∫ y in X, transposeU k hR hXsub η g y * ((η : L2R 3) y * u y) := by
  set! T := helmholtzVolumeBilin k hX hR hXsub η with hT
  set! U := transposeU k hR hXsub η g with hU
  set! h := transposeH k hR hXsub η g with hh
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  refine Eq.trans ?_ (integral_add (integrable_eta_mul_u_X hXfin g u).1
    (integrable_lInf_mul_eta_mul hXsub U η u))
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (transposeH_coeFn hR hXsub η g), ae_restrict_mem hX]
    with y h1 hyX
  rw [show (h : L2R 3) y = _ from h1, Set.indicator_of_mem hyX]
  ring

/-- The two-contrast volume symmetry moves `G η` from `u` onto `h`, where it gives `U`. -/
theorem integral_transposeH_mul_bilin (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η))
    (g : SupportedL2 X hX) (u : LInfR3 X) :
    ∫ y in X, (transposeH k hR hXsub η g : L2R 3) y * helmholtzVolumeBilin k hX hR hXsub η u y =
      ∫ y in X, transposeU k hR hXsub η g y * ((η : L2R 3) y * u y) := by
  set! T := helmholtzVolumeBilin k hX hR hXsub η with hT
  set! U := transposeU k hR hXsub η g with hU
  set! h := transposeH k hR hXsub η g with hh
  have hsym := integral_dampedAbsorptionVolumeRaw_symm_two k 0 k hR hXsub h η (oneX X) u
  simp only [dampedAbsorptionVolumeRaw_zero] at hsym
  have hTu : (T u : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X] helmholtzVolumeRaw k η u := by
    rw [hT, helmholtzVolumeBilin_apply]
    exact helmholtzVolumeOp_coeFn k hX hR hXsub η u
  calc ∫ y in X, (h : L2R 3) y * T u y
      = ∫ y in X, helmholtzVolumeRaw k η u y * ((h : L2R 3) y * oneX X y) := by
        refine integral_congr_ae ?_
        filter_upwards [hTu, oneX_coeFn X] with y h1 h2
        rw [h1, h2]; ring
    _ = ∫ y in X, helmholtzVolumeRaw k h (oneX X) y * ((η : L2R 3) y * u y) := hsym
    _ = ∫ y in X, U y * ((η : L2R 3) y * u y) := by
        refine integral_congr_ae ?_
        filter_upwards [helmholtzVolumeRaw_transposeH_ae hR hXsub η hunit g] with y h1
        rw [h1]

/-- The far-field kernel against `h` on `X` splits along `u - G η u = e` (the total field `u` of
the plane wave from `-ω`). -/
theorem integral_farFieldKernel_mul_oneX (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η)) (h : SupportedL2 X hX)
    (ω : R3) :
    ∫ y in X, Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * ((h : L2R 3) y * oneX X y) =
      ∫ y in X, ((h : L2R 3) y * totalField k hX hR hXsub η (-ω) y -
        (h : L2R 3) y *
          helmholtzVolumeBilin k hX hR hXsub η (totalField k hX hR hXsub η (-ω)) y) := by
  set! T := helmholtzVolumeBilin k hX hR hXsub η with hT
  set! u := totalField k hX hR hXsub η (-ω) with hu
  set! e := incidentPlaneWave k (-ω) X with he
  have hue : u - T u = e := lsResolvent_spec hR hXsub η hunit e
  refine integral_congr_ae ?_
  filter_upwards [oneX_coeFn X, incidentPlaneWave_coeFn k (-ω) X, Lp.coeFn_sub u (T u)]
    with y h1 h2 h3
  have h4 : (e : R3 → ℂ) y = u y - T u y := by
    rw [← hue, h3, Pi.sub_apply]
  rw [← mul_sub, ← h4, h2, h1, planeWaveFun, inner_neg_right]
  push_cast
  ring_nf

/-- **Orthogonality to total fields kills the far field of `G h`:** if `∫_X g u^θ = 0` for every
unit `θ`, the far field of the volume potential of the transposed solution `h` vanishes. -/
theorem farField_transposeH_eq_zero (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η))
    (g : SupportedL2 X hX)
    (horth : ∀ θ : R3, ‖θ‖ = 1 → ∫ y in X, (g : L2R 3) y * totalField k hX hR hXsub η θ y = 0)
    (ω : R3) (hω : ‖ω‖ = 1) :
    farFieldAmplitude3D k (transposeH k hR hXsub η g) (oneX X) ω = 0 := by
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have h1 := integral_farFieldKernel_mul_oneX hR hXsub η hunit (transposeH k hR hXsub η g) ω
  have hint1 := (integrable_eta_mul_u_X hXfin (transposeH k hR hXsub η g)
    (totalField k hX hR hXsub η (-ω))).1
  have hint2 := (integrable_eta_mul_u_X hXfin (transposeH k hR hXsub η g)
    (helmholtzVolumeBilin k hX hR hXsub η (totalField k hX hR hXsub η (-ω)))).1
  have h2 := integral_transposeH_mul (k := k) hR hXsub η g (totalField k hX hR hXsub η (-ω))
  have h3 := integral_transposeH_mul_bilin hR hXsub η hunit g (totalField k hX hR hXsub η (-ω))
  have hg0 := horth (-ω) (by rw [norm_neg, hω])
  unfold farFieldAmplitude3D
  rw [h1, integral_sub hint1 hint2, h2, h3, hg0]
  ring

end Transpose

/-! ### Section 6: dual Runge density — orthogonality passes from total fields to CGO waves -/

section DualRunge

/-- The Faddeev–Hähner CGO wave written on `ℝ³`:
`w(x) = e^{iζ·x} (1 + e^{iπ⟨b₂,x⟩/L} r(Q_L⁻¹ x))`. -/
def cgoWaveR (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (r : L2Torus3)
    (x : R3) : ℂ :=
  cgoPlaneWave ζ x * (1 + halfPhase b L x * r (boxToTorus b L x))

theorem cgoWaveR_torusToBox (ζ : ComplexVec3) {b : OrthonormalBasis (Fin 3) ℝ R3} {L : ℝ}
    (hL : 0 < L) (r : L2Torus3) (τ : UnitAddTorus (Fin 3)) :
    cgoWaveR ζ b L r (torusToBox b L τ) = cgoWave ζ b L r τ := by
  simp only [cgoWaveR, cgoWave, boxToTorus_torusToBox hL]

theorem aestronglyMeasurable_indicator_box {X : Set R3} (hX : MeasurableSet X)
    {b : OrthonormalBasis (Fin 3) ℝ R3} {L : ℝ} (hXbox : X ⊆ boxSet b L) {F : R3 → ℂ}
    (hF : AEStronglyMeasurable F ((volume : Measure R3).restrict X)) :
    AEStronglyMeasurable (X.indicator F) ((volume : Measure R3).restrict (boxSet b L)) := by
  rw [aestronglyMeasurable_indicator_iff hX, Measure.restrict_restrict hX,
    Set.inter_eq_left.mpr hXbox]
  exact hF

theorem memLp_comp_boxToTorus_restrict {X : Set R3} {b : OrthonormalBasis (Fin 3) ℝ R3} {L : ℝ}
    (hL : 0 < L) (hXbox : X ⊆ boxSet b L) (r : L2Torus3) :
    MemLp (fun x => r (boxToTorus b L x)) 2 ((volume : Measure R3).restrict X) :=
  (memLp_comp_boxToTorus hL (Lp.memLp r)).mono_measure
    (Measure.restrict_mono hXbox le_rfl)

/-- Multiplying an `L²(X)` function by a bounded one. -/
theorem memLp_mul_of_bound {X : Set R3} {F a : R3 → ℂ}
    (hF : MemLp F 2 ((volume : Measure R3).restrict X))
    (ha : AEStronglyMeasurable a ((volume : Measure R3).restrict X)) {C : ℝ}
    (hC : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖a y‖ ≤ C) :
    MemLp (fun y => a y * F y) 2 ((volume : Measure R3).restrict X) := by
  refine (hF.const_mul (C : ℂ)).of_le (ha.mul hF.aestronglyMeasurable) ?_
  filter_upwards [hC] with y hy
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hy
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC0]
  exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)

theorem memLp_cgoWaveR {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (ζ : ComplexVec3) {b : OrthonormalBasis (Fin 3) ℝ R3} {L : ℝ} (hL : 0 < L)
    (hRL : 2 * R < L) (r : L2Torus3) :
    MemLp (cgoWaveR ζ b L r) 2 ((volume : Measure R3).restrict X) := by
  have hXbox : X ⊆ boxSet b L := hXsub.trans (closedBall_subset_boxSet hRL b)
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have : IsFiniteMeasure ((volume : Measure R3).restrict X) :=
    isFiniteMeasure_restrict.mpr hXfin
  have hr := memLp_comp_boxToTorus_restrict hL hXbox r
  have h1 : MemLp (fun x => halfPhase b L x * r (boxToTorus b L x)) 2
      ((volume : Measure R3).restrict X) :=
    memLp_mul_of_bound hr (measurable_halfPhase b L).aestronglyMeasurable
      (Eventually.of_forall fun x => (norm_halfPhase b L x).le)
  have h2 : MemLp (fun x => 1 + halfPhase b L x * r (boxToTorus b L x)) 2
      ((volume : Measure R3).restrict X) :=
    (memLp_const 1).add h1
  refine memLp_mul_of_bound h2 (continuous_cgoPlaneWave ζ).aestronglyMeasurable
    (C := Real.exp (‖ζ.im‖ * R)) ?_
  filter_upwards [ae_restrict_mem hX] with y hy
  exact norm_cgoPlaneWave_le_of_mem hXsub ζ hy

end DualRunge

/-! ### Section 7: the core dual Runge lemma -/

section Core

/-- Torus pull-back of `1_X F e^{iζ·x} e^{iπ⟨b₂,x⟩/L}`: the left factor of the Parseval chain. -/
def cgoPairA (X : Set R3) (F : R3 → ℂ) (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (L : ℝ) (τ : UnitAddTorus (Fin 3)) : ℂ :=
  X.indicator (fun y => F y * cgoPlaneWave ζ y * halfPhase b L y) (torusToBox b L τ)

/-- Torus pull-back of `W e^{iζ·x} e^{iπ⟨b₂,x⟩/L} / k²`: the right factor of the Parseval
chain. -/
def cgoPairK (k : ℝ) (W : R3 → ℂ) (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (L : ℝ) (τ : UnitAddTorus (Fin 3)) : ℂ :=
  W (torusToBox b L τ) * cgoPlaneWave ζ (torusToBox b L τ) * halfPhase b L (torusToBox b L τ) /
    (k : ℂ) ^ 2

/-- **Step 1 of the dual Runge lemma:** if the volume potential `W = G h` vanishes outside the
ball, then `h` is orthogonal on `X` to the plane wave `e^{iζ·x}` for every `ζ · ζ = k²`. -/
theorem integral_mul_cgoPlaneWave_eq_zero_of_volumeRaw {k : ℝ} (hk : 0 < k) {X : Set R3}
    {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (h : SupportedL2 X hX)
    (hW0 : ∀ x : R3, R < ‖x‖ → helmholtzVolumeRaw k h (oneX X) x = 0)
    {ζ : ComplexVec3} (hζ : cdot ζ ζ = (k : ℂ) ^ 2) :
    ∫ y in X, (h : L2R 3) y * cgoPlaneWave ζ y = 0 := by
  have hk2 : ((k : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hk.ne')
  have hP := eigen_pairing_volumeRaw k hR hXsub h (oneX X) hW0 (contDiff_cgoPlaneWave ζ) 0
    (fun x => by
      have := laplacian_cgoPlaneWave ζ x
      rw [hζ] at this
      linear_combination this)
  rw [zero_mul] at hP
  have h2 : ∫ y in X, ((h : L2R 3) y * oneX X y) * cgoPlaneWave ζ y = 0 :=
    (mul_eq_zero.mp hP.symm).resolve_left hk2
  rw [← h2]
  refine integral_congr_ae ?_
  filter_upwards [oneX_coeFn X] with y hy
  rw [hy, mul_one]

theorem memLp_cgoPairA {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {F : R3 → ℂ} (hF : MemLp F 2 volume)
    (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) :
    MemLp (cgoPairA X F ζ b L) 2 torusMeasure3 := by
  set CE : ℝ := Real.exp (‖ζ.im‖ * R) with hCE
  have hCE0 : 0 ≤ CE := (Real.exp_pos _).le
  have hE0bd : ∀ x : R3, ‖x‖ ≤ R → ‖cgoPlaneWave ζ x‖ ≤ CE := fun x hx =>
    (norm_cgoPlaneWave_le ζ x).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))
  obtain ⟨FA, hFA⟩ : ∃ FA : R3 → ℂ,
      FA = X.indicator (fun y => F y * cgoPlaneWave ζ y * halfPhase b L y) :=
    ⟨_, rfl⟩
  have hFAmem : MemLp FA 2 volume := by
    have hmeas : AEStronglyMeasurable FA volume := by
      rw [hFA, aestronglyMeasurable_indicator_iff hX]
      exact (hF.aestronglyMeasurable.restrict.mul
        (continuous_cgoPlaneWave ζ).aestronglyMeasurable).mul
        (measurable_halfPhase b L).aestronglyMeasurable
    refine (hF.const_mul (CE : ℂ)).of_le hmeas (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ X
    · have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
      rw [hFA, Set.indicator_of_mem hy, norm_mul, norm_mul, norm_halfPhase, mul_one, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hCE0, mul_comm CE]
      exact mul_le_mul_of_nonneg_left (hE0bd y hyR) (norm_nonneg _)
    · rw [hFA, Set.indicator_of_notMem hy, norm_zero]; positivity
  have hA : cgoPairA X F ζ b L = fun τ => FA (torusToBox b L τ) := by rw [hFA]; rfl
  rw [hA]
  exact memLp_comp_torusToBox hL (hFAmem.restrict _)

theorem memLp_cgoPairK (k : ℝ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (h : SupportedL2 X hX)
    (hW0 : ∀ x : R3, R < ‖x‖ → helmholtzVolumeRaw k h (oneX X) x = 0)
    (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) :
    MemLp (cgoPairK k (helmholtzVolumeRaw k h (oneX X)) ζ b L) 2 torusMeasure3 := by
  set W : R3 → ℂ := helmholtzVolumeRaw k h (oneX X) with hWdef
  set CE : ℝ := Real.exp (‖ζ.im‖ * R) with hCE
  have hE0bd : ∀ x : R3, ‖x‖ ≤ R → ‖cgoPlaneWave ζ x‖ ≤ CE := fun x hx =>
    (norm_cgoPlaneWave_le ζ x).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))
  set CW : ℝ := k ^ 2 * (Real.sqrt (R / (2 * Real.pi)) * ‖h‖ * ‖oneX X‖) with hCW
  have hCW0 : 0 ≤ CW := by positivity
  have hWbd : ∀ x : R3, ‖W x‖ ≤ CW := by
    intro x
    by_cases hx : ‖x‖ ≤ R
    · exact helmholtzVolumeRaw_norm_le_of_norm_le k hR hXsub h (oneX X) hx
    · rw [hW0 x (lt_of_not_ge hx), norm_zero]; exact hCW0
  have hWmeas : AEStronglyMeasurable W volume :=
    aestronglyMeasurable_helmholtzVolumeRaw_volume k h (oneX X)
  obtain ⟨FK, hFK⟩ : ∃ FK : R3 → ℂ,
      FK = fun y => W y * cgoPlaneWave ζ y * halfPhase b L y / (k : ℂ) ^ 2 := ⟨_, rfl⟩
  have hFKmeas : AEStronglyMeasurable FK volume := by
    rw [hFK]
    exact aestronglyMeasurable_div_const'
      ((hWmeas.mul (continuous_cgoPlaneWave ζ).aestronglyMeasurable).mul
        (measurable_halfPhase b L).aestronglyMeasurable) _
  have hFKbd : ∀ x, ‖FK x‖ ≤ CW * CE / k ^ 2 := by
    intro x
    simp only [hFK]
    rw [norm_div, norm_mul, norm_mul, norm_halfPhase, mul_one, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    by_cases hx : ‖x‖ ≤ R
    · exact mul_le_mul (hWbd x) (hE0bd x hx) (norm_nonneg _) hCW0
    · rw [hW0 x (lt_of_not_ge hx), norm_zero, zero_mul]; positivity
  have hK : cgoPairK k W ζ b L = fun τ => FK (torusToBox b L τ) := by rw [hFK]; rfl
  rw [hK]
  exact MemLp.of_bound
    (hFKmeas.comp_quasiMeasurePreserving (quasiMeasurePreserving_torusToBox hL))
    (CW * CE / k ^ 2) (Eventually.of_forall fun τ => hFKbd _)

/-- **Mode relation of the Parseval chain:** the `n`-th torus Fourier coefficient of the left
factor is `λ_n` times that of the right factor (the test identity for `E_n = e^{iζ·x} φ_n`). -/
theorem mFourier_cgoPairA {k : ℝ} (hk : 0 < k) {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (h : SupportedL2 X hX)
    (hW0 : ∀ x : R3, R < ‖x‖ → helmholtzVolumeRaw k h (oneX X) x = 0)
    {ζ : ComplexVec3} (hζ : cdot ζ ζ = (k : ℂ) ^ 2) (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ}
    (hL : 0 < L) (hRL : 2 * R < L) (n : Fin 3 → ℤ) :
    ∫ τ, UnitAddTorus.mFourier n τ * cgoPairA X (h : L2R 3) ζ b L τ ∂torusMeasure3 =
      faddeevEigG ζ b L n * ∫ τ, UnitAddTorus.mFourier n τ *
        cgoPairK k (helmholtzVolumeRaw k h (oneX X)) ζ b L τ ∂torusMeasure3 := by
  set W : R3 → ℂ := helmholtzVolumeRaw k h (oneX X) with hWdef
  have hk2 : ((k : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hk.ne')
  have hXbox : X ⊆ boxSet b L := hXsub.trans (closedBall_subset_boxSet hRL b)
  have hballbox : Metric.closedBall (0 : R3) R ⊆ boxSet b L := closedBall_subset_boxSet hRL b
  have hWmeas : AEStronglyMeasurable W volume :=
    aestronglyMeasurable_helmholtzVolumeRaw_volume k h (oneX X)
  obtain ⟨En, hEn⟩ : ∃ En : R3 → ℂ, En = fun y => cgoPlaneWave ζ y * shiftedMode b L n y :=
    ⟨_, rfl⟩
  have hEnc : Continuous En := by
    rw [hEn]; exact (contDiff_cgoPlaneWave_mul_shiftedMode ζ b L n).continuous
  have hAn : ∫ τ, UnitAddTorus.mFourier n τ * cgoPairA X (h : L2R 3) ζ b L τ ∂torusMeasure3 =
      (L ^ 3)⁻¹ • ∫ y in X, (h : L2R 3) y * En y := by
    have hpt : ∀ τ, UnitAddTorus.mFourier n τ * cgoPairA X (h : L2R 3) ζ b L τ =
        X.indicator (fun y => (h : L2R 3) y * En y) (torusToBox b L τ) := by
      intro τ
      by_cases hx : torusToBox b L τ ∈ X
      · simp only [cgoPairA, hEn, Set.indicator_of_mem hx, shiftedMode_torusToBox hL]
        ring
      · simp only [cgoPairA, Set.indicator_of_notMem hx, mul_zero]
    simp_rw [hpt]
    rw [integral_torusToBox b hL (f := X.indicator (fun y => (h : L2R 3) y * En y))
        (aestronglyMeasurable_indicator_box hX hXbox
        ((Lp.aestronglyMeasurable (h : L2R 3)).restrict.mul hEnc.aestronglyMeasurable)),
      setIntegral_indicator hX, Set.inter_eq_right.mpr hXbox]
  have hKn : ∫ τ, UnitAddTorus.mFourier n τ * cgoPairK k W ζ b L τ ∂torusMeasure3 =
      (L ^ 3)⁻¹ • ((∫ y, W y * En y) / (k : ℂ) ^ 2) := by
    have hpt : ∀ τ, UnitAddTorus.mFourier n τ * cgoPairK k W ζ b L τ =
        (fun y => W y * En y / (k : ℂ) ^ 2) (torusToBox b L τ) := by
      intro τ
      simp only [cgoPairK, hEn, shiftedMode_torusToBox hL]
      ring
    simp_rw [hpt]
    rw [integral_torusToBox b hL (f := fun y => W y * En y / (k : ℂ) ^ 2)
        (aestronglyMeasurable_div_const' (hWmeas.mul hEnc.aestronglyMeasurable) _).restrict,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        have hxR : R < ‖x‖ := by
          by_contra hcon
          exact hx (hballbox (by
            rw [Metric.mem_closedBall, dist_zero_right]; exact not_lt.mp hcon))
        rw [hW0 x hxR, zero_mul, zero_div]),
      integral_div]
  have hP := eigen_pairing_volumeRaw k hR hXsub h (oneX X) hW0
    (contDiff_cgoPlaneWave_mul_shiftedMode ζ b L n) (faddeevEigG ζ b L n)
    (fun x => helmholtz_planeWave_mul_shiftedModeG ζ b hζ L n x)
  have hone : ∫ y in X, ((h : L2R 3) y * oneX X y) * En y = ∫ y in X, (h : L2R 3) y * En y := by
    refine integral_congr_ae ?_
    filter_upwards [oneX_coeFn X] with y hy
    rw [hy, mul_one]
  simp only [hEn] at hone hAn hKn
  rw [hone] at hP
  have hI : ∫ y in X, (h : L2R 3) y * (cgoPlaneWave ζ y * shiftedMode b L n y) =
      faddeevEigG ζ b L n * (∫ y, W y * (cgoPlaneWave ζ y * shiftedMode b L n y)) /
        (k : ℂ) ^ 2 := by
    rw [eq_div_iff hk2, hWdef]
    linear_combination -hP
  rw [hAn, hKn, Complex.real_smul, Complex.real_smul, hI]
  ring

/-- The left side of the Parseval chain, moved from `X` to the torus. -/
theorem integral_mul_cgoTail_eq_torus {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {F : R3 → ℂ} (hF : AEStronglyMeasurable F volume)
    (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L)
    (hRL : 2 * R < L) (r : L2Torus3) :
    ∫ y in X, F y * (cgoPlaneWave ζ y * (halfPhase b L y * r (boxToTorus b L y))) =
      ((L ^ 3 : ℝ) : ℂ) * ∫ τ, cgoPairA X F ζ b L τ * r τ ∂torusMeasure3 := by
  have hXbox : X ⊆ boxSet b L := hXsub.trans (closedBall_subset_boxSet hRL b)
  have hL3 : ((L ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos hL 3).ne'
  have hrX := memLp_comp_boxToTorus_restrict hL hXbox r
  have hpt : ∀ τ, cgoPairA X F ζ b L τ * r τ = X.indicator (fun y => F y * (cgoPlaneWave ζ y *
      (halfPhase b L y * r (boxToTorus b L y)))) (torusToBox b L τ) := by
    intro τ
    by_cases hx : torusToBox b L τ ∈ X
    · simp only [cgoPairA, Set.indicator_of_mem hx, boxToTorus_torusToBox hL]
      ring
    · simp only [cgoPairA, Set.indicator_of_notMem hx, zero_mul]
  simp_rw [hpt]
  rw [integral_torusToBox b hL (f := X.indicator (fun y => F y * (cgoPlaneWave ζ y *
      (halfPhase b L y * r (boxToTorus b L y))))) (aestronglyMeasurable_indicator_box hX hXbox
      (hF.restrict.mul
        ((continuous_cgoPlaneWave ζ).aestronglyMeasurable.mul
          ((measurable_halfPhase b L).aestronglyMeasurable.mul hrX.aestronglyMeasurable)))),
    setIntegral_indicator hX, Set.inter_eq_right.mpr hXbox, Complex.real_smul,
    ← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ hL3, one_mul]

/-- The right side of the Parseval chain, moved from the torus back to `X`. -/
theorem integral_cgoPairK_mul_contrast {k : ℝ} (hk : 0 < k) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : LInfR3 X) {W : R3 → ℂ}
    (hWmeas : AEStronglyMeasurable W volume) (ζ : ComplexVec3)
    (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) (hRL : 2 * R < L) (r : L2Torus3) :
    ∫ τ, cgoPairK k W ζ b L τ *
        (torusContrastMulCLM k hX η b hL r + torusSource k hX η b hL) τ ∂torusMeasure3 =
      ((L ^ 3)⁻¹ : ℝ) • ∫ y in X, η y * W y * cgoWaveR ζ b L r y := by
  have hk0 : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hXbox : X ⊆ boxSet b L := hXsub.trans (closedBall_subset_boxSet hRL b)
  have hwL2 : MemLp (cgoWaveR ζ b L r) 2 ((volume : Measure R3).restrict X) :=
    memLp_cgoWaveR hX hXsub ζ hL hRL r
  set Mr : L2Torus3 := torusContrastMulCLM k hX η b hL r with hMr
  set src : L2Torus3 := torusSource k hX η b hL with hsrc
  have hsrc_ae : (src : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3] fun τ =>
      conj (halfPhase b L (torusToBox b L τ)) * torusContrastFun k η b L τ := by
    rw [hsrc]; unfold torusSource; exact MemLp.coeFn_toLp _
  have hpt : ∀ᵐ τ ∂torusMeasure3, cgoPairK k W ζ b L τ * (Mr + src) τ =
      X.indicator (fun y => η y * W y * cgoWaveR ζ b L r y) (torusToBox b L τ) := by
    filter_upwards [Lp.coeFn_add Mr src, torusContrastMulCLM_coeFn k hX η b hL r, hsrc_ae]
      with τ h1 h2 h3
    rw [h1, Pi.add_apply, hMr, h2, h3]
    by_cases hx : torusToBox b L τ ∈ X
    · have hpc : halfPhase b L (torusToBox b L τ) *
          conj (halfPhase b L (torusToBox b L τ)) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_halfPhase]; simp
      simp only [cgoPairK, torusContrastFun, Set.indicator_of_mem hx, cgoWaveR,
        boxToTorus_torusToBox hL]
      push_cast
      field_simp
      linear_combination (W (torusToBox b L τ) * cgoPlaneWave ζ (torusToBox b L τ) *
        η (torusToBox b L τ)) * hpc
    · simp only [torusContrastFun, Set.indicator_of_notMem hx]
      ring
  rw [integral_congr_ae hpt, integral_torusToBox b hL
    (f := X.indicator (fun y => η y * W y * cgoWaveR ζ b L r y))
    (aestronglyMeasurable_indicator_box hX hXbox
      (((Lp.aestronglyMeasurable η).mul hWmeas.restrict).mul hwL2.aestronglyMeasurable)),
    setIntegral_indicator hX, Set.inter_eq_right.mpr hXbox]

/-- **Step 2 of the dual Runge lemma (the Parseval chain):** if `G h` vanishes outside the ball,
`∫_X h e^{iζ·x} e^{iπ⟨b₂,x⟩/L} r = ∫_X η (G h) w` for the CGO remainder `r` and wave `w` of `η`. -/
theorem integral_mul_cgoTail_eq {k : ℝ} (hk : 0 < k) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : LInfR3 X)
    (h : SupportedL2 X hX) (hW0 : ∀ x : R3, R < ‖x‖ → helmholtzVolumeRaw k h (oneX X) x = 0)
    {ζ : ComplexVec3} (hζ : cdot ζ ζ = (k : ℂ) ^ 2) {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}
    (hadm : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (hRL : 2 * R < L)
    (hc : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < c) :
    ∫ y in X, (h : L2R 3) y * (cgoPlaneWave ζ y *
        (halfPhase b L y * cgoRemainderG ζ b k hX η hadm hL (boxToTorus b L y))) =
      ∫ y in X, η y * helmholtzVolumeRaw k h (oneX X) y *
        cgoWaveR ζ b L (cgoRemainderG ζ b k hX η hadm hL) y := by
  have hL3 : ((L ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos hL 3).ne'
  have hfix : cgoRemainderG ζ b k hX η hadm hL = faddeevTorusOpG ζ b hadm hL
      (torusContrastMulCLM k hX η b hL (cgoRemainderG ζ b k hX η hadm hL) +
        torusSource k hX η b hL) := by
    have hsol := cgoRemainderG_solves ζ b k hX η hadm hL hc
    rw [map_add, ← hsol]
    abel
  have hPars := integral_mul_faddeevTorusOpG hadm hL
    (memLp_cgoPairA hX hXsub (Lp.memLp (h : L2R 3)) ζ b hL)
    (memLp_cgoPairK k hR hXsub h hW0 ζ b hL)
    (fun n => mFourier_cgoPairA hk hR hXsub h hW0 hζ b hL hRL n)
    (torusContrastMulCLM k hX η b hL (cgoRemainderG ζ b k hX η hadm hL) +
      torusSource k hX η b hL)
  rw [← hfix] at hPars
  rw [integral_mul_cgoTail_eq_torus hX hXsub (Lp.aestronglyMeasurable (h : L2R 3)) ζ b hL hRL,
    hPars, integral_cgoPairK_mul_contrast hk hX hXsub η
      (aestronglyMeasurable_helmholtzVolumeRaw_volume k h (oneX X)) ζ b hL hRL,
    Complex.real_smul, ← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ hL3, one_mul]

/-- **Dual Runge density for Faddeev–Hähner CGO waves (3D).** Let `η ∈ L^∞(X)` be non-resonant
at `k > 0`. If `g ∈ L²(X)` is orthogonal to the total fields `u^θ = (1 - G η)⁻¹ e^{ik⟨·,θ⟩}` of
all unit plane waves, then `g` is orthogonal to the CGO wave
`w = e^{iζ·x} (1 + e^{iπ⟨b₂,x⟩/L} r)` of `η` for every complex direction `ζ` with `ζ · ζ = k²`,
admissible for the frame `b` at a level `c > L k² ‖η‖ / 2π`, and every box `L > 2R`. -/
theorem integral_mul_cgoWaveR_eq_zero {k : ℝ} (hk : 0 < k) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (g : SupportedL2 X hX)
    (horth : ∀ θ : R3, ‖θ‖ = 1 → ∫ y in X, (g : L2R 3) y *
      totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) θ y = 0)
    {ζ : ComplexVec3} (hζ : cdot ζ ζ = (k : ℂ) ^ 2) {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}
    (hadm : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (hRL : 2 * R < L)
    (hc : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < c) :
    ∫ y in X, (g : L2R 3) y * cgoWaveR ζ b L (cgoRemainderG ζ b k hX η hadm hL) y = 0 := by
  set! ηs := lInfToSupportedL2 hX hR hXsub η with hηs
  set! U := transposeU k hR hXsub ηs g with hU
  set! h := transposeH k hR hXsub ηs g with hh
  set! W : R3 → ℂ := helmholtzVolumeRaw k h (oneX X) with hWdef
  set! r := cgoRemainderG ζ b k hX η hadm hL with hr
  set! wR : R3 → ℂ := cgoWaveR ζ b L r with hwR
  set! μX : Measure R3 := (volume : Measure R3).restrict X with hμX
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have : IsFiniteMeasure μX := isFiniteMeasure_restrict.mpr hXfin
  have hXbox : X ⊆ boxSet b L := hXsub.trans (closedBall_subset_boxSet hRL b)
  -- Rellich: `W` vanishes outside the ball; on `X` it is `U`
  have hW0 : ∀ x : R3, R < ‖x‖ → W x = 0 := fun x hx =>
    helmholtzVolumeRaw_eq_zero_of_farField_eq_zero hk hR.le hXsub h (oneX X)
      (fun ω hω => farField_transposeH_eq_zero hR hXsub ηs hunit g horth ω hω) hx
  have hWU : W =ᵐ[μX] U := helmholtzVolumeRaw_transposeH_ae hR hXsub ηs hunit g
  have hηX : ∀ᵐ y ∂μX, (ηs : L2R 3) y = η y := by
    filter_upwards [ae_restrict_of_ae (contrastExtL2_coeFn hX hR hXsub η), ae_restrict_mem hX]
      with y h1 hyX
    rw [hηs, lInfToSupportedL2_coe, h1, contrastExt, Set.indicator_of_mem hyX]
  have hhX : ∀ᵐ y ∂μX, (h : L2R 3) y = (g : L2R 3) y + η y * U y := by
    filter_upwards [ae_restrict_of_ae (transposeH_coeFn hR hXsub ηs g), ae_restrict_mem hX, hηX]
      with y h1 hyX h2
    rw [h1, Set.indicator_of_mem hyX, h2]
  set! CE : ℝ := Real.exp (‖ζ.im‖ * R) with hCE
  have hE0meas : Continuous (cgoPlaneWave ζ) := continuous_cgoPlaneWave ζ
  have hpmeas : Measurable (halfPhase b L) := measurable_halfPhase b L
  have hrX := memLp_comp_boxToTorus_restrict hL hXbox r
  have hhL2 : MemLp (fun y => (h : L2R 3) y) 2 μX := (Lp.memLp (h : L2R 3)).restrict X
  have hwL2 : MemLp wR 2 μX := memLp_cgoWaveR hX hXsub ζ hL hRL r
  have hE0X : ∀ᵐ y ∂μX, ‖cgoPlaneWave ζ y‖ ≤ CE := by
    filter_upwards [ae_restrict_mem hX] with y hy
    exact norm_cgoPlaneWave_le_of_mem hXsub ζ hy
  -- Step 1: `∫_X h e^{iζ·x} = 0`
  have hI1 : ∫ y in X, (h : L2R 3) y * cgoPlaneWave ζ y = 0 :=
    integral_mul_cgoPlaneWave_eq_zero_of_volumeRaw hk hR hXsub h hW0 hζ
  -- Step 2: the Parseval chain `∫_X h e^{iζ·x} φ r = ∫_X η W w`
  have hI2 : ∫ y in X, (h : L2R 3) y * (cgoPlaneWave ζ y *
        (halfPhase b L y * r (boxToTorus b L y))) = ∫ y in X, η y * W y * wR y :=
    integral_mul_cgoTail_eq hk hR hXsub η h hW0 hζ hadm hL hRL hc
  -- Step 3: assemble
  have hE0L2 : MemLp (cgoPlaneWave ζ) 2 μX :=
    MemLp.of_bound hE0meas.aestronglyMeasurable CE hE0X
  have hηbd : ∀ᵐ y ∂μX, ‖η y‖ ≤ ‖η‖ := ae_norm_le_LInfR3_norm η
  have hUbd : ∀ᵐ y ∂μX, ‖U y‖ ≤ ‖U‖ := ae_norm_le_LInfR3_norm U
  have hηU : MemLp (fun y => η y * U y) 2 μX := by
    refine MemLp.of_bound ((Lp.aestronglyMeasurable η).mul (Lp.aestronglyMeasurable U))
      (‖η‖ * ‖U‖) ?_
    filter_upwards [hηbd, hUbd] with y h1 h2
    rw [norm_mul]; exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
  have hphr : MemLp (fun y => cgoPlaneWave ζ y * (halfPhase b L y * r (boxToTorus b L y))) 2 μX :=
    memLp_mul_of_bound (memLp_mul_of_bound hrX hpmeas.aestronglyMeasurable
      (Eventually.of_forall fun x => (norm_halfPhase b L x).le))
      hE0meas.aestronglyMeasurable hE0X
  have hint_hw : Integrable (fun y => (h : L2R 3) y * wR y) μX := hhL2.integrable_mul hwL2
  have hint_ηUw : Integrable (fun y => η y * U y * wR y) μX := hηU.integrable_mul hwL2
  have hint_hE0 : Integrable (fun y => (h : L2R 3) y * cgoPlaneWave ζ y) μX :=
    hhL2.integrable_mul hE0L2
  have hint_hphr : Integrable (fun y => (h : L2R 3) y *
      (cgoPlaneWave ζ y * (halfPhase b L y * r (boxToTorus b L y)))) μX :=
    hhL2.integrable_mul hphr
  have hsplit_h : ∫ y in X, (h : L2R 3) y * wR y =
      (∫ y in X, (h : L2R 3) y * cgoPlaneWave ζ y) + ∫ y in X, (h : L2R 3) y *
        (cgoPlaneWave ζ y * (halfPhase b L y * r (boxToTorus b L y))) := by
    rw [← integral_add hint_hE0 hint_hphr]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hwR, cgoWaveR]
    ring
  have hWUint : ∫ y in X, η y * W y * wR y = ∫ y in X, η y * U y * wR y := by
    refine integral_congr_ae ?_
    filter_upwards [hWU] with y hy
    rw [hy]
  have hg : ∫ y in X, (g : L2R 3) y * wR y =
      (∫ y in X, (h : L2R 3) y * wR y) - ∫ y in X, η y * U y * wR y := by
    rw [← integral_sub hint_hw hint_ηUw]
    refine integral_congr_ae ?_
    filter_upwards [hhX] with y hy
    rw [hy]
    ring
  rw [hg, hsplit_h, hI1, hI2, hWUint]
  ring

end Core

/-! ### Section 8: Ramm's Property C and plane-wave uniqueness without a Property C hypothesis -/

section PropertyC

variable {X : Set R3}

theorem memLp_indicator_of_restrict (hX : MeasurableSet X) {F : R3 → ℂ}
    (hF : MemLp F 2 ((volume : Measure R3).restrict X)) :
    MemLp (X.indicator F) 2 (volume : Measure R3) :=
  (memLp_indicator_iff_restrict hX.nullMeasurableSet).mpr hF

/-- **Step A of Property C:** orthogonality of `f u₂^ω` to all total fields `u₁^θ` passes to
the CGO wave `w₁` of `η₁` (the dual Runge lemma applied to `g = f u₂^ω`). -/
theorem integral_mul_totalField_mul_cgoWaveR_eq_zero {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η₁ η₂ : LInfR3 X)
    (hunit₁ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)))
    (f : LInfR3 X)
    (hf : ∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
      ∫ y in X, totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) ω y *
        (((lInfToSupportedL2 hX hR hXsub f : SupportedL2 X hX) : L2R 3) y *
          totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ y) = 0)
    {ω : R3} (hω : ‖ω‖ = 1) {ζ : ComplexVec3} (hζ : cdot ζ ζ = (k : ℂ) ^ 2)
    {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ} (hadm : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) (hRL : 2 * R < L) (hc : L * k ^ 2 * ‖η₁‖ / (2 * Real.pi) < c) :
    ∫ y in X, f y * totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) ω y *
      cgoWaveR ζ b L (cgoRemainderG ζ b k hX η₁ hadm hL) y = 0 := by
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have : IsFiniteMeasure ((volume : Measure R3).restrict X) := isFiniteMeasure_restrict.mpr hXfin
  have hfX : ∀ᵐ y ∂((volume : Measure R3).restrict X),
      ((lInfToSupportedL2 hX hR hXsub f : SupportedL2 X hX) : L2R 3) y = f y := by
    filter_upwards [ae_restrict_of_ae (contrastExtL2_coeFn hX hR hXsub f), ae_restrict_mem hX]
      with y h1 hyX
    rw [lInfToSupportedL2_coe, h1, contrastExt, Set.indicator_of_mem hyX]
  have hfbd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖f y‖ ≤ ‖f‖ :=
    ae_norm_le_LInfR3_norm f
  have hmem : MemLp (fun y => f y *
      totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) ω y) 2
      ((volume : Measure R3).restrict X) := by
    refine MemLp.of_bound ((Lp.aestronglyMeasurable f).mul
      (Lp.aestronglyMeasurable (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) ω)))
      (‖f‖ * ‖totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) ω‖) ?_
    filter_upwards [hfbd, ae_norm_le_LInfR3_norm
        (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) ω)] with y h1 h2
    rw [norm_mul]; exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
  obtain ⟨gω, hgωdef⟩ : ∃ gω : SupportedL2 X hX,
      gω = supportedOf hX _ (memLp_indicator_of_restrict hX hmem)
        (indicator_notMem_eq_zero _) := ⟨_, rfl⟩
  have hgω : ∀ᵐ y ∂((volume : Measure R3).restrict X),
      (gω : L2R 3) y = f y * totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) ω y := by
    filter_upwards [ae_restrict_of_ae (supportedOf_coeFn hX _
      (memLp_indicator_of_restrict hX hmem) (indicator_notMem_eq_zero _)), ae_restrict_mem hX]
      with y h1 hyX
    rw [hgωdef, h1, Set.indicator_of_mem hyX]
  have hcore := integral_mul_cgoWaveR_eq_zero hk hR hXsub η₁ hunit₁ gω
    (fun θ hθ => by
      refine Eq.trans (integral_congr_ae ?_) (hf θ ω hθ hω)
      filter_upwards [hgω, hfX] with y h1 h2
      rw [h1, h2]; ring)
    hζ hadm hL hRL hc
  rw [← hcore]
  refine integral_congr_ae ?_
  filter_upwards [hgω] with y h1
  rw [h1]

/-- **Ramm's Property C (3D), proved.** For bounded contrasts `η₁, η₂ ∈ L^∞(X)`, both
non-resonant at `k > 0`, the products `u₂^ω u₁^θ` of physical total fields are complete:
a bounded `f` with `∫_X u₂^ω f u₁^θ = 0` for all `θ, ω ∈ S²` vanishes. -/
theorem rammPropertyC_holds {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η₁ η₂ : LInfR3 X)
    (hunit₁ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)))
    (hunit₂ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂))) :
    RammPropertyC k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)
      (lInfToSupportedL2 hX hR hXsub η₂) := by
  intro f hf
  set! L : ℝ := 2 * R + 1 with hLdef
  have hRL : 2 * R < L := by rw [hLdef]; linarith
  have hL : 0 < L := by rw [hLdef]; linarith
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have : IsFiniteMeasure ((volume : Measure R3).restrict X) := isFiniteMeasure_restrict.mpr hXfin
  have hXbox : ∀ b : OrthonormalBasis (Fin 3) ℝ R3, X ⊆ boxSet b L := fun b =>
    hXsub.trans (closedBall_subset_boxSet hRL b)
  have hfbd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖f y‖ ≤ ‖f‖ :=
    ae_norm_le_LInfR3_norm f
  refine eq_zero_of_cgoProducts_orthogonal hX hR hXsub k η₁ η₂ f hRL fun ξ => ?_
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (L * k ^ 2 * ‖η₁‖ / (2 * Real.pi)),
    eventually_gt_atTop (L * k ^ 2 * ‖η₂‖ / (2 * Real.pi))] with s hs hs₁ hs₂
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : L2Torus3,
      r₁ = cgoRemainderG (cgoVec2 ξ k s) (cgoFrame ξ) k hX η₁
        (admissible_cgoVec2 ξ k hs) hL := ⟨_, rfl⟩
  obtain ⟨r₂, hr₂⟩ : ∃ r₂ : L2Torus3,
      r₂ = cgoRemainderG (cgoVec1Neg ξ k s) (cgoFrame ξ) k hX η₂
        (admissible_cgoVec1Neg ξ k hs) hL :=
    ⟨_, rfl⟩
  obtain ⟨w₁, hw₁⟩ : ∃ w₁ : R3 → ℂ, w₁ = cgoWaveR (cgoVec2 ξ k s) (cgoFrame ξ) L r₁ := ⟨_, rfl⟩
  obtain ⟨w₂, hw₂⟩ : ∃ w₂ : R3 → ℂ, w₂ = cgoWaveR (cgoVec1Neg ξ k s) (cgoFrame ξ) L r₂ := ⟨_, rfl⟩
  have hw₁L2 : MemLp w₁ 2 ((volume : Measure R3).restrict X) := by
    rw [hw₁]; exact memLp_cgoWaveR hX hXsub _ hL hRL r₁
  have hw₂L2 : MemLp w₂ 2 ((volume : Measure R3).restrict X) := by
    rw [hw₂]; exact memLp_cgoWaveR hX hXsub _ hL hRL r₂
  -- Step A: for each `ω`, move orthogonality from `u₁^θ` to `w₁`
  have hA : ∀ ω : R3, ‖ω‖ = 1 →
      ∫ y in X, f y * totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) ω y *
        w₁ y = 0 := fun ω hω => by
    rw [hw₁, hr₁]
    exact integral_mul_totalField_mul_cgoWaveR_eq_zero hk hX hR hXsub η₁ η₂ hunit₁ f hf hω
      (cdot_cgoVec2_self ξ k s) (admissible_cgoVec2 ξ k hs) hL hRL hs₁
  -- Step B: move orthogonality from `u₂^ω` to `w₂`
  have hmemB : MemLp (fun y => f y * w₁ y) 2 ((volume : Measure R3).restrict X) :=
    memLp_mul_of_bound hw₁L2 (Lp.aestronglyMeasurable f) hfbd
  obtain ⟨g', hg'def⟩ : ∃ g' : SupportedL2 X hX,
      g' = supportedOf hX _ (memLp_indicator_of_restrict hX hmemB)
        (indicator_notMem_eq_zero _) := ⟨_, rfl⟩
  have hg' : ∀ᵐ y ∂((volume : Measure R3).restrict X), (g' : L2R 3) y = f y * w₁ y := by
    filter_upwards [ae_restrict_of_ae (supportedOf_coeFn hX _
      (memLp_indicator_of_restrict hX hmemB) (indicator_notMem_eq_zero _)), ae_restrict_mem hX]
      with y h1 hyX
    rw [hg'def, h1, Set.indicator_of_mem hyX]
  have hB := integral_mul_cgoWaveR_eq_zero hk hR hXsub η₂ hunit₂ g'
    (fun ω hω => by
      rw [← hA ω hω]
      refine integral_congr_ae ?_
      filter_upwards [hg'] with y h1
      rw [h1]; ring)
    (cdot_cgoVec1Neg_self ξ k s) (admissible_cgoVec1Neg ξ k hs) hL hRL hs₂
  have hfw : ∫ y in X, f y * w₂ y * w₁ y = 0 := by
    rw [hw₂, hr₂, ← hB]
    refine integral_congr_ae ?_
    filter_upwards [hg'] with y h1
    rw [h1]; ring
  -- the CGO product pairing is this integral
  simp only [cgoProductPairing, hs, ↓reduceDIte]
  rw [← hr₁, ← hr₂]
  have hpt : ∀ τ, torusContrastFun 1 f (cgoFrame ξ) L τ *
      cgoWave (cgoVec1Neg ξ k s) (cgoFrame ξ) L r₂ τ * cgoWave (cgoVec2 ξ k s) (cgoFrame ξ) L r₁ τ =
      X.indicator (fun y => f y * w₂ y * w₁ y) (torusToBox (cgoFrame ξ) L τ) := by
    intro τ
    rw [← cgoWaveR_torusToBox _ hL, ← cgoWaveR_torusToBox _ hL]
    by_cases hx : torusToBox (cgoFrame ξ) L τ ∈ X
    · simp only [torusContrastFun, Set.indicator_of_mem hx, hw₁, hw₂]
      push_cast; ring
    · simp only [torusContrastFun, Set.indicator_of_notMem hx]
      ring
  simp_rw [hpt]
  rw [integral_torusToBox (cgoFrame ξ) hL (f := X.indicator (fun y => f y * w₂ y * w₁ y))
      (aestronglyMeasurable_indicator_box hX (hXbox (cgoFrame ξ))
      (((Lp.aestronglyMeasurable f).mul hw₂L2.aestronglyMeasurable).mul
        hw₁L2.aestronglyMeasurable)),
    setIntegral_indicator hX, Set.inter_eq_right.mpr (hXbox (cgoFrame ξ)), hfw, smul_zero, mul_zero]

/-- **Physical plane-wave far-field uniqueness (3D), no Property C hypothesis:** two bounded
contrasts on `X`, both non-resonant at one `k > 0` (an explicit hypothesis here), with equal
plane-wave far-field patterns `A(ω; θ)` for all `θ, ω ∈ S²`, coincide. -/
theorem planeWave_farField_uniqueness {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η₁ η₂ : LInfR3 X)
    (hunit₁ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)))
    (hunit₂ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)))
    (hdata : ∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
      farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω =
        farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω) :
    η₁ = η₂ :=
  planeWave_farField_uniqueness_of_propertyC hk.ne' hX hR hXsub η₁ η₂ hunit₁ hunit₂
    (rammPropertyC_holds hk hX hR hXsub η₁ η₂ hunit₁ hunit₂) hdata

/-- **Physical plane-wave far fields determine the CGO data of the master theorem (3D)**, with
no Property C hypothesis (non-resonance `IsUnit (1 - G η)` of both contrasts is still assumed). -/
theorem planeWave_farField_determines_cgo_data_uncond {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η₁ η₂ : LInfR3 X)
    (hunit₁ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)))
    (hunit₂ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)))
    (hdata : ∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
      farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω =
        farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω) :
    (∀ (ξ : R3) (s : ℝ) {L : ℝ} (hRL : 2 * R < L),
      cgoScatteringTransform hX hR hXsub k η₁ ξ s hRL =
        cgoScatteringTransform hX hR hXsub k η₂ ξ s hRL) ∧
    (∀ (ξ : R3) {s : ℝ} (hs : 0 < s) {L : ℝ} (hRL : 2 * R < L) (z : ComplexVec3),
      farFieldComplexL23D k η₁ (cgoWavefieldL2 hX hR hXsub ξ k η₁ hs hRL) z =
        farFieldComplexL23D k η₂ (cgoWavefieldL2 hX hR hXsub ξ k η₂ hs hRL) z) :=
  planeWave_farField_determines_cgo_data hk.ne' hX hR hXsub η₁ η₂ hunit₁ hunit₂
    (rammPropertyC_holds hk hX hR hXsub η₁ η₂ hunit₁ hunit₂) hdata

end PropertyC

end MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
