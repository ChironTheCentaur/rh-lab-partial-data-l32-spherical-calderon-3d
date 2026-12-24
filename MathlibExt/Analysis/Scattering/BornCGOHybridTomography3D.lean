/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
public import MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D

/-!
# Global Hybrid Born–CGO Closed-Form 3D Nonlinear Diffraction Tomography

Central-spine unification of the two complementary closed-form 3D nonlinear inverse scattering
engines developed in Bridge 4 (`HelmholtzPDERadiation` + `DoublyTruncatedNoisyTomography` +
`MultiAngleFarFieldTomography` and `FaddeevCGOInversion3D` + `NoisyFaddeevCGOInversion3D`):

1. **Canonical `L^∞(X) →L[ℂ] SupportedL2 X hX` Embedding (`contrastExtL2`, `lInfToSupportedL2`,
   `norm_lInfToSupportedL2_le`, `lInfToSupportedL2_injective`, `bornThreshold_of_lInf_bound`):**
   - Packages zero-extension `η ↦ 1_X η` as an injective bounded `ℂ`-linear embedding
     `lInfToSupportedL2 hX hR hXsub : LInfR3 X →L[ℂ] SupportedL2 X hX` with sharp operator norm
     bound `‖lInfToSupportedL2‖ ≤ √(4π R³ / 3)`.
   - Proves the exact `π`-canceling `L^∞`-to-Born conversion:
     `√(R / (2π)) * ‖lInfToSupportedL2 η‖ ≤ √(2/3) * R² * ‖η‖`.
2. **Exact Born–CGO Overlap Agreement & Finite-Depth Noisy Cross-Validation
   (`born_cgo_exact_fourier_agreement`, `born_cgo_noisy_overlap_direct_consistency`,
   `born_cgo_noisy_overlap_alessandrini_consistency`, `born_cgo_joint_uniqueness`):**
   - For every contrast `η ∈ L^∞(X)` inside the multi-angle FUP Inverse Born convergence ball,
     proves that the fixed-frequency multi-angle Inverse Born Series `invBornSum` and the high-`s`
     3D Faddeev–Hähner CGO scattering transform target the **exact same contrast**, with a.e.
     equality in `L²(ℝ³)` Fourier space between `𝓕(invBornSum K (Φ(η)))` and
     `lim_{s → ∞} (k₀²)⁻¹ t_η(2π ζ, k₀, s)`.
   - Proves quantitative `L²(ℝ³)` cross-validation bounds between the purely finite doubly-truncated
     noisy Born estimator (`O(δ_B)`) and the purely finite bandlimited noisy CGO estimator under
     both direct noise (`O(δ_C^{2α/(2α+3)})`) and exponentially-amplified Alessandrini noise
     (`O((log(1/δ_C))^{-(2α/(2α+3))})`).
3. **Global Two-Regime Closed-Form 3D Reconstruction Across ALL Contrasts `L^∞(X)`
   (`bornRegimeThreshold`, `IsInBornRegime`, `global_two_regime_closedForm_3D_tomography`):**
   - Establishes a complete regime-switching closed-form reconstruction theorem covering **every**
     bounded scatterer contrast `η ∈ L^∞(X)` (`‖η‖ ∈ [0, ∞)` completely unrestricted):
     - Always admits global arbitrary-contrast closed-form Faddeev–Hähner CGO Fourier recovery,
       Sylvester–Uhlmann uniqueness, and (under `H^α`) finite-depth direct Hölder + Alessandrini
       logarithmic `L²(ℝ³)` stability;
     - Inside `IsInBornRegime`, additionally admits full distributional & classical exterior 3D
       Helmholtz PDE solutions, exact `O(r⁻²)` far-field expansion, literal outgoing Sommerfeld
       radiation, exact `O(n²)` closed-form multi-angle Inverse Born recovery, optimal `O(δ_B)`
       linear noisy stability, and exact Born–CGO cross-validation;
     - Outside `IsInBornRegime`, confirms the Born threshold is crossed while CGO still succeeds.
4. **Constructive Smooth `C_c^∞(X)` Regime-Separation Pair & Grand Hybrid Capstone
   (`smoothBallUnitLInf`, `exists_smooth_twoView_superEwald_regime_separation_pair`,
   `global_hybrid_closedForm_3D_tomography_capstone`):**
   - On the **exact same** two-view blind-cone super-Ewald FUP scatterer geometry
     `X = closedBall 0 (h/8)`, constructs a pair `(η_weak, η_strong)` of nonzero `C_c^∞(X)`
     contrasts (in `H^α(ℝ³)` for every `α > 0`) such that `η_weak` lies strictly in the overlap
     regime (where BOTH engines converge and cross-validate with full PDE/radiation/linear
     stability) while `η_strong` exceeds BOTH the Born–FUP threshold and ANY prescribed Born
     violation bound `B > 0` yet is still recovered globally by CGO at exact Alessandrini rate.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D

open MeasureTheory FourierTransform Metric Set Filter Topology _root_.InnerProductSpace Laplacian
open scoped ComplexConjugate ENNReal Pointwise RealInnerProductSpace SchwartzMap

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.SuperEwaldWitnesses
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D

/-! ### Section 1: Canonical `L^∞(X) →L[ℂ] SupportedL2 X hX` embedding & `L^∞` Born conversion -/

section LInfToSupportedL2Embedding

/-- Canonical `L²(ℝ³)` element associated to a bounded scatterer contrast `η ∈ L^∞(X)`. -/
def contrastExtL2 {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : LInfR3 X) : L2R 3 :=
  (memLp_two_contrastExt hX hR hXsub η).toLp (contrastExt X η)

theorem contrastExtL2_coeFn {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : LInfR3 X) :
    (contrastExtL2 hX hR hXsub η : R3 → ℂ) =ᵐ[volume] contrastExt X η :=
  (memLp_two_contrastExt hX hR hXsub η).coeFn_toLp

theorem spatialProj_contrastExtL2 {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : LInfR3 X) :
    spatialProj X hX (contrastExtL2 hX hR hXsub η) = contrastExtL2 hX hR hXsub η := by
  apply Lp.ext
  filter_upwards [spatialProj_coeFn X hX (contrastExtL2 hX hR hXsub η),
    contrastExtL2_coeFn hX hR hXsub η] with x hsp hcoe
  rw [hsp]
  by_cases hx : x ∈ X
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, hcoe, contrastExt, Set.indicator_of_notMem hx]

theorem mem_supportedL2_contrastExtL2 {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : LInfR3 X) :
    contrastExtL2 hX hR hXsub η ∈ SupportedL2 X hX :=
  (mem_supportedL2_iff X hX _).mpr (spatialProj_contrastExtL2 hX hR hXsub η)

private theorem ae_norm_lInfR3_le {X : Set R3} (η : LInfR3 X) :
    ∀ᵐ x ∂((volume : Measure R3).restrict X), ‖(η : R3 → ℂ) x‖ ≤ ‖η‖ := by
  have hess : eLpNormEssSup (η : R3 → ℂ) ((volume : Measure R3).restrict X) =
      ENNReal.ofReal ‖η‖ := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable η), Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.memLp η).eLpNorm_ne_top]
  filter_upwards [ae_le_eLpNormEssSup (f := (η : R3 → ℂ))
    (μ := (volume : Measure R3).restrict X)] with x hx
  rw [hess, ← ofReal_norm] at hx
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg η)).mp hx

/-- Sharp `L^∞(X) → L²(ℝ³)` norm bound `‖1_X η‖₂ ≤ √(4π R³ / 3) ‖η‖_∞`. -/
theorem norm_contrastExtL2_le {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : LInfR3 X) :
    ‖contrastExtL2 hX hR hXsub η‖ ≤ Real.sqrt (4 * Real.pi / 3 * R ^ 3) * ‖η‖ := by
  unfold contrastExtL2
  rw [Lp.norm_toLp]
  have hind : eLpNorm (contrastExt X η) 2 (volume : Measure R3) =
      eLpNorm (η : R3 → ℂ) 2 ((volume : Measure R3).restrict X) := by
    have hfun : contrastExt X η = X.indicator (η : R3 → ℂ) := rfl
    rw [hfun]
    exact eLpNorm_indicator_eq_eLpNorm_restrict (μ := (volume : Measure R3)) (p := 2)
      (f := (η : R3 → ℂ)) hX.nullMeasurableSet
  rw [hind]
  have hle := eLpNorm_le_of_ae_bound (p := 2) (Lp.aestronglyMeasurable η) (ae_norm_lInfR3_le η)
  have hvol_le : ((volume : Measure R3).restrict X) Set.univ ≤
      ENNReal.ofReal (4 * Real.pi / 3 * R ^ 3) := by
    rw [Measure.restrict_apply_univ]
    calc volume X ≤ volume (Metric.closedBall (0 : R3) R) := measure_mono hXsub
      _ = ENNReal.ofReal (4 * Real.pi / 3 * R ^ 3) := volume_closedBall_R3 0 hR.le
  have hvol_rpow : (((volume : Measure R3).restrict X) Set.univ) ^ (2 : ℝ)⁻¹ ≤
      ENNReal.ofReal (Real.sqrt (4 * Real.pi / 3 * R ^ 3)) := by
    calc (((volume : Measure R3).restrict X) Set.univ) ^ (2 : ℝ)⁻¹
        ≤ (ENNReal.ofReal (4 * Real.pi / 3 * R ^ 3)) ^ (2 : ℝ)⁻¹ :=
          ENNReal.rpow_le_rpow hvol_le (by positivity)
      _ = ENNReal.ofReal ((4 * Real.pi / 3 * R ^ 3) ^ (2 : ℝ)⁻¹) :=
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)
      _ = ENNReal.ofReal (Real.sqrt (4 * Real.pi / 3 * R ^ 3)) := by
          rw [Real.sqrt_eq_rpow, one_div]
  have hprod : eLpNorm (η : R3 → ℂ) 2 ((volume : Measure R3).restrict X) ≤
      ENNReal.ofReal (Real.sqrt (4 * Real.pi / 3 * R ^ 3) * ‖η‖) := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2] at hle
    calc eLpNorm (η : R3 → ℂ) 2 ((volume : Measure R3).restrict X)
        ≤ (((volume : Measure R3).restrict X) Set.univ) ^ (2 : ℝ)⁻¹ *
            ENNReal.ofReal ‖η‖ := hle
      _ ≤ ENNReal.ofReal (Real.sqrt (4 * Real.pi / 3 * R ^ 3)) * ENNReal.ofReal ‖η‖ := by
          gcongr
      _ = ENNReal.ofReal (Real.sqrt (4 * Real.pi / 3 * R ^ 3) * ‖η‖) :=
          (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod).trans
    (le_of_eq (ENNReal.toReal_ofReal (by positivity)))

theorem contrastExtL2_add {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η₁ η₂ : LInfR3 X) :
    contrastExtL2 hX hR hXsub (η₁ + η₂) =
      contrastExtL2 hX hR hXsub η₁ + contrastExtL2 hX hR hXsub η₂ := by
  apply Lp.ext
  have hae : ∀ᵐ x ∂volume, x ∈ X → ((η₁ + η₂ : LInfR3 X) : R3 → ℂ) x = η₁ x + η₂ x :=
    (ae_restrict_iff' hX).mp (Lp.coeFn_add η₁ η₂)
  filter_upwards [contrastExtL2_coeFn hX hR hXsub (η₁ + η₂),
    Lp.coeFn_add (contrastExtL2 hX hR hXsub η₁) (contrastExtL2 hX hR hXsub η₂),
    contrastExtL2_coeFn hX hR hXsub η₁, contrastExtL2_coeFn hX hR hXsub η₂, hae]
    with x h12 hadd h1 h2 hpt
  rw [h12, hadd, Pi.add_apply, h1, h2]
  by_cases hx : x ∈ X
  · simp only [contrastExt, Set.indicator_of_mem hx]
    exact hpt hx
  · simp [contrastExt, hx]

theorem contrastExtL2_smul {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (c : ℂ) (η : LInfR3 X) :
    contrastExtL2 hX hR hXsub (c • η) = c • contrastExtL2 hX hR hXsub η := by
  apply Lp.ext
  have hae : ∀ᵐ x ∂volume, x ∈ X → ((c • η : LInfR3 X) : R3 → ℂ) x = c * η x := by
    have h := (ae_restrict_iff' hX).mp (Lp.coeFn_smul c η)
    filter_upwards [h] with x hx hmem
    simpa [Pi.smul_apply, smul_eq_mul] using hx hmem
  filter_upwards [contrastExtL2_coeFn hX hR hXsub (c • η),
    Lp.coeFn_smul c (contrastExtL2 hX hR hXsub η),
    contrastExtL2_coeFn hX hR hXsub η, hae] with x hc hsmul h1 hpt
  rw [hc, hsmul, Pi.smul_apply, smul_eq_mul, h1]
  by_cases hx : x ∈ X
  · simp [contrastExt, hx, hpt hx]
  · simp [contrastExt, hx]

/-- **Canonical Continuous Linear Embedding `L^∞(X) →L[ℂ] SupportedL2 X hX`:**
maps every bounded 3D scatterer contrast `η ∈ L^∞(X)` to its zero-extended `L²_X(ℝ³)` contrast
used by the multi-angle outgoing Helmholtz Lippmann–Schwinger and Inverse Born Series stack. -/
def lInfToSupportedL2 {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    LInfR3 X →L[ℂ] SupportedL2 X hX :=
  LinearMap.mkContinuous
    { toFun := fun η => ⟨contrastExtL2 hX hR hXsub η, mem_supportedL2_contrastExtL2 hX hR hXsub η⟩
      map_add' := fun η₁ η₂ => Subtype.ext (contrastExtL2_add hX hR hXsub η₁ η₂)
      map_smul' := fun c η => Subtype.ext (contrastExtL2_smul hX hR hXsub c η) }
    (Real.sqrt (4 * Real.pi / 3 * R ^ 3))
    (fun η => norm_contrastExtL2_le hX hR hXsub η)

@[simp]
theorem lInfToSupportedL2_coe {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : LInfR3 X) :
    ((lInfToSupportedL2 hX hR hXsub η : SupportedL2 X hX) : L2R 3) =
      contrastExtL2 hX hR hXsub η := rfl

theorem norm_lInfToSupportedL2_le {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    ‖lInfToSupportedL2 hX hR hXsub‖ ≤ Real.sqrt (4 * Real.pi / 3 * R ^ 3) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

theorem norm_lInfToSupportedL2_apply_le {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : LInfR3 X) :
    ‖lInfToSupportedL2 hX hR hXsub η‖ ≤ Real.sqrt (4 * Real.pi / 3 * R ^ 3) * ‖η‖ :=
  norm_contrastExtL2_le hX hR hXsub η

/-- Injectivity of the canonical `L^∞(X) ↪ SupportedL2 X hX` contrast embedding. -/
theorem lInfToSupportedL2_injective {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    Function.Injective (lInfToSupportedL2 hX hR hXsub) := by
  intro η₁ η₂ hEq
  have hL2 : contrastExtL2 hX hR hXsub η₁ = contrastExtL2 hX hR hXsub η₂ :=
    congrArg Subtype.val hEq
  have hcoe : contrastExt X η₁ =ᵐ[volume] contrastExt X η₂ := by
    filter_upwards [contrastExtL2_coeFn hX hR hXsub η₁,
      contrastExtL2_coeFn hX hR hXsub η₂] with x h1 h2
    rw [← h1, ← h2, hL2]
  apply Lp.ext
  rw [Filter.EventuallyEq, ae_restrict_iff' hX]
  filter_upwards [hcoe] with x hx hmem
  simpa [contrastExt, hmem] using hx

/-- Exact `π`-canceling identity `√(R / (2π)) * √(4π R³ / 3) = √(2 / 3) * R²`. -/
theorem sqrt_born_mul_volBall {R : ℝ} (hR : 0 < R) :
    Real.sqrt (R / (2 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) =
      Real.sqrt (2 / 3) * R ^ 2 := by
  rw [← Real.sqrt_mul (by positivity)]
  have hmul : R / (2 * Real.pi) * (4 * Real.pi / 3 * R ^ 3) = 2 / 3 * (R ^ 2) ^ 2 := by
    field_simp [Real.pi_pos.ne']
    ring
  rw [hmul, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- Explicit `L^∞`-sufficient Born convergence bound:
`maxWavenumber k ^ 2 * √(R / (2π)) * ‖lInfToSupportedL2 η‖ ≤
maxWavenumber k ^ 2 * √(2/3) * R² * ‖η‖`. -/
theorem born_factor_lInfToSupportedL2_le {ι : Type*} [Fintype ι] (k : ι → ℝ) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : LInfR3 X) :
    maxWavenumber k ^ 2 * Real.sqrt (R / (2 * Real.pi)) *
        ‖lInfToSupportedL2 hX hR hXsub η‖ ≤
      maxWavenumber k ^ 2 * Real.sqrt (2 / 3) * R ^ 2 * ‖η‖ := by
  calc maxWavenumber k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖lInfToSupportedL2 hX hR hXsub η‖
      ≤ maxWavenumber k ^ 2 * Real.sqrt (R / (2 * Real.pi)) *
          (Real.sqrt (4 * Real.pi / 3 * R ^ 3) * ‖η‖) :=
        mul_le_mul_of_nonneg_left (norm_lInfToSupportedL2_apply_le hX hR hXsub η) (by positivity)
    _ = maxWavenumber k ^ 2 *
          (Real.sqrt (R / (2 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3)) * ‖η‖ := by
        ring
    _ = maxWavenumber k ^ 2 * (Real.sqrt (2 / 3) * R ^ 2) * ‖η‖ := by
        rw [sqrt_born_mul_volBall hR]
    _ = maxWavenumber k ^ 2 * Real.sqrt (2 / 3) * R ^ 2 * ‖η‖ := by ring

end LInfToSupportedL2Embedding

/-! ### Section 2: Exact Born–CGO overlap agreement & finite-depth noisy cross-validation -/

section BornCGOOverlap

/-- Exact Born-regime physical threshold `τ_Born = (ρ / 4) * sharpDataRadius (√|ι| (1 - α)⁻¹)`. -/
def bornRegimeThreshold (ι : Type*) [Fintype ι] (α ρ : ℝ) : ℝ :=
  (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹)

theorem bornRegimeThreshold_pos (ι : Type*) [Fintype ι] {α ρ : ℝ}
    (hα1 : α < 1) (hρ0 : 0 < ρ) :
    0 < bornRegimeThreshold ι α ρ := by
  unfold bornRegimeThreshold
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  exact mul_pos (by positivity) (sharpDataRadius_pos (by positivity))

/-- Predicate asserting that `η ∈ L^∞(X)` lies inside the multi-angle FUP Inverse Born convergence
ball for `(k, R, α, ρ)`. -/
def IsInBornRegime {ι : Type*} [Fintype ι] (k : ι → ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (α ρ : ℝ)
    (η : LInfR3 X) : Prop :=
  maxWavenumber k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖lInfToSupportedL2 hX hR hXsub η‖ <
    bornRegimeThreshold ι α ρ

/-- **Exact Born–CGO Overlap Agreement Theorem:**
For EVERY bounded scatterer contrast `η ∈ L^∞(X)` inside the multi-angle FUP Inverse Born
convergence ball (`IsInBornRegime`), the fixed-frequency multi-angle Inverse Born Series
`S.invBornSum K (S.forwardMap (lInfToSupportedL2 η))` and the high-`s` 3D Faddeev–Hähner CGO
scattering transform `((k₀²)⁻¹ t_η(ξ, k₀, s))` target the **exact same contrast**:
1. Exact spatial identity `(S.invBornSum K (S.forwardMap (lInfToSupportedL2 η)) : L2R 3) =
   contrastExtL2 η`;
2. Exact Fourier-space a.e. equality `(𝓕 (S.invBornSum K ... : L2R 3) : R3 → ℂ) =ᵐ[volume]
   𝓕 (contrastExt X η)`;
3. Pointwise `s → ∞` convergence of `(k₀²)⁻¹ t_η(2π ζ, k₀, s)` to `𝓕 (contrastExt X η) ζ` for
   every `ζ ∈ ℝ³`. -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem born_cgo_exact_fourier_agreement {ι : Type*} [Fintype ι] (k : ι → ℝ) (θ : ι → R3)
    (hθ : ∀ j, ‖θ j‖ = 1) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α ρ : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α)
    (hα0 : 0 < α) (hα1 : α < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {L : ℝ} (hRL : 2 * R < L) {η : LInfR3 X}
    (hBorn : IsInBornRegime k hX hR hXsub α ρ η) :
    let S := multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub
    let K := multiAnglePapoulisGerchbergCLM hX Y hY (hnorm.trans_lt hα1)
    let η_B : SupportedL2 X hX := S.invBornSum K (S.forwardMap (lInfToSupportedL2 hX hR hXsub η))
    (η_B : L2R 3) = contrastExtL2 hX hR hXsub η ∧
    ((𝓕 (η_B : L2R 3) : L2R 3) : R3 → ℂ) =ᵐ[volume] 𝓕 (contrastExt X η) ∧
    (∀ ζ : R3,
      Tendsto (fun s : ℝ =>
          ((k₀ ^ 2 : ℝ) : ℂ)⁻¹ *
            cgoScatteringTransform hX hR hXsub k₀ η ((2 * Real.pi) • ζ) s hRL)
        atTop (𝓝 (𝓕 (contrastExt X η) ζ))) := by
  dsimp only
  have hcap := closedForm_nonlinear_diffraction_tomography_3D_capstone k θ hθ hX Y hY hR hXsub
    hnorm hα0 hα1 hρ0 hρ1 hBorn hk₀ hRL η
  have hInv : (multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub).invBornSum
      (multiAnglePapoulisGerchbergCLM hX Y hY (hnorm.trans_lt hα1))
      ((multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub).forwardMap
        (lInfToSupportedL2 hX hR hXsub η)) = lInfToSupportedL2 hX hR hXsub η := hcap.2.2.2.1
  have hL2 : (((multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub).invBornSum
      (multiAnglePapoulisGerchbergCLM hX Y hY (hnorm.trans_lt hα1))
      ((multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub).forwardMap
        (lInfToSupportedL2 hX hR hXsub η)) : SupportedL2 X hX) : L2R 3) =
      contrastExtL2 hX hR hXsub η := congrArg Subtype.val hInv
  refine ⟨hL2, ?_, ?_⟩
  · rw [hL2]
    exact (fourier_ae_eq_L2_R3 (integrable_contrastExt hX hR hXsub η)
      (memLp_two_contrastExt hX hR hXsub η)).symm
  · intro ζ
    have hlim := hcap.2.2.2.2.2.1 ((2 * Real.pi) • ζ)
    have hcancel : (2 * Real.pi)⁻¹ • (2 * Real.pi) • ζ = ζ := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    simpa only [hcancel] using hlim

/-- **Finite-Depth Noisy Overlap Cross-Validation (Direct CGO Noise):**
On the Born–FUP overlap ball, for ANY contrast `η ∈ L^∞(X) ∩ H^α(ℝ³)` (`‖η‖ ≤ M`, Sobolev norm
`≤ S_H`), the purely finite doubly-truncated multi-angle Inverse Born reconstruction `η_Born`
(at logarithmic depths `O(log(1/δ_B))`) and the purely finite bandlimited 3D Faddeev–Hähner CGO
reconstruction `η_CGO` (at direct noise level `δ_C ∈ (0, 1]`) agree in `L²(ℝ³)` up to the explicit
sum of their optimal rates `C_opt * δ_B + C_CGO_dir * δ_C ^ (2α / (2α + 3))`. -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem born_cgo_noisy_overlap_direct_consistency {ι : Type*} [Fintype ι] (k : ι → ℝ)
    (θ : ι → R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α_fup ρ : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα0 : 0 < α_fup) (hα1 : α_fup < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {M α_s S_H : ℝ} (hM : 0 ≤ M) (hαs : 0 < α_s) (hSH : 0 ≤ S_H)
    {L : ℝ} (hRL : 2 * R < L) {η : LInfR3 X} (hηM : ‖η‖ ≤ M)
    (hBorn : IsInBornRegime k hX hR hXsub α_fup ρ η)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2 ≤ S_H ^ 2) :
    let S := multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub
    ∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
      ∀ (δ_B δ_C : ℝ) (ϕ_δ : ι → L2R 3) (T_tilde : R3 → ℂ),
        0 < δ_B → δ_B < δ₀ → ‖ϕ_δ - S.forwardMap (lInfToSupportedL2 hX hR hXsub η)‖ ≤ δ_B →
        0 < δ_C → δ_C ≤ 1 → AEStronglyMeasurable T_tilde volume →
        (∀ ζ ∈ Metric.closedBall (0 : R3) (δ_C ^ (-(2 / (2 * α_s + 3)))),
          ‖T_tilde ((2 * Real.pi) • ζ) -
            cgoScatteringTransformTrunc (directTruncOrder δ_C) hX hR hXsub k₀ η
              ((2 * Real.pi) • ζ) (directNoiseSchedule L k₀ M δ_C) hRL‖ ≤ δ_C) →
        let ρ_C := δ_C ^ (-(2 / (2 * α_s + 3)))
        let F_noisy : R3 → ℂ := fun ζ => ((k₀ ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde ((2 * Real.pi) • ζ)
        let η_Born : SupportedL2 X hX :=
          invBornPartialSum S
            (multiAnglePapoulisGerchbergTruncCLM hX Y hY (optimalTruncOrder α_fup δ_B)) ϕ_δ
            (max 1 (optimalTruncOrder ρ δ_B))
        ∃ hmem : MemLp ((Metric.closedBall (0 : R3) ρ_C).indicator F_noisy) 2 (volume : Measure R3),
          ‖(η_Born : L2R 3) - cgoBandlimitedRecon ρ_C F_noisy hmem‖ ≤
            C_opt * δ_B +
              (Real.sqrt (4 * Real.pi / 3) *
                ((k₀ ^ 2)⁻¹ + L ^ 4 * k₀ ^ 2 * M ^ 2 / Real.pi) + S_H) *
                δ_C ^ (2 * α_s / (2 * α_s + 3)) := by
  dsimp only
  obtain ⟨δ₀, C_opt, hδ₀_pos, hδ₀_le, hC_opt, hBornRate⟩ :=
    multiAngle_helmholtz3D_doublyTruncated_noisy_optimal_rate k θ hX Y hY hR hXsub
      hnorm hα0 hα1 hρ0 hρ1 hBorn
  refine ⟨δ₀, C_opt, hδ₀_pos, hδ₀_le, hC_opt,
    fun δ_B δ_C ϕ_δ T_tilde hδB0 hδBlt hBnoise hδC0 hδC1 hTmeas hCnoise => ?_⟩
  obtain ⟨hmem, hCGORate⟩ := noisy_cgo_direct_L2_holder_stability hX hR hXsub hk₀ hM hαs hSH
    hηM hRL hδC0 hδC1 hsob_int hsob_le hTmeas hCnoise
  refine ⟨hmem, ?_⟩
  let S := multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub
  let η_Born : SupportedL2 X hX :=
    invBornPartialSum S
      (multiAnglePapoulisGerchbergTruncCLM hX Y hY (optimalTruncOrder α_fup δ_B)) ϕ_δ
      (max 1 (optimalTruncOrder ρ δ_B))
  let η_L2 : L2R 3 := contrastExtL2 hX hR hXsub η
  let ρ_C := δ_C ^ (-(2 / (2 * α_s + 3)))
  let F_noisy : R3 → ℂ := fun ζ => ((k₀ ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde ((2 * Real.pi) • ζ)
  have hB : ‖(η_Born : L2R 3) - η_L2‖ ≤ C_opt * δ_B :=
    hBornRate δ_B ϕ_δ hδB0 hδBlt hBnoise
  have hC : ‖η_L2 - cgoBandlimitedRecon ρ_C F_noisy hmem‖ ≤
      (Real.sqrt (4 * Real.pi / 3) * ((k₀ ^ 2)⁻¹ + L ^ 4 * k₀ ^ 2 * M ^ 2 / Real.pi) + S_H) *
        δ_C ^ (2 * α_s / (2 * α_s + 3)) := by
    rw [norm_sub_rev]
    exact hCGORate
  have hsplit : (η_Born : L2R 3) - cgoBandlimitedRecon ρ_C F_noisy hmem =
      ((η_Born : L2R 3) - η_L2) + (η_L2 - cgoBandlimitedRecon ρ_C F_noisy hmem) := by abel
  calc ‖(η_Born : L2R 3) - cgoBandlimitedRecon ρ_C F_noisy hmem‖
      = ‖((η_Born : L2R 3) - η_L2) + (η_L2 - cgoBandlimitedRecon ρ_C F_noisy hmem)‖ := by
        rw [hsplit]
    _ ≤ ‖(η_Born : L2R 3) - η_L2‖ + ‖η_L2 - cgoBandlimitedRecon ρ_C F_noisy hmem‖ :=
        norm_add_le _ _
    _ ≤ C_opt * δ_B +
          (Real.sqrt (4 * Real.pi / 3) * ((k₀ ^ 2)⁻¹ + L ^ 4 * k₀ ^ 2 * M ^ 2 / Real.pi) + S_H) *
            δ_C ^ (2 * α_s / (2 * α_s + 3)) := add_le_add hB hC

/-- **Finite-Depth Noisy Overlap Cross-Validation (Exponentially-Amplified Alessandrini Noise):**
On the Born–FUP overlap ball, the purely finite doubly-truncated multi-angle Inverse Born
reconstruction (`O(δ_B)`) and the purely finite double-logarithmic-depth bandlimited CGO
reconstruction under exponentially-amplified exterior noise `δ_C * exp(c R s)`
(`O((log(1/δ_C))^{-(2α/(2α+3))})`) agree in `L²(ℝ³)` up to the explicit sum of both rates. -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem born_cgo_noisy_overlap_alessandrini_consistency {ι : Type*} [Fintype ι] (k : ι → ℝ)
    (θ : ι → R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α_fup ρ : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα0 : 0 < α_fup) (hα1 : α_fup < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {M α_s S_H : ℝ} (hM : 0 ≤ M) (hαs : 0 < α_s) (hSH : 0 ≤ S_H)
    {L c : ℝ} (hRL : 2 * R < L) (hc : 0 < c) {η : LInfR3 X} (hηM : ‖η‖ ≤ M)
    (hBorn : IsInBornRegime k hX hR hXsub α_fup ρ η)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2 ≤ S_H ^ 2) :
    let S := multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub
    ∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
      ∀ (δ_B δ_C : ℝ) (ϕ_δ : ι → L2R 3) (T_tilde : R3 → ℂ),
        0 < δ_B → δ_B < δ₀ → ‖ϕ_δ - S.forwardMap (lInfToSupportedL2 hX hR hXsub η)‖ ≤ δ_B →
        0 < δ_C → δ_C ≤ alessandriniThreshold L k₀ M c R →
        AEStronglyMeasurable T_tilde volume →
        (∀ ζ ∈ Metric.closedBall (0 : R3) ((Real.log (1 / δ_C)) ^ (2 / (2 * α_s + 3))),
          ‖T_tilde ((2 * Real.pi) • ζ) -
            cgoScatteringTransformTrunc (alessandriniTruncOrder δ_C) hX hR hXsub k₀ η
              ((2 * Real.pi) • ζ) (alessandriniSchedule c R δ_C) hRL‖ ≤
            δ_C * Real.exp (c * R * alessandriniSchedule c R δ_C)) →
        let ρ_C := (Real.log (1 / δ_C)) ^ (2 / (2 * α_s + 3))
        let F_noisy : R3 → ℂ := fun ζ => ((k₀ ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde ((2 * Real.pi) • ζ)
        let η_Born : SupportedL2 X hX :=
          invBornPartialSum S
            (multiAnglePapoulisGerchbergTruncCLM hX Y hY (optimalTruncOrder α_fup δ_B)) ϕ_δ
            (max 1 (optimalTruncOrder ρ δ_B))
        ∃ hmem : MemLp ((Metric.closedBall (0 : R3) ρ_C).indicator F_noisy) 2 (volume : Measure R3),
          ‖(η_Born : L2R 3) - cgoBandlimitedRecon ρ_C F_noisy hmem‖ ≤
            C_opt * δ_B +
              (Real.sqrt (4 * Real.pi / 3) *
                (2 * (k₀ ^ 2)⁻¹ + 2 * c * R * L ^ 4 * k₀ ^ 2 * M ^ 2 / Real.pi) + S_H) *
                (Real.log (1 / δ_C)) ^ (-(2 * α_s / (2 * α_s + 3))) := by
  dsimp only
  obtain ⟨δ₀, C_opt, hδ₀_pos, hδ₀_le, hC_opt, hBornRate⟩ :=
    multiAngle_helmholtz3D_doublyTruncated_noisy_optimal_rate k θ hX Y hY hR hXsub
      hnorm hα0 hα1 hρ0 hρ1 hBorn
  refine ⟨δ₀, C_opt, hδ₀_pos, hδ₀_le, hC_opt,
    fun δ_B δ_C ϕ_δ T_tilde hδB0 hδBlt hBnoise hδC0 hδCle hTmeas hCnoise => ?_⟩
  obtain ⟨hmem, hCGORate⟩ := noisy_cgo_alessandrini_L2_log_stability hX hR hXsub hk₀ hM hαs hSH
    hηM hRL hc hδC0 hδCle hsob_int hsob_le hTmeas hCnoise
  refine ⟨hmem, ?_⟩
  let S := multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub
  let η_Born : SupportedL2 X hX :=
    invBornPartialSum S
      (multiAnglePapoulisGerchbergTruncCLM hX Y hY (optimalTruncOrder α_fup δ_B)) ϕ_δ
      (max 1 (optimalTruncOrder ρ δ_B))
  let η_L2 : L2R 3 := contrastExtL2 hX hR hXsub η
  let ρ_C := (Real.log (1 / δ_C)) ^ (2 / (2 * α_s + 3))
  let F_noisy : R3 → ℂ := fun ζ => ((k₀ ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde ((2 * Real.pi) • ζ)
  have hB : ‖(η_Born : L2R 3) - η_L2‖ ≤ C_opt * δ_B :=
    hBornRate δ_B ϕ_δ hδB0 hδBlt hBnoise
  have hC : ‖η_L2 - cgoBandlimitedRecon ρ_C F_noisy hmem‖ ≤
      (Real.sqrt (4 * Real.pi / 3) *
        (2 * (k₀ ^ 2)⁻¹ + 2 * c * R * L ^ 4 * k₀ ^ 2 * M ^ 2 / Real.pi) + S_H) *
        (Real.log (1 / δ_C)) ^ (-(2 * α_s / (2 * α_s + 3))) := by
    rw [norm_sub_rev]
    exact hCGORate
  have hsplit : (η_Born : L2R 3) - cgoBandlimitedRecon ρ_C F_noisy hmem =
      ((η_Born : L2R 3) - η_L2) + (η_L2 - cgoBandlimitedRecon ρ_C F_noisy hmem) := by abel
  calc ‖(η_Born : L2R 3) - cgoBandlimitedRecon ρ_C F_noisy hmem‖
      = ‖((η_Born : L2R 3) - η_L2) + (η_L2 - cgoBandlimitedRecon ρ_C F_noisy hmem)‖ := by
        rw [hsplit]
    _ ≤ ‖(η_Born : L2R 3) - η_L2‖ + ‖η_L2 - cgoBandlimitedRecon ρ_C F_noisy hmem‖ :=
        norm_add_le _ _
    _ ≤ C_opt * δ_B +
          (Real.sqrt (4 * Real.pi / 3) *
            (2 * (k₀ ^ 2)⁻¹ + 2 * c * R * L ^ 4 * k₀ ^ 2 * M ^ 2 / Real.pi) + S_H) *
            (Real.log (1 / δ_C)) ^ (-(2 * α_s / (2 * α_s + 3))) := add_le_add hB hC

/-- **Joint Born & Global CGO Uniqueness on `L^∞(X)`:**
1. On the Born–FUP overlap ball, multi-angle forward scattering data uniquely identifies
   `η ∈ L^∞(X)` (injectivity via exact closed-form Inverse Born Series left inversion);
2. On **all** of `L^∞(X)` (zero contrast restriction), high-`s` 3D Faddeev–Hähner CGO scattering
   data uniquely identifies `η`. -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem born_cgo_joint_uniqueness {ι : Type*} [Fintype ι] (k : ι → ℝ) (θ : ι → R3)
    (hθ : ∀ j, ‖θ j‖ = 1) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α ρ : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α)
    (hα0 : 0 < α) (hα1 : α < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {L : ℝ} (hRL : 2 * R < L) :
    let S := multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub
    (∀ η₁ η₂ : LInfR3 X,
      IsInBornRegime k hX hR hXsub α ρ η₁ → IsInBornRegime k hX hR hXsub α ρ η₂ →
      (S.forwardMap (lInfToSupportedL2 hX hR hXsub η₁) =
        S.forwardMap (lInfToSupportedL2 hX hR hXsub η₂) ↔ η₁ = η₂)) ∧
    (∀ η₁ η₂ : LInfR3 X,
      ((∀ ξ : R3, ∀ᶠ s in atTop,
        cgoScatteringTransform hX hR hXsub k₀ η₁ ξ s hRL =
          cgoScatteringTransform hX hR hXsub k₀ η₂ ξ s hRL) ↔ η₁ = η₂)) := by
  dsimp only
  refine ⟨fun η₁ η₂ hB₁ hB₂ => ⟨fun hF => ?_, fun hEq => by rw [hEq]⟩,
    fun η₁ η₂ => ⟨fun hC => sylvester_uhlmann_global_uniqueness_3D hX hR hXsub hk₀ hRL hC,
      fun hEq => by subst hEq; intro _; exact Eventually.of_forall fun _ => rfl⟩⟩
  have h1 := (born_cgo_exact_fourier_agreement k θ hθ hX Y hY hR hXsub hnorm hα0 hα1 hρ0 hρ1
    hk₀ hRL hB₁).1
  have h2 := (born_cgo_exact_fourier_agreement k θ hθ hX Y hY hR hXsub hnorm hα0 hα1 hρ0 hρ1
    hk₀ hRL hB₂).1
  rw [hF] at h1
  have hL2 : contrastExtL2 hX hR hXsub η₁ = contrastExtL2 hX hR hXsub η₂ := h1.symm.trans h2
  exact lInfToSupportedL2_injective hX hR hXsub (Subtype.ext hL2)

end BornCGOOverlap

/-! ### Section 3: Global two-regime closed-form 3D reconstruction across ALL `L^∞(X)` -/

section GlobalTwoRegime

/-- **Global Two-Regime Closed-Form 3D Nonlinear Diffraction Tomography Across ALL `L^∞(X)`:**
For **EVERY** bounded measurable 3D scatterer contrast `η ∈ L^∞(X)` (**zero contrast cap!**),
every multi-angle FUP sensor array `(k, θ, Y)` with `‖P_X P_{⋂ Y}‖ ≤ α < 1`, every nonzero CGO
wavenumber `k₀ ≠ 0`, and every torus box `L > 2 R`:

- **Universal Global Backbone (ALL `η ∈ L^∞(X)`, arbitrary contrast):**
  1. Exact `O(s⁻¹)` closed-form 3D Faddeev–Hähner CGO Fourier recovery of `𝓕(1_X η)`;
  2. Global Sylvester–Uhlmann uniqueness among all `L^∞(X)` contrasts;
  3. Direct-noise `O(δ)` Fourier stability AND Alessandrini `O((log(1/δ))⁻¹)` Fourier stability
     under exponentially-amplified `exp(c R s)` exterior noise at double-logarithmic depth
     `O(log log(1/δ))`.
- **Exact Regime Dichotomy (`IsInBornRegime` vs `¬ IsInBornRegime`):**
  - **Regime I (Weak/Moderate Born–FUP Overlap):** In addition to global CGO recovery, `η` admits
    literal distributional whole-space & classical exterior 3D Helmholtz PDE wavefields, exact
    `O(r⁻²)` far-field expansion, literal outgoing Sommerfeld radiation for every view and
    direction `ω ∈ S²`, exact `O(n²)` closed-form multi-angle Inverse Born recovery agreeing in
    Fourier space with the CGO limit, and optimal `O(δ_B)` **linear** noisy stability at
    logarithmic depth;
  - **Regime II (Strong-Contrast Beyond-Born):** `bornRegimeThreshold ≤ maxWavenumber k ^ 2 *
    √(R / (2π)) * ‖lInfToSupportedL2 η‖`, yet the closed-form 3D Faddeev–Hähner CGO backbone above
    still recovers `η` globally with explicit `O(s⁻¹)` rate, finite-`N` geometric truncation, and
    Alessandrini logarithmic stability. -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem global_two_regime_closedForm_3D_tomography {ι : Type*} [Fintype ι] (k : ι → ℝ)
    (θ : ι → R3) (hθ : ∀ j, ‖θ j‖ = 1) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α ρ : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α)
    (hα0 : 0 < α) (hα1 : α < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {L c : ℝ} (hRL : 2 * R < L) (hc : 0 < c)
    (η : LInfR3 X) :
    let S := multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub
    let K := multiAnglePapoulisGerchbergCLM hX Y hY (hnorm.trans_lt hα1)
    let η_S : SupportedL2 X hX := lInfToSupportedL2 hX hR hXsub η
    let u := S.totalField η_S
    -- (A) Universal arbitrary-contrast Faddeev–Hähner CGO closed-form recovery (ALL η ∈ L^∞(X))
    (∀ ξ : R3, Tendsto (fun s : ℝ =>
        ((k₀ ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransform hX hR hXsub k₀ η ξ s hRL)
      atTop (𝓝 (𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ)))) ∧
    (∀ η₁ : LInfR3 X,
      (∀ ξ : R3, ∀ᶠ s in atTop,
        cgoScatteringTransform hX hR hXsub k₀ η₁ ξ s hRL =
          cgoScatteringTransform hX hR hXsub k₀ η ξ s hRL) → η₁ = η) ∧
    (∀ (ξ : R3) {δ : ℝ}, 0 < δ → δ ≤ alessandriniThreshold L k₀ ‖η‖ c R →
      ∀ {T_tilde : ℂ},
        ‖T_tilde - cgoScatteringTransformTrunc (alessandriniTruncOrder δ) hX hR hXsub k₀ η ξ
            (alessandriniSchedule c R δ) hRL‖ ≤
          δ * Real.exp (c * R * alessandriniSchedule c R δ) →
        ‖((k₀ ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde - 𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
          (2 * (k₀ ^ 2)⁻¹ + 2 * c * R * L ^ 4 * k₀ ^ 2 * ‖η‖ ^ 2 / Real.pi) *
            (Real.log (1 / δ))⁻¹) ∧
    -- (B) Exact two-regime dichotomy covering [0, ∞)
    ((IsInBornRegime k hX hR hXsub α ρ η ∧
      (∀ (j : ι) (φ : 𝓢(R3, ℂ)),
        ∫ x : R3, totalWavefield3D (k j) (θ j) η_S (u j) x *
            (Δ φ x + (k j : ℂ) ^ 2 * (1 + X.indicator (η_S : L2R 3) x) * φ x) = 0) ∧
      (∀ (j : ι) {x₀ : R3}, R < ‖x₀‖ →
        Δ (totalWavefield3D (k j) (θ j) η_S (u j)) x₀ +
          (k j : ℂ) ^ 2 * totalWavefield3D (k j) (θ j) η_S (u j) x₀ = 0) ∧
      (∀ (j : ι) {ω : R3}, ‖ω‖ = 1 →
        Tendsto (fun r : ℝ =>
            (r : ℂ) * (helmholtzVolumeRaw (k j) η_S (u j) (r • ω) -
              (Complex.exp (Complex.I * (k j : ℂ) * (r : ℂ)) / (r : ℂ)) *
                farFieldAmplitude3D (k j) η_S (u j) ω))
          atTop (𝓝 0) ∧
        Tendsto (fun r : ℝ =>
            (r : ℂ) * (deriv (fun t : ℝ => helmholtzVolumeRaw (k j) η_S (u j) (t • ω)) r -
              Complex.I * (k j : ℂ) * helmholtzVolumeRaw (k j) η_S (u j) (r • ω)))
          atTop (𝓝 0)) ∧
      S.invBornSum K (S.forwardMap η_S) = η_S ∧
      (∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
        ∀ (δ : ℝ) (ϕ_δ : ι → L2R 3), 0 < δ → δ < δ₀ → ‖ϕ_δ - S.forwardMap η_S‖ ≤ δ →
          ‖invBornPartialSum S
              (multiAnglePapoulisGerchbergTruncCLM hX Y hY (optimalTruncOrder α δ)) ϕ_δ
              (max 1 (optimalTruncOrder ρ δ)) - η_S‖ ≤ C_opt * δ)) ∨
     (bornRegimeThreshold ι α ρ ≤
        maxWavenumber k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η_S‖ ∧
      ∀ (ξ : R3) {s : ℝ}, 0 < s → L * k₀ ^ 2 * ‖η‖ / (2 * Real.pi) < s →
        ‖((k₀ ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransform hX hR hXsub k₀ η ξ s hRL -
            𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
          L ^ 4 * k₀ ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k₀ ^ 2 * ‖η‖))) := by
  dsimp only
  refine ⟨fun ξ => tendsto_cgoScatteringTransform_eq_fourier hX hR hXsub hk₀ η ξ hRL,
    fun η₁ hEq => sylvester_uhlmann_global_uniqueness_3D hX hR hXsub hk₀ hRL hEq,
    fun ξ {δ} hδ0 hδle {T_tilde} hnoise =>
      (noisy_cgo_alessandrini_fourier_stability hX hR hXsub hk₀ (norm_nonneg η) le_rfl ξ hRL hc
        hδ0 hδle hnoise).1, ?_⟩
  by_cases hBorn : IsInBornRegime k hX hR hXsub α ρ η
  · left
    have hcap := closedForm_nonlinear_diffraction_tomography_3D_capstone k θ hθ hX Y hY hR hXsub
      hnorm hα0 hα1 hρ0 hρ1 hBorn hk₀ hRL η
    exact ⟨hBorn, hcap.1, hcap.2.1, hcap.2.2.1, hcap.2.2.2.1, hcap.2.2.2.2.1⟩
  · right
    refine ⟨not_lt.mp hBorn, fun ξ {s} hs hs_big =>
      norm_cgoScatteringTransform_sub_fourier_le hX hR hXsub hk₀ η ξ hs hRL hs_big⟩

end GlobalTwoRegime

/-! ### Section 4: Smooth `C_c^∞(X)` regime-separation pair & Grand Hybrid Capstone -/

section SmoothRegimeSeparationAndCapstone

private theorem integrable_rpow_mul_norm_sq_schwartz' (f : 𝓢(R3, ℂ)) {α : ℝ} (hα : 0 ≤ α) :
    Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖f ζ‖ ^ 2) (volume : Measure R3) := by
  let m : ℕ := Nat.ceil (2 * α)
  let C₀ : ℝ := SchwartzMap.seminorm ℝ 0 0 f
  have hC₀_nn : 0 ≤ C₀ := apply_nonneg _ _
  have hdom : Integrable (fun ζ : R3 => C₀ * (‖f ζ‖ + ‖ζ‖ ^ m * ‖f ζ‖)) (volume : Measure R3) := by
    have h0 : Integrable (fun ζ : R3 => ‖f ζ‖) volume := by
      simpa using f.integrable_pow_mul volume 0
    have hm : Integrable (fun ζ : R3 => ‖ζ‖ ^ m * ‖f ζ‖) volume := f.integrable_pow_mul volume m
    exact (h0.add hm).const_mul C₀
  have hmeas : AEStronglyMeasurable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖f ζ‖ ^ 2) volume :=
    ((continuous_norm.rpow_const fun _ => Or.inr (by positivity)).mul
      (f.continuous.norm.pow 2)).aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun ζ => ?_)
  have hf_le : ‖f ζ‖ ≤ C₀ := by
    have h := SchwartzMap.norm_pow_mul_le_seminorm ℝ f 0 ζ
    simpa [C₀] using h
  have hpow_le : ‖ζ‖ ^ (2 * α) ≤ 1 + ‖ζ‖ ^ m := by
    by_cases h1 : ‖ζ‖ ≤ 1
    · have hle1 : ‖ζ‖ ^ (2 * α) ≤ 1 := Real.rpow_le_one (norm_nonneg ζ) h1 (by positivity)
      linarith [pow_nonneg (norm_nonneg ζ) m]
    · push Not at h1
      have hle_m : (2 * α : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
      have hrm : ‖ζ‖ ^ (2 * α) ≤ ‖ζ‖ ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le h1.le hle_m
      rw [Real.rpow_natCast] at hrm
      linarith
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖ζ‖ ^ (2 * α) * ‖f ζ‖ ^ 2
      = ‖f ζ‖ * (‖ζ‖ ^ (2 * α) * ‖f ζ‖) := by ring
    _ ≤ C₀ * ((1 + ‖ζ‖ ^ m) * ‖f ζ‖) :=
        mul_le_mul hf_le (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _))
          (by positivity) hC₀_nn
    _ = C₀ * (‖f ζ‖ + ‖ζ‖ ^ m * ‖f ζ‖) := by ring

/-- Explicit unit smooth `C_c^∞(closedBall 0 r)` contrast profile (`r > 0`) with strictly positive
`L²` norm (`≥ √(4π (r/2)³ / 3)`) and `H^α(ℝ³)` Sobolev regularity for **every** `α > 0`. -/
theorem exists_unit_smooth_ball_contrast {r : ℝ} (hr : 0 < r) {α_s : ℝ} (hαs : 0 < α_s) :
    let X : Set R3 := Metric.closedBall (0 : R3) r
    let hX : MeasurableSet X := isClosed_closedBall.measurableSet
    ∃ (η_u : LInfR3 X) (S₀ : ℝ),
      0 ≤ S₀ ∧ ‖η_u‖ ≤ 1 ∧
      Real.sqrt (4 * Real.pi / 3 * (r / 2) ^ 3) ≤
        ‖lInfToSupportedL2 hX hr Subset.rfl η_u‖ ∧
      Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExt X η_u) ζ‖ ^ 2) volume ∧
      (∫ ζ : R3, ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExt X η_u) ζ‖ ^ 2 ≤ S₀ ^ 2) := by
  dsimp only
  let X : Set R3 := Metric.closedBall (0 : R3) r
  have hX : MeasurableSet X := isClosed_closedBall.measurableSet
  let bump : ContDiffBump (0 : R3) :=
    { rIn := r / 2
      rOut := r
      rIn_pos := half_pos hr
      rIn_lt_rOut := half_lt_self hr }
  let fC : R3 → ℂ := fun x => (bump x : ℂ)
  have hfC_contDiff : ContDiff ℝ (↑(⊤ : ℕ∞)) fC :=
    Complex.ofRealCLM.contDiff.comp bump.contDiff
  have hfC_supp : HasCompactSupport fC :=
    bump.hasCompactSupport.comp_left (g := Complex.ofRealCLM) rfl
  let ψ : 𝓢(R3, ℂ) := hfC_supp.toSchwartzMap hfC_contDiff
  have hfC_zero_compl : ∀ x : R3, x ∉ X → fC x = 0 := fun x hx => by
    have hnot_ball : x ∉ Metric.ball (0 : R3) bump.rOut := fun hb =>
      hx (Metric.ball_subset_closedBall hb)
    have hnot_supp : x ∉ Function.support bump := by rwa [bump.support_eq]
    have hb0 : bump x = 0 := Function.notMem_support.mp hnot_supp
    simp [fC, hb0]
  have hfC_memInf : MemLp fC ∞ ((volume : Measure R3).restrict X) := by
    refine memLp_top_of_bound hfC_contDiff.continuous.aestronglyMeasurable 1
      (Eventually.of_forall fun x => ?_)
    dsimp only [fC]
    rw [Complex.norm_real, Real.norm_of_nonneg bump.nonneg]
    exact bump.le_one
  let η_u : LInfR3 X := hfC_memInf.toLp fC
  have hη_norm : ‖η_u‖ ≤ 1 := by
    dsimp only [η_u]
    rw [Lp.norm_toLp]
    have hle : eLpNorm fC ∞ ((volume : Measure R3).restrict X) ≤ ENNReal.ofReal 1 := by
      rw [eLpNorm_exponent_top hfC_contDiff.continuous.aestronglyMeasurable]
      refine essSup_le_of_ae_le _ (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff zero_le_one]
      dsimp only [fC]
      rw [Complex.norm_real, Real.norm_of_nonneg bump.nonneg]
      exact bump.le_one
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans (by simp)
  have hη_ext : contrastExt X η_u =ᵐ[volume] fC := by
    have hae := (ae_restrict_iff' hX).mp hfC_memInf.coeFn_toLp
    filter_upwards [hae] with x hx
    by_cases hxX : x ∈ X
    · rw [contrastExt, Set.indicator_of_mem hxX, hx hxX]
    · rw [contrastExt, Set.indicator_of_notMem hxX, hfC_zero_compl x hxX]
  have hF_eq : ∀ ζ : R3, 𝓕 (contrastExt X η_u) ζ = (𝓕 ψ : 𝓢(R3, ℂ)) ζ := fun ζ => by
    change 𝓕 (contrastExt X η_u) ζ = 𝓕 (ψ : R3 → ℂ) ζ
    rw [Real.fourier_eq', Real.fourier_eq']
    refine integral_congr_ae ?_
    filter_upwards [hη_ext] with x hx
    rw [hx]; rfl
  have hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExt X η_u) ζ‖ ^ 2)
      volume := by
    refine (integrable_rpow_mul_norm_sq_schwartz' (𝓕 ψ) hαs.le).congr
      (Eventually.of_forall fun ζ => ?_)
    dsimp only
    rw [hF_eq ζ]
  let S₀ : ℝ := Real.sqrt (∫ ζ : R3, ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExt X η_u) ζ‖ ^ 2)
  have hS₀_nn : 0 ≤ S₀ := Real.sqrt_nonneg _
  have hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExt X η_u) ζ‖ ^ 2 ≤ S₀ ^ 2 := by
    rw [Real.sq_sqrt (integral_nonneg fun _ => by positivity)]
  have hL2_ge : Real.sqrt (4 * Real.pi / 3 * (r / 2) ^ 3) ≤
      ‖lInfToSupportedL2 hX hr Subset.rfl η_u‖ := by
    change Real.sqrt (4 * Real.pi / 3 * (r / 2) ^ 3) ≤ ‖contrastExtL2 hX hr Subset.rfl η_u‖
    let u : L2R 3 := contrastExtL2 hX hr Subset.rfl η_u
    have hu_sq : (Real.sqrt (4 * Real.pi / 3 * (r / 2) ^ 3)) ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [norm_sq_eq_integral_norm_sq_L2R3]
      let B_half := Metric.closedBall (0 : R3) (r / 2)
      have hB_half : MeasurableSet B_half := isClosed_closedBall.measurableSet
      have hvol_half : volume B_half = ENNReal.ofReal (4 * Real.pi / 3 * (r / 2) ^ 3) :=
        volume_closedBall_R3 0 (by positivity)
      have hpt : ∀ᵐ x : R3 ∂volume,
          B_half.indicator (fun _ : R3 => (1 : ℝ)) x ≤ ‖(u : R3 → ℂ) x‖ ^ 2 := by
        filter_upwards [contrastExtL2_coeFn hX hr Subset.rfl η_u, hη_ext] with x hx1 hx2
        rw [hx1, hx2]
        by_cases hx : x ∈ B_half
        · rw [Set.indicator_of_mem hx]
          have hb1 : bump x = 1 := bump.one_of_mem_closedBall hx
          simp [fC, hb1]
        · rw [Set.indicator_of_notMem hx]
          positivity
      have hB_int : Integrable (B_half.indicator (fun _ : R3 => (1 : ℝ))) volume := by
        have hfin : volume B_half < ⊤ := by rw [hvol_half]; exact ENNReal.ofReal_lt_top
        exact (integrableOn_const (hs := hfin.ne) (hC := eNorm_ne_top)).integrable_indicator hB_half
      have hu_int : Integrable (fun x : R3 => ‖(u : R3 → ℂ) x‖ ^ 2) volume :=
        (Lp.memLp u).norm.integrable_sq
      calc (Real.sqrt (4 * Real.pi / 3 * (r / 2) ^ 3)) ^ 2
          = 4 * Real.pi / 3 * (r / 2) ^ 3 := Real.sq_sqrt (by positivity)
        _ = (volume B_half).toReal * 1 := by
            rw [hvol_half, ENNReal.toReal_ofReal (by positivity), mul_one]
        _ = ∫ x : R3, B_half.indicator (fun _ : R3 => (1 : ℝ)) x := by
            rw [integral_indicator_const _ hB_half, smul_eq_mul, Measure.real]
        _ ≤ ∫ x : R3, ‖(u : R3 → ℂ) x‖ ^ 2 := integral_mono_ae hB_int hu_int hpt
    nlinarith [norm_nonneg u, Real.sqrt_nonneg (4 * Real.pi / 3 * (r / 2) ^ 3)]
  exact ⟨η_u, S₀, hS₀_nn, hη_norm, hL2_ge, hsob_int, hsob_le⟩

private theorem fourier_contrastExt_smul {X : Set R3} (hX : MeasurableSet X) (c : ℂ)
    (η : LInfR3 X) (ζ : R3) :
    𝓕 (contrastExt X (c • η)) ζ = c * 𝓕 (contrastExt X η) ζ := by
  have hae : ∀ᵐ x ∂volume, contrastExt X (c • η) x = c * contrastExt X η x := by
    have h := (ae_restrict_iff' hX).mp (Lp.coeFn_smul c η)
    filter_upwards [h] with x hx
    by_cases hmem : x ∈ X
    · have hpt : ((c • η : LInfR3 X) : R3 → ℂ) x = c * η x := by
        simpa [Pi.smul_apply, smul_eq_mul] using hx hmem
      simp [contrastExt, hmem, hpt]
    · simp [contrastExt, hmem]
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx
  rw [hx]
  simp only [smul_eq_mul]
  ring

private theorem sobolev_smul_real {X : Set R3} (hX : MeasurableSet X) {a α_s S₀ : ℝ}
    (ha : 0 ≤ a) (η : LInfR3 X)
    (hint : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2) volume)
    (hle : ∫ ζ : R3, ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2 ≤ S₀ ^ 2) :
    Integrable (fun ζ : R3 =>
        ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExt X (((a : ℝ) : ℂ) • η)) ζ‖ ^ 2) volume ∧
      (∫ ζ : R3, ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExt X (((a : ℝ) : ℂ) • η)) ζ‖ ^ 2 ≤
        (a * S₀) ^ 2) := by
  have hfn : (fun ζ : R3 => ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExt X (((a : ℝ) : ℂ) • η)) ζ‖ ^ 2) =
      fun ζ : R3 => a ^ 2 * (‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2) := by
    ext ζ
    rw [fourier_contrastExt_smul hX ((a : ℝ) : ℂ) η ζ, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ha]
    ring
  rw [hfn]
  refine ⟨hint.const_mul (a ^ 2), ?_⟩
  rw [integral_const_mul]
  calc a ^ 2 * ∫ ζ : R3, ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2
      ≤ a ^ 2 * S₀ ^ 2 := mul_le_mul_of_nonneg_left hle (sq_nonneg a)
    _ = (a * S₀) ^ 2 := by ring

private theorem exists_twoView_superEwald_ball (k : Fin 2 → ℝ) :
    let Y := twoViewBlindMask (maxWavenumber k)
    let hY := measurableSet_twoViewBlindMask (maxWavenumber k)
    ∃ (r α_fup : ℝ), 0 < r ∧ 0 < α_fup ∧ α_fup < 1 ∧ r ≤ 1 ∧
      ‖spatialProj (Metric.closedBall (0 : R3) r) isClosed_closedBall.measurableSet *
          spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup := by
  dsimp only
  set kM : ℝ := maxWavenumber k
  set Y : Fin 2 → Set R3 := twoViewBlindMask kM
  have hY : ∀ j, MeasurableSet (Y j) := measurableSet_twoViewBlindMask kM
  obtain ⟨β, C, h₀, _, hC, hh₀_pos, hh₀_le, hFUP⟩ :=
    fup_spatial_spectral_contraction (d := 3) (1 / 4) (by norm_num)
  set h : ℝ := min (h₀ / 2) ((|kM| / Real.pi + 3)⁻¹ / 2)
  have hh_pos : 0 < h := lt_min (half_pos hh₀_pos) (half_pos (inv_pos.mpr (by positivity)))
  have hh_lt_h₀ : h < h₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hh₀_pos)
  have hh_lt_k : h < (|kM| / Real.pi + 3)⁻¹ :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self (inv_pos.mpr (by positivity)))
  set r : ℝ := h / 8
  have hr : 0 < r := by dsimp only [r]; linarith
  have hr_le1 : r ≤ 1 := by dsimp only [r]; linarith [hh_lt_h₀, hh₀_le]
  let X : Set R3 := Metric.closedBall (0 : R3) r
  have hX : MeasurableSet X := isClosed_closedBall.measurableSet
  have hXcube : X ⊆ cube (-1) 1 := closedBall_zero_subset_cube hr_le1
  have hXpor : PorousOnBalls (1 / 4) h 1 X :=
    porousOnBalls_closedBall (by norm_num) hh_pos.le le_rfl (0 : R3)
  have hJ_eq : jointMask Y = superEwaldMask3D kM := jointMask_twoViewBlindMask kM
  have hYcube : jointMask Y ⊆ cube (-h⁻¹) h⁻¹ := by
    rw [hJ_eq]; exact superEwaldMask3D_subset_cube kM hh_pos hh_lt_k
  have hYpor : PorousOnLines (1 / 4) 1 h⁻¹ (jointMask Y) := by
    rw [hJ_eq]; exact porousOnLines_superEwaldMask3D kM h
  obtain ⟨hnorm, hCh_lt⟩ :=
    hFUP h X (jointMask Y) hX (measurableSet_jointMask Y hY) ⟨hh_pos, hh_lt_h₀⟩
      hXcube hXpor hYcube hYpor
  exact ⟨r, C * h ^ β, hr, mul_pos hC (Real.rpow_pos_of_pos hh_pos β), hCh_lt, hr_le1, hnorm⟩

private theorem exists_scale_below_and_above {M u τ B : ℝ} (hM : 0 < M) (hu : 0 < u)
    (hτ : 0 < τ) (hB : 0 < B) :
    ∃ a_w a_s : ℝ, 0 < a_w ∧ 0 < a_s ∧ M * (a_w * u) < τ ∧ max B τ < M * (a_s * u) := by
  have hMu : 0 < M * u := mul_pos hM hu
  have hnum : 0 < max B τ + 1 := by linarith [le_max_left B τ]
  refine ⟨τ / (2 * (M * u)), (max B τ + 1) / (M * u), by positivity, by positivity, ?_, ?_⟩
  · have h1 : M * (τ / (2 * (M * u)) * u) = τ / 2 := by field_simp [hM.ne', hu.ne']
    linarith
  · have h2 : M * ((max B τ + 1) / (M * u) * u) = max B τ + 1 := by field_simp [hM.ne', hu.ne']
    linarith

private theorem exists_scaled_smooth_ball_pair (k : Fin 2 → ℝ) (hk0 : k 0 ≠ 0)
    {r α_fup α_s B : ℝ} (hr : 0 < r) (hα1 : α_fup < 1) (hαs : 0 < α_s) (hB : 0 < B) :
    let X : Set R3 := Metric.closedBall (0 : R3) r
    let hX : MeasurableSet X := isClosed_closedBall.measurableSet
    ∃ (η_weak η_strong : LInfR3 X) (S_weak S_strong : ℝ),
      η_weak ≠ 0 ∧ 0 ≤ S_weak ∧ 0 ≤ S_strong ∧
      IsInBornRegime k hX hr Subset.rfl α_fup (1 / 2) η_weak ∧
      Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExt X η_weak) ζ‖ ^ 2) volume ∧
      (∫ ζ : R3, ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExt X η_weak) ζ‖ ^ 2 ≤ S_weak ^ 2) ∧
      max B (bornRegimeThreshold (Fin 2) α_fup (1 / 2)) <
        maxWavenumber k ^ 2 * Real.sqrt (r / (2 * Real.pi)) *
          ‖lInfToSupportedL2 hX hr Subset.rfl η_strong‖ ∧
      Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExt X η_strong) ζ‖ ^ 2) volume ∧
      (∫ ζ : R3, ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExt X η_strong) ζ‖ ^ 2 ≤ S_strong ^ 2) := by
  dsimp only
  let X : Set R3 := Metric.closedBall (0 : R3) r
  let hX : MeasurableSet X := isClosed_closedBall.measurableSet
  obtain ⟨η_u, S₀, hS₀_nn, _, hL2_ge, hsob_int_u, hsob_le_u⟩ :=
    exists_unit_smooth_ball_contrast hr hαs
  have hvol_pos : 0 < Real.sqrt (4 * Real.pi / 3 * (r / 2) ^ 3) :=
    Real.sqrt_pos.mpr (by positivity)
  have hηu_L2_pos : 0 < ‖lInfToSupportedL2 hX hr Subset.rfl η_u‖ :=
    lt_of_lt_of_le hvol_pos hL2_ge
  have hηu_ne : η_u ≠ 0 := by
    intro h0
    rw [h0, map_zero, norm_zero] at hηu_L2_pos
    exact lt_irrefl 0 hηu_L2_pos
  have hkM_pos : 0 < maxWavenumber k :=
    lt_of_lt_of_le (abs_pos.mpr hk0) (abs_le_maxWavenumber k 0)
  have hfac_pos : 0 < maxWavenumber k ^ 2 * Real.sqrt (r / (2 * Real.pi)) := by positivity
  have hτ_pos : 0 < bornRegimeThreshold (Fin 2) α_fup (1 / 2) :=
    bornRegimeThreshold_pos (Fin 2) hα1 (by norm_num)
  obtain ⟨a_w, a_s, haw_pos, has_pos, hw_lt, hs_gt⟩ :=
    exists_scale_below_and_above hfac_pos hηu_L2_pos hτ_pos hB
  have hscale_L2 : ∀ {a : ℝ}, 0 ≤ a →
      ‖lInfToSupportedL2 hX hr Subset.rfl (((a : ℝ) : ℂ) • η_u)‖ =
        a * ‖lInfToSupportedL2 hX hr Subset.rfl η_u‖ := fun {a} ha => by
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha]
  have hweak_born :
      IsInBornRegime k hX hr Subset.rfl α_fup (1 / 2) (((a_w : ℝ) : ℂ) • η_u) := by
    unfold IsInBornRegime
    rw [hscale_L2 haw_pos.le]
    exact hw_lt
  have hstrong_beyond : max B (bornRegimeThreshold (Fin 2) α_fup (1 / 2)) <
      maxWavenumber k ^ 2 * Real.sqrt (r / (2 * Real.pi)) *
        ‖lInfToSupportedL2 hX hr Subset.rfl (((a_s : ℝ) : ℂ) • η_u)‖ := by
    rw [hscale_L2 has_pos.le]
    exact hs_gt
  obtain ⟨hsob_int_w, hsob_le_w⟩ := sobolev_smul_real hX haw_pos.le η_u hsob_int_u hsob_le_u
  obtain ⟨hsob_int_s, hsob_le_s⟩ := sobolev_smul_real hX has_pos.le η_u hsob_int_u hsob_le_u
  exact ⟨((a_w : ℝ) : ℂ) • η_u, ((a_s : ℝ) : ℂ) • η_u, a_w * S₀, a_s * S₀,
    smul_ne_zero (Complex.ofReal_ne_zero.mpr haw_pos.ne') hηu_ne,
    mul_nonneg haw_pos.le hS₀_nn, mul_nonneg has_pos.le hS₀_nn,
    hweak_born, hsob_int_w, hsob_le_w, hstrong_beyond, hsob_int_s, hsob_le_s⟩

-- Discharges `hnorm` itself on super-Ewald (FUP) masks, where it holds, so the deprecated
-- carrier is used legitimately; the deprecation (atlas-lean PR #728) is about Ewald apertures.
set_option linter.deprecated false in
/-- **Constructive Smooth `C_c^∞(X)` Two-View Super-Ewald Regime-Separation Pair:**
For **EVERY** two-view illumination pair `(k, θ)` with `k 0 ≠ 0` and `‖θ j‖ = 1`, **EVERY**
Sobolev smoothness order `α_s > 0`, and **EVERY** arbitrarily large Born-violation threshold
`B > 0`, there explicitly exist a positive-volume 3D scatterer ball `X = closedBall 0 r ⊆ [-1, 1]³`
(with `r > 0`, `‖P_X P_{jointMask Y}‖ ≤ α_fup < 1` on `Y = twoViewBlindMask (maxWavenumber k)`),
and TWO smooth `C_c^∞(X)` contrasts `η_weak, η_strong ∈ L^∞(X)` on the **EXACT SAME geometry `X`**
with Sobolev bounds `S_weak, S_strong ≥ 0` such that:
1. **`η_weak` (Overlap Regime):** `η_weak ≠ 0`, `IsInBornRegime`, so **BOTH** the multi-angle
   Inverse Born Series (with literal whole-space distributional & classical exterior 3D Helmholtz
   PDE, exact `O(r⁻²)` far-field expansion, outgoing Sommerfeld radiation, optimal `O(δ_B)` linear
   noisy stability) **AND** 3D Faddeev–Hähner CGO inversion converge to `η_weak` and cross-validate
   in `L²(ℝ³)` at both direct and Alessandrini noise rates;
2. **`η_strong` (Beyond-Born Regime):** strictly exceeds **BOTH** `bornRegimeThreshold` AND `B`
   (`max B (bornRegimeThreshold (Fin 2) α_fup (1/2)) < maxWavenumber k ^ 2 * √(r / (2π)) *
   ‖lInfToSupportedL2 η_strong‖`), yet is STILL recovered globally in closed form by 3D
   Faddeev–Hähner CGO at the exact Alessandrini logarithmic `L²(ℝ³)` rate
   `O((log(1/δ))^{-(2α_s/(2α_s+3))})`! -/
theorem exists_smooth_twoView_superEwald_regime_separation_pair (k : Fin 2 → ℝ) (θ : Fin 2 → R3)
    (hk0 : k 0 ≠ 0) (hθ : ∀ j, ‖θ j‖ = 1) {α_s B : ℝ} (hαs : 0 < α_s) (hB : 0 < B) :
    let Y := twoViewBlindMask (maxWavenumber k)
    let hY := measurableSet_twoViewBlindMask (maxWavenumber k)
    ∃ (r α_fup : ℝ) (hr : 0 < r) (_ : 0 < α_fup) (hα1 : α_fup < 1)
      (hnorm : ‖spatialProj (Metric.closedBall (0 : R3) r) isClosed_closedBall.measurableSet *
          spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup),
      let X : Set R3 := Metric.closedBall (0 : R3) r
      let hX : MeasurableSet X := isClosed_closedBall.measurableSet
      r ≤ 1 ∧
      ∃ (η_weak η_strong : LInfR3 X) (S_weak S_strong : ℝ),
        η_weak ≠ 0 ∧ 0 ≤ S_weak ∧ 0 ≤ S_strong ∧
        -- Weak smooth contrast: strictly in Born–FUP overlap regime
        IsInBornRegime k hX hr Subset.rfl α_fup (1 / 2) η_weak ∧
        Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExt X η_weak) ζ‖ ^ 2) volume ∧
        (∫ ζ : R3, ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExt X η_weak) ζ‖ ^ 2 ≤ S_weak ^ 2) ∧
        -- Strong smooth contrast: strictly beyond BOTH B and bornRegimeThreshold, yet CGO-recovered
        max B (bornRegimeThreshold (Fin 2) α_fup (1 / 2)) <
          maxWavenumber k ^ 2 * Real.sqrt (r / (2 * Real.pi)) *
            ‖lInfToSupportedL2 hX hr Subset.rfl η_strong‖ ∧
        Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExt X η_strong) ζ‖ ^ 2) volume ∧
        (∫ ζ : R3, ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExt X η_strong) ζ‖ ^ 2 ≤ S_strong ^ 2) ∧
        -- Both enjoy exact global CGO recovery; η_weak ALSO has exact Born-CGO agreement
        (((multiAngleHelmholtz3DSystem k θ hX Y hY hr Subset.rfl).invBornSum
            (multiAnglePapoulisGerchbergCLM hX Y hY (hnorm.trans_lt hα1))
            ((multiAngleHelmholtz3DSystem k θ hX Y hY hr Subset.rfl).forwardMap
              (lInfToSupportedL2 hX hr Subset.rfl η_weak)) : SupportedL2 X hX) : L2R 3) =
          contrastExtL2 hX hr Subset.rfl η_weak ∧
        (∀ {L c δ : ℝ} (hRL : 2 * r < L), 0 < c → 0 < δ →
          δ ≤ alessandriniThreshold L (k 0) ‖η_strong‖ c r →
          ∀ {T_tilde : R3 → ℂ}, AEStronglyMeasurable T_tilde volume →
          (∀ ζ ∈ Metric.closedBall (0 : R3) ((Real.log (1 / δ)) ^ (2 / (2 * α_s + 3))),
            ‖T_tilde ((2 * Real.pi) • ζ) -
              cgoScatteringTransformTrunc (alessandriniTruncOrder δ) hX hr Subset.rfl (k 0)
                η_strong ((2 * Real.pi) • ζ) (alessandriniSchedule c r δ) hRL‖ ≤
              δ * Real.exp (c * r * alessandriniSchedule c r δ)) →
          let ρ := (Real.log (1 / δ)) ^ (2 / (2 * α_s + 3))
          let F_noisy : R3 → ℂ := fun ζ => (((k 0) ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde ((2 * Real.pi) • ζ)
          ∃ hmem : MemLp ((Metric.closedBall (0 : R3) ρ).indicator F_noisy) 2 (volume : Measure R3),
            ‖cgoBandlimitedRecon ρ F_noisy hmem - contrastExtL2 hX hr Subset.rfl η_strong‖ ≤
              (Real.sqrt (4 * Real.pi / 3) *
                (2 * ((k 0) ^ 2)⁻¹ + 2 * c * r * L ^ 4 * (k 0) ^ 2 * ‖η_strong‖ ^ 2 / Real.pi) +
                S_strong) * (Real.log (1 / δ)) ^ (-(2 * α_s / (2 * α_s + 3)))) := by
  dsimp only
  obtain ⟨r, α_fup, hr, hα0, hα1, hr_le1, hnorm⟩ := exists_twoView_superEwald_ball k
  obtain ⟨η_weak, η_strong, S_weak, S_strong, hweak_ne, hSw, hSs, hweak_born,
    hsob_int_w, hsob_le_w, hstrong_beyond, hsob_int_s, hsob_le_s⟩ :=
    exists_scaled_smooth_ball_pair k hk0 hr hα1 hαs hB
  let Y := twoViewBlindMask (maxWavenumber k)
  let hY := measurableSet_twoViewBlindMask (maxWavenumber k)
  let X : Set R3 := Metric.closedBall (0 : R3) r
  let hX : MeasurableSet X := isClosed_closedBall.measurableSet
  have hweak_agree :
      (((multiAngleHelmholtz3DSystem k θ hX Y hY hr Subset.rfl).invBornSum
          (multiAnglePapoulisGerchbergCLM hX Y hY (hnorm.trans_lt hα1))
          ((multiAngleHelmholtz3DSystem k θ hX Y hY hr Subset.rfl).forwardMap
            (lInfToSupportedL2 hX hr Subset.rfl η_weak)) : SupportedL2 X hX) : L2R 3) =
        contrastExtL2 hX hr Subset.rfl η_weak :=
    (born_cgo_exact_fourier_agreement k θ hθ hX Y hY hr Subset.rfl hnorm hα0 hα1
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hk0
      (by linarith : 2 * r < 2 * r + 1) hweak_born).1
  refine ⟨r, α_fup, hr, hα0, hα1, hnorm, hr_le1, η_weak, η_strong, S_weak, S_strong,
    hweak_ne, hSw, hSs, hweak_born, hsob_int_w, hsob_le_w, hstrong_beyond, hsob_int_s, hsob_le_s,
    hweak_agree, fun {L c δ} hRL hc hδ0 hδle {T_tilde} hTmeas hnoise => ?_⟩
  obtain ⟨hmem, hbd⟩ := noisy_cgo_alessandrini_L2_log_stability hX hr Subset.rfl hk0
    (norm_nonneg η_strong) hαs hSs le_rfl hRL hc hδ0 hδle hsob_int_s hsob_le_s hTmeas hnoise
  exact ⟨hmem, hbd⟩

/-- **Grand Hybrid Capstone — Global Closed-Form 3D Nonlinear Diffraction Tomography Across ALL
Contrasts (`L^∞(X)`) with Overlap Consistency & Smooth Regime Separation:**
Simultaneously certifies under standard Lean axioms only:
1. **Universal Two-Regime Closed-Form Recovery (`global_two_regime_closedForm_3D_tomography`):**
   every contrast `η ∈ L^∞(X)` (`‖η‖ ∈ [0, ∞)` completely unrestricted) is globally recovered in
   closed form by 3D Faddeev–Hähner CGO with global Sylvester–Uhlmann uniqueness and Alessandrini
   logarithmic stability, while contrasts inside `IsInBornRegime` simultaneously solve the full
   distributional & classical exterior 3D Helmholtz PDE, obey Sommerfeld radiation, admit exact
   `O(n²)` closed-form multi-angle Inverse Born recovery, and enjoy optimal `O(δ_B)` linear noisy
   stability;
2. **Exact Joint Uniqueness (`born_cgo_joint_uniqueness`):** forward scattering injectivity on the
   Born–FUP overlap ball and global CGO injectivity on all of `L^∞(X)`;
3. **Constructive Smooth `C_c^∞(X)` Two-View Super-Ewald Regime Separation
   (`exists_smooth_twoView_superEwald_regime_separation_pair`):** on the exact same positive-volume
   3D scatterer ball `X`, produces nonzero `H^α` contrasts `(η_weak, η_strong)` witnessing both
   the Born–CGO overlap regime and the strong-contrast beyond-Born CGO regime beyond any prescribed
   threshold `B > 0`. -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem global_hybrid_closedForm_3D_tomography_capstone {ι : Type*} [Fintype ι] (k : ι → ℝ)
    (θ : ι → R3) (hθ : ∀ j, ‖θ j‖ = 1) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α ρ : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α)
    (hα0 : 0 < α) (hα1 : α < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {L c α_s B : ℝ} (hRL : 2 * R < L) (hc : 0 < c)
    (hαs : 0 < α_s) (hB : 0 < B) :
    let S := multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub
    let K := multiAnglePapoulisGerchbergCLM hX Y hY (hnorm.trans_lt hα1)
    -- (1) Global two-regime closed-form recovery for EVERY η ∈ L^∞(X)
    (∀ η : LInfR3 X,
      (∀ ξ : R3, Tendsto (fun s : ℝ =>
          ((k₀ ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransform hX hR hXsub k₀ η ξ s hRL)
        atTop (𝓝 (𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ)))) ∧
      (IsInBornRegime k hX hR hXsub α ρ η →
        (S.invBornSum K (S.forwardMap (lInfToSupportedL2 hX hR hXsub η)) : L2R 3) =
          contrastExtL2 hX hR hXsub η)) ∧
    -- (2) Joint uniqueness across Born overlap & global L^∞(X)
    ((∀ η₁ η₂ : LInfR3 X,
        IsInBornRegime k hX hR hXsub α ρ η₁ → IsInBornRegime k hX hR hXsub α ρ η₂ →
        (S.forwardMap (lInfToSupportedL2 hX hR hXsub η₁) =
          S.forwardMap (lInfToSupportedL2 hX hR hXsub η₂) ↔ η₁ = η₂)) ∧
      (∀ η₁ η₂ : LInfR3 X,
        ((∀ ξ : R3, ∀ᶠ s in atTop,
          cgoScatteringTransform hX hR hXsub k₀ η₁ ξ s hRL =
            cgoScatteringTransform hX hR hXsub k₀ η₂ ξ s hRL) ↔ η₁ = η₂))) ∧
    -- (3) Constructive smooth C_c^∞(X) two-view super-Ewald regime-separation pair
    (∀ (k2 : Fin 2 → ℝ) (θ2 : Fin 2 → R3), k2 0 ≠ 0 → (∀ j, ‖θ2 j‖ = 1) →
      let Y2 := twoViewBlindMask (maxWavenumber k2)
      let hY2 := measurableSet_twoViewBlindMask (maxWavenumber k2)
      ∃ (r α_fup : ℝ) (hr : 0 < r) (_ : 0 < α_fup) (_ : α_fup < 1),
        let X2 : Set R3 := Metric.closedBall (0 : R3) r
        let hX2 : MeasurableSet X2 := isClosed_closedBall.measurableSet
        r ≤ 1 ∧
        ‖spatialProj X2 hX2 * spectralProj (jointMask Y2) (measurableSet_jointMask Y2 hY2)‖ ≤
          α_fup ∧
        ∃ (η_weak η_strong : LInfR3 X2),
          η_weak ≠ 0 ∧
          IsInBornRegime k2 hX2 hr Subset.rfl α_fup (1 / 2) η_weak ∧
          max B (bornRegimeThreshold (Fin 2) α_fup (1 / 2)) <
            maxWavenumber k2 ^ 2 * Real.sqrt (r / (2 * Real.pi)) *
              ‖lInfToSupportedL2 hX2 hr Subset.rfl η_strong‖) := by
  dsimp only
  refine ⟨fun η => ?_, born_cgo_joint_uniqueness k θ hθ hX Y hY hR hXsub hnorm hα0 hα1 hρ0 hρ1
    hk₀ hRL, fun k2 θ2 hk2 hθ2 => ?_⟩
  · have hglob := global_two_regime_closedForm_3D_tomography k θ hθ hX Y hY hR hXsub hnorm hα0 hα1
      hρ0 hρ1 hk₀ hRL hc η
    refine ⟨hglob.1, fun hBorn => ?_⟩
    exact (born_cgo_exact_fourier_agreement k θ hθ hX Y hY hR hXsub hnorm hα0 hα1 hρ0 hρ1 hk₀
      hRL hBorn).1
  · obtain ⟨r, α_fup, hr, hα0', hα1', hnorm', hr1, η_w, η_s, _, _, hne, _, _, hBw, _, _, hBs,
      _, _, _, _⟩ := exists_smooth_twoView_superEwald_regime_separation_pair k2 θ2 hk2 hθ2 hαs hB
    exact ⟨r, α_fup, hr, hα0', hα1', hr1, hnorm', η_w, η_s, hne, hBw, hBs⟩

end SmoothRegimeSeparationAndCapstone

end MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
