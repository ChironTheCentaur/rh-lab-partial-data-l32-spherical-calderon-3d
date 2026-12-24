/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography
public import MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
public import MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND
public import MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND

/-!
# Global Hybrid Born–CGO Closed-Form Higher-Dimensional (`d ≥ 3`) Nonlinear Diffraction Tomography

Central-spine generalization of `BornCGOHybridTomography3D` to **EVERY spatial dimension `d ≥ 3`**,
uniting the subcritical `d`-dimensional Riesz–Helmholtz multi-angle FUP Inverse Born Series with the
global arbitrary-contrast `d`-dimensional Faddeev–Hähner CGO inversion engine and the Mandache
minimax optimality lower bounds:

## Main Results

1. **Canonical `d`-Dim `L^∞(X) →L[ℂ] SupportedL2 X hX` Embedding (`Section 1`):**
   - `contrastExtL2ND`, `lInfToSupportedL2ND`, `norm_lInfToSupportedL2ND_le`,
     `lInfToSupportedL2ND_injective`: packages zero-extension `η ↦ 1_X η` in `ℝᵈ` as an injective
     bounded `ℂ`-linear embedding with sharp operator norm bound `≤ √(ω_d R^d)`.
2. **Concrete `d`-Dim Subcritical Riesz–Helmholtz Volume-Scattering & Multi-Angle FUP Inverse Born
   System (`Section 2`):**
   - `rieszGreenND`, `rieszKernelConst`, `rieszVolumeBilinND`: for EVERY dimension `d ≥ 1` and
     EVERY subcritical Riesz exponent `0 < α < d / 2` (recovering the 3D Helmholtz singularity
     `‖z‖⁻¹` at `d = 3, α = 1`), builds the concrete volume-integral operator on
     `SupportedL2 X hX →L[ℂ] LInfRd d X →L[ℂ] LInfRd d X` via `SuperEwaldWitnesses`'s exact
     layer-cake bound `lintegral_inv_norm_rpow_sub_le_Rd`, with explicit norm bound
     `≤ k² * √(ω_d * (d / (d - 2α)) * (2 R)^{d - 2α})`.
   - `planeWaveFunND`, `incidentPlaneWaveND`, `scatteredSourceFunND`, `rieszMaskedMeasBilinND`,
     `rieszNonlinearFarField_eq_fourier_ND`: exact `d`-dim nonlinear far-field diffraction identity
     and unit-norm frequency-masked measurement operator linearizing identically to `P_{Yᶜ} η`.
   - `multiAngleRieszNDSystem`, `multiAnglePapoulisGerchbergCLMND`,
     `multiAnglePapoulisGerchbergTruncCLMND`,
     `multiAngle_rieszND_doublyTruncated_noisy_optimal_rate`: exact `O(n²)` closed-form multi-angle
     FUP Inverse Born recovery and optimal `O(δ)` linear noisy stability at logarithmic depths
     `O(log(1/δ))` in EVERY dimension `d ≥ 1`.
3. **All-Dimension (`d ≥ 3`) Born–CGO Overlap Agreement, Finite-Depth Noisy Cross-Validation &
   Global Two-Regime Dichotomy (`Section 3`):**
   - `bornRegimeThresholdND`, `IsInBornRegimeND`: exact physical Born–FUP convergence threshold in
     dimension `d`.
   - `born_cgo_exact_fourier_agreement_ND`: inside `IsInBornRegimeND`, the multi-angle FUP Inverse
     Born Series and the high-`s` `d`-dim Faddeev–Hähner CGO scattering transform target the exact
     same contrast in `L²(ℝᵈ)` and Fourier space.
   - `born_cgo_noisy_overlap_direct_consistency_ND` &
     `born_cgo_noisy_overlap_alessandrini_consistency_ND`: quantitative `L²(ℝᵈ)` cross-validation
     between the purely finite doubly-truncated noisy Born estimator (`O(δ_B)`) and the purely
     finite bandlimited noisy `d`-dim CGO estimator under direct noise (`O(δ_C^{2α_s/(2α_s+d)})`)
     and exponentially-amplified Alessandrini noise (`O((log(1/δ_C))^{-(2α_s/(2α_s+d))})`).
   - `born_cgo_joint_uniqueness_ND` & `global_two_regime_closedForm_ND_tomography`: complete
     two-regime closed-form reconstruction covering ALL contrasts `η ∈ L^∞(X)` (`‖η‖ ∈ [0, ∞)`
     completely unrestricted!) in EVERY dimension `d ≥ 3`.
4. **Constructive Smooth `C_c^∞(B_r ⊂ ℝᵈ)` Two-View Super-Ewald Regime-Separation Pair & Grand
   All-Dimension Hybrid Capstone (`Section 4`):**
   - `superEwaldMaskND`, `twoViewBlindMaskND`: explicit unbounded per-view masks in `ℝᵈ` (`d ≥ 3`)
     whose joint mask is a positive-volume porous ball strictly outside the `d`-dim Ewald sphere
     `‖ζ‖ > |k| / π`.
   - `exists_smooth_twoView_superEwald_regime_separation_pair_ND`: on the exact same `d`-dim ball
     `X = closedBall 0 r ⊂ [-1, 1]ᵈ`, produces nonzero `C_c^∞(X)` contrasts `(η_weak, η_strong)`
     separating the Born–CGO overlap regime from the beyond-Born regime beyond ANY prescribed
     threshold `B > 0` while CGO recovers `η_strong` at the exact Alessandrini logarithmic rate.
   - `global_hybrid_closedForm_ND_tomography_capstone`: flagship all-dimension `d ≥ 3` capstone
     uniting two-regime hybrid reconstruction, joint uniqueness, constructive smooth regime
     separation, and Mandache minimax optimality.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND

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
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND
open MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND

/-! ### Section 1: Canonical `d`-dim `L^∞(X) →L[ℂ] SupportedL2 X hX` embedding -/

section LInfToSupportedL2ND

/-- Canonical `L²(ℝᵈ)` element associated to a bounded scatterer contrast `η ∈ L^∞(X)`. -/
def contrastExtL2ND {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (η : LInfRd d X) : L2R d :=
  (memLp_two_contrastExtND hX hR hXsub η).toLp (contrastExtND X η)

theorem contrastExtL2ND_coeFn {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (η : LInfRd d X) :
    (contrastExtL2ND hX hR hXsub η : Rd d → ℂ) =ᵐ[volume] contrastExtND X η :=
  (memLp_two_contrastExtND hX hR hXsub η).coeFn_toLp

theorem spatialProj_contrastExtL2ND {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (η : LInfRd d X) :
    spatialProj X hX (contrastExtL2ND hX hR hXsub η) = contrastExtL2ND hX hR hXsub η := by
  apply Lp.ext
  filter_upwards [spatialProj_coeFn X hX (contrastExtL2ND hX hR hXsub η),
    contrastExtL2ND_coeFn hX hR hXsub η] with x hsp hcoe
  rw [hsp]
  by_cases hx : x ∈ X
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, hcoe, contrastExtND, Set.indicator_of_notMem hx]

theorem mem_supportedL2_contrastExtL2ND {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (η : LInfRd d X) :
    contrastExtL2ND hX hR hXsub η ∈ SupportedL2 X hX :=
  (mem_supportedL2_iff X hX _).mpr (spatialProj_contrastExtL2ND hX hR hXsub η)

/-- Sharp `d`-dim `L^∞(X) → L²(ℝᵈ)` norm bound `‖1_X η‖₂ ≤ √(ω_d R^d) ‖η‖_∞`. -/
theorem norm_contrastExtL2ND_le {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (η : LInfRd d X) :
    ‖contrastExtL2ND hX hR hXsub η‖ ≤ Real.sqrt (unitBallVol d * R ^ d) * ‖η‖ := by
  unfold contrastExtL2ND
  rw [Lp.norm_toLp]
  have hind : eLpNorm (contrastExtND X η) 2 (volume : Measure (Rd d)) =
      eLpNorm (η : Rd d → ℂ) 2 ((volume : Measure (Rd d)).restrict X) := by
    have hfun : contrastExtND X η = X.indicator (η : Rd d → ℂ) := rfl
    rw [hfun]
    exact eLpNorm_indicator_eq_eLpNorm_restrict (μ := (volume : Measure (Rd d))) (p := 2)
      (f := (η : Rd d → ℂ)) hX.nullMeasurableSet
  rw [hind]
  have hle := eLpNorm_le_of_ae_bound (p := 2) (Lp.aestronglyMeasurable η)
    (ae_norm_lInfRd_le_self η)
  have hvol_nn : 0 ≤ unitBallVol d * R ^ d :=
    mul_nonneg (unitBallVol_pos d).le (pow_nonneg hR.le d)
  have hvol_le : ((volume : Measure (Rd d)).restrict X) Set.univ ≤
      ENNReal.ofReal (unitBallVol d * R ^ d) := by
    rw [Measure.restrict_apply_univ]
    calc volume X ≤ volume (Metric.closedBall (0 : Rd d) R) := measure_mono hXsub
      _ = ENNReal.ofReal (unitBallVol d * R ^ d) := volume_closedBall_Rd d 0 hR.le
  have hvol_rpow : (((volume : Measure (Rd d)).restrict X) Set.univ) ^ (2 : ℝ)⁻¹ ≤
      ENNReal.ofReal (Real.sqrt (unitBallVol d * R ^ d)) := by
    calc (((volume : Measure (Rd d)).restrict X) Set.univ) ^ (2 : ℝ)⁻¹
        ≤ (ENNReal.ofReal (unitBallVol d * R ^ d)) ^ (2 : ℝ)⁻¹ :=
          ENNReal.rpow_le_rpow hvol_le (by positivity)
      _ = ENNReal.ofReal ((unitBallVol d * R ^ d) ^ (2 : ℝ)⁻¹) :=
          ENNReal.ofReal_rpow_of_nonneg hvol_nn (by positivity)
      _ = ENNReal.ofReal (Real.sqrt (unitBallVol d * R ^ d)) := by
          rw [Real.sqrt_eq_rpow, one_div]
  have hprod : eLpNorm (η : Rd d → ℂ) 2 ((volume : Measure (Rd d)).restrict X) ≤
      ENNReal.ofReal (Real.sqrt (unitBallVol d * R ^ d) * ‖η‖) := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2] at hle
    calc eLpNorm (η : Rd d → ℂ) 2 ((volume : Measure (Rd d)).restrict X)
        ≤ (((volume : Measure (Rd d)).restrict X) Set.univ) ^ (2 : ℝ)⁻¹ *
            ENNReal.ofReal ‖η‖ := hle
      _ ≤ ENNReal.ofReal (Real.sqrt (unitBallVol d * R ^ d)) * ENNReal.ofReal ‖η‖ := by
          gcongr
      _ = ENNReal.ofReal (Real.sqrt (unitBallVol d * R ^ d) * ‖η‖) :=
          (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod).trans
    (le_of_eq (ENNReal.toReal_ofReal (by positivity)))

theorem contrastExtL2ND_add {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (η₁ η₂ : LInfRd d X) :
    contrastExtL2ND hX hR hXsub (η₁ + η₂) =
      contrastExtL2ND hX hR hXsub η₁ + contrastExtL2ND hX hR hXsub η₂ := by
  apply Lp.ext
  have hae : ∀ᵐ x ∂volume, x ∈ X → ((η₁ + η₂ : LInfRd d X) : Rd d → ℂ) x = η₁ x + η₂ x :=
    (ae_restrict_iff' hX).mp (Lp.coeFn_add η₁ η₂)
  filter_upwards [contrastExtL2ND_coeFn hX hR hXsub (η₁ + η₂),
    Lp.coeFn_add (contrastExtL2ND hX hR hXsub η₁) (contrastExtL2ND hX hR hXsub η₂),
    contrastExtL2ND_coeFn hX hR hXsub η₁, contrastExtL2ND_coeFn hX hR hXsub η₂, hae]
    with x h12 hadd h1 h2 hpt
  rw [h12, hadd, Pi.add_apply, h1, h2]
  by_cases hx : x ∈ X
  · simp only [contrastExtND, Set.indicator_of_mem hx]
    exact hpt hx
  · simp [contrastExtND, hx]

theorem contrastExtL2ND_smul {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (c : ℂ) (η : LInfRd d X) :
    contrastExtL2ND hX hR hXsub (c • η) = c • contrastExtL2ND hX hR hXsub η := by
  apply Lp.ext
  have hae : ∀ᵐ x ∂volume, x ∈ X → ((c • η : LInfRd d X) : Rd d → ℂ) x = c * η x := by
    have h := (ae_restrict_iff' hX).mp (Lp.coeFn_smul c η)
    filter_upwards [h] with x hx hmem
    simpa [Pi.smul_apply, smul_eq_mul] using hx hmem
  filter_upwards [contrastExtL2ND_coeFn hX hR hXsub (c • η),
    Lp.coeFn_smul c (contrastExtL2ND hX hR hXsub η),
    contrastExtL2ND_coeFn hX hR hXsub η, hae] with x hc hsmul h1 hpt
  rw [hc, hsmul, Pi.smul_apply, smul_eq_mul, h1]
  by_cases hx : x ∈ X
  · simp [contrastExtND, hx, hpt hx]
  · simp [contrastExtND, hx]

/-- **Canonical `d`-Dim Continuous Linear Embedding `L^∞(X) →L[ℂ] SupportedL2 X hX`:**
maps every bounded `d`-dim scatterer contrast `η ∈ L^∞(X)` to its zero-extended `L²_X(ℝᵈ)`
contrast with sharp operator norm `≤ √(ω_d R^d)`. -/
def lInfToSupportedL2ND {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) :
    LInfRd d X →L[ℂ] SupportedL2 X hX :=
  LinearMap.mkContinuous
    { toFun := fun η => ⟨contrastExtL2ND hX hR hXsub η,
        mem_supportedL2_contrastExtL2ND hX hR hXsub η⟩
      map_add' := fun η₁ η₂ => Subtype.ext (contrastExtL2ND_add hX hR hXsub η₁ η₂)
      map_smul' := fun c η => Subtype.ext (contrastExtL2ND_smul hX hR hXsub c η) }
    (Real.sqrt (unitBallVol d * R ^ d))
    (fun η => norm_contrastExtL2ND_le hX hR hXsub η)

@[simp]
theorem lInfToSupportedL2ND_coe {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (η : LInfRd d X) :
    ((lInfToSupportedL2ND hX hR hXsub η : SupportedL2 X hX) : L2R d) =
      contrastExtL2ND hX hR hXsub η := rfl

theorem norm_lInfToSupportedL2ND_le {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) :
    ‖lInfToSupportedL2ND hX hR hXsub‖ ≤ Real.sqrt (unitBallVol d * R ^ d) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

theorem norm_lInfToSupportedL2ND_apply_le {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (η : LInfRd d X) :
    ‖lInfToSupportedL2ND hX hR hXsub η‖ ≤ Real.sqrt (unitBallVol d * R ^ d) * ‖η‖ :=
  norm_contrastExtL2ND_le hX hR hXsub η

/-- Injectivity of the canonical `d`-dim `L^∞(X) ↪ SupportedL2 X hX` contrast embedding. -/
theorem lInfToSupportedL2ND_injective {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) :
    Function.Injective (lInfToSupportedL2ND hX hR hXsub) := by
  intro η₁ η₂ hEq
  have hL2 : contrastExtL2ND hX hR hXsub η₁ = contrastExtL2ND hX hR hXsub η₂ :=
    congrArg Subtype.val hEq
  have hcoe : contrastExtND X η₁ =ᵐ[volume] contrastExtND X η₂ := by
    filter_upwards [contrastExtL2ND_coeFn hX hR hXsub η₁,
      contrastExtL2ND_coeFn hX hR hXsub η₂] with x h1 h2
    rw [← h1, ← h2, hL2]
  apply Lp.ext
  rw [Filter.EventuallyEq, ae_restrict_iff' hX]
  filter_upwards [hcoe] with x hx hmem
  simpa [contrastExtND, hmem] using hx

end LInfToSupportedL2ND

/-! ### Section 2: Concrete `d`-dim Riesz–Helmholtz volume scattering & multi-angle FUP IBS -/

section RieszHelmholtzVolumeND

/-- Oscillatory `d`-dimensional subcritical Riesz–Helmholtz Green's kernel
`G_{k, α}(z) = exp(i k ‖z‖) / ‖z‖^α` (`z ≠ 0`, `0` at `z = 0`).
At `d = 3, α = 1`, `G_{k, 1}(z) / (4π)` is the exact outgoing 3D Helmholtz Green's function. -/
def rieszGreenND {d : ℕ} (k α : ℝ) (z : Rd d) : ℂ :=
  if z = 0 then 0 else Complex.exp (Complex.I * (k : ℂ) * (‖z‖ : ℂ)) / ((‖z‖ ^ α : ℝ) : ℂ)

theorem measurable_rieszGreenND {d : ℕ} (k α : ℝ) : Measurable (rieszGreenND (d := d) k α) := by
  unfold rieszGreenND
  refine Measurable.ite (measurableSet_singleton (0 : Rd d)) measurable_const ?_
  have h1 : Measurable (fun z : Rd d => Complex.exp (Complex.I * (k : ℂ) * (‖z‖ : ℂ))) :=
    (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_norm))).measurable
  have h2 : Measurable (fun z : Rd d => ((‖z‖ ^ α : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (continuous_norm.measurable.pow_const α)
  exact h1.div h2

theorem norm_rieszGreenND_sq_le {d : ℕ} (k : ℝ) {α : ℝ} (_hα0 : 0 < α) (z : Rd d) :
    ‖rieszGreenND k α z‖ₑ ^ (2 : ℕ) ≤ ENNReal.ofReal ((‖z‖ ^ (2 * α))⁻¹) := by
  unfold rieszGreenND
  split_ifs with hz
  · simp
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hnum : ‖Complex.exp (Complex.I * (k : ℂ) * (‖z‖ : ℂ))‖ = 1 := by
      have harg : Complex.I * (k : ℂ) * (‖z‖ : ℂ) = ((k * ‖z‖ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hnorm : ‖Complex.exp (Complex.I * (k : ℂ) * (‖z‖ : ℂ)) / ((‖z‖ ^ α : ℝ) : ℂ)‖ =
        (‖z‖ ^ α)⁻¹ := by
      rw [norm_div, hnum, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hz_pos.le α), one_div]
    rw [← ofReal_norm, hnorm, ← ENNReal.ofReal_pow (inv_nonneg.mpr (Real.rpow_nonneg hz_pos.le α))]
    apply ENNReal.ofReal_le_ofReal
    rw [inv_pow, ← Real.rpow_natCast (‖z‖ ^ α) 2, ← Real.rpow_mul hz_pos.le]
    have hexp : α * (2 : ℕ) = 2 * α := by push_cast; ring
    rw [hexp]

/-- Exact `L²` Green's-kernel constant `C_{d, α, R} = √(ω_d * (d / (d - 2α)) * (2 R)^{d - 2α})`
for `d ≥ 1`, `0 < α < d / 2`, `R > 0`. -/
def rieszKernelConst (d : ℕ) (α R : ℝ) : ℝ :=
  Real.sqrt (unitBallVolConst d * ((d : ℝ) / ((d : ℝ) - 2 * α)) * (2 * R) ^ ((d : ℝ) - 2 * α))

theorem rieszKernelConst_nonneg (d : ℕ) (α R : ℝ) : 0 ≤ rieszKernelConst d α R :=
  Real.sqrt_nonneg _

theorem rieszKernelConst_pos {d : ℕ} (hd : 1 ≤ d) {α R : ℝ} (hαd : 2 * α < (d : ℝ)) (hR : 0 < R) :
    0 < rieszKernelConst d α R := by
  unfold rieszKernelConst
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_sub : 0 < (d : ℝ) - 2 * α := sub_pos.mpr hαd
  have hω : 0 < unitBallVolConst d := by
    unfold unitBallVolConst
    exact div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d)
      (Real.Gamma_pos_of_pos (by positivity))
  exact Real.sqrt_pos.mpr (mul_pos (mul_pos hω (div_pos hd_pos hd_sub))
    (Real.rpow_pos_of_pos (by positivity) _))

theorem lintegral_eNorm_sq_rieszGreenND_sub_le {d : ℕ} (hd : 1 ≤ d) (k : ℝ) {α R : ℝ}
    (hα0 : 0 < α) (hαd : 2 * α < (d : ℝ)) (hR : 0 < R) {X : Set (Rd d)} (hX : MeasurableSet X)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {x : Rd d} (hx : x ∈ X) :
    ∫⁻ y in X, ‖rieszGreenND k α (x - y)‖ₑ ^ (2 : ℕ) ≤
      ENNReal.ofReal (unitBallVolConst d * ((d : ℝ) / ((d : ℝ) - 2 * α)) *
        (2 * R) ^ ((d : ℝ) - 2 * α)) :=
  (lintegral_mono fun y => norm_rieszGreenND_sq_le k hα0 (x - y)).trans
    (lintegral_inv_norm_rpow_sub_le_Rd hd hα0 hαd hR hX hXsub hx)

private theorem lintegral_eNorm_sq_mul_le_ND {d : ℕ} {X : Set (Rd d)} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfRd d X) :
    (∫⁻ y in X, ‖(η : L2R d) y * u y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u‖ := by
  have hmeas_mul : AEStronglyMeasurable (fun y : Rd d => u y * (η : L2R d) y)
      ((volume : Measure (Rd d)).restrict X) :=
    (Lp.aestronglyMeasurable u).mul (Lp.aestronglyMeasurable (η : L2R d)).restrict
  have heLp_eq : (∫⁻ y in X, ‖(η : L2R d) y * u y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
      eLpNorm (fun y : Rd d => u y * (η : L2R d) y) 2
        ((volume : Measure (Rd d)).restrict X) := by
    have hcomm : (fun y : Rd d => ‖(η : L2R d) y * u y‖ₑ ^ (2 : ℝ)) =
        fun y : Rd d => ‖u y * (η : L2R d) y‖ₑ ^ (2 : ℝ) := by
      ext y; rw [mul_comm]
    rw [hcomm, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hmeas_mul,
      eLpNorm'_eq_lintegral_eNorm]
    simp
  rw [heLp_eq]
  have htop := eLpNorm_le_eLpNorm_top_mul_eLpNorm (g := ((η : L2R d) : Rd d → ℂ)) 2
    (fun a b : ℂ => a * b) 1 continuous_mul (Lp.aestronglyMeasurable u)
    (Eventually.of_forall fun y => by simp)
  rw [ENNReal.coe_one, one_mul] at htop
  have hη_res : eLpNorm ((η : L2R d) : Rd d → ℂ) 2 ((volume : Measure (Rd d)).restrict X) ≤
      eLpNorm ((η : L2R d) : Rd d → ℂ) 2 volume :=
    eLpNorm_mono_measure _ Measure.restrict_le_self
  have hu_eq : eLpNorm (u : Rd d → ℂ) ∞ ((volume : Measure (Rd d)).restrict X) =
      ENNReal.ofReal ‖u‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp u).eLpNorm_ne_top]
  have hη_eq : eLpNorm ((η : L2R d) : Rd d → ℂ) 2 volume = ENNReal.ofReal ‖η‖ := by
    change eLpNorm ((η : L2R d) : Rd d → ℂ) 2 volume = ENNReal.ofReal ‖(η : L2R d)‖
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp (η : L2R d)).eLpNorm_ne_top]
  calc eLpNorm (fun y : Rd d => u y * (η : L2R d) y) 2 ((volume : Measure (Rd d)).restrict X)
      ≤ eLpNorm (u : Rd d → ℂ) ∞ ((volume : Measure (Rd d)).restrict X) *
          eLpNorm ((η : L2R d) : Rd d → ℂ) 2 ((volume : Measure (Rd d)).restrict X) := htop
    _ ≤ eLpNorm (u : Rd d → ℂ) ∞ ((volume : Measure (Rd d)).restrict X) *
          eLpNorm ((η : L2R d) : Rd d → ℂ) 2 volume := by gcongr
    _ = ENNReal.ofReal ‖u‖ * ENNReal.ofReal ‖η‖ := by rw [hu_eq, hη_eq]
    _ = ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u‖ := mul_comm _ _

/-- Raw `d`-dim Riesz–Helmholtz volume integral `k² ∫_{y ∈ X} G_{k, α}(x - y) η(y) u(y) dy`. -/
def rieszVolumeRawND {d : ℕ} (k α : ℝ) {X : Set (Rd d)} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfRd d X) (x : Rd d) : ℂ :=
  ((k ^ 2 : ℝ) : ℂ) * ∫ y in X, rieszGreenND k α (x - y) * ((η : L2R d) y * u y)

theorem integrable_rieszGreenND_mul {d : ℕ} (hd : 1 ≤ d) (k : ℝ) {α R : ℝ}
    (hα0 : 0 < α) (hαd : 2 * α < (d : ℝ)) (hR : 0 < R) {X : Set (Rd d)} {hX : MeasurableSet X}
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (η : SupportedL2 X hX) (u : LInfRd d X)
    {x : Rd d} (hx : x ∈ X) :
    Integrable (fun y : Rd d => rieszGreenND k α (x - y) * ((η : L2R d) y * u y))
        ((volume : Measure (Rd d)).restrict X) ∧
      ‖∫ y in X, rieszGreenND k α (x - y) * ((η : L2R d) y * u y)‖ ≤
        rieszKernelConst d α R * ‖η‖ * ‖u‖ := by
  set μX : Measure (Rd d) := (volume : Measure (Rd d)).restrict X
  have hG_mble : Measurable (fun y : Rd d => rieszGreenND k α (x - y)) :=
    (measurable_rieszGreenND k α).comp (measurable_const.sub measurable_id)
  have hηu_mble : AEStronglyMeasurable (fun y : Rd d => (η : L2R d) y * u y) μX :=
    (Lp.aestronglyMeasurable (η : L2R d)).restrict.mul (Lp.aestronglyMeasurable u)
  have hprod_mble : AEStronglyMeasurable
      (fun y : Rd d => rieszGreenND k α (x - y) * ((η : L2R d) y * u y)) μX :=
    hG_mble.aestronglyMeasurable.mul hηu_mble
  have hHolder : ∫⁻ y, ‖rieszGreenND k α (x - y) * ((η : L2R d) y * u y)‖ₑ ∂μX ≤
      ENNReal.ofReal (rieszKernelConst d α R * ‖η‖ * ‖u‖) := by
    have hmul_eq : (fun y : Rd d => ‖rieszGreenND k α (x - y) * ((η : L2R d) y * u y)‖ₑ) =
        fun y : Rd d => ‖rieszGreenND k α (x - y)‖ₑ * ‖(η : L2R d) y * u y‖ₑ := by
      ext y; simp
    rw [hmul_eq]
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μX Real.HolderConjugate.two_two
      hG_mble.eNorm.aemeasurable hηu_mble.eNorm
    have hconst_nn : 0 ≤ unitBallVolConst d * ((d : ℝ) / ((d : ℝ) - 2 * α)) *
        (2 * R) ^ ((d : ℝ) - 2 * α) := by
      have hω : 0 < unitBallVolConst d := by
        unfold unitBallVolConst
        exact div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d)
          (Real.Gamma_pos_of_pos (by positivity))
      have hd_sub : 0 < (d : ℝ) - 2 * α := sub_pos.mpr hαd
      positivity
    have hG_sq : (∫⁻ y, ‖rieszGreenND k α (x - y)‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (rieszKernelConst d α R) := by
      have hr2 : (fun y : Rd d => ‖rieszGreenND k α (x - y)‖ₑ ^ (2 : ℝ)) =
          fun y : Rd d => ‖rieszGreenND k α (x - y)‖ₑ ^ (2 : ℕ) := by
        ext y; exact ENNReal.rpow_two _
      rw [hr2]
      calc (∫⁻ y, ‖rieszGreenND k α (x - y)‖ₑ ^ (2 : ℕ) ∂μX) ^ (1 / 2 : ℝ)
          ≤ (ENNReal.ofReal (unitBallVolConst d * ((d : ℝ) / ((d : ℝ) - 2 * α)) *
              (2 * R) ^ ((d : ℝ) - 2 * α))) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow
              (lintegral_eNorm_sq_rieszGreenND_sub_le hd k hα0 hαd hR hX hXsub hx) (by norm_num)
        _ = ENNReal.ofReal ((unitBallVolConst d * ((d : ℝ) / ((d : ℝ) - 2 * α)) *
              (2 * R) ^ ((d : ℝ) - 2 * α)) ^ (1 / 2 : ℝ)) :=
            ENNReal.ofReal_rpow_of_nonneg hconst_nn (by norm_num : (0 : ℝ) ≤ 1 / 2)
        _ = ENNReal.ofReal (rieszKernelConst d α R) := by
            rw [rieszKernelConst, Real.sqrt_eq_rpow]
    have hηu_sq := lintegral_eNorm_sq_mul_le_ND η u
    calc ∫⁻ y, ‖rieszGreenND k α (x - y)‖ₑ * ‖(η : L2R d) y * u y‖ₑ ∂μX
        ≤ (∫⁻ y, ‖rieszGreenND k α (x - y)‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) *
            (∫⁻ y, ‖(η : L2R d) y * u y‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) := h1
      _ ≤ ENNReal.ofReal (rieszKernelConst d α R) *
            (ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u‖) :=
          mul_le_mul' hG_sq hηu_sq
      _ = ENNReal.ofReal (rieszKernelConst d α R * ‖η‖ * ‖u‖) := by
          rw [← ENNReal.ofReal_mul (norm_nonneg η),
            ← ENNReal.ofReal_mul (rieszKernelConst_nonneg d α R), mul_assoc]
  have hint : Integrable
      (fun y : Rd d => rieszGreenND k α (x - y) * ((η : L2R d) y * u y)) μX :=
    ⟨hprod_mble, lt_of_le_of_lt hHolder ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  calc ‖∫ y in X, rieszGreenND k α (x - y) * ((η : L2R d) y * u y)‖
      ≤ ∫ y in X, ‖rieszGreenND k α (x - y) * ((η : L2R d) y * u y)‖ :=
        norm_integral_le_integral_norm _
    _ = (∫⁻ y, ‖rieszGreenND k α (x - y) * ((η : L2R d) y * u y)‖ₑ ∂μX).toReal :=
        integral_norm_eq_lintegral_eNorm hprod_mble
    _ ≤ (ENNReal.ofReal (rieszKernelConst d α R * ‖η‖ * ‖u‖)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hHolder
    _ = rieszKernelConst d α R * ‖η‖ * ‖u‖ :=
        ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (rieszKernelConst_nonneg d α R)
          (norm_nonneg η)) (norm_nonneg u))

theorem aestronglyMeasurable_rieszVolumeRawND {d : ℕ} (k α : ℝ) {X : Set (Rd d)}
    {hX : MeasurableSet X} (η : SupportedL2 X hX) (u : LInfRd d X) :
    AEStronglyMeasurable (rieszVolumeRawND k α η u) ((volume : Measure (Rd d)).restrict X) := by
  set μX : Measure (Rd d) := (volume : Measure (Rd d)).restrict X
  have hG_prod : Measurable (fun p : Rd d × Rd d => rieszGreenND k α (p.1 - p.2)) :=
    (measurable_rieszGreenND k α).comp (measurable_fst.sub measurable_snd)
  have hηu_prod : AEStronglyMeasurable (fun p : Rd d × Rd d => (η : L2R d) p.2 * u p.2)
      (μX.prod μX) :=
    ((Lp.aestronglyMeasurable (η : L2R d)).restrict.mul (Lp.aestronglyMeasurable u)).comp_snd
  have hint_mble : AEStronglyMeasurable
      (fun x : Rd d => ∫ y, rieszGreenND k α (x - y) * ((η : L2R d) y * u y) ∂μX) μX :=
    (hG_prod.aestronglyMeasurable.mul hηu_prod).integral_prod_right'
  exact aestronglyMeasurable_const.mul hint_mble

theorem memLp_rieszVolumeRawND {d : ℕ} (hd : 1 ≤ d) (k : ℝ) {α R : ℝ}
    (hα0 : 0 < α) (hαd : 2 * α < (d : ℝ)) (hR : 0 < R) {X : Set (Rd d)} {hX : MeasurableSet X}
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (η : SupportedL2 X hX) (u : LInfRd d X) :
    MemLp (rieszVolumeRawND k α η u) ∞ ((volume : Measure (Rd d)).restrict X) := by
  have hmeas := aestronglyMeasurable_rieszVolumeRawND k α η u
  have hae : ∀ᵐ x ∂((volume : Measure (Rd d)).restrict X),
      ‖rieszVolumeRawND k α η u x‖ ≤ k ^ 2 * rieszKernelConst d α R * ‖η‖ * ‖u‖ := by
    filter_upwards [ae_restrict_mem hX] with x hx
    unfold rieszVolumeRawND
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k)]
    have hbd := (integrable_rieszGreenND_mul hd k hα0 hαd hR hXsub η u hx).2
    calc k ^ 2 * ‖∫ y in X, rieszGreenND k α (x - y) * ((η : L2R d) y * u y)‖
        ≤ k ^ 2 * (rieszKernelConst d α R * ‖η‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left hbd (sq_nonneg k)
      _ = k ^ 2 * rieszKernelConst d α R * ‖η‖ * ‖u‖ := by ring
  have hle : eLpNorm (rieszVolumeRawND k α η u) ∞ ((volume : Measure (Rd d)).restrict X) ≤
      ENNReal.ofReal (k ^ 2 * rieszKernelConst d α R * ‖η‖ * ‖u‖) := by
    rw [eLpNorm_exponent_top hmeas]
    exact eLpNormEssSup_le_of_ae_bound hae
  exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

/-- Concrete `d`-dim Riesz–Helmholtz volume-integral operator `L^∞(X) →L[ℂ] L^∞(X)`. -/
def rieszVolumeOpND {d : ℕ} (hd : 1 ≤ d) (k : ℝ) {α R : ℝ}
    (hα0 : 0 < α) (hαd : 2 * α < (d : ℝ)) (hR : 0 < R) {X : Set (Rd d)} (hX : MeasurableSet X)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (η : SupportedL2 X hX) :
    LInfRd d X →L[ℂ] LInfRd d X :=
  LinearMap.mkContinuous
    { toFun := fun u => (memLp_rieszVolumeRawND hd k hα0 hαd hR hXsub η u).toLp
        (rieszVolumeRawND k α η u)
      map_add' := fun u₁ u₂ => by
        apply Lp.ext
        filter_upwards [(memLp_rieszVolumeRawND hd k hα0 hαd hR hXsub η (u₁ + u₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_rieszVolumeRawND hd k hα0 hαd hR hXsub η u₁).toLp _)
            ((memLp_rieszVolumeRawND hd k hα0 hαd hR hXsub η u₂).toLp _),
          (memLp_rieszVolumeRawND hd k hα0 hαd hR hXsub η u₁).coeFn_toLp,
          (memLp_rieszVolumeRawND hd k hα0 hαd hR hXsub η u₂).coeFn_toLp,
          ae_restrict_mem hX] with x h1 h2 h3 h4 hx
        rw [h1, h2, Pi.add_apply, h3, h4]
        unfold rieszVolumeRawND
        have hcongr : (fun y : Rd d =>
              rieszGreenND k α (x - y) * ((η : L2R d) y * (u₁ + u₂ : LInfRd d X) y))
            =ᵐ[(volume : Measure (Rd d)).restrict X]
            fun y : Rd d =>
              rieszGreenND k α (x - y) * ((η : L2R d) y * u₁ y) +
              rieszGreenND k α (x - y) * ((η : L2R d) y * u₂ y) := by
          filter_upwards [Lp.coeFn_add u₁ u₂] with y hy
          rw [hy, Pi.add_apply]; ring
        rw [integral_congr_ae hcongr,
          integral_add (integrable_rieszGreenND_mul hd k hα0 hαd hR hXsub η u₁ hx).1
            (integrable_rieszGreenND_mul hd k hα0 hαd hR hXsub η u₂ hx).1, mul_add]
      map_smul' := fun c u => by
        apply Lp.ext
        simp only [RingHom.id_apply]
        filter_upwards [(memLp_rieszVolumeRawND hd k hα0 hαd hR hXsub η (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_rieszVolumeRawND hd k hα0 hαd hR hXsub η u).toLp _),
          (memLp_rieszVolumeRawND hd k hα0 hαd hR hXsub η u).coeFn_toLp] with x h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3]
        unfold rieszVolumeRawND
        have hcongr : (fun y : Rd d =>
              rieszGreenND k α (x - y) * ((η : L2R d) y * (c • u : LInfRd d X) y))
            =ᵐ[(volume : Measure (Rd d)).restrict X]
            fun y : Rd d => c * (rieszGreenND k α (x - y) * ((η : L2R d) y * u y)) := by
          filter_upwards [Lp.coeFn_smul c u] with y hy
          rw [hy, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hcongr, integral_const_mul, smul_eq_mul]; ring }
    (k ^ 2 * rieszKernelConst d α R * ‖η‖)
    fun u => by
      change ‖(memLp_rieszVolumeRawND hd k hα0 hαd hR hXsub η u).toLp
        (rieszVolumeRawND k α η u)‖ ≤ _
      rw [Lp.norm_toLp, eLpNorm_exponent_top (aestronglyMeasurable_rieszVolumeRawND k α η u)]
      have hae : ∀ᵐ x ∂((volume : Measure (Rd d)).restrict X),
          ‖rieszVolumeRawND k α η u x‖ ≤ k ^ 2 * rieszKernelConst d α R * ‖η‖ * ‖u‖ := by
        filter_upwards [ae_restrict_mem hX] with x hx
        unfold rieszVolumeRawND
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k)]
        have hbd := (integrable_rieszGreenND_mul hd k hα0 hαd hR hXsub η u hx).2
        calc k ^ 2 * ‖∫ y in X, rieszGreenND k α (x - y) * ((η : L2R d) y * u y)‖
            ≤ k ^ 2 * (rieszKernelConst d α R * ‖η‖ * ‖u‖) :=
              mul_le_mul_of_nonneg_left hbd (sq_nonneg k)
          _ = k ^ 2 * rieszKernelConst d α R * ‖η‖ * ‖u‖ := by ring
      have hle := eLpNormEssSup_le_of_ae_bound hae
      calc (eLpNormEssSup (rieszVolumeRawND k α η u) ((volume : Measure (Rd d)).restrict X)).toReal
          ≤ (ENNReal.ofReal (k ^ 2 * rieszKernelConst d α R * ‖η‖ * ‖u‖)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
        _ = k ^ 2 * rieszKernelConst d α R * ‖η‖ * ‖u‖ :=
            ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg k)
              (rieszKernelConst_nonneg d α R)) (norm_nonneg η)) (norm_nonneg u))

theorem rieszVolumeOpND_coeFn {d : ℕ} (hd : 1 ≤ d) (k : ℝ) {α R : ℝ}
    (hα0 : 0 < α) (hαd : 2 * α < (d : ℝ)) (hR : 0 < R) {X : Set (Rd d)} (hX : MeasurableSet X)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (η : SupportedL2 X hX) (u : LInfRd d X) :
    (rieszVolumeOpND hd k hα0 hαd hR hX hXsub η u : Rd d → ℂ) =ᵐ[
      (volume : Measure (Rd d)).restrict X] rieszVolumeRawND k α η u := by
  simp only [rieszVolumeOpND, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact (memLp_rieszVolumeRawND hd k hα0 hαd hR hXsub η u).coeFn_toLp

theorem norm_rieszVolumeOpND_le {d : ℕ} (hd : 1 ≤ d) (k : ℝ) {α R : ℝ}
    (hα0 : 0 < α) (hαd : 2 * α < (d : ℝ)) (hR : 0 < R) {X : Set (Rd d)} (hX : MeasurableSet X)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (η : SupportedL2 X hX) :
    ‖rieszVolumeOpND hd k hα0 hαd hR hX hXsub η‖ ≤ k ^ 2 * rieszKernelConst d α R * ‖η‖ :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (mul_nonneg (sq_nonneg k) (rieszKernelConst_nonneg d α R)) (norm_nonneg η)) _

/-- **Concrete `d`-Dim Riesz–Helmholtz Bilinear Volume Propagator (`d ≥ 1`, `0 < α < d / 2`):**
`SupportedL2 X hX →L[ℂ] LInfRd d X →L[ℂ] LInfRd d X` with norm `≤ k² * rieszKernelConst d α R`. -/
def rieszVolumeBilinND {d : ℕ} (hd : 1 ≤ d) (k : ℝ) {α R : ℝ}
    (hα0 : 0 < α) (hαd : 2 * α < (d : ℝ)) (hR : 0 < R) {X : Set (Rd d)} (hX : MeasurableSet X)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) :
    SupportedL2 X hX →L[ℂ] LInfRd d X →L[ℂ] LInfRd d X :=
  LinearMap.mkContinuous
    { toFun := rieszVolumeOpND hd k hα0 hαd hR hX hXsub
      map_add' := fun η₁ η₂ => by
        ext1 u
        apply Lp.ext
        rw [add_apply]
        filter_upwards [rieszVolumeOpND_coeFn hd k hα0 hαd hR hX hXsub (η₁ + η₂) u,
          Lp.coeFn_add (rieszVolumeOpND hd k hα0 hαd hR hX hXsub η₁ u)
            (rieszVolumeOpND hd k hα0 hαd hR hX hXsub η₂ u),
          rieszVolumeOpND_coeFn hd k hα0 hαd hR hX hXsub η₁ u,
          rieszVolumeOpND_coeFn hd k hα0 hαd hR hX hXsub η₂ u,
          ae_restrict_mem hX] with x h1 h2 h3 h4 hx
        rw [h1, h2, Pi.add_apply, h3, h4]
        unfold rieszVolumeRawND
        have hcongr : (fun y : Rd d =>
              rieszGreenND k α (x - y) * (((η₁ + η₂ : SupportedL2 X hX) : L2R d) y * u y))
            =ᵐ[(volume : Measure (Rd d)).restrict X]
            fun y : Rd d =>
              rieszGreenND k α (x - y) * ((η₁ : L2R d) y * u y) +
              rieszGreenND k α (x - y) * ((η₂ : L2R d) y * u y) := by
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (η₁ : L2R d) (η₂ : L2R d))] with y hy
          change rieszGreenND k α (x - y) * (((η₁ : L2R d) + (η₂ : L2R d)) y * u y) = _
          rw [hy, Pi.add_apply]; ring
        rw [integral_congr_ae hcongr,
          integral_add (integrable_rieszGreenND_mul hd k hα0 hαd hR hXsub η₁ u hx).1
            (integrable_rieszGreenND_mul hd k hα0 hαd hR hXsub η₂ u hx).1, mul_add]
      map_smul' := fun c η => by
        ext1 u
        apply Lp.ext
        simp only [RingHom.id_apply, smul_apply]
        filter_upwards [rieszVolumeOpND_coeFn hd k hα0 hαd hR hX hXsub (c • η) u,
          Lp.coeFn_smul c (rieszVolumeOpND hd k hα0 hαd hR hX hXsub η u),
          rieszVolumeOpND_coeFn hd k hα0 hαd hR hX hXsub η u] with x h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3]
        unfold rieszVolumeRawND
        have hcongr : (fun y : Rd d =>
              rieszGreenND k α (x - y) * (((c • η : SupportedL2 X hX) : L2R d) y * u y))
            =ᵐ[(volume : Measure (Rd d)).restrict X]
            fun y : Rd d => c * (rieszGreenND k α (x - y) * ((η : L2R d) y * u y)) := by
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c (η : L2R d))] with y hy
          change rieszGreenND k α (x - y) * ((c • (η : L2R d)) y * u y) = _
          rw [hy, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hcongr, integral_const_mul, smul_eq_mul]; ring }
    (k ^ 2 * rieszKernelConst d α R)
    fun η => norm_rieszVolumeOpND_le hd k hα0 hαd hR hX hXsub η

theorem norm_rieszVolumeBilinND_le {d : ℕ} (hd : 1 ≤ d) (k : ℝ) {α R : ℝ}
    (hα0 : 0 < α) (hαd : 2 * α < (d : ℝ)) (hR : 0 < R) {X : Set (Rd d)} (hX : MeasurableSet X)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) :
    ‖rieszVolumeBilinND hd k hα0 hαd hR hX hXsub‖ ≤ k ^ 2 * rieszKernelConst d α R :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (sq_nonneg k) (rieszKernelConst_nonneg d α R)) _

/-- Pointwise incident plane wave `x ↦ exp(i k ⟨x, θ⟩)` on `ℝᵈ`. -/
def planeWaveFunND {d : ℕ} (k : ℝ) (θ x : Rd d) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (⟪x, θ⟫ : ℂ))

theorem norm_planeWaveFunND {d : ℕ} (k : ℝ) (θ x : Rd d) : ‖planeWaveFunND k θ x‖ = 1 := by
  unfold planeWaveFunND
  have harg : Complex.I * (k : ℂ) * (⟪x, θ⟫ : ℂ) = ((k * ⟪x, θ⟫ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

theorem continuous_planeWaveFunND {d : ℕ} (k : ℝ) (θ : Rd d) : Continuous (planeWaveFunND k θ) := by
  unfold planeWaveFunND
  exact Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))

theorem memLp_planeWaveFunND {d : ℕ} (k : ℝ) (θ : Rd d) (X : Set (Rd d)) :
    MemLp (planeWaveFunND k θ) ∞ ((volume : Measure (Rd d)).restrict X) := by
  have hmeas : AEStronglyMeasurable (planeWaveFunND k θ) ((volume : Measure (Rd d)).restrict X) :=
    (continuous_planeWaveFunND k θ).aestronglyMeasurable
  rw [MemLp, eLpNorm_exponent_top hmeas]
  refine lt_of_le_of_lt (eLpNormEssSup_le_of_ae_bound (C := 1)
    (Eventually.of_forall fun x => (norm_planeWaveFunND k θ x).le)) ENNReal.ofReal_lt_top

/-- Incident `d`-dim plane wave `u₀(x) = exp(i k ⟨x, θ⟩)` in `L^∞(X)` with `‖u₀‖_∞ ≤ 1`. -/
def incidentPlaneWaveND {d : ℕ} (k : ℝ) (θ : Rd d) (X : Set (Rd d)) : LInfRd d X :=
  (memLp_planeWaveFunND k θ X).toLp (planeWaveFunND k θ)

theorem norm_incidentPlaneWaveND_le_one {d : ℕ} (k : ℝ) (θ : Rd d) (X : Set (Rd d)) :
    ‖incidentPlaneWaveND k θ X‖ ≤ 1 := by
  rw [incidentPlaneWaveND, Lp.norm_toLp,
    eLpNorm_exponent_top (continuous_planeWaveFunND k θ).aestronglyMeasurable]
  have hle := eLpNormEssSup_le_of_ae_bound (μ := (volume : Measure (Rd d)).restrict X) (C := 1)
    (Eventually.of_forall fun x => (norm_planeWaveFunND k θ x).le)
  calc (eLpNormEssSup (planeWaveFunND k θ) ((volume : Measure (Rd d)).restrict X)).toReal
      ≤ (ENNReal.ofReal 1).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = 1 := by simp

/-- Demodulated `d`-dim scattered source density `1_X(x) η(x) u(x) exp(-i k ⟨x, θ⟩)` on `ℝᵈ`. -/
def scatteredSourceFunND {d : ℕ} (k : ℝ) (θ : Rd d) {X : Set (Rd d)} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfRd d X) : Rd d → ℂ :=
  X.indicator fun x => (η : L2R d) x * u x * planeWaveFunND (-k) θ x

/-- **Exact `d`-Dim Nonlinear Far-Field Scattering Amplitude Identity:**
`𝓕 (scatteredSourceFunND k θ η u) ((k / (2π)) • (ω - θ)) = ∫_X e^{-i k ⟨x, ω⟩} η(x) u(x) dx`. -/
theorem rieszNonlinearFarField_eq_fourier_ND {d : ℕ} (k : ℝ) (θ ω : Rd d) {X : Set (Rd d)}
    {hX : MeasurableSet X} (η : SupportedL2 X hX) (u : LInfRd d X) :
    𝓕 (scatteredSourceFunND k θ η u) ((k / (2 * Real.pi)) • (ω - θ)) =
      ∫ x in X, Complex.exp (-(Complex.I * (k : ℂ) * (⟪x, ω⟫ : ℂ))) *
        ((η : L2R d) x * u x) := by
  rw [Real.fourier_eq, ← integral_indicator hX]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ X
  · simp only [scatteredSourceFunND, Set.indicator_of_mem hx, planeWaveFunND,
      Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, real_inner_smul_right]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hexp1 : Complex.exp (↑(2 * Real.pi * -((k / (2 * Real.pi)) * ⟪x, ω - θ⟫)) * Complex.I) =
        Complex.exp (-(Complex.I * (k : ℂ) * (⟪x, ω - θ⟫ : ℂ))) := by
      congr 1; push_cast; field_simp [hpi]
    rw [hexp1, ← mul_assoc, mul_comm (Complex.exp _) ((η : L2R d) x * u x), mul_assoc,
      ← Complex.exp_add, mul_comm ((η : L2R d) x * u x)]
    congr 2
    rw [inner_sub_right]
    push_cast
    ring
  · simp [scatteredSourceFunND, Set.indicator_of_notMem hx]

theorem eLpNorm_scatteredSourceFunND_le {d : ℕ} (k : ℝ) (θ : Rd d) {X : Set (Rd d)}
    {hX : MeasurableSet X} (η : SupportedL2 X hX) (u : LInfRd d X) :
    eLpNorm (scatteredSourceFunND k θ η u) 2 volume ≤
      ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u‖ := by
  unfold scatteredSourceFunND
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hX.nullMeasurableSet]
  have hmeas_dem : AEStronglyMeasurable
      (fun x : Rd d => (η : L2R d) x * u x * planeWaveFunND (-k) θ x)
      ((volume : Measure (Rd d)).restrict X) :=
    ((Lp.aestronglyMeasurable (η : L2R d)).restrict.mul (Lp.aestronglyMeasurable u)).mul
      (continuous_planeWaveFunND (-k) θ).aestronglyMeasurable
  have hmeas_mul : AEStronglyMeasurable (fun x : Rd d => u x * (η : L2R d) x)
      ((volume : Measure (Rd d)).restrict X) :=
    (Lp.aestronglyMeasurable u).mul (Lp.aestronglyMeasurable (η : L2R d)).restrict
  have heq : eLpNorm (fun x : Rd d => (η : L2R d) x * u x * planeWaveFunND (-k) θ x) 2
        ((volume : Measure (Rd d)).restrict X) =
      eLpNorm (fun x : Rd d => u x * (η : L2R d) x) 2 ((volume : Measure (Rd d)).restrict X) := by
    refine eLpNorm_congr_eNorm_ae hmeas_dem hmeas_mul (Eventually.of_forall fun x => ?_)
    rw [← ofReal_norm, ← ofReal_norm, norm_mul, norm_planeWaveFunND, mul_one,
      mul_comm ((η : L2R d) x)]
  rw [heq]
  have htop := eLpNorm_le_eLpNorm_top_mul_eLpNorm (g := ((η : L2R d) : Rd d → ℂ)) 2
    (fun a b : ℂ => a * b) 1 continuous_mul (Lp.aestronglyMeasurable u)
    (Eventually.of_forall fun y => by simp)
  rw [ENNReal.coe_one, one_mul] at htop
  have hη_res : eLpNorm ((η : L2R d) : Rd d → ℂ) 2 ((volume : Measure (Rd d)).restrict X) ≤
      eLpNorm ((η : L2R d) : Rd d → ℂ) 2 volume :=
    eLpNorm_mono_measure _ Measure.restrict_le_self
  have hu_eq : eLpNorm (u : Rd d → ℂ) ∞ ((volume : Measure (Rd d)).restrict X) =
      ENNReal.ofReal ‖u‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp u).eLpNorm_ne_top]
  have hη_eq : eLpNorm ((η : L2R d) : Rd d → ℂ) 2 volume = ENNReal.ofReal ‖η‖ := by
    change eLpNorm ((η : L2R d) : Rd d → ℂ) 2 volume = ENNReal.ofReal ‖(η : L2R d)‖
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp (η : L2R d)).eLpNorm_ne_top]
  calc eLpNorm (fun x : Rd d => u x * (η : L2R d) x) 2 ((volume : Measure (Rd d)).restrict X)
      ≤ eLpNorm (u : Rd d → ℂ) ∞ ((volume : Measure (Rd d)).restrict X) *
          eLpNorm ((η : L2R d) : Rd d → ℂ) 2 ((volume : Measure (Rd d)).restrict X) := htop
    _ ≤ eLpNorm (u : Rd d → ℂ) ∞ ((volume : Measure (Rd d)).restrict X) *
          eLpNorm ((η : L2R d) : Rd d → ℂ) 2 volume := by gcongr
    _ = ENNReal.ofReal ‖u‖ * ENNReal.ofReal ‖η‖ := by rw [hu_eq, hη_eq]
    _ = ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u‖ := mul_comm _ _

theorem memLp_scatteredSourceFunND {d : ℕ} (k : ℝ) (θ : Rd d) {X : Set (Rd d)}
    {hX : MeasurableSet X} (η : SupportedL2 X hX) (u : LInfRd d X) :
    MemLp (scatteredSourceFunND k θ η u) 2 volume :=
  lt_of_le_of_lt (eLpNorm_scatteredSourceFunND_le k θ η u)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

/-- Demodulated scattered source operator `L^∞(X) →L[ℂ] L²(ℝᵈ)` for a fixed contrast `η`. -/
def scatteredSourceOpND {d : ℕ} (k : ℝ) (θ : Rd d) {X : Set (Rd d)} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) : LInfRd d X →L[ℂ] L2R d :=
  LinearMap.mkContinuous
    { toFun := fun u => (memLp_scatteredSourceFunND k θ η u).toLp (scatteredSourceFunND k θ η u)
      map_add' := fun u₁ u₂ => by
        apply Lp.ext
        have hae : ∀ᵐ x ∂volume, x ∈ X → ((u₁ + u₂ : LInfRd d X) : Rd d → ℂ) x = u₁ x + u₂ x :=
          (ae_restrict_iff' hX).mp (Lp.coeFn_add u₁ u₂)
        filter_upwards [(memLp_scatteredSourceFunND k θ η (u₁ + u₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_scatteredSourceFunND k θ η u₁).toLp _)
            ((memLp_scatteredSourceFunND k θ η u₂).toLp _),
          (memLp_scatteredSourceFunND k θ η u₁).coeFn_toLp,
          (memLp_scatteredSourceFunND k θ η u₂).coeFn_toLp, hae] with x h1 h2 h3 h4 hpt
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hx : x ∈ X
        · simp only [scatteredSourceFunND, Set.indicator_of_mem hx, hpt hx]; ring
        · simp [scatteredSourceFunND, hx]
      map_smul' := fun c u => by
        apply Lp.ext
        have hae : ∀ᵐ x ∂volume, x ∈ X → ((c • u : LInfRd d X) : Rd d → ℂ) x = c * u x := by
          filter_upwards [(ae_restrict_iff' hX).mp (Lp.coeFn_smul c u)] with x hx hmem
          simpa [Pi.smul_apply, smul_eq_mul] using hx hmem
        simp only [RingHom.id_apply]
        filter_upwards [(memLp_scatteredSourceFunND k θ η (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_scatteredSourceFunND k θ η u).toLp _),
          (memLp_scatteredSourceFunND k θ η u).coeFn_toLp, hae] with x h1 h2 h3 hpt
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
        by_cases hx : x ∈ X
        · simp only [scatteredSourceFunND, Set.indicator_of_mem hx, hpt hx]; ring
        · simp [scatteredSourceFunND, hx] }
    ‖η‖
    fun u => by
      change ‖(memLp_scatteredSourceFunND k θ η u).toLp (scatteredSourceFunND k θ η u)‖ ≤
        ‖η‖ * ‖u‖
      rw [Lp.norm_toLp]
      calc (eLpNorm (scatteredSourceFunND k θ η u) 2 volume).toReal
          ≤ (ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u‖).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
              (eLpNorm_scatteredSourceFunND_le k θ η u)
        _ = ‖η‖ * ‖u‖ := by
            rw [← ENNReal.ofReal_mul (norm_nonneg η),
              ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg η) (norm_nonneg u))]

theorem scatteredSourceOpND_incidentPlaneWave {d : ℕ} (k : ℝ) (θ : Rd d) {X : Set (Rd d)}
    {hX : MeasurableSet X} (η : SupportedL2 X hX) :
    scatteredSourceOpND k θ η (incidentPlaneWaveND k θ X) = (η : L2R d) := by
  apply Lp.ext
  have hu : ∀ᵐ x ∂volume, x ∈ X → (incidentPlaneWaveND k θ X : Rd d → ℂ) x = planeWaveFunND k θ x :=
    (ae_restrict_iff' hX).mp (memLp_planeWaveFunND k θ X).coeFn_toLp
  have hsp : spatialProj X hX (η : L2R d) = (η : L2R d) := (mem_supportedL2_iff X hX _).mp η.2
  filter_upwards [(memLp_scatteredSourceFunND k θ η (incidentPlaneWaveND k θ X)).coeFn_toLp,
    spatialProj_coeFn X hX (η : L2R d), hu] with x h1 h2 h3
  change ((memLp_scatteredSourceFunND k θ η (incidentPlaneWaveND k θ X)).toLp
    (scatteredSourceFunND k θ η (incidentPlaneWaveND k θ X))) x = (η : L2R d) x
  rw [h1]
  have hηx : X.indicator (η : L2R d) x = (η : L2R d) x := by rw [← h2, hsp]
  by_cases hx : x ∈ X
  · rw [scatteredSourceFunND, Set.indicator_of_mem hx, h3 hx]
    have hcancel : planeWaveFunND k θ x * planeWaveFunND (-k) θ x = 1 := by
      unfold planeWaveFunND
      rw [← Complex.exp_add]
      have h0 : Complex.I * (k : ℂ) * (⟪x, θ⟫ : ℂ) +
          Complex.I * ((-k : ℝ) : ℂ) * (⟪x, θ⟫ : ℂ) = 0 := by push_cast; ring
      rw [h0, Complex.exp_zero]
    calc (η : L2R d) x * planeWaveFunND k θ x * planeWaveFunND (-k) θ x
        = (η : L2R d) x * (planeWaveFunND k θ x * planeWaveFunND (-k) θ x) := by ring
      _ = (η : L2R d) x := by rw [hcancel, mul_one]
  · rw [scatteredSourceFunND, Set.indicator_of_notMem hx]
    rw [Set.indicator_of_notMem hx] at hηx
    exact hηx

/-- Bilinear `d`-dim frequency-masked measurement operator `M(η)(u) = P_{Yᶜ} (1_X η u e^{-ik⟨·,θ⟩})`
with `‖M‖ ≤ 1` and exact first-Born linearization `M(η)(u₀) = P_{Yᶜ} η`. -/
def rieszMaskedMeasBilinND {d : ℕ} (k : ℝ) (θ : Rd d) {X Y : Set (Rd d)}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) :
    SupportedL2 X hX →L[ℂ] LInfRd d X →L[ℂ] L2R d :=
  LinearMap.mkContinuous
    { toFun := fun η => (spectralProj Yᶜ hY.compl).comp (scatteredSourceOpND k θ η)
      map_add' := fun η₁ η₂ => by
        ext1 u
        rw [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, ← map_add]
        congr 1
        apply Lp.ext
        filter_upwards [(memLp_scatteredSourceFunND k θ (η₁ + η₂) u).coeFn_toLp,
          Lp.coeFn_add ((memLp_scatteredSourceFunND k θ η₁ u).toLp _)
            ((memLp_scatteredSourceFunND k θ η₂ u).toLp _),
          (memLp_scatteredSourceFunND k θ η₁ u).coeFn_toLp,
          (memLp_scatteredSourceFunND k θ η₂ u).coeFn_toLp,
          Lp.coeFn_add (η₁ : L2R d) (η₂ : L2R d)] with x h1 h2 h3 h4 h5
        change ((memLp_scatteredSourceFunND k θ (η₁ + η₂) u).toLp _) x =
          (((memLp_scatteredSourceFunND k θ η₁ u).toLp _) +
            ((memLp_scatteredSourceFunND k θ η₂ u).toLp _)) x
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hx : x ∈ X
        · simp only [scatteredSourceFunND, Set.indicator_of_mem hx]
          change ((η₁ : L2R d) + (η₂ : L2R d)) x * u x * planeWaveFunND (-k) θ x = _
          rw [h5, Pi.add_apply]; ring
        · simp [scatteredSourceFunND, hx]
      map_smul' := fun c η => by
        ext1 u
        rw [RingHom.id_apply, ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.comp_apply, ← map_smul]
        congr 1
        apply Lp.ext
        filter_upwards [(memLp_scatteredSourceFunND k θ (c • η) u).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_scatteredSourceFunND k θ η u).toLp _),
          (memLp_scatteredSourceFunND k θ η u).coeFn_toLp,
          Lp.coeFn_smul c (η : L2R d)] with x h1 h2 h3 h4
        change ((memLp_scatteredSourceFunND k θ (c • η) u).toLp _) x =
          (c • ((memLp_scatteredSourceFunND k θ η u).toLp _)) x
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
        by_cases hx : x ∈ X
        · simp only [scatteredSourceFunND, Set.indicator_of_mem hx]
          change (c • (η : L2R d)) x * u x * planeWaveFunND (-k) θ x = _
          rw [h4, Pi.smul_apply, smul_eq_mul]; ring
        · simp [scatteredSourceFunND, hx] }
    1
    fun η => by
      rw [one_mul]
      calc ‖(spectralProj Yᶜ hY.compl).comp (scatteredSourceOpND k θ η)‖
          ≤ ‖spectralProj Yᶜ hY.compl‖ * ‖scatteredSourceOpND k θ η‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * ‖η‖ := mul_le_mul (norm_spectralProj_le_one Yᶜ hY.compl)
            (LinearMap.mkContinuous_norm_le _ (norm_nonneg η) _) (norm_nonneg _) zero_le_one
        _ = ‖η‖ := one_mul _

theorem norm_rieszMaskedMeasBilinND_le_one {d : ℕ} (k : ℝ) (θ : Rd d) {X Y : Set (Rd d)}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) :
    ‖rieszMaskedMeasBilinND k θ hX hY‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem rieszMaskedMeasBilinND_incidentPlaneWave {d : ℕ} (k : ℝ) (θ : Rd d) {X Y : Set (Rd d)}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) (η : SupportedL2 X hX) :
    rieszMaskedMeasBilinND k θ hX hY η (incidentPlaneWaveND k θ X) =
      spectralProj Yᶜ hY.compl (η : L2R d) := by
  change spectralProj Yᶜ hY.compl (scatteredSourceOpND k θ η (incidentPlaneWaveND k θ X)) = _
  rw [scatteredSourceOpND_incidentPlaneWave]

/-- Multi-angle `d`-dim Riesz–Helmholtz volume operator on `ι → LInfRd d X`. -/
def multiAngleVolumeOpND {d : ℕ} {ι : Type*} [Fintype ι] (hd : 1 ≤ d) (k : ι → ℝ) {α R : ℝ}
    (hα0 : 0 < α) (hαd : 2 * α < (d : ℝ)) (hR : 0 < R) {X : Set (Rd d)} (hX : MeasurableSet X)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (η : SupportedL2 X hX) :
    (ι → LInfRd d X) →L[ℂ] (ι → LInfRd d X) :=
  ContinuousLinearMap.pi fun j =>
    (rieszVolumeBilinND hd (k j) hα0 hαd hR hX hXsub η).comp (ContinuousLinearMap.proj j)

/-- Multi-angle `d`-dim bilinear volume propagator (`‖·‖ ≤ maxWavenumber k ^ 2 * C_{d, α, R}`). -/
def multiAngleVolumeBilinND {d : ℕ} {ι : Type*} [Fintype ι] (hd : 1 ≤ d) (k : ι → ℝ) {α R : ℝ}
    (hα0 : 0 < α) (hαd : 2 * α < (d : ℝ)) (hR : 0 < R) {X : Set (Rd d)} (hX : MeasurableSet X)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) :
    SupportedL2 X hX →L[ℂ] (ι → LInfRd d X) →L[ℂ] (ι → LInfRd d X) :=
  LinearMap.mkContinuous
    { toFun := multiAngleVolumeOpND hd k hα0 hαd hR hX hXsub
      map_add' := fun η₁ η₂ => by
        ext1 u
        ext1 j
        simp only [multiAngleVolumeOpND, ContinuousLinearMap.pi_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, map_add, add_apply,
          Pi.add_apply]
      map_smul' := fun c η => by
        ext1 u
        ext1 j
        simp only [multiAngleVolumeOpND, ContinuousLinearMap.pi_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, map_smul, smul_apply,
          Pi.smul_apply, RingHom.id_apply] }
    (maxWavenumber k ^ 2 * rieszKernelConst d α R)
    fun η => by
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (mul_nonneg (sq_nonneg _) (rieszKernelConst_nonneg d α R)) (norm_nonneg η))
        fun u => ?_
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
        (rieszKernelConst_nonneg d α R)) (norm_nonneg η)) (norm_nonneg u))]
      intro j
      change ‖rieszVolumeBilinND hd (k j) hα0 hαd hR hX hXsub η (u j)‖ ≤ _
      have hkj : (k j) ^ 2 ≤ maxWavenumber k ^ 2 := by
        rw [← sq_abs (k j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_maxWavenumber k j) 2
      calc ‖rieszVolumeBilinND hd (k j) hα0 hαd hR hX hXsub η (u j)‖
          ≤ ‖rieszVolumeBilinND hd (k j) hα0 hαd hR hX hXsub η‖ * ‖u j‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖rieszVolumeBilinND hd (k j) hα0 hαd hR hX hXsub‖ * ‖η‖) * ‖u‖ :=
            mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (norm_le_pi_norm u j)
              (norm_nonneg _)
              (mul_nonneg (norm_nonneg (rieszVolumeBilinND hd (k j) hα0 hαd hR hX hXsub))
                (norm_nonneg η))
        _ ≤ ((k j) ^ 2 * rieszKernelConst d α R * ‖η‖) * ‖u‖ := by
            gcongr; exact norm_rieszVolumeBilinND_le hd (k j) hα0 hαd hR hX hXsub
        _ ≤ maxWavenumber k ^ 2 * rieszKernelConst d α R * ‖η‖ * ‖u‖ := by
            have hC : 0 ≤ rieszKernelConst d α R := rieszKernelConst_nonneg d α R
            gcongr

theorem norm_multiAngleVolumeBilinND_le {d : ℕ} {ι : Type*} [Fintype ι] (hd : 1 ≤ d) (k : ι → ℝ)
    {α R : ℝ} (hα0 : 0 < α) (hαd : 2 * α < (d : ℝ)) (hR : 0 < R) {X : Set (Rd d)}
    (hX : MeasurableSet X) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) :
    ‖multiAngleVolumeBilinND hd k hα0 hαd hR hX hXsub‖ ≤
      maxWavenumber k ^ 2 * rieszKernelConst d α R :=
  LinearMap.mkContinuous_norm_le _
    (mul_nonneg (sq_nonneg _) (rieszKernelConst_nonneg d α R)) _

/-- Multi-angle `d`-dim masked measurement operator with norm `≤ 1`. -/
def multiAngleMeasBilinND {d : ℕ} {ι : Type*} [Fintype ι] (k : ι → ℝ) (θ : ι → Rd d)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d))
    (hY : ∀ j, MeasurableSet (Y j)) :
    SupportedL2 X hX →L[ℂ] (ι → LInfRd d X) →L[ℂ] (ι → L2R d) :=
  LinearMap.mkContinuous
    { toFun := fun η => ContinuousLinearMap.pi fun j =>
        (rieszMaskedMeasBilinND (k j) (θ j) hX (hY j) η).comp (ContinuousLinearMap.proj j)
      map_add' := fun η₁ η₂ => by
        ext1 u
        ext1 j
        simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply, map_add, add_apply, Pi.add_apply]
      map_smul' := fun c η => by
        ext1 u
        ext1 j
        simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply, map_smul, smul_apply, Pi.smul_apply, RingHom.id_apply] }
    1
    fun η => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg η) fun u => ?_
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg η) (norm_nonneg u))]
      intro j
      change ‖rieszMaskedMeasBilinND (k j) (θ j) hX (hY j) η (u j)‖ ≤ _
      calc ‖rieszMaskedMeasBilinND (k j) (θ j) hX (hY j) η (u j)‖
          ≤ ‖rieszMaskedMeasBilinND (k j) (θ j) hX (hY j) η‖ * ‖u j‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖rieszMaskedMeasBilinND (k j) (θ j) hX (hY j)‖ * ‖η‖) * ‖u‖ :=
            mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (norm_le_pi_norm u j)
              (norm_nonneg _)
              (mul_nonneg (norm_nonneg (rieszMaskedMeasBilinND (k j) (θ j) hX (hY j)))
                (norm_nonneg η))
        _ ≤ (1 * ‖η‖) * ‖u‖ := by
            gcongr; exact norm_rieszMaskedMeasBilinND_le_one (k j) (θ j) hX (hY j)
        _ = ‖η‖ * ‖u‖ := by rw [one_mul]

theorem norm_multiAngleMeasBilinND_le_one {d : ℕ} {ι : Type*} [Fintype ι] (k : ι → ℝ)
    (θ : ι → Rd d) {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d))
    (hY : ∀ j, MeasurableSet (Y j)) :
    ‖multiAngleMeasBilinND k θ hX Y hY‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Multi-angle `d`-dim incident plane-wave family with norm `≤ 1`. -/
def multiAngleIncidentWaveND {d : ℕ} {ι : Type*} [Fintype ι] (k : ι → ℝ) (θ : ι → Rd d)
    (X : Set (Rd d)) : ι → LInfRd d X :=
  fun j => incidentPlaneWaveND (k j) (θ j) X

theorem norm_multiAngleIncidentWaveND_le_one {d : ℕ} {ι : Type*} [Fintype ι] (k : ι → ℝ)
    (θ : ι → Rd d) (X : Set (Rd d)) :
    ‖multiAngleIncidentWaveND k θ X‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun j => norm_incidentPlaneWaveND_le_one (k j) (θ j) X

/-- **Concrete Multi-Angle `d`-Dim Riesz–Helmholtz Lippmann–Schwinger System (`∀ d ≥ 1`):** -/
def multiAngleRieszNDSystem {d : ℕ} {ι : Type*} [Fintype ι] (hd : 1 ≤ d) (k : ι → ℝ)
    (θ : ι → Rd d) {α R : ℝ} (hα0 : 0 < α) (hαd : 2 * α < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) :
    LippmannSchwingerSystem ℂ (SupportedL2 X hX) (ι → LInfRd d X) (ι → L2R d) where
  G := multiAngleVolumeBilinND hd k hα0 hαd hR hX hXsub
  M := multiAngleMeasBilinND k θ hX Y hY
  u₀ := multiAngleIncidentWaveND k θ X

theorem multiAngleRieszNDSystem_firstBorn {d : ℕ} {ι : Type*} [Fintype ι] (hd : 1 ≤ d) (k : ι → ℝ)
    (θ : ι → Rd d) {α R : ℝ} (hα0 : 0 < α) (hαd : 2 * α < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (η : SupportedL2 X hX) :
    (multiAngleRieszNDSystem hd k θ hα0 hαd hR hX Y hY hXsub).firstBorn η =
      fun j => spectralProj (Y j)ᶜ (hY j).compl (η : L2R d) := by
  funext j
  change rieszMaskedMeasBilinND (k j) (θ j) hX (hY j) η (incidentPlaneWaveND (k j) (θ j) X) = _
  exact rieszMaskedMeasBilinND_incidentPlaneWave (k j) (θ j) hX (hY j) η

/-- Closed-form fused multi-angle Papoulis–Gerchberg left inverse in arbitrary dimension `d`. -/
def multiAnglePapoulisGerchbergCLMND {d : ℕ} {ι : Type*} [Fintype ι] {X : Set (Rd d)}
    (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1) :
    (ι → L2R d) →L[ℂ] SupportedL2 X hX :=
  (papoulisGerchbergCLM X (jointMask Y) hX (measurableSet_jointMask Y hY) hT).comp
    (spectralFusionCLM Y hY)

/-- Finite `M`-term truncated multi-angle fused Papoulis–Gerchberg preconditioner in `ℝᵈ`. -/
def multiAnglePapoulisGerchbergTruncCLMND {d : ℕ} {ι : Type*} [Fintype ι] {X : Set (Rd d)}
    (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j)) (M : ℕ) :
    (ι → L2R d) →L[ℂ] SupportedL2 X hX :=
  (papoulisGerchbergTruncCLM X (jointMask Y) hX (measurableSet_jointMask Y hY) M).comp
    (spectralFusionCLM Y hY)

theorem multiAnglePapoulisGerchbergCLMND_leftInverse {d : ℕ} {ι : Type*} [Fintype ι] (hd : 1 ≤ d)
    (k : ι → ℝ) (θ : ι → Rd d) {α R : ℝ} (hα0 : 0 < α) (hαd : 2 * α < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    (η : SupportedL2 X hX) :
    multiAnglePapoulisGerchbergCLMND hX Y hY hT
      ((multiAngleRieszNDSystem hd k θ hα0 hαd hR hX Y hY hXsub).firstBorn η) = η := by
  rw [multiAnglePapoulisGerchbergCLMND, ContinuousLinearMap.comp_apply,
    multiAngleRieszNDSystem_firstBorn, spectralFusionCLM_apply_masked]
  exact papoulisGerchbergCLM_leftInverse X (jointMask Y) hX (measurableSet_jointMask Y hY) hT η

theorem norm_multiAnglePapoulisGerchbergCLMND_le {d : ℕ} {ι : Type*} [Fintype ι] {X : Set (Rd d)}
    (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j)) {α : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α)
    (hα : α < 1) :
    ‖multiAnglePapoulisGerchbergCLMND hX Y hY (hnorm.trans_lt hα)‖ ≤
      Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹ := by
  have h1m : 0 < 1 - α := sub_pos.mpr hα
  calc ‖multiAnglePapoulisGerchbergCLMND hX Y hY (hnorm.trans_lt hα)‖
      ≤ ‖papoulisGerchbergCLM X (jointMask Y) hX (measurableSet_jointMask Y hY)
            (hnorm.trans_lt hα)‖ * ‖spectralFusionCLM Y hY‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1 - α)⁻¹ * Real.sqrt (Fintype.card ι : ℝ) :=
        mul_le_mul (norm_papoulisGerchbergCLM_le X (jointMask Y) hX (measurableSet_jointMask Y hY)
          hnorm hα) (norm_spectralFusionCLM_le Y hY) (norm_nonneg _) (inv_nonneg.mpr h1m.le)
    _ = Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹ := mul_comm _ _

theorem norm_multiAnglePapoulisGerchbergTruncCLMND_le {d : ℕ} {ι : Type*} [Fintype ι]
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    {α : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α)
    (hα : α < 1) (M : ℕ) :
    ‖multiAnglePapoulisGerchbergTruncCLMND hX Y hY M‖ ≤
      Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹ := by
  have h1m : 0 < 1 - α := sub_pos.mpr hα
  calc ‖multiAnglePapoulisGerchbergTruncCLMND hX Y hY M‖
      ≤ ‖papoulisGerchbergTruncCLM X (jointMask Y) hX (measurableSet_jointMask Y hY) M‖ *
          ‖spectralFusionCLM Y hY‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1 - α)⁻¹ * Real.sqrt (Fintype.card ι : ℝ) :=
        mul_le_mul (norm_papoulisGerchbergTruncCLM_le X (jointMask Y) hX
          (measurableSet_jointMask Y hY) hnorm hα M)
          (norm_spectralFusionCLM_le Y hY) (norm_nonneg _) (inv_nonneg.mpr h1m.le)
    _ = Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹ := mul_comm _ _

theorem norm_multiAnglePapoulisGerchbergCLMND_sub_trunc_le {d : ℕ} {ι : Type*} [Fintype ι]
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    {α : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α)
    (hα : α < 1) (M : ℕ) :
    ‖multiAnglePapoulisGerchbergTruncCLMND hX Y hY M -
        multiAnglePapoulisGerchbergCLMND hX Y hY (hnorm.trans_lt hα)‖ ≤
      (Real.sqrt (Fintype.card ι : ℝ) / (1 - α)) * α ^ M := by
  let D := (papoulisGerchbergCLM X (jointMask Y) hX (measurableSet_jointMask Y hY)
      (hnorm.trans_lt hα) -
    papoulisGerchbergTruncCLM X (jointMask Y) hX (measurableSet_jointMask Y hY) M).comp
    (spectralFusionCLM Y hY)
  have hle : ‖multiAnglePapoulisGerchbergTruncCLMND hX Y hY M -
      multiAnglePapoulisGerchbergCLMND hX Y hY (hnorm.trans_lt hα)‖ ≤ ‖D‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg D) fun ϕ => by
      have hpt : (multiAnglePapoulisGerchbergTruncCLMND hX Y hY M -
          multiAnglePapoulisGerchbergCLMND hX Y hY (hnorm.trans_lt hα)) ϕ = -(D ϕ) := by
        simp only [D, sub_apply, ContinuousLinearMap.comp_apply,
          multiAnglePapoulisGerchbergTruncCLMND, multiAnglePapoulisGerchbergCLMND, neg_sub]
      rw [hpt, norm_neg]
      exact D.le_opNorm ϕ
  have hα_nn : 0 ≤ α := (norm_nonneg _).trans hnorm
  have h1m : 0 < 1 - α := sub_pos.mpr hα
  calc ‖multiAnglePapoulisGerchbergTruncCLMND hX Y hY M -
          multiAnglePapoulisGerchbergCLMND hX Y hY (hnorm.trans_lt hα)‖
      ≤ ‖D‖ := hle
    _ ≤ ‖papoulisGerchbergCLM X (jointMask Y) hX (measurableSet_jointMask Y hY)
            (hnorm.trans_lt hα) -
          papoulisGerchbergTruncCLM X (jointMask Y) hX (measurableSet_jointMask Y hY) M‖ *
          ‖spectralFusionCLM Y hY‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (α ^ M / (1 - α)) * Real.sqrt (Fintype.card ι : ℝ) :=
        mul_le_mul (norm_papoulisGerchbergCLM_sub_trunc_le X (jointMask Y) hX
          (measurableSet_jointMask Y hY) hnorm hα M)
          (norm_spectralFusionCLM_le Y hY) (norm_nonneg _) (by positivity)
    _ = (Real.sqrt (Fintype.card ι : ℝ) / (1 - α)) * α ^ M := by ring

/-- Exact `d`-dim Born–FUP threshold `(ρ / 4) * sharpDataRadius (√|ι| (1 - α_fup)⁻¹)`. -/
def bornRegimeThresholdND (ι : Type*) [Fintype ι] (α_fup ρ : ℝ) : ℝ :=
  (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹)

theorem bornRegimeThresholdND_pos (ι : Type*) [Fintype ι] {α_fup ρ : ℝ}
    (hα1 : α_fup < 1) (hρ0 : 0 < ρ) :
    0 < bornRegimeThresholdND ι α_fup ρ := by
  unfold bornRegimeThresholdND
  have h1α : 0 < 1 - α_fup := sub_pos.mpr hα1
  exact mul_pos (by positivity) (sharpDataRadius_pos (by positivity))

/-- Predicate asserting that `η ∈ L^∞(X)` lies inside the `d`-dim multi-angle FUP Inverse Born
convergence ball for `(k, α_r, R, α_fup, ρ)`. -/
def IsInBornRegimeND {d : ℕ} {ι : Type*} [Fintype ι] (k : ι → ℝ) {α_r R : ℝ}
    {X : Set (Rd d)} (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (α_fup ρ : ℝ) (η : LInfRd d X) : Prop :=
  maxWavenumber k ^ 2 * rieszKernelConst d α_r R * ‖lInfToSupportedL2ND hX hR hXsub η‖ <
    bornRegimeThresholdND ι α_fup ρ

/-- **Exact Closed-Form Recovery & Optimal `O(δ)` Linear Noisy Stability for Multi-Angle `d`-Dim
Riesz–Helmholtz Tomography (`∀ d ≥ 1`, `0 < α_r < d / 2`):** -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem multiAngle_rieszND_exact_and_noisy_optimal_rate {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 1 ≤ d) (k : ι → ℝ) (θ : ι → Rd d) {α_r R : ℝ} (hαr0 : 0 < α_r)
    (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R) {X : Set (Rd d)} (hX : MeasurableSet X)
    (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {α_fup ρ : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα0 : 0 < α_fup) (hα1 : α_fup < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {η : LInfRd d X}
    (hBorn : IsInBornRegimeND k (α_r := α_r) hX hR hXsub α_fup ρ η) :
    let S := multiAngleRieszNDSystem hd k θ hαr0 hαrd hR hX Y hY hXsub
    let K := multiAnglePapoulisGerchbergCLMND hX Y hY (hnorm.trans_lt hα1)
    let η_S : SupportedL2 X hX := lInfToSupportedL2ND hX hR hXsub η
    S.invBornSum K (S.forwardMap η_S) = η_S ∧
    ∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
      ∀ (δ : ℝ) (ϕ_δ : ι → L2R d), 0 < δ → δ < δ₀ → ‖ϕ_δ - S.forwardMap η_S‖ ≤ δ →
        ‖invBornPartialSum S
            (multiAnglePapoulisGerchbergTruncCLMND hX Y hY (optimalTruncOrder α_fup δ)) ϕ_δ
            (max 1 (optimalTruncOrder ρ δ)) - η_S‖ ≤ C_opt * δ := by
  dsimp only
  let S := multiAngleRieszNDSystem hd k θ hαr0 hαrd hR hX Y hY hXsub
  let K := multiAnglePapoulisGerchbergCLMND hX Y hY (hnorm.trans_lt hα1)
  let K_trunc := multiAnglePapoulisGerchbergTruncCLMND hX Y hY
  let η_S : SupportedL2 X hX := lInfToSupportedL2ND hX hR hXsub η
  let κ : ℝ := Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹
  have h1α : 0 < 1 - α_fup := sub_pos.mpr hα1
  have hκ_nn : 0 ≤ κ := by positivity
  have hK_le : ‖K‖ ≤ κ := norm_multiAnglePapoulisGerchbergCLMND_le hX Y hY hnorm hα1
  have hKM_le : ∀ M, ‖K_trunc M‖ ≤ κ := fun M =>
    norm_multiAnglePapoulisGerchbergTruncCLMND_le hX Y hY hnorm hα1 M
  have hKerr : ∀ M, ‖K_trunc M - K‖ ≤ (Real.sqrt (Fintype.card ι : ℝ) / (1 - α_fup)) * α_fup ^ M :=
    fun M => norm_multiAnglePapoulisGerchbergCLMND_sub_trunc_le hX Y hY hnorm hα1 M
  have hleft : ∀ x : SupportedL2 X hX, K (S.firstBorn x) = x :=
    multiAnglePapoulisGerchbergCLMND_leftInverse hd k θ hαr0 hαrd hR hX Y hY hXsub
      (hnorm.trans_lt hα1)
  have hG_le : ‖S.G‖ ≤ maxWavenumber k ^ 2 * rieszKernelConst d α_r R :=
    norm_multiAngleVolumeBilinND_le hd k hαr0 hαrd hR hX hXsub
  have hM_le : ‖S.M‖ ≤ 1 := norm_multiAngleMeasBilinND_le_one k θ hX Y hY
  have hu0_le : ‖S.u₀‖ ≤ 1 := norm_multiAngleIncidentWaveND_le_one k θ X
  have hrκ_le : κ * ‖S.M‖ * ‖S.u₀‖ ≤ κ := by
    calc κ * ‖S.M‖ * ‖S.u₀‖ ≤ κ * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hM_le hκ_nn) hu0_le (norm_nonneg _) (by positivity)
      _ = κ := by ring
  have hrad_ge : sharpDataRadius κ ≤ sharpDataRadius (κ * ‖S.M‖ * ‖S.u₀‖) :=
    sharpDataRadius_anti (by positivity) hrκ_le
  have hη_bound : ‖S.G‖ * ‖η_S‖ < (ρ / 4) * sharpDataRadius (κ * ‖S.M‖ * ‖S.u₀‖) := by
    calc ‖S.G‖ * ‖η_S‖
        ≤ (maxWavenumber k ^ 2 * rieszKernelConst d α_r R) * ‖η_S‖ :=
          mul_le_mul_of_nonneg_right hG_le (norm_nonneg _)
      _ < bornRegimeThresholdND ι α_fup ρ := hBorn
      _ = (ρ / 4) * sharpDataRadius κ := rfl
      _ ≤ (ρ / 4) * sharpDataRadius (κ * ‖S.M‖ * ‖S.u₀‖) :=
          mul_le_mul_of_nonneg_left hrad_ge (by positivity)
  have hrK_le : ‖K‖ * ‖S.M‖ * ‖S.u₀‖ ≤ κ * ‖S.M‖ * ‖S.u₀‖ := by gcongr
  have hη_half : ‖S.G‖ * ‖η_S‖ < sharpDataRadius (‖K‖ * ‖S.M‖ * ‖S.u₀‖) / 2 := by
    have hrad_pos : 0 < sharpDataRadius (κ * ‖S.M‖ * ‖S.u₀‖) := sharpDataRadius_pos (by positivity)
    have hrad_K : sharpDataRadius (κ * ‖S.M‖ * ‖S.u₀‖) ≤
        sharpDataRadius (‖K‖ * ‖S.M‖ * ‖S.u₀‖) := sharpDataRadius_anti (by positivity) hrK_le
    nlinarith
  have hexact : S.invBornSum K (S.forwardMap η_S) = η_S :=
    (S.inverseBornSeries_recovers_of_contrast_bound K hleft hη_half).tsum_eq
  have hnoisy := exists_optimal_linear_rate_doublyTruncated_schedule S hκ_nn hα0 hα1 (by positivity)
    hρ0 hρ1 K K_trunc hleft hK_le hKM_le hKerr hη_bound
  exact ⟨hexact, hnoisy⟩

end RieszHelmholtzVolumeND

/-! ### Section 3: All-dimension (`d ≥ 3`) Born–CGO overlap, cross-validation & two-regime law -/

section HybridOverlapAndTwoRegimeND

/-- **Exact `d`-Dim Born–CGO Overlap Agreement (`∀ d ≥ 3`):**
For EVERY contrast `η ∈ L^∞(X)` inside `IsInBornRegimeND`, the multi-angle FUP Inverse Born Series
and the high-`s` `d`-dim Faddeev–Hähner CGO scattering transform recover the exact same contrast in
`L²(ℝᵈ)` and Fourier space! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem born_cgo_exact_fourier_agreement_ND {d : ℕ} {ι : Type*} [Fintype ι] (hd : 3 ≤ d)
    (k : ι → ℝ) (θ : ι → Rd d) {α_r R : ℝ} (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ))
    (hR : 0 < R) {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d))
    (hY : ∀ j, MeasurableSet (Y j)) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    {α_fup ρ : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα0 : 0 < α_fup) (hα1 : α_fup < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {L : ℝ} (hRL : 2 * R < L) {η : LInfRd d X}
    (hBorn : IsInBornRegimeND k (α_r := α_r) hX hR hXsub α_fup ρ η) :
    let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k θ hαr0 hαrd hR hX Y hY hXsub
    let K := multiAnglePapoulisGerchbergCLMND hX Y hY (hnorm.trans_lt hα1)
    let η_B : SupportedL2 X hX :=
      S.invBornSum K (S.forwardMap (lInfToSupportedL2ND hX hR hXsub η))
    (η_B : L2R d) = contrastExtL2ND hX hR hXsub η ∧
    ((𝓕 (η_B : L2R d) : L2R d) : Rd d → ℂ) =ᵐ[volume] 𝓕 (contrastExtND X η) ∧
    (∀ ζ : Rd d,
      Tendsto (fun s : ℝ =>
          ((k₀ ^ 2 : ℝ) : ℂ)⁻¹ *
            cgoScatteringTransformND hd hX hR hXsub k₀ η ((2 * Real.pi) • ζ) s hRL)
        atTop (𝓝 (𝓕 (contrastExtND X η) ζ))) := by
  dsimp only
  have hInv := (multiAngle_rieszND_exact_and_noisy_optimal_rate (by omega : 1 ≤ d) k θ hαr0 hαrd
    hR hX Y hY hXsub hnorm hα0 hα1 hρ0 hρ1 hBorn).1
  have hL2 :
      (((multiAngleRieszNDSystem (by omega : 1 ≤ d) k θ hαr0 hαrd hR hX Y hY hXsub).invBornSum
          (multiAnglePapoulisGerchbergCLMND hX Y hY (hnorm.trans_lt hα1))
          ((multiAngleRieszNDSystem (by omega : 1 ≤ d) k θ hαr0 hαrd hR hX Y hY hXsub).forwardMap
            (lInfToSupportedL2ND hX hR hXsub η)) : SupportedL2 X hX) : L2R d) =
        contrastExtL2ND hX hR hXsub η := congrArg Subtype.val hInv
  refine ⟨hL2, ?_, fun ζ => ?_⟩
  · rw [hL2]
    exact (fourier_ae_eq_L2_Rd (integrable_contrastExtND hX hR hXsub η)
      (memLp_two_contrastExtND hX hR hXsub η)).symm
  · have hlim := tendsto_cgoScatteringTransformND_eq_fourier hd hX hR hXsub hk₀ η
      ((2 * Real.pi) • ζ) hRL
    have hcancel : (2 * Real.pi)⁻¹ • (2 * Real.pi) • ζ = ζ := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    simpa only [hcancel] using hlim

/-- **Finite-Depth `d`-Dim Noisy Overlap Cross-Validation (Direct CGO Noise, `∀ d ≥ 3`):**
On the Born–FUP overlap ball, the finite doubly-truncated Born estimator (`O(δ_B)`) and the finite
bandlimited `d`-dim CGO estimator (`O(δ_C^{2α_s/(2α_s+d)})`) agree in `L²(ℝᵈ)` up to the sum of
their optimal rates! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem born_cgo_noisy_overlap_direct_consistency_ND {d : ℕ} {ι : Type*} [Fintype ι] (hd : 3 ≤ d)
    (k : ι → ℝ) (θ : ι → Rd d) {α_r R : ℝ} (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ))
    (hR : 0 < R) {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d))
    (hY : ∀ j, MeasurableSet (Y j)) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    {α_fup ρ : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα0 : 0 < α_fup) (hα1 : α_fup < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {M α_s S_H : ℝ} (hM : 0 ≤ M) (hαs : 0 < α_s) (hSH : 0 ≤ S_H)
    {L : ℝ} (hRL : 2 * R < L) {η : LInfRd d X} (hηM : ‖η‖ ≤ M)
    (hBorn : IsInBornRegimeND k (α_r := α_r) hX hR hXsub α_fup ρ η)
    (hsob_int : Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2 ≤ S_H ^ 2) :
    let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k θ hαr0 hαrd hR hX Y hY hXsub
    ∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
      ∀ (δ_B δ_C : ℝ) (ϕ_δ : ι → L2R d) (T_tilde : Rd d → ℂ),
        0 < δ_B → δ_B < δ₀ → ‖ϕ_δ - S.forwardMap (lInfToSupportedL2ND hX hR hXsub η)‖ ≤ δ_B →
        0 < δ_C → δ_C ≤ 1 → AEStronglyMeasurable T_tilde volume →
        (∀ ζ ∈ Metric.closedBall (0 : Rd d) (δ_C ^ (-(2 / (2 * α_s + (d : ℝ))))),
          ‖T_tilde ((2 * Real.pi) • ζ) -
            cgoScatteringTransformTruncND hd (directTruncOrder δ_C) hX hR hXsub k₀ η
              ((2 * Real.pi) • ζ) (directNoiseSchedule L k₀ M δ_C) hRL‖ ≤ δ_C) →
        let ρ_C := δ_C ^ (-(2 / (2 * α_s + (d : ℝ))))
        let F_noisy : Rd d → ℂ := fun ζ => ((k₀ ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde ((2 * Real.pi) • ζ)
        let η_Born : SupportedL2 X hX :=
          invBornPartialSum S
            (multiAnglePapoulisGerchbergTruncCLMND hX Y hY (optimalTruncOrder α_fup δ_B)) ϕ_δ
            (max 1 (optimalTruncOrder ρ δ_B))
        ∃ hmem : MemLp ((Metric.closedBall (0 : Rd d) ρ_C).indicator F_noisy) 2
            (volume : Measure (Rd d)),
          ‖(η_Born : L2R d) - cgoBandlimitedReconND ρ_C F_noisy hmem‖ ≤
            C_opt * δ_B +
              (Real.sqrt (unitBallVol d) *
                ((k₀ ^ 2)⁻¹ + L ^ (d + 1) * k₀ ^ 2 * M ^ 2 / Real.pi) + S_H) *
                δ_C ^ (2 * α_s / (2 * α_s + (d : ℝ))) := by
  dsimp only
  obtain ⟨-, δ₀, C_opt, hδ₀_pos, hδ₀_le, hC_opt, hBornRate⟩ :=
    multiAngle_rieszND_exact_and_noisy_optimal_rate (by omega : 1 ≤ d) k θ hαr0 hαrd hR hX Y hY
      hXsub hnorm hα0 hα1 hρ0 hρ1 hBorn
  refine ⟨δ₀, C_opt, hδ₀_pos, hδ₀_le, hC_opt,
    fun δ_B δ_C ϕ_δ T_tilde hδB0 hδBlt hBnoise hδC0 hδC1 hTmeas hCnoise => ?_⟩
  obtain ⟨hmem, hCGORate⟩ := noisy_cgo_direct_L2_holder_stability_ND hd hX hR hXsub hk₀ hM hαs hSH
    hηM hRL hδC0 hδC1 hsob_int hsob_le hTmeas hCnoise
  refine ⟨hmem, ?_⟩
  let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k θ hαr0 hαrd hR hX Y hY hXsub
  let η_Born : SupportedL2 X hX :=
    invBornPartialSum S
      (multiAnglePapoulisGerchbergTruncCLMND hX Y hY (optimalTruncOrder α_fup δ_B)) ϕ_δ
      (max 1 (optimalTruncOrder ρ δ_B))
  let η_L2 : L2R d := contrastExtL2ND hX hR hXsub η
  let ρ_C := δ_C ^ (-(2 / (2 * α_s + (d : ℝ))))
  let F_noisy : Rd d → ℂ := fun ζ => ((k₀ ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde ((2 * Real.pi) • ζ)
  have hB : ‖(η_Born : L2R d) - η_L2‖ ≤ C_opt * δ_B :=
    hBornRate δ_B ϕ_δ hδB0 hδBlt hBnoise
  have hC : ‖η_L2 - cgoBandlimitedReconND ρ_C F_noisy hmem‖ ≤
      (Real.sqrt (unitBallVol d) * ((k₀ ^ 2)⁻¹ + L ^ (d + 1) * k₀ ^ 2 * M ^ 2 / Real.pi) + S_H) *
        δ_C ^ (2 * α_s / (2 * α_s + (d : ℝ))) := by
    rw [norm_sub_rev]
    exact hCGORate
  have hsplit : (η_Born : L2R d) - cgoBandlimitedReconND ρ_C F_noisy hmem =
      ((η_Born : L2R d) - η_L2) + (η_L2 - cgoBandlimitedReconND ρ_C F_noisy hmem) := by abel
  calc ‖(η_Born : L2R d) - cgoBandlimitedReconND ρ_C F_noisy hmem‖
      = ‖((η_Born : L2R d) - η_L2) + (η_L2 - cgoBandlimitedReconND ρ_C F_noisy hmem)‖ := by
        rw [hsplit]
    _ ≤ ‖(η_Born : L2R d) - η_L2‖ + ‖η_L2 - cgoBandlimitedReconND ρ_C F_noisy hmem‖ :=
        norm_add_le _ _
    _ ≤ C_opt * δ_B +
          (Real.sqrt (unitBallVol d) *
            ((k₀ ^ 2)⁻¹ + L ^ (d + 1) * k₀ ^ 2 * M ^ 2 / Real.pi) + S_H) *
            δ_C ^ (2 * α_s / (2 * α_s + (d : ℝ))) := add_le_add hB hC

/-- **Finite-Depth `d`-Dim Noisy Overlap Cross-Validation (Alessandrini Noise, `∀ d ≥ 3`):**
On the Born–FUP overlap ball, the finite doubly-truncated Born estimator (`O(δ_B)`) and the
double-log-depth bandlimited `d`-dim CGO estimator under exponentially-amplified exterior noise
(`O((log(1/δ_C))^{-(2α_s/(2α_s+d))})`) agree in `L²(ℝᵈ)` up to the sum of both rates! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem born_cgo_noisy_overlap_alessandrini_consistency_ND {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 3 ≤ d) (k : ι → ℝ) (θ : ι → Rd d) {α_r R : ℝ} (hαr0 : 0 < α_r)
    (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R) {X : Set (Rd d)} (hX : MeasurableSet X)
    (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {α_fup ρ : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα0 : 0 < α_fup) (hα1 : α_fup < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {M α_s S_H : ℝ} (hM : 0 ≤ M) (hαs : 0 < α_s) (hSH : 0 ≤ S_H)
    {L c : ℝ} (hRL : 2 * R < L) (hc : 0 < c) {η : LInfRd d X} (hηM : ‖η‖ ≤ M)
    (hBorn : IsInBornRegimeND k (α_r := α_r) hX hR hXsub α_fup ρ η)
    (hsob_int : Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2 ≤ S_H ^ 2) :
    let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k θ hαr0 hαrd hR hX Y hY hXsub
    ∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
      ∀ (δ_B δ_C : ℝ) (ϕ_δ : ι → L2R d) (T_tilde : Rd d → ℂ),
        0 < δ_B → δ_B < δ₀ → ‖ϕ_δ - S.forwardMap (lInfToSupportedL2ND hX hR hXsub η)‖ ≤ δ_B →
        0 < δ_C → δ_C ≤ alessandriniThreshold L k₀ M c R →
        AEStronglyMeasurable T_tilde volume →
        (∀ ζ ∈ Metric.closedBall (0 : Rd d) ((Real.log (1 / δ_C)) ^ (2 / (2 * α_s + (d : ℝ)))),
          ‖T_tilde ((2 * Real.pi) • ζ) -
            cgoScatteringTransformTruncND hd (alessandriniTruncOrder δ_C) hX hR hXsub k₀ η
              ((2 * Real.pi) • ζ) (alessandriniSchedule c R δ_C) hRL‖ ≤
            δ_C * Real.exp (c * R * alessandriniSchedule c R δ_C)) →
        let ρ_C := (Real.log (1 / δ_C)) ^ (2 / (2 * α_s + (d : ℝ)))
        let F_noisy : Rd d → ℂ := fun ζ => ((k₀ ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde ((2 * Real.pi) • ζ)
        let η_Born : SupportedL2 X hX :=
          invBornPartialSum S
            (multiAnglePapoulisGerchbergTruncCLMND hX Y hY (optimalTruncOrder α_fup δ_B)) ϕ_δ
            (max 1 (optimalTruncOrder ρ δ_B))
        ∃ hmem : MemLp ((Metric.closedBall (0 : Rd d) ρ_C).indicator F_noisy) 2
            (volume : Measure (Rd d)),
          ‖(η_Born : L2R d) - cgoBandlimitedReconND ρ_C F_noisy hmem‖ ≤
            C_opt * δ_B +
              (Real.sqrt (unitBallVol d) *
                (2 * (k₀ ^ 2)⁻¹ + 2 * c * R * L ^ (d + 1) * k₀ ^ 2 * M ^ 2 / Real.pi) + S_H) *
                (Real.log (1 / δ_C)) ^ (-(2 * α_s / (2 * α_s + (d : ℝ)))) := by
  dsimp only
  obtain ⟨-, δ₀, C_opt, hδ₀_pos, hδ₀_le, hC_opt, hBornRate⟩ :=
    multiAngle_rieszND_exact_and_noisy_optimal_rate (by omega : 1 ≤ d) k θ hαr0 hαrd hR hX Y hY
      hXsub hnorm hα0 hα1 hρ0 hρ1 hBorn
  refine ⟨δ₀, C_opt, hδ₀_pos, hδ₀_le, hC_opt,
    fun δ_B δ_C ϕ_δ T_tilde hδB0 hδBlt hBnoise hδC0 hδCle hTmeas hCnoise => ?_⟩
  obtain ⟨hmem, hCGORate⟩ := noisy_cgo_alessandrini_L2_log_stability_ND hd hX hR hXsub hk₀ hM hαs
    hSH hηM hRL hc hδC0 hδCle hsob_int hsob_le hTmeas hCnoise
  refine ⟨hmem, ?_⟩
  let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k θ hαr0 hαrd hR hX Y hY hXsub
  let η_Born : SupportedL2 X hX :=
    invBornPartialSum S
      (multiAnglePapoulisGerchbergTruncCLMND hX Y hY (optimalTruncOrder α_fup δ_B)) ϕ_δ
      (max 1 (optimalTruncOrder ρ δ_B))
  let η_L2 : L2R d := contrastExtL2ND hX hR hXsub η
  let ρ_C := (Real.log (1 / δ_C)) ^ (2 / (2 * α_s + (d : ℝ)))
  let F_noisy : Rd d → ℂ := fun ζ => ((k₀ ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde ((2 * Real.pi) • ζ)
  have hB : ‖(η_Born : L2R d) - η_L2‖ ≤ C_opt * δ_B :=
    hBornRate δ_B ϕ_δ hδB0 hδBlt hBnoise
  have hC : ‖η_L2 - cgoBandlimitedReconND ρ_C F_noisy hmem‖ ≤
      (Real.sqrt (unitBallVol d) *
        (2 * (k₀ ^ 2)⁻¹ + 2 * c * R * L ^ (d + 1) * k₀ ^ 2 * M ^ 2 / Real.pi) + S_H) *
        (Real.log (1 / δ_C)) ^ (-(2 * α_s / (2 * α_s + (d : ℝ)))) := by
    rw [norm_sub_rev]
    exact hCGORate
  have hsplit : (η_Born : L2R d) - cgoBandlimitedReconND ρ_C F_noisy hmem =
      ((η_Born : L2R d) - η_L2) + (η_L2 - cgoBandlimitedReconND ρ_C F_noisy hmem) := by abel
  calc ‖(η_Born : L2R d) - cgoBandlimitedReconND ρ_C F_noisy hmem‖
      = ‖((η_Born : L2R d) - η_L2) + (η_L2 - cgoBandlimitedReconND ρ_C F_noisy hmem)‖ := by
        rw [hsplit]
    _ ≤ ‖(η_Born : L2R d) - η_L2‖ + ‖η_L2 - cgoBandlimitedReconND ρ_C F_noisy hmem‖ :=
        norm_add_le _ _
    _ ≤ C_opt * δ_B +
          (Real.sqrt (unitBallVol d) *
            (2 * (k₀ ^ 2)⁻¹ + 2 * c * R * L ^ (d + 1) * k₀ ^ 2 * M ^ 2 / Real.pi) + S_H) *
            (Real.log (1 / δ_C)) ^ (-(2 * α_s / (2 * α_s + (d : ℝ)))) := add_le_add hB hC

/-- **Joint Born & Global CGO Uniqueness on `L^∞(X ⊂ ℝᵈ)` (`∀ d ≥ 3`):** -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem born_cgo_joint_uniqueness_ND {d : ℕ} {ι : Type*} [Fintype ι] (hd : 3 ≤ d)
    (k : ι → ℝ) (θ : ι → Rd d) {α_r R : ℝ} (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ))
    (hR : 0 < R) {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d))
    (hY : ∀ j, MeasurableSet (Y j)) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    {α_fup ρ : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα0 : 0 < α_fup) (hα1 : α_fup < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {L : ℝ} (hRL : 2 * R < L) :
    let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k θ hαr0 hαrd hR hX Y hY hXsub
    (∀ η₁ η₂ : LInfRd d X,
      IsInBornRegimeND k (α_r := α_r) hX hR hXsub α_fup ρ η₁ →
      IsInBornRegimeND k (α_r := α_r) hX hR hXsub α_fup ρ η₂ →
      (S.forwardMap (lInfToSupportedL2ND hX hR hXsub η₁) =
        S.forwardMap (lInfToSupportedL2ND hX hR hXsub η₂) ↔ η₁ = η₂)) ∧
    (∀ η₁ η₂ : LInfRd d X,
      ((∀ ξ : Rd d, ∀ᶠ s in atTop,
        cgoScatteringTransformND hd hX hR hXsub k₀ η₁ ξ s hRL =
          cgoScatteringTransformND hd hX hR hXsub k₀ η₂ ξ s hRL) ↔ η₁ = η₂)) := by
  dsimp only
  refine ⟨fun η₁ η₂ hB₁ hB₂ => ⟨fun hF => ?_, fun hEq => by rw [hEq]⟩,
    fun η₁ η₂ => ⟨fun hC => sylvester_uhlmann_global_uniqueness_ND hd hX hR hXsub hk₀ hRL hC,
      fun hEq => by subst hEq; intro _; exact Eventually.of_forall fun _ => rfl⟩⟩
  have h1 := (born_cgo_exact_fourier_agreement_ND hd k θ hαr0 hαrd hR hX Y hY hXsub hnorm hα0 hα1
    hρ0 hρ1 hk₀ hRL hB₁).1
  have h2 := (born_cgo_exact_fourier_agreement_ND hd k θ hαr0 hαrd hR hX Y hY hXsub hnorm hα0 hα1
    hρ0 hρ1 hk₀ hRL hB₂).1
  rw [hF] at h1
  have hL2 : contrastExtL2ND hX hR hXsub η₁ = contrastExtL2ND hX hR hXsub η₂ := h1.symm.trans h2
  exact lInfToSupportedL2ND_injective hX hR hXsub (Subtype.ext hL2)

/-- **Global Two-Regime Closed-Form `d`-Dim Nonlinear Diffraction Tomography Across ALL `L^∞(X)`
(`∀ d ≥ 3`):** covers EVERY bounded contrast `η ∈ L^∞(X)` (`‖η‖ ∈ [0, ∞)` completely unrestricted)
with universal global CGO recovery, Sylvester–Uhlmann uniqueness, Alessandrini Fourier stability,
and exact regime dichotomy between optimal-linear Born–FUP overlap and beyond-Born CGO! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem global_two_regime_closedForm_ND_tomography {d : ℕ} {ι : Type*} [Fintype ι] (hd : 3 ≤ d)
    (k : ι → ℝ) (θ : ι → Rd d) {α_r R : ℝ} (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ))
    (hR : 0 < R) {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d))
    (hY : ∀ j, MeasurableSet (Y j)) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    {α_fup ρ : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα0 : 0 < α_fup) (hα1 : α_fup < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {L c : ℝ} (hRL : 2 * R < L) (hc : 0 < c) (η : LInfRd d X) :
    let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k θ hαr0 hαrd hR hX Y hY hXsub
    let K := multiAnglePapoulisGerchbergCLMND hX Y hY (hnorm.trans_lt hα1)
    let η_S : SupportedL2 X hX := lInfToSupportedL2ND hX hR hXsub η
    -- (A) Universal arbitrary-contrast d-dim Faddeev–Hähner CGO backbone (ALL η ∈ L^∞(X))
    (∀ ξ : Rd d, Tendsto (fun s : ℝ =>
        ((k₀ ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformND hd hX hR hXsub k₀ η ξ s hRL)
      atTop (𝓝 (𝓕 (contrastExtND X η) ((2 * Real.pi)⁻¹ • ξ)))) ∧
    (∀ η₁ : LInfRd d X,
      (∀ ξ : Rd d, ∀ᶠ s in atTop,
        cgoScatteringTransformND hd hX hR hXsub k₀ η₁ ξ s hRL =
          cgoScatteringTransformND hd hX hR hXsub k₀ η ξ s hRL) → η₁ = η) ∧
    (∀ (ξ : Rd d) {δ : ℝ}, 0 < δ → δ ≤ alessandriniThreshold L k₀ ‖η‖ c R →
      ∀ {T_tilde : ℂ},
        ‖T_tilde - cgoScatteringTransformTruncND hd (alessandriniTruncOrder δ) hX hR hXsub k₀ η ξ
            (alessandriniSchedule c R δ) hRL‖ ≤
          δ * Real.exp (c * R * alessandriniSchedule c R δ) →
        ‖((k₀ ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde - 𝓕 (contrastExtND X η) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
          (2 * (k₀ ^ 2)⁻¹ + 2 * c * R * L ^ (d + 1) * k₀ ^ 2 * ‖η‖ ^ 2 / Real.pi) *
            (Real.log (1 / δ))⁻¹) ∧
    -- (B) Exact two-regime dichotomy covering [0, ∞)
    ((IsInBornRegimeND k (α_r := α_r) hX hR hXsub α_fup ρ η ∧
      S.invBornSum K (S.forwardMap η_S) = η_S ∧
      (∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
        ∀ (δ : ℝ) (ϕ_δ : ι → L2R d), 0 < δ → δ < δ₀ → ‖ϕ_δ - S.forwardMap η_S‖ ≤ δ →
          ‖invBornPartialSum S
              (multiAnglePapoulisGerchbergTruncCLMND hX Y hY (optimalTruncOrder α_fup δ)) ϕ_δ
              (max 1 (optimalTruncOrder ρ δ)) - η_S‖ ≤ C_opt * δ)) ∨
     (bornRegimeThresholdND ι α_fup ρ ≤
        maxWavenumber k ^ 2 * rieszKernelConst d α_r R * ‖η_S‖ ∧
      ∀ (ξ : Rd d) {s : ℝ}, 0 < s → L * k₀ ^ 2 * ‖η‖ / (2 * Real.pi) < s →
        ‖((k₀ ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformND hd hX hR hXsub k₀ η ξ s hRL -
            𝓕 (contrastExtND X η) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
          L ^ (d + 1) * k₀ ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k₀ ^ 2 * ‖η‖))) := by
  dsimp only
  refine ⟨fun ξ => tendsto_cgoScatteringTransformND_eq_fourier hd hX hR hXsub hk₀ η ξ hRL,
    fun η₁ hEq => sylvester_uhlmann_global_uniqueness_ND hd hX hR hXsub hk₀ hRL hEq,
    fun ξ {δ} hδ0 hδle {T_tilde} hnoise =>
      (noisy_cgo_alessandrini_fourier_stability_ND hd hX hR hXsub hk₀ (norm_nonneg η) le_rfl ξ hRL
        hc hδ0 hδle hnoise).1, ?_⟩
  by_cases hBorn : IsInBornRegimeND k (α_r := α_r) hX hR hXsub α_fup ρ η
  · left
    have hopt := multiAngle_rieszND_exact_and_noisy_optimal_rate (by omega : 1 ≤ d) k θ hαr0 hαrd
      hR hX Y hY hXsub hnorm hα0 hα1 hρ0 hρ1 hBorn
    exact ⟨hBorn, hopt.1, hopt.2⟩
  · right
    refine ⟨not_lt.mp hBorn, fun ξ {s} hs hs_big =>
      norm_cgoScatteringTransformND_sub_fourier_le hd hX hR hXsub hk₀ η ξ hs hRL hs_big⟩

end HybridOverlapAndTwoRegimeND

/-! ### Section 4: Smooth `C_c^∞(B_r ⊂ ℝᵈ)` two-view super-Ewald regime separation & capstone -/

section SmoothRegimeSeparationND

/-- Explicit positive-volume `d`-dim super-Ewald frequency ball `closedBall ((|k|/π + 2) e₀) (1/8)`
strictly outside the `d`-dim Ewald diffraction sphere `closedBall 0 (|k| / π)`. -/
def superEwaldMaskND {d : ℕ} (hd : 1 ≤ d) (k : ℝ) : Set (Rd d) :=
  Metric.closedBall ((|k| / Real.pi + 2) • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)) (1 / 8)

theorem measurableSet_superEwaldMaskND {d : ℕ} (hd : 1 ≤ d) (k : ℝ) :
    MeasurableSet (superEwaldMaskND hd k) :=
  isClosed_closedBall.measurableSet

theorem superEwaldMaskND_strictly_outside_ewald {d : ℕ} (hd : 1 ≤ d) (k : ℝ) {ζ : Rd d}
    (hζ : ζ ∈ superEwaldMaskND hd k) : |k| / Real.pi < ‖ζ‖ := by
  rw [superEwaldMaskND, Metric.mem_closedBall, dist_eq_norm] at hζ
  set c : Rd d := (|k| / Real.pi + 2) • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have hc_norm : ‖c‖ = |k| / Real.pi + 2 := by
    dsimp only [c]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < |k| / Real.pi + 2),
      PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one]
  have htri : ‖c‖ - ‖ζ - c‖ ≤ ‖ζ‖ := by
    have h1 := norm_sub_norm_le c ζ
    rw [norm_sub_rev] at h1
    linarith
  linarith

theorem superEwaldMaskND_subset_cube {d : ℕ} (hd : 1 ≤ d) (k : ℝ) {h : ℝ} (hh : 0 < h)
    (hh_lt : h < (|k| / Real.pi + 3)⁻¹) :
    superEwaldMaskND hd k ⊆ cube (-h⁻¹) h⁻¹ := by
  intro ζ hζ
  rw [superEwaldMaskND, Metric.mem_closedBall, dist_eq_norm] at hζ
  set c : Rd d := (|k| / Real.pi + 2) • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  have hc_norm : ‖c‖ = |k| / Real.pi + 2 := by
    dsimp only [c]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < |k| / Real.pi + 2),
      PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one]
  have hζ_norm : ‖ζ‖ ≤ |k| / Real.pi + 3 := by
    have htri : ‖ζ‖ ≤ ‖ζ - c‖ + ‖c‖ := by
      have heq : ζ = (ζ - c) + c := by abel
      conv_lhs => rw [heq]
      exact norm_add_le _ _
    linarith
  have hinv : |k| / Real.pi + 3 < h⁻¹ :=
    (lt_inv_comm₀ hh (by positivity : 0 < |k| / Real.pi + 3)).mp hh_lt
  intro i _
  have hi : |ζ i| ≤ ‖ζ‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ζ i
  change -h⁻¹ ≤ ζ i ∧ ζ i ≤ h⁻¹
  exact ⟨by linarith [(abs_le.mp hi).1], by linarith [(abs_le.mp hi).2]⟩

theorem porousOnLines_superEwaldMaskND {d : ℕ} (hd : 1 ≤ d) (k h : ℝ) :
    PorousOnLines (1 / 4) 1 h⁻¹ (superEwaldMaskND hd k) :=
  porousOnLines_closedBall zero_le_one (by norm_num) _

/-- Two unbounded `d`-dim half-space blind masks whose joint intersection equals
`superEwaldMaskND hd k` (`Y₀ ∩ Y₁ = superEwaldMaskND hd k`). -/
def twoViewBlindMaskND {d : ℕ} (hd : 1 ≤ d) (k : ℝ) : Fin 2 → Set (Rd d)
  | 0 => {ζ : Rd d | 0 ≤ ζ ⟨0, hd⟩} ∪ superEwaldMaskND hd k
  | 1 => {ζ : Rd d | ζ ⟨0, hd⟩ < 0} ∪ superEwaldMaskND hd k

theorem measurableSet_twoViewBlindMaskND {d : ℕ} (hd : 1 ≤ d) (k : ℝ) (j : Fin 2) :
    MeasurableSet (twoViewBlindMaskND hd k j) := by
  fin_cases j
  · exact (measurableSet_le measurable_const
      (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) ⟨0, hd⟩).measurable).union
      (measurableSet_superEwaldMaskND hd k)
  · exact (measurableSet_lt
      (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) ⟨0, hd⟩).measurable measurable_const).union
      (measurableSet_superEwaldMaskND hd k)

theorem jointMask_twoViewBlindMaskND {d : ℕ} (hd : 1 ≤ d) (k : ℝ) :
    jointMask (twoViewBlindMaskND hd k) = superEwaldMaskND hd k := by
  ext ζ
  simp only [jointMask, Set.mem_iInter, Fin.forall_fin_two, twoViewBlindMaskND, Set.mem_union,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h0 | hS, h1 | hS'⟩
    · exact absurd h1 (not_lt.mpr h0)
    · exact hS'
    · exact hS
    · exact hS
  · intro hS
    exact ⟨Or.inr hS, Or.inr hS⟩

private theorem closedBall_zero_subset_cube_ND {d : ℕ} {r : ℝ} (hr : r ≤ 1) :
    Metric.closedBall (0 : Rd d) r ⊆ cube (-1) 1 := by
  intro x hx i _
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  change (-1 : ℝ) ≤ x i ∧ x i ≤ 1
  exact ⟨by linarith [(abs_le.mp hi).1], by linarith [(abs_le.mp hi).2]⟩

private theorem exists_twoView_superEwald_ball_ND {d : ℕ} (hd : 1 ≤ d) (k : Fin 2 → ℝ) :
    let Y := twoViewBlindMaskND hd (maxWavenumber k)
    let hY := measurableSet_twoViewBlindMaskND hd (maxWavenumber k)
    ∃ (r α_fup : ℝ), 0 < r ∧ 0 < α_fup ∧ α_fup < 1 ∧ r ≤ 1 ∧
      ‖spatialProj (Metric.closedBall (0 : Rd d) r) isClosed_closedBall.measurableSet *
          spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup := by
  dsimp only
  set kM : ℝ := maxWavenumber k
  set Y : Fin 2 → Set (Rd d) := twoViewBlindMaskND hd kM
  have hY : ∀ j, MeasurableSet (Y j) := measurableSet_twoViewBlindMaskND hd kM
  obtain ⟨β, C, h₀, _, hC, hh₀_pos, hh₀_le, hFUP⟩ :=
    fup_spatial_spectral_contraction (d := d) (1 / 4) (by norm_num)
  set h : ℝ := min (h₀ / 2) ((|kM| / Real.pi + 3)⁻¹ / 2)
  have hh_pos : 0 < h := lt_min (half_pos hh₀_pos) (half_pos (inv_pos.mpr (by positivity)))
  have hh_lt_h₀ : h < h₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hh₀_pos)
  have hh_lt_k : h < (|kM| / Real.pi + 3)⁻¹ :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self (inv_pos.mpr (by positivity)))
  set r : ℝ := h / 8
  have hr : 0 < r := by dsimp only [r]; linarith
  have hr_le1 : r ≤ 1 := by dsimp only [r]; linarith [hh_lt_h₀, hh₀_le]
  let X : Set (Rd d) := Metric.closedBall (0 : Rd d) r
  have hX : MeasurableSet X := isClosed_closedBall.measurableSet
  have hXcube : X ⊆ cube (-1) 1 := closedBall_zero_subset_cube_ND hr_le1
  have hXpor : PorousOnBalls (1 / 4) h 1 X :=
    porousOnBalls_closedBall hd hh_pos.le le_rfl (0 : Rd d)
  have hJ_eq : jointMask Y = superEwaldMaskND hd kM := jointMask_twoViewBlindMaskND hd kM
  have hYcube : jointMask Y ⊆ cube (-h⁻¹) h⁻¹ := by
    rw [hJ_eq]; exact superEwaldMaskND_subset_cube hd kM hh_pos hh_lt_k
  have hYpor : PorousOnLines (1 / 4) 1 h⁻¹ (jointMask Y) := by
    rw [hJ_eq]; exact porousOnLines_superEwaldMaskND hd kM h
  obtain ⟨hnorm, hCh_lt⟩ :=
    hFUP h X (jointMask Y) hX (measurableSet_jointMask Y hY) ⟨hh_pos, hh_lt_h₀⟩
      hXcube hXpor hYcube hYpor
  exact ⟨r, C * h ^ β, hr, mul_pos hC (Real.rpow_pos_of_pos hh_pos β), hCh_lt, hr_le1, hnorm⟩

private theorem fourier_contrastExtND_smul {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X) (c : ℂ)
    (η : LInfRd d X) (ζ : Rd d) :
    𝓕 (contrastExtND X (c • η)) ζ = c * 𝓕 (contrastExtND X η) ζ := by
  have hae : ∀ᵐ x ∂volume, contrastExtND X (c • η) x = c * contrastExtND X η x := by
    have h := (ae_restrict_iff' hX).mp (Lp.coeFn_smul c η)
    filter_upwards [h] with x hx
    by_cases hmem : x ∈ X
    · have hpt : ((c • η : LInfRd d X) : Rd d → ℂ) x = c * η x := by
        simpa [Pi.smul_apply, smul_eq_mul] using hx hmem
      simp [contrastExtND, hmem, hpt]
    · simp [contrastExtND, hmem]
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx
  rw [hx]
  simp only [smul_eq_mul]
  ring

private theorem sobolev_smul_real_ND {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X)
    {a α_s S₀ : ℝ} (ha : 0 ≤ a) (η : LInfRd d X)
    (hint : Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2) volume)
    (hle : ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2 ≤ S₀ ^ 2) :
    Integrable (fun ζ : Rd d =>
        ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExtND X (((a : ℝ) : ℂ) • η)) ζ‖ ^ 2) volume ∧
      (∫ ζ : Rd d, ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExtND X (((a : ℝ) : ℂ) • η)) ζ‖ ^ 2 ≤
        (a * S₀) ^ 2) := by
  have hfn : (fun ζ : Rd d =>
        ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExtND X (((a : ℝ) : ℂ) • η)) ζ‖ ^ 2) =
      fun ζ : Rd d => a ^ 2 * (‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2) := by
    ext ζ
    rw [fourier_contrastExtND_smul hX ((a : ℝ) : ℂ) η ζ, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ha]
    ring
  rw [hfn]
  refine ⟨hint.const_mul (a ^ 2), ?_⟩
  rw [integral_const_mul]
  calc a ^ 2 * ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2
      ≤ a ^ 2 * S₀ ^ 2 := mul_le_mul_of_nonneg_left hle (sq_nonneg a)
    _ = (a * S₀) ^ 2 := by ring

private theorem exists_scale_below_and_above_ND {M u τ B : ℝ} (hM : 0 < M) (hu : 0 < u)
    (hτ : 0 < τ) (hB : 0 < B) :
    ∃ a_w a_s : ℝ, 0 < a_w ∧ 0 < a_s ∧ M * (a_w * u) < τ ∧ max B τ < M * (a_s * u) := by
  have hMu : 0 < M * u := mul_pos hM hu
  have hnum : 0 < max B τ + 1 := by linarith [le_max_left B τ]
  refine ⟨τ / (2 * (M * u)), (max B τ + 1) / (M * u), by positivity, by positivity, ?_, ?_⟩
  · have h1 : M * (τ / (2 * (M * u)) * u) = τ / 2 := by field_simp [hM.ne', hu.ne']
    linarith
  · have h2 : M * ((max B τ + 1) / (M * u) * u) = max B τ + 1 := by field_simp [hM.ne', hu.ne']
    linarith

-- Discharges `hnorm` itself on super-Ewald (FUP) masks, where it holds, so the deprecated
-- carrier is used legitimately; the deprecation (atlas-lean PR #728) is about Ewald apertures.
set_option linter.deprecated false in
/-- **Constructive Smooth `C_c^∞(B_r ⊂ ℝᵈ)` Two-View Super-Ewald Regime-Separation Pair
(`∀ d ≥ 3`):** on the exact same positive-volume `d`-dim porous ball `X = closedBall 0 r ⊂ [-1,1]ᵈ`,
produces TWO nonzero smooth `H^{α_s}(ℝᵈ)` contrasts `(η_weak, η_strong)` such that `η_weak` lies
strictly in the multi-angle Born–CGO overlap regime while `η_strong` exceeds BOTH
`bornRegimeThresholdND` AND ANY prescribed threshold `B > 0` yet is STILL recovered globally by
`d`-dim Faddeev–Hähner CGO at the exact Alessandrini logarithmic rate
`O((log(1/δ))^{-(2α_s/(2α_s+d))})`! -/
theorem exists_smooth_twoView_superEwald_regime_separation_pair_ND {d : ℕ} (hd : 3 ≤ d)
    (k : Fin 2 → ℝ) (θ : Fin 2 → Rd d) (hk0 : k 0 ≠ 0) {α_r α_s B : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hαs : 0 < α_s) (hB : 0 < B) :
    let hd1 : 1 ≤ d := by omega
    let Y := twoViewBlindMaskND hd1 (maxWavenumber k)
    let hY := measurableSet_twoViewBlindMaskND hd1 (maxWavenumber k)
    ∃ (r α_fup : ℝ) (hr : 0 < r) (_ : 0 < α_fup) (hα1 : α_fup < 1)
      (hnorm : ‖spatialProj (Metric.closedBall (0 : Rd d) r) isClosed_closedBall.measurableSet *
          spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup),
      let X : Set (Rd d) := Metric.closedBall (0 : Rd d) r
      let hX : MeasurableSet X := isClosed_closedBall.measurableSet
      r ≤ 1 ∧
      ∃ (η_weak η_strong : LInfRd d X) (S_weak S_strong : ℝ),
        η_weak ≠ 0 ∧ 0 ≤ S_weak ∧ 0 ≤ S_strong ∧
        IsInBornRegimeND k (α_r := α_r) hX hr Subset.rfl α_fup (1 / 2) η_weak ∧
        Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExtND X η_weak) ζ‖ ^ 2) volume ∧
        (∫ ζ : Rd d, ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExtND X η_weak) ζ‖ ^ 2 ≤ S_weak ^ 2) ∧
        max B (bornRegimeThresholdND (Fin 2) α_fup (1 / 2)) <
          maxWavenumber k ^ 2 * rieszKernelConst d α_r r *
            ‖lInfToSupportedL2ND hX hr Subset.rfl η_strong‖ ∧
        Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExtND X η_strong) ζ‖ ^ 2)
          volume ∧
        (∫ ζ : Rd d, ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExtND X η_strong) ζ‖ ^ 2 ≤ S_strong ^ 2) ∧
        (((multiAngleRieszNDSystem hd1 k θ hαr0 hαrd hr hX Y hY Subset.rfl).invBornSum
            (multiAnglePapoulisGerchbergCLMND hX Y hY (hnorm.trans_lt hα1))
            ((multiAngleRieszNDSystem hd1 k θ hαr0 hαrd hr hX Y hY Subset.rfl).forwardMap
              (lInfToSupportedL2ND hX hr Subset.rfl η_weak)) : SupportedL2 X hX) : L2R d) =
          contrastExtL2ND hX hr Subset.rfl η_weak ∧
        (∀ {L c δ : ℝ} (hRL : 2 * r < L), 0 < c → 0 < δ →
          δ ≤ alessandriniThreshold L (k 0) ‖η_strong‖ c r →
          ∀ {T_tilde : Rd d → ℂ}, AEStronglyMeasurable T_tilde volume →
          (∀ ζ ∈ Metric.closedBall (0 : Rd d) ((Real.log (1 / δ)) ^ (2 / (2 * α_s + (d : ℝ)))),
            ‖T_tilde ((2 * Real.pi) • ζ) -
              cgoScatteringTransformTruncND hd (alessandriniTruncOrder δ) hX hr Subset.rfl (k 0)
                η_strong ((2 * Real.pi) • ζ) (alessandriniSchedule c r δ) hRL‖ ≤
              δ * Real.exp (c * r * alessandriniSchedule c r δ)) →
          let ρ := (Real.log (1 / δ)) ^ (2 / (2 * α_s + (d : ℝ)))
          let F_noisy : Rd d → ℂ := fun ζ => (((k 0) ^ 2 : ℝ) : ℂ)⁻¹ * T_tilde ((2 * Real.pi) • ζ)
          ∃ hmem : MemLp ((Metric.closedBall (0 : Rd d) ρ).indicator F_noisy) 2
              (volume : Measure (Rd d)),
            ‖cgoBandlimitedReconND ρ F_noisy hmem - contrastExtL2ND hX hr Subset.rfl η_strong‖ ≤
              (Real.sqrt (unitBallVol d) *
                (2 * ((k 0) ^ 2)⁻¹ +
                  2 * c * r * L ^ (d + 1) * (k 0) ^ 2 * ‖η_strong‖ ^ 2 / Real.pi) +
                S_strong) * (Real.log (1 / δ)) ^ (-(2 * α_s / (2 * α_s + (d : ℝ))))) := by
  dsimp only
  have hd1 : 1 ≤ d := by omega
  obtain ⟨r, α_fup, hr, hα0, hα1, hr_le1, hnorm⟩ := exists_twoView_superEwald_ball_ND hd1 k
  let X : Set (Rd d) := Metric.closedBall (0 : Rd d) r
  let hX : MeasurableSet X := isClosed_closedBall.measurableSet
  let Y := twoViewBlindMaskND hd1 (maxWavenumber k)
  let hY := measurableSet_twoViewBlindMaskND hd1 (maxWavenumber k)
  let η_u : LInfRd d X := modulatedBumpLInfND hd1 hr α_s 1
  obtain ⟨S₀, hS₀_nn, hsob_all⟩ := exists_uniform_sobolev_bound_modulatedBumpND hd1 hr hαs
  obtain ⟨hsob_int_u, hsob_le_u⟩ := hsob_all 1
  have hηu_L2_ge : (2 ^ (-(α_s / 2)) * Real.sqrt (unitBallVol d * (r / 2) ^ d)) * 1 ^ (-α_s) ≤
      ‖lInfToSupportedL2ND hX hr Subset.rfl η_u‖ := by
    have h := norm_modulatedBumpL2ND_ge hd1 hr hαs le_rfl
    exact h
  have hηu_L2_pos : 0 < ‖lInfToSupportedL2ND hX hr Subset.rfl η_u‖ := by
    have hpos : 0 < (2 ^ (-(α_s / 2)) * Real.sqrt (unitBallVol d * (r / 2) ^ d)) * 1 ^ (-α_s) :=
      mul_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
        (Real.sqrt_pos.mpr (mul_pos (unitBallVol_pos d) (by positivity))))
        (Real.rpow_pos_of_pos zero_lt_one _)
    exact lt_of_lt_of_le hpos hηu_L2_ge
  have hηu_ne : η_u ≠ 0 := by
    intro h0
    rw [h0, map_zero, norm_zero] at hηu_L2_pos
    exact lt_irrefl 0 hηu_L2_pos
  have hkM_pos : 0 < maxWavenumber k :=
    lt_of_lt_of_le (abs_pos.mpr hk0) (abs_le_maxWavenumber k 0)
  have hfac_pos : 0 < maxWavenumber k ^ 2 * rieszKernelConst d α_r r :=
    mul_pos (sq_pos_of_pos hkM_pos) (rieszKernelConst_pos hd1 hαrd hr)
  have hτ_pos : 0 < bornRegimeThresholdND (Fin 2) α_fup (1 / 2) :=
    bornRegimeThresholdND_pos (Fin 2) hα1 (by norm_num)
  obtain ⟨a_w, a_s, haw_pos, has_pos, hw_lt, hs_gt⟩ :=
    exists_scale_below_and_above_ND hfac_pos hηu_L2_pos hτ_pos hB
  let η_weak : LInfRd d X := ((a_w : ℝ) : ℂ) • η_u
  let η_strong : LInfRd d X := ((a_s : ℝ) : ℂ) • η_u
  have hscale_L2 : ∀ {a : ℝ}, 0 ≤ a →
      ‖lInfToSupportedL2ND hX hr Subset.rfl (((a : ℝ) : ℂ) • η_u)‖ =
        a * ‖lInfToSupportedL2ND hX hr Subset.rfl η_u‖ := fun {a} ha => by
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha]
  have hweak_born : IsInBornRegimeND k (α_r := α_r) hX hr Subset.rfl α_fup (1 / 2) η_weak := by
    unfold IsInBornRegimeND
    dsimp only [η_weak]
    rw [hscale_L2 haw_pos.le]
    exact hw_lt
  have hstrong_beyond : max B (bornRegimeThresholdND (Fin 2) α_fup (1 / 2)) <
      maxWavenumber k ^ 2 * rieszKernelConst d α_r r *
        ‖lInfToSupportedL2ND hX hr Subset.rfl η_strong‖ := by
    dsimp only [η_strong]
    rw [hscale_L2 has_pos.le]
    exact hs_gt
  obtain ⟨hsob_int_w, hsob_le_w⟩ := sobolev_smul_real_ND hX haw_pos.le η_u hsob_int_u hsob_le_u
  obtain ⟨hsob_int_s, hsob_le_s⟩ := sobolev_smul_real_ND hX has_pos.le η_u hsob_int_u hsob_le_u
  have hweak_agree :=
    (born_cgo_exact_fourier_agreement_ND hd k θ hαr0 hαrd hr hX Y hY Subset.rfl hnorm hα0 hα1
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hk0
      (by linarith : 2 * r < 2 * r + 1) hweak_born).1
  refine ⟨r, α_fup, hr, hα0, hα1, hnorm, hr_le1, η_weak, η_strong, a_w * S₀, a_s * S₀,
    smul_ne_zero (Complex.ofReal_ne_zero.mpr haw_pos.ne') hηu_ne,
    mul_nonneg haw_pos.le hS₀_nn, mul_nonneg has_pos.le hS₀_nn,
    hweak_born, hsob_int_w, hsob_le_w, hstrong_beyond, hsob_int_s, hsob_le_s,
    hweak_agree, fun {L c δ} hRL hc hδ0 hδle {T_tilde} hTmeas hnoise => ?_⟩
  obtain ⟨hmem, hbd⟩ := noisy_cgo_alessandrini_L2_log_stability_ND hd hX hr Subset.rfl hk0
    (norm_nonneg η_strong) hαs (mul_nonneg has_pos.le hS₀_nn) le_rfl hRL hc hδ0 hδle
    hsob_int_s hsob_le_s hTmeas hnoise
  exact ⟨hmem, hbd⟩

/-- **GRAND ALL-DIMENSION (`d ≥ 3`) HYBRID BORN–CGO CAPSTONE:**
For EVERY spatial dimension `d ≥ 3`, simultaneously certifies under standard Lean axioms only:
1. Universal two-regime closed-form recovery across ALL `η ∈ L^∞(X)` (`‖η‖ ∈ [0, ∞)` unrestricted):
   global Faddeev–Hähner CGO Fourier recovery everywhere + exact `O(n²)` multi-angle FUP Inverse
   Born recovery inside `IsInBornRegimeND`;
2. Exact joint uniqueness on both the Born–FUP overlap ball and all of `L^∞(X)`;
3. Constructive smooth `C_c^∞(B_r ⊂ ℝᵈ)` two-view super-Ewald regime-separation pair
   `(η_weak, η_strong)` beyond ANY prescribed Born-violation threshold `B > 0`;
4. Impossibility of ANY polynomial Hölder rate `O(δ^γ)` on `C_c^∞(B_R)` physical `S^{d-1} × S^{d-1}`
   far-field data (Mandache optimality of the logarithmic CGO rate in every dimension `d ≥ 3`). -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem global_hybrid_closedForm_ND_tomography_capstone {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 3 ≤ d) (k : ι → ℝ) (θ : ι → Rd d) {α_r R : ℝ} (hαr0 : 0 < α_r)
    (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R) {X : Set (Rd d)} (hX : MeasurableSet X)
    (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {α_fup ρ : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα0 : 0 < α_fup) (hα1 : α_fup < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {L c α_s B : ℝ} (hRL : 2 * R < L) (hc : 0 < c)
    (hαs : 0 < α_s) (hB : 0 < B) :
    let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k θ hαr0 hαrd hR hX Y hY hXsub
    let K := multiAnglePapoulisGerchbergCLMND hX Y hY (hnorm.trans_lt hα1)
    -- (1) Universal two-regime closed-form recovery for EVERY η ∈ L^∞(X)
    (∀ η : LInfRd d X,
      (∀ ξ : Rd d, Tendsto (fun s : ℝ =>
          ((k₀ ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformND hd hX hR hXsub k₀ η ξ s hRL)
        atTop (𝓝 (𝓕 (contrastExtND X η) ((2 * Real.pi)⁻¹ • ξ)))) ∧
      (IsInBornRegimeND k (α_r := α_r) hX hR hXsub α_fup ρ η →
        (S.invBornSum K (S.forwardMap (lInfToSupportedL2ND hX hR hXsub η)) : L2R d) =
          contrastExtL2ND hX hR hXsub η)) ∧
    -- (2) Joint uniqueness across Born overlap & global L^∞(X)
    ((∀ η₁ η₂ : LInfRd d X,
        IsInBornRegimeND k (α_r := α_r) hX hR hXsub α_fup ρ η₁ →
        IsInBornRegimeND k (α_r := α_r) hX hR hXsub α_fup ρ η₂ →
        (S.forwardMap (lInfToSupportedL2ND hX hR hXsub η₁) =
          S.forwardMap (lInfToSupportedL2ND hX hR hXsub η₂) ↔ η₁ = η₂)) ∧
      (∀ η₁ η₂ : LInfRd d X,
        ((∀ ξ : Rd d, ∀ᶠ s in atTop,
          cgoScatteringTransformND hd hX hR hXsub k₀ η₁ ξ s hRL =
            cgoScatteringTransformND hd hX hR hXsub k₀ η₂ ξ s hRL) ↔ η₁ = η₂))) ∧
    -- (3) Constructive smooth C_c^∞(B_r ⊂ ℝᵈ) two-view super-Ewald regime-separation pair
    (∀ (k2 : Fin 2 → ℝ) (θ2 : Fin 2 → Rd d), k2 0 ≠ 0 →
      let Y2 := twoViewBlindMaskND (by omega : 1 ≤ d) (maxWavenumber k2)
      let hY2 := measurableSet_twoViewBlindMaskND (by omega : 1 ≤ d) (maxWavenumber k2)
      ∃ (r α_f : ℝ) (hr : 0 < r) (_ : 0 < α_f) (_ : α_f < 1),
        let X2 : Set (Rd d) := Metric.closedBall (0 : Rd d) r
        let hX2 : MeasurableSet X2 := isClosed_closedBall.measurableSet
        r ≤ 1 ∧
        ‖spatialProj X2 hX2 * spectralProj (jointMask Y2) (measurableSet_jointMask Y2 hY2)‖ ≤ α_f ∧
        ∃ (η_weak η_strong : LInfRd d X2),
          η_weak ≠ 0 ∧
          IsInBornRegimeND k2 (α_r := α_r) hX2 hr Subset.rfl α_f (1 / 2) η_weak ∧
          max B (bornRegimeThresholdND (Fin 2) α_f (1 / 2)) <
            maxWavenumber k2 ^ 2 * rieszKernelConst d α_r r *
              ‖lInfToSupportedL2ND hX2 hr Subset.rfl η_strong‖) ∧
    -- (4) Mandache impossibility of ANY Hölder rate on C_c^∞(B_R) physical far-field data
    (∀ (ℛ : (Rd d → Rd d → ℂ) → L2R d) {C γ : ℝ}, 0 ≤ C → 0 < γ →
      ¬ (∀ M' : ℝ, max (2 * |k₀| / Real.pi + 1) 1 ≤ M' →
        ∀ δ : ℝ, (∀ ω θ' : Rd d, ‖ω‖ = 1 → ‖θ'‖ = 1 →
            ‖bornFarFieldND k₀ (contrastExtND (Metric.closedBall (0 : Rd d) R)
              (modulatedBumpLInfND (by omega : 1 ≤ d) hR α_s M')) ω θ'‖ ≤ δ) →
          max ‖ℛ (bornFarFieldND k₀ 0) - 0‖
              ‖ℛ (bornFarFieldND k₀ 0) -
                modulatedBumpL2ND (by omega : 1 ≤ d) hR α_s M'‖ ≤ C * δ ^ γ)) := by
  dsimp only
  obtain ⟨-, -, -, -, hno_hold⟩ :=
    no_holder_stability_for_compact_farField_ND (by omega : 1 ≤ d) k₀ hR hαs
  refine ⟨fun η => ?_, born_cgo_joint_uniqueness_ND hd k θ hαr0 hαrd hR hX Y hY hXsub hnorm hα0
    hα1 hρ0 hρ1 hk₀ hRL, fun k2 θ2 hk2 => ?_, hno_hold⟩
  · have hglob := global_two_regime_closedForm_ND_tomography hd k θ hαr0 hαrd hR hX Y hY hXsub
      hnorm hα0 hα1 hρ0 hρ1 hk₀ hRL hc η
    refine ⟨hglob.1, fun hBorn => ?_⟩
    exact (born_cgo_exact_fourier_agreement_ND hd k θ hαr0 hαrd hR hX Y hY hXsub hnorm hα0 hα1
      hρ0 hρ1 hk₀ hRL hBorn).1
  · obtain ⟨r, α_f, hr, hα0', hα1', hnorm', hr1, η_w, η_s, _, _, hne, _, _, hBw, _, _, hBs,
      _, _, _, _⟩ :=
      exists_smooth_twoView_superEwald_regime_separation_pair_ND hd k2 θ2 hk2 hαr0 hαrd hαs hB
    exact ⟨r, α_f, hr, hα0', hα1', hr1, hnorm', η_w, η_s, hne, hBw, hBs⟩

end SmoothRegimeSeparationND

end MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
