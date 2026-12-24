/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND

/-!
# Heterogeneous Multi-Angle Damped-to-Undamped 3D Helmholtz, Block-Diagonal Accretivity &
Two-Phase Vacuum-to-Undamped Beyond-Born Solver (`Step 44`)

Track A Central Spine **Step 44**: lifts Step 43 (`LimitingAbsorptionHelmholtz3DND`) to
**ARBITRARY HETEROGENEOUS MULTI-ANGLE / MULTI-WAVENUMBER** 3D scattering configurations
`(k_v : ι → ℝ, θ_v : ι → R3, γ_v : ι → ℝ, ω_v : ι → ℝ, Y : ι → Set R3)` AND chains Phase-1
vacuum-initialized damped frequency continuation directly into Phase-2 damping annealing to land on
**LITERAL UNDAMPED PHYSICAL 3D OUTGOING HELMHOLTZ** from **LITERAL VACUUM (`η = 0`)**!

## Main Results

1. **Heterogeneous Multi-Angle Damped-to-Undamped 3D Helmholtz System (`Section 1`):**
   - `multiAngleDampedAbsorptionVolumeBilin3D` & `multiAngleDampedAbsorptionSystem3D`: matches
     `multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub` **LITERALLY IDENTICALLY** at
     `γ_v = 0, ω_v = k_v`!
   - `norm_multiAngleDampedAbsorptionVolumeBilin3D_sub_damping_le` &
     `systemDist_multiAngleDampedAbsorptionSystem3D_damping_le`: global `O(‖γ₁ - γ₂‖)` operator
     Lipschitz bound `≤ maxWavenumber ω ^ 2 * ‖γ₁ - γ₂‖ * √(R³ / (12 π))`.
   - `multiAngleDampingAnnealingSystem3D` (`γ_v(t) = (1 - t) * γ_max v`, `t ∈ [0, 1]`) and
     `dampedPhysicalFreqScaledSystem3D` (`ω(s) = s * k` at `γ_max > 0`, joining literally at
     `s = 1` with `dampingAnnealingSystem3D ... 0`!).

2. **Exact Block-Diagonal Invertibility, Unconditional Multi-Angle Accretivity & Closed-Form
   Multi-Angle Distorted-Born Left Inverses (`Section 2`):**
   - `blockDiag_pi_LInfR3_isUnit_iff`, `isUnit_multiAngleDampedAbsorptionSystem3D_iff`, and
     `resolventTotalField_multiAngleDampedAbsorptionSystem3D_apply`: exact equivalence between
     coupled multi-angle non-resonance and view-by-view non-resonance, with exact per-view
     wavefield identity!
   - `isUnit_multiAngleDampedAbsorptionSystem3D_of_absorbing`: **UNCONDITIONAL** beyond-Born
     non-resonance for EVERY absorbing contrast `η = i σ` (`σ ≥ 0`), EVERY `k_v > 0`, EVERY
     `γ_v > 0`, EVERY `ω_v`, and EVERY distinct set of angles `θ_v`!
   - `isUnit_multiAngleDampedAbsorptionSystem3D_of_passive_quadrant`: **UNCONDITIONAL** beyond-Born
     non-resonance for EVERY passive-quadrant contrast `η = (-a + i b) σ` (`a, b ≥ 0`, `σ ≥ 0`)
     whenever `∀ v, 0 < k_v v ∧ k_v v ≤ γ_v v`!
   - `exists_distortedBorn_leftInv_multiAngleDampedAbsorption3D_of_view_contraction`: exact
     closed-form left inverse to `distortedBornDeriv` across ALL `γ_v : ι → ℝ` (including literal
     undamped `γ_v = 0`!) whenever ANY single view `v₀` satisfies `‖P_X P_{Y v₀}‖ < 1` and
     nonvanishing `u v₀`!

3. **Heterogeneous Multi-Angle Limiting Absorption Principle (`γ_v → 0⁺`) (`Section 3`):**
   - `MultiAngleDampedHelmholtz3DPhysicalCert`: simultaneous multi-view whole-space distributional
     damped 3D Helmholtz PDE + exact `O(e^{-γ_v (r - R)} / r²)` complex-wavenumber Laplace–Fourier
     far-field limit in EVERY view `v : ι` and EVERY direction `ω_dir ∈ S²`.
   - `multiAngle_limiting_absorption_beyondBorn_3D` & `multiAngle_limiting_absorption_dbim_tube`:
     for ANY arbitrarily strong non-resonant undamped multi-angle contrast `η_*` (**ZERO Born
     smallness!**), certifies literal `Helmholtz3DBeyondBornPhysicalWavefieldCert k_v θ_v`,
     uniform `O(‖γ‖)` non-resonance, total-wavefield, forward-map, AND per-view far-field amplitude
     convergence as `γ → 0` in `{γ : ι → ℝ | ∀ v, 0 ≤ γ v}`, plus multi-angle DBIM tube transfer!

4. **Heterogeneous Multi-Angle Damping Annealing & CROWN Two-Phase Vacuum-to-Undamped Solver
   (`Section 4`):**
   - `norm_spatialArrayLepskiiSensorSynthND_sub_multiAngleMaskedSource_3D_le`: raw Cartesian
     spatial point-sensor-array DFT Lepskii synthesis for arbitrary heterogeneous `(k_v, θ_v, u_v)`.
   - `multiAngle_dampingAnnealing_spatialArray_to_undamped_helmholtz3D` &
     `multiAngle_absorbing_dampingAnnealing_to_undamped_helmholtz3D`: full heterogeneous damping
     annealing (`γ_v(t) = (1 - t) * γ_max v → 0`) from raw spatial point-sensor DFTs into literal
     undamped `Helmholtz3DBeyondBornPhysicalWavefieldCert k_v θ_v`!
   - `twoPhase_vacuum_to_undamped_helmholtz3D_absorbing_solver`: **ZERO initial guess `η_init`
     near `η_*`! ZERO Born smallness! ZERO non-resonance hypothesis at any `γ > 0`! ZERO `K_t`
     hypothesis anywhere!** Chains Phase 1 (frequency sweep `ω = s * k`, `s : 0 → 1` at `γ_max`
     starting from literal vacuum via `K_multi`) directly into Phase 2 (damping annealing
     `γ(t) = (1 - t) * γ_max → 0` at `ω = k`), delivering a finite-dimensional `V_{K₂}` recovery
     of **literal undamped physical 3D outgoing Helmholtz** from raw spatial point-sensor arrays!
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Complex Filter Topology Set FourierTransform Metric Laplacian
open scoped ENNReal NNReal ComplexConjugate Pointwise RealInnerProductSpace SchwartzMap

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND
open MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND
open MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND
open MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND
open MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND
open MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND
open MathlibExt.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND
open MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND
open MathlibExt.Analysis.Scattering.AdaptiveStage2DiscrepancyStoppingND
open MathlibExt.Analysis.Scattering.FullyDiscreteStage2SensorArrayND
open MathlibExt.Analysis.Scattering.SpatialSensorArrayDFTTomographyND
open MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND
open MathlibExt.Analysis.Scattering.HomotopyContinuationBeyondBornPathND
open MathlibExt.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND
open MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND
open MathlibExt.Analysis.Scattering.SpatialArrayMultiFrequencyContinuationND
open MathlibExt.Analysis.Scattering.FiniteDimGalerkinMultiFreqContinuationND
open MathlibExt.Analysis.Scattering.AdaptiveMultiFreqDiscrepancyContinuationND
open MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND
open MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND
open MathlibExt.Analysis.Scattering.SpatialArrayDampedHelmholtzZeroHypND
open MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND

namespace MathlibExt.Analysis.Scattering.MultiAngleDampedHelmholtzZeroHypND

/-!
## Section 1: Heterogeneous Multi-Angle Damped-to-Undamped 3D Helmholtz Operator & Lipschitz Bounds
-/

section MultiAngleDampedAbsorptionOperator

/-- **Heterogeneous Multi-Angle / Multi-Wavenumber Damped-to-Undamped 3D Helmholtz Bilinear Volume
Propagator** on `SupportedL2 X hX →L[ℂ] (ι → LInfR3 X) →L[ℂ] (ι → LInfR3 X)`:
in each view `j : ι`, applies `dampedAbsorptionVolumeBilin3D (k j) hX hR hXsub (γ j) (ω j)`. -/
def multiAngleDampedAbsorptionVolumeBilin3D {ι : Type*} [Fintype ι] (k γ ω : ι → ℝ)
    {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    SupportedL2 X hX →L[ℂ] (ι → LInfR3 X) →L[ℂ] (ι → LInfR3 X) :=
  LinearMap.mkContinuous
    { toFun := fun η =>
        ContinuousLinearMap.pi fun j =>
          (dampedAbsorptionVolumeBilin3D (k j) hX hR hXsub (γ j) (ω j) η).comp
            (ContinuousLinearMap.proj j)
      map_add' := fun η₁ η₂ => by
        ext1 u; ext1 j
        simp [map_add]
      map_smul' := fun c η => by
        ext1 u; ext1 j
        simp [map_smul] }
    (maxWavenumber ω ^ 2 * Real.sqrt (R / (2 * Real.pi)))
    fun η => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      change ‖fun j : ι =>
          dampedAbsorptionVolumeBilin3D (k j) hX hR hXsub (γ j) (ω j) η (u j)‖ ≤ _
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      have hG := norm_dampedAbsorptionVolumeBilin3D_le (k j) hX hR hXsub (γ j) (ω j)
      have hωj : ω j ^ 2 ≤ maxWavenumber ω ^ 2 := sq_le_maxWavenumber_sq ω j
      have huj : ‖u j‖ ≤ ‖u‖ := norm_le_pi_norm u j
      calc ‖dampedAbsorptionVolumeBilin3D (k j) hX hR hXsub (γ j) (ω j) η (u j)‖
          ≤ ‖dampedAbsorptionVolumeBilin3D (k j) hX hR hXsub (γ j) (ω j) η‖ * ‖u j‖ :=
            (dampedAbsorptionVolumeBilin3D (k j) hX hR hXsub (γ j) (ω j) η).le_opNorm (u j)
        _ ≤ (‖dampedAbsorptionVolumeBilin3D (k j) hX hR hXsub (γ j) (ω j)‖ * ‖η‖) * ‖u‖ := by
            gcongr
            exact (dampedAbsorptionVolumeBilin3D (k j) hX hR hXsub (γ j) (ω j)).le_opNorm η
        _ ≤ (ω j ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖) * ‖u‖ := by gcongr
        _ ≤ (maxWavenumber ω ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖) * ‖u‖ := by gcongr

theorem multiAngleDampedAbsorptionVolumeBilin3D_apply {ι : Type*} [Fintype ι] (k γ ω : ι → ℝ)
    {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (u : ι → LInfR3 X) (j : ι) :
    multiAngleDampedAbsorptionVolumeBilin3D k γ ω hX hR hXsub η u j =
      dampedAbsorptionVolumeBilin3D (k j) hX hR hXsub (γ j) (ω j) η (u j) := rfl

theorem norm_multiAngleDampedAbsorptionVolumeBilin3D_le {ι : Type*} [Fintype ι] (k γ ω : ι → ℝ)
    {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    ‖multiAngleDampedAbsorptionVolumeBilin3D k γ ω hX hR hXsub‖ ≤
      maxWavenumber ω ^ 2 * Real.sqrt (R / (2 * Real.pi)) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- **Exact Undamped Multi-Angle Identification at `γ = 0, ω = k`:**
`multiAngleDampedAbsorptionVolumeBilin3D k 0 k = multiAngleVolumeBilin k` literally! -/
theorem multiAngleDampedAbsorptionVolumeBilin3D_zero_eq {ι : Type*} [Fintype ι] (k : ι → ℝ)
    {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    multiAngleDampedAbsorptionVolumeBilin3D k (fun _ => 0) k hX hR hXsub =
      multiAngleVolumeBilin k hX hR hXsub := by
  apply ContinuousLinearMap.ext; intro η
  apply ContinuousLinearMap.ext; intro u
  funext j
  rw [multiAngleDampedAbsorptionVolumeBilin3D_apply, multiAngleVolumeBilin_apply,
    dampedAbsorptionVolumeBilin3D_zero_eq_helmholtz]

/-- **Global `O(‖γ₁ - γ₂‖)` Lipschitz Continuity of Multi-Angle 3D Helmholtz in Damping `γ`:**
`‖G(γ₁) - G(γ₂)‖ ≤ maxWavenumber ω ^ 2 * ‖γ₁ - γ₂‖ * √(R³ / (12 π))`. -/
theorem norm_multiAngleDampedAbsorptionVolumeBilin3D_sub_damping_le {ι : Type*} [Fintype ι]
    (k γ₁ γ₂ ω : ι → ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    ‖multiAngleDampedAbsorptionVolumeBilin3D k γ₁ ω hX hR hXsub -
        multiAngleDampedAbsorptionVolumeBilin3D k γ₂ ω hX hR hXsub‖ ≤
      maxWavenumber ω ^ 2 * ‖γ₁ - γ₂‖ * Real.sqrt (R ^ 3 / (12 * Real.pi)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
  rw [sub_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  rw [sub_apply]
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  rw [Pi.sub_apply, multiAngleDampedAbsorptionVolumeBilin3D_apply,
    multiAngleDampedAbsorptionVolumeBilin3D_apply]
  have hdiff : dampedAbsorptionVolumeBilin3D (k j) hX hR hXsub (γ₁ j) (ω j) η (u j) -
        dampedAbsorptionVolumeBilin3D (k j) hX hR hXsub (γ₂ j) (ω j) η (u j) =
      ((dampedAbsorptionVolumeBilin3D (k j) hX hR hXsub (γ₁ j) (ω j) -
        dampedAbsorptionVolumeBilin3D (k j) hX hR hXsub (γ₂ j) (ω j)) η) (u j) := by
    simp [sub_apply]
  rw [hdiff]
  have hG := norm_dampedAbsorptionVolumeBilin3D_sub_damping_le (k j) hX hR hXsub (γ₁ j) (γ₂ j) (ω j)
  have hωj : ω j ^ 2 ≤ maxWavenumber ω ^ 2 := sq_le_maxWavenumber_sq ω j
  have hγj : |γ₁ j - γ₂ j| ≤ ‖γ₁ - γ₂‖ := by
    simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (γ₁ - γ₂) j
  have huj : ‖u j‖ ≤ ‖u‖ := norm_le_pi_norm u j
  calc ‖((dampedAbsorptionVolumeBilin3D (k j) hX hR hXsub (γ₁ j) (ω j) -
          dampedAbsorptionVolumeBilin3D (k j) hX hR hXsub (γ₂ j) (ω j)) η) (u j)‖
      ≤ ‖(dampedAbsorptionVolumeBilin3D (k j) hX hR hXsub (γ₁ j) (ω j) -
          dampedAbsorptionVolumeBilin3D (k j) hX hR hXsub (γ₂ j) (ω j)) η‖ * ‖u j‖ :=
        ((dampedAbsorptionVolumeBilin3D (k j) hX hR hXsub (γ₁ j) (ω j) -
          dampedAbsorptionVolumeBilin3D (k j) hX hR hXsub (γ₂ j) (ω j)) η).le_opNorm (u j)
    _ ≤ (‖dampedAbsorptionVolumeBilin3D (k j) hX hR hXsub (γ₁ j) (ω j) -
          dampedAbsorptionVolumeBilin3D (k j) hX hR hXsub (γ₂ j) (ω j)‖ * ‖η‖) * ‖u‖ := by
        gcongr
        exact (dampedAbsorptionVolumeBilin3D (k j) hX hR hXsub (γ₁ j) (ω j) -
          dampedAbsorptionVolumeBilin3D (k j) hX hR hXsub (γ₂ j) (ω j)).le_opNorm η
    _ ≤ (ω j ^ 2 * |γ₁ j - γ₂ j| * Real.sqrt (R ^ 3 / (12 * Real.pi)) * ‖η‖) * ‖u‖ := by gcongr
    _ ≤ (maxWavenumber ω ^ 2 * ‖γ₁ - γ₂‖ * Real.sqrt (R ^ 3 / (12 * Real.pi)) * ‖η‖) * ‖u‖ := by
        gcongr

/-- **Heterogeneous Multi-Angle / Multi-Wavenumber Damped-to-Undamped 3D Helmholtz System:**
couples arbitrarily many distinct views `(k j, θ j, γ j, ω j, Y j)` into ONE Banach
`LippmannSchwingerSystem` on `(SupportedL2 X hX, ι → LInfR3 X, ι → L2R 3)`.
Matches `multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub` literally identically at `γ = 0, ω = k`!
-/
def multiAngleDampedAbsorptionSystem3D {ι : Type*} [Fintype ι] (k : ι → ℝ) (θ : ι → R3)
    (γ ω : ι → ℝ) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    LippmannSchwingerSystem ℂ (SupportedL2 X hX) (ι → LInfR3 X) (ι → L2R 3) where
  G := multiAngleDampedAbsorptionVolumeBilin3D k γ ω hX hR hXsub
  M := multiAngleMeasBilin k θ hX Y hY
  u₀ := multiAngleIncidentWave k θ X

theorem multiAngleDampedAbsorptionSystem3D_zero_eq {ι : Type*} [Fintype ι] (k : ι → ℝ)
    (θ : ι → R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    multiAngleDampedAbsorptionSystem3D k θ (fun _ => 0) k hX Y hY hR hXsub =
      multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub := by
  unfold multiAngleDampedAbsorptionSystem3D multiAngleHelmholtz3DSystem
  congr 1
  exact multiAngleDampedAbsorptionVolumeBilin3D_zero_eq k hX hR hXsub

theorem systemDist_multiAngleDampedAbsorptionSystem3D_damping_le {ι : Type*} [Fintype ι]
    (k : ι → ℝ) (θ : ι → R3) (γ₁ γ₂ ω : ι → ℝ) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    systemDist (multiAngleDampedAbsorptionSystem3D k θ γ₁ ω hX Y hY hR hXsub)
        (multiAngleDampedAbsorptionSystem3D k θ γ₂ ω hX Y hY hR hXsub) ≤
      maxWavenumber ω ^ 2 * ‖γ₁ - γ₂‖ * Real.sqrt (R ^ 3 / (12 * Real.pi)) := by
  rw [systemDist_le_iff]
  refine ⟨norm_multiAngleDampedAbsorptionVolumeBilin3D_sub_damping_le k γ₁ γ₂ ω hX hR hXsub, ?_, ?_⟩
  · have hM0 : ‖(multiAngleDampedAbsorptionSystem3D k θ γ₁ ω hX Y hY hR hXsub).M -
        (multiAngleDampedAbsorptionSystem3D k θ γ₂ ω hX Y hY hR hXsub).M‖ ≤ 0 :=
      le_of_forall_pos_le_add fun ε hε => by
        rw [zero_add]
        exact (norm_sub_self_lt (multiAngleMeasBilin k θ hX Y hY) hε).le
    exact hM0.trans (by positivity)
  · have hu0 : ‖(multiAngleDampedAbsorptionSystem3D k θ γ₁ ω hX Y hY hR hXsub).u₀ -
        (multiAngleDampedAbsorptionSystem3D k θ γ₂ ω hX Y hY hR hXsub).u₀‖ = 0 := by
      change ‖multiAngleIncidentWave k θ X - multiAngleIncidentWave k θ X‖ = 0
      rw [sub_self, norm_zero]
    rw [hu0]; positivity

/-- Heterogeneous multi-angle damping-annealing path `t ↦ S ((1 - t) • γ_max, k)` from `γ_max` at
`t = 0` continuously into literal undamped `multiAngleHelmholtz3DSystem k θ` at `t = 1`. -/
def multiAngleDampingAnnealingSystem3D {ι : Type*} [Fintype ι] (k : ι → ℝ) (θ : ι → R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (γ_max : ι → ℝ) (t : ℝ) :
    LippmannSchwingerSystem ℂ (SupportedL2 X hX) (ι → LInfR3 X) (ι → L2R 3) :=
  multiAngleDampedAbsorptionSystem3D k θ (fun j => (1 - t) * γ_max j) k hX Y hY hR hXsub

theorem multiAngleDampingAnnealingSystem3D_one_eq {ι : Type*} [Fintype ι] (k : ι → ℝ)
    (θ : ι → R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (γ_max : ι → ℝ) :
    multiAngleDampingAnnealingSystem3D k θ hX Y hY hR hXsub γ_max 1 =
      multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub := by
  unfold multiAngleDampingAnnealingSystem3D
  have hzero : (fun j : ι => (1 - (1 : ℝ)) * γ_max j) = (fun _ => (0 : ℝ)) := by
    funext j; ring
  rw [hzero]
  exact multiAngleDampedAbsorptionSystem3D_zero_eq k θ hX Y hY hR hXsub

theorem continuousOnSystem_multiAngleDampingAnnealingSystem3D {ι : Type*} [Fintype ι]
    (k : ι → ℝ) (θ : ι → R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (γ_max : ι → ℝ) :
    ContinuousOnSystem (multiAngleDampingAnnealingSystem3D k θ hX Y hY hR hXsub γ_max)
      (Set.Icc (0 : ℝ) 1) := by
  intro t _ ε hε
  let L_c : ℝ := maxWavenumber k ^ 2 * ‖γ_max‖ * Real.sqrt (R ^ 3 / (12 * Real.pi)) + 1
  have hL_pos : 0 < L_c := by dsimp only [L_c]; positivity
  refine ⟨ε / L_c, by positivity, fun r _ hrt => ?_⟩
  have hdist := systemDist_multiAngleDampedAbsorptionSystem3D_damping_le k θ
    (fun j => (1 - r) * γ_max j) (fun j => (1 - t) * γ_max j) k hX Y hY hR hXsub
  have hnorm_diff : ‖(fun j => (1 - r) * γ_max j) - (fun j => (1 - t) * γ_max j)‖ ≤
      |r - t| * ‖γ_max‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have heq : (1 - r) * γ_max j - (1 - t) * γ_max j = -(r - t) * γ_max j := by ring
    rw [heq, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm γ_max j) (abs_nonneg _)
  calc systemDist (multiAngleDampingAnnealingSystem3D k θ hX Y hY hR hXsub γ_max r)
        (multiAngleDampingAnnealingSystem3D k θ hX Y hY hR hXsub γ_max t)
      ≤ maxWavenumber k ^ 2 *
          ‖(fun j => (1 - r) * γ_max j) - (fun j => (1 - t) * γ_max j)‖ *
          Real.sqrt (R ^ 3 / (12 * Real.pi)) := hdist
    _ ≤ maxWavenumber k ^ 2 * (|r - t| * ‖γ_max‖) * Real.sqrt (R ^ 3 / (12 * Real.pi)) := by
        gcongr
    _ = (maxWavenumber k ^ 2 * ‖γ_max‖ * Real.sqrt (R ^ 3 / (12 * Real.pi))) * |r - t| := by ring
    _ ≤ L_c * |r - t| :=
        mul_le_mul_of_nonneg_right (by dsimp only [L_c]; linarith) (abs_nonneg _)
    _ < L_c * (ε / L_c) := mul_lt_mul_of_pos_left hrt hL_pos
    _ = ε := mul_div_cancel₀ ε hL_pos.ne'

/-- **Physical-Wavenumber Frequency-Scaled Damped 3D Helmholtz System (`ω(s) = s * k` at `γ > 0`):**
joins literally at `s = 1` with `dampedAbsorptionHelmholtz3DSystem k θ ... γ` (and with
`dampingAnnealingSystem3D k θ ... γ 0`) so Phase 1 (vacuum → physical wavenumber at `γ`) hands off
continuously with ZERO model jump into Phase 2 (`γ → 0` damping annealing)! -/
def dampedPhysicalFreqScaledSystem3D {ι : Type*} [Fintype ι] {k γ R : ℝ} (hγ : 0 < γ)
    (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (s : ℝ) :
    LippmannSchwingerSystem ℂ (SupportedL2 X hX) (LInfR3 X) (ι → L2R 3) :=
  multiDetectorDampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub (s * k)

theorem dampedPhysicalFreqScaledSystem3D_one_eq_dampingAnnealing_zero {ι : Type*} [Fintype ι]
    {k γ R : ℝ} (hγ : 0 < γ) (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    dampedPhysicalFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub 1 =
      dampingAnnealingSystem3D k θ hX Y hY hR hXsub γ 0 := by
  unfold dampedPhysicalFreqScaledSystem3D dampingAnnealingSystem3D
  rw [one_mul, sub_zero, one_mul]
  exact (dampedAbsorptionHelmholtz3DSystem_pos_eq k hγ θ hX Y hY hR hXsub).symm

theorem continuousOnSystem_dampedPhysicalFreqScaledSystem3D {ι : Type*} [Fintype ι]
    {k γ R : ℝ} (hγ : 0 < γ) (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    ContinuousOnSystem (dampedPhysicalFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub)
      (Set.Icc (0 : ℝ) 1) := by
  intro t ht ε hε
  let C₀ : ℝ := k ^ 2 * Real.sqrt (R / (2 * Real.pi))
  have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  refine ⟨ε / (2 * (C₀ + 1)), by positivity, fun r hr hrt => ?_⟩
  have hG_lt : ‖(dampedPhysicalFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub r).G -
      (dampedPhysicalFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub t).G‖ < ε := by
    have hbd := norm_dampedHelmholtzVolumeBilin3D_sub_le (k := k) hγ hX hR hXsub (r * k) (t * k)
    have hsq : |(r * k) ^ 2 - (t * k) ^ 2| = k ^ 2 * |r ^ 2 - t ^ 2| := by
      have heq : (r * k) ^ 2 - (t * k) ^ 2 = k ^ 2 * (r ^ 2 - t ^ 2) := by ring
      rw [heq, abs_mul, abs_of_nonneg (sq_nonneg k)]
    have hfac : |r ^ 2 - t ^ 2| ≤ 2 * |r - t| := by
      have heq : r ^ 2 - t ^ 2 = (r + t) * (r - t) := by ring
      rw [heq, abs_mul, abs_of_nonneg (by linarith only [ht.1, hr.1])]
      exact mul_le_mul_of_nonneg_right (by linarith only [ht.2, hr.2]) (abs_nonneg _)
    have hstep : |(r * k) ^ 2 - (t * k) ^ 2| * Real.sqrt (R / (2 * Real.pi)) ≤
        2 * |r - t| * C₀ := by
      rw [hsq]
      calc k ^ 2 * |r ^ 2 - t ^ 2| * Real.sqrt (R / (2 * Real.pi))
          ≤ k ^ 2 * (2 * |r - t|) * Real.sqrt (R / (2 * Real.pi)) := by gcongr
        _ = 2 * |r - t| * C₀ := by dsimp only [C₀]; ring
    have hlt : 2 * |r - t| * C₀ < ε := by
      have h1 : 2 * |r - t| * C₀ ≤ 2 * |r - t| * (C₀ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only) (by positivity)
      have h2 : 2 * |r - t| * (C₀ + 1) < 2 * (ε / (2 * (C₀ + 1))) * (C₀ + 1) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hrt two_pos) (by positivity)
      have h3 : 2 * (ε / (2 * (C₀ + 1))) * (C₀ + 1) = ε := by
        have hne : (C₀ + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hne]
      linarith only [h1, h2, h3]
    exact hbd.trans_lt (hstep.trans_lt hlt)
  have hM_lt : ‖(dampedPhysicalFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub r).M -
      (dampedPhysicalFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub t).M‖ < ε :=
    norm_sub_self_lt (multiDetectorMaskedMeasBilin k θ hX Y hY) hε
  have hu_lt : ‖(dampedPhysicalFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub r).u₀ -
      (dampedPhysicalFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub t).u₀‖ < ε :=
    norm_sub_self_lt (incidentPlaneWave k θ X) hε
  unfold systemDist
  exact max_lt (max_lt hG_lt hM_lt) hu_lt

end MultiAngleDampedAbsorptionOperator

/-!
## Section 2: Exact Block-Diagonal Invertibility, Unconditional Multi-Angle Accretivity &
Closed-Form Multi-Angle Distorted-Born Left Inverses
-/

section BlockDiagonalAccretiveNonResonance

private def piSingleLInfR3 {ι : Type*} [DecidableEq ι] {X : Set R3} (j : ι) :
    LInfR3 X →L[ℂ] (ι → LInfR3 X) :=
  ContinuousLinearMap.pi fun i => if i = j then ContinuousLinearMap.id ℂ (LInfR3 X) else 0

private theorem piSingleLInfR3_apply_self {ι : Type*} [DecidableEq ι] {X : Set R3}
    (j : ι) (v : LInfR3 X) : piSingleLInfR3 j v j = v := by
  simp [piSingleLInfR3]

private theorem piSingleLInfR3_apply_ne {ι : Type*} [DecidableEq ι] {X : Set R3}
    {i j : ι} (hij : i ≠ j) (v : LInfR3 X) : piSingleLInfR3 j v i = 0 := by
  simp [piSingleLInfR3, hij]

/-- **Exact Block-Diagonal Invertibility Equivalence on `ι → LInfR3 X`:**
a block-diagonal bounded linear operator `B u j = A j (u j)` is invertible iff every block `A j`
is invertible, and its inverse acts blockwise as `(B⁻¹ u) j = (A j)⁻¹ (u j)`! -/
theorem blockDiag_pi_LInfR3_isUnit_iff {ι : Type*} {X : Set R3}
    (A : ι → (LInfR3 X →L[ℂ] LInfR3 X))
    (B : (ι → LInfR3 X) →L[ℂ] (ι → LInfR3 X))
    (hB : ∀ (u : ι → LInfR3 X) (j : ι), B u j = A j (u j)) :
    IsUnit B ↔ ∀ j : ι, IsUnit (A j) := by
  classical
  constructor
  · intro hunit j
    let R : (ι → LInfR3 X) →L[ℂ] (ι → LInfR3 X) := Ring.inverse B
    have hLB : R * B = 1 := Ring.inverse_mul_cancel B hunit
    have hRB : B * R = 1 := Ring.mul_inverse_cancel B hunit
    let ιj : LInfR3 X →L[ℂ] (ι → LInfR3 X) := piSingleLInfR3 j
    let Rj : LInfR3 X →L[ℂ] LInfR3 X := (ContinuousLinearMap.proj j).comp (R.comp ιj)
    have hBι : ∀ v : LInfR3 X, B (ιj v) = ιj (A j v) := fun v => by
      funext i
      rw [hB]
      by_cases hij : i = j
      · subst hij; simp [ιj, piSingleLInfR3_apply_self]
      · simp [ιj, piSingleLInfR3_apply_ne hij]
    have hL_j : Rj * A j = 1 := by
      apply ContinuousLinearMap.ext; intro v
      change R (ιj (A j v)) j = v
      rw [← hBι v]
      have h1 := DFunLike.congr_fun hLB (ιj v)
      have h2 : R (B (ιj v)) j = ιj v j := congrFun h1 j
      simpa [ιj, piSingleLInfR3_apply_self] using h2
    have hR_j : A j * Rj = 1 := by
      apply ContinuousLinearMap.ext; intro v
      change A j (R (ιj v) j) = v
      rw [← hB (R (ιj v)) j]
      have h1 := DFunLike.congr_fun hRB (ιj v)
      have h2 : B (R (ιj v)) j = ιj v j := congrFun h1 j
      simpa [ιj, piSingleLInfR3_apply_self] using h2
    exact ⟨⟨A j, Rj, hR_j, hL_j⟩, rfl⟩
  · intro hall
    let R_m : (ι → LInfR3 X) →L[ℂ] (ι → LInfR3 X) :=
      ContinuousLinearMap.pi fun j => (Ring.inverse (A j)).comp (ContinuousLinearMap.proj j)
    have hL : R_m * B = 1 := by
      apply ContinuousLinearMap.ext; intro u; funext j
      change Ring.inverse (A j) (B u j) = u j
      rw [hB u j]
      exact DFunLike.congr_fun (Ring.inverse_mul_cancel (A j) (hall j)) (u j)
    have hR : B * R_m = 1 := by
      apply ContinuousLinearMap.ext; intro u; funext j
      change B (R_m u) j = u j
      rw [hB (R_m u) j]
      exact DFunLike.congr_fun (Ring.mul_inverse_cancel (A j) (hall j)) (u j)
    exact ⟨⟨B, R_m, hR, hL⟩, rfl⟩

/-- Exact blockwise inverse action of a block-diagonal operator on `ι → LInfR3 X`. -/
theorem blockDiag_pi_LInfR3_inverse_apply {ι : Type*} {X : Set R3}
    (A : ι → (LInfR3 X →L[ℂ] LInfR3 X))
    (B : (ι → LInfR3 X) →L[ℂ] (ι → LInfR3 X))
    (hB : ∀ (u : ι → LInfR3 X) (j : ι), B u j = A j (u j))
    (hall : ∀ j : ι, IsUnit (A j)) (u : ι → LInfR3 X) (j : ι) :
    Ring.inverse B u j = Ring.inverse (A j) (u j) := by
  let R_m : (ι → LInfR3 X) →L[ℂ] (ι → LInfR3 X) :=
    ContinuousLinearMap.pi fun i => (Ring.inverse (A i)).comp (ContinuousLinearMap.proj i)
  have hL : R_m * B = 1 := by
    apply ContinuousLinearMap.ext; intro w; funext i
    change Ring.inverse (A i) (B w i) = w i
    rw [hB w i]
    exact DFunLike.congr_fun (Ring.inverse_mul_cancel (A i) (hall i)) (w i)
  have hR : B * R_m = 1 := by
    apply ContinuousLinearMap.ext; intro w; funext i
    change B (R_m w) i = w i
    rw [hB (R_m w) i]
    exact DFunLike.congr_fun (Ring.mul_inverse_cancel (A i) (hall i)) (w i)
  let u_m : ((ι → LInfR3 X) →L[ℂ] (ι → LInfR3 X))ˣ := ⟨B, R_m, hR, hL⟩
  have hinv : Ring.inverse B = R_m := Ring.inverse_unit u_m
  rw [hinv]
  rfl

/-- Single-view damped-to-undamped 3D Helmholtz system for view `(k, θ, γ, ω, Y)`. -/
def singleViewDampedAbsorptionSystem3D (k : ℝ) (θ : R3) (γ ω : ℝ) {X : Set R3}
    (hX : MeasurableSet X) (Y : Set R3) (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    LippmannSchwingerSystem ℂ (SupportedL2 X hX) (LInfR3 X) (L2R 3) where
  G := dampedAbsorptionVolumeBilin3D k hX hR hXsub γ ω
  M := helmholtzMaskedMeasBilin k θ hX hY
  u₀ := incidentPlaneWave k θ X

/-- **Exact Coupled-to-Per-View Non-Resonance Equivalence** for heterogeneous multi-angle 3D
Helmholtz: `IsUnit (1 - S_multi.G η) ↔ ∀ j, IsUnit (1 - G_j η)`! -/
theorem isUnit_multiAngleDampedAbsorptionSystem3D_iff {ι : Type*} [Fintype ι]
    (k : ι → ℝ) (θ : ι → R3) (γ ω : ι → ℝ) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) :
    IsUnit (1 - (multiAngleDampedAbsorptionSystem3D k θ γ ω hX Y hY hR hXsub).G η) ↔
      ∀ j : ι, IsUnit (1 - dampedAbsorptionVolumeBilin3D (k j) hX hR hXsub (γ j) (ω j) η) :=
  blockDiag_pi_LInfR3_isUnit_iff
    (fun j => 1 - dampedAbsorptionVolumeBilin3D (k j) hX hR hXsub (γ j) (ω j) η)
    (1 - (multiAngleDampedAbsorptionSystem3D k θ γ ω hX Y hY hR hXsub).G η)
    (fun _ _ => rfl)

/-- **Exact Per-View Total Wavefield Identity** for heterogeneous multi-angle 3D Helmholtz:
each view `j`'s coupled total wavefield equals the single-view total wavefield! -/
theorem resolventTotalField_multiAngleDampedAbsorptionSystem3D_apply {ι : Type*} [Fintype ι]
    (k : ι → ℝ) (θ : ι → R3) (γ ω : ι → ℝ) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hunit : IsUnit (1 - (multiAngleDampedAbsorptionSystem3D k θ γ ω hX Y hY hR hXsub).G η))
    (j : ι) :
    resolventTotalField (multiAngleDampedAbsorptionSystem3D k θ γ ω hX Y hY hR hXsub) η j =
      resolventTotalField
        (singleViewDampedAbsorptionSystem3D (k j) (θ j) (γ j) (ω j) hX (Y j) (hY j) hR hXsub) η :=
by
  have hall := (isUnit_multiAngleDampedAbsorptionSystem3D_iff k θ γ ω hX Y hY hR hXsub η).mp hunit
  unfold resolventTotalField lsResolvent
  exact blockDiag_pi_LInfR3_inverse_apply
    (fun i => 1 - dampedAbsorptionVolumeBilin3D (k i) hX hR hXsub (γ i) (ω i) η)
    (1 - (multiAngleDampedAbsorptionSystem3D k θ γ ω hX Y hY hR hXsub).G η)
    (fun _ _ => rfl) hall (multiAngleIncidentWave k θ X) j

private theorem isUnit_one_sub_bilin_congr {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup U] [NormedSpace ℂ U] {G₁ G₂ : E →L[ℂ] U →L[ℂ] U} {η₁ η₂ : E}
    (hG : G₁ = G₂) (hη : η₁ = η₂) (h : IsUnit (1 - G₂ η₂)) : IsUnit (1 - G₁ η₁) := by
  subst hG; subst hη; exact h

/-- **UNCONDITIONAL MULTI-ANGLE BEYOND-BORN NON-RESONANCE FOR ABSORBING MEDIA (`η = i σ`,
`∀ j, 0 < k j ∧ 0 < γ j`, ZERO BORN SMALLNESS!):**
every absorbing contrast `η = i σ` (`σ ≥ 0` a.e., arbitrarily huge `‖σ‖`!) is unconditionally
non-resonant simultaneously across ALL heterogeneous wavenumbers `k_j > 0`, dampings `γ_j > 0`,
illuminations `θ_j`, and couplings `ω_j`! -/
theorem isUnit_multiAngleDampedAbsorptionSystem3D_of_absorbing {ι : Type*} [Fintype ι]
    (k : ι → ℝ) (hk : ∀ j, 0 < k j) (θ : ι → R3) (γ : ι → ℝ) (hγ : ∀ j, 0 < γ j)
    (ω : ι → ℝ) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (σ : LInfR3 X)
    (hσ_nn : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ (σ x).re ∧ (σ x).im = 0) :
    IsUnit (1 - (multiAngleDampedAbsorptionSystem3D k θ γ ω hX Y hY hR hXsub).G
      (lInfToSupportedL2ND hX hR hXsub (Complex.I • σ))) := by
  rw [isUnit_multiAngleDampedAbsorptionSystem3D_iff]
  intro j
  have hmap : lInfToSupportedL2ND hX hR hXsub (Complex.I • σ) =
      Complex.I • lInfToSupportedL2ND hX hR hXsub σ :=
    map_smul (lInfToSupportedL2ND hX hR hXsub) Complex.I σ
  have hG := dampedAbsorptionVolumeBilin3D_pos_eq_dampedHelmholtz (k j) (hγ j) hX hR hXsub (ω j)
  exact isUnit_one_sub_bilin_congr hG hmap
    (isUnit_one_sub_G_dampedHelmholtz3D_of_absorbing (hk j) (hγ j) (θ j) hX (Y j) (hY j) hR hXsub
      (ω j) σ hσ_nn).1

/-- **UNCONDITIONAL MULTI-ANGLE BEYOND-BORN NON-RESONANCE FOR FULL PASSIVE-QUADRANT MEDIA
(`η = (-a + i b) σ`, `a ≥ 0, b ≥ 0`, `∀ j, 0 < k j ∧ k j ≤ γ j`, ZERO BORN SMALLNESS!):** -/
theorem isUnit_multiAngleDampedAbsorptionSystem3D_of_passive_quadrant {ι : Type*} [Fintype ι]
    (k : ι → ℝ) (hk : ∀ j, 0 < k j) (θ : ι → R3) (γ : ι → ℝ) (hγ : ∀ j, 0 < γ j)
    (hγk : ∀ j, k j ≤ γ j) {a_re b_im : ℝ} (ha : 0 ≤ a_re) (hb : 0 ≤ b_im)
    (ω : ι → ℝ) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (σ : LInfR3 X)
    (hσ_nn : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ (σ x).re ∧ (σ x).im = 0) :
    IsUnit (1 - (multiAngleDampedAbsorptionSystem3D k θ γ ω hX Y hY hR hXsub).G
      (lInfToSupportedL2ND hX hR hXsub (((-(a_re : ℂ) + Complex.I * (b_im : ℂ))) • σ))) := by
  rw [isUnit_multiAngleDampedAbsorptionSystem3D_iff]
  intro j
  have hmap : lInfToSupportedL2ND hX hR hXsub (((-(a_re : ℂ) + Complex.I * (b_im : ℂ))) • σ) =
      ((-(a_re : ℂ) + Complex.I * (b_im : ℂ))) • lInfToSupportedL2ND hX hR hXsub σ :=
    map_smul (lInfToSupportedL2ND hX hR hXsub) (-(a_re : ℂ) + Complex.I * (b_im : ℂ)) σ
  have hG := dampedAbsorptionVolumeBilin3D_pos_eq_dampedHelmholtz (k j) (hγ j) hX hR hXsub (ω j)
  exact isUnit_one_sub_bilin_congr hG hmap
    (isUnit_one_sub_G_dampedHelmholtz3D_of_passive_quadrant (hk j) (hγ j) (hγk j) ha hb (θ j)
      hX (Y j) (hY j) hR hXsub (ω j) σ hσ_nn)

private theorem distortedBornDeriv_blockDiag_proj {ι E U F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (S_m : LippmannSchwingerSystem ℂ E (ι → U) (ι → F))
    (S_j : LippmannSchwingerSystem ℂ E U F)
    (j : ι) (η : E)
    (hG : ∀ (ζ : E) (u : ι → U), S_m.G ζ u j = S_j.G ζ (u j))
    (hM : ∀ (ζ : E) (u : ι → U), S_m.M ζ u j = S_j.M ζ (u j))
    (hu₀ : S_m.u₀ j = S_j.u₀)
    (hinv : ∀ w : ι → U, lsResolvent S_m η w j = lsResolvent S_j η (w j))
    (h : E) :
    distortedBornDeriv S_m η h j = distortedBornDeriv S_j η h := by
  have hfield : resolventTotalField S_m η j = resolventTotalField S_j η :=
    (hinv S_m.u₀).trans (congrArg (lsResolvent S_j η) hu₀)
  have hinv_G : lsResolvent S_m η (S_m.G h (resolventTotalField S_m η)) j =
      lsResolvent S_j η (S_j.G h (resolventTotalField S_j η)) :=
    (hinv _).trans (congrArg (lsResolvent S_j η)
      ((hG h (resolventTotalField S_m η)).trans (congrArg (S_j.G h) hfield)))
  have h1 : S_m.M h (resolventTotalField S_m η) j = S_j.M h (resolventTotalField S_j η) :=
    (hM h _).trans (congrArg (S_j.M h) hfield)
  have h2 : S_m.M η (lsResolvent S_m η (S_m.G h (resolventTotalField S_m η))) j =
      S_j.M η (lsResolvent S_j η (S_j.G h (resolventTotalField S_j η))) :=
    (hM η _).trans (congrArg (S_j.M η) hinv_G)
  exact (Pi.add_apply _ _ j).trans (congrArg₂ (· + ·) h1 h2)

/-- Exact single-view projection identity for the multi-angle distorted-Born Fréchet derivative. -/
theorem distortedBornDeriv_multiAngleDampedAbsorption_apply {ι : Type*} [Fintype ι]
    (k : ι → ℝ) (θ : ι → R3) (γ ω : ι → ℝ) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hunit : IsUnit (1 - (multiAngleDampedAbsorptionSystem3D k θ γ ω hX Y hY hR hXsub).G η))
    (h : SupportedL2 X hX) (j : ι) :
    distortedBornDeriv (multiAngleDampedAbsorptionSystem3D k θ γ ω hX Y hY hR hXsub) η h j =
      distortedBornDeriv
        (singleViewDampedAbsorptionSystem3D (k j) (θ j) (γ j) (ω j) hX (Y j) (hY j) hR hXsub)
        η h := by
  have hall := (isUnit_multiAngleDampedAbsorptionSystem3D_iff k θ γ ω hX Y hY hR hXsub η).mp hunit
  exact distortedBornDeriv_blockDiag_proj
    (multiAngleDampedAbsorptionSystem3D k θ γ ω hX Y hY hR hXsub)
    (singleViewDampedAbsorptionSystem3D (k j) (θ j) (γ j) (ω j) hX (Y j) (hY j) hR hXsub)
    j η (fun _ _ => rfl) (fun _ _ => rfl) rfl
    (fun w => blockDiag_pi_LInfR3_inverse_apply
      (fun i => 1 - dampedAbsorptionVolumeBilin3D (k i) hX hR hXsub (γ i) (ω i) η)
      (1 - (multiAngleDampedAbsorptionSystem3D k θ γ ω hX Y hY hR hXsub).G η)
      (fun _ _ => rfl) hall w j) h

/-- **EXACT CLOSED-FORM SINGLE-VIEW DISTORTED-BORN LEFT INVERSE ACROSS ALL `k, γ, ω : ℝ`
(INCLUDING LITERAL UNDAMPED `γ = 0`, ZERO BORN SMALLNESS!):** -/
theorem exists_distortedBorn_leftInv_singleViewDampedAbsorption3D_of_nonvanishing
    (k : ℝ) (θ : R3) (γ ω : ℝ) {X : Set R3} (hX : MeasurableSet X) (Y : Set R3)
    (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hT : ‖spatialProj X hX * spectralProj Y hY‖ < 1)
    (η_star : SupportedL2 X hX)
    (hunit : IsUnit (1 - (singleViewDampedAbsorptionSystem3D k θ γ ω hX Y hY hR hXsub).G η_star))
    {c0 : ℝ} (hc0_pos : 0 < c0)
    (hu_pos : ∀ᵐ x ∂((volume : Measure R3).restrict X),
      c0 ≤ ‖resolventTotalField
        (singleViewDampedAbsorptionSystem3D k θ γ ω hX Y hY hR hXsub) η_star x‖) :
    let S := singleViewDampedAbsorptionSystem3D k θ γ ω hX Y hY hR hXsub
    ∃ K : L2R 3 →L[ℂ] SupportedL2 X hX,
      ∀ x : SupportedL2 X hX, K (distortedBornDeriv S η_star x) = x := by
  intro S
  obtain ⟨invUOp, hinvU⟩ := exists_invUOp_scatteredSource_leftInv 0 0 hX
    (resolventTotalField S η_star) hc0_pos hu_pos
  let a : L2R 3 →L[ℂ] LInfR3 X := ((ω ^ 2 : ℝ) : ℂ) • dampedAbsorptionL2ToLInfOp k γ hX hR hXsub
  let b : LInfR3 X →L[ℂ] L2R 3 := scatteredSourceOp 0 0 hX η_star
  let D_L2 : L2R 3 →L[ℂ] L2R 3 := 1 - b.comp a
  let K_PG : L2R 3 →L[ℂ] SupportedL2 X hX := papoulisGerchbergCLM X Y hX hY hT
  let K : L2R 3 →L[ℂ] SupportedL2 X hX :=
    (projectToSupportedL2 hX).comp
      (invUOp.comp (D_L2.comp ((demodOp k θ).comp ((SupportedL2 X hX).subtypeL.comp K_PG))))
  refine ⟨K, fun x => ?_⟩
  let u_star : LInfR3 X := resolventTotalField S η_star
  let src_x : L2R 3 := scatteredSourceOp 0 0 hX x u_star
  let w_x : LInfR3 X := lsResolvent S η_star (a src_x)
  let z_x : L2R 3 := src_x + b w_x
  have hG_eq : ∀ (ζ : SupportedL2 X hX) (u : LInfR3 X),
      S.G ζ u = a (scatteredSourceOp 0 0 hX ζ u) := fun ζ u =>
    dampedAbsorptionVolumeBilin3D_eq_L2ToLInf k hX hR hXsub γ ω ζ u
  have hM_eq : ∀ (ζ : SupportedL2 X hX) (u : LInfR3 X),
      S.M ζ u = ((spectralProj Yᶜ hY.compl).comp (demodOp (-k) θ))
        (scatteredSourceOp 0 0 hX ζ u) := fun ζ u => by
    have h1 : S.M ζ u = spectralProj Yᶜ hY.compl (scatteredSourceOp k θ hX ζ u) := by
      simp only [S, singleViewDampedAbsorptionSystem3D, helmholtzMaskedMeasBilin,
        LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        ContinuousLinearMap.comp_apply]
    rw [h1, scatteredSourceOp_eq_demodOp_zero k θ hX ζ u, ContinuousLinearMap.comp_apply]
  have hderiv_eq : distortedBornDeriv S η_star x =
      spectralProj Yᶜ hY.compl (demodOp (-k) θ z_x) :=
    distortedBornDeriv_eq_map_add S a ((spectralProj Yᶜ hY.compl).comp (demodOp (-k) θ))
      (fun ζ u => scatteredSourceOp 0 0 hX ζ u) hG_eq hM_eq η_star x
  have hdz_supp : demodOp (-k) θ z_x ∈ SupportedL2 X hX := (mem_supportedL2_iff X hX _).mpr <| by
    apply Lp.ext
    filter_upwards [spatialProj_coeFn X hX (demodOp (-k) θ z_x),
      demodOp_coeFn (-k) θ z_x, Lp.coeFn_add src_x (b w_x),
      scatteredSourceOp_coeFn 0 0 hX x u_star,
      scatteredSourceOp_coeFn 0 0 hX η_star w_x] with y hsp hdm hadd hs1 hs2
    rw [hsp]
    by_cases hy : y ∈ X
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, hdm, hadd, Pi.add_apply, hs1, hs2]
      simp [scatteredSourceFun, Set.indicator_of_notMem hy]
  have hPG_val : K_PG (spectralProj Yᶜ hY.compl (demodOp (-k) θ z_x)) =
      ⟨demodOp (-k) θ z_x, hdz_supp⟩ :=
    papoulisGerchbergCLM_leftInverse X Y hX hY hT ⟨demodOp (-k) θ z_x, hdz_supp⟩
  have hPG_z : ((SupportedL2 X hX).subtypeL (K_PG (distortedBornDeriv S η_star x))) =
      demodOp (-k) θ z_x := by
    rw [hderiv_eq, hPG_val]; rfl
  have hD_z : D_L2 z_x = src_x :=
    one_sub_comp_apply_lsResolvent S η_star a b (fun u => hG_eq η_star u) hunit src_x
  simp only [K, ContinuousLinearMap.comp_apply]
  rw [hPG_z, demodOp_apply_demodOp_neg, hD_z]
  exact hinvU x

/-- **EXACT CLOSED-FORM HETEROGENEOUS MULTI-ANGLE DISTORTED-BORN LEFT INVERSE ACROSS ALL
`γ_v, ω_v : ι → ℝ` (INCLUDING LITERAL UNDAMPED `γ_v = 0`!):**
whenever EVEN ONE view `v₀ : ι` satisfies `‖P_X P_{Y v₀}‖ < 1` (e.g., Pillar #6B FUP super-Ewald
mask!) and its total wavefield `u v₀` is a.e. bounded below by `c₀ > 0`, constructs an explicit
bounded linear left inverse `K_v₀ ∘ proj v₀` to the ENTIRE heterogeneous multi-angle Fréchet
derivative `distortedBornDeriv (multiAngleDampedAbsorptionSystem3D k θ γ ω) η_star`! -/
theorem exists_distortedBorn_leftInv_multiAngleDampedAbsorption3D_of_view_contraction
    {ι : Type*} [Fintype ι] (k : ι → ℝ) (θ : ι → R3) (γ ω : ι → ℝ)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (v₀ : ι) (hT₀ : ‖spatialProj X hX * spectralProj (Y v₀) (hY v₀)‖ < 1)
    (η_star : SupportedL2 X hX)
    (hunit : IsUnit (1 - (multiAngleDampedAbsorptionSystem3D k θ γ ω hX Y hY hR hXsub).G η_star))
    {c0 : ℝ} (hc0_pos : 0 < c0)
    (hu_pos : ∀ᵐ x ∂((volume : Measure R3).restrict X),
      c0 ≤ ‖resolventTotalField
        (multiAngleDampedAbsorptionSystem3D k θ γ ω hX Y hY hR hXsub) η_star v₀ x‖) :
    let S := multiAngleDampedAbsorptionSystem3D k θ γ ω hX Y hY hR hXsub
    ∃ K : (ι → L2R 3) →L[ℂ] SupportedL2 X hX,
      ∀ x : SupportedL2 X hX, K (distortedBornDeriv S η_star x) = x := by
  intro S
  have hunit₀ :=
    (isUnit_multiAngleDampedAbsorptionSystem3D_iff k θ γ ω hX Y hY hR hXsub η_star).mp hunit v₀
  have hfield₀ :=
    resolventTotalField_multiAngleDampedAbsorptionSystem3D_apply k θ γ ω hX Y hY hR hXsub η_star
      hunit v₀
  have hu_pos₀ : ∀ᵐ x ∂((volume : Measure R3).restrict X),
      c0 ≤ ‖resolventTotalField
        (singleViewDampedAbsorptionSystem3D (k v₀) (θ v₀) (γ v₀) (ω v₀) hX (Y v₀) (hY v₀) hR hXsub)
        η_star x‖ := by
    filter_upwards [hu_pos] with x hx
    rwa [← hfield₀]
  obtain ⟨K₀, hK₀⟩ :=
    exists_distortedBorn_leftInv_singleViewDampedAbsorption3D_of_nonvanishing
      (k v₀) (θ v₀) (γ v₀) (ω v₀) hX (Y v₀) (hY v₀) hR hXsub hT₀ η_star hunit₀ hc0_pos hu_pos₀
  refine ⟨K₀.comp (ContinuousLinearMap.proj v₀), fun x => ?_⟩
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    distortedBornDeriv_multiAngleDampedAbsorption_apply k θ γ ω hX Y hY hR hXsub η_star hunit x v₀]
  exact hK₀ x

end BlockDiagonalAccretiveNonResonance

/-!
## Section 3: Heterogeneous Multi-Angle Damped Physical Certificate & Limiting Absorption (`γ → 0⁺`)
-/

section MultiAngleLimitingAbsorption

/-- **Simultaneous Multi-View Damped 3D Helmholtz Physical Wavefield Certificate:**
certifies for EVERY view `v : ι` (`γ v > 0`):
1. Literal whole-space distributional damped outgoing 3D Helmholtz PDE
   `(Δ + (k_v + i γ_v)²) (ω_v² G_{γ_v - i k_v} ⋆ (1_X η_* u_v)) = -ω_v² (1_X η_* u_v)` against
   EVERY Schwartz test function `φ ∈ 𝓢(ℝ³, ℂ)`;
2. Exact complex-wavenumber Laplace–Fourier far-field limit
   `lim_{r → ∞} r e^{(γ_v - i k_v) r} u^s_v(r ω_dir) = dampedFarFieldAmplitude3D ...` in EVERY
   unit observation direction `ω_dir ∈ S²`! -/
def MultiAngleDampedHelmholtz3DPhysicalCert {ι : Type*} [Fintype ι]
    (k : ι → ℝ) (θ : ι → R3) (γ ω : ι → ℝ) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η_star : SupportedL2 X hX) : Prop :=
  let S := multiAngleDampedAbsorptionSystem3D k θ γ ω hX Y hY hR hXsub
  let u := resolventTotalField S η_star
  (∀ (v : ι) (φ : 𝓢(R3, ℂ)),
    ∫ x : R3, dampedHelmholtzVolumeRaw (k v) (γ v) (ω v) η_star (u v) x *
        (Δ φ x + ((k v : ℂ) + Complex.I * (γ v : ℂ)) ^ 2 * φ x) =
      -((ω v ^ 2 : ℝ) : ℂ) * ∫ y in X, ((η_star : L2R 3) y * u v y) * φ y) ∧
  (∀ (v : ι) {ω_dir : R3}, ‖ω_dir‖ = 1 →
    Tendsto (fun r : ℝ =>
        (r : ℂ) * Complex.exp (dampedHelmholtzAlpha (k v) (γ v) * (r : ℂ)) *
          dampedHelmholtzVolumeRaw (k v) (γ v) (ω v) η_star (u v) (r • ω_dir))
      atTop (𝓝 (dampedFarFieldAmplitude3D (k v) (γ v) (ω v) η_star (u v) ω_dir)))

theorem multiAngleDampedHelmholtz3DPhysicalCert_of_pos {ι : Type*} [Fintype ι]
    (k : ι → ℝ) (θ : ι → R3) (γ : ι → ℝ) (hγ : ∀ v, 0 < γ v) (ω : ι → ℝ)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η_star : SupportedL2 X hX) :
    MultiAngleDampedHelmholtz3DPhysicalCert k θ γ ω hX Y hY hR hXsub η_star :=
  ⟨fun v φ => dampedHelmholtz_volumeRaw_distributional (k v) (hγ v) (ω v) hXsub η_star _ φ,
   fun v _ hω => tendsto_dampedFarFieldAmplitude3D (k v) (hγ v).le (ω v) hR hXsub η_star _ hω⟩

private theorem multiAngle_perturbation_abstract {E U F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (S₁ S₀ : LippmannSchwingerSystem ℂ E U F) (η_star : E)
    (hM_eq : S₁.M = S₀.M) (hu_eq : S₁.u₀ = S₀.u₀)
    (hM_le : ‖S₀.M‖ ≤ 1) (hu_le : ‖S₀.u₀‖ ≤ 1)
    {δG : ℝ} (hG_le : ‖S₁.G - S₀.G‖ ≤ δG) (hδG_nn : 0 ≤ δG)
    (hunit : IsUnit (1 - S₀.G η_star))
    (hsmall : ‖lsResolvent S₀ η_star‖ * (δG * ‖η_star‖) ≤ 1 / 2) :
    let R₀ := lsResolvent S₀ η_star
    IsUnit (1 - S₁.G η_star) ∧
      ‖lsResolvent S₁ η_star‖ ≤ 2 * ‖R₀‖ ∧
      ‖lsResolvent S₁ η_star - R₀‖ ≤ 2 * ‖R₀‖ ^ 2 * δG * ‖η_star‖ ∧
      ‖resolventTotalField S₁ η_star - resolventTotalField S₀ η_star‖ ≤
        2 * ‖R₀‖ ^ 2 * δG * ‖η_star‖ ∧
      ‖resolventForwardMap S₁ η_star - resolventForwardMap S₀ η_star‖ ≤
        2 * ‖R₀‖ ^ 2 * δG * ‖η_star‖ ^ 2 := by
  intro R₀
  have hG_diff : ‖S₁.G η_star - S₀.G η_star‖ ≤ δG * ‖η_star‖ := by
    have hsub : S₁.G η_star - S₀.G η_star = (S₁.G - S₀.G) η_star := rfl
    rw [hsub]
    calc ‖(S₁.G - S₀.G) η_star‖
        ≤ ‖S₁.G - S₀.G‖ * ‖η_star‖ := (S₁.G - S₀.G).le_opNorm η_star
      _ ≤ δG * ‖η_star‖ := mul_le_mul_of_nonneg_right hG_le (norm_nonneg _)
  have hsmall' : ‖R₀‖ * ‖S₁.G η_star - S₀.G η_star‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hG_diff (norm_nonneg R₀)).trans hsmall
  obtain ⟨hunit1, hR1_le, _, hRdiff_le⟩ :=
    joint_resolvent_stability S₁ S₀ hunit η_star hsmall'
  have hRdiff_bd : ‖lsResolvent S₁ η_star - R₀‖ ≤ 2 * ‖R₀‖ ^ 2 * δG * ‖η_star‖ := by
    calc ‖lsResolvent S₁ η_star - R₀‖
        ≤ 2 * ‖R₀‖ ^ 2 * ‖S₁.G η_star - S₀.G η_star‖ := hRdiff_le
      _ ≤ 2 * ‖R₀‖ ^ 2 * (δG * ‖η_star‖) :=
          mul_le_mul_of_nonneg_left hG_diff (by positivity)
      _ = 2 * ‖R₀‖ ^ 2 * δG * ‖η_star‖ := by ring
  have hu_diff : ‖resolventTotalField S₁ η_star - resolventTotalField S₀ η_star‖ ≤
      2 * ‖R₀‖ ^ 2 * δG * ‖η_star‖ := by
    have hu_split : resolventTotalField S₁ η_star - resolventTotalField S₀ η_star =
        (lsResolvent S₁ η_star - R₀) S₀.u₀ := by
      unfold resolventTotalField; rw [hu_eq, sub_apply]
    rw [hu_split]
    calc ‖(lsResolvent S₁ η_star - R₀) S₀.u₀‖
        ≤ ‖lsResolvent S₁ η_star - R₀‖ * ‖S₀.u₀‖ := (lsResolvent S₁ η_star - R₀).le_opNorm _
      _ ≤ (2 * ‖R₀‖ ^ 2 * δG * ‖η_star‖) * 1 :=
          mul_le_mul hRdiff_bd hu_le (norm_nonneg _) (by positivity)
      _ = 2 * ‖R₀‖ ^ 2 * δG * ‖η_star‖ := mul_one _
  have hΦ_diff : ‖resolventForwardMap S₁ η_star - resolventForwardMap S₀ η_star‖ ≤
      2 * ‖R₀‖ ^ 2 * δG * ‖η_star‖ ^ 2 := by
    have hΦ_split : resolventForwardMap S₁ η_star - resolventForwardMap S₀ η_star =
        S₀.M η_star (resolventTotalField S₁ η_star - resolventTotalField S₀ η_star) := by
      unfold resolventForwardMap; rw [hM_eq, ← map_sub]
    rw [hΦ_split]
    calc ‖S₀.M η_star (resolventTotalField S₁ η_star - resolventTotalField S₀ η_star)‖
        ≤ ‖S₀.M η_star‖ * ‖resolventTotalField S₁ η_star - resolventTotalField S₀ η_star‖ :=
          (S₀.M η_star).le_opNorm _
      _ ≤ (‖S₀.M‖ * ‖η_star‖) * (2 * ‖R₀‖ ^ 2 * δG * ‖η_star‖) :=
          mul_le_mul (S₀.M.le_opNorm η_star) hu_diff (norm_nonneg _) (by positivity)
      _ ≤ (1 * ‖η_star‖) * (2 * ‖R₀‖ ^ 2 * δG * ‖η_star‖) := by gcongr
      _ = 2 * ‖R₀‖ ^ 2 * δG * ‖η_star‖ ^ 2 := by ring
  exact ⟨hunit1, hR1_le, hRdiff_bd, hu_diff, hΦ_diff⟩

private theorem norm_sub_le_of_eq {E : Type*} [NormedAddCommGroup E] {a b c : E} {r : ℝ}
    (hbc : b = c) (h : ‖a - c‖ ≤ r) : ‖a - b‖ ≤ r := by
  subst hbc; exact h

private theorem norm_multiAngleDampedAbsorptionSystem3D_sub_zero_G_le {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (γ : ι → ℝ) :
    ‖(multiAngleDampedAbsorptionSystem3D k_v θ_v γ k_v hX Y hY hR hXsub).G -
        (multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub).G‖ ≤
      maxWavenumber k_v ^ 2 * Real.sqrt (R ^ 3 / (12 * Real.pi)) * ‖γ‖ := by
  have h1 := norm_multiAngleDampedAbsorptionVolumeBilin3D_sub_damping_le k_v γ (fun _ => 0)
    k_v hX hR hXsub
  have hsub0 : γ - (fun _ => (0 : ℝ)) = γ := by funext j; exact sub_zero (γ j)
  rw [hsub0] at h1
  exact norm_sub_le_of_eq (multiAngleDampedAbsorptionVolumeBilin3D_zero_eq k_v hX hR hXsub).symm
    (h1.trans_eq (by ring))

private theorem tendsto_of_lipschitz_ball_pi {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (f : (ι → ℝ) → E) (y₀ : E) {γ₀ C : ℝ} (hγ0_pos : 0 < γ₀)
    (hlip : ∀ γ : ι → ℝ, ‖γ‖ ≤ γ₀ → ‖f γ - y₀‖ ≤ C * ‖γ‖) :
    Tendsto f (𝓝[{γ : ι → ℝ | ∀ v, 0 ≤ γ v}] 0) (𝓝 y₀) := by
  let P_pos : Set (ι → ℝ) := {γ | ∀ v, 0 ≤ γ v}
  have hball_ev : ∀ᶠ γ : ι → ℝ in 𝓝[P_pos] 0, ‖γ‖ ≤ γ₀ := by
    have h1 : ∀ᶠ γ : ι → ℝ in 𝓝 (0 : ι → ℝ), ‖γ‖ < γ₀ :=
      Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ι → ℝ) hγ0_pos) fun γ hγ => by
        simpa [Metric.mem_ball, dist_zero_right] using hγ
    filter_upwards [nhdsWithin_le_nhds h1] with γ hγ
    exact hγ.le
  have hnorm_zero : Tendsto (fun γ : ι → ℝ => ‖γ‖) (𝓝[P_pos] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by simpa using continuous_norm.tendsto (0 : ι → ℝ))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun γ : ι → ℝ => C * ‖γ‖) (𝓝[P_pos] 0) (𝓝 0) := by
    simpa only [mul_zero] using hnorm_zero.const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hball_ev] with γ hγ
  exact hlip γ hγ

private theorem tendsto_multiAngle_farField_of_wavefield_lip {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η_star : SupportedL2 X hX)
    (u : (ι → ℝ) → (ι → LInfR3 X)) (u₀ : ι → LInfR3 X) {γ₀ C_u : ℝ} (hγ0_pos : 0 < γ₀)
    (hγ0_le1 : γ₀ ≤ 1)
    (hu_lip : ∀ γ : ι → ℝ, ‖γ‖ ≤ γ₀ → ‖u γ - u₀‖ ≤ C_u * ‖γ‖)
    (v : ι) {ω_dir : R3} (hω : ‖ω_dir‖ = 1) :
    Tendsto (fun γ : ι → ℝ =>
        dampedFarFieldAmplitude3D (k_v v) (γ v) (k_v v) η_star (u γ v) ω_dir)
      (𝓝[{γ : ι → ℝ | ∀ j, 0 ≤ γ j}] 0)
      (𝓝 (farFieldAmplitude3D (k_v v) η_star (u₀ v) ω_dir)) := by
  let P_pos : Set (ι → ℝ) := {γ | ∀ j, 0 ≤ γ j}
  have hball_ev : ∀ᶠ γ : ι → ℝ in 𝓝[P_pos] 0, ‖γ‖ ≤ γ₀ := by
    have h1 : ∀ᶠ γ : ι → ℝ in 𝓝 (0 : ι → ℝ), ‖γ‖ < γ₀ :=
      Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ι → ℝ) hγ0_pos) fun γ hγ => by
        simpa [Metric.mem_ball, dist_zero_right] using hγ
    filter_upwards [nhdsWithin_le_nhds h1] with γ hγ
    exact hγ.le
  have hnorm_zero : Tendsto (fun γ : ι → ℝ => ‖γ‖) (𝓝[P_pos] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by simpa using continuous_norm.tendsto (0 : ι → ℝ))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let C_A : ℝ := (k_v v) ^ 2 / (4 * Real.pi) * Real.sqrt (volume X).toReal * ‖η_star‖ *
    Real.exp R * (C_u + R * ‖u₀ v‖)
  have hlim : Tendsto (fun γ : ι → ℝ => C_A * ‖γ‖) (𝓝[P_pos] 0) (𝓝 0) := by
    simpa only [mul_zero] using hnorm_zero.const_mul C_A
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin, hball_ev] with γ hγP hγle
  have hγv_nn : 0 ≤ γ v := hγP v
  have hγv_le : γ v ≤ ‖γ‖ := by
    have h1 := norm_le_pi_norm γ v
    rwa [Real.norm_eq_abs, abs_of_nonneg hγv_nn] at h1
  have hγv_le1 : γ v ≤ 1 := hγv_le.trans (hγle.trans hγ0_le1)
  have hbd := norm_dampedFarFieldAmplitude3D_sub_farFieldAmplitude3D_le (k_v v) hγv_nn hR hXsub
    η_star (u γ v) (u₀ v) hω
  have huv : ‖u γ v - u₀ v‖ ≤ C_u * ‖γ‖ :=
    (norm_le_pi_norm (u γ - u₀) v).trans (hu_lip γ hγle)
  have hinner : ‖u γ v - u₀ v‖ + γ v * R * ‖u₀ v‖ ≤ (C_u + R * ‖u₀ v‖) * ‖γ‖ := by
    have h2 : γ v * R * ‖u₀ v‖ ≤ ‖γ‖ * R * ‖u₀ v‖ := by
      have hRn : 0 ≤ R * ‖u₀ v‖ := by positivity
      nlinarith only [hγv_le, hRn]
    linarith only [huv, h2]
  have hfac : (k_v v) ^ 2 / (4 * Real.pi) * Real.sqrt (volume X).toReal * ‖η_star‖ *
        Real.exp (γ v * R) ≤
      (k_v v) ^ 2 / (4 * Real.pi) * Real.sqrt (volume X).toReal * ‖η_star‖ * Real.exp R := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith only [hγv_le1, hR]
  have hnn_in : 0 ≤ ‖u γ v - u₀ v‖ + γ v * R * ‖u₀ v‖ :=
    add_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg hγv_nn hR.le) (norm_nonneg _))
  calc ‖dampedFarFieldAmplitude3D (k_v v) (γ v) (k_v v) η_star (u γ v) ω_dir -
        farFieldAmplitude3D (k_v v) η_star (u₀ v) ω_dir‖
      ≤ (k_v v) ^ 2 / (4 * Real.pi) * Real.sqrt (volume X).toReal * ‖η_star‖ *
          Real.exp (γ v * R) * (‖u γ v - u₀ v‖ + γ v * R * ‖u₀ v‖) := hbd
    _ ≤ (k_v v) ^ 2 / (4 * Real.pi) * Real.sqrt (volume X).toReal * ‖η_star‖ * Real.exp R *
          ((C_u + R * ‖u₀ v‖) * ‖γ‖) :=
        mul_le_mul hfac hinner hnn_in (by positivity)
    _ = C_A * ‖γ‖ := by dsimp only [C_A]; ring

private theorem limiting_absorption_ball_abstract {ι E U F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (S : (ι → ℝ) → LippmannSchwingerSystem ℂ E U F)
    (S₀ : LippmannSchwingerSystem ℂ E U F) (η_star : E) {C_L : ℝ} (hCL_nn : 0 ≤ C_L)
    (hM_eq : ∀ γ, (S γ).M = S₀.M) (hu_eq : ∀ γ, (S γ).u₀ = S₀.u₀)
    (hM_le : ‖S₀.M‖ ≤ 1) (hu_le : ‖S₀.u₀‖ ≤ 1)
    (hG_le : ∀ γ, ‖(S γ).G - S₀.G‖ ≤ C_L * ‖γ‖)
    (hunit : IsUnit (1 - S₀.G η_star)) :
    let R₀ := lsResolvent S₀ η_star
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 ∧
      ∀ γ : ι → ℝ, ‖γ‖ ≤ γ₀ →
        IsUnit (1 - (S γ).G η_star) ∧
        ‖lsResolvent (S γ) η_star‖ ≤ 2 * ‖R₀‖ ∧
        ‖resolventTotalField (S γ) η_star - resolventTotalField S₀ η_star‖ ≤
          2 * ‖R₀‖ ^ 2 * C_L * ‖η_star‖ * ‖γ‖ ∧
        ‖resolventForwardMap (S γ) η_star - resolventForwardMap S₀ η_star‖ ≤
          2 * ‖R₀‖ ^ 2 * C_L * ‖η_star‖ ^ 2 * ‖γ‖ := by
  intro R₀
  let D : ℝ := ‖R₀‖ * C_L * ‖η_star‖ + 1
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  let γ₀ : ℝ := min 1 (2 * D)⁻¹
  refine ⟨γ₀, lt_min zero_lt_one (by positivity), min_le_left _ _, fun γ hγ_le => ?_⟩
  have hsmall : ‖R₀‖ * (C_L * ‖γ‖ * ‖η_star‖) ≤ 1 / 2 := by
    have hγ_le2 : ‖γ‖ ≤ (2 * D)⁻¹ := hγ_le.trans (min_le_right _ _)
    have h1 : ‖R₀‖ * (C_L * ‖γ‖ * ‖η_star‖) = (‖R₀‖ * C_L * ‖η_star‖) * ‖γ‖ := by ring
    rw [h1]
    calc (‖R₀‖ * C_L * ‖η_star‖) * ‖γ‖
        ≤ D * (2 * D)⁻¹ :=
          mul_le_mul (by dsimp only [D]; linarith) hγ_le2 (norm_nonneg _) hD_pos.le
      _ = 1 / 2 := by field_simp [hD_pos.ne']
  have hres := multiAngle_perturbation_abstract (S γ) S₀ η_star (hM_eq γ) (hu_eq γ)
    hM_le hu_le (hG_le γ) (mul_nonneg hCL_nn (norm_nonneg γ)) hunit hsmall
  exact ⟨hres.1, hres.2.1, hres.2.2.2.1.trans_eq (by ring), hres.2.2.2.2.trans_eq (by ring)⟩

private theorem multiAngle_limiting_absorption_hpert {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η_star : SupportedL2 X hX}
    (hunit : IsUnit (1 - (multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub).G η_star)) :
    let S := fun γ : ι → ℝ => multiAngleDampedAbsorptionSystem3D k_v θ_v γ k_v hX Y hY hR hXsub
    let S₀ := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
    let R₀ := lsResolvent S₀ η_star
    let C_L := maxWavenumber k_v ^ 2 * Real.sqrt (R ^ 3 / (12 * Real.pi))
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 ∧
      ∀ γ : ι → ℝ, ‖γ‖ ≤ γ₀ →
        IsUnit (1 - (S γ).G η_star) ∧
        ‖lsResolvent (S γ) η_star‖ ≤ 2 * ‖R₀‖ ∧
        ‖resolventTotalField (S γ) η_star - resolventTotalField S₀ η_star‖ ≤
          2 * ‖R₀‖ ^ 2 * C_L * ‖η_star‖ * ‖γ‖ ∧
        ‖resolventForwardMap (S γ) η_star - resolventForwardMap S₀ η_star‖ ≤
          2 * ‖R₀‖ ^ 2 * C_L * ‖η_star‖ ^ 2 * ‖γ‖ :=
  limiting_absorption_ball_abstract
    (fun γ : ι → ℝ => multiAngleDampedAbsorptionSystem3D k_v θ_v γ k_v hX Y hY hR hXsub)
    (multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub) η_star (by positivity)
    (fun _ => rfl) (fun _ => rfl)
    (norm_multiAngleMeasBilin_le_one k_v θ_v hX Y hY)
    (norm_multiAngleIncidentWave_le_one k_v θ_v X)
    (fun γ => norm_multiAngleDampedAbsorptionSystem3D_sub_zero_G_le k_v θ_v hX Y hY hR hXsub γ)
    hunit

/-- **HETEROGENEOUS MULTI-ANGLE LIMITING ABSORPTION PRINCIPLE (`γ_v → 0⁺`) BEYOND BORN'S RADIUS:**
for EVERY finite multi-angle / multi-wavenumber array `(k_v, θ_v, Y)` (`∀ v, ‖θ_v v‖ = 1`) and
EVERY arbitrarily strong non-resonant undamped contrast `η_star` (**ZERO Born smallness!**):
1. Certifies the FULL literal undamped `Helmholtz3DBeyondBornPhysicalWavefieldCert k_v θ_v`;
2. Constructs an explicit uniform damping radius `γ₀ > 0` such that for EVERY `γ : ι → ℝ` with
   `‖γ‖ ≤ γ₀`:
   - `(1 - S(γ).G η_star)` remains invertible with `‖R_γ‖ ≤ 2 ‖R₀‖`,
   - `‖u_γ - u_0‖ ≤ 2 ‖R₀‖² C_L ‖η_*‖ ‖γ‖`,
   - `‖Φ_γ - Φ_0‖ ≤ 2 ‖R₀‖² C_L ‖η_*‖² ‖γ‖`,
   - and in EVERY view `v : ι` and EVERY direction `ω_dir ∈ S²`, the damped far-field amplitude
     converges quantitatively at rate `O(‖γ‖)` to `farFieldAmplitude3D (k_v v) η_* (u_0 v) ω_dir`!
3. Proves topological `Tendsto` of wavefields, forward maps, and all per-view far-field amplitudes
   as `γ → 0` inside `{γ : ι → ℝ | ∀ v, 0 ≤ γ v}`! -/
theorem multiAngle_limiting_absorption_beyondBorn_3D {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) (hθ : ∀ v, ‖θ_v v‖ = 1)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η_star : SupportedL2 X hX}
    (hunit : IsUnit (1 - (multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub).G η_star)) :
    let S := fun γ : ι → ℝ => multiAngleDampedAbsorptionSystem3D k_v θ_v γ k_v hX Y hY hR hXsub
    let S₀ := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
    let R₀ := lsResolvent S₀ η_star
    let C_L := maxWavenumber k_v ^ 2 * Real.sqrt (R ^ 3 / (12 * Real.pi))
    let P_pos : Set (ι → ℝ) := {γ | ∀ v, 0 ≤ γ v}
    Helmholtz3DBeyondBornPhysicalWavefieldCert k_v θ_v hX Y hY hR hXsub η_star ∧
    ∃ γ₀ : ℝ, 0 < γ₀ ∧
      (∀ γ : ι → ℝ, ‖γ‖ ≤ γ₀ →
        IsUnit (1 - (S γ).G η_star) ∧
        ‖lsResolvent (S γ) η_star‖ ≤ 2 * ‖R₀‖ ∧
        ‖resolventTotalField (S γ) η_star - resolventTotalField S₀ η_star‖ ≤
          2 * ‖R₀‖ ^ 2 * C_L * ‖η_star‖ * ‖γ‖ ∧
        ‖resolventForwardMap (S γ) η_star - resolventForwardMap S₀ η_star‖ ≤
          2 * ‖R₀‖ ^ 2 * C_L * ‖η_star‖ ^ 2 * ‖γ‖) ∧
      Tendsto (fun γ : ι → ℝ => resolventTotalField (S γ) η_star) (𝓝[P_pos] 0)
        (𝓝 (resolventTotalField S₀ η_star)) ∧
      Tendsto (fun γ : ι → ℝ => resolventForwardMap (S γ) η_star) (𝓝[P_pos] 0)
        (𝓝 (resolventForwardMap S₀ η_star)) ∧
      (∀ (v : ι) {ω_dir : R3}, ‖ω_dir‖ = 1 →
        Tendsto (fun γ : ι → ℝ =>
            dampedFarFieldAmplitude3D (k_v v) (γ v) (k_v v) η_star
              (resolventTotalField (S γ) η_star v) ω_dir)
          (𝓝[P_pos] 0)
          (𝓝 (farFieldAmplitude3D (k_v v) η_star (resolventTotalField S₀ η_star v) ω_dir))) := by
  intro S S₀ R₀ C_L P_pos
  obtain ⟨γ₀, hγ0_pos, hγ0_le1, hpert⟩ :=
    multiAngle_limiting_absorption_hpert k_v θ_v hX Y hY hR hXsub hunit
  exact ⟨helmholtz3DBeyondBornPhysicalWavefieldCert_of_isUnit k_v θ_v hθ hX Y hY hR hXsub hunit,
    γ₀, hγ0_pos, hpert,
    tendsto_of_lipschitz_ball_pi (fun γ => resolventTotalField (S γ) η_star)
      (resolventTotalField S₀ η_star) hγ0_pos (fun γ hγ => (hpert γ hγ).2.2.1),
    tendsto_of_lipschitz_ball_pi (fun γ => resolventForwardMap (S γ) η_star)
      (resolventForwardMap S₀ η_star) hγ0_pos (fun γ hγ => (hpert γ hγ).2.2.2),
    fun v _ hω => tendsto_multiAngle_farField_of_wavefield_lip k_v hR hXsub η_star
      (fun γ => resolventTotalField (S γ) η_star) (resolventTotalField S₀ η_star)
      hγ0_pos hγ0_le1 (fun γ hγ => (hpert γ hγ).2.2.1) v hω⟩

end MultiAngleLimitingAbsorption

/-!
## Section 4: Heterogeneous Multi-Angle Damping Annealing & Two-Phase Vacuum-to-Undamped Solver
-/

section MultiAngleDampingAnnealingAndTwoPhase

/-- **Universal Heterogeneous Multi-Angle 3D Raw Spatial-Point-Sensor-Array DFT Lepskii Synthesis:**
works for ARBITRARY distinct per-view wavenumbers `k_v : ι → ℝ`, illumination directions
`θ_v : ι → R3`, and internal wavefields `u_v : ι → LInfR3 X` (damped OR undamped)! -/
theorem norm_spatialArrayLepskiiSensorSynthND_sub_multiAngleMaskedSource_3D_le
    {ι : Type*} [Fintype ι] (k_v : ι → ℝ) (θ_v : ι → R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L)
    (η : LInfR3 X) (u_v : ι → LInfR3 X) {β S_meas ε_x ε_s : ℝ} {N_s : ℕ}
    (hβ : (3 : ℝ) / 2 < β) (hSm : 0 ≤ S_meas)
    (hεs_pos : 0 < ε_s) (hεs_le : ε_s ≤ stage2LepskiiThresholdND 3 L β S_meas)
    (hNs : 2 * adaptiveLatticeOrder (stage2SensorHorizonND ε_s) + 1 ≤ N_s)
    (hεs_bd : spatialDFTAliasingConstND 3 β * L ^ (β + (3 : ℝ) / 2) * S_meas / (N_s : ℝ) ^ β +
      L ^ 3 * ε_x ≤ ε_s)
    (g_cont : ι → R3 → ℂ) (y_noisy : ι → (Fin 3 → Fin N_s) → ℂ) :
    let η_star := lInfToSupportedL2ND hX hR hXsub η
    (∀ j : ι, Continuous (g_cont j)) →
    (∀ j : ι, ∀ x : R3, R < ‖x‖ → g_cont j x = 0) →
    (∀ j : ι, g_cont j =ᵐ[volume] scatteredSourceFun (k_v j) (θ_v j) η_star (u_v j)) →
    (∀ j : ι, Summable (fun m : Fin 3 → ℤ =>
      ‖latticeFreqND L m‖ ^ (2 * β) *
        ‖((L ^ 3 : ℝ) : ℂ)⁻¹ *
          𝓕 (scatteredSourceFun (k_v j) (θ_v j) η_star (u_v j)) (latticeFreqND L m)‖ ^ 2)) →
    (∀ j : ι, L ^ 3 * ∑' m : Fin 3 → ℤ,
      ‖latticeFreqND L m‖ ^ (2 * β) *
        ‖((L ^ 3 : ℝ) : ℂ)⁻¹ *
          𝓕 (scatteredSourceFun (k_v j) (θ_v j) η_star (u_v j)) (latticeFreqND L m)‖ ^ 2 ≤
        S_meas ^ 2) →
    (∀ j : ι, ∀ p : Fin 3 → Fin N_s,
      ‖y_noisy j p - g_cont j (spatialGridPointND L N_s p)‖ ≤ ε_x) →
    ‖spatialArrayLepskiiSensorSynthND (by linarith only [hR, hRL] : 0 < L) Y hY N_s ε_s y_noisy -
        (fun j => spectralProj (Y j)ᶜ (hY j).compl
          (scatteredSourceOp (k_v j) (θ_v j) hX η_star (u_v j)))‖ ≤
      stage2LepskiiConstND 3 L β S_meas * ε_s ^ (2 * β / (2 * β + (3 : ℝ))) := by
  intro η_star hg_cont hg_supp hg_ae hs2_sum hs2_le hnoise_y
  have hL : 0 < L := by linarith only [hR, hRL]
  have hβ_pos : 0 < β := by linarith only [hβ]
  have hF_err : ∀ j : ι, ∀ m ∈ latticeCubeND 3 (adaptiveLatticeOrder (stage2SensorHorizonND ε_s)),
      ‖spatialArrayToFreqTableND L N_s y_noisy j (latticeFreqND L m) -
        𝓕 (scatteredSourceFun (k_v j) (θ_v j) η_star (u_v j)) (latticeFreqND L m)‖ ≤ ε_s := by
    intro j m hm
    rw [spatialArrayToFreqTableND_latticeFreqND hL N_s y_noisy j m]
    have hfou_eq : ∀ n : Fin 3 → ℤ,
        𝓕 (g_cont j) (latticeFreqND L n) =
          𝓕 (scatteredSourceFun (k_v j) (θ_v j) η_star (u_v j)) (latticeFreqND L n) := fun n => by
      rw [Real.fourier_eq, Real.fourier_eq]
      exact integral_congr_ae (by filter_upwards [hg_ae j] with x hx; rw [hx])
    rw [← hfou_eq m]
    have hsum_j : Summable (fun n : Fin 3 → ℤ =>
        ‖latticeFreqND L n‖ ^ (2 * β) *
          ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (g_cont j) (latticeFreqND L n)‖ ^ 2) := by
      simpa only [hfou_eq] using hs2_sum j
    have hle_j : L ^ 3 * ∑' n : Fin 3 → ℤ,
        ‖latticeFreqND L n‖ ^ (2 * β) *
          ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (g_cont j) (latticeFreqND L n)‖ ^ 2 ≤ S_meas ^ 2 := by
      simpa only [hfou_eq] using hs2_le j
    exact (norm_spatialDFTND_sub_fourier_le (by omega : 1 ≤ 3) hR hRL (by simpa using hβ) hSm
      (hg_cont j) (hg_supp j) hsum_j hle_j hNs (y_noisy j) (hnoise_y j) hm).trans hεs_bd
  dsimp only [spatialArrayLepskiiSensorSynthND, stage2LepskiiSensorSynthND,
    stage2SensorLepskiiIndexND]
  refine stage2Lepskii_beyondBorn_abstract_rate
    (u := fun j => stage2SensorSynthND hL Y hY (adaptiveLatticeOrder j)
      (spatialArrayToFreqTableND L N_s y_noisy))
    (target := fun j => spectralProj (Y j)ᶜ (hY j).compl
      (scatteredSourceOp (k_v j) (θ_v j) hX η_star (u_v j)))
    (le_refl 3) hL hβ_pos hSm hεs_pos hεs_le fun idx hidx => ?_
  have hsub : latticeCubeND 3 (adaptiveLatticeOrder idx) ⊆
      latticeCubeND 3 (adaptiveLatticeOrder (stage2SensorHorizonND ε_s)) :=
    latticeCubeND_subset_of_le (adaptiveLatticeOrder_mono hidx)
  let K_s : ℕ := adaptiveLatticeOrder idx
  have hrhs_nn : 0 ≤ L ^ β * S_meas / ((K_s + 1 : ℕ) : ℝ) ^ β +
      (((2 * K_s + 1 : ℕ) : ℝ) / L) ^ (((3 : ℕ) : ℝ) / 2) * ε_s := by positivity
  rw [pi_norm_le_iff_of_nonneg hrhs_nn]
  intro j
  let g_eff : LInfR3 X := effectiveSourceLInfND (k_v j) (θ_v j) η (u_v j)
  have hsrc_eq : scatteredSourceOp (k_v j) (θ_v j) hX η_star (u_v j) =
      contrastExtL2ND hX hR hXsub g_eff :=
    (contrastExtL2ND_effectiveSourceLInfND_eq_scatteredSourceOp_3D (k_v j) (θ_v j) hX hR hXsub η
      (u_v j)).symm
  have hsub_j :
      (stage2SensorSynthND hL Y hY K_s (spatialArrayToFreqTableND L N_s y_noisy) -
        (fun j => spectralProj (Y j)ᶜ (hY j).compl
          (scatteredSourceOp (k_v j) (θ_v j) hX η_star (u_v j)))) j =
      spectralProj (Y j)ᶜ (hY j).compl
        (fullyDiscreteSynthL2ND hL (latticeCubeND 3 K_s)
          (spatialArrayToFreqTableND L N_s y_noisy j) - contrastExtL2ND hX hR hXsub g_eff) := by
    rw [Pi.sub_apply, stage2SensorSynthND, hsrc_eq, ← map_sub]
  rw [hsub_j]
  have hproj_le : ‖spectralProj (Y j)ᶜ (hY j).compl
        (fullyDiscreteSynthL2ND hL (latticeCubeND 3 K_s)
          (spatialArrayToFreqTableND L N_s y_noisy j) - contrastExtL2ND hX hR hXsub g_eff)‖ ≤
      ‖fullyDiscreteSynthL2ND hL (latticeCubeND 3 K_s)
        (spatialArrayToFreqTableND L N_s y_noisy j) - contrastExtL2ND hX hR hXsub g_eff‖ :=
    norm_spectralProj_apply_le (Y j)ᶜ (hY j).compl _
  have hfou_eq : ∀ m : Fin 3 → ℤ,
      𝓕 (contrastExtND X g_eff) (latticeFreqND L m) =
        𝓕 (scatteredSourceFun (k_v j) (θ_v j) η_star (u_v j)) (latticeFreqND L m) := fun m =>
    fourier_contrastExtND_effectiveSourceLInfND_eq_3D (k_v j) (θ_v j) hX hR hXsub η (u_v j)
      (latticeFreqND L m)
  have hsum_j : Summable (fun m : Fin 3 → ℤ =>
      ‖latticeFreqND L m‖ ^ (2 * β) *
        ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X g_eff) (latticeFreqND L m)‖ ^ 2) := by
    simpa only [hfou_eq] using hs2_sum j
  have hle_j : L ^ 3 * ∑' m : Fin 3 → ℤ,
      ‖latticeFreqND L m‖ ^ (2 * β) *
        ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X g_eff) (latticeFreqND L m)‖ ^ 2 ≤ S_meas ^ 2 := by
    simpa only [hfou_eq] using hs2_le j
  have herr_j : ∀ m ∈ latticeCubeND 3 K_s,
      ‖spatialArrayToFreqTableND L N_s y_noisy j (latticeFreqND L m) -
        𝓕 (contrastExtND X g_eff) (latticeFreqND L m)‖ ≤ ε_s := fun m hm => by
    simpa only [hfou_eq] using hF_err j m (hsub hm)
  exact hproj_le.trans (norm_fullyDiscreteSynthL2ND_cube_general_sub_le hX hR hXsub hRL g_eff
    hβ_pos hSm hεs_pos.le hsum_j hle_j K_s (spatialArrayToFreqTableND L N_s y_noisy j) herr_j)

/-- **Heterogeneous Multi-Angle Raw Spatial-Point-Sensor-Array Damping-Annealing Certificate:**
marches `γ_v(t) = (1 - t) * γ_max v` continuously from `γ_max` into literal undamped multi-angle
3D Helmholtz (`γ = 0`) strictly inside `V_{K(t_stop)}` with ZERO error accumulation! -/
def MultiAngleDampingAnnealingSpatialArrayCert3D {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R L : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hL : 0 < L)
    (γ_max : ι → ℝ) (η : LInfR3 X) : Prop :=
  let η_star := lInfToSupportedL2ND hX hR hXsub η
  let S_A := multiAngleDampingAnnealingSystem3D k_v θ_v hX Y hY hR hXsub γ_max
  ∃ (κ_path M_path r_path : ℝ) (M : ℕ)
    (K_param : ℝ → SupportedL2 X hX → ((ι → L2R 3) →L[ℂ] SupportedL2 X hX)),
    0 < κ_path ∧ 0 ≤ M_path ∧ 0 < r_path ∧ 1 ≤ M ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ η_bg : SupportedL2 X hX, ‖η_bg - η_star‖ ≤ r_path →
      IsUniformGalerkinDbimTubePoint (S_A t) κ_path M_path r_path η_bg (K_param t η_bg)) ∧
    let t_seq : ℕ → ℝ := fun j => (j : ℝ) / (M : ℝ)
    let S_seq : ℕ → _ := fun j => S_A (t_seq j)
    let K_sel : ℕ → _ := fun j => K_param (t_seq j)
    ∀ {α S_H_norm β S_meas ε_x ε_s δ_gn : ℝ} (N N_s : ℕ) (η_init : SupportedL2 X hX),
      ‖η_init - η_star‖ ≤ r_path / 12 →
      0 < α → 0 ≤ S_H_norm →
      Summable (fun m : Fin 3 → ℤ =>
        ‖latticeFreqND L m‖ ^ (2 * α) *
          ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) →
      L ^ 3 * ∑' m : Fin 3 → ℤ,
        ‖latticeFreqND L m‖ ^ (2 * α) *
          ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤
            S_H_norm ^ 2 →
      1 ≤ N → (3 : ℝ) / 2 < β → 0 ≤ S_meas →
      0 < ε_s → ε_s ≤ stage2LepskiiThresholdND 3 L β S_meas →
      0 < δ_gn →
      2 * adaptiveLatticeOrder (stage2SensorHorizonND ε_s) + 1 ≤ N_s →
      spatialDFTAliasingConstND 3 β * L ^ (β + (3 : ℝ) / 2) * S_meas / (N_s : ℝ) ^ β +
          L ^ 3 * ε_x ≤ ε_s →
      stage2LepskiiConstND 3 L β S_meas * ε_s ^ (2 * β / (2 * β + (3 : ℝ))) ≤ δ_gn →
      64 * κ_path * (1 + 10 * κ_path * M_path) * δ_gn ≤ r_path →
      ∀ (g_seq : ℕ → ι → R3 → ℂ) (y_seq : ℕ → ι → (Fin 3 → Fin N_s) → ℂ),
        (∀ j : ℕ, j ≤ M →
          let u_j := resolventTotalField (S_seq j) η_star
          (∀ v : ι, Continuous (g_seq j v)) ∧
          (∀ v : ι, ∀ x : R3, R < ‖x‖ → g_seq j v x = 0) ∧
          (∀ v : ι, g_seq j v =ᵐ[volume] scatteredSourceFun (k_v v) (θ_v v) η_star (u_j v)) ∧
          (∀ v : ι, Summable (fun m : Fin 3 → ℤ =>
            ‖latticeFreqND L m‖ ^ (2 * β) *
              ‖((L ^ 3 : ℝ) : ℂ)⁻¹ *
                𝓕 (scatteredSourceFun (k_v v) (θ_v v) η_star (u_j v))
                  (latticeFreqND L m)‖ ^ 2)) ∧
          (∀ v : ι, L ^ 3 * ∑' m : Fin 3 → ℤ,
            ‖latticeFreqND L m‖ ^ (2 * β) *
              ‖((L ^ 3 : ℝ) : ℂ)⁻¹ *
                𝓕 (scatteredSourceFun (k_v v) (θ_v v) η_star (u_j v))
                  (latticeFreqND L m)‖ ^ 2 ≤ S_meas ^ 2) ∧
          (∀ v : ι, ∀ p : Fin 3 → Fin N_s,
            ‖y_seq j v p - g_seq j v (spatialGridPointND L N_s p)‖ ≤ ε_x)) →
        let K_bal := multiFreqBalancedOrder L α S_H_norm κ_path M_path δ_gn
        let t₀ := max (Nat.log 2 (K_bal + 1) + 1)
          (Nat.ceil (Real.log (r_path / (4 * κ_path * δ_gn)) / Real.log 2))
        let ϕ_seq := spatialArrayMultiFreqSynthSeqND hL Y hY N_s ε_s y_seq
        let P_tower := fun t => galerkinLatticeProjND hX hL (adaptiveLatticeOrder t)
        let u_tower := multiFreqGalerkinTowerStage S_seq K_sel P_tower N ϕ_seq η_init
        let τ := (1 + 20 * κ_path * M_path) * δ_gn
        let t_stop := multiFreqMorozovStopIndex S_seq M r_path τ ϕ_seq η_init u_tower
        let recon_stage := multiFreqMorozovStageRecon S_seq M r_path τ ϕ_seq η_init u_tower
        let K_stop := adaptiveLatticeOrder t_stop
        t_stop ≤ t₀ ∧
          Module.finrank ℂ (galerkinLatticeSubspaceND hX hL K_stop) ≤ (2 * K_stop + 1) ^ 3 ∧
          (∀ j : ℕ, j ≤ M →
            recon_stage j ∈ galerkinLatticeSubspaceND hX hL K_stop ∧
              ‖recon_stage j - η_star‖ ≤ r_path / 2 ∧
              IsUnit (1 - (S_seq j).G (recon_stage j))) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ M →
            ‖recon_stage j - η_star‖ ≤ 8 * κ_path * (1 + 10 * κ_path * M_path) * δ_gn)

/-- **HETEROGENEOUS MULTI-ANGLE DAMPING-ANNEALING CONTINUATION (`γ_v : γ_max v → 0`) INTO LITERAL
UNDAMPED MULTI-ANGLE PHYSICAL 3D HELMHOLTZ:** -/
theorem multiAngle_dampingAnnealing_spatialArray_to_undamped_helmholtz3D {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) (hθ : ∀ v, ‖θ_v v‖ = 1) (γ_max : ι → ℝ)
    (hγ_max : ∀ v, 0 < γ_max v) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R L : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L) (η : LInfR3 X)
    (hgood :
      let η_star := lInfToSupportedL2ND hX hR hXsub η
      let S_A := multiAngleDampingAnnealingSystem3D k_v θ_v hX Y hY hR hXsub γ_max
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        IsUnit (1 - (S_A t).G η_star) ∧
          ∃ K_t : (ι → L2R 3) →L[ℂ] SupportedL2 X hX,
            ∀ x : SupportedL2 X hX, K_t (distortedBornDeriv (S_A t) η_star x) = x) :
    let η_star := lInfToSupportedL2ND hX hR hXsub η
    (∀ t ∈ Set.Ico (0 : ℝ) 1,
      MultiAngleDampedHelmholtz3DPhysicalCert k_v θ_v (fun v => (1 - t) * γ_max v) k_v
        hX Y hY hR hXsub η_star) ∧
    Helmholtz3DBeyondBornPhysicalWavefieldCert k_v θ_v hX Y hY hR hXsub η_star ∧
    MultiAngleDampingAnnealingSpatialArrayCert3D k_v θ_v hX Y hY hR hXsub
      (by linarith only [hR, hRL] : 0 < L) γ_max η := by
  intro η_star
  have hL : 0 < L := by linarith only [hR, hRL]
  let S_A := multiAngleDampingAnnealingSystem3D k_v θ_v hX Y hY hR hXsub γ_max
  have hSA1 : S_A 1 = multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub :=
    multiAngleDampingAnnealingSystem3D_one_eq k_v θ_v hX Y hY hR hXsub γ_max
  have hunit0 : IsUnit (1 - (multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub).G η_star) :=
    isUnit_one_sub_bilin_congr (congrArg LippmannSchwingerSystem.G hSA1.symm) rfl
      (hgood 1 ⟨zero_le_one, le_rfl⟩).1
  refine ⟨fun t ht => multiAngleDampedHelmholtz3DPhysicalCert_of_pos k_v θ_v
      (fun v => (1 - t) * γ_max v) (fun v => mul_pos (sub_pos.mpr ht.2) (hγ_max v)) k_v
      hX Y hY hR hXsub η_star,
    helmholtz3DBeyondBornPhysicalWavefieldCert_of_isUnit k_v θ_v hθ hX Y hY hR hXsub hunit0, ?_⟩
  obtain ⟨κ_path, M_path, r_path, M, K_param, hκ_pos, hM_nn, hr_pos, hM_ge1, _, htube⟩ :=
    exists_compact_multiFreq_galerkin_tube S_A (fun _ : ℝ => η_star)
      (continuousOnSystem_multiAngleDampingAnnealingSystem3D k_v θ_v hX Y hY hR hXsub γ_max)
      continuousOn_const hgood
  refine ⟨κ_path, M_path, r_path, M, K_param, hκ_pos, hM_nn, hr_pos, hM_ge1, htube, ?_⟩
  intro t_seq S_seq K_sel α S_H_norm β S_meas ε_x ε_s δ_gn N N_s η_init hinit
    hα hSH hsob_sum hsob_le hN hβ hSm hεs_pos hεs_le hδ_gn hNs hεs_bd hδ_bd hδ_small
    g_seq y_seq hstage K_bal t₀ ϕ_seq P_tower u_tower τ t_stop recon_stage K_stop
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_mem : ∀ j : ℕ, j ≤ M → t_seq j ∈ Set.Icc (0 : ℝ) 1 := fun j hj => by
    dsimp only [t_seq]
    exact ⟨div_nonneg (Nat.cast_nonneg j) hM_pos.le,
      (div_le_one hM_pos).mpr (by exact_mod_cast hj)⟩
  have hstep : ∀ j : ℕ, j < M → ‖η_star - η_star‖ ≤ r_path / 2 := fun _ _ => by
    rw [sub_self, norm_zero]; positivity
  have hKbal_le : K_bal ≤ adaptiveLatticeOrder t₀ := by
    have hlog_le : Nat.log 2 (K_bal + 1) + 1 ≤ t₀ := le_max_left _ _
    simpa [stage2TowerOrder] using le_stage2TowerOrder_of_log_le 0 K_bal t₀ hlog_le
  have ht0_iter : Nat.ceil (Real.log (r_path / (4 * κ_path * δ_gn)) / Real.log 2) ≤ t₀ + 2 :=
    (le_max_right _ _).trans (Nat.le_add_right t₀ 2)
  let ε_P0 : ℝ := L ^ α * S_H_norm / ((K_bal + 1 : ℕ) : ℝ) ^ α
  have hεP0_nn : 0 ≤ ε_P0 := by dsimp only [ε_P0]; positivity
  have hproj0 : ∀ j : ℕ, j ≤ M → ‖η_star - P_tower t₀ η_star‖ ≤ ε_P0 := fun _ _ => by
    have hmono : L ^ α * S_H_norm / ((adaptiveLatticeOrder t₀ + 1 : ℕ) : ℝ) ^ α ≤ ε_P0 := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.succ_le_succ hKbal_le) hα.le
    exact (norm_sub_galerkinLatticeProjND_le hX hR hXsub hRL η hα hSH hsob_sum hsob_le
      (adaptiveLatticeOrder t₀)).trans hmono
  have hbal : (1 + 4 * κ_path * M_path) * ε_P0 ≤ 4 * κ_path * δ_gn :=
    multiFreqBalancedOrder_error_le hL hα hSH hκ_pos hM_nn hδ_gn
  have hϕ_noise : ∀ j : ℕ, j ≤ M →
      ‖ϕ_seq j - resolventForwardMap (S_seq j) η_star‖ ≤ δ_gn := fun j hj => by
    obtain ⟨hg_cont, hg_supp, hg_ae, hs2_sum, hs2_le, hnoise_y⟩ := hstage j hj
    have hfwd_j : resolventForwardMap (S_seq j) η_star =
        fun v => spectralProj (Y v)ᶜ (hY v).compl
          (scatteredSourceOp (k_v v) (θ_v v) hX η_star (resolventTotalField (S_seq j) η_star v)) :=
    by
      unfold resolventForwardMap
      funext v
      exact multiAngleMeasBilin_apply k_v θ_v hX Y hY η_star _ v
    rw [hfwd_j]
    exact (norm_spatialArrayLepskiiSensorSynthND_sub_multiAngleMaskedSource_3D_le k_v θ_v hX Y hY
      hR hXsub hRL η (resolventTotalField (S_seq j) η_star) hβ hSm hεs_pos hεs_le hNs hεs_bd
      (g_seq j) (y_seq j) hg_cont hg_supp hg_ae hs2_sum hs2_le hnoise_y).trans hδ_bd
  obtain ⟨ht_le, hall, hlin⟩ :=
    multiFreqMorozov_terminates_and_optimal S_A (fun _ : ℝ => η_star) hκ_pos hM_nn hr_pos hδ_gn
      hM_ge1 hN t_seq ht_mem hstep K_param htube P_tower
      (fun t => galerkinLatticeProjND_idem hX hL (adaptiveLatticeOrder t))
      (fun t => norm_galerkinLatticeProjND_le_one hX hL (adaptiveLatticeOrder t))
      hinit ϕ_seq (fun j _ hj => hϕ_noise j hj) hδ_small hεP0_nn hproj0 hbal ht0_iter
  refine ⟨ht_le, finrank_galerkinLatticeSubspaceND_le hX hL K_stop, fun j hj => ?_, hlin⟩
  obtain ⟨hPj, herr, hunit_j⟩ := hall j hj
  exact ⟨(galerkinLatticeSubspaceND hX hL K_stop).starProjection_eq_self_iff.mp hPj, herr, hunit_j⟩

private theorem isUnit_multiAngleDampingAnnealing_one {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) (γ_max : ι → ℝ) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η_star : SupportedL2 X hX}
    (hunit0 : IsUnit (1 - (multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub).G η_star)) :
    IsUnit (1 - (multiAngleDampingAnnealingSystem3D k_v θ_v hX Y hY hR hXsub γ_max 1).G η_star) :=
  isUnit_one_sub_bilin_congr
    (congrArg LippmannSchwingerSystem.G
      (multiAngleDampingAnnealingSystem3D_one_eq k_v θ_v hX Y hY hR hXsub γ_max)) rfl hunit0

/-- **ABSORBING HETEROGENEOUS MULTI-ANGLE DAMPING ANNEALING WITH AUTOMATIC ACCRETIVE NON-RESONANCE
& CLOSED-FORM DISTORTED-BORN LEFT INVERSE (`ZERO non-resonance on [0, 1)`, `ZERO K_t` anywhere!):**
for EVERY absorbing contrast `η = i σ` (`σ ≥ 0`), EVERY heterogeneous array `(k_v, θ_v, γ_max, Y)`
with `∀ v, 0 < k_v v ∧ 0 < γ_max v`, and ANY single view `v₀` with `‖P_X P_{Y v₀}‖ < 1` and
nonvanishing `u v₀`: discharges ALL intermediate non-resonance and ALL `K_t` automatically! -/
theorem multiAngle_absorbing_dampingAnnealing_to_undamped_helmholtz3D {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (hk : ∀ v, 0 < k_v v) (θ_v : ι → R3) (hθ : ∀ v, ‖θ_v v‖ = 1)
    (γ_max : ι → ℝ) (hγ_max : ∀ v, 0 < γ_max v)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R L : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L)
    (v₀ : ι) (hT₀ : ‖spatialProj X hX * spectralProj (Y v₀) (hY v₀)‖ < 1)
    (σ : LInfR3 X)
    (hσ_nn : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ (σ x).re ∧ (σ x).im = 0)
    (hunit0 : IsUnit (1 - (multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub).G
      (lInfToSupportedL2ND hX hR hXsub (Complex.I • σ))))
    (hnonvan :
      let η_star := lInfToSupportedL2ND hX hR hXsub (Complex.I • σ)
      let S_A := multiAngleDampingAnnealingSystem3D k_v θ_v hX Y hY hR hXsub γ_max
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ c₀ : ℝ, 0 < c₀ ∧
        ∀ᵐ x ∂((volume : Measure R3).restrict X),
          c₀ ≤ ‖resolventTotalField (S_A t) η_star v₀ x‖) :
    let η_abs := Complex.I • σ
    let η_star := lInfToSupportedL2ND hX hR hXsub η_abs
    (∀ t ∈ Set.Ico (0 : ℝ) 1,
      IsUnit (1 - (multiAngleDampingAnnealingSystem3D k_v θ_v hX Y hY hR hXsub γ_max t).G η_star) ∧
      MultiAngleDampedHelmholtz3DPhysicalCert k_v θ_v (fun v => (1 - t) * γ_max v) k_v
        hX Y hY hR hXsub η_star) ∧
    Helmholtz3DBeyondBornPhysicalWavefieldCert k_v θ_v hX Y hY hR hXsub η_star ∧
    MultiAngleDampingAnnealingSpatialArrayCert3D k_v θ_v hX Y hY hR hXsub
      (by linarith only [hR, hRL] : 0 < L) γ_max η_abs := by
  intro η_abs η_star
  let S_A := multiAngleDampingAnnealingSystem3D k_v θ_v hX Y hY hR hXsub γ_max
  have hunit_all : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (1 - (S_A t).G η_star) := fun t ht => by
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · exact isUnit_multiAngleDampingAnnealing_one k_v θ_v γ_max hX Y hY hR hXsub hunit0
    · exact isUnit_multiAngleDampedAbsorptionSystem3D_of_absorbing k_v hk θ_v
        (fun v => (1 - t) * γ_max v) (fun v => mul_pos (sub_pos.mpr ht_lt) (hγ_max v))
        k_v hX Y hY hR hXsub σ hσ_nn
  have hK_all : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ K_t : (ι → L2R 3) →L[ℂ] SupportedL2 X hX,
        ∀ x : SupportedL2 X hX, K_t (distortedBornDeriv (S_A t) η_star x) = x := fun t ht => by
    obtain ⟨c₀, hc₀, hnv⟩ := hnonvan t ht
    exact exists_distortedBorn_leftInv_multiAngleDampedAbsorption3D_of_view_contraction
      k_v θ_v (fun v => (1 - t) * γ_max v) k_v hX Y hY hR hXsub v₀ hT₀ η_star
      (hunit_all t ht) hc₀ hnv
  have hres := multiAngle_dampingAnnealing_spatialArray_to_undamped_helmholtz3D k_v θ_v hθ γ_max
    hγ_max hX Y hY hR hXsub hRL η_abs (fun t ht => ⟨hunit_all t ht, hK_all t ht⟩)
  exact ⟨fun t ht => ⟨hunit_all t ⟨ht.1, ht.2.le⟩, hres.1 t ht⟩, hres.2.1, hres.2.2⟩

private theorem exists_lowFreq_bornBall_entry_dampedPhysical {ι : Type*} [Fintype ι]
    {k γ R : ℝ} (hγ : 0 < γ) (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    (η_star : SupportedL2 X hX) {r_target : ℝ} (hr_pos : 0 < r_target) :
    let K_multi := multiAnglePapoulisGerchbergCLM hX Y hY hT
    ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ 1 ∧
      let S₀ := dampedPhysicalFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub s₀
      ‖S₀.G‖ * ‖η_star‖ < 1 / 2 ∧
        ‖K_multi (resolventForwardMap S₀ η_star) - η_star‖ ≤ r_target / 4 ∧
        (∀ (ϕ_0 : ι → L2R 3) (δ : ℝ),
          ‖ϕ_0 - resolventForwardMap S₀ η_star‖ ≤ δ →
          ‖K_multi‖ * δ ≤ r_target / 4 →
          ‖K_multi ϕ_0 - η_star‖ ≤ r_target / 2) := by
  intro K_multi
  let C₀ : ℝ := k ^ 2 * Real.sqrt (R / (2 * Real.pi))
  have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  obtain ⟨s₀, hs0_pos, hs0_le1, hborn_alg, hquad_alg⟩ :=
    exists_lowFreq_scale_algebra hC₀_nn (norm_nonneg K_multi) (norm_nonneg η_star) hr_pos
  refine ⟨s₀, hs0_pos, hs0_le1, ?_⟩
  intro S₀
  have hG0_le : ‖S₀.G‖ ≤ s₀ ^ 2 * C₀ := by
    have h1 := norm_dampedHelmholtzVolumeBilin3D_le (k := k) hγ hX hR hXsub (s₀ * k)
    exact h1.trans_eq (by dsimp only [C₀]; ring)
  have hGη_lt : ‖S₀.G‖ * ‖η_star‖ < 1 / 2 := by
    have h1 : ‖S₀.G‖ * ‖η_star‖ ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_right hG0_le (norm_nonneg η_star)).trans hborn_alg
    linarith only [h1]
  have hclean : ‖K_multi (resolventForwardMap S₀ η_star) - η_star‖ ≤ r_target / 4 := by
    have hleft : K_multi (S₀.firstBorn η_star) = η_star := by
      have hfb : S₀.firstBorn η_star =
          fun j => spectralProj (Y j)ᶜ (hY j).compl (η_star : L2R 3) :=
        multiDetectorMaskedMeasBilin_incidentPlaneWave k θ hX Y hY η_star
      rw [hfb]
      exact multiAnglePapoulisGerchbergCLM_apply_masked hX Y hY hT η_star
    have hborn := norm_K_resolventForwardMap_sub_le_of_born S₀ K_multi η_star hleft hGη_lt
      (norm_multiDetectorMaskedMeasBilin_le_one k θ hX Y hY) (norm_incidentPlaneWave_le_one k θ X)
    exact hborn.trans
      ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hG0_le (mul_nonneg zero_le_two (norm_nonneg K_multi)))
        (sq_nonneg ‖η_star‖)).trans hquad_alg)
  exact ⟨hGη_lt, hclean, fun ϕ_0 δ hnoise hKδ =>
    norm_K_apply_sub_le_of_clean K_multi ϕ_0 (resolventForwardMap S₀ η_star) η_star
      hclean hnoise hKδ⟩

private theorem phase1_physicalFreq_spatialArray_cert {ι : Type*} [Fintype ι]
    {k γ_max R L : ℝ} (hk : 0 < k) (hγ_max : 0 < γ_max) (θ : R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    (σ : LInfR3 X)
    (hσ_nn : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ (σ x).re ∧ (σ x).im = 0)
    (hnonvan1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ᵐ x ∂((volume : Measure R3).restrict X),
        c₀ ≤ ‖resolventTotalField
          (dampedPhysicalFreqScaledSystem3D (k := k) hγ_max θ hX Y hY hR hXsub s)
          (lInfToSupportedL2ND hX hR hXsub (Complex.I • σ)) x‖) :
    let S₁ := dampedPhysicalFreqScaledSystem3D (k := k) hγ_max θ hX Y hY hR hXsub
    let η_abs := Complex.I • σ
    let η_star := lInfToSupportedL2ND hX hR hXsub η_abs
    let K_multi := multiAnglePapoulisGerchbergCLM hX Y hY hT
    (∀ s ∈ Set.Icc (0 : ℝ) 1,
      IsUnit (1 - (S₁ s).G η_star) ∧
      (∀ φ : 𝓢(R3, ℂ),
        ∫ x : R3, dampedHelmholtzVolumeRaw k γ_max (s * k) η_star
            (resolventTotalField (S₁ s) η_star) x *
            (Δ φ x + ((k : ℂ) + Complex.I * (γ_max : ℂ)) ^ 2 * φ x) =
          -(((s * k) ^ 2 : ℝ) : ℂ) *
            ∫ y in X, ((η_star : L2R 3) y * resolventTotalField (S₁ s) η_star y) * φ y)) ∧
    SpatialArrayFixedWaveOracleFreeCert3D k θ hX Y hY hR hXsub
      (by linarith only [hR, hRL] : 0 < L) S₁ K_multi η_abs := by
  intro S₁ η_abs η_star K_multi
  have hL : 0 < L := by linarith only [hR, hRL]
  have hmap : η_star = Complex.I • lInfToSupportedL2ND hX hR hXsub σ :=
    map_smul (lInfToSupportedL2ND hX hR hXsub) Complex.I σ
  have hgood : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      IsUnit (1 - (S₁ s).G η_star) ∧
        ∃ K_s : (ι → L2R 3) →L[ℂ] SupportedL2 X hX,
          ∀ x : SupportedL2 X hX, K_s (distortedBornDeriv (S₁ s) η_star x) = x := fun s hs => by
    let S_j := dampedHelmholtzFreqScaledSystem3D (k := k) hγ_max θ hX (jointMask Y)
      (measurableSet_jointMask Y hY) hR hXsub (s * k)
    have hunit_I : IsUnit (1 - S_j.G (Complex.I • lInfToSupportedL2ND hX hR hXsub σ)) :=
      (isUnit_one_sub_G_dampedHelmholtz3D_of_absorbing hk hγ_max θ hX (jointMask Y)
        (measurableSet_jointMask Y hY) hR hXsub (s * k) σ hσ_nn).1
    obtain ⟨c₀, hc₀, hu_pos⟩ := hnonvan1 s hs
    have hu_pos_I : ∀ᵐ x ∂((volume : Measure R3).restrict X),
        c₀ ≤ ‖resolventTotalField S_j (Complex.I • lInfToSupportedL2ND hX hR hXsub σ) x‖ := by
      have hrf : resolventTotalField (S₁ s) η_star =
          resolventTotalField S_j (Complex.I • lInfToSupportedL2ND hX hR hXsub σ) :=
        resolventTotalField_eq_of_G_u₀ (S₁ s) S_j rfl rfl hmap
      filter_upwards [hu_pos] with x hx
      rwa [← hrf]
    have hK_s := exists_distortedBorn_leftInv_dampedHelmholtz3D_of_nonvanishing hγ_max θ hX
      (jointMask Y) (measurableSet_jointMask Y hY) hR hXsub hT (s * k)
      (Complex.I • lInfToSupportedL2ND hX hR hXsub σ) hunit_I hc₀ hu_pos_I
    have hK_m := exists_distortedBorn_leftInv_of_pushForward (S₁ s) S_j
      (spectralFusionCLM Y hY) rfl rfl (spectralFusionCLM_multiDetectorMaskedMeasBilin k θ hX Y hY)
      (Complex.I • lInfToSupportedL2ND hX hR hXsub σ) hK_s
    refine ⟨isUnit_one_sub_bilin_congr rfl hmap hunit_I, ?_⟩
    exact (congrArg (fun z => ∃ K : (ι → L2R 3) →L[ℂ] SupportedL2 X hX,
      ∀ v : SupportedL2 X hX, K (distortedBornDeriv (S₁ s) z v) = v) hmap).mpr hK_m
  have hvac := abstract_vacuum_oracleFree_multiFreq_morozov S₁ K_multi η_star
    (continuousOnSystem_dampedPhysicalFreqScaledSystem3D (k := k) hγ_max θ hX Y hY hR hXsub) hgood
    (fun r hr => exists_lowFreq_bornBall_entry_dampedPhysical (k := k) hγ_max θ hX Y hY hR hXsub hT
      η_star hr)
  refine ⟨fun s hs => ⟨(hgood s hs).1, fun φ =>
      dampedHelmholtz_volumeRaw_distributional k hγ_max (s * k) hXsub η_star _ φ⟩, ?_⟩
  unfold SpatialArrayFixedWaveOracleFreeCert3D
  obtain ⟨ω_0, κ_path, M_path, r_path, M, K_param, hω0_pos, hω0_le1, hκ_pos, hM_nn, hr_pos, hM,
    hborn, htube, hmor⟩ := hvac
  refine ⟨ω_0, κ_path, M_path, r_path, M, K_param, hω0_pos, hω0_le1, hκ_pos, hM_nn, hr_pos, hM,
    hborn, htube, ?_⟩
  intro t_seq S_seq K_sel α S_H_norm β S_meas ε_x ε_s δ_gn N N_s
    hα hSH hsob_sum hsob_le hN hβ hSm hεs_pos hεs_le hδ_gn hNs hεs_bd hδ_bd hδ_small hKδ
    g_seq y_seq hstage K_bal t₀
  have hKbal_le : K_bal ≤ adaptiveLatticeOrder t₀ := by
    have hlog_le : Nat.log 2 (K_bal + 1) + 1 ≤ t₀ := le_max_left _ _
    simpa [stage2TowerOrder] using le_stage2TowerOrder_of_log_le 0 K_bal t₀ hlog_le
  have ht0_iter : Nat.ceil (Real.log (r_path / (4 * κ_path * δ_gn)) / Real.log 2) ≤ t₀ + 2 :=
    (le_max_right _ _).trans (Nat.le_add_right t₀ 2)
  let ε_P0 : ℝ := L ^ α * S_H_norm / ((K_bal + 1 : ℕ) : ℝ) ^ α
  have hεP0_nn : 0 ≤ ε_P0 := by dsimp only [ε_P0]; positivity
  have hproj0 : ‖η_star - galerkinLatticeProjND hX hL (adaptiveLatticeOrder t₀) η_star‖ ≤ ε_P0 := by
    have hmono : L ^ α * S_H_norm / ((adaptiveLatticeOrder t₀ + 1 : ℕ) : ℝ) ^ α ≤ ε_P0 := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.succ_le_succ hKbal_le) hα.le
    exact (norm_sub_galerkinLatticeProjND_le hX hR hXsub hRL η_abs hα hSH hsob_sum hsob_le
      (adaptiveLatticeOrder t₀)).trans hmono
  have hbal : (1 + 4 * κ_path * M_path) * ε_P0 ≤ 4 * κ_path * δ_gn :=
    multiFreqBalancedOrder_error_le hL hα hSH hκ_pos hM_nn hδ_gn
  have hϕ_noise : ∀ j : ℕ, j ≤ M →
      ‖spatialArrayMultiFreqSynthSeqND hL Y hY N_s ε_s y_seq j -
        resolventForwardMap (S_seq j) η_star‖ ≤ δ_gn := fun j hj => by
    obtain ⟨hg_cont, hg_supp, hg_ae, hs2_sum, hs2_le, hnoise_y⟩ := hstage j hj
    have hfwd_j : resolventForwardMap (S_seq j) η_star =
        fun v => spectralProj (Y v)ᶜ (hY v).compl
          (scatteredSourceOp k θ hX η_star (resolventTotalField (S_seq j) η_star)) := by
      unfold resolventForwardMap
      funext v
      exact multiDetectorMaskedMeasBilin_apply k θ hX Y hY η_star _ v
    rw [hfwd_j]
    exact (norm_spatialArrayLepskiiSensorSynthND_sub_maskedSource_3D_le k θ hX Y hY hR hXsub hRL
      η_abs (resolventTotalField (S_seq j) η_star) hβ hSm hεs_pos hεs_le hNs hεs_bd (g_seq j)
      (y_seq j) hg_cont hg_supp hg_ae hs2_sum hs2_le hnoise_y).trans hδ_bd
  obtain ⟨ht_le, hall, hlin⟩ :=
    hmor (fun t => galerkinLatticeProjND hX hL (adaptiveLatticeOrder t))
      (fun t => galerkinLatticeProjND_idem hX hL (adaptiveLatticeOrder t))
      (fun t => norm_galerkinLatticeProjND_le_one hX hL (adaptiveLatticeOrder t))
      N (spatialArrayMultiFreqSynthSeqND hL Y hY N_s ε_s y_seq) hN hδ_gn hδ_small hKδ hϕ_noise
      t₀ hεP0_nn hproj0 hbal ht0_iter
  refine ⟨ht_le, finrank_galerkinLatticeSubspaceND_le hX hL _, fun j hj => ?_, hlin⟩
  obtain ⟨hPj, herr, hunit⟩ := hall j hj
  exact ⟨(galerkinLatticeSubspaceND hX hL _).starProjection_eq_self_iff.mp hPj, herr, hunit⟩

/-- **Certificate Predicate for the Two-Phase Vacuum-to-Undamped Physical 3D Helmholtz Solver
(ZERO Initial Guess `η_init` near `η_*`, ZERO Born Smallness, 100% Raw Spatial Point Sensors):**
chains Phase 1 (`ω : 0 → k` at `γ = γ_max`, vacuum-initialized via `K_multi`) automatically into
Phase 2 (`γ : γ_max → 0` at `ω = k`), delivering `recon_final ∈ V_{K₂}` for literal undamped
physical 3D outgoing Helmholtz (`γ = 0`) at optimal linear accuracy `≤ 8 κ₂ (1 + 10 κ₂ M₂) δ₂`! -/
def TwoPhaseVacuumToUndampedCert3D {ι : Type*} [Fintype ι] {k γ_max R L : ℝ}
    (hγ_max : 0 < γ_max) (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hL : 0 < L)
    (K_multi : (ι → L2R 3) →L[ℂ] SupportedL2 X hX) (η_abs : LInfR3 X) : Prop :=
  let η_star := lInfToSupportedL2ND hX hR hXsub η_abs
  let S₁ := dampedPhysicalFreqScaledSystem3D (k := k) hγ_max θ hX Y hY hR hXsub
  let S₂ := dampingAnnealingSystem3D k θ hX Y hY hR hXsub γ_max
  ∃ (ω_0 κ₁ M₁ r₁ : ℝ) (N_st1 : ℕ)
    (K_p1 : ℝ → SupportedL2 X hX → ((ι → L2R 3) →L[ℂ] SupportedL2 X hX))
    (κ₂ M₂ r₂ : ℝ) (N_st2 : ℕ)
    (K_p2 : ℝ → SupportedL2 X hX → ((ι → L2R 3) →L[ℂ] SupportedL2 X hX)),
    0 < ω_0 ∧ ω_0 ≤ 1 ∧ 0 < κ₁ ∧ 0 ≤ M₁ ∧ 0 < r₁ ∧ 1 ≤ N_st1 ∧
    0 < κ₂ ∧ 0 ≤ M₂ ∧ 0 < r₂ ∧ 1 ≤ N_st2 ∧
    let t1 : ℕ → ℝ := fun j => ω_0 + ((j : ℝ) / (N_st1 : ℝ)) * (1 - ω_0)
    let S1_seq := fun j => S₁ (t1 j)
    let K1_sel := fun j => K_p1 (t1 j)
    let t2 : ℕ → ℝ := fun j => (j : ℝ) / (N_st2 : ℝ)
    let S2_seq := fun j => S₂ (t2 j)
    let K2_sel := fun j => K_p2 (t2 j)
    ∀ {α S_H_norm β S_meas ε_x1 ε_s1 δ₁ ε_x2 ε_s2 δ₂ : ℝ} (N N_s1 N_s2 : ℕ),
      0 < α → 0 ≤ S_H_norm →
      Summable (fun m : Fin 3 → ℤ =>
        ‖latticeFreqND L m‖ ^ (2 * α) *
          ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η_abs) (latticeFreqND L m)‖ ^ 2) →
      L ^ 3 * ∑' m : Fin 3 → ℤ,
        ‖latticeFreqND L m‖ ^ (2 * α) *
          ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η_abs) (latticeFreqND L m)‖ ^ 2 ≤
            S_H_norm ^ 2 →
      1 ≤ N → (3 : ℝ) / 2 < β → 0 ≤ S_meas →
      0 < ε_s1 → ε_s1 ≤ stage2LepskiiThresholdND 3 L β S_meas → 0 < δ₁ →
      2 * adaptiveLatticeOrder (stage2SensorHorizonND ε_s1) + 1 ≤ N_s1 →
      spatialDFTAliasingConstND 3 β * L ^ (β + (3 : ℝ) / 2) * S_meas / (N_s1 : ℝ) ^ β +
          L ^ 3 * ε_x1 ≤ ε_s1 →
      stage2LepskiiConstND 3 L β S_meas * ε_s1 ^ (2 * β / (2 * β + (3 : ℝ))) ≤ δ₁ →
      64 * κ₁ * (1 + 10 * κ₁ * M₁) * δ₁ ≤ r₁ →
      ‖K_multi‖ * δ₁ ≤ r₁ / 24 →
      96 * κ₁ * (1 + 10 * κ₁ * M₁) * δ₁ ≤ r₂ →
      0 < ε_s2 → ε_s2 ≤ stage2LepskiiThresholdND 3 L β S_meas → 0 < δ₂ →
      2 * adaptiveLatticeOrder (stage2SensorHorizonND ε_s2) + 1 ≤ N_s2 →
      spatialDFTAliasingConstND 3 β * L ^ (β + (3 : ℝ) / 2) * S_meas / (N_s2 : ℝ) ^ β +
          L ^ 3 * ε_x2 ≤ ε_s2 →
      stage2LepskiiConstND 3 L β S_meas * ε_s2 ^ (2 * β / (2 * β + (3 : ℝ))) ≤ δ₂ →
      64 * κ₂ * (1 + 10 * κ₂ * M₂) * δ₂ ≤ r₂ →
      ∀ (g₁ : ℕ → R3 → ℂ) (y₁ : ℕ → ι → (Fin 3 → Fin N_s1) → ℂ)
        (g₂ : ℕ → R3 → ℂ) (y₂ : ℕ → ι → (Fin 3 → Fin N_s2) → ℂ),
        (∀ j : ℕ, j ≤ N_st1 →
          let u_j := resolventTotalField (S1_seq j) η_star
          Continuous (g₁ j) ∧ (∀ x : R3, R < ‖x‖ → g₁ j x = 0) ∧
          (g₁ j =ᵐ[volume] scatteredSourceFun k θ η_star u_j) ∧
          Summable (fun m : Fin 3 → ℤ =>
            ‖latticeFreqND L m‖ ^ (2 * β) *
              ‖((L ^ 3 : ℝ) : ℂ)⁻¹ *
                𝓕 (scatteredSourceFun k θ η_star u_j) (latticeFreqND L m)‖ ^ 2) ∧
          L ^ 3 * ∑' m : Fin 3 → ℤ,
            ‖latticeFreqND L m‖ ^ (2 * β) *
              ‖((L ^ 3 : ℝ) : ℂ)⁻¹ *
                𝓕 (scatteredSourceFun k θ η_star u_j) (latticeFreqND L m)‖ ^ 2 ≤ S_meas ^ 2 ∧
          (∀ v : ι, ∀ p : Fin 3 → Fin N_s1,
            ‖y₁ j v p - g₁ j (spatialGridPointND L N_s1 p)‖ ≤ ε_x1)) →
        (∀ j : ℕ, j ≤ N_st2 →
          let u_j := resolventTotalField (S2_seq j) η_star
          Continuous (g₂ j) ∧ (∀ x : R3, R < ‖x‖ → g₂ j x = 0) ∧
          (g₂ j =ᵐ[volume] scatteredSourceFun k θ η_star u_j) ∧
          Summable (fun m : Fin 3 → ℤ =>
            ‖latticeFreqND L m‖ ^ (2 * β) *
              ‖((L ^ 3 : ℝ) : ℂ)⁻¹ *
                𝓕 (scatteredSourceFun k θ η_star u_j) (latticeFreqND L m)‖ ^ 2) ∧
          L ^ 3 * ∑' m : Fin 3 → ℤ,
            ‖latticeFreqND L m‖ ^ (2 * β) *
              ‖((L ^ 3 : ℝ) : ℂ)⁻¹ *
                𝓕 (scatteredSourceFun k θ η_star u_j) (latticeFreqND L m)‖ ^ 2 ≤ S_meas ^ 2 ∧
          (∀ v : ι, ∀ p : Fin 3 → Fin N_s2,
            ‖y₂ j v p - g₂ j (spatialGridPointND L N_s2 p)‖ ≤ ε_x2)) →
        let η_phase1 := spatialArrayOracleFreeMultiFreqStageND hX hL Y hY S1_seq K1_sel K_multi
          N_st1 N N_s1 κ₁ M₁ r₁ ε_s1 δ₁ y₁ N_st1
        let ϕ₂ := spatialArrayMultiFreqSynthSeqND hL Y hY N_s2 ε_s2 y₂
        let P_tower := fun t => galerkinLatticeProjND hX hL (adaptiveLatticeOrder t)
        let u₂ := multiFreqGalerkinTowerStage S2_seq K2_sel P_tower N ϕ₂ η_phase1
        let τ₂ := (1 + 20 * κ₂ * M₂) * δ₂
        let t_stop2 := multiFreqMorozovStopIndex S2_seq N_st2 r₂ τ₂ ϕ₂ η_phase1 u₂
        let recon_final := multiFreqMorozovStageRecon S2_seq N_st2 r₂ τ₂ ϕ₂ η_phase1 u₂ N_st2
        let K_stop2 := adaptiveLatticeOrder t_stop2
        ‖η_phase1 - η_star‖ ≤ r₂ / 12 ∧
          recon_final ∈ galerkinLatticeSubspaceND hX hL K_stop2 ∧
          Module.finrank ℂ (galerkinLatticeSubspaceND hX hL K_stop2) ≤ (2 * K_stop2 + 1) ^ 3 ∧
          IsUnit (1 - (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0).G recon_final) ∧
          ‖recon_final - η_star‖ ≤ 8 * κ₂ * (1 + 10 * κ₂ * M₂) * δ₂

private theorem isUnit_dampingAnnealing_end_eq_zero {ι : Type*} [Fintype ι]
    (k : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (γ_max : ℝ) {N_st2 : ℕ} (hN : 1 ≤ N_st2)
    {η : SupportedL2 X hX}
    (hunit : IsUnit (1 -
      (dampingAnnealingSystem3D k θ hX Y hY hR hXsub γ_max ((N_st2 : ℝ) / (N_st2 : ℝ))).G η)) :
    IsUnit (1 - (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0).G η) := by
  have hS : dampingAnnealingSystem3D k θ hX Y hY hR hXsub γ_max ((N_st2 : ℝ) / (N_st2 : ℝ)) =
      dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0 := by
    have hpos : (N_st2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold dampingAnnealingSystem3D
    rw [div_self hpos, sub_self, zero_mul]
  exact isUnit_one_sub_bilin_congr (congrArg LippmannSchwingerSystem.G hS.symm) rfl hunit

private theorem twoPhase_cert_of_phase_certs {ι : Type*} [Fintype ι] {k γ_max R L : ℝ}
    (hγ_max : 0 < γ_max) (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hL : 0 < L) (K_multi : (ι → L2R 3) →L[ℂ] SupportedL2 X hX) (η_abs : LInfR3 X)
    (hcert1 : SpatialArrayFixedWaveOracleFreeCert3D k θ hX Y hY hR hXsub hL
      (dampedPhysicalFreqScaledSystem3D (k := k) hγ_max θ hX Y hY hR hXsub) K_multi η_abs)
    (hcert2 : DampingAnnealingSpatialArrayOracleFreeCert3D k θ hX Y hY hR hXsub hL γ_max η_abs) :
    TwoPhaseVacuumToUndampedCert3D (k := k) hγ_max θ hX Y hY hR hXsub hL K_multi η_abs := by
  unfold TwoPhaseVacuumToUndampedCert3D
  intro η_star S₁ S₂
  obtain ⟨ω_0, κ₁, M₁, r₁, N_st1, K_p1, hω0_pos, hω0_le1, hκ₁_pos, hM₁_nn, hr₁_pos, hNst1, _, _,
    hrun1⟩ := hcert1
  obtain ⟨κ₂, M₂, r₂, N_st2, K_p2, hκ₂_pos, hM₂_nn, hr₂_pos, hNst2, _, hrun2⟩ := hcert2
  refine ⟨ω_0, κ₁, M₁, r₁, N_st1, K_p1, κ₂, M₂, r₂, N_st2, K_p2,
    hω0_pos, hω0_le1, hκ₁_pos, hM₁_nn, hr₁_pos, hNst1, hκ₂_pos, hM₂_nn, hr₂_pos, hNst2, ?_⟩
  intro t1 S1_seq K1_sel t2 S2_seq K2_sel
    α S_H_norm β S_meas ε_x1 ε_s1 δ₁ ε_x2 ε_s2 δ₂ N N_s1 N_s2
    hα hSH hsob_sum hsob_le hN hβ hSm hεs1_pos hεs1_le hδ1 hNs1 hεs1_bd hδ1_bd hδ1_sm hKδ1
    hhandoff hεs2_pos hεs2_le hδ2 hNs2 hεs2_bd hδ2_bd hδ2_sm g₁ y₁ g₂ y₂ hst1 hst2
    η_phase1 ϕ₂ P_tower u₂ τ₂ t_stop2 recon_final K_stop2
  have h1 := hrun1 N N_s1 hα hSH hsob_sum hsob_le hN hβ hSm hεs1_pos hεs1_le hδ1
    hNs1 hεs1_bd hδ1_bd hδ1_sm hKδ1 g₁ y₁ hst1
  have hphase1_bd : ‖η_phase1 - η_star‖ ≤ r₂ / 12 := by
    have h1_end := h1.2.2.2 N_st1 hNst1 le_rfl
    linarith only [h1_end, hhandoff]
  have h2 := hrun2 N N_s2 η_phase1 hphase1_bd hα hSH hsob_sum hsob_le hN
    hβ hSm hεs2_pos hεs2_le hδ2 hNs2 hεs2_bd hδ2_bd hδ2_sm g₂ y₂ hst2
  have hend := h2.2.2.1 N_st2 le_rfl
  exact ⟨hphase1_bd, hend.1, h2.2.1,
    isUnit_dampingAnnealing_end_eq_zero k θ hX Y hY hR hXsub γ_max hNst2 hend.2.2,
    h2.2.2.2 N_st2 hNst2 le_rfl⟩

/-- **CROWN THEOREM OF STEP 44 — TWO-PHASE VACUUM-TO-UNDAMPED PHYSICAL 3D HELMHOLTZ SOLVER
(ZERO INITIAL GUESS `η_init` NEAR `η_*`, ZERO BORN SMALLNESS, ZERO NON-RESONANCE AT `γ > 0`,
ZERO `K_t` ANYWHERE, 100% RAW SPATIAL-POINT-SENSOR-ARRAY-IN → 100% FINITE-DIM `V_{K₂}`-OUT!):**
for EVERY `k > 0`, `‖θ‖ = 1`, `γ_max > 0`, `X ⊆ closedBall 0 R`, `2 R < L`, multi-detector `Y` with
`‖P_X P_{jointMask Y}‖ < 1` (e.g., Pillar #6B FUP `twoViewBlindMask k`!), and EVERY arbitrarily
strong absorbing contrast `η = i σ` (`σ ≥ 0`) that is non-resonant at the single undamped endpoint
`γ = 0` and has nonvanishing fields along the two-phase `(ω, γ)` L-path:
1. **Exact Phase 1 / Phase 2 Junction:** `S₁ 1 = S₂ 0` identically (`ω = k`, `γ = γ_max`);
2. **Literal Undamped Physical 3D Outgoing Helmholtz PDE**
   (`Helmholtz3DBeyondBornPhysicalWavefieldCert`) at the target `γ = 0`;
3. **Full `TwoPhaseVacuumToUndampedCert3D`:** Phase 1 sweeps `ω : 0 → k` from literal vacuum via
   `K_multi`, hands off `η_phase1 ∈ V_{K₁}` automatically inside `‖η_phase1 - η_*‖ ≤ r₂ / 12` to
   Phase 2 (`γ : γ_max → 0`), and delivers `recon_final ∈ V_{K₂}` for literal undamped physical
   3D outgoing Helmholtz at optimal linear accuracy `≤ 8 κ₂ (1 + 10 κ₂ M₂) δ₂`! -/
theorem twoPhase_vacuum_to_undamped_helmholtz3D_absorbing_solver {ι : Type*} [Fintype ι]
    {k γ_max R L : ℝ} (hk : 0 < k) {θ : R3} (hθ : ‖θ‖ = 1) (hγ_max : 0 < γ_max)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    (σ : LInfR3 X)
    (hσ_nn : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ (σ x).re ∧ (σ x).im = 0)
    (hunit0 :
      IsUnit (1 - (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0).G
        (lInfToSupportedL2ND hX hR hXsub (Complex.I • σ))))
    (hnonvan1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ᵐ x ∂((volume : Measure R3).restrict X),
        c₀ ≤ ‖resolventTotalField
          (dampedPhysicalFreqScaledSystem3D (k := k) hγ_max θ hX Y hY hR hXsub s)
          (lInfToSupportedL2ND hX hR hXsub (Complex.I • σ)) x‖)
    (hnonvan2 :
      let η_star := lInfToSupportedL2ND hX hR hXsub (Complex.I • σ)
      let S_A := dampingAnnealingSystem3D k θ hX Y hY hR hXsub γ_max
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ c₀ : ℝ, 0 < c₀ ∧
        ∀ᵐ x ∂((volume : Measure R3).restrict X),
          c₀ ≤ ‖resolventTotalField (S_A t) η_star x‖) :
    let η_abs := Complex.I • σ
    let η_star := lInfToSupportedL2ND hX hR hXsub η_abs
    let S₁ := dampedPhysicalFreqScaledSystem3D (k := k) hγ_max θ hX Y hY hR hXsub
    let S₂ := dampingAnnealingSystem3D k θ hX Y hY hR hXsub γ_max
    let K_multi := multiAnglePapoulisGerchbergCLM hX Y hY hT
    let hL : 0 < L := by linarith only [hR, hRL]
    S₁ 1 = S₂ 0 ∧
    Helmholtz3DBeyondBornPhysicalWavefieldCert (fun _ : ι => k) (fun _ : ι => θ)
      hX Y hY hR hXsub η_star ∧
    TwoPhaseVacuumToUndampedCert3D (k := k) hγ_max θ hX Y hY hR hXsub hL K_multi η_abs := by
  have h1 := phase1_physicalFreq_spatialArray_cert hk hγ_max θ hX Y hY hR hXsub hRL hT
    σ hσ_nn hnonvan1
  have h2 := absorbing_dampingAnnealing_to_undamped_helmholtz3D hk hθ hγ_max hX Y hY hR hXsub hRL
    hT σ hσ_nn hunit0 hnonvan2
  exact ⟨dampedPhysicalFreqScaledSystem3D_one_eq_dampingAnnealing_zero (k := k) hγ_max θ hX Y hY
      hR hXsub,
    h2.2.1,
    twoPhase_cert_of_phase_certs hγ_max θ hX Y hY hR hXsub (by linarith only [hR, hRL])
      (multiAnglePapoulisGerchbergCLM hX Y hY hT) (Complex.I • σ) h1.2 h2.2.2.2.2.2⟩

end MultiAngleDampingAnnealingAndTwoPhase

end MathlibExt.Analysis.Scattering.MultiAngleDampedHelmholtzZeroHypND
