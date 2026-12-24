/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SpatialArrayDampedHelmholtzZeroHypND

/-!
# Quantitative Limiting Absorption Principle (`γ → 0⁺`), Complex-Wavenumber Far-Field Asymptotics &
Damping-Annealing Continuation into Undamped Physical 3D Helmholtz Beyond Born's Radius (`Step 43`)

Track A Central Spine **Step 43**: bridges Steps 40–42's oscillatory damped outgoing 3D Helmholtz
operator `(Δ + (k + i γ)²) u = -k² (1_X η u)` (`γ > 0`) continuously and quantitatively into the
**literal undamped physical 3D outgoing Helmholtz PDE** `(Δ + k² (1 + η)) u = 0` (`γ = 0`)
**ARBITRARILY FAR BEYOND BORN'S CONVERGENCE RADIUS**!

## Main Results

1. **Global `O(|γ₁ - γ₂|)` Singularity-Free Lipschitz Continuity in Damping `γ ∈ ℝ` (`Section 1`):**
   - `norm_dampedGreen3D_sub_dampedGreen3D_le`: exact `1 / ‖z‖` singularity cancellation proving
     `‖G_{γ₁ - i k}(z) - G_{γ₂ - i k}(z)‖ ≤ |γ₁ - γ₂| / (4 π)` uniformly for ALL `z ∈ ℝ³` and
     ALL `γ₁, γ₂ ≥ 0`!
   - `dampedAbsorptionVolumeBilin3D` & `dampedAbsorptionHelmholtz3DSystem`: unified damped-to-
     undamped 3D Helmholtz scattering operator parameterized across ALL `γ ∈ ℝ` via `max γ 0`,
     matching `helmholtzVolumeBilin k` identically at `γ = 0, ω = k` and
     `dampedHelmholtzVolumeBilin3D` identically for every `γ > 0`, with global operator-norm
     Lipschitz bound
     `‖G(γ₁, ω) - G(γ₂, ω)‖ ≤ ω² |γ₁ - γ₂| √(R³ / (12 π))`.
   - `helmholtz3DBeyondBornPhysicalWavefieldCert_of_dampedAbsorption_zero`: lifts non-resonance at
     `γ = 0` diagonally to the full literal `Helmholtz3DBeyondBornPhysicalWavefieldCert`
     (Lippmann–Schwinger equation + whole-space distributional PDE + classical exterior PDE +
     `O(r⁻²)` far-field + literal outgoing Sommerfeld radiation).

2. **Exact `O(γ)` Limiting Absorption Principle (`γ → 0⁺`) Beyond Born's Radius (`Section 2`):**
   - `limiting_absorption_beyondBorn_wavefield_and_forwardMap` &
     `tendsto_limiting_absorption_beyondBorn_3D`: for EVERY arbitrarily strong non-resonant
     undamped 3D contrast `η_*` (`IsUnit (1 - (S 0).G η_*)`, **ZERO Born smallness!**), proves
     persistence of non-resonance on `[0, γ₀]`, explicit `O(γ)` resolvent, total-wavefield, and
     forward-map convergence (`‖u_γ - u_0‖ ≤ C_u γ`, `‖Φ_γ - Φ_0‖ ≤ C_Φ γ`), and `Tendsto` along
     `𝓝[≥] 0`.
   - `limiting_absorption_beyondBorn_dbim_tube_transfer`: exact `O(γ)` joint DBIM tube transfer
     from undamped `γ = 0` to `γ ∈ [0, γ₀]`, including cross-model recovery where running the
     damped-`γ` DBIM solver on noisy undamped data converges at rate
     `(1/2)^n ‖η_* - η_bg‖ + 8 κ_* (δ + C_Φ γ)`.

3. **Quantitative `O(e^{-γ (r - R)} / r²)` Damped Outgoing Far-Field Expansion, Complex-Wavenumber
   Laplace–Fourier Limit & `O(γ)` Far-Field Limiting Absorption (`Section 3`):**
   - `dampedFarFieldAmplitude3D`, `norm_dampedGreen3D_sub_asymptotic_le`,
     `norm_dampedHelmholtzVolumeRaw_sub_farField_le`, and `tendsto_dampedFarFieldAmplitude3D`:
     proves `lim_{r → ∞} r e^{(γ - i k) r} u^s_{k,γ}(r ω) = dampedFarFieldAmplitude3D k γ ω η u ω`
     at quantitative rate `O(e^{γ R} / r)` for EVERY `γ ≥ 0`, `‖ω‖ = 1`!
   - `norm_dampedFarFieldAmplitude3D_sub_farFieldAmplitude3D_le` &
     `tendsto_limiting_absorption_farFieldAmplitude3D`: proves exact `O(γ)` Limiting Absorption
     convergence `dampedFarFieldAmplitude3D k γ k η_* u_γ ω → farFieldAmplitude3D k η_* u_0 ω`
     as `γ → 0⁺` for EVERY arbitrarily strong non-resonant 3D contrast `η_*`!

4. **Damping-Annealing Continuation (`γ(t) = (1 - t) γ_max`, `γ : γ_max → 0`) into Undamped
   Physical 3D Helmholtz + 100% Spatial-Point-Sensor-Array-In → Finite-Dim `V_{K(t_stop)}`-Out
   Solver (`Section 4`):**
   - `dampingAnnealing_spatialArray_oracleFree_to_undamped_helmholtz3D`: along `γ : γ_max → 0`,
     simultaneously certifies whole-space distributional damped PDE + complex-wavenumber far-field
     limit at every `t ∈ [0, 1)`, literal undamped `Helmholtz3DBeyondBornPhysicalWavefieldCert` +
     `O(γ)` Limiting Absorption at `t = 1` (`γ = 0`), AND Heine–Borel multi-stage raw spatial
     point-sensor DFT → finite-dim `V_{K(t_stop)}` observable Morozov continuation with ZERO error
     accumulation!
   - `absorbing_dampingAnnealing_to_undamped_helmholtz3D`: for absorbing contrasts `η = i σ`
     (`σ ≥ 0`, `k > 0`), discharges non-resonance and exact closed-form multi-detector `K_γ`
     AUTOMATICALLY at every `γ ∈ (0, γ_max]` via oscillatory Plancherel accretivity + spectral
     fusion, requiring non-resonance ONLY at the single undamped endpoint `γ = 0`!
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

namespace MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND

/-!
## Section 1: Global `O(|γ₁ - γ₂|)` Singularity-Free Lipschitz Continuity in Damping `γ ∈ ℝ`
-/

section DampingLipschitzOperator

/-- At zero damping `γ = 0`, `dampedGreen3D (dampedHelmholtzAlpha k 0)` coincides identically with
the undamped outgoing 3D Helmholtz Green's kernel `helmholtzGreen3D k`. -/
theorem dampedGreen3D_dampedHelmholtzAlpha_zero (k : ℝ) (z : R3) :
    dampedGreen3D (dampedHelmholtzAlpha k 0) z = helmholtzGreen3D k z := by
  unfold dampedGreen3D dampedHelmholtzAlpha helmholtzGreen3D
  congr 2
  simp

/-- Sharp `1`-Lipschitz bound `|e^{-a} - e^{-b}| ≤ |a - b|` for all `a, b ≥ 0`. -/
theorem abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  let f : ℝ → ℝ := fun t => Real.exp (-t)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (-Real.exp (-t)) (Set.Ici 0) t :=
    fun t _ => by
      have h1 : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
      have h2 := h1.exp
      simpa [f, mul_neg_one] using h2.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Ici (0 : ℝ), ‖-Real.exp (-t)‖ ≤ (1 : ℝ) := fun t ht => by
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hle : -t ≤ 0 := neg_nonpos.mpr ht
    exact Real.exp_le_one_iff.mpr hle
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f)
    hderiv hbound (convex_Ici 0) hb ha
  simpa [f, Real.norm_eq_abs, one_mul] using hlip

/-- **Exact `1 / ‖z‖` Singularity Cancellation for Damped 3D Helmholtz Green's Kernels:**
for EVERY wavenumber `k : ℝ`, EVERY `γ₁, γ₂ ≥ 0`, and EVERY `z ∈ ℝ³`,
`‖G_{γ₁ - i k}(z) - G_{γ₂ - i k}(z)‖ ≤ |γ₁ - γ₂| / (4 π)` (with NO `1 / ‖z‖` singularity!). -/
theorem norm_dampedGreen3D_sub_dampedGreen3D_le (k : ℝ) {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁)
    (hγ₂ : 0 ≤ γ₂) (z : R3) :
    ‖dampedGreen3D (dampedHelmholtzAlpha k γ₁) z -
        dampedGreen3D (dampedHelmholtzAlpha k γ₂) z‖ ≤
      |γ₁ - γ₂| / (4 * Real.pi) := by
  by_cases hz : ‖z‖ = 0
  · unfold dampedGreen3D
    simp only [hz, mul_zero, Complex.ofReal_zero, div_zero, sub_self, norm_zero]
    positivity
  · have hnz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)
    have hfactor : ∀ γ : ℝ,
        Complex.exp (-dampedHelmholtzAlpha k γ * (‖z‖ : ℂ)) =
          ((Real.exp (-γ * ‖z‖) : ℝ) : ℂ) *
            Complex.exp (((k * ‖z‖ : ℝ) : ℂ) * Complex.I) := fun γ => by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      unfold dampedHelmholtzAlpha
      push_cast
      ring
    have hsub :
        dampedGreen3D (dampedHelmholtzAlpha k γ₁) z -
          dampedGreen3D (dampedHelmholtzAlpha k γ₂) z =
        (((Real.exp (-γ₁ * ‖z‖) - Real.exp (-γ₂ * ‖z‖) : ℝ) : ℂ) *
          Complex.exp (((k * ‖z‖ : ℝ) : ℂ) * Complex.I)) /
          ((4 * Real.pi * ‖z‖ : ℝ) : ℂ) := by
      unfold dampedGreen3D
      rw [hfactor γ₁, hfactor γ₂, ← sub_div, ← sub_mul]
      push_cast
      rfl
    rw [hsub, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 4 * Real.pi * ‖z‖)]
    have hexp_le : |Real.exp (-γ₁ * ‖z‖) - Real.exp (-γ₂ * ‖z‖)| ≤ |γ₁ - γ₂| * ‖z‖ := by
      have h1 : |Real.exp (-(γ₁ * ‖z‖)) - Real.exp (-(γ₂ * ‖z‖))| ≤
          |γ₁ * ‖z‖ - γ₂ * ‖z‖| :=
        abs_exp_neg_sub_exp_neg_le (mul_nonneg hγ₁ hnz_pos.le) (mul_nonneg hγ₂ hnz_pos.le)
      have h2 : |γ₁ * ‖z‖ - γ₂ * ‖z‖| = |γ₁ - γ₂| * ‖z‖ := by
        rw [← sub_mul, abs_mul, abs_of_pos hnz_pos]
      simpa only [neg_mul] using h1.trans_eq h2
    calc |Real.exp (-γ₁ * ‖z‖) - Real.exp (-γ₂ * ‖z‖)| / (4 * Real.pi * ‖z‖)
        ≤ (|γ₁ - γ₂| * ‖z‖) / (4 * Real.pi * ‖z‖) :=
          div_le_div_of_nonneg_right hexp_le (by positivity)
      _ = |γ₁ - γ₂| / (4 * Real.pi) := by
          field_simp [hnz_pos.ne', Real.pi_ne_zero]

/-- Unified damped-to-undamped 3D outgoing Helmholtz Green's kernel parameterized over all `γ : ℝ`
via `max γ 0`: coincides with `helmholtzGreen3D k` for `γ ≤ 0` and with
`dampedGreen3D (dampedHelmholtzAlpha k γ)` for `γ ≥ 0`. -/
def dampedAbsorptionGreen3D (k γ : ℝ) (z : R3) : ℂ :=
  dampedGreen3D (dampedHelmholtzAlpha k (max γ 0)) z

theorem dampedAbsorptionGreen3D_of_nonpos (k : ℝ) {γ : ℝ} (hγ : γ ≤ 0) (z : R3) :
    dampedAbsorptionGreen3D k γ z = helmholtzGreen3D k z := by
  unfold dampedAbsorptionGreen3D
  rw [max_eq_right hγ, dampedGreen3D_dampedHelmholtzAlpha_zero]

theorem dampedAbsorptionGreen3D_zero (k : ℝ) (z : R3) :
    dampedAbsorptionGreen3D k 0 z = helmholtzGreen3D k z :=
  dampedAbsorptionGreen3D_of_nonpos k le_rfl z

theorem dampedAbsorptionGreen3D_of_nonneg (k : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (z : R3) :
    dampedAbsorptionGreen3D k γ z = dampedGreen3D (dampedHelmholtzAlpha k γ) z := by
  unfold dampedAbsorptionGreen3D
  rw [max_eq_left hγ]

theorem measurable_dampedAbsorptionGreen3D (k γ : ℝ) :
    Measurable (dampedAbsorptionGreen3D k γ) :=
  measurable_dampedGreen3D (dampedHelmholtzAlpha k (max γ 0))

theorem norm_dampedAbsorptionGreen3D_le_helmholtzGreen3D (k γ : ℝ) (z : R3) :
    ‖dampedAbsorptionGreen3D k γ z‖ ≤ ‖helmholtzGreen3D 0 z‖ := by
  unfold dampedAbsorptionGreen3D
  rw [norm_dampedGreen3D, dampedHelmholtzAlpha_re, norm_helmholtzGreen3D, div_eq_mul_inv]
  have hexp : Real.exp (-max γ 0 * ‖z‖) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [le_max_right γ 0, norm_nonneg z])
  calc Real.exp (-max γ 0 * ‖z‖) * (4 * Real.pi * ‖z‖)⁻¹
      ≤ 1 * (4 * Real.pi * ‖z‖)⁻¹ :=
        mul_le_mul_of_nonneg_right hexp (by positivity)
    _ = (4 * Real.pi * ‖z‖)⁻¹ := one_mul _

theorem norm_dampedAbsorptionGreen3D_sub_le (k γ₁ γ₂ : ℝ) (z : R3) :
    ‖dampedAbsorptionGreen3D k γ₁ z - dampedAbsorptionGreen3D k γ₂ z‖ ≤
      |γ₁ - γ₂| / (4 * Real.pi) := by
  have h1 := norm_dampedGreen3D_sub_dampedGreen3D_le k (le_max_right γ₁ 0) (le_max_right γ₂ 0) z
  have hmax : |max γ₁ 0 - max γ₂ 0| ≤ |γ₁ - γ₂| := by
    rw [abs_le]
    rcases le_total γ₁ 0 with h₁ | h₁ <;> rcases le_total γ₂ 0 with h₂ | h₂
    · rw [max_eq_right h₁, max_eq_right h₂, sub_self]
      constructor <;> linarith [abs_nonneg (γ₁ - γ₂)]
    · rw [max_eq_right h₁, max_eq_left h₂, zero_sub]
      constructor
      · have hle : -(γ₁ - γ₂) ≤ |γ₁ - γ₂| := neg_le_abs (γ₁ - γ₂)
        linarith
      · linarith [abs_nonneg (γ₁ - γ₂)]
    · rw [max_eq_left h₁, max_eq_right h₂, sub_zero]
      constructor
      · linarith [abs_nonneg (γ₁ - γ₂)]
      · have hle : γ₁ - γ₂ ≤ |γ₁ - γ₂| := le_abs_self (γ₁ - γ₂)
        linarith
    · rw [max_eq_left h₁, max_eq_left h₂]
      exact ⟨neg_abs_le (γ₁ - γ₂), le_abs_self (γ₁ - γ₂)⟩
  exact h1.trans (div_le_div_of_nonneg_right hmax (by positivity))

/-- Unified pointwise 3D damped-to-undamped Helmholtz volume potential
`x ↦ ω² ∫_{y ∈ X} dampedAbsorptionGreen3D k γ (x - y) · (η(y) u(y)) dy`. -/
def dampedAbsorptionVolumeRaw (k γ ω : ℝ) {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfR3 X) (x : R3) : ℂ :=
  ((ω ^ 2 : ℝ) : ℂ) *
    ∫ y in X, dampedAbsorptionGreen3D k γ (x - y) * ((η : L2R 3) y * u y)

theorem dampedAbsorptionVolumeRaw_zero (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfR3 X) (x : R3) :
    dampedAbsorptionVolumeRaw k 0 k η u x = helmholtzVolumeRaw k η u x := by
  unfold dampedAbsorptionVolumeRaw helmholtzVolumeRaw
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [dampedAbsorptionGreen3D_zero]

theorem dampedAbsorptionVolumeRaw_of_nonneg (k : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (ω : ℝ)
    {X : Set R3} {hX : MeasurableSet X} (η : SupportedL2 X hX) (u : LInfR3 X) (x : R3) :
    dampedAbsorptionVolumeRaw k γ ω η u x = dampedHelmholtzVolumeRaw k γ ω η u x := by
  unfold dampedAbsorptionVolumeRaw dampedHelmholtzVolumeRaw
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [dampedAbsorptionGreen3D_of_nonneg k hγ]

theorem integrable_dampedAbsorptionGreen3D_mul (k γ : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) {x : R3} (hx : x ∈ X) :
    Integrable (fun y : R3 => dampedAbsorptionGreen3D k γ (x - y) * ((η : L2R 3) y * u y))
      ((volume : Measure R3).restrict X) ∧
    ‖∫ y in X, dampedAbsorptionGreen3D k γ (x - y) * ((η : L2R 3) y * u y)‖ ≤
      Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖ := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hG_mble : Measurable (fun y : R3 => dampedAbsorptionGreen3D k γ (x - y)) :=
    (measurable_dampedAbsorptionGreen3D k γ).comp (measurable_const.sub measurable_id)
  have hηu_mble : AEStronglyMeasurable (fun y : R3 => (η : L2R 3) y * u y) μX :=
    (Lp.aestronglyMeasurable (η : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u)
  have hprod_mble : AEStronglyMeasurable
      (fun y : R3 => dampedAbsorptionGreen3D k γ (x - y) * ((η : L2R 3) y * u y)) μX :=
    hG_mble.aestronglyMeasurable.mul hηu_mble
  have hdom := integrable_helmholtzGreen_mul 0 hR hXsub η u hx
  have hpt : ∀ y : R3,
      ‖dampedAbsorptionGreen3D k γ (x - y) * ((η : L2R 3) y * u y)‖ ≤
        ‖helmholtzGreen3D 0 (x - y) * ((η : L2R 3) y * u y)‖ := fun y => by
    rw [norm_mul (dampedAbsorptionGreen3D k γ (x - y)), norm_mul (helmholtzGreen3D 0 (x - y))]
    exact mul_le_mul_of_nonneg_right
      (norm_dampedAbsorptionGreen3D_le_helmholtzGreen3D k γ (x - y)) (norm_nonneg _)
  have hint : Integrable
      (fun y : R3 => dampedAbsorptionGreen3D k γ (x - y) * ((η : L2R 3) y * u y)) μX :=
    hdom.1.mono hprod_mble (Eventually.of_forall hpt)
  refine ⟨hint, ?_⟩
  have hHolder : ∫⁻ y, ‖dampedAbsorptionGreen3D k γ (x - y) * ((η : L2R 3) y * u y)‖ₑ ∂μX ≤
      ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖) := by
    have hle_e : ∫⁻ y, ‖dampedAbsorptionGreen3D k γ (x - y) * ((η : L2R 3) y * u y)‖ₑ ∂μX ≤
        ∫⁻ y, ‖helmholtzGreen3D 0 (x - y) * ((η : L2R 3) y * u y)‖ₑ ∂μX :=
      lintegral_mono fun y => by
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hpt y)
    have hG0_mble : Measurable (fun y : R3 => helmholtzGreen3D 0 (x - y)) :=
      (measurable_helmholtzGreen3D 0).comp (measurable_const.sub measurable_id)
    have h0_mble : AEStronglyMeasurable
        (fun y : R3 => helmholtzGreen3D 0 (x - y) * ((η : L2R 3) y * u y)) μX :=
      hG0_mble.aestronglyMeasurable.mul hηu_mble
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μX Real.HolderConjugate.two_two
      hG0_mble.eNorm.aemeasurable hηu_mble.eNorm
    have hmul_eq : (fun y : R3 => ‖helmholtzGreen3D 0 (x - y) * ((η : L2R 3) y * u y)‖ₑ) =
        (fun y : R3 => ‖helmholtzGreen3D 0 (x - y)‖ₑ) *
        (fun y : R3 => ‖(η : L2R 3) y * u y‖ₑ) := by
      ext y; simp
    have hG_sq : (∫⁻ y, ‖helmholtzGreen3D 0 (x - y)‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi))) := by
      have hr2 : (fun y : R3 => ‖helmholtzGreen3D 0 (x - y)‖ₑ ^ (2 : ℝ)) =
          fun y : R3 => ‖helmholtzGreen3D 0 (x - y)‖ₑ ^ (2 : ℕ) := by
        ext y; exact ENNReal.rpow_two _
      rw [hr2]
      calc (∫⁻ y, ‖helmholtzGreen3D 0 (x - y)‖ₑ ^ (2 : ℕ) ∂μX) ^ (1 / 2 : ℝ)
          ≤ (ENNReal.ofReal (R / (2 * Real.pi))) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow
              (lintegral_eNorm_sq_helmholtzGreen3D_sub_le 0 hX hR hXsub hx) (by norm_num)
        _ = ENNReal.ofReal ((R / (2 * Real.pi)) ^ (1 / 2 : ℝ)) :=
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        _ = ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi))) := by
            rw [Real.sqrt_eq_rpow]
    have hηu_sq := lintegral_eNorm_sq_mul_le η u
    calc ∫⁻ y, ‖dampedAbsorptionGreen3D k γ (x - y) * ((η : L2R 3) y * u y)‖ₑ ∂μX
        ≤ ∫⁻ y, ‖helmholtzGreen3D 0 (x - y) * ((η : L2R 3) y * u y)‖ₑ ∂μX := hle_e
      _ = ∫⁻ y, ((fun y => ‖helmholtzGreen3D 0 (x - y)‖ₑ) *
            (fun y => ‖(η : L2R 3) y * u y‖ₑ)) y ∂μX := by rw [hmul_eq]
      _ ≤ (∫⁻ y, ‖helmholtzGreen3D 0 (x - y)‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) *
            (∫⁻ y, ‖(η : L2R 3) y * u y‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) := h1
      _ ≤ ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi))) *
            (ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u‖) :=
          mul_le_mul' hG_sq hηu_sq
      _ = ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖) := by
          rw [← ENNReal.ofReal_mul (norm_nonneg η), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
            mul_assoc]
  calc ‖∫ y in X, dampedAbsorptionGreen3D k γ (x - y) * ((η : L2R 3) y * u y)‖
      ≤ ∫ y in X, ‖dampedAbsorptionGreen3D k γ (x - y) * ((η : L2R 3) y * u y)‖ :=
        norm_integral_le_integral_norm _
    _ = (∫⁻ y, ‖dampedAbsorptionGreen3D k γ (x - y) * ((η : L2R 3) y * u y)‖ₑ ∂μX).toReal :=
        integral_norm_eq_lintegral_eNorm hprod_mble
    _ ≤ (ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hHolder
    _ = Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖ := ENNReal.toReal_ofReal (by positivity)

theorem dampedAbsorptionVolumeRaw_norm_le (k γ ω : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) {x : R3} (hx : x ∈ X) :
    ‖dampedAbsorptionVolumeRaw k γ ω η u x‖ ≤
      ω ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖ := by
  unfold dampedAbsorptionVolumeRaw
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ω)]
  have hbd := (integrable_dampedAbsorptionGreen3D_mul k γ hR hXsub η u hx).2
  calc ω ^ 2 * ‖∫ y in X, dampedAbsorptionGreen3D k γ (x - y) * ((η : L2R 3) y * u y)‖
      ≤ ω ^ 2 * (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left hbd (sq_nonneg ω)
    _ = ω ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖ := by ring

theorem aestronglyMeasurable_dampedAbsorptionVolumeRaw (k γ ω : ℝ) {X : Set R3}
    {hX : MeasurableSet X} (η : SupportedL2 X hX) (u : LInfR3 X) :
    AEStronglyMeasurable (dampedAbsorptionVolumeRaw k γ ω η u)
      ((volume : Measure R3).restrict X) := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hG_prod : Measurable (fun p : R3 × R3 => dampedAbsorptionGreen3D k γ (p.1 - p.2)) :=
    (measurable_dampedAbsorptionGreen3D k γ).comp (measurable_fst.sub measurable_snd)
  have hηu_prod : AEStronglyMeasurable (fun p : R3 × R3 => (η : L2R 3) p.2 * u p.2)
      (μX.prod μX) :=
    ((Lp.aestronglyMeasurable (η : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u)).comp_snd
  have hint_mble : AEStronglyMeasurable
      (fun x : R3 => ∫ y, dampedAbsorptionGreen3D k γ (x - y) * ((η : L2R 3) y * u y) ∂μX) μX :=
    (hG_prod.aestronglyMeasurable.mul hηu_prod).integral_prod_right'
  exact aestronglyMeasurable_const.mul hint_mble

theorem memLp_dampedAbsorptionVolumeRaw (k γ ω : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) :
    MemLp (dampedAbsorptionVolumeRaw k γ ω η u) ∞ ((volume : Measure R3).restrict X) := by
  have hmeas := aestronglyMeasurable_dampedAbsorptionVolumeRaw k γ ω η u
  have hae : ∀ᵐ x ∂((volume : Measure R3).restrict X),
      ‖dampedAbsorptionVolumeRaw k γ ω η u x‖ ≤
        ω ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖ := by
    filter_upwards [ae_restrict_mem hX] with x hx
    exact dampedAbsorptionVolumeRaw_norm_le k γ ω hR hXsub η u hx
  rw [MemLp, eLpNorm_exponent_top hmeas]
  exact lt_of_le_of_lt (eLpNormEssSup_le_of_ae_bound hae) ENNReal.ofReal_lt_top

/-- Unified damped-to-undamped 3D Helmholtz volume operator `L^∞(X) →L[ℂ] L^∞(X)`. -/
def dampedAbsorptionVolumeOp (k γ ω : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) : LInfR3 X →L[ℂ] LInfR3 X :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        (memLp_dampedAbsorptionVolumeRaw k γ ω hR hXsub η u).toLp
          (dampedAbsorptionVolumeRaw k γ ω η u)
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [(memLp_dampedAbsorptionVolumeRaw k γ ω hR hXsub η (u + v)).coeFn_toLp,
          Lp.coeFn_add
            ((memLp_dampedAbsorptionVolumeRaw k γ ω hR hXsub η u).toLp
              (dampedAbsorptionVolumeRaw k γ ω η u))
            ((memLp_dampedAbsorptionVolumeRaw k γ ω hR hXsub η v).toLp
              (dampedAbsorptionVolumeRaw k γ ω η v)),
          (memLp_dampedAbsorptionVolumeRaw k γ ω hR hXsub η u).coeFn_toLp,
          (memLp_dampedAbsorptionVolumeRaw k γ ω hR hXsub η v).coeFn_toLp,
          ae_restrict_mem hX] with x h1 h2 h3 h4 hx
        rw [h1, h2, Pi.add_apply, h3, h4]
        unfold dampedAbsorptionVolumeRaw
        have hcongr :
            (fun y : R3 => dampedAbsorptionGreen3D k γ (x - y) * ((η : L2R 3) y * (u + v) y))
            =ᵐ[(volume : Measure R3).restrict X]
            fun y : R3 =>
              dampedAbsorptionGreen3D k γ (x - y) * ((η : L2R 3) y * u y) +
              dampedAbsorptionGreen3D k γ (x - y) * ((η : L2R 3) y * v y) := by
          filter_upwards [Lp.coeFn_add u v] with y hy
          rw [hy, Pi.add_apply]; ring
        rw [integral_congr_ae hcongr,
          integral_add (integrable_dampedAbsorptionGreen3D_mul k γ hR hXsub η u hx).1
            (integrable_dampedAbsorptionGreen3D_mul k γ hR hXsub η v hx).1, mul_add]
      map_smul' := fun c u => by
        apply Lp.ext
        simp only [RingHom.id_apply]
        filter_upwards [(memLp_dampedAbsorptionVolumeRaw k γ ω hR hXsub η (c • u)).coeFn_toLp,
          Lp.coeFn_smul c
            ((memLp_dampedAbsorptionVolumeRaw k γ ω hR hXsub η u).toLp
              (dampedAbsorptionVolumeRaw k γ ω η u)),
          (memLp_dampedAbsorptionVolumeRaw k γ ω hR hXsub η u).coeFn_toLp] with x h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3]
        unfold dampedAbsorptionVolumeRaw
        have hcongr :
            (fun y : R3 => dampedAbsorptionGreen3D k γ (x - y) * ((η : L2R 3) y * (c • u) y))
            =ᵐ[(volume : Measure R3).restrict X]
            fun y : R3 => c * (dampedAbsorptionGreen3D k γ (x - y) * ((η : L2R 3) y * u y)) := by
          filter_upwards [Lp.coeFn_smul c u] with y hy
          rw [hy, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hcongr, integral_const_mul, smul_eq_mul]; ring }
    (ω ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖)
    fun u => by
      change ‖(memLp_dampedAbsorptionVolumeRaw k γ ω hR hXsub η u).toLp
        (dampedAbsorptionVolumeRaw k γ ω η u)‖ ≤ _
      rw [Lp.norm_toLp,
        eLpNorm_exponent_top (aestronglyMeasurable_dampedAbsorptionVolumeRaw k γ ω η u)]
      have hae : ∀ᵐ x ∂((volume : Measure R3).restrict X),
          ‖dampedAbsorptionVolumeRaw k γ ω η u x‖ ≤
            ω ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖ := by
        filter_upwards [ae_restrict_mem hX] with x hx
        exact dampedAbsorptionVolumeRaw_norm_le k γ ω hR hXsub η u hx
      calc (eLpNormEssSup (dampedAbsorptionVolumeRaw k γ ω η u)
            ((volume : Measure R3).restrict X)).toReal
          ≤ (ENNReal.ofReal (ω ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hae)
        _ = ω ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖ :=
            ENNReal.toReal_ofReal (by positivity)

theorem dampedAbsorptionVolumeOp_coeFn (k γ ω : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) :
    (dampedAbsorptionVolumeOp k γ ω hX hR hXsub η u : R3 → ℂ)
      =ᵐ[(volume : Measure R3).restrict X] dampedAbsorptionVolumeRaw k γ ω η u := by
  simp only [dampedAbsorptionVolumeOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  exact (memLp_dampedAbsorptionVolumeRaw k γ ω hR hXsub η u).coeFn_toLp

theorem norm_dampedAbsorptionVolumeOp_le (k γ ω : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) :
    ‖dampedAbsorptionVolumeOp k γ ω hX hR hXsub η‖ ≤
      ω ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- **Unified Damped-to-Undamped 3D Outgoing Helmholtz Bilinear Volume Operator**
parameterized over ALL real dampings `γ : ℝ` and frequency scales `ω : ℝ` with ZERO dependent
`hγ : 0 < γ` hypothesis:
- At `γ = 0, ω = k`: equals `helmholtzVolumeBilin k hX hR hXsub` identically;
- At `γ > 0`: equals `dampedHelmholtzVolumeBilin3D (k := k) hγ hX hR hXsub ω` identically! -/
def dampedAbsorptionVolumeBilin3D (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (γ ω : ℝ) :
    SupportedL2 X hX →L[ℂ] LInfR3 X →L[ℂ] LInfR3 X :=
  LinearMap.mkContinuous
    { toFun := dampedAbsorptionVolumeOp k γ ω hX hR hXsub
      map_add' := fun η₁ η₂ => by
        ext1 u
        apply Lp.ext
        rw [add_apply]
        filter_upwards [dampedAbsorptionVolumeOp_coeFn k γ ω hX hR hXsub (η₁ + η₂) u,
          Lp.coeFn_add (dampedAbsorptionVolumeOp k γ ω hX hR hXsub η₁ u)
            (dampedAbsorptionVolumeOp k γ ω hX hR hXsub η₂ u),
          dampedAbsorptionVolumeOp_coeFn k γ ω hX hR hXsub η₁ u,
          dampedAbsorptionVolumeOp_coeFn k γ ω hX hR hXsub η₂ u,
          ae_restrict_mem hX] with x h1 h2 h3 h4 hx
        rw [h1, h2, Pi.add_apply, h3, h4]
        unfold dampedAbsorptionVolumeRaw
        have hcongr : (fun y : R3 =>
              dampedAbsorptionGreen3D k γ (x - y) *
                (((η₁ + η₂ : SupportedL2 X hX) : L2R 3) y * u y))
            =ᵐ[(volume : Measure R3).restrict X]
            fun y : R3 =>
              dampedAbsorptionGreen3D k γ (x - y) * ((η₁ : L2R 3) y * u y) +
              dampedAbsorptionGreen3D k γ (x - y) * ((η₂ : L2R 3) y * u y) := by
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (η₁ : L2R 3) (η₂ : L2R 3))] with y hy
          change dampedAbsorptionGreen3D k γ (x - y) * (((η₁ : L2R 3) + (η₂ : L2R 3)) y * u y) = _
          rw [hy, Pi.add_apply]; ring
        rw [integral_congr_ae hcongr,
          integral_add (integrable_dampedAbsorptionGreen3D_mul k γ hR hXsub η₁ u hx).1
            (integrable_dampedAbsorptionGreen3D_mul k γ hR hXsub η₂ u hx).1, mul_add]
      map_smul' := fun c η => by
        ext1 u
        apply Lp.ext
        simp only [RingHom.id_apply, smul_apply]
        filter_upwards [dampedAbsorptionVolumeOp_coeFn k γ ω hX hR hXsub (c • η) u,
          Lp.coeFn_smul c (dampedAbsorptionVolumeOp k γ ω hX hR hXsub η u),
          dampedAbsorptionVolumeOp_coeFn k γ ω hX hR hXsub η u] with x h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3]
        unfold dampedAbsorptionVolumeRaw
        have hcongr : (fun y : R3 =>
              dampedAbsorptionGreen3D k γ (x - y) *
                (((c • η : SupportedL2 X hX) : L2R 3) y * u y))
            =ᵐ[(volume : Measure R3).restrict X]
            fun y : R3 => c * (dampedAbsorptionGreen3D k γ (x - y) * ((η : L2R 3) y * u y)) := by
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c (η : L2R 3))] with y hy
          change dampedAbsorptionGreen3D k γ (x - y) * ((c • (η : L2R 3)) y * u y) = _
          rw [hy, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hcongr, integral_const_mul, smul_eq_mul]; ring }
    (ω ^ 2 * Real.sqrt (R / (2 * Real.pi)))
    fun η => norm_dampedAbsorptionVolumeOp_le k γ ω hX hR hXsub η

theorem dampedAbsorptionVolumeBilin3D_apply (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (γ ω : ℝ) (η : SupportedL2 X hX) :
    dampedAbsorptionVolumeBilin3D k hX hR hXsub γ ω η =
      dampedAbsorptionVolumeOp k γ ω hX hR hXsub η := by
  simp only [dampedAbsorptionVolumeBilin3D, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk]

theorem dampedAbsorptionVolumeBilin3D_apply_coeFn (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (γ ω : ℝ) (η : SupportedL2 X hX) (u : LInfR3 X) :
    (dampedAbsorptionVolumeBilin3D k hX hR hXsub γ ω η u : R3 → ℂ)
      =ᵐ[(volume : Measure R3).restrict X] dampedAbsorptionVolumeRaw k γ ω η u := by
  rw [dampedAbsorptionVolumeBilin3D_apply]
  exact dampedAbsorptionVolumeOp_coeFn k γ ω hX hR hXsub η u

theorem norm_dampedAbsorptionVolumeBilin3D_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (γ ω : ℝ) :
    ‖dampedAbsorptionVolumeBilin3D k hX hR hXsub γ ω‖ ≤
      ω ^ 2 * Real.sqrt (R / (2 * Real.pi)) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- **Exact Undamped Identification at `γ = 0, ω = k`:**
`dampedAbsorptionVolumeBilin3D k hX hR hXsub 0 k = helmholtzVolumeBilin k hX hR hXsub`. -/
theorem dampedAbsorptionVolumeBilin3D_zero_eq_helmholtz (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    dampedAbsorptionVolumeBilin3D k hX hR hXsub 0 k = helmholtzVolumeBilin k hX hR hXsub := by
  apply ContinuousLinearMap.ext; intro η
  apply ContinuousLinearMap.ext; intro u
  apply Lp.ext
  rw [helmholtzVolumeBilin_apply]
  filter_upwards [dampedAbsorptionVolumeBilin3D_apply_coeFn k hX hR hXsub 0 k η u,
    helmholtzVolumeOp_coeFn k hX hR hXsub η u] with x h1 h2
  rw [h1, h2, dampedAbsorptionVolumeRaw_zero]

/-- **Exact Damped Identification for EVERY `γ > 0` and EVERY `ω : ℝ`:**
`dampedAbsorptionVolumeBilin3D k hX hR hXsub γ ω = dampedHelmholtzVolumeBilin3D (k := k) hγ ... ω`.
-/
theorem dampedAbsorptionVolumeBilin3D_pos_eq_dampedHelmholtz (k : ℝ) {γ : ℝ} (hγ : 0 < γ)
    {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (ω : ℝ) :
    dampedAbsorptionVolumeBilin3D k hX hR hXsub γ ω =
      dampedHelmholtzVolumeBilin3D (k := k) hγ hX hR hXsub ω := by
  apply ContinuousLinearMap.ext; intro η
  apply ContinuousLinearMap.ext; intro u
  apply Lp.ext
  rw [dampedHelmholtzVolumeBilin3D_apply]
  filter_upwards [dampedAbsorptionVolumeBilin3D_apply_coeFn k hX hR hXsub γ ω η u,
    Lp.coeFn_smul ((ω ^ 2 : ℝ) : ℂ)
      (dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR hXsub (scatteredSourceOp 0 0 hX η u)),
    dampedHelmholtzL2ToLInfOp_coeFn (k := k) hγ hX hR hXsub (scatteredSourceOp 0 0 hX η u)]
    with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, dampedAbsorptionVolumeRaw_of_nonneg k hγ.le]
  unfold dampedHelmholtzVolumeRaw dampedHelmholtzL2ToLInfRaw
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (scatteredSourceOp_coeFn 0 0 hX η u),
    ae_restrict_mem hX] with y hy hx_y
  rw [hy]
  simp [scatteredSourceFun, Set.indicator_of_mem hx_y, planeWaveFun]

/-- **GLOBAL `O(|γ₁ - γ₂|)` LIPSCHITZ CONTINUITY OF 3D OUTGOING HELMHOLTZ IN DAMPING `γ ∈ ℝ`:**
for EVERY `k, γ₁, γ₂, ω : ℝ` and EVERY bounded measurable 3D scatterer `X ⊆ closedBall 0 R`,
`‖G(γ₁, ω) - G(γ₂, ω)‖ ≤ ω² |γ₁ - γ₂| √(R³ / (12 π))`! -/
theorem norm_dampedAbsorptionVolumeBilin3D_sub_damping_le (k : ℝ) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (γ₁ γ₂ ω : ℝ) :
    ‖dampedAbsorptionVolumeBilin3D k hX hR hXsub γ₁ ω -
        dampedAbsorptionVolumeBilin3D k hX hR hXsub γ₂ ω‖ ≤
      ω ^ 2 * |γ₁ - γ₂| * Real.sqrt (R ^ 3 / (12 * Real.pi)) := by
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have hvol_le : (volume X).toReal ≤ 4 * Real.pi / 3 * R ^ 3 := by
    have hmono : volume X ≤ volume (Metric.closedBall (0 : R3) R) := measure_mono hXsub
    rw [volume_closedBall_R3 0 hR.le] at hmono
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmono
    rwa [ENNReal.toReal_ofReal (by positivity)] at htr
  have hsqrt_const :
      (4 * Real.pi)⁻¹ * Real.sqrt (volume X).toReal ≤ Real.sqrt (R ^ 3 / (12 * Real.pi)) := by
    have h1 : Real.sqrt (volume X).toReal ≤ Real.sqrt (4 * Real.pi / 3 * R ^ 3) :=
      Real.sqrt_le_sqrt hvol_le
    have h2 : (4 * Real.pi)⁻¹ * Real.sqrt (4 * Real.pi / 3 * R ^ 3) =
        Real.sqrt (R ^ 3 / (12 * Real.pi)) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (4 * Real.pi)⁻¹),
        ← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp [Real.pi_ne_zero]
      ring
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq h2
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
  rw [sub_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  rw [sub_apply]
  set v : LInfR3 X :=
    dampedAbsorptionVolumeBilin3D k hX hR hXsub γ₁ ω η u -
      dampedAbsorptionVolumeBilin3D k hX hR hXsub γ₂ ω η u
  set C : ℝ := ω ^ 2 * |γ₁ - γ₂| * Real.sqrt (R ^ 3 / (12 * Real.pi)) * ‖η‖ * ‖u‖
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  obtain ⟨hηu_int, hηu_bd⟩ := integrable_eta_mul_u_X hXfin η u
  have hae : ∀ᵐ x ∂((volume : Measure R3).restrict X), ‖v x‖ ≤ C := by
    filter_upwards [Lp.coeFn_sub
        (dampedAbsorptionVolumeBilin3D k hX hR hXsub γ₁ ω η u)
        (dampedAbsorptionVolumeBilin3D k hX hR hXsub γ₂ ω η u),
      dampedAbsorptionVolumeBilin3D_apply_coeFn k hX hR hXsub γ₁ ω η u,
      dampedAbsorptionVolumeBilin3D_apply_coeFn k hX hR hXsub γ₂ ω η u,
      ae_restrict_mem hX] with x hsub h1 h2 hx
    rw [hsub, Pi.sub_apply, h1, h2]
    unfold dampedAbsorptionVolumeRaw
    rw [← mul_sub, ← integral_sub
      (integrable_dampedAbsorptionGreen3D_mul k γ₁ hR hXsub η u hx).1
      (integrable_dampedAbsorptionGreen3D_mul k γ₂ hR hXsub η u hx).1,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ω)]
    have hdiff_int : Integrable (fun y : R3 =>
        dampedAbsorptionGreen3D k γ₁ (x - y) * ((η : L2R 3) y * u y) -
          dampedAbsorptionGreen3D k γ₂ (x - y) * ((η : L2R 3) y * u y))
        ((volume : Measure R3).restrict X) :=
      (integrable_dampedAbsorptionGreen3D_mul k γ₁ hR hXsub η u hx).1.sub
        (integrable_dampedAbsorptionGreen3D_mul k γ₂ hR hXsub η u hx).1
    have hpt : ∀ y : R3,
        ‖dampedAbsorptionGreen3D k γ₁ (x - y) * ((η : L2R 3) y * u y) -
            dampedAbsorptionGreen3D k γ₂ (x - y) * ((η : L2R 3) y * u y)‖ ≤
          (|γ₁ - γ₂| / (4 * Real.pi)) * ‖(η : L2R 3) y * u y‖ := fun y => by
      rw [← sub_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (norm_dampedAbsorptionGreen3D_sub_le k γ₁ γ₂ (x - y)) (norm_nonneg _)
    have hint_le :
        ‖∫ y in X, (dampedAbsorptionGreen3D k γ₁ (x - y) * ((η : L2R 3) y * u y) -
            dampedAbsorptionGreen3D k γ₂ (x - y) * ((η : L2R 3) y * u y))‖ ≤
          |γ₁ - γ₂| * Real.sqrt (R ^ 3 / (12 * Real.pi)) * ‖η‖ * ‖u‖ := by
      calc ‖∫ y in X, (dampedAbsorptionGreen3D k γ₁ (x - y) * ((η : L2R 3) y * u y) -
              dampedAbsorptionGreen3D k γ₂ (x - y) * ((η : L2R 3) y * u y))‖
          ≤ ∫ y in X, ‖dampedAbsorptionGreen3D k γ₁ (x - y) * ((η : L2R 3) y * u y) -
              dampedAbsorptionGreen3D k γ₂ (x - y) * ((η : L2R 3) y * u y)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y in X, (|γ₁ - γ₂| / (4 * Real.pi)) * ‖(η : L2R 3) y * u y‖ :=
            integral_mono hdiff_int.norm (hηu_int.norm.const_mul _) hpt
        _ = (|γ₁ - γ₂| / (4 * Real.pi)) * ∫ y in X, ‖(η : L2R 3) y * u y‖ :=
            integral_const_mul _ _
        _ ≤ (|γ₁ - γ₂| / (4 * Real.pi)) * (Real.sqrt (volume X).toReal * ‖η‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left hηu_bd (by positivity)
        _ = |γ₁ - γ₂| * ((4 * Real.pi)⁻¹ * Real.sqrt (volume X).toReal) * ‖η‖ * ‖u‖ := by ring
        _ ≤ |γ₁ - γ₂| * Real.sqrt (R ^ 3 / (12 * Real.pi)) * ‖η‖ * ‖u‖ := by
            gcongr
    calc ω ^ 2 * ‖∫ y in X, (dampedAbsorptionGreen3D k γ₁ (x - y) * ((η : L2R 3) y * u y) -
              dampedAbsorptionGreen3D k γ₂ (x - y) * ((η : L2R 3) y * u y))‖
        ≤ ω ^ 2 * (|γ₁ - γ₂| * Real.sqrt (R ^ 3 / (12 * Real.pi)) * ‖η‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left hint_le (sq_nonneg ω)
      _ = C := by dsimp only [C]; ring
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable v)]
  calc (eLpNormEssSup (v : R3 → ℂ) ((volume : Measure R3).restrict X)).toReal
      ≤ (ENNReal.ofReal C).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hae)
    _ = C := ENNReal.toReal_ofReal hC_nn

/-- **Unified Damped-to-Undamped Multi-Detector Physical 3D Outgoing Helmholtz System (`ω = k`):**
parameterized continuously over ALL `γ ∈ ℝ` (`γ = 0` is literal undamped physical 3D outgoing
Helmholtz; `γ > 0` coincides identically with
`multiDetectorDampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub k`). -/
def dampedAbsorptionHelmholtz3DSystem {ι : Type*} [Fintype ι] (k : ℝ) (θ : R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (γ : ℝ) :
    LippmannSchwingerSystem ℂ (SupportedL2 X hX) (LInfR3 X) (ι → L2R 3) where
  G := dampedAbsorptionVolumeBilin3D k hX hR hXsub γ k
  M := multiDetectorMaskedMeasBilin k θ hX Y hY
  u₀ := incidentPlaneWave k θ X

theorem dampedAbsorptionHelmholtz3DSystem_pos_eq {ι : Type*} [Fintype ι] (k : ℝ) {γ : ℝ}
    (hγ : 0 < γ) (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub γ =
      multiDetectorDampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub k := by
  unfold dampedAbsorptionHelmholtz3DSystem multiDetectorDampedHelmholtzFreqScaledSystem3D
  congr 1
  exact dampedAbsorptionVolumeBilin3D_pos_eq_dampedHelmholtz k hγ hX hR hXsub k

theorem systemDist_dampedAbsorptionHelmholtz3DSystem_le {ι : Type*} [Fintype ι] (k : ℝ) (θ : R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (γ₁ γ₂ : ℝ) :
    systemDist (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub γ₁)
        (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub γ₂) ≤
      k ^ 2 * |γ₁ - γ₂| * Real.sqrt (R ^ 3 / (12 * Real.pi)) := by
  rw [systemDist_le_iff]
  refine ⟨norm_dampedAbsorptionVolumeBilin3D_sub_damping_le k hX hR hXsub γ₁ γ₂ k, ?_, ?_⟩
  · have hM0 : ‖(dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub γ₁).M -
        (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub γ₂).M‖ ≤ 0 :=
      le_of_forall_pos_le_add fun ε hε => by
        rw [zero_add]
        exact (norm_sub_self_lt (multiDetectorMaskedMeasBilin k θ hX Y hY) hε).le
    exact hM0.trans (by positivity)
  · have hu0 : ‖(dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub γ₁).u₀ -
        (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub γ₂).u₀‖ = 0 := by
      change ‖incidentPlaneWave k θ X - incidentPlaneWave k θ X‖ = 0
      rw [sub_self, norm_zero]
    rw [hu0]; positivity

/-- Damping-annealing scattering system path `t ↦ S ((1 - t) * γ_max)` marching continuously from
damping `γ_max` at `t = 0` down to literal undamped physical 3D Helmholtz (`γ = 0`) at `t = 1`. -/
def dampingAnnealingSystem3D {ι : Type*} [Fintype ι] (k : ℝ) (θ : R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (γ_max : ℝ) (t : ℝ) :
    LippmannSchwingerSystem ℂ (SupportedL2 X hX) (LInfR3 X) (ι → L2R 3) :=
  dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub ((1 - t) * γ_max)

theorem continuousOnSystem_dampingAnnealingSystem3D {ι : Type*} [Fintype ι] (k : ℝ) (θ : R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (γ_max : ℝ) :
    ContinuousOnSystem (dampingAnnealingSystem3D k θ hX Y hY hR hXsub γ_max)
      (Set.Icc (0 : ℝ) 1) := by
  intro t _ ε hε
  let L_c : ℝ := k ^ 2 * |γ_max| * Real.sqrt (R ^ 3 / (12 * Real.pi)) + 1
  have hL_pos : 0 < L_c := by dsimp only [L_c]; positivity
  refine ⟨ε / L_c, by positivity, fun r _ hrt => ?_⟩
  have hdist := systemDist_dampedAbsorptionHelmholtz3DSystem_le k θ hX Y hY hR hXsub
    ((1 - r) * γ_max) ((1 - t) * γ_max)
  have hdiff : |(1 - r) * γ_max - (1 - t) * γ_max| = |r - t| * |γ_max| := by
    have heq : (1 - r) * γ_max - (1 - t) * γ_max = -(r - t) * γ_max := by ring
    rw [heq, abs_mul, abs_neg]
  rw [hdiff] at hdist
  calc systemDist (dampingAnnealingSystem3D k θ hX Y hY hR hXsub γ_max r)
        (dampingAnnealingSystem3D k θ hX Y hY hR hXsub γ_max t)
      ≤ k ^ 2 * (|r - t| * |γ_max|) * Real.sqrt (R ^ 3 / (12 * Real.pi)) := hdist
    _ = (k ^ 2 * |γ_max| * Real.sqrt (R ^ 3 / (12 * Real.pi))) * |r - t| := by ring
    _ ≤ L_c * |r - t| :=
        mul_le_mul_of_nonneg_right (by dsimp only [L_c]; linarith) (abs_nonneg _)
    _ < L_c * (ε / L_c) := mul_lt_mul_of_pos_left hrt hL_pos
    _ = ε := mul_div_cancel₀ ε hL_pos.ne'

private theorem diagonal_pi_isUnit_and_inverse {ι : Type*} [Fintype ι]
    {X : Set R3} (hX : MeasurableSet X)
    (S₀ : LippmannSchwingerSystem ℂ (SupportedL2 X hX) (LInfR3 X) (ι → L2R 3))
    (S_m : LippmannSchwingerSystem ℂ (SupportedL2 X hX) (ι → LInfR3 X) (ι → L2R 3))
    (η : SupportedL2 X hX)
    (hG : ∀ (u : ι → LInfR3 X) (j : ι), S_m.G η u j = S₀.G η (u j))
    (hu₀ : ∀ j : ι, S_m.u₀ j = S₀.u₀)
    (hunit : IsUnit (1 - S₀.G η)) :
    IsUnit (1 - S_m.G η) ∧
      ∀ j : ι, resolventTotalField S_m η j = resolventTotalField S₀ η := by
  let A : LInfR3 X →L[ℂ] LInfR3 X := 1 - S₀.G η
  let B : (ι → LInfR3 X) →L[ℂ] (ι → LInfR3 X) := 1 - S_m.G η
  have hB : ∀ (u : ι → LInfR3 X) (j : ι), B u j = A (u j) := fun u j => by
    change u j - S_m.G η u j = u j - S₀.G η (u j)
    rw [hG u j]
  let R₀ : LInfR3 X →L[ℂ] LInfR3 X := Ring.inverse A
  have hL₀ : R₀ * A = 1 := Ring.inverse_mul_cancel A hunit
  have hR₀ : A * R₀ = 1 := Ring.mul_inverse_cancel A hunit
  let R_m : (ι → LInfR3 X) →L[ℂ] (ι → LInfR3 X) :=
    ContinuousLinearMap.pi fun j => R₀.comp (ContinuousLinearMap.proj j)
  have hmul_L : R_m * B = 1 := by
    apply ContinuousLinearMap.ext; intro u; funext j
    change R₀ (B u j) = u j
    rw [hB u j]
    exact DFunLike.congr_fun hL₀ (u j)
  have hmul_R : B * R_m = 1 := by
    apply ContinuousLinearMap.ext; intro u; funext j
    change B (R_m u) j = u j
    rw [hB (R_m u) j]
    exact DFunLike.congr_fun hR₀ (u j)
  let u_m : ((ι → LInfR3 X) →L[ℂ] (ι → LInfR3 X))ˣ := ⟨B, R_m, hmul_R, hmul_L⟩
  refine ⟨⟨u_m, rfl⟩, fun j => ?_⟩
  have hinv : Ring.inverse B = R_m := Ring.inverse_unit u_m
  unfold resolventTotalField lsResolvent
  change Ring.inverse B S_m.u₀ j = R₀ S₀.u₀
  rw [hinv]
  change R₀ (S_m.u₀ j) = R₀ S₀.u₀
  rw [hu₀ j]

private theorem isUnit_and_field_multiAngle_of_dampedAbsorption_zero {ι : Type*}
    [Fintype ι] (k : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η_star : SupportedL2 X hX}
    (hunit : IsUnit (1 - (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0).G η_star)) :
    let S_m := multiAngleHelmholtz3DSystem (fun _ : ι => k) (fun _ : ι => θ) hX Y hY hR hXsub
    IsUnit (1 - S_m.G η_star) ∧
      ∀ j : ι, resolventTotalField S_m η_star j =
        resolventTotalField (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0) η_star :=
  diagonal_pi_isUnit_and_inverse hX
    (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0)
    (multiAngleHelmholtz3DSystem (fun _ : ι => k) (fun _ : ι => θ) hX Y hY hR hXsub)
    η_star
    (fun u j => by
      change multiAngleVolumeBilin (fun _ : ι => k) hX hR hXsub η_star u j =
        dampedAbsorptionVolumeBilin3D k hX hR hXsub 0 k η_star (u j)
      rw [multiAngleVolumeBilin_apply, dampedAbsorptionVolumeBilin3D_zero_eq_helmholtz])
    (fun _ => rfl) hunit

/-- **Diagonal Multi-Angle Physical Wavefield Lift at Undamped `γ = 0`:**
non-resonance of `dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0` at ANY arbitrarily
strong contrast `η_star` lifts diagonally to non-resonance of `multiAngleHelmholtz3DSystem` with
identical total wavefield in every view AND certifies the full literal
`Helmholtz3DBeyondBornPhysicalWavefieldCert` (Lippmann–Schwinger equation + whole-space
distributional 3D Helmholtz PDE + classical exterior PDE + `O(r⁻²)` far-field + Sommerfeld
radiation)! -/
theorem helmholtz3DBeyondBornPhysicalWavefieldCert_of_dampedAbsorption_zero {ι : Type*}
    [Fintype ι] (k : ℝ) {θ : R3} (hθ : ‖θ‖ = 1) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η_star : SupportedL2 X hX}
    (hunit : IsUnit (1 - (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0).G η_star)) :
    let S_m := multiAngleHelmholtz3DSystem (fun _ : ι => k) (fun _ : ι => θ) hX Y hY hR hXsub
    IsUnit (1 - S_m.G η_star) ∧
      (∀ j : ι, resolventTotalField S_m η_star j =
        resolventTotalField (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0) η_star) ∧
      Helmholtz3DBeyondBornPhysicalWavefieldCert (fun _ : ι => k) (fun _ : ι => θ)
        hX Y hY hR hXsub η_star := by
  have h := isUnit_and_field_multiAngle_of_dampedAbsorption_zero k θ hX Y hY hR hXsub hunit
  exact ⟨h.1, h.2, helmholtz3DBeyondBornPhysicalWavefieldCert_of_isUnit (fun _ : ι => k)
    (fun _ : ι => θ) (fun _ => hθ) hX Y hY hR hXsub h.1⟩

/-- Pointwise `L²(ℝ³) → L^∞(X)` damped-to-undamped 3D Helmholtz volume integral for all `γ : ℝ`. -/
def dampedAbsorptionL2ToLInfRaw (k γ : ℝ) (X : Set R3) (f : L2R 3) (x : R3) : ℂ :=
  ∫ y in X, dampedAbsorptionGreen3D k γ (x - y) * f y

theorem integrable_dampedAbsorptionGreen3D_mul_L2 (k γ : ℝ) {R : ℝ} (hR : 0 < R)
    {X : Set R3} (hX : MeasurableSet X) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (f : L2R 3) {x : R3} (hx : x ∈ X) :
    IntegrableOn (fun y : R3 => dampedAbsorptionGreen3D k γ (x - y) * f y) X volume ∧
      ‖dampedAbsorptionL2ToLInfRaw k γ X f x‖ ≤ Real.sqrt (R / (2 * Real.pi)) * ‖f‖ := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hG_mble : Measurable (fun y : R3 => dampedAbsorptionGreen3D k γ (x - y)) :=
    (measurable_dampedAbsorptionGreen3D k γ).comp (measurable_const.sub measurable_id)
  have hG0_mble : Measurable (fun y : R3 => helmholtzGreen3D 0 (x - y)) :=
    (measurable_helmholtzGreen3D 0).comp (measurable_const.sub measurable_id)
  have hf_mble : AEStronglyMeasurable (f : R3 → ℂ) μX := (Lp.aestronglyMeasurable f).restrict
  have hprod_mble : AEStronglyMeasurable
      (fun y : R3 => dampedAbsorptionGreen3D k γ (x - y) * f y) μX :=
    hG_mble.aestronglyMeasurable.mul hf_mble
  have hHolder : ∫⁻ y, ‖dampedAbsorptionGreen3D k γ (x - y) * f y‖ₑ ∂μX ≤
      ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi)) * ‖f‖) := by
    have hle_e : ∫⁻ y, ‖dampedAbsorptionGreen3D k γ (x - y) * f y‖ₑ ∂μX ≤
        ∫⁻ y, ((fun y => ‖helmholtzGreen3D 0 (x - y)‖ₑ) * (fun y => ‖(f : R3 → ℂ) y‖ₑ)) y ∂μX :=
      lintegral_mono fun y => by
        simp only [Pi.mul_apply, ← ofReal_norm, norm_mul,
          ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (norm_dampedAbsorptionGreen3D_le_helmholtzGreen3D k γ (x - y)) (norm_nonneg _))
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μX Real.HolderConjugate.two_two
      hG0_mble.eNorm.aemeasurable hf_mble.eNorm
    have hG_sq : (∫⁻ y, ‖helmholtzGreen3D 0 (x - y)‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi))) := by
      have hr2 : (fun y : R3 => ‖helmholtzGreen3D 0 (x - y)‖ₑ ^ (2 : ℝ)) =
          fun y : R3 => ‖helmholtzGreen3D 0 (x - y)‖ₑ ^ (2 : ℕ) := by
        ext y; exact ENNReal.rpow_two _
      rw [hr2]
      calc (∫⁻ y, ‖helmholtzGreen3D 0 (x - y)‖ₑ ^ (2 : ℕ) ∂μX) ^ (1 / 2 : ℝ)
          ≤ (ENNReal.ofReal (R / (2 * Real.pi))) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow
              (lintegral_eNorm_sq_helmholtzGreen3D_sub_le 0 hX hR hXsub hx) (by norm_num)
        _ = ENNReal.ofReal ((R / (2 * Real.pi)) ^ (1 / 2 : ℝ)) :=
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        _ = ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi))) := by rw [Real.sqrt_eq_rpow]
    have hf_sq : (∫⁻ y, ‖(f : R3 → ℂ) y‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal ‖f‖ := by
      have heq : (∫⁻ y, ‖(f : R3 → ℂ) y‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) =
          eLpNorm (f : R3 → ℂ) 2 μX := by
        rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hf_mble, eLpNorm'_eq_lintegral_eNorm]
        simp
      rw [heq]
      calc eLpNorm (f : R3 → ℂ) 2 μX
          ≤ eLpNorm (f : R3 → ℂ) 2 volume := eLpNorm_mono_measure _ Measure.restrict_le_self
        _ = ENNReal.ofReal ‖f‖ := by
            rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp f).eLpNorm_ne_top]
    calc ∫⁻ y, ‖dampedAbsorptionGreen3D k γ (x - y) * f y‖ₑ ∂μX
        ≤ ∫⁻ y, ((fun y => ‖helmholtzGreen3D 0 (x - y)‖ₑ) * (fun y => ‖(f : R3 → ℂ) y‖ₑ)) y ∂μX :=
          hle_e
      _ ≤ (∫⁻ y, ‖helmholtzGreen3D 0 (x - y)‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) *
            (∫⁻ y, ‖(f : R3 → ℂ) y‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) := h1
      _ ≤ ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi))) * ENNReal.ofReal ‖f‖ :=
          mul_le_mul' hG_sq hf_sq
      _ = ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi)) * ‖f‖) :=
          (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm
  refine ⟨⟨hprod_mble, lt_of_le_of_lt hHolder ENNReal.ofReal_lt_top⟩, ?_⟩
  unfold dampedAbsorptionL2ToLInfRaw
  calc ‖∫ y in X, dampedAbsorptionGreen3D k γ (x - y) * f y‖
      ≤ ∫ y in X, ‖dampedAbsorptionGreen3D k γ (x - y) * f y‖ := norm_integral_le_integral_norm _
    _ = (∫⁻ y, ‖dampedAbsorptionGreen3D k γ (x - y) * f y‖ₑ ∂μX).toReal :=
        integral_norm_eq_lintegral_eNorm hprod_mble
    _ ≤ (ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi)) * ‖f‖)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hHolder
    _ = Real.sqrt (R / (2 * Real.pi)) * ‖f‖ := ENNReal.toReal_ofReal (by positivity)

theorem memLp_dampedAbsorptionL2ToLInfRaw (k γ : ℝ) {R : ℝ} (hR : 0 < R)
    {X : Set R3} (hX : MeasurableSet X) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (f : L2R 3) :
    MemLp (dampedAbsorptionL2ToLInfRaw k γ X f) ∞ ((volume : Measure R3).restrict X) := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hmeas : AEStronglyMeasurable (dampedAbsorptionL2ToLInfRaw k γ X f) μX := by
    have hG_prod : Measurable (fun p : R3 × R3 => dampedAbsorptionGreen3D k γ (p.1 - p.2)) :=
      (measurable_dampedAbsorptionGreen3D k γ).comp (measurable_fst.sub measurable_snd)
    have hf_prod : AEStronglyMeasurable (fun p : R3 × R3 => (f : R3 → ℂ) p.2) (μX.prod μX) :=
      (Lp.aestronglyMeasurable f).restrict.comp_snd
    exact (hG_prod.aestronglyMeasurable.mul hf_prod).integral_prod_right'
  have hae : ∀ᵐ x ∂μX,
      ‖dampedAbsorptionL2ToLInfRaw k γ X f x‖ ≤ Real.sqrt (R / (2 * Real.pi)) * ‖f‖ := by
    filter_upwards [ae_restrict_mem hX] with x hx
    exact (integrable_dampedAbsorptionGreen3D_mul_L2 k γ hR hX hXsub f hx).2
  rw [MemLp, eLpNorm_exponent_top hmeas]
  exact lt_of_le_of_lt (eLpNormEssSup_le_of_ae_bound hae) ENNReal.ofReal_lt_top

/-- Bounded `L²(ℝ³) →L[ℂ] L^∞(X)` damped-to-undamped 3D Helmholtz volume propagator for all
`γ : ℝ` (including literal undamped `γ = 0`). -/
def dampedAbsorptionL2ToLInfOp (k γ : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) : L2R 3 →L[ℂ] LInfR3 X :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        (memLp_dampedAbsorptionL2ToLInfRaw k γ hR hX hXsub f).toLp
          (dampedAbsorptionL2ToLInfRaw k γ X f)
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(memLp_dampedAbsorptionL2ToLInfRaw k γ hR hX hXsub (f + g)).coeFn_toLp,
          Lp.coeFn_add
            ((memLp_dampedAbsorptionL2ToLInfRaw k γ hR hX hXsub f).toLp
              (dampedAbsorptionL2ToLInfRaw k γ X f))
            ((memLp_dampedAbsorptionL2ToLInfRaw k γ hR hX hXsub g).toLp
              (dampedAbsorptionL2ToLInfRaw k γ X g)),
          (memLp_dampedAbsorptionL2ToLInfRaw k γ hR hX hXsub f).coeFn_toLp,
          (memLp_dampedAbsorptionL2ToLInfRaw k γ hR hX hXsub g).coeFn_toLp,
          ae_restrict_mem hX] with x h1 h2 h3 h4 hx
        rw [h1, h2, Pi.add_apply, h3, h4]
        unfold dampedAbsorptionL2ToLInfRaw
        have hcongr : (fun y : R3 => dampedAbsorptionGreen3D k γ (x - y) * (f + g) y)
            =ᵐ[(volume : Measure R3).restrict X]
            fun y : R3 => dampedAbsorptionGreen3D k γ (x - y) * f y +
              dampedAbsorptionGreen3D k γ (x - y) * g y := by
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_add f g)] with y hy
          rw [hy, Pi.add_apply, mul_add]
        rw [integral_congr_ae hcongr,
          integral_add (integrable_dampedAbsorptionGreen3D_mul_L2 k γ hR hX hXsub f hx).1
            (integrable_dampedAbsorptionGreen3D_mul_L2 k γ hR hX hXsub g hx).1]
      map_smul' := fun c f => by
        apply Lp.ext
        simp only [RingHom.id_apply]
        filter_upwards [(memLp_dampedAbsorptionL2ToLInfRaw k γ hR hX hXsub (c • f)).coeFn_toLp,
          Lp.coeFn_smul c
            ((memLp_dampedAbsorptionL2ToLInfRaw k γ hR hX hXsub f).toLp
              (dampedAbsorptionL2ToLInfRaw k γ X f)),
          (memLp_dampedAbsorptionL2ToLInfRaw k γ hR hX hXsub f).coeFn_toLp] with x h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
        unfold dampedAbsorptionL2ToLInfRaw
        have hcongr : (fun y : R3 => dampedAbsorptionGreen3D k γ (x - y) * (c • f) y)
            =ᵐ[(volume : Measure R3).restrict X]
            fun y : R3 => c * (dampedAbsorptionGreen3D k γ (x - y) * f y) := by
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c f)] with y hy
          rw [hy, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hcongr, integral_const_mul] }
    (Real.sqrt (R / (2 * Real.pi)))
    fun f => by
      change ‖(memLp_dampedAbsorptionL2ToLInfRaw k γ hR hX hXsub f).toLp
        (dampedAbsorptionL2ToLInfRaw k γ X f)‖ ≤ _
      rw [Lp.norm_toLp, eLpNorm_exponent_top
        (memLp_dampedAbsorptionL2ToLInfRaw k γ hR hX hXsub f).aestronglyMeasurable]
      have hae : ∀ᵐ x ∂((volume : Measure R3).restrict X),
          ‖dampedAbsorptionL2ToLInfRaw k γ X f x‖ ≤ Real.sqrt (R / (2 * Real.pi)) * ‖f‖ := by
        filter_upwards [ae_restrict_mem hX] with x hx
        exact (integrable_dampedAbsorptionGreen3D_mul_L2 k γ hR hX hXsub f hx).2
      calc (eLpNormEssSup (dampedAbsorptionL2ToLInfRaw k γ X f)
            ((volume : Measure R3).restrict X)).toReal
          ≤ (ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi)) * ‖f‖)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hae)
        _ = Real.sqrt (R / (2 * Real.pi)) * ‖f‖ := ENNReal.toReal_ofReal (by positivity)

theorem dampedAbsorptionL2ToLInfOp_coeFn (k γ : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (f : L2R 3) :
    (dampedAbsorptionL2ToLInfOp k γ hX hR hXsub f : R3 → ℂ)
      =ᵐ[(volume : Measure R3).restrict X] dampedAbsorptionL2ToLInfRaw k γ X f := by
  simp only [dampedAbsorptionL2ToLInfOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  exact (memLp_dampedAbsorptionL2ToLInfRaw k γ hR hX hXsub f).coeFn_toLp

theorem dampedAbsorptionVolumeBilin3D_eq_L2ToLInf (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (γ ω : ℝ) (η : SupportedL2 X hX) (u : LInfR3 X) :
    dampedAbsorptionVolumeBilin3D k hX hR hXsub γ ω η u =
      ((ω ^ 2 : ℝ) : ℂ) •
        dampedAbsorptionL2ToLInfOp k γ hX hR hXsub (scatteredSourceOp 0 0 hX η u) := by
  apply Lp.ext
  filter_upwards [dampedAbsorptionVolumeBilin3D_apply_coeFn k hX hR hXsub γ ω η u,
    Lp.coeFn_smul ((ω ^ 2 : ℝ) : ℂ)
      (dampedAbsorptionL2ToLInfOp k γ hX hR hXsub (scatteredSourceOp 0 0 hX η u)),
    dampedAbsorptionL2ToLInfOp_coeFn k γ hX hR hXsub (scatteredSourceOp 0 0 hX η u)]
    with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
  unfold dampedAbsorptionVolumeRaw dampedAbsorptionL2ToLInfRaw
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (scatteredSourceOp_coeFn 0 0 hX η u),
    ae_restrict_mem hX] with y hy hx_y
  rw [hy]
  simp [scatteredSourceFun, Set.indicator_of_mem hx_y, planeWaveFun]

/-- **UNIVERSAL EXACT CLOSED-FORM MULTI-DETECTOR DISTORTED-BORN LEFT INVERSE ACROSS ALL `γ ∈ ℝ`
(INCLUDING LITERAL UNDAMPED PHYSICAL 3D OUTGOING HELMHOLTZ `γ = 0`, ZERO BORN SMALLNESS!):**
for EVERY `k, γ : ℝ`, `θ : R3`, multi-detector `Y : ι → Set R3` with `‖P_X P_{jointMask Y}‖ < 1`,
and EVERY non-resonant contrast `η_star` whose total wavefield satisfies `c₀ ≤ ‖u_*(x)‖` a.e. on
`X` (`c₀ > 0`), constructs an exact bounded linear left inverse
`K_multi = K_single ∘ spectralFusionCLM Y hY` to `distortedBornDeriv (S γ) η_star`! -/
theorem exists_distortedBorn_leftInv_dampedAbsorption3D_of_nonvanishing {ι : Type*} [Fintype ι]
    (k γ : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    (η_star : SupportedL2 X hX)
    (hunit : IsUnit (1 - (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub γ).G η_star))
    {c0 : ℝ} (hc0_pos : 0 < c0)
    (hu_pos : ∀ᵐ x ∂((volume : Measure R3).restrict X),
      c0 ≤ ‖resolventTotalField
        (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub γ) η_star x‖) :
    let S := dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub γ
    ∃ K_multi : (ι → L2R 3) →L[ℂ] SupportedL2 X hX,
      ∀ x : SupportedL2 X hX, K_multi (distortedBornDeriv S η_star x) = x := by
  intro S
  let S_single : LippmannSchwingerSystem ℂ (SupportedL2 X hX) (LInfR3 X) (L2R 3) :=
    { G := S.G
      M := helmholtzMaskedMeasBilin k θ hX (measurableSet_jointMask Y hY)
      u₀ := incidentPlaneWave k θ X }
  have hu_eq : resolventTotalField S_single η_star = resolventTotalField S η_star :=
    resolventTotalField_eq_of_G_u₀ S_single S rfl rfl rfl
  have hu_pos_s : ∀ᵐ x ∂((volume : Measure R3).restrict X),
      c0 ≤ ‖resolventTotalField S_single η_star x‖ := by
    filter_upwards [hu_pos] with x hx
    rwa [hu_eq]
  obtain ⟨invUOp, hinvU⟩ := exists_invUOp_scatteredSource_leftInv 0 0 hX
    (resolventTotalField S_single η_star) hc0_pos hu_pos_s
  let a : L2R 3 →L[ℂ] LInfR3 X :=
    ((k ^ 2 : ℝ) : ℂ) • dampedAbsorptionL2ToLInfOp k γ hX hR hXsub
  let b : LInfR3 X →L[ℂ] L2R 3 := scatteredSourceOp 0 0 hX η_star
  let D_L2 : L2R 3 →L[ℂ] L2R 3 := 1 - b.comp a
  let K_PG : L2R 3 →L[ℂ] SupportedL2 X hX :=
    papoulisGerchbergCLM X (jointMask Y) hX (measurableSet_jointMask Y hY) hT
  let K_single : L2R 3 →L[ℂ] SupportedL2 X hX :=
    (projectToSupportedL2 hX).comp
      (invUOp.comp (D_L2.comp ((demodOp k θ).comp ((SupportedL2 X hX).subtypeL.comp K_PG))))
  have hK_single : ∀ x : SupportedL2 X hX, K_single (distortedBornDeriv S_single η_star x) = x := by
    intro x
    let u_star : LInfR3 X := resolventTotalField S_single η_star
    let src_x : L2R 3 := scatteredSourceOp 0 0 hX x u_star
    let w_x : LInfR3 X := lsResolvent S_single η_star (a src_x)
    let z_x : L2R 3 := src_x + b w_x
    have hG_eq : ∀ (ζ : SupportedL2 X hX) (u : LInfR3 X),
        S_single.G ζ u = a (scatteredSourceOp 0 0 hX ζ u) := fun ζ u =>
      dampedAbsorptionVolumeBilin3D_eq_L2ToLInf k hX hR hXsub γ k ζ u
    have hM_eq : ∀ (ζ : SupportedL2 X hX) (u : LInfR3 X),
        S_single.M ζ u =
          ((spectralProj (jointMask Y)ᶜ (measurableSet_jointMask Y hY).compl).comp
            (demodOp (-k) θ)) (scatteredSourceOp 0 0 hX ζ u) := fun ζ u => by
      have h1 : S_single.M ζ u =
          spectralProj (jointMask Y)ᶜ (measurableSet_jointMask Y hY).compl
            (scatteredSourceOp k θ hX ζ u) := by
        simp only [S_single, helmholtzMaskedMeasBilin, LinearMap.mkContinuous_apply,
          LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.comp_apply]
      rw [h1, scatteredSourceOp_eq_demodOp_zero k θ hX ζ u, ContinuousLinearMap.comp_apply]
    have hderiv_eq : distortedBornDeriv S_single η_star x =
        spectralProj (jointMask Y)ᶜ (measurableSet_jointMask Y hY).compl (demodOp (-k) θ z_x) :=
      distortedBornDeriv_eq_map_add S_single a
        ((spectralProj (jointMask Y)ᶜ (measurableSet_jointMask Y hY).compl).comp (demodOp (-k) θ))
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
    have hPG_val : K_PG (spectralProj (jointMask Y)ᶜ (measurableSet_jointMask Y hY).compl
        (demodOp (-k) θ z_x)) = ⟨demodOp (-k) θ z_x, hdz_supp⟩ :=
      papoulisGerchbergCLM_leftInverse X (jointMask Y) hX (measurableSet_jointMask Y hY) hT
        ⟨demodOp (-k) θ z_x, hdz_supp⟩
    have hPG_z : ((SupportedL2 X hX).subtypeL (K_PG (distortedBornDeriv S_single η_star x))) =
        demodOp (-k) θ z_x := by
      rw [hderiv_eq, hPG_val]; rfl
    have hD_z : D_L2 z_x = src_x :=
      one_sub_comp_apply_lsResolvent S_single η_star a b (fun u => hG_eq η_star u) hunit src_x
    simp only [K_single, ContinuousLinearMap.comp_apply]
    rw [hPG_z, demodOp_apply_demodOp_neg, hD_z]
    exact hinvU x
  exact exists_distortedBorn_leftInv_of_pushForward S S_single (spectralFusionCLM Y hY) rfl rfl
    (spectralFusionCLM_multiDetectorMaskedMeasBilin k θ hX Y hY)
    η_star ⟨K_single, hK_single⟩

/-- **EXACT CLOSED-FORM DISTORTED-BORN LEFT INVERSE FOR LITERAL UNDAMPED 3D OUTGOING HELMHOLTZ
(`γ = 0`, ZERO BORN SMALLNESS!):** immediate `γ = 0` specialization of
`exists_distortedBorn_leftInv_dampedAbsorption3D_of_nonvanishing`. -/
theorem exists_distortedBorn_leftInv_undampedHelmholtz3D_of_nonvanishing {ι : Type*} [Fintype ι]
    (k : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    (η_star : SupportedL2 X hX)
    (hunit : IsUnit (1 - (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0).G η_star))
    {c0 : ℝ} (hc0_pos : 0 < c0)
    (hu_pos : ∀ᵐ x ∂((volume : Measure R3).restrict X),
      c0 ≤ ‖resolventTotalField
        (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0) η_star x‖) :
    let S₀ := dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0
    ∃ K_multi : (ι → L2R 3) →L[ℂ] SupportedL2 X hX,
      ∀ x : SupportedL2 X hX, K_multi (distortedBornDeriv S₀ η_star x) = x :=
  exists_distortedBorn_leftInv_dampedAbsorption3D_of_nonvanishing k 0 θ hX Y hY hR hXsub hT
    η_star hunit hc0_pos hu_pos

end DampingLipschitzOperator

/-!
## Section 2: Exact `O(γ)` Limiting Absorption Principle (`γ → 0⁺`) Beyond Born's Radius
-/

section LimitingAbsorptionBeyondBorn

private theorem limiting_absorption_abstract_perturbation {E U F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (S₁ S₀ : LippmannSchwingerSystem ℂ E U F) (η_star : E) {δG : ℝ}
    (hM_eq : S₁.M = S₀.M) (hu_eq : S₁.u₀ = S₀.u₀)
    (hM_le : ‖S₀.M‖ ≤ 1) (hu_le : ‖S₀.u₀‖ ≤ 1)
    (hG_le : ‖S₁.G - S₀.G‖ ≤ δG) (hδG_nn : 0 ≤ δG)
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
    exact ((S₁.G - S₀.G).le_opNorm η_star).trans
      (mul_le_mul_of_nonneg_right hG_le (norm_nonneg η_star))
  have hsmall' : ‖R₀‖ * ‖S₁.G η_star - S₀.G η_star‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hG_diff (norm_nonneg R₀)).trans hsmall
  obtain ⟨hunit₁, hR₁_norm, _, hR₁_diff⟩ :=
    joint_resolvent_stability S₁ S₀ hunit η_star hsmall'
  have hRdiff_bd : ‖lsResolvent S₁ η_star - R₀‖ ≤ 2 * ‖R₀‖ ^ 2 * δG * ‖η_star‖ := by
    calc ‖lsResolvent S₁ η_star - R₀‖
        ≤ 2 * ‖R₀‖ ^ 2 * ‖S₁.G η_star - S₀.G η_star‖ := hR₁_diff
      _ ≤ 2 * ‖R₀‖ ^ 2 * (δG * ‖η_star‖) :=
          mul_le_mul_of_nonneg_left hG_diff (by positivity)
      _ = 2 * ‖R₀‖ ^ 2 * δG * ‖η_star‖ := by ring
  have hu_diff :
      ‖resolventTotalField S₁ η_star - resolventTotalField S₀ η_star‖ ≤
        2 * ‖R₀‖ ^ 2 * δG * ‖η_star‖ := by
    have hu_split : resolventTotalField S₁ η_star - resolventTotalField S₀ η_star =
        (lsResolvent S₁ η_star - R₀) S₀.u₀ := by
      unfold resolventTotalField
      rw [hu_eq, sub_apply]
    rw [hu_split]
    calc ‖(lsResolvent S₁ η_star - R₀) S₀.u₀‖
        ≤ ‖lsResolvent S₁ η_star - R₀‖ * ‖S₀.u₀‖ := (lsResolvent S₁ η_star - R₀).le_opNorm _
      _ ≤ (2 * ‖R₀‖ ^ 2 * δG * ‖η_star‖) * 1 :=
          mul_le_mul hRdiff_bd hu_le (norm_nonneg _) (by positivity)
      _ = 2 * ‖R₀‖ ^ 2 * δG * ‖η_star‖ := mul_one _
  have hΦ_diff :
      ‖resolventForwardMap S₁ η_star - resolventForwardMap S₀ η_star‖ ≤
        2 * ‖R₀‖ ^ 2 * δG * ‖η_star‖ ^ 2 := by
    have hΦ_split : resolventForwardMap S₁ η_star - resolventForwardMap S₀ η_star =
        S₀.M η_star (resolventTotalField S₁ η_star - resolventTotalField S₀ η_star) := by
      unfold resolventForwardMap
      rw [hM_eq, ← map_sub]
    rw [hΦ_split]
    have hMη_le : ‖S₀.M η_star‖ ≤ ‖η_star‖ := by
      simpa only [one_mul] using (S₀.M.le_opNorm η_star).trans
        (mul_le_mul_of_nonneg_right hM_le (norm_nonneg η_star))
    calc ‖S₀.M η_star (resolventTotalField S₁ η_star - resolventTotalField S₀ η_star)‖
        ≤ ‖S₀.M η_star‖ * ‖resolventTotalField S₁ η_star - resolventTotalField S₀ η_star‖ :=
          (S₀.M η_star).le_opNorm _
      _ ≤ ‖η_star‖ * (2 * ‖R₀‖ ^ 2 * δG * ‖η_star‖) :=
          mul_le_mul hMη_le hu_diff (norm_nonneg _) (norm_nonneg _)
      _ = 2 * ‖R₀‖ ^ 2 * δG * ‖η_star‖ ^ 2 := by ring
  exact ⟨hunit₁, hR₁_norm, hRdiff_bd, hu_diff, hΦ_diff⟩

/-- **QUANTITATIVE `O(γ)` LIMITING ABSORPTION PRINCIPLE BEYOND BORN'S RADIUS:**
for EVERY wavenumber `k : ℝ`, incident direction `θ : R3`, bounded measurable `X ⊆ closedBall 0 R`,
multi-detector family `Y : ι → Set R3`, and EVERY arbitrarily strong non-resonant undamped 3D
contrast `η_star : SupportedL2 X hX` (`IsUnit (1 - (S 0).G η_star)`, **ZERO Born smallness!**),
whenever `0 ≤ γ` satisfies
`‖lsResolvent (S 0) η_star‖ * (k² √(R³ / (12 π)) * γ * ‖η_star‖) ≤ 1 / 2`:
1. Non-resonance persists at damping `γ`: `IsUnit (1 - (S γ).G η_star)`;
2. Uniform resolvent bound `‖lsResolvent (S γ) η_star‖ ≤ 2 * ‖lsResolvent (S 0) η_star‖`;
3. Exact `O(γ)` resolvent convergence;
4. Exact `O(γ)` total-wavefield convergence
   `‖resolventTotalField (S γ) η_star - resolventTotalField (S 0) η_star‖ ≤
     2 * ‖R₀‖² * k² √(R³ / (12 π)) * ‖η_star‖ * γ`;
5. Exact `O(γ)` multi-detector nonlinear forward-map convergence
   `‖resolventForwardMap (S γ) η_star - resolventForwardMap (S 0) η_star‖ ≤
     2 * ‖R₀‖² * k² √(R³ / (12 π)) * ‖η_star‖² * γ`! -/
theorem limiting_absorption_beyondBorn_wavefield_and_forwardMap {ι : Type*} [Fintype ι]
    (k : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η_star : SupportedL2 X hX}
    (hunit : IsUnit (1 - (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0).G η_star))
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hsmall :
      ‖lsResolvent (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0) η_star‖ *
        (k ^ 2 * Real.sqrt (R ^ 3 / (12 * Real.pi)) * γ * ‖η_star‖) ≤ 1 / 2) :
    let S := dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub
    let R₀ := lsResolvent (S 0) η_star
    let C_L := k ^ 2 * Real.sqrt (R ^ 3 / (12 * Real.pi))
    IsUnit (1 - (S γ).G η_star) ∧
      ‖lsResolvent (S γ) η_star‖ ≤ 2 * ‖R₀‖ ∧
      ‖lsResolvent (S γ) η_star - R₀‖ ≤ 2 * ‖R₀‖ ^ 2 * C_L * ‖η_star‖ * γ ∧
      ‖resolventTotalField (S γ) η_star - resolventTotalField (S 0) η_star‖ ≤
        2 * ‖R₀‖ ^ 2 * C_L * ‖η_star‖ * γ ∧
      ‖resolventForwardMap (S γ) η_star - resolventForwardMap (S 0) η_star‖ ≤
        2 * ‖R₀‖ ^ 2 * C_L * ‖η_star‖ ^ 2 * γ := by
  have hG_le :
      ‖(dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub γ).G -
          (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0).G‖ ≤
        k ^ 2 * Real.sqrt (R ^ 3 / (12 * Real.pi)) * γ := by
    have h := norm_dampedAbsorptionVolumeBilin3D_sub_damping_le k hX hR hXsub γ 0 k
    rw [sub_zero, abs_of_nonneg hγ] at h
    exact h.trans_eq (by ring)
  have hsmall' :
      ‖lsResolvent (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0) η_star‖ *
        (k ^ 2 * Real.sqrt (R ^ 3 / (12 * Real.pi)) * γ * ‖η_star‖) ≤ 1 / 2 := hsmall
  have hres := limiting_absorption_abstract_perturbation
    (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub γ)
    (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0) η_star
    rfl rfl (norm_multiDetectorMaskedMeasBilin_le_one k θ hX Y hY)
    (norm_incidentPlaneWave_le_one k θ X) hG_le (by positivity) hunit hsmall'
  refine ⟨hres.1, hres.2.1, ?_, ?_, ?_⟩
  · exact hres.2.2.1.trans_eq (by ring)
  · exact hres.2.2.2.1.trans_eq (by ring)
  · exact hres.2.2.2.2.trans_eq (by ring)

/-- **Topological Limiting Absorption Convergence (`γ → 0⁺`) Beyond Born's Radius:**
for EVERY arbitrarily strong non-resonant undamped 3D contrast `η_star`, constructs `γ₀ > 0`
with persistent non-resonance on `[0, γ₀]` AND proves right-hand limits `u_γ → u_0` in `L^∞(X)`
and `Φ_γ → Φ_0` in `ι → L²(ℝ³)` as `γ → 0⁺`! -/
theorem tendsto_limiting_absorption_beyondBorn_3D {ι : Type*} [Fintype ι]
    (k : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η_star : SupportedL2 X hX}
    (hunit : IsUnit (1 - (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0).G η_star)) :
    let S := dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub
    ∃ γ₀ : ℝ, 0 < γ₀ ∧
      (∀ γ ∈ Set.Icc (0 : ℝ) γ₀, IsUnit (1 - (S γ).G η_star)) ∧
      Tendsto (fun γ : ℝ => resolventTotalField (S γ) η_star) (𝓝[≥] 0)
        (𝓝 (resolventTotalField (S 0) η_star)) ∧
      Tendsto (fun γ : ℝ => resolventForwardMap (S γ) η_star) (𝓝[≥] 0)
        (𝓝 (resolventForwardMap (S 0) η_star)) := by
  intro S
  let R₀ := lsResolvent (S 0) η_star
  let C_L := k ^ 2 * Real.sqrt (R ^ 3 / (12 * Real.pi))
  let D : ℝ := ‖R₀‖ * C_L * ‖η_star‖ + 1
  have hD_pos : 0 < D := by dsimp only [D, C_L]; positivity
  let γ₀ : ℝ := (2 * D)⁻¹
  have hγ0_pos : 0 < γ₀ := by dsimp only [γ₀]; positivity
  have hsmall_of : ∀ γ : ℝ, 0 ≤ γ → γ ≤ γ₀ →
      ‖R₀‖ * (C_L * γ * ‖η_star‖) ≤ 1 / 2 := fun γ hγ hγ_le => by
    have h1 : ‖R₀‖ * (C_L * γ * ‖η_star‖) = (‖R₀‖ * C_L * ‖η_star‖) * γ := by ring
    rw [h1]
    calc (‖R₀‖ * C_L * ‖η_star‖) * γ
        ≤ D * γ₀ := mul_le_mul (by dsimp only [D]; linarith) hγ_le hγ hD_pos.le
      _ = 1 / 2 := by dsimp only [γ₀]; field_simp [hD_pos.ne']
  have hmem_Icc : ∀ᶠ γ : ℝ in 𝓝[≥] 0, γ ∈ Set.Icc (0 : ℝ) γ₀ := by
    have h1 : ∀ᶠ γ : ℝ in 𝓝[≥] 0, 0 ≤ γ := self_mem_nhdsWithin
    have h2 : ∀ᶠ γ : ℝ in 𝓝[≥] 0, γ < γ₀ :=
      nhdsWithin_le_nhds (Iio_mem_nhds hγ0_pos)
    filter_upwards [h1, h2] with γ hγ0 hγlt
    exact ⟨hγ0, hγlt.le⟩
  refine ⟨γ₀, hγ0_pos, fun γ hγ =>
    (limiting_absorption_beyondBorn_wavefield_and_forwardMap k θ hX Y hY hR hXsub hunit hγ.1
      (hsmall_of γ hγ.1 hγ.2)).1, ?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun γ : ℝ => (2 * ‖R₀‖ ^ 2 * C_L * ‖η_star‖) * γ) (𝓝[≥] 0) (𝓝 0) := by
      have hid : Tendsto (fun γ : ℝ => γ) (𝓝[≥] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa only [mul_zero] using hid.const_mul (2 * ‖R₀‖ ^ 2 * C_L * ‖η_star‖)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [hmem_Icc] with γ hγ
    exact (limiting_absorption_beyondBorn_wavefield_and_forwardMap k θ hX Y hY hR hXsub hunit
      hγ.1 (hsmall_of γ hγ.1 hγ.2)).2.2.2.1
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim :
        Tendsto (fun γ : ℝ => (2 * ‖R₀‖ ^ 2 * C_L * ‖η_star‖ ^ 2) * γ) (𝓝[≥] 0) (𝓝 0) := by
      have hid : Tendsto (fun γ : ℝ => γ) (𝓝[≥] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa only [mul_zero] using hid.const_mul (2 * ‖R₀‖ ^ 2 * C_L * ‖η_star‖ ^ 2)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [hmem_Icc] with γ hγ
    exact (limiting_absorption_beyondBorn_wavefield_and_forwardMap k θ hX Y hY hR hXsub hunit
      hγ.1 (hsmall_of γ hγ.1 hγ.2)).2.2.2.2

private theorem limiting_absorption_dbim_transfer_abstract {E U F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (S : ℝ → LippmannSchwingerSystem ℂ E U F) (η_star : E) {C_L : ℝ} (hCL_nn : 0 ≤ C_L)
    (hdist_le : ∀ γ : ℝ, 0 ≤ γ → systemDist (S γ) (S 0) ≤ C_L * γ)
    (hΦ_le : ∀ γ : ℝ, 0 ≤ γ →
      ‖lsResolvent (S 0) η_star‖ * (C_L * γ * ‖η_star‖) ≤ 1 / 2 →
      ‖resolventForwardMap (S γ) η_star - resolventForwardMap (S 0) η_star‖ ≤
        2 * ‖lsResolvent (S 0) η_star‖ ^ 2 * C_L * ‖η_star‖ ^ 2 * γ)
    (hunit : IsUnit (1 - (S 0).G η_star))
    (K_star : F →L[ℂ] E) (hleft : ∀ x : E, K_star (distortedBornDeriv (S 0) η_star x) = x)
    {κ_star : ℝ} (hK_le : ‖K_star‖ ≤ κ_star) :
    let C_Φ := 2 * ‖lsResolvent (S 0) η_star‖ ^ 2 * C_L * ‖η_star‖ ^ 2
    ∃ (γ₀ r_t R_t : ℝ), 0 < γ₀ ∧ 0 < r_t ∧ 0 < R_t ∧ 4 * r_t ≤ R_t ∧
      ∀ (γ : ℝ) (η_bg : E),
        γ ∈ Set.Icc (0 : ℝ) γ₀ → ‖η_bg - η_star‖ ≤ r_t →
        let K_bg := clmLeftInvPerturb K_star
          (distortedBornDeriv (S 0) η_star) (distortedBornDeriv (S γ) η_bg)
        IsUnit (1 - (S γ).G η_bg) ∧
          (∀ x : E, K_bg (distortedBornDeriv (S γ) η_bg x) = x) ∧
          ‖K_bg‖ ≤ 2 * κ_star ∧
          (∀ η_target : E, ‖η_target - η_bg‖ ≤ R_t / 2 →
            (∀ n : ℕ,
              ‖dbimIter (S γ) η_bg K_bg (resolventForwardMap (S γ) η_target) η_bg n - η_target‖ ≤
                ‖η_target - η_bg‖ * (1 / 2 : ℝ) ^ (2 ^ n - 1)) ∧
            Tendsto (dbimIter (S γ) η_bg K_bg (resolventForwardMap (S γ) η_target) η_bg)
              atTop (𝓝 η_target)) ∧
          (∀ (ϕ_δ : F) (δ : ℝ),
            0 ≤ δ → 8 * κ_star * (δ + C_Φ * γ) ≤ R_t / 2 →
            ‖ϕ_δ - resolventForwardMap (S 0) η_star‖ ≤ δ →
            ∀ n : ℕ,
              ‖dbimIter (S γ) η_bg K_bg ϕ_δ η_bg n - η_star‖ ≤
                (1 / 2 : ℝ) ^ n * ‖η_star - η_bg‖ + 8 * κ_star * (δ + C_Φ * γ)) := by
  intro C_Φ
  obtain ⟨ρ_S, r_t, R_t, hρ_pos, hr_pos, hR_pos, h4r, htrans⟩ :=
    exists_joint_beyondBorn_dbim_tube_transfer (S 0) η_star hunit K_star hleft hK_le
  let D₁ : ℝ := C_L + 1
  let D₂ : ℝ := ‖lsResolvent (S 0) η_star‖ * C_L * ‖η_star‖ + 1
  have hD1_pos : 0 < D₁ := by dsimp only [D₁]; positivity
  have hD2_pos : 0 < D₂ := by dsimp only [D₂]; positivity
  let γ₀ : ℝ := min (ρ_S / D₁) (2 * D₂)⁻¹
  have hγ0_pos : 0 < γ₀ := lt_min (by positivity) (by positivity)
  refine ⟨γ₀, r_t, R_t, hγ0_pos, hr_pos, hR_pos, h4r, fun γ η_bg hγ hbg => ?_⟩
  have hS_dist : systemDist (S γ) (S 0) ≤ ρ_S := by
    have hγ_le1 : γ ≤ ρ_S / D₁ := hγ.2.trans (min_le_left _ _)
    calc systemDist (S γ) (S 0)
        ≤ C_L * γ := hdist_le γ hγ.1
      _ ≤ D₁ * (ρ_S / D₁) :=
          mul_le_mul (by dsimp only [D₁]; linarith) hγ_le1 hγ.1 hD1_pos.le
      _ = ρ_S := mul_div_cancel₀ ρ_S hD1_pos.ne'
  have hsmall : ‖lsResolvent (S 0) η_star‖ * (C_L * γ * ‖η_star‖) ≤ 1 / 2 := by
    have hγ_le2 : γ ≤ (2 * D₂)⁻¹ := hγ.2.trans (min_le_right _ _)
    have h1 : ‖lsResolvent (S 0) η_star‖ * (C_L * γ * ‖η_star‖) =
        (‖lsResolvent (S 0) η_star‖ * C_L * ‖η_star‖) * γ := by ring
    rw [h1]
    calc (‖lsResolvent (S 0) η_star‖ * C_L * ‖η_star‖) * γ
        ≤ D₂ * (2 * D₂)⁻¹ :=
          mul_le_mul (by dsimp only [D₂]; linarith) hγ_le2 hγ.1 hD2_pos.le
      _ = 1 / 2 := by field_simp [hD2_pos.ne']
  have hΦ_err : ‖resolventForwardMap (S γ) η_star - resolventForwardMap (S 0) η_star‖ ≤
      C_Φ * γ := hΦ_le γ hγ.1 hsmall
  obtain ⟨hu, hl, hn, _, hclean, hnoisy⟩ := htrans (S γ) η_bg hS_dist hbg
  refine ⟨hu, hl, hn, hclean, fun ϕ_δ δ hδ hsmall_eff hnoise n => ?_⟩
  have hη_in : ‖η_star - η_bg‖ ≤ R_t / 2 := by
    rw [norm_sub_rev]
    linarith only [hbg, h4r, hr_pos]
  have hδ_eff_nn : 0 ≤ δ + C_Φ * γ := by
    have hCΦ_nn : 0 ≤ C_Φ := by dsimp only [C_Φ]; positivity
    exact add_nonneg hδ (mul_nonneg hCΦ_nn hγ.1)
  have hnoise_eff : ‖ϕ_δ - resolventForwardMap (S γ) η_star‖ ≤ δ + C_Φ * γ := by
    have hsplit : ϕ_δ - resolventForwardMap (S γ) η_star =
        (ϕ_δ - resolventForwardMap (S 0) η_star) +
          (resolventForwardMap (S 0) η_star - resolventForwardMap (S γ) η_star) := by abel
    rw [hsplit]
    have hrev : ‖resolventForwardMap (S 0) η_star - resolventForwardMap (S γ) η_star‖ ≤ C_Φ * γ :=
      by rwa [norm_sub_rev]
    exact (norm_add_le _ _).trans (add_le_add hnoise hrev)
  exact hnoisy η_star ϕ_δ (δ + C_Φ * γ) hη_in hδ_eff_nn hsmall_eff hnoise_eff n

/-- **LIMITING ABSORPTION BEYOND-BORN DBIM TUBE TRANSFER & CROSS-MODEL RECOVERY:**
around ANY non-resonant left-invertible undamped 3D contrast `(S 0, η_star)` (**ZERO Born
smallness!**), constructs explicit `γ₀ > 0`, `r_t > 0`, `R_t > 0` (`4 * r_t ≤ R_t`) such that for
EVERY small damping `γ ∈ [0, γ₀]` and EVERY background `‖η_bg - η_star‖ ≤ r_t`:
1. `(S γ, η_bg)` inherits non-resonance and exact perturbed left inverse `K_bg` (`‖K_bg‖ ≤ 2 κ_*`);
2. Clean doubly-exponential DBIM convergence at damping `γ` for every target `‖η - η_bg‖ ≤ R_t / 2`;
3. **Cross-model undamped-data recovery:** running the **damped-`γ` DBIM solver** directly on noisy
   **undamped (`γ = 0`) physical scattering data** `ϕ_δ` (`‖ϕ_δ - resolventForwardMap (S 0) η_*‖ ≤
   δ`) recovers the literal undamped contrast `η_star` with explicit `O(δ + γ)` Limiting Absorption
   error bound `(1 / 2)^n * ‖η_star - η_bg‖ + 8 * κ_star * (δ + C_Φ * γ)`! -/
theorem limiting_absorption_beyondBorn_dbim_tube_transfer {ι : Type*} [Fintype ι]
    (k : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η_star : SupportedL2 X hX)
    (hunit : IsUnit (1 - (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0).G η_star))
    (K_star : (ι → L2R 3) →L[ℂ] SupportedL2 X hX)
    (hleft : ∀ x : SupportedL2 X hX,
      K_star (distortedBornDeriv
        (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0) η_star x) = x)
    {κ_star : ℝ} (hK_le : ‖K_star‖ ≤ κ_star) :
    let S := dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub
    let C_Φ := 2 * ‖lsResolvent (S 0) η_star‖ ^ 2 *
      (k ^ 2 * Real.sqrt (R ^ 3 / (12 * Real.pi))) * ‖η_star‖ ^ 2
    ∃ (γ₀ r_t R_t : ℝ), 0 < γ₀ ∧ 0 < r_t ∧ 0 < R_t ∧ 4 * r_t ≤ R_t ∧
      ∀ (γ : ℝ) (η_bg : SupportedL2 X hX),
        γ ∈ Set.Icc (0 : ℝ) γ₀ → ‖η_bg - η_star‖ ≤ r_t →
        let K_bg := clmLeftInvPerturb K_star
          (distortedBornDeriv (S 0) η_star) (distortedBornDeriv (S γ) η_bg)
        IsUnit (1 - (S γ).G η_bg) ∧
          (∀ x : SupportedL2 X hX, K_bg (distortedBornDeriv (S γ) η_bg x) = x) ∧
          ‖K_bg‖ ≤ 2 * κ_star ∧
          (∀ η_target : SupportedL2 X hX, ‖η_target - η_bg‖ ≤ R_t / 2 →
            (∀ n : ℕ,
              ‖dbimIter (S γ) η_bg K_bg (resolventForwardMap (S γ) η_target) η_bg n - η_target‖ ≤
                ‖η_target - η_bg‖ * (1 / 2 : ℝ) ^ (2 ^ n - 1)) ∧
            Tendsto (dbimIter (S γ) η_bg K_bg (resolventForwardMap (S γ) η_target) η_bg)
              atTop (𝓝 η_target)) ∧
          (∀ (ϕ_δ : ι → L2R 3) (δ : ℝ),
            0 ≤ δ → 8 * κ_star * (δ + C_Φ * γ) ≤ R_t / 2 →
            ‖ϕ_δ - resolventForwardMap (S 0) η_star‖ ≤ δ →
            ∀ n : ℕ,
              ‖dbimIter (S γ) η_bg K_bg ϕ_δ η_bg n - η_star‖ ≤
                (1 / 2 : ℝ) ^ n * ‖η_star - η_bg‖ + 8 * κ_star * (δ + C_Φ * γ)) :=
  limiting_absorption_dbim_transfer_abstract
    (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub) η_star (by positivity)
    (fun γ hγ => by
      have h := systemDist_dampedAbsorptionHelmholtz3DSystem_le k θ hX Y hY hR hXsub γ 0
      rw [sub_zero, abs_of_nonneg hγ] at h
      exact h.trans_eq (by ring))
    (fun γ hγ hsmall =>
      (limiting_absorption_beyondBorn_wavefield_and_forwardMap k θ hX Y hY hR hXsub
        hunit hγ hsmall).2.2.2.2)
    hunit K_star hleft hK_le

end LimitingAbsorptionBeyondBorn

/-!
## Section 3: Quantitative `O(e^{-γ (r - R)} / r²)` Damped Outgoing Far-Field Expansion,
Complex-Wavenumber Laplace–Fourier Limit & `O(γ)` Far-Field Limiting Absorption
-/

section DampedFarFieldAsymptotics

/-- **Complex-Wavenumber Damped Outgoing 3D Far-Field Scattering Amplitude:**
`dampedFarFieldAmplitude3D k γ ω η u ω_dir =
  (ω² / (4 π)) ∫_{y ∈ X} exp((γ - i k) ⟨y, ω_dir⟩) η(y) u(y) dy`.
Coincides identically with `farFieldAmplitude3D k η u ω_dir` at `γ = 0, ω = k`. -/
def dampedFarFieldAmplitude3D (k γ ω : ℝ) {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfR3 X) (ω_dir : R3) : ℂ :=
  ((ω ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
    ∫ y in X, Complex.exp (dampedHelmholtzAlpha k γ * (⟪y, ω_dir⟫ : ℂ)) *
      ((η : L2R 3) y * u y)

theorem dampedFarFieldAmplitude3D_zero (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfR3 X) (ω_dir : R3) :
    dampedFarFieldAmplitude3D k 0 k η u ω_dir = farFieldAmplitude3D k η u ω_dir := by
  unfold dampedFarFieldAmplitude3D farFieldAmplitude3D dampedHelmholtzAlpha
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  simp

/-- Sharp complex-wavenumber exponential MVT bound on `[p, d]`:
`‖exp(-(γ - i k) d) - exp(-(γ - i k) p)‖ ≤ (γ + |k|) * e^{-γ p} * (d - p)` for `γ ≥ 0, p ≤ d`.
-/
theorem norm_exp_neg_alpha_sub_le (k : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) {p d : ℝ} (hpd : p ≤ d) :
    ‖Complex.exp (-dampedHelmholtzAlpha k γ * (d : ℂ)) -
        Complex.exp (-dampedHelmholtzAlpha k γ * (p : ℂ))‖ ≤
      (γ + |k|) * Real.exp (-γ * p) * (d - p) := by
  set α : ℂ := dampedHelmholtzAlpha k γ
  let f : ℝ → ℂ := fun t => Complex.exp (-α * (t : ℂ))
  have hderiv : ∀ t ∈ Set.Icc p d,
      HasDerivWithinAt f (-α * Complex.exp (-α * (t : ℂ))) (Set.Icc p d) t := fun t _ => by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => -α * (s : ℂ)) (-α) t := by
      simpa using h1.const_mul (-α)
    simpa [f, mul_comm] using h2.cexp.hasDerivWithinAt
  have hα_norm : ‖α‖ ≤ γ + |k| := by
    dsimp only [α]
    unfold dampedHelmholtzAlpha
    calc ‖(γ : ℂ) - Complex.I * (k : ℂ)‖
        ≤ ‖(γ : ℂ)‖ + ‖Complex.I * (k : ℂ)‖ := norm_sub_le _ _
      _ = γ + |k| := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hγ, norm_mul, Complex.norm_I,
            one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hbound : ∀ t ∈ Set.Icc p d,
      ‖-α * Complex.exp (-α * (t : ℂ))‖ ≤ (γ + |k|) * Real.exp (-γ * p) := fun t ht => by
    rw [norm_mul, norm_neg, Complex.norm_exp]
    have hre : (-α * (t : ℂ)).re = -γ * t := by
      dsimp only [α]
      rw [neg_mul, Complex.neg_re, Complex.mul_re, dampedHelmholtzAlpha_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, neg_mul]
    rw [hre]
    have hexp_le : Real.exp (-γ * t) ≤ Real.exp (-γ * p) :=
      Real.exp_le_exp.mpr (by nlinarith only [hγ, ht.1])
    exact mul_le_mul hα_norm hexp_le (Real.exp_pos _).le (by positivity)
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f)
    hderiv hbound (convex_Icc p d) ⟨le_rfl, hpd⟩ ⟨hpd, le_rfl⟩
  have hdp_abs : ‖d - p‖ = d - p := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hpd)]
  simpa only [f, hdp_abs] using hlip

/-- **Quantitative `O(e^{-γ (r - R)} / r²)` Damped Outgoing 3D Green's Kernel Asymptotic Bound:**
for EVERY `k : ℝ`, `γ ≥ 0`, unit `‖ω_dir‖ = 1`, `‖y‖ ≤ R` (`R > 0`), and `r ≥ 2 R`:
`‖G_{γ - i k}(r ω_dir - y) - (e^{-(γ - i k) r} / (4 π r)) e^{(γ - i k) ⟨y, ω_dir⟩}‖ ≤
  (2 R + (γ + |k|) R²) e^{-γ (r - R)} / (4 π r²)`. -/
theorem norm_dampedGreen3D_sub_asymptotic_le (k : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {ω_dir y : R3} {R r : ℝ} (hω : ‖ω_dir‖ = 1) (hy : ‖y‖ ≤ R) (hR : 0 < R) (hr : 2 * R ≤ r) :
    ‖dampedGreen3D (dampedHelmholtzAlpha k γ) (r • ω_dir - y) -
        Complex.exp (-dampedHelmholtzAlpha k γ * (r : ℂ)) / ((4 * Real.pi * r : ℝ) : ℂ) *
          Complex.exp (dampedHelmholtzAlpha k γ * (⟪y, ω_dir⟫ : ℂ))‖ ≤
      (2 * R + (γ + |k|) * R ^ 2) * Real.exp (-γ * (r - R)) / (4 * Real.pi * r ^ 2) := by
  have hr_pos : 0 < r := by linarith
  have hhalf : r / 2 ≤ ‖r • ω_dir - y‖ := norm_smul_sub_ge_half hω hy hR hr
  have hnorm_pos : 0 < ‖r • ω_dir - y‖ := lt_of_lt_of_le (by linarith) hhalf
  set α : ℂ := dampedHelmholtzAlpha k γ
  set d : ℝ := ‖r • ω_dir - y‖
  set p : ℝ := r - ⟪y, ω_dir⟫
  obtain ⟨hdp_nn, hdp_le⟩ := norm_smul_sub_sub_linear_bounds hω hy hR hr
  have hpd : p ≤ d := sub_nonneg.mp hdp_nn
  have hrR_le_p : r - R ≤ p := by
    have habs : |⟪y, ω_dir⟫| ≤ R := inner_le_R_of_unit hω hy
    linarith only [(abs_le.mp habs).2]
  have hexp_comb :
      Complex.exp (-α * (r : ℂ)) / ((4 * Real.pi * r : ℝ) : ℂ) *
        Complex.exp (α * (⟪y, ω_dir⟫ : ℂ)) =
      Complex.exp (-α * (p : ℂ)) / ((4 * Real.pi * r : ℝ) : ℂ) := by
    rw [div_mul_eq_mul_div, ← Complex.exp_add]
    congr 2
    dsimp only [p]
    push_cast
    ring
  rw [hexp_comb, dampedGreen3D]
  have hsplit :
      Complex.exp (-α * (d : ℂ)) / ((4 * Real.pi * d : ℝ) : ℂ) -
        Complex.exp (-α * (p : ℂ)) / ((4 * Real.pi * r : ℝ) : ℂ) =
      ((4 * Real.pi : ℝ) : ℂ)⁻¹ *
        (Complex.exp (-α * (d : ℂ)) * (((d⁻¹ - r⁻¹ : ℝ) : ℂ)) +
          ((r⁻¹ : ℝ) : ℂ) *
            (Complex.exp (-α * (d : ℂ)) - Complex.exp (-α * (p : ℂ)))) := by
    have h4pi : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    push_cast
    field_simp [h4pi, hd_ne, hr_ne]
    ring
  rw [hsplit, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 4 * Real.pi)]
  have hexp_d : ‖Complex.exp (-α * (d : ℂ))‖ ≤ Real.exp (-γ * (r - R)) := by
    rw [Complex.norm_exp]
    have hre : (-α * (d : ℂ)).re = -γ * d := by
      dsimp only [α]
      rw [neg_mul, Complex.neg_re, Complex.mul_re, dampedHelmholtzAlpha_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, neg_mul]
    rw [hre]
    exact Real.exp_le_exp.mpr (by nlinarith only [hγ, hrR_le_p, hpd])
  have hexp_p : Real.exp (-γ * p) ≤ Real.exp (-γ * (r - R)) :=
    Real.exp_le_exp.mpr (by nlinarith only [hγ, hrR_le_p])
  have hterm1 :
      ‖Complex.exp (-α * (d : ℂ)) * (((d⁻¹ - r⁻¹ : ℝ) : ℂ))‖ ≤
        2 * R * Real.exp (-γ * (r - R)) / r ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hinv := abs_inv_norm_smul_sub_inv_le hω hy hR hr
    calc ‖Complex.exp (-α * (d : ℂ))‖ * |d⁻¹ - r⁻¹|
        ≤ Real.exp (-γ * (r - R)) * (2 * R / r ^ 2) :=
          mul_le_mul hexp_d hinv (abs_nonneg _) (Real.exp_pos _).le
      _ = 2 * R * Real.exp (-γ * (r - R)) / r ^ 2 := by ring
  have hterm2 :
      ‖((r⁻¹ : ℝ) : ℂ) * (Complex.exp (-α * (d : ℂ)) - Complex.exp (-α * (p : ℂ)))‖ ≤
        (γ + |k|) * R ^ 2 * Real.exp (-γ * (r - R)) / r ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos)]
    have hmvt := norm_exp_neg_alpha_sub_le k hγ hpd
    have hstep : (γ + |k|) * Real.exp (-γ * p) * (d - p) ≤
        (γ + |k|) * Real.exp (-γ * (r - R)) * (R ^ 2 / r) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hexp_p (by positivity)) hdp_le hdp_nn
        (by positivity)
    calc r⁻¹ * ‖Complex.exp (-α * (d : ℂ)) - Complex.exp (-α * (p : ℂ))‖
        ≤ r⁻¹ * ((γ + |k|) * Real.exp (-γ * (r - R)) * (R ^ 2 / r)) :=
          mul_le_mul_of_nonneg_left (hmvt.trans hstep) (inv_nonneg.mpr hr_pos.le)
      _ = (γ + |k|) * R ^ 2 * Real.exp (-γ * (r - R)) / r ^ 2 := by ring
  have htri := norm_add_le
    (Complex.exp (-α * (d : ℂ)) * (((d⁻¹ - r⁻¹ : ℝ) : ℂ)))
    (((r⁻¹ : ℝ) : ℂ) * (Complex.exp (-α * (d : ℂ)) - Complex.exp (-α * (p : ℂ))))
  calc (4 * Real.pi)⁻¹ *
        ‖Complex.exp (-α * (d : ℂ)) * (((d⁻¹ - r⁻¹ : ℝ) : ℂ)) +
          ((r⁻¹ : ℝ) : ℂ) * (Complex.exp (-α * (d : ℂ)) - Complex.exp (-α * (p : ℂ)))‖
      ≤ (4 * Real.pi)⁻¹ *
          (2 * R * Real.exp (-γ * (r - R)) / r ^ 2 +
            (γ + |k|) * R ^ 2 * Real.exp (-γ * (r - R)) / r ^ 2) :=
        mul_le_mul_of_nonneg_left (htri.trans (add_le_add hterm1 hterm2)) (by positivity)
    _ = (2 * R + (γ + |k|) * R ^ 2) * Real.exp (-γ * (r - R)) / (4 * Real.pi * r ^ 2) := by ring

/-- **Quantitative `O(e^{-γ (r - R)} / r²)` Damped Outgoing 3D Volume-Potential Far-Field Bound:**
for EVERY `k : ℝ`, `γ ≥ 0`, `ω : ℝ`, bounded measurable `X ⊆ closedBall 0 R`, `η`, `u`, unit
`ω_dir`, and `r ≥ 2 R`! -/
theorem norm_dampedHelmholtzVolumeRaw_sub_farField_le (k : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (ω : ℝ)
    {X : Set R3} {hX : MeasurableSet X} {R r : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (u : LInfR3 X)
    {ω_dir : R3} (hω : ‖ω_dir‖ = 1) (hr : 2 * R ≤ r) :
    ‖dampedHelmholtzVolumeRaw k γ ω η u (r • ω_dir) -
        Complex.exp (-dampedHelmholtzAlpha k γ * (r : ℂ)) / (r : ℂ) *
          dampedFarFieldAmplitude3D k γ ω η u ω_dir‖ ≤
      ω ^ 2 * (2 * R + (γ + |k|) * R ^ 2) * Real.exp (-γ * (r - R)) *
        Real.sqrt (volume X).toReal / (4 * Real.pi * r ^ 2) * ‖η‖ * ‖u‖ := by
  have hr_pos : 0 < r := by linarith
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  obtain ⟨hηu_int, hηu_bd⟩ := integrable_eta_mul_u_X hXfin η u
  set μX : Measure R3 := (volume : Measure R3).restrict X
  set α : ℂ := dampedHelmholtzAlpha k γ
  set c_r : ℂ := Complex.exp (-α * (r : ℂ)) / ((4 * Real.pi * r : ℝ) : ℂ)
  have hfar_eq :
      Complex.exp (-α * (r : ℂ)) / (r : ℂ) * dampedFarFieldAmplitude3D k γ ω η u ω_dir =
      ((ω ^ 2 : ℝ) : ℂ) *
        ∫ y in X, (c_r * Complex.exp (α * (⟪y, ω_dir⟫ : ℂ))) * ((η : L2R 3) y * u y) := by
    have hcoeff : Complex.exp (-α * (r : ℂ)) / (r : ℂ) * ((ω ^ 2 / (4 * Real.pi) : ℝ) : ℂ) =
        ((ω ^ 2 : ℝ) : ℂ) * c_r := by
      dsimp only [c_r]
      have h4pi : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      push_cast
      field_simp [h4pi, hr_ne]
    rw [dampedFarFieldAmplitude3D, ← mul_assoc, hcoeff, mul_assoc, ← integral_const_mul]
    congr 2; ext y; ring
  have hG_int : Integrable (fun y : R3 =>
      dampedGreen3D α (r • ω_dir - y) * ((η : L2R 3) y * u y)) μX := by
    refine (hηu_int.norm.const_mul (2 * Real.pi * r)⁻¹).mono'
      (((measurable_dampedGreen3D α).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hηu_int.1) ?_
    filter_upwards [ae_restrict_mem hX] with y hy
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
    have hhalf : r / 2 ≤ ‖r • ω_dir - y‖ := norm_smul_sub_ge_half hω hyR hR hr
    have hG_le : ‖dampedGreen3D α (r • ω_dir - y)‖ ≤ (2 * Real.pi * r)⁻¹ := by
      have h1 : ‖dampedGreen3D α (r • ω_dir - y)‖ ≤ ‖helmholtzGreen3D 0 (r • ω_dir - y)‖ := by
        simpa [α, dampedAbsorptionGreen3D_of_nonneg k hγ] using
          norm_dampedAbsorptionGreen3D_le_helmholtzGreen3D k γ (r • ω_dir - y)
      rw [norm_helmholtzGreen3D] at h1
      have hden : 2 * Real.pi * r ≤ 4 * Real.pi * ‖r • ω_dir - y‖ := by nlinarith [Real.pi_pos]
      exact h1.trans (inv_anti₀ (by positivity) hden)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hG_le (norm_nonneg _)
  have hfar_mble : Continuous (fun y : R3 => c_r * Complex.exp (α * (⟪y, ω_dir⟫ : ℂ))) :=
    continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const))))
  have hfar_int : Integrable (fun y : R3 =>
      (c_r * Complex.exp (α * (⟪y, ω_dir⟫ : ℂ))) * ((η : L2R 3) y * u y)) μX := by
    refine (hηu_int.norm.const_mul (‖c_r‖ * Real.exp (γ * R))).mono'
      (hfar_mble.aestronglyMeasurable.mul hηu_int.1) ?_
    filter_upwards [ae_restrict_mem hX] with y hy
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
    have habs : |⟪y, ω_dir⟫| ≤ R := inner_le_R_of_unit hω hyR
    have hexp_le : ‖Complex.exp (α * (⟪y, ω_dir⟫ : ℂ))‖ ≤ Real.exp (γ * R) := by
      rw [Complex.norm_exp]
      have hre : (α * (⟪y, ω_dir⟫ : ℂ)).re = γ * ⟪y, ω_dir⟫ := by
        dsimp only [α]
        rw [Complex.mul_re, dampedHelmholtzAlpha_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
      rw [hre]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp habs).2 hγ)
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg c_r)) (norm_nonneg _)
  have hsub_eq :
      dampedHelmholtzVolumeRaw k γ ω η u (r • ω_dir) -
        Complex.exp (-α * (r : ℂ)) / (r : ℂ) * dampedFarFieldAmplitude3D k γ ω η u ω_dir =
      ((ω ^ 2 : ℝ) : ℂ) * ∫ y in X,
        (dampedGreen3D α (r • ω_dir - y) - c_r * Complex.exp (α * (⟪y, ω_dir⟫ : ℂ))) *
          ((η : L2R 3) y * u y) := by
    rw [dampedHelmholtzVolumeRaw, hfar_eq, ← mul_sub, ← integral_sub hG_int hfar_int]
    congr 2; ext y; ring
  rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ω)]
  set C_r : ℝ :=
    (2 * R + (γ + |k|) * R ^ 2) * Real.exp (-γ * (r - R)) / (4 * Real.pi * r ^ 2)
  have hC_nn : 0 ≤ C_r := by dsimp only [C_r]; positivity
  have hdiff_int : Integrable (fun y : R3 =>
      (dampedGreen3D α (r • ω_dir - y) - c_r * Complex.exp (α * (⟪y, ω_dir⟫ : ℂ))) *
        ((η : L2R 3) y * u y)) μX := by
    have heq : (fun y : R3 =>
        (dampedGreen3D α (r • ω_dir - y) - c_r * Complex.exp (α * (⟪y, ω_dir⟫ : ℂ))) *
          ((η : L2R 3) y * u y)) =
        (fun y : R3 => dampedGreen3D α (r • ω_dir - y) * ((η : L2R 3) y * u y) -
          (c_r * Complex.exp (α * (⟪y, ω_dir⟫ : ℂ))) * ((η : L2R 3) y * u y)) := by
      ext y; ring
    rw [heq]
    exact hG_int.sub hfar_int
  have hpoint : (fun y : R3 =>
        ‖(dampedGreen3D α (r • ω_dir - y) - c_r * Complex.exp (α * (⟪y, ω_dir⟫ : ℂ))) *
          ((η : L2R 3) y * u y)‖) ≤ᵐ[μX]
      fun y : R3 => C_r * ‖(η : L2R 3) y * u y‖ := by
    filter_upwards [ae_restrict_mem hX] with y hy
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (norm_dampedGreen3D_sub_asymptotic_le k hγ hω hyR hR hr) (norm_nonneg _)
  have hint_le :
      ‖∫ y in X,
        (dampedGreen3D α (r • ω_dir - y) - c_r * Complex.exp (α * (⟪y, ω_dir⟫ : ℂ))) *
          ((η : L2R 3) y * u y)‖ ≤ C_r * (Real.sqrt (volume X).toReal * ‖η‖ * ‖u‖) := by
    calc ‖∫ y in X,
          (dampedGreen3D α (r • ω_dir - y) - c_r * Complex.exp (α * (⟪y, ω_dir⟫ : ℂ))) *
            ((η : L2R 3) y * u y)‖
        ≤ ∫ y in X,
            ‖(dampedGreen3D α (r • ω_dir - y) - c_r * Complex.exp (α * (⟪y, ω_dir⟫ : ℂ))) *
              ((η : L2R 3) y * u y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in X, C_r * ‖(η : L2R 3) y * u y‖ :=
            integral_mono_ae hdiff_int.norm (hηu_int.norm.const_mul C_r) hpoint
      _ = C_r * ∫ y in X, ‖(η : L2R 3) y * u y‖ := integral_const_mul C_r _
      _ ≤ C_r * (Real.sqrt (volume X).toReal * ‖η‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left hηu_bd hC_nn
  calc ω ^ 2 * ‖∫ y in X,
        (dampedGreen3D α (r • ω_dir - y) - c_r * Complex.exp (α * (⟪y, ω_dir⟫ : ℂ))) *
          ((η : L2R 3) y * u y)‖
      ≤ ω ^ 2 * (C_r * (Real.sqrt (volume X).toReal * ‖η‖ * ‖u‖)) :=
        mul_le_mul_of_nonneg_left hint_le (sq_nonneg ω)
    _ = ω ^ 2 * (2 * R + (γ + |k|) * R ^ 2) * Real.exp (-γ * (r - R)) *
          Real.sqrt (volume X).toReal / (4 * Real.pi * r ^ 2) * ‖η‖ * ‖u‖ := by
        dsimp only [C_r]; ring

/-- **EXACT COMPLEX-WAVENUMBER DAMPED LAPLACE–FOURIER FAR-FIELD LIMIT:**
for EVERY `k : ℝ`, `γ ≥ 0`, `ω : ℝ`, bounded measurable `X ⊆ closedBall 0 R`, `η`, `u`, and unit
observation direction `‖ω_dir‖ = 1`,
`lim_{r → ∞} r · exp((γ - i k) r) · u^s_{k,γ}(r ω_dir) = dampedFarFieldAmplitude3D k γ ω η u ω_dir`
(at quantitative `O(e^{γ R} / r)` rate)! -/
theorem tendsto_dampedFarFieldAmplitude3D (k : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (ω : ℝ)
    {X : Set R3} {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (u : LInfR3 X)
    {ω_dir : R3} (hω : ‖ω_dir‖ = 1) :
    Tendsto (fun r : ℝ =>
        (r : ℂ) * Complex.exp (dampedHelmholtzAlpha k γ * (r : ℂ)) *
          dampedHelmholtzVolumeRaw k γ ω η u (r • ω_dir))
      atTop (𝓝 (dampedFarFieldAmplitude3D k γ ω η u ω_dir)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set α : ℂ := dampedHelmholtzAlpha k γ
  set C : ℝ := ω ^ 2 * (2 * R + (γ + |k|) * R ^ 2) * Real.exp (γ * R) *
    Real.sqrt (volume X).toReal / (4 * Real.pi) * ‖η‖ * ‖u‖
  have hzero : Tendsto (fun r : ℝ => C / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero
  filter_upwards [Filter.eventually_ge_atTop (2 * R)] with r hr
  have hr_pos : 0 < r := by linarith
  have hfactor :
      (r : ℂ) * Complex.exp (α * (r : ℂ)) * dampedHelmholtzVolumeRaw k γ ω η u (r • ω_dir) -
        dampedFarFieldAmplitude3D k γ ω η u ω_dir =
      (r : ℂ) * Complex.exp (α * (r : ℂ)) *
        (dampedHelmholtzVolumeRaw k γ ω η u (r • ω_dir) -
          Complex.exp (-α * (r : ℂ)) / (r : ℂ) *
            dampedFarFieldAmplitude3D k γ ω η u ω_dir) := by
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hexp_inv : Complex.exp (α * (r : ℂ)) * Complex.exp (-α * (r : ℂ)) = 1 := by
      rw [← Complex.exp_add, show α * (r : ℂ) + -α * (r : ℂ) = 0 by ring, Complex.exp_zero]
    rw [mul_sub]
    congr 1
    calc dampedFarFieldAmplitude3D k γ ω η u ω_dir
        = 1 * dampedFarFieldAmplitude3D k γ ω η u ω_dir := (one_mul _).symm
      _ = ((r : ℂ) * (r : ℂ)⁻¹) *
            (Complex.exp (α * (r : ℂ)) * Complex.exp (-α * (r : ℂ))) *
            dampedFarFieldAmplitude3D k γ ω η u ω_dir := by
          rw [mul_inv_cancel₀ hr_ne, hexp_inv, mul_one]
      _ = (r : ℂ) * Complex.exp (α * (r : ℂ)) *
            (Complex.exp (-α * (r : ℂ)) / (r : ℂ) *
              dampedFarFieldAmplitude3D k γ ω η u ω_dir) := by
          rw [div_eq_mul_inv]; ring
  have hexp_norm : ‖Complex.exp (α * (r : ℂ))‖ = Real.exp (γ * r) := by
    rw [Complex.norm_exp]
    congr 1
    dsimp only [α]
    rw [Complex.mul_re, dampedHelmholtzAlpha_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  rw [hfactor, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
    hexp_norm]
  have hbd := norm_dampedHelmholtzVolumeRaw_sub_farField_le k hγ ω hR hXsub η u hω hr
  have hexp_cancel : Real.exp (γ * r) * Real.exp (-γ * (r - R)) = Real.exp (γ * R) := by
    rw [← Real.exp_add]
    congr 1; ring
  calc r * Real.exp (γ * r) *
        ‖dampedHelmholtzVolumeRaw k γ ω η u (r • ω_dir) -
          Complex.exp (-α * (r : ℂ)) / (r : ℂ) *
            dampedFarFieldAmplitude3D k γ ω η u ω_dir‖
      ≤ r * Real.exp (γ * r) *
          (ω ^ 2 * (2 * R + (γ + |k|) * R ^ 2) * Real.exp (-γ * (r - R)) *
            Real.sqrt (volume X).toReal / (4 * Real.pi * r ^ 2) * ‖η‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = (Real.exp (γ * r) * Real.exp (-γ * (r - R))) *
          (ω ^ 2 * (2 * R + (γ + |k|) * R ^ 2) * Real.sqrt (volume X).toReal /
            (4 * Real.pi) * ‖η‖ * ‖u‖) / r := by
        field_simp [hr_pos.ne']
    _ = C / r := by rw [hexp_cancel]; dsimp only [C]; ring

/-- Quantitative `O(γ + ‖u_γ - u_0‖)` stability bound between damped and undamped 3D far-field
scattering amplitudes. -/
theorem norm_dampedFarFieldAmplitude3D_sub_farFieldAmplitude3D_le (k : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {X : Set R3} {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (u_γ u_0 : LInfR3 X) {ω_dir : R3} (hω : ‖ω_dir‖ = 1) :
    ‖dampedFarFieldAmplitude3D k γ k η u_γ ω_dir - farFieldAmplitude3D k η u_0 ω_dir‖ ≤
      k ^ 2 / (4 * Real.pi) * Real.sqrt (volume X).toReal * ‖η‖ * Real.exp (γ * R) *
        (‖u_γ - u_0‖ + γ * R * ‖u_0‖) := by
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  obtain ⟨hηu_γ_int, _⟩ := integrable_eta_mul_u_X hXfin η u_γ
  obtain ⟨hηu_0_int, hηu_0_bd⟩ := integrable_eta_mul_u_X hXfin η u_0
  obtain ⟨hηdu_int, hηdu_bd⟩ := integrable_eta_mul_u_X hXfin η (u_γ - u_0)
  set μX : Measure R3 := (volume : Measure R3).restrict X
  set α : ℂ := dampedHelmholtzAlpha k γ
  have hphase_γ_cont : Continuous (fun y : R3 => Complex.exp (α * (⟪y, ω_dir⟫ : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
  have hphase_0_cont :
      Continuous (fun y : R3 => Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω_dir⟫ : ℂ)))) :=
    Complex.continuous_exp.comp ((continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))).neg)
  have hexp_γ_le : ∀ y ∈ X, ‖Complex.exp (α * (⟪y, ω_dir⟫ : ℂ))‖ ≤ Real.exp (γ * R) := fun y hy =>
    by
      have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
      have habs : |⟪y, ω_dir⟫| ≤ R := inner_le_R_of_unit hω hyR
      rw [Complex.norm_exp]
      have hre : (α * (⟪y, ω_dir⟫ : ℂ)).re = γ * ⟪y, ω_dir⟫ := by
        dsimp only [α]
        rw [Complex.mul_re, dampedHelmholtzAlpha_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
      rw [hre]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp habs).2 hγ)
  have hexp_diff_le : ∀ y ∈ X,
      ‖Complex.exp (α * (⟪y, ω_dir⟫ : ℂ)) -
          Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω_dir⟫ : ℂ)))‖ ≤
        Real.exp (γ * R) * (γ * R) := fun y hy => by
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
    have habs : |⟪y, ω_dir⟫| ≤ R := inner_le_R_of_unit hω hyR
    have hsplit : Complex.exp (α * (⟪y, ω_dir⟫ : ℂ)) -
          Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω_dir⟫ : ℂ))) =
        Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω_dir⟫ : ℂ))) *
          (((Real.exp (γ * ⟪y, ω_dir⟫) - 1 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, mul_sub, mul_one, Complex.ofReal_exp,
        ← Complex.exp_add]
      congr 2
      dsimp only [α]; unfold dampedHelmholtzAlpha; push_cast; ring
    rw [hsplit, norm_mul,
      show -(Complex.I * (k : ℂ) * (⟪y, ω_dir⟫ : ℂ)) =
        ((-(k * ⟪y, ω_dir⟫) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.exp)
      (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt)
      (fun t ht => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
        exact Real.exp_le_exp.mpr ht.2)
      (convex_Icc (-(γ * R)) (γ * R))
      (⟨by nlinarith only [hγ, hR], by nlinarith only [hγ, hR]⟩ :
        (0 : ℝ) ∈ Set.Icc (-(γ * R)) (γ * R))
      (⟨by nlinarith only [hγ, (abs_le.mp habs).1], by nlinarith only [hγ, (abs_le.mp habs).2]⟩ :
        γ * ⟪y, ω_dir⟫ ∈ Set.Icc (-(γ * R)) (γ * R))
    simp only [Real.exp_zero, sub_zero, Real.norm_eq_abs] at hlip
    have hmul_abs : |γ * ⟪y, ω_dir⟫| ≤ γ * R := by
      rw [abs_mul, abs_of_nonneg hγ]
      exact mul_le_mul_of_nonneg_left habs hγ
    exact hlip.trans (mul_le_mul_of_nonneg_left hmul_abs (Real.exp_pos _).le)
  have hint1 : Integrable (fun y : R3 =>
      Complex.exp (α * (⟪y, ω_dir⟫ : ℂ)) * ((η : L2R 3) y * u_γ y)) μX := by
    refine (hηu_γ_int.norm.const_mul (Real.exp (γ * R))).mono'
      (hphase_γ_cont.aestronglyMeasurable.mul hηu_γ_int.1) ?_
    filter_upwards [ae_restrict_mem hX] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hexp_γ_le y hy) (norm_nonneg _)
  have hint2 : Integrable (fun y : R3 =>
      Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω_dir⟫ : ℂ))) * ((η : L2R 3) y * u_0 y)) μX := by
    refine hηu_0_int.norm.mono' (hphase_0_cont.aestronglyMeasurable.mul hηu_0_int.1)
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul,
      show -(Complex.I * (k : ℂ) * (⟪y, ω_dir⟫ : ℂ)) =
        ((-(k * ⟪y, ω_dir⟫) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  unfold dampedFarFieldAmplitude3D farFieldAmplitude3D
  rw [← mul_sub, ← integral_sub hint1 hint2, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ k ^ 2 / (4 * Real.pi))]
  have hpoint : (fun y : R3 =>
        ‖Complex.exp (α * (⟪y, ω_dir⟫ : ℂ)) * ((η : L2R 3) y * u_γ y) -
          Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω_dir⟫ : ℂ))) * ((η : L2R 3) y * u_0 y)‖)
      ≤ᵐ[μX] fun y : R3 =>
        Real.exp (γ * R) * ‖(η : L2R 3) y * (u_γ - u_0) y‖ +
          (Real.exp (γ * R) * (γ * R)) * ‖(η : L2R 3) y * u_0 y‖ := by
    filter_upwards [ae_restrict_mem hX, Lp.coeFn_sub u_γ u_0] with y hy hsub
    have hsplit :
        Complex.exp (α * (⟪y, ω_dir⟫ : ℂ)) * ((η : L2R 3) y * u_γ y) -
          Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω_dir⟫ : ℂ))) * ((η : L2R 3) y * u_0 y) =
        Complex.exp (α * (⟪y, ω_dir⟫ : ℂ)) * ((η : L2R 3) y * (u_γ - u_0) y) +
          (Complex.exp (α * (⟪y, ω_dir⟫ : ℂ)) -
            Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω_dir⟫ : ℂ)))) *
            ((η : L2R 3) y * u_0 y) := by
      rw [hsub, Pi.sub_apply]; ring
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_right (hexp_γ_le y hy)
      (norm_nonneg ((η : L2R 3) y * (u_γ - u_0) y))
    have h2 := mul_le_mul_of_nonneg_right (hexp_diff_le y hy)
      (norm_nonneg ((η : L2R 3) y * u_0 y))
    calc ‖Complex.exp (α * (⟪y, ω_dir⟫ : ℂ)) * ((η : L2R 3) y * (u_γ - u_0) y) +
            (Complex.exp (α * (⟪y, ω_dir⟫ : ℂ)) -
              Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω_dir⟫ : ℂ)))) *
              ((η : L2R 3) y * u_0 y)‖
        ≤ ‖Complex.exp (α * (⟪y, ω_dir⟫ : ℂ)) * ((η : L2R 3) y * (u_γ - u_0) y)‖ +
          ‖(Complex.exp (α * (⟪y, ω_dir⟫ : ℂ)) -
            Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω_dir⟫ : ℂ)))) *
            ((η : L2R 3) y * u_0 y)‖ := norm_add_le _ _
      _ = ‖Complex.exp (α * (⟪y, ω_dir⟫ : ℂ))‖ * ‖(η : L2R 3) y * (u_γ - u_0) y‖ +
          ‖Complex.exp (α * (⟪y, ω_dir⟫ : ℂ)) -
            Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω_dir⟫ : ℂ)))‖ *
            ‖(η : L2R 3) y * u_0 y‖ := by
          rw [norm_mul (Complex.exp (α * (⟪y, ω_dir⟫ : ℂ))),
            norm_mul (Complex.exp (α * (⟪y, ω_dir⟫ : ℂ)) -
              Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω_dir⟫ : ℂ))))]
      _ ≤ _ := add_le_add h1 h2
  have hint_le :
      ‖∫ y in X, (Complex.exp (α * (⟪y, ω_dir⟫ : ℂ)) * ((η : L2R 3) y * u_γ y) -
          Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω_dir⟫ : ℂ))) * ((η : L2R 3) y * u_0 y))‖ ≤
        Real.sqrt (volume X).toReal * ‖η‖ * Real.exp (γ * R) *
          (‖u_γ - u_0‖ + γ * R * ‖u_0‖) := by
    calc ‖∫ y in X, (Complex.exp (α * (⟪y, ω_dir⟫ : ℂ)) * ((η : L2R 3) y * u_γ y) -
            Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω_dir⟫ : ℂ))) * ((η : L2R 3) y * u_0 y))‖
        ≤ ∫ y in X, ‖Complex.exp (α * (⟪y, ω_dir⟫ : ℂ)) * ((η : L2R 3) y * u_γ y) -
            Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω_dir⟫ : ℂ))) * ((η : L2R 3) y * u_0 y)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y in X, (Real.exp (γ * R) * ‖(η : L2R 3) y * (u_γ - u_0) y‖ +
            (Real.exp (γ * R) * (γ * R)) * ‖(η : L2R 3) y * u_0 y‖) :=
          integral_mono_ae (hint1.sub hint2).norm
            ((hηdu_int.norm.const_mul _).add (hηu_0_int.norm.const_mul _)) hpoint
      _ = Real.exp (γ * R) * (∫ y in X, ‖(η : L2R 3) y * (u_γ - u_0) y‖) +
            (Real.exp (γ * R) * (γ * R)) * (∫ y in X, ‖(η : L2R 3) y * u_0 y‖) := by
          rw [integral_add (hηdu_int.norm.const_mul _) (hηu_0_int.norm.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ Real.exp (γ * R) * (Real.sqrt (volume X).toReal * ‖η‖ * ‖u_γ - u_0‖) +
            (Real.exp (γ * R) * (γ * R)) * (Real.sqrt (volume X).toReal * ‖η‖ * ‖u_0‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hηdu_bd (Real.exp_pos _).le)
            (mul_le_mul_of_nonneg_left hηu_0_bd (by positivity))
      _ = Real.sqrt (volume X).toReal * ‖η‖ * Real.exp (γ * R) *
            (‖u_γ - u_0‖ + γ * R * ‖u_0‖) := by ring
  calc k ^ 2 / (4 * Real.pi) *
        ‖∫ y in X, (Complex.exp (α * (⟪y, ω_dir⟫ : ℂ)) * ((η : L2R 3) y * u_γ y) -
          Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω_dir⟫ : ℂ))) * ((η : L2R 3) y * u_0 y))‖
      ≤ k ^ 2 / (4 * Real.pi) *
          (Real.sqrt (volume X).toReal * ‖η‖ * Real.exp (γ * R) *
            (‖u_γ - u_0‖ + γ * R * ‖u_0‖)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = k ^ 2 / (4 * Real.pi) * Real.sqrt (volume X).toReal * ‖η‖ * Real.exp (γ * R) *
          (‖u_γ - u_0‖ + γ * R * ‖u_0‖) := by ring

/-- **EXACT `O(γ)` LIMITING ABSORPTION CONVERGENCE OF 3D FAR-FIELD AMPLITUDES BEYOND BORN:**
for EVERY arbitrarily strong non-resonant undamped 3D contrast `η_star` (**ZERO Born smallness!**)
and EVERY unit observation direction `‖ω_dir‖ = 1`:
`dampedFarFieldAmplitude3D k γ k η_star (resolventTotalField (S γ) η_star) ω_dir →
  farFieldAmplitude3D k η_star (resolventTotalField (S 0) η_star) ω_dir` as `γ → 0⁺`! -/
theorem tendsto_limiting_absorption_farFieldAmplitude3D {ι : Type*} [Fintype ι]
    (k : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η_star : SupportedL2 X hX}
    (hunit : IsUnit (1 - (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0).G η_star))
    {ω_dir : R3} (hω : ‖ω_dir‖ = 1) :
    let S := dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub
    Tendsto (fun γ : ℝ =>
        dampedFarFieldAmplitude3D k γ k η_star (resolventTotalField (S γ) η_star) ω_dir)
      (𝓝[≥] 0)
      (𝓝 (farFieldAmplitude3D k η_star (resolventTotalField (S 0) η_star) ω_dir)) := by
  intro S
  let R₀ := lsResolvent (S 0) η_star
  let C_L := k ^ 2 * Real.sqrt (R ^ 3 / (12 * Real.pi))
  have hCL_nn : 0 ≤ C_L := by dsimp only [C_L]; positivity
  let D : ℝ := ‖R₀‖ * C_L * ‖η_star‖ + 1
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  let γ₀ : ℝ := min 1 (2 * D)⁻¹
  have hγ0_pos : 0 < γ₀ := lt_min one_pos (by positivity)
  let C_A : ℝ :=
    k ^ 2 / (4 * Real.pi) * Real.sqrt (volume X).toReal * ‖η_star‖ * Real.exp R *
      (2 * ‖R₀‖ ^ 2 * C_L * ‖η_star‖ + R * ‖resolventTotalField (S 0) η_star‖)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun γ : ℝ => C_A * γ) (𝓝[≥] 0) (𝓝 0) := by
    have hid : Tendsto (fun γ : ℝ => γ) (𝓝[≥] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [mul_zero] using hid.const_mul C_A
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  have hmem : ∀ᶠ γ : ℝ in 𝓝[≥] 0, γ ∈ Set.Icc (0 : ℝ) γ₀ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hγ0_pos)] with γ h1 h2
    exact ⟨h1, h2.le⟩
  filter_upwards [hmem] with γ hγ
  have hγ_le1 : γ ≤ 1 := hγ.2.trans (min_le_left _ _)
  have hγ_leD : γ ≤ (2 * D)⁻¹ := hγ.2.trans (min_le_right _ _)
  have hsmall : ‖R₀‖ * (C_L * γ * ‖η_star‖) ≤ 1 / 2 := by
    have h1 : ‖R₀‖ * (C_L * γ * ‖η_star‖) = (‖R₀‖ * C_L * ‖η_star‖) * γ := by ring
    rw [h1]
    calc (‖R₀‖ * C_L * ‖η_star‖) * γ
        ≤ D * (2 * D)⁻¹ := mul_le_mul (by dsimp only [D]; linarith) hγ_leD hγ.1 hD_pos.le
      _ = 1 / 2 := by field_simp [hD_pos.ne']
  have hu_bd := (limiting_absorption_beyondBorn_wavefield_and_forwardMap k θ hX Y hY hR hXsub
    hunit hγ.1 hsmall).2.2.2.1
  have hfar := norm_dampedFarFieldAmplitude3D_sub_farFieldAmplitude3D_le k hγ.1 hR hXsub η_star
    (resolventTotalField (S γ) η_star) (resolventTotalField (S 0) η_star) hω
  have hexp_le : Real.exp (γ * R) ≤ Real.exp R :=
    Real.exp_le_exp.mpr (by nlinarith only [hγ_le1, hR])
  have hinner :
      ‖resolventTotalField (S γ) η_star - resolventTotalField (S 0) η_star‖ +
        γ * R * ‖resolventTotalField (S 0) η_star‖ ≤
      (2 * ‖R₀‖ ^ 2 * C_L * ‖η_star‖ + R * ‖resolventTotalField (S 0) η_star‖) * γ := by
    linarith only [hu_bd]
  calc ‖dampedFarFieldAmplitude3D k γ k η_star (resolventTotalField (S γ) η_star) ω_dir -
          farFieldAmplitude3D k η_star (resolventTotalField (S 0) η_star) ω_dir‖
      ≤ k ^ 2 / (4 * Real.pi) * Real.sqrt (volume X).toReal * ‖η_star‖ * Real.exp (γ * R) *
          (‖resolventTotalField (S γ) η_star - resolventTotalField (S 0) η_star‖ +
            γ * R * ‖resolventTotalField (S 0) η_star‖) := hfar
    _ ≤ k ^ 2 / (4 * Real.pi) * Real.sqrt (volume X).toReal * ‖η_star‖ * Real.exp R *
          ((2 * ‖R₀‖ ^ 2 * C_L * ‖η_star‖ + R * ‖resolventTotalField (S 0) η_star‖) * γ) := by
        have hfac : k ^ 2 / (4 * Real.pi) * Real.sqrt (volume X).toReal * ‖η_star‖ *
              Real.exp (γ * R) ≤
            k ^ 2 / (4 * Real.pi) * Real.sqrt (volume X).toReal * ‖η_star‖ * Real.exp R :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
        have hnn_in : 0 ≤ ‖resolventTotalField (S γ) η_star - resolventTotalField (S 0) η_star‖ +
            γ * R * ‖resolventTotalField (S 0) η_star‖ :=
          add_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg hγ.1 hR.le) (norm_nonneg _))
        exact mul_le_mul hfac hinner hnn_in (by positivity)
    _ = C_A * γ := by dsimp only [C_A]; ring

end DampedFarFieldAsymptotics

/-!
## Section 4: Damping-Annealing Continuation (`γ(t) = (1 - t) γ_max`, `γ : γ_max → 0`) into Literal
Undamped Physical 3D Helmholtz + 100% Spatial-Point-Sensor-Array-In → Finite-Dim `V_{K(t_stop)}`-Out
Solver
-/

section DampingAnnealingContinuation

/-- **100% Oracle-Free, 100% Spatial-Point-Sensor-Array-In → 100% Finite-Dim `V_{K(t_stop)}`-Out
Damping-Annealing Continuation Certificate (`γ : γ_max → 0`) into Undamped 3D Helmholtz:**
starts from ANY initial estimate `η_init` within `r_path / 12` of `η_*` at damping `γ = γ_max`
(`t = 0`), marches through `M` finite-dimensional Galerkin–Neumann damping-annealing stages with
ZERO error accumulation and ZERO `Ring.inverse` in updates, and halts at observable Morozov scale
`t_stop ≤ t₀` delivering `recon_stage M ∈ V_{K(t_stop)}` for literal undamped physical 3D Helmholtz
(`γ = 0`) at optimal linear accuracy `≤ 8 κ_path (1 + 10 κ_path M_path) δ_gn`! -/
def DampingAnnealingSpatialArrayOracleFreeCert3D {ι : Type*} [Fintype ι]
    (k : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R L : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hL : 0 < L)
    (γ_max : ℝ) (η : LInfR3 X) : Prop :=
  let η_star := lInfToSupportedL2ND hX hR hXsub η
  let S_A := dampingAnnealingSystem3D k θ hX Y hY hR hXsub γ_max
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
      ∀ (g_seq : ℕ → R3 → ℂ) (y_seq : ℕ → ι → (Fin 3 → Fin N_s) → ℂ),
        (∀ j : ℕ, j ≤ M →
          let u_j := resolventTotalField (S_seq j) η_star
          Continuous (g_seq j) ∧
          (∀ x : R3, R < ‖x‖ → g_seq j x = 0) ∧
          (g_seq j =ᵐ[volume] scatteredSourceFun k θ η_star u_j) ∧
          Summable (fun m : Fin 3 → ℤ =>
            ‖latticeFreqND L m‖ ^ (2 * β) *
              ‖((L ^ 3 : ℝ) : ℂ)⁻¹ *
                𝓕 (scatteredSourceFun k θ η_star u_j) (latticeFreqND L m)‖ ^ 2) ∧
          L ^ 3 * ∑' m : Fin 3 → ℤ,
            ‖latticeFreqND L m‖ ^ (2 * β) *
              ‖((L ^ 3 : ℝ) : ℂ)⁻¹ *
                𝓕 (scatteredSourceFun k θ η_star u_j) (latticeFreqND L m)‖ ^ 2 ≤ S_meas ^ 2 ∧
          (∀ v : ι, ∀ p : Fin 3 → Fin N_s,
            ‖y_seq j v p - g_seq j (spatialGridPointND L N_s p)‖ ≤ ε_x)) →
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

private theorem isUnit_one_sub_of_bilin_eq {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    {G₁ G₂ : E →L[ℂ] U →L[ℂ] U} {η₁ η₂ : E}
    (hG : G₁ = G₂) (hη : η₁ = η₂) (h : IsUnit (1 - G₂ η₂)) : IsUnit (1 - G₁ η₁) := by
  subst hG; subst hη; exact h

/-- **DAMPING-ANNEALING CONTINUATION (`γ : γ_max → 0`) INTO LITERAL UNDAMPED PHYSICAL 3D HELMHOLTZ
WITH 100% RAW SPATIAL-POINT-SENSOR-ARRAY MOROZOV RECOVERY:**
for EVERY wavenumber `k : ℝ`, unit illumination `‖θ‖ = 1`, `γ_max > 0`, bounded measurable
`X ⊆ closedBall 0 R`, sensor box `2 * R < L`, multi-detector family `Y : ι → Set R3`, and EVERY
arbitrarily strong contrast `η : LInfR3 X` (**ZERO Born smallness!**) satisfying pathwise
non-resonance & distorted-Born left-invertibility along `γ(t) = (1 - t) * γ_max` (`t ∈ [0, 1]`):
1. At EVERY intermediate damping `t ∈ [0, 1)` (`γ(t) > 0`), certifies BOTH the literal whole-space
   distributional damped outgoing 3D Helmholtz PDE AND the exact complex-wavenumber Laplace–Fourier
   far-field limit `lim_{r → ∞} r e^{(γ(t) - i k) r} u^s(r ω) = dampedFarFieldAmplitude3D ...`;
2. At the undamped target `t = 1` (`γ = 0`), certifies the FULL literal
   `Helmholtz3DBeyondBornPhysicalWavefieldCert` (Lippmann–Schwinger equation + whole-space
   distributional undamped 3D Helmholtz PDE + classical exterior PDE + `O(r⁻²)` far-field +
   outgoing Sommerfeld radiation) AND exact `O(γ)` Limiting Absorption convergence of wavefields,
   forward maps, and far-field amplitudes as `γ → 0⁺`;
3. Delivers the complete `DampingAnnealingSpatialArrayOracleFreeCert3D` (100% raw spatial point-
   sensor DFT → 100% finite-dim `V_{K(t_stop)}` observable Morozov continuation with ZERO error
   accumulation across all `M` damping stages)! -/
theorem dampingAnnealing_spatialArray_oracleFree_to_undamped_helmholtz3D {ι : Type*} [Fintype ι]
    (k : ℝ) {θ : R3} (hθ : ‖θ‖ = 1) {γ_max R L : ℝ} (hγ_max : 0 < γ_max)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L) (η : LInfR3 X)
    (hgood :
      let η_star := lInfToSupportedL2ND hX hR hXsub η
      let S_A := dampingAnnealingSystem3D k θ hX Y hY hR hXsub γ_max
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        IsUnit (1 - (S_A t).G η_star) ∧
          ∃ K_t : (ι → L2R 3) →L[ℂ] SupportedL2 X hX,
            ∀ x : SupportedL2 X hX, K_t (distortedBornDeriv (S_A t) η_star x) = x) :
    let η_star := lInfToSupportedL2ND hX hR hXsub η
    let S := dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub
    let S_A := dampingAnnealingSystem3D k θ hX Y hY hR hXsub γ_max
    (∀ t ∈ Set.Ico (0 : ℝ) 1,
      let γ_t := (1 - t) * γ_max
      let u_t := resolventTotalField (S_A t) η_star
      (∀ φ : 𝓢(R3, ℂ),
        ∫ x : R3, dampedHelmholtzVolumeRaw k γ_t k η_star u_t x *
            (Δ φ x + ((k : ℂ) + Complex.I * (γ_t : ℂ)) ^ 2 * φ x) =
          -((k ^ 2 : ℝ) : ℂ) * ∫ y in X, ((η_star : L2R 3) y * u_t y) * φ y) ∧
      (∀ {ω_dir : R3}, ‖ω_dir‖ = 1 →
        Tendsto (fun r : ℝ =>
            (r : ℂ) * Complex.exp (dampedHelmholtzAlpha k γ_t * (r : ℂ)) *
              dampedHelmholtzVolumeRaw k γ_t k η_star u_t (r • ω_dir))
          atTop (𝓝 (dampedFarFieldAmplitude3D k γ_t k η_star u_t ω_dir)))) ∧
    Helmholtz3DBeyondBornPhysicalWavefieldCert (fun _ : ι => k) (fun _ : ι => θ)
      hX Y hY hR hXsub η_star ∧
    Tendsto (fun γ : ℝ => resolventTotalField (S γ) η_star) (𝓝[≥] 0)
      (𝓝 (resolventTotalField (S 0) η_star)) ∧
    Tendsto (fun γ : ℝ => resolventForwardMap (S γ) η_star) (𝓝[≥] 0)
      (𝓝 (resolventForwardMap (S 0) η_star)) ∧
    (∀ {ω_dir : R3}, ‖ω_dir‖ = 1 →
      Tendsto (fun γ : ℝ =>
          dampedFarFieldAmplitude3D k γ k η_star (resolventTotalField (S γ) η_star) ω_dir)
        (𝓝[≥] 0)
        (𝓝 (farFieldAmplitude3D k η_star (resolventTotalField (S 0) η_star) ω_dir))) ∧
    DampingAnnealingSpatialArrayOracleFreeCert3D k θ hX Y hY hR hXsub
      (by linarith only [hR, hRL] : 0 < L) γ_max η := by
  intro η_star S S_A
  have hL : 0 < L := by linarith only [hR, hRL]
  have hSA1 : S_A 1 = S 0 := by
    unfold S_A S dampingAnnealingSystem3D
    simp
  have hunit0 : IsUnit (1 - (S 0).G η_star) :=
    isUnit_one_sub_of_bilin_eq (congrArg LippmannSchwingerSystem.G hSA1.symm) rfl
      (hgood 1 ⟨zero_le_one, le_rfl⟩).1
  have hphys := (helmholtz3DBeyondBornPhysicalWavefieldCert_of_dampedAbsorption_zero
    k hθ hX Y hY hR hXsub hunit0).2.2
  obtain ⟨_, _, _, hlim_u, hlim_Φ⟩ :=
    tendsto_limiting_absorption_beyondBorn_3D k θ hX Y hY hR hXsub hunit0
  have hdamped_pde : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      let γ_t := (1 - t) * γ_max
      let u_t := resolventTotalField (S_A t) η_star
      (∀ φ : 𝓢(R3, ℂ),
        ∫ x : R3, dampedHelmholtzVolumeRaw k γ_t k η_star u_t x *
            (Δ φ x + ((k : ℂ) + Complex.I * (γ_t : ℂ)) ^ 2 * φ x) =
          -((k ^ 2 : ℝ) : ℂ) * ∫ y in X, ((η_star : L2R 3) y * u_t y) * φ y) ∧
      (∀ {ω_dir : R3}, ‖ω_dir‖ = 1 →
        Tendsto (fun r : ℝ =>
            (r : ℂ) * Complex.exp (dampedHelmholtzAlpha k γ_t * (r : ℂ)) *
              dampedHelmholtzVolumeRaw k γ_t k η_star u_t (r • ω_dir))
          atTop (𝓝 (dampedFarFieldAmplitude3D k γ_t k η_star u_t ω_dir))) := fun t ht => by
    have hγt_pos : 0 < (1 - t) * γ_max := mul_pos (sub_pos.mpr ht.2) hγ_max
    exact ⟨fun φ => dampedHelmholtz_volumeRaw_distributional k hγt_pos k hXsub η_star _ φ,
      fun hω => tendsto_dampedFarFieldAmplitude3D k hγt_pos.le k hR hXsub η_star _ hω⟩
  refine ⟨hdamped_pde, hphys, hlim_u, hlim_Φ,
    fun hω => tendsto_limiting_absorption_farFieldAmplitude3D k θ hX Y hY hR hXsub hunit0 hω, ?_⟩
  -- Heine–Borel damping-annealing Galerkin tube + 100% spatial-array Morozov continuation!
  obtain ⟨κ_path, M_path, r_path, M, K_param, hκ_pos, hM_nn, hr_pos, hM_ge1, _, htube⟩ :=
    exists_compact_multiFreq_galerkin_tube S_A (fun _ : ℝ => η_star)
      (continuousOnSystem_dampingAnnealingSystem3D k θ hX Y hY hR hXsub γ_max)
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
          (scatteredSourceOp k θ hX η_star (resolventTotalField (S_seq j) η_star)) := by
      unfold resolventForwardMap
      funext v
      exact multiDetectorMaskedMeasBilin_apply k θ hX Y hY η_star _ v
    rw [hfwd_j]
    exact (norm_spatialArrayLepskiiSensorSynthND_sub_maskedSource_3D_le k θ hX Y hY hR hXsub hRL η
      (resolventTotalField (S_seq j) η_star) hβ hSm hεs_pos hεs_le hNs hεs_bd (g_seq j) (y_seq j)
      hg_cont hg_supp hg_ae hs2_sum hs2_le hnoise_y).trans hδ_bd
  obtain ⟨ht_le, hall, hlin⟩ :=
    multiFreqMorozov_terminates_and_optimal S_A (fun _ : ℝ => η_star) hκ_pos hM_nn hr_pos hδ_gn
      hM_ge1 hN t_seq ht_mem hstep K_param htube P_tower
      (fun t => galerkinLatticeProjND_idem hX hL (adaptiveLatticeOrder t))
      (fun t => norm_galerkinLatticeProjND_le_one hX hL (adaptiveLatticeOrder t))
      hinit ϕ_seq (fun j _ hj => hϕ_noise j hj) hδ_small hεP0_nn hproj0 hbal ht0_iter
  refine ⟨ht_le, finrank_galerkinLatticeSubspaceND_le hX hL K_stop, fun j hj => ?_, hlin⟩
  obtain ⟨hPj, herr, hunit_j⟩ := hall j hj
  exact ⟨(galerkinLatticeSubspaceND hX hL K_stop).starProjection_eq_self_iff.mp hPj, herr, hunit_j⟩

/-- **ABSORBING DAMPING-ANNEALING CONTINUATION WITH AUTOMATIC ACCRETIVE NON-RESONANCE & EXACT
CLOSED-FORM MULTI-DETECTOR `K_γ` ON `(0, γ_max]`:**
for EVERY wavenumber `k > 0`, unit illumination `‖θ‖ = 1`, `γ_max > 0`, bounded measurable
`X ⊆ closedBall 0 R`, sensor box `2 * R < L`, multi-detector family `Y : ι → Set R3` with
`‖P_X P_{jointMask Y}‖ < 1` (e.g., `twoViewBlindMask k` via Pillar #6B FUP!), and EVERY absorbing
contrast `η = i σ` (`σ ≥ 0` a.e.) whose total wavefield is nonvanishing along `[0, 1]` and
non-resonant at the single undamped endpoint `γ = 0` (**ZERO non-resonance hypothesis on
`(0, γ_max]`, ZERO `K_γ` hypothesis anywhere on `[0, γ_max]`, ZERO Born smallness!**):
automatically discharges unconditional oscillatory Plancherel non-resonance at EVERY
`γ ∈ (0, γ_max]` and exact closed-form multi-detector distorted-Born left inverses `K_γ` across
ALL `γ ∈ [0, γ_max]` via spectral fusion, certifying damped PDE + complex-wavenumber far-field at
every `t ∈ [0, 1)`, literal undamped `Helmholtz3DBeyondBornPhysicalWavefieldCert` + `O(γ)` Limiting
Absorption at `γ = 0`, AND the complete raw spatial-point-sensor-array Morozov damping-annealing
solver! -/
theorem absorbing_dampingAnnealing_to_undamped_helmholtz3D {ι : Type*} [Fintype ι]
    {k γ_max R L : ℝ} (hk : 0 < k) {θ : R3} (hθ : ‖θ‖ = 1) (hγ_max : 0 < γ_max)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    (σ : LInfR3 X)
    (hσ_nn : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ (σ x).re ∧ (σ x).im = 0)
    (hunit0 :
      IsUnit (1 - (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0).G
        (lInfToSupportedL2ND hX hR hXsub (Complex.I • σ))))
    (hnonvan :
      let η_star := lInfToSupportedL2ND hX hR hXsub (Complex.I • σ)
      let S_A := dampingAnnealingSystem3D k θ hX Y hY hR hXsub γ_max
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ c₀ : ℝ, 0 < c₀ ∧
        ∀ᵐ x ∂((volume : Measure R3).restrict X),
          c₀ ≤ ‖resolventTotalField (S_A t) η_star x‖) :
    let η_abs := Complex.I • σ
    let η_star := lInfToSupportedL2ND hX hR hXsub η_abs
    let S := dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub
    let S_A := dampingAnnealingSystem3D k θ hX Y hY hR hXsub γ_max
    (∀ t ∈ Set.Ico (0 : ℝ) 1,
      let γ_t := (1 - t) * γ_max
      let u_t := resolventTotalField (S_A t) η_star
      IsUnit (1 - (S_A t).G η_star) ∧
      (∀ φ : 𝓢(R3, ℂ),
        ∫ x : R3, dampedHelmholtzVolumeRaw k γ_t k η_star u_t x *
            (Δ φ x + ((k : ℂ) + Complex.I * (γ_t : ℂ)) ^ 2 * φ x) =
          -((k ^ 2 : ℝ) : ℂ) * ∫ y in X, ((η_star : L2R 3) y * u_t y) * φ y) ∧
      (∀ {ω_dir : R3}, ‖ω_dir‖ = 1 →
        Tendsto (fun r : ℝ =>
            (r : ℂ) * Complex.exp (dampedHelmholtzAlpha k γ_t * (r : ℂ)) *
              dampedHelmholtzVolumeRaw k γ_t k η_star u_t (r • ω_dir))
          atTop (𝓝 (dampedFarFieldAmplitude3D k γ_t k η_star u_t ω_dir)))) ∧
    Helmholtz3DBeyondBornPhysicalWavefieldCert (fun _ : ι => k) (fun _ : ι => θ)
      hX Y hY hR hXsub η_star ∧
    Tendsto (fun γ : ℝ => resolventTotalField (S γ) η_star) (𝓝[≥] 0)
      (𝓝 (resolventTotalField (S 0) η_star)) ∧
    Tendsto (fun γ : ℝ => resolventForwardMap (S γ) η_star) (𝓝[≥] 0)
      (𝓝 (resolventForwardMap (S 0) η_star)) ∧
    (∀ {ω_dir : R3}, ‖ω_dir‖ = 1 →
      Tendsto (fun γ : ℝ =>
          dampedFarFieldAmplitude3D k γ k η_star (resolventTotalField (S γ) η_star) ω_dir)
        (𝓝[≥] 0)
        (𝓝 (farFieldAmplitude3D k η_star (resolventTotalField (S 0) η_star) ω_dir))) ∧
    DampingAnnealingSpatialArrayOracleFreeCert3D k θ hX Y hY hR hXsub
      (by linarith only [hR, hRL] : 0 < L) γ_max η_abs := by
  intro η_abs η_star S S_A
  have hmap : η_star = Complex.I • lInfToSupportedL2ND hX hR hXsub σ :=
    map_smul (lInfToSupportedL2ND hX hR hXsub) Complex.I σ
  have hSA1 : S_A 1 = S 0 := by unfold S_A S dampingAnnealingSystem3D; simp
  have hunit_all : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (1 - (S_A t).G η_star) := fun t ht => by
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · exact isUnit_one_sub_of_bilin_eq (congrArg LippmannSchwingerSystem.G hSA1) rfl hunit0
    · have hγt_pos : 0 < (1 - t) * γ_max := mul_pos (sub_pos.mpr ht_lt) hγ_max
      have hG_eq : (S_A t).G =
          (dampedHelmholtzFreqScaledSystem3D (k := k) hγt_pos θ hX (jointMask Y)
            (measurableSet_jointMask Y hY) hR hXsub k).G :=
        dampedAbsorptionVolumeBilin3D_pos_eq_dampedHelmholtz k hγt_pos hX hR hXsub k
      exact isUnit_one_sub_of_bilin_eq hG_eq hmap
        (isUnit_one_sub_G_dampedHelmholtz3D_of_absorbing hk hγt_pos θ hX (jointMask Y)
          (measurableSet_jointMask Y hY) hR hXsub k σ hσ_nn).1
  have hK_all : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ K_t : (ι → L2R 3) →L[ℂ] SupportedL2 X hX,
        ∀ x : SupportedL2 X hX, K_t (distortedBornDeriv (S_A t) η_star x) = x := fun t ht => by
    obtain ⟨c₀, hc₀, hnv⟩ := hnonvan t ht
    exact exists_distortedBorn_leftInv_dampedAbsorption3D_of_nonvanishing k ((1 - t) * γ_max)
      θ hX Y hY hR hXsub hT η_star (hunit_all t ht) hc₀ hnv
  obtain ⟨hdpde, hphys, hlim_u, hlim_Φ, hlim_far, hcert⟩ :=
    dampingAnnealing_spatialArray_oracleFree_to_undamped_helmholtz3D k hθ hγ_max hX Y hY hR
      hXsub hRL η_abs (fun t ht => ⟨hunit_all t ht, hK_all t ht⟩)
  exact ⟨fun t ht => ⟨hunit_all t ⟨ht.1, ht.2.le⟩, (hdpde t ht).1, (hdpde t ht).2⟩,
    hphys, hlim_u, hlim_Φ, hlim_far, hcert⟩

end DampingAnnealingContinuation

end MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND
