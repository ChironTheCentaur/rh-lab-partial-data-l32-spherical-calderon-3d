/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ZeroHypTwoPhaseUndampedWitness3D
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Exact Nonlinear 3D Scattering Reciprocity, Damped Plancherel Energy Dissipation,
Generalized 3D Optical Theorem & Non-Existence of Invisible Absorbing Scatterers (`Step 48`)

Track A Central Spine **Step 48**: proves the fundamental conservation laws, symmetries, and
extinction theorems of **nonlinear 3D Helmholtz diffraction tomography** arbitrarily far beyond
Born's convergence radius (**ZERO Born smallness!**) using complex-symmetric Fubini pairing,
Plancherel spectral decomposition, Mathlib's `HaarToSphere` spherical coarea theorem, elementary
`arctan` FTC approximate-identity asymptotics, and Step 43's `γ → 0⁺` Limiting Absorption
Principle!

## Main Results

1. **Exact Nonlinear 3D Scattering Reciprocity (`Section 1`):**
   - `integral_dampedAbsorptionVolumeRaw_symm`: proves exact complex bilinear symmetry
     `∫_X (G_{k,γ,ω} η u₁)(x) (η(x) u₂(x)) dx = ∫_X (G_{k,γ,ω} η u₂)(x) (η(x) u₁(x)) dx`
     for ALL `k, γ, ω : ℝ`, bounded measurable `X ⊆ closedBall 0 R`, `η`, `u₁, u₂` via Fubini and
     `G(x - y) = G(y - x)`.
   - `dampedAbsorption_planeWave_reciprocity` & **`farFieldAmplitude3D_reciprocity`**: for EVERY
     `k : ℝ`, `θ, ω : R3`, and EVERY arbitrarily strong non-resonant complex contrast `η`
     (**ZERO Born smallness! ZERO realness needed!**), proves the exact reciprocity law:
     $$A_\infty(\omega;\, \theta) = A_\infty(-\theta;\, -\omega).$$

2. **Exact Damped Plancherel Energy-Dissipation Identity (`Section 2`):**
   - `lorentzianEwaldKernel`: defines
     `L_{k,γ}(r) = 2 k γ / ((4 π² r² - k² + γ²)² + (2 k γ)²)`, matching
     `(dampedHelmholtzSymbol k γ ξ).im` identically.
   - **`dampedHelmholtz_energy_dissipation_identity`**: for EVERY `k > 0, γ > 0`, `θ : R3`, and
     EVERY Lippmann–Schwinger solution `u - G_{k,γ,k} η u = e^{i k ⟨·, θ⟩}` (arbitrary complex `η`,
     **ZERO Born smallness!**), proves via Plancherel:
     $$\operatorname{Im} A_\infty(k, \eta, u; \theta)
       = \frac{k^2}{4\pi} \int_X (\operatorname{Im} \eta(y))\,|u(y)|^2\,dy
         + \frac{k^4}{4\pi} \int_{\mathbb{R}^3} L_{k,\gamma}(\|\xi\|)
           |\widehat{1_X \eta u}(\xi)|^2\,d\xi.$$

3. **Spherical Coarea Formula & 1D Lorentzian Ewald-Sphere Approximate Identity (`Section 3`):**
   - `integral_R3_eq_spherical`: lifts `Measure.measurePreserving_homeomorphUnitSphereProd`
     to `∫_{ℝ³} F(ξ) dξ = ∫_{r > 0} r² (∫_{ω ∈ S²} F(r • ω) dσ(ω)) dr` with standard surface
     measure `(volume : Measure R3).toSphere` (`vol(S²) = 4 π`).
   - `integral_Ioc_lorentzianEwaldKernel_mul_r`, `tendsto_lorentzian_spherical_ewald_limit`, &
     `integral_lorentzianEwaldKernel_R3_le`: proves via exact `arctan` FTC that
     `(k⁴ / (4 π)) ∫_{ℝ³} L_{k,γ}(‖ξ‖) |𝓕 f(ξ)|² dξ → (k / (4 π)) ∫_{S²} |A_∞(ω)|² dσ(ω)` as
     `γ → 0⁺`, with a uniform `L¹(ℝ³)` bound on `L_{k,γ}` transferring `f_γ → f_0`!

4. **Exact Nonlinear 3D Generalized Optical Theorem, Lossless Optical Theorem & Non-Existence of
   Invisible Absorbing 3D Scatterers (`Section 4`):**
   - **`generalized_optical_theorem_3D`**: passing Step 2 through Step 3 + Step 43's `γ → 0⁺`
     Limiting Absorption Principle, proves for EVERY `k > 0`, `θ : R3`, and EVERY arbitrarily
     strong non-resonant complex contrast `η` (**ZERO Born smallness!**):
     $$\operatorname{Im} A_\infty(\theta;\, \theta)
       = \frac{k^2}{4\pi} \int_X (\operatorname{Im} \eta(y))\,|u_\theta(y)|^2\,dy
         + \frac{k}{4\pi} \int_{S^2} |A_\infty(\omega;\, \theta)|^2\,d\sigma(\omega).$$
   - **`optical_theorem_lossless_3D`**: for real-valued (`Im η = 0`) lossless scatterers,
     `Im A_∞(θ; θ) = (k / (4 π)) ∫_{S²} |A_∞(ω; θ)|² dσ(ω)`.
   - **`forward_extinction_controls_total_scattering_3D`**: for passive media (`Im η ≥ 0`),
     `Im A_∞(θ; θ) = 0 ⇒ ∀ ‖ω‖ = 1, A_∞(ω; θ) = 0` (the single forward imaginary part controls the
     ENTIRE scattering pattern on `S²`!).
   - **`no_invisible_absorbing_scatterer_3D`** &
     **`no_invisible_passive_absorbing_scatterer_of_ne_zero_3D`**: proves strictly
     **`0 < (farFieldAmplitude3D k η u_θ θ).im`** for EVERY strictly absorbing scatterer on
     positive-measure `X` AND for EVERY non-zero purely-absorbing/passive-quadrant scatterer —
     **NO INVISIBLE ABSORBING 3D SCATTERERS EXIST**, arbitrarily far beyond Born's radius!
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Complex Filter Topology Set FourierTransform Metric _root_.InnerProductSpace
  Laplacian
open scoped ENNReal NNReal ComplexConjugate Pointwise RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND
open MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND
open MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND
open MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND
open MathlibExt.Analysis.Scattering.DampedSommerfeldRadiation3DND
open MathlibExt.Analysis.Scattering.ZeroHypTwoPhaseUndampedWitness3D

namespace MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND

/-!
## Section 1: Exact Nonlinear 3D Scattering Reciprocity (`A_∞(ω; θ) = A_∞(-θ; -ω)`)
-/

section ScatteringReciprocity

theorem dampedAbsorptionGreen3D_sub_swap (k γ : ℝ) (x y : R3) :
    dampedAbsorptionGreen3D k γ (x - y) = dampedAbsorptionGreen3D k γ (y - x) := by
  unfold dampedAbsorptionGreen3D dampedGreen3D
  rw [norm_sub_rev]

private theorem integral_norm_dampedAbsorptionGreen3D_mul_le (k γ : ℝ) {X : Set R3}
    {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) {x : R3} (hx : x ∈ X) :
    ∫ y in X, ‖dampedAbsorptionGreen3D k γ (x - y) * ((η : L2R 3) y * u y)‖ ≤
      Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖ := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hG_mble : Measurable (fun y : R3 => dampedAbsorptionGreen3D k γ (x - y)) :=
    (measurable_dampedAbsorptionGreen3D k γ).comp (measurable_const.sub measurable_id)
  have hηu_mble : AEStronglyMeasurable (fun y : R3 => (η : L2R 3) y * u y) μX :=
    (Lp.aestronglyMeasurable (η : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u)
  have hprod_mble : AEStronglyMeasurable
      (fun y : R3 => dampedAbsorptionGreen3D k γ (x - y) * ((η : L2R 3) y * u y)) μX :=
    hG_mble.aestronglyMeasurable.mul hηu_mble
  have hG0_mble : Measurable (fun y : R3 => helmholtzGreen3D 0 (x - y)) :=
    (measurable_helmholtzGreen3D 0).comp (measurable_const.sub measurable_id)
  have hpt : ∀ y : R3,
      ‖dampedAbsorptionGreen3D k γ (x - y) * ((η : L2R 3) y * u y)‖ₑ ≤
        ‖helmholtzGreen3D 0 (x - y)‖ₑ * ‖(η : L2R 3) y * u y‖ₑ := fun y => by
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (norm_dampedAbsorptionGreen3D_le_helmholtzGreen3D k γ (x - y)) (norm_nonneg _)
  have hHolder : ∫⁻ y, ‖dampedAbsorptionGreen3D k γ (x - y) * ((η : L2R 3) y * u y)‖ₑ ∂μX ≤
      ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖) := by
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μX Real.HolderConjugate.two_two
      hG0_mble.eNorm.aemeasurable hηu_mble.eNorm
    have hG_sq : (∫⁻ y, ‖helmholtzGreen3D 0 (x - y)‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi))) := by
      have hr2 : (fun y : R3 => ‖helmholtzGreen3D 0 (x - y)‖ₑ ^ (2 : ℝ)) =
          fun y => ‖helmholtzGreen3D 0 (x - y)‖ₑ ^ (2 : ℕ) := funext fun y => ENNReal.rpow_two _
      rw [hr2]
      calc (∫⁻ y, ‖helmholtzGreen3D 0 (x - y)‖ₑ ^ (2 : ℕ) ∂μX) ^ (1 / 2 : ℝ)
          ≤ (ENNReal.ofReal (R / (2 * Real.pi))) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow
              (lintegral_eNorm_sq_helmholtzGreen3D_sub_le 0 hX hR hXsub hx) (by norm_num)
        _ = ENNReal.ofReal ((R / (2 * Real.pi)) ^ (1 / 2 : ℝ)) :=
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        _ = ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi))) := by rw [Real.sqrt_eq_rpow]
    have hηu_sq := lintegral_eNorm_sq_mul_le η u
    calc ∫⁻ y, ‖dampedAbsorptionGreen3D k γ (x - y) * ((η : L2R 3) y * u y)‖ₑ ∂μX
        ≤ ∫⁻ y, ‖helmholtzGreen3D 0 (x - y)‖ₑ * ‖(η : L2R 3) y * u y‖ₑ ∂μX := lintegral_mono hpt
      _ ≤ (∫⁻ y, ‖helmholtzGreen3D 0 (x - y)‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) *
            (∫⁻ y, ‖(η : L2R 3) y * u y‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) := h1
      _ ≤ ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi))) *
            (ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u‖) := mul_le_mul' hG_sq hηu_sq
      _ = ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖) := by
          rw [← ENNReal.ofReal_mul (norm_nonneg η), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
            mul_assoc]
  rw [integral_norm_eq_lintegral_eNorm hprod_mble]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hHolder).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- **Exact Complex Bilinear Symmetry of the 3D Helmholtz Volume Potential (`∀ k, γ, ω : ℝ`):**
`∫_X (G_{k,γ,ω} η u₁)(x) · (η(x) u₂(x)) dx = ∫_X (G_{k,γ,ω} η u₂)(x) · (η(x) u₁(x)) dx`
for EVERY bounded measurable 3D scatterer `X ⊆ closedBall 0 R`, `η`, and `u₁, u₂`! -/
theorem integral_dampedAbsorptionVolumeRaw_symm (k γ ω : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u₁ u₂ : LInfR3 X) :
    ∫ x in X, dampedAbsorptionVolumeRaw k γ ω η u₁ x * ((η : L2R 3) x * u₂ x) =
      ∫ x in X, dampedAbsorptionVolumeRaw k γ ω η u₂ x * ((η : L2R 3) x * u₁ x) := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have hρ₁_int : Integrable (fun y : R3 => (η : L2R 3) y * u₁ y) μX :=
    (integrable_eta_mul_u_X hXfin η u₁).1
  have hρ₂_int : Integrable (fun x : R3 => (η : L2R 3) x * u₂ x) μX :=
    (integrable_eta_mul_u_X hXfin η u₂).1
  let K : R3 × R3 → ℂ := fun p =>
    dampedAbsorptionGreen3D k γ (p.1 - p.2) *
      (((η : L2R 3) p.2 * u₁ p.2) * ((η : L2R 3) p.1 * u₂ p.1))
  have hK_meas : AEStronglyMeasurable K (μX.prod μX) := by
    have h1 : AEStronglyMeasurable (fun p : R3 × R3 => dampedAbsorptionGreen3D k γ (p.1 - p.2))
        (μX.prod μX) :=
      ((measurable_dampedAbsorptionGreen3D k γ).comp
        (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun p : R3 × R3 => (η : L2R 3) p.2 * u₁ p.2) (μX.prod μX) :=
      hρ₁_int.aestronglyMeasurable.comp_snd
    have h3 : AEStronglyMeasurable (fun p : R3 × R3 => (η : L2R 3) p.1 * u₂ p.1) (μX.prod μX) :=
      hρ₂_int.aestronglyMeasurable.comp_fst
    exact h1.mul (h2.mul h3)
  have hK_int : Integrable K (μX.prod μX) := by
    rw [integrable_prod_iff hK_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem hX] with x hx
      have h1 := ((integrable_dampedAbsorptionGreen3D_mul k γ hR hXsub η u₁ hx).1.mul_const
        ((η : L2R 3) x * u₂ x))
      refine h1.congr (Eventually.of_forall fun y => ?_)
      dsimp only [K]; ring
    · have hmeas_x : AEStronglyMeasurable (fun x : R3 => ∫ y, ‖K (x, y)‖ ∂μX) μX :=
        hK_meas.norm.integral_prod_right'
      refine (hρ₂_int.norm.const_mul (Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u₁‖)).mono'
        hmeas_x ?_
      filter_upwards [ae_restrict_mem hX] with x hx
      have hpull : ∫ y, ‖K (x, y)‖ ∂μX =
          (∫ y in X, ‖dampedAbsorptionGreen3D k γ (x - y) * ((η : L2R 3) y * u₁ y)‖) *
            ‖(η : L2R 3) x * u₂ x‖ := by
        rw [← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only [K]; simp only [norm_mul]; ring
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), hpull]
      exact mul_le_mul_of_nonneg_right
        (integral_norm_dampedAbsorptionGreen3D_mul_le k γ hR hXsub η u₁ hx) (norm_nonneg _)
  have hL : ∫ x in X, dampedAbsorptionVolumeRaw k γ ω η u₁ x * ((η : L2R 3) x * u₂ x) =
      ((ω ^ 2 : ℝ) : ℂ) * ∫ x, ∫ y, K (x, y) ∂μX ∂μX := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    unfold dampedAbsorptionVolumeRaw
    rw [mul_assoc, ← integral_mul_const]
    congr 2; ext y; dsimp only [K]; ring
  have hR_eq : ∫ x in X, dampedAbsorptionVolumeRaw k γ ω η u₂ x * ((η : L2R 3) x * u₁ x) =
      ((ω ^ 2 : ℝ) : ℂ) * ∫ y, ∫ x, K (x, y) ∂μX ∂μX := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    unfold dampedAbsorptionVolumeRaw
    rw [mul_assoc, ← integral_mul_const]
    congr 2; ext x; dsimp only [K]
    rw [dampedAbsorptionGreen3D_sub_swap k γ y x]; ring
  rw [hL, hR_eq, integral_integral_swap hK_int]

/-- **Damped & Undamped Plane-Wave Reciprocity Identity (`∀ k, γ, ω_s : ℝ`):**
for ANY two Lippmann–Schwinger solutions `u₁` (incident direction `θ`) and `u₂` (incident
direction `-ω`), proves
`∫_X e^{-i k ⟨y, ω⟩} η(y) u₁(y) dy = ∫_X e^{i k ⟨y, θ⟩} η(y) u₂(y) dy`! -/
theorem dampedAbsorption_planeWave_reciprocity (k γ ω_s : ℝ) (θ ω : R3) {X : Set R3}
    {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u₁ u₂ : LInfR3 X)
    (hu₁ : u₁ - dampedAbsorptionVolumeBilin3D k hX hR hXsub γ ω_s η u₁ = incidentPlaneWave k θ X)
    (hu₂ : u₂ - dampedAbsorptionVolumeBilin3D k hX hR hXsub γ ω_s η u₂ =
      incidentPlaneWave k (-ω) X) :
    ∫ y in X, Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * ((η : L2R 3) y * u₁ y) =
      ∫ y in X, Complex.exp (Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ)) * ((η : L2R 3) y * u₂ y) := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have hρ₁_int : Integrable (fun y : R3 => (η : L2R 3) y * u₁ y) μX :=
    (integrable_eta_mul_u_X hXfin η u₁).1
  have hρ₂_int : Integrable (fun y : R3 => (η : L2R 3) y * u₂ y) μX :=
    (integrable_eta_mul_u_X hXfin η u₂).1
  have hu_ae : ∀ (v : LInfR3 X), ∀ᵐ y ∂μX, ‖(v : R3 → ℂ) y‖ ≤ ‖v‖ := fun v => by
    have h := ae_le_eLpNormEssSup (f := (v : R3 → ℂ)) (μ := μX)
    filter_upwards [h] with y hy
    have hfin : eLpNormEssSup (v : R3 → ℂ) μX ≠ ⊤ := by
      have hm := (Lp.memLp v).eLpNorm_ne_top
      rwa [eLpNorm_exponent_top (Lp.aestronglyMeasurable v)] at hm
    have heq : ‖v‖ = (eLpNormEssSup (v : R3 → ℂ) μX).toReal := by
      rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable v)]
    rw [heq]
    have h2 := ENNReal.toReal_mono hfin hy
    rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h2
  have hint_prod : ∀ (v : LInfR3 X) (w : LInfR3 X),
      Integrable (fun y : R3 => v y * ((η : L2R 3) y * w y)) μX := fun v w => by
    have hρ := (integrable_eta_mul_u_X hXfin η w).1
    refine (hρ.norm.const_mul ‖v‖).mono'
      ((Lp.aestronglyMeasurable v).mul hρ.aestronglyMeasurable) ?_
    filter_upwards [hu_ae v] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  have hint_raw : ∀ (v w : LInfR3 X),
      Integrable (fun y : R3 => dampedAbsorptionVolumeRaw k γ ω_s η v y * ((η : L2R 3) y * w y))
        μX := fun v w => by
    have hρ := (integrable_eta_mul_u_X hXfin η w).1
    refine (hρ.norm.const_mul (ω_s ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖v‖)).mono'
      ((aestronglyMeasurable_dampedAbsorptionVolumeRaw k γ ω_s η v).mul
        hρ.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hX] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (dampedAbsorptionVolumeRaw_norm_le k γ ω_s hR hXsub η v hy) (norm_nonneg _)
  have hlhs :
      ∫ y in X, Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * ((η : L2R 3) y * u₁ y) =
      (∫ y in X, u₂ y * ((η : L2R 3) y * u₁ y)) -
        ∫ y in X, dampedAbsorptionVolumeRaw k γ ω_s η u₂ y * ((η : L2R 3) y * u₁ y) := by
    rw [← integral_sub (hint_prod u₂ u₁) (hint_raw u₂ u₁)]
    refine integral_congr_ae ?_
    have hsub := Lp.coeFn_sub u₂ (dampedAbsorptionVolumeBilin3D k hX hR hXsub γ ω_s η u₂)
    rw [hu₂] at hsub
    filter_upwards [incidentPlaneWave_coeFn k (-ω) X, hsub,
      dampedAbsorptionVolumeBilin3D_apply_coeFn k hX hR hXsub γ ω_s η u₂] with y hpw hls hraw
    have hexp : Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) = planeWaveFun k (-ω) y := by
      unfold planeWaveFun
      rw [inner_neg_right, Complex.ofReal_neg]; congr 1; ring
    rw [hexp, ← hpw, hls, Pi.sub_apply, hraw]; ring
  have hrhs :
      ∫ y in X, Complex.exp (Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ)) * ((η : L2R 3) y * u₂ y) =
      (∫ y in X, u₁ y * ((η : L2R 3) y * u₂ y)) -
        ∫ y in X, dampedAbsorptionVolumeRaw k γ ω_s η u₁ y * ((η : L2R 3) y * u₂ y) := by
    rw [← integral_sub (hint_prod u₁ u₂) (hint_raw u₁ u₂)]
    refine integral_congr_ae ?_
    have hsub := Lp.coeFn_sub u₁ (dampedAbsorptionVolumeBilin3D k hX hR hXsub γ ω_s η u₁)
    rw [hu₁] at hsub
    filter_upwards [incidentPlaneWave_coeFn k θ X, hsub,
      dampedAbsorptionVolumeBilin3D_apply_coeFn k hX hR hXsub γ ω_s η u₁] with y hpw hls hraw
    have hexp : Complex.exp (Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ)) = planeWaveFun k θ y := rfl
    rw [hexp, ← hpw, hls, Pi.sub_apply, hraw]; ring
  rw [hlhs, hrhs, integral_dampedAbsorptionVolumeRaw_symm k γ ω_s hR hXsub η u₂ u₁]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => by ring)

/-- **THEOREM 1 — EXACT NONLINEAR 3D HELMHOLTZ SCATTERING RECIPROCITY (`A_∞(ω; θ) = A_∞(-θ; -ω)`,
ZERO Born Smallness, Arbitrary Non-Resonant Complex Contrast `η`!):**
for EVERY wavenumber `k : ℝ`, directions `θ, ω : R3`, bounded measurable `X ⊆ closedBall 0 R`, and
EVERY non-resonant contrast `η : SupportedL2 X hX`, the exact nonlinear far-field amplitude obeys
`farFieldAmplitude3D k η u_θ ω = farFieldAmplitude3D k η u_{-ω} (-θ)`! -/
theorem farFieldAmplitude3D_reciprocity (k : ℝ) (θ ω : R3) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η)) :
    let R_op := Ring.inverse (1 - helmholtzVolumeBilin k hX hR hXsub η)
    farFieldAmplitude3D k η (R_op (incidentPlaneWave k θ X)) ω =
      farFieldAmplitude3D k η (R_op (incidentPlaneWave k (-ω) X)) (-θ) := by
  intro R_op
  have hG0 : dampedAbsorptionVolumeBilin3D k hX hR hXsub 0 k = helmholtzVolumeBilin k hX hR hXsub :=
    dampedAbsorptionVolumeBilin3D_zero_eq_helmholtz k hX hR hXsub
  have hmul : (1 - helmholtzVolumeBilin k hX hR hXsub η) * R_op = 1 :=
    Ring.mul_inverse_cancel _ hunit
  have hls : ∀ d : R3,
      R_op (incidentPlaneWave k d X) -
        dampedAbsorptionVolumeBilin3D k hX hR hXsub 0 k η (R_op (incidentPlaneWave k d X)) =
      incidentPlaneWave k d X := fun d => by
    rw [hG0]
    have h1 : (1 - helmholtzVolumeBilin k hX hR hXsub η) (R_op (incidentPlaneWave k d X)) =
        incidentPlaneWave k d X := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hmul]; rfl
    rw [sub_apply] at h1
    exact h1
  unfold farFieldAmplitude3D
  congr 1
  have hrec := dampedAbsorption_planeWave_reciprocity k 0 k θ ω hR hXsub η
    (R_op (incidentPlaneWave k θ X)) (R_op (incidentPlaneWave k (-ω) X)) (hls θ) (hls (-ω))
  rw [hrec]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [inner_neg_right, Complex.ofReal_neg]
  congr 2; ring

end ScatteringReciprocity

/-!
## Section 2: Exact Damped Plancherel Energy-Dissipation Identity (`∀ k > 0, ∀ γ > 0`)
-/

section DampedPlancherelEnergyIdentity

/-- Radial Lorentzian Ewald-sphere spectral kernel
`L_{k,γ}(r) = 2 k γ / ((4 π² r² - k² + γ²)² + (2 k γ)²)`, coinciding with
`(dampedHelmholtzSymbol k γ ξ).im` at `r = ‖ξ‖` and concentrating as a Cauchy/Poisson
approximate identity on the Ewald sphere `2 π r = k` as `γ → 0⁺`. -/
def lorentzianEwaldKernel (k γ r : ℝ) : ℝ :=
  2 * k * γ / ((4 * Real.pi ^ 2 * r ^ 2 - k ^ 2 + γ ^ 2) ^ 2 + (2 * k * γ) ^ 2)

theorem lorentzianEwaldKernel_pos {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ) (r : ℝ) :
    0 < lorentzianEwaldKernel k γ r := by
  unfold lorentzianEwaldKernel; positivity

theorem lorentzianEwaldKernel_nonneg {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ) (r : ℝ) :
    0 ≤ lorentzianEwaldKernel k γ r :=
  (lorentzianEwaldKernel_pos hk hγ r).le

theorem continuous_lorentzianEwaldKernel {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ) :
    Continuous (lorentzianEwaldKernel k γ) := by
  unfold lorentzianEwaldKernel
  refine continuous_const.div ?_ fun r => by positivity
  exact (((continuous_const.mul (continuous_pow 2)).sub continuous_const).add
    continuous_const).pow 2 |>.add continuous_const

theorem dampedHelmholtzSymbol_im_eq_lorentzian {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ) (ξ : R3) :
    (dampedHelmholtzSymbol k γ ξ).im = lorentzianEwaldKernel k γ ‖ξ‖ := by
  rw [dampedHelmholtzSymbol_eq_re_add_I_im hk hγ ξ, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  unfold lorentzianEwaldKernel; ring

private theorem integrable_scatteredSourceFun_zero {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (u : LInfR3 X) :
    Integrable (scatteredSourceFun 0 0 η u) volume ∧
      MemLp (scatteredSourceFun 0 0 η u) 2 volume := by
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have hρ := (integrable_eta_mul_u_X hXfin η u).1
  have heq : scatteredSourceFun 0 0 η u = X.indicator (fun y => (η : L2R 3) y * u y) := by
    ext y; unfold scatteredSourceFun planeWaveFun
    by_cases hy : y ∈ X <;> simp [hy]
  refine ⟨?_, ?_⟩
  · rw [heq, integrable_indicator_iff hX]; exact hρ
  · exact (Lp.memLp (scatteredSourceOp 0 0 hX η u)).ae_eq (scatteredSourceOp_coeFn 0 0 hX η u)

/-- **THEOREM 2 — EXACT DAMPED PLANCHEREL ENERGY-DISSIPATION IDENTITY (`∀ k > 0, ∀ γ > 0`,
ZERO Born Smallness, Arbitrary Complex Contrast `η`!):**
for EVERY `k > 0, γ > 0`, `θ : R3`, bounded measurable `X ⊆ closedBall 0 R`, EVERY `η`, and EVERY
Lippmann–Schwinger solution `u - G_{k,γ,k} η u = e^{i k ⟨·, θ⟩}`:
`(farFieldAmplitude3D k η u θ).im = (k² / (4 π)) (∫_X (η y).im * ‖u y‖² dy) +
  (k⁴ / (4 π)) (∫_{ℝ³} lorentzianEwaldKernel k γ ‖ξ‖ * ‖𝓕 (scatteredSourceFun 0 0 η u) ξ‖² dξ)`! -/
theorem dampedHelmholtz_energy_dissipation_identity {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ) (θ : R3)
    {X : Set R3} {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (u : LInfR3 X)
    (hu : u - dampedAbsorptionVolumeBilin3D k hX hR hXsub γ k η u = incidentPlaneWave k θ X) :
    let f_raw := scatteredSourceFun 0 0 η u
    Integrable (fun ξ : R3 => lorentzianEwaldKernel k γ ‖ξ‖ * ‖𝓕 f_raw ξ‖ ^ 2) volume ∧
      (farFieldAmplitude3D k η u θ).im =
        k ^ 2 / (4 * Real.pi) * (∫ y in X, ((η : L2R 3) y).im * ‖u y‖ ^ 2) +
          k ^ 4 / (4 * Real.pi) *
            (∫ ξ : R3, lorentzianEwaldKernel k γ ‖ξ‖ * ‖𝓕 f_raw ξ‖ ^ 2) := by
  intro f_raw
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have hρ_int : Integrable (fun y : R3 => (η : L2R 3) y * u y) μX :=
    (integrable_eta_mul_u_X hXfin η u).1
  obtain ⟨hf1, hf2⟩ := integrable_scatteredSourceFun_zero hXsub η u
  let g_raw : R3 → ℂ := fun x =>
    ∫ y : R3, dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) * f_raw y
  obtain ⟨_, hg2, hg_eq⟩ := dampedHelmholtzConv_memLp_and_eq_fourierOp hk hγ hf1 hf2
  let fL2 : L2R 3 := hf2.toLp f_raw
  let gL2 : L2R 3 := hg2.toLp g_raw
  have hgL2_eq : gL2 = dampedHelmholtzFourierOp3D hk hγ fL2 := hg_eq hg2
  -- Step 1: Plancherel identity for `inner ℂ gL2 fL2`
  have hplanch :
      Integrable (fun ξ : R3 => lorentzianEwaldKernel k γ ‖ξ‖ * ‖𝓕 f_raw ξ‖ ^ 2) volume ∧
      (inner ℂ gL2 fL2).im = -∫ ξ : R3, lorentzianEwaldKernel k γ ‖ξ‖ * ‖𝓕 f_raw ξ‖ ^ 2 := by
    have hinner_eq : inner ℂ gL2 fL2 =
        ∫ ξ : R3, inner ℂ ((𝓕 gL2 : L2R 3) ξ) ((𝓕 fL2 : L2R 3) ξ) := by
      rw [← Lp.inner_fourier_eq gL2 fL2, L2.inner_def]
    have hint_c : Integrable (fun ξ : R3 => inner ℂ ((𝓕 gL2 : L2R 3) ξ) ((𝓕 fL2 : L2R 3) ξ))
        volume := L2.integrable_inner _ _
    have hae_im :
        (fun ξ : R3 => (inner ℂ ((𝓕 gL2 : L2R 3) ξ) ((𝓕 fL2 : L2R 3) ξ)).im) =ᵐ[volume]
          fun ξ : R3 => -(lorentzianEwaldKernel k γ ‖ξ‖ * ‖𝓕 f_raw ξ‖ ^ 2) := by
      have hM_coe := mulBoundedL2Op_coeFn (dampedHelmholtzSymbol k γ)
        (continuous_dampedHelmholtzSymbol hγ).aestronglyMeasurable
        (by positivity : 0 ≤ (2 * k * γ)⁻¹)
        (Eventually.of_forall (norm_dampedHelmholtzSymbol_le hk hγ)) (𝓕 fL2)
      filter_upwards [(fourier_ae_eq_L2_Rd hf1 hf2).symm, hM_coe] with ξ hFf hM
      have hFg : (𝓕 gL2 : L2R 3) ξ = dampedHelmholtzSymbol k γ ξ * 𝓕 f_raw ξ := by
        rw [hgL2_eq, fourier_dampedHelmholtzFourierOp3D hk hγ fL2, hM, hFf]
      rw [hFg, hFf, RCLike.inner_apply, map_mul]
      have hprod : 𝓕 f_raw ξ * (starRingEnd ℂ (dampedHelmholtzSymbol k γ ξ) *
            starRingEnd ℂ (𝓕 f_raw ξ)) =
          starRingEnd ℂ (dampedHelmholtzSymbol k γ ξ) * (((‖𝓕 f_raw ξ‖ ^ 2 : ℝ) : ℂ)) := by
        have hcm : 𝓕 f_raw ξ * starRingEnd ℂ (𝓕 f_raw ξ) = (((‖𝓕 f_raw ξ‖ ^ 2 : ℝ) : ℂ)) := by
          rw [mul_comm, Complex.conj_mul']; push_cast; ring
        calc 𝓕 f_raw ξ * (starRingEnd ℂ (dampedHelmholtzSymbol k γ ξ) *
                starRingEnd ℂ (𝓕 f_raw ξ))
            = starRingEnd ℂ (dampedHelmholtzSymbol k γ ξ) *
                (𝓕 f_raw ξ * starRingEnd ℂ (𝓕 f_raw ξ)) := by ring
          _ = starRingEnd ℂ (dampedHelmholtzSymbol k γ ξ) *
                (((‖𝓕 f_raw ξ‖ ^ 2 : ℝ) : ℂ)) := by rw [hcm]
      rw [hprod, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add,
        Complex.conj_im, dampedHelmholtzSymbol_im_eq_lorentzian hk hγ ξ, neg_mul]
    have hint_neg : Integrable (fun ξ : R3 => -(lorentzianEwaldKernel k γ ‖ξ‖ * ‖𝓕 f_raw ξ‖ ^ 2))
        volume := (Complex.imCLM.integrable_comp hint_c).congr hae_im
    refine ⟨by simpa using hint_neg.neg, ?_⟩
    rw [hinner_eq, ← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM
      hint_c]
    change ∫ ξ : R3, (inner ℂ ((𝓕 gL2 : L2R 3) ξ) ((𝓕 fL2 : L2R 3) ξ)).im = _
    rw [integral_congr_ae hae_im, integral_neg]
  refine ⟨hplanch.1, ?_⟩
  -- Step 2: Real-space inner product `inner ℂ gL2 fL2 = ∫ y in X, conj (g_raw y) * (η y * u y)`
  have hg_raw_eq : ∀ x : R3, ((k ^ 2 : ℝ) : ℂ) * g_raw x = dampedAbsorptionVolumeRaw k γ k η u x :=
    fun x => by
      dsimp only [g_raw, f_raw]
      rw [dampedAbsorptionVolumeRaw_of_nonneg k hγ.le]
      unfold dampedHelmholtzVolumeRaw scatteredSourceFun planeWaveFun
      congr 1
      rw [← integral_indicator hX]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ X <;> simp [hy]
  have hinner_real : inner ℂ gL2 fL2 =
      ∫ y in X, starRingEnd ℂ (g_raw y) * ((η : L2R 3) y * u y) := by
    rw [L2.inner_def, ← integral_indicator hX]
    refine integral_congr_ae ?_
    filter_upwards [hg2.coeFn_toLp, hf2.coeFn_toLp] with y hg_y hf_y
    rw [RCLike.inner_apply, hg_y, hf_y]
    change f_raw y * starRingEnd ℂ (g_raw y) =
      X.indicator (fun y => starRingEnd ℂ (g_raw y) * ((η : L2R 3) y * u y)) y
    have hf_val : f_raw y = X.indicator (fun z => (η : L2R 3) z * u z) y := by
      dsimp only [f_raw]; unfold scatteredSourceFun planeWaveFun
      by_cases hy : y ∈ X <;> simp [hy]
    rw [hf_val]
    by_cases hy : y ∈ X <;> simp [hy, mul_comm]
  -- Step 3: Expand `∫ y in X, e^{-i k ⟨y, θ⟩} η(y) u(y) = ∫_X conj(u) η u - k² inner ℂ gL2 fL2`
  have hu_ae : ∀ᵐ y ∂μX, ‖(u : R3 → ℂ) y‖ ≤ ‖u‖ := by
    have h := ae_le_eLpNormEssSup (f := (u : R3 → ℂ)) (μ := μX)
    filter_upwards [h] with y hy
    have hfin : eLpNormEssSup (u : R3 → ℂ) μX ≠ ⊤ := by
      have hm := (Lp.memLp u).eLpNorm_ne_top
      rwa [eLpNorm_exponent_top (Lp.aestronglyMeasurable u)] at hm
    have heq : ‖u‖ = (eLpNormEssSup (u : R3 → ℂ) μX).toReal := by
      rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable u)]
    rw [heq]
    have h2 := ENNReal.toReal_mono hfin hy
    rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h2
  have hint_u : Integrable (fun y : R3 => starRingEnd ℂ (u y) * ((η : L2R 3) y * u y)) μX := by
    refine (hρ_int.norm.const_mul ‖u‖).mono'
      ((Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).mul
        hρ_int.aestronglyMeasurable) ?_
    filter_upwards [hu_ae] with y hy
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  have hint_g : Integrable (fun y : R3 =>
      starRingEnd ℂ (dampedAbsorptionVolumeRaw k γ k η u y) * ((η : L2R 3) y * u y)) μX := by
    refine (hρ_int.norm.const_mul (k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖)).mono'
      ((Complex.conjCLE.continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_dampedAbsorptionVolumeRaw k γ k η u)).mul
        hρ_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hX] with y hy
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right
      (dampedAbsorptionVolumeRaw_norm_le k γ k hR hXsub η u hy) (norm_nonneg _)
  have hsplit :
      ∫ y in X, Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ))) * ((η : L2R 3) y * u y) =
      (∫ y in X, starRingEnd ℂ (u y) * ((η : L2R 3) y * u y)) -
        ((k ^ 2 : ℝ) : ℂ) * inner ℂ gL2 fL2 := by
    have hterm2 : ((k ^ 2 : ℝ) : ℂ) * inner ℂ gL2 fL2 =
        ∫ y in X, starRingEnd ℂ (dampedAbsorptionVolumeRaw k γ k η u y) *
          ((η : L2R 3) y * u y) := by
      rw [hinner_real, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [← hg_raw_eq y, map_mul, Complex.conj_ofReal]; ring
    rw [hterm2, ← integral_sub hint_u hint_g]
    refine integral_congr_ae ?_
    have hsub := Lp.coeFn_sub u (dampedAbsorptionVolumeBilin3D k hX hR hXsub γ k η u)
    rw [hu] at hsub
    filter_upwards [incidentPlaneWave_coeFn k θ X, hsub,
      dampedAbsorptionVolumeBilin3D_apply_coeFn k hX hR hXsub γ k η u] with y hpw hls hraw
    have hexp : Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ))) =
        starRingEnd ℂ (planeWaveFun k θ y) := by
      unfold planeWaveFun
      rw [← Complex.exp_conj]
      congr 1
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [hexp, ← hpw, hls, Pi.sub_apply, hraw, map_sub]; ring
  have him_u : (∫ y in X, starRingEnd ℂ (u y) * ((η : L2R 3) y * u y)).im =
      ∫ y in X, ((η : L2R 3) y).im * ‖u y‖ ^ 2 := by
    rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint_u]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change (starRingEnd ℂ (u y) * ((η : L2R 3) y * u y)).im = _
    have hcm : starRingEnd ℂ (u y) * ((η : L2R 3) y * u y) =
        (η : L2R 3) y * (((‖u y‖ ^ 2 : ℝ) : ℂ)) := by
      have h1 : starRingEnd ℂ (u y) * u y = (((‖u y‖ ^ 2 : ℝ) : ℂ)) := by
        rw [Complex.conj_mul']; push_cast; ring
      calc starRingEnd ℂ (u y) * ((η : L2R 3) y * u y)
          = (η : L2R 3) y * (starRingEnd ℂ (u y) * u y) := by ring
        _ = (η : L2R 3) y * (((‖u y‖ ^ 2 : ℝ) : ℂ)) := by rw [h1]
    rw [hcm, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]
  unfold farFieldAmplitude3D
  rw [hsplit, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.sub_im, him_u, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, hplanch.2]
  ring

end DampedPlancherelEnergyIdentity

/-!
## Section 3: Spherical Coarea Formula & 1D Lorentzian Ewald-Sphere Approximate Identity (`γ → 0⁺`)
-/

section LorentzianEwaldLimit

/-- **3D Spherical-Coordinate Fubini Coarea Formula:**
for every `F ∈ L¹(ℝ³, ℝ)`,
`∫ ξ : R3, F ξ = ∫ r in Ioi (0 : ℝ), r² * ∫ ω : sphere 0 1, F (r • ω) ∂(volume.toSphere)`! -/
theorem integral_R3_eq_spherical {F : R3 → ℝ} (hF : Integrable F volume) :
    ∫ ξ : R3, F ξ =
      ∫ r in Set.Ioi (0 : ℝ), r ^ 2 *
        ∫ ω : Metric.sphere (0 : R3) 1, F (r • (ω : R3)) ∂((volume : Measure R3).toSphere) := by
  have hdim : Module.finrank ℝ R3 - 1 = 2 := by
    rw [finrank_euclideanSpace_fin]
  have hF_compl : Integrable (fun x : ({(0 : R3)}ᶜ : Set R3) => F x.1)
      ((volume : Measure R3).comap Subtype.val) := by
    change Integrable (F ∘ Subtype.val) ((volume : Measure R3).comap Subtype.val)
    rw [← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hF.integrableOn
  have hmp := (volume : Measure R3).measurePreserving_homeomorphUnitSphereProd
  let G : Metric.sphere (0 : R3) 1 × Set.Ioi (0 : ℝ) → ℝ := fun p => F (p.2.1 • p.1.1)
  have hcomp_eq : G ∘ homeomorphUnitSphereProd R3 = fun x : ({(0 : R3)}ᶜ : Set R3) => F x.1 := by
    ext x
    simp only [Function.comp_apply, G, homeomorphUnitSphereProd_apply_fst_coe,
      homeomorphUnitSphereProd_apply_snd_coe]
    have hx_ne : (x : R3) ≠ 0 := x.2
    have hnorm_ne : ‖(x : R3)‖ ≠ 0 := norm_ne_zero_iff.mpr hx_ne
    rw [smul_smul, mul_inv_cancel₀ hnorm_ne, one_smul]
  have hG_int : Integrable G
      ((volume : Measure R3).toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ R3 - 1))) := by
    rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _), hcomp_eq]
    exact hF_compl
  have hstep1 : ∫ ξ : R3, F ξ = ∫ x : ({(0 : R3)}ᶜ : Set R3), F x.1
      ∂((volume : Measure R3).comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
  have hstep2 : ∫ x : ({(0 : R3)}ᶜ : Set R3), F x.1 ∂((volume : Measure R3).comap Subtype.val) =
      ∫ p, G p ∂((volume : Measure R3).toSphere.prod
        (Measure.volumeIoiPow (Module.finrank ℝ R3 - 1))) := by
    rw [← hmp.integral_comp (Homeomorph.measurableEmbedding _) G]
    exact integral_congr_ae (Eventually.of_forall fun x => (congrFun hcomp_eq x).symm)
  rw [hstep1, hstep2, integral_prod_symm G hG_int, hdim]
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (measurable_subtype_coe.pow_const 2).real_toNNReal,
    integral_subtype_comap measurableSet_Ioi
      (fun r : ℝ => Real.toNNReal (r ^ 2) •
        ∫ ω : Metric.sphere (0 : R3) 1, F (r • (ω : R3)) ∂((volume : Measure R3).toSphere))]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg r), smul_eq_mul]

private theorem hasDerivAt_lorentzianAntideriv {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ) (r : ℝ) :
    HasDerivAt
      (fun t : ℝ => (8 * Real.pi ^ 2)⁻¹ *
        Real.arctan ((4 * Real.pi ^ 2 * t ^ 2 - k ^ 2 + γ ^ 2) / (2 * k * γ)))
      (lorentzianEwaldKernel k γ r * r) r := by
  have h2kγ : 2 * k * γ ≠ 0 := by positivity
  have h8pi : 8 * Real.pi ^ 2 ≠ 0 := by positivity
  have harg : HasDerivAt (fun t : ℝ => (4 * Real.pi ^ 2 * t ^ 2 - k ^ 2 + γ ^ 2) / (2 * k * γ))
      (8 * Real.pi ^ 2 * r / (2 * k * γ)) r := by
    have h1 : HasDerivAt (fun t : ℝ => 4 * Real.pi ^ 2 * t ^ 2) (8 * Real.pi ^ 2 * r) r := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
        simpa using hasDerivAt_pow 2 r
      have hmul' := hsq.const_mul (4 * Real.pi ^ 2)
      exact hmul'.congr_deriv (by ring)
    exact ((h1.sub_const (k ^ 2)).add_const (γ ^ 2)).div_const (2 * k * γ)
  have hatan : HasDerivAt
      (fun t : ℝ => Real.arctan ((4 * Real.pi ^ 2 * t ^ 2 - k ^ 2 + γ ^ 2) / (2 * k * γ)))
      (1 / (1 + ((4 * Real.pi ^ 2 * r ^ 2 - k ^ 2 + γ ^ 2) / (2 * k * γ)) ^ 2) *
        (8 * Real.pi ^ 2 * r / (2 * k * γ))) r :=
    (Real.hasDerivAt_arctan _).comp r harg
  refine (hatan.const_mul (8 * Real.pi ^ 2)⁻¹).congr_deriv ?_
  unfold lorentzianEwaldKernel
  have hden_ne : (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2 + γ ^ 2) ^ 2 + (2 * k * γ) ^ 2 ≠ 0 := by
    positivity
  field_simp [h2kγ, h8pi, hden_ne]; ring

private theorem integral_Ioc_lorentzianEwaldKernel_mul_r {k γ a b : ℝ} (hk : 0 < k) (hγ : 0 < γ)
    (hab : a ≤ b) :
    ∫ r in Set.Ioc a b, lorentzianEwaldKernel k γ r * r =
      (8 * Real.pi ^ 2)⁻¹ *
        (Real.arctan ((4 * Real.pi ^ 2 * b ^ 2 - k ^ 2 + γ ^ 2) / (2 * k * γ)) -
         Real.arctan ((4 * Real.pi ^ 2 * a ^ 2 - k ^ 2 + γ ^ 2) / (2 * k * γ))) := by
  rw [← intervalIntegral.integral_of_le hab]
  have hcont : Continuous (fun r : ℝ => lorentzianEwaldKernel k γ r * r) :=
    (continuous_lorentzianEwaldKernel hk hγ).mul continuous_id
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hasDerivAt_lorentzianAntideriv hk hγ r) (hcont.intervalIntegrable a b)]
  ring

private theorem integral_Ioi_inv_sq {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun r : ℝ => (r ^ 2)⁻¹) (Set.Ioi b) volume ∧
      ∫ r in Set.Ioi b, (r ^ 2)⁻¹ = b⁻¹ := by
  have hderiv : ∀ r ∈ Set.Ioi b, HasDerivAt (fun t : ℝ => -t⁻¹) (r ^ 2)⁻¹ r := fun r hr => by
    have hr_pos : 0 < r := lt_trans hb hr
    have h1 : HasDerivAt (fun t : ℝ => -t⁻¹) (- -(r ^ 2)⁻¹) r :=
      (hasDerivAt_inv hr_pos.ne').neg
    exact h1.congr_deriv (neg_neg _)
  have hcont : ContinuousWithinAt (fun t : ℝ => -t⁻¹) (Set.Ici b) b :=
    (continuousAt_inv₀ hb.ne').neg.continuousWithinAt
  have hlim : Tendsto (fun t : ℝ => -t⁻¹) atTop (𝓝 0) := by
    simpa only [neg_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  have hnonneg : ∀ r ∈ Set.Ioi b, (0 : ℝ) ≤ (r ^ 2)⁻¹ := fun r _ => by positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnonneg hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg hlim, zero_sub, neg_neg]

private theorem tail_bound_lorentzian {k γ b r : ℝ} (hk : 0 < k) (hγ : 0 < γ)
    (hb : k / (2 * Real.pi) < b) (hr : b < r) :
    let c := 4 * Real.pi ^ 2 - k ^ 2 / b ^ 2
    0 < c ∧ lorentzianEwaldKernel k γ r * r ^ 2 ≤ (2 * k * γ / c ^ 2) * (r ^ 2)⁻¹ := by
  have hb_pos : 0 < b := lt_trans (by positivity) hb
  have hr_pos : 0 < r := lt_trans hb_pos hr
  have hkb : k < 2 * Real.pi * b := by
    rw [mul_comm]; exact (div_lt_iff₀ (by positivity)).mp hb
  have hsq : k ^ 2 < 4 * Real.pi ^ 2 * b ^ 2 := by
    have h1 : k ^ 2 < (2 * Real.pi * b) ^ 2 := by nlinarith only [hk, hkb, Real.pi_pos, hb_pos]
    linarith only [h1]
  have hc_pos : 0 < 4 * Real.pi ^ 2 - k ^ 2 / b ^ 2 := by
    rw [sub_pos, div_lt_iff₀ (sq_pos_of_pos hb_pos)]
    exact hsq
  refine ⟨hc_pos, ?_⟩
  have hA_ge : (4 * Real.pi ^ 2 - k ^ 2 / b ^ 2) * r ^ 2 ≤
      4 * Real.pi ^ 2 * r ^ 2 - k ^ 2 + γ ^ 2 := by
    have hbr : k ^ 2 / r ^ 2 ≤ k ^ 2 / b ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg k) (sq_pos_of_pos hb_pos)
        (pow_le_pow_left₀ hb_pos.le hr.le 2)
    have hmul := mul_le_mul_of_nonneg_right hbr (sq_nonneg r)
    rw [div_mul_cancel₀ _ (sq_pos_of_pos hr_pos).ne'] at hmul
    have hsub : (4 * Real.pi ^ 2 - k ^ 2 / b ^ 2) * r ^ 2 =
        4 * Real.pi ^ 2 * r ^ 2 - (k ^ 2 / b ^ 2) * r ^ 2 := by ring
    nlinarith only [hmul, hsub, sq_nonneg γ]
  have hD_ge : ((4 * Real.pi ^ 2 - k ^ 2 / b ^ 2) * r ^ 2) ^ 2 ≤
      (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2 + γ ^ 2) ^ 2 + (2 * k * γ) ^ 2 := by
    have h1 : ((4 * Real.pi ^ 2 - k ^ 2 / b ^ 2) * r ^ 2) ^ 2 ≤
        (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2 + γ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hA_ge 2
    nlinarith only [h1, sq_nonneg (2 * k * γ)]
  unfold lorentzianEwaldKernel
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  have h1 : 2 * k * γ * r ^ 2 /
        ((4 * Real.pi ^ 2 * r ^ 2 - k ^ 2 + γ ^ 2) ^ 2 + (2 * k * γ) ^ 2) ≤
      2 * k * γ * r ^ 2 / ((4 * Real.pi ^ 2 - k ^ 2 / b ^ 2) * r ^ 2) ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hD_ge
  have h2 : 2 * k * γ * r ^ 2 / ((4 * Real.pi ^ 2 - k ^ 2 / b ^ 2) * r ^ 2) ^ 2 =
      2 * k * γ * (r ^ 2)⁻¹ / (4 * Real.pi ^ 2 - k ^ 2 / b ^ 2) ^ 2 := by
    field_simp [hc_pos.ne', hr_pos.ne']
  exact h1.trans_eq h2

/-- **Uniform `L¹(ℝ³)` Bound on `lorentzianEwaldKernel k γ ‖ξ‖` for `γ ∈ (0, 1]`:**
proves integrability of `ξ ↦ lorentzianEwaldKernel k γ ‖ξ‖` on `ℝ³` AND a uniform bound
`∫ ξ : R3, lorentzianEwaldKernel k γ ‖ξ‖ ≤ C_L` independent of `γ ∈ (0, 1]`! -/
theorem integrable_and_uniform_bound_lorentzian_R3 {k : ℝ} (hk : 0 < k) :
    ∃ C_L : ℝ, 0 ≤ C_L ∧ ∀ {γ : ℝ}, 0 < γ → γ ≤ 1 →
      Integrable (fun ξ : R3 => lorentzianEwaldKernel k γ ‖ξ‖) volume ∧
      ∫ ξ : R3, lorentzianEwaldKernel k γ ‖ξ‖ ≤ C_L := by
  let b : ℝ := k / Real.pi
  have hb_gt : k / (2 * Real.pi) < b := by
    dsimp only [b]
    rw [div_lt_div_iff₀ (by positivity) Real.pi_pos]
    nlinarith only [hk, Real.pi_pos]
  have hb_pos : 0 < b := lt_trans (by positivity) hb_gt
  let c : ℝ := 4 * Real.pi ^ 2 - k ^ 2 / b ^ 2
  have hc_pos : 0 < c := by
    have heq : c = 3 * Real.pi ^ 2 := by
      dsimp only [c, b]; field_simp [Real.pi_ne_zero, hk.ne']; ring
    rw [heq]; positivity
  let C_rad : ℝ := b / (8 * Real.pi) + (2 * k / c ^ 2) * b⁻¹
  let C_L : ℝ := 4 * Real.pi * C_rad
  refine ⟨C_L, by dsimp only [C_L, C_rad]; positivity, fun {γ} hγ hγ1 => ?_⟩
  have hIoc_int : IntegrableOn (fun r : ℝ => r ^ 2 * lorentzianEwaldKernel k γ r)
      (Set.Ioc 0 b) volume :=
    ((continuous_pow 2).mul
      (continuous_lorentzianEwaldKernel hk hγ)).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hIoi_int : IntegrableOn (fun r : ℝ => r ^ 2 * lorentzianEwaldKernel k γ r)
      (Set.Ioi b) volume := by
    refine ((integral_Ioi_inv_sq hb_pos).1.const_mul (2 * k * γ / c ^ 2)).mono'
      ((continuous_pow 2).mul (continuous_lorentzianEwaldKernel hk hγ)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hnn : 0 ≤ r ^ 2 * lorentzianEwaldKernel k γ r :=
      mul_nonneg (sq_nonneg r) (lorentzianEwaldKernel_nonneg hk hγ r)
    rw [Real.norm_of_nonneg hnn, mul_comm]
    exact (tail_bound_lorentzian hk hγ hb_gt hr).2
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 b ∪ Set.Ioi b :=
    (Set.Ioc_union_Ioi_eq_Ioi hb_pos.le).symm
  have hrad_int : IntegrableOn (fun r : ℝ => r ^ 2 * lorentzianEwaldKernel k γ r)
      (Set.Ioi 0) volume := by
    rw [hunion]; exact hIoc_int.union hIoi_int
  have hdim : Module.finrank ℝ R3 - 1 = 2 := by rw [finrank_euclideanSpace_fin]
  have hR3_int : Integrable (fun ξ : R3 => lorentzianEwaldKernel k γ ‖ξ‖) volume := by
    rw [integrable_fun_norm_addHaar (μ := (volume : Measure R3)) (f := lorentzianEwaldKernel k γ),
      hdim]
    simpa only [smul_eq_mul] using hrad_int
  refine ⟨hR3_int, ?_⟩
  have hvol_ball : (volume : Measure R3).real (Metric.ball 0 1) = 4 * Real.pi / 3 := by
    rw [Measure.real_def, volume_ball_R3 0 zero_le_one, one_pow, mul_one,
      ENNReal.toReal_ofReal (by positivity)]
  rw [integral_fun_norm_addHaar (μ := (volume : Measure R3)) (lorentzianEwaldKernel k γ),
    finrank_euclideanSpace_fin, hvol_ball]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, show (3 : ℕ) - 1 = 2 by rfl]
  have h3vol : (3 : ℝ) * (4 * Real.pi / 3) = 4 * Real.pi := by ring
  rw [← mul_assoc, h3vol]
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) b) (Set.Ioi b) := Set.Ioc_disjoint_Ioi_same
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi hIoc_int hIoi_int]
  have hpart1 : ∫ r in Set.Ioc 0 b, r ^ 2 * lorentzianEwaldKernel k γ r ≤ b / (8 * Real.pi) := by
    have hpt : ∀ r ∈ Set.Ioc 0 b, r ^ 2 * lorentzianEwaldKernel k γ r ≤
        b * (lorentzianEwaldKernel k γ r * r) := fun r hr => by
      have hL_nn := lorentzianEwaldKernel_nonneg hk hγ r
      have hr_nn : 0 ≤ r := hr.1.le
      calc r ^ 2 * lorentzianEwaldKernel k γ r
          = (r * r) * lorentzianEwaldKernel k γ r := by ring
        _ ≤ (b * r) * lorentzianEwaldKernel k γ r :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr.2 hr_nn) hL_nn
        _ = b * (lorentzianEwaldKernel k γ r * r) := by ring
    have hcont_rhs : IntegrableOn (fun r : ℝ => b * (lorentzianEwaldKernel k γ r * r))
        (Set.Ioc 0 b) volume :=
      (continuous_const.mul ((continuous_lorentzianEwaldKernel hk hγ).mul
        continuous_id)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have h1 := setIntegral_mono_on hIoc_int hcont_rhs measurableSet_Ioc hpt
    rw [integral_const_mul, integral_Ioc_lorentzianEwaldKernel_mul_r hk hγ hb_pos.le] at h1
    have hatan_le :
        Real.arctan ((4 * Real.pi ^ 2 * b ^ 2 - k ^ 2 + γ ^ 2) / (2 * k * γ)) -
          Real.arctan ((4 * Real.pi ^ 2 * 0 ^ 2 - k ^ 2 + γ ^ 2) / (2 * k * γ)) ≤ Real.pi := by
      have hlt1 := Real.arctan_lt_pi_div_two
        ((4 * Real.pi ^ 2 * b ^ 2 - k ^ 2 + γ ^ 2) / (2 * k * γ))
      have hlt2 := Real.neg_pi_div_two_lt_arctan
        ((4 * Real.pi ^ 2 * 0 ^ 2 - k ^ 2 + γ ^ 2) / (2 * k * γ))
      linarith only [hlt1, hlt2]
    calc ∫ r in Set.Ioc 0 b, r ^ 2 * lorentzianEwaldKernel k γ r
        ≤ b * ((8 * Real.pi ^ 2)⁻¹ * Real.pi) :=
          h1.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hatan_le (by positivity)) hb_pos.le)
      _ = b / (8 * Real.pi) := by field_simp [Real.pi_ne_zero]
  have hpart2 : ∫ r in Set.Ioi b, r ^ 2 * lorentzianEwaldKernel k γ r ≤ (2 * k / c ^ 2) * b⁻¹ := by
    have h1 : ∫ r in Set.Ioi b, r ^ 2 * lorentzianEwaldKernel k γ r ≤
        ∫ r in Set.Ioi b, (2 * k * γ / c ^ 2) * (r ^ 2)⁻¹ := by
      refine setIntegral_mono_on hIoi_int
        ((integral_Ioi_inv_sq hb_pos).1.const_mul (2 * k * γ / c ^ 2)) measurableSet_Ioi
        fun r hr => ?_
      rw [mul_comm]; exact (tail_bound_lorentzian hk hγ hb_gt hr).2
    rw [integral_const_mul, (integral_Ioi_inv_sq hb_pos).2] at h1
    have h2 : (2 * k * γ / c ^ 2) * b⁻¹ ≤ (2 * k / c ^ 2) * b⁻¹ := by
      have hnum : 2 * k * γ ≤ 2 * k := by nlinarith only [hk, hγ1]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hnum (sq_nonneg c)) (inv_nonneg.mpr hb_pos.le)
    exact h1.trans h2
  exact mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) (by positivity)

/-- **1D Lorentzian Ewald-Sphere Approximate Identity (`γ → 0⁺`):**
for EVERY `k > 0` and EVERY continuous bounded `h : ℝ → ℝ` (`0 ≤ h r ≤ M_h`):
`∫ r in Ioi (0 : ℝ), r² * lorentzianEwaldKernel k γ r * h r → (k / (16 π²)) * h (k / (2 π))`
as `γ → 0⁺`! -/
theorem tendsto_lorentzian_radial_ewald_limit {k M_h : ℝ} (hk : 0 < k) (_hM : 0 ≤ M_h)
    (h : ℝ → ℝ) (hcont : Continuous h) (hbd : ∀ r : ℝ, 0 ≤ h r ∧ h r ≤ M_h) :
    Tendsto (fun γ : ℝ => ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * lorentzianEwaldKernel k γ r * h r)
      (𝓝[>] 0) (𝓝 (k / (16 * Real.pi ^ 2) * h (k / (2 * Real.pi)))) := by
  let r₀ : ℝ := k / (2 * Real.pi)
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; positivity
  let L_target : ℝ := k / (16 * Real.pi ^ 2) * h r₀
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Continuity of `g(r) = r * h(r)` at `r₀`
  let g : ℝ → ℝ := fun r => r * h r
  have hg_cont : ContinuousAt g r₀ := (continuous_id.mul hcont).continuousAt
  have hg_r0 : g r₀ = r₀ * h r₀ := rfl
  have hε_g : 0 < ε * Real.pi := by positivity
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hg_cont (ε * Real.pi) hε_g
  let δ : ℝ := min (r₀ / 2) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr₀_pos) (half_pos hδ₀_pos)
  let a : ℝ := r₀ - δ
  let b : ℝ := r₀ + δ
  have ha_pos : 0 < a := by
    have : δ ≤ r₀ / 2 := min_le_left _ _
    dsimp only [a]; linarith only [hr₀_pos, this]
  have hab : a ≤ b := by dsimp only [a, b]; linarith only [hδ_pos]
  have hb_gt : k / (2 * Real.pi) < b := by dsimp only [b, r₀]; linarith only [hδ_pos]
  have hb_pos : 0 < b := lt_trans (by positivity) hb_gt
  have ha_lt_r0 : a < r₀ := by dsimp only [a]; linarith only [hδ_pos]
  -- `g(r)` stays within `ε * π` of `g(r₀)` on `(a, b]`
  have hg_near : ∀ r ∈ Set.Ioc a b, |g r - g r₀| ≤ ε * Real.pi := fun r hr => by
    have hdist : dist r r₀ < δ₀ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : δ ≤ δ₀ / 2 := min_le_right _ _
      have h2 := hr.1
      have h3 := hr.2
      dsimp only [a, b] at h2 h3
      constructor <;> linarith only [h1, h2, h3, hδ₀_pos]
    exact (hδ₀ hdist).le
  -- Arctan endpoints as `γ → 0⁺`
  have harg_pos_tendsto : ∀ {d : ℝ}, 0 < d →
      Tendsto (fun γ : ℝ => Real.arctan ((d + γ ^ 2) / (2 * k * γ)))
        (𝓝[>] 0) (𝓝 (Real.pi / 2)) :=
    fun {d} hd => by
      have hdiv : Tendsto (fun γ : ℝ => (d + γ ^ 2) / (2 * k * γ)) (𝓝[>] 0) atTop := by
        rw [Filter.tendsto_atTop]
        intro M
        let M' : ℝ := max M 1
        have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
        have hγ_ev : ∀ᶠ γ : ℝ in 𝓝[>] 0, γ < d / (2 * k * M') :=
          nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
        filter_upwards [self_mem_nhdsWithin, hγ_ev] with γ hγ hγlt
        have hγ_pos : 0 < γ := hγ
        rw [le_div_iff₀ (by positivity : 0 < 2 * k * γ)]
        have h1 : M' * (2 * k * γ) < d := by
          have := (lt_div_iff₀ (by positivity : 0 < 2 * k * M')).mp hγlt
          linarith only [this]
        have h2 : M * (2 * k * γ) ≤ M' * (2 * k * γ) :=
          mul_le_mul_of_nonneg_right (le_max_left M 1) (by positivity)
        nlinarith only [h1, h2, sq_nonneg γ]
      exact (tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atTop).1.comp hdiv
  have harg_neg_tendsto : ∀ {d : ℝ}, d < 0 →
      Tendsto (fun γ : ℝ => Real.arctan ((d + γ ^ 2) / (2 * k * γ))) (𝓝[>] 0)
        (𝓝 (-(Real.pi / 2))) := fun {d} hd => by
    have hdiv : Tendsto (fun γ : ℝ => (d + γ ^ 2) / (2 * k * γ)) (𝓝[>] 0) atBot := by
      rw [Filter.tendsto_atBot]
      intro M
      let M' : ℝ := max (-M) 1
      have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right (-M) 1)
      have hnd : 0 < -d := by linarith only [hd]
      have hγ1 : ∀ᶠ γ : ℝ in 𝓝[>] 0, γ < Real.sqrt ((-d) / 2) :=
        nhdsWithin_le_nhds (Iio_mem_nhds (Real.sqrt_pos.mpr (by positivity)))
      have hγ2 : ∀ᶠ γ : ℝ in 𝓝[>] 0, γ < (-d) / (4 * k * M') :=
        nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
      filter_upwards [self_mem_nhdsWithin, hγ1, hγ2] with γ hγ h1 h2
      have hγ_pos : 0 < γ := hγ
      rw [div_le_iff₀ (by positivity : 0 < 2 * k * γ)]
      have hsq : γ ^ 2 < (-d) / 2 := by
        have hsq' : γ ^ 2 < Real.sqrt ((-d) / 2) ^ 2 :=
          pow_lt_pow_left₀ h1 hγ_pos.le (by norm_num)
        rwa [Real.sq_sqrt (by linarith only [hd])] at hsq'
      have hlin : M' * (4 * k * γ) < -d := by
        have := (lt_div_iff₀ (by positivity : 0 < 4 * k * M')).mp h2
        linarith only [this]
      have hM_le : -M ≤ M' := le_max_left (-M) 1
      have hMm : (-M) * (2 * k * γ) ≤ M' * (2 * k * γ) :=
        mul_le_mul_of_nonneg_right hM_le (by positivity)
      linarith only [hsq, hlin, hMm]
    exact (tendsto_nhdsWithin_iff.mp Real.tendsto_arctan_atBot).1.comp hdiv
  have hd0 : 4 * Real.pi ^ 2 * 0 ^ 2 - k ^ 2 < 0 := by nlinarith only [hk]
  have hda : 4 * Real.pi ^ 2 * a ^ 2 - k ^ 2 < 0 := by
    have h1 : 2 * Real.pi * a < k := by
      rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp ha_lt_r0
    have h2pa_nn : 0 ≤ 2 * Real.pi * a := by positivity
    have h2 : (2 * Real.pi * a) ^ 2 < k ^ 2 := by nlinarith only [h1, h2pa_nn, hk]
    linarith only [h2]
  have hdb : 0 < 4 * Real.pi ^ 2 * b ^ 2 - k ^ 2 := by
    have h1 : k < 2 * Real.pi * b := by
      rw [mul_comm]; exact (div_lt_iff₀ (by positivity)).mp hb_gt
    have h2pb_nn : 0 ≤ 2 * Real.pi * b := by positivity
    have h2 : k ^ 2 < (2 * Real.pi * b) ^ 2 := by nlinarith only [h1, h2pb_nn, hk]
    linarith only [h2]
  let I1 : ℝ → ℝ := fun γ => (8 * Real.pi ^ 2)⁻¹ *
    (Real.arctan ((4 * Real.pi ^ 2 * a ^ 2 - k ^ 2 + γ ^ 2) / (2 * k * γ)) -
     Real.arctan ((4 * Real.pi ^ 2 * 0 ^ 2 - k ^ 2 + γ ^ 2) / (2 * k * γ)))
  let I2 : ℝ → ℝ := fun γ => (8 * Real.pi ^ 2)⁻¹ *
    (Real.arctan ((4 * Real.pi ^ 2 * b ^ 2 - k ^ 2 + γ ^ 2) / (2 * k * γ)) -
     Real.arctan ((4 * Real.pi ^ 2 * a ^ 2 - k ^ 2 + γ ^ 2) / (2 * k * γ)))
  have hI1_lim : Tendsto I1 (𝓝[>] 0) (𝓝 0) := by
    have h := (harg_neg_tendsto hda).sub (harg_neg_tendsto hd0)
    have h0 : -(Real.pi / 2) - -(Real.pi / 2) = 0 := by ring
    rw [h0] at h
    simpa only [I1, mul_zero] using h.const_mul (8 * Real.pi ^ 2)⁻¹
  have hI2_lim : Tendsto I2 (𝓝[>] 0) (𝓝 (8 * Real.pi)⁻¹) := by
    have h := (harg_pos_tendsto hdb).sub (harg_neg_tendsto hda)
    have hpi : Real.pi / 2 - -(Real.pi / 2) = Real.pi := by ring
    rw [hpi] at h
    have hval : (8 * Real.pi ^ 2)⁻¹ * Real.pi = (8 * Real.pi)⁻¹ := by
      field_simp [Real.pi_ne_zero]
    rw [← hval]
    exact h.const_mul (8 * Real.pi ^ 2)⁻¹
  let c : ℝ := 4 * Real.pi ^ 2 - k ^ 2 / b ^ 2
  have hc_pos : 0 < c := (tail_bound_lorentzian hk zero_lt_one hb_gt (lt_add_one b)).1
  -- Combine all 4 error pieces (`< ε / 4` each) eventually as `γ → 0⁺`
  have hev1 : ∀ᶠ γ : ℝ in 𝓝[>] 0, a * M_h * I1 γ < ε / 4 := by
    have hlim : Tendsto (fun γ => a * M_h * I1 γ) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using hI1_lim.const_mul (a * M_h)
    exact hlim.eventually (gt_mem_nhds (by linarith only [hε]))
  have hev2 : ∀ᶠ γ : ℝ in 𝓝[>] 0, |I2 γ - (8 * Real.pi)⁻¹| * (g r₀ + 1) < ε / 4 := by
    have hlim : Tendsto (fun γ => |I2 γ - (8 * Real.pi)⁻¹| * (g r₀ + 1)) (𝓝[>] 0) (𝓝 0) := by
      have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp hI2_lim).mul_const (g r₀ + 1)
      simpa only [Real.norm_eq_abs, zero_mul] using h1
    exact hlim.eventually (gt_mem_nhds (by linarith only [hε]))
  have hev3 : ∀ᶠ γ : ℝ in 𝓝[>] 0, I2 γ < (4 * Real.pi)⁻¹ := by
    have hlt : (8 * Real.pi)⁻¹ < (4 * Real.pi)⁻¹ := by
      rw [inv_lt_inv₀ (by positivity) (by positivity)]; linarith only [Real.pi_pos]
    exact hI2_lim.eventually (gt_mem_nhds hlt)
  have hev4 : ∀ᶠ γ : ℝ in 𝓝[>] 0, M_h * ((2 * k * γ / c ^ 2) * b⁻¹) < ε / 4 := by
    have hid : Tendsto (fun γ : ℝ => γ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hlim : Tendsto (fun γ : ℝ => M_h * ((2 * k * γ / c ^ 2) * b⁻¹)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun γ : ℝ => (M_h * (2 * k / c ^ 2) * b⁻¹) * γ) (𝓝[>] 0) (𝓝 0) := by
        simpa only [mul_zero] using hid.const_mul (M_h * (2 * k / c ^ 2) * b⁻¹)
      refine h1.congr fun γ => by ring
    exact hlim.eventually (gt_mem_nhds (by linarith only [hε]))
  filter_upwards [self_mem_nhdsWithin, hev1, hev2, hev3, hev4] with γ hγ h1 h2 h3 h4
  have hγ_pos : 0 < γ := hγ
  rw [Real.dist_eq]
  -- Split `Ioi 0 = Ioc 0 a ∪ Ioc a b ∪ Ioi b`
  let φ : ℝ → ℝ := fun r => r ^ 2 * lorentzianEwaldKernel k γ r * h r
  have hφ_cont : Continuous φ :=
    ((continuous_pow 2).mul (continuous_lorentzianEwaldKernel hk hγ_pos)).mul hcont
  have hφ_nn : ∀ r : ℝ, 0 ≤ φ r := fun r =>
    mul_nonneg (mul_nonneg (sq_nonneg r) (lorentzianEwaldKernel_nonneg hk hγ_pos r)) (hbd r).1
  have hInt1 : IntegrableOn φ (Set.Ioc 0 a) volume :=
    hφ_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hInt2 : IntegrableOn φ (Set.Ioc a b) volume :=
    hφ_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hInt3 : IntegrableOn φ (Set.Ioi b) volume := by
    refine ((integral_Ioi_inv_sq hb_pos).1.const_mul (M_h * (2 * k * γ / c ^ 2))).mono'
      hφ_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_of_nonneg (hφ_nn r)]
    have ht := (tail_bound_lorentzian hk hγ_pos hb_gt hr).2
    calc r ^ 2 * lorentzianEwaldKernel k γ r * h r
        ≤ ((2 * k * γ / c ^ 2) * (r ^ 2)⁻¹) * M_h := by
          rw [mul_comm (r ^ 2)]
          exact mul_le_mul ht (hbd r).2 (hbd r).1 (by positivity)
      _ = M_h * (2 * k * γ / c ^ 2) * (r ^ 2)⁻¹ := by ring
  have hU1 : Set.Ioi (0 : ℝ) = Set.Ioc 0 a ∪ Set.Ioi a := (Set.Ioc_union_Ioi_eq_Ioi ha_pos.le).symm
  have hU2 : Set.Ioi a = Set.Ioc a b ∪ Set.Ioi b := (Set.Ioc_union_Ioi_eq_Ioi hab).symm
  have hsplit_int : ∫ r in Set.Ioi (0 : ℝ), φ r =
      (∫ r in Set.Ioc 0 a, φ r) + (∫ r in Set.Ioc a b, φ r) + (∫ r in Set.Ioi b, φ r) := by
    rw [hU1, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hInt1
        (by rw [hU2]; exact hInt2.union hInt3),
      hU2, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hInt2 hInt3, add_assoc]
  -- Bound Part 1: `0 ≤ ∫_{0}^a φ ≤ a * M_h * I1 γ < ε / 4`
  have hp1_nn : 0 ≤ ∫ r in Set.Ioc 0 a, φ r :=
    setIntegral_nonneg measurableSet_Ioc fun r _ => hφ_nn r
  have hp1_le : ∫ r in Set.Ioc 0 a, φ r ≤ a * M_h * I1 γ := by
    have hcont_r : IntegrableOn (fun r => a * M_h * (lorentzianEwaldKernel k γ r * r))
        (Set.Ioc 0 a) volume :=
      (continuous_const.mul ((continuous_lorentzianEwaldKernel hk hγ_pos).mul
        continuous_id)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hle := setIntegral_mono_on hInt1 hcont_r measurableSet_Ioc fun r hr => by
      dsimp only [φ]
      have hL_nn := lorentzianEwaldKernel_nonneg hk hγ_pos r
      have hr_nn : 0 ≤ r := hr.1.le
      calc r ^ 2 * lorentzianEwaldKernel k γ r * h r
          ≤ (a * r) * lorentzianEwaldKernel k γ r * M_h := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_right (by nlinarith only [hr.2, hr_nn]) hL_nn)
              (hbd r).2 (hbd r).1 (by positivity)
        _ = a * M_h * (lorentzianEwaldKernel k γ r * r) := by ring
    rw [integral_const_mul, integral_Ioc_lorentzianEwaldKernel_mul_r hk hγ_pos ha_pos.le] at hle
    exact hle
  -- Bound Part 3: `0 ≤ ∫_b^∞ φ ≤ M_h * ((2 k γ / c²) * b⁻¹) < ε / 4`
  have hp3_nn : 0 ≤ ∫ r in Set.Ioi b, φ r :=
    setIntegral_nonneg measurableSet_Ioi fun r _ => hφ_nn r
  have hp3_le : ∫ r in Set.Ioi b, φ r ≤ M_h * ((2 * k * γ / c ^ 2) * b⁻¹) := by
    have hle := setIntegral_mono_on hInt3
      ((integral_Ioi_inv_sq hb_pos).1.const_mul (M_h * (2 * k * γ / c ^ 2)))
      measurableSet_Ioi fun r hr => by
        dsimp only [φ]
        have ht := (tail_bound_lorentzian hk hγ_pos hb_gt hr).2
        calc r ^ 2 * lorentzianEwaldKernel k γ r * h r
            ≤ ((2 * k * γ / c ^ 2) * (r ^ 2)⁻¹) * M_h := by
              rw [mul_comm (r ^ 2)]
              exact mul_le_mul ht (hbd r).2 (hbd r).1 (by positivity)
          _ = M_h * (2 * k * γ / c ^ 2) * (r ^ 2)⁻¹ := by ring
    rw [integral_const_mul, (integral_Ioi_inv_sq hb_pos).2] at hle
    linarith only [hle]
  -- Bound Part 2: `|∫_a^b φ - L_target| ≤ (ε * π) * I2 γ + |I2 γ - (8 π)⁻¹| * g r₀ < ε / 2`
  have htarget_eq : L_target = (8 * Real.pi)⁻¹ * g r₀ := by
    dsimp only [L_target, g, r₀]; field_simp [Real.pi_ne_zero]; ring
  have hI2_eq : ∫ r in Set.Ioc a b, lorentzianEwaldKernel k γ r * r = I2 γ :=
    integral_Ioc_lorentzianEwaldKernel_mul_r hk hγ_pos hab
  have hInt_ref : IntegrableOn (fun r => g r₀ * (lorentzianEwaldKernel k γ r * r))
      (Set.Ioc a b) volume :=
    (continuous_const.mul ((continuous_lorentzianEwaldKernel hk hγ_pos).mul
      continuous_id)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hInt_err : IntegrableOn (fun r => (ε * Real.pi) * (lorentzianEwaldKernel k γ r * r))
      (Set.Ioc a b) volume :=
    (continuous_const.mul ((continuous_lorentzianEwaldKernel hk hγ_pos).mul
      continuous_id)).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hp2_diff : |(∫ r in Set.Ioc a b, φ r) - g r₀ * I2 γ| ≤ (ε * Real.pi) * I2 γ := by
    have heq_sub : (∫ r in Set.Ioc a b, φ r) - g r₀ * I2 γ =
        ∫ r in Set.Ioc a b, (g r - g r₀) * (lorentzianEwaldKernel k γ r * r) := by
      rw [← hI2_eq, ← integral_const_mul, ← integral_sub hInt2 hInt_ref]
      refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
      dsimp only [φ, g]; ring
    rw [heq_sub, ← Real.norm_eq_abs]
    have hInt_diff : IntegrableOn
        (fun r => (g r - g r₀) * (lorentzianEwaldKernel k γ r * r)) (Set.Ioc a b) volume := by
      refine (hInt2.sub hInt_ref).congr_fun (fun r _ => ?_) measurableSet_Ioc
      change φ r - g r₀ * (lorentzianEwaldKernel k γ r * r) = _
      dsimp only [φ, g]; ring
    calc ‖∫ r in Set.Ioc a b, (g r - g r₀) * (lorentzianEwaldKernel k γ r * r)‖
        ≤ ∫ r in Set.Ioc a b, ‖(g r - g r₀) * (lorentzianEwaldKernel k γ r * r)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ r in Set.Ioc a b, (ε * Real.pi) * (lorentzianEwaldKernel k γ r * r) := by
          refine setIntegral_mono_on hInt_diff.norm hInt_err measurableSet_Ioc fun r hr => ?_
          rw [Real.norm_eq_abs, abs_mul]
          have hrL_nn : 0 ≤ lorentzianEwaldKernel k γ r * r :=
            mul_nonneg (lorentzianEwaldKernel_nonneg hk hγ_pos r) (lt_trans ha_pos hr.1).le
          rw [abs_of_nonneg hrL_nn]
          exact mul_le_mul_of_nonneg_right (hg_near r hr) hrL_nn
      _ = (ε * Real.pi) * I2 γ := by rw [integral_const_mul, hI2_eq]
  have hp2_total : |(∫ r in Set.Ioc a b, φ r) - L_target| < ε / 4 + ε / 4 := by
    have hgr0_nn : 0 ≤ g r₀ := mul_nonneg hr₀_pos.le (hbd r₀).1
    have htermA : (ε * Real.pi) * I2 γ < ε / 4 := by
      have h1a := mul_lt_mul_of_pos_left h3 hε_g
      have h2a : ε * Real.pi * (4 * Real.pi)⁻¹ = ε / 4 := by
        field_simp [Real.pi_ne_zero]
      linarith only [h1a, h2a]
    have htermB : |g r₀ * I2 γ - L_target| < ε / 4 := by
      rw [htarget_eq, show g r₀ * I2 γ - (8 * Real.pi)⁻¹ * g r₀ =
          (I2 γ - (8 * Real.pi)⁻¹) * g r₀ by ring, abs_mul, abs_of_nonneg hgr0_nn]
      have hle : |I2 γ - (8 * Real.pi)⁻¹| * g r₀ ≤ |I2 γ - (8 * Real.pi)⁻¹| * (g r₀ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only) (abs_nonneg _)
      linarith only [hle, h2]
    have htri : |(∫ r in Set.Ioc a b, φ r) - L_target| ≤
        |(∫ r in Set.Ioc a b, φ r) - g r₀ * I2 γ| + |g r₀ * I2 γ - L_target| := by
      have := abs_add_le ((∫ r in Set.Ioc a b, φ r) - g r₀ * I2 γ) (g r₀ * I2 γ - L_target)
      simpa only [sub_add_sub_cancel] using this
    linarith only [htri, hp2_diff, htermA, htermB]
  have hfinal_aux : |(∫ r in Set.Ioi (0 : ℝ), φ r) - L_target| ≤
      (∫ r in Set.Ioc 0 a, φ r) + |(∫ r in Set.Ioc a b, φ r) - L_target| +
        (∫ r in Set.Ioi b, φ r) := by
    rw [hsplit_int]
    have heq : (∫ r in Set.Ioc 0 a, φ r) + (∫ r in Set.Ioc a b, φ r) + (∫ r in Set.Ioi b, φ r) -
          L_target =
        ((∫ r in Set.Ioc 0 a, φ r) + ((∫ r in Set.Ioc a b, φ r) - L_target)) +
          (∫ r in Set.Ioi b, φ r) := by ring
    rw [heq]
    have htri1 := abs_add_le ((∫ r in Set.Ioc 0 a, φ r) + ((∫ r in Set.Ioc a b, φ r) - L_target))
      (∫ r in Set.Ioi b, φ r)
    have htri2 := abs_add_le (∫ r in Set.Ioc 0 a, φ r) ((∫ r in Set.Ioc a b, φ r) - L_target)
    rw [abs_of_nonneg hp3_nn] at htri1
    rw [abs_of_nonneg hp1_nn] at htri2
    linarith only [htri1, htri2]
  linarith only [hfinal_aux, hp1_le, h1, hp2_total, hp3_le, h4]

private theorem norm_fourier_le_integral_norm {f : R3 → ℂ} (ξ : R3) :
    ‖𝓕 f ξ‖ ≤ ∫ x : R3, ‖f x‖ := by
  rw [Real.fourier_eq]
  calc ‖∫ x : R3, Real.fourierChar (-⟪x, ξ⟫) • f x‖
      ≤ ∫ x : R3, ‖Real.fourierChar (-⟪x, ξ⟫) • f x‖ := norm_integral_le_integral_norm _
    _ = ∫ x : R3, ‖f x‖ := by simp_rw [Circle.norm_smul]

/-- **3D Lorentzian Ewald-Sphere Plancherel Limit for Fixed `f ∈ L¹(ℝ³, ℂ)` (`γ → 0⁺`):**
`∫ ξ : R3, lorentzianEwaldKernel k γ ‖ξ‖ * ‖𝓕 f ξ‖² →
  (k / (16 π²)) ∫ ω : S², ‖𝓕 f ((k / (2 π)) • ω)‖² dσ(ω)`. -/
theorem tendsto_lorentzian_fourier_sq_limit {k : ℝ} (hk : 0 < k) {f : R3 → ℂ}
    (hf : Integrable f volume) :
    Tendsto (fun γ : ℝ => ∫ ξ : R3, lorentzianEwaldKernel k γ ‖ξ‖ * ‖𝓕 f ξ‖ ^ 2) (𝓝[>] 0)
      (𝓝 (k / (16 * Real.pi ^ 2) *
        ∫ ω : Metric.sphere (0 : R3) 1, ‖𝓕 f ((k / (2 * Real.pi)) • (ω : R3))‖ ^ 2
          ∂((volume : Measure R3).toSphere))) := by
  have hFf_cont : Continuous (fun ξ : R3 => 𝓕 f ξ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  let M_f : ℝ := ∫ x : R3, ‖f x‖
  have hMf_nn : 0 ≤ M_f := integral_nonneg fun _ => norm_nonneg _
  have hFf_bd : ∀ ξ : R3, ‖𝓕 f ξ‖ ^ 2 ≤ M_f ^ 2 := fun ξ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_fourier_le_integral_norm ξ) 2
  let σ : Measure (Metric.sphere (0 : R3) 1) := (volume : Measure R3).toSphere
  let F_sph : ℝ → Metric.sphere (0 : R3) 1 → ℝ := fun r ω => ‖𝓕 f (r • (ω : R3))‖ ^ 2
  let h : ℝ → ℝ := fun r => ∫ ω : Metric.sphere (0 : R3) 1, F_sph r ω ∂σ
  have hF_cont_ω : ∀ r : ℝ, Continuous (F_sph r) := fun r => by
    have hsm : Continuous (fun ω : Metric.sphere (0 : R3) 1 => r • (ω : R3)) :=
      continuous_subtype_val.const_smul r
    exact (hFf_cont.comp hsm).norm.pow 2
  have hF_cont_r : ∀ ω : Metric.sphere (0 : R3) 1, Continuous (fun r : ℝ => F_sph r ω) :=
    fun ω => by
      have hsm : Continuous (fun r : ℝ => r • (ω : R3)) :=
        continuous_id.smul continuous_const
      exact (hFf_cont.comp hsm).norm.pow 2
  have hh_cont : Continuous h := by
    refine continuous_of_dominated (F := F_sph)
      (bound := fun _ : Metric.sphere (0 : R3) 1 => M_f ^ 2)
      (fun r => (hF_cont_ω r).aestronglyMeasurable)
      (fun r => Eventually.of_forall fun ω => by
        dsimp only [F_sph]
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hFf_bd (r • (ω : R3)))
      (integrable_const _)
      (Eventually.of_forall hF_cont_r)
  have hh_bd : ∀ r : ℝ, 0 ≤ h r ∧ h r ≤ σ.real Set.univ * M_f ^ 2 := fun r => by
    refine ⟨integral_nonneg fun _ => sq_nonneg _, ?_⟩
    have hint_l : Integrable (F_sph r) σ :=
      (integrable_const (M_f ^ 2)).mono' (hF_cont_ω r).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          dsimp only [F_sph]
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact hFf_bd (r • (ω : R3)))
    have hle := integral_mono hint_l (integrable_const (M_f ^ 2)) fun ω => hFf_bd (r • (ω : R3))
    rwa [integral_const, smul_eq_mul] at hle
  have hrad := tendsto_lorentzian_radial_ewald_limit hk
    (by positivity : 0 ≤ σ.real Set.univ * M_f ^ 2) h hh_cont hh_bd
  obtain ⟨_, _, hL_unif⟩ := integrable_and_uniform_bound_lorentzian_R3 hk
  have hγ_le1 : ∀ᶠ γ : ℝ in 𝓝[>] 0, γ ≤ 1 :=
    nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)
  refine hrad.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hγ_le1] with γ hγ hγ1
  have hγ_pos : 0 < γ := hγ
  have hF_int : Integrable (fun ξ : R3 => lorentzianEwaldKernel k γ ‖ξ‖ * ‖𝓕 f ξ‖ ^ 2) volume := by
    refine ((hL_unif hγ_pos hγ1).1.mul_const (M_f ^ 2)).mono'
      (((continuous_lorentzianEwaldKernel hk hγ_pos).comp continuous_norm).mul
        (hFf_cont.norm.pow 2)).aestronglyMeasurable ?_
    refine Eventually.of_forall fun ξ => ?_
    have hnn : 0 ≤ lorentzianEwaldKernel k γ ‖ξ‖ * ‖𝓕 f ξ‖ ^ 2 :=
      mul_nonneg (lorentzianEwaldKernel_nonneg hk hγ_pos ‖ξ‖) (sq_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (hFf_bd ξ) (lorentzianEwaldKernel_nonneg hk hγ_pos ‖ξ‖)
  symm
  rw [integral_R3_eq_spherical hF_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr_pos : 0 < r := hr
  have hnorm_smul : ∀ ω : Metric.sphere (0 : R3) 1, ‖r • (ω : R3)‖ = r := fun ω => by
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, mem_sphere_zero_iff_norm.mp ω.2, mul_one]
  simp_rw [hnorm_smul]
  rw [integral_const_mul]
  dsimp only [h, F_sph]; ring

/-- **L¹-Stability Transfer for the 3D Lorentzian Ewald-Sphere Plancherel Limit (`γ → 0⁺`):**
if `f_γ → f₀` in `L¹(ℝ³, ℂ)` as `γ → 0⁺`, then
`∫ ξ : R3, lorentzianEwaldKernel k γ ‖ξ‖ * ‖𝓕 (f_γ) ξ‖² →
  (k / (16 π²)) ∫ ω : S², ‖𝓕 f₀ ((k / (2 π)) • ω)‖² dσ(ω)`. -/
theorem tendsto_lorentzian_fourier_sq_of_tendsto_L1 {k : ℝ} (hk : 0 < k)
    {f : ℝ → R3 → ℂ} {f₀ : R3 → ℂ} (hf₀ : Integrable f₀ volume)
    (hf_ev : ∀ᶠ γ : ℝ in 𝓝[>] 0, Integrable (f γ) volume)
    (hL1 : Tendsto (fun γ : ℝ => ∫ x : R3, ‖f γ x - f₀ x‖) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun γ : ℝ => ∫ ξ : R3, lorentzianEwaldKernel k γ ‖ξ‖ * ‖𝓕 (f γ) ξ‖ ^ 2) (𝓝[>] 0)
      (𝓝 (k / (16 * Real.pi ^ 2) *
        ∫ ω : Metric.sphere (0 : R3) 1, ‖𝓕 f₀ ((k / (2 * Real.pi)) • (ω : R3))‖ ^ 2
          ∂((volume : Measure R3).toSphere))) := by
  let M₀ : ℝ := ∫ x : R3, ‖f₀ x‖
  have hM₀_nn : 0 ≤ M₀ := integral_nonneg fun _ => norm_nonneg _
  obtain ⟨C_L, hCL_nn, hL_unif⟩ := integrable_and_uniform_bound_lorentzian_R3 hk
  have hdiff_zero : Tendsto (fun γ : ℝ =>
      (∫ ξ : R3, lorentzianEwaldKernel k γ ‖ξ‖ * ‖𝓕 (f γ) ξ‖ ^ 2) -
        (∫ ξ : R3, lorentzianEwaldKernel k γ ‖ξ‖ * ‖𝓕 f₀ ξ‖ ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp_rw [sub_zero]
    have hdom_lim : Tendsto (fun γ : ℝ =>
        C_L * ((∫ x : R3, ‖f γ x - f₀ x‖) * (2 * M₀ + ∫ x : R3, ‖f γ x - f₀ x‖)))
        (𝓝[>] 0) (𝓝 0) := by
      have h1 := hL1.mul ((tendsto_const_nhds (x := 2 * M₀)).add hL1)
      have h2 := h1.const_mul C_L
      simpa only [add_zero, zero_mul, mul_zero] using h2
    have hγ_le1 : ∀ᶠ γ : ℝ in 𝓝[>] 0, γ ≤ 1 := nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hdom_lim
    filter_upwards [self_mem_nhdsWithin, hγ_le1, hf_ev] with γ hγ hγ1 hfγ
    have hγ_pos : 0 < γ := hγ
    have hFfγ_cont : Continuous (fun ξ : R3 => 𝓕 (f γ) ξ) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
        hfγ
    have hFf0_cont : Continuous (fun ξ : R3 => 𝓕 f₀ ξ) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
        hf₀
    let δ : ℝ := ∫ x : R3, ‖f γ x - f₀ x‖
    have hδ_nn : 0 ≤ δ := integral_nonneg fun _ => norm_nonneg _
    have hFf_diff : ∀ ξ : R3, ‖𝓕 (f γ) ξ - 𝓕 f₀ ξ‖ ≤ δ := fun ξ => by
      have hchar_cont : Continuous (fun x : R3 => Real.fourierChar (-⟪x, ξ⟫)) :=
        Real.continuous_fourierChar.comp
          (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg
      have hsub : 𝓕 (f γ) ξ - 𝓕 f₀ ξ = 𝓕 (fun x => f γ x - f₀ x) ξ := by
        rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_sub]
        · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp only; rw [smul_sub]
        · exact hfγ.norm.mono' (hchar_cont.aestronglyMeasurable.smul hfγ.aestronglyMeasurable)
            (Eventually.of_forall fun x => by rw [Circle.norm_smul])
        · exact hf₀.norm.mono' (hchar_cont.aestronglyMeasurable.smul hf₀.aestronglyMeasurable)
            (Eventually.of_forall fun x => by rw [Circle.norm_smul])
      rw [hsub]
      exact norm_fourier_le_integral_norm ξ
    have hFfγ_bd : ∀ ξ : R3, ‖𝓕 (f γ) ξ‖ ≤ M₀ + δ := fun ξ => by
      calc ‖𝓕 (f γ) ξ‖ ≤ ‖𝓕 f₀ ξ‖ + ‖𝓕 (f γ) ξ - 𝓕 f₀ ξ‖ := norm_le_insert' _ _
        _ ≤ M₀ + δ := add_le_add (norm_fourier_le_integral_norm ξ) (hFf_diff ξ)
    have hsq_diff : ∀ ξ : R3, |‖𝓕 (f γ) ξ‖ ^ 2 - ‖𝓕 f₀ ξ‖ ^ 2| ≤ δ * (2 * M₀ + δ) := fun ξ => by
      have hfac : ‖𝓕 (f γ) ξ‖ ^ 2 - ‖𝓕 f₀ ξ‖ ^ 2 =
          (‖𝓕 (f γ) ξ‖ - ‖𝓕 f₀ ξ‖) * (‖𝓕 (f γ) ξ‖ + ‖𝓕 f₀ ξ‖) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have h1 : |‖𝓕 (f γ) ξ‖ - ‖𝓕 f₀ ξ‖| ≤ δ :=
        (abs_norm_sub_norm_le _ _).trans (hFf_diff ξ)
      have h2 : ‖𝓕 (f γ) ξ‖ + ‖𝓕 f₀ ξ‖ ≤ 2 * M₀ + δ := by
        have := hFfγ_bd ξ
        have := norm_fourier_le_integral_norm (f := f₀) ξ
        linarith only [this, ‹‖𝓕 (f γ) ξ‖ ≤ M₀ + δ›]
      exact mul_le_mul h1 h2 (add_nonneg (norm_nonneg _) (norm_nonneg _)) hδ_nn
    have hInt_γ : Integrable (fun ξ : R3 => lorentzianEwaldKernel k γ ‖ξ‖ * ‖𝓕 (f γ) ξ‖ ^ 2)
        volume := by
      refine ((hL_unif hγ_pos hγ1).1.mul_const ((M₀ + δ) ^ 2)).mono'
        (((continuous_lorentzianEwaldKernel hk hγ_pos).comp continuous_norm).mul
          (hFfγ_cont.norm.pow 2)).aestronglyMeasurable ?_
      refine Eventually.of_forall fun ξ => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (lorentzianEwaldKernel_nonneg hk hγ_pos _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hFfγ_bd ξ) 2)
        (lorentzianEwaldKernel_nonneg hk hγ_pos _)
    have hInt_0 : Integrable (fun ξ : R3 => lorentzianEwaldKernel k γ ‖ξ‖ * ‖𝓕 f₀ ξ‖ ^ 2)
        volume := by
      refine ((hL_unif hγ_pos hγ1).1.mul_const (M₀ ^ 2)).mono'
        (((continuous_lorentzianEwaldKernel hk hγ_pos).comp continuous_norm).mul
          (hFf0_cont.norm.pow 2)).aestronglyMeasurable ?_
      refine Eventually.of_forall fun ξ => ?_
      rw [Real.norm_of_nonneg (mul_nonneg (lorentzianEwaldKernel_nonneg hk hγ_pos _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_fourier_le_integral_norm ξ) 2)
        (lorentzianEwaldKernel_nonneg hk hγ_pos _)
    rw [← integral_sub hInt_γ hInt_0]
    calc ‖∫ ξ : R3, (lorentzianEwaldKernel k γ ‖ξ‖ * ‖𝓕 (f γ) ξ‖ ^ 2 -
            lorentzianEwaldKernel k γ ‖ξ‖ * ‖𝓕 f₀ ξ‖ ^ 2)‖
        ≤ ∫ ξ : R3, ‖lorentzianEwaldKernel k γ ‖ξ‖ * ‖𝓕 (f γ) ξ‖ ^ 2 -
            lorentzianEwaldKernel k γ ‖ξ‖ * ‖𝓕 f₀ ξ‖ ^ 2‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ξ : R3, lorentzianEwaldKernel k γ ‖ξ‖ * (δ * (2 * M₀ + δ)) := by
          refine integral_mono (hInt_γ.sub hInt_0).norm
            ((hL_unif hγ_pos hγ1).1.mul_const (δ * (2 * M₀ + δ))) fun ξ => ?_
          rw [← mul_sub, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (lorentzianEwaldKernel_nonneg hk hγ_pos _)]
          exact mul_le_mul_of_nonneg_left (hsq_diff ξ) (lorentzianEwaldKernel_nonneg hk hγ_pos _)
      _ = (∫ ξ : R3, lorentzianEwaldKernel k γ ‖ξ‖) * (δ * (2 * M₀ + δ)) :=
          integral_mul_const _ _
      _ ≤ C_L * (δ * (2 * M₀ + δ)) :=
          mul_le_mul_of_nonneg_right (hL_unif hγ_pos hγ1).2 (by positivity)
  have hsum := hdiff_zero.add (tendsto_lorentzian_fourier_sq_limit hk hf₀)
  simp only [zero_add] at hsum
  exact hsum.congr fun γ => by ring

end LorentzianEwaldLimit

/-!
## Section 4: Exact Nonlinear 3D Generalized Optical Theorem & No Invisible Absorbing Scatterers
-/

section GeneralizedOpticalTheoremAndNoInvisibility

private theorem scatteredSourceFun_zero_eq (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfR3 X) :
    scatteredSourceFun k 0 η u = scatteredSourceFun 0 0 η u := by
  funext x
  unfold scatteredSourceFun planeWaveFun
  simp

theorem farFieldAmplitude3D_eq_fourier_zero (k : ℝ) (ω : R3) {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfR3 X) :
    farFieldAmplitude3D k η u ω =
      ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
        𝓕 (scatteredSourceFun 0 0 η u) ((k / (2 * Real.pi)) • ω) := by
  have h := farFieldAmplitude3D_eq_fourier k 0 ω η u
  rwa [sub_zero, scatteredSourceFun_zero_eq] at h

/-- **Continuity of the Physical 3D Far-Field Pattern `ω ↦ A_∞(ω)`:**
holds for EVERY bounded measurable `X ⊆ closedBall 0 R`, `η`, and `u ∈ L^∞(X)`. -/
theorem continuous_farFieldAmplitude3D (k : ℝ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (u : LInfR3 X) :
    Continuous (fun ω : R3 => farFieldAmplitude3D k η u ω) := by
  have hF_cont : Continuous (fun ξ : R3 => 𝓕 (scatteredSourceFun 0 0 η u) ξ) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
      (integrable_scatteredSourceFun_zero hXsub η u).1
  have heq : (fun ω : R3 => farFieldAmplitude3D k η u ω) =
      fun ω : R3 => ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
        𝓕 (scatteredSourceFun 0 0 η u) ((k / (2 * Real.pi)) • ω) :=
    funext fun ω => farFieldAmplitude3D_eq_fourier_zero k ω η u
  rw [heq]
  exact continuous_const.mul (hF_cont.comp (continuous_id.const_smul (k / (2 * Real.pi))))

private theorem ae_norm_le_LInfR3 {X : Set R3} (v : LInfR3 X) :
    ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖(v : R3 → ℂ) y‖ ≤ ‖v‖ := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have h := ae_le_eLpNormEssSup (f := (v : R3 → ℂ)) (μ := μX)
  filter_upwards [h] with y hy
  have hfin : eLpNormEssSup (v : R3 → ℂ) μX ≠ ⊤ := by
    have hm := (Lp.memLp v).eLpNorm_ne_top
    rwa [eLpNorm_exponent_top (Lp.aestronglyMeasurable v)] at hm
  have heq : ‖v‖ = (eLpNormEssSup (v : R3 → ℂ) μX).toReal := by
    rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable v)]
  rw [heq]
  have h2 := ENNReal.toReal_mono hfin hy
  rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h2

private theorem integral_norm_eta_mul_sub_le {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u₁ u₂ : LInfR3 X) :
    ∫ y in X, ‖(η : L2R 3) y * (u₁ y - u₂ y)‖ ≤
      Real.sqrt ((volume : Measure R3).real X) * ‖η‖ * ‖u₁ - u₂‖ := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hvol_lt : (volume : Measure R3) X < ⊤ :=
    (measure_mono hXsub).trans_lt measure_closedBall_lt_top
  have hXfin : (volume : Measure R3) X ≠ ⊤ := hvol_lt.ne
  have hprod_mble : AEStronglyMeasurable (fun y : R3 => (η : L2R 3) y * (u₁ y - u₂ y)) μX :=
    (Lp.aestronglyMeasurable (η : L2R 3)).restrict.mul
      ((Lp.aestronglyMeasurable u₁).sub (Lp.aestronglyMeasurable u₂))
  have hHolder : ∫⁻ y, ‖(η : L2R 3) y * (u₁ y - u₂ y)‖ₑ ∂μX ≤
      ENNReal.ofReal (Real.sqrt ((volume : Measure R3).real X) * ‖η‖ * ‖u₁ - u₂‖) := by
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μX Real.HolderConjugate.two_two
      (aemeasurable_const (b := (1 : ℝ≥0∞))) hprod_mble.eNorm
    have hconst : (∫⁻ _ : R3, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (Real.sqrt ((volume : Measure R3).real X)) := by
      simp only [ENNReal.one_rpow, lintegral_const, one_mul, Measure.real_def, Real.sqrt_eq_rpow,
        one_div]
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹),
        ENNReal.ofReal_toReal hXfin]
      dsimp only [μX]
      rw [Measure.restrict_apply_univ]
    have hηu_sq : (∫⁻ y, ‖(η : L2R 3) y * (u₁ y - u₂ y)‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u₁ - u₂‖ := by
      have hae : (fun y : R3 => ‖(η : L2R 3) y * (u₁ y - u₂ y)‖ₑ ^ (2 : ℝ)) =ᵐ[μX]
          fun y : R3 => ‖(η : L2R 3) y * (u₁ - u₂) y‖ₑ ^ (2 : ℝ) := by
        filter_upwards [Lp.coeFn_sub u₁ u₂] with y hy
        rw [hy, Pi.sub_apply]
      rw [lintegral_congr_ae hae]
      exact lintegral_eNorm_sq_mul_le η (u₁ - u₂)
    calc ∫⁻ y, ‖(η : L2R 3) y * (u₁ y - u₂ y)‖ₑ ∂μX
        = ∫⁻ y, (1 : ℝ≥0∞) * ‖(η : L2R 3) y * (u₁ y - u₂ y)‖ₑ ∂μX := by simp_rw [one_mul]
      _ ≤ (∫⁻ _ : R3, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) *
            (∫⁻ y, ‖(η : L2R 3) y * (u₁ y - u₂ y)‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) := h1
      _ ≤ ENNReal.ofReal (Real.sqrt ((volume : Measure R3).real X)) *
            (ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u₁ - u₂‖) := by
          rw [hconst]; exact mul_le_mul' le_rfl hηu_sq
      _ = ENNReal.ofReal (Real.sqrt ((volume : Measure R3).real X) * ‖η‖ * ‖u₁ - u₂‖) := by
          rw [← ENNReal.ofReal_mul (norm_nonneg η), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
            mul_assoc]
  rw [integral_norm_eq_lintegral_eNorm hprod_mble]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hHolder).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private theorem integrable_im_eta_mul_norm_sq {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (v : LInfR3 X) :
    Integrable (fun y : R3 => ((η : L2R 3) y).im * ‖v y‖ ^ 2)
      ((volume : Measure R3).restrict X) := by
  have hXfin : (volume : Measure R3) X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have hρ := (integrable_eta_mul_u_X hXfin η v).1
  refine (hρ.norm.const_mul ‖v‖).mono'
    ((Complex.continuous_im.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (η : L2R 3)).restrict).mul
      ((Lp.aestronglyMeasurable v).norm.pow 2)) ?_
  filter_upwards [ae_norm_le_LInfR3 v] with y hy
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖v y‖), norm_mul]
  calc |((η : L2R 3) y).im| * ‖v y‖ ^ 2
      ≤ ‖(η : L2R 3) y‖ * (‖v y‖ * ‖v‖) := by
        refine mul_le_mul (Complex.abs_im_le_norm _) ?_ (sq_nonneg _) (norm_nonneg _)
        rw [sq]; exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
    _ = ‖v‖ * (‖(η : L2R 3) y‖ * ‖v y‖) := by ring

private theorem tendsto_farFieldAmplitude3D_of_tendsto (k : ℝ) (θ : R3) {X : Set R3}
    {hX : MeasurableSet X} {R : ℝ} (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) {u_fam : ℝ → LInfR3 X} {u : LInfR3 X}
    (hu_lim : Tendsto u_fam (𝓝[>] 0) (𝓝 u)) :
    Tendsto (fun γ : ℝ => farFieldAmplitude3D k η (u_fam γ) θ) (𝓝[>] 0)
      (𝓝 (farFieldAmplitude3D k η u θ)) := by
  have hXfin : (volume : Measure R3) X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have hu_norm_diff : Tendsto (fun γ : ℝ => ‖u_fam γ - u‖) (𝓝[>] 0) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hu_lim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hdom : Tendsto (fun γ : ℝ =>
      (k ^ 2 / (4 * Real.pi)) * (Real.sqrt ((volume : Measure R3).real X) * ‖η‖ *
        ‖u_fam γ - u‖)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (hu_norm_diff.const_mul
      (Real.sqrt ((volume : Measure R3).real X) * ‖η‖)).const_mul (k ^ 2 / (4 * Real.pi))
    simpa only [mul_zero] using h1
  refine squeeze_zero (fun _ => norm_nonneg _) (fun γ => ?_) hdom
  unfold farFieldAmplitude3D
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hexp_cont : Continuous (fun y : R3 => Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ)))) :=
    Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_inner.comp (continuous_id.prodMk continuous_const)))).neg)
  have hexp_norm : ∀ y : R3,
      ‖Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ)))‖ = 1 := fun y => by
    rw [show -(Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ)) =
      ((-(k * ⟪y, θ⟫) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hint_of : ∀ v : LInfR3 X, Integrable (fun y : R3 =>
      Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ))) * ((η : L2R 3) y * v y))
      ((volume : Measure R3).restrict X) := fun v => by
    have hρ := (integrable_eta_mul_u_X hXfin η v).1
    refine hρ.norm.mono' (hexp_cont.aestronglyMeasurable.mul hρ.aestronglyMeasurable) ?_
    refine Eventually.of_forall fun y => ?_
    rw [norm_mul, hexp_norm y, one_mul]
  rw [← integral_sub (hint_of (u_fam γ)) (hint_of u)]
  calc ‖∫ y in X, (Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ))) *
          ((η : L2R 3) y * u_fam γ y) -
        Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ))) * ((η : L2R 3) y * u y))‖
      ≤ ∫ y in X, ‖Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ))) *
          ((η : L2R 3) y * u_fam γ y) -
        Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ))) * ((η : L2R 3) y * u y)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ y in X, ‖(η : L2R 3) y * (u_fam γ y - u y)‖ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [← mul_sub, ← mul_sub, norm_mul, hexp_norm y, one_mul]
    _ ≤ Real.sqrt ((volume : Measure R3).real X) * ‖η‖ * ‖u_fam γ - u‖ :=
        integral_norm_eta_mul_sub_le hXsub η (u_fam γ) u

private theorem tendsto_absorption_integral_of_tendsto {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    {u_fam : ℝ → LInfR3 X} {u : LInfR3 X} (hu_lim : Tendsto u_fam (𝓝[>] 0) (𝓝 u)) :
    Tendsto (fun γ : ℝ => ∫ y in X, ((η : L2R 3) y).im * ‖u_fam γ y‖ ^ 2) (𝓝[>] 0)
      (𝓝 (∫ y in X, ((η : L2R 3) y).im * ‖u y‖ ^ 2)) := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hXfin : (volume : Measure R3) X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have hu_norm_diff : Tendsto (fun γ : ℝ => ‖u_fam γ - u‖) (𝓝[>] 0) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hu_lim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hdom : Tendsto (fun γ : ℝ =>
      Real.sqrt ((volume : Measure R3).real X) * ‖η‖ * ‖u_fam γ - u‖ *
        (‖u_fam γ‖ + ‖u‖)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun γ : ℝ => Real.sqrt ((volume : Measure R3).real X) * ‖η‖ *
        ‖u_fam γ - u‖) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using
        hu_norm_diff.const_mul (Real.sqrt ((volume : Measure R3).real X) * ‖η‖)
    have h2 : Tendsto (fun γ : ℝ => ‖u_fam γ‖ + ‖u‖) (𝓝[>] 0) (𝓝 (‖u‖ + ‖u‖)) :=
      hu_lim.norm.add (tendsto_const_nhds (x := ‖u‖))
    simpa only [zero_mul] using h1.mul h2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun γ => ?_) hdom
  rw [← integral_sub (integrable_im_eta_mul_norm_sq hXsub η (u_fam γ))
    (integrable_im_eta_mul_norm_sq hXsub η u)]
  have hprod_int : Integrable (fun y : R3 => ‖(η : L2R 3) y * (u_fam γ y - u y)‖) μX := by
    have h1 := (integrable_eta_mul_u_X hXfin η (u_fam γ - u)).1
    refine h1.norm.congr ?_
    filter_upwards [Lp.coeFn_sub (u_fam γ) u] with y hy
    simp only [hy, Pi.sub_apply]
  calc ‖∫ y in X, (((η : L2R 3) y).im * ‖u_fam γ y‖ ^ 2 - ((η : L2R 3) y).im * ‖u y‖ ^ 2)‖
      ≤ ∫ y in X, ‖((η : L2R 3) y).im * ‖u_fam γ y‖ ^ 2 - ((η : L2R 3) y).im * ‖u y‖ ^ 2‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y in X, ‖(η : L2R 3) y * (u_fam γ y - u y)‖ * (‖u_fam γ‖ + ‖u‖) := by
        refine integral_mono_ae
          ((integrable_im_eta_mul_norm_sq hXsub η (u_fam γ)).sub
            (integrable_im_eta_mul_norm_sq hXsub η u)).norm
          (hprod_int.mul_const (‖u_fam γ‖ + ‖u‖)) ?_
        filter_upwards [ae_norm_le_LInfR3 (u_fam γ), ae_norm_le_LInfR3 u] with y h1 h2
        rw [← mul_sub, Real.norm_eq_abs, abs_mul,
          show ‖u_fam γ y‖ ^ 2 - ‖u y‖ ^ 2 =
            (‖u_fam γ y‖ - ‖u y‖) * (‖u_fam γ y‖ + ‖u y‖) by ring,
          abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), norm_mul]
        calc |((η : L2R 3) y).im| * (|‖u_fam γ y‖ - ‖u y‖| * (‖u_fam γ y‖ + ‖u y‖))
            ≤ ‖(η : L2R 3) y‖ * (‖u_fam γ y - u y‖ * (‖u_fam γ‖ + ‖u‖)) := by
              refine mul_le_mul (Complex.abs_im_le_norm _)
                (mul_le_mul (abs_norm_sub_norm_le _ _) (add_le_add h1 h2)
                  (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
                (by positivity) (norm_nonneg _)
          _ = ‖(η : L2R 3) y‖ * ‖u_fam γ y - u y‖ * (‖u_fam γ‖ + ‖u‖) := by ring
    _ = (∫ y in X, ‖(η : L2R 3) y * (u_fam γ y - u y)‖) * (‖u_fam γ‖ + ‖u‖) :=
        integral_mul_const _ _
    _ ≤ Real.sqrt ((volume : Measure R3).real X) * ‖η‖ * ‖u_fam γ - u‖ *
          (‖u_fam γ‖ + ‖u‖) :=
        mul_le_mul_of_nonneg_right (integral_norm_eta_mul_sub_le hXsub η (u_fam γ) u)
          (add_nonneg (norm_nonneg _) (norm_nonneg _))

private theorem tendsto_lorentzian_rad_term_of_tendsto {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) {u_fam : ℝ → LInfR3 X} {u : LInfR3 X}
    (hu_lim : Tendsto u_fam (𝓝[>] 0) (𝓝 u)) :
    Tendsto (fun γ : ℝ =>
        k ^ 4 / (4 * Real.pi) *
          (∫ ξ : R3, lorentzianEwaldKernel k γ ‖ξ‖ *
            ‖𝓕 (scatteredSourceFun 0 0 η (u_fam γ)) ξ‖ ^ 2)) (𝓝[>] 0)
      (𝓝 (k / (4 * Real.pi) *
        (∫ ω : Metric.sphere (0 : R3) 1, ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2
          ∂((volume : Measure R3).toSphere)))) := by
  have hu_norm_diff : Tendsto (fun γ : ℝ => ‖u_fam γ - u‖) (𝓝[>] 0) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hu_lim
  have hL1_src : Tendsto (fun γ : ℝ =>
      ∫ x : R3, ‖scatteredSourceFun 0 0 η (u_fam γ) x - scatteredSourceFun 0 0 η u x‖)
      (𝓝[>] 0) (𝓝 0) := by
    have hdom : Tendsto (fun γ : ℝ =>
        Real.sqrt ((volume : Measure R3).real X) * ‖η‖ * ‖u_fam γ - u‖) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using
        hu_norm_diff.const_mul (Real.sqrt ((volume : Measure R3).real X) * ‖η‖)
    refine squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun γ => ?_) hdom
    have heq : (fun x : R3 => ‖scatteredSourceFun 0 0 η (u_fam γ) x -
          scatteredSourceFun 0 0 η u x‖) =
        X.indicator (fun x : R3 => ‖(η : L2R 3) x * (u_fam γ x - u x)‖) := by
      funext x
      unfold scatteredSourceFun planeWaveFun
      by_cases hx : x ∈ X
      · simp [hx, ← mul_sub]
      · simp [hx]
    rw [heq, integral_indicator hX]
    exact integral_norm_eta_mul_sub_le hXsub η (u_fam γ) u
  have hlim_raw := (tendsto_lorentzian_fourier_sq_of_tendsto_L1 hk
    (integrable_scatteredSourceFun_zero hXsub η u).1
    (Eventually.of_forall fun γ => (integrable_scatteredSourceFun_zero hXsub η (u_fam γ)).1)
    hL1_src).const_mul (k ^ 4 / (4 * Real.pi))
  have hval_eq :
      k ^ 4 / (4 * Real.pi) * (k / (16 * Real.pi ^ 2) *
        (∫ ω : Metric.sphere (0 : R3) 1,
          ‖𝓕 (scatteredSourceFun 0 0 η u) ((k / (2 * Real.pi)) • (ω : R3))‖ ^ 2
            ∂((volume : Measure R3).toSphere))) =
      k / (4 * Real.pi) *
        (∫ ω : Metric.sphere (0 : R3) 1, ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2
          ∂((volume : Measure R3).toSphere)) := by
    have hpt : ∀ ω : Metric.sphere (0 : R3) 1,
        ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2 =
          (k ^ 4 / (16 * Real.pi ^ 2)) *
            ‖𝓕 (scatteredSourceFun 0 0 η u) ((k / (2 * Real.pi)) • (ω : R3))‖ ^ 2 := fun ω => by
      rw [farFieldAmplitude3D_eq_fourier_zero k (ω : R3) η u, norm_mul, mul_pow,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      congr 1; ring
    simp_rw [hpt]
    rw [integral_const_mul]
    ring
  rwa [hval_eq] at hlim_raw

/-- **Exact Nonlinear 3D Generalized Optical Theorem (ZERO Born Smallness!):**
for EVERY wavenumber `k > 0`, incident direction `θ : R3`, bounded measurable `X ⊆ closedBall 0 R`,
EVERY arbitrarily strong non-resonant complex contrast `η : SupportedL2 X hX`
(`IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η)`), and its Lippmann–Schwinger solution
`u : LInfR3 X` (`u - G_{k,0} η u = e^{i k ⟨·, θ⟩}`), proves the exact energy conservation law:
$$\operatorname{Im} A_\infty(\theta;\, \theta)
  = \frac{k^2}{4\pi} \int_X (\operatorname{Im} \eta(y))\,|u(y)|^2\,dy
    + \frac{k}{4\pi} \int_{S^2} |A_\infty(\omega;\, \theta)|^2\,d\sigma(\omega).$$ -/
theorem generalized_optical_theorem_3D {k : ℝ} (hk : 0 < k) (θ : R3) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX} (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η))
    {u : LInfR3 X}
    (hu : u - helmholtzVolumeBilin k hX hR hXsub η u = incidentPlaneWave k θ X) :
    (farFieldAmplitude3D k η u θ).im =
      k ^ 2 / (4 * Real.pi) * (∫ y in X, ((η : L2R 3) y).im * ‖u y‖ ^ 2) +
        k / (4 * Real.pi) *
          (∫ ω : Metric.sphere (0 : R3) 1, ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2
            ∂((volume : Measure R3).toSphere)) := by
  let S := dampedAbsorptionHelmholtz3DSystem k θ hX (Fin.elim0 : Fin 0 → Set R3)
    (fun j => Fin.elim0 j) hR hXsub
  have hG0 : (S 0).G = helmholtzVolumeBilin k hX hR hXsub :=
    dampedAbsorptionVolumeBilin3D_zero_eq_helmholtz k hX hR hXsub
  have hunit0 : IsUnit (1 - (S 0).G η) := by rwa [hG0]
  obtain ⟨γ₀, hγ0_pos, hunit_Icc, hu_lim_Ici, _⟩ :=
    tendsto_limiting_absorption_beyondBorn_3D k θ hX (Fin.elim0 : Fin 0 → Set R3)
      (fun j => Fin.elim0 j) hR hXsub hunit0
  have hu_eq_res : u = resolventTotalField (S 0) η := by
    refine resolventTotalField_unique (S 0) hunit0 ?_
    change u = incidentPlaneWave k θ X + (S 0).G η u
    rw [hG0, ← hu, sub_add_cancel]
  let u_fam : ℝ → LInfR3 X := fun γ => resolventTotalField (S γ) η
  have hu_lim : Tendsto u_fam (𝓝[>] 0) (𝓝 u) := by
    rw [hu_eq_res]
    exact hu_lim_Ici.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  have hLHS_lim : Tendsto (fun γ : ℝ => (farFieldAmplitude3D k η (u_fam γ) θ).im) (𝓝[>] 0)
      (𝓝 (farFieldAmplitude3D k η u θ).im) :=
    Complex.continuous_im.continuousAt.tendsto.comp
      (tendsto_farFieldAmplitude3D_of_tendsto k θ hXsub η hu_lim)
  have hAbs_lim : Tendsto (fun γ : ℝ => ∫ y in X, ((η : L2R 3) y).im * ‖u_fam γ y‖ ^ 2) (𝓝[>] 0)
      (𝓝 (∫ y in X, ((η : L2R 3) y).im * ‖u y‖ ^ 2)) :=
    tendsto_absorption_integral_of_tendsto hXsub η hu_lim
  have hRad_lim := tendsto_lorentzian_rad_term_of_tendsto hk hX hXsub η hu_lim
  -- Combine via `tendsto_nhds_unique` using `dampedHelmholtz_energy_dissipation_identity`
  have hRHS_lim : Tendsto (fun γ : ℝ =>
        k ^ 2 / (4 * Real.pi) * (∫ y in X, ((η : L2R 3) y).im * ‖u_fam γ y‖ ^ 2) +
          k ^ 4 / (4 * Real.pi) *
            (∫ ξ : R3, lorentzianEwaldKernel k γ ‖ξ‖ *
              ‖𝓕 (scatteredSourceFun 0 0 η (u_fam γ)) ξ‖ ^ 2)) (𝓝[>] 0)
      (𝓝 (k ^ 2 / (4 * Real.pi) * (∫ y in X, ((η : L2R 3) y).im * ‖u y‖ ^ 2) +
        k / (4 * Real.pi) *
          (∫ ω : Metric.sphere (0 : R3) 1, ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2
            ∂((volume : Measure R3).toSphere)))) :=
    (hAbs_lim.const_mul (k ^ 2 / (4 * Real.pi))).add hRad_lim
  have hEq_ev : (fun γ : ℝ => (farFieldAmplitude3D k η (u_fam γ) θ).im) =ᶠ[𝓝[>] 0]
      (fun γ : ℝ =>
        k ^ 2 / (4 * Real.pi) * (∫ y in X, ((η : L2R 3) y).im * ‖u_fam γ y‖ ^ 2) +
          k ^ 4 / (4 * Real.pi) *
            (∫ ξ : R3, lorentzianEwaldKernel k γ ‖ξ‖ *
              ‖𝓕 (scatteredSourceFun 0 0 η (u_fam γ)) ξ‖ ^ 2)) := by
    have hlt : ∀ᶠ γ : ℝ in 𝓝[>] 0, γ < γ₀ := nhdsWithin_le_nhds (Iio_mem_nhds hγ0_pos)
    filter_upwards [self_mem_nhdsWithin, hlt] with γ hγ hγlt
    have hγ_pos : 0 < γ := hγ
    have huγ_eq : u_fam γ - dampedAbsorptionVolumeBilin3D k hX hR hXsub γ k η (u_fam γ) =
        incidentPlaneWave k θ X :=
      sub_eq_of_eq_add
        (resolventTotalField_lippmannSchwinger (S γ) (hunit_Icc γ ⟨hγ_pos.le, hγlt.le⟩))
    exact (dampedHelmholtz_energy_dissipation_identity hk hγ_pos θ hR hXsub η (u_fam γ) huγ_eq).2
  exact tendsto_nhds_unique hLHS_lim (hRHS_lim.congr' hEq_ev.symm)

/-- **Exact Nonlinear 3D Lossless Optical Theorem (ZERO Born Smallness!):**
for EVERY real-valued (`Im η = 0` a.e. on `X`) arbitrarily strong non-resonant contrast `η`,
$$\operatorname{Im} A_\infty(\theta;\, \theta)
  = \frac{k}{4\pi} \int_{S^2} |A_\infty(\omega;\, \theta)|^2\,d\sigma(\omega).$$ -/
theorem optical_theorem_lossless_3D {k : ℝ} (hk : 0 < k) (θ : R3) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX} (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η))
    (hreal : ∀ᵐ y ∂((volume : Measure R3).restrict X), ((η : L2R 3) y).im = 0)
    {u : LInfR3 X}
    (hu : u - helmholtzVolumeBilin k hX hR hXsub η u = incidentPlaneWave k θ X) :
    (farFieldAmplitude3D k η u θ).im =
      k / (4 * Real.pi) *
        (∫ ω : Metric.sphere (0 : R3) 1, ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2
          ∂((volume : Measure R3).toSphere)) := by
  have hgen := generalized_optical_theorem_3D hk θ hX hR hXsub hunit hu
  have hzero : ∫ y in X, ((η : L2R 3) y).im * ‖u y‖ ^ 2 = 0 := by
    have hae : (fun y : R3 => ((η : L2R 3) y).im * ‖u y‖ ^ 2) =ᵐ[(volume : Measure R3).restrict X]
        fun _ => (0 : ℝ) := by
      filter_upwards [hreal] with y hy
      rw [hy, zero_mul]
    rw [integral_congr_ae hae, integral_zero]
  rw [hgen, hzero, mul_zero, zero_add]

/-- **Forward Extinction Controls Total Nonlinear 3D Scattering (`Im η ≥ 0`):**
for EVERY passive non-resonant contrast `η` (`0 ≤ Im η` a.e. on `X`, ZERO Born smallness!):
1. `0 ≤ (farFieldAmplitude3D k η u θ).im`,
2. `(k / (4 π)) ∫_{S²} |A_∞(ω; θ)|² dσ(ω) ≤ (farFieldAmplitude3D k η u θ).im`, and
3. `(farFieldAmplitude3D k η u θ).im = 0 → ∀ ω : R3, ‖ω‖ = 1 → farFieldAmplitude3D k η u ω = 0`! -/
theorem forward_extinction_controls_total_scattering_3D {k : ℝ} (hk : 0 < k) (θ : R3) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX} (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η))
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im)
    {u : LInfR3 X}
    (hu : u - helmholtzVolumeBilin k hX hR hXsub η u = incidentPlaneWave k θ X) :
    0 ≤ (farFieldAmplitude3D k η u θ).im ∧
      k / (4 * Real.pi) *
          (∫ ω : Metric.sphere (0 : R3) 1, ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2
            ∂((volume : Measure R3).toSphere)) ≤
        (farFieldAmplitude3D k η u θ).im ∧
      ((farFieldAmplitude3D k η u θ).im = 0 →
        ∀ ω : R3, ‖ω‖ = 1 → farFieldAmplitude3D k η u ω = 0) := by
  have hgen := generalized_optical_theorem_3D hk θ hX hR hXsub hunit hu
  have habs_nn : 0 ≤ ∫ y in X, ((η : L2R 3) y).im * ‖u y‖ ^ 2 := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hpassive] with y hy
    exact mul_nonneg hy (sq_nonneg _)
  have hrad_nn : 0 ≤ ∫ ω : Metric.sphere (0 : R3) 1, ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2
      ∂((volume : Measure R3).toSphere) :=
    integral_nonneg fun _ => sq_nonneg _
  have hterm1_nn : 0 ≤ k ^ 2 / (4 * Real.pi) * (∫ y in X, ((η : L2R 3) y).im * ‖u y‖ ^ 2) :=
    mul_nonneg (by positivity) habs_nn
  have hterm2_nn : 0 ≤ k / (4 * Real.pi) *
      (∫ ω : Metric.sphere (0 : R3) 1, ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2
        ∂((volume : Measure R3).toSphere)) :=
    mul_nonneg (by positivity) hrad_nn
  refine ⟨by linarith only [hgen, hterm1_nn, hterm2_nn],
    by linarith only [hgen, hterm1_nn], fun hzero ω hω => ?_⟩
  have hrad_zero : ∫ ω' : Metric.sphere (0 : R3) 1, ‖farFieldAmplitude3D k η u (ω' : R3)‖ ^ 2
      ∂((volume : Measure R3).toSphere) = 0 := by
    have hmul_zero : k / (4 * Real.pi) *
        (∫ ω' : Metric.sphere (0 : R3) 1, ‖farFieldAmplitude3D k η u (ω' : R3)‖ ^ 2
          ∂((volume : Measure R3).toSphere)) = 0 := by
      linarith only [hgen, hzero, hterm1_nn, hterm2_nn]
    exact (mul_eq_zero.mp hmul_zero).resolve_left (by positivity)
  have hcont_sq : Continuous (fun ω' : Metric.sphere (0 : R3) 1 =>
      ‖farFieldAmplitude3D k η u (ω' : R3)‖ ^ 2) :=
    ((continuous_farFieldAmplitude3D k hXsub η u).comp continuous_subtype_val).norm.pow 2
  have hint_sq : Integrable (fun ω' : Metric.sphere (0 : R3) 1 =>
      ‖farFieldAmplitude3D k η u (ω' : R3)‖ ^ 2) ((volume : Measure R3).toSphere) := by
    let M_src : ℝ := ∫ x : R3, ‖scatteredSourceFun 0 0 η u x‖
    refine (integrable_const ((k ^ 2 / (4 * Real.pi) * M_src) ^ 2)).mono'
      hcont_sq.aestronglyMeasurable (Eventually.of_forall fun ω' => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), farFieldAmplitude3D_eq_fourier_zero k (ω' : R3) η u,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (norm_fourier_le_integral_norm _) (by positivity)) 2
  have hae_zero : (fun ω' : Metric.sphere (0 : R3) 1 =>
      ‖farFieldAmplitude3D k η u (ω' : R3)‖ ^ 2) =ᵐ[(volume : Measure R3).toSphere] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint_sq).mp hrad_zero
  have hall_zero : (fun ω' : Metric.sphere (0 : R3) 1 =>
      ‖farFieldAmplitude3D k η u (ω' : R3)‖ ^ 2) = (0 : Metric.sphere (0 : R3) 1 → ℝ) :=
    (hcont_sq.ae_eq_iff_eq ((volume : Measure R3).toSphere) continuous_const).mp hae_zero
  have hpt := congrFun hall_zero ⟨ω, mem_sphere_zero_iff_norm.mpr hω⟩
  change ‖farFieldAmplitude3D k η u ω‖ ^ 2 = 0 at hpt
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hpt)

/-- **Non-Existence of Invisible Strictly Absorbing 3D Scatterers (ZERO Born Smallness!):**
for EVERY wavenumber `k > 0`, incident direction `θ : R3`, positive-measure bounded measurable
support `X ⊆ closedBall 0 R` (`volume X ≠ 0`), and EVERY arbitrarily strong non-resonant strictly
absorbing contrast `η` (`0 < Im η` a.e. on `X`), proves STRICTLY POSITIVE forward extinction:
$$0 < \operatorname{Im} A_\infty(\theta;\, \theta) \quad \text{and hence} \quad
  A_\infty(\theta;\, \theta) \ne 0.$$ -/
theorem no_invisible_absorbing_scatterer_3D {k : ℝ} (hk : 0 < k) (θ : R3) {X : Set R3}
    (hX : MeasurableSet X) (hXpos : (volume : Measure R3) X ≠ 0) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η : SupportedL2 X hX}
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η))
    (habsorb : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 < ((η : L2R 3) y).im)
    {u : LInfR3 X}
    (hu : u - helmholtzVolumeBilin k hX hR hXsub η u = incidentPlaneWave k θ X) :
    0 < (farFieldAmplitude3D k η u θ).im ∧ farFieldAmplitude3D k η u θ ≠ 0 := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hpassive : ∀ᵐ y ∂μX, 0 ≤ ((η : L2R 3) y).im := by
    filter_upwards [habsorb] with y hy; exact hy.le
  have hgen := generalized_optical_theorem_3D hk θ hX hR hXsub hunit hu
  have hnn := (forward_extinction_controls_total_scattering_3D hk θ hX hR hXsub hunit hpassive hu).1
  suffices hpos : 0 < (farFieldAmplitude3D k η u θ).im by
    refine ⟨hpos, fun h0 => ?_⟩
    rw [h0, Complex.zero_im] at hpos
    exact lt_irrefl 0 hpos
  by_contra hnotpos
  have hzero : (farFieldAmplitude3D k η u θ).im = 0 := le_antisymm (not_lt.mp hnotpos) hnn
  have habs_nn : 0 ≤ ∫ y in X, ((η : L2R 3) y).im * ‖u y‖ ^ 2 := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hpassive] with y hy; exact mul_nonneg hy (sq_nonneg _)
  have hrad_nn : 0 ≤ k / (4 * Real.pi) *
      (∫ ω : Metric.sphere (0 : R3) 1, ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2
        ∂((volume : Measure R3).toSphere)) :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  have habs_zero : ∫ y in X, ((η : L2R 3) y).im * ‖u y‖ ^ 2 = 0 := by
    have h1 : k ^ 2 / (4 * Real.pi) * (∫ y in X, ((η : L2R 3) y).im * ‖u y‖ ^ 2) = 0 := by
      have hterm1_nn : 0 ≤ k ^ 2 / (4 * Real.pi) * (∫ y in X, ((η : L2R 3) y).im * ‖u y‖ ^ 2) :=
        mul_nonneg (by positivity) habs_nn
      linarith only [hgen, hzero, hterm1_nn, hrad_nn]
    exact (mul_eq_zero.mp h1).resolve_left (by positivity)
  have hae_prod_zero : (fun y : R3 => ((η : L2R 3) y).im * ‖u y‖ ^ 2) =ᵐ[μX] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (by filter_upwards [hpassive] with y hy; exact mul_nonneg hy (sq_nonneg _))
      (integrable_im_eta_mul_norm_sq hXsub η u)).mp habs_zero
  have hu_ae_zero : (u : R3 → ℂ) =ᵐ[μX] 0 := by
    filter_upwards [habsorb, hae_prod_zero] with y hy_pos hy_zero
    change ((η : L2R 3) y).im * ‖u y‖ ^ 2 = 0 at hy_zero
    have hsq0 : ‖u y‖ ^ 2 = 0 := (mul_eq_zero.mp hy_zero).resolve_left hy_pos.ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hu_eq_zero : u = 0 := by
    apply Lp.ext
    filter_upwards [hu_ae_zero, Lp.coeFn_zero ℂ ⊤ μX] with y hy h0
    rw [hy, h0]
  rw [hu_eq_zero, map_zero, sub_zero] at hu
  have hpw_zero : ∀ᵐ y ∂μX, planeWaveFun k θ y = 0 := by
    filter_upwards [incidentPlaneWave_coeFn k θ X, Lp.coeFn_zero ℂ ⊤ μX] with y hy h0
    rw [← hu] at hy
    rw [← hy, h0]; rfl
  have hμX_ne : μX ≠ 0 := by
    intro h0
    have h1 : μX Set.univ = 0 := by rw [h0]; rfl
    rw [Measure.restrict_apply_univ] at h1
    exact hXpos h1
  have : (ae μX).NeBot := ae_neBot.mpr hμX_ne
  obtain ⟨y, hy⟩ := hpw_zero.exists
  have hnorm1 : ‖planeWaveFun k θ y‖ = 1 := norm_planeWaveFun k θ y
  rw [hy, norm_zero] at hnorm1
  exact zero_ne_one hnorm1

/-- **Non-Existence of Invisible Non-Zero Passive-Absorbing 3D Scatterers (ZERO Born Smallness!):**
for EVERY wavenumber `k > 0`, incident direction `θ : R3`, bounded measurable `X ⊆ closedBall 0 R`,
and EVERY non-zero non-resonant contrast `η ≠ 0` satisfying `0 ≤ Im η` a.e. and
`(Im η = 0 → η = 0)` a.e. on `X` (covering ALL purely absorbing `η = i σ` and ALL passive-quadrant
`η = (-a + i b) σ`, including piecewise-supported contrasts!), proves STRICTLY POSITIVE forward
extinction `0 < (farFieldAmplitude3D k η u θ).im` (and `farFieldAmplitude3D k η u θ ≠ 0`)! -/
theorem no_invisible_passive_absorbing_scatterer_of_ne_zero_3D {k : ℝ} (hk : 0 < k) (θ : R3)
    {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η : SupportedL2 X hX} (hη_ne : η ≠ 0)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η))
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im)
    (him_zero_imp : ∀ᵐ y ∂((volume : Measure R3).restrict X),
      ((η : L2R 3) y).im = 0 → (η : L2R 3) y = 0)
    {u : LInfR3 X}
    (hu : u - helmholtzVolumeBilin k hX hR hXsub η u = incidentPlaneWave k θ X) :
    0 < (farFieldAmplitude3D k η u θ).im ∧ farFieldAmplitude3D k η u θ ≠ 0 := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hgen := generalized_optical_theorem_3D hk θ hX hR hXsub hunit hu
  have hnn := (forward_extinction_controls_total_scattering_3D hk θ hX hR hXsub hunit hpassive hu).1
  suffices hpos : 0 < (farFieldAmplitude3D k η u θ).im by
    refine ⟨hpos, fun h0 => ?_⟩
    rw [h0, Complex.zero_im] at hpos
    exact lt_irrefl 0 hpos
  by_contra hnotpos
  have hzero : (farFieldAmplitude3D k η u θ).im = 0 := le_antisymm (not_lt.mp hnotpos) hnn
  have habs_nn : 0 ≤ ∫ y in X, ((η : L2R 3) y).im * ‖u y‖ ^ 2 := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hpassive] with y hy; exact mul_nonneg hy (sq_nonneg _)
  have hrad_nn : 0 ≤ k / (4 * Real.pi) *
      (∫ ω : Metric.sphere (0 : R3) 1, ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2
        ∂((volume : Measure R3).toSphere)) :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  have habs_zero : ∫ y in X, ((η : L2R 3) y).im * ‖u y‖ ^ 2 = 0 := by
    have h1 : k ^ 2 / (4 * Real.pi) * (∫ y in X, ((η : L2R 3) y).im * ‖u y‖ ^ 2) = 0 := by
      have hterm1_nn : 0 ≤ k ^ 2 / (4 * Real.pi) * (∫ y in X, ((η : L2R 3) y).im * ‖u y‖ ^ 2) :=
        mul_nonneg (by positivity) habs_nn
      linarith only [hgen, hzero, hterm1_nn, hrad_nn]
    exact (mul_eq_zero.mp h1).resolve_left (by positivity)
  have hae_prod_zero : (fun y : R3 => ((η : L2R 3) y).im * ‖u y‖ ^ 2) =ᵐ[μX] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (by filter_upwards [hpassive] with y hy; exact mul_nonneg hy (sq_nonneg _))
      (integrable_im_eta_mul_norm_sq hXsub η u)).mp habs_zero
  have hηu_ae_zero : ∀ᵐ y ∂μX, (η : L2R 3) y * u y = 0 := by
    filter_upwards [hae_prod_zero, him_zero_imp] with y hy_zero himp
    change ((η : L2R 3) y).im * ‖u y‖ ^ 2 = 0 at hy_zero
    rcases mul_eq_zero.mp hy_zero with him0 | hsq0
    · rw [himp him0, zero_mul]
    · rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0), mul_zero]
  have hG_zero : helmholtzVolumeBilin k hX hR hXsub η u = 0 := by
    rw [← dampedAbsorptionVolumeBilin3D_zero_eq_helmholtz k hX hR hXsub]
    apply Lp.ext
    filter_upwards [dampedAbsorptionVolumeBilin3D_apply_coeFn k hX hR hXsub 0 k η u,
      Lp.coeFn_zero ℂ ⊤ μX] with x hx h0
    rw [hx, h0]
    unfold dampedAbsorptionVolumeRaw
    have hint0 : ∫ y in X, dampedAbsorptionGreen3D k 0 (x - y) * ((η : L2R 3) y * u y) = 0 := by
      have hae0 :
          (fun y : R3 => dampedAbsorptionGreen3D k 0 (x - y) * ((η : L2R 3) y * u y)) =ᵐ[μX]
            fun _ => (0 : ℂ) := by
        filter_upwards [hηu_ae_zero] with y hy
        rw [hy, mul_zero]
      rw [integral_congr_ae hae0, integral_zero]
    rw [hint0, mul_zero]; rfl
  rw [hG_zero, sub_zero] at hu
  have hη_ae_X : ∀ᵐ y ∂μX, (η : L2R 3) y = 0 := by
    filter_upwards [hae_prod_zero, him_zero_imp, incidentPlaneWave_coeFn k θ X] with y hy_zero
      himp hpw
    change ((η : L2R 3) y).im * ‖u y‖ ^ 2 = 0 at hy_zero
    rw [hu, hpw, norm_planeWaveFun, one_pow, mul_one] at hy_zero
    exact himp hy_zero
  have hη_zero_L2 : (η : L2R 3) = 0 := by
    have hsp : spatialProj X hX (η : L2R 3) = (η : L2R 3) := (mem_supportedL2_iff X hX _).mp η.2
    have hη_ae_all : ∀ᵐ y ∂(volume : Measure R3), y ∈ X → (η : L2R 3) y = 0 :=
      (ae_restrict_iff' hX).mp hη_ae_X
    apply Lp.ext
    filter_upwards [spatialProj_coeFn X hX (η : L2R 3), hη_ae_all,
      Lp.coeFn_zero ℂ 2 (volume : Measure R3)] with y hsp_y hyX h0
    rw [hsp] at hsp_y
    rw [hsp_y, h0]
    by_cases hy : y ∈ X
    · simp [hy, hyX hy]
    · simp [hy]
  exact hη_ne (Subtype.ext hη_zero_L2)

end GeneralizedOpticalTheoremAndNoInvisibility

end MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND


