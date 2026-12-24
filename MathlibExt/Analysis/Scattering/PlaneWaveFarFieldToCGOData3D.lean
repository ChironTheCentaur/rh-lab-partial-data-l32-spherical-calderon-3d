/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND
public import MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D

/-!
# Physical Plane-Wave Far-Field Data to CGO Data (3D): the Ramm–Novikov Orthogonality Step

The master theorem of closed-form diffraction tomography compares far fields of **complex
geometrical optics (CGO)** incident waves (`physical_farField_cgo_global_uniqueness_3D`). A
physical experiment measures far fields of **real plane waves** `e^{i k ⟨x, θ⟩}`, `θ ∈ S²`. This
file proves the part of the plane-wave-to-CGO reduction (Novikov 1988, Ramm 1988, Nachman 1988)
that needs no Rellich lemma, and isolates the remaining analytic input as one named `Prop`.

## Main results

1. **Two-contrast volume symmetry (`integral_dampedAbsorptionVolumeRaw_symm_two`):**
   `∫_X (G η₂ u₂)(x) η₁(x) u₁(x) dx = ∫_X (G η₁ u₁)(x) η₂(x) u₂(x) dx` for two different
   contrasts, by Fubini and `G(x - y) = G(y - x)` (Step 48 proves the one-contrast case).
2. **Ramm–Alessandrini plane-wave identity (`planeWave_two_contrast_identity`,
   `farField_two_contrast_identity`):** for the Lippmann–Schwinger total field `u₁` of `η₁`
   (incident `e^{i k ⟨·, θ⟩}`) and `u₂` of `η₂` (incident `e^{-i k ⟨·, ω⟩}`),
   $$A_{\eta_1}(\omega; \theta) - A_{\eta_2}(-\theta; -\omega)
     = \frac{k^2}{4\pi} \int_X u_2\,(\eta_1 - \eta_2)\,u_1\,dy.$$
3. **Plane-wave data give orthogonality (`planeWave_orthogonality_of_farField_eq`):** if `η₁`,
   `η₂` have equal far fields `A(ω; θ)` for all `θ, ω ∈ S²` at one `k ≠ 0`, then
   `∫_X u₂^ω (η₁ - η₂) u₁^θ = 0` for all `θ, ω ∈ S²` (reciprocity of Step 48 closes the
   direction swap).
4. **Herglotz and closure extension (`orthogonality_on_planeWaveClosure`):** the orthogonality
   extends to the total fields of **every** incident field in the `L^∞(X)`-closure of the span of
   unit plane waves (all finite Herglotz superpositions `herglotzWaveLInf` included), through a
   continuous bilinear pairing.
5. **Conditional uniqueness and CGO data (`planeWave_farField_uniqueness_of_propertyC`,
   `planeWave_farField_determines_cgo_data`):** with Ramm's completeness of products of
   scattering solutions (`RammPropertyC`) as the one named hypothesis, physical plane-wave
   far-field data determine `η ∈ L^∞(X)`, hence all CGO data `t_η(ξ, k, s)` of the master theorem.

## Honest scope

`RammPropertyC` is NOT proved here. Its classical proof needs the Rellich lemma for general
radiating fields, unique continuation, Runge density of scattering solutions in local solutions,
and Sylvester–Uhlmann CGO products; it is the remaining gap of this link.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND
open MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D

/-! ### Section 1: Two-contrast bilinear symmetry of the volume potential -/

section TwoContrastSymmetry

theorem integral_norm_dampedAbsorptionGreen3D_mul_le_two (k γ : ℝ) {X : Set R3}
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

/-- **Two-contrast complex bilinear symmetry of the 3D volume potential:**
`∫_X (G η₂ u₂)(x) · η₁(x) u₁(x) dx = ∫_X (G η₁ u₁)(x) · η₂(x) u₂(x) dx` for EVERY pair of
contrasts `η₁, η₂` and fields `u₁, u₂` (damped or undamped kernel, any `k, γ, ω`). -/
theorem integral_dampedAbsorptionVolumeRaw_symm_two (k γ ω : ℝ) {X : Set R3}
    {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η₁ η₂ : SupportedL2 X hX) (u₁ u₂ : LInfR3 X) :
    ∫ x in X, dampedAbsorptionVolumeRaw k γ ω η₂ u₂ x * ((η₁ : L2R 3) x * u₁ x) =
      ∫ x in X, dampedAbsorptionVolumeRaw k γ ω η₁ u₁ x * ((η₂ : L2R 3) x * u₂ x) := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have hρ₂_int : Integrable (fun y : R3 => (η₂ : L2R 3) y * u₂ y) μX :=
    (integrable_eta_mul_u_X hXfin η₂ u₂).1
  have hρ₁_int : Integrable (fun x : R3 => (η₁ : L2R 3) x * u₁ x) μX :=
    (integrable_eta_mul_u_X hXfin η₁ u₁).1
  let K : R3 × R3 → ℂ := fun p =>
    dampedAbsorptionGreen3D k γ (p.1 - p.2) *
      (((η₂ : L2R 3) p.2 * u₂ p.2) * ((η₁ : L2R 3) p.1 * u₁ p.1))
  have hK_meas : AEStronglyMeasurable K (μX.prod μX) := by
    have h1 : AEStronglyMeasurable (fun p : R3 × R3 => dampedAbsorptionGreen3D k γ (p.1 - p.2))
        (μX.prod μX) :=
      ((measurable_dampedAbsorptionGreen3D k γ).comp
        (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun p : R3 × R3 => (η₂ : L2R 3) p.2 * u₂ p.2)
        (μX.prod μX) :=
      hρ₂_int.aestronglyMeasurable.comp_snd
    have h3 : AEStronglyMeasurable (fun p : R3 × R3 => (η₁ : L2R 3) p.1 * u₁ p.1)
        (μX.prod μX) :=
      hρ₁_int.aestronglyMeasurable.comp_fst
    exact h1.mul (h2.mul h3)
  have hK_int : Integrable K (μX.prod μX) := by
    rw [integrable_prod_iff hK_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem hX] with x hx
      have h1 := ((integrable_dampedAbsorptionGreen3D_mul k γ hR hXsub η₂ u₂ hx).1.mul_const
        ((η₁ : L2R 3) x * u₁ x))
      refine h1.congr (Eventually.of_forall fun y => ?_)
      dsimp only [K]; ring
    · have hmeas_x : AEStronglyMeasurable (fun x : R3 => ∫ y, ‖K (x, y)‖ ∂μX) μX :=
        hK_meas.norm.integral_prod_right'
      refine (hρ₁_int.norm.const_mul (Real.sqrt (R / (2 * Real.pi)) * ‖η₂‖ * ‖u₂‖)).mono'
        hmeas_x ?_
      filter_upwards [ae_restrict_mem hX] with x hx
      have hpull : ∫ y, ‖K (x, y)‖ ∂μX =
          (∫ y in X, ‖dampedAbsorptionGreen3D k γ (x - y) * ((η₂ : L2R 3) y * u₂ y)‖) *
            ‖(η₁ : L2R 3) x * u₁ x‖ := by
        rw [← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only [K]; simp only [norm_mul]; ring
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), hpull]
      exact mul_le_mul_of_nonneg_right
        (integral_norm_dampedAbsorptionGreen3D_mul_le_two k γ hR hXsub η₂ u₂ hx) (norm_nonneg _)
  have hL : ∫ x in X, dampedAbsorptionVolumeRaw k γ ω η₂ u₂ x * ((η₁ : L2R 3) x * u₁ x) =
      ((ω ^ 2 : ℝ) : ℂ) * ∫ x, ∫ y, K (x, y) ∂μX ∂μX := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    unfold dampedAbsorptionVolumeRaw
    rw [mul_assoc, ← integral_mul_const]
    congr 2; ext y; dsimp only [K]; ring
  have hR_eq : ∫ x in X, dampedAbsorptionVolumeRaw k γ ω η₁ u₁ x * ((η₂ : L2R 3) x * u₂ x) =
      ((ω ^ 2 : ℝ) : ℂ) * ∫ y, ∫ x, K (x, y) ∂μX ∂μX := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    unfold dampedAbsorptionVolumeRaw
    rw [mul_assoc, ← integral_mul_const]
    congr 2; ext x; dsimp only [K]
    rw [dampedAbsorptionGreen3D_sub_swap k γ y x]; ring
  rw [hL, hR_eq, integral_integral_swap hK_int]

end TwoContrastSymmetry

/-! ### Section 2: Ramm–Alessandrini plane-wave identity -/

section PlaneWaveIdentity

theorem integrable_lInf_mul_eta_mul {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (v : LInfR3 X) (η : SupportedL2 X hX)
    (w : LInfR3 X) :
    Integrable (fun y : R3 => v y * ((η : L2R 3) y * w y)) ((volume : Measure R3).restrict X) := by
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have hρ := (integrable_eta_mul_u_X hXfin η w).1
  refine (hρ.norm.const_mul ‖v‖).mono'
    ((Lp.aestronglyMeasurable v).mul hρ.aestronglyMeasurable) ?_
  filter_upwards [ae_norm_lInfR3_le_self v] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)

theorem integrable_dampedAbsorptionVolumeRaw_mul {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k γ ω : ℝ)
    (η' : SupportedL2 X hX) (v : LInfR3 X) (η : SupportedL2 X hX) (w : LInfR3 X) :
    Integrable (fun y : R3 => dampedAbsorptionVolumeRaw k γ ω η' v y * ((η : L2R 3) y * w y))
      ((volume : Measure R3).restrict X) := by
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have hρ := (integrable_eta_mul_u_X hXfin η w).1
  refine (hρ.norm.const_mul (ω ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η'‖ * ‖v‖)).mono'
    ((aestronglyMeasurable_dampedAbsorptionVolumeRaw k γ ω η' v).mul
      hρ.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hX] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    (dampedAbsorptionVolumeRaw_norm_le k γ ω hR hXsub η' v hy) (norm_nonneg _)

/-- Pointwise form of the contrast difference inside the pairing integral. -/
theorem integral_mul_sub_contrast {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η₁ η₂ : SupportedL2 X hX) (u₁ u₂ : LInfR3 X) :
    ∫ y in X, u₂ y * (((η₁ - η₂ : SupportedL2 X hX) : L2R 3) y * u₁ y) =
      (∫ y in X, u₂ y * ((η₁ : L2R 3) y * u₁ y)) -
        ∫ y in X, u₁ y * ((η₂ : L2R 3) y * u₂ y) := by
  rw [← integral_sub (integrable_lInf_mul_eta_mul hXsub u₂ η₁ u₁)
    (integrable_lInf_mul_eta_mul hXsub u₁ η₂ u₂)]
  refine integral_congr_ae ?_
  have hsub : (((η₁ - η₂ : SupportedL2 X hX) : L2R 3) : R3 → ℂ) =ᵐ[volume]
      ((η₁ : L2R 3) : R3 → ℂ) - ((η₂ : L2R 3) : R3 → ℂ) := by
    rw [Submodule.coe_sub]
    exact Lp.coeFn_sub _ _
  filter_upwards [ae_restrict_of_ae hsub] with y hy
  rw [hy, Pi.sub_apply]; ring

/-- **Ramm–Alessandrini two-contrast plane-wave identity (damped or undamped kernel):**
if `u₁ - G η₁ u₁ = e^{i k ⟨·, θ⟩}` and `u₂ - G η₂ u₂ = e^{-i k ⟨·, ω⟩}`, then
`∫ e^{-i k ⟨y, ω⟩} η₁ u₁ - ∫ e^{i k ⟨y, θ⟩} η₂ u₂ = ∫ u₂ (η₁ - η₂) u₁`. -/
theorem planeWave_two_contrast_identity (k γ ω_s : ℝ) (θ ω : R3) {X : Set R3}
    {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η₁ η₂ : SupportedL2 X hX) (u₁ u₂ : LInfR3 X)
    (hu₁ : u₁ - dampedAbsorptionVolumeBilin3D k hX hR hXsub γ ω_s η₁ u₁ =
      incidentPlaneWave k θ X)
    (hu₂ : u₂ - dampedAbsorptionVolumeBilin3D k hX hR hXsub γ ω_s η₂ u₂ =
      incidentPlaneWave k (-ω) X) :
    (∫ y in X, Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * ((η₁ : L2R 3) y * u₁ y)) -
      ∫ y in X, Complex.exp (Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ)) * ((η₂ : L2R 3) y * u₂ y) =
    ∫ y in X, u₂ y * (((η₁ - η₂ : SupportedL2 X hX) : L2R 3) y * u₁ y) := by
  have hlhs :
      ∫ y in X, Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * ((η₁ : L2R 3) y * u₁ y) =
      (∫ y in X, u₂ y * ((η₁ : L2R 3) y * u₁ y)) -
        ∫ y in X, dampedAbsorptionVolumeRaw k γ ω_s η₂ u₂ y * ((η₁ : L2R 3) y * u₁ y) := by
    rw [← integral_sub (integrable_lInf_mul_eta_mul hXsub u₂ η₁ u₁)
      (integrable_dampedAbsorptionVolumeRaw_mul hR hXsub k γ ω_s η₂ u₂ η₁ u₁)]
    refine integral_congr_ae ?_
    have hsub := Lp.coeFn_sub u₂ (dampedAbsorptionVolumeBilin3D k hX hR hXsub γ ω_s η₂ u₂)
    rw [hu₂] at hsub
    filter_upwards [incidentPlaneWave_coeFn k (-ω) X, hsub,
      dampedAbsorptionVolumeBilin3D_apply_coeFn k hX hR hXsub γ ω_s η₂ u₂] with y hpw hls hraw
    have hexp : Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) = planeWaveFun k (-ω) y := by
      unfold planeWaveFun
      rw [inner_neg_right, Complex.ofReal_neg]; congr 1; ring
    rw [hexp, ← hpw, hls, Pi.sub_apply, hraw]; ring
  have hrhs :
      ∫ y in X, Complex.exp (Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ)) * ((η₂ : L2R 3) y * u₂ y) =
      (∫ y in X, u₁ y * ((η₂ : L2R 3) y * u₂ y)) -
        ∫ y in X, dampedAbsorptionVolumeRaw k γ ω_s η₁ u₁ y * ((η₂ : L2R 3) y * u₂ y) := by
    rw [← integral_sub (integrable_lInf_mul_eta_mul hXsub u₁ η₂ u₂)
      (integrable_dampedAbsorptionVolumeRaw_mul hR hXsub k γ ω_s η₁ u₁ η₂ u₂)]
    refine integral_congr_ae ?_
    have hsub := Lp.coeFn_sub u₁ (dampedAbsorptionVolumeBilin3D k hX hR hXsub γ ω_s η₁ u₁)
    rw [hu₁] at hsub
    filter_upwards [incidentPlaneWave_coeFn k θ X, hsub,
      dampedAbsorptionVolumeBilin3D_apply_coeFn k hX hR hXsub γ ω_s η₁ u₁] with y hpw hls hraw
    have hexp : Complex.exp (Complex.I * (k : ℂ) * (⟪y, θ⟫ : ℂ)) = planeWaveFun k θ y := rfl
    rw [hexp, ← hpw, hls, Pi.sub_apply, hraw]; ring
  rw [hlhs, hrhs, integral_dampedAbsorptionVolumeRaw_symm_two k γ ω_s hR hXsub η₁ η₂ u₁ u₂,
    integral_mul_sub_contrast hXsub η₁ η₂ u₁ u₂]
  ring

end PlaneWaveIdentity

/-! ### Section 3: Physical far fields: identity, data equality and orthogonality -/

section FarFieldOrthogonality

/-- Lippmann–Schwinger resolvent `(1 - G η)⁻¹` on `L^∞(X)` (the physical total-field map). -/
abbrev lsResolvent (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) :
    LInfR3 X →L[ℂ] LInfR3 X :=
  Ring.inverse (1 - helmholtzVolumeBilin k hX hR hXsub η)

/-- Physical total field `u^θ = (1 - G η)⁻¹ e^{i k ⟨·, θ⟩}` for incident direction `θ`. -/
abbrev totalField (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (θ : R3) : LInfR3 X :=
  lsResolvent k hX hR hXsub η (incidentPlaneWave k θ X)

theorem totalField_ls (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η)) (v : LInfR3 X) :
    lsResolvent k hX hR hXsub η v -
        dampedAbsorptionVolumeBilin3D k hX hR hXsub 0 k η (lsResolvent k hX hR hXsub η v) =
      v := by
  rw [dampedAbsorptionVolumeBilin3D_zero_eq_helmholtz]
  have hmul : (1 - helmholtzVolumeBilin k hX hR hXsub η) * lsResolvent k hX hR hXsub η = 1 :=
    Ring.mul_inverse_cancel _ hunit
  have h1 : (1 - helmholtzVolumeBilin k hX hR hXsub η) (lsResolvent k hX hR hXsub η v) = v := by
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hmul]; rfl
  rw [sub_apply] at h1
  exact h1

/-- **Far-field form of the two-contrast identity:**
`A_{η₁}(ω; θ) - A_{η₂}(-θ; -ω) = (k² / (4π)) ∫_X u₂^{-ω} (η₁ - η₂) u₁^θ`. -/
theorem farField_two_contrast_identity (k : ℝ) (θ ω : R3) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η₁ η₂ : SupportedL2 X hX)
    (hunit₁ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η₁))
    (hunit₂ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η₂)) :
    farFieldAmplitude3D k η₁ (totalField k hX hR hXsub η₁ θ) ω -
        farFieldAmplitude3D k η₂ (totalField k hX hR hXsub η₂ (-ω)) (-θ) =
      ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
        ∫ y in X, totalField k hX hR hXsub η₂ (-ω) y *
          (((η₁ - η₂ : SupportedL2 X hX) : L2R 3) y * totalField k hX hR hXsub η₁ θ y) := by
  have hid := planeWave_two_contrast_identity k 0 k θ ω hR hXsub η₁ η₂
    (totalField k hX hR hXsub η₁ θ) (totalField k hX hR hXsub η₂ (-ω))
    (totalField_ls k hX hR hXsub η₁ hunit₁ _) (totalField_ls k hX hR hXsub η₂ hunit₂ _)
  unfold farFieldAmplitude3D
  rw [← hid, mul_sub]
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [inner_neg_right, Complex.ofReal_neg]
  congr 2; ring

/-- **Physical plane-wave far-field data force the Ramm orthogonality relations:**
if `η₁, η₂` have equal far-field patterns `A(ω; θ)` for ALL incident and observation directions
`θ, ω ∈ S²` at one wavenumber `k ≠ 0` (both non-resonant), then
`∫_X u₂^ω (η₁ - η₂) u₁^θ = 0` for ALL `θ, ω ∈ S²`. -/
theorem planeWave_orthogonality_of_farField_eq {k : ℝ} (hk : k ≠ 0) {X : Set R3}
    {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η₁ η₂ : SupportedL2 X hX)
    (hunit₁ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η₁))
    (hunit₂ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η₂))
    (hdata : ∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
      farFieldAmplitude3D k η₁ (totalField k hX hR hXsub η₁ θ) ω =
        farFieldAmplitude3D k η₂ (totalField k hX hR hXsub η₂ θ) ω)
    (θ ω : R3) (hθ : ‖θ‖ = 1) (hω : ‖ω‖ = 1) :
    ∫ y in X, totalField k hX hR hXsub η₂ ω y *
      (((η₁ - η₂ : SupportedL2 X hX) : L2R 3) y * totalField k hX hR hXsub η₁ θ y) = 0 := by
  have hid := farField_two_contrast_identity k θ (-ω) hR hXsub η₁ η₂ hunit₁ hunit₂
  rw [neg_neg] at hid
  have hrec := farFieldAmplitude3D_reciprocity k θ (-ω) hR hXsub η₂ hunit₂
  rw [neg_neg] at hrec
  have hzero : farFieldAmplitude3D k η₁ (totalField k hX hR hXsub η₁ θ) (-ω) -
      farFieldAmplitude3D k η₂ (totalField k hX hR hXsub η₂ ω) (-θ) = 0 := by
    rw [hdata θ (-ω) hθ (by rw [norm_neg, hω])]
    exact sub_eq_zero.mpr hrec
  rw [hid] at hzero
  have hc : ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) ≠ 0 := by
    have : k ^ 2 / (4 * Real.pi) ≠ 0 := by positivity
    exact_mod_cast this
  exact (mul_eq_zero.mp hzero).resolve_left hc

end FarFieldOrthogonality

/-! ### Section 4: Continuous contrast pairing, Herglotz waves and closure extension -/

section ClosureExtension

variable {X : Set R3} {hX : MeasurableSet X} {R : ℝ}

theorem norm_integral_lInf_mul_eta_mul_le (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (f : SupportedL2 X hX) (a b : LInfR3 X) :
    ‖∫ y in X, a y * ((f : L2R 3) y * b y)‖ ≤
      Real.sqrt (volume X).toReal * ‖f‖ * ‖a‖ * ‖b‖ := by
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have hb := integrable_eta_mul_u_X hXfin f b
  calc ‖∫ y in X, a y * ((f : L2R 3) y * b y)‖
      ≤ ∫ y in X, ‖a y * ((f : L2R 3) y * b y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in X, ‖a‖ * ‖(f : L2R 3) y * b y‖ := by
        refine integral_mono_ae (integrable_lInf_mul_eta_mul hXsub a f b).norm
          (hb.1.norm.const_mul _) ?_
        filter_upwards [ae_norm_lInfR3_le_self a] with y hy
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
    _ = ‖a‖ * ∫ y in X, ‖(f : L2R 3) y * b y‖ := integral_const_mul _ _
    _ ≤ ‖a‖ * (Real.sqrt (volume X).toReal * ‖f‖ * ‖b‖) :=
        mul_le_mul_of_nonneg_left hb.2 (norm_nonneg _)
    _ = Real.sqrt (volume X).toReal * ‖f‖ * ‖a‖ * ‖b‖ := by ring

/-- The continuous bilinear contrast pairing `(a, b) ↦ ∫_X a f b` on `L^∞(X) × L^∞(X)`. -/
def contrastPairing (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (f : SupportedL2 X hX) :
    LInfR3 X →L[ℂ] LInfR3 X →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (fun a b : LInfR3 X => ∫ y in X, a y * ((f : L2R 3) y * b y))
      (fun a₁ a₂ b => by
        rw [← integral_add (integrable_lInf_mul_eta_mul hXsub a₁ f b)
          (integrable_lInf_mul_eta_mul hXsub a₂ f b)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add a₁ a₂] with y hy
        rw [hy, Pi.add_apply]; ring)
      (fun c a b => by
        rw [smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c a] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul]; ring)
      (fun a b₁ b₂ => by
        rw [← integral_add (integrable_lInf_mul_eta_mul hXsub a f b₁)
          (integrable_lInf_mul_eta_mul hXsub a f b₂)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add b₁ b₂] with y hy
        rw [hy, Pi.add_apply]; ring)
      (fun c a b => by
        rw [smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c b] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul]; ring))
    (Real.sqrt (volume X).toReal * ‖f‖)
    (fun a b => norm_integral_lInf_mul_eta_mul_le hXsub f a b)

theorem contrastPairing_apply (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (f : SupportedL2 X hX) (a b : LInfR3 X) :
    contrastPairing hXsub f a b = ∫ y in X, a y * ((f : L2R 3) y * b y) := rfl

/-- A continuous bilinear form vanishing on `A × A'` vanishes on the closures of the spans. -/
theorem bilin_eq_zero_on_closure_span {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (B : E →L[ℂ] F →L[ℂ] ℂ) (A : Set E) (A' : Set F)
    (h : ∀ a ∈ A, ∀ b ∈ A', B a b = 0) :
    ∀ a ∈ (Submodule.span ℂ A).topologicalClosure,
      ∀ b ∈ (Submodule.span ℂ A').topologicalClosure, B a b = 0 := by
  have step1 : ∀ b ∈ A', ∀ a ∈ (Submodule.span ℂ A).topologicalClosure, B a b = 0 := by
    intro b hb
    have hle : Submodule.span ℂ A ≤ LinearMap.ker (B.flip b : E →ₗ[ℂ] ℂ) :=
      Submodule.span_le.mpr fun a ha => by simp [h a ha b hb]
    have hcl := Submodule.topologicalClosure_minimal _ hle (B.flip b).isClosed_ker
    intro a ha
    simpa using hcl ha
  intro a ha
  have hle : Submodule.span ℂ A' ≤ LinearMap.ker (B a : F →ₗ[ℂ] ℂ) :=
    Submodule.span_le.mpr fun b hb => by simp [step1 b hb a ha]
  have hcl := Submodule.topologicalClosure_minimal _ hle (B a).isClosed_ker
  intro b hb
  simpa using hcl hb

/-- The set of unit-direction plane waves `e^{i k ⟨·, θ⟩}`, `θ ∈ S²`, in `L^∞(X)`. -/
def unitPlaneWaves (k : ℝ) (X : Set R3) : Set (LInfR3 X) :=
  {v | ∃ θ : R3, ‖θ‖ = 1 ∧ v = incidentPlaneWave k θ X}

/-- The `L^∞(X)`-closure of the span of unit plane waves (incident fields reachable by
Herglotz superpositions and their uniform limits). -/
def planeWaveClosure (k : ℝ) (X : Set R3) : Submodule ℂ (LInfR3 X) :=
  (Submodule.span ℂ (unitPlaneWaves k X)).topologicalClosure

theorem herglotzWaveLInf_mem_planeWaveClosure {ι : Type*} (S : Finset ι) (k : ℝ) (θ : ι → R3)
    (g : ι → ℂ) (X : Set R3) (hθ : ∀ j ∈ S, ‖θ j‖ = 1) :
    herglotzWaveLInf S k θ g X ∈ planeWaveClosure k X := by
  apply Submodule.le_topologicalClosure
  unfold herglotzWaveLInf
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨θ j, hθ j hj, rfl⟩

/-- **Closure extension of the orthogonality relations:** under equal plane-wave far-field data,
`∫_X (1 - G η₂)⁻¹ v₂ · (η₁ - η₂) · (1 - G η₁)⁻¹ v₁ = 0` for EVERY pair of incident fields
`v₁, v₂` in the `L^∞(X)`-closure of the span of unit plane waves (all Herglotz superpositions
and their uniform limits). -/
theorem orthogonality_on_planeWaveClosure {k : ℝ} (hk : k ≠ 0) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η₁ η₂ : SupportedL2 X hX)
    (hunit₁ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η₁))
    (hunit₂ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η₂))
    (hdata : ∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
      farFieldAmplitude3D k η₁ (totalField k hX hR hXsub η₁ θ) ω =
        farFieldAmplitude3D k η₂ (totalField k hX hR hXsub η₂ θ) ω)
    (v₁ v₂ : LInfR3 X) (hv₁ : v₁ ∈ planeWaveClosure k X) (hv₂ : v₂ ∈ planeWaveClosure k X) :
    ∫ y in X, lsResolvent k hX hR hXsub η₂ v₂ y *
      (((η₁ - η₂ : SupportedL2 X hX) : L2R 3) y * lsResolvent k hX hR hXsub η₁ v₁ y) = 0 := by
  let B : LInfR3 X →L[ℂ] LInfR3 X →L[ℂ] ℂ :=
    (contrastPairing hXsub (η₁ - η₂)).bilinearComp (lsResolvent k hX hR hXsub η₂)
      (lsResolvent k hX hR hXsub η₁)
  have hB : ∀ a b, B a b = ∫ y in X, lsResolvent k hX hR hXsub η₂ a y *
      (((η₁ - η₂ : SupportedL2 X hX) : L2R 3) y * lsResolvent k hX hR hXsub η₁ b y) :=
    fun a b => rfl
  have hgen : ∀ a ∈ unitPlaneWaves k X, ∀ b ∈ unitPlaneWaves k X, B a b = 0 := by
    rintro a ⟨ω, hω, rfl⟩ b ⟨θ, hθ, rfl⟩
    rw [hB]
    exact planeWave_orthogonality_of_farField_eq hk hR hXsub η₁ η₂ hunit₁ hunit₂ hdata
      θ ω hθ hω
  rw [← hB]
  exact bilin_eq_zero_on_closure_span B _ _ hgen v₂ hv₂ v₁ hv₁

end ClosureExtension

/-! ### Section 5: Ramm's Property C (named gap), uniqueness and CGO data -/

section PropertyCAndCGOData

variable {X : Set R3}

/-- **Ramm's Property C for scattering solutions (named hypothesis, NOT proved here):**
the products `u₂^ω · u₁^θ` (`θ, ω ∈ S²`) of the physical total fields of `η₁` and `η₂` are
complete against bounded functions on `X`: a bounded `f` with `∫_X u₂^ω f u₁^θ = 0` for all
`θ, ω ∈ S²` vanishes. (Ramm 1988; equivalently Novikov/Nachman's reduction to CGO data. Its
classical proof uses the Rellich lemma, unique continuation, Runge density and CGO products.) -/
def RammPropertyC (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η₁ η₂ : SupportedL2 X hX) : Prop :=
  ∀ f : LInfR3 X, (∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
    ∫ y in X, totalField k hX hR hXsub η₂ ω y *
      (((lInfToSupportedL2 hX hR hXsub f : SupportedL2 X hX) : L2R 3) y *
        totalField k hX hR hXsub η₁ θ y) = 0) → f = 0

/-- **Physical plane-wave far-field uniqueness from Ramm's Property C (3D):**
two bounded non-resonant contrasts with equal plane-wave far-field patterns on `S² × S²` at one
`k ≠ 0` coincide, given Property C for the pair. -/
theorem planeWave_farField_uniqueness_of_propertyC {k : ℝ} (hk : k ≠ 0)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η₁ η₂ : LInfR3 X)
    (hunit₁ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)))
    (hunit₂ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)))
    (hC : RammPropertyC k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)
      (lInfToSupportedL2 hX hR hXsub η₂))
    (hdata : ∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
      farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω =
        farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω) :
    η₁ = η₂ := by
  have h0 := hC (η₁ - η₂) fun θ ω hθ hω => by
    rw [map_sub]
    exact planeWave_orthogonality_of_farField_eq hk hR hXsub _ _ hunit₁ hunit₂ hdata θ ω hθ hω
  exact sub_eq_zero.mp h0

/-- **Plane-wave far-field data determine the CGO data of the master theorem (3D):**
under Property C, equal physical plane-wave far fields give equal Faddeev–Hähner CGO scattering
transforms `t_η(ξ, k, s)` for every `ξ`, `s`, and box size `L > 2R`, and equal complex-angle
far fields of the CGO wavefields at every complex direction. -/
theorem planeWave_farField_determines_cgo_data {k : ℝ} (hk : k ≠ 0)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η₁ η₂ : LInfR3 X)
    (hunit₁ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)))
    (hunit₂ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)))
    (hC : RammPropertyC k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)
      (lInfToSupportedL2 hX hR hXsub η₂))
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
        farFieldComplexL23D k η₂ (cgoWavefieldL2 hX hR hXsub ξ k η₂ hs hRL) z) := by
  obtain rfl := planeWave_farField_uniqueness_of_propertyC hk hX hR hXsub η₁ η₂ hunit₁ hunit₂
    hC hdata
  exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

end PropertyCAndCGOData

end MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
