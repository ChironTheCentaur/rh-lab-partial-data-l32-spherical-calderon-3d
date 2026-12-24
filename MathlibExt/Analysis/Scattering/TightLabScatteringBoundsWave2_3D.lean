/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.TightLabScatteringBounds3D
public import MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D

/-!
# Wave 2 practical lab-noise scattering bounds in 3D (AH10)

Second wave of tightening of the elementary closed-form 3D scattering bounds, keeping zero
modifications to existing files:

1. **Schur-Born `L^∞` ball & nonlinear stability:**
   - Controls `‖V_k η‖_{L^∞ → L^∞}` by `tightElemContrastLip3D k R * ‖η‖_∞ ≤ q < 1` instead of
     `greenBound k R * ‖η‖_{L²}` (`1.633×` larger `L^∞` ball).
   - `norm_totalField_lInf_le_schur`, `norm_totalField_sub_incident_lInf_le_schur`,
     `norm_totalField_sub_lInf_le_schur`, `norm_totalField_sub_lInf_le_schur_L2`,
     `schurNonlinearFactor3D q = q / (1 - q) + √(8 / 3) * q / (1 - q)²`,
     `norm_farField_sub_born_sub_le_schur`, and `schur_highFreq_born_sobolev_stability_3D`.
2. **Tight quadratic damped coercivity (improving `O(k⁴ R⁴ M³ / γ)` to `O(k² R² M² / γ)`):**
   - `damped_L2_coercivity_3D`: `√(∫_X |u|²) ≤ (M / γ) * √(∫_X |g|²)` via the optical theorem
     `farField_energy_identity` and `L²` Cauchy–Schwarz.
   - `tightDampedResolventBound3D k R M γ = 1 + √(2 / 3) * k² * R² * M² / γ`,
     `isUnit_and_norm_lsResolvent_le_tight_damped`, `tightElemActiveDampedRadiusWave2`, and
     `isUnit_and_norm_lsResolvent_le_tight_nearDamped_wave2`.
3. **Choice-free Ewald parametrization & RMS `L²` average noise:**
   - `ewaldDirPair k ξ` built from the choice-free orthonormal frame `cgoFrame ξ 1`, with unit
     direction proofs, exact momentum transfer `(k / 2π)(ω - θ) = ξ`, and measurability.
   - `norm_spectralProj_le_of_fourier_L2`, `norm_spectralProj_band_le_rms`, and
     `tight_L2_avg_highFreq_born_sobolev_stability_3D`.
4. **Numerical benchmarks & unified 5-clause capstone:**
   - `wave2_benchmark_damped_k10` (`< 820`, down from `> 66,000`, `81.6×` tighter) and
     `wave2_benchmark_damped_k20` (`< 3270`, down from `> 1,066,000`, `326.5×` tighter).
   - `tight_lab_scattering_wave2_3D_capstone`.

All results depend strictly on the standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave2_3D

open MeasureTheory Filter Topology Metric Set Real
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace FourierTransform

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.EwaldFarFieldStability
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.ExplicitResolventBound3D
open MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy3D
open MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing3DND
open MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D
open MathlibExt.Analysis.Scattering.ActiveResolventBounds3D
open MathlibExt.Analysis.Scattering.PhysicalFarFieldBornBranch3D
open MathlibExt.Analysis.Scattering.RefractiveIndexTomography
open MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent
open MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D
open MathlibExt.Analysis.Scattering.TightLabScatteringBounds3D
open MathlibExt.Analysis.Scattering.VoxelVisibilityMargin

/-! ### Private analytic helpers -/

private theorem isUnit_sub_two_le_of_half {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {V₀ V : E →L[ℂ] E} {Λ₀ : ℝ}
    (hu₀ : IsUnit (1 - V₀)) (hres₀ : ‖Ring.inverse (1 - V₀)‖ ≤ Λ₀)
    (hsmall : Λ₀ * ‖V - V₀‖ ≤ 1 / 2) :
    IsUnit (1 - V) ∧ ‖Ring.inverse (1 - V)‖ ≤ 2 * Λ₀ := by
  have hmul : ‖Ring.inverse (1 - V₀)‖ * ‖V - V₀‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hres₀ (norm_nonneg _)).trans hsmall
  have hAB : 1 - (1 - V) * Ring.inverse (1 - V₀) = (V - V₀) * Ring.inverse (1 - V₀) := by
    have h1 : 1 - V = (1 - V₀) - (V - V₀) := by abel
    rw [h1, sub_mul, Ring.mul_inverse_cancel (1 - V₀) hu₀]; abel
  have hBA : 1 - Ring.inverse (1 - V₀) * (1 - V) = Ring.inverse (1 - V₀) * (V - V₀) := by
    have h1 : 1 - V = (1 - V₀) - (V - V₀) := by abel
    rw [h1, mul_sub, Ring.inverse_mul_cancel (1 - V₀) hu₀]; abel
  have hRbd : ‖1 - (1 - V) * Ring.inverse (1 - V₀)‖ ≤ 1 / 2 := by
    rw [hAB]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by rw [mul_comm]; exact hmul)
  have hLbd : ‖1 - Ring.inverse (1 - V₀) * (1 - V)‖ ≤ 1 / 2 := by
    rw [hBA]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans hmul
  obtain ⟨hu, hbd⟩ := isUnit_and_norm_inverse_of_approxInv (q := 1 / 2) (by norm_num) hRbd hLbd
  have h2 : ‖Ring.inverse (1 - V₀)‖ / (1 - (1 / 2 : ℝ)) ≤ 2 * Λ₀ := by
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, div_div_eq_mul_div, div_one]; linarith
  exact ⟨hu, hbd.trans h2⟩

private theorem norm_sub_of_fixedPoint_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {V₁ V₂ : E →L[ℂ] E} {u₁ u₂ u₀ : E} {Λ d M : ℝ}
    (hu₁ : IsUnit (1 - V₁)) (hres₁ : ‖Ring.inverse (1 - V₁)‖ ≤ Λ)
    (h₁ : u₁ = u₀ + V₁ u₁) (h₂ : u₂ = u₀ + V₂ u₂)
    (hV : ‖V₁ - V₂‖ ≤ d) (hu₂ : ‖u₂‖ ≤ M) (hΛ0 : 0 ≤ Λ) (hd0 : 0 ≤ d) :
    ‖u₁ - u₂‖ ≤ Λ * d * M := by
  have hact : (1 - V₁) (u₁ - u₂) = (V₁ - V₂) u₂ := by
    have h1' : u₁ - V₁ u₁ = u₀ := sub_eq_iff_eq_add.mpr h₁
    have h2' : u₂ - V₂ u₂ = u₀ := sub_eq_iff_eq_add.mpr h₂
    rw [sub_apply, one_apply_eq_self, map_sub, sub_apply]
    calc (u₁ - u₂) - (V₁ u₁ - V₁ u₂)
        = (u₁ - V₁ u₁) - (u₂ - V₂ u₂) + (V₁ u₂ - V₂ u₂) := by abel
      _ = V₁ u₂ - V₂ u₂ := by rw [h1', h2', sub_self, zero_add]
  have hinv : Ring.inverse (1 - V₁) * (1 - V₁) = 1 := Ring.inverse_mul_cancel _ hu₁
  have hdiff : u₁ - u₂ = Ring.inverse (1 - V₁) ((V₁ - V₂) u₂) := by
    rw [← hact, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hinv]; rfl
  rw [hdiff]
  have hstep1 : ‖Ring.inverse (1 - V₁) ((V₁ - V₂) u₂)‖ ≤
      ‖Ring.inverse (1 - V₁)‖ * (‖V₁ - V₂‖ * ‖u₂‖) :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
  have hstep2 : ‖V₁ - V₂‖ * ‖u₂‖ ≤ d * M := mul_le_mul hV hu₂ (norm_nonneg _) hd0
  calc ‖Ring.inverse (1 - V₁) ((V₁ - V₂) u₂)‖
      ≤ ‖Ring.inverse (1 - V₁)‖ * (‖V₁ - V₂‖ * ‖u₂‖) := hstep1
    _ ≤ Λ * (d * M) := mul_le_mul hres₁ hstep2 (by positivity) hΛ0
    _ = Λ * d * M := by ring

private theorem bilin_sub_born_split {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] (M : A →L[ℂ] B →L[ℂ] ℂ)
    (a₁ a₂ : A) (b₁ b₂ b₀ : B) :
    (M a₁ b₁ - M a₁ b₀) - (M a₂ b₂ - M a₂ b₀) = M (a₁ - a₂) (b₁ - b₀) + M a₂ (b₁ - b₂) := by
  have h1 : M a₁ b₁ - M a₁ b₀ = M a₁ (b₁ - b₀) := (map_sub (M a₁) b₁ b₀).symm
  have h2 : M a₂ b₂ - M a₂ b₀ = M a₂ (b₂ - b₀) := (map_sub (M a₂) b₂ b₀).symm
  rw [h1, h2, map_sub M a₁ a₂, sub_apply, map_sub (M a₂) b₁ b₂]
  have h3 : M a₂ (b₁ - b₀) - M a₂ (b₂ - b₀) = M a₂ b₁ - M a₂ b₂ := by
    rw [map_sub (M a₂) b₁ b₀, map_sub (M a₂) b₂ b₀]; abel
  calc M a₁ (b₁ - b₀) - M a₂ (b₂ - b₀)
      = (M a₁ (b₁ - b₀) - M a₂ (b₁ - b₀)) + (M a₂ (b₁ - b₀) - M a₂ (b₂ - b₀)) := by abel
    _ = (M a₁ (b₁ - b₀) - M a₂ (b₁ - b₀)) + (M a₂ b₁ - M a₂ b₂) := by rw [h3]

private theorem complex_diff_norm_le {a b c d : ℂ} :
    ‖c - d‖ ≤ ‖a - b‖ + ‖(a - c) - (b - d)‖ := by
  have h : c - d = (a - b) - ((a - c) - (b - d)) := by ring
  rw [h]; exact norm_sub_le _ _

private theorem integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f g : α → ℝ} (hf2 : Integrable (fun x => f x ^ 2) μ) (hg2 : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    ∫ x, f x * g x ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  set A := ∫ x, f x ^ 2 ∂μ
  set B := ∫ x, g x ^ 2 ∂μ
  set C := ∫ x, f x * g x ∂μ
  have hA0 : 0 ≤ A := integral_nonneg fun x => sq_nonneg (f x)
  have hB0 : 0 ≤ B := integral_nonneg fun x => sq_nonneg (g x)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := fun t => by
    have hnn : 0 ≤ ∫ x, (t * f x - g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have hexp : (fun x => (t * f x - g x) ^ 2) =
        fun x => (t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) + g x ^ 2 := by
      ext x; ring
    have hsub_int : Integrable (fun x => t ^ 2 * f x ^ 2 - 2 * t * (f x * g x)) μ :=
      (hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))
    rw [hexp, integral_add hsub_int hg2,
      integral_sub (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hCsq : C ^ 2 ≤ A * B := by
    by_cases hA : A = 0
    · have hlin : ∀ t : ℝ, 0 ≤ -2 * t * C + B := fun t => by
        have := hquad t; rw [hA] at this; linarith
      have hC0 : C = 0 := by
        by_contra hne
        have := hlin ((B + 1) / (2 * C))
        have heq : -2 * ((B + 1) / (2 * C)) * C + B = -1 := by field_simp [hne]; ring
        linarith
      rw [hC0, hA]; norm_num
    · have hAp : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
      have h := hquad (C / A)
      have h1 : A * ((C / A) ^ 2 * A - 2 * (C / A) * C + B) = A * B - C ^ 2 := by
        field_simp [hAp.ne']; ring
      have h2 : 0 ≤ A * ((C / A) ^ 2 * A - 2 * (C / A) * C + B) := mul_nonneg hAp.le h
      linarith
  have hC_le : C ≤ Real.sqrt (A * B) := by
    by_cases hC0 : 0 ≤ C
    · conv_lhs => rw [← Real.sqrt_sq hC0]
      exact Real.sqrt_le_sqrt hCsq
    · exact (not_le.mp hC0).le.trans (Real.sqrt_nonneg _)
  rwa [Real.sqrt_mul hA0] at hC_le

private theorem sqrt_integral_add_sq_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f g : α → ℝ} (hf2 : Integrable (fun x => f x ^ 2) μ) (hg2 : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    Real.sqrt (∫ x, (f x + g x) ^ 2 ∂μ) ≤
      Real.sqrt (∫ x, f x ^ 2 ∂μ) + Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hcs := integral_mul_le_sqrt_mul_sqrt μ hf2 hg2 hfg
  have hA0 : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg (f x)
  have hB0 : 0 ≤ ∫ x, g x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg (g x)
  have hexp : (fun x => (f x + g x) ^ 2) =
      fun x => (f x ^ 2 + 2 * (f x * g x)) + g x ^ 2 := by ext x; ring
  have hadd_int : Integrable (fun x => f x ^ 2 + 2 * (f x * g x)) μ :=
    hf2.add (hfg.const_mul 2)
  have hle : ∫ x, (f x + g x) ^ 2 ∂μ ≤
      (Real.sqrt (∫ x, f x ^ 2 ∂μ) + Real.sqrt (∫ x, g x ^ 2 ∂μ)) ^ 2 := by
    rw [hexp, integral_add hadd_int hg2, integral_add hf2 (hfg.const_mul 2),
      integral_const_mul, add_sq, Real.sq_sqrt hA0, Real.sq_sqrt hB0]
    linarith
  conv_rhs => rw [← Real.sqrt_sq (by positivity :
    0 ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) + Real.sqrt (∫ x, g x ^ 2 ∂μ))]
  exact Real.sqrt_le_sqrt hle

/-! ### Section 1: Schur-Born `L^∞` ball & nonlinear high-frequency stability -/

section SchurBornBall

/-- **Schur-Born `L^∞` bound on the total field:** when `(k² R² / 2) ‖η‖_∞ ≤ q < 1`,
`‖u^θ‖_∞ ≤ (1 - q)⁻¹`. -/
theorem norm_totalField_lInf_le_schur {k : ℝ} {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {q : ℝ} (hq1 : q < 1)
    {η : LInfR3 X} (hηq : tightElemContrastLip3D k R * ‖η‖ ≤ q) (θ₀ : R3) :
    ‖totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) θ₀‖ ≤ (1 - q)⁻¹ := by
  obtain ⟨_, hres⟩ := isUnit_and_norm_lsResolvent_le_tight_neumann hX hR hXsub η hq1 hηq
  have h1 : 0 ≤ (1 - q)⁻¹ := inv_nonneg.mpr (by linarith)
  calc ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) (incidentPlaneWave k θ₀ X)‖
      ≤ ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ *
          ‖incidentPlaneWave k θ₀ X‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (1 - q)⁻¹ * 1 := mul_le_mul hres (norm_incidentPlaneWave_le_one k θ₀ X) (norm_nonneg _) h1
    _ = (1 - q)⁻¹ := mul_one _

/-- **Scattered-field `L^∞` bound on the Schur-Born ball:** `‖u^θ - u₀^θ‖_∞ ≤ q / (1 - q)`. -/
theorem norm_totalField_sub_incident_lInf_le_schur {k : ℝ} {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {η : LInfR3 X} (hηq : tightElemContrastLip3D k R * ‖η‖ ≤ q) (θ₀ : R3) :
    ‖totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) θ₀ -
        incidentPlaneWave k θ₀ X‖ ≤ q / (1 - q) := by
  obtain ⟨hu, _⟩ := isUnit_and_norm_lsResolvent_le_tight_neumann hX hR hXsub η hq1 hηq
  set ηL := lInfToSupportedL2 hX hR hXsub η
  set u := totalField k hX hR hXsub ηL θ₀
  have hLS := totalField_eq_add_of_isUnit k hX hR hXsub ηL hu θ₀
  have hsub : u - incidentPlaneWave k θ₀ X = helmholtzVolumeBilin k hX hR hXsub ηL u :=
    sub_eq_of_eq_add' hLS
  have hV : ‖helmholtzVolumeBilin k hX hR hXsub ηL‖ ≤ q :=
    (norm_helmholtzVolumeBilin_lInf_le_tight k hX hR hXsub η).trans hηq
  have hu_bd : ‖u‖ ≤ (1 - q)⁻¹ := norm_totalField_lInf_le_schur hX hR hXsub hq1 hηq θ₀
  rw [hsub]
  calc ‖helmholtzVolumeBilin k hX hR hXsub ηL u‖
      ≤ ‖helmholtzVolumeBilin k hX hR hXsub ηL‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ q * (1 - q)⁻¹ := mul_le_mul hV hu_bd (norm_nonneg u) hq0
    _ = q / (1 - q) := (div_eq_mul_inv q (1 - q)).symm

/-- **Total-field Lipschitz bound (`L^∞` contrast norm) on the Schur-Born ball.** -/
theorem norm_totalField_sub_lInf_le_schur {k : ℝ} {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {q : ℝ} (hq1 : q < 1)
    {η₁ η₂ : LInfR3 X} (h₁ : tightElemContrastLip3D k R * ‖η₁‖ ≤ q)
    (h₂ : tightElemContrastLip3D k R * ‖η₂‖ ≤ q) (θ₀ : R3) :
    ‖totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ₀ -
        totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ₀‖ ≤
      tightElemContrastLip3D k R / (1 - q) ^ 2 * ‖η₁ - η₂‖ := by
  obtain ⟨hu₁, hres₁⟩ := isUnit_and_norm_lsResolvent_le_tight_neumann hX hR hXsub η₁ hq1 h₁
  obtain ⟨hu₂, _⟩ := isUnit_and_norm_lsResolvent_le_tight_neumann hX hR hXsub η₂ hq1 h₂
  have hLS₁ := totalField_eq_add_of_isUnit k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) hu₁ θ₀
  have hLS₂ := totalField_eq_add_of_isUnit k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) hu₂ θ₀
  have hVdiff : ‖helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) -
      helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ ≤
      tightElemContrastLip3D k R * ‖η₁ - η₂‖ := by
    rw [← map_sub, ← map_sub]
    exact norm_helmholtzVolumeBilin_lInf_le_tight k hX hR hXsub (η₁ - η₂)
  have hu₂_bd := norm_totalField_lInf_le_schur hX hR hXsub hq1 h₂ θ₀
  have h1q : 0 ≤ (1 - q)⁻¹ := inv_nonneg.mpr (by linarith)
  have hlip := tightElemContrastLip3D_nonneg k R
  have h := norm_sub_of_fixedPoint_le hu₁ hres₁ hLS₁ hLS₂ hVdiff hu₂_bd h1q (by positivity)
  exact h.trans_eq (by rw [div_eq_mul_inv, ← inv_pow]; ring)

/-- **Total-field Lipschitz bound (`L²` contrast norm) on the Schur-Born ball.** -/
theorem norm_totalField_sub_lInf_le_schur_L2 {k : ℝ} {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {q : ℝ} (hq1 : q < 1)
    {η₁ η₂ : LInfR3 X} (h₁ : tightElemContrastLip3D k R * ‖η₁‖ ≤ q)
    (h₂ : tightElemContrastLip3D k R * ‖η₂‖ ≤ q) (θ₀ : R3) :
    ‖totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ₀ -
        totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ₀‖ ≤
      greenBound k R / (1 - q) ^ 2 *
        ‖lInfToSupportedL2 hX hR hXsub η₁ - lInfToSupportedL2 hX hR hXsub η₂‖ := by
  obtain ⟨hu₁, hres₁⟩ := isUnit_and_norm_lsResolvent_le_tight_neumann hX hR hXsub η₁ hq1 h₁
  obtain ⟨hu₂, _⟩ := isUnit_and_norm_lsResolvent_le_tight_neumann hX hR hXsub η₂ hq1 h₂
  have hLS₁ := totalField_eq_add_of_isUnit k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) hu₁ θ₀
  have hLS₂ := totalField_eq_add_of_isUnit k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) hu₂ θ₀
  have hVdiff : ‖helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) -
      helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ ≤
      greenBound k R * ‖lInfToSupportedL2 hX hR hXsub η₁ - lInfToSupportedL2 hX hR hXsub η₂‖ := by
    rw [← map_sub]
    exact norm_helmholtzVolumeBilin_apply_le k hR hXsub _
  have hu₂_bd := norm_totalField_lInf_le_schur hX hR hXsub hq1 h₂ θ₀
  have h1q : 0 ≤ (1 - q)⁻¹ := inv_nonneg.mpr (by linarith)
  have hg0 := greenBound_nonneg k R
  have h := norm_sub_of_fixedPoint_le hu₁ hres₁ hLS₁ hLS₂ hVdiff hu₂_bd h1q (by positivity)
  exact h.trans_eq (by rw [div_eq_mul_inv, ← inv_pow]; ring)

/-- Exact Schur-Born nonlinear multiple-scattering factor
`q / (1 - q) + √(8 / 3) * q / (1 - q)²`. -/
def schurNonlinearFactor3D (q : ℝ) : ℝ :=
  q / (1 - q) + Real.sqrt (8 / 3) * q / (1 - q) ^ 2

theorem schurNonlinearFactor3D_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    0 ≤ schurNonlinearFactor3D q := by
  have h1q : 0 < 1 - q := by linarith
  unfold schurNonlinearFactor3D
  positivity

private theorem greenBound_mul_lInfToSupportedL2_le_schur (k : ℝ) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (η : LInfR3 X) :
    greenBound k R * ‖lInfToSupportedL2 hX hR hXsub η‖ ≤
      Real.sqrt (8 / 3) * (tightElemContrastLip3D k R * ‖η‖) := by
  have hπ := Real.pi_pos
  have hg0 := greenBound_nonneg k R
  have hL2 := norm_lInfToSupportedL2_apply_le hX hR hXsub η
  have hcoef : greenBound k R * Real.sqrt (4 * Real.pi / 3 * R ^ 3) =
      Real.sqrt (8 / 3) * tightElemContrastLip3D k R := by
    unfold greenBound tightElemContrastLip3D
    rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
    have h1 : R / (2 * Real.pi) * (4 * Real.pi / 3 * R ^ 3) = (2 / 3) * (R ^ 2) ^ 2 := by
      field_simp [hπ.ne']; ring
    rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (sq_nonneg R)]
    have h2 : Real.sqrt (8 / 3) = 2 * Real.sqrt (2 / 3) := by
      rw [show (8 / 3 : ℝ) = 2 ^ 2 * (2 / 3) by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h2]; ring
  calc greenBound k R * ‖lInfToSupportedL2 hX hR hXsub η‖
      ≤ greenBound k R * (Real.sqrt (4 * Real.pi / 3 * R ^ 3) * ‖η‖) :=
        mul_le_mul_of_nonneg_left hL2 hg0
    _ = (greenBound k R * Real.sqrt (4 * Real.pi / 3 * R ^ 3)) * ‖η‖ := by ring
    _ = Real.sqrt (8 / 3) * (tightElemContrastLip3D k R * ‖η‖) := by rw [hcoef]; ring

/-- **Schur-Born multiple-scattering remainder Lipschitz bound (3D):** holds on the entire
`L^∞` ball `tightElemContrastLip3D k R * ‖ηⱼ‖_∞ ≤ q` for every `0 ≤ q < 1`, with no extra
`greenBound` cap. -/
theorem norm_farField_sub_born_sub_le_schur (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    (hXfin : volume X ≠ ⊤) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (ω θ₀ : R3) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {η₁ η₂ : LInfR3 X}
    (h₁ : tightElemContrastLip3D k R * ‖η₁‖ ≤ q)
    (h₂ : tightElemContrastLip3D k R * ‖η₂‖ ≤ q) :
    ‖(farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ₀) ω -
          bornFarField k (lInfToSupportedL2 hX hR hXsub η₁) ω θ₀) -
        (farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ₀) ω -
          bornFarField k (lInfToSupportedL2 hX hR hXsub η₂) ω θ₀)‖ ≤
      measBound k X * schurNonlinearFactor3D q *
        ‖lInfToSupportedL2 hX hR hXsub η₁ - lInfToSupportedL2 hX hR hXsub η₂‖ := by
  set η₁L := lInfToSupportedL2 hX hR hXsub η₁
  set η₂L := lInfToSupportedL2 hX hR hXsub η₂
  set u₁ := totalField k hX hR hXsub η₁L θ₀
  set u₂ := totalField k hX hR hXsub η₂L θ₀
  set u₀ := incidentPlaneWave k θ₀ X
  set M := farFieldBilin k hXfin ω
  have hsplit : (farFieldAmplitude3D k η₁L u₁ ω - bornFarField k η₁L ω θ₀) -
      (farFieldAmplitude3D k η₂L u₂ ω - bornFarField k η₂L ω θ₀) =
      M (η₁L - η₂L) (u₁ - u₀) + M η₂L (u₁ - u₂) := by
    simp only [bornFarField, ← farFieldBilin_apply k hXfin ω]
    exact bilin_sub_born_split M η₁L η₂L u₁ u₂ u₀
  have hMbd : ‖M‖ ≤ measBound k X := norm_farFieldBilin_le k hXfin ω
  have hM0 := measBound_nonneg k X
  have h1q : 0 < 1 - q := by linarith
  have hsc := norm_totalField_sub_incident_lInf_le_schur hX hR hXsub hq0 hq1 h₁ θ₀
  have hdu := norm_totalField_sub_lInf_le_schur_L2 hX hR hXsub hq1 h₁ h₂ θ₀
  have hgη₂ : greenBound k R * ‖η₂L‖ ≤ Real.sqrt (8 / 3) * q :=
    (greenBound_mul_lInfToSupportedL2_le_schur k hX hR hXsub η₂).trans
      (mul_le_mul_of_nonneg_left h₂ (Real.sqrt_nonneg _))
  have ht1 : ‖M (η₁L - η₂L) (u₁ - u₀)‖ ≤
      measBound k X * (q / (1 - q)) * ‖η₁L - η₂L‖ := by
    calc ‖M (η₁L - η₂L) (u₁ - u₀)‖
        ≤ ‖M‖ * ‖η₁L - η₂L‖ * ‖u₁ - u₀‖ := by
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ ≤ measBound k X * ‖η₁L - η₂L‖ * (q / (1 - q)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hMbd (norm_nonneg _)) hsc
            (norm_nonneg _) (by positivity)
      _ = measBound k X * (q / (1 - q)) * ‖η₁L - η₂L‖ := by ring
  have ht2 : ‖M η₂L (u₁ - u₂)‖ ≤
      measBound k X * (Real.sqrt (8 / 3) * q / (1 - q) ^ 2) * ‖η₁L - η₂L‖ := by
    calc ‖M η₂L (u₁ - u₂)‖
        ≤ ‖M‖ * ‖η₂L‖ * ‖u₁ - u₂‖ := by
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ ≤ measBound k X * ‖η₂L‖ * (greenBound k R / (1 - q) ^ 2 * ‖η₁L - η₂L‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hMbd (norm_nonneg _)) hdu
            (norm_nonneg _) (by positivity)
      _ = measBound k X * ((greenBound k R * ‖η₂L‖) / (1 - q) ^ 2) * ‖η₁L - η₂L‖ := by ring
      _ ≤ measBound k X * ((Real.sqrt (8 / 3) * q) / (1 - q) ^ 2) * ‖η₁L - η₂L‖ := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ?_ hM0) (norm_nonneg _)
          exact div_le_div_of_nonneg_right hgη₂ (sq_nonneg _)
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  calc ‖M (η₁L - η₂L) (u₁ - u₀)‖ + ‖M η₂L (u₁ - u₂)‖
      ≤ measBound k X * (q / (1 - q)) * ‖η₁L - η₂L‖ +
          measBound k X * (Real.sqrt (8 / 3) * q / (1 - q) ^ 2) * ‖η₁L - η₂L‖ :=
        add_le_add ht1 ht2
    _ = measBound k X * schurNonlinearFactor3D q * ‖η₁L - η₂L‖ := by
        unfold schurNonlinearFactor3D; ring

/-- Exact closed-form upper bound on `ewaldConst k * measBound k X`. -/
theorem ewaldConst_mul_measBound_le {k R : ℝ} (hk : 0 < k) (hR : 0 < R) {X : Set R3}
    (hXsub : X ⊆ closedBall (0 : R3) R) :
    ewaldConst k * measBound k X ≤
      4 / (3 * Real.sqrt Real.pi) * (k * R) ^ (3 / 2 : ℝ) := by
  have hπ := Real.pi_pos
  have hvol : (volume X).toReal ≤ 4 * Real.pi / 3 * R ^ 3 := by
    have h1 : volume X ≤ volume (closedBall (0 : R3) R) := measure_mono hXsub
    rw [volume_closedBall_R3 0 hR.le] at h1
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hm : measBound k X ≤ k ^ 2 / (4 * Real.pi) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) := by
    unfold measBound
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvol) (by positivity)
  have hcoef : ewaldConst k * (k ^ 2 / (4 * Real.pi) * Real.sqrt (4 * Real.pi / 3 * R ^ 3)) =
      4 / (3 * Real.sqrt Real.pi) * (k * R) ^ (3 / 2 : ℝ) := by
    rw [ewaldConst_eq_elem hk, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) k]
    have hrt : Real.sqrt (4 * Real.pi / 3 * R ^ 3) =
        2 * Real.sqrt Real.pi / Real.sqrt 3 * R ^ (3 / 2 : ℝ) := by
      have h4 : (4 * Real.pi / 3 * R ^ 3 : ℝ) =
          (2 ^ 2 * (Real.pi / 3)) * R ^ 3 := by ring
      rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num), Real.sqrt_div hπ.le 3]
      have hR3 : Real.sqrt (R ^ 3) = R ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast R 3, ← Real.rpow_mul hR.le]; norm_num
      rw [hR3]; ring
    have hkpow : k ^ 2 / Real.sqrt k = k ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast k 2, ← Real.rpow_sub hk]; norm_num
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hsqπ : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hπ.le
    have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    have hπne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hπ).ne'
    have hkne : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
    rw [hrt, Real.mul_rpow hk.le hR.le, ← hkpow]
    field_simp [h3ne, hπne, hkne, hπ.ne']
    nlinarith [hsq3, hsqπ]
  calc ewaldConst k * measBound k X
      ≤ ewaldConst k * (k ^ 2 / (4 * Real.pi) * Real.sqrt (4 * Real.pi / 3 * R ^ 3)) :=
        mul_le_mul_of_nonneg_left hm (ewaldConst_nonneg k)
    _ = 4 / (3 * Real.sqrt Real.pi) * (k * R) ^ (3 / 2 : ℝ) := hcoef

/-- **Schur-Born high-frequency Sobolev stability (3D):** replaces the `L²` Green cap by the
tight `L^∞` Schur-Born ball `tightElemContrastLip3D k R * ‖ηⱼ‖_∞ ≤ q`. -/
theorem schur_highFreq_born_sobolev_stability_3D {X : Set R3} (hX : MeasurableSet X)
    {R k q θ α S_H δ : ℝ} (hR : 0 < R) (hk : 0 < k) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hα : 0 < α) (hSH : 0 ≤ S_H) (hδ : 0 ≤ δ) {η₁ η₂ : LInfR3 X}
    (h₁ : tightElemContrastLip3D k R * ‖η₁‖ ≤ q)
    (h₂ : tightElemContrastLip3D k R * ‖η₂‖ ≤ q)
    (hsmall : 4 / (3 * Real.sqrt Real.pi) * (k * R) ^ (3 / 2 : ℝ) *
      schurNonlinearFactor3D q ≤ θ)
    (hsob : HasSobolevBound α S_H (contrastExt X (η₁ - η₂)))
    (hdata : ∀ ω θ₀ : R3, ‖ω‖ = 1 → ‖θ₀‖ = 1 →
      ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ₀) ω -
        farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ₀) ω‖ ≤ δ) :
    ‖contrastExtL2 hX hR hXsub (η₁ - η₂)‖ ≤
      (1 - θ)⁻¹ * Real.sqrt ((8 / Real.sqrt (3 * k) * δ) ^ 2 +
        (Real.pi ^ α * S_H * k ^ (-α)) ^ 2) := by
  have hXfin : volume X ≠ ⊤ := volume_ne_top_of_subset_closedBall hXsub
  set u₁ : SupportedL2 X hX := lInfToSupportedL2 hX hR hXsub η₁
  set u₂ : SupportedL2 X hX := lInfToSupportedL2 hX hR hXsub η₂
  have hdiff_coe : ((u₁ - u₂ : SupportedL2 X hX) : L2R 3) = contrastExtL2 hX hR hXsub (η₁ - η₂) :=
    by rw [← map_sub (lInfToSupportedL2 hX hR hXsub), lInfToSupportedL2_coe]
  set u := contrastExtL2 hX hR hXsub (η₁ - η₂)
  set P := spectralProj (ewaldBall k) (measurableSet_ewaldBall k) u
  have hdiff_norm : ‖u₁ - u₂‖ = ‖u‖ := by
    change ‖((u₁ - u₂ : SupportedL2 X hX) : L2R 3)‖ = _
    rw [hdiff_coe]
  set Lip := measBound k X * schurNonlinearFactor3D q * ‖u₁ - u₂‖
  have hfac0 := schurNonlinearFactor3D_nonneg hq0 hq1
  have hm0 := measBound_nonneg k X
  have hLip0 : 0 ≤ Lip := by positivity
  have hborn : ∀ ω θ₀ : R3, ‖ω‖ = 1 → ‖θ₀‖ = 1 →
      ‖bornFarField k (u₁ - u₂) ω θ₀‖ ≤ δ + Lip := by
    intro ω θ₀ hω hθ₀
    rw [bornFarField_sub k hXfin u₁ u₂ ω θ₀]
    have hR1 := norm_farField_sub_born_sub_le_schur k hX hXfin hR hXsub ω θ₀ hq0 hq1 h₁ h₂
    exact complex_diff_norm_le.trans (add_le_add (hdata ω θ₀ hω hθ₀) hR1)
  have hspec := norm_spectralProj_ewaldBall_le hk.ne' hXfin (u₁ - u₂) (by positivity) hborn
  rw [hdiff_coe] at hspec
  have hEL : ewaldConst k * Lip ≤ θ * ‖u‖ := by
    dsimp only [Lip]; rw [hdiff_norm]
    have hc : ewaldConst k * (measBound k X * schurNonlinearFactor3D q) ≤ θ := by
      calc ewaldConst k * (measBound k X * schurNonlinearFactor3D q)
          = (ewaldConst k * measBound k X) * schurNonlinearFactor3D q := by ring
        _ ≤ (4 / (3 * Real.sqrt Real.pi) * (k * R) ^ (3 / 2 : ℝ)) *
              schurNonlinearFactor3D q :=
            mul_le_mul_of_nonneg_right (ewaldConst_mul_measBound_le hk hR hXsub) hfac0
        _ ≤ θ := hsmall
    calc ewaldConst k * (measBound k X * schurNonlinearFactor3D q * ‖u‖)
        = (ewaldConst k * (measBound k X * schurNonlinearFactor3D q)) * ‖u‖ := by ring
      _ ≤ θ * ‖u‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg u)
  have hP : ‖P‖ ≤ 8 / Real.sqrt (3 * k) * δ + θ * ‖u‖ := by
    calc ‖P‖ ≤ ewaldConst k * (δ + Lip) := hspec
      _ = ewaldConst k * δ + ewaldConst k * Lip := mul_add _ _ _
      _ ≤ 8 / Real.sqrt (3 * k) * δ + θ * ‖u‖ :=
          add_le_add (le_of_eq (by rw [ewaldConst_eq_elem hk])) hEL
  have htail := norm_sub_spectralProj_ewaldBall_le_of_sobolev hX hR hk hXsub (η₁ - η₂) hα hSH hsob
  have hpyth := spectralProj_pythagorean_3D (ewaldBall k) (measurableSet_ewaldBall k) u
  have hsq : ‖u‖ ^ 2 ≤ (8 / Real.sqrt (3 * k) * δ + θ * ‖u‖) ^ 2 +
      (Real.pi ^ α * S_H * k ^ (-α)) ^ 2 := by
    rw [← hpyth]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg P) hP 2)
      (pow_le_pow_left₀ (norm_nonneg (u - P)) htail 2)
  exact sqrt_add_mul_sq_add_sq_le (norm_nonneg u) (by positivity) hθ0 hθ1 hsq

end SchurBornBall

/-! ### Section 2: Tight quadratic damped coercivity (`O(k² R² M² / γ)`) -/

section TightDampedCoercivity

/-- **Strict-damping `L²` coercivity (3D):** for `γ ≤ Im η` a.e. on `X`, `‖η‖_∞ ≤ M`, and
`g = u - V_k(η) u`, `√(∫_X |u|²) ≤ (M / γ) * √(∫_X |g|²)`. -/
theorem damped_L2_coercivity_3D {k : ℝ} (hk : 0 < k) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M γ : ℝ} (hM : 0 ≤ M)
    (hγ : 0 < γ) (η : LInfR3 X) (hηM : ‖η‖ ≤ M)
    (hdamp : ∀ᵐ y ∂((volume : Measure R3).restrict X), γ ≤ (η y).im) (u : LInfR3 X) :
    Real.sqrt (∫ y in X, ‖u y‖ ^ 2) ≤
      (M / γ) * Real.sqrt
        (∫ y in X,
          ‖((u - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) u :
              LInfR3 X) : R3 → ℂ) y‖ ^ 2) := by
  set ηL := lInfToSupportedL2 hX hR hXsub η
  set g : LInfR3 X := u - helmholtzVolumeBilin k hX hR hXsub ηL u
  set μX : Measure R3 := (volume : Measure R3).restrict X
  set I := ∫ y, ‖u y‖ ^ 2 ∂μX
  set G := ∫ y, ‖g y‖ ^ 2 ∂μX
  have hI0 : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  have hG0 : 0 ≤ G := integral_nonneg fun _ => sq_nonneg _
  have := ExplicitResolventBound3D.isFiniteMeasure_restrict_X hXsub
  have hu2 : Integrable (fun y => ‖u y‖ ^ 2) μX := integrable_norm_sq_lInf hXsub u
  have hg2 : Integrable (fun y => ‖g y‖ ^ 2) μX := integrable_norm_sq_lInf hXsub g
  have hgu : Integrable (fun y => ‖g y‖ * ‖u y‖) μX := by
    refine Integrable.of_bound ((Lp.aestronglyMeasurable g).norm.mul
      (Lp.aestronglyMeasurable u).norm) (‖g‖ * ‖u‖) ?_
    filter_upwards [RellichVolumePotential3DND.ae_norm_le_LInfR3_norm g,
      RellichVolumePotential3DND.ae_norm_le_LInfR3_norm u] with y h1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
  have hnn : 0 ≤ ∫ ω : Metric.sphere (0 : R3) 1, ‖farFieldAmplitude3D k ηL u (ω : R3)‖ ^ 2
      ∂((volume : Measure R3).toSphere) := integral_nonneg fun _ => sq_nonneg _
  rw [farField_energy_identity hX hk hR hXsub ηL u] at hnn
  have hnn' := (mul_nonneg_iff_of_pos_left hk).1 hnn
  have hint_im : Integrable (fun y => ((ηL : L2R 3) y).im * ‖u y‖ ^ 2) μX :=
    integrable_im_eta_mul_norm_sq' hXsub ηL u
  have hγI : γ * I ≤ ∫ y, ((ηL : L2R 3) y).im * ‖u y‖ ^ 2 ∂μX := by
    change γ * ∫ y, ‖u y‖ ^ 2 ∂μX ≤ _
    rw [← integral_const_mul]
    refine integral_mono_ae (hu2.const_mul γ) hint_im ?_
    filter_upwards [ae_lInfToSupportedL2_eq hX hR hXsub η, hdamp] with y h1 h2
    rw [h1]; exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have hpair : (∫ y, starRingEnd ℂ ((g : R3 → ℂ) y) * ((ηL : L2R 3) y * u y) ∂μX).im ≤
      M * ∫ y, ‖g y‖ * ‖u y‖ ∂μX := by
    calc (∫ y, starRingEnd ℂ ((g : R3 → ℂ) y) * ((ηL : L2R 3) y * u y) ∂μX).im
        ≤ ‖∫ y, starRingEnd ℂ ((g : R3 → ℂ) y) * ((ηL : L2R 3) y * u y) ∂μX‖ :=
          Complex.im_le_norm _
      _ ≤ ∫ y, ‖starRingEnd ℂ ((g : R3 → ℂ) y) * ((ηL : L2R 3) y * u y)‖ ∂μX :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y, M * (‖g y‖ * ‖u y‖) ∂μX := by
          refine integral_mono_ae (integrable_conj_mul_eta_mul hXsub ηL u g).norm
            (hgu.const_mul M) ?_
          filter_upwards [ae_lInfToSupportedL2_eq hX hR hXsub η,
            RellichVolumePotential3DND.ae_norm_le_LInfR3_norm η] with y h1 h2
          rw [norm_mul, norm_mul, Complex.norm_conj, h1]
          have hηy : ‖η y‖ ≤ M := h2.trans hηM
          calc ‖g y‖ * (‖η y‖ * ‖u y‖)
              = ‖η y‖ * (‖g y‖ * ‖u y‖) := by ring
            _ ≤ M * (‖g y‖ * ‖u y‖) := mul_le_mul_of_nonneg_right hηy (by positivity)
      _ = M * ∫ y, ‖g y‖ * ‖u y‖ ∂μX := integral_const_mul _ _
  have hcs : ∫ y, ‖g y‖ * ‖u y‖ ∂μX ≤ Real.sqrt G * Real.sqrt I :=
    integral_mul_le_sqrt_mul_sqrt μX hg2 hu2 hgu
  have hmain : γ * I ≤ M * (Real.sqrt G * Real.sqrt I) := by
    have := mul_le_mul_of_nonneg_left hcs hM
    linarith
  by_cases hI : I = 0
  · rw [hI, Real.sqrt_zero]; positivity
  · have hrt_pos : 0 < Real.sqrt I := Real.sqrt_pos.mpr (lt_of_le_of_ne hI0 (Ne.symm hI))
    have hsq : I = Real.sqrt I * Real.sqrt I := (Real.mul_self_sqrt hI0).symm
    conv_lhs at hmain => rw [hsq]
    have hle : γ * Real.sqrt I ≤ M * Real.sqrt G := by
      have : (γ * Real.sqrt I) * Real.sqrt I ≤ (M * Real.sqrt G) * Real.sqrt I := by linarith
      exact le_of_mul_le_mul_right this hrt_pos
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
    linarith

/-- **Wave 2 closed-form damped resolvent bound:**
`1 + √(2 / 3) * k² * R² * M² / γ` (quadratic in `k R M`, vs `2 + 2 k⁴ R⁴ M³ / (3 γ)`). -/
def tightDampedResolventBound3D (k R M γ : ℝ) : ℝ :=
  1 + Real.sqrt (2 / 3) * k ^ 2 * R ^ 2 * M ^ 2 / γ

theorem one_le_tightDampedResolventBound3D (k R M : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    1 ≤ tightDampedResolventBound3D k R M γ := by
  unfold tightDampedResolventBound3D
  have : 0 ≤ Real.sqrt (2 / 3) * k ^ 2 * R ^ 2 * M ^ 2 / γ := by positivity
  linarith

theorem tightDampedResolventBound3D_pos (k R M : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    0 < tightDampedResolventBound3D k R M γ :=
  lt_of_lt_of_le zero_lt_one (one_le_tightDampedResolventBound3D k R M hγ)

theorem tightDampedResolventBound3D_le_damped (k : ℝ) {R : ℝ} (hR : 0 ≤ R) (M γ : ℝ) (hγ : 0 < γ)
    (_hM : 0 ≤ M) (hlarge : 1 ≤ Real.sqrt (2 / 3) * k ^ 2 * R ^ 2 * M) :
    tightDampedResolventBound3D k R M γ ≤ dampedResolventBound k R M γ := by
  rw [dampedResolventBound_eq k hR M γ]
  unfold tightDampedResolventBound3D
  have hnum : Real.sqrt (2 / 3) * k ^ 2 * R ^ 2 * M ^ 2 / γ ≤
      2 * k ^ 4 * R ^ 4 * M ^ 3 / (3 * γ) := by
    rw [div_le_div_iff₀ hγ (by positivity)]
    have hsq : Real.sqrt (2 / 3) * Real.sqrt (2 / 3) = 2 / 3 := Real.mul_self_sqrt (by norm_num)
    have h1 : (Real.sqrt (2 / 3) * k ^ 2 * R ^ 2 * M ^ 2) * (3 * γ) ≤
        (Real.sqrt (2 / 3) * k ^ 2 * R ^ 2 * M ^ 2) *
          (Real.sqrt (2 / 3) * k ^ 2 * R ^ 2 * M) * (3 * γ) :=
      mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) hlarge) (by positivity)
    calc (Real.sqrt (2 / 3) * k ^ 2 * R ^ 2 * M ^ 2) * (3 * γ)
        ≤ (Real.sqrt (2 / 3) * k ^ 2 * R ^ 2 * M ^ 2) *
            (Real.sqrt (2 / 3) * k ^ 2 * R ^ 2 * M) * (3 * γ) := h1
      _ = (Real.sqrt (2 / 3) * Real.sqrt (2 / 3)) * 3 * k ^ 4 * R ^ 4 * M ^ 3 * γ := by ring
      _ = 2 * k ^ 4 * R ^ 4 * M ^ 3 * γ := by rw [hsq]; ring
  linarith

/-- **Quadratic damped lower bound:**
`‖u‖_∞ ≤ tightDampedResolventBound3D k R M γ * ‖u - V_k η u‖`. -/
theorem norm_le_tightDampedResolventBound_mul {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M γ : ℝ}
    (hM : 0 ≤ M) (hγ : 0 < γ) (η : LInfR3 X) (hηM : ‖η‖ ≤ M)
    (hdamp : ∀ᵐ y ∂((volume : Measure R3).restrict X), γ ≤ (η y).im) (u : LInfR3 X) :
    ‖u‖ ≤ tightDampedResolventBound3D k R M γ *
      ‖u - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) u‖ := by
  have hπ := Real.pi_pos
  set ηL := lInfToSupportedL2 hX hR hXsub η
  set g : LInfR3 X := u - helmholtzVolumeBilin k hX hR hXsub ηL u
  set μX : Measure R3 := (volume : Measure R3).restrict X
  set I := ∫ y, ‖u y‖ ^ 2 ∂μX
  set G := ∫ y, ‖g y‖ ^ 2 ∂μX
  have := ExplicitResolventBound3D.isFiniteMeasure_restrict_X hXsub
  have hcoerc : Real.sqrt I ≤ (M / γ) * Real.sqrt G :=
    damped_L2_coercivity_3D hk hX hR hXsub hM hγ η hηM hdamp u
  have hG_bd : G ≤ ballVol R * ‖g‖ ^ 2 := by
    have hvol : (volume X).toReal ≤ ballVol R := by
      have h1 : volume X ≤ volume (closedBall (0 : R3) R) := measure_mono hXsub
      rw [volume_closedBall_R3 0 hR.le] at h1
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hmono : ∫ y, ‖g y‖ ^ 2 ∂μX ≤ ∫ _y, ‖g‖ ^ 2 ∂μX := by
      refine integral_mono_ae (integrable_norm_sq_lInf hXsub g) (integrable_const _) ?_
      filter_upwards [RellichVolumePotential3DND.ae_norm_le_LInfR3_norm g] with y hy
      exact pow_le_pow_left₀ (norm_nonneg _) hy 2
    rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_right hvol (sq_nonneg _))
  have hrtG : Real.sqrt G ≤ Real.sqrt (ballVol R) * ‖g‖ := by
    calc Real.sqrt G ≤ Real.sqrt (ballVol R * ‖g‖ ^ 2) := Real.sqrt_le_sqrt hG_bd
      _ = Real.sqrt (ballVol R) * Real.sqrt (‖g‖ ^ 2) :=
          Real.sqrt_mul (ballVol_nonneg hR.le) _
      _ = Real.sqrt (ballVol R) * ‖g‖ := by rw [Real.sqrt_sq (norm_nonneg g)]
  have hVu : ∀ᵐ x ∂μX,
      (helmholtzVolumeBilin k hX hR hXsub ηL u : R3 → ℂ) x = helmholtzVolumeRaw k ηL u x := by
    rw [helmholtzVolumeBilin_apply]; exact helmholtzVolumeOp_coeFn k hX hR hXsub ηL u
  have hκ := kappa_nonneg k R hM
  have h1 : ‖u‖ ≤ ‖g‖ + kappa k R M * Real.sqrt I := by
    refine norm_le_of_ae_bound_top u (by positivity) ?_
    filter_upwards [RellichVolumePotential3DND.ae_norm_le_LInfR3_norm g,
      Lp.coeFn_sub u (helmholtzVolumeBilin k hX hR hXsub ηL u), hVu, ae_restrict_mem hX]
      with y h4 h5 h6 hy
    have hyR : ‖y‖ ≤ R := by
      have := hXsub hy; rwa [mem_closedBall, dist_zero_right] at this
    have hW := norm_helmholtzVolumeRaw_le_kappa hX hR hXsub k hM η hηM u hyR
    have hgy : (g : R3 → ℂ) y = u y - helmholtzVolumeRaw k ηL u y := by
      change ((u - helmholtzVolumeBilin k hX hR hXsub ηL u : LInfR3 X) : R3 → ℂ) y = _
      rw [h5, Pi.sub_apply, h6]
    calc ‖u y‖ = ‖(u y - helmholtzVolumeRaw k ηL u y) + helmholtzVolumeRaw k ηL u y‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖u y - helmholtzVolumeRaw k ηL u y‖ + ‖helmholtzVolumeRaw k ηL u y‖ := norm_add_le _ _
      _ ≤ ‖g‖ + kappa k R M * Real.sqrt I := add_le_add (by rw [← hgy]; exact h4) hW
  have hprod : kappa k R M * (M / γ) * Real.sqrt (ballVol R) =
      Real.sqrt (2 / 3) * k ^ 2 * R ^ 2 * M ^ 2 / γ := by
    have hkb : kappa k R M * Real.sqrt (ballVol R) = Real.sqrt (2 / 3) * k ^ 2 * R ^ 2 * M := by
      unfold kappa ballVol
      rw [show k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * M * Real.sqrt (4 * Real.pi / 3 * R ^ 3) =
        k ^ 2 * M * (Real.sqrt (R / (2 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3)) by ring,
        ← Real.sqrt_mul (by positivity)]
      have heq : R / (2 * Real.pi) * (4 * Real.pi / 3 * R ^ 3) = (2 / 3) * (R ^ 2) ^ 2 := by
        field_simp [hπ.ne']; ring
      rw [heq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (sq_nonneg R)]; ring
    calc kappa k R M * (M / γ) * Real.sqrt (ballVol R)
        = (kappa k R M * Real.sqrt (ballVol R)) * (M / γ) := by ring
      _ = (Real.sqrt (2 / 3) * k ^ 2 * R ^ 2 * M) * (M / γ) := by rw [hkb]
      _ = Real.sqrt (2 / 3) * k ^ 2 * R ^ 2 * M ^ 2 / γ := by ring
  calc ‖u‖ ≤ ‖g‖ + kappa k R M * Real.sqrt I := h1
    _ ≤ ‖g‖ + kappa k R M * ((M / γ) * Real.sqrt G) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hcoerc hκ)
    _ ≤ ‖g‖ + kappa k R M * ((M / γ) * (Real.sqrt (ballVol R) * ‖g‖)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hrtG (by positivity)) hκ)
    _ = (1 + kappa k R M * (M / γ) * Real.sqrt (ballVol R)) * ‖g‖ := by ring
    _ = tightDampedResolventBound3D k R M γ * ‖g‖ := by rw [hprod]; rfl

/-- **Wave 2 strictly damped resolvent bound:** for every `k > 0`, `γ ≤ Im η` a.e. (`γ > 0`,
`Re η` of any sign), and `‖η‖_∞ ≤ M`:
`‖(1 - V_k η)⁻¹‖_{L^∞ → L^∞} ≤ 1 + √(2 / 3) * k² * R² * M² / γ`. -/
theorem isUnit_and_norm_lsResolvent_le_tight_damped {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M γ : ℝ}
    (hM : 0 ≤ M) (hγ : 0 < γ) (η : LInfR3 X) (hηM : ‖η‖ ≤ M)
    (hdamp : ∀ᵐ y ∂((volume : Measure R3).restrict X), γ ≤ (η y).im) :
    IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)) ∧
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ ≤
        tightDampedResolventBound3D k R M γ := by
  have hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im := by
    filter_upwards [hdamp] with y hy; linarith
  have hunit := isUnit_of_passive hk hX hR hXsub η hp
  refine ⟨hunit, ?_⟩
  have hΛ : 0 < tightDampedResolventBound3D k R M γ :=
    tightDampedResolventBound3D_pos k R M hγ.le
  have h := PassiveResolventBound3D.norm_inverse_le_of_lowerBound _ hunit (inv_pos.2 hΛ)
    fun u => by
      have hbd := norm_le_tightDampedResolventBound_mul hk hX hR hXsub hM hγ η hηM hdamp u
      change (tightDampedResolventBound3D k R M γ)⁻¹ * ‖u‖ ≤
        ‖u - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) u‖
      rw [inv_mul_le_iff₀ hΛ]
      exact hbd
  rwa [inv_inv] at h

/-- Wave 2 tight active radius around any strictly damped background `η₀` (`γ ≤ Im η₀`). -/
def tightElemActiveDampedRadiusWave2 (k R M γ : ℝ) : ℝ :=
  (2 * tightElemContrastLip3D k R * tightDampedResolventBound3D k R M γ + 1)⁻¹

/-- **Wave 2 active perturbation ball around a strictly damped medium** (`O(k⁻⁴ R⁻⁴ M⁻² γ)`
radius, vs `O(k⁻⁶ R⁻⁶ M⁻³ γ)` in `AH9`). -/
theorem isUnit_and_norm_lsResolvent_le_tight_nearDamped_wave2 {k : ℝ} {X : Set R3} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    {M γ : ℝ} (hM : 0 ≤ M) (hγ : 0 < γ) (η₀ η : LInfR3 X)
    (hd₀ : ∀ᵐ y ∂((volume : Measure R3).restrict X), γ ≤ (η₀ y).im) (hη₀M : ‖η₀‖ ≤ M)
    (hη : ‖η - η₀‖ ≤ tightElemActiveDampedRadiusWave2 k R M γ) :
    IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)) ∧
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ ≤
        2 * tightDampedResolventBound3D k R M γ := by
  obtain ⟨hu₀, hΛ₀⟩ :=
    isUnit_and_norm_lsResolvent_le_tight_damped hk hX hR hXsub hM hγ η₀ hη₀M hd₀
  have hV : ‖helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) -
      helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀)‖ ≤
      tightElemContrastLip3D k R * ‖η - η₀‖ := by
    rw [← map_sub, ← map_sub]
    exact norm_helmholtzVolumeBilin_lInf_le_tight k hX hR hXsub (η - η₀)
  have hΛt := tightDampedResolventBound3D_pos k R M hγ.le
  have hc := tightElemContrastLip3D_nonneg k R
  have hden : 0 < 2 * tightElemContrastLip3D k R * tightDampedResolventBound3D k R M γ + 1 := by
    positivity
  have hsmall : tightDampedResolventBound3D k R M γ *
      (tightElemContrastLip3D k R * ‖η - η₀‖) ≤ 1 / 2 := by
    have hη0 : 0 ≤ ‖η - η₀‖ := norm_nonneg _
    have hm := mul_le_mul_of_nonneg_right hη hden.le
    rw [tightElemActiveDampedRadiusWave2, inv_mul_cancel₀ hden.ne'] at hm
    have hexp : ‖η - η₀‖ *
        (2 * tightElemContrastLip3D k R * tightDampedResolventBound3D k R M γ + 1) =
        2 * (tightDampedResolventBound3D k R M γ * (tightElemContrastLip3D k R * ‖η - η₀‖)) +
          ‖η - η₀‖ := by ring
    linarith
  have hsmall_V : tightDampedResolventBound3D k R M γ *
      ‖helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) -
        helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀)‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hV hΛt.le).trans hsmall
  exact isUnit_sub_two_le_of_half hu₀ hΛ₀ hsmall_V

end TightDampedCoercivity

/-! ### Section 3: Choice-free Ewald parametrization & RMS `L²` average noise -/

section L2AvgNoise

/-- Choice-free Ewald-ball direction pair `(ω, θ) ∈ S² × S²` realizing `(k / 2π)(ω - θ) = ξ`,
built from `cgoFrame ξ 1`. -/
def ewaldDirPair (k : ℝ) (ξ : R3) : R3 × R3 :=
  let v := (Real.pi / k) • ξ
  let e₁ := cgoFrame ξ 1
  let t := Real.sqrt (1 - ‖v‖ ^ 2)
  (v + t • e₁, -v + t • e₁)

theorem ewaldDirPair_unit_left {k : ℝ} (hk : 0 < k) {ξ : R3} (hξ : ξ ∈ ewaldBall k) :
    ‖(ewaldDirPair k ξ).1‖ = 1 := by
  have hπ := Real.pi_pos
  have hv_le : ‖(Real.pi / k) • ξ‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h := mem_closedBall_zero_iff.mp hξ
    rw [abs_of_pos hk] at h
    calc Real.pi / k * ‖ξ‖ ≤ Real.pi / k * (k / Real.pi) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 1 := by field_simp [hπ.ne', hk.ne']
  have hvsq : ‖(Real.pi / k) • ξ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ((Real.pi / k) • ξ)]
  have horth : ⟪(Real.pi / k) • ξ, cgoFrame ξ 1⟫ = 0 := by
    rw [real_inner_smul_left, cgoFrame_inner_one ξ, mul_zero]
  have he1 : ‖cgoFrame ξ 1‖ = 1 := (cgoFrame ξ).orthonormal.1 1
  have hsq : ‖(ewaldDirPair k ξ).1‖ ^ 2 = 1 := by
    dsimp only [ewaldDirPair]
    rw [norm_add_sq_real, real_inner_smul_right, horth, mul_zero, mul_zero, add_zero,
      norm_smul (Real.sqrt _), Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by linarith), he1, one_pow, mul_one]
    ring
  nlinarith [norm_nonneg (ewaldDirPair k ξ).1]

theorem ewaldDirPair_unit_right {k : ℝ} (hk : 0 < k) {ξ : R3} (hξ : ξ ∈ ewaldBall k) :
    ‖(ewaldDirPair k ξ).2‖ = 1 := by
  have hπ := Real.pi_pos
  have hv_le : ‖(Real.pi / k) • ξ‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h := mem_closedBall_zero_iff.mp hξ
    rw [abs_of_pos hk] at h
    calc Real.pi / k * ‖ξ‖ ≤ Real.pi / k * (k / Real.pi) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = 1 := by field_simp [hπ.ne', hk.ne']
  have hvsq : ‖(Real.pi / k) • ξ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ((Real.pi / k) • ξ)]
  have horth : ⟪-((Real.pi / k) • ξ), cgoFrame ξ 1⟫ = 0 := by
    rw [inner_neg_left, real_inner_smul_left, cgoFrame_inner_one ξ, mul_zero, neg_zero]
  have he1 : ‖cgoFrame ξ 1‖ = 1 := (cgoFrame ξ).orthonormal.1 1
  have hsq : ‖(ewaldDirPair k ξ).2‖ ^ 2 = 1 := by
    dsimp only [ewaldDirPair]
    rw [norm_add_sq_real, real_inner_smul_right, horth, mul_zero, mul_zero, add_zero, norm_neg,
      norm_smul (Real.sqrt _), Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by linarith), he1, one_pow, mul_one]
    ring
  nlinarith [norm_nonneg (ewaldDirPair k ξ).2]

theorem ewaldDirPair_diff_eq {k : ℝ} (hk : k ≠ 0) (ξ : R3) :
    (k / (2 * Real.pi)) • ((ewaldDirPair k ξ).1 - (ewaldDirPair k ξ).2) = ξ := by
  have hπ := Real.pi_pos
  dsimp only [ewaldDirPair]
  have hsub : ((Real.pi / k) • ξ + Real.sqrt (1 - ‖(Real.pi / k) • ξ‖ ^ 2) • cgoFrame ξ 1) -
      (-((Real.pi / k) • ξ) + Real.sqrt (1 - ‖(Real.pi / k) • ξ‖ ^ 2) • cgoFrame ξ 1) =
      (2 * Real.pi / k) • ξ := by
    rw [add_sub_add_right_eq_sub, sub_neg_eq_add, ← add_smul]
    congr 1; ring
  rw [hsub, smul_smul, show k / (2 * Real.pi) * (2 * Real.pi / k) = 1 by
    field_simp [hπ.ne', hk], one_smul]

theorem measurable_cgoFrame_one : Measurable (fun ξ : R3 => cgoFrame ξ 1) := by
  have hu : Measurable cgoUnit :=
    continuous_norm.measurable.inv.smul measurable_id
  have hcoord : Measurable (fun ξ : R3 => |cgoUnit ξ 0|) :=
    continuous_abs.measurable.comp ((EuclideanSpace.proj (0 : Fin 3)).continuous.measurable.comp hu)
  have hax : Measurable cgoRefAxis := by
    change Measurable (fun ξ : R3 =>
      if |cgoUnit ξ 0| ≤ 1 / 2 then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1)
    exact Measurable.ite (measurableSet_le hcoord measurable_const)
      measurable_const measurable_const
  have hinner : Measurable (fun ξ : R3 => ⟪cgoRefAxis ξ, cgoUnit ξ⟫) :=
    continuous_inner.measurable.comp (hax.prodMk hu)
  have hraw : Measurable cgoPerpRaw := by
    change Measurable (fun ξ : R3 => cgoRefAxis ξ - ⟪cgoRefAxis ξ, cgoUnit ξ⟫ • cgoUnit ξ)
    exact hax.sub (hinner.smul hu)
  have hinv : Measurable (fun ξ : R3 => ‖cgoPerpRaw ξ‖⁻¹) :=
    (continuous_norm.measurable.comp hraw).inv
  have hperp : Measurable cgoPerp := by
    change Measurable (fun ξ : R3 => ‖cgoPerpRaw ξ‖⁻¹ • cgoPerpRaw ξ)
    exact hinv.smul hraw
  have heq : (fun ξ : R3 => cgoFrame ξ 1) =
      fun ξ : R3 => if ξ = 0 then EuclideanSpace.basisFun (Fin 3) ℝ 1 else cgoPerp ξ := by
    ext ξ
    by_cases hξ : ξ = 0
    · simp [hξ, cgoFrame_zero]
    · simp [hξ, cgoFrame_of_ne_zero hξ, pairFrame_apply_one]
  rw [heq]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const hperp

theorem measurable_ewaldDirPair (k : ℝ) : Measurable (ewaldDirPair k) := by
  have hv : Measurable (fun ξ : R3 => (Real.pi / k) • ξ) :=
    (continuous_const_smul (Real.pi / k)).measurable
  have ht : Measurable (fun ξ : R3 => Real.sqrt (1 - ‖(Real.pi / k) • ξ‖ ^ 2)) :=
    Real.continuous_sqrt.measurable.comp
      (measurable_const.sub ((continuous_norm.measurable.comp hv).pow_const 2))
  have hte : Measurable (fun ξ : R3 =>
      Real.sqrt (1 - ‖(Real.pi / k) • ξ‖ ^ 2) • cgoFrame ξ 1) :=
    ht.smul measurable_cgoFrame_one
  exact (hv.add hte).prodMk (hv.neg.add hte)

/-- **`L²` Fourier bound on `spectralProj`:**
`∫_Ω ‖𝓕 g ξ‖² ≤ δ²` implies `‖P_Ω g‖ ≤ δ`. -/
theorem norm_spectralProj_le_of_fourier_L2 {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (g : L2R d)
    (hg : Integrable (g : EuclideanSpace ℝ (Fin d) → ℂ) volume) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hL2 : ∫ ξ in Ω, ‖𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ ^ 2 ≤ δ ^ 2) :
    ‖spectralProj Ω hΩ g‖ ≤ δ := by
  have hF : 𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      ((𝓕 g : L2R d) : EuclideanSpace ℝ (Fin d) → ℂ) := by
    have h := fourier_ae_eq_L2_Rd hg (Lp.memLp g)
    rwa [Lp.toLp_coeFn] at h
  have hsq : ‖spectralProj Ω hΩ g‖ ^ 2 =
      ∫ ξ in Ω, ‖𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ ^ 2 := by
    rw [← Lp.norm_fourier_eq, fourier_spectralProj, norm_spatialProj_sq]
    exact integral_congr_ae (ae_restrict_of_ae (hF.mono fun ξ hξ => by simp only [hξ]))
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hδ0 two_ne_zero).mp (hsq ▸ hL2)

/-- **RMS `L²` band-average bound on `spectralProj`:**
`(vol Ω)⁻¹ ∫_Ω ‖𝓕 g ξ‖² ≤ M_rms²` implies `‖P_Ω g‖ ≤ √vol(Ω) · M_rms`. -/
theorem norm_spectralProj_band_le_rms {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (g : L2R d)
    (hg : Integrable (g : EuclideanSpace ℝ (Fin d) → ℂ) volume) {M_rms : ℝ} (hM0 : 0 ≤ M_rms)
    (hrms : ∫ ξ in Ω, ‖𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ ^ 2 ≤
      (volume Ω).toReal * M_rms ^ 2) :
    ‖spectralProj Ω hΩ g‖ ≤ Real.sqrt (volume Ω).toReal * M_rms := by
  refine norm_spectralProj_le_of_fourier_L2 hΩ g hg (by positivity) ?_
  rwa [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]

private theorem norm_spectralProj_ewaldBall_le_of_rms {X : Set R3} {hX : MeasurableSet X}
    {k δ_rms Lip : ℝ} (hk : 0 < k) (hXfin : volume X ≠ ⊤) (hδ : 0 ≤ δ_rms) (hLip0 : 0 ≤ Lip)
    (u : SupportedL2 X hX) (f : R3 → ℝ) (hf_nn : ∀ ξ, 0 ≤ f ξ)
    (hpt_born : ∀ ξ ∈ ewaldBall k,
      ‖bornFarField k u (ewaldDirPair k ξ).1 (ewaldDirPair k ξ).2‖ ≤ f ξ + Lip)
    (hf2 : IntegrableOn (fun ξ => f ξ ^ 2) (ewaldBall k) volume)
    (hrms : ∫ ξ in ewaldBall k, f ξ ^ 2 ≤ (volume (ewaldBall k)).toReal * δ_rms ^ 2) :
    ‖spectralProj (ewaldBall k) (measurableSet_ewaldBall k) (u : L2R 3)‖ ≤
      ewaldConst k * (δ_rms + Lip) := by
  have hπ := Real.pi_pos
  set Ω := ewaldBall k
  set μΩ : Measure R3 := (volume : Measure R3).restrict Ω
  have hΩfin : volume Ω ≠ ⊤ := volume_ewaldBall_ne_top k
  have : IsFiniteMeasure μΩ := isFiniteMeasure_restrict.mpr hΩfin
  have hpt : ∀ ξ ∈ Ω, ‖𝓕 ((u : L2R 3) : R3 → ℂ) ξ‖ ≤ (4 * Real.pi / k ^ 2) * (f ξ + Lip) := by
    intro ξ hξ
    have hB : bornFarField k u (ewaldDirPair k ξ).1 (ewaldDirPair k ξ).2 =
        ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * 𝓕 ((u : L2R 3) : R3 → ℂ) ξ := by
      rw [bornFarField_eq_fourier, ewaldDirPair_diff_eq hk.ne' ξ]
    have hle := hpt_born ξ hξ
    rw [hB, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
    have hc : 0 < k ^ 2 / (4 * Real.pi) := by positivity
    rw [show 4 * Real.pi / k ^ 2 = (k ^ 2 / (4 * Real.pi))⁻¹ by field_simp [hπ.ne', hk.ne'],
      le_inv_mul_iff₀ hc]
    exact hle
  have hf_meas : AEStronglyMeasurable f μΩ := by
    have hsq : AEStronglyMeasurable (fun ξ => f ξ ^ 2) μΩ := hf2.aestronglyMeasurable
    have hrt : (fun ξ => Real.sqrt (f ξ ^ 2)) = f := by
      ext ξ; exact Real.sqrt_sq (hf_nn ξ)
    rw [← hrt]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable hsq
  have hf_int : Integrable f μΩ := by
    refine (hf2.add (integrable_const (1 : ℝ))).mono' hf_meas (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (hf_nn ξ)]
    change f ξ ≤ f ξ ^ 2 + 1
    nlinarith [sq_nonneg (f ξ - 1)]
  have hF_aesm : AEStronglyMeasurable (fun ξ => ‖𝓕 ((u : L2R 3) : R3 → ℂ) ξ‖ ^ 2) μΩ := by
    have hF := fourier_ae_eq_L2_Rd (integrable_of_mem_supportedL2 hXfin u) (Lp.memLp (u : L2R 3))
    rw [Lp.toLp_coeFn] at hF
    exact ((Lp.aestronglyMeasurable (𝓕 (u : L2R 3))).congr hF.symm).restrict.norm.pow 2
  have hsum_int : Integrable (fun ξ => ((4 * Real.pi / k ^ 2) * (f ξ + Lip)) ^ 2) μΩ := by
    have heq : (fun ξ => ((4 * Real.pi / k ^ 2) * (f ξ + Lip)) ^ 2) =
        fun ξ => (4 * Real.pi / k ^ 2) ^ 2 * ((f ξ ^ 2 + 2 * Lip * f ξ) + Lip ^ 2) := by
      ext ξ; ring
    rw [heq]
    exact ((hf2.add (hf_int.const_mul (2 * Lip))).add (integrable_const _)).const_mul _
  have hF_int : Integrable (fun ξ => ‖𝓕 ((u : L2R 3) : R3 → ℂ) ξ‖ ^ 2) μΩ := by
    refine hsum_int.mono' hF_aesm ?_
    filter_upwards [ae_restrict_mem (measurableSet_ewaldBall k)] with ξ hξ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hpt ξ hξ) 2
  have hmono : ∫ ξ in Ω, ‖𝓕 ((u : L2R 3) : R3 → ℂ) ξ‖ ^ 2 ≤
      (4 * Real.pi / k ^ 2) ^ 2 * ∫ ξ, (f ξ + Lip) ^ 2 ∂μΩ := by
    calc ∫ ξ in Ω, ‖𝓕 ((u : L2R 3) : R3 → ℂ) ξ‖ ^ 2
        ≤ ∫ ξ, ((4 * Real.pi / k ^ 2) * (f ξ + Lip)) ^ 2 ∂μΩ :=
          integral_mono_ae hF_int hsum_int <| by
            filter_upwards [ae_restrict_mem (measurableSet_ewaldBall k)] with ξ hξ
            exact pow_le_pow_left₀ (norm_nonneg _) (hpt ξ hξ) 2
      _ = (4 * Real.pi / k ^ 2) ^ 2 * ∫ ξ, (f ξ + Lip) ^ 2 ∂μΩ := by
          rw [show (fun ξ => ((4 * Real.pi / k ^ 2) * (f ξ + Lip)) ^ 2) =
            fun ξ => (4 * Real.pi / k ^ 2) ^ 2 * (f ξ + Lip) ^ 2 from by ext ξ; ring,
            integral_const_mul]
  have hmink : Real.sqrt (∫ ξ, (f ξ + Lip) ^ 2 ∂μΩ) ≤
      Real.sqrt (∫ ξ, f ξ ^ 2 ∂μΩ) + Real.sqrt (∫ _ξ, Lip ^ 2 ∂μΩ) :=
    sqrt_integral_add_sq_le μΩ hf2 (integrable_const _) (hf_int.mul_const Lip)
  have hconst_int : Real.sqrt (∫ _ξ, Lip ^ 2 ∂μΩ) = Real.sqrt (volume Ω).toReal * Lip := by
    rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ,
      Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_sq hLip0]
  have hrms_rt : Real.sqrt (∫ ξ, f ξ ^ 2 ∂μΩ) ≤ Real.sqrt (volume Ω).toReal * δ_rms := by
    calc Real.sqrt (∫ ξ, f ξ ^ 2 ∂μΩ)
        ≤ Real.sqrt ((volume Ω).toReal * δ_rms ^ 2) := Real.sqrt_le_sqrt hrms
      _ = Real.sqrt (volume Ω).toReal * Real.sqrt (δ_rms ^ 2) :=
          Real.sqrt_mul ENNReal.toReal_nonneg _
      _ = Real.sqrt (volume Ω).toReal * δ_rms := by rw [Real.sqrt_sq hδ]
  have hRHS_nn : 0 ≤ ewaldConst k * (δ_rms + Lip) := by
    have := ewaldConst_nonneg k; positivity
  refine norm_spectralProj_le_of_fourier_L2 (measurableSet_ewaldBall k) (u : L2R 3)
    (integrable_of_mem_supportedL2 hXfin u) hRHS_nn ?_
  have hsum_le : Real.sqrt (∫ ξ, (f ξ + Lip) ^ 2 ∂μΩ) ≤
      Real.sqrt (volume Ω).toReal * (δ_rms + Lip) := by
    calc Real.sqrt (∫ ξ, (f ξ + Lip) ^ 2 ∂μΩ)
        ≤ Real.sqrt (∫ ξ, f ξ ^ 2 ∂μΩ) + Real.sqrt (∫ _ξ, Lip ^ 2 ∂μΩ) := hmink
      _ ≤ Real.sqrt (volume Ω).toReal * δ_rms + Real.sqrt (volume Ω).toReal * Lip := by
          rw [hconst_int]; exact add_le_add hrms_rt le_rfl
      _ = Real.sqrt (volume Ω).toReal * (δ_rms + Lip) := by ring
  have hsq_le : ∫ ξ, (f ξ + Lip) ^ 2 ∂μΩ ≤
      (Real.sqrt (volume Ω).toReal * (δ_rms + Lip)) ^ 2 := by
    rw [← Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsum_le 2
  calc ∫ ξ in Ω, ‖𝓕 ((u : L2R 3) : R3 → ℂ) ξ‖ ^ 2
      ≤ (4 * Real.pi / k ^ 2) ^ 2 * ∫ ξ, (f ξ + Lip) ^ 2 ∂μΩ := hmono
    _ ≤ (4 * Real.pi / k ^ 2) ^ 2 *
          (Real.sqrt (volume Ω).toReal * (δ_rms + Lip)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
    _ = (ewaldConst k * (δ_rms + Lip)) ^ 2 := by unfold ewaldConst; ring

/-- **Tight RMS `L²`-average high-frequency Schur-Born Sobolev stability (3D):**
the worst-case `sup_{S² × S²}` noise assumption is replaced by the `L²` RMS error over the
choice-free Ewald section `ξ ↦ ewaldDirPair k ξ` with the exact same constant `8 / √(3 k)`. -/
theorem tight_L2_avg_highFreq_born_sobolev_stability_3D {X : Set R3} (hX : MeasurableSet X)
    {R k q θ α S_H δ_rms : ℝ} (hR : 0 < R) (hk : 0 < k) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hα : 0 < α) (hSH : 0 ≤ S_H) (hδ : 0 ≤ δ_rms) {η₁ η₂ : LInfR3 X}
    (h₁ : tightElemContrastLip3D k R * ‖η₁‖ ≤ q)
    (h₂ : tightElemContrastLip3D k R * ‖η₂‖ ≤ q)
    (hsmall : 4 / (3 * Real.sqrt Real.pi) * (k * R) ^ (3 / 2 : ℝ) *
      schurNonlinearFactor3D q ≤ θ)
    (hsob : HasSobolevBound α S_H (contrastExt X (η₁ - η₂)))
    (hint : IntegrableOn (fun ξ : R3 =>
      ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) (ewaldDirPair k ξ).2)
          (ewaldDirPair k ξ).1 -
        farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) (ewaldDirPair k ξ).2)
          (ewaldDirPair k ξ).1‖ ^ 2) (ewaldBall k) volume)
    (hdata_rms : ∫ ξ in ewaldBall k,
      ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) (ewaldDirPair k ξ).2)
          (ewaldDirPair k ξ).1 -
        farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) (ewaldDirPair k ξ).2)
          (ewaldDirPair k ξ).1‖ ^ 2 ≤
      (volume (ewaldBall k)).toReal * δ_rms ^ 2) :
    ‖contrastExtL2 hX hR hXsub (η₁ - η₂)‖ ≤
      (1 - θ)⁻¹ * Real.sqrt ((8 / Real.sqrt (3 * k) * δ_rms) ^ 2 +
        (Real.pi ^ α * S_H * k ^ (-α)) ^ 2) := by
  have hXfin : volume X ≠ ⊤ := volume_ne_top_of_subset_closedBall hXsub
  set u₁ : SupportedL2 X hX := lInfToSupportedL2 hX hR hXsub η₁
  set u₂ : SupportedL2 X hX := lInfToSupportedL2 hX hR hXsub η₂
  have hdiff_coe : ((u₁ - u₂ : SupportedL2 X hX) : L2R 3) = contrastExtL2 hX hR hXsub (η₁ - η₂) :=
    by rw [← map_sub (lInfToSupportedL2 hX hR hXsub), lInfToSupportedL2_coe]
  set u := contrastExtL2 hX hR hXsub (η₁ - η₂)
  set P := spectralProj (ewaldBall k) (measurableSet_ewaldBall k) u
  have hdiff_norm : ‖u₁ - u₂‖ = ‖u‖ := by
    change ‖((u₁ - u₂ : SupportedL2 X hX) : L2R 3)‖ = _; rw [hdiff_coe]
  set Lip := measBound k X * schurNonlinearFactor3D q * ‖u₁ - u₂‖
  have hfac0 := schurNonlinearFactor3D_nonneg hq0 hq1
  have hm0 := measBound_nonneg k X
  have hLip0 : 0 ≤ Lip := by positivity
  have hP_bd : ‖P‖ ≤ ewaldConst k * (δ_rms + Lip) := by
    have hspec := norm_spectralProj_ewaldBall_le_of_rms hk hXfin hδ hLip0 (u₁ - u₂)
      (fun ξ => ‖farFieldAmplitude3D k u₁ (totalField k hX hR hXsub u₁ (ewaldDirPair k ξ).2)
            (ewaldDirPair k ξ).1 -
          farFieldAmplitude3D k u₂ (totalField k hX hR hXsub u₂ (ewaldDirPair k ξ).2)
            (ewaldDirPair k ξ).1‖)
      (fun _ => norm_nonneg _)
      (fun ξ _ => by
        rw [bornFarField_sub k hXfin u₁ u₂]
        have hR1 := norm_farField_sub_born_sub_le_schur k hX hXfin hR hXsub
          (ewaldDirPair k ξ).1 (ewaldDirPair k ξ).2 hq0 hq1 h₁ h₂
        exact complex_diff_norm_le.trans (add_le_add le_rfl hR1))
      hint hdata_rms
    rwa [hdiff_coe] at hspec
  have hEL : ewaldConst k * Lip ≤ θ * ‖u‖ := by
    dsimp only [Lip]; rw [hdiff_norm]
    have hc : ewaldConst k * (measBound k X * schurNonlinearFactor3D q) ≤ θ := by
      calc ewaldConst k * (measBound k X * schurNonlinearFactor3D q)
          = (ewaldConst k * measBound k X) * schurNonlinearFactor3D q := by ring
        _ ≤ (4 / (3 * Real.sqrt Real.pi) * (k * R) ^ (3 / 2 : ℝ)) *
              schurNonlinearFactor3D q :=
            mul_le_mul_of_nonneg_right (ewaldConst_mul_measBound_le hk hR hXsub) hfac0
        _ ≤ θ := hsmall
    calc ewaldConst k * (measBound k X * schurNonlinearFactor3D q * ‖u‖)
        = (ewaldConst k * (measBound k X * schurNonlinearFactor3D q)) * ‖u‖ := by ring
      _ ≤ θ * ‖u‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg u)
  have hP : ‖P‖ ≤ 8 / Real.sqrt (3 * k) * δ_rms + θ * ‖u‖ := by
    calc ‖P‖ ≤ ewaldConst k * (δ_rms + Lip) := hP_bd
      _ = ewaldConst k * δ_rms + ewaldConst k * Lip := mul_add _ _ _
      _ ≤ 8 / Real.sqrt (3 * k) * δ_rms + θ * ‖u‖ :=
          add_le_add (le_of_eq (by rw [ewaldConst_eq_elem hk])) hEL
  have htail := norm_sub_spectralProj_ewaldBall_le_of_sobolev hX hR hk hXsub (η₁ - η₂) hα hSH hsob
  have hpyth := spectralProj_pythagorean_3D (ewaldBall k) (measurableSet_ewaldBall k) u
  have hsq : ‖u‖ ^ 2 ≤ (8 / Real.sqrt (3 * k) * δ_rms + θ * ‖u‖) ^ 2 +
      (Real.pi ^ α * S_H * k ^ (-α)) ^ 2 := by
    rw [← hpyth]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg P) hP 2)
      (pow_le_pow_left₀ (norm_nonneg (u - P)) htail 2)
  exact sqrt_add_mul_sq_add_sq_le (norm_nonneg u) (by positivity) hθ0 hθ1 hsq

end L2AvgNoise

/-! ### Section 4: Machine-checked damped benchmarks & unified 5-clause capstone -/

section BenchmarksAndCapstone

/-- **Wave 2 damped benchmark at `k = 10`, `R = 1`, `M = 1`, `γ = 1/10`:**
`tightDampedResolventBound3D < 820` (vs old `dampedResolventBound > 66,000`, `81.6×` tighter). -/
theorem wave2_benchmark_damped_k10 :
    tightDampedResolventBound3D 10 1 1 (1 / 10) < 820 ∧
      66000 < dampedResolventBound 10 1 1 (1 / 10) := by
  constructor
  · unfold tightDampedResolventBound3D
    have hrt : Real.sqrt (2 / 3) < 819 / 1000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  · rw [dampedResolventBound_eq 10 (by norm_num) 1 (1 / 10)]
    norm_num

/-- **Wave 2 damped benchmark at `k = 20`, `R = 1`, `M = 1`, `γ = 1/10`:**
`tightDampedResolventBound3D < 3270` (vs old `dampedResolventBound > 1,066,000`, `326.5×`). -/
theorem wave2_benchmark_damped_k20 :
    tightDampedResolventBound3D 20 1 1 (1 / 10) < 3270 ∧
      1066000 < dampedResolventBound 20 1 1 (1 / 10) := by
  constructor
  · unfold tightDampedResolventBound3D
    have hrt : Real.sqrt (2 / 3) < 3269 / 4000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  · rw [dampedResolventBound_eq 20 (by norm_num) 1 (1 / 10)]
    norm_num

/-- **AH10 Capstone: Wave 2 practical lab-noise scattering bounds in 3D.** -/
theorem tight_lab_scattering_wave2_3D_capstone :
    (∀ {X : Set R3} (hX : MeasurableSet X) {R k q θ α S_H δ : ℝ}
      (hR : 0 < R) (_ : 0 < k) (hXsub : X ⊆ closedBall (0 : R3) R)
      (_ : 0 ≤ q) (_ : q < 1) (_ : 0 ≤ θ) (_ : θ < 1) (_ : 0 < α) (_ : 0 ≤ S_H) (_ : 0 ≤ δ)
      {η₁ η₂ : LInfR3 X},
      tightElemContrastLip3D k R * ‖η₁‖ ≤ q →
      tightElemContrastLip3D k R * ‖η₂‖ ≤ q →
      4 / (3 * Real.sqrt Real.pi) * (k * R) ^ (3 / 2 : ℝ) * schurNonlinearFactor3D q ≤ θ →
      HasSobolevBound α S_H (contrastExt X (η₁ - η₂)) →
      (∀ ω θ₀ : R3, ‖ω‖ = 1 → ‖θ₀‖ = 1 →
        ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ₀) ω -
          farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ₀) ω‖ ≤ δ) →
      ‖contrastExtL2 hX hR hXsub (η₁ - η₂)‖ ≤
        (1 - θ)⁻¹ * Real.sqrt ((8 / Real.sqrt (3 * k) * δ) ^ 2 +
          (Real.pi ^ α * S_H * k ^ (-α)) ^ 2)) ∧
    (∀ {k : ℝ}, 0 < k → ∀ {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
      (hXsub : X ⊆ closedBall (0 : R3) R) {M γ : ℝ}, 0 ≤ M → 0 < γ → ∀ (η : LInfR3 X),
      ‖η‖ ≤ M → (∀ᵐ y ∂((volume : Measure R3).restrict X), γ ≤ (η y).im) →
      IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)) ∧
        ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ ≤
          tightDampedResolventBound3D k R M γ) ∧
    (∀ {k : ℝ}, 0 < k → ∀ {ξ : R3}, ξ ∈ ewaldBall k →
      ‖(ewaldDirPair k ξ).1‖ = 1 ∧ ‖(ewaldDirPair k ξ).2‖ = 1 ∧
        (k / (2 * Real.pi)) • ((ewaldDirPair k ξ).1 - (ewaldDirPair k ξ).2) = ξ) ∧
    (∀ {X : Set R3} (hX : MeasurableSet X) {R k q θ α S_H δ_rms : ℝ}
      (hR : 0 < R) (_ : 0 < k) (hXsub : X ⊆ closedBall (0 : R3) R)
      (_ : 0 ≤ q) (_ : q < 1) (_ : 0 ≤ θ) (_ : θ < 1) (_ : 0 < α) (_ : 0 ≤ S_H) (_ : 0 ≤ δ_rms)
      {η₁ η₂ : LInfR3 X},
      tightElemContrastLip3D k R * ‖η₁‖ ≤ q →
      tightElemContrastLip3D k R * ‖η₂‖ ≤ q →
      4 / (3 * Real.sqrt Real.pi) * (k * R) ^ (3 / 2 : ℝ) * schurNonlinearFactor3D q ≤ θ →
      HasSobolevBound α S_H (contrastExt X (η₁ - η₂)) →
      IntegrableOn (fun ξ : R3 =>
        ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) (ewaldDirPair k ξ).2)
            (ewaldDirPair k ξ).1 -
          farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) (ewaldDirPair k ξ).2)
            (ewaldDirPair k ξ).1‖ ^ 2) (ewaldBall k) volume →
      ∫ ξ in ewaldBall k,
        ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) (ewaldDirPair k ξ).2)
            (ewaldDirPair k ξ).1 -
          farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) (ewaldDirPair k ξ).2)
            (ewaldDirPair k ξ).1‖ ^ 2 ≤
        (volume (ewaldBall k)).toReal * δ_rms ^ 2 →
      ‖contrastExtL2 hX hR hXsub (η₁ - η₂)‖ ≤
        (1 - θ)⁻¹ * Real.sqrt ((8 / Real.sqrt (3 * k) * δ_rms) ^ 2 +
          (Real.pi ^ α * S_H * k ^ (-α)) ^ 2)) ∧
    ((tightDampedResolventBound3D 10 1 1 (1 / 10) < 820 ∧
        66000 < dampedResolventBound 10 1 1 (1 / 10)) ∧
      (tightDampedResolventBound3D 20 1 1 (1 / 10) < 3270 ∧
        1066000 < dampedResolventBound 20 1 1 (1 / 10))) :=
  ⟨(by
     intro _ hX _ _ _ _ _ _ _ hR hk hXsub hq0 hq1 hθ0 hθ1 hα hSH hδ _ _ h₁ h₂ hsm hsob hdata
     exact schur_highFreq_born_sobolev_stability_3D hX hR hk hXsub hq0 hq1 hθ0 hθ1 hα hSH hδ
       h₁ h₂ hsm hsob hdata),
   (by
     intro _ hk _ hX _ hR hXsub _ _ hM hγ η hηM hdamp
     exact isUnit_and_norm_lsResolvent_le_tight_damped hk hX hR hXsub hM hγ η hηM hdamp),
   (by
     intro _ hk _ hξ
     exact ⟨ewaldDirPair_unit_left hk hξ, ewaldDirPair_unit_right hk hξ,
       ewaldDirPair_diff_eq hk.ne' _⟩),
   (by
     intro _ hX _ _ _ _ _ _ _ hR hk hXsub hq0 hq1 hθ0 hθ1 hα hSH hδ _ _ h₁ h₂ hsm hsob hi hr
     exact tight_L2_avg_highFreq_born_sobolev_stability_3D hX hR hk hXsub hq0 hq1 hθ0 hθ1 hα
       hSH hδ h₁ h₂ hsm hsob hi hr),
   ⟨wave2_benchmark_damped_k10, wave2_benchmark_damped_k20⟩⟩

end BenchmarksAndCapstone

end MathlibExt.Analysis.Scattering.TightLabScatteringBoundsWave2_3D
