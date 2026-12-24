/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D
public import MathlibExt.Analysis.Scattering.NoisyDataOnlyActiveBand3D
public import MathlibExt.Analysis.Scattering.ElementaryWiring3D
public import MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND

/-!
# Explicit Active-Media Resolvent Bounds, Joint Perturbation Boxes & Zero-`∃ δ₀` Thresholds (AH4)

This module closes the remaining explicitness gaps for active (possibly gain-bearing, `Im η < 0`)
and general non-resonant 3D Helmholtz contrasts:

1. **Simplified Contrast Lipschitz & Neumann Resolvent Bound (`Section 1`):**
   - `elemContrastLip3D k R = k² R² √(2 / 3)` equals `contrastLip k R` (`contrastLip_eq_elem`).
   - `isUnit_and_norm_lsResolvent_le_neumann`: for any `q ∈ [0, 1)` with `‖V_k η‖ ≤ q`,
     `1 - V_k η` is invertible with `‖(1 - V_k η)⁻¹‖ ≤ (1 - q)⁻¹`.
   - `isUnit_and_norm_lsResolvent_le_of_contrast_mul`: explicit contrast-norm corollary.
2. **Explicit Active Neighborhoods Around Passive & Strictly Damped Media (`Section 2`):**
   - `elemActivePassiveRadius3D` and `isUnit_and_norm_lsResolvent_le_nearPassive`: allows active
     gain (`Im η < 0`) within an elementary ball around any passive `η₀` (`‖η₀‖ ≤ M`), with
     resolvent bound `≤ 2 * elemResolventBound3D k R M`.
   - `elemActiveDampedRadius3D` and `isUnit_and_norm_lsResolvent_le_nearDamped`: allows active
     perturbations around any strictly damped `η₀` (`γ ≤ Im η₀`, `‖η₀‖ ≤ M`), with polynomial
     resolvent bound `≤ 2 * dampedResolventBound k R M γ`.
3. **Banach Approximate-Inverse Lemma & Explicit Joint `(k', η)` Box (`Section 3`):**
   - `isUnit_and_norm_inverse_of_approxInv`: two-sided approximate inverse `B` with
     `‖1 - A * B‖ ≤ q < 1` and `‖1 - B * A‖ ≤ q` implies `IsUnit A` and `‖A⁻¹‖ ≤ ‖B‖ / (1 - q)`.
   - `elemJointFreqRadius3D`, `elemJointContrastRadius3D`, and
     `isUnit_and_norm_lsResolvent_le_jointBox`: replaces the existential `∀ᶠ` neighborhood in
     `eventually_isUnit_and_norm_lsResolvent_le` with an explicit closed-form box in `ℝ × L^∞(X)`.
4. **Zero-`∃ δ₀` Elementary Active-Media Noise Threshold & Log Stability (`Section 4`):**
   - `elemActiveNoiseThreshold3D k R L M Λ α γ` (elementary closed form at any resolvent `Λ`).
   - `norm_sub_le_rate_of_noisy_farField_active_elemThreshold` (zero `∃ δ₀`).
   - Explicit zero-`∃ δ₀` corollaries on the near-passive ball, near-damped ball, active
     non-resonant ball, and active contraction band `k < activeNoisyBandRadius R M₂`.
5. **Unified 5-Clause Capstone (`Section 5`):**
   - `active_resolvent_bounds_closed_form_capstone`.

All results depend strictly on the standard axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ActiveResolventBounds3D

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal ComplexConjugate RealInnerProductSpace FourierTransform

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.PassiveResolventBound3D
open MathlibExt.Analysis.Scattering.ExplicitResolventBound3D
open MathlibExt.Analysis.Scattering.NoisyDualRunge3D
open MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability3D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate3D
open MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D
open MathlibExt.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D
open MathlibExt.Analysis.Scattering.ElementaryConstants3D
open MathlibExt.Analysis.Scattering.ElementaryWiring3D
open MathlibExt.Analysis.Scattering.NoisyDataOnlyActiveBand3D
open MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D

/-! ### Section 1: Simplified contrast Lipschitz constant & Neumann resolvent bound -/

section Neumann

/-- Elementary closed-form contrast Lipschitz constant `k² R² √(2 / 3)` (no `π`). -/
def elemContrastLip3D (k R : ℝ) : ℝ :=
  k ^ 2 * R ^ 2 * Real.sqrt (2 / 3)

theorem elemContrastLip3D_nonneg (k R : ℝ) : 0 ≤ elemContrastLip3D k R := by
  unfold elemContrastLip3D; positivity

/-- Product of the two square-root volume/Green factors simplifies to `R² √(2 / 3)`. -/
theorem sqrt_green_mul_sqrt_ballVol {R : ℝ} (hR : 0 ≤ R) :
    Real.sqrt (R / (2 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) =
      R ^ 2 * Real.sqrt (2 / 3) := by
  have hπ := Real.pi_pos
  rw [← Real.sqrt_mul (by positivity)]
  have heq : R / (2 * Real.pi) * (4 * Real.pi / 3 * R ^ 3) = (R ^ 2) ^ 2 * (2 / 3) := by
    field_simp
    ring
  rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg R)]

/-- `contrastLip k R` simplifies identically to `elemContrastLip3D k R = k² R² √(2 / 3)`. -/
theorem contrastLip_eq_elem (k : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    contrastLip k R = elemContrastLip3D k R := by
  unfold contrastLip elemContrastLip3D
  rw [mul_assoc, sqrt_green_mul_sqrt_ballVol hR, ← mul_assoc]

/-- **General Neumann resolvent bound:** if `‖V_k η‖ ≤ q < 1`, then `1 - V_k η` is invertible
with `‖(1 - V_k η)⁻¹‖ ≤ (1 - q)⁻¹` (no passivity or sign restriction on `Im η`). -/
theorem isUnit_and_norm_lsResolvent_le_neumann {k : ℝ} {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {q : ℝ}
    (hq1 : q < 1)
    (hV : ‖helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ ≤ q) :
    IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)) ∧
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ ≤ (1 - q)⁻¹ := by
  have hunit : IsUnit
      (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)) :=
    (Units.oneSub _ (hV.trans_lt hq1)).isUnit
  refine ⟨hunit, ?_⟩
  change ‖Ring.inverse (1 - helmholtzVolumeBilin k hX hR hXsub _)‖ ≤ (1 - q)⁻¹
  refine norm_inverse_le_of_lowerBound _ hunit (sub_pos.mpr hq1) fun u => ?_
  rw [sub_apply, one_apply_eq_self]
  have hVu : ‖helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) u‖ ≤
      q * ‖u‖ :=
    ((helmholtzVolumeBilin k hX hR hXsub _).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hV (norm_nonneg u))
  have hsub := norm_sub_norm_le u
    (helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) u)
  linarith

/-- Explicit `L^∞` contrast-norm Neumann resolvent bound for arbitrary complex contrasts. -/
theorem isUnit_and_norm_lsResolvent_le_of_contrast_mul {k : ℝ} {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {q : ℝ}
    (hq1 : q < 1) (hηq : elemContrastLip3D k R * ‖η‖ ≤ q) :
    IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)) ∧
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ ≤ (1 - q)⁻¹ := by
  have hV := ActiveNonResonantStabilityRecon3D.norm_helmholtzVolumeBilin_sub_le k hX hR hXsub η 0
  simp only [map_zero, sub_zero, contrastLip_eq_elem k hR.le] at hV
  exact isUnit_and_norm_lsResolvent_le_neumann hX hR hXsub η hq1 (hV.trans hηq)

end Neumann

/-! ### Section 2: Explicit active neighborhoods around passive & strictly damped backgrounds -/

section ActiveNeighborhoods

/-- Explicit radius around any passive background `η₀` (`‖η₀‖ ≤ M`) allowing active gain. -/
def elemActivePassiveRadius3D (k R M : ℝ) : ℝ :=
  (2 * elemContrastLip3D k R * elemResolventBound3D k R M + 1)⁻¹

theorem elemActivePassiveRadius3D_pos {k R M : ℝ} (hk : 0 < k) (hR : 0 < R) (hM : 0 ≤ M) :
    0 < elemActivePassiveRadius3D k R M := by
  have := elemContrastLip3D_nonneg k R
  have := elemResolventBound3D_pos hk hR hM
  unfold elemActivePassiveRadius3D; positivity

/-- Explicit radius around any strictly damped background `η₀` (`γ ≤ Im η₀`, `‖η₀‖ ≤ M`). -/
def elemActiveDampedRadius3D (k R M γ : ℝ) : ℝ :=
  (2 * elemContrastLip3D k R * dampedResolventBound k R M γ + 1)⁻¹

theorem elemActiveDampedRadius3D_pos (k : ℝ) {R M γ : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) (hγ : 0 ≤ γ) :
    0 < elemActiveDampedRadius3D k R M γ := by
  have := elemContrastLip3D_nonneg k R
  have := two_pos.le.trans (two_le_dampedResolventBound k hR hM hγ)
  unfold elemActiveDampedRadius3D; positivity

private theorem contrastRadius_le_of_Λ_le {k R Λ Λ' : ℝ} (hR : 0 ≤ R) (hΛ : 0 ≤ Λ)
    (hLL' : Λ ≤ Λ') :
    (2 * elemContrastLip3D k R * Λ' + 1)⁻¹ ≤ contrastRadius k R Λ := by
  have hc := elemContrastLip3D_nonneg k R
  unfold contrastRadius
  rw [contrastLip_eq_elem k hR]
  exact inv_anti₀ (by positivity) (by nlinarith)

/-- **Near-passive active resolvent bound:** every `η` (including `Im η < 0`) within
`elemActivePassiveRadius3D k R M` of a passive `η₀` (`‖η₀‖ ≤ M`) is non-resonant with
`‖(1 - V_k η)⁻¹‖ ≤ 2 * elemResolventBound3D k R M`. -/
theorem isUnit_and_norm_lsResolvent_le_nearPassive {k : ℝ} {X : Set R3} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    {M : ℝ} (hM : 0 ≤ M) (η₀ η : LInfR3 X)
    (hp₀ : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η₀ y).im) (hη₀M : ‖η₀‖ ≤ M)
    (hη : ‖η - η₀‖ ≤ elemActivePassiveRadius3D k R M) :
    IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)) ∧
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ ≤
        2 * elemResolventBound3D k R M := by
  have hunit₀ := isUnit_of_passive hk hX hR hXsub η₀ hp₀
  have hΛ₀ : resolventNorm k hX hR hXsub η₀ ≤ elemResolventBound3D k R M :=
    (norm_lsResolvent_le_explicit hX hR hXsub hk hM η₀ hp₀ hη₀M).trans
      (explicitResolventBound_le_elem hk hR hM)
  have hrad : elemActivePassiveRadius3D k R M ≤ ballRadius k hX hR hXsub η₀ :=
    contrastRadius_le_of_Λ_le hR.le (resolventNorm_nonneg k hX hR hXsub η₀) hΛ₀
  obtain ⟨hu, hbd⟩ := isUnit_and_norm_lsResolvent_le_of_norm_sub_le hX hR hXsub η₀ η hunit₀
    (hη.trans hrad)
  exact ⟨hu, hbd.trans (by linarith)⟩

/-- **Near-damped active resolvent bound:** every `η` (including `Im η < 0`) within
`elemActiveDampedRadius3D k R M γ` of a strictly damped `η₀` (`γ ≤ Im η₀`, `‖η₀‖ ≤ M`) is
non-resonant with polynomial bound `‖(1 - V_k η)⁻¹‖ ≤ 2 * dampedResolventBound k R M γ`. -/
theorem isUnit_and_norm_lsResolvent_le_nearDamped {k : ℝ} {X : Set R3} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    {M γ : ℝ} (hM : 0 ≤ M) (hγ : 0 < γ) (η₀ η : LInfR3 X)
    (hd₀ : ∀ᵐ y ∂((volume : Measure R3).restrict X), γ ≤ (η₀ y).im) (hη₀M : ‖η₀‖ ≤ M)
    (hη : ‖η - η₀‖ ≤ elemActiveDampedRadius3D k R M γ) :
    IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)) ∧
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ ≤
        2 * dampedResolventBound k R M γ := by
  obtain ⟨hunit₀, hΛ₀⟩ := isUnit_and_norm_lsResolvent_le_damped hk hX hR hXsub hM hγ η₀ hη₀M hd₀
  change resolventNorm k hX hR hXsub η₀ ≤ dampedResolventBound k R M γ at hΛ₀
  have hrad : elemActiveDampedRadius3D k R M γ ≤ ballRadius k hX hR hXsub η₀ :=
    contrastRadius_le_of_Λ_le hR.le (resolventNorm_nonneg k hX hR hXsub η₀) hΛ₀
  obtain ⟨hu, hbd⟩ := isUnit_and_norm_lsResolvent_le_of_norm_sub_le hX hR hXsub η₀ η hunit₀
    (hη.trans hrad)
  exact ⟨hu, hbd.trans (by linarith)⟩

end ActiveNeighborhoods

/-! ### Section 3: Banach approximate-inverse lemma & explicit joint `(k', η)` box -/

section JointPerturbation

/-- **Banach approximate-inverse lemma:** if `B` is a two-sided approximate inverse to `A` with
`‖1 - A * B‖ ≤ q < 1` and `‖1 - B * A‖ ≤ q`, then `A` is invertible with
`‖A⁻¹‖ ≤ ‖B‖ / (1 - q)`. -/
theorem isUnit_and_norm_inverse_of_approxInv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {A B : E →L[ℂ] E} {q : ℝ} (hq1 : q < 1)
    (hR : ‖1 - A * B‖ ≤ q) (hL : ‖1 - B * A‖ ≤ q) :
    IsUnit A ∧ ‖Ring.inverse A‖ ≤ ‖B‖ / (1 - q) := by
  have huL : IsUnit (B * A) := by
    have h : IsUnit (1 - (1 - B * A)) := (Units.oneSub (1 - B * A) (hL.trans_lt hq1)).isUnit
    rwa [sub_sub_cancel] at h
  have huR : IsUnit (A * B) := by
    have h : IsUnit (1 - (1 - A * B)) := (Units.oneSub (1 - A * B) (hR.trans_lt hq1)).isUnit
    rwa [sub_sub_cancel] at h
  have hlinv : Ring.inverse (B * A) * B * A = 1 := by
    rw [mul_assoc]; exact Ring.inverse_mul_cancel (B * A) huL
  have hrinv : A * (B * Ring.inverse (A * B)) = 1 := by
    rw [← mul_assoc]; exact Ring.mul_inverse_cancel (A * B) huR
  have hunit : IsUnit A := by
    refine ⟨⟨A, B * Ring.inverse (A * B), hrinv, ?_⟩, rfl⟩
    calc B * Ring.inverse (A * B) * A
        = (Ring.inverse (B * A) * B * A) * (B * Ring.inverse (A * B) * A) := by
            rw [hlinv, one_mul]
      _ = Ring.inverse (B * A) * B * (A * (B * Ring.inverse (A * B))) * A := by
            simp only [mul_assoc]
      _ = Ring.inverse (B * A) * B * A := by rw [hrinv, mul_one]
      _ = 1 := hlinv
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  refine ⟨hunit, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_⟩
  set x := Ring.inverse A y
  have hAx : A x = y := by
    have h := Ring.mul_inverse_cancel A hunit
    exact congrArg (fun S : E →L[ℂ] E => S y) h
  have hBAx : x = B y + (1 - B * A) x := by
    have h : (1 - B * A) x = x - B (A x) := by simp
    rw [h, hAx]; abel
  have hbound : ‖x‖ ≤ ‖B‖ * ‖y‖ + q * ‖x‖ := by
    calc ‖x‖ = ‖B y + (1 - B * A) x‖ := by conv_lhs => rw [hBAx]
      _ ≤ ‖B y‖ + ‖(1 - B * A) x‖ := norm_add_le _ _
      _ ≤ ‖B‖ * ‖y‖ + ‖1 - B * A‖ * ‖x‖ := add_le_add (B.le_opNorm y) ((1 - B * A).le_opNorm x)
      _ ≤ ‖B‖ * ‖y‖ + q * ‖x‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hL (norm_nonneg x))
  rw [div_mul_eq_mul_div, le_div_iff₀ h1q]
  linarith

/-- Explicit frequency half-width of the joint `(k', η)` non-resonant perturbation box. -/
def elemJointFreqRadius3D (k₀ R M₀ Λ₀ : ℝ) : ℝ :=
  min 1
    (4 * (((2 * |k₀| + 1) + 2 * k₀ ^ 2 * R) * (R ^ 2 * Real.sqrt (2 / 3)) * M₀) * Λ₀ + 1)⁻¹

theorem elemJointFreqRadius3D_pos (k₀ : ℝ) {R M₀ Λ₀ : ℝ} (hR : 0 ≤ R) (hM₀ : 0 ≤ M₀)
    (hΛ₀ : 0 ≤ Λ₀) : 0 < elemJointFreqRadius3D k₀ R M₀ Λ₀ := by
  unfold elemJointFreqRadius3D
  exact lt_min one_pos (by positivity)

/-- Explicit contrast radius of the joint `(k', η)` non-resonant perturbation box. -/
def elemJointContrastRadius3D (k₀ R Λ₀ : ℝ) : ℝ :=
  (4 * elemContrastLip3D (|k₀| + 1) R * Λ₀ + 1)⁻¹

theorem elemJointContrastRadius3D_pos (k₀ R : ℝ) {Λ₀ : ℝ} (hΛ₀ : 0 ≤ Λ₀) :
    0 < elemJointContrastRadius3D k₀ R Λ₀ := by
  have := elemContrastLip3D_nonneg (|k₀| + 1) R
  unfold elemJointContrastRadius3D; positivity

private theorem jointFreq_small {d Cf Λ₀ : ℝ} (hd : 0 ≤ d) (hCf : 0 ≤ Cf) (hΛ₀ : 0 ≤ Λ₀)
    (hle : d ≤ (4 * Cf * Λ₀ + 1)⁻¹) : Λ₀ * (Cf * d) ≤ 1 / 4 := by
  have hpos : 0 < 4 * Cf * Λ₀ + 1 := by positivity
  have hmul := mul_le_mul_of_nonneg_right hle hpos.le
  rw [inv_mul_cancel₀ hpos.ne'] at hmul
  nlinarith

private theorem isUnit_sub_two_le_of_split {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {A B C : E →L[ℂ] E} {Λ₀ b₁ b₂ : ℝ}
    (hΛ₀ : 0 ≤ Λ₀) (hunit : IsUnit (1 - A)) (hres : ‖Ring.inverse (1 - A)‖ ≤ Λ₀)
    (h1 : ‖C - B‖ ≤ b₁) (h2 : ‖B - A‖ ≤ b₂)
    (hb1 : Λ₀ * b₁ ≤ 1 / 4) (hb2 : Λ₀ * b₂ ≤ 1 / 4) :
    IsUnit (1 - C) ∧ ‖Ring.inverse (1 - C)‖ ≤ 2 * Λ₀ := by
  have hsmall : ‖Ring.inverse (1 - A)‖ * ‖C - A‖ ≤ 1 / 2 := by
    have htri := norm_sub_le_norm_sub_add_norm_sub C B A
    calc ‖Ring.inverse (1 - A)‖ * ‖C - A‖
        ≤ Λ₀ * (b₁ + b₂) := mul_le_mul hres (htri.trans (add_le_add h1 h2)) (norm_nonneg _) hΛ₀
      _ = Λ₀ * b₁ + Λ₀ * b₂ := by ring
      _ ≤ 1 / 4 + 1 / 4 := add_le_add hb1 hb2
      _ = 1 / 2 := by norm_num
  have hpert := isUnit_sub_and_norm_inverse_le_two_mul hunit hsmall
  rw [sub_sub_sub_cancel_right] at hpert
  exact ⟨hpert.1, hpert.2.trans (mul_le_mul_of_nonneg_left hres zero_le_two)⟩

private theorem norm_helmholtzVolumeBilin_freq_sub_le {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {k₀ k' M₀ : ℝ} (η₀ : LInfR3 X)
    (hM₀ : 0 ≤ M₀) (hη₀M : ‖η₀‖ ≤ M₀) (hk1 : |k' - k₀| ≤ 1) :
    ‖helmholtzVolumeBilin k' hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀) -
        helmholtzVolumeBilin k₀ hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀)‖ ≤
      (((2 * |k₀| + 1) + 2 * k₀ ^ 2 * R) * (R ^ 2 * Real.sqrt (2 / 3)) * M₀) * |k' - k₀| := by
  have hk_sum : |k' + k₀| ≤ 2 * |k₀| + 1 := by
    calc |k' + k₀| = |(k' - k₀) + 2 * k₀| := by ring_nf
      _ ≤ |k' - k₀| + |2 * k₀| := abs_add_le _ _
      _ = |k' - k₀| + 2 * |k₀| := by
          rw [abs_mul (2 : ℝ) k₀, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 1 + 2 * |k₀| := by linarith
      _ = 2 * |k₀| + 1 := by ring
  have hop := MultiFrequencyBeyondBornContinuationND.norm_helmholtzVolumeBilin_sub_le
    k' k₀ hX hR hXsub
  have hL2 := norm_lInfToSupportedL2_apply_le hX hR hXsub η₀
  have hsq_diff : |k' ^ 2 - k₀ ^ 2| ≤ (2 * |k₀| + 1) * |k' - k₀| := by
    rw [show k' ^ 2 - k₀ ^ 2 = (k' + k₀) * (k' - k₀) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right hk_sum (abs_nonneg _)
  have hfac : |k' ^ 2 - k₀ ^ 2| + 2 * k₀ ^ 2 * R * |k' - k₀| ≤
      ((2 * |k₀| + 1) + 2 * k₀ ^ 2 * R) * |k' - k₀| := by linarith
  have hrm0 : 0 ≤ R ^ 2 * Real.sqrt (2 / 3) := by positivity
  calc ‖helmholtzVolumeBilin k' hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀) -
          helmholtzVolumeBilin k₀ hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀)‖
      = ‖(helmholtzVolumeBilin k' hX hR hXsub - helmholtzVolumeBilin k₀ hX hR hXsub)
          (lInfToSupportedL2 hX hR hXsub η₀)‖ := by rw [sub_apply]
    _ ≤ ‖helmholtzVolumeBilin k' hX hR hXsub - helmholtzVolumeBilin k₀ hX hR hXsub‖ *
          ‖lInfToSupportedL2 hX hR hXsub η₀‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ((|k' ^ 2 - k₀ ^ 2| + k₀ ^ 2 * (2 * R) * |k' - k₀|) * Real.sqrt (R / (2 * Real.pi))) *
          (Real.sqrt (4 * Real.pi / 3 * R ^ 3) * M₀) :=
        mul_le_mul hop (hL2.trans (mul_le_mul_of_nonneg_left hη₀M (Real.sqrt_nonneg _)))
          (norm_nonneg _) (by positivity)
    _ = (|k' ^ 2 - k₀ ^ 2| + 2 * k₀ ^ 2 * R * |k' - k₀|) *
          (Real.sqrt (R / (2 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3)) * M₀ := by ring
    _ = (|k' ^ 2 - k₀ ^ 2| + 2 * k₀ ^ 2 * R * |k' - k₀|) *
          (R ^ 2 * Real.sqrt (2 / 3)) * M₀ := by rw [sqrt_green_mul_sqrt_ballVol hR.le]
    _ ≤ (((2 * |k₀| + 1) + 2 * k₀ ^ 2 * R) * |k' - k₀|) *
          (R ^ 2 * Real.sqrt (2 / 3)) * M₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac hrm0) hM₀
    _ = (((2 * |k₀| + 1) + 2 * k₀ ^ 2 * R) * (R ^ 2 * Real.sqrt (2 / 3)) * M₀) * |k' - k₀| := by
        ring

/-- **Explicit Joint `(k', η)` Perturbation Box (eliminates `∀ᶠ` in
`eventually_isUnit_and_norm_lsResolvent_le`):** if `1 - V_{k₀} η₀` is invertible with resolvent
norm `≤ Λ₀` and `‖η₀‖ ≤ M₀`, then every `(k', η)` with `|k' - k₀| ≤ elemJointFreqRadius3D` and
`‖η - η₀‖ ≤ elemJointContrastRadius3D` satisfies `IsUnit (1 - V_{k'} η)` and
`‖(1 - V_{k'} η)⁻¹‖ ≤ 2 * Λ₀`. -/
theorem isUnit_and_norm_lsResolvent_le_jointBox {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {k₀ M₀ Λ₀ : ℝ} (η₀ : LInfR3 X)
    (hM₀ : 0 ≤ M₀) (hΛ₀ : 0 ≤ Λ₀) (hη₀M : ‖η₀‖ ≤ M₀)
    (hunit₀ :
      IsUnit (1 - helmholtzVolumeBilin k₀ hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀)))
    (hres₀ : ‖lsResolvent k₀ hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀)‖ ≤ Λ₀)
    {k' : ℝ} (hk' : |k' - k₀| ≤ elemJointFreqRadius3D k₀ R M₀ Λ₀)
    {η : LInfR3 X} (hη : ‖η - η₀‖ ≤ elemJointContrastRadius3D k₀ R Λ₀) :
    IsUnit (1 - helmholtzVolumeBilin k' hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)) ∧
      ‖lsResolvent k' hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ ≤ 2 * Λ₀ := by
  rw [elemJointFreqRadius3D] at hk'
  rw [elemJointContrastRadius3D] at hη
  have hk1 : |k' - k₀| ≤ 1 := hk'.trans (min_le_left _ _)
  have hk'_abs : |k'| ≤ |k₀| + 1 := by
    calc |k'| = |(k' - k₀) + k₀| := by ring_nf
      _ ≤ |k' - k₀| + |k₀| := abs_add_le _ _
      _ ≤ 1 + |k₀| := by linarith
      _ = |k₀| + 1 := by ring
  have hk'_sq : k' ^ 2 ≤ (|k₀| + 1) ^ 2 := by
    rw [← sq_abs k']
    exact pow_le_pow_left₀ (abs_nonneg _) hk'_abs 2
  let Cf : ℝ := ((2 * |k₀| + 1) + 2 * k₀ ^ 2 * R) * (R ^ 2 * Real.sqrt (2 / 3)) * M₀
  let Cc : ℝ := elemContrastLip3D (|k₀| + 1) R
  have hCf0 : 0 ≤ Cf := by dsimp only [Cf]; positivity
  have hCc0 : 0 ≤ Cc := elemContrastLip3D_nonneg (|k₀| + 1) R
  have hfreq_diff := norm_helmholtzVolumeBilin_freq_sub_le hX hR hXsub η₀ hM₀ hη₀M hk1
  have hcon_diff :
      ‖helmholtzVolumeBilin k' hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) -
          helmholtzVolumeBilin k' hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀)‖ ≤
        Cc * ‖η - η₀‖ := by
    have h := ActiveNonResonantStabilityRecon3D.norm_helmholtzVolumeBilin_sub_le
      k' hX hR hXsub η η₀
    rw [contrastLip_eq_elem k' hR.le] at h
    have hlip : elemContrastLip3D k' R ≤ Cc := by
      dsimp only [Cc]
      unfold elemContrastLip3D
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hk'_sq (sq_nonneg R)) (Real.sqrt_nonneg _)
    exact h.trans (mul_le_mul_of_nonneg_right hlip (norm_nonneg _))
  have hf_small : Λ₀ * (Cf * |k' - k₀|) ≤ 1 / 4 :=
    jointFreq_small (abs_nonneg _) hCf0 hΛ₀ (hk'.trans (min_le_right _ _))
  have hc_small : Λ₀ * (Cc * ‖η - η₀‖) ≤ 1 / 4 :=
    jointFreq_small (norm_nonneg _) hCc0 hΛ₀ hη
  change ‖Ring.inverse
      (1 - helmholtzVolumeBilin k₀ hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀))‖ ≤ Λ₀ at hres₀
  exact isUnit_sub_two_le_of_split hΛ₀ hunit₀ hres₀ hcon_diff hfreq_diff hc_small hf_small

end JointPerturbation

/-! ### Section 4: Zero-`∃ δ₀` elementary active-media noise thresholds & log stability -/

section ActiveThreshold

/-- Elementary inner step constant `D₁_elem(k, R, L, M, Λ)` at an arbitrary resolvent level `Λ`. -/
def elemActiveStepBar₁3D (k R L M Λ : ℝ) : ℝ :=
  elemStepConst3D k R ((L - 2 * R) / 8) (shellWaveConst R L)
    (classMassBar k R M Λ * (Λ * (ballVol R ^ (1 / 2 : ℝ) * (2 * M))))

/-- Elementary outer step constant `D₂_elem(k, R, L, M, Λ)` at an arbitrary resolvent level `Λ`. -/
def elemActiveStepBar₂3D (k R L M Λ : ℝ) : ℝ :=
  elemStepConst3D k R ((L - 2 * R) / 8) (shellWaveConst R L)
    (classMassBar k R M Λ * (2 * M * boxWaveBar R L))

/-- Elementary log threshold `ℓ₀_elem(k, R, L, M, Λ, α, γ)` for active/non-resonant media. -/
def elemActiveNoiseLogThreshold3D (k R L M Λ α γ : ℝ) : ℝ :=
  logThreshold (cutDecay k R L γ) γ (cutScale k R ((L - 2 * R) / 8) γ)
    (3 * (R + 2 * ((L - 2 * R) / 8))) (2 / (2 * α + 3))
    (elemActiveStepBar₁3D k R L M Λ) (elemActiveStepBar₂3D k R L M Λ)
    (2 * (3 * (R + 2 * ((L - 2 * R) / 8))) * (L * k ^ 2 * M / Real.pi))

/-- **100% elementary active-media noise threshold**
`δ₀_elem(k, R, L, M, Λ, α, γ) = (k² / 4π) exp(-ℓ₀_elem)`. -/
def elemActiveNoiseThreshold3D (k R L M Λ α γ : ℝ) : ℝ :=
  k ^ 2 / (4 * Real.pi) * Real.exp (-elemActiveNoiseLogThreshold3D k R L M Λ α γ)

theorem elemActiveNoiseThreshold3D_pos {k : ℝ} (hk : 0 < k) (R L M Λ α γ : ℝ) :
    0 < elemActiveNoiseThreshold3D k R L M Λ α γ := by
  have := Real.pi_pos; unfold elemActiveNoiseThreshold3D; positivity

/-- `elemActiveNoiseThreshold3D ≤ noiseThreshold` at every resolvent level `Λ ≥ 0`. -/
theorem elemActiveNoiseThreshold3D_le {k R L M Λ α γ : ℝ} (hk : 0 < k) (hR : 0 < R)
    (hRL : 2 * R < L) (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) (hγ : 0 < γ) :
    elemActiveNoiseThreshold3D k R L M Λ α γ ≤ noiseThreshold k hR hRL M Λ α γ := by
  have hd := shellGap_pos hRL
  have hb := cutDecay_pos hk hR.le hRL hγ
  have hμ := (cutScale_spec hk hR.le hd.le hγ).1
  have hCb0 := classMassBar_nonneg k hR.le hM hΛ
  have hFb : 0 ≤ ballVol R ^ (1 / 2 : ℝ) * (2 * M) :=
    mul_nonneg (Real.rpow_nonneg (ballVol_nonneg hR.le) _) (by linarith)
  have hBb : 0 ≤ 2 * M * boxWaveBar R L := by
    have := Real.rpow_nonneg (ballVol_nonneg hR.le) (1 / 2 : ℝ)
    unfold boxWaveBar; positivity
  have hD₁ : stepBar₁ k hR hRL M Λ ≤ elemActiveStepBar₁3D k R L M Λ :=
    stepConst_le_elemStepConst3D hk hR hd (shellWaveConst_nonneg R L)
      (mul_nonneg hCb0 (mul_nonneg hΛ hFb)) le_rfl
  have hD₂ : stepBar₂ k hR hRL M Λ ≤ elemActiveStepBar₂3D k R L M Λ :=
    stepConst_le_elemStepConst3D hk hR hd (shellWaveConst_nonneg R L)
      (mul_nonneg hCb0 hBb) le_rfl
  have hlog : noiseLogThreshold k hR hRL M Λ α γ ≤
      elemActiveNoiseLogThreshold3D k R L M Λ α γ :=
    logThreshold_mono hb hγ hμ hD₁ hD₂
  unfold elemActiveNoiseThreshold3D noiseThreshold
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hlog)) (by positivity)

/-- **Zero-`∃ δ₀` active-media noisy log stability (3D, elementary threshold):**
replaces the existential `δ₀` of `norm_sub_le_rate_of_noisy_farField_active` with the 100%
elementary closed form `elemActiveNoiseThreshold3D k R L M Λ α γ`. -/
theorem norm_sub_le_rate_of_noisy_farField_active_elemThreshold {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    {L : ℝ} (hRL : 2 * R < L) {M Λ α S_H γ : ℝ} (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) (hα : 0 < α)
    (hSH : 0 ≤ S_H) (hγ : 0 < γ) :
    ∀ η₁ η₂ : LInfR3 X,
      IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)) →
      IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)) →
      ‖η₁‖ ≤ M → ‖η₂‖ ≤ M →
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)‖ ≤ Λ →
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ ≤ Λ →
      Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume →
      ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2 →
      ∀ δ : ℝ, 0 < δ → δ < elemActiveNoiseThreshold3D k R L M Λ α γ →
      (∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
        ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
          farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) →
      ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
        rateConst k R L M S_H α γ *
          Real.log (k ^ 2 / (4 * Real.pi * δ)) ^ (-rateExponent α γ) := by
  have hd := shellGap_pos hRL
  obtain ⟨hμ, hμγ⟩ := cutScale_spec hk hR.le hd.le hγ
  have hb := cutDecay_pos hk hR.le hRL hγ
  have hm₁ : 0 ≤ shellM₁ hR hd := (norm_nonneg _).trans (norm_fderiv_shellCutoff_le hR hd 0)
  have hm₂ : 0 ≤ shellM₂ hR hd := (norm_nonneg _).trans (norm_laplacian_shellCutoff_le hR hd 0)
  have hCs := classSourceMass_nonneg k hX hR hXsub hM hΛ
  have hF : 0 ≤ (volume X).toReal ^ (1 / 2 : ℝ) * (2 * M) := by positivity
  have hVX := boxWaveConst_nonneg X L
  have hκ : 2 / (2 * α + 3) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hVw := shellWaveConst_nonneg R L
  have hCb := classSourceMass_le_classMassBar k hX hR hXsub hM hΛ
  have hFb : (volume X).toReal ^ (1 / 2 : ℝ) * (2 * M) ≤
      ballVol R ^ (1 / 2 : ℝ) * (2 * M) :=
    mul_le_mul_of_nonneg_right (rpow_half_volume_le_ballVol hR hXsub) (by linarith)
  have hBb : 2 * M * boxWaveConst X L ≤ 2 * M * boxWaveBar R L :=
    mul_le_mul_of_nonneg_left (boxWaveConst_le_boxWaveBar hR hXsub L) (by linarith)
  have hCb0 := classMassBar_nonneg k hR.le hM hΛ
  have hD₁ : stepConst k ((L - 2 * R) / 8) (shellM₁ hR hd) (shellM₂ hR hd) (shellWaveConst R L)
        (classSourceMass k hX hR hXsub M Λ * (Λ * ((volume X).toReal ^ (1 / 2 : ℝ) * (2 * M)))) ≤
      stepBar₁ k hR hRL M Λ :=
    stepConst_mono hk _ hm₁ hm₂ hVw
      (mul_le_mul hCb (mul_le_mul_of_nonneg_left hFb hΛ) (mul_nonneg hΛ hF) hCb0)
  have hD₂ : stepConst k ((L - 2 * R) / 8) (shellM₁ hR hd) (shellM₂ hR hd) (shellWaveConst R L)
        (classSourceMass k hX hR hXsub M Λ * (2 * M * boxWaveConst X L)) ≤
      stepBar₂ k hR hRL M Λ :=
    stepConst_mono hk _ hm₁ hm₂ hVw (mul_le_mul hCb hBb (by positivity) hCb0)
  intro η₁ η₂ hu₁ hu₂ hM₁ hM₂ hΛ₁ hΛ₂ hsob_int hsob_le δ hδ0 hδe hdata
  have hδδ := hδe.trans_le (elemActiveNoiseThreshold3D_le hk hR hRL hM hΛ hγ)
  have hℓ₀ := le_log_dataLevel hk hδ0 hδδ
  obtain ⟨hℓ0, ht₁0, hu₁', hD₁', ht₂0, hu₂', hT1, hTs, hT⟩ :=
    rate_conditions_of_le hb hγ hμ hκ hD₁ hD₂ hℓ₀
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log (k ^ 2 / (4 * Real.pi * δ)) := ⟨_, rfl⟩
  rw [← hℓ] at hℓ0 ht₁0 hu₁' hD₁' ht₂0 hu₂' hT1 hTs hT ⊢
  obtain ⟨T, hTd⟩ : ∃ T, T = levelT (cutDecay k R L γ) (1 / (1 + γ)) ℓ := ⟨_, rfl⟩
  rw [← hTd] at hT1 hTs hT
  have hT0 : 0 < T := by linarith
  have hβγ : 1 / (1 + γ) * (1 + γ) = 1 := one_div_mul_cancel (by linarith)
  have hε : |4 * Real.pi * δ / k ^ 2| ≤ Real.exp (-(ℓ ^ (1 / (1 + γ))) ^ (1 + γ)) := by
    rw [← Real.rpow_mul hℓ0.le, hβγ, Real.rpow_one, hℓ, Real.exp_neg,
      Real.exp_log (by positivity), abs_of_nonneg (by positivity), inv_div]
  have hlink : stepConst k ((L - 2 * R) / 8) (shellM₁ hR hd) (shellM₂ hR hd) (shellWaveConst R L)
        (classSourceMass k hX hR hXsub M Λ * (Λ * ((volume X).toReal ^ (1 / 2 : ℝ) * (2 * M)))) *
        Real.exp (-((L - 2 * R) / 8 * k / (8 * cutScale k R ((L - 2 * R) / 8) γ) *
          ℓ ^ (1 / (1 + γ)))) ≤
      Real.exp (-((cutDecay k R L γ / 2 * ℓ ^ (1 / (1 + γ))) ^ (1 / (1 + γ))) ^ (1 + γ)) := by
    rw [← Real.rpow_mul (by positivity), hβγ, Real.rpow_one]
    calc _ ≤ Real.exp (cutDecay k R L γ / 2 * ℓ ^ (1 / (1 + γ))) *
          Real.exp (-(cutDecay k R L γ * ℓ ^ (1 / (1 + γ)))) :=
          mul_le_mul_of_nonneg_right hD₁' (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hΩ := composedModulus_le_exp hk hR.le hm₁ hm₂ hVw
    (mul_nonneg hCs (mul_nonneg hΛ hF))
    (c₂ := classSourceMass k hX hR hXsub M Λ * (2 * M * boxWaveConst X L))
    (mul_nonneg hCs (by positivity)) hγ hμ hμγ ht₁0 hu₁'
    (abs_nonneg _) hε ht₂0 hu₂' hlink
  have hlogω : Real.log (1 / Real.exp (-T)) = T := by
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have hb2T : cutDecay k R L γ * (cutDecay k R L γ / 2 * ℓ ^ (1 / (1 + γ))) ^ (1 / (1 + γ)) =
      2 * T := by rw [hTd, levelT]; ring
  have hmain := norm_sub_le_log_of_noisy_farField_fixedCuts_active hk hX hR hXsub η₁ η₂
    hu₁ hu₂ hM₁ hM₂ hdata hRL (sourceMassConst_le_classSourceMass k hX hR hXsub η₁ hM₁ hΛ₁)
    (sourceMassConst_le_classSourceMass k hX hR hXsub η₂ hM₂ hΛ₂) hΛ₂
    (toReal_eLpNorm_sub_le hXsub η₁ η₂ hM₁ hM₂) (le_cutAt hk hu₁') (le_cutAt hk hu₂') hα hSH
    (Real.exp_pos (-T)) (Real.exp_lt_one_iff.2 (by linarith))
    (Real.exp_le_exp.2 (by linarith)) ?_ hsob_int hsob_le
  · refine hmain.trans_eq ?_
    rw [hlogω, Real.inv_rpow hT0.le, ← Real.rpow_neg hT0.le, hTd,
      levelT_rpow_neg hb hℓ0.le, rateConst, rateExponent]
    ring_nf
  · rw [hlogω, Real.inv_rpow hT0.le, Real.rpow_neg hT0.le, inv_inv]
    calc _ ≤ Real.exp (3 * (R + 2 * ((L - 2 * R) / 8)) * (Real.pi * T ^ (2 / (2 * α + 3)))) *
          (stepConst k ((L - 2 * R) / 8) (shellM₁ hR hd) (shellM₂ hR hd) (shellWaveConst R L)
            (classSourceMass k hX hR hXsub M Λ * (2 * M * boxWaveConst X L)) *
            Real.exp (-((L - 2 * R) / 8 * k / (8 * cutScale k R ((L - 2 * R) / 8) γ) *
              (cutDecay k R L γ / 2 * ℓ ^ (1 / (1 + γ))) ^ (1 / (1 + γ))))) :=
          mul_le_mul_of_nonneg_left hΩ (Real.exp_pos _).le
      _ = stepConst k ((L - 2 * R) / 8) (shellM₁ hR hd) (shellM₂ hR hd) (shellWaveConst R L)
            (classSourceMass k hX hR hXsub M Λ * (2 * M * boxWaveConst X L)) *
            Real.exp (3 * (R + 2 * ((L - 2 * R) / 8)) * (Real.pi * T ^ (2 / (2 * α + 3)))) *
          Real.exp (-(2 * T)) := by
          rw [← hb2T, cutDecay]; ring
      _ ≤ Real.exp T * Real.exp (-(2 * T)) :=
          mul_le_mul_of_nonneg_right hT (Real.exp_pos _).le
      _ = Real.exp (-T) := by rw [← Real.exp_add]; ring_nf

/-- Zero-`∃ δ₀` active stability on the explicit near-passive ball (allows `Im ηⱼ < 0`). -/
theorem noisy_stability_nearPassive_elemThreshold {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (η₀ : LInfR3 X)
    (hp₀ : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η₀ y).im) (hη₀M : ‖η₀‖ ≤ M₀)
    {L : ℝ} (hRL : 2 * R < L) {α S_H γ : ℝ} (hα : 0 < α) (hSH : 0 ≤ S_H) (hγ : 0 < γ)
    (η₁ η₂ : LInfR3 X)
    (hη₁ : ‖η₁ - η₀‖ ≤ elemActivePassiveRadius3D k R M₀)
    (hη₂ : ‖η₂ - η₀‖ ≤ elemActivePassiveRadius3D k R M₀)
    (hsi : Integrable
      (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume)
    (hsl : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2)
    {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < elemActiveNoiseThreshold3D k R L (M₀ + elemActivePassiveRadius3D k R M₀)
      (2 * elemResolventBound3D k R M₀) α γ)
    (hdata : ∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
      ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
        farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) :
    ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
      rateConst k R L (M₀ + elemActivePassiveRadius3D k R M₀) S_H α γ *
        Real.log (k ^ 2 / (4 * Real.pi * δ)) ^ (-rateExponent α γ) := by
  have hr0 := (elemActivePassiveRadius3D_pos hk hR hM₀).le
  have hΛ0 := (elemResolventBound3D_pos hk hR hM₀).le
  obtain ⟨hu₁, hΛ₁⟩ := isUnit_and_norm_lsResolvent_le_nearPassive hk hX hR hXsub hM₀ η₀ η₁
    hp₀ hη₀M hη₁
  obtain ⟨hu₂, hΛ₂⟩ := isUnit_and_norm_lsResolvent_le_nearPassive hk hX hR hXsub hM₀ η₀ η₂
    hp₀ hη₀M hη₂
  have hM₁ : ‖η₁‖ ≤ M₀ + elemActivePassiveRadius3D k R M₀ := by
    have := norm_sub_norm_le η₁ η₀; linarith
  have hM₂ : ‖η₂‖ ≤ M₀ + elemActivePassiveRadius3D k R M₀ := by
    have := norm_sub_norm_le η₂ η₀; linarith
  exact norm_sub_le_rate_of_noisy_farField_active_elemThreshold hk hX hR hXsub hRL
    (by linarith) (by linarith) hα hSH hγ η₁ η₂ hu₁ hu₂ hM₁ hM₂ hΛ₁ hΛ₂ hsi hsl δ hδ0 hδ hdata

/-- Zero-`∃ δ₀` noisy log stability for strictly damped media (`γ ≤ Im ηⱼ`, `Re ηⱼ` arbitrary). -/
theorem noisy_stability_damped_elemThreshold {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    {L : ℝ} (hRL : 2 * R < L) {M γ α S_H ε : ℝ} (hM : 0 ≤ M) (hγ : 0 < γ) (hα : 0 < α)
    (hSH : 0 ≤ S_H) (hε : 0 < ε) (η₁ η₂ : LInfR3 X)
    (hd₁ : ∀ᵐ y ∂((volume : Measure R3).restrict X), γ ≤ (η₁ y).im)
    (hd₂ : ∀ᵐ y ∂((volume : Measure R3).restrict X), γ ≤ (η₂ y).im)
    (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M)
    (hsi : Integrable
      (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume)
    (hsl : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2)
    {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < elemActiveNoiseThreshold3D k R L M (dampedResolventBound k R M γ) α ε)
    (hdata : ∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
      ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
        farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) :
    ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
      rateConst k R L M S_H α ε *
        Real.log (k ^ 2 / (4 * Real.pi * δ)) ^ (-rateExponent α ε) := by
  have hΛ0 := two_pos.le.trans (two_le_dampedResolventBound k hR.le hM hγ.le)
  obtain ⟨hu₁, hΛ₁⟩ := isUnit_and_norm_lsResolvent_le_damped hk hX hR hXsub hM hγ η₁ hM₁ hd₁
  obtain ⟨hu₂, hΛ₂⟩ := isUnit_and_norm_lsResolvent_le_damped hk hX hR hXsub hM hγ η₂ hM₂ hd₂
  exact norm_sub_le_rate_of_noisy_farField_active_elemThreshold hk hX hR hXsub hRL
    hM hΛ0 hα hSH hε η₁ η₂ hu₁ hu₂ hM₁ hM₂ hΛ₁ hΛ₂ hsi hsl δ hδ0 hδ hdata

/-- Zero-`∃ δ₀` noisy log stability on the explicit active contraction band
`0 < k < activeNoisyBandRadius R M₂` (no sign restriction on `Im ηⱼ`). -/
theorem noisy_stability_activeBand_elemThreshold {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    {L : ℝ} (hRL : 2 * R < L) {M M₂ α S_H γ : ℝ} (hM : 0 ≤ M) (hM₂ : 0 ≤ M₂)
    (hkb : k < activeNoisyBandRadius R M₂) (hα : 0 < α) (hSH : 0 ≤ S_H) (hγ : 0 < γ)
    (η₁ η₂ : LInfR3 X)
    (hη₁2 : ‖lInfToSupportedL2 hX hR hXsub η₁‖ ≤ M₂)
    (hη₂2 : ‖lInfToSupportedL2 hX hR hXsub η₂‖ ≤ M₂)
    (hM₁ : ‖η₁‖ ≤ M) (hM₂' : ‖η₂‖ ≤ M)
    (hsi : Integrable
      (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume)
    (hsl : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2)
    {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < elemActiveNoiseThreshold3D k R L M 5 α γ)
    (hdata : ∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
      ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
        farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) :
    ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
      rateConst k R L M S_H α γ *
        Real.log (k ^ 2 / (4 * Real.pi * δ)) ^ (-rateExponent α γ) := by
  have hq₁ := norm_helmholtzVolumeBilin_le_of_activeBand hk hX hR hXsub hM₂ hkb η₁ hη₁2
  have hq₂ := norm_helmholtzVolumeBilin_le_of_activeBand hk hX hR hXsub hM₂ hkb η₂ hη₂2
  obtain ⟨hu₁, hΛ₁⟩ := isUnit_and_norm_lsResolvent_le_neumann hX hR hXsub η₁
    (by norm_num : (4 / 5 : ℝ) < 1) hq₁
  obtain ⟨hu₂, hΛ₂⟩ := isUnit_and_norm_lsResolvent_le_neumann hX hR hXsub η₂
    (by norm_num : (4 / 5 : ℝ) < 1) hq₂
  have h5 : (1 - (4 / 5 : ℝ))⁻¹ = 5 := by norm_num
  rw [h5] at hΛ₁ hΛ₂
  exact norm_sub_le_rate_of_noisy_farField_active_elemThreshold hk hX hR hXsub hRL
    hM (by norm_num) hα hSH hγ η₁ η₂ hu₁ hu₂ hM₁ hM₂' hΛ₁ hΛ₂ hsi hsl δ hδ0 hδ hdata

end ActiveThreshold

/-! ### Section 5: Unified 5-clause active-media resolvent capstone -/

section Capstone

/-- **Unified 5-Clause Active-Media Resolvent Bounds Capstone (AH4):**
1. Simplified contrast Lipschitz `contrastLip k R = k² R² √(2 / 3)` & Neumann bound.
2. Explicit active neighborhood around any passive background (`Im η < 0` allowed).
3. Explicit active neighborhood around any strictly damped background (`2 + 2 k⁴ R⁴ M³ / (3γ)`).
4. Banach approximate-inverse lemma & explicit joint `(k', η)` box (eliminating `∀ᶠ`).
5. Zero-`∃ δ₀` elementary active-media noise threshold & log stability (general, near-passive,
   strictly damped, and active contraction band). -/
theorem active_resolvent_bounds_closed_form_capstone :
    (type_of% @contrastLip_eq_elem ∧
      type_of% @isUnit_and_norm_lsResolvent_le_neumann ∧
      type_of% @isUnit_and_norm_lsResolvent_le_of_contrast_mul) ∧
    type_of% @isUnit_and_norm_lsResolvent_le_nearPassive ∧
    type_of% @isUnit_and_norm_lsResolvent_le_nearDamped ∧
    (type_of% @isUnit_and_norm_inverse_of_approxInv ∧
      type_of% @isUnit_and_norm_lsResolvent_le_jointBox) ∧
    (type_of% @norm_sub_le_rate_of_noisy_farField_active_elemThreshold ∧
      type_of% @noisy_stability_nearPassive_elemThreshold ∧
      type_of% @noisy_stability_damped_elemThreshold ∧
      type_of% @noisy_stability_activeBand_elemThreshold) :=
  ⟨⟨@contrastLip_eq_elem,
    @isUnit_and_norm_lsResolvent_le_neumann,
    @isUnit_and_norm_lsResolvent_le_of_contrast_mul⟩,
   @isUnit_and_norm_lsResolvent_le_nearPassive,
   @isUnit_and_norm_lsResolvent_le_nearDamped,
   ⟨@isUnit_and_norm_inverse_of_approxInv,
    @isUnit_and_norm_lsResolvent_le_jointBox⟩,
   ⟨@norm_sub_le_rate_of_noisy_farField_active_elemThreshold,
    @noisy_stability_nearPassive_elemThreshold,
    @noisy_stability_damped_elemThreshold,
    @noisy_stability_activeBand_elemThreshold⟩⟩

end Capstone

end MathlibExt.Analysis.Scattering.ActiveResolventBounds3D
