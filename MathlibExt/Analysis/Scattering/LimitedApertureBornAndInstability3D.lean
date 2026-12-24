/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LimitedApertureStability3D
public import MathlibExt.Analysis.Scattering.PhysicalFarFieldBornBranch3D
public import MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND

/-!
# Limited aperture: the Born branch from caps, and an instability witness (3D)

Far-field data `A(ω; θ)` are known only for `ω` in an open cap `C₁ = B(p₁, ε₁) ∩ S²` and `θ` in
an open cap `C₂ = B(p₂, ε₂) ∩ S²`. `LimitedApertureStability3D` turns cap closeness `δ` into
closeness `capRate δ = δ^{κ₁κ₂} C^{1-κ₁κ₂}` on `S² × S²` for **passive** contrasts, using the
explicit resolvent bound of passive media. `PhysicalFarFieldBornBranch3D` gives Lipschitz
stability from the physical far fields on all of `S² × S²` on the small ball of a class visible
through the Ewald ball (no passivity). This file joins the two and adds the matching lower bound.

## The Born branch from caps

Below half the Born threshold, `2 g ‖η‖_{L²} ≤ 1` with `g = greenBound k R = k² √(R/2π)`, the
Lippmann–Schwinger resolvent has norm at most `2` (Neumann series, `norm_lsResolvent_le_two`),
for every contrast, passive or not. With this bound in place of the passive resolvent bound,
the far field is, in each variable, a functional of norm at most `bornFunctionalBound k hR M` of
the plane wave (`exists_obsFunctional_bound_born`, `exists_incFunctional_bound_born`), so the
cap-to-sphere step of `LimitedApertureStability3D` holds with the constant `bornCapConst`
(`norm_farFieldData_sub_le_bornCapRate`), and passivity is not used anywhere.

* `eq_of_caps_born`: **uniqueness from caps** on the Born ball of a class visible through the
  Ewald ball, no passivity.
* `norm_sub_le_of_caps_born`: **Hölder stability from caps**: cap closeness `δ` gives
  `‖η₁ - η₂‖_{L²} ≤ (2 ewaldConst k / c) · δ^{κ₁κ₂} C^{1-κ₁κ₂}` (`bornCapRate_eq`),
  `C = bornCapConst k hR M`, `κᵢ = capExponent εᵢ`.
* `exists_cap_stability_radius_born`: for every class visible with margin `c > 0` there is a
  radius `r > 0` on which this holds (non-vacuous form).

## The instability witness

The linearised (Born) far field `k² 𝓕 f ((k/2π)(ω - θ))` of `MandacheLogStabilityOptimalityND`
restricted to the caps (`capRestrict`, zero off `C₁ × C₂`) is no more informative than on
`S² × S²`, so the Mandache lower bounds of that file hold for every reconstruction map that reads
only cap data:

* `gaussian_cap_mandache_log_lower_bound`: modulated Gaussians with `H^α` bound uniform in the
  frequency, cap data within `δ` of the data of `0` (sup norm), and **every** cap-data
  reconstruction map errs by at least `c (log(k²/δ))^{-α/2}` on one of the two.
* `no_holder_stability_from_caps`: on the smooth bumps `C_c^∞(B_R)` with a uniform `H^α` bound,
  **no** cap-data reconstruction map has a Hölder rate `C δ^γ`, any `γ > 0`.

* **`limitedAperture_born_and_instability_3D`**: the capstone collecting the four statements.

## Scope

Known mathematics; no novelty is claimed. The two halves concern different a-priori classes:
the Hölder rate holds on the Born ball of a class with an Ewald visibility margin `c` (for
example a voxel class of mesh at least `√3/4` wavelengths), the lower bounds on Sobolev balls,
whose high-frequency members have no such margin. The witnesses are for the **linearised** Born
cap data; a witness for the nonlinear physical cap data (Mandache's entropy argument) is not
proved here. The constants in `bornCapConst` are explicit but poor (`κ = 2^{-N}`, `N ≈ 16π/ε`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.LimitedApertureBornAndInstability3D

open MeasureTheory Filter Topology Metric Set FourierTransform
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D
open MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D
open MathlibExt.Analysis.Scattering.LimitedApertureFarField3D
open MathlibExt.Analysis.Scattering.LimitedApertureStability3D
open MathlibExt.Analysis.Scattering.ExplicitResolventBound3D
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D
open MathlibExt.Analysis.Scattering.EwaldFarFieldStability
open MathlibExt.Analysis.Scattering.PhysicalFarFieldBornBranch3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND

/-! ### Section 1: the resolvent and the far-field functionals below the Born threshold -/

section Born

variable {X : Set R3}

/-- **Neumann bound:** below half the Born threshold, `‖(1 - V_k(η))⁻¹‖ ≤ 2`, for every
`η ∈ L²(X)`, passive or not. -/
theorem norm_lsResolvent_le_two (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hη : 2 * (greenBound k R * ‖η‖) ≤ 1) :
    ‖Ring.inverse (1 - helmholtzVolumeBilin k hX hR hXsub η)‖ ≤ 2 := by
  have ht : ‖helmholtzVolumeBilin k hX hR hXsub η‖ ≤ 1 / 2 :=
    (norm_helmholtzVolumeBilin_apply_le k hR hXsub η).trans (by linarith)
  have ht1 : ‖helmholtzVolumeBilin k hX hR hXsub η‖ < 1 := by linarith
  rw [← geom_series_eq_inverse _ ht1]
  have hg := tsum_geometric_le_of_norm_lt_one _ ht1
  have h1 : ‖(1 : LInfR3 X →L[ℂ] LInfR3 X)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h2 : (1 - ‖helmholtzVolumeBilin k hX hR hXsub η‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  linarith

/-- The total-field operator bound `1 + |B_R|^{1/2} · 2 · g M` below half the Born threshold. -/
def bornTotalOpBound (k : ℝ) {R : ℝ} (_hR : 0 < R) (M : ℝ) : ℝ :=
  1 + ballVol R ^ (1 / 2 : ℝ) * (2 * (greenBound k R * M))

theorem bornTotalOpBound_pos (k : ℝ) {R : ℝ} (hR : 0 < R) {M : ℝ} (hM : 0 ≤ M) :
    0 < bornTotalOpBound k hR M := by
  have h1 := Real.rpow_nonneg (ballVol_nonneg hR.le) (1 / 2 : ℝ)
  have h2 := greenBound_nonneg k R
  unfold bornTotalOpBound
  positivity

/-- **`‖U₀‖ ≤ bornTotalOpBound`** for `‖η‖_∞ ≤ M` below half the Born threshold; no
passivity. -/
theorem norm_physTotalCLM_le_born (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (k : ℝ) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (hηM : ‖η‖ ≤ M) (hB : 2 * (greenBound k R * ‖lInfToSupportedL2 hX hR hXsub η‖) ≤ 1) :
    ‖physTotalCLM k hX hR hXsub η hunit‖ ≤ bornTotalOpBound k hR M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (bornTotalOpBound_pos k hR hM).le fun V => ?_
  refine (norm_physTotalL2_le k hX hR hXsub η V).trans ?_
  have hm := measureUniv_rpow_le_ballVol hR hXsub
  have hΛ := norm_lsResolvent_le_two k hX hR hXsub _ hB
  have hG := norm_helmholtzVolumeBilin_le k hX hR hXsub
  have h1 : ‖oneX X‖ ≤ 1 := norm_incidentPlaneWave_le_one 0 0 X
  have ha : ‖helmholtzVolumeBilin k hX hR hXsub‖ * ‖η‖ * ‖oneX X‖ ≤ greenBound k R * M := by
    calc ‖helmholtzVolumeBilin k hX hR hXsub‖ * ‖η‖ * ‖oneX X‖
        ≤ k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * M * 1 := by gcongr
      _ = greenBound k R * M := by rw [mul_one, greenBound]
  have hb := mul_le_mul hΛ ha (by positivity) zero_le_two
  have hc := mul_le_mul hm hb (by positivity) (Real.rpow_nonneg (ballVol_nonneg hR.le) _)
  unfold bornTotalOpBound
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg V)

/-- The bound `(k²/4π) M |B_R|^{1/2} T_Born` for the far-field functionals of one contrast. -/
def bornFunctionalBound (k : ℝ) {R : ℝ} (hR : 0 < R) (M : ℝ) : ℝ :=
  k ^ 2 / (4 * Real.pi) * M * (ballVol R ^ (1 / 2 : ℝ) * bornTotalOpBound k hR M)

theorem isUnit_of_born (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hB : 2 * (greenBound k R * ‖lInfToSupportedL2 hX hR hXsub η‖) ≤ 1) :
    IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)) :=
  isUnit_one_sub_of_greenBound k hR hXsub _ (by
    have := mul_nonneg (greenBound_nonneg k R) (norm_nonneg (lInfToSupportedL2 hX hR hXsub η))
    linarith)

/-- **In `ω`, `A_η(·; θ)` is a functional of norm `≤ bornFunctionalBound` of the plane wave**
(through `-ω`), below half the Born threshold; no passivity. -/
theorem exists_obsFunctional_bound_born (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (k : ℝ) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X)
    (hηM : ‖η‖ ≤ M) (hB : 2 * (greenBound k R * ‖lInfToSupportedL2 hX hR hXsub η‖) ≤ 1)
    (θ : R3) :
    ∃ Λ : L2X X →L[ℂ] ℂ, ‖Λ‖ ≤ bornFunctionalBound k hR M ∧
      ∀ v : R3, farFieldData k hX hR hXsub η (-v) θ = Λ (planeWaveL2 k v hXsub) := by
  have hunit := isUnit_of_born k hX hR hXsub η hB
  refine ⟨((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) •
      (pairCLM η).flip (physTotalCLM k hX hR hXsub η hunit (planeWaveL2 k θ hXsub)),
    ?_, fun v => ?_⟩
  · have hc : ‖((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ)‖ = k ^ 2 / (4 * Real.pi) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hU := (physTotalCLM k hX hR hXsub η hunit).le_opNorm (planeWaveL2 k θ hXsub)
    have hU' : ‖physTotalCLM k hX hR hXsub η hunit (planeWaveL2 k θ hXsub)‖ ≤
        ballVol R ^ (1 / 2 : ℝ) * bornTotalOpBound k hR M := by
      refine hU.trans ?_
      rw [mul_comm]
      exact mul_le_mul (norm_planeWaveL2_le hR hXsub k θ)
        (norm_physTotalCLM_le_born hX hR hXsub k hM η hunit hηM hB) (norm_nonneg _)
        (Real.rpow_nonneg (ballVol_nonneg hR.le) _)
    have hf := ContinuousLinearMap.le_opNorm ((pairCLM η).flip)
      (physTotalCLM k hX hR hXsub η hunit (planeWaveL2 k θ hXsub))
    rw [ContinuousLinearMap.opNorm_flip] at hf
    rw [norm_smul, hc, bornFunctionalBound, mul_assoc]
    refine mul_le_mul_of_nonneg_left (hf.trans ?_) (by positivity)
    exact mul_le_mul ((norm_pairCLM_le η).trans hηM) hU' (norm_nonneg _) hM
  · rw [farFieldData_eq_obsFunctional k hX hR hXsub η hunit, neg_neg]
    rfl

/-- **In `θ`, `A_η(ω; ·)` is a functional of norm `≤ bornFunctionalBound` of the plane wave**,
below half the Born threshold; no passivity. -/
theorem exists_incFunctional_bound_born (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (k : ℝ) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X)
    (hηM : ‖η‖ ≤ M) (hB : 2 * (greenBound k R * ‖lInfToSupportedL2 hX hR hXsub η‖) ≤ 1)
    (ω : R3) :
    ∃ Λ : L2X X →L[ℂ] ℂ, ‖Λ‖ ≤ bornFunctionalBound k hR M ∧
      ∀ v : R3, farFieldData k hX hR hXsub η ω v = Λ (planeWaveL2 k v hXsub) := by
  have hunit := isUnit_of_born k hX hR hXsub η hB
  refine ⟨((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) •
      (pairCLM η (planeWaveL2 k (-ω) hXsub)).comp (physTotalCLM k hX hR hXsub η hunit),
    ?_, fun v => ?_⟩
  · have hc : ‖((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ)‖ = k ^ 2 / (4 * Real.pi) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hP := (pairCLM η).le_opNorm (planeWaveL2 k (-ω) hXsub)
    have hP' : ‖pairCLM η (planeWaveL2 k (-ω) hXsub)‖ ≤ M * ballVol R ^ (1 / 2 : ℝ) :=
      hP.trans (mul_le_mul ((norm_pairCLM_le η).trans hηM) (norm_planeWaveL2_le hR hXsub k (-ω))
        (norm_nonneg _) hM)
    rw [norm_smul, hc, bornFunctionalBound, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
      (by positivity)
    rw [← mul_assoc]
    exact mul_le_mul hP' (norm_physTotalCLM_le_born hX hR hXsub k hM η hunit hηM hB)
      (norm_nonneg _) (mul_nonneg hM (Real.rpow_nonneg (ballVol_nonneg hR.le) _))
  · rw [farFieldData_eq_incFunctional k hX hR hXsub η hunit]
    rfl

end Born

/-! ### Section 2: the cap-to-sphere bound below the Born threshold -/

section CapRate

variable {X : Set R3}

/-- The constant `C = |B_R|^{1/2} · 2 bornFunctionalBound · e^{|k| 2R e}` of the Born cap steps. -/
def bornCapConst (k : ℝ) {R : ℝ} (hR : 0 < R) (M : ℝ) : ℝ :=
  ballVol R ^ (1 / 2 : ℝ) * (2 * bornFunctionalBound k hR M) * stripConst k R

theorem bornCapConst_pos {k : ℝ} (hk : k ≠ 0) {R : ℝ} (hR : 0 < R) {M : ℝ} (hM : 0 < M) :
    0 < bornCapConst k hR M := by
  have hB : 0 < ballVol R := by unfold ballVol; positivity
  have h1 := Real.rpow_pos_of_pos hB (1 / 2 : ℝ)
  have h2 := bornTotalOpBound_pos k hR hM.le
  have h3 := stripConst_pos k R
  have hk2 : 0 < k ^ 2 := by positivity
  unfold bornCapConst bornFunctionalBound
  positivity

/-- **The Born cap-to-sphere rate:** `holderStep κ₂ C (holderStep κ₁ C δ)`, `C = bornCapConst`,
`κᵢ = capExponent εᵢ`. Closed form `δ^{κ₁κ₂} C^{1-κ₁κ₂}` in `bornCapRate_eq`. -/
def bornCapRate (k : ℝ) {R : ℝ} (hR : 0 < R) (M ε₁ ε₂ δ : ℝ) : ℝ :=
  holderStep (capExponent ε₂) (bornCapConst k hR M)
    (holderStep (capExponent ε₁) (bornCapConst k hR M) δ)

theorem bornCapRate_eq {k : ℝ} (hk : k ≠ 0) {R : ℝ} (hR : 0 < R) {M : ℝ} (hM : 0 < M)
    (ε₁ ε₂ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    bornCapRate k hR M ε₁ ε₂ δ =
      δ ^ (capExponent ε₁ * capExponent ε₂) *
        bornCapConst k hR M ^ (1 - capExponent ε₁ * capExponent ε₂) :=
  holderStep_holderStep (bornCapConst_pos hk hR hM) hδ

theorem bornCapRate_nonneg (k : ℝ) {R : ℝ} (hR : 0 < R) {M : ℝ} (hM : 0 ≤ M)
    (ε₁ ε₂ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ bornCapRate k hR M ε₁ ε₂ δ := by
  have hB : 0 ≤ ballVol R := ballVol_nonneg hR.le
  have h2 := bornTotalOpBound_pos k hR hM
  have hC : 0 ≤ bornCapConst k hR M := by
    have h3 := stripConst_pos k R
    unfold bornCapConst bornFunctionalBound
    positivity
  exact holderStep_nonneg hC (holderStep_nonneg hC hδ)

/-- **Quantitative cap-to-sphere continuation of far-field differences below the Born threshold**
(no passivity). For `η₁, η₂ ∈ L^∞(X)` with `‖ηⱼ‖_∞ ≤ M` and `2 g ‖ηⱼ‖_{L²} ≤ 1`: if the far
fields differ by at most `δ` on `C₁ × C₂`, they differ by at most `bornCapRate δ` on `S² × S²`. -/
theorem norm_farFieldData_sub_le_bornCapRate (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (k : ℝ) {M : ℝ} (hM : 0 ≤ M) (η₁ η₂ : LInfR3 X)
    (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M)
    (hB₁ : 2 * (greenBound k R * ‖lInfToSupportedL2 hX hR hXsub η₁‖) ≤ 1)
    (hB₂ : 2 * (greenBound k R * ‖lInfToSupportedL2 hX hR hXsub η₂‖) ≤ 1)
    {p₁ p₂ : R3} (hq₁ : ‖p₁‖ = 1) (hq₂ : ‖p₂‖ = 1) {ε₁ ε₂ δ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hδ : 0 ≤ δ)
    (hcap : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
      ‖farFieldData k hX hR hXsub η₁ ω θ - farFieldData k hX hR hXsub η₂ ω θ‖ ≤ δ)
    (ω θ : R3) (hω : ‖ω‖ = 1) (hθ : ‖θ‖ = 1) :
    ‖farFieldData k hX hR hXsub η₁ ω θ - farFieldData k hX hR hXsub η₂ ω θ‖ ≤
      bornCapRate k hR M ε₁ ε₂ δ := by
  set K := 2 * bornFunctionalBound k hR M
  have hobs : ∀ θ' : R3, ‖θ'‖ = 1 → ∃ Λ : L2X X →L[ℂ] ℂ, ‖Λ‖ ≤ K ∧ ∀ v : R3,
      farFieldData k hX hR hXsub η₁ (-v) θ' - farFieldData k hX hR hXsub η₂ (-v) θ' =
        Λ (planeWaveL2 k v hXsub) := by
    intro θ' _
    obtain ⟨Λ₁, h₁, e₁⟩ := exists_obsFunctional_bound_born hX hR hXsub k hM η₁ hM₁ hB₁ θ'
    obtain ⟨Λ₂, h₂, e₂⟩ := exists_obsFunctional_bound_born hX hR hXsub k hM η₂ hM₂ hB₂ θ'
    refine ⟨Λ₁ - Λ₂, (norm_sub_le _ _).trans (by linarith), fun v => ?_⟩
    rw [e₁, e₂, sub_apply]
  have hinc : ∀ ω' : R3, ‖ω'‖ = 1 → ∃ Λ : L2X X →L[ℂ] ℂ, ‖Λ‖ ≤ K ∧ ∀ v : R3,
      farFieldData k hX hR hXsub η₁ ω' v - farFieldData k hX hR hXsub η₂ ω' v =
        Λ (planeWaveL2 k v hXsub) := by
    intro ω' _
    obtain ⟨Λ₁, h₁, e₁⟩ := exists_incFunctional_bound_born hX hR hXsub k hM η₁ hM₁ hB₁ ω'
    obtain ⟨Λ₂, h₂, e₂⟩ := exists_incFunctional_bound_born hX hR hXsub k hM η₂ hM₂ hB₂ ω'
    refine ⟨Λ₁ - Λ₂, (norm_sub_le _ _).trans (by linarith), fun v => ?_⟩
    rw [e₁, e₂, sub_apply]
  have h := norm_le_of_caps hX hR.le hXsub k
    (fun ω' θ' => farFieldData k hX hR hXsub η₁ ω' θ' - farFieldData k hX hR hXsub η₂ ω' θ')
    hobs hinc hq₁ hq₂ hε₁ hε₂ hδ hcap ω θ hω hθ
  have hK0 : 0 ≤ K := by
    obtain ⟨Λ, hΛ, -⟩ := hinc ω hω
    exact (norm_nonneg Λ).trans hΛ
  have hV0 : 0 ≤ (volume X).toReal ^ (1 / 2 : ℝ) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hC0 : 0 ≤ (volume X).toReal ^ (1 / 2 : ℝ) * K * stripConst k R :=
    mul_nonneg (mul_nonneg hV0 hK0) (stripConst_pos k R).le
  have hCC : (volume X).toReal ^ (1 / 2 : ℝ) * K * stripConst k R ≤ bornCapConst k hR M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (rpow_half_volume_le_ballVol hR hXsub)
      hK0) (stripConst_pos k R).le
  refine h.trans (holderStep_mono (capExponent_pos _).le (capExponent_le_one _) hC0 hCC
    (holderStep_nonneg hC0 hδ) ?_)
  exact holderStep_mono (capExponent_pos _).le (capExponent_le_one _) hC0 hCC hδ le_rfl

end CapRate

/-! ### Section 3: the Born branch from caps -/

section BornBranch

variable {X : Set R3}

/-- **Uniqueness from caps on the Born ball** (no passivity). On the ball `‖ιηⱼ‖_{L²} ≤ r` with
`2 g r ≤ 1` and `16 ewaldConst · m · g · r ≤ c`, if `ι(η₁ - η₂)` has Ewald visibility margin `c`
and the far fields at one `k ≠ 0` agree for `ω ∈ C₁`, `θ ∈ C₂`, then `η₁ = η₂`. -/
theorem eq_of_caps_born {k : ℝ} (hk : k ≠ 0) (hX : MeasurableSet X) (hXfin : volume X ≠ ⊤)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {c : ℝ} (hc : 0 < c) {r : ℝ}
    (hr : 0 ≤ r) (hgr : 2 * (greenBound k R * r) ≤ 1)
    (hsmall : 16 * ewaldConst k * measBound k X * greenBound k R * r ≤ c)
    (η₁ η₂ : LInfR3 X) (h₁ : ‖lInfToSupportedL2 hX hR hXsub η₁‖ ≤ r)
    (h₂ : ‖lInfToSupportedL2 hX hR hXsub η₂‖ ≤ r)
    (hvis : c * ‖lInfToSupportedL2 hX hR hXsub η₁ - lInfToSupportedL2 hX hR hXsub η₂‖ ≤
      ‖spectralProj (ewaldBall k) (measurableSet_ewaldBall k)
        ((lInfToSupportedL2 hX hR hXsub η₁ - lInfToSupportedL2 hX hR hXsub η₂ :
          SupportedL2 X hX) : L2R 3)‖)
    {p₁ p₂ : R3} (hq₁ : ‖p₁‖ = 1) (hq₂ : ‖p₂‖ = 1) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hdata : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
      farFieldData k hX hR hXsub η₁ ω θ = farFieldData k hX hR hXsub η₂ ω θ) :
    η₁ = η₂ := by
  have hg0 := greenBound_nonneg k R
  have hB₁ : 2 * (greenBound k R * ‖lInfToSupportedL2 hX hR hXsub η₁‖) ≤ 1 :=
    le_trans (by nlinarith [mul_le_mul_of_nonneg_left h₁ hg0]) hgr
  have hB₂ : 2 * (greenBound k R * ‖lInfToSupportedL2 hX hR hXsub η₂‖) ≤ 1 :=
    le_trans (by nlinarith [mul_le_mul_of_nonneg_left h₂ hg0]) hgr
  have hfull := farFieldData_eq_of_caps hX hR hXsub η₁ η₂ (isUnit_of_born k hX hR hXsub η₁ hB₁)
    (isUnit_of_born k hX hR hXsub η₂ hB₂) hq₁ hq₂ hε₁ hε₂ hdata
  exact lInfToSupportedL2_injective hX hR hXsub
    (eq_of_physicalFarField_eq hk hXfin hR hXsub hc hr hgr hsmall h₁ h₂ hvis
      fun ω θ hω hθ => hfull ω θ hω hθ)

/-- **Hölder stability from caps on the Born ball** (no passivity). Under the hypotheses of
`eq_of_caps_born` and `‖ηⱼ‖_∞ ≤ M`, if the far fields differ by at most `δ ≥ 0` for `ω ∈ C₁`,
`θ ∈ C₂`, then `‖ι(η₁ - η₂)‖_{L²} ≤ (2 ewaldConst k / c) · bornCapRate δ`. -/
theorem norm_sub_le_of_caps_born {k : ℝ} (hk : k ≠ 0) (hX : MeasurableSet X)
    (hXfin : volume X ≠ ⊤) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {c : ℝ}
    (hc : 0 < c) {r : ℝ} (hr : 0 ≤ r) (hgr : 2 * (greenBound k R * r) ≤ 1)
    (hsmall : 16 * ewaldConst k * measBound k X * greenBound k R * r ≤ c)
    {M : ℝ} (hM : 0 ≤ M) (η₁ η₂ : LInfR3 X) (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M)
    (h₁ : ‖lInfToSupportedL2 hX hR hXsub η₁‖ ≤ r)
    (h₂ : ‖lInfToSupportedL2 hX hR hXsub η₂‖ ≤ r)
    (hvis : c * ‖lInfToSupportedL2 hX hR hXsub η₁ - lInfToSupportedL2 hX hR hXsub η₂‖ ≤
      ‖spectralProj (ewaldBall k) (measurableSet_ewaldBall k)
        ((lInfToSupportedL2 hX hR hXsub η₁ - lInfToSupportedL2 hX hR hXsub η₂ :
          SupportedL2 X hX) : L2R 3)‖)
    {p₁ p₂ : R3} (hq₁ : ‖p₁‖ = 1) (hq₂ : ‖p₂‖ = 1) {ε₁ ε₂ δ : ℝ} (hε₁ : 0 < ε₁)
    (hε₂ : 0 < ε₂) (hδ : 0 ≤ δ)
    (hcap : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
      ‖farFieldData k hX hR hXsub η₁ ω θ - farFieldData k hX hR hXsub η₂ ω θ‖ ≤ δ) :
    ‖lInfToSupportedL2 hX hR hXsub η₁ - lInfToSupportedL2 hX hR hXsub η₂‖ ≤
      2 * ewaldConst k / c * bornCapRate k hR M ε₁ ε₂ δ := by
  have hg0 := greenBound_nonneg k R
  have hB₁ : 2 * (greenBound k R * ‖lInfToSupportedL2 hX hR hXsub η₁‖) ≤ 1 :=
    le_trans (by nlinarith [mul_le_mul_of_nonneg_left h₁ hg0]) hgr
  have hB₂ : 2 * (greenBound k R * ‖lInfToSupportedL2 hX hR hXsub η₂‖) ≤ 1 :=
    le_trans (by nlinarith [mul_le_mul_of_nonneg_left h₂ hg0]) hgr
  exact norm_sub_le_of_physicalFarField hk hXfin hR hXsub hc hr hgr hsmall h₁ h₂ hvis
    (bornCapRate_nonneg k hR hM ε₁ ε₂ hδ) fun ω θ hω hθ =>
      norm_farFieldData_sub_le_bornCapRate hX hR hXsub k hM η₁ η₂ hM₁ hM₂ hB₁ hB₂ hq₁ hq₂
        hε₁ hε₂ hδ hcap ω θ hω hθ

/-- **Hölder stability from caps, closed form:**
`‖ι(η₁ - η₂)‖_{L²} ≤ (2 ewaldConst k / c) · δ^{κ₁κ₂} · C^{1-κ₁κ₂}`, `C = bornCapConst k hR M`. -/
theorem norm_sub_le_holder_of_caps_born {k : ℝ} (hk : k ≠ 0) (hX : MeasurableSet X)
    (hXfin : volume X ≠ ⊤) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {c : ℝ}
    (hc : 0 < c) {r : ℝ} (hr : 0 ≤ r) (hgr : 2 * (greenBound k R * r) ≤ 1)
    (hsmall : 16 * ewaldConst k * measBound k X * greenBound k R * r ≤ c)
    {M : ℝ} (hM : 0 < M) (η₁ η₂ : LInfR3 X) (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M)
    (h₁ : ‖lInfToSupportedL2 hX hR hXsub η₁‖ ≤ r)
    (h₂ : ‖lInfToSupportedL2 hX hR hXsub η₂‖ ≤ r)
    (hvis : c * ‖lInfToSupportedL2 hX hR hXsub η₁ - lInfToSupportedL2 hX hR hXsub η₂‖ ≤
      ‖spectralProj (ewaldBall k) (measurableSet_ewaldBall k)
        ((lInfToSupportedL2 hX hR hXsub η₁ - lInfToSupportedL2 hX hR hXsub η₂ :
          SupportedL2 X hX) : L2R 3)‖)
    {p₁ p₂ : R3} (hq₁ : ‖p₁‖ = 1) (hq₂ : ‖p₂‖ = 1) {ε₁ ε₂ δ : ℝ} (hε₁ : 0 < ε₁)
    (hε₂ : 0 < ε₂) (hδ : 0 ≤ δ)
    (hcap : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
      ‖farFieldData k hX hR hXsub η₁ ω θ - farFieldData k hX hR hXsub η₂ ω θ‖ ≤ δ) :
    ‖lInfToSupportedL2 hX hR hXsub η₁ - lInfToSupportedL2 hX hR hXsub η₂‖ ≤
      2 * ewaldConst k / c * (δ ^ (capExponent ε₁ * capExponent ε₂) *
        bornCapConst k hR M ^ (1 - capExponent ε₁ * capExponent ε₂)) := by
  rw [← bornCapRate_eq hk hR hM ε₁ ε₂ hδ]
  exact norm_sub_le_of_caps_born hk hX hXfin hR hXsub hc hr hgr hsmall hM.le η₁ η₂ hM₁ hM₂ h₁ h₂
    hvis hq₁ hq₂ hε₁ hε₂ hδ hcap

/-- **Non-vacuous form for a visible class:** for every class `V` visible through the Ewald ball
with margin `c > 0` there is `r > 0` such that on `‖ιηⱼ‖_{L²} ≤ r`, `‖ηⱼ‖_∞ ≤ M`, cap closeness
`δ` of the far fields gives `‖ι(η₁ - η₂)‖_{L²} ≤ (2 ewaldConst k / c) · bornCapRate δ`. -/
theorem exists_cap_stability_radius_born {k : ℝ} (hk : k ≠ 0) (hX : MeasurableSet X)
    (hXfin : volume X ≠ ⊤) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    {V : Submodule ℂ (L2R 3)} {c : ℝ} (hc : 0 < c)
    (hvis : ∀ g ∈ V, c * ‖g‖ ≤ ‖spectralProj (ewaldBall k) (measurableSet_ewaldBall k) g‖) :
    ∃ r : ℝ, 0 < r ∧ ∀ (M : ℝ), 0 ≤ M → ∀ η₁ η₂ : LInfR3 X,
      ((lInfToSupportedL2 hX hR hXsub η₁ : SupportedL2 X hX) : L2R 3) ∈ V →
      ((lInfToSupportedL2 hX hR hXsub η₂ : SupportedL2 X hX) : L2R 3) ∈ V →
      ‖η₁‖ ≤ M → ‖η₂‖ ≤ M →
      ‖lInfToSupportedL2 hX hR hXsub η₁‖ ≤ r → ‖lInfToSupportedL2 hX hR hXsub η₂‖ ≤ r →
      ∀ {p₁ p₂ : R3}, ‖p₁‖ = 1 → ‖p₂‖ = 1 → ∀ {ε₁ ε₂ δ : ℝ}, 0 < ε₁ → 0 < ε₂ → 0 ≤ δ →
      (∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
        ‖farFieldData k hX hR hXsub η₁ ω θ - farFieldData k hX hR hXsub η₂ ω θ‖ ≤ δ) →
      ‖lInfToSupportedL2 hX hR hXsub η₁ - lInfToSupportedL2 hX hR hXsub η₂‖ ≤
        2 * ewaldConst k / c * bornCapRate k hR M ε₁ ε₂ δ := by
  have hA : 0 ≤ 16 * ewaldConst k * measBound k X * greenBound k R := by
    have := ewaldConst_nonneg k; have := measBound_nonneg k X; have := greenBound_nonneg k R
    positivity
  obtain ⟨r, hr0, hgr, hsmall⟩ := exists_small_radius (greenBound_nonneg k R) hA hc
  exact ⟨r, hr0, fun M hM η₁ η₂ hv₁ hv₂ hM₁ hM₂ h₁ h₂ p₁ p₂ hq₁ hq₂ ε₁ ε₂ δ hε₁ hε₂ hδ hcap =>
    norm_sub_le_of_caps_born hk hX hXfin hR hXsub hc hr0.le hgr hsmall hM η₁ η₂ hM₁ hM₂ h₁ h₂
      (hvis _ (coe_sub_mem hv₁ hv₂)) hq₁ hq₂ hε₁ hε₂ hδ hcap⟩

end BornBranch

/-! ### Section 4: instability witnesses for cap data -/

section Instability

/-- **Cap data:** `A` on `C₁ × C₂ = (B(p₁, ε₁) ∩ S²) × (B(p₂, ε₂) ∩ S²)`, `0` elsewhere. A
reconstruction map from cap data is any map applied to `capRestrict p₁ p₂ ε₁ ε₂ A`. -/
def capRestrict (p₁ p₂ : R3) (ε₁ ε₂ : ℝ) (A : R3 → R3 → ℂ) : R3 → R3 → ℂ := by
  classical
  exact fun ω θ => if ‖ω‖ = 1 ∧ ‖θ‖ = 1 ∧ dist ω p₁ < ε₁ ∧ dist θ p₂ < ε₂ then A ω θ else 0

/-- Cap data are bounded by the data on `S² × S²`: if `|A - B| ≤ δ` on `S² × S²` (`δ ≥ 0`),
the cap data differ by at most `δ` everywhere. -/
theorem norm_capRestrict_sub_le (p₁ p₂ : R3) (ε₁ ε₂ : ℝ) (A B : R3 → R3 → ℂ) {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖A ω θ - B ω θ‖ ≤ δ) (ω θ : R3) :
    ‖capRestrict p₁ p₂ ε₁ ε₂ A ω θ - capRestrict p₁ p₂ ε₁ ε₂ B ω θ‖ ≤ δ := by
  unfold capRestrict
  split_ifs with hc
  · exact h ω θ hc.1 hc.2.1
  · rw [sub_self, norm_zero]; exact hδ

/-- **Mandache lower bound for Born cap data (`H^α` Gaussian packets).** For `k ≠ 0`, `α > 0` and
any caps: the modulated Gaussians `η_M` have an `H^α` bound uniform in `M`; for
`0 < δ ≤ k² e^{-(π/4) M₀²}` and `M_δ = √((4/π) log(k²/δ))`, the Born cap data of `η_{M_δ}` and of
`0` differ by at most `δ` everywhere, and **every** reconstruction map `ℛ` from cap data errs by
at least `(c₁ (π/4)^{α/2} / 2) (log(k²/δ))^{-α/2}` on one of `0`, `η_{M_δ}`. -/
theorem gaussian_cap_mandache_log_lower_bound {k α : ℝ} (hk : k ≠ 0) (hα : 0 < α)
    (p₁ p₂ : R3) (ε₁ ε₂ : ℝ) :
    let M₀ : ℝ := max (2 * |k| / Real.pi + 1) 1
    let c₁ : ℝ := 2 ^ (-(3 : ℝ) / 4 - α / 2)
    ∃ S_H : ℝ, 0 ≤ S_H ∧
      (∀ M : ℝ,
        Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) *
          ‖𝓕 (modulatedGaussianFunND (by norm_num : 1 ≤ 3) α M) ζ‖ ^ 2) volume ∧
        ∫ ζ : R3, ‖ζ‖ ^ (2 * α) *
          ‖𝓕 (modulatedGaussianFunND (by norm_num : 1 ≤ 3) α M) ζ‖ ^ 2 ≤ S_H ^ 2) ∧
      ∀ {δ : ℝ}, 0 < δ → δ ≤ k ^ 2 * Real.exp (-(Real.pi / 4) * M₀ ^ 2) →
        let M_δ : ℝ := Real.sqrt ((4 / Real.pi) * Real.log (k ^ 2 / δ))
        (∀ ω θ : R3,
          ‖capRestrict p₁ p₂ ε₁ ε₂
              (bornFarFieldND k (modulatedGaussianFunND (by norm_num : 1 ≤ 3) α M_δ)) ω θ -
            capRestrict p₁ p₂ ε₁ ε₂ (bornFarFieldND k 0) ω θ‖ ≤ δ) ∧
        ∀ ℛ : (R3 → R3 → ℂ) → Lp ℂ 2 (volume : Measure R3),
          (c₁ * (Real.pi / 4) ^ (α / 2) / 2) * (Real.log (k ^ 2 / δ)) ^ (-(α / 2)) ≤
            max ‖ℛ (capRestrict p₁ p₂ ε₁ ε₂ (bornFarFieldND k 0)) - 0‖
              ‖ℛ (capRestrict p₁ p₂ ε₁ ε₂ (bornFarFieldND k 0)) -
                modulatedGaussianL2ND (by norm_num : 1 ≤ 3) α M_δ‖ := by
  obtain ⟨S_H, hSH, hsob, hgauss⟩ :=
    gaussian_farField_mandache_log_minimax_lower_bound_ND (d := 3) (by norm_num) hk hα
  refine ⟨S_H, hSH, hsob, fun {δ} hδ0 hδle => ?_⟩
  obtain ⟨-, hdata, hlow⟩ := hgauss hδ0 hδle
  refine ⟨fun ω θ => norm_capRestrict_sub_le p₁ p₂ ε₁ ε₂ _ _ hδ0.le (fun ω θ hω hθ => ?_) ω θ,
    fun ℛ => hlow (fun A => ℛ (capRestrict p₁ p₂ ε₁ ε₂ A))⟩
  rw [bornFarFieldND_zero, sub_zero]
  exact hdata ω θ hω hθ

/-- **No Hölder rate from Born cap data on `C_c^∞(B_R)`.** For every `k`, `R > 0`, `α > 0` and
any caps, the smooth modulated bumps `η_M ∈ C_c^∞(B_R)` have an `H^α` bound uniform in `M`, and
no reconstruction map `ℛ` from cap data has a Hölder rate: for no `C ≥ 0`, `γ > 0` does
`|B_{η_M}| ≤ δ` on `C₁ × C₂` force the worst-case error on `{0, η_M}` below `C δ^γ` for all
large `M`. -/
theorem no_holder_stability_from_caps (k : ℝ) {R α : ℝ} (hR : 0 < R) (hα : 0 < α)
    (p₁ p₂ : R3) (ε₁ ε₂ : ℝ) :
    let X : Set R3 := closedBall (0 : R3) R
    ∃ S_H : ℝ, 0 ≤ S_H ∧
      (∀ M : ℝ,
        Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) *
          ‖𝓕 (contrastExtND X (modulatedBumpLInfND (by norm_num : 1 ≤ 3) hR α M)) ζ‖ ^ 2)
          volume ∧
        ∫ ζ : R3, ‖ζ‖ ^ (2 * α) *
          ‖𝓕 (contrastExtND X (modulatedBumpLInfND (by norm_num : 1 ≤ 3) hR α M)) ζ‖ ^ 2 ≤
          S_H ^ 2) ∧
      ∀ (ℛ : (R3 → R3 → ℂ) → Lp ℂ 2 (volume : Measure R3)) {C γ : ℝ}, 0 ≤ C → 0 < γ →
        ¬ (∀ M : ℝ, max (2 * |k| / Real.pi + 1) 1 ≤ M →
          ∀ δ : ℝ, (∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
              ‖bornFarFieldND k
                (contrastExtND X (modulatedBumpLInfND (by norm_num : 1 ≤ 3) hR α M)) ω θ‖ ≤ δ) →
            max ‖ℛ (capRestrict p₁ p₂ ε₁ ε₂ (bornFarFieldND k 0)) - 0‖
              ‖ℛ (capRestrict p₁ p₂ ε₁ ε₂ (bornFarFieldND k 0)) -
                modulatedBumpL2ND (by norm_num : 1 ≤ 3) hR α M‖ ≤ C * δ ^ γ) := by
  obtain ⟨S_H, hSH, hsob, -, hno⟩ :=
    no_holder_stability_for_compact_farField_ND (d := 3) (by norm_num) k hR hα
  refine ⟨S_H, hSH, hsob, fun ℛ C γ hC hγ hcap => ?_⟩
  exact hno (fun A => ℛ (capRestrict p₁ p₂ ε₁ ε₂ A)) hC hγ fun M hM δ hfull =>
    hcap M hM δ fun ω θ hω hθ _ _ => hfull ω θ hω hθ

end Instability

/-! ### Section 5: capstone -/

section Capstone

variable {X : Set R3}

/-- **Limited aperture: the Born branch from caps, and its instability witness** (3D).
For `X ⊆ B̄(0, R)` of finite measure, `k ≠ 0`, open caps `C₁ = B(p₁, ε₁) ∩ S²`,
`C₂ = B(p₂, ε₂) ∩ S²`, a visibility margin `c > 0` through the Ewald ball and `M > 0`:
1. **Uniqueness from caps** on the Born ball (`2 g r ≤ 1`, `16 ewaldConst · m · g · r ≤ c`), any
   bounded contrasts, passive or not.
2. **Hölder stability from caps** there: cap closeness `δ` gives
   `‖ι(η₁ - η₂)‖_{L²} ≤ (2 ewaldConst k / c) · δ^{κ₁κ₂} · bornCapConst^{1-κ₁κ₂}`.
3. **Mandache lower bound (`H^α` Gaussians)** for every reconstruction map from Born cap data:
   `≥ (c₁ (π/4)^{α/2} / 2) (log(k²/δ))^{-α/2}`.
4. **No Hölder rate (`C_c^∞(B_R)`)** for any reconstruction map from Born cap data. -/
theorem limitedAperture_born_and_instability_3D {k : ℝ} (hk : k ≠ 0) (hX : MeasurableSet X)
    (hXfin : volume X ≠ ⊤) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    {c : ℝ} (hc : 0 < c) {r : ℝ} (hr : 0 ≤ r) (hgr : 2 * (greenBound k R * r) ≤ 1)
    (hsmall : 16 * ewaldConst k * measBound k X * greenBound k R * r ≤ c)
    {M : ℝ} (hM : 0 < M) {α : ℝ} (hα : 0 < α)
    {p₁ p₂ : R3} (hq₁ : ‖p₁‖ = 1) (hq₂ : ‖p₂‖ = 1) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    -- (1) uniqueness from caps on the Born ball
    (∀ η₁ η₂ : LInfR3 X, ‖lInfToSupportedL2 hX hR hXsub η₁‖ ≤ r →
      ‖lInfToSupportedL2 hX hR hXsub η₂‖ ≤ r →
      c * ‖lInfToSupportedL2 hX hR hXsub η₁ - lInfToSupportedL2 hX hR hXsub η₂‖ ≤
        ‖spectralProj (ewaldBall k) (measurableSet_ewaldBall k)
          ((lInfToSupportedL2 hX hR hXsub η₁ - lInfToSupportedL2 hX hR hXsub η₂ :
            SupportedL2 X hX) : L2R 3)‖ →
      (∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
        farFieldData k hX hR hXsub η₁ ω θ = farFieldData k hX hR hXsub η₂ ω θ) →
      η₁ = η₂) ∧
    -- (2) Hölder stability from caps on the Born ball
    (∀ η₁ η₂ : LInfR3 X, ‖η₁‖ ≤ M → ‖η₂‖ ≤ M →
      ‖lInfToSupportedL2 hX hR hXsub η₁‖ ≤ r → ‖lInfToSupportedL2 hX hR hXsub η₂‖ ≤ r →
      c * ‖lInfToSupportedL2 hX hR hXsub η₁ - lInfToSupportedL2 hX hR hXsub η₂‖ ≤
        ‖spectralProj (ewaldBall k) (measurableSet_ewaldBall k)
          ((lInfToSupportedL2 hX hR hXsub η₁ - lInfToSupportedL2 hX hR hXsub η₂ :
            SupportedL2 X hX) : L2R 3)‖ →
      ∀ {δ : ℝ}, 0 ≤ δ →
      (∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
        ‖farFieldData k hX hR hXsub η₁ ω θ - farFieldData k hX hR hXsub η₂ ω θ‖ ≤ δ) →
      ‖lInfToSupportedL2 hX hR hXsub η₁ - lInfToSupportedL2 hX hR hXsub η₂‖ ≤
        2 * ewaldConst k / c * (δ ^ (capExponent ε₁ * capExponent ε₂) *
          bornCapConst k hR M ^ (1 - capExponent ε₁ * capExponent ε₂))) ∧
    -- (3) Mandache log lower bound from Born cap data (H^α Gaussians)
    (let M₀ : ℝ := max (2 * |k| / Real.pi + 1) 1
      let c₁ : ℝ := 2 ^ (-(3 : ℝ) / 4 - α / 2)
      ∀ {δ : ℝ}, 0 < δ → δ ≤ k ^ 2 * Real.exp (-(Real.pi / 4) * M₀ ^ 2) →
        let M_δ : ℝ := Real.sqrt ((4 / Real.pi) * Real.log (k ^ 2 / δ))
        (∀ ω θ : R3,
          ‖capRestrict p₁ p₂ ε₁ ε₂
              (bornFarFieldND k (modulatedGaussianFunND (by norm_num : 1 ≤ 3) α M_δ)) ω θ -
            capRestrict p₁ p₂ ε₁ ε₂ (bornFarFieldND k 0) ω θ‖ ≤ δ) ∧
        ∀ ℛ : (R3 → R3 → ℂ) → Lp ℂ 2 (volume : Measure R3),
          (c₁ * (Real.pi / 4) ^ (α / 2) / 2) * (Real.log (k ^ 2 / δ)) ^ (-(α / 2)) ≤
            max ‖ℛ (capRestrict p₁ p₂ ε₁ ε₂ (bornFarFieldND k 0)) - 0‖
              ‖ℛ (capRestrict p₁ p₂ ε₁ ε₂ (bornFarFieldND k 0)) -
                modulatedGaussianL2ND (by norm_num : 1 ≤ 3) α M_δ‖) ∧
    -- (4) no Hölder rate from Born cap data on C_c^∞(B_R)
    (∀ (ℛ : (R3 → R3 → ℂ) → Lp ℂ 2 (volume : Measure R3)) {C γ : ℝ}, 0 ≤ C → 0 < γ →
      ¬ (∀ M' : ℝ, max (2 * |k| / Real.pi + 1) 1 ≤ M' →
        ∀ δ : ℝ, (∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
            ‖bornFarFieldND k (contrastExtND (closedBall (0 : R3) R)
              (modulatedBumpLInfND (by norm_num : 1 ≤ 3) hR α M')) ω θ‖ ≤ δ) →
          max ‖ℛ (capRestrict p₁ p₂ ε₁ ε₂ (bornFarFieldND k 0)) - 0‖
            ‖ℛ (capRestrict p₁ p₂ ε₁ ε₂ (bornFarFieldND k 0)) -
              modulatedBumpL2ND (by norm_num : 1 ≤ 3) hR α M'‖ ≤ C * δ ^ γ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro η₁ η₂ h₁ h₂ hvis hdata
    exact eq_of_caps_born hk hX hXfin hR hXsub hc hr hgr hsmall η₁ η₂ h₁ h₂ hvis hq₁ hq₂ hε₁ hε₂
      hdata
  · intro η₁ η₂ hM₁ hM₂ h₁ h₂ hvis δ hδ hcap
    exact norm_sub_le_holder_of_caps_born hk hX hXfin hR hXsub hc hr hgr hsmall hM η₁ η₂ hM₁ hM₂
      h₁ h₂ hvis hq₁ hq₂ hε₁ hε₂ hδ hcap
  · obtain ⟨-, -, -, h⟩ := gaussian_cap_mandache_log_lower_bound hk hα p₁ p₂ ε₁ ε₂
    exact h
  · obtain ⟨-, -, -, h⟩ := no_holder_stability_from_caps k hR hα p₁ p₂ ε₁ ε₂
    exact h

end Capstone

end MathlibExt.Analysis.Scattering.LimitedApertureBornAndInstability3D
