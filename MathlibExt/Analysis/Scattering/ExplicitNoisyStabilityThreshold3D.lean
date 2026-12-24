/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ExplicitResolventBound3D

/-!
# An explicit noise threshold `δ₀` for the noisy plane-wave rate (3D, passive media)

Rung R6c of the noisy plane-wave stability line. The rate theorem of R6a
(`norm_sub_le_rate_of_noisy_farField`) holds for `0 < δ < δ₀`, but `δ₀` is extracted from a
filter (`eventually_rate_conditions` through `nhdsGT_basis`), so it is only shown to exist. Here
each of the nine eventual conditions is solved for the data level and `δ₀` is written down.

## The threshold

With `β = 1/(1+γ)`, `b = cutDecay`, `μ = cutScale`, `c = 3(R + 2d)`, `κ = 2/(2α+3)`,
`s₀ = 2c (L k² M/π)` and step constants `D₁`, `D₂` (as in R6a):

* `T₀ = max (max 1 s₀) (max (2 log (max D₂ 1)) ((2|c|π)^{1/(1-κ)}))` (`levelThreshold`):
  every `T ≥ T₀` has `T ≥ 1`, `T ≥ s₀` and `D₂ e^{cπT^κ} ≤ e^T`;
* `τ₂ = max (5μ) (2T₀/b)` (`secondCutThreshold`): the outer cut `t₂ ≥ τ₂`;
* `τ₁ = max (max (5μ) (2 log (max D₁ 1)/b)) (2τ₂^{1+γ}/b)` (`firstCutThreshold`): the inner cut;
* `ℓ₀ = τ₁^{1+γ}` (`logThreshold`) and `δ₀ = (k²/4π) e^{-ℓ₀}` (`noiseThreshold`).

For `0 < δ < δ₀`, `ℓ = log(k²/(4πδ)) ≥ ℓ₀`, and `rate_conditions_of_le` gives all nine
conditions of R6a at `ℓ`.

The step constants of R6a contain `|X|^{1/2}`, `‖G‖` and `‖1_X‖`; they are replaced by upper bounds
in `R` alone (`|X| ≤ |B_R|`, `‖G‖ ≤ k²√(R/2π)`, `‖1_X‖ ≤ 1`, `classMassBar`, `boxWaveBar`), so
`δ₀ = noiseThreshold k hR hRL M Λ α γ` is a closed form in `k, R, L, M, Λ, α, γ` and the fixed
shell numbers of R4b (`shellM₁`, `shellM₂`, `shellWaveConst`, the angular-spectrum integrals in
`stepConst`). It does not depend on `X` beyond `X ⊆ closedBall 0 R`, nor on `S_H`.

## Main results

* `rate_conditions_of_le`: the nine conditions of `eventually_rate_conditions` for every
  `ℓ ≥ logThreshold …` (no filter).
* `norm_sub_le_rate_of_noisy_farField_threshold`: the R6a rate for every `0 < δ < noiseThreshold`.
* `explicitNoiseThreshold`, `norm_sub_le_rate_of_noisy_farField_explicitThreshold`: the same with
  the explicit resolvent bound `Λ = explicitResolventBound k hR M` of E3, so the threshold is a
  closed form in `k, R, L, M, α, γ`.
* Capstone clause 10 (`NoisyPlaneWaveStabilityRateExplicit`,
  `physical_diffraction_tomography_3D_rate_threshold`).

## Not in this file

The threshold is explicit, not sharp: it inherits the doubly exponential `Λ(k, R, M)` of E3
through `D₁`, `D₂`, and the factor-2 slack of each step of R6a.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D

open MeasureTheory FourierTransform Filter Topology Metric Set Laplacian
open scoped SchwartzMap

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.NoisyDualRunge3D
open MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3DNoisy
open MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D
open MathlibExt.Analysis.Scattering.PassiveResolventBound3D
open MathlibExt.Analysis.Scattering.ExplicitResolventBound3D (ExplicitResolventBoundPassive
  physical_diffraction_tomography_3D_rate_explicit)
open scoped ENNReal

/-! ### Section 1: the nine conditions of R6a past an explicit level -/

/-- The level beyond which `D e^{cπT^κ} ≤ e^T`:
`max (2 log (max D 1)) ((2|c|π)^{1/(1-κ)})`. -/
def expPowThreshold (D c κ : ℝ) : ℝ :=
  max (2 * Real.log (max D 1)) ((2 * |c| * Real.pi) ^ (1 / (1 - κ)))

/-- **`D e^{cπT^κ} ≤ e^T` for every `T ≥ expPowThreshold D c κ`** (`κ < 1`, `T > 0`). -/
theorem mul_exp_rpow_le_exp_of_le {D c κ T : ℝ} (hκ : κ < 1) (hT0 : 0 < T)
    (hT : expPowThreshold D c κ ≤ T) :
    D * Real.exp (c * (Real.pi * T ^ κ)) ≤ Real.exp T := by
  have hT1 : 2 * Real.log (max D 1) ≤ T := (le_max_left _ _).trans hT
  have hT2 : (2 * |c| * Real.pi) ^ (1 / (1 - κ)) ≤ T := (le_max_right _ _).trans hT
  have hDpos : 0 < max D 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hD : D ≤ Real.exp (T / 2) := by
    calc D ≤ max D 1 := le_max_left _ _
      _ = Real.exp (Real.log (max D 1)) := (Real.exp_log hDpos).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have h1κ : 0 < 1 - κ := by linarith
  have hA0 : 0 ≤ 2 * |c| * Real.pi := by positivity
  have hpow : 2 * |c| * Real.pi ≤ T ^ (1 - κ) := by
    calc 2 * |c| * Real.pi = ((2 * |c| * Real.pi) ^ (1 / (1 - κ))) ^ (1 - κ) := by
          rw [← Real.rpow_mul hA0, one_div_mul_cancel h1κ.ne', Real.rpow_one]
      _ ≤ T ^ (1 - κ) := Real.rpow_le_rpow (by positivity) hT2 h1κ.le
  have hsplit : T ^ (1 - κ) * T ^ κ = T := by
    have hsum : 1 - κ + κ = 1 := by ring
    rw [← Real.rpow_add hT0, hsum, Real.rpow_one]
  have hTk : 0 ≤ T ^ κ := Real.rpow_nonneg hT0.le κ
  have hc : c * (Real.pi * T ^ κ) ≤ T / 2 := by
    calc c * (Real.pi * T ^ κ) ≤ |c| * (Real.pi * T ^ κ) :=
          mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
      _ = 2 * |c| * Real.pi * T ^ κ / 2 := by ring
      _ ≤ T ^ (1 - κ) * T ^ κ / 2 := by gcongr
      _ = T / 2 := by rw [hsplit]
  rcases le_or_gt D 0 with hD0 | hD0
  · exact (mul_nonpos_of_nonpos_of_nonneg hD0 (Real.exp_pos _).le).trans (Real.exp_pos _).le
  calc D * Real.exp (c * (Real.pi * T ^ κ)) ≤ Real.exp (T / 2) * Real.exp (T / 2) :=
        mul_le_mul hD (Real.exp_le_exp.2 hc) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp T := by rw [← Real.exp_add]; ring_nf

/-- The threshold on the final level `T`: `T₀ = max (max 1 s₀) (expPowThreshold D₂ c κ)`. -/
def levelThreshold (c κ D₂ s₀ : ℝ) : ℝ := max (max 1 s₀) (expPowThreshold D₂ c κ)

/-- The threshold on the outer cut `t₂`: `τ₂ = max (5μ) (2T₀/b)`. -/
def secondCutThreshold (b μ c κ D₂ s₀ : ℝ) : ℝ :=
  max (5 * μ) (2 * levelThreshold c κ D₂ s₀ / b)

/-- The threshold on the inner cut `t₁`:
`τ₁ = max (max (5μ) (2 log (max D₁ 1)/b)) (2τ₂^{1+γ}/b)`. -/
def firstCutThreshold (b γ μ c κ D₁ D₂ s₀ : ℝ) : ℝ :=
  max (max (5 * μ) (2 * Real.log (max D₁ 1) / b))
    (2 * secondCutThreshold b μ c κ D₂ s₀ ^ (1 + γ) / b)

/-- The threshold on `ℓ = log(k²/(4πδ))`: `ℓ₀ = τ₁^{1+γ}`. -/
def logThreshold (b γ μ c κ D₁ D₂ s₀ : ℝ) : ℝ := firstCutThreshold b γ μ c κ D₁ D₂ s₀ ^ (1 + γ)

theorem logThreshold_pos {b γ μ c κ D₁ D₂ s₀ : ℝ} (hμ : 0 < μ) :
    0 < logThreshold b γ μ c κ D₁ D₂ s₀ := by
  have h : 5 * μ ≤ firstCutThreshold b γ μ c κ D₁ D₂ s₀ :=
    (le_max_left _ _).trans (le_max_left _ _)
  exact Real.rpow_pos_of_pos ((by positivity : (0 : ℝ) < 5 * μ).trans_le h) _

/-- `x^{1+γ} ≤ y`, `x ≥ 0` give `x ≤ y^{1/(1+γ)}`. -/
theorem le_rpow_inv_of_rpow_le {γ x y : ℝ} (hγ : 0 < γ) (hx : 0 ≤ x) (hxy : x ^ (1 + γ) ≤ y) :
    x ≤ y ^ (1 / (1 + γ)) := by
  have hγ1 : 0 < 1 + γ := by linarith
  calc x = (x ^ (1 + γ)) ^ (1 / (1 + γ)) := by
        rw [← Real.rpow_mul hx, mul_one_div_cancel hγ1.ne', Real.rpow_one]
    _ ≤ y ^ (1 / (1 + γ)) := Real.rpow_le_rpow (by positivity) hxy (by positivity)

/-- **The nine conditions of R6a for every `ℓ ≥ ℓ₀`** (the closed-form replacement of
`eventually_rate_conditions`). Any `D₁' ≤ D₁`, `D₂' ≤ D₂` may stand in the conclusion. -/
theorem rate_conditions_of_le {b γ μ κ c D₁ D₂ s₀ D₁' D₂' ℓ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hμ : 0 < μ) (hκ : κ < 1) (hD₁ : D₁' ≤ D₁) (hD₂ : D₂' ≤ D₂)
    (hℓ : logThreshold b γ μ c κ D₁ D₂ s₀ ≤ ℓ) :
    0 < ℓ ∧ 0 < ℓ ^ (1 / (1 + γ)) ∧ 5 ≤ ℓ ^ (1 / (1 + γ)) / μ ∧
      D₁' ≤ Real.exp (b / 2 * ℓ ^ (1 / (1 + γ))) ∧
      0 < (b / 2 * ℓ ^ (1 / (1 + γ))) ^ (1 / (1 + γ)) ∧
      5 ≤ (b / 2 * ℓ ^ (1 / (1 + γ))) ^ (1 / (1 + γ)) / μ ∧
      1 ≤ levelT b (1 / (1 + γ)) ℓ ∧ s₀ ≤ levelT b (1 / (1 + γ)) ℓ ∧
      D₂' * Real.exp (c * (Real.pi * levelT b (1 / (1 + γ)) ℓ ^ κ)) ≤
        Real.exp (levelT b (1 / (1 + γ)) ℓ) := by
  obtain ⟨T₀, hT₀⟩ : ∃ x, x = levelThreshold c κ D₂ s₀ := ⟨_, rfl⟩
  obtain ⟨τ₂, hτ₂⟩ : ∃ x, x = secondCutThreshold b μ c κ D₂ s₀ := ⟨_, rfl⟩
  obtain ⟨τ₁, hτ₁⟩ : ∃ x, x = firstCutThreshold b γ μ c κ D₁ D₂ s₀ := ⟨_, rfl⟩
  have hℓτ : τ₁ ^ (1 + γ) ≤ ℓ := by rw [hτ₁]; exact hℓ
  have h5μ : 0 < 5 * μ := by positivity
  have hτ₁5 : 5 * μ ≤ τ₁ := by rw [hτ₁]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hτ₁D : 2 * Real.log (max D₁ 1) / b ≤ τ₁ := by
    rw [hτ₁]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hτ₁2 : 2 * τ₂ ^ (1 + γ) / b ≤ τ₁ := by rw [hτ₁, hτ₂]; exact le_max_right _ _
  have hτ₂5 : 5 * μ ≤ τ₂ := by rw [hτ₂]; exact le_max_left _ _
  have hτ₂T : 2 * T₀ / b ≤ τ₂ := by rw [hτ₂, hT₀]; exact le_max_right _ _
  have hτ₁0 : 0 < τ₁ := h5μ.trans_le hτ₁5
  have hτ₂0 : 0 < τ₂ := h5μ.trans_le hτ₂5
  have hℓ0 : 0 < ℓ := (Real.rpow_pos_of_pos hτ₁0 _).trans_le hℓτ
  -- the inner cut `t₁ = ℓ^β ≥ τ₁`
  obtain ⟨t₁, ht₁d⟩ : ∃ x, x = ℓ ^ (1 / (1 + γ)) := ⟨_, rfl⟩
  have ht₁ : τ₁ ≤ t₁ := ht₁d ▸ le_rpow_inv_of_rpow_le hγ hτ₁0.le hℓτ
  have ht₁0 : 0 < t₁ := hτ₁0.trans_le ht₁
  have hbt : b * τ₁ ≤ b * t₁ := mul_le_mul_of_nonneg_left ht₁ hb.le
  rw [div_le_iff₀ hb] at hτ₁D hτ₁2 hτ₂T
  -- the outer cut `t₂ = (b t₁/2)^β ≥ τ₂`
  have hτ₂t : τ₂ ^ (1 + γ) ≤ b / 2 * t₁ := by linarith
  obtain ⟨t₂, ht₂d⟩ : ∃ x, x = (b / 2 * t₁) ^ (1 / (1 + γ)) := ⟨_, rfl⟩
  have ht₂ : τ₂ ≤ t₂ := ht₂d ▸ le_rpow_inv_of_rpow_le hγ hτ₂0.le hτ₂t
  have ht₂0 : 0 < t₂ := hτ₂0.trans_le ht₂
  -- the level `T = b t₂/2 ≥ T₀`
  have hTeq : levelT b (1 / (1 + γ)) ℓ = b / 2 * t₂ := by rw [levelT, ht₂d, ht₁d]
  have hbt₂ : b * τ₂ ≤ b * t₂ := mul_le_mul_of_nonneg_left ht₂ hb.le
  have hT : T₀ ≤ levelT b (1 / (1 + γ)) ℓ := by rw [hTeq]; linarith
  have hT1 : 1 ≤ T₀ := by rw [hT₀]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hTs : s₀ ≤ T₀ := by rw [hT₀]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hTe : expPowThreshold D₂ c κ ≤ T₀ := by rw [hT₀]; exact le_max_right _ _
  have hD₁e : D₁' ≤ Real.exp (b / 2 * t₁) := by
    have hDpos : 0 < max D₁ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    calc D₁' ≤ max D₁ 1 := hD₁.trans (le_max_left _ _)
      _ = Real.exp (Real.log (max D₁ 1)) := (Real.exp_log hDpos).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have hT0 : 0 < levelT b (1 / (1 + γ)) ℓ := by linarith
  refine ⟨hℓ0, ht₁d ▸ ht₁0, ?_, ht₁d ▸ hD₁e, ?_, ?_, by linarith, by linarith, ?_⟩
  · rw [← ht₁d, le_div_iff₀ hμ]; linarith
  · rw [← ht₁d, ← ht₂d]; exact ht₂0
  · rw [← ht₁d, ← ht₂d, le_div_iff₀ hμ]; linarith
  · calc D₂' * Real.exp (c * (Real.pi * levelT b (1 / (1 + γ)) ℓ ^ κ)) ≤
          D₂ * Real.exp (c * (Real.pi * levelT b (1 / (1 + γ)) ℓ ^ κ)) :=
          mul_le_mul_of_nonneg_right hD₂ (Real.exp_pos _).le
      _ ≤ _ := mul_exp_rpow_le_exp_of_le hκ hT0 (hTe.trans hT)

/-- `δ < (k²/4π) e^{-ℓ₀}` gives `ℓ₀ ≤ log(k²/(4πδ))`. -/
theorem le_log_dataLevel {k δ ℓ₀ : ℝ} (hk : 0 < k) (hδ : 0 < δ)
    (hδ₀ : δ < k ^ 2 / (4 * Real.pi) * Real.exp (-ℓ₀)) :
    ℓ₀ ≤ Real.log (k ^ 2 / (4 * Real.pi * δ)) := by
  have hπ := Real.pi_pos
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h1 : δ * Real.exp ℓ₀ < k ^ 2 / (4 * Real.pi) := by
    have := mul_lt_mul_of_pos_right hδ₀ (Real.exp_pos ℓ₀)
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  rw [lt_div_iff₀ (by positivity)] at h1
  rw [le_div_iff₀ (by positivity)]
  calc Real.exp ℓ₀ * (4 * Real.pi * δ) = δ * Real.exp ℓ₀ * (4 * Real.pi) := by ring
    _ ≤ k ^ 2 := h1.le

/-! ### Section 2: the step constants of R6a bounded in `R` alone -/

/-- `stepConst` is monotone in its last argument. -/
theorem stepConst_mono {k : ℝ} (hk : 0 < k) (d : ℝ) {M₁ M₂ Vw c c' : ℝ} (hM₁ : 0 ≤ M₁)
    (hM₂ : 0 ≤ M₂) (hVw : 0 ≤ Vw) (hcc : c ≤ c') :
    stepConst k d M₁ M₂ Vw c ≤ stepConst k d M₁ M₂ Vw c' := by
  have hP := shellP_nonneg hk d hM₁ hM₂
  have hQ := shellQ_nonneg hk d hM₁ hM₂
  have h : stepConst k d M₁ M₂ Vw c' - stepConst k d M₁ M₂ Vw c =
      Vw * ((c' - c) * (shellP k d M₁ M₂ + shellQ k d M₁ M₂ * Real.exp (d * k / 8))) := by
    unfold stepConst; ring
  have h0 : 0 ≤ Vw * ((c' - c) * (shellP k d M₁ M₂ + shellQ k d M₁ M₂ * Real.exp (d * k / 8))) :=
    mul_nonneg hVw (mul_nonneg (by linarith) (by positivity))
  linarith

/-- The source-mass constant with `|X| ≤ |B_R|`, `‖G‖ ≤ k²√(R/2π)`, `‖1_X‖ ≤ 1`:
`|B_R|^{1/2} (1 + √(4πR³/3) M Λ k² √(R/2π))`. -/
def classMassBar (k R M Λ : ℝ) : ℝ :=
  ExplicitResolventBound3D.ballVol R ^ (1 / 2 : ℝ) *
    (1 + Real.sqrt (4 * Real.pi / 3 * R ^ 3) * M *
      (Λ * (k ^ 2 * Real.sqrt (R / (2 * Real.pi)))))

/-- The `L²(X)` constant with `|X| ≤ |B_R|`: `|B_R|^{1/2} + L^{3/2}`. -/
def boxWaveBar (R L : ℝ) : ℝ := ExplicitResolventBound3D.ballVol R ^ (1 / 2 : ℝ) + Real.sqrt (L ^ 3)

theorem classMassBar_nonneg (k : ℝ) {R M Λ : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) :
    0 ≤ classMassBar k R M Λ := by
  have := ExplicitResolventBound3D.ballVol_nonneg hR
  unfold classMassBar; positivity

theorem rpow_half_volume_le_ballVol {X : Set R3} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) :
    (volume X).toReal ^ (1 / 2 : ℝ) ≤ ExplicitResolventBound3D.ballVol R ^ (1 / 2 : ℝ) :=
  Real.rpow_le_rpow ENNReal.toReal_nonneg
    (ExplicitResolventBound3D.measureReal_le_ballVol hR hXsub) (by norm_num)

theorem classSourceMass_le_classMassBar (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M Λ : ℝ} (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) :
    classSourceMass k hX hR hXsub M Λ ≤ classMassBar k R M Λ := by
  have hG : ‖helmholtzVolumeBilin k hX hR hXsub‖ * ‖RungeDensityPropertyC3D.oneX X‖ ≤
      k ^ 2 * Real.sqrt (R / (2 * Real.pi)) := by
    have h1 : ‖RungeDensityPropertyC3D.oneX X‖ ≤ 1 := norm_incidentPlaneWave_le_one 0 0 X
    calc _ ≤ ‖helmholtzVolumeBilin k hX hR hXsub‖ * 1 :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg (helmholtzVolumeBilin k hX hR hXsub))
      _ ≤ _ := by rw [mul_one]; exact norm_helmholtzVolumeBilin_le k hX hR hXsub
  have hin : 1 + Real.sqrt (4 * Real.pi / 3 * R ^ 3) * M *
      (Λ * (‖helmholtzVolumeBilin k hX hR hXsub‖ * ‖RungeDensityPropertyC3D.oneX X‖)) ≤
      1 + Real.sqrt (4 * Real.pi / 3 * R ^ 3) * M *
        (Λ * (k ^ 2 * Real.sqrt (R / (2 * Real.pi)))) := by
    gcongr
  have hin0 : 0 ≤ 1 + Real.sqrt (4 * Real.pi / 3 * R ^ 3) * M *
      (Λ * (‖helmholtzVolumeBilin k hX hR hXsub‖ * ‖RungeDensityPropertyC3D.oneX X‖)) := by
    have := norm_nonneg (helmholtzVolumeBilin k hX hR hXsub)
    have := norm_nonneg (RungeDensityPropertyC3D.oneX X)
    positivity
  have hB := ExplicitResolventBound3D.ballVol_nonneg hR.le
  unfold classSourceMass classMassBar
  exact mul_le_mul (rpow_half_volume_le_ballVol hR hXsub) hin hin0 (by positivity)

theorem boxWaveConst_le_boxWaveBar {X : Set R3} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (L : ℝ) : boxWaveConst X L ≤ boxWaveBar R L := by
  unfold boxWaveConst boxWaveBar
  linarith [rpow_half_volume_le_ballVol hR hXsub]

/-! ### Section 3: the threshold and the rate -/

/-- The inner step constant `D₁` of R6a, bounded in `R` alone. -/
def stepBar₁ (k : ℝ) {R : ℝ} (hR : 0 < R) {L : ℝ} (hRL : 2 * R < L) (M Λ : ℝ) : ℝ :=
  stepConst k ((L - 2 * R) / 8) (shellM₁ hR (shellGap_pos hRL)) (shellM₂ hR (shellGap_pos hRL))
    (shellWaveConst R L)
    (classMassBar k R M Λ * (Λ * (ExplicitResolventBound3D.ballVol R ^ (1 / 2 : ℝ) * (2 * M))))

/-- The outer step constant `D₂` of R6a, bounded in `R` alone. -/
def stepBar₂ (k : ℝ) {R : ℝ} (hR : 0 < R) {L : ℝ} (hRL : 2 * R < L) (M Λ : ℝ) : ℝ :=
  stepConst k ((L - 2 * R) / 8) (shellM₁ hR (shellGap_pos hRL)) (shellM₂ hR (shellGap_pos hRL))
    (shellWaveConst R L) (classMassBar k R M Λ * (2 * M * boxWaveBar R L))

/-- The threshold `ℓ₀` on `log(k²/(4πδ))` for the class `‖ηⱼ‖_∞ ≤ M`, `‖(1 - Gηⱼ)⁻¹‖ ≤ Λ`. -/
def noiseLogThreshold (k : ℝ) {R : ℝ} (hR : 0 < R) {L : ℝ} (hRL : 2 * R < L) (M Λ α γ : ℝ) :
    ℝ :=
  logThreshold (cutDecay k R L γ) γ (cutScale k R ((L - 2 * R) / 8) γ)
    (3 * (R + 2 * ((L - 2 * R) / 8))) (2 / (2 * α + 3)) (stepBar₁ k hR hRL M Λ)
    (stepBar₂ k hR hRL M Λ) (2 * (3 * (R + 2 * ((L - 2 * R) / 8))) * (L * k ^ 2 * M / Real.pi))

/-- **The noise threshold** `δ₀ = (k²/4π) e^{-ℓ₀}`, `ℓ₀ = noiseLogThreshold`. -/
def noiseThreshold (k : ℝ) {R : ℝ} (hR : 0 < R) {L : ℝ} (hRL : 2 * R < L) (M Λ α γ : ℝ) : ℝ :=
  k ^ 2 / (4 * Real.pi) * Real.exp (-noiseLogThreshold k hR hRL M Λ α γ)

theorem noiseThreshold_pos {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {L : ℝ} (hRL : 2 * R < L)
    (M Λ α γ : ℝ) : 0 < noiseThreshold k hR hRL M Λ α γ := by
  have := Real.pi_pos
  unfold noiseThreshold; positivity

/-- **Rung R6c: noisy plane-wave stability with an explicit rate and an explicit noise threshold
(3D, passive media).** R6a (`norm_sub_le_rate_of_noisy_farField`) with `δ₀` given in closed form:
on the class `‖ηⱼ‖_∞ ≤ M`, `‖(1 - G ηⱼ)⁻¹‖ ≤ Λ`, `H^α` bound `S_H`, every
`0 < δ < noiseThreshold k hR hRL M Λ α γ` gives
`‖1_X (η₁ - η₂)‖_{L²} ≤ rateConst k R L M S_H α γ · (log (k²/(4πδ)))^{-θ/(1+γ)²}`. -/
theorem norm_sub_le_rate_of_noisy_farField_threshold {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {L : ℝ} (hRL : 2 * R < L) {M Λ α S_H γ : ℝ} (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) (hα : 0 < α)
    (hSH : 0 ≤ S_H) (hγ : 0 < γ) :
    ∀ η₁ η₂ : LInfR3 X,
      (∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η₁ y).im) →
      (∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η₂ y).im) →
      ‖η₁‖ ≤ M → ‖η₂‖ ≤ M →
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)‖ ≤ Λ →
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ ≤ Λ →
      Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume →
      ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2 →
      ∀ δ : ℝ, 0 < δ → δ < noiseThreshold k hR hRL M Λ α γ →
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
      ExplicitResolventBound3D.ballVol R ^ (1 / 2 : ℝ) * (2 * M) :=
    mul_le_mul_of_nonneg_right (rpow_half_volume_le_ballVol hR hXsub) (by linarith)
  have hBb : 2 * M * boxWaveConst X L ≤ 2 * M * boxWaveBar R L :=
    mul_le_mul_of_nonneg_left (boxWaveConst_le_boxWaveBar hR hXsub L) (by linarith)
  have hCb0 := classMassBar_nonneg k hR.le hM hΛ
  -- the actual step constants are below the closed-form ones
  have hD₁ : stepConst k ((L - 2 * R) / 8) (shellM₁ hR hd) (shellM₂ hR hd) (shellWaveConst R L)
        (classSourceMass k hX hR hXsub M Λ * (Λ * ((volume X).toReal ^ (1 / 2 : ℝ) * (2 * M)))) ≤
      stepBar₁ k hR hRL M Λ :=
    stepConst_mono hk _ hm₁ hm₂ hVw
      (mul_le_mul hCb (mul_le_mul_of_nonneg_left hFb hΛ) (mul_nonneg hΛ hF) hCb0)
  have hD₂ : stepConst k ((L - 2 * R) / 8) (shellM₁ hR hd) (shellM₂ hR hd) (shellWaveConst R L)
        (classSourceMass k hX hR hXsub M Λ * (2 * M * boxWaveConst X L)) ≤
      stepBar₂ k hR hRL M Λ :=
    stepConst_mono hk _ hm₁ hm₂ hVw (mul_le_mul hCb hBb (by positivity) hCb0)
  intro η₁ η₂ hp₁ hp₂ hM₁ hM₂ hΛ₁ hΛ₂ hsob_int hsob_le δ hδ0 hδδ hdata
  have hℓ₀ := le_log_dataLevel hk hδ0 hδδ
  obtain ⟨hℓ0, ht₁0, hu₁, hD₁', ht₂0, hu₂, hT1, hTs, hT⟩ :=
    rate_conditions_of_le hb hγ hμ hκ hD₁ hD₂ hℓ₀
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log (k ^ 2 / (4 * Real.pi * δ)) := ⟨_, rfl⟩
  rw [← hℓ] at hℓ0 ht₁0 hu₁ hD₁' ht₂0 hu₂ hT1 hTs hT ⊢
  obtain ⟨T, hTd⟩ : ∃ T, T = levelT (cutDecay k R L γ) (1 / (1 + γ)) ℓ := ⟨_, rfl⟩
  rw [← hTd] at hT1 hTs hT
  have hT0 : 0 < T := by linarith
  have hβγ : 1 / (1 + γ) * (1 + γ) = 1 := one_div_mul_cancel (by linarith)
  -- the data level is exactly `exp(-t₁^{1+γ})`
  have hε : |4 * Real.pi * δ / k ^ 2| ≤ Real.exp (-(ℓ ^ (1 / (1 + γ))) ^ (1 + γ)) := by
    rw [← Real.rpow_mul hℓ0.le, hβγ, Real.rpow_one, hℓ, Real.exp_neg,
      Real.exp_log (by positivity), abs_of_nonneg (by positivity), inv_div]
  -- the inner level feeds the outer cut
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
    (mul_nonneg hCs (by positivity)) hγ hμ hμγ ht₁0 hu₁
    (abs_nonneg _) hε ht₂0 hu₂ hlink
  have hlogω : Real.log (1 / Real.exp (-T)) = T := by
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have hb2T : cutDecay k R L γ * (cutDecay k R L γ / 2 * ℓ ^ (1 / (1 + γ))) ^ (1 / (1 + γ)) =
      2 * T := by rw [hTd, levelT]; ring
  have hmain := norm_sub_le_log_of_noisy_farField_fixedCuts hk hX hR hXsub η₁ η₂ hp₁ hp₂ hM₁ hM₂
    hdata hRL (sourceMassConst_le_classSourceMass k hX hR hXsub η₁ hM₁ hΛ₁)
    (sourceMassConst_le_classSourceMass k hX hR hXsub η₂ hM₂ hΛ₂) hΛ₂
    (toReal_eLpNorm_sub_le hXsub η₁ η₂ hM₁ hM₂) (le_cutAt hk hu₁) (le_cutAt hk hu₂) hα hSH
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

/-! ### Section 4: the threshold with the explicit resolvent bound of E3 -/

/-- **The noise threshold on the passive class `‖ηⱼ‖_∞ ≤ M`:** `noiseThreshold` at
`Λ = explicitResolventBound k hR M`, a closed form in `k, R, L, M, α, γ`. -/
def explicitNoiseThreshold (k : ℝ) {R : ℝ} (hR : 0 < R) {L : ℝ} (hRL : 2 * R < L) (M α γ : ℝ) :
    ℝ :=
  noiseThreshold k hR hRL M (ExplicitResolventBound3D.explicitResolventBound k hR M) α γ

theorem explicitNoiseThreshold_pos {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {L : ℝ}
    (hRL : 2 * R < L) (M α γ : ℝ) : 0 < explicitNoiseThreshold k hR hRL M α γ :=
  noiseThreshold_pos hk hR hRL _ _ _ _

/-- **Noisy plane-wave stability with an explicit rate, an explicit resolvent bound and an explicit
noise threshold** (3D, passive media). For passive `‖ηⱼ‖_∞ ≤ M` with `H^α` bound `S_H`, every
`0 < δ < explicitNoiseThreshold k hR hRL M α γ` gives
`‖1_X (η₁ - η₂)‖_{L²} ≤ rateConst k R L M S_H α γ · (log (k²/(4πδ)))^{-θ/(1+γ)²}`. -/
theorem norm_sub_le_rate_of_noisy_farField_explicitThreshold {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {L : ℝ} (hRL : 2 * R < L) {M α S_H γ : ℝ} (hM : 0 ≤ M) (hα : 0 < α)
    (hSH : 0 ≤ S_H) (hγ : 0 < γ) :
    ∀ η₁ η₂ : LInfR3 X,
      (∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η₁ y).im) →
      (∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η₂ y).im) →
      ‖η₁‖ ≤ M → ‖η₂‖ ≤ M →
      Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume →
      ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2 →
      ∀ δ : ℝ, 0 < δ → δ < explicitNoiseThreshold k hR hRL M α γ →
      (∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
        ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
          farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) →
      ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
        rateConst k R L M S_H α γ *
          Real.log (k ^ 2 / (4 * Real.pi * δ)) ^ (-rateExponent α γ) :=
  fun η₁ η₂ hp₁ hp₂ hM₁ hM₂ =>
    norm_sub_le_rate_of_noisy_farField_threshold hk hX hR hXsub hRL hM
      (ExplicitResolventBound3D.explicitResolventBound_pos hk hR hM).le hα hSH hγ η₁ η₂ hp₁ hp₂
      hM₁ hM₂ (ExplicitResolventBound3D.norm_lsResolvent_le_explicit hX hR hXsub hk hM η₁ hp₁ hM₁)
      (ExplicitResolventBound3D.norm_lsResolvent_le_explicit hX hR hXsub hk hM η₂ hp₂ hM₂)

/-! ### Section 5: capstone clause 10 -/

section Capstone

variable {X : Set R3}

/-- **Noisy plane-wave stability with an explicit noise threshold** (clause 10): for every `M ≥ 0`,
`α > 0`, `S_H ≥ 0`, `γ > 0`, the threshold `explicitNoiseThreshold k hR hRL M α γ` is positive and
every `0 < δ` below it gives the rate of clause 8 on passive `‖ηⱼ‖_∞ ≤ M` with `H^α` bound `S_H`. -/
def NoisyPlaneWaveStabilityRateExplicit (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L) : Prop :=
  ∀ M α S_H γ : ℝ, 0 ≤ M → 0 < α → 0 ≤ S_H → 0 < γ →
    0 < explicitNoiseThreshold k hR hRL M α γ ∧
    ∀ η₁ η₂ : LInfR3 X, IsPassive η₁ → IsPassive η₂ → ‖η₁‖ ≤ M → ‖η₂‖ ≤ M →
      Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume →
      ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2 →
      ∀ δ : ℝ, 0 < δ → δ < explicitNoiseThreshold k hR hRL M α γ →
      (∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
        ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
          farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) →
      ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
        rateConst k R L M S_H α γ *
          Real.log (k ^ 2 / (4 * Real.pi * δ)) ^ (-rateExponent α γ)

/-- **Clause 10 holds** for every `k > 0`, `X ⊆ closedBall 0 R` and box `L > 2R`. -/
theorem noisyPlaneWaveStabilityRateExplicit {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L) :
    NoisyPlaneWaveStabilityRateExplicit k hX hR hXsub hRL := fun _ _ _ _ hM hα hSH hγ =>
  ⟨explicitNoiseThreshold_pos hk hR hRL _ _ _,
    norm_sub_le_rate_of_noisy_farField_explicitThreshold hk hX hR hXsub hRL hM hα hSH hγ⟩

/-- **Physical diffraction tomography in 3D with an explicit noise threshold.** Clauses 1-9 are
those of `physical_diffraction_tomography_3D_rate_explicit`; clause 10 is
`NoisyPlaneWaveStabilityRateExplicit`: the rate of clause 8 holds for every
`0 < δ < explicitNoiseThreshold k hR hRL M α γ`, a closed form in `k, R, L, M, α, γ`. -/
theorem physical_diffraction_tomography_3D_rate_threshold {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ}
    (hRL : 2 * R < L) :
    -- 1. Forward problem: unique total field, which solves the Helmholtz equation
    (∀ η : SupportedL2 X hX, IsPassiveL2 η → ∀ θ : R3, ‖θ‖ = 1 →
      (∃! u : LInfR3 X, u = incidentPlaneWave k θ X + helmholtzVolumeBilin k hX hR hXsub η u) ∧
      totalField k hX hR hXsub η θ = incidentPlaneWave k θ X +
        helmholtzVolumeBilin k hX hR hXsub η (totalField k hX hR hXsub η θ) ∧
      ∀ φ : 𝓢(R3, ℂ),
        ∫ x : R3, totalWavefield3D k θ η (totalField k hX hR hXsub η θ) x *
          (Δ φ x + (k : ℂ) ^ 2 * (1 + X.indicator (η : L2R 3) x) * φ x) = 0) ∧
    -- 2. Uniqueness: plane-wave far fields at one k determine a passive contrast
    (∀ η₁ η₂ : LInfR3 X, IsPassive η₁ → IsPassive η₂ →
      SamePlaneWaveData k hX hR hXsub η₁ η₂ → η₁ = η₂) ∧
    -- 3. Plane-wave data determine the CGO scattering transform
    (∀ η₁ η₂ : LInfR3 X, IsPassive η₁ → IsPassive η₂ →
      SamePlaneWaveData k hX hR hXsub η₁ η₂ → ∀ (ξ : R3) (s : ℝ),
        cgoScatteringTransform hX hR hXsub k η₁ ξ s hRL =
          cgoScatteringTransform hX hR hXsub k η₂ ξ s hRL) ∧
    -- 4. Fourier limit of the (η-built) CGO transform, with explicit rate
    (∀ (η : LInfR3 X) (ξ : R3),
      Tendsto (fun s : ℝ => ((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransform hX hR hXsub k η ξ s hRL)
        atTop (𝓝 (𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ))) ∧
      ∀ s : ℝ, 0 < s → L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s →
        ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransform hX hR hXsub k η ξ s hRL -
            𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
          L ^ 4 * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖)) ∧
    -- 5. Stable Born branch on a visible model class
    (∀ {ι : Type} [Fintype ι] (θ : ι → R3) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
      {V : Submodule ℂ (L2R 3)} (hV : V ≤ SupportedL2 X hX) [CompleteSpace V] {c ρ : ℝ}
      (hc : 0 < c) (hvis : VisibleOn Y hY V c), 0 < ρ → ρ < 1 →
      ∀ (η : SupportedL2 X hX), IsPassiveL2 η → ∀ (hmem : (η : L2R 3) ∈ V),
        maxWavenumber (fun _ : ι => k) ^ 2 * Real.sqrt (R / (2 * Real.pi)) *
            ‖η‖ <
          (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * c⁻¹) →
        (multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).forwardMap
            η =
          multiAngleMeasBilin (fun _ => k) θ hX Y hY η
            (fun j => totalField k hX hR hXsub η (θ j)) ∧
        (visibleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub hV).invBornSum
            (visibleLeftInverse Y hY V hc hvis)
            ((multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).forwardMap
              η) = ⟨_, hmem⟩ ∧
        ∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
          ∀ (δ : ℝ) (ϕ_δ : ι → L2R 3), 0 < δ → δ < δ₀ →
            ‖ϕ_δ - (multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).forwardMap
              η‖ ≤ δ →
            ‖invBornPartialSum (visibleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub hV)
                (visibleLeftInverse Y hY V hc hvis) ϕ_δ
                (max 1 (optimalTruncOrder ρ δ)) - ⟨_, hmem⟩‖ ≤ C_opt * δ) ∧
    -- 6. Noisy plane-wave stability, uniform on an a priori class
    NoisyPlaneWaveStability k hX hR hXsub hRL ∧
    -- 7. Noisy plane-wave stability with an explicit logarithmic rate in `δ`
    NoisyPlaneWaveStabilityRate k hX hR hXsub hRL ∧
    -- 8. The same rate on the class `‖ηⱼ‖_∞ ≤ M` plus `H^α` (resolvent bound derived from `M`)
    NoisyPlaneWaveStabilityRatePassive k hX hR hXsub hRL ∧
    -- 9. The resolvent bound on the passive class `‖η‖_∞ ≤ M` is explicit
    ExplicitResolventBoundPassive k hX hR hXsub ∧
    -- 10. The rate of clause 8 holds below an explicit noise threshold
    NoisyPlaneWaveStabilityRateExplicit k hX hR hXsub hRL := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    physical_diffraction_tomography_3D_rate_explicit hk hX hR hXsub hRL
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, noisyPlaneWaveStabilityRateExplicit hk hX hR hXsub hRL⟩

end Capstone

end MathlibExt.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D
