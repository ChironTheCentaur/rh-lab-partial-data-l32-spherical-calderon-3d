/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MultiScaleCGORichardson3D
public import MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D
public import MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D

/-!
# Multi-Scale CGO Logarithmic Stability Exponent Beyond `1` (3D, AH19)

Combines the order-`m` dyadic Richardson-extrapolated CGO Fourier recovery error
`O((1 + |k| + ‖ξ‖)^{m - 1} / s^m)` from `MultiScaleCGORichardson3D` (AH18) with the
explicit dual Runge modulus of `NoisyDualRungeRate3D` and the logarithmic cut optimization
of `NoisyStabilityExplicitRate3D`.

## Main results
1. **`MultiScaleLogOptimization`:**
   * `multiScaleRateExponent m α γ = (m * α / (α + m + 1 / 2)) * (1 / (1 + γ)) ^ 2`.
   * Exact match to `rateExponent α γ` at `m = 1` (`multiScaleRateExponent_one`), strict
     monotonicity in `m` (`multiScaleRateExponent_strictMono_m`), explicit witness
     `multiScaleRateExponent 2 6 (1 / 10) = 2400 / 2057 > 1` surpassing the single-scale
     `< 1` ceiling (`multiScaleRateExponent_two_six_tenth`), linear-in-`α` scaling at
     `m = ⌈α⌉₊` (`multiScaleRateExponent_ceil_ge`), and `m`-linear scaling at `α = 2m + 4`
     (`multiScaleRateExponent_two_m_add_four_ge`).
   * Abstract optimization `le_multiScale_log_rate_of_exp_add_inv`.
2. **`MultiScaleNoisyPlaneWaveStability3D`:**
   * `norm_cgoProductPairing_le_of_noisy_farField_passive`.
   * `norm_fourier_sub_le_multiscale_noisy_farField_passive` (dyadic Richardson combination
     across `s_r = 2^r s`, `0 ≤ r < m`).
   * `norm_sub_le_multiscale_rate_of_noisy_farField` (explicit constant
     `multiScaleRateConst` and exponent `multiScaleRateExponent m α γ` on
     `smoothClass X (2 * m + 4) M`).
3. **`MatchedSpaceLinearInAlphaBracket3D`:**
   * `smoothClass_sub_mem` and `matched_multiscale_linear_in_alpha_bracket_3D`, proving that
     on the exact same `smoothClass X (2 * m + 4) M` space, both the upper-bound log exponent
     and the Mandache lower-bound log exponent `(7 / 3) * (2 * m + 4)` scale linearly in `m`
     with uniform ratio `≤ 21 * (1 + γ) ^ 2`.
4. **Capstone:** `multiscale_cgo_log_exponent_3D_capstone`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.MultiScaleCGOLogExponent3D

open MeasureTheory FourierTransform Filter Topology Metric Set
open scoped ComplexConjugate ENNReal RealInnerProductSpace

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
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.NoisyDualRunge3D
open MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability3D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate3D
open MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D
open MathlibExt.Analysis.Scattering.SobolevScalingStabilityExponent
open MathlibExt.Analysis.Scattering.ElementaryWiring3D
open MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D
open MathlibExt.Analysis.Scattering.ElementaryMandacheAndRecon
open MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D
open MathlibExt.Analysis.Scattering.MultiScaleCGORichardson3D
open MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D (L2X)

/-! ### Section 1: Multi-scale logarithmic exponent optimization -/

section MultiScaleLogOptimization

/-- Multi-scale logarithmic stability exponent at Richardson order `m`, Sobolev order `α`,
and spectral-cut slack `γ`: `(m * α / (α + m + 1 / 2)) * (1 / (1 + γ)) ^ 2`. -/
def multiScaleRateExponent (m : ℕ) (α γ : ℝ) : ℝ :=
  ((m : ℝ) * α / (α + (m : ℝ) + 1 / 2)) * (1 / (1 + γ)) ^ 2

/-- At order `m = 1`, `multiScaleRateExponent` equals the single-scale `rateExponent`. -/
theorem multiScaleRateExponent_one (α γ : ℝ) :
    multiScaleRateExponent 1 α γ = rateExponent α γ := by
  unfold multiScaleRateExponent rateExponent
  push_cast
  have h : α + 1 + 1 / 2 = (2 * α + 3) / 2 := by ring
  rw [h]
  by_cases h0 : 2 * α + 3 = 0
  · simp [h0]
  · field_simp [h0]

theorem multiScaleRateExponent_pos {m : ℕ} (hm : 1 ≤ m) {α γ : ℝ} (hα : 0 < α) (hγ : 0 ≤ γ) :
    0 < multiScaleRateExponent m α γ := by
  unfold multiScaleRateExponent
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  positivity

/-- Strict monotonicity of the multi-scale exponent in the Richardson order `m`. -/
theorem multiScaleRateExponent_strictMono_m {m₁ m₂ : ℕ} (hm : m₁ < m₂) {α γ : ℝ}
    (hα : 0 < α) (hγ : 0 ≤ γ) :
    multiScaleRateExponent m₁ α γ < multiScaleRateExponent m₂ α γ := by
  unfold multiScaleRateExponent
  have hlt : (m₁ : ℝ) < (m₂ : ℝ) := by exact_mod_cast hm
  have hfrac : (m₁ : ℝ) * α / (α + (m₁ : ℝ) + 1 / 2) <
      (m₂ : ℝ) * α / (α + (m₂ : ℝ) + 1 / 2) := by
    have hd1 : 0 < α + (m₁ : ℝ) + 1 / 2 := by positivity
    have hd2 : 0 < α + (m₂ : ℝ) + 1 / 2 := by positivity
    rw [div_lt_div_iff₀ hd1 hd2]
    have hdiff : (m₂ : ℝ) * α * (α + (m₁ : ℝ) + 1 / 2) -
        (m₁ : ℝ) * α * (α + (m₂ : ℝ) + 1 / 2) =
        ((m₂ : ℝ) - (m₁ : ℝ)) * α * (α + 1 / 2) := by ring
    have hpos : 0 < ((m₂ : ℝ) - (m₁ : ℝ)) * α * (α + 1 / 2) :=
      mul_pos (mul_pos (sub_pos.mpr hlt) hα) (by linarith)
    linarith
  exact mul_lt_mul_of_pos_right hfrac (by positivity)

/-- Explicit witness beating the single-scale ceiling `rateExponent α γ < 1`:
at `m = 2`, `α = 6`, `γ = 1 / 10`, the exponent equals `2400 / 2057 > 1`. -/
theorem multiScaleRateExponent_two_six_tenth :
    multiScaleRateExponent 2 6 (1 / 10) = 2400 / 2057 ∧
      1 < multiScaleRateExponent 2 6 (1 / 10) := by
  unfold multiScaleRateExponent
  constructor <;> norm_num

/-- Linear-in-`α` lower bound when choosing `m = ⌈α⌉₊` for any `α ≥ 1`, `γ ≥ 0`. -/
theorem multiScaleRateExponent_ceil_ge {α γ : ℝ} (hα : 1 ≤ α) (hγ : 0 ≤ γ) :
    (2 / 7 : ℝ) * α * (1 / (1 + γ)) ^ 2 ≤ multiScaleRateExponent ⌈α⌉₊ α γ := by
  unfold multiScaleRateExponent
  have hα_pos : 0 < α := by linarith
  have hlo : α ≤ (⌈α⌉₊ : ℝ) := Nat.le_ceil α
  have hhi : (⌈α⌉₊ : ℝ) < α + 1 := Nat.ceil_lt_add_one hα_pos.le
  have hfrac : (2 / 7 : ℝ) * α ≤ (⌈α⌉₊ : ℝ) * α / (α + (⌈α⌉₊ : ℝ) + 1 / 2) := by
    have hden : 0 < α + (⌈α⌉₊ : ℝ) + 1 / 2 := by linarith
    rw [le_div_iff₀ hden]
    nlinarith
  exact mul_le_mul_of_nonneg_right hfrac (by positivity)

/-- Linear-in-`m` (and linear-in-`2m + 4`) lower bound for `α = 2 * m + 4`, `m ≥ 1`. -/
theorem multiScaleRateExponent_two_m_add_four_ge {m : ℕ} (hm : 1 ≤ m) {γ : ℝ} (hγ : 0 ≤ γ) :
    (2 / 3 : ℝ) * (m : ℝ) * (1 / (1 + γ)) ^ 2 <
        multiScaleRateExponent m (2 * (m : ℝ) + 4) γ ∧
      (1 / 9 : ℝ) * (2 * (m : ℝ) + 4) * (1 / (1 + γ)) ^ 2 ≤
        multiScaleRateExponent m (2 * (m : ℝ) + 4) γ := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hden : 0 < (2 * (m : ℝ) + 4) + (m : ℝ) + 1 / 2 := by linarith
  have h1 : (2 / 3 : ℝ) * (m : ℝ) <
      (m : ℝ) * (2 * (m : ℝ) + 4) / ((2 * (m : ℝ) + 4) + (m : ℝ) + 1 / 2) := by
    rw [lt_div_iff₀ hden]
    nlinarith
  have h2 : (1 / 9 : ℝ) * (2 * (m : ℝ) + 4) ≤ (2 / 3 : ℝ) * (m : ℝ) := by linarith
  unfold multiScaleRateExponent
  constructor
  · exact mul_lt_mul_of_pos_right h1 (by positivity)
  · exact mul_le_mul_of_nonneg_right (h2.trans h1.le) (by positivity)

/-- Elementary exponential decay bound `exp (-x) ≤ m! / x^m` for `x > 0`. -/
theorem exp_neg_le_factorial_div_pow (m : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ (Nat.factorial m : ℝ) / x ^ m := by
  have h1 : x ^ m / (Nat.factorial m : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx.le m
  have hfac : (0 : ℝ) < Nat.factorial m := by exact_mod_cast Nat.factorial_pos m
  rw [Real.exp_neg, le_div_iff₀ (pow_pos hx m)]
  have h2 : x ^ m ≤ Real.exp x * (Nat.factorial m : ℝ) := (div_le_iff₀ hfac).mp h1
  calc (Real.exp x)⁻¹ * x ^ m
      ≤ (Real.exp x)⁻¹ * (Real.exp x * (Nat.factorial m : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (Real.exp_pos x).le)
    _ = (Nat.factorial m : ℝ) := by
        rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos x).ne', one_mul]

/-- Explicit constant in the abstract multi-scale Fourier-to-`L²` balance. -/
def multiScaleBalanceConst (m : ℕ) (A B c : ℝ) : ℝ :=
  (Nat.factorial m : ℝ) * A * (2 : ℝ) ^ m + B * (2 * c) ^ m

theorem multiScaleBalanceConst_nonneg (m : ℕ) {A B c : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 ≤ c) :
    0 ≤ multiScaleBalanceConst m A B c := by
  unfold multiScaleBalanceConst; positivity

/-- **Abstract multi-scale logarithmic balance:** if on the ball `‖ζ‖ ≤ ρ` (with
`ρ = (log (1 / ω))^{m / (α + m + 1/2)}`) and at `s = log (1 / ω) / (2 c)` we have
`F ≤ A e^{c s} ω + B ρ^{m - 1} / s^m`, then
`F ≤ multiScaleBalanceConst m A B c * ρ^{m - 1} * (log (1 / ω))^{-m}`. -/
theorem le_multiScale_log_rate_of_exp_add_inv {m : ℕ} {F A B c ω α : ℝ}
    (hA : 0 ≤ A) (hc : 0 < c) (hα : 0 < α) (hω0 : 0 < ω) (hℓ1 : 1 ≤ Real.log (1 / ω))
    (hF : F ≤ A * Real.exp (c * (Real.log (1 / ω) / (2 * c))) * ω +
      B * ((Real.log (1 / ω)) ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2))) ^ (m - 1) /
        (Real.log (1 / ω) / (2 * c)) ^ m) :
    F ≤ multiScaleBalanceConst m A B c *
      ((Real.log (1 / ω)) ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2))) ^ (m - 1) *
      ((Real.log (1 / ω)) ^ m)⁻¹ := by
  set ℓ := Real.log (1 / ω)
  have hℓ : 0 < ℓ := by linarith
  set ρ := ℓ ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2))
  have hρ1 : 1 ≤ ρ ^ (m - 1) :=
    one_le_pow₀ (Real.one_le_rpow hℓ1 (by positivity))
  have hexp : Real.exp (c * (ℓ / (2 * c))) * ω = Real.exp (-(ℓ / 2)) := by
    have hω_eq : ω = Real.exp (-ℓ) := by
      dsimp [ℓ]; rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
    rw [hω_eq, ← Real.exp_add]
    congr 1; field_simp [hc.ne']; ring
  have ht1 : A * Real.exp (c * (ℓ / (2 * c))) * ω ≤
      (Nat.factorial m : ℝ) * A * (2 : ℝ) ^ m * ρ ^ (m - 1) * (ℓ ^ m)⁻¹ := by
    rw [mul_assoc, hexp]
    have hbd := exp_neg_le_factorial_div_pow m (half_pos hℓ)
    have heq : (Nat.factorial m : ℝ) / (ℓ / 2) ^ m =
        (Nat.factorial m : ℝ) * (2 : ℝ) ^ m * (ℓ ^ m)⁻¹ := by
      rw [div_pow, div_div_eq_mul_div, div_eq_mul_inv]
    rw [heq] at hbd
    calc A * Real.exp (-(ℓ / 2))
        ≤ A * ((Nat.factorial m : ℝ) * (2 : ℝ) ^ m * (ℓ ^ m)⁻¹) :=
          mul_le_mul_of_nonneg_left hbd hA
      _ = (Nat.factorial m : ℝ) * A * (2 : ℝ) ^ m * (ℓ ^ m)⁻¹ := by ring
      _ ≤ (Nat.factorial m : ℝ) * A * (2 : ℝ) ^ m * (ℓ ^ m)⁻¹ * ρ ^ (m - 1) :=
          le_mul_of_one_le_right (by positivity) hρ1
      _ = _ := by ring
  have ht2 : B * ρ ^ (m - 1) / (ℓ / (2 * c)) ^ m =
      B * (2 * c) ^ m * ρ ^ (m - 1) * (ℓ ^ m)⁻¹ := by
    rw [div_pow, div_div_eq_mul_div, div_eq_mul_inv]; ring
  exact hF.trans ((add_le_add ht1 ht2.le).trans_eq (by unfold multiScaleBalanceConst; ring))

end MultiScaleLogOptimization

/-! ### Section 2: Multi-scale noisy plane-wave stability (3D) -/

section MultiScaleNoisyPlaneWaveStability3D

/-- **Exact exponent identity** balancing the low-frequency ball error against the Sobolev tail
at cutoff `ρ = ℓ^{m / (α + m + 1 / 2)}`:
`ρ^{3/2} * ρ^{m - 1} / ℓ^m = ℓ^{-(m * α / (α + m + 1 / 2))}`. -/
theorem multiScale_ball_balance_eq {m : ℕ} (hm : 1 ≤ m) {α ℓ : ℝ} (hα : 0 < α) (hℓ : 0 < ℓ) :
    (ℓ ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2))) ^ ((3 : ℝ) / 2) *
        (ℓ ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2))) ^ (m - 1) * (ℓ ^ m)⁻¹ =
      ℓ ^ (-((m : ℝ) * α / (α + (m : ℝ) + 1 / 2))) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hd : α + (m : ℝ) + 1 / 2 ≠ 0 := by linarith
  set κ := (m : ℝ) / (α + (m : ℝ) + 1 / 2)
  rw [← Real.rpow_natCast (ℓ ^ κ) (m - 1), ← Real.rpow_natCast ℓ m,
    ← Real.rpow_neg hℓ.le, ← Real.rpow_mul hℓ.le, ← Real.rpow_mul hℓ.le,
    ← Real.rpow_add hℓ, ← Real.rpow_add hℓ]
  congr 1
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub hm, Nat.cast_one]
  rw [hcast]
  dsimp [κ]
  field_simp [hd]
  ring

/-- **Exact high-frequency Sobolev tail identity** at cutoff
`ρ = ℓ^{m / (α + m + 1 / 2)}`:
`S_H / ρ^α = S_H * ℓ^{-(m * α / (α + m + 1 / 2))}`. -/
theorem multiScale_tail_balance_eq (m : ℕ) {α ℓ S_H : ℝ} (hℓ : 0 < ℓ) :
    S_H / (ℓ ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2))) ^ α =
      S_H * ℓ ^ (-((m : ℝ) * α / (α + (m : ℝ) + 1 / 2))) := by
  rw [← Real.rpow_mul hℓ.le, div_eq_mul_inv, ← Real.rpow_neg hℓ.le]
  congr 2
  ring

/-- **Multi-scale logarithmic `L²` stability from a Richardson-CGO Fourier bound:**
if for every `ζ` with `‖ζ‖ ≤ ρ := (log (1 / ω))^{m / (α + m + 1 / 2)}` and
`s := log (1 / ω) / (2 c)` we have
`‖𝓕(1_X f)(ζ)‖ ≤ A e^{c s} ω + B (1 + |k| + 2π ρ)^{m - 1} / s^m`,
then for `0 < ω < 1`, `log (1 / ω) ≥ 1`,
`‖1_X f‖_{L²} ≤ multiScaleFourierConst * (log (1 / ω))^{-(m α / (α + m + 1 / 2))}`. -/
def multiScaleFourierConst (m : ℕ) (k A B c S_H : ℝ) : ℝ :=
  Real.sqrt (4 * Real.pi / 3) *
      ((Nat.factorial m : ℝ) * A * (2 : ℝ) ^ m +
        B * (1 + |k| + 2 * Real.pi) ^ (m - 1) * (2 * c) ^ m) + S_H

theorem norm_contrastL2_le_multiscale_log_of_fourier_bound {m : ℕ} (hm : 1 ≤ m)
    {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (f : LInfR3 X)
    {k A B c ω α S_H : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : 0 < c) (hα : 0 < α)
    (hSH : 0 ≤ S_H) (hω0 : 0 < ω) (hω1 : ω < 1) (hℓ1 : 1 ≤ Real.log (1 / ω))
    (hF : ∀ ζ ∈ Metric.closedBall (0 : R3)
        ((Real.log (1 / ω)) ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2))),
      ‖𝓕 (contrastExt X f) ζ‖ ≤
        A * Real.exp (c * (Real.log (1 / ω) / (2 * c))) * ω +
          B * (1 + |k| + 2 * Real.pi *
            (Real.log (1 / ω)) ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2))) ^ (m - 1) /
            (Real.log (1 / ω) / (2 * c)) ^ m)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X f) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X f) ζ‖ ^ 2 ≤ S_H ^ 2) :
    ‖(memLp_two_contrastExt hX hR hXsub f).toLp (contrastExt X f)‖ ≤
      multiScaleFourierConst m k A B c S_H *
        (Real.log (1 / ω)) ^ (-((m : ℝ) * α / (α + (m : ℝ) + 1 / 2))) := by
  set ℓ := Real.log (1 / ω)
  have hℓ : 0 < ℓ := by linarith
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hκ_nn : 0 ≤ (m : ℝ) / (α + (m : ℝ) + 1 / 2) := by positivity
  set ρ := ℓ ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hℓ _
  have hρ1 : 1 ≤ ρ := Real.one_le_rpow hℓ1 hκ_nn
  set K₀ := (Nat.factorial m : ℝ) * A * (2 : ℝ) ^ m +
    B * (1 + |k| + 2 * Real.pi) ^ (m - 1) * (2 * c) ^ m
  have hK₀_nn : 0 ≤ K₀ := by positivity
  set E := K₀ * ρ ^ (m - 1) * (ℓ ^ m)⁻¹
  have hE_nn : 0 ≤ E := by positivity
  have hF_bd : ∀ ζ ∈ Metric.closedBall (0 : R3) ρ, ‖𝓕 (contrastExt X f) ζ‖ ≤ E := by
    intro ζ hζ
    refine (hF ζ hζ).trans ?_
    have hexp : Real.exp (c * (ℓ / (2 * c))) * ω = Real.exp (-(ℓ / 2)) := by
      have hω_eq : ω = Real.exp (-ℓ) := by
        dsimp [ℓ]; rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
      rw [hω_eq, ← Real.exp_add]
      congr 1; field_simp [hc.ne']; ring
    have ht1 : A * Real.exp (c * (ℓ / (2 * c))) * ω ≤
        (Nat.factorial m : ℝ) * A * (2 : ℝ) ^ m * ρ ^ (m - 1) * (ℓ ^ m)⁻¹ := by
      rw [mul_assoc, hexp]
      have hbd := exp_neg_le_factorial_div_pow m (half_pos hℓ)
      have heq : (Nat.factorial m : ℝ) / (ℓ / 2) ^ m =
          (Nat.factorial m : ℝ) * (2 : ℝ) ^ m * (ℓ ^ m)⁻¹ := by
        rw [div_pow, div_div_eq_mul_div, div_eq_mul_inv]
      rw [heq] at hbd
      calc A * Real.exp (-(ℓ / 2))
          ≤ A * ((Nat.factorial m : ℝ) * (2 : ℝ) ^ m * (ℓ ^ m)⁻¹) :=
            mul_le_mul_of_nonneg_left hbd hA
        _ = (Nat.factorial m : ℝ) * A * (2 : ℝ) ^ m * (ℓ ^ m)⁻¹ := by ring
        _ ≤ (Nat.factorial m : ℝ) * A * (2 : ℝ) ^ m * (ℓ ^ m)⁻¹ * ρ ^ (m - 1) :=
            le_mul_of_one_le_right (by positivity) (one_le_pow₀ hρ1)
        _ = _ := by ring
    have ht2 : B * (1 + |k| + 2 * Real.pi * ρ) ^ (m - 1) / (ℓ / (2 * c)) ^ m ≤
        B * (1 + |k| + 2 * Real.pi) ^ (m - 1) * (2 * c) ^ m * ρ ^ (m - 1) * (ℓ ^ m)⁻¹ := by
      have hlin : 1 + |k| + 2 * Real.pi * ρ ≤ (1 + |k| + 2 * Real.pi) * ρ := by
        have hk0 : 0 ≤ |k| := abs_nonneg k
        nlinarith
      have hpow : (1 + |k| + 2 * Real.pi * ρ) ^ (m - 1) ≤
          (1 + |k| + 2 * Real.pi) ^ (m - 1) * ρ ^ (m - 1) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hlin _
      have heq : (ℓ / (2 * c)) ^ m = ℓ ^ m / (2 * c) ^ m := div_pow _ _ _
      rw [heq, div_div_eq_mul_div, div_eq_mul_inv]
      calc B * (1 + |k| + 2 * Real.pi * ρ) ^ (m - 1) * (2 * c) ^ m * (ℓ ^ m)⁻¹
          ≤ B * ((1 + |k| + 2 * Real.pi) ^ (m - 1) * ρ ^ (m - 1)) * (2 * c) ^ m * (ℓ ^ m)⁻¹ := by
            have := mul_le_mul_of_nonneg_left hpow hB
            have := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ (2 * c) ^ m)
            exact mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ (ℓ ^ m)⁻¹)
        _ = _ := by ring
    calc A * Real.exp (c * (ℓ / (2 * c))) * ω +
            B * (1 + |k| + 2 * Real.pi * ρ) ^ (m - 1) / (ℓ / (2 * c)) ^ m
        ≤ (Nat.factorial m : ℝ) * A * (2 : ℝ) ^ m * ρ ^ (m - 1) * (ℓ ^ m)⁻¹ +
            B * (1 + |k| + 2 * Real.pi) ^ (m - 1) * (2 * c) ^ m * ρ ^ (m - 1) * (ℓ ^ m)⁻¹ :=
          add_le_add ht1 ht2
      _ = E := by dsimp [E, K₀]; ring
  have hball := norm_contrastL2_le_of_fourier_ball hX hR hXsub f hα hSH hρ_pos hE_nn hF_bd
    hsob_int hsob_le
  refine hball.trans_eq ?_
  have hbal := multiScale_ball_balance_eq hm hα hℓ
  have htail := multiScale_tail_balance_eq m (α := α) (S_H := S_H) hℓ
  calc Real.sqrt (4 * Real.pi / 3) * E * ρ ^ ((3 : ℝ) / 2) + S_H / ρ ^ α
      = Real.sqrt (4 * Real.pi / 3) * K₀ * (ρ ^ ((3 : ℝ) / 2) * ρ ^ (m - 1) * (ℓ ^ m)⁻¹) +
          S_H / ρ ^ α := by dsimp [E]; ring
    _ = Real.sqrt (4 * Real.pi / 3) * K₀ * ℓ ^ (-((m : ℝ) * α / (α + (m : ℝ) + 1 / 2))) +
          S_H * ℓ ^ (-((m : ℝ) * α / (α + (m : ℝ) + 1 / 2))) := by rw [hbal, htail]
    _ = multiScaleFourierConst m k A B c S_H *
          ℓ ^ (-((m : ℝ) * α / (α + (m : ℝ) + 1 / 2))) := by
        dsimp [multiScaleFourierConst, K₀]; ring

/-- **Noisy bound on one `cgoProductPairing` (passive 3D):** extracts Steps A–B of
`NoisyPlaneWaveStability3D.norm_fourier_sub_le_of_noisy_farField` so it can be combined
linearly across dyadic scales `s_r = 2^r * s`. -/
theorem norm_cgoProductPairing_le_of_noisy_farField_passive {k : ℝ} (hk : 0 < k)
    {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η₁ η₂ : LInfR3 X)
    (hp₁ : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η₁ y).im)
    (hp₂ : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η₂ y).im) {δ : ℝ}
    (hdata : ∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
      ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
        farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ)
    {L : ℝ} (hRL : 2 * R < L) {Φ₁ Φ₂ : R3 → ℝ → ℝ → ℝ → ℝ}
    (hΦ₁ : NoisyDualRunge k hX hR hXsub η₁ (fun ξ s => cgoVec2 ξ k s)
      (fun ξ _ hs => admissible_cgoVec2 ξ k hs) (by linarith : 0 < L) Φ₁)
    (hΦ₂ : NoisyDualRunge k hX hR hXsub η₂ (fun ξ s => cgoVec1Neg ξ k s)
      (fun ξ _ hs => admissible_cgoVec1Neg ξ k hs) (by linarith : 0 < L) Φ₂)
    (ξ : R3) {s : ℝ} (hs : 0 < s) (hs₁ : L * k ^ 2 * ‖η₁‖ / (2 * Real.pi) < s)
    (hs₂ : L * k ^ 2 * ‖η₂‖ / (2 * Real.pi) < s) :
    ‖cgoProductPairing hX hR k η₁ η₂ (η₁ - η₂) ξ s hRL‖ ≤
      Φ₂ ξ s (Φ₁ ξ s (4 * Real.pi * δ / k ^ 2)
          (‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ *
            (eLpNorm ((η₁ - η₂ : LInfR3 X) : R3 → ℂ) 2
              ((volume : Measure R3).restrict X)).toReal))
        (‖η₁ - η₂‖ * (eLpNorm (cgoWaveR (cgoVec2 ξ k s) (cgoFrame ξ) L
          (cgoRemainderG (cgoVec2 ξ k s) (cgoFrame ξ) k hX η₁ (admissible_cgoVec2 ξ k hs)
            (by linarith : 0 < L))) 2 ((volume : Measure R3).restrict X)).toReal) := by
  have hL : 0 < L := by linarith
  have hunit₁ := PlaneWaveUniquenessPassive3D.isUnit_of_passive hk hX hR hXsub η₁ hp₁
  have hunit₂ := PlaneWaveUniquenessPassive3D.isUnit_of_passive hk hX hR hXsub η₂ hp₂
  obtain ⟨Λ₂, hΛ₂def⟩ : ∃ x : ℝ,
      x = ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ := ⟨_, rfl⟩
  have hΛ₂0 : 0 ≤ Λ₂ := by rw [hΛ₂def]; exact norm_nonneg _
  have hΛ₂ : ∀ ω : R3, ‖ω‖ = 1 →
      ‖totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) ω‖ ≤ Λ₂ := fun ω _ => by
    rw [hΛ₂def]; exact NoisyPlaneWaveStability3D.norm_totalField_le k hX hR hXsub _ ω
  obtain ⟨f, hfdef⟩ : ∃ f : LInfR3 X, f = η₁ - η₂ := ⟨_, rfl⟩
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have : IsFiniteMeasure ((volume : Measure R3).restrict X) := isFiniteMeasure_restrict.mpr hXfin
  have hfX : ∀ᵐ y ∂((volume : Measure R3).restrict X),
      (((lInfToSupportedL2 hX hR hXsub η₁) - (lInfToSupportedL2 hX hR hXsub η₂) :
        SupportedL2 X hX) : L2R 3) y = f y := by
    have h := PlaneWaveUniquenessPassive3D.ae_lInfToSupportedL2_eq hX hR hXsub f
    rw [hfdef, map_sub] at h
    rw [hfdef]
    exact h
  have hfbd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖f y‖ ≤ ‖f‖ :=
    RellichVolumePotential3DND.ae_norm_le_LInfR3_norm f
  have hfL2 : MemLp (f : R3 → ℂ) 2 ((volume : Measure R3).restrict X) :=
    (Lp.memLp f).mono_exponent le_top
  obtain ⟨r₁, hr₁⟩ : ∃ r : L2Torus3,
      r = cgoRemainderG (cgoVec2 ξ k s) (cgoFrame ξ) k hX η₁ (admissible_cgoVec2 ξ k hs) hL :=
    ⟨_, rfl⟩
  obtain ⟨r₂, hr₂⟩ : ∃ r : L2Torus3,
      r = cgoRemainderG (cgoVec1Neg ξ k s) (cgoFrame ξ) k hX η₂ (admissible_cgoVec1Neg ξ k hs) hL :=
    ⟨_, rfl⟩
  obtain ⟨w₁, hw₁⟩ : ∃ w : R3 → ℂ, w = cgoWaveR (cgoVec2 ξ k s) (cgoFrame ξ) L r₁ := ⟨_, rfl⟩
  obtain ⟨w₂, hw₂⟩ : ∃ w : R3 → ℂ, w = cgoWaveR (cgoVec1Neg ξ k s) (cgoFrame ξ) L r₂ := ⟨_, rfl⟩
  have hw₁L2 : MemLp w₁ 2 ((volume : Measure R3).restrict X) := by
    rw [hw₁]; exact memLp_cgoWaveR hX hXsub _ hL hRL r₁
  obtain ⟨ε₀, hε₀⟩ : ∃ e : ℝ, e = 4 * Real.pi * δ / k ^ 2 := ⟨_, rfl⟩
  obtain ⟨G₀, hG₀⟩ : ∃ G : ℝ,
      G = Λ₂ * (eLpNorm (f : R3 → ℂ) 2 ((volume : Measure R3).restrict X)).toReal := ⟨_, rfl⟩
  have hA : ∀ ω : R3, ‖ω‖ = 1 →
      ‖∫ y in X, totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) ω y * f y * w₁ y‖ ≤
        Φ₁ ξ s ε₀ G₀ := fun ω hω => by
    rw [hw₁, hr₁, hε₀, hG₀]
    exact norm_integral_mul_cgoWaveR_le hΦ₁ ξ s hs hs₁ hfL2
      (Lp.aestronglyMeasurable (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) ω))
      hΛ₂0
      ((RellichVolumePotential3DND.ae_norm_le_LInfR3_norm _).mono fun y hy => hy.trans (hΛ₂ ω hω))
      fun θ hθ => by
        refine le_of_eq_of_le ?_
          (norm_integral_totalField_pairing_le hk.ne' hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)
            (lInfToSupportedL2 hX hR hXsub η₂) hunit₁ hunit₂ hdata θ ω hθ hω)
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [hfX] with y h2
        rw [h2]; ring
  have hfw : ‖∫ y in X, f y * w₁ y * w₂ y‖ ≤
      Φ₂ ξ s (Φ₁ ξ s ε₀ G₀) (‖f‖ * (eLpNorm w₁ 2 ((volume : Measure R3).restrict X)).toReal) := by
    rw [hw₂, hr₂]
    exact norm_integral_mul_cgoWaveR_le hΦ₂ ξ s hs hs₂ hw₁L2 (Lp.aestronglyMeasurable f)
      (norm_nonneg _) hfbd fun ω hω => by
        refine le_of_eq_of_le ?_ (hA ω hω)
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only; ring
  subst hw₁ hw₂ hr₁ hr₂ hε₀ hG₀ hΛ₂def hfdef
  rw [cgoProductPairing_eq_integral hX hR hXsub k η₁ η₂ (η₁ - η₂) ξ hs hRL]
  refine le_of_eq_of_le ?_ hfw
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only; ring

/-- **Multi-scale noisy Fourier error bound (3D, passive smooth class):**
combines `norm_cgoProductPairing_le_of_noisy_farField_passive` at the `m` dyadic scales
`s_r = 2^r * s` with `AH18`'s `norm_richardsonCgoPairing_sub_fourier_le` and
`NoisyDualRungeRate3D.composed_noisyDualRungeModulus_le`. -/
theorem norm_fourier_sub_le_multiscale_noisy_farField_passive {m : ℕ} (hm : 1 ≤ m)
    {X : Set R3} {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {L M : ℝ} (hRL : 2 * R < L)
    {η₁ η₂ : LInfR3 X} (hη₁ : η₁ ∈ smoothClass X (2 * m + 4) M)
    (hη₂ : η₂ ∈ smoothClass X (2 * m + 4) M) {δ : ℝ}
    (hdata : ∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
      ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
        farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ)
    {Cs Λ F₂ K₁ K₂ : ℝ}
    (hCS₁ : sourceMassConst k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) ≤ Cs)
    (hCS₂ : sourceMassConst k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) ≤ Cs)
    (hΛ : ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ ≤ Λ)
    (hF₂ : (eLpNorm ((η₁ - η₂ : LInfR3 X) : R3 → ℂ) 2
      ((volume : Measure R3).restrict X)).toReal ≤ F₂)
    (hK₁ : k / Real.pi ≤ K₁) (hK₂ : k / Real.pi ≤ K₂)
    (ξ : R3) {s : ℝ} (hs : max (2 * (1 + |k| + ‖ξ‖)) (L * k ^ 2 * M / Real.pi + 1) ≤ s) :
    ‖𝓕 (contrastExt X (η₁ - η₂)) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
      ((2 : ℝ) ^ m - 1) *
        Real.exp ((2 : ℝ) ^ (m - 1) * (3 * (R + 2 * ((L - 2 * R) / 8))) * s) *
        (Real.exp (3 * (R + 2 * ((L - 2 * R) / 8)) * (‖ξ‖ / 2)) *
          composedModulus k R ((L - 2 * R) / 8) (shellM₁ hR (shellGap_pos hRL))
            (shellM₂ hR (shellGap_pos hRL)) (shellWaveConst R L) (Cs * (Λ * F₂))
            (Cs * (2 * M * boxWaveConst X L)) |4 * Real.pi * δ / k ^ 2| K₁ K₂) +
      ((2 : ℝ) ^ m - 1) * L ^ 3 * (2 * M) * richardsonProdConst m L k M *
        (1 + |k| + ‖ξ‖) ^ (m - 1) / s ^ m := by
  have hL : 0 < L := by linarith
  have hM : 0 ≤ M := by
    obtain ⟨g, _, _, hb, _⟩ := hη₁
    exact (norm_nonneg _).trans (hb 0 (Nat.zero_le _) 0)
  have hpass₁ := smoothClass_subset_passiveBall hXsub (2 * m + 4) hM hη₁
  have hpass₂ := smoothClass_subset_passiveBall hXsub (2 * m + 4) hM hη₂
  have hp₁ := hpass₁.1
  have hp₂ := hpass₂.1
  have hM₁ : ‖η₁‖ ≤ M := hpass₁.2
  have hM₂ : ‖η₂‖ ≤ M := hpass₂.2
  have hd := shellGap_pos hRL
  have hm₁ : 0 ≤ shellM₁ hR hd := (norm_nonneg _).trans (norm_fderiv_shellCutoff_le hR hd 0)
  have hm₂ : 0 ≤ shellM₂ hR hd := (norm_nonneg _).trans (norm_laplacian_shellCutoff_le hR hd 0)
  have hCS₁0 := sourceMassConst_nonneg k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)
  have hCS₂0 := sourceMassConst_nonneg k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)
  have hF0 : 0 ≤ (eLpNorm ((η₁ - η₂ : LInfR3 X) : R3 → ℂ) 2
      ((volume : Measure R3).restrict X)).toReal := ENNReal.toReal_nonneg
  have hVX := boxWaveConst_nonneg X L
  have hfM : ‖η₁ - η₂‖ ≤ 2 * M := (norm_sub_le η₁ η₂).trans (by linarith)
  have hΦ₁ := noisyDualRunge hk hR hXsub η₁
    (PlaneWaveUniquenessPassive3D.isUnit_of_passive hk hX hR hXsub η₁ hp₁)
    (fun ξ s => cgoVec2 ξ k s) (fun ξ s => cdot_cgoVec2_self ξ k s)
    (fun ξ _ hs => admissible_cgoVec2 ξ k hs) hL hRL
  have hΦ₂ := noisyDualRunge hk hR hXsub η₂
    (PlaneWaveUniquenessPassive3D.isUnit_of_passive hk hX hR hXsub η₂ hp₂)
    (fun ξ s => cgoVec1Neg ξ k s) (fun ξ s => cdot_cgoVec1Neg_self ξ k s)
    (fun ξ _ hs => admissible_cgoVec1Neg ξ k hs) hL hRL
  have hsM1 : L * k ^ 2 * M / Real.pi + 1 ≤ s :=
    (le_max_right (2 * (1 + |k| + ‖ξ‖)) (L * k ^ 2 * M / Real.pi + 1)).trans hs
  have hsM : L * k ^ 2 * M / Real.pi ≤ s := by linarith
  have hs_pos : 0 < s := by
    have h1 : 0 ≤ L * k ^ 2 * M / Real.pi :=
      div_nonneg (mul_nonneg (mul_nonneg hL.le (sq_nonneg k)) hM) Real.pi_pos.le
    linarith
  obtain ⟨Ω, hΩdef⟩ : ∃ x : ℝ,
      x = composedModulus k R ((L - 2 * R) / 8) (shellM₁ hR hd) (shellM₂ hR hd)
        (shellWaveConst R L) (Cs * (Λ * F₂)) (Cs * (2 * M * boxWaveConst X L))
        |4 * Real.pi * δ / k ^ 2| K₁ K₂ := ⟨_, rfl⟩
  have hCs0 : 0 ≤ Cs := hCS₁0.trans hCS₁
  have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans hΛ
  have hF₂0 : 0 ≤ F₂ := hF0.trans hF₂
  have hΩ_nn : 0 ≤ Ω := by
    rw [hΩdef]
    exact composedModulus_nonneg hk hR.le _ hm₁ hm₂ (shellWaveConst_nonneg R L)
      (mul_nonneg hCs0 (mul_nonneg hΛ0 hF₂0))
      (mul_nonneg hCs0 (mul_nonneg (mul_nonneg two_pos.le hM) hVX))
      (abs_nonneg _) K₁ K₂
  obtain ⟨c₀, hc₀def⟩ : ∃ x : ℝ, x = 3 * (R + 2 * ((L - 2 * R) / 8)) := ⟨_, rfl⟩
  have hc₀_nn : 0 ≤ c₀ := by rw [hc₀def]; linarith [hR, hd]
  obtain ⟨Bval, hBvaldef⟩ : ∃ x : ℝ,
      x = Real.exp ((2 : ℝ) ^ (m - 1) * c₀ * s) * (Real.exp (c₀ * (‖ξ‖ / 2)) * Ω) := ⟨_, rfl⟩
  have hBval_nn : 0 ≤ Bval := by
    rw [hBvaldef]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le hΩ_nn)
  have hpair_bd : ∀ r : Fin m,
      ‖cgoProductPairing hX hR k η₁ η₂ (η₁ - η₂) ξ ((2 : ℝ) ^ (r : ℕ) * s) hRL‖ ≤ Bval := by
    intro r
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (r : ℕ) := one_le_pow₀ (by norm_num)
    have hpow_le : (2 : ℝ) ^ (r : ℕ) ≤ (2 : ℝ) ^ (m - 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_sub_one_of_lt r.isLt)
    have hsr_ge : s ≤ (2 : ℝ) ^ (r : ℕ) * s := le_mul_of_one_le_left hs_pos.le hpow_ge1
    have hsr_le : (2 : ℝ) ^ (r : ℕ) * s ≤ (2 : ℝ) ^ (m - 1) * s :=
      mul_le_mul_of_nonneg_right hpow_le hs_pos.le
    have hsr_pos : 0 < (2 : ℝ) ^ (r : ℕ) * s := lt_of_lt_of_le hs_pos hsr_ge
    have hsrM : L * k ^ 2 * M / Real.pi ≤ (2 : ℝ) ^ (r : ℕ) * s := hsM.trans hsr_ge
    have hthr : ∀ ν : ℝ, ν ≤ M → L * k ^ 2 * ν / (2 * Real.pi) < (2 : ℝ) ^ (r : ℕ) * s := by
      intro ν hν
      have hLk2 : 0 ≤ L * k ^ 2 := mul_nonneg hL.le (sq_nonneg k)
      have h2pi : 0 ≤ 2 * Real.pi := mul_nonneg two_pos.le Real.pi_pos.le
      have h1 : L * k ^ 2 * ν / (2 * Real.pi) ≤ L * k ^ 2 * M / (2 * Real.pi) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hν hLk2) h2pi
      have h2 : L * k ^ 2 * M / (2 * Real.pi) = (L * k ^ 2 * M / Real.pi) / 2 := by
        rw [div_div, mul_comm Real.pi 2]
      have h4 : 0 ≤ L * k ^ 2 * M / Real.pi := div_nonneg (mul_nonneg hLk2 hM) Real.pi_pos.le
      linarith
    have hc₁ : sourceMassConst k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) *
        |‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ *
          (eLpNorm ((η₁ - η₂ : LInfR3 X) : R3 → ℂ) 2
            ((volume : Measure R3).restrict X)).toReal| ≤ Cs * (Λ * F₂) := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul hCS₁ (mul_le_mul hΛ hF₂ hF0 ((norm_nonneg _).trans hΛ)) (by positivity)
        (hCS₁0.trans hCS₁)
    have hc₂ : sourceMassConst k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) *
        (‖η₁ - η₂‖ * boxWaveConst X L) ≤ Cs * (2 * M * boxWaveConst X L) :=
      mul_le_mul hCS₂ (mul_le_mul_of_nonneg_right hfM hVX) (by positivity) (hCS₂0.trans hCS₂)
    refine (norm_cgoProductPairing_le_of_noisy_farField_passive hk hX hR hXsub η₁ η₂ hp₁ hp₂
      hdata hRL hΦ₁ hΦ₂ ξ hsr_pos (hthr _ hM₁) (hthr _ hM₂)).trans ?_
    refine (composed_noisyDualRungeModulus_le hk hR hXsub η₁ η₂ hM₁ hM₂ hL hRL _ _ ξ hsr_pos hsrM
      hK₁ hK₂).trans ?_
    rw [hBvaldef, ← hc₀def, hΩdef]
    have hmono := composedModulus_mono hk hR.le ((L - 2 * R) / 8) hm₁ hm₂
      (shellWaveConst_nonneg R L)
      (mul_nonneg (sourceMassConst_nonneg k hX hR hXsub _) (abs_nonneg _)) hc₁
      (mul_nonneg (sourceMassConst_nonneg k hX hR hXsub _) (mul_nonneg (norm_nonneg _) hVX)) hc₂
      (abs_nonneg _) (le_refl |4 * Real.pi * δ / k ^ 2|) hK₁ hK₂
    have hexp_le : Real.exp (c₀ * ((2 : ℝ) ^ (r : ℕ) * s)) ≤
        Real.exp ((2 : ℝ) ^ (m - 1) * c₀ * s) := by
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hsr_le hc₀_nn
      linarith
    exact mul_le_mul hexp_le
      (mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le)
      (mul_nonneg (Real.exp_pos _).le (composedModulus_nonneg hk hR.le _ hm₁ hm₂
        (shellWaveConst_nonneg R L)
        (mul_nonneg (sourceMassConst_nonneg k hX hR hXsub _) (abs_nonneg _))
        (mul_nonneg (sourceMassConst_nonneg k hX hR hXsub _) (mul_nonneg (norm_nonneg _) hVX))
        (abs_nonneg _) K₁ K₂))
      (Real.exp_pos _).le
  have hrich_bd : ‖richardsonCgoPairing m hX hR k η₁ η₂ (η₁ - η₂) ξ s hRL‖ ≤
      ((2 : ℝ) ^ m - 1) * Bval := by
    unfold richardsonCgoPairing
    calc ‖∑ r : Fin m, (richardsonWeight m r : ℂ) *
            cgoProductPairing hX hR k η₁ η₂ (η₁ - η₂) ξ ((2 : ℝ) ^ (r : ℕ) * s) hRL‖
        ≤ ∑ r : Fin m, ‖(richardsonWeight m r : ℂ) *
            cgoProductPairing hX hR k η₁ η₂ (η₁ - η₂) ξ ((2 : ℝ) ^ (r : ℕ) * s) hRL‖ :=
          norm_sum_le _ _
      _ ≤ ∑ r : Fin m, |richardsonWeight m r| * Bval :=
          Finset.sum_le_sum fun r _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hpair_bd r) (abs_nonneg _)
      _ = (∑ r : Fin m, |richardsonWeight m r|) * Bval := (Finset.sum_mul _ _ _).symm
      _ ≤ ((2 : ℝ) ^ m - 1) * Bval :=
          mul_le_mul_of_nonneg_right (sum_abs_richardsonWeight_le m) hBval_nn
  have hrem := norm_richardsonCgoPairing_sub_fourier_le hm hX hR hXsub hRL k hη₁ hη₂ (η₁ - η₂) ξ hs
  have hrem_M : ((2 : ℝ) ^ m - 1) * L ^ 3 * ‖η₁ - η₂‖ * richardsonProdConst m L k M *
        (1 + |k| + ‖ξ‖) ^ (m - 1) / s ^ m ≤
      ((2 : ℝ) ^ m - 1) * L ^ 3 * (2 * M) * richardsonProdConst m L k M *
        (1 + |k| + ‖ξ‖) ^ (m - 1) / s ^ m := by
    have hw_nn : 0 ≤ (2 : ℝ) ^ m - 1 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      linarith
    have hrc := richardsonProdConst_nonneg m hL k hM
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ hrc
    exact mul_le_mul_of_nonneg_left hfM (by positivity)
  have htri : ‖𝓕 (contrastExt X (η₁ - η₂)) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
      ‖richardsonCgoPairing m hX hR k η₁ η₂ (η₁ - η₂) ξ s hRL‖ +
      ‖richardsonCgoPairing m hX hR k η₁ η₂ (η₁ - η₂) ξ s hRL -
        𝓕 (contrastExt X (η₁ - η₂)) ((2 * Real.pi)⁻¹ • ξ)‖ := by
    rw [norm_sub_rev]
    exact norm_le_insert' _ _
  calc ‖𝓕 (contrastExt X (η₁ - η₂)) ((2 * Real.pi)⁻¹ • ξ)‖
      ≤ ((2 : ℝ) ^ m - 1) * Bval +
          ((2 : ℝ) ^ m - 1) * L ^ 3 * (2 * M) * richardsonProdConst m L k M *
            (1 + |k| + ‖ξ‖) ^ (m - 1) / s ^ m :=
        htri.trans (add_le_add hrich_bd (hrem.trans hrem_M))
    _ = _ := by rw [hBvaldef, hc₀def, hΩdef]; ring

/-- Explicit closed-form multi-scale rate constant matching `multiScaleRateExponent m α γ`. -/
def multiScaleRateConst (m : ℕ) (k R L M S_H α γ : ℝ) : ℝ :=
  multiScaleFourierConst m k
    ((2 : ℝ) ^ m - 1)
    (((2 : ℝ) ^ m - 1) * L ^ 3 * (2 * M) * richardsonProdConst m L k M)
    ((2 : ℝ) ^ (m - 1) * (3 * (R + 2 * ((L - 2 * R) / 8))))
    S_H *
    (cutDecay k R L γ / 2) ^
      (-((m : ℝ) * α / (α + (m : ℝ) + 1 / 2) * (1 + 1 / (1 + γ))))

/-- Eventual scale and threshold conditions for the multi-scale rate optimization. -/
theorem eventually_multiScale_rate_conditions {m : ℕ} (hm : 1 ≤ m)
    {b γ μ c D₁ D₂ s₀ α k : ℝ}
    (hb : 0 < b) (hγ : 0 < γ) (hμ : 0 < μ) (hα : 0 < α) (hc : 0 < c) :
    ∀ᶠ ℓ in atTop,
      0 < ℓ ∧
      0 < ℓ ^ (1 / (1 + γ)) ∧
      5 ≤ ℓ ^ (1 / (1 + γ)) / μ ∧
      D₁ ≤ Real.exp (b / 2 * ℓ ^ (1 / (1 + γ))) ∧
      0 < (b / 2 * ℓ ^ (1 / (1 + γ))) ^ (1 / (1 + γ)) ∧
      5 ≤ (b / 2 * ℓ ^ (1 / (1 + γ))) ^ (1 / (1 + γ)) / μ ∧
      1 ≤ levelT b (1 / (1 + γ)) ℓ ∧
      s₀ ≤ levelT b (1 / (1 + γ)) ℓ / (2 * c) ∧
      2 * (1 + |k| + 2 * Real.pi *
        (levelT b (1 / (1 + γ)) ℓ) ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2))) ≤
          levelT b (1 / (1 + γ)) ℓ / (2 * c) ∧
      D₂ * Real.exp (3 * (c / (2 : ℝ) ^ (m - 1) / 3) *
        (Real.pi * (levelT b (1 / (1 + γ)) ℓ) ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2)))) ≤
          Real.exp (levelT b (1 / (1 + γ)) ℓ) := by
  set κ := (m : ℝ) / (α + (m : ℝ) + 1 / 2)
  have hκ_lt : κ < 1 := by
    dsimp [κ]; rw [div_lt_one (by positivity)]; linarith
  have hβ : 0 < 1 / (1 + γ) := by positivity
  have hb2 : 0 < b / 2 := by positivity
  have hT : Tendsto (fun ℓ : ℝ => levelT b (1 / (1 + γ)) ℓ) atTop atTop :=
    ((tendsto_rpow_atTop hβ).comp ((tendsto_rpow_atTop hβ).const_mul_atTop hb2)).const_mul_atTop hb2
  have hlin_T : ∀ᶠ T in atTop,
      2 * (1 + |k| + 2 * Real.pi * T ^ κ) ≤ T / (2 * c) := by
    have h0 : Tendsto (fun T : ℝ => T ^ (-(1 - κ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith)
    have h1 : Tendsto (fun T : ℝ => 4 * Real.pi * T ^ (-(1 - κ))) atTop (𝓝 0) := by
      simpa using h0.const_mul (4 * Real.pi)
    filter_upwards [h1.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / (4 * c) by positivity)),
      eventually_gt_atTop 0, eventually_ge_atTop (8 * c * (1 + |k|))] with T hT1 hT0 hT2
    have hmul : 4 * Real.pi * T ^ κ ≤ T / (4 * c) := by
      have hpow : T ^ κ = T * T ^ (-(1 - κ)) := by
        calc T ^ κ = T ^ (1 + -(1 - κ)) := by ring_nf
          _ = T ^ (1 : ℝ) * T ^ (-(1 - κ)) := Real.rpow_add hT0 _ _
          _ = T * T ^ (-(1 - κ)) := by rw [Real.rpow_one]
      rw [hpow]
      calc 4 * Real.pi * (T * T ^ (-(1 - κ)))
          = T * (4 * Real.pi * T ^ (-(1 - κ))) := by ring
        _ ≤ T * (1 / (4 * c)) := mul_le_mul_of_nonneg_left hT1 hT0.le
        _ = T / (4 * c) := by ring
    have hconst : 2 * (1 + |k|) ≤ T / (4 * c) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hhalf : T / (4 * c) + T / (4 * c) = T / (2 * c) := by ring
    linarith
  have hbase := eventually_rate_conditions (μ := μ) (c := 3 * (c / (2 : ℝ) ^ (m - 1) / 3))
    (D₁ := D₁) (D₂ := D₂) (s₀ := 2 * c * s₀) hb hγ hμ hκ_lt
  filter_upwards [hbase, hT.eventually hlin_T] with ℓ hbℓ hlinℓ
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hbℓ
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, hlinℓ, h9⟩
  rw [le_div_iff₀ (by positivity)]; linarith

private theorem exp_mul_le_omega {c₀ ξn ρ D₂ T b t₂ ω : ℝ}
    (hc₀ : 0 ≤ c₀) (hξ : ξn ≤ 2 * Real.pi * ρ)
    {Ω : ℝ} (hΩ0 : 0 ≤ Ω) (hΩ : Ω ≤ D₂ * Real.exp (-(b * t₂)))
    (hb2T : b * t₂ = 2 * T) (hTexp : D₂ * Real.exp (c₀ * (Real.pi * ρ)) ≤ Real.exp T)
    (hω : ω = Real.exp (-T)) :
    Real.exp (c₀ * (ξn / 2)) * Ω ≤ ω := by
  have h1 : c₀ * (ξn / 2) ≤ c₀ * (Real.pi * ρ) :=
    mul_le_mul_of_nonneg_left (by linarith) hc₀
  calc Real.exp (c₀ * (ξn / 2)) * Ω
      ≤ Real.exp (c₀ * (Real.pi * ρ)) * (D₂ * Real.exp (-(b * t₂))) :=
        mul_le_mul (Real.exp_le_exp.mpr h1) hΩ hΩ0 (Real.exp_pos _).le
    _ = (D₂ * Real.exp (c₀ * (Real.pi * ρ))) * Real.exp (-(2 * T)) := by
        rw [hb2T]; ring
    _ ≤ Real.exp T * Real.exp (-(2 * T)) :=
        mul_le_mul_of_nonneg_right hTexp (Real.exp_pos _).le
    _ = ω := by rw [hω, ← Real.exp_add]; congr 1; ring

private theorem norm_sub_le_multiscale_log_fixedCuts {m : ℕ} (hm : 1 ≤ m)
    {X : Set R3} {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {L M Λ α S_H : ℝ} (hRL : 2 * R < L)
    (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) (hα : 0 < α) (hSH : 0 ≤ S_H)
    (η₁ η₂ : LInfR3 X)
    (hη₁ : η₁ ∈ smoothClass X (2 * m + 4) M)
    (hη₂ : η₂ ∈ smoothClass X (2 * m + 4) M)
    (hΛ₁ : ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)‖ ≤ Λ)
    (hΛ₂ : ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ ≤ Λ)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2)
      volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2)
    {δ K₁ K₂ ω T : ℝ}
    (hdata : ∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
      ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
        farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ)
    (hK₁ : k / Real.pi ≤ K₁) (hK₂ : k / Real.pi ≤ K₂)
    (hω0 : 0 < ω) (hω1 : ω < 1) (hlogω : Real.log (1 / ω) = T) (hT1 : 1 ≤ T)
    (hTs₀ : L * k ^ 2 * M / Real.pi + 1 ≤
      T / (2 * ((2 : ℝ) ^ (m - 1) * (3 * (R + 2 * ((L - 2 * R) / 8))))))
    (hTlin : 2 * (1 + |k| + 2 * Real.pi * T ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2))) ≤
      T / (2 * ((2 : ℝ) ^ (m - 1) * (3 * (R + 2 * ((L - 2 * R) / 8))))))
    (hΩ_bd : Real.exp (3 * (R + 2 * ((L - 2 * R) / 8)) *
        (Real.pi * T ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2)))) *
      composedModulus k R ((L - 2 * R) / 8) (shellM₁ hR (shellGap_pos hRL))
        (shellM₂ hR (shellGap_pos hRL)) (shellWaveConst R L)
        (classSourceMass k hX hR hXsub M Λ * (Λ * ((volume X).toReal ^ (1 / 2 : ℝ) * (2 * M))))
        (classSourceMass k hX hR hXsub M Λ * (2 * M * boxWaveConst X L))
        |4 * Real.pi * δ / k ^ 2| K₁ K₂ ≤ ω) :
    ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
      multiScaleFourierConst m k ((2 : ℝ) ^ m - 1)
        (((2 : ℝ) ^ m - 1) * L ^ 3 * (2 * M) * richardsonProdConst m L k M)
        ((2 : ℝ) ^ (m - 1) * (3 * (R + 2 * ((L - 2 * R) / 8)))) S_H *
      T ^ (-((m : ℝ) * α / (α + (m : ℝ) + 1 / 2))) := by
  have hL : 0 < L := by linarith
  have hd := shellGap_pos hRL
  have hc₀_nn : 0 ≤ 3 * (R + 2 * ((L - 2 * R) / 8)) := by linarith [hR, hd]
  have hcm_pos : 0 < (2 : ℝ) ^ (m - 1) * (3 * (R + 2 * ((L - 2 * R) / 8))) :=
    mul_pos (pow_pos two_pos _) (by linarith [hR, hd])
  have hAm_nn : 0 ≤ (2 : ℝ) ^ m - 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    linarith
  have hBm_nn : 0 ≤ ((2 : ℝ) ^ m - 1) * L ^ 3 * (2 * M) * richardsonProdConst m L k M :=
    mul_nonneg (mul_nonneg (mul_nonneg hAm_nn (pow_nonneg hL.le 3))
      (mul_nonneg two_pos.le hM)) (richardsonProdConst_nonneg m hL k hM)
  have hpass₁ := smoothClass_subset_passiveBall hXsub (2 * m + 4) hM hη₁
  have hpass₂ := smoothClass_subset_passiveBall hXsub (2 * m + 4) hM hη₂
  have hmain := norm_contrastL2_le_multiscale_log_of_fourier_bound hm hX hR hXsub (η₁ - η₂)
    (k := k) hAm_nn hBm_nn hcm_pos hα hSH hω0 hω1 (by rwa [hlogω]) ?_ hsob_int hsob_le
  · rwa [hlogω] at hmain
  · intro ζ hζ
    rw [hlogω] at hζ ⊢
    have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    have hζ_norm : ‖ζ‖ ≤ T ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2)) := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hζ
    have hξ_norm : ‖(2 * Real.pi) • ζ‖ ≤
        2 * Real.pi * T ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2)) := by
      rw [norm_smul, Real.norm_of_nonneg h2pi_pos.le]
      exact mul_le_mul_of_nonneg_left hζ_norm h2pi_pos.le
    have hs_ge : max (2 * (1 + |k| + ‖(2 * Real.pi) • ζ‖)) (L * k ^ 2 * M / Real.pi + 1) ≤
        T / (2 * ((2 : ℝ) ^ (m - 1) * (3 * (R + 2 * ((L - 2 * R) / 8))))) :=
      max_le (le_trans (by linarith) hTlin) hTs₀
    have hfour := norm_fourier_sub_le_multiscale_noisy_farField_passive hm hk hX hR hXsub hRL
      hη₁ hη₂ hdata
      (sourceMassConst_le_classSourceMass k hX hR hXsub η₁ hpass₁.2 hΛ₁)
      (sourceMassConst_le_classSourceMass k hX hR hXsub η₂ hpass₂.2 hΛ₂)
      hΛ₂ (toReal_eLpNorm_sub_le hXsub η₁ η₂ hpass₁.2 hpass₂.2)
      hK₁ hK₂ ((2 * Real.pi) • ζ) hs_ge
    rw [smul_smul, inv_mul_cancel₀ h2pi_pos.ne', one_smul] at hfour
    refine hfour.trans (add_le_add ?_ ?_)
    · have hm₁ : 0 ≤ shellM₁ hR hd := (norm_nonneg _).trans (norm_fderiv_shellCutoff_le hR hd 0)
      have hm₂ : 0 ≤ shellM₂ hR hd := (norm_nonneg _).trans (norm_laplacian_shellCutoff_le hR hd 0)
      have hCs := classSourceMass_nonneg k hX hR hXsub hM hΛ
      have hF : 0 ≤ (volume X).toReal ^ (1 / 2 : ℝ) * (2 * M) :=
        mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (mul_nonneg two_pos.le hM)
      have h2MV : 0 ≤ 2 * M * boxWaveConst X L :=
        mul_nonneg (mul_nonneg two_pos.le hM) (boxWaveConst_nonneg X L)
      have hΩ_nn := composedModulus_nonneg hk hR.le ((L - 2 * R) / 8) hm₁ hm₂
        (shellWaveConst_nonneg R L) (mul_nonneg hCs (mul_nonneg hΛ hF))
        (mul_nonneg hCs h2MV) (abs_nonneg (4 * Real.pi * δ / k ^ 2)) K₁ K₂
      have hexp_le : Real.exp (3 * (R + 2 * ((L - 2 * R) / 8)) * (‖(2 * Real.pi) • ζ‖ / 2)) ≤
          Real.exp (3 * (R + 2 * ((L - 2 * R) / 8)) *
            (Real.pi * T ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2)))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hc₀_nn)
      have hstep : Real.exp (3 * (R + 2 * ((L - 2 * R) / 8)) * (‖(2 * Real.pi) • ζ‖ / 2)) *
            composedModulus k R ((L - 2 * R) / 8) (shellM₁ hR hd) (shellM₂ hR hd)
              (shellWaveConst R L)
              (classSourceMass k hX hR hXsub M Λ *
                (Λ * ((volume X).toReal ^ (1 / 2 : ℝ) * (2 * M))))
              (classSourceMass k hX hR hXsub M Λ * (2 * M * boxWaveConst X L))
              |4 * Real.pi * δ / k ^ 2| K₁ K₂ ≤ ω :=
        (mul_le_mul_of_nonneg_right hexp_le hΩ_nn).trans hΩ_bd
      exact mul_le_mul_of_nonneg_left hstep (mul_nonneg hAm_nn (Real.exp_pos _).le)
    · have hbase_nn : 0 ≤ 1 + |k| + ‖(2 * Real.pi) • ζ‖ := by
        linarith [abs_nonneg k, norm_nonneg ((2 * Real.pi) • ζ)]
      have hden_nn :
          0 ≤ (T / (2 * ((2 : ℝ) ^ (m - 1) * (3 * (R + 2 * ((L - 2 * R) / 8)))))) ^ m :=
        pow_nonneg (div_nonneg (by linarith) (by linarith)) m
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase_nn (by linarith) _) hBm_nn) hden_nn

/-- **Multi-scale noisy plane-wave stability with explicit rate exceeding `1` (3D, smooth class):**
on `η₁, η₂ ∈ smoothClass X (2 * m + 4) M` with resolvent bound `Λ` and `H^α` bound `S_H`,
for every `γ > 0` there is `δ₀ > 0` such that plane-wave far fields within `0 < δ < δ₀` yield
`‖1_X (η₁ - η₂)‖_{L²} ≤ multiScaleRateConst * (log (k²/(4πδ)))^{-multiScaleRateExponent m α γ}`. -/
theorem norm_sub_le_multiscale_rate_of_noisy_farField {m : ℕ} (hm : 1 ≤ m)
    {X : Set R3} {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {L M Λ α S_H γ : ℝ} (hRL : 2 * R < L)
    (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) (hα : 0 < α) (hSH : 0 ≤ S_H) (hγ : 0 < γ) :
    ∃ δ₀ > 0, ∀ η₁ η₂ : LInfR3 X,
      η₁ ∈ smoothClass X (2 * m + 4) M →
      η₂ ∈ smoothClass X (2 * m + 4) M →
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)‖ ≤ Λ →
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ ≤ Λ →
      Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume →
      ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2 →
      ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      (∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
        ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
          farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) →
      ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
        multiScaleRateConst m k R L M S_H α γ *
          Real.log (k ^ 2 / (4 * Real.pi * δ)) ^ (-multiScaleRateExponent m α γ) := by
  have hd := shellGap_pos hRL
  obtain ⟨hμ, hμγ⟩ := cutScale_spec hk hR.le hd.le hγ
  have hb := cutDecay_pos hk hR.le hRL hγ
  have hm₁ : 0 ≤ shellM₁ hR hd := (norm_nonneg _).trans (norm_fderiv_shellCutoff_le hR hd 0)
  have hm₂ : 0 ≤ shellM₂ hR hd := (norm_nonneg _).trans (norm_laplacian_shellCutoff_le hR hd 0)
  have hCs := classSourceMass_nonneg k hX hR hXsub hM hΛ
  have hF : 0 ≤ (volume X).toReal ^ (1 / 2 : ℝ) * (2 * M) :=
    mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (mul_nonneg two_pos.le hM)
  have h2MV : 0 ≤ 2 * M * boxWaveConst X L :=
    mul_nonneg (mul_nonneg two_pos.le hM) (boxWaveConst_nonneg X L)
  have hc₀_nn : 0 ≤ 3 * (R + 2 * ((L - 2 * R) / 8)) := by linarith [hR, hd]
  have hcm_pos : 0 < (2 : ℝ) ^ (m - 1) * (3 * (R + 2 * ((L - 2 * R) / 8))) :=
    mul_pos (pow_pos two_pos _) (by linarith [hR, hd])
  obtain ⟨δ₀, hδ₀, hδ⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1
    ((tendsto_log_dataLevel hk).eventually (eventually_multiScale_rate_conditions hm
      (μ := cutScale k R ((L - 2 * R) / 8) γ)
      (c := (2 : ℝ) ^ (m - 1) * (3 * (R + 2 * ((L - 2 * R) / 8))))
      (D₁ := stepConst k ((L - 2 * R) / 8) (shellM₁ hR hd) (shellM₂ hR hd) (shellWaveConst R L)
        (classSourceMass k hX hR hXsub M Λ * (Λ * ((volume X).toReal ^ (1 / 2 : ℝ) * (2 * M)))))
      (D₂ := stepConst k ((L - 2 * R) / 8) (shellM₁ hR hd) (shellM₂ hR hd) (shellWaveConst R L)
        (classSourceMass k hX hR hXsub M Λ * (2 * M * boxWaveConst X L)))
      (s₀ := L * k ^ 2 * M / Real.pi + 1) (α := α) (k := k) hb hγ hμ hα hcm_pos))
  refine ⟨δ₀, hδ₀, ?_⟩
  intro η₁ η₂ hη₁ hη₂ hΛ₁ hΛ₂ hsob_int hsob_le δ hδ0 hδδ hdata
  obtain ⟨hℓ0, ht₁0, hu₁, hD₁, ht₂0, hu₂, hT1, hTs₀, hTlin, hTexp⟩ := hδ ⟨hδ0, hδδ⟩
  obtain ⟨ℓ, hℓdef⟩ : ∃ x : ℝ, x = Real.log (k ^ 2 / (4 * Real.pi * δ)) := ⟨_, rfl⟩
  rw [← hℓdef] at hℓ0 ht₁0 hu₁ hD₁ ht₂0 hu₂ hT1 hTs₀ hTlin hTexp ⊢
  obtain ⟨T, hTdef⟩ : ∃ x : ℝ, x = levelT (cutDecay k R L γ) (1 / (1 + γ)) ℓ := ⟨_, rfl⟩
  rw [← hTdef] at hT1 hTs₀ hTlin hTexp
  have hβγ : 1 / (1 + γ) * (1 + γ) = 1 := one_div_mul_cancel (by linarith)
  have hε : |4 * Real.pi * δ / k ^ 2| ≤ Real.exp (-(ℓ ^ (1 / (1 + γ))) ^ (1 + γ)) := by
    rw [← Real.rpow_mul hℓ0.le, hβγ, Real.rpow_one, hℓdef, Real.exp_neg,
      Real.exp_log (by positivity), abs_of_nonneg (by positivity), inv_div]
  have hlink : stepConst k ((L - 2 * R) / 8) (shellM₁ hR hd) (shellM₂ hR hd) (shellWaveConst R L)
        (classSourceMass k hX hR hXsub M Λ * (Λ * ((volume X).toReal ^ (1 / 2 : ℝ) * (2 * M)))) *
      Real.exp (-((L - 2 * R) / 8 * k / (8 * cutScale k R ((L - 2 * R) / 8) γ) *
        ℓ ^ (1 / (1 + γ)))) ≤
      Real.exp (-((cutDecay k R L γ / 2 * ℓ ^ (1 / (1 + γ))) ^ (1 / (1 + γ))) ^ (1 + γ)) := by
    have hinner_nn : 0 ≤ cutDecay k R L γ / 2 * ℓ ^ (1 / (1 + γ)) :=
      mul_nonneg (half_pos hb).le (Real.rpow_nonneg hℓ0.le _)
    rw [← Real.rpow_mul hinner_nn, hβγ, Real.rpow_one]
    have hdec : (L - 2 * R) / 8 * k / (8 * cutScale k R ((L - 2 * R) / 8) γ) =
        cutDecay k R L γ := rfl
    rw [hdec]
    calc _ ≤ Real.exp (cutDecay k R L γ / 2 * ℓ ^ (1 / (1 + γ))) *
            Real.exp (-(cutDecay k R L γ * ℓ ^ (1 / (1 + γ)))) :=
          mul_le_mul_of_nonneg_right hD₁ (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hΩ := composedModulus_le_exp hk hR.le hm₁ hm₂ (shellWaveConst_nonneg R L)
    (mul_nonneg hCs (mul_nonneg hΛ hF))
    (c₂ := classSourceMass k hX hR hXsub M Λ * (2 * M * boxWaveConst X L))
    (mul_nonneg hCs h2MV) hγ hμ hμγ ht₁0 hu₁ (abs_nonneg _) hε ht₂0 hu₂ hlink
  have hΩ_nn := composedModulus_nonneg hk hR.le ((L - 2 * R) / 8) hm₁ hm₂
    (shellWaveConst_nonneg R L) (mul_nonneg hCs (mul_nonneg hΛ hF))
    (mul_nonneg hCs h2MV) (abs_nonneg (4 * Real.pi * δ / k ^ 2))
    (cutAt k (ℓ ^ (1 / (1 + γ)) / cutScale k R ((L - 2 * R) / 8) γ))
    (cutAt k ((cutDecay k R L γ / 2 * ℓ ^ (1 / (1 + γ))) ^ (1 / (1 + γ)) /
      cutScale k R ((L - 2 * R) / 8) γ))
  have hc_simp : 3 * (((2 : ℝ) ^ (m - 1) * (3 * (R + 2 * ((L - 2 * R) / 8)))) /
      (2 : ℝ) ^ (m - 1) / 3) = 3 * (R + 2 * ((L - 2 * R) / 8)) := by
    field_simp [(pow_pos (two_pos : (0 : ℝ) < 2) (m - 1)).ne']
  rw [hc_simp] at hTexp
  have hb2T : cutDecay k R L γ * (cutDecay k R L γ / 2 * ℓ ^ (1 / (1 + γ))) ^ (1 / (1 + γ)) =
      2 * T := by rw [hTdef, levelT]; ring
  have hΩ_bd := exp_mul_le_omega hc₀_nn (le_refl (2 * Real.pi *
      T ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2)))) hΩ_nn hΩ hb2T hTexp rfl
  have hhalf : 2 * Real.pi * T ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2)) / 2 =
      Real.pi * T ^ ((m : ℝ) / (α + (m : ℝ) + 1 / 2)) := by ring
  rw [hhalf] at hΩ_bd
  have hmain := norm_sub_le_multiscale_log_fixedCuts hm hk hX hR hXsub hRL hM hΛ hα hSH
    η₁ η₂ hη₁ hη₂ hΛ₁ hΛ₂ hsob_int hsob_le hdata (le_cutAt hk hu₁) (le_cutAt hk hu₂)
    (Real.exp_pos (-T)) (Real.exp_lt_one_iff.mpr (by linarith))
    (by rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]) hT1 hTs₀ hTlin hΩ_bd
  refine hmain.trans_eq ?_
  have hθ := levelT_rpow_neg (β := 1 / (1 + γ)) (θ := (m : ℝ) * α / (α + (m : ℝ) + 1 / 2)) hb hℓ0.le
  rw [hTdef, hθ]
  unfold multiScaleRateConst multiScaleRateExponent
  rw [← mul_assoc]

end MultiScaleNoisyPlaneWaveStability3D

/-! ### Section 3: Matched-space linear-in-`α` bracket on `smoothClass` -/

section MatchedSpaceLinearInAlphaBracket3D

/-- Differences of elements in `smoothClass X m M` lie in `smoothClass X m (2 * M)`. -/
theorem smoothClass_sub_mem {X : Set R3} {m : ℕ} {M : ℝ} {η₁ η₂ : LInfR3 X}
    (h₁ : η₁ ∈ smoothClass X m M) (h₂ : η₂ ∈ smoothClass X m M) :
    η₁ - η₂ ∈ smoothClass X m (2 * M) := by
  obtain ⟨f₁, hf₁, hs₁, hb₁, hη₁⟩ := h₁
  obtain ⟨f₂, hf₂, hs₂, hb₂, hη₂⟩ := h₂
  refine ⟨f₁ - f₂, hf₁.sub hf₂, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Function.mem_support, Pi.sub_apply, sub_ne_zero] at hx
    by_cases h1 : f₁ x = 0
    · exact hs₂ (by simp only [Function.mem_support]; intro h2; exact hx (by rw [h1, h2]))
    · exact hs₁ (by simp only [Function.mem_support]; exact h1)
  · intro j hj x
    rw [iteratedFDeriv_sub (hf₁.of_le (by exact_mod_cast hj)) (hf₂.of_le (by exact_mod_cast hj))]
    exact (norm_sub_le _ _).trans (by linarith [hb₁ j hj x, hb₂ j hj x])
  · filter_upwards [Lp.coeFn_sub η₁ η₂, hη₁, hη₂] with x hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2, Pi.sub_apply, Complex.ofReal_sub]

/-- **Matched-space linear-in-`α` logarithmic stability bracket on `smoothClass X (2m + 4) M`:**
for every `m ≥ 1`, `γ > 0`, and `M ≥ elemBumpConst3D (2 * m + 4)`, on the exact same class
`smoothClass X (2 * m + 4) M`:
1. The upper-bound exponent `multiScaleRateExponent m (2 * m + 4) γ` beats the single-scale
   `< 1` ceiling as soon as `m ≥ 2` and scales linearly in `2 * m + 4`.
2. The Mandache lower-bound exponent is `(7 / 3) * (2 * m + 4)`.
3. The ratio of lower to upper exponent is bounded by `21 * (1 + γ) ^ 2`, independent of `m`.
4. Both the uniform upper rate bound and the Mandache lower bound hold on
   `smoothClass X (2 * m + 4) M` for the exact same `L²(X)` norm and `log (1 / δ)` modulus. -/
theorem matched_multiscale_linear_in_alpha_bracket_3D {m : ℕ} (hm : 1 ≤ m)
    {X : Set R3} {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hball : Metric.closedBall (0 : R3) ρ ⊆ X)
    {M Λ γ : ℝ} (hM : elemBumpConst3D (2 * m + 4) ≤ M) (hΛ : 0 ≤ Λ) (hγ : 0 < γ) :
    let d : ℕ := 2 * m + 4
    let S_H : ℝ := elemSobolevOfSmooth3D R d (2 * M)
    let expU : ℝ := multiScaleRateExponent m (d : ℝ) γ
    let expL : ℝ := (d : ℝ) * 7 / 3
    (1 / 9 : ℝ) * (d : ℝ) * (1 / (1 + γ)) ^ 2 ≤ expU ∧
    expU < expL ∧
    expL / expU ≤ 21 * (1 + γ) ^ 2 ∧
    (∃ δU > 0, ∀ η₁ η₂ : LInfR3 X,
      η₁ ∈ smoothClass X d M → η₂ ∈ smoothClass X d M →
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)‖ ≤ Λ →
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ ≤ Λ →
      ∀ δ : ℝ, 0 < δ → δ < δU →
      (∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
        ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
          farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) →
      ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
        multiScaleRateConst m k R L M S_H (d : ℝ) γ *
          Real.log (k ^ 2 / (4 * Real.pi * δ)) ^ (-expU)) ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ elemNlNoiseThresholdInv3D k R M →
      ∃ η₁ η₂ : LInfR3 X,
        η₁ ∈ smoothClass X d M ∧ η₂ ∈ smoothClass X d M ∧
        FarFieldClose3D k hX hR hXsub η₁ η₂ δ ∧
        elemNlLogConstInv3D k R ρ d M * (Real.log δ⁻¹) ^ (-expL) ≤
          ‖toL2 hXsub η₁ - toL2 hXsub η₂‖) := by
  have hM0 : 0 < M := (zero_lt_one.trans_le (one_le_elemBumpConst3D _)).trans_le hM
  set d : ℕ := 2 * m + 4
  set S_H : ℝ := elemSobolevOfSmooth3D R d (2 * M)
  have hd_cast : (d : ℝ) = 2 * (m : ℝ) + 4 := by dsimp [d]; push_cast; ring
  have hd_pos : (0 : ℝ) < d := by positivity
  have hSH_nn : 0 ≤ S_H := elemSobolevOfSmooth3D_nonneg hR.le d (by linarith)
  have hge := (multiScaleRateExponent_two_m_add_four_ge hm hγ.le).2
  have hge' : (1 / 9 : ℝ) * (d : ℝ) * (1 / (1 + γ)) ^ 2 ≤
      multiScaleRateExponent m (d : ℝ) γ := by rwa [hd_cast]
  have hexpU_pos : 0 < multiScaleRateExponent m (d : ℝ) γ :=
    multiScaleRateExponent_pos hm hd_pos hγ.le
  have hlt : multiScaleRateExponent m (d : ℝ) γ < (d : ℝ) * 7 / 3 := by
    unfold multiScaleRateExponent
    have h1 : (1 / (1 + γ)) ^ 2 < 1 := by
      have h0 : 0 < 1 / (1 + γ) := by positivity
      have hlt1 : 1 / (1 + γ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      nlinarith
    have hm_le : (m : ℝ) < (d : ℝ) + (m : ℝ) + 1 / 2 := by linarith
    have h2 : (m : ℝ) * (d : ℝ) / ((d : ℝ) + (m : ℝ) + 1 / 2) < (d : ℝ) := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    have h3 : (m : ℝ) * (d : ℝ) / ((d : ℝ) + (m : ℝ) + 1 / 2) * (1 / (1 + γ)) ^ 2 < (d : ℝ) := by
      nlinarith
    linarith
  have hratio : ((d : ℝ) * 7 / 3) / multiScaleRateExponent m (d : ℝ) γ ≤ 21 * (1 + γ) ^ 2 := by
    rw [div_le_iff₀ hexpU_pos]
    calc (d : ℝ) * 7 / 3
        = 21 * (1 + γ) ^ 2 * ((1 / 9 : ℝ) * (d : ℝ) * (1 / (1 + γ)) ^ 2) := by
          field_simp [show (1 + γ) ≠ 0 by linarith]; ring
      _ ≤ 21 * (1 + γ) ^ 2 * multiScaleRateExponent m (d : ℝ) γ :=
          mul_le_mul_of_nonneg_left hge' (by positivity)
  refine ⟨hge', hlt, hratio, ?_, ?_⟩
  · obtain ⟨δU, hδU, hbound⟩ := norm_sub_le_multiscale_rate_of_noisy_farField hm hk hX hR hXsub
      hRL hM0.le hΛ hd_pos hSH_nn hγ
    refine ⟨δU, hδU, fun η₁ η₂ hη₁ hη₂ hΛ₁ hΛ₂ δ hδ0 hδδ hdata => ?_⟩
    have hdiff : η₁ - η₂ ∈ smoothClass X d (2 * M) := smoothClass_sub_mem hη₁ hη₂
    have hsob := hasSobolevBound_of_mem_smoothClass hX hR hXsub (by linarith : 0 ≤ 2 * M)
      hd_pos.le (le_refl (d : ℝ)) hdiff
    exact hbound η₁ η₂ hη₁ hη₂ hΛ₁ hΛ₂ hsob.1 hsob.2 δ hδ0 hδδ hdata
  · intro δ hδ0 hδle
    have hδ1 : δ ≤ elemNlNoiseThreshold3D k R M := hδle.trans (min_le_left _ _)
    have hδs : δ ≤ (elemNlLogScale3D k R M)⁻¹ / 2 := hδle.trans (min_le_right _ _)
    obtain ⟨η₁, h₁, η₂, h₂, hdata, hdist, _⟩ :=
      nonlinear_mandache_log_lower_bound_3D_closed_form hk hX hR hXsub hρ hρ1 hball
        (by omega : 1 ≤ d) hM hδ0 hδ1
    have hS1 : 1 ≤ elemNlLogScale3D k R M := le_max_left _ _
    have hδlt1 : δ < 1 := by
      have hinv : (elemNlLogScale3D k R M)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hS1
      linarith
    have hℓ : 0 < Real.log δ⁻¹ := log_inv_pos_of_lt_one hδ0 hδlt1
    have hlog_pos : 0 < Real.log (2 * (2 * elemTailConst3D k R M) * Real.exp 1 / δ) := by
      have hT := elemTailConst3D_pos hk hR hM0
      have hC4 : 0 < 2 * (2 * elemTailConst3D k R M) * Real.exp 1 := by positivity
      have hc1 : 0 < Real.log 2 / 8 := by have := Real.log_pos one_lt_two; positivity
      have hC3 : 0 < elemFFCoverConst3D k R M := elemFFCoverConst3D_pos k R M
      have harg : 0 < ((Real.log 2 / 8 / elemFFCoverConst3D k R M) *
          (max ((2 : ℕ) : ℝ) 1) ^ (3 : ℝ)) ^ (1 / (7 : ℝ)) := by positivity
      have hexp_lt : Real.exp (-(((Real.log 2 / 8 / elemFFCoverConst3D k R M) *
          (max ((2 : ℕ) : ℝ) 1) ^ (3 : ℝ)) ^ (1 / (7 : ℝ)))) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith)
      have hlt : δ < 2 * (2 * elemTailConst3D k R M) * Real.exp 1 := by
        have h0 : elemNlNoiseThreshold3D k R M ≤
            2 * (2 * elemTailConst3D k R M) * Real.exp 1 *
              Real.exp (-(((Real.log 2 / 8 / elemFFCoverConst3D k R M) *
                (max ((2 : ℕ) : ℝ) 1) ^ (3 : ℝ)) ^ (1 / (7 : ℝ)))) := by
          unfold elemNlNoiseThreshold3D MandacheMetricEntropyOptimality.entropyNoiseThreshold
          exact min_le_right _ _
        exact (hδ1.trans h0).trans_lt (mul_lt_of_lt_one_right hC4 hexp_lt)
      exact Real.log_pos ((one_lt_div hδ0).mpr hlt)
    have hlog_le := log_elemTail_div_le_two_mul_log_inv hk hR hM0 hδ0 hδs
    have hrpow :
        (2 : ℝ) ^ (-((d : ℝ) * 7 / 3)) * (Real.log δ⁻¹) ^ (-((d : ℝ) * 7 / 3)) ≤
          (Real.log (2 * (2 * elemTailConst3D k R M) * Real.exp 1 / δ)) ^
            (-((d : ℝ) * 7 / 3)) := by
      rw [← Real.mul_rpow two_pos.le hℓ.le]
      exact Real.rpow_le_rpow_of_nonpos hlog_pos hlog_le
        (neg_nonpos.mpr (div_nonneg (mul_nonneg hd_pos.le (by norm_num)) (by norm_num)))
    have hc0 : 0 < elemNlLogConst3D k R ρ d M := elemNlLogConst3D_pos hρ d M
    refine ⟨η₁, η₂, h₁, h₂, fun θ ω hθ hω => hdata ω θ hω hθ, ?_⟩
    calc elemNlLogConstInv3D k R ρ d M * (Real.log δ⁻¹) ^ (-((d : ℝ) * 7 / 3))
        = elemNlLogConst3D k R ρ d M *
            ((2 : ℝ) ^ (-((d : ℝ) * 7 / 3)) * (Real.log δ⁻¹) ^ (-((d : ℝ) * 7 / 3))) := by
          unfold elemNlLogConstInv3D; ring
      _ ≤ elemNlLogConst3D k R ρ d M *
            (Real.log (2 * (2 * elemTailConst3D k R M) * Real.exp 1 / δ)) ^
              (-((d : ℝ) * 7 / 3)) := mul_le_mul_of_nonneg_left hrpow hc0.le
      _ ≤ ‖toL2 hXsub η₁ - toL2 hXsub η₂‖ := hdist

end MatchedSpaceLinearInAlphaBracket3D

/-! ### Section 4: AH19 Capstone -/

/-- **AH19 Capstone (`multiscale_cgo_log_exponent_3D_capstone`):**
1. `multiScaleRateExponent 1 α γ = rateExponent α γ` and strict monotonicity in `m`.
2. Explicit witness beating the single-scale `< 1` ceiling:
   `multiScaleRateExponent 2 6 (1 / 10) = 2400 / 2057 > 1`.
3. Linear-in-`α` lower bound `(2 / 7) * α * (1 / (1 + γ)) ^ 2 ≤ multiScaleRateExponent ⌈α⌉₊ α γ`.
4. Explicit uniform ratio `≤ 21 * (1 + γ) ^ 2` between the matched-space Mandache lower
   exponent `(7 / 3) * (2m + 4)` and the multi-scale upper exponent on `smoothClass X (2m + 4) M`,
   together with both the uniform upper rate and lower bound theorems. -/
theorem multiscale_cgo_log_exponent_3D_capstone {m : ℕ} (hm : 1 ≤ m)
    {X : Set R3} {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hball : Metric.closedBall (0 : R3) ρ ⊆ X)
    {M Λ γ : ℝ} (hM : elemBumpConst3D (2 * m + 4) ≤ M) (hΛ : 0 ≤ Λ) (hγ : 0 < γ) :
    (∀ α : ℝ, multiScaleRateExponent 1 α γ = rateExponent α γ) ∧
    (multiScaleRateExponent 2 6 (1 / 10) = 2400 / 2057 ∧
      1 < multiScaleRateExponent 2 6 (1 / 10)) ∧
    (∀ α : ℝ, 1 ≤ α →
      (2 / 7 : ℝ) * α * (1 / (1 + γ)) ^ 2 ≤ multiScaleRateExponent ⌈α⌉₊ α γ) ∧
    ((1 / 9 : ℝ) * ((2 * m + 4 : ℕ) : ℝ) * (1 / (1 + γ)) ^ 2 ≤
        multiScaleRateExponent m ((2 * m + 4 : ℕ) : ℝ) γ ∧
      multiScaleRateExponent m ((2 * m + 4 : ℕ) : ℝ) γ < ((2 * m + 4 : ℕ) : ℝ) * 7 / 3 ∧
      (((2 * m + 4 : ℕ) : ℝ) * 7 / 3) / multiScaleRateExponent m ((2 * m + 4 : ℕ) : ℝ) γ ≤
        21 * (1 + γ) ^ 2) ∧
    (∃ δU > 0, ∀ η₁ η₂ : LInfR3 X,
      η₁ ∈ smoothClass X (2 * m + 4) M → η₂ ∈ smoothClass X (2 * m + 4) M →
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)‖ ≤ Λ →
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ ≤ Λ →
      ∀ δ : ℝ, 0 < δ → δ < δU →
      (∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
        ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
          farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) →
      ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
        multiScaleRateConst m k R L M (elemSobolevOfSmooth3D R (2 * m + 4) (2 * M))
          ((2 * m + 4 : ℕ) : ℝ) γ *
          Real.log (k ^ 2 / (4 * Real.pi * δ)) ^
            (-multiScaleRateExponent m ((2 * m + 4 : ℕ) : ℝ) γ)) ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ elemNlNoiseThresholdInv3D k R M →
      ∃ η₁ η₂ : LInfR3 X,
        η₁ ∈ smoothClass X (2 * m + 4) M ∧ η₂ ∈ smoothClass X (2 * m + 4) M ∧
        FarFieldClose3D k hX hR hXsub η₁ η₂ δ ∧
        elemNlLogConstInv3D k R ρ (2 * m + 4) M *
            (Real.log δ⁻¹) ^ (-(((2 * m + 4 : ℕ) : ℝ) * 7 / 3)) ≤
          ‖toL2 hXsub η₁ - toL2 hXsub η₂‖) := by
  obtain ⟨hge, hlt, hrat, hup, hlo⟩ :=
    matched_multiscale_linear_in_alpha_bracket_3D hm hk hX hR hXsub hRL hρ hρ1 hball hM hΛ hγ
  exact ⟨fun α => multiScaleRateExponent_one α γ,
    multiScaleRateExponent_two_six_tenth,
    fun α hα => multiScaleRateExponent_ceil_ge hα hγ.le,
    ⟨hge, hlt, hrat⟩,
    hup,
    hlo⟩

end MathlibExt.Analysis.Scattering.MultiScaleCGOLogExponent3D
