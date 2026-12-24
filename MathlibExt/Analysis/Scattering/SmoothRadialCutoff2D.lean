/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import MathlibExt.Analysis.Scattering.CutoffTestIdentity2D

/-!
# Explicit `C^∞` radial shell cutoff in `ℝ²` with elementary derivative bounds

Part of Track AF rung `AF4a` (100% elementary closed-form 2D stability constants).

The noisy 2D dual Runge shell cutoff `NoisyDualRungeDisc2D.shellCutoff2D` was previously defined
from Mathlib's abstract `ContDiffBump`, whose first- and second-derivative suprema `shellM₁2D` and
`shellM₂2D` had no closed-form upper bounds. Because `CutoffTestIdentity2D.cutoff_test_identity`
requires a `ContDiff ℝ (⊤ : ℕ∞)` cutoff (not merely `C²`), we construct the radial cutoff from
Mathlib's explicit smooth transition function
`Real.smoothTransition t = g(t) / (g(t) + g(1 - t))`, where `g = expNegInvGlue`, composed with the
smooth radial polynomial `u(x) = ((ρ + 1/2)² - ‖x‖²) / ((ρ + 1/2)² - (ρ + 1/4)²)`.

## Main results

* `abs_deriv_smoothTransition_le`: `|deriv Real.smoothTransition t| ≤ 8 * exp 4`.
* `abs_deriv_deriv_smoothTransition_le`: `|deriv (deriv Real.smoothTransition) t| ≤ 352 * exp 6`.
* `elemShellCutoff2D`: the `C^∞` complex-valued radial cutoff equal to `1` on `‖x‖ ≤ ρ + 1/4`,
  `0` on `‖x‖ ≥ ρ + 1/2`, with values in `[0, 1]`.
* `elemShellM₁2D`, `elemShellM₂2D`: elementary closed-form upper bounds on `‖fderiv ℝ χ x‖` and
  `‖Δ χ x‖` valid for all `x : ℝ²`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D

open MeasureTheory Filter Topology Metric Set Real
open scoped Laplacian RealInnerProductSpace
open MathlibExt.Analysis.Scattering.CutoffTestIdentity2D

/-! ### Elementary derivative bounds for `expNegInvGlue` and `Real.smoothTransition` -/

section OneDim

theorem expNegInvGlue_le_one (t : ℝ) : expNegInvGlue t ≤ 1 := by
  by_cases h : t ≤ 0
  · rw [expNegInvGlue.zero_of_nonpos h]; exact zero_le_one
  · simp only [expNegInvGlue, h, ↓reduceIte]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (not_le.mp h).le))

theorem hasDerivAt_expNegInvGlue (t : ℝ) :
    HasDerivAt expNegInvGlue (t⁻¹ ^ 2 * expNegInvGlue t) t := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 t
  simpa [Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.derivative_one] using h

theorem hasDerivAt_deriv_expNegInvGlue (t : ℝ) :
    HasDerivAt (deriv expNegInvGlue) ((t⁻¹ ^ 4 - 2 * t⁻¹ ^ 3) * expNegInvGlue t) t := by
  have hfun : deriv expNegInvGlue =
      fun x => (Polynomial.X ^ 2 : Polynomial ℝ).eval x⁻¹ * expNegInvGlue x := by
    funext x
    rw [(hasDerivAt_expNegInvGlue x).deriv]
    simp
  rw [hfun]
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (Polynomial.X ^ 2) t
  have heval :
      Polynomial.eval t⁻¹
        (Polynomial.X ^ 2 *
          (Polynomial.X ^ 2 - Polynomial.derivative (R := ℝ) (Polynomial.X ^ 2))) =
        t⁻¹ ^ 4 - 2 * t⁻¹ ^ 3 := by
    simp [Polynomial.derivative_pow]
    ring
  rw [heval] at h
  exact h

theorem pow_mul_exp_neg_le_factorial {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n * Real.exp (-x) ≤ (Nat.factorial n : ℝ) := by
  have h := Real.pow_div_factorial_le_exp x hx n
  have hfac : (0 : ℝ) < (Nat.factorial n : ℝ) := by positivity
  have hexp : 0 < Real.exp x := Real.exp_pos x
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp]
  have h1 : x ^ n ≤ (Nat.factorial n : ℝ) * Real.exp x := by
    rwa [div_le_iff₀ hfac, mul_comm] at h
  linarith

theorem abs_deriv_expNegInvGlue_le (t : ℝ) : |deriv expNegInvGlue t| ≤ 2 := by
  rw [(hasDerivAt_expNegInvGlue t).deriv]
  by_cases h : t ≤ 0
  · rw [expNegInvGlue.zero_of_nonpos h, mul_zero, abs_zero]; norm_num
  · have ht : 0 < t := not_le.mp h
    simp only [expNegInvGlue, h, ↓reduceIte]
    rw [abs_of_nonneg (by positivity)]
    have h2 : t⁻¹ ^ 2 * Real.exp (-t⁻¹) ≤ (Nat.factorial 2 : ℝ) :=
      pow_mul_exp_neg_le_factorial (inv_nonneg.mpr ht.le) 2
    exact h2.trans (by norm_num [Nat.factorial])

theorem abs_deriv_deriv_expNegInvGlue_le (t : ℝ) : |deriv (deriv expNegInvGlue) t| ≤ 36 := by
  rw [(hasDerivAt_deriv_expNegInvGlue t).deriv]
  by_cases h : t ≤ 0
  · rw [expNegInvGlue.zero_of_nonpos h, mul_zero, abs_zero]; norm_num
  · have ht : 0 < t := not_le.mp h
    have hx : 0 ≤ t⁻¹ := inv_nonneg.mpr ht.le
    simp only [expNegInvGlue, h, ↓reduceIte]
    rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    have h3 : t⁻¹ ^ 3 * Real.exp (-t⁻¹) ≤ 6 :=
      (pow_mul_exp_neg_le_factorial hx 3).trans (by norm_num [Nat.factorial])
    have h4 : t⁻¹ ^ 4 * Real.exp (-t⁻¹) ≤ 24 :=
      (pow_mul_exp_neg_le_factorial hx 4).trans (by norm_num [Nat.factorial])
    have habs : |t⁻¹ ^ 4 - 2 * t⁻¹ ^ 3| ≤ t⁻¹ ^ 4 + 2 * t⁻¹ ^ 3 := by
      refine (abs_sub _ _).trans (le_of_eq ?_)
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    calc |t⁻¹ ^ 4 - 2 * t⁻¹ ^ 3| * Real.exp (-t⁻¹)
        ≤ (t⁻¹ ^ 4 + 2 * t⁻¹ ^ 3) * Real.exp (-t⁻¹) :=
          mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
      _ = t⁻¹ ^ 4 * Real.exp (-t⁻¹) + 2 * (t⁻¹ ^ 3 * Real.exp (-t⁻¹)) := by ring
      _ ≤ 24 + 2 * 6 := by linarith
      _ = 36 := by norm_num

/-- The denominator `g(t) + g(1 - t)` of `Real.smoothTransition` is bounded below by `e⁻²`. -/
theorem exp_neg_two_le_denom (t : ℝ) :
    Real.exp (-2) ≤ expNegInvGlue t + expNegInvGlue (1 - t) := by
  have hhalf : expNegInvGlue (1 / 2) = Real.exp (-2) := by
    simp only [expNegInvGlue, show ¬((1 / 2 : ℝ) ≤ 0) by norm_num, ↓reduceIte]
    norm_num
  rcases le_total (1 / 2) t with h | h
  · calc Real.exp (-2) = expNegInvGlue (1 / 2) := hhalf.symm
      _ ≤ expNegInvGlue t := expNegInvGlue.monotone h
      _ ≤ expNegInvGlue t + expNegInvGlue (1 - t) :=
        le_add_of_nonneg_right (expNegInvGlue.nonneg _)
  · calc Real.exp (-2) = expNegInvGlue (1 / 2) := hhalf.symm
      _ ≤ expNegInvGlue (1 - t) := expNegInvGlue.monotone (by linarith)
      _ ≤ expNegInvGlue t + expNegInvGlue (1 - t) :=
        le_add_of_nonneg_left (expNegInvGlue.nonneg _)

theorem denom_le_two (t : ℝ) : expNegInvGlue t + expNegInvGlue (1 - t) ≤ 2 := by
  linarith [expNegInvGlue_le_one t, expNegInvGlue_le_one (1 - t)]

/-- Derivative formula for the denominator `D(t) = g(t) + g(1 - t)`. -/
theorem hasDerivAt_denom (t : ℝ) :
    HasDerivAt (fun x => expNegInvGlue x + expNegInvGlue (1 - x))
      (deriv expNegInvGlue t - deriv expNegInvGlue (1 - t)) t := by
  have h1 : HasDerivAt expNegInvGlue (deriv expNegInvGlue t) t :=
    (hasDerivAt_expNegInvGlue t).deriv ▸ hasDerivAt_expNegInvGlue t
  have h2 : HasDerivAt (fun x => expNegInvGlue (1 - x)) (-deriv expNegInvGlue (1 - t)) t := by
    have hc : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hg : HasDerivAt expNegInvGlue (deriv expNegInvGlue (1 - t)) (1 - t) :=
      (hasDerivAt_expNegInvGlue (1 - t)).deriv ▸ hasDerivAt_expNegInvGlue (1 - t)
    have hcomp : HasDerivAt (fun x => expNegInvGlue (1 - x))
        (deriv expNegInvGlue (1 - t) * -1) t := hg.comp t hc
    simpa [mul_neg_one] using hcomp
  simpa [sub_eq_add_neg] using h1.fun_add h2

/-- Second derivative formula for the denominator `D(t) = g(t) + g(1 - t)`. -/
theorem hasDerivAt_deriv_denom (t : ℝ) :
    HasDerivAt (fun x => deriv expNegInvGlue x - deriv expNegInvGlue (1 - x))
      (deriv (deriv expNegInvGlue) t + deriv (deriv expNegInvGlue) (1 - t)) t := by
  have h1 : HasDerivAt (deriv expNegInvGlue) (deriv (deriv expNegInvGlue) t) t :=
    (hasDerivAt_deriv_expNegInvGlue t).deriv ▸ hasDerivAt_deriv_expNegInvGlue t
  have h2 : HasDerivAt (fun x => deriv expNegInvGlue (1 - x))
      (-deriv (deriv expNegInvGlue) (1 - t)) t := by
    have hc : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hg : HasDerivAt (deriv expNegInvGlue) (deriv (deriv expNegInvGlue) (1 - t)) (1 - t) :=
      (hasDerivAt_deriv_expNegInvGlue (1 - t)).deriv ▸ hasDerivAt_deriv_expNegInvGlue (1 - t)
    have hcomp : HasDerivAt (fun x => deriv expNegInvGlue (1 - x))
        (deriv (deriv expNegInvGlue) (1 - t) * -1) t := hg.comp t hc
    simpa [mul_neg_one] using hcomp
  simpa [sub_neg_eq_add] using h1.fun_sub h2

/-- Exact first-derivative formula for `Real.smoothTransition`. -/
theorem hasDerivAt_smoothTransition (t : ℝ) :
    HasDerivAt Real.smoothTransition
      ((deriv expNegInvGlue t * (expNegInvGlue t + expNegInvGlue (1 - t)) -
        expNegInvGlue t * (deriv expNegInvGlue t - deriv expNegInvGlue (1 - t))) /
        (expNegInvGlue t + expNegInvGlue (1 - t)) ^ 2) t := by
  have hN : HasDerivAt expNegInvGlue (deriv expNegInvGlue t) t :=
    (hasDerivAt_expNegInvGlue t).deriv ▸ hasDerivAt_expNegInvGlue t
  exact hN.fun_div (hasDerivAt_denom t) (Real.smoothTransition.pos_denom t).ne'

/-- Exact second-derivative formula for `Real.smoothTransition`. -/
theorem hasDerivAt_deriv_smoothTransition (t : ℝ) :
    HasDerivAt (deriv Real.smoothTransition)
      (((deriv (deriv expNegInvGlue) t * (expNegInvGlue t + expNegInvGlue (1 - t)) -
          expNegInvGlue t * (deriv (deriv expNegInvGlue) t + deriv (deriv expNegInvGlue) (1 - t))) *
          (expNegInvGlue t + expNegInvGlue (1 - t)) -
        2 * (deriv expNegInvGlue t * (expNegInvGlue t + expNegInvGlue (1 - t)) -
          expNegInvGlue t * (deriv expNegInvGlue t - deriv expNegInvGlue (1 - t))) *
          (deriv expNegInvGlue t - deriv expNegInvGlue (1 - t))) /
        (expNegInvGlue t + expNegInvGlue (1 - t)) ^ 3) t := by
  have hfun : deriv Real.smoothTransition = fun x =>
      (deriv expNegInvGlue x * (expNegInvGlue x + expNegInvGlue (1 - x)) -
        expNegInvGlue x * (deriv expNegInvGlue x - deriv expNegInvGlue (1 - x))) /
        (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2 :=
    funext fun x => (hasDerivAt_smoothTransition x).deriv
  rw [hfun]
  have hN : HasDerivAt expNegInvGlue (deriv expNegInvGlue t) t :=
    (hasDerivAt_expNegInvGlue t).deriv ▸ hasDerivAt_expNegInvGlue t
  have hN' : HasDerivAt (deriv expNegInvGlue) (deriv (deriv expNegInvGlue) t) t :=
    (hasDerivAt_deriv_expNegInvGlue t).deriv ▸ hasDerivAt_deriv_expNegInvGlue t
  have hD := hasDerivAt_denom t
  have hD' := hasDerivAt_deriv_denom t
  have hA : HasDerivAt
      (fun x => deriv expNegInvGlue x * (expNegInvGlue x + expNegInvGlue (1 - x)) -
        expNegInvGlue x * (deriv expNegInvGlue x - deriv expNegInvGlue (1 - x)))
      (deriv (deriv expNegInvGlue) t * (expNegInvGlue t + expNegInvGlue (1 - t)) -
        expNegInvGlue t * (deriv (deriv expNegInvGlue) t + deriv (deriv expNegInvGlue) (1 - t)))
      t := by
    convert (hN'.fun_mul hD).fun_sub (hN.fun_mul hD') using 1
    ring
  have hD2 : HasDerivAt (fun x => (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2)
      (2 * (expNegInvGlue t + expNegInvGlue (1 - t)) *
        (deriv expNegInvGlue t - deriv expNegInvGlue (1 - t))) t := by
    convert hD.pow 2 using 1
    ring
  have hDpos := Real.smoothTransition.pos_denom t
  convert hA.fun_div hD2 (pow_ne_zero 2 hDpos.ne') using 1
  field_simp [hDpos.ne']

/-- **Elementary first-derivative bound** for `Real.smoothTransition`: `|ψ'(t)| ≤ 8 e⁴`. -/
theorem abs_deriv_smoothTransition_le (t : ℝ) :
    |deriv Real.smoothTransition t| ≤ 8 * Real.exp 4 := by
  rw [(hasDerivAt_smoothTransition t).deriv, abs_div, abs_pow]
  set D := expNegInvGlue t + expNegInvGlue (1 - t)
  have hDlo : Real.exp (-2) ≤ D := exp_neg_two_le_denom t
  have hDhi : D ≤ 2 := denom_le_two t
  have hDpos : 0 < D := lt_of_lt_of_le (Real.exp_pos _) hDlo
  have hN0 : 0 ≤ expNegInvGlue t := expNegInvGlue.nonneg t
  have hN1 : expNegInvGlue t ≤ 1 := expNegInvGlue_le_one t
  have hg1 : |deriv expNegInvGlue t| ≤ 2 := abs_deriv_expNegInvGlue_le t
  have hg2 : |deriv expNegInvGlue (1 - t)| ≤ 2 := abs_deriv_expNegInvGlue_le (1 - t)
  have hD' : |deriv expNegInvGlue t - deriv expNegInvGlue (1 - t)| ≤ 4 :=
    (abs_sub _ _).trans (by linarith)
  have hnum : |deriv expNegInvGlue t * D -
      expNegInvGlue t * (deriv expNegInvGlue t - deriv expNegInvGlue (1 - t))| ≤ 8 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hDpos, abs_of_nonneg hN0]
    nlinarith [abs_nonneg (deriv expNegInvGlue t),
      abs_nonneg (deriv expNegInvGlue t - deriv expNegInvGlue (1 - t))]
  have hden : Real.exp (-4) ≤ |D| ^ 2 := by
    rw [abs_of_pos hDpos]
    calc Real.exp (-4) = Real.exp (-2) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
      _ ≤ D ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hDlo 2
  calc |deriv expNegInvGlue t * D -
          expNegInvGlue t * (deriv expNegInvGlue t - deriv expNegInvGlue (1 - t))| / |D| ^ 2
      ≤ 8 / Real.exp (-4) := div_le_div₀ (by norm_num) hnum (Real.exp_pos _) hden
    _ = 8 * Real.exp 4 := by rw [Real.exp_neg, div_inv_eq_mul]

/-- **Elementary second-derivative bound** for `Real.smoothTransition`: `|ψ''(t)| ≤ 352 e⁶`. -/
theorem abs_deriv_deriv_smoothTransition_le (t : ℝ) :
    |deriv (deriv Real.smoothTransition) t| ≤ 352 * Real.exp 6 := by
  rw [(hasDerivAt_deriv_smoothTransition t).deriv, abs_div, abs_pow]
  set D := expNegInvGlue t + expNegInvGlue (1 - t)
  set D' := deriv expNegInvGlue t - deriv expNegInvGlue (1 - t)
  set D'' := deriv (deriv expNegInvGlue) t + deriv (deriv expNegInvGlue) (1 - t)
  set A := deriv expNegInvGlue t * D - expNegInvGlue t * D'
  set A' := deriv (deriv expNegInvGlue) t * D - expNegInvGlue t * D''
  have hDlo : Real.exp (-2) ≤ D := exp_neg_two_le_denom t
  have hDhi : D ≤ 2 := denom_le_two t
  have hDpos : 0 < D := lt_of_lt_of_le (Real.exp_pos _) hDlo
  have hN0 : 0 ≤ expNegInvGlue t := expNegInvGlue.nonneg t
  have hN1 : expNegInvGlue t ≤ 1 := expNegInvGlue_le_one t
  have hg1 : |deriv expNegInvGlue t| ≤ 2 := abs_deriv_expNegInvGlue_le t
  have hg2 : |deriv expNegInvGlue (1 - t)| ≤ 2 := abs_deriv_expNegInvGlue_le (1 - t)
  have hgg1 : |deriv (deriv expNegInvGlue) t| ≤ 36 := abs_deriv_deriv_expNegInvGlue_le t
  have hgg2 : |deriv (deriv expNegInvGlue) (1 - t)| ≤ 36 := abs_deriv_deriv_expNegInvGlue_le (1 - t)
  have hD' : |D'| ≤ 4 := (abs_sub _ _).trans (by linarith)
  have hD'' : |D''| ≤ 72 := (abs_add_le _ _).trans (by linarith)
  have hA : |A| ≤ 8 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hDpos, abs_of_nonneg hN0]
    nlinarith [abs_nonneg (deriv expNegInvGlue t), abs_nonneg D']
  have hA' : |A'| ≤ 144 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hDpos, abs_of_nonneg hN0]
    nlinarith [abs_nonneg (deriv (deriv expNegInvGlue) t), abs_nonneg D'']
  have hnum : |A' * D - 2 * A * D'| ≤ 352 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hDpos, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [abs_nonneg A', abs_nonneg A, abs_nonneg D']
  have hden : Real.exp (-6) ≤ |D| ^ 3 := by
    rw [abs_of_pos hDpos]
    calc Real.exp (-6) = Real.exp (-2) ^ 3 := by
          rw [pow_succ, pow_two, ← Real.exp_add, ← Real.exp_add]; norm_num
      _ ≤ D ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le hDlo 3
  calc |A' * D - 2 * A * D'| / |D| ^ 3
      ≤ 352 / Real.exp (-6) := div_le_div₀ (by norm_num) hnum (Real.exp_pos _) hden
    _ = 352 * Real.exp 6 := by rw [Real.exp_neg, div_inv_eq_mul]

theorem deriv_smoothTransition_eq_zero_of_neg {t : ℝ} (ht : t < 0) :
    deriv Real.smoothTransition t = 0 := by
  have heq : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [gt_mem_nhds ht] with y hy
    exact Real.smoothTransition.zero_of_nonpos hy.le
  rw [heq.deriv_eq, deriv_const]

theorem deriv_deriv_smoothTransition_eq_zero_of_neg {t : ℝ} (ht : t < 0) :
    deriv (deriv Real.smoothTransition) t = 0 := by
  have heq : deriv Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [gt_mem_nhds ht] with y hy
    exact deriv_smoothTransition_eq_zero_of_neg hy
  rw [heq.deriv_eq, deriv_const]

end OneDim

/-! ### The explicit `C^∞` radial shell cutoff on `ℝ²` -/

section RadialCutoff

/-- The denominator `(ρ + 1/2)² - (ρ + 1/4)²` of the radial polynomial on the shell. -/
def shellDelta2D (ρ : ℝ) : ℝ := (ρ + 1 / 2) ^ 2 - (ρ + 1 / 4) ^ 2

theorem shellDelta2D_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < shellDelta2D ρ := by
  unfold shellDelta2D; nlinarith

/-- Smooth radial polynomial `u(x) = ((ρ + 1/2)² - (x₀² + x₁²)) / shellDelta2D ρ`:
`≥ 1` on `‖x‖ ≤ ρ + 1/4` and `≤ 0` on `‖x‖ ≥ ρ + 1/2`. -/
def shellPoly2D (ρ : ℝ) (x : E2) : ℝ :=
  ((ρ + 1 / 2) ^ 2 - (x 0 ^ 2 + x 1 ^ 2)) / shellDelta2D ρ

theorem norm_sq_eq_sum_coords (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

theorem shellPoly2D_eq (ρ : ℝ) (x : E2) :
    shellPoly2D ρ x = ((ρ + 1 / 2) ^ 2 - ‖x‖ ^ 2) / shellDelta2D ρ := by
  rw [shellPoly2D, norm_sq_eq_sum_coords]

theorem contDiff_shellPoly2D (ρ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (shellPoly2D ρ) := by
  unfold shellPoly2D
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : E2 => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : E2 => x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact (contDiff_const.sub ((h0.pow 2).add (h1.pow 2))).div_const _

/-- The explicit real-valued radial cutoff `ψ(u(x))` on `ℝ²`. -/
def elemShellCutoffReal2D (ρ : ℝ) (x : E2) : ℝ :=
  Real.smoothTransition (shellPoly2D ρ x)

/-- The explicit complex-valued `C^∞` shell cutoff on `ℝ²`: `1` on `‖x‖ ≤ ρ + 1/4`, `0` on
`‖x‖ ≥ ρ + 1/2`, values in `[0, 1]`, with elementary derivative and Laplacian bounds. -/
def elemShellCutoff2D (ρ : ℝ) (x : E2) : ℂ :=
  ((elemShellCutoffReal2D ρ x : ℝ) : ℂ)

/-- Elementary closed-form upper bound for `‖fderiv ℝ (elemShellCutoff2D ρ) x‖`. -/
def elemShellM₁2D (ρ : ℝ) : ℝ :=
  8 * Real.exp 4 * (2 * (ρ + 1 / 2) / shellDelta2D ρ)

/-- Elementary closed-form upper bound for `‖Δ (elemShellCutoff2D ρ) x‖`. -/
def elemShellM₂2D (ρ : ℝ) : ℝ :=
  352 * Real.exp 6 * (4 * (ρ + 1 / 2) ^ 2 / shellDelta2D ρ ^ 2) +
    8 * Real.exp 4 * (4 / shellDelta2D ρ)

theorem elemShellM₁2D_nonneg {ρ : ℝ} (hρ : 0 < ρ) : 0 ≤ elemShellM₁2D ρ := by
  have hδ := shellDelta2D_pos hρ
  unfold elemShellM₁2D; positivity

theorem elemShellM₂2D_nonneg {ρ : ℝ} (hρ : 0 < ρ) : 0 ≤ elemShellM₂2D ρ := by
  have hδ := shellDelta2D_pos hρ
  unfold elemShellM₂2D; positivity

theorem contDiff_elemShellCutoffReal2D (ρ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (elemShellCutoffReal2D ρ) :=
  Real.smoothTransition.contDiff.comp (contDiff_shellPoly2D ρ)

theorem contDiff_elemShellCutoff2D (ρ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (elemShellCutoff2D ρ) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_elemShellCutoffReal2D ρ)

theorem elemShellCutoff2D_eq_one {ρ : ℝ} (hρ : 0 < ρ) (x : E2) (hx : ‖x‖ ≤ ρ + 1 / 4) :
    elemShellCutoff2D ρ x = 1 := by
  have hδ := shellDelta2D_pos hρ
  have hu : 1 ≤ shellPoly2D ρ x := by
    rw [shellPoly2D_eq, one_le_div hδ, shellDelta2D]
    nlinarith [norm_nonneg x]
  rw [elemShellCutoff2D, elemShellCutoffReal2D, Real.smoothTransition.one_of_one_le hu,
    Complex.ofReal_one]

theorem elemShellCutoff2D_eq_zero {ρ : ℝ} (hρ : 0 < ρ) (x : E2) (hx : ρ + 1 / 2 ≤ ‖x‖) :
    elemShellCutoff2D ρ x = 0 := by
  have hδ := shellDelta2D_pos hρ
  have hu : shellPoly2D ρ x ≤ 0 := by
    rw [shellPoly2D_eq, div_nonpos_iff]
    right
    exact ⟨by nlinarith [norm_nonneg x], hδ.le⟩
  rw [elemShellCutoff2D, elemShellCutoffReal2D, Real.smoothTransition.zero_of_nonpos hu,
    Complex.ofReal_zero]

theorem norm_elemShellCutoff2D_le (ρ : ℝ) (x : E2) : ‖elemShellCutoff2D ρ x‖ ≤ 1 := by
  rw [elemShellCutoff2D, elemShellCutoffReal2D, Complex.norm_real,
    Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem hasCompactSupport_elemShellCutoff2D {ρ : ℝ} (hρ : 0 < ρ) :
    HasCompactSupport (elemShellCutoff2D ρ) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E2) (ρ + 1 / 2)) fun x hx =>
    elemShellCutoff2D_eq_zero hρ x (by rw [mem_closedBall_zero_iff, not_le] at hx; exact hx.le)

/-- Fréchet derivative of the radial polynomial `shellPoly2D ρ`. -/
theorem hasFDerivAt_shellPoly2D (ρ : ℝ) (x : E2) :
    HasFDerivAt (shellPoly2D ρ)
      ((-(2 / shellDelta2D ρ)) • innerSL ℝ x) x := by
  have h0 : HasFDerivAt (fun y : E2 => y 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have h1 : HasFDerivAt (fun y : E2 => y 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hsq : HasFDerivAt (fun y : E2 => y 0 ^ 2 + y 1 ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    convert (h0.pow 2).fun_add (h1.pow 2) using 1
    ext v
    simp only [add_apply, smul_apply, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
      smul_eq_mul]
    change 2 * (v 0 * x 0 + v 1 * x 1) =
      2 • x 0 ^ (2 - 1) * v 0 + 2 • x 1 ^ (2 - 1) * v 1
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hpoly : shellPoly2D ρ =
      fun y => (shellDelta2D ρ)⁻¹ * ((ρ + 1 / 2) ^ 2 - (y 0 ^ 2 + y 1 ^ 2)) := by
    funext y; rw [shellPoly2D, div_eq_inv_mul]
  rw [hpoly]
  have hsub := (hasFDerivAt_const ((ρ + 1 / 2) ^ 2) x).fun_sub hsq
  convert hsub.const_mul (shellDelta2D ρ)⁻¹ using 1
  ext v
  simp only [smul_apply, zero_sub, neg_apply, innerSL_apply_apply, smul_eq_mul]
  ring

theorem fderiv_shellPoly2D_apply (ρ : ℝ) (x v : E2) :
    fderiv ℝ (shellPoly2D ρ) x v = -(2 / shellDelta2D ρ) * ⟪x, v⟫ := by
  rw [(hasFDerivAt_shellPoly2D ρ x).fderiv]
  simp [innerSL_apply_apply]

theorem norm_fderiv_shellPoly2D_le {ρ : ℝ} (hρ : 0 < ρ) (x : E2) :
    ‖fderiv ℝ (shellPoly2D ρ) x‖ ≤ 2 * ‖x‖ / shellDelta2D ρ := by
  have hδ := shellDelta2D_pos hρ
  rw [(hasFDerivAt_shellPoly2D ρ x).fderiv, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (by positivity : 0 < 2 / shellDelta2D ρ), innerSL_apply_norm]
  ring_nf; exact le_rfl

theorem hasFDerivAt_elemShellCutoffReal2D (ρ : ℝ) (x : E2) :
    HasFDerivAt (elemShellCutoffReal2D ρ)
      (deriv Real.smoothTransition (shellPoly2D ρ x) • fderiv ℝ (shellPoly2D ρ) x) x := by
  have hψ : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (shellPoly2D ρ x)) (shellPoly2D ρ x) :=
    (hasDerivAt_smoothTransition _).deriv ▸ hasDerivAt_smoothTransition _
  have hu : HasFDerivAt (shellPoly2D ρ) (fderiv ℝ (shellPoly2D ρ) x) x :=
    (hasFDerivAt_shellPoly2D ρ x).fderiv ▸ hasFDerivAt_shellPoly2D ρ x
  exact hψ.comp_hasFDerivAt x hu

theorem fderiv_elemShellCutoff2D_eq (ρ : ℝ) (x : E2) :
    fderiv ℝ (elemShellCutoff2D ρ) x =
      Complex.ofRealCLM.comp (fderiv ℝ (elemShellCutoffReal2D ρ) x) := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_elemShellCutoffReal2D ρ x)
  rw [(hasFDerivAt_elemShellCutoffReal2D ρ x).fderiv]
  exact h.fderiv

/-- **Elementary first-derivative bound for `elemShellCutoff2D`**:
`‖fderiv ℝ (elemShellCutoff2D ρ) x‖ ≤ elemShellM₁2D ρ` for all `x : ℝ²`. -/
theorem norm_fderiv_elemShellCutoff2D_le {ρ : ℝ} (hρ : 0 < ρ) (x : E2) :
    ‖fderiv ℝ (elemShellCutoff2D ρ) x‖ ≤ elemShellM₁2D ρ := by
  have hδ := shellDelta2D_pos hρ
  rw [fderiv_elemShellCutoff2D_eq]
  have h1 : ‖Complex.ofRealCLM.comp (fderiv ℝ (elemShellCutoffReal2D ρ) x)‖ ≤
      ‖fderiv ℝ (elemShellCutoffReal2D ρ) x‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => by
      rw [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real]
      exact (fderiv ℝ (elemShellCutoffReal2D ρ) x).le_opNorm v
  refine h1.trans ?_
  rw [(hasFDerivAt_elemShellCutoffReal2D ρ x).fderiv, norm_smul, Real.norm_eq_abs]
  by_cases hx : ρ + 1 / 2 < ‖x‖
  · have hu : shellPoly2D ρ x < 0 := by
      rw [shellPoly2D_eq, div_neg_iff]
      right
      exact ⟨by nlinarith [norm_nonneg x], hδ⟩
    rw [deriv_smoothTransition_eq_zero_of_neg hu, abs_zero, zero_mul]
    exact elemShellM₁2D_nonneg hρ
  · push Not at hx
    have hψ := abs_deriv_smoothTransition_le (shellPoly2D ρ x)
    have hu : ‖fderiv ℝ (shellPoly2D ρ) x‖ ≤ 2 * (ρ + 1 / 2) / shellDelta2D ρ :=
      (norm_fderiv_shellPoly2D_le hρ x).trans (by gcongr)
    unfold elemShellM₁2D
    exact mul_le_mul hψ hu (norm_nonneg _) (by positivity)

/-- Exact Laplacian formula for `elemShellCutoff2D ρ`. -/
theorem laplacian_elemShellCutoff2D_eq (ρ : ℝ) (x : E2) :
    Δ (elemShellCutoff2D ρ) x =
      (((deriv (deriv Real.smoothTransition) (shellPoly2D ρ x) *
          (4 * ‖x‖ ^ 2 / shellDelta2D ρ ^ 2) -
        deriv Real.smoothTransition (shellPoly2D ρ x) * (4 / shellDelta2D ρ)) : ℝ) : ℂ) := by
  have h2 : ContDiff ℝ 2 (elemShellCutoff2D ρ) :=
    (contDiff_elemShellCutoff2D ρ).of_le (by simp)
  rw [laplacian_eq_sum_fderiv_apply h2 x, Fin.sum_univ_two]
  have hinner_e2 : ∀ (y : E2) (i : Fin 2), ⟪y, e2 i⟫ = y i := by
    intro y i
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    fin_cases i <;> simp [e2, EuclideanSpace.basisFun_apply]
  have hcoord : ∀ i : Fin 2,
      (fun y : E2 => fderiv ℝ (elemShellCutoff2D ρ) y (e2 i)) =
        fun y : E2 =>
          ((deriv Real.smoothTransition (shellPoly2D ρ y) *
            (-(2 / shellDelta2D ρ) * y i) : ℝ) : ℂ) := by
    intro i
    funext y
    rw [fderiv_elemShellCutoff2D_eq, ContinuousLinearMap.comp_apply,
      (hasFDerivAt_elemShellCutoffReal2D ρ y).fderiv, smul_apply,
      fderiv_shellPoly2D_apply, Complex.ofRealCLM_apply, smul_eq_mul, hinner_e2]
  have hpartial : ∀ i : Fin 2,
      fderiv ℝ (fun y : E2 => fderiv ℝ (elemShellCutoff2D ρ) y (e2 i)) x (e2 i) =
        (((deriv (deriv Real.smoothTransition) (shellPoly2D ρ x) *
            ((2 / shellDelta2D ρ) ^ 2 * x i ^ 2) -
          deriv Real.smoothTransition (shellPoly2D ρ x) * (2 / shellDelta2D ρ)) : ℝ) : ℂ) := by
    intro i
    rw [hcoord i]
    have hu : HasFDerivAt (shellPoly2D ρ) (fderiv ℝ (shellPoly2D ρ) x) x :=
      (hasFDerivAt_shellPoly2D ρ x).fderiv ▸ hasFDerivAt_shellPoly2D ρ x
    have hψ' : HasDerivAt (deriv Real.smoothTransition)
        (deriv (deriv Real.smoothTransition) (shellPoly2D ρ x)) (shellPoly2D ρ x) :=
      (hasDerivAt_deriv_smoothTransition _).deriv ▸ hasDerivAt_deriv_smoothTransition _
    have hA : HasFDerivAt (fun y : E2 => deriv Real.smoothTransition (shellPoly2D ρ y))
        (deriv (deriv Real.smoothTransition) (shellPoly2D ρ x) • fderiv ℝ (shellPoly2D ρ) x) x :=
      hψ'.comp_hasFDerivAt x hu
    have hB : HasFDerivAt (fun y : E2 => -(2 / shellDelta2D ρ) * y i)
        ((-(2 / shellDelta2D ρ)) • EuclideanSpace.proj (𝕜 := ℝ) i) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.const_mul _
    have hR := hA.fun_mul hB
    have hC : HasFDerivAt
        (fun y : E2 =>
          ((deriv Real.smoothTransition (shellPoly2D ρ y) *
            (-(2 / shellDelta2D ρ) * y i) : ℝ) : ℂ)) _ x :=
      Complex.ofRealCLM.hasFDerivAt.comp x hR
    rw [hC.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
    simp only [add_apply, smul_apply, fderiv_shellPoly2D_apply, smul_eq_mul, hinner_e2]
    change (((deriv Real.smoothTransition (shellPoly2D ρ x) *
        (-(2 / shellDelta2D ρ) * e2 i i) +
      -(2 / shellDelta2D ρ) * x i *
        (deriv (deriv Real.smoothTransition) (shellPoly2D ρ x) *
          (-(2 / shellDelta2D ρ) * x i))) : ℝ) : ℂ) = _
    have hproj : e2 i i = 1 := by
      simp [e2, EuclideanSpace.basisFun_apply]
    rw [hproj]
    congr 1
    ring
  rw [hpartial 0, hpartial 1, ← Complex.ofReal_add]
  congr 1
  rw [norm_sq_eq_sum_coords]
  ring

/-- **Elementary Laplacian bound for `elemShellCutoff2D`**:
`‖Δ (elemShellCutoff2D ρ) x‖ ≤ elemShellM₂2D ρ` for all `x : ℝ²`. -/
theorem norm_laplacian_elemShellCutoff2D_le {ρ : ℝ} (hρ : 0 < ρ) (x : E2) :
    ‖Δ (elemShellCutoff2D ρ) x‖ ≤ elemShellM₂2D ρ := by
  have hδ := shellDelta2D_pos hρ
  rw [laplacian_elemShellCutoff2D_eq, Complex.norm_real, Real.norm_eq_abs]
  by_cases hx : ρ + 1 / 2 < ‖x‖
  · have hu : shellPoly2D ρ x < 0 := by
      rw [shellPoly2D_eq, div_neg_iff]
      right
      exact ⟨by nlinarith [norm_nonneg x], hδ⟩
    rw [deriv_smoothTransition_eq_zero_of_neg hu,
      deriv_deriv_smoothTransition_eq_zero_of_neg hu]
    simp only [zero_mul, sub_self, abs_zero]
    exact elemShellM₂2D_nonneg hρ
  · push Not at hx
    have h1 := abs_deriv_smoothTransition_le (shellPoly2D ρ x)
    have h2 := abs_deriv_deriv_smoothTransition_le (shellPoly2D ρ x)
    have hnx : ‖x‖ ^ 2 ≤ (ρ + 1 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
    have hterm1 : |deriv (deriv Real.smoothTransition) (shellPoly2D ρ x) *
        (4 * ‖x‖ ^ 2 / shellDelta2D ρ ^ 2)| ≤
        352 * Real.exp 6 * (4 * (ρ + 1 / 2) ^ 2 / shellDelta2D ρ ^ 2) := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 4 * ‖x‖ ^ 2 / shellDelta2D ρ ^ 2 by positivity)]
      exact mul_le_mul h2 (by gcongr) (by positivity) (by positivity)
    have hterm2 : |deriv Real.smoothTransition (shellPoly2D ρ x) * (4 / shellDelta2D ρ)| ≤
        8 * Real.exp 4 * (4 / shellDelta2D ρ) := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 4 / shellDelta2D ρ by positivity)]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    refine (abs_sub _ _).trans ?_
    unfold elemShellM₂2D
    linarith

end RadialCutoff

end MathlibExt.Analysis.Scattering.SmoothRadialCutoff2D
