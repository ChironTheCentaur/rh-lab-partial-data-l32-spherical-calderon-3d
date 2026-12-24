/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Traces of `SL(2, ℝ)` cocycles and positive Lyapunov exponents at rational frequency

For real `2 × 2` matrices of determinant `1` (Frobenius norm) we prove

* the sharp bound `‖M‖ ≥ √2` (`two_le_norm_sq_of_det_eq_one`), since
  `‖M‖² - 2 det M = (a - d)² + (b + c)²` for `M = [[a, b], [c, d]]`;
* the Cayley–Hamilton identity `M² = (tr M) M - 1` (`cayley_hamilton_of_det_eq_one`);
* hyperbolic trace growth: if `|tr M| > 2` and `r = (|tr M| + √((tr M)² - 4)) / 2`, then
  `|tr Mᵐ| ≥ rᵐ` and `‖Mᵐ‖ ≥ rᵐ / 2` (`abs_trace_pow_ge_of_two_lt_abs_trace`,
  `half_rpow_le_norm_pow_of_two_lt_abs_trace`). The proof writes `tr Mᵐ = r₁ᵐ + r₂ᵐ`, where
  `r₁ + r₂ = tr M` and `r₁ r₂ = 1`.

For the almost Mathieu cocycle at rational frequency `α = p / q` the phase advances by the integer
`p` after `q` steps, so `A^{(m q)}(θ) = (A^{(q)}(θ))ᵐ` (`almostMathieuCocycle_mul_rat`). Hence, if
`|tr A^{(q)}_E(θ₀)| > 2` for one phase `θ₀`, the same strict bound holds on an interval of phases
by continuity, the integrand `log ‖A^{(m q)}_E(θ)‖` grows linearly in `m` there and is nonnegative
everywhere, and the Lyapunov exponent is positive
(`lyapunovExponent_rat_pos_of_two_lt_abs_trace`).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry

open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
open MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius

section SLTwo

/-- The squared Frobenius norm of a real `2 × 2` matrix is the sum of the squared entries. -/
theorem frobenius_norm_sq_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖M‖ ^ 2 = M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  ring

/-- **Sharp Frobenius bound on `SL(2, ℝ)`.** A real `2 × 2` matrix of determinant `1` satisfies
`‖M‖² ≥ 2`, with equality exactly for rotations. -/
theorem two_le_norm_sq_of_det_eq_one {M : Matrix (Fin 2) (Fin 2) ℝ} (h : M.det = 1) :
    2 ≤ ‖M‖ ^ 2 := by
  rw [frobenius_norm_sq_fin_two]
  rw [Matrix.det_fin_two] at h
  nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 0 1 + M 1 0)]

/-- A real `2 × 2` matrix of determinant `1` has Frobenius norm at least `√2`. -/
theorem sqrt_two_le_norm_of_det_eq_one {M : Matrix (Fin 2) (Fin 2) ℝ} (h : M.det = 1) :
    Real.sqrt 2 ≤ ‖M‖ :=
  (Real.sqrt_le_sqrt (two_le_norm_sq_of_det_eq_one h)).trans_eq (Real.sqrt_sq (norm_nonneg M))

theorem sqrt_two_le_norm_almostMathieuCocycle (α coupling θ E : ℝ) (n : ℕ) :
    Real.sqrt 2 ≤ ‖almostMathieuCocycle α coupling θ E n‖ :=
  sqrt_two_le_norm_of_det_eq_one (det_almostMathieuCocycle α coupling θ E n)

/-- **Cayley–Hamilton on `SL(2, ℝ)`.** `M² = (tr M) M - 1` when `det M = 1`. -/
theorem cayley_hamilton_of_det_eq_one {M : Matrix (Fin 2) (Fin 2) ℝ} (h : M.det = 1) :
    M ^ 2 = M.trace • M - 1 := by
  rw [Matrix.det_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two] <;> linarith

/-- If `det M = 1` and `r₁ + r₂ = tr M`, `r₁ r₂ = 1`, then `tr Mᵏ = r₁ᵏ + r₂ᵏ` for all `k`. -/
theorem trace_pow_eq_of_det_eq_one {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1)
    {r₁ r₂ : ℝ} (hsum : r₁ + r₂ = M.trace) (hprod : r₁ * r₂ = 1) (k : ℕ) :
    (M ^ k).trace = r₁ ^ k + r₂ ^ k := by
  have hstep : ∀ n : ℕ, M ^ (n + 1 + 1) = M.trace • M ^ (n + 1) - M ^ n := by
    intro n
    have h1 : M ^ (n + 1 + 1) = M ^ n * M ^ 2 := pow_add M n 2
    rw [h1, cayley_hamilton_of_det_eq_one hdet, mul_sub, Matrix.mul_smul, mul_one, pow_succ]
  have hpair : ∀ n : ℕ, (M ^ n).trace = r₁ ^ n + r₂ ^ n ∧
      (M ^ (n + 1)).trace = r₁ ^ (n + 1) + r₂ ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · norm_num [Matrix.trace_one]
      · simp [hsum]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [hstep n, Matrix.trace_sub, Matrix.trace_smul, ih.1, ih.2, smul_eq_mul, ← hsum]
      linear_combination (r₁ ^ n + r₂ ^ n) * hprod
  exact (hpair k).1

/-- **Hyperbolic trace growth.** If `det M = 1` and `|tr M| > 2`, then
`|tr Mᵐ| ≥ ((|tr M| + √((tr M)² - 4)) / 2)ᵐ`. -/
theorem abs_trace_pow_ge_of_two_lt_abs_trace {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1)
    (htr : 2 < |M.trace|) (m : ℕ) :
    ((|M.trace| + Real.sqrt (M.trace ^ 2 - 4)) / 2) ^ m ≤ |(M ^ m).trace| := by
  obtain ⟨t, ht⟩ : ∃ t, M.trace = t := ⟨_, rfl⟩
  rw [ht] at htr ⊢
  obtain ⟨s, hs⟩ : ∃ s, Real.sqrt (t ^ 2 - 4) = s := ⟨_, rfl⟩
  rw [hs]
  have ht2 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  have h4 : 0 ≤ t ^ 2 - 4 := by nlinarith [abs_nonneg t]
  have hs0 : 0 ≤ s := by
    rw [← hs]
    exact Real.sqrt_nonneg _
  have hss : s ^ 2 = t ^ 2 - 4 := by
    rw [← hs]
    exact Real.sq_sqrt h4
  have hsle : s ≤ |t| := by
    rw [← hs]
    exact (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq_eq_abs t)
  have ha0 : 0 ≤ (|t| + s) / 2 := by linarith [abs_nonneg t]
  have hb0 : 0 ≤ (|t| - s) / 2 := by linarith
  have hab : (|t| + s) / 2 * ((|t| - s) / 2) = 1 := by
    linear_combination (-1 / 4 : ℝ) * hss + (-1 / 4 : ℝ) * ht2
  have hnn : 0 ≤ ((|t| + s) / 2) ^ m + ((|t| - s) / 2) ^ m :=
    add_nonneg (pow_nonneg ha0 m) (pow_nonneg hb0 m)
  have hkey : |(M ^ m).trace| = ((|t| + s) / 2) ^ m + ((|t| - s) / 2) ^ m := by
    rcases le_or_gt 0 t with h0 | h0
    · rw [trace_pow_eq_of_det_eq_one hdet (by rw [ht, abs_of_nonneg h0]; ring) hab m]
      exact abs_of_nonneg hnn
    · have hab' : -((|t| + s) / 2) * -((|t| - s) / 2) = 1 := by
        rw [neg_mul_neg]
        exact hab
      rw [trace_pow_eq_of_det_eq_one hdet (by rw [ht, abs_of_neg h0]; ring) hab' m,
        neg_pow ((|t| + s) / 2), neg_pow ((|t| - s) / 2), ← mul_add, abs_mul,
        abs_neg_one_pow, one_mul]
      exact abs_of_nonneg hnn
  rw [hkey]
  exact le_add_of_nonneg_right (pow_nonneg hb0 m)

/-- **Hyperbolic norm growth.** If `det M = 1` and `|tr M| > 2`, then
`‖Mᵐ‖ ≥ ((|tr M| + √((tr M)² - 4)) / 2)ᵐ / 2`. -/
theorem half_rpow_le_norm_pow_of_two_lt_abs_trace {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : M.det = 1) (htr : 2 < |M.trace|) (m : ℕ) :
    (1 / 2 : ℝ) * ((|M.trace| + Real.sqrt (M.trace ^ 2 - 4)) / 2) ^ m ≤ ‖M ^ m‖ := by
  have h1 := abs_trace_pow_ge_of_two_lt_abs_trace hdet htr m
  have h2 : |(M ^ m).trace| ≤ 2 * ‖M ^ m‖ := by
    rw [Matrix.trace_fin_two]
    have h3 := abs_add_le ((M ^ m) 0 0) ((M ^ m) 1 1)
    linarith [abs_apply_le_norm (M ^ m) 0 0, abs_apply_le_norm (M ^ m) 1 1]
  linarith

/-- If `det M = 1` and `|tr M| ≥ c > 2`, then `log ‖Mᵐ‖ ≥ m log (c / 2) - log 2`. -/
theorem log_norm_pow_ge_of_le_abs_trace {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1)
    {c : ℝ} (hc : 2 < c) (hcM : c ≤ |M.trace|) (m : ℕ) :
    m * Real.log (c / 2) - Real.log 2 ≤ Real.log ‖M ^ m‖ := by
  have h1 := half_rpow_le_norm_pow_of_two_lt_abs_trace hdet (hc.trans_le hcM) m
  have hc2 : 0 < c / 2 := by linarith
  have h2 : c / 2 ≤ (|M.trace| + Real.sqrt (M.trace ^ 2 - 4)) / 2 := by
    linarith [Real.sqrt_nonneg (M.trace ^ 2 - 4)]
  have h3 : (1 / 2 : ℝ) * (c / 2) ^ m ≤ ‖M ^ m‖ :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc2.le h2 m) (by norm_num)).trans h1
  have h5 := Real.log_le_log (mul_pos (by norm_num) (pow_pos hc2 m)) h3
  rw [Real.log_mul (by norm_num) (pow_pos hc2 m).ne', Real.log_pow, one_div,
    Real.log_inv] at h5
  linarith

end SLTwo

section Rational

/-- The transfer cocycle is invariant under integer shifts of the phase. -/
theorem almostMathieuCocycle_phase_add_int (α coupling θ E : ℝ) (k : ℤ) (n : ℕ) :
    almostMathieuCocycle α coupling (θ + k) E n = almostMathieuCocycle α coupling θ E n := by
  have hper : Function.Periodic (fun θ => almostMathieuCocycle α coupling θ E n) 1 :=
    fun θ => almostMathieuCocycle_add_one α coupling θ E n
  simpa using hper.int_mul k θ

/-- **Rational cocycle power formula.** For `α = p / q` the phase advances by the integer `p`
after `q` steps, so `A^{(m q)}(θ) = (A^{(q)}(θ))ᵐ`. -/
theorem almostMathieuCocycle_mul_rat (p : ℤ) {q : ℕ} (hq : 1 ≤ q) (coupling θ E : ℝ) (m : ℕ) :
    almostMathieuCocycle ((p : ℝ) / q) coupling θ E (m * q) =
      (almostMathieuCocycle ((p : ℝ) / q) coupling θ E q) ^ m := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [add_mul, one_mul, almostMathieuCocycle_add, ih, pow_succ']
    congr 1
    have hθ : θ + ((m * q : ℕ) : ℝ) * ((p : ℝ) / q) = θ + ((m * p : ℤ) : ℝ) := by
      push_cast
      field_simp
    rw [hθ, almostMathieuCocycle_phase_add_int]

/-- If `g ≥ 0` is continuous and `g ≥ K` on `[a, b] ⊆ [0, 1]`, then `∫₀¹ g ≥ (b - a) K`. -/
theorem mul_le_integral_of_le_on_Icc {g : ℝ → ℝ} (hg : Continuous g) {a b K : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) (h0 : ∀ θ, 0 ≤ g θ) (hK : ∀ θ ∈ Set.Icc a b, K ≤ g θ) :
    (b - a) * K ≤ ∫ θ in (0 : ℝ)..1, g θ := by
  have hI : ∀ x y : ℝ, IntervalIntegrable g volume x y := fun x y => hg.intervalIntegrable x y
  have h1 : 0 ≤ ∫ θ in (0 : ℝ)..a, g θ := intervalIntegral.integral_nonneg ha fun θ _ => h0 θ
  have h2 : 0 ≤ ∫ θ in b..1, g θ := intervalIntegral.integral_nonneg hb fun θ _ => h0 θ
  have h3 : (b - a) * K ≤ ∫ θ in a..b, g θ := by
    have h := intervalIntegral.integral_mono_on (f := fun _ => K) hab
      (continuous_const.intervalIntegrable a b) (hI a b) hK
    rwa [intervalIntegral.integral_const, smul_eq_mul] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 a) (hI a 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hI a b) (hI b 1)]
  linarith

/-- **Positive Lyapunov exponent from one hyperbolic period.** At rational frequency
`α = p / q` (`q ≥ 1`), if `|tr A^{(q)}_E(θ₀)| > 2` for some phase `θ₀`, then `L(E) > 0`. -/
theorem lyapunovExponent_rat_pos_of_two_lt_abs_trace {p : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (coupling E θ₀ : ℝ)
    (htr : 2 < |(almostMathieuCocycle ((p : ℝ) / q) coupling θ₀ E q).trace|) :
    0 < lyapunovExponent ((p : ℝ) / q) coupling E := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  -- Move the phase into `[0, 1)`.
  obtain ⟨θ₁, h0θ₁, hθ₁1, hθ₁⟩ : ∃ θ₁ : ℝ, 0 ≤ θ₁ ∧ θ₁ < 1 ∧
      2 < |(almostMathieuCocycle ((p : ℝ) / q) coupling θ₁ E q).trace| :=
    ⟨Int.fract θ₀, Int.fract_nonneg θ₀, Int.fract_lt_one θ₀, by
      rwa [← almostMathieuCocycle_phase_add_int _ _ (Int.fract θ₀) _ ⌊θ₀⌋,
        Int.fract_add_floor]⟩
  -- A uniform hyperbolicity bound on an interval `[θ₁, b]`.
  obtain ⟨c₀, hc₀2, hc₀lt⟩ : ∃ c₀ : ℝ, 2 < c₀ ∧
      c₀ < |(almostMathieuCocycle ((p : ℝ) / q) coupling θ₁ E q).trace| :=
    ⟨(2 + |(almostMathieuCocycle ((p : ℝ) / q) coupling θ₁ E q).trace|) / 2,
      by linarith, by linarith⟩
  have hcont : Continuous fun θ =>
      |(almostMathieuCocycle ((p : ℝ) / q) coupling θ E q).trace| :=
    (continuous_almostMathieuCocycle ((p : ℝ) / q) coupling E q).matrix_trace.abs
  have hev := (hcont.tendsto θ₁).eventually (eventually_gt_nhds hc₀lt)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨b, hab, hb1, hbδ⟩ : ∃ b : ℝ, θ₁ < b ∧ b ≤ 1 ∧ b < θ₁ + δ :=
    ⟨min 1 (θ₁ + δ / 2), lt_min hθ₁1 (by linarith), min_le_left _ _,
      (min_le_right _ _).trans_lt (by linarith)⟩
  have hpt : ∀ m : ℕ, ∀ θ ∈ Set.Icc θ₁ b, m * Real.log (c₀ / 2) - Real.log 2 ≤
      Real.log ‖almostMathieuCocycle ((p : ℝ) / q) coupling θ E (m * q)‖ := by
    intro m θ hθ
    have hd : dist θ θ₁ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hθ.1])]
      linarith [hθ.2]
    rw [almostMathieuCocycle_mul_rat p hq]
    exact log_norm_pow_ge_of_le_abs_trace (det_almostMathieuCocycle _ _ _ _ q) hc₀2
      (hball hd).le m
  -- Lower bound for the Lyapunov sums along `N = m q`.
  have hint : ∀ m : ℕ, (b - θ₁) * (m * Real.log (c₀ / 2) - Real.log 2) ≤
      lyapunovSum ((p : ℝ) / q) coupling E (m * q) := fun m =>
    mul_le_integral_of_le_on_Icc
      (g := fun (θ : ℝ) => Real.log ‖almostMathieuCocycle ((p : ℝ) / q) coupling θ E (m * q)‖)
      (continuous_log_norm_almostMathieuCocycle _ _ _ _) h0θ₁ hab.le hb1
      (fun θ => log_norm_almostMathieuCocycle_nonneg _ _ _ _ _) (hpt m)
  -- Pass to the limit `m → ∞`.
  have hlogr : 0 < Real.log (c₀ / 2) := Real.log_pos (by linarith)
  have hK : 0 < (b - θ₁) / q * Real.log (c₀ / 2) := mul_pos (div_pos (by linarith) hq0) hlogr
  have hmq : Tendsto (fun m : ℕ => m * q) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right m hq) tendsto_id
  have hL := (tendsto_lyapunovSum_div ((p : ℝ) / q) coupling E).comp hmq
  have hlow : Tendsto (fun m : ℕ => (b - θ₁) / q * (Real.log (c₀ / 2) - Real.log 2 / m))
      atTop (𝓝 ((b - θ₁) / q * Real.log (c₀ / 2))) := by
    have h := (tendsto_const_nhds (f := atTop) (x := Real.log (c₀ / 2))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2))
    rw [sub_zero] at h
    exact h.const_mul _
  refine hK.trans_le (le_of_tendsto_of_tendsto hlow hL ?_)
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hqne : (q : ℝ) ≠ 0 := hq0.ne'
  have hmne : (m : ℝ) ≠ 0 := hm0.ne'
  simp only [Function.comp_apply, Nat.cast_mul]
  rw [le_div_iff₀ (mul_pos hm0 hq0)]
  have hid : (b - θ₁) / q * (Real.log (c₀ / 2) - Real.log 2 / m) * (m * q) =
      (b - θ₁) * (m * Real.log (c₀ / 2) - Real.log 2) := by
    field_simp
  rw [hid]
  exact hint m

end Rational

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
