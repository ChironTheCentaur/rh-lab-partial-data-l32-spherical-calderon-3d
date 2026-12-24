/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuChambersBridge
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuFreeSpectrum
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuHolder
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuLiouvilleTenMartini
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuLyapunovCont
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuLyapunovFree

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Lyapunov Exponent on the Almost Mathieu Spectrum and Furman Uniformity

Building on the Bourgain–Jitomirskaya (2002) joint continuity theorem
(`continuousAt_lyapunovExponent_joint_of_irrational` in `AlmostMathieuLyapunovCont`), this module
establishes:

1. **Exact rational Lyapunov formula (`lyapunovExponent_rat_eq_integral_log_sl2SpecRad`):** for
   every rational frequency `p / q` (`q ≥ 1`),
   `L(p/q, λ, E) = (1 / q) ∫₀¹ log (sl2SpecRad (A^{(q)}_{p/q, λ, E}(θ))) dθ`,
   where `sl2SpecRad M = (max 2 |tr M| + √((max 2 |tr M|)² - 4)) / 2` is the `SL(2, ℝ)` spectral
   radius.
2. **Unconditional continuity in energy (`continuous_lyapunovExponent_energy`):** `E ↦ L(ω, λ, E)`
   is continuous for every frequency `ω ∈ ℝ` (rational or irrational) and every coupling `λ ∈ ℝ`.
3. **Trace–Chambers identity (`trace_almostMathieuCocycle_eq_chambersQReal`):** for every
   `q ≥ 1` (`[NeZero q]`) with `p.Coprime q` and all real `λ, θ, E`,
   `tr (A^{(q)}_{p/q, λ, E}(θ)) = Q_{q, p, λ}(E) - 2 λ^q cos(2π q θ)`.
4. **Bourgain–Jitomirskaya (2002) Corollary 2 (`lyapunovExponent_eq_max_log_of_mem_spectrum`):**
   for every irrational `α`, every real `λ, θ`, and every `E ∈ σ(H_{α, λ, θ})`,
   `L(α, λ, E) = max 0 (log |λ|)`.
5. **Bourgain–Jitomirskaya (2002) Corollary 3 / Furman uniformity
   (`exists_lyapunov_uniform_upper_bound`):** for every irrational `α`, coupling `λ`, compact
   energy set `K`, and `ε > 0`, `(1 / N) log ‖A^{(N)}_{α, λ, E}(x)‖ ≤ L(α, λ, E) + ε` uniformly
   for all `E ∈ K`, all `x ∈ ℝ`, and all sufficiently large `N`.
-/

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieuSpectrumLyapunov

open Complex Filter MeasureTheory Matrix Topology
open MathlibExt.Analysis.AlmostMathieu
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAvalanche
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuLyapunovCont
open scoped Matrix.Norms.Frobenius

/-! ## Section 1: Exact `SL(2, ℝ)` Spectral Radius and Rational Lyapunov Formula -/

section RationalFormula

/-- Spectral radius of an `SL(2, ℝ)` matrix as a continuous function of its trace:
`sl2SpecRad M = (max 2 |tr M| + √((max 2 |tr M|)² - 4)) / 2`.
Equals `1` when `|tr M| ≤ 2` and `(|tr M| + √((tr M)² - 4)) / 2` when `|tr M| > 2`. -/
public noncomputable def sl2SpecRad (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (max 2 |M.trace| + Real.sqrt ((max 2 |M.trace|) ^ 2 - 4)) / 2

public theorem sl2SpecRad_ge_one (M : Matrix (Fin 2) (Fin 2) ℝ) : 1 ≤ sl2SpecRad M := by
  unfold sl2SpecRad
  have h1 : (2 : ℝ) ≤ max 2 |M.trace| := le_max_left _ _
  have h2 : 0 ≤ Real.sqrt ((max 2 |M.trace|) ^ 2 - 4) := Real.sqrt_nonneg _
  linarith only [h1, h2]

public theorem sl2SpecRad_pos (M : Matrix (Fin 2) (Fin 2) ℝ) : 0 < sl2SpecRad M :=
  zero_lt_one.trans_le (sl2SpecRad_ge_one M)

public theorem sl2SpecRad_le_max (M : Matrix (Fin 2) (Fin 2) ℝ) :
    sl2SpecRad M ≤ max 2 |M.trace| := by
  unfold sl2SpecRad
  have h1 : (2 : ℝ) ≤ max 2 |M.trace| := le_max_left _ _
  have hsq : Real.sqrt ((max 2 |M.trace|) ^ 2 - 4) ≤ max 2 |M.trace| := by
    calc Real.sqrt ((max 2 |M.trace|) ^ 2 - 4)
        ≤ Real.sqrt ((max 2 |M.trace|) ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = max 2 |M.trace| := Real.sqrt_sq (by linarith only [h1])
  linarith only [hsq]

public theorem sl2SpecRad_eq_one_of_abs_trace_le_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h : |M.trace| ≤ 2) : sl2SpecRad M = 1 := by
  unfold sl2SpecRad
  rw [max_eq_left h]
  norm_num

public theorem sl2SpecRad_of_two_lt_abs_trace {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h : 2 < |M.trace|) :
    sl2SpecRad M = (|M.trace| + Real.sqrt (M.trace ^ 2 - 4)) / 2 := by
  unfold sl2SpecRad
  rw [max_eq_right h.le, sq_abs]

public theorem continuous_sl2SpecRad : Continuous sl2SpecRad := by
  unfold sl2SpecRad
  have htr : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ => M.trace :=
    continuous_id.matrix_trace
  have hmax : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ => max 2 |M.trace| :=
    continuous_const.max htr.abs
  exact (hmax.add (Real.continuous_sqrt.comp ((hmax.pow 2).sub continuous_const))).div_const 2

/-- Chebyshev polynomials of the second kind evaluated at `t`: `U_0 = 0`, `U_1 = 1`,
`U_{n+2} = t U_{n+1} - U_n`. -/
private def chebU (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => t * chebU t (n + 1) - chebU t n

private theorem pow_eq_chebU_of_det_eq_one {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1) :
    ∀ m : ℕ, 1 ≤ m → M ^ m = chebU M.trace m • M - chebU M.trace (m - 1) • 1 := by
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction k with
  | zero => simp [chebU]
  | succ k ih =>
    have hch := cayley_hamilton_of_det_eq_one hdet
    rw [show k + 1 + 1 = (k + 1) + 1 by omega, pow_succ', ih, mul_sub, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_one, ← sq, hch, smul_sub, smul_smul,
      show k + 1 + 1 - 1 = k + 1 by omega]
    have hrec : chebU M.trace (k + 1 + 1) =
        M.trace * chebU M.trace (k + 1) - chebU M.trace k := by
      rw [show k + 1 + 1 = k + 2 by omega]; rfl
    rw [hrec, sub_smul]
    simp only [Nat.add_sub_cancel, mul_comm (chebU M.trace (k + 1)) M.trace]
    abel

private theorem chebU_two_cos (θ : ℝ) :
    ∀ m : ℕ, chebU (2 * Real.cos θ) m =
      ∑ k ∈ Finset.range m, Real.cos (((2 * (k : ℤ) + 1 - (m : ℤ) : ℤ) : ℝ) * θ) := by
  have hpair : ∀ n : ℕ,
      chebU (2 * Real.cos θ) n =
        (∑ k ∈ Finset.range n, Real.cos (((2 * (k : ℤ) + 1 - (n : ℤ) : ℤ) : ℝ) * θ)) ∧
      chebU (2 * Real.cos θ) (n + 1) =
        (∑ k ∈ Finset.range (n + 1),
          Real.cos (((2 * (k : ℤ) + 1 - ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) * θ)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [chebU], ?_⟩
      simp [chebU]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      change 2 * Real.cos θ * chebU (2 * Real.cos θ) (n + 1) - chebU (2 * Real.cos θ) n = _
      rw [ih.1, ih.2, Finset.mul_sum]
      have hsplit :
          (∑ k ∈ Finset.range (n + 1),
            2 * Real.cos θ * Real.cos (((2 * (k : ℤ) + 1 - ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) * θ)) =
          (∑ k ∈ Finset.range (n + 1),
            Real.cos (((2 * (k : ℤ) + 2 - ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) * θ)) +
          (∑ k ∈ Finset.range (n + 1),
            Real.cos (((2 * (k : ℤ) - ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) * θ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h := Real.two_mul_cos_mul_cos
          (((2 * (k : ℤ) + 1 - ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) * θ) θ
        have ha : ((2 * (k : ℤ) + 1 - ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) * θ - θ =
            ((2 * (k : ℤ) - ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) * θ := by push_cast; ring
        have hb : ((2 * (k : ℤ) + 1 - ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) * θ + θ =
            ((2 * (k : ℤ) + 2 - ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) * θ := by push_cast; ring
        rw [ha, hb] at h
        linarith only [h]
      rw [hsplit]
      have hfirst :
          (∑ k ∈ Finset.range (n + 1),
            Real.cos (((2 * (k : ℤ) - ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) * θ)) =
          Real.cos (((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) * θ) +
          ∑ k ∈ Finset.range n,
            Real.cos (((2 * (k : ℤ) + 1 - (n : ℤ) : ℤ) : ℝ) * θ) := by
        rw [Finset.sum_range_succ', add_comm]
        refine congrArg₂ (· + ·) ?_ ?_
        · apply congrArg Real.cos; push_cast; ring
        · refine Finset.sum_congr rfl fun k _ => ?_
          apply congrArg Real.cos; push_cast; ring
      have htarget :
          (∑ k ∈ Finset.range (n + 2),
            Real.cos (((2 * (k : ℤ) + 1 - ((n + 2 : ℕ) : ℤ) : ℤ) : ℝ) * θ)) =
          Real.cos (((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) * θ) +
          ∑ k ∈ Finset.range (n + 1),
            Real.cos (((2 * (k : ℤ) + 2 - ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) * θ) := by
        rw [Finset.sum_range_succ', add_comm]
        refine congrArg₂ (· + ·) ?_ ?_
        · apply congrArg Real.cos; push_cast; ring
        · refine Finset.sum_congr rfl fun k _ => ?_
          apply congrArg Real.cos; push_cast; ring
      rw [hfirst, htarget]
      ring
  intro m
  exact (hpair m).1

private theorem chebU_eq_sum_roots {t r₁ r₂ : ℝ} (hsum : r₁ + r₂ = t) (hprod : r₁ * r₂ = 1) :
    ∀ m : ℕ, chebU t m = ∑ k ∈ Finset.range m, r₁ ^ k * r₂ ^ (m - 1 - k) := by
  have hpair : ∀ n : ℕ,
      chebU t n = (∑ k ∈ Finset.range n, r₁ ^ k * r₂ ^ (n - 1 - k)) ∧
      chebU t (n + 1) = (∑ k ∈ Finset.range (n + 1), r₁ ^ k * r₂ ^ (n - k)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [chebU], by simp [chebU]⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      change t * chebU t (n + 1) - chebU t n = _
      rw [ih.1, ih.2, ← hsum, add_mul, Finset.mul_sum, Finset.mul_sum]
      have hs1 : (∑ k ∈ Finset.range (n + 1), r₁ * (r₁ ^ k * r₂ ^ (n - k))) =
          ∑ k ∈ Finset.range (n + 1), r₁ ^ (k + 1) * r₂ ^ (n + 1 - (k + 1)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.add_sub_add_right, pow_succ']; ring
      have hs2 : (∑ k ∈ Finset.range (n + 1), r₂ * (r₁ ^ k * r₂ ^ (n - k))) =
          r₂ ^ (n + 1) + ∑ k ∈ Finset.range n, r₁ ^ k * r₂ ^ (n - 1 - k) := by
        rw [Finset.sum_range_succ', add_comm]
        congr 1
        · simp [pow_succ']
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hklt : k < n := Finset.mem_range.mp hk
          have hsub : n - (k + 1) + 1 = n - k := by omega
          have hsub2 : n - (k + 1) = n - 1 - k := by omega
          calc r₂ * (r₁ ^ (k + 1) * r₂ ^ (n - (k + 1)))
              = (r₁ * r₂) * (r₁ ^ k * r₂ ^ (n - 1 - k)) := by
                rw [pow_succ', hsub2]; ring
            _ = r₁ ^ k * r₂ ^ (n - 1 - k) := by rw [hprod, one_mul]
      have htgt : (∑ k ∈ Finset.range (n + 2), r₁ ^ k * r₂ ^ (n + 1 - k)) =
          r₂ ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), r₁ ^ (k + 1) * r₂ ^ (n + 1 - (k + 1)) := by
        rw [Finset.sum_range_succ', add_comm]
        simp
      rw [hs1, hs2, htgt]
      ring
  intro m
  exact (hpair m).1

private theorem abs_chebU_le (M : Matrix (Fin 2) (Fin 2) ℝ) (m : ℕ) :
    |chebU M.trace m| ≤ (m : ℝ) * sl2SpecRad M ^ m := by
  set t := M.trace
  set r := sl2SpecRad M
  have hr1 : 1 ≤ r := sl2SpecRad_ge_one M
  by_cases hle : |t| ≤ 2
  · have hr_eq : r = 1 := sl2SpecRad_eq_one_of_abs_trace_le_two hle
    have hhalf : -1 ≤ t / 2 ∧ t / 2 ≤ 1 := by
      have := abs_le.mp hle
      exact ⟨by linarith, by linarith⟩
    have ht_eq : t = 2 * Real.cos (Real.arccos (t / 2)) := by
      rw [Real.cos_arccos hhalf.1 hhalf.2]; ring
    rw [ht_eq, chebU_two_cos, hr_eq, one_pow, mul_one]
    calc |∑ k ∈ Finset.range m, _|
        ≤ ∑ k ∈ Finset.range m, |Real.cos _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range m, (1 : ℝ) := Finset.sum_le_sum fun _ _ => Real.abs_cos_le_one _
      _ = (m : ℝ) := by simp
  · push Not at hle
    have hr_eq : r = (|t| + Real.sqrt (t ^ 2 - 4)) / 2 := sl2SpecRad_of_two_lt_abs_trace hle
    set s : ℝ := Real.sqrt (t ^ 2 - 4)
    have ht2 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    have h4 : 0 ≤ t ^ 2 - 4 := by nlinarith [abs_nonneg t]
    have hss : s ^ 2 = t ^ 2 - 4 := Real.sq_sqrt h4
    have hsle : s ≤ |t| :=
      (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq_eq_abs t)
    set r_pos : ℝ := (|t| + s) / 2
    set r_neg : ℝ := (|t| - s) / 2
    have hrp_eq : r = r_pos := hr_eq
    have hrp_pos : 0 < r_pos := by linarith [Real.sqrt_nonneg (t ^ 2 - 4), abs_nonneg t]
    have hrn_nn : 0 ≤ r_neg := by dsimp only [r_neg]; linarith only [hsle]
    have hprod_pos : r_pos * r_neg = 1 := by
      dsimp only [r_pos, r_neg]
      linear_combination (-1 / 4 : ℝ) * hss + (-1 / 4 : ℝ) * ht2
    have hrn_le_rp : r_neg ≤ r_pos := by
      dsimp only [r_pos, r_neg]; linarith [Real.sqrt_nonneg (t ^ 2 - 4)]
    have hcheb_le : ∀ r₁ r₂ : ℝ, r₁ + r₂ = t → r₁ * r₂ = 1 → |r₁| = r → |r₂| ≤ r →
        |chebU t m| ≤ (m : ℝ) * r ^ m := by
      intro r₁ r₂ hsum hprod h1 h2
      rw [chebU_eq_sum_roots hsum hprod m]
      calc |∑ k ∈ Finset.range m, r₁ ^ k * r₂ ^ (m - 1 - k)|
          ≤ ∑ k ∈ Finset.range m, |r₁ ^ k * r₂ ^ (m - 1 - k)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range m, r ^ m := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hklt : k < m := Finset.mem_range.mp hk
            rw [abs_mul, abs_pow, abs_pow, h1]
            calc r ^ k * |r₂| ^ (m - 1 - k)
                ≤ r ^ k * r ^ (m - 1 - k) := by gcongr
              _ = r ^ (k + (m - 1 - k)) := (pow_add r _ _).symm
              _ = r ^ (m - 1) := by congr 1; omega
              _ ≤ r ^ m := pow_le_pow_right₀ hr1 (Nat.sub_le m 1)
        _ = (m : ℝ) * r ^ m := by simp
    rcases le_or_gt 0 t with ht0 | ht0
    · refine hcheb_le r_pos r_neg ?_ hprod_pos ?_ ?_
      · dsimp only [r_pos, r_neg]; rw [abs_of_nonneg ht0]; ring
      · rw [abs_of_pos hrp_pos, hrp_eq]
      · rw [abs_of_nonneg hrn_nn, hrp_eq]; exact hrn_le_rp
    · refine hcheb_le (-r_pos) (-r_neg) ?_ (by rw [neg_mul_neg]; exact hprod_pos) ?_ ?_
      · dsimp only [r_pos, r_neg]; rw [abs_of_neg ht0]; ring
      · rw [abs_neg, abs_of_pos hrp_pos, hrp_eq]
      · rw [abs_neg, abs_of_nonneg hrn_nn, hrp_eq]; exact hrn_le_rp

/-- **Exact `SL(2, ℝ)` Gelfand formula:** for every `M ∈ SL(2, ℝ)`,
`(1 / m) log ‖M^m‖ → log (sl2SpecRad M)` as `m → ∞`. -/
public theorem tendsto_log_norm_pow_div_of_det_eq_one {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : M.det = 1) :
    Tendsto (fun m : ℕ => Real.log ‖M ^ m‖ / (m : ℝ)) atTop (𝓝 (Real.log (sl2SpecRad M))) := by
  set r := sl2SpecRad M
  have hr1 : 1 ≤ r := sl2SpecRad_ge_one M
  have hrpos : 0 < r := zero_lt_one.trans_le hr1
  have h1norm : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = Real.sqrt 2 := by
    rw [norm_fin_two_eq]; norm_num
  set K : ℝ := ‖M‖ + Real.sqrt 2
  have hKpos : 0 < K := by positivity
  have hlo : ∀ m : ℕ, 1 ≤ m →
      Real.log r - Real.log 2 / (m : ℝ) ≤ Real.log ‖M ^ m‖ / (m : ℝ) := by
    intro m hm
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hdetm : (M ^ m).det = 1 := by rw [Matrix.det_pow, hdet, one_pow]
    have hnorm_lb : (1 / 2 : ℝ) * r ^ m ≤ ‖M ^ m‖ := by
      by_cases hle : |M.trace| ≤ 2
      · rw [show r = 1 from sl2SpecRad_eq_one_of_abs_trace_le_two hle, one_pow, mul_one]
        have hsq := sqrt_two_le_norm_of_det_eq_one hdetm
        have h1 : (1 / 2 : ℝ) ≤ Real.sqrt 2 := by
          have : (1 / 2 : ℝ) ≤ 1 := by norm_num
          exact this.trans (Real.one_le_sqrt.mpr (by norm_num))
        exact h1.trans hsq
      · push Not at hle
        rw [show r = (|M.trace| + Real.sqrt (M.trace ^ 2 - 4)) / 2 from
          sl2SpecRad_of_two_lt_abs_trace hle]
        exact half_rpow_le_norm_pow_of_two_lt_abs_trace hdet hle m
    have hlog := Real.log_le_log (by positivity) hnorm_lb
    rw [Real.log_mul (by norm_num) (pow_pos hrpos m).ne', Real.log_pow, one_div,
      Real.log_inv] at hlog
    rw [sub_le_iff_le_add, ← add_div]
    rw [le_div_iff₀ hmpos]
    have hrew : Real.log r * (m : ℝ) - Real.log 2 / (m : ℝ) * (m : ℝ) =
        (m : ℝ) * Real.log r - Real.log 2 := by field_simp [hmpos.ne']
    linarith only [hlog, hrew]
  have hhi : ∀ m : ℕ, 1 ≤ m →
      Real.log ‖M ^ m‖ / (m : ℝ) ≤
        Real.log r + (Real.log (m : ℝ) + Real.log K) / (m : ℝ) := by
    intro m hm
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hdetm : (M ^ m).det = 1 := by rw [Matrix.det_pow, hdet, one_pow]
    have hnorm_pos : 0 < ‖M ^ m‖ := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num))
      (sqrt_two_le_norm_of_det_eq_one hdetm)
    have hnorm_ub : ‖M ^ m‖ ≤ (m : ℝ) * K * r ^ m := by
      rw [pow_eq_chebU_of_det_eq_one hdet m hm]
      have h1 := abs_chebU_le M m
      have h2 : |chebU M.trace (m - 1)| ≤ (m : ℝ) * r ^ m := by
        calc |chebU M.trace (m - 1)|
            ≤ ((m - 1 : ℕ) : ℝ) * r ^ (m - 1) := abs_chebU_le M (m - 1)
          _ ≤ (m : ℝ) * r ^ m := mul_le_mul (by exact_mod_cast Nat.sub_le m 1)
              (pow_le_pow_right₀ hr1 (Nat.sub_le m 1)) (by positivity) (by positivity)
      calc ‖chebU M.trace m • M - chebU M.trace (m - 1) • 1‖
          ≤ ‖chebU M.trace m • M‖ + ‖chebU M.trace (m - 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ :=
            norm_sub_le _ _
        _ = |chebU M.trace m| * ‖M‖ + |chebU M.trace (m - 1)| * Real.sqrt 2 := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, h1norm]
        _ ≤ ((m : ℝ) * r ^ m) * ‖M‖ + ((m : ℝ) * r ^ m) * Real.sqrt 2 := by gcongr
        _ = (m : ℝ) * K * r ^ m := by dsimp only [K]; ring
    have hlog := Real.log_le_log hnorm_pos hnorm_ub
    rw [Real.log_mul (by positivity) (pow_pos hrpos m).ne',
      Real.log_mul hmpos.ne' hKpos.ne', Real.log_pow] at hlog
    rw [div_le_iff₀ hmpos]
    have hrew : (Real.log r + (Real.log (m : ℝ) + Real.log K) / (m : ℝ)) * (m : ℝ) =
        (m : ℝ) * Real.log r + (Real.log (m : ℝ) + Real.log K) := by
      field_simp [hmpos.ne']
    linarith only [hlog, hrew]
  have ht_lo : Tendsto (fun m : ℕ => Real.log r - Real.log 2 / (m : ℝ))
      atTop (𝓝 (Real.log r)) := by
    have h : Tendsto (fun m : ℕ => Real.log r - Real.log 2 / (m : ℝ))
        atTop (𝓝 (Real.log r - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    simpa using h
  have ht_hi : Tendsto (fun m : ℕ => Real.log r + (Real.log (m : ℝ) + Real.log K) / (m : ℝ))
      atTop (𝓝 (Real.log r)) := by
    have hlogm : Tendsto (fun m : ℕ => Real.log (m : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
      have h0 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
      have h1 := h0.comp tendsto_natCast_atTop_atTop
      simpa [Function.comp_def, Real.rpow_one] using h1
    have hK : Tendsto (fun m : ℕ => Real.log K / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsum : Tendsto (fun m : ℕ => (Real.log (m : ℝ) + Real.log K) / (m : ℝ)) atTop (𝓝 0) := by
      have h := hlogm.add hK
      rw [add_zero] at h
      exact h.congr fun m => by ring
    simpa using tendsto_const_nhds.add hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_lo ht_hi
    (Filter.eventually_atTop.mpr ⟨1, hlo⟩) (Filter.eventually_atTop.mpr ⟨1, hhi⟩)

/-- **Exact rational Lyapunov formula:** for every rational frequency `p / q` (`q ≥ 1`),
`L(p/q, λ, E) = (1 / q) ∫₀¹ log (sl2SpecRad (A^{(q)}_{p/q, λ, E}(θ))) dθ`. -/
public theorem lyapunovExponent_rat_eq_integral_log_sl2SpecRad (p : ℤ) {q : ℕ} (hq : 1 ≤ q)
    (coupling E : ℝ) :
    lyapunovExponent ((p : ℝ) / q) coupling E =
      (1 / (q : ℝ)) * ∫ θ in (0 : ℝ)..1,
        Real.log (sl2SpecRad (almostMathieuCocycle ((p : ℝ) / q) coupling θ E q)) := by
  set ω : ℝ := (p : ℝ) / q
  set M : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun θ => almostMathieuCocycle ω coupling θ E q
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hsub : Tendsto (fun m : ℕ => m * q) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm =>
      hm.trans (Nat.le_mul_of_pos_right m hq)⟩
  have ht1 : Tendsto (fun m : ℕ => lyapunovSum ω coupling E (m * q) / ((m * q : ℕ) : ℝ))
      atTop (𝓝 (lyapunovExponent ω coupling E)) :=
    (tendsto_lyapunovSum_div ω coupling E).comp hsub
  have hrew : ∀ m : ℕ, 1 ≤ m →
      lyapunovSum ω coupling E (m * q) / ((m * q : ℕ) : ℝ) =
        (1 / (q : ℝ)) * ∫ θ in (0 : ℝ)..1, Real.log ‖(M θ) ^ m‖ / (m : ℝ) := by
    intro m hm
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    unfold lyapunovSum
    simp_rw [show ∀ θ : ℝ, almostMathieuCocycle ω coupling θ E (m * q) = (M θ) ^ m from
      fun θ => almostMathieuCocycle_mul_rat p hq coupling θ E m]
    rw [intervalIntegral.integral_div, Nat.cast_mul]
    field_simp [hqpos.ne', hmpos.ne']
  -- Uniform domination on `[0, 1]`.
  set C₀ : ℝ := Real.log (Real.sqrt ((|E| + 2 * |coupling|) ^ 2 + 2))
  have hM_norm : ∀ θ : ℝ, ‖M θ‖ ≤ (Real.sqrt ((|E| + 2 * |coupling|) ^ 2 + 2)) ^ q := by
    intro θ
    set B : ℝ := Real.sqrt ((|E| + 2 * |coupling|) ^ 2 + 2)
    have hB0 : 0 ≤ B := Real.sqrt_nonneg _
    have hT : ∀ n : ℤ, ‖almostMathieuTransferMatrix ω coupling θ E n‖ ≤ B := fun n =>
      norm_almostMathieuTransferMatrix_le ω coupling θ E n
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hq
    suffices ∀ j : ℕ, ‖almostMathieuCocycle ω coupling θ E (j + 1)‖ ≤ B ^ (j + 1) by
      simpa [M, hk] using this k
    intro j
    induction j with
    | zero =>
      rw [zero_add, pow_one, almostMathieuCocycle_succ, almostMathieuCocycle_zero, Matrix.mul_one]
      exact hT 0
    | succ j ih =>
      rw [show j + 1 + 1 = (j + 1) + 1 by omega, almostMathieuCocycle_succ, pow_succ']
      exact (norm_mul_le _ _).trans (mul_le_mul (hT _) ih (norm_nonneg _) hB0)
  have hdom : ∀ m : ℕ, 1 ≤ m → ∀ θ : ℝ,
      ‖Real.log ‖(M θ) ^ m‖ / (m : ℝ)‖ ≤ (q : ℝ) * C₀ := by
    intro m hm θ
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h1 : 1 ≤ ‖(M θ) ^ m‖ := by
      have hdet : ((M θ) ^ m).det = 1 := by
        rw [Matrix.det_pow, det_almostMathieuCocycle, one_pow]
      exact (Real.one_le_sqrt.mpr (by norm_num)).trans (sqrt_two_le_norm_of_det_eq_one hdet)
    have hnn : 0 ≤ Real.log ‖(M θ) ^ m‖ / (m : ℝ) := div_nonneg (Real.log_nonneg h1) hmpos.le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, div_le_iff₀ hmpos]
    have hpow : ‖(M θ) ^ m‖ ≤ ‖M θ‖ ^ m := by
      have hall : ∀ j : ℕ, ‖(M θ) ^ (j + 1)‖ ≤ ‖M θ‖ ^ (j + 1) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ' (M θ) (j + 1), pow_succ' ‖M θ‖ (j + 1)]
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
      exact hall k
    have hM1 : 1 ≤ ‖M θ‖ := one_le_norm_almostMathieuCocycle ω coupling θ E q
    have hlog1 : Real.log ‖(M θ) ^ m‖ ≤ (m : ℝ) * Real.log ‖M θ‖ := by
      have h := Real.log_le_log (zero_lt_one.trans_le h1) hpow
      rwa [Real.log_pow] at h
    have hlog2 : Real.log ‖M θ‖ ≤ (q : ℝ) * C₀ := by
      have h := Real.log_le_log (zero_lt_one.trans_le hM1) (hM_norm θ)
      rwa [Real.log_pow] at h
    nlinarith only [hlog1, hlog2, hmpos]
  have hmeas : ∀ m : ℕ,
      AEStronglyMeasurable (fun θ : ℝ => Real.log ‖(M θ) ^ m‖ / (m : ℝ))
        (volume.restrict (Set.uIoc 0 1)) := by
    intro m
    have hcont : Continuous fun θ : ℝ => Real.log ‖(M θ) ^ m‖ / (m : ℝ) := by
      have hM : Continuous M := continuous_almostMathieuCocycle ω coupling E q
      refine ((hM.pow m).norm.log fun θ => ?_).div_const _
      have hdet : ((M θ) ^ m).det = 1 := by
        rw [Matrix.det_pow, det_almostMathieuCocycle, one_pow]
      exact (lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num))
        (sqrt_two_le_norm_of_det_eq_one hdet)).ne'
    exact hcont.aestronglyMeasurable
  have hdct : Tendsto (fun m : ℕ => ∫ θ in (0 : ℝ)..1, Real.log ‖(M θ) ^ m‖ / (m : ℝ)) atTop
      (𝓝 (∫ θ in (0 : ℝ)..1, Real.log (sl2SpecRad (M θ)))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => (q : ℝ) * C₀) (Filter.Eventually.of_forall hmeas)
      (Filter.eventually_atTop.mpr ⟨1, fun m hm => Filter.Eventually.of_forall fun θ _ =>
        hdom m hm θ⟩)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun θ _ =>
        tendsto_log_norm_pow_div_of_det_eq_one (det_almostMathieuCocycle ω coupling θ E q))
  have ht2 : Tendsto (fun m : ℕ => lyapunovSum ω coupling E (m * q) / ((m * q : ℕ) : ℝ))
      atTop (𝓝 ((1 / (q : ℝ)) * ∫ θ in (0 : ℝ)..1, Real.log (sl2SpecRad (M θ)))) :=
    (hdct.const_mul (1 / (q : ℝ))).congr'
      (Filter.eventually_atTop.mpr ⟨1, fun m hm => (hrew m hm).symm⟩)
  exact tendsto_nhds_unique ht1 ht2

/-- **Unconditional continuity of the Lyapunov exponent in energy:** for EVERY frequency `ω ∈ ℝ`
(rational or irrational) and every coupling `λ ∈ ℝ`, `E ↦ L(ω, λ, E)` is continuous on `ℝ`. -/
public theorem continuous_lyapunovExponent_energy (ω coupling : ℝ) :
    Continuous (fun E : ℝ => lyapunovExponent ω coupling E) := by
  by_cases hω : Irrational ω
  · exact continuous_lyapunovExponent_energy_of_irrational hω coupling
  · rw [Irrational, not_not] at hω
    obtain ⟨r, rfl⟩ := hω
    have hq : 1 ≤ r.den := r.pos
    have hrat : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
    have hfun : (fun E : ℝ => lyapunovExponent (r : ℝ) coupling E) =
        fun E : ℝ => (1 / (r.den : ℝ)) * ∫ θ in (0 : ℝ)..1,
          Real.log (sl2SpecRad
            (almostMathieuCocycle ((r.num : ℝ) / r.den) coupling θ E r.den)) := by
      funext E
      rw [hrat]
      exact lyapunovExponent_rat_eq_integral_log_sl2SpecRad r.num hq coupling E
    rw [hfun]
    have hjoint : Continuous fun p : ℝ × ℝ =>
        Real.log (sl2SpecRad
          (almostMathieuCocycle ((r.num : ℝ) / r.den) coupling p.2 p.1 r.den)) := by
      have hmap : Continuous fun p : ℝ × ℝ =>
          (((r.num : ℝ) / r.den), coupling, p.2, p.1) := by fun_prop
      have hcoc := (continuous_almostMathieuCocycle_joint r.den).comp hmap
      exact (continuous_sl2SpecRad.comp hcoc).log fun p => (sl2SpecRad_pos _).ne'
    exact continuous_const.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := MeasureTheory.volume)
        (f := fun E θ => Real.log (sl2SpecRad
          (almostMathieuCocycle ((r.num : ℝ) / r.den) coupling θ E r.den)))
        hjoint 0 1)

end RationalFormula

/-! ## Section 2: Trace–Chambers Identity for Rational Cocycles -/

section TraceChambers

private theorem det_sub_eq_prod_eigenvalues {q : ℕ} {A : Matrix (Fin q) (Fin q) ℂ}
    (hA : A.IsHermitian) (E : ℝ) :
    ((E : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - A).det =
      ∏ j : Fin (Fintype.card (Fin q)), ((E : ℂ) - (hA.eigenvalues₀ j : ℂ)) := by
  set U : Matrix (Fin q) (Fin q) ℂ := (hA.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℂ)
  set D : Matrix (Fin q) (Fin q) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  have hU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.prop
  have hspec : A = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hsub : (E : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - A =
      U * ((E : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - D) * star U := by
    rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU, hspec]
  rw [hsub, Matrix.det_mul, Matrix.det_mul, mul_comm U.det, mul_assoc, ← Matrix.det_mul, hU,
    Matrix.det_one, mul_one]
  have hdiag : (E : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - D =
      Matrix.diagonal (fun k : Fin q => (E : ℂ) - (hA.eigenvalues k : ℂ)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      smul_eq_mul, D, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    split_ifs <;> simp
  rw [hdiag, Matrix.det_diagonal]
  let e : Fin (Fintype.card (Fin q)) ≃ Fin q :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin q)))
  rw [← e.prod_comp]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Matrix.IsHermitian.eigenvalues, e]

private noncomputable def cocyclePoly (α coupling θ : ℝ) :
    ℕ → Matrix (Fin 2) (Fin 2) (Polynomial ℝ)
  | 0 => 1
  | n + 1 =>
    Matrix.of ![![Polynomial.X - Polynomial.C (almostMathieuPotential α coupling θ n), -1],
      ![1, 0]] * cocyclePoly α coupling θ n

private theorem eval_cocyclePoly (α coupling θ E : ℝ) :
    ∀ n : ℕ, (cocyclePoly α coupling θ n).map (Polynomial.eval E) =
      almostMathieuCocycle α coupling θ E n
  | 0 => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [cocyclePoly]
  | n + 1 => by
    have hev : (Polynomial.eval E : Polynomial ℝ → ℝ) = ⇑(Polynomial.evalRingHom E) := rfl
    rw [cocyclePoly, almostMathieuCocycle_succ, ← eval_cocyclePoly α coupling θ E n,
      hev, Matrix.map_mul]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [almostMathieuTransferMatrix]

private theorem cocyclePoly_deg_spec (α coupling θ : ℝ) :
    ∀ n : ℕ, 1 ≤ n →
      (cocyclePoly α coupling θ n 0 0).Monic ∧
      (cocyclePoly α coupling θ n 0 0).natDegree = n ∧
      (cocyclePoly α coupling θ n 0 1).degree < (n : WithBot ℕ) ∧
      (cocyclePoly α coupling θ n 1 0).degree < (n : WithBot ℕ) ∧
      (cocyclePoly α coupling θ n 1 1).degree < (n : WithBot ℕ) := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero =>
    have h1 : cocyclePoly α coupling θ 1 =
        Matrix.of ![![Polynomial.X - Polynomial.C (almostMathieuPotential α coupling θ 0), -1],
          ![1, 0]] := by
      simp [cocyclePoly]
    rw [zero_add, h1]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa using Polynomial.monic_X_sub_C (almostMathieuPotential α coupling θ 0)
    · simp
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Polynomial.degree_neg, Polynomial.degree_one]
      exact WithBot.coe_lt_coe.mpr (by omega)
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Polynomial.degree_one]
      exact WithBot.coe_lt_coe.mpr (by omega)
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe 1
  | succ k ih =>
    obtain ⟨hmon, hdeg, hd01, hd10, hd11⟩ := ih
    set M := cocyclePoly α coupling θ (k + 1)
    set L : Polynomial ℝ :=
      Polynomial.X - Polynomial.C (almostMathieuPotential α coupling θ ((k + 1 : ℕ) : ℤ))
    have hL_mon : L.Monic := Polynomial.monic_X_sub_C _
    have hL_deg : L.natDegree = 1 := Polynomial.natDegree_X_sub_C _
    have hL_d : L.degree = ((1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hL_mon.ne_zero, hL_deg]
    have hm00_d : (M 0 0).degree = ((k + 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]
    have hmul00_mon : (L * M 0 0).Monic := hL_mon.mul hmon
    have hmul00_deg : (L * M 0 0).natDegree = k + 2 := by
      rw [hL_mon.natDegree_mul hmon, hL_deg, hdeg]; omega
    have hmul00_d : (L * M 0 0).degree = ((k + 2 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hmul00_mon.ne_zero, hmul00_deg]
    have hlt_10 : (M 1 0).degree < (L * M 0 0).degree := by
      rw [hmul00_d]
      exact hd10.trans (by exact_mod_cast (by omega : k + 1 < k + 2))
    have h00_eq : cocyclePoly α coupling θ (k + 1 + 1) 0 0 = L * M 0 0 - M 1 0 := by
      rw [cocyclePoly, Matrix.mul_apply, Fin.sum_univ_two]
      simp [L, M, sub_eq_add_neg]
    have h01_eq : cocyclePoly α coupling θ (k + 1 + 1) 0 1 = L * M 0 1 - M 1 1 := by
      rw [cocyclePoly, Matrix.mul_apply, Fin.sum_univ_two]
      simp [L, M, sub_eq_add_neg]
    have h10_eq : cocyclePoly α coupling θ (k + 1 + 1) 1 0 = M 0 0 := by
      rw [cocyclePoly, Matrix.mul_apply, Fin.sum_univ_two]
      simp [M]
    have h11_eq : cocyclePoly α coupling θ (k + 1 + 1) 1 1 = M 0 1 := by
      rw [cocyclePoly, Matrix.mul_apply, Fin.sum_univ_two]
      simp [M]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [h00_eq]
      exact hmul00_mon.sub_of_left hlt_10
    · rw [h00_eq, Polynomial.natDegree_eq_of_degree_eq
        (Polynomial.degree_sub_eq_left_of_degree_lt hlt_10), hmul00_deg]
    · rw [h01_eq]
      refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
      · calc (L * M 0 1).degree ≤ L.degree + (M 0 1).degree := Polynomial.degree_mul_le _ _
          _ < ((1 : ℕ) : WithBot ℕ) + ((k + 1 : ℕ) : WithBot ℕ) := by
              rw [hL_d]; exact WithBot.add_lt_add_left (by simp) hd01
          _ = ((k + 1 + 1 : ℕ) : WithBot ℕ) := by
              exact_mod_cast (by omega : 1 + (k + 1) = k + 1 + 1)
      · exact hd11.trans (by exact_mod_cast (by omega : k + 1 < k + 1 + 1))
    · rw [h10_eq, hm00_d]
      exact_mod_cast (by omega : k + 1 < k + 1 + 1)
    · rw [h11_eq]
      exact hd01.trans (by exact_mod_cast (by omega : k + 1 < k + 1 + 1))

private def modFinQ (q : ℕ) [NeZero q] (n : ℤ) : Fin q :=
  ⟨(n % (q : ℤ)).toNat, by
    have hq : 0 < (q : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hnn : 0 ≤ n % (q : ℤ) := Int.emod_nonneg n hq.ne'
    have hlt : n % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos n hq
    omega⟩

private theorem modFinQ_add_one (q : ℕ) [NeZero q] (n : ℤ) :
    modFinQ q (n + 1) = modFinQ q n + 1 := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  ext
  simp only [modFinQ, Fin.val_add, Fin.val_one']
  have h1 : 0 ≤ n % (q : ℤ) := Int.emod_nonneg n hqZ.ne'
  have h2 : 0 ≤ (n + 1) % (q : ℤ) := Int.emod_nonneg (n + 1) hqZ.ne'
  have hmod : ((n + 1) % (q : ℤ)) = ((n % (q : ℤ)) + 1 % (q : ℤ)) % (q : ℤ) := by
    rw [Int.add_emod]
  have hcast : (((n % (q : ℤ)).toNat + 1 % q) % q : ℤ) =
      ((n % (q : ℤ)) + 1 % (q : ℤ)) % (q : ℤ) := by
    rw [Int.toNat_of_nonneg h1]
  zify [h2]
  rw [Int.toNat_of_nonneg h2, hmod, ← hcast]

private theorem modFinQ_sub_one (q : ℕ) [NeZero q] (n : ℤ) :
    modFinQ q (n - 1) = modFinQ q n - 1 := by
  have h := modFinQ_add_one q (n - 1)
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

private theorem modFinQ_add_q (q : ℕ) [NeZero q] (n : ℤ) :
    modFinQ q (n + (q : ℤ)) = modFinQ q n := by
  ext
  simp [modFinQ, Int.add_emod_right]

private theorem modFinQ_natCast (q : ℕ) [NeZero q] (j : Fin q) :
    modFinQ q (j : ℤ) = j := by
  ext
  simp only [modFinQ]
  have hlt : ((j : ℕ) : ℤ) < (q : ℤ) := by exact_mod_cast j.isLt
  have hnn : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := Nat.cast_nonneg _
  rw [Int.emod_eq_of_lt hnn hlt]
  exact Int.toNat_natCast j.val

private theorem cos_potential_modFinQ (q p : ℕ) [NeZero q] (θ : ℝ) (n : ℤ) :
    Real.cos (2 * Real.pi * (θ + (n : ℝ) * ((p : ℝ) / (q : ℝ)))) =
      Real.cos (2 * Real.pi * (θ + ((modFinQ q n : ℕ) : ℝ) * (p : ℝ) / (q : ℝ))) := by
  have hq : (0 : ℤ) < (q : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hnn : 0 ≤ n % (q : ℤ) := Int.emod_nonneg n hq.ne'
  have hdiv : n = (q : ℤ) * (n / (q : ℤ)) + (n % (q : ℤ)) := (Int.mul_ediv_add_emod n q).symm
  have hmod : ((modFinQ q n : ℕ) : ℤ) = n % (q : ℤ) := by
    simp only [modFinQ]
    exact Int.toNat_of_nonneg hnn
  have hdiff : (n : ℝ) = ((q : ℝ) * ((n / (q : ℤ) : ℤ) : ℝ)) + ((modFinQ q n : ℕ) : ℝ) := by
    exact_mod_cast (hmod ▸ hdiv)
  have harg : 2 * Real.pi * (θ + (n : ℝ) * ((p : ℝ) / (q : ℝ))) =
      2 * Real.pi * (θ + ((modFinQ q n : ℕ) : ℝ) * (p : ℝ) / (q : ℝ)) +
        (((n / (q : ℤ)) * (p : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hdiff]
    push_cast
    field_simp [hqR]
    ring
  rw [harg, Real.cos_add_int_mul_two_pi]

private theorem cocycle_mulVec_of_floquet_eigen (q p : ℕ) [NeZero q] (coupling θ κ E : ℝ)
    {v : Fin q → ℂ} (heig : floquetMatrix q p coupling θ κ *ᵥ v = (E : ℂ) • v) :
    let u : ℤ → ℂ := fun n =>
      Complex.exp (2 * Real.pi * I * (n : ℂ) * (κ : ℂ)) * v (modFinQ q n)
    ∀ k : ℕ, ((almostMathieuCocycle ((p : ℝ) / q) coupling θ E k).map Complex.ofReal) *ᵥ
      ![u 0, u (-1)] = ![u (k : ℤ), u ((k : ℤ) - 1)] := by
  intro u
  have hrec : ∀ n : ℤ,
      u (n + 1) + u (n - 1) +
        (almostMathieuPotential ((p : ℝ) / q) coupling θ n : ℂ) * u n = (E : ℂ) * u n := by
    intro n
    set j := modFinQ q n
    have hj_row := congrFun heig j
    simp only [Matrix.mulVec, dotProduct, floquetMatrix, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, add_mul, Finset.sum_add_distrib] at hj_row
    have hs1 : ∑ k : Fin q,
        (if j = k then
          ((2 * coupling * Real.cos (2 * Real.pi * (θ + ((j : ℕ) : ℝ) * p / q)) : ℝ) : ℂ)
        else 0) * v k =
        ((2 * coupling * Real.cos (2 * Real.pi * (θ + ((j : ℕ) : ℝ) * p / q)) : ℝ) : ℂ) * v j := by
      simp [ite_mul, zero_mul]
    have hs2 : ∑ k : Fin q,
        (if k = j + 1 then Complex.exp (2 * Real.pi * I * κ) else 0) * v k =
        Complex.exp (2 * Real.pi * I * κ) * v (j + 1) := by
      simp [ite_mul, zero_mul]
    have hs3 : ∑ k : Fin q,
        (if k = j - 1 then Complex.exp (-(2 * Real.pi * I * κ)) else 0) * v k =
        Complex.exp (-(2 * Real.pi * I * κ)) * v (j - 1) := by
      simp [ite_mul, zero_mul]
    rw [hs1, hs2, hs3] at hj_row
    have hexp_p : Complex.exp (2 * Real.pi * I * ((n + 1 : ℤ) : ℂ) * (κ : ℂ)) =
        Complex.exp (2 * Real.pi * I * (n : ℂ) * (κ : ℂ)) * Complex.exp (2 * Real.pi * I * κ) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp_m : Complex.exp (2 * Real.pi * I * ((n - 1 : ℤ) : ℂ) * (κ : ℂ)) =
        Complex.exp (2 * Real.pi * I * (n : ℂ) * (κ : ℂ)) *
          Complex.exp (-(2 * Real.pi * I * κ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hV : (almostMathieuPotential ((p : ℝ) / q) coupling θ n : ℂ) =
        ((2 * coupling * Real.cos (2 * Real.pi * (θ + ((j : ℕ) : ℝ) * p / q)) : ℝ) : ℂ) := by
      simp only [almostMathieuPotential]
      congr 2
      exact cos_potential_modFinQ q p θ n
    simp only [u, modFinQ_add_one, modFinQ_sub_one, hexp_p, hexp_m, hV]
    linear_combination Complex.exp (2 * Real.pi * I * (n : ℂ) * (κ : ℂ)) * hj_row
  have hmap_mul : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ,
      (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
    fun A B => Matrix.map_mul (f := Complex.ofRealHom)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [almostMathieuCocycle_succ, hmap_mul, ← Matrix.mulVec_mulVec, ih]
    ext i
    fin_cases i
    · have h0 : ((almostMathieuTransferMatrix ((p : ℝ) / q) coupling θ E (k : ℤ)).map
            Complex.ofReal *ᵥ ![u k, u ((k : ℤ) - 1)]) 0 =
          ((E - almostMathieuPotential ((p : ℝ) / q) coupling θ (k : ℤ) : ℝ) : ℂ) * u (k : ℤ) +
            (-1 : ℂ) * u ((k : ℤ) - 1) := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, almostMathieuTransferMatrix]
      change ((almostMathieuTransferMatrix ((p : ℝ) / q) coupling θ E (k : ℤ)).map
            Complex.ofReal *ᵥ ![u k, u ((k : ℤ) - 1)]) 0 = u ((k + 1 : ℕ) : ℤ)
      rw [h0, Complex.ofReal_sub, Nat.cast_add, Nat.cast_one]
      linear_combination -(hrec (k : ℤ))
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, almostMathieuTransferMatrix]

/-- **Trace–Chambers Identity:** for every `q ≥ 1` (`[NeZero q]`), `p.Coprime q`, and all real
`coupling, θ, E`, the trace of the `q`-step rational transfer cocycle equals
`chambersQReal q p coupling E - 2 * coupling ^ q * cos(2π q θ)`. -/
public theorem trace_almostMathieuCocycle_eq_chambersQReal (q p : ℕ) [NeZero q]
    (hpq : p.Coprime q) (coupling θ E : ℝ) :
    (almostMathieuCocycle ((p : ℝ) / q) coupling θ E q).trace =
      chambersQReal q p coupling E - 2 * coupling ^ q * Real.cos (2 * Real.pi * q * θ) := by
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hqpos.ne'
  set κ : ℝ := 1 / (4 * (q : ℝ))
  set H : Matrix (Fin q) (Fin q) ℂ := floquetMatrix q p coupling θ κ
  have hH : H.IsHermitian := isHermitian_floquetMatrix q p coupling θ κ
  set μ : Fin (Fintype.card (Fin q)) → ℝ := hH.eigenvalues₀
  -- Step 1: `chambersQReal E - 2 λ^q cos(2π q θ) = ∏ j, (E - μ j)`.
  have hQ_prod : ∀ E' : ℝ,
      chambersQReal q p coupling E' - 2 * coupling ^ q * Real.cos (2 * Real.pi * q * θ) =
        ∏ j : Fin (Fintype.card (Fin q)), (E' - μ j) := by
    intro E'
    have hcos_κ : Real.cos (2 * Real.pi * (q : ℝ) * κ) = 0 := by
      have harg : 2 * Real.pi * (q : ℝ) * κ = Real.pi / 2 := by
        dsimp only [κ]; field_simp [hqR]; ring
      rw [harg, Real.cos_pi_div_two]
    have hch := chambers_formula q p hpq coupling θ κ (E' : ℂ)
    rw [chambersQ_ofReal_eq_chambersQReal hpq, hcos_κ, Complex.ofReal_zero, mul_zero, sub_zero,
      det_sub_eq_prod_eigenvalues hH E'] at hch
    have hC : ((chambersQReal q p coupling E' -
        2 * coupling ^ q * Real.cos (2 * Real.pi * q * θ) : ℝ) : ℂ) =
        ((∏ j : Fin (Fintype.card (Fin q)), (E' - μ j) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_ofNat, Complex.ofReal_prod]
      exact hch.symm
    exact_mod_cast hC
  -- Step 2: every eigenvector `v` of `H` at eigenvalue `E'` gives Bloch vector `w = ![u 0, u (-1)]`
  -- with `(A^{(q)}.map ofReal) *ᵥ w = I • w`, and `w = 0 → v = 0`.
  have hbloch : ∀ (E' : ℝ) (v : Fin q → ℂ), H *ᵥ v = (E' : ℂ) • v →
      let w : Fin 2 → ℂ := ![v (modFinQ q 0),
        Complex.exp (2 * Real.pi * I * (-1 : ℂ) * (κ : ℂ)) * v (modFinQ q (-1))]
      ((almostMathieuCocycle ((p : ℝ) / q) coupling θ E' q).map Complex.ofReal) *ᵥ w = I • w ∧
        (w = 0 → v = 0) := by
    intro E' v heig w
    let u : ℤ → ℂ := fun n =>
      Complex.exp (2 * Real.pi * I * (n : ℂ) * (κ : ℂ)) * v (modFinQ q n)
    have hw_eq : w = ![u 0, u (-1)] := by
      ext i; fin_cases i <;> simp [w, u]
    have hrec := cocycle_mulVec_of_floquet_eigen q p coupling θ κ E' heig
    have hexp_q : Complex.exp (2 * Real.pi * I * (q : ℂ) * (κ : ℂ)) = I := by
      have harg : 2 * Real.pi * I * (q : ℂ) * (κ : ℂ) = (Real.pi : ℂ) / 2 * I := by
        dsimp only [κ]
        have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
        push_cast
        field_simp [hqC]
        ring
      rw [harg, Complex.exp_pi_div_two_mul_I]
    have hu_shift : ∀ n : ℤ, u (n + (q : ℤ)) = I * u n := by
      intro n
      dsimp only [u]
      rw [modFinQ_add_q, show 2 * Real.pi * I * ((n + (q : ℤ) : ℤ) : ℂ) * (κ : ℂ) =
        2 * Real.pi * I * (q : ℂ) * (κ : ℂ) + 2 * Real.pi * I * (n : ℂ) * (κ : ℂ) by
          push_cast; ring, Complex.exp_add, hexp_q, mul_assoc]
    refine ⟨?_, ?_⟩
    · rw [hw_eq, hrec q]
      ext i
      fin_cases i
      · simpa [u] using hu_shift 0
      · have h1 := hu_shift (-1)
        simpa [u, show (-1 : ℤ) + (q : ℤ) = (q : ℤ) - 1 by omega] using h1
    · intro hw0
      rw [hw_eq] at hw0
      ext j
      have hj := hrec j.1
      rw [hw0, Matrix.mulVec_zero] at hj
      have h0 : u (j.1 : ℤ) = 0 := by
        have := congrFun hj 0
        simp only [Matrix.cons_val_zero, Pi.zero_apply] at this
        exact this.symm
      dsimp only [u] at h0
      rw [modFinQ_natCast] at h0
      exact (mul_eq_zero.mp h0).resolve_left (Complex.exp_ne_zero _)
  -- Step 3: at every eigenvalue `μ j`, `tr (A^{(q)}(μ j)) = 0`.
  let e : Fin (Fintype.card (Fin q)) ≃ Fin q :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin q)))
  have htr_zero : ∀ j : Fin (Fintype.card (Fin q)),
      (almostMathieuCocycle ((p : ℝ) / q) coupling θ (μ j) q).trace = 0 := by
    intro j
    set v : Fin q → ℂ := (hH.eigenvectorBasis (e j) : Fin q → ℂ)
    have hv0 : v ≠ 0 := by
      intro h0
      have hnorm := hH.eigenvectorBasis.orthonormal.1 (e j)
      have hzero : hH.eigenvectorBasis (e j) = 0 := by
        ext i; exact congrFun h0 i
      rw [hzero, norm_zero] at hnorm
      norm_num at hnorm
    have heig : H *ᵥ v = (μ j : ℂ) • v := by
      have h := hH.mulVec_eigenvectorBasis (e j)
      have hμ : hH.eigenvalues (e j) = μ j := by
        simp [Matrix.IsHermitian.eigenvalues, μ, e]
      simpa [Complex.real_smul, hμ] using h
    obtain ⟨hMw, hwinj⟩ := hbloch (μ j) v heig
    set A := almostMathieuCocycle ((p : ℝ) / q) coupling θ (μ j) q
    set M := A.map Complex.ofReal
    set w : Fin 2 → ℂ := ![v (modFinQ q 0),
      Complex.exp (2 * Real.pi * I * (-1 : ℂ) * (κ : ℂ)) * v (modFinQ q (-1))]
    have hw0 : w ≠ 0 := fun h0 => hv0 (hwinj h0)
    have hch : M ^ 2 = (A.trace : ℂ) • M - 1 := by
      have h := cayley_hamilton_of_det_eq_one
        (det_almostMathieuCocycle ((p : ℝ) / q) coupling θ (μ j) q)
      have hmap := congrArg (Matrix.map · Complex.ofRealHom) h
      have hM : M = A.map Complex.ofRealHom := rfl
      rw [hM]
      simpa [sq, Matrix.map_mul, Matrix.map_sub, Matrix.map_smul, Matrix.map_one] using hmap
    have hact : ((A.trace : ℂ) * I) • w = 0 := by
      have h1 : (M ^ 2) *ᵥ w = (-1 : ℂ) • w := by
        rw [sq, ← Matrix.mulVec_mulVec, hMw, Matrix.mulVec_smul, hMw, smul_smul, Complex.I_mul_I]
      have h2 : ((A.trace : ℂ) • M - 1) *ᵥ w = ((A.trace : ℂ) * I - 1) • w := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hMw, smul_smul, sub_smul,
          one_smul]
      rw [hch] at h1
      have h3 : ((A.trace : ℂ) * I - 1) • w = (-1 : ℂ) • w := h2.symm.trans h1
      have h4 : (((A.trace : ℂ) * I - 1) - (-1 : ℂ)) • w = 0 := by
        rw [sub_smul, h3, sub_self]
      simpa using h4
    have hsc : (A.trace : ℂ) * I = 0 := (smul_eq_zero.mp hact).resolve_right hw0
    have htrC : (A.trace : ℂ) = 0 := (mul_eq_zero.mp hsc).resolve_right Complex.I_ne_zero
    exact_mod_cast htrC
  -- Step 4: the eigenvalues `μ j` are pairwise distinct (`Function.Injective μ`).
  have hμ_inj : Function.Injective μ := by
    intro j₁ j₂ heq
    by_contra hne
    set E' := μ j₁
    set v₁ : Fin q → ℂ := (hH.eigenvectorBasis (e j₁) : Fin q → ℂ)
    set v₂ : Fin q → ℂ := (hH.eigenvectorBasis (e j₂) : Fin q → ℂ)
    have he1 : H *ᵥ v₁ = (E' : ℂ) • v₁ := by
      have h := hH.mulVec_eigenvectorBasis (e j₁)
      have hμ : hH.eigenvalues (e j₁) = E' := by simp [Matrix.IsHermitian.eigenvalues, E', μ, e]
      simpa [Complex.real_smul, hμ] using h
    have he2 : H *ᵥ v₂ = (E' : ℂ) • v₂ := by
      have h := hH.mulVec_eigenvectorBasis (e j₂)
      have hμ : hH.eigenvalues (e j₂) = E' := by
        simp [Matrix.IsHermitian.eigenvalues, E', μ, e, heq]
      simpa [Complex.real_smul, hμ] using h
    obtain ⟨hMw1, _⟩ := hbloch E' v₁ he1
    obtain ⟨hMw2, _⟩ := hbloch E' v₂ he2
    set w₁ : Fin 2 → ℂ := ![v₁ (modFinQ q 0),
      Complex.exp (2 * Real.pi * I * (-1 : ℂ) * (κ : ℂ)) * v₁ (modFinQ q (-1))]
    set w₂ : Fin 2 → ℂ := ![v₂ (modFinQ q 0),
      Complex.exp (2 * Real.pi * I * (-1 : ℂ) * (κ : ℂ)) * v₂ (modFinQ q (-1))]
    have hw_li : ∀ c₁ c₂ : ℂ, c₁ • w₁ + c₂ • w₂ = 0 → c₁ = 0 ∧ c₂ = 0 := by
      intro c₁ c₂ hcomb
      have he_c : H *ᵥ (c₁ • v₁ + c₂ • v₂) = (E' : ℂ) • (c₁ • v₁ + c₂ • v₂) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, he1, he2, smul_add,
          smul_comm c₁, smul_comm c₂]
      have hwc : ![ (c₁ • v₁ + c₂ • v₂) (modFinQ q 0),
          Complex.exp (2 * Real.pi * I * (-1 : ℂ) * (κ : ℂ)) *
            (c₁ • v₁ + c₂ • v₂) (modFinQ q (-1)) ] = 0 := by
        ext i
        fin_cases i
        · have h0 := congrFun hcomb 0
          simpa [w₁, w₂] using h0
        · have h1 := congrFun hcomb 1
          change Complex.exp (2 * Real.pi * I * (-1 : ℂ) * (κ : ℂ)) *
              (c₁ • v₁ + c₂ • v₂) (modFinQ q (-1)) = 0
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w₁, w₂,
            Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1 ⊢
          linear_combination h1
      have hv0 : c₁ • v₁ + c₂ • v₂ = 0 := (hbloch E' (c₁ • v₁ + c₂ • v₂) he_c).2 hwc
      have hlp : c₁ • hH.eigenvectorBasis (e j₁) + c₂ • hH.eigenvectorBasis (e j₂) = 0 := by
        ext i; exact congrFun hv0 i
      have hne_e : e j₁ ≠ e j₂ := fun h => hne (e.injective h)
      have horth := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal
      have hc1 : c₁ = 0 := by
        have hi := congrArg (inner ℂ (hH.eigenvectorBasis (e j₁))) hlp
        simp only [inner_add_right, inner_smul_right, inner_zero_right, horth,
          ↓reduceIte, hne_e, mul_one, mul_zero, add_zero] at hi
        exact hi
      have hc2 : c₂ = 0 := by
        have hi := congrArg (inner ℂ (hH.eigenvectorBasis (e j₂))) hlp
        simp only [inner_add_right, inner_smul_right, inner_zero_right, horth,
          ↓reduceIte, hne_e.symm, mul_one, mul_zero, zero_add] at hi
        exact hi
      exact ⟨hc1, hc2⟩
    set W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of (fun r c => if c = 0 then w₁ r else w₂ r)
    have hWdet : W.det ≠ 0 := by
      intro h0
      rw [Matrix.det_fin_two] at h0
      simp only [W, Matrix.of_apply, ↓reduceIte, one_ne_zero] at h0
      by_cases hw10 : w₁ 0 = 0
      · by_cases hw20 : w₂ 0 = 0
        · have hcomb : w₂ 1 • w₁ + (-w₁ 1) • w₂ = 0 := by
            ext i; fin_cases i
            · simp [hw10, hw20]
            · simp; ring
          obtain ⟨h21, h11⟩ := hw_li (w₂ 1) (-w₁ 1) hcomb
          have hw1_zero : w₁ = 0 := by
            ext i; fin_cases i
            · exact hw10
            · exact neg_eq_zero.mp h11
          exact one_ne_zero (hw_li 1 0 (by simp [hw1_zero])).1
        · have h11 : w₁ 1 = 0 := by
            rw [hw10, zero_mul, zero_sub, neg_eq_zero] at h0
            exact (mul_eq_zero.mp h0).resolve_left hw20
          have hw1_zero : w₁ = 0 := by ext i; fin_cases i <;> assumption
          exact one_ne_zero (hw_li 1 0 (by simp [hw1_zero])).1
      · have hcomb : w₂ 0 • w₁ + (-w₁ 0) • w₂ = 0 := by
          ext i; fin_cases i
          · simp; ring
          · change w₂ 0 * w₁ 1 + (-w₁ 0) * w₂ 1 = 0
            linear_combination -h0
        exact hw10 (neg_eq_zero.mp (hw_li (w₂ 0) (-w₁ 0) hcomb).2)
    set M := (almostMathieuCocycle ((p : ℝ) / q) coupling θ E' q).map Complex.ofReal
    have hMW : M * W = I • W := by
      ext r c
      fin_cases c
      · have hr := congrFun hMw1 r
        simpa [W, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hr
      · have hr := congrFun hMw2 r
        simpa [W, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hr
    have hdet_eq := congrArg Matrix.det hMW
    rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, Complex.I_sq] at hdet_eq
    have hMdet : M.det = 1 := by
      change (Complex.ofRealHom.mapMatrix
        (almostMathieuCocycle ((p : ℝ) / q) coupling θ E' q)).det = 1
      rw [← RingHom.map_det, det_almostMathieuCocycle, map_one]
    rw [hMdet, one_mul] at hdet_eq
    have h2W : (2 : ℂ) * W.det = 0 := by linear_combination hdet_eq
    exact hWdet ((mul_eq_zero.mp h2W).resolve_left (by norm_num))
  -- Step 5: compare the two monic degree-`q` real polynomials `trPoly` and `qPoly`.
  set trPoly : Polynomial ℝ :=
    cocyclePoly ((p : ℝ) / q) coupling θ q 0 0 + cocyclePoly ((p : ℝ) / q) coupling θ q 1 1
  set qPoly : Polynomial ℝ :=
    ∏ j : Fin (Fintype.card (Fin q)), (Polynomial.X - Polynomial.C (μ j))
  obtain ⟨hmon00, hdeg00, _, _, hd11⟩ := cocyclePoly_deg_spec ((p : ℝ) / q) coupling θ q hqpos
  have hlt11 : (cocyclePoly ((p : ℝ) / q) coupling θ q 1 1).degree <
      (cocyclePoly ((p : ℝ) / q) coupling θ q 0 0).degree := by
    rw [Polynomial.degree_eq_natDegree hmon00.ne_zero, hdeg00]
    exact hd11
  have htr_mon : trPoly.Monic := hmon00.add_of_left hlt11
  have htr_deg : trPoly.natDegree = q := by
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt11, hdeg00]
  have hq_mon : qPoly.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (μ j)
  have hq_deg : qPoly.natDegree = q := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (μ j)]
    simp
  have hdiff_zero : trPoly - qPoly = 0 := by
    by_contra hne
    have hdeg_lt : (trPoly - qPoly).natDegree < q := by
      have hlt := Polynomial.degree_sub_lt_left (p := trPoly) (q := qPoly) (by
        rw [Polynomial.degree_eq_natDegree htr_mon.ne_zero,
          Polynomial.degree_eq_natDegree hq_mon.ne_zero, htr_deg, hq_deg])
        htr_mon.ne_zero (by rw [htr_mon.leadingCoeff, hq_mon.leadingCoeff])
      rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree htr_mon.ne_zero,
        htr_deg] at hlt
      exact WithBot.coe_lt_coe.mp hlt
    have hroots : ∀ j : Fin (Fintype.card (Fin q)),
        μ j ∈ (trPoly - qPoly).roots.toFinset := by
      intro j
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
        Polynomial.eval_sub]
      have h1 : trPoly.eval (μ j) = 0 := by
        have hev := eval_cocyclePoly ((p : ℝ) / q) coupling θ (μ j) q
        have h00 := congrFun (congrFun hev 0) 0
        have h11 := congrFun (congrFun hev 1) 1
        simp only [Matrix.map_apply] at h00 h11
        have htr := htr_zero j
        rw [Matrix.trace_fin_two] at htr
        dsimp only [trPoly]
        rw [Polynomial.eval_add, h00, h11, htr]
      have h2 : qPoly.eval (μ j) = 0 := by
        dsimp only [qPoly]
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
      rw [h1, h2, sub_self]
    have hsub : Finset.univ.image μ ⊆ (trPoly - qPoly).roots.toFinset := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact hroots j
    have hcard1 : q = (Finset.univ.image μ).card := by
      rw [Finset.card_image_of_injective _ hμ_inj, Finset.card_univ, Fintype.card_fin,
        Fintype.card_fin]
    have hcard2 : (trPoly - qPoly).roots.toFinset.card ≤ (trPoly - qPoly).natDegree :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
    have hcard_le := Finset.card_le_card hsub
    omega
  have hpoly_eq : trPoly = qPoly := sub_eq_zero.mp hdiff_zero
  have hev_eq := congrArg (Polynomial.eval E) hpoly_eq
  have htr_ev : trPoly.eval E = (almostMathieuCocycle ((p : ℝ) / q) coupling θ E q).trace := by
    have hev := eval_cocyclePoly ((p : ℝ) / q) coupling θ E q
    have h00 := congrFun (congrFun hev 0) 0
    have h11 := congrFun (congrFun hev 1) 1
    simp only [Matrix.map_apply] at h00 h11
    rw [Matrix.trace_fin_two]
    dsimp only [trPoly]
    rw [Polynomial.eval_add, h00, h11]
  have hq_ev : qPoly.eval E = ∏ j : Fin (Fintype.card (Fin q)), (E - μ j) := by
    dsimp only [qPoly]; simp [Polynomial.eval_prod]
  rw [← htr_ev, hev_eq, hq_ev, ← hQ_prod E]

end TraceChambers

/-! ## Section 3: Bourgain–Jitomirskaya (2002) Corollary 2 (`L = max(0, log |λ|)` on Spectrum) -/

section SpectrumLyapunov

private theorem almostMathieuPotential_add_int_freq (α coupling θ : ℝ) (k : ℤ) (n : ℤ) :
    almostMathieuPotential (α + k) coupling θ n = almostMathieuPotential α coupling θ n := by
  simp only [almostMathieuPotential]
  congr 1
  rw [show 2 * Real.pi * (θ + (n : ℝ) * (α + (k : ℝ))) =
      2 * Real.pi * (θ + (n : ℝ) * α) + ((n * k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.cos_add_int_mul_two_pi]

private theorem almostMathieuCLM_add_int_freq (α coupling θ : ℝ) (k : ℤ) :
    almostMathieuCLM (α + k) coupling θ = almostMathieuCLM α coupling θ := by
  ext u n
  simp only [almostMathieuCLM_apply]
  have hV := almostMathieuPotential_add_int_freq α coupling θ k n
  simp only [almostMathieuPotential] at hV
  rw [hV]

private theorem almostMathieuCocycle_add_int_freq (α coupling θ E : ℝ) (k : ℤ) (N : ℕ) :
    almostMathieuCocycle (α + k) coupling θ E N = almostMathieuCocycle α coupling θ E N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [almostMathieuCocycle_succ, ih, almostMathieuTransferMatrix,
      almostMathieuPotential_add_int_freq]

/-- Frequency periodicity of the Lyapunov exponent: `L(α + k, λ, E) = L(α, λ, E)` for `k ∈ ℤ`. -/
public theorem lyapunovExponent_add_int_freq (α coupling E : ℝ) (k : ℤ) :
    lyapunovExponent (α + k) coupling E = lyapunovExponent α coupling E := by
  simp only [lyapunovExponent, lyapunovSum, almostMathieuCocycle_add_int_freq]

/-- Evenness of the Lyapunov exponent in coupling: `L(α, -λ, E) = L(α, λ, E)`. -/
public theorem lyapunovExponent_neg_coupling (α coupling E : ℝ) :
    lyapunovExponent α (-coupling) E = lyapunovExponent α coupling E := by
  have hcoc : ∀ (θ : ℝ) (N : ℕ),
      almostMathieuCocycle α (-coupling) θ E N =
        almostMathieuCocycle α coupling (θ + 1 / 2) E N := by
    intro θ N
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [almostMathieuCocycle_succ, almostMathieuCocycle_succ, ih]
      congr 1
      simp only [almostMathieuTransferMatrix, almostMathieuPotential, Int.cast_natCast]
      have hcos : Real.cos (2 * Real.pi * (θ + 1 / 2 + (N : ℝ) * α)) =
          -Real.cos (2 * Real.pi * (θ + (N : ℝ) * α)) := by
        rw [show 2 * Real.pi * (θ + 1 / 2 + (N : ℝ) * α) =
          2 * Real.pi * (θ + (N : ℝ) * α) + Real.pi by ring, Real.cos_add_pi]
      rw [hcos]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
  have hsum : ∀ N : ℕ, lyapunovSum α (-coupling) E N = lyapunovSum α coupling E N := fun N => by
    unfold lyapunovSum
    simp_rw [hcoc _ N]
    exact integral_log_norm_almostMathieuCocycle_add α coupling E (1 / 2) N
  simp only [lyapunovExponent, hsum]

private theorem lyapunovExponent_eq_max_log_of_mem_spectrum_pos {α : ℝ} (hα : Irrational α)
    {coupling : ℝ} (hc : 0 < coupling) (θ E : ℝ)
    (hE : (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM α coupling θ)) :
    lyapunovExponent α coupling E = max 0 (Real.log coupling) := by
  -- Shift `α` into `(0, 1)` so all Dirichlet numerators are positive natural numbers.
  set k : ℤ := ⌊α⌋
  set α₁ : ℝ := Int.fract α
  have hα_eq : α₁ + k = α := Int.fract_add_floor α
  have hα₁_irr : Irrational α₁ := by
    have hα₁_eq : α₁ = α - (k : ℝ) := rfl
    rw [hα₁_eq]
    exact hα.sub_intCast k
  have hα₁_pos : 0 < α₁ := lt_of_le_of_ne (Int.fract_nonneg α) fun h0 =>
    hα₁_irr ⟨0, by simpa using h0⟩
  have hα₁_lt1 : α₁ < 1 := Int.fract_lt_one α
  have hE₁ : (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM α₁ coupling θ) := by
    rwa [← hα_eq, almostMathieuCLM_add_int_freq] at hE
  have hL_eq : lyapunovExponent α coupling E = lyapunovExponent α₁ coupling E := by
    rw [← hα_eq, lyapunovExponent_add_int_freq]
  rw [hL_eq]
  have hge : max 0 (Real.log coupling) ≤ lyapunovExponent α₁ coupling E := by
    simpa [abs_of_pos hc] using lyapunovExponent_ge_max_log α₁ coupling E
  refine le_antisymm ?_ hge
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hcont := Metric.continuousAt_iff.mp
    (continuousAt_lyapunovExponent_joint_of_irrational hα₁_irr coupling E) (ε / 2) (by positivity)
  obtain ⟨δ, hδ, hball⟩ := hcont
  set C_H : ℝ := 10 + 8 * Real.pi * |coupling|
  have hCH_pos : 0 < C_H := by positivity
  set Q_min : ℕ := max 2 (max (Nat.ceil (2 / α₁) + 1)
    (max (Nat.ceil (1 / δ) + 1)
      (max (Nat.ceil (C_H / δ) + 1) (Nat.ceil (Real.log 6 / (ε / 2)) + 1))))
  obtain ⟨a, q, hq_ge, hq1, hcop, happ⟩ := exists_coprime_rat_approx_ge hα₁_irr Q_min
  have hq2 : 2 ≤ q := le_trans (le_max_left _ _) hq_ge
  have : NeZero q := ⟨by omega⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_α : 2 / α₁ < (q : ℝ) := by
    have h1 : Nat.ceil (2 / α₁) + 1 ≤ q :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hq_ge
    have h2 : (Nat.ceil (2 / α₁) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast h1
    linarith only [h2, Nat.le_ceil (2 / α₁)]
  have hq_δ : 1 / δ < (q : ℝ) := by
    have h1 : Nat.ceil (1 / δ) + 1 ≤ q :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hq_ge
    have h2 : (Nat.ceil (1 / δ) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast h1
    linarith only [h2, Nat.le_ceil (1 / δ)]
  have hq_H : C_H / δ < (q : ℝ) := by
    have h1 : Nat.ceil (C_H / δ) + 1 ≤ q :=
      le_trans (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hq_ge
    have h2 : (Nat.ceil (C_H / δ) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast h1
    linarith only [h2, Nat.le_ceil (C_H / δ)]
  have hq_ε : Real.log 6 / (ε / 2) < (q : ℝ) := by
    have h1 : Nat.ceil (Real.log 6 / (ε / 2)) + 1 ≤ q :=
      le_trans (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hq_ge
    have h2 : (Nat.ceil (Real.log 6 / (ε / 2)) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast h1
    linarith only [h2, Nat.le_ceil (Real.log 6 / (ε / 2))]
  -- Since `|α₁ - a / q| < 1 / q² ≤ 1 / q < α₁ / 2`, we have `0 < a`.
  have ha_pos : 0 < a := by
    have h1 : 1 / (q : ℝ) ^ 2 ≤ 1 / (q : ℝ) := by
      gcongr; nlinarith only [hqpos, (by exact_mod_cast hq1 : (1 : ℝ) ≤ (q : ℝ))]
    have h2 : 1 / (q : ℝ) < α₁ / 2 := by
      rw [div_lt_div_iff₀ hqpos (by norm_num)]
      have h := (div_lt_iff₀ hα₁_pos).mp hq_α
      linarith only [h]
    have h3 : (a : ℝ) / (q : ℝ) > 0 := by
      have habs := (abs_lt.mp happ).2
      linarith only [habs, h1, h2, hα₁_pos]
    have haR : (0 : ℝ) < (a : ℝ) := by
      have := mul_pos h3 hqpos
      rwa [div_mul_cancel₀ _ hqpos.ne'] at this
    exact_mod_cast haR
  set p : ℕ := a.toNat
  have hp_cast : (p : ℤ) = a := Int.toNat_of_nonneg ha_pos.le
  have hp_real : (p : ℝ) = (a : ℝ) := by exact_mod_cast hp_cast
  have hpq : p.Coprime q := by
    rw [Nat.Coprime]
    have habs : a.natAbs = p := by omega
    simpa [Int.gcd, habs] using hcop
  -- Transfer `E` to a rational spectral point `w` at `p / q` via 1/2-Hölder continuity.
  obtain ⟨θ', w, hw_spec, hdist_w⟩ :=
    exists_phase_mem_spectrum_dist_le_holder α₁ ((p : ℝ) / q) coupling θ hE₁
  have hw_im : w.im = 0 :=
    (isSelfAdjoint_almostMathieuCLM _ _ _).im_eq_zero_of_mem_spectrum hw_spec
  have hw_eq : w = (w.re : ℂ) := Complex.ext rfl (by simpa using hw_im)
  have hQ_bd : |chambersQReal q p coupling w.re| ≤ 2 * coupling ^ q + 2 :=
    abs_chambersQReal_le_of_mem_spectrum hq2 hpq hc θ' w.re (hw_eq ▸ hw_spec)
  -- Bound `lyapunovExponent (p / q) coupling w.re ≤ max 0 (log coupling) + log 6 / q`.
  have hL_rat : lyapunovExponent ((p : ℝ) / q) coupling w.re ≤
      max 0 (Real.log coupling) + Real.log 6 / (q : ℝ) := by
    rw [show ((p : ℝ) / q) = (((p : ℤ) : ℝ) / q) by simp]
    rw [lyapunovExponent_rat_eq_integral_log_sl2SpecRad (p : ℤ) hq1 coupling w.re]
    have hpt : ∀ x : ℝ,
        Real.log (sl2SpecRad (almostMathieuCocycle (((p : ℤ) : ℝ) / q) coupling x w.re q)) ≤
          Real.log 6 + (q : ℝ) * max 0 (Real.log coupling) := by
      intro x
      set M := max 1 coupling
      have hM1 : 1 ≤ M := le_max_left _ _
      have hMpos : 0 < M := zero_lt_one.trans_le hM1
      have htr : |(almostMathieuCocycle ((p : ℝ) / q) coupling x w.re q).trace| ≤
          6 * M ^ q := by
        rw [trace_almostMathieuCocycle_eq_chambersQReal q p hpq coupling x w.re]
        have hcos : |Real.cos (2 * Real.pi * (q : ℝ) * x)| ≤ 1 := Real.abs_cos_le_one _
        have htri : |chambersQReal q p coupling w.re -
              2 * coupling ^ q * Real.cos (2 * Real.pi * (q : ℝ) * x)| ≤
            |chambersQReal q p coupling w.re| + 2 * coupling ^ q := by
          have h1 := abs_sub (chambersQReal q p coupling w.re)
            (2 * coupling ^ q * Real.cos (2 * Real.pi * (q : ℝ) * x))
          have h2 : |2 * coupling ^ q * Real.cos (2 * Real.pi * (q : ℝ) * x)| ≤
              2 * coupling ^ q := by
            rw [abs_mul, abs_of_pos (by positivity)]
            calc 2 * coupling ^ q * |Real.cos _| ≤ 2 * coupling ^ q * 1 := by gcongr
              _ = 2 * coupling ^ q := mul_one _
          linarith only [h1, h2]
        have hcM : coupling ^ q ≤ M ^ q := pow_le_pow_left₀ hc.le (le_max_right _ _) q
        have h1M : (1 : ℝ) ≤ M ^ q := one_le_pow₀ hM1
        linarith only [htri, hQ_bd, hcM, h1M]
      have hrad : sl2SpecRad (almostMathieuCocycle (((p : ℤ) : ℝ) / q) coupling x w.re q) ≤
          6 * M ^ q := by
        refine (sl2SpecRad_le_max _).trans (max_le ?_ (by simpa using htr))
        have h1M : (1 : ℝ) ≤ M ^ q := one_le_pow₀ hM1
        linarith only [h1M]
      have hlog := Real.log_le_log (sl2SpecRad_pos _) hrad
      rw [Real.log_mul (by norm_num) (pow_pos hMpos q).ne', Real.log_pow] at hlog
      have hlogM : Real.log M = max 0 (Real.log coupling) := by
        rcases le_or_gt 1 coupling with hc1 | hc1
        · rw [show M = coupling from max_eq_right hc1, max_eq_right (Real.log_nonneg hc1)]
        · rw [show M = 1 from max_eq_left hc1.le, Real.log_one,
            max_eq_left (Real.log_nonpos hc.le hc1.le)]
      rwa [hlogM] at hlog
    have hcont : Continuous fun x : ℝ =>
        Real.log (sl2SpecRad (almostMathieuCocycle (((p : ℤ) : ℝ) / q) coupling x w.re q)) :=
      (continuous_sl2SpecRad.comp (continuous_almostMathieuCocycle _ _ _ _)).log fun _ =>
        (sl2SpecRad_pos _).ne'
    have hint : (∫ x in (0 : ℝ)..1,
        Real.log (sl2SpecRad (almostMathieuCocycle (((p : ℤ) : ℝ) / q) coupling x w.re q))) ≤
        Real.log 6 + (q : ℝ) * max 0 (Real.log coupling) := by
      have hconst : (∫ _x in (0 : ℝ)..1, Real.log 6 + (q : ℝ) * max 0 (Real.log coupling)) =
          Real.log 6 + (q : ℝ) * max 0 (Real.log coupling) := by simp
      rw [← hconst]
      exact intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable 0 1)
        intervalIntegrable_const fun x _ => hpt x
    have hmul := mul_le_mul_of_nonneg_left hint (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
    have hrew : (1 / (q : ℝ)) * (Real.log 6 + (q : ℝ) * max 0 (Real.log coupling)) =
        max 0 (Real.log coupling) + Real.log 6 / (q : ℝ) := by field_simp [hqpos.ne']; ring
    linarith only [hmul, hrew]
  -- Check that `((p / q), coupling, w.re)` lies inside the `δ`-ball of `(α₁, coupling, E)`.
  have hdist_freq : |(p : ℝ) / (q : ℝ) - α₁| < δ := by
    rw [abs_sub_comm, hp_real]
    have h1 : 1 / (q : ℝ) ^ 2 ≤ 1 / (q : ℝ) := by
      gcongr; nlinarith only [hqpos, (by exact_mod_cast hq1 : (1 : ℝ) ≤ (q : ℝ))]
    have h2 : 1 / (q : ℝ) < δ := by
      rw [div_lt_iff₀ hqpos]
      have h := (div_lt_iff₀ hδ).mp hq_δ
      linarith only [h]
    linarith only [happ, h1, h2]
  have hdist_E : |w.re - E| < δ := by
    have hre : |w.re - E| = dist w (E : ℂ) := by
      conv_rhs => rw [hw_eq]
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hre]
    have hsqrt : Real.sqrt |α₁ - (p : ℝ) / (q : ℝ)| < 1 / (q : ℝ) := by
      rw [hp_real]
      calc Real.sqrt |α₁ - (a : ℝ) / (q : ℝ)|
          < Real.sqrt (1 / (q : ℝ) ^ 2) := Real.sqrt_lt_sqrt (abs_nonneg _) happ
        _ = 1 / (q : ℝ) := by
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hqpos.le]
    have hCH : C_H * (1 / (q : ℝ)) < δ := by
      rw [mul_one_div, div_lt_iff₀ hqpos]
      have h := (div_lt_iff₀ hδ).mp hq_H
      linarith only [h]
    calc dist w (E : ℂ) ≤ C_H * Real.sqrt |α₁ - (p : ℝ) / (q : ℝ)| := hdist_w
      _ < C_H * (1 / (q : ℝ)) := mul_lt_mul_of_pos_left hsqrt hCH_pos
      _ < δ := hCH
  have hdist_prod : dist (((p : ℝ) / (q : ℝ)), coupling, w.re) (α₁, coupling, E) < δ := by
    rw [Prod.dist_eq, Prod.dist_eq]
    simp only [Real.dist_eq, sub_self, abs_zero]
    exact max_lt hdist_freq (max_lt hδ hdist_E)
  have hclose := hball hdist_prod
  rw [Real.dist_eq] at hclose
  have hlog6 : Real.log 6 / (q : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hqpos]
    have h := (div_lt_iff₀ (show (0 : ℝ) < ε / 2 by positivity)).mp hq_ε
    linarith only [h]
  have hcl := (abs_lt.mp hclose).1
  linarith only [hcl, hL_rat, hlog6]

/-- **Bourgain–Jitomirskaya (2002) Corollary 2 (Exact Lyapunov Exponent on the Spectrum):**
for every irrational frequency `α`, every coupling `λ ∈ ℝ`, every phase `θ ∈ ℝ`, and every real
spectral energy `E ∈ σ(H_{α, λ, θ})`, `L(α, λ, E) = max 0 (log |λ|)`. -/
public theorem lyapunovExponent_eq_max_log_of_mem_spectrum {α : ℝ} (hα : Irrational α)
    (coupling θ E : ℝ) (hE : (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM α coupling θ)) :
    lyapunovExponent α coupling E = max 0 (Real.log |coupling|) := by
  rcases lt_trichotomy coupling 0 with hneg | rfl | hpos
  · have hpos' : 0 < -coupling := neg_pos.mpr hneg
    have hE' : (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM α (-coupling) θ) := by
      rwa [spectrum_almostMathieuCLM_neg_coupling_of_irrational hα]
    have h := lyapunovExponent_eq_max_log_of_mem_spectrum_pos hα hpos' θ E hE'
    rwa [lyapunovExponent_neg_coupling, ← abs_of_neg hneg] at h
  · have hnorm := norm_le_of_mem_spectrum_almostMathieuCLM hE
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_zero, mul_zero, add_zero] at hnorm
    rw [lyapunovExponent_zero_coupling_of_abs_le_two α hnorm]
    simp
  · rw [abs_of_pos hpos]
    exact lyapunovExponent_eq_max_log_of_mem_spectrum_pos hα hpos θ E hE

end SpectrumLyapunov

/-! ## Section 4: Bourgain–Jitomirskaya (2002) Corollary 3 (Furman Uniform Upper Bound) -/

section FurmanUniformity

private theorem log_norm_cocycle_le_mul_C0 (α coupling x E B : ℝ) (hE : |E| ≤ B) (n : ℕ) :
    Real.log ‖almostMathieuCocycle α coupling x E n‖ ≤
      ((n + 1 : ℕ) : ℝ) * Real.log (Real.sqrt ((B + 2 * |coupling|) ^ 2 + 2)) := by
  set M : ℝ := Real.sqrt ((B + 2 * |coupling|) ^ 2 + 2)
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hM2 : Real.sqrt 2 ≤ M :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (B + 2 * |coupling|)])
  have hM1 : 1 ≤ M := (Real.one_le_sqrt.mpr (by norm_num)).trans hM2
  have hT : ∀ k : ℤ, ‖almostMathieuTransferMatrix α coupling x E k‖ ≤ M := fun k =>
    (norm_almostMathieuTransferMatrix_le α coupling x E k).trans
      (Real.sqrt_le_sqrt (by nlinarith [abs_nonneg E, abs_nonneg coupling]))
  have hpow : ‖almostMathieuCocycle α coupling x E n‖ ≤ M ^ (n + 1) := by
    induction n with
    | zero =>
      simp only [almostMathieuCocycle_zero, zero_add, pow_one]
      have h1norm : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = Real.sqrt 2 := by
        rw [norm_fin_two_eq]; norm_num
      rw [h1norm]
      exact hM2
    | succ n ih =>
      rw [almostMathieuCocycle_succ, pow_succ']
      exact (norm_mul_le _ _).trans (mul_le_mul (hT _) ih (norm_nonneg _) hM0)
  have h1 : 1 ≤ ‖almostMathieuCocycle α coupling x E n‖ :=
    one_le_norm_almostMathieuCocycle α coupling x E n
  have hlog := Real.log_le_log (zero_lt_one.trans_le h1) hpow
  rwa [Real.log_pow] at hlog

private theorem log_norm_cocycle_mul_le_sum (α coupling E : ℝ) (P : ℕ) (x : ℝ) :
    ∀ q : ℕ, 1 ≤ q →
      Real.log ‖almostMathieuCocycle α coupling x E (q * P)‖ ≤
        ∑ j ∈ Finset.range q,
          Real.log ‖almostMathieuCocycle α coupling (x + (j : ℝ) * (P : ℝ) * α) E P‖ := by
  intro q hq
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq
  clear hq
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1 + 1) * P = (k + 1) * P + P by ring,
      almostMathieuCocycle_add α coupling x E ((k + 1) * P) P,
      Finset.sum_range_succ]
    have h2 : 0 < ‖almostMathieuCocycle α coupling (x + (((k + 1) * P : ℕ) : ℝ) * α) E P‖ :=
      zero_lt_one.trans_le (one_le_norm_almostMathieuCocycle _ _ _ _ _)
    have h3 : 0 < ‖almostMathieuCocycle α coupling x E ((k + 1) * P)‖ :=
      zero_lt_one.trans_le (one_le_norm_almostMathieuCocycle _ _ _ _ _)
    have hpos1 : 0 < ‖almostMathieuCocycle α coupling (x + (((k + 1) * P : ℕ) : ℝ) * α) E P *
        almostMathieuCocycle α coupling x E ((k + 1) * P)‖ := by
      rw [← almostMathieuCocycle_add α coupling x E ((k + 1) * P) P]
      exact zero_lt_one.trans_le (one_le_norm_almostMathieuCocycle _ _ _ _ _)
    have hmul : Real.log ‖almostMathieuCocycle α coupling (x + (((k + 1) * P : ℕ) : ℝ) * α) E P *
        almostMathieuCocycle α coupling x E ((k + 1) * P)‖ ≤
        Real.log ‖almostMathieuCocycle α coupling (x + (((k + 1) * P : ℕ) : ℝ) * α) E P‖ +
        Real.log ‖almostMathieuCocycle α coupling x E ((k + 1) * P)‖ := by
      have h := Real.log_le_log hpos1 (norm_mul_le _ _)
      rwa [Real.log_mul h2.ne' h3.ne'] at h
    have hrew : (((k + 1) * P : ℕ) : ℝ) * α = ((k + 1 : ℕ) : ℝ) * (P : ℝ) * α := by
      rw [Nat.cast_mul]
    rw [hrew] at hmul ⊢
    linarith only [hmul, ih]

private theorem exists_scale_uniform_in_phase {α : ℝ} (hα : Irrational α) (coupling E : ℝ)
    {M : ℕ} (hM : 1 ≤ M) {η : ℝ} (hη : 0 < η) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ x : ℝ,
      Real.log ‖almostMathieuCocycle α coupling x E (n * M)‖ / ((n * M : ℕ) : ℝ) ≤
        lyapunovSum α coupling E M / (M : ℝ) + η := by
  obtain ⟨c, hc_sum, hc0, _, hc_hasSum⟩ := exists_fourier_coeffs_log_norm α coupling E hM
  -- Pick a finite set `F : Finset ℤ` with `0 ∈ F` and tail `< η / 2`.
  have htsum_tend := Metric.tendsto_atTop.mp hc_sum.hasSum (η / 2) (by positivity)
  obtain ⟨F₀, hF₀⟩ := htsum_tend
  set F : Finset ℤ := insert 0 F₀
  have h0F : (0 : ℤ) ∈ F := Finset.mem_insert_self 0 F₀
  have htail_lt : (∑' k : ℤ, if k ∈ F then (0 : ℝ) else ‖c k‖) < η / 2 := by
    have hF0_le : ∑ k ∈ F₀, ‖c k‖ ≤ ∑ k ∈ F, ‖c k‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert 0 F₀) fun _ _ _ => norm_nonneg _
    have hF_le : ∑ k ∈ F, ‖c k‖ ≤ ∑' k : ℤ, ‖c k‖ :=
      hc_sum.sum_le_tsum F fun _ _ => norm_nonneg _
    have hdist := hF₀ F₀ le_rfl
    rw [Real.dist_eq] at hdist
    have hsub_lt : (∑' k : ℤ, ‖c k‖) - ∑ k ∈ F, ‖c k‖ < η / 2 := by
      have := (abs_lt.mp hdist).1
      linarith only [this, hF0_le]
    have hsplit : (∑' k : ℤ, if k ∈ F then (0 : ℝ) else ‖c k‖) + ∑ k ∈ F, ‖c k‖ =
        ∑' k : ℤ, ‖c k‖ := by
      have h1 : Summable fun k : ℤ => if k ∈ F then (0 : ℝ) else ‖c k‖ :=
        Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
          (fun k => by split_ifs <;> simp [norm_nonneg]) hc_sum
      have h2 : Summable fun k : ℤ => if k ∈ F then ‖c k‖ else (0 : ℝ) :=
        summable_of_ne_finset_zero (s := F) fun k hk => by simp [hk]
      have hF_eq : ∑ k ∈ F, ‖c k‖ = ∑' k : ℤ, if k ∈ F then ‖c k‖ else (0 : ℝ) := by
        rw [tsum_eq_sum (s := F) fun k hk => by simp [hk]]
        exact Finset.sum_congr rfl fun k hk => by simp [hk]
      rw [hF_eq, ← h1.tsum_add h2]
      congr 1; funext k; split_ifs <;> simp
    linarith only [hsplit, hsub_lt]
  -- Pointwise Fourier approximation error `< η / 2` for every `x : ℝ`.
  have happrox : ∀ x : ℝ,
      ‖((Real.log ‖almostMathieuCocycle α coupling x E M‖ / (M : ℝ) : ℝ) : ℂ) -
        ∑ k ∈ F, c k * AlmostMathieuAvalanche.e2pi ((k : ℝ) * x)‖ < η / 2 := by
    intro x
    have hfin : HasSum
        (fun k : ℤ => if k ∈ F then c k * AlmostMathieuAvalanche.e2pi ((k : ℝ) * x) else 0)
        (∑ k ∈ F, c k * AlmostMathieuAvalanche.e2pi ((k : ℝ) * x)) := by
      have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℤ) (s := F)
        (f := fun k : ℤ => if k ∈ F then c k * AlmostMathieuAvalanche.e2pi ((k : ℝ) * x) else 0)
        (fun k hk => by simp [hk])
      have hsum_eq : (∑ k ∈ F, if k ∈ F then c k * AlmostMathieuAvalanche.e2pi ((k : ℝ) * x)
          else 0) = ∑ k ∈ F, c k * AlmostMathieuAvalanche.e2pi ((k : ℝ) * x) :=
        Finset.sum_congr rfl fun k hk => by simp [hk]
      rwa [hsum_eq] at h
    have hdiff := (hc_hasSum x).sub hfin
    have hfun : (fun k : ℤ =>
        c k * AlmostMathieuAvalanche.e2pi ((k : ℝ) * x) -
          if k ∈ F then c k * AlmostMathieuAvalanche.e2pi ((k : ℝ) * x) else 0) =
        fun k : ℤ => if k ∈ F then 0 else c k * AlmostMathieuAvalanche.e2pi ((k : ℝ) * x) := by
      funext k; split_ifs <;> simp
    rw [hfun] at hdiff
    have hsnorm : Summable fun k : ℤ =>
        ‖if k ∈ F then (0 : ℂ) else c k * AlmostMathieuAvalanche.e2pi ((k : ℝ) * x)‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hc_sum
      split_ifs
      · simp
      · rw [norm_mul, AlmostMathieuAvalanche.norm_e2pi, mul_one]
    have hle : ‖((Real.log ‖almostMathieuCocycle α coupling x E M‖ / (M : ℝ) : ℝ) : ℂ) -
        ∑ k ∈ F, c k * AlmostMathieuAvalanche.e2pi ((k : ℝ) * x)‖ ≤
        ∑' k : ℤ, if k ∈ F then (0 : ℝ) else ‖c k‖ := by
      rw [← hdiff.tsum_eq]
      refine (norm_tsum_le_tsum_norm hsnorm).trans_eq ?_
      congr 1; funext k
      split_ifs
      · simp
      · rw [norm_mul, AlmostMathieuAvalanche.norm_e2pi, mul_one]
    exact lt_of_le_of_lt hle htail_lt
  -- Equidistribution on `F' := F.erase 0`.
  set F' : Finset ℤ := F.erase 0
  have htend_F' : Tendsto (fun n : ℕ =>
      ∑ k ∈ F', ‖c k‖ * ‖(∑ j ∈ Finset.range n,
        (AlmostMathieuAvalanche.e2pi ((k : ℝ) * (M : ℝ) * α)) ^ j) / (n : ℂ)‖)
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _k ∈ F', (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum F' fun k hk => ?_
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have hkM0 : k * (M : ℤ) ≠ 0 := mul_ne_zero hk0 (by exact_mod_cast (by omega : M ≠ 0))
    have hne1 : AlmostMathieuAvalanche.e2pi ((k : ℝ) * (M : ℝ) * α) ≠ 1 := by
      have heq : AlmostMathieuAvalanche.e2pi ((k : ℝ) * (M : ℝ) * α) =
          expi (((k * (M : ℤ) : ℤ) : ℝ) * α) := by
        simp only [AlmostMathieuAvalanche.e2pi, expi]
        congr 1; push_cast; ring
      rw [heq]
      exact expi_intCast_mul_ne_one hα hkM0
    have havg := (tendsto_avg_pow_zero hne1 (AlmostMathieuAvalanche.norm_e2pi _)).norm
    simpa [mul_zero] using havg.const_mul ‖c k‖
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp
    (htend_F'.eventually (gt_mem_nhds (show 0 < η / 2 by positivity)))
  set n : ℕ := max 1 n₀
  have hn1 : 1 ≤ n := le_max_left _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hF'_lt := hn₀ n (le_max_right _ _)
  refine ⟨n, hn1, fun x => ?_⟩
  -- Average the pointwise Fourier bound along the orbit `x + j * M * α`.
  have havg_le : (∑ j ∈ Finset.range n,
      Real.log ‖almostMathieuCocycle α coupling (x + (j : ℝ) * (M : ℝ) * α) E M‖ / (M : ℝ)) /
        (n : ℝ) ≤ lyapunovSum α coupling E M / (M : ℝ) + η := by
    set avgL : ℂ := (((∑ j ∈ Finset.range n,
        Real.log ‖almostMathieuCocycle α coupling (x + (j : ℝ) * (M : ℝ) * α) E M‖ / (M : ℝ)) /
          (n : ℝ) : ℝ) : ℂ)
    set avgTrig : ℂ := (∑ j ∈ Finset.range n,
        ∑ k ∈ F, c k * AlmostMathieuAvalanche.e2pi ((k : ℝ) * (x + (j : ℝ) * (M : ℝ) * α))) /
          (n : ℂ)
    have h1 : ‖avgL - avgTrig‖ ≤ η / 2 := by
      have hrew : avgL - avgTrig =
          (∑ j ∈ Finset.range n,
            (((Real.log ‖almostMathieuCocycle α coupling (x + (j : ℝ) * (M : ℝ) * α) E M‖ /
                (M : ℝ) : ℝ) : ℂ) -
              ∑ k ∈ F, c k * AlmostMathieuAvalanche.e2pi
                ((k : ℝ) * (x + (j : ℝ) * (M : ℝ) * α)))) / (n : ℂ) := by
        dsimp only [avgL, avgTrig]
        push_cast
        rw [← sub_div, ← Finset.sum_sub_distrib]
      rw [hrew, norm_div, Complex.norm_natCast, div_le_iff₀ hn_pos]
      calc ‖∑ j ∈ Finset.range n, _‖
          ≤ ∑ j ∈ Finset.range n, ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range n, (η / 2) := Finset.sum_le_sum fun j _ => (happrox _).le
        _ = (η / 2) * (n : ℝ) := by simp [mul_comm]
    have h2 : ‖avgTrig - c 0‖ ≤ η / 2 := by
      have hswap : avgTrig = ∑ k ∈ F, c k * AlmostMathieuAvalanche.e2pi ((k : ℝ) * x) *
          ((∑ j ∈ Finset.range n,
            (AlmostMathieuAvalanche.e2pi ((k : ℝ) * (M : ℝ) * α)) ^ j) / (n : ℂ)) := by
        dsimp only [avgTrig]
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_div_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show (k : ℝ) * (x + (j : ℝ) * (M : ℝ) * α) =
            (k : ℝ) * x + (j : ℝ) * ((k : ℝ) * (M : ℝ) * α) by ring,
          AlmostMathieuAvalanche.e2pi_add, e2pi_nat_mul]
        ring
      have hsub0 : avgTrig - c 0 = ∑ k ∈ F', c k * AlmostMathieuAvalanche.e2pi ((k : ℝ) * x) *
          ((∑ j ∈ Finset.range n,
            (AlmostMathieuAvalanche.e2pi ((k : ℝ) * (M : ℝ) * α)) ^ j) / (n : ℂ)) := by
        rw [hswap, ← Finset.add_sum_erase _ _ h0F]
        have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hzero_term : c 0 * AlmostMathieuAvalanche.e2pi ((0 : ℤ) * x) *
            ((∑ j ∈ Finset.range n,
              (AlmostMathieuAvalanche.e2pi (((0 : ℤ) : ℝ) * (M : ℝ) * α)) ^ j) / (n : ℂ)) =
            c 0 := by
          simp [AlmostMathieuAvalanche.e2pi_zero, hnC]
        rw [hzero_term, add_sub_cancel_left]
      rw [hsub0]
      calc ‖∑ k ∈ F', _‖
          ≤ ∑ k ∈ F', ‖c k * AlmostMathieuAvalanche.e2pi ((k : ℝ) * x) *
              ((∑ j ∈ Finset.range n,
                (AlmostMathieuAvalanche.e2pi ((k : ℝ) * (M : ℝ) * α)) ^ j) / (n : ℂ))‖ :=
            norm_sum_le _ _
        _ = ∑ k ∈ F', ‖c k‖ *
              ‖(∑ j ∈ Finset.range n,
                (AlmostMathieuAvalanche.e2pi ((k : ℝ) * (M : ℝ) * α)) ^ j) / (n : ℂ)‖ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_mul, norm_mul, AlmostMathieuAvalanche.norm_e2pi, mul_one]
        _ ≤ η / 2 := hF'_lt.le
    have h3 : ‖avgL - c 0‖ ≤ η := (norm_sub_le_norm_sub_add_norm_sub avgL avgTrig (c 0)).trans
      (by linarith only [h1, h2])
    have hre : |(∑ j ∈ Finset.range n,
        Real.log ‖almostMathieuCocycle α coupling (x + (j : ℝ) * (M : ℝ) * α) E M‖ / (M : ℝ)) /
          (n : ℝ) - lyapunovSum α coupling E M / (M : ℝ)| ≤ η := by
      have hEq : avgL - c 0 = (((∑ j ∈ Finset.range n,
          Real.log ‖almostMathieuCocycle α coupling (x + (j : ℝ) * (M : ℝ) * α) E M‖ / (M : ℝ)) /
            (n : ℝ) - lyapunovSum α coupling E M / (M : ℝ) : ℝ) : ℂ) := by
        dsimp only [avgL]; rw [hc0, Complex.ofReal_sub]
      rw [hEq, Complex.norm_real, Real.norm_eq_abs] at h3
      exact h3
    linarith only [(abs_le.mp hre).2]
  have hsub := log_norm_cocycle_mul_le_sum α coupling E M x n hn1
  have hdiv : Real.log ‖almostMathieuCocycle α coupling x E (n * M)‖ / ((n * M : ℕ) : ℝ) ≤
      (∑ j ∈ Finset.range n,
        Real.log ‖almostMathieuCocycle α coupling (x + (j : ℝ) * (M : ℝ) * α) E M‖ / (M : ℝ)) /
        (n : ℝ) := by
    rw [Nat.cast_mul, ← Finset.sum_div, div_div, mul_comm (M : ℝ) (n : ℝ)]
    exact div_le_div_of_nonneg_right hsub (mul_pos hn_pos hM_pos).le
  exact hdiv.trans havg_le

private theorem exists_open_nbhd_of_continuous_lt {f : ℝ → ℝ → ℝ}
    (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2) {E c : ℝ}
    (hE : ∀ x ∈ Set.Icc (0 : ℝ) 1, f E x < c) :
    ∃ V : Set ℝ, IsOpen V ∧ E ∈ V ∧ ∀ E' ∈ V, ∀ x ∈ Set.Icc (0 : ℝ) 1, f E' x < c := by
  have hopen : IsOpen {p : ℝ × ℝ | f p.1 p.2 < c} := isOpen_lt hf continuous_const
  have hslice : ({E} : Set ℝ) ×ˢ Set.Icc (0 : ℝ) 1 ⊆ {p : ℝ × ℝ | f p.1 p.2 < c} := by
    rintro ⟨E', x⟩ ⟨hE', hx⟩
    rw [Set.mem_singleton_iff] at hE'
    subst hE'
    exact hE x hx
  obtain ⟨V, W, hV_open, _, hEV, hIccW, hVW_sub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hopen hslice
  refine ⟨V, hV_open, hEV rfl, fun E' hE' x hx => ?_⟩
  have hmem : (E', x) ∈ {p : ℝ × ℝ | f p.1 p.2 < c} := hVW_sub ⟨hE', hIccW hx⟩
  exact hmem

/-- **Bourgain–Jitomirskaya (2002) Corollary 3 (Furman Uniform Upper Bound):**
for every irrational `α`, every coupling `λ`, every compact energy set `K ⊆ ℝ`, and every `ε > 0`,
there exists `N₀` such that for all `N ≥ N₀`, all `E ∈ K`, and all `x ∈ ℝ`,
`(1 / N) log ‖A^{(N)}_{α, λ, E}(x)‖ ≤ L(α, λ, E) + ε`. -/
public theorem exists_lyapunov_uniform_upper_bound {α : ℝ} (hα : Irrational α)
    (coupling : ℝ) {K : Set ℝ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ E ∈ K, ∀ x : ℝ,
      Real.log ‖almostMathieuCocycle α coupling x E N‖ / (N : ℝ) ≤
        lyapunovExponent α coupling E + ε := by
  by_cases hKempty : K = ∅
  · exact ⟨1, fun _ _ _ hE => by rw [hKempty] at hE; exact False.elim hE⟩
  -- Uniform energy bound `|E| ≤ B` on compact `K`.
  obtain ⟨B, hB0, hKB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ E ∈ K, |E| ≤ B := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max 0 R, le_max_left _ _, fun E hE => ?_⟩
    have h := hR hE
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h
    exact h.trans (le_max_right _ _)
  set C₀ : ℝ := Real.log (Real.sqrt ((B + 2 * |coupling|) ^ 2 + 2))
  have hC₀_pos : 0 < C₀ := by
    have h1 : (1 : ℝ) < Real.sqrt ((B + 2 * |coupling|) ^ 2 + 2) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by nlinarith [sq_nonneg (B + 2 * |coupling|)])
    exact Real.log_pos h1
  -- Step 1: for each `E ∈ K`, find `N_E ≥ 1` and open `V_E ∋ E` with uniform bound `L + ε/2`.
  have hlocal : ∀ E ∈ K, ∃ (N_E : ℕ) (V : Set ℝ), 1 ≤ N_E ∧ IsOpen V ∧ E ∈ V ∧
      ∀ E' ∈ V, ∀ x : ℝ,
        Real.log ‖almostMathieuCocycle α coupling x E' N_E‖ / (N_E : ℝ) ≤
          lyapunovExponent α coupling E' + ε / 2 := by
    intro E _
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp (tendsto_lyapunovSum_div α coupling E)
      (ε / 8) (by positivity)
    set M : ℕ := max 1 M₀
    have hM1 : 1 ≤ M := le_max_left _ _
    have hLM : lyapunovSum α coupling E M / (M : ℝ) < lyapunovExponent α coupling E + ε / 8 := by
      have h := hM₀ M (le_max_right _ _)
      rw [Real.dist_eq] at h
      linarith only [(abs_lt.mp h).2]
    obtain ⟨n, hn1, hn_bd⟩ := exists_scale_uniform_in_phase hα coupling E hM1
      (show 0 < ε / 8 by positivity)
    set P : ℕ := n * M
    have hP1 : 1 ≤ P := Nat.mul_pos hn1 hM1
    have hP_strict : ∀ x : ℝ,
        Real.log ‖almostMathieuCocycle α coupling x E P‖ / (P : ℝ) <
          lyapunovExponent α coupling E + ε / 2 := fun x => by
      linarith only [hn_bd x, hLM, hε]
    have hg_cont : Continuous fun p : ℝ × ℝ =>
        Real.log ‖almostMathieuCocycle α coupling p.2 p.1 P‖ / (P : ℝ) -
          lyapunovExponent α coupling p.1 := by
      have hmap : Continuous fun p : ℝ × ℝ => (α, coupling, p.2, p.1) := by fun_prop
      have hcoc := (continuous_log_norm_almostMathieuCocycle_joint P).comp hmap
      have hL := (continuous_lyapunovExponent_energy α coupling).comp
        (continuous_fst (X := ℝ) (Y := ℝ))
      exact (hcoc.div_const _).sub hL
    obtain ⟨V, hV_open, hEV, hV_lt⟩ := exists_open_nbhd_of_continuous_lt
      (f := fun E' x =>
        Real.log ‖almostMathieuCocycle α coupling x E' P‖ / (P : ℝ) -
          lyapunovExponent α coupling E')
      hg_cont (E := E) (c := ε / 2) (fun x _ => by linarith only [hP_strict x])
    refine ⟨P, V, hP1, hV_open, hEV, fun E' hE' x => ?_⟩
    -- Reduce arbitrary `x : ℝ` to `Int.fract x ∈ [0, 1]` by `1`-periodicity.
    have hx_per : almostMathieuCocycle α coupling x E' P =
        almostMathieuCocycle α coupling (Int.fract x) E' P := by
      have h := almostMathieuCocycle_phase_add_int α coupling (Int.fract x) E' ⌊x⌋ P
      rwa [Int.fract_add_floor] at h
    have hfx_mem : Int.fract x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    have hlt := hV_lt E' hE' (Int.fract x) hfx_mem
    rw [hx_per]
    linarith only [hlt]
  -- Step 2: extract a finite open subcover of `K`.
  classical
  choose N_E V hN_E hV_open hEV hV_bd using hlocal
  obtain ⟨t, htK, ht_fin, ht_sub⟩ := hK.elim_finite_subcover_image
    (c := fun E => if h : E ∈ K then V E h else ∅)
    (fun E hE => by simpa [hE] using hV_open E hE)
    (fun E hE => Set.mem_iUnion₂.mpr ⟨E, hE, by simpa [hE] using hEV E hE⟩)
  set tf : Finset ℝ := ht_fin.toFinset
  set N_max : ℕ := max 1 (tf.sup fun E => if h : E ∈ K then N_E E h else 1)
  have hNmax_1 : 1 ≤ N_max := le_max_left _ _
  have hNmax_pos : (0 : ℝ) < (N_max : ℝ) := by exact_mod_cast (by omega : 0 < N_max)
  set N₀ : ℕ := max N_max (Nat.ceil (2 * (N_max : ℝ) * C₀ / ε) + 1)
  refine ⟨N₀, fun N hN E hE x => ?_⟩
  have hE_cov := ht_sub hE
  rw [Set.mem_iUnion₂] at hE_cov
  obtain ⟨E₀, hE₀t, hE_in⟩ := hE_cov
  have hE₀K : E₀ ∈ K := htK hE₀t
  have hE₀tf : E₀ ∈ tf := ht_fin.mem_toFinset.mpr hE₀t
  have hEV' : E ∈ V E₀ hE₀K := by simpa [hE₀K] using hE_in
  set P : ℕ := N_E E₀ hE₀K
  have hP1 : 1 ≤ P := hN_E E₀ hE₀K
  have hP_le : P ≤ N_max := by
    have h1 : (if h : E₀ ∈ K then N_E E₀ h else 1) ≤
        tf.sup (fun E => if h : E ∈ K then N_E E h else 1) :=
      Finset.le_sup (f := fun E => if h : E ∈ K then N_E E h else 1) hE₀tf
    have h2 : P ≤ tf.sup (fun E => if h : E ∈ K then N_E E h else 1) := by simpa [hE₀K] using h1
    exact h2.trans (le_max_right _ _)
  have hP_bd : ∀ y : ℝ,
      Real.log ‖almostMathieuCocycle α coupling y E P‖ ≤
        (P : ℝ) * (lyapunovExponent α coupling E + ε / 2) := fun y => by
    have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
    exact (div_le_iff₀ hPpos).mp (hV_bd E₀ hE₀K E hEV' y) |>.trans_eq (mul_comm _ _)
  -- Step 3: Euclidean division `N = q * P + r` with `q ≥ 1` and `r < P ≤ N_max`.
  have hN_ge_max : N_max ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge_P : P ≤ N := hP_le.trans hN_ge_max
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set q : ℕ := N / P
  set r : ℕ := N % P
  have hq1 : 1 ≤ q := Nat.div_pos hN_ge_P hP1
  have hr_lt : r < P := Nat.mod_lt N hP1
  have hN_eq : q * P + r = N := by
    dsimp only [q, r]; rw [mul_comm]; exact Nat.div_add_mod N P
  have hsplit : Real.log ‖almostMathieuCocycle α coupling x E N‖ ≤
      Real.log ‖almostMathieuCocycle α coupling x E (q * P)‖ +
      Real.log ‖almostMathieuCocycle α coupling (x + ((q * P : ℕ) : ℝ) * α) E r‖ := by
    rw [← hN_eq, almostMathieuCocycle_add]
    have h1 := one_le_norm_almostMathieuCocycle α coupling x E (q * P + r)
    have h2 : 0 < ‖almostMathieuCocycle α coupling (x + ((q * P : ℕ) : ℝ) * α) E r‖ :=
      zero_lt_one.trans_le (one_le_norm_almostMathieuCocycle _ _ _ _ _)
    have h3 : 0 < ‖almostMathieuCocycle α coupling x E (q * P)‖ :=
      zero_lt_one.trans_le (one_le_norm_almostMathieuCocycle _ _ _ _ _)
    have h := Real.log_le_log (zero_lt_one.trans_le (by
      rw [← almostMathieuCocycle_add]; exact h1)) (norm_mul_le _ _)
    rw [Real.log_mul h2.ne' h3.ne'] at h
    linarith only [h]
  have hmain : Real.log ‖almostMathieuCocycle α coupling x E (q * P)‖ ≤
      ((q * P : ℕ) : ℝ) * (lyapunovExponent α coupling E + ε / 2) := by
    calc Real.log ‖almostMathieuCocycle α coupling x E (q * P)‖
        ≤ ∑ j ∈ Finset.range q,
            Real.log ‖almostMathieuCocycle α coupling (x + (j : ℝ) * (P : ℝ) * α) E P‖ :=
          log_norm_cocycle_mul_le_sum α coupling E P x q hq1
      _ ≤ ∑ _j ∈ Finset.range q, ((P : ℝ) * (lyapunovExponent α coupling E + ε / 2)) :=
          Finset.sum_le_sum fun j _ => hP_bd _
      _ = ((q * P : ℕ) : ℝ) * (lyapunovExponent α coupling E + ε / 2) := by
          simp [Finset.sum_const, Nat.cast_mul]; ring
  have hrem : Real.log ‖almostMathieuCocycle α coupling (x + ((q * P : ℕ) : ℝ) * α) E r‖ ≤
      (N_max : ℝ) * C₀ := by
    have h1 := log_norm_cocycle_le_mul_C0 α coupling (x + ((q * P : ℕ) : ℝ) * α) E B (hKB E hE) r
    have h2 : ((r + 1 : ℕ) : ℝ) ≤ (N_max : ℝ) := by exact_mod_cast (show r + 1 ≤ N_max by omega)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hC₀_pos.le)
  have hqP_le_N : ((q * P : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show q * P ≤ N by omega)
  have hL_nn : 0 ≤ lyapunovExponent α coupling E + ε / 2 := by
    have := (le_max_left 0 _).trans (lyapunovExponent_ge_max_log α coupling E)
    linarith only [this, hε]
  have hrem_div : (N_max : ℝ) * C₀ / (N : ℝ) ≤ ε / 2 := by
    have h1 : 2 * (N_max : ℝ) * C₀ / ε ≤ (N : ℝ) := by
      have ha : Nat.ceil (2 * (N_max : ℝ) * C₀ / ε) + 1 ≤ N :=
        le_trans (le_max_right _ _) hN
      have hb : (Nat.ceil (2 * (N_max : ℝ) * C₀ / ε) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast ha
      linarith only [hb, Nat.le_ceil (2 * (N_max : ℝ) * C₀ / ε)]
    rw [div_le_iff₀ hN_pos]
    have h2 := (div_le_iff₀ hε).mp h1
    linarith only [h2]
  rw [div_le_iff₀ hN_pos]
  have h1 : ((q * P : ℕ) : ℝ) * (lyapunovExponent α coupling E + ε / 2) ≤
      (N : ℝ) * (lyapunovExponent α coupling E + ε / 2) :=
    mul_le_mul_of_nonneg_right hqP_le_N hL_nn
  have h2 : (N_max : ℝ) * C₀ ≤ (ε / 2) * (N : ℝ) := (div_le_iff₀ hN_pos).mp hrem_div
  linarith only [hsplit, hmain, hrem, h1, h2]

end FurmanUniformity

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieuSpectrumLyapunov
