/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.DenjoyCarleman

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Quasianalytic Paneah–Logvinenko–Sereda (PLS) theorem on `ℝᵈ`

This module proves the higher-dimensional quasianalytic Paneah–Logvinenko–Sereda / unique
continuation theorem on `ℝᵈ` (Han–Schlag, Jaye–Mitkovski, and A. Cohen, *Fractal uncertainty in
higher dimensions*, Ann. of Math. 202 (2025)), bridging
`DenjoyCarleman.quasianalytic_cube_ball_lower_bound` to the unit-scale quantitative unique
continuation step of Cohen's Theorem 1.1:

1. **Quasianalytic exponential domination** (`pow_le_qaWeight_mul_exp`):
   for every `α ∈ (0, 1)` and `c > 0`, there exists `B₀ ≥ 1` such that
   `(2 * π * r) ^ k ≤ qaWeight α 1 B₀ k * exp (c * r / (log (2 + r)) ^ α)` for all `k : ℕ`, `r ≥ 0`.
2. **Unit-cube Sobolev `L² → C⁰` embedding** (`norm_iteratedPartial_sq_le_sobolev_box`):
   elementary 1D-by-1D FTC induction on `[0, 1]^d` bounding `‖iteratedPartial τ u x‖²` on `box a 1`
   by a finite sum of `L²(box a 1)` norms of higher coordinate partial derivatives.
3. **Smooth inverse-Fourier representative and Plancherel derivative energy**
   (`exists_smooth_rep_plancherel_qa`): any `g ∈ L²(ℝᵈ)` whose Fourier transform satisfies
   `∫ (exp (c ‖ξ‖ / (log (2 + ‖ξ‖))^α) * ‖𝓕 g ξ‖)² ≤ M_wt² ‖g‖²` has a smooth representative
   `G = 𝓕⁻ (𝓕 g)` (`g =ᵐ G`) obeying
   `∑ σ : Fin k → Fin d, ∫ ‖iteratedPartial σ G‖² ≤ (qaWeight α M_wt B₀ k)² ‖g‖²`.
4. **Quasianalytic PLS theorem for ball collections** (`quasianalytic_pls_balls`):
   Markov selection of good integer unit cubes + `quasianalytic_cube_ball_lower_bound` yields a
   uniform constant `c_pls > 0` (depending only on `d, α, c, M_wt, w`) such that
   `c_pls * ‖g‖ ≤ ‖1_U g‖₂` whenever `U = ⋃_{n ∈ ℤᵈ} closedBall (x n) w` places one `w`-ball inside
   each unit integer cube `n + [0, 1]^d`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Fourier.QuasianalyticPLS

open MeasureTheory Metric Real Set Topology Filter FourierTransform Function
open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Fourier.DenjoyCarleman
open scoped ENNReal ComplexInnerProductSpace

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Elementary `L²` and exponential-to-quasianalytic inequalities -/

/-- For any `f ∈ L²(ℝᵈ)`, `‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2`. -/
lemma lp_norm_sq_eq_integral (f : Lp ℂ 2 (volume : Measure ℝᵈ)) :
    ‖f‖ ^ 2 = ∫ x : ℝᵈ, ‖(f : ℝᵈ → ℂ) x‖ ^ 2 := by
  have h1 : ((‖f‖ ^ 2 : ℝ) : ℂ) = inner ℂ f f := by
    push_cast; exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f).symm
  have h2 : inner ℂ f f = ((∫ x : ℝᵈ, ‖(f : ℝᵈ → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
    rw [L2.inner_def]
    have hpt : (fun x : ℝᵈ ↦ inner ℂ ((f : ℝᵈ → ℂ) x) ((f : ℝᵈ → ℂ) x)) =
        (fun x : ℝᵈ ↦ ((‖(f : ℝᵈ → ℂ) x‖ ^ 2 : ℝ) : ℂ)) := by
      ext x
      push_cast
      exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ((f : ℝᵈ → ℂ) x)
    rw [hpt]
    exact integral_ofReal
  exact_mod_cast h1.trans h2

/-- For any `h : ℝᵈ → ℂ` in `L²`, `(eLpNorm h 2 volume).toReal ^ 2 = ∫ x, ‖h x‖ ^ 2`. -/
lemma eLpNorm_toReal_sq_eq_integral {h : ℝᵈ → ℂ} (hh : MemLp h 2 (volume : Measure ℝᵈ)) :
    (eLpNorm h 2 (volume : Measure ℝᵈ)).toReal ^ 2 = ∫ x : ℝᵈ, ‖h x‖ ^ 2 := by
  let f : Lp ℂ 2 (volume : Measure ℝᵈ) := hh.toLp h
  have hnorm : ‖f‖ = (eLpNorm h 2 (volume : Measure ℝᵈ)).toReal := by
    rw [Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (MemLp.coeFn_toLp hh))
  rw [← hnorm, lp_norm_sq_eq_integral f]
  refine integral_congr_ae ((MemLp.coeFn_toLp hh).mono fun x hx ↦ ?_)
  dsimp only [f]; rw [hx]

/-- Every `f ∈ L²` has `‖f x‖ ^ 2` integrable. -/
lemma integrable_norm_sq_of_memLp {h : ℝᵈ → ℂ} (hh : MemLp h 2 (volume : Measure ℝᵈ)) :
    Integrable (fun x : ℝᵈ ↦ ‖h x‖ ^ 2) (volume : Measure ℝᵈ) := by
  simpa using hh.norm.integrable_sq

/-- Elementary bound `(Real.log u) ^ 2 ≤ 16 * Real.sqrt u` for all `u ≥ 1`. -/
private lemma log_sq_le_sixteen_mul_sqrt {u : ℝ} (hu : 1 ≤ u) :
    (Real.log u) ^ 2 ≤ 16 * Real.sqrt u := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hq_pos : 0 < u ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hu_pos _
  have hlog_q : Real.log (u ^ (1 / 4 : ℝ)) ≤ u ^ (1 / 4 : ℝ) := by
    have := Real.log_le_sub_one_of_pos hq_pos
    linarith
  have hlog_eq : Real.log u = 4 * Real.log (u ^ (1 / 4 : ℝ)) := by
    rw [Real.log_rpow hu_pos]; ring
  have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg hu
  have hlog_le : Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) := by linarith
  have hsq_rpow : (u ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le, Real.sqrt_eq_rpow]
    congr 1; norm_num
  calc (Real.log u) ^ 2 ≤ (4 * u ^ (1 / 4 : ℝ)) ^ 2 := by
        nlinarith [hlog_nn, hq_pos]
    _ = 16 * (u ^ (1 / 4 : ℝ)) ^ 2 := by ring
    _ = 16 * Real.sqrt u := by rw [hsq_rpow]

/-- **Quasianalytic exponential domination:** for `α ∈ (0, 1)` and `c > 0`, there exists `B₀ ≥ 1`
(depending only on `c`) such that for all `k : ℕ` and all `r ≥ 0`,
`(2 * π * r) ^ k ≤ qaWeight α 1 B₀ k * exp (c * r / (log (2 + r)) ^ α)`. -/
lemma pow_le_qaWeight_mul_exp {α c : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hc : 0 < c) :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ (k : ℕ) (r : ℝ), 0 ≤ r →
      (2 * Real.pi * r) ^ k ≤
        qaWeight α 1 B₀ k * Real.exp (c * r / (Real.log (2 + r)) ^ α) := by
  let U₀ : ℝ := max (Real.exp 1) ((64 / c) ^ 2)
  have hU₀_ge_e : Real.exp 1 ≤ U₀ := le_max_left _ _
  have hU₀_ge_c : (64 / c) ^ 2 ≤ U₀ := le_max_right _ _
  have hU₀_pos : 0 < U₀ := lt_of_lt_of_le (Real.exp_pos 1) hU₀_ge_e
  let B₀ : ℝ := max 1 (2 * Real.pi * U₀)
  refine ⟨B₀, le_max_left _ _, fun k r hr ↦ ?_⟩
  have hB₀_ge : 2 * Real.pi * U₀ ≤ B₀ := le_max_right _ _
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlog2r_ge : Real.log 2 ≤ Real.log (2 + r) :=
    Real.log_le_log zero_lt_two (by linarith)
  have hlog2r_pos : 0 < Real.log (2 + r) := lt_of_lt_of_le (Real.log_pos one_lt_two) hlog2r_ge
  have hden_pos : 0 < (Real.log (2 + r)) ^ α := Real.rpow_pos_of_pos hlog2r_pos α
  cases k with
  | zero =>
    rw [pow_zero, qaWeight_zero, one_mul]
    exact Real.one_le_exp (div_nonneg (mul_nonneg hc.le hr) hden_pos.le)
  | succ k' =>
    set k : ℕ := k' + 1
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_pos k'
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hlogek_ge1 : 1 ≤ Real.log (Real.exp 1 + (k : ℝ)) := by
      simpa [Real.log_exp] using
        Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ Real.exp 1 + (k : ℝ))
    have hlogek_pos : 0 < Real.log (Real.exp 1 + (k : ℝ)) := by linarith
    have hlogek_α_ge1 : 1 ≤ (Real.log (Real.exp 1 + (k : ℝ))) ^ α :=
      Real.one_le_rpow hlogek_ge1 hα.1.le
    let M : ℝ := (k : ℝ) * (Real.log (Real.exp 1 + (k : ℝ))) ^ α
    have hM_ge1 : 1 ≤ M := by dsimp only [M]; nlinarith
    have hM_pos : 0 < M := by linarith
    have hbase : 2 * Real.pi * r ≤
        B₀ * (((k : ℝ) + 1) * (Real.log (Real.exp 1 + (k : ℝ))) ^ α) *
          Real.exp (c * r / ((k : ℝ) * (Real.log (2 + r)) ^ α)) := by
      by_cases hsmall : r ≤ U₀ * M
      · have hexp_ge1 : 1 ≤ Real.exp (c * r / ((k : ℝ) * (Real.log (2 + r)) ^ α)) :=
          Real.one_le_exp (by positivity)
        have hM_le : M ≤ ((k : ℝ) + 1) * (Real.log (Real.exp 1 + (k : ℝ))) ^ α := by
          dsimp only [M]; nlinarith
        calc 2 * Real.pi * r ≤ 2 * Real.pi * (U₀ * M) := by gcongr
          _ = (2 * Real.pi * U₀) * M := by ring
          _ ≤ B₀ * (((k : ℝ) + 1) * (Real.log (Real.exp 1 + (k : ℝ))) ^ α) :=
              mul_le_mul hB₀_ge hM_le hM_pos.le hB₀_pos.le
          _ ≤ B₀ * (((k : ℝ) + 1) * (Real.log (Real.exp 1 + (k : ℝ))) ^ α) *
                Real.exp (c * r / ((k : ℝ) * (Real.log (2 + r)) ^ α)) :=
              le_mul_of_one_le_right (by positivity) hexp_ge1
      · push Not at hsmall
        let u : ℝ := r / M
        have hu_gt_U₀ : U₀ < u := (lt_div_iff₀ hM_pos).mpr hsmall
        have hu_ge_e : Real.exp 1 ≤ u := hU₀_ge_e.trans hu_gt_U₀.le
        have hu_gt2 : 2 < u := lt_of_lt_of_le (by linarith [Real.exp_one_gt_d9]) hu_ge_e
        have hu_ge1 : 1 ≤ u := by linarith
        have hu_pos : 0 < u := by linarith
        have hlogu_ge1 : 1 ≤ Real.log u := by
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hu_ge_e
        have hlogu_pos : 0 < Real.log u := by linarith
        have hr_eq : r = u * M := (div_mul_cancel₀ r hM_pos.ne').symm
        -- Upper bound `log (2 + r) ≤ 4 * log u * log (e + k)`
        have hM_le_sq : M ≤ (Real.exp 1 + (k : ℝ)) ^ 2 := by
          have hlog_le_id : Real.log (Real.exp 1 + (k : ℝ)) ≤ Real.exp 1 + (k : ℝ) := by
            have := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.exp 1 + (k : ℝ))
            linarith
          have hrpow_le :
              (Real.log (Real.exp 1 + (k : ℝ))) ^ α ≤ Real.log (Real.exp 1 + (k : ℝ)) := by
            simpa using Real.rpow_le_rpow_of_exponent_le hlogek_ge1 hα.2.le
          have hk_le : (k : ℝ) ≤ Real.exp 1 + (k : ℝ) := by linarith [Real.exp_pos 1]
          have hrpow_le_ek : (Real.log (Real.exp 1 + (k : ℝ))) ^ α ≤ Real.exp 1 + (k : ℝ) :=
            hrpow_le.trans hlog_le_id
          calc M = (k : ℝ) * (Real.log (Real.exp 1 + (k : ℝ))) ^ α := rfl
            _ ≤ (Real.exp 1 + (k : ℝ)) * (Real.exp 1 + (k : ℝ)) :=
                mul_le_mul hk_le hrpow_le_ek (by positivity) (by positivity)
            _ = (Real.exp 1 + (k : ℝ)) ^ 2 := (sq _).symm
        have h2r_le : 2 + r ≤ (u * (Real.exp 1 + (k : ℝ))) ^ 2 := by
          have h2u : 2 ≤ u * M := by
            calc (2 : ℝ) ≤ u := hu_gt2.le
              _ = u * 1 := (mul_one u).symm
              _ ≤ u * M := mul_le_mul_of_nonneg_left hM_ge1 hu_pos.le
          have h2u_sq : 2 * u ≤ u ^ 2 := by
            rw [sq]
            exact mul_le_mul_of_nonneg_right hu_gt2.le hu_pos.le
          calc 2 + r = 2 + u * M := by rw [hr_eq]
            _ ≤ 2 * (u * M) := by linarith
            _ = (2 * u) * M := by ring
            _ ≤ u ^ 2 * (Real.exp 1 + (k : ℝ)) ^ 2 :=
                mul_le_mul h2u_sq hM_le_sq hM_pos.le (sq_nonneg u)
            _ = (u * (Real.exp 1 + (k : ℝ))) ^ 2 := by ring
        have hlog2r_le : Real.log (2 + r) ≤ 4 * Real.log u * Real.log (Real.exp 1 + (k : ℝ)) := by
          have h1 : Real.log (2 + r) ≤ Real.log ((u * (Real.exp 1 + (k : ℝ))) ^ 2) :=
            Real.log_le_log (by positivity) h2r_le
          rw [Real.log_pow, Real.log_mul hu_pos.ne' (by positivity)] at h1
          have h2a : Real.log u ≤ Real.log u * Real.log (Real.exp 1 + (k : ℝ)) :=
            le_mul_of_one_le_right hlogu_pos.le hlogek_ge1
          have h2b : Real.log (Real.exp 1 + (k : ℝ)) ≤
              Real.log u * Real.log (Real.exp 1 + (k : ℝ)) :=
            le_mul_of_one_le_left hlogek_pos.le hlogu_ge1
          norm_num at h1
          linarith
        have hden_le : (Real.log (2 + r)) ^ α ≤
            4 * (Real.log u) ^ α * (Real.log (Real.exp 1 + (k : ℝ))) ^ α := by
          have h1 : (Real.log (2 + r)) ^ α ≤
              (4 * Real.log u * Real.log (Real.exp 1 + (k : ℝ))) ^ α :=
            Real.rpow_le_rpow hlog2r_pos.le hlog2r_le hα.1.le
          have h2 : (4 * Real.log u * Real.log (Real.exp 1 + (k : ℝ))) ^ α =
              (4 : ℝ) ^ α * (Real.log u) ^ α * (Real.log (Real.exp 1 + (k : ℝ))) ^ α := by
            rw [Real.mul_rpow (by positivity) hlogek_pos.le,
              Real.mul_rpow (by norm_num) hlogu_pos.le]
          have h4α : (4 : ℝ) ^ α ≤ 4 := by
            simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hα.2.le
          rw [h2] at h1
          exact h1.trans (by gcongr)
        -- Lower bound the exponent by `log u`
        have hexp_ge_logu : Real.log u ≤ c * r / ((k : ℝ) * (Real.log (2 + r)) ^ α) := by
          have hsqrt_u : 64 / c ≤ Real.sqrt u := by
            have h1 : (64 / c) ^ 2 ≤ u := hU₀_ge_c.trans hu_gt_U₀.le
            calc 64 / c = Real.sqrt ((64 / c) ^ 2) := (Real.sqrt_sq (by positivity)).symm
              _ ≤ Real.sqrt u := Real.sqrt_le_sqrt h1
          have hcu : 16 * Real.sqrt u ≤ (c / 4) * u := by
            have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
            have h1 : 16 ≤ (c / 4) * Real.sqrt u := by
              have := mul_le_mul_of_nonneg_left hsqrt_u (show (0 : ℝ) ≤ c / 4 by positivity)
              have hc_simp : c / 4 * (64 / c) = 16 := by field_simp [hc.ne']; ring
              linarith
            calc 16 * Real.sqrt u ≤ ((c / 4) * Real.sqrt u) * Real.sqrt u :=
                  mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg u)
              _ = (c / 4) * (Real.sqrt u * Real.sqrt u) := mul_assoc _ _ _
              _ = (c / 4) * u := by rw [hsq]
          have hlog_pow : Real.log u * (Real.log u) ^ α ≤ (Real.log u) ^ 2 := by
            have h1 : (Real.log u) ^ α ≤ Real.log u := by
              simpa using Real.rpow_le_rpow_of_exponent_le hlogu_ge1 hα.2.le
            calc Real.log u * (Real.log u) ^ α ≤ Real.log u * Real.log u :=
                  mul_le_mul_of_nonneg_left h1 hlogu_pos.le
              _ = (Real.log u) ^ 2 := (sq _).symm
          have hlogu_mul : Real.log u * (4 * (Real.log u) ^ α) ≤ c * u := by
            have h16 := log_sq_le_sixteen_mul_sqrt hu_ge1
            linarith
          have hnum : Real.log u * ((k : ℝ) * (Real.log (2 + r)) ^ α) ≤ c * r := by
            calc Real.log u * ((k : ℝ) * (Real.log (2 + r)) ^ α)
                ≤ Real.log u * ((k : ℝ) * (4 * (Real.log u) ^ α *
                    (Real.log (Real.exp 1 + (k : ℝ))) ^ α)) := by
                  gcongr
              _ = (Real.log u * (4 * (Real.log u) ^ α)) * M := by dsimp only [M]; ring
              _ ≤ (c * u) * M := mul_le_mul_of_nonneg_right hlogu_mul hM_pos.le
              _ = c * r := by rw [hr_eq]; ring
          exact (le_div_iff₀ (mul_pos hk_pos hden_pos)).mpr hnum
        have hu_le_exp : u ≤ Real.exp (c * r / ((k : ℝ) * (Real.log (2 + r)) ^ α)) := by
          calc u = Real.exp (Real.log u) := (Real.exp_log hu_pos).symm
            _ ≤ Real.exp (c * r / ((k : ℝ) * (Real.log (2 + r)) ^ α)) :=
                Real.exp_le_exp.mpr hexp_ge_logu
        have h2pi_le_B₀ : 2 * Real.pi ≤ B₀ := by
          have hU1 : 1 ≤ U₀ := (by linarith [Real.exp_one_gt_d9] : (1 : ℝ) ≤ Real.exp 1).trans
            hU₀_ge_e
          calc 2 * Real.pi = 2 * Real.pi * 1 := (mul_one _).symm
            _ ≤ 2 * Real.pi * U₀ := mul_le_mul_of_nonneg_left hU1 (by positivity)
            _ ≤ B₀ := hB₀_ge
        have hM_le : M ≤ ((k : ℝ) + 1) * (Real.log (Real.exp 1 + (k : ℝ))) ^ α :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h1 : (2 * Real.pi) * M ≤
            B₀ * (((k : ℝ) + 1) * (Real.log (Real.exp 1 + (k : ℝ))) ^ α) :=
          mul_le_mul h2pi_le_B₀ hM_le hM_pos.le hB₀_pos.le
        calc 2 * Real.pi * r = (2 * Real.pi) * M * u := by rw [hr_eq]; ring
          _ ≤ B₀ * (((k : ℝ) + 1) * (Real.log (Real.exp 1 + (k : ℝ))) ^ α) *
                Real.exp (c * r / ((k : ℝ) * (Real.log (2 + r)) ^ α)) :=
              mul_le_mul h1 hu_le_exp hu_pos.le (by positivity)
    calc (2 * Real.pi * r) ^ k
        ≤ (B₀ * (((k : ℝ) + 1) * (Real.log (Real.exp 1 + (k : ℝ))) ^ α) *
            Real.exp (c * r / ((k : ℝ) * (Real.log (2 + r)) ^ α))) ^ k :=
          pow_le_pow_left₀ (by positivity) hbase k
      _ = B₀ ^ k * (((k : ℝ) + 1) * (Real.log (Real.exp 1 + (k : ℝ))) ^ α) ^ k *
            (Real.exp (c * r / ((k : ℝ) * (Real.log (2 + r)) ^ α))) ^ k := by
          rw [mul_pow, mul_pow]
      _ = qaWeight α 1 B₀ k * Real.exp (c * r / (Real.log (2 + r)) ^ α) := by
          rw [← Real.exp_nat_mul]
          unfold qaWeight
          rw [one_mul]
          congr 2
          field_simp [hk_pos.ne']

/-- Shifting the index of `qaWeight α A B (k + m)` by `m ≤ d` is absorbed by a uniform constant
factor and base rescaling. -/
private lemma qaWeight_add_le {α A B : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hA : 0 < A) (hB : 1 ≤ B)
    (d : ℕ) :
    ∃ (A₁ B₁ : ℝ), 0 < A₁ ∧ 1 ≤ B₁ ∧ ∀ k m : ℕ, m ≤ d →
      qaWeight α A B (k + m) ≤ qaWeight α A₁ B₁ k := by
  let C₀ : ℝ := (d : ℝ) + 1
  have hC₀_ge1 : 1 ≤ C₀ := by dsimp only [C₀]; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hC₀_pos : 0 < C₀ := by linarith
  let A₁ : ℝ := A * B ^ d * (C₀ ^ 2) ^ d * (3 : ℝ) ^ d
  let B₁ : ℝ := B * C₀ ^ 2 * (4 : ℝ) ^ d
  have hB₁_ge1 : 1 ≤ B₁ := by
    dsimp only [B₁]
    have h1 : (1 : ℝ) ≤ C₀ ^ 2 := one_le_pow₀ hC₀_ge1
    have h2 : (1 : ℝ) ≤ (4 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hB h1) h2
  have hA₁_pos : 0 < A₁ := by dsimp only [A₁]; positivity
  have hk1_le_2pow_all : ∀ j : ℕ, (j : ℝ) + 1 ≤ (2 : ℝ) ^ j := by
    intro j
    induction j with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ]; push_cast
      have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      linarith
  refine ⟨A₁, B₁, hA₁_pos, hB₁_ge1, fun k m hm ↦ ?_⟩
  have hm_le : (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast hm
  have hkm_le : ((k + m : ℕ) : ℝ) + 1 ≤ C₀ * ((k : ℝ) + 1) := by
    push_cast; dsimp only [C₀]
    nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) d]
  have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 + (k : ℝ)) := by
    simpa [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hlog_km_le : Real.log (Real.exp 1 + ((k + m : ℕ) : ℝ)) ≤
      C₀ * Real.log (Real.exp 1 + (k : ℝ)) := by
    have h1 : Real.exp 1 + ((k + m : ℕ) : ℝ) ≤ (Real.exp 1 + (k : ℝ)) ^ (d + 1) := by
      have hexp_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hbase_ge2 : (2 : ℝ) ≤ Real.exp 1 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hind : ∀ n : ℕ, Real.exp 1 + (k : ℝ) + (n : ℝ) ≤ (Real.exp 1 + (k : ℝ)) ^ (n + 1) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ]
          push_cast
          have hpow_ge1 : (1 : ℝ) ≤ (Real.exp 1 + (k : ℝ)) ^ (n + 1) :=
            one_le_pow₀ (by linarith)
          nlinarith
      have := hind d
      push_cast
      linarith
    have h2 : Real.log (Real.exp 1 + ((k + m : ℕ) : ℝ)) ≤
        Real.log ((Real.exp 1 + (k : ℝ)) ^ (d + 1)) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    simpa [C₀] using h2
  have hlog_km_ge1 : 1 ≤ Real.log (Real.exp 1 + ((k + m : ℕ) : ℝ)) := by
    simpa [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (by linarith [Nat.cast_nonneg (α := ℝ) (k + m)])
  have hrpow_km_le : (Real.log (Real.exp 1 + ((k + m : ℕ) : ℝ))) ^ α ≤
      C₀ * (Real.log (Real.exp 1 + (k : ℝ))) ^ α := by
    have h1 : (Real.log (Real.exp 1 + ((k + m : ℕ) : ℝ))) ^ α ≤
        (C₀ * Real.log (Real.exp 1 + (k : ℝ))) ^ α :=
      Real.rpow_le_rpow (by linarith) hlog_km_le hα.1.le
    rw [Real.mul_rpow hC₀_pos.le (by linarith)] at h1
    have hCα : C₀ ^ α ≤ C₀ := by
      simpa using Real.rpow_le_rpow_of_exponent_le hC₀_ge1 hα.2.le
    exact h1.trans (by gcongr)
  let base_k : ℝ := ((k : ℝ) + 1) * (Real.log (Real.exp 1 + (k : ℝ))) ^ α
  have hbase_ge1 : 1 ≤ base_k := by
    have h1 : 1 ≤ (Real.log (Real.exp 1 + (k : ℝ))) ^ α := Real.one_le_rpow hlog_ge1 hα.1.le
    dsimp only [base_k]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hbase_km : (((k + m : ℕ) : ℝ) + 1) * (Real.log (Real.exp 1 + ((k + m : ℕ) : ℝ))) ^ α ≤
      C₀ ^ 2 * base_k := by
    have hmul := mul_le_mul hkm_le hrpow_km_le
      (Real.rpow_nonneg (by linarith) _) (by positivity)
    refine hmul.trans_eq ?_
    dsimp only [base_k]; ring
  have hk1_le_2pow : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := hk1_le_2pow_all k
  have hbase_le_exp : base_k ≤ 3 * (4 : ℝ) ^ k := by
    have hlog_le : (Real.log (Real.exp 1 + (k : ℝ))) ^ α ≤ 3 * (2 : ℝ) ^ k := by
      have h1 : (Real.log (Real.exp 1 + (k : ℝ))) ^ α ≤ Real.log (Real.exp 1 + (k : ℝ)) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hlog_ge1 hα.2.le
      have h2 : Real.log (Real.exp 1 + (k : ℝ)) ≤ Real.exp 1 + (k : ℝ) := by
        have := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.exp 1 + (k : ℝ))
        linarith
      have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      nlinarith
    have hmul := mul_le_mul hk1_le_2pow hlog_le
      (Real.rpow_nonneg (by linarith) _) (by positivity)
    refine hmul.trans_eq ?_
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
  have hBm : B ^ m ≤ B ^ d := pow_le_pow_right₀ hB hm
  have hC0m : (C₀ ^ 2) ^ m ≤ (C₀ ^ 2) ^ d := pow_le_pow_right₀ (one_le_pow₀ hC₀_ge1) hm
  have hbasem : base_k ^ m ≤ (3 : ℝ) ^ d * ((4 : ℝ) ^ d) ^ k := by
    calc base_k ^ m ≤ base_k ^ d := pow_le_pow_right₀ hbase_ge1 hm
      _ ≤ (3 * (4 : ℝ) ^ k) ^ d := pow_le_pow_left₀ (by linarith) hbase_le_exp d
      _ = (3 : ℝ) ^ d * ((4 : ℝ) ^ k) ^ d := mul_pow _ _ _
      _ = (3 : ℝ) ^ d * ((4 : ℝ) ^ d) ^ k := by rw [← pow_mul, mul_comm k d, pow_mul]
  unfold qaWeight
  have hpow_km : ((((k + m : ℕ) : ℝ) + 1) * (Real.log (Real.exp 1 + ((k + m : ℕ) : ℝ))) ^ α) ^
      (k + m) ≤ (C₀ ^ 2 * base_k) ^ (k + m) :=
    pow_le_pow_left₀ (by positivity) hbase_km (k + m)
  calc A * B ^ (k + m) *
        ((((k + m : ℕ) : ℝ) + 1) * (Real.log (Real.exp 1 + ((k + m : ℕ) : ℝ))) ^ α) ^ (k + m)
      ≤ A * B ^ (k + m) * (C₀ ^ 2 * base_k) ^ (k + m) := by gcongr
    _ = A * (B ^ m * (C₀ ^ 2) ^ m * base_k ^ m) * (B ^ k * (C₀ ^ 2) ^ k * base_k ^ k) := by
        simp only [pow_add, mul_pow]; ring
    _ ≤ A * (B ^ d * (C₀ ^ 2) ^ d * ((3 : ℝ) ^ d * ((4 : ℝ) ^ d) ^ k)) *
          (B ^ k * (C₀ ^ 2) ^ k * base_k ^ k) := by gcongr
    _ = A₁ * B₁ ^ k * base_k ^ k := by
        dsimp only [A₁, B₁]; simp only [mul_pow]; ring

/-! ### 2. Unit-cube Sobolev `L² → C⁰` embedding -/

/-- Coordinate partial derivative on `Fin n → ℝ`. -/
private noncomputable def piPartial {n k : ℕ} (σ : Fin k → Fin n) (f : (Fin n → ℝ) → ℂ)
    (y : Fin n → ℝ) : ℂ :=
  iteratedFDeriv ℝ k f y (fun j ↦ Pi.single (σ j) (1 : ℝ))

/-- 1D FTC Sobolev `L¹ → C⁰` bound on `[0, 1]`:
`‖φ t‖ ≤ (∫ s in Icc 0 1, ‖φ s‖) + (∫ s in Icc 0 1, ‖deriv φ s‖)`. -/
private lemma norm_le_integral_add_integral_deriv_Icc {φ : ℝ → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖φ t‖ ≤ (∫ s in Icc (0 : ℝ) 1, ‖φ s‖) + ∫ s in Icc (0 : ℝ) 1, ‖deriv φ s‖ := by
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1, ‖φ t‖ ≤ ‖φ s‖ + ∫ u in Icc (0 : ℝ) 1, ‖deriv φ u‖ := by
    intro s hs
    have hftc : φ t - φ s = ∫ u in s..t, deriv φ u := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := t)
        (f := φ) (f' := deriv φ)
        (fun u _ ↦ (hφ.differentiable (by simp) u).hasDerivAt)
        ((hφ.continuous_deriv (by simp)).intervalIntegrable s t)
      exact this.symm
    have hsub_le : ‖φ t - φ s‖ ≤ ∫ u in Icc (0 : ℝ) 1, ‖deriv φ u‖ := by
      rw [hftc]
      have h1 : ‖∫ u in s..t, deriv φ u‖ ≤ ∫ u in Set.uIoc s t, ‖deriv φ u‖ := by
        rcases le_total s t with hst | hts
        · rw [intervalIntegral.integral_of_le hst, Set.uIoc_of_le hst]
          exact norm_integral_le_integral_norm _
        · rw [intervalIntegral.integral_symm, norm_neg, intervalIntegral.integral_of_le hts,
            Set.uIoc_of_ge hts]
          exact norm_integral_le_integral_norm _
      have hsub_set : Set.uIoc s t ⊆ Icc (0 : ℝ) 1 := by
        intro u hu
        rw [Set.uIoc] at hu
        exact ⟨le_trans (le_min hs.1 ht.1) hu.1.le, le_trans hu.2 (max_le hs.2 ht.2)⟩
      have hint_Icc : IntegrableOn (fun u ↦ ‖deriv φ u‖) (Icc (0 : ℝ) 1) volume :=
        ((hφ.continuous_deriv (by simp)).norm).continuousOn.integrableOn_compact isCompact_Icc
      exact h1.trans (MeasureTheory.setIntegral_mono_set hint_Icc
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall hsub_set))
    have htri : ‖φ t‖ ≤ ‖φ s‖ + ‖φ t - φ s‖ := by
      have := norm_add_le (φ s) (φ t - φ s)
      simpa using this
    linarith
  have hint_φ : IntegrableOn (fun s ↦ ‖φ s‖) (Icc (0 : ℝ) 1) volume :=
    (hφ.continuous.norm).continuousOn.integrableOn_compact isCompact_Icc
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ ‖φ t‖) (Icc (0 : ℝ) 1) volume :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hconst_d : IntegrableOn (fun _ : ℝ ↦ ∫ u in Icc (0 : ℝ) 1, ‖deriv φ u‖)
      (Icc (0 : ℝ) 1) volume := integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hmono := MeasureTheory.setIntegral_mono_on hconst_int (hint_φ.add hconst_d)
    measurableSet_Icc hpt
  dsimp only [Pi.add_apply] at hmono
  rw [MeasureTheory.integral_add hint_φ hconst_d, setIntegral_const, setIntegral_const] at hmono
  simpa [Real.volume_real_Icc_of_le zero_le_one] using hmono

/-- Unit-cube Sobolev `L¹ → C⁰` bound on `[0, 1]^n` via 1D-by-1D FTC induction. -/
private lemma norm_le_sum_piPartial_integral {n : ℕ} {f : (Fin n → ℝ) → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {x : Fin n → ℝ} (hx : x ∈ Set.univ.pi fun _ : Fin n ↦ Icc (0 : ℝ) 1) :
    ‖f x‖ ≤ ∑ m ∈ Finset.range (n + 1), ∑ σ : Fin m → Fin n,
      ∫ y in (Set.univ.pi fun _ : Fin n ↦ Icc (0 : ℝ) 1), ‖piPartial σ f y‖ := by
  induction n with
  | zero =>
    have hQ : (Set.univ.pi fun _ : Fin 0 ↦ Icc (0 : ℝ) 1) = Set.univ := by
      ext y; simp
    have hvol : volume.real (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
      rw [Measure.real,
        show (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi fun _ : Fin 0 ↦ Set.univ from by ext; simp,
        volume_pi_pi]
      simp
    rw [show (0 + 1 : ℕ) = 1 from rfl, Finset.range_one, Finset.sum_singleton, Fintype.sum_unique,
      hQ]
    have hconst : (fun y : Fin 0 → ℝ ↦ ‖piPartial (default : Fin 0 → Fin 0) f y‖) =
        fun _ ↦ ‖f x‖ := by
      ext y
      have hyx : y = x := Subsingleton.elim y x
      subst hyx
      simp [piPartial]
    rw [hconst, setIntegral_const, hvol, one_smul]
  | succ n ih =>
    let Qn : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Icc (0 : ℝ) 1
    let Qn1 : Set (Fin (n + 1) → ℝ) := Set.univ.pi fun _ : Fin (n + 1) ↦ Icc (0 : ℝ) 1
    let t₀ : ℝ := x 0
    let z₀ : Fin n → ℝ := Fin.tail x
    have ht₀ : t₀ ∈ Icc (0 : ℝ) 1 := hx 0 (mem_univ 0)
    have hz₀ : z₀ ∈ Qn := fun i _ ↦ hx i.succ (mem_univ i.succ)
    -- Affine inclusion `z ↦ Fin.cons s z`
    let consCLM : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
      ContinuousLinearMap.pi fun j : Fin (n + 1) ↦
        Fin.cases (0 : (Fin n → ℝ) →L[ℝ] ℝ) (fun i ↦ ContinuousLinearMap.proj i) j
    have hcons_eq : ∀ (s : ℝ) (z : Fin n → ℝ),
        (Fin.cons s z : Fin (n + 1) → ℝ) = Pi.single (0 : Fin (n + 1)) s + consCLM z := by
      intro s z; ext j
      refine Fin.cases ?_ ?_ j
      · simp [consCLM]
      · intro i; simp [consCLM, Fin.succ_ne_zero]
    have hcons_single : ∀ i : Fin n,
        consCLM (Pi.single i (1 : ℝ)) = Pi.single (Fin.succ i) (1 : ℝ) := by
      intro i; ext j
      refine Fin.cases ?_ ?_ j
      · simp [consCLM, Fin.succ_ne_zero]
      · intro i'; simp [consCLM, Pi.single_apply]
    have hcons_sm : ∀ s : ℝ,
        ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin n → ℝ ↦ (Fin.cons s z : Fin (n + 1) → ℝ)) := by
      intro s
      have heq : (fun z : Fin n → ℝ ↦ (Fin.cons s z : Fin (n + 1) → ℝ)) =
          fun z ↦ Pi.single (0 : Fin (n + 1)) s + consCLM z := funext (hcons_eq s)
      rw [heq]
      exact contDiff_const.add consCLM.contDiff
    have hpi_slice : ∀ (m : ℕ) (σ : Fin m → Fin n) (s : ℝ) (z : Fin n → ℝ),
        piPartial σ (fun w : Fin n → ℝ ↦ f (Fin.cons s w)) z =
          piPartial (Fin.succ ∘ σ) f (Fin.cons s z) := by
      intro m σ s z
      unfold piPartial
      have heq : (fun w : Fin n → ℝ ↦ f (Fin.cons s w)) =
          (fun y : Fin (n + 1) → ℝ ↦ f (Pi.single (0 : Fin (n + 1)) s + y)) ∘ consCLM := by
        ext w; simp [hcons_eq]
      rw [heq]
      have hfd1 := ContinuousLinearMap.iteratedFDeriv_comp_right
        (f := fun y : Fin (n + 1) → ℝ ↦ f (Pi.single (0 : Fin (n + 1)) s + y))
        consCLM (hf.comp (contDiff_const.add contDiff_id)) z (i := m) (by simp)
      rw [hfd1]
      simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, Function.comp_apply,
        hcons_single]
      have hadd : iteratedFDeriv ℝ m
          (fun y : Fin (n + 1) → ℝ ↦ f (Pi.single (0 : Fin (n + 1)) s + y)) (consCLM z) =
          iteratedFDeriv ℝ m f (Pi.single (0 : Fin (n + 1)) s + consCLM z) :=
        iteratedFDeriv_comp_add_left m (Pi.single (0 : Fin (n + 1)) s) (consCLM z) (f := f)
      rw [hadd, ← hcons_eq]
    have hderiv_slice : ∀ (m : ℕ) (σ : Fin m → Fin n) (z : Fin n → ℝ) (s : ℝ),
        deriv (fun r : ℝ ↦ piPartial (Fin.succ ∘ σ) f (Fin.cons r z)) s =
          piPartial (Fin.cons 0 (Fin.succ ∘ σ)) f (Fin.cons s z) := by
      intro m σ z s
      let ev : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ Fin (n + 1) → ℝ) ℂ →L[ℝ] ℂ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Fin (n + 1) → ℝ) ℂ
          (fun j ↦ Pi.single (Fin.succ (σ j)) (1 : ℝ))
      have hlin : HasDerivAt (fun r : ℝ ↦ (Fin.cons r z : Fin (n + 1) → ℝ))
          (Pi.single (0 : Fin (n + 1)) (1 : ℝ)) s := by
        have heq : (fun r : ℝ ↦ (Fin.cons r z : Fin (n + 1) → ℝ)) =
            fun r ↦ consCLM z + r • Pi.single (0 : Fin (n + 1)) (1 : ℝ) := by
          ext r j
          refine Fin.cases ?_ ?_ j
          · simp [consCLM]
          · intro i; simp [consCLM, Fin.succ_ne_zero]
        rw [heq]
        simpa using (hasDerivAt_const s (consCLM z)).fun_add
          ((hasDerivAt_id s).smul_const (Pi.single (0 : Fin (n + 1)) (1 : ℝ)))
      have hfd : HasFDerivAt (iteratedFDeriv ℝ m f)
          (fderiv ℝ (iteratedFDeriv ℝ m f) (Fin.cons s z)) (Fin.cons s z) :=
        ((hf.iteratedFDeriv_right (m := 1) (by simp)).differentiable (by norm_num) _).hasFDerivAt
      have hcomp : HasDerivAt (fun r : ℝ ↦ ev (iteratedFDeriv ℝ m f (Fin.cons r z)))
          (ev (fderiv ℝ (iteratedFDeriv ℝ m f) (Fin.cons s z)
            (Pi.single (0 : Fin (n + 1)) (1 : ℝ)))) s :=
        ev.hasFDerivAt.comp_hasDerivAt s (hfd.comp_hasDerivAt s hlin)
      change deriv (fun r : ℝ ↦ ev (iteratedFDeriv ℝ m f (Fin.cons r z))) s = _
      rw [hcomp.deriv]
      dsimp only [ev, ContinuousMultilinearMap.apply_apply]
      let dirM : Fin (m + 1) → (Fin (n + 1) → ℝ) := fun j ↦
        Pi.single (Fin.cons (α := fun _ ↦ Fin (n + 1)) 0 (Fin.succ ∘ σ) j) (1 : ℝ)
      have hsucc := iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := f) (n := m) (x := Fin.cons s z)
        (m := dirM)
      have h0 : dirM 0 = Pi.single (0 : Fin (n + 1)) (1 : ℝ) := by simp [dirM]
      have htail : Fin.tail dirM = fun j : Fin m ↦ Pi.single (Fin.succ (σ j)) (1 : ℝ) := by
        funext j; simp [Fin.tail, dirM]
      rw [h0, htail] at hsucc
      exact hsucc.symm
    -- Fubini on `Qn1` via `volume_preserving_piFinSuccAbove ... 0`
    have hfubini : ∀ (φ : (Fin (n + 1) → ℝ) → ℝ), Continuous φ →
        (∫ z in Qn, ∫ s in Icc (0 : ℝ) 1, φ (Fin.cons s z)) = ∫ y in Qn1, φ y := by
      intro φ hφ
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      have hmp : MeasurePreserving e volume (volume.prod volume) :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      have hpre : e ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Qn) = Qn1 := by
        ext y
        simp only [e, Qn, Qn1, Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi,
          MeasurableEquiv.piFinSuccAbove_apply]
        constructor
        · rintro ⟨h0, ht⟩ j
          refine Fin.cases h0 (fun i ↦ ?_) j
          exact ht i
        · intro hy
          exact ⟨hy 0, fun i ↦ hy i.succ⟩
      have hsymm_eq : ∀ p : ℝ × (Fin n → ℝ), e.symm p = Fin.cons p.1 p.2 := by
        intro p
        ext j
        refine Fin.cases ?_ ?_ j
        · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        · intro i; simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      have hint_prod : IntegrableOn (fun p : ℝ × (Fin n → ℝ) ↦ φ (Fin.cons p.1 p.2))
          (Icc (0 : ℝ) 1 ×ˢ Qn) (volume.prod volume) := by
        have hcont_p : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ φ (Fin.cons p.1 p.2)) := by
          have heq : (fun p : ℝ × (Fin n → ℝ) ↦ Fin.cons p.1 p.2) =
              fun p ↦ Pi.single (0 : Fin (n + 1)) p.1 + consCLM p.2 := by
            ext p j; exact congrFun (hcons_eq p.1 p.2) j
          rw [show (fun p : ℝ × (Fin n → ℝ) ↦ φ (Fin.cons p.1 p.2)) =
              φ ∘ (fun p : ℝ × (Fin n → ℝ) ↦ Pi.single (0 : Fin (n + 1)) p.1 + consCLM p.2) from
            funext fun p ↦ congrArg φ (hcons_eq p.1 p.2)]
          exact hφ.comp ((continuous_pi fun j ↦
            Fin.cases continuous_fst (fun _ ↦ continuous_const) j).add
              (consCLM.continuous.comp continuous_snd))
        have hcpt : IsCompact (Icc (0 : ℝ) 1 ×ˢ Qn) :=
          isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
        exact hcont_p.continuousOn.integrableOn_compact hcpt
      have hswap := MeasureTheory.integral_prod_symm
        (μ := volume.restrict (Icc (0 : ℝ) 1)) (ν := volume.restrict Qn)
        (f := fun p : ℝ × (Fin n → ℝ) ↦ φ (Fin.cons p.1 p.2))
        (by rwa [Measure.prod_restrict])
      rw [← hswap, Measure.prod_restrict]
      have hmp_symm := hmp.symm
      have hset : ∫ p in Icc (0 : ℝ) 1 ×ˢ Qn, φ (Fin.cons p.1 p.2) ∂(volume.prod volume) =
          ∫ y in e.symm ⁻¹' Qn1, φ (e.symm y) ∂(volume.prod volume) := by
        have heq_set : e.symm ⁻¹' Qn1 = Icc (0 : ℝ) 1 ×ˢ Qn := by
          ext p; simp [← hpre]
        rw [heq_set]
        refine setIntegral_congr_fun (measurableSet_Icc.prod
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)) fun p _ ↦ ?_
        rw [hsymm_eq]
      rw [hset]
      exact hmp_symm.setIntegral_preimage_emb e.symm.measurableEmbedding φ Qn1
    -- Apply IH to `g(z) := f (Fin.cons t₀ z)` and integrate the 1D FTC bound over `Qn`
    have hx_eq : Fin.cons t₀ z₀ = x := by
      ext j; refine Fin.cases rfl (fun _ ↦ rfl) j
    have hIH := ih (f := fun z : Fin n → ℝ ↦ f (Fin.cons t₀ z)) (hf.comp (hcons_sm t₀)) hz₀
    rw [hx_eq] at hIH
    have hstep_term : ∀ (m : ℕ) (σ : Fin m → Fin n),
        (∫ z in Qn, ‖piPartial σ (fun w ↦ f (Fin.cons t₀ w)) z‖) ≤
          (∫ y in Qn1, ‖piPartial (Fin.succ ∘ σ) f y‖) +
            ∫ y in Qn1, ‖piPartial (Fin.cons (α := fun _ ↦ Fin (n + 1)) 0 (Fin.succ ∘ σ)) f y‖ := by
      intro m σ
      have hcont1 : Continuous (fun y : Fin (n + 1) → ℝ ↦ ‖piPartial (Fin.succ ∘ σ) f y‖) :=
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Fin (n + 1) → ℝ) ℂ
          (fun j ↦ Pi.single (Fin.succ (σ j)) (1 : ℝ))).continuous.comp
            (hf.continuous_iteratedFDeriv (by simp))).norm
      have hcont2 : Continuous (fun y : Fin (n + 1) → ℝ ↦
          ‖piPartial (Fin.cons (α := fun _ ↦ Fin (n + 1)) 0 (Fin.succ ∘ σ)) f y‖) :=
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + 1) ↦ Fin (n + 1) → ℝ) ℂ
          (fun j ↦ Pi.single
            (Fin.cons (α := fun _ ↦ Fin (n + 1)) 0 (Fin.succ ∘ σ) j) (1 : ℝ))).continuous.comp
            (hf.continuous_iteratedFDeriv (by simp))).norm
      have hpt : ∀ z ∈ Qn,
          ‖piPartial σ (fun w ↦ f (Fin.cons t₀ w)) z‖ ≤
            (∫ s in Icc (0 : ℝ) 1, ‖piPartial (Fin.succ ∘ σ) f (Fin.cons s z)‖) +
              ∫ s in Icc (0 : ℝ) 1, ‖piPartial (Fin.cons 0 (Fin.succ ∘ σ)) f (Fin.cons s z)‖ := by
        intro z _
        rw [hpi_slice m σ t₀ z]
        have hray_sm : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ ↦ (Fin.cons r z : Fin (n + 1) → ℝ)) := by
          have heq : (fun r : ℝ ↦ (Fin.cons r z : Fin (n + 1) → ℝ)) =
              fun r ↦ consCLM z + r • Pi.single (0 : Fin (n + 1)) (1 : ℝ) := by
            ext r j
            refine Fin.cases (by simp [consCLM])
              (fun i ↦ by simp [consCLM, Fin.succ_ne_zero]) j
          rw [heq]
          exact contDiff_const.add (contDiff_id.smul contDiff_const)
        have hφ_sm : ContDiff ℝ (⊤ : ℕ∞)
            (fun r : ℝ ↦ piPartial (Fin.succ ∘ σ) f (Fin.cons r z)) := by
          have heq : (fun r : ℝ ↦ piPartial (Fin.succ ∘ σ) f (Fin.cons r z)) =
              (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ Fin (n + 1) → ℝ) ℂ
                (fun j ↦ Pi.single (Fin.succ (σ j)) (1 : ℝ))) ∘
                (iteratedFDeriv ℝ m f) ∘ (fun r : ℝ ↦ Fin.cons r z) := rfl
          rw [heq]
          exact (ContinuousMultilinearMap.apply ℝ _ ℂ _).contDiff.comp
            ((hf.iteratedFDeriv_right (m := (⊤ : ℕ∞)) (by simp)).comp hray_sm)
        have h1d := norm_le_integral_add_integral_deriv_Icc hφ_sm ht₀
        refine h1d.trans_eq ?_
        congr 1
        refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
        rw [hderiv_slice m σ z s]
      have hQn_cpt : IsCompact Qn := isCompact_univ_pi fun _ ↦ isCompact_Icc
      have hQn_meas : MeasurableSet Qn := hQn_cpt.measurableSet
      have hintL : IntegrableOn
          (fun z ↦ ‖piPartial σ (fun w ↦ f (Fin.cons t₀ w)) z‖) Qn volume := by
        have hcontL : Continuous (fun z ↦ ‖piPartial σ (fun w ↦ f (Fin.cons t₀ w)) z‖) := by
          have heq : (fun z ↦ ‖piPartial σ (fun w ↦ f (Fin.cons t₀ w)) z‖) =
              fun z ↦ ‖piPartial (Fin.succ ∘ σ) f (Fin.cons t₀ z)‖ :=
            funext fun z ↦ congrArg norm (hpi_slice m σ t₀ z)
          rw [heq]
          exact hcont1.comp (hcons_sm t₀).continuous
        exact hcontL.continuousOn.integrableOn_compact hQn_cpt
      have hintR : ∀ (ψ : (Fin (n + 1) → ℝ) → ℝ), Continuous ψ →
          IntegrableOn (fun z ↦ ∫ s in Icc (0 : ℝ) 1, ψ (Fin.cons s z)) Qn volume := by
        intro ψ hψ
        have hcont_p : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ ψ (Fin.cons p.1 p.2)) := by
          rw [show (fun p : ℝ × (Fin n → ℝ) ↦ ψ (Fin.cons p.1 p.2)) =
              ψ ∘ (fun p : ℝ × (Fin n → ℝ) ↦ Pi.single (0 : Fin (n + 1)) p.1 + consCLM p.2) from
            funext fun p ↦ congrArg ψ (hcons_eq p.1 p.2)]
          exact hψ.comp ((continuous_pi fun j ↦
            Fin.cases continuous_fst (fun _ ↦ continuous_const) j).add
              (consCLM.continuous.comp continuous_snd))
        have hint_p : IntegrableOn (fun p : ℝ × (Fin n → ℝ) ↦ ψ (Fin.cons p.1 p.2))
            (Icc (0 : ℝ) 1 ×ˢ Qn) (volume.prod volume) :=
          hcont_p.continuousOn.integrableOn_compact (isCompact_Icc.prod hQn_cpt)
        rw [IntegrableOn, ← Measure.prod_restrict] at hint_p
        exact hint_p.integral_prod_right
      have hmono := MeasureTheory.setIntegral_mono_on hintL
        ((hintR _ hcont1).add (hintR _ hcont2)) hQn_meas hpt
      simp only [Pi.add_apply] at hmono
      rw [MeasureTheory.integral_add (hintR _ hcont1) (hintR _ hcont2),
        hfubini _ hcont1, hfubini _ hcont2] at hmono
      exact hmono
    -- Combine the two disjoint families `Fin.succ ∘ σ` and `Fin.cons 0 (Fin.succ ∘ σ)`
    let I : ∀ {m : ℕ}, (Fin m → Fin (n + 1)) → ℝ := fun τ ↦ ∫ y in Qn1, ‖piPartial τ f y‖
    have hI_nn : ∀ {m : ℕ} (τ : Fin m → Fin (n + 1)), 0 ≤ I τ := fun τ ↦
      setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun _ _ ↦ norm_nonneg _
    have hsum1 : ∑ m ∈ Finset.range (n + 1), ∑ σ : Fin m → Fin n,
          ∫ z in Qn, ‖piPartial σ (fun w ↦ f (Fin.cons t₀ w)) z‖ ≤
        (∑ m ∈ Finset.range (n + 1), ∑ σ : Fin m → Fin n, I (Fin.succ ∘ σ)) +
          ∑ m ∈ Finset.range (n + 1), ∑ σ : Fin m → Fin n, I (Fin.cons 0 (Fin.succ ∘ σ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun σ _ ↦ hstep_term m σ
    have hcomb : (∑ m ∈ Finset.range (n + 1), ∑ σ : Fin m → Fin n, I (Fin.succ ∘ σ)) +
          (∑ m ∈ Finset.range (n + 1), ∑ σ : Fin m → Fin n, I (Fin.cons 0 (Fin.succ ∘ σ))) ≤
        ∑ m ∈ Finset.range (n + 2), ∑ τ : Fin m → Fin (n + 1), I τ := by
      -- Reindex the second sum from `m` to `m + 1` and split by `m = 0`, `1 ≤ m ≤ n`, `n + 1`
      rw [Finset.sum_range_succ' (fun m ↦ ∑ σ : Fin m → Fin n, I (Fin.succ ∘ σ)) n]
      rw [Finset.sum_range_succ' (fun m ↦ ∑ τ : Fin m → Fin (n + 1), I τ) (n + 1)]
      rw [Finset.sum_range_succ (fun m ↦ ∑ σ : Fin m → Fin n, I (Fin.cons 0 (Fin.succ ∘ σ))) n]
      rw [Finset.sum_range_succ (fun m ↦ ∑ τ : Fin (m + 1) → Fin (n + 1), I τ) n]
      have h0_eq : (∑ σ : Fin 0 → Fin n, I (Fin.succ ∘ σ)) =
          ∑ τ : Fin 0 → Fin (n + 1), I τ := by
        rw [Fintype.sum_unique, Fintype.sum_unique]
        congr 1; exact Subsingleton.elim _ _
      have htop_le : (∑ σ : Fin n → Fin n, I (Fin.cons 0 (Fin.succ ∘ σ))) ≤
          ∑ τ : Fin (n + 1) → Fin (n + 1), I τ := by
        let gtop : (Fin n → Fin n) → (Fin (n + 1) → Fin (n + 1)) :=
          fun σ ↦ Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ σ)
        have hinj : Function.Injective gtop := by
          intro σ₁ σ₂ h; funext j
          have := congrFun h j.succ
          simpa [gtop] using this
        have h1 : (∑ σ : Fin n → Fin n, I (gtop σ)) =
            ∑ τ ∈ Finset.univ.image gtop, I τ :=
          (Finset.sum_image fun _ _ _ _ h ↦ hinj h).symm
        change (∑ σ : Fin n → Fin n, I (gtop σ)) ≤ _
        rw [h1]
        exact Finset.sum_le_univ_sum_of_nonneg fun τ ↦ hI_nn τ
      have hmid_le : ∀ m ∈ Finset.range n,
          (∑ σ : Fin (m + 1) → Fin n, I (Fin.succ ∘ σ)) +
            (∑ σ : Fin m → Fin n, I (Fin.cons 0 (Fin.succ ∘ σ))) ≤
          ∑ τ : Fin (m + 1) → Fin (n + 1), I τ := by
        intro m _
        let g1 : (Fin (m + 1) → Fin n) → (Fin (m + 1) → Fin (n + 1)) := fun σ ↦ Fin.succ ∘ σ
        let g2 : (Fin m → Fin n) → (Fin (m + 1) → Fin (n + 1)) :=
          fun σ ↦ Fin.cons (0 : Fin (n + 1)) (Fin.succ ∘ σ)
        let S1 : Finset (Fin (m + 1) → Fin (n + 1)) := Finset.univ.image g1
        let S2 : Finset (Fin (m + 1) → Fin (n + 1)) := Finset.univ.image g2
        have hinj1 : Function.Injective g1 := by
          intro σ₁ σ₂ h; funext j; exact Fin.succ_injective _ (congrFun h j)
        have hinj2 : Function.Injective g2 := by
          intro σ₁ σ₂ h; funext j
          have := congrFun h j.succ
          simpa [g2] using this
        have hdisj : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]
          intro τ h1 h2
          rcases Finset.mem_image.mp h1 with ⟨σ₁, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨σ₂, _, hEq⟩
          have h0 := congrFun hEq 0
          simp only [g1, g2, Function.comp_apply, Fin.cons_zero] at h0
          exact Fin.succ_ne_zero (σ₁ 0) h0.symm
        change (∑ σ : Fin (m + 1) → Fin n, I (g1 σ)) + (∑ σ : Fin m → Fin n, I (g2 σ)) ≤ _
        rw [← Finset.sum_image (f := I) (g := g1) (fun _ _ _ _ h ↦ hinj1 h),
            ← Finset.sum_image (f := I) (g := g2) (fun _ _ _ _ h ↦ hinj2 h),
            ← Finset.sum_union hdisj]
        exact Finset.sum_le_univ_sum_of_nonneg fun τ ↦ hI_nn τ
      have hmid_sum := Finset.sum_le_sum hmid_le
      rw [Finset.sum_add_distrib] at hmid_sum
      linarith
    exact hIH.trans (hsum1.trans hcomb)

/-- Composition of `iteratedPartial` derivatives:
`iteratedPartial σ (iteratedPartial τ u) = iteratedPartial (Fin.append σ τ) u`. -/
private lemma iteratedPartial_iteratedPartial {m k : ℕ} (σ : Fin m → Fin d) (τ : Fin k → Fin d)
    {u : ℝᵈ → ℂ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ∀ x : ℝᵈ, iteratedPartial σ (iteratedPartial τ u) x =
      iteratedPartial (Fin.append σ τ) u x := by
  have hcast : ∀ (n₁ n₂ : ℕ) (h : n₁ = n₂) (v₁ : Fin n₁ → ℝᵈ) (v₂ : Fin n₂ → ℝᵈ) (x : ℝᵈ),
      (∀ j : Fin n₁, v₁ j = v₂ (j.cast h)) →
      iteratedFDeriv ℝ n₁ u x v₁ = iteratedFDeriv ℝ n₂ u x v₂ := by
    rintro n₁ _ rfl v₁ v₂ x hv
    congr 1; funext j; exact hv j
  induction m with
  | zero =>
    intro x
    rw [iteratedPartial_zero]
    unfold iteratedPartial
    refine hcast k (0 + k) (Nat.zero_add k).symm _ _ x fun j ↦ ?_
    congr 1
    simp [Fin.append, Fin.addCases]
  | succ m ih =>
    intro x
    let σ' : Fin m → Fin d := Fin.tail σ
    have hstep : iteratedPartial σ (iteratedPartial τ u) x =
        fderiv ℝ (iteratedPartial σ' (iteratedPartial τ u)) x
          (EuclideanSpace.single (σ 0) (1 : ℝ)) := by
      change iteratedFDeriv ℝ (m + 1) (iteratedPartial τ u) x
        (fun j ↦ EuclideanSpace.single (σ j) (1 : ℝ)) = _
      have hsucc := iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := iteratedPartial τ u) (n := m)
        (x := x) (m := fun j : Fin (m + 1) ↦ EuclideanSpace.single (σ j) (1 : ℝ))
      rw [hsucc]
      let ev : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ ℝᵈ) ℂ →L[ℝ] ℂ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ ℝᵈ) ℂ
          (fun j ↦ EuclideanSpace.single (σ' j) (1 : ℝ))
      have huτ : ContDiff ℝ (⊤ : ℕ∞) (iteratedPartial τ u) :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝᵈ) ℂ
          (fun j ↦ EuclideanSpace.single (τ j) (1 : ℝ))).contDiff.comp
            (hu.iteratedFDeriv_right (m := (⊤ : ℕ∞)) (by simp))
      have hfd : HasFDerivAt (iteratedFDeriv ℝ m (iteratedPartial τ u))
          (fderiv ℝ (iteratedFDeriv ℝ m (iteratedPartial τ u)) x) x :=
        ((huτ.iteratedFDeriv_right (m := 1) (by simp)).differentiable (by norm_num) _).hasFDerivAt
      have hcomp := (ev.hasFDerivAt.comp x hfd).fderiv
      have htail : Fin.tail (fun j : Fin (m + 1) ↦ EuclideanSpace.single (σ j) (1 : ℝ)) =
          fun j : Fin m ↦ EuclideanSpace.single (σ' j) (1 : ℝ) := rfl
      rw [htail]
      change ev (fderiv ℝ (iteratedFDeriv ℝ m (iteratedPartial τ u)) x
        (EuclideanSpace.single (σ 0) (1 : ℝ))) = _
      have hev_eq : (ev ∘ iteratedFDeriv ℝ m (iteratedPartial τ u)) =
          iteratedPartial σ' (iteratedPartial τ u) := rfl
      rw [← hev_eq, hcomp]
      rfl
    rw [hstep]
    have hfun : iteratedPartial σ' (iteratedPartial τ u) = iteratedPartial (Fin.append σ' τ) u :=
      funext (ih σ')
    rw [hfun]
    -- Compute `fderiv ℝ (iteratedPartial (Fin.append σ' τ) u) x (e_{σ 0})`
    let ρ : Fin (m + k) → Fin d := Fin.append σ' τ
    let evρ : ContinuousMultilinearMap ℝ (fun _ : Fin (m + k) ↦ ℝᵈ) ℂ →L[ℝ] ℂ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + k) ↦ ℝᵈ) ℂ
        (fun j ↦ EuclideanSpace.single (ρ j) (1 : ℝ))
    have hfdρ : HasFDerivAt (iteratedFDeriv ℝ (m + k) u)
        (fderiv ℝ (iteratedFDeriv ℝ (m + k) u) x) x :=
      ((hu.iteratedFDeriv_right (m := 1) (by simp)).differentiable (by norm_num) _).hasFDerivAt
    have hcompρ := (evρ.hasFDerivAt.comp x hfdρ).fderiv
    have hevρ_eq : (evρ ∘ iteratedFDeriv ℝ (m + k) u) = iteratedPartial ρ u := rfl
    rw [← hevρ_eq, hcompρ]
    simp only [ContinuousLinearMap.comp_apply, evρ, ContinuousMultilinearMap.apply_apply]
    let ρ' : Fin (m + k + 1) → Fin d := Fin.cons (σ 0) ρ
    have hsucc_u := iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := u) (n := m + k) (x := x)
      (m := fun j : Fin (m + k + 1) ↦ EuclideanSpace.single (ρ' j) (1 : ℝ))
    have h0_u : ρ' 0 = σ 0 := Fin.cons_zero _ _
    have htail_u : Fin.tail (fun j : Fin (m + k + 1) ↦ EuclideanSpace.single (ρ' j) (1 : ℝ)) =
        fun j : Fin (m + k) ↦ EuclideanSpace.single (ρ j) (1 : ℝ) := by
      funext j; simp [Fin.tail, ρ']
    rw [h0_u, htail_u] at hsucc_u
    rw [← hsucc_u]
    -- Reindex `m + k + 1` vs `(m + 1) + k`
    have hdim : m + k + 1 = m + 1 + k := by omega
    refine hcast (m + k + 1) (m + 1 + k) hdim _ _ x fun j ↦ ?_
    congr 1
    dsimp only [ρ']
    refine Fin.cases ?_ ?_ j
    · simp [Fin.append, Fin.addCases]; congr 1
    · intro j'
      simp only [Fin.cons_succ, ρ]
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j'
      · simp [Fin.append, Fin.addCases, σ', Fin.tail]
        congr 1
      · rw [Fin.append_right]
        have h1 : Fin.cast hdim (Fin.natAdd m b).succ = Fin.natAdd (m + 1) b := by
          ext; simp [Fin.natAdd]; omega
        rw [h1, Fin.append_right]

/-- **Unit-box Sobolev `L² → C⁰` embedding:** for every smooth `u : ℝᵈ → ℂ`, `a : Fin d → ℝ`,
`k : ℕ`, `τ : Fin k → Fin d`, and `x ∈ box a 1`,
`‖iteratedPartial τ u x‖ ^ 2 ≤
  ((d + 1) * (d + 1) ^ d) * ∑ m ∈ Finset.range (d + 1),
    ∑ ρ : Fin (m + k) → Fin d, ∫ y in box a 1, ‖iteratedPartial ρ u y‖ ^ 2`. -/
lemma norm_iteratedPartial_sq_le_sobolev_box {u : ℝᵈ → ℂ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (a : Fin d → ℝ) {k : ℕ} (τ : Fin k → Fin d) {x : ℝᵈ} (hx : x ∈ box a 1) :
    ‖iteratedPartial τ u x‖ ^ 2 ≤
      ((d + 1 : ℝ) * ((d : ℝ) + 1) ^ d) *
        ∑ m ∈ Finset.range (d + 1),
          ∑ ρ : Fin (m + k) → Fin d, ∫ y in box a 1, ‖iteratedPartial ρ u y‖ ^ 2 := by
  let aVec : ℝᵈ := (EuclideanSpace.equiv (Fin d) ℝ).symm a
  let v : ℝᵈ → ℂ := fun z ↦ iteratedPartial τ u (aVec + z)
  have huτ : ContDiff ℝ (⊤ : ℕ∞) (iteratedPartial τ u) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝᵈ) ℂ
      (fun j ↦ EuclideanSpace.single (τ j) (1 : ℝ))).contDiff.comp
        (hu.iteratedFDeriv_right (m := (⊤ : ℕ∞)) (by simp))
  have hv_sm : ContDiff ℝ (⊤ : ℕ∞) v := huτ.comp (contDiff_const.add contDiff_id)
  let e : (Fin d → ℝ) ≃L[ℝ] ℝᵈ := (EuclideanSpace.equiv (Fin d) ℝ).symm
  let f : (Fin d → ℝ) → ℂ := v ∘ e
  have hf_sm : ContDiff ℝ (⊤ : ℕ∞) f := hv_sm.comp e.contDiff
  let x₀ : Fin d → ℝ := fun i ↦ x.ofLp i - a i
  have hx₀ : x₀ ∈ Set.univ.pi fun _ : Fin d ↦ Icc (0 : ℝ) 1 := by
    intro i _
    have hxi : a i ≤ x.ofLp i ∧ x.ofLp i ≤ a i + 1 := hx i (mem_univ i)
    exact ⟨by linarith, by linarith⟩
  have hfx₀ : f x₀ = iteratedPartial τ u x := by
    dsimp only [f, v, Function.comp_apply]
    congr 1
    ext i
    simp [aVec, e, x₀]
  have hL1 := norm_le_sum_piPartial_integral hf_sm hx₀
  rw [hfx₀] at hL1
  -- Convert each `piPartial σ f` back to `iteratedPartial (Fin.append σ τ) u` on `box a 1`
  have hpi_eq : ∀ (m : ℕ) (σ : Fin m → Fin d) (y : Fin d → ℝ),
      piPartial σ f y = iteratedPartial (Fin.append σ τ) u (aVec + e y) := by
    intro m σ y
    unfold piPartial
    have hfd := ContinuousLinearMap.iteratedFDeriv_comp_right (f := v) e.toContinuousLinearMap
      hv_sm y (i := m) (by simp)
    change iteratedFDeriv ℝ m (v ∘ e.toContinuousLinearMap) y
      (fun j ↦ Pi.single (σ j) (1 : ℝ)) = _
    rw [hfd]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have he_single : ∀ i : Fin d,
        e.toContinuousLinearMap (Pi.single i (1 : ℝ)) = EuclideanSpace.single i (1 : ℝ) := by
      intro i; ext j; simp [e, EuclideanSpace.single]
    simp_rw [he_single]
    have htrans : iteratedFDeriv ℝ m v (e y) =
        iteratedFDeriv ℝ m (iteratedPartial τ u) (aVec + e y) :=
      iteratedFDeriv_comp_add_left m aVec (e y) (f := iteratedPartial τ u)
    change iteratedFDeriv ℝ m v (e y) (fun j ↦ EuclideanSpace.single (σ j) (1 : ℝ)) = _
    rw [htrans]
    exact iteratedPartial_iteratedPartial σ τ hu (aVec + e y)
  have hint_eq : ∀ (m : ℕ) (σ : Fin m → Fin d),
      (∫ y in (Set.univ.pi fun _ : Fin d ↦ Icc (0 : ℝ) 1), ‖piPartial σ f y‖) =
        ∫ z in box a 1, ‖iteratedPartial (Fin.append σ τ) u z‖ := by
    intro m σ
    have hmp1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
    have hmp2 := MeasureTheory.measurePreserving_add_left (volume : Measure ℝᵈ) aVec
    have hmp := hmp2.comp hmp1
    let gMap : (Fin d → ℝ) → ℝᵈ :=
      (fun x ↦ aVec + x) ∘ ⇑(MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.symm
    have hgMap_eq : ∀ y : Fin d → ℝ, gMap y = aVec + e y := fun _ ↦ rfl
    have hpre : gMap ⁻¹' box a 1 = Set.univ.pi fun _ : Fin d ↦ Icc (0 : ℝ) 1 := by
      ext y
      simp only [box, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc]
      constructor
      · intro hy i
        have := hy i
        change a i ≤ (aVec + e y).ofLp i ∧ (aVec + e y).ofLp i ≤ a i + 1 at this
        have hcoord : (aVec + e y).ofLp i = a i + y i := rfl
        rw [hcoord] at this
        exact ⟨by linarith, by linarith⟩
      · intro hy i
        change a i ≤ (aVec + e y).ofLp i ∧ (aVec + e y).ofLp i ≤ a i + 1
        have hcoord : (aVec + e y).ofLp i = a i + y i := rfl
        rw [hcoord]
        exact ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩
    have hemb : MeasurableEmbedding gMap :=
      (MeasurableEquiv.addLeft aVec).measurableEmbedding.comp
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.symm.measurableEmbedding
    have hres := hmp.setIntegral_preimage_emb hemb
      (fun z ↦ ‖iteratedPartial (Fin.append σ τ) u z‖) (box a 1)
    change ∫ y in gMap ⁻¹' box a 1, ‖iteratedPartial (Fin.append σ τ) u (gMap y)‖ = _ at hres
    rw [hpre] at hres
    rw [← hres]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun y _ ↦ ?_
    rw [hgMap_eq, hpi_eq m σ y]
  simp_rw [hint_eq] at hL1
  -- Cauchy–Schwarz on `box a 1` (volume 1) for each term, and discrete Cauchy–Schwarz over `(m, σ)`
  have hcs_box : ∀ (m : ℕ) (σ : Fin m → Fin d),
      (∫ z in box a 1, ‖iteratedPartial (Fin.append σ τ) u z‖) ^ 2 ≤
        ∫ z in box a 1, ‖iteratedPartial (Fin.append σ τ) u z‖ ^ 2 := by
    intro m σ
    have hvol1 : volume.real (box a 1 : Set ℝᵈ) = 1 := by
      rw [Measure.real, volume_box_eq a zero_le_one, one_pow,
        ENNReal.ofReal_one, ENNReal.toReal_one]
    let φ : ℝᵈ → ℝ := fun z ↦ ‖iteratedPartial (Fin.append σ τ) u z‖
    have hcont : Continuous φ := (continuous_iteratedPartial (Fin.append σ τ) hu).norm
    have hbox_cpt : IsCompact (box a 1 : Set ℝᵈ) := by
      have heq : (box a 1 : Set ℝᵈ) = e '' Set.univ.pi fun i : Fin d ↦ Icc (a i) (a i + 1) := by
        ext z
        simp only [box, Set.mem_preimage, Set.mem_image]
        constructor
        · intro hz; exact ⟨EuclideanSpace.equiv (Fin d) ℝ z, hz, by simp [e]⟩
        · rintro ⟨w', hw', rfl⟩
          rw [(EuclideanSpace.equiv (Fin d) ℝ).apply_symm_apply]; exact hw'
      rw [heq]
      exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.continuous
    have hint1 : IntegrableOn φ (box a 1) volume := hcont.continuousOn.integrableOn_compact hbox_cpt
    have hint2 : IntegrableOn (fun z ↦ φ z ^ 2) (box a 1) volume :=
      (hcont.pow 2).continuousOn.integrableOn_compact hbox_cpt
    let c₀ : ℝ := ∫ z in box a 1, φ z
    have hnn : 0 ≤ ∫ z in box a 1, (φ z - c₀) ^ 2 :=
      setIntegral_nonneg hbox_cpt.measurableSet fun _ _ ↦ sq_nonneg _
    have hexp : (fun z : ℝᵈ ↦ (φ z - c₀) ^ 2) = fun z ↦ (φ z ^ 2 - (2 * c₀) * φ z) + c₀ ^ 2 := by
      ext z; ring
    have hint_c : IntegrableOn (fun _ : ℝᵈ ↦ c₀ ^ 2) (box a 1) volume :=
      integrableOn_const (hs := hbox_cpt.measure_lt_top.ne)
    have hint_12 : IntegrableOn (fun z : ℝᵈ ↦ φ z ^ 2 - (2 * c₀) * φ z) (box a 1) volume :=
      hint2.sub (hint1.const_mul (2 * c₀))
    rw [hexp, MeasureTheory.integral_add hint_12 hint_c,
      MeasureTheory.integral_sub hint2 (hint1.const_mul (2 * c₀)), MeasureTheory.integral_const_mul,
      setIntegral_const, smul_eq_mul, hvol1, one_mul] at hnn
    dsimp only [c₀] at hnn
    linarith
  -- Discrete Cauchy–Schwarz on `S := (Finset.range (d + 1)).sigma (fun m ↦ Finset.univ)`
  let S : Finset (Σ m : ℕ, (Fin m → Fin d)) :=
    (Finset.range (d + 1)).sigma fun m ↦ (Finset.univ : Finset (Fin m → Fin d))
  have hS_card : (S.card : ℝ) ≤ (d + 1 : ℝ) * ((d : ℝ) + 1) ^ d := by
    rw [Finset.card_sigma]
    push_cast
    have hle : ∀ m ∈ Finset.range (d + 1), ((Finset.univ : Finset (Fin m → Fin d)).card : ℝ) ≤
        ((d : ℝ) + 1) ^ d := by
      intro m hm
      have hm_le : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      push_cast
      calc (d : ℝ) ^ m ≤ ((d : ℝ) + 1) ^ m :=
            pow_le_pow_left₀ (Nat.cast_nonneg d) (by linarith) m
        _ ≤ ((d : ℝ) + 1) ^ d :=
            pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) hm_le
    calc ∑ m ∈ Finset.range (d + 1), ((Finset.univ : Finset (Fin m → Fin d)).card : ℝ)
        ≤ ∑ _m ∈ Finset.range (d + 1), ((d : ℝ) + 1) ^ d := Finset.sum_le_sum hle
      _ = (d + 1 : ℝ) * ((d : ℝ) + 1) ^ d := by simp [Finset.sum_const]
  let gTerm : (Σ m : ℕ, (Fin m → Fin d)) → ℝ := fun p ↦
    ∫ z in box a 1, ‖iteratedPartial (Fin.append p.2 τ) u z‖
  have hL1_S : ‖iteratedPartial τ u x‖ ≤ ∑ p ∈ S, gTerm p := by
    simpa [S, Finset.sum_sigma, gTerm] using hL1
  have hsq_S : (∑ p ∈ S, gTerm p) ^ 2 ≤ (S.card : ℝ) * ∑ p ∈ S, (gTerm p) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hsum_le : ∑ p ∈ S, (gTerm p) ^ 2 ≤
      ∑ m ∈ Finset.range (d + 1),
        ∑ ρ : Fin (m + k) → Fin d, ∫ y in box a 1, ‖iteratedPartial ρ u y‖ ^ 2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have h1 : (∑ σ : Fin m → Fin d, (gTerm ⟨m, σ⟩) ^ 2) ≤
        ∑ σ : Fin m → Fin d, ∫ y in box a 1, ‖iteratedPartial (Fin.append σ τ) u y‖ ^ 2 :=
      Finset.sum_le_sum fun σ _ ↦ hcs_box m σ
    refine h1.trans ?_
    have hinj : Function.Injective (fun σ : Fin m → Fin d ↦ Fin.append σ τ) := by
      intro σ₁ σ₂ h; funext j
      have := congrFun h (Fin.castAdd k j)
      simpa [Fin.append, Fin.addCases] using this
    rw [← Finset.sum_image (f := fun ρ : Fin (m + k) → Fin d ↦
          ∫ y in box a 1, ‖iteratedPartial ρ u y‖ ^ 2)
        (g := fun σ : Fin m → Fin d ↦ Fin.append σ τ) (fun _ _ _ _ h ↦ hinj h)]
    exact Finset.sum_le_univ_sum_of_nonneg fun ρ ↦
      setIntegral_nonneg (by
        have heq : (box a 1 : Set ℝᵈ) =
            (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
              (Set.univ.pi fun i : Fin d ↦ Icc (a i) (a i + 1)) := rfl
        rw [heq]
        exact (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc))
        fun _ _ ↦ sq_nonneg _
  have hsum_nn : 0 ≤ ∑ p ∈ S, (gTerm p) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc ‖iteratedPartial τ u x‖ ^ 2
      ≤ (∑ p ∈ S, gTerm p) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hL1_S 2
    _ ≤ (S.card : ℝ) * ∑ p ∈ S, (gTerm p) ^ 2 := hsq_S
    _ ≤ ((d + 1 : ℝ) * ((d : ℝ) + 1) ^ d) *
          ∑ m ∈ Finset.range (d + 1),
            ∑ ρ : Fin (m + k) → Fin d, ∫ y in box a 1, ‖iteratedPartial ρ u y‖ ^ 2 :=
        mul_le_mul hS_card hsum_le hsum_nn (by positivity)

/-! ### 3. Smooth inverse-Fourier representative and Plancherel derivative energy -/

/-- Plancherel identity for `L¹ ∩ L²` functions: `∫ x, ‖𝓕⁻ ψ x‖² = ∫ ξ, ‖ψ ξ‖²`. -/
lemma integral_norm_sq_fourierInv_eq {ψ : ℝᵈ → ℂ} (hψ1 : Integrable ψ (volume : Measure ℝᵈ))
    (hψ2 : MemLp ψ 2 (volume : Measure ℝᵈ)) :
    ∫ x : ℝᵈ, ‖𝓕⁻ ψ x‖ ^ 2 = ∫ ξ : ℝᵈ, ‖ψ ξ‖ ^ 2 := by
  let Ψ : Lp ℂ 2 (volume : Measure ℝᵈ) := hψ2.toLp ψ
  let u : Lp ℂ 2 (volume : Measure ℝᵈ) := 𝓕⁻ Ψ
  have hFu_eq : 𝓕 u = Ψ := fourier_fourierInv_eq Ψ
  have hFu_ae : ((𝓕 u : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) =ᵐ[volume] ψ := by
    rw [hFu_eq]
    exact MemLp.coeFn_toLp hψ2
  have hFu_int : Integrable ((𝓕 u : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) volume :=
    hψ1.congr hFu_ae.symm
  have hu_ae : (u : ℝᵈ → ℂ) =ᵐ[volume] 𝓕⁻ ψ := by
    filter_upwards [ae_eq_fourierInv_of_integrable_fourier u hFu_int] with x hx
    rw [hx, Real.fourierInv_eq, Real.fourierInv_eq]
    exact integral_congr_ae (hFu_ae.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
  have hnorm_eq : ‖u‖ = ‖Ψ‖ := by
    rw [← Lp.norm_fourier_eq u, hFu_eq]
  calc ∫ x : ℝᵈ, ‖𝓕⁻ ψ x‖ ^ 2
      = ∫ x : ℝᵈ, ‖(u : ℝᵈ → ℂ) x‖ ^ 2 :=
        integral_congr_ae (hu_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    _ = ‖u‖ ^ 2 := (lp_norm_sq_eq_integral u).symm
    _ = ‖Ψ‖ ^ 2 := by rw [hnorm_eq]
    _ = ∫ ξ : ℝᵈ, ‖(Ψ : ℝᵈ → ℂ) ξ‖ ^ 2 := lp_norm_sq_eq_integral Ψ
    _ = ∫ ξ : ℝᵈ, ‖ψ ξ‖ ^ 2 :=
        integral_congr_ae ((MemLp.coeFn_toLp hψ2).mono fun ξ hξ ↦ by dsimp only [Ψ]; rw [hξ])

/-- Smooth representative `G := 𝓕⁻ (𝓕 g)` and global Plancherel quasianalytic derivative energy
bounds from weighted exponential Fourier decay. -/
theorem exists_smooth_rep_plancherel_qa {α c M_wt : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hc : 0 < c) (_hM : 0 < M_wt) :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ (g : Lp ℂ 2 (volume : Measure ℝᵈ)),
      Integrable (fun ξ : ℝᵈ ↦
        (Real.exp (c * ‖ξ‖ / (Real.log (2 + ‖ξ‖)) ^ α) *
          ‖((𝓕 g : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖) ^ 2) volume →
      (∫ ξ : ℝᵈ,
        (Real.exp (c * ‖ξ‖ / (Real.log (2 + ‖ξ‖)) ^ α) *
          ‖((𝓕 g : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖) ^ 2) ≤
        M_wt ^ 2 * ‖g‖ ^ 2 →
      ∃ G : ℝᵈ → ℂ,
        ContDiff ℝ (⊤ : ℕ∞) G ∧
        (g : ℝᵈ → ℂ) =ᵐ[volume] G ∧
        (∀ (k : ℕ) (σ : Fin k → Fin d),
          Integrable (fun x : ℝᵈ ↦ ‖iteratedPartial σ G x‖ ^ 2) volume) ∧
        (∀ k : ℕ, ∑ σ : Fin k → Fin d, ∫ x : ℝᵈ, ‖iteratedPartial σ G x‖ ^ 2 ≤
          (qaWeight α M_wt B₀ k) ^ 2 * ‖g‖ ^ 2) := by
  obtain ⟨B₀, hB₀, hdom⟩ := pow_le_qaWeight_mul_exp hα hc
  refine ⟨B₀, hB₀, fun g hwt_int hwt_bd ↦ ?_⟩
  let Fhat : ℝᵈ → ℂ := (𝓕 g : Lp ℂ 2 (volume : Measure ℝᵈ))
  have hFhat_meas : AEStronglyMeasurable Fhat volume := Lp.aestronglyMeasurable (𝓕 g)
  let W : ℝᵈ → ℝ := fun ξ ↦ Real.exp (c * ‖ξ‖ / (Real.log (2 + ‖ξ‖)) ^ α)
  have hW_meas : Measurable W := by
    have h1 : Measurable (fun ξ : ℝᵈ ↦ (Real.log (2 + ‖ξ‖)) ^ α) :=
      ((measurable_const.add continuous_norm.measurable).log).pow_const α
    exact ((measurable_const.mul continuous_norm.measurable).div h1).exp
  have hWF_mem2 : MemLp (fun ξ : ℝᵈ ↦ W ξ * ‖Fhat ξ‖) 2 volume := by
    refine (memLp_two_iff_integrable_sq
      (hW_meas.aestronglyMeasurable.mul hFhat_meas.norm)).mpr ?_
    simpa [W] using hwt_int
  -- Polynomial moments `‖ξ‖ ^ n * ‖Fhat ξ‖` are both `L¹` and `L²`
  have hmom_L1 : ∀ n : ℕ, Integrable (fun ξ : ℝᵈ ↦ ‖ξ‖ ^ n * ‖Fhat ξ‖) volume := by
    intro n
    have hpow_int : Integrable (fun ξ : ℝᵈ ↦ ((1 + ‖ξ‖) ^ (d + 1))⁻¹ ^ 2) volume := by
      have hdim : (Module.finrank ℝ ℝᵈ : ℝ) < (2 * (d + 1) : ℝ) := by
        rw [finrank_euclideanSpace_fin]; linarith
      have h1 := integrable_one_add_norm (E := ℝᵈ) (μ := volume) hdim
      refine h1.congr (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖ξ‖)]
      have hnat : ((2 * (d + 1) : ℕ) : ℝ) = (2 * (d + 1) : ℝ) := by push_cast; ring
      rw [← hnat, Real.rpow_natCast, inv_pow, ← pow_mul, mul_comm (d + 1) 2]
    have hdec_mem2 : MemLp (fun ξ : ℝᵈ ↦ ((1 + ‖ξ‖) ^ (d + 1))⁻¹) 2 volume := by
      refine (memLp_two_iff_integrable_sq ?_).mpr hpow_int
      exact (((continuous_const.add continuous_norm).pow (d + 1)).inv₀ fun ξ ↦
        pow_ne_zero _ (by
          dsimp only [Pi.add_apply]; linarith [norm_nonneg ξ])).aestronglyMeasurable
    have hprod_int : Integrable
        (fun ξ : ℝᵈ ↦ ((1 + ‖ξ‖) ^ (d + 1))⁻¹ * (W ξ * ‖Fhat ξ‖)) volume :=
      hdec_mem2.integrable_mul hWF_mem2
    let C_n : ℝ := (2 : ℝ) ^ (n + d + 1) *
      (1 + (2 * Real.pi)⁻¹ ^ (n + d + 1) * qaWeight α 1 B₀ (n + d + 1))
    refine (hprod_int.const_mul C_n).mono'
      ((continuous_norm.pow n).aestronglyMeasurable.mul hFhat_meas.norm)
      (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
    have h1r : (1 + ‖ξ‖) ^ (n + d + 1) ≤
        (2 : ℝ) ^ (n + d + 1) * (1 + ‖ξ‖ ^ (n + d + 1)) := by
      have hmax : 1 + ‖ξ‖ ≤ 2 * max 1 ‖ξ‖ := by
        linarith [le_max_left (1 : ℝ) ‖ξ‖, le_max_right (1 : ℝ) ‖ξ‖]
      have hpow_max : (max 1 ‖ξ‖) ^ (n + d + 1) ≤ 1 + ‖ξ‖ ^ (n + d + 1) := by
        rcases le_total 1 ‖ξ‖ with h1 | h1
        · rw [max_eq_right h1]; linarith
        · rw [max_eq_left h1, one_pow]; linarith [pow_nonneg (norm_nonneg ξ) (n + d + 1)]
      calc (1 + ‖ξ‖) ^ (n + d + 1)
          ≤ (2 * max 1 ‖ξ‖) ^ (n + d + 1) := pow_le_pow_left₀ (by positivity) hmax _
        _ = (2 : ℝ) ^ (n + d + 1) * (max 1 ‖ξ‖) ^ (n + d + 1) := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ (n + d + 1) * (1 + ‖ξ‖ ^ (n + d + 1)) := by gcongr
    have h2pi_dom := hdom (n + d + 1) ‖ξ‖ (norm_nonneg ξ)
    have h1_le_W : 1 ≤ W ξ := Real.one_le_exp
      (div_nonneg (mul_nonneg hc.le (norm_nonneg ξ))
        (Real.rpow_nonneg (Real.log_nonneg (by linarith [norm_nonneg ξ])) _))
    have hrpow_bd : ‖ξ‖ ^ (n + d + 1) ≤
        (2 * Real.pi)⁻¹ ^ (n + d + 1) * qaWeight α 1 B₀ (n + d + 1) * W ξ := by
      have h2pi_pos : 0 < (2 * Real.pi) ^ (n + d + 1) := by positivity
      have hmul := mul_le_mul_of_nonneg_left h2pi_dom (inv_nonneg.mpr h2pi_pos.le)
      have hsplit : (2 * Real.pi * ‖ξ‖) ^ (n + d + 1) =
          (2 * Real.pi) ^ (n + d + 1) * ‖ξ‖ ^ (n + d + 1) := mul_pow _ _ _
      rw [hsplit, ← mul_assoc, inv_mul_cancel₀ h2pi_pos.ne', one_mul, ← inv_pow] at hmul
      simpa [W, mul_assoc] using hmul
    have hmain : ‖ξ‖ ^ n * (1 + ‖ξ‖) ^ (d + 1) ≤ C_n * W ξ := by
      have hle1 : ‖ξ‖ ^ n * (1 + ‖ξ‖) ^ (d + 1) ≤ (1 + ‖ξ‖) ^ (n + d + 1) := by
        have : ‖ξ‖ ^ n ≤ (1 + ‖ξ‖) ^ n := pow_le_pow_left₀ (norm_nonneg ξ) (by linarith) n
        calc ‖ξ‖ ^ n * (1 + ‖ξ‖) ^ (d + 1)
            ≤ (1 + ‖ξ‖) ^ n * (1 + ‖ξ‖) ^ (d + 1) := by gcongr
          _ = (1 + ‖ξ‖) ^ (n + d + 1) := by rw [← pow_add, Nat.add_assoc]
      have hsum_W : 1 + ‖ξ‖ ^ (n + d + 1) ≤
          (1 + (2 * Real.pi)⁻¹ ^ (n + d + 1) * qaWeight α 1 B₀ (n + d + 1)) * W ξ := by
        linarith
      calc ‖ξ‖ ^ n * (1 + ‖ξ‖) ^ (d + 1)
          ≤ (1 + ‖ξ‖) ^ (n + d + 1) := hle1
        _ ≤ (2 : ℝ) ^ (n + d + 1) * (1 + ‖ξ‖ ^ (n + d + 1)) := h1r
        _ ≤ (2 : ℝ) ^ (n + d + 1) *
              ((1 + (2 * Real.pi)⁻¹ ^ (n + d + 1) * qaWeight α 1 B₀ (n + d + 1)) * W ξ) := by
            gcongr
        _ = C_n * W ξ := by dsimp only [C_n]; ring
    have hpos_d : 0 < (1 + ‖ξ‖) ^ (d + 1) := by positivity
    have hdiv : ‖ξ‖ ^ n ≤ C_n * (((1 + ‖ξ‖) ^ (d + 1))⁻¹ * W ξ) := by
      have hmul := mul_le_mul_of_nonneg_right hmain (inv_nonneg.mpr hpos_d.le)
      rw [mul_assoc, mul_inv_cancel₀ hpos_d.ne', mul_one] at hmul
      linarith
    calc ‖ξ‖ ^ n * ‖Fhat ξ‖
        ≤ (C_n * (((1 + ‖ξ‖) ^ (d + 1))⁻¹ * W ξ)) * ‖Fhat ξ‖ :=
          mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)
      _ = C_n * (((1 + ‖ξ‖) ^ (d + 1))⁻¹ * (W ξ * ‖Fhat ξ‖)) := by ring
  -- Define `G := 𝓕⁻ Fhat`
  let G : ℝᵈ → ℂ := 𝓕⁻ Fhat
  have hG_eq_vf : G = VectorFourier.fourierIntegral Real.fourierChar volume
      (-innerSL ℝ : ℝᵈ →L[ℝ] ℝᵈ →L[ℝ] ℝ).toLinearMap₁₂ Fhat := by
    ext x
    rw [show G x = 𝓕⁻ Fhat x from rfl, Real.fourierInv_eq]
    unfold VectorFourier.fourierIntegral
    simp [innerSL_apply_apply]
  have hG_sm : ContDiff ℝ (⊤ : ℕ∞) G := by
    rw [hG_eq_vf]
    exact VectorFourier.contDiff_fourierIntegral (-innerSL ℝ) (fun n _ ↦ hmom_L1 n)
  have hFhat_int : Integrable Fhat volume := by
    have h0 := hmom_L1 0
    simp only [pow_zero, one_mul] at h0
    exact (integrable_norm_iff hFhat_meas).mp h0
  have hg_ae_G : (g : ℝᵈ → ℂ) =ᵐ[volume] G :=
    ae_eq_fourierInv_of_integrable_fourier g hFhat_int
  -- Express `iteratedPartial σ G` as `𝓕⁻ ψ_σ`
  let ψ_of : ∀ {k : ℕ}, (Fin k → Fin d) → ℝᵈ → ℂ := fun {k} σ ξ ↦
    ((2 * Real.pi * Complex.I) ^ k * ∏ j : Fin k, (ξ.ofLp (σ j) : ℂ)) * Fhat ξ
  have hpart_eq : ∀ {k : ℕ} (σ : Fin k → Fin d) (x : ℝᵈ),
      iteratedPartial σ G x = 𝓕⁻ (ψ_of σ) x := by
    intro k σ x
    unfold iteratedPartial
    rw [hG_eq_vf]
    rw [VectorFourier.iteratedFDeriv_fourierIntegral (-innerSL ℝ)
      (fun n _ ↦ hmom_L1 n) hFhat_meas (le_top : (k : ℕ∞) ≤ ⊤)]
    have hint_pow : Integrable (fun ξ : ℝᵈ ↦
        VectorFourier.fourierPowSMulRight (-innerSL ℝ : ℝᵈ →L[ℝ] ℝᵈ →L[ℝ] ℝ) Fhat ξ k) volume :=
      VectorFourier.integrable_fourierPowSMulRight (-innerSL ℝ) (hmom_L1 k) hFhat_meas
    rw [VectorFourier.fourierIntegral_continuousMultilinearMap_apply
      Real.continuous_fourierChar hint_pow]
    rw [Real.fourierInv_eq]
    unfold VectorFourier.fourierIntegral
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, neg_apply, neg_neg,
      VectorFourier.fourierPowSMulRight_apply, Finset.prod_neg, Finset.card_univ, Fintype.card_fin,
      ψ_of]
    congr 1
    have hcoord : ∀ j : Fin k,
        ((innerSL ℝ) ξ) (EuclideanSpace.single (σ j) (1 : ℝ)) = ξ.ofLp (σ j) := fun j ↦ by
      rw [innerSL_apply_apply, EuclideanSpace.inner_single_right]
      simp
    simp_rw [hcoord]
    have hneg_pow : (-(2 * (Real.pi : ℂ) * Complex.I)) ^ k * ((-1 : ℂ) ^ k) =
        (2 * (Real.pi : ℂ) * Complex.I) ^ k := by
      rw [neg_eq_neg_one_mul, mul_pow, mul_comm ((-1 : ℂ) ^ k), mul_assoc, ← mul_pow]
      norm_num
    rw [smul_eq_mul, Complex.real_smul]
    push_cast
    calc (-(2 * (Real.pi : ℂ) * Complex.I)) ^ k *
          (((-1 : ℂ) ^ k * ∏ j : Fin k, (ξ.ofLp (σ j) : ℂ)) * Fhat ξ)
        = ((-(2 * (Real.pi : ℂ) * Complex.I)) ^ k * (-1 : ℂ) ^ k) *
            (∏ j : Fin k, (ξ.ofLp (σ j) : ℂ)) * Fhat ξ := by ring
      _ = (2 * (Real.pi : ℂ) * Complex.I) ^ k *
            (∏ j : Fin k, (ξ.ofLp (σ j) : ℂ)) * Fhat ξ := by rw [hneg_pow]
  -- Integrability and `L²` membership of `ψ_of σ`
  have hψ_norm_le : ∀ {k : ℕ} (σ : Fin k → Fin d) (ξ : ℝᵈ),
      ‖ψ_of σ ξ‖ ≤ (2 * Real.pi * ‖ξ‖) ^ k * ‖Fhat ξ‖ := by
    intro k σ ξ
    dsimp only [ψ_of]
    rw [norm_mul, norm_mul, norm_pow, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, norm_prod]
    have hprod : ∏ j : Fin k, ‖(ξ.ofLp (σ j) : ℂ)‖ ≤ ‖ξ‖ ^ k := by
      have h_ind : ∀ S : Finset (Fin k),
          ∏ j ∈ S, ‖(ξ.ofLp (σ j) : ℂ)‖ ≤ ‖ξ‖ ^ S.card := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
          have ha_le : ‖(ξ.ofLp (σ a) : ℂ)‖ ≤ ‖ξ‖ := by
            rw [Complex.norm_real]; exact PiLp.norm_apply_le ξ (σ a)
          exact mul_le_mul ha_le ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg ξ)
      simpa [Finset.card_univ] using h_ind Finset.univ
    have h1 : (2 * Real.pi) ^ k * (∏ j : Fin k, ‖(ξ.ofLp (σ j) : ℂ)‖) ≤
        (2 * Real.pi * ‖ξ‖) ^ k := by
      calc (2 * Real.pi) ^ k * (∏ j : Fin k, ‖(ξ.ofLp (σ j) : ℂ)‖)
          ≤ (2 * Real.pi) ^ k * ‖ξ‖ ^ k := mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = (2 * Real.pi * ‖ξ‖) ^ k := (mul_pow _ _ _).symm
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hψ_meas : ∀ {k : ℕ} (σ : Fin k → Fin d), AEStronglyMeasurable (ψ_of σ) volume := by
    intro k σ
    have hcont_prod : ∀ S : Finset (Fin k),
        Continuous (fun ξ : ℝᵈ ↦ ∏ j ∈ S, (ξ.ofLp (σ j) : ℂ)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have hfun : (fun ξ : ℝᵈ ↦ ∏ j ∈ insert a s, (ξ.ofLp (σ j) : ℂ)) =
            fun ξ ↦ (ξ.ofLp (σ a) : ℂ) * ∏ j ∈ s, (ξ.ofLp (σ j) : ℂ) :=
          funext fun ξ ↦ Finset.prod_insert ha
        rw [hfun]
        exact (Complex.continuous_ofReal.comp
          (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) (σ a))).mul ih
    have hcont_p : Continuous (fun ξ : ℝᵈ ↦
        (2 * Real.pi * Complex.I) ^ k * ∏ j : Fin k, (ξ.ofLp (σ j) : ℂ)) :=
      continuous_const.mul (hcont_prod Finset.univ)
    exact hcont_p.aestronglyMeasurable.mul hFhat_meas
  have hψ_L1 : ∀ {k : ℕ} (σ : Fin k → Fin d), Integrable (ψ_of σ) volume := by
    intro k σ
    refine ((hmom_L1 k).const_mul ((2 * Real.pi) ^ k)).mono' (hψ_meas σ)
      (Eventually.of_forall fun ξ ↦ ?_)
    exact (hψ_norm_le σ ξ).trans_eq (by rw [mul_pow, mul_assoc])
  have hψ_L2 : ∀ {k : ℕ} (σ : Fin k → Fin d), MemLp (ψ_of σ) 2 volume := by
    intro k σ
    rw [← memLp_norm_iff (hψ_meas σ)]
    refine (memLp_two_iff_integrable_sq (hψ_meas σ).norm).mpr ?_
    refine (hwt_int.const_mul ((qaWeight α 1 B₀ k) ^ 2)).mono'
      ((hψ_meas σ).norm.pow 2) (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := hψ_norm_le σ ξ
    have h2 := hdom k ‖ξ‖ (norm_nonneg ξ)
    have h3 : ‖ψ_of σ ξ‖ ≤ qaWeight α 1 B₀ k * (W ξ * ‖Fhat ξ‖) := by
      calc ‖ψ_of σ ξ‖ ≤ (2 * Real.pi * ‖ξ‖) ^ k * ‖Fhat ξ‖ := h1
        _ ≤ (qaWeight α 1 B₀ k * W ξ) * ‖Fhat ξ‖ :=
            mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ = qaWeight α 1 B₀ k * (W ξ * ‖Fhat ξ‖) := by ring
    calc ‖ψ_of σ ξ‖ ^ 2 ≤ (qaWeight α 1 B₀ k * (W ξ * ‖Fhat ξ‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h3 2
      _ = (qaWeight α 1 B₀ k) ^ 2 * (W ξ * ‖Fhat ξ‖) ^ 2 := mul_pow _ _ _
  -- Assemble `G` and sum over `σ : Fin k → Fin d`
  refine ⟨G, hG_sm, hg_ae_G, fun k σ ↦ ?_, fun k ↦ ?_⟩
  · have hΨ_mem := (hψ_L2 σ)
    let uσ : Lp ℂ 2 volume := 𝓕⁻ (hΨ_mem.toLp (ψ_of σ))
    have hFu_ae : ((𝓕 uσ : Lp ℂ 2 volume) : ℝᵈ → ℂ) =ᵐ[volume] ψ_of σ := by
      rw [fourier_fourierInv_eq]; exact MemLp.coeFn_toLp hΨ_mem
    have hu_ae : (uσ : ℝᵈ → ℂ) =ᵐ[volume] iteratedPartial σ G := by
      filter_upwards [ae_eq_fourierInv_of_integrable_fourier uσ ((hψ_L1 σ).congr hFu_ae.symm)]
        with x hx
      rw [hx, hpart_eq σ x, Real.fourierInv_eq, Real.fourierInv_eq]
      exact integral_congr_ae (hFu_ae.mono fun ξ hξ ↦ by dsimp only; rw [hξ])
    exact (integrable_norm_sq_of_memLp (Lp.memLp uσ)).congr
      (hu_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  · have hterm_eq : ∀ σ : Fin k → Fin d,
        ∫ x : ℝᵈ, ‖iteratedPartial σ G x‖ ^ 2 = ∫ ξ : ℝᵈ, ‖ψ_of σ ξ‖ ^ 2 := by
      intro σ
      calc ∫ x : ℝᵈ, ‖iteratedPartial σ G x‖ ^ 2
          = ∫ x : ℝᵈ, ‖𝓕⁻ (ψ_of σ) x‖ ^ 2 := by
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            dsimp only; rw [hpart_eq σ x]
        _ = ∫ ξ : ℝᵈ, ‖ψ_of σ ξ‖ ^ 2 := integral_norm_sq_fourierInv_eq (hψ_L1 σ) (hψ_L2 σ)
    simp_rw [hterm_eq]
    have hsum_int : ∀ S : Finset (Fin k → Fin d),
        (∑ σ ∈ S, ∫ ξ : ℝᵈ, ‖ψ_of σ ξ‖ ^ 2) = ∫ ξ : ℝᵈ, ∑ σ ∈ S, ‖ψ_of σ ξ‖ ^ 2 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, ih]
        have hint_s : Integrable (fun ξ : ℝᵈ ↦ ∑ σ ∈ s, ‖ψ_of σ ξ‖ ^ 2) volume := by
          clear ih ha
          induction s using Finset.induction_on with
          | empty => simp
          | insert b t hb iht =>
            have hfun : (fun ξ : ℝᵈ ↦ ∑ σ ∈ insert b t, ‖ψ_of σ ξ‖ ^ 2) =
                fun ξ ↦ ‖ψ_of b ξ‖ ^ 2 + ∑ σ ∈ t, ‖ψ_of σ ξ‖ ^ 2 :=
              funext fun ξ ↦ Finset.sum_insert hb
            rw [hfun]
            exact (integrable_norm_sq_of_memLp (hψ_L2 b)).add iht
        have hfun : (fun ξ : ℝᵈ ↦ ∑ σ ∈ insert a s, ‖ψ_of σ ξ‖ ^ 2) =
            fun ξ ↦ ‖ψ_of a ξ‖ ^ 2 + ∑ σ ∈ s, ‖ψ_of σ ξ‖ ^ 2 :=
          funext fun ξ ↦ Finset.sum_insert ha
        rw [hfun, MeasureTheory.integral_add (integrable_norm_sq_of_memLp (hψ_L2 a)) hint_s]
    rw [hsum_int Finset.univ]
    have hsum_pt : ∀ ξ : ℝᵈ,
        (∑ σ : Fin k → Fin d, ‖ψ_of σ ξ‖ ^ 2) =
          ((2 * Real.pi * ‖ξ‖) ^ k * ‖Fhat ξ‖) ^ 2 := by
      intro ξ
      have hterm_sq : ∀ σ : Fin k → Fin d,
          ‖ψ_of σ ξ‖ ^ 2 =
            (2 * Real.pi) ^ (2 * k) * (∏ j : Fin k, (ξ.ofLp (σ j)) ^ 2) * ‖Fhat ξ‖ ^ 2 := by
        intro σ
        dsimp only [ψ_of]
        rw [norm_mul, norm_mul, norm_pow, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, norm_prod, mul_pow,
          mul_pow, ← pow_mul, mul_comm k 2, ← Finset.prod_pow]
        congr 2
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp_rw [hterm_sq]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      have hcoord_sum : (∑ σ : Fin k → Fin d, ∏ j : Fin k, (ξ.ofLp (σ j)) ^ 2) =
          (‖ξ‖ ^ 2) ^ k := by
        rw [← Fintype.prod_sum (fun (_ : Fin k) (i : Fin d) ↦ (ξ.ofLp i) ^ 2)]
        have hnorm_sq : (∑ i : Fin d, (ξ.ofLp i) ^ 2) = ‖ξ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs]
        simp_rw [hnorm_sq]
        simp
      have h2pi_sq : (2 * Real.pi) ^ (2 * k) = ((2 * Real.pi) ^ k) ^ 2 := by
        rw [mul_comm 2 k, pow_mul]
      have hnorm_pow : (‖ξ‖ ^ 2) ^ k = (‖ξ‖ ^ k) ^ 2 := by
        rw [← pow_mul, mul_comm 2 k, pow_mul]
      rw [hcoord_sum, h2pi_sq, hnorm_pow, mul_pow (a := (2 * Real.pi * ‖ξ‖) ^ k),
        mul_pow (a := 2 * Real.pi), mul_pow (a := (2 * Real.pi) ^ k)]
    simp_rw [hsum_pt]
    have hdom_sq : ∫ ξ : ℝᵈ, ((2 * Real.pi * ‖ξ‖) ^ k * ‖Fhat ξ‖) ^ 2 ≤
        ∫ ξ : ℝᵈ, (qaWeight α 1 B₀ k) ^ 2 * (W ξ * ‖Fhat ξ‖) ^ 2 := by
      refine MeasureTheory.integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hwt_int.const_mul _) (Eventually.of_forall fun ξ ↦ ?_)
      have h1 : (2 * Real.pi * ‖ξ‖) ^ k * ‖Fhat ξ‖ ≤
          qaWeight α 1 B₀ k * (W ξ * ‖Fhat ξ‖) := by
        have h2 := hdom k ‖ξ‖ (norm_nonneg ξ)
        calc (2 * Real.pi * ‖ξ‖) ^ k * ‖Fhat ξ‖
            ≤ (qaWeight α 1 B₀ k * W ξ) * ‖Fhat ξ‖ :=
              mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
          _ = qaWeight α 1 B₀ k * (W ξ * ‖Fhat ξ‖) := by ring
      calc ((2 * Real.pi * ‖ξ‖) ^ k * ‖Fhat ξ‖) ^ 2
          ≤ (qaWeight α 1 B₀ k * (W ξ * ‖Fhat ξ‖)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
        _ = (qaWeight α 1 B₀ k) ^ 2 * (W ξ * ‖Fhat ξ‖) ^ 2 := mul_pow _ _ _
    refine hdom_sq.trans ?_
    rw [MeasureTheory.integral_const_mul]
    have hqa_eq : qaWeight α M_wt B₀ k = M_wt * qaWeight α 1 B₀ k := by
      unfold qaWeight; ring
    rw [hqa_eq, mul_pow]
    have hmul := mul_le_mul_of_nonneg_left hwt_bd (sq_nonneg (qaWeight α 1 B₀ k))
    linarith

/-! ### 4. Quasianalytic PLS theorem on ball collections -/

/-- Integer lattice partition identity and summability for nonnegative integrable functions. -/
private lemma integral_eq_tsum_box {φ : ℝᵈ → ℝ} (hφ_int : Integrable φ (volume : Measure ℝᵈ))
    (hφ_nn : ∀ x : ℝᵈ, 0 ≤ φ x) :
    Summable (fun n : Fin d → ℤ ↦ ∫ x in box (fun i ↦ (n i : ℝ)) 1, φ x) ∧
      ∫ x : ℝᵈ, φ x = ∑' n : Fin d → ℤ, ∫ x in box (fun i ↦ (n i : ℝ)) 1, φ x := by
  let hBox : (Fin d → ℤ) → Set ℝᵈ := fun n ↦
    EuclideanSpace.equiv (Fin d) ℝ ⁻¹' Set.univ.pi fun i ↦ Set.Ico (n i : ℝ) ((n i : ℝ) + 1)
  have hhBox_meas : ∀ n : Fin d → ℤ, MeasurableSet (hBox n) := fun n ↦
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)
  have hhBox_disj : Pairwise (Disjoint on hBox) := by
    intro n₁ n₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    apply hne; funext i
    have h1 : (n₁ i : ℝ) ≤ z.ofLp i ∧ z.ofLp i < (n₁ i : ℝ) + 1 := hz₁ i (mem_univ i)
    have h2 : (n₂ i : ℝ) ≤ z.ofLp i ∧ z.ofLp i < (n₂ i : ℝ) + 1 := hz₂ i (mem_univ i)
    have hf1 : ⌊z.ofLp i⌋ = n₁ i := Int.floor_eq_iff.mpr h1
    have hf2 : ⌊z.ofLp i⌋ = n₂ i := Int.floor_eq_iff.mpr h2
    exact hf1.symm.trans hf2
  have hhBox_union : (⋃ n : Fin d → ℤ, hBox n) = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨fun i ↦ ⌊z.ofLp i⌋, fun i _ ↦ ?_⟩
    exact Int.floor_eq_iff.mp rfl
  have hae_eq : ∀ n : Fin d → ℤ, hBox n =ᵐ[volume] box (fun i ↦ (n i : ℝ)) 1 := by
    intro n
    have hsub : hBox n ⊆ box (fun i ↦ (n i : ℝ)) 1 :=
      fun z hz i _ ↦ ⟨(hz i (mem_univ i)).1, (hz i (mem_univ i)).2.le⟩
    have hvol_h : volume (hBox n) = ENNReal.ofReal ((1 : ℝ) ^ d) := by
      have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
      have hmeas : MeasurableSet (Set.univ.pi fun i : Fin d ↦ Set.Ico (n i : ℝ) ((n i : ℝ) + 1)) :=
        MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
      have hpre : hBox n = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
          (Set.univ.pi fun i : Fin d ↦ Set.Ico (n i : ℝ) ((n i : ℝ) + 1)) := rfl
      rw [hpre, hmp.measure_preimage hmeas.nullMeasurableSet, volume_pi_pi]
      simp only [Real.volume_Ico, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [← ENNReal.ofReal_pow zero_le_one]
    have hvol_b : volume (box (fun i ↦ (n i : ℝ)) 1 : Set ℝᵈ) = ENNReal.ofReal ((1 : ℝ) ^ d) :=
      volume_box_eq _ zero_le_one
    rw [ae_eq_set]
    refine ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty], ?_⟩
    rw [measure_sdiff hsub (hhBox_meas n).nullMeasurableSet
      (by rw [hvol_h]; exact ENNReal.ofReal_ne_top), hvol_b, hvol_h, tsub_self]
  have hint_eq_n : ∀ n : Fin d → ℤ,
      ∫ x in hBox n, φ x = ∫ x in box (fun i ↦ (n i : ℝ)) 1, φ x :=
    fun n ↦ MeasureTheory.setIntegral_congr_set (hae_eq n)
  have hsumm : Summable (fun n : Fin d → ℤ ↦ ∫ x in box (fun i ↦ (n i : ℝ)) 1, φ x) := by
    refine summable_of_sum_le (c := ∫ x : ℝᵈ, φ x) (fun n ↦ by
      rw [← hint_eq_n n]
      exact setIntegral_nonneg (hhBox_meas n) fun x _ ↦ hφ_nn x) fun F ↦ ?_
    simp_rw [← hint_eq_n]
    rw [← MeasureTheory.integral_biUnion_finset F (fun n _ ↦ hhBox_meas n)
      (hhBox_disj.set_pairwise _) (fun n _ ↦ hφ_int.integrableOn)]
    exact MeasureTheory.setIntegral_le_integral hφ_int (Eventually.of_forall hφ_nn)
  have htsum := MeasureTheory.integral_iUnion hhBox_meas hhBox_disj hφ_int.integrableOn
  rw [hhBox_union, MeasureTheory.setIntegral_univ] at htsum
  refine ⟨hsumm, ?_⟩
  rw [htsum]
  exact tsum_congr hint_eq_n

/-- **Quasianalytic Paneah–Logvinenko–Sereda theorem for unit-scale ball collections:**
for every `d : ℕ`, `α ∈ (0, 1)`, `c > 0`, `M_wt > 0`, and `w > 0`, there exists `c_pls > 0`
(depending only on `d, α, c, M_wt, w`) such that whenever `U = ⋃_{n ∈ ℤᵈ} closedBall (x n) w`
places one ball of radius `w` inside every integer unit cube `box n 1`, every `g ∈ L²(ℝᵈ)`
satisfying `∫ (exp (c ‖ξ‖ / (log (2 + ‖ξ‖))^α) * ‖𝓕 g ξ‖)² ≤ M_wt² * ‖g‖²` obeys
`c_pls * ‖g‖ ≤ ‖1_U g‖₂`. -/
theorem quasianalytic_pls_balls {α c M_wt w : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hc : 0 < c) (hM : 0 < M_wt) (hw : 0 < w) :
    ∃ c_pls > 0, ∀ (x : (Fin d → ℤ) → ℝᵈ),
      (∀ n : Fin d → ℤ, closedBall (x n) w ⊆ box (fun i ↦ (n i : ℝ)) 1) →
      ∀ (g : Lp ℂ 2 (volume : Measure ℝᵈ)),
        Integrable (fun ξ : ℝᵈ ↦
          (Real.exp (c * ‖ξ‖ / (Real.log (2 + ‖ξ‖)) ^ α) *
            ‖((𝓕 g : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖) ^ 2) volume →
        (∫ ξ : ℝᵈ,
          (Real.exp (c * ‖ξ‖ / (Real.log (2 + ‖ξ‖)) ^ α) *
            ‖((𝓕 g : Lp ℂ 2 (volume : Measure ℝᵈ)) : ℝᵈ → ℂ) ξ‖) ^ 2) ≤
          M_wt ^ 2 * ‖g‖ ^ 2 →
        c_pls * ‖g‖ ≤
          (eLpNorm ((⋃ n : Fin d → ℤ, closedBall (x n) w).indicator (g : ℝᵈ → ℂ))
            2 volume).toReal := by
  classical
  -- Degenerate `d = 0` case
  rcases eq_or_ne d 0 with rfl | hd
  · refine ⟨1, zero_lt_one, fun x _ g _ _ ↦ ?_⟩
    have hU : (⋃ n : Fin 0 → ℤ, closedBall (x n) w) = Set.univ := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      refine ⟨Fin.elim0, ?_⟩
      have : z = x Fin.elim0 := Subsingleton.elim z _
      subst this; exact mem_closedBall_self hw.le
    rw [hU, Set.indicator_univ, one_mul, ← Lp.norm_def]
  -- Dimension `d ≥ 1`
  obtain ⟨B₀, hB₀, hsmooth⟩ := exists_smooth_rep_plancherel_qa (d := d) hα hc hM
  -- Absorb index shift `k + m` (`m ≤ d`) for `qaWeight α M_wt (2 * B₀)`
  obtain ⟨A_sh, B_sh, hA_sh, hB_sh, hshift⟩ := qaWeight_add_le hα hM (by linarith : 1 ≤ 2 * B₀) d
  let C_sob : ℝ := Real.sqrt (3 * ((d + 1 : ℝ) * ((d : ℝ) + 1) ^ d) * ((d : ℝ) + 1))
  have hC_sob_pos : 0 < C_sob := by dsimp only [C_sob]; positivity
  let A_cube : ℝ := C_sob * A_sh
  have hA_cube_pos : 0 < A_cube := mul_pos hC_sob_pos hA_sh
  obtain ⟨δ, hδ_pos, hcube_lb⟩ :=
    quasianalytic_cube_ball_lower_bound (d := d) hα (half_pos hw) hA_cube_pos hB_sh
  let c_pls : ℝ := Real.sqrt (δ / 2)
  have hc_pls_pos : 0 < c_pls := Real.sqrt_pos.mpr (half_pos hδ_pos)
  refine ⟨c_pls, hc_pls_pos, fun x hx_box g hwt_int hwt_bd ↦ ?_⟩
  let U : Set ℝᵈ := ⋃ n : Fin d → ℤ, closedBall (x n) w
  have hU_meas : MeasurableSet U :=
    MeasurableSet.iUnion fun _ ↦ isClosed_closedBall.measurableSet
  -- Trivial if `‖g‖ = 0`
  by_cases hg0 : ‖g‖ = 0
  · rw [hg0, mul_zero]; exact ENNReal.toReal_nonneg
  have hg_pos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0)
  obtain ⟨G, hG_sm, hg_ae_G, hG_part_int, hG_energy⟩ := hsmooth g hwt_int hwt_bd
  have hG_L2_int : Integrable (fun z : ℝᵈ ↦ ‖G z‖ ^ 2) volume := by
    have := hG_part_int 0 Fin.elim0
    simpa [iteratedPartial_zero] using this
  have hG_L2_eq : ∫ z : ℝᵈ, ‖G z‖ ^ 2 = ‖g‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral g]
    exact integral_congr_ae (hg_ae_G.mono fun z hz ↦ by dsimp only; rw [hz])
  -- Define cube energy `e n` and weighted derivative energy `D n`
  let Q : (Fin d → ℤ) → Set ℝᵈ := fun n ↦ box (fun i ↦ (n i : ℝ)) 1
  let e : (Fin d → ℤ) → ℝ := fun n ↦ ∫ z in Q n, ‖G z‖ ^ 2
  have he_nn : ∀ n, 0 ≤ e n := fun n ↦
    setIntegral_nonneg (by
      have heq : Q n = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
          (Set.univ.pi fun i : Fin d ↦ Icc (n i : ℝ) ((n i : ℝ) + 1)) := rfl
      rw [heq]
      exact (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc))
      fun _ _ ↦ sq_nonneg _
  have he_sum : ∑' n : Fin d → ℤ, e n = ‖g‖ ^ 2 := by
    rw [← hG_L2_eq]
    exact (integral_eq_tsum_box hG_L2_int fun _ ↦ sq_nonneg _).2.symm
  -- Weighted derivative energy per cube `D n`
  let wj : ℕ → ℝ := fun j ↦ (qaWeight α M_wt (2 * B₀) j)⁻¹ ^ 2
  have hwj_pos : ∀ j, 0 < wj j := fun j ↦
    sq_pos_of_pos (inv_pos.mpr (qaWeight_pos hα.1.le hM (by linarith) j))
  let E_cube : ℕ → (Fin d → ℤ) → ℝ := fun j n ↦
    ∑ ρ : Fin j → Fin d, ∫ z in Q n, ‖iteratedPartial ρ G z‖ ^ 2
  have hE_cube_nn : ∀ j n, 0 ≤ E_cube j n := fun j n ↦
    Finset.sum_nonneg fun ρ _ ↦ setIntegral_nonneg (by
      have heq : Q n = (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
          (Set.univ.pi fun i : Fin d ↦ Icc (n i : ℝ) ((n i : ℝ) + 1)) := rfl
      rw [heq]
      exact (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurable
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc))
      fun _ _ ↦ sq_nonneg _
  have hE_cube_sum : ∀ j : ℕ, Summable (E_cube j) ∧ ∑' n : Fin d → ℤ, E_cube j n ≤
      (qaWeight α M_wt B₀ j) ^ 2 * ‖g‖ ^ 2 := by
    intro j
    have hρ_sum : ∀ ρ : Fin j → Fin d,
        Summable (fun n : Fin d → ℤ ↦ ∫ z in Q n, ‖iteratedPartial ρ G z‖ ^ 2) ∧
        ∑' n : Fin d → ℤ, ∫ z in Q n, ‖iteratedPartial ρ G z‖ ^ 2 =
          ∫ z : ℝᵈ, ‖iteratedPartial ρ G z‖ ^ 2 := by
      intro ρ
      have hres := integral_eq_tsum_box (hG_part_int j ρ) (fun _ ↦ sq_nonneg _)
      exact ⟨hres.1, hres.2.symm⟩
    refine ⟨summable_sum fun ρ _ ↦ (hρ_sum ρ).1, ?_⟩
    rw [Summable.tsum_finsetSum fun ρ _ ↦ (hρ_sum ρ).1]
    simp_rw [fun ρ ↦ (hρ_sum ρ).2]
    exact hG_energy j
  let D : (Fin d → ℤ) → ℝ := fun n ↦ ∑' j : ℕ, wj j * E_cube j n
  have hterm_ratio : ∀ j : ℕ, wj j * ((qaWeight α M_wt B₀ j) ^ 2 * ‖g‖ ^ 2) =
      (1 / 4 : ℝ) ^ j * ‖g‖ ^ 2 := by
    intro j
    dsimp only [wj]
    have h2 : qaWeight α M_wt (2 * B₀) j = (2 : ℝ) ^ j * qaWeight α M_wt B₀ j := by
      unfold qaWeight; rw [mul_pow]; ring
    rw [h2, mul_inv, mul_pow, inv_pow]
    have hne : qaWeight α M_wt B₀ j ≠ 0 := (qaWeight_pos hα.1.le hM (by linarith) j).ne'
    have h2ne : (2 : ℝ) ^ j ≠ 0 := by positivity
    field_simp [hne, h2ne]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm j 2, pow_mul, ← mul_pow]
    norm_num
  -- Summability of the double series `(j, n) ↦ wj j * E_cube j n` via `ENNReal.tsum_comm`
  have hD_summ_n : ∀ n : Fin d → ℤ, Summable (fun j : ℕ ↦ wj j * E_cube j n) := by
    intro n
    have hle : ∀ j : ℕ, wj j * E_cube j n ≤ (1 / 4 : ℝ) ^ j * ‖g‖ ^ 2 := by
      intro j
      have h1 : E_cube j n ≤ ∑' m : Fin d → ℤ, E_cube j m :=
        (hE_cube_sum j).1.le_tsum n fun m _ ↦ hE_cube_nn j m
      have h2 := h1.trans (hE_cube_sum j).2
      calc wj j * E_cube j n ≤ wj j * ((qaWeight α M_wt B₀ j) ^ 2 * ‖g‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h2 (hwj_pos j).le
        _ = (1 / 4 : ℝ) ^ j * ‖g‖ ^ 2 := hterm_ratio j
    exact Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hwj_pos j).le (hE_cube_nn j n)) hle
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)
  have hD_sum_le : Summable D ∧ ∑' n : Fin d → ℤ, D n ≤ (4 / 3 : ℝ) * ‖g‖ ^ 2 := by
    have hrow : ∀ j : ℕ, ∑' n : Fin d → ℤ, wj j * E_cube j n ≤ (1 / 4 : ℝ) ^ j * ‖g‖ ^ 2 := by
      intro j
      rw [tsum_mul_left]
      calc wj j * ∑' n, E_cube j n ≤ wj j * ((qaWeight α M_wt B₀ j) ^ 2 * ‖g‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hE_cube_sum j).2 (hwj_pos j).le
        _ = (1 / 4 : ℝ) ^ j * ‖g‖ ^ 2 := hterm_ratio j
    -- Bound every finite sum of `D` by `(4 / 3) * ‖g‖ ^ 2`
    have hfin_bd : ∀ F : Finset (Fin d → ℤ), ∑ n ∈ F, D n ≤ (4 / 3 : ℝ) * ‖g‖ ^ 2 := by
      intro F
      rw [← Summable.tsum_finsetSum fun n _ ↦ hD_summ_n n]
      have hgeo : ∑' j : ℕ, (1 / 4 : ℝ) ^ j * ‖g‖ ^ 2 = (4 / 3 : ℝ) * ‖g‖ ^ 2 := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      rw [← hgeo]
      refine Summable.tsum_le_tsum (fun j ↦ ?_)
        (summable_sum fun n _ ↦ hD_summ_n n)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)
      have h1 : ∑ n ∈ F, wj j * E_cube j n ≤ ∑' n : Fin d → ℤ, wj j * E_cube j n :=
        ((hE_cube_sum j).1.mul_left (wj j)).sum_le_tsum F fun n _ ↦
          mul_nonneg (hwj_pos j).le (hE_cube_nn j n)
      exact h1.trans (hrow j)
    have hD_nn : ∀ n, 0 ≤ D n := fun n ↦
      tsum_nonneg fun j ↦ mul_nonneg (hwj_pos j).le (hE_cube_nn j n)
    have hD_summ : Summable D := summable_of_sum_le hD_nn hfin_bd
    exact ⟨hD_summ, hD_summ.tsum_le_of_sum_le hfin_bd⟩
  -- Good cubes: `D n ≤ 3 * e n ∧ 0 < e n`
  let Good : (Fin d → ℤ) → Prop := fun n ↦ D n ≤ 3 * e n ∧ 0 < e n
  -- On every good cube `n`, apply `quasianalytic_cube_ball_lower_bound` at radius `w / 2`
  have hgood_lb : ∀ n : Fin d → ℤ, Good n →
      δ * e n ≤ ∫ z in closedBall (x n) (w / 2), ‖G z‖ ^ 2 := by
    intro n ⟨hDn, hen_pos⟩
    let nVec : ℝᵈ := (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ (n i : ℝ))
    let u : ℝᵈ → ℂ := fun z ↦ ((Real.sqrt (e n))⁻¹ : ℝ) • G (nVec + z)
    have hsqrt_pos : 0 < Real.sqrt (e n) := Real.sqrt_pos.mpr hen_pos
    have hu_sm : ContDiff ℝ (⊤ : ℕ∞) u :=
      (hG_sm.comp (contDiff_const.add contDiff_id)).const_smul _
    have hu_part : ∀ (k : ℕ) (τ : Fin k → Fin d) (z : ℝᵈ),
        iteratedPartial τ u z = ((Real.sqrt (e n))⁻¹ : ℝ) • iteratedPartial τ G (nVec + z) := by
      intro k τ z
      unfold iteratedPartial
      have htrans_sm : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℝᵈ ↦ G (nVec + w)) :=
        hG_sm.comp (contDiff_const.add contDiff_id)
      have h1 : iteratedFDeriv ℝ k u z =
          ((Real.sqrt (e n))⁻¹ : ℝ) • iteratedFDeriv ℝ k (fun w : ℝᵈ ↦ G (nVec + w)) z :=
        iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (i := k)
          (f := fun w : ℝᵈ ↦ G (nVec + w)) (a := (Real.sqrt (e n))⁻¹) (x := z)
          (htrans_sm.contDiffAt.of_le (by simp))
      rw [h1, iteratedFDeriv_comp_add_left]
      rfl
    have hu_bd : ∀ (k : ℕ) (τ : Fin k → Fin d) (z : ℝᵈ), z ∈ (cube (0 : ℝ) 1 : Set ℝᵈ) →
        ‖iteratedPartial τ u z‖ ≤ qaWeight α A_cube B_sh k := by
      intro k τ z hz
      rw [hu_part, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
      have hnz : nVec + z ∈ Q n := by
        intro i _
        have hzi : (0 : ℝ) ≤ z.ofLp i ∧ z.ofLp i ≤ 1 := hz i (mem_univ i)
        change (n i : ℝ) ≤ (nVec + z).ofLp i ∧ (nVec + z).ofLp i ≤ (n i : ℝ) + 1
        have hcoord : (nVec + z).ofLp i = (n i : ℝ) + z.ofLp i := rfl
        rw [hcoord]
        exact ⟨by linarith, by linarith⟩
      have hsob := norm_iteratedPartial_sq_le_sobolev_box hG_sm (fun i ↦ (n i : ℝ)) τ hnz
      have hterm_j : ∀ m ∈ Finset.range (d + 1),
          (∑ ρ : Fin (m + k) → Fin d, ∫ y in Q n, ‖iteratedPartial ρ G y‖ ^ 2) ≤
            3 * (qaWeight α A_sh B_sh k) ^ 2 * e n := by
        intro m hm
        have hm_le : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hle_D : wj (m + k) * E_cube (m + k) n ≤ D n :=
          (hD_summ_n n).le_tsum (m + k) fun j _ ↦ mul_nonneg (hwj_pos j).le (hE_cube_nn j n)
        have hE_le : E_cube (m + k) n ≤ (qaWeight α M_wt (2 * B₀) (m + k)) ^ 2 * D n := by
          have hmul := mul_le_mul_of_nonneg_left hle_D
            (sq_nonneg (qaWeight α M_wt (2 * B₀) (m + k)))
          have hne : qaWeight α M_wt (2 * B₀) (m + k) ≠ 0 :=
            (qaWeight_pos hα.1.le hM (by linarith) (m + k)).ne'
          dsimp only [wj] at hmul
          rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hne, one_pow, one_mul] at hmul
        have hsh : qaWeight α M_wt (2 * B₀) (m + k) ≤ qaWeight α A_sh B_sh k := by
          rw [Nat.add_comm m k]; exact hshift k m hm_le
        have hsh_sq : (qaWeight α M_wt (2 * B₀) (m + k)) ^ 2 ≤ (qaWeight α A_sh B_sh k) ^ 2 :=
          pow_le_pow_left₀ (qaWeight_pos hα.1.le hM (by linarith) _).le hsh 2
        calc E_cube (m + k) n ≤ (qaWeight α M_wt (2 * B₀) (m + k)) ^ 2 * D n := hE_le
          _ ≤ (qaWeight α A_sh B_sh k) ^ 2 * (3 * e n) :=
              mul_le_mul hsh_sq hDn (tsum_nonneg fun j ↦
                mul_nonneg (hwj_pos j).le (hE_cube_nn j n)) (sq_nonneg _)
          _ = 3 * (qaWeight α A_sh B_sh k) ^ 2 * e n := by ring
      have hsum_bd : ∑ m ∈ Finset.range (d + 1),
            ∑ ρ : Fin (m + k) → Fin d, ∫ y in Q n, ‖iteratedPartial ρ G y‖ ^ 2 ≤
          ((d : ℝ) + 1) * (3 * (qaWeight α A_sh B_sh k) ^ 2 * e n) := by
        calc _ ≤ ∑ _m ∈ Finset.range (d + 1), (3 * (qaWeight α A_sh B_sh k) ^ 2 * e n) :=
              Finset.sum_le_sum hterm_j
          _ = ((d : ℝ) + 1) * (3 * (qaWeight α A_sh B_sh k) ^ 2 * e n) := by
              simp [Finset.sum_const]
      have hsq_G : ‖iteratedPartial τ G (nVec + z)‖ ^ 2 ≤
          (qaWeight α A_cube B_sh k) ^ 2 * e n := by
        calc ‖iteratedPartial τ G (nVec + z)‖ ^ 2
            ≤ ((d + 1 : ℝ) * ((d : ℝ) + 1) ^ d) *
                (((d : ℝ) + 1) * (3 * (qaWeight α A_sh B_sh k) ^ 2 * e n)) :=
              hsob.trans (mul_le_mul_of_nonneg_left hsum_bd (by positivity))
          _ = C_sob ^ 2 * (qaWeight α A_sh B_sh k) ^ 2 * e n := by
              dsimp only [C_sob]
              rw [Real.sq_sqrt (by positivity)]; ring
          _ = (qaWeight α A_cube B_sh k) ^ 2 * e n := by
              have : qaWeight α A_cube B_sh k = C_sob * qaWeight α A_sh B_sh k := by
                unfold qaWeight; dsimp only [A_cube]; ring
              rw [this, mul_pow]
      have hnorm_G : ‖iteratedPartial τ G (nVec + z)‖ ≤
          qaWeight α A_cube B_sh k * Real.sqrt (e n) := by
        have h1 := Real.sqrt_le_sqrt hsq_G
        rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (qaWeight_pos hα.1.le hA_cube_pos (by linarith) k).le] at h1
        exact h1
      calc (Real.sqrt (e n))⁻¹ * ‖iteratedPartial τ G (nVec + z)‖
          ≤ (Real.sqrt (e n))⁻¹ * (qaWeight α A_cube B_sh k * Real.sqrt (e n)) := by gcongr
        _ = qaWeight α A_cube B_sh k := by field_simp [hsqrt_pos.ne']
    have hu_L2 : 1 ≤ ∫ z in (cube (0 : ℝ) 1 : Set ℝᵈ), ‖u z‖ ^ 2 := by
      have hmp := MeasureTheory.measurePreserving_add_left (volume : Measure ℝᵈ) nVec
      have htrans := hmp.setIntegral_preimage_emb
        (MeasurableEquiv.addLeft nVec).measurableEmbedding (fun y ↦ ‖G y‖ ^ 2) (Q n)
      have hpre : (fun z ↦ nVec + z) ⁻¹' Q n = cube (0 : ℝ) 1 := by
        ext z
        simp only [Q, box, cube, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc]
        constructor
        · intro hz i
          have h : (n i : ℝ) ≤ (nVec + z).ofLp i ∧ (nVec + z).ofLp i ≤ (n i : ℝ) + 1 := hz i
          have hcoord : (nVec + z).ofLp i = (n i : ℝ) + z.ofLp i := rfl
          rw [hcoord] at h
          change (0 : ℝ) ≤ z.ofLp i ∧ z.ofLp i ≤ 1
          exact ⟨by linarith, by linarith⟩
        · intro hz i
          have h : (0 : ℝ) ≤ z.ofLp i ∧ z.ofLp i ≤ 1 := hz i
          change (n i : ℝ) ≤ (nVec + z).ofLp i ∧ (nVec + z).ofLp i ≤ (n i : ℝ) + 1
          have hcoord : (nVec + z).ofLp i = (n i : ℝ) + z.ofLp i := rfl
          rw [hcoord]; exact ⟨by linarith, by linarith⟩
      rw [hpre] at htrans
      have hpt : (fun z : ℝᵈ ↦ ‖u z‖ ^ 2) = fun z ↦ (e n)⁻¹ * ‖G (nVec + z)‖ ^ 2 := by
        ext z
        dsimp only [u]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le), mul_pow, inv_pow,
          Real.sq_sqrt hen_pos.le]
      rw [hpt, MeasureTheory.integral_const_mul, htrans]
      have : (e n)⁻¹ * e n = 1 := inv_mul_cancel₀ hen_pos.ne'
      linarith
    have hball_u : closedBall (x n - nVec) (w / 2) ⊆ cube (0 : ℝ) 1 := by
      intro z hz
      have hnz : nVec + z ∈ closedBall (x n) w := by
        rw [mem_closedBall, dist_eq_norm] at hz ⊢
        have hsub : nVec + z - x n = z - (x n - nVec) := by abel
        rw [hsub]; linarith
      have hmem := hx_box n hnz
      intro i _
      have hi : (n i : ℝ) ≤ (nVec + z).ofLp i ∧ (nVec + z).ofLp i ≤ (n i : ℝ) + 1 :=
        hmem i (mem_univ i)
      have hcoord : (nVec + z).ofLp i = (n i : ℝ) + z.ofLp i := rfl
      rw [hcoord] at hi
      change (0 : ℝ) ≤ z.ofLp i ∧ z.ofLp i ≤ 1
      exact ⟨by linarith, by linarith⟩
    have hlb := hcube_lb u (x n - nVec) hu_sm hu_bd hu_L2 hball_u
    have hmp_b := MeasureTheory.measurePreserving_add_left (volume : Measure ℝᵈ) nVec
    have htrans_b := hmp_b.setIntegral_preimage_emb
      (MeasurableEquiv.addLeft nVec).measurableEmbedding (fun y ↦ ‖G y‖ ^ 2)
      (closedBall (x n) (w / 2))
    have hpre_b : (fun z ↦ nVec + z) ⁻¹' closedBall (x n) (w / 2) =
        closedBall (x n - nVec) (w / 2) := by
      ext z; simp only [Set.mem_preimage, mem_closedBall, dist_eq_norm]
      have : nVec + z - x n = z - (x n - nVec) := by abel
      rw [this]
    rw [hpre_b] at htrans_b
    have hpt : (fun z : ℝᵈ ↦ ‖u z‖ ^ 2) = fun z ↦ (e n)⁻¹ * ‖G (nVec + z)‖ ^ 2 := by
      ext z; dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le), mul_pow, inv_pow,
        Real.sq_sqrt hen_pos.le]
    rw [hpt, MeasureTheory.integral_const_mul, htrans_b] at hlb
    have hmul := mul_le_mul_of_nonneg_left hlb hen_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hen_pos.ne', one_mul, mul_comm (e n) δ] at hmul
  -- Half-radius balls `closedBall (x n) (w / 2)` are pairwise disjoint and lie inside `U`
  have hballs_disj : Pairwise (Disjoint on fun n : Fin d → ℤ ↦ closedBall (x n) (w / 2)) := by
    intro n₁ n₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    have hstrict : ∀ (n : Fin d → ℤ), z ∈ closedBall (x n) (w / 2) →
        ∀ i : Fin d, (n i : ℝ) < z.ofLp i ∧ z.ofLp i < (n i : ℝ) + 1 := by
      intro n hzn i
      have hplus : z + (w / 2) • EuclideanSpace.single i (1 : ℝ) ∈ closedBall (x n) w := by
        rw [mem_closedBall, dist_eq_norm] at hzn ⊢
        have h1 : z + (w / 2) • EuclideanSpace.single i (1 : ℝ) - x n =
            (z - x n) + (w / 2) • EuclideanSpace.single i (1 : ℝ) := by abel
        rw [h1]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg (by positivity),
          (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 i, mul_one]
        linarith
      have hminus : z - (w / 2) • EuclideanSpace.single i (1 : ℝ) ∈ closedBall (x n) w := by
        rw [mem_closedBall, dist_eq_norm] at hzn ⊢
        have h1 : z - (w / 2) • EuclideanSpace.single i (1 : ℝ) - x n =
            (z - x n) - (w / 2) • EuclideanSpace.single i (1 : ℝ) := by abel
        rw [h1]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg (by positivity),
          (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 i, mul_one]
        linarith
      have hp := (hx_box n hplus) i (mem_univ i)
      have hm := (hx_box n hminus) i (mem_univ i)
      change (n i : ℝ) ≤ (z + (w / 2) • EuclideanSpace.single i (1 : ℝ)).ofLp i ∧
        (z + (w / 2) • EuclideanSpace.single i (1 : ℝ)).ofLp i ≤ (n i : ℝ) + 1 at hp
      change (n i : ℝ) ≤ (z - (w / 2) • EuclideanSpace.single i (1 : ℝ)).ofLp i ∧
        (z - (w / 2) • EuclideanSpace.single i (1 : ℝ)).ofLp i ≤ (n i : ℝ) + 1 at hm
      have hsingle : (EuclideanSpace.single i (1 : ℝ)).ofLp i = 1 := by
        simp [EuclideanSpace.single]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hsingle,
        mul_one] at hp hm
      exact ⟨by linarith, by linarith⟩
    apply hne; funext i
    have h1 := hstrict n₁ hz₁ i
    have h2 := hstrict n₂ hz₂ i
    have hf1 : ⌊z.ofLp i⌋ = n₁ i := Int.floor_eq_iff.mpr ⟨h1.1.le, h1.2⟩
    have hf2 : ⌊z.ofLp i⌋ = n₂ i := Int.floor_eq_iff.mpr ⟨h2.1.le, h2.2⟩
    exact hf1.symm.trans hf2
  -- Sum over good cubes and compare with `∫_U ‖G‖² = (eLpNorm (U.indicator g) 2).toReal²`
  have he_summ : Summable e := by
    have h1 := hE_cube_sum 0
    refine h1.1.congr fun n ↦ ?_
    dsimp only [E_cube, e]
    rw [Fintype.sum_unique]
    simp [iteratedPartial_zero]
  have hgood_sum : (1 / 2 : ℝ) * ‖g‖ ^ 2 ≤ ∑' n : Fin d → ℤ, if Good n then e n else 0 := by
    have hbad_le : ∀ n : Fin d → ℤ, (if Good n then (0 : ℝ) else e n) ≤ (1 / 3 : ℝ) * D n := by
      intro n
      split_ifs with hG
      · exact mul_nonneg (by norm_num) (tsum_nonneg fun j ↦
          mul_nonneg (hwj_pos j).le (hE_cube_nn j n))
      · dsimp only [Good] at hG
        by_cases he0 : e n = 0
        · rw [he0]; exact mul_nonneg (by norm_num) (tsum_nonneg fun j ↦
            mul_nonneg (hwj_pos j).le (hE_cube_nn j n))
        · have hen_pos : 0 < e n := lt_of_le_of_ne (he_nn n) (Ne.symm he0)
          have hnot : ¬ D n ≤ 3 * e n := fun hle ↦ hG ⟨hle, hen_pos⟩
          linarith
    have hsumm_g : Summable (fun n ↦ if Good n then e n else 0) :=
      Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> [exact he_nn n; exact le_rfl])
        (fun n ↦ by split_ifs <;> [exact le_rfl; exact he_nn n]) he_summ
    have hsumm_b : Summable (fun n ↦ if Good n then (0 : ℝ) else e n) :=
      Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> [exact le_rfl; exact he_nn n])
        (fun n ↦ by split_ifs <;> [exact he_nn n; exact le_rfl]) he_summ
    have hsplit : (∑' n, if Good n then e n else 0) + (∑' n, if Good n then (0 : ℝ) else e n) =
        ∑' n, e n := by
      rw [← hsumm_g.tsum_add hsumm_b]
      refine tsum_congr fun n ↦ by split_ifs <;> ring
    have hbad_sum : (∑' n, if Good n then (0 : ℝ) else e n) ≤ (4 / 9 : ℝ) * ‖g‖ ^ 2 := by
      calc (∑' n, if Good n then (0 : ℝ) else e n)
          ≤ ∑' n, (1 / 3 : ℝ) * D n :=
            Summable.tsum_le_tsum hbad_le hsumm_b (hD_sum_le.1.mul_left _)
        _ = (1 / 3 : ℝ) * ∑' n, D n := tsum_mul_left
        _ ≤ (1 / 3 : ℝ) * ((4 / 3 : ℝ) * ‖g‖ ^ 2) := by gcongr; exact hD_sum_le.2
        _ = (4 / 9 : ℝ) * ‖g‖ ^ 2 := by ring
    linarith [he_sum, sq_nonneg ‖g‖]
  -- Lower bound `∫_U ‖G‖²` by the sum over half-radius balls
  have hU_sub : (⋃ n : Fin d → ℤ, closedBall (x n) (w / 2)) ⊆ U :=
    Set.iUnion_mono fun n ↦ closedBall_subset_closedBall (by linarith)
  have hU_int_lb : ∫ z in ⋃ n : Fin d → ℤ, closedBall (x n) (w / 2), ‖G z‖ ^ 2 ≤
      ∫ z in U, ‖G z‖ ^ 2 :=
    MeasureTheory.setIntegral_mono_set hG_L2_int.integrableOn
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hU_sub)
  have hballs_sum := MeasureTheory.integral_iUnion
    (fun n ↦ isClosed_closedBall.measurableSet) hballs_disj hG_L2_int.integrableOn
  have hballs_summ : Summable (fun n : Fin d → ℤ ↦ ∫ z in closedBall (x n) (w / 2), ‖G z‖ ^ 2) := by
    refine summable_of_sum_le (c := ∫ z : ℝᵈ, ‖G z‖ ^ 2)
      (fun n ↦ setIntegral_nonneg isClosed_closedBall.measurableSet fun _ _ ↦ sq_nonneg _)
      fun F ↦ ?_
    rw [← MeasureTheory.integral_biUnion_finset F
      (fun n _ ↦ isClosed_closedBall.measurableSet)
      (hballs_disj.set_pairwise _)
      (fun n _ ↦ hG_L2_int.integrableOn)]
    exact MeasureTheory.setIntegral_le_integral hG_L2_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hsumm_g : Summable (fun n ↦ if Good n then e n else 0) :=
    Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> [exact he_nn n; exact le_rfl])
      (fun n ↦ by split_ifs <;> [exact le_rfl; exact he_nn n]) he_summ
  have hG_U_lb : (δ / 2) * ‖g‖ ^ 2 ≤ ∫ z in U, ‖G z‖ ^ 2 := by
    calc (δ / 2) * ‖g‖ ^ 2 = δ * ((1 / 2 : ℝ) * ‖g‖ ^ 2) := by ring
      _ ≤ δ * ∑' n, (if Good n then e n else 0) := by gcongr
      _ = ∑' n, δ * (if Good n then e n else 0) := tsum_mul_left.symm
      _ ≤ ∑' n, ∫ z in closedBall (x n) (w / 2), ‖G z‖ ^ 2 := by
          refine Summable.tsum_le_tsum (fun n ↦ ?_) (hsumm_g.mul_left δ) hballs_summ
          split_ifs with hGn
          · exact hgood_lb n hGn
          · rw [mul_zero]
            exact setIntegral_nonneg isClosed_closedBall.measurableSet fun _ _ ↦ sq_nonneg _
      _ = ∫ z in ⋃ n : Fin d → ℤ, closedBall (x n) (w / 2), ‖G z‖ ^ 2 := hballs_sum.symm
      _ ≤ ∫ z in U, ‖G z‖ ^ 2 := hU_int_lb
  -- Relate `∫_U ‖G‖²` to `(eLpNorm (U.indicator g) 2 volume).toReal ^ 2`
  have hUg_mem2 : MemLp (U.indicator (g : ℝᵈ → ℂ)) 2 volume :=
    (Lp.memLp g).indicator hU_meas.nullMeasurableSet
  have hUg_eq : (eLpNorm (U.indicator (g : ℝᵈ → ℂ)) 2 volume).toReal ^ 2 =
      ∫ z in U, ‖G z‖ ^ 2 := by
    rw [eLpNorm_toReal_sq_eq_integral hUg_mem2]
    have hpt : (fun z : ℝᵈ ↦ ‖U.indicator (g : ℝᵈ → ℂ) z‖ ^ 2) =ᵐ[volume]
        U.indicator (fun z : ℝᵈ ↦ ‖G z‖ ^ 2) := by
      filter_upwards [hg_ae_G] with z hz
      by_cases hzU : z ∈ U <;> simp [hzU, hz]
    rw [integral_congr_ae hpt, MeasureTheory.integral_indicator hU_meas]
  have hsq_final :
      (c_pls * ‖g‖) ^ 2 ≤ (eLpNorm (U.indicator (g : ℝᵈ → ℂ)) 2 volume).toReal ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (half_pos hδ_pos).le, hUg_eq]
    exact hG_U_lb
  nlinarith [mul_nonneg hc_pls_pos.le (norm_nonneg g), ENNReal.toReal_nonneg
    (a := eLpNorm (U.indicator (g : ℝᵈ → ℂ)) 2 volume)]

end MathlibExt.Analysis.Fourier.QuasianalyticPLS
