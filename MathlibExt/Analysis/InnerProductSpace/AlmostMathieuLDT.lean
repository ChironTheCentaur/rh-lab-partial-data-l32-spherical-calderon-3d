/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuCocycleTrace
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuLyapunov

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Root Fourier Decay, Interval Decomposition, and Large Deviation Theorem

For the almost Mathieu transfer cocycle `A^{(N)}_{ω, E}(x)` (`AlmostMathieuAubry`), this module
proves the three analytic estimates driving Bourgain–Jitomirskaya (2002):

1. **Polynomial-root Fourier expansion (`exists_fourier_coeffs_log_norm`):**
   `‖A^{(N)}_{ω, E}(x)‖_F² = e^{-4 π i N x} Q_N(e^{2 π i x})` for a complex polynomial `Q_N` of
   degree `≤ 4 N` with no roots on `|w| = 1`. Factoring `Q_N` over `ℂ` and expanding `log |1 - z|`
   yields an absolutely summable Fourier series for `u_N(x) = (1/N) log ‖A^{(N)}(x)‖` with
   `c 0 = L_N` and `‖c k‖ ≤ 1 / |k|` for all `k ≠ 0` — avoiding subharmonic potential theory.
2. **Shrunken good set (`exists_shrunken_good_set`):**
   the level sets `u_N = L_N ± κ` and `u_{2N} = L_{2N} ± κ` cross `(0, 1)` at most `24 N` times,
   producing a measurable set `G ⊆ [0, 1]` with `volume.real ([0, 1] \ G) ≤ volume.real Ω_N +
   volume.real Ω_{2N} + 50 N η` whose `η`-neighborhood (mod 1) stays inside the good set —
   avoiding semi-algebraic geometry in Bourgain–Jitomirskaya Lemma 8.
3. **Dirichlet approximation (`exists_coprime_rat_approx`) and Fejér-kernel Large Deviation
   Theorem (`ldt_almostMathieu`, Bourgain–Jitomirskaya Lemma 4):**
   when `|E| ≤ B`, `|ω - a/q| < 1/q²` (`gcd(a, q) = 1`), `0 < κ < 1`, `κ² q ≥ 1000`, and
   `N ≥ 200 C₀ q / κ²`, we prove
   `volume.real {x ∈ [0, 1] | |u_N(x) - L_N| > κ} ≤ exp (-κ q / 400)`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAvalanche

open Complex Matrix MeasureTheory Filter Topology Polynomial
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
open scoped Matrix.Norms.Frobenius

/-! ## Section 1: Polynomial-Root Fourier Expansion and Interval Decomposition -/

section PolynomialFourier

/-- Complex exponential `e^{2 π i t}`. -/
noncomputable abbrev e2pi (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * t * I)

theorem norm_e2pi (t : ℝ) : ‖e2pi t‖ = 1 := by
  unfold e2pi
  rw [show (2 : ℂ) * Real.pi * t * I = ((2 * Real.pi * t : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem e2pi_add (s t : ℝ) : e2pi (s + t) = e2pi s * e2pi t := by
  unfold e2pi; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem e2pi_zero : e2pi 0 = 1 := by simp [e2pi]

theorem e2pi_neg (t : ℝ) : e2pi (-t) = (e2pi t)⁻¹ := by
  unfold e2pi; rw [← Complex.exp_neg]; congr 1; push_cast; ring

theorem conj_e2pi (t : ℝ) : starRingEnd ℂ (e2pi t) = e2pi (-t) := by
  unfold e2pi
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]

theorem e2pi_int_mul (k : ℤ) (t : ℝ) : e2pi ((k : ℝ) * t) = e2pi t ^ k := by
  unfold e2pi
  rw [← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

theorem e2pi_nat_mul (n : ℕ) (t : ℝ) : e2pi ((n : ℝ) * t) = e2pi t ^ n := by
  unfold e2pi
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem integral_e2pi_int (k : ℤ) :
    (∫ x in (0 : ℝ)..1, e2pi ((k : ℝ) * x)) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp [e2pi_zero]
  · have hc : (2 * Real.pi * (k : ℂ) * I) ≠ 0 := by
      apply mul_ne_zero
      · apply mul_ne_zero
        · apply mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        · exact_mod_cast hk
      · exact Complex.I_ne_zero
    have hfun : (fun x : ℝ => e2pi ((k : ℝ) * x)) =
        fun x : ℝ => Complex.exp ((2 * Real.pi * (k : ℂ) * I) * (x : ℂ)) := by
      funext x; unfold e2pi; congr 1; push_cast; ring
    rw [hfun]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Complex.exp ((2 * Real.pi * (k : ℂ) * I) * (t : ℂ)) /
            (2 * Real.pi * (k : ℂ) * I))
          (Complex.exp ((2 * Real.pi * (k : ℂ) * I) * (x : ℂ))) x := fun x _ => by
      have h1 : HasDerivAt (fun t : ℝ => (2 * Real.pi * (k : ℂ) * I) * (t : ℂ))
          (2 * Real.pi * (k : ℂ) * I) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (2 * Real.pi * (k : ℂ) * I)
      have h2 := h1.cexp.div_const (2 * Real.pi * (k : ℂ) * I)
      rwa [mul_div_cancel_right₀ _ hc] at h2
    have hint : IntervalIntegrable
        (fun x : ℝ => Complex.exp ((2 * Real.pi * (k : ℂ) * I) * (x : ℂ))) volume 0 1 :=
      (Continuous.cexp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp1 : Complex.exp (2 * Real.pi * (k : ℂ) * I) = 1 := by
      rw [show (2 : ℂ) * Real.pi * (k : ℂ) * I = (k : ℂ) * (2 * Real.pi * I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [hexp1]

private theorem eval_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (z : ℂ) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z :=
  map_sum (Polynomial.evalRingHom z) f s

/-- Polynomial matrix representing `hermanMatrix α coupling E n z` in `ℂ[X]`. -/
noncomputable def hermanPolyMat (α coupling E : ℝ) (n : ℕ) :
    Matrix (Fin 2) (Fin 2) (Polynomial ℂ) :=
  !![C (E : ℂ) * X - C (coupling : ℂ) *
      (C (e2pi ((n : ℝ) * α)) * X ^ 2 + C (e2pi (-((n : ℝ) * α)))), -X; X, 0]

/-- Product `hermanPolyProd α coupling E N` representing `hermanProd α coupling E N z`. -/
noncomputable def hermanPolyProd (α coupling E : ℝ) : ℕ → Matrix (Fin 2) (Fin 2) (Polynomial ℂ)
  | 0 => 1
  | n + 1 => hermanPolyMat α coupling E n * hermanPolyProd α coupling E n

theorem eval_hermanPolyMat (α coupling E : ℝ) (n : ℕ) (z : ℂ) (i j : Fin 2) :
    (hermanPolyMat α coupling E n i j).eval z = hermanMatrix α coupling E n z i j := by
  fin_cases i <;> fin_cases j <;> simp [hermanPolyMat, hermanMatrix, e2pi]
  · ring_nf

theorem eval_hermanPolyProd (α coupling E : ℝ) (N : ℕ) (z : ℂ) (i j : Fin 2) :
    (hermanPolyProd α coupling E N i j).eval z = hermanProd α coupling E N z i j := by
  induction N generalizing i j with
  | zero =>
    fin_cases i <;> fin_cases j <;> simp [hermanPolyProd, hermanProd]
  | succ N ih =>
    simp only [hermanPolyProd, hermanProd, Matrix.mul_apply, Fin.sum_univ_two,
      Polynomial.eval_add, Polynomial.eval_mul, eval_hermanPolyMat, ih]

theorem natDegree_hermanPolyMat_le (α coupling E : ℝ) (n : ℕ) (i j : Fin 2) :
    (hermanPolyMat α coupling E n i j).natDegree ≤ 2 := by
  fin_cases i <;> fin_cases j <;> simp only [hermanPolyMat, Fin.zero_eta, Fin.mk_one,
    Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  · simp [Polynomial.natDegree_neg]
  · simp
  · simp

theorem natDegree_hermanPolyProd_le (α coupling E : ℝ) (N : ℕ) (i j : Fin 2) :
    (hermanPolyProd α coupling E N i j).natDegree ≤ 2 * N := by
  induction N generalizing i j with
  | zero =>
    fin_cases i <;> fin_cases j <;> simp [hermanPolyProd]
  | succ N ih =>
    simp only [hermanPolyProd, Matrix.mul_apply, Fin.sum_univ_two]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_mul_le.trans (by
        have h1 := natDegree_hermanPolyMat_le α coupling E N i 0
        have h2 := ih 0 j
        omega)
    · exact Polynomial.natDegree_mul_le.trans (by
        have h1 := natDegree_hermanPolyMat_le α coupling E N i 1
        have h2 := ih 1 j
        omega)

/-- Conjugate-reciprocal polynomial `p^*_D(X) = ∑_{m ≤ D} conj(coeff p m) X^{D - m}`
satisfying `p^*_D(w) = w^D conj(p(w))` on the unit circle `|w| = 1`. -/
noncomputable def conjRecip (D : ℕ) (p : Polynomial ℂ) : Polynomial ℂ :=
  ∑ m ∈ Finset.range (D + 1), C (starRingEnd ℂ (p.coeff m)) * X ^ (D - m)

theorem natDegree_conjRecip_le (D : ℕ) (p : Polynomial ℂ) :
    (conjRecip D p).natDegree ≤ D := by
  unfold conjRecip
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ => ?_
  exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; omega)

theorem eval_conjRecip_e2pi {D : ℕ} {p : Polynomial ℂ} (hdeg : p.natDegree ≤ D) (x : ℝ) :
    (conjRecip D p).eval (e2pi x) =
      e2pi x ^ D * starRingEnd ℂ (p.eval (e2pi x)) := by
  unfold conjRecip
  rw [eval_finset_sum_poly]
  have hpeval : p.eval (e2pi x) =
      ∑ m ∈ Finset.range (D + 1), p.coeff m * e2pi x ^ m :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) (e2pi x)
  rw [hpeval, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmD : m ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    map_mul, map_pow, conj_e2pi, e2pi_neg, inv_pow]
  have hene : e2pi x ≠ 0 := Complex.exp_ne_zero _
  have hpow : e2pi x ^ (D - m) = e2pi x ^ D * (e2pi x ^ m)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero m hene), ← pow_add, Nat.sub_add_cancel hmD]
  rw [hpow]
  ring

/-- The Frobenius-squared complex polynomial `Q_N(X) = ∑_{i, j} P_{i,j}(X) P^*_{i,j}(X)` of
degree `≤ 4 N`, satisfying `Q_N(e^{2π i x}) = e^{4 π i N x} ‖A^{(N)}(x)‖_F²`. -/
noncomputable def frobPoly (α coupling E : ℝ) (N : ℕ) : Polynomial ℂ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    hermanPolyProd α coupling E N i j * conjRecip (2 * N) (hermanPolyProd α coupling E N i j)

theorem natDegree_frobPoly_le (α coupling E : ℝ) (N : ℕ) :
    (frobPoly α coupling E N).natDegree ≤ 4 * N := by
  unfold frobPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  exact Polynomial.natDegree_mul_le.trans (by
    have h1 := natDegree_hermanPolyProd_le α coupling E N i j
    have h2 := natDegree_conjRecip_le (2 * N) (hermanPolyProd α coupling E N i j)
    omega)

theorem eval_frobPoly_e2pi (α coupling E : ℝ) (N : ℕ) (x : ℝ) :
    (frobPoly α coupling E N).eval (e2pi x) =
      e2pi x ^ (2 * N) * ((‖almostMathieuCocycle α coupling x E N‖ ^ 2 : ℝ) : ℂ) := by
  unfold frobPoly
  rw [eval_finset_sum_poly]
  have hrow : ∀ i : Fin 2,
      (∑ j : Fin 2,
        hermanPolyProd α coupling E N i j *
          conjRecip (2 * N) (hermanPolyProd α coupling E N i j)).eval (e2pi x) =
      ∑ j : Fin 2,
        e2pi x ^ (2 * N) * ((almostMathieuCocycle α coupling x E N i j ^ 2 : ℝ) : ℂ) := by
    intro i
    rw [eval_finset_sum_poly]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_mul, eval_conjRecip_e2pi (natDegree_hermanPolyProd_le α coupling E N i j),
      eval_hermanPolyProd, hermanProd_exp]
    simp only [Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      ofRealHom_eq_coe, smul_eq_mul, map_mul, map_pow, Complex.conj_ofReal,
      conj_e2pi, e2pi_neg, inv_pow]
    have hene : e2pi x ^ N ≠ 0 := pow_ne_zero N (Complex.exp_ne_zero _)
    have hcancel : e2pi x ^ N * (e2pi x ^ N)⁻¹ = 1 := mul_inv_cancel₀ hene
    push_cast
    linear_combination e2pi x ^ (2 * N) *
      ((almostMathieuCocycle α coupling x E N i j : ℂ) ^ 2) * hcancel
  simp_rw [hrow, ← Finset.mul_sum, frobenius_norm_sq_fin_two]
  simp only [Fin.sum_univ_two]
  push_cast
  ring

theorem norm_eval_frobPoly_e2pi (α coupling E : ℝ) (N : ℕ) (x : ℝ) :
    ‖(frobPoly α coupling E N).eval (e2pi x)‖ = ‖almostMathieuCocycle α coupling x E N‖ ^ 2 := by
  rw [eval_frobPoly_e2pi, norm_mul, norm_pow, norm_e2pi, one_pow, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]

theorem frobPoly_ne_zero (α coupling E : ℝ) (N : ℕ) :
    frobPoly α coupling E N ≠ 0 := by
  intro h0
  have h := norm_eval_frobPoly_e2pi α coupling E N 0
  rw [h0, Polynomial.eval_zero, norm_zero] at h
  have hge := two_le_norm_sq_of_det_eq_one (det_almostMathieuCocycle α coupling 0 E N)
  linarith

theorem eval_frobPoly_ne_zero_of_norm_eq_one (α coupling E : ℝ) (N : ℕ) {z : ℂ}
    (hz : ‖z‖ = 1) : (frobPoly α coupling E N).eval z ≠ 0 := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, z = e2pi θ := by
    refine ⟨Complex.arg z / (2 * Real.pi), ?_⟩
    have h1 := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at h1
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    calc z = Complex.exp ((Complex.arg z : ℂ) * I) := h1.symm
      _ = e2pi (Complex.arg z / (2 * Real.pi)) := by
          unfold e2pi; congr 1; push_cast; field_simp [hpi]
  rw [hθ]
  intro h0
  have h := norm_eval_frobPoly_e2pi α coupling E N θ
  rw [h0, norm_zero] at h
  have hge := two_le_norm_sq_of_det_eq_one (det_almostMathieuCocycle α coupling θ E N)
  linarith

/-- Fourier coefficient of `x ↦ log ‖e^{2π i x} - r‖` for a single non-unimodular root `r : ℂ`. -/
noncomputable def rootLogCoeff (r : ℂ) (k : ℤ) : ℂ :=
  if ‖r‖ < 1 then
    match k with
    | Int.ofNat 0 => 0
    | Int.ofNat (m + 1) => -(starRingEnd ℂ r ^ (m + 1)) / (2 * ((m + 1 : ℕ) : ℂ))
    | Int.negSucc m => -(r ^ (m + 1)) / (2 * ((m + 1 : ℕ) : ℂ))
  else
    match k with
    | Int.ofNat 0 => (Real.log ‖r‖ : ℂ)
    | Int.ofNat (m + 1) => -(r⁻¹ ^ (m + 1)) / (2 * ((m + 1 : ℕ) : ℂ))
    | Int.negSucc m => -(starRingEnd ℂ r⁻¹ ^ (m + 1)) / (2 * ((m + 1 : ℕ) : ℂ))

theorem norm_rootLogCoeff_le {r : ℂ} (hr : ‖r‖ ≠ 1) {k : ℤ} (hk : k ≠ 0) :
    ‖rootLogCoeff r k‖ ≤ 1 / (2 * |(k : ℝ)|) := by
  unfold rootLogCoeff
  split_ifs with hlt
  · cases k with
    | ofNat n =>
      cases n with
      | zero => exact absurd rfl hk
      | succ m =>
        simp only [norm_div, norm_neg, norm_pow, Complex.norm_conj, norm_mul,
          Complex.norm_ofNat, Complex.norm_natCast]
        have h1 : ‖r‖ ^ (m + 1) ≤ 1 := pow_le_one₀ (norm_nonneg r) hlt.le
        have hpos : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) := by positivity
        have habs : |((Int.ofNat (m + 1) : ℤ) : ℝ)| = ((m + 1 : ℕ) : ℝ) := by
          rw [Int.ofNat_eq_natCast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
        rw [habs]
        exact div_le_div_of_nonneg_right h1 hpos.le
    | negSucc m =>
      simp only [norm_div, norm_neg, norm_pow, norm_mul, Complex.norm_ofNat,
        Complex.norm_natCast]
      have h1 : ‖r‖ ^ (m + 1) ≤ 1 := pow_le_one₀ (norm_nonneg r) hlt.le
      have hpos : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) := by positivity
      have habs : |((Int.negSucc m : ℤ) : ℝ)| = ((m + 1 : ℕ) : ℝ) := by
        rw [Int.cast_negSucc, abs_neg, abs_of_nonneg (by positivity)]
      rw [habs]
      exact div_le_div_of_nonneg_right h1 hpos.le
  · have hgt : 1 < ‖r‖ := lt_of_le_of_ne (not_lt.mp hlt) hr.symm
    have hinv : ‖r⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hgt
    cases k with
    | ofNat n =>
      cases n with
      | zero => exact absurd rfl hk
      | succ m =>
        simp only [norm_div, norm_neg, norm_pow, norm_mul, Complex.norm_ofNat,
          Complex.norm_natCast]
        have h1 : ‖r⁻¹‖ ^ (m + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hinv.le
        have hpos : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) := by positivity
        have habs : |((Int.ofNat (m + 1) : ℤ) : ℝ)| = ((m + 1 : ℕ) : ℝ) := by
          rw [Int.ofNat_eq_natCast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
        rw [habs]
        exact div_le_div_of_nonneg_right h1 hpos.le
    | negSucc m =>
      simp only [norm_div, norm_neg, norm_pow, Complex.norm_conj, norm_mul,
        Complex.norm_ofNat, Complex.norm_natCast]
      have h1 : ‖r⁻¹‖ ^ (m + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hinv.le
      have hpos : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) := by positivity
      have habs : |((Int.negSucc m : ℤ) : ℝ)| = ((m + 1 : ℕ) : ℝ) := by
        rw [Int.cast_negSucc, abs_neg, abs_of_nonneg (by positivity)]
      rw [habs]
      exact div_le_div_of_nonneg_right h1 hpos.le

private def natSumEquivInt : ℕ ⊕ ℕ ≃ ℤ where
  toFun := Sum.elim Int.ofNat Int.negSucc
  invFun := fun k => match k with | Int.ofNat n => Sum.inl n | Int.negSucc m => Sum.inr m
  left_inv := fun s => by cases s <;> rfl
  right_inv := fun k => by cases k <;> rfl

private theorem summable_int_of_nat_negSucc {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {f : ℤ → M} (hpos : Summable fun n : ℕ => f (Int.ofNat n))
    (hneg : Summable fun m : ℕ => f (Int.negSucc m)) : Summable f :=
  natSumEquivInt.summable_iff.mp (Summable.sum (f ∘ natSumEquivInt) hpos hneg)

private theorem tsum_int_eq_nat_add_negSucc {M : Type*} [AddCommGroup M] [UniformSpace M]
    [IsUniformAddGroup M] [CompleteSpace M] [T2Space M] {f : ℤ → M} (hf : Summable f) :
    ∑' k : ℤ, f k = (∑' n : ℕ, f (Int.ofNat n)) + ∑' m : ℕ, f (Int.negSucc m) := by
  have hpos : Summable fun n : ℕ => f (Int.ofNat n) := hf.comp_injective Int.ofNat_injective
  have hneg : Summable fun m : ℕ => f (Int.negSucc m) :=
    hf.comp_injective fun _ _ h => Int.negSucc.inj h
  rw [← natSumEquivInt.tsum_eq f]
  exact Summable.tsum_sum hpos hneg

theorem summable_norm_rootLogCoeff {r : ℂ} (hr : ‖r‖ ≠ 1) :
    Summable fun k : ℤ => ‖rootLogCoeff r k‖ := by
  let ρ : ℝ := if ‖r‖ < 1 then ‖r‖ else ‖r⁻¹‖
  have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; split_ifs <;> exact norm_nonneg _
  have hρ_lt : ρ < 1 := by
    dsimp only [ρ]; split_ifs with hlt
    · exact hlt
    · rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (lt_of_le_of_ne (not_lt.mp hlt) hr.symm)
  have hgeom : Summable fun m : ℕ => ρ ^ (m + 1) :=
    (summable_geometric_of_lt_one hρ_nn hρ_lt).comp_injective Nat.succ_injective
  have hpos_sum : Summable fun n : ℕ => ‖rootLogCoeff r (Int.ofNat n)‖ := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hgeom
    unfold rootLogCoeff ρ
    split_ifs with hlt
    · simp only [norm_div, norm_neg, norm_pow, Complex.norm_conj, norm_mul,
        Complex.norm_ofNat, Complex.norm_natCast]
      exact div_le_self (pow_nonneg (norm_nonneg _) _) (by
        have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        linarith)
    · simp only [norm_div, norm_neg, norm_pow, norm_mul, Complex.norm_ofNat,
        Complex.norm_natCast]
      exact div_le_self (pow_nonneg (norm_nonneg _) _) (by
        have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        linarith)
  have hneg_sum : Summable fun m : ℕ => ‖rootLogCoeff r (Int.negSucc m)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hgeom
    unfold rootLogCoeff ρ
    split_ifs with hlt
    · simp only [norm_div, norm_neg, norm_pow, norm_mul, Complex.norm_ofNat,
        Complex.norm_natCast]
      exact div_le_self (pow_nonneg (norm_nonneg _) _) (by
        have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        linarith)
    · simp only [norm_div, norm_neg, norm_pow, Complex.norm_conj, norm_mul,
        Complex.norm_ofNat, Complex.norm_natCast]
      exact div_le_self (pow_nonneg (norm_nonneg _) _) (by
        have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        linarith)
  exact summable_int_of_nat_negSucc hpos_sum hneg_sum

/-- Exact Fourier series of `x ↦ log ‖e^{2π i x} - r‖` for any `r ∈ ℂ` with `‖r‖ ≠ 1`. -/
theorem hasSum_rootLogCoeff {r : ℂ} (hr : ‖r‖ ≠ 1) (x : ℝ) :
    HasSum (fun k : ℤ => rootLogCoeff r k * e2pi ((k : ℝ) * x))
      ((Real.log ‖e2pi x - r‖ : ℝ) : ℂ) := by
  have hnorm_sum : Summable fun k : ℤ => ‖rootLogCoeff r k * e2pi ((k : ℝ) * x)‖ := by
    simpa [norm_mul, norm_e2pi] using summable_norm_rootLogCoeff hr
  have hfs : Summable fun k : ℤ => rootLogCoeff r k * e2pi ((k : ℝ) * x) := hnorm_sum.of_norm
  have hunit_log : ∀ z : ℂ, ‖z‖ < 1 →
      HasSum (fun m : ℕ =>
        (-(starRingEnd ℂ z ^ (m + 1)) / (2 * ((m + 1 : ℕ) : ℂ)) +
          -(z ^ (m + 1)) / (2 * ((m + 1 : ℕ) : ℂ))))
        ((Real.log ‖1 - z‖ : ℝ) : ℂ) := fun z hz => by
    have h1 := Complex.hasSum_taylorSeries_neg_log' hz
    have h2 : HasSum (fun m : ℕ => starRingEnd ℂ (z ^ (m + 1) / ((m : ℂ) + 1)))
        (starRingEnd ℂ (-Complex.log (1 - z))) :=
      h1.map (starRingEnd ℂ).toAddMonoidHom Complex.continuous_conj
    have hsum := ((h2.add h1).mul_left (-(1 / 2 : ℂ)))
    have htarget : -(1 / 2 : ℂ) * (starRingEnd ℂ (-Complex.log (1 - z)) + -Complex.log (1 - z)) =
        ((Real.log ‖1 - z‖ : ℝ) : ℂ) := by
      have hre : ((Complex.log (1 - z)).re : ℂ) = ((Real.log ‖1 - z‖ : ℝ) : ℂ) := by
        rw [Complex.log_re]
      have hadd := Complex.add_conj (Complex.log (1 - z))
      push_cast at hadd
      rw [← hre]
      simp only [map_neg]
      linear_combination (1 / 2 : ℂ) * hadd
    rw [htarget] at hsum
    refine hsum.congr_fun fun m => ?_
    simp only [map_div₀, map_pow, map_add, map_natCast, map_one]
    simp only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  have hsplit_int : ∀ g : ℤ → ℂ, Summable g →
      ∑' k : ℤ, g k = g 0 + ∑' m : ℕ, (g (Int.ofNat (m + 1)) + g (Int.negSucc m)) := fun g hg => by
    have hg_pos : Summable fun n : ℕ => g (Int.ofNat n) := hg.comp_injective Int.ofNat_injective
    have hg_neg : Summable fun m : ℕ => g (Int.negSucc m) :=
      hg.comp_injective fun _ _ h => Int.negSucc.inj h
    have hg_pos1 : Summable fun m : ℕ => g (Int.ofNat (m + 1)) :=
      (summable_nat_add_iff 1).mpr hg_pos
    rw [tsum_int_eq_nat_add_negSucc hg, hg_pos.tsum_eq_zero_add, hg_pos1.tsum_add hg_neg]
    simp [add_assoc]
  suffices htsum : ∑' k : ℤ, rootLogCoeff r k * e2pi ((k : ℝ) * x) =
      ((Real.log ‖e2pi x - r‖ : ℝ) : ℂ) by
    exact htsum ▸ hfs.hasSum
  rw [hsplit_int _ hfs]
  by_cases hlt : ‖r‖ < 1
  · have h0 : rootLogCoeff r 0 * e2pi ((0 : ℤ) * x) = 0 := by simp [rootLogCoeff, hlt]
    rw [h0, zero_add]
    have hz : ‖r * e2pi (-x)‖ < 1 := by rwa [norm_mul, norm_e2pi, mul_one]
    have hlog_eq : ‖e2pi x - r‖ = ‖1 - r * e2pi (-x)‖ := by
      have hfac : e2pi x - r = e2pi x * (1 - r * e2pi (-x)) := by
        rw [mul_sub, mul_one, ← mul_assoc, mul_comm (e2pi x) r, mul_assoc,
          ← e2pi_add, add_neg_cancel, e2pi_zero, mul_one]
      rw [hfac, norm_mul, norm_e2pi, one_mul]
    rw [hlog_eq]
    have hpair := hunit_log (r * e2pi (-x)) hz
    rw [← hpair.tsum_eq]
    congr 1; funext m
    simp only [rootLogCoeff, hlt, ↓reduceIte, Int.ofNat_eq_natCast, Int.cast_natCast,
      Int.cast_negSucc, e2pi_nat_mul, map_mul, conj_e2pi, neg_neg, mul_pow]
    have hneg_e : e2pi (-((m + 1 : ℕ) : ℝ) * x) = e2pi (-x) ^ (m + 1) := by
      rw [show -((m + 1 : ℕ) : ℝ) * x = ((m + 1 : ℕ) : ℝ) * (-x) by ring, e2pi_nat_mul]
    rw [hneg_e]
    ring
  · have hgt : 1 < ‖r‖ := lt_of_le_of_ne (not_lt.mp hlt) hr.symm
    have h0 : rootLogCoeff r 0 * e2pi ((0 : ℤ) * x) = ((Real.log ‖r‖ : ℝ) : ℂ) := by
      simp [rootLogCoeff, hlt, e2pi_zero]
    rw [h0]
    have hz : ‖r⁻¹ * e2pi x‖ < 1 := by
      rw [norm_mul, norm_e2pi, mul_one, norm_inv]
      exact inv_lt_one_of_one_lt₀ hgt
    have hlog_eq : Real.log ‖e2pi x - r‖ = Real.log ‖r‖ + Real.log ‖1 - r⁻¹ * e2pi x‖ := by
      have hr0 : r ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hfac : e2pi x - r = (-r) * (1 - r⁻¹ * e2pi x) := by
        rw [mul_sub, mul_one, ← mul_assoc, neg_mul, mul_inv_cancel₀ hr0]; ring
      have h1z : ‖1 - r⁻¹ * e2pi x‖ ≠ 0 := by
        have htri := norm_sub_norm_le 1 (r⁻¹ * e2pi x)
        rw [norm_one] at htri
        linarith
      rw [hfac, norm_mul, norm_neg, Real.log_mul (by linarith) h1z]
    rw [hlog_eq, Complex.ofReal_add]
    congr 1
    have hpair := hunit_log (r⁻¹ * e2pi x) hz
    rw [← hpair.tsum_eq]
    congr 1; funext m
    simp only [rootLogCoeff, hlt, ↓reduceIte, Int.ofNat_eq_natCast, Int.cast_natCast,
      Int.cast_negSucc, e2pi_nat_mul, map_mul, conj_e2pi, mul_pow]
    have hneg_e : e2pi (-((m + 1 : ℕ) : ℝ) * x) = e2pi (-x) ^ (m + 1) := by
      rw [show -((m + 1 : ℕ) : ℝ) * x = ((m + 1 : ℕ) : ℝ) * (-x) by ring, e2pi_nat_mul]
    rw [hneg_e]
    ring

private theorem multiset_norm_sum_le (s : Multiset ℂ) :
    ‖s.sum‖ ≤ (s.map norm).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.sum_cons, Multiset.map_cons]
    exact (norm_add_le _ _).trans (by gcongr)

private theorem multiset_sum_le_card_mul (s : Multiset ℂ) (f : ℂ → ℝ) (B : ℝ)
    (h : ∀ r ∈ s, f r ≤ B) : (s.map f).sum ≤ (s.card : ℝ) * B := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    have ha := h a (Multiset.mem_cons_self a s)
    have hs := ih fun r hr => h r (Multiset.mem_cons_of_mem hr)
    linarith

private theorem multiset_summable_rootLogCoeff (R : Multiset ℂ) (hR : ∀ r ∈ R, ‖r‖ ≠ 1) :
    Summable fun k : ℤ => (R.map fun r => ‖rootLogCoeff r k‖).sum := by
  induction R using Multiset.induction_on with
  | empty => simp [summable_zero]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (summable_norm_rootLogCoeff (hR a (Multiset.mem_cons_self a s))).add
      (ih fun r hr => hR r (Multiset.mem_cons_of_mem hr))

private theorem multiset_log_prod_norm (R : Multiset ℂ) (x : ℝ)
    (hR : ∀ r ∈ R, ‖e2pi x - r‖ ≠ 0) :
    Real.log (R.map fun r => ‖e2pi x - r‖).prod = (R.map fun r => Real.log ‖e2pi x - r‖).sum := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    have ha : ‖e2pi x - a‖ ≠ 0 := hR a (Multiset.mem_cons_self a s)
    have hs : (s.map fun r => ‖e2pi x - r‖).prod ≠ 0 :=
      Multiset.prod_ne_zero fun h0 => by
        obtain ⟨r, hr, hre⟩ := Multiset.mem_map.mp h0
        exact hR r (Multiset.mem_cons_of_mem hr) hre
    rw [Real.log_mul ha hs, ih fun r hr => hR r (Multiset.mem_cons_of_mem hr)]

private theorem multiset_ofReal_sum (R : Multiset ℂ) (f : ℂ → ℝ) :
    (((R.map f).sum : ℝ) : ℂ) = (R.map fun r => ((f r : ℝ) : ℂ)).sum := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private theorem multiset_hasSum_rootLogCoeff (R : Multiset ℂ) (hR : ∀ r ∈ R, ‖r‖ ≠ 1) (x : ℝ) :
    HasSum (fun k : ℤ => (R.map fun r => rootLogCoeff r k).sum * e2pi ((k : ℝ) * x))
      (R.map fun r => ((Real.log ‖e2pi x - r‖ : ℝ) : ℂ)).sum := by
  induction R using Multiset.induction_on with
  | empty => simp [hasSum_zero]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, add_mul]
    exact (hasSum_rootLogCoeff (hR a (Multiset.mem_cons_self a s)) x).add
      (ih fun r hr => hR r (Multiset.mem_cons_of_mem hr))

/-- **Polynomial-root Fourier expansion of `(1/N) log ‖A^{(N)}_{ω, E}(x)‖`.**
There exists an absolutely summable Fourier sequence `c : ℤ → ℂ` with `c 0 = L_N(ω, E)`,
`‖c k‖ ≤ 1 / |k|` for all `k ≠ 0`, and `∑' k, c k e^{2π i k x} = (1/N) log ‖A^{(N)}(x)‖`
pointwise for all `x : ℝ`. -/
public theorem exists_fourier_coeffs_log_norm (α coupling E : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ c : ℤ → ℂ,
      Summable (fun k : ℤ => ‖c k‖) ∧
      c 0 = ((lyapunovSum α coupling E N / N : ℝ) : ℂ) ∧
      (∀ k : ℤ, k ≠ 0 → ‖c k‖ ≤ 1 / |(k : ℝ)|) ∧
      (∀ x : ℝ, HasSum (fun k : ℤ => c k * e2pi ((k : ℝ) * x))
        (((Real.log ‖almostMathieuCocycle α coupling x E N‖ / N : ℝ)) : ℂ)) := by
  set Q := frobPoly α coupling E N
  have hQ0 : Q ≠ 0 := frobPoly_ne_zero α coupling E N
  have hsplits : Q.Splits := IsAlgClosed.splits Q
  obtain ⟨R, hQ_eq⟩ := Polynomial.splits_iff_exists_multiset.mp hsplits
  have hlc : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
  have hR_card : R.card ≤ 4 * N := by
    have hdeg_eq : Q.natDegree = R.card := by
      conv_lhs => rw [hQ_eq]
      rw [Polynomial.natDegree_C_mul hlc]
      have hmon : ∀ p ∈ R.map (fun a => X - C a), p.Monic := fun p hp => by
        obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hp
        exact Polynomial.monic_X_sub_C a
      rw [Polynomial.natDegree_multiset_prod_of_monic _ hmon]
      simp
    exact hdeg_eq ▸ natDegree_frobPoly_le α coupling E N
  have hR_ne1 : ∀ r ∈ R, ‖r‖ ≠ 1 := by
    intro r hr h1
    have hev : Q.eval r = 0 := by
      rw [hQ_eq, Polynomial.eval_mul, Polynomial.eval_multiset_prod]
      have h0 : (0 : ℂ) ∈ (R.map (fun a => X - C a)).map (Polynomial.eval r) := by
        rw [Multiset.mem_map]
        refine ⟨X - C r, Multiset.mem_map.mpr ⟨r, hr, rfl⟩, by simp⟩
      rw [Multiset.prod_eq_zero h0, mul_zero]
    exact eval_frobPoly_ne_zero_of_norm_eq_one α coupling E N h1 hev
  let c : ℤ → ℂ := fun k =>
    (2 * (N : ℂ))⁻¹ * ((if k = 0 then (Real.log ‖Q.leadingCoeff‖ : ℂ) else 0) +
      (R.map fun r => rootLogCoeff r k).sum)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsumm : Summable fun k : ℤ => ‖c k‖ := by
    have hsum_R := multiset_summable_rootLogCoeff R hR_ne1
    have hsum_0 : Summable fun k : ℤ => ‖if k = 0 then (Real.log ‖Q.leadingCoeff‖ : ℂ) else 0‖ :=
      summable_of_ne_finset_zero (s := {0}) fun k hk => by
        have hk0 : k ≠ 0 := by simpa using hk
        simp [hk0]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((hsum_0.add hsum_R).mul_left (2 * (N : ℝ))⁻¹)
    dsimp only [c]
    rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
    gcongr
    have hnormR : ‖(R.map fun r => rootLogCoeff r k).sum‖ ≤
        (R.map fun r => ‖rootLogCoeff r k‖).sum := by
      simpa [Multiset.map_map] using multiset_norm_sum_le (R.map fun r => rootLogCoeff r k)
    exact (norm_add_le _ _).trans (by gcongr)
  have hhasSum : ∀ x : ℝ, HasSum (fun k : ℤ => c k * e2pi ((k : ℝ) * x))
      (((Real.log ‖almostMathieuCocycle α coupling x E N‖ / N : ℝ)) : ℂ) := by
    intro x
    have hQnorm : ‖Q.eval (e2pi x)‖ = ‖Q.leadingCoeff‖ * (R.map fun r => ‖e2pi x - r‖).prod := by
      conv_lhs => rw [hQ_eq]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
        norm_mul, Multiset.norm_prod, Multiset.map_map, Multiset.map_map]
      congr 2; exact congrArg (fun f => Multiset.map f R) (funext fun r => by simp)
    have hprod_ne : ∀ r ∈ R, ‖e2pi x - r‖ ≠ 0 := fun r hr h0 => by
      have h1 : e2pi x = r := sub_eq_zero.mp (norm_eq_zero.mp h0)
      exact hR_ne1 r hr (h1 ▸ norm_e2pi x)
    have hlog_Q : Real.log ‖Q.eval (e2pi x)‖ =
        Real.log ‖Q.leadingCoeff‖ + (R.map fun r => Real.log ‖e2pi x - r‖).sum := by
      rw [hQnorm]
      have hlc_pos : 0 < ‖Q.leadingCoeff‖ := norm_pos_iff.mpr hlc
      have hprod_pos : (R.map fun r => ‖e2pi x - r‖).prod ≠ 0 :=
        Multiset.prod_ne_zero fun h0 => by
          obtain ⟨r, hr, hre⟩ := Multiset.mem_map.mp h0
          exact hprod_ne r hr hre
      rw [Real.log_mul hlc_pos.ne' hprod_pos, multiset_log_prod_norm R x hprod_ne]
    have htarget : (((Real.log ‖almostMathieuCocycle α coupling x E N‖ / N : ℝ)) : ℂ) =
        (2 * (N : ℂ))⁻¹ * ((Real.log ‖Q.leadingCoeff‖ : ℂ) +
          (R.map fun r => ((Real.log ‖e2pi x - r‖ : ℝ) : ℂ)).sum) := by
      have h2 : Real.log ‖Q.eval (e2pi x)‖ =
          2 * Real.log ‖almostMathieuCocycle α coupling x E N‖ := by
        rw [norm_eval_frobPoly_e2pi, Real.log_pow]; push_cast; ring
      have hC : ((Real.log ‖Q.eval (e2pi x)‖ : ℝ) : ℂ) =
          (Real.log ‖Q.leadingCoeff‖ : ℂ) +
            (R.map fun r => ((Real.log ‖e2pi x - r‖ : ℝ) : ℂ)).sum := by
        rw [hlog_Q, Complex.ofReal_add, multiset_ofReal_sum]
      rw [← hC, h2]
      push_cast
      have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast hN_pos.ne'
      field_simp [hNne]
    rw [htarget]
    have h0 : HasSum (fun k : ℤ => (if k = 0 then (Real.log ‖Q.leadingCoeff‖ : ℂ) else 0) *
        e2pi ((k : ℝ) * x)) (Real.log ‖Q.leadingCoeff‖ : ℂ) := by
      convert hasSum_ite_eq (0 : ℤ) (Real.log ‖Q.leadingCoeff‖ : ℂ) using 1
      funext k; split_ifs with hk <;> simp [hk, e2pi_zero]
    have hRsum := multiset_hasSum_rootLogCoeff R hR_ne1 x
    simpa [c, mul_add, add_mul, mul_assoc] using (h0.add hRsum).mul_left (2 * (N : ℂ))⁻¹
  have hc0 : c 0 = ((lyapunovSum α coupling E N / N : ℝ) : ℂ) := by
    have hint_tsum : HasSum (fun k : ℤ => ∫ x in (0 : ℝ)..1, c k * e2pi ((k : ℝ) * x))
        (∫ x in (0 : ℝ)..1, (((Real.log ‖almostMathieuCocycle α coupling x E N‖ / N : ℝ)) : ℂ)) :=
      intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun k _ => ‖c k‖)
        (fun k => (continuous_const.mul (Continuous.cexp (by fun_prop))).aestronglyMeasurable)
        (fun k => Filter.Eventually.of_forall fun x _ => by rw [norm_mul, norm_e2pi, mul_one])
        (Filter.Eventually.of_forall fun _ _ => hsumm)
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun x _ => hhasSum x)
    have hlhs : HasSum (fun k : ℤ => ∫ x in (0 : ℝ)..1, c k * e2pi ((k : ℝ) * x)) (c 0) := by
      convert hasSum_ite_eq (0 : ℤ) (c 0) using 1
      funext k
      rw [intervalIntegral.integral_const_mul, integral_e2pi_int]
      split_ifs with hk
      · subst hk; simp
      · simp
    rw [hlhs.unique hint_tsum, intervalIntegral.integral_ofReal, intervalIntegral.integral_div,
      lyapunovSum]
  have hck : ∀ k : ℤ, k ≠ 0 → ‖c k‖ ≤ 1 / |(k : ℝ)| := by
    intro k hk
    dsimp only [c]
    rw [ite_eq_right hk, zero_add, norm_mul, norm_inv, norm_mul, Complex.norm_ofNat,
      Complex.norm_natCast]
    have hR_le : ‖(R.map fun r => rootLogCoeff r k).sum‖ ≤
        (R.card : ℝ) * (1 / (2 * |(k : ℝ)|)) := by
      calc ‖(R.map fun r => rootLogCoeff r k).sum‖
          ≤ (R.map fun r => ‖rootLogCoeff r k‖).sum := by
            simpa [Multiset.map_map] using multiset_norm_sum_le (R.map fun r => rootLogCoeff r k)
        _ ≤ (R.card : ℝ) * (1 / (2 * |(k : ℝ)|)) :=
            multiset_sum_le_card_mul R (fun r => ‖rootLogCoeff r k‖) (1 / (2 * |(k : ℝ)|))
              fun r hr => norm_rootLogCoeff_le (hR_ne1 r hr) hk
    have hcardR : (R.card : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hR_card
    have hk_pos : 0 < |(k : ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
    calc (2 * (N : ℝ))⁻¹ * ‖(R.map fun r => rootLogCoeff r k).sum‖
        ≤ (2 * (N : ℝ))⁻¹ * ((R.card : ℝ) * (1 / (2 * |(k : ℝ)|))) := by gcongr
      _ ≤ (2 * (N : ℝ))⁻¹ * ((4 * (N : ℝ)) * (1 / (2 * |(k : ℝ)|))) := by gcongr
      _ = 1 / |(k : ℝ)| := by field_simp [hN_pos.ne', hk_pos.ne']; ring
  exact ⟨c, hsumm, hc0, hck, hhasSum⟩

/-- Count of points in `(0, 1)` where `u_N(x) = t` is either all of `ℝ` or at most `4 N`. -/
theorem card_level_set_le (α coupling E : ℝ) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    (∀ x : ℝ, Real.log ‖almostMathieuCocycle α coupling x E N‖ / N = t) ∨
    ∃ S : Finset ℝ, S.card ≤ 4 * N ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        Real.log ‖almostMathieuCocycle α coupling x E N‖ / N = t → x ∈ S := by
  let R : Polynomial ℂ := frobPoly α coupling E N -
    C ((Real.exp (2 * (N : ℝ) * t) : ℝ) : ℂ) * X ^ (2 * N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have heval_iff : ∀ x : ℝ, R.eval (e2pi x) = 0 ↔
      Real.log ‖almostMathieuCocycle α coupling x E N‖ / N = t := fun x => by
    have hR : R.eval (e2pi x) =
        e2pi x ^ (2 * N) *
          (((‖almostMathieuCocycle α coupling x E N‖ ^ 2 -
            Real.exp (2 * (N : ℝ) * t) : ℝ)) : ℂ) := by
      dsimp only [R]
      rw [Polynomial.eval_sub, eval_frobPoly_e2pi, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      push_cast; ring
    rw [hR, mul_eq_zero]
    have hene : e2pi x ^ (2 * N) ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    rw [or_iff_right hene, Complex.ofReal_eq_zero, sub_eq_zero]
    have hnorm_pos : 0 < ‖almostMathieuCocycle α coupling x E N‖ :=
      zero_lt_one.trans_le (one_le_norm_almostMathieuCocycle _ _ _ _ _)
    constructor
    · intro h
      have hlog := congrArg Real.log h
      rw [Real.log_pow, Real.log_exp] at hlog
      push_cast at hlog
      rw [div_eq_iff hN_pos.ne']
      linarith
    · intro h
      have h1 : Real.log (‖almostMathieuCocycle α coupling x E N‖ ^ 2) = 2 * (N : ℝ) * t := by
        rw [Real.log_pow]; push_cast; rw [div_eq_iff hN_pos.ne'] at h; linarith
      have h2 := congrArg Real.exp h1
      rwa [Real.exp_log (pow_pos hnorm_pos 2)] at h2
  by_cases hR0 : R = 0
  · left; intro x; exact (heval_iff x).mp (by simp [hR0])
  · right
    classical
    have hdeg : R.natDegree ≤ 4 * N := by
      dsimp only [R]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (natDegree_frobPoly_le _ _ _ _) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; omega)
    have hinj : Set.InjOn e2pi (Set.Ioo (0 : ℝ) 1) := by
      intro x hx y hy hxy
      have h1 : e2pi (x - y) = 1 := by
        rw [sub_eq_add_neg, e2pi_add, e2pi_neg, hxy, mul_inv_cancel₀ (Complex.exp_ne_zero _)]
      unfold e2pi at h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
      have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
        apply mul_ne_zero
        · exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
        · exact Complex.I_ne_zero
      have hdiff : ((x - y : ℝ) : ℂ) = (k : ℂ) := by
        apply mul_right_cancel₀ hpi
        have hrew : (2 : ℂ) * Real.pi * (x - y : ℝ) * I =
            ((x - y : ℝ) : ℂ) * (2 * Real.pi * I) := by push_cast; ring
        rw [← hrew, hk]
      have hdiffR : x - y = (k : ℝ) := by exact_mod_cast hdiff
      have hlt : -1 < (k : ℝ) ∧ (k : ℝ) < 1 := ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
      have hk0 : k = 0 := by
        have h1 : (-1 : ℤ) < k := by exact_mod_cast hlt.1
        have h2 : k < (1 : ℤ) := by exact_mod_cast hlt.2
        omega
      rw [hk0, Int.cast_zero] at hdiffR
      linarith
    let f_inv : ℂ → ℝ := fun z =>
      if h : ∃ x ∈ Set.Ioo (0 : ℝ) 1, e2pi x = z then Classical.choose h else 0
    let S : Finset ℝ := R.roots.toFinset.image f_inv
    refine ⟨S, ?_, ?_⟩
    · calc S.card ≤ R.roots.toFinset.card := Finset.card_image_le
        _ ≤ R.roots.card := Multiset.toFinset_card_le _
        _ ≤ R.natDegree := Polynomial.card_roots' R
        _ ≤ 4 * N := hdeg
    · intro x hx hux
      have hroot : e2pi x ∈ R.roots := (Polynomial.mem_roots hR0).mpr ((heval_iff x).mpr hux)
      refine Finset.mem_image.mpr ⟨e2pi x, Multiset.mem_toFinset.mpr hroot, ?_⟩
      have hex : ∃ y ∈ Set.Ioo (0 : ℝ) 1, e2pi y = e2pi x := ⟨x, hx, rfl⟩
      dsimp only [f_inv]
      rw [dite_eq_left hex]
      exact hinj (Classical.choose_spec hex).1 hx (Classical.choose_spec hex).2

/-- **Shrunken Good Set Lemma (for BJ02 Lemma 8 without semi-algebraic geometry).**
Given `Ω_N = {x ∈ [0, 1] | |u_N(x) - L_N| > κ}` and `Ω_{2N}` and any `η > 0`, there exists a
measurable subset `G ⊆ [0, 1]` whose `η`-neighborhood (mod 1) stays in the good set and satisfies
`volume.real ([0, 1] \ G) ≤ volume.real Ω_N + volume.real Ω_{2N} + 50 * N * η`. -/
public theorem exists_shrunken_good_set (α coupling E : ℝ) {N : ℕ} (hN : 1 ≤ N)
    {κ η : ℝ} (_hκ : 0 < κ) (hη : 0 < η) :
    let uN : ℝ → ℝ := fun x => Real.log ‖almostMathieuCocycle α coupling x E N‖ / (N : ℝ)
    let u2N : ℝ → ℝ := fun x =>
      Real.log ‖almostMathieuCocycle α coupling x E (2 * N)‖ / ((2 * N : ℕ) : ℝ)
    let LN : ℝ := lyapunovSum α coupling E N / (N : ℝ)
    let L2N : ℝ := lyapunovSum α coupling E (2 * N) / ((2 * N : ℕ) : ℝ)
    ∃ G : Set ℝ, MeasurableSet G ∧ G ⊆ Set.Icc (0 : ℝ) 1 ∧
      (∀ x ∈ G, ∀ y : ℝ, (∃ k : ℤ, |y - x - k| < η) →
        |uN y - LN| ≤ κ ∧ |u2N y - L2N| ≤ κ) ∧
      volume.real (Set.Icc (0 : ℝ) 1 \ G) ≤
        volume.real {x ∈ Set.Icc (0 : ℝ) 1 | |uN x - LN| > κ} +
        volume.real {x ∈ Set.Icc (0 : ℝ) 1 | |u2N x - L2N| > κ} +
        50 * (N : ℝ) * η := by
  intro uN u2N LN L2N
  have h2N : 1 ≤ 2 * N := by omega
  have hS : ∀ (M : ℕ) (hM : 1 ≤ M) (t : ℝ),
      ∃ S : Finset ℝ, S.card ≤ 4 * M ∧
        (∀ x ∈ S, x ∈ Set.Ioo (0 : ℝ) 1) ∧
        ((∀ x : ℝ, Real.log ‖almostMathieuCocycle α coupling x E M‖ / (M : ℝ) = t) ∨
          ∀ x ∈ Set.Ioo (0 : ℝ) 1,
            Real.log ‖almostMathieuCocycle α coupling x E M‖ / (M : ℝ) = t → x ∈ S) := by
    intro M hM t
    rcases card_level_set_le α coupling E hM t with hall | ⟨S, hScard, hSmem⟩
    · exact ⟨∅, by simp, by simp, Or.inl hall⟩
    · refine ⟨S.filter (fun x => 0 < x ∧ x < 1),
        (Finset.card_filter_le _ _).trans hScard,
        fun x hx => (Finset.mem_filter.mp hx).2,
        Or.inr fun x hx hxt => Finset.mem_filter.mpr ⟨hSmem x hx hxt, hx⟩⟩
  obtain ⟨S1, hS1c, hS1o, hS1⟩ := hS N hN (LN + κ)
  obtain ⟨S2, hS2c, hS2o, hS2⟩ := hS N hN (LN - κ)
  obtain ⟨S3, hS3c, hS3o, hS3⟩ := hS (2 * N) h2N (L2N + κ)
  obtain ⟨S4, hS4c, hS4o, hS4⟩ := hS (2 * N) h2N (L2N - κ)
  let P0 : Finset ℝ := {0, 1} ∪ S1 ∪ S2 ∪ S3 ∪ S4
  have hP0_card : P0.card ≤ 24 * N + 2 := by
    dsimp only [P0]
    have h1 := Finset.card_union_le ({0, 1} ∪ S1 ∪ S2 ∪ S3) S4
    have h2 := Finset.card_union_le ({0, 1} ∪ S1 ∪ S2) S3
    have h3 := Finset.card_union_le ({0, 1} ∪ S1) S2
    have h4 := Finset.card_union_le ({0, 1} : Finset ℝ) S1
    have h01 : ({0, 1} : Finset ℝ).card ≤ 2 := Finset.card_le_two
    omega
  let pts : List ℝ := P0.sort (· ≤ ·)
  have hpts_len : pts.length = P0.card := Finset.length_sort _
  have hpts_le : pts.Pairwise (· ≤ ·) := P0.pairwise_sort (· ≤ ·)
  have hpts_nodup : pts.Nodup := P0.sort_nodup (· ≤ ·)
  have h0_mem : (0 : ℝ) ∈ P0 := by simp [P0]
  have h1_mem : (1 : ℝ) ∈ P0 := by simp [P0]
  have hP0_sub : ∀ x ∈ P0, x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    simp only [P0, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (((h01 | h) | h) | h) | h
    · rcases h01 with rfl | rfl
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
    · exact Set.Ioo_subset_Icc_self (hS1o x h)
    · exact Set.Ioo_subset_Icc_self (hS2o x h)
    · exact Set.Ioo_subset_Icc_self (hS3o x h)
    · exact Set.Ioo_subset_Icc_self (hS4o x h)
  have h2_le_len : 2 ≤ pts.length := by
    rw [hpts_len]
    have hsub : ({0, 1} : Finset ℝ) ⊆ P0 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard01 : ({0, 1} : Finset ℝ).card = 2 := by simp
    exact hcard01 ▸ Finset.card_le_card hsub
  let m : ℕ := pts.length - 1
  have hm_pos : 1 ≤ m := by omega
  have hm_le : m ≤ 24 * N + 1 := by omega
  have hpt_mem : ∀ (i : ℕ) (hi : i < pts.length), pts[i] ∈ P0 := fun i hi =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
  have hpt_strict : ∀ (i j : ℕ) (hi : i < pts.length) (hj : j < pts.length),
      i < j → pts[i] < pts[j] := fun i j hi hj hij => by
    have hle := List.pairwise_iff_getElem.mp hpts_le i j hi hj hij
    have hne : pts[i] ≠ pts[j] := fun heq => by
      have := (List.nodup_iff_injective_getElem.mp hpts_nodup) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
      have hij' : i = j := congrArg Fin.val this
      omega
    exact lt_of_le_of_ne hle hne
  have hpt_zero : pts[0]'(by omega) = 0 := by
    apply le_antisymm
    · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr h0_mem)
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact hkeq.le
      · exact (hpt_strict 0 k (by omega) hk hkpos).le.trans hkeq.le
    · exact (hP0_sub _ (hpt_mem 0 (by omega))).1
  have hpt_last : pts[m]'(by omega) = 1 := by
    apply le_antisymm
    · exact (hP0_sub _ (hpt_mem m (by omega))).2
    · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr h1_mem)
      have hkm : k ≤ m := by dsimp only [m, pts] at *; omega
      rcases hkm.lt_or_eq with hklt | rfl
      · exact hkeq.ge.trans (hpt_strict k m hk (by omega) hklt).le
      · exact hkeq.ge
  have hno_pt : ∀ (i : ℕ) (hi : i < m) (x : ℝ),
      pts[i]'(by omega) < x → x < pts[i + 1]'(by omega) → x ∉ P0 := by
    intro i hi x hlo hhi hxP0
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hxP0)
    have h1 : i < k := by
      by_contra h; push Not at h
      rcases h.lt_or_eq with hlt | rfl
      · exact not_lt_of_gt hlo (hpt_strict k i hk (by omega) hlt)
      · exact lt_irrefl _ hlo
    have h2 : k < i + 1 := by
      by_contra h; push Not at h
      rcases h.lt_or_eq with hlt | rfl
      · exact not_lt_of_gt hhi (hpt_strict (i + 1) k (by omega) hk hlt)
      · exact lt_irrefl _ hhi
    omega
  have huN_cont : Continuous uN :=
    (continuous_log_norm_almostMathieuCocycle α coupling E N).div_const _
  have hu2N_cont : Continuous u2N :=
    (continuous_log_norm_almostMathieuCocycle α coupling E (2 * N)).div_const _
  have hgood_or_bad : ∀ (i : ℕ) (hi : i < m),
      (∀ x ∈ Set.Ioo (pts[i]'(by omega)) (pts[i + 1]'(by omega)),
        |uN x - LN| ≤ κ ∧ |u2N x - L2N| ≤ κ) ∨
      (∀ x ∈ Set.Ioo (pts[i]'(by omega)) (pts[i + 1]'(by omega)),
        |uN x - LN| > κ ∨ |u2N x - L2N| > κ) := by
    intro i hi
    let a := pts[i]'(by omega)
    let b := pts[i + 1]'(by omega)
    have hno_cross : ∀ (f : ℝ → ℝ) (hf : Continuous f) (t : ℝ),
        ((∀ x : ℝ, f x = t) ∨ (∀ x ∈ Set.Ioo a b, f x ≠ t)) →
        (∀ x ∈ Set.Ioo a b, f x ≤ t) ∨ (∀ x ∈ Set.Ioo a b, t < f x) := by
      intro f hf t hne
      rcases hne with hall | hne
      · left; intro x _; exact (hall x).le
      · by_cases hex : ∃ x₀ ∈ Set.Ioo a b, t < f x₀
        · right
          obtain ⟨x₀, hx₀, hfx₀⟩ := hex
          intro x hx
          by_contra hle; push Not at hle
          have hlt : f x < t := lt_of_le_of_ne hle (hne x hx)
          rcases le_total x x₀ with hxx₀ | hx₀x
          · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hxx₀ hf.continuousOn ⟨hlt.le, hfx₀.le⟩
            exact hne c ⟨lt_of_lt_of_le hx.1 hc.1, lt_of_le_of_lt hc.2 hx₀.2⟩ hfc
          · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hx₀x hf.continuousOn ⟨hlt.le, hfx₀.le⟩
            exact hne c ⟨lt_of_lt_of_le hx₀.1 hc.1, lt_of_le_of_lt hc.2 hx.2⟩ hfc
        · left; push Not at hex; exact hex
    have hno_cross_neg : ∀ (f : ℝ → ℝ) (hf : Continuous f) (t : ℝ),
        ((∀ x : ℝ, f x = t) ∨ (∀ x ∈ Set.Ioo a b, f x ≠ t)) →
        (∀ x ∈ Set.Ioo a b, t ≤ f x) ∨ (∀ x ∈ Set.Ioo a b, f x < t) := by
      intro f hf t hne
      rcases hno_cross (fun x => -f x) hf.neg (-t) (by
        rcases hne with hall | hne
        · exact Or.inl fun x => by simp [hall x]
        · exact Or.inr fun x hx h => hne x hx (neg_inj.mp h)) with h | h
      · left; intro x hx; linarith [h x hx]
      · right; intro x hx; linarith [h x hx]
    have hIoo_sub : Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx =>
      ⟨(hP0_sub _ (hpt_mem i (by omega))).1.trans_lt hx.1,
       hx.2.trans_le (hP0_sub _ (hpt_mem (i + 1) (by omega))).2⟩
    have h1 := hno_cross uN huN_cont (LN + κ) (by
      rcases hS1 with hall | hmem
      · exact Or.inl hall
      · exact Or.inr fun x hx hEq =>
          hno_pt i hi x hx.1 hx.2 (by have := hmem x (hIoo_sub hx) hEq; simp [P0, this]))
    have h2 := hno_cross_neg uN huN_cont (LN - κ) (by
      rcases hS2 with hall | hmem
      · exact Or.inl hall
      · exact Or.inr fun x hx hEq =>
          hno_pt i hi x hx.1 hx.2 (by have := hmem x (hIoo_sub hx) hEq; simp [P0, this]))
    have h3 := hno_cross u2N hu2N_cont (L2N + κ) (by
      rcases hS3 with hall | hmem
      · exact Or.inl hall
      · exact Or.inr fun x hx hEq =>
          hno_pt i hi x hx.1 hx.2 (by have := hmem x (hIoo_sub hx) hEq; simp [P0, this]))
    have h4 := hno_cross_neg u2N hu2N_cont (L2N - κ) (by
      rcases hS4 with hall | hmem
      · exact Or.inl hall
      · exact Or.inr fun x hx hEq =>
          hno_pt i hi x hx.1 hx.2 (by have := hmem x (hIoo_sub hx) hEq; simp [P0, this]))
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · rcases h3 with h3 | h3
        · rcases h4 with h4 | h4
          · left; intro x hx
            exact ⟨abs_sub_le_iff.mpr ⟨by linarith [h1 x hx], by linarith [h2 x hx]⟩,
                   abs_sub_le_iff.mpr ⟨by linarith [h3 x hx], by linarith [h4 x hx]⟩⟩
          · right; intro x hx; right; exact lt_abs.mpr (Or.inr (by linarith [h4 x hx]))
        · right; intro x hx; right; exact lt_abs.mpr (Or.inl (by linarith [h3 x hx]))
      · right; intro x hx; left; exact lt_abs.mpr (Or.inr (by linarith [h2 x hx]))
    · right; intro x hx; left; exact lt_abs.mpr (Or.inl (by linarith [h1 x hx]))
  let isGood : Fin m → Prop := fun i =>
    ∀ x ∈ Set.Ioo (pts[i.1]'(by omega)) (pts[i.1 + 1]'(by omega)),
      |uN x - LN| ≤ κ ∧ |u2N x - L2N| ≤ κ
  let G : Set ℝ := ⋃ (i : Fin m) (_ : isGood i),
    Set.Ioo (pts[i.1]'(by omega) + η) (pts[i.1 + 1]'(by omega) - η)
  have hG_meas : MeasurableSet G :=
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Ioo
  have hG_sub : G ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    simp only [G, Set.mem_iUnion] at hx
    obtain ⟨i, _, hlo, hhi⟩ := hx
    exact ⟨by linarith [(hP0_sub _ (hpt_mem i.1 (by omega))).1],
           by linarith [(hP0_sub _ (hpt_mem (i.1 + 1) (by omega))).2]⟩
  have hG_good : ∀ x ∈ G, ∀ y : ℝ, (∃ k : ℤ, |y - x - k| < η) →
      |uN y - LN| ≤ κ ∧ |u2N y - L2N| ≤ κ := by
    intro x hx y ⟨k, hk⟩
    simp only [G, Set.mem_iUnion] at hx
    obtain ⟨i, hgi, hlo, hhi⟩ := hx
    have hshift : y - k ∈ Set.Ioo (pts[i.1]'(by omega)) (pts[i.1 + 1]'(by omega)) := by
      have habs := abs_lt.mp hk
      exact ⟨by linarith, by linarith⟩
    have hperN : uN y = uN (y - k) := by
      dsimp only [uN]
      have h := almostMathieuCocycle_phase_add_int α coupling (y - k) E k N
      rw [sub_add_cancel] at h
      rw [h]
    have hper2N : u2N y = u2N (y - k) := by
      dsimp only [u2N]
      have h := almostMathieuCocycle_phase_add_int α coupling (y - k) E k (2 * N)
      rw [sub_add_cancel] at h
      rw [h]
    rw [hperN, hper2N]
    exact hgi (y - k) hshift
  let ΩN : Set ℝ := {x ∈ Set.Icc (0 : ℝ) 1 | |uN x - LN| > κ}
  let Ω2N : Set ℝ := {x ∈ Set.Icc (0 : ℝ) 1 | |u2N x - L2N| > κ}
  have hcover : Set.Icc (0 : ℝ) 1 \ G ⊆
      (↑P0 : Set ℝ) ∪ ΩN ∪ Ω2N ∪
        ⋃ i : Fin m, (Set.Ioc (pts[i.1]'(by omega)) (pts[i.1]'(by omega) + η) ∪
          Set.Ico (pts[i.1 + 1]'(by omega) - η) (pts[i.1 + 1]'(by omega))) := by
    intro x ⟨hxIcc, hxnotG⟩
    by_cases hxP0 : x ∈ P0
    · exact Or.inl (Or.inl (Or.inl hxP0))
    · have hx0 : 0 < x := lt_of_le_of_ne hxIcc.1 (fun h => hxP0 (h ▸ h0_mem))
      have hx1 : x < 1 := lt_of_le_of_ne hxIcc.2 (fun h => hxP0 (h ▸ h1_mem))
      have hex_i : ∃ i : Fin m, pts[i.1]'(by omega) < x ∧ x < pts[i.1 + 1]'(by omega) := by
        have hex_gt : ∃ k : ℕ, ∃ hk : k < pts.length, x < pts[k] :=
          ⟨m, by omega, hpt_last.symm ▸ hx1⟩
        let k := Nat.find hex_gt
        have hk_spec : ∃ hk : k < pts.length, x < pts[k] := Nat.find_spec hex_gt
        obtain ⟨hk_lt, hxk⟩ := hk_spec
        have hk_pos : 0 < k := by
          by_contra h0; push Not at h0
          have hk0 : k = 0 := by omega
          simp only [hk0, hpt_zero] at hxk
          linarith
        refine ⟨⟨k - 1, by omega⟩, ?_, ?_⟩
        · have hprev_not : ¬ (∃ h : k - 1 < pts.length, x < pts[k - 1]) :=
            Nat.find_min hex_gt (by omega)
          push Not at hprev_not
          have hle : pts[k - 1]'(by omega) ≤ x := hprev_not (by omega)
          exact lt_of_le_of_ne hle (fun heq => hxP0 (heq ▸ hpt_mem (k - 1) (by omega)))
        · simpa [show k - 1 + 1 = k by omega] using hxk
      obtain ⟨i, hlo, hhi⟩ := hex_i
      rcases hgood_or_bad i.1 i.2 with hgood | hbad
      · right
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        by_contra hnot
        simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ico, not_or, not_and, not_le] at hnot
        have hx1' : pts[i.1]'(by omega) + η < x := hnot.1 hlo
        have hx2' : x < pts[i.1 + 1]'(by omega) - η := by
          by_contra hge; push Not at hge
          exact (hnot.2 hge) hhi
        exact hxnotG (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hgood, hx1', hx2'⟩⟩)
      · rcases hbad x ⟨hlo, hhi⟩ with hb1 | hb2
        · exact Or.inl (Or.inl (Or.inr ⟨hxIcc, hb1⟩))
        · exact Or.inl (Or.inr ⟨hxIcc, hb2⟩)
  have hfin_Icc : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by simp
  have hfin_ΩN : volume ΩN ≠ ⊤ := ne_top_of_le_ne_top hfin_Icc (measure_mono fun _ h => h.1)
  have hfin_Ω2N : volume Ω2N ≠ ⊤ := ne_top_of_le_ne_top hfin_Icc (measure_mono fun _ h => h.1)
  let B : Set ℝ := ⋃ i : Fin m,
    (Set.Ioc (pts[i.1]'(by omega)) (pts[i.1]'(by omega) + η) ∪
      Set.Ico (pts[i.1 + 1]'(by omega) - η) (pts[i.1 + 1]'(by omega)))
  have hvol_B : volume B ≤ ENNReal.ofReal (2 * (m : ℝ) * η) := by
    calc volume B
        ≤ ∑ i : Fin m, volume (Set.Ioc (pts[i.1]'(by omega)) (pts[i.1]'(by omega) + η) ∪
            Set.Ico (pts[i.1 + 1]'(by omega) - η) (pts[i.1 + 1]'(by omega))) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : Fin m, (ENNReal.ofReal η + ENNReal.ofReal η) := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (measure_union_le _ _).trans ?_
          rw [Real.volume_Ioc, Real.volume_Ico]
          simp [sub_sub_cancel]
      _ = ENNReal.ofReal (2 * (m : ℝ) * η) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← ENNReal.ofReal_add hη.le hη.le, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; ring
  have hvol_P0 : volume (↑P0 : Set ℝ) = 0 := P0.finite_toSet.measure_zero volume
  have hvol_le : volume (Set.Icc (0 : ℝ) 1 \ G) ≤
      volume ΩN + volume Ω2N + ENNReal.ofReal (2 * (m : ℝ) * η) := by
    calc volume (Set.Icc (0 : ℝ) 1 \ G)
        ≤ volume ((↑P0 : Set ℝ) ∪ ΩN ∪ Ω2N ∪ B) := measure_mono hcover
      _ ≤ volume ((↑P0 : Set ℝ) ∪ ΩN ∪ Ω2N) + volume B := measure_union_le _ _
      _ ≤ volume ((↑P0 : Set ℝ) ∪ ΩN) + volume Ω2N + volume B := by
          gcongr; exact measure_union_le _ _
      _ ≤ volume (↑P0 : Set ℝ) + volume ΩN + volume Ω2N + volume B := by
          gcongr; exact measure_union_le _ _
      _ = volume ΩN + volume Ω2N + volume B := by rw [hvol_P0, zero_add]
      _ ≤ volume ΩN + volume Ω2N + ENNReal.ofReal (2 * (m : ℝ) * η) := by gcongr
  have hreal_le : volume.real (Set.Icc (0 : ℝ) 1 \ G) ≤
      volume.real ΩN + volume.real Ω2N + 2 * (m : ℝ) * η := by
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨hfin_ΩN, hfin_Ω2N⟩, ENNReal.ofReal_ne_top⟩) hvol_le
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin_ΩN, hfin_Ω2N⟩) ENNReal.ofReal_ne_top,
      ENNReal.toReal_add hfin_ΩN hfin_Ω2N, ENNReal.toReal_ofReal (by positivity)] at h1
    exact h1
  have hm_real : 2 * (m : ℝ) * η ≤ 50 * (N : ℝ) * η := by
    have hmN : (m : ℝ) ≤ 25 * (N : ℝ) := by
      have : m ≤ 25 * N := by omega
      exact_mod_cast this
    nlinarith
  exact ⟨G, hG_meas, hG_sub, hG_good, by linarith⟩

end PolynomialFourier

/-! ## Section 2: Dirichlet Approximation and Fejér-Kernel Large Deviation Theorem -/

section LargeDeviations

/-- Distance to the nearest integer `‖t‖_{ℝ/ℤ} = |t - round t| ∈ [0, 1/2]`. -/
noncomputable def distInt (t : ℝ) : ℝ := |t - (round t : ℝ)|

theorem distInt_nonneg (t : ℝ) : 0 ≤ distInt t := abs_nonneg _

theorem distInt_le_half (t : ℝ) : distInt t ≤ 1 / 2 := abs_sub_round t

theorem distInt_le_abs_sub_int (t : ℝ) (k : ℤ) : distInt t ≤ |t - (k : ℝ)| := by
  unfold distInt
  by_contra hlt
  push Not at hlt
  have hhalf : |t - (round t : ℝ)| ≤ 1 / 2 := abs_sub_round t
  have hdiff : |(k : ℝ) - (round t : ℝ)| < 1 := by
    have htri : |(k : ℝ) - (round t : ℝ)| ≤ |(k : ℝ) - t| + |t - (round t : ℝ)| :=
      abs_sub_le _ _ _
    rw [abs_sub_comm (k : ℝ) t] at htri
    linarith
  have ⟨hlo, hhi⟩ := abs_lt.mp hdiff
  have hloZ : (-1 : ℤ) < k - round t := by
    exact_mod_cast (by push_cast; linarith : ((-1 : ℤ) : ℝ) < ((k - round t : ℤ) : ℝ))
  have hhiZ : k - round t < (1 : ℤ) := by
    exact_mod_cast (by push_cast; linarith : ((k - round t : ℤ) : ℝ) < ((1 : ℤ) : ℝ))
  have heq : k = round t := by omega
  rw [heq] at hlt
  exact lt_irrefl _ hlt

theorem distInt_add_int (t : ℝ) (k : ℤ) : distInt (t + k) = distInt t := by
  unfold distInt
  rw [round_add_intCast, Int.cast_add]
  ring_nf

theorem distInt_neg (t : ℝ) : distInt (-t) = distInt t := by
  apply le_antisymm
  · calc distInt (-t) ≤ |-t - (-(round t) : ℤ)| := distInt_le_abs_sub_int (-t) (-(round t))
      _ = |-(t - (round t : ℝ))| := by push_cast; ring_nf
      _ = distInt t := by rw [abs_neg]; rfl
  · calc distInt t ≤ |t - (-(round (-t)) : ℤ)| := distInt_le_abs_sub_int t (-(round (-t)))
      _ = |-((-t) - (round (-t) : ℝ))| := by push_cast; ring_nf
      _ = distInt (-t) := by rw [abs_neg]; rfl

theorem distInt_add_le (s t : ℝ) : distInt (s + t) ≤ distInt s + distInt t := by
  calc distInt (s + t) ≤ |(s + t) - ((round s + round t : ℤ) : ℝ)| :=
        distInt_le_abs_sub_int (s + t) (round s + round t)
    _ = |(s - (round s : ℝ)) + (t - (round t : ℝ))| := by push_cast; ring_nf
    _ ≤ |s - (round s : ℝ)| + |t - (round t : ℝ)| := abs_add_le _ _

theorem distInt_sub_ge (s t : ℝ) : distInt s - distInt t ≤ distInt (s - t) := by
  have h := distInt_add_le (s - t) t
  rw [sub_add_cancel] at h
  linarith

/-- Lower bound `4 ‖t‖_{ℝ/ℤ} ≤ ‖e^{2π i t} - 1‖` (from Jordan's inequality). -/
theorem four_mul_distInt_le_norm_e2pi_sub_one (t : ℝ) :
    4 * distInt t ≤ ‖e2pi t - 1‖ := by
  set u : ℝ := t - (round t : ℝ)
  have hu_abs : |u| = distInt t := rfl
  have hu_le : |u| ≤ 1 / 2 := abs_sub_round t
  have he_eq : e2pi t = e2pi u := by
    have ht : t = u + (round t : ℝ) := by dsimp only [u]; ring
    rw [ht, e2pi_add]
    have h1 : e2pi ((round t : ℤ) : ℝ) = 1 := by
      unfold e2pi
      rw [show (2 : ℂ) * Real.pi * (((round t : ℤ) : ℝ) : ℂ) * I =
        ((round t : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (round t)
    rw [h1, mul_one]
  rw [he_eq]
  have hnorm_eq : ‖e2pi u - 1‖ = 2 * |Real.sin (Real.pi * u)| := by
    have hfac : e2pi u - 1 = e2pi (u / 2) * (e2pi (u / 2) - e2pi (-(u / 2))) := by
      rw [mul_sub, ← e2pi_add, ← e2pi_add, add_neg_cancel, e2pi_zero]
      congr 2; ring
    have hsin : e2pi (u / 2) - e2pi (-(u / 2)) = 2 * I * Complex.sin ((Real.pi * u : ℝ) : ℂ) := by
      rw [Complex.sin]
      unfold e2pi
      have ha : ((Real.pi * u : ℝ) : ℂ) * I = 2 * Real.pi * ((u / 2 : ℝ) : ℂ) * I := by
        push_cast; ring
      have hb : -((Real.pi * u : ℝ) : ℂ) * I = 2 * Real.pi * ((-(u / 2) : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [ha, hb]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hfac, norm_mul, norm_e2pi, one_mul, hsin, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_I, mul_one, ← Complex.ofReal_sin,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, ← hu_abs]
  have hjordan : 2 * |u| ≤ |Real.sin (Real.pi * u)| := by
    have h1 : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
      rcases le_total 0 u with hu | hu
      · rw [abs_of_nonneg hu, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
          (by nlinarith [Real.pi_pos, (abs_le.mp hu_le).2]))]
      · have hpiu : Real.pi * |u| = -(Real.pi * u) := by rw [abs_of_nonpos hu]; ring
        have hsin_nn : 0 ≤ Real.sin (Real.pi * |u|) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
            (by nlinarith [Real.pi_pos, hu_le])
        rw [show Real.sin (Real.pi * u) = -Real.sin (Real.pi * |u|) by
          rw [hpiu, Real.sin_neg, neg_neg], abs_neg, abs_of_nonneg hsin_nn]
    rw [h1]
    have hmul := Real.mul_le_sin (x := Real.pi * |u|) (by positivity)
      (by nlinarith [Real.pi_pos])
    have hsimp : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by field_simp [Real.pi_ne_zero]
    linarith
  linarith

/-- **Dirichlet's Approximation Theorem (coprime form).** For every `ω : ℝ` and `Q ≥ 1`, there
exist `a : ℤ` and `q : ℕ` with `1 ≤ q ≤ Q`, `Int.gcd a q = 1`, and `|ω - a / q| < 1 / (q * Q)`. -/
public theorem exists_coprime_rat_approx (ω : ℝ) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ Q ∧ Int.gcd a q = 1 ∧
      |ω - (a : ℝ) / q| < 1 / ((q : ℝ) * Q) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  let bin : Fin (Q + 1) → Fin Q := fun k =>
    ⟨⌊Int.fract ((k.1 : ℝ) * ω) * (Q : ℝ)⌋.toNat, by
      have hnn : 0 ≤ Int.fract ((k.1 : ℝ) * ω) * (Q : ℝ) :=
        mul_nonneg (Int.fract_nonneg _) hQ_pos.le
      have hlt : Int.fract ((k.1 : ℝ) * ω) * (Q : ℝ) < (Q : ℝ) := by
        have := Int.fract_lt_one ((k.1 : ℝ) * ω); nlinarith
      have hfl : ⌊Int.fract ((k.1 : ℝ) * ω) * (Q : ℝ)⌋ < (Q : ℤ) :=
        Int.floor_lt.mpr (by exact_mod_cast hlt)
      have hfl_nn : 0 ≤ ⌊Int.fract ((k.1 : ℝ) * ω) * (Q : ℝ)⌋ := Int.floor_nonneg.mpr hnn
      omega⟩
  have hcard : Fintype.card (Fin Q) < Fintype.card (Fin (Q + 1)) := by simp
  obtain ⟨k₁, k₂, hne, hbin⟩ := Fintype.exists_ne_map_eq_of_card_lt bin hcard
  have hex_raw : ∃ (a₀ : ℤ) (q₀ : ℕ), 1 ≤ q₀ ∧ q₀ ≤ Q ∧
      |(q₀ : ℝ) * ω - (a₀ : ℝ)| < 1 / (Q : ℝ) := by
    have hpair : ∀ i j : Fin (Q + 1), i.1 < j.1 → bin i = bin j →
        ∃ (a₀ : ℤ) (q₀ : ℕ), 1 ≤ q₀ ∧ q₀ ≤ Q ∧ |(q₀ : ℝ) * ω - (a₀ : ℝ)| < 1 / (Q : ℝ) := by
      intro i j hij hbij
      refine ⟨⌊(j.1 : ℝ) * ω⌋ - ⌊(i.1 : ℝ) * ω⌋, j.1 - i.1, by omega, by omega, ?_⟩
      have heq_fl : ⌊Int.fract ((i.1 : ℝ) * ω) * (Q : ℝ)⌋ =
          ⌊Int.fract ((j.1 : ℝ) * ω) * (Q : ℝ)⌋ := by
        have hval := congrArg Fin.val hbij
        dsimp only [bin] at hval
        have hi_nn : 0 ≤ ⌊Int.fract ((i.1 : ℝ) * ω) * (Q : ℝ)⌋ :=
          Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg _) hQ_pos.le)
        have hj_nn : 0 ≤ ⌊Int.fract ((j.1 : ℝ) * ω) * (Q : ℝ)⌋ :=
          Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg _) hQ_pos.le)
        omega
      have hfi_lo := Int.floor_le (Int.fract ((i.1 : ℝ) * ω) * (Q : ℝ))
      have hfi_hi := Int.lt_floor_add_one (Int.fract ((i.1 : ℝ) * ω) * (Q : ℝ))
      have hfj_lo := Int.floor_le (Int.fract ((j.1 : ℝ) * ω) * (Q : ℝ))
      have hfj_hi := Int.lt_floor_add_one (Int.fract ((j.1 : ℝ) * ω) * (Q : ℝ))
      rw [heq_fl] at hfi_lo hfi_hi
      have hdiff_lt : |Int.fract ((j.1 : ℝ) * ω) - Int.fract ((i.1 : ℝ) * ω)| < 1 / (Q : ℝ) := by
        rw [abs_lt]
        have h1 : Int.fract ((j.1 : ℝ) * ω) * (Q : ℝ) - Int.fract ((i.1 : ℝ) * ω) * (Q : ℝ) < 1 :=
          by linarith
        have h2 : -(1 : ℝ) < Int.fract ((j.1 : ℝ) * ω) * (Q : ℝ) -
            Int.fract ((i.1 : ℝ) * ω) * (Q : ℝ) := by linarith
        constructor
        · rw [← neg_div, div_lt_iff₀ hQ_pos]; linarith
        · rw [lt_div_iff₀ hQ_pos]; linarith
      have hrew : (((j.1 - i.1 : ℕ) : ℝ) * ω - ((⌊(j.1 : ℝ) * ω⌋ - ⌊(i.1 : ℝ) * ω⌋ : ℤ) : ℝ)) =
          Int.fract ((j.1 : ℝ) * ω) - Int.fract ((i.1 : ℝ) * ω) := by
        rw [Nat.cast_sub hij.le, Int.cast_sub, Int.fract, Int.fract]; ring
      rwa [hrew]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hpair k₁ k₂ hlt hbin
    · exact hpair k₂ k₁ hgt hbin.symm
  obtain ⟨a₀, q₀, hq₀_pos, hq₀_le, happ⟩ := hex_raw
  let g : ℕ := Int.gcd a₀ q₀
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hg_dvd_a : (g : ℤ) ∣ a₀ := Int.gcd_dvd_left a₀ q₀
  have hg_dvd_q : g ∣ q₀ := by
    have h : (g : ℤ) ∣ (q₀ : ℤ) := Int.gcd_dvd_right a₀ q₀
    exact Int.natCast_dvd_natCast.mp h
  let a : ℤ := a₀ / (g : ℤ)
  let q : ℕ := q₀ / g
  have hq_mul : q * g = q₀ := Nat.div_mul_cancel hg_dvd_q
  have ha_mul : a * (g : ℤ) = a₀ := Int.ediv_mul_cancel hg_dvd_a
  have hq_pos : 1 ≤ q := by
    by_contra h0; push Not at h0
    have hq0 : q = 0 := Nat.lt_one_iff.mp h0
    rw [hq0, zero_mul] at hq_mul; omega
  have hq_le : q ≤ Q := (Nat.div_le_self q₀ g).trans hq₀_le
  have hcop : Int.gcd a q = 1 := by
    have h1 : (a.natAbs * g).gcd (q * g) = a.natAbs.gcd q * g :=
      Nat.gcd_mul_right a.natAbs g q
    have ha_abs : a.natAbs * g = a₀.natAbs := by
      have := congrArg Int.natAbs ha_mul
      simpa [Int.natAbs_mul] using this
    rw [ha_abs, hq_mul] at h1
    have h2 : g = Int.gcd a q * g := h1
    exact (Nat.eq_of_mul_eq_mul_right hg_pos (by omega)).symm
  refine ⟨a, q, hq_pos, hq_le, hcop, ?_⟩
  have hq0_posR : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (by omega : 0 < q₀)
  have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hg_posR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  have hfrac_eq : (a : ℝ) / (q : ℝ) = (a₀ : ℝ) / (q₀ : ℝ) := by
    have hqR : (q : ℝ) * (g : ℝ) = (q₀ : ℝ) := by exact_mod_cast hq_mul
    have haR : (a : ℝ) * (g : ℝ) = (a₀ : ℝ) := by exact_mod_cast ha_mul
    rw [← haR, ← hqR]
    field_simp [hq_posR.ne', hg_posR.ne']
  rw [hfrac_eq]
  have hdiv : |ω - (a₀ : ℝ) / (q₀ : ℝ)| = |(q₀ : ℝ) * ω - (a₀ : ℝ)| / (q₀ : ℝ) := by
    rw [show ω - (a₀ : ℝ) / (q₀ : ℝ) = ((q₀ : ℝ) * ω - (a₀ : ℝ)) / (q₀ : ℝ) by
      field_simp [hq0_posR.ne'], abs_div, abs_of_pos hq0_posR]
  rw [hdiv]
  calc |(q₀ : ℝ) * ω - (a₀ : ℝ)| / (q₀ : ℝ)
      < (1 / (Q : ℝ)) / (q₀ : ℝ) := div_lt_div_of_pos_right happ hq0_posR
    _ = 1 / ((q₀ : ℝ) * (Q : ℝ)) := by ring
    _ ≤ 1 / ((q : ℝ) * (Q : ℝ)) := by gcongr; exact_mod_cast Nat.div_le_self q₀ g

/-- Fejér kernel `F_R(t) = (1/R²) ‖∑_{j=0}^{R-1} e^{2π i j t}‖² ∈ [0, 1]`. -/
noncomputable def fejerKernel (R : ℕ) (t : ℝ) : ℝ :=
  (‖∑ j ∈ Finset.range R, e2pi ((j : ℝ) * t)‖ / (R : ℝ)) ^ 2

theorem fejerKernel_nonneg (R : ℕ) (t : ℝ) : 0 ≤ fejerKernel R t := sq_nonneg _

theorem fejerKernel_le_one {R : ℕ} (hR : 1 ≤ R) (t : ℝ) : fejerKernel R t ≤ 1 := by
  unfold fejerKernel
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hsum : ‖∑ j ∈ Finset.range R, e2pi ((j : ℝ) * t)‖ ≤ (R : ℝ) := by
    calc ‖∑ j ∈ Finset.range R, e2pi ((j : ℝ) * t)‖
        ≤ ∑ j ∈ Finset.range R, ‖e2pi ((j : ℝ) * t)‖ := norm_sum_le _ _
      _ = (R : ℝ) := by simp [norm_e2pi]
  have hdiv : ‖∑ j ∈ Finset.range R, e2pi ((j : ℝ) * t)‖ / (R : ℝ) ≤ 1 :=
    (div_le_one hR_pos).mpr hsum
  nlinarith [div_nonneg (norm_nonneg (∑ j ∈ Finset.range R, e2pi ((j : ℝ) * t))) hR_pos.le]

theorem fejerKernel_le_inv_distInt_sq {R : ℕ} (hR : 1 ≤ R) {t : ℝ} (ht : 0 < distInt t) :
    fejerKernel R t ≤ 1 / (4 * (R : ℝ) ^ 2 * distInt t ^ 2) := by
  unfold fejerKernel
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hne : e2pi t ≠ 1 := by
    intro h1
    have h4 := four_mul_distInt_le_norm_e2pi_sub_one t
    rw [h1, sub_self, norm_zero] at h4
    linarith
  have hgeom : (∑ j ∈ Finset.range R, e2pi ((j : ℝ) * t)) = (e2pi t ^ R - 1) / (e2pi t - 1) := by
    have : (fun j : ℕ => e2pi ((j : ℝ) * t)) = fun j : ℕ => e2pi t ^ j := funext fun j =>
      e2pi_nat_mul j t
    rw [this, geom_sum_eq hne]
  have hnorm_sum : ‖∑ j ∈ Finset.range R, e2pi ((j : ℝ) * t)‖ ≤ 1 / (2 * distInt t) := by
    rw [hgeom, norm_div]
    have hnum : ‖e2pi t ^ R - 1‖ ≤ 2 := by
      calc ‖e2pi t ^ R - 1‖ ≤ ‖e2pi t ^ R‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, norm_e2pi, one_pow, norm_one]; norm_num
    have hden := four_mul_distInt_le_norm_e2pi_sub_one t
    have hden_pos : 0 < 4 * distInt t := by positivity
    calc ‖e2pi t ^ R - 1‖ / ‖e2pi t - 1‖
        ≤ 2 / (4 * distInt t) := div_le_div₀ (by norm_num) hnum hden_pos hden
      _ = 1 / (2 * distInt t) := by ring
  have hdiv : ‖∑ j ∈ Finset.range R, e2pi ((j : ℝ) * t)‖ / (R : ℝ) ≤
      1 / (2 * (R : ℝ) * distInt t) := by
    calc ‖∑ j ∈ Finset.range R, e2pi ((j : ℝ) * t)‖ / (R : ℝ)
        ≤ (1 / (2 * distInt t)) / (R : ℝ) := div_le_div_of_nonneg_right hnorm_sum hR_pos.le
      _ = 1 / (2 * (R : ℝ) * distInt t) := by ring
  calc (‖∑ j ∈ Finset.range R, e2pi ((j : ℝ) * t)‖ / (R : ℝ)) ^ 2
      ≤ (1 / (2 * (R : ℝ) * distInt t)) ^ 2 := pow_le_pow_left₀ (by positivity) hdiv 2
    _ = 1 / (4 * (R : ℝ) ^ 2 * distInt t ^ 2) := by ring

theorem fejer_double_sum_e2pi {R : ℕ} (hR : 1 ≤ R) (t : ℝ) :
    (((R : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ *
      ∑ j₁ ∈ Finset.range R, ∑ j₂ ∈ Finset.range R, e2pi (((j₁ : ℝ) - (j₂ : ℝ)) * t) =
      (fejerKernel R t : ℂ) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hprod : ∑ j₁ ∈ Finset.range R, ∑ j₂ ∈ Finset.range R, e2pi (((j₁ : ℝ) - (j₂ : ℝ)) * t) =
      (∑ j₁ ∈ Finset.range R, e2pi ((j₁ : ℝ) * t)) *
        starRingEnd ℂ (∑ j₂ ∈ Finset.range R, e2pi ((j₂ : ℝ) * t)) := by
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
    rw [conj_e2pi, ← e2pi_add]; congr 1; ring
  rw [hprod, Complex.mul_conj']
  unfold fejerKernel
  rw [div_pow, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_pow, div_eq_inv_mul]

/-- Cocycle shift bound: `|log ‖A^{(N)}(x + j ω)‖ - log ‖A^{(N)}(x)‖| ≤ 2 |j| C₀`. -/
theorem abs_log_norm_cocycle_shift_le {α coupling E B : ℝ} (hE : |E| ≤ B)
    (x : ℝ) (N : ℕ) (j : ℤ) :
    |Real.log ‖almostMathieuCocycle α coupling (x + (j : ℝ) * α) E N‖ -
      Real.log ‖almostMathieuCocycle α coupling x E N‖| ≤
      2 * |(j : ℝ)| * Real.log (Real.sqrt ((B + 2 * |coupling|) ^ 2 + 2)) := by
  set M : ℝ := Real.sqrt ((B + 2 * |coupling|) ^ 2 + 2)
  have hM_ge : Real.sqrt 2 ≤ M := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (B + 2 * |coupling|)])
  have hM_gt1 : 1 < M := lt_of_lt_of_le (by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)) hM_ge
  have hM_pos : 0 < M := zero_lt_one.trans hM_gt1
  have hT_le : ∀ (θ : ℝ) (n : ℤ), ‖almostMathieuTransferMatrix α coupling θ E n‖ ≤ M := fun θ n =>
    (norm_almostMathieuTransferMatrix_le α coupling θ E n).trans
      (Real.sqrt_le_sqrt (by nlinarith [abs_nonneg E, abs_nonneg coupling]))
  have hstep : ∀ θ : ℝ,
      |Real.log ‖almostMathieuCocycle α coupling (θ + α) E N‖ -
        Real.log ‖almostMathieuCocycle α coupling θ E N‖| ≤ 2 * Real.log M := by
    intro θ
    have hnorm_inv : ∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.det = 1 →
        ∃ Ainv : Matrix (Fin 2) (Fin 2) ℝ, Ainv * A = 1 ∧ A * Ainv = 1 ∧ ‖Ainv‖ = ‖A‖ := by
      intro A hdetA
      refine ⟨!![A 1 1, -A 0 1; -A 1 0, A 0 0], ?_, ?_, ?_⟩
      · rw [Matrix.det_fin_two] at hdetA
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
      · rw [Matrix.det_fin_two] at hdetA
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
      · rw [norm_fin_two_eq, norm_fin_two_eq]; congr 1; simp; ring
    have hcoc1 := almostMathieuCocycle_succ α coupling θ E N
    have hcoc2 := almostMathieuCocycle_add α coupling θ E 1 N
    rw [Nat.cast_one, one_mul, almostMathieuCocycle_succ, almostMathieuCocycle_zero,
      Matrix.mul_one, add_comm 1 N] at hcoc2
    simp only [Nat.cast_zero] at hcoc2
    obtain ⟨T0inv, -, hT0R, hT0n⟩ :=
      hnorm_inv _ (det_almostMathieuTransferMatrix α coupling θ E 0)
    obtain ⟨TNinv, hTNL, -, hTNn⟩ :=
      hnorm_inv _ (det_almostMathieuTransferMatrix α coupling θ E N)
    have hrel1 : almostMathieuCocycle α coupling (θ + α) E N =
        almostMathieuTransferMatrix α coupling θ E N *
          almostMathieuCocycle α coupling θ E N * T0inv := by
      have h := congrArg (· * T0inv) hcoc2
      rw [Matrix.mul_assoc, hT0R, Matrix.mul_one, hcoc1] at h; exact h.symm
    have hrel2 : almostMathieuCocycle α coupling θ E N =
        TNinv * almostMathieuCocycle α coupling (θ + α) E N *
          almostMathieuTransferMatrix α coupling θ E 0 := by
      have h := congrArg (TNinv * ·) hcoc1
      rw [← Matrix.mul_assoc, hTNL, Matrix.one_mul, hcoc2, ← Matrix.mul_assoc] at h; exact h.symm
    have h1 : ‖almostMathieuCocycle α coupling (θ + α) E N‖ ≤
        M ^ 2 * ‖almostMathieuCocycle α coupling θ E N‖ := by
      rw [hrel1]
      calc ‖almostMathieuTransferMatrix α coupling θ E N *
              almostMathieuCocycle α coupling θ E N * T0inv‖
          ≤ ‖almostMathieuTransferMatrix α coupling θ E N *
              almostMathieuCocycle α coupling θ E N‖ * ‖T0inv‖ := norm_mul_le _ _
        _ ≤ (‖almostMathieuTransferMatrix α coupling θ E N‖ *
              ‖almostMathieuCocycle α coupling θ E N‖) * ‖T0inv‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (M * ‖almostMathieuCocycle α coupling θ E N‖) * M := by
            rw [hT0n]; gcongr
            · exact hT_le θ N
            · exact hT_le θ 0
        _ = M ^ 2 * ‖almostMathieuCocycle α coupling θ E N‖ := by ring
    have h2 : ‖almostMathieuCocycle α coupling θ E N‖ ≤
        M ^ 2 * ‖almostMathieuCocycle α coupling (θ + α) E N‖ := by
      rw [hrel2]
      calc ‖TNinv * almostMathieuCocycle α coupling (θ + α) E N *
              almostMathieuTransferMatrix α coupling θ E 0‖
          ≤ ‖TNinv * almostMathieuCocycle α coupling (θ + α) E N‖ *
              ‖almostMathieuTransferMatrix α coupling θ E 0‖ := norm_mul_le _ _
        _ ≤ (‖TNinv‖ * ‖almostMathieuCocycle α coupling (θ + α) E N‖) *
              ‖almostMathieuTransferMatrix α coupling θ E 0‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (M * ‖almostMathieuCocycle α coupling (θ + α) E N‖) * M := by
            rw [hTNn]; gcongr
            · exact hT_le θ N
            · exact hT_le θ 0
        _ = M ^ 2 * ‖almostMathieuCocycle α coupling (θ + α) E N‖ := by ring
    have hp1 : 0 < ‖almostMathieuCocycle α coupling (θ + α) E N‖ :=
      zero_lt_one.trans_le (one_le_norm_almostMathieuCocycle _ _ _ _ _)
    have hp2 : 0 < ‖almostMathieuCocycle α coupling θ E N‖ :=
      zero_lt_one.trans_le (one_le_norm_almostMathieuCocycle _ _ _ _ _)
    have hl1 := Real.log_le_log hp1 h1
    have hl2 := Real.log_le_log hp2 h2
    rw [Real.log_mul (pow_ne_zero 2 hM_pos.ne') hp2.ne', Real.log_pow] at hl1
    rw [Real.log_mul (pow_ne_zero 2 hM_pos.ne') hp1.ne', Real.log_pow] at hl2
    push_cast at hl1 hl2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hnat : ∀ (m : ℕ) (θ : ℝ),
      |Real.log ‖almostMathieuCocycle α coupling (θ + (m : ℝ) * α) E N‖ -
        Real.log ‖almostMathieuCocycle α coupling θ E N‖| ≤ 2 * (m : ℝ) * Real.log M := by
    intro m
    induction m with
    | zero => intro θ; simp
    | succ m ih =>
      intro θ
      rw [show θ + ((m + 1 : ℕ) : ℝ) * α = (θ + (m : ℝ) * α) + α by push_cast; ring]
      have htri := abs_sub_le
        (Real.log ‖almostMathieuCocycle α coupling ((θ + (m : ℝ) * α) + α) E N‖)
        (Real.log ‖almostMathieuCocycle α coupling (θ + (m : ℝ) * α) E N‖)
        (Real.log ‖almostMathieuCocycle α coupling θ E N‖)
      have h1 := hstep (θ + (m : ℝ) * α)
      have h2 := ih θ
      push_cast; linarith
  cases j with
  | ofNat m => simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)] using hnat m x
  | negSucc m =>
    have hrew : x = (x + ((Int.negSucc m : ℤ) : ℝ) * α) + ((m + 1 : ℕ) : ℝ) * α := by
      rw [Int.cast_negSucc]; push_cast; ring
    have h := hnat (m + 1) (x + ((Int.negSucc m : ℤ) : ℝ) * α)
    rw [← hrew, abs_sub_comm] at h
    have habs : |((Int.negSucc m : ℤ) : ℝ)| = ((m + 1 : ℕ) : ℝ) := by
      rw [Int.cast_negSucc, abs_neg, abs_of_nonneg (by positivity)]
    rwa [habs]

private theorem tsum_inv_sq_tail_le {K : ℕ} (hK : 1 ≤ K) :
    (∑' n : ℕ, 1 / (((K + 1 + n : ℕ) : ℝ)) ^ 2) ≤ 2 / (K : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have htele : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, 1 / (((K + 1 + n : ℕ) : ℝ)) ^ 2) ≤ 1 / (K : ℝ) := by
    intro N
    have hterm : ∀ n : ℕ, 1 / (((K + 1 + n : ℕ) : ℝ)) ^ 2 ≤
        1 / ((K + n : ℕ) : ℝ) - 1 / ((K + n + 1 : ℕ) : ℝ) := by
      intro n
      have hp1 : (0 : ℝ) < ((K + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K + n)
      have hp2 : (0 : ℝ) < ((K + 1 + n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K + 1 + n)
      have hcast : ((K + n + 1 : ℕ) : ℝ) = ((K + 1 + n : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, div_sub_div _ _ hp1.ne' hp2.ne', div_le_div_iff₀ (pow_pos hp2 2) (mul_pos hp1 hp2)]
      push_cast; nlinarith
    calc ∑ n ∈ Finset.range N, 1 / (((K + 1 + n : ℕ) : ℝ)) ^ 2
        ≤ ∑ n ∈ Finset.range N, (1 / ((K + n : ℕ) : ℝ) - 1 / ((K + n + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun n _ => hterm n
      _ = 1 / (K : ℝ) - 1 / ((K + N : ℕ) : ℝ) := by
          induction N with
          | zero => simp
          | succ N ih =>
            rw [Finset.sum_range_succ, ih, show K + (N + 1) = K + N + 1 by omega]; ring
      _ ≤ 1 / (K : ℝ) := sub_le_self _ (by positivity)
  have hsum : Summable fun n : ℕ => 1 / (((K + 1 + n : ℕ) : ℝ)) ^ 2 := by
    have h0 : Summable fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2 := by simp
    exact ((summable_nat_add_iff (K + 1)).mpr h0).congr fun n => by congr 2; push_cast; ring
  have hle := hsum.tsum_le_of_sum_range_le htele
  have h2 : 1 / (K : ℝ) ≤ 2 / (K : ℝ) := by gcongr; norm_num
  exact hle.trans h2

private theorem harmonic_sum_le_one_add_log {L : ℕ} (hL : 1 ≤ L) :
    (∑ ℓ ∈ Finset.Icc 1 L, (1 : ℝ) / (ℓ : ℝ)) ≤ 1 + Real.log (L : ℝ) := by
  induction L with
  | zero => omega
  | succ L ih =>
    rcases Nat.eq_zero_or_pos L with rfl | hLpos
    · simp
    · have hstep : (1 : ℝ) / ((L + 1 : ℕ) : ℝ) ≤
          Real.log ((L + 1 : ℕ) : ℝ) - Real.log (L : ℝ) := by
        have hLp : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
        have hL1p : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos L
        have h1 := Real.log_le_sub_one_of_pos (div_pos hLp hL1p)
        rw [Real.log_div hLp.ne' hL1p.ne'] at h1
        have hfrac : (L : ℝ) / ((L + 1 : ℕ) : ℝ) - 1 = -(1 / ((L + 1 : ℕ) : ℝ)) := by
          field_simp [hL1p.ne']; push_cast; ring
        linarith
      have hunion : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hunion, Finset.sum_insert (by simp)]
      linarith [ih hLpos]

/-- Shared bucket-counting lemma for consecutive integer blocks of length `≤ q / 2` under
`|ω - a / q| < 1 / q²` (`gcd(a, q) = 1`): bucket `0` has `≤ 1` point, each bucket `s ≥ 1` has
`≤ 2` points, and all buckets are `< 2 q + 1`. -/
private theorem rat_approx_bucket_card {ω : ℝ} {a : ℤ} {q : ℕ} (hq : 4 ≤ q)
    (hcop : Int.gcd a q = 1) (happ : |ω - (a : ℝ) / q| < 1 / ((q : ℝ) ^ 2))
    (k₀ : ℕ) {m : ℕ} (hm : m ≤ q / 2) :
    let bucket : ℕ → ℕ := fun k => ⌊4 * (q : ℝ) * distInt ((k : ℝ) * ω)⌋.toNat
    (∀ k, bucket k < 2 * q + 1) ∧
    ((Finset.Ico k₀ (k₀ + m)).filter (fun k => bucket k = 0)).card ≤ 1 ∧
    (∀ s : ℕ, 1 ≤ s → ((Finset.Ico k₀ (k₀ + m)).filter (fun k => bucket k = s)).card ≤ 2) := by
  intro bucket
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  let u : ℕ → ℝ := fun k => (k : ℝ) * ω - (round ((k : ℝ) * ω) : ℝ)
  have hu_abs : ∀ k, |u k| = distInt ((k : ℝ) * ω) := fun _ => rfl
  have hbucket_lt : ∀ k, bucket k < 2 * q + 1 := fun k => by
    dsimp only [bucket]
    have h1 : 4 * (q : ℝ) * distInt ((k : ℝ) * ω) ≤ 2 * (q : ℝ) := by
      have := distInt_le_half ((k : ℝ) * ω); nlinarith
    have hfl : ⌊4 * (q : ℝ) * distInt ((k : ℝ) * ω)⌋ ≤ (2 * q : ℤ) :=
      Int.floor_le_iff.mpr (by push_cast; linarith)
    have hnn : 0 ≤ ⌊4 * (q : ℝ) * distInt ((k : ℝ) * ω)⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg (by positivity) (distInt_nonneg _))
    omega
  have hu_sep : ∀ k₁ ∈ Finset.Ico k₀ (k₀ + m), ∀ k₂ ∈ Finset.Ico k₀ (k₀ + m), k₁ ≠ k₂ →
      1 / (2 * (q : ℝ)) ≤ |u k₁ - u k₂| := by
    intro k₁ hk₁ k₂ hk₂ hne
    simp only [Finset.mem_Ico] at hk₁ hk₂
    set d : ℤ := (k₁ : ℤ) - (k₂ : ℤ)
    have hd_ne : d ≠ 0 := by omega
    have hd_abs : d.natAbs < q := by omega
    have hd_le : |(d : ℝ)| ≤ (q : ℝ) / 2 := by
      have h1 : d.natAbs ≤ q / 2 := by omega
      have h2 : (d.natAbs : ℝ) ≤ ((q / 2 : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : |(d : ℝ)| = (d.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      linarith [Nat.cast_div_le (m := q) (n := 2) (α := ℝ)]
    have hnot_dvd : ¬ ((q : ℤ) ∣ d * a) := by
      intro hdvd
      have hcopZ : IsCoprime (q : ℤ) a :=
        (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_comm] using hcop)).symm
      have hq_le : q ≤ d.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hd_ne)
        (Int.natCast_dvd.mp (hcopZ.dvd_of_dvd_mul_right hdvd))
      omega
    have hrat_lb : 1 / (q : ℝ) ≤ distInt ((d : ℝ) * ((a : ℝ) / (q : ℝ))) := by
      unfold distInt
      set r := round ((d : ℝ) * ((a : ℝ) / (q : ℝ)))
      have hnum_ne : d * a - r * (q : ℤ) ≠ 0 := fun h0 => hnot_dvd ⟨r, by linarith⟩
      have hnum_ge : (1 : ℝ) ≤ |((d * a - r * (q : ℤ) : ℤ) : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |d * a - r * (q : ℤ)| := Int.one_le_abs hnum_ne
        exact_mod_cast h1
      have hrew : (d : ℝ) * ((a : ℝ) / (q : ℝ)) - (r : ℝ) =
          ((d * a - r * (q : ℤ) : ℤ) : ℝ) / (q : ℝ) := by
        push_cast; field_simp [hq_pos.ne']
      rw [hrew, abs_div, abs_of_pos hq_pos]
      exact div_le_div_of_nonneg_right hnum_ge hq_pos.le
    have herr : distInt ((d : ℝ) * (ω - (a : ℝ) / (q : ℝ))) ≤ 1 / (2 * (q : ℝ)) := by
      calc distInt ((d : ℝ) * (ω - (a : ℝ) / (q : ℝ)))
          ≤ |(d : ℝ) * (ω - (a : ℝ) / (q : ℝ)) - ((0 : ℤ) : ℝ)| := distInt_le_abs_sub_int _ 0
        _ = |(d : ℝ)| * |ω - (a : ℝ) / (q : ℝ)| := by simp [abs_mul]
        _ ≤ ((q : ℝ) / 2) * (1 / (q : ℝ) ^ 2) :=
            mul_le_mul hd_le happ.le (abs_nonneg _) (by positivity)
        _ = 1 / (2 * (q : ℝ)) := by field_simp [hq_pos.ne']
    have hdist : 1 / (2 * (q : ℝ)) ≤ distInt ((d : ℝ) * ω) := by
      rw [show (d : ℝ) * ω = (d : ℝ) * ((a : ℝ) / (q : ℝ)) +
          (d : ℝ) * (ω - (a : ℝ) / (q : ℝ)) by ring]
      have htri := distInt_sub_ge ((d : ℝ) * ((a : ℝ) / (q : ℝ)))
        (-((d : ℝ) * (ω - (a : ℝ) / (q : ℝ))))
      rw [sub_neg_eq_add, distInt_neg] at htri
      have hhalf : 1 / (q : ℝ) - 1 / (2 * (q : ℝ)) = 1 / (2 * (q : ℝ)) := by ring
      linarith
    have hdiff : (d : ℝ) * ω - ((round ((k₁ : ℝ) * ω) - round ((k₂ : ℝ) * ω) : ℤ) : ℝ) =
        u k₁ - u k₂ := by dsimp only [d, u]; push_cast; ring
    exact hdist.trans (hdiff ▸ distInt_le_abs_sub_int ((d : ℝ) * ω) _)
  have hcard_zero : ((Finset.Ico k₀ (k₀ + m)).filter (fun k => bucket k = 0)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ => ?_
    by_contra hne
    simp only [Finset.mem_filter] at hk₁ hk₂
    have hlt1 : ∀ k, bucket k = 0 → 4 * (q : ℝ) * |u k| < 1 := fun k hbk => by
      have hfl0 : ⌊4 * (q : ℝ) * |u k|⌋ = 0 := by
        have hnn : 0 ≤ ⌊4 * (q : ℝ) * |u k|⌋ := Int.floor_nonneg.mpr (by positivity)
        dsimp only [bucket] at hbk; rw [← hu_abs] at hbk; omega
      have := Int.lt_floor_add_one (4 * (q : ℝ) * |u k|)
      rw [hfl0] at this; norm_num at this; exact this
    have h1 := hlt1 k₁ hk₁.2
    have h2 := hlt1 k₂ hk₂.2
    have hsep12 := hu_sep k₁ hk₁.1 k₂ hk₂.1 hne
    have htri : |u k₁ - u k₂| ≤ |u k₁| + |u k₂| := abs_sub _ _
    have hmul := mul_le_mul_of_nonneg_left (hsep12.trans htri)
      (by positivity : (0 : ℝ) ≤ 4 * (q : ℝ))
    have h4q : 4 * (q : ℝ) * (1 / (2 * (q : ℝ))) = 2 := by field_simp [hq_pos.ne']; ring
    linarith
  have hcard_pos : ∀ s : ℕ, 1 ≤ s →
      ((Finset.Ico k₀ (k₀ + m)).filter (fun k => bucket k = s)).card ≤ 2 := fun s _ => by
    let S := (Finset.Ico k₀ (k₀ + m)).filter (fun k => bucket k = s)
    let Spos := S.filter (fun k => 0 ≤ u k)
    let Sneg := S.filter (fun k => ¬ 0 ≤ u k)
    have hcard_half : ∀ (T : Finset ℕ), T ⊆ S →
        (∀ k₁ ∈ T, ∀ k₂ ∈ T, |u k₁ - u k₂| = |(|u k₁| - |u k₂|)|) → T.card ≤ 1 := by
      intro T hT hsame
      refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ => ?_
      by_contra hne
      have hS₁ := Finset.mem_filter.mp (hT hk₁)
      have hS₂ := Finset.mem_filter.mp (hT hk₂)
      have hfl : ∀ k, bucket k = s → (s : ℝ) ≤ 4 * (q : ℝ) * |u k| ∧
          4 * (q : ℝ) * |u k| < (s : ℝ) + 1 := fun k hbk => by
        have hfls : ⌊4 * (q : ℝ) * |u k|⌋ = (s : ℤ) := by
          have hnn : 0 ≤ ⌊4 * (q : ℝ) * |u k|⌋ := Int.floor_nonneg.mpr (by positivity)
          dsimp only [bucket] at hbk; rw [← hu_abs] at hbk; omega
        refine ⟨?_, ?_⟩
        · have h := Int.floor_le (4 * (q : ℝ) * |u k|); rw [hfls] at h; exact_mod_cast h
        · have h := Int.lt_floor_add_one (4 * (q : ℝ) * |u k|); rw [hfls] at h; exact_mod_cast h
      obtain ⟨h1lo, h1hi⟩ := hfl k₁ hS₁.2
      obtain ⟨h2lo, h2hi⟩ := hfl k₂ hS₂.2
      have hdiff_lt : 4 * (q : ℝ) * |(|u k₁| - |u k₂|)| < 1 := by
        rw [show 4 * (q : ℝ) * |(|u k₁| - |u k₂|)| =
            |(4 * (q : ℝ) * |u k₁| - 4 * (q : ℝ) * |u k₂|)| by
          rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * (q : ℝ))], abs_lt]
        constructor <;> linarith
      have hsep12 := hu_sep k₁ hS₁.1 k₂ hS₂.1 hne
      rw [hsame k₁ hk₁ k₂ hk₂] at hsep12
      have hmul := mul_le_mul_of_nonneg_left hsep12 (by positivity : (0 : ℝ) ≤ 4 * (q : ℝ))
      have h4q : 4 * (q : ℝ) * (1 / (2 * (q : ℝ))) = 2 := by field_simp [hq_pos.ne']; ring
      linarith
    have h1 : Spos.card ≤ 1 := hcard_half Spos (Finset.filter_subset _ _) fun k₁ hk₁ k₂ hk₂ => by
      rw [abs_of_nonneg (Finset.mem_filter.mp hk₁).2, abs_of_nonneg (Finset.mem_filter.mp hk₂).2]
    have h2 : Sneg.card ≤ 1 := hcard_half Sneg (Finset.filter_subset _ _) fun k₁ hk₁ k₂ hk₂ => by
      rw [abs_of_neg (not_le.mp (Finset.mem_filter.mp hk₁).2),
        abs_of_neg (not_le.mp (Finset.mem_filter.mp hk₂).2),
        show -u k₁ - -u k₂ = -(u k₁ - u k₂) by ring, abs_neg]
    have htot := Finset.card_filter_add_card_filter_not (s := S) (p := fun k => 0 ≤ u k)
    dsimp only [S, Spos, Sneg] at h1 h2 htot
    omega
  exact ⟨hbucket_lt, hcard_zero, hcard_pos⟩

private theorem sum_inv_sq_range_le_two (n : ℕ) :
    (∑ s ∈ Finset.range n, (1 : ℝ) / (((s + 1 : ℕ) : ℝ)) ^ 2) ≤ 2 := by
  have hsub : ∀ m : ℕ, (∑ s ∈ Finset.range (m + 1), (1 : ℝ) / (((s + 1 : ℕ) : ℝ)) ^ 2) ≤
      2 - 1 / ((m + 1 : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero => norm_num
    | succ k ihk =>
      rw [Finset.sum_range_succ]
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / (((k + 2 : ℕ) : ℝ)) ^ 2 ≤
          1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) := by
        rw [div_sub_div _ _ hk1.ne' hk2.ne', div_le_div_iff₀ (pow_pos hk2 2) (mul_pos hk1 hk2)]
        push_cast; nlinarith
      linarith
  cases n with
  | zero => norm_num
  | succ m => linarith [hsub m, show (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) by positivity]

private theorem block_fejer_sum_le {ω : ℝ} {a : ℤ} {q : ℕ} (hq : 4 ≤ q)
    (hcop : Int.gcd a q = 1) (happ : |ω - (a : ℝ) / q| < 1 / ((q : ℝ) ^ 2))
    {R : ℕ} (hR : 4 * q ≤ R) (k₀ : ℕ) {m : ℕ} (hm : m ≤ q / 2) :
    (∑ k ∈ Finset.Ico k₀ (k₀ + m), fejerKernel R ((k : ℝ) * ω)) ≤ 2 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hR1 : 1 ≤ R := by omega
  let bucket : ℕ → ℕ := fun k => ⌊4 * (q : ℝ) * distInt ((k : ℝ) * ω)⌋.toNat
  obtain ⟨hbucket_lt, hcard_zero, hcard_pos⟩ := rat_approx_bucket_card hq hcop happ k₀ hm
  rw [← Finset.sum_fiberwise_of_maps_to (g := bucket) (t := Finset.range (2 * q + 1))
    (fun k _ => Finset.mem_range.mpr (hbucket_lt k)), Finset.sum_range_succ']
  have hs0 : (∑ k ∈ (Finset.Ico k₀ (k₀ + m)).filter (fun k => bucket k = 0),
      fejerKernel R ((k : ℝ) * ω)) ≤ 1 := by
    calc ∑ k ∈ (Finset.Ico k₀ (k₀ + m)).filter (fun k => bucket k = 0),
            fejerKernel R ((k : ℝ) * ω)
        ≤ ∑ _k ∈ (Finset.Ico k₀ (k₀ + m)).filter (fun k => bucket k = 0), (1 : ℝ) :=
          Finset.sum_le_sum fun k _ => fejerKernel_le_one hR1 _
      _ = (((Finset.Ico k₀ (k₀ + m)).filter (fun k => bucket k = 0)).card : ℝ) := by simp
      _ ≤ 1 := by dsimp only [bucket]; exact_mod_cast hcard_zero
  have hs_pos : ∀ s : ℕ,
      (∑ k ∈ (Finset.Ico k₀ (k₀ + m)).filter (fun k => bucket k = s + 1),
        fejerKernel R ((k : ℝ) * ω)) ≤
      (8 * (q : ℝ) ^ 2 / (R : ℝ) ^ 2) * (1 / (((s + 1 : ℕ) : ℝ)) ^ 2) := fun s => by
    have hterm : ∀ k ∈ (Finset.Ico k₀ (k₀ + m)).filter (fun k => bucket k = s + 1),
        fejerKernel R ((k : ℝ) * ω) ≤
          (4 * (q : ℝ) ^ 2 / (R : ℝ) ^ 2) * (1 / (((s + 1 : ℕ) : ℝ)) ^ 2) := by
      intro k hk
      have hb := (Finset.mem_filter.mp hk).2
      have hfl : ⌊4 * (q : ℝ) * distInt ((k : ℝ) * ω)⌋ = ((s + 1 : ℕ) : ℤ) := by
        have hnn : 0 ≤ ⌊4 * (q : ℝ) * distInt ((k : ℝ) * ω)⌋ :=
          Int.floor_nonneg.mpr (mul_nonneg (by positivity) (distInt_nonneg _))
        dsimp only [bucket] at hb; omega
      have hlo : ((s + 1 : ℕ) : ℝ) ≤ 4 * (q : ℝ) * distInt ((k : ℝ) * ω) := by
        have h := Int.floor_le (4 * (q : ℝ) * distInt ((k : ℝ) * ω))
        rw [hfl] at h
        exact_mod_cast h
      have hs1p : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos s
      have hdist_ge : ((s + 1 : ℕ) : ℝ) / (4 * (q : ℝ)) ≤ distInt ((k : ℝ) * ω) :=
        (div_le_iff₀ (by positivity)).mpr (by linarith)
      calc fejerKernel R ((k : ℝ) * ω)
          ≤ 1 / (4 * (R : ℝ) ^ 2 * distInt ((k : ℝ) * ω) ^ 2) :=
            fejerKernel_le_inv_distInt_sq hR1 (lt_of_lt_of_le (by positivity) hdist_ge)
        _ ≤ 1 / (4 * (R : ℝ) ^ 2 * (((s + 1 : ℕ) : ℝ) / (4 * (q : ℝ))) ^ 2) := by gcongr
        _ = (4 * (q : ℝ) ^ 2 / (R : ℝ) ^ 2) * (1 / (((s + 1 : ℕ) : ℝ)) ^ 2) := by
            field_simp [hq_pos.ne', hR_pos.ne', hs1p.ne']
    calc ∑ k ∈ (Finset.Ico k₀ (k₀ + m)).filter (fun k => bucket k = s + 1), _
        ≤ ∑ _k ∈ (Finset.Ico k₀ (k₀ + m)).filter (fun k => bucket k = s + 1),
            ((4 * (q : ℝ) ^ 2 / (R : ℝ) ^ 2) * (1 / (((s + 1 : ℕ) : ℝ)) ^ 2)) :=
          Finset.sum_le_sum hterm
      _ = (((Finset.Ico k₀ (k₀ + m)).filter (fun k => bucket k = s + 1)).card : ℝ) *
            ((4 * (q : ℝ) ^ 2 / (R : ℝ) ^ 2) * (1 / (((s + 1 : ℕ) : ℝ)) ^ 2)) := by
          simp [Finset.sum_const]
      _ ≤ 2 * ((4 * (q : ℝ) ^ 2 / (R : ℝ) ^ 2) * (1 / (((s + 1 : ℕ) : ℝ)) ^ 2)) := by
          gcongr; dsimp only [bucket]; exact_mod_cast hcard_pos (s + 1) (Nat.succ_pos s)
      _ = (8 * (q : ℝ) ^ 2 / (R : ℝ) ^ 2) * (1 / (((s + 1 : ℕ) : ℝ)) ^ 2) := by ring
  have hpos_sum : (∑ s ∈ Finset.range (2 * q),
      ∑ k ∈ (Finset.Ico k₀ (k₀ + m)).filter (fun k => bucket k = s + 1),
        fejerKernel R ((k : ℝ) * ω)) ≤ 1 := by
    calc ∑ s ∈ Finset.range (2 * q), _
        ≤ ∑ s ∈ Finset.range (2 * q),
            ((8 * (q : ℝ) ^ 2 / (R : ℝ) ^ 2) * (1 / (((s + 1 : ℕ) : ℝ)) ^ 2)) :=
          Finset.sum_le_sum fun s _ => hs_pos s
      _ = (8 * (q : ℝ) ^ 2 / (R : ℝ) ^ 2) *
            (∑ s ∈ Finset.range (2 * q), (1 : ℝ) / (((s + 1 : ℕ) : ℝ)) ^ 2) := by
          rw [Finset.mul_sum]
      _ ≤ (8 * (q : ℝ) ^ 2 / (R : ℝ) ^ 2) * 2 := by gcongr; exact sum_inv_sq_range_le_two (2 * q)
      _ = 16 * (q : ℝ) ^ 2 / (R : ℝ) ^ 2 := by ring
      _ ≤ 1 := by
          rw [div_le_one (pow_pos hR_pos 2)]
          have h4qR : 4 * (q : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
          nlinarith
  linarith

private theorem first_block_fejer_sum_le {ω : ℝ} {a : ℤ} {q : ℕ} (hq : 4 ≤ q)
    (hcop : Int.gcd a q = 1) (happ : |ω - (a : ℝ) / q| < 1 / ((q : ℝ) ^ 2))
    {R : ℕ} (hR : 1 ≤ R) :
    (∑ k ∈ Finset.Icc 1 (q / 2), (1 / (k : ℝ)) * fejerKernel R ((k : ℝ) * ω)) ≤
      4 * (q : ℝ) / (R : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hIcc_eq : Finset.Icc 1 (q / 2) = Finset.Ico 1 (1 + q / 2) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hlb_each : ∀ k ∈ Finset.Icc 1 (q / 2), 1 / (2 * (q : ℝ)) ≤ distInt ((k : ℝ) * ω) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hnot_dvd : ¬ ((q : ℤ) ∣ (k : ℤ) * a) := by
      intro hdvd
      have hcopZ : IsCoprime (q : ℤ) a :=
        (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_comm] using hcop)).symm
      have hle : q ≤ k := Nat.le_of_dvd (by omega)
        (Int.natCast_dvd_natCast.mp (hcopZ.dvd_of_dvd_mul_right hdvd))
      omega
    have hrat_lb : 1 / (q : ℝ) ≤ distInt ((k : ℝ) * ((a : ℝ) / (q : ℝ))) := by
      unfold distInt
      set r := round ((k : ℝ) * ((a : ℝ) / (q : ℝ)))
      have hnum_ne : (k : ℤ) * a - r * (q : ℤ) ≠ 0 := fun h0 => hnot_dvd ⟨r, by linarith⟩
      have hnum_ge : (1 : ℝ) ≤ |(((k : ℤ) * a - r * (q : ℤ) : ℤ) : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |(k : ℤ) * a - r * (q : ℤ)| := Int.one_le_abs hnum_ne
        exact_mod_cast h1
      have hrew : (k : ℝ) * ((a : ℝ) / (q : ℝ)) - (r : ℝ) =
          (((k : ℤ) * a - r * (q : ℤ) : ℤ) : ℝ) / (q : ℝ) := by
        push_cast; field_simp [hq_pos.ne']
      rw [hrew, abs_div, abs_of_pos hq_pos]
      exact div_le_div_of_nonneg_right hnum_ge hq_pos.le
    have hk_le : (k : ℝ) ≤ (q : ℝ) / 2 := by
      have h1 : (k : ℝ) ≤ ((q / 2 : ℕ) : ℝ) := by exact_mod_cast hk.2
      exact h1.trans Nat.cast_div_le
    have herr : distInt ((k : ℝ) * (ω - (a : ℝ) / (q : ℝ))) ≤ 1 / (2 * (q : ℝ)) := by
      calc distInt ((k : ℝ) * (ω - (a : ℝ) / (q : ℝ)))
          ≤ |(k : ℝ) * (ω - (a : ℝ) / (q : ℝ)) - ((0 : ℤ) : ℝ)| := distInt_le_abs_sub_int _ 0
        _ = (k : ℝ) * |ω - (a : ℝ) / (q : ℝ)| := by
            simp only [Int.cast_zero, sub_zero, abs_mul,
              abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
        _ ≤ ((q : ℝ) / 2) * (1 / (q : ℝ) ^ 2) :=
            mul_le_mul hk_le happ.le (abs_nonneg _) (by positivity)
        _ = 1 / (2 * (q : ℝ)) := by field_simp [hq_pos.ne']
    rw [show (k : ℝ) * ω = (k : ℝ) * ((a : ℝ) / (q : ℝ)) +
        (k : ℝ) * (ω - (a : ℝ) / (q : ℝ)) by ring]
    have htri := distInt_sub_ge ((k : ℝ) * ((a : ℝ) / (q : ℝ)))
      (-((k : ℝ) * (ω - (a : ℝ) / (q : ℝ))))
    rw [sub_neg_eq_add, distInt_neg] at htri
    have hhalf : 1 / (q : ℝ) - 1 / (2 * (q : ℝ)) = 1 / (2 * (q : ℝ)) := by ring
    linarith
  have hfk_le : ∀ k ∈ Finset.Icc 1 (q / 2),
      fejerKernel R ((k : ℝ) * ω) ≤ 1 / (2 * (R : ℝ) * distInt ((k : ℝ) * ω)) := by
    intro k hk
    have hd_pos : 0 < distInt ((k : ℝ) * ω) := lt_of_lt_of_le (by positivity) (hlb_each k hk)
    have h1 := fejerKernel_le_one hR ((k : ℝ) * ω)
    have h2 := fejerKernel_le_inv_distInt_sq hR hd_pos
    set y : ℝ := 1 / (2 * (R : ℝ) * distInt ((k : ℝ) * ω))
    have hy_sq : fejerKernel R ((k : ℝ) * ω) ≤ y ^ 2 := by
      dsimp only [y]; convert h2 using 1; ring
    rcases le_total y 1 with hy1 | hy1
    · exact hy_sq.trans (by nlinarith [show 0 ≤ y by positivity])
    · exact h1.trans hy1
  have hsum_inv_k_sq : (∑ k ∈ Finset.Icc 1 (q / 2), (1 / (k : ℝ)) ^ 2) ≤ 2 := by
    rw [hIcc_eq, Finset.sum_Ico_eq_sum_range]
    have hrew : (∑ s ∈ Finset.range (1 + q / 2 - 1), (1 / ((1 + s : ℕ) : ℝ)) ^ 2) =
        ∑ s ∈ Finset.range (q / 2), (1 : ℝ) / (((s + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [Nat.add_sub_cancel_left]
      refine Finset.sum_congr rfl fun s _ => by rw [div_pow, one_pow]; congr 2; push_cast; ring
    rw [hrew]
    exact sum_inv_sq_range_le_two (q / 2)
  have hsum_inv_dist_sq : (∑ k ∈ Finset.Icc 1 (q / 2), (1 / distInt ((k : ℝ) * ω)) ^ 2) ≤
      32 * (q : ℝ) ^ 2 := by
    let bucket : ℕ → ℕ := fun k => ⌊4 * (q : ℝ) * distInt ((k : ℝ) * ω)⌋.toNat
    obtain ⟨hbucket_lt, -, hcard_pos⟩ := rat_approx_bucket_card hq hcop happ 1 le_rfl
    have hbucket_ge2 : ∀ k ∈ Finset.Ico 1 (1 + q / 2), 2 ≤ bucket k := fun k hk => by
      have h1 : 2 ≤ 4 * (q : ℝ) * distInt ((k : ℝ) * ω) := by
        have := hlb_each k (hIcc_eq ▸ hk)
        have h4q : 4 * (q : ℝ) * (1 / (2 * (q : ℝ))) = 2 := by field_simp [hq_pos.ne']; ring
        have hmul := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * (q : ℝ))
        linarith
      have hfl : (2 : ℤ) ≤ ⌊4 * (q : ℝ) * distInt ((k : ℝ) * ω)⌋ :=
        Int.le_floor.mpr (by exact_mod_cast h1)
      dsimp only [bucket]; omega
    rw [hIcc_eq, ← Finset.sum_fiberwise_of_maps_to (g := bucket) (t := Finset.Ico 2 (2 * q + 1))
      (fun k hk => Finset.mem_Ico.mpr ⟨hbucket_ge2 k hk, hbucket_lt k⟩)]
    have hterm_s : ∀ s ∈ Finset.Ico 2 (2 * q + 1),
        (∑ k ∈ (Finset.Ico 1 (1 + q / 2)).filter (fun k => bucket k = s),
          (1 / distInt ((k : ℝ) * ω)) ^ 2) ≤
        32 * (q : ℝ) ^ 2 * (1 / ((s : ℝ)) ^ 2) := by
      intro s hs
      have hs2 : 2 ≤ s := (Finset.mem_Ico.mp hs).1
      have hsp : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
      have hpt : ∀ k ∈ (Finset.Ico 1 (1 + q / 2)).filter (fun k => bucket k = s),
          (1 / distInt ((k : ℝ) * ω)) ^ 2 ≤ 16 * (q : ℝ) ^ 2 * (1 / (s : ℝ) ^ 2) := by
        intro k hk
        have hb := (Finset.mem_filter.mp hk).2
        have hfl : ⌊4 * (q : ℝ) * distInt ((k : ℝ) * ω)⌋ = (s : ℤ) := by
          have hnn : 0 ≤ ⌊4 * (q : ℝ) * distInt ((k : ℝ) * ω)⌋ :=
            Int.floor_nonneg.mpr (mul_nonneg (by positivity) (distInt_nonneg _))
          dsimp only [bucket] at hb; omega
        have hlo : (s : ℝ) ≤ 4 * (q : ℝ) * distInt ((k : ℝ) * ω) := by
          have h := Int.floor_le (4 * (q : ℝ) * distInt ((k : ℝ) * ω))
          rw [hfl] at h
          exact_mod_cast h
        have hge : (s : ℝ) / (4 * (q : ℝ)) ≤ distInt ((k : ℝ) * ω) :=
          (div_le_iff₀ (by positivity)).mpr (by linarith)
        have hinv : 1 / distInt ((k : ℝ) * ω) ≤ 4 * (q : ℝ) / (s : ℝ) := by
          rw [div_le_div_iff₀ (lt_of_lt_of_le (div_pos hsp (by positivity)) hge) hsp]; linarith
        calc (1 / distInt ((k : ℝ) * ω)) ^ 2 ≤ (4 * (q : ℝ) / (s : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (div_nonneg zero_le_one (distInt_nonneg _)) hinv 2
          _ = 16 * (q : ℝ) ^ 2 * (1 / (s : ℝ) ^ 2) := by ring
      calc ∑ k ∈ (Finset.Ico 1 (1 + q / 2)).filter (fun k => bucket k = s), _
          ≤ ∑ _k ∈ (Finset.Ico 1 (1 + q / 2)).filter (fun k => bucket k = s),
              (16 * (q : ℝ) ^ 2 * (1 / (s : ℝ) ^ 2)) := Finset.sum_le_sum hpt
        _ = (((Finset.Ico 1 (1 + q / 2)).filter (fun k => bucket k = s)).card : ℝ) *
              (16 * (q : ℝ) ^ 2 * (1 / (s : ℝ) ^ 2)) := by simp [Finset.sum_const]
        _ ≤ 2 * (16 * (q : ℝ) ^ 2 * (1 / (s : ℝ) ^ 2)) := by
            gcongr; dsimp only [bucket]; exact_mod_cast hcard_pos s (by omega)
        _ = 32 * (q : ℝ) ^ 2 * (1 / (s : ℝ) ^ 2) := by ring
    have hsum_s2 : (∑ s ∈ Finset.Ico 2 (2 * q + 1), (1 : ℝ) / (s : ℝ) ^ 2) ≤ 1 := by
      have h1 : (∑ s ∈ Finset.Ico 2 (2 * q + 1), (1 : ℝ) / (s : ℝ) ^ 2) + 1 =
          ∑ s ∈ Finset.range (2 * q), (1 : ℝ) / (((s + 1 : ℕ) : ℝ)) ^ 2 := by
        conv_rhs => rw [show 2 * q = (2 * q - 1) + 1 by omega, Finset.sum_range_succ']
        simp only [Nat.zero_add, Nat.cast_one, one_pow, div_one, add_left_inj]
        rw [Finset.sum_Ico_eq_sum_range, show 2 * q + 1 - 2 = 2 * q - 1 by omega]
        refine Finset.sum_congr rfl fun s _ => by congr 2; push_cast; ring
      have h2 := sum_inv_sq_range_le_two (2 * q)
      linarith
    calc ∑ s ∈ Finset.Ico 2 (2 * q + 1), _
        ≤ ∑ s ∈ Finset.Ico 2 (2 * q + 1), (32 * (q : ℝ) ^ 2 * (1 / (s : ℝ) ^ 2)) :=
          Finset.sum_le_sum hterm_s
      _ = 32 * (q : ℝ) ^ 2 * ∑ s ∈ Finset.Ico 2 (2 * q + 1), (1 : ℝ) / (s : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ 32 * (q : ℝ) ^ 2 * 1 := by gcongr
      _ = 32 * (q : ℝ) ^ 2 := mul_one _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 (q / 2))
    (fun k : ℕ => (1 : ℝ) / (k : ℝ)) (fun k : ℕ => 1 / distInt ((k : ℝ) * ω))
  have hprod_le : (∑ k ∈ Finset.Icc 1 (q / 2), (1 / (k : ℝ)) * (1 / distInt ((k : ℝ) * ω))) ≤
      8 * (q : ℝ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (∑ k ∈ Finset.Icc 1 (q / 2), (1 / (k : ℝ)) * (1 / distInt ((k : ℝ) * ω))) ^ 2
        ≤ (∑ k ∈ Finset.Icc 1 (q / 2), (1 / (k : ℝ)) ^ 2) *
            (∑ k ∈ Finset.Icc 1 (q / 2), (1 / distInt ((k : ℝ) * ω)) ^ 2) := hcs
      _ ≤ 2 * (32 * (q : ℝ) ^ 2) :=
            mul_le_mul hsum_inv_k_sq hsum_inv_dist_sq
              (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
      _ = (8 * (q : ℝ)) ^ 2 := by ring
  calc ∑ k ∈ Finset.Icc 1 (q / 2), (1 / (k : ℝ)) * fejerKernel R ((k : ℝ) * ω)
      ≤ ∑ k ∈ Finset.Icc 1 (q / 2),
          (1 / (k : ℝ)) * (1 / (2 * (R : ℝ) * distInt ((k : ℝ) * ω))) :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hfk_le k hk) (by positivity)
    _ = (1 / (2 * (R : ℝ))) *
          ∑ k ∈ Finset.Icc 1 (q / 2), (1 / (k : ℝ)) * (1 / distInt ((k : ℝ) * ω)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ (1 / (2 * (R : ℝ))) * (8 * (q : ℝ)) := by gcongr
    _ = 4 * (q : ℝ) / (R : ℝ) := by ring

/-- Parseval `L²` identity for an absolutely summable Fourier tail supported on `|k| > K`. -/
private theorem tail_L2_le {tailCoeff : ℤ → ℂ} (hsumm : Summable fun k : ℤ => ‖tailCoeff k‖)
    {K : ℕ} (hK : 1 ≤ K)
    (hbound : ∀ k : ℤ, ‖tailCoeff k‖ ≤ if (K : ℤ) < |k| then 1 / |(k : ℝ)| else 0) :
    (∫ x in (0 : ℝ)..1, ‖∑' k : ℤ, tailCoeff k * e2pi ((k : ℝ) * x)‖ ^ 2) ≤ 4 / (K : ℝ) := by
  let tailFun : ℝ → ℂ := fun x => ∑' k : ℤ, tailCoeff k * e2pi ((k : ℝ) * x)
  have hprod_summ : Summable fun p : ℤ × ℤ => ‖tailCoeff p.1 * starRingEnd ℂ (tailCoeff p.2)‖ := by
    have h1 : (fun p : ℤ × ℤ => ‖tailCoeff p.1 * starRingEnd ℂ (tailCoeff p.2)‖) =
        fun p : ℤ × ℤ => ‖tailCoeff p.1‖ * ‖tailCoeff p.2‖ := by
      funext p; rw [norm_mul, Complex.norm_conj]
    rw [h1]
    exact hsumm.mul_of_nonneg hsumm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hsq_hasSum : ∀ x : ℝ,
      HasSum (fun p : ℤ × ℤ =>
        (tailCoeff p.1 * starRingEnd ℂ (tailCoeff p.2)) * e2pi (((p.1 - p.2 : ℤ) : ℝ) * x))
        (((‖tailFun x‖ ^ 2 : ℝ)) : ℂ) := by
    intro x
    have hs1_n : Summable fun k : ℤ => ‖tailCoeff k * e2pi ((k : ℝ) * x)‖ :=
      hsumm.congr fun k => by rw [norm_mul, norm_e2pi, mul_one]
    have hs2_n : Summable fun k : ℤ => ‖starRingEnd ℂ (tailCoeff k * e2pi ((k : ℝ) * x))‖ :=
      hsumm.congr fun k => by rw [Complex.norm_conj, norm_mul, norm_e2pi, mul_one]
    have hs1 : Summable fun k : ℤ => tailCoeff k * e2pi ((k : ℝ) * x) := hs1_n.of_norm
    have hprod_s := summable_mul_of_summable_norm hs1_n hs2_n
    have htsum_eq := tsum_mul_tsum_of_summable_norm hs1_n hs2_n
    have hmul : HasSum (fun p : ℤ × ℤ => (tailCoeff p.1 * e2pi ((p.1 : ℝ) * x)) *
        starRingEnd ℂ (tailCoeff p.2 * e2pi ((p.2 : ℝ) * x)))
        ((∑' k : ℤ, tailCoeff k * e2pi ((k : ℝ) * x)) *
          (∑' k : ℤ, starRingEnd ℂ (tailCoeff k * e2pi ((k : ℝ) * x)))) := by
      rw [htsum_eq]
      exact hprod_s.hasSum
    have hval : (∑' k : ℤ, tailCoeff k * e2pi ((k : ℝ) * x)) *
        (∑' k : ℤ, starRingEnd ℂ (tailCoeff k * e2pi ((k : ℝ) * x))) =
        (((‖tailFun x‖ ^ 2 : ℝ)) : ℂ) := by
      have hconj_tsum : (∑' k : ℤ, starRingEnd ℂ (tailCoeff k * e2pi ((k : ℝ) * x))) =
          starRingEnd ℂ (tailFun x) :=
        (hs1.hasSum.map (starRingEnd ℂ).toAddMonoidHom Complex.continuous_conj).tsum_eq
      rw [hconj_tsum]
      simpa [Complex.ofReal_pow] using Complex.mul_conj' (tailFun x)
    rw [hval] at hmul
    refine hmul.congr_fun fun p => ?_
    simp only [map_mul, conj_e2pi]
    rw [show tailCoeff p.1 * e2pi ((p.1 : ℝ) * x) *
        (starRingEnd ℂ (tailCoeff p.2) * e2pi (-((p.2 : ℝ) * x))) =
        tailCoeff p.1 * starRingEnd ℂ (tailCoeff p.2) *
          (e2pi ((p.1 : ℝ) * x) * e2pi (-((p.2 : ℝ) * x))) by ring, ← e2pi_add]
    congr 2; push_cast; ring
  have hint_hasSum : HasSum
      (fun p : ℤ × ℤ => ∫ x in (0 : ℝ)..1,
        (tailCoeff p.1 * starRingEnd ℂ (tailCoeff p.2)) * e2pi (((p.1 - p.2 : ℤ) : ℝ) * x))
      (∫ x in (0 : ℝ)..1, (((‖tailFun x‖ ^ 2 : ℝ)) : ℂ)) :=
    intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun p _ => ‖tailCoeff p.1 * starRingEnd ℂ (tailCoeff p.2)‖)
      (fun p => (continuous_const.mul (Continuous.cexp (by fun_prop))).aestronglyMeasurable)
      (fun p => Filter.Eventually.of_forall fun x _ => by rw [norm_mul, norm_e2pi, mul_one])
      (Filter.Eventually.of_forall fun _ _ => hprod_summ)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun x _ => hsq_hasSum x)
  have hdiag_summ : Summable fun k : ℤ => ‖tailCoeff k‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_)
      (hsumm.mul_left (∑' j : ℤ, ‖tailCoeff j‖))
    rw [sq]; exact mul_le_mul_of_nonneg_right
      (Summable.le_tsum hsumm k fun _ _ => norm_nonneg _) (norm_nonneg _)
  have hdiag_hasSum : HasSum
      (fun p : ℤ × ℤ => ∫ x in (0 : ℝ)..1,
        (tailCoeff p.1 * starRingEnd ℂ (tailCoeff p.2)) * e2pi (((p.1 - p.2 : ℤ) : ℝ) * x))
      (((∑' k : ℤ, ‖tailCoeff k‖ ^ 2 : ℝ)) : ℂ) := by
    have heval : ∀ p : ℤ × ℤ,
        (∫ x in (0 : ℝ)..1,
          (tailCoeff p.1 * starRingEnd ℂ (tailCoeff p.2)) * e2pi (((p.1 - p.2 : ℤ) : ℝ) * x)) =
        if p.1 = p.2 then (((‖tailCoeff p.1‖ ^ 2 : ℝ)) : ℂ) else 0 := fun p => by
      rcases p with ⟨p₁, p₂⟩
      rw [intervalIntegral.integral_const_mul, integral_e2pi_int]
      by_cases h : p₁ = p₂
      · subst h; simp [Complex.mul_conj', Complex.ofReal_pow]
      · have hsub : p₁ - p₂ ≠ 0 := sub_ne_zero.mpr h
        simp [h, hsub]
    simp_rw [heval]
    have h1 : HasSum (fun k : ℤ => (((‖tailCoeff k‖ ^ 2 : ℝ)) : ℂ))
        (((∑' k : ℤ, ‖tailCoeff k‖ ^ 2 : ℝ)) : ℂ) :=
      Complex.ofRealCLM.hasSum hdiag_summ.hasSum
    refine (hasSum_subtype_iff_of_support_subset (s := {p : ℤ × ℤ | p.1 = p.2}) ?_).mp ?_
    · intro p hp
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hp
      exact hp.1
    · let e : ℤ ≃ {p : ℤ × ℤ | p.1 = p.2} :=
        { toFun := fun k => ⟨(k, k), rfl⟩
          invFun := fun p => p.1.1
          left_inv := fun _ => rfl
          right_inv := fun ⟨⟨_, _⟩, h⟩ => Subtype.ext (Prod.ext rfl h) }
      exact e.hasSum_iff.mp (h1.congr_fun fun k => by simp [e])
  have heqC := hint_hasSum.unique hdiag_hasSum
  rw [intervalIntegral.integral_ofReal] at heqC
  have hparseval : (∫ x in (0 : ℝ)..1, ‖tailFun x‖ ^ 2) = ∑' k : ℤ, ‖tailCoeff k‖ ^ 2 := by
    exact_mod_cast heqC
  rw [hparseval]
  have hpt_le : ∀ k : ℤ, ‖tailCoeff k‖ ^ 2 ≤
      if (K : ℤ) < |k| then 1 / |(k : ℝ)| ^ 2 else 0 := fun k => by
    have hb := hbound k
    split_ifs at hb ⊢
    · calc ‖tailCoeff k‖ ^ 2 ≤ (1 / |(k : ℝ)|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
        _ = 1 / |(k : ℝ)| ^ 2 := by ring
    · have h0 : ‖tailCoeff k‖ = 0 := le_antisymm hb (norm_nonneg _)
      simp [h0]
  have hnat : Summable fun n : ℕ => 1 / (((K + 1 + n : ℕ) : ℝ)) ^ 2 := by
    have h0 : Summable fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2 := by simp
    exact ((summable_nat_add_iff (K + 1)).mpr h0).congr fun n => by congr 2; push_cast; ring
  have hpos_val : ∀ n : ℕ,
      (if (K : ℤ) < |(Int.ofNat (n + (K + 1)))| then
        1 / |((Int.ofNat (n + (K + 1)) : ℤ) : ℝ)| ^ 2 else 0) =
      1 / (((K + 1 + n : ℕ) : ℝ)) ^ 2 := fun n => by
    have hgt : (K : ℤ) < |(Int.ofNat (n + (K + 1)))| := by
      rw [Int.ofNat_eq_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) _)]; omega
    rw [ite_eq_left_iff.mpr fun h => absurd hgt h, Int.ofNat_eq_natCast, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    congr 2; push_cast; ring
  have hneg_val : ∀ n : ℕ,
      (if (K : ℤ) < |(Int.negSucc (n + K))| then
        1 / |((Int.negSucc (n + K) : ℤ) : ℝ)| ^ 2 else 0) =
      1 / (((K + 1 + n : ℕ) : ℝ)) ^ 2 := fun n => by
    have hgt : (K : ℤ) < |(Int.negSucc (n + K))| := by
      rw [Int.negSucc_eq, abs_neg, abs_of_nonneg (by positivity : (0 : ℤ) ≤ ↑(n + K) + 1)]; omega
    rw [ite_eq_left_iff.mpr fun h => absurd hgt h, Int.cast_negSucc, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    congr 2; push_cast; ring
  have hpos : Summable fun n : ℕ =>
      if (K : ℤ) < |(Int.ofNat n)| then 1 / |((Int.ofNat n : ℤ) : ℝ)| ^ 2 else 0 := by
    rw [← summable_nat_add_iff (K + 1)]
    exact hnat.congr fun n => (hpos_val n).symm
  have hneg : Summable fun m : ℕ =>
      if (K : ℤ) < |(Int.negSucc m)| then 1 / |((Int.negSucc m : ℤ) : ℝ)| ^ 2 else 0 := by
    rw [← summable_nat_add_iff K]
    exact hnat.congr fun n => (hneg_val n).symm
  have hdom_summ : Summable fun k : ℤ => if (K : ℤ) < |k| then 1 / |(k : ℝ)| ^ 2 else 0 :=
    summable_int_of_nat_negSucc hpos hneg
  have htsum_bound : (∑' k : ℤ, if (K : ℤ) < |k| then 1 / |(k : ℝ)| ^ 2 else 0) ≤ 4 / (K : ℝ) := by
    rw [tsum_int_eq_nat_add_negSucc hdom_summ]
    have hp_eq :
        (∑' n : ℕ, if (K : ℤ) < |(Int.ofNat n)| then 1 / |((Int.ofNat n : ℤ) : ℝ)| ^ 2 else 0) =
        ∑' n : ℕ, 1 / (((K + 1 + n : ℕ) : ℝ)) ^ 2 := by
      rw [← hpos.sum_add_tsum_nat_add (K + 1)]
      have hzero : (∑ n ∈ Finset.range (K + 1),
          if (K : ℤ) < |(Int.ofNat n)| then 1 / |((Int.ofNat n : ℤ) : ℝ)| ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun n hn => by
          have hlt : n < K + 1 := Finset.mem_range.mp hn
          have hnot : ¬ (K : ℤ) < |(Int.ofNat n)| := by
            rw [Int.ofNat_eq_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) _)]; omega
          exact ite_eq_right_iff.mpr fun h => absurd h hnot
      rw [hzero, zero_add]
      exact tsum_congr hpos_val
    have hn_eq :
        (∑' m : ℕ,
          if (K : ℤ) < |(Int.negSucc m)| then 1 / |((Int.negSucc m : ℤ) : ℝ)| ^ 2 else 0) =
        ∑' n : ℕ, 1 / (((K + 1 + n : ℕ) : ℝ)) ^ 2 := by
      rw [← hneg.sum_add_tsum_nat_add K]
      have hzero : (∑ m ∈ Finset.range K,
          if (K : ℤ) < |(Int.negSucc m)| then 1 / |((Int.negSucc m : ℤ) : ℝ)| ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun m hm => by
          have hlt : m < K := Finset.mem_range.mp hm
          have hnot : ¬ (K : ℤ) < |(Int.negSucc m)| := by
            rw [Int.negSucc_eq, abs_neg, abs_of_nonneg (by positivity : (0 : ℤ) ≤ ↑m + 1)]; omega
          exact ite_eq_right_iff.mpr fun h => absurd h hnot
      rw [hzero, zero_add]
      exact tsum_congr hneg_val
    rw [hp_eq, hn_eq]
    have hle := tsum_inv_sq_tail_le hK
    have h4 : 2 / (K : ℝ) + 2 / (K : ℝ) = 4 / (K : ℝ) := by ring
    linarith only [hle, h4]
  exact (hdiag_summ.tsum_le_tsum hpt_le hdom_summ).trans htsum_bound

private theorem finset_sum_union_le {α : Type*} [DecidableEq α] {s t : Finset α}
    {f : α → ℝ} (hf : ∀ x ∈ s ∪ t, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x :=
    Finset.sum_nonneg fun x hx => hf x (Finset.mem_union_left _ (Finset.mem_inter.mp hx).1)
  linarith

private theorem finset_sum_biUnion_le {α β : Type*} [DecidableEq β] {s : Finset α}
    {t : α → Finset β} {f : β → ℝ} (hf : ∀ x ∈ s.biUnion t, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x :=
      finset_sum_union_le fun x hx => hf x (by simpa [Finset.biUnion_insert] using hx)
    have h2 : ∑ x ∈ s.biUnion t, f x ≤ ∑ b ∈ s, ∑ x ∈ t b, f x :=
      ih fun x hx => hf x (Finset.mem_biUnion.mpr (let ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hx
        ⟨b, Finset.mem_insert_of_mem hb, hxb⟩))
    linarith

/-- **Bourgain–Jitomirskaya (2002) Large Deviation Theorem (Lemma 4)** for the Almost Mathieu
cocycle. If `|E| ≤ B`, `|ω - a/q| < 1/q²` (`gcd(a, q) = 1`), `0 < κ < 1`, `κ² q ≥ 1000`, and
`N ≥ 200 C₀ q / κ²` where `C₀ = log √((B + 2|λ|)² + 2)`, then
`volume.real {x ∈ [0, 1] | |(1/N) log ‖A^{(N)}_{ω, E}(x)‖ - L_N(ω, E)| > κ} ≤ exp (-κ q / 400)`. -/
public theorem ldt_almostMathieu {ω coupling E B : ℝ} (hE : |E| ≤ B)
    {a : ℤ} {q : ℕ} (hcop : Int.gcd a q = 1) (happ : |ω - (a : ℝ) / q| < 1 / ((q : ℝ) ^ 2))
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (hqκ : 1000 ≤ κ ^ 2 * (q : ℝ))
    {N : ℕ}
    (hN : 200 * Real.log (Real.sqrt ((B + 2 * |coupling|) ^ 2 + 2)) * (q : ℝ) / κ ^ 2 ≤ N) :
    volume.real {x ∈ Set.Icc (0 : ℝ) 1 |
        |Real.log ‖almostMathieuCocycle ω coupling x E N‖ / (N : ℝ) -
          lyapunovSum ω coupling E N / (N : ℝ)| > κ} ≤
      Real.exp (-(κ * (q : ℝ)) / 400) := by
  set C₀ : ℝ := Real.log (Real.sqrt ((B + 2 * |coupling|) ^ 2 + 2))
  have hC₀_ge : 1 / 4 ≤ C₀ := by
    have hM : Real.sqrt 2 ≤ Real.sqrt ((B + 2 * |coupling|) ^ 2 + 2) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (B + 2 * |coupling|)])
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
    have hlogsq2 : Real.log (Real.sqrt 2) = Real.log 2 / 2 := Real.log_sqrt (by norm_num)
    have hle := Real.log_le_log (Real.sqrt_pos.mpr (by norm_num)) hM
    linarith only [hlog2, hlogsq2, hle]
  have hC₀_pos : 0 < C₀ := by linarith only [hC₀_ge]
  have hκq_ge : 1000 ≤ κ * (q : ℝ) := by nlinarith only [hκ0, hκ1, hqκ]
  have hq_ge : 1000 ≤ (q : ℝ) := by nlinarith only [hκ0, hκ1, hκq_ge]
  have hq4 : 4 ≤ q := Nat.cast_le.mp (by linarith only [hq_ge] : (4 : ℝ) ≤ (q : ℝ))
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith only [hq_ge]
  have hN_pos : 1 ≤ N := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : 1 ≤ 200 * C₀ * (q : ℝ) / κ ^ 2 := by
        rw [le_div_iff₀ (pow_pos hκ0 2)]; nlinarith only [hC₀_ge, hq_ge, hκ0, hκ1]
      linarith only [this, hN]
    exact_mod_cast h1
  have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨c, hsumm_c, hc0, hck, hhasSum⟩ := exists_fourier_coeffs_log_norm ω coupling E hN_pos
  let uN : ℝ → ℝ := fun x => Real.log ‖almostMathieuCocycle ω coupling x E N‖ / (N : ℝ)
  let LN : ℝ := lyapunovSum ω coupling E N / (N : ℝ)
  let R : ℕ := Nat.ceil (40 * (q : ℝ) / κ)
  have hR_ge : 40 * (q : ℝ) / κ ≤ (R : ℝ) := Nat.le_ceil _
  have hR_le : (R : ℝ) ≤ 40 * (q : ℝ) / κ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hR_4q : 4 * q ≤ R := by
    have : (4 * q : ℝ) ≤ (R : ℝ) := by
      have h1 : 4 * (q : ℝ) ≤ 40 * (q : ℝ) / κ := by
        rw [le_div_iff₀ hκ0]; nlinarith only [hκ0, hκ1, hq_pos]
      linarith only [h1, hR_ge]
    exact_mod_cast this
  have hR1 : 1 ≤ R := by omega
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  let K : ℕ := Nat.ceil (κ⁻¹ ^ 2 * Real.exp (κ * (q : ℝ) / 100))
  have hK_ge : κ⁻¹ ^ 2 * Real.exp (κ * (q : ℝ) / 100) ≤ (K : ℝ) := Nat.le_ceil _
  have hK_le : (K : ℝ) ≤ κ⁻¹ ^ 2 * Real.exp (κ * (q : ℝ) / 100) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hK1 : 1 ≤ K := by
    have h1 : (1 : ℝ) ≤ κ⁻¹ ^ 2 * Real.exp (κ * (q : ℝ) / 100) := by
      have hinv : 1 ≤ κ⁻¹ := (one_le_inv₀ hκ0).mpr hκ1.le
      have hexp : 1 ≤ Real.exp (κ * (q : ℝ) / 100) := Real.one_le_exp (by positivity)
      nlinarith only [hinv, hexp]
    exact_mod_cast (h1.trans hK_ge)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  let F_avg : ℝ → ℝ := fun x =>
    ((R : ℝ) ^ 2)⁻¹ * ∑ j₁ ∈ Finset.range R, ∑ j₂ ∈ Finset.range R,
      uN (x + (((j₁ : ℝ) - (j₂ : ℝ)) * ω))
  -- 1) Shift error `|uN x - F_avg x| ≤ κ / 2`.
  have hshift_err : ∀ x : ℝ, |uN x - F_avg x| ≤ κ / 2 := fun x => by
    have h1 : uN x - F_avg x =
        ((R : ℝ) ^ 2)⁻¹ * ∑ j₁ ∈ Finset.range R, ∑ j₂ ∈ Finset.range R,
          (uN x - uN (x + (((j₁ : ℝ) - (j₂ : ℝ)) * ω))) := by
      dsimp only [F_avg]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [mul_sub, ← mul_assoc, ← mul_assoc]
      have hcancel : ((R : ℝ) ^ 2)⁻¹ * (R : ℝ) * (R : ℝ) = 1 := by field_simp [hR_pos.ne']
      rw [hcancel, one_mul]
    rw [h1, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hR_pos 2))]
    have hterm : ∀ j₁ ∈ Finset.range R, ∀ j₂ ∈ Finset.range R,
        |uN x - uN (x + (((j₁ : ℝ) - (j₂ : ℝ)) * ω))| ≤ 2 * (R : ℝ) * C₀ / (N : ℝ) := by
      intro j₁ hj₁ j₂ hj₂
      have hj₁_lt : j₁ < R := Finset.mem_range.mp hj₁
      have hj₂_lt : j₂ < R := Finset.mem_range.mp hj₂
      dsimp only [uN]
      rw [← sub_div, abs_div, abs_of_pos hN_posR, abs_sub_comm]
      rw [show ((j₁ : ℝ) - (j₂ : ℝ)) * ω = (((j₁ : ℤ) - (j₂ : ℤ) : ℤ) : ℝ) * ω by push_cast; ring]
      have hsh := abs_log_norm_cocycle_shift_le (α := ω) (coupling := coupling)
        hE x N ((j₁ : ℤ) - (j₂ : ℤ))
      have habs_j : |(((j₁ : ℤ) - (j₂ : ℤ) : ℤ) : ℝ)| ≤ (R : ℝ) := by
        rw [abs_le]
        have h1 : (j₁ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hj₁_lt.le
        have h2 : (j₂ : ℝ) ≤ (R : ℝ) := by exact_mod_cast hj₂_lt.le
        push_cast
        constructor <;>
          linarith only [h1, h2, Nat.cast_nonneg (α := ℝ) j₁, Nat.cast_nonneg (α := ℝ) j₂]
      gcongr
      exact hsh.trans (by gcongr)
    have hsum_le : |∑ j₁ ∈ Finset.range R, ∑ j₂ ∈ Finset.range R,
        (uN x - uN (x + (((j₁ : ℝ) - (j₂ : ℝ)) * ω)))| ≤
        (R : ℝ) ^ 2 * (2 * (R : ℝ) * C₀ / (N : ℝ)) := by
      calc |∑ j₁ ∈ Finset.range R, ∑ j₂ ∈ Finset.range R,
              (uN x - uN (x + (((j₁ : ℝ) - (j₂ : ℝ)) * ω)))|
          ≤ ∑ j₁ ∈ Finset.range R, |∑ j₂ ∈ Finset.range R,
              (uN x - uN (x + (((j₁ : ℝ) - (j₂ : ℝ)) * ω)))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j₁ ∈ Finset.range R, ∑ j₂ ∈ Finset.range R,
              |uN x - uN (x + (((j₁ : ℝ) - (j₂ : ℝ)) * ω))| :=
            Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j₁ ∈ Finset.range R, ∑ _j₂ ∈ Finset.range R, (2 * (R : ℝ) * C₀ / (N : ℝ)) :=
            Finset.sum_le_sum fun j₁ hj₁ => Finset.sum_le_sum fun j₂ hj₂ => hterm j₁ hj₁ j₂ hj₂
        _ = (R : ℝ) ^ 2 * (2 * (R : ℝ) * C₀ / (N : ℝ)) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    calc ((R : ℝ) ^ 2)⁻¹ * |∑ j₁ ∈ Finset.range R, ∑ j₂ ∈ Finset.range R,
            (uN x - uN (x + (((j₁ : ℝ) - (j₂ : ℝ)) * ω)))|
        ≤ ((R : ℝ) ^ 2)⁻¹ * ((R : ℝ) ^ 2 * (2 * (R : ℝ) * C₀ / (N : ℝ))) := by gcongr
      _ = 2 * (R : ℝ) * C₀ / (N : ℝ) := by field_simp [hR_pos.ne']
      _ ≤ κ / 2 := by
          rw [div_le_div_iff₀ hN_posR (by norm_num)]
          have hR_ub : (R : ℝ) ≤ 41 * (q : ℝ) / κ := by
            have h1 : (1 : ℝ) ≤ (q : ℝ) / κ := by
              rw [le_div_iff₀ hκ0]; linarith only [hκ1, hq_ge]
            have hsplit : 40 * (q : ℝ) / κ + (q : ℝ) / κ = 41 * (q : ℝ) / κ := by ring
            linarith only [hR_le, h1, hsplit]
          have hN_mul : 200 * C₀ * (q : ℝ) ≤ κ ^ 2 * (N : ℝ) := by
            have h1 := (div_le_iff₀ (pow_pos hκ0 2)).mp hN
            have h2 : (N : ℝ) * κ ^ 2 = κ ^ 2 * (N : ℝ) := by ring
            linarith only [h1, h2]
          have h4 : 2 * (2 * (R : ℝ) * C₀) ≤ 164 * C₀ * (q : ℝ) / κ := by
            have h1 : 4 * (R : ℝ) * C₀ ≤ 4 * (41 * (q : ℝ) / κ) * C₀ := by gcongr
            have h2 : 4 * (41 * (q : ℝ) / κ) * C₀ = 164 * C₀ * (q : ℝ) / κ := by ring
            linarith only [h1, h2]
          have h5 : 164 * C₀ * (q : ℝ) / κ ≤ κ * (N : ℝ) := by
            rw [div_le_iff₀ hκ0]
            have h1 : κ * (N : ℝ) * κ = κ ^ 2 * (N : ℝ) := by ring
            have h2 : 0 ≤ C₀ * (q : ℝ) := mul_nonneg hC₀_pos.le hq_pos.le
            linarith only [hN_mul, h1, h2]
          have h6 : κ * (N : ℝ) = (N : ℝ) * κ := mul_comm _ _
          linarith only [h4, h5, h6]
  -- 2) Exact Fourier decomposition of `F_avg x - LN`.
  have hF_hasSum : ∀ x : ℝ,
      HasSum (fun k : ℤ => (if k = 0 then 0 else c k * (fejerKernel R ((k : ℝ) * ω) : ℂ)) *
          e2pi ((k : ℝ) * x))
        (((F_avg x - LN : ℝ)) : ℂ) := by
    intro x
    have hsum_j : HasSum (fun k : ℤ =>
        c k * ((((R : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ *
          ∑ j₁ ∈ Finset.range R, ∑ j₂ ∈ Finset.range R,
            e2pi (((j₁ : ℝ) - (j₂ : ℝ)) * ((k : ℝ) * ω))) * e2pi ((k : ℝ) * x))
        ((F_avg x : ℝ) : ℂ) := by
      have hterm_j : ∀ j₁ j₂ : ℕ,
          HasSum (fun k : ℤ => c k * e2pi (((j₁ : ℝ) - (j₂ : ℝ)) * ((k : ℝ) * ω)) *
              e2pi ((k : ℝ) * x))
            ((uN (x + (((j₁ : ℝ) - (j₂ : ℝ)) * ω)) : ℝ) : ℂ) := fun j₁ j₂ => by
        refine (hhasSum (x + (((j₁ : ℝ) - (j₂ : ℝ)) * ω))).congr_fun fun k => ?_
        rw [mul_assoc, ← e2pi_add]; congr 2; ring
      have hfin := hasSum_sum (s := Finset.range R) fun j₁ _ =>
        hasSum_sum (s := Finset.range R) fun j₂ _ => hterm_j j₁ j₂
      have hmul := hfin.mul_left ((((R : ℝ) ^ 2 : ℝ) : ℂ)⁻¹)
      have htarget : (((R : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ *
          ∑ j₁ ∈ Finset.range R, ∑ j₂ ∈ Finset.range R,
            ((uN (x + (((j₁ : ℝ) - (j₂ : ℝ)) * ω)) : ℝ) : ℂ) = ((F_avg x : ℝ) : ℂ) := by
        dsimp only [F_avg]; push_cast; rfl
      rw [htarget] at hmul
      refine hmul.congr_fun fun k => ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by ring
    have hF_all : HasSum (fun k : ℤ => c k * (fejerKernel R ((k : ℝ) * ω) : ℂ) * e2pi ((k : ℝ) * x))
        ((F_avg x : ℝ) : ℂ) := by
      refine hsum_j.congr_fun fun k => by rw [fejer_double_sum_e2pi hR1 ((k : ℝ) * ω)]
    have h0_val :
        c 0 * (fejerKernel R (((0 : ℤ) : ℝ) * ω) : ℂ) * e2pi (((0 : ℤ) : ℝ) * x) =
          ((LN : ℝ) : ℂ) := by
      have hfk0 : fejerKernel R 0 = 1 := by unfold fejerKernel; simp [e2pi_zero, hR_pos.ne']
      simp [hc0, hfk0, e2pi_zero, LN]
    have hsub := hF_all.sub (hasSum_ite_eq 0 ((LN : ℝ) : ℂ))
    rw [← Complex.ofReal_sub] at hsub
    refine hsub.congr_fun fun k => ?_
    split_ifs with hk
    · subst hk; rw [h0_val, sub_self, zero_mul]
    · simp
  let midFinset : Finset ℤ := (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0
  let tailCoeff : ℤ → ℂ := fun k =>
    if (K : ℤ) < |k| then c k * (fejerKernel R ((k : ℝ) * ω) : ℂ) else 0
  let tailFun : ℝ → ℂ := fun x => ∑' k : ℤ, tailCoeff k * e2pi ((k : ℝ) * x)
  have hsumm_tail : Summable fun k : ℤ => ‖tailCoeff k‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hsumm_c
    dsimp only [tailCoeff]
    split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fejerKernel_nonneg _ _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (fejerKernel_le_one hR1 _)
    · rw [norm_zero]; exact norm_nonneg _
  have hF_split : ∀ x : ℝ,
      (((F_avg x - LN : ℝ)) : ℂ) =
        (∑ k ∈ midFinset, c k * (fejerKernel R ((k : ℝ) * ω) : ℂ) * e2pi ((k : ℝ) * x)) +
        tailFun x := by
    intro x
    have hmid_sum : HasSum (fun k : ℤ => if k ∈ midFinset then
        c k * (fejerKernel R ((k : ℝ) * ω) : ℂ) * e2pi ((k : ℝ) * x) else 0)
        (∑ k ∈ midFinset, c k * (fejerKernel R ((k : ℝ) * ω) : ℂ) * e2pi ((k : ℝ) * x)) := by
      refine (hasSum_sum (s := midFinset) fun j _ => hasSum_ite_eq j
        (c j * (fejerKernel R ((j : ℝ) * ω) : ℂ) * e2pi ((j : ℝ) * x))).congr_fun fun k => ?_
      simp
    have htail_summ : Summable fun k : ℤ => tailCoeff k * e2pi ((k : ℝ) * x) :=
      (hsumm_tail.congr fun k => by rw [norm_mul, norm_e2pi, mul_one]).of_norm
    refine (hF_hasSum x).unique ((hmid_sum.add htail_summ.hasSum).congr_fun fun k => ?_)
    dsimp only [midFinset, tailCoeff]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hle : |k| ≤ (K : ℤ)
      · have hmem : k ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0 :=
          Finset.mem_erase.mpr ⟨hk0, Finset.mem_Icc.mpr (abs_le.mp hle)⟩
        simp [hk0, hmem, not_lt.mpr hle]
      · have hgt : (K : ℤ) < |k| := not_le.mp hle
        have hnotmem : k ∉ (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0 := fun hm =>
          hle (abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_erase.mp hm).2))
        simp [hk0, hnotmem, hgt]
  -- 3) Deterministic middle-sum bound `≤ 2 κ / 5`.
  have hmid_le : ∀ x : ℝ,
      ‖∑ k ∈ midFinset, c k * (fejerKernel R ((k : ℝ) * ω) : ℂ) * e2pi ((k : ℝ) * x)‖ ≤
        2 * κ / 5 := by
    intro x
    have hsym : ∀ k : ℕ, fejerKernel R (((-(k : ℤ) : ℤ) : ℝ) * ω) =
        fejerKernel R ((k : ℝ) * ω) := fun k => by
      unfold fejerKernel; congr 2
      have hconj : starRingEnd ℂ (∑ j ∈ Finset.range R, e2pi ((j : ℝ) * ((k : ℝ) * ω))) =
          ∑ j ∈ Finset.range R, e2pi ((j : ℝ) * (((-(k : ℤ) : ℤ) : ℝ) * ω)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [conj_e2pi]; congr 1; push_cast; ring
      rw [← hconj, Complex.norm_conj]
    have hnorm_mid :
        ‖∑ k ∈ midFinset, c k * (fejerKernel R ((k : ℝ) * ω) : ℂ) * e2pi ((k : ℝ) * x)‖ ≤
        2 * ∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) * fejerKernel R ((k : ℝ) * ω) := by
      calc ‖∑ k ∈ midFinset, c k * (fejerKernel R ((k : ℝ) * ω) : ℂ) * e2pi ((k : ℝ) * x)‖
          ≤ ∑ k ∈ midFinset, ‖c k * (fejerKernel R ((k : ℝ) * ω) : ℂ) * e2pi ((k : ℝ) * x)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ midFinset, (1 / |(k : ℝ)|) * fejerKernel R ((k : ℝ) * ω) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [norm_mul, norm_mul, norm_e2pi, mul_one, Complex.norm_real,
              Real.norm_of_nonneg (fejerKernel_nonneg _ _)]
            exact mul_le_mul_of_nonneg_right
              (hck k (Finset.mem_erase.mp hk).1) (fejerKernel_nonneg _ _)
        _ = 2 * ∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) * fejerKernel R ((k : ℝ) * ω) := by
            have hpart : midFinset =
                (Finset.Icc 1 K).image (fun n : ℕ => (n : ℤ)) ∪
                (Finset.Icc 1 K).image (fun n : ℕ => -(n : ℤ)) := by
              ext k
              simp only [midFinset, Finset.mem_erase, Finset.mem_Icc, Finset.mem_union,
                Finset.mem_image]
              constructor
              · rintro ⟨hk0, hlo, hhi⟩
                rcases lt_or_gt_of_ne hk0 with hlt | hgt
                · right; refine ⟨(-k).toNat, ⟨by omega, by omega⟩, by omega⟩
                · left; refine ⟨k.toNat, ⟨by omega, by omega⟩, by omega⟩
              · rintro (⟨n, ⟨h1, h2⟩, rfl⟩ | ⟨n, ⟨h1, h2⟩, rfl⟩) <;>
                  refine ⟨by omega, by omega, by omega⟩
            have hdisj : Disjoint ((Finset.Icc 1 K).image (fun n : ℕ => (n : ℤ)))
                ((Finset.Icc 1 K).image (fun n : ℕ => -(n : ℤ))) := by
              rw [Finset.disjoint_left]
              intro k hk1 hk2
              obtain ⟨n₁, hn₁, rfl⟩ := Finset.mem_image.mp hk1
              obtain ⟨n₂, hn₂, h2⟩ := Finset.mem_image.mp hk2
              simp only [Finset.mem_Icc] at hn₁ hn₂; omega
            rw [hpart, Finset.sum_union hdisj,
              Finset.sum_image (fun _ _ _ _ h => Nat.cast_injective h),
              Finset.sum_image (fun _ _ _ _ h => Nat.cast_injective (neg_inj.mp h))]
            have h1 : ∀ n ∈ Finset.Icc 1 K,
                (1 / |((n : ℤ) : ℝ)|) * fejerKernel R (((n : ℤ) : ℝ) * ω) =
                (1 / (n : ℝ)) * fejerKernel R ((n : ℝ) * ω) := fun n _ => by
              simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
            have h2 : ∀ n ∈ Finset.Icc 1 K,
                (1 / |((-(n : ℤ) : ℤ) : ℝ)|) * fejerKernel R (((-(n : ℤ) : ℤ) : ℝ) * ω) =
                (1 / (n : ℝ)) * fejerKernel R ((n : ℝ) * ω) := fun n _ => by
              rw [hsym n, Int.cast_neg, abs_neg, Int.cast_natCast,
                abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
            rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]; ring
    let m : ℕ := q / 2
    have hm_pos : 1 ≤ m := by omega
    have hm_ge : (q : ℝ) / 3 ≤ (m : ℝ) := by
      have : q ≤ 3 * (q / 2) := by omega
      have hR' : (q : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast this
      linarith only [hR']
    have hfirst : (∑ k ∈ Finset.Icc 1 (min K m), (1 / (k : ℝ)) * fejerKernel R ((k : ℝ) * ω)) ≤
        4 * (q : ℝ) / (R : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (min_le_right _ _))
        (fun _ _ _ => mul_nonneg (by positivity) (fejerKernel_nonneg _ _))).trans
        (first_block_fejer_sum_le hq4 hcop happ hR1)
    let L : ℕ := K / m + 1
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have hrest : (∑ k ∈ Finset.Icc (m + 1) K, (1 / (k : ℝ)) * fejerKernel R ((k : ℝ) * ω)) ≤
        (6 / (q : ℝ)) * (1 + Real.log (L : ℝ)) := by
      have hcov : Finset.Icc (m + 1) K ⊆
          (Finset.Icc 1 L).biUnion (fun ℓ => Finset.Ico (ℓ * m + 1) (ℓ * m + 1 + m)) := by
        intro k hk
        simp only [Finset.mem_Icc] at hk
        simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_Ico]
        refine ⟨(k - 1) / m, ⟨?_, ?_⟩, ?_, ?_⟩
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        · have : (k - 1) / m ≤ K / m := Nat.div_le_div_right (by omega)
          dsimp only [L]; omega
        · have hdiv := Nat.div_add_mod (k - 1) m
          have : (k - 1) / m * m ≤ k - 1 := Nat.div_mul_le_self (k - 1) m
          omega
        · have hdiv := Nat.div_add_mod (k - 1) m
          rw [mul_comm] at hdiv
          have hmod := Nat.mod_lt (k - 1) (by omega : 0 < m)
          omega
      calc ∑ k ∈ Finset.Icc (m + 1) K, (1 / (k : ℝ)) * fejerKernel R ((k : ℝ) * ω)
          ≤ ∑ k ∈ (Finset.Icc 1 L).biUnion
              (fun ℓ => Finset.Ico (ℓ * m + 1) (ℓ * m + 1 + m)),
              (1 / (k : ℝ)) * fejerKernel R ((k : ℝ) * ω) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov
              (fun _ _ _ => mul_nonneg (by positivity) (fejerKernel_nonneg _ _))
        _ ≤ ∑ ℓ ∈ Finset.Icc 1 L,
              ∑ k ∈ Finset.Ico (ℓ * m + 1) (ℓ * m + 1 + m),
                (1 / (k : ℝ)) * fejerKernel R ((k : ℝ) * ω) :=
            finset_sum_biUnion_le (fun _ _ => mul_nonneg (by positivity) (fejerKernel_nonneg _ _))
        _ ≤ ∑ ℓ ∈ Finset.Icc 1 L,
              (3 / ((ℓ : ℝ) * (q : ℝ))) *
                ∑ k ∈ Finset.Ico (ℓ * m + 1) (ℓ * m + 1 + m), fejerKernel R ((k : ℝ) * ω) := by
            refine Finset.sum_le_sum fun ℓ hℓ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun k hk => ?_
            have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
            have hℓp : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
            have hk_ge : ℓ * m + 1 ≤ k := (Finset.mem_Ico.mp hk).1
            have hlb : (ℓ : ℝ) * (q : ℝ) / 3 ≤ (k : ℝ) := by
              have h1 : (ℓ : ℝ) * ((q : ℝ) / 3) ≤ (ℓ : ℝ) * (m : ℝ) := by gcongr
              have h2 : ((ℓ * m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
              push_cast at h2; linarith only [h1, h2]
            have hinv : 1 / (k : ℝ) ≤ 3 / ((ℓ : ℝ) * (q : ℝ)) := by
              have hkpos : (0 : ℝ) < (k : ℝ) := by
                have hmul := mul_pos hℓp hq_pos; linarith only [hlb, hmul]
              rw [div_le_div_iff₀ hkpos (by positivity)]; linarith only [hlb]
            exact mul_le_mul_of_nonneg_right hinv (fejerKernel_nonneg _ _)
        _ ≤ ∑ ℓ ∈ Finset.Icc 1 L, (3 / ((ℓ : ℝ) * (q : ℝ))) * 2 := by
            refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
              (block_fejer_sum_le hq4 hcop happ hR_4q (ℓ * m + 1) le_rfl) (by positivity)
        _ = (6 / (q : ℝ)) * ∑ ℓ ∈ Finset.Icc 1 L, (1 : ℝ) / (ℓ : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ => by ring
        _ ≤ (6 / (q : ℝ)) * (1 + Real.log (L : ℝ)) := by
            gcongr; exact harmonic_sum_le_one_add_log hL1
    have hIcc_split : (∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) * fejerKernel R ((k : ℝ) * ω)) ≤
        (∑ k ∈ Finset.Icc 1 (min K m), (1 / (k : ℝ)) * fejerKernel R ((k : ℝ) * ω)) +
        (∑ k ∈ Finset.Icc (m + 1) K, (1 / (k : ℝ)) * fejerKernel R ((k : ℝ) * ω)) := by
      have hsub : Finset.Icc 1 K ⊆ Finset.Icc 1 (min K m) ∪ Finset.Icc (m + 1) K := by
        intro k hk; simp only [Finset.mem_Icc, Finset.mem_union] at hk ⊢; omega
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => mul_nonneg (by positivity) (fejerKernel_nonneg _ _))).trans
        (finset_sum_union_le (fun _ _ => mul_nonneg (by positivity) (fejerKernel_nonneg _ _)))
    have h4qR : 4 * (q : ℝ) / (R : ℝ) ≤ κ / 10 := by
      rw [div_le_div_iff₀ hR_pos (by norm_num)]
      have h1 : 40 * (q : ℝ) ≤ (R : ℝ) * κ := (div_le_iff₀ hκ0).mp hR_ge
      have h2 : (R : ℝ) * κ = κ * (R : ℝ) := mul_comm _ _
      linarith only [h1, h2]
    have hL_le : (L : ℝ) ≤ (K : ℝ) := by
      have : K / m + 1 ≤ K := by
        have hm2 : 2 ≤ m := by omega
        have hK2 : 2 ≤ K := by
          have : (2 : ℝ) ≤ κ⁻¹ ^ 2 * Real.exp (κ * (q : ℝ) / 100) := by
            have hinv : 1 ≤ κ⁻¹ := (one_le_inv₀ hκ0).mpr hκ1.le
            have hexp : 2 ≤ Real.exp (κ * (q : ℝ) / 100) := by
              have h1 := Real.add_one_le_exp (κ * (q : ℝ) / 100)
              linarith only [h1, hκq_ge]
            nlinarith only [hinv, hexp]
          exact_mod_cast (this.trans hK_ge)
        have hdiv : K / m ≤ K / 2 := Nat.div_le_div_left hm2 (by norm_num)
        omega
      exact_mod_cast this
    have hlogK_le : Real.log (K : ℝ) ≤ κ * (q : ℝ) / 70 := by
      have hK_ub2 : (K : ℝ) ≤ 2 * κ⁻¹ ^ 2 * Real.exp (κ * (q : ℝ) / 100) := by
        have h1 : (1 : ℝ) ≤ κ⁻¹ ^ 2 * Real.exp (κ * (q : ℝ) / 100) := by
          have hinv : 1 ≤ κ⁻¹ := (one_le_inv₀ hκ0).mpr hκ1.le
          have hexp : 1 ≤ Real.exp (κ * (q : ℝ) / 100) := Real.one_le_exp (by positivity)
          nlinarith only [hinv, hexp]
        linarith only [hK_le, h1]
      have hlog1 := Real.log_le_log hK_pos hK_ub2
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul (by norm_num) (pow_ne_zero 2 (inv_ne_zero hκ0.ne')),
        Real.log_pow, Real.log_inv, Real.log_exp] at hlog1
      push_cast at hlog1
      have hlog_inv : -Real.log κ ≤ κ⁻¹ := by
        have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hκ0)
        rw [Real.log_inv] at h
        linarith only [h]
      have hlog2 : Real.log 2 ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith only [h]
      have hκinv_le : κ⁻¹ ≤ κ * (q : ℝ) / 1000 := by
        rw [inv_le_iff_one_le_mul₀ hκ0]
        have h1 : κ * (κ * (q : ℝ) / 1000) = κ ^ 2 * (q : ℝ) / 1000 := by ring
        linarith only [hqκ, h1]
      have h1_le : (1 : ℝ) ≤ κ * (q : ℝ) / 1000 := by linarith only [hκq_ge]
      linarith only [hlog1, hlog_inv, hlog2, hκinv_le, h1_le]
    have hrest_le : (6 / (q : ℝ)) * (1 + Real.log (L : ℝ)) ≤ κ / 10 := by
      have hlogL : Real.log (L : ℝ) ≤ κ * (q : ℝ) / 70 :=
        (Real.log_le_log (by positivity) hL_le).trans hlogK_le
      have h1_le : (1 : ℝ) ≤ κ * (q : ℝ) / 1000 := by linarith only [hκq_ge]
      calc (6 / (q : ℝ)) * (1 + Real.log (L : ℝ))
          ≤ (6 / (q : ℝ)) * (κ * (q : ℝ) / 1000 + κ * (q : ℝ) / 70) := by gcongr
        _ = 6 * (1 / 1000 + 1 / 70) * κ := by field_simp [hq_pos.ne']
        _ ≤ κ / 10 := by linarith only [hκ0]
    calc ‖∑ k ∈ midFinset, c k * (fejerKernel R ((k : ℝ) * ω) : ℂ) * e2pi ((k : ℝ) * x)‖
        ≤ 2 * ∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) * fejerKernel R ((k : ℝ) * ω) := hnorm_mid
      _ ≤ 2 * (κ / 10 + κ / 10) := by linarith only [hIcc_split, hfirst, hrest, h4qR, hrest_le]
      _ = 2 * κ / 5 := by ring
  -- 4) Tail `L²` Parseval bound + Chebyshev inequality.
  have htail_cont : Continuous tailFun :=
    continuous_tsum (fun _ => continuous_const.mul (Continuous.cexp (by fun_prop)))
      hsumm_tail (fun _ _ => by rw [norm_mul, norm_e2pi, mul_one])
  have htail_L2 : (∫ x in (0 : ℝ)..1, ‖tailFun x‖ ^ 2) ≤ 4 / (K : ℝ) :=
    tail_L2_le hsumm_tail hK1 fun k => by
      dsimp only [tailCoeff]
      split_ifs with hk
      · have hk0 : k ≠ 0 := by intro h0; subst h0; simp at hk; omega
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fejerKernel_nonneg _ _)]
        exact (mul_le_of_le_one_right (norm_nonneg _) (fejerKernel_le_one hR1 _)).trans (hck k hk0)
      · simp
  let Bad : Set ℝ := {x ∈ Set.Icc (0 : ℝ) 1 | |uN x - LN| > κ}
  have hBad_meas : MeasurableSet Bad := by
    have huN_cont : Continuous uN :=
      (continuous_log_norm_almostMathieuCocycle ω coupling E N).div_const _
    exact measurableSet_Icc.inter
      (isOpen_lt continuous_const (huN_cont.sub continuous_const).abs).measurableSet
  have hBad_tail : ∀ x ∈ Bad, (κ / 10) ^ 2 ≤ ‖tailFun x‖ ^ 2 := by
    intro x hx
    have hF_gt : κ / 2 < |F_avg x - LN| := by
      have htri : |uN x - LN| ≤ |uN x - F_avg x| + |F_avg x - LN| := abs_sub_le _ _ _
      linarith only [htri, hx.2, hshift_err x]
    have hnorm_F : ‖(((F_avg x - LN : ℝ)) : ℂ)‖ = |F_avg x - LN| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have hsplit_le : ‖(((F_avg x - LN : ℝ)) : ℂ)‖ ≤ 2 * κ / 5 + ‖tailFun x‖ := by
      rw [hF_split x]
      exact (norm_add_le _ _).trans (by gcongr; exact hmid_le x)
    exact pow_le_pow_left₀ (by positivity)
      (by linarith only [hF_gt, hnorm_F, hsplit_le] : κ / 10 ≤ ‖tailFun x‖) 2
  have hcheb : (κ / 10) ^ 2 * volume.real Bad ≤ ∫ x in (0 : ℝ)..1, ‖tailFun x‖ ^ 2 := by
    have hset_int : ∫ x in (0 : ℝ)..1, ‖tailFun x‖ ^ 2 =
        ∫ x in Set.Icc (0 : ℝ) 1, ‖tailFun x‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [hset_int]
    have hint_Icc : IntegrableOn (fun x => ‖tailFun x‖ ^ 2) (Set.Icc (0 : ℝ) 1) volume :=
      (htail_cont.norm.pow 2).continuousOn.integrableOn_Icc
    have hBad_sub : Bad ⊆ Set.Icc (0 : ℝ) 1 := fun _ h => h.1
    have h1 : (κ / 10) ^ 2 * volume.real Bad = ∫ _x in Bad, (κ / 10) ^ 2 := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
    rw [h1]
    calc ∫ _x in Bad, (κ / 10) ^ 2
        ≤ ∫ x in Bad, ‖tailFun x‖ ^ 2 :=
          MeasureTheory.setIntegral_mono_on (integrableOn_const (by
            have hfin : volume (Set.Icc (0 : ℝ) 1) < ⊤ := by simp
            exact (lt_of_le_of_lt (measure_mono hBad_sub) hfin).ne))
            (hint_Icc.mono_set hBad_sub) hBad_meas hBad_tail
      _ ≤ ∫ x in Set.Icc (0 : ℝ) 1, ‖tailFun x‖ ^ 2 :=
          MeasureTheory.setIntegral_mono_set hint_Icc
            (Filter.Eventually.of_forall fun _ => sq_nonneg _)
            (Filter.Eventually.of_forall hBad_sub)
  have hvol_le : volume.real Bad ≤ 400 / (κ ^ 2 * (K : ℝ)) := by
    have h1 : (κ / 10) ^ 2 * volume.real Bad ≤ 4 / (K : ℝ) := hcheb.trans htail_L2
    rw [le_div_iff₀ (by positivity)]
    have h2 : (κ / 10) ^ 2 * volume.real Bad * (K : ℝ) ≤ 4 := by
      have := mul_le_mul_of_nonneg_right h1 hK_pos.le
      rwa [div_mul_cancel₀ _ hK_pos.ne'] at this
    have h3 : volume.real Bad * (κ ^ 2 * (K : ℝ)) =
        100 * ((κ / 10) ^ 2 * volume.real Bad * (K : ℝ)) := by ring
    linarith only [h2, h3]
  have h400_exp : 400 / (κ ^ 2 * (K : ℝ)) ≤ Real.exp (-(κ * (q : ℝ)) / 400) := by
    have hκ2K : Real.exp (κ * (q : ℝ) / 100) ≤ κ ^ 2 * (K : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hK_ge (pow_nonneg hκ0.le 2)
      have h2 : κ ^ 2 * (κ⁻¹ ^ 2 * Real.exp (κ * (q : ℝ) / 100)) =
          Real.exp (κ * (q : ℝ) / 100) := by field_simp [hκ0.ne']
      linarith only [h1, h2]
    have hstep1 : 400 / (κ ^ 2 * (K : ℝ)) ≤ 400 * Real.exp (-(κ * (q : ℝ)) / 100) := by
      rw [div_le_iff₀ (by positivity), mul_assoc, neg_div]
      calc (400 : ℝ) = 400 * (Real.exp (-(κ * (q : ℝ) / 100)) * Real.exp (κ * (q : ℝ) / 100)) := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ 400 * (Real.exp (-(κ * (q : ℝ) / 100)) * (κ ^ 2 * (K : ℝ))) := by gcongr
    have h400 : (400 : ℝ) ≤ Real.exp (3 * (κ * (q : ℝ)) / 400) := by
      have h7 : (7 : ℝ) ≤ 3 * (κ * (q : ℝ)) / 400 := by linarith only [hκq_ge]
      have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
        have := Real.exp_one_gt_d9; linarith only [this]
      have he7 : (400 : ℝ) ≤ Real.exp 7 := by
        have hpow : ((5 / 2 : ℝ) ^ 7) ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) he1 7
        rw [← Real.exp_nat_mul] at hpow
        norm_num at hpow
        linarith only [hpow]
      exact he7.trans (Real.exp_le_exp.mpr h7)
    calc 400 / (κ ^ 2 * (K : ℝ))
        ≤ 400 * Real.exp (-(κ * (q : ℝ)) / 100) := hstep1
      _ ≤ Real.exp (3 * (κ * (q : ℝ)) / 400) * Real.exp (-(κ * (q : ℝ)) / 100) := by gcongr
      _ = Real.exp (-(κ * (q : ℝ)) / 400) := by rw [← Real.exp_add]; congr 1; ring
  exact hvol_le.trans h400_exp

end LargeDeviations

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAvalanche
