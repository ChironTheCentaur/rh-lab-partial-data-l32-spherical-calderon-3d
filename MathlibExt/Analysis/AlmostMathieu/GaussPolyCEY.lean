/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import MathlibExt.Analysis.AlmostMathieu.ChambersAubry

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gauss Polynomials and the Choi–Elliott–Yui Rational Gap Lower Bound

Following Choi–Elliott–Yui (*Invent. Math.* 99 (1990), 225–246), this module proves an explicit
exponential lower bound on the spacing between all distinct eigenvalues of the extreme rational
Floquet matrix `floquetMatrix q p λ (ceyTheta q) (ceyKappa q)` of the almost Mathieu operator:

* For `q` odd or `q ≡ 2 (mod 4)`, `(ceyTheta q, ceyKappa q) = (0, 0)` (`H₊`, corresponding to
  `Q(E) = 2λ^q + 2`).
* For `q ≡ 0 (mod 4)`, `(ceyTheta q, ceyKappa q) = (1/(2q), 1/(2q))` (`H₋`, corresponding to
  `Q(E) = -(2λ^q + 2)`).

In both cases, for every `q ≥ 2`, `p.Coprime q`, and `λ > 0`, any two distinct eigenvalues
`γ_i, γ_j` (`i ≠ j`) of `H_*` satisfy

`|γ_i - γ_j| ≥ 2 * λ ^ ((q - 1) / 2) / (4 + 4 * λ) ^ (q - 2)`.

## Proof outline

1. **Gauss polynomials (`qBinom`):** Define `qBinom ζ n k` by the `q`-Pascal recurrence, establish
   the alternate recurrence, inversion `qBinom ζ⁻¹ n k = (ζ ^ (k * (n - k)))⁻¹ * qBinom ζ n k`,
   the product identity `∏_{j=1}^k (1 - ζ^j) * qBinom ζ n k = ∏_{j=1}^k (1 - ζ^{n - k + j})`,
   exact unit modulus for primitive `q`-th roots `ζ = rootPow p q 1` at `(2m, m)` (`q = 2m + 1`)
   and `(2m - 1, m - 1)` (`q = 2m`), and the noncommutative `q`-binomial theorem for
   `A * B = ζ • (B * A)`.
2. **Clock–shift Weyl algebra (`weyl`):** Express `floquetMatrix q p λ θ κ` as a 4-term linear
   combination of unitary Weyl matrices `weyl q p b a` obeying
   `weyl q p b₁ a₁ * weyl q p b₂ a₂ = rootPowZ p q (a₁ * b₂) • weyl q p (b₁ + b₂) (a₁ + a₂)` and
   trace orthogonality `tr((weyl b₀ a₀)ᴴ * weyl b a) = q` iff `q ∣ (a - a₀)` and `q ∣ (b - b₀)`.
3. **Word-length projection:** Expanding `H^d` over step words `Fin d → Fin 4`, any term with
   `d < q - 1` has zero trace against `(weyl b_* a_*)ᴴ`, while for `d = q - 1` only shortest
   non-backtracking paths survive, reducing the trace to a single `q`-binomial coefficient
   (odd `q`) or a constructive pair of two `q`-binomial coefficients (even `q`).
4. **Frobenius Cauchy–Schwarz:** For any monic degree-`(q - 1)` real polynomial `f`,
   `‖tr(Wᴴ * f(H_*))‖ ≤ q * max_k |f(γ_k)|`. Choosing `f` with a root at the midpoint of `γ_a, γ_b`
   and all other eigenvalues yields the Choi–Elliott–Yui exponential gap lower bound.
-/

set_option autoImplicit false

@[expose] public section

open Complex Matrix

namespace MathlibExt.Analysis.AlmostMathieu

/-! ## Section 1: Gauss polynomials (`q`-binomial coefficients) -/

/-- The Gauss (`q`-binomial) polynomial `[n choose k]_ζ`, defined by the `q`-Pascal recurrence
`[n + 1 choose k + 1]_ζ = ζ ^ (k + 1) * [n choose k + 1]_ζ + [n choose k]_ζ`. -/
def qBinom (ζ : ℂ) : ℕ → ℕ → ℂ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => ζ ^ (k + 1) * qBinom ζ n (k + 1) + qBinom ζ n k

@[simp]
theorem qBinom_zero_right (ζ : ℂ) (n : ℕ) : qBinom ζ n 0 = 1 := by
  cases n <;> rfl

theorem qBinom_eq_zero_of_lt (ζ : ℂ) {n k : ℕ} (h : n < k) : qBinom ζ n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [qBinom, ih (by omega : n < k + 1), ih (by omega : n < k), mul_zero, add_zero]

@[simp]
theorem qBinom_self (ζ : ℂ) (n : ℕ) : qBinom ζ n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [qBinom, qBinom_eq_zero_of_lt ζ (Nat.lt_succ_self n), ih, mul_zero, zero_add]

/-- Alternate `q`-Pascal recurrence:
`[n + 1 choose k + 1]_ζ = [n choose k + 1]_ζ + ζ ^ (n - k) * [n choose k]_ζ` for `k ≤ n`. -/
theorem qBinom_succ_succ_alt (ζ : ℂ) {n k : ℕ} (hk : k ≤ n) :
    qBinom ζ (n + 1) (k + 1) = qBinom ζ n (k + 1) + ζ ^ (n - k) * qBinom ζ n k := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp [qBinom]
  | succ n ih =>
    cases k with
    | zero =>
      change ζ ^ 1 * qBinom ζ (n + 1) 1 + 1 =
        qBinom ζ (n + 1) 1 + ζ ^ (n + 1) * qBinom ζ (n + 1) 0
      have h1 : qBinom ζ (n + 1) 1 = qBinom ζ n 1 + ζ ^ n * qBinom ζ n 0 := ih (Nat.zero_le n)
      have h2 : qBinom ζ (n + 1) 1 = ζ ^ 1 * qBinom ζ n 1 + qBinom ζ n 0 := rfl
      simp only [qBinom_zero_right, mul_one] at h1 h2 ⊢
      linear_combination ζ * h1 - h2
    | succ k =>
      by_cases hkn : k + 1 ≤ n
      · have h1 := ih hkn
        have h2 := ih (by omega : k ≤ n)
        change ζ ^ (k + 2) * qBinom ζ (n + 1) (k + 2) + qBinom ζ (n + 1) (k + 1) =
          qBinom ζ (n + 1) (k + 2) + ζ ^ (n + 1 - (k + 1)) * qBinom ζ (n + 1) (k + 1)
        have hsub : n + 1 - (k + 1) = n - k := by omega
        have hexp : k + 2 + (n - (k + 1)) = (n - k) + (k + 1) := by omega
        rw [hsub]
        conv_lhs => rw [h1, h2]
        conv_rhs => rw [show qBinom ζ (n + 1) (k + 2) =
            ζ ^ (k + 2) * qBinom ζ n (k + 2) + qBinom ζ n (k + 1) from rfl,
          show qBinom ζ (n + 1) (k + 1) =
            ζ ^ (k + 1) * qBinom ζ n (k + 1) + qBinom ζ n k from rfl]
        have hpow : ζ ^ (k + 2) * ζ ^ (n - (k + 1)) = ζ ^ (n - k) * ζ ^ (k + 1) := by
          rw [← pow_add, ← pow_add, hexp]
        linear_combination (qBinom ζ n (k + 1)) * hpow
      · have hkeq : k = n := by omega
        subst k
        simp only [qBinom_self, Nat.sub_self, pow_zero, one_mul]
        rw [qBinom_eq_zero_of_lt ζ (Nat.lt_succ_self (n + 1)), zero_add]

/-- Inversion identity for Gauss polynomials:
`[n choose k]_{ζ⁻¹} = (ζ ^ (k * (n - k)))⁻¹ * [n choose k]_ζ` for `ζ ≠ 0` and `k ≤ n`. -/
theorem qBinom_inv {ζ : ℂ} (hζ : ζ ≠ 0) {n k : ℕ} (hk : k ≤ n) :
    qBinom ζ⁻¹ n k = (ζ ^ (k * (n - k)))⁻¹ * qBinom ζ n k := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp [qBinom]
  | succ n ih =>
    cases k with
    | zero => simp [qBinom]
    | succ k =>
      by_cases hkn : k + 1 ≤ n
      · change (ζ⁻¹) ^ (k + 1) * qBinom ζ⁻¹ n (k + 1) + qBinom ζ⁻¹ n k =
          (ζ ^ ((k + 1) * (n + 1 - (k + 1))))⁻¹ * qBinom ζ (n + 1) (k + 1)
        rw [ih hkn, ih (by omega : k ≤ n), qBinom_succ_succ_alt ζ (by omega : k ≤ n)]
        have hsub1 : n + 1 - (k + 1) = n - k := by omega
        have he1 : (k + 1) + (k + 1) * (n - (k + 1)) = (k + 1) * (n - k) := by
          have : 1 + (n - (k + 1)) = n - k := by omega
          calc (k + 1) + (k + 1) * (n - (k + 1))
              = (k + 1) * (1 + (n - (k + 1))) := by ring
            _ = (k + 1) * (n - k) := by rw [this]
        have he2 : (k + 1) * (n - k) = (n - k) + k * (n - k) := by ring
        rw [hsub1]
        have hp1 : (ζ⁻¹) ^ (k + 1) * (ζ ^ ((k + 1) * (n - (k + 1))))⁻¹ =
            (ζ ^ ((k + 1) * (n - k)))⁻¹ := by
          rw [inv_pow, ← mul_inv, ← pow_add, he1]
        have hp2 : (ζ ^ ((k + 1) * (n - k)))⁻¹ * ζ ^ (n - k) = (ζ ^ (k * (n - k)))⁻¹ := by
          rw [he2, pow_add, mul_inv, mul_comm (ζ ^ (n - k))⁻¹, mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero _ hζ), mul_one]
        linear_combination (qBinom ζ n (k + 1)) * hp1 - (qBinom ζ n k) * hp2
      · have hkeq : k = n := by omega
        subst k
        simp

/-- Closed product formula for Gauss polynomials:
`(∏_{j=0}^{k-1} (1 - ζ^{j+1})) * [n choose k]_ζ = ∏_{j=0}^{k-1} (1 - ζ^{n - k + j + 1})`. -/
theorem prod_one_sub_mul_qBinom (ζ : ℂ) {n k : ℕ} (hk : k ≤ n) :
    (∏ j ∈ Finset.range k, (1 - ζ ^ (j + 1))) * qBinom ζ n k =
      ∏ j ∈ Finset.range k, (1 - ζ ^ (n - k + j + 1)) := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      by_cases hkn : k + 1 ≤ n
      · change (∏ j ∈ Finset.range (k + 1), (1 - ζ ^ (j + 1))) *
            (ζ ^ (k + 1) * qBinom ζ n (k + 1) + qBinom ζ n k) =
          ∏ j ∈ Finset.range (k + 1), (1 - ζ ^ (n + 1 - (k + 1) + j + 1))
        rw [mul_add, ← mul_assoc, mul_comm _ (ζ ^ (k + 1)), mul_assoc, ih hkn]
        rw [Finset.prod_range_succ (fun j => 1 - ζ ^ (j + 1)) k, mul_right_comm,
          ih (by omega : k ≤ n)]
        have hshift : ∏ j ∈ Finset.range (k + 1), (1 - ζ ^ (n - (k + 1) + j + 1)) =
            (1 - ζ ^ (n - k)) * ∏ j ∈ Finset.range k, (1 - ζ ^ (n - k + j + 1)) := by
          rw [Finset.prod_range_succ', mul_comm]
          congr 1
          · congr 2; omega
          · refine Finset.prod_congr rfl fun j _ => ?_
            congr 2; omega
        rw [hshift]
        have hrhs : ∏ j ∈ Finset.range (k + 1), (1 - ζ ^ (n + 1 - (k + 1) + j + 1)) =
            (1 - ζ ^ (n + 1)) * ∏ j ∈ Finset.range k, (1 - ζ ^ (n - k + j + 1)) := by
          rw [Finset.prod_range_succ, mul_comm]
          congr 1
          · congr 2; omega
          · refine Finset.prod_congr rfl fun j _ => ?_
            congr 2; omega
        rw [hrhs]
        have hpow : ζ ^ (k + 1) * ζ ^ (n - k) = ζ ^ (n + 1) := by
          rw [← pow_add]; congr 1; omega
        linear_combination -(∏ j ∈ Finset.range k, (1 - ζ ^ (n - k + j + 1))) * hpow
      · have hkeq : k = n := by omega
        subst k
        simp

/-- **Noncommutative `q`-binomial theorem:** if `A * B = ζ • (B * A)` in a `ℂ`-algebra `R`, then
`(A + B) ^ n = ∑ k ∈ range (n + 1), qBinom ζ n k • (B ^ k * A ^ (n - k))`. -/
theorem add_pow_of_qComm {R : Type*} [Ring R] [Algebra ℂ R] {ζ : ℂ} {A B : R}
    (hAB : A * B = ζ • (B * A)) (n : ℕ) :
    (A + B) ^ n = ∑ k ∈ Finset.range (n + 1), qBinom ζ n k • (B ^ k * A ^ (n - k)) := by
  have hAB_pow : ∀ k : ℕ, A * B ^ k = (ζ ^ k) • (B ^ k * A) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mul_assoc, hAB, smul_mul_assoc, mul_assoc, ih, mul_smul_comm, smul_smul,
        ← pow_succ', mul_assoc]
  induction n with
  | zero => simp [qBinom]
  | succ n ih =>
    rw [pow_succ', ih, add_mul, Finset.mul_sum, Finset.mul_sum]
    have hA : ∑ k ∈ Finset.range (n + 1), A * (qBinom ζ n k • (B ^ k * A ^ (n - k))) =
        ∑ k ∈ Finset.range (n + 2),
          (ζ ^ k * qBinom ζ n k) • (B ^ k * A ^ (n + 1 - k)) := by
      conv_rhs => rw [Finset.sum_range_succ]
      rw [qBinom_eq_zero_of_lt ζ (Nat.lt_succ_self n), mul_zero, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [mul_smul_comm, ← mul_assoc, hAB_pow k, smul_mul_assoc, smul_smul, mul_comm (qBinom ζ n k),
        mul_assoc, ← pow_succ', show n - k + 1 = n + 1 - k by omega]
    have hB : ∑ k ∈ Finset.range (n + 1), B * (qBinom ζ n k • (B ^ k * A ^ (n - k))) =
        ∑ k ∈ Finset.range (n + 2),
          (if k = 0 then (0 : ℂ) else qBinom ζ n (k - 1)) • (B ^ k * A ^ (n + 1 - k)) := by
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [ite_true, zero_smul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ite_false, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_smul_comm, ← mul_assoc, ← pow_succ', Nat.add_sub_add_right]
    rw [hA, hB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← add_smul]
    congr 1
    cases k with
    | zero => simp [qBinom]
    | succ k => simp [qBinom]

/-! ## Section 2: Unit-modulus Gauss polynomial bounds for primitive roots of unity -/

private theorem rootPow_one_pow (p q k : ℕ) : (rootPow p q 1) ^ k = rootPow p q k := by
  rw [rootPow, rootPow, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem norm_rootPow (p q k : ℕ) : ‖rootPow p q k‖ = 1 := by
  rw [rootPow]
  have harg : 2 * (Real.pi : ℂ) * I * ((p : ℂ) * (k : ℂ) / (q : ℂ)) =
      (((2 * Real.pi * ((p : ℝ) * (k : ℝ) / (q : ℝ)) : ℝ) : ℂ) * I) := by
    push_cast; ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem rootPow_one_pow_ne_one {p q k : ℕ} (hpq : p.Coprime q)
    (hk1 : 1 ≤ k) (hkq : k < q) : (rootPow p q 1) ^ k ≠ 1 := by
  rw [rootPow_one_pow, rootPow]
  intro h1
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have h1 : (p : ℂ) * (k : ℂ) = (n : ℂ) * (q : ℂ) := by
    have h2πI : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have h' : (p : ℂ) * (k : ℂ) / (q : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ h2πI
      linear_combination hn
    exact (div_eq_iff hq0).mp h'
  have h2 : (p : ℤ) * (k : ℤ) = n * (q : ℤ) := by exact_mod_cast h1
  have hdvd : (q : ℤ) ∣ (k : ℤ) :=
    (Nat.isCoprime_iff_coprime.2 hpq.symm).dvd_of_dvd_mul_left ⟨n, by rw [h2, mul_comm]⟩
  have hdvdN : q ∣ k := Int.ofNat_dvd.mp hdvd
  exact absurd (Nat.le_of_dvd (by omega) hdvdN) (by omega)

private theorem norm_one_sub_rootPow_sub {p q k : ℕ} (hq : q ≠ 0) (hk : k ≤ q) :
    ‖1 - (rootPow p q 1) ^ (q - k)‖ = ‖1 - (rootPow p q 1) ^ k‖ := by
  have hqpow : (rootPow p q 1) ^ q = 1 := by
    rw [rootPow_one_pow]
    simpa [mul_one] using rootPow_mul_q p q 1 hq
  have hmul : (rootPow p q 1) ^ (q - k) * (rootPow p q 1) ^ k = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hk, hqpow]
  have hid : 1 - (rootPow p q 1) ^ (q - k) =
      -((rootPow p q 1) ^ (q - k)) * (1 - (rootPow p q 1) ^ k) := by
    linear_combination -hmul
  rw [hid, norm_mul, norm_neg, norm_pow, norm_rootPow, one_pow, one_mul]

/-- For odd `q = 2m + 1` and `p.Coprime q`, `‖[2m choose m]_ζ‖ = 1` where `ζ = rootPow p q 1`. -/
theorem norm_qBinom_odd {p q m : ℕ} (hq : q = 2 * m + 1) (hpq : p.Coprime q) :
    ‖qBinom (rootPow p q 1) (2 * m) m‖ = 1 := by
  set ζ : ℂ := rootPow p q 1
  have hq0 : q ≠ 0 := by omega
  have hprod := congrArg norm (prod_one_sub_mul_qBinom ζ (n := 2 * m) (k := m) (by omega))
  simp only [norm_mul, norm_prod] at hprod
  have heq_prod : ∏ j ∈ Finset.range m, ‖1 - ζ ^ (2 * m - m + j + 1)‖ =
      ∏ j ∈ Finset.range m, ‖1 - ζ ^ (j + 1)‖ := by
    refine Finset.prod_bij (fun j _ => m - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_range] at hj₁ hj₂; omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      refine ⟨m - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      simp only [Finset.mem_range] at hj
      have hexp : 2 * m - m + j + 1 = q - (m - 1 - j + 1) := by omega
      rw [hexp]
      exact norm_one_sub_rootPow_sub hq0 (by omega)
  rw [heq_prod] at hprod
  have hpos : (∏ j ∈ Finset.range m, ‖1 - ζ ^ (j + 1)‖) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    simp only [Finset.mem_range] at hj
    rw [norm_ne_zero_iff, sub_ne_zero]
    exact (rootPow_one_pow_ne_one hpq (by omega) (by omega)).symm
  exact mul_left_cancel₀ hpos (by simpa using hprod)

/-- For even `q = 2m` (`m ≥ 1`) and `p.Coprime q`, `‖[2m - 1 choose m - 1]_ζ‖ = 1` where
`ζ = rootPow p q 1`. -/
theorem norm_qBinom_even {p q m : ℕ} (hm : 1 ≤ m) (hq : q = 2 * m) (hpq : p.Coprime q) :
    ‖qBinom (rootPow p q 1) (2 * m - 1) (m - 1)‖ = 1 := by
  set ζ : ℂ := rootPow p q 1
  have hq0 : q ≠ 0 := by omega
  have hprod := congrArg norm (prod_one_sub_mul_qBinom ζ (n := 2 * m - 1) (k := m - 1) (by omega))
  simp only [norm_mul, norm_prod] at hprod
  have heq_prod : ∏ j ∈ Finset.range (m - 1), ‖1 - ζ ^ (2 * m - 1 - (m - 1) + j + 1)‖ =
      ∏ j ∈ Finset.range (m - 1), ‖1 - ζ ^ (j + 1)‖ := by
    refine Finset.prod_bij (fun j _ => m - 2 - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_range] at hj₁ hj₂; omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      refine ⟨m - 2 - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      simp only [Finset.mem_range] at hj
      have hexp : 2 * m - 1 - (m - 1) + j + 1 = q - (m - 2 - j + 1) := by omega
      rw [hexp]
      exact norm_one_sub_rootPow_sub hq0 (by omega)
  rw [heq_prod] at hprod
  have hpos : (∏ j ∈ Finset.range (m - 1), ‖1 - ζ ^ (j + 1)‖) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    simp only [Finset.mem_range] at hj
    rw [norm_ne_zero_iff, sub_ne_zero]
    exact (rootPow_one_pow_ne_one hpq (by omega) (by omega)).symm
  exact mul_left_cancel₀ hpos (by simpa using hprod)

/-! ## Section 3: Clock–shift Weyl matrices and trace orthogonality -/

/-- Integer-exponent root of unity `exp(2π i p n / q)`. -/
noncomputable def rootPowZ (p q : ℕ) (n : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * I * ((p : ℂ) * (n : ℂ) / (q : ℂ)))

private theorem rootPowZ_zero (p q : ℕ) : rootPowZ p q 0 = 1 := by
  simp [rootPowZ]

private theorem rootPowZ_add (p q : ℕ) (m n : ℤ) :
    rootPowZ p q (m + n) = rootPowZ p q m * rootPowZ p q n := by
  rw [rootPowZ, rootPowZ, rootPowZ, ← Complex.exp_add]
  congr 1; push_cast; ring

private theorem rootPowZ_neg (p q : ℕ) (n : ℤ) :
    rootPowZ p q (-n) = (rootPowZ p q n)⁻¹ := by
  rw [rootPowZ, rootPowZ, ← Complex.exp_neg]
  congr 1; push_cast; ring

private theorem star_rootPowZ (p q : ℕ) (n : ℤ) :
    star (rootPowZ p q n) = rootPowZ p q (-n) := by
  rw [rootPowZ, rootPowZ, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast,
    map_ofNat, Int.cast_neg, map_intCast]
  ring

private theorem rootPowZ_natCast (p q n : ℕ) : rootPowZ p q (n : ℤ) = rootPow p q n := by
  simp [rootPowZ, rootPow]

private theorem rootPowZ_add_mul_q (p q : ℕ) (hq : q ≠ 0) (n t : ℤ) :
    rootPowZ p q (n + t * (q : ℤ)) = rootPowZ p q n := by
  rw [rootPowZ_add, show rootPowZ p q (t * (q : ℤ)) = 1 from by
    rw [rootPowZ, Complex.exp_eq_one_iff]
    refine ⟨(p : ℤ) * t, ?_⟩
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq
    push_cast; field_simp]
  rw [mul_one]

private theorem rootPowZ_congr (p q : ℕ) (hq : q ≠ 0) {m n : ℤ} (h : (q : ℤ) ∣ m - n) :
    rootPowZ p q m = rootPowZ p q n := by
  obtain ⟨t, ht⟩ := h
  have hm : m = n + t * (q : ℤ) := by linarith
  rw [hm, rootPowZ_add_mul_q p q hq]

private theorem rootPowZ_mul_int (p q : ℕ) (m : ℤ) (k : ℕ) :
    (rootPowZ p q m) ^ k = rootPowZ p q (m * (k : ℤ)) := by
  rw [rootPowZ, rootPowZ, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

/-- Canonical reduction `ℤ → Fin q` via Euclidean remainder `a % q`. -/
def intToFin (q : ℕ) [NeZero q] (a : ℤ) : Fin q :=
  ⟨(a % (q : ℤ)).toNat, by
    have hq : (0 : ℤ) < (q : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hnn : 0 ≤ a % (q : ℤ) := Int.emod_nonneg a hq.ne'
    have hlt : a % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos a hq
    omega⟩

private theorem intToFin_val_cast {q : ℕ} [NeZero q] (a : ℤ) :
    ((intToFin q a : ℕ) : ℤ) = a % (q : ℤ) := by
  have hq : (0 : ℤ) < (q : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  exact Int.toNat_of_nonneg (Int.emod_nonneg a hq.ne')

private theorem intToFin_zero (q : ℕ) [NeZero q] : intToFin q 0 = 0 := by
  ext; simp [intToFin]

private theorem intToFin_one (q : ℕ) [NeZero q] : intToFin q 1 = 1 := by
  have hq : (0 : ℤ) < (q : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  ext
  simp only [intToFin, Fin.val_one']
  have hnn : 0 ≤ (1 : ℤ) % (q : ℤ) := Int.emod_nonneg 1 hq.ne'
  zify [hnn]
  rw [Int.toNat_of_nonneg hnn]

private theorem intToFin_add {q : ℕ} [NeZero q] (a b : ℤ) :
    intToFin q (a + b) = intToFin q a + intToFin q b := by
  have hq : (0 : ℤ) < (q : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  ext
  simp only [Fin.val_add]
  have h1 : 0 ≤ a % (q : ℤ) := Int.emod_nonneg a hq.ne'
  have h2 : 0 ≤ b % (q : ℤ) := Int.emod_nonneg b hq.ne'
  have h3 : 0 ≤ (a + b) % (q : ℤ) := Int.emod_nonneg (a + b) hq.ne'
  have hval : ((intToFin q (a + b) : ℕ) : ℤ) =
      ((((intToFin q a : ℕ) + (intToFin q b : ℕ)) % q : ℕ) : ℤ) := by
    rw [intToFin_val_cast, Int.add_emod, ← intToFin_val_cast a, ← intToFin_val_cast b]
    norm_cast
  exact_mod_cast hval

private theorem intToFin_neg {q : ℕ} [NeZero q] (a : ℤ) :
    intToFin q (-a) = -(intToFin q a) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← intToFin_add, neg_add_cancel, intToFin_zero]

private theorem fin_val_add_intToFin_mod {q : ℕ} [NeZero q] (j : Fin q) (a : ℤ) :
    (q : ℤ) ∣ (((j + intToFin q a : Fin q).val : ℤ) - ((j.val : ℤ) + a)) := by
  have hq : (0 : ℤ) < (q : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hj : intToFin q (j.val : ℤ) = j := by
    ext
    simp only [intToFin]
    have hlt : ((j.val : ℕ) : ℤ) < (q : ℤ) := by exact_mod_cast j.isLt
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt]
    exact Int.toNat_natCast j.val
  have hsum : j + intToFin q a = intToFin q ((j.val : ℤ) + a) := by
    rw [intToFin_add, hj]
  rw [hsum, intToFin_val_cast]
  refine ⟨-(((j.val : ℤ) + a) / (q : ℤ)), ?_⟩
  have hdiv := Int.mul_ediv_add_emod ((j.val : ℤ) + a) (q : ℤ)
  linarith

private theorem intToFin_eq_zero_iff_dvd {q : ℕ} [NeZero q] (a : ℤ) :
    intToFin q a = 0 ↔ (q : ℤ) ∣ a := by
  have hq : (0 : ℤ) < (q : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  constructor
  · intro ha
    have h0 : ((intToFin q a : ℕ) : ℤ) = 0 := by rw [ha]; rfl
    rw [intToFin_val_cast] at h0
    exact Int.dvd_of_emod_eq_zero h0
  · intro hdvd
    ext
    have h0 : a % (q : ℤ) = 0 := Int.emod_eq_zero_of_dvd hdvd
    simp [intToFin, h0]

/-- The unitary Weyl clock–shift matrix `W_{b, a} = V^b U^a` on `Fin q`:
entry `(j, k)` is `exp(2π i p j b / q)` if `k = j + a (mod q)`, and `0` otherwise. -/
noncomputable def weyl (q p : ℕ) [NeZero q] (b a : ℤ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun j k =>
    if k = j + intToFin q a then rootPowZ p q ((j.val : ℤ) * b) else 0

/-- Weyl algebra multiplication law:
`weyl q p b₁ a₁ * weyl q p b₂ a₂ = rootPowZ p q (a₁ * b₂) • weyl q p (b₁ + b₂) (a₁ + a₂)`. -/
theorem weyl_mul (q p : ℕ) [NeZero q] (b₁ a₁ b₂ a₂ : ℤ) :
    weyl q p b₁ a₁ * weyl q p b₂ a₂ =
      rootPowZ p q (a₁ * b₂) • weyl q p (b₁ + b₂) (a₁ + a₂) := by
  have hq : q ≠ 0 := NeZero.ne q
  ext j l
  simp only [Matrix.mul_apply, Matrix.smul_apply, weyl, Matrix.of_apply, smul_eq_mul, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have heq : (l = j + intToFin q a₁ + intToFin q a₂) ↔ (l = j + intToFin q (a₁ + a₂)) := by
    rw [intToFin_add, add_assoc]
  by_cases hl : l = j + intToFin q (a₁ + a₂)
  · have hl' : l = j + intToFin q a₁ + intToFin q a₂ := heq.mpr hl
    simp only [eq_true hl, eq_true hl', ↓reduceIte]
    rw [← rootPowZ_add, ← rootPowZ_add]
    refine rootPowZ_congr p q hq ?_
    have hd := fin_val_add_intToFin_mod (q := q) j a₁
    have hmul : (q : ℤ) ∣ (((j + intToFin q a₁ : Fin q).val : ℤ) - ((j.val : ℤ) + a₁)) * b₂ :=
      dvd_mul_of_dvd_left hd b₂
    convert hmul using 1
    ring
  · have hl' : l ≠ j + intToFin q a₁ + intToFin q a₂ := fun h => hl (heq.mp h)
    simp [hl, hl']

theorem weyl_zero (q p : ℕ) [NeZero q] : weyl q p 0 0 = 1 := by
  ext j k
  simp [weyl, intToFin_zero, Matrix.one_apply, rootPowZ_zero, eq_comm]

theorem weyl_pow_shift (q p : ℕ) [NeZero q] (a : ℤ) (n : ℕ) :
    weyl q p 0 a ^ n = weyl q p 0 ((n : ℤ) * a) := by
  induction n with
  | zero => simp [weyl_zero]
  | succ n ih =>
    rw [pow_succ, ih, weyl_mul, mul_zero, rootPowZ_zero, one_smul, zero_add]
    congr 1; push_cast; ring

theorem weyl_pow_clock (q p : ℕ) [NeZero q] (b : ℤ) (n : ℕ) :
    weyl q p b 0 ^ n = weyl q p ((n : ℤ) * b) 0 := by
  induction n with
  | zero => simp [weyl_zero]
  | succ n ih =>
    rw [pow_succ, ih, weyl_mul, zero_mul, rootPowZ_zero, one_smul, zero_add]
    congr 1; push_cast; ring

/-- Every Weyl matrix `weyl q p b a` is unitary: `(weyl q p b a)ᴴ * weyl q p b a = 1`. -/
theorem weyl_conjTranspose_mul_self (q p : ℕ) [NeZero q] (b a : ℤ) :
    (weyl q p b a)ᴴ * weyl q p b a = 1 := by
  ext j l
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, weyl, Matrix.of_apply, Matrix.one_apply]
  have hterm : ∀ k : Fin q,
      star (if j = k + intToFin q a then rootPowZ p q ((k.val : ℤ) * b) else 0) *
        (if l = k + intToFin q a then rootPowZ p q ((k.val : ℤ) * b) else 0) =
      if k = j - intToFin q a then (if j = l then 1 else 0) else 0 := by
    intro k
    have hiff : j = k + intToFin q a ↔ k = j - intToFin q a := by
      constructor <;> intro h <;> simp [h]
    by_cases hk : k = j - intToFin q a
    · have hk' : j = k + intToFin q a := hiff.mpr hk
      simp only [eq_true hk', eq_true hk, ↓reduceIte, star_rootPowZ]
      by_cases hjl : j = l
      · subst hjl
        simp only [eq_true hk', ↓reduceIte, ← rootPowZ_add, neg_add_cancel, rootPowZ_zero]
      · have hl' : l ≠ k + intToFin q a := fun h => hjl (hk'.trans h.symm)
        simp only [eq_false hl', eq_false hjl, ↓reduceIte, mul_zero]
    · have hk' : j ≠ k + intToFin q a := fun h => hk (hiff.mp h)
      simp only [eq_false hk', eq_false hk, ↓reduceIte, star_zero, zero_mul]
  simp_rw [hterm]
  simp

theorem weyl_conjTranspose (q p : ℕ) [NeZero q] (b a : ℤ) :
    (weyl q p b a)ᴴ = rootPowZ p q (a * b) • weyl q p (-b) (-a) := by
  have hq : q ≠ 0 := NeZero.ne q
  ext j k
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, weyl, Matrix.of_apply, smul_eq_mul]
  have hiff : j = k + intToFin q a ↔ k = j + intToFin q (-a) := by
    rw [intToFin_neg]
    constructor <;> intro h
    · rw [h, add_neg_cancel_right]
    · rw [h, add_assoc, neg_add_cancel, add_zero]
  by_cases h : k = j + intToFin q (-a)
  · have h' : j = k + intToFin q a := hiff.mpr h
    simp only [eq_true h', eq_true h, ↓reduceIte, star_rootPowZ, ← rootPowZ_add]
    refine rootPowZ_congr p q hq ?_
    have hd := fin_val_add_intToFin_mod (q := q) j (-a)
    rw [← h] at hd
    have hmul : (q : ℤ) ∣ (((k.val : ℤ) - ((j.val : ℤ) + (-a))) * (-b)) :=
      dvd_mul_of_dvd_left hd (-b)
    convert hmul using 1
    ring
  · have h' : j ≠ k + intToFin q a := fun hc => h (hiff.mp hc)
    simp only [eq_false h', eq_false h, ↓reduceIte, star_zero, mul_zero]

/-- Trace of a single Weyl matrix for `p.Coprime q`:
`tr(weyl q p b a) = q` if `q ∣ a` and `q ∣ b`, and `0` otherwise. -/
theorem trace_weyl (q p : ℕ) [NeZero q] (hpq : p.Coprime q) (b a : ℤ) :
    (weyl q p b a).trace = if (q : ℤ) ∣ a ∧ (q : ℤ) ∣ b then (q : ℂ) else 0 := by
  have hq0 : q ≠ 0 := NeZero.ne q
  simp only [Matrix.trace, Matrix.diag_apply, weyl, Matrix.of_apply]
  by_cases ha : (q : ℤ) ∣ a
  · have ha0 : intToFin q a = 0 := (intToFin_eq_zero_iff_dvd a).mpr ha
    simp only [ha0, add_zero, ↓reduceIte, ha, true_and]
    have hsum : ∑ j : Fin q, rootPowZ p q ((j.val : ℤ) * b) =
        ∑ k ∈ Finset.range q, (rootPowZ p q b) ^ k := by
      rw [Fin.sum_univ_eq_sum_range (fun k => rootPowZ p q ((k : ℤ) * b)) q]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [rootPowZ_mul_int, mul_comm]
    rw [hsum]
    by_cases hb : (q : ℤ) ∣ b
    · have h1 : rootPowZ p q b = 1 := by
        simpa [rootPowZ_zero] using rootPowZ_congr p q hq0 (m := b) (n := 0) (by simpa using hb)
      simp [hb, h1]
    · simp only [hb, ↓reduceIte]
      have hne1 : rootPowZ p q b ≠ 1 := by
        intro h1
        rw [rootPowZ, Complex.exp_eq_one_iff] at h1
        obtain ⟨n, hn⟩ := h1
        have h2πI : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
        have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0
        have hdiv : (p : ℂ) * (b : ℂ) / (q : ℂ) = (n : ℂ) := by
          apply mul_left_cancel₀ h2πI
          linear_combination hn
        have hmulC : (p : ℂ) * (b : ℂ) = (n : ℂ) * (q : ℂ) := (div_eq_iff hqC).mp hdiv
        have hmulZ : (p : ℤ) * b = n * (q : ℤ) := by exact_mod_cast hmulC
        exact hb ((Nat.isCoprime_iff_coprime.2 hpq.symm).dvd_of_dvd_mul_left
          ⟨n, by rw [hmulZ, mul_comm]⟩)
      rw [geom_sum_eq hne1]
      have hpowq : (rootPowZ p q b) ^ q = 1 := by
        rw [rootPowZ_mul_int]
        simpa [rootPowZ_zero] using rootPowZ_add_mul_q p q hq0 0 b
      rw [hpowq, sub_self, zero_div]
  · have ha0 : intToFin q a ≠ 0 := fun h => ha ((intToFin_eq_zero_iff_dvd a).mp h)
    have hdiag : ∀ j : Fin q, j ≠ j + intToFin q a := fun j h =>
      ha0 (by simpa using h.symm)
    simp [ha, hdiag]

/-- **Trace orthogonality of Weyl matrices:** for `p.Coprime q`,
`tr((weyl b₀ a₀)ᴴ * weyl b a) = q` if `q ∣ (a - a₀)` and `q ∣ (b - b₀)`, and `0` otherwise. -/
theorem trace_weyl_conjTranspose_mul (q p : ℕ) [NeZero q] (hpq : p.Coprime q)
    (b₀ a₀ b a : ℤ) :
    ((weyl q p b₀ a₀)ᴴ * weyl q p b a).trace =
      if (q : ℤ) ∣ (a - a₀) ∧ (q : ℤ) ∣ (b - b₀) then (q : ℂ) else 0 := by
  have hq0 : q ≠ 0 := NeZero.ne q
  rw [weyl_conjTranspose, Matrix.smul_mul, weyl_mul, smul_smul, Matrix.trace_smul, smul_eq_mul,
    trace_weyl q p hpq]
  have hsubA : -a₀ + a = a - a₀ := by ring
  have hsubB : -b₀ + b = b - b₀ := by ring
  rw [hsubA, hsubB]
  split_ifs with h
  · rw [← rootPowZ_add]
    have hd : (q : ℤ) ∣ a₀ * b₀ + -a₀ * b - 0 := by
      have : a₀ * b₀ + -a₀ * b - 0 = -a₀ * (b - b₀) := by ring
      rw [this]
      exact dvd_mul_of_dvd_right h.2 (-a₀)
    rw [rootPowZ_congr p q hq0 hd, rootPowZ_zero, one_mul]
  · rw [mul_zero]

/-! ## Section 4: Decomposition of `floquetMatrix` and word-length projection -/

/-- The four elementary Weyl summands of `floquetMatrix q p coupling θ κ`:
* `0`: `e^{2πiκ} U` (`(b, a) = (0, 1)`),
* `1`: `e^{-2πiκ} Uᴴ` (`(b, a) = (0, -1)`),
* `2`: `λ e^{2πiθ} V` (`(b, a) = (1, 0)`),
* `3`: `λ e^{-2πiθ} Vᴴ` (`(b, a) = (-1, 0)`). -/
private noncomputable def floquetTerm (q p : ℕ) [NeZero q] (coupling θ κ : ℝ) :
    Fin 4 → Matrix (Fin q) (Fin q) ℂ
  | 0 => Complex.exp (2 * Real.pi * I * κ) • weyl q p 0 1
  | 1 => Complex.exp (-(2 * Real.pi * I * κ)) • weyl q p 0 (-1)
  | 2 => ((coupling : ℂ) * Complex.exp (2 * Real.pi * I * θ)) • weyl q p 1 0
  | 3 => ((coupling : ℂ) * Complex.exp (-(2 * Real.pi * I * θ))) • weyl q p (-1) 0

private def stepDir : Fin 4 → ℤ × ℤ
  | 0 => (0, 1)
  | 1 => (0, -1)
  | 2 => (1, 0)
  | 3 => (-1, 0)

private theorem floquetMatrix_eq_sum_floquetTerm (q p : ℕ) [NeZero q] (coupling θ κ : ℝ) :
    floquetMatrix q p coupling θ κ = ∑ s : Fin 4, floquetTerm q p coupling θ κ s := by
  ext j k
  rw [Fin.sum_univ_four]
  simp only [floquetMatrix_apply_exp, Matrix.add_apply, floquetTerm, Matrix.smul_apply, weyl,
    Matrix.of_apply, smul_eq_mul, intToFin_zero, intToFin_one, intToFin_neg, add_zero,
    mul_zero, rootPowZ_zero, mul_one, mul_neg, rootPowZ_neg, rootPowZ_natCast]
  have hsub : j + -(1 : Fin q) = j - 1 := by abel
  rw [hsub]
  simp only [mul_ite, mul_zero, mul_one]
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte]; ring
  · have hkj : k ≠ j := Ne.symm hjk
    simp only [hjk, hkj, ↓reduceIte, zero_add, add_zero]

/-- Ordered matrix product along a word `w : Fin d → ι`. -/
private def wordProd {q : ℕ} {ι : Type*} (T : ι → Matrix (Fin q) (Fin q) ℂ) :
    {d : ℕ} → (Fin d → ι) → Matrix (Fin q) (Fin q) ℂ
  | 0, _ => 1
  | _ + 1, w => T (w 0) * wordProd T (fun i => w i.succ)

private theorem sum_pow_eq_sum_wordProd {q : ℕ} {ι : Type*} [Fintype ι]
    (T : ι → Matrix (Fin q) (Fin q) ℂ) (d : ℕ) :
    (∑ s : ι, T s) ^ d = ∑ w : Fin d → ι, wordProd T w := by
  induction d with
  | zero =>
    simp [wordProd]
  | succ d ih =>
    rw [pow_succ', ih, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ⟨s₁, w₁⟩ _ ⟨s₂, w₂⟩ _ h
      have hs : s₁ = s₂ := by simpa using congrFun h 0
      have hw : w₁ = w₂ := funext fun i => by simpa using congrFun h i.succ
      exact Prod.ext hs hw
    · intro w _
      refine ⟨(w 0, fun i => w i.succ), Finset.mem_univ _, ?_⟩
      ext i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j; simp
    · intro ⟨s, w⟩ _
      simp [wordProd]

private theorem exists_scalar_wordProd_floquetTerm (q p : ℕ) [NeZero q] (coupling θ κ : ℝ) :
    ∀ {d : ℕ} (w : Fin d → Fin 4),
      ∃ c : ℂ, wordProd (floquetTerm q p coupling θ κ) w =
        c • weyl q p (∑ i : Fin d, (stepDir (w i)).1) (∑ i : Fin d, (stepDir (w i)).2)
  | 0, _ => ⟨1, by simp [wordProd, weyl_zero]⟩
  | d + 1, w => by
    obtain ⟨c, hc⟩ := exists_scalar_wordProd_floquetTerm q p coupling θ κ (fun i => w i.succ)
    have h0 : ∃ c₀ : ℂ, floquetTerm q p coupling θ κ (w 0) =
        c₀ • weyl q p (stepDir (w 0)).1 (stepDir (w 0)).2 := by
      generalize hs : w 0 = s
      fin_cases s
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    obtain ⟨c₀, hc₀⟩ := h0
    refine ⟨c₀ * c * rootPowZ p q ((stepDir (w 0)).2 *
        (∑ i : Fin d, (stepDir (w i.succ)).1)), ?_⟩
    rw [wordProd, hc₀, hc, Matrix.smul_mul, Matrix.mul_smul, weyl_mul, smul_smul, smul_smul,
      Fin.sum_univ_succ, Fin.sum_univ_succ]

private theorem abs_sum_stepDir_le {d : ℕ} (w : Fin d → Fin 4) :
    |∑ i : Fin d, (stepDir (w i)).1| + |∑ i : Fin d, (stepDir (w i)).2| ≤ (d : ℤ) := by
  have h1 : |∑ i : Fin d, (stepDir (w i)).1| ≤ ∑ i : Fin d, |(stepDir (w i)).1| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : |∑ i : Fin d, (stepDir (w i)).2| ≤ ∑ i : Fin d, |(stepDir (w i)).2| :=
    Finset.abs_sum_le_sum_abs _ _
  have hpt : ∀ i : Fin d, |(stepDir (w i)).1| + |(stepDir (w i)).2| = 1 := fun i => by
    generalize hs : w i = s
    fin_cases s <;> decide
  calc |∑ i : Fin d, (stepDir (w i)).1| + |∑ i : Fin d, (stepDir (w i)).2|
      ≤ (∑ i : Fin d, |(stepDir (w i)).1|) + (∑ i : Fin d, |(stepDir (w i)).2|) :=
        add_le_add h1 h2
    _ = ∑ i : Fin d, (|(stepDir (w i)).1| + |(stepDir (w i)).2|) := (Finset.sum_add_distrib).symm
    _ = ∑ _i : Fin d, (1 : ℤ) := Finset.sum_congr rfl fun i _ => hpt i
    _ = (d : ℤ) := by simp

private theorem trace_weyl_mul_pow_floquet_eq_zero_of_lt {q p : ℕ} [NeZero q] (hpq : p.Coprime q)
    (coupling θ κ : ℝ) {b₀ a₀ : ℤ} {d : ℕ}
    (hmin : ∀ b a : ℤ, (q : ℤ) ∣ (a - a₀) → (q : ℤ) ∣ (b - b₀) → (d : ℤ) < |b| + |a|) :
    ((weyl q p b₀ a₀)ᴴ * (floquetMatrix q p coupling θ κ) ^ d).trace = 0 := by
  rw [floquetMatrix_eq_sum_floquetTerm, sum_pow_eq_sum_wordProd, Matrix.mul_sum,
    Matrix.trace_sum]
  refine Finset.sum_eq_zero fun w _ => ?_
  obtain ⟨c, hc⟩ := exists_scalar_wordProd_floquetTerm q p coupling θ κ w
  rw [hc, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_weyl_conjTranspose_mul q p hpq]
  have hno : ¬((q : ℤ) ∣ (∑ i : Fin d, (stepDir (w i)).2) - a₀ ∧
      (q : ℤ) ∣ (∑ i : Fin d, (stepDir (w i)).1) - b₀) := by
    rintro ⟨ha, hb⟩
    have hlt := hmin _ _ ha hb
    have hle := abs_sum_stepDir_le w
    omega
  simp [hno]

private theorem qComm_term0_term2 (q p : ℕ) [NeZero q] (coupling θ κ : ℝ) :
    floquetTerm q p coupling θ κ 0 * floquetTerm q p coupling θ κ 2 =
      rootPow p q 1 • (floquetTerm q p coupling θ κ 2 * floquetTerm q p coupling θ κ 0) := by
  simp only [floquetTerm, Matrix.smul_mul, Matrix.mul_smul, weyl_mul, smul_smul, zero_add,
    add_zero, mul_zero, rootPowZ_zero, mul_one]
  rw [show rootPowZ p q 1 = rootPow p q 1 from rootPowZ_natCast p q 1]
  congr 1; ring

private theorem qComm_term1_term2 (q p : ℕ) [NeZero q] (coupling θ κ : ℝ) :
    floquetTerm q p coupling θ κ 1 * floquetTerm q p coupling θ κ 2 =
      (rootPow p q 1)⁻¹ • (floquetTerm q p coupling θ κ 2 * floquetTerm q p coupling θ κ 1) := by
  simp only [floquetTerm, Matrix.smul_mul, Matrix.mul_smul, weyl_mul, smul_smul, zero_add,
    add_zero, mul_zero, rootPowZ_zero, mul_one, rootPowZ_neg]
  rw [show rootPowZ p q 1 = rootPow p q 1 from rootPowZ_natCast p q 1]
  congr 1; ring

private theorem trace_weyl_mul_pow_floquet_odd {q p m : ℕ} [NeZero q] (hq : q = 2 * m + 1)
    (hpq : p.Coprime q) (coupling θ κ : ℝ) :
    ((weyl q p (m : ℤ) (m : ℤ))ᴴ * (floquetMatrix q p coupling θ κ) ^ (2 * m)).trace =
      (q : ℂ) * (qBinom (rootPow p q 1) (2 * m) m *
        ((coupling : ℂ) * Complex.exp (2 * Real.pi * I * θ)) ^ m *
        (Complex.exp (2 * Real.pi * I * κ)) ^ m) := by
  set T := floquetTerm q p coupling θ κ
  set W := weyl q p (m : ℤ) (m : ℤ)
  have hstep_only : ∀ w : Fin (2 * m) → Fin 4,
      (q : ℤ) ∣ (∑ i, (stepDir (w i)).2) - (m : ℤ) →
      (q : ℤ) ∣ (∑ i, (stepDir (w i)).1) - (m : ℤ) →
      ∀ i : Fin (2 * m), w i = 0 ∨ w i = 2 := by
    intro w ha hb
    have hle := abs_sum_stepDir_le w
    obtain ⟨ka, hka⟩ := ha
    obtain ⟨kb, hkb⟩ := hb
    have ha_eq : ∑ i : Fin (2 * m), (stepDir (w i)).2 = (m : ℤ) + (q : ℤ) * ka := by linarith
    have hb_eq : ∑ i : Fin (2 * m), (stepDir (w i)).1 = (m : ℤ) + (q : ℤ) * kb := by linarith
    have hka0 : ka = 0 := by
      by_contra hne
      have h1 : (m : ℤ) + 1 ≤ |(m : ℤ) + (q : ℤ) * ka| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (m : ℤ) + (q : ℤ) * ka ≤ -((m : ℤ) + 1) := by nlinarith
          rw [abs_of_nonpos (by omega)]; omega
        · have : (m : ℤ) + (q : ℤ) * ka ≥ 3 * (m : ℤ) + 1 := by nlinarith
          rw [abs_of_nonneg (by omega)]; omega
      have h2 : (m : ℤ) ≤ |(m : ℤ) + (q : ℤ) * kb| := by
        rcases lt_trichotomy kb 0 with hlt | rfl | hgt
        · have : (m : ℤ) + (q : ℤ) * kb ≤ -((m : ℤ) + 1) := by nlinarith
          rw [abs_of_nonpos (by omega)]; omega
        · simp
        · have : (m : ℤ) + (q : ℤ) * kb ≥ 3 * (m : ℤ) + 1 := by nlinarith
          rw [abs_of_nonneg (by omega)]; omega
      rw [ha_eq, hb_eq] at hle; omega
    have hkb0 : kb = 0 := by
      by_contra hne
      have h1 : (m : ℤ) + 1 ≤ |(m : ℤ) + (q : ℤ) * kb| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (m : ℤ) + (q : ℤ) * kb ≤ -((m : ℤ) + 1) := by nlinarith
          rw [abs_of_nonpos (by omega)]; omega
        · have : (m : ℤ) + (q : ℤ) * kb ≥ 3 * (m : ℤ) + 1 := by nlinarith
          rw [abs_of_nonneg (by omega)]; omega
      rw [ha_eq, hka0, mul_zero, add_zero, hb_eq] at hle
      rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ (m : ℤ))] at hle
      omega
    rw [hka0, mul_zero, add_zero] at ha_eq
    rw [hkb0, mul_zero, add_zero] at hb_eq
    have hsum : ∑ i : Fin (2 * m), ((stepDir (w i)).1 + (stepDir (w i)).2) = (2 * m : ℤ) := by
      rw [Finset.sum_add_distrib, ha_eq, hb_eq]; omega
    intro i
    by_contra hni
    have hlt_i : (stepDir (w i)).1 + (stepDir (w i)).2 ≤ -1 := by
      generalize hs : w i = s at hni ⊢
      fin_cases s <;> simp_all [stepDir]
    have hle_all : ∀ j : Fin (2 * m), (stepDir (w j)).1 + (stepDir (w j)).2 ≤ 1 := fun j => by
      generalize hs : w j = s
      fin_cases s <;> decide
    have hsum_lt : ∑ j : Fin (2 * m), ((stepDir (w j)).1 + (stepDir (w j)).2) <
        ∑ _j : Fin (2 * m), (1 : ℤ) :=
      Finset.sum_lt_sum (fun j _ => hle_all j) ⟨i, Finset.mem_univ i, by omega⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      at hsum_lt
    omega
  -- Reduce `(T 0 + T 1 + T 2 + T 3)^(2m)` to `(T 0 + T 2)^(2m)` under `tr(Wᴴ * ·)`
  have hred : (Wᴴ * (floquetMatrix q p coupling θ κ) ^ (2 * m)).trace =
      (Wᴴ * (T 0 + T 2) ^ (2 * m)).trace := by
    let g : Fin 2 → Fin 4 := fun s => if s = 0 then 0 else 2
    have hT02 : T 0 + T 2 = ∑ s : Fin 2, T (g s) := by rw [Fin.sum_univ_two]; rfl
    rw [floquetMatrix_eq_sum_floquetTerm, hT02, sum_pow_eq_sum_wordProd,
      sum_pow_eq_sum_wordProd, Matrix.mul_sum, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
    have hzero : ∀ w : Fin (2 * m) → Fin 4,
        (¬ ∀ i, w i = 0 ∨ w i = 2) → (Wᴴ * wordProd T w).trace = 0 := by
      intro w hnot
      obtain ⟨c, hc⟩ := exists_scalar_wordProd_floquetTerm q p coupling θ κ w
      rw [hc, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        trace_weyl_conjTranspose_mul q p hpq]
      have hno : ¬((q : ℤ) ∣ (∑ i, (stepDir (w i)).2) - (m : ℤ) ∧
          (q : ℤ) ∣ (∑ i, (stepDir (w i)).1) - (m : ℤ)) :=
        fun ⟨ha, hb⟩ => hnot (hstep_only w ha hb)
      simp [hno]
    rw [← Finset.sum_filter_of_ne (p := fun w => ∀ i, w i = 0 ∨ w i = 2)
      (fun w _ hw => by by_contra h; exact hw (hzero w h))]
    symm
    refine Finset.sum_bij (fun (u : Fin (2 * m) → Fin 2) _ => fun i => g (u i)) ?_ ?_ ?_ ?_
    · intro u _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      generalize hs : u i = s
      fin_cases s <;> simp [g]
    · intro u₁ _ u₂ _ h
      ext i
      have hi := congrFun h i
      generalize hs1 : u₁ i = s1 at hi ⊢
      generalize hs2 : u₂ i = s2 at hi ⊢
      fin_cases s1 <;> fin_cases s2 <;> simp_all [g]
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨fun i => if w i = 0 then 0 else 1, Finset.mem_univ _, ?_⟩
      ext i
      rcases hw i with h0 | h2
      · simp [g, h0]
      · simp [g, h2]
    · intro u _
      have hwp : ∀ {d : ℕ} (v : Fin d → Fin 2),
          wordProd (fun s => T (g s)) v = wordProd T (fun i => g (v i)) := by
        intro d
        induction d with
        | zero => intro v; rfl
        | succ d ih => intro v; simp [wordProd, ih]
      rw [hwp]
  rw [hred, add_pow_of_qComm (qComm_term0_term2 q p coupling θ κ) (2 * m),
    Matrix.mul_sum, Matrix.trace_sum]
  rw [Finset.sum_eq_single m]
  · simp only [floquetTerm, smul_pow, weyl_pow_clock, weyl_pow_shift, mul_one,
      Matrix.smul_mul, Matrix.mul_smul, weyl_mul, zero_mul, rootPowZ_zero, one_smul,
      add_zero, zero_add, smul_smul, Matrix.trace_smul, smul_eq_mul, W]
    have hsub : 2 * m - m = m := by omega
    rw [hsub, trace_weyl_conjTranspose_mul q p hpq]
    simp only [sub_self, dvd_zero, and_self, ↓reduceIte]
    ring
  · intro k hk hkm
    have hle : k ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [floquetTerm, smul_pow, weyl_pow_clock, weyl_pow_shift, mul_one,
      Matrix.smul_mul, Matrix.mul_smul, weyl_mul, zero_mul, rootPowZ_zero, one_smul,
      add_zero, zero_add, smul_smul, Matrix.trace_smul, smul_eq_mul, W]
    rw [trace_weyl_conjTranspose_mul q p hpq]
    have hno : ¬((q : ℤ) ∣ (((2 * m - k : ℕ) : ℤ) - (m : ℤ)) ∧
        (q : ℤ) ∣ ((k : ℤ) - (m : ℤ))) := by
      rintro ⟨_, hb⟩
      have habs : |(k : ℤ) - (m : ℤ)| < (q : ℤ) := by rw [abs_lt]; constructor <;> omega
      have h0 := Int.eq_zero_of_abs_lt_dvd hb habs
      omega
    simp [hno]
  · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm

private theorem trace_weyl_mul_pow_floquet_even {q p m : ℕ} [NeZero q] (hm : 1 ≤ m)
    (hq : q = 2 * m) (hpq : p.Coprime q) (coupling θ κ : ℝ) :
    ((weyl q p ((m - 1 : ℕ) : ℤ) (m : ℤ))ᴴ * (floquetMatrix q p coupling θ κ) ^ (2 * m - 1)).trace =
      (q : ℂ) * (qBinom (rootPow p q 1) (2 * m - 1) (m - 1) *
        ((coupling : ℂ) * Complex.exp (2 * Real.pi * I * θ)) ^ (m - 1) *
        ((Complex.exp (2 * Real.pi * I * κ)) ^ m +
          ((-1 : ℂ) ^ (m - 1)) * (Complex.exp (-(2 * Real.pi * I * κ))) ^ m)) := by
  set T := floquetTerm q p coupling θ κ
  set W := weyl q p ((m - 1 : ℕ) : ℤ) (m : ℤ)
  set d : ℕ := 2 * m - 1
  have hstep_only : ∀ w : Fin d → Fin 4,
      (q : ℤ) ∣ (∑ i, (stepDir (w i)).2) - (m : ℤ) →
      (q : ℤ) ∣ (∑ i, (stepDir (w i)).1) - ((m - 1 : ℕ) : ℤ) →
      (∀ i : Fin d, w i = 0 ∨ w i = 2) ∨ (∀ i : Fin d, w i = 1 ∨ w i = 2) := by
    intro w ha hb
    have hle := abs_sum_stepDir_le w
    obtain ⟨ka, hka⟩ := ha
    obtain ⟨kb, hkb⟩ := hb
    have ha_eq : ∑ i : Fin d, (stepDir (w i)).2 = (m : ℤ) + (q : ℤ) * ka := by linarith
    have hb_eq : ∑ i : Fin d, (stepDir (w i)).1 = ((m - 1 : ℕ) : ℤ) + (q : ℤ) * kb := by linarith
    have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [hm1] at hb_eq
    have ha_ge : (m : ℤ) ≤ |(m : ℤ) + (q : ℤ) * ka| := by
      rcases lt_trichotomy ka 0 with hlt | rfl | hgt
      · have : (m : ℤ) + (q : ℤ) * ka ≤ -(m : ℤ) := by nlinarith
        rw [abs_of_nonpos (by omega)]; omega
      · simp
      · have : (m : ℤ) + (q : ℤ) * ka ≥ 3 * (m : ℤ) := by nlinarith
        rw [abs_of_nonneg (by omega)]; omega
    have hkb0 : kb = 0 := by
      by_contra hne
      have hb_ge : (m : ℤ) + 1 ≤ |(m : ℤ) - 1 + (q : ℤ) * kb| := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (m : ℤ) - 1 + (q : ℤ) * kb ≤ -((m : ℤ) + 1) := by nlinarith
          rw [abs_of_nonpos (by omega)]; omega
        · have : (m : ℤ) - 1 + (q : ℤ) * kb ≥ 3 * (m : ℤ) - 1 := by nlinarith
          rw [abs_of_nonneg (by omega)]; omega
      rw [ha_eq, hb_eq] at hle; omega
    rw [hkb0, mul_zero, add_zero] at hb_eq
    have hka_cases : ka = 0 ∨ ka = -1 := by
      by_contra hne
      push Not at hne
      have ha_big : 3 * (m : ℤ) ≤ |(m : ℤ) + (q : ℤ) * ka| := by
        rcases lt_or_gt_of_ne hne.1 with hlt | hgt
        · have hka_le : ka ≤ -2 := by omega
          have : (m : ℤ) + (q : ℤ) * ka ≤ -(3 * (m : ℤ)) := by nlinarith
          rw [abs_of_nonpos (by omega)]; omega
        · have hka_ge : 1 ≤ ka := by omega
          have : (m : ℤ) + (q : ℤ) * ka ≥ 3 * (m : ℤ) := by nlinarith
          rw [abs_of_nonneg (by omega)]; omega
      rw [ha_eq, hb_eq, abs_of_nonneg (by omega : (0 : ℤ) ≤ (m : ℤ) - 1)] at hle
      omega
    rcases hka_cases with rfl | rfl
    · left
      rw [mul_zero, add_zero] at ha_eq
      have hsum : ∑ i : Fin d, ((stepDir (w i)).1 + (stepDir (w i)).2) = (d : ℤ) := by
        rw [Finset.sum_add_distrib, ha_eq, hb_eq]; omega
      intro i
      by_contra hni
      have hlt_i : (stepDir (w i)).1 + (stepDir (w i)).2 ≤ -1 := by
        generalize hs : w i = s at hni ⊢
        fin_cases s <;> simp_all [stepDir]
      have hle_all : ∀ j : Fin d, (stepDir (w j)).1 + (stepDir (w j)).2 ≤ 1 := fun j => by
        generalize hs : w j = s
        fin_cases s <;> decide
      have hsum_lt : ∑ j : Fin d, ((stepDir (w j)).1 + (stepDir (w j)).2) <
          ∑ _j : Fin d, (1 : ℤ) :=
        Finset.sum_lt_sum (fun j _ => hle_all j) ⟨i, Finset.mem_univ i, by omega⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        at hsum_lt
      omega
    · right
      have ha_neg : ∑ i : Fin d, (stepDir (w i)).2 = -(m : ℤ) := by omega
      have hsum : ∑ i : Fin d, ((stepDir (w i)).1 - (stepDir (w i)).2) = (d : ℤ) := by
        rw [Finset.sum_sub_distrib, ha_neg, hb_eq]; omega
      intro i
      by_contra hni
      have hlt_i : (stepDir (w i)).1 - (stepDir (w i)).2 ≤ -1 := by
        generalize hs : w i = s at hni ⊢
        fin_cases s <;> simp_all [stepDir]
      have hle_all : ∀ j : Fin d, (stepDir (w j)).1 - (stepDir (w j)).2 ≤ 1 := fun j => by
        generalize hs : w j = s
        fin_cases s <;> decide
      have hsum_lt : ∑ j : Fin d, ((stepDir (w j)).1 - (stepDir (w j)).2) <
          ∑ _j : Fin d, (1 : ℤ) :=
        Finset.sum_lt_sum (fun j _ => hle_all j) ⟨i, Finset.mem_univ i, by omega⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        at hsum_lt
      omega
  -- Reduce `(T 0 + T 1 + T 2 + T 3)^d` to `(T 0 + T 2)^d + (T 1 + T 2)^d` under `tr(Wᴴ * ·)`
  have hred : (Wᴴ * (floquetMatrix q p coupling θ κ) ^ d).trace =
      (Wᴴ * (T 0 + T 2) ^ d).trace + (Wᴴ * (T 1 + T 2) ^ d).trace := by
    let g0 : Fin 2 → Fin 4 := fun s => if s = 0 then 0 else 2
    let g1 : Fin 2 → Fin 4 := fun s => if s = 0 then 1 else 2
    have hT02 : T 0 + T 2 = ∑ s : Fin 2, T (g0 s) := by rw [Fin.sum_univ_two]; rfl
    have hT12 : T 1 + T 2 = ∑ s : Fin 2, T (g1 s) := by rw [Fin.sum_univ_two]; rfl
    rw [floquetMatrix_eq_sum_floquetTerm, hT02, hT12, sum_pow_eq_sum_wordProd,
      sum_pow_eq_sum_wordProd, sum_pow_eq_sum_wordProd, Matrix.mul_sum, Matrix.mul_sum,
      Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum, Matrix.trace_sum]
    have hwp : ∀ (g : Fin 2 → Fin 4) {n : ℕ} (v : Fin n → Fin 2),
        wordProd (fun s => T (g s)) v = wordProd T (fun i => g (v i)) := by
      intro g n
      induction n with
      | zero => intro v; rfl
      | succ n ih => intro v; simp [wordProd, ih]
    set S0 : Finset (Fin d → Fin 4) := Finset.univ.filter fun w => ∀ i, w i = 0 ∨ w i = 2
    set S1 : Finset (Fin d → Fin 4) := Finset.univ.filter fun w => ∀ i, w i = 1 ∨ w i = 2
    have hsum0 : ∑ u : Fin d → Fin 2, (Wᴴ * wordProd (fun s => T (g0 s)) u).trace =
        ∑ w ∈ S0, (Wᴴ * wordProd T w).trace := by
      refine Finset.sum_bij (fun (u : Fin d → Fin 2) _ => fun i => g0 (u i)) ?_ ?_ ?_ ?_
      · intro u _
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i
        generalize hs : u i = s
        fin_cases s <;> simp [g0]
      · intro u₁ _ u₂ _ h
        ext i; have hi := congrFun h i
        generalize hs1 : u₁ i = s1 at hi ⊢
        generalize hs2 : u₂ i = s2 at hi ⊢
        fin_cases s1 <;> fin_cases s2 <;> simp_all [g0]
      · intro w hw
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        refine ⟨fun i => if w i = 0 then 0 else 1, Finset.mem_univ _, ?_⟩
        ext i
        rcases hw i with h0 | h2
        · simp [g0, h0]
        · simp [g0, h2]
      · intro u _; rw [hwp g0 u]
    have hsum1 : ∑ u : Fin d → Fin 2, (Wᴴ * wordProd (fun s => T (g1 s)) u).trace =
        ∑ w ∈ S1, (Wᴴ * wordProd T w).trace := by
      refine Finset.sum_bij (fun (u : Fin d → Fin 2) _ => fun i => g1 (u i)) ?_ ?_ ?_ ?_
      · intro u _
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i
        generalize hs : u i = s
        fin_cases s <;> simp [g1]
      · intro u₁ _ u₂ _ h
        ext i; have hi := congrFun h i
        generalize hs1 : u₁ i = s1 at hi ⊢
        generalize hs2 : u₂ i = s2 at hi ⊢
        fin_cases s1 <;> fin_cases s2 <;> simp_all [g1]
      · intro w hw
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        refine ⟨fun i => if w i = 1 then 0 else 1, Finset.mem_univ _, ?_⟩
        ext i
        rcases hw i with h1 | h2
        · simp [g1, h1]
        · simp [g1, h2]
      · intro u _; rw [hwp g1 u]
    rw [hsum0, hsum1]
    have hinter_zero : ∀ w ∈ S0 ∩ S1, (Wᴴ * wordProd T w).trace = 0 := by
      intro w hw
      simp only [Finset.mem_inter, S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hall2 : ∀ i : Fin d, w i = 2 := fun i => by
        rcases hw.1 i with h0 | h2
        · rcases hw.2 i with h1 | h2
          · rw [h0] at h1; exact absurd h1 (by decide)
          · exact h2
        · exact h2
      obtain ⟨c, hc⟩ := exists_scalar_wordProd_floquetTerm q p coupling θ κ w
      rw [hc, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        trace_weyl_conjTranspose_mul q p hpq]
      have ha0 : ∑ i : Fin d, (stepDir (w i)).2 = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hall2 i]; rfl
      rw [ha0, zero_sub]
      have hndvd : ¬((q : ℤ) ∣ -(m : ℤ)) := by
        intro hdvd
        have hdvd' : (q : ℤ) ∣ (m : ℤ) := dvd_neg.mp hdvd
        have hlt : |(m : ℤ)| < (q : ℤ) := by rw [abs_of_nonneg (by omega)]; omega
        have := Int.eq_zero_of_abs_lt_dvd hdvd' hlt
        omega
      simp [hndvd]
    have houtside_zero : ∀ w : Fin d → Fin 4, w ∉ S0 ∪ S1 → (Wᴴ * wordProd T w).trace = 0 := by
      intro w hw
      simp only [Finset.mem_union, S0, S1, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or] at hw
      obtain ⟨c, hc⟩ := exists_scalar_wordProd_floquetTerm q p coupling θ κ w
      rw [hc, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        trace_weyl_conjTranspose_mul q p hpq]
      have hno : ¬((q : ℤ) ∣ (∑ i, (stepDir (w i)).2) - (m : ℤ) ∧
          (q : ℤ) ∣ (∑ i, (stepDir (w i)).1) - ((m - 1 : ℕ) : ℤ)) := fun ⟨ha, hb⟩ => by
        rcases hstep_only w ha hb with h0 | h1
        · exact hw.1 h0
        · exact hw.2 h1
      simp [hno]
    rw [← Finset.sum_union_inter (s₁ := S0) (s₂ := S1),
      Finset.sum_eq_zero hinter_zero, add_zero]
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun w _ hw => houtside_zero w hw
  -- Evaluate both `q`-binomial sums
  have heval0 : (Wᴴ * (T 0 + T 2) ^ d).trace =
      (q : ℂ) * (qBinom (rootPow p q 1) d (m - 1) *
        ((coupling : ℂ) * Complex.exp (2 * Real.pi * I * θ)) ^ (m - 1) *
        (Complex.exp (2 * Real.pi * I * κ)) ^ m) := by
    rw [add_pow_of_qComm (qComm_term0_term2 q p coupling θ κ) d, Matrix.mul_sum,
      Matrix.trace_sum, Finset.sum_eq_single (m - 1)]
    · simp only [floquetTerm, smul_pow, weyl_pow_clock, weyl_pow_shift, mul_one,
        Matrix.smul_mul, Matrix.mul_smul, weyl_mul, zero_mul, rootPowZ_zero, one_smul,
        add_zero, zero_add, smul_smul, Matrix.trace_smul, smul_eq_mul, W]
      have hsub : d - (m - 1) = m := by omega
      rw [hsub, trace_weyl_conjTranspose_mul q p hpq]
      simp only [sub_self, dvd_zero, and_self, ↓reduceIte]
      ring
    · intro k hk hkm
      have hle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [floquetTerm, smul_pow, weyl_pow_clock, weyl_pow_shift, mul_one,
        Matrix.smul_mul, Matrix.mul_smul, weyl_mul, zero_mul, rootPowZ_zero, one_smul,
        add_zero, zero_add, smul_smul, Matrix.trace_smul, smul_eq_mul, W]
      rw [trace_weyl_conjTranspose_mul q p hpq]
      have hno : ¬((q : ℤ) ∣ (((d - k : ℕ) : ℤ) - (m : ℤ)) ∧
          (q : ℤ) ∣ ((k : ℤ) - ((m - 1 : ℕ) : ℤ))) := by
        rintro ⟨_, hb⟩
        have habs : |(k : ℤ) - ((m - 1 : ℕ) : ℤ)| < (q : ℤ) := by
          rw [abs_lt]; constructor <;> omega
        have h0 := Int.eq_zero_of_abs_lt_dvd hb habs
        omega
      simp [hno]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have heval1 : (Wᴴ * (T 1 + T 2) ^ d).trace =
      (q : ℂ) * (qBinom (rootPow p q 1)⁻¹ d (m - 1) *
        ((coupling : ℂ) * Complex.exp (2 * Real.pi * I * θ)) ^ (m - 1) *
        (Complex.exp (-(2 * Real.pi * I * κ))) ^ m) := by
    rw [add_pow_of_qComm (qComm_term1_term2 q p coupling θ κ) d, Matrix.mul_sum,
      Matrix.trace_sum, Finset.sum_eq_single (m - 1)]
    · simp only [floquetTerm, smul_pow, weyl_pow_clock, weyl_pow_shift, mul_one, mul_neg,
        Matrix.smul_mul, Matrix.mul_smul, weyl_mul, zero_mul, rootPowZ_zero, one_smul,
        add_zero, zero_add, smul_smul, Matrix.trace_smul, smul_eq_mul, W]
      have hsub : d - (m - 1) = m := by omega
      rw [hsub, trace_weyl_conjTranspose_mul q p hpq]
      have hdvdA : (q : ℤ) ∣ -(m : ℤ) - (m : ℤ) := ⟨-1, by omega⟩
      simp only [hdvdA, sub_self, dvd_zero, and_self, ↓reduceIte]
      ring
    · intro k hk hkm
      have hle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [floquetTerm, smul_pow, weyl_pow_clock, weyl_pow_shift, mul_one, mul_neg,
        Matrix.smul_mul, Matrix.mul_smul, weyl_mul, zero_mul, rootPowZ_zero, one_smul,
        add_zero, zero_add, smul_smul, Matrix.trace_smul, smul_eq_mul, W]
      rw [trace_weyl_conjTranspose_mul q p hpq]
      have hno : ¬((q : ℤ) ∣ (-((d - k : ℕ) : ℤ) - (m : ℤ)) ∧
          (q : ℤ) ∣ ((k : ℤ) - ((m - 1 : ℕ) : ℤ))) := by
        rintro ⟨_, hb⟩
        have habs : |(k : ℤ) - ((m - 1 : ℕ) : ℤ)| < (q : ℤ) := by
          rw [abs_lt]; constructor <;> omega
        have h0 := Int.eq_zero_of_abs_lt_dvd hb habs
        omega
      simp [hno]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  -- Rewrite `qBinom ζ⁻¹ d (m - 1) = (-1)^(m - 1) * qBinom ζ d (m - 1)` using `ζ^m = -1`
  have hζm : (rootPow p q 1) ^ m = -1 := by
    rw [rootPow_one_pow, rootPow]
    have hp_odd : Odd p := by
      by_contra hnot
      rw [Nat.not_odd_iff_even] at hnot
      obtain ⟨r, rfl⟩ := hnot
      have h2 : 2 ∣ Nat.gcd (r + r) q := Nat.dvd_gcd ⟨r, by omega⟩ ⟨m, by omega⟩
      rw [hpq.gcd_eq_one] at h2
      omega
    obtain ⟨t, rfl⟩ := hp_odd
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have harg : 2 * (Real.pi : ℂ) * I * (((2 * t + 1 : ℕ) : ℂ) * (m : ℂ) / (q : ℂ)) =
        (Real.pi : ℂ) * I + (t : ℂ) * (2 * (Real.pi : ℂ) * I) := by
      have hq_cast : (q : ℂ) = 2 * (m : ℂ) := by exact_mod_cast hq
      rw [hq_cast]
      have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      push_cast; field_simp [hmC]; ring
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have hinv : qBinom (rootPow p q 1)⁻¹ d (m - 1) =
      (-1 : ℂ) ^ (m - 1) * qBinom (rootPow p q 1) d (m - 1) := by
    rw [qBinom_inv (rootPow_ne_zero p q 1) (by omega : m - 1 ≤ d)]
    have hexp : (m - 1) * (d - (m - 1)) = m * (m - 1) := by
      have : d - (m - 1) = m := by omega
      rw [this, mul_comm]
    rw [hexp, pow_mul, hζm]
    have hinv1 : ((-1 : ℂ) ^ (m - 1))⁻¹ = (-1 : ℂ) ^ (m - 1) := by
      rw [← inv_pow, inv_neg, inv_one]
    rw [hinv1]
  rw [hred, heval0, heval1, hinv]
  ring

/-! ## Section 5: Frobenius Cauchy–Schwarz bound and CEY eigenvalue gap theorem -/

/-- Extreme phase for the Choi–Elliott–Yui gap-opening matrix: `0` when `q` is odd or
`q ≡ 2 (mod 4)`, and `1 / (2 * q)` when `q ≡ 0 (mod 4)`. -/
noncomputable def ceyTheta (q : ℕ) : ℝ :=
  if Odd q ∨ Odd (q / 2) then 0 else 1 / (2 * (q : ℝ))

/-- Extreme quasi-momentum for the Choi–Elliott–Yui gap-opening matrix: equal to `ceyTheta q`. -/
noncomputable def ceyKappa (q : ℕ) : ℝ :=
  if Odd q ∨ Odd (q / 2) then 0 else 1 / (2 * (q : ℝ))

/-- Sign `s_* ∈ {+1, -1}` in Chambers' formula for `H_* = floquetMatrix q p λ (ceyTheta q)
(ceyKappa q)`: `det(E I - H_*) = chambersQ q p λ E - s_* * (2 λ^q + 2)`. -/
noncomputable def ceySign (q : ℕ) : ℝ :=
  if Odd q ∨ Odd (q / 2) then 1 else -1

private theorem aeval_real_poly_eq_conj_diagonal {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ}
    (hH : H.IsHermitian) (f : Polynomial ℝ) :
    Polynomial.aeval H (f.map Complex.ofRealHom) =
      (hH.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℂ) *
        Matrix.diagonal (fun k : Fin q => ((f.eval (hH.eigenvalues k) : ℝ) : ℂ)) *
        star (hH.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℂ) := by
  set U : Matrix (Fin q) (Fin q) ℂ := (hH.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℂ)
  set D : Matrix (Fin q) (Fin q) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hU1 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.prop
  have hU2 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
  have hspec : H = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hpow : ∀ n : ℕ, H ^ n = U * (D ^ n) * star U := by
    intro n
    induction n with
    | zero => simp [hU1]
    | succ n ih =>
      rw [pow_succ, pow_succ, ih, hspec]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, hU2, Matrix.one_mul]
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range]
  simp_rw [Polynomial.eval_eq_sum_range, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_pow]
  have hterm : ∀ n : ℕ,
      ((algebraMap ℂ (Matrix (Fin q) (Fin q) ℂ)).comp Complex.ofRealHom) (f.coeff n) * H ^ n =
        U * Matrix.diagonal (fun k : Fin q =>
          (f.coeff n : ℂ) * ((hH.eigenvalues k : ℂ) ^ n)) * star U := fun n => by
    simp only [RingHom.comp_apply, Complex.ofRealHom_eq_coe]
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, hpow n,
      ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, D, Matrix.diagonal_pow,
      RCLike.ofReal_eq_complex_ofReal]
    split_ifs with h
    · rfl
    · simp
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
  congr 2
  ext i j
  simp only [Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- **Frobenius Cauchy–Schwarz bound for Hermitian matrix polynomials:**
if `Wᴴ * W = 1`, `H` is Hermitian, and `|f(γ_k)| ≤ B` (`0 ≤ B`) on all eigenvalues of `H`,
then `‖(Wᴴ * f(H)).trace‖ ≤ q * B`. -/
theorem norm_trace_unitary_mul_aeval_le {q : ℕ} {H W : Matrix (Fin q) (Fin q) ℂ}
    (hH : H.IsHermitian) (hW : Wᴴ * W = 1) (f : Polynomial ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hbd : ∀ k : Fin q, |f.eval (hH.eigenvalues k)| ≤ B) :
    ‖(Wᴴ * Polynomial.aeval H (f.map Complex.ofRealHom)).trace‖ ≤ (q : ℝ) * B := by
  set M := Polynomial.aeval H (f.map Complex.ofRealHom)
  have htr_norm : ‖(Wᴴ * M).trace‖ ≤ ∑ x : Fin q × Fin q, ‖W x.1 x.2‖ * ‖M x.1 x.2‖ := by
    rw [Matrix.trace, Fintype.sum_prod_type_right]
    calc ‖∑ j : Fin q, (Wᴴ * M) j j‖
        ≤ ∑ j : Fin q, ‖(Wᴴ * M) j j‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin q, ∑ i : Fin q, ‖W i j‖ * ‖M i j‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Matrix.mul_apply]
          calc ‖∑ i : Fin q, Wᴴ j i * M i j‖
              ≤ ∑ i : Fin q, ‖Wᴴ j i * M i j‖ := norm_sum_le _ _
            _ = ∑ i : Fin q, ‖W i j‖ * ‖M i j‖ := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [norm_mul, Matrix.conjTranspose_apply, norm_star]
  have hCS : (∑ x : Fin q × Fin q, ‖W x.1 x.2‖ * ‖M x.1 x.2‖) ^ 2 ≤
      (∑ x : Fin q × Fin q, ‖W x.1 x.2‖ ^ 2) * (∑ x : Fin q × Fin q, ‖M x.1 x.2‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun x : Fin q × Fin q => ‖W x.1 x.2‖) (fun x : Fin q × Fin q => ‖M x.1 x.2‖)
  have hW_frob : ∑ x : Fin q × Fin q, ‖W x.1 x.2‖ ^ 2 = (q : ℝ) := by
    have hC : ((∑ x : Fin q × Fin q, ‖W x.1 x.2‖ ^ 2 : ℝ) : ℂ) = (q : ℂ) := by
      have h1 : (Wᴴ * W).trace = (q : ℂ) := by
        rw [hW, Matrix.trace_one, Fintype.card_fin]
      rw [← h1, Matrix.trace, Fintype.sum_prod_type_right]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul']
    exact_mod_cast hC
  have hM_frob : ∑ x : Fin q × Fin q, ‖M x.1 x.2‖ ^ 2 ≤ (q : ℝ) * B ^ 2 := by
    set U : Matrix (Fin q) (Fin q) ℂ := (hH.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℂ)
    set D : Matrix (Fin q) (Fin q) ℂ :=
      Matrix.diagonal (fun k : Fin q => ((f.eval (hH.eigenvalues k) : ℝ) : ℂ))
    have hU2 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
    have hM_eq : M = U * D * star U := aeval_real_poly_eq_conj_diagonal hH f
    have hD_herm : Dᴴ = D := by
      ext i j
      simp only [Matrix.conjTranspose_apply, D, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij; simp [hij, hji]
    have hM_herm : Mᴴ = M := by
      rw [hM_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        show (star U)ᴴ = U from Matrix.conjTranspose_conjTranspose U, hD_herm, Matrix.mul_assoc]
      rfl
    have hM2 : Mᴴ * M = U * (D * D) * star U := by
      rw [hM_herm, hM_eq]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, hU2, Matrix.one_mul]
    have htrC : ((∑ x : Fin q × Fin q, ‖M x.1 x.2‖ ^ 2 : ℝ) : ℂ) =
        ((∑ k : Fin q, (f.eval (hH.eigenvalues k)) ^ 2 : ℝ) : ℂ) := by
      have h1 : (Mᴴ * M).trace = ((∑ x : Fin q × Fin q, ‖M x.1 x.2‖ ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.trace, Fintype.sum_prod_type_right]
        push_cast
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Matrix.diag_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul']
      rw [← h1, hM2, Matrix.trace_mul_cycle, hU2, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
        Matrix.trace_diagonal]
      push_cast
      refine Finset.sum_congr rfl fun k _ => by ring
    have htrR : ∑ x : Fin q × Fin q, ‖M x.1 x.2‖ ^ 2 =
        ∑ k : Fin q, (f.eval (hH.eigenvalues k)) ^ 2 := by exact_mod_cast htrC
    rw [htrR]
    calc ∑ k : Fin q, (f.eval (hH.eigenvalues k)) ^ 2
        ≤ ∑ _k : Fin q, B ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hbd k) 2
      _ = (q : ℝ) * B ^ 2 := by simp
  have hsq : ‖(Wᴴ * M).trace‖ ^ 2 ≤ ((q : ℝ) * B) ^ 2 := by
    calc ‖(Wᴴ * M).trace‖ ^ 2
        ≤ (∑ x : Fin q × Fin q, ‖W x.1 x.2‖ * ‖M x.1 x.2‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htr_norm 2
      _ ≤ (∑ x : Fin q × Fin q, ‖W x.1 x.2‖ ^ 2) *
            (∑ x : Fin q × Fin q, ‖M x.1 x.2‖ ^ 2) := hCS
      _ = (q : ℝ) * (∑ x : Fin q × Fin q, ‖M x.1 x.2‖ ^ 2) := by rw [hW_frob]
      _ ≤ (q : ℝ) * ((q : ℝ) * B ^ 2) := mul_le_mul_of_nonneg_left hM_frob (Nat.cast_nonneg q)
      _ = ((q : ℝ) * B) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (by positivity)

/-- **CEY monic polynomial trace lower bound:**
for every `q ≥ 2`, `p.Coprime q`, `coupling > 0`, and monic real polynomial `f` of degree `q - 1`,
there exists a unitary matrix `W` (`Wᴴ * W = 1`) such that
`q * coupling ^ ((q - 1) / 2) ≤ ‖(Wᴴ * f(H_*)).trace‖`, where
`H_* = floquetMatrix q p coupling (ceyTheta q) (ceyKappa q)`. -/
theorem exists_unitary_norm_trace_monic_floquet_ge {q p : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    (hpq : p.Coprime q) {coupling : ℝ} (hc : 0 < coupling) {f : Polynomial ℝ}
    (hmon : f.Monic) (hdeg : f.natDegree = q - 1) :
    ∃ W : Matrix (Fin q) (Fin q) ℂ, Wᴴ * W = 1 ∧
      (q : ℝ) * coupling ^ ((q - 1) / 2) ≤
        ‖(Wᴴ * Polynomial.aeval (floquetMatrix q p coupling (ceyTheta q) (ceyKappa q))
          (f.map Complex.ofRealHom)).trace‖ := by
  set H := floquetMatrix q p coupling (ceyTheta q) (ceyKappa q)
  have hlead : f.coeff (q - 1) = 1 := by
    rw [← hdeg]
    exact hmon.leadingCoeff
  have haeval_sum : ∀ W : Matrix (Fin q) (Fin q) ℂ,
      (Wᴴ * Polynomial.aeval H (f.map Complex.ofRealHom)).trace =
        (∑ d ∈ Finset.range (q - 1), (f.coeff d : ℂ) * (Wᴴ * H ^ d).trace) +
          (Wᴴ * H ^ (q - 1)).trace := fun W => by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range, hdeg,
      Matrix.mul_sum, Matrix.trace_sum, Finset.sum_range_succ]
    have hterm : ∀ d : ℕ,
        (Wᴴ * (((algebraMap ℂ (Matrix (Fin q) (Fin q) ℂ)).comp Complex.ofRealHom) (f.coeff d) *
          H ^ d)).trace = (f.coeff d : ℂ) * (Wᴴ * H ^ d).trace := fun d => by
      simp only [RingHom.comp_apply, Complex.ofRealHom_eq_coe]
      rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul]
    simp_rw [hterm]
    rw [hlead, Complex.ofReal_one, one_mul]
  have hnorm_exp_I : ∀ x : ℝ, ‖Complex.exp (2 * Real.pi * I * (x : ℂ))‖ = 1 := fun x => by
    have harg : 2 * (Real.pi : ℂ) * I * (x : ℂ) = (((2 * Real.pi * x : ℝ) : ℂ) * I) := by
      push_cast; ring
    rw [harg]
    exact Complex.norm_exp_ofReal_mul_I _
  rcases Nat.even_or_odd q with ⟨m, hm_eq⟩ | ⟨m, hm_eq⟩
  · -- Even case: `q = 2 * m`, `m ≥ 1`
    have hq_even : q = 2 * m := by omega
    have hm1 : 1 ≤ m := by omega
    refine ⟨weyl q p ((m - 1 : ℕ) : ℤ) (m : ℤ), weyl_conjTranspose_mul_self _ _ _ _, ?_⟩
    rw [haeval_sum]
    have hlow : ∑ d ∈ Finset.range (q - 1),
        (f.coeff d : ℂ) * ((weyl q p ((m - 1 : ℕ) : ℤ) (m : ℤ))ᴴ * H ^ d).trace = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      have hd_lt : d < 2 * m - 1 := by
        have := Finset.mem_range.mp hd; omega
      have htr0 : ((weyl q p ((m - 1 : ℕ) : ℤ) (m : ℤ))ᴴ * H ^ d).trace = 0 := by
        refine trace_weyl_mul_pow_floquet_eq_zero_of_lt hpq _ _ _ fun b a ha hb => ?_
        obtain ⟨ka, hka⟩ := ha
        obtain ⟨kb, hkb⟩ := hb
        have ha_eq : a = (m : ℤ) + (q : ℤ) * ka := by linarith
        have hb_eq : b = (m : ℤ) - 1 + (q : ℤ) * kb := by
          have : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
          linarith
        have ha_ge : (m : ℤ) ≤ |a| := by
          rw [ha_eq]
          rcases lt_trichotomy ka 0 with hlt | rfl | hgt
          · have : (m : ℤ) + (q : ℤ) * ka ≤ -(m : ℤ) := by nlinarith
            rw [abs_of_nonpos (by omega)]; omega
          · simp
          · have : (m : ℤ) + (q : ℤ) * ka ≥ 3 * (m : ℤ) := by nlinarith
            rw [abs_of_nonneg (by omega)]; omega
        have hb_ge : (m : ℤ) - 1 ≤ |b| := by
          rw [hb_eq]
          rcases lt_trichotomy kb 0 with hlt | rfl | hgt
          · have : (m : ℤ) - 1 + (q : ℤ) * kb ≤ -((m : ℤ) + 1) := by nlinarith
            rw [abs_of_nonpos (by omega)]; omega
          · simp only [mul_zero, add_zero]; rw [abs_of_nonneg (by omega)]
          · have : (m : ℤ) - 1 + (q : ℤ) * kb ≥ 3 * (m : ℤ) - 1 := by nlinarith
            rw [abs_of_nonneg (by omega)]; omega
        omega
      rw [htr0, mul_zero]
    rw [hlow, zero_add, show q - 1 = 2 * m - 1 by omega]
    rw [trace_weyl_mul_pow_floquet_even hm1 hq_even hpq]
    have hnot_odd : ¬Odd q := by rw [Nat.not_odd_iff_even]; exact ⟨m, hm_eq⟩
    have hqdiv : q / 2 = m := by omega
    have hbrack : ‖(Complex.exp (2 * Real.pi * I * (ceyKappa q : ℂ))) ^ m +
        (-1 : ℂ) ^ (m - 1) * (Complex.exp (-(2 * Real.pi * I * (ceyKappa q : ℂ)))) ^ m‖ = 2 := by
      unfold ceyKappa
      simp only [hnot_odd, false_or, hqdiv]
      by_cases hmodd : Odd m
      · simp only [hmodd, ↓reduceIte, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero,
          one_pow, mul_one]
        obtain ⟨k, rfl⟩ := hmodd
        have heven : Even (2 * k + 1 - 1) := ⟨k, by omega⟩
        rw [heven.neg_one_pow]
        norm_num
      · simp only [hmodd, ↓reduceIte]
        rw [Nat.not_odd_iff_even] at hmodd
        obtain ⟨k, hk⟩ := hmodd
        have hodd_sub : Odd (m - 1) := ⟨k - 1, by omega⟩
        rw [hodd_sub.neg_one_pow]
        have hqcast : (q : ℂ) = 2 * (m : ℂ) := by exact_mod_cast hq_even
        have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        have hpos_pow : (Complex.exp (2 * Real.pi * I * ((1 / (2 * (q : ℝ)) : ℝ) : ℂ))) ^ m =
            I := by
          rw [← Complex.exp_nat_mul]
          have harg : (m : ℂ) * (2 * Real.pi * I * ((1 / (2 * (q : ℝ)) : ℝ) : ℂ)) =
              (Real.pi : ℂ) / 2 * I := by
            push_cast; rw [hqcast]; field_simp [hmC]
          rw [harg, Complex.exp_pi_div_two_mul_I]
        have hneg_pow : (Complex.exp (-(2 * Real.pi * I * ((1 / (2 * (q : ℝ)) : ℝ) : ℂ)))) ^ m =
            -I := by
          rw [← Complex.exp_nat_mul]
          have harg : (m : ℂ) * -(2 * Real.pi * I * ((1 / (2 * (q : ℝ)) : ℝ) : ℂ)) =
              -((Real.pi : ℂ) / 2 * I) := by
            push_cast; rw [hqcast]; field_simp [hmC]
          rw [harg, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
        rw [hpos_pow, hneg_pow]
        have h2I : I + -1 * -I = (2 : ℂ) * I := by ring
        rw [h2I, norm_mul, Complex.norm_I, mul_one]
        norm_num
    simp only [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hc, norm_qBinom_even hm1 hq_even hpq, hnorm_exp_I, hbrack, one_mul, mul_one]
    rw [show (2 * m - 1) / 2 = m - 1 by omega]
    have hpow_nn : 0 ≤ coupling ^ (m - 1) := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) q]
  · -- Odd case: `q = 2 * m + 1`, `m ≥ 1`
    have hq_odd : q = 2 * m + 1 := hm_eq
    refine ⟨weyl q p (m : ℤ) (m : ℤ), weyl_conjTranspose_mul_self _ _ _ _, ?_⟩
    rw [haeval_sum]
    have hlow : ∑ d ∈ Finset.range (q - 1),
        (f.coeff d : ℂ) * ((weyl q p (m : ℤ) (m : ℤ))ᴴ * H ^ d).trace = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      have hd_lt : d < 2 * m := by
        have := Finset.mem_range.mp hd; omega
      have htr0 : ((weyl q p (m : ℤ) (m : ℤ))ᴴ * H ^ d).trace = 0 := by
        refine trace_weyl_mul_pow_floquet_eq_zero_of_lt hpq _ _ _ fun b a ha hb => ?_
        obtain ⟨ka, hka⟩ := ha
        obtain ⟨kb, hkb⟩ := hb
        have ha_eq : a = (m : ℤ) + (q : ℤ) * ka := by linarith
        have hb_eq : b = (m : ℤ) + (q : ℤ) * kb := by linarith
        have ha_ge : (m : ℤ) ≤ |a| := by
          rw [ha_eq]
          rcases lt_trichotomy ka 0 with hlt | rfl | hgt
          · have : (m : ℤ) + (q : ℤ) * ka ≤ -((m : ℤ) + 1) := by nlinarith
            rw [abs_of_nonpos (by omega)]; omega
          · simp
          · have : (m : ℤ) + (q : ℤ) * ka ≥ 3 * (m : ℤ) + 1 := by nlinarith
            rw [abs_of_nonneg (by omega)]; omega
        have hb_ge : (m : ℤ) ≤ |b| := by
          rw [hb_eq]
          rcases lt_trichotomy kb 0 with hlt | rfl | hgt
          · have : (m : ℤ) + (q : ℤ) * kb ≤ -((m : ℤ) + 1) := by nlinarith
            rw [abs_of_nonpos (by omega)]; omega
          · simp
          · have : (m : ℤ) + (q : ℤ) * kb ≥ 3 * (m : ℤ) + 1 := by nlinarith
            rw [abs_of_nonneg (by omega)]; omega
        omega
      rw [htr0, mul_zero]
    rw [hlow, zero_add, show q - 1 = 2 * m by omega]
    rw [trace_weyl_mul_pow_floquet_odd hq_odd hpq]
    simp only [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hc, norm_qBinom_odd hq_odd hpq, hnorm_exp_I, one_pow, one_mul, mul_one]
    rw [show 2 * m / 2 = m by omega]

/-- **Gershgorin eigenvalue bound for `floquetMatrix`:** every eigenvalue `γ` of
`floquetMatrix q p coupling θ κ` satisfies `|γ| ≤ 2 + 2 * |coupling|`. -/
theorem abs_eigenvalues_floquetMatrix_le {q p : ℕ} [NeZero q] (coupling θ κ : ℝ)
    (hH : (floquetMatrix q p coupling θ κ).IsHermitian) (k : Fin q) :
    |hH.eigenvalues k| ≤ 2 + 2 * |coupling| := by
  set v : Fin q → ℂ := (hH.eigenvectorBasis k : Fin q → ℂ)
  have heig : floquetMatrix q p coupling θ κ *ᵥ v = (hH.eigenvalues k : ℂ) • v := by
    simpa [v, Complex.real_smul] using hH.mulVec_eigenvectorBasis k
  have hv_ne : v ≠ 0 := by
    intro h0
    have hnorm := hH.eigenvectorBasis.orthonormal.1 k
    have hnorm0 : ‖hH.eigenvectorBasis k‖ = 0 := by
      have : hH.eigenvectorBasis k = 0 := by ext i; exact congrFun h0 i
      rw [this, norm_zero]
    linarith
  have hne_univ : (Finset.univ : Finset (Fin q)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne q)⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, -, hj₀_max⟩ := Finset.exists_max_image Finset.univ (fun j : Fin q => ‖v j‖) hne_univ
  have hvj₀_pos : 0 < ‖v j₀‖ := by
    by_contra hle
    push Not at hle
    apply hv_ne
    ext j
    have : ‖v j‖ ≤ 0 := (hj₀_max j (Finset.mem_univ j)).trans hle
    exact norm_eq_zero.mp (le_antisymm this (norm_nonneg _))
  have hrow := congrArg norm (congrFun heig j₀)
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs] at hrow
  have hmulVec_le : ‖(floquetMatrix q p coupling θ κ *ᵥ v) j₀‖ ≤
      (2 + 2 * |coupling|) * ‖v j₀‖ := by
    simp only [Matrix.mulVec, dotProduct, floquetMatrix, Matrix.of_apply, add_mul,
      Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have h1 : ‖((2 * coupling * Real.cos (2 * Real.pi * (θ + ((j₀ : ℕ) : ℝ) * p / q)) : ℝ) : ℂ) *
        v j₀‖ ≤ (2 * |coupling|) * ‖v j₀‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hcos := Real.abs_cos_le_one (2 * Real.pi * (θ + ((j₀ : ℕ) : ℝ) * p / q))
      have : 2 * |coupling| * |Real.cos (2 * Real.pi * (θ + ((j₀ : ℕ) : ℝ) * p / q))| ≤
          2 * |coupling| * 1 := mul_le_mul_of_nonneg_left hcos (by positivity)
      nlinarith [norm_nonneg (v j₀)]
    have hnorm_e : ∀ x : ℝ, ‖Complex.exp (2 * Real.pi * I * (x : ℂ))‖ = 1 := fun x => by
      have : 2 * (Real.pi : ℂ) * I * (x : ℂ) = (((2 * Real.pi * x : ℝ) : ℂ) * I) := by
        push_cast; ring
      rw [this]; exact Complex.norm_exp_ofReal_mul_I _
    have hnorm_em : ∀ x : ℝ, ‖Complex.exp (-(2 * Real.pi * I * (x : ℂ)))‖ = 1 := fun x => by
      have : -(2 * (Real.pi : ℂ) * I * (x : ℂ)) = (((-(2 * Real.pi * x) : ℝ) : ℂ) * I) := by
        push_cast; ring
      rw [this]; exact Complex.norm_exp_ofReal_mul_I _
    have h2 : ‖Complex.exp (2 * Real.pi * I * κ) * v (j₀ + 1)‖ ≤ ‖v j₀‖ := by
      rw [norm_mul, hnorm_e, one_mul]
      exact hj₀_max (j₀ + 1) (Finset.mem_univ _)
    have h3 : ‖Complex.exp (-(2 * Real.pi * I * κ)) * v (j₀ - 1)‖ ≤ ‖v j₀‖ := by
      rw [norm_mul, hnorm_em, one_mul]
      exact hj₀_max (j₀ - 1) (Finset.mem_univ _)
    have htri : ‖_ + _ + _‖ ≤
        (2 * |coupling| * ‖v j₀‖ + ‖v j₀‖) + ‖v j₀‖ :=
      (norm_add_le _ _).trans
        ((add_le_add (norm_add_le _ _) le_rfl).trans (add_le_add (add_le_add h1 h2) h3))
    linarith
  rw [hrow] at hmulVec_le
  exact le_of_mul_le_mul_right hmulVec_le hvj₀_pos

/-- **Choi–Elliott–Yui (1990) exponential eigenvalue gap lower bound:**
for every `q ≥ 2`, `p.Coprime q`, and `coupling > 0`, letting
`H_* = floquetMatrix q p coupling (ceyTheta q) (ceyKappa q)` with Hermitian proof `hH`, every pair
of distinct eigenvalue indices `a ≠ b` satisfies
`2 * coupling ^ ((q - 1) / 2) / (4 + 4 * coupling) ^ (q - 2) ≤`
`|hH.eigenvalues a - hH.eigenvalues b|`. -/
theorem cey_eigenvalue_gap_ge {q p : ℕ} [NeZero q] (hq2 : 2 ≤ q) (hpq : p.Coprime q)
    {coupling : ℝ} (hc : 0 < coupling)
    (hH : (floquetMatrix q p coupling (ceyTheta q) (ceyKappa q)).IsHermitian)
    {a b : Fin q} (hab : a ≠ b) :
    2 * coupling ^ ((q - 1) / 2) / (4 + 4 * coupling) ^ (q - 2) ≤
      |hH.eigenvalues a - hH.eigenvalues b| := by
  set γ : Fin q → ℝ := hH.eigenvalues
  set mid : ℝ := (γ a + γ b) / 2
  set S : Finset (Fin q) := (Finset.univ.erase a).erase b
  have hS_card : S.card = q - 2 := by
    have hb_in : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
    omega
  set f : Polynomial ℝ := (Polynomial.X - Polynomial.C mid) *
    ∏ j ∈ S, (Polynomial.X - Polynomial.C (γ j))
  have hf_monic : f.Monic :=
    (Polynomial.monic_X_sub_C mid).mul
      (Polynomial.monic_prod_of_monic S _ fun j _ => Polynomial.monic_X_sub_C (γ j))
  have hf_deg : f.natDegree = q - 1 := by
    have hprod_monic : (∏ j ∈ S, (Polynomial.X - Polynomial.C (γ j))).Monic :=
      Polynomial.monic_prod_of_monic S _ fun j _ => Polynomial.monic_X_sub_C (γ j)
    rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C mid).ne_zero hprod_monic.ne_zero,
      Polynomial.natDegree_X_sub_C,
      Polynomial.natDegree_prod_of_monic S _ fun j _ => Polynomial.monic_X_sub_C (γ j)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one, hS_card]
    omega
  set B : ℝ := (|γ a - γ b| / 2) * (4 + 4 * coupling) ^ (q - 2)
  have hB_nn : 0 ≤ B := by positivity
  have hbd : ∀ k : Fin q, |f.eval (γ k)| ≤ B := by
    intro k
    have heval : f.eval (γ k) = (γ k - mid) * ∏ j ∈ S, (γ k - γ j) := by
      simp [f, Polynomial.eval_mul, Polynomial.eval_prod]
    rw [heval]
    by_cases hkS : k ∈ S
    · have hprod0 : ∏ j ∈ S, (γ k - γ j) = 0 :=
        Finset.prod_eq_zero hkS (sub_self (γ k))
      rw [hprod0, mul_zero, abs_zero]
      exact hB_nn
    · have hkab : k = a ∨ k = b := by
        simp only [S, Finset.mem_erase, Finset.mem_univ, and_true, not_and, not_not] at hkS
        by_cases hkb : k = b
        · exact Or.inr hkb
        · exact Or.inl (hkS hkb)
      have hmid : |γ k - mid| = |γ a - γ b| / 2 := by
        rcases hkab with hk | hk <;> rw [hk]
        · have : γ a - mid = (γ a - γ b) / 2 := by dsimp only [mid]; ring
          rw [this, abs_div, abs_two]
        · have : γ b - mid = -((γ a - γ b) / 2) := by dsimp only [mid]; ring
          rw [this, abs_neg, abs_div, abs_two]
      have hprod_le : |∏ j ∈ S, (γ k - γ j)| ≤ (4 + 4 * coupling) ^ (q - 2) := by
        rw [Finset.abs_prod]
        calc ∏ j ∈ S, |γ k - γ j|
            ≤ ∏ _j ∈ S, (4 + 4 * coupling) := by
              gcongr with j _
              have h1 := abs_eigenvalues_floquetMatrix_le coupling (ceyTheta q) (ceyKappa q) hH k
              have h2 := abs_eigenvalues_floquetMatrix_le coupling (ceyTheta q) (ceyKappa q) hH j
              rw [abs_of_pos hc] at h1 h2
              calc |γ k - γ j| ≤ |γ k| + |γ j| := abs_sub _ _
                _ ≤ (2 + 2 * coupling) + (2 + 2 * coupling) := add_le_add h1 h2
                _ = 4 + 4 * coupling := by ring
          _ = (4 + 4 * coupling) ^ S.card := Finset.prod_const _
          _ = (4 + 4 * coupling) ^ (q - 2) := by rw [hS_card]
      rw [abs_mul, hmid]
      exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
  obtain ⟨W, hW_unit, hlower⟩ :=
    exists_unitary_norm_trace_monic_floquet_ge hq2 hpq hc hf_monic hf_deg
  have hupper := norm_trace_unitary_mul_aeval_le hH hW_unit f hB_nn hbd
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hle : coupling ^ ((q - 1) / 2) ≤ B :=
    le_of_mul_le_mul_left (hlower.trans hupper) hq_pos
  have hden_pos : 0 < (4 + 4 * coupling) ^ (q - 2) := by positivity
  rw [div_le_iff₀ hden_pos]
  dsimp only [B] at hle
  linarith

/-- Same Choi–Elliott–Yui gap lower bound stated for the sorted eigenvalues `hH.eigenvalues₀`. -/
theorem cey_eigenvalues₀_gap_ge {q p : ℕ} [NeZero q] (hq2 : 2 ≤ q) (hpq : p.Coprime q)
    {coupling : ℝ} (hc : 0 < coupling)
    (hH : (floquetMatrix q p coupling (ceyTheta q) (ceyKappa q)).IsHermitian)
    {i j : Fin (Fintype.card (Fin q))} (hij : i ≠ j) :
    2 * coupling ^ ((q - 1) / 2) / (4 + 4 * coupling) ^ (q - 2) ≤
      |hH.eigenvalues₀ i - hH.eigenvalues₀ j| := by
  let e : Fin (Fintype.card (Fin q)) ≃ Fin q :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin q)))
  have hne : e i ≠ e j := fun h => hij (e.injective h)
  have h := cey_eigenvalue_gap_ge hq2 hpq hc hH hne
  simpa [Matrix.IsHermitian.eigenvalues, e] using h

end MathlibExt.Analysis.AlmostMathieu

