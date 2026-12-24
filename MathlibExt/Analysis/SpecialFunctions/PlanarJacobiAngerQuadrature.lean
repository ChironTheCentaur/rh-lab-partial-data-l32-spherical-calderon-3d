/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAnger
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# Explicit equispaced quadrature for planar waves at a complex angle

A planar wave at the complex angle `ψ - iτ` is replaced by an explicit finite superposition
of real planar waves at the `M` equispaced angles `φ_j = 2πj/M`:

`exp (i z cos (ψ - iτ)) ≈ ∑_{j < M} g_j exp (i z cos (ψ - φ_j))`,
`g_j = M⁻¹ ∑_{|m| ≤ N} exp (i m φ_j) exp (m τ)`,

with an explicit error bound, valid for every complex `z`, real `ψ` and `τ ≥ 0`, as soon as
`M ≥ 2N + 1`:

`‖error‖ ≤ 4 ρ exp (‖z‖²/4) exp ρ · ρ^N / N!`, `ρ = ‖z‖ exp τ / 2`,

which tends to `0` as `N → ∞`. The weights are a truncated Dirichlet kernel at the complex angle
`iτ`, sampled on the nodes.

## Main results

1. `quadWeight M N τ j`: the explicit weight `g_j`; `nodeAngle M j = 2πj/M`.
2. `sum_exp_nodeAngle_eq`: `∑_{j < M} exp (i d φ_j) = M` if `d = 0`, and `0` if `0 < |d| < M`.
3. `quadSymbol_eq_of_le`: the discrete symbol `∑_j g_j exp (-i n φ_j)` equals `exp (n τ)` for
   `|n| ≤ N` (no aliasing), and `norm_quadSymbol_le` bounds it by `(2N+1) exp (N τ)` for all `n`.
4. `norm_planarWave_sub_quad_le`: the error bound above.
5. `tendsto_quadError`: the bound tends to `0` as `N → ∞`.

## Route

Expand both sides by `PlanarJacobiAnger.hasSum_jacobiAnger`. The `n`-th coefficient of the
difference is `c_n(z) e^{inψ} (e^{nτ} - ∑_j g_j e^{-inφ_j})`, which vanishes for `|n| ≤ N`
(root-of-unity orthogonality) and is at most `(2N+2) ‖c_n(z)‖ e^{|n|τ}` otherwise; the tail
`∑_{|n| > N}` is bounded with `PlanarJacobiAnger.norm_jaCoeff_le`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex Nat Finset Filter Topology
open MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAnger

namespace MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature

/-- The equispaced node `φ_j = 2πj/M`. -/
def nodeAngle (M j : ℕ) : ℝ := 2 * Real.pi * j / M

/-- The explicit quadrature weight `g_j = M⁻¹ ∑_{|m| ≤ N} exp (i m φ_j) exp (m τ)`. -/
def quadWeight (M N : ℕ) (τ : ℝ) (j : ℕ) : ℂ :=
  (M : ℂ)⁻¹ * ∑ m ∈ Icc (-(N : ℤ)) N, cexp (m * nodeAngle M j * I) * (Real.exp (m * τ) : ℂ)

/-- The discrete symbol `∑_j g_j exp (-i n φ_j)` of the quadrature. -/
def quadSymbol (M N : ℕ) (τ : ℝ) (n : ℤ) : ℂ :=
  ∑ j ∈ range M, quadWeight M N τ j * cexp (-(n * nodeAngle M j * I))

/-- The explicit error bound `4 ρ exp (‖z‖²/4) exp ρ · ρ^N / N!`, `ρ = ‖z‖ exp τ / 2`. -/
def quadError (z : ℂ) (τ : ℝ) (N : ℕ) : ℝ :=
  4 * (‖z‖ * Real.exp τ / 2) * Real.exp (‖z‖ ^ 2 / 4) * Real.exp (‖z‖ * Real.exp τ / 2) *
    ((‖z‖ * Real.exp τ / 2) ^ N / N !)

theorem exp_nodeAngle_eq_pow (M : ℕ) (hM : 0 < M) (d : ℤ) (j : ℕ) :
    cexp (d * nodeAngle M j * I) = cexp (2 * Real.pi * d / M * I) ^ j := by
  rw [← Complex.exp_nat_mul]
  congr 1
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [nodeAngle]
  push_cast
  field_simp

/-- **Root-of-unity orthogonality** on the nodes: `∑_{j < M} exp (i d φ_j) = M [d = 0]` for
`|d| < M`. -/
theorem sum_exp_nodeAngle_eq (M : ℕ) (hM : 0 < M) (d : ℤ) (hdM : |d| < M) :
    ∑ j ∈ range M, cexp (d * nodeAngle M j * I) = if d = 0 then (M : ℂ) else 0 := by
  split_ifs with hd
  · subst hd
    simp
  set ω : ℂ := cexp (2 * Real.pi * d / M * I) with hω
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  simp_rw [exp_nodeAngle_eq_pow M hM d]
  have hne : ω ≠ 1 := by
    intro h1
    rw [hω, Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hpi : (2 * Real.pi : ℂ) * I ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [this, Complex.I_ne_zero]
    have hdn : (d : ℂ) = n * M := by
      have h2 : (2 * Real.pi : ℂ) * I * (d / M) = (2 * Real.pi : ℂ) * I * n := by
        linear_combination hn
      have h3 := mul_left_cancel₀ hpi h2
      field_simp at h3
      linear_combination h3
    have hdn' : d = n * M := by exact_mod_cast hdn
    rcases eq_or_ne n 0 with h0 | h0
    · exact hd (by rw [hdn', h0, zero_mul])
    · have : (M : ℤ) ≤ |d| := by
        rw [hdn', abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ M)]
        have : 1 ≤ |n| := Int.one_le_abs h0
        nlinarith
      omega
  have hpow : ω ^ M = 1 := by
    rw [hω, ← Complex.exp_nat_mul]
    have : (M : ℂ) * (2 * Real.pi * d / M * I) = d * (2 * Real.pi * I) := by
      field_simp
    rw [this]
    exact_mod_cast Complex.exp_int_mul_two_pi_mul_I d
  rw [geom_sum_eq hne, hpow, sub_self, zero_div]

/-- **No aliasing below the cutoff:** `∑_j g_j exp (-i n φ_j) = exp (n τ)` for `|n| ≤ N`. -/
theorem quadSymbol_eq_of_le {M N : ℕ} (hM : 2 * N + 1 ≤ M) (τ : ℝ) {n : ℤ} (hn : |n| ≤ N) :
    quadSymbol M N τ n = (Real.exp (n * τ) : ℂ) := by
  have hM0 : 0 < M := by omega
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
  obtain ⟨hn1, hn2⟩ := abs_le.mp hn
  have hsum : quadSymbol M N τ n = ∑ m ∈ Icc (-(N : ℤ)) N, (M : ℂ)⁻¹ *
      ((Real.exp (m * τ) : ℂ) * ∑ j ∈ range M, cexp (((m - n : ℤ) : ℂ) * nodeAngle M j * I)) := by
    simp only [quadSymbol, quadWeight, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
    have e : cexp (((m - n : ℤ) : ℂ) * nodeAngle M j * I) =
        cexp (m * nodeAngle M j * I) * cexp (-(n * nodeAngle M j * I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [e]; ring
  rw [hsum, Finset.sum_eq_single n]
  · rw [sum_exp_nodeAngle_eq M hM0 (n - n) (by simp; omega)]
    simp only [sub_self, ite_true]
    field_simp
  · intro m hm hmn
    rw [Finset.mem_Icc] at hm
    rw [sum_exp_nodeAngle_eq M hM0 (m - n) (by rw [abs_lt]; constructor <;> omega)]
    simp [sub_ne_zero.mpr hmn]
  · intro hn'
    exfalso
    exact hn' (Finset.mem_Icc.mpr ⟨hn1, hn2⟩)

theorem norm_quadWeight_le {M N : ℕ} (hM : 0 < M) {τ : ℝ} (hτ : 0 ≤ τ) (j : ℕ) :
    ‖quadWeight M N τ j‖ ≤ (M : ℝ)⁻¹ * ((2 * N + 1) * Real.exp (N * τ)) := by
  rw [quadWeight, norm_mul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖∑ m ∈ Icc (-(N : ℤ)) N, cexp (m * nodeAngle M j * I) * (Real.exp (m * τ) : ℂ)‖
      ≤ ∑ m ∈ Icc (-(N : ℤ)) N, ‖cexp (m * nodeAngle M j * I) * (Real.exp (m * τ) : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _m ∈ Icc (-(N : ℤ)) N, Real.exp (N * τ) := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [Finset.mem_Icc] at hm
        rw [norm_mul, show (m : ℂ) * nodeAngle M j * I = ((m * nodeAngle M j : ℝ) : ℂ) * I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hm.2) hτ)
    _ = (2 * N + 1) * Real.exp (N * τ) := by
        rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
        congr 1
        have : (N : ℤ) + 1 - -(N : ℤ) = ((2 * N + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.toNat_natCast]
        push_cast
        ring

/-- The discrete symbol is bounded by `(2N + 1) exp (N τ)` for every `n`. -/
theorem norm_quadSymbol_le {M N : ℕ} (hM : 0 < M) {τ : ℝ} (hτ : 0 ≤ τ) (n : ℤ) :
    ‖quadSymbol M N τ n‖ ≤ (2 * N + 1) * Real.exp (N * τ) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  calc ‖quadSymbol M N τ n‖
      ≤ ∑ j ∈ range M, ‖quadWeight M N τ j * cexp (-(n * nodeAngle M j * I))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j ∈ range M, (M : ℝ)⁻¹ * ((2 * N + 1) * Real.exp (N * τ)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        have h1 : ‖cexp (-(n * nodeAngle M j * I))‖ = 1 := by
          rw [show -((n : ℂ) * nodeAngle M j * I) = ((-(n * nodeAngle M j) : ℝ) : ℂ) * I by
            push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [h1, mul_one]
        exact norm_quadWeight_le hM hτ j
    _ = (2 * N + 1) * Real.exp (N * τ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

/-- The coefficient of the difference: `e^{in(ψ - iτ)} - ∑_j g_j e^{in(ψ - φ_j)}`
`= e^{inψ} (e^{nτ} - ∑_j g_j e^{-inφ_j})`. -/
theorem exp_sub_quad_eq (M N : ℕ) (ψ τ : ℝ) (n : ℤ) :
    cexp (n * (ψ - τ * I) * I) -
        ∑ j ∈ range M, quadWeight M N τ j * cexp (n * (ψ - nodeAngle M j) * I) =
      cexp (n * ψ * I) * ((Real.exp (n * τ) : ℂ) - quadSymbol M N τ n) := by
  have h1 : cexp (n * (ψ - τ * I) * I) = cexp (n * ψ * I) * (Real.exp (n * τ) : ℂ) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have h2 : ∀ j : ℕ, quadWeight M N τ j * cexp (n * (ψ - nodeAngle M j) * I) =
      cexp (n * ψ * I) * (quadWeight M N τ j * cexp (-(n * nodeAngle M j * I))) := by
    intro j
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    ring
  rw [h1, Finset.sum_congr rfl fun j _ => h2 j, ← Finset.mul_sum, quadSymbol, mul_sub]

theorem norm_exp_sub_quad_le {M N : ℕ} (hM : 2 * N + 1 ≤ M) (ψ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (n : ℤ) :
    ‖cexp (n * ψ * I) * ((Real.exp (n * τ) : ℂ) - quadSymbol M N τ n)‖ ≤
      if N < n.natAbs then (2 * N + 2) * Real.exp (n.natAbs * τ) else 0 := by
  have hu : ‖cexp (n * ψ * I)‖ = 1 := by
    rw [show (n : ℂ) * ψ * I = ((n * ψ : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, hu, one_mul]
  split_ifs with h
  · have hnτ : n * τ ≤ n.natAbs * τ := by
      refine mul_le_mul_of_nonneg_right ?_ hτ
      have : (n : ℝ) ≤ |(n : ℝ)| := le_abs_self _
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact this
    have hNτ : (N : ℝ) * τ ≤ n.natAbs * τ := by
      refine mul_le_mul_of_nonneg_right ?_ hτ
      exact_mod_cast h.le
    calc ‖(Real.exp (n * τ) : ℂ) - quadSymbol M N τ n‖
        ≤ ‖(Real.exp (n * τ) : ℂ)‖ + ‖quadSymbol M N τ n‖ := norm_sub_le _ _
      _ ≤ Real.exp (n.natAbs * τ) + (2 * N + 1) * Real.exp (n.natAbs * τ) := by
          gcongr
          · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_exp.mpr hnτ
          · exact (norm_quadSymbol_le (by omega) hτ n).trans
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hNτ) (by positivity))
      _ = (2 * N + 2) * Real.exp (n.natAbs * τ) := by ring
  · have hn : |n| ≤ (N : ℤ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast not_lt.mp h
    rw [quadSymbol_eq_of_le hM τ hn, sub_self, norm_zero]

/-- The tail `∑_{m > N} ρ^m / m!` is at most `ρ^{N+1}/(N+1)! · exp ρ`. -/
theorem tsum_tail_le {ρ : ℝ} (hρ : 0 ≤ ρ) (N : ℕ) :
    ∑' m : ℕ, (if N < m then ρ ^ m / m ! else 0) ≤ ρ ^ (N + 1) / (N + 1)! * Real.exp ρ := by
  have hexp : HasSum (fun i : ℕ => ρ ^ i / i !) (Real.exp ρ) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) ρ
    rwa [← Real.exp_eq_exp_ℝ] at h
  have hs : Summable fun m : ℕ => (if N < m then ρ ^ m / m ! else 0) :=
    Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
      (fun m => by split_ifs <;> [exact le_rfl; positivity]) hexp.summable
  rw [← hs.sum_add_tsum_nat_add (N + 1)]
  have hfin : ∑ i ∈ range (N + 1), (if N < i then ρ ^ i / i ! else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [Finset.mem_range] at hi
      simp only [show ¬ N < i by omega, ↓reduceIte]
  rw [hfin, zero_add]
  have hbound : ∀ i : ℕ, (if N < i + (N + 1) then ρ ^ (i + (N + 1)) / (i + (N + 1))! else 0) ≤
      ρ ^ (N + 1) / (N + 1)! * (ρ ^ i / i !) := by
    intro i
    simp only [show N < i + (N + 1) by omega, ↓reduceIte]
    have hfac : ((N + 1)! * i ! : ℝ) ≤ ((i + (N + 1))! : ℝ) := by
      have := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add
        (N + 1) i)
      rw [add_comm (N + 1) i] at this
      exact_mod_cast this
    calc ρ ^ (i + (N + 1)) / ((i + (N + 1))! : ℝ)
        ≤ ρ ^ (i + (N + 1)) / (((N + 1)! : ℝ) * (i ! : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
      _ = ρ ^ (N + 1) / (N + 1)! * (ρ ^ i / i !) := by rw [pow_add]; field_simp
  calc ∑' i : ℕ, (if N < i + (N + 1) then ρ ^ (i + (N + 1)) / (i + (N + 1))! else 0)
      ≤ ∑' i : ℕ, ρ ^ (N + 1) / (N + 1)! * (ρ ^ i / i !) :=
        (summable_nat_add_iff (N + 1)).mpr hs |>.tsum_le_tsum hbound
          (hexp.summable.mul_left _)
    _ = ρ ^ (N + 1) / (N + 1)! * Real.exp ρ := by rw [tsum_mul_left, hexp.tsum_eq]

/-- The one-sided tail term `[N < m] ρ^m / m!`. -/
def tailTerm (ρ : ℝ) (N m : ℕ) : ℝ := if N < m then ρ ^ m / m ! else 0

theorem tailTerm_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (N m : ℕ) : 0 ≤ tailTerm ρ N m := by
  unfold tailTerm; split_ifs <;> positivity

theorem summable_tailTerm {ρ : ℝ} (hρ : 0 ≤ ρ) (N : ℕ) : Summable (tailTerm ρ N) :=
  Summable.of_nonneg_of_le (tailTerm_nonneg hρ N)
    (fun m => by unfold tailTerm; split_ifs <;> [exact le_rfl; positivity])
    (Real.summable_pow_div_factorial ρ)

/-- The two-sided tail over `ℤ` is at most twice the one-sided tail. -/
theorem tsum_int_tail_le {ρ : ℝ} (hρ : 0 ≤ ρ) (N : ℕ) :
    ∑' n : ℤ, tailTerm ρ N n.natAbs ≤ 2 * (ρ ^ (N + 1) / (N + 1)! * Real.exp ρ) := by
  have hts := summable_tailTerm hρ N
  have hneg : ∀ m : ℕ, (-((m : ℤ) + 1)).natAbs = m + 1 := fun m => by omega
  have e1 : (fun m : ℕ => tailTerm ρ N ((m : ℤ)).natAbs) = tailTerm ρ N :=
    funext fun m => by rw [Int.natAbs_natCast]
  have e2 : (fun m : ℕ => tailTerm ρ N (-((m : ℤ) + 1)).natAbs) = fun m => tailTerm ρ N (m + 1) :=
    funext fun m => congrArg (tailTerm ρ N) (hneg m)
  have h1 : Summable fun m : ℕ => tailTerm ρ N ((m : ℤ)).natAbs := by rw [e1]; exact hts
  have h2 : Summable fun m : ℕ => tailTerm ρ N (-((m : ℤ) + 1)).natAbs := by
    rw [e2]; exact (summable_nat_add_iff 1).mpr hts
  have hsplit := tsum_of_nat_of_neg_add_one (f := fun n : ℤ => tailTerm ρ N n.natAbs) h1 h2
  have hs1 : ∑' m : ℕ, tailTerm ρ N ((m : ℤ)).natAbs = ∑' m, tailTerm ρ N m := by rw [e1]
  have hs2 : ∑' m : ℕ, tailTerm ρ N (-((m : ℤ) + 1)).natAbs = ∑' m, tailTerm ρ N (m + 1) := by
    rw [e2]
  rw [hsplit, hs1, hs2]
  have hshift : ∑' m, tailTerm ρ N (m + 1) ≤ ∑' m, tailTerm ρ N m := by
    rw [hts.tsum_eq_zero_add]
    linarith [tailTerm_nonneg hρ N 0]
  have htail : ∑' m, tailTerm ρ N m ≤ ρ ^ (N + 1) / (N + 1)! * Real.exp ρ := tsum_tail_le hρ N
  linarith

/-- The termwise bound `[N < |n|] (2N+2) ‖c_n(z)‖ exp (|n| τ)` on the error coefficients. -/
def tailBound (z : ℂ) (τ : ℝ) (N : ℕ) (n : ℤ) : ℝ :=
  if N < n.natAbs then (2 * N + 2) * (‖jaCoeff z n‖ * Real.exp (n.natAbs * τ)) else 0

theorem tailBound_nonneg (z : ℂ) (τ : ℝ) (N : ℕ) (n : ℤ) : 0 ≤ tailBound z τ N n := by
  unfold tailBound; split_ifs <;> positivity

theorem summable_tailBound (z : ℂ) (τ : ℝ) (N : ℕ) : Summable (tailBound z τ N) := by
  have h : Summable fun n : ℤ => (2 * N + 2 : ℝ) * (‖jaCoeff z n‖ * Real.exp (n.natAbs * τ)) :=
    (summable_norm_jaCoeff_mul_exp z τ).mul_left _
  refine Summable.of_nonneg_of_le (tailBound_nonneg z τ N) (fun n => ?_) h
  unfold tailBound
  split_ifs
  · exact le_rfl
  · positivity

theorem tailBound_le (z : ℂ) (τ : ℝ) (N : ℕ) (n : ℤ) :
    tailBound z τ N n ≤ (2 * N + 2) * Real.exp (‖z‖ ^ 2 / 4) *
      tailTerm (‖z‖ * Real.exp τ / 2) N n.natAbs := by
  unfold tailBound tailTerm
  split_ifs
  · have hc := norm_jaCoeff_le z n
    have hE : Real.exp (n.natAbs * τ) = Real.exp τ ^ n.natAbs := by rw [← Real.exp_nat_mul]
    have hρpow : (‖z‖ * Real.exp τ / 2) ^ n.natAbs =
        (‖z‖ / 2) ^ n.natAbs * Real.exp τ ^ n.natAbs := by
      rw [← mul_pow]; ring_nf
    calc (2 * N + 2) * (‖jaCoeff z n‖ * Real.exp (n.natAbs * τ))
        ≤ (2 * N + 2) * ((‖z‖ / 2) ^ n.natAbs / n.natAbs ! * Real.exp (‖z‖ ^ 2 / 4) *
            Real.exp (n.natAbs * τ)) := by gcongr
      _ = (2 * N + 2) * Real.exp (‖z‖ ^ 2 / 4) *
            ((‖z‖ * Real.exp τ / 2) ^ n.natAbs / n.natAbs !) := by
          rw [hρpow, hE]; ring
  · simp

theorem summable_tailTerm_natAbs {ρ : ℝ} (hρ : 0 ≤ ρ) (N : ℕ) :
    Summable fun n : ℤ => tailTerm ρ N n.natAbs := by
  have h := summable_tailTerm hρ N
  have e1 : (fun m : ℕ => tailTerm ρ N ((m : ℤ)).natAbs) = tailTerm ρ N :=
    funext fun m => by rw [Int.natAbs_natCast]
  have e2 : (fun m : ℕ => tailTerm ρ N (-(m : ℤ)).natAbs) = tailTerm ρ N :=
    funext fun m => by rw [Int.natAbs_neg, Int.natAbs_natCast]
  exact Summable.of_nat_of_neg (by rw [e1]; exact h) (by rw [e2]; exact h)

theorem quadError_eq (z : ℂ) (τ : ℝ) (N : ℕ) :
    (2 * N + 2) * Real.exp (‖z‖ ^ 2 / 4) * (2 * ((‖z‖ * Real.exp τ / 2) ^ (N + 1) / (N + 1)! *
      Real.exp (‖z‖ * Real.exp τ / 2))) = quadError z τ N := by
  unfold quadError
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  field_simp
  ring

/-- **Explicit quadrature error for a planar wave at a complex angle.** For every complex `z`,
real `ψ`, `τ ≥ 0` and `M ≥ 2N + 1`,
`‖exp (i z cos (ψ - iτ)) - ∑_{j < M} g_j exp (i z cos (ψ - φ_j))‖ ≤ quadError z τ N`. -/
theorem norm_planarWave_sub_quad_le (z : ℂ) (ψ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) {N M : ℕ}
    (hM : 2 * N + 1 ≤ M) :
    ‖cexp (I * z * Complex.cos (ψ - τ * I)) -
        ∑ j ∈ range M, quadWeight M N τ j * cexp (I * z * Complex.cos (ψ - nodeAngle M j))‖ ≤
      quadError z τ N := by
  have hρ0 : 0 ≤ ‖z‖ * Real.exp τ / 2 := by positivity
  have hT := hasSum_jacobiAnger z (ψ - τ * I)
  have hS : HasSum (fun n : ℤ => ∑ j ∈ range M,
      quadWeight M N τ j * (jaCoeff z n * cexp (n * (ψ - nodeAngle M j) * I)))
      (∑ j ∈ range M, quadWeight M N τ j * cexp (I * z * Complex.cos (ψ - nodeAngle M j))) := by
    refine hasSum_sum fun j _ => ?_
    exact (hasSum_jacobiAnger z (ψ - nodeAngle M j)).mul_left (quadWeight M N τ j)
  have hD := hT.sub hS
  have hDterm : ∀ n : ℤ, jaCoeff z n * cexp (n * (ψ - τ * I) * I) - ∑ j ∈ range M,
      quadWeight M N τ j * (jaCoeff z n * cexp (n * (ψ - nodeAngle M j) * I)) =
      jaCoeff z n * (cexp (n * ψ * I) * ((Real.exp (n * τ) : ℂ) - quadSymbol M N τ n)) := by
    intro n
    rw [← exp_sub_quad_eq M N ψ τ n, mul_sub (jaCoeff z n), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hDterm] at hD
  have hfb : ∀ n : ℤ, ‖jaCoeff z n * (cexp (n * ψ * I) *
      ((Real.exp (n * τ) : ℂ) - quadSymbol M N τ n))‖ ≤ tailBound z τ N n := by
    intro n
    rw [norm_mul]
    have h := norm_exp_sub_quad_le hM ψ hτ n
    unfold tailBound
    split_ifs with hn
    · simp only [hn, ↓reduceIte] at h
      calc ‖jaCoeff z n‖ * ‖cexp (n * ψ * I) * ((Real.exp (n * τ) : ℂ) - quadSymbol M N τ n)‖
          ≤ ‖jaCoeff z n‖ * ((2 * N + 2) * Real.exp (n.natAbs * τ)) :=
            mul_le_mul_of_nonneg_left h (norm_nonneg _)
        _ = (2 * N + 2) * (‖jaCoeff z n‖ * Real.exp (n.natAbs * τ)) := by ring
    · simp only [hn, ↓reduceIte] at h
      have : ‖cexp (n * ψ * I) * ((Real.exp (n * τ) : ℂ) - quadSymbol M N τ n)‖ = 0 :=
        le_antisymm h (norm_nonneg _)
      rw [this, mul_zero]
  have hbs := summable_tailBound z τ N
  have hts := summable_tailTerm_natAbs hρ0 N
  calc ‖cexp (I * z * Complex.cos (ψ - τ * I)) -
        ∑ j ∈ range M, quadWeight M N τ j * cexp (I * z * Complex.cos (ψ - nodeAngle M j))‖
      ≤ ∑' n, tailBound z τ N n := hD.norm_le_of_bounded hbs.hasSum hfb
    _ ≤ ∑' n : ℤ, (2 * N + 2) * Real.exp (‖z‖ ^ 2 / 4) *
          tailTerm (‖z‖ * Real.exp τ / 2) N n.natAbs :=
        hbs.tsum_le_tsum (tailBound_le z τ N) (hts.mul_left _)
    _ ≤ (2 * N + 2) * Real.exp (‖z‖ ^ 2 / 4) * (2 * ((‖z‖ * Real.exp τ / 2) ^ (N + 1) /
          (N + 1)! * Real.exp (‖z‖ * Real.exp τ / 2))) := by
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (tsum_int_tail_le hρ0 N) (by positivity)
    _ = quadError z τ N := quadError_eq z τ N

/-- The error bound tends to `0` as the cutoff `N → ∞`. -/
theorem tendsto_quadError (z : ℂ) (τ : ℝ) : Tendsto (quadError z τ) atTop (𝓝 0) := by
  have h := FloorSemiring.tendsto_pow_div_factorial_atTop (‖z‖ * Real.exp τ / 2)
  have := h.const_mul (4 * (‖z‖ * Real.exp τ / 2) * Real.exp (‖z‖ ^ 2 / 4) *
    Real.exp (‖z‖ * Real.exp τ / 2))
  rw [mul_zero] at this
  exact this

theorem quadError_nonneg (z : ℂ) (τ : ℝ) (N : ℕ) : 0 ≤ quadError z τ N := by
  unfold quadError
  positivity

/-- The bound is monotone in `‖z‖`. -/
theorem quadError_mono {z z' : ℂ} (h : ‖z‖ ≤ ‖z'‖) (τ : ℝ) (N : ℕ) :
    quadError z τ N ≤ quadError z' τ N := by
  unfold quadError
  have he : 0 < Real.exp τ := Real.exp_pos τ
  have h1 : ‖z‖ * Real.exp τ / 2 ≤ ‖z'‖ * Real.exp τ / 2 := by gcongr
  have h0 : 0 ≤ ‖z‖ * Real.exp τ / 2 := by positivity
  gcongr

end MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature
