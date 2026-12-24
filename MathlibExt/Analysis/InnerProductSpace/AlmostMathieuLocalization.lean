/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuSpectrumLyapunov
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuZeroBetaAndLiouville
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.MeasureTheory.Function.AEMeasurableOrder
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic Anderson Localization for the Supercritical Almost Mathieu Operator (`|λ| ≥ e^{2 β}`)

For irrational `α` with `0 < β := diophantineBetaFinite α < ∞` and supercritical coupling
`λ ≥ exp (2 * β)` (so Lyapunov exponent `L = log λ ≥ 2 * β`), we prove arithmetic Anderson
localization for Lebesgue-almost every phase `θ ∈ ℝ`: every polynomially bounded generalized
eigenfunction `u : ℤ → ℂ` of `H_{α, λ, θ}` at any spectral energy `E ∈ σ(H_{α, λ, θ})`
decays exponentially (`∃ η > 0, C > 0, ∀ n : ℤ, ‖u n‖ ≤ C * exp (-η * |n|)`).

## Architecture

1. **Dirichlet determinants & exact Poisson box formula:** `dirichletDet α λ θ E k` is the `(0, 0)`
   entry of the `k`-step transfer cocycle `almostMathieuCocycle α λ θ E k`. We establish the
   left/right recurrences, reversal symmetry `P_k(-θ - (k - 1) α, E) = P_k(θ, E)`, and the exact
   1D Green's-function (Poisson) formula on any finite box `[x₁, x₂]`.
2. **Chebyshev polynomial & Lagrange interpolation:** `P_k(φ - ((k - 1) / 2) α, E)` is a degree-`k`
   polynomial `Q_k(cos (2 π φ))` with leading coefficient `(-2 λ)^k`, yielding the sharp
   Lagrange lower bound over any `k + 1` phases `φ₀, ..., φ_k`.
3. **Best-approximation denominators `q_n` & trigonometric products:** Using the best-approximation
   sequence `q₀ = 1 < q₁ < q₂ < ...` and `∏_{m=1}^{q-1} 2 sin(π m / q) = q`, we prove polynomial
   lower bounds on shifted sine products and Borel–Cantelli full-measure phase conditions.
4. **Three-band localization (`L ≥ 2 β`):** Combining `exists_lyapunov_uniform_upper_bound` with
   non-resonant scale `q_n - 1` (zero `β` loss), resonant scale `2 q_n - 1` (using non-resonant
   boundary gain to strictly beat `L = 2 β`), multi-step Poisson iteration on
   `[2 q_n, q_{n+1}/(24(n+1)²)]`, and Stirling-cancelled multi-block scale `2 s q_n - 1` on
   `[q_{n+1}/(24(n+1)²), q_{n+1}/16]`, every polynomially bounded generalized eigenfunction
   decays exponentially for a.e. `θ`.
-/

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieuLocalization

open Complex MeasureTheory Filter Topology Polynomial
open scoped Matrix Matrix.Norms.Frobenius
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuSpectrumLyapunov
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuZeroBeta

section DirichletDetAndPoisson

/-- The `k`-step Dirichlet determinant `P_k(θ, E)`, defined as the `(0, 0)` entry of the
`k`-step transfer cocycle `almostMathieuCocycle α coupling θ E k`. -/
public noncomputable def dirichletDet (α coupling θ E : ℝ) (k : ℕ) : ℝ :=
  almostMathieuCocycle α coupling θ E k 0 0

/-- The `(1, 0)` entry of `A^{(k+1)}(θ)` equals `P_k(θ)`. -/
theorem cocycle_one_zero (α coupling θ E : ℝ) (k : ℕ) :
    almostMathieuCocycle α coupling θ E (k + 1) 1 0 = dirichletDet α coupling θ E k := by
  simp only [dirichletDet, almostMathieuCocycle_succ, Matrix.mul_apply, Fin.sum_univ_two,
    almostMathieuTransferMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_mul, zero_mul, add_zero]

/-- The `(0, 1)` entry of `A^{(k+1)}(θ)` equals `-P_k(θ + α)`. -/
theorem cocycle_zero_one (α coupling θ E : ℝ) (k : ℕ) :
    almostMathieuCocycle α coupling θ E (k + 1) 0 1 = -dirichletDet α coupling (θ + α) E k := by
  have hsplit : almostMathieuCocycle α coupling θ E (k + 1) =
      almostMathieuCocycle α coupling (θ + α) E k *
        almostMathieuTransferMatrix α coupling θ E 0 := by
    have h1 := almostMathieuCocycle_add α coupling θ E 1 k
    rw [add_comm] at h1
    simpa only [Nat.cast_one, one_mul, almostMathieuCocycle_succ, almostMathieuCocycle_zero,
      Nat.cast_zero, Matrix.mul_one] using h1
  rw [hsplit]
  simp only [dirichletDet, Matrix.mul_apply, Fin.sum_univ_two, almostMathieuTransferMatrix,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_neg, mul_one, mul_zero, add_zero]

@[simp]
public theorem dirichletDet_zero (α coupling θ E : ℝ) :
    dirichletDet α coupling θ E 0 = 1 := by
  simp [dirichletDet]

@[simp]
public theorem dirichletDet_one (α coupling θ E : ℝ) :
    dirichletDet α coupling θ E 1 = E - 2 * coupling * Real.cos (2 * Real.pi * θ) := by
  simp [dirichletDet, almostMathieuCocycle_succ, almostMathieuTransferMatrix,
    almostMathieuPotential]

/-- Forward two-step recurrence for `dirichletDet`. -/
public theorem dirichletDet_succ_succ (α coupling θ E : ℝ) (k : ℕ) :
    dirichletDet α coupling θ E (k + 2) =
      (E - almostMathieuPotential α coupling θ (k + 1 : ℕ)) *
        dirichletDet α coupling θ E (k + 1) -
        dirichletDet α coupling θ E k := by
  have h10 := cocycle_one_zero α coupling θ E k
  unfold dirichletDet
  rw [show k + 2 = (k + 1) + 1 from rfl, almostMathieuCocycle_succ]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, almostMathieuTransferMatrix, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [h10, dirichletDet]
  ring

/-- Backward (right-to-left) two-step recurrence for `dirichletDet`. -/
public theorem dirichletDet_succ_succ_right (α coupling θ E : ℝ) (k : ℕ) :
    dirichletDet α coupling θ E (k + 2) =
      (E - almostMathieuPotential α coupling θ 0) *
        dirichletDet α coupling (θ + α) E (k + 1) -
        dirichletDet α coupling (θ + 2 * α) E k := by
  have hsplit : almostMathieuCocycle α coupling θ E (k + 2) =
      almostMathieuCocycle α coupling (θ + α) E (k + 1) *
        almostMathieuTransferMatrix α coupling θ E 0 := by
    have h1 := almostMathieuCocycle_add α coupling θ E 1 (k + 1)
    rw [show 1 + (k + 1) = k + 2 by omega] at h1
    simpa only [Nat.cast_one, one_mul, almostMathieuCocycle_succ, almostMathieuCocycle_zero,
      Nat.cast_zero, Matrix.mul_one] using h1
  have h01 := cocycle_zero_one α coupling (θ + α) E k
  rw [show θ + α + α = θ + 2 * α by ring] at h01
  unfold dirichletDet
  rw [hsplit]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, almostMathieuTransferMatrix, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [h01, dirichletDet]
  ring

/-- Entry bound: `|P_k(θ, E)| ≤ ‖A^{(k)}(θ)‖` (Frobenius norm). -/
public theorem abs_dirichletDet_le_norm_cocycle (α coupling θ E : ℝ) (k : ℕ) :
    |dirichletDet α coupling θ E k| ≤ ‖almostMathieuCocycle α coupling θ E k‖ :=
  abs_apply_le_norm (almostMathieuCocycle α coupling θ E k) 0 0

/-- **Reversal symmetry:** `P_k(-θ - (k - 1) α, E) = P_k(θ, E)`. -/
public theorem dirichletDet_reverse (α coupling θ E : ℝ) (k : ℕ) :
    dirichletDet α coupling (-θ - ((k : ℝ) - 1) * α) E k = dirichletDet α coupling θ E k := by
  let J : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
  have hJ2 : J * J = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
  have hT_rev : ∀ (x : ℝ) (n : ℤ),
      (almostMathieuTransferMatrix α coupling x E n)ᵀ =
        J * almostMathieuTransferMatrix α coupling (-x - (n : ℝ) * α) E 0 * J := by
    intro x n
    have hcos : Real.cos (2 * Real.pi * (-x - (n : ℝ) * α)) =
        Real.cos (2 * Real.pi * (x + (n : ℝ) * α)) := by
      rw [show 2 * Real.pi * (-x - (n : ℝ) * α) = -(2 * Real.pi * (x + (n : ℝ) * α)) by ring,
        Real.cos_neg]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, almostMathieuTransferMatrix, almostMathieuPotential, Matrix.mul_apply,
        Fin.sum_univ_two, hcos]
  have hM_rev : ∀ (m : ℕ) (x : ℝ),
      (almostMathieuCocycle α coupling x E m)ᵀ =
        J * almostMathieuCocycle α coupling (-x - ((m : ℝ) - 1) * α) E m * J := by
    intro m
    induction m with
    | zero =>
      intro x
      simp [hJ2]
    | succ m ih =>
      intro x
      rw [almostMathieuCocycle_succ, Matrix.transpose_mul, ih x, hT_rev x m]
      have hsplit : almostMathieuCocycle α coupling (-x - (((m + 1 : ℕ) : ℝ) - 1) * α) E (m + 1) =
          almostMathieuCocycle α coupling (-x - ((m : ℝ) - 1) * α) E m *
            almostMathieuTransferMatrix α coupling (-x - (m : ℝ) * α) E 0 := by
        have h1 := almostMathieuCocycle_add α coupling (-x - (m : ℝ) * α) E 1 m
        rw [add_comm] at h1
        have harg1 : -x - (((m + 1 : ℕ) : ℝ) - 1) * α = -x - (m : ℝ) * α := by
          push_cast; ring
        have harg2 : -x - (m : ℝ) * α + (1 : ℕ) * α = -x - ((m : ℝ) - 1) * α := by
          push_cast; ring
        rw [harg1, h1, harg2]
        simp only [almostMathieuCocycle_succ, almostMathieuCocycle_zero, Nat.cast_zero,
          Matrix.mul_one]
      rw [hsplit]
      calc J * almostMathieuCocycle α coupling (-x - ((m : ℝ) - 1) * α) E m * J *
            (J * almostMathieuTransferMatrix α coupling (-x - (m : ℝ) * α) E 0 * J)
          = J * almostMathieuCocycle α coupling (-x - ((m : ℝ) - 1) * α) E m * (J * J) *
            almostMathieuTransferMatrix α coupling (-x - (m : ℝ) * α) E 0 * J := by
            simp only [Matrix.mul_assoc]
        _ = J * (almostMathieuCocycle α coupling (-x - ((m : ℝ) - 1) * α) E m *
            almostMathieuTransferMatrix α coupling (-x - (m : ℝ) * α) E 0) * J := by
            rw [hJ2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) (hM_rev k θ)
  simp only [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_two, J, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, zero_mul,
    mul_one, mul_zero, add_zero] at h00
  exact h00.symm

/-- Predicate that `u : ℤ → ℂ` satisfies the formal almost Mathieu eigenvalue equation at
`(α, coupling, θ, E)`. -/
public def IsAMSolution (α coupling θ E : ℝ) (u : ℤ → ℂ) : Prop :=
  ∀ n : ℤ, u (n + 1) + u (n - 1) +
    ((almostMathieuPotential α coupling θ n : ℝ) : ℂ) * u n = (E : ℂ) * u n

/-- **Exact 1D Green's Function / Poisson Box Formula:**
for any solution `u` of the almost Mathieu difference equation and any finite box `[x₁, x₂]`
of length `k = (x₂ - x₁ + 1).toNat` with `P_k(θ + x₁ α, E) ≠ 0`, every `x ∈ [x₁, x₂]` satisfies
`u x = (P_{x₂ - x}(θ + (x + 1) α) * u (x₁ - 1) + P_{x - x₁}(θ + x₁ α) * u (x₂ + 1)) / P_k`. -/
public theorem poisson_box_formula {α coupling θ E : ℝ} {u : ℤ → ℂ}
    (hu : IsAMSolution α coupling θ E u) {x₁ x₂ x : ℤ}
    (hx₁ : x₁ ≤ x) (hx₂ : x ≤ x₂)
    (hdet : dirichletDet α coupling (θ + (x₁ : ℝ) * α) E (x₂ - x₁ + 1).toNat ≠ 0) :
    u x =
      (((dirichletDet α coupling (θ + ((x + 1 : ℤ) : ℝ) * α) E (x₂ - x).toNat : ℝ) : ℂ) *
          u (x₁ - 1) +
        ((dirichletDet α coupling (θ + (x₁ : ℝ) * α) E (x - x₁).toNat : ℝ) : ℂ) *
          u (x₂ + 1)) /
      ((dirichletDet α coupling (θ + (x₁ : ℝ) * α) E (x₂ - x₁ + 1).toNat : ℝ) : ℂ) := by
  set k : ℕ := (x₂ - x₁ + 1).toNat
  have hk_eq : (k : ℤ) = x₂ - x₁ + 1 := Int.toNat_of_nonneg (by omega)
  have hk_pos : 1 ≤ k := by omega
  set θ₀ : ℝ := θ + (x₁ : ℝ) * α
  set D : ℝ := dirichletDet α coupling θ₀ E k
  -- Define left and right fundamental solutions on `0 ≤ j ≤ k + 1` (shifted by +1 so index 0 is
  -- x₁-1).
  let wL : ℕ → ℂ := fun m =>
    match m with
    | 0 => 0
    | m' + 1 => ((dirichletDet α coupling θ₀ E m' : ℝ) : ℂ)
  let wR : ℕ → ℂ := fun m =>
    if m ≤ k then
      ((dirichletDet α coupling (θ₀ + (m : ℝ) * α) E (k - m) : ℝ) : ℂ)
    else 0
  let v : ℕ → ℂ := fun m =>
    (D : ℂ) * u (x₁ - 1 + (m : ℤ)) - wR m * u (x₁ - 1) - wL m * u (x₂ + 1)
  have hv0 : v 0 = 0 := by
    simp only [v, wR, wL, D, Nat.zero_le, ite_true, Nat.sub_zero, Nat.cast_zero, zero_mul,
      add_zero, zero_mul, sub_zero]
    ring
  have hvk1 : v (k + 1) = 0 := by
    have hnotle : ¬ (k + 1 ≤ k) := by omega
    have hx_end : x₁ - 1 + ((k + 1 : ℕ) : ℤ) = x₂ + 1 := by omega
    simp only [v, wR, wL, D, hnotle, ite_false, zero_mul, sub_zero, hx_end]
    ring
  -- Check that `wL`, `wR`, and `u (x₁ - 1 + m)` all satisfy the 2-step recurrence for `1 ≤ m ≤ k`.
  have hpot : ∀ m : ℕ,
      almostMathieuPotential α coupling θ (x₁ - 1 + ((m + 1 : ℕ) : ℤ)) =
        almostMathieuPotential α coupling θ₀ (m : ℤ) := fun m => by
    simp only [almostMathieuPotential, θ₀]
    congr 2; push_cast; ring
  have hwL_rec : ∀ m : ℕ,
      wL (m + 2) + wL m =
        ((E - almostMathieuPotential α coupling θ₀ (m : ℤ) : ℝ) : ℂ) * wL (m + 1) := by
    intro m
    cases m with
    | zero =>
      simp [wL, dirichletDet_one, dirichletDet_zero, almostMathieuPotential]
    | succ m' =>
      simp only [wL]
      have hr := dirichletDet_succ_succ α coupling θ₀ E m'
      have hp : almostMathieuPotential α coupling θ₀ ((m' + 1 : ℕ) : ℤ) =
          almostMathieuPotential α coupling θ₀ (m' + 1 : ℕ) := rfl
      rw [hp]
      exact_mod_cast (by linarith : dirichletDet α coupling θ₀ E (m' + 2) +
        dirichletDet α coupling θ₀ E m' =
        (E - almostMathieuPotential α coupling θ₀ (m' + 1 : ℕ)) *
          dirichletDet α coupling θ₀ E (m' + 1))
  have hwR_rec : ∀ m : ℕ, m + 1 ≤ k →
      wR (m + 2) + wR m =
        ((E - almostMathieuPotential α coupling θ₀ (m : ℤ) : ℝ) : ℂ) * wR (m + 1) := by
    intro m hm
    by_cases hlast : m + 1 = k
    · have hnot : ¬ (m + 2 ≤ k) := by omega
      have hle0 : m ≤ k := by omega
      have hksub : k - m = 1 := by omega
      have hksub1 : k - (m + 1) = 0 := by omega
      simp only [wR, hnot, ite_false, hle0, hm, ite_true, hksub, hksub1, dirichletDet_one,
        dirichletDet_zero, zero_add, almostMathieuPotential]
      push_cast; ring
    · have hle2 : m + 2 ≤ k := by omega
      have hle0 : m ≤ k := by omega
      set d : ℕ := k - (m + 2)
      have hd0 : k - m = d + 2 := by omega
      have hd1 : k - (m + 1) = d + 1 := by omega
      simp only [wR, hle2, hle0, hm, ite_true, hd0, hd1]
      have hr := dirichletDet_succ_succ_right α coupling (θ₀ + (m : ℝ) * α) E d
      have harg1 : θ₀ + (m : ℝ) * α + α = θ₀ + ((m + 1 : ℕ) : ℝ) * α := by push_cast; ring
      have harg2 : θ₀ + (m : ℝ) * α + 2 * α = θ₀ + ((m + 2 : ℕ) : ℝ) * α := by push_cast; ring
      have hp : almostMathieuPotential α coupling (θ₀ + (m : ℝ) * α) 0 =
          almostMathieuPotential α coupling θ₀ (m : ℤ) := by
        simp only [almostMathieuPotential]; congr 2; push_cast; ring
      rw [harg1, harg2, hp] at hr
      exact_mod_cast (by linarith :
        dirichletDet α coupling (θ₀ + ((m + 2 : ℕ) : ℝ) * α) E d +
          dirichletDet α coupling (θ₀ + (m : ℝ) * α) E (d + 2) =
        (E - almostMathieuPotential α coupling θ₀ (m : ℤ)) *
          dirichletDet α coupling (θ₀ + ((m + 1 : ℕ) : ℝ) * α) E (d + 1))
  have hv_rec : ∀ m : ℕ, m + 1 ≤ k →
      v (m + 2) + v m =
        ((E - almostMathieuPotential α coupling θ₀ (m : ℤ) : ℝ) : ℂ) * v (m + 1) := by
    intro m hm
    have hu_m := hu (x₁ - 1 + ((m + 1 : ℕ) : ℤ))
    rw [hpot m] at hu_m
    have hidx1 : x₁ - 1 + ((m + 1 : ℕ) : ℤ) + 1 = x₁ - 1 + ((m + 2 : ℕ) : ℤ) := by push_cast; ring
    have hidx2 : x₁ - 1 + ((m + 1 : ℕ) : ℤ) - 1 = x₁ - 1 + (m : ℤ) := by push_cast; ring
    rw [hidx1, hidx2] at hu_m
    have hu_eq : u (x₁ - 1 + ((m + 2 : ℕ) : ℤ)) + u (x₁ - 1 + (m : ℤ)) =
        ((E - almostMathieuPotential α coupling θ₀ (m : ℤ) : ℝ) : ℂ) *
          u (x₁ - 1 + ((m + 1 : ℕ) : ℤ)) := by
      rw [Complex.ofReal_sub]; linear_combination hu_m
    have hR := hwR_rec m hm
    have hL := hwL_rec m
    dsimp only [v]
    linear_combination (D : ℂ) * hu_eq - u (x₁ - 1) * hR - u (x₂ + 1) * hL
  -- Induction: `v m = wL m * v 1` for all `m ≤ k + 1`.
  have hv_prop : ∀ m : ℕ, m ≤ k + 1 → v m = wL m * v 1 := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ih =>
      intro hm
      match m with
      | 0 => simp [hv0, wL]
      | 1 => simp [wL]
      | m' + 2 =>
        have hm1 : m' + 1 ≤ k := by omega
        have hrec := hv_rec m' hm1
        have hL := hwL_rec m'
        have ih0 := ih m' (by omega) (by omega)
        have ih1 := ih (m' + 1) (by omega) (by omega)
        linear_combination hrec - v 1 * hL - ih0 +
          ((E - almostMathieuPotential α coupling θ₀ (m' : ℤ) : ℝ) : ℂ) * ih1
  have hv1_zero : v 1 = 0 := by
    have hk := hv_prop (k + 1) le_rfl
    rw [hvk1] at hk
    simp only [wL] at hk
    have hDC : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdet
    exact (mul_eq_zero.mp hk.symm).resolve_left hDC
  -- Apply at `m = (x - x₁).toNat + 1`.
  set j : ℕ := (x - x₁).toNat
  have hj_eq : (j : ℤ) = x - x₁ := Int.toNat_of_nonneg (by omega)
  have hj_le : j + 1 ≤ k := by omega
  have hvj := hv_prop (j + 1) (by omega)
  rw [hv1_zero, mul_zero] at hvj
  have hx_eq : x₁ - 1 + ((j + 1 : ℕ) : ℤ) = x := by omega
  have hk_sub : k - (j + 1) = (x₂ - x).toNat := by omega
  have hargR : θ₀ + ((j + 1 : ℕ) : ℝ) * α = θ + ((x + 1 : ℤ) : ℝ) * α := by
    dsimp only [θ₀]
    have : ((j + 1 : ℕ) : ℝ) = (x - x₁ + 1 : ℤ) := by
      exact_mod_cast (by omega : (j + 1 : ℤ) = x - x₁ + 1)
    rw [this]; push_cast; ring
  simp only [v, wR, wL, hj_le, ite_true, hx_eq, hk_sub, hargR] at hvj
  have hDC : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdet
  rw [eq_div_iff hDC]
  linear_combination hvj

end DirichletDetAndPoisson

section ChebyshevLagrange

/-- Polynomial version of `hermanMatrix` over `ℂ[X]`. -/
private noncomputable def hermanPolyMat (α coupling E : ℝ) (n : ℕ) :
    Matrix (Fin 2) (Fin 2) ℂ[X] :=
  !![C (E : ℂ) * X - C (coupling : ℂ) *
      (C (cexp (2 * Real.pi * (n : ℝ) * α * I)) * X ^ 2 +
        C (cexp (-(2 * Real.pi * (n : ℝ) * α * I)))), -X; X, 0]

/-- Polynomial version of `hermanProd` over `ℂ[X]`. -/
private noncomputable def hermanPolyProd (α coupling E : ℝ) :
    ℕ → Matrix (Fin 2) (Fin 2) ℂ[X]
  | 0 => 1
  | n + 1 => hermanPolyMat α coupling E n * hermanPolyProd α coupling E n

private theorem eval_hermanPolyMat (α coupling E : ℝ) (n : ℕ) (z : ℂ) (i j : Fin 2) :
    (hermanPolyMat α coupling E n i j).eval z = hermanMatrix α coupling E n z i j := by
  fin_cases i <;> fin_cases j
  · change ((hermanPolyMat α coupling E n) 0 0).eval z = hermanMatrix α coupling E n z 0 0
    simp only [hermanPolyMat, hermanMatrix, Matrix.of_apply, Matrix.cons_val_zero,
      Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Complex.ofReal_natCast]
    ring
  · change ((hermanPolyMat α coupling E n) 0 1).eval z = hermanMatrix α coupling E n z 0 1
    simp only [hermanPolyMat, hermanMatrix, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Polynomial.eval_neg, Polynomial.eval_X]
  · change ((hermanPolyMat α coupling E n) 1 0).eval z = hermanMatrix α coupling E n z 1 0
    simp only [hermanPolyMat, hermanMatrix, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Polynomial.eval_X]
  · change ((hermanPolyMat α coupling E n) 1 1).eval z = hermanMatrix α coupling E n z 1 1
    simp only [hermanPolyMat, hermanMatrix, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Polynomial.eval_zero]

private theorem eval_hermanPolyProd (α coupling E : ℝ) (k : ℕ) (z : ℂ) (i j : Fin 2) :
    (hermanPolyProd α coupling E k i j).eval z = hermanProd α coupling E k z i j := by
  induction k generalizing i j with
  | zero =>
    fin_cases i <;> fin_cases j <;> simp [hermanPolyProd, hermanProd]
  | succ k ih =>
    simp only [hermanPolyProd, hermanProd, Matrix.mul_apply, Fin.sum_univ_two,
      Polynomial.eval_add, Polynomial.eval_mul, eval_hermanPolyMat, ih]

private theorem hermanPolyProd_deg_and_top (α coupling E : ℝ) (k : ℕ) :
    (∀ d, 2 * k < d → (hermanPolyProd α coupling E k 0 0).coeff d = 0) ∧
    (∀ d, 2 * k < d + 1 → (hermanPolyProd α coupling E k 1 0).coeff d = 0) ∧
    (hermanPolyProd α coupling E k 0 0).coeff (2 * k) =
      ∏ n ∈ Finset.range k, (-(coupling : ℂ) * cexp (2 * Real.pi * (n : ℝ) * α * I)) := by
  induction k with
  | zero =>
    refine ⟨fun d hd => ?_, fun d _ => ?_, ?_⟩
    · simp only [hermanPolyProd, Matrix.one_apply_eq, Polynomial.coeff_one]
      simp [show d ≠ 0 by omega]
    · simp [hermanPolyProd]
    · simp [hermanPolyProd]
  | succ k ih =>
    rcases ih with ⟨h00_deg, h10_deg, h00_top⟩
    have h10_eq : hermanPolyProd α coupling E (k + 1) 1 0 =
        X * hermanPolyProd α coupling E k 0 0 := by
      simp [hermanPolyProd, hermanPolyMat, Matrix.mul_apply, Fin.sum_univ_two]
    have h00_eq : hermanPolyProd α coupling E (k + 1) 0 0 =
        (C (E : ℂ) * X - C (coupling : ℂ) *
          (C (cexp (2 * Real.pi * (k : ℝ) * α * I)) * X ^ 2 +
            C (cexp (-(2 * Real.pi * (k : ℝ) * α * I))))) *
          hermanPolyProd α coupling E k 0 0 -
        X * hermanPolyProd α coupling E k 1 0 := by
      simp only [hermanPolyProd, hermanPolyMat, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        neg_mul]
      ring
    have hcoeff_X_mul : ∀ (p : ℂ[X]) (d : ℕ),
      (X * p).coeff d = if d = 0 then 0 else p.coeff (d - 1) := by
      intro p d
      cases d with
      | zero => simp
      | succ d' => simp [Polynomial.coeff_X_mul]
    have hcoeff_X2_mul : ∀ (p : ℂ[X]) (d : ℕ),
        (X ^ 2 * p).coeff d = if d < 2 then 0 else p.coeff (d - 2) := by
      intro p d
      match d with
      | 0 => simp [sq, mul_assoc]
      | 1 => simp [sq, mul_assoc]
      | d' + 2 =>
        have h1 : ¬ (d' + 2 < 2) := by omega
        simp only [h1, ↓reduceIte, show d' + 2 - 2 = d' by omega, sq, mul_assoc,
          Polynomial.coeff_X_mul]
    refine ⟨fun d hd => ?_, fun d hd => ?_, ?_⟩
    · rw [h00_eq]
      have hrew : (C (E : ℂ) * X - C (coupling : ℂ) *
            (C (cexp (2 * Real.pi * (k : ℝ) * α * I)) * X ^ 2 +
              C (cexp (-(2 * Real.pi * (k : ℝ) * α * I))))) *
            hermanPolyProd α coupling E k 0 0 -
          X * hermanPolyProd α coupling E k 1 0 =
          C (E : ℂ) * (X * hermanPolyProd α coupling E k 0 0) -
          C ((coupling : ℂ) * cexp (2 * Real.pi * (k : ℝ) * α * I)) *
            (X ^ 2 * hermanPolyProd α coupling E k 0 0) -
          C ((coupling : ℂ) * cexp (-(2 * Real.pi * (k : ℝ) * α * I))) *
            hermanPolyProd α coupling E k 0 0 -
          X * hermanPolyProd α coupling E k 1 0 := by
        simp only [map_mul]; ring
      rw [hrew, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        hcoeff_X_mul, hcoeff_X2_mul, hcoeff_X_mul]
      have hd0 : d ≠ 0 := by omega
      have hd2 : ¬ (d < 2) := by omega
      simp only [hd0, hd2, ↓reduceIte, h00_deg (d - 1) (by omega),
        h00_deg (d - 2) (by omega), h00_deg d (by omega), h10_deg (d - 1) (by omega)]
      simp
    · rw [h10_eq, hcoeff_X_mul]
      split_ifs with hd0
      · rfl
      · exact h00_deg (d - 1) (by omega)
    · rw [h00_eq, Finset.prod_range_succ]
      have hrew : (C (E : ℂ) * X - C (coupling : ℂ) *
            (C (cexp (2 * Real.pi * (k : ℝ) * α * I)) * X ^ 2 +
              C (cexp (-(2 * Real.pi * (k : ℝ) * α * I))))) *
            hermanPolyProd α coupling E k 0 0 -
          X * hermanPolyProd α coupling E k 1 0 =
          C (E : ℂ) * (X * hermanPolyProd α coupling E k 0 0) -
          C ((coupling : ℂ) * cexp (2 * Real.pi * (k : ℝ) * α * I)) *
            (X ^ 2 * hermanPolyProd α coupling E k 0 0) -
          C ((coupling : ℂ) * cexp (-(2 * Real.pi * (k : ℝ) * α * I))) *
            hermanPolyProd α coupling E k 0 0 -
          X * hermanPolyProd α coupling E k 1 0 := by
        simp only [map_mul]; ring
      rw [hrew, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_sub,
        Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        hcoeff_X_mul, hcoeff_X2_mul, hcoeff_X_mul]
      have hd0 : 2 * (k + 1) ≠ 0 := by omega
      have hd2 : ¬ (2 * (k + 1) < 2) := by omega
      simp only [hd0, hd2, ↓reduceIte,
        show 2 * (k + 1) - 2 = 2 * k by omega,
        h00_deg (2 * (k + 1) - 1) (by omega), h00_deg (2 * (k + 1)) (by omega),
        h10_deg (2 * (k + 1) - 1) (by omega), h00_top]
      ring

/-- **Chebyshev polynomial representation of `dirichletDet`:**
for every `k : ℕ`, there exists `Q : ℝ[X]` of degree `≤ k` with `Q.coeff k = (-2 * coupling) ^ k`
such that `Q.eval (Real.cos (2 * Real.pi * φ)) = dirichletDet α coupling (φ - ((k : ℝ) - 1) / 2 * α)
E k`
for all `φ : ℝ`. -/
public theorem exists_poly_cos_dirichletDet (α coupling E : ℝ) (k : ℕ) :
    ∃ Q : ℝ[X],
      (∀ d, k < d → Q.coeff d = 0) ∧
      Q.coeff k = (-2 * coupling) ^ k ∧
      ∀ φ : ℝ, Q.eval (Real.cos (2 * Real.pi * φ)) =
        dirichletDet α coupling (φ - ((k : ℝ) - 1) / 2 * α) E k := by
  set ω : ℂ := cexp (-Real.pi * ((k : ℝ) - 1) * α * I)
  have hω_ne : ω ≠ 0 := Complex.exp_ne_zero _
  set p : ℂ[X] := hermanPolyProd α coupling E k 0 0
  set q : ℂ[X] := C (ω⁻¹ ^ k) * p.comp (C ω * X)
  have hp_deg : ∀ d, 2 * k < d → p.coeff d = 0 := (hermanPolyProd_deg_and_top α coupling E k).1
  have hp_top : p.coeff (2 * k) =
      ∏ n ∈ Finset.range k, (-(coupling : ℂ) * cexp (2 * Real.pi * (n : ℝ) * α * I)) :=
    (hermanPolyProd_deg_and_top α coupling E k).2.2
  have hq_coeff : ∀ d : ℕ, q.coeff d = ω⁻¹ ^ k * ω ^ d * p.coeff d := by
    intro d
    dsimp only [q]
    rw [Polynomial.coeff_C_mul]
    have hcomp : (p.comp (C ω * X)).coeff d = ω ^ d * p.coeff d := by
      rw [Polynomial.comp_eq_sum_left, Polynomial.coeff_sum, Polynomial.sum_def]
      have hterm : ∀ b : ℕ, (C (p.coeff b) * (C ω * X) ^ b).coeff d =
          if b = d then ω ^ b * p.coeff b else 0 := fun b => by
        rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]
        by_cases hbd : b = d
        · subst hbd; simp [mul_comm]
        · have hdb : d ≠ b := Ne.symm hbd
          simp [hbd, hdb]
      simp_rw [hterm]
      by_cases hd : d ∈ p.support
      · rw [Finset.sum_eq_single d]
        · simp
        · intro b _ hbd; simp [hbd]
        · intro hnot; exact absurd hd hnot
      · have hpd : p.coeff d = 0 := Polynomial.notMem_support_iff.mp hd
        rw [hpd, mul_zero]
        refine Finset.sum_eq_zero fun b hb => ?_
        have hbd : b ≠ d := fun h => hd (h ▸ hb)
        simp [hbd]
    rw [hcomp]; ring
  have hq_deg : ∀ d, 2 * k < d → q.coeff d = 0 := fun d hd => by
    rw [hq_coeff d, hp_deg d hd, mul_zero]
  have hq_top : q.coeff (2 * k) = (-(coupling : ℂ)) ^ k := by
    rw [hq_coeff (2 * k), hp_top, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hprod_exp : (∏ n ∈ Finset.range k, cexp (2 * Real.pi * (n : ℝ) * α * I)) =
        cexp (Real.pi * (k : ℝ) * ((k : ℝ) - 1) * α * I) := by
      rw [← Complex.exp_sum]
      congr 1
      have hsum : ∀ N : ℕ, (∑ n ∈ Finset.range N, (n : ℂ)) = (N : ℂ) * ((N : ℂ) - 1) / 2 := by
        intro N
        induction N with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]; push_cast; ring
      have hfac : (∑ n ∈ Finset.range k, 2 * (Real.pi : ℂ) * (n : ℝ) * (α : ℂ) * I) =
          (2 * (Real.pi : ℂ) * (α : ℂ) * I) * ∑ n ∈ Finset.range k, (n : ℂ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by push_cast; ring
      rw [hfac, hsum k]; push_cast; ring
    rw [hprod_exp]
    have hpow : ω⁻¹ ^ k * ω ^ (2 * k) = ω ^ k := by
      rw [two_mul, pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hω_ne, one_pow, one_mul]
    rw [hpow]
    have hωk : ω ^ k = cexp (-(Real.pi * (k : ℝ) * ((k : ℝ) - 1) * α * I)) := by
      dsimp only [ω]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hωk, mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  -- Evaluate `q` on the unit circle `z = e^{2πi φ}`.
  have hq_eval : ∀ φ : ℝ,
      q.eval (cexp (2 * Real.pi * φ * I)) =
        cexp (2 * Real.pi * (k : ℝ) * φ * I) *
          (dirichletDet α coupling (φ - ((k : ℝ) - 1) / 2 * α) E k : ℂ) := by
    intro φ
    dsimp only [q, p]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, eval_hermanPolyProd]
    have harg : ω * cexp (2 * Real.pi * φ * I) =
        cexp (2 * Real.pi * (φ - ((k : ℝ) - 1) / 2 * α) * I) := by
      dsimp only [ω]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have harg' : cexp (2 * Real.pi * (φ - ((k : ℝ) - 1) / 2 * α) * I) =
        cexp (2 * Real.pi * ((φ - ((k : ℝ) - 1) / 2 * α : ℝ) : ℂ) * I) := by
      congr 1; push_cast; ring
    rw [harg, harg']
    have hprod := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0)
      (hermanProd_exp α coupling (φ - ((k : ℝ) - 1) / 2 * α) E k)
    simp only [Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, ofRealHom_eq_coe,
      smul_eq_mul] at hprod
    rw [hprod, ← harg', ← harg, mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ hω_ne, one_pow, one_mul, ← Complex.exp_nat_mul]
    congr 1
    congr 1; push_cast; ring
  -- Orthogonality of `e^{2πi m φ}` extracts coefficients of `q`, proving `q.coeff (2k - d) =
  -- q.coeff d`
  -- and `(q.coeff d).im = 0`.
  have hsum_q : ∀ φ : ℝ,
      (dirichletDet α coupling (φ - ((k : ℝ) - 1) / 2 * α) E k : ℂ) =
        ∑ d ∈ Finset.range (2 * k + 1),
          q.coeff d * cexp (2 * Real.pi * ((d : ℝ) - (k : ℝ)) * φ * I) := by
    intro φ
    have hev := hq_eval φ
    have hpoly : q.eval (cexp (2 * Real.pi * φ * I)) =
        ∑ d ∈ Finset.range (2 * k + 1),
          q.coeff d * cexp (2 * Real.pi * φ * I) ^ d := by
      rw [Polynomial.eval_eq_sum_range' (n := 2 * k + 1) (by
        by_cases hq0 : q = 0
        · simp [hq0]
        · exact Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hq_deg))]
    have hmul : (dirichletDet α coupling (φ - ((k : ℝ) - 1) / 2 * α) E k : ℂ) =
        cexp (-(2 * Real.pi * (k : ℝ) * φ * I)) * q.eval (cexp (2 * Real.pi * φ * I)) := by
      rw [hev, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    rw [hmul, hpoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Complex.exp_nat_mul, mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hortho : ∀ m : ℤ,
      (∫ φ in (0 : ℝ)..1, cexp (2 * Real.pi * (m : ℝ) * φ * I)) = if m = 0 then 1 else 0 := by
    intro m
    split_ifs with hm
    · subst hm; simp
    · have hc_ne : (2 * (Real.pi : ℂ) * (m : ℂ) * I) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_) Complex.I_ne_zero
        · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        · exact Int.cast_ne_zero.mpr hm
      have hint : (∫ φ in (0 : ℝ)..1, cexp ((2 * Real.pi * (m : ℂ) * I) * (φ : ℂ))) =
          (cexp ((2 * Real.pi * (m : ℂ) * I) * (1 : ℂ)) -
            cexp ((2 * Real.pi * (m : ℂ) * I) * (0 : ℂ))) / (2 * Real.pi * (m : ℂ) * I) :=
        integral_exp_mul_complex hc_ne
      have hcongr : (∫ φ in (0 : ℝ)..1, cexp (2 * Real.pi * (m : ℝ) * φ * I)) =
          ∫ φ in (0 : ℝ)..1, cexp ((2 * Real.pi * (m : ℂ) * I) * (φ : ℂ)) :=
        intervalIntegral.integral_congr fun φ _ => by congr 1; push_cast; ring
      rw [hcongr, hint]
      have h1 : cexp ((2 * Real.pi * (m : ℂ) * I) * (1 : ℂ)) = 1 := by
        rw [mul_one, show 2 * (Real.pi : ℂ) * (m : ℂ) * I = (m : ℂ) * (2 * Real.pi * I) by ring,
          Complex.exp_int_mul_two_pi_mul_I]
      rw [h1, mul_zero, Complex.exp_zero, sub_self, zero_div]
  have hcoeff_int : ∀ j ∈ Finset.range (2 * k + 1),
      q.coeff j = ∫ φ in (0 : ℝ)..1,
        (dirichletDet α coupling (φ - ((k : ℝ) - 1) / 2 * α) E k : ℂ) *
          cexp (-(2 * Real.pi * ((j : ℝ) - (k : ℝ)) * φ * I)) := by
    intro j hj
    have hcongr : (∫ φ in (0 : ℝ)..1,
          (dirichletDet α coupling (φ - ((k : ℝ) - 1) / 2 * α) E k : ℂ) *
            cexp (-(2 * Real.pi * ((j : ℝ) - (k : ℝ)) * φ * I))) =
        ∫ φ in (0 : ℝ)..1, ∑ d ∈ Finset.range (2 * k + 1),
          q.coeff d * cexp (2 * Real.pi * (((d : ℤ) - (j : ℤ) : ℤ) : ℝ) * φ * I) := by
      refine intervalIntegral.integral_congr fun φ _ => ?_
      rw [hsum_q φ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hcongr, intervalIntegral.integral_finsetSum]
    · simp only [intervalIntegral.integral_const_mul, hortho]
      rw [Finset.sum_eq_single j]
      · simp
      · intro d _ hdj
        simp [sub_ne_zero.mpr (Nat.cast_injective.ne hdj)]
      · intro hnot; exact absurd hj hnot
    · intro d _
      exact (continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))).intervalIntegrable 0
        1
  have hpal : ∀ j ∈ Finset.range (2 * k + 1), q.coeff (2 * k - j) = q.coeff j := by
    intro j hj
    have hj_le : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h2k_mem : 2 * k - j ∈ Finset.range (2 * k + 1) := Finset.mem_range.mpr (by omega)
    rw [hcoeff_int (2 * k - j) h2k_mem, hcoeff_int j hj]
    -- Substitute `φ ↦ 1 - φ` and use reversal symmetry + 1-periodicity of `dirichletDet`!
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun φ : ℝ =>
        (dirichletDet α coupling (φ - ((k : ℝ) - 1) / 2 * α) E k : ℂ) *
          cexp (-(2 * Real.pi * (((2 * k - j : ℕ) : ℝ) - (k : ℝ)) * φ * I))) (1 : ℝ) (a := 0) (b :=
            1)
    simp only [sub_zero, sub_self] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    have hrev : dirichletDet α coupling (1 - φ - ((k : ℝ) - 1) / 2 * α) E k =
        dirichletDet α coupling (φ - ((k : ℝ) - 1) / 2 * α) E k := by
      have hper : dirichletDet α coupling (1 - φ - ((k : ℝ) - 1) / 2 * α) E k =
          dirichletDet α coupling (-φ - ((k : ℝ) - 1) / 2 * α) E k := by
        have h1 : 1 - φ - ((k : ℝ) - 1) / 2 * α = (-φ - ((k : ℝ) - 1) / 2 * α) + 1 := by ring
        rw [h1]
        simp only [dirichletDet]
        rw [almostMathieuCocycle_add_one]
      rw [hper]
      have harg : -φ - ((k : ℝ) - 1) / 2 * α =
          -(φ - ((k : ℝ) - 1) / 2 * α) - ((k : ℝ) - 1) * α := by ring
      rw [harg, dirichletDet_reverse]
    rw [hrev]
    congr 1
    have hcast : (((2 * k - j : ℕ) : ℝ) : ℂ) - ((k : ℝ) : ℂ) = -(((j : ℝ) : ℂ) - ((k : ℝ) : ℂ)) :=
      by
      have h1 : ((2 * k - j : ℕ) : ℝ) = 2 * (k : ℝ) - (j : ℝ) := by
        rw [Nat.cast_sub hj_le]; push_cast; ring
      exact_mod_cast (by linarith : ((2 * k - j : ℕ) : ℝ) - (k : ℝ) = -((j : ℝ) - (k : ℝ)))
    rw [hcast]
    have hexp_eq :
      cexp (-(2 * Real.pi * (-(((j : ℝ) : ℂ) - ((k : ℝ) : ℂ))) * ((1 - φ : ℝ) : ℂ) * I)) =
        cexp ((((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I)) *
          cexp (-(2 * Real.pi * (((j : ℝ) : ℂ) - ((k : ℝ) : ℂ)) * (φ : ℂ) * I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp_eq, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  have hreal : ∀ j ∈ Finset.range (2 * k + 1), (q.coeff j).im = 0 := by
    intro j hj
    have hbar : starRingEnd ℂ (q.coeff j) = q.coeff (2 * k - j) := by
      have hj_le : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h2k_mem : 2 * k - j ∈ Finset.range (2 * k + 1) := Finset.mem_range.mpr (by omega)
      rw [hcoeff_int j hj, hcoeff_int (2 * k - j) h2k_mem]
      have hcont_det : Continuous fun φ : ℝ =>
          dirichletDet α coupling (φ - ((k : ℝ) - 1) / 2 * α) E k := by
        simp only [dirichletDet]
        exact (continuous_almostMathieuCocycle_apply α coupling E k 0 0).comp
          (continuous_id.sub continuous_const)
      have hint_j : IntervalIntegrable (fun φ : ℝ =>
          (dirichletDet α coupling (φ - ((k : ℝ) - 1) / 2 * α) E k : ℂ) *
            cexp (-(2 * Real.pi * ((j : ℝ) - (k : ℝ)) * φ * I))) volume 0 1 :=
        ((Complex.continuous_ofReal.comp hcont_det).mul
          (Complex.continuous_exp.comp
            (((continuous_const.mul Complex.continuous_ofReal).mul
              continuous_const).neg))).intervalIntegrable
          0 1
      change Complex.conjCLE.toContinuousLinearMap
        (∫ φ in (0 : ℝ)..1,
          (dirichletDet α coupling (φ - ((k : ℝ) - 1) / 2 * α) E k : ℂ) *
            cexp (-(2 * Real.pi * ((j : ℝ) - (k : ℝ)) * φ * I))) = _
      rw [← Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint_j]
      refine intervalIntegral.integral_congr fun φ _ => ?_
      change starRingEnd ℂ ((dirichletDet α coupling (φ - ((k : ℝ) - 1) / 2 * α) E k : ℂ) *
          cexp (-(2 * Real.pi * ((j : ℝ) - (k : ℝ)) * φ * I))) = _
      simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2
      have hcast : (((2 * k - j : ℕ) : ℝ) : ℂ) - ((k : ℝ) : ℂ) = -(((j : ℝ) : ℂ) - ((k : ℝ) : ℂ)) :=
        by
        have h1 : ((2 * k - j : ℕ) : ℝ) = 2 * (k : ℝ) - (j : ℝ) := by
          rw [Nat.cast_sub hj_le]; push_cast; ring
        exact_mod_cast (by linarith : ((2 * k - j : ℕ) : ℝ) - (k : ℝ) = -((j : ℝ) - (k : ℝ)))
      rw [hcast]
      simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_sub]
      ring
    rw [hpal j hj] at hbar
    have him := congr_arg Complex.im hbar
    simp only [Complex.conj_im] at him
    linarith
  -- Construct `Q : ℝ[X]` from Chebyshev polynomials `T ℝ m`.
  let Q : ℝ[X] := C (q.coeff k).re +
    ∑ m ∈ Finset.Icc 1 k, C (2 * (q.coeff (k + m)).re) * Polynomial.Chebyshev.T ℝ m
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro d hd
    dsimp only [Q]
    rw [Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h => by omega),
      zero_add, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [Polynomial.coeff_C_mul]
    have hm_le : m ≤ k := (Finset.mem_Icc.mp hm).2
    have hdeg : (Polynomial.Chebyshev.T ℝ (m : ℤ)).natDegree < d := by
      rw [Polynomial.Chebyshev.natDegree_T]; simp; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
  · cases k with
    | zero =>
      dsimp only [Q]
      simp only [Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.sum_empty, add_zero,
        Polynomial.coeff_C_zero, pow_zero]
      have h0 : q.coeff 0 = 1 := by simpa only [mul_zero, pow_zero] using hq_top
      simp only [h0, Complex.one_re]
    | succ k' =>
      set k1 : ℕ := k' + 1
      dsimp only [Q]
      rw [Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h => by omega),
        zero_add, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single k1]
      · rw [Polynomial.coeff_C_mul]
        have hlead : (Polynomial.Chebyshev.T ℝ (k1 : ℤ)).coeff k1 = 2 ^ (k1 - 1) := by
          have hdeg : (Polynomial.Chebyshev.T ℝ (k1 : ℤ)).natDegree = k1 := by
            rw [Polynomial.Chebyshev.natDegree_T]; simp
          have hlc := Polynomial.Chebyshev.leadingCoeff_T ℝ (k1 : ℤ)
          rw [Polynomial.leadingCoeff, hdeg] at hlc
          simpa [show k1 ≠ 0 by omega] using hlc
        rw [hlead]
        have htop_re : (q.coeff (k1 + k1)).re = (-coupling) ^ k1 := by
          rw [show k1 + k1 = 2 * k1 by omega, hq_top, ← Complex.ofReal_neg,
            ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [htop_re]
        have hpow : 2 * (-coupling) ^ k1 * (2 : ℝ) ^ (k1 - 1) = (-2 * coupling) ^ k1 := by
          have h2 : (2 : ℝ) * 2 ^ (k1 - 1) = 2 ^ k1 := by
            dsimp only [k1]; rw [Nat.add_sub_cancel, pow_succ']
          rw [mul_right_comm, h2, ← mul_pow]; congr 1; ring
        exact hpow
      · intro m hm hmk
        rw [Polynomial.coeff_C_mul]
        have hm_lt : m < k1 := lt_of_le_of_ne (Finset.mem_Icc.mp hm).2 hmk
        have hdeg : (Polynomial.Chebyshev.T ℝ (m : ℤ)).natDegree < k1 := by
          rw [Polynomial.Chebyshev.natDegree_T]; simp; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hnot
  · intro φ
    dsimp only [Q]
    rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum]
    have hterm : ∀ m ∈ Finset.Icc 1 k,
        (C (2 * (q.coeff (k + m)).re) * Polynomial.Chebyshev.T ℝ (m : ℤ)).eval
            (Real.cos (2 * Real.pi * φ)) =
          2 * (q.coeff (k + m)).re * Real.cos (2 * Real.pi * (m : ℝ) * φ) := by
      intro m _
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.Chebyshev.T_real_cos]
      congr 1; congr 1; push_cast; ring
    rw [Finset.sum_congr rfl hterm]
    have hre := congr_arg Complex.re (hsum_q φ)
    simp only [Complex.ofReal_re, Complex.re_sum] at hre
    rw [hre]
    -- Pair `d = k + m` and `d = k - m` for `m ∈ Icc 1 k`, plus `d = k`.
    have hpair : (∑ d ∈ Finset.range (2 * k + 1),
          (q.coeff d * cexp (2 * Real.pi * ((d : ℝ) - (k : ℝ)) * φ * I)).re) =
        (q.coeff k).re +
          ∑ m ∈ Finset.Icc 1 k, 2 * (q.coeff (k + m)).re * Real.cos (2 * Real.pi * (m : ℝ) * φ) :=
            by
      have hterm_re : ∀ d ∈ Finset.range (2 * k + 1),
          (q.coeff d * cexp (2 * Real.pi * ((d : ℝ) - (k : ℝ)) * φ * I)).re =
            (q.coeff d).re * Real.cos (2 * Real.pi * ((d : ℝ) - (k : ℝ)) * φ) := by
        intro d hd
        rw [Complex.mul_re, hreal d hd, zero_mul, sub_zero,
          show 2 * (Real.pi : ℂ) * ((d : ℝ) - (k : ℝ)) * (φ : ℂ) * I =
            (((2 * Real.pi * ((d : ℝ) - (k : ℝ)) * φ : ℝ) : ℂ) * I) by push_cast; ring,
          Complex.exp_ofReal_mul_I_re]
      rw [Finset.sum_congr rfl hterm_re]
      -- Split `range (2k + 1)` into `{k}`, `Ico 0 k` (`d = k - m`), and `Ico (k+1) (2k+1)` (`d = k
      -- + m`).
      have hsplit : Finset.range (2 * k + 1) =
          insert k ((Finset.Icc 1 k).image (fun m => k - m) ∪
            (Finset.Icc 1 k).image (fun m => k + m)) := by
        ext d
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_Icc]
        constructor
        · intro hd
          rcases lt_trichotomy d k with hlt | rfl | hgt
          · right; left; exact ⟨k - d, ⟨by omega, by omega⟩, by omega⟩
          · left; rfl
          · right; right; exact ⟨d - k, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨m, ⟨_, _⟩, rfl⟩ | ⟨m, ⟨_, _⟩, rfl⟩) <;> omega
      rw [hsplit, Finset.sum_insert, Finset.sum_union, Finset.sum_image, Finset.sum_image]
      · simp only [sub_self, mul_zero, zero_mul, Real.cos_zero, mul_one]
        rw [← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm1 := (Finset.mem_Icc.mp hm).1
        have hmk := (Finset.mem_Icc.mp hm).2
        have hpal_m : q.coeff (k - m) = q.coeff (k + m) := by
          have h1 := hpal (k + m) (Finset.mem_range.mpr (by omega))
          rw [show 2 * k - (k + m) = k - m by omega] at h1
          exact h1
        rw [hpal_m]
        have hcast1 : ((k - m : ℕ) : ℝ) - (k : ℝ) = -(m : ℝ) := by
          rw [Nat.cast_sub hmk]; ring
        have hcast2 : ((k + m : ℕ) : ℝ) - (k : ℝ) = (m : ℝ) := by push_cast; ring
        rw [hcast1, hcast2,
          show 2 * Real.pi * -(m : ℝ) * φ = -(2 * Real.pi * (m : ℝ) * φ) by ring, Real.cos_neg]
        ring
      · intro a _ b _ hab; dsimp only at hab; omega
      · intro a ha b hb hab
        dsimp only at hab
        have := (Finset.mem_Icc.mp ha).2; have := (Finset.mem_Icc.mp hb).2; omega
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨b, hb, hab⟩
        have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega
      · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or, not_exists, not_and]
        exact ⟨fun a ha h => by omega, fun a ha h => by omega⟩
    exact hpair.symm

/-- **Lagrange Interpolation Lower Bound for `dirichletDet`:**
for any `k : ℕ` and any `k + 1` phases `φ : Fin (k + 1) → ℝ`, there exists `m : Fin (k + 1)` with
`(|coupling|^k / (k + 1)) * (∏_{j ≠ m} 2|sin(π(φ_m - φ_j))|) * (∏_{j ≠ m} 2|sin(π(φ_m + φ_j))|)
  ≤ |P_k(φ_m - ((k - 1)/2) α, E)|`. -/
public theorem exists_large_dirichletDet_lagrange (α coupling E : ℝ) (k : ℕ)
    (φ : Fin (k + 1) → ℝ) :
    ∃ m : Fin (k + 1),
      (|coupling| ^ k / (k + 1 : ℝ)) *
        (∏ j ∈ Finset.univ.erase m, 2 * |Real.sin (Real.pi * (φ m - φ j))|) *
        (∏ j ∈ Finset.univ.erase m, 2 * |Real.sin (Real.pi * (φ m + φ j))|) ≤
      |dirichletDet α coupling (φ m - ((k : ℝ) - 1) / 2 * α) E k| := by
  obtain ⟨Q, hQ_deg, hQ_lead, hQ_eval⟩ := exists_poly_cos_dirichletDet α coupling E k
  let x : Fin (k + 1) → ℝ := fun j => Real.cos (2 * Real.pi * φ j)
  have hcos_sub : ∀ a b : ℝ,
      |Real.cos (2 * Real.pi * a) - Real.cos (2 * Real.pi * b)| =
        (1 / 2 : ℝ) * (2 * |Real.sin (Real.pi * (a - b))|) *
          (2 * |Real.sin (Real.pi * (a + b))|) := fun a b => by
    have htrig : Real.cos (2 * Real.pi * a) - Real.cos (2 * Real.pi * b) =
        -2 * Real.sin (Real.pi * (a + b)) * Real.sin (Real.pi * (a - b)) := by
      have h1 := Real.cos_sub_cos (2 * Real.pi * a) (2 * Real.pi * b)
      have ha1 : (2 * Real.pi * a + 2 * Real.pi * b) / 2 = Real.pi * (a + b) := by ring
      have ha2 : (2 * Real.pi * a - 2 * Real.pi * b) / 2 = Real.pi * (a - b) := by ring
      rw [ha1, ha2] at h1; exact h1
    rw [htrig, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos]
    ring
  by_cases hinj : Function.Injective x
  -- Pairwise distinct `x_j`: exact Lagrange interpolation `Q = ∑ m, Q(x_m) ∏_{j ≠ m} (X - x_j)/(x_m
  -- - x_j)`.
  · let L : Fin (k + 1) → ℝ[X] := fun m =>
      C (Q.eval (x m) / ∏ j ∈ Finset.univ.erase m, (x m - x j)) *
        ∏ j ∈ Finset.univ.erase m, (X - C (x j))
    let R : ℝ[X] := ∑ m : Fin (k + 1), L m
    have hprod_ne : ∀ m : Fin (k + 1), (∏ j ∈ Finset.univ.erase m, (x m - x j)) ≠ 0 := fun m =>
      Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun h =>
        (Finset.mem_erase.mp hj).1 (hinj h.symm)
    have hR_eval : ∀ m : Fin (k + 1), R.eval (x m) = Q.eval (x m) := by
      intro m
      dsimp only [R]
      rw [Polynomial.eval_finsetSum, Finset.sum_eq_single m]
      · dsimp only [L]
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact div_mul_cancel₀ _ (hprod_ne m)
      · intro i _ him
        dsimp only [L]
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
        have h0 : (∏ j ∈ Finset.univ.erase i, (X - C (x j)).eval (x m)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨him.symm, Finset.mem_univ m⟩) (by simp)
        rw [h0, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ m) hnot
    have hR_deg : ∀ d, k < d → R.coeff d = 0 := by
      intro d hd
      dsimp only [R]
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun m _ => ?_
      dsimp only [L]
      rw [Polynomial.coeff_C_mul]
      have hnd : (∏ j ∈ Finset.univ.erase m, (X - C (x j))).natDegree ≤ k := by
        calc (∏ j ∈ Finset.univ.erase m, (X - C (x j))).natDegree
            ≤ ∑ j ∈ Finset.univ.erase m, (X - C (x j)).natDegree :=
              Polynomial.natDegree_prod_le _ _
          _ ≤ ∑ _j ∈ Finset.univ.erase m, 1 :=
              Finset.sum_le_sum (f := fun j => ((X : ℝ[X]) - C (x j)).natDegree)
                fun j _ => (Polynomial.natDegree_X_sub_C (x j)).le
          _ = k := by simp
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hnd hd), mul_zero]
    have hQR : Q = R := by
      by_contra hne
      have hdiff_ne : Q - R ≠ 0 := sub_ne_zero.mpr hne
      have hnd : (Q - R).natDegree ≤ k :=
        Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd => by
        rw [Polynomial.coeff_sub, hQ_deg d hd, hR_deg d hd, sub_zero]
      have hroots : (Finset.univ.image x).val ⊆ (Q - R).roots := by
        intro r hr
        rw [Polynomial.mem_roots hdiff_ne, Polynomial.IsRoot.def, Polynomial.eval_sub]
        rcases Finset.mem_image.mp (Finset.mem_val.mp hr) with ⟨m, _, rfl⟩
        rw [hR_eval m, sub_self]
      have hcard_le : (Finset.univ.image x).card ≤ (Q - R).natDegree := by
        have h1 : (Finset.univ.image x).val.card ≤ (Q - R).roots.card :=
          Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hroots)
        exact h1.trans (Polynomial.card_roots' (Q - R))
      have hcard_eq : (Finset.univ.image x).card = k + 1 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      omega
    -- Compare degree-`k` coefficients of `Q` and `R`.
    have hcoeff_eq : (-2 * coupling) ^ k =
        ∑ m : Fin (k + 1), Q.eval (x m) / ∏ j ∈ Finset.univ.erase m, (x m - x j) := by
      conv_lhs => rw [← hQ_lead, hQR]
      dsimp only [R]
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [L]
      rw [Polynomial.coeff_C_mul]
      have hmonic : (∏ j ∈ Finset.univ.erase m, (X - C (x j))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (x j)
      have hnd : (∏ j ∈ Finset.univ.erase m, (X - C (x j))).natDegree = k := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C (x j)]
        simp
      have hck : (∏ j ∈ Finset.univ.erase m, (X - C (x j))).coeff k = 1 := by
        have hlc := hmonic.leadingCoeff
        rwa [Polynomial.leadingCoeff, hnd] at hlc
      rw [hck, mul_one]
    have habs_le : (2 * |coupling|) ^ k ≤
        ∑ m : Fin (k + 1), |Q.eval (x m)| / ∏ j ∈ Finset.univ.erase m, |x m - x j| := by
      calc (2 * |coupling|) ^ k
          = |(-2 * coupling) ^ k| := by
            rw [abs_pow, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ ∑ m : Fin (k + 1), |Q.eval (x m) / ∏ j ∈ Finset.univ.erase m, (x m - x j)| := by
            rw [hcoeff_eq]; exact Finset.abs_sum_le_sum_abs _ _
        _ = ∑ m : Fin (k + 1), |Q.eval (x m)| / ∏ j ∈ Finset.univ.erase m, |x m - x j| := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [abs_div, Finset.abs_prod]
    -- Pigeonhole: some `m` is at least the average.
    have hex : ∃ m : Fin (k + 1),
        (2 * |coupling|) ^ k / (k + 1 : ℝ) ≤
          |Q.eval (x m)| / ∏ j ∈ Finset.univ.erase m, |x m - x j| := by
      by_contra hall
      push Not at hall
      have hlt : (∑ m : Fin (k + 1), |Q.eval (x m)| / ∏ j ∈ Finset.univ.erase m, |x m - x j|) <
          ∑ _m : Fin (k + 1), ((2 * |coupling|) ^ k / (k + 1 : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun m _ => hall m
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one] at hlt
      rw [mul_div_cancel₀ _ (by positivity : ((k : ℝ) + 1) ≠ 0)] at hlt
      linarith
    obtain ⟨m, hm⟩ := hex
    refine ⟨m, ?_⟩
    have hprod_pos : 0 < ∏ j ∈ Finset.univ.erase m, |x m - x j| :=
      Finset.prod_pos fun j hj => abs_pos.mpr (sub_ne_zero.mpr fun h =>
        (Finset.mem_erase.mp hj).1 (hinj h.symm))
    have hmul := (le_div_iff₀ hprod_pos).mp hm
    have hprod_eq : (∏ j ∈ Finset.univ.erase m, |x m - x j|) =
        (1 / 2 : ℝ) ^ k *
          (∏ j ∈ Finset.univ.erase m, 2 * |Real.sin (Real.pi * (φ m - φ j))|) *
          (∏ j ∈ Finset.univ.erase m, 2 * |Real.sin (Real.pi * (φ m + φ j))|) := by
      have h1 : (∏ j ∈ Finset.univ.erase m, |x m - x j|) =
          ∏ j ∈ Finset.univ.erase m,
            ((1 / 2 : ℝ) * (2 * |Real.sin (Real.pi * (φ m - φ j))|) *
              (2 * |Real.sin (Real.pi * (φ m + φ j))|)) :=
        Finset.prod_congr rfl fun j _ => hcos_sub (φ m) (φ j)
      rw [h1, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const]
      simp
    rw [hQ_eval (φ m), hprod_eq] at hmul
    refine le_trans ?_ hmul
    have hpow2 : (2 * |coupling|) ^ k * (1 / 2 : ℝ) ^ k = |coupling| ^ k := by
      rw [← mul_pow]; congr 1; ring
    have heq : (2 * |coupling|) ^ k / ((k : ℝ) + 1) *
          ((1 / 2 : ℝ) ^ k *
            (∏ j ∈ Finset.univ.erase m, 2 * |Real.sin (Real.pi * (φ m - φ j))|) *
            (∏ j ∈ Finset.univ.erase m, 2 * |Real.sin (Real.pi * (φ m + φ j))|)) =
        (|coupling| ^ k / ((k : ℝ) + 1)) *
          (∏ j ∈ Finset.univ.erase m, 2 * |Real.sin (Real.pi * (φ m - φ j))|) *
          (∏ j ∈ Finset.univ.erase m, 2 * |Real.sin (Real.pi * (φ m + φ j))|) := by
      calc _ = ((2 * |coupling|) ^ k * (1 / 2 : ℝ) ^ k) / ((k : ℝ) + 1) *
              (∏ j ∈ Finset.univ.erase m, 2 * |Real.sin (Real.pi * (φ m - φ j))|) *
              (∏ j ∈ Finset.univ.erase m, 2 * |Real.sin (Real.pi * (φ m + φ j))|) := by ring
        _ = _ := by rw [hpow2]
    rw [heq]
  · -- Non-injective `x`: some `m ≠ j` has `x m = x j`, making the RHS product `0`.
    unfold Function.Injective at hinj
    push Not at hinj
    obtain ⟨m, j, hxmj, hne⟩ := hinj
    refine ⟨m, ?_⟩
    have hzero : (1 / 2 : ℝ) * (2 * |Real.sin (Real.pi * (φ m - φ j))|) *
        (2 * |Real.sin (Real.pi * (φ m + φ j))|) = 0 := by
      rw [← hcos_sub (φ m) (φ j)]
      change |x m - x j| = 0
      rw [hxmj, sub_self, abs_zero]
    have h0 : 2 * |Real.sin (Real.pi * (φ m - φ j))| = 0 ∨
        2 * |Real.sin (Real.pi * (φ m + φ j))| = 0 := by
      rcases mul_eq_zero.mp hzero with h1 | h2
      · left; exact (mul_eq_zero.mp h1).resolve_left (by norm_num)
      · right; exact h2
    have hprod0 : (∏ i ∈ Finset.univ.erase m, 2 * |Real.sin (Real.pi * (φ m - φ i))|) *
        (∏ i ∈ Finset.univ.erase m, 2 * |Real.sin (Real.pi * (φ m + φ i))|) = 0 := by
      rcases h0 with h1 | h2
      · rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩) h1, zero_mul]
      · have h2' : (∏ i ∈ Finset.univ.erase m, 2 * |Real.sin (Real.pi * (φ m + φ i))|) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩) h2
        rw [h2', mul_zero]
    rw [mul_assoc, hprod0, mul_zero]
    exact abs_nonneg _

end ChebyshevLagrange

section TrigProductsAndApproximants

/-- Distance from a real number `x` to the nearest integer `round x`. -/
public noncomputable def distToInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

public theorem distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := abs_nonneg _

public theorem distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := abs_sub_round x

public theorem distToInt_le_abs_sub_int (x : ℝ) (n : ℤ) : distToInt x ≤ |x - (n : ℝ)| := by
  rw [distToInt, abs_sub_round_eq_min, min_le_iff]
  rcases le_or_gt n ⌊x⌋ with h | h
  · left
    have hle : (n : ℝ) ≤ (⌊x⌋ : ℝ) := Int.cast_le.mpr h
    have hfl : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
    rw [Int.fract, abs_of_nonneg (by linarith)]
    linarith
  · right
    have hge : (⌊x⌋ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr h
    have hfl : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
    rw [Int.fract, abs_of_neg (by linarith)]
    linarith

public theorem distToInt_add_int (x : ℝ) (k : ℤ) : distToInt (x + (k : ℝ)) = distToInt x := by
  apply le_antisymm
  · calc distToInt (x + (k : ℝ)) ≤ |x + (k : ℝ) - ((round x + k : ℤ) : ℝ)| :=
          distToInt_le_abs_sub_int _ _
      _ = distToInt x := by push_cast; simp [distToInt]
  · calc distToInt x ≤ |x - ((round (x + (k : ℝ)) - k : ℤ) : ℝ)| :=
          distToInt_le_abs_sub_int _ _
      _ = distToInt (x + (k : ℝ)) := by
          push_cast; simp only [distToInt]; congr 1; ring

public theorem distToInt_sub_int (x : ℝ) (k : ℤ) : distToInt (x - (k : ℝ)) = distToInt x := by
  simpa [sub_eq_add_neg] using distToInt_add_int x (-k)

public theorem distToInt_neg (x : ℝ) : distToInt (-x) = distToInt x := by
  apply le_antisymm
  · calc distToInt (-x) ≤ |-x - ((-round x : ℤ) : ℝ)| := distToInt_le_abs_sub_int _ _
      _ = distToInt x := by
          push_cast
          rw [show -x - -(round x : ℝ) = -(x - (round x : ℝ)) by ring, abs_neg]; rfl
  · calc distToInt x ≤ |x - ((-round (-x) : ℤ) : ℝ)| := distToInt_le_abs_sub_int _ _
      _ = distToInt (-x) := by
          push_cast
          rw [show x - -(round (-x) : ℝ) = -(-x - (round (-x) : ℝ)) by ring, abs_neg]; rfl

public theorem distToInt_add_le (x y : ℝ) : distToInt (x + y) ≤ distToInt x + distToInt y := by
  calc distToInt (x + y) ≤ |x + y - ((round x + round y : ℤ) : ℝ)| :=
        distToInt_le_abs_sub_int _ _
    _ = |(x - (round x : ℝ)) + (y - (round y : ℝ))| := by push_cast; congr 1; ring
    _ ≤ |x - (round x : ℝ)| + |y - (round y : ℝ)| := abs_add_le _ _

public theorem distToInt_sub_le (x y : ℝ) : distToInt (x - y) ≤ distToInt x + distToInt y := by
  rw [sub_eq_add_neg]; exact (distToInt_add_le x (-y)).trans (by rw [distToInt_neg])

public theorem distToInt_nat_mul_le (m : ℕ) (x : ℝ) :
    distToInt ((m : ℝ) * x) ≤ (m : ℝ) * distToInt x := by
  induction m with
  | zero => simp [distToInt]
  | succ m ih =>
    push_cast
    rw [add_mul, one_mul, add_mul, one_mul]
    exact (distToInt_add_le ((m : ℝ) * x) x).trans (add_le_add ih le_rfl)

public theorem distToInt_int_mul_le (m : ℤ) (x : ℝ) :
    distToInt ((m : ℝ) * x) ≤ |(m : ℝ)| * distToInt x := by
  rcases Int.natAbs_eq m with h | h
  · conv_lhs => rw [h]
    conv_rhs => rw [h]
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact distToInt_nat_mul_le m.natAbs x
  · conv_lhs => rw [h]
    conv_rhs => rw [h]
    rw [Int.cast_neg, Int.cast_natCast, neg_mul, distToInt_neg, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact distToInt_nat_mul_le m.natAbs x

public theorem distToInt_eq_zero_iff (x : ℝ) : distToInt x = 0 ↔ ∃ k : ℤ, x = (k : ℝ) := by
  constructor
  · intro h
    refine ⟨round x, ?_⟩
    exact sub_eq_zero.mp (abs_eq_zero.mp h)
  · rintro ⟨k, rfl⟩
    exact le_antisymm (by simpa using distToInt_le_abs_sub_int (k : ℝ) k) (distToInt_nonneg _)

private theorem distToInt_eq_self_of_nonneg_of_le_half {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    distToInt x = x := by
  apply le_antisymm
  · exact (distToInt_le_abs_sub_int x 0).trans (by simp [abs_of_nonneg h0])
  · rw [distToInt, abs_sub_round_eq_min, Int.fract_eq_self.mpr ⟨h0, by linarith⟩]
    exact le_min le_rfl (by linarith)

private theorem distToInt_eq_abs_of_abs_le_half {x : ℝ} (h : |x| ≤ 1 / 2) :
    distToInt x = |x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h ⊢; exact distToInt_eq_self_of_nonneg_of_le_half hx h
  · rw [abs_of_neg hx] at h ⊢
    rw [← distToInt_neg]
    exact distToInt_eq_self_of_nonneg_of_le_half (by linarith) h

public theorem abs_sin_pi_eq_sin_pi_distToInt (x : ℝ) :
    |Real.sin (Real.pi * x)| = Real.sin (Real.pi * distToInt x) := by
  set k : ℤ := round x
  have hper : |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * (x - (k : ℝ)))| := by
    have h1 : Real.pi * x = Real.pi * (x - (k : ℝ)) + (k : ℝ) * Real.pi := by ring
    rw [h1, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hper]
  have habs_sin : |Real.sin (Real.pi * (x - (k : ℝ)))| = Real.sin (Real.pi * |x - (k : ℝ)|) := by
    rcases le_or_gt 0 (x - (k : ℝ)) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [abs_sub_round x, Real.pi_pos, abs_of_nonneg h])
    · have hneg : 0 ≤ -(x - (k : ℝ)) := by linarith
      have hle : -(x - (k : ℝ)) ≤ 1 / 2 := by
        have := abs_sub_round x; rw [abs_of_neg h] at this; exact this
      rw [abs_of_neg h, mul_neg, Real.sin_neg]
      rw [abs_of_nonpos (by
        have hsin0 : 0 ≤ Real.sin (Real.pi * -(x - (k : ℝ))) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
        rw [mul_neg, Real.sin_neg] at hsin0
        linarith)]
  exact habs_sin

public theorem four_mul_distToInt_le_two_abs_sin (x : ℝ) :
    4 * distToInt x ≤ 2 * |Real.sin (Real.pi * x)| := by
  rw [abs_sin_pi_eq_sin_pi_distToInt]
  have h1 : (2 / Real.pi) * (Real.pi * distToInt x) ≤ Real.sin (Real.pi * distToInt x) :=
    Real.mul_le_sin (by nlinarith [distToInt_nonneg x, Real.pi_pos])
      (by nlinarith [distToInt_le_half x, Real.pi_pos])
  have h2 : (2 / Real.pi) * (Real.pi * distToInt x) = 2 * distToInt x := by
    field_simp [Real.pi_ne_zero]
  linarith

/-- **Exact sine product identity:** `∏_{m=1}^{q-1} 2 sin(π m / q) = q` for all `q ≥ 1`. -/
public theorem prod_two_sin_pi_div {q : ℕ} (hq : 1 ≤ q) :
    (∏ m ∈ Finset.Ico 1 q, (2 * Real.sin (Real.pi * (m : ℝ) / (q : ℝ)))) = (q : ℝ) := by
  let ζ : ℕ → ℂ := fun m => cexp (2 * Real.pi * (m : ℝ) / (q : ℝ) * I)
  have hζ_root : ∀ m : ℕ, (ζ m) ^ q = 1 := fun m => by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have harg : (q : ℂ) * (2 * (Real.pi : ℂ) * (m : ℝ) / (q : ℝ) * I) =
        (m : ℂ) * (2 * Real.pi * I) := by
      have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hqC]; push_cast; ring
    rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
  have hζ_inj : Set.InjOn ζ (Finset.range q : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < q := Finset.mem_range.mp ha
    have hb' : b < q := Finset.mem_range.mp hb
    have hdiv : cexp (2 * Real.pi * (((a : ℝ) - (b : ℝ)) / (q : ℝ)) * I) = 1 := by
      have h1 : ζ a * (ζ b)⁻¹ = 1 := by rw [hab, mul_inv_cancel₀ (Complex.exp_ne_zero _)]
      rw [← h1]; dsimp only [ζ]; rw [← Complex.exp_neg, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [Complex.exp_eq_one_iff] at hdiv
    obtain ⟨n, hn⟩ := hdiv
    have hre : ((a : ℝ) - (b : ℝ)) / (q : ℝ) = (n : ℝ) := by
      have hI := congr_arg Complex.im hn
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_mul, add_zero, Complex.intCast_re, Complex.intCast_im,
        ← Complex.ofReal_sub, ← Complex.ofReal_div, ← Complex.ofReal_mul,
        ← Complex.ofReal_ofNat] at hI
      have h2pi : 2 * Real.pi ≠ 0 := by positivity
      exact mul_left_cancel₀ h2pi (by linarith)
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt1 : |(n : ℝ)| < 1 := by
      rw [← hre, abs_div, abs_of_pos hq_pos, div_lt_one hq_pos, abs_lt]
      exact ⟨by
          have : (b : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hb'
          linarith [Nat.cast_nonneg (α := ℝ) a],
        by
          have : (a : ℝ) < (q : ℝ) := Nat.cast_lt.mpr ha'
          linarith [Nat.cast_nonneg (α := ℝ) b]⟩
    have hn0 : n = 0 := by
      have hltZ : |n| < 1 := by exact_mod_cast hlt1
      have ⟨h1, h2⟩ := abs_lt.mp hltZ
      omega
    subst hn0; simp only [Int.cast_zero, div_eq_zero_iff] at hre
    have hsub0 : (a : ℝ) - (b : ℝ) = 0 := hre.resolve_right hq_pos.ne'
    exact Nat.cast_injective (sub_eq_zero.mp hsub0)
  have hpoly_eq : (X ^ q - 1 : ℂ[X]) = ∏ m ∈ Finset.range q, (X - C (ζ m)) := by
    have hmon1 : (X ^ q - 1 : ℂ[X]).Monic := Polynomial.monic_X_pow_sub_C 1 (by omega)
    have hmon2 : (∏ m ∈ Finset.range q, (X - C (ζ m))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun m _ => Polynomial.monic_X_sub_C (ζ m)
    have hdeg1 : (X ^ q - 1 : ℂ[X]).natDegree = q := by
      rw [show (1 : ℂ[X]) = C 1 from rfl]; exact Polynomial.natDegree_X_pow_sub_C (1 : ℂ)
    have hdeg2 : (∏ m ∈ Finset.range q, (X - C (ζ m))).natDegree = q := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun m _ => Polynomial.monic_X_sub_C (ζ m)]
      simp
    set D : ℂ[X] := (X ^ q - 1) - ∏ m ∈ Finset.range q, (X - C (ζ m))
    by_contra hne
    have hD_ne : D ≠ 0 := sub_ne_zero.mpr hne
    have hD_deg : D.natDegree < q := by
      have hle : D.natDegree ≤ q - 1 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd => by
        rcases lt_or_eq_of_le (show q ≤ d by omega) with hlt | rfl
        · rw [Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
        · have hc1 : (X ^ q - 1 : ℂ[X]).coeff q = 1 := by
            have hlc := hmon1.leadingCoeff; rwa [Polynomial.leadingCoeff, hdeg1] at hlc
          have hc2 : (∏ m ∈ Finset.range q, (X - C (ζ m))).coeff q = 1 := by
            have hlc := hmon2.leadingCoeff; rwa [Polynomial.leadingCoeff, hdeg2] at hlc
          rw [Polynomial.coeff_sub, hc1, hc2, sub_self]
      omega
    have hroots : ((Finset.range q).image ζ).val ⊆ D.roots := by
      intro r hr
      rw [Polynomial.mem_roots hD_ne, Polynomial.IsRoot.def]
      rcases Finset.mem_image.mp (Finset.mem_val.mp hr) with ⟨m, hm, rfl⟩
      dsimp only [D]
      rw [Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, hζ_root m, sub_self, Polynomial.eval_prod]
      have h0 : (∏ i ∈ Finset.range q, (X - C (ζ i)).eval (ζ m)) = 0 :=
        Finset.prod_eq_zero hm (by simp)
      rw [h0, sub_zero]
    have hcard_le : ((Finset.range q).image ζ).card ≤ D.natDegree :=
      (Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hroots)).trans
        (Polynomial.card_roots' D)
    rw [Finset.card_image_of_injOn hζ_inj, Finset.card_range] at hcard_le
    omega
  -- Cancel `(X - 1)` to obtain `∑_{j=0}^{q-1} X^j = ∏_{m=1}^{q-1} (X - ζ m)`.
  have hgeom : (X ^ q - 1 : ℂ[X]) = (X - 1) * ∑ j ∈ Finset.range q, X ^ j := by
    rw [mul_comm]; exact (geom_sum_mul (X : ℂ[X]) q).symm
  have hsplit_prod : (∏ m ∈ Finset.range q, (X - C (ζ m))) =
      (X - 1) * ∏ m ∈ Finset.Ico 1 q, (X - C (ζ m)) := by
    have hr : Finset.range q = insert 0 (Finset.Ico 1 q) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hr, Finset.prod_insert (by simp)]
    have hζ0 : ζ 0 = 1 := by simp [ζ]
    rw [hζ0, map_one]
  have hsum_eq : (∑ j ∈ Finset.range q, (X : ℂ[X]) ^ j) =
      ∏ m ∈ Finset.Ico 1 q, (X - C (ζ m)) := by
    have h1 : (X - 1 : ℂ[X]) * ∑ j ∈ Finset.range q, X ^ j =
        (X - 1) * ∏ m ∈ Finset.Ico 1 q, (X - C (ζ m)) := by
      rw [← hgeom, hpoly_eq, hsplit_prod]
    have hne : (X - 1 : ℂ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
    exact mul_left_cancel₀ hne h1
  have hev1 := congr_arg (fun P : ℂ[X] => ‖P.eval 1‖) hsum_eq
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Complex.norm_natCast,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C, norm_prod] at hev1
  conv_rhs => rw [hev1]
  refine Finset.prod_congr rfl fun m hm => ?_
  have hm1 := (Finset.mem_Ico.mp hm).1
  have hmq := (Finset.mem_Ico.mp hm).2
  set θ : ℝ := Real.pi * (m : ℝ) / (q : ℝ)
  have hθ0 : 0 ≤ θ := by positivity
  have hθpi : θ ≤ Real.pi := by
    have h1 : (m : ℝ) / (q : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr (by omega))).mpr
      (Nat.cast_le.mpr (by omega))
    dsimp only [θ]; rw [mul_div_assoc]; nlinarith [Real.pi_pos]
  have hnorm : ‖(1 : ℂ) - ζ m‖ = 2 * Real.sin θ := by
    have hζ_eq : ζ m = cexp (2 * (θ : ℂ) * I) := by
      dsimp only [ζ, θ]; congr 1; push_cast; ring
    rw [hζ_eq,
      show (1 : ℂ) - cexp (2 * (θ : ℂ) * I) =
        cexp ((θ : ℂ) * I) * (cexp (-((θ : ℂ) * I)) - cexp ((θ : ℂ) * I)) by
        rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]; congr 1
        · simp
        · congr 1; ring,
      norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hsin : cexp (-((θ : ℂ) * I)) - cexp ((θ : ℂ) * I) = -2 * I * Complex.sin (θ : ℂ) := by
      rw [Complex.sin]; field_simp [Complex.I_ne_zero]; ring_nf; rw [Complex.I_sq]; ring
    rw [hsin, norm_mul, norm_mul, norm_neg, norm_ofNat, Complex.norm_I, mul_one,
      ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi)]
  exact hnorm.symm

end TrigProductsAndApproximants

section BestApproximantsAndPhase

/-- **Dirichlet's Approximation Theorem (1D pigeonhole):** for every irrational `α` and integer
`Q ≥ 1`, there exists `1 ≤ k ≤ Q` with `distToInt (k * α) < 1 / Q`. -/
public theorem dirichlet_approx {α : ℝ} (_hα : Irrational α) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ Q ∧ distToInt ((k : ℝ) * α) < 1 / (Q : ℝ) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  let bin : ℕ → ℕ := fun j => Nat.floor ((Q : ℝ) * Int.fract ((j : ℝ) * α))
  have hmaps : Set.MapsTo bin (Finset.range (Q + 1) : Set ℕ) (Finset.range Q : Set ℕ) := by
    intro j _
    rw [Finset.mem_coe, Finset.mem_range]
    have hf0 : 0 ≤ Int.fract ((j : ℝ) * α) := Int.fract_nonneg _
    have hf1 : Int.fract ((j : ℝ) * α) < 1 := Int.fract_lt_one _
    exact (Nat.floor_lt (by positivity)).mpr (by nlinarith)
  have hcard : (Finset.range Q).card < (Finset.range (Q + 1)).card := by simp
  obtain ⟨i, hi, j, hj, hij, hbin⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hpair : ∃ a b : ℕ, a < b ∧ b ≤ Q ∧ bin a = bin b := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, j, hlt, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), hbin⟩
    · exact ⟨j, i, hgt, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), hbin.symm⟩
  obtain ⟨a, b, hab, hbQ, hbin_eq⟩ := hpair
  refine ⟨b - a, by omega, by omega, ?_⟩
  have hfa : (bin a : ℝ) ≤ (Q : ℝ) * Int.fract ((a : ℝ) * α) ∧
      (Q : ℝ) * Int.fract ((a : ℝ) * α) < (bin a : ℝ) + 1 :=
    ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  have hfb : (bin b : ℝ) ≤ (Q : ℝ) * Int.fract ((b : ℝ) * α) ∧
      (Q : ℝ) * Int.fract ((b : ℝ) * α) < (bin b : ℝ) + 1 :=
    ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  rw [hbin_eq] at hfa
  have hdiff : |(Q : ℝ) * Int.fract ((b : ℝ) * α) - (Q : ℝ) * Int.fract ((a : ℝ) * α)| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  have hdiv : |Int.fract ((b : ℝ) * α) - Int.fract ((a : ℝ) * α)| < 1 / (Q : ℝ) := by
    rw [lt_div_iff₀ hQ_pos, mul_comm, ← abs_of_pos hQ_pos, ← abs_mul, mul_sub]
    exact hdiff
  have hdist : distToInt (((b - a : ℕ) : ℝ) * α) ≤
      |Int.fract ((b : ℝ) * α) - Int.fract ((a : ℝ) * α)| := by
    have hcast : ((b - a : ℕ) : ℝ) * α = (b : ℝ) * α - (a : ℝ) * α := by
      rw [Nat.cast_sub hab.le]; ring
    rw [hcast]
    calc distToInt ((b : ℝ) * α - (a : ℝ) * α)
        ≤ |(b : ℝ) * α - (a : ℝ) * α - ((⌊(b : ℝ) * α⌋ - ⌊(a : ℝ) * α⌋ : ℤ) : ℝ)| :=
          distToInt_le_abs_sub_int _ _
      _ = |Int.fract ((b : ℝ) * α) - Int.fract ((a : ℝ) * α)| := by
          simp only [Int.fract, Int.cast_sub]; congr 1; ring
  exact hdist.trans_lt hdiv

/-- For irrational `α` and `q ≥ 1`, `distToInt (q * α) > 0`. -/
public theorem distToInt_nat_mul_pos {α : ℝ} (hα : Irrational α) {q : ℕ} (hq : 1 ≤ q) :
    0 < distToInt ((q : ℝ) * α) := by
  refine lt_of_le_of_ne (distToInt_nonneg _) (Ne.symm fun h => ?_)
  obtain ⟨p, hp⟩ := (distToInt_eq_zero_iff _).mp h
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrat : α = ((p : ℚ) / (q : ℚ) : ℝ) := by
    push_cast; rw [eq_div_iff hq0]; linarith
  exact hα ⟨(p : ℚ) / (q : ℚ), by simpa using hrat.symm⟩

public theorem exists_better_approx {α : ℝ} (hα : Irrational α) {q : ℕ} (hq : 1 ≤ q) :
    ∃ k : ℕ, 1 ≤ k ∧ distToInt ((k : ℝ) * α) < distToInt ((q : ℝ) * α) := by
  have hpos := distToInt_nat_mul_pos hα hq
  set Q : ℕ := max 1 (Nat.ceil (1 / distToInt ((q : ℝ) * α)))
  have hQ1 : 1 ≤ Q := le_max_left _ _
  obtain ⟨k, hk1, _, hkd⟩ := dirichlet_approx hα hQ1
  refine ⟨k, hk1, hkd.trans_le ?_⟩
  have hQge : 1 / distToInt ((q : ℝ) * α) ≤ (Q : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
  have h1 := (div_le_iff₀ hpos).mp hQge
  linarith

/-- Helper returning each best-approximation denominator together with its positivity proof. -/
public noncomputable def bestApproxDenomPair {α : ℝ} (hα : Irrational α) :
    ℕ → {q : ℕ // 1 ≤ q}
  | 0 => ⟨1, le_rfl⟩
  | n + 1 =>
    let prev := bestApproxDenomPair hα n
    ⟨Nat.find (exists_better_approx hα prev.2),
      (Nat.find_spec (exists_better_approx hα prev.2)).1⟩

/-- The sequence of best-approximation denominators `q₀ = 1 < q₁ < q₂ < ...` of an irrational `α`.
-/
public noncomputable def bestApproxDenom {α : ℝ} (hα : Irrational α) (n : ℕ) : ℕ :=
  (bestApproxDenomPair hα n).1

public theorem bestApproxDenom_zero {α : ℝ} (hα : Irrational α) :
    bestApproxDenom hα 0 = 1 := rfl

public theorem bestApproxDenom_pos {α : ℝ} (hα : Irrational α) (n : ℕ) :
    1 ≤ bestApproxDenom hα n :=
  (bestApproxDenomPair hα n).2

public theorem distToInt_bestApprox_strictAnti {α : ℝ} (hα : Irrational α) (n : ℕ) :
    distToInt ((bestApproxDenom hα (n + 1) : ℝ) * α) <
      distToInt ((bestApproxDenom hα n : ℝ) * α) :=
  (Nat.find_spec (exists_better_approx hα (bestApproxDenomPair hα n).2)).2

/-- **Minimality:** every `1 ≤ k < q_{n+1}` satisfies `distToInt (q_n α) ≤ distToInt (k α)`. -/
public theorem bestApprox_minimal {α : ℝ} (hα : Irrational α) (n : ℕ) {k : ℕ}
    (hk1 : 1 ≤ k) (hkt : k < bestApproxDenom hα (n + 1)) :
    distToInt ((bestApproxDenom hα n : ℝ) * α) ≤ distToInt ((k : ℝ) * α) := by
  by_contra hlt
  push Not at hlt
  have hmin := Nat.find_min (exists_better_approx hα (bestApproxDenomPair hα n).2) hkt
  exact hmin ⟨hk1, hlt⟩

public theorem bestApproxDenom_strictMono {α : ℝ} (hα : Irrational α) (n : ℕ) :
    bestApproxDenom hα n < bestApproxDenom hα (n + 1) := by
  induction n with
  | zero =>
    have hpos := bestApproxDenom_pos hα 1
    have hne : bestApproxDenom hα 1 ≠ 1 := fun h => by
      have hlt := distToInt_bestApprox_strictAnti hα 0
      rw [h, bestApproxDenom_zero] at hlt
      exact lt_irrefl _ hlt
    rw [bestApproxDenom_zero]; change 1 < bestApproxDenom hα 1; omega
  | succ n ih =>
    by_contra hle
    push Not at hle
    have hlt := distToInt_bestApprox_strictAnti hα (n + 1)
    rcases eq_or_lt_of_le hle with heq | hlt_q
    · rw [heq] at hlt; exact lt_irrefl _ hlt
    · have hmin := bestApprox_minimal hα n (bestApproxDenom_pos hα (n + 2)) hlt_q
      have hprev := distToInt_bestApprox_strictAnti hα n
      linarith

public theorem bestApprox_coprime {α : ℝ} (hα : Irrational α) (n : ℕ) :
    Nat.Coprime (round ((bestApproxDenom hα n : ℝ) * α)).natAbs (bestApproxDenom hα n) := by
  set q := bestApproxDenom hα n
  set p := round ((q : ℝ) * α)
  set d := Nat.gcd p.natAbs q
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_right p.natAbs (bestApproxDenom_pos hα n)
  by_contra hne
  have hd_gt : 1 < d := by unfold Nat.Coprime at hne; omega
  have hd_dvd_q : d ∣ q := Nat.gcd_dvd_right _ _
  have hd_dvd_p : (d : ℤ) ∣ p := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  obtain ⟨q', hq'⟩ := hd_dvd_q
  obtain ⟨p', hp'⟩ := hd_dvd_p
  have hq'_pos : 1 ≤ q' := by
    have := bestApproxDenom_pos hα n; nlinarith
  have hq'_lt : q' < q := by nlinarith
  have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdist_lt : distToInt ((q' : ℝ) * α) < distToInt ((q : ℝ) * α) := by
    have h1 : distToInt ((q' : ℝ) * α) ≤ |(q' : ℝ) * α - (p' : ℝ)| :=
      distToInt_le_abs_sub_int _ _
    have h2 : |(q : ℝ) * α - (p : ℝ)| = (d : ℝ) * |(q' : ℝ) * α - (p' : ℝ)| := by
      rw [hq', hp', Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc, ← mul_sub, abs_mul,
        abs_of_pos hd_posR]
    have hpos : 0 < |(q' : ℝ) * α - (p' : ℝ)| := by
      have := distToInt_nat_mul_pos hα hq'_pos; linarith
    have h1d : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd_gt
    dsimp only [distToInt] at h1 ⊢
    nlinarith
  cases n with
  | zero => dsimp only [q] at hq'_lt; rw [bestApproxDenom_zero] at hq'_lt; omega
  | succ m =>
    have hmin := bestApprox_minimal hα m hq'_pos hq'_lt
    have hprev := distToInt_bestApprox_strictAnti hα m
    linarith

/-- **Upper & Lower Bracket on `distToInt (q_n α)`:**
`1 / (2 * q_{n+1}) < distToInt (q_n α) < 1 / (q_{n+1} - 1)`. -/
public theorem distToInt_bestApprox_bounds {α : ℝ} (hα : Irrational α) (n : ℕ) :
    1 / (2 * (bestApproxDenom hα (n + 1) : ℝ)) <
      distToInt ((bestApproxDenom hα n : ℝ) * α) ∧
    distToInt ((bestApproxDenom hα n : ℝ) * α) <
      1 / ((bestApproxDenom hα (n + 1) : ℝ) - 1) := by
  set q := bestApproxDenom hα n
  set q1 := bestApproxDenom hα (n + 1)
  have hq1 : 1 ≤ q := bestApproxDenom_pos hα n
  have hq_lt : q < q1 := bestApproxDenom_strictMono hα n
  have hq1_ge2 : 2 ≤ q1 := by omega
  constructor
  · -- Lower bound: `|p1 * q - p * q1| ≥ 1`.
    set p : ℤ := round ((q : ℝ) * α)
    set p1 : ℤ := round ((q1 : ℝ) * α)
    set Δ : ℤ := p1 * (q : ℤ) - p * (q1 : ℤ)
    have hΔ_ne : Δ ≠ 0 := by
      intro h0
      have heq : (p1 : ℝ) * (q : ℝ) = (p : ℝ) * (q1 : ℝ) := by
        exact_mod_cast (sub_eq_zero.mp h0)
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
      have hq1_pos : (0 : ℝ) < (q1 : ℝ) := Nat.cast_pos.mpr (by omega)
      have hratio : (q1 : ℝ) * α - (p1 : ℝ) = ((q1 : ℝ) / (q : ℝ)) * ((q : ℝ) * α - (p : ℝ)) := by
        field_simp [hq_pos.ne']; linarith
      have hgt : distToInt ((q : ℝ) * α) < distToInt ((q1 : ℝ) * α) := by
        dsimp only [distToInt]
        rw [hratio, abs_mul, abs_of_pos (div_pos hq1_pos hq_pos)]
        have h1 : 1 < (q1 : ℝ) / (q : ℝ) := (one_lt_div hq_pos).mpr (Nat.cast_lt.mpr hq_lt)
        have hpos : 0 < |(q : ℝ) * α - (p : ℝ)| := distToInt_nat_mul_pos hα hq1
        nlinarith
      linarith [distToInt_bestApprox_strictAnti hα n]
    have hΔ_ge1 : (1 : ℝ) ≤ |(Δ : ℝ)| := by
      have : 1 ≤ |Δ| := Int.one_le_abs hΔ_ne
      exact_mod_cast this
    have hΔ_id : (Δ : ℝ) = (q : ℝ) * ((p1 : ℝ) - (q1 : ℝ) * α) -
        (q1 : ℝ) * ((p : ℝ) - (q : ℝ) * α) := by
      dsimp only [Δ]; push_cast; ring
    have htri : |(Δ : ℝ)| ≤ (q : ℝ) * distToInt ((q1 : ℝ) * α) +
        (q1 : ℝ) * distToInt ((q : ℝ) * α) := by
      rw [hΔ_id]
      calc |(q : ℝ) * ((p1 : ℝ) - (q1 : ℝ) * α) - (q1 : ℝ) * ((p : ℝ) - (q : ℝ) * α)|
          ≤ |(q : ℝ) * ((p1 : ℝ) - (q1 : ℝ) * α)| + |(q1 : ℝ) * ((p : ℝ) - (q : ℝ) * α)| :=
            abs_sub _ _
        _ = (q : ℝ) * distToInt ((q1 : ℝ) * α) + (q1 : ℝ) * distToInt ((q : ℝ) * α) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (a := (q : ℝ)) (Nat.cast_nonneg q),
              abs_of_nonneg (a := (q1 : ℝ)) (Nat.cast_nonneg q1),
              abs_sub_comm (p1 : ℝ), abs_sub_comm (p : ℝ)]
            rfl
    have hstrict := distToInt_bestApprox_strictAnti hα n
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq1_pos : (0 : ℝ) < (q1 : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt_2q1 : (q : ℝ) * distToInt ((q1 : ℝ) * α) + (q1 : ℝ) * distToInt ((q : ℝ) * α) <
        2 * (q1 : ℝ) * distToInt ((q : ℝ) * α) := by
      have hqR : (q : ℝ) < (q1 : ℝ) := Nat.cast_lt.mpr hq_lt
      have hpos := distToInt_nat_mul_pos hα hq1
      nlinarith
    rw [div_lt_iff₀ (by positivity)]
    linarith
  · -- Upper bound: Dirichlet at `Q = q_{n+1} - 1`.
    obtain ⟨k, hk1, hkq, hkd⟩ := dirichlet_approx hα (Q := q1 - 1) (by omega)
    have hmin := bestApprox_minimal hα n hk1 (by omega)
    have hcast : ((q1 - 1 : ℕ) : ℝ) = (q1 : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q1), Nat.cast_one]
    rw [hcast] at hkd
    exact hmin.trans_lt hkd

/-- **Fibonacci growth:** `q_{n+2} ≥ q_{n+1} + q_n` for all `n`. -/
public theorem bestApproxDenom_fib {α : ℝ} (hα : Irrational α) (n : ℕ) :
    bestApproxDenom hα (n + 1) + bestApproxDenom hα n ≤ bestApproxDenom hα (n + 2) := by
  let e : ℕ → ℝ := fun m => (bestApproxDenom hα m : ℝ) * α -
    (round ((bestApproxDenom hα m : ℝ) * α) : ℝ)
  have he_abs : ∀ m, |e m| = distToInt ((bestApproxDenom hα m : ℝ) * α) := fun _ => rfl
  have he_opp : ∀ m, e m * e (m + 1) < 0 := by
    intro m
    have hlt := distToInt_bestApprox_strictAnti hα m
    rw [← he_abs m, ← he_abs (m + 1)] at hlt
    have hpos1 : 0 < |e (m + 1)| := by
      rw [he_abs]; exact distToInt_nat_mul_pos hα (bestApproxDenom_pos hα (m + 1))
    by_contra hnn
    push Not at hnn
    have hsub_lt : |e (m + 1) - e m| < |e m| := by
      rcases le_or_gt 0 (e m) with h1 | h1
      · have h2 : 0 ≤ e (m + 1) := by
          rcases lt_or_eq_of_le h1 with h1p | h10
          · nlinarith
          · rw [← h10, abs_zero] at hlt; linarith
        rw [abs_of_nonneg h1] at hlt ⊢
        rw [abs_of_nonneg h2] at hlt hpos1
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · have h2 : e (m + 1) ≤ 0 := by nlinarith
        rw [abs_of_neg h1] at hlt ⊢
        rw [abs_of_nonpos h2] at hlt hpos1
        rw [abs_of_nonneg (by linarith)]; linarith
    set k : ℕ := bestApproxDenom hα (m + 1) - bestApproxDenom hα m
    have hk1 : 1 ≤ k := by have := bestApproxDenom_strictMono hα m; omega
    have hkt : k < bestApproxDenom hα (m + 1) := by
      have := bestApproxDenom_pos hα m; have := bestApproxDenom_strictMono hα m; omega
    have hkd : distToInt ((k : ℝ) * α) ≤ |e (m + 1) - e m| := by
      have hle := (bestApproxDenom_strictMono hα m).le
      calc distToInt ((k : ℝ) * α)
          ≤ |(k : ℝ) * α - ((round ((bestApproxDenom hα (m + 1) : ℝ) * α) -
              round ((bestApproxDenom hα m : ℝ) * α) : ℤ) : ℝ)| := distToInt_le_abs_sub_int _ _
        _ = |e (m + 1) - e m| := by
            dsimp only [k, e]; rw [Nat.cast_sub hle]; push_cast; congr 1; ring
    have hmin := bestApprox_minimal hα m hk1 hkt
    rw [← he_abs m] at hmin
    linarith
  -- Since `e n * e (n + 1) < 0` and `e (n + 1) * e (n + 2) < 0`, `e n` and `e (n + 2)` have the
  -- same sign!
  have hsame : 0 < e n * e (n + 2) := by
    have h1 := he_opp n
    have h2 := he_opp (n + 1)
    have hsq : 0 < (e (n + 1)) ^ 2 := by
      have hne : e (n + 1) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at h1; exact lt_irrefl 0 h1
      exact sq_pos_of_ne_zero hne
    nlinarith [show (e n * e (n + 2)) * (e (n + 1)) ^ 2 =
      (e n * e (n + 1)) * (e (n + 1) * e (n + 2)) by ring]
  have hlt2 : |e (n + 2)| < |e n| :=
    (distToInt_bestApprox_strictAnti hα (n + 1)).trans (distToInt_bestApprox_strictAnti hα n)
  have hsub_lt : |e (n + 2) - e n| < |e n| := by
    rcases lt_or_gt_of_ne (show e n ≠ 0 from fun h =>
      by rw [h, zero_mul] at hsame; exact lt_irrefl 0 hsame)
      with hneg | hpos
    · have h2 : e (n + 2) < 0 := by nlinarith
      rw [abs_of_neg hneg] at hlt2 ⊢; rw [abs_of_neg h2] at hlt2
      rw [abs_of_nonneg (by linarith)]; linarith
    · have h2 : 0 < e (n + 2) := by nlinarith
      rw [abs_of_pos hpos] at hlt2 ⊢; rw [abs_of_pos h2] at hlt2
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  set k : ℕ := bestApproxDenom hα (n + 2) - bestApproxDenom hα n
  have hq_lt2 : bestApproxDenom hα n < bestApproxDenom hα (n + 2) :=
    (bestApproxDenom_strictMono hα n).trans (bestApproxDenom_strictMono hα (n + 1))
  have hk1 : 1 ≤ k := by omega
  have hkd : distToInt ((k : ℝ) * α) < distToInt ((bestApproxDenom hα n : ℝ) * α) := by
    calc distToInt ((k : ℝ) * α)
        ≤ |(k : ℝ) * α - ((round ((bestApproxDenom hα (n + 2) : ℝ) * α) -
            round ((bestApproxDenom hα n : ℝ) * α) : ℤ) : ℝ)| := distToInt_le_abs_sub_int _ _
      _ = |e (n + 2) - e n| := by
          dsimp only [k, e]; rw [Nat.cast_sub hq_lt2.le]; push_cast; congr 1; ring
      _ < |e n| := hsub_lt
  by_contra hlt_sum
  push Not at hlt_sum
  have hk_lt : k < bestApproxDenom hα (n + 1) := by omega
  exact not_lt_of_ge (bestApprox_minimal hα n hk1 hk_lt) hkd

public theorem two_pow_le_bestApproxDenom {α : ℝ} (hα : Irrational α) (m : ℕ) :
    2 ^ m ≤ bestApproxDenom hα (2 * m) := by
  induction m with
  | zero => simp [bestApproxDenom_zero]
  | succ m ih =>
    have hfib := bestApproxDenom_fib hα (2 * m)
    have hgt := bestApproxDenom_strictMono hα (2 * m)
    have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2, pow_succ]
    omega

/-- **Upper bound on `q_{n+1}` from `isExpDiophantine α c`:**
if `isExpDiophantine α c`, there exists `C > 0` such that `q_{n+1} ≤ C * exp (c * q_n)` for all `n`.
-/
public theorem bestApproxDenom_succ_le_exp {α c : ℝ} (hα : Irrational α) (hc : 0 ≤ c)
    (hdioph : isExpDiophantine α c) :
    ∃ C > 0, ∀ n : ℕ, (bestApproxDenom hα (n + 1) : ℝ) ≤
      C * Real.exp (c * (bestApproxDenom hα n : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := norm_exp_sub_one_ge_of_isExpDiophantine hdioph
  -- Note `‖e^{2πi k α} - 1‖ = 2 |sin(π k α)| ≤ 2 π distToInt (k α)`.
  refine ⟨2 + 2 * Real.pi / C₀, by positivity, fun n => ?_⟩
  set q := bestApproxDenom hα n
  set q1 := bestApproxDenom hα (n + 1)
  have hq_pos : 1 ≤ q := bestApproxDenom_pos hα n
  have hq_lt : q < q1 := bestApproxDenom_strictMono hα n
  have hq1_ge2 : 2 ≤ q1 := by omega
  have hup := (distToInt_bestApprox_bounds hα n).2
  have hlow_sin : C₀ * Real.exp (-c * (q : ℝ)) ≤ 2 * Real.pi * distToInt ((q : ℝ) * α) := by
    have h1 := hC₀ (q : ℤ) (Int.ofNat_ne_zero.mpr (by omega))
    simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)] at h1
    have hnorm : ‖cexp (2 * Real.pi * I * (q : ℂ) * (α : ℂ)) - 1‖ ≤
        2 * Real.pi * distToInt ((q : ℝ) * α) := by
      set θ : ℝ := (q : ℝ) * α
      have harg : cexp (2 * Real.pi * I * (q : ℂ) * (α : ℂ)) - 1 =
          cexp ((Real.pi * θ : ℝ) * I) *
            (cexp ((Real.pi * θ : ℝ) * I) - cexp (-((Real.pi * θ : ℝ) * I))) := by
        rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        · congr 1; dsimp only [θ]; push_cast; ring
        · simp
      have hsin : cexp ((Real.pi * θ : ℝ) * I) - cexp (-((Real.pi * θ : ℝ) * I)) =
          2 * I * Complex.sin ((Real.pi * θ : ℝ) : ℂ) := by
        rw [Complex.sin]; field_simp [Complex.I_ne_zero]; ring_nf; rw [Complex.I_sq]; ring
      rw [harg, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hsin, norm_mul, norm_mul,
        norm_ofNat, Complex.norm_I, mul_one, ← Complex.ofReal_sin, Complex.norm_real,
        Real.norm_eq_abs, abs_sin_pi_eq_sin_pi_distToInt]
      have hle := Real.sin_le (by nlinarith [distToInt_nonneg θ, Real.pi_pos] :
        0 ≤ Real.pi * distToInt θ)
      linarith
    exact h1.trans hnorm
  have hq1_sub_pos : (0 : ℝ) < (q1 : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q1 : ℝ) := Nat.cast_le.mpr hq1_ge2; linarith
  have hbd : C₀ * Real.exp (-c * (q : ℝ)) < 2 * Real.pi / ((q1 : ℝ) - 1) := by
    have hmul := mul_lt_mul_of_pos_left hup (by positivity : (0 : ℝ) < 2 * Real.pi)
    rw [mul_one_div] at hmul
    exact hlow_sin.trans_lt hmul
  have hq1_sub_le : (q1 : ℝ) - 1 ≤ (2 * Real.pi / C₀) * Real.exp (c * (q : ℝ)) := by
    rw [lt_div_iff₀ hq1_sub_pos] at hbd
    have hexp_pos : 0 < Real.exp (-c * (q : ℝ)) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right hbd.le (Real.exp_pos (c * (q : ℝ))).le
    have hcancel : Real.exp (-c * (q : ℝ)) * Real.exp (c * (q : ℝ)) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    have hstep : C₀ * ((q1 : ℝ) - 1) ≤ 2 * Real.pi * Real.exp (c * (q : ℝ)) := by
      have : C₀ * Real.exp (-c * (q : ℝ)) * ((q1 : ℝ) - 1) * Real.exp (c * (q : ℝ)) =
          C₀ * ((q1 : ℝ) - 1) * (Real.exp (-c * (q : ℝ)) * Real.exp (c * (q : ℝ))) := by ring
      rw [this, hcancel, mul_one] at hmul; exact hmul
    rw [div_mul_eq_mul_div, le_div_iff₀ hC₀_pos]
    linarith
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (c * (q : ℝ)) := Real.one_le_exp (by positivity)
  linarith

end BestApproximantsAndPhase

section ShiftedSineProductAndBorelCantelli

/-- **Polynomial lower bound on shifted complete-residue sine products (with explicit separation):**
if `q ≥ 8`, `gcd(|p|, q) = 1`, `0 ≤ ε ≤ 1 / (2 q)`, `y : Fin q → ℝ` approximates
`x + r * p / q (mod 1)` to within `ε`, and every `r ≠ r_*` satisfies `1 / (4 q) ≤ distToInt (y r)`,
then `1 / (64 * q ^ 5) ≤ ∏_{r ≠ r_*} 2 * |sin (π * y r)|`. -/
public theorem prod_two_sin_shifted_residues_ge_of_sep {q : ℕ} (hq : 8 ≤ q) {p : ℤ}
    (hpq : Nat.Coprime p.natAbs q) (x ε : ℝ) (_hε0 : 0 ≤ ε) (hε : ε ≤ 1 / (2 * (q : ℝ)))
    (y : Fin q → ℝ) (hy : ∀ r : Fin q, distToInt (y r - (x + (r : ℝ) * (p : ℝ) / (q : ℝ))) ≤ ε)
    (r_star : Fin q) (hsep : ∀ r : Fin q, r ≠ r_star → 1 / (4 * (q : ℝ)) ≤ distToInt (y r)) :
    1 / (64 * (q : ℝ) ^ 5) ≤
      ∏ r ∈ Finset.univ.erase r_star, (2 * |Real.sin (Real.pi * y r)|) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqZ_pos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr (by omega)
  set a : ℝ := Int.fract ((q : ℝ) * x) / (q : ℝ)
  have ha0 : 0 ≤ a := div_nonneg (Int.fract_nonneg _) hq_pos.le
  have ha1 : a < 1 / (q : ℝ) := div_lt_div_of_pos_right (Int.fract_lt_one _) hq_pos
  -- Bijection `m : Fin q → Fin q` sending `r` to `(⌊q * x⌋ + r * p) mod q`.
  let m : Fin q → Fin q := fun r =>
    ⟨((⌊(q : ℝ) * x⌋ + (r : ℤ) * p) % (q : ℤ)).toNat, by
      have h1 := Int.emod_lt_of_pos (⌊(q : ℝ) * x⌋ + (r : ℤ) * p) hqZ_pos
      have h0 := Int.emod_nonneg (⌊(q : ℝ) * x⌋ + (r : ℤ) * p) hqZ_pos.ne'
      omega⟩
  have hm_bij : Function.Bijective m := by
    refine (Fintype.bijective_iff_injective_and_card m).mpr ⟨?_, rfl⟩
    intro r₁ r₂ heq
    have hval : ((⌊(q : ℝ) * x⌋ + (r₁ : ℤ) * p) % (q : ℤ)) =
        ((⌊(q : ℝ) * x⌋ + (r₂ : ℤ) * p) % (q : ℤ)) := by
      have h1 := congr_arg Fin.val heq
      dsimp only [m] at h1
      have hnn1 := Int.emod_nonneg (⌊(q : ℝ) * x⌋ + (r₁ : ℤ) * p) hqZ_pos.ne'
      have hnn2 := Int.emod_nonneg (⌊(q : ℝ) * x⌋ + (r₂ : ℤ) * p) hqZ_pos.ne'
      omega
    have hdvd : (q : ℤ) ∣ ((r₁ : ℤ) - (r₂ : ℤ)) * p := by
      have hsub : (q : ℤ) ∣ (⌊(q : ℝ) * x⌋ + (r₁ : ℤ) * p) - (⌊(q : ℝ) * x⌋ + (r₂ : ℤ) * p) := by
        refine ⟨(⌊(q : ℝ) * x⌋ + (r₁ : ℤ) * p) / (q : ℤ) -
          (⌊(q : ℝ) * x⌋ + (r₂ : ℤ) * p) / (q : ℤ), ?_⟩
        have h1 := Int.mul_ediv_add_emod (⌊(q : ℝ) * x⌋ + (r₁ : ℤ) * p) (q : ℤ)
        have h2 := Int.mul_ediv_add_emod (⌊(q : ℝ) * x⌋ + (r₂ : ℤ) * p) (q : ℤ)
        rw [mul_sub]; linarith
      simpa [sub_mul] using hsub
    have hcopZ : IsCoprime (q : ℤ) p :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using hpq.symm)
    have hdvd_r : (q : ℤ) ∣ (r₁ : ℤ) - (r₂ : ℤ) := hcopZ.dvd_of_dvd_mul_right hdvd
    have hlt : |(r₁ : ℤ) - (r₂ : ℤ)| < (q : ℤ) := by
      rw [abs_lt]; constructor <;> omega
    have h0 : (r₁ : ℤ) - (r₂ : ℤ) = 0 := by
      by_contra hne
      rcases hdvd_r with ⟨k, hk⟩
      have hk_ne : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact hne hk
      have hk1 : 1 ≤ |k| := Int.one_le_abs hk_ne
      have habs : |(r₁ : ℤ) - (r₂ : ℤ)| = (q : ℤ) * |k| := by
        rw [hk, abs_mul, abs_of_pos hqZ_pos]
      nlinarith
    exact Fin.ext (by omega)
  have hgrid : ∀ r : Fin q,
      ∃ K : ℤ, x + (r : ℝ) * (p : ℝ) / (q : ℝ) = (K : ℝ) + a + ((m r : ℕ) : ℝ) / (q : ℝ) := by
    intro r
    set N : ℤ := ⌊(q : ℝ) * x⌋ + (r : ℤ) * p
    refine ⟨N / (q : ℤ), ?_⟩
    have hdiv_mod : (q : ℤ) * (N / (q : ℤ)) + N % (q : ℤ) = N := Int.mul_ediv_add_emod N (q : ℤ)
    have hmod_nat : ((m r : ℕ) : ℤ) = N % (q : ℤ) := by
      dsimp only [m]
      exact Int.toNat_of_nonneg (Int.emod_nonneg N hqZ_pos.ne')
    have hN_real : (N : ℝ) = (q : ℝ) * ((N / (q : ℤ) : ℤ) : ℝ) + ((m r : ℕ) : ℝ) := by
      have : (N : ℤ) = (q : ℤ) * (N / (q : ℤ)) + ((m r : ℕ) : ℤ) := by omega
      exact_mod_cast this
    have hx_eq : (q : ℝ) * x = (⌊(q : ℝ) * x⌋ : ℝ) + Int.fract ((q : ℝ) * x) := by
      rw [Int.fract]; ring
    have hnum : (q : ℝ) * (x + (r : ℝ) * (p : ℝ) / (q : ℝ)) =
        (q : ℝ) * (((N / (q : ℤ) : ℤ) : ℝ) + a + ((m r : ℕ) : ℝ) / (q : ℝ)) := by
      dsimp only [a, N] at hN_real ⊢
      push_cast at hN_real ⊢
      field_simp [hq_pos.ne']
      linarith
    exact mul_left_cancel₀ hq_pos.ne' hnum
  -- Step 1: Every `r ≠ r_star` satisfies `1 / q ≤ 2 * |sin(π * y r)|`.
  have hterm_ge_inv : ∀ r ∈ Finset.univ.erase r_star,
      1 / (q : ℝ) ≤ 2 * |Real.sin (Real.pi * y r)| := by
    intro r hr
    have hr_ne : r ≠ r_star := (Finset.mem_erase.mp hr).1
    have hdist_yr := hsep r hr_ne
    have hsin := four_mul_distToInt_le_two_abs_sin (y r)
    have h4 : 4 * (1 / (4 * (q : ℝ))) = 1 / (q : ℝ) := by field_simp [hq_pos.ne']
    linarith
  -- Step 2: Good interior indices `S_lo := {r | 3 ≤ m r < q / 2}` and `S_hi := {r | q / 2 + 1 ≤ m r
  -- ≤ q - 3}`.
  let S_lo : Finset (Fin q) :=
    (Finset.univ.erase r_star).filter fun r => 3 ≤ (m r : ℕ) ∧ (m r : ℕ) < q / 2
  let S_hi : Finset (Fin q) :=
    (Finset.univ.erase r_star).filter fun r => q / 2 + 1 ≤ (m r : ℕ) ∧ (m r : ℕ) ≤ q - 3
  have hdisj : Disjoint S_lo S_hi := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    have hm1 := (Finset.mem_filter.mp h1).2
    have hm2 := (Finset.mem_filter.mp h2).2
    omega
  set S_rem : Finset (Fin q) := (Finset.univ.erase r_star) \ (S_lo ∪ S_hi)
  have hpart : (S_lo ∪ S_hi) ∪ S_rem = Finset.univ.erase r_star :=
    Finset.union_sdiff_of_subset
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  -- Lower bound on each term in `S_lo`: `2 sin (π (m r - 1) / q) ≤ 2 |sin (π y r)|`.
  have hlo_term : ∀ r ∈ S_lo,
      2 * Real.sin (Real.pi * (((m r : ℕ) - 1 : ℕ) : ℝ) / (q : ℝ)) ≤
        2 * |Real.sin (Real.pi * y r)| := by
    intro r hr
    have hm_bd := (Finset.mem_filter.mp hr).2
    obtain ⟨K, hK⟩ := hgrid r
    have ha_le : a + ((m r : ℕ) : ℝ) / (q : ℝ) ≤ 1 / 2 := by
      have hm_le : ((m r : ℕ) : ℝ) + 1 ≤ (q : ℝ) / 2 := by
        have : (m r : ℕ) + 1 ≤ q / 2 := by omega
        have h2 : 2 * ((m r : ℕ) + 1) ≤ q := by omega
        have h2R : (2 : ℝ) * (((m r : ℕ) : ℝ) + 1) ≤ (q : ℝ) := by exact_mod_cast h2
        linarith
      have hsum : a + ((m r : ℕ) : ℝ) / (q : ℝ) < (((m r : ℕ) : ℝ) + 1) / (q : ℝ) := by
        rw [add_div]; linarith
      have hdiv : (((m r : ℕ) : ℝ) + 1) / (q : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hq_pos]; linarith
      linarith
    have hdist_grid : a + ((m r : ℕ) : ℝ) / (q : ℝ) ≤ distToInt (x + (r : ℝ) * (p : ℝ) / (q : ℝ)) :=
      by
      rw [hK, add_assoc, add_comm (K : ℝ), distToInt_add_int]
      have hnn : 0 ≤ a + ((m r : ℕ) : ℝ) / (q : ℝ) := by positivity
      rw [distToInt_eq_self_of_nonneg_of_le_half hnn ha_le]
    have hdist_yr : (((m r : ℕ) - 1 : ℕ) : ℝ) / (q : ℝ) ≤ distToInt (y r) := by
      have hsym : distToInt ((x + (r : ℝ) * (p : ℝ) / (q : ℝ)) - y r) =
          distToInt (y r - (x + (r : ℝ) * (p : ℝ) / (q : ℝ))) := by
        rw [← distToInt_neg]; congr 1; ring
      have h1 : distToInt (x + (r : ℝ) * (p : ℝ) / (q : ℝ)) ≤ distToInt (y r) + ε := by
        have hadd := distToInt_add_le (y r) ((x + (r : ℝ) * (p : ℝ) / (q : ℝ)) - y r)
        have heq : y r + ((x + (r : ℝ) * (p : ℝ) / (q : ℝ)) - y r) =
            x + (r : ℝ) * (p : ℝ) / (q : ℝ) := by ring
        rw [heq, hsym] at hadd; linarith [hy r]
      have hcast : (((m r : ℕ) - 1 : ℕ) : ℝ) / (q : ℝ) = ((m r : ℕ) : ℝ) / (q : ℝ) - 1 / (q : ℝ) :=
        by
        rw [Nat.cast_sub (by omega : 1 ≤ (m r : ℕ)), Nat.cast_one, sub_div]
      rw [hcast]
      have : ε ≤ 1 / (q : ℝ) := hε.trans (by
        rw [div_le_div_iff₀ (by positivity) hq_pos]; linarith)
      linarith
    rw [abs_sin_pi_eq_sin_pi_distToInt]
    have harg : Real.pi * (((m r : ℕ) - 1 : ℕ) : ℝ) / (q : ℝ) =
        Real.pi * ((((m r : ℕ) - 1 : ℕ) : ℝ) / (q : ℝ)) := by ring
    rw [harg]
    refine mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_) zero_le_two
    · nlinarith [Real.pi_pos, div_nonneg (Nat.cast_nonneg (α := ℝ) ((m r : ℕ) - 1)) hq_pos.le]
    · nlinarith [distToInt_le_half (y r), Real.pi_pos]
    · exact mul_le_mul_of_nonneg_left hdist_yr Real.pi_pos.le
  -- Lower bound on each term in `S_hi`: `2 sin (π (m r + 2) / q) ≤ 2 |sin (π y r)|`.
  have hhi_term : ∀ r ∈ S_hi,
      2 * Real.sin (Real.pi * (((m r : ℕ) + 2 : ℕ) : ℝ) / (q : ℝ)) ≤
        2 * |Real.sin (Real.pi * y r)| := by
    intro r hr
    have hm_bd := (Finset.mem_filter.mp hr).2
    obtain ⟨K, hK⟩ := hgrid r
    have hdist_grid : ((q - (m r : ℕ) - 1 : ℕ) : ℝ) / (q : ℝ) ≤
        distToInt (x + (r : ℝ) * (p : ℝ) / (q : ℝ)) := by
      rw [hK, add_assoc, add_comm (K : ℝ), distToInt_add_int]
      set t : ℝ := 1 - (a + ((m r : ℕ) : ℝ) / (q : ℝ))
      have ht_lo : ((q - (m r : ℕ) - 1 : ℕ) : ℝ) / (q : ℝ) < t := by
        dsimp only [t]
        have hcast : ((q - (m r : ℕ) - 1 : ℕ) : ℝ) / (q : ℝ) =
            1 - ((m r : ℕ) : ℝ) / (q : ℝ) - 1 / (q : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ q - (m r : ℕ)),
            Nat.cast_sub (by omega : (m r : ℕ) ≤ q), Nat.cast_one]
          field_simp [hq_pos.ne']
        rw [hcast]; linarith
      have ht_hi : t ≤ 1 / 2 := by
        dsimp only [t]
        have h2 : q ≤ 2 * (m r : ℕ) := by omega
        have h2R : (q : ℝ) ≤ 2 * ((m r : ℕ) : ℝ) := by exact_mod_cast h2
        have : 1 / 2 ≤ ((m r : ℕ) : ℝ) / (q : ℝ) := by rw [le_div_iff₀ hq_pos]; linarith
        linarith
      have ht0 : 0 ≤ t := lt_of_le_of_lt (by positivity) ht_lo |>.le
      have hdt : distToInt (a + ((m r : ℕ) : ℝ) / (q : ℝ)) = t := by
        have h1 : distToInt (a + ((m r : ℕ) : ℝ) / (q : ℝ)) = distToInt (-t) := by
          rw [show a + ((m r : ℕ) : ℝ) / (q : ℝ) = -t +
            ((1 : ℤ) : ℝ) by dsimp only [t]; push_cast; ring,
            distToInt_add_int]
        rw [h1, distToInt_neg, distToInt_eq_self_of_nonneg_of_le_half ht0 ht_hi]
      rw [hdt]; exact ht_lo.le
    have hdist_yr : ((q - ((m r : ℕ) + 2) : ℕ) : ℝ) / (q : ℝ) ≤ distToInt (y r) := by
      have hsym : distToInt ((x + (r : ℝ) * (p : ℝ) / (q : ℝ)) - y r) =
          distToInt (y r - (x + (r : ℝ) * (p : ℝ) / (q : ℝ))) := by
        rw [← distToInt_neg]; congr 1; ring
      have h1 : distToInt (x + (r : ℝ) * (p : ℝ) / (q : ℝ)) ≤ distToInt (y r) + ε := by
        have hadd := distToInt_add_le (y r) ((x + (r : ℝ) * (p : ℝ) / (q : ℝ)) - y r)
        have heq : y r + ((x + (r : ℝ) * (p : ℝ) / (q : ℝ)) - y r) =
            x + (r : ℝ) * (p : ℝ) / (q : ℝ) := by ring
        rw [heq, hsym] at hadd; linarith [hy r]
      have hcast : ((q - ((m r : ℕ) + 2) : ℕ) : ℝ) / (q : ℝ) =
          ((q - (m r : ℕ) - 1 : ℕ) : ℝ) / (q : ℝ) - 1 / (q : ℝ) := by
        rw [Nat.cast_sub (by omega : (m r : ℕ) + 2 ≤ q),
          Nat.cast_sub (by omega : 1 ≤ q - (m r : ℕ)),
          Nat.cast_sub (by omega : (m r : ℕ) ≤ q)]
        push_cast; field_simp [hq_pos.ne']; ring
      rw [hcast]
      have : ε ≤ 1 / (q : ℝ) := hε.trans (by rw [div_le_div_iff₀ (by positivity) hq_pos]; linarith)
      linarith
    have hsin_eq : Real.sin (Real.pi * (((m r : ℕ) + 2 : ℕ) : ℝ) / (q : ℝ)) =
        Real.sin (Real.pi * (((q - ((m r : ℕ) + 2) : ℕ) : ℝ) / (q : ℝ))) := by
      rw [← Real.sin_pi_sub]
      congr 1
      rw [Nat.cast_sub (by omega : (m r : ℕ) + 2 ≤ q)]
      push_cast; field_simp [hq_pos.ne']
    rw [hsin_eq, abs_sin_pi_eq_sin_pi_distToInt]
    refine mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_) zero_le_two
    · nlinarith [Real.pi_pos, div_nonneg (Nat.cast_nonneg (α := ℝ) (q - ((m r : ℕ) + 2))) hq_pos.le]
    · nlinarith [distToInt_le_half (y r), Real.pi_pos]
    · exact mul_le_mul_of_nonneg_left hdist_yr Real.pi_pos.le
  -- Step 3: Compare product over `S_lo ∪ S_hi` against `∏_{j=1}^{q-1} 2 sin(π j / q) = q`.
  let I_lo : Finset ℕ := S_lo.image (fun r => (m r : ℕ) - 1)
  let I_hi : Finset ℕ := S_hi.image (fun r => (m r : ℕ) + 2)
  have hI_disj : Disjoint I_lo I_hi := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rcases Finset.mem_image.mp hj1 with ⟨r1, hr1, rfl⟩
    rcases Finset.mem_image.mp hj2 with ⟨r2, hr2, hEq⟩
    have := (Finset.mem_filter.mp hr1).2
    have := (Finset.mem_filter.mp hr2).2
    omega
  have hI_sub : I_lo ∪ I_hi ⊆ Finset.Ico 1 q := by
    intro j hj
    rcases Finset.mem_union.mp hj with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨r, hr, rfl⟩
      have := (Finset.mem_filter.mp hr).2; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · rcases Finset.mem_image.mp h2 with ⟨r, hr, rfl⟩
      have := (Finset.mem_filter.mp hr).2; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hmiss_card : (Finset.Ico 1 q \ (I_lo ∪ I_hi)).card ≤ 6 := by
    -- Every `j ∈ Ico 1 q \ (I_lo ∪ I_hi)` lies in `{1, q/2 - 1, q/2, q/2 + 1, q/2 + 2}` or is the
    -- shifted image of `m r_star`!
    let B : Finset ℕ := {1, q / 2 - 1, q / 2, q / 2 + 1, q / 2 + 2,
      if 3 ≤ (m r_star : ℕ) ∧ (m r_star : ℕ) < q / 2 then (m r_star : ℕ) - 1
      else (m r_star : ℕ) + 2}
    have hsub_B : Finset.Ico 1 q \ (I_lo ∪ I_hi) ⊆ B := by
      intro j hj
      have hj_Ico := (Finset.mem_sdiff.mp hj).1
      have hj_not := (Finset.mem_sdiff.mp hj).2
      have hj1 := (Finset.mem_Ico.mp hj_Ico).1
      have hjq := (Finset.mem_Ico.mp hj_Ico).2
      by_cases h1 : j = 1
      · simp [B, h1]
      by_cases hmid : q / 2 - 1 ≤ j ∧ j ≤ q / 2 + 2
      · have : j = q / 2 - 1 ∨ j = q / 2 ∨ j = q / 2 + 1 ∨ j = q / 2 + 2 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> simp [B]
      -- Either `2 ≤ j < q/2 - 1` (so `j + 1 ∈ [3, q/2)`) or `q/2 + 3 ≤ j < q` (so `j - 2 ∈ [q/2+1,
      -- q-3]`).
      · rcases lt_or_gt_of_ne (show j ≠ q / 2 from fun h =>
          hmid ⟨by omega, by omega⟩) with hlt | hgt
        · have hj_lt : j < q / 2 - 1 := by omega
          obtain ⟨r, hr⟩ := hm_bij.2 ⟨j + 1, by omega⟩
          have hr_val : (m r : ℕ) = j + 1 := congr_arg Fin.val hr
          have hr_eq : r = r_star := by
            by_contra hne
            apply hj_not
            refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, ?_, by omega⟩)
            exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r⟩,
              by omega, by omega⟩
          subst hr_eq
          have hcond : 3 ≤ (m r : ℕ) ∧ (m r : ℕ) < q / 2 := ⟨by omega, by omega⟩
          simp only [B, Finset.mem_insert, Finset.mem_singleton, hcond, and_self, ↓reduceIte]
          right; right; right; right; right; omega
        · have hj_gt : q / 2 + 2 < j := by omega
          obtain ⟨r, hr⟩ := hm_bij.2 ⟨j - 2, by omega⟩
          have hr_val : (m r : ℕ) = j - 2 := congr_arg Fin.val hr
          have hr_eq : r = r_star := by
            by_contra hne
            apply hj_not
            refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, ?_, by omega⟩)
            exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r⟩,
              by omega, by omega⟩
          subst hr_eq
          have hcond : ¬ (3 ≤ (m r : ℕ) ∧ (m r : ℕ) < q / 2) := by omega
          simp only [B, Finset.mem_insert, Finset.mem_singleton, hcond, ↓reduceIte]
          right; right; right; right; right; omega
    calc (Finset.Ico 1 q \ (I_lo ∪ I_hi)).card ≤ B.card := Finset.card_le_card hsub_B
      _ ≤ 6 := by
        dsimp only [B]
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp))))))))))
  have hrem_card : S_rem.card ≤ 6 := by
    have hsub_rem : S_rem.image (fun r => (m r : ℕ)) ⊆ {0, 1, 2, q / 2, q - 2, q - 1} := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨r, hr, rfl⟩
      have h1 := (Finset.mem_sdiff.mp hr).1
      have h2 := (Finset.mem_sdiff.mp hr).2
      have hnot_lo : ¬ (3 ≤ (m r : ℕ) ∧ (m r : ℕ) < q / 2) := fun hc =>
        h2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, hc⟩))
      have hnot_hi : ¬ (q / 2 + 1 ≤ (m r : ℕ) ∧ (m r : ℕ) ≤ q - 3) := fun hc =>
        h2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h1, hc⟩))
      have hltq := (m r).isLt
      have : (m r : ℕ) = 0 ∨ (m r : ℕ) = 1 ∨ (m r : ℕ) = 2 ∨ (m r : ℕ) = q / 2 ∨
          (m r : ℕ) = q - 2 ∨ (m r : ℕ) = q - 1 := by omega
      rcases this with h | h | h | h | h | h <;> simp [h]
    have hinj_m : Set.InjOn (fun r : Fin q => (m r : ℕ)) S_rem := fun a _ b _ hab =>
      hm_bij.1 (Fin.ext hab)
    rw [← Finset.card_image_of_injOn hinj_m]
    exact (Finset.card_le_card hsub_rem).trans
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by simp)))))))))))
  -- Combine product bounds!
  have hprod_lo : (∏ j ∈ I_lo, (2 * Real.sin (Real.pi * (j : ℝ) / (q : ℝ)))) ≤
      ∏ r ∈ S_lo, (2 * |Real.sin (Real.pi * y r)|) := by
    have hinj : Set.InjOn (fun r : Fin q => (m r : ℕ) - 1) S_lo := by
      intro r1 hr1 r2 hr2 hEq
      dsimp only at hEq
      have := (Finset.mem_filter.mp hr1).2
      have := (Finset.mem_filter.mp hr2).2
      exact hm_bij.1 (Fin.ext (by omega))
    rw [Finset.prod_image hinj]
    refine Finset.prod_le_prod₀ (fun r hr => ?_) hlo_term
    have := (Finset.mem_filter.mp hr).2
    refine mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)
    have hle1 : (((m r : ℕ) - 1 : ℕ) : ℝ) / (q : ℝ) ≤ 1 :=
      (div_le_one hq_pos).mpr (Nat.cast_le.mpr (by omega))
    nlinarith [Real.pi_pos, show Real.pi * (((m r : ℕ) - 1 : ℕ) : ℝ) / (q : ℝ) =
      Real.pi * ((((m r : ℕ) - 1 : ℕ) : ℝ) / (q : ℝ)) by ring]
  have hprod_hi : (∏ j ∈ I_hi, (2 * Real.sin (Real.pi * (j : ℝ) / (q : ℝ)))) ≤
      ∏ r ∈ S_hi, (2 * |Real.sin (Real.pi * y r)|) := by
    have hinj : Set.InjOn (fun r : Fin q => (m r : ℕ) + 2) S_hi := fun r1 _ r2 _ hEq => by
      dsimp only at hEq
      exact hm_bij.1 (Fin.ext (by omega))
    rw [Finset.prod_image hinj]
    refine Finset.prod_le_prod₀ (fun r hr => ?_) hhi_term
    have := (Finset.mem_filter.mp hr).2
    refine mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)
    have hle1 : (((m r : ℕ) + 2 : ℕ) : ℝ) / (q : ℝ) ≤ 1 :=
      (div_le_one hq_pos).mpr (Nat.cast_le.mpr (by omega))
    nlinarith [Real.pi_pos, show Real.pi * (((m r : ℕ) + 2 : ℕ) : ℝ) / (q : ℝ) =
      Real.pi * ((((m r : ℕ) + 2 : ℕ) : ℝ) / (q : ℝ)) by ring]
  have hprod_miss : (∏ j ∈ Finset.Ico 1 q \ (I_lo ∪ I_hi),
      (2 * Real.sin (Real.pi * (j : ℝ) / (q : ℝ)))) ≤ 64 := by
    calc (∏ j ∈ Finset.Ico 1 q \ (I_lo ∪ I_hi), (2 * Real.sin (Real.pi * (j : ℝ) / (q : ℝ))))
        ≤ ∏ _j ∈ Finset.Ico 1 q \ (I_lo ∪ I_hi), (2 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun j hj => ?_) (fun j _ =>
            by linarith [Real.sin_le_one (Real.pi * (j : ℝ) / (q : ℝ))])
          have hj_Ico := (Finset.mem_sdiff.mp hj).1
          have := (Finset.mem_Ico.mp hj_Ico).2
          refine mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)
          have hle1 : (j : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr (Nat.cast_le.mpr (by omega))
          nlinarith [Real.pi_pos,
            show Real.pi * (j : ℝ) / (q : ℝ) = Real.pi * ((j : ℝ) / (q : ℝ)) by ring]
      _ = (2 : ℝ) ^ (Finset.Ico 1 q \ (I_lo ∪ I_hi)).card := by simp
      _ ≤ (2 : ℝ) ^ 6 := pow_le_pow_right₀ (by norm_num) hmiss_card
      _ = 64 := by norm_num
  have hprod_I : (q : ℝ) / 64 ≤
      ∏ j ∈ I_lo ∪ I_hi, (2 * Real.sin (Real.pi * (j : ℝ) / (q : ℝ))) := by
    have hsplit_q : (q : ℝ) =
        (∏ j ∈ I_lo ∪ I_hi, (2 * Real.sin (Real.pi * (j : ℝ) / (q : ℝ)))) *
          (∏ j ∈ Finset.Ico 1 q \ (I_lo ∪ I_hi), (2 * Real.sin (Real.pi * (j : ℝ) / (q : ℝ)))) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hI_sub,
        prod_two_sin_pi_div (by omega)]
    have hnn_I : 0 ≤ ∏ j ∈ I_lo ∪ I_hi, (2 * Real.sin (Real.pi * (j : ℝ) / (q : ℝ))) := by
      refine Finset.prod_nonneg fun j hj => ?_
      have hj_Ico := hI_sub hj
      have := (Finset.mem_Ico.mp hj_Ico).2
      refine mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)
      have hle1 : (j : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr (Nat.cast_le.mpr (by omega))
      nlinarith [Real.pi_pos,
        show Real.pi * (j : ℝ) / (q : ℝ) = Real.pi * ((j : ℝ) / (q : ℝ)) by ring]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 64)]
    nlinarith [hsplit_q, hprod_miss]
  have hprod_rem : 1 / (q : ℝ) ^ 6 ≤ ∏ r ∈ S_rem, (2 * |Real.sin (Real.pi * y r)|) := by
    calc 1 / (q : ℝ) ^ 6
        = (1 / (q : ℝ)) ^ 6 := by rw [one_div_pow]
      _ ≤ (1 / (q : ℝ)) ^ S_rem.card :=
          pow_le_pow_of_le_one (by positivity)
            ((div_le_one hq_pos).mpr (by exact_mod_cast (by omega : 1 ≤ q))) hrem_card
      _ = ∏ _r ∈ S_rem, (1 / (q : ℝ)) := by simp
      _ ≤ ∏ r ∈ S_rem, (2 * |Real.sin (Real.pi * y r)|) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) fun r hr =>
            hterm_ge_inv r (Finset.mem_sdiff.mp hr).1
  rw [← hpart, Finset.prod_union disjoint_sdiff_self_right, Finset.prod_union hdisj]
  have hprod_lohi : (q : ℝ) / 64 ≤
      (∏ r ∈ S_lo, (2 * |Real.sin (Real.pi * y r)|)) *
        (∏ r ∈ S_hi, (2 * |Real.sin (Real.pi * y r)|)) := by
    rw [Finset.prod_union hI_disj] at hprod_I
    have hnn_lo : 0 ≤ ∏ j ∈ I_lo, (2 * Real.sin (Real.pi * (j : ℝ) / (q : ℝ))) := by
      refine Finset.prod_nonneg fun j hj => ?_
      have := (Finset.mem_Ico.mp (hI_sub (Finset.mem_union_left _ hj))).2
      refine mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)
      have hle1 : (j : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr (Nat.cast_le.mpr (by omega))
      nlinarith [Real.pi_pos,
        show Real.pi * (j : ℝ) / (q : ℝ) = Real.pi * ((j : ℝ) / (q : ℝ)) by ring]
    have hnn_hi : 0 ≤ ∏ j ∈ I_hi, (2 * Real.sin (Real.pi * (j : ℝ) / (q : ℝ))) := by
      refine Finset.prod_nonneg fun j hj => ?_
      have := (Finset.mem_Ico.mp (hI_sub (Finset.mem_union_right _ hj))).2
      refine mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)
      have hle1 : (j : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr (Nat.cast_le.mpr (by omega))
      nlinarith [Real.pi_pos,
        show Real.pi * (j : ℝ) / (q : ℝ) = Real.pi * ((j : ℝ) / (q : ℝ)) by ring]
    exact hprod_I.trans (mul_le_mul hprod_lo hprod_hi hnn_hi (Finset.prod_nonneg fun _ _ =>
      by positivity))
  calc 1 / (64 * (q : ℝ) ^ 5)
      = ((q : ℝ) / 64) * (1 / (q : ℝ) ^ 6) := by field_simp [hq_pos.ne']
    _ ≤ ((∏ r ∈ S_lo, (2 * |Real.sin (Real.pi * y r)|)) *
          (∏ r ∈ S_hi, (2 * |Real.sin (Real.pi * y r)|))) *
          (∏ r ∈ S_rem, (2 * |Real.sin (Real.pi * y r)|)) :=
        mul_le_mul hprod_lohi hprod_rem (by positivity) (by positivity)

/-- **Polynomial lower bound on shifted complete-residue sine products (`ε ≤ 1 / (4 q)`):**
automatically deduces `1 / (4 q)` separation from `r_star` minimality. -/
public theorem prod_two_sin_shifted_residues_ge {q : ℕ} (hq : 8 ≤ q) {p : ℤ}
    (hpq : Nat.Coprime p.natAbs q) (x ε : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / (4 * (q : ℝ)))
    (y : Fin q → ℝ) (hy : ∀ r : Fin q, distToInt (y r - (x + (r : ℝ) * (p : ℝ) / (q : ℝ))) ≤ ε)
    (r_star : Fin q) (hr_min : ∀ r : Fin q, distToInt (y r_star) ≤ distToInt (y r)) :
    1 / (64 * (q : ℝ) ^ 5) ≤
      ∏ r ∈ Finset.univ.erase r_star, (2 * |Real.sin (Real.pi * y r)|) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  refine prod_two_sin_shifted_residues_ge_of_sep hq hpq x ε hε0
    (hε.trans (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)) y hy r_star ?_
  intro r hr_ne
  set d : ℕ := ((r : ℤ) - (r_star : ℤ)).natAbs
  have hd1 : 1 ≤ d := Int.natAbs_pos.mpr (sub_ne_zero.mpr fun h => hr_ne (Fin.ext (by omega)))
  have hdq : d < q := by dsimp only [d]; omega
  have hcopZ : IsCoprime (q : ℤ) p :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using hpq.symm)
  have hgrid : 1 / (q : ℝ) ≤ distToInt (((r : ℝ) - (r_star : ℝ)) * (p : ℝ) / (q : ℝ)) := by
    have hsign : distToInt (((r : ℝ) - (r_star : ℝ)) * (p : ℝ) / (q : ℝ)) =
        distToInt ((d : ℝ) * (p : ℝ) / (q : ℝ)) := by
      have hsub : ((r : ℝ) - (r_star : ℝ)) = (((r : ℤ) - (r_star : ℤ) : ℤ) : ℝ) := by
        push_cast; ring
      rw [hsub]
      rcases Int.natAbs_eq ((r : ℤ) - (r_star : ℤ)) with h | h
      · dsimp only [d]; conv_lhs => rw [h]; rw [Int.cast_natCast]
      · dsimp only [d]; conv_lhs =>
          rw [h]; rw [Int.cast_neg, Int.cast_natCast, neg_mul, neg_div, distToInt_neg]
    rw [hsign]
    have hdvd_not : ¬ ((q : ℤ) ∣ (d : ℤ) * p) := fun hdvd => by
      have := Int.le_of_dvd (Int.natCast_pos.mpr (by omega)) (hcopZ.dvd_of_dvd_mul_right hdvd)
      omega
    dsimp only [distToInt]
    set k := round ((d : ℝ) * (p : ℝ) / (q : ℝ))
    have hne : (d : ℤ) * p - k * (q : ℤ) ≠ 0 := fun h0 => hdvd_not ⟨k, by linarith⟩
    have hge1 : (1 : ℝ) ≤ |(((d : ℤ) * p - k * (q : ℤ) : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs hne
    rw [div_le_iff₀ hq_pos]
    have heq : |((d : ℝ) * (p : ℝ) / (q : ℝ) - (k : ℝ))| * (q : ℝ) =
        |(((d : ℤ) * p - k * (q : ℤ) : ℤ) : ℝ)| := by
      have hmul : |((d : ℝ) * (p : ℝ) / (q : ℝ) - (k : ℝ))| * (q : ℝ) =
          |((d : ℝ) * (p : ℝ) / (q : ℝ) - (k : ℝ)) * (q : ℝ)| := by
        rw [abs_mul, abs_of_pos hq_pos]
      rw [hmul]; congr 1; push_cast; field_simp [hq_pos.ne']
    rw [heq]; exact hge1
  have hdiff_ge : 1 / (2 * (q : ℝ)) ≤ distToInt (y r - y r_star) := by
    set a1 := y r - (x + (r : ℝ) * (p : ℝ) / (q : ℝ))
    set a2 := y r_star - (x + (r_star : ℝ) * (p : ℝ) / (q : ℝ))
    have hrew : ((r : ℝ) - (r_star : ℝ)) * (p : ℝ) / (q : ℝ) = (y r - y r_star) + (a2 - a1) := by
      dsimp only [a1, a2]; ring
    have htri := distToInt_add_le (y r - y r_star) (a2 - a1)
    rw [← hrew] at htri
    have hsub_le := distToInt_sub_le a2 a1
    have hhalf : 1 / (q : ℝ) - 2 * (1 / (4 * (q : ℝ))) = 1 / (2 * (q : ℝ)) := by
      field_simp [hq_pos.ne']; ring
    linarith [hy r, hy r_star]
  have htri2 := distToInt_sub_le (y r) (y r_star)
  have hmin := hr_min r
  have hq4 : 1 / (2 * (q : ℝ)) = 2 * (1 / (4 * (q : ℝ))) := by field_simp [hq_pos.ne']; ring
  linarith

/-- **Single consecutive block product lower bound (ZERO hypothesis on `q_{n+1} / q_n`):**
for any `n ≥ 1` with `q := q_n ≥ 8`, any `x : ℝ`, any `a : ℤ`, and `r_star : Fin q` minimizing
`distToInt (x + (a + r) α)`, `1 / (64 * q^5) ≤ ∏_{r ≠ r_star} 2 |sin(π (x + (a + r) α))|`. -/
public theorem prod_two_sin_consec_block_ge {α : ℝ} (hα : Irrational α) {n : ℕ} (hn : 1 ≤ n)
    (hq : 8 ≤ bestApproxDenom hα n) (x : ℝ) (a : ℤ)
    (r_star : Fin (bestApproxDenom hα n))
    (hr_min : ∀ r : Fin (bestApproxDenom hα n),
      distToInt (x + (((a + (r_star : ℤ) : ℤ) : ℝ) * α)) ≤
        distToInt (x + (((a + (r : ℤ) : ℤ) : ℝ) * α))) :
    1 / (64 * (bestApproxDenom hα n : ℝ) ^ 5) ≤
      ∏ r ∈ (Finset.univ : Finset (Fin (bestApproxDenom hα n))).erase r_star,
        (2 * |Real.sin (Real.pi * (x + (((a + (r : ℤ) : ℤ) : ℝ) * α)))|) := by
  let q := bestApproxDenom hα n
  set q1 := bestApproxDenom hα (n + 1)
  set p : ℤ := round ((q : ℝ) * α)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_lt_q1 : q < q1 := bestApproxDenom_strictMono hα n
  have hq1_sub_ge : (q : ℝ) ≤ (q1 : ℝ) - 1 := by
    have : q + 1 ≤ q1 := hq_lt_q1
    have : (q : ℝ) + 1 ≤ (q1 : ℝ) := by exact_mod_cast this
    linarith
  set δ : ℝ := α - (p : ℝ) / (q : ℝ)
  have hδ_abs : |δ| ≤ 1 / ((q : ℝ) * ((q1 : ℝ) - 1)) := by
    have hup := (distToInt_bestApprox_bounds hα n).2
    have hrew : |δ| = distToInt ((q : ℝ) * α) / (q : ℝ) := by
      dsimp only [δ, distToInt, p]
      rw [show α - (p : ℝ) / (q : ℝ) = ((q : ℝ) * α - (p : ℝ)) / (q : ℝ) by field_simp [hq_pos.ne'],
        abs_div, abs_of_pos hq_pos]
    rw [hrew, div_le_iff₀ hq_pos]
    have hsimpl : 1 / ((q : ℝ) * ((q1 : ℝ) - 1)) * (q : ℝ) = 1 / ((q1 : ℝ) - 1) := by
      field_simp [hq_pos.ne', (show (0 : ℝ) < (q1 : ℝ) - 1 by linarith).ne']
    linarith
  set x' : ℝ := x + (a : ℝ) * α + ((q : ℝ) / 2) * δ
  let y : Fin q → ℝ := fun r => x + (((a + (r : ℤ) : ℤ) : ℝ) * α)
  refine prod_two_sin_shifted_residues_ge_of_sep hq (bestApprox_coprime hα n) x'
    (1 / (2 * (q : ℝ))) (by positivity) le_rfl y ?_ r_star ?_
  · intro r
    have hrew : y r - (x' + (r : ℝ) * (p : ℝ) / (q : ℝ)) = ((r : ℝ) - (q : ℝ) / 2) * δ := by
      dsimp only [y, x', δ]; push_cast; ring
    have hr_abs : |(r : ℝ) - (q : ℝ) / 2| ≤ (q : ℝ) / 2 := by
      rw [abs_le]
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
      have hrq : (r : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr r.isLt.le
      constructor <;> linarith
    calc distToInt (y r - (x' + (r : ℝ) * (p : ℝ) / (q : ℝ)))
        ≤ |((r : ℝ) - (q : ℝ) / 2) * δ - ((0 : ℤ) : ℝ)| := by
          rw [hrew]; exact distToInt_le_abs_sub_int _ 0
      _ = |(r : ℝ) - (q : ℝ) / 2| * |δ| := by simp [abs_mul]
      _ ≤ ((q : ℝ) / 2) * (1 / ((q : ℝ) * ((q1 : ℝ) - 1))) :=
          mul_le_mul hr_abs hδ_abs (abs_nonneg _) (by positivity)
      _ = 1 / (2 * ((q1 : ℝ) - 1)) := by
          field_simp [hq_pos.ne', (show (0 : ℝ) < (q1 : ℝ) - 1 by linarith).ne']
      _ ≤ 1 / (2 * (q : ℝ)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  · intro r hr_ne
    set d : ℕ := ((r : ℤ) - (r_star : ℤ)).natAbs
    have hd1 : 1 ≤ d := Int.natAbs_pos.mpr (sub_ne_zero.mpr fun h => hr_ne (Fin.ext (by omega)))
    have hdq : d < q := by dsimp only [d]; omega
    have hdiff_eq : distToInt (y r - y r_star) = distToInt ((d : ℝ) * α) := by
      have h1 : y r - y r_star = (((r : ℤ) - (r_star : ℤ) : ℤ) : ℝ) * α := by
        dsimp only [y]; push_cast; ring
      rw [h1]
      rcases Int.natAbs_eq ((r : ℤ) - (r_star : ℤ)) with h | h
      · dsimp only [d]; conv_lhs => rw [h]; rw [Int.cast_natCast]
      · dsimp only [d]; conv_lhs =>
          rw [h]; rw [Int.cast_neg, Int.cast_natCast, neg_mul, distToInt_neg]
    have hprev : 1 / (2 * (q : ℝ)) ≤ distToInt ((d : ℝ) * α) := by
      have hn_eq : n - 1 + 1 = n := by omega
      have hmin := bestApprox_minimal hα (n - 1) hd1 (by rwa [hn_eq])
      have hlo := (distToInt_bestApprox_bounds hα (n - 1)).1
      rw [hn_eq] at hlo
      linarith
    have htri := distToInt_sub_le (y r) (y r_star)
    have hmin_r := hr_min r
    have hq4 : 1 / (2 * (q : ℝ)) = 2 * (1 / (4 * (q : ℝ))) := by field_simp [hq_pos.ne']; ring
    linarith

end ShiftedSineProductAndBorelCantelli

section BorelCantelliGoodPhase

/-- **Arithmetic Diophantine phase condition (`IsGoodPhase`):**
holds for Lebesgue-almost every `θ ∈ ℝ` and eliminates exponential small-denominator losses
in the sum-product `Π_+` across all three localization bands. -/
public def IsGoodPhase {α : ℝ} (hα : Irrational α) (θ : ℝ) : Prop :=
  (∃ C > 0, ∀ k : ℤ, C / ((1 + |(k : ℝ)|) ^ 2) ≤ distToInt (2 * θ + (k : ℝ) * α)) ∧
  (∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ r : ℤ, |r| ≤ 4 * (bestApproxDenom hα n : ℤ) →
    1 / (4 * (bestApproxDenom hα n : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2)) ≤
      distToInt (2 * θ + (r : ℝ) * α))

private theorem volume_distToInt_affine_lt_le (m : ℤ) {a : ℕ} (ha : 1 ≤ a) (b δ : ℝ)
    (hδ0 : 0 ≤ δ) :
    volume {θ : ℝ | θ ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) ∧ distToInt ((a : ℝ) * θ + b) < δ} ≤
      ENNReal.ofReal (10 * δ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  set K₀ : ℤ := ⌊(a : ℝ) * (m : ℝ) + b⌋ - 1
  set K₁ : ℤ := ⌈(a : ℝ) * ((m : ℝ) + 1) + b⌉ + 1
  have hcover :
      {θ : ℝ | θ ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) ∧ distToInt ((a : ℝ) * θ + b) < δ} ⊆
      ⋃ k ∈ Finset.Icc K₀ K₁,
        Set.Ioo (((k : ℝ) - b - δ) / (a : ℝ)) (((k : ℝ) - b + δ) / (a : ℝ)) := by
    intro θ ⟨hθ_Icc, hlt⟩
    set k : ℤ := round ((a : ℝ) * θ + b)
    have hk_bd : |(a : ℝ) * θ + b - (k : ℝ)| < δ := hlt
    have hround_lo : K₀ ≤ k := by
      have h1 : (a : ℝ) * (m : ℝ) + b ≤ (a : ℝ) * θ + b := by nlinarith [hθ_Icc.1]
      have h2 : (a : ℝ) * θ + b - 1 / 2 ≤ (k : ℝ) := by
        linarith [(abs_le.mp (abs_sub_round ((a : ℝ) * θ + b))).2]
      have h3 : (⌊(a : ℝ) * (m : ℝ) + b⌋ : ℝ) ≤ (a : ℝ) * (m : ℝ) + b := Int.floor_le _
      have h4 : (K₀ : ℝ) < (k : ℝ) := by dsimp only [K₀]; push_cast; linarith
      exact_mod_cast h4.le
    have hk_hi : k ≤ K₁ := by
      have h1 : (a : ℝ) * θ + b ≤ (a : ℝ) * ((m : ℝ) + 1) + b := by nlinarith [hθ_Icc.2]
      have h2 : (k : ℝ) ≤ (a : ℝ) * θ + b + 1 / 2 := by
        linarith [(abs_le.mp (abs_sub_round ((a : ℝ) * θ + b))).1]
      have h3 : (a : ℝ) * ((m : ℝ) + 1) + b ≤ (⌈(a : ℝ) * ((m : ℝ) + 1) + b⌉ : ℝ) := Int.le_ceil _
      have h4 : (k : ℝ) < (K₁ : ℝ) := by dsimp only [K₁]; push_cast; linarith
      exact_mod_cast h4.le
    refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr ⟨hround_lo, hk_hi⟩, ?_⟩
    rw [abs_lt] at hk_bd
    exact ⟨(div_lt_iff₀ ha_pos).mpr (by linarith), (lt_div_iff₀ ha_pos).mpr (by linarith)⟩
  have hcard_le : ((Finset.Icc K₀ K₁).card : ℝ) ≤ 5 * (a : ℝ) := by
    have hgap : (K₁ : ℝ) - (K₀ : ℝ) < (a : ℝ) + 4 := by
      have h1 : (a : ℝ) * (m : ℝ) + b - 1 < (⌊(a : ℝ) * (m : ℝ) + b⌋ : ℝ) := Int.sub_one_lt_floor _
      have h2 : (⌈(a : ℝ) * ((m : ℝ) + 1) + b⌉ : ℝ) < (a : ℝ) * ((m : ℝ) + 1) + b + 1 :=
        Int.ceil_lt_add_one _
      dsimp only [K₀, K₁]; push_cast; linarith
    have hgapZ : K₁ - K₀ ≤ (a : ℤ) + 3 := by
      have : ((K₁ - K₀ : ℤ) : ℝ) < (((a : ℤ) + 4 : ℤ) : ℝ) := by push_cast; linarith
      have : K₁ - K₀ < (a : ℤ) + 4 := by exact_mod_cast this
      omega
    have hcardZ : ((Finset.Icc K₀ K₁).card : ℤ) ≤ (a : ℤ) + 4 := by
      rw [Int.card_Icc]; omega
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.mpr ha
    have hcardR : ((Finset.Icc K₀ K₁).card : ℝ) ≤ (a : ℝ) + 4 := by exact_mod_cast hcardZ
    linarith
  calc volume {θ : ℝ | θ ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) ∧ distToInt ((a : ℝ) * θ + b) < δ}
      ≤ volume (⋃ k ∈ Finset.Icc K₀ K₁,
          Set.Ioo (((k : ℝ) - b - δ) / (a : ℝ)) (((k : ℝ) - b + δ) / (a : ℝ))) :=
        measure_mono hcover
    _ ≤ ∑ k ∈ Finset.Icc K₀ K₁,
          volume (Set.Ioo (((k : ℝ) - b - δ) / (a : ℝ)) (((k : ℝ) - b + δ) / (a : ℝ))) :=
        measure_biUnion_finset_le _ _
    _ = ∑ _k ∈ Finset.Icc K₀ K₁, ENNReal.ofReal (2 * δ / (a : ℝ)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Real.volume_Ioo]; congr 1; field_simp [ha_pos.ne']; ring
    _ = ((Finset.Icc K₀ K₁).card : ENNReal) * ENNReal.ofReal (2 * δ / (a : ℝ)) := by simp
    _ = ENNReal.ofReal (((Finset.Icc K₀ K₁).card : ℝ) * (2 * δ / (a : ℝ))) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (10 * δ) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hmul :=
          mul_le_mul_of_nonneg_right hcard_le (div_nonneg (by linarith : 0 ≤ 2 * δ) ha_pos.le)
        have hsimpl : (5 * (a : ℝ)) * (2 * δ / (a : ℝ)) = 10 * δ := by field_simp [ha_pos.ne']; ring
        linarith

/-- **Full-measure arithmetic phase theorem (Borel–Cantelli):**
for every irrational `α`, Lebesgue-almost every `θ ∈ ℝ` satisfies `IsGoodPhase hα θ`. -/
public theorem ae_isGoodPhase {α : ℝ} (hα : Irrational α) :
    ∀ᵐ θ : ℝ ∂volume, IsGoodPhase hα θ := by
  -- Suffices to show the complement has measure `0` on each unit interval `[m, m + 1]` (`m : ℤ`).
  have hunit : ∀ m : ℤ,
      ∀ᵐ θ ∂(volume.restrict (Set.Icc (m : ℝ) ((m : ℝ) + 1))), IsGoodPhase hα θ := by
    intro m
    set I : Set ℝ := Set.Icc (m : ℝ) ((m : ℝ) + 1)
    -- Part 2: `distToInt (2 * θ + r * α) ≥ 1 / (4 * q_n * (n + 1)^2)` for all `|r| ≤ 4 q_n`
    -- eventually in `n`.
    have hpart2 : ∀ᵐ θ ∂(volume.restrict I), ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∀ r : ℤ, |r| ≤ 4 * (bestApproxDenom hα n : ℤ) →
          1 / (4 * (bestApproxDenom hα n : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2)) ≤
            distToInt (2 * θ + (r : ℝ) * α) := by
      let B : ℕ → Set ℝ := fun n =>
        ⋃ r ∈ Finset.Icc (-4 * (bestApproxDenom hα n : ℤ)) (4 * (bestApproxDenom hα n : ℤ)),
          {θ : ℝ | θ ∈ I ∧ distToInt (2 * θ + (r : ℝ) * α) <
            1 / (4 * (bestApproxDenom hα n : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2))}
      have hsum_ne_top : (∑' n : ℕ, volume (B n)) ≠ ⊤ := by
        have hle : ∀ n : ℕ, volume (B n) ≤ ENNReal.ofReal (25 / (((n + 1 : ℕ) : ℝ) ^ 2)) := by
          intro n
          set q := bestApproxDenom hα n
          have hq1 : 1 ≤ q := bestApproxDenom_pos hα n
          have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
          set δn : ℝ := 1 / (4 * (q : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2))
          have hcard : ((Finset.Icc (-4 * (q : ℤ)) (4 * (q : ℤ))).card : ℝ) ≤ 9 * (q : ℝ) := by
            have hz : ((Finset.Icc (-4 * (q : ℤ)) (4 * (q : ℤ))).card : ℤ) = 8 * (q : ℤ) + 1 := by
              rw [Int.card_Icc]; omega
            have hr : ((Finset.Icc (-4 * (q : ℤ)) (4 * (q : ℤ))).card : ℝ) = 8 * (q : ℝ) + 1 := by
              exact_mod_cast hz
            have hq1R : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq1
            linarith
          calc volume (B n)
              ≤ ∑ r ∈ Finset.Icc (-4 * (q : ℤ)) (4 * (q : ℤ)),
                  volume {θ : ℝ | θ ∈ I ∧ distToInt (2 * θ + (r : ℝ) * α) < δn} :=
                measure_biUnion_finset_le _ _
            _ ≤ ∑ _r ∈ Finset.Icc (-4 * (q : ℤ)) (4 * (q : ℤ)), ENNReal.ofReal (10 * δn) := by
                refine Finset.sum_le_sum fun r _ => ?_
                simpa only [Nat.cast_ofNat] using
                  volume_distToInt_affine_lt_le m (a :=
                    2) (by omega) ((r : ℝ) * α) δn (by positivity)
            _ = ((Finset.Icc (-4 * (q : ℤ)) (4 * (q : ℤ))).card : ENNReal) *
                  ENNReal.ofReal (10 * δn) := by simp
            _ = ENNReal.ofReal (((Finset.Icc (-4 * (q : ℤ)) (4 * (q : ℤ))).card : ℝ) * (10 * δn)) :=
                by
                rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
            _ ≤ ENNReal.ofReal (25 / (((n + 1 : ℕ) : ℝ) ^ 2)) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have hmul := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 10 * δn)
                have hsimpl : (9 * (q : ℝ)) * (10 * δn) =
                    (90 / 4 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2) := by
                  dsimp only [δn]; field_simp [hq_pos.ne']; ring
                have hle25 : (90 / 4 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2) ≤
                    25 / (((n + 1 : ℕ) : ℝ) ^ 2) := by
                  apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
                linarith
        have hsumm : Summable fun n : ℕ => (25 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2) := by
          have h1 := (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective
            Nat.succ_injective
          refine (h1.mul_left 25).congr fun n => ?_
          simp only [Function.comp_def, Nat.succ_eq_add_one]; ring
        refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hle) ?_)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsumm]
        exact ENNReal.ofReal_lt_top
      have hbc := MeasureTheory.measure_limsup_atTop_eq_zero hsum_ne_top
      have hae : ∀ᵐ θ ∂volume, ∀ᶠ n in atTop, θ ∉ B n := by
        have h0 : volume (Filter.limsup B atTop) = 0 := hbc
        rw [MeasureTheory.ae_iff]
        refine measure_mono_null (fun θ hθ => ?_) h0
        simp only [Set.mem_ofPred_eq, Filter.eventually_atTop, not_exists, not_forall,
          not_not] at hθ
        rw [Filter.limsup_eq_iInf_iSup_of_nat]
        simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion]
        intro N; obtain ⟨n, hn, hmem⟩ := hθ N; exact ⟨n, hn, hmem⟩
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Icc] with θ hθ hI
      rw [Filter.eventually_atTop] at hθ
      obtain ⟨N₀, hN₀⟩ := hθ
      refine ⟨N₀, fun n hn r hr => ?_⟩
      by_contra hlt; push Not at hlt
      refine hN₀ n hn ?_
      exact Set.mem_iUnion₂.mpr ⟨r, Finset.mem_Icc.mpr (abs_le.mp hr), ⟨hI, hlt⟩⟩
    -- Part 2: `distToInt (2 * θ + k * α) ≥ 1 / (1 + |k|)^2` for all sufficiently large `|k|`,
    -- and `distToInt (2 * θ + k * α) > 0` for all `k : ℤ`.
    have hpart1_tail : ∀ᵐ θ ∂(volume.restrict I), ∃ K₀ : ℕ, ∀ k : ℤ, K₀ ≤ k.natAbs →
        1 / ((1 + |(k : ℝ)|) ^ 2) ≤ distToInt (2 * θ + (k : ℝ) * α) := by
      have hbc_side : ∀ (s : ℕ → ℤ),
          ∀ᵐ θ ∂(volume.restrict I), ∃ K₀ : ℕ, ∀ n : ℕ, K₀ ≤ n →
            1 / ((1 + (n : ℝ)) ^ 2) ≤ distToInt (2 * θ + (s n : ℝ) * α) := by
        intro s
        let Bs : ℕ → Set ℝ := fun n =>
          {θ : ℝ | θ ∈ I ∧ distToInt (2 * θ + (s n : ℝ) * α) < 1 / ((1 + (n : ℝ)) ^ 2)}
        have hsum_ne_top : (∑' n : ℕ, volume (Bs n)) ≠ ⊤ := by
          have hle : ∀ n : ℕ, volume (Bs n) ≤ ENNReal.ofReal (10 / (((n + 1 : ℕ) : ℝ) ^ 2)) := by
            intro n
            have h1 := volume_distToInt_affine_lt_le m (a := 2) (by omega) ((s n : ℝ) * α)
              (1 / ((1 + (n : ℝ)) ^ 2)) (by positivity)
            have heq : 10 * (1 / ((1 + (n : ℝ)) ^ 2)) = 10 / (((n + 1 : ℕ) : ℝ) ^ 2) := by
              push_cast; ring
            simpa only [Bs, Nat.cast_ofNat, heq] using h1
          have hsumm : Summable fun n : ℕ => (10 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2) := by
            have h1 := (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective
              Nat.succ_injective
            refine (h1.mul_left 10).congr fun n => ?_
            simp only [Function.comp_def, Nat.succ_eq_add_one]; ring
          refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hle) ?_)
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsumm]
          exact ENNReal.ofReal_lt_top
        have h0 := MeasureTheory.measure_limsup_atTop_eq_zero hsum_ne_top
        have hae : ∀ᵐ θ ∂volume, ∀ᶠ n in atTop, θ ∉ Bs n := by
          rw [MeasureTheory.ae_iff]
          refine measure_mono_null (fun θ hθ => ?_) h0
          simp only [Set.mem_ofPred_eq, Filter.eventually_atTop, not_exists, not_forall,
            not_not] at hθ
          rw [Filter.limsup_eq_iInf_iSup_of_nat]
          simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion]
          intro N; obtain ⟨n, hn, hmem⟩ := hθ N; exact ⟨n, hn, hmem⟩
        filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Icc] with θ hθ hI
        rw [Filter.eventually_atTop] at hθ
        obtain ⟨K₀, hK₀⟩ := hθ
        refine ⟨K₀, fun n hn => ?_⟩
        by_contra hlt; push Not at hlt
        exact hK₀ n hn ⟨hI, hlt⟩
      filter_upwards [hbc_side (fun n => (n : ℤ)), hbc_side (fun n => -(n : ℤ))] with θ h1 h2
      obtain ⟨K₁, hK₁⟩ := h1
      obtain ⟨K₂, hK₂⟩ := h2
      refine ⟨max K₁ K₂, fun k hk => ?_⟩
      rcases Int.natAbs_eq k with h | h
      · have hcast : |(k : ℝ)| = (k.natAbs : ℝ) := by rw [h]; simp
        rw [hcast]
        conv_rhs => rw [h]
        exact hK₁ k.natAbs ((le_max_left K₁ K₂).trans hk)
      · have hcast : |(k : ℝ)| = (k.natAbs : ℝ) := by rw [h]; simp
        rw [hcast]
        conv_rhs => rw [h]
        exact hK₂ k.natAbs ((le_max_right K₁ K₂).trans hk)
    have hpart1_nz : ∀ᵐ θ ∂(volume.restrict I), ∀ k : ℤ, 0 < distToInt (2 * θ + (k : ℝ) * α) := by
      have hcount : ∀ k : ℤ, volume {θ : ℝ | distToInt (2 * θ + (k : ℝ) * α) = 0} = 0 := by
        intro k
        have hsub : {θ : ℝ | distToInt (2 * θ + (k : ℝ) * α) = 0} ⊆
            ⋃ j : ℤ, {(((j : ℝ) - (k : ℝ) * α) / 2)} := by
          intro θ hθ
          obtain ⟨j, hj⟩ := (distToInt_eq_zero_iff _).mp hθ
          exact Set.mem_iUnion.mpr ⟨j, by simp only [Set.mem_singleton_iff]; linarith⟩
        refine measure_mono_null hsub (measure_iUnion_null fun j => ?_)
        simp
      have hall : ∀ᵐ θ ∂volume, ∀ k : ℤ, distToInt (2 * θ + (k : ℝ) * α) ≠ 0 := by
        rw [MeasureTheory.ae_all_iff]
        intro k
        rw [MeasureTheory.ae_iff]
        simpa only [not_not] using hcount k
      filter_upwards [ae_restrict_of_ae hall] with θ hθ k
      exact lt_of_le_of_ne (distToInt_nonneg _) (hθ k).symm
    filter_upwards [hpart1_tail, hpart1_nz, hpart2] with θ htail hnz hp2
    refine ⟨?_, hp2⟩
    obtain ⟨K₀, hK₀⟩ := htail
    -- Minimum over finite set `|k| < K₀`, intersected with `1`.
    let finSet : Finset ℤ := Finset.Icc (-(K₀ : ℤ)) (K₀ : ℤ)
    have hfin_ne : finSet.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hfin_pos : ∀ k ∈ finSet, 0 < distToInt (2 * θ + (k : ℝ) * α) * ((1 + |(k : ℝ)|) ^ 2) :=
      fun k _ => mul_pos (hnz k) (by positivity)
    set C : ℝ := min 1 (finSet.inf' hfin_ne
      (fun k => distToInt (2 * θ + (k : ℝ) * α) * ((1 + |(k : ℝ)|) ^ 2)))
    have hC_pos : 0 < C := by
      refine lt_min zero_lt_one ?_
      rw [Finset.lt_inf'_iff]
      exact hfin_pos
    refine ⟨C, hC_pos, fun k => ?_⟩
    by_cases hk : K₀ ≤ k.natAbs
    · exact (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hK₀ k hk)
    · have hk_mem : k ∈ finSet := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hle : C ≤ distToInt (2 * θ + (k : ℝ) * α) * ((1 + |(k : ℝ)|) ^ 2) :=
        (min_le_right _ _).trans (Finset.inf'_le _ hk_mem)
      exact (div_le_iff₀ (by positivity)).mpr hle
  -- Glue over all `m : ℤ`.
  have hcompl : volume {θ : ℝ | ¬ IsGoodPhase hα θ} = 0 := by
    have hcov : {θ : ℝ | ¬ IsGoodPhase hα θ} ⊆
        ⋃ m : ℤ, ({θ : ℝ | ¬ IsGoodPhase hα θ} ∩ Set.Icc (m : ℝ) ((m : ℝ) + 1)) := by
      intro θ hθ
      refine Set.mem_iUnion.mpr ⟨⌊θ⌋, hθ, Int.floor_le θ, (Int.lt_floor_add_one θ).le⟩
    refine measure_mono_null hcov (measure_iUnion_null fun m => ?_)
    have hm := hunit m
    rw [MeasureTheory.ae_iff, MeasureTheory.Measure.restrict_apply' measurableSet_Icc] at hm
    exact hm
  rw [MeasureTheory.ae_iff]
  exact hcompl

end BorelCantelliGoodPhase

section LocalizationHelpers

/-- **Uniform Dirichlet determinant upper bound (`|P_k(x, E)| ≤ C * exp ((L + ε) * k)`):**
immediate consequence of `exists_lyapunov_uniform_upper_bound` and compactness on `[0, 1]`. -/
public theorem exists_uniform_dirichletDet_upper_bound {α : ℝ} (hα : Irrational α)
    (coupling θ E : ℝ) (hc1 : 1 ≤ |coupling|)
    (hE : (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM α coupling θ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (1 : ℝ), ∀ (k : ℕ) (x : ℝ),
      |dirichletDet α coupling x E k| ≤ C * Real.exp ((Real.log |coupling| + ε) * (k : ℝ)) := by
  have hL : lyapunovExponent α coupling E = Real.log |coupling| := by
    rw [lyapunovExponent_eq_max_log_of_mem_spectrum hα coupling θ E hE,
      max_eq_right (Real.log_nonneg hc1)]
  obtain ⟨N₀, hN₀⟩ := exists_lyapunov_uniform_upper_bound hα coupling (isCompact_singleton (x :=
    E)) hε
  -- Bound the finitely many indices `k < max 1 N₀` uniformly in `x ∈ ℝ` via 1-periodicity.
  set M₀ : ℕ := max 1 N₀
  have hfin_bd : ∀ k : ℕ, ∃ B_k ≥ (1 : ℝ), ∀ x : ℝ, |dirichletDet α coupling x E k| ≤ B_k := by
    intro k
    have hcont : Continuous fun x : ℝ => |dirichletDet α coupling x E k| :=
      continuous_abs.comp (continuous_almostMathieuCocycle_apply α coupling E k 0 0)
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max 1 B, le_max_left _ _, fun x => ?_⟩
    have hper : dirichletDet α coupling x E k = dirichletDet α coupling (Int.fract x) E k := by
      have hadd : ∀ m : ℤ, ∀ t : ℝ,
          dirichletDet α coupling (t + (m : ℝ)) E k = dirichletDet α coupling t E k := by
        intro m
        induction m using Int.induction_on with
        | zero => intro t; simp
        | succ n ih =>
          intro t
          rw [show t + ((n + 1 : ℤ) : ℝ) = (t + (n : ℝ)) + 1 by push_cast; ring]
          simp only [dirichletDet]
          rw [almostMathieuCocycle_add_one]
          exact ih t
        | pred n ih =>
          intro t
          have h1 := ih (t - 1)
          have h2 : t + ((-↑n - 1 : ℤ) : ℝ) = (t - 1) + (((-↑n : ℤ) : ℝ)) := by push_cast; ring
          rw [h2, h1]
          have h3 : (t - 1) + 1 = t := by ring
          conv_rhs => rw [← h3]
          simp only [dirichletDet]
          rw [almostMathieuCocycle_add_one]
      have hx : x = Int.fract x + (⌊x⌋ : ℝ) := (Int.fract_add_floor x).symm
      conv_lhs => rw [hx]
      exact hadd ⌊x⌋ (Int.fract x)
    rw [hper]
    have hmem : Int.fract x ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    have hb := hB (Int.fract x) hmem
    rw [Real.norm_eq_abs, abs_abs] at hb
    exact hb.trans (le_max_right _ _)
  choose B hB1 hB using hfin_bd
  set C : ℝ := max 1 ((Finset.range M₀).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ B)
  have hC1 : 1 ≤ C := le_max_left _ _
  refine ⟨C, hC1, fun k x => ?_⟩
  by_cases hk : M₀ ≤ k
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN : N₀ ≤ k := (le_max_right 1 N₀).trans hk
    have hlog := hN₀ k hN E rfl x
    rw [hL, div_le_iff₀ hk_pos] at hlog
    have hnorm_pos : 0 < ‖almostMathieuCocycle α coupling x E k‖ :=
      lt_of_lt_of_le zero_lt_one (one_le_norm_almostMathieuCocycle α coupling x E k)
    have hnorm_le : ‖almostMathieuCocycle α coupling x E k‖ ≤
        Real.exp ((Real.log |coupling| + ε) * (k : ℝ)) := by
      rw [← Real.exp_log hnorm_pos]
      exact Real.exp_le_exp.mpr hlog
    calc |dirichletDet α coupling x E k|
        ≤ ‖almostMathieuCocycle α coupling x E k‖ :=
          abs_dirichletDet_le_norm_cocycle α coupling x E k
      _ ≤ Real.exp ((Real.log |coupling| + ε) * (k : ℝ)) := hnorm_le
      _ ≤ C * Real.exp ((Real.log |coupling| + ε) * (k : ℝ)) :=
          le_mul_of_one_le_left (Real.exp_pos _).le hC1
  · push Not at hk
    have hBk_le : B k ≤ C := (Finset.le_sup' B (Finset.mem_range.mpr hk)).trans (le_max_right _ _)
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp ((Real.log |coupling| + ε) * (k : ℝ)) :=
      Real.one_le_exp (mul_nonneg (add_nonneg (Real.log_nonneg hc1) hε.le) (Nat.cast_nonneg k))
    calc |dirichletDet α coupling x E k|
        ≤ B k := hB k x
      _ ≤ C := hBk_le
      _ ≤ C * Real.exp ((Real.log |coupling| + ε) * (k : ℝ)) :=
          le_mul_of_one_le_right (by linarith) hexp_ge1

/-- **Complete-residue block product lower bound for irrational `α`:**
for any `n` with `q := q_n ≥ 8`, any `q` integers `z : Fin q → ℤ` forming a complete residue
system mod `q` within `M` of a reference site `z₀` where `M ≤ (q_{n+1} - 1) / 4`, omitting the
minimizing index `r_*` gives `1 / (64 * q ^ 5) ≤ ∏_{r ≠ r_*} 2 * |sin (π * (x + z r * α))|`. -/
public theorem prod_two_sin_block_ge {α : ℝ} (hα : Irrational α) (n : ℕ)
    (hq : 8 ≤ bestApproxDenom hα n) (x : ℝ) (z₀ : ℤ) (z : Fin (bestApproxDenom hα n) → ℤ)
    (hres : Function.Injective (fun r => ((z r - z₀) % (bestApproxDenom hα n : ℤ)).toNat))
    (M : ℝ) (hM_bd : ∀ r, |(z r - z₀ : ℝ)| ≤ M)
    (hM_le : M ≤ ((bestApproxDenom hα (n + 1) : ℝ) - 1) / 4)
    (r_star : Fin (bestApproxDenom hα n))
    (hmin : ∀ r, distToInt (x + (z r_star : ℝ) * α) ≤ distToInt (x + (z r : ℝ) * α)) :
    1 / (64 * (bestApproxDenom hα n : ℝ) ^ 5) ≤
      ∏ r ∈ Finset.univ.erase r_star, (2 * |Real.sin (Real.pi * (x + (z r : ℝ) * α))|) := by
  let q : ℕ := bestApproxDenom hα n
  set q1 : ℕ := bestApproxDenom hα (n + 1)
  set p : ℤ := round ((q : ℝ) * α)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqZ_pos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr (by omega)
  have hq1_sub : (0 : ℝ) < (q1 : ℝ) - 1 := by
    have := bestApproxDenom_strictMono hα n
    have h9 : 9 ≤ q1 := by omega
    have : (9 : ℝ) ≤ (q1 : ℝ) := by exact_mod_cast h9
    linarith
  -- Reindex `z` by its residue `t ∈ Fin q` so `z (e t) - z₀ ≡ t (mod q)`.
  let remFin : Fin q → Fin q := fun r =>
    ⟨((z r - z₀) % (q : ℤ)).toNat, by
      have h1 := Int.emod_lt_of_pos (z r - z₀) hqZ_pos
      have h0 := Int.emod_nonneg (z r - z₀) hqZ_pos.ne'
      omega⟩
  have hrem_bij : Function.Bijective remFin := by
    refine (Fintype.bijective_iff_injective_and_card remFin).mpr ⟨?_, rfl⟩
    intro r₁ r₂ heq
    exact hres (congr_arg Fin.val heq)
  let e : Fin q ≃ Fin q := Equiv.ofBijective remFin hrem_bij
  let y : Fin q → ℝ := fun t => x + (z (e.symm t) : ℝ) * α
  set δ : ℝ := α - (p : ℝ) / (q : ℝ)
  have hδ_le : |δ| < 1 / ((q : ℝ) * ((q1 : ℝ) - 1)) := by
    have hup := (distToInt_bestApprox_bounds hα n).2
    have hrew : |δ| = distToInt ((q : ℝ) * α) / (q : ℝ) := by
      dsimp only [δ, distToInt, p]
      rw [show α - (p : ℝ) / (q : ℝ) = ((q : ℝ) * α - (p : ℝ)) / (q : ℝ) by field_simp [hq_pos.ne'],
        abs_div, abs_of_pos hq_pos]
    rw [hrew, div_lt_iff₀ hq_pos]
    have h1 : 1 / ((q : ℝ) * ((q1 : ℝ) - 1)) * (q : ℝ) = 1 / ((q1 : ℝ) - 1) := by
      field_simp [hq_pos.ne', hq1_sub.ne']
    linarith
  have hy_approx : ∀ t : Fin q,
      distToInt (y t - ((x + (z₀ : ℝ) * α) + (t : ℝ) * (p : ℝ) / (q : ℝ))) ≤
        1 / (4 * (q : ℝ)) := by
    intro t
    set r := e.symm t
    have ht_eq : ((z r - z₀) % (q : ℤ)).toNat = (t : ℕ) := by
      have h1 := e.apply_symm_apply t
      exact congr_arg Fin.val h1
    set K : ℤ := (z r - z₀) / (q : ℤ)
    have hdiv : z r - z₀ = (q : ℤ) * K + (t : ℤ) := by
      have hdm := Int.mul_ediv_add_emod (z r - z₀) (q : ℤ)
      have hmod : (z r - z₀) % (q : ℤ) = (t : ℤ) := by
        have hnn := Int.emod_nonneg (z r - z₀) hqZ_pos.ne'
        omega
      dsimp only [K]; linarith
    have hsub : y t - ((x + (z₀ : ℝ) * α) + (t : ℝ) * (p : ℝ) / (q : ℝ)) =
        (K * p : ℤ) + ((z r - z₀ : ℝ) * δ) := by
      dsimp only [y, δ]
      have hdivR : (z r : ℝ) - (z₀ : ℝ) = (q : ℝ) * (K : ℝ) + (t : ℝ) := by exact_mod_cast hdiv
      push_cast
      field_simp [hq_pos.ne']
      linear_combination (p : ℝ) * hdivR
    rw [hsub, add_comm, distToInt_add_int]
    calc distToInt ((z r - z₀ : ℝ) * δ)
        ≤ |(z r - z₀ : ℝ) * δ - ((0 : ℤ) : ℝ)| := distToInt_le_abs_sub_int _ 0
      _ = |(z r - z₀ : ℝ)| * |δ| := by simp [abs_mul]
      _ ≤ M * (1 / ((q : ℝ) * ((q1 : ℝ) - 1))) :=
          mul_le_mul (hM_bd r) hδ_le.le (abs_nonneg δ) (le_trans (abs_nonneg _) (hM_bd r))
      _ ≤ (((q1 : ℝ) - 1) / 4) * (1 / ((q : ℝ) * ((q1 : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_right hM_le (by positivity)
      _ = 1 / (4 * (q : ℝ)) := by field_simp [hq_pos.ne', hq1_sub.ne']
  have hmain := prod_two_sin_shifted_residues_ge hq (bestApprox_coprime hα n)
    (x + (z₀ : ℝ) * α) (1 / (4 * (q : ℝ))) (by positivity) le_rfl y hy_approx (e r_star)
    (fun t => by simpa only [y, Equiv.symm_apply_apply] using hmin (e.symm t))
  refine hmain.trans_eq ?_
  refine Finset.prod_bij (fun t _ => e.symm t) ?_ ?_ ?_ ?_
  · intro t ht
    refine Finset.mem_erase.mpr ⟨fun h =>
      (Finset.mem_erase.mp ht).1 (by rw [← h, e.apply_symm_apply]),
      Finset.mem_univ _⟩
  · intro t₁ _ t₂ _ h; exact e.symm.injective h
  · intro r hr
    refine ⟨e r, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hr).1 (e.injective h),
      Finset.mem_univ _⟩, e.symm_apply_apply r⟩
  · intro t _; rfl

/-- **Elementary Stirling-type product bound for distinct nonzero integers:**
if `d : Fin m → ℤ` is injective and never `0`, then
`((m : ℝ) / (2 * Real.exp 1)) ^ m ≤ ∏ i : Fin m, |(d i : ℝ)|`. -/
public theorem prod_abs_distinct_nonzero_int_ge {m : ℕ} (d : Fin m → ℤ)
    (hinj : Function.Injective d) (hnz : ∀ i, d i ≠ 0) :
    ((m : ℝ) / (2 * Real.exp 1)) ^ m ≤ ∏ i : Fin m, |(d i : ℝ)| := by
  have hfact_nat : ∀ (S : Finset ℕ), (∀ x ∈ S, 1 ≤ x) → S.card.factorial ≤ ∏ x ∈ S, x := by
    intro S
    induction hcard : S.card generalizing S with
    | zero => intro _; simp [Finset.card_eq_zero.mp hcard]
    | succ k ih =>
      intro hpos
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      set M := S.max' hne
      have hM_mem : M ∈ S := Finset.max'_mem S hne
      have hM_ge : k + 1 ≤ M := by
        have hsub : S ⊆ Finset.Icc 1 M := fun x hx =>
          Finset.mem_Icc.mpr ⟨hpos x hx, Finset.le_max' S x hx⟩
        have hle := Finset.card_le_card hsub
        rw [Nat.card_Icc, hcard] at hle
        omega
      have herase_card : (S.erase M).card = k := by
        rw [Finset.card_erase_of_mem hM_mem, hcard]; omega
      have ih_bd := ih (S.erase M) herase_card fun x hx => hpos x (Finset.mem_of_mem_erase hx)
      rw [← Finset.mul_prod_erase S (fun x => x) hM_mem, Nat.factorial_succ]
      exact Nat.mul_le_mul hM_ge ih_bd
  -- Split `Fin m` into positive and negative values of `d`.
  let Spos : Finset (Fin m) := Finset.univ.filter fun i => 0 < d i
  let Sneg : Finset (Fin m) := Finset.univ.filter fun i => d i < 0
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hunion : Spos ∪ Sneg = Finset.univ := by
    ext i; simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    have := hnz i; omega
  set a : ℕ := Spos.card
  set b : ℕ := Sneg.card
  have hab : a + b = m := by
    have := congr_arg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hpos_bd : (a.factorial : ℝ) ≤ ∏ i ∈ Spos, |(d i : ℝ)| := by
    have hinj_pos : Set.InjOn (fun i : Fin m => (d i).natAbs) Spos := by
      intro i hi j hj hEq
      dsimp only at hEq
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      exact hinj (by omega)
    have hcard_img : (Spos.image (fun i => (d i).natAbs)).card = a :=
      Finset.card_image_of_injOn hinj_pos
    have hnat := hfact_nat (Spos.image fun i => (d i).natAbs) (by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      have := (Finset.mem_filter.mp hi).2; omega)
    rw [hcard_img, Finset.prod_image hinj_pos] at hnat
    have hcast : (a.factorial : ℝ) ≤ ∏ i ∈ Spos, ((d i).natAbs : ℝ) := by exact_mod_cast hnat
    refine hcast.trans_eq (Finset.prod_congr rfl fun i _ => ?_)
    rw [← Int.cast_natCast (d i).natAbs, Int.natCast_natAbs, Int.cast_abs]
  have hneg_bd : (b.factorial : ℝ) ≤ ∏ i ∈ Sneg, |(d i : ℝ)| := by
    have hinj_neg : Set.InjOn (fun i : Fin m => (d i).natAbs) Sneg := by
      intro i hi j hj hEq
      dsimp only at hEq
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      exact hinj (by omega)
    have hcard_img : (Sneg.image (fun i => (d i).natAbs)).card = b :=
      Finset.card_image_of_injOn hinj_neg
    have hnat := hfact_nat (Sneg.image fun i => (d i).natAbs) (by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      have := (Finset.mem_filter.mp hi).2; omega)
    rw [hcard_img, Finset.prod_image hinj_neg] at hnat
    have hcast : (b.factorial : ℝ) ≤ ∏ i ∈ Sneg, ((d i).natAbs : ℝ) := by exact_mod_cast hnat
    refine hcast.trans_eq (Finset.prod_congr rfl fun i _ => ?_)
    rw [← Int.cast_natCast (d i).natAbs, Int.natCast_natAbs, Int.cast_abs]
  -- Combine via `m! = C(m, a) * a! * b! ≤ 2^m * a! * b!` and `(m / e)^m ≤ m!`.
  have hchoose : (m.factorial : ℝ) ≤ (2 : ℝ) ^ m * (a.factorial : ℝ) * (b.factorial : ℝ) := by
    have hnat : m.factorial = m.choose a * (a.factorial * b.factorial) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : a ≤ m)
      rw [show m - a = b by omega] at h1
      linarith [show m.choose a * a.factorial * b.factorial =
        m.choose a * (a.factorial * b.factorial) by ring]
    have hle2 : m.choose a ≤ 2 ^ m := by
      have hsum := Nat.sum_range_choose m
      have hmem : a ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
      calc m.choose a ≤ ∑ k ∈ Finset.range (m + 1), m.choose k :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
        _ = 2 ^ m := hsum
    have hnat_le : m.factorial ≤ 2 ^ m * a.factorial * b.factorial := by
      calc m.factorial = m.choose a * (a.factorial * b.factorial) := hnat
        _ ≤ 2 ^ m * (a.factorial * b.factorial) := Nat.mul_le_mul_right _ hle2
        _ = 2 ^ m * a.factorial * b.factorial := by ring
    exact_mod_cast hnat_le
  have hstirling : ((m : ℝ) / Real.exp 1) ^ m ≤ (m.factorial : ℝ) := by
    have hexp : ((m : ℝ) ^ m) / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) := by
      have h1 := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg (α := ℝ) m) (m + 1)
      have h2 : ((m : ℝ) ^ m) / (m.factorial : ℝ) ≤
          ∑ k ∈ Finset.range (m + 1), (m : ℝ) ^ k / (k.factorial : ℝ) :=
        Finset.single_le_sum (f := fun k : ℕ => (m : ℝ) ^ k / (k.factorial : ℝ))
          (fun k _ => by positivity) (Finset.mem_range.mpr (by omega))
      exact h2.trans h1
    have hexp_pow : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [hexp_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))] at hexp
    rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) m)]
    linarith
  have hprod_ge : (a.factorial : ℝ) * (b.factorial : ℝ) ≤ ∏ i : Fin m, |(d i : ℝ)| := by
    rw [← hunion, Finset.prod_union hdisj]
    exact mul_le_mul hpos_bd hneg_bd (by positivity) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
  calc ((m : ℝ) / (2 * Real.exp 1)) ^ m
      = ((m : ℝ) / Real.exp 1) ^ m / (2 : ℝ) ^ m := by
          rw [div_pow, div_pow, mul_pow, div_div, mul_comm ((Real.exp 1) ^ m)]
    _ ≤ (m.factorial : ℝ) / (2 : ℝ) ^ m := div_le_div_of_nonneg_right hstirling (by positivity)
    _ ≤ (a.factorial : ℝ) * (b.factorial : ℝ) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]; linarith
    _ ≤ ∏ i : Fin m, |(d i : ℝ)| := hprod_ge

/-- **Multi-step Poisson walk iteration:**
if every site `z ∈ [a, b]` satisfies `‖u z‖ ≤ ρ * max_{|w - z| ≤ R} ‖u w‖` (with `0 ≤ ρ ≤ 1`,
`R ≥ 1`), then starting at any `y ∈ [a, b]` with distance at least `t * R` from both boundaries
gives `‖u y‖ ≤ ρ ^ t * max_{w ∈ [a - R, b + R]} ‖u w‖`. -/
public theorem poisson_walk_iteration {u : ℤ → ℂ} {a b : ℤ} {R : ℕ} (hR : 1 ≤ R)
    {ρ B : ℝ} (hρ0 : 0 ≤ ρ) (_hB0 : 0 ≤ B)
    (hstep : ∀ z : ℤ, a ≤ z → z ≤ b →
      ∃ w : ℤ, |w - z| ≤ (R : ℤ) ∧ ‖u z‖ ≤ ρ * ‖u w‖)
    (hbd : ∀ w : ℤ, a - (R : ℤ) ≤ w → w ≤ b + (R : ℤ) → ‖u w‖ ≤ B) :
    ∀ (t : ℕ) (y : ℤ), a + (t : ℤ) * (R : ℤ) ≤ y → y ≤ b - (t : ℤ) * (R : ℤ) →
      ‖u y‖ ≤ ρ ^ t * B := by
  intro t
  induction t with
  | zero =>
    intro y hy1 hy2
    simp only [Nat.cast_zero, zero_mul, add_zero, sub_zero, pow_zero, one_mul] at hy1 hy2 ⊢
    exact hbd y (by omega) (by omega)
  | succ t ih =>
    intro y hy1 hy2
    have hya : a ≤ y := by nlinarith
    have hyb : y ≤ b := by nlinarith
    obtain ⟨w, hw_dist, hw_bd⟩ := hstep y hya hyb
    have hwa : a + (t : ℤ) * (R : ℤ) ≤ w := by
      have := (abs_le.mp hw_dist).1
      have : ((t + 1 : ℕ) : ℤ) * (R : ℤ) = (t : ℤ) * (R : ℤ) + (R : ℤ) := by push_cast; ring
      omega
    have hwb : w ≤ b - (t : ℤ) * (R : ℤ) := by
      have := (abs_le.mp hw_dist).2
      have : ((t + 1 : ℕ) : ℤ) * (R : ℤ) = (t : ℤ) * (R : ℤ) + (R : ℤ) := by push_cast; ring
      omega
    have ih_w := ih w hwa hwb
    rw [pow_succ']
    calc ‖u y‖ ≤ ρ * ‖u w‖ := hw_bd
      _ ≤ ρ * (ρ ^ t * B) := mul_le_mul_of_nonneg_left ih_w hρ0
      _ = ρ * ρ ^ t * B := by ring

end LocalizationHelpers

section ThreeBandLocalization

/-- Helper: exact `distToInt (a * q * α) = |a| * distToInt (q * α)` whenever
`|a| * distToInt (q * α) ≤ 1 / 2`. -/
private theorem distToInt_mul_bestApprox_eq {α : ℝ} (hα : Irrational α) (n : ℕ) (a : ℤ)
    (ha : |(a : ℝ)| * distToInt ((bestApproxDenom hα n : ℝ) * α) ≤ 1 / 2) :
    distToInt (((a * (bestApproxDenom hα n : ℤ) : ℤ) : ℝ) * α) =
      |(a : ℝ)| * distToInt ((bestApproxDenom hα n : ℝ) * α) := by
  set q := bestApproxDenom hα n
  set p := round ((q : ℝ) * α)
  set e := (q : ℝ) * α - (p : ℝ)
  have he : |e| = distToInt ((q : ℝ) * α) := rfl
  have hrew : ((a * (q : ℤ) : ℤ) : ℝ) * α = (a : ℝ) * e + ((a * p : ℤ) : ℝ) := by
    dsimp only [e]; push_cast; ring
  rw [hrew, distToInt_add_int]
  have hle : |(a : ℝ) * e| ≤ 1 / 2 := by rw [abs_mul, he]; exact ha
  rw [distToInt_eq_abs_of_abs_le_half hle, abs_mul, he]

/-- Helper: for any `q ≥ 8` and `s ≥ 1`, given `m` distinct blocks shifted by `b i * q` (`i : Fin
m`)
around `a₀`, if all pairwise shifts satisfy `|(b i - b j) * q| + q ≤ (q₁ - 1) / 4`, then the
product of `2 |sin(π (x + (a₀ + b i * q + r) * α))|` over all `(i, r)` except one omitted `(i₀, r₀)`
(or over all `(i, r)` when `x` is a sum phase) admits a clean Stirling lower bound. -/
private theorem multi_block_diff_prod_ge {α : ℝ} (hα : Irrational α) (n : ℕ)
    (hq : 8 ≤ bestApproxDenom hα n) {m : ℕ} (hm : 1 ≤ m) (b : Fin m → ℤ)
    (hb_inj : Function.Injective b) (i₀ : Fin m) (r₀ : Fin (bestApproxDenom hα n))
    (hspan : ∀ i j : Fin m,
      |((b i - b j : ℤ) : ℝ)| * (bestApproxDenom hα n : ℝ) + (bestApproxDenom hα n : ℝ) ≤
        ((bestApproxDenom hα (n + 1) : ℝ) - 1) / 4) :
    (1 / (64 * (bestApproxDenom hα n : ℝ) ^ 5)) ^ m *
      (((m - 1 : ℕ) : ℝ) / (Real.exp 1 * (bestApproxDenom hα (n + 1) : ℝ))) ^ (m - 1) ≤
      ∏ p ∈ (Finset.univ : Finset (Fin m × Fin (bestApproxDenom hα n))).erase (i₀, r₀),
        (2 * |Real.sin (Real.pi * ((((b i₀ - b p.1) * (bestApproxDenom hα n : ℤ) +
          ((r₀ : ℤ) - (p.2 : ℤ)) : ℤ) : ℝ) * α))|) := by
  let q := bestApproxDenom hα n
  set q1 := bestApproxDenom hα (n + 1)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq1_pos : (0 : ℝ) < (q1 : ℝ) :=
    Nat.cast_pos.mpr (by have := bestApproxDenom_strictMono hα n; omega)
  have hq1_sub_pos : (0 : ℝ) < (q1 : ℝ) - 1 := by
    have := bestApproxDenom_strictMono hα n
    have h9 : 9 ≤ q1 := by omega
    have : (9 : ℝ) ≤ (q1 : ℝ) := by exact_mod_cast h9
    linarith
  have hq_d_up := (distToInt_bestApprox_bounds hα n).2
  have hq_d_lo := (distToInt_bestApprox_bounds hα n).1
  -- Split product into block `i₀` (with `r₀` erased) and blocks `i ≠ i₀` (full blocks).
  have hsplit :
      (∏ p ∈ (Finset.univ : Finset (Fin m × Fin q)).erase (i₀, r₀),
        (2 * |Real.sin
          (Real.pi * ((((b i₀ - b p.1) * (q : ℤ) + ((r₀ : ℤ) - (p.2 : ℤ)) : ℤ) : ℝ) * α))|)) =
      (∏ r ∈ (Finset.univ : Finset (Fin q)).erase r₀,
        (2 * |Real.sin (Real.pi * ((((r₀ : ℤ) - (r : ℤ) : ℤ) : ℝ) * α))|)) *
      ∏ i ∈ (Finset.univ : Finset (Fin m)).erase i₀,
        ∏ r : Fin q,
          (2 * |Real.sin
            (Real.pi * ((((b i₀ - b i) * (q : ℤ) + ((r₀ : ℤ) - (r : ℤ)) : ℤ) : ℝ) * α))|) := by
    have huniv : (Finset.univ : Finset (Fin m × Fin q)).erase (i₀, r₀) =
        ((Finset.univ : Finset (Fin q)).erase r₀).image (fun r => (i₀, r)) ∪
          ((Finset.univ : Finset (Fin m)).erase i₀) ×ˢ (Finset.univ : Finset (Fin q)) := by
      ext ⟨i, r⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_image,
        Finset.mem_product, ne_eq, Prod.mk.injEq, not_and_or]
      constructor
      · rintro (hi | hr)
        · right; exact hi
        · by_cases hi' : i = i₀
          · left; exact ⟨r, hr, hi'.symm, rfl⟩
          · right; exact hi'
      · rintro (⟨r', hr', rfl, rfl⟩ | hi)
        · right; exact hr'
        · left; exact hi
    have hdisj : Disjoint (((Finset.univ : Finset (Fin q)).erase r₀).image (fun r => (i₀, r)))
        (((Finset.univ : Finset (Fin m)).erase i₀) ×ˢ (Finset.univ : Finset (Fin q))) := by
      rw [Finset.disjoint_left]
      rintro ⟨i, r⟩ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨r', _, heq⟩
      have hi1 : i = i₀ := (Prod.mk.inj heq).1.symm
      have hi2 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_product.mp h2).1).1
      exact hi2 hi1
    rw [huniv, Finset.prod_union hdisj, Finset.prod_image (fun a _ c _ h => (Prod.mk.inj h).2),
      Finset.prod_product]
    congr 1
    refine Finset.prod_congr rfl fun r _ => by simp
  rw [hsplit]
  -- Bound on block `i₀`: `r₀` achieves `distToInt = 0`, so `prod_two_sin_block_ge` applies
  -- directly!
  have hblk0 : 1 / (64 * (q : ℝ) ^ 5) ≤
      ∏ r ∈ (Finset.univ : Finset (Fin q)).erase r₀,
        (2 * |Real.sin (Real.pi * ((((r₀ : ℤ) - (r : ℤ) : ℤ) : ℝ) * α))|) := by
    have hres : Function.Injective (fun r : Fin q => (((r₀ : ℤ) - (r : ℤ) - 0) % (q : ℤ)).toNat) :=
      by
      have hqZ : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr (by omega)
      intro r₁ r₂ hEq
      dsimp only at hEq
      simp only [sub_zero] at hEq
      have hnn1 := Int.emod_nonneg ((r₀ : ℤ) - (r₁ : ℤ)) hqZ.ne'
      have hnn2 := Int.emod_nonneg ((r₀ : ℤ) - (r₂ : ℤ)) hqZ.ne'
      have hmod : ((r₀ : ℤ) - (r₁ : ℤ)) % (q : ℤ) = ((r₀ : ℤ) - (r₂ : ℤ)) % (q : ℤ) := by omega
      have hdvd : (q : ℤ) ∣ (r₂ : ℤ) - (r₁ : ℤ) := by
        refine ⟨((r₀ : ℤ) - (r₁ : ℤ)) / (q : ℤ) - ((r₀ : ℤ) - (r₂ : ℤ)) / (q : ℤ), ?_⟩
        have h1 := Int.mul_ediv_add_emod ((r₀ : ℤ) - (r₁ : ℤ)) (q : ℤ)
        have h2 := Int.mul_ediv_add_emod ((r₀ : ℤ) - (r₂ : ℤ)) (q : ℤ)
        rw [mul_sub]; linarith
      have hlt : |(r₂ : ℤ) - (r₁ : ℤ)| < (q : ℤ) := by rw [abs_lt]; constructor <;> omega
      have h0 : (r₂ : ℤ) - (r₁ : ℤ) = 0 := by
        by_contra hne
        rcases hdvd with ⟨k, hk⟩
        have hk_ne : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact hne hk
        have hk1 : 1 ≤ |k| := Int.one_le_abs hk_ne
        have habs : |(r₂ : ℤ) - (r₁ : ℤ)| = (q : ℤ) * |k| := by rw [hk, abs_mul, abs_of_pos hqZ]
        nlinarith
      exact Fin.ext (by omega)
    simpa only [zero_add] using prod_two_sin_block_ge hα n hq 0 0 (fun r => (r₀ : ℤ) - (r : ℤ))
      hres (q : ℝ) (fun r => by
        simp only [Int.cast_zero, sub_zero, Int.cast_sub, Int.cast_natCast]
        rw [abs_le]; constructor <;>
          linarith [Nat.cast_nonneg (α := ℝ) (r₀ : ℕ), Nat.cast_nonneg (α := ℝ) (r : ℕ),
            (Nat.cast_lt (α := ℝ)).mpr r₀.isLt, (Nat.cast_lt (α := ℝ)).mpr r.isLt])
      (by have := hspan i₀ i₀; simp at this; linarith) r₀
      (fun r => by simp [distToInt])
  -- Bound on each block `i ≠ i₀`: separate minimizer `r_*` and apply `prod_two_sin_block_ge` + `|b
  -- i₀ - b i| / (2 q1)`.
  have hblk_other : ∀ i ∈ (Finset.univ : Finset (Fin m)).erase i₀,
      (1 / (64 * (q : ℝ) ^ 5)) * (2 * |((b i₀ - b i : ℤ) : ℝ)| / (q1 : ℝ)) ≤
      ∏ r : Fin q,
        (2 * |Real.sin (Real.pi * ((((b i₀ - b i) * (q : ℤ) + ((r₀ : ℤ) - (r : ℤ)) : ℤ) : ℝ) * α))|)
          := by
    intro i hi
    have hi_ne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    have hbi_ne : b i₀ - b i ≠ 0 := sub_ne_zero.mpr fun h => hi_ne (hb_inj h.symm)
    -- Let `r_*` minimize `distToInt` on block `i`.
    obtain ⟨r_star, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin q))
      (fun r => distToInt ((((b i₀ - b i) * (q : ℤ) + ((r₀ : ℤ) - (r : ℤ)) : ℤ) : ℝ) * α))
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r_star), mul_comm]
    -- First show `r_star = r₀` (or directly `distToInt` at `r_star` is `≥ |b i₀ - b i| / (2 q1)`!).
    have hmin_ge : |((b i₀ - b i : ℤ) : ℝ)| / (2 * (q1 : ℝ)) ≤
        distToInt ((((b i₀ - b i) * (q : ℤ) + ((r₀ : ℤ) - (r_star : ℤ)) : ℤ) : ℝ) * α) := by
      have hba_le : |((b i₀ - b i : ℤ) : ℝ)| * distToInt ((q : ℝ) * α) ≤ 1 / 4 := by
        have hsp := hspan i₀ i
        have hbd1 : |((b i₀ - b i : ℤ) : ℝ)| ≤ ((q1 : ℝ) - 1) / (4 * (q : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        calc |((b i₀ - b i : ℤ) : ℝ)| * distToInt ((q : ℝ) * α)
            ≤ (((q1 : ℝ) - 1) / (4 * (q : ℝ))) * (1 / ((q1 : ℝ) - 1)) :=
              mul_le_mul hbd1 hq_d_up.le (distToInt_nonneg _) (by positivity)
          _ = 1 / (4 * (q : ℝ)) := by field_simp [hq_pos.ne', hq1_sub_pos.ne']
          _ ≤ 1 / 4 := by
            have hq8 : (8 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hr0_val : distToInt ((((b i₀ - b i) * (q : ℤ) + ((r₀ : ℤ) - (r₀ : ℤ)) : ℤ) : ℝ) * α) =
          |((b i₀ - b i : ℤ) : ℝ)| * distToInt ((q : ℝ) * α) := by
        simp only [sub_self, add_zero]
        exact distToInt_mul_bestApprox_eq hα n (b i₀ - b i) (by linarith)
      by_cases hreq : r_star = r₀
      · rw [hreq, hr0_val]
        calc |((b i₀ - b i : ℤ) : ℝ)| / (2 * (q1 : ℝ))
            = |((b i₀ - b i : ℤ) : ℝ)| * (1 / (2 * (q1 : ℝ))) := by ring
          _ ≤ |((b i₀ - b i : ℤ) : ℝ)| * distToInt ((q : ℝ) * α) :=
              mul_le_mul_of_nonneg_left hq_d_lo.le (abs_nonneg _)
      -- `r_star ≠ r₀`: then `1 ≤ |r₀ - r_star| < q`, so `distToInt ((r₀ - r_star) α) ≥ 1 / (2 q)`!
      · set d : ℕ := ((r₀ : ℤ) - (r_star : ℤ)).natAbs
        have hd1 : 1 ≤ d :=
          Int.natAbs_pos.mpr (sub_ne_zero.mpr fun h => hreq (Fin.ext (by omega)).symm)
        have hdq : d < q := by dsimp only [d]; omega
        -- Actually `distToInt (d α) ≥ distToInt (q_{n-1} α)` or even simpler:
        -- `distToInt (d α) ≥ 1 / (2 q)` because `d * p / q` has `distToInt ≥ 1 / q` and `d * |δ| ≤
        -- 1 / (4 q)`!
        set p := round ((q : ℝ) * α)
        have hd_grid : 1 / (q : ℝ) ≤ distToInt ((d : ℝ) * (p : ℝ) / (q : ℝ)) := by
          have hcop : Nat.Coprime p.natAbs q := bestApprox_coprime hα n
          have hdvd_not : ¬ ((q : ℤ) ∣ (d : ℤ) * p) := by
            intro hdvd
            have hcopZ : IsCoprime (q : ℤ) p :=
              Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop.symm)
            have := hcopZ.dvd_of_dvd_mul_right hdvd
            have := Int.le_of_dvd (Int.natCast_pos.mpr (by omega)) this
            omega
          dsimp only [distToInt]
          set k := round ((d : ℝ) * (p : ℝ) / (q : ℝ))
          have hne : (d : ℤ) * p - k * (q : ℤ) ≠ 0 := fun h0 => hdvd_not ⟨k, by linarith⟩
          have hge1 : (1 : ℝ) ≤ |(((d : ℤ) * p - k * (q : ℤ) : ℤ) : ℝ)| := by
            exact_mod_cast Int.one_le_abs hne
          rw [div_le_iff₀ hq_pos]
          have heq : |(d : ℝ) * (p : ℝ) / (q : ℝ) - (k : ℝ)| * (q : ℝ) =
              |(((d : ℤ) * p - k * (q : ℤ) : ℤ) : ℝ)| := by
            have hmul : |(d : ℝ) * (p : ℝ) / (q : ℝ) - (k : ℝ)| * (q : ℝ) =
                |((d : ℝ) * (p : ℝ) / (q : ℝ) - (k : ℝ)) * (q : ℝ)| := by
              rw [abs_mul, abs_of_pos hq_pos]
            rw [hmul]; congr 1; push_cast; field_simp [hq_pos.ne']
          rw [heq]; exact hge1
        have hd_err : distToInt ((d : ℝ) * α - (d : ℝ) * (p : ℝ) / (q : ℝ)) ≤ 1 / (4 * (q : ℝ)) :=
          by
          have h1 : (d : ℝ) * α - (d : ℝ) * (p : ℝ) / (q : ℝ) =
              ((d : ℝ) / (q : ℝ)) * ((q : ℝ) * α - (p : ℝ)) := by field_simp [hq_pos.ne']
          rw [h1]
          calc distToInt (((d : ℝ) / (q : ℝ)) * ((q : ℝ) * α - (p : ℝ)))
              ≤ |((d : ℝ) / (q : ℝ)) * ((q : ℝ) * α - (p : ℝ)) - ((0 : ℤ) : ℝ)| :=
                distToInt_le_abs_sub_int _ 0
            _ = ((d : ℝ) / (q : ℝ)) * distToInt ((q : ℝ) * α) := by
                simp only [Int.cast_zero, sub_zero, abs_mul,
                  abs_of_nonneg (by positivity : 0 ≤ (d : ℝ) / (q : ℝ))]
                rfl
            _ ≤ 1 * (1 / ((q1 : ℝ) - 1)) :=
                mul_le_mul ((div_le_one hq_pos).mpr (Nat.cast_le.mpr hdq.le)) hq_d_up.le
                  (distToInt_nonneg _) zero_le_one
            _ ≤ 1 / (4 * (q : ℝ)) := by
                have := hspan i₀ i
                have hbi1 : (1 : ℝ) ≤ |((b i₀ - b i : ℤ) : ℝ)| := by
                  exact_mod_cast Int.one_le_abs hbi_ne
                have hq1_ge : 4 * (q : ℝ) ≤ (q1 : ℝ) - 1 := by nlinarith
                rw [one_mul, div_le_div_iff₀ hq1_sub_pos (by positivity)]; linarith
        have hd_ge : 3 / (4 * (q : ℝ)) ≤ distToInt ((d : ℝ) * α) := by
          have htri := distToInt_add_le ((d : ℝ) * α) ((d : ℝ) * (p : ℝ) / (q : ℝ) - (d : ℝ) * α)
          have hsym : distToInt ((d : ℝ) * (p : ℝ) / (q : ℝ) - (d : ℝ) * α) =
              distToInt ((d : ℝ) * α - (d : ℝ) * (p : ℝ) / (q : ℝ)) := by
            rw [← distToInt_neg]; congr 1; ring
          rw [add_sub_cancel, hsym] at htri
          have : 1 / (q : ℝ) = 3 / (4 * (q : ℝ)) + 1 / (4 * (q : ℝ)) := by
            field_simp [hq_pos.ne']; ring
          linarith
        have hdiff_ge : 1 / (2 * (q : ℝ)) ≤
            distToInt ((((b i₀ - b i) * (q : ℤ) + ((r₀ : ℤ) - (r_star : ℤ)) : ℤ) : ℝ) * α) := by
          have hsign : distToInt ((((r₀ : ℤ) - (r_star : ℤ) : ℤ) : ℝ) * α) =
            distToInt ((d : ℝ) * α) := by
            rcases Int.natAbs_eq ((r₀ : ℤ) - (r_star : ℤ)) with h | h
            · conv_lhs => rw [h]
              simp [d]
            · conv_lhs => rw [h]
              rw [Int.cast_neg, neg_mul, distToInt_neg]; simp [d]
          have htri := distToInt_add_le
            ((((b i₀ - b i) * (q : ℤ) + ((r₀ : ℤ) - (r_star : ℤ)) : ℤ) : ℝ) * α)
            (-(((b i₀ - b i) * (q : ℤ) : ℤ) : ℝ) * α)
          have hrew : ((((b i₀ - b i) * (q : ℤ) + ((r₀ : ℤ) - (r_star : ℤ)) : ℤ) : ℝ) * α) +
              (-(((b i₀ - b i) * (q : ℤ) : ℤ) : ℝ) * α) =
              (((r₀ : ℤ) - (r_star : ℤ) : ℤ) : ℝ) * α := by push_cast; ring
          rw [hrew, hsign, neg_mul, distToInt_neg,
            distToInt_mul_bestApprox_eq hα n (b i₀ - b i) (by linarith)] at htri
          have hba_q : |((b i₀ - b i : ℤ) : ℝ)| * distToInt ((q : ℝ) * α) ≤ 1 / (4 * (q : ℝ)) := by
            have hsp := hspan i₀ i
            have hbd1 : |((b i₀ - b i : ℤ) : ℝ)| ≤ ((q1 : ℝ) - 1) / (4 * (q : ℝ)) := by
              rw [le_div_iff₀ (by positivity)]; linarith
            calc |((b i₀ - b i : ℤ) : ℝ)| * distToInt ((q : ℝ) * α)
                ≤ (((q1 : ℝ) - 1) / (4 * (q : ℝ))) * (1 / ((q1 : ℝ) - 1)) :=
                  mul_le_mul hbd1 hq_d_up.le (distToInt_nonneg _) (by positivity)
              _ = 1 / (4 * (q : ℝ)) := by field_simp [hq_pos.ne', hq1_sub_pos.ne']
          have : 3 / (4 * (q : ℝ)) - 1 / (4 * (q : ℝ)) = 1 / (2 * (q : ℝ)) := by
            field_simp [hq_pos.ne']; ring
          linarith
        have hbi_le_q : |((b i₀ - b i : ℤ) : ℝ)| / (2 * (q1 : ℝ)) ≤ 1 / (2 * (q : ℝ)) := by
          have hsp := hspan i₀ i
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        exact hbi_le_q.trans hdiff_ge
    have hsin_min : 2 * |((b i₀ - b i : ℤ) : ℝ)| / (q1 : ℝ) ≤
        2 * |Real.sin
          (Real.pi * ((((b i₀ - b i) * (q : ℤ) + ((r₀ : ℤ) - (r_star : ℤ)) : ℤ) : ℝ) * α))| := by
      have h4 := four_mul_distToInt_le_two_abs_sin
        ((((b i₀ - b i) * (q : ℤ) + ((r₀ : ℤ) - (r_star : ℤ)) : ℤ) : ℝ) * α)
      have hmul : 4 * (|((b i₀ - b i : ℤ) : ℝ)| / (2 * (q1 : ℝ))) = 2 *
        |((b i₀ - b i : ℤ) : ℝ)| / (q1 : ℝ) := by
        field_simp [hq1_pos.ne']; ring
      linarith
    -- And the remaining `q - 1` terms in block `i` satisfy `≥ 1 / (64 q^5)` by
    -- `prod_two_sin_block_ge`!
    have hrest : 1 / (64 * (q : ℝ) ^ 5) ≤
        ∏ r ∈ (Finset.univ : Finset (Fin q)).erase r_star,
          (2 * |Real.sin
            (Real.pi * ((((b i₀ - b i) * (q : ℤ) + ((r₀ : ℤ) - (r : ℤ)) : ℤ) : ℝ) * α))|) := by
      -- Same application of `prod_two_sin_block_ge` with `z₀ = 0`.
      simpa only [zero_add] using prod_two_sin_block_ge hα n hq 0 0
        (fun r => (b i₀ - b i) * (q : ℤ) + ((r₀ : ℤ) - (r : ℤ)))
        (by
          have hqZ : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr (by omega)
          intro r₁ r₂ hEq
          dsimp only at hEq
          simp only [sub_zero] at hEq
          have hnn1 := Int.emod_nonneg ((b i₀ - b i) * (q : ℤ) + ((r₀ : ℤ) - (r₁ : ℤ))) hqZ.ne'
          have hnn2 := Int.emod_nonneg ((b i₀ - b i) * (q : ℤ) + ((r₀ : ℤ) - (r₂ : ℤ))) hqZ.ne'
          dsimp only [q] at hnn1 hnn2
          have hmod : ((b i₀ - b i) * (q : ℤ) + ((r₀ : ℤ) - (r₁ : ℤ))) % (q : ℤ) =
              ((b i₀ - b i) * (q : ℤ) + ((r₀ : ℤ) - (r₂ : ℤ))) % (q : ℤ) := by
            dsimp only [q] at hEq ⊢; omega
          have hdvd : (q : ℤ) ∣ (r₂ : ℤ) - (r₁ : ℤ) := by
            refine ⟨((b i₀ - b i) * (q : ℤ) + ((r₀ : ℤ) - (r₁ : ℤ))) / (q : ℤ) -
              ((b i₀ - b i) * (q : ℤ) + ((r₀ : ℤ) - (r₂ : ℤ))) / (q : ℤ), ?_⟩
            have h1 := Int.mul_ediv_add_emod ((b i₀ - b i) * (q : ℤ) + ((r₀ : ℤ) - (r₁ : ℤ)))
              (q : ℤ)
            have h2 := Int.mul_ediv_add_emod ((b i₀ - b i) * (q : ℤ) + ((r₀ : ℤ) - (r₂ : ℤ)))
              (q : ℤ)
            rw [mul_sub]; linarith
          have hlt : |(r₂ : ℤ) - (r₁ : ℤ)| < (q : ℤ) := by rw [abs_lt]; constructor <;> omega
          have h0 : (r₂ : ℤ) - (r₁ : ℤ) = 0 := by
            by_contra hne
            rcases hdvd with ⟨k, hk⟩
            have hk_ne : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact hne hk
            have hk1 : 1 ≤ |k| := Int.one_le_abs hk_ne
            have habs : |(r₂ : ℤ) - (r₁ : ℤ)| = (q : ℤ) * |k| := by rw [hk, abs_mul, abs_of_pos hqZ]
            nlinarith
          exact Fin.ext (by omega))
        (((q1 : ℝ) - 1) / 4)
        (fun r => by
          simp only [Int.cast_zero, sub_zero]
          have h1 : |(((b i₀ - b i) * (q : ℤ) + ((r₀ : ℤ) - (r : ℤ)) : ℤ) : ℝ)| ≤
              |((b i₀ - b i : ℤ) : ℝ)| * (q : ℝ) + (q : ℝ) := by
            have hcast : (((b i₀ - b i) * (q : ℤ) + ((r₀ : ℤ) - (r : ℤ)) : ℤ) : ℝ) =
                ((b i₀ - b i : ℤ) : ℝ) * (q : ℝ) + ((r₀ : ℝ) - (r : ℝ)) := by push_cast; ring
            rw [hcast]
            calc |((b i₀ - b i : ℤ) : ℝ) * (q : ℝ) + ((r₀ : ℝ) - (r : ℝ))|
                ≤ |((b i₀ - b i : ℤ) : ℝ) * (q : ℝ)| + |(r₀ : ℝ) - (r : ℝ)| := abs_add_le _ _
              _ = |((b i₀ - b i : ℤ) : ℝ)| * (q : ℝ) + |(r₀ : ℝ) - (r : ℝ)| := by
                  rw [abs_mul, abs_of_pos hq_pos]
              _ ≤ |((b i₀ - b i : ℤ) : ℝ)| * (q : ℝ) + (q : ℝ) := by
                  have : |(r₀ : ℝ) - (r : ℝ)| ≤ (q : ℝ) := by
                    rw [abs_le]; constructor <;>
                      linarith [Nat.cast_nonneg (α := ℝ) (r₀ : ℕ), Nat.cast_nonneg (α := ℝ) (r : ℕ),
                        (Nat.cast_lt (α := ℝ)).mpr r₀.isLt, (Nat.cast_lt (α := ℝ)).mpr r.isLt]
                  linarith
          exact h1.trans (hspan i₀ i))
        le_rfl r_star (fun r => by simpa only [zero_add] using hmin r (Finset.mem_univ r))
    exact mul_le_mul hrest hsin_min (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
  -- Multiply across all `i ≠ i₀` and apply `prod_abs_distinct_nonzero_int_ge`!
  have hprod_other :
      (1 / (64 * (q : ℝ) ^ 5)) ^ (m - 1) *
        (((m - 1 : ℕ) : ℝ) / (Real.exp 1 * (q1 : ℝ))) ^ (m - 1) ≤
      ∏ i ∈ (Finset.univ : Finset (Fin m)).erase i₀,
        ∏ r : Fin q,
          (2 * |Real.sin
            (Real.pi * ((((b i₀ - b i) * (q : ℤ) + ((r₀ : ℤ) - (r : ℤ)) : ℤ) : ℝ) * α))|) := by
    have h1 := Finset.prod_le_prod₀ (fun i _ => by positivity) hblk_other
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin] at h1
    refine le_trans ?_ h1
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    -- `∏_{i ≠ i₀} (2 * |b i₀ - b i| / q1) ≥ ((m - 1) / (e * q1)) ^ (m - 1)`.
    set eIdx : Fin (m - 1) ≃ {i : Fin m // i ≠ i₀} :=
      Fintype.equivOfCardEq (by
        rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
          Fintype.card_fin])
    have hst := prod_abs_distinct_nonzero_int_ge (m := m - 1)
      (fun j => b i₀ - b (eIdx j).1)
      (fun j₁ j₂ hEq => eIdx.injective (Subtype.ext (hb_inj (by linarith))))
      (fun j h0 => (eIdx j).2 (hb_inj (sub_eq_zero.mp h0).symm))
    have hrew : (∏ i ∈ (Finset.univ : Finset (Fin m)).erase i₀,
          (2 * |((b i₀ - b i : ℤ) : ℝ)| / (q1 : ℝ))) =
        (2 / (q1 : ℝ)) ^ (m - 1) * ∏ j : Fin (m - 1), |((b i₀ - b (eIdx j).1 : ℤ) : ℝ)| := by
      have hfac : ∀ i ∈ (Finset.univ : Finset (Fin m)).erase i₀,
          2 * |((b i₀ - b i : ℤ) : ℝ)| / (q1 : ℝ) = (2 / (q1 : ℝ)) * |((b i₀ - b i : ℤ) : ℝ)| :=
        fun _ _ => by ring
      rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      congr 1
      refine Finset.prod_bij (fun i hi => eIdx.symm ⟨i, (Finset.mem_erase.mp hi).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ hEq => by
          have := eIdx.symm.injective hEq; exact congr_arg Subtype.val this)
        (fun j _ => ⟨(eIdx j).1, Finset.mem_erase.mpr ⟨(eIdx j).2, Finset.mem_univ _⟩, by simp⟩)
        (fun i hi => by simp)
    rw [hrew]
    calc (((m - 1 : ℕ) : ℝ) / (Real.exp 1 * (q1 : ℝ))) ^ (m - 1)
        = (2 / (q1 : ℝ)) ^ (m - 1) * (((m - 1 : ℕ) : ℝ) / (2 * Real.exp 1)) ^ (m - 1) := by
          rw [← mul_pow]; congr 1; field_simp [hq1_pos.ne', (Real.exp_pos 1).ne']
      _ ≤ (2 / (q1 : ℝ)) ^ (m - 1) * ∏ j : Fin (m - 1), |((b i₀ - b (eIdx j).1 : ℤ) : ℝ)| :=
          mul_le_mul_of_nonneg_left hst (by positivity)
  have hpow_m : (1 / (64 * (q : ℝ) ^ 5)) ^ m =
      (1 / (64 * (q : ℝ) ^ 5)) * (1 / (64 * (q : ℝ) ^ 5)) ^ (m - 1) := by
    cases m with
    | zero => omega
    | succ m' => simp [pow_succ']
  rw [hpow_m, mul_assoc]
  exact mul_le_mul hblk0 hprod_other (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)

/-- Sister lemma to `multi_block_diff_prod_ge` for the sum-product `Π_+`:
given `m ≥ 1` distinct blocks shifted by `b i * q` around a phase `x₀`, omitting one index
`(i₀, r₀)` from the product and knowing a lower bound `δ_min > 0` on the single globally closest
`distToInt (x₀ + (b i * q + r) * α)`, we get a clean Stirling lower bound on `Π_+`. -/
private theorem multi_block_sum_prod_ge {α : ℝ} (hα : Irrational α) (n : ℕ)
    (hq : 8 ≤ bestApproxDenom hα n) {m : ℕ} (hm : 1 ≤ m) (b : Fin m → ℤ)
    (hb_inj : Function.Injective b) (x₀ : ℝ) (i₀ : Fin m) (r₀ : Fin (bestApproxDenom hα n))
    (hspan : ∀ i j : Fin m,
      |((b i - b j : ℤ) : ℝ)| * (bestApproxDenom hα n : ℝ) + (bestApproxDenom hα n : ℝ) ≤
        ((bestApproxDenom hα (n + 1) : ℝ) - 1) / 4)
    {δ_min : ℝ} (_hδ0 : 0 ≤ δ_min)
    (hδ_all : ∀ (i : Fin m) (r : Fin (bestApproxDenom hα n)),
      δ_min ≤ distToInt (x₀ + (((b i * (bestApproxDenom hα n : ℤ) + (r : ℤ) : ℤ) : ℝ) * α))) :
    (1 / (64 * (bestApproxDenom hα n : ℝ) ^ 5)) ^ m *
      (2 * δ_min) *
      (((m - 1 : ℕ) : ℝ) / (2 * Real.exp 1 * (bestApproxDenom hα (n + 1) : ℝ))) ^ (m - 1) ≤
      ∏ p ∈ (Finset.univ : Finset (Fin m × Fin (bestApproxDenom hα n))).erase (i₀, r₀),
        (2 * |Real.sin
          (Real.pi * (x₀ + (((b p.1 * (bestApproxDenom hα n : ℤ) + (p.2 : ℤ) : ℤ) : ℝ) * α)))|) :=
          by
  let q := bestApproxDenom hα n
  set q1 := bestApproxDenom hα (n + 1)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq1_pos : (0 : ℝ) < (q1 : ℝ) :=
    Nat.cast_pos.mpr (by have := bestApproxDenom_strictMono hα n; omega)
  have hq1_sub_pos : (0 : ℝ) < (q1 : ℝ) - 1 := by
    have := bestApproxDenom_strictMono hα n
    have h9 : 9 ≤ q1 := by omega
    have : (9 : ℝ) ≤ (q1 : ℝ) := by exact_mod_cast h9
    linarith
  have hq_d_up := (distToInt_bestApprox_bounds hα n).2
  have hq_d_lo := (distToInt_bestApprox_bounds hα n).1
  let f : Fin m × Fin q → ℝ := fun p =>
    2 * |Real.sin (Real.pi * (x₀ + (((b p.1 * (q : ℤ) + (p.2 : ℤ) : ℤ) : ℝ) * α)))|
  have hf_le2 : ∀ p, f p ≤ 2 := fun p => by
    dsimp only [f]; linarith
      [Real.abs_sin_le_one (Real.pi * (x₀ + (((b p.1 * (q : ℤ) + (p.2 : ℤ) : ℤ) : ℝ) * α)))]
  have hf_nn : ∀ p, 0 ≤ f p := fun p => by dsimp only [f]; positivity
  -- Since `f (i₀, r₀) ≤ 2`, `(1 / 2) * ∏_{all (i, r)} f (i, r) ≤ ∏_{(i, r) ≠ (i₀, r₀)} f (i, r)`!
  have hfull_to_erase : (1 / 2 : ℝ) * (∏ i : Fin m, ∏ r : Fin q, f (i, r)) ≤
      ∏ p ∈ (Finset.univ : Finset (Fin m × Fin q)).erase (i₀, r₀), f p := by
    have hmul : (∏ i : Fin m, ∏ r : Fin q, f (i, r)) =
        f (i₀, r₀) * ∏ p ∈ (Finset.univ : Finset (Fin m × Fin q)).erase (i₀, r₀), f p := by
      rw [← Finset.prod_product', Finset.univ_product_univ,
        Finset.mul_prod_erase _ _ (Finset.mem_univ (i₀, r₀))]
    rw [hmul]
    have hnn := Finset.prod_nonneg fun p
      (_ : p ∈ (Finset.univ : Finset (Fin m × Fin q)).erase (i₀, r₀)) => hf_nn p
    nlinarith [hf_le2 (i₀, r₀)]
  -- For each block `i`, choose minimizer `r_star i : Fin q` of `distToInt` on block `i`.
  have hex_r : ∀ i : Fin m, ∃ r_star : Fin q, ∀ r : Fin q,
      distToInt (x₀ + (((b i * (q : ℤ) + (r_star : ℤ) : ℤ) : ℝ) * α)) ≤
        distToInt (x₀ + (((b i * (q : ℤ) + (r : ℤ) : ℤ) : ℝ) * α)) := fun i => by
    have hne_q : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨r_star, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin q))
      (fun r => distToInt (x₀ + (((b i * (q : ℤ) + (r : ℤ) : ℤ) : ℝ) * α))) hne_q
    exact ⟨r_star, fun r => hmin r (Finset.mem_univ r)⟩
  choose r_star hr_min using hex_r
  -- Choose `i_star : Fin m` minimizing the block-minimum `distToInt` across all `m` blocks!
  obtain ⟨i_star, _, hi_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m))
    (fun i => distToInt (x₀ + (((b i * (q : ℤ) + (r_star i : ℤ) : ℤ) : ℝ) * α)))
    (by exact Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
  -- Bound each block `i`: `∏_r f (i, r) = f (i, r_star i) * ∏_{r ≠ r_star i} f (i, r)`.
  have hblk_rest : ∀ i : Fin m,
      1 / (64 * (q : ℝ) ^ 5) ≤ ∏ r ∈ (Finset.univ : Finset (Fin q)).erase (r_star i), f (i, r) := by
    intro i
    have hqZ : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr (by omega)
    have hres : Function.Injective (fun r : Fin q =>
      (((b i * (q : ℤ) + (r : ℤ)) - b i * (q : ℤ)) % (q : ℤ)).toNat) := by
      intro r₁ r₂ hEq
      simp only [add_sub_cancel_left] at hEq
      have h1 : ((r₁ : ℤ) % (q : ℤ)).toNat = (r₁ : ℕ) := by
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp
      have h2 : ((r₂ : ℤ) % (q : ℤ)).toNat = (r₂ : ℕ) := by
        rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp
      exact Fin.ext (by omega)
    exact prod_two_sin_block_ge hα n hq x₀ (b i * (q : ℤ)) (fun r => b i * (q : ℤ) + (r : ℤ))
      hres (q : ℝ) (fun r => by
        have hrew : ((b i * (q : ℤ) + (r : ℤ) : ℤ) : ℝ) - ((b i * (q : ℤ) : ℤ) : ℝ) = (r : ℝ) := by
          push_cast; ring
        rw [hrew, abs_of_nonneg (Nat.cast_nonneg _)]
        exact (Nat.cast_lt.mpr r.isLt).le)
      (by have := hspan i i; simp at this; linarith) (r_star i) (hr_min i)
  -- For `i ≠ i_star`, `f (i, r_star i) ≥ |b i - b i_star| / q1` by triangle inequality!
  have hmin_other : ∀ i ∈ (Finset.univ : Finset (Fin m)).erase i_star,
      |((b i - b i_star : ℤ) : ℝ)| / (q1 : ℝ) ≤ f (i, r_star i) := by
    intro i hi
    have hi_ne : i ≠ i_star := (Finset.mem_erase.mp hi).1
    have hbi_ne : b i - b i_star ≠ 0 := sub_ne_zero.mpr fun h => hi_ne (hb_inj h)
    set u_i : ℝ := x₀ + (((b i * (q : ℤ) + (r_star i : ℤ) : ℤ) : ℝ) * α)
    set u_s : ℝ := x₀ + (((b i_star * (q : ℤ) + (r_star i_star : ℤ) : ℤ) : ℝ) * α)
    have hdiff_eq : u_i - u_s =
        ((((b i - b i_star) * (q : ℤ) + ((r_star i : ℤ) - (r_star i_star : ℤ)) : ℤ) : ℝ) * α) := by
      dsimp only [u_i, u_s]; push_cast; ring
    have hdiff_ge : |((b i - b i_star : ℤ) : ℝ)| / (2 * (q1 : ℝ)) ≤ distToInt (u_i - u_s) := by
      rw [hdiff_eq]
      have hba_q : |((b i - b i_star : ℤ) : ℝ)| * distToInt ((q : ℝ) * α) ≤ 1 / (4 * (q : ℝ)) := by
        have hsp := hspan i i_star
        have hbd1 : |((b i - b i_star : ℤ) : ℝ)| ≤ ((q1 : ℝ) - 1) / (4 * (q : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        calc |((b i - b i_star : ℤ) : ℝ)| * distToInt ((q : ℝ) * α)
            ≤ (((q1 : ℝ) - 1) / (4 * (q : ℝ))) * (1 / ((q1 : ℝ) - 1)) :=
              mul_le_mul hbd1 hq_d_up.le (distToInt_nonneg _) (by positivity)
          _ = 1 / (4 * (q : ℝ)) := by field_simp [hq_pos.ne', hq1_sub_pos.ne']
      have hba_half : |((b i - b i_star : ℤ) : ℝ)| * distToInt ((q : ℝ) * α) ≤ 1 / 2 :=
        hba_q.trans (by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have h8 : (8 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
          linarith)
      by_cases hreq : r_star i = r_star i_star
      · rw [hreq, sub_self, add_zero, distToInt_mul_bestApprox_eq hα n (b i - b i_star) hba_half]
        calc |((b i - b i_star : ℤ) : ℝ)| / (2 * (q1 : ℝ))
            = |((b i - b i_star : ℤ) : ℝ)| * (1 / (2 * (q1 : ℝ))) := by ring
          _ ≤ |((b i - b i_star : ℤ) : ℝ)| * distToInt ((q : ℝ) * α) :=
              mul_le_mul_of_nonneg_left hq_d_lo.le (abs_nonneg _)
      · set d : ℕ := ((r_star i : ℤ) - (r_star i_star : ℤ)).natAbs
        have hd1 : 1 ≤ d := Int.natAbs_pos.mpr (sub_ne_zero.mpr fun h => hreq (Fin.ext (by omega)))
        have hdq : d < q := by dsimp only [d]; omega
        set p := round ((q : ℝ) * α)
        have hd_grid : 1 / (q : ℝ) ≤ distToInt ((d : ℝ) * (p : ℝ) / (q : ℝ)) := by
          have hcop : Nat.Coprime p.natAbs q := bestApprox_coprime hα n
          have hdvd_not : ¬ ((q : ℤ) ∣ (d : ℤ) * p) := by
            intro hdvd
            have hcopZ : IsCoprime (q : ℤ) p :=
              Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop.symm)
            have := Int.le_of_dvd (Int.natCast_pos.mpr (by omega)) (hcopZ.dvd_of_dvd_mul_right hdvd)
            omega
          dsimp only [distToInt]
          set k := round ((d : ℝ) * (p : ℝ) / (q : ℝ))
          have hne : (d : ℤ) * p - k * (q : ℤ) ≠ 0 := fun h0 => hdvd_not ⟨k, by linarith⟩
          have hge1 : (1 : ℝ) ≤ |(((d : ℤ) * p - k * (q : ℤ) : ℤ) : ℝ)| := by
            exact_mod_cast Int.one_le_abs hne
          rw [div_le_iff₀ hq_pos]
          have heq : |(d : ℝ) * (p : ℝ) / (q : ℝ) - (k : ℝ)| * (q : ℝ) =
              |(((d : ℤ) * p - k * (q : ℤ) : ℤ) : ℝ)| := by
            have hmul : |(d : ℝ) * (p : ℝ) / (q : ℝ) - (k : ℝ)| * (q : ℝ) =
                |((d : ℝ) * (p : ℝ) / (q : ℝ) - (k : ℝ)) * (q : ℝ)| := by
              rw [abs_mul, abs_of_pos hq_pos]
            rw [hmul]; congr 1; push_cast; field_simp [hq_pos.ne']
          rw [heq]; exact hge1
        have hd_err : distToInt ((d : ℝ) * α - (d : ℝ) * (p : ℝ) / (q : ℝ)) ≤ 1 / (4 * (q : ℝ)) :=
          by
          have h1 : (d : ℝ) * α - (d : ℝ) * (p : ℝ) / (q : ℝ) =
              ((d : ℝ) / (q : ℝ)) * ((q : ℝ) * α - (p : ℝ)) := by field_simp [hq_pos.ne']
          rw [h1]
          calc distToInt (((d : ℝ) / (q : ℝ)) * ((q : ℝ) * α - (p : ℝ)))
              ≤ |((d : ℝ) / (q : ℝ)) * ((q : ℝ) * α - (p : ℝ)) - ((0 : ℤ) : ℝ)| :=
                distToInt_le_abs_sub_int _ 0
            _ = ((d : ℝ) / (q : ℝ)) * distToInt ((q : ℝ) * α) := by
                simp only [Int.cast_zero, sub_zero, abs_mul,
                  abs_of_nonneg (by positivity : 0 ≤ (d : ℝ) / (q : ℝ))]
                rfl
            _ ≤ 1 * (1 / ((q1 : ℝ) - 1)) :=
                mul_le_mul ((div_le_one hq_pos).mpr (Nat.cast_le.mpr hdq.le)) hq_d_up.le
                  (distToInt_nonneg _) zero_le_one
            _ ≤ 1 / (4 * (q : ℝ)) := by
                have hsp := hspan i i_star
                have hbi1 : (1 : ℝ) ≤ |((b i - b i_star : ℤ) : ℝ)| := by
                  exact_mod_cast Int.one_le_abs hbi_ne
                have hq1_ge : 4 * (q : ℝ) ≤ (q1 : ℝ) - 1 := by nlinarith
                rw [one_mul, div_le_div_iff₀ hq1_sub_pos (by positivity)]; linarith
        have hd_ge : 3 / (4 * (q : ℝ)) ≤ distToInt ((d : ℝ) * α) := by
          have htri := distToInt_add_le ((d : ℝ) * α) ((d : ℝ) * (p : ℝ) / (q : ℝ) - (d : ℝ) * α)
          have hsym : distToInt ((d : ℝ) * (p : ℝ) / (q : ℝ) - (d : ℝ) * α) =
              distToInt ((d : ℝ) * α - (d : ℝ) * (p : ℝ) / (q : ℝ)) := by
            rw [← distToInt_neg]; congr 1; ring
          rw [add_sub_cancel, hsym] at htri
          have : 1 / (q : ℝ) = 3 / (4 * (q : ℝ)) + 1 / (4 * (q : ℝ)) := by
            field_simp [hq_pos.ne']; ring
          linarith
        have hsign : distToInt ((((r_star i : ℤ) - (r_star i_star : ℤ) : ℤ) : ℝ) * α) =
          distToInt ((d : ℝ) * α) := by
          rcases Int.natAbs_eq ((r_star i : ℤ) - (r_star i_star : ℤ)) with h | h
          · conv_lhs => rw [h]
            simp [d]
          · conv_lhs => rw [h]
            rw [Int.cast_neg, neg_mul, distToInt_neg]; simp [d]
        have htri := distToInt_add_le
          ((((b i - b i_star) * (q : ℤ) + ((r_star i : ℤ) - (r_star i_star : ℤ)) : ℤ) : ℝ) * α)
          (-(((b i - b i_star) * (q : ℤ) : ℤ) : ℝ) * α)
        have hrew : ((((b i - b i_star) * (q : ℤ) + ((r_star i : ℤ) - (r_star i_star : ℤ)) : ℤ) : ℝ)
          * α) +
            (-(((b i - b i_star) * (q : ℤ) : ℤ) : ℝ) * α) =
            (((r_star i : ℤ) - (r_star i_star : ℤ) : ℤ) : ℝ) * α := by push_cast; ring
        rw [hrew, hsign, neg_mul, distToInt_neg,
          distToInt_mul_bestApprox_eq hα n (b i - b i_star) hba_half] at htri
        have hdiff_ge' : 1 / (2 * (q : ℝ)) ≤
            distToInt ((((b i - b i_star) * (q : ℤ) + ((r_star i : ℤ) - (r_star i_star : ℤ)) : ℤ) :
              ℝ) * α) := by
          have : 3 / (4 * (q : ℝ)) - 1 / (4 * (q : ℝ)) = 1 / (2 * (q : ℝ)) := by
            field_simp [hq_pos.ne']; ring
          linarith
        have hbi_le_q : |((b i - b i_star : ℤ) : ℝ)| / (2 * (q1 : ℝ)) ≤ 1 / (2 * (q : ℝ)) := by
          have hsp := hspan i i_star
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        exact hbi_le_q.trans hdiff_ge'
    have hui_ge : |((b i - b i_star : ℤ) : ℝ)| / (4 * (q1 : ℝ)) ≤ distToInt u_i := by
      have h1 := distToInt_sub_le u_i u_s
      have h2 : distToInt u_s ≤ distToInt u_i := hi_min i (Finset.mem_univ i)
      have hhalf : |((b i - b i_star : ℤ) : ℝ)| / (2 * (q1 : ℝ)) =
          2 * (|((b i - b i_star : ℤ) : ℝ)| / (4 * (q1 : ℝ))) := by ring
      linarith
    have h4 := four_mul_distToInt_le_two_abs_sin u_i
    have hmul : 4 * (|((b i - b i_star : ℤ) : ℝ)| / (4 * (q1 : ℝ))) =
      |((b i - b i_star : ℤ) : ℝ)| / (q1 : ℝ) := by
      field_simp [hq1_pos.ne']
    dsimp only [f]; linarith
  -- Put all blocks together and apply `hfull_to_erase`!
  have hprod_full :
      (1 / (64 * (q : ℝ) ^ 5)) ^ m * (4 * δ_min) *
        (((m - 1 : ℕ) : ℝ) / (2 * Real.exp 1 * (q1 : ℝ))) ^ (m - 1) ≤
      ∏ i : Fin m, ∏ r : Fin q, f (i, r) := by
    have hfac : ∀ i : Fin m,
        ∏ r : Fin q, f (i, r) =
          f (i, r_star i) * ∏ r ∈ (Finset.univ : Finset (Fin q)).erase (r_star i), f (i, r) :=
      fun i => (Finset.mul_prod_erase _ _ (Finset.mem_univ (r_star i))).symm
    rw [Finset.prod_congr rfl (fun i _ => hfac i), Finset.prod_mul_distrib]
    have hrest_prod : (1 / (64 * (q : ℝ) ^ 5)) ^ m ≤
        ∏ i : Fin m, ∏ r ∈ (Finset.univ : Finset (Fin q)).erase (r_star i), f (i, r) := by
      calc (1 / (64 * (q : ℝ) ^ 5)) ^ m
          = ∏ _i : Fin m, (1 / (64 * (q : ℝ) ^ 5)) := by simp
        _ ≤ ∏ i : Fin m, ∏ r ∈ (Finset.univ : Finset (Fin q)).erase (r_star i), f (i, r) :=
            Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => hblk_rest i
    have hmin_prod : (4 * δ_min) * (((m - 1 : ℕ) : ℝ) / (2 * Real.exp 1 * (q1 : ℝ))) ^ (m - 1) ≤
        ∏ i : Fin m, f (i, r_star i) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i_star)]
      have hstar : 4 * δ_min ≤ f (i_star, r_star i_star) := by
        have h1 := hδ_all i_star (r_star i_star)
        have h4 := four_mul_distToInt_le_two_abs_sin
          (x₀ + (((b i_star * (q : ℤ) + (r_star i_star : ℤ) : ℤ) : ℝ) * α))
        dsimp only [f]; linarith
      have hoth : (((m - 1 : ℕ) : ℝ) / (2 * Real.exp 1 * (q1 : ℝ))) ^ (m - 1) ≤
          ∏ i ∈ (Finset.univ : Finset (Fin m)).erase i_star, f (i, r_star i) := by
        set eIdx : Fin (m - 1) ≃ {i : Fin m // i ≠ i_star} :=
          Fintype.equivOfCardEq (by
            rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
              Fintype.card_fin])
        have hst := prod_abs_distinct_nonzero_int_ge (m := m - 1)
          (fun j => b (eIdx j).1 - b i_star)
          (fun j₁ j₂ hEq => eIdx.injective (Subtype.ext (hb_inj (sub_left_inj.mp hEq))))
          (fun j h0 => (eIdx j).2 (hb_inj (sub_eq_zero.mp h0)))
        have h1 := Finset.prod_le_prod₀ (fun i _ => by positivity) hmin_other
        refine le_trans ?_ h1
        have hrew : (∏ i ∈ (Finset.univ : Finset (Fin m)).erase i_star,
              |((b i - b i_star : ℤ) : ℝ)| / (q1 : ℝ)) =
            (1 / (q1 : ℝ)) ^ (m - 1) * ∏ j : Fin (m - 1), |((b (eIdx j).1 - b i_star : ℤ) : ℝ)| :=
              by
          have hf1 : ∀ i ∈ (Finset.univ : Finset (Fin m)).erase i_star,
              |((b i - b i_star : ℤ) : ℝ)| / (q1 : ℝ) = (1 / (q1 : ℝ)) *
                |((b i - b i_star : ℤ) : ℝ)| :=
            fun _ _ => by ring
          rw [Finset.prod_congr rfl hf1, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ i_star), Finset.card_univ, Fintype.card_fin]
          congr 1
          refine Finset.prod_bij (fun i hi => eIdx.symm ⟨i, (Finset.mem_erase.mp hi).1⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun i₁ _ i₂ _ hEq => congr_arg Subtype.val (eIdx.symm.injective hEq))
            (fun j _ => ⟨(eIdx j).1, Finset.mem_erase.mpr ⟨(eIdx j).2, Finset.mem_univ _⟩, by simp⟩)
            (fun i hi => by simp)
        rw [hrew]
        calc (((m - 1 : ℕ) : ℝ) / (2 * Real.exp 1 * (q1 : ℝ))) ^ (m - 1)
            = (1 / (q1 : ℝ)) ^ (m - 1) * (((m - 1 : ℕ) : ℝ) / (2 * Real.exp 1)) ^ (m - 1) := by
              rw [← mul_pow]; congr 1; field_simp [hq1_pos.ne', (Real.exp_pos 1).ne']
          _ ≤ (1 / (q1 : ℝ)) ^ (m - 1) * ∏ j : Fin (m - 1), |((b (eIdx j).1 - b i_star : ℤ) : ℝ)| :=
              mul_le_mul_of_nonneg_left hst (by positivity)
      exact mul_le_mul hstar hoth (by positivity) (hf_nn _)
    have hmul := mul_le_mul hmin_prod hrest_prod (by positivity) (Finset.prod_nonneg fun _ _ =>
      hf_nn _)
    linarith [show (4 * δ_min) * (((m - 1 : ℕ) : ℝ) / (2 * Real.exp 1 * (q1 : ℝ))) ^ (m - 1) *
        (1 / (64 * (q : ℝ) ^ 5)) ^ m =
      (1 / (64 * (q : ℝ) ^ 5)) ^ m * (4 * δ_min) *
        (((m - 1 : ℕ) : ℝ) / (2 * Real.exp 1 * (q1 : ℝ))) ^ (m - 1) by ring]
  calc (1 / (64 * (q : ℝ) ^ 5)) ^ m * (2 * δ_min) *
        (((m - 1 : ℕ) : ℝ) / (2 * Real.exp 1 * (q1 : ℝ))) ^ (m - 1)
      = (1 / 2 : ℝ) * ((1 / (64 * (q : ℝ) ^ 5)) ^ m * (4 * δ_min) *
          (((m - 1 : ℕ) : ℝ) / (2 * Real.exp 1 * (q1 : ℝ))) ^ (m - 1)) := by ring
    _ ≤ (1 / 2 : ℝ) * (∏ i : Fin m, ∏ r : Fin q, f (i, r)) :=
        mul_le_mul_of_nonneg_left hprod_full (by norm_num)
    _ ≤ ∏ p ∈ (Finset.univ : Finset (Fin m × Fin q)).erase (i₀, r₀), f p := hfull_to_erase

/-- **Zero-`q_{n+1}`-loss uniform sum-product lower bound:**
when every `(i, r)` satisfies `δ_min ≤ distToInt (x₀ + (b i * q + r) α)` and each block lies
within `(q_{n+1} - 1) / 4` of a reference point `z₀` (here just `|b i * q| + q ≤ (q_{n+1} - 1) / 4`
shifted to block `i`'s own origin!), we get `(1 / 2) * (4 * δ_min / (64 * q^5)) ^ m ≤ Π_+`
with **NO** `q_{n+1}` factor at all! -/
private theorem multi_block_sum_prod_ge_of_uniform_lb {α : ℝ} (hα : Irrational α) (n : ℕ)
    (hq : 8 ≤ bestApproxDenom hα n) {m : ℕ} (b : Fin m → ℤ)
    (x₀ : ℝ) (i₀ : Fin m) (r₀ : Fin (bestApproxDenom hα n))
    (hq1_ge : 4 * (bestApproxDenom hα n : ℝ) ≤ (bestApproxDenom hα (n + 1) : ℝ) - 1)
    {δ_min : ℝ} (hδ0 : 0 ≤ δ_min)
    (hδ_all : ∀ (i : Fin m) (r : Fin (bestApproxDenom hα n)),
      δ_min ≤ distToInt (x₀ + (((b i * (bestApproxDenom hα n : ℤ) + (r : ℤ) : ℤ) : ℝ) * α))) :
    (1 / 2 : ℝ) * ((4 * δ_min) / (64 * (bestApproxDenom hα n : ℝ) ^ 5)) ^ m ≤
      ∏ p ∈ (Finset.univ : Finset (Fin m × Fin (bestApproxDenom hα n))).erase (i₀, r₀),
        (2 * |Real.sin
          (Real.pi * (x₀ + (((b p.1 * (bestApproxDenom hα n : ℤ) + (p.2 : ℤ) : ℤ) : ℝ) * α)))|) :=
          by
  let q := bestApproxDenom hα n
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  let f : Fin m × Fin q → ℝ := fun p =>
    2 * |Real.sin (Real.pi * (x₀ + (((b p.1 * (q : ℤ) + (p.2 : ℤ) : ℤ) : ℝ) * α)))|
  have hf_le2 : ∀ p, f p ≤ 2 := fun p => by
    dsimp only [f]; linarith
      [Real.abs_sin_le_one (Real.pi * (x₀ + (((b p.1 * (q : ℤ) + (p.2 : ℤ) : ℤ) : ℝ) * α)))]
  have hf_nn : ∀ p, 0 ≤ f p := fun p => by dsimp only [f]; positivity
  have hfull_to_erase : (1 / 2 : ℝ) * (∏ i : Fin m, ∏ r : Fin q, f (i, r)) ≤
      ∏ p ∈ (Finset.univ : Finset (Fin m × Fin q)).erase (i₀, r₀), f p := by
    have hprod_eq : ∏ i : Fin m, ∏ r : Fin q, f (i, r) = ∏ p : Fin m × Fin q, f p :=
      (Fintype.prod_prod_type f).symm
    rw [hprod_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (i₀, r₀))]
    have hnn := Finset.prod_nonneg (s := (Finset.univ : Finset (Fin m × Fin q)).erase (i₀, r₀))
      fun p _ => hf_nn p
    nlinarith [hf_le2 (i₀, r₀)]
  have hblk : ∀ i : Fin m, (4 * δ_min) / (64 * (q : ℝ) ^ 5) ≤ ∏ r : Fin q, f (i, r) := by
    intro i
    have hne_q : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨r_star, _, hr_min⟩ := Finset.exists_min_image Finset.univ
      (fun r : Fin q => distToInt (x₀ + (((b i * (q : ℤ) + (r : ℤ) : ℤ) : ℝ) * α))) hne_q
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r_star)]
    have hstar : 4 * δ_min ≤ f (i, r_star) := by
      have h1 := hδ_all i r_star
      have h4 := four_mul_distToInt_le_two_abs_sin
        (x₀ + (((b i * (q : ℤ) + (r_star : ℤ) : ℤ) : ℝ) * α))
      dsimp only [f]; linarith
    have hrest : 1 / (64 * (q : ℝ) ^ 5) ≤ ∏ r ∈ (Finset.univ : Finset (Fin q)).erase r_star,
      f (i, r) := by
      refine prod_two_sin_block_ge hα n hq x₀ (b i * (q : ℤ))
        (fun r => b i * (q : ℤ) + (r : ℤ))
        (by
          have hqZ : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr (by omega)
          intro r₁ r₂ hEq
          simp only [add_sub_cancel_left] at hEq
          have hlt1 : (r₁ : ℤ) < (q : ℤ) := by exact_mod_cast r₁.isLt
          have hlt2 : (r₂ : ℤ) < (q : ℤ) := by exact_mod_cast r₂.isLt
          rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt1,
            Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt2] at hEq
          exact Fin.ext (by omega))
        (q : ℝ)
        (by
          intro r
          have hsub : ((b i * (q : ℤ) + (r : ℤ) : ℤ) : ℝ) - ((b i * (q : ℤ) : ℤ) : ℝ) = (r : ℝ) :=
            by
            push_cast; ring
          rw [hsub, abs_of_nonneg (Nat.cast_nonneg _)]
          exact Nat.cast_le.mpr r.isLt.le)
        (by linarith)
        r_star (fun r => hr_min r (Finset.mem_univ r))
    calc (4 * δ_min) / (64 * (q : ℝ) ^ 5)
        = (4 * δ_min) * (1 / (64 * (q : ℝ) ^ 5)) := by ring
      _ ≤ f (i, r_star) * ∏ r ∈ (Finset.univ : Finset (Fin q)).erase r_star, f (i, r) :=
          mul_le_mul hstar hrest (by positivity) (hf_nn _)
  have hprod : ((4 * δ_min) / (64 * (q : ℝ) ^ 5)) ^ m ≤ ∏ i : Fin m, ∏ r : Fin q, f (i, r) := by
    calc ((4 * δ_min) / (64 * (q : ℝ) ^ 5)) ^ m
        = ∏ _i : Fin m, ((4 * δ_min) / (64 * (q : ℝ) ^ 5)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ i : Fin m, ∏ r : Fin q, f (i, r) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => hblk i
  exact (mul_le_mul_of_nonneg_left hprod (by norm_num)).trans hfull_to_erase

/-- **Shifted good-phase bound (Band 1):** from `IsGoodPhase` part 2 at level `n`, every `K : ℤ`
with `|K| ≤ (q_{n+1} - 1) / (8 (n + 1)^2)` satisfies `distToInt (2 θ + K α) ≥ 1 / (8 q_n (n+1)^2)`.
-/
private theorem isGoodPhase_small_shift_ge {α θ : ℝ} (hα : Irrational α)
    {n : ℕ} (hpart2 : ∀ r : ℤ, |r| ≤ 4 * (bestApproxDenom hα n : ℤ) →
      1 / (4 * (bestApproxDenom hα n : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2)) ≤
        distToInt (2 * θ + (r : ℝ) * α))
    (K : ℤ) (hK : |(K : ℝ)| ≤
      ((bestApproxDenom hα (n + 1) : ℝ) - 1) / (8 * (((n + 1 : ℕ) : ℝ) ^ 2))) :
    1 / (8 * (bestApproxDenom hα n : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2)) ≤
      distToInt (2 * θ + (K : ℝ) * α) := by
  set q := bestApproxDenom hα n
  set q1 := bestApproxDenom hα (n + 1)
  have hq1 : 1 ≤ q := bestApproxDenom_pos hα n
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqZ_pos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr (by omega)
  have hq1_sub_pos : (0 : ℝ) < (q1 : ℝ) - 1 := by
    have := bestApproxDenom_strictMono hα n
    have h2 : 2 ≤ q1 := by omega
    have : (2 : ℝ) ≤ (q1 : ℝ) := by exact_mod_cast h2
    linarith
  set M : ℤ := K / (q : ℤ)
  set r : ℤ := K % (q : ℤ)
  have hdiv : (q : ℤ) * M + r = K := Int.mul_ediv_add_emod K (q : ℤ)
  have hr_nn : 0 ≤ r := Int.emod_nonneg K hqZ_pos.ne'
  have hr_lt : r < (q : ℤ) := Int.emod_lt_of_pos K hqZ_pos
  have hr_abs : |r| ≤ 4 * (q : ℤ) := by rw [abs_of_nonneg hr_nn]; omega
  have hbase := hpart2 r hr_abs
  -- Note `|M| ≤ |K| / q`? Almost: `|q * M| = |K - r| ≤ |K| + q`, or choose closest multiple
  -- `round(K/q)`!
  -- Actually using `M' := round ((K : ℝ) / (q : ℝ))`, `r' := K - M' * q` has `|r'| ≤ q` AND `|M'| ≤
  -- |K| / q + 1/2`!
  -- Better: if `|K| ≤ 4 q`, apply `hpart2` directly! Otherwise `|K| > 4 q`, so `|M| = |(K - r)/q| ≤
  -- (|K| + q)/q ≤ (5/4) |K|/q`!
  by_cases hsmall : |K| ≤ 4 * (q : ℤ)
  · have h1 := hpart2 K hsmall
    have h2 : 1 / (8 * (q : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2)) ≤
        1 / (4 * (q : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2)) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [hq_pos])
    exact h2.trans h1
  · push Not at hsmall
    -- Even better: `M_c := K / q` when `K ≥ 0` has `0 ≤ M_c ≤ K / q`, and when `K < 0`, `M_c :=
    -- -((-K) / q)` has `|M_c| ≤ |K| / q` and `|K - M_c * q| < q`!
    have hdecomp : ∃ (M' r' : ℤ), K = M' * (q : ℤ) + r' ∧ |r'| ≤ 4 * (q : ℤ) ∧
        |(M' : ℝ)| ≤ |(K : ℝ)| / (q : ℝ) := by
      rcases le_or_gt 0 K with hK0 | hK0
      · refine ⟨K / (q : ℤ), K % (q : ℤ), by linarith [Int.mul_ediv_add_emod K (q : ℤ)], ?_, ?_⟩
        · rw [abs_of_nonneg (Int.emod_nonneg K hqZ_pos.ne')]
          have := Int.emod_lt_of_pos K hqZ_pos; omega
        · have hM0 : 0 ≤ K / (q : ℤ) := Int.ediv_nonneg hK0 hqZ_pos.le
          have hM0R : (0 : ℝ) ≤ ((K / (q : ℤ) : ℤ) : ℝ) := by exact_mod_cast hM0
          have hK0R : (0 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK0
          rw [abs_of_nonneg hM0R, abs_of_nonneg hK0R, le_div_iff₀ hq_pos]
          have : (K / (q : ℤ)) * (q : ℤ) ≤ K := by
            have := Int.emod_nonneg K hqZ_pos.ne'
            linarith [Int.mul_ediv_add_emod K (q : ℤ)]
          exact_mod_cast this
      · set K' : ℤ := -K
        have hK'0 : 0 ≤ K' := by omega
        refine ⟨-(K' / (q : ℤ)), -(K' % (q : ℤ)), ?_, ?_, ?_⟩
        · have h1 := Int.mul_ediv_add_emod K' (q : ℤ)
          dsimp only [K'] at h1; linarith
        · rw [abs_neg, abs_of_nonneg (Int.emod_nonneg K' hqZ_pos.ne')]
          have := Int.emod_lt_of_pos K' hqZ_pos; omega
        · have hM0 : 0 ≤ K' / (q : ℤ) := Int.ediv_nonneg hK'0 hqZ_pos.le
          have hM0R : (0 : ℝ) ≤ ((K' / (q : ℤ) : ℤ) : ℝ) := by exact_mod_cast hM0
          have hK0R : (K : ℝ) < 0 := by exact_mod_cast hK0
          rw [Int.cast_neg, abs_neg, abs_of_nonneg hM0R,
            show |(K : ℝ)| = (K' : ℝ) by dsimp only [K']; rw [Int.cast_neg, abs_of_neg hK0R],
            le_div_iff₀ hq_pos]
          have : (K' / (q : ℤ)) * (q : ℤ) ≤ K' := by
            have := Int.emod_nonneg K' hqZ_pos.ne'
            linarith [Int.mul_ediv_add_emod K' (q : ℤ)]
          exact_mod_cast this
    obtain ⟨M', r', hKr', hr'_abs, hM'_le⟩ := hdecomp
    have hbase' := hpart2 r' hr'_abs
    have hshift : distToInt (((M' * (q : ℤ) : ℤ) : ℝ) * α) ≤
        1 / (8 * (q : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2)) := by
      have hup := (distToInt_bestApprox_bounds hα n).2
      have h1 : distToInt (((M' * (q : ℤ) : ℤ) : ℝ) * α) ≤ |(M' : ℝ)| * distToInt ((q : ℝ) * α) :=
        by
        rw [Int.cast_mul, mul_assoc]
        exact distToInt_int_mul_le M' ((q : ℝ) * α)
      calc distToInt (((M' * (q : ℤ) : ℤ) : ℝ) * α)
          ≤ |(M' : ℝ)| * distToInt ((q : ℝ) * α) := h1
        _ ≤ (|(K : ℝ)| / (q : ℝ)) * (1 / ((q1 : ℝ) - 1)) :=
            mul_le_mul hM'_le hup.le (distToInt_nonneg _) (by positivity)
        _ ≤ ((((q1 : ℝ) - 1) / (8 * (((n + 1 : ℕ) : ℝ) ^ 2))) / (q : ℝ)) * (1 / ((q1 : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hK hq_pos.le) (by positivity)
        _ = 1 / (8 * (q : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2)) := by
            field_simp [hq_pos.ne', hq1_sub_pos.ne']
    have htri := distToInt_add_le (2 * θ + (K : ℝ) * α) (-(((M' * (q : ℤ) : ℤ) : ℝ) * α))
    have hrew : (2 * θ + (K : ℝ) * α) + (-(((M' * (q : ℤ) : ℤ) : ℝ) * α)) = 2 * θ + (r' : ℝ) * α :=
      by
      have : (K : ℝ) = ((M' * (q : ℤ) : ℤ) : ℝ) + (r' : ℝ) := by exact_mod_cast hKr'
      rw [this]; ring
    rw [hrew, distToInt_neg] at htri
    have hhalf : 1 / (4 * (q : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2)) -
        1 / (8 * (q : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2)) =
        1 / (8 * (q : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2)) := by
      field_simp [hq_pos.ne']; ring
    linarith

/-- **One-step Poisson decay from a large Dirichlet determinant:**
if `u` solves `H u = E u`, `|P_j| ≤ C_det * exp((L + ε) * j)` for all `j`, and the box
`[x₁, x₁ + k - 1]` (`k ≥ 1`) satisfies `M_fac * |coupling|^k ≤ |P_k(θ + x₁ α, E)|` (`M_fac > 0`),
then for any `x ∈ [x₁, x₁ + k - 1]` with boundary margin `margin := min (x - x₁) (x₁ + k - 1 - x)`,
there exists a boundary endpoint `w ∈ {x₁ - 1, x₁ + k}` (hence `|w - x| ≤ k`) with
`‖u x‖ ≤ (2 * C_det / M_fac) * exp (-L * margin + ε * k) * ‖u w‖`. -/
private theorem poisson_box_decay_step {α coupling θ E : ℝ} {u : ℤ → ℂ}
    (hu : IsAMSolution α coupling θ E u) (hc1 : 1 ≤ |coupling|)
    {C_det ε : ℝ} (hC_pos : 0 < C_det) (hε_pos : 0 < ε)
    (hdet_up : ∀ (j : ℕ) (x : ℝ),
      |dirichletDet α coupling x E j| ≤ C_det * Real.exp ((Real.log |coupling| + ε) * (j : ℝ)))
    {x₁ x : ℤ} {k : ℕ} (hk : 1 ≤ k) (hx₁ : x₁ ≤ x) (hx₂ : x ≤ x₁ + (k : ℤ) - 1)
    {M_fac : ℝ} (hM_pos : 0 < M_fac)
    (hdet_lo : M_fac * |coupling| ^ k ≤ |dirichletDet α coupling (θ + (x₁ : ℝ) * α) E k|) :
    ∃ w : ℤ, (w = x₁ - 1 ∨ w = x₁ + (k : ℤ)) ∧ |w - x| ≤ (k : ℤ) ∧
      ‖u x‖ ≤ (2 * C_det / M_fac) *
        Real.exp (-Real.log |coupling| *
          ((min (x - x₁).toNat (x₁ + (k : ℤ) - 1 - x).toNat : ℕ) : ℝ) +
          ε * (k : ℝ)) * ‖u w‖ := by
  set L : ℝ := Real.log |coupling|
  have hL0 : 0 ≤ L := Real.log_nonneg hc1
  have hc_pos : 0 < |coupling| := lt_of_lt_of_le zero_lt_one hc1
  set x₂ : ℤ := x₁ + (k : ℤ) - 1
  have hk_eq : (x₂ - x₁ + 1).toNat = k := by dsimp only [x₂]; omega
  set D : ℝ := dirichletDet α coupling (θ + (x₁ : ℝ) * α) E k
  have hD_pos : 0 < |D| := lt_of_lt_of_le (mul_pos hM_pos (pow_pos hc_pos k)) hdet_lo
  have hD_ne : D ≠ 0 := abs_pos.mp hD_pos
  have hform := poisson_box_formula hu hx₁ hx₂ (by rwa [hk_eq])
  rw [hk_eq] at hform
  set dL : ℕ := (x - x₁).toNat
  set dR : ℕ := (x₂ - x).toNat
  set margin : ℕ := min dL dR
  have hdLR : dL + dR = k - 1 := by dsimp only [dL, dR, x₂]; omega
  have hdL_le : dL ≤ k - 1 - margin := by dsimp only [margin]; omega
  have hdR_le : dR ≤ k - 1 - margin := by dsimp only [margin]; omega
  have hP_bd : ∀ j : ℕ, j ≤ k - 1 - margin → ∀ y : ℝ,
      |dirichletDet α coupling y E j| ≤ C_det * Real.exp ((L + ε) * ((k - 1 - margin : ℕ) : ℝ)) :=
        by
    intro j hj y
    refine (hdet_up j y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_pos.le)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) (by linarith)
  have hPow_eq : |coupling| ^ k = Real.exp (L * (k : ℝ)) := by
    dsimp only [L]; rw [mul_comm, Real.exp_nat_mul, Real.exp_log hc_pos]
  have hcoeff : 2 * (C_det * Real.exp ((L + ε) * ((k - 1 - margin : ℕ) : ℝ))) / |D| ≤
      (2 * C_det / M_fac) * Real.exp (-L * (margin : ℝ) + ε * (k : ℝ)) := by
    have hle1 : 2 * (C_det * Real.exp ((L + ε) * ((k - 1 - margin : ℕ) : ℝ))) / |D| ≤
        2 * (C_det * Real.exp ((L + ε) * ((k - 1 - margin : ℕ) : ℝ))) /
          (M_fac * Real.exp (L * (k : ℝ))) := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      rwa [← hPow_eq]
    refine hle1.trans ?_
    have hrew : 2 * (C_det * Real.exp ((L + ε) * ((k - 1 - margin : ℕ) : ℝ))) /
          (M_fac * Real.exp (L * (k : ℝ))) =
        (2 * C_det / M_fac) * Real.exp ((L + ε) * ((k - 1 - margin : ℕ) : ℝ) - L * (k : ℝ)) := by
      rw [Real.exp_sub]; field_simp [hM_pos.ne', (Real.exp_pos _).ne']
    rw [hrew]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hm_le : margin + 1 ≤ k := by dsimp only [margin]; omega
    have hcast : ((k - 1 - margin : ℕ) : ℝ) = (k : ℝ) - 1 - (margin : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hk]; push_cast; ring
    rw [hcast]
    nlinarith [hL0, hε_pos]
  have hnorm_le : ‖u x‖ ≤
      (2 * C_det / M_fac) * Real.exp (-L * (margin : ℝ) + ε * (k : ℝ)) *
        max ‖u (x₁ - 1)‖ ‖u (x₂ + 1)‖ := by
    rw [hform, norm_div, Complex.norm_real, Real.norm_eq_abs]
    have hnum : ‖((dirichletDet α coupling (θ + ((x + 1 : ℤ) : ℝ) * α) E dR : ℝ) : ℂ) * u (x₁ - 1) +
          ((dirichletDet α coupling (θ + (x₁ : ℝ) * α) E dL : ℝ) : ℂ) * u (x₂ + 1)‖ ≤
        2 * (C_det * Real.exp ((L + ε) * ((k - 1 - margin : ℕ) : ℝ))) *
          max ‖u (x₁ - 1)‖ ‖u (x₂ + 1)‖ := by
      calc ‖_ + _‖
          ≤ ‖((dirichletDet α coupling (θ + ((x + 1 : ℤ) : ℝ) * α) E dR : ℝ) : ℂ) * u (x₁ - 1)‖ +
            ‖((dirichletDet α coupling (θ + (x₁ : ℝ) * α) E dL : ℝ) : ℂ) * u (x₂ + 1)‖ :=
            norm_add_le _ _
        _ = |dirichletDet α coupling (θ + ((x + 1 : ℤ) : ℝ) * α) E dR| * ‖u (x₁ - 1)‖ +
            |dirichletDet α coupling (θ + (x₁ : ℝ) * α) E dL| * ‖u (x₂ + 1)‖ := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (C_det * Real.exp ((L + ε) * ((k - 1 - margin : ℕ) : ℝ))) *
            max ‖u (x₁ - 1)‖ ‖u (x₂ + 1)‖ +
            (C_det * Real.exp ((L + ε) * ((k - 1 - margin : ℕ) : ℝ))) *
              max ‖u (x₁ - 1)‖ ‖u (x₂ + 1)‖ := by
            gcongr
            · exact hP_bd dR hdR_le _
            · exact le_max_left _ _
            · exact hP_bd dL hdL_le _
            · exact le_max_right _ _
        _ = 2 * (C_det * Real.exp ((L + ε) * ((k - 1 - margin : ℕ) : ℝ))) *
              max ‖u (x₁ - 1)‖ ‖u (x₂ + 1)‖ := by ring
    calc ‖_‖ / |D|
        ≤ (2 * (C_det * Real.exp ((L + ε) * ((k - 1 - margin : ℕ) : ℝ))) *
            max ‖u (x₁ - 1)‖ ‖u (x₂ + 1)‖) / |D| :=
          div_le_div_of_nonneg_right hnum hD_pos.le
      _ = (2 * (C_det * Real.exp ((L + ε) * ((k - 1 - margin : ℕ) : ℝ))) / |D|) *
            max ‖u (x₁ - 1)‖ ‖u (x₂ + 1)‖ := by ring
      _ ≤ (2 * C_det / M_fac) * Real.exp (-L * (margin : ℝ) + ε * (k : ℝ)) *
            max ‖u (x₁ - 1)‖ ‖u (x₂ + 1)‖ :=
          mul_le_mul_of_nonneg_right hcoeff (le_max_of_le_left (norm_nonneg _))
  have hx2_plus : x₂ + 1 = x₁ + (k : ℤ) := by dsimp only [x₂]; ring
  rw [hx2_plus] at hnorm_le
  rcases le_total ‖u (x₁ - 1)‖ ‖u (x₁ + (k : ℤ))‖ with hle | hle
  · refine ⟨x₁ + (k : ℤ), Or.inr rfl, ?_, by rwa [max_eq_right hle] at hnorm_le⟩
    rw [abs_le]; constructor <;> omega
  · refine ⟨x₁ - 1, Or.inl rfl, ?_, by rwa [max_eq_left hle] at hnorm_le⟩
    rw [abs_le]; constructor <;> omega

/-- **Lagrange Good-Box Lemma 1 (Single consecutive block, ZERO `q_{n+1}/q_n` hypothesis):**
for `n ≥ 1`, `q = q_n ≥ 8`, `k = q - 1`, any `a₀ : ℤ`, if `2 θ + (2 a₀ + r₁ + r₂ + k - 1) α`
stays `≥ δ_min` from `ℤ`, then some `r₀ : Fin q` yields a large `k`-step Dirichlet determinant
at `x₁ = a₀ + r₀`. -/
private theorem exists_single_consec_good_box {α coupling θ E : ℝ} (hα : Irrational α)
    {n : ℕ} (hn : 1 ≤ n) (hq : 8 ≤ bestApproxDenom hα n) (a₀ : ℤ)
    {δ_min : ℝ} (hδ0 : 0 ≤ δ_min)
    (hδ : ∀ r₁ r₂ : Fin (bestApproxDenom hα n),
      δ_min ≤ distToInt (2 * θ + (((2 * a₀ + (r₁ : ℤ) + (r₂ : ℤ) +
        ((bestApproxDenom hα n - 1 : ℕ) : ℤ) - 1 : ℤ) : ℝ) * α))) :
    ∃ r₀ : Fin (bestApproxDenom hα n),
      ((1 / (bestApproxDenom hα n : ℝ)) * (1 / (64 * (bestApproxDenom hα n : ℝ) ^ 5)) ^ 2 *
          (2 * δ_min)) * |coupling| ^ (bestApproxDenom hα n - 1) ≤
        |dirichletDet α coupling (θ + (((a₀ + (r₀ : ℤ) : ℤ) : ℝ) * α)) E
          (bestApproxDenom hα n - 1)| := by
  set q := bestApproxDenom hα n
  set k : ℕ := q - 1
  have hk1 : k + 1 = q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  let e : Fin (k + 1) ≃ Fin q := finCongr hk1
  let φ : Fin (k + 1) → ℝ := fun j =>
    θ + ((a₀ : ℝ) + ((e j : ℕ) : ℝ) + ((k : ℝ) - 1) / 2) * α
  obtain ⟨m, hm⟩ := exists_large_dirichletDet_lagrange α coupling E k φ
  set r₀ : Fin q := e m
  refine ⟨r₀, ?_⟩
  have hphase_eq : φ m - ((k : ℝ) - 1) / 2 * α = θ + (((a₀ + (r₀ : ℤ) : ℤ) : ℝ) * α) := by
    dsimp only [φ, r₀]; push_cast; ring
  rw [hphase_eq] at hm
  have hdiff_ge : 1 / (64 * (q : ℝ) ^ 5) ≤
      ∏ j ∈ Finset.univ.erase m, 2 * |Real.sin (Real.pi * (φ m - φ j))| := by
    have hrew : (∏ j ∈ Finset.univ.erase m, 2 * |Real.sin (Real.pi * (φ m - φ j))|) =
        ∏ r ∈ (Finset.univ : Finset (Fin q)).erase r₀,
          2 * |Real.sin (Real.pi * ((-(r₀ : ℝ) * α) + (((0 + (r : ℤ) : ℤ) : ℝ) * α)))| := by
      refine Finset.prod_bij (fun j _ => e j)
        (fun j hj => Finset.mem_erase.mpr ⟨fun h =>
          (Finset.mem_erase.mp hj).1 (e.injective h), Finset.mem_univ _⟩)
        (fun j₁ _ j₂ _ h => e.injective h)
        (fun r hr => ⟨e.symm r, Finset.mem_erase.mpr ⟨fun h =>
          (Finset.mem_erase.mp hr).1 (by simpa [r₀] using congr_arg e h), Finset.mem_univ _⟩,
          by simp⟩)
        (fun j _ => ?_)
      have harg : Real.pi * (φ m - φ j) =
        -(Real.pi * ((-(r₀ : ℝ) * α) + (((0 + (e j : ℤ) : ℤ) : ℝ) * α))) := by
        dsimp only [φ, r₀]; push_cast; ring
      rw [harg, Real.sin_neg, abs_neg]
    rw [hrew]
    refine prod_two_sin_consec_block_ge hα hn hq (-(r₀ : ℝ) * α) 0 r₀ fun r => ?_
    have h0 : -(r₀ : ℝ) * α + (((0 + (r₀ : ℤ) : ℤ) : ℝ) * α) = 0 := by push_cast; ring
    rw [h0, (distToInt_eq_zero_iff 0).mpr ⟨0, by simp⟩]
    exact distToInt_nonneg _
  have hsum_ge : (1 / (64 * (q : ℝ) ^ 5)) * (2 * δ_min) ≤
      ∏ j ∈ Finset.univ.erase m, 2 * |Real.sin (Real.pi * (φ m + φ j))| := by
    set x₀ : ℝ := 2 * θ + (((2 * a₀ + (r₀ : ℤ) + (k : ℤ) - 1 : ℤ) : ℝ) * α)
    have hrew : (∏ j ∈ Finset.univ.erase m, 2 * |Real.sin (Real.pi * (φ m + φ j))|) =
        ∏ r ∈ (Finset.univ : Finset (Fin q)).erase r₀,
          2 * |Real.sin (Real.pi * (x₀ + (((0 + (r : ℤ) : ℤ) : ℝ) * α)))| := by
      refine Finset.prod_bij (fun j _ => e j)
        (fun j hj => Finset.mem_erase.mpr ⟨fun h =>
          (Finset.mem_erase.mp hj).1 (e.injective h), Finset.mem_univ _⟩)
        (fun j₁ _ j₂ _ h => e.injective h)
        (fun r hr => ⟨e.symm r, Finset.mem_erase.mpr ⟨fun h =>
          (Finset.mem_erase.mp hr).1 (by simpa [r₀] using congr_arg e h), Finset.mem_univ _⟩,
          by simp⟩)
        (fun j _ => ?_)
      congr 2
      have harg : φ m + φ j = x₀ + (((0 + (e j : ℤ) : ℤ) : ℝ) * α) := by
        dsimp only [φ, x₀, r₀]; push_cast; ring
      rw [harg]
    rw [hrew]
    let f : Fin q → ℝ := fun r => 2 * |Real.sin (Real.pi * (x₀ + (((0 + (r : ℤ) : ℤ) : ℝ) * α)))|
    have hf_le2 : ∀ r, f r ≤ 2 := fun r => by
      dsimp only [f]; linarith
        [Real.abs_sin_le_one (Real.pi * (x₀ + (((0 + (r : ℤ) : ℤ) : ℝ) * α)))]
    have hf_nn : ∀ r, 0 ≤ f r := fun r => by dsimp only [f]; positivity
    have hne_q : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨r_min, _, hr_min⟩ := Finset.exists_min_image Finset.univ
      (fun r : Fin q => distToInt (x₀ + (((0 + (r : ℤ) : ℤ) : ℝ) * α))) hne_q
    have hrest := prod_two_sin_consec_block_ge hα hn hq x₀ 0 r_min (fun r =>
      hr_min r (Finset.mem_univ r))
    have hmin_ge : 4 * δ_min ≤ f r_min := by
      have h1 := hδ r₀ r_min
      have harg : 2 * θ + (((2 * a₀ + (r₀ : ℤ) + (r_min : ℤ) + (k : ℤ) - 1 : ℤ) : ℝ) * α) =
          x₀ + (((0 + (r_min : ℤ) : ℤ) : ℝ) * α) := by dsimp only [x₀]; push_cast; ring
      rw [harg] at h1
      have h4 := four_mul_distToInt_le_two_abs_sin (x₀ + (((0 + (r_min : ℤ) : ℤ) : ℝ) * α))
      dsimp only [f]; linarith
    have hfull : (1 / (64 * (q : ℝ) ^ 5)) * (4 * δ_min) ≤ ∏ r : Fin q, f r := by
      conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r_min), mul_comm]
      exact mul_le_mul hrest hmin_ge (by positivity) (Finset.prod_nonneg fun _ _ => hf_nn _)
    have hto_erase : (1 / 2 : ℝ) * (∏ r : Fin q, f r) ≤
        ∏ r ∈ (Finset.univ : Finset (Fin q)).erase r₀, f r := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀)]
      have hnn := Finset.prod_nonneg (s :=
        (Finset.univ : Finset (Fin q)).erase r₀) fun r _ => hf_nn r
      nlinarith [hf_le2 r₀]
    calc (1 / (64 * (q : ℝ) ^ 5)) * (2 * δ_min)
        = (1 / 2 : ℝ) * ((1 / (64 * (q : ℝ) ^ 5)) * (4 * δ_min)) := by ring
      _ ≤ (1 / 2 : ℝ) * (∏ r : Fin q, f r) := mul_le_mul_of_nonneg_left hfull (by norm_num)
      _ ≤ ∏ r ∈ (Finset.univ : Finset (Fin q)).erase r₀, f r := hto_erase
  have hkq_cast : (k : ℝ) + 1 = (q : ℝ) := by exact_mod_cast hk1
  rw [hkq_cast] at hm
  refine le_trans ?_ hm
  have hprod_ge :=
    mul_le_mul hdiff_ge hsum_ge (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
  have hmul := mul_le_mul_of_nonneg_left hprod_ge (by positivity : 0 ≤ |coupling| ^ k / (q : ℝ))
  have hlhs : ((1 / (q : ℝ)) * (1 / (64 * (q : ℝ) ^ 5)) ^ 2 * (2 * δ_min)) * |coupling| ^ k =
      |coupling| ^ k / (q : ℝ) *
        ((1 / (64 * (q : ℝ) ^ 5)) * ((1 / (64 * (q : ℝ) ^ 5)) * (2 * δ_min))) := by
    ring
  rw [hlhs, mul_assoc]
  exact hmul

/-- **Lagrange Good-Box Lemma 2 (Split single block `I_0 ∪ I_z`, ZERO `q_{n+1}` loss!):**
given ANY `q` sites `s : Fin q → ℤ` covering a complete residue system mod `q` with
`|s r - z₀| ≤ (q_{n+1} - 1) / 4` (so `|s r₁ - s r₂| ≤ (q_{n+1} - 1) / 2` — we require
`|s r - z₀| ≤ (q_{n+1} - 1) / 8` so both `s r - s r₀` and `s r` stay within `(q_{n+1} - 1) / 4`),
and `δ_min ≤ distToInt (2 θ + (s r₁ + s r₂ + q - 2) α)`, some `r₀ : Fin q` gives a large
`(q - 1)`-step Dirichlet determinant at `x₁ = s r₀`. -/
private theorem exists_split_single_block_good_box {α coupling θ E : ℝ} (hα : Irrational α)
    (n : ℕ) (hq : 8 ≤ bestApproxDenom hα n) (z₀ : ℤ) (s : Fin (bestApproxDenom hα n) → ℤ)
    (hres : Function.Injective fun r : Fin (bestApproxDenom hα n) =>
      ((s r - z₀) % (bestApproxDenom hα n : ℤ)).toNat)
    (hclose : ∀ r : Fin (bestApproxDenom hα n),
      |(s r : ℝ) - (z₀ : ℝ)| ≤ ((bestApproxDenom hα (n + 1) : ℝ) - 1) / 8)
    {δ_min : ℝ} (hδ0 : 0 ≤ δ_min)
    (hδ : ∀ r₁ r₂ : Fin (bestApproxDenom hα n),
      δ_min ≤ distToInt
        (2 * θ + (((s r₁ + s r₂ + ((bestApproxDenom hα n - 1 : ℕ) : ℤ) - 1 : ℤ) : ℝ) * α))) :
    ∃ r₀ : Fin (bestApproxDenom hα n),
      ((1 / (bestApproxDenom hα n : ℝ)) * (1 / (64 * (bestApproxDenom hα n : ℝ) ^ 5)) ^ 2 *
          (2 * δ_min)) * |coupling| ^ (bestApproxDenom hα n - 1) ≤
        |dirichletDet α coupling (θ + ((s r₀ : ℝ) * α)) E (bestApproxDenom hα n - 1)| := by
  let q := bestApproxDenom hα n
  set k : ℕ := q - 1
  have hk1 : k + 1 = q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqZ_pos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr (by omega)
  let e : Fin (k + 1) ≃ Fin q := finCongr hk1
  let φ : Fin (k + 1) → ℝ := fun j => θ + ((s (e j) : ℝ) + ((k : ℝ) - 1) / 2) * α
  obtain ⟨m, hm⟩ := exists_large_dirichletDet_lagrange α coupling E k φ
  set r₀ : Fin q := e m
  refine ⟨r₀, ?_⟩
  have hphase_eq : φ m - ((k : ℝ) - 1) / 2 * α = θ + ((s r₀ : ℝ) * α) := by
    dsimp only [φ, r₀]; ring
  rw [hphase_eq] at hm
  have hdiff_ge : 1 / (64 * (q : ℝ) ^ 5) ≤
      ∏ j ∈ Finset.univ.erase m, 2 * |Real.sin (Real.pi * (φ m - φ j))| := by
    have hrew : (∏ j ∈ Finset.univ.erase m, 2 * |Real.sin (Real.pi * (φ m - φ j))|) =
        ∏ r ∈ (Finset.univ : Finset (Fin q)).erase r₀,
          2 * |Real.sin (Real.pi * ((-(s r₀ : ℝ) * α) + ((s r : ℝ) * α)))| := by
      refine Finset.prod_bij (fun j _ => e j)
        (fun j hj => Finset.mem_erase.mpr ⟨fun h =>
          (Finset.mem_erase.mp hj).1 (e.injective h), Finset.mem_univ _⟩)
        (fun j₁ _ j₂ _ h => e.injective h)
        (fun r hr => ⟨e.symm r, Finset.mem_erase.mpr ⟨fun h =>
          (Finset.mem_erase.mp hr).1 (by simpa [r₀] using congr_arg e h), Finset.mem_univ _⟩,
          by simp⟩)
        (fun j _ => ?_)
      have harg : Real.pi * (φ m - φ j) = -(Real.pi * ((-(s r₀ : ℝ) * α) + ((s (e j) : ℝ) * α))) :=
        by
        dsimp only [φ, r₀]; ring
      rw [harg, Real.sin_neg, abs_neg]
    rw [hrew]
    refine prod_two_sin_block_ge hα n hq (-(s r₀ : ℝ) * α) z₀ s hres
      (((bestApproxDenom hα (n + 1) : ℝ) - 1) / 8) hclose
      (by
        have hq1_sub : (0 : ℝ) ≤ (bestApproxDenom hα (n + 1) : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (bestApproxDenom hα (n + 1) : ℝ) :=
            Nat.one_le_cast.mpr (bestApproxDenom_pos hα (n + 1))
          linarith
        linarith)
      r₀ fun r => ?_
    have h0 : -(s r₀ : ℝ) * α + ((s r₀ : ℝ) * α) = 0 := by ring
    rw [h0, (distToInt_eq_zero_iff 0).mpr ⟨0, by simp⟩]
    exact distToInt_nonneg _
  have hsum_ge : (1 / (64 * (q : ℝ) ^ 5)) * (2 * δ_min) ≤
      ∏ j ∈ Finset.univ.erase m, 2 * |Real.sin (Real.pi * (φ m + φ j))| := by
    set x₀ : ℝ := 2 * θ + (((s r₀ + (k : ℤ) - 1 : ℤ) : ℝ) * α)
    have hrew : (∏ j ∈ Finset.univ.erase m, 2 * |Real.sin (Real.pi * (φ m + φ j))|) =
        ∏ r ∈ (Finset.univ : Finset (Fin q)).erase r₀,
          2 * |Real.sin (Real.pi * (x₀ + ((s r : ℝ) * α)))| := by
      refine Finset.prod_bij (fun j _ => e j)
        (fun j hj => Finset.mem_erase.mpr ⟨fun h =>
          (Finset.mem_erase.mp hj).1 (e.injective h), Finset.mem_univ _⟩)
        (fun j₁ _ j₂ _ h => e.injective h)
        (fun r hr => ⟨e.symm r, Finset.mem_erase.mpr ⟨fun h =>
          (Finset.mem_erase.mp hr).1 (by simpa [r₀] using congr_arg e h), Finset.mem_univ _⟩,
          by simp⟩)
        (fun j _ => ?_)
      congr 2
      have harg : φ m + φ j = x₀ + ((s (e j) : ℝ) * α) := by dsimp only [φ, x₀, r₀]; push_cast; ring
      rw [harg]
    rw [hrew]
    let f : Fin q → ℝ := fun r => 2 * |Real.sin (Real.pi * (x₀ + ((s r : ℝ) * α)))|
    have hf_le2 : ∀ r, f r ≤ 2 := fun r => by
      dsimp only [f]; linarith [Real.abs_sin_le_one (Real.pi * (x₀ + ((s r : ℝ) * α)))]
    have hf_nn : ∀ r, 0 ≤ f r := fun r => by dsimp only [f]; positivity
    have hne_q : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨r_min, _, hr_min⟩ := Finset.exists_min_image Finset.univ
      (fun r : Fin q => distToInt (x₀ + ((s r : ℝ) * α))) hne_q
    have hrest := prod_two_sin_block_ge hα n hq x₀ z₀ s hres
      (((bestApproxDenom hα (n + 1) : ℝ) - 1) / 8) hclose
      (by
        have hq1_sub : (0 : ℝ) ≤ (bestApproxDenom hα (n + 1) : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (bestApproxDenom hα (n + 1) : ℝ) :=
            Nat.one_le_cast.mpr (bestApproxDenom_pos hα (n + 1))
          linarith
        linarith)
      r_min (fun r => hr_min r (Finset.mem_univ r))
    have hmin_ge : 4 * δ_min ≤ f r_min := by
      have h1 := hδ r₀ r_min
      have harg : 2 * θ + (((s r₀ + s r_min + (k : ℤ) - 1 : ℤ) : ℝ) * α) =
          x₀ + ((s r_min : ℝ) * α) := by dsimp only [x₀]; push_cast; ring
      rw [harg] at h1
      have h4 := four_mul_distToInt_le_two_abs_sin (x₀ + ((s r_min : ℝ) * α))
      dsimp only [f]; linarith
    have hfull : (1 / (64 * (q : ℝ) ^ 5)) * (4 * δ_min) ≤ ∏ r : Fin q, f r := by
      conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r_min), mul_comm]
      exact mul_le_mul hrest hmin_ge (by positivity) (Finset.prod_nonneg fun _ _ => hf_nn _)
    have hto_erase : (1 / 2 : ℝ) * (∏ r : Fin q, f r) ≤
        ∏ r ∈ (Finset.univ : Finset (Fin q)).erase r₀, f r := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r₀)]
      have hnn := Finset.prod_nonneg (s :=
        (Finset.univ : Finset (Fin q)).erase r₀) fun r _ => hf_nn r
      nlinarith [hf_le2 r₀]
    calc (1 / (64 * (q : ℝ) ^ 5)) * (2 * δ_min)
        = (1 / 2 : ℝ) * ((1 / (64 * (q : ℝ) ^ 5)) * (4 * δ_min)) := by ring
      _ ≤ (1 / 2 : ℝ) * (∏ r : Fin q, f r) := mul_le_mul_of_nonneg_left hfull (by norm_num)
      _ ≤ ∏ r ∈ (Finset.univ : Finset (Fin q)).erase r₀, f r := hto_erase
  have hkq_cast : (k : ℝ) + 1 = (q : ℝ) := by exact_mod_cast hk1
  rw [hkq_cast] at hm
  refine le_trans ?_ hm
  have hprod_ge :=
    mul_le_mul hdiff_ge hsum_ge (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
  have hmul := mul_le_mul_of_nonneg_left hprod_ge (by positivity : 0 ≤ |coupling| ^ k / (q : ℝ))
  have hlhs : ((1 / (q : ℝ)) * (1 / (64 * (q : ℝ) ^ 5)) ^ 2 * (2 * δ_min)) * |coupling| ^ k =
      |coupling| ^ k / (q : ℝ) *
        ((1 / (64 * (q : ℝ) ^ 5)) * ((1 / (64 * (q : ℝ) ^ 5)) * (2 * δ_min))) := by
    ring
  rw [hlhs, mul_assoc]
  exact hmul

/-- **Lagrange Good-Box Lemma 3 (Multi-block with uniform sum-product lower bound, ZERO `q_{n+1}`
loss in `Π_+`):**
used in Case 1 resonant `m = 2` where `Π_-` loses ONLY 1 factor of `q_{n+1}` and `Π_+` loses ZERO!
-/
private theorem exists_multi_block_good_box_uniform {α coupling θ E : ℝ} (hα : Irrational α)
    (n : ℕ) (hq : 8 ≤ bestApproxDenom hα n) {m : ℕ} (hm : 1 ≤ m) (a₀ : ℤ) (b : Fin m → ℤ)
    (hb_inj : Function.Injective b)
    (hspan : ∀ i j : Fin m,
      |((b i - b j : ℤ) : ℝ)| * (bestApproxDenom hα n : ℝ) + (bestApproxDenom hα n : ℝ) ≤
        ((bestApproxDenom hα (n + 1) : ℝ) - 1) / 4)
    {δ_min : ℝ} (hδ0 : 0 ≤ δ_min)
    (hδ : ∀ (i₁ i₂ : Fin m) (r₁ r₂ : Fin (bestApproxDenom hα n)),
      δ_min ≤ distToInt (2 * θ + (((2 * a₀ + (b i₁ + b i₂) * (bestApproxDenom hα n : ℤ) +
        (r₁ : ℤ) + (r₂ : ℤ) + ((m * bestApproxDenom hα n - 1 : ℕ) : ℤ) - 1 : ℤ) : ℝ) * α))) :
    ∃ (i₀ : Fin m) (r₀ : Fin (bestApproxDenom hα n)),
      ((1 / (2 * (m : ℝ) * (bestApproxDenom hα n : ℝ))) *
          (1 / (64 * (bestApproxDenom hα n : ℝ) ^ 5)) ^ m *
          ((4 * δ_min) / (64 * (bestApproxDenom hα n : ℝ) ^ 5)) ^ m *
          (((m - 1 : ℕ) : ℝ) / (Real.exp 1 * (bestApproxDenom hα (n + 1) : ℝ))) ^ (m - 1)) *
        |coupling| ^ (m * bestApproxDenom hα n - 1) ≤
      |dirichletDet α coupling
        (θ + (((a₀ + b i₀ * (bestApproxDenom hα n : ℤ) + (r₀ : ℤ) : ℤ) : ℝ) * α)) E
        (m * bestApproxDenom hα n - 1)| := by
  set q := bestApproxDenom hα n
  set q1 := bestApproxDenom hα (n + 1)
  set k : ℕ := m * q - 1
  have hmq_pos : 1 ≤ m * q := Nat.mul_pos (by omega) (by omega)
  have hk1 : k + 1 = m * q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  let e : Fin (k + 1) ≃ Fin m × Fin q := (finCongr hk1).trans finProdFinEquiv.symm
  let φ : Fin (k + 1) → ℝ := fun j =>
    θ + ((a₀ : ℝ) + ((b (e j).1 : ℝ) * (q : ℝ)) + ((e j).2 : ℝ) + ((k : ℝ) - 1) / 2) * α
  obtain ⟨idx, hidx⟩ := exists_large_dirichletDet_lagrange α coupling E k φ
  set i₀ : Fin m := (e idx).1
  set r₀ : Fin q := (e idx).2
  refine ⟨i₀, r₀, ?_⟩
  have hphase_eq : φ idx - ((k : ℝ) - 1) / 2 * α =
      θ + (((a₀ + b i₀ * (q : ℤ) + (r₀ : ℤ) : ℤ) : ℝ) * α) := by
    dsimp only [φ, i₀, r₀]; push_cast; ring
  rw [hphase_eq] at hidx
  have hdiff_ge : (1 / (64 * (q : ℝ) ^ 5)) ^ m *
        (((m - 1 : ℕ) : ℝ) / (Real.exp 1 * (q1 : ℝ))) ^ (m - 1) ≤
      ∏ j ∈ Finset.univ.erase idx, 2 * |Real.sin (Real.pi * (φ idx - φ j))| := by
    have hrew : (∏ j ∈ Finset.univ.erase idx, 2 * |Real.sin (Real.pi * (φ idx - φ j))|) =
        ∏ p ∈ (Finset.univ : Finset (Fin m × Fin q)).erase (i₀, r₀),
          2 * |Real.sin
            (Real.pi * ((((b i₀ - b p.1) * (q : ℤ) + ((r₀ : ℤ) - (p.2 : ℤ)) : ℤ) : ℝ) * α))| := by
      refine Finset.prod_bij (fun j _ => e j)
        (fun j hj => Finset.mem_erase.mpr ⟨fun h =>
          (Finset.mem_erase.mp hj).1 (e.injective (by simpa [i₀, r₀] using h)), Finset.mem_univ _⟩)
        (fun j₁ _ j₂ _ h => e.injective h)
        (fun p hp => ⟨e.symm p, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hp).1 (by
          have := congr_arg e h; simp only [Equiv.apply_symm_apply] at this; exact this.trans
            (Prod.mk.eta.symm)), Finset.mem_univ _⟩, by simp⟩)
        (fun j _ => ?_)
      congr 3
      dsimp only [φ, i₀, r₀]; push_cast; ring
    rw [hrew]
    exact multi_block_diff_prod_ge hα n hq hm b hb_inj i₀ r₀ hspan
  have hsum_ge : (1 / 2 : ℝ) * ((4 * δ_min) / (64 * (q : ℝ) ^ 5)) ^ m ≤
      ∏ j ∈ Finset.univ.erase idx, 2 * |Real.sin (Real.pi * (φ idx + φ j))| := by
    set x₀ : ℝ := 2 * θ + (((2 * a₀ + b i₀ * (q : ℤ) + (r₀ : ℤ) + (k : ℤ) - 1 : ℤ) : ℝ) * α)
    have hrew : (∏ j ∈ Finset.univ.erase idx, 2 * |Real.sin (Real.pi * (φ idx + φ j))|) =
        ∏ p ∈ (Finset.univ : Finset (Fin m × Fin q)).erase (i₀, r₀),
          2 * |Real.sin (Real.pi * (x₀ + (((b p.1 * (q : ℤ) + (p.2 : ℤ) : ℤ) : ℝ) * α)))| := by
      refine Finset.prod_bij (fun j _ => e j)
        (fun j hj => Finset.mem_erase.mpr ⟨fun h =>
          (Finset.mem_erase.mp hj).1 (e.injective (by simpa [i₀, r₀] using h)), Finset.mem_univ _⟩)
        (fun j₁ _ j₂ _ h => e.injective h)
        (fun p hp => ⟨e.symm p, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hp).1 (by
          have := congr_arg e h; simp only [Equiv.apply_symm_apply] at this; exact this.trans
            (Prod.mk.eta.symm)), Finset.mem_univ _⟩, by simp⟩)
        (fun j _ => ?_)
      congr 3
      dsimp only [φ, x₀, i₀, r₀]; push_cast; ring
    rw [hrew]
    have hq1_ge : 4 * (q : ℝ) ≤ (q1 : ℝ) - 1 := by
      have h0 := hspan i₀ i₀
      simp only [sub_self, Int.cast_zero, abs_zero, zero_mul, zero_add] at h0
      linarith
    refine multi_block_sum_prod_ge_of_uniform_lb hα n hq b x₀ i₀ r₀ hq1_ge hδ0 fun i r => ?_
    have h1 := hδ i₀ i r₀ r
    have harg : 2 * θ +
      (((2 * a₀ + (b i₀ + b i) * (q : ℤ) + (r₀ : ℤ) + (r : ℤ) + (k : ℤ) - 1 : ℤ) : ℝ) * α) =
        x₀ + (((b i * (q : ℤ) + (r : ℤ) : ℤ) : ℝ) * α) := by dsimp only [x₀]; push_cast; ring
    rwa [← harg]
  have hkmq_cast : (k : ℝ) + 1 = (m : ℝ) * (q : ℝ) := by exact_mod_cast hk1
  rw [hkmq_cast] at hidx
  refine le_trans ?_ hidx
  have hprod_ge :=
    mul_le_mul hdiff_ge hsum_ge (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
  have hmul :=
    mul_le_mul_of_nonneg_left hprod_ge (by positivity : 0 ≤ |coupling| ^ k / ((m : ℝ) * (q : ℝ)))
  have hlhs : ((1 / (2 * (m : ℝ) * (q : ℝ))) * (1 / (64 * (q : ℝ) ^ 5)) ^ m *
        ((4 * δ_min) / (64 * (q : ℝ) ^ 5)) ^ m *
        (((m - 1 : ℕ) : ℝ) / (Real.exp 1 * (q1 : ℝ))) ^ (m - 1)) * |coupling| ^ k =
      |coupling| ^ k / ((m : ℝ) * (q : ℝ)) *
        (((1 / (64 * (q : ℝ) ^ 5)) ^ m * (((m - 1 : ℕ) : ℝ) / (Real.exp 1 * (q1 : ℝ))) ^ (m - 1)) *
          ((1 / 2 : ℝ) * ((4 * δ_min) / (64 * (q : ℝ) ^ 5)) ^ m)) := by ring
  rw [hlhs]; conv_rhs => rw [mul_assoc]
  exact hmul

/-- **Lagrange Good-Box Lemma 4 (Multi-block with Stirling sum-product lower bound):**
used in Case 2b (`m = 2 s` blocks, `q_{n+1} / (100 (n+1)^2) < y < q_{n+1} / 32`) where `δ_min` comes
from `IsGoodPhase` part 2 at level `n + 1` and only loses a SINGLE factor of `q_{n+1}`! -/
private theorem exists_multi_block_good_box_stirling {α coupling θ E : ℝ} (hα : Irrational α)
    (n : ℕ) (hq : 8 ≤ bestApproxDenom hα n) {m : ℕ} (hm : 1 ≤ m) (a₀ : ℤ) (b : Fin m → ℤ)
    (hb_inj : Function.Injective b)
    (hspan : ∀ i j : Fin m,
      |((b i - b j : ℤ) : ℝ)| * (bestApproxDenom hα n : ℝ) + (bestApproxDenom hα n : ℝ) ≤
        ((bestApproxDenom hα (n + 1) : ℝ) - 1) / 4)
    {δ_min : ℝ} (hδ0 : 0 ≤ δ_min)
    (hδ : ∀ (i₁ i₂ : Fin m) (r₁ r₂ : Fin (bestApproxDenom hα n)),
      δ_min ≤ distToInt (2 * θ + (((2 * a₀ + (b i₁ + b i₂) * (bestApproxDenom hα n : ℤ) +
        (r₁ : ℤ) + (r₂ : ℤ) + ((m * bestApproxDenom hα n - 1 : ℕ) : ℤ) - 1 : ℤ) : ℝ) * α))) :
    ∃ (i₀ : Fin m) (r₀ : Fin (bestApproxDenom hα n)),
      ((1 / ((m : ℝ) * (bestApproxDenom hα n : ℝ))) *
          (1 / (64 * (bestApproxDenom hα n : ℝ) ^ 5)) ^ (2 * m) * (2 * δ_min) *
          (((m - 1 : ℕ) : ℝ) / (2 * Real.exp 1 * (bestApproxDenom hα (n + 1) : ℝ))) ^
            (2 * (m - 1))) *
        |coupling| ^ (m * bestApproxDenom hα n - 1) ≤
      |dirichletDet α coupling
        (θ + (((a₀ + b i₀ * (bestApproxDenom hα n : ℤ) + (r₀ : ℤ) : ℤ) : ℝ) * α)) E
        (m * bestApproxDenom hα n - 1)| := by
  set q := bestApproxDenom hα n
  set q1 := bestApproxDenom hα (n + 1)
  set k : ℕ := m * q - 1
  have hmq_pos : 1 ≤ m * q := Nat.mul_pos (by omega) (by omega)
  have hk1 : k + 1 = m * q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq1_pos : (0 : ℝ) < (q1 : ℝ) :=
    Nat.cast_pos.mpr (by have := bestApproxDenom_strictMono hα n; omega)
  let e : Fin (k + 1) ≃ Fin m × Fin q := (finCongr hk1).trans finProdFinEquiv.symm
  let φ : Fin (k + 1) → ℝ := fun j =>
    θ + ((a₀ : ℝ) + ((b (e j).1 : ℝ) * (q : ℝ)) + ((e j).2 : ℝ) + ((k : ℝ) - 1) / 2) * α
  obtain ⟨idx, hidx⟩ := exists_large_dirichletDet_lagrange α coupling E k φ
  set i₀ : Fin m := (e idx).1
  set r₀ : Fin q := (e idx).2
  refine ⟨i₀, r₀, ?_⟩
  have hphase_eq : φ idx - ((k : ℝ) - 1) / 2 * α =
      θ + (((a₀ + b i₀ * (q : ℤ) + (r₀ : ℤ) : ℤ) : ℝ) * α) := by
    dsimp only [φ, i₀, r₀]; push_cast; ring
  rw [hphase_eq] at hidx
  have hdiff_ge : (1 / (64 * (q : ℝ) ^ 5)) ^ m *
        (((m - 1 : ℕ) : ℝ) / (2 * Real.exp 1 * (q1 : ℝ))) ^ (m - 1) ≤
      ∏ j ∈ Finset.univ.erase idx, 2 * |Real.sin (Real.pi * (φ idx - φ j))| := by
    have hrew : (∏ j ∈ Finset.univ.erase idx, 2 * |Real.sin (Real.pi * (φ idx - φ j))|) =
        ∏ p ∈ (Finset.univ : Finset (Fin m × Fin q)).erase (i₀, r₀),
          2 * |Real.sin
            (Real.pi * ((((b i₀ - b p.1) * (q : ℤ) + ((r₀ : ℤ) - (p.2 : ℤ)) : ℤ) : ℝ) * α))| := by
      refine Finset.prod_bij (fun j _ => e j)
        (fun j hj => Finset.mem_erase.mpr ⟨fun h =>
          (Finset.mem_erase.mp hj).1 (e.injective (by simpa [i₀, r₀] using h)), Finset.mem_univ _⟩)
        (fun j₁ _ j₂ _ h => e.injective h)
        (fun p hp => ⟨e.symm p, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hp).1 (by
          have := congr_arg e h; simp only [Equiv.apply_symm_apply] at this; exact this.trans
            (Prod.mk.eta.symm)), Finset.mem_univ _⟩, by simp⟩)
        (fun j _ => ?_)
      congr 3
      dsimp only [φ, i₀, r₀]; push_cast; ring
    rw [hrew]
    refine le_trans ?_ (multi_block_diff_prod_ge hα n hq hm b hb_inj i₀ r₀ hspan)
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ (m - 1)) (by positivity)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (by nlinarith [Real.exp_pos 1])
  have hsum_ge : (1 / (64 * (q : ℝ) ^ 5)) ^ m * (2 * δ_min) *
        (((m - 1 : ℕ) : ℝ) / (2 * Real.exp 1 * (q1 : ℝ))) ^ (m - 1) ≤
      ∏ j ∈ Finset.univ.erase idx, 2 * |Real.sin (Real.pi * (φ idx + φ j))| := by
    set x₀ : ℝ := 2 * θ + (((2 * a₀ + b i₀ * (q : ℤ) + (r₀ : ℤ) + (k : ℤ) - 1 : ℤ) : ℝ) * α)
    have hrew : (∏ j ∈ Finset.univ.erase idx, 2 * |Real.sin (Real.pi * (φ idx + φ j))|) =
        ∏ p ∈ (Finset.univ : Finset (Fin m × Fin q)).erase (i₀, r₀),
          2 * |Real.sin (Real.pi * (x₀ + (((b p.1 * (q : ℤ) + (p.2 : ℤ) : ℤ) : ℝ) * α)))| := by
      refine Finset.prod_bij (fun j _ => e j)
        (fun j hj => Finset.mem_erase.mpr ⟨fun h =>
          (Finset.mem_erase.mp hj).1 (e.injective (by simpa [i₀, r₀] using h)), Finset.mem_univ _⟩)
        (fun j₁ _ j₂ _ h => e.injective h)
        (fun p hp => ⟨e.symm p, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hp).1 (by
          have := congr_arg e h; simp only [Equiv.apply_symm_apply] at this; exact this.trans
            (Prod.mk.eta.symm)), Finset.mem_univ _⟩, by simp⟩)
        (fun j _ => ?_)
      congr 3
      dsimp only [φ, x₀, i₀, r₀]; push_cast; ring
    rw [hrew]
    refine multi_block_sum_prod_ge hα n hq hm b hb_inj x₀ i₀ r₀ hspan hδ0 fun i r => ?_
    have h1 := hδ i₀ i r₀ r
    have harg : 2 * θ +
      (((2 * a₀ + (b i₀ + b i) * (q : ℤ) + (r₀ : ℤ) + (r : ℤ) + (k : ℤ) - 1 : ℤ) : ℝ) * α) =
        x₀ + (((b i * (q : ℤ) + (r : ℤ) : ℤ) : ℝ) * α) := by dsimp only [x₀]; push_cast; ring
    rwa [← harg]
  have hkmq_cast : (k : ℝ) + 1 = (m : ℝ) * (q : ℝ) := by exact_mod_cast hk1
  rw [hkmq_cast] at hidx
  refine le_trans ?_ hidx
  have hprod_ge :=
    mul_le_mul hdiff_ge hsum_ge (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
  have hmul :=
    mul_le_mul_of_nonneg_left hprod_ge (by positivity : 0 ≤ |coupling| ^ k / ((m : ℝ) * (q : ℝ)))
  have hlhs : ((1 / ((m : ℝ) * (q : ℝ))) * (1 / (64 * (q : ℝ) ^ 5)) ^ (2 * m) * (2 * δ_min) *
        (((m - 1 : ℕ) : ℝ) / (2 * Real.exp 1 * (q1 : ℝ))) ^ (2 * (m - 1))) * |coupling| ^ k =
      |coupling| ^ k / ((m : ℝ) * (q : ℝ)) *
        (((1 / (64 * (q : ℝ) ^ 5)) ^ m *
          (((m - 1 : ℕ) : ℝ) / (2 * Real.exp 1 * (q1 : ℝ))) ^ (m - 1)) *
          ((1 / (64 * (q : ℝ) ^ 5)) ^ m * (2 * δ_min) *
            (((m - 1 : ℕ) : ℝ) / (2 * Real.exp 1 * (q1 : ℝ))) ^ (m - 1))) := by
    rw [show 2 * m = m + m by ring, show 2 * (m - 1) = (m - 1) + (m - 1) by ring, pow_add, pow_add]
    ring
  rw [hlhs]; conv_rhs => rw [mul_assoc]
  exact hmul

/-- **Non-resonant split-block decay step (works for ANY `z : ℤ`, ZERO `q_{n+1}` loss!):**
given `q := q_n ≥ 128`, `h_cut : ℕ` (`1 ≤ h_cut`, `2 * h_cut < q`), any `z : ℤ` whose remainder
`r := z % q` lies in `[q - 2 * h_cut, 2 * h_cut]` (non-resonant at depth `q / 2 - h_cut`),
assuming `(|z / q| + 2) * q ≤ (q_{n+1} - 1) / 8`, `δ_min` lower-bounds `distToInt (2 θ + K α)`
for `|K| ≤ 2 * (|z / q| + 3) * q`, and `0` is ruled out by `u 0 ≠ 0` + polynomial growth,
there exists `w : ℤ` with `|w - z| ≤ q` and
`‖u z‖ ≤ (2 * C_det / M_fac) * exp (-L * (q / 2 - h_cut - 2) + ε * q) * ‖u w‖`! -/
private theorem nonres_split_step {α coupling θ E : ℝ} (hα : Irrational α)
    {u : ℤ → ℂ} (hu : IsAMSolution α coupling θ E u) (hc1 : 1 ≤ |coupling|)
    {C_det ε C_u : ℝ} {d_u : ℕ} (hC_pos : 0 < C_det) (hε_pos : 0 < ε) (hCu_pos : 0 < C_u)
    (hdet_up : ∀ (j : ℕ) (x : ℝ),
      |dirichletDet α coupling x E j| ≤ C_det * Real.exp ((Real.log |coupling| + ε) * (j : ℝ)))
    (hpoly : ∀ x : ℤ, ‖u x‖ ≤ C_u * (1 + |(x : ℝ)|) ^ d_u)
    (n : ℕ) (hq : 128 ≤ bestApproxDenom hα n) (h_cut : ℕ)
    (hh_lo : 1 ≤ h_cut) (hh_hi : 2 * h_cut + 8 ≤ bestApproxDenom hα n)
    (z : ℤ)
    (hr_lo : (bestApproxDenom hα n : ℤ) - 2 * (h_cut : ℤ) ≤ z % (bestApproxDenom hα n : ℤ))
    (hr_hi : z % (bestApproxDenom hα n : ℤ) ≤ 2 * (h_cut : ℤ))
    (hspan_z : ((|z / (bestApproxDenom hα n : ℤ)| + 2 : ℤ) : ℝ) * (bestApproxDenom hα n : ℝ) ≤
      ((bestApproxDenom hα (n + 1) : ℝ) - 1) / 8)
    {δ_min : ℝ} (hδ_pos : 0 < δ_min)
    (hδ : ∀ K : ℤ, |K| ≤ 2 * ((|z / (bestApproxDenom hα n : ℤ)| + 3) * (bestApproxDenom hα n : ℤ)) →
      δ_min ≤ distToInt (2 * θ + (K : ℝ) * α))
    (h0_contra :
      let q := bestApproxDenom hα n
      let M_fac : ℝ := (1 / (q : ℝ)) * (1 / (64 * (q : ℝ) ^ 5)) ^ 2 * (2 * δ_min)
      (2 * C_det / M_fac) *
        Real.exp (-Real.log |coupling| * (((q / 2 - h_cut - 2 : ℕ) : ℝ)) + ε * ((q - 1 : ℕ) : ℝ)) *
        (C_u * (1 + (q : ℝ)) ^ d_u) < ‖u 0‖) :
    ∃ w : ℤ, |w - z| ≤ (bestApproxDenom hα n : ℤ) ∧
      ‖u z‖ ≤
        (2 * C_det /
          ((1 / (bestApproxDenom hα n : ℝ)) *
            (1 / (64 * (bestApproxDenom hα n : ℝ) ^ 5)) ^ 2 * (2 * δ_min))) *
        Real.exp (-Real.log |coupling| * (((bestApproxDenom hα n / 2 - h_cut - 2 : ℕ) : ℝ)) +
          ε * ((bestApproxDenom hα n - 1 : ℕ) : ℝ)) * ‖u w‖ := by
  set q := bestApproxDenom hα n
  set k : ℕ := q - 1
  set ℓ : ℤ := z / (q : ℤ)
  set rem : ℤ := z % (q : ℤ)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqZ_pos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr (by omega)
  have hz_eq : (q : ℤ) * ℓ + rem = z := Int.mul_ediv_add_emod z (q : ℤ)
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg z hqZ_pos.ne'
  have hrem_lt : rem < (q : ℤ) := Int.emod_lt_of_pos z hqZ_pos
  set half : ℤ := (((q - 1) / 2 : ℕ) : ℤ)
  set z₀ : ℤ := -(h_cut : ℤ) - half
  let s : Fin q → ℤ := fun j =>
    if (j : ℕ) < 2 * h_cut then ((j : ℤ) - (h_cut : ℤ)) - half
    else ℓ * (q : ℤ) + ((j : ℤ) - (h_cut : ℤ)) - half
  set M_fac : ℝ := (1 / (q : ℝ)) * (1 / (64 * (q : ℝ) ^ 5)) ^ 2 * (2 * δ_min)
  have hM_pos : 0 < M_fac := by positivity
  have hres : Function.Injective fun r : Fin q => ((s r - z₀) % (q : ℤ)).toNat := by
    intro r₁ r₂ hEq
    have hmod_r : ∀ r : Fin q, ((s r - z₀) % (q : ℤ)).toNat = (r : ℕ) := by
      intro r
      have hlt : (r : ℤ) < (q : ℤ) := by exact_mod_cast r.isLt
      dsimp only [s, z₀]
      split_ifs
      · have h1 : ((r : ℤ) - (h_cut : ℤ)) - half - (-(h_cut : ℤ) - half) = (r : ℤ) := by ring
        rw [h1, Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt]; exact Int.toNat_natCast _
      · have h1 : ℓ * (q : ℤ) + ((r : ℤ) - (h_cut : ℤ)) - half - (-(h_cut : ℤ) - half) =
            (r : ℤ) + ℓ * (q : ℤ) := by ring
        rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (Int.natCast_nonneg _) hlt]
        exact Int.toNat_natCast _
    dsimp only at hEq; rw [hmod_r r₁, hmod_r r₂] at hEq
    exact Fin.ext hEq
  have hclose : ∀ r : Fin q, |(s r : ℝ) - (z₀ : ℝ)| ≤ ((bestApproxDenom hα (n + 1) : ℝ) - 1) / 8 :=
    by
    intro r
    have hZ : |s r - z₀| ≤ (|ℓ| + 2) * (q : ℤ) := by
      dsimp only [s, z₀]
      split_ifs
      · have h1 : ((r : ℤ) - (h_cut : ℤ)) - half - (-(h_cut : ℤ) - half) = (r : ℤ) := by ring
        rw [h1, abs_of_nonneg (Int.natCast_nonneg _)]
        have : (r : ℤ) < (q : ℤ) := by exact_mod_cast r.isLt
        have : 0 ≤ |ℓ| := abs_nonneg _
        nlinarith
      · have h1 : ℓ * (q : ℤ) + ((r : ℤ) - (h_cut : ℤ)) - half - (-(h_cut : ℤ) - half) =
            ℓ * (q : ℤ) + (r : ℤ) := by ring
        rw [h1]
        have htri := abs_add_le (ℓ * (q : ℤ)) (r : ℤ)
        rw [abs_mul, abs_of_pos hqZ_pos, abs_of_nonneg (Int.natCast_nonneg _)] at htri
        have : (r : ℤ) < (q : ℤ) := by exact_mod_cast r.isLt
        linarith
    have hR : |(s r : ℝ) - (z₀ : ℝ)| ≤ ((|ℓ| + 2 : ℤ) : ℝ) * (q : ℝ) := by
      have : (((s r - z₀ : ℤ) : ℝ)) = (s r : ℝ) - (z₀ : ℝ) := by push_cast; ring
      rw [← this, ← Int.cast_abs]
      exact_mod_cast hZ
    exact hR.trans hspan_z
  have hδ_s : ∀ r₁ r₂ : Fin q,
      δ_min ≤ distToInt (2 * θ + (((s r₁ + s r₂ + (k : ℤ) - 1 : ℤ) : ℝ) * α)) := by
    intro r₁ r₂
    refine hδ (s r₁ + s r₂ + (k : ℤ) - 1) ?_
    have hsr : ∀ r : Fin q, |s r| ≤ (|ℓ| + 2) * (q : ℤ) := fun r => by
      dsimp only [s]
      split_ifs
      · rw [abs_le]; constructor <;>
          (have hr_lt : (r : ℤ) < (q : ℤ) := by exact_mod_cast r.isLt
           have hℓ_nn : 0 ≤ |ℓ| := abs_nonneg ℓ
           have hhc : (h_cut : ℤ) ≤ (q : ℤ) := by omega
           have hhf : half ≤ (q : ℤ) := by omega
           have hhf0 : 0 ≤ half := by omega
           nlinarith only [hr_lt, hℓ_nn, hhc, hhf, hhf0, hqZ_pos])
      · have h1 : ℓ * (q : ℤ) + ((r : ℤ) - (h_cut : ℤ)) - half =
            ℓ * (q : ℤ) + ((r : ℤ) - (h_cut : ℤ) - half) := by ring
        rw [h1]
        have htri := abs_add_le (ℓ * (q : ℤ)) ((r : ℤ) - (h_cut : ℤ) - half)
        rw [abs_mul, abs_of_pos hqZ_pos] at htri
        have h2 : |(r : ℤ) - (h_cut : ℤ) - half| ≤ 2 * (q : ℤ) := by
          rw [abs_le]; constructor <;> (have := r.isLt; omega)
        linarith
    have h1 := hsr r₁; have h2 := hsr r₂
    have htri1 := abs_add_le (s r₁ + s r₂) ((k : ℤ) - 1)
    have htri2 := abs_add_le (s r₁) (s r₂)
    have hk_abs : |(k : ℤ) - 1| ≤ (q : ℤ) := by rw [abs_of_nonneg (by omega)]; omega
    have hassoc : s r₁ + s r₂ + (k : ℤ) - 1 = s r₁ + s r₂ + ((k : ℤ) - 1) := by ring
    rw [hassoc]; linarith only [h1, h2, htri1, htri2, hk_abs, hqZ_pos]
  obtain ⟨r₀, hr₀⟩ :=
    exists_split_single_block_good_box hα n (by omega) z₀ s hres hclose hδ_pos.le hδ_s
  have hL0 : 0 ≤ Real.log |coupling| := Real.log_nonneg hc1
  -- Rule out `(r₀ : ℕ) < 2 * h_cut` using `h0_contra`!
  have hr₀_ge : 2 * h_cut ≤ (r₀ : ℕ) := by
    by_contra hlt
    push Not at hlt
    have hs_eq : s r₀ = ((r₀ : ℤ) - (h_cut : ℤ)) - half := by dsimp only [s]; simp [hlt]
    have hx₁ : s r₀ ≤ 0 := by rw [hs_eq]; omega
    have hx₂ : 0 ≤ s r₀ + (k : ℤ) - 1 := by rw [hs_eq]; omega
    obtain ⟨w, hw_end, hw_dist, hw_bd⟩ := poisson_box_decay_step hu hc1 hC_pos hε_pos hdet_up
      (by omega : 1 ≤ k) hx₁ hx₂ hM_pos hr₀
    have hmarg : q / 2 - h_cut - 2 ≤ min (0 - s r₀).toNat (s r₀ + (k : ℤ) - 1 - 0).toNat := by
      rw [hs_eq]; omega
    have hw_abs : |(w : ℝ)| ≤ (q : ℝ) := by
      have hwZ : |w| ≤ (q : ℤ) := by
        rcases hw_end with rfl | rfl <;> (rw [hs_eq, abs_le]; constructor <;> omega)
      rw [← Int.cast_abs]; exact_mod_cast hwZ
    have huw : ‖u w‖ ≤ C_u * (1 + (q : ℝ)) ^ d_u :=
      (hpoly w).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) d_u) hCu_pos.le)
    have hexp_le :
        Real.exp (-Real.log |coupling| *
          ((min (0 - s r₀).toNat (s r₀ + (k : ℤ) - 1 - 0).toNat : ℕ) : ℝ) +
          ε * (k : ℝ)) ≤
        Real.exp (-Real.log |coupling| * (((q / 2 - h_cut - 2 : ℕ) : ℝ)) + ε * (k : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hmR : ((q / 2 - h_cut - 2 : ℕ) : ℝ) ≤
          ((min (0 - s r₀).toNat (s r₀ + (k : ℤ) - 1 - 0).toNat : ℕ) : ℝ) := Nat.cast_le.mpr hmarg
      nlinarith [hL0]
    have hcontra : ‖u 0‖ ≤ (2 * C_det / M_fac) *
        Real.exp (-Real.log |coupling| * (((q / 2 - h_cut - 2 : ℕ) : ℝ)) + ε * (k : ℝ)) *
        (C_u * (1 + (q : ℝ)) ^ d_u) := by
      refine hw_bd.trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity)) huw (norm_nonneg _)
        (by positivity)
    linarith [h0_contra]
  -- Hence `2 * h_cut ≤ r₀`, so `z` lies in `[s r₀, s r₀ + k - 1]` with margin `≥ q / 2 - h_cut -
  -- 2`!
  have hs_eq : s r₀ = ℓ * (q : ℤ) + ((r₀ : ℤ) - (h_cut : ℤ)) - half := by
    dsimp only [s]; simp [not_lt.mpr hr₀_ge]
  have hqℓ_comm : (q : ℤ) * ℓ = ℓ * (q : ℤ) := mul_comm _ _
  have hx₁ : s r₀ ≤ z := by rw [hs_eq]; have := r₀.isLt; omega
  have hx₂ : z ≤ s r₀ + (k : ℤ) - 1 := by rw [hs_eq]; have := r₀.isLt; omega
  obtain ⟨w, _, hw_dist, hw_bd⟩ := poisson_box_decay_step hu hc1 hC_pos hε_pos hdet_up
    (by omega : 1 ≤ k) hx₁ hx₂ hM_pos hr₀
  have hmarg : q / 2 - h_cut - 2 ≤ min (z - s r₀).toNat (s r₀ + (k : ℤ) - 1 - z).toNat := by
    rw [hs_eq]; have := r₀.isLt; omega
  have hexp_le :
      Real.exp (-Real.log |coupling| *
        ((min (z - s r₀).toNat (s r₀ + (k : ℤ) - 1 - z).toNat : ℕ) : ℝ) +
        ε * (k : ℝ)) ≤
      Real.exp (-Real.log |coupling| * (((q / 2 - h_cut - 2 : ℕ) : ℝ)) + ε * (k : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hmR : ((q / 2 - h_cut - 2 : ℕ) : ℝ) ≤
        ((min (z - s r₀).toNat (s r₀ + (k : ℤ) - 1 - z).toNat : ℕ) : ℝ) := Nat.cast_le.mpr hmarg
    nlinarith [hL0]
  refine ⟨w, hw_dist.trans (by omega), hw_bd.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    (norm_nonneg _)

/-- **Resonant two-block decay step (`m = 2`, ZERO `q_{n+1}` loss in `Π_+`, boundary non-resonant
boost):**
for `q := q_n ≥ 128`, `ℓ ≠ 0`, `|z - ℓ * q| ≤ q / 32`, `(|ℓ| + 4) * q ≤ (q_{n+1} - 1) / 8`,
and uniform `δ_min` for `|K| ≤ 2 * (|ℓ| + 5) * q`, we obtain `w : ℤ` with `|w - z| ≤ 3 * q` and
`‖u z‖ ≤ (2 * C_det / M_fac2) * exp (-L * (15 q / 32 - 4) + ε * (2 q - 1)) * max (exp (-L * (q /
8))) ρ_boost * ‖u w‖`
where `ρ_boost` is the deep non-resonant (`h_cut = 3 q / 8`) 1-block decay factor! -/
private theorem resonant_two_block_step {α coupling θ E : ℝ} (hα : Irrational α)
    {u : ℤ → ℂ} (hu : IsAMSolution α coupling θ E u) (hc1 : 1 ≤ |coupling|)
    {C_det ε C_u : ℝ} {d_u : ℕ} (hC_pos : 0 < C_det) (hε_pos : 0 < ε) (hCu_pos : 0 < C_u)
    (hdet_up : ∀ (j : ℕ) (x : ℝ),
      |dirichletDet α coupling x E j| ≤ C_det * Real.exp ((Real.log |coupling| + ε) * (j : ℝ)))
    (hpoly : ∀ x : ℤ, ‖u x‖ ≤ C_u * (1 + |(x : ℝ)|) ^ d_u)
    (n : ℕ) (hq : 128 ≤ bestApproxDenom hα n) (z ℓ : ℤ) (hℓ_ne : ℓ ≠ 0)
    (hz_res : |z - ℓ * (bestApproxDenom hα n : ℤ)| ≤ (bestApproxDenom hα n / 32 : ℕ))
    (hspan_ℓ : ((|ℓ| + 5 : ℤ) : ℝ) * (bestApproxDenom hα n : ℝ) ≤
      ((bestApproxDenom hα (n + 1) : ℝ) - 1) / 8)
    {δ_min : ℝ} (hδ_pos : 0 < δ_min)
    (hδ : ∀ K : ℤ, |K| ≤ 2 * ((|ℓ| + 6) * (bestApproxDenom hα n : ℤ)) →
      δ_min ≤ distToInt (2 * θ + (K : ℝ) * α))
    (h0_nonres :
      let q := bestApproxDenom hα n
      let M_fac1 : ℝ := (1 / (q : ℝ)) * (1 / (64 * (q : ℝ) ^ 5)) ^ 2 * (2 * δ_min)
      (2 * C_det / M_fac1) *
        Real.exp (-Real.log |coupling| * (((q / 2 - (3 * q / 8) - 2 : ℕ) : ℝ)) +
          ε * ((q - 1 : ℕ) : ℝ)) * (C_u * (1 + (q : ℝ)) ^ d_u) < ‖u 0‖)
    (h0_res :
      let q := bestApproxDenom hα n
      let q1 := bestApproxDenom hα (n + 1)
      let M_fac1 : ℝ := (1 / (q : ℝ)) * (1 / (64 * (q : ℝ) ^ 5)) ^ 2 * (2 * δ_min)
      let M_fac2 : ℝ := (1 / (4 * (q : ℝ))) * (1 / (64 * (q : ℝ) ^ 5)) ^ 2 *
        ((4 * δ_min) / (64 * (q : ℝ) ^ 5)) ^ 2 * (1 / (Real.exp 1 * (q1 : ℝ)))
      let ρ_boost : ℝ := (2 * C_det / M_fac1) *
        Real.exp (-Real.log |coupling| * (((q / 2 - (3 * q / 8) - 2 : ℕ) : ℝ)) +
          ε * ((q - 1 : ℕ) : ℝ))
      (2 * C_det / M_fac2) *
        Real.exp (-Real.log |coupling| * (((15 * q / 32 - 4 : ℕ) : ℝ)) +
          ε * ((2 * q - 1 : ℕ) : ℝ)) *
        max (Real.exp (-Real.log |coupling| * ((q / 8 : ℕ) : ℝ))) ρ_boost *
        (C_u * (1 + 3 * (q : ℝ)) ^ d_u) < ‖u 0‖) :
    let q := bestApproxDenom hα n
    let q1 := bestApproxDenom hα (n + 1)
    let M_fac1 : ℝ := (1 / (q : ℝ)) * (1 / (64 * (q : ℝ) ^ 5)) ^ 2 * (2 * δ_min)
    let M_fac2 : ℝ := (1 / (4 * (q : ℝ))) * (1 / (64 * (q : ℝ) ^ 5)) ^ 2 *
      ((4 * δ_min) / (64 * (q : ℝ) ^ 5)) ^ 2 * (1 / (Real.exp 1 * (q1 : ℝ)))
    let ρ_boost : ℝ := (2 * C_det / M_fac1) *
      Real.exp (-Real.log |coupling| * (((q / 2 - (3 * q / 8) - 2 : ℕ) : ℝ)) +
        ε * ((q - 1 : ℕ) : ℝ))
    ∃ w : ℤ, |w - z| ≤ 3 * (q : ℤ) ∧
      ‖u z‖ ≤ (2 * C_det / M_fac2) *
        Real.exp (-Real.log |coupling| * (((15 * q / 32 - 4 : ℕ) : ℝ)) +
          ε * ((2 * q - 1 : ℕ) : ℝ)) *
        max (Real.exp (-Real.log |coupling| * ((q / 8 : ℕ) : ℝ))) ρ_boost * ‖u w‖ := by
  set q := bestApproxDenom hα n
  set q1 := bestApproxDenom hα (n + 1)
  set L : ℝ := Real.log |coupling|
  have hL0 : 0 ≤ L := Real.log_nonneg hc1
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqZ_pos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr (by omega)
  have hq1_pos : (0 : ℝ) < (q1 : ℝ) :=
    Nat.cast_pos.mpr (by have := bestApproxDenom_strictMono hα n; omega)
  set h_cut : ℕ := 3 * q / 8
  set M_fac1 : ℝ := (1 / (q : ℝ)) * (1 / (64 * (q : ℝ) ^ 5)) ^ 2 * (2 * δ_min)
  set M_fac2 : ℝ := (1 / (4 * (q : ℝ))) * (1 / (64 * (q : ℝ) ^ 5)) ^ 2 *
    ((4 * δ_min) / (64 * (q : ℝ) ^ 5)) ^ 2 * (1 / (Real.exp 1 * (q1 : ℝ)))
  set ρ_boost : ℝ := (2 * C_det / M_fac1) *
    Real.exp (-L * (((q / 2 - h_cut - 2 : ℕ) : ℝ)) + ε * ((q - 1 : ℕ) : ℝ))
  have hM2_pos : 0 < M_fac2 := by positivity
  have hρ_pos : 0 < ρ_boost := by positivity
  set a₀ : ℤ := -((3 * q / 2 : ℕ) : ℤ)
  let b : Fin 2 → ℤ := ![0, ℓ]
  have hb_inj : Function.Injective b := by
    intro i j hEq
    fin_cases i <;> fin_cases j
    · rfl
    · change b 0 = b 1 at hEq
      simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hEq
      exact absurd hEq.symm hℓ_ne
    · change b 1 = b 0 at hEq
      simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hEq
      exact absurd hEq hℓ_ne
    · rfl
  have hspan2 : ∀ i j : Fin 2, |((b i - b j : ℤ) : ℝ)| * (q : ℝ) + (q : ℝ) ≤ ((q1 : ℝ) - 1) / 4 :=
    by
    intro i j
    have hbij : |((b i - b j : ℤ) : ℝ)| ≤ |(ℓ : ℝ)| := by
      fin_cases i <;> fin_cases j <;> simp [b, abs_nonneg]
    have h1 : |((b i - b j : ℤ) : ℝ)| * (q : ℝ) + (q : ℝ) ≤ ((|ℓ| + 5 : ℤ) : ℝ) * (q : ℝ) := by
      push_cast at hbij ⊢; nlinarith only [hbij, hq_pos, abs_nonneg (ℓ : ℝ)]
    have h2 : ((q1 : ℝ) - 1) / 8 ≤ ((q1 : ℝ) - 1) / 4 := by
      have hq1_1 : (1 : ℝ) ≤ (q1 : ℝ) := Nat.one_le_cast.mpr (bestApproxDenom_pos hα (n + 1))
      linarith
    exact h1.trans (hspan_ℓ.trans h2)
  have hδ2 : ∀ (i₁ i₂ : Fin 2) (r₁ r₂ : Fin q),
      δ_min ≤ distToInt (2 * θ + (((2 * a₀ + (b i₁ + b i₂) * (q : ℤ) +
        (r₁ : ℤ) + (r₂ : ℤ) + ((2 * q - 1 : ℕ) : ℤ) - 1 : ℤ) : ℝ) * α)) := by
    intro i₁ i₂ r₁ r₂
    refine hδ _ ?_
    have hb_le : ∀ i : Fin 2, |b i| ≤ |ℓ| := fun i => by fin_cases i <;> simp [b, abs_nonneg]
    have hsum_b : |b i₁ + b i₂| ≤ 2 * |ℓ| :=
      (abs_add_le _ _).trans (by linarith [hb_le i₁, hb_le i₂])
    have hK_rew : 2 * a₀ + (b i₁ + b i₂) * (q : ℤ) + (r₁ : ℤ) + (r₂ : ℤ) + ((2 * q - 1 : ℕ) : ℤ) -
      1 =
        (b i₁ + b i₂) * (q : ℤ) + (2 * a₀ + (r₁ : ℤ) + (r₂ : ℤ) + ((2 * q - 1 : ℕ) : ℤ) - 1) := by
          ring
    rw [hK_rew]
    have htri :=
      abs_add_le ((b i₁ + b i₂) * (q : ℤ))
      (2 * a₀ + (r₁ : ℤ) + (r₂ : ℤ) + ((2 * q - 1 : ℕ) : ℤ) - 1)
    rw [abs_mul, abs_of_pos hqZ_pos] at htri
    have hrem_bd : |2 * a₀ + (r₁ : ℤ) + (r₂ : ℤ) + ((2 * q - 1 : ℕ) : ℤ) - 1| ≤ 4 * (q : ℤ) := by
      have := r₁.isLt; have := r₂.isLt; rw [abs_le]; constructor <;> omega
    nlinarith
  obtain ⟨i₀, r₀, hir₀⟩ := exists_multi_block_good_box_uniform hα n (by omega) (m := 2) (by omega)
    a₀ b hb_inj hspan2 hδ_pos.le hδ2
  have hM_eq : (1 / (2 * ((2 : ℕ) : ℝ) * (q : ℝ))) * (1 / (64 * (q : ℝ) ^ 5)) ^ 2 *
      ((4 * δ_min) / (64 * (q : ℝ) ^ 5)) ^ 2 *
      (((2 - 1 : ℕ) : ℝ) / (Real.exp 1 * (q1 : ℝ))) ^ (2 - 1) = M_fac2 := by
    dsimp only [M_fac2]; norm_num
  rw [hM_eq] at hir₀
  -- Helper: invoke `nonres_split_step` at any boundary site `w` with `|w / q| ≤ |ℓ| + 3` and
  -- `q - 2 * h_cut ≤ w % q ≤ 2 * h_cut`.
  have hboost : ∀ w : ℤ, |w / (q : ℤ)| ≤ |ℓ| + 3 →
      (q : ℤ) - 2 * (h_cut : ℤ) ≤ w % (q : ℤ) → w % (q : ℤ) ≤ 2 * (h_cut : ℤ) →
      ∃ w' : ℤ, |w' - w| ≤ (q : ℤ) ∧ ‖u w‖ ≤ ρ_boost * ‖u w'‖ := by
    intro w hw_div hw_lo hw_hi
    refine nonres_split_step hα hu hc1 hC_pos hε_pos hCu_pos hdet_up hpoly n hq h_cut
      (by omega) (by omega) w hw_lo hw_hi ?_ hδ_pos ?_ h0_nonres
    · have h1 : ((|w / (q : ℤ)| + 2 : ℤ) : ℝ) * (q : ℝ) ≤ ((|ℓ| + 5 : ℤ) : ℝ) * (q : ℝ) := by
        have : (|w / (q : ℤ)| + 2 : ℤ) ≤ |ℓ| + 5 := by omega
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hq_pos.le
      exact h1.trans hspan_ℓ
    · intro K hK; refine hδ K (hK.trans ?_); nlinarith
  -- Rule out `i₀ = 0` using `h0_res`!
  have hi₀_eq : i₀ = 1 := by
    by_contra hne
    have hi0 : i₀ = 0 := by fin_cases i₀ <;> [rfl; exact absurd rfl hne]
    subst hi0
    simp only [b, Matrix.cons_val_zero, zero_mul, add_zero] at hir₀
    set x₁ : ℤ := a₀ + (r₀ : ℤ)
    set c : ℤ := x₁ + (q : ℤ) - 1
    have hx₁ : x₁ ≤ 0 := by have := r₀.isLt; omega
    have hx₂ : 0 ≤ x₁ + ((2 * q - 1 : ℕ) : ℤ) - 1 := by have := r₀.isLt; omega
    obtain ⟨w, hw_end, _, hw_bd⟩ := poisson_box_decay_step hu hc1 hC_pos hε_pos hdet_up
      (by omega : 1 ≤ 2 * q - 1) hx₁ hx₂ hM2_pos hir₀
    have hcontra_bound : ‖u 0‖ ≤ (2 * C_det / M_fac2) *
        Real.exp (-L * (((15 * q / 32 - 4 : ℕ) : ℝ)) + ε * ((2 * q - 1 : ℕ) : ℝ)) *
        max (Real.exp (-L * ((q / 8 : ℕ) : ℝ))) ρ_boost * (C_u * (1 + 3 * (q : ℝ)) ^ d_u) := by
      by_cases hc_in : |c| ≤ (q / 4 : ℕ) + 8
      · have hmarg : 15 * q / 32 - 4 + q / 8 ≤
            min (0 - x₁).toNat (x₁ + ((2 * q - 1 : ℕ) : ℤ) - 1 - 0).toNat := by
          have := r₀.isLt; have := abs_le.mp hc_in; omega
        have hw_abs : |(w : ℝ)| ≤ 3 * (q : ℝ) := by
          have hwZ : |w| ≤ 3 * (q : ℤ) := by
            rcases hw_end with rfl | rfl <;> (have := r₀.isLt; rw [abs_le]; constructor <;> omega)
          rw [← Int.cast_abs]; exact_mod_cast hwZ
        have huw : ‖u w‖ ≤ C_u * (1 + 3 * (q : ℝ)) ^ d_u :=
          (hpoly w).trans
            (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by linarith) d_u) hCu_pos.le)
        have hexp_le :
            Real.exp (-L *
              ((min (0 - x₁).toNat (x₁ + ((2 * q - 1 : ℕ) : ℤ) - 1 - 0).toNat : ℕ) : ℝ) +
              ε * ((2 * q - 1 : ℕ) : ℝ)) ≤
            Real.exp (-L * (((15 * q / 32 - 4 : ℕ) : ℝ)) + ε * ((2 * q - 1 : ℕ) : ℝ)) *
              Real.exp (-L * ((q / 8 : ℕ) : ℝ)) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hmR : (((15 * q / 32 - 4 : ℕ) : ℝ) + ((q / 8 : ℕ) : ℝ)) ≤
              ((min (0 - x₁).toNat (x₁ + ((2 * q - 1 : ℕ) : ℤ) - 1 - 0).toNat : ℕ) : ℝ) := by
            exact_mod_cast hmarg
          nlinarith only [hmR, hL0]
        calc ‖u 0‖
            ≤ (2 * C_det / M_fac2) *
                Real.exp (-L *
                  ((min (0 - x₁).toNat (x₁ + ((2 * q - 1 : ℕ) : ℤ) - 1 - 0).toNat : ℕ) : ℝ) +
                  ε * ((2 * q - 1 : ℕ) : ℝ)) * ‖u w‖ := hw_bd
          _ ≤ (2 * C_det / M_fac2) *
                (Real.exp (-L * (((15 * q / 32 - 4 : ℕ) : ℝ)) + ε * ((2 * q - 1 : ℕ) : ℝ)) *
                  Real.exp (-L * ((q / 8 : ℕ) : ℝ))) * (C_u * (1 + 3 * (q : ℝ)) ^ d_u) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity)) huw (norm_nonneg _)
                  (by positivity)
          _ ≤ (2 * C_det / M_fac2) *
                Real.exp (-L * (((15 * q / 32 - 4 : ℕ) : ℝ)) + ε * ((2 * q - 1 : ℕ) : ℝ)) *
                max (Real.exp (-L * ((q / 8 : ℕ) : ℝ))) ρ_boost * (C_u * (1 + 3 * (q : ℝ)) ^ d_u) :=
                  by
                rw [← mul_assoc ((2 * C_det / M_fac2))]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) (by positivity)
      · push Not at hc_in
        have hmarg : 15 * q / 32 - 4 ≤
            min (0 - x₁).toNat (x₁ + ((2 * q - 1 : ℕ) : ℤ) - 1 - 0).toNat := by
          have := r₀.isLt; omega
        have hw_mod : w % (q : ℤ) = c % (q : ℤ) := by
          rcases hw_end with rfl | rfl
          · have h1 : x₁ - 1 = c + (-1) * (q : ℤ) := by dsimp only [c]; ring
            rw [h1, Int.add_mul_emod_self_right]
          · have h1 : x₁ + ((2 * q - 1 : ℕ) : ℤ) = c + 1 * (q : ℤ) := by dsimp only [c]; omega
            rw [h1, Int.add_mul_emod_self_right]
        have hc_mod_lo : (q : ℤ) - 2 * (h_cut : ℤ) ≤ c % (q : ℤ) := by
          have hc_lo : -((q / 2 : ℕ) : ℤ) - 2 ≤ c := by have := r₀.isLt; omega
          have hc_hi : c ≤ ((q / 2 : ℕ) : ℤ) := by have := r₀.isLt; omega
          rcases le_or_gt 0 c with hc0 | hc0
          · rw [Int.emod_eq_of_lt hc0 (by omega), abs_of_nonneg hc0] at *
            omega
          · have hmod : c % (q : ℤ) = c + (q : ℤ) := by
              conv_lhs => rw [show c = (c + (q : ℤ)) + (-1) * (q : ℤ) by ring]
              rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
            rw [hmod]; omega
        have hc_mod_hi : c % (q : ℤ) ≤ 2 * (h_cut : ℤ) := by
          have hc_lo : -((q / 2 : ℕ) : ℤ) - 2 ≤ c := by have := r₀.isLt; omega
          have hc_hi : c ≤ ((q / 2 : ℕ) : ℤ) := by have := r₀.isLt; omega
          rcases le_or_gt 0 c with hc0 | hc0
          · rw [Int.emod_eq_of_lt hc0 (by omega)]; omega
          · have hmod : c % (q : ℤ) = c + (q : ℤ) := by
              conv_lhs => rw [show c = (c + (q : ℤ)) + (-1) * (q : ℤ) by ring]
              rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
            rw [abs_of_neg hc0] at hc_in
            rw [hmod]; omega
        have hw_div : |w / (q : ℤ)| ≤ |ℓ| + 3 := by
          have hw_bd_z : |w| ≤ 2 * (q : ℤ) := by
            rcases hw_end with rfl | rfl <;> (have := r₀.isLt; rw [abs_le]; constructor <;> omega)
          have hmul_div := Int.mul_ediv_add_emod w (q : ℤ)
          have hrem0 := Int.emod_nonneg w hqZ_pos.ne'
          have hremq := Int.emod_lt_of_pos w hqZ_pos
          have habs_div : |w / (q : ℤ)| ≤ 2 := by
            have hb := abs_le.mp hw_bd_z
            rw [abs_le]; constructor <;> nlinarith only [hmul_div, hrem0, hremq, hqZ_pos, hb]
          have : 0 ≤ |ℓ| := abs_nonneg _
          omega
        obtain ⟨w', hw'_dist, hw'_bd⟩ := hboost w hw_div (by rwa [hw_mod]) (by rwa [hw_mod])
        have hw'_abs : |(w' : ℝ)| ≤ 3 * (q : ℝ) := by
          have hwZ : |w| ≤ 2 * (q : ℤ) := by
            rcases hw_end with rfl | rfl <;> (have := r₀.isLt; rw [abs_le]; constructor <;> omega)
          have hw'Z : |w'| ≤ 3 * (q : ℤ) := by
            have := abs_le.mp hwZ; have := abs_le.mp hw'_dist; rw [abs_le]; constructor <;> omega
          rw [← Int.cast_abs]; exact_mod_cast hw'Z
        have huw' : ‖u w'‖ ≤ C_u * (1 + 3 * (q : ℝ)) ^ d_u :=
          (hpoly w').trans
            (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by linarith) d_u) hCu_pos.le)
        have hexp_le :
            Real.exp (-L *
              ((min (0 - x₁).toNat (x₁ + ((2 * q - 1 : ℕ) : ℤ) - 1 - 0).toNat : ℕ) : ℝ) +
              ε * ((2 * q - 1 : ℕ) : ℝ)) ≤
            Real.exp (-L * (((15 * q / 32 - 4 : ℕ) : ℝ)) + ε * ((2 * q - 1 : ℕ) : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hmR : ((15 * q / 32 - 4 : ℕ) : ℝ) ≤
              ((min (0 - x₁).toNat (x₁ + ((2 * q - 1 : ℕ) : ℤ) - 1 - 0).toNat : ℕ) : ℝ) :=
                Nat.cast_le.mpr hmarg
          nlinarith only [hmR, hL0]
        calc ‖u 0‖
            ≤ (2 * C_det / M_fac2) *
                Real.exp (-L *
                  ((min (0 - x₁).toNat (x₁ + ((2 * q - 1 : ℕ) : ℤ) - 1 - 0).toNat : ℕ) : ℝ) +
                  ε * ((2 * q - 1 : ℕ) : ℝ)) * ‖u w‖ := hw_bd
          _ ≤ (2 * C_det / M_fac2) *
                Real.exp (-L * (((15 * q / 32 - 4 : ℕ) : ℝ)) + ε * ((2 * q - 1 : ℕ) : ℝ)) *
                (ρ_boost * (C_u * (1 + 3 * (q : ℝ)) ^ d_u)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity))
                  (hw'_bd.trans (mul_le_mul_of_nonneg_left huw' hρ_pos.le)) (norm_nonneg _)
                    (by positivity)
          _ ≤ (2 * C_det / M_fac2) *
                Real.exp (-L * (((15 * q / 32 - 4 : ℕ) : ℝ)) + ε * ((2 * q - 1 : ℕ) : ℝ)) *
                max (Real.exp (-L * ((q / 8 : ℕ) : ℝ))) ρ_boost * (C_u * (1 + 3 * (q : ℝ)) ^ d_u) :=
                  by
                rw [← mul_assoc]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) (by positivity)
    linarith [h0_res]
  -- Hence `i₀ = 1`! Apply the exact same interior-vs-boundary split around `z ≈ ℓ * q`!
  subst hi₀_eq
  simp only [b, Matrix.cons_val_one, Matrix.cons_val_zero] at hir₀
  set x₁ : ℤ := a₀ + ℓ * (q : ℤ) + (r₀ : ℤ)
  set c' : ℤ := x₁ + (q : ℤ) - 1 - ℓ * (q : ℤ)
  have hz_bds := abs_le.mp hz_res
  have hx₁ : x₁ ≤ z := by have := r₀.isLt; omega
  have hx₂ : z ≤ x₁ + ((2 * q - 1 : ℕ) : ℤ) - 1 := by have := r₀.isLt; omega
  obtain ⟨w, hw_end, hw_dist, hw_bd⟩ := poisson_box_decay_step hu hc1 hC_pos hε_pos hdet_up
    (by omega : 1 ≤ 2 * q - 1) hx₁ hx₂ hM2_pos hir₀
  by_cases hc_in : |c'| ≤ (3 * q / 8 : ℕ)
  · have hmarg : 15 * q / 32 - 4 + q / 8 ≤
        min (z - x₁).toNat (x₁ + ((2 * q - 1 : ℕ) : ℤ) - 1 - z).toNat := by
      have := r₀.isLt; have := abs_le.mp hc_in; omega
    have hexp_le :
        Real.exp (-L * ((min (z - x₁).toNat (x₁ + ((2 * q - 1 : ℕ) : ℤ) - 1 - z).toNat : ℕ) : ℝ) +
          ε * ((2 * q - 1 : ℕ) : ℝ)) ≤
        Real.exp (-L * (((15 * q / 32 - 4 : ℕ) : ℝ)) + ε * ((2 * q - 1 : ℕ) : ℝ)) *
          Real.exp (-L * ((q / 8 : ℕ) : ℝ)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hmR : (((15 * q / 32 - 4 : ℕ) : ℝ) + ((q / 8 : ℕ) : ℝ)) ≤
          ((min (z - x₁).toNat (x₁ + ((2 * q - 1 : ℕ) : ℤ) - 1 - z).toNat : ℕ) : ℝ) := by
        exact_mod_cast hmarg
      nlinarith only [hmR, hL0]
    refine ⟨w, hw_dist.trans (by omega), ?_⟩
    calc ‖u z‖
        ≤ (2 * C_det / M_fac2) *
            Real.exp (-L *
              ((min (z - x₁).toNat (x₁ + ((2 * q - 1 : ℕ) : ℤ) - 1 - z).toNat : ℕ) : ℝ) +
              ε * ((2 * q - 1 : ℕ) : ℝ)) * ‖u w‖ := hw_bd
      _ ≤ (2 * C_det / M_fac2) *
            (Real.exp (-L * (((15 * q / 32 - 4 : ℕ) : ℝ)) + ε * ((2 * q - 1 : ℕ) : ℝ)) *
              Real.exp (-L * ((q / 8 : ℕ) : ℝ))) * ‖u w‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by positivity))
              (norm_nonneg _)
      _ ≤ (2 * C_det / M_fac2) *
            Real.exp (-L * (((15 * q / 32 - 4 : ℕ) : ℝ)) + ε * ((2 * q - 1 : ℕ) : ℝ)) *
            max (Real.exp (-L * ((q / 8 : ℕ) : ℝ))) ρ_boost * ‖u w‖ := by
            rw [← mul_assoc (2 * C_det / M_fac2)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) (norm_nonneg _)
  · push Not at hc_in
    have hmarg : 15 * q / 32 - 4 ≤
        min (z - x₁).toNat (x₁ + ((2 * q - 1 : ℕ) : ℤ) - 1 - z).toNat := by
      have := r₀.isLt; omega
    have hw_mod : w % (q : ℤ) = c' % (q : ℤ) := by
      rcases hw_end with rfl | rfl
      · have h1 : x₁ - 1 = c' + (ℓ - 1) * (q : ℤ) := by dsimp only [c']; ring
        rw [h1, Int.add_mul_emod_self_right]
      · have h1 : x₁ + ((2 * q - 1 : ℕ) : ℤ) = c' + (ℓ + 1) * (q : ℤ) := by
          dsimp only [c']; have h2 : (ℓ + 1) * (q : ℤ) = ℓ * (q : ℤ) + (q : ℤ) := by ring
          omega
        rw [h1, Int.add_mul_emod_self_right]
    have hc'_mod_lo : (q : ℤ) - 2 * (h_cut : ℤ) ≤ c' % (q : ℤ) := by
      have hc_lo : -((q / 2 : ℕ) : ℤ) - 2 ≤ c' := by have := r₀.isLt; omega
      have hc_hi : c' ≤ ((q / 2 : ℕ) : ℤ) := by have := r₀.isLt; omega
      rcases le_or_gt 0 c' with hc0 | hc0
      · rw [Int.emod_eq_of_lt hc0 (by omega), abs_of_nonneg hc0] at *
        omega
      · have hmod : c' % (q : ℤ) = c' + (q : ℤ) := by
          conv_lhs => rw [show c' = (c' + (q : ℤ)) + (-1) * (q : ℤ) by ring]
          rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [hmod]; omega
    have hc'_mod_hi : c' % (q : ℤ) ≤ 2 * (h_cut : ℤ) := by
      have hc_lo : -((q / 2 : ℕ) : ℤ) - 2 ≤ c' := by have := r₀.isLt; omega
      have hc_hi : c' ≤ ((q / 2 : ℕ) : ℤ) := by have := r₀.isLt; omega
      rcases le_or_gt 0 c' with hc0 | hc0
      · rw [Int.emod_eq_of_lt hc0 (by omega)]; omega
      · have hmod : c' % (q : ℤ) = c' + (q : ℤ) := by
          conv_lhs => rw [show c' = (c' + (q : ℤ)) + (-1) * (q : ℤ) by ring]
          rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [abs_of_neg hc0] at hc_in
        rw [hmod]; omega
    have hw_div : |w / (q : ℤ)| ≤ |ℓ| + 3 := by
      have hw_diff : |w - ℓ * (q : ℤ)| ≤ 2 * (q : ℤ) := by
        rcases hw_end with rfl | rfl <;> (have := r₀.isLt; rw [abs_le]; constructor <;> omega)
      have hmul_div := Int.mul_ediv_add_emod w (q : ℤ)
      have hrem0 := Int.emod_nonneg w hqZ_pos.ne'
      have hremq := Int.emod_lt_of_pos w hqZ_pos
      have h1 : |w / (q : ℤ) - ℓ| ≤ 2 := by
        have hb := abs_le.mp hw_diff
        rw [abs_le]; constructor <;> nlinarith only [hmul_div, hrem0, hremq, hqZ_pos, hb]
      have h2 := abs_add_le (w / (q : ℤ) - ℓ) ℓ
      simp only [sub_add_cancel] at h2
      omega
    obtain ⟨w', hw'_dist, hw'_bd⟩ := hboost w hw_div (by rwa [hw_mod]) (by rwa [hw_mod])
    have hexp_le :
        Real.exp (-L * ((min (z - x₁).toNat (x₁ + ((2 * q - 1 : ℕ) : ℤ) - 1 - z).toNat : ℕ) : ℝ) +
          ε * ((2 * q - 1 : ℕ) : ℝ)) ≤
        Real.exp (-L * (((15 * q / 32 - 4 : ℕ) : ℝ)) + ε * ((2 * q - 1 : ℕ) : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hmR : ((15 * q / 32 - 4 : ℕ) : ℝ) ≤
          ((min (z - x₁).toNat (x₁ + ((2 * q - 1 : ℕ) : ℤ) - 1 - z).toNat : ℕ) : ℝ) :=
            Nat.cast_le.mpr hmarg
      nlinarith only [hmR, hL0]
    refine ⟨w', ?_, ?_⟩
    · have htri := abs_add_le (w' - w) (w - z)
      have hrew : (w' - w) + (w - z) = w' - z := by ring
      rw [hrew] at htri; omega
    · calc ‖u z‖
          ≤ (2 * C_det / M_fac2) *
              Real.exp (-L *
                ((min (z - x₁).toNat (x₁ + ((2 * q - 1 : ℕ) : ℤ) - 1 - z).toNat : ℕ) : ℝ) +
                ε * ((2 * q - 1 : ℕ) : ℝ)) * ‖u w‖ := hw_bd
        _ ≤ (2 * C_det / M_fac2) *
              Real.exp (-L * (((15 * q / 32 - 4 : ℕ) : ℝ)) + ε * ((2 * q - 1 : ℕ) : ℝ)) *
              (ρ_boost * ‖u w'‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hw'_bd (norm_nonneg _)
                (by positivity)
        _ ≤ (2 * C_det / M_fac2) *
              Real.exp (-L * (((15 * q / 32 - 4 : ℕ) : ℝ)) + ε * ((2 * q - 1 : ℕ) : ℝ)) *
              max (Real.exp (-L * ((q / 8 : ℕ) : ℝ))) ρ_boost * ‖u w'‖ := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) (norm_nonneg _)

/-- **Case 0 (Single consecutive block, ZERO `q_{n+1}/q_n` hypothesis):**
for `n ≥ 1`, `q := q_n ≥ 512`, and `q / 64 ≤ y ≤ 63 * q / 64`, using `exists_single_consec_good_box`
on `a₀ = -q + q / 128` gives an immediate exponential bound on `‖u y‖` with ZERO `q_{n+1}`
dependence! -/
private theorem case0_consec_decay {α coupling θ E : ℝ} (hα : Irrational α)
    {u : ℤ → ℂ} (hu : IsAMSolution α coupling θ E u) (hc1 : 1 ≤ |coupling|)
    {C_det ε C_u : ℝ} {d_u : ℕ} (hC_pos : 0 < C_det) (hε_pos : 0 < ε) (hCu_pos : 0 < C_u)
    (hdet_up : ∀ (j : ℕ) (x : ℝ),
      |dirichletDet α coupling x E j| ≤ C_det * Real.exp ((Real.log |coupling| + ε) * (j : ℝ)))
    (hpoly : ∀ x : ℤ, ‖u x‖ ≤ C_u * (1 + |(x : ℝ)|) ^ d_u)
    {n : ℕ} (hn : 1 ≤ n) (hq : 512 ≤ bestApproxDenom hα n)
    (y : ℤ) (hy_lo : (bestApproxDenom hα n / 64 : ℕ) ≤ y)
    (hy_hi : y ≤ (63 * bestApproxDenom hα n / 64 : ℕ))
    {δ_min : ℝ} (hδ_pos : 0 < δ_min)
    (hδ : ∀ r : ℤ, |r| ≤ 4 * (bestApproxDenom hα n : ℤ) →
      δ_min ≤ distToInt (2 * θ + (r : ℝ) * α))
    (h0_contra :
      let q := bestApproxDenom hα n
      let M_fac : ℝ := (1 / (q : ℝ)) * (1 / (64 * (q : ℝ) ^ 5)) ^ 2 * (2 * δ_min)
      (2 * C_det / M_fac) *
        Real.exp (-Real.log |coupling| * (((q / 256 - 2 : ℕ) : ℝ)) + ε * ((q - 1 : ℕ) : ℝ)) *
        (C_u * (1 + 2 * (q : ℝ)) ^ d_u) < ‖u 0‖) :
    let q := bestApproxDenom hα n
    let M_fac : ℝ := (1 / (q : ℝ)) * (1 / (64 * (q : ℝ) ^ 5)) ^ 2 * (2 * δ_min)
    ‖u y‖ ≤ (2 * C_det / M_fac) *
      Real.exp (-Real.log |coupling| * (((q / 256 - 2 : ℕ) : ℝ)) + ε * ((q - 1 : ℕ) : ℝ)) *
      (C_u * (1 + 2 * (q : ℝ)) ^ d_u) := by
  set q := bestApproxDenom hα n
  set k : ℕ := q - 1
  set L : ℝ := Real.log |coupling|
  have hL0 : 0 ≤ L := Real.log_nonneg hc1
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  set a₀ : ℤ := -(q : ℤ) + ((q / 128 : ℕ) : ℤ)
  set M_fac : ℝ := (1 / (q : ℝ)) * (1 / (64 * (q : ℝ) ^ 5)) ^ 2 * (2 * δ_min)
  have hM_pos : 0 < M_fac := by positivity
  obtain ⟨r₀, hr₀⟩ := exists_single_consec_good_box hα hn (by omega) a₀ hδ_pos.le (by
    intro r₁ r₂
    refine hδ _ ?_
    have := r₁.isLt; have := r₂.isLt
    rw [abs_le]; constructor <;> omega)
  set x₁ : ℤ := a₀ + (r₀ : ℤ)
  -- Rule out `x₁ ≤ -(q / 256)` via `h0_contra`!
  have hx₁_gt : -((q / 256 : ℕ) : ℤ) < x₁ := by
    by_contra hle
    push Not at hle
    have hx₁0 : x₁ ≤ 0 := by omega
    have hx₂0 : 0 ≤ x₁ + (k : ℤ) - 1 := by have := r₀.isLt; omega
    obtain ⟨w, hw_end, _, hw_bd⟩ := poisson_box_decay_step hu hc1 hC_pos hε_pos hdet_up
      (by omega : 1 ≤ k) hx₁0 hx₂0 hM_pos hr₀
    have hmarg : q / 256 - 2 ≤ min (0 - x₁).toNat (x₁ + (k : ℤ) - 1 - 0).toNat := by
      have := r₀.isLt; omega
    have hw_abs : |(w : ℝ)| ≤ 2 * (q : ℝ) := by
      have hwZ : |w| ≤ 2 * (q : ℤ) := by
        rcases hw_end with rfl | rfl <;> (have := r₀.isLt; rw [abs_le]; constructor <;> omega)
      rw [← Int.cast_abs]; exact_mod_cast hwZ
    have huw : ‖u w‖ ≤ C_u * (1 + 2 * (q : ℝ)) ^ d_u :=
      (hpoly w).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) d_u) hCu_pos.le)
    have hexp_le :
        Real.exp (-L * ((min (0 - x₁).toNat (x₁ + (k : ℤ) - 1 - 0).toNat : ℕ) : ℝ) + ε * (k : ℝ)) ≤
        Real.exp (-L * (((q / 256 - 2 : ℕ) : ℝ)) + ε * (k : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hmR : ((q / 256 - 2 : ℕ) : ℝ) ≤
          ((min (0 - x₁).toNat (x₁ + (k : ℤ) - 1 - 0).toNat : ℕ) : ℝ) := Nat.cast_le.mpr hmarg
      nlinarith [hL0]
    have hcontra : ‖u 0‖ ≤ (2 * C_det / M_fac) *
        Real.exp (-L * (((q / 256 - 2 : ℕ) : ℝ)) + ε * (k : ℝ)) * (C_u * (1 + 2 * (q : ℝ)) ^ d_u) :=
      hw_bd.trans (mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity)) huw
        (norm_nonneg _) (by positivity))
    linarith [h0_contra]
  -- Now `-(q / 256) < x₁ ≤ q / 128 - 1`, so `y ∈ [q / 64, 63 q / 64]` has margin `≥ q / 256 - 2`!
  have hx₁y : x₁ ≤ y := by have := r₀.isLt; omega
  have hx₂y : y ≤ x₁ + (k : ℤ) - 1 := by have := r₀.isLt; omega
  obtain ⟨w, hw_end, _, hw_bd⟩ := poisson_box_decay_step hu hc1 hC_pos hε_pos hdet_up
    (by omega : 1 ≤ k) hx₁y hx₂y hM_pos hr₀
  have hmarg : q / 256 - 2 ≤ min (y - x₁).toNat (x₁ + (k : ℤ) - 1 - y).toNat := by
    have := r₀.isLt; omega
  have hw_abs : |(w : ℝ)| ≤ 2 * (q : ℝ) := by
    have hwZ : |w| ≤ 2 * (q : ℤ) := by
      rcases hw_end with rfl | rfl <;> (have := r₀.isLt; rw [abs_le]; constructor <;> omega)
    rw [← Int.cast_abs]; exact_mod_cast hwZ
  have huw : ‖u w‖ ≤ C_u * (1 + 2 * (q : ℝ)) ^ d_u :=
    (hpoly w).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) d_u) hCu_pos.le)
  have hexp_le :
      Real.exp (-L * ((min (y - x₁).toNat (x₁ + (k : ℤ) - 1 - y).toNat : ℕ) : ℝ) + ε * (k : ℝ)) ≤
      Real.exp (-L * (((q / 256 - 2 : ℕ) : ℝ)) + ε * (k : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hmR : ((q / 256 - 2 : ℕ) : ℝ) ≤
        ((min (y - x₁).toNat (x₁ + (k : ℤ) - 1 - y).toNat : ℕ) : ℝ) := Nat.cast_le.mpr hmarg
    nlinarith [hL0]
  exact hw_bd.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity)) huw (norm_nonneg _)
    (by positivity))

/-- **Case 2b (Multi-block Stirling step, `m = 2 s` with `s = ⌊y / (16 q)⌋ ≥ 8`):**
for `128 * q ≤ y < q_{n+1} / 32`, takes `s` blocks centered at `0` and `s` blocks centered at
`ℓ * q` (`ℓ := y / q`), yielding margin `≥ (s / 4) * q - 2` at both `0` and `y`! -/
private theorem case2b_stirling_decay {α coupling θ E : ℝ} (hα : Irrational α)
    {u : ℤ → ℂ} (hu : IsAMSolution α coupling θ E u) (hc1 : 1 ≤ |coupling|)
    {C_det ε C_u : ℝ} {d_u : ℕ} (hC_pos : 0 < C_det) (hε_pos : 0 < ε) (hCu_pos : 0 < C_u)
    (hdet_up : ∀ (j : ℕ) (x : ℝ),
      |dirichletDet α coupling x E j| ≤ C_det * Real.exp ((Real.log |coupling| + ε) * (j : ℝ)))
    (hpoly : ∀ x : ℤ, ‖u x‖ ≤ C_u * (1 + |(x : ℝ)|) ^ d_u)
    (n : ℕ) (hq : 128 ≤ bestApproxDenom hα n)
    (y : ℤ) (hy_lo : 128 * (bestApproxDenom hα n : ℤ) ≤ y)
    (hy_hi : (y : ℝ) < (bestApproxDenom hα (n + 1) : ℝ) / 32)
    {δ_min : ℝ} (hδ_pos : 0 < δ_min)
    (hδ : ∀ r : ℤ, |r| ≤ 4 * (bestApproxDenom hα (n + 1) : ℤ) →
      δ_min ≤ distToInt (2 * θ + (r : ℝ) * α))
    (h0_contra :
      let q := bestApproxDenom hα n
      let q1 := bestApproxDenom hα (n + 1)
      let s : ℕ := (y / (16 * (q : ℤ))).toNat
      let m : ℕ := 2 * s
      let M_fac : ℝ := (1 / ((m : ℝ) * (q : ℝ))) * (1 / (64 * (q : ℝ) ^ 5)) ^ (2 * m) *
        (2 * δ_min) * (((m - 1 : ℕ) : ℝ) / (2 * Real.exp 1 * (q1 : ℝ))) ^ (2 * (m - 1))
      (2 * C_det / M_fac) *
        Real.exp (-Real.log |coupling| * ((((s / 4) * q - 2 : ℕ) : ℝ)) +
          ε * ((m * q - 1 : ℕ) : ℝ)) * (C_u * (1 + 2 * (y : ℝ)) ^ d_u) < ‖u 0‖) :
    let q := bestApproxDenom hα n
    let q1 := bestApproxDenom hα (n + 1)
    let s : ℕ := (y / (16 * (q : ℤ))).toNat
    let m : ℕ := 2 * s
    let M_fac : ℝ := (1 / ((m : ℝ) * (q : ℝ))) * (1 / (64 * (q : ℝ) ^ 5)) ^ (2 * m) *
      (2 * δ_min) * (((m - 1 : ℕ) : ℝ) / (2 * Real.exp 1 * (q1 : ℝ))) ^ (2 * (m - 1))
    ‖u y‖ ≤ (2 * C_det / M_fac) *
      Real.exp (-Real.log |coupling| * ((((s / 4) * q - 2 : ℕ) : ℝ)) +
        ε * ((m * q - 1 : ℕ) : ℝ)) * (C_u * (1 + 2 * (y : ℝ)) ^ d_u) := by
  set q := bestApproxDenom hα n
  set q1 := bestApproxDenom hα (n + 1)
  set L : ℝ := Real.log |coupling|
  have hL0 : 0 ≤ L := Real.log_nonneg hc1
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqZ_pos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr (by omega)
  have hq1_pos : (0 : ℝ) < (q1 : ℝ) :=
    Nat.cast_pos.mpr (by have := bestApproxDenom_strictMono hα n; omega)
  set s : ℕ := (y / (16 * (q : ℤ))).toNat
  set m : ℕ := 2 * s
  set k : ℕ := m * q - 1
  set ℓ : ℤ := y / (q : ℤ)
  have hy_pos : 0 < y := by omega
  have hs_cast : (s : ℤ) = y / (16 * (q : ℤ)) :=
    Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by omega))
  have hs_ge8 : 8 ≤ s := by
    have h1 := Int.mul_ediv_add_emod y (16 * (q : ℤ))
    have h2 := Int.emod_lt_of_pos y (show (0 : ℤ) < 16 * (q : ℤ) by omega)
    nlinarith [hs_cast]
  have hsq_le : 16 * (s : ℤ) * (q : ℤ) ≤ y := by
    have h1 := Int.mul_ediv_add_emod y (16 * (q : ℤ))
    have h2 := Int.emod_nonneg y (show (16 * (q : ℤ)) ≠ 0 by omega)
    nlinarith [hs_cast]
  have hℓ_eq := Int.mul_ediv_add_emod y (q : ℤ)
  have hℓ_rem0 := Int.emod_nonneg y hqZ_pos.ne'
  have hℓ_remq := Int.emod_lt_of_pos y hqZ_pos
  have hℓ_ge : 16 * (s : ℤ) ≤ ℓ := by nlinarith
  have hℓ_le : ℓ * (q : ℤ) ≤ y := by nlinarith
  have hy_lt_q1Z : 32 * y < (q1 : ℤ) := by
    have : ((32 * y : ℤ) : ℝ) < (q1 : ℝ) := by push_cast; linarith
    exact_mod_cast this
  set M_fac : ℝ := (1 / ((m : ℝ) * (q : ℝ))) * (1 / (64 * (q : ℝ) ^ 5)) ^ (2 * m) *
    (2 * δ_min) * (((m - 1 : ℕ) : ℝ) / (2 * Real.exp 1 * (q1 : ℝ))) ^ (2 * (m - 1))
  have hM_pos : 0 < M_fac := by
    have hm2 : 2 ≤ m := by omega
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hcoeff_nn : 0 ≤ 2 * C_det / M_fac :=
    div_nonneg (mul_nonneg two_pos.le hC_pos.le) hM_pos.le
  set a₀ : ℤ := -((s * q : ℕ) : ℤ) - ((q / 2 : ℕ) : ℤ)
  let b : Fin m → ℤ := fun i =>
    if (i : ℕ) < s then ((i : ℕ) : ℤ) - ((s / 2 : ℕ) : ℤ)
    else ℓ + (((i : ℕ) - s : ℕ) : ℤ) - ((s / 2 : ℕ) : ℤ)
  have hb_inj : Function.Injective b := by
    intro i j hEq
    dsimp only [b] at hEq
    split_ifs at hEq with hi hj hj
    · exact Fin.ext (by omega)
    · exfalso; omega
    · exfalso; omega
    · exact Fin.ext (by omega)
  have hs2_le : ((s / 2 : ℕ) : ℤ) * 2 ≤ (s : ℤ) := by omega
  have hs2_ge : (s : ℤ) - 1 ≤ ((s / 2 : ℕ) : ℤ) * 2 := by omega
  have hs4_le : ((s / 4 : ℕ) : ℤ) * 4 ≤ (s : ℤ) := by omega
  have hq2_le : ((q / 2 : ℕ) : ℤ) * 2 ≤ (q : ℤ) := by omega
  have hq2_ge : (q : ℤ) - 1 ≤ ((q / 2 : ℕ) : ℤ) * 2 := by omega
  have ha₀_eq : a₀ = -(s : ℤ) * (q : ℤ) - ((q / 2 : ℕ) : ℤ) := by
    dsimp only [a₀]; push_cast; ring
  have hk_eq : (k : ℤ) = 2 * (s : ℤ) * (q : ℤ) - 1 := by
    have h1 : 1 ≤ m * q := Nat.mul_pos (by omega) (by omega)
    dsimp only [k]; rw [Int.ofNat_sub h1]; dsimp only [m]; push_cast; ring
  have hqZ128 : (128 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  have hsZ8 : (8 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs_ge8
  have hspan_m : ∀ i j : Fin m, |((b i - b j : ℤ) : ℝ)| * (q : ℝ) + (q : ℝ) ≤ ((q1 : ℝ) - 1) / 4 :=
    by
    intro i j
    have hb_lo : ∀ t : Fin m, -((s / 2 : ℕ) : ℤ) ≤ b t := fun
      t => by dsimp only [b]; split_ifs <;> omega
    have hb_hi : ∀ t : Fin m, b t ≤ ℓ + (s : ℤ) := fun t => by dsimp only [b]; split_ifs <;> omega
    have hdiffZ : |b i - b j| ≤ ℓ + 2 * (s : ℤ) := by
      rw [abs_le]; constructor <;> linarith only [hb_lo i, hb_hi i, hb_lo j, hb_hi j, hs2_le, hsZ8]
    have hprodZ : |b i - b j| * (q : ℤ) + (q : ℤ) ≤ 2 * y :=
      by nlinarith only [hdiffZ, hℓ_le, hsq_le, hqZ_pos, hy_lo]
    have hprodR : |((b i - b j : ℤ) : ℝ)| * (q : ℝ) + (q : ℝ) ≤ 2 * (y : ℝ) := by
      have : (|((b i - b j : ℤ) : ℝ)| * (q : ℝ) + (q : ℝ)) =
          ((|b i - b j| * (q : ℤ) + (q : ℤ) : ℤ) : ℝ) := by
        simp only [Int.cast_add, Int.cast_mul, Int.cast_abs, Int.cast_sub, Int.cast_natCast]
      rw [this]; exact_mod_cast hprodZ
    have hq128R : (128 : ℝ) * (q : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_lo
    have hqR128 : (128 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith only [hprodR, hy_hi, hq128R, hqR128]
  have hδ_m : ∀ (i₁ i₂ : Fin m) (r₁ r₂ : Fin q),
      δ_min ≤ distToInt (2 * θ + (((2 * a₀ + (b i₁ + b i₂) * (q : ℤ) +
        (r₁ : ℤ) + (r₂ : ℤ) + (k : ℤ) - 1 : ℤ) : ℝ) * α)) := by
    intro i₁ i₂ r₁ r₂
    refine hδ _ ?_
    have hb_bd : ∀ t : Fin m, |b t| ≤ ℓ + (s : ℤ) := fun t => by
      dsimp only [b]; split_ifs <;> (rw [abs_le]; constructor <;> omega)
    have h1' := abs_le.mp (hb_bd i₁); have h2' := abs_le.mp (hb_bd i₂)
    have hr1 : (0 : ℤ) ≤ (r₁ : ℤ) ∧ (r₁ : ℤ) < (q : ℤ) :=
      ⟨Int.natCast_nonneg _, by exact_mod_cast r₁.isLt⟩
    have hr2 : (0 : ℤ) ≤ (r₂ : ℤ) ∧ (r₂ : ℤ) < (q : ℤ) :=
      ⟨Int.natCast_nonneg _, by exact_mod_cast r₂.isLt⟩
    rw [ha₀_eq, hk_eq, abs_le]; constructor <;>
      nlinarith only
        [h1', h2', hr1, hr2, hq2_le, hq2_ge, hsq_le, hℓ_le, hy_lt_q1Z, hy_lo, hqZ128, hsZ8]
  obtain ⟨i₀, r₀, hir₀⟩ := exists_multi_block_good_box_stirling hα n (by omega) (m := m) (by omega)
    a₀ b hb_inj hspan_m hδ_pos.le hδ_m
  set x₁ : ℤ := a₀ + b i₀ * (q : ℤ) + (r₀ : ℤ)
  have hr0Z : (0 : ℤ) ≤ (r₀ : ℤ) ∧ (r₀ : ℤ) < (q : ℤ) :=
    ⟨Int.natCast_nonneg _, by exact_mod_cast r₀.isLt⟩
  -- Rule out `(i₀ : ℕ) < s` using `h0_contra`!
  have hi₀_ge : s ≤ (i₀ : ℕ) := by
    by_contra hlt
    push Not at hlt
    have hbi : b i₀ = ((i₀ : ℕ) : ℤ) - ((s / 2 : ℕ) : ℤ) := by dsimp only [b]; simp [hlt]
    have hi0Z : (0 : ℤ) ≤ (i₀ : ℤ) ∧ (i₀ : ℤ) ≤ (s : ℤ) - 1 := ⟨Int.natCast_nonneg _, by omega⟩
    have hx₁_eq : x₁ = (-(s : ℤ) + (i₀ : ℤ) - ((s / 2 : ℕ) : ℤ)) * (q : ℤ) - ((q / 2 : ℕ) : ℤ) +
      (r₀ : ℤ) := by
      dsimp only [x₁]; rw [ha₀_eq, hbi]; ring
    have hx₁0 : x₁ ≤ 0 := by
      rw [hx₁_eq]; nlinarith only [hi0Z, hs2_le, hs2_ge, hq2_le, hq2_ge, hr0Z, hqZ128, hsZ8]
    have hx₂0 : 0 ≤ x₁ + (k : ℤ) - 1 := by
      rw [hx₁_eq, hk_eq]; nlinarith only [hi0Z, hs2_le, hs2_ge, hq2_le, hq2_ge, hr0Z, hqZ128, hsZ8]
    obtain ⟨w, hw_end, _, hw_bd⟩ := poisson_box_decay_step hu hc1 hC_pos hε_pos hdet_up
      (by omega : 1 ≤ k) hx₁0 hx₂0 hM_pos hir₀
    have hmarg : (s / 4) * q - 2 ≤ min (0 - x₁).toNat (x₁ + (k : ℤ) - 1 - 0).toNat := by
      have hL1 : ((s / 4 : ℕ) : ℤ) * (q : ℤ) - 2 ≤ 0 - x₁ := by
        rw [hx₁_eq]; nlinarith only
          [hi0Z, hs2_le, hs2_ge, hs4_le, hq2_le, hq2_ge, hr0Z, hqZ128, hsZ8]
      have hR1 : ((s / 4 : ℕ) : ℤ) * (q : ℤ) - 2 ≤ x₁ + (k : ℤ) - 1 - 0 := by
        rw [hx₁_eq, hk_eq]; nlinarith only
          [hi0Z, hs2_le, hs2_ge, hs4_le, hq2_le, hq2_ge, hr0Z, hqZ128, hsZ8]
      have hcast_m : (((s / 4) * q - 2 : ℕ) : ℤ) ≤ ((s / 4 : ℕ) : ℤ) * (q : ℤ) - 2 := by
        have hs4 : 2 ≤ s / 4 := by omega
        have h1 : 2 ≤ (s / 4) * q := by nlinarith only [hs4, hq]
        rw [Int.ofNat_sub h1]; push_cast; rfl
      omega
    have hw_abs : |(w : ℝ)| ≤ 2 * (y : ℝ) := by
      have hwZ : |w| ≤ 2 * y := by
        rcases hw_end with rfl | rfl
        · rw [hx₁_eq, abs_le]; constructor <;>
            nlinarith only [hi0Z, hs2_le, hs2_ge, hq2_le, hq2_ge, hr0Z, hsq_le, hqZ128, hsZ8]
        · rw [hx₁_eq, hk_eq, abs_le]; constructor <;>
            nlinarith only [hi0Z, hs2_le, hs2_ge, hq2_le, hq2_ge, hr0Z, hsq_le, hqZ128, hsZ8]
      rw [← Int.cast_abs]; exact_mod_cast hwZ
    have huw : ‖u w‖ ≤ C_u * (1 + 2 * (y : ℝ)) ^ d_u :=
      (hpoly w).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) d_u) hCu_pos.le)
    have hexp_le :
        Real.exp (-L * ((min (0 - x₁).toNat (x₁ + (k : ℤ) - 1 - 0).toNat : ℕ) : ℝ) + ε * (k : ℝ)) ≤
        Real.exp (-L * ((((s / 4) * q - 2 : ℕ) : ℝ)) + ε * (k : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hmR : (((s / 4) * q - 2 : ℕ) : ℝ) ≤
          ((min (0 - x₁).toNat (x₁ + (k : ℤ) - 1 - 0).toNat : ℕ) : ℝ) := Nat.cast_le.mpr hmarg
      nlinarith only [hmR, hL0]
    have hcontra : ‖u 0‖ ≤ (2 * C_det / M_fac) *
        Real.exp (-L * ((((s / 4) * q - 2 : ℕ) : ℝ)) + ε * (k : ℝ)) *
        (C_u * (1 + 2 * (y : ℝ)) ^ d_u) :=
      hw_bd.trans (mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hcoeff_nn) huw
        (norm_nonneg _) (mul_nonneg hcoeff_nn (Real.exp_pos _).le))
    linarith only [hcontra, h0_contra]
  -- Hence `s ≤ i₀ < 2 * s`, so `y` lies in `[x₁, x₁ + k - 1]` with margin `≥ (s / 4) * q - 2`!
  have hbi : b i₀ = ℓ + (((i₀ : ℕ) - s : ℕ) : ℤ) - ((s / 2 : ℕ) : ℤ) := by
    dsimp only [b]; simp [not_lt.mpr hi₀_ge]
  have hi₀_lt : (i₀ : ℕ) - s < s := by have := i₀.isLt; omega
  have hi0Z : (0 : ℤ) ≤ (((i₀ : ℕ) - s : ℕ) : ℤ) ∧ (((i₀ : ℕ) - s : ℕ) : ℤ) ≤ (s : ℤ) - 1 :=
    ⟨Int.natCast_nonneg _, by omega⟩
  have hx₁_eq : x₁ = (ℓ - (s : ℤ) + (((i₀ : ℕ) - s : ℕ) : ℤ) - ((s / 2 : ℕ) : ℤ)) * (q : ℤ) -
      ((q / 2 : ℕ) : ℤ) + (r₀ : ℤ) := by
    dsimp only [x₁]; rw [ha₀_eq, hbi]; ring
  have hℓy : ℓ * (q : ℤ) ≤ y ∧ y ≤ ℓ * (q : ℤ) + (q : ℤ) - 1 := by
    constructor <;> linarith only [hℓ_eq, hℓ_rem0, hℓ_remq]
  have hx₁y : x₁ ≤ y := by
    rw [hx₁_eq]; nlinarith only [hi0Z, hs2_le, hs2_ge, hq2_le, hq2_ge, hr0Z, hℓy, hqZ128, hsZ8]
  have hx₂y : y ≤ x₁ + (k : ℤ) - 1 := by
    rw [hx₁_eq, hk_eq]; nlinarith only
      [hi0Z, hs2_le, hs2_ge, hq2_le, hq2_ge, hr0Z, hℓy, hqZ128, hsZ8]
  obtain ⟨w, hw_end, _, hw_bd⟩ := poisson_box_decay_step hu hc1 hC_pos hε_pos hdet_up
    (by omega : 1 ≤ k) hx₁y hx₂y hM_pos hir₀
  have hmarg : (s / 4) * q - 2 ≤ min (y - x₁).toNat (x₁ + (k : ℤ) - 1 - y).toNat := by
    have hL1 : ((s / 4 : ℕ) : ℤ) * (q : ℤ) - 2 ≤ y - x₁ := by
      rw [hx₁_eq]; nlinarith only
        [hi0Z, hs2_le, hs2_ge, hs4_le, hq2_le, hq2_ge, hr0Z, hℓy, hqZ128, hsZ8]
    have hR1 : ((s / 4 : ℕ) : ℤ) * (q : ℤ) - 2 ≤ x₁ + (k : ℤ) - 1 - y := by
      rw [hx₁_eq, hk_eq]; nlinarith only
        [hi0Z, hs2_le, hs2_ge, hs4_le, hq2_le, hq2_ge, hr0Z, hℓy, hqZ128, hsZ8]
    have hcast_m : (((s / 4) * q - 2 : ℕ) : ℤ) ≤ ((s / 4 : ℕ) : ℤ) * (q : ℤ) - 2 := by
      have hs4 : 2 ≤ s / 4 := by omega
      have h1 : 2 ≤ (s / 4) * q := by nlinarith only [hs4, hq]
      rw [Int.ofNat_sub h1]; push_cast; rfl
    omega
  have hw_abs : |(w : ℝ)| ≤ 2 * (y : ℝ) := by
    have hwZ : |w| ≤ 2 * y := by
      rcases hw_end with rfl | rfl
      · rw [hx₁_eq, abs_le]; constructor <;>
          nlinarith only [hi0Z, hs2_le, hs2_ge, hq2_le, hq2_ge, hr0Z, hℓy, hsq_le, hqZ128, hsZ8]
      · rw [hx₁_eq, hk_eq, abs_le]; constructor <;>
          nlinarith only [hi0Z, hs2_le, hs2_ge, hq2_le, hq2_ge, hr0Z, hℓy, hsq_le, hqZ128, hsZ8]
    rw [← Int.cast_abs]; exact_mod_cast hwZ
  have huw : ‖u w‖ ≤ C_u * (1 + 2 * (y : ℝ)) ^ d_u :=
    (hpoly w).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) d_u) hCu_pos.le)
  have hexp_le :
      Real.exp (-L * ((min (y - x₁).toNat (x₁ + (k : ℤ) - 1 - y).toNat : ℕ) : ℝ) + ε * (k : ℝ)) ≤
      Real.exp (-L * ((((s / 4) * q - 2 : ℕ) : ℝ)) + ε * (k : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hmR : (((s / 4) * q - 2 : ℕ) : ℝ) ≤
        ((min (y - x₁).toNat (x₁ + (k : ℤ) - 1 - y).toNat : ℕ) : ℝ) := Nat.cast_le.mpr hmarg
    nlinarith only [hmR, hL0]
  exact hw_bd.trans (mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hcoeff_nn) huw
    (norm_nonneg _) (mul_nonneg hcoeff_nn (Real.exp_pos _).le))

/-- Elementary asymptotic helper: for any `A ≥ 0`, `c > 0`, `B > 0`, `p : ℕ`, eventually
`A * q^p * exp (-c * q) < B`. -/
private theorem eventually_poly_mul_exp_lt {A c B : ℝ} (_hA : 0 ≤ A) (hc : 0 < c) (hB : 0 < B)
    (p : ℕ) : ∃ Q₀ : ℕ, ∀ q : ℕ, Q₀ ≤ q → A * ((q : ℝ) ^ p) * Real.exp (-c * (q : ℝ)) < B := by
  have hlim : Filter.Tendsto (fun x : ℝ => A * (x ^ p) * Real.exp (-c * x)) Filter.atTop (nhds 0) :=
    by
    have h1 : Filter.Tendsto (fun x : ℝ =>
      (c * x) ^ p * Real.exp (-(c * x))) Filter.atTop (nhds 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p).comp (Filter.tendsto_id.const_mul_atTop hc)
    have h2 : (fun x : ℝ => A * (x ^ p) * Real.exp (-c * x)) =
        fun x : ℝ => (A / c ^ p) * ((c * x) ^ p * Real.exp (-(c * x))) := by
      funext x; rw [mul_pow, neg_mul]; field_simp [(pow_pos hc p).ne']
    rw [h2]
    simpa only [mul_zero] using h1.const_mul (A / c ^ p)
  have hev := (hlim.comp tendsto_natCast_atTop_atTop).eventually (Iio_mem_nhds hB)
  rw [Filter.eventually_atTop] at hev
  exact hev

private theorem succ_le_bestApproxDenom {α : ℝ} (hα : Irrational α) (n : ℕ) :
    n + 1 ≤ bestApproxDenom hα n := by
  induction n with
  | zero => simp [bestApproxDenom_zero]
  | succ n ih =>
    have := bestApproxDenom_strictMono hα n
    omega


/-- Resonant subcase of `exp_decay_case1_step`, extracted to keep heartbeat counts small. -/
private theorem exp_decay_case1_step_res {α coupling θ E : ℝ} {u : ℤ → ℂ}
    (hα : Irrational α)
    (hu : IsAMSolution α coupling θ E u)
    (hc1 : 1 ≤ |coupling|)
    {β C_det C_u C_β : ℝ} {d_u n : ℕ} {y z : ℤ}
    (hβ_pos : 0 < β)
    (hL_ge : 2 * β ≤ Real.log |coupling|) (hL_pos : 0 < Real.log |coupling|)
    (hC_det_pos : 0 < C_det)
    (hdet_up : ∀ (k : ℕ) (x : ℝ),
      |dirichletDet α coupling x E k| ≤ C_det *
        Real.exp ((Real.log |coupling| + β / 1024) * (k : ℝ)))
    (hCu_pos : 0 < C_u) (hCu : ∀ x : ℤ, ‖u x‖ ≤ C_u * (1 + |(x : ℝ)|) ^ d_u)
    (hCβ_pos : 0 < C_β)
    (hBmin_pos : 0 < min ‖u 0‖ 1)
    (hq512 : 512 ≤ bestApproxDenom hα n)
    (hq1_exp : (bestApproxDenom hα (n + 1) : ℝ) ≤
      C_β * Real.exp ((17 / 16 : ℝ) * β * (bestApproxDenom hα n : ℝ)))
    (hQ1_bd : 2 * C_det * 16384 * Real.exp (3 * Real.log |coupling|) *
      (bestApproxDenom hα n : ℝ) ^ 14 * Real.exp (-(β / 128) * (bestApproxDenom hα n : ℝ)) < 1)
    (hQ2_bd : 2 * C_det * 16384 * C_u * (4 : ℝ) ^ d_u * Real.exp (3 * Real.log |coupling|) *
      (bestApproxDenom hα n : ℝ) ^ (14 + d_u) *
      Real.exp (-(β / 128) * (bestApproxDenom hα n : ℝ)) < min ‖u 0‖ 1)
    (hQ3_bd : 2 * C_det * (4 * (64 : ℝ) ^ 4 * 64 * Real.exp 1 * C_β) * C_u * (4 : ℝ) ^ d_u *
      Real.exp (5 * Real.log |coupling|) * (bestApproxDenom hα n : ℝ) ^ (27 + d_u) *
      Real.exp (-(β / 32) * (bestApproxDenom hα n : ℝ)) < min ‖u 0‖ 1)
    (hz_pos : (bestApproxDenom hα n : ℤ) / 4 < z)
    (hdiv_bd : ((|z / (bestApproxDenom hα n : ℤ)| + 6 : ℤ) : ℝ) * (bestApproxDenom hα n : ℝ) ≤
      3 * (y : ℝ) / 2 + 7 * (bestApproxDenom hα n : ℝ))
    (hspan_all : 3 * (y : ℝ) / 2 + 7 * (bestApproxDenom hα n : ℝ) ≤
      ((bestApproxDenom hα (n + 1) : ℝ) - 1) / 8)
    (hδ_all : ∀ K : ℤ,
      |K| ≤ 2 * ((|z / (bestApproxDenom hα n : ℤ)| + 7) * (bestApproxDenom hα n : ℤ)) →
      1 / (8 * (bestApproxDenom hα n : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2)) ≤
        distToInt (2 * θ + (K : ℝ) * α))
    (hM1_inv : 2 * C_det / ((1 / (bestApproxDenom hα n : ℝ)) *
      (1 / (64 * (bestApproxDenom hα n : ℝ) ^ 5)) ^ 2 *
      (2 * (1 / (8 * (bestApproxDenom hα n : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2))))) ≤
      2 * C_det * 16384 * (bestApproxDenom hα n : ℝ) ^ 14)
    (hnr : ¬ ((bestApproxDenom hα n : ℤ) - 2 *
      ((bestApproxDenom hα n / 2 - bestApproxDenom hα n / 64 : ℕ) : ℤ) ≤
        z % (bestApproxDenom hα n : ℤ) ∧
      z % (bestApproxDenom hα n : ℤ) ≤
        2 * ((bestApproxDenom hα n / 2 - bestApproxDenom hα n / 64 : ℕ) : ℤ))) :
    ∃ w : ℤ, |w - z| ≤ 3 * (bestApproxDenom hα n : ℤ) ∧
      ‖u z‖ ≤ Real.exp (-(β / 64) * (bestApproxDenom hα n : ℝ)) * ‖u w‖ := by
  set L : ℝ := Real.log |coupling|
  set ε : ℝ := β / 1024
  have hε_pos : 0 < ε := by positivity
  set B_min : ℝ := min ‖u 0‖ 1
  set q := bestApproxDenom hα n
  set q1 := bestApproxDenom hα (n + 1)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqZ_pos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr (by omega)
  have hq1_pos : (0 : ℝ) < (q1 : ℝ) :=
    Nat.cast_pos.mpr (by have := bestApproxDenom_strictMono hα n; omega)
  have hn_le_q : n + 1 ≤ q := succ_le_bestApproxDenom hα n
  have hn_le_qR : ((n + 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hn_le_q
  set δ1 : ℝ := 1 / (8 * (q : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2))
  have hδ1_pos : 0 < δ1 := by positivity
  set M_fac1 : ℝ := (1 / (q : ℝ)) * (1 / (64 * (q : ℝ) ^ 5)) ^ 2 * (2 * δ1)
  set h_cut_g : ℕ := q / 2 - q / 64
  set ℓ : ℤ := if z % (q : ℤ) < (q : ℤ) - 2 * (h_cut_g : ℤ) then z / (q : ℤ) else z / (q : ℤ) + 1
  have hℓ_ne : ℓ ≠ 0 := by
    have hz_eq := Int.mul_ediv_add_emod z (q : ℤ)
    have hrem0 := Int.emod_nonneg z hqZ_pos.ne'
    have hremq := Int.emod_lt_of_pos z hqZ_pos
    dsimp only [ℓ]; split_ifs with hlt
    · intro h0; rw [h0, mul_zero, zero_add] at hz_eq; omega
    · have : 0 ≤ z / (q : ℤ) := Int.ediv_nonneg (by omega) hqZ_pos.le
      omega
  have hz_res : |z - ℓ * (q : ℤ)| ≤ (q / 32 : ℕ) := by
    have hz_eq := Int.mul_ediv_add_emod z (q : ℤ)
    have hrem0 := Int.emod_nonneg z hqZ_pos.ne'
    have hremq := Int.emod_lt_of_pos z hqZ_pos
    dsimp only [ℓ]; split_ifs with hlt
    · rw [show z - (z / (q : ℤ)) * (q : ℤ) = z % (q : ℤ) by linarith, abs_of_nonneg hrem0]
      omega
    · push Not at hlt
      have hgt : 2 * (h_cut_g : ℤ) < z % (q : ℤ) := by
        by_contra hle; push Not at hle; exact hnr ⟨hlt, hle⟩
      rw [show z - (z / (q : ℤ) + 1) * (q : ℤ) = -((q : ℤ) - z % (q : ℤ)) by linarith,
        abs_neg, abs_of_nonneg (by omega)]
      omega
  have hℓ_abs : |ℓ| ≤ |z / (q : ℤ)| + 1 := by
    have hdiv_nn : 0 ≤ z / (q : ℤ) := Int.ediv_nonneg (by omega) hqZ_pos.le
    dsimp only [ℓ]; split_ifs
    · omega
    · rw [abs_of_nonneg (show 0 ≤ z / (q : ℤ) + 1 by omega), abs_of_nonneg hdiv_nn]
  -- Deep boost bound `ρ_boost ≤ exp (-L * (q / 8) + (β / 64) * q)`!
  set ρ_boost : ℝ := (2 * C_det / M_fac1) *
    Real.exp (-L * (((q / 2 - (3 * q / 8) - 2 : ℕ) : ℝ)) + ε * ((q - 1 : ℕ) : ℝ))
  have hρ_boost_le : ρ_boost ≤ Real.exp (-L * ((q / 8 : ℕ) : ℝ) + (β / 64) * (q : ℝ)) := by
    have hexp_b : Real.exp (-L * (((q / 2 - (3 * q / 8) - 2 : ℕ) : ℝ)) + ε * ((q - 1 : ℕ) : ℝ)) ≤
        Real.exp (3 * L) * Real.exp (-(β / 128) * (q : ℝ)) *
          Real.exp (-L * ((q / 8 : ℕ) : ℝ) + (β / 64) * (q : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hmg : ((q / 8 : ℕ) : ℝ) - 3 ≤ ((q / 2 - (3 * q / 8) - 2 : ℕ) : ℝ) := by
        have h1 : q / 8 ≤ q / 2 - (3 * q / 8) + 1 := by omega
        have h1R : ((q / 8 : ℕ) : ℝ) ≤ ((q / 2 - (3 * q / 8) : ℕ) : ℝ) + 1 := by exact_mod_cast h1
        have hsub : ((q / 2 - (3 * q / 8) - 2 : ℕ) : ℝ) = ((q / 2 - (3 * q / 8) : ℕ) : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        rw [hsub]; linarith only [h1R]
      have hqm1 : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.sub_le q 1)
      dsimp only [ε]; nlinarith only [hmg, hqm1, hL_pos, hβ_pos, hq_pos]
    calc ρ_boost
        ≤ (2 * C_det * 16384 * (q : ℝ) ^ 14) *
            (Real.exp (3 * L) * Real.exp (-(β / 128) * (q : ℝ)) *
              Real.exp (-L * ((q / 8 : ℕ) : ℝ) + (β / 64) * (q : ℝ))) := by
          dsimp only [ρ_boost]; gcongr
      _ = (2 * C_det * 16384 * Real.exp (3 * L) * (q : ℝ) ^ 14 * Real.exp (-(β / 128) * (q : ℝ))) *
            Real.exp (-L * ((q / 8 : ℕ) : ℝ) + (β / 64) * (q : ℝ)) := by ring
      _ ≤ 1 * Real.exp (-L * ((q / 8 : ℕ) : ℝ) + (β / 64) * (q : ℝ)) :=
          mul_le_mul_of_nonneg_right hQ1_bd.le (Real.exp_pos _).le
      _ = Real.exp (-L * ((q / 8 : ℕ) : ℝ) + (β / 64) * (q : ℝ)) := one_mul _
  have hmax_le : max (Real.exp (-L * ((q / 8 : ℕ) : ℝ))) ρ_boost ≤
      Real.exp (-L * ((q / 8 : ℕ) : ℝ) + (β / 64) * (q : ℝ)) :=
    max_le (Real.exp_le_exp.mpr (by nlinarith only [hβ_pos, hq_pos])) hρ_boost_le
  have h0_nr : ρ_boost * (C_u * (1 + (q : ℝ)) ^ d_u) < ‖u 0‖ := by
    have h2 : (1 + (q : ℝ)) ^ d_u ≤ (4 * (q : ℝ)) ^ d_u :=
      pow_le_pow_left₀ (by positivity)
        (by have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr (by omega); linarith only [hq1]) d_u
    have hexp_nr : Real.exp (-L * (((q / 2 - (3 * q / 8) - 2 : ℕ) : ℝ)) + ε * ((q - 1 : ℕ) : ℝ)) ≤
        Real.exp (3 * L) * Real.exp (-(β / 128) * (q : ℝ)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hmg : (q : ℝ) / 8 - 3 ≤ ((q / 2 - (3 * q / 8) - 2 : ℕ) : ℝ) := by
        have h1 : q ≤ 8 * (q / 2 - (3 * q / 8)) + 8 := by omega
        have h1R : (q : ℝ) ≤ 8 * (((q / 2 - (3 * q / 8) : ℕ) : ℝ)) + 8 := by exact_mod_cast h1
        have hsub : ((q / 2 - (3 * q / 8) - 2 : ℕ) : ℝ) = ((q / 2 - (3 * q / 8) : ℕ) : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        rw [hsub]; linarith only [h1R]
      have hqm1 : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.sub_le q 1)
      dsimp only [ε]; nlinarith only [hmg, hqm1, hL_ge, hβ_pos, hq_pos]
    calc ρ_boost * (C_u * (1 + (q : ℝ)) ^ d_u)
        ≤ (2 * C_det * 16384 * (q : ℝ) ^ 14) *
          (Real.exp (3 * L) * Real.exp (-(β / 128) * (q : ℝ))) *
            (C_u * (4 * (q : ℝ)) ^ d_u) := by
          dsimp only [ρ_boost]; gcongr
      _ = 2 * C_det * 16384 * C_u * (4 : ℝ) ^ d_u * Real.exp (3 * L) * (q : ℝ) ^ (14 + d_u) *
            Real.exp (-(β / 128) * (q : ℝ)) := by rw [mul_pow, pow_add]; ring
      _ < B_min := hQ2_bd
      _ ≤ ‖u 0‖ := min_le_left _ _
  set M_fac2 : ℝ := (1 / (4 * (q : ℝ))) * (1 / (64 * (q : ℝ) ^ 5)) ^ 2 *
    ((4 * δ1) / (64 * (q : ℝ) ^ 5)) ^ 2 * (1 / (Real.exp 1 * (q1 : ℝ)))
  have hM2_inv : 2 * C_det / M_fac2 ≤
      2 * C_det * (4 * (64 : ℝ) ^ 4 * 64 * Real.exp 1 * C_β) * (q : ℝ) ^ 27 *
        Real.exp ((17 / 16 : ℝ) * β * (q : ℝ)) := by
    have hM2_ge : 1 / ((4 * (64 : ℝ) ^ 4 * 64 * Real.exp 1 * C_β) * (q : ℝ) ^ 27 *
          Real.exp ((17 / 16 : ℝ) * β * (q : ℝ))) ≤ M_fac2 := by
      dsimp only [M_fac2, δ1]
      have hrew : (1 / (4 * (q : ℝ))) * (1 / (64 * (q : ℝ) ^ 5)) ^ 2 *
          ((4 * (1 / (8 * (q : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2)))) / (64 * (q : ℝ) ^ 5)) ^ 2 *
          (1 / (Real.exp 1 * (q1 : ℝ))) =
          1 / (4 * (64 : ℝ) ^ 4 * 4 * Real.exp 1 * (q : ℝ) ^ 23 * (((n + 1 : ℕ) : ℝ) ^ 4) *
            (q1 : ℝ)) := by
        field_simp [hq_pos.ne', hq1_pos.ne', (Real.exp_pos 1).ne']; ring
      rw [hrew]
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      have hn4 : (((n + 1 : ℕ) : ℝ) ^ 4) ≤ (q : ℝ) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hn_le_qR 4
      have hq1e := hq1_exp
      have h1 : 4 * (64 : ℝ) ^ 4 * 4 * Real.exp 1 * (q : ℝ) ^ 23 * (((n + 1 : ℕ) : ℝ) ^ 4) *
        (q1 : ℝ) ≤
          4 * (64 : ℝ) ^ 4 * 64 * Real.exp 1 * (q : ℝ) ^ 23 * ((q : ℝ) ^ 4) *
            (C_β * Real.exp ((17 / 16 : ℝ) * β * (q : ℝ))) := by gcongr; norm_num
      have hrew2 : 4 * (64 : ℝ) ^ 4 * 64 * Real.exp 1 * (q : ℝ) ^ 23 * (q : ℝ) ^ 4 *
          (C_β * Real.exp ((17 / 16 : ℝ) * β * (q : ℝ))) =
        (4 * (64 : ℝ) ^ 4 * 64 * Real.exp 1 * C_β) * (q : ℝ) ^ 27 *
          Real.exp ((17 / 16 : ℝ) * β * (q : ℝ)) := by ring
      linarith only [h1, hrew2]
    have hM2_pos : 0 < M_fac2 := lt_of_lt_of_le (by positivity) hM2_ge
    rw [div_le_iff₀ hM2_pos]
    have hmul := mul_le_mul_of_nonneg_left hM2_ge (by positivity : 0 ≤ 2 * C_det *
      (4 * (64 : ℝ) ^ 4 * 64 * Real.exp 1 * C_β) * (q : ℝ) ^ 27 *
      Real.exp ((17 / 16 : ℝ) * β * (q : ℝ)))
    have hsimpl : 2 * C_det * (4 * (64 : ℝ) ^ 4 * 64 * Real.exp 1 * C_β) * (q : ℝ) ^ 27 *
        Real.exp ((17 / 16 : ℝ) * β * (q : ℝ)) *
        (1 / ((4 * (64 : ℝ) ^ 4 * 64 * Real.exp 1 * C_β) * (q : ℝ) ^ 27 *
          Real.exp ((17 / 16 : ℝ) * β * (q : ℝ)))) = 2 * C_det := by
      field_simp [hq_pos.ne', hCβ_pos.ne', (Real.exp_pos _).ne']
    exact hsimpl.symm.le.trans hmul
  have hexp_res : Real.exp ((17 / 16 : ℝ) * β * (q : ℝ)) *
        Real.exp (-L * (((15 * q / 32 - 4 : ℕ) : ℝ)) + ε * ((2 * q - 1 : ℕ) : ℝ)) *
        Real.exp (-L * ((q / 8 : ℕ) : ℝ) + (β / 64) * (q : ℝ)) ≤
      Real.exp (5 * L) * Real.exp (-(β / 32) * (q : ℝ)) * Real.exp (-(β / 64) * (q : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h15 : 15 * (q : ℝ) / 32 - 5 ≤ ((15 * q / 32 - 4 : ℕ) : ℝ) := by
      have h1 : 15 * q ≤ 32 * (15 * q / 32) + 31 := by omega
      have h1R : 15 * (q : ℝ) ≤ 32 * ((15 * q / 32 : ℕ) : ℝ) + 31 := by exact_mod_cast h1
      have hsub : ((15 * q / 32 - 4 : ℕ) : ℝ) = ((15 * q / 32 : ℕ) : ℝ) - 4 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [hsub]; linarith only [h1R]
    have h8 : (q : ℝ) / 8 - 1 ≤ ((q / 8 : ℕ) : ℝ) := by
      have h1 : q ≤ 8 * (q / 8) + 7 := by omega
      have h1R : (q : ℝ) ≤ 8 * ((q / 8 : ℕ) : ℝ) + 7 := by exact_mod_cast h1
      linarith only [h1R]
    have h2q : ((2 * q - 1 : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by
      have : 2 * q - 1 ≤ 2 * q := Nat.sub_le _ 1
      exact_mod_cast this
    have hq512R : (512 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq512
    dsimp only [ε]; nlinarith only [h15, h8, h2q, hL_ge, hβ_pos, hq512R]
  have h0_res : (2 * C_det / M_fac2) *
        Real.exp (-L * (((15 * q / 32 - 4 : ℕ) : ℝ)) + ε * ((2 * q - 1 : ℕ) : ℝ)) *
        max (Real.exp (-L * ((q / 8 : ℕ) : ℝ))) ρ_boost * (C_u * (1 + 3 * (q : ℝ)) ^ d_u) < ‖u 0‖ :=
          by
    have h3q : (1 + 3 * (q : ℝ)) ^ d_u ≤ (4 * (q : ℝ)) ^ d_u :=
      pow_le_pow_left₀ (by positivity)
        (by have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr (by omega); linarith only [hq1]) d_u
    calc (2 * C_det / M_fac2) *
          Real.exp (-L * (((15 * q / 32 - 4 : ℕ) : ℝ)) + ε * ((2 * q - 1 : ℕ) : ℝ)) *
          max (Real.exp (-L * ((q / 8 : ℕ) : ℝ))) ρ_boost * (C_u * (1 + 3 * (q : ℝ)) ^ d_u)
        ≤ (2 * C_det * (4 * (64 : ℝ) ^ 4 * 64 * Real.exp 1 * C_β) * (q : ℝ) ^ 27 *
              Real.exp ((17 / 16 : ℝ) * β * (q : ℝ))) *
            Real.exp (-L * (((15 * q / 32 - 4 : ℕ) : ℝ)) + ε * ((2 * q - 1 : ℕ) : ℝ)) *
            Real.exp (-L * ((q / 8 : ℕ) : ℝ) + (β / 64) * (q : ℝ)) * (C_u * (4 * (q : ℝ)) ^ d_u) :=
              by gcongr
      _ = (2 * C_det * (4 * (64 : ℝ) ^ 4 * 64 * Real.exp 1 * C_β) * (q : ℝ) ^ 27) *
            (Real.exp ((17 / 16 : ℝ) * β * (q : ℝ)) *
              Real.exp (-L * (((15 * q / 32 - 4 : ℕ) : ℝ)) + ε * ((2 * q - 1 : ℕ) : ℝ)) *
              Real.exp (-L * ((q / 8 : ℕ) : ℝ) + (β / 64) * (q : ℝ))) *
                (C_u * (4 * (q : ℝ)) ^ d_u) := by ring
      _ ≤ (2 * C_det * (4 * (64 : ℝ) ^ 4 * 64 * Real.exp 1 * C_β) * (q : ℝ) ^ 27) *
            (Real.exp (5 * L) * Real.exp (-(β / 32) * (q : ℝ)) * Real.exp (-(β / 64) * (q : ℝ))) *
            (C_u * (4 * (q : ℝ)) ^ d_u) := by gcongr
      _ = (2 * C_det * (4 * (64 : ℝ) ^ 4 * 64 * Real.exp 1 * C_β) * C_u * (4 : ℝ) ^ d_u *
            Real.exp (5 * L) * (q : ℝ) ^ (27 + d_u) * Real.exp (-(β / 32) * (q : ℝ))) *
            Real.exp (-(β / 64) * (q : ℝ)) := by rw [mul_pow, pow_add]; ring
      _ < B_min * Real.exp (-(β / 64) * (q : ℝ)) := mul_lt_mul_of_pos_right hQ3_bd (Real.exp_pos _)
      _ ≤ B_min * 1 := mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (by nlinarith only [hβ_pos, hq_pos])) hBmin_pos.le
      _ ≤ ‖u 0‖ := by rw [mul_one]; exact min_le_left _ _
  obtain ⟨w, hw_dist, hw_bd⟩ := resonant_two_block_step hα hu hc1 hC_det_pos hε_pos hCu_pos
    hdet_up hCu n (by omega) z ℓ hℓ_ne hz_res
    (by
      have hle_ℓ : ((|ℓ| + 5 : ℤ) : ℝ) * (q : ℝ) ≤ ((|z / (q : ℤ)| + 6 : ℤ) : ℝ) * (q : ℝ) := by
        have : |ℓ| + 5 ≤ |z / (q : ℤ)| + 6 := by omega
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hq_pos.le
      linarith only [hle_ℓ, hdiv_bd, hspan_all])
    hδ1_pos (fun K hK => hδ_all K (by nlinarith only [hK, hℓ_abs, hqZ_pos])) h0_nr h0_res
  have hCu_ge_Bmin : B_min ≤ C_u * (1 + 3 * (q : ℝ)) ^ d_u := by
    have h0 := hCu 0
    simp only [Int.cast_zero, abs_zero, add_zero, one_pow, mul_one] at h0
    have h1 : (1 : ℝ) ≤ (1 + 3 * (q : ℝ)) ^ d_u := one_le_pow₀ (by linarith only [hq_pos])
    exact (min_le_left _ _).trans (h0.trans (by nlinarith only [hCu_pos, h1]))
  have hfac2_le : (2 * C_det / M_fac2) *
        Real.exp (-L * (((15 * q / 32 - 4 : ℕ) : ℝ)) + ε * ((2 * q - 1 : ℕ) : ℝ)) *
        max (Real.exp (-L * ((q / 8 : ℕ) : ℝ))) ρ_boost ≤
      Real.exp (-(β / 64) * (q : ℝ)) := by
    have h3q : (1 + 3 * (q : ℝ)) ^ d_u ≤ (4 * (q : ℝ)) ^ d_u :=
      pow_le_pow_left₀ (by positivity)
        (by have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr (by omega); linarith only [hq1]) d_u
    have hmul_lt : ((2 * C_det / M_fac2) *
        Real.exp (-L * (((15 * q / 32 - 4 : ℕ) : ℝ)) + ε * ((2 * q - 1 : ℕ) : ℝ)) *
        max (Real.exp (-L * ((q / 8 : ℕ) : ℝ))) ρ_boost) * (C_u * (1 + 3 * (q : ℝ)) ^ d_u) <
      B_min * Real.exp (-(β / 64) * (q : ℝ)) := by
      calc _ ≤ (2 * C_det * (4 * (64 : ℝ) ^ 4 * 64 * Real.exp 1 * C_β) * (q : ℝ) ^ 27 *
              Real.exp ((17 / 16 : ℝ) * β * (q : ℝ))) *
            Real.exp (-L * (((15 * q / 32 - 4 : ℕ) : ℝ)) + ε * ((2 * q - 1 : ℕ) : ℝ)) *
            Real.exp (-L * ((q / 8 : ℕ) : ℝ) + (β / 64) * (q : ℝ)) * (C_u * (4 * (q : ℝ)) ^ d_u) :=
              by gcongr
        _ = (2 * C_det * (4 * (64 : ℝ) ^ 4 * 64 * Real.exp 1 * C_β) * (q : ℝ) ^ 27) *
            (Real.exp ((17 / 16 : ℝ) * β * (q : ℝ)) *
              Real.exp (-L * (((15 * q / 32 - 4 : ℕ) : ℝ)) + ε * ((2 * q - 1 : ℕ) : ℝ)) *
              Real.exp (-L * ((q / 8 : ℕ) : ℝ) + (β / 64) * (q : ℝ))) *
                (C_u * (4 * (q : ℝ)) ^ d_u) := by ring
        _ ≤ (2 * C_det * (4 * (64 : ℝ) ^ 4 * 64 * Real.exp 1 * C_β) * (q : ℝ) ^ 27) *
            (Real.exp (5 * L) * Real.exp (-(β / 32) * (q : ℝ)) * Real.exp (-(β / 64) * (q : ℝ))) *
            (C_u * (4 * (q : ℝ)) ^ d_u) := by gcongr
        _ = (2 * C_det * (4 * (64 : ℝ) ^ 4 * 64 * Real.exp 1 * C_β) * C_u * (4 : ℝ) ^ d_u *
            Real.exp (5 * L) * (q : ℝ) ^ (27 + d_u) * Real.exp (-(β / 32) * (q : ℝ))) *
            Real.exp (-(β / 64) * (q : ℝ)) := by rw [mul_pow, pow_add]; ring
        _ < B_min * Real.exp (-(β / 64) * (q : ℝ)) :=
            mul_lt_mul_of_pos_right hQ3_bd (Real.exp_pos _)
    have hle_rhs : B_min * Real.exp (-(β / 64) * (q : ℝ)) ≤
        (C_u * (1 + 3 * (q : ℝ)) ^ d_u) * Real.exp (-(β / 64) * (q : ℝ)) :=
      mul_le_mul_of_nonneg_right hCu_ge_Bmin (Real.exp_pos _).le
    have hpos_cu : 0 < C_u * (1 + 3 * (q : ℝ)) ^ d_u := by positivity
    nlinarith only [hmul_lt, hle_rhs, hpos_cu]
  exact ⟨w, hw_dist, hw_bd.trans (mul_le_mul_of_nonneg_right hfac2_le (norm_nonneg _))⟩

/-- Single-step helper for Case 1 (`y / 2 ≤ z ≤ 3 * y / 2 + 1`). -/
private theorem exp_decay_case1_step {α coupling θ E : ℝ} {u : ℤ → ℂ}
    (hα : Irrational α)
    (hu : IsAMSolution α coupling θ E u)
    (hc1 : 1 ≤ |coupling|)
    {β L ε C_det C_u C_β B_min : ℝ} {d_u n : ℕ} {y z : ℤ}
    (hβ_pos : 0 < β) (hL_def : L = Real.log |coupling|)
    (hL_ge : 2 * β ≤ L) (hL_pos : 0 < L)
    (hε_def : ε = β / 1024) (hε_pos : 0 < ε)
    (hC_det_pos : 0 < C_det)
    (hdet_up : ∀ (k : ℕ) (x : ℝ),
      |dirichletDet α coupling x E k| ≤ C_det * Real.exp ((Real.log |coupling| + ε) * (k : ℝ)))
    (hCu_pos : 0 < C_u) (hCu : ∀ x : ℤ, ‖u x‖ ≤ C_u * (1 + |(x : ℝ)|) ^ d_u)
    (hCβ_pos : 0 < C_β)
    (hBmin_def : B_min = min ‖u 0‖ 1) (hBmin_pos : 0 < B_min)
    (hq512 : 512 ≤ bestApproxDenom hα n)
    (hq1_exp : (bestApproxDenom hα (n + 1) : ℝ) ≤
      C_β * Real.exp ((17 / 16 : ℝ) * β * (bestApproxDenom hα n : ℝ)))
    (hpart2_n : ∀ r : ℤ, |r| ≤ 4 * (bestApproxDenom hα n : ℤ) →
      1 / (4 * (bestApproxDenom hα n : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2)) ≤
        distToInt (2 * θ + (r : ℝ) * α))
    (hcase0 : ((63 * bestApproxDenom hα n / 64 : ℕ) : ℤ) < y)
    (hy_hi_q1 : y < ((bestApproxDenom hα (n + 1) / 64 : ℕ) : ℤ))
    (hcase1 : (y : ℝ) ≤ (bestApproxDenom hα (n + 1) : ℝ) / (200 * (((n + 1 : ℕ) : ℝ) ^ 2)))
    (hQ1_bd : 2 * C_det * 16384 * Real.exp (3 * L) * (bestApproxDenom hα n : ℝ) ^ 14 *
      Real.exp (-(β / 128) * (bestApproxDenom hα n : ℝ)) < 1)
    (hQ2_bd : 2 * C_det * 16384 * C_u * (4 : ℝ) ^ d_u * Real.exp (3 * L) *
      (bestApproxDenom hα n : ℝ) ^ (14 + d_u) *
      Real.exp (-(β / 128) * (bestApproxDenom hα n : ℝ)) < B_min)
    (hQ3_bd : 2 * C_det * (4 * (64 : ℝ) ^ 4 * 64 * Real.exp 1 * C_β) * C_u * (4 : ℝ) ^ d_u *
      Real.exp (5 * L) * (bestApproxDenom hα n : ℝ) ^ (27 + d_u) *
      Real.exp (-(β / 32) * (bestApproxDenom hα n : ℝ)) < B_min)
    (hz_lo : y / 2 ≤ z) (hz_hi : z ≤ 3 * y / 2 + 1) :
    ∃ w : ℤ, |w - z| ≤ 3 * (bestApproxDenom hα n : ℤ) ∧
      ‖u z‖ ≤ Real.exp (-(β / 64) * (bestApproxDenom hα n : ℝ)) * ‖u w‖ := by
  subst hL_def hε_def hBmin_def
  set L : ℝ := Real.log |coupling|
  set ε : ℝ := β / 1024
  set B_min : ℝ := min ‖u 0‖ 1
  set q := bestApproxDenom hα n
  set q1 := bestApproxDenom hα (n + 1)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqZ_pos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr (by omega)
  have hq1_pos : (0 : ℝ) < (q1 : ℝ) :=
    Nat.cast_pos.mpr (by have := bestApproxDenom_strictMono hα n; omega)
  have hn_le_q : n + 1 ≤ q := succ_le_bestApproxDenom hα n
  have hn_le_qR : ((n + 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hn_le_q
  have hy_pos : 0 < y := by omega
  have hq1_gt_63q : 63 * q < q1 := by omega
  have hq1_gt_63qR : 63 * (q : ℝ) < (q1 : ℝ) := by exact_mod_cast hq1_gt_63q
  have hy_gt_q_half : (q : ℝ) / 2 < (y : ℝ) := by
    have : (q : ℤ) < 2 * y := by omega
    have : (q : ℝ) < 2 * (y : ℝ) := by exact_mod_cast this
    linarith
  set δ1 : ℝ := 1 / (8 * (q : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2))
  have hδ1_pos : 0 < δ1 := by positivity
  have hz_pos : (q : ℤ) / 4 < z := by omega
  have hz_le_R : (z : ℝ) ≤ 3 * (y : ℝ) / 2 + 1 := by
    have : 2 * z ≤ 3 * y + 2 := by omega
    have : 2 * (z : ℝ) ≤ 3 * (y : ℝ) + 2 := by exact_mod_cast this
    linarith
  have hq_lt_y : (q : ℝ) < 2 * (y : ℝ) := by linarith
  have hdiv_bd : ((|z / (q : ℤ)| + 6 : ℤ) : ℝ) * (q : ℝ) ≤ 3 * (y : ℝ) / 2 + 7 * (q : ℝ) := by
    have hz_nn : 0 ≤ z := by omega
    have hdiv_nn : 0 ≤ z / (q : ℤ) := Int.ediv_nonneg hz_nn hqZ_pos.le
    have hdiv_le : (z / (q : ℤ)) * (q : ℤ) ≤ z := by
      have := Int.emod_nonneg z hqZ_pos.ne'
      linarith [Int.mul_ediv_add_emod z (q : ℤ)]
    have hdivR : ((z / (q : ℤ) : ℤ) : ℝ) * (q : ℝ) ≤ (z : ℝ) := by exact_mod_cast hdiv_le
    have h1q : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr (by omega)
    rw [abs_of_nonneg hdiv_nn]; push_cast; linarith only [hdivR, hz_le_R, h1q]
  have hspan_all : 3 * (y : ℝ) / 2 + 7 * (q : ℝ) ≤ ((q1 : ℝ) - 1) / 8 := by
    have hn1_ge : (1 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) ^ 2) := by
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
      nlinarith
    have hy_q1 : (y : ℝ) ≤ (q1 : ℝ) / 200 :=
      hcase1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith))
    have hq1_big : (1000 : ℝ) ≤ (q1 : ℝ) := by
      have : (512 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq512
      linarith
    linarith
  have hδ_all : ∀ K : ℤ, |K| ≤ 2 * ((|z / (q : ℤ)| + 7) * (q : ℤ)) →
      δ1 ≤ distToInt (2 * θ + (K : ℝ) * α) := by
    intro K hK
    refine isGoodPhase_small_shift_ge hα hpart2_n K ?_
    have hKR : |(K : ℝ)| ≤ 2 * (((|z / (q : ℤ)| + 7 : ℤ) : ℝ) * (q : ℝ)) := by
      rw [← Int.cast_abs]; exact_mod_cast hK
    have h1 : 2 * (((|z / (q : ℤ)| + 7 : ℤ) : ℝ) * (q : ℝ)) ≤ 3 * (y : ℝ) + 16 * (q : ℝ) := by
      have : ((|z / (q : ℤ)| + 7 : ℤ) : ℝ) * (q : ℝ) =
          ((|z / (q : ℤ)| + 6 : ℤ) : ℝ) * (q : ℝ) + (q : ℝ) := by push_cast; ring
      linarith
    have h2 : 3 * (y : ℝ) + 16 * (q : ℝ) ≤ 20 * (y : ℝ) := by
      have : (q : ℝ) ≤ (64 / 63 : ℝ) * (y : ℝ) := by
        have : 63 * (q : ℤ) ≤ 64 * y := by omega
        have : 63 * (q : ℝ) ≤ 64 * (y : ℝ) := by exact_mod_cast this
        linarith
      linarith
    have h3 : 20 * (y : ℝ) ≤ (q1 : ℝ) / (10 * (((n + 1 : ℕ) : ℝ) ^ 2)) := by
      have hmul := mul_le_mul_of_nonneg_left hcase1 (by norm_num : (0 : ℝ) ≤ 20)
      have hrew : 20 * ((q1 : ℝ) / (200 * (((n + 1 : ℕ) : ℝ) ^ 2))) =
          (q1 : ℝ) / (10 * (((n + 1 : ℕ) : ℝ) ^ 2)) := by ring
      linarith
    have h4 : (q1 : ℝ) / (10 * (((n + 1 : ℕ) : ℝ) ^ 2)) ≤
        ((q1 : ℝ) - 1) / (8 * (((n + 1 : ℕ) : ℝ) ^ 2)) := by
      have hq1_big : (10 : ℝ) ≤ (q1 : ℝ) := by
        have : (512 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq512
        linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hnn : (0 : ℝ) < (((n + 1 : ℕ) : ℝ) ^ 2) := by positivity
      nlinarith only [hq1_big, hnn]
    linarith only [hKR, h1, h2, h3, h4]
  -- Bounds on `M_fac1` (`≥ 1 / (16384 * q^14)`) and `M_fac2`!
  set M_fac1 : ℝ := (1 / (q : ℝ)) * (1 / (64 * (q : ℝ) ^ 5)) ^ 2 * (2 * δ1)
  have hM1_ge : 1 / (16384 * (q : ℝ) ^ 14) ≤ M_fac1 := by
    dsimp only [M_fac1, δ1]
    have hrew : (1 / (q : ℝ)) * (1 / (64 * (q : ℝ) ^ 5)) ^ 2 *
        (2 * (1 / (8 * (q : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2)))) =
        1 / (16384 * (q : ℝ) ^ 12 * (((n + 1 : ℕ) : ℝ) ^ 2)) := by
      field_simp [hq_pos.ne']; ring
    rw [hrew]
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    have hn2 : (((n + 1 : ℕ) : ℝ) ^ 2) ≤ (q : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hn_le_qR 2
    calc 16384 * (q : ℝ) ^ 12 * (((n + 1 : ℕ) : ℝ) ^ 2)
        ≤ 16384 * (q : ℝ) ^ 12 * (q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hn2 (by positivity)
      _ = 16384 * (q : ℝ) ^ 14 := by ring
  have hM1_pos : 0 < M_fac1 := lt_of_lt_of_le (by positivity) hM1_ge
  have hM1_inv : 2 * C_det / M_fac1 ≤ 2 * C_det * 16384 * (q : ℝ) ^ 14 := by
    rw [div_le_iff₀ hM1_pos]
    have hmul := mul_le_mul_of_nonneg_left hM1_ge
      (by positivity : 0 ≤ 2 * C_det * 16384 * (q : ℝ) ^ 14)
    have hsimpl : 2 * C_det * 16384 * (q : ℝ) ^ 14 * (1 / (16384 * (q : ℝ) ^ 14)) = 2 * C_det := by
      field_simp [hq_pos.ne']
    exact hsimpl.symm.le.trans hmul
  -- Check non-resonant vs resonant for `z % q`:
  set h_cut_g : ℕ := q / 2 - q / 64
  by_cases hnr : (q : ℤ) - 2 * (h_cut_g : ℤ) ≤ z % (q : ℤ) ∧ z % (q : ℤ) ≤ 2 * (h_cut_g : ℤ)
  · -- General non-resonant (`h_cut = 31 q / 64`)!
    have hρ_le : (2 * C_det / M_fac1) *
          Real.exp (-L * (((q / 2 - h_cut_g - 2 : ℕ) : ℝ)) + ε * ((q - 1 : ℕ) : ℝ)) *
          (C_u * (1 + (q : ℝ)) ^ d_u) <
        B_min * Real.exp (-(β / 64) * (q : ℝ)) := by
      have h2 : (1 + (q : ℝ)) ^ d_u ≤ (4 * (q : ℝ)) ^ d_u :=
        pow_le_pow_left₀ (by positivity)
          (by have hq1 : (1 : ℝ) ≤ (q : ℝ) :=
            Nat.one_le_cast.mpr (by omega); linarith only [hq1]) d_u
      have h3 : Real.exp (-L * (((q / 2 - h_cut_g - 2 : ℕ) : ℝ)) + ε * ((q - 1 : ℕ) : ℝ)) ≤
          Real.exp (3 * L) * Real.exp (-(β / 128) * (q : ℝ)) * Real.exp (-(β / 64) * (q : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hmg : (q : ℝ) / 64 - 3 ≤ ((q / 2 - h_cut_g - 2 : ℕ) : ℝ) := by
          have h1 : q ≤ 64 * (q / 2 - h_cut_g) + 64 := by omega
          have h1R : (q : ℝ) ≤ 64 * (((q / 2 - h_cut_g : ℕ) : ℝ)) + 64 := by exact_mod_cast h1
          have hsub : ((q / 2 - h_cut_g - 2 : ℕ) : ℝ) = ((q / 2 - h_cut_g : ℕ) : ℝ) - 2 := by
            rw [Nat.cast_sub (by omega)]; norm_num
          rw [hsub]; linarith only [h1R]
        have hqm1 : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.sub_le q 1)
        dsimp only [ε]; nlinarith only [hmg, hqm1, hL_ge, hβ_pos, hq_pos]
      calc (2 * C_det / M_fac1) *
            Real.exp (-L * (((q / 2 - h_cut_g - 2 : ℕ) : ℝ)) + ε * ((q - 1 : ℕ) : ℝ)) *
            (C_u * (1 + (q : ℝ)) ^ d_u)
          ≤ (2 * C_det * 16384 * (q : ℝ) ^ 14) *
              (Real.exp (3 * L) * Real.exp (-(β / 128) * (q : ℝ)) * Real.exp (-(β / 64) * (q : ℝ)))
                *
              (C_u * (4 * (q : ℝ)) ^ d_u) := by gcongr
        _ = (2 * C_det * 16384 * C_u * (4 : ℝ) ^ d_u * Real.exp (3 * L) * (q : ℝ) ^ (14 + d_u) *
              Real.exp (-(β / 128) * (q : ℝ))) * Real.exp (-(β / 64) * (q : ℝ)) := by
            rw [mul_pow, pow_add]; ring
        _ < B_min * Real.exp (-(β / 64) * (q : ℝ)) :=
            mul_lt_mul_of_pos_right hQ2_bd (Real.exp_pos _)
    have h0_c : (2 * C_det / M_fac1) *
          Real.exp (-L * (((q / 2 - h_cut_g - 2 : ℕ) : ℝ)) + ε * ((q - 1 : ℕ) : ℝ)) *
          (C_u * (1 + (q : ℝ)) ^ d_u) < ‖u 0‖ :=
      hρ_le.trans_le ((mul_le_of_le_one_right hBmin_pos.le
        (Real.exp_le_one_iff.mpr (by nlinarith only [hβ_pos, hq_pos]))).trans (min_le_left _ _))
    obtain ⟨w, hw_dist, hw_bd⟩ := nonres_split_step hα hu hc1 hC_det_pos hε_pos hCu_pos hdet_up hCu
      n (by omega) h_cut_g (by omega) (by omega) z hnr.1 hnr.2
      (by
        have hle_z : ((|z / (q : ℤ)| + 2 : ℤ) : ℝ) * (q : ℝ) ≤
            ((|z / (q : ℤ)| + 6 : ℤ) : ℝ) * (q : ℝ) := by
          push_cast; nlinarith only [hq_pos]
        linarith only [hle_z, hdiv_bd, hspan_all])
      hδ1_pos
      (fun K hK => hδ_all K (by nlinarith only [hK, hqZ_pos])) h0_c
    -- Also `1 ≤ C_u * (1 + q)^d_u`? Not needed: prove directly that the factor without `C_u *
    -- (1+q)^d_u` is `≤ exp(-(β/64) q)` using `hQ₁`!
    have hfac_le : (2 * C_det / M_fac1) *
          Real.exp (-L * (((q / 2 - h_cut_g - 2 : ℕ) : ℝ)) + ε * ((q - 1 : ℕ) : ℝ)) ≤
        Real.exp (-(β / 64) * (q : ℝ)) := by
      have h3 : Real.exp (-L * (((q / 2 - h_cut_g - 2 : ℕ) : ℝ)) + ε * ((q - 1 : ℕ) : ℝ)) ≤
          Real.exp (3 * L) * Real.exp (-(β / 128) * (q : ℝ)) * Real.exp (-(β / 64) * (q : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hmg : (q : ℝ) / 64 - 3 ≤ ((q / 2 - h_cut_g - 2 : ℕ) : ℝ) := by
          have h1 : q ≤ 64 * (q / 2 - h_cut_g) + 64 := by omega
          have h1R : (q : ℝ) ≤ 64 * (((q / 2 - h_cut_g : ℕ) : ℝ)) + 64 := by exact_mod_cast h1
          have hsub : ((q / 2 - h_cut_g - 2 : ℕ) : ℝ) = ((q / 2 - h_cut_g : ℕ) : ℝ) - 2 := by
            rw [Nat.cast_sub (by omega)]; norm_num
          rw [hsub]; linarith
        have hqm1 : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.sub_le q 1)
        dsimp only [ε]; nlinarith only [hmg, hqm1, hL_ge, hβ_pos, hq_pos]
      calc (2 * C_det / M_fac1) *
            Real.exp (-L * (((q / 2 - h_cut_g - 2 : ℕ) : ℝ)) + ε * ((q - 1 : ℕ) : ℝ))
          ≤ (2 * C_det * 16384 * (q : ℝ) ^ 14) *
              (Real.exp (3 * L) * Real.exp (-(β / 128) * (q : ℝ)) * Real.exp (-(β / 64) * (q : ℝ)))
                := by gcongr
        _ = (2 * C_det * 16384 * Real.exp (3 * L) * (q : ℝ) ^ 14 * Real.exp (-(β / 128) * (q : ℝ)))
            *
              Real.exp (-(β / 64) * (q : ℝ)) := by ring
        _ ≤ 1 * Real.exp (-(β / 64) * (q : ℝ)) :=
            mul_le_mul_of_nonneg_right hQ1_bd.le (Real.exp_pos _).le
        _ = Real.exp (-(β / 64) * (q : ℝ)) := one_mul _
    exact ⟨w, hw_dist.trans (by omega),
      hw_bd.trans (mul_le_mul_of_nonneg_right hfac_le (norm_nonneg _))⟩
  · exact exp_decay_case1_step_res hα hu hc1 hβ_pos hL_ge hL_pos hC_det_pos hdet_up
      hCu_pos hCu hCβ_pos hBmin_pos hq512 hq1_exp hQ1_bd hQ2_bd hQ3_bd hz_pos hdiv_bd
      hspan_all hδ_all hM1_inv hnr
/-- **Case 1 helper** (`63 * q / 64 < y ≤ q1 / (200 (n + 1)^2)`): extracted from
`exp_decay_pos_of_isGoodPhase` to keep proof terms modular and fast. -/
private theorem exp_decay_case1 {α coupling θ E : ℝ} {u : ℤ → ℂ}
    (hα : Irrational α)
    (hu : IsAMSolution α coupling θ E u)
    (hc1 : 1 ≤ |coupling|)
    {β L ε C_det C_u C_β B_min : ℝ} {d_u n : ℕ} {y : ℤ}
    (hβ_pos : 0 < β) (hL_def : L = Real.log |coupling|)
    (hL_ge : 2 * β ≤ L) (hL_pos : 0 < L)
    (hε_def : ε = β / 1024) (hε_pos : 0 < ε)
    (hC_det_ge1 : 1 ≤ C_det) (hC_det_pos : 0 < C_det)
    (hdet_up : ∀ (k : ℕ) (x : ℝ),
      |dirichletDet α coupling x E k| ≤ C_det * Real.exp ((Real.log |coupling| + ε) * (k : ℝ)))
    (hCu_pos : 0 < C_u) (hCu : ∀ x : ℤ, ‖u x‖ ≤ C_u * (1 + |(x : ℝ)|) ^ d_u)
    (hCβ_ge1 : 1 ≤ C_β) (hCβ_pos : 0 < C_β)
    (hBmin_def : B_min = min ‖u 0‖ 1) (hBmin_pos : 0 < B_min)
    (hq512 : 512 ≤ bestApproxDenom hα n)
    (hq1_exp : (bestApproxDenom hα (n + 1) : ℝ) ≤
      C_β * Real.exp ((17 / 16 : ℝ) * β * (bestApproxDenom hα n : ℝ)))
    (hpart2_n : ∀ r : ℤ, |r| ≤ 4 * (bestApproxDenom hα n : ℤ) →
      1 / (4 * (bestApproxDenom hα n : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2)) ≤
        distToInt (2 * θ + (r : ℝ) * α))
    (hcase0 : ((63 * bestApproxDenom hα n / 64 : ℕ) : ℤ) < y)
    (hy_hi_q1 : y < ((bestApproxDenom hα (n + 1) / 64 : ℕ) : ℤ))
    (hcase1 : (y : ℝ) ≤ (bestApproxDenom hα (n + 1) : ℝ) / (200 * (((n + 1 : ℕ) : ℝ) ^ 2)))
    (hQ1_bd : 2 * C_det * 16384 * Real.exp (3 * L) * (bestApproxDenom hα n : ℝ) ^ 14 *
      Real.exp (-(β / 128) * (bestApproxDenom hα n : ℝ)) < 1)
    (hQ2_bd : 2 * C_det * 16384 * C_u * (4 : ℝ) ^ d_u * Real.exp (3 * L) *
      (bestApproxDenom hα n : ℝ) ^ (14 + d_u) *
      Real.exp (-(β / 128) * (bestApproxDenom hα n : ℝ)) < B_min)
    (hQ3_bd : 2 * C_det * (4 * (64 : ℝ) ^ 4 * 64 * Real.exp 1 * C_β) * C_u * (4 : ℝ) ^ d_u *
      Real.exp (5 * L) * (bestApproxDenom hα n : ℝ) ^ (27 + d_u) *
      Real.exp (-(β / 32) * (bestApproxDenom hα n : ℝ)) < B_min)
    (hQ4_bd : 2 * C_det * (4 * (64 : ℝ) ^ 4 * (16 * 25600 : ℝ) ^ 3 * Real.exp 1) * C_u *
      (135 : ℝ) ^ d_u * Real.exp (5 * L) * (bestApproxDenom hα n : ℝ) ^ (45 + d_u) *
      Real.exp (-(β / 128) * (bestApproxDenom hα n : ℝ)) < B_min)
    (hYp : 2 * C_det * 16 * C_β * C_u * (3 : ℝ) ^ d_u * Real.exp (3 * L) *
      (y : ℝ) ^ (3 + d_u) * Real.exp (-(β / 4096) * (y : ℝ)) < B_min) :
    ‖u y‖ ≤ Real.exp (-(β / 65536) * (y : ℝ)) := by
  subst hL_def hε_def hBmin_def
  set L : ℝ := Real.log |coupling|
  set ε : ℝ := β / 1024
  set B_min : ℝ := min ‖u 0‖ 1
  set q := bestApproxDenom hα n
  set q1 := bestApproxDenom hα (n + 1)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqZ_pos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr (by omega)
  have hq1_pos : (0 : ℝ) < (q1 : ℝ) :=
    Nat.cast_pos.mpr (by have := bestApproxDenom_strictMono hα n; omega)
  have hn_le_q : n + 1 ≤ q := succ_le_bestApproxDenom hα n
  have hn_le_qR : ((n + 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hn_le_q
  have hy_pos : 0 < y := by omega
  have hq1_gt_63q : 63 * q < q1 := by omega
  have hq1_gt_63qR : 63 * (q : ℝ) < (q1 : ℝ) := by exact_mod_cast hq1_gt_63q
  have hy_gt_q_half : (q : ℝ) / 2 < (y : ℝ) := by
    have : (q : ℤ) < 2 * y := by omega
    have : (q : ℝ) < 2 * (y : ℝ) := by exact_mod_cast this
    linarith
  have hstep_z : ∀ z : ℤ, y / 2 ≤ z → z ≤ 3 * y / 2 + 1 →
      ∃ w : ℤ, |w - z| ≤ 3 * (q : ℤ) ∧ ‖u z‖ ≤ Real.exp (-(β / 64) * (q : ℝ)) * ‖u w‖ :=
    fun z hz_lo hz_hi =>
      exp_decay_case1_step hα hu hc1 hβ_pos rfl hL_ge hL_pos rfl hε_pos hC_det_pos
        hdet_up hCu_pos hCu hCβ_pos rfl hBmin_pos hq512 hq1_exp hpart2_n hcase0 hy_hi_q1
        hcase1 hQ1_bd hQ2_bd hQ3_bd hz_lo hz_hi
  -- Now finish Case 1: either `y ≤ 12 * q` (1 step!) or `y > 12 * q` (`poisson_walk_iteration`!)
  by_cases hy12 : y ≤ 12 * (q : ℤ)
  · obtain ⟨w, hw_dist, hw_bd⟩ := hstep_z y (by omega) (by omega)
    have hw_abs : |(w : ℝ)| ≤ 15 * (q : ℝ) := by
      have hwZ : |w| ≤ 15 * (q : ℤ) := by
        have := abs_le.mp hw_dist; rw [abs_le]; constructor <;> omega
      rw [← Int.cast_abs]; exact_mod_cast hwZ
    have huw : ‖u w‖ ≤ C_u * (1 + 15 * (q : ℝ)) ^ d_u :=
      (hCu w).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) d_u) hCu_pos.le)
    -- Use `hY_poly` on `q` (`q ≥ Y_poly`): `C_u * (1 + 15 q)^d_u ≤ C_u * (3 * (6 q))^d_u` — even
    -- simpler:
    -- `C_u * (1 + 15 q)^d_u * exp (-(β/128) q) ≤ 1` from `hQ₄` (which has `(135 q)^d_u`!)!
    have hpoly_kill : C_u * (1 + 15 * (q : ℝ)) ^ d_u * Real.exp (-(β / 128) * (q : ℝ)) ≤ 1 := by
      have h1 : (1 + 15 * (q : ℝ)) ^ d_u ≤ (135 * (q : ℝ)) ^ d_u :=
        pow_le_pow_left₀ (by positivity)
          (by have : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr (by omega); linarith) d_u
      have hbig : (1 : ℝ) ≤ 2 * C_det * (4 * (64 : ℝ) ^ 4 * (16 * 25600 : ℝ) ^ 3 * Real.exp 1) *
          Real.exp (5 * L) * (q : ℝ) ^ 45 := by
        have hb1 : (1 : ℝ) ≤ 2 * C_det := by linarith only [hC_det_ge1]
        have hb2 : (1 : ℝ) ≤ 4 * (64 : ℝ) ^ 4 * (16 * 25600 : ℝ) ^ 3 * Real.exp 1 := by
          have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
          linarith only [this]
        have hb3 : (1 : ℝ) ≤ Real.exp (5 * L) := Real.one_le_exp (by positivity)
        have hb4 : (1 : ℝ) ≤ (q : ℝ) ^ 45 := one_le_pow₀ (Nat.one_le_cast.mpr (by omega))
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hb1 hb2) hb3) hb4
      calc C_u * (1 + 15 * (q : ℝ)) ^ d_u * Real.exp (-(β / 128) * (q : ℝ))
          ≤ 1 * (C_u * (135 * (q : ℝ)) ^ d_u * Real.exp (-(β / 128) * (q : ℝ))) := by
            rw [one_mul]; gcongr
        _ ≤ (2 * C_det * (4 * (64 : ℝ) ^ 4 * (16 * 25600 : ℝ) ^ 3 * Real.exp 1) * Real.exp (5 * L) *
              (q : ℝ) ^ 45) * (C_u * (135 * (q : ℝ)) ^ d_u * Real.exp (-(β / 128) * (q : ℝ))) :=
              mul_le_mul_of_nonneg_right hbig (by positivity)
        _ = 2 * C_det * (4 * (64 : ℝ) ^ 4 * (16 * 25600 : ℝ) ^ 3 * Real.exp 1) * C_u *
            (135 : ℝ) ^ d_u *
              Real.exp (5 * L) * (q : ℝ) ^ (45 + d_u) * Real.exp (-(β / 128) * (q : ℝ)) := by
              rw [mul_pow, pow_add]; ring
        _ ≤ B_min := hQ4_bd.le
        _ ≤ 1 := min_le_right _ _
    have hy_le12 : (y : ℝ) ≤ 12 * (q : ℝ) := by exact_mod_cast hy12
    calc ‖u y‖
        ≤ Real.exp (-(β / 64) * (q : ℝ)) * (C_u * (1 + 15 * (q : ℝ)) ^ d_u) :=
          hw_bd.trans (mul_le_mul_of_nonneg_left huw (Real.exp_pos _).le)
      _ = (C_u * (1 + 15 * (q : ℝ)) ^ d_u * Real.exp (-(β / 128) * (q : ℝ))) *
            Real.exp (-(β / 128) * (q : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ 1 * Real.exp (-(β / 128) * (q : ℝ)) :=
          mul_le_mul_of_nonneg_right hpoly_kill (Real.exp_pos _).le
      _ = Real.exp (-(β / 128) * (q : ℝ)) := one_mul _
      _ ≤ Real.exp (-(β / 65536) * (y : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith only [hβ_pos, hq_pos, hy_le12])
  · -- `y > 12 * q`: `poisson_walk_iteration` on `[y / 2, 3 * y / 2 + 1]` with `R = 3 * q`!
    push Not at hy12
    set t : ℕ := (y / (8 * (q : ℤ))).toNat
    have ht_cast : (t : ℤ) = y / (8 * (q : ℤ)) :=
      Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by omega))
    have ht_ge1 : 1 ≤ t := by
      have h1 := Int.mul_ediv_add_emod y (8 * (q : ℤ))
      have h2 := Int.emod_lt_of_pos y (show (0 : ℤ) < 8 * (q : ℤ) by omega)
      nlinarith only [ht_cast, h1, h2, hy12, hqZ_pos]
    have h8tq : 8 * ((t : ℤ) * (q : ℤ)) ≤ y := by
      have h1 := Int.mul_ediv_add_emod y (8 * (q : ℤ))
      have h2 := Int.emod_nonneg y (show (8 * (q : ℤ)) ≠ 0 by omega)
      rw [← ht_cast] at h1; linarith only [h1, h2]
    have h3tq : (t : ℤ) * ((3 * q : ℕ) : ℤ) = 3 * ((t : ℤ) * (q : ℤ)) := by push_cast; ring
    have hy2 : 2 * (y / 2) ≤ y ∧ y ≤ 2 * (y / 2) + 1 := by omega
    have h3y2 : 2 * (3 * y / 2) ≤ 3 * y ∧ 3 * y ≤ 2 * (3 * y / 2) + 1 := by omega
    have hq512Z : (512 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq512
    have hwalk := poisson_walk_iteration (u := u) (a := y / 2) (b := 3 * y / 2 + 1) (R := 3 * q)
      (by omega) (ρ := Real.exp (-(β / 64) * (q : ℝ))) (B := C_u * (1 + 2 * (y : ℝ)) ^ d_u)
      (Real.exp_pos _).le (by positivity)
      (fun z hza hzb => by
        obtain ⟨w, hw1, hw2⟩ := hstep_z z hza hzb
        exact ⟨w, by exact_mod_cast hw1, hw2⟩)
      (fun w hwa hwb => by
        have hw_abs : |(w : ℝ)| ≤ 2 * (y : ℝ) := by
          have hwZ : |w| ≤ 2 * y := by rw [abs_le]; constructor <;> omega
          rw [← Int.cast_abs]; exact_mod_cast hwZ
        exact (hCu w).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith only [hw_abs]) d_u) hCu_pos.le))
      t y
      (by rw [h3tq]; linarith only [h8tq, hy2, hy12, hq512Z])
      (by rw [h3tq]; linarith only [h8tq, h3y2, hy12, hq512Z])
    have htq_ge : (y : ℝ) / 16 ≤ (t : ℝ) * (q : ℝ) := by
      have h1 := Int.mul_ediv_add_emod y (8 * (q : ℤ))
      have h2 := Int.emod_lt_of_pos y (show (0 : ℤ) < 8 * (q : ℤ) by omega)
      have htZ : (1 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht_ge1
      have hZ : y ≤ 16 * (t : ℤ) * (q : ℤ) := by
        rw [← ht_cast] at h1; nlinarith only [h1, h2, htZ, hqZ_pos]
      have hR : (y : ℝ) ≤ 16 * (t : ℝ) * (q : ℝ) := by exact_mod_cast hZ
      linarith only [hR]
    have hpoly_y : C_u * (1 + 2 * (y : ℝ)) ^ d_u * Real.exp (-(β / 4096) * (y : ℝ)) ≤ 1 := by
      have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_pos
      have h1 : (1 + 2 * (y : ℝ)) ^ d_u ≤ (3 * (y : ℝ)) ^ d_u :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hy1]) d_u
      have hbig : (1 : ℝ) ≤ 2 * C_det * 16 * C_β * Real.exp (3 * L) * (y : ℝ) ^ 3 := by
        have hb1 : (1 : ℝ) ≤ 2 * C_det := by linarith only [hC_det_ge1]
        have hb2 : (1 : ℝ) ≤ 16 * C_β := by linarith only [hCβ_ge1]
        have hb3 : (1 : ℝ) ≤ Real.exp (3 * L) := Real.one_le_exp (by positivity)
        have hb4 : (1 : ℝ) ≤ (y : ℝ) ^ 3 := one_le_pow₀ hy1
        have h12 : (1 : ℝ) ≤ (2 * C_det) * (16 * C_β) := one_le_mul_of_one_le_of_one_le hb1 hb2
        have h123 : (1 : ℝ) ≤ ((2 * C_det) * (16 * C_β)) * Real.exp (3 * L) :=
          one_le_mul_of_one_le_of_one_le h12 hb3
        have h1234 := one_le_mul_of_one_le_of_one_le h123 hb4
        simpa only [mul_assoc] using h1234
      calc C_u * (1 + 2 * (y : ℝ)) ^ d_u * Real.exp (-(β / 4096) * (y : ℝ))
          ≤ 1 * (C_u * (3 * (y : ℝ)) ^ d_u * Real.exp (-(β / 4096) * (y : ℝ))) := by
            rw [one_mul]; gcongr
        _ ≤ (2 * C_det * 16 * C_β * Real.exp (3 * L) * (y : ℝ) ^ 3) *
              (C_u * (3 * (y : ℝ)) ^ d_u * Real.exp (-(β / 4096) * (y : ℝ))) :=
              mul_le_mul_of_nonneg_right hbig (by positivity)
        _ = 2 * C_det * 16 * C_β * C_u * (3 : ℝ) ^ d_u * Real.exp (3 * L) * (y : ℝ) ^ (3 + d_u) *
              Real.exp (-(β / 4096) * (y : ℝ)) := by rw [mul_pow, pow_add]; ring
        _ ≤ B_min := hYp.le
        _ ≤ 1 := min_le_right _ _
    have hpow_le : Real.exp (-(β / 64) * (q : ℝ)) ^ t ≤
        Real.exp (-(β / 4096) * (y : ℝ)) * Real.exp (-(β / 65536) * (y : ℝ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [show (t : ℝ) * (-(β / 64) * (q : ℝ)) = -(β / 64) * ((t : ℝ) * (q : ℝ)) by ring]
      have hmul := mul_le_mul_of_nonneg_left htq_ge (show (0 : ℝ) ≤ β / 64 by positivity)
      have hyR : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy_pos
      nlinarith only [hmul, hβ_pos, hyR]
    calc ‖u y‖
        ≤ Real.exp (-(β / 64) * (q : ℝ)) ^ t * (C_u * (1 + 2 * (y : ℝ)) ^ d_u) := hwalk
      _ ≤ (Real.exp (-(β / 4096) * (y : ℝ)) * Real.exp (-(β / 65536) * (y : ℝ))) *
            (C_u * (1 + 2 * (y : ℝ)) ^ d_u) :=
          mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = (C_u * (1 + 2 * (y : ℝ)) ^ d_u * Real.exp (-(β / 4096) * (y : ℝ))) *
            Real.exp (-(β / 65536) * (y : ℝ)) := by ring
      _ ≤ 1 * Real.exp (-(β / 65536) * (y : ℝ)) :=
          mul_le_mul_of_nonneg_right hpoly_y (Real.exp_pos _).le
      _ = Real.exp (-(β / 65536) * (y : ℝ)) := one_mul _

/-- **Case 2a helper** (`q1 / (200 (n + 1)^2) < y < 128 * q`): extracted from
`exp_decay_pos_of_isGoodPhase` to keep proof terms modular and fast. -/
private theorem exp_decay_case2a {α coupling θ E : ℝ} {u : ℤ → ℂ}
    (hα : Irrational α)
    (hu : IsAMSolution α coupling θ E u)
    (hc1 : 1 ≤ |coupling|)
    {β L ε C_det C_u B_min : ℝ} {d_u n : ℕ} {y : ℤ}
    (hβ_pos : 0 < β) (hL_def : L = Real.log |coupling|)
    (hL_ge : 2 * β ≤ L) (hL_pos : 0 < L)
    (hε_def : ε = β / 1024) (hε_pos : 0 < ε)
    (hC_det_pos : 0 < C_det)
    (hdet_up : ∀ (k : ℕ) (x : ℝ),
      |dirichletDet α coupling x E k| ≤ C_det * Real.exp ((Real.log |coupling| + ε) * (k : ℝ)))
    (hCu_pos : 0 < C_u) (hCu : ∀ x : ℤ, ‖u x‖ ≤ C_u * (1 + |(x : ℝ)|) ^ d_u)
    (hBmin_def : B_min = min ‖u 0‖ 1) (hBmin_pos : 0 < B_min)
    (hq512 : 512 ≤ bestApproxDenom hα n)
    (hpart2_n1 : ∀ r : ℤ, |r| ≤ 4 * (bestApproxDenom hα (n + 1) : ℤ) →
      1 / (4 * (bestApproxDenom hα (n + 1) : ℝ) * (((n + 2 : ℕ) : ℝ) ^ 2)) ≤
        distToInt (2 * θ + (r : ℝ) * α))
    (hcase0 : ((63 * bestApproxDenom hα n / 64 : ℕ) : ℤ) < y)
    (hy_hi_q1 : y < ((bestApproxDenom hα (n + 1) / 64 : ℕ) : ℤ))
    (hcase1 : (bestApproxDenom hα (n + 1) : ℝ) / (200 * (((n + 1 : ℕ) : ℝ) ^ 2)) < (y : ℝ))
    (hcase2a : y < 128 * (bestApproxDenom hα n : ℤ))
    (hQ4_bd : 2 * C_det * (4 * (64 : ℝ) ^ 4 * (16 * 25600 : ℝ) ^ 3 * Real.exp 1) * C_u *
      (135 : ℝ) ^ d_u * Real.exp (5 * L) * (bestApproxDenom hα n : ℝ) ^ (45 + d_u) *
      Real.exp (-(β / 128) * (bestApproxDenom hα n : ℝ)) < B_min) :
    ‖u y‖ ≤ Real.exp (-(β / 65536) * (y : ℝ)) := by
  subst hL_def hε_def hBmin_def
  set L : ℝ := Real.log |coupling|
  set ε : ℝ := β / 1024
  set B_min : ℝ := min ‖u 0‖ 1
  set q := bestApproxDenom hα n
  set q1 := bestApproxDenom hα (n + 1)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqZ_pos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr (by omega)
  have hq1_pos : (0 : ℝ) < (q1 : ℝ) :=
    Nat.cast_pos.mpr (by have := bestApproxDenom_strictMono hα n; omega)
  have hn_le_q : n + 1 ≤ q := succ_le_bestApproxDenom hα n
  have hn_le_qR : ((n + 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hn_le_q
  have hy_pos : 0 < y := by omega
  have hq1_gt_63q : 63 * q < q1 := by omega
  have hq1_gt_63qR : 63 * (q : ℝ) < (q1 : ℝ) := by exact_mod_cast hq1_gt_63q
  have hy_lt_q1_64 : (y : ℝ) < (q1 : ℝ) / 64 := by
    have : 64 * y < (q1 : ℤ) := by omega
    have : 64 * (y : ℝ) < (q1 : ℝ) := by exact_mod_cast this
    linarith
  set δ2 : ℝ := 1 / (4 * (q1 : ℝ) * (((n + 2 : ℕ) : ℝ) ^ 2))
  have hδ2_pos : 0 < δ2 := by positivity
  have hq1_poly : (q1 : ℝ) ≤ 25600 * (q : ℝ) ^ 3 := by
    have hyR : (y : ℝ) ≤ 128 * (q : ℝ) := by exact_mod_cast hcase2a.le
    have h1 : (q1 : ℝ) < (y : ℝ) * (200 * (((n + 1 : ℕ) : ℝ) ^ 2)) :=
      (div_lt_iff₀ (by positivity)).mp hcase1
    have hn2 : (((n + 1 : ℕ) : ℝ) ^ 2) ≤ (q : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hn_le_qR 2
    nlinarith [pow_pos hq_pos 2]
  have hδ2_poly : 1 / (16 * 25600 * (q : ℝ) ^ 5) ≤ δ2 := by
    dsimp only [δ2]
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    have hn2 : ((n + 2 : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by
      have : n + 2 ≤ 2 * q := by omega
      exact_mod_cast this
    have hn2_sq : (((n + 2 : ℕ) : ℝ) ^ 2) ≤ 4 * (q : ℝ) ^ 2 := by nlinarith
    nlinarith [hq1_poly, pow_pos hq_pos 2]
  have hdiv_le_128 : |y / (q : ℤ)| ≤ 128 := by
    have hnn : 0 ≤ y / (q : ℤ) := Int.ediv_nonneg (by omega) hqZ_pos.le
    have h1 := Int.mul_ediv_add_emod y (q : ℤ)
    have h2 := Int.emod_nonneg y hqZ_pos.ne'
    rw [abs_of_nonneg hnn]; nlinarith
  have hspan_2a : ((|y / (q : ℤ)| + 6 : ℤ) : ℝ) * (q : ℝ) ≤ ((q1 : ℝ) - 1) / 8 := by
    have hnn : 0 ≤ y / (q : ℤ) := Int.ediv_nonneg (by omega) hqZ_pos.le
    have h1 : (y / (q : ℤ)) * (q : ℤ) ≤ y := by
      have := Int.emod_nonneg y hqZ_pos.ne'
      linarith [Int.mul_ediv_add_emod y (q : ℤ)]
    have h1R : ((y / (q : ℤ) : ℤ) : ℝ) * (q : ℝ) ≤ (y : ℝ) := by exact_mod_cast h1
    rw [abs_of_nonneg hnn]; push_cast
    have hq1_big : (1000 : ℝ) ≤ (q1 : ℝ) := by
      have : (512 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq512
      linarith
    linarith [hy_lt_q1_64, hq1_gt_63qR]
  have hδ_2a : ∀ K : ℤ, |K| ≤ 2 * ((|y / (q : ℤ)| + 7) * (q : ℤ)) →
      δ2 ≤ distToInt (2 * θ + (K : ℝ) * α) := by
    intro K hK
    refine hpart2_n1 K (hK.trans ?_)
    have h1 : (y / (q : ℤ)) * (q : ℤ) ≤ y := by
      have := Int.emod_nonneg y hqZ_pos.ne'
      linarith [Int.mul_ediv_add_emod y (q : ℤ)]
    have hnn : 0 ≤ y / (q : ℤ) := Int.ediv_nonneg (by omega) hqZ_pos.le
    rw [abs_of_nonneg hnn]
    have h64 : 64 * y < (q1 : ℤ) := by omega
    have h63 : 63 * (q : ℤ) < (q1 : ℤ) := by exact_mod_cast hq1_gt_63q
    nlinarith only [h1, h64, h63]
  set M_fac1 : ℝ := (1 / (q : ℝ)) * (1 / (64 * (q : ℝ) ^ 5)) ^ 2 * (2 * δ2)
  have hM1_inv : 2 * C_det / M_fac1 ≤ 2 * C_det * (64 ^ 2 * 16 * 25600 : ℝ) * (q : ℝ) ^ 16 := by
    have hge : 1 / ((64 ^ 2 * 16 * 25600 : ℝ) * (q : ℝ) ^ 16) ≤ M_fac1 := by
      dsimp only [M_fac1]
      have h1 : (1 / (q : ℝ)) * (1 / (64 * (q : ℝ) ^ 5)) ^ 2 *
        (2 * (1 / (16 * 25600 * (q : ℝ) ^ 5))) ≤
          (1 / (q : ℝ)) * (1 / (64 * (q : ℝ) ^ 5)) ^ 2 * (2 * δ2) := by gcongr
      refine le_trans ?_ h1
      have hrew : (1 / (q : ℝ)) * (1 / (64 * (q : ℝ) ^ 5)) ^ 2 *
        (2 * (1 / (16 * 25600 * (q : ℝ) ^ 5))) =
          2 / ((64 ^ 2 * 16 * 25600 : ℝ) * (q : ℝ) ^ 16) := by field_simp [hq_pos.ne']
      rw [hrew]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have hM1_pos : 0 < M_fac1 := lt_of_lt_of_le (by positivity) hge
    rw [div_le_iff₀ hM1_pos]
    have hmul := mul_le_mul_of_nonneg_left hge
      (by positivity : 0 ≤ 2 * C_det * (64 ^ 2 * 16 * 25600 : ℝ) * (q : ℝ) ^ 16)
    have hsimpl : 2 * C_det * (64 ^ 2 * 16 * 25600 : ℝ) * (q : ℝ) ^ 16 *
        (1 / ((64 ^ 2 * 16 * 25600 : ℝ) * (q : ℝ) ^ 16)) = 2 * C_det := by
      field_simp [hq_pos.ne']
    exact hsimpl.symm.le.trans hmul
  have hbig_Q4 : 2 * C_det * (64 ^ 2 * 16 * 25600 : ℝ) * (q : ℝ) ^ 16 *
      (C_u * (135 * (q : ℝ)) ^ d_u) * Real.exp (5 * L) * Real.exp (-(β / 128) * (q : ℝ)) < B_min :=
        by
    have hq_pow : (q : ℝ) ^ 16 ≤ (q : ℝ) ^ 45 :=
      pow_le_pow_right₀ (Nat.one_le_cast.mpr (by omega)) (by omega)
    have hconst : (64 ^ 2 * 16 * 25600 : ℝ) ≤
        4 * (64 : ℝ) ^ 4 * (16 * 25600 : ℝ) ^ 3 * Real.exp 1 := by
      have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      linarith only [he1]
    calc 2 * C_det * (64 ^ 2 * 16 * 25600 : ℝ) * (q : ℝ) ^ 16 * (C_u * (135 * (q : ℝ)) ^ d_u) *
          Real.exp (5 * L) * Real.exp (-(β / 128) * (q : ℝ))
        ≤ 2 * C_det * (4 * (64 : ℝ) ^ 4 * (16 * 25600 : ℝ) ^ 3 * Real.exp 1) * (q : ℝ) ^ 45 *
            (C_u * (135 * (q : ℝ)) ^ d_u) * Real.exp (5 * L) * Real.exp (-(β / 128) * (q : ℝ)) := by
              gcongr
      _ = 2 * C_det * (4 * (64 : ℝ) ^ 4 * (16 * 25600 : ℝ) ^ 3 * Real.exp 1) * C_u *
          (135 : ℝ) ^ d_u *
            Real.exp (5 * L) * (q : ℝ) ^ (45 + d_u) * Real.exp (-(β / 128) * (q : ℝ)) := by
            rw [mul_pow, pow_add]; ring
      _ < B_min := hQ4_bd
  set h_cut_g : ℕ := q / 2 - q / 64
  by_cases hnr : (q : ℤ) - 2 * (h_cut_g : ℤ) ≤ y % (q : ℤ) ∧ y % (q : ℤ) ≤ 2 * (h_cut_g : ℤ)
  · have hexp_nr : Real.exp (-L * (((q / 2 - h_cut_g - 2 : ℕ) : ℝ)) + ε * ((q - 1 : ℕ) : ℝ)) ≤
        Real.exp (5 * L) * Real.exp (-(β / 128) * (q : ℝ)) * Real.exp (-(β / 128) * (q : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hmg : (q : ℝ) / 64 - 3 ≤ ((q / 2 - h_cut_g - 2 : ℕ) : ℝ) := by
        have h1 : q ≤ 64 * (q / 2 - h_cut_g) + 64 := by omega
        have h1R : (q : ℝ) ≤ 64 * (((q / 2 - h_cut_g : ℕ) : ℝ)) + 64 := by exact_mod_cast h1
        have hsub : ((q / 2 - h_cut_g - 2 : ℕ) : ℝ) = ((q / 2 - h_cut_g : ℕ) : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        rw [hsub]; linarith
      have hqm1 : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.sub_le q 1)
      dsimp only [ε]; nlinarith only [hmg, hqm1, hL_ge, hβ_pos, hq_pos]
    have h0_c : (2 * C_det / M_fac1) *
          Real.exp (-L * (((q / 2 - h_cut_g - 2 : ℕ) : ℝ)) + ε * ((q - 1 : ℕ) : ℝ)) *
          (C_u * (1 + (q : ℝ)) ^ d_u) < ‖u 0‖ := by
      have h1 : (1 + (q : ℝ)) ^ d_u ≤ (135 * (q : ℝ)) ^ d_u :=
        pow_le_pow_left₀ (by positivity)
          (by have hq1 : (1 : ℝ) ≤ (q : ℝ) :=
            Nat.one_le_cast.mpr (by omega); linarith only [hq1]) d_u
      calc _ ≤ (2 * C_det * (64 ^ 2 * 16 * 25600 : ℝ) * (q : ℝ) ^ 16) *
              (Real.exp (5 * L) * Real.exp (-(β / 128) * (q : ℝ)) * Real.exp (-(β / 128) * (q : ℝ)))
                *
              (C_u * (135 * (q : ℝ)) ^ d_u) := by gcongr
        _ = (2 * C_det * (64 ^ 2 * 16 * 25600 : ℝ) * (q : ℝ) ^ 16 * (C_u * (135 * (q : ℝ)) ^ d_u) *
              Real.exp (5 * L) * Real.exp (-(β / 128) * (q : ℝ))) *
                Real.exp (-(β / 128) * (q : ℝ)) := by ring
        _ < B_min * Real.exp (-(β / 128) * (q : ℝ)) :=
            mul_lt_mul_of_pos_right hbig_Q4 (Real.exp_pos _)
        _ ≤ ‖u 0‖ := (mul_le_of_le_one_right hBmin_pos.le
            (Real.exp_le_one_iff.mpr (by nlinarith only [hβ_pos, hq_pos]))).trans (min_le_left _ _)
    obtain ⟨w, hw_dist, hw_bd⟩ := nonres_split_step hα hu hc1 hC_det_pos hε_pos hCu_pos hdet_up hCu
      n (by omega) h_cut_g (by omega) (by omega) y hnr.1 hnr.2
      (by
        have hle_y : ((|y / (q : ℤ)| + 2 : ℤ) : ℝ) * (q : ℝ) ≤
            ((|y / (q : ℤ)| + 6 : ℤ) : ℝ) * (q : ℝ) := by
          push_cast; nlinarith only [hq_pos]
        linarith only [hle_y, hspan_2a])
      hδ2_pos (fun K hK => hδ_2a K (by nlinarith only [hK, hqZ_pos])) h0_c
    have hw_abs : |(w : ℝ)| ≤ 130 * (q : ℝ) := by
      have hwZ : |w| ≤ 130 * (q : ℤ) := by
        have := abs_le.mp hw_dist; rw [abs_le]; constructor <;> omega
      rw [← Int.cast_abs]; exact_mod_cast hwZ
    have huw : ‖u w‖ ≤ C_u * (135 * (q : ℝ)) ^ d_u :=
      (hCu w).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by have hq1 : (1 : ℝ) ≤ (q : ℝ) :=
          Nat.one_le_cast.mpr (by omega); linarith only [hq1, hw_abs]) d_u)
        hCu_pos.le)
    have hyR : (y : ℝ) ≤ 128 * (q : ℝ) := by exact_mod_cast hcase2a.le
    calc ‖u y‖
        ≤ (2 * C_det / M_fac1) *
            Real.exp (-L * (((q / 2 - h_cut_g - 2 : ℕ) : ℝ)) + ε * ((q - 1 : ℕ) : ℝ)) *
            (C_u * (135 * (q : ℝ)) ^ d_u) :=
          hw_bd.trans (mul_le_mul_of_nonneg_left huw (by positivity))
      _ ≤ (2 * C_det * (64 ^ 2 * 16 * 25600 : ℝ) * (q : ℝ) ^ 16) *
            (Real.exp (5 * L) * Real.exp (-(β / 128) * (q : ℝ)) * Real.exp (-(β / 128) * (q : ℝ))) *
            (C_u * (135 * (q : ℝ)) ^ d_u) := by gcongr
      _ = (2 * C_det * (64 ^ 2 * 16 * 25600 : ℝ) * (q : ℝ) ^ 16 * (C_u * (135 * (q : ℝ)) ^ d_u) *
            Real.exp (5 * L) * Real.exp (-(β / 128) * (q : ℝ))) * Real.exp (-(β / 128) * (q : ℝ)) :=
              by ring
      _ ≤ B_min * Real.exp (-(β / 128) * (q : ℝ)) :=
          mul_le_mul_of_nonneg_right hbig_Q4.le (Real.exp_pos _).le
      _ ≤ 1 * Real.exp (-(β / 128) * (q : ℝ)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le
      _ = Real.exp (-(β / 128) * (q : ℝ)) := one_mul _
      _ ≤ Real.exp (-(β / 65536) * (y : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith only [hβ_pos, hq_pos, hyR])
  · -- Resonant subcase of 2a!
    set ℓ : ℤ := if y % (q : ℤ) < (q : ℤ) - 2 * (h_cut_g : ℤ) then y / (q : ℤ) else y / (q : ℤ) + 1
    have hℓ_ne : ℓ ≠ 0 := by
      have hy_eq := Int.mul_ediv_add_emod y (q : ℤ)
      have hrem0 := Int.emod_nonneg y hqZ_pos.ne'
      have hremq := Int.emod_lt_of_pos y hqZ_pos
      dsimp only [ℓ]; split_ifs with hlt
      · intro h0; rw [h0, mul_zero, zero_add] at hy_eq; omega
      · have : 0 ≤ y / (q : ℤ) := Int.ediv_nonneg (by omega) hqZ_pos.le; omega
    have hy_res : |y - ℓ * (q : ℤ)| ≤ (q / 32 : ℕ) := by
      have hy_eq := Int.mul_ediv_add_emod y (q : ℤ)
      have hrem0 := Int.emod_nonneg y hqZ_pos.ne'
      have hremq := Int.emod_lt_of_pos y hqZ_pos
      dsimp only [ℓ]; split_ifs with hlt
      · rw [show y - (y / (q : ℤ)) * (q : ℤ) = y % (q : ℤ) by linarith, abs_of_nonneg hrem0]; omega
      · push Not at hlt
        have hgt : 2 * (h_cut_g : ℤ) < y % (q : ℤ) := by
          by_contra hle; push Not at hle; exact hnr ⟨hlt, hle⟩
        rw [show y - (y / (q : ℤ) + 1) * (q : ℤ) = -((q : ℤ) - y % (q : ℤ)) by linarith,
          abs_neg, abs_of_nonneg (by omega)]; omega
    have hℓ_abs : |ℓ| ≤ |y / (q : ℤ)| + 1 := by
      have hdiv_nn : 0 ≤ y / (q : ℤ) := Int.ediv_nonneg (by omega) hqZ_pos.le
      dsimp only [ℓ]; split_ifs
      · omega
      · rw [abs_of_nonneg (show 0 ≤ y / (q : ℤ) + 1 by omega), abs_of_nonneg hdiv_nn]
    set ρ_boost : ℝ := (2 * C_det / M_fac1) *
      Real.exp (-L * (((q / 2 - (3 * q / 8) - 2 : ℕ) : ℝ)) + ε * ((q - 1 : ℕ) : ℝ))
    set M_fac2 : ℝ := (1 / (4 * (q : ℝ))) * (1 / (64 * (q : ℝ) ^ 5)) ^ 2 *
      ((4 * δ2) / (64 * (q : ℝ) ^ 5)) ^ 2 * (1 / (Real.exp 1 * (q1 : ℝ)))
    have hρ_boost_le1 : ρ_boost ≤ 1 := by
      have hexp_b : Real.exp (-L * (((q / 2 - (3 * q / 8) - 2 : ℕ) : ℝ)) + ε * ((q - 1 : ℕ) : ℝ)) ≤
          Real.exp (5 * L) * Real.exp (-(β / 128) * (q : ℝ)) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hmg : (q : ℝ) / 8 - 3 ≤ ((q / 2 - (3 * q / 8) - 2 : ℕ) : ℝ) := by
          have h1 : q ≤ 8 * (q / 2 - (3 * q / 8)) + 8 := by omega
          have h1R : (q : ℝ) ≤ 8 * (((q / 2 - (3 * q / 8) : ℕ) : ℝ)) + 8 := by exact_mod_cast h1
          have hsub : ((q / 2 - (3 * q / 8) - 2 : ℕ) : ℝ) = ((q / 2 - (3 * q / 8) : ℕ) : ℝ) - 2 :=
            by
            rw [Nat.cast_sub (by omega)]; norm_num
          rw [hsub]; linarith
        have hqm1 : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.sub_le q 1)
        dsimp only [ε]; nlinarith only [hmg, hqm1, hL_ge, hβ_pos, hq_pos]
      have hCu_ge : B_min ≤ C_u * (135 * (q : ℝ)) ^ d_u := by
        have h0 := hCu 0; simp only [Int.cast_zero, abs_zero, add_zero, one_pow, mul_one] at h0
        have h1 : (1 : ℝ) ≤ (135 * (q : ℝ)) ^ d_u := one_le_pow₀
          (by have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr (by omega); linarith only [hq1])
        exact (min_le_left _ _).trans (h0.trans (by nlinarith only [hCu_pos, h1]))
      have hmul_lt : ρ_boost * (C_u * (135 * (q : ℝ)) ^ d_u) < B_min := by
        calc ρ_boost * (C_u * (135 * (q : ℝ)) ^ d_u)
            ≤ (2 * C_det * (64 ^ 2 * 16 * 25600 : ℝ) * (q : ℝ) ^ 16) *
                (Real.exp (5 * L) * Real.exp (-(β / 128) * (q : ℝ))) *
                  (C_u * (135 * (q : ℝ)) ^ d_u) := by
              dsimp only [ρ_boost]; gcongr
          _ = 2 * C_det * (64 ^ 2 * 16 * 25600 : ℝ) * (q : ℝ) ^ 16 * (C_u * (135 * (q : ℝ)) ^ d_u) *
                Real.exp (5 * L) * Real.exp (-(β / 128) * (q : ℝ)) := by ring
          _ < B_min := hbig_Q4
      have hpos_cu : 0 < C_u * (135 * (q : ℝ)) ^ d_u := by positivity
      nlinarith only [hmul_lt, hCu_ge, hpos_cu]
    have h0_nr : ρ_boost * (C_u * (1 + (q : ℝ)) ^ d_u) < ‖u 0‖ := by
      have hexp_b : Real.exp (-L * (((q / 2 - (3 * q / 8) - 2 : ℕ) : ℝ)) + ε * ((q - 1 : ℕ) : ℝ)) ≤
          Real.exp (5 * L) * Real.exp (-(β / 128) * (q : ℝ)) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hmg : (q : ℝ) / 8 - 3 ≤ ((q / 2 - (3 * q / 8) - 2 : ℕ) : ℝ) := by
          have h1 : q ≤ 8 * (q / 2 - (3 * q / 8)) + 8 := by omega
          have h1R : (q : ℝ) ≤ 8 * (((q / 2 - (3 * q / 8) : ℕ) : ℝ)) + 8 := by exact_mod_cast h1
          have hsub : ((q / 2 - (3 * q / 8) - 2 : ℕ) : ℝ) = ((q / 2 - (3 * q / 8) : ℕ) : ℝ) - 2 :=
            by
            rw [Nat.cast_sub (by omega)]; norm_num
          rw [hsub]; linarith only [h1R]
        have hqm1 : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.sub_le q 1)
        dsimp only [ε]; nlinarith only [hmg, hqm1, hL_ge, hβ_pos, hq_pos]
      have h1 : (1 + (q : ℝ)) ^ d_u ≤ (135 * (q : ℝ)) ^ d_u :=
        pow_le_pow_left₀ (by positivity)
          (by have hq1 : (1 : ℝ) ≤ (q : ℝ) :=
            Nat.one_le_cast.mpr (by omega); linarith only [hq1]) d_u
      calc ρ_boost * (C_u * (1 + (q : ℝ)) ^ d_u)
          ≤ (2 * C_det * (64 ^ 2 * 16 * 25600 : ℝ) * (q : ℝ) ^ 16) *
              (Real.exp (5 * L) * Real.exp (-(β / 128) * (q : ℝ))) *
                (C_u * (135 * (q : ℝ)) ^ d_u) := by
            dsimp only [ρ_boost]; gcongr
        _ = 2 * C_det * (64 ^ 2 * 16 * 25600 : ℝ) * (q : ℝ) ^ 16 * (C_u * (135 * (q : ℝ)) ^ d_u) *
              Real.exp (5 * L) * Real.exp (-(β / 128) * (q : ℝ)) := by ring
        _ < B_min := hbig_Q4
        _ ≤ ‖u 0‖ := min_le_left _ _
    have hM2_inv : 2 * C_det / M_fac2 ≤
        2 * C_det * (4 * (64 : ℝ) ^ 4 * (16 * 25600 : ℝ) ^ 3 * Real.exp 1) * (q : ℝ) ^ 45 := by
      have hM2_ge : 1 / ((4 * (64 : ℝ) ^ 4 * (16 * 25600 : ℝ) ^ 3 * Real.exp 1) * (q : ℝ) ^ 45) ≤
        M_fac2 := by
        dsimp only [M_fac2]
        have h1 : (1 / (4 * (q : ℝ))) * (1 / (64 * (q : ℝ) ^ 5)) ^ 2 *
            ((4 * (1 / (16 * 25600 * (q : ℝ) ^ 5))) / (64 * (q : ℝ) ^ 5)) ^ 2 *
            (1 / (Real.exp 1 * (25600 * (q : ℝ) ^ 3))) ≤
            (1 / (4 * (q : ℝ))) * (1 / (64 * (q : ℝ) ^ 5)) ^ 2 *
            ((4 * δ2) / (64 * (q : ℝ) ^ 5)) ^ 2 * (1 / (Real.exp 1 * (q1 : ℝ))) := by gcongr
        refine le_trans ?_ h1
        have hrew : (1 / (4 * (q : ℝ))) * (1 / (64 * (q : ℝ) ^ 5)) ^ 2 *
            ((4 * (1 / (16 * 25600 * (q : ℝ) ^ 5))) / (64 * (q : ℝ) ^ 5)) ^ 2 *
            (1 / (Real.exp 1 * (25600 * (q : ℝ) ^ 3))) =
            16 / ((4 * (64 : ℝ) ^ 4 * (16 * 25600 : ℝ) ^ 2 * 25600 * Real.exp 1) * (q : ℝ) ^ 34) :=
              by
          field_simp [hq_pos.ne', (Real.exp_pos 1).ne']; ring
        rw [hrew]
        have hq34 : (q : ℝ) ^ 34 ≤ (q : ℝ) ^ 45 :=
          pow_le_pow_right₀ (Nat.one_le_cast.mpr (by omega)) (by omega)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have he1 : 0 < Real.exp 1 := Real.exp_pos 1
        have hqp : 0 < (q : ℝ) ^ 34 := pow_pos hq_pos 34
        nlinarith only [hq34, he1, hqp]
      have hM2_pos : 0 < M_fac2 := lt_of_lt_of_le (by positivity) hM2_ge
      rw [div_le_iff₀ hM2_pos]
      have hmul := mul_le_mul_of_nonneg_left hM2_ge (by positivity : 0 ≤ 2 * C_det *
        (4 * (64 : ℝ) ^ 4 * (16 * 25600 : ℝ) ^ 3 * Real.exp 1) * (q : ℝ) ^ 45)
      have hsimpl : 2 * C_det * (4 * (64 : ℝ) ^ 4 * (16 * 25600 : ℝ) ^ 3 * Real.exp 1) *
        (q : ℝ) ^ 45 *
          (1 / ((4 * (64 : ℝ) ^ 4 * (16 * 25600 : ℝ) ^ 3 * Real.exp 1) * (q : ℝ) ^ 45)) = 2 *
            C_det := by
        field_simp [hq_pos.ne', (Real.exp_pos 1).ne']
      exact hsimpl.symm.le.trans hmul
    have hexp_2a : Real.exp (-L * (((15 * q / 32 - 4 : ℕ) : ℝ)) + ε * ((2 * q - 1 : ℕ) : ℝ)) ≤
        Real.exp (5 * L) * Real.exp (-(β / 128) * (q : ℝ)) * Real.exp (-(β / 128) * (q : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have h15 : 15 * (q : ℝ) / 32 - 5 ≤ ((15 * q / 32 - 4 : ℕ) : ℝ) := by
        have h1 : 15 * q ≤ 32 * (15 * q / 32) + 31 := by omega
        have h1R : 15 * (q : ℝ) ≤ 32 * ((15 * q / 32 : ℕ) : ℝ) + 31 := by exact_mod_cast h1
        have hsub : ((15 * q / 32 - 4 : ℕ) : ℝ) = ((15 * q / 32 : ℕ) : ℝ) - 4 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        rw [hsub]; linarith only [h1R]
      have h2q : ((2 * q - 1 : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast Nat.sub_le (2 * q) 1
      dsimp only [ε]; nlinarith only [h15, h2q, hL_ge, hβ_pos, hq_pos]
    have hmax1 : max (Real.exp (-L * ((q / 8 : ℕ) : ℝ))) ρ_boost ≤ 1 :=
      max_le (Real.exp_le_one_iff.mpr
        (by nlinarith only [hL_pos, Nat.cast_nonneg (α := ℝ) (q / 8)])) hρ_boost_le1
    have h0_res : (2 * C_det / M_fac2) *
          Real.exp (-L * (((15 * q / 32 - 4 : ℕ) : ℝ)) + ε * ((2 * q - 1 : ℕ) : ℝ)) *
          max (Real.exp (-L * ((q / 8 : ℕ) : ℝ))) ρ_boost * (C_u * (1 + 3 * (q : ℝ)) ^ d_u) <
            ‖u 0‖ := by
      have h1 : (1 + 3 * (q : ℝ)) ^ d_u ≤ (135 * (q : ℝ)) ^ d_u :=
        pow_le_pow_left₀ (by positivity)
          (by have hq1 : (1 : ℝ) ≤ (q : ℝ) :=
            Nat.one_le_cast.mpr (by omega); linarith only [hq1]) d_u
      calc _ ≤ (2 * C_det * (4 * (64 : ℝ) ^ 4 * (16 * 25600 : ℝ) ^ 3 * Real.exp 1) * (q : ℝ) ^ 45) *
              (Real.exp (5 * L) * Real.exp (-(β / 128) * (q : ℝ)) * Real.exp (-(β / 128) * (q : ℝ)))
                *
              1 * (C_u * (135 * (q : ℝ)) ^ d_u) := by gcongr
        _ = (2 * C_det * (4 * (64 : ℝ) ^ 4 * (16 * 25600 : ℝ) ^ 3 * Real.exp 1) * C_u *
            (135 : ℝ) ^ d_u *
              Real.exp (5 * L) * (q : ℝ) ^ (45 + d_u) * Real.exp (-(β / 128) * (q : ℝ))) *
              Real.exp (-(β / 128) * (q : ℝ)) := by rw [mul_pow, pow_add]; ring
        _ < B_min * Real.exp (-(β / 128) * (q : ℝ)) :=
            mul_lt_mul_of_pos_right hQ4_bd (Real.exp_pos _)
        _ ≤ ‖u 0‖ := (mul_le_of_le_one_right hBmin_pos.le
            (Real.exp_le_one_iff.mpr (by nlinarith only [hβ_pos, hq_pos]))).trans (min_le_left _ _)
    obtain ⟨w, hw_dist, hw_bd⟩ := resonant_two_block_step hα hu hc1 hC_det_pos hε_pos hCu_pos
      hdet_up hCu n (by omega) y ℓ hℓ_ne hy_res
      (by
        have hle_ℓ : ((|ℓ| + 5 : ℤ) : ℝ) * (q : ℝ) ≤ ((|y / (q : ℤ)| + 6 : ℤ) : ℝ) * (q : ℝ) := by
          have : |ℓ| + 5 ≤ |y / (q : ℤ)| + 6 := by omega
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hq_pos.le
        linarith only [hle_ℓ, hspan_2a])
      hδ2_pos (fun K hK => hδ_2a K (by nlinarith only [hK, hℓ_abs, hqZ_pos])) h0_nr h0_res
    have hw_abs : |(w : ℝ)| ≤ 132 * (q : ℝ) := by
      have hwZ : |w| ≤ 132 * (q : ℤ) := by
        have := abs_le.mp hw_dist; rw [abs_le]; constructor <;> omega
      rw [← Int.cast_abs]; exact_mod_cast hwZ
    have huw : ‖u w‖ ≤ C_u * (135 * (q : ℝ)) ^ d_u :=
      (hCu w).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by have hq1 : (1 : ℝ) ≤ (q : ℝ) :=
          Nat.one_le_cast.mpr (by omega); linarith only [hq1, hw_abs]) d_u)
        hCu_pos.le)
    have hyR : (y : ℝ) ≤ 128 * (q : ℝ) := by exact_mod_cast hcase2a.le
    calc ‖u y‖
        ≤ (2 * C_det / M_fac2) *
            Real.exp (-L * (((15 * q / 32 - 4 : ℕ) : ℝ)) + ε * ((2 * q - 1 : ℕ) : ℝ)) *
            max (Real.exp (-L * ((q / 8 : ℕ) : ℝ))) ρ_boost * (C_u * (135 * (q : ℝ)) ^ d_u) :=
          hw_bd.trans (mul_le_mul_of_nonneg_left huw (by positivity))
      _ ≤ (2 * C_det * (4 * (64 : ℝ) ^ 4 * (16 * 25600 : ℝ) ^ 3 * Real.exp 1) * (q : ℝ) ^ 45) *
            (Real.exp (5 * L) * Real.exp (-(β / 128) * (q : ℝ)) * Real.exp (-(β / 128) * (q : ℝ))) *
            1 * (C_u * (135 * (q : ℝ)) ^ d_u) := by gcongr
      _ = (2 * C_det * (4 * (64 : ℝ) ^ 4 * (16 * 25600 : ℝ) ^ 3 * Real.exp 1) * C_u *
          (135 : ℝ) ^ d_u *
            Real.exp (5 * L) * (q : ℝ) ^ (45 + d_u) * Real.exp (-(β / 128) * (q : ℝ))) *
            Real.exp (-(β / 128) * (q : ℝ)) := by rw [mul_pow, pow_add]; ring
      _ ≤ B_min * Real.exp (-(β / 128) * (q : ℝ)) :=
          mul_le_mul_of_nonneg_right hQ4_bd.le (Real.exp_pos _).le
      _ ≤ 1 * Real.exp (-(β / 128) * (q : ℝ)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le
      _ = Real.exp (-(β / 128) * (q : ℝ)) := one_mul _
      _ ≤ Real.exp (-(β / 65536) * (y : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith only [hβ_pos, hq_pos, hyR])

/-- Stirling lower-bound helper for `exp_decay_case2b`, extracted for heartbeat cleanliness. -/
private theorem exp_decay_case2b_M_inv {α : ℝ} (hα : Irrational α)
    {β C_det C_β : ℝ} {n : ℕ} {y : ℤ}
    (_hβ_pos : 0 < β) (hC_det_pos : 0 < C_det) (hCβ_pos : 0 < C_β)
    (hq512 : 512 ≤ bestApproxDenom hα n)
    (hq1_exp : (bestApproxDenom hα (n + 1) : ℝ) ≤
      C_β * Real.exp ((17 / 16 : ℝ) * β * (bestApproxDenom hα n : ℝ)))
    (hcase1 : (bestApproxDenom hα (n + 1) : ℝ) / (200 * (((n + 1 : ℕ) : ℝ) ^ 2)) < (y : ℝ))
    (hcase2a : 128 * (bestApproxDenom hα n : ℤ) ≤ y)
    (hQ5_bd : (10 ^ 10 : ℝ) ^ 4 * (bestApproxDenom hα n : ℝ) ^ 36 *
      Real.exp (-(β / 16) * (bestApproxDenom hα n : ℝ)) < 1) :
    let q := bestApproxDenom hα n
    let q1 := bestApproxDenom hα (n + 1)
    let δ2 : ℝ := 1 / (4 * (q1 : ℝ) * (((n + 2 : ℕ) : ℝ) ^ 2))
    let s : ℕ := (y / (16 * (q : ℤ))).toNat
    let m : ℕ := 2 * s
    let M_fac : ℝ := (1 / ((m : ℝ) * (q : ℝ))) * (1 / (64 * (q : ℝ) ^ 5)) ^ (2 * m) *
      (2 * δ2) * (((m - 1 : ℕ) : ℝ) / (2 * Real.exp 1 * (q1 : ℝ))) ^ (2 * (m - 1))
    2 * C_det / M_fac ≤
      2 * C_det * 16 * C_β * (y : ℝ) ^ 3 *
        Real.exp ((17 / 16 : ℝ) * β * (q : ℝ)) * Real.exp ((β / 16) * (s : ℝ) * (q : ℝ)) := by
  set q := bestApproxDenom hα n
  set q1 := bestApproxDenom hα (n + 1)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqZ_pos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr (by omega)
  have hq1_pos : (0 : ℝ) < (q1 : ℝ) :=
    Nat.cast_pos.mpr (by have := bestApproxDenom_strictMono hα n; omega)
  have hn_le_q : n + 1 ≤ q := succ_le_bestApproxDenom hα n
  have hn_le_qR : ((n + 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hn_le_q
  have hy_pos : 0 < y := by omega
  set δ2 : ℝ := 1 / (4 * (q1 : ℝ) * (((n + 2 : ℕ) : ℝ) ^ 2))
  have hδ2_pos : 0 < δ2 := by positivity
  set s : ℕ := (y / (16 * (q : ℤ))).toNat
  set m : ℕ := 2 * s
  have hs_cast : (s : ℤ) = y / (16 * (q : ℤ)) :=
    Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by omega))
  have hs_ge8 : 8 ≤ s := by
    have h1 := Int.mul_ediv_add_emod y (16 * (q : ℤ))
    have h2 := Int.emod_lt_of_pos y (show (0 : ℤ) < 16 * (q : ℤ) by omega)
    nlinarith only [hs_cast, h1, h2, hcase2a, hqZ_pos]
  have hsq_bounds : (y : ℝ) / 18 ≤ (s : ℝ) * (q : ℝ) ∧ (s : ℝ) * (q : ℝ) ≤ (y : ℝ) / 16 := by
    have h1 := Int.mul_ediv_add_emod y (16 * (q : ℤ))
    have h2 := Int.emod_nonneg y (show (16 * (q : ℤ)) ≠ 0 by omega)
    have h3 := Int.emod_lt_of_pos y (show (0 : ℤ) < 16 * (q : ℤ) by omega)
    have hs8Z : (8 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs_ge8
    have hlo : y ≤ 18 * (s : ℤ) * (q : ℤ) := by nlinarith only [hs_cast, h1, h3, hs8Z, hqZ_pos]
    have hhi : 16 * (s : ℤ) * (q : ℤ) ≤ y := by nlinarith only [hs_cast, h1, h2]
    have hloR : (y : ℝ) ≤ 18 * (s : ℝ) * (q : ℝ) := by exact_mod_cast hlo
    have hhiR : 16 * (s : ℝ) * (q : ℝ) ≤ (y : ℝ) := by exact_mod_cast hhi
    exact ⟨by linarith only [hloR], by linarith only [hhiR]⟩
  set M_fac : ℝ := (1 / ((m : ℝ) * (q : ℝ))) * (1 / (64 * (q : ℝ) ^ 5)) ^ (2 * m) *
    (2 * δ2) * (((m - 1 : ℕ) : ℝ) / (2 * Real.exp 1 * (q1 : ℝ))) ^ (2 * (m - 1))
  have hstirling_base : 1 / (200000 * (q : ℝ) ^ 3) ≤
    ((m - 1 : ℕ) : ℝ) / (2 * Real.exp 1 * (q1 : ℝ)) := by
    have hm1_ge : (s : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show s ≤ 2 * s - 1 by omega)
    have hs_q1 : (q1 : ℝ) / (3600 * (q : ℝ) ^ 3) ≤ (s : ℝ) := by
      have h1 : (q1 : ℝ) / (200 * (q : ℝ) ^ 2) < (y : ℝ) :=
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by have := pow_le_pow_left₀ (by positivity) hn_le_qR 2; nlinarith)).trans_lt hcase1
      have h2 : (q1 : ℝ) / (3600 * (q : ℝ) ^ 2) ≤ (s : ℝ) * (q : ℝ) := by
        have : (y : ℝ) / 18 > (q1 : ℝ) / (3600 * (q : ℝ) ^ 2) := by
          have := div_lt_div_of_pos_right h1 (by norm_num : (0 : ℝ) < 18)
          have hrew : (q1 : ℝ) / (200 * (q : ℝ) ^ 2) / 18 = (q1 : ℝ) / (3600 * (q : ℝ) ^ 2) := by
            ring
          linarith
        linarith [hsq_bounds.1]
      rw [div_le_iff₀ (by positivity)] at h2 ⊢
      have hrew : (s : ℝ) * (3600 * (q : ℝ) ^ 3) = ((s : ℝ) * (q : ℝ)) * (3600 * (q : ℝ) ^ 2) := by
        ring
      linarith
    have he_lt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    calc 1 / (200000 * (q : ℝ) ^ 3)
        ≤ ((q1 : ℝ) / (3600 * (q : ℝ) ^ 3)) / (2 * 3 * (q1 : ℝ)) := by
          rw [show ((q1 : ℝ) / (3600 * (q : ℝ) ^ 3)) / (2 * 3 * (q1 : ℝ)) =
            1 / (21600 * (q : ℝ) ^ 3) by
            field_simp [hq_pos.ne', hq1_pos.ne']; ring]
          exact div_le_div_of_nonneg_left zero_le_one (by positivity)
            (by nlinarith [pow_pos hq_pos 3])
      _ ≤ ((m - 1 : ℕ) : ℝ) / (2 * Real.exp 1 * (q1 : ℝ)) := by
          refine div_le_div₀ (by positivity) (hs_q1.trans hm1_ge) (by positivity) ?_
          nlinarith [hq1_pos]
  have hM_inv : 2 * C_det / M_fac ≤
      2 * C_det * 16 * C_β * (y : ℝ) ^ 3 *
        Real.exp ((17 / 16 : ℝ) * β * (q : ℝ)) * Real.exp ((β / 16) * (s : ℝ) * (q : ℝ)) := by
    have hbase_exp : ((64 * (q : ℝ) ^ 5) * (200000 * (q : ℝ) ^ 3)) ^ (4 * s) ≤
        Real.exp ((β / 16) * (s : ℝ) * (q : ℝ)) := by
      have h1 : ((64 * (q : ℝ) ^ 5) * (200000 * (q : ℝ) ^ 3)) ^ 4 ≤ Real.exp ((β / 16) * (q : ℝ)) :=
        by
        have hle : (64 * (q : ℝ) ^ 5) * (200000 * (q : ℝ) ^ 3) ≤ (10 ^ 10 : ℝ) * (q : ℝ) ^ 9 := by
          have hq8 : (q : ℝ) ^ 8 ≤ (q : ℝ) ^ 9 :=
            pow_le_pow_right₀ (Nat.one_le_cast.mpr (by omega)) (by omega)
          nlinarith [pow_pos hq_pos 8]
        have hpow4 : ((64 * (q : ℝ) ^ 5) * (200000 * (q : ℝ) ^ 3)) ^ 4 ≤
            (10 ^ 10 : ℝ) ^ 4 * (q : ℝ) ^ 36 := by
          calc ((64 * (q : ℝ) ^ 5) * (200000 * (q : ℝ) ^ 3)) ^ 4
              ≤ ((10 ^ 10 : ℝ) * (q : ℝ) ^ 9) ^ 4 := pow_le_pow_left₀ (by positivity) hle 4
            _ = (10 ^ 10 : ℝ) ^ 4 * (q : ℝ) ^ 36 := by ring
        have hlt1 := hQ5_bd.le
        have hmul := mul_le_mul_of_nonneg_right hlt1 (Real.exp_pos ((β / 16) * (q : ℝ))).le
        rw [one_mul, mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
          mul_one] at hmul
        exact hpow4.trans hmul
      calc ((64 * (q : ℝ) ^ 5) * (200000 * (q : ℝ) ^ 3)) ^ (4 * s)
          = (((64 * (q : ℝ) ^ 5) * (200000 * (q : ℝ) ^ 3)) ^ 4) ^ s := by rw [pow_mul]
        _ ≤ (Real.exp ((β / 16) * (q : ℝ))) ^ s := pow_le_pow_left₀ (by positivity) h1 s
        _ = Real.exp ((β / 16) * (s : ℝ) * (q : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hM_ge : 1 / (16 * C_β * (y : ℝ) ^ 3 * Real.exp ((17 / 16 : ℝ) * β * (q : ℝ)) *
          Real.exp ((β / 16) * (s : ℝ) * (q : ℝ))) ≤ M_fac := by
      have hmq_le_y : (m : ℝ) * (q : ℝ) ≤ (y : ℝ) := by
        have : (m : ℝ) * (q : ℝ) = 2 * ((s : ℝ) * (q : ℝ)) := by dsimp only [m]; push_cast; ring
        linarith [hsq_bounds.2]
      have hδ2_ge : 1 / (16 * C_β * (q : ℝ) ^ 2 * Real.exp ((17 / 16 : ℝ) * β * (q : ℝ))) ≤ 2 *
        δ2 := by
        dsimp only [δ2]
        have hrew : 2 * (1 / (4 * (q1 : ℝ) * (((n + 2 : ℕ) : ℝ) ^ 2))) =
            1 / (2 * (q1 : ℝ) * (((n + 2 : ℕ) : ℝ) ^ 2)) := by ring
        rw [hrew]
        refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
        have hn2 : ((n + 2 : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by
          exact_mod_cast (show n + 2 ≤ 2 * q by omega)
        have hn2_sq : (((n + 2 : ℕ) : ℝ) ^ 2) ≤ 4 * (q : ℝ) ^ 2 := by nlinarith
        have hq1e := hq1_exp
        have hstep : 2 * (q1 : ℝ) * (((n + 2 : ℕ) : ℝ) ^ 2) ≤
            2 * (C_β * Real.exp ((17 / 16 : ℝ) * β * (q : ℝ))) * (4 * (q : ℝ) ^ 2) := by gcongr
        have hrew2 : 2 * (C_β * Real.exp ((17 / 16 : ℝ) * β * (q : ℝ))) * (4 * (q : ℝ) ^ 2) =
            8 * C_β * (q : ℝ) ^ 2 * Real.exp ((17 / 16 : ℝ) * β * (q : ℝ)) := by ring
        have hnn : 0 ≤ C_β * (q : ℝ) ^ 2 * Real.exp ((17 / 16 : ℝ) * β * (q : ℝ)) := by positivity
        linarith only [hstep, hrew2, hnn]
      have hqyR : (q : ℝ) ≤ (y : ℝ) := by exact_mod_cast (show (q : ℤ) ≤ y by omega)
      have hq2_le_y2 : (q : ℝ) ^ 2 ≤ (y : ℝ) ^ 2 := pow_le_pow_left₀ hq_pos.le hqyR 2
      have hpow_st : (1 / (200000 * (q : ℝ) ^ 3)) ^ (4 * s) ≤
          (((m - 1 : ℕ) : ℝ) / (2 * Real.exp 1 * (q1 : ℝ))) ^ (2 * (m - 1)) := by
        have hle1 : 1 / (200000 * (q : ℝ) ^ 3) ≤ 1 :=
          (div_le_one (by positivity)).mpr
            (by have : (1 : ℝ) ≤ (q : ℝ) ^ 3 := one_le_pow₀ (Nat.one_le_cast.mpr (by omega))
                linarith)
        calc (1 / (200000 * (q : ℝ) ^ 3)) ^ (4 * s)
            ≤ (1 / (200000 * (q : ℝ) ^ 3)) ^ (2 * (m - 1)) :=
              pow_le_pow_of_le_one (by positivity) hle1 (by omega)
          _ ≤ (((m - 1 : ℕ) : ℝ) / (2 * Real.exp 1 * (q1 : ℝ))) ^ (2 * (m - 1)) :=
              pow_le_pow_left₀ (by positivity) hstirling_base _
      have h2m_eq : 2 * m = 4 * s := by dsimp only [m]; ring
      calc 1 / (16 * C_β * (y : ℝ) ^ 3 * Real.exp ((17 / 16 : ℝ) * β * (q : ℝ)) *
              Real.exp ((β / 16) * (s : ℝ) * (q : ℝ)))
          ≤ (1 / (y : ℝ)) *
            (1 / (16 * C_β * (y : ℝ) ^ 2 * Real.exp ((17 / 16 : ℝ) * β * (q : ℝ)))) *
              (1 / (((64 * (q : ℝ) ^ 5) * (200000 * (q : ℝ) ^ 3)) ^ (4 * s))) := by
            rw [show (1 / (y : ℝ)) *
              (1 / (16 * C_β * (y : ℝ) ^ 2 * Real.exp ((17 / 16 : ℝ) * β * (q : ℝ)))) *
                (1 / (((64 * (q : ℝ) ^ 5) * (200000 * (q : ℝ) ^ 3)) ^ (4 * s))) =
              1 / (16 * C_β * (y : ℝ) ^ 3 * Real.exp ((17 / 16 : ℝ) * β * (q : ℝ)) *
                (((64 * (q : ℝ) ^ 5) * (200000 * (q : ℝ) ^ 3)) ^ (4 * s))) by
              have hyR_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy_pos
              field_simp [hyR_pos.ne', hCβ_pos.ne', (Real.exp_pos _).ne', hq_pos.ne']]
            refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
            gcongr
        _ ≤ (1 / ((m : ℝ) * (q : ℝ))) * (2 * δ2) *
              ((1 / (64 * (q : ℝ) ^ 5)) ^ (2 * m) * (1 / (200000 * (q : ℝ) ^ 3)) ^ (4 * s)) := by
            have hrew_p : 1 / (((64 * (q : ℝ) ^ 5) * (200000 * (q : ℝ) ^ 3)) ^ (4 * s)) =
                (1 / (64 * (q : ℝ) ^ 5)) ^ (2 * m) * (1 / (200000 * (q : ℝ) ^ 3)) ^ (4 * s) := by
              rw [h2m_eq, mul_pow, one_div_pow, one_div_pow, one_div_mul_one_div]
            rw [hrew_p]
            gcongr
            exact (div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr)).trans hδ2_ge
        _ ≤ (1 / ((m : ℝ) * (q : ℝ))) * (2 * δ2) *
              ((1 / (64 * (q : ℝ) ^ 5)) ^ (2 * m) *
                (((m - 1 : ℕ) : ℝ) / (2 * Real.exp 1 * (q1 : ℝ))) ^ (2 * (m - 1))) := by gcongr
        _ = M_fac := by dsimp only [M_fac]; ring
    have hM_pos : 0 < M_fac := lt_of_lt_of_le (by positivity) hM_ge
    rw [div_le_iff₀ hM_pos]
    have hmul :=
      mul_le_mul_of_nonneg_left hM_ge (by positivity : 0 ≤ 2 * C_det * 16 * C_β * (y : ℝ) ^ 3 *
      Real.exp ((17 / 16 : ℝ) * β * (q : ℝ)) * Real.exp ((β / 16) * (s : ℝ) * (q : ℝ)))
    have hyR_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy_pos
    have hsimpl : 2 * C_det * 16 * C_β * (y : ℝ) ^ 3 * Real.exp ((17 / 16 : ℝ) * β * (q : ℝ)) *
        Real.exp ((β / 16) * (s : ℝ) * (q : ℝ)) *
        (1 / (16 * C_β * (y : ℝ) ^ 3 * Real.exp ((17 / 16 : ℝ) * β * (q : ℝ)) *
          Real.exp ((β / 16) * (s : ℝ) * (q : ℝ)))) = 2 * C_det := by
      field_simp [hyR_pos.ne', hCβ_pos.ne', (Real.exp_pos _).ne']
    exact hsimpl.symm.le.trans hmul
  exact hM_inv

/-- **Case 2b helper** (`128 * q ≤ y < q1 / 64`, `q1 / (200 (n + 1)^2) < y`): extracted from
`exp_decay_pos_of_isGoodPhase` to keep proof terms modular and fast. -/
private theorem exp_decay_case2b {α coupling θ E : ℝ} {u : ℤ → ℂ}
    (hα : Irrational α)
    (hu : IsAMSolution α coupling θ E u)
    (hc1 : 1 ≤ |coupling|)
    {β L ε C_det C_u C_β B_min : ℝ} {d_u n : ℕ} {y : ℤ}
    (hβ_pos : 0 < β) (hL_def : L = Real.log |coupling|)
    (hL_ge : 2 * β ≤ L)
    (hε_def : ε = β / 1024) (hε_pos : 0 < ε)
    (hC_det_pos : 0 < C_det)
    (hdet_up : ∀ (k : ℕ) (x : ℝ),
      |dirichletDet α coupling x E k| ≤ C_det * Real.exp ((Real.log |coupling| + ε) * (k : ℝ)))
    (hCu_pos : 0 < C_u) (hCu : ∀ x : ℤ, ‖u x‖ ≤ C_u * (1 + |(x : ℝ)|) ^ d_u)
    (hCβ_pos : 0 < C_β)
    (hBmin_def : B_min = min ‖u 0‖ 1) (hBmin_pos : 0 < B_min)
    (hq512 : 512 ≤ bestApproxDenom hα n)
    (hq1_exp : (bestApproxDenom hα (n + 1) : ℝ) ≤
      C_β * Real.exp ((17 / 16 : ℝ) * β * (bestApproxDenom hα n : ℝ)))
    (hpart2_n1 : ∀ r : ℤ, |r| ≤ 4 * (bestApproxDenom hα (n + 1) : ℤ) →
      1 / (4 * (bestApproxDenom hα (n + 1) : ℝ) * (((n + 2 : ℕ) : ℝ) ^ 2)) ≤
        distToInt (2 * θ + (r : ℝ) * α))
    (hy_hi_q1 : y < ((bestApproxDenom hα (n + 1) / 64 : ℕ) : ℤ))
    (hcase1 : (bestApproxDenom hα (n + 1) : ℝ) / (200 * (((n + 1 : ℕ) : ℝ) ^ 2)) < (y : ℝ))
    (hcase2a : 128 * (bestApproxDenom hα n : ℤ) ≤ y)
    (hQ5_bd : (10 ^ 10 : ℝ) ^ 4 * (bestApproxDenom hα n : ℝ) ^ 36 *
      Real.exp (-(β / 16) * (bestApproxDenom hα n : ℝ)) < 1)
    (hYp : 2 * C_det * 16 * C_β * C_u * (3 : ℝ) ^ d_u * Real.exp (3 * L) *
      (y : ℝ) ^ (3 + d_u) * Real.exp (-(β / 4096) * (y : ℝ)) < B_min) :
    ‖u y‖ ≤ Real.exp (-(β / 65536) * (y : ℝ)) := by
  subst hL_def hε_def hBmin_def
  set L : ℝ := Real.log |coupling|
  set ε : ℝ := β / 1024
  set B_min : ℝ := min ‖u 0‖ 1
  set q := bestApproxDenom hα n
  set q1 := bestApproxDenom hα (n + 1)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqZ_pos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr (by omega)
  have hq1_pos : (0 : ℝ) < (q1 : ℝ) :=
    Nat.cast_pos.mpr (by have := bestApproxDenom_strictMono hα n; omega)
  have hn_le_q : n + 1 ≤ q := succ_le_bestApproxDenom hα n
  have hn_le_qR : ((n + 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hn_le_q
  have hy_pos : 0 < y := by omega
  have hy_lt_q1_64 : (y : ℝ) < (q1 : ℝ) / 64 := by
    have : 64 * y < (q1 : ℤ) := by omega
    have : 64 * (y : ℝ) < (q1 : ℝ) := by exact_mod_cast this
    linarith
  set δ2 : ℝ := 1 / (4 * (q1 : ℝ) * (((n + 2 : ℕ) : ℝ) ^ 2))
  have hδ2_pos : 0 < δ2 := by positivity
  set s : ℕ := (y / (16 * (q : ℤ))).toNat
  set m : ℕ := 2 * s
  have hs_cast : (s : ℤ) = y / (16 * (q : ℤ)) :=
    Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by omega))
  have hs_ge8 : 8 ≤ s := by
    have h1 := Int.mul_ediv_add_emod y (16 * (q : ℤ))
    have h2 := Int.emod_lt_of_pos y (show (0 : ℤ) < 16 * (q : ℤ) by omega)
    nlinarith [hs_cast]
  have hsq_bounds : (y : ℝ) / 18 ≤ (s : ℝ) * (q : ℝ) ∧ (s : ℝ) * (q : ℝ) ≤ (y : ℝ) / 16 := by
    have h1 := Int.mul_ediv_add_emod y (16 * (q : ℤ))
    have h2 := Int.emod_nonneg y (show (16 * (q : ℤ)) ≠ 0 by omega)
    have h3 := Int.emod_lt_of_pos y (show (0 : ℤ) < 16 * (q : ℤ) by omega)
    have hlo : y ≤ 18 * (s : ℤ) * (q : ℤ) := by nlinarith [hs_cast]
    have hhi : 16 * (s : ℤ) * (q : ℤ) ≤ y := by nlinarith [hs_cast]
    have hloR : (y : ℝ) ≤ 18 * (s : ℝ) * (q : ℝ) := by exact_mod_cast hlo
    have hhiR : 16 * (s : ℝ) * (q : ℝ) ≤ (y : ℝ) := by exact_mod_cast hhi
    exact ⟨by linarith, by linarith⟩
  set M_fac : ℝ := (1 / ((m : ℝ) * (q : ℝ))) * (1 / (64 * (q : ℝ) ^ 5)) ^ (2 * m) *
    (2 * δ2) * (((m - 1 : ℕ) : ℝ) / (2 * Real.exp 1 * (q1 : ℝ))) ^ (2 * (m - 1))
  have hM_inv : 2 * C_det / M_fac ≤
      2 * C_det * 16 * C_β * (y : ℝ) ^ 3 *
        Real.exp ((17 / 16 : ℝ) * β * (q : ℝ)) * Real.exp ((β / 16) * (s : ℝ) * (q : ℝ)) :=
    exp_decay_case2b_M_inv hα hβ_pos hC_det_pos hCβ_pos hq512 hq1_exp hcase1 hcase2a hQ5_bd
  have hRHS_2b : (2 * C_det / M_fac) *
        Real.exp (-L * ((((s / 4) * q - 2 : ℕ) : ℝ)) + ε * ((m * q - 1 : ℕ) : ℝ)) *
        (C_u * (1 + 2 * (y : ℝ)) ^ d_u) <
      B_min * Real.exp (-(β / 65536) * (y : ℝ)) := by
    have hy1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy_pos
    have h1 : (1 + 2 * (y : ℝ)) ^ d_u ≤ (3 * (y : ℝ)) ^ d_u :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hy1]) d_u
    have hexp_2b : Real.exp ((17 / 16 : ℝ) * β * (q : ℝ)) *
      Real.exp ((β / 16) * (s : ℝ) * (q : ℝ)) *
          Real.exp (-L * ((((s / 4) * q - 2 : ℕ) : ℝ)) + ε * ((m * q - 1 : ℕ) : ℝ)) ≤
        Real.exp (3 * L) * Real.exp (-(β / 4096) * (y : ℝ)) * Real.exp (-(β / 65536) * (y : ℝ)) :=
          by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hs4 : ((s : ℝ) / 4 - 1) * (q : ℝ) - 2 ≤ ((((s / 4) * q - 2 : ℕ) : ℝ)) := by
        have h1 : s ≤ 4 * (s / 4) + 3 := by omega
        have h1R : (s : ℝ) ≤ 4 * ((s / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast h1
        have hsub : ((((s / 4) * q - 2 : ℕ) : ℝ)) = ((s / 4 : ℕ) : ℝ) * (q : ℝ) - 2 := by
          have hs4q : 2 ≤ (s / 4) * q := by
            have hs4_2 : 2 ≤ s / 4 := by omega
            nlinarith only [hs4_2, hq512]
          rw [Nat.cast_sub hs4q, Nat.cast_mul]; norm_num
        rw [hsub]; nlinarith only [h1R, hq_pos]
      have hmq1 : ((m * q - 1 : ℕ) : ℝ) ≤ 2 * (s : ℝ) * (q : ℝ) := by
        have : m * q - 1 ≤ 2 * s * q := by dsimp only [m]; omega
        exact_mod_cast this
      have hs8R : (8 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge8
      have hq_le_sq : (q : ℝ) ≤ (s : ℝ) * (q : ℝ) / 8 := by nlinarith only [hs8R, hq_pos]
      dsimp only [ε]; nlinarith only [hs4, hmq1, hq_le_sq, hL_ge, hβ_pos, hsq_bounds.1, hq_pos]
    calc (2 * C_det / M_fac) *
          Real.exp (-L * ((((s / 4) * q - 2 : ℕ) : ℝ)) + ε * ((m * q - 1 : ℕ) : ℝ)) *
          (C_u * (1 + 2 * (y : ℝ)) ^ d_u)
        ≤ (2 * C_det * 16 * C_β * (y : ℝ) ^ 3 *
              Real.exp ((17 / 16 : ℝ) * β * (q : ℝ)) * Real.exp ((β / 16) * (s : ℝ) * (q : ℝ))) *
            Real.exp (-L * ((((s / 4) * q - 2 : ℕ) : ℝ)) + ε * ((m * q - 1 : ℕ) : ℝ)) *
            (C_u * (3 * (y : ℝ)) ^ d_u) := by gcongr
      _ = (2 * C_det * 16 * C_β * (y : ℝ) ^ 3) *
            (Real.exp ((17 / 16 : ℝ) * β * (q : ℝ)) * Real.exp ((β / 16) * (s : ℝ) * (q : ℝ)) *
              Real.exp (-L * ((((s / 4) * q - 2 : ℕ) : ℝ)) + ε * ((m * q - 1 : ℕ) : ℝ))) *
            (C_u * (3 * (y : ℝ)) ^ d_u) := by ring
      _ ≤ (2 * C_det * 16 * C_β * (y : ℝ) ^ 3) *
            (Real.exp (3 * L) * Real.exp (-(β / 4096) * (y : ℝ)) *
              Real.exp (-(β / 65536) * (y : ℝ))) *
            (C_u * (3 * (y : ℝ)) ^ d_u) := by gcongr
      _ = (2 * C_det * 16 * C_β * C_u * (3 : ℝ) ^ d_u * Real.exp (3 * L) * (y : ℝ) ^ (3 + d_u) *
            Real.exp (-(β / 4096) * (y : ℝ))) * Real.exp (-(β / 65536) * (y : ℝ)) := by
            rw [mul_pow, pow_add]; ring
      _ < B_min * Real.exp (-(β / 65536) * (y : ℝ)) := mul_lt_mul_of_pos_right hYp (Real.exp_pos _)
  have h0_c : (2 * C_det / M_fac) *
        Real.exp (-L * ((((s / 4) * q - 2 : ℕ) : ℝ)) + ε * ((m * q - 1 : ℕ) : ℝ)) *
        (C_u * (1 + 2 * (y : ℝ)) ^ d_u) < ‖u 0‖ :=
    hRHS_2b.trans_le ((mul_le_of_le_one_right hBmin_pos.le
      (Real.exp_le_one_iff.mpr
        (by nlinarith only [hβ_pos, (show (0 : ℝ) < (y : ℝ) by exact_mod_cast hy_pos)]))).trans
        (min_le_left _ _))
  have hres := case2b_stirling_decay hα hu hc1 hC_det_pos hε_pos hCu_pos hdet_up hCu n (by omega)
    y hcase2a (hy_lt_q1_64.trans (by linarith)) hδ2_pos hpart2_n1 h0_c
  refine hres.trans (hRHS_2b.le.trans ?_)
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le).trans (by rw [one_mul])

/-- **Positive-half Anderson Localization (`y > 0`, `0 < β(α) < ∞`, `|λ| ≥ e^{2 β(α)}`):**
for any good phase `θ`, generalized eigenfunction `u` (`u 0 ≠ 0`, polynomial growth) at
`E ∈ σ(H_{α, λ, θ})`, there exists `C > 0` such that `‖u y‖ ≤ C * exp (-(β / 65536) * y)`
for all `y > 0`. -/
private theorem exp_decay_pos_of_isGoodPhase {α coupling θ E : ℝ} {u : ℤ → ℂ}
    (hα : Irrational α) (hne : (expDiophantineSet α).Nonempty)
    (hβ_pos : 0 < diophantineBetaFinite α)
    (hc_ge : Real.exp (2 * diophantineBetaFinite α) ≤ |coupling|)
    (hgood : IsGoodPhase hα θ)
    (hE : (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM α coupling θ))
    (hu : IsAMSolution α coupling θ E u) (hu0 : u 0 ≠ 0)
    (hpoly : ∃ C_u > 0, ∃ d_u : ℕ, ∀ x : ℤ, ‖u x‖ ≤ C_u * (1 + |(x : ℝ)|) ^ d_u) :
    ∃ C > 0, ∀ y : ℤ, 0 < y →
      ‖u y‖ ≤ C * Real.exp (-(diophantineBetaFinite α / 65536) * (y : ℝ)) := by
  set β : ℝ := diophantineBetaFinite α
  set L : ℝ := Real.log |coupling|
  have hc1 : 1 ≤ |coupling| := (Real.one_le_exp (by positivity)).trans hc_ge
  have hc_pos : 0 < |coupling| := lt_of_lt_of_le zero_lt_one hc1
  have hL_ge : 2 * β ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hc_ge
    rwa [Real.log_exp] at this
  have hL_pos : 0 < L := by linarith
  obtain ⟨C_u, hCu_pos, d_u, hCu⟩ := hpoly
  have hu0_pos : 0 < ‖u 0‖ := norm_pos_iff.mpr hu0
  set ε : ℝ := β / 1024
  have hε_pos : 0 < ε := by positivity
  obtain ⟨C_det, hC_det_ge1, hdet_up⟩ :=
    exists_uniform_dirichletDet_upper_bound hα coupling θ E hc1 hE hε_pos
  have hC_det_pos : 0 < C_det := lt_of_lt_of_le zero_lt_one hC_det_ge1
  have hdioph_17 : isExpDiophantine α ((17 / 16 : ℝ) * β) :=
    isExpDiophantine_of_gt_diophantineBetaFinite hne (by linarith)
  obtain ⟨C_β₀, hCβ₀_pos, hq1_le_exp₀⟩ :=
    bestApproxDenom_succ_le_exp hα (by positivity : (0 : ℝ) ≤ (17 / 16 : ℝ) * β) hdioph_17
  set C_β : ℝ := max C_β₀ 1
  have hCβ_pos : 0 < C_β := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hq1_le_exp : ∀ n : ℕ,
      (bestApproxDenom hα (n + 1) : ℝ) ≤
        C_β * Real.exp ((17 / 16 : ℝ) * β * (bestApproxDenom hα n : ℝ)) := fun n =>
    (hq1_le_exp₀ n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  obtain ⟨N_good, hN_good⟩ := hgood.2
  -- Polynomial-vs-exponential thresholds (6 tiny applications of `eventually_poly_mul_exp_lt`!).
  set B_min : ℝ := min ‖u 0‖ 1
  have hBmin_pos : 0 < B_min := lt_min hu0_pos zero_lt_one
  -- (1) Case 0 threshold: `2 C_det * 8192 * q^14 * C_u * (3 q)^d_u * exp (3 L) * exp (-(β/512) q) <
  -- B_min`
  obtain ⟨Q₀, hQ₀⟩ := eventually_poly_mul_exp_lt
    (A := 2 * C_det * 8192 * C_u * (3 : ℝ) ^ d_u * Real.exp (3 * L))
    (c := β / 512) (B := B_min) (by positivity) (by positivity) hBmin_pos (14 + d_u)
  -- (2) Deep non-resonant boost threshold (`h_cut = 3 q / 8`)
  obtain ⟨Q₁, hQ₁⟩ := eventually_poly_mul_exp_lt
    (A := 2 * C_det * 16384 * Real.exp (3 * L))
    (c := β / 128) (B := 1) (by positivity) (by positivity) zero_lt_one 14
  -- (3) Case 1 general non-resonant + `u 0` threshold (`h_cut = 31 q / 64`)
  obtain ⟨Q₂, hQ₂⟩ := eventually_poly_mul_exp_lt
    (A := 2 * C_det * 16384 * C_u * (4 : ℝ) ^ d_u * Real.exp (3 * L))
    (c := β / 128) (B := B_min) (by positivity) (by positivity) hBmin_pos (14 + d_u)
  -- (4) Case 1 resonant threshold (`m = 2`)
  obtain ⟨Q₃, hQ₃⟩ := eventually_poly_mul_exp_lt
    (A := 2 * C_det * (4 * (64 : ℝ) ^ 4 * 64 * Real.exp 1 * C_β) * C_u * (4 : ℝ) ^ d_u *
      Real.exp (5 * L))
    (c := β / 32) (B := B_min) (by positivity) (by positivity) hBmin_pos (27 + d_u)
  -- (5) Case 2a threshold (`q1 < 25600 * q^3`, `δ_min = 1 / (4 q1 (n+2)^2)`)
  obtain ⟨Q₄, hQ₄⟩ := eventually_poly_mul_exp_lt
    (A := 2 * C_det * (4 * (64 : ℝ) ^ 4 * (16 * 25600 : ℝ) ^ 3 * Real.exp 1) * C_u *
      (135 : ℝ) ^ d_u *
      Real.exp (5 * L))
    (c := β / 128) (B := B_min) (by positivity) (by positivity) hBmin_pos (45 + d_u)
  -- (6) Case 2b per-block Stirling base threshold: `(10^10 * q^9)^4 * exp (-(β / 16) * q) < 1`
  obtain ⟨Q₅, hQ₅⟩ := eventually_poly_mul_exp_lt
    (A := (10 ^ 10 : ℝ) ^ 4) (c := β / 16) (B := 1) (by positivity) (by positivity) zero_lt_one 36
  -- (7) Case 1 walk & Case 2b final polynomial absorption in `y`:
  obtain ⟨Y_poly, hY_poly⟩ := eventually_poly_mul_exp_lt
    (A := 2 * C_det * 16 * C_β * C_u * (3 : ℝ) ^ d_u * Real.exp (3 * L))
    (c := β / 4096) (B := B_min) (by positivity) (by positivity) hBmin_pos (3 + d_u)
  set Q_star : ℕ := max (max (max Q₀ Q₁) (max Q₂ Q₃)) (max (max Q₄ Q₅) (max 512 (2 * Y_poly)))
  set N_star : ℕ := max (max N_good 1) Q_star
  set Y_cut : ℕ := bestApproxDenom hα N_star / 64 + 1
  -- Main claim: for every `y : ℤ` with `Y_cut ≤ y`, `‖u y‖ ≤ exp (-(β / 65536) * y)`!
  have hmain_large : ∀ y : ℤ, (Y_cut : ℤ) ≤ y →
      ‖u y‖ ≤ Real.exp (-(β / 65536) * (y : ℝ)) := by
    intro y hy_cut
    -- Find unique `n ≥ N_star` with `q_n / 64 ≤ y < q_{n+1} / 64`!
    have hex_gt : ∃ m : ℕ, y < ((bestApproxDenom hα m / 64 : ℕ) : ℤ) := by
      refine ⟨64 * y.toNat + 64, ?_⟩
      have h1 := succ_le_bestApproxDenom hα (64 * y.toNat + 64)
      omega
    set m₀ : ℕ := Nat.find hex_gt
    have hm₀_lt : y < ((bestApproxDenom hα m₀ / 64 : ℕ) : ℤ) := Nat.find_spec hex_gt
    have hm₀_gt : N_star < m₀ := by
      by_contra hle; push Not at hle
      have hmono_all : ∀ a b : ℕ, a ≤ b → bestApproxDenom hα a ≤ bestApproxDenom hα b := by
        intro a b hab
        induction hab with
        | refl => exact le_rfl
        | step _ ih => exact ih.trans (bestApproxDenom_strictMono hα _).le
      have hmono := hmono_all m₀ N_star hle
      omega
    set n : ℕ := m₀ - 1
    have hn_ge : N_star ≤ n := by omega
    have hn_succ : n + 1 = m₀ := by omega
    have hy_lo_q : ((bestApproxDenom hα n / 64 : ℕ) : ℤ) ≤ y := by
      have hnot := Nat.find_min hex_gt (show n < m₀ by omega)
      omega
    have hy_hi_q1 : y < ((bestApproxDenom hα (n + 1) / 64 : ℕ) : ℤ) := by rwa [hn_succ]
    set q := bestApproxDenom hα n
    set q1 := bestApproxDenom hα (n + 1)
    have hq_ge : Q_star ≤ q :=
      (le_trans (le_max_right _ _) hn_ge).trans
      (le_trans (Nat.le_succ _) (succ_le_bestApproxDenom hα n))
    have hq512 : 512 ≤ q :=
      (le_trans (le_max_left 512 (2 * Y_poly))
      (le_trans (le_max_right _ _) (le_max_right _ _))).trans hq_ge
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hqZ_pos : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr (by omega)
    have hq1_pos : (0 : ℝ) < (q1 : ℝ) :=
      Nat.cast_pos.mpr (by have := bestApproxDenom_strictMono hα n; omega)
    have hn_le_q : n + 1 ≤ q := succ_le_bestApproxDenom hα n
    have hn_le_qR : ((n + 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hn_le_q
    have hpart2_n : ∀ r : ℤ, |r| ≤ 4 * (q : ℤ) →
        1 / (4 * (q : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2)) ≤ distToInt (2 * θ + (r : ℝ) * α) :=
      hN_good n (le_trans (le_trans (le_max_left N_good 1) (le_max_left _ _)) hn_ge)
    have hpart2_n1 : ∀ r : ℤ, |r| ≤ 4 * (q1 : ℤ) →
        1 / (4 * (q1 : ℝ) * (((n + 2 : ℕ) : ℝ) ^ 2)) ≤ distToInt (2 * θ + (r : ℝ) * α) :=
      hN_good (n + 1)
        (le_trans (le_trans (le_max_left N_good 1) (le_max_left _ _)) (hn_ge.trans (Nat.le_succ n)))
    have hy_pos : 0 < y := by omega
    -- SPLIT 1: Case 0 (`y ≤ 63 * q / 64`)!
    by_cases hcase0 : y ≤ ((63 * q / 64 : ℕ) : ℤ)
    · set δ0 : ℝ := 1 / (4 * (q : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2))
      have hδ0_pos : 0 < δ0 := by positivity
      set M_fac0 : ℝ := (1 / (q : ℝ)) * (1 / (64 * (q : ℝ) ^ 5)) ^ 2 * (2 * δ0)
      have hM0_ge : 1 / (8192 * (q : ℝ) ^ 14) ≤ M_fac0 := by
        dsimp only [M_fac0, δ0]
        have hrew : (1 / (q : ℝ)) * (1 / (64 * (q : ℝ) ^ 5)) ^ 2 *
          (2 * (1 / (4 * (q : ℝ) * (((n + 1 : ℕ) : ℝ) ^ 2)))) =
            1 / (8192 * (q : ℝ) ^ 12 * (((n + 1 : ℕ) : ℝ) ^ 2)) := by
          field_simp [hq_pos.ne']; ring
        rw [hrew]
        refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
        have hn2 : (((n + 1 : ℕ) : ℝ) ^ 2) ≤ (q : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hn_le_qR 2
        nlinarith [pow_pos hq_pos 12]
      have hRHS_le : (2 * C_det / M_fac0) *
            Real.exp (-L * (((q / 256 - 2 : ℕ) : ℝ)) + ε * ((q - 1 : ℕ) : ℝ)) *
            (C_u * (1 + 2 * (q : ℝ)) ^ d_u) <
          B_min * Real.exp (-(β / 256) * (q : ℝ)) := by
        have h1 : 2 * C_det / M_fac0 ≤ 2 * C_det * 8192 * (q : ℝ) ^ 14 := by
          rw [div_le_iff₀ (by positivity)]
          have := mul_le_mul_of_nonneg_left hM0_ge
            (by positivity : 0 ≤ 2 * C_det * 8192 * (q : ℝ) ^ 14)
          have hsimpl : 2 * C_det * 8192 * (q : ℝ) ^ 14 * (1 / (8192 * (q : ℝ) ^ 14)) = 2 * C_det :=
            by
            field_simp [hq_pos.ne']
          linarith
        have h2 : (1 + 2 * (q : ℝ)) ^ d_u ≤ (3 * (q : ℝ)) ^ d_u :=
          pow_le_pow_left₀ (by positivity)
            (by have : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr (by omega); linarith) d_u
        have h3 : Real.exp (-L * (((q / 256 - 2 : ℕ) : ℝ)) + ε * ((q - 1 : ℕ) : ℝ)) ≤
            Real.exp (3 * L) * Real.exp (-(β / 512) * (q : ℝ)) * Real.exp (-(β / 256) * (q : ℝ)) :=
              by
          rw [← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hqdiv : (q : ℝ) / 256 - 3 ≤ ((q / 256 - 2 : ℕ) : ℝ) := by
            have h1 : q ≤ 256 * (q / 256) + 255 := by omega
            have h1R : (q : ℝ) ≤ 256 * ((q / 256 : ℕ) : ℝ) + 255 := by exact_mod_cast h1
            have hsub : ((q / 256 - 2 : ℕ) : ℝ) = ((q / 256 : ℕ) : ℝ) - 2 := by
              rw [Nat.cast_sub (by omega)]; norm_num
            rw [hsub]; linarith
          have hqm1 : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.sub_le q 1)
          dsimp only [ε]; nlinarith [hL_ge, hβ_pos]
        have hQ0_bd :=
          hQ₀ q ((le_trans (le_max_left Q₀ Q₁) (le_trans (le_max_left _ _) (le_max_left _ _))).trans
          hq_ge)
        calc (2 * C_det / M_fac0) *
            Real.exp (-L * (((q / 256 - 2 : ℕ) : ℝ)) + ε * ((q - 1 : ℕ) : ℝ)) *
              (C_u * (1 + 2 * (q : ℝ)) ^ d_u)
            ≤ (2 * C_det * 8192 * (q : ℝ) ^ 14) *
                (Real.exp (3 * L) * Real.exp (-(β / 512) * (q : ℝ)) *
                  Real.exp (-(β / 256) * (q : ℝ))) *
                (C_u * (3 * (q : ℝ)) ^ d_u) := by gcongr
          _ = (2 * C_det * 8192 * C_u * (3 : ℝ) ^ d_u * Real.exp (3 * L) * (q : ℝ) ^ (14 + d_u) *
                Real.exp (-(β / 512) * (q : ℝ))) * Real.exp (-(β / 256) * (q : ℝ)) := by
              rw [mul_pow, pow_add]; ring
          _ < B_min * Real.exp (-(β / 256) * (q : ℝ)) :=
              mul_lt_mul_of_pos_right hQ0_bd (Real.exp_pos _)
      have h0_c : (2 * C_det / M_fac0) *
            Real.exp (-L * (((q / 256 - 2 : ℕ) : ℝ)) + ε * ((q - 1 : ℕ) : ℝ)) *
            (C_u * (1 + 2 * (q : ℝ)) ^ d_u) < ‖u 0‖ :=
        hRHS_le.trans_le
          (mul_le_of_le_one_right hBmin_pos.le
          (Real.exp_le_one_iff.mpr (by nlinarith [hβ_pos, hq_pos])) |>.trans (min_le_left _ _))
      have hres := case0_consec_decay hα hu hc1 hC_det_pos hε_pos hCu_pos hdet_up hCu
        (by have : 1 ≤ N_star := le_trans (le_max_right N_good 1) (le_max_left _ _); omega)
        hq512 y hy_lo_q hcase0 hδ0_pos hpart2_n h0_c
      refine hres.trans (hRHS_le.le.trans ?_)
      have hB1 : B_min ≤ 1 := min_le_right _ _
      have hy_le_q : (y : ℝ) ≤ (q : ℝ) := by
        have : y ≤ (q : ℤ) := by omega
        exact_mod_cast this
      calc B_min * Real.exp (-(β / 256) * (q : ℝ))
          ≤ 1 * Real.exp (-(β / 256) * (q : ℝ)) :=
            mul_le_mul_of_nonneg_right hB1 (Real.exp_pos _).le
        _ = Real.exp (-(β / 256) * (q : ℝ)) := one_mul _
        _ ≤ Real.exp (-(β / 65536) * (y : ℝ)) := Real.exp_le_exp.mpr (by nlinarith [hβ_pos, hq_pos])
    -- SPLIT 2: `63 * q / 64 < y < q1 / 64`, so automatically `63 * q < q1`!
    push Not at hcase0
    have hq1_gt_63q : 63 * q < q1 := by omega
    have hq1_gt_63qR : 63 * (q : ℝ) < (q1 : ℝ) := by exact_mod_cast hq1_gt_63q
    have hy_lt_q1_64 : (y : ℝ) < (q1 : ℝ) / 64 := by
      have : 64 * y < (q1 : ℤ) := by omega
      have : 64 * (y : ℝ) < (q1 : ℝ) := by exact_mod_cast this
      linarith
    have hy_gt_q_half : (q : ℝ) / 2 < (y : ℝ) := by
      have : (q : ℤ) / 2 < y := by omega
      have : 2 * y > (q : ℤ) := by omega
      have : (q : ℝ) < 2 * (y : ℝ) := by exact_mod_cast this
      linarith
    -- Now split into Case 1 (`y ≤ q1 / (200 (n+1)^2)`) vs Case 2 (`y > q1 / (200 (n+1)^2)`).
    by_cases hcase1 : (y : ℝ) ≤ (q1 : ℝ) / (200 * (((n + 1 : ℕ) : ℝ) ^ 2))
    · have hQ1_bd :=
        hQ₁ q ((le_trans (le_max_right Q₀ Q₁) (le_trans (le_max_left _ _) (le_max_left _ _))).trans
        hq_ge)
      have hQ2_bd :=
        hQ₂ q ((le_trans (le_max_left Q₂ Q₃) (le_trans (le_max_right _ _) (le_max_left _ _))).trans
        hq_ge)
      have hQ3_bd :=
        hQ₃ q ((le_trans (le_max_right Q₂ Q₃) (le_trans (le_max_right _ _) (le_max_left _ _))).trans
        hq_ge)
      have hQ4_bd :=
        hQ₄ q ((le_trans (le_max_left Q₄ Q₅) (le_trans (le_max_left _ _) (le_max_right _ _))).trans
        hq_ge)
      have hY_y : Y_poly ≤ y.toNat := by
        have : 2 * Y_poly ≤ q :=
          (le_trans (le_max_right 512 (2 * Y_poly))
          (le_trans (le_max_right _ _) (le_max_right _ _))).trans hq_ge
        omega
      have hYp := hY_poly y.toNat hY_y
      have hy_cast : (y.toNat : ℝ) = (y : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [hy_cast] at hYp
      exact exp_decay_case1 hα hu hc1 hβ_pos rfl hL_ge hL_pos rfl hε_pos hC_det_ge1 hC_det_pos
        hdet_up hCu_pos hCu (le_max_right C_β₀ 1) hCβ_pos rfl hBmin_pos hq512 (hq1_le_exp n)
        hpart2_n hcase0 hy_hi_q1 hcase1 hQ1_bd hQ2_bd hQ3_bd hQ4_bd hYp
    · push Not at hcase1
      by_cases hcase2a : y < 128 * (q : ℤ)
      · have hQ4_bd :=
          hQ₄ q ((le_trans (le_max_left Q₄ Q₅)
          (le_trans (le_max_left _ _) (le_max_right _ _))).trans hq_ge)
        exact exp_decay_case2a hα hu hc1 hβ_pos rfl hL_ge hL_pos rfl hε_pos hC_det_pos
          hdet_up hCu_pos hCu rfl hBmin_pos hq512 hpart2_n1 hcase0 hy_hi_q1 hcase1 hcase2a hQ4_bd
      · push Not at hcase2a
        have hQ5_bd :=
          hQ₅ q ((le_trans (le_max_right Q₄ Q₅)
          (le_trans (le_max_left _ _) (le_max_right _ _))).trans hq_ge)
        have hY_y : Y_poly ≤ y.toNat := by
          have : 2 * Y_poly ≤ q :=
            (le_trans (le_max_right 512 (2 * Y_poly))
            (le_trans (le_max_right _ _) (le_max_right _ _))).trans hq_ge
          omega
        have hYp := hY_poly y.toNat hY_y
        have hy_cast : (y.toNat : ℝ) = (y : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
        rw [hy_cast] at hYp
        exact exp_decay_case2b hα hu hc1 hβ_pos rfl hL_ge rfl hε_pos hC_det_pos
          hdet_up hCu_pos hCu hCβ_pos rfl hBmin_pos hq512 (hq1_le_exp n) hpart2_n1
          hy_hi_q1 hcase1 hcase2a hQ5_bd hYp
  -- Absorb the finitely many `0 < y < Y_cut` into a constant `C ≥ 1`!
  set C_fin : ℝ := max 1 (C_u * (1 + (Y_cut : ℝ)) ^ d_u * Real.exp ((β / 65536) * (Y_cut : ℝ)))
  refine ⟨C_fin, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun y hy => ?_⟩
  by_cases hbig : (Y_cut : ℤ) ≤ y
  · exact (hmain_large y hbig).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _))
  · push Not at hbig
    have hyR : (y : ℝ) ≤ (Y_cut : ℝ) := by exact_mod_cast hbig.le
    have hu_y : ‖u y‖ ≤ C_u * (1 + (Y_cut : ℝ)) ^ d_u := by
      have h1 := hCu y
      rw [abs_of_pos (by exact_mod_cast hy : (0 : ℝ) < (y : ℝ))] at h1
      exact h1.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) d_u) hCu_pos.le)
    have hexp_ge : 1 ≤ Real.exp ((β / 65536) * (Y_cut : ℝ)) * Real.exp (-(β / 65536) * (y : ℝ)) :=
      by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [hβ_pos])
    calc ‖u y‖
        ≤ (C_u * (1 + (Y_cut : ℝ)) ^ d_u) * 1 := by rw [mul_one]; exact hu_y
      _ ≤ (C_u * (1 + (Y_cut : ℝ)) ^ d_u) *
            (Real.exp ((β / 65536) * (Y_cut : ℝ)) * Real.exp (-(β / 65536) * (y : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_ge (by positivity)
      _ = (C_u * (1 + (Y_cut : ℝ)) ^ d_u * Real.exp ((β / 65536) * (Y_cut : ℝ))) *
            Real.exp (-(β / 65536) * (y : ℝ)) := by ring
      _ ≤ C_fin * Real.exp (-(β / 65536) * (y : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- **Avila–Jitomirskaya (2009) Anderson Localization (`0 < β(α) < ∞`, `|λ| ≥ e^{2 β(α)}`):**
for any irrational `α` with `0 < β(α) < ∞`, `|coupling| ≥ exp (2 * β(α))`, any arithmetic good
phase `θ` (`IsGoodPhase hα θ`, holding for Lebesgue-a.e. `θ`), any `E ∈ σ(H_{α, λ, θ})`, and any
polynomially bounded solution `u` of `H_{α, λ, θ} u = E u` with `u 0 ≠ 0`, `u` decays
exponentially (`∃ C > 0, ∃ c > 0, ∀ y : ℤ, ‖u y‖ ≤ C * exp (-c * |y|)`), hence `u ∈ ℓ²(ℤ)`! -/
public theorem exp_decay_of_isGoodPhase_of_ge_exp_two_beta {α coupling θ E : ℝ} {u : ℤ → ℂ}
    (hα : Irrational α) (hne : (expDiophantineSet α).Nonempty)
    (hβ_pos : 0 < diophantineBetaFinite α)
    (hc_ge : Real.exp (2 * diophantineBetaFinite α) ≤ |coupling|)
    (hgood : IsGoodPhase hα θ)
    (hE : (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM α coupling θ))
    (hu : IsAMSolution α coupling θ E u) (hu0 : u 0 ≠ 0)
    (hpoly : ∃ C_u > 0, ∃ d_u : ℕ, ∀ x : ℤ, ‖u x‖ ≤ C_u * (1 + |(x : ℝ)|) ^ d_u) :
    ∃ C > 0, ∃ c > 0, ∀ y : ℤ, ‖u y‖ ≤ C * Real.exp (-c * |(y : ℝ)|) := by
  obtain ⟨C₁, hC₁, hpos⟩ :=
    exp_decay_pos_of_isGoodPhase hα hne hβ_pos hc_ge hgood hE hu hu0 hpoly
  -- Reflect `v k := u (-k)`, phase `-θ` to obtain the `y < 0` half by exact symmetry!
  have hgood_neg : IsGoodPhase hα (-θ) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨C, hC, h1⟩ := hgood.1
      refine ⟨C, hC, fun k => ?_⟩
      have hrew : distToInt (2 * (-θ) + (k : ℝ) * α) = distToInt (2 * θ + ((-k : ℤ) : ℝ) * α) := by
        rw [← distToInt_neg]; congr 1; push_cast; ring
      rw [hrew]
      simpa only [Int.cast_neg, abs_neg] using h1 (-k)
    · obtain ⟨N₀, hN₀⟩ := hgood.2
      refine ⟨N₀, fun n hn r hr => ?_⟩
      have hrew : distToInt (2 * (-θ) + (r : ℝ) * α) = distToInt (2 * θ + ((-r : ℤ) : ℝ) * α) := by
        rw [← distToInt_neg]; congr 1; push_cast; ring
      rw [hrew]
      exact hN₀ n hn (-r) (by rwa [abs_neg])
  have hE_neg : (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM α coupling (-θ)) := by
    rwa [spectrum_almostMathieuCLM_eq_of_irrational hα coupling (-θ) θ]
  have hu_neg : IsAMSolution α coupling (-θ) E (fun k => u (-k)) := by
    intro n
    have h1 := hu (-n)
    have hpot : almostMathieuPotential α coupling (-θ) n =
      almostMathieuPotential α coupling θ (-n) := by
      simp only [almostMathieuPotential]
      congr 1; rw [← Real.cos_neg]; congr 1; push_cast; ring
    rw [hpot]
    have h2 : -(n + 1) = -n - 1 := by ring
    have h3 : -(n - 1) = -n + 1 := by ring
    dsimp only; rw [h2, h3]
    linear_combination h1
  have hpoly_neg : ∃ C_u > 0, ∃ d_u : ℕ, ∀ x : ℤ, ‖u (-x)‖ ≤ C_u * (1 + |(x : ℝ)|) ^ d_u := by
    obtain ⟨C_u, hCu, d_u, hbd⟩ := hpoly
    exact ⟨C_u, hCu, d_u, fun x => by simpa only [Int.cast_neg, abs_neg] using hbd (-x)⟩
  obtain ⟨C₂, hC₂, hneg⟩ :=
    exp_decay_pos_of_isGoodPhase hα hne hβ_pos hc_ge hgood_neg hE_neg hu_neg
      (by simpa only [neg_zero] using hu0) hpoly_neg
  refine ⟨max (max C₁ C₂) (‖u 0‖ + 1), by positivity, diophantineBetaFinite α / 65536,
    by positivity, ?_⟩
  intro y
  rcases lt_trichotomy y 0 with hlt | rfl | hgt
  · have h1 := hneg (-y) (by omega)
    simp only [neg_neg, Int.cast_neg] at h1
    rw [abs_of_neg (Int.cast_lt_zero.mpr hlt)]
    exact h1.trans
      (mul_le_mul_of_nonneg_right ((le_max_right C₁ C₂).trans (le_max_left _ _))
      (Real.exp_pos _).le)
  · simp only [Int.cast_zero, abs_zero, mul_zero, Real.exp_zero, mul_one]
    exact (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
  · have h1 := hpos y hgt
    rw [abs_of_pos (Int.cast_pos.mpr hgt)]
    exact h1.trans
      (mul_le_mul_of_nonneg_right ((le_max_left C₁ C₂).trans (le_max_left _ _)) (Real.exp_pos _).le)

end ThreeBandLocalization

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieuLocalization
