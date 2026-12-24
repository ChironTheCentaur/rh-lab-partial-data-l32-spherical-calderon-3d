/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry

/-!
# Basic properties of the almost Mathieu Lyapunov exponent

For the Lyapunov exponent `L(E)` of the almost Mathieu transfer cocycle (potential
`2 λ cos(2π(θ + nα))`, Frobenius norm, `AlmostMathieuAubry.lyapunovExponent`) we prove:

* `lyapunovExponent_neg`: **evenness** `L(-E) = L(E)`, from the phase shift `θ ↦ θ + 1/2`, which
  flips the sign of the potential and conjugates the cocycle by `diag(1, -1)` up to sign;
* `lyapunovExponent_le_log`: the **a-priori upper bound**
  `L(E) ≤ log √((|E| + 2|λ|)² + 2)`;
* `lyapunovExponent_pos`: **positivity in the supercritical regime** `L(E) > 0` for `|λ| > 1`
  (from Herman's bound `lyapunovExponent_ge_max_log`).
-/

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry

open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
open scoped Matrix.Norms.Frobenius

section Norm

/-- The Frobenius norm of a real `2 × 2` matrix in coordinates. -/
theorem norm_fin_two_eq (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A‖ = Real.sqrt (A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  ring

/-- `diag(1, -1)`. -/
def signFlip : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

theorem signFlip_mul_self : signFlip * signFlip = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [signFlip, Matrix.mul_apply, Fin.sum_univ_two]

theorem norm_smul_signFlip_conj (s : ℝ) (hs : s ^ 2 = 1) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖s • (signFlip * A * signFlip)‖ = ‖A‖ := by
  rw [norm_fin_two_eq, norm_fin_two_eq]
  congr 1
  simp only [Matrix.smul_apply, smul_eq_mul, signFlip, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.isValue]
  linear_combination (A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2) * hs

end Norm

section Evenness

theorem almostMathieuPotential_add_half (α coupling θ : ℝ) (n : ℤ) :
    almostMathieuPotential α coupling (θ + 1 / 2) n = -almostMathieuPotential α coupling θ n := by
  simp only [almostMathieuPotential]
  rw [show 2 * Real.pi * (θ + 1 / 2 + (n : ℝ) * α) = 2 * Real.pi * (θ + (n : ℝ) * α) + Real.pi by
    ring, Real.cos_add_pi]
  ring

theorem almostMathieuTransferMatrix_neg_add_half (α coupling θ E : ℝ) (n : ℤ) :
    almostMathieuTransferMatrix α coupling (θ + 1 / 2) (-E) n =
      (-1 : ℝ) • (signFlip * almostMathieuTransferMatrix α coupling θ E n * signFlip) := by
  have h := almostMathieuPotential_add_half α coupling θ n
  simp only [almostMathieuTransferMatrix, h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [signFlip]
  ring

/-- **Cocycle symmetry.** `A^{(N)}_{-E}(θ + 1/2) = (-1)^N diag(1,-1) A^{(N)}_E(θ) diag(1,-1)`. -/
theorem almostMathieuCocycle_neg_add_half (α coupling θ E : ℝ) (N : ℕ) :
    almostMathieuCocycle α coupling (θ + 1 / 2) (-E) N =
      ((-1 : ℝ) ^ N) • (signFlip * almostMathieuCocycle α coupling θ E N * signFlip) := by
  induction N with
  | zero => simp [signFlip_mul_self]
  | succ N ih =>
    rw [almostMathieuCocycle_succ, almostMathieuCocycle_succ, ih,
      almostMathieuTransferMatrix_neg_add_half, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      pow_succ]
    congr 1
    · ring
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc signFlip signFlip, signFlip_mul_self, Matrix.one_mul]

theorem norm_almostMathieuCocycle_neg (α coupling θ E : ℝ) (N : ℕ) :
    ‖almostMathieuCocycle α coupling θ (-E) N‖ =
      ‖almostMathieuCocycle α coupling (θ + -(1 / 2)) E N‖ := by
  have h := almostMathieuCocycle_neg_add_half α coupling (θ + -(1 / 2)) E N
  rw [show θ + -(1 / 2) + 1 / 2 = θ by ring] at h
  rw [h, norm_smul_signFlip_conj]
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

theorem lyapunovSum_neg (α coupling E : ℝ) (N : ℕ) :
    lyapunovSum α coupling (-E) N = lyapunovSum α coupling E N := by
  rw [← integral_log_norm_almostMathieuCocycle_add α coupling E (-(1 / 2)) N, lyapunovSum]
  congr 1
  funext θ
  rw [norm_almostMathieuCocycle_neg]

/-- **Evenness of the Lyapunov exponent.** `L(-E) = L(E)`. -/
theorem lyapunovExponent_neg (α coupling E : ℝ) :
    lyapunovExponent α coupling (-E) = lyapunovExponent α coupling E := by
  simp only [lyapunovExponent, lyapunovSum_neg]

end Evenness

section Bounds

theorem norm_almostMathieuTransferMatrix_le (α coupling θ E : ℝ) (n : ℤ) :
    ‖almostMathieuTransferMatrix α coupling θ E n‖ ≤
      Real.sqrt ((|E| + 2 * |coupling|) ^ 2 + 2) := by
  rw [norm_fin_two_eq]
  apply Real.sqrt_le_sqrt
  have hV := abs_almostMathieuPotential_le α coupling θ n
  have h1 : |E - almostMathieuPotential α coupling θ n| ≤ |E| + 2 * |coupling| :=
    (abs_sub _ _).trans (by linarith)
  have h2 : (E - almostMathieuPotential α coupling θ n) ^ 2 ≤ (|E| + 2 * |coupling|) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  simp only [almostMathieuTransferMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
  nlinarith

/-- **A-priori upper bound.** `L(E) ≤ log √((|E| + 2|λ|)² + 2)`. -/
theorem lyapunovExponent_le_log (α coupling E : ℝ) :
    lyapunovExponent α coupling E ≤ Real.log (Real.sqrt ((|E| + 2 * |coupling|) ^ 2 + 2)) := by
  have h := lyapunovExponent_le_div α coupling E (N := 1) one_ne_zero
  rw [Nat.cast_one, div_one] at h
  refine h.trans ?_
  have hK : 0 < Real.sqrt ((|E| + 2 * |coupling|) ^ 2 + 2) := Real.sqrt_pos.mpr (by positivity)
  calc lyapunovSum α coupling E 1
      ≤ ∫ _ in (0 : ℝ)..1, Real.log (Real.sqrt ((|E| + 2 * |coupling|) ^ 2 + 2)) := by
        apply intervalIntegral.integral_mono_on zero_le_one
          (intervalIntegrable_log_norm_almostMathieuCocycle α coupling E 1 0 1)
          intervalIntegrable_const
        intro θ _
        apply Real.log_le_log (zero_lt_one.trans_le (one_le_norm_almostMathieuCocycle _ _ _ _ _))
        rw [almostMathieuCocycle_succ, almostMathieuCocycle_zero, Matrix.mul_one]
        exact norm_almostMathieuTransferMatrix_le α coupling θ E 0
    _ = Real.log (Real.sqrt ((|E| + 2 * |coupling|) ^ 2 + 2)) := by simp

/-- **Positivity in the supercritical regime.** For `|λ| > 1`, `L(E) ≥ log |λ| > 0`. -/
theorem lyapunovExponent_pos (α : ℝ) {coupling : ℝ} (hc : 1 < |coupling|) (E : ℝ) :
    0 < lyapunovExponent α coupling E :=
  lt_of_lt_of_le (Real.log_pos hc) ((le_max_right _ _).trans (lyapunovExponent_ge_max_log α _ E))

end Bounds

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
