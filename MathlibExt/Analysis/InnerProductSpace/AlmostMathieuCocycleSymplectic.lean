/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Semicontinuity.Defs

/-!
# Symplectic structure and upper semicontinuity of the almost Mathieu Lyapunov exponent

For the almost Mathieu transfer cocycle `A^{(N)}_E(θ)` of
`MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry` we prove:

* every real `2 × 2` matrix `M` with `det M = 1` preserves the standard symplectic form
  `J = [[0, -1], [1, 0]]`, that is `Mᵀ J M = J`; in particular so does the cocycle;
* the inverse of such an `M` is `M⁻¹ = -J Mᵀ J`, so `‖M⁻¹‖ = ‖M‖` for the Frobenius norm;
* the cocycle, its log-norm and the Lyapunov sums `∫₀¹ log ‖A^{(N)}_E(θ)‖ dθ` are jointly
  continuous in all real parameters;
* the Lyapunov exponent `L(α, λ, E)` is jointly upper semicontinuous in `(α, λ, E)`, hence
  upper semicontinuous in the energy `E`. This holds because `L` is the infimum of the continuous
  functions `(α, λ, E) ↦ (1/N) ∫₀¹ log ‖A^{(N)}_E(θ)‖ dθ`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry

open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
open Filter Matrix Topology
open scoped Matrix.Norms.Frobenius

section Symplectic

/-- The standard symplectic form `J = [[0, -1], [1, 0]]` on `ℝ²`. -/
def symplecticJ : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

theorem symplecticJ_sq : symplecticJ * symplecticJ = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symplecticJ, Matrix.mul_apply, Fin.sum_univ_two]

theorem symplecticJ_transpose : symplecticJᵀ = -symplecticJ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symplecticJ]

/-- A real `2 × 2` matrix of determinant `1` preserves the symplectic form: `Mᵀ J M = J`. -/
theorem transpose_mul_symplecticJ_mul_of_det_eq_one {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h : M.det = 1) : Mᵀ * symplecticJ * M = symplecticJ := by
  rw [Matrix.det_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symplecticJ, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linarith

/-- The almost Mathieu transfer cocycle takes values in `Sp(2, ℝ) = SL(2, ℝ)`. -/
theorem almostMathieuCocycle_symplectic (α coupling θ E : ℝ) (n : ℕ) :
    (almostMathieuCocycle α coupling θ E n)ᵀ * symplecticJ *
      almostMathieuCocycle α coupling θ E n = symplecticJ :=
  transpose_mul_symplecticJ_mul_of_det_eq_one (det_almostMathieuCocycle α coupling θ E n)

end Symplectic

section Inverse

/-- The inverse of a real `2 × 2` matrix of determinant `1` is `M⁻¹ = -J Mᵀ J`. -/
theorem inv_eq_of_det_eq_one {M : Matrix (Fin 2) (Fin 2) ℝ} (h : M.det = 1) :
    M⁻¹ = -symplecticJ * Mᵀ * symplecticJ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.det_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symplecticJ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;>
    linarith

/-- Inversion preserves the Frobenius norm on `SL(2, ℝ)`. -/
theorem norm_inv_eq_of_det_eq_one {M : Matrix (Fin 2) (Fin 2) ℝ} (h : M.det = 1) :
    ‖M⁻¹‖ = ‖M‖ := by
  rw [inv_eq_of_det_eq_one h, Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
  congr 1
  simp [symplecticJ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  ring

theorem norm_almostMathieuCocycle_inv (α coupling θ E : ℝ) (n : ℕ) :
    ‖(almostMathieuCocycle α coupling θ E n)⁻¹‖ = ‖almostMathieuCocycle α coupling θ E n‖ :=
  norm_inv_eq_of_det_eq_one (det_almostMathieuCocycle α coupling θ E n)

end Inverse

section JointContinuity

theorem continuous_almostMathieuTransferMatrix_joint (n : ℤ) :
    Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      almostMathieuTransferMatrix p.1 p.2.1 p.2.2.1 p.2.2.2 n := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;>
    simp only [almostMathieuTransferMatrix, almostMathieuPotential, Fin.zero_eta, Fin.isValue,
      Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, continuous_fun_neg_iff] <;> fun_prop

/-- The transfer cocycle is jointly continuous in `(α, λ, θ, E)`. -/
theorem continuous_almostMathieuCocycle_joint (n : ℕ) :
    Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      almostMathieuCocycle p.1 p.2.1 p.2.2.1 p.2.2.2 n := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [almostMathieuCocycle_succ]
    exact (continuous_almostMathieuTransferMatrix_joint n).mul ih

theorem continuous_log_norm_almostMathieuCocycle_joint (N : ℕ) :
    Continuous fun p : ℝ × ℝ × ℝ × ℝ =>
      Real.log ‖almostMathieuCocycle p.1 p.2.1 p.2.2.1 p.2.2.2 N‖ :=
  ((continuous_almostMathieuCocycle_joint N).norm).log fun _ =>
    (zero_lt_one.trans_le (one_le_norm_almostMathieuCocycle _ _ _ _ N)).ne'

/-- The Lyapunov sum `∫₀¹ log ‖A^{(N)}_E(θ)‖ dθ` is jointly continuous in `(α, λ, E)`. -/
theorem continuous_lyapunovSum_joint (N : ℕ) :
    Continuous fun p : ℝ × ℝ × ℝ => lyapunovSum p.1 p.2.1 p.2.2 N := by
  have hg : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => (q.1.1, q.1.2.1, q.2, q.1.2.2) := by
    fun_prop
  have hf := (continuous_log_norm_almostMathieuCocycle_joint N).comp hg
  unfold lyapunovSum
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume)
    (f := fun (p : ℝ × ℝ × ℝ) (θ : ℝ) => Real.log ‖almostMathieuCocycle p.1 p.2.1 θ p.2.2 N‖)
    hf 0 1

end JointContinuity

section UpperSemicontinuity

/-- **Joint upper semicontinuity of the Lyapunov exponent** in `(α, λ, E)`: `L` is the infimum
of the continuous functions `(α, λ, E) ↦ (1/N) ∫₀¹ log ‖A^{(N)}_E(θ)‖ dθ`, `N ≥ 1`. -/
theorem upperSemicontinuous_lyapunovExponent_joint :
    UpperSemicontinuous fun p : ℝ × ℝ × ℝ => lyapunovExponent p.1 p.2.1 p.2.2 := by
  intro p r hr
  obtain ⟨N, hN0, hN⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_lyapunovSum_div p.1 p.2.1 p.2.2).eventually (eventually_lt_nhds hr))).exists
  have hcont : Continuous fun q : ℝ × ℝ × ℝ => lyapunovSum q.1 q.2.1 q.2.2 N / N :=
    (continuous_lyapunovSum_joint N).div_const _
  filter_upwards [hcont.continuousAt.eventually (eventually_lt_nhds hN)] with q hq
  exact (lyapunovExponent_le_div q.1 q.2.1 q.2.2 hN0.ne').trans_lt hq

/-- The Lyapunov exponent is upper semicontinuous in the energy. -/
theorem upperSemicontinuous_lyapunovExponent (α coupling : ℝ) :
    UpperSemicontinuous fun E : ℝ => lyapunovExponent α coupling E := by
  have hg : Continuous fun E : ℝ => (α, coupling, E) := by fun_prop
  have h := upperSemicontinuous_lyapunovExponent_joint.comp hg
  exact h

end UpperSemicontinuity

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
