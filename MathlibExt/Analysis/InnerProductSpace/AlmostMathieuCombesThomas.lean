/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combes–Thomas estimate for the almost Mathieu operator

For `z` in the resolvent set of `H = H_{α, λ, θ}` with resolvent `R = (z - H)⁻¹`, the matrix
elements of `R` decay exponentially off the diagonal:

`‖⟪e_m, R e_k⟫‖ ≤ 2 ‖R‖ exp(-η |m - k|)` whenever `2 (exp η - 1) ‖R‖ ≤ 1 / 2`.

The proof conjugates `H` by the bounded multiplication operator
`W_N = exp(η min(N, |n - k|))`. The conjugate differs from `H` by at most `2 (exp η - 1)` in
operator norm, so a Neumann argument bounds `‖W_N R W_N⁻¹‖ ≤ 2 ‖R‖`. Choosing `N = |m - k|`
gives the decay.

## Main results

* `unitSiteVec` : the standard basis vector `e_m` of `ℓ²(ℤ, ℂ)`.
* `expWeightCLM`, `expWeightInvCLM` : the cut-off exponential weight and its inverse.
* `norm_expWeightCLM_conj_almostMathieuCLM_le` : `‖W H W⁻¹ - H‖ ≤ 2 (exp η - 1)`.
* `isUnit_sub_of_norm_mul_le`, `norm_inv_sub_le_of_norm_mul_le` : Neumann stability.
* `combesThomas_resolvent_apply_norm_le`, `combesThomas_resolvent_inner_norm_le` : the
  Combes–Thomas bound.
* `combesThomas_resolvent_outer_apply_norm_le` : the bound for `‖z‖ > 2 + 2 |λ|`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

open scoped _root_.InnerProductSpace

open MathlibExt.Analysis.InnerProductSpace.BilateralShiftOperator

/-- The standard basis vector `e_m` of `ℓ²(ℤ, ℂ)`. -/
noncomputable def unitSiteVec (m : ℤ) : EllTwo := lp.single 2 m (1 : ℂ)

theorem unitSiteVec_apply (m n : ℤ) : unitSiteVec m n = if n = m then 1 else 0 := by
  rw [unitSiteVec, lp.single_apply, Pi.single_apply]

theorem norm_unitSiteVec (m : ℤ) : ‖unitSiteVec m‖ = 1 := by
  rw [unitSiteVec, lp.norm_single (by norm_num), norm_one]

theorem inner_unitSiteVec_eq (m : ℤ) (v : EllTwo) : ⟪unitSiteVec m, v⟫_ℂ = v m := by
  simp [unitSiteVec, lp.inner_single_left, RCLike.inner_apply]

section ExpWeight

/-- The exponential weight `exp(η min(N, |n - k|))`, cut off at distance `N` from `k`. -/
noncomputable def expCutoffWeight (η : ℝ) (k : ℤ) (N : ℕ) (n : ℤ) : ℝ :=
  Real.exp (η * min (N : ℝ) |((n - k : ℤ) : ℝ)|)

variable {η : ℝ}

theorem expCutoffWeight_pos (k : ℤ) (N : ℕ) (n : ℤ) : 0 < expCutoffWeight η k N n :=
  Real.exp_pos _

theorem one_le_expCutoffWeight (hη : 0 ≤ η) (k : ℤ) (N : ℕ) (n : ℤ) :
    1 ≤ expCutoffWeight η k N n :=
  Real.one_le_exp (mul_nonneg hη (le_min (Nat.cast_nonneg N) (abs_nonneg _)))

theorem expCutoffWeight_le (hη : 0 ≤ η) (k : ℤ) (N : ℕ) (n : ℤ) :
    expCutoffWeight η k N n ≤ Real.exp (η * N) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_left _ _) hη)

theorem expCutoffWeight_self (k : ℤ) (N : ℕ) : expCutoffWeight η k N k = 1 := by
  rw [expCutoffWeight, sub_self, Int.cast_zero, abs_zero, min_eq_right (Nat.cast_nonneg N),
    mul_zero, Real.exp_zero]

/-- `|exp d - 1| ≤ exp η - 1` whenever `|d| ≤ η`. -/
theorem abs_exp_sub_one_le {d : ℝ} (hd : |d| ≤ η) : |Real.exp d - 1| ≤ Real.exp η - 1 := by
  have h1 := Real.add_one_le_exp d
  have h2 := Real.add_one_le_exp η
  have h3 : Real.exp d ≤ Real.exp η := Real.exp_le_exp.mpr ((le_abs_self d).trans hd)
  rw [abs_le]
  constructor <;> linarith [neg_abs_le d]

/-- Neighbouring weights have ratio within `exp η - 1` of `1`. -/
theorem abs_expCutoffWeight_div_sub_one_le (hη : 0 ≤ η) (k : ℤ) (N : ℕ) {n n' : ℤ}
    (h : |n - n'| ≤ 1) :
    |expCutoffWeight η k N n / expCutoffWeight η k N n' - 1| ≤ Real.exp η - 1 := by
  rw [expCutoffWeight, expCutoffWeight, ← Real.exp_sub, ← mul_sub]
  apply abs_exp_sub_one_le
  have hcast : ((n - k : ℤ) : ℝ) - ((n' - k : ℤ) : ℝ) = ((n - n' : ℤ) : ℝ) := by push_cast; ring
  have h1 : abs (min (N : ℝ) |((n - k : ℤ) : ℝ)| - min (N : ℝ) |((n' - k : ℤ) : ℝ)|) ≤ 1 := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [hcast, ← Int.cast_abs]
    exact_mod_cast h
  rw [abs_mul, abs_of_nonneg hη]
  exact (mul_le_mul_of_nonneg_left h1 hη).trans (mul_one η).le

variable (η)

/-- The cut-off exponential weight `W = exp(η min(N, |n - k|))` as an operator. -/
noncomputable def expWeightCLM (hη : 0 ≤ η) (k : ℤ) (N : ℕ) : EllTwo →L[ℂ] EllTwo :=
  diagMulCLM (expCutoffWeight η k N) (Real.exp (η * N)) (Real.exp_pos _).le fun n => by
    rw [abs_of_pos (expCutoffWeight_pos k N n)]
    exact expCutoffWeight_le hη k N n

/-- The inverse weight `W⁻¹ = exp(-η min(N, |n - k|))` as an operator. -/
noncomputable def expWeightInvCLM (hη : 0 ≤ η) (k : ℤ) (N : ℕ) : EllTwo →L[ℂ] EllTwo :=
  diagMulCLM (fun n => (expCutoffWeight η k N n)⁻¹) 1 zero_le_one fun n => by
    rw [abs_inv, abs_of_pos (expCutoffWeight_pos k N n)]
    exact inv_le_one_of_one_le₀ (one_le_expCutoffWeight hη k N n)

variable (hη : 0 ≤ η) (k : ℤ) (N : ℕ)

@[simp] theorem expWeightCLM_apply (u : EllTwo) (n : ℤ) :
    expWeightCLM η hη k N u n = (expCutoffWeight η k N n : ℂ) * u n := rfl

@[simp] theorem expWeightInvCLM_apply (u : EllTwo) (n : ℤ) :
    expWeightInvCLM η hη k N u n = ((expCutoffWeight η k N n)⁻¹ : ℝ) * u n := rfl

theorem expWeightCLM_mul_expWeightInvCLM :
    expWeightCLM η hη k N * expWeightInvCLM η hη k N = 1 := by
  ext u n
  change expWeightCLM η hη k N (expWeightInvCLM η hη k N u) n = u n
  rw [expWeightCLM_apply, expWeightInvCLM_apply, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (expCutoffWeight_pos k N n).ne', Complex.ofReal_one, one_mul]

theorem expWeightInvCLM_mul_expWeightCLM :
    expWeightInvCLM η hη k N * expWeightCLM η hη k N = 1 := by
  ext u n
  change expWeightInvCLM η hη k N (expWeightCLM η hη k N u) n = u n
  rw [expWeightInvCLM_apply, expWeightCLM_apply, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (expCutoffWeight_pos k N n).ne', Complex.ofReal_one, one_mul]

theorem expWeightInvCLM_unitSiteVec :
    expWeightInvCLM η hη k N (unitSiteVec k) = unitSiteVec k := by
  ext n
  rw [expWeightInvCLM_apply, unitSiteVec_apply]
  split_ifs with h
  · rw [h, expCutoffWeight_self, inv_one, Complex.ofReal_one, one_mul]
  · rw [mul_zero]

end ExpWeight

section Conjugation

variable (η : ℝ) (hη : 0 ≤ η) (k : ℤ) (N : ℕ)

/-- Diagonal operator `n ↦ W(n) / W(n + j) - 1`, of norm at most `exp η - 1` for `|j| ≤ 1`. -/
private noncomputable def weightRatioCLM (j : ℤ) (hj : |j| ≤ 1) : EllTwo →L[ℂ] EllTwo :=
  diagMulCLM (fun n => expCutoffWeight η k N n / expCutoffWeight η k N (n + j) - 1)
    (Real.exp η - 1) (sub_nonneg.mpr (Real.one_le_exp hη)) fun n =>
      abs_expCutoffWeight_div_sub_one_le hη k N (by rw [abs_le] at hj ⊢; constructor <;> omega)

private theorem expWeight_conj_sub_eq (α coupling θ : ℝ) :
    expWeightCLM η hη k N * almostMathieuCLM α coupling θ * expWeightInvCLM η hη k N -
        almostMathieuCLM α coupling θ =
      weightRatioCLM η hη k N 1 (by norm_num) * bilateralBackwardCLM +
        weightRatioCLM η hη k N (-1) (by norm_num) * bilateralShiftCLM := by
  ext u n
  have h0 := Complex.ofReal_ne_zero.mpr (expCutoffWeight_pos (η := η) k N n).ne'
  have h1 := Complex.ofReal_ne_zero.mpr (expCutoffWeight_pos (η := η) k N (n + 1)).ne'
  have h2 := Complex.ofReal_ne_zero.mpr (expCutoffWeight_pos (η := η) k N (n - 1)).ne'
  simp only [sub_apply, add_apply, lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, almostMathieuCLM_apply,
    expWeightCLM_apply, expWeightInvCLM_apply, weightRatioCLM, diagMulCLM_apply,
    bilateralBackwardCLM_apply, bilateralBackwardFun_apply, bilateralShiftCLM_apply,
    bilateralShiftFun_apply, ← sub_eq_add_neg]
  push_cast
  field_simp
  ring

end Conjugation

/-- **Combes–Thomas conjugation estimate.** `‖W H W⁻¹ - H‖ ≤ 2 (exp η - 1)`. -/
theorem norm_expWeightCLM_conj_almostMathieuCLM_le (α coupling θ η : ℝ) (hη : 0 ≤ η) (k : ℤ)
    (N : ℕ) :
    ‖expWeightCLM η hη k N * almostMathieuCLM α coupling θ * expWeightInvCLM η hη k N -
        almostMathieuCLM α coupling θ‖ ≤ 2 * (Real.exp η - 1) := by
  rw [expWeight_conj_sub_eq]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_
  rw [norm_bilateralBackwardCLM, norm_bilateralShiftCLM, mul_one, mul_one, two_mul]
  exact add_le_add (norm_diagMulCLM_le _ _ _ _) (norm_diagMulCLM_le _ _ _ _)

section Neumann

variable {A D : EllTwo →L[ℂ] EllTwo}

private theorem isUnit_sub_of_norm_mul_lt (hA : IsUnit A)
    (hD : ‖D‖ * ‖(↑hA.unit⁻¹ : EllTwo →L[ℂ] EllTwo)‖ < 1) : IsUnit (A - D) := by
  have ht : ‖(↑hA.unit⁻¹ : EllTwo →L[ℂ] EllTwo) * D‖ < 1 :=
    (norm_mul_le _ _).trans_lt (by rw [mul_comm]; exact hD)
  have h := hA.mul (Units.oneSub _ ht).isUnit
  rwa [Units.val_oneSub, mul_sub, mul_one, ← mul_assoc, hA.mul_val_inv, one_mul] at h

/-- If `U (A - D) = 1` and `A B = 1`, then `‖U‖ (1 - ‖D‖ ‖B‖) ≤ ‖B‖`. -/
private theorem norm_mul_one_sub_le_of_mul_eq_one {U B : EllTwo →L[ℂ] EllTwo}
    (hU : U * (A - D) = 1) (hB : A * B = 1) : ‖U‖ * (1 - ‖D‖ * ‖B‖) ≤ ‖B‖ := by
  have hUB : U = B + U * D * B := by
    calc U = U * (A * B) := by rw [hB, mul_one]
      _ = (U * (A - D) + U * D) * B := by simp only [mul_sub, sub_add_cancel, mul_assoc]
      _ = B + U * D * B := by rw [hU, add_mul, one_mul]
  have h : ‖U‖ ≤ ‖B‖ + ‖U‖ * ‖D‖ * ‖B‖ := by
    calc ‖U‖ = ‖B + U * D * B‖ := congrArg _ hUB
      _ ≤ ‖B‖ + ‖U * D * B‖ := norm_add_le _ _
      _ ≤ ‖B‖ + ‖U‖ * ‖D‖ * ‖B‖ := by
        gcongr
        exact (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
  linarith

/-- **Neumann stability.** If `‖D‖ ‖A⁻¹‖ ≤ 1 / 2`, then `A - D` is invertible. -/
theorem isUnit_sub_of_norm_mul_le (hA : IsUnit A)
    (hD : ‖D‖ * ‖(↑hA.unit⁻¹ : EllTwo →L[ℂ] EllTwo)‖ ≤ 1 / 2) : IsUnit (A - D) :=
  isUnit_sub_of_norm_mul_lt hA (hD.trans_lt (by norm_num))

/-- **Neumann stability.** If `‖D‖ ‖A⁻¹‖ ≤ 1 / 2`, then `‖(A - D)⁻¹‖ ≤ 2 ‖A⁻¹‖`. -/
theorem norm_inv_sub_le_of_norm_mul_le (hA : IsUnit A) (hAD : IsUnit (A - D))
    (hD : ‖D‖ * ‖(↑hA.unit⁻¹ : EllTwo →L[ℂ] EllTwo)‖ ≤ 1 / 2) :
    ‖(↑hAD.unit⁻¹ : EllTwo →L[ℂ] EllTwo)‖ ≤ 2 * ‖(↑hA.unit⁻¹ : EllTwo →L[ℂ] EllTwo)‖ := by
  have h := norm_mul_one_sub_le_of_mul_eq_one hAD.val_inv_mul hA.mul_val_inv
  nlinarith [mul_le_mul_of_nonneg_left hD (norm_nonneg (↑hAD.unit⁻¹ : EllTwo →L[ℂ] EllTwo))]

/-- If `W W' = W' W = 1` and `‖A - W A W'‖ ‖A⁻¹‖ ≤ 1 / 2`, then `‖W A⁻¹ W'‖ ≤ 2 ‖A⁻¹‖`. -/
private theorem norm_conj_inv_le {W W' : EllTwo →L[ℂ] EllTwo} (hA : IsUnit A)
    (hWW' : W * W' = 1) (hW'W : W' * W = 1)
    (hD : ‖A - W * A * W'‖ * ‖(↑hA.unit⁻¹ : EllTwo →L[ℂ] EllTwo)‖ ≤ 1 / 2) :
    ‖W * (↑hA.unit⁻¹ : EllTwo →L[ℂ] EllTwo) * W'‖ ≤ 2 * ‖(↑hA.unit⁻¹ : EllTwo →L[ℂ] EllTwo)‖ := by
  have hAD := isUnit_sub_of_norm_mul_le hA hD
  have hinv : (↑hAD.unit⁻¹ : EllTwo →L[ℂ] EllTwo) = W * ↑hA.unit⁻¹ * W' := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [hAD.unit_spec, sub_sub_cancel]
    simp only [mul_assoc]
    rw [← mul_assoc W' W, hW'W, one_mul, ← mul_assoc A, hA.mul_val_inv, one_mul, hWW']
  rw [← hinv]
  exact norm_inv_sub_le_of_norm_mul_le hA hAD hD

private theorem isUnit_smul_one {z : ℂ} (hz : z ≠ 0) :
    IsUnit (z • (1 : EllTwo →L[ℂ] EllTwo)) :=
  ⟨⟨z • 1, z⁻¹ • 1, by rw [smul_mul_smul_comm, mul_inv_cancel₀ hz, one_smul, mul_one],
    by rw [smul_mul_smul_comm, inv_mul_cancel₀ hz, one_smul, mul_one]⟩, rfl⟩

private theorem norm_inv_smul_one_le {z : ℂ} (hz : z ≠ 0)
    (hA : IsUnit (z • (1 : EllTwo →L[ℂ] EllTwo))) :
    ‖(↑hA.unit⁻¹ : EllTwo →L[ℂ] EllTwo)‖ ≤ ‖z‖⁻¹ := by
  have h : (↑hA.unit⁻¹ : EllTwo →L[ℂ] EllTwo) = z⁻¹ • 1 := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [hA.unit_spec, smul_mul_smul_comm, mul_inv_cancel₀ hz, one_smul, mul_one]
  rw [h, ← norm_inv]
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg _)).trans
    (mul_one _).le

end Neumann

section CombesThomas

/-- **Combes–Thomas estimate.** If `2 (exp η - 1) ‖R‖ ≤ 1 / 2` for the resolvent
`R = (z - H)⁻¹`, then `‖(R e_k)(m)‖ ≤ 2 ‖R‖ exp(-η |m - k|)`. -/
theorem combesThomas_resolvent_apply_norm_le {α coupling θ : ℝ} {z : ℂ}
    (hz : IsUnit (z • (1 : EllTwo →L[ℂ] EllTwo) - almostMathieuCLM α coupling θ)) {η : ℝ}
    (hη : 0 ≤ η) (hsmall : 2 * (Real.exp η - 1) * ‖(↑hz.unit⁻¹ : EllTwo →L[ℂ] EllTwo)‖ ≤ 1 / 2)
    (m k : ℤ) :
    ‖(↑hz.unit⁻¹ : EllTwo →L[ℂ] EllTwo) (unitSiteVec k) m‖ ≤
      2 * ‖(↑hz.unit⁻¹ : EllTwo →L[ℂ] EllTwo)‖ * Real.exp (-η * |((m - k : ℤ) : ℝ)|) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℝ) = |((m - k : ℤ) : ℝ)| :=
    ⟨(m - k).natAbs, by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]⟩
  have hconj : z • 1 - almostMathieuCLM α coupling θ - expWeightCLM η hη k N *
        (z • 1 - almostMathieuCLM α coupling θ) * expWeightInvCLM η hη k N =
      expWeightCLM η hη k N * almostMathieuCLM α coupling θ * expWeightInvCLM η hη k N -
        almostMathieuCLM α coupling θ := by
    rw [mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc,
      expWeightCLM_mul_expWeightInvCLM, sub_sub_sub_cancel_left]
  have hD := (mul_le_mul_of_nonneg_right
    (norm_expWeightCLM_conj_almostMathieuCLM_le α coupling θ η hη k N)
    (norm_nonneg (↑hz.unit⁻¹ : EllTwo →L[ℂ] EllTwo))).trans hsmall
  rw [← hconj] at hD
  have h := norm_conj_inv_le hz (expWeightCLM_mul_expWeightInvCLM η hη k N)
    (expWeightInvCLM_mul_expWeightCLM η hη k N) hD
  have hvec := (ContinuousLinearMap.le_opNorm _ (unitSiteVec k)).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [norm_unitSiteVec, mul_one] at hvec
  change ‖expWeightCLM η hη k N
    ((↑hz.unit⁻¹ : EllTwo →L[ℂ] EllTwo) (expWeightInvCLM η hη k N (unitSiteVec k)))‖ ≤ _ at hvec
  rw [expWeightInvCLM_unitSiteVec] at hvec
  have hcoord := (lp.norm_apply_le_norm (by norm_num) _ m).trans hvec
  rw [expWeightCLM_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (expCutoffWeight_pos k N m).le, expCutoffWeight, hN, min_self] at hcoord
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact (mul_comm _ _).trans_le hcoord

/-- **Combes–Thomas estimate** for the matrix elements `⟪e_m, R e_k⟫`. -/
theorem combesThomas_resolvent_inner_norm_le {α coupling θ : ℝ} {z : ℂ}
    (hz : IsUnit (z • (1 : EllTwo →L[ℂ] EllTwo) - almostMathieuCLM α coupling θ)) {η : ℝ}
    (hη : 0 ≤ η) (hsmall : 2 * (Real.exp η - 1) * ‖(↑hz.unit⁻¹ : EllTwo →L[ℂ] EllTwo)‖ ≤ 1 / 2)
    (m k : ℤ) :
    ‖⟪unitSiteVec m, (↑hz.unit⁻¹ : EllTwo →L[ℂ] EllTwo) (unitSiteVec k)⟫_ℂ‖ ≤
      2 * ‖(↑hz.unit⁻¹ : EllTwo →L[ℂ] EllTwo)‖ * Real.exp (-η * |((m - k : ℤ) : ℝ)|) := by
  rw [inner_unitSiteVec_eq]
  exact combesThomas_resolvent_apply_norm_le hz hη hsmall m k

/-- Outside the disc `‖z‖ ≤ 2 + 2 |λ|`, `z - H_{α, λ, θ}` is invertible. -/
theorem isUnit_smul_one_sub_almostMathieuCLM (α coupling θ : ℝ) {z : ℂ}
    (hz : 2 + 2 * |coupling| < ‖z‖) :
    IsUnit (z • (1 : EllTwo →L[ℂ] EllTwo) - almostMathieuCLM α coupling θ) := by
  have hzpos : 0 < ‖z‖ := (by positivity : (0 : ℝ) ≤ 2 + 2 * |coupling|).trans_lt hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzpos
  have hA := isUnit_smul_one hz0
  refine isUnit_sub_of_norm_mul_lt hA ?_
  calc _ ≤ (2 + 2 * |coupling|) * ‖z‖⁻¹ :=
        mul_le_mul (norm_almostMathieuCLM_le α coupling θ) (norm_inv_smul_one_le hz0 hA)
          (norm_nonneg _) (by positivity)
    _ < ‖z‖ * ‖z‖⁻¹ := mul_lt_mul_of_pos_right hz (inv_pos.mpr hzpos)
    _ = 1 := mul_inv_cancel₀ hzpos.ne'

/-- **Combes–Thomas estimate far from the spectrum.** If `‖z‖ > 2 + 2 |λ|` and
`2 (exp η - 1) ≤ (‖z‖ - (2 + 2 |λ|)) / 2`, then
`‖(R e_k)(m)‖ ≤ 2 / (‖z‖ - (2 + 2 |λ|)) exp(-η |m - k|)`. -/
theorem combesThomas_resolvent_outer_apply_norm_le {α coupling θ : ℝ} {z : ℂ}
    (hz : 2 + 2 * |coupling| < ‖z‖) {η : ℝ} (hη : 0 ≤ η)
    (hsmall : 2 * (Real.exp η - 1) ≤ (‖z‖ - (2 + 2 * |coupling|)) / 2) (m k : ℤ) :
    ‖(↑(isUnit_smul_one_sub_almostMathieuCLM α coupling θ hz).unit⁻¹ : EllTwo →L[ℂ] EllTwo)
        (unitSiteVec k) m‖ ≤
      2 / (‖z‖ - (2 + 2 * |coupling|)) * Real.exp (-η * |((m - k : ℤ) : ℝ)|) := by
  have hzpos : 0 < ‖z‖ := (by positivity : (0 : ℝ) ≤ 2 + 2 * |coupling|).trans_lt hz
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzpos
  have hA := isUnit_smul_one hz0
  have hU := norm_mul_one_sub_le_of_mul_eq_one
    (isUnit_smul_one_sub_almostMathieuCLM α coupling θ hz).val_inv_mul hA.mul_val_inv
  have h2 : ‖(↑hA.unit⁻¹ : EllTwo →L[ℂ] EllTwo)‖ * ‖z‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (norm_inv_smul_one_le hz0 hA) hzpos.le).trans
      (inv_mul_cancel₀ hzpos.ne').le
  have hH := norm_almostMathieuCLM_le α coupling θ
  have hu := norm_nonneg
    (↑(isUnit_smul_one_sub_almostMathieuCLM α coupling θ hz).unit⁻¹ : EllTwo →L[ℂ] EllTwo)
  have hδ : 0 < ‖z‖ - (2 + 2 * |coupling|) := sub_pos.mpr hz
  have huδ : ‖(↑(isUnit_smul_one_sub_almostMathieuCLM α coupling θ hz).unit⁻¹ :
      EllTwo →L[ℂ] EllTwo)‖ * (‖z‖ - (2 + 2 * |coupling|)) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hH hu, mul_le_mul_of_nonneg_right hU hzpos.le,
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hu (norm_nonneg (almostMathieuCLM α coupling θ)))]
  refine (combesThomas_resolvent_apply_norm_le _ hη
    (by nlinarith [mul_le_mul_of_nonneg_right hsmall hu]) m k).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [le_div_iff₀ hδ]
  linarith

end CombesThomas

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
