/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuCocycleTrace

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit `SL(2, ℝ)` Singular Value Decomposition and Unrestricted Avalanche Principle

This module constructs an explicit singular value decomposition for real `2 × 2` matrices of
determinant `1` (`sl2SVD`) and proves an **unrestricted Frobenius-norm Avalanche Principle**
(`avalanche_principle_sl2`) for arbitrary finite products of `SL(2, ℝ)` matrices:

If `A₀, ..., A_{n-1} ∈ SL(2, ℝ)` (`n ≥ 2`) and `μ ≥ 64` satisfy
* `μ ≤ ‖A_j‖` for every `j`, and
* `(√μ)⁻¹ ‖A_{j+1}‖ ‖A_j‖ ≤ ‖A_{j+1} A_j‖` for every `j < n - 1`,

then
`|log ‖A_{n-1} ⋯ A_0‖ + ∑_{j=1}^{n-2} log ‖A_j‖ - ∑_{j=0}^{n-2} log ‖A_{j+1} A_j‖| ≤ 40 n / μ`.

Unlike the classical Goldstein–Schlag statement, our area-preserving geometric-series control of the
contracting singular direction holds with **no upper bound `n < μ`** on the chain length, which
eliminates the `3^s` dyadic induction (Lemma 5) in Bourgain–Jitomirskaya (2002).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAvalanche

open Matrix
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
open scoped Matrix.Norms.Frobenius

/-! ## Section 1: Euclidean Geometry on `ℝ²` and Explicit `SL(2, ℝ)` SVD -/

section SL2SVD

/-- Euclidean inner product on `Fin 2 → ℝ`. -/
def dot2 (x y : Fin 2 → ℝ) : ℝ := x 0 * y 0 + x 1 * y 1

/-- Squared Euclidean norm on `Fin 2 → ℝ`. -/
def normSq2 (x : Fin 2 → ℝ) : ℝ := x 0 ^ 2 + x 1 ^ 2

/-- Euclidean norm on `Fin 2 → ℝ`. -/
noncomputable def norm2 (x : Fin 2 → ℝ) : ℝ := Real.sqrt (normSq2 x)

/-- Quarter-turn orthogonal vector `(-x₁, x₀)`. -/
def perp2 (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![-x 1, x 0]

/-- `2 × 2` determinant of two column vectors `(x, y)`. -/
def det2 (x y : Fin 2 → ℝ) : ℝ := x 0 * y 1 - x 1 * y 0

theorem normSq2_nonneg (x : Fin 2 → ℝ) : 0 ≤ normSq2 x := by
  unfold normSq2; positivity

theorem norm2_nonneg (x : Fin 2 → ℝ) : 0 ≤ norm2 x := Real.sqrt_nonneg _

theorem norm2_sq (x : Fin 2 → ℝ) : norm2 x ^ 2 = normSq2 x :=
  Real.sq_sqrt (normSq2_nonneg x)

theorem dot2_self (x : Fin 2 → ℝ) : dot2 x x = normSq2 x := by
  unfold dot2 normSq2; ring

theorem dot2_comm (x y : Fin 2 → ℝ) : dot2 x y = dot2 y x := by
  unfold dot2; ring

theorem dot2_add_left (x y z : Fin 2 → ℝ) : dot2 (x + y) z = dot2 x z + dot2 y z := by
  unfold dot2; simp only [Pi.add_apply]; ring

theorem dot2_add_right (x y z : Fin 2 → ℝ) : dot2 x (y + z) = dot2 x y + dot2 x z := by
  unfold dot2; simp only [Pi.add_apply]; ring

theorem dot2_smul_left (c : ℝ) (x y : Fin 2 → ℝ) : dot2 (c • x) y = c * dot2 x y := by
  unfold dot2; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem dot2_smul_right (c : ℝ) (x y : Fin 2 → ℝ) : dot2 x (c • y) = c * dot2 x y := by
  unfold dot2; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem normSq2_smul (c : ℝ) (x : Fin 2 → ℝ) : normSq2 (c • x) = c ^ 2 * normSq2 x := by
  unfold normSq2; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem norm2_smul (c : ℝ) (x : Fin 2 → ℝ) : norm2 (c • x) = |c| * norm2 x := by
  unfold norm2
  rw [normSq2_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem dot2_perp2_right (x : Fin 2 → ℝ) : dot2 x (perp2 x) = 0 := by
  unfold dot2 perp2; simp; ring

theorem dot2_perp2_left (x : Fin 2 → ℝ) : dot2 (perp2 x) x = 0 := by
  rw [dot2_comm, dot2_perp2_right]

theorem normSq2_perp2 (x : Fin 2 → ℝ) : normSq2 (perp2 x) = normSq2 x := by
  unfold normSq2 perp2; simp; ring

theorem det2_self_perp2 (x : Fin 2 → ℝ) : det2 x (perp2 x) = normSq2 x := by
  unfold det2 perp2 normSq2; simp; ring

theorem abs_dot2_le (x y : Fin 2 → ℝ) : |dot2 x y| ≤ norm2 x * norm2 y := by
  have hsq : dot2 x y ^ 2 ≤ normSq2 x * normSq2 y := by
    unfold dot2 normSq2
    nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0)]
  rw [← norm2_sq x, ← norm2_sq y, ← mul_pow] at hsq
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg (norm2_nonneg x) (norm2_nonneg y))] at this

private theorem onb2_rows {v v' : Fin 2 → ℝ} (hv : normSq2 v = 1) (hv' : normSq2 v' = 1)
    (horth : dot2 v v' = 0) :
    v 0 ^ 2 + v' 0 ^ 2 = 1 ∧ v 1 ^ 2 + v' 1 ^ 2 = 1 ∧ v 0 * v 1 + v' 0 * v' 1 = 0 := by
  unfold normSq2 at hv hv'
  unfold dot2 at horth
  have hdet_sq : (v 0 * v' 1 - v 1 * v' 0) ^ 2 = 1 := by nlinarith
  have h1 : v 0 ^ 2 + v' 0 ^ 2 = 1 := by nlinarith [sq_nonneg (v 0 * v 1 + v' 0 * v' 1)]
  have h2 : v 1 ^ 2 + v' 1 ^ 2 = 1 := by nlinarith [sq_nonneg (v 0 * v 1 + v' 0 * v' 1)]
  have h3 : v 0 * v 1 + v' 0 * v' 1 = 0 := by nlinarith [sq_nonneg (v 0 * v 1 + v' 0 * v' 1)]
  exact ⟨h1, h2, h3⟩

/-- Expansion of any vector in an orthonormal basis `(v, v')` of `ℝ²`. -/
theorem expand_onb2 {v v' : Fin 2 → ℝ} (hv : normSq2 v = 1) (hv' : normSq2 v' = 1)
    (horth : dot2 v v' = 0) (x : Fin 2 → ℝ) :
    x = dot2 x v • v + dot2 x v' • v' := by
  obtain ⟨h1, h2, h3⟩ := onb2_rows hv hv' horth
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, dot2]
  · linear_combination -x 0 * h1 - x 1 * h3
  · linear_combination -x 0 * h3 - x 1 * h2

theorem parseval_onb2 {v v' : Fin 2 → ℝ} (hv : normSq2 v = 1) (hv' : normSq2 v' = 1)
    (horth : dot2 v v' = 0) (x : Fin 2 → ℝ) :
    normSq2 x = dot2 x v ^ 2 + dot2 x v' ^ 2 := by
  conv_lhs => rw [expand_onb2 hv hv' horth x]
  rw [← dot2_self, dot2_add_left, dot2_add_right, dot2_add_right,
    dot2_smul_left, dot2_smul_right, dot2_smul_left, dot2_smul_right,
    dot2_smul_left, dot2_smul_right, dot2_smul_left, dot2_smul_right,
    dot2_self, dot2_self, hv, hv', dot2_comm v' v, horth]
  ring

theorem frobenius_norm_sq_eq_onb2 (A : Matrix (Fin 2) (Fin 2) ℝ) {v v' : Fin 2 → ℝ}
    (hv : normSq2 v = 1) (hv' : normSq2 v' = 1) (horth : dot2 v v' = 0) :
    ‖A‖ ^ 2 = normSq2 (A *ᵥ v) + normSq2 (A *ᵥ v') := by
  obtain ⟨h1, h2, h3⟩ := onb2_rows hv hv' horth
  rw [frobenius_norm_sq_fin_two]
  unfold normSq2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination -(A 0 0 ^ 2 + A 1 0 ^ 2) * h1 - (A 0 1 ^ 2 + A 1 1 ^ 2) * h2 -
    2 * (A 0 0 * A 0 1 + A 1 0 * A 1 1) * h3

theorem det2_mulVec (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : Fin 2 → ℝ) :
    det2 (A *ᵥ x) (A *ᵥ y) = A.det * det2 x y := by
  unfold det2
  rw [Matrix.det_fin_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Singular value decomposition data for a `2 × 2` real matrix of determinant `1`. -/
structure SL2SVD (A : Matrix (Fin 2) (Fin 2) ℝ) where
  σ : ℝ
  hσ : 1 ≤ σ
  v : Fin 2 → ℝ
  v' : Fin 2 → ℝ
  u : Fin 2 → ℝ
  u' : Fin 2 → ℝ
  hv : normSq2 v = 1
  hv' : normSq2 v' = 1
  hv_orth : dot2 v v' = 0
  hu : normSq2 u = 1
  hu' : normSq2 u' = 1
  hu_orth : dot2 u u' = 0
  map_v : A *ᵥ v = σ • u
  map_v' : A *ᵥ v' = σ⁻¹ • u'

theorem SL2SVD.mulVec_eq {A : Matrix (Fin 2) (Fin 2) ℝ} (S : SL2SVD A) (x : Fin 2 → ℝ) :
    A *ᵥ x = (S.σ * dot2 x S.v) • S.u + (S.σ⁻¹ * dot2 x S.v') • S.u' := by
  conv_lhs => rw [expand_onb2 S.hv S.hv' S.hv_orth x]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, S.map_v, S.map_v',
    smul_smul, smul_smul]
  ring_nf

theorem SL2SVD.normSq2_mulVec {A : Matrix (Fin 2) (Fin 2) ℝ} (S : SL2SVD A) (x : Fin 2 → ℝ) :
    normSq2 (A *ᵥ x) = S.σ ^ 2 * dot2 x S.v ^ 2 + S.σ⁻¹ ^ 2 * dot2 x S.v' ^ 2 := by
  rw [S.mulVec_eq, ← dot2_self, dot2_add_left, dot2_add_right, dot2_add_right,
    dot2_smul_left, dot2_smul_right, dot2_smul_left, dot2_smul_right,
    dot2_smul_left, dot2_smul_right, dot2_smul_left, dot2_smul_right,
    dot2_self, dot2_self, S.hu, S.hu', dot2_comm S.u' S.u, S.hu_orth]
  ring

theorem SL2SVD.norm2_mulVec_le {A : Matrix (Fin 2) (Fin 2) ℝ} (S : SL2SVD A) (x : Fin 2 → ℝ) :
    norm2 (A *ᵥ x) ≤ S.σ * norm2 x := by
  have hσ0 : 0 < S.σ := zero_lt_one.trans_le S.hσ
  refine le_of_sq_le_sq ?_ (mul_nonneg hσ0.le (norm2_nonneg x))
  rw [norm2_sq, mul_pow, norm2_sq, S.normSq2_mulVec, parseval_onb2 S.hv S.hv' S.hv_orth x]
  have hinv : S.σ⁻¹ ^ 2 ≤ S.σ ^ 2 := by
    have h1 : S.σ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ S.hσ
    have h2 : S.σ⁻¹ ≤ S.σ := h1.trans S.hσ
    nlinarith [inv_nonneg.mpr hσ0.le]
  nlinarith [sq_nonneg (dot2 x S.v')]

theorem SL2SVD.frobenius_sq {A : Matrix (Fin 2) (Fin 2) ℝ} (S : SL2SVD A) :
    ‖A‖ ^ 2 = S.σ ^ 2 + S.σ⁻¹ ^ 2 := by
  rw [frobenius_norm_sq_eq_onb2 A S.hv S.hv' S.hv_orth, S.map_v, S.map_v',
    normSq2_smul, normSq2_smul, S.hu, S.hu']
  ring

/-- Explicit construction of the singular value decomposition of any `A ∈ SL(2, ℝ)`. -/
noncomputable def sl2SVD {A : Matrix (Fin 2) (Fin 2) ℝ} (hdet : A.det = 1) : SL2SVD A := by
  let p : ℝ := A 0 0 ^ 2 + A 1 0 ^ 2
  let q : ℝ := A 0 1 ^ 2 + A 1 1 ^ 2
  let r : ℝ := A 0 0 * A 0 1 + A 1 0 * A 1 1
  have hpq_det : p * q - r ^ 2 = 1 := by
    rw [Matrix.det_fin_two] at hdet
    dsimp only [p, q, r]
    linear_combination (A 0 0 * A 1 1 - A 0 1 * A 1 0 + 1) * hdet
  have hp_pos : 0 < p := by
    have hnn : 0 ≤ p := by dsimp only [p]; positivity
    rcases hnn.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul, zero_sub] at hpq_det
      nlinarith [sq_nonneg r]
  have hq_pos : 0 < q := by
    have hnn : 0 ≤ q := by dsimp only [q]; positivity
    rcases hnn.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero, zero_sub] at hpq_det
      nlinarith [sq_nonneg r]
  let disc : ℝ := Real.sqrt ((p - q) ^ 2 + 4 * r ^ 2)
  have hdisc_nn : 0 ≤ disc := Real.sqrt_nonneg _
  have hdisc_sq : disc ^ 2 = (p - q) ^ 2 + 4 * r ^ 2 := Real.sq_sqrt (by positivity)
  let lam : ℝ := (p + q + disc) / 2
  have hlam_eq : lam ^ 2 - (p + q) * lam + 1 = 0 := by
    dsimp only [lam]
    linear_combination (1 / 4 : ℝ) * hdisc_sq - hpq_det
  have hlam_ge_one : 1 ≤ lam := by
    have hsum : 2 ≤ p + q := by nlinarith [sq_nonneg (p - q), sq_nonneg r]
    dsimp only [lam]; linarith
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam_ge_one
  let σ : ℝ := Real.sqrt lam
  have hσ_ge_one : 1 ≤ σ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hlam_ge_one
  have hσ_sq : σ ^ 2 = lam := Real.sq_sqrt hlam_pos.le
  have hσ_pos : 0 < σ := zero_lt_one.trans_le hσ_ge_one
  have hMT : ∀ x : Fin 2 → ℝ,
      normSq2 (A *ᵥ x) = p * x 0 ^ 2 + 2 * r * x 0 * x 1 + q * x 1 ^ 2 := fun x => by
    unfold normSq2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, p, q, r]
    ring
  have hMT_dot : ∀ x y : Fin 2 → ℝ,
      dot2 (A *ᵥ x) (A *ᵥ y) =
        (p * x 0 + r * x 1) * y 0 + (r * x 0 + q * x 1) * y 1 := fun x y => by
    unfold dot2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, p, q, r]
    ring
  have hv_ex : ∃ v : Fin 2 → ℝ, normSq2 v = 1 ∧
      p * v 0 + r * v 1 = lam * v 0 ∧ r * v 0 + q * v 1 = lam * v 1 := by
    by_cases hdisc0 : disc = 0
    · have hpq : p = q := by nlinarith
      have hr0 : r = 0 := by nlinarith
      have hp1 : p = 1 := by nlinarith
      have hlam1 : lam = 1 := by dsimp only [lam]; linarith
      refine ⟨![1, 0], by unfold normSq2; norm_num, ?_, ?_⟩ <;> simp [hp1, hr0, hlam1]
    · have hdisc_pos : 0 < disc := hdisc_nn.lt_of_ne' hdisc0
      by_cases hpq : q ≤ p
      · let w : Fin 2 → ℝ := ![lam - q, r]
        have hlam_sub : lam - q = (p - q + disc) / 2 := by dsimp only [lam]; ring
        have hnw_eq : normSq2 w = disc * (lam - q) := by
          unfold normSq2 w
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          dsimp only [lam]
          linear_combination -(1 / 4 : ℝ) * hdisc_sq
        have hnw_pos : 0 < normSq2 w := by
          rw [hnw_eq]; exact mul_pos hdisc_pos (by linarith)
        let nrm : ℝ := norm2 w
        have hnrm_pos : 0 < nrm := Real.sqrt_pos.mpr hnw_pos
        refine ⟨nrm⁻¹ • w, ?_, ?_, ?_⟩
        · rw [normSq2_smul, inv_pow, ← norm2_sq w]
          exact inv_mul_cancel₀ (pow_ne_zero 2 hnrm_pos.ne')
        · simp only [Pi.smul_apply, smul_eq_mul, w, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          have : p * (lam - q) + r * r = lam * (lam - q) := by
            linear_combination -hlam_eq - hpq_det
          linear_combination nrm⁻¹ * this
        · simp only [Pi.smul_apply, smul_eq_mul, w, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          ring
      · push Not at hpq
        let w : Fin 2 → ℝ := ![r, lam - p]
        have hlam_sub : lam - p = (q - p + disc) / 2 := by dsimp only [lam]; ring
        have hnw_eq : normSq2 w = disc * (lam - p) := by
          unfold normSq2 w
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          dsimp only [lam]
          linear_combination -(1 / 4 : ℝ) * hdisc_sq
        have hnw_pos : 0 < normSq2 w := by
          rw [hnw_eq]; exact mul_pos hdisc_pos (by linarith)
        let nrm : ℝ := norm2 w
        have hnrm_pos : 0 < nrm := Real.sqrt_pos.mpr hnw_pos
        refine ⟨nrm⁻¹ • w, ?_, ?_, ?_⟩
        · rw [normSq2_smul, inv_pow, ← norm2_sq w]
          exact inv_mul_cancel₀ (pow_ne_zero 2 hnrm_pos.ne')
        · simp only [Pi.smul_apply, smul_eq_mul, w, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          ring
        · simp only [Pi.smul_apply, smul_eq_mul, w, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          have : r * r + q * (lam - p) = lam * (lam - p) := by
            linear_combination -hlam_eq - hpq_det
          linear_combination nrm⁻¹ * this
  let v : Fin 2 → ℝ := Classical.choose hv_ex
  have hv_spec := Classical.choose_spec hv_ex
  have hv_norm : normSq2 v = 1 := hv_spec.1
  have hv_e0 : p * v 0 + r * v 1 = lam * v 0 := hv_spec.2.1
  have hv_e1 : r * v 0 + q * v 1 = lam * v 1 := hv_spec.2.2
  let v' : Fin 2 → ℝ := perp2 v
  have hv'_norm : normSq2 v' = 1 := (normSq2_perp2 v).trans hv_norm
  have hv_orth : dot2 v v' = 0 := dot2_perp2_right v
  have hAv_norm : normSq2 (A *ᵥ v) = σ ^ 2 := by
    rw [hMT, hσ_sq]
    unfold normSq2 at hv_norm
    linear_combination v 0 * hv_e0 + v 1 * hv_e1 + lam * hv_norm
  have hAv'_norm : normSq2 (A *ᵥ v') = σ⁻¹ ^ 2 := by
    have htr : normSq2 (A *ᵥ v) + normSq2 (A *ᵥ v') = p + q := by
      rw [← frobenius_norm_sq_eq_onb2 A hv_norm hv'_norm hv_orth, frobenius_norm_sq_fin_two]
      dsimp only [p, q]; ring
    rw [hAv_norm, hσ_sq] at htr
    have hlam_inv : lam + lam⁻¹ = p + q := by
      have : lam * (lam + lam⁻¹) = lam * (p + q) := by
        rw [mul_add, mul_inv_cancel₀ hlam_pos.ne']
        linear_combination hlam_eq
      exact mul_left_cancel₀ hlam_pos.ne' this
    rw [inv_pow, hσ_sq]
    linarith
  have hAv_orth : dot2 (A *ᵥ v) (A *ᵥ v') = 0 := by
    rw [hMT_dot, hv_e0, hv_e1]
    simp only [v', perp2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  let u : Fin 2 → ℝ := σ⁻¹ • (A *ᵥ v)
  let u' : Fin 2 → ℝ := σ • (A *ᵥ v')
  refine
    { σ := σ
      hσ := hσ_ge_one
      v := v
      v' := v'
      u := u
      u' := u'
      hv := hv_norm
      hv' := hv'_norm
      hv_orth := hv_orth
      hu := by
        dsimp only [u]
        rw [normSq2_smul, hAv_norm, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hσ_pos.ne')]
      hu' := by
        dsimp only [u']
        rw [normSq2_smul, hAv'_norm, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hσ_pos.ne')]
      hu_orth := by
        dsimp only [u, u']
        rw [dot2_smul_left, dot2_smul_right, hAv_orth, mul_zero, mul_zero]
      map_v := by
        dsimp only [u]
        rw [smul_smul, mul_inv_cancel₀ hσ_pos.ne', one_smul]
      map_v' := by
        dsimp only [u']
        rw [smul_smul, inv_mul_cancel₀ hσ_pos.ne', one_smul] }

/-- Exact Frobenius norm identity for the product of two `SL(2, ℝ)` matrices in terms of their
singular values and singular-vector overlap `c = |⟨u_A, v_B⟩|`. -/
theorem frobenius_sq_mul_eq_svd {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (SA : SL2SVD A) (SB : SL2SVD B) :
    ‖B * A‖ ^ 2 =
      SB.σ ^ 2 * SA.σ ^ 2 * dot2 SA.u SB.v ^ 2 +
      (SB.σ ^ 2 * SA.σ⁻¹ ^ 2 + SB.σ⁻¹ ^ 2 * SA.σ ^ 2) * (1 - dot2 SA.u SB.v ^ 2) +
      SB.σ⁻¹ ^ 2 * SA.σ⁻¹ ^ 2 * dot2 SA.u SB.v ^ 2 := by
  have h1 : dot2 SA.u SB.v ^ 2 + dot2 SA.u SB.v' ^ 2 = 1 := by
    rw [← parseval_onb2 SB.hv SB.hv' SB.hv_orth SA.u, SA.hu]
  have h2 : dot2 SA.u' SB.v ^ 2 + dot2 SA.u' SB.v' ^ 2 = 1 := by
    rw [← parseval_onb2 SB.hv SB.hv' SB.hv_orth SA.u', SA.hu']
  have h3 : dot2 SA.u SB.v ^ 2 + dot2 SA.u' SB.v ^ 2 = 1 := by
    rw [dot2_comm SA.u SB.v, dot2_comm SA.u' SB.v,
      ← parseval_onb2 SA.hu SA.hu' SA.hu_orth SB.v, SB.hv]
  have h4 : dot2 SA.u SB.v' ^ 2 + dot2 SA.u' SB.v' ^ 2 = 1 := by
    rw [dot2_comm SA.u SB.v', dot2_comm SA.u' SB.v',
      ← parseval_onb2 SA.hu SA.hu' SA.hu_orth SB.v', SB.hv']
  rw [frobenius_norm_sq_eq_onb2 (B * A) SA.hv SA.hv' SA.hv_orth,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, SA.map_v, SA.map_v',
    Matrix.mulVec_smul, Matrix.mulVec_smul, normSq2_smul, normSq2_smul,
    SB.normSq2_mulVec, SB.normSq2_mulVec]
  have hs1 : dot2 SA.u SB.v' ^ 2 = 1 - dot2 SA.u SB.v ^ 2 := by linarith
  have hs2 : dot2 SA.u' SB.v ^ 2 = 1 - dot2 SA.u SB.v ^ 2 := by linarith
  have hs3 : dot2 SA.u' SB.v' ^ 2 = dot2 SA.u SB.v ^ 2 := by linarith
  rw [hs1, hs2, hs3]
  ring

end SL2SVD

/-! ## Section 2: Modular Helpers and Unrestricted `SL(2, ℝ)` Avalanche Principle -/

section Avalanche

/-- Left-ordered matrix product `A (n - 1) * ⋯ * A 0`. -/
def finMatProd : ∀ {n : ℕ}, (Fin n → Matrix (Fin 2) (Fin 2) ℝ) → Matrix (Fin 2) (Fin 2) ℝ
  | 0, _ => 1
  | _ + 1, A => A (Fin.last _) * finMatProd (fun j => A j.castSucc)

theorem det_finMatProd {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : ∀ j, (A j).det = 1) : (finMatProd A).det = 1 := by
  induction n with
  | zero => simp [finMatProd]
  | succ n ih =>
    simp only [finMatProd, Matrix.det_mul, hdet, one_mul]
    exact ih _ (fun j => hdet j.castSucc)

private theorem finMatProd_congr {m n : ℕ} (h : m = n)
    (f : Fin m → Matrix (Fin 2) (Fin 2) ℝ) (g : Fin n → Matrix (Fin 2) (Fin 2) ℝ)
    (hfg : ∀ i : Fin m, f i = g ⟨i.1, h ▸ i.2⟩) :
    finMatProd f = finMatProd g := by
  subst h
  congr 1
  funext i
  exact hfg i

private theorem abs_log_one_add_le_two_mul {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |Real.log (1 + t)| ≤ 2 * |t| := by
  have h1t : 1 / 2 ≤ 1 + t := by linarith [(abs_le.mp ht).1]
  have h1t_pos : 0 < 1 + t := by linarith
  rw [abs_le]
  constructor
  · have hinv : Real.log (1 + t)⁻¹ ≤ (1 + t)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1t_pos)
    rw [Real.log_inv] at hinv
    have hfrac : (1 + t)⁻¹ - 1 = (-t) / (1 + t) := by field_simp [h1t_pos.ne']; ring
    rw [hfrac] at hinv
    have hle : (-t) / (1 + t) ≤ 2 * |t| := by
      rw [div_le_iff₀ h1t_pos]
      have hnt : -t ≤ |t| := neg_le_abs t
      nlinarith [abs_nonneg t]
    linarith
  · have hle : Real.log (1 + t) ≤ t := by linarith [Real.log_le_sub_one_of_pos h1t_pos]
    have ht_abs : t ≤ |t| := le_abs_self t
    linarith [abs_nonneg t]

/-- Comparison between the Frobenius norm `‖A‖` and largest singular value `σ` of `A ∈ SL(2, ℝ)`. -/
private theorem svd_sigma_bounds {A : Matrix (Fin 2) (Fin 2) ℝ} (S : SL2SVD A) {μ : ℝ}
    (hμ : 64 ≤ μ) (hnorm : μ ≤ ‖A‖) :
    (7 / 8 : ℝ) * μ ≤ S.σ ∧ S.σ ≤ ‖A‖ ∧ |Real.log ‖A‖ - Real.log S.σ| ≤ 1 / μ := by
  have hμ_pos : 0 < μ := by linarith
  have hσp : 0 < S.σ := zero_lt_one.trans_le S.hσ
  have hnp : 0 < ‖A‖ := hμ_pos.trans_le hnorm
  have hfr := S.frobenius_sq
  have hσ_lb : (7 / 8 : ℝ) * μ ≤ S.σ := by
    have h2 : μ ^ 2 ≤ ‖A‖ ^ 2 := pow_le_pow_left₀ hμ_pos.le hnorm 2
    have hinv : S.σ⁻¹ ^ 2 ≤ 1 := by
      have : S.σ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ S.hσ
      nlinarith only [this, inv_nonneg.mpr hσp.le]
    exact le_of_sq_le_sq (by nlinarith only [h2, hfr, hinv, hμ]) hσp.le
  have hσ_le : S.σ ≤ ‖A‖ :=
    le_of_sq_le_sq (by nlinarith only [hfr, sq_nonneg S.σ⁻¹]) (norm_nonneg _)
  have hlog : |Real.log ‖A‖ - Real.log S.σ| ≤ 1 / μ := by
    have hσ4 : (7 / 8 : ℝ) ^ 4 * μ ^ 4 ≤ S.σ ^ 4 := by
      have hsq : ((7 / 8 : ℝ) * μ) ^ 2 ≤ S.σ ^ 2 := by nlinarith only [hσ_lb, hμ_pos]
      nlinarith only [hsq, hμ_pos]
    have hnn : 0 ≤ Real.log ‖A‖ - Real.log S.σ := sub_nonneg.mpr (Real.log_le_log hσp hσ_le)
    have hsub : Real.log (‖A‖ ^ 2 / S.σ ^ 2) ≤ ‖A‖ ^ 2 / S.σ ^ 2 - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (pow_pos hnp 2) (pow_pos hσp 2))
    have h2 : Real.log (‖A‖ ^ 2 / S.σ ^ 2) = 2 * (Real.log ‖A‖ - Real.log S.σ) := by
      rw [Real.log_div (pow_ne_zero 2 hnp.ne') (pow_ne_zero 2 hσp.ne'), Real.log_pow, Real.log_pow]
      push_cast; ring
    have hd : ‖A‖ ^ 2 / S.σ ^ 2 - 1 = (S.σ ^ 4)⁻¹ := by
      rw [hfr]; field_simp [hσp.ne']; ring
    have hinv_le : (S.σ ^ 4)⁻¹ / 2 ≤ 1 / μ := by
      rw [div_le_div_iff₀ (by norm_num) hμ_pos, inv_mul_eq_div, div_le_iff₀ (pow_pos hσp 4)]
      have hμ3 : (64 : ℝ) ^ 3 ≤ μ ^ 3 := pow_le_pow_left₀ (by norm_num) hμ 3
      have hμ4 : μ ^ 4 = μ * μ ^ 3 := by ring
      nlinarith only [hσ4, hμ3, hμ4, hμ_pos]
    rw [abs_of_nonneg hnn]
    linarith only [hsub, h2, hd, hinv_le]
  exact ⟨hσ_lb, hσ_le, hlog⟩

/-- Two-matrix overlap and log-product approximation for `A, B ∈ SL(2, ℝ)`. -/
private theorem avalanche_pair_bounds {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (SA : SL2SVD A) (SB : SL2SVD B) {μ : ℝ} (hμ : 64 ≤ μ)
    (hdetA : A.det = 1) (hdetB : B.det = 1)
    (hnA : μ ≤ ‖A‖) (hnB : μ ≤ ‖B‖)
    (hpair : (Real.sqrt μ)⁻¹ * ‖B‖ * ‖A‖ ≤ ‖B * A‖) :
    let c := |dot2 SA.u SB.v|
    (Real.sqrt (2 * μ))⁻¹ ≤ c ∧ c ≤ 1 ∧
      |Real.log ‖B * A‖ - Real.log SB.σ - Real.log SA.σ - Real.log c| ≤ 1 / μ := by
  intro c
  have hμ_pos : 0 < μ := by linarith
  have hσAp : 0 < SA.σ := zero_lt_one.trans_le SA.hσ
  have hσBp : 0 < SB.σ := zero_lt_one.trans_le SB.hσ
  obtain ⟨hσA_lb, hσA_le, -⟩ := svd_sigma_bounds SA hμ hnA
  obtain ⟨hσB_lb, hσB_le, -⟩ := svd_sigma_bounds SB hμ hnB
  have hc_le1 : c ≤ 1 := by
    dsimp only [c]
    have h := abs_dot2_le SA.u SB.v
    have hu1 : norm2 SA.u = 1 := by unfold norm2; rw [SA.hu, Real.sqrt_one]
    have hv1 : norm2 SB.v = 1 := by unfold norm2; rw [SB.hv, Real.sqrt_one]
    rw [hu1, hv1, mul_one] at h
    exact h
  have hcsq_le : c ^ 2 ≤ 1 := by nlinarith only [hc_le1, abs_nonneg (dot2 SA.u SB.v)]
  have hσA_4 : (7 / 8 : ℝ) ^ 4 * μ ^ 4 ≤ SA.σ ^ 4 := by
    have hsq : ((7 / 8 : ℝ) * μ) ^ 2 ≤ SA.σ ^ 2 := by nlinarith only [hσA_lb, hμ_pos]
    nlinarith only [hsq, hμ_pos]
  have hσB_4 : (7 / 8 : ℝ) ^ 4 * μ ^ 4 ≤ SB.σ ^ 4 := by
    have hsq : ((7 / 8 : ℝ) * μ) ^ 2 ≤ SB.σ ^ 2 := by nlinarith only [hσB_lb, hμ_pos]
    nlinarith only [hsq, hμ_pos]
  have hfr := frobenius_sq_mul_eq_svd SA SB
  have hdot_sq : dot2 SA.u SB.v ^ 2 = c ^ 2 := (sq_abs _).symm
  have hdiv_ub : ‖B * A‖ ^ 2 / (SB.σ ^ 2 * SA.σ ^ 2) ≤ c ^ 2 + 6 / μ ^ 4 := by
    rw [hfr, hdot_sq]
    have hrew : (SB.σ ^ 2 * SA.σ ^ 2 * c ^ 2 +
        (SB.σ ^ 2 * SA.σ⁻¹ ^ 2 + SB.σ⁻¹ ^ 2 * SA.σ ^ 2) * (1 - c ^ 2) +
        SB.σ⁻¹ ^ 2 * SA.σ⁻¹ ^ 2 * c ^ 2) / (SB.σ ^ 2 * SA.σ ^ 2) =
        c ^ 2 + ((SA.σ ^ 4)⁻¹ + (SB.σ ^ 4)⁻¹) * (1 - c ^ 2) +
          (SB.σ ^ 4 * SA.σ ^ 4)⁻¹ * c ^ 2 := by
      field_simp [hσAp.ne', hσBp.ne']
    rw [hrew]
    have hiA : (SA.σ ^ 4)⁻¹ ≤ 2 / μ ^ 4 := by
      rw [inv_le_iff_one_le_mul₀ (pow_pos hσAp 4), div_mul_eq_mul_div,
        le_div_iff₀ (pow_pos hμ_pos 4)]
      nlinarith only [hσA_4, pow_pos hμ_pos 4]
    have hiB : (SB.σ ^ 4)⁻¹ ≤ 2 / μ ^ 4 := by
      rw [inv_le_iff_one_le_mul₀ (pow_pos hσBp 4), div_mul_eq_mul_div,
        le_div_iff₀ (pow_pos hμ_pos 4)]
      nlinarith only [hσB_4, pow_pos hμ_pos 4]
    have hiAB : (SB.σ ^ 4 * SA.σ ^ 4)⁻¹ ≤ 2 / μ ^ 4 := by
      have hprod : SA.σ ^ 4 ≤ SB.σ ^ 4 * SA.σ ^ 4 := by
        have h1 : (1 : ℝ) ≤ SB.σ ^ 4 := one_le_pow₀ SB.hσ
        nlinarith only [h1, pow_pos hσAp 4]
      exact (inv_anti₀ (pow_pos hσAp 4) hprod).trans hiA
    have h1mc : 0 ≤ 1 - c ^ 2 := by linarith only [hcsq_le]
    have h1mc1 : 1 - c ^ 2 ≤ 1 := by linarith only [sq_nonneg c]
    have hsumAB : (SA.σ ^ 4)⁻¹ + (SB.σ ^ 4)⁻¹ ≤ 4 / μ ^ 4 := by
      have h4 : 2 / μ ^ 4 + 2 / μ ^ 4 = 4 / μ ^ 4 := by ring
      linarith only [hiA, hiB, h4]
    have hterm1 : ((SA.σ ^ 4)⁻¹ + (SB.σ ^ 4)⁻¹) * (1 - c ^ 2) ≤ (4 / μ ^ 4) * 1 :=
      mul_le_mul hsumAB h1mc1 h1mc (by positivity)
    have hterm2 : (SB.σ ^ 4 * SA.σ ^ 4)⁻¹ * c ^ 2 ≤ (2 / μ ^ 4) * 1 :=
      mul_le_mul hiAB hcsq_le (sq_nonneg c) (by positivity)
    have h6 : 4 / μ ^ 4 * 1 + 2 / μ ^ 4 * 1 = 6 / μ ^ 4 := by ring
    linarith only [hterm1, hterm2, h6]
  have hmul_lb : (Real.sqrt μ)⁻¹ * SB.σ * SA.σ ≤ ‖B * A‖ := by
    have h1 : (Real.sqrt μ)⁻¹ * SB.σ * SA.σ ≤ (Real.sqrt μ)⁻¹ * ‖B‖ * ‖A‖ := by gcongr
    exact h1.trans hpair
  have hsq_lb : μ⁻¹ * SB.σ ^ 2 * SA.σ ^ 2 ≤ ‖B * A‖ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hmul_lb 2
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hμ_pos.le] at this
    exact this
  have hdiv_lb : μ⁻¹ ≤ ‖B * A‖ ^ 2 / (SB.σ ^ 2 * SA.σ ^ 2) := by
    rw [le_div_iff₀ (mul_pos (pow_pos hσBp 2) (pow_pos hσAp 2))]
    linarith only [hsq_lb]
  have hc_ge : (Real.sqrt (2 * μ))⁻¹ ≤ c := by
    have hκ_sq : ((Real.sqrt (2 * μ))⁻¹) ^ 2 = (2 * μ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (by linarith only [hμ_pos])]
    have h6 : 6 / μ ^ 4 ≤ (2 * μ)⁻¹ := by
      rw [inv_eq_one_div, div_le_div_iff₀ (pow_pos hμ_pos 4) (by linarith only [hμ_pos])]
      have hμ3 : (64 : ℝ) ^ 3 ≤ μ ^ 3 := pow_le_pow_left₀ (by norm_num) hμ 3
      have hμ4 : μ ^ 4 = μ * μ ^ 3 := by ring
      nlinarith only [hμ3, hμ4, hμ_pos]
    have hhalf : (2 * μ)⁻¹ + (2 * μ)⁻¹ = μ⁻¹ := by field_simp [hμ_pos.ne']; ring
    exact le_of_sq_le_sq (by linarith only [hκ_sq, h6, hhalf, hdiv_lb, hdiv_ub]) (abs_nonneg _)
  have hcp : 0 < c :=
    lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr (by linarith only [hμ_pos]))) hc_ge
  have hnp : 0 < ‖B * A‖ :=
    zero_lt_one.trans_le (one_le_norm_of_det_eq_one (by rw [Matrix.det_mul, hdetB, hdetA, one_mul]))
  set R : ℝ := ‖B * A‖ ^ 2 / (SB.σ ^ 2 * SA.σ ^ 2 * c ^ 2)
  have hR_ge : 1 ≤ R := by
    dsimp only [R]
    rw [one_le_div (by positivity), hfr, hdot_sq]
    have h1mc : 0 ≤ 1 - c ^ 2 := by linarith only [hcsq_le]
    have hmid : 0 ≤ (SB.σ ^ 2 * SA.σ⁻¹ ^ 2 + SB.σ⁻¹ ^ 2 * SA.σ ^ 2) * (1 - c ^ 2) :=
      mul_nonneg (by positivity) h1mc
    have hend : 0 ≤ SB.σ⁻¹ ^ 2 * SA.σ⁻¹ ^ 2 * c ^ 2 := by positivity
    linarith only [hmid, hend]
  have hR_le : R ≤ 1 + 12 / μ ^ 3 := by
    have hReq : R = (‖B * A‖ ^ 2 / (SB.σ ^ 2 * SA.σ ^ 2)) / c ^ 2 := by
      dsimp only [R]; field_simp [hσAp.ne', hσBp.ne', hcp.ne']
    rw [hReq, div_le_iff₀ (pow_pos hcp 2)]
    have hcsq_ge : (2 * μ)⁻¹ ≤ c ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hc_ge 2
      rwa [inv_pow, Real.sq_sqrt (by linarith only [hμ_pos])] at this
    have h6 : 6 / μ ^ 4 ≤ (12 / μ ^ 3) * c ^ 2 := by
      calc 6 / μ ^ 4 = (12 / μ ^ 3) * (2 * μ)⁻¹ := by field_simp [hμ_pos.ne']; ring
        _ ≤ (12 / μ ^ 3) * c ^ 2 := by gcongr
    linarith only [hdiv_ub, h6]
  have hlogR :
      Real.log R = 2 * (Real.log ‖B * A‖ - Real.log SB.σ - Real.log SA.σ - Real.log c) := by
    dsimp only [R]
    rw [Real.log_div (pow_ne_zero 2 hnp.ne') (by positivity),
      Real.log_mul (by positivity) (pow_ne_zero 2 hcp.ne'),
      Real.log_mul (pow_ne_zero 2 hσBp.ne') (pow_ne_zero 2 hσAp.ne'),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg hR_ge
  have hlog_ub : Real.log R ≤ 12 / μ ^ 3 :=
    (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hR_ge)).trans (by linarith only [hR_le])
  have h12 : 6 / μ ^ 3 ≤ 1 / μ := by
    rw [div_le_div_iff₀ (pow_pos hμ_pos 3) hμ_pos]
    have hμ2 : (64 : ℝ) ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ (by norm_num) hμ 2
    have hμ3 : μ ^ 3 = μ * μ ^ 2 := by ring
    nlinarith only [hμ2, hμ3, hμ_pos]
  have h12_eq : 12 / μ ^ 3 = 2 * (6 / μ ^ 3) := by ring
  exact ⟨hc_ge, hc_le1, by
    rw [abs_of_nonneg (by linarith only [hlog_nn, hlogR])]
    linarith only [hlog_ub, hlogR, h12, h12_eq]⟩

/-- Single inductive step along the chain: propagates cone alignment, exponential norm growth,
and step log-norm approximation for `w ↦ B *ᵥ w`. -/
private theorem avalanche_angle_step {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (SA : SL2SVD A) (SB : SL2SVD B) {μ : ℝ} (hμ : 64 ≤ μ)
    (hσB_lb : (7 / 8 : ℝ) * μ ≤ SB.σ)
    {w : Fin 2 → ℝ} (hw_norm : normSq2 w = 1)
    (hw_perp : |dot2 w SA.u'| ≤ 4 / ((Real.sqrt (2 * μ))⁻¹ * μ ^ 2))
    (hc_ge : (Real.sqrt (2 * μ))⁻¹ ≤ |dot2 SA.u SB.v|)
    (hc_le1 : |dot2 SA.u SB.v| ≤ 1) :
    let κ := (Real.sqrt (2 * μ))⁻¹
    let δ := 4 / (κ * μ ^ 2)
    let c := |dot2 SA.u SB.v|
    SB.σ * (κ / 2) ≤ norm2 (B *ᵥ w) ∧
    2 ≤ norm2 (B *ᵥ w) ∧
    |dot2 (B *ᵥ w) SB.u'| ≤ δ * norm2 (B *ᵥ w) ∧
    |Real.log (norm2 (B *ᵥ w)) - Real.log SB.σ - Real.log c| ≤ 34 / μ := by
  intro κ δ c
  have hμ_pos : 0 < μ := by linarith only [hμ]
  have hκ_pos : 0 < κ := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith only [hμ_pos]))
  have hκ_sq : κ ^ 2 = (2 * μ)⁻¹ := by
    dsimp only [κ]; rw [inv_pow, Real.sq_sqrt (by linarith only [hμ_pos])]
  have hδ_pos : 0 < δ := by positivity
  have h2δ_div_κ : 2 * δ / κ = 16 / μ := by
    dsimp only [δ]
    have h1 : 2 * (4 / (κ * μ ^ 2)) / κ = 8 / (κ ^ 2 * μ ^ 2) := by
      field_simp [hκ_pos.ne', hμ_pos.ne']; ring
    rw [h1, hκ_sq]; field_simp [hμ_pos.ne']; ring
  have hδ_le_half : δ ≤ 1 / 2 := by
    have h1 : δ = 4 * Real.sqrt (2 * μ) / μ ^ 2 := by
      dsimp only [δ, κ]; field_simp [hμ_pos.ne']
    rw [h1, div_le_iff₀ (pow_pos hμ_pos 2)]
    have hsq : Real.sqrt (2 * μ) ≤ μ := calc
      Real.sqrt (2 * μ) ≤ Real.sqrt (μ ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hμ])
      _ = μ := Real.sqrt_sq hμ_pos.le
    nlinarith only [hsq, hμ]
  have hcp : 0 < c := hκ_pos.trans_le hc_ge
  have hσBp : 0 < SB.σ := zero_lt_one.trans_le SB.hσ
  let αw : ℝ := dot2 w SA.u
  let βw : ℝ := dot2 w SA.u'
  have hαβ : αw ^ 2 + βw ^ 2 = 1 := by
    dsimp only [αw, βw]; rw [← parseval_onb2 SA.hu SA.hu' SA.hu_orth w, hw_norm]
  have hα_abs_ge : 1 - δ ^ 2 ≤ |αw| := by
    have hβ2 : βw ^ 2 ≤ δ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw_perp 2
    have hα2 : 1 - δ ^ 2 ≤ αw ^ 2 := by linarith only [hαβ, hβ2]
    have hδ2 : δ ^ 2 ≤ 1 / 4 := by nlinarith only [hδ_pos, hδ_le_half]
    have hsq : (1 - δ ^ 2) ^ 2 ≤ |αw| ^ 2 := by
      rw [sq_abs]; nlinarith only [hα2, hδ2, sq_nonneg δ]
    exact le_of_sq_le_sq hsq (abs_nonneg αw)
  have hα_abs_le : |αw| ≤ 1 := by
    have hsq : |αw| ^ 2 ≤ 1 := by rw [sq_abs]; linarith only [hαβ, sq_nonneg βw]
    nlinarith only [hsq, abs_nonneg αw]
  have hdot_wv : dot2 w SB.v = αw * dot2 SA.u SB.v + βw * dot2 SA.u' SB.v := by
    conv_lhs => rw [expand_onb2 SA.hu SA.hu' SA.hu_orth w]
    rw [dot2_add_left, dot2_smul_left, dot2_smul_left]
  have hu'_v_le : |dot2 SA.u' SB.v| ≤ 1 := by
    have h := abs_dot2_le SA.u' SB.v
    have h1 : norm2 SA.u' = 1 := by unfold norm2; rw [SA.hu', Real.sqrt_one]
    have h2 : norm2 SB.v = 1 := by unfold norm2; rw [SB.hv, Real.sqrt_one]
    rw [h1, h2, mul_one] at h
    exact h
  have hdwv_diff : |(|dot2 w SB.v| - c)| ≤ 2 * δ := by
    have h1 : |(|dot2 w SB.v| - |αw| * c)| ≤ δ := by
      have htri := abs_abs_sub_abs_le_abs_sub (dot2 w SB.v) (αw * dot2 SA.u SB.v)
      rw [abs_mul] at htri
      have hsub : dot2 w SB.v - αw * dot2 SA.u SB.v = βw * dot2 SA.u' SB.v := by
        linarith only [hdot_wv]
      rw [hsub, abs_mul] at htri
      exact htri.trans ((mul_le_of_le_one_right (abs_nonneg _) hu'_v_le).trans hw_perp)
    have h2 : |(|αw| * c - c)| ≤ δ ^ 2 := by
      rw [show |αw| * c - c = -(c * (1 - |αw|)) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg hcp.le (by linarith only [hα_abs_le]))]
      nlinarith only [hα_abs_ge, hc_le1, hcp]
    have h3 : |(|dot2 w SB.v| - c)| ≤ |(|dot2 w SB.v| - |αw| * c)| + |(|αw| * c - c)| :=
      abs_sub_le _ _ _
    nlinarith only [h1, h2, h3, hδ_pos, hδ_le_half]
  have hdwv_ratio : |(|dot2 w SB.v| / c - 1)| ≤ 16 / μ := by
    rw [show |dot2 w SB.v| / c - 1 = (|dot2 w SB.v| - c) / c by field_simp [hcp.ne'],
      abs_div, abs_of_pos hcp, div_le_iff₀ hcp]
    calc |(|dot2 w SB.v| - c)| ≤ 2 * δ := hdwv_diff
      _ = (2 * δ / κ) * κ := by field_simp [hκ_pos.ne']
      _ = (16 / μ) * κ := by rw [h2δ_div_κ]
      _ ≤ (16 / μ) * c := by gcongr
  have hdwv_lb : (1 / 2 : ℝ) * c ≤ |dot2 w SB.v| := by
    have h := (abs_le.mp hdwv_ratio).1
    rw [le_sub_iff_add_le, le_div_iff₀ hcp] at h
    have h16 : (16 : ℝ) / μ ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hμ_pos (by norm_num)]; linarith only [hμ]
    nlinarith only [h, h16, hcp]
  have hdwv_κ : κ / 2 ≤ |dot2 w SB.v| := by linarith only [hdwv_lb, hc_ge]
  have hdwv_pos : 0 < |dot2 w SB.v| := lt_of_lt_of_le (by positivity) hdwv_κ
  have hBw_sq : normSq2 (B *ᵥ w) =
      SB.σ ^ 2 * dot2 w SB.v ^ 2 + SB.σ⁻¹ ^ 2 * dot2 w SB.v' ^ 2 := SB.normSq2_mulVec w
  have hBw_lb_v : SB.σ * |dot2 w SB.v| ≤ norm2 (B *ᵥ w) := by
    refine le_of_sq_le_sq ?_ (norm2_nonneg _)
    rw [mul_pow, sq_abs, norm2_sq, hBw_sq]
    have hnn : 0 ≤ SB.σ⁻¹ ^ 2 * dot2 w SB.v' ^ 2 := by positivity
    linarith only [hnn]
  have hBw_lb_κ : SB.σ * (κ / 2) ≤ norm2 (B *ᵥ w) :=
    (mul_le_mul_of_nonneg_left hdwv_κ hσBp.le).trans hBw_lb_v
  have hBw_pos : 0 < norm2 (B *ᵥ w) := lt_of_lt_of_le (mul_pos hσBp hdwv_pos) hBw_lb_v
  have hgrow : 2 ≤ norm2 (B *ᵥ w) := by
    have hstep1 : (7 / 8 : ℝ) * μ * (κ / 2) ≤ norm2 (B *ᵥ w) :=
      (mul_le_mul hσB_lb le_rfl (by positivity) hσBp.le).trans hBw_lb_κ
    have hstep2 : 2 ≤ (7 / 8 : ℝ) * μ * (κ / 2) := by
      dsimp only [κ]
      have hsq2μ : 0 < Real.sqrt (2 * μ) := Real.sqrt_pos.mpr (by linarith only [hμ_pos])
      rw [show (7 / 8 : ℝ) * μ * ((Real.sqrt (2 * μ))⁻¹ / 2) =
          7 * μ / (16 * Real.sqrt (2 * μ)) by ring, le_div_iff₀ (by positivity)]
      have hsq : (2 * (16 * Real.sqrt (2 * μ))) ^ 2 ≤ (7 * μ) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith only [hμ_pos])]; nlinarith only [hμ]
      exact le_of_sq_le_sq hsq (by positivity)
    linarith only [hstep1, hstep2]
  have hang : |dot2 (B *ᵥ w) SB.u'| ≤ δ * norm2 (B *ᵥ w) := by
    have hdot_u' : dot2 (B *ᵥ w) SB.u' = SB.σ⁻¹ * dot2 w SB.v' := by
      rw [SB.mulVec_eq, dot2_add_left, dot2_smul_left, dot2_smul_left,
        SB.hu_orth, dot2_self, SB.hu']
      ring
    have hwv'_le1 : |dot2 w SB.v'| ≤ 1 := by
      have h := abs_dot2_le w SB.v'
      have h1 : norm2 w = 1 := by unfold norm2; rw [hw_norm, Real.sqrt_one]
      have h2 : norm2 SB.v' = 1 := by unfold norm2; rw [SB.hv', Real.sqrt_one]
      rw [h1, h2, mul_one] at h
      exact h
    rw [hdot_u', abs_mul, abs_of_pos (inv_pos.mpr hσBp)]
    calc SB.σ⁻¹ * |dot2 w SB.v'| ≤ SB.σ⁻¹ * 1 := by gcongr
      _ = SB.σ⁻¹ := mul_one _
      _ ≤ δ * (SB.σ * (κ / 2)) := by
          dsimp only [δ]
          rw [show 4 / (κ * μ ^ 2) * (SB.σ * (κ / 2)) = 2 * SB.σ / μ ^ 2 by
            field_simp [hκ_pos.ne', hμ_pos.ne']; ring,
            inv_le_iff_one_le_mul₀ hσBp, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hμ_pos 2)]
          nlinarith only [hσB_lb, hμ]
      _ ≤ δ * norm2 (B *ᵥ w) := by gcongr
  have hlog : |Real.log (norm2 (B *ᵥ w)) - Real.log SB.σ - Real.log c| ≤ 34 / μ := by
    have hpart1 : |Real.log (norm2 (B *ᵥ w)) - Real.log (SB.σ * |dot2 w SB.v|)| ≤ 2 / μ := by
      have hratio_ge : 1 ≤ norm2 (B *ᵥ w) ^ 2 / (SB.σ * |dot2 w SB.v|) ^ 2 := by
        rw [one_le_div (by positivity), norm2_sq, hBw_sq, mul_pow, sq_abs]
        have hnn : 0 ≤ SB.σ⁻¹ ^ 2 * dot2 w SB.v' ^ 2 := by positivity
        linarith only [hnn]
      have hwv'_sq : dot2 w SB.v' ^ 2 ≤ 1 := by
        have h := parseval_onb2 SB.hv SB.hv' SB.hv_orth w
        rw [hw_norm] at h
        linarith only [h, sq_nonneg (dot2 w SB.v)]
      have hratio_le : norm2 (B *ᵥ w) ^ 2 / (SB.σ * |dot2 w SB.v|) ^ 2 ≤ 1 + 4 / μ := by
        rw [norm2_sq, hBw_sq, mul_pow, sq_abs]
        have hdwv_ne : dot2 w SB.v ≠ 0 := abs_ne_zero.mp hdwv_pos.ne'
        have hrew : (SB.σ ^ 2 * dot2 w SB.v ^ 2 + SB.σ⁻¹ ^ 2 * dot2 w SB.v' ^ 2) /
            (SB.σ ^ 2 * dot2 w SB.v ^ 2) =
            1 + dot2 w SB.v' ^ 2 / (SB.σ ^ 4 * dot2 w SB.v ^ 2) := by
          field_simp [hσBp.ne', hdwv_ne]
        rw [hrew]
        have hσ4 : (7 / 8 : ℝ) ^ 4 * μ ^ 4 ≤ SB.σ ^ 4 := by
          have h2 : ((7 / 8 : ℝ) * μ) ^ 2 ≤ SB.σ ^ 2 := by nlinarith only [hσB_lb, hμ_pos]
          nlinarith only [h2, hμ_pos]
        have hd2 : (2 * μ)⁻¹ / 4 ≤ dot2 w SB.v ^ 2 := by
          rw [← sq_abs]
          have h := pow_le_pow_left₀ (by positivity) hdwv_κ 2
          rw [div_pow, hκ_sq] at h
          linarith only [h]
        have hden : (7 / 8 : ℝ) ^ 4 / 8 * μ ^ 3 ≤ SB.σ ^ 4 * dot2 w SB.v ^ 2 := by
          have h1 := mul_le_mul hσ4 hd2 (by positivity) (pow_nonneg hσBp.le 4)
          have h2 : (7 / 8 : ℝ) ^ 4 * μ ^ 4 * ((2 * μ)⁻¹ / 4) =
              (7 / 8 : ℝ) ^ 4 / 8 * μ ^ 3 := by field_simp [hμ_pos.ne']; ring
          linarith only [h1, h2]
        have hden_pos : 0 < SB.σ ^ 4 * dot2 w SB.v ^ 2 :=
          mul_pos (pow_pos hσBp 4) (by rw [← sq_abs]; exact pow_pos hdwv_pos 2)
        have hfrac : dot2 w SB.v' ^ 2 / (SB.σ ^ 4 * dot2 w SB.v ^ 2) ≤ 4 / μ := by
          rw [div_le_div_iff₀ hden_pos hμ_pos]
          have hμ2 : (64 : ℝ) ^ 2 ≤ μ ^ 2 := by nlinarith only [hμ]
          have hμ3 : μ ^ 3 = μ * μ ^ 2 := by ring
          have hbig : μ ≤ 4 * ((7 / 8 : ℝ) ^ 4 / 8 * μ ^ 3) := by
            nlinarith only [hμ2, hμ3, hμ_pos]
          nlinarith only [hwv'_sq, hden, hbig, hμ_pos]
        linarith only [hfrac]
      have hlog2 : Real.log (norm2 (B *ᵥ w) ^ 2 / (SB.σ * |dot2 w SB.v|) ^ 2) =
          2 * (Real.log (norm2 (B *ᵥ w)) - Real.log (SB.σ * |dot2 w SB.v|)) := by
        rw [Real.log_div (pow_ne_zero 2 hBw_pos.ne') (by positivity),
          Real.log_pow, Real.log_pow]
        push_cast; ring
      have hnn := Real.log_nonneg hratio_ge
      have hub : Real.log (norm2 (B *ᵥ w) ^ 2 / (SB.σ * |dot2 w SB.v|) ^ 2) ≤ 4 / μ :=
        (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hratio_ge)).trans
          (by linarith only [hratio_le])
      have h4_eq : 4 / μ = 2 * (2 / μ) := by ring
      rw [abs_of_nonneg (by linarith only [hnn, hlog2])]
      linarith only [hub, hlog2, h4_eq]
    have hpart2 : |Real.log (|dot2 w SB.v| / c)| ≤ 32 / μ := by
      set t : ℝ := |dot2 w SB.v| / c - 1
      have ht : |t| ≤ 1 / 2 :=
        hdwv_ratio.trans (by rw [div_le_div_iff₀ hμ_pos (by norm_num)]; linarith only [hμ])
      rw [show |dot2 w SB.v| / c = 1 + t by dsimp only [t]; ring]
      have h32 : 2 * (16 / μ) = 32 / μ := by ring
      exact (abs_log_one_add_le_two_mul ht).trans (by linarith only [hdwv_ratio, h32])
    have hsplit : Real.log (norm2 (B *ᵥ w)) - Real.log SB.σ - Real.log c =
        (Real.log (norm2 (B *ᵥ w)) - Real.log (SB.σ * |dot2 w SB.v|)) +
          Real.log (|dot2 w SB.v| / c) := by
      rw [Real.log_mul hσBp.ne' hdwv_pos.ne', Real.log_div hdwv_pos.ne' hcp.ne']; ring
    rw [hsplit]
    have h34 : 2 / μ + 32 / μ = 34 / μ := by ring
    exact (abs_add_le _ _).trans (by linarith only [hpart1, hpart2, h34])
  exact ⟨hBw_lb_κ, hgrow, hang, hlog⟩

/-- Area-preserving orthogonal decomposition: if `|det2 a b| = 1` and `a ≠ 0`, then
`r = b - (⟨b, a⟩ / ‖a‖²) • a` satisfies `r ⊥ a` and `‖r‖ = ‖a‖⁻¹`. -/
private theorem area_orth_decomp {a b : Fin 2 → ℝ} (ha : 0 < norm2 a) (hdet : |det2 a b| = 1) :
    let τ := dot2 b a / normSq2 a
    let r := b - τ • a
    dot2 r a = 0 ∧ norm2 r = (norm2 a)⁻¹ ∧ normSq2 b = τ ^ 2 * normSq2 a + normSq2 r := by
  intro τ r
  have ha2 : 0 < normSq2 a := by rw [← norm2_sq]; positivity
  have horth : dot2 r a = 0 := by
    dsimp only [r, τ]
    have hsub : dot2 (b - (dot2 b a / normSq2 a) • a) a =
        dot2 b a - (dot2 b a / normSq2 a) * dot2 a a := by
      unfold dot2; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsub, dot2_self, div_mul_cancel₀ _ ha2.ne', sub_self]
  have hnorm_r : norm2 r = (norm2 a)⁻¹ := by
    have hdet_ar : det2 a r = det2 a b := by
      unfold det2 r; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have harea : normSq2 a * normSq2 r = det2 a r ^ 2 + dot2 r a ^ 2 := by
      unfold det2 normSq2 dot2; ring
    rw [horth, hdet_ar, ← sq_abs (det2 a b), hdet] at harea
    have hsq : (norm2 a * norm2 r) ^ 2 = 1 := by
      rw [mul_pow, norm2_sq, norm2_sq]; linarith
    have hmul : norm2 a * norm2 r = 1 := by
      nlinarith [mul_nonneg ha.le (norm2_nonneg r)]
    exact eq_inv_of_mul_eq_one_right hmul
  have hpyth : normSq2 b = τ ^ 2 * normSq2 a + normSq2 r := by
    have hb_eq : b = τ • a + r := by dsimp only [r]; abel
    conv_lhs => rw [hb_eq]
    rw [← dot2_self, dot2_add_left, dot2_add_right, dot2_add_right,
      dot2_smul_left, dot2_smul_right, dot2_smul_left, dot2_smul_right,
      dot2_self, dot2_self, dot2_comm a r, horth]
    ring
  exact ⟨horth, hnorm_r, hpyth⟩

/-- **Unrestricted `SL(2, ℝ)` Avalanche Principle (Frobenius norm).**
For any `n ≥ 2` matrices `A_0, ..., A_{n-1} ∈ SL(2, ℝ)` and `μ ≥ 64` satisfying
`‖A_j‖ ≥ μ` and `‖A_{j+1} A_j‖ ≥ (√μ)⁻¹ ‖A_{j+1}‖ ‖A_j‖`, we have
`|log ‖A_{n-1} ⋯ A_0‖ + ∑_{j=0}^{n-3} log ‖A_{j+1}‖ - ∑_{j=0}^{n-2} log ‖A_{j+1} A_j‖| ≤ 40 n / μ`.
Notice there is no upper bound `n < μ` on the chain length. -/
public theorem avalanche_principle_sl2 {n : ℕ} (hn : 2 ≤ n)
    (A : Fin n → Matrix (Fin 2) (Fin 2) ℝ) {μ : ℝ} (hμ : 64 ≤ μ)
    (hdet : ∀ j, (A j).det = 1)
    (hnorm : ∀ j, μ ≤ ‖A j‖)
    (hpair : ∀ (j : ℕ) (hj : j + 1 < n),
      (Real.sqrt μ)⁻¹ * ‖A ⟨j + 1, hj⟩‖ * ‖A ⟨j, by omega⟩‖ ≤
        ‖A ⟨j + 1, hj⟩ * A ⟨j, by omega⟩‖) :
    |Real.log ‖finMatProd A‖ +
      (∑ j : Fin (n - 2), Real.log ‖A ⟨j.1 + 1, by omega⟩‖) -
      (∑ j : Fin (n - 1), Real.log ‖A ⟨j.1 + 1, by omega⟩ * A ⟨j.1, by omega⟩‖)| ≤
      40 * (n : ℝ) / μ := by
  have hμ_pos : 0 < μ := by linarith
  let S : ∀ j : Fin n, SL2SVD (A j) := fun j => sl2SVD (hdet j)
  let κ : ℝ := (Real.sqrt (2 * μ))⁻¹
  have hκ_pos : 0 < κ := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hκ_sq : κ ^ 2 = (2 * μ)⁻¹ := by dsimp only [κ]; rw [inv_pow, Real.sq_sqrt (by linarith)]
  let δ : ℝ := 4 / (κ * μ ^ 2)
  have hδ_pos : 0 < δ := by positivity
  let c : Fin (n - 1) → ℝ := fun j => |dot2 (S ⟨j.1, by omega⟩).u (S ⟨j.1 + 1, by omega⟩).v|
  -- Extract per-matrix and per-pair bounds from our modular helpers.
  have hσ_all : ∀ j : Fin n,
      (7 / 8 : ℝ) * μ ≤ (S j).σ ∧ (S j).σ ≤ ‖A j‖ ∧ |Real.log ‖A j‖ - Real.log (S j).σ| ≤ 1 / μ :=
    fun j => svd_sigma_bounds (S j) hμ (hnorm j)
  have hpair_all : ∀ j : Fin (n - 1),
      κ ≤ c j ∧ c j ≤ 1 ∧
      |Real.log ‖A ⟨j.1 + 1, by omega⟩ * A ⟨j.1, by omega⟩‖ -
        Real.log (S ⟨j.1 + 1, by omega⟩).σ - Real.log (S ⟨j.1, by omega⟩).σ -
        Real.log (c j)| ≤ 1 / μ := fun j =>
    avalanche_pair_bounds (S ⟨j.1, by omega⟩) (S ⟨j.1 + 1, by omega⟩) hμ (hdet _) (hdet _)
      (hnorm _) (hnorm _) (hpair j.1 (by omega))
  -- Partial products `P k = A_k ⋯ A_0` and trajectories `a k = P k v_0`, `b k = P k v'_0`.
  let P : ∀ k : ℕ, k < n → Matrix (Fin 2) (Fin 2) ℝ := fun k hk =>
    finMatProd (fun i : Fin (k + 1) => A ⟨i.1, by omega⟩)
  have hP_zero : P 0 (by omega) = A ⟨0, by omega⟩ := by simp [P, finMatProd]
  have hP_succ : ∀ (k : ℕ) (hk : k + 1 < n),
      P (k + 1) hk = A ⟨k + 1, hk⟩ * P k (by omega) := fun k hk => by simp [P, finMatProd]
  have hP_last : P (n - 1) (by omega) = finMatProd A :=
    finMatProd_congr (by omega) _ _ fun _ => rfl
  let a : ∀ k : ℕ, k < n → (Fin 2 → ℝ) := fun k hk => P k hk *ᵥ (S ⟨0, by omega⟩).v
  let b : ∀ k : ℕ, k < n → (Fin 2 → ℝ) := fun k hk => P k hk *ᵥ (S ⟨0, by omega⟩).v'
  have hdet_v : |det2 (S ⟨0, by omega⟩).v (S ⟨0, by omega⟩).v'| = 1 := by
    have h1 : det2 (S ⟨0, by omega⟩).v (S ⟨0, by omega⟩).v' ^ 2 =
        normSq2 (S ⟨0, by omega⟩).v * normSq2 (S ⟨0, by omega⟩).v' -
        dot2 (S ⟨0, by omega⟩).v (S ⟨0, by omega⟩).v' ^ 2 := by
      unfold det2 normSq2 dot2; ring
    rw [(S ⟨0, by omega⟩).hv, (S ⟨0, by omega⟩).hv', (S ⟨0, by omega⟩).hv_orth] at h1
    have hsq : |det2 (S ⟨0, by omega⟩).v (S ⟨0, by omega⟩).v'| ^ 2 = 1 := by
      rw [sq_abs]; linarith only [h1]
    nlinarith only [hsq, abs_nonneg (det2 (S ⟨0, by omega⟩).v (S ⟨0, by omega⟩).v')]
  have hdet_ab : ∀ (k : ℕ) (hk : k < n), |det2 (a k hk) (b k hk)| = 1 := fun k hk => by
    dsimp only [a, b]
    rw [det2_mulVec, det_finMatProd _ (fun _ => hdet _), one_mul, hdet_v]
  let fσ : ℕ → ℝ := fun j => if h : j < n then Real.log (S ⟨j, h⟩).σ else 0
  let fc : ℕ → ℝ := fun j => if h : j < n - 1 then Real.log (c ⟨j, h⟩) else 0
  -- Joint induction on `k < n`: tracks `‖a_k‖`, angle alignment, log-norm error, and `|τ_k|`.
  let τ : ∀ k : ℕ, k < n → ℝ := fun k hk => dot2 (b k hk) (a k hk) / normSq2 (a k hk)
  have hind : ∀ (k : ℕ) (hk : k < n),
      (2 : ℝ) ^ k * ((7 / 8 : ℝ) * μ) ≤ norm2 (a k hk) ∧
      |dot2 (a k hk) (S ⟨k, hk⟩).u'| ≤ δ * norm2 (a k hk) ∧
      |Real.log (norm2 (a k hk)) -
        (∑ j ∈ Finset.range (k + 1), fσ j) -
        (∑ j ∈ Finset.range k, fc j)| ≤ 34 * (k : ℝ) / μ ∧
      |τ k hk| ≤ (4 / (κ * μ ^ 2)) * (1 - (1 / 4 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have ha0 : a 0 hk = (S ⟨0, hk⟩).σ • (S ⟨0, hk⟩).u := by
        dsimp only [a]; rw [hP_zero]; exact (S ⟨0, hk⟩).map_v
      have hb0 : b 0 hk = (S ⟨0, hk⟩).σ⁻¹ • (S ⟨0, hk⟩).u' := by
        dsimp only [b]; rw [hP_zero]; exact (S ⟨0, hk⟩).map_v'
      have hna0 : norm2 (a 0 hk) = (S ⟨0, hk⟩).σ := by
        rw [ha0, norm2_smul, abs_of_pos (zero_lt_one.trans_le (S ⟨0, hk⟩).hσ)]
        unfold norm2; rw [(S ⟨0, hk⟩).hu, Real.sqrt_one, mul_one]
      have hτ0 : τ 0 hk = 0 := by
        dsimp only [τ]
        rw [ha0, hb0, dot2_smul_left, dot2_smul_right, dot2_comm (S ⟨0, hk⟩).u',
          (S ⟨0, hk⟩).hu_orth, mul_zero, mul_zero, zero_div]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hna0, pow_zero, one_mul]; exact (hσ_all ⟨0, hk⟩).1
      · rw [ha0, dot2_smul_left, (S ⟨0, hk⟩).hu_orth, mul_zero, abs_zero]
        exact mul_nonneg hδ_pos.le (norm2_nonneg _)
      · rw [hna0]; simp [fσ, hk]
      · simp [hτ0]
    | succ k ih =>
      intro hk
      obtain ⟨hna_k, hang_k, hlog_k, hτ_k⟩ := ih (by omega)
      have hna_k_pos : 0 < norm2 (a k (by omega)) := lt_of_lt_of_le (by positivity) hna_k
      let w : Fin 2 → ℝ := (norm2 (a k (by omega)))⁻¹ • a k (by omega)
      have hw_norm : normSq2 w = 1 := by
        dsimp only [w]; rw [normSq2_smul, inv_pow, ← norm2_sq]
        exact inv_mul_cancel₀ (pow_ne_zero 2 hna_k_pos.ne')
      have hw_perp : |dot2 w (S ⟨k, by omega⟩).u'| ≤ δ := by
        dsimp only [w]
        rw [dot2_smul_left, abs_mul, abs_of_pos (inv_pos.mpr hna_k_pos),
          inv_mul_le_iff₀ hna_k_pos, mul_comm]
        exact hang_k
      obtain ⟨hBw_κ, hBw_2, hBw_ang, hBw_log⟩ :=
        avalanche_angle_step (S ⟨k, by omega⟩) (S ⟨k + 1, hk⟩) hμ (hσ_all ⟨k + 1, hk⟩).1
          hw_norm hw_perp (hpair_all ⟨k, by omega⟩).1 (hpair_all ⟨k, by omega⟩).2.1
      have hBw_pos : 0 < norm2 (A ⟨k + 1, hk⟩ *ᵥ w) := by linarith only [hBw_2]
      have ha_step : a (k + 1) hk = norm2 (a k (by omega)) • (A ⟨k + 1, hk⟩ *ᵥ w) := by
        dsimp only [a, w]
        rw [hP_succ, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, smul_smul,
          mul_inv_cancel₀ hna_k_pos.ne', one_smul]
      have hna1_eq : norm2 (a (k + 1) hk) =
          norm2 (a k (by omega)) * norm2 (A ⟨k + 1, hk⟩ *ᵥ w) := by
        rw [ha_step, norm2_smul, abs_of_pos hna_k_pos]
      have hna1_pos : 0 < norm2 (a (k + 1) hk) := hna1_eq ▸ mul_pos hna_k_pos hBw_pos
      -- 1) Exponential growth
      have hna1_lb : (2 : ℝ) ^ (k + 1) * ((7 / 8 : ℝ) * μ) ≤ norm2 (a (k + 1) hk) := by
        rw [hna1_eq, pow_succ]
        have hmul := mul_le_mul hna_k hBw_2 (by norm_num) hna_k_pos.le
        linarith only [hmul]
      -- 2) Angle alignment
      have hang1 : |dot2 (a (k + 1) hk) (S ⟨k + 1, hk⟩).u'| ≤ δ * norm2 (a (k + 1) hk) := by
        rw [hna1_eq, ha_step, dot2_smul_left, abs_mul, abs_of_pos hna_k_pos]
        have hmul := mul_le_mul_of_nonneg_left hBw_ang hna_k_pos.le
        linarith only [hmul]
      -- 3) Log-norm accumulation
      have hlog1 : |Real.log (norm2 (a (k + 1) hk)) -
          (∑ j ∈ Finset.range (k + 1 + 1), fσ j) -
          (∑ j ∈ Finset.range (k + 1), fc j)| ≤
            34 * ((k + 1 : ℕ) : ℝ) / μ := by
        rw [hna1_eq, Real.log_mul hna_k_pos.ne' hBw_pos.ne', Finset.sum_range_succ fσ (k + 1),
          Finset.sum_range_succ fc k]
        have hfσ_eq : fσ (k + 1) = Real.log (S ⟨k + 1, hk⟩).σ := by simp [fσ, hk]
        have hfc_eq : fc k = Real.log (c ⟨k, by omega⟩) := by simp [fc, show k < n - 1 by omega]
        rw [hfσ_eq, hfc_eq]
        have hrew : Real.log (norm2 (a k (by omega))) + Real.log (norm2 (A ⟨k + 1, hk⟩ *ᵥ w)) -
            ((∑ j ∈ Finset.range (k + 1), fσ j) + Real.log (S ⟨k + 1, hk⟩).σ) -
            ((∑ j ∈ Finset.range k, fc j) + Real.log (c ⟨k, by omega⟩)) =
            (Real.log (norm2 (a k (by omega))) -
              (∑ j ∈ Finset.range (k + 1), fσ j) - (∑ j ∈ Finset.range k, fc j)) +
            (Real.log (norm2 (A ⟨k + 1, hk⟩ *ᵥ w)) - Real.log (S ⟨k + 1, hk⟩).σ -
              Real.log (c ⟨k, by omega⟩)) := by ring
        rw [hrew, show 34 * ((k + 1 : ℕ) : ℝ) / μ = 34 * (k : ℝ) / μ + 34 / μ by push_cast; ring]
        exact (abs_add_le _ _).trans (add_le_add hlog_k hBw_log)
      -- 4) Geometric-series bound on `|τ_{k+1}|`
      have hτ1 : |τ (k + 1) hk| ≤ (4 / (κ * μ ^ 2)) * (1 - (1 / 4 : ℝ) ^ (k + 1)) := by
        let rk : Fin 2 → ℝ := b k (by omega) - (τ k (by omega)) • a k (by omega)
        obtain ⟨-, hrk_norm, -⟩ := area_orth_decomp hna_k_pos (hdet_ab k (by omega))
        change norm2 rk = (norm2 (a k (by omega)))⁻¹ at hrk_norm
        have hb_step : b (k + 1) hk = (τ k (by omega)) • a (k + 1) hk + A ⟨k + 1, hk⟩ *ᵥ rk := by
          have hbk : b k (by omega) = (τ k (by omega)) • a k (by omega) + rk := by
            dsimp only [rk]; abel
          dsimp only [b, a]
          rw [hP_succ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          conv_lhs => rw [show P k (by omega) *ᵥ (S ⟨0, by omega⟩).v' =
            (τ k (by omega)) • (P k (by omega) *ᵥ (S ⟨0, by omega⟩).v) + rk from hbk]
          rw [Matrix.mulVec_add, Matrix.mulVec_smul]
        have hdiff_eq : τ (k + 1) hk - τ k (by omega) =
            dot2 (A ⟨k + 1, hk⟩ *ᵥ rk) (a (k + 1) hk) / normSq2 (a (k + 1) hk) := by
          dsimp only [τ]
          rw [hb_step, dot2_add_left, dot2_smul_left, dot2_self, add_div,
            mul_div_cancel_right₀ _ (by rw [← norm2_sq]; exact pow_ne_zero 2 hna1_pos.ne')]
          ring
        have hna1_sq_pos : 0 < normSq2 (a (k + 1) hk) := by rw [← norm2_sq]; positivity
        have hτ_diff : |τ (k + 1) hk - τ k (by omega)| ≤
            (S ⟨k + 1, hk⟩).σ / (norm2 (a k (by omega)) * norm2 (a (k + 1) hk)) := by
          rw [hdiff_eq, abs_div, abs_of_pos hna1_sq_pos]
          calc |dot2 (A ⟨k + 1, hk⟩ *ᵥ rk) (a (k + 1) hk)| / normSq2 (a (k + 1) hk)
              ≤ (norm2 (A ⟨k + 1, hk⟩ *ᵥ rk) * norm2 (a (k + 1) hk)) / normSq2 (a (k + 1) hk) :=
                div_le_div_of_nonneg_right (abs_dot2_le _ _) hna1_sq_pos.le
            _ ≤ ((S ⟨k + 1, hk⟩).σ * norm2 rk * norm2 (a (k + 1) hk)) / normSq2 (a (k + 1) hk) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right ((S ⟨k + 1, hk⟩).norm2_mulVec_le rk)
                    (norm2_nonneg _)) hna1_sq_pos.le
            _ = (S ⟨k + 1, hk⟩).σ / (norm2 (a k (by omega)) * norm2 (a (k + 1) hk)) := by
                rw [hrk_norm, ← norm2_sq]
                field_simp [hna_k_pos.ne', hna1_pos.ne']
        have hna1_vs_na : (S ⟨k + 1, hk⟩).σ * (κ / 2) * norm2 (a k (by omega)) ≤
            norm2 (a (k + 1) hk) := by
          rw [hna1_eq]
          have hmul := mul_le_mul_of_nonneg_left hBw_κ hna_k_pos.le
          linarith only [hmul]
        have hstep_bd : (S ⟨k + 1, hk⟩).σ / (norm2 (a k (by omega)) * norm2 (a (k + 1) hk)) ≤
            (4 / (κ * μ ^ 2)) * (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by
          have h1 : (S ⟨k + 1, hk⟩).σ / (norm2 (a k (by omega)) * norm2 (a (k + 1) hk)) ≤
              2 / (κ * norm2 (a k (by omega)) ^ 2) := by
            rw [div_le_div_iff₀ (mul_pos hna_k_pos hna1_pos) (by positivity)]
            have hmul := mul_le_mul_of_nonneg_left hna1_vs_na
              (show 0 ≤ 2 * norm2 (a k (by omega)) by positivity)
            linarith only [hmul]
          have h2 : (4 : ℝ) ^ k * (49 / 64 * μ ^ 2) ≤ norm2 (a k (by omega)) ^ 2 := by
            have hsq := pow_le_pow_left₀ (by positivity) hna_k 2
            rw [mul_pow, mul_pow, ← pow_mul, mul_comm k 2, pow_mul] at hsq
            norm_num at hsq; exact hsq
          have h3 : 2 / (κ * norm2 (a k (by omega)) ^ 2) ≤
              (4 / (κ * μ ^ 2)) * (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by
            rw [show (4 / (κ * μ ^ 2)) * (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k =
                3 / (κ * (4 : ℝ) ^ k * μ ^ 2) by
              rw [one_div, inv_pow]; field_simp [hκ_pos.ne', hμ_pos.ne'],
              div_le_div_iff₀ (by positivity) (by positivity)]
            have h4k : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
            have hpos := mul_pos hκ_pos (mul_pos h4k (pow_pos hμ_pos 2))
            have hmul := mul_le_mul_of_nonneg_left h2 hκ_pos.le
            nlinarith only [hmul, hpos]
          exact h1.trans h3
        have htri : |τ (k + 1) hk| ≤ |τ k (by omega)| + |τ (k + 1) hk - τ k (by omega)| := by
          simpa [add_sub_cancel] using abs_add_le (τ k (by omega)) (τ (k + 1) hk - τ k (by omega))
        calc |τ (k + 1) hk|
            ≤ (4 / (κ * μ ^ 2)) * (1 - (1 / 4 : ℝ) ^ k) +
                (4 / (κ * μ ^ 2)) * (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ k :=
              htri.trans (add_le_add hτ_k (hτ_diff.trans hstep_bd))
          _ = (4 / (κ * μ ^ 2)) * (1 - (1 / 4 : ℝ) ^ (k + 1)) := by rw [pow_succ]; ring
      exact ⟨hna1_lb, hang1, hlog1, hτ1⟩
  -- Compare `‖finMatProd A‖` with `norm2 (a (n - 1))`.
  have hlast_lt : n - 1 < n := by omega
  obtain ⟨hna_last, -, hlog_a_last, hτ_last⟩ := hind (n - 1) hlast_lt
  have hna_last_pos : 0 < norm2 (a (n - 1) hlast_lt) := lt_of_lt_of_le (by positivity) hna_last
  have hlog_P_vs_a : |Real.log ‖finMatProd A‖ - Real.log (norm2 (a (n - 1) hlast_lt))| ≤ 1 / μ := by
    have hP_pos : 0 < ‖finMatProd A‖ :=
      zero_lt_one.trans_le (one_le_norm_of_det_eq_one (det_finMatProd A hdet))
    have hfr_P : ‖finMatProd A‖ ^ 2 =
        normSq2 (a (n - 1) hlast_lt) + normSq2 (b (n - 1) hlast_lt) := by
      dsimp only [a, b]; rw [hP_last]
      exact frobenius_norm_sq_eq_onb2 (finMatProd A) (S ⟨0, by omega⟩).hv
        (S ⟨0, by omega⟩).hv' (S ⟨0, by omega⟩).hv_orth
    have hτ_le : |τ (n - 1) hlast_lt| ≤ 4 / (κ * μ ^ 2) := by
      have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (n - 1) := by positivity
      have h4pos : 0 < 4 / (κ * μ ^ 2) := by positivity
      nlinarith only [hτ_last, hnn, h4pos]
    obtain ⟨-, hrL_norm, hrL_sq⟩ := area_orth_decomp hna_last_pos (hdet_ab (n - 1) hlast_lt)
    have hrL_norm_sq : normSq2 (b (n - 1) hlast_lt - (τ (n - 1) hlast_lt) • a (n - 1) hlast_lt) =
        (normSq2 (a (n - 1) hlast_lt))⁻¹ := by
      rw [← norm2_sq, hrL_norm, inv_pow, norm2_sq]
    have hratio_ge : 1 ≤ ‖finMatProd A‖ ^ 2 / normSq2 (a (n - 1) hlast_lt) := by
      rw [one_le_div (by rw [← norm2_sq]; positivity), hfr_P]
      linarith only [normSq2_nonneg (b (n - 1) hlast_lt)]
    have hratio_le : ‖finMatProd A‖ ^ 2 / normSq2 (a (n - 1) hlast_lt) ≤ 1 + 2 / μ := by
      rw [hfr_P, hrL_sq, hrL_norm_sq]
      have hna_sq_pos : 0 < normSq2 (a (n - 1) hlast_lt) := by rw [← norm2_sq]; positivity
      have hrew : (normSq2 (a (n - 1) hlast_lt) +
          (τ (n - 1) hlast_lt ^ 2 * normSq2 (a (n - 1) hlast_lt) +
            (normSq2 (a (n - 1) hlast_lt))⁻¹)) / normSq2 (a (n - 1) hlast_lt) =
          1 + τ (n - 1) hlast_lt ^ 2 + (normSq2 (a (n - 1) hlast_lt) ^ 2)⁻¹ := by
        field_simp [hna_sq_pos.ne']; ring
      rw [hrew]
      have hτ2 : τ (n - 1) hlast_lt ^ 2 ≤ 1 / μ := by
        rw [← sq_abs]
        calc |τ (n - 1) hlast_lt| ^ 2 ≤ (4 / (κ * μ ^ 2)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hτ_le 2
          _ = 32 / μ ^ 3 := by
              rw [div_pow, mul_pow, hκ_sq]; field_simp [hμ_pos.ne']; ring
          _ ≤ 1 / μ := by
              rw [div_le_div_iff₀ (pow_pos hμ_pos 3) hμ_pos]
              have hμ2 : (64 : ℝ) ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ (by norm_num) hμ 2
              have hμ3 : μ ^ 3 = μ * μ ^ 2 := by ring
              nlinarith only [hμ2, hμ3, hμ_pos]
      have hna_ge : (7 / 8 : ℝ) * μ ≤ norm2 (a (n - 1) hlast_lt) := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := one_le_pow₀ (by norm_num)
        nlinarith only [hna_last, h1, hμ_pos]
      have hinv4 : (normSq2 (a (n - 1) hlast_lt) ^ 2)⁻¹ ≤ 1 / μ := by
        rw [← norm2_sq, ← pow_mul, inv_le_iff_one_le_mul₀ (pow_pos hna_last_pos 4),
          one_div, inv_mul_eq_div, le_div_iff₀ hμ_pos]
        have h2 : ((7 / 8 : ℝ) * μ) ^ 2 ≤ norm2 (a (n - 1) hlast_lt) ^ 2 := by
          nlinarith only [hna_ge, hμ_pos]
        have h4 : ((7 / 8 : ℝ) * μ) ^ 4 ≤ norm2 (a (n - 1) hlast_lt) ^ 4 := by
          nlinarith only [h2, hμ_pos]
        have hμ3 : (64 : ℝ) ^ 3 ≤ μ ^ 3 := pow_le_pow_left₀ (by norm_num) hμ 3
        have hμ4 : μ ^ 4 = μ * μ ^ 3 := by ring
        nlinarith only [h4, hμ3, hμ4, hμ_pos]
      have h2μ : 1 / μ + 1 / μ = 2 / μ := by ring
      linarith only [hτ2, hinv4, h2μ]
    have hlog2 : Real.log (‖finMatProd A‖ ^ 2 / normSq2 (a (n - 1) hlast_lt)) =
        2 * (Real.log ‖finMatProd A‖ - Real.log (norm2 (a (n - 1) hlast_lt))) := by
      rw [← norm2_sq, Real.log_div (pow_ne_zero 2 hP_pos.ne') (pow_ne_zero 2 hna_last_pos.ne'),
        Real.log_pow, Real.log_pow]
      push_cast; ring
    have hnn := Real.log_nonneg hratio_ge
    have hub : Real.log (‖finMatProd A‖ ^ 2 / normSq2 (a (n - 1) hlast_lt)) ≤ 2 / μ :=
      (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hratio_ge)).trans
        (by linarith only [hratio_le])
    have h2_eq : 2 / μ = 2 * (1 / μ) := by ring
    rw [abs_of_nonneg (by linarith only [hnn, hlog2])]
    linarith only [hub, hlog2, h2_eq]
  -- Assemble the telescoping sum cleanly using `Fin.sum_univ_eq_sum_range`.
  have hsum_σ_split :
      (∑ j : Fin (n - 1), Real.log (S ⟨j.1 + 1, by omega⟩).σ) +
      (∑ j : Fin (n - 1), Real.log (S ⟨j.1, by omega⟩).σ) -
      (∑ j : Fin (n - 2), Real.log (S ⟨j.1 + 1, by omega⟩).σ) =
      ∑ j ∈ Finset.range (n - 1 + 1), fσ j := by
    have h1 : ∑ j : Fin (n - 1), Real.log (S ⟨j.1 + 1, by omega⟩).σ =
        (∑ j : Fin (n - 2), Real.log (S ⟨j.1 + 1, by omega⟩).σ) + fσ (n - 1) := by
      have ha1 : ∑ j : Fin (n - 1), Real.log (S ⟨j.1 + 1, by omega⟩).σ =
          ∑ j ∈ Finset.range (n - 1), fσ (j + 1) := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => fσ (j + 1))]
        refine Finset.sum_congr rfl fun j _ => by simp [fσ, show j.1 + 1 < n by omega]
      have ha2 : ∑ j : Fin (n - 2), Real.log (S ⟨j.1 + 1, by omega⟩).σ =
          ∑ j ∈ Finset.range (n - 2), fσ (j + 1) := by
        rw [← Fin.sum_univ_eq_sum_range (fun j => fσ (j + 1))]
        refine Finset.sum_congr rfl fun j _ => by simp [fσ, show j.1 + 1 < n by omega]
      rw [ha1, ha2, show n - 1 = (n - 2) + 1 by omega, Finset.sum_range_succ,
        show n - 2 + 1 = n - 1 by omega]
    have h2 : ∑ j : Fin (n - 1), Real.log (S ⟨j.1, by omega⟩).σ =
        ∑ j ∈ Finset.range (n - 1), fσ j := by
      rw [← Fin.sum_univ_eq_sum_range fσ]
      refine Finset.sum_congr rfl fun j _ => by simp [fσ, show j.1 < n by omega]
    rw [h1, h2, Finset.sum_range_succ]
    ring
  have hsum_c : ∑ j : Fin (n - 1), Real.log (c j) =
      ∑ j ∈ Finset.range (n - 1), fc j := by
    rw [← Fin.sum_univ_eq_sum_range fc]
    refine Finset.sum_congr rfl fun j _ => by simp [fc, j.2]
  set T1 : ℝ := Real.log ‖finMatProd A‖ - Real.log (norm2 (a (n - 1) hlast_lt))
  set T2 : ℝ := Real.log (norm2 (a (n - 1) hlast_lt)) -
      (∑ j ∈ Finset.range (n - 1 + 1), fσ j) -
      (∑ j ∈ Finset.range (n - 1), fc j)
  set T3 : ℝ := ∑ j : Fin (n - 2),
      (Real.log ‖A ⟨j.1 + 1, by omega⟩‖ - Real.log (S ⟨j.1 + 1, by omega⟩).σ)
  set T4 : ℝ := ∑ j : Fin (n - 1),
      (Real.log ‖A ⟨j.1 + 1, by omega⟩ * A ⟨j.1, by omega⟩‖ -
        Real.log (S ⟨j.1 + 1, by omega⟩).σ - Real.log (S ⟨j.1, by omega⟩).σ - Real.log (c j))
  have htarget_eq : Real.log ‖finMatProd A‖ +
      (∑ j : Fin (n - 2), Real.log ‖A ⟨j.1 + 1, by omega⟩‖) -
      (∑ j : Fin (n - 1), Real.log ‖A ⟨j.1 + 1, by omega⟩ * A ⟨j.1, by omega⟩‖) =
      T1 + T2 + T3 - T4 := by
    dsimp only [T1, T2, T3, T4]
    simp only [Finset.sum_sub_distrib, ← hsum_c]
    linarith only [hsum_σ_split]
  rw [htarget_eq]
  have hT3 : |T3| ≤ ((n - 2 : ℕ) : ℝ) / μ := by
    dsimp only [T3]
    calc |∑ j : Fin (n - 2), _|
        ≤ ∑ j : Fin (n - 2),
            |Real.log ‖A ⟨j.1 + 1, by omega⟩‖ - Real.log (S ⟨j.1 + 1, by omega⟩).σ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (n - 2), (1 / μ) := Finset.sum_le_sum fun j _ => (hσ_all _).2.2
      _ = ((n - 2 : ℕ) : ℝ) / μ := by simp [Finset.sum_const]; ring
  have hT4 : |T4| ≤ ((n - 1 : ℕ) : ℝ) / μ := by
    dsimp only [T4]
    calc |∑ j : Fin (n - 1), _|
        ≤ ∑ j : Fin (n - 1), |Real.log ‖A ⟨j.1 + 1, by omega⟩ * A ⟨j.1, by omega⟩‖ -
            Real.log (S ⟨j.1 + 1, by omega⟩).σ - Real.log (S ⟨j.1, by omega⟩).σ -
            Real.log (c j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (n - 1), (1 / μ) := Finset.sum_le_sum fun j _ => (hpair_all j).2.2
      _ = ((n - 1 : ℕ) : ℝ) / μ := by simp [Finset.sum_const]; ring
  have htri : |T1 + T2 + T3 - T4| ≤ |T1| + |T2| + |T3| + |T4| := by
    calc |T1 + T2 + T3 - T4| ≤ |T1 + T2 + T3| + |T4| := abs_sub _ _
      _ ≤ |T1 + T2| + |T3| + |T4| := by linarith only [abs_add_le (T1 + T2) T3]
      _ ≤ |T1| + |T2| + |T3| + |T4| := by linarith only [abs_add_le T1 T2]
  have hn1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hn2 : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 2
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  calc |T1 + T2 + T3 - T4|
      ≤ 1 / μ + 34 * ((n - 1 : ℕ) : ℝ) / μ + ((n - 2 : ℕ) : ℝ) / μ + ((n - 1 : ℕ) : ℝ) / μ := by
        linarith only [htri, hlog_P_vs_a, hlog_a_last, hT3, hT4]
    _ = (1 + 34 * ((n - 1 : ℕ) : ℝ) + ((n - 2 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ)) / μ := by ring
    _ ≤ 40 * (n : ℝ) / μ := by gcongr; linarith only [hn1, hn2, hn_ge2]

end Avalanche

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAvalanche
