/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Subadditive
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Almost Mathieu transfer cocycle and Herman's Lyapunov bound

For the almost Mathieu operator
`(H u)(n) = u(n + 1) + u(n - 1) + 2 λ cos(2 π (θ + n α)) u(n)` on `ℓ²(ℤ)` (the convention of
`MathlibExt.Analysis.InnerProductSpace.AlmostMathieu` and of `TenMartiniWanted`), we

* build the `N`-step transfer cocycle `A^{(N)}_E(θ) = A_{N-1}(θ) ⋯ A_0(θ)` and prove the cocycle
  identity `A^{(m+n)}(θ) = A^{(n)}(θ + m α) A^{(m)}(θ)`, unimodularity and `1`-periodicity in `θ`;
* define the Lyapunov exponent
  `L(E) = lim_{N → ∞} (1/N) ∫₀¹ log ‖A^{(N)}_E(θ)‖ dθ`
  (Frobenius norm; the limit exists by Fekete's lemma and equals the infimum over `N ≥ 1`);
* prove **Herman's bound** `L(E) ≥ max(0, log |λ|)` for every real `α` and `E`.

In the convention where the potential is `λ cos(2π(θ + nα))` (coupling `λ/2` here) Herman's bound
reads `L(E) ≥ max(0, log(|λ|/2))`; this form is `lyapunovExponent_ge_max_log_half`.

## Proof of Herman's bound

With `z = e^{2πiθ}` and `w_n = e^{2πinα}` one has `z A_n(θ) = M_n(z)` where
`M_n(z) = [[z E - λ (w_n z² + w_n⁻¹), -z], [z, 0]]` is polynomial in `z`. Hence
`z^N A^{(N)}(θ) = P_N(z) := M_{N-1}(z) ⋯ M_0(z)` and the `(0,0)` entry `p_N` of `P_N` is a
polynomial with `|p_N(0)| = |λ|^N`. Jensen's formula gives
`∫₀¹ log |p_N(e^{2πiθ})| dθ ≥ log |p_N(0)| = N log |λ|`, and `‖A^{(N)}(θ)‖ ≥ |p_N(e^{2πiθ})|`.
Nonnegativity comes from `‖A‖ ≥ 1` for `det A = 1`.

Reference: M. Herman, *Une méthode pour minorer les exposants de Lyapounov et quelques exemples
montrant le caractère local d'un théorème d'Arnold et de Moser sur le tore de dimension 2*,
Comment. Math. Helv. 58 (1983), 453–502.
-/

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry

open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
open Complex MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius

section Cocycle

/-- **Almost Mathieu transfer cocycle.** For real `α`, `λ`, `θ`, `E`, the `N`-step transfer
matrix `A^{(N)}_E(θ) = A_{N-1}(θ) ⋯ A_1(θ) A_0(θ)`, where `A_n(θ)` is
`almostMathieuTransferMatrix α λ θ E n`; `A^{(0)} = 1`. -/
noncomputable def almostMathieuCocycle (α coupling θ E : ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | n + 1 => almostMathieuTransferMatrix α coupling θ E n * almostMathieuCocycle α coupling θ E n

@[simp]
theorem almostMathieuCocycle_zero (α coupling θ E : ℝ) :
    almostMathieuCocycle α coupling θ E 0 = 1 := rfl

theorem almostMathieuCocycle_succ (α coupling θ E : ℝ) (n : ℕ) :
    almostMathieuCocycle α coupling θ E (n + 1) =
      almostMathieuTransferMatrix α coupling θ E n * almostMathieuCocycle α coupling θ E n := rfl

/-- Shifting the site index of a transfer matrix by `k` is the same as shifting the phase by
`k α`. -/
theorem almostMathieuTransferMatrix_add_int (α coupling θ E : ℝ) (n k : ℤ) :
    almostMathieuTransferMatrix α coupling θ E (n + k) =
      almostMathieuTransferMatrix α coupling (θ + k * α) E n := by
  have h : θ + ((n + k : ℤ) : ℝ) * α = θ + k * α + (n : ℝ) * α := by push_cast; ring
  simp only [almostMathieuTransferMatrix, almostMathieuPotential, h]

/-- Transfer matrices are `1`-periodic in the phase. -/
theorem almostMathieuTransferMatrix_add_one (α coupling θ E : ℝ) (n : ℤ) :
    almostMathieuTransferMatrix α coupling (θ + 1) E n =
      almostMathieuTransferMatrix α coupling θ E n := by
  have h : Real.cos (2 * Real.pi * (θ + 1 + (n : ℝ) * α)) =
      Real.cos (2 * Real.pi * (θ + (n : ℝ) * α)) := by
    rw [show 2 * Real.pi * (θ + 1 + (n : ℝ) * α) = 2 * Real.pi * (θ + (n : ℝ) * α) + 2 * Real.pi
      by ring, Real.cos_add_two_pi]
  simp only [almostMathieuTransferMatrix, almostMathieuPotential, h]

/-- **Cocycle identity.** `A^{(m+n)}(θ) = A^{(n)}(θ + m α) A^{(m)}(θ)`. -/
theorem almostMathieuCocycle_add (α coupling θ E : ℝ) (m n : ℕ) :
    almostMathieuCocycle α coupling θ E (m + n) =
      almostMathieuCocycle α coupling (θ + m * α) E n * almostMathieuCocycle α coupling θ E m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, almostMathieuCocycle_succ, ih, almostMathieuCocycle_succ, ← mul_assoc]
    congr 2
    have := almostMathieuTransferMatrix_add_int α coupling θ E (n : ℤ) (m : ℤ)
    push_cast at this ⊢
    rw [add_comm (m : ℤ) (n : ℤ)]
    exact this

/-- The transfer cocycle is unimodular. -/
theorem det_almostMathieuCocycle (α coupling θ E : ℝ) (n : ℕ) :
    (almostMathieuCocycle α coupling θ E n).det = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [almostMathieuCocycle_succ, Matrix.det_mul, ih,
      det_almostMathieuTransferMatrix, one_mul]

/-- The transfer cocycle is `1`-periodic in the phase. -/
theorem almostMathieuCocycle_add_one (α coupling θ E : ℝ) (n : ℕ) :
    almostMathieuCocycle α coupling (θ + 1) E n = almostMathieuCocycle α coupling θ E n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [almostMathieuCocycle_succ, almostMathieuCocycle_succ, ih,
      almostMathieuTransferMatrix_add_one]

theorem continuous_almostMathieuTransferMatrix_apply (α coupling E : ℝ) (n : ℤ)
    (i j : Fin 2) :
    Continuous fun θ => almostMathieuTransferMatrix α coupling θ E n i j := by
  fin_cases i <;> fin_cases j <;>
    simp only [almostMathieuTransferMatrix, almostMathieuPotential, Fin.zero_eta, Fin.isValue,
      Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, continuous_fun_neg_iff] <;> fun_prop

theorem continuous_almostMathieuCocycle_apply (α coupling E : ℝ) (n : ℕ) (i j : Fin 2) :
    Continuous fun θ => almostMathieuCocycle α coupling θ E n i j := by
  induction n generalizing i j with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [almostMathieuCocycle_succ, Matrix.mul_apply, Fin.sum_univ_two]
    exact ((continuous_almostMathieuTransferMatrix_apply α coupling E n i 0).mul (ih 0 j)).add
      ((continuous_almostMathieuTransferMatrix_apply α coupling E n i 1).mul (ih 1 j))

theorem continuous_almostMathieuCocycle (α coupling E : ℝ) (n : ℕ) :
    Continuous fun θ => almostMathieuCocycle α coupling θ E n :=
  continuous_pi fun i => continuous_pi fun j =>
    continuous_almostMathieuCocycle_apply α coupling E n i j

end Cocycle

section FrobeniusNorm

/-- An entry of a matrix is bounded by its Frobenius norm. -/
theorem abs_apply_le_norm (A : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) : |A i j| ≤ ‖A‖ := by
  have h := NNReal.coe_le_coe.mpr (Matrix.nnNorm_apply_le_frobenius_nnNorm A i j)
  simpa using h

/-- A real `2 × 2` matrix of determinant `1` has Frobenius norm at least `1`. -/
theorem one_le_norm_of_det_eq_one {A : Matrix (Fin 2) (Fin 2) ℝ} (h : A.det = 1) : 1 ≤ ‖A‖ := by
  rw [Matrix.frobenius_norm_def]
  apply Real.one_le_rpow _ (by norm_num)
  rw [Matrix.det_fin_two] at h
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  nlinarith [sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 0 1 + A 1 0)]

theorem one_le_norm_almostMathieuCocycle (α coupling θ E : ℝ) (n : ℕ) :
    1 ≤ ‖almostMathieuCocycle α coupling θ E n‖ :=
  one_le_norm_of_det_eq_one (det_almostMathieuCocycle α coupling θ E n)

theorem log_norm_almostMathieuCocycle_nonneg (α coupling θ E : ℝ) (n : ℕ) :
    0 ≤ Real.log ‖almostMathieuCocycle α coupling θ E n‖ :=
  Real.log_nonneg (one_le_norm_almostMathieuCocycle α coupling θ E n)

theorem continuous_log_norm_almostMathieuCocycle (α coupling E : ℝ) (n : ℕ) :
    Continuous fun θ => Real.log ‖almostMathieuCocycle α coupling θ E n‖ :=
  ((continuous_almostMathieuCocycle α coupling E n).norm).log fun θ =>
    (zero_lt_one.trans_le (one_le_norm_almostMathieuCocycle α coupling θ E n)).ne'

end FrobeniusNorm

section Lyapunov

/-- **Finite-volume Lyapunov sum.** `∫₀¹ log ‖A^{(N)}_E(θ)‖ dθ` (Frobenius norm). -/
noncomputable def lyapunovSum (α coupling E : ℝ) (N : ℕ) : ℝ :=
  ∫ θ in (0 : ℝ)..1, Real.log ‖almostMathieuCocycle α coupling θ E N‖

/-- **Lyapunov exponent of the almost Mathieu cocycle.** For real `α`, `λ`, `E`,
`L(E) = inf_{N ≥ 1} (1/N) ∫₀¹ log ‖A^{(N)}_E(θ)‖ dθ`, which is also the limit as `N → ∞`
(`tendsto_lyapunovSum_div`). Any other norm on `2 × 2` matrices gives the same value. -/
noncomputable def lyapunovExponent (α coupling E : ℝ) : ℝ :=
  sInf ((fun N : ℕ => lyapunovSum α coupling E N / N) '' Set.Ici 1)

theorem lyapunovSum_nonneg (α coupling E : ℝ) (N : ℕ) : 0 ≤ lyapunovSum α coupling E N :=
  intervalIntegral.integral_nonneg zero_le_one fun θ _ =>
    log_norm_almostMathieuCocycle_nonneg α coupling θ E N

theorem intervalIntegrable_log_norm_almostMathieuCocycle (α coupling E : ℝ) (N : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun θ => Real.log ‖almostMathieuCocycle α coupling θ E N‖) volume a b :=
  (continuous_log_norm_almostMathieuCocycle α coupling E N).intervalIntegrable a b

/-- Phase translation leaves the Lyapunov sum unchanged. -/
theorem integral_log_norm_almostMathieuCocycle_add (α coupling E s : ℝ) (N : ℕ) :
    ∫ θ in (0 : ℝ)..1, Real.log ‖almostMathieuCocycle α coupling (θ + s) E N‖ =
      lyapunovSum α coupling E N := by
  have hper : Function.Periodic
      (fun θ => Real.log ‖almostMathieuCocycle α coupling θ E N‖) 1 := fun θ => by
    simp only [almostMathieuCocycle_add_one]
  rw [intervalIntegral.integral_comp_add_right (fun θ =>
    Real.log ‖almostMathieuCocycle α coupling θ E N‖), zero_add, lyapunovSum,
    add_comm 1 s]
  simpa using hper.intervalIntegral_add_eq s 0

/-- The Lyapunov sums are subadditive. -/
theorem subadditive_lyapunovSum (α coupling E : ℝ) :
    Subadditive (lyapunovSum α coupling E) := by
  intro m n
  have hle : ∀ θ : ℝ, Real.log ‖almostMathieuCocycle α coupling θ E (m + n)‖ ≤
      Real.log ‖almostMathieuCocycle α coupling (θ + m * α) E n‖ +
        Real.log ‖almostMathieuCocycle α coupling θ E m‖ := by
    intro θ
    have h1 := one_le_norm_almostMathieuCocycle α coupling (θ + m * α) E n
    have h2 := one_le_norm_almostMathieuCocycle α coupling θ E m
    rw [almostMathieuCocycle_add, ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (zero_lt_one.trans_le (one_le_norm_of_det_eq_one (by
      rw [Matrix.det_mul, det_almostMathieuCocycle, det_almostMathieuCocycle, one_mul])))
      (norm_mul_le _ _)
  have hI1 : IntervalIntegrable
      (fun θ => Real.log ‖almostMathieuCocycle α coupling (θ + m * α) E n‖) volume 0 1 :=
    ((continuous_log_norm_almostMathieuCocycle α coupling E n).comp
      (continuous_id.add continuous_const)).intervalIntegrable 0 1
  have hI2 := intervalIntegrable_log_norm_almostMathieuCocycle α coupling E m 0 1
  have hint : lyapunovSum α coupling E (m + n) ≤
      ∫ θ in (0 : ℝ)..1, (Real.log ‖almostMathieuCocycle α coupling (θ + m * α) E n‖ +
        Real.log ‖almostMathieuCocycle α coupling θ E m‖) :=
    intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_log_norm_almostMathieuCocycle α coupling E _ 0 1)
      (hI1.add hI2) fun θ _ => hle θ
  rw [intervalIntegral.integral_add hI1 hI2,
    integral_log_norm_almostMathieuCocycle_add] at hint
  have hm : lyapunovSum α coupling E m = ∫ θ in (0 : ℝ)..1,
      Real.log ‖almostMathieuCocycle α coupling θ E m‖ := rfl
  linarith

theorem bddBelow_lyapunovSum_div (α coupling E : ℝ) :
    BddBelow (Set.range fun N : ℕ => lyapunovSum α coupling E N / N) :=
  ⟨0, by
    rintro _ ⟨N, rfl⟩
    exact div_nonneg (lyapunovSum_nonneg α coupling E N) (Nat.cast_nonneg N)⟩

/-- **Fekete.** `(1/N) ∫₀¹ log ‖A^{(N)}_E(θ)‖ dθ → L(E)`. -/
theorem tendsto_lyapunovSum_div (α coupling E : ℝ) :
    Tendsto (fun N : ℕ => lyapunovSum α coupling E N / N) atTop
      (𝓝 (lyapunovExponent α coupling E)) := by
  have h := (subadditive_lyapunovSum α coupling E).tendsto_lim
    (bddBelow_lyapunovSum_div α coupling E)
  rwa [Subadditive.lim] at h

theorem lyapunovExponent_le_div (α coupling E : ℝ) {N : ℕ} (hN : N ≠ 0) :
    lyapunovExponent α coupling E ≤ lyapunovSum α coupling E N / N := by
  have h := (subadditive_lyapunovSum α coupling E).lim_le_div
    (bddBelow_lyapunovSum_div α coupling E) hN
  rwa [Subadditive.lim] at h

end Lyapunov

section Herman

/-- The complexified one-step matrix `M_n(z) = [[z E - λ (w_n z² + w_n⁻¹), -z], [z, 0]]`, with
`w_n = e^{2πinα}`. -/
noncomputable def hermanMatrix (α coupling E : ℝ) (n : ℕ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z * E - coupling * (cexp (2 * Real.pi * n * α * I) * z ^ 2 +
      cexp (-(2 * Real.pi * n * α * I))), -z; z, 0]

/-- `P_N(z) = M_{N-1}(z) ⋯ M_0(z)`. -/
noncomputable def hermanProd (α coupling E : ℝ) : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ
  | 0, _ => 1
  | n + 1, z => hermanMatrix α coupling E n z * hermanProd α coupling E n z

theorem hermanMatrix_exp (α coupling θ E : ℝ) (n : ℕ) :
    hermanMatrix α coupling E n (cexp (2 * Real.pi * θ * I)) =
      cexp (2 * Real.pi * θ * I) •
        Complex.ofRealHom.mapMatrix (almostMathieuTransferMatrix α coupling θ E n) := by
  set z := cexp (2 * Real.pi * θ * I) with hz_def
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hcos : 2 * Complex.cos (((2 * Real.pi * (θ + (n : ℤ) * α) : ℝ)) : ℂ) =
      cexp (2 * Real.pi * n * α * I) * z + cexp (-(2 * Real.pi * n * α * I)) * z⁻¹ := by
    rw [Complex.two_cos, hz_def, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
    congr 1 <;> push_cast <;> ring
  have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [hermanMatrix, almostMathieuTransferMatrix, almostMathieuPotential]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      ofRealHom_eq_coe, smul_eq_mul]
    push_cast
    push_cast at hcos
    linear_combination (coupling * z) * hcos + (coupling * cexp (-(2 * Real.pi * n * α * I))) * hzz
  · simp [hermanMatrix, almostMathieuTransferMatrix]
  · simp [hermanMatrix, almostMathieuTransferMatrix]
  · simp [hermanMatrix, almostMathieuTransferMatrix]

theorem hermanProd_exp (α coupling θ E : ℝ) (N : ℕ) :
    hermanProd α coupling E N (cexp (2 * Real.pi * θ * I)) =
      cexp (2 * Real.pi * θ * I) ^ N •
        Complex.ofRealHom.mapMatrix (almostMathieuCocycle α coupling θ E N) := by
  induction N with
  | zero => simp [hermanProd]
  | succ N ih =>
    rw [hermanProd, ih, hermanMatrix_exp, almostMathieuCocycle_succ, map_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ, mul_comm]

theorem differentiable_hermanMatrix_apply (α coupling E : ℝ) (n : ℕ) (i j : Fin 2) :
    Differentiable ℂ fun z => hermanMatrix α coupling E n z i j := by
  fin_cases i <;> fin_cases j <;>
    simp only [hermanMatrix, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      differentiable_fun_id, differentiable_const, Differentiable.fun_mul,
      Differentiable.fun_sub_iff_right] <;> fun_prop

theorem differentiable_hermanProd_apply (α coupling E : ℝ) (N : ℕ) (i j : Fin 2) :
    Differentiable ℂ fun z => hermanProd α coupling E N z i j := by
  induction N generalizing i j with
  | zero =>
    simp only [hermanProd]
    exact differentiable_const _
  | succ N ih =>
    simp only [hermanProd, Matrix.mul_apply, Fin.sum_univ_two]
    exact ((differentiable_hermanMatrix_apply α coupling E N i 0).mul (ih 0 j)).add
      ((differentiable_hermanMatrix_apply α coupling E N i 1).mul (ih 1 j))

theorem hermanProd_zero_apply (α coupling E : ℝ) (N : ℕ) :
    hermanProd α coupling E N 0 0 0 =
      ∏ n ∈ Finset.range N, (-(coupling : ℂ) * cexp (-(2 * Real.pi * n * α * I))) := by
  induction N with
  | zero => simp [hermanProd]
  | succ N ih =>
    rw [Finset.prod_range_succ, hermanProd, Matrix.mul_apply, Fin.sum_univ_two, ih]
    simp [hermanMatrix]
    ring

theorem norm_hermanProd_zero_apply (α coupling E : ℝ) (N : ℕ) :
    ‖hermanProd α coupling E N 0 0 0‖ = |coupling| ^ N := by
  rw [hermanProd_zero_apply, norm_prod]
  have h : ∀ n : ℕ, ‖-(coupling : ℂ) * cexp (-(2 * Real.pi * n * α * I))‖ = |coupling| := by
    intro n
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      show -(2 * (Real.pi : ℂ) * n * α * I) = ((-(2 * Real.pi * n * α) : ℝ) : ℂ) * I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [Finset.prod_congr rfl (fun n _ => h n), Finset.prod_const, Finset.card_range]

/-- **Jensen's inequality for entire functions on the unit circle.** -/
theorem log_norm_le_circleAverage {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0) :
    Real.log ‖f 0‖ ≤ Real.circleAverage (fun z => Real.log ‖f z‖) 0 1 := by
  have ha : AnalyticOnNhd ℂ f (Metric.closedBall 0 |1|) :=
    (analyticOnNhd_univ_iff_differentiable.mpr hf).mono (Set.subset_univ _)
  rw [ha.circleAverage_log_norm h0]
  have hsum : 0 ≤ ∑ᶠ u, (MeromorphicOn.divisor f (Metric.closedBall 0 |1|) u : ℝ) *
      Real.log (1 * ‖0 - u‖⁻¹) := by
    apply finsum_nonneg
    intro u
    by_cases hu : u ∈ Metric.closedBall (0 : ℂ) |1|
    · apply mul_nonneg
      · exact_mod_cast (MeromorphicOn.AnalyticOnNhd.divisor_nonneg ha) u
      · rw [one_mul, Real.log_inv, zero_sub, norm_neg, neg_nonneg]
        apply Real.log_nonpos (norm_nonneg u)
        simpa using hu
    · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
  linarith

/-- The circle average of `log |p_N|` is the phase average of `log |A^{(N)}(θ)₀₀|`. -/
theorem circleAverage_log_norm_hermanProd (α coupling E : ℝ) (N : ℕ) :
    Real.circleAverage (fun z => Real.log ‖hermanProd α coupling E N z 0 0‖) 0 1 =
      ∫ θ in (0 : ℝ)..1, Real.log |almostMathieuCocycle α coupling θ E N 0 0| := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hpt : ∀ θ : ℝ, circleMap 0 1 (2 * Real.pi * θ) = cexp (2 * Real.pi * θ * I) := by
    intro θ; simp [circleMap]
  have hval : ∀ θ : ℝ, Real.log ‖hermanProd α coupling E N (circleMap 0 1 (2 * Real.pi * θ)) 0 0‖
      = Real.log |almostMathieuCocycle α coupling θ E N 0 0| := by
    intro θ
    rw [hpt, hermanProd_exp]
    simp [norm_pow, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
      show (2 * (Real.pi : ℂ) * θ * I) = ((2 * Real.pi * θ : ℝ) : ℂ) * I by push_cast; ring]
  rw [Real.circleAverage_def, smul_eq_mul]
  simp_rw [← hval]
  rw [intervalIntegral.integral_comp_mul_left (fun t =>
    Real.log ‖hermanProd α coupling E N (circleMap 0 1 t) 0 0‖) hpi, smul_eq_mul, mul_zero,
    mul_one]

theorem intervalIntegrable_log_abs_almostMathieuCocycle (α coupling E : ℝ) (N : ℕ) :
    IntervalIntegrable (fun θ => Real.log |almostMathieuCocycle α coupling θ E N 0 0|)
      volume 0 1 := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hmero : MeromorphicOn (fun z => hermanProd α coupling E N z 0 0)
      (Metric.sphere 0 |1|) :=
    ((analyticOnNhd_univ_iff_differentiable.mpr
      (differentiable_hermanProd_apply α coupling E N 0 0)).mono (Set.subset_univ _)).meromorphicOn
  have hci := hmero.circleIntegrable_log_norm
  have h := hci.comp_mul_left (c := 2 * Real.pi)
  rw [zero_div, div_self hpi] at h
  refine h.congr ?_
  intro θ _
  have hpt : circleMap 0 1 (2 * Real.pi * θ) = cexp (2 * Real.pi * θ * I) := by
    simp [circleMap]
  beta_reduce
  rw [hpt, hermanProd_exp]
  simp [norm_pow, Complex.norm_real,
    show (2 * (Real.pi : ℂ) * θ * I) = ((2 * Real.pi * θ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- **Herman's bound, finite `N`.** `N log |λ| ≤ ∫₀¹ log ‖A^{(N)}_E(θ)‖ dθ`. -/
theorem natCast_mul_log_abs_le_lyapunovSum (α coupling E : ℝ) (N : ℕ) :
    N * Real.log |coupling| ≤ lyapunovSum α coupling E N := by
  rcases eq_or_ne coupling 0 with rfl | hc
  · simpa using lyapunovSum_nonneg α 0 E N
  have h0 : hermanProd α coupling E N 0 0 0 ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_hermanProd_zero_apply]
    exact pow_ne_zero _ (abs_ne_zero.mpr hc)
  have hJ := log_norm_le_circleAverage (differentiable_hermanProd_apply α coupling E N 0 0) h0
  rw [norm_hermanProd_zero_apply, Real.log_pow, circleAverage_log_norm_hermanProd] at hJ
  refine hJ.trans (intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_log_abs_almostMathieuCocycle α coupling E N)
    (intervalIntegrable_log_norm_almostMathieuCocycle α coupling E N 0 1) fun θ _ => ?_)
  rcases eq_or_ne (almostMathieuCocycle α coupling θ E N 0 0) 0 with h | h
  · rw [h, abs_zero, Real.log_zero]
    exact log_norm_almostMathieuCocycle_nonneg α coupling θ E N
  · exact Real.log_le_log (abs_pos.mpr h) (abs_apply_le_norm _ 0 0)

/-- **Herman's bound.** For the almost Mathieu operator with potential `2 λ cos(2π(θ + nα))`,
every real frequency `α` and every energy `E`, the Lyapunov exponent satisfies
`L(E) ≥ max(0, log |λ|)`. -/
theorem lyapunovExponent_ge_max_log (α coupling E : ℝ) :
    max 0 (Real.log |coupling|) ≤ lyapunovExponent α coupling E := by
  apply le_csInf (Set.nonempty_Ici.image _)
  rintro _ ⟨N, hN, rfl⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  refine max_le (div_nonneg (lyapunovSum_nonneg α coupling E N) hNpos.le) ?_
  rw [le_div_iff₀ hNpos, mul_comm]
  exact natCast_mul_log_abs_le_lyapunovSum α coupling E N

/-- **Herman's bound, `λ cos` convention.** For the operator with potential
`λ cos(2π(θ + nα))` (coupling `λ / 2` in the `2 λ cos` convention), `L(E) ≥ max(0, log(|λ|/2))`. -/
theorem lyapunovExponent_ge_max_log_half (α lam E : ℝ) :
    max 0 (Real.log (|lam| / 2)) ≤ lyapunovExponent α (lam / 2) E := by
  have h := lyapunovExponent_ge_max_log α (lam / 2) E
  rwa [abs_div, abs_two] at h

end Herman


section Weyl

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]

omit [CompleteSpace 𝓗] in
/-- **Approximate eigenvalues lie in the spectrum.** If for every `δ > 0` some `v` satisfies
`‖T v - z v‖ < δ ‖v‖`, then `z ∈ σ(T)`. -/
theorem mem_spectrum_of_forall_exists_norm_lt {T : 𝓗 →L[ℂ] 𝓗} {z : ℂ}
    (h : ∀ δ > 0, ∃ v : 𝓗, ‖T v - z • v‖ < δ * ‖v‖) : z ∈ spectrum ℂ T := by
  rw [spectrum.mem_iff]
  rintro ⟨U, hU⟩
  set R : 𝓗 →L[ℂ] 𝓗 := ↑U⁻¹
  obtain ⟨v, hv⟩ := h (‖R‖ + 1)⁻¹ (by positivity)
  have key : v = R (z • v - T v) := by
    have hUv : z • v - T v = (↑U : 𝓗 →L[ℂ] 𝓗) v := by
      rw [hU]; simp [Algebra.algebraMap_eq_smul_one]
    rw [hUv]
    change v = ((↑U⁻¹ * ↑U : 𝓗 →L[ℂ] 𝓗)) v
    rw [Units.inv_mul]
    rfl
  have h1 : ‖v‖ ≤ ‖R‖ * ‖T v - z • v‖ := by
    calc ‖v‖ = ‖R (z • v - T v)‖ := by rw [← key]
      _ ≤ ‖R‖ * ‖z • v - T v‖ := R.le_opNorm _
      _ = ‖R‖ * ‖T v - z • v‖ := by rw [norm_sub_rev]
  have h2 : ‖R‖ * ‖T v - z • v‖ ≤ ‖R‖ * ((‖R‖ + 1)⁻¹ * ‖v‖) :=
    mul_le_mul_of_nonneg_left hv.le (norm_nonneg _)
  have hv0 : 0 < ‖v‖ := by
    rcases (norm_nonneg v).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, mul_zero] at hv; exact absurd hv (not_lt.mpr (norm_nonneg _))
  have h3 : ‖R‖ * ((‖R‖ + 1)⁻¹ * ‖v‖) < ‖v‖ := by
    rw [← mul_assoc]
    have : ‖R‖ * (‖R‖ + 1)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by positivity)]; linarith
    calc ‖R‖ * (‖R‖ + 1)⁻¹ * ‖v‖ < 1 * ‖v‖ := by gcongr
      _ = ‖v‖ := one_mul _
  linarith

/-- **Weyl criterion for self-adjoint operators.** A real point of the spectrum of a self-adjoint
operator is an approximate eigenvalue. -/
theorem forall_exists_norm_lt_of_mem_spectrum {T : 𝓗 →L[ℂ] 𝓗} (hT : IsSelfAdjoint T) {r : ℝ}
    (hr : (r : ℂ) ∈ spectrum ℂ T) : ∀ δ > 0, ∃ v : 𝓗, ‖T v - (r : ℂ) • v‖ < δ * ‖v‖ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨δ, hδ, hbd⟩ := hcon
  set S : 𝓗 →L[ℂ] 𝓗 := T - (r : ℂ) • 1 with hS
  have hSv : ∀ v, S v = T v - (r : ℂ) • v := fun v => by simp [hS]
  have hrsa : IsSelfAdjoint (r : ℂ) := Complex.conj_ofReal r
  have hSsa : IsSelfAdjoint S := hT.sub (hrsa.smul (IsSelfAdjoint.one _))
  have hanti : AntilipschitzWith (Real.toNNReal δ⁻¹) S :=
    S.antilipschitz_of_bound fun v => by
      rw [Real.coe_toNNReal _ (inv_nonneg.mpr hδ.le), hSv, le_inv_mul_iff₀ hδ]
      exact hbd v
  have hker : LinearMap.ker (S : 𝓗 →ₗ[ℂ] 𝓗) = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun x hx => hanti.injective (by
      change S x = S 0
      rw [map_zero]
      exact LinearMap.mem_ker.mp hx)
  have hclosed : IsClosed (LinearMap.range (S : 𝓗 →ₗ[ℂ] 𝓗) : Set 𝓗) := by
    rw [LinearMap.coe_range]; exact hanti.isClosed_range S.uniformContinuous
  have : CompleteSpace (LinearMap.range (S : 𝓗 →ₗ[ℂ] 𝓗)) := hclosed.completeSpace_coe
  have horth : (LinearMap.range (S : 𝓗 →ₗ[ℂ] 𝓗))ᗮ = ⊥ := by
    rw [ContinuousLinearMap.IsStarNormal.orthogonal_range hSsa.isStarNormal]; exact hker
  have hrange : LinearMap.range (S : 𝓗 →ₗ[ℂ] 𝓗) = ⊤ := Submodule.orthogonal_eq_bot_iff.mp horth
  have hunit : IsUnit S := ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hanti.injective, LinearMap.range_eq_top.mp hrange⟩
  apply spectrum.mem_iff.mp hr
  have : algebraMap ℂ (𝓗 →L[ℂ] 𝓗) r - T = -S := by
    rw [hS, Algebra.algebraMap_eq_smul_one]; abel
  rw [this]; exact hunit.neg

end Weyl

section FiniteVectors

/-- The finitely supported vector `∑_{k ∈ s} f(k) δ_k ∈ ℓ²(ℤ)`. -/
noncomputable def finVec (s : Finset ℤ) (f : ℤ → ℂ) : EllTwo := ∑ k ∈ s, lp.single 2 k (f k)

theorem finVec_apply (s : Finset ℤ) (f : ℤ → ℂ) (k : ℤ) :
    finVec s f k = if k ∈ s then f k else 0 := by
  rw [finVec, lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.single_apply]
  exact Finset.sum_pi_single k f s

theorem norm_finVec_sq (s : Finset ℤ) (f : ℤ → ℂ) : ‖finVec s f‖ ^ 2 = ∑ k ∈ s, ‖f k‖ ^ 2 := by
  have h := lp.norm_sum_single (E := fun _ : ℤ => ℂ) (p := 2) (by norm_num) f s
  simpa [finVec] using h

theorem norm_sq_eq_sum_of_support {v : EllTwo} (t : Finset ℤ) (hv : ∀ k ∉ t, v k = 0) :
    ‖v‖ ^ 2 = ∑ k ∈ t, ‖v k‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) v
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  rw [h, tsum_eq_sum (s := t) (fun k hk => by rw [hv k hk, norm_zero]; norm_num)]

/-- An approximate eigenvector can be replaced by a finitely supported one. -/
theorem exists_finVec_approx {A : EllTwo →L[ℂ] EllTwo} {z : ℂ} {δ : ℝ} {v : EllTwo}
    (hv : ‖A v - z • v‖ < δ * ‖v‖) :
    ∃ s : Finset ℤ, ‖A (finVec s v) - z • finVec s v‖ < δ * ‖finVec s v‖ := by
  have hsum : Tendsto (fun s : Finset ℤ => finVec s v) atTop (𝓝 v) :=
    lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top v
  have hopen : IsOpen {w : EllTwo | ‖A w - z • w‖ < δ * ‖w‖} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨s, hs⟩ := (hsum.eventually (hopen.mem_nhds hv)).exists
  exact ⟨s, hs⟩

end FiniteVectors

section Trig

/-- `e(t) = exp(2πit)`. -/
noncomputable def expi (t : ℝ) : ℂ := cexp (2 * Real.pi * t * I)

theorem expi_add (s t : ℝ) : expi (s + t) = expi s * expi t := by
  simp only [expi, ← Complex.exp_add]; congr 1; push_cast; ring

theorem expi_zero : expi 0 = 1 := by simp [expi]

theorem expi_ne_zero (t : ℝ) : expi t ≠ 0 := Complex.exp_ne_zero _

theorem norm_expi (t : ℝ) : ‖expi t‖ = 1 := by
  rw [expi, show (2 * (Real.pi : ℂ) * t * I) = ((2 * Real.pi * t : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem expi_mul_expi_neg (t : ℝ) : expi t * expi (-t) = 1 := by
  rw [← expi_add, add_neg_cancel, expi_zero]

theorem conj_expi (t : ℝ) : (starRingEnd ℂ) (expi t) = expi (-t) := by
  rw [expi, ← Complex.exp_conj, expi]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

theorem two_cos_eq_expi (t : ℝ) :
    ((2 * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) = expi t + expi (-t) := by
  push_cast
  rw [Complex.two_cos]
  simp only [expi]
  congr 1; congr 1; push_cast; ring

theorem expi_natCast_mul (m : ℕ) (t : ℝ) : expi (m * t) = expi t ^ m := by
  rw [expi, expi, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem expi_intCast_mul_ne_one {α : ℝ} (hα : Irrational α) {k : ℤ} (hk : k ≠ 0) :
    expi (k * α) ≠ 1 := by
  intro h
  rw [expi, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hc : (((k : ℝ) * α : ℝ) : ℂ) = ((n : ℝ) : ℂ) := by
    apply mul_right_cancel₀ h2; push_cast at hn ⊢; linear_combination hn
  exact (hα.intCast_mul hk).ne_int n (by exact_mod_cast hc)

/-- **Trigonometric polynomial** `F_u(y) = ∑ₙ u(n) e(n y)` of a finitely supported `u`. -/
noncomputable def trigPoly (u : ℤ → ℂ) (y : ℝ) : ℂ := ∑ᶠ n : ℤ, u n * expi (n * y)

theorem trigPoly_eq_sum {u : ℤ → ℂ} {t : Finset ℤ} (ht : ∀ n ∉ t, u n = 0) (y : ℝ) :
    trigPoly u y = ∑ n ∈ t, u n * expi (n * y) := by
  apply finsum_eq_sum_of_support_subset
  intro n hn
  by_contra hnt
  exact hn (by simp [ht n hnt])

theorem norm_trigPoly_le {u : ℤ → ℂ} {t : Finset ℤ} (ht : ∀ n ∉ t, u n = 0) (y : ℝ) :
    ‖trigPoly u y‖ ≤ ∑ n ∈ t, ‖u n‖ := by
  rw [trigPoly_eq_sum ht]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  simp [norm_expi]

theorem finite_support_comp_add {u : ℤ → ℂ} (hu : (Function.support u).Finite) (j : ℤ) :
    (Function.support fun n => u (n + j)).Finite :=
  hu.preimage (add_left_injective j).injOn

theorem finite_support_mul {a : ℤ → ℂ} (ha : (Function.support a).Finite) (b : ℤ → ℂ) :
    (Function.support fun n => a n * b n).Finite :=
  ha.subset (Function.support_mul_subset_left _ _)

theorem exists_vanish {u : ℤ → ℂ} (hu : (Function.support u).Finite) :
    ∃ K : ℤ, ∀ n, n < -K ∨ K < n → u n = 0 := by
  obtain ⟨a, ha⟩ := hu.bddAbove
  obtain ⟨b, hb⟩ := hu.bddBelow
  have hK1 : a ≤ max |a| |b| := (le_abs_self a).trans (le_max_left _ _)
  have hK2 : -max |a| |b| ≤ b := by
    have := neg_abs_le b; have := le_max_right |a| |b|; linarith
  refine ⟨max |a| |b|, fun n hn => ?_⟩
  by_contra h
  have h1 : n ≤ a := ha h
  have h2 : b ≤ n := hb h
  rcases hn with hn | hn <;> linarith

theorem finite_support_of_vanish {f : ℤ → ℂ} (K : ℤ) (h : ∀ n, n < -K ∨ K < n → f n = 0) :
    (Function.support f).Finite := by
  refine (Set.finite_Icc (-K) K).subset fun n hn => ?_
  by_contra h'
  simp only [Set.mem_Icc, not_and_or, not_le] at h'
  exact hn (h n h')

theorem trigPoly_shift (u : ℤ → ℂ) (j : ℤ) (y : ℝ) :
    ∑ᶠ n : ℤ, u (n + j) * expi (n * y) = expi (-(j * y)) * trigPoly u y := by
  have h : ∀ n : ℤ, u (n + j) * expi (n * y) =
      (fun k : ℤ => u k * expi ((k - j : ℝ) * y)) (Equiv.addRight j n) := by
    intro n; simp
  rw [finsum_congr h, finsum_comp_equiv (Equiv.addRight j) (f := fun k : ℤ =>
    u k * expi ((k - j : ℝ) * y)), trigPoly, mul_finsum]
  refine finsum_congr fun k => ?_
  rw [show ((k : ℝ) - j) * y = -(j * y) + k * y by ring, expi_add]
  ring

/-- **Fourier side of the potential.** -/
theorem trigPoly_cos_mul (u : ℤ → ℂ) (hu : (Function.support u).Finite) (c θ α y : ℝ) :
    ∑ᶠ n : ℤ, ((2 * c * Real.cos (2 * Real.pi * (θ + n * α)) : ℝ) : ℂ) * u n * expi (n * y) =
      c * (expi θ * trigPoly u (y + α) + expi (-θ) * trigPoly u (y - α)) := by
  have h : ∀ n : ℤ,
      ((2 * c * Real.cos (2 * Real.pi * (θ + n * α)) : ℝ) : ℂ) * u n * expi (n * y) =
        (c * expi θ) * (u n * expi (n * (y + α))) +
          (c * expi (-θ)) * (u n * expi (n * (y - α))) := by
    intro n
    have hc := two_cos_eq_expi (θ + n * α)
    rw [show ((2 * c * Real.cos (2 * Real.pi * (θ + n * α)) : ℝ) : ℂ) =
      c * ((2 * Real.cos (2 * Real.pi * (θ + n * α)) : ℝ) : ℂ) by push_cast; ring, hc]
    have k1 : expi (n * (y + α)) = expi (n * y) * expi (θ + n * α) * expi (-θ) := by
      rw [← expi_add, ← expi_add]; congr 1; ring
    have k2 : expi (n * (y - α)) = expi (n * y) * expi (-(θ + n * α)) * expi θ := by
      rw [← expi_add, ← expi_add]; congr 1; ring
    rw [k1, k2]
    have h1 := expi_mul_expi_neg θ
    linear_combination (-(c : ℂ) * u n * expi (n * y) *
      (expi (θ + n * α) + expi (-(θ + n * α)))) * h1
  obtain ⟨K, hK⟩ := exists_vanish hu
  rw [finsum_congr h, finsum_add_distrib
      (finite_support_of_vanish K fun n hn => by simp [hK n hn])
      (finite_support_of_vanish K fun n hn => by simp [hK n hn]),
    ← mul_finsum, ← mul_finsum, trigPoly, trigPoly]
  ring

end Trig

section Duality

/-- **Pointwise Aubry duality.** For a finitely supported `u`, put
`ψ(m) = e(mθ) F_u(x + mα)` and `g = (H_{α,λ,θ} - E) u` (pointwise). Then
`ψ(m+1) + ψ(m-1) + 2λ⁻¹ cos(2π(x + mα)) ψ(m) - (E/λ) ψ(m) = λ⁻¹ e(mθ) F_g(x + mα)`. -/
theorem aubry_pointwise (u : ℤ → ℂ) (hu : (Function.support u).Finite) {c : ℝ} (hc : c ≠ 0)
    (α θ x E : ℝ) (m : ℤ) :
    expi ((m + 1 : ℤ) * θ) * trigPoly u (x + (m + 1 : ℤ) * α) +
        expi ((m - 1 : ℤ) * θ) * trigPoly u (x + (m - 1 : ℤ) * α) +
        ((2 * c⁻¹ * Real.cos (2 * Real.pi * (x + m * α)) : ℝ) : ℂ) *
          (expi (m * θ) * trigPoly u (x + m * α)) -
        ((E / c : ℝ) : ℂ) * (expi (m * θ) * trigPoly u (x + m * α)) =
      (c : ℂ)⁻¹ * expi (m * θ) *
        trigPoly (fun n => u (n + 1) + u (n - 1) +
          ((2 * c * Real.cos (2 * Real.pi * (θ + n * α)) : ℝ) : ℂ) * u n - E * u n)
          (x + m * α) := by
  set y := x + m * α with hy
  obtain ⟨K, hK⟩ := exists_vanish hu
  have hg : trigPoly (fun n => u (n + 1) + u (n - 1) +
      ((2 * c * Real.cos (2 * Real.pi * (θ + n * α)) : ℝ) : ℂ) * u n - E * u n) y =
      expi (-y) * trigPoly u y + expi y * trigPoly u y +
        c * (expi θ * trigPoly u (y + α) + expi (-θ) * trigPoly u (y - α)) -
          E * trigPoly u y := by
    have e1 := trigPoly_shift u 1 y
    have e2 := trigPoly_shift u (-1) y
    have e3 := trigPoly_cos_mul u hu c θ α y
    simp only [Int.cast_one, one_mul] at e1
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_neg, ← sub_eq_add_neg] at e2
    have hs : ∀ n : ℤ, (fun n => u (n + 1) + u (n - 1) +
        ((2 * c * Real.cos (2 * Real.pi * (θ + n * α)) : ℝ) : ℂ) * u n - E * u n) n *
          expi (n * y) =
        u (n + 1) * expi (n * y) + u (n - 1) * expi (n * y) +
          ((2 * c * Real.cos (2 * Real.pi * (θ + n * α)) : ℝ) : ℂ) * u n * expi (n * y) +
          (-(E : ℂ)) * (u n * expi (n * y)) := fun n => by beta_reduce; ring
    have hvan : ∀ f : ℤ → ℂ, (∀ n, u n = 0 → u (n + 1) = 0 → u (n - 1) = 0 → f n = 0) →
        (Function.support f).Finite := fun f hf =>
      finite_support_of_vanish (K + 1) fun n hn =>
        hf n (hK n (by omega)) (hK (n + 1) (by omega)) (hK (n - 1) (by omega))
    rw [trigPoly, finsum_congr hs, finsum_add_distrib, finsum_add_distrib, finsum_add_distrib,
      e1, e2, e3, ← mul_finsum]
    · simp only [trigPoly]; ring
    all_goals exact hvan _ fun n a0 a1 a2 => by simp [a0, a1, a2]
  rw [hg]
  have hcos := two_cos_eq_expi y
  have hp : x + ((m + 1 : ℤ) : ℝ) * α = y + α := by rw [hy]; push_cast; ring
  have hm : x + ((m - 1 : ℤ) : ℝ) * α = y - α := by rw [hy]; push_cast; ring
  have hθp : ((m + 1 : ℤ) : ℝ) * θ = m * θ + θ := by push_cast; ring
  have hθm : ((m - 1 : ℤ) : ℝ) * θ = m * θ + -θ := by push_cast; ring
  rw [hp, hm, hθp, hθm, expi_add, expi_add]
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  rw [show ((2 * c⁻¹ * Real.cos (2 * Real.pi * y) : ℝ) : ℂ) =
    (c : ℂ)⁻¹ * ((2 * Real.cos (2 * Real.pi * y) : ℝ) : ℂ) by push_cast; ring, hcos]
  push_cast
  field_simp
  ring

/-- The window `{0, 1, …, N - 1} ⊆ ℤ`. -/
def window (N : ℕ) : Finset ℤ := (Finset.range N).map Nat.castEmbedding

theorem mem_window {N : ℕ} {k : ℤ} : k ∈ window N ↔ 0 ≤ k ∧ k < N := by
  constructor
  · intro hk
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hk
    simp only [Finset.mem_range] at hm
    refine ⟨by simp, ?_⟩
    simp only [Nat.castEmbedding, Function.Embedding.coeFn_mk, Nat.cast_lt]
    exact hm
  · rintro ⟨h0, hN⟩
    refine Finset.mem_map.mpr ⟨k.toNat, ?_, ?_⟩
    · simp only [Finset.mem_range]; omega
    · simp [Nat.castEmbedding, h0]

theorem sum_window (N : ℕ) (f : ℤ → ℝ) : ∑ k ∈ window N, f k = ∑ m ∈ Finset.range N, f m := by
  simp [window]

/-- **Truncated dual vector identity.** With `ψ_N = ψ · 𝟙_{[0, N)}`,
`(H_{α,λ⁻¹,x} - E/λ) ψ_N` is the truncation of the pointwise dual image plus four boundary terms. -/
theorem almostMathieuCLM_finVec_window (α c x E : ℝ) (ψ φ : ℤ → ℂ)
    (hφ : ∀ m : ℤ, ψ (m + 1) + ψ (m - 1) +
      ((2 * c * Real.cos (2 * Real.pi * (x + m * α)) : ℝ) : ℂ) * ψ m - (E : ℂ) * ψ m = φ m)
    (N : ℕ) (hN : 2 ≤ N) :
    almostMathieuCLM α c x (finVec (window N) ψ) - (E : ℂ) • finVec (window N) ψ =
      finVec (window N) φ + lp.single 2 (-1) (ψ 0) - lp.single 2 ((N : ℤ) - 1) (ψ N) -
        lp.single 2 0 (ψ (-1)) + lp.single 2 (N : ℤ) (ψ ((N : ℤ) - 1)) := by
  ext k
  simp only [lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, almostMathieuCLM_apply, finVec_apply, mem_window,
    lp.single_apply, Pi.single_apply]
  rw [← hφ k]
  split_ifs <;> first | omega | (subst_vars; ring_nf)

end Duality

section Equidistribution

/-- Averages of `rᵐ` for a unimodular `r ≠ 1` tend to `0`. -/
theorem tendsto_avg_pow_zero {r : ℂ} (hr : r ≠ 1) (hr1 : ‖r‖ = 1) :
    Tendsto (fun N : ℕ => (∑ m ∈ Finset.range N, r ^ m) / N) atTop (𝓝 0) := by
  have hr0 : 0 < ‖r - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hr)
  have hb : ∀ N : ℕ, ‖∑ m ∈ Finset.range N, r ^ m‖ ≤ 2 / ‖r - 1‖ := by
    intro N
    rw [geom_sum_eq hr, norm_div]
    have h2 : ‖r ^ N - 1‖ ≤ 2 := by
      calc ‖r ^ N - 1‖ ≤ ‖r ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, hr1, one_pow, norm_one]; norm_num
    gcongr
  apply squeeze_zero_norm (a := fun N : ℕ => (2 / ‖r - 1‖) / N)
  · intro N
    rw [norm_div, Complex.norm_natCast]
    gcongr
    exact hb N
  · exact tendsto_const_div_atTop_nhds_zero_nat _

theorem tendsto_avg_pow_one :
    Tendsto (fun N : ℕ => (∑ m ∈ Finset.range N, (1 : ℂ) ^ m) / N) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  simp [hN]

/-- **Weyl equidistribution for trigonometric polynomials.** For irrational `α`,
`(1/N) ∑_{m<N} |∑ₙ cₙ e(n(x + mα))|² → ∑ₙ |cₙ|²`. -/
theorem tendsto_avg_norm_sq {α : ℝ} (hα : Irrational α) (t : Finset ℤ) (c : ℤ → ℂ) (x : ℝ) :
    Tendsto (fun N : ℕ => (∑ m ∈ Finset.range N,
      ‖∑ n ∈ t, c n * expi (n * (x + m * α))‖ ^ 2) / N) atTop (𝓝 (∑ n ∈ t, ‖c n‖ ^ 2)) := by
  set K : ℤ → ℤ → ℂ := fun n n' => c n * (starRingEnd ℂ) (c n') * expi ((n - n' : ℝ) * x)
  set r : ℤ → ℤ → ℂ := fun n n' => expi ((n - n' : ℝ) * α)
  have hpt : ∀ (m : ℕ), (((‖∑ n ∈ t, c n * expi (n * (x + m * α))‖ ^ 2 : ℝ)) : ℂ) =
      ∑ n ∈ t, ∑ n' ∈ t, K n n' * r n n' ^ m := by
    intro m
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun n' _ => ?_
    simp only [K, r, map_mul, conj_expi, ← expi_natCast_mul]
    rw [show ((n : ℝ) * (x + m * α)) = (n - n' : ℝ) * x + m * ((n - n' : ℝ) * α) +
      (n' * (x + m * α)) by ring, expi_add, expi_add]
    have h1 := expi_mul_expi_neg ((n' : ℝ) * (x + m * α))
    linear_combination (c n * (starRingEnd ℂ) (c n') * expi ((n - n' : ℝ) * x) *
      expi (m * ((n - n' : ℝ) * α))) * h1
  have hcplx : Tendsto (fun N : ℕ => (((∑ m ∈ Finset.range N,
      ‖∑ n ∈ t, c n * expi (n * (x + m * α))‖ ^ 2) / N : ℝ) : ℂ)) atTop
      (𝓝 (∑ n ∈ t, ∑ n' ∈ t, K n n' * if n = n' then 1 else 0)) := by
    have hfun : (fun N : ℕ => (((∑ m ∈ Finset.range N,
        ‖∑ n ∈ t, c n * expi (n * (x + m * α))‖ ^ 2) / N : ℝ) : ℂ)) =
        fun N : ℕ => ∑ n ∈ t, ∑ n' ∈ t, K n n' * ((∑ m ∈ Finset.range N, r n n' ^ m) / N) := by
      funext N
      push_cast
      simp_rw [← Complex.ofReal_pow, hpt]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun n' _ => ?_
      rw [← Finset.mul_sum, mul_div_assoc]
    rw [hfun]
    refine tendsto_finsetSum _ fun n _ => tendsto_finsetSum _ fun n' _ => ?_
    refine tendsto_const_nhds.mul ?_
    split_ifs with hnn
    · subst hnn
      simpa [r, expi_zero] using tendsto_avg_pow_one
    · apply tendsto_avg_pow_zero
      · have hk : (n - n' : ℤ) ≠ 0 := sub_ne_zero.mpr hnn
        have := expi_intCast_mul_ne_one hα hk
        simpa [r] using this
      · exact norm_expi _
  have hlim : (∑ n ∈ t, ∑ n' ∈ t, K n n' * if n = n' then 1 else 0) =
      ((∑ n ∈ t, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    push_cast
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [hn, ite_true, K, sub_self, zero_mul, expi_zero, mul_one]
    rw [Complex.mul_conj']
  rw [hlim] at hcplx
  have := (Complex.continuous_re.tendsto _).comp hcplx
  simp only [Function.comp_def, Complex.ofReal_re] at this
  exact this

end Equidistribution

section AubryDuality

open scoped Pointwise

/-- Triangle-inequality bookkeeping for the four boundary terms. -/
theorem norm_window_tail_le (f a b c d : EllTwo) (B : ℝ) (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B)
    (hc : ‖c‖ ≤ B) (hd : ‖d‖ ≤ B) : ‖f + a - b - c + d‖ ≤ ‖f‖ + 4 * B := by
  have h : f + a - b - c + d = f + (((a - b) - c) + d) := by abel
  rw [h]
  have h1 := norm_add_le f (((a - b) - c) + d)
  have h2 := norm_add_le ((a - b) - c) d
  have h3 := norm_sub_le (a - b) c
  have h4 := norm_sub_le a b
  linarith

/-- **Aubry duality, one inclusion at the level of points.** -/
theorem ofReal_div_mem_spectrum_of_mem {α : ℝ} (hα : Irrational α) {c : ℝ} (hc : c ≠ 0)
    (θ x : ℝ) {E : ℝ} (hE : (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM α c θ)) :
    ((E / c : ℝ) : ℂ) ∈ spectrum ℂ (almostMathieuCLM α c⁻¹ x) := by
  apply mem_spectrum_of_forall_exists_norm_lt
  intro δ hδ
  have hcpos : 0 < |c| := abs_pos.mpr hc
  have hδ₀ : 0 < |c| * δ / 2 := by positivity
  obtain ⟨v, hv⟩ :=
    forall_exists_norm_lt_of_mem_spectrum (isSelfAdjoint_almostMathieuCLM α c θ) hE _ hδ₀
  obtain ⟨s, hs⟩ := exists_finVec_approx hv
  set w := finVec s v with hw
  set u : ℤ → ℂ := fun k => w k with hu_def
  set g : ℤ → ℂ := fun n => u (n + 1) + u (n - 1) +
    ((2 * c * Real.cos (2 * Real.pi * (θ + n * α)) : ℝ) : ℂ) * u n - E * u n with hg_def
  set t : Finset ℤ := s ∪ s.image (· - 1) ∪ s.image (· + 1) with ht_def
  have hu0 : ∀ n ∉ s, u n = 0 := fun n hn => by simp [hu_def, hw, finVec_apply, hn]
  have hut : ∀ n ∉ t, u n = 0 := fun n hn => hu0 n (by
    intro h; exact hn (by simp [ht_def, h]))
  have hgt : ∀ n ∉ t, g n = 0 := by
    intro n hn
    simp only [ht_def, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hn
    obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hn
    have a1 : u (n + 1) = 0 := hu0 _ (fun h => hn2 _ h (by ring))
    have a2 : u (n - 1) = 0 := hu0 _ (fun h => hn3 _ h (by ring))
    have a3 : u n = 0 := hu0 _ hn1
    simp [hg_def, a1, a2, a3]
  have hufin : (Function.support u).Finite :=
    (t.finite_toSet).subset fun n hn => by by_contra h; exact hn (hut n h)
  -- Norms on the `θ` side.
  have hHw : ∀ k, (almostMathieuCLM α c θ w - (E : ℂ) • w) k = g k := by
    intro k
    rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      almostMathieuCLM_apply]
  set A : ℝ := ∑ n ∈ t, ‖u n‖ ^ 2 with hA
  set G : ℝ := ∑ n ∈ t, ‖g n‖ ^ 2 with hG
  have hwA : ‖w‖ ^ 2 = A := norm_sq_eq_sum_of_support t hut
  have hHG : ‖almostMathieuCLM α c θ w - (E : ℂ) • w‖ ^ 2 = G := by
    rw [norm_sq_eq_sum_of_support t (fun k hk => by rw [hHw]; exact hgt k hk)]
    simp_rw [hHw]
    exact hG.symm
  have hApos : 0 < A := by
    rw [← hwA]
    have : 0 < ‖w‖ := by
      rcases (norm_nonneg w).lt_or_eq with h0 | h0
      · exact h0
      · rw [← h0, mul_zero] at hs; exact absurd hs (not_lt.mpr (norm_nonneg _))
    positivity
  have hGA : Real.sqrt G < |c| * δ / 2 * Real.sqrt A := by
    rw [← hwA, ← hHG, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    exact hs
  -- The dual vectors.
  set ψ : ℤ → ℂ := fun m => expi (m * θ) * trigPoly u (x + m * α) with hψ
  set φ : ℤ → ℂ := fun m => (c : ℂ)⁻¹ * expi (m * θ) * trigPoly g (x + m * α) with hφ
  have hdual : ∀ m : ℤ, ψ (m + 1) + ψ (m - 1) +
      ((2 * c⁻¹ * Real.cos (2 * Real.pi * (x + m * α)) : ℝ) : ℂ) * ψ m -
        ((E / c : ℝ) : ℂ) * ψ m = φ m := by
    intro m
    have := aubry_pointwise u hufin hc α θ x E m
    simpa [hψ, hφ, hg_def] using this
  set B : ℝ := ∑ n ∈ t, ‖u n‖ with hB
  have hψB : ∀ m, ‖ψ m‖ ≤ B := by
    intro m
    simp only [hψ, norm_mul, norm_expi, one_mul]
    exact norm_trigPoly_le hut _
  -- Averages.
  set a : ℕ → ℝ := fun N => (∑ m ∈ Finset.range N, ‖trigPoly u (x + m * α)‖ ^ 2) / N with ha
  set b : ℕ → ℝ := fun N => (∑ m ∈ Finset.range N, ‖trigPoly g (x + m * α)‖ ^ 2) / N with hb
  have ha_lim : Tendsto a atTop (𝓝 A) := by
    have := tendsto_avg_norm_sq hα t u x
    simpa [ha, trigPoly_eq_sum hut] using this
  have hb_lim : Tendsto b atTop (𝓝 G) := by
    have := tendsto_avg_norm_sq hα t g x
    simpa [hb, trigPoly_eq_sum hgt] using this
  have hsqrtN : Tendsto (fun N : ℕ => 4 * B / Real.sqrt N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hf : Tendsto (fun N : ℕ => δ * Real.sqrt (a N) - |c|⁻¹ * Real.sqrt (b N) -
      4 * B / Real.sqrt N) atTop (𝓝 (δ * Real.sqrt A - |c|⁻¹ * Real.sqrt G - 0)) :=
    ((tendsto_const_nhds.mul (Real.continuous_sqrt.tendsto _ |>.comp ha_lim)).sub
      (tendsto_const_nhds.mul (Real.continuous_sqrt.tendsto _ |>.comp hb_lim))).sub hsqrtN
  have hpos : 0 < δ * Real.sqrt A - |c|⁻¹ * Real.sqrt G - 0 := by
    have h1 : |c|⁻¹ * Real.sqrt G < |c|⁻¹ * (|c| * δ / 2 * Real.sqrt A) :=
      mul_lt_mul_of_pos_left hGA (inv_pos.mpr hcpos)
    have h2 : |c|⁻¹ * (|c| * δ / 2 * Real.sqrt A) = δ / 2 * Real.sqrt A := by
      field_simp
    have h3 : 0 < Real.sqrt A := Real.sqrt_pos.mpr hApos
    nlinarith
  obtain ⟨N, hN, hN1⟩ := ((hf.eventually (lt_mem_nhds hpos)).and
    (eventually_ge_atTop 2)).exists
  refine ⟨finVec (window N) ψ, ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  -- norm identities
  have hψN : ‖finVec (window N) ψ‖ = Real.sqrt N * Real.sqrt (a N) := by
    rw [← Real.sqrt_mul hNpos.le, ha]
    simp only
    rw [mul_div_cancel₀ _ hNpos.ne', ← Real.sqrt_sq (norm_nonneg _), norm_finVec_sq,
      sum_window]
    simp [hψ, norm_expi]
  have hb0 : 0 ≤ b N := by
    simp only [hb]; positivity
  have hφN : ‖finVec (window N) φ‖ = |c|⁻¹ * (Real.sqrt N * Real.sqrt (b N)) := by
    have hsq : ‖finVec (window N) φ‖ ^ 2 = (|c|⁻¹ * (Real.sqrt N * Real.sqrt (b N))) ^ 2 := by
      rw [norm_finVec_sq, sum_window, mul_pow, mul_pow, Real.sq_sqrt hNpos.le,
        Real.sq_sqrt hb0, hb]
      simp only
      rw [mul_div_cancel₀ _ hNpos.ne', Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [hφ, norm_inv, norm_expi, mul_pow]
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
  have hid := almostMathieuCLM_finVec_window α c⁻¹ x (E / c) ψ φ hdual N hN1
  rw [hid]
  have hfin := norm_window_tail_le (finVec (window N) φ) (lp.single 2 (-1) (ψ 0))
    (lp.single 2 ((N : ℤ) - 1) (ψ N)) (lp.single 2 0 (ψ (-1)))
    (lp.single 2 (N : ℤ) (ψ ((N : ℤ) - 1))) B
    (by rw [lp.norm_single (p := 2) (by norm_num)]; exact hψB _)
    (by rw [lp.norm_single (p := 2) (by norm_num)]; exact hψB _)
    (by rw [lp.norm_single (p := 2) (by norm_num)]; exact hψB _)
    (by rw [lp.norm_single (p := 2) (by norm_num)]; exact hψB _)
  refine hfin.trans_lt ?_
  rw [hφN, hψN]
  have key : |c|⁻¹ * Real.sqrt (b N) + 4 * B / Real.sqrt N < δ * Real.sqrt (a N) := by
    linarith
  have hmul := mul_lt_mul_of_pos_left key hsN
  rw [mul_add, mul_div_cancel₀ _ hsN.ne'] at hmul
  have e1 : Real.sqrt N * (|c|⁻¹ * Real.sqrt (b N)) =
      |c|⁻¹ * (Real.sqrt N * Real.sqrt (b N)) := by ring
  have e2 : Real.sqrt N * (δ * Real.sqrt (a N)) = δ * (Real.sqrt N * Real.sqrt (a N)) := by ring
  linarith

/-- **Aubry duality (inclusion).** -/
theorem spectrum_almostMathieuCLM_subset_aubry {α : ℝ} (hα : Irrational α) {c : ℝ}
    (hc : c ≠ 0) (θ x : ℝ) :
    spectrum ℂ (almostMathieuCLM α c θ) ⊆ (c : ℂ) • spectrum ℂ (almostMathieuCLM α c⁻¹ x) := by
  intro z hz
  have him := im_eq_zero_of_mem_spectrum_almostMathieuCLM hz
  have hzE : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  rw [hzE] at hz ⊢
  refine Set.mem_smul_set.mpr ⟨((z.re / c : ℝ) : ℂ),
    ofReal_div_mem_spectrum_of_mem hα hc θ x hz, ?_⟩
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  simp only [smul_eq_mul]
  push_cast
  field_simp

/-- **Aubry duality.** For irrational `α`, nonzero coupling `λ` and any phases `θ`, `θ'`, the
spectra of the almost Mathieu operators with potentials `2 λ cos(2π(θ + nα))` and
`2 λ⁻¹ cos(2π(θ' + nα))` satisfy `σ(H_{α,λ,θ}) = λ · σ(H_{α,λ⁻¹,θ'})`. -/
theorem spectrum_almostMathieuCLM_eq_smul_inv {α : ℝ} (hα : Irrational α) {c : ℝ}
    (hc : c ≠ 0) (θ θ' : ℝ) :
    spectrum ℂ (almostMathieuCLM α c θ) = (c : ℂ) • spectrum ℂ (almostMathieuCLM α c⁻¹ θ') := by
  apply Set.Subset.antisymm (spectrum_almostMathieuCLM_subset_aubry hα hc θ θ')
  have h := spectrum_almostMathieuCLM_subset_aubry hα (inv_ne_zero hc) θ' θ
  rw [inv_inv] at h
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hz
  obtain ⟨w, hw, rfl⟩ := Set.mem_smul_set.mp (h hy)
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  rw [smul_smul]
  push_cast
  rw [mul_inv_cancel₀ hc', one_smul]
  exact hw

/-- **Aubry duality, `λ cos` convention.** For the operators with potential
`λ cos(2π(θ + nα))` (coupling `λ / 2` here), `σ(H_{α,λ}) = (λ/2) · σ(H_{α,4/λ})`. -/
theorem spectrum_almostMathieuCLM_half_eq_smul {α : ℝ} (hα : Irrational α) {lam : ℝ}
    (hlam : lam ≠ 0) (θ θ' : ℝ) :
    spectrum ℂ (almostMathieuCLM α (lam / 2) θ) =
      ((lam / 2 : ℝ) : ℂ) • spectrum ℂ (almostMathieuCLM α ((4 / lam) / 2) θ') := by
  have h := spectrum_almostMathieuCLM_eq_smul_inv hα (div_ne_zero hlam two_ne_zero) θ θ'
  rw [show (lam / 2)⁻¹ = (4 / lam) / 2 by field_simp; ring] at h
  exact h

end AubryDuality

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
