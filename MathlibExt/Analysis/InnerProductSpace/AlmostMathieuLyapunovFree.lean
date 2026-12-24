/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Lyapunov exponent of the free almost Mathieu cocycle

At coupling `λ = 0` every one-step transfer matrix of the almost Mathieu cocycle is
`T_E = [[E, -1], [1, 0]]` (`freeTransferMatrix`), so `A^{(N)}_E(θ) = T_E ^ N` and the Lyapunov
exponent is `lim_{N → ∞} (1/N) log ‖T_E ^ N‖`. We compute it exactly:

* `L(E) = 0` for `|E| ≤ 2` (`lyapunovExponent_zero_coupling_of_abs_le_two`);
* `L(E) = log ((|E| + √(E² - 4)) / 2)` for `2 < |E|`
  (`lyapunovExponent_zero_coupling_of_two_lt_abs`);
* hence `0 < L(E) ↔ 2 < |E|` (`lyapunovExponent_zero_coupling_pos_iff`).

## Proof

If `u : ℕ → ℝ` satisfies `u 0 = 0`, `u 1 = 1` and `u (k + 2) = E u (k + 1) - u k`, then
`T_E ^ (N + 1) = [[u (N + 2), -u (N + 1)], [u (N + 1), -u N]]` (`freeTransferMatrix_pow_succ`).
For `|E| < 2` take `u k = sin (k φ) / sin φ` with `φ = arccos (E / 2)`, which is bounded; for
`E = 2` take `u k = k`; for `E > 2` take `u k = (r₊ ^ k - r₋ ^ k) / (r₊ - r₋)`, where
`r₊ = (E + √(E² - 4)) / 2` and `r₋ = (E - √(E² - 4)) / 2` are the roots of `x² - E x + 1`.
Conjugation by `diag(1, -1)` gives `‖T_{-E} ^ N‖ = ‖T_E ^ N‖`, which reduces `E < 0` to `E > 0`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry

open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
open Filter Topology
open scoped Matrix.Norms.Frobenius

section FreeCocycle

/-- The one-step transfer matrix `[[E, -1], [1, 0]]` of the free discrete Laplacian. -/
def freeTransferMatrix (E : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![E, -1; 1, 0]

theorem almostMathieuTransferMatrix_zero_coupling (α θ E : ℝ) (n : ℤ) :
    almostMathieuTransferMatrix α 0 θ E n = freeTransferMatrix E := by
  simp [almostMathieuTransferMatrix, almostMathieuPotential, freeTransferMatrix]

/-- At coupling `0` the transfer cocycle is the `N`-th power of `[[E, -1], [1, 0]]`. -/
theorem almostMathieuCocycle_zero_coupling (α θ E : ℝ) (N : ℕ) :
    almostMathieuCocycle α 0 θ E N = freeTransferMatrix E ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [almostMathieuCocycle_succ, ih, almostMathieuTransferMatrix_zero_coupling, pow_succ']

theorem lyapunovSum_zero_coupling (α E : ℝ) (N : ℕ) :
    lyapunovSum α 0 E N = Real.log ‖freeTransferMatrix E ^ N‖ := by
  simp [lyapunovSum, almostMathieuCocycle_zero_coupling]

theorem one_le_norm_freeTransferMatrix_pow (E : ℝ) (N : ℕ) :
    1 ≤ ‖freeTransferMatrix E ^ N‖ := by
  rw [← almostMathieuCocycle_zero_coupling 0 0 E N]
  exact one_le_norm_almostMathieuCocycle 0 0 0 E N

/-- **Matrix powers via a three-term recurrence.** If `u 0 = 0`, `u 1 = 1` and
`u (k + 2) = E u (k + 1) - u k`, then
`T_E ^ (N + 1) = [[u (N + 2), -u (N + 1)], [u (N + 1), -u N]]`. -/
theorem freeTransferMatrix_pow_succ {E : ℝ} {u : ℕ → ℝ} (h0 : u 0 = 0) (h1 : u 1 = 1)
    (hrec : ∀ k, u (k + 2) = E * u (k + 1) - u k) (N : ℕ) :
    freeTransferMatrix E ^ (N + 1) = !![u (N + 2), -u (N + 1); u (N + 1), -u N] := by
  induction N with
  | zero =>
    have h2 : u 2 = E := by simpa [h0, h1] using hrec 0
    rw [zero_add, pow_one, h2, h1, h0, freeTransferMatrix, neg_zero]
  | succ n ih =>
    rw [pow_succ, ih, freeTransferMatrix, Matrix.mul_fin_two, hrec (n + 1),
      show n + 1 + 1 = n + 2 from rfl, hrec n]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

end FreeCocycle

section NormBounds

/-- The Frobenius norm of a real `2 × 2` matrix only depends on the absolute values of its
entries. -/
theorem norm_eq_of_forall_abs_eq {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (h : ∀ i j, |A i j| = |B i j|) : ‖A‖ = ‖B‖ := by
  simp only [Matrix.frobenius_norm_def, Real.norm_eq_abs, h]

theorem norm_fin_two_le {a b c d C : ℝ} (ha : |a| ≤ C) (hb : |b| ≤ C) (hc : |c| ≤ C)
    (hd : |d| ≤ C) : ‖!![a, b; c, d]‖ ≤ 2 * C := by
  have hC : 0 ≤ C := (abs_nonneg a).trans ha
  have ha2 := pow_le_pow_left₀ (abs_nonneg a) ha 2
  have hb2 := pow_le_pow_left₀ (abs_nonneg b) hb 2
  have hc2 := pow_le_pow_left₀ (abs_nonneg c) hc 2
  have hd2 := pow_le_pow_left₀ (abs_nonneg d) hd 2
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sqrt_le_left (by positivity)]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, Real.rpow_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  nlinarith

theorem abs_le_norm_fin_two (a b c d : ℝ) : |c| ≤ ‖!![a, b; c, d]‖ := by
  simpa using abs_apply_le_norm !![a, b; c, d] 1 0

end NormBounds

section SignSymmetry

/-- The sign matrix `diag(1, -1)`. -/
def freeSignMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, -1]

theorem freeSignMatrix_mul_self : freeSignMatrix * freeSignMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [freeSignMatrix, Matrix.mul_apply, Fin.sum_univ_two]

theorem freeTransferMatrix_neg (E : ℝ) :
    freeTransferMatrix (-E) = -(freeSignMatrix * freeTransferMatrix E * freeSignMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [freeSignMatrix, freeTransferMatrix]

theorem freeSignMatrix_conj_pow (M : Matrix (Fin 2) (Fin 2) ℝ) (N : ℕ) :
    (freeSignMatrix * M * freeSignMatrix) ^ N = freeSignMatrix * M ^ N * freeSignMatrix := by
  induction N with
  | zero => rw [pow_zero, pow_zero, mul_one, freeSignMatrix_mul_self]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [mul_assoc]
    rw [← mul_assoc freeSignMatrix freeSignMatrix, freeSignMatrix_mul_self, one_mul]

theorem abs_freeSignMatrix_conj_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    |(freeSignMatrix * M * freeSignMatrix) i j| = |M i j| := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [freeSignMatrix]

/-- `‖T_{-E} ^ N‖ = ‖T_E ^ N‖`. -/
theorem norm_freeTransferMatrix_pow_neg (E : ℝ) (N : ℕ) :
    ‖freeTransferMatrix (-E) ^ N‖ = ‖freeTransferMatrix E ^ N‖ := by
  rw [freeTransferMatrix_neg, neg_pow, freeSignMatrix_conj_pow]
  rcases neg_one_pow_eq_or (Matrix (Fin 2) (Fin 2) ℝ) N with h | h <;> rw [h]
  · rw [one_mul]
    exact norm_eq_of_forall_abs_eq (abs_freeSignMatrix_conj_apply _)
  · rw [neg_one_mul, norm_neg]
    exact norm_eq_of_forall_abs_eq (abs_freeSignMatrix_conj_apply _)

/-- **Sign symmetry.** At coupling `0`, `L(-E) = L(E)`. -/
theorem lyapunovExponent_zero_coupling_neg (α E : ℝ) :
    lyapunovExponent α 0 (-E) = lyapunovExponent α 0 E := by
  simp only [lyapunovExponent, lyapunovSum_zero_coupling, norm_freeTransferMatrix_pow_neg]

end SignSymmetry

section Squeeze

theorem tendsto_const_div_natCast_add_one (K : ℝ) :
    Tendsto (fun N : ℕ => K / ((N : ℝ) + 1)) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K

theorem tendsto_log_two_mul_natCast_add_two_div :
    Tendsto (fun N : ℕ => Real.log (2 * ((N : ℝ) + 2)) / ((N : ℝ) + 1)) atTop (𝓝 0) := by
  have hx : Tendsto (fun N : ℕ => (N : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp hx
  have h2 := (tendsto_const_div_natCast_add_one (Real.log 2)).add h1
  rw [zero_add] at h2
  refine h2.congr fun N => ?_
  have hN : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  simp only [Function.comp_apply, pow_one]
  rw [Real.log_mul two_ne_zero hN.ne', add_div,
    show (1 : ℝ) * ((N : ℝ) + 2) + -1 = (N : ℝ) + 1 by ring]

/-- If `log ‖T_E ^ (N + 1)‖ = (N + 1) c + o(N)`, then `L(E) = c` at coupling `0`. -/
theorem lyapunovExponent_zero_coupling_eq_of_abs_sub_le {α E c : ℝ} (g : ℕ → ℝ)
    (hg : Tendsto (fun N : ℕ => g N / ((N : ℝ) + 1)) atTop (𝓝 0))
    (h : ∀ N : ℕ, |Real.log ‖freeTransferMatrix E ^ (N + 1)‖ - ((N : ℝ) + 1) * c| ≤ g N) :
    lyapunovExponent α 0 E = c := by
  have hL : Tendsto (fun N : ℕ => Real.log ‖freeTransferMatrix E ^ (N + 1)‖ / ((N : ℝ) + 1))
      atTop (𝓝 (lyapunovExponent α 0 E)) := by
    have := (tendsto_lyapunovSum_div α 0 E).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, lyapunovSum_zero_coupling] using this
  have hlo : Tendsto (fun N : ℕ => c - g N / ((N : ℝ) + 1)) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.sub hg
  have hhi : Tendsto (fun N : ℕ => c + g N / ((N : ℝ) + 1)) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.add hg
  have hc : Tendsto (fun N : ℕ => Real.log ‖freeTransferMatrix E ^ (N + 1)‖ / ((N : ℝ) + 1))
      atTop (𝓝 c) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun N => ?_) (fun N => ?_)
    · have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have h1 := (abs_le.mp (h N)).1
      dsimp only
      rw [le_div_iff₀ hN, sub_mul, div_mul_cancel₀ _ hN.ne']
      linarith
    · have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have h2 := (abs_le.mp (h N)).2
      dsimp only
      rw [div_le_iff₀ hN, add_mul, div_mul_cancel₀ _ hN.ne']
      linarith
  exact tendsto_nhds_unique hL hc

end Squeeze

section Elliptic

theorem lyapunovExponent_zero_coupling_of_abs_lt_two (α : ℝ) {E : ℝ} (hE : |E| < 2) :
    lyapunovExponent α 0 E = 0 := by
  obtain ⟨hE1, hE2⟩ := abs_lt.mp hE
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, φ = Real.arccos (E / 2) := ⟨_, rfl⟩
  have hcos : Real.cos φ = E / 2 := by
    rw [hφ]
    exact Real.cos_arccos (by linarith) (by linarith)
  have hsin : 0 < Real.sin φ := by
    rw [hφ, Real.sin_arccos]
    exact Real.sqrt_pos.2 (by nlinarith)
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, u = fun k : ℕ => Real.sin ((k : ℝ) * φ) / Real.sin φ := ⟨_, rfl⟩
  have h0 : u 0 = 0 := by simp [hu]
  have h1 : u 1 = 1 := by simp [hu, hsin.ne']
  have hrec : ∀ k, u (k + 2) = E * u (k + 1) - u k := by
    intro k
    have hs : Real.sin (((k : ℝ) + 2) * φ) =
        2 * Real.cos φ * Real.sin (((k : ℝ) + 1) * φ) - Real.sin ((k : ℝ) * φ) := by
      have e1 : ((k : ℝ) + 2) * φ = ((k : ℝ) + 1) * φ + φ := by ring
      have e2 : (k : ℝ) * φ = ((k : ℝ) + 1) * φ - φ := by ring
      rw [e1, e2, Real.sin_add, Real.sin_sub]
      ring
    simp only [hu]
    push_cast
    rw [hs, hcos]
    ring
  have hbd : ∀ k, |u k| ≤ (Real.sin φ)⁻¹ := by
    intro k
    simp only [hu]
    rw [abs_div, abs_of_pos hsin, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 hsin.le) (Real.abs_sin_le_one _)
  refine lyapunovExponent_zero_coupling_eq_of_abs_sub_le
    (fun _ => Real.log (2 * (Real.sin φ)⁻¹)) (tendsto_const_div_natCast_add_one _) fun N => ?_
  have h1N := one_le_norm_freeTransferMatrix_pow E (N + 1)
  rw [mul_zero, sub_zero, abs_of_nonneg (Real.log_nonneg h1N)]
  apply Real.log_le_log (zero_lt_one.trans_le h1N)
  rw [freeTransferMatrix_pow_succ h0 h1 hrec]
  exact norm_fin_two_le (hbd _) (by rw [abs_neg]; exact hbd _) (hbd _)
    (by rw [abs_neg]; exact hbd _)

theorem lyapunovExponent_zero_coupling_two (α : ℝ) : lyapunovExponent α 0 2 = 0 := by
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, u = fun k : ℕ => (k : ℝ) := ⟨_, rfl⟩
  have h0 : u 0 = 0 := by simp [hu]
  have h1 : u 1 = 1 := by simp [hu]
  have hrec : ∀ k, u (k + 2) = 2 * u (k + 1) - u k := by
    intro k
    simp only [hu]
    push_cast
    ring
  refine lyapunovExponent_zero_coupling_eq_of_abs_sub_le
    (fun N => Real.log (2 * ((N : ℝ) + 2))) tendsto_log_two_mul_natCast_add_two_div
    fun N => ?_
  have hb : ∀ k, k ≤ N + 2 → |u k| ≤ (N : ℝ) + 2 := by
    intro k hk
    simp only [hu]
    rw [abs_of_nonneg (Nat.cast_nonneg k)]
    exact_mod_cast hk
  have h1N := one_le_norm_freeTransferMatrix_pow 2 (N + 1)
  rw [mul_zero, sub_zero, abs_of_nonneg (Real.log_nonneg h1N)]
  apply Real.log_le_log (zero_lt_one.trans_le h1N)
  rw [freeTransferMatrix_pow_succ h0 h1 hrec]
  exact norm_fin_two_le (hb _ le_rfl) (by rw [abs_neg]; exact hb _ (by omega))
    (hb _ (by omega)) (by rw [abs_neg]; exact hb _ (by omega))

/-- **Spectral band.** At coupling `0`, `L(E) = 0` for `|E| ≤ 2`. -/
theorem lyapunovExponent_zero_coupling_of_abs_le_two (α : ℝ) {E : ℝ} (hE : |E| ≤ 2) :
    lyapunovExponent α 0 E = 0 := by
  rcases hE.lt_or_eq with h | h
  · exact lyapunovExponent_zero_coupling_of_abs_lt_two α h
  · rcases (abs_eq zero_le_two).mp h with rfl | rfl
    · exact lyapunovExponent_zero_coupling_two α
    · rw [lyapunovExponent_zero_coupling_neg]
      exact lyapunovExponent_zero_coupling_two α

end Elliptic

section Hyperbolic

theorem lyapunovExponent_zero_coupling_of_two_lt (α : ℝ) {E : ℝ} (hE : 2 < E) :
    lyapunovExponent α 0 E = Real.log ((E + Real.sqrt (E ^ 2 - 4)) / 2) := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (E ^ 2 - 4) := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 < s := by
    rw [hs]
    exact Real.sqrt_pos.2 (by nlinarith)
  have hs2 : s ^ 2 = E ^ 2 - 4 := by
    rw [hs]
    exact Real.sq_sqrt (by nlinarith)
  have hsE : s < E := by nlinarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (E + s) / 2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (E - s) / 2 := ⟨_, rfl⟩
  rw [← hr]
  have hr1 : 1 < r := by rw [hr]; linarith
  have hq0 : 0 < q := by rw [hq]; linarith
  have hqr : q ≤ r := by rw [hr, hq]; linarith
  have hrq : r - q = s := by rw [hr, hq]; ring
  have hr2 : r ^ 2 = E * r - 1 := by rw [hr]; linear_combination (1 / 4 : ℝ) * hs2
  have hq2 : q ^ 2 = E * q - 1 := by rw [hq]; linear_combination (1 / 4 : ℝ) * hs2
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, u = fun k : ℕ => (r ^ k - q ^ k) / s := ⟨_, rfl⟩
  have h0 : u 0 = 0 := by simp only [hu, pow_zero, sub_self, zero_div]
  have h1 : u 1 = 1 := by simp only [hu, pow_one]; rw [hrq, div_self hs0.ne']
  have hrec : ∀ k, u (k + 2) = E * u (k + 1) - u k := by
    intro k
    simp only [hu]
    linear_combination (r ^ k * hr2 - q ^ k * hq2) / s
  have hlow : ∀ k : ℕ, r ^ k ≤ u (k + 1) := by
    intro k
    simp only [hu]
    rw [le_div_iff₀ hs0]
    have e1 : q ^ k ≤ r ^ k := pow_le_pow_left₀ hq0.le hqr k
    have e2 : q * q ^ k ≤ q * r ^ k := mul_le_mul_of_nonneg_left e1 hq0.le
    have e3 : r ^ k * s = r * r ^ k - q * r ^ k := by rw [← hrq]; ring
    rw [e3, pow_succ, pow_succ]
    linarith
  have hup : ∀ k : ℕ, |u k| ≤ r ^ k / s := by
    intro k
    simp only [hu]
    have e1 : q ^ k ≤ r ^ k := pow_le_pow_left₀ hq0.le hqr k
    have e2 : 0 ≤ q ^ k := pow_nonneg hq0.le k
    rw [abs_of_nonneg (div_nonneg (by linarith) hs0.le)]
    exact div_le_div_of_nonneg_right (by linarith) hs0.le
  have hc : 0 < Real.log r := Real.log_pos hr1
  refine lyapunovExponent_zero_coupling_eq_of_abs_sub_le
    (fun _ => Real.log r + |Real.log (2 * r ^ 2 / s)|) (tendsto_const_div_natCast_add_one _)
    fun N => ?_
  have hb : ∀ k, k ≤ N + 2 → |u k| ≤ r ^ (N + 2) / s := fun k hk =>
    (hup k).trans (div_le_div_of_nonneg_right (pow_le_pow_right₀ hr1.le hk) hs0.le)
  have h1N := one_le_norm_freeTransferMatrix_pow E (N + 1)
  have hlo : (N : ℝ) * Real.log r ≤ Real.log ‖freeTransferMatrix E ^ (N + 1)‖ := by
    rw [← Real.log_pow]
    apply Real.log_le_log (pow_pos (by linarith) N)
    rw [freeTransferMatrix_pow_succ h0 h1 hrec]
    exact (hlow N).trans ((le_abs_self _).trans (abs_le_norm_fin_two _ _ _ _))
  have hhi : Real.log ‖freeTransferMatrix E ^ (N + 1)‖ ≤
      Real.log (2 * r ^ 2 / s) + (N : ℝ) * Real.log r := by
    rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (zero_lt_one.trans_le h1N)
    rw [freeTransferMatrix_pow_succ h0 h1 hrec,
      show 2 * r ^ 2 / s * r ^ N = 2 * (r ^ (N + 2) / s) by ring]
    exact norm_fin_two_le (hb _ le_rfl) (by rw [abs_neg]; exact hb _ (by omega))
      (hb _ (by omega)) (by rw [abs_neg]; exact hb _ (by omega))
  have habs := abs_nonneg (Real.log (2 * r ^ 2 / s))
  have hle := le_abs_self (Real.log (2 * r ^ 2 / s))
  rw [abs_le]
  constructor <;> nlinarith

/-- **Outside the band.** At coupling `0`, `L(E) = log ((|E| + √(E² - 4)) / 2)` for
`2 < |E|`. -/
theorem lyapunovExponent_zero_coupling_of_two_lt_abs (α : ℝ) {E : ℝ} (hE : 2 < |E|) :
    lyapunovExponent α 0 E = Real.log ((|E| + Real.sqrt (E ^ 2 - 4)) / 2) := by
  rcases le_or_gt 0 E with h | h
  · rw [abs_of_nonneg h] at hE ⊢
    exact lyapunovExponent_zero_coupling_of_two_lt α hE
  · rw [abs_of_neg h] at hE ⊢
    rw [← lyapunovExponent_zero_coupling_neg α E, ← neg_sq E]
    exact lyapunovExponent_zero_coupling_of_two_lt α hE

/-- At coupling `0` the Lyapunov exponent is positive exactly outside the band `[-2, 2]`. -/
theorem lyapunovExponent_zero_coupling_pos_iff (α E : ℝ) :
    0 < lyapunovExponent α 0 E ↔ 2 < |E| := by
  constructor
  · intro h
    by_contra hE
    rw [lyapunovExponent_zero_coupling_of_abs_le_two α (not_lt.mp hE)] at h
    exact lt_irrefl 0 h
  · intro hE
    rw [lyapunovExponent_zero_coupling_of_two_lt_abs α hE]
    apply Real.log_pos
    have := Real.sqrt_nonneg (E ^ 2 - 4)
    linarith

end Hyperbolic

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
