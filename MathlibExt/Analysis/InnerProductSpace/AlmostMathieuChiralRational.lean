/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import MathlibExt.Analysis.AlmostMathieu.ChambersAubry
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuChiralGauge
public import MathlibExt.LinearAlgebra.LidskiiInequality

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational Measure Bound for the Chiral Critical Almost Mathieu Operator

Following Jitomirskaya–Konstantinov–Krasovsky (arXiv:2007.01005v1), this module proves that for
every odd denominator `q ≥ 3` and coprime numerator `p`, the phase-union spectrum of the chiral
singular Jacobi operator `chiralMathieuCLM (p / q) θ` is covered by `q` closed intervals of total
Lebesgue measure at most `4 * π / q`.

## Key ingredients
1. **Chiral Floquet matrix `chiralFloquetMatrix q p θ κ ℓ`** (`q × q` Hermitian matrix with
   off-diagonal hoppings `b_n = 2 sin(2π(θ + n p / q))` and corner phase `e^{±2πi q κ}`).
2. **Rank-2 corner perturbation + Lidskii's inequality (`sum_abs_eigenvalues_chiralFloquet_le`):**
   `B_{θ, 1/(2q), ℓ} - B_{θ, 0, ℓ}` has only two nonzero entries `(0, q - 1)` and `(q - 1, 0)`
   equal to `-2 b_{ℓ + q - 1}`, hence eigenvalues `{+2|b|, -2|b|, 0, ..., 0}`. Applying
   `lidskii_inequality` (`p = 1`) at `ℓ = 1 - q` and `θ₀ = 1/(4q)` yields total band-length sum
   `≤ 16 π |θ₀| = 4 π / q`.
3. **Odd-`q` chiral Chambers formula (`det_chiralFloquetMatrix_eq_chiralChambers`):**
   in the rotated Laurent coordinates `u = e^{2πi(θ+κ)}`, `v = e^{2πi(θ-κ)}`, every matrix entry
   lies in the `ℓ¹` unit ball, the two twists force `q ∣ a` and `q ∣ b` for odd `q`, and
   `ChambersAubry.coeff_det_eq` evaluates the four corners `(±q, 0), (0, ±q)`, yielding
   `det(E I - B_{q, p, θ, κ, 1 - q}) = Q̃(E) - 4 (-1)^{(q-1)/2} sin(2πqθ) cos(2πqκ)`.
4. **Discrete-DFT Bloch–Floquet spectral inclusion + interval sweep:**
   each ordered eigenvalue `κ ↦ λ_j(B_{θ₀, κ, 1 - q})` is continuous and injective on
   `[0, 1/(2q)]`, hence sweeps `uIcc (λ_j(θ₀, 0)) (λ_j(θ₀, 1/(2q)))`, and discrete Bloch-slice
   Parseval places every spectral energy of `chiralMathieuCLM (p / q) θ` in their union.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

open Complex Matrix
open scoped ENNReal
open MathlibExt.LinearAlgebra.LidskiiInequalityWanted.LinearAlgebra

section ChiralFloquetMatrix

/-- The `q × q` Hermitian chiral Floquet matrix `B_{q, p, θ, κ, ℓ}` for `q ≥ 3`:
sub- and super-diagonal entries `b_{ℓ + j}` for `0 ≤ j < q - 1`, corner `(0, q - 1)` equal to
`e2pi (-q κ) * b_{ℓ + q - 1}`, and corner `(q - 1, 0)` equal to `e2pi (q κ) * b_{ℓ + q - 1}`. -/
noncomputable def chiralFloquetMatrix (q : ℕ) (p : ℤ) (θ κ : ℝ) (ℓ : ℤ) :
    Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j =>
    let b : ℤ → ℂ := fun n => (chiralHopping ((p : ℝ) / (q : ℝ)) θ n : ℂ)
    (if (j : ℕ) = (i : ℕ) + 1 then b (ℓ + (i : ℤ)) else 0) +
    (if (i : ℕ) = (j : ℕ) + 1 then b (ℓ + (j : ℤ)) else 0) +
    (if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = q then e2pi (-((q : ℝ) * κ)) * b (ℓ + (q : ℤ) - 1) else 0) +
    (if (i : ℕ) + 1 = q ∧ (j : ℕ) = 0 then e2pi ((q : ℝ) * κ) * b (ℓ + (q : ℤ) - 1) else 0)

theorem isHermitian_chiralFloquetMatrix (q : ℕ) (p : ℤ) (θ κ : ℝ) (ℓ : ℤ) :
    (chiralFloquetMatrix q p θ κ ℓ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, chiralFloquetMatrix, Matrix.of_apply, star_add]
  have hreal : ∀ n : ℤ, star ((chiralHopping ((p : ℝ) / (q : ℝ)) θ n : ℝ) : ℂ) =
      (chiralHopping ((p : ℝ) / (q : ℝ)) θ n : ℂ) := fun n => by
    rw [Complex.star_def, Complex.conj_ofReal]
  have h1 : star (if (i : ℕ) = (j : ℕ) + 1 then
      (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (j : ℤ)) : ℂ) else 0) =
      if (i : ℕ) = (j : ℕ) + 1 then
        (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (j : ℤ)) : ℂ) else 0 := by
    split_ifs <;> simp [hreal]
  have h2 : star (if (j : ℕ) = (i : ℕ) + 1 then
      (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (i : ℤ)) : ℂ) else 0) =
      if (j : ℕ) = (i : ℕ) + 1 then
        (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (i : ℤ)) : ℂ) else 0 := by
    split_ifs <;> simp [hreal]
  have h3 : star (if (j : ℕ) = 0 ∧ (i : ℕ) + 1 = q then
      e2pi (-((q : ℝ) * κ)) * (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (q : ℤ) - 1) : ℂ)
      else 0) =
      if (i : ℕ) + 1 = q ∧ (j : ℕ) = 0 then
        e2pi ((q : ℝ) * κ) * (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (q : ℤ) - 1) : ℂ)
      else 0 := by
    by_cases h : (j : ℕ) = 0 ∧ (i : ℕ) + 1 = q
    · have h' : (i : ℕ) + 1 = q ∧ (j : ℕ) = 0 := ⟨h.2, h.1⟩
      simp only [h, and_self, ↓reduceIte, star_mul', hreal, ← e2pi_neg, neg_neg, mul_comm]
    · have h' : ¬((i : ℕ) + 1 = q ∧ (j : ℕ) = 0) := fun hc => h ⟨hc.2, hc.1⟩
      simp only [h, h', ↓reduceIte, star_zero]
  have h4 : star (if (j : ℕ) + 1 = q ∧ (i : ℕ) = 0 then
      e2pi ((q : ℝ) * κ) * (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (q : ℤ) - 1) : ℂ)
      else 0) =
      if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = q then
        e2pi (-((q : ℝ) * κ)) * (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (q : ℤ) - 1) : ℂ)
      else 0 := by
    by_cases h : (j : ℕ) + 1 = q ∧ (i : ℕ) = 0
    · have h' : (i : ℕ) = 0 ∧ (j : ℕ) + 1 = q := ⟨h.2, h.1⟩
      simp only [h, and_self, ↓reduceIte, star_mul', hreal, ← e2pi_neg, mul_comm]
    · have h' : ¬((i : ℕ) = 0 ∧ (j : ℕ) + 1 = q) := fun hc => h ⟨hc.2, hc.1⟩
      simp only [h, h', ↓reduceIte, star_zero]
  rw [h1, h2, h3, h4]
  ring

/-- **Rank-2 corner perturbation matrix** `C_{q}(c)` with entries `c` at `(0, q - 1)` and
`(q - 1, 0)` and `0` elsewhere (`q ≥ 2`). Its eigenvalues are `{|c|, -|c|, 0, ..., 0}`, so its
Schatten 1-norm (sum of absolute eigenvalues) is exactly `2 * |c|`. -/
noncomputable def cornerMatrix (q : ℕ) (c : ℝ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j =>
    (if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = q then (c : ℂ) else 0) +
    (if (i : ℕ) + 1 = q ∧ (j : ℕ) = 0 then (c : ℂ) else 0)

theorem isHermitian_cornerMatrix (q : ℕ) (c : ℝ) :
    (cornerMatrix q c).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, cornerMatrix, Matrix.of_apply, star_add]
  have hc : star (c : ℂ) = (c : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
  have h1 : star (if (j : ℕ) = 0 ∧ (i : ℕ) + 1 = q then (c : ℂ) else 0) =
      if (i : ℕ) + 1 = q ∧ (j : ℕ) = 0 then (c : ℂ) else 0 := by
    by_cases h : (j : ℕ) = 0 ∧ (i : ℕ) + 1 = q
    · simp only [h, and_self, ↓reduceIte, hc]
    · have h' : ¬((i : ℕ) + 1 = q ∧ (j : ℕ) = 0) := fun hc => h ⟨hc.2, hc.1⟩
      simp only [h, h', ↓reduceIte, star_zero]
  have h2 : star (if (j : ℕ) + 1 = q ∧ (i : ℕ) = 0 then (c : ℂ) else 0) =
      if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = q then (c : ℂ) else 0 := by
    by_cases h : (j : ℕ) + 1 = q ∧ (i : ℕ) = 0
    · simp only [h, and_self, ↓reduceIte, hc]
    · have h' : ¬((i : ℕ) = 0 ∧ (j : ℕ) + 1 = q) := fun hc => h ⟨hc.2, hc.1⟩
      simp only [h, h', ↓reduceIte, star_zero]
  rw [h1, h2, add_comm]

/-- Difference of chiral Floquet matrices at `κ = 1/(2q)` and `κ = 0` is `cornerMatrix q (-2 b)`. -/
theorem chiralFloquetMatrix_half_sub_zero {q : ℕ} (hq : 2 ≤ q) (p : ℤ) (θ : ℝ) (ℓ : ℤ) :
    chiralFloquetMatrix q p θ (1 / (2 * (q : ℝ))) ℓ - chiralFloquetMatrix q p θ 0 ℓ =
      cornerMatrix q (-2 * chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (q : ℤ) - 1)) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have h1q : (1 : ℕ) ≠ q := by omega
  have he0 : e2pi ((q : ℝ) * 0) = 1 := by simp [e2pi]
  have he0' : e2pi (-((q : ℝ) * 0)) = 1 := by simp [e2pi]
  have he_half : e2pi ((q : ℝ) * (1 / (2 * (q : ℝ)))) = -1 := by
    unfold e2pi
    have harg : (2 * Real.pi * ((q : ℝ) * (1 / (2 * (q : ℝ)))) : ℝ) * I = Real.pi * I := by
      have : 2 * Real.pi * ((q : ℝ) * (1 / (2 * (q : ℝ)))) = Real.pi := by
        field_simp [hq0]
      rw [this]
    rw [harg, Complex.exp_pi_mul_I]
  have he_neg_half : e2pi (-((q : ℝ) * (1 / (2 * (q : ℝ))))) = -1 := by
    rw [e2pi_neg, he_half, star_neg, star_one]
  ext i j
  simp only [Matrix.sub_apply, chiralFloquetMatrix, cornerMatrix, Matrix.of_apply,
    he0, he0', he_half, he_neg_half]
  push_cast
  by_cases h1 : (i : ℕ) = 0 ∧ (j : ℕ) + 1 = q
  · simp only [h1, h1q, and_self, false_and, ↓reduceIte]; ring
  · by_cases h2 : (i : ℕ) + 1 = q ∧ (j : ℕ) = 0
    · simp only [h2, h1q, and_self, and_false, ↓reduceIte]; ring
    · simp only [h1, h2, ↓reduceIte]; ring

/-- Sum of absolute eigenvalues of `cornerMatrix q c` (`q ≥ 2`) is `2 * |c|`, proved via
`C³ = c² C` (so every eigenvalue satisfies `|c| * |γ| = γ²`) and `tr(C²) = 2 c²`. -/
theorem sum_abs_eigenvalues_cornerMatrix {q : ℕ} (hq : 2 ≤ q) (c : ℝ) :
    ∑ j : Fin (Fintype.card (Fin q)),
      |(isHermitian_cornerMatrix q c).eigenvalues₀ j| ≤ 2 * |c| := by
  set C := cornerMatrix q c
  set hC := isHermitian_cornerMatrix q c
  have h1q : (1 : ℕ) ≠ q := by omega
  have hC2 : C * C = Matrix.diagonal fun i : Fin q =>
      if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = q then ((c ^ 2 : ℝ) : ℂ) else 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, C, cornerMatrix, Matrix.of_apply]
    by_cases hi0 : (i : ℕ) = 0
    · have hiq : (i : ℕ) + 1 ≠ q := by omega
      let kLast : Fin q := ⟨q - 1, by omega⟩
      have hterm : ∀ k : Fin q,
          ((if (i : ℕ) = 0 ∧ (k : ℕ) + 1 = q then (c : ℂ) else 0) +
            if (i : ℕ) + 1 = q ∧ (k : ℕ) = 0 then (c : ℂ) else 0) *
          ((if (k : ℕ) = 0 ∧ (j : ℕ) + 1 = q then (c : ℂ) else 0) +
            if (k : ℕ) + 1 = q ∧ (j : ℕ) = 0 then (c : ℂ) else 0) =
          if k = kLast then (if (j : ℕ) = 0 then ((c ^ 2 : ℝ) : ℂ) else 0) else 0 := by
        intro k
        by_cases hk : k = kLast
        · subst hk
          have hk1 : (kLast : ℕ) + 1 = q := by dsimp [kLast]; omega
          have hk0 : (kLast : ℕ) ≠ 0 := by dsimp [kLast]; omega
          simp only [hi0, h1q, hk1, hk0, true_and, false_and, ↓reduceIte, add_zero, zero_add]
          split_ifs <;> push_cast <;> ring
        · have hk1 : (k : ℕ) + 1 ≠ q := by
            intro heq; apply hk; ext; dsimp [kLast]; omega
          simp only [hi0, h1q, hk, hk1, false_and, and_false, ↓reduceIte, add_zero, zero_mul]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hij : i = j
      · subst hij; simp [hi0]
      · have hj0 : (j : ℕ) ≠ 0 := fun h => hij (Fin.ext (hi0.trans h.symm))
        simp [hij, hj0]
    · by_cases hiq : (i : ℕ) + 1 = q
      · let kZero : Fin q := ⟨0, by omega⟩
        have hterm : ∀ k : Fin q,
            ((if (i : ℕ) = 0 ∧ (k : ℕ) + 1 = q then (c : ℂ) else 0) +
              if (i : ℕ) + 1 = q ∧ (k : ℕ) = 0 then (c : ℂ) else 0) *
            ((if (k : ℕ) = 0 ∧ (j : ℕ) + 1 = q then (c : ℂ) else 0) +
              if (k : ℕ) + 1 = q ∧ (j : ℕ) = 0 then (c : ℂ) else 0) =
            if k = kZero then (if (j : ℕ) + 1 = q then ((c ^ 2 : ℝ) : ℂ) else 0) else 0 := by
          intro k
          by_cases hk : k = kZero
          · subst hk
            have hk0 : (kZero : ℕ) = 0 := rfl
            have hk1 : (kZero : ℕ) + 1 ≠ q := by dsimp [kZero]; omega
            simp only [hi0, hiq, h1q, hk0, true_and, false_and, ↓reduceIte, add_zero, zero_add]
            split_ifs <;> push_cast <;> ring
          · have hk0 : (k : ℕ) ≠ 0 := by
              intro heq; apply hk; ext; exact heq
            simp only [hi0, hiq, hk, hk0, false_and, and_false, ↓reduceIte, add_zero, zero_mul]
        simp_rw [hterm]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases hij : i = j
        · subst hij; simp [hiq]
        · have hjq : (j : ℕ) + 1 ≠ q := fun h => hij (Fin.ext (by omega))
          simp [hij, hjq]
      · simp [hi0, hiq]
  have hC3 : C * C * C = ((c ^ 2 : ℝ) : ℂ) • C := by
    rw [hC2]
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, C, cornerMatrix,
      Matrix.of_apply]
    by_cases hi0 : (i : ℕ) = 0
    · simp [hi0, mul_add]
    · by_cases hiq : (i : ℕ) + 1 = q
      · simp [hiq, mul_add]
      · simp [hi0, hiq]
  -- Every eigenvalue `γ = hC.eigenvalues₀ j` satisfies `γ ^ 3 = c ^ 2 * γ`, hence `|c| * |γ| = γ²`
  let e : Fin (Fintype.card (Fin q)) ≃ Fin q :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin q)))
  have heig_e : ∀ j : Fin (Fintype.card (Fin q)), hC.eigenvalues (e j) = hC.eigenvalues₀ j := by
    intro j; simp [Matrix.IsHermitian.eigenvalues, e]
  have heig_rel : ∀ j : Fin (Fintype.card (Fin q)),
      |c| * |hC.eigenvalues₀ j| = (hC.eigenvalues₀ j) ^ 2 := by
    intro j
    set idx : Fin q := e j
    have hv_ne : (hC.eigenvectorBasis idx : EuclideanSpace ℂ (Fin q)) ≠ 0 :=
      hC.eigenvectorBasis.orthonormal.ne_zero idx
    have hv_eig : C *ᵥ (hC.eigenvectorBasis idx : Fin q → ℂ) =
        (hC.eigenvalues₀ j : ℂ) • (hC.eigenvectorBasis idx : Fin q → ℂ) := by
      have h := hC.mulVec_eigenvectorBasis idx
      rw [heig_e j] at h
      simpa [Complex.real_smul] using h
    have hv3 : (C * C * C) *ᵥ (hC.eigenvectorBasis idx : Fin q → ℂ) =
        ((hC.eigenvalues₀ j : ℂ) ^ 3) • (hC.eigenvectorBasis idx : Fin q → ℂ) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv_eig,
        Matrix.mulVec_smul, hv_eig, smul_smul, Matrix.mulVec_smul, hv_eig, smul_smul]
      congr 1; ring
    have hv3' : (C * C * C) *ᵥ (hC.eigenvectorBasis idx : Fin q → ℂ) =
        (((c ^ 2 : ℝ) : ℂ) * (hC.eigenvalues₀ j : ℂ)) • (hC.eigenvectorBasis idx : Fin q → ℂ) := by
      rw [hC3, Matrix.smul_mulVec, hv_eig, smul_smul]
    have hEq : ((hC.eigenvalues₀ j : ℂ) ^ 3 - ((c ^ 2 : ℝ) : ℂ) * (hC.eigenvalues₀ j : ℂ)) •
        (hC.eigenvectorBasis idx : Fin q → ℂ) = 0 := by
      rw [sub_smul, ← hv3, ← hv3', sub_self]
    have hcoeffC :
        (hC.eigenvalues₀ j : ℂ) ^ 3 - ((c ^ 2 : ℝ) : ℂ) * (hC.eigenvalues₀ j : ℂ) = 0 := by
      by_contra hne
      apply hv_ne
      ext k
      have hk := congrFun hEq k
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
      exact (mul_eq_zero.mp hk).resolve_left hne
    have hcoeffR : (hC.eigenvalues₀ j) ^ 3 - c ^ 2 * (hC.eigenvalues₀ j) = 0 := by
      exact_mod_cast hcoeffC
    have hfac : hC.eigenvalues₀ j * ((hC.eigenvalues₀ j) ^ 2 - c ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | hsq
    · simp [h0]
    · have habs_sq : |hC.eigenvalues₀ j| ^ 2 = |c| ^ 2 := by
        rw [sq_abs, sq_abs]; linarith
      have habs : |hC.eigenvalues₀ j| = |c| := by
        nlinarith [abs_nonneg (hC.eigenvalues₀ j), abs_nonneg c]
      rw [← habs, ← sq, sq_abs]
  -- Trace of `C * C` equals `∑ j, (hC.eigenvalues₀ j) ^ 2` AND equals `2 * c ^ 2`
  have htr1 : (C * C).trace =
      ∑ j : Fin (Fintype.card (Fin q)), ((hC.eigenvalues₀ j : ℝ) : ℂ) ^ 2 := by
    have hU := hC.eigenvectorUnitary.prop
    have hspec : C = (hC.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℂ) *
        Matrix.diagonal (RCLike.ofReal ∘ hC.eigenvalues) *
        star (hC.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℂ) := by
      simpa [Unitary.conjStarAlgAut_apply] using hC.spectral_theorem
    have hsq : C * C = (hC.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℂ) *
        (Matrix.diagonal (RCLike.ofReal ∘ hC.eigenvalues) *
          Matrix.diagonal (RCLike.ofReal ∘ hC.eigenvalues)) *
        star (hC.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℂ) := by
      conv_lhs => rw [hspec]
      simp only [Matrix.mul_assoc]
      have hmid : star (hC.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℂ) *
          (hC.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp hU
      rw [← Matrix.mul_assoc (star (hC.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℂ)), hmid,
        Matrix.one_mul]
    rw [hsq, Matrix.trace_mul_cycle, Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [heig_e j, sq]
  have htr2 : (C * C).trace = ((2 * c ^ 2 : ℝ) : ℂ) := by
    rw [hC2, Matrix.trace_diagonal]
    have hsum : ∑ i : Fin q, (if (i : ℕ) = 0 ∨ (i : ℕ) + 1 = q then ((c ^ 2 : ℝ) : ℂ) else 0) =
        ∑ i ∈ ({⟨0, by omega⟩, ⟨q - 1, by omega⟩} : Finset (Fin q)), ((c ^ 2 : ℝ) : ℂ) := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hsum, Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
    push_cast; ring
  have hsum_sq : ∑ j : Fin (Fintype.card (Fin q)), (hC.eigenvalues₀ j) ^ 2 = 2 * c ^ 2 := by
    have h := htr1.symm.trans htr2
    exact_mod_cast h
  by_cases hc : c = 0
  · subst hc
    have h0 : ∀ j : Fin (Fintype.card (Fin q)), hC.eigenvalues₀ j = 0 := by
      intro j
      have hle : (hC.eigenvalues₀ j) ^ 2 ≤ 0 := by
        have h1 : (hC.eigenvalues₀ j) ^ 2 ≤
            ∑ i : Fin (Fintype.card (Fin q)), (hC.eigenvalues₀ i) ^ 2 :=
          Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ j)
        linarith
      nlinarith [sq_nonneg (hC.eigenvalues₀ j)]
    simp [h0]
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    have hmul : |c| * ∑ j : Fin (Fintype.card (Fin q)), |hC.eigenvalues₀ j| = |c| * (2 * |c|) := by
      rw [Finset.mul_sum]
      simp_rw [heig_rel]
      rw [hsum_sq]
      have : |c| * (2 * |c|) = 2 * |c| ^ 2 := by ring
      rw [this, sq_abs]
    exact le_of_eq (mul_left_cancel₀ hc_pos.ne' hmul)

/-- **Lidskii bound for the chiral Floquet matrix (Jitomirskaya–Konstantinov–Krasovsky, Eq. 23):**
For `q ≥ 2`, the `ℓ¹` displacement between the ordered eigenvalues of `B_{θ, 0, ℓ}` and
`B_{θ, 1/(2q), ℓ}` is at most `4 |b_{ℓ + q - 1}(θ)|`. -/
theorem sum_abs_eigenvalues_chiralFloquet_le {q : ℕ} (hq : 2 ≤ q) (p : ℤ) (θ : ℝ) (ℓ : ℤ) :
    ∑ j : Fin (Fintype.card (Fin q)),
      |(isHermitian_chiralFloquetMatrix q p θ 0 ℓ).eigenvalues₀ j -
        (isHermitian_chiralFloquetMatrix q p θ (1 / (2 * (q : ℝ))) ℓ).eigenvalues₀ j| ≤
      4 * |chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (q : ℤ) - 1)| := by
  have hL := lidskii_inequality
    (isHermitian_chiralFloquetMatrix q p θ 0 ℓ)
    (isHermitian_chiralFloquetMatrix q p θ (1 / (2 * (q : ℝ))) ℓ)
    (p := 1) le_rfl
  simp only [Real.rpow_one] at hL
  refine hL.trans ?_
  have hdiff := chiralFloquetMatrix_half_sub_zero hq p θ ℓ
  have heig_congr : ∀ {A B : Matrix (Fin q) (Fin q) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian),
      A = B → hA.eigenvalues₀ = hB.eigenvalues₀ := by
    rintro A _ hA hB rfl; rfl
  rw [heig_congr _ (isHermitian_cornerMatrix q
      (-2 * chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (q : ℤ) - 1))) hdiff]
  have hbd := sum_abs_eigenvalues_cornerMatrix hq
    (-2 * chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (q : ℤ) - 1))
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hbd
  linarith

/-- For `ℓ = 1 - q`, `ℓ + q - 1 = 0`, so `|b_{ℓ + q - 1}(θ)| = 2 |sin(2π θ)| ≤ 4 π |θ|`. -/
theorem sum_abs_eigenvalues_chiralFloquet_shift_le {q : ℕ} (hq : 2 ≤ q) (p : ℤ) (θ : ℝ) :
    ∑ j : Fin (Fintype.card (Fin q)),
      |(isHermitian_chiralFloquetMatrix q p θ 0 (1 - (q : ℤ))).eigenvalues₀ j -
        (isHermitian_chiralFloquetMatrix q p θ (1 / (2 * (q : ℝ)))
          (1 - (q : ℤ))).eigenvalues₀ j| ≤
      16 * Real.pi * |θ| := by
  have h1 := sum_abs_eigenvalues_chiralFloquet_le hq p θ (1 - (q : ℤ))
  have h0 : (1 - (q : ℤ)) + (q : ℤ) - 1 = 0 := by ring
  rw [h0] at h1
  unfold chiralHopping at h1
  simp only [Int.cast_zero, zero_mul, add_zero, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
  have hsin : |Real.sin (2 * Real.pi * θ)| ≤ 2 * Real.pi * |θ| := by
    calc |Real.sin (2 * Real.pi * θ)|
        ≤ |2 * Real.pi * θ| := Real.abs_sin_le_abs
      _ = 2 * Real.pi * |θ| := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  linarith

/-- **5-line interval-sweep lemma:** If `f : ℝ → ℝ` is continuous and injective on `Set.Icc a b`
(`a ≤ b`), then `f '' Set.Icc a b = Set.uIcc (f a) (f b)`. -/
theorem image_Icc_eq_uIcc_of_continuousOn_injOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hinj : Set.InjOn f (Set.Icc a b)) :
    f '' Set.Icc a b = Set.uIcc (f a) (f b) := by
  have hmono : StrictMonoOn f (Set.Icc a b) ∨ StrictAntiOn f (Set.Icc a b) :=
    hcont.strictMonoOn_of_injOn_Icc' hab hinj
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hmono with hm | ha
    · have hlo : f a ≤ f x := hm.monotoneOn (Set.left_mem_Icc.mpr hab) hx hx.1
      have hhi : f x ≤ f b := hm.monotoneOn hx (Set.right_mem_Icc.mpr hab) hx.2
      exact ⟨(min_le_left _ _).trans hlo, hhi.trans (le_max_right _ _)⟩
    · have hlo : f b ≤ f x := ha.antitoneOn hx (Set.right_mem_Icc.mpr hab) hx.2
      have hhi : f x ≤ f a := ha.antitoneOn (Set.left_mem_Icc.mpr hab) hx hx.1
      exact ⟨(min_le_right _ _).trans hlo, hhi.trans (le_max_left _ _)⟩
  · intro hy
    have hcont' : ContinuousOn f (Set.uIcc a b) := by rwa [Set.uIcc_of_le hab]
    have hy' := intermediate_value_uIcc hcont' hy
    rwa [Set.uIcc_of_le hab] at hy'

end ChiralFloquetMatrix

section ChiralChambersFormula

open MathlibExt.Analysis.AlmostMathieu

/-- Uniform-bond gauge chiral Floquet matrix (`e^{±2πiκ}` on every bond of `ℤ / qℤ`). -/
noncomputable def chiralFloquetUniform (q p : ℕ) [NeZero q] (θ κ : ℝ) :
    Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun j k =>
    (if k = j + 1 then
        e2pi κ * (chiralHopping ((p : ℝ) / (q : ℝ)) θ ((j : ℕ) : ℤ) : ℂ) else 0) +
    (if k = j - 1 then
        e2pi (-κ) * (chiralHopping ((p : ℝ) / (q : ℝ)) θ (((j - 1 : Fin q) : ℕ) : ℤ) : ℂ) else 0)

/-- Symbolic uniform-bond chiral Floquet matrix in rotated Laurent coordinates
`u = e^{2πi(θ + κ)}` (exponent `(1, 0)`) and `v = e^{2πi(θ - κ)}` (exponent `(0, 1)`). -/
noncomputable def chiralFloquetSym (q p : ℕ) [NeZero q] : Matrix (Fin q) (Fin q) Laurent2 :=
  Matrix.of fun j k =>
    (if k = j + 1 then
        AddMonoidAlgebra.single (1, 0) ((-I) * rootPow p q j) +
          AddMonoidAlgebra.single (0, -1) (I * (rootPow p q j)⁻¹)
      else 0) +
    (if k = j - 1 then
        AddMonoidAlgebra.single (0, 1) ((-I) * rootPow p q (j - 1 : Fin q)) +
          AddMonoidAlgebra.single (-1, 0) (I * (rootPow p q (j - 1 : Fin q))⁻¹)
      else 0)

/-- Symbolic characteristic matrix `E I - chiralFloquetSym q p` in `Laurent2`. -/
noncomputable def chiralCharSym (q p : ℕ) [NeZero q] (E : ℂ) : Matrix (Fin q) (Fin q) Laurent2 :=
  Matrix.diagonal (fun _ => AddMonoidAlgebra.single 0 E) - chiralFloquetSym q p

private theorem fin_eq_add_one_iff {q : ℕ} [NeZero q] (hq : 3 ≤ q) (i j : Fin q) :
    j = i + 1 ↔ (j : ℕ) = (i : ℕ) + 1 ∨ ((i : ℕ) + 1 = q ∧ (j : ℕ) = 0) := by
  rw [Fin.ext_iff, Fin.val_add, Fin.val_one']
  have h1 : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1]
  by_cases hi : (i : ℕ) + 1 < q
  · rw [Nat.mod_eq_of_lt hi]; omega
  · have hiq : (i : ℕ) + 1 = q := by omega
    rw [hiq, Nat.mod_self]; omega

private theorem fin_eq_sub_one_iff {q : ℕ} [NeZero q] (hq : 3 ≤ q) (i j : Fin q) :
    j = i - 1 ↔ (i : ℕ) = (j : ℕ) + 1 ∨ ((i : ℕ) = 0 ∧ (j : ℕ) + 1 = q) := by
  rw [eq_sub_iff_add_eq, eq_comm, fin_eq_add_one_iff hq j i]
  tauto

private theorem fin_val_sub_one {q : ℕ} [NeZero q] (hq : 3 ≤ q) (i : Fin q) :
    ((i - 1 : Fin q) : ℕ) = if (i : ℕ) = 0 then q - 1 else (i : ℕ) - 1 := by
  have h := (fin_eq_sub_one_iff hq i (i - 1)).mp rfl
  split_ifs with hi <;> omega

private theorem fin_add_one_ne_sub_one {q : ℕ} [NeZero q] (hq : 3 ≤ q) (i : Fin q) :
    i + 1 ≠ i - 1 := by
  intro h
  have h1 := (fin_eq_add_one_iff hq i (i + 1)).mp rfl
  have h2 := (fin_eq_sub_one_iff hq i (i + 1)).mp h
  omega

private theorem fin_ne_add_one {q : ℕ} [NeZero q] (hq : 3 ≤ q) (i : Fin q) : i ≠ i + 1 := by
  intro h
  have h1 := (fin_eq_add_one_iff hq i i).mp h
  omega

private theorem fin_ne_sub_one {q : ℕ} [NeZero q] (hq : 3 ≤ q) (i : Fin q) : i ≠ i - 1 := by
  intro h
  have h1 := (fin_eq_sub_one_iff hq i i).mp h
  omega

/-- Shifting `ℓ` in `chiralFloquetMatrix` is identical to shifting the phase `θ`. -/
theorem chiralFloquetMatrix_shift_eq (q : ℕ) (p : ℤ) (θ κ : ℝ) (ℓ : ℤ) :
    chiralFloquetMatrix q p θ κ ℓ =
      chiralFloquetMatrix q p (θ + (ℓ : ℝ) * ((p : ℝ) / (q : ℝ))) κ 0 := by
  ext i j
  have hhop : ∀ n : ℤ,
      chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + n) =
        chiralHopping ((p : ℝ) / (q : ℝ)) (θ + (ℓ : ℝ) * ((p : ℝ) / (q : ℝ))) n := fun n => by
    unfold chiralHopping
    congr 2
    push_cast
    ring
  have hhop' : chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (q : ℤ) - 1) =
      chiralHopping ((p : ℝ) / (q : ℝ)) (θ + (ℓ : ℝ) * ((p : ℝ) / (q : ℝ))) (0 + (q : ℤ) - 1) := by
    have : ℓ + (q : ℤ) - 1 = ℓ + ((q : ℤ) - 1) := by ring
    rw [this, hhop]
    congr 1; ring
  simp only [chiralFloquetMatrix, Matrix.of_apply, zero_add]
  rw [hhop, hhop, show ℓ + (q : ℤ) - 1 = ℓ + ((q : ℤ) - 1) by ring, hhop]

/-- Diagonal gauge equivalence between corner-phase `chiralFloquetMatrix` (`ℓ = 0`) and
uniform-bond `chiralFloquetUniform` for `q ≥ 3`. -/
theorem det_chiralFloquetMatrix_zero_eq_uniform {q p : ℕ} [NeZero q] (hq : 3 ≤ q)
    (θ κ : ℝ) (E : ℂ) :
    (E • (1 : Matrix (Fin q) (Fin q) ℂ) - chiralFloquetMatrix q (p : ℤ) θ κ 0).det =
      (E • (1 : Matrix (Fin q) (Fin q) ℂ) - chiralFloquetUniform q p θ κ).det := by
  set d : Fin q → ℂ := fun j => e2pi (-(((j : ℕ) : ℝ) * κ))
  set d' : Fin q → ℂ := fun j => e2pi (((j : ℕ) : ℝ) * κ)
  have hconj : Matrix.diagonal d *
      (E • (1 : Matrix (Fin q) (Fin q) ℂ) - chiralFloquetMatrix q (p : ℤ) θ κ 0) *
      Matrix.diagonal d' =
      E • (1 : Matrix (Fin q) (Fin q) ℂ) - chiralFloquetUniform q p θ κ := by
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, chiralFloquetMatrix, chiralFloquetUniform, Matrix.of_apply,
      zero_add, Int.cast_natCast, d, d']
    have hdiag : e2pi (-(((i : ℕ) : ℝ) * κ)) * (E * if i = j then 1 else 0) *
        e2pi (((j : ℕ) : ℝ) * κ) = E * if i = j then 1 else 0 := by
      split_ifs with h
      · subst h
        rw [mul_one, mul_comm (e2pi _), mul_assoc, ← e2pi_add, neg_add_cancel,
          show e2pi 0 = 1 by simp [e2pi], mul_one]
      · simp
    rw [mul_sub, sub_mul, hdiag]
    congr 1
    have hup := fin_eq_add_one_iff hq i j
    have hdn := fin_eq_sub_one_iff hq i j
    have hval := fin_val_sub_one hq i
    by_cases h1 : (j : ℕ) = (i : ℕ) + 1
    · have hj_up : j = i + 1 := hup.mpr (Or.inl h1)
      have hj_dn : j ≠ i - 1 := fun h => fin_add_one_ne_sub_one hq i (hj_up.symm.trans h)
      have h2 : ¬((i : ℕ) = (j : ℕ) + 1) := by omega
      have h3 : ¬((i : ℕ) = 0 ∧ (j : ℕ) + 1 = q) := by omega
      have h4 : ¬((i : ℕ) + 1 = q ∧ (j : ℕ) = 0) := by omega
      simp only [eq_true h1, eq_false h2, eq_false h3, eq_false h4, eq_true hj_up, eq_false hj_dn,
        ↓reduceIte, add_zero]
      rw [mul_comm (e2pi (-(((i : ℕ) : ℝ) * κ))), mul_assoc, ← e2pi_add]
      have harg : -(((i : ℕ) : ℝ) * κ) + ((j : ℕ) : ℝ) * κ = κ := by rw [h1]; push_cast; ring
      rw [harg, mul_comm]
    · by_cases h2 : (i : ℕ) = (j : ℕ) + 1
      · have hj_dn : j = i - 1 := hdn.mpr (Or.inl h2)
        have hj_up : j ≠ i + 1 := fun h => fin_add_one_ne_sub_one hq i (h.symm.trans hj_dn)
        have h3 : ¬((i : ℕ) = 0 ∧ (j : ℕ) + 1 = q) := by omega
        have h4 : ¬((i : ℕ) + 1 = q ∧ (j : ℕ) = 0) := by omega
        have hi_sub : (((i - 1 : Fin q) : ℕ) : ℤ) = ((j : ℕ) : ℤ) := by
          have hi0 : (i : ℕ) ≠ 0 := by omega
          simp only [hval, hi0, ↓reduceIte]; omega
        simp only [eq_false h1, eq_true h2, eq_false h3, eq_false h4, eq_false hj_up, eq_true hj_dn,
          hi_sub, ↓reduceIte, add_zero, zero_add]
        rw [mul_comm (e2pi (-(((i : ℕ) : ℝ) * κ))), mul_assoc, ← e2pi_add]
        have harg : -(((i : ℕ) : ℝ) * κ) + ((j : ℕ) : ℝ) * κ = -κ := by rw [h2]; push_cast; ring
        rw [harg, mul_comm]
      · by_cases h3 : (i : ℕ) = 0 ∧ (j : ℕ) + 1 = q
        · have hj_dn : j = i - 1 := hdn.mpr (Or.inr h3)
          have hj_up : j ≠ i + 1 := fun h => fin_add_one_ne_sub_one hq i (h.symm.trans hj_dn)
          have h4 : ¬((i : ℕ) + 1 = q ∧ (j : ℕ) = 0) := by omega
          have hi_sub : (((i - 1 : Fin q) : ℕ) : ℤ) = (q : ℤ) - 1 := by
            simp only [hval, h3.1, ↓reduceIte]; omega
          simp only [eq_false h1, eq_false h2, eq_true h3, eq_false h4, eq_false hj_up,
            eq_true hj_dn, hi_sub, ↓reduceIte, add_zero, zero_add]
          rw [show e2pi (-(((i : ℕ) : ℝ) * κ)) *
              (e2pi (-((q : ℝ) * κ)) * (chiralHopping ((p : ℝ) / (q : ℝ)) θ ((q : ℤ) - 1) : ℂ)) *
              e2pi (((j : ℕ) : ℝ) * κ) =
              (e2pi (-(((i : ℕ) : ℝ) * κ)) * e2pi (-((q : ℝ) * κ)) * e2pi (((j : ℕ) : ℝ) * κ)) *
                (chiralHopping ((p : ℝ) / (q : ℝ)) θ ((q : ℤ) - 1) : ℂ) by ring,
            ← e2pi_add, ← e2pi_add]
          congr 2
          have hjq : ((j : ℕ) : ℝ) = (q : ℝ) - 1 := by
            have : (j : ℕ) = q - 1 := by omega
            rw [this, Nat.cast_sub (by omega), Nat.cast_one]
          rw [h3.1, hjq]; simp; ring
        · by_cases h4 : (i : ℕ) + 1 = q ∧ (j : ℕ) = 0
          · have hj_up : j = i + 1 := hup.mpr (Or.inr h4)
            have hj_dn : j ≠ i - 1 := fun h => fin_add_one_ne_sub_one hq i (hj_up.symm.trans h)
            have hi_val : ((i : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
            simp only [eq_false h1, eq_false h2, eq_false h3, eq_true h4, eq_true hj_up,
              eq_false hj_dn, hi_val, ↓reduceIte, add_zero, zero_add]
            rw [show e2pi (-(((i : ℕ) : ℝ) * κ)) *
                (e2pi ((q : ℝ) * κ) * (chiralHopping ((p : ℝ) / (q : ℝ)) θ ((q : ℤ) - 1) : ℂ)) *
                e2pi (((j : ℕ) : ℝ) * κ) =
                (e2pi (-(((i : ℕ) : ℝ) * κ)) * e2pi ((q : ℝ) * κ) * e2pi (((j : ℕ) : ℝ) * κ)) *
                  (chiralHopping ((p : ℝ) / (q : ℝ)) θ ((q : ℤ) - 1) : ℂ) by ring,
              ← e2pi_add, ← e2pi_add]
            congr 2
            have hiq : ((i : ℕ) : ℝ) = (q : ℝ) - 1 := by
              have : (i : ℕ) = q - 1 := by omega
              rw [this, Nat.cast_sub (by omega), Nat.cast_one]
            rw [h4.2, hiq]; simp; ring
          · have hj_up : j ≠ i + 1 := fun h => by rcases hup.mp h with h' | h' <;> contradiction
            have hj_dn : j ≠ i - 1 := fun h => by rcases hdn.mp h with h' | h' <;> contradiction
            simp only [h1, h2, h3, h4, hj_up, hj_dn, ↓reduceIte, add_zero, mul_zero, zero_mul]
  have hdd : (∏ j : Fin q, d j) * ∏ j : Fin q, d' j = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ => ?_
    simp only [d, d', ← e2pi_add, neg_add_cancel]
    simp [e2pi]
  have hdet := congrArg Matrix.det hconj
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    mul_comm (∏ j, d j), mul_assoc, hdd, mul_one] at hdet
  exact hdet

private theorem two_mul_sin_eq_exp (x : ℝ) :
    ((2 * Real.sin (2 * Real.pi * x) : ℝ) : ℂ) = (-I) * e2pi x + I * e2pi (-x) := by
  unfold e2pi
  have h : ((Real.sin (2 * Real.pi * x) : ℝ) : ℂ) =
      (Complex.exp (-((2 * Real.pi * x : ℝ) : ℂ) * I) -
        Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * I)) * I / 2 := by
    rw [Complex.ofReal_sin, Complex.sin]
  have harg : ((2 * Real.pi * -x : ℝ) : ℂ) * I = -((2 * Real.pi * x : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [harg]
  push_cast at h ⊢
  linear_combination 2 * h

theorem evalAt_chiralFloquetSym_apply (q p : ℕ) [NeZero q] (θ κ : ℝ) (j k : Fin q) :
    evalAt (θ + κ) (θ - κ) (chiralFloquetSym q p j k) = chiralFloquetUniform q p θ κ j k := by
  simp only [chiralFloquetSym, chiralFloquetUniform, Matrix.of_apply, map_add,
    apply_ite (evalAt _ _), map_zero, evalAt_single, expChar_apply, chiralHopping,
    Int.cast_natCast]
  congr 1
  · split_ifs
    · have h1 : rootPow p q j *
          Complex.exp (2 * Real.pi * I * (((1 : ℤ) : ℂ) * ((θ : ℂ) + (κ : ℂ)) +
            ((0 : ℤ) : ℂ) * ((θ : ℂ) - (κ : ℂ)))) =
          e2pi κ * e2pi (θ + ((j : ℕ) : ℝ) * ((p : ℝ) / (q : ℝ))) := by
        rw [rootPow, e2pi, e2pi, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      have h2 : (rootPow p q j)⁻¹ *
          Complex.exp (2 * Real.pi * I * (((0 : ℤ) : ℂ) * ((θ : ℂ) + (κ : ℂ)) +
            ((-1 : ℤ) : ℂ) * ((θ : ℂ) - (κ : ℂ)))) =
          e2pi κ * e2pi (-(θ + ((j : ℕ) : ℝ) * ((p : ℝ) / (q : ℝ)))) := by
        rw [rootPow, ← Complex.exp_neg, e2pi, e2pi, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [mul_assoc (-I), h1, mul_assoc I, h2, two_mul_sin_eq_exp]
      ring
    · rfl
  · split_ifs
    · have h1 : rootPow p q (j - 1 : Fin q) *
          Complex.exp (2 * Real.pi * I * (((0 : ℤ) : ℂ) * ((θ : ℂ) + (κ : ℂ)) +
            ((1 : ℤ) : ℂ) * ((θ : ℂ) - (κ : ℂ)))) =
          e2pi (-κ) * e2pi (θ + (((j - 1 : Fin q) : ℕ) : ℝ) * ((p : ℝ) / (q : ℝ))) := by
        rw [rootPow, e2pi, e2pi, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      have h2 : (rootPow p q (j - 1 : Fin q))⁻¹ *
          Complex.exp (2 * Real.pi * I * (((-1 : ℤ) : ℂ) * ((θ : ℂ) + (κ : ℂ)) +
            ((0 : ℤ) : ℂ) * ((θ : ℂ) - (κ : ℂ)))) =
          e2pi (-κ) * e2pi (-(θ + (((j - 1 : Fin q) : ℕ) : ℝ) * ((p : ℝ) / (q : ℝ)))) := by
        rw [rootPow, ← Complex.exp_neg, e2pi, e2pi, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [mul_assoc (-I), h1, mul_assoc I, h2, two_mul_sin_eq_exp]
      ring
    · rfl

theorem det_chiralFloquetUniform_eq_evalAt (q p : ℕ) [NeZero q] (θ κ : ℝ) (E : ℂ) :
    (E • (1 : Matrix (Fin q) (Fin q) ℂ) - chiralFloquetUniform q p θ κ).det =
      evalAt (θ + κ) (θ - κ) (chiralCharSym q p E).det := by
  have hM : (evalAt (θ + κ) (θ - κ)).mapMatrix (chiralCharSym q p E) =
      E • (1 : Matrix (Fin q) (Fin q) ℂ) - chiralFloquetUniform q p θ κ := by
    ext j k
    simp only [chiralCharSym, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
      map_sub, evalAt_chiralFloquetSym_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.diagonal_apply, apply_ite (evalAt _ _), map_zero, evalAt_single]
    split_ifs <;> simp
  rw [← hM, AlgHom.map_det]

/-- The character `(a, b) ↦ exp(2πi p(a + b)/q)` corresponding to `θ ↦ θ + p/q`. -/
noncomputable def chiralZChar (q p : ℕ) : Multiplicative (ℤ × ℤ) →* ℂ :=
  expChar ((p : ℂ) / q) ((p : ℂ) / q)

/-- The character `(a, b) ↦ exp(2πi (b - a)/q)` corresponding to `κ ↦ κ - 1/q`. -/
noncomputable def chiralWChar (q : ℕ) : Multiplicative (ℤ × ℤ) →* ℂ :=
  expChar (-1 / (q : ℂ)) (1 / (q : ℂ))

private theorem chiralZChar_values (q p : ℕ) :
    chiralZChar q p (Multiplicative.ofAdd 0) = 1 ∧
      chiralZChar q p (Multiplicative.ofAdd (1, 0)) = rootPow p q 1 ∧
      chiralZChar q p (Multiplicative.ofAdd (0, 1)) = rootPow p q 1 ∧
      chiralZChar q p (Multiplicative.ofAdd (-1, 0)) = (rootPow p q 1)⁻¹ ∧
      chiralZChar q p (Multiplicative.ofAdd (0, -1)) = (rootPow p q 1)⁻¹ := by
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · rw [chiralZChar, expChar_apply, rootPow]; congr 1; simp
  · rw [chiralZChar, expChar_apply, rootPow]; congr 1; simp
  · rw [chiralZChar, expChar_apply, rootPow, ← Complex.exp_neg]; congr 1; simp
  · rw [chiralZChar, expChar_apply, rootPow, ← Complex.exp_neg]; congr 1; simp

private theorem chiralWChar_values (q : ℕ) :
    chiralWChar q (Multiplicative.ofAdd 0) = 1 ∧
      chiralWChar q (Multiplicative.ofAdd (1, 0)) = (rootPow 1 q 1)⁻¹ ∧
      chiralWChar q (Multiplicative.ofAdd (0, -1)) = (rootPow 1 q 1)⁻¹ ∧
      chiralWChar q (Multiplicative.ofAdd (0, 1)) = rootPow 1 q 1 ∧
      chiralWChar q (Multiplicative.ofAdd (-1, 0)) = rootPow 1 q 1 := by
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · rw [chiralWChar, expChar_apply, rootPow, ← Complex.exp_neg]; congr 1; simp; ring
  · rw [chiralWChar, expChar_apply, rootPow, ← Complex.exp_neg]; congr 1; simp
  · rw [chiralWChar, expChar_apply, rootPow]; congr 1; simp
  · rw [chiralWChar, expChar_apply, rootPow]; congr 1; simp; ring

theorem twist_chiralZChar_det (q p : ℕ) [NeZero q] (E : ℂ) :
    twist (chiralZChar q p) (chiralCharSym q p E).det = (chiralCharSym q p E).det := by
  obtain ⟨e0, e10, e01, em10, e0m1⟩ := chiralZChar_values q p
  have hM : (twist (chiralZChar q p)).mapMatrix (chiralCharSym q p E) =
      (chiralCharSym q p E).submatrix (Equiv.addRight 1) (Equiv.addRight 1) := by
    refine Matrix.ext fun j k => ?_
    have hsub : (k + 1 = j) ↔ (k = j - 1) := eq_sub_iff_add_eq.symm
    have hadd : (k + 1 = j + 1 + 1) ↔ (k = j + 1) :=
      ⟨fun h => add_right_cancel h, fun h => by rw [h]⟩
    have hdiag : (j + 1 = k + 1) ↔ (j = k) :=
      ⟨fun h => add_right_cancel h, fun h => by rw [h]⟩
    have hj_sub : rootPow p q j = rootPow p q (j - 1 : Fin q) * rootPow p q 1 := by
      have := rootPow_fin_add_one p (j - 1 : Fin q)
      simpa [sub_add_cancel] using this
    simp only [chiralCharSym, chiralFloquetSym, Matrix.submatrix_apply, Equiv.coe_addRight,
      AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.of_apply,
      Matrix.diagonal_apply, map_sub, map_add, apply_ite (twist _), map_zero, twist_single,
      add_sub_cancel_right, hsub, hadd, hdiag, e0, e10, e01, em10, e0m1, one_mul,
      rootPow_fin_add_one, mul_inv]
    congr 1
    congr 1
    · split_ifs
      · congr 1 <;> [congr 1; congr 1] <;> ring
      · rfl
    · split_ifs
      · rw [hj_sub, mul_inv]
        congr 1 <;> [congr 1; congr 1] <;> ring
      · rfl
  rw [AlgHom.map_det, hM, Matrix.det_submatrix_equiv_self]

theorem twist_chiralWChar_det (q p : ℕ) [NeZero q] (E : ℂ) :
    twist (chiralWChar q) (chiralCharSym q p E).det = (chiralCharSym q p E).det := by
  obtain ⟨e0, e10, e0m1, e01, em10⟩ := chiralWChar_values q
  set d : Fin q → Laurent2 := fun j => AddMonoidAlgebra.single 0 (rootPow 1 q j)
  set d' : Fin q → Laurent2 := fun j => AddMonoidAlgebra.single 0 (rootPow 1 q j)⁻¹
  have hup : ∀ {j k : Fin q}, k = j + 1 →
      rootPow 1 q j * (rootPow 1 q k)⁻¹ = (rootPow 1 q 1)⁻¹ := by
    intro j k h; subst h
    rw [rootPow_fin_add_one, mul_inv, ← mul_assoc, mul_inv_cancel₀ (rootPow_ne_zero _ _ _), one_mul]
  have hdn : ∀ {j k : Fin q}, k = j - 1 →
      rootPow 1 q j * (rootPow 1 q k)⁻¹ = rootPow 1 q 1 := by
    intro j k h; rw [eq_sub_iff_add_eq] at h; subst h
    rw [rootPow_fin_add_one, mul_comm (rootPow 1 q k), mul_assoc,
      mul_inv_cancel₀ (rootPow_ne_zero _ _ _), mul_one]
  have hM : (twist (chiralWChar q)).mapMatrix (chiralCharSym q p E) =
      Matrix.diagonal d * chiralCharSym q p E * Matrix.diagonal d' := by
    refine Matrix.ext fun j k => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, AlgHom.mapMatrix_apply, Matrix.map_apply,
      mul_comm _ (d' k), single_zero_mul, single_zero_mul, smul_smul, mul_comm]
    simp only [chiralCharSym, chiralFloquetSym, Matrix.sub_apply, Matrix.of_apply,
      Matrix.diagonal_apply, map_sub, map_add, smul_sub, smul_add]
    congr 1
    · split_ifs with h
      · subst h; simp [twist_single, mul_inv_cancel₀ (rootPow_ne_zero _ _ _)]
      · simp
    · congr 1
      · split_ifs with h
        · simp [twist_single, e10, e0m1, hup h]
        · simp
      · split_ifs with h
        · simp [twist_single, e01, em10, hdn h]
        · simp
  have hdd : (∏ j, d j) * ∏ j, d' j = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ => ?_
    simp only [d, d', AddMonoidAlgebra.single_mul_single, add_zero,
      mul_inv_cancel₀ (rootPow_ne_zero _ _ _)]
    rfl
  rw [AlgHom.map_det, hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_diagonal, mul_comm (∏ j, d j), mul_assoc, hdd, mul_one]

theorem dvd_of_coeff_chiralDet_ne_zero {q p : ℕ} [NeZero q] (hodd : Odd q) (hpq : p.Coprime q)
    (E : ℂ) {a b : ℤ} (hx : (chiralCharSym q p E).det.coeff (a, b) ≠ 0) :
    (q : ℤ) ∣ a ∧ (q : ℤ) ∣ b := by
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have h2πI : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hsum_dvd : (q : ℤ) ∣ a + b := by
    have h := congrArg (fun f : Laurent2 => f.coeff (a, b)) (twist_chiralZChar_det q p E)
    simp only [coeff_twist] at h
    have h1 : chiralZChar q p (Multiplicative.ofAdd (a, b)) = 1 :=
      mul_right_cancel₀ hx (h.trans (one_mul _).symm)
    rw [chiralZChar, expChar_apply, Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    rw [mul_comm (n : ℂ)] at hn
    have h4 := mul_left_cancel₀ h2πI hn
    have h5 : (a + b) * (p : ℤ) = (q : ℤ) * n := by
      have h4' : ((a : ℂ) + (b : ℂ)) * (p : ℂ) = (q : ℂ) * (n : ℂ) := by
        field_simp at h4; linear_combination h4
      exact_mod_cast h4'
    exact (Nat.isCoprime_iff_coprime.2 hpq.symm).dvd_of_dvd_mul_right ⟨n, h5⟩
  have hdiff_dvd : (q : ℤ) ∣ b - a := by
    have h := congrArg (fun f : Laurent2 => f.coeff (a, b)) (twist_chiralWChar_det q p E)
    simp only [coeff_twist] at h
    have h1 : chiralWChar q (Multiplicative.ofAdd (a, b)) = 1 :=
      mul_right_cancel₀ hx (h.trans (one_mul _).symm)
    rw [chiralWChar, expChar_apply, Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    rw [mul_comm (n : ℂ)] at hn
    have h4 := mul_left_cancel₀ h2πI hn
    have h5 : b - a = (q : ℤ) * n := by
      have h4' : (b : ℂ) - (a : ℂ) = (q : ℂ) * (n : ℂ) := by
        field_simp at h4; linear_combination h4
      exact_mod_cast h4'
    exact ⟨n, h5⟩
  have hcop2 : IsCoprime (q : ℤ) 2 := by
    obtain ⟨m, rfl⟩ := hodd
    refine ⟨1, -(m : ℤ), ?_⟩
    push_cast; ring
  have h2a : (q : ℤ) ∣ 2 * a := by
    have hsub := dvd_sub hsum_dvd hdiff_dvd
    simpa [show a + b - (b - a) = 2 * a by ring] using hsub
  have h2b : (q : ℤ) ∣ 2 * b := by
    have hadd := dvd_add hsum_dvd hdiff_dvd
    simpa [show a + b + (b - a) = 2 * b by ring] using hadd
  exact ⟨hcop2.dvd_of_dvd_mul_left h2a, hcop2.dvd_of_dvd_mul_left h2b⟩

private theorem degLE_chiralCharSym_apply {q p : ℕ} [NeZero q] {ℓ : ℤ × ℤ →+ ℤ} {r : ℤ}
    (E : ℂ) (j k : Fin q)
    (hdiag : j = k → ℓ 0 ≤ r)
    (hup : k = j + 1 → ℓ (1, 0) ≤ r ∧ ℓ (0, -1) ≤ r)
    (hdn : k = j - 1 → ℓ (0, 1) ≤ r ∧ ℓ (-1, 0) ≤ r) :
    DegLE ℓ r (chiralCharSym q p E j k) := by
  simp only [chiralCharSym, chiralFloquetSym, Matrix.sub_apply, Matrix.of_apply,
    Matrix.diagonal_apply]
  refine DegLE.sub ?_ (DegLE.add ?_ ?_)
  · split_ifs with h
    · exact degLE_single _ (hdiag h)
    · exact degLE_zero _ _
  · split_ifs with h
    · exact (degLE_single _ (hup h).1).add (degLE_single _ (hup h).2)
    · exact degLE_zero _ _
  · split_ifs with h
    · exact (degLE_single _ (hdn h).1).add (degLE_single _ (hdn h).2)
    · exact degLE_zero _ _

theorem degLE_chiralDet_linForm (q p : ℕ) [NeZero q] (E : ℂ) {s t : ℤ}
    (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    DegLE (linForm s t) q (chiralCharSym q p E).det := by
  have h := degLE_det (ℓ := linForm s t) (r := 1) (chiralCharSym q p E) fun j k =>
    degLE_chiralCharSym_apply E j k
      (fun _ => by simp)
      (fun _ => ⟨by simp only [linForm_apply, mul_one, mul_zero, add_zero]
                    exact (le_abs_self s).trans hs,
                 by simp only [linForm_apply, mul_zero, mul_neg, mul_one, zero_add]
                    exact (neg_le_abs t).trans ht⟩)
      (fun _ => ⟨by simp only [linForm_apply, mul_zero, mul_one, zero_add]
                    exact (le_abs_self t).trans ht,
                 by simp only [linForm_apply, mul_neg, mul_one, mul_zero, add_zero]
                    exact (neg_le_abs s).trans hs⟩)
  simpa using h

theorem coeff_chiralDet_eq_zero_of_notMem {q p : ℕ} [NeZero q] (hodd : Odd q) (hpq : p.Coprime q)
    (E : ℂ) (x : ℤ × ℤ)
    (hx : x ∉ ({(0, 0), ((q : ℤ), 0), (-(q : ℤ), 0), (0, (q : ℤ)), (0, -(q : ℤ))} :
      Finset (ℤ × ℤ))) :
    (chiralCharSym q p E).det.coeff x = 0 := by
  obtain ⟨a, b⟩ := x
  by_contra hne
  obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := dvd_of_coeff_chiralDet_ne_zero hodd hpq E hne
  have hmem : ((q : ℤ) * a', (q : ℤ) * b') ∈ (chiralCharSym q p E).det.coeff.support :=
    Finsupp.mem_support_iff.2 hne
  have h1 := degLE_chiralDet_linForm q p E (s := 1) (t := 1) (by simp) (by simp) _ hmem
  have h2 := degLE_chiralDet_linForm q p E (s := 1) (t := -1) (by simp) (by simp) _ hmem
  have h3 := degLE_chiralDet_linForm q p E (s := -1) (t := 1) (by simp) (by simp) _ hmem
  have h4 := degLE_chiralDet_linForm q p E (s := -1) (t := -1) (by simp) (by simp) _ hmem
  simp only [linForm_apply] at h1 h2 h3 h4
  have hq : (0 : ℤ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hab : |a'| + |b'| ≤ 1 := by
    rcases abs_cases a' with ⟨ha, -⟩ | ⟨ha, -⟩ <;> rcases abs_cases b' with ⟨hb, -⟩ | ⟨hb, -⟩ <;>
      rw [ha, hb] <;> nlinarith
  have hcases : (a' = 0 ∧ b' = 0) ∨ (a' = 1 ∧ b' = 0) ∨ (a' = -1 ∧ b' = 0) ∨
      (a' = 0 ∧ b' = 1) ∨ (a' = 0 ∧ b' = -1) := by
    clear h1 h2 h3 h4
    rcases abs_cases a' with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
      rcases abs_cases b' with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;> omega
  apply hx
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private theorem prod_rootPow_sub_one (q p : ℕ) [NeZero q] :
    ∏ i : Fin q, rootPow p q (i - 1 : Fin q) = (-1) ^ (p * (q - 1)) := by
  have h := (Equiv.subRight (1 : Fin q)).prod_comp (fun i : Fin q => rootPow p q i)
  simpa [Equiv.subRight_apply] using h.trans (prod_rootPow q p)

private theorem neg_one_pow_even_of_odd {q : ℕ} (hodd : Odd q) (k : ℕ) :
    ((-1 : ℂ) ^ (k * (q - 1))) = 1 := by
  obtain ⟨m, rfl⟩ := hodd
  have hev : Even (k * (2 * m + 1 - 1)) := ⟨k * m, by simp only [Nat.add_sub_cancel]; ring⟩
  exact hev.neg_one_pow

private theorem coeff_chiralDet_u_top {q p : ℕ} [NeZero q] (hq : 3 ≤ q) (hodd : Odd q) (E : ℂ) :
    (chiralCharSym q p E).det.coeff ((q : ℤ), 0) = I ^ q := by
  have h := coeff_det_eq (ℓ := linForm 1 0) (chiralCharSym q p E) (Equiv.subRight 1)
    (fun _ => (1, 0)) (fun i => I * rootPow p q (i - 1 : Fin q)) (fun _ => by simp)
    (fun j k => degLE_chiralCharSym_apply E j k (fun _ => by simp)
      (fun _ => ⟨by simp, by simp⟩) (fun _ => ⟨by simp, by simp⟩))
    (fun i j hj => degLE_chiralCharSym_apply E j i (fun _ => by simp)
      (fun h => absurd (eq_sub_of_add_eq h.symm) hj) (fun _ => ⟨by simp, by simp⟩))
    (fun i => by
      have hne1 : i - 1 ≠ i := (fin_ne_sub_one hq i).symm
      have hne2 : i ≠ i - 1 - 1 := fun h => fin_add_one_ne_sub_one hq (i - 1) (by
        rw [sub_add_cancel]; exact h)
      have he : chiralCharSym q p E (Equiv.subRight 1 i) i -
          AddMonoidAlgebra.single (1, 0) (I * rootPow p q (i - 1 : Fin q)) =
          -(AddMonoidAlgebra.single (0, -1) (I * (rootPow p q (i - 1 : Fin q))⁻¹)) := by
        simp only [chiralCharSym, chiralFloquetSym, Equiv.subRight_apply, Matrix.sub_apply,
          Matrix.of_apply, Matrix.diagonal_apply, sub_add_cancel, hne1, hne2, ↓reduceIte,
          zero_sub, add_zero]
        rw [neg_add, sub_eq_add_neg, add_assoc, add_comm (-AddMonoidAlgebra.single (0, -1) _),
          ← add_assoc, ← AddMonoidAlgebra.single_neg, ← AddMonoidAlgebra.single_neg,
          ← AddMonoidAlgebra.single_add]
        have hzero :
            -(-I * rootPow p q (i - 1 : Fin q)) + -(I * rootPow p q (i - 1 : Fin q)) = 0 := by
          ring
        rw [hzero, AddMonoidAlgebra.single_zero, zero_add]
      rw [he]
      exact (degLE_single _ (by simp)).neg)
  have hsum : ∑ _i : Fin q, ((1 : ℤ), (0 : ℤ)) = ((q : ℤ), 0) := by
    simp [Finset.sum_const, Finset.card_univ]
  rw [hsum] at h
  rw [h, subRight_one_eq_finRotate_symm, Equiv.Perm.sign_symm, sign_finRotate,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    prod_rootPow_sub_one]
  push_cast
  have h1 : ((-1 : ℂ) ^ (q - 1)) = 1 := by
    simpa [one_mul] using neg_one_pow_even_of_odd hodd 1
  rw [h1, neg_one_pow_even_of_odd hodd p]
  ring

private theorem coeff_chiralDet_u_bot {q p : ℕ} [NeZero q] (hq : 3 ≤ q) (hodd : Odd q) (E : ℂ) :
    (chiralCharSym q p E).det.coeff (-(q : ℤ), 0) = -(I ^ q) := by
  have h := coeff_det_eq (ℓ := linForm (-1) 0) (chiralCharSym q p E) (Equiv.addRight 1)
    (fun _ => (-1, 0)) (fun i => (-I) * (rootPow p q i)⁻¹) (fun _ => by simp)
    (fun j k => degLE_chiralCharSym_apply E j k (fun _ => by simp)
      (fun _ => ⟨by simp, by simp⟩) (fun _ => ⟨by simp, by simp⟩))
    (fun i j hj => degLE_chiralCharSym_apply E j i (fun _ => by simp)
      (fun _ => ⟨by simp, by simp⟩)
      (fun h => absurd (by rw [h]; exact (sub_add_cancel j 1).symm) hj))
    (fun i => by
      have hne1 : i + 1 ≠ i := (fin_ne_add_one hq i).symm
      have hne2 : i ≠ i + 1 + 1 := fun h => fin_add_one_ne_sub_one hq (i + 1) (by
        rw [add_sub_cancel_right]; exact h.symm)
      have he : chiralCharSym q p E (Equiv.addRight 1 i) i -
          AddMonoidAlgebra.single (-1, 0) ((-I) * (rootPow p q i)⁻¹) =
          -(AddMonoidAlgebra.single (0, 1) ((-I) * rootPow p q i)) := by
        simp only [chiralCharSym, chiralFloquetSym, Equiv.coe_addRight, Matrix.sub_apply,
          Matrix.of_apply, Matrix.diagonal_apply, add_sub_cancel_right, hne1, hne2, ↓reduceIte,
          zero_sub, zero_add]
        rw [neg_add, sub_eq_add_neg, add_assoc]
        simp only [← AddMonoidAlgebra.single_neg]
        rw [← AddMonoidAlgebra.single_add]
        have hzero : -(I * (rootPow p q i)⁻¹) + -(-I * (rootPow p q i)⁻¹) = 0 := by ring
        rw [hzero, AddMonoidAlgebra.single_zero, add_zero]
      rw [he]
      exact (degLE_single _ (by simp)).neg)
  have hsum : ∑ _i : Fin q, ((-1 : ℤ), (0 : ℤ)) = (-(q : ℤ), 0) := by
    simp [Finset.sum_const, Finset.card_univ]
  rw [hsum] at h
  rw [h, addRight_one_eq_finRotate, sign_finRotate,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_inv_distrib, prod_rootPow]
  push_cast
  have h1 : ((-1 : ℂ) ^ (q - 1)) = 1 := by
    simpa [one_mul] using neg_one_pow_even_of_odd hodd 1
  rw [h1, neg_one_pow_even_of_odd hodd p, inv_one, hodd.neg_pow]
  ring

private theorem coeff_chiralDet_v_top {q p : ℕ} [NeZero q] (hq : 3 ≤ q) (hodd : Odd q) (E : ℂ) :
    (chiralCharSym q p E).det.coeff (0, (q : ℤ)) = I ^ q := by
  have h := coeff_det_eq (ℓ := linForm 0 1) (chiralCharSym q p E) (Equiv.addRight 1)
    (fun _ => (0, 1)) (fun i => I * rootPow p q i) (fun _ => by simp)
    (fun j k => degLE_chiralCharSym_apply E j k (fun _ => by simp)
      (fun _ => ⟨by simp, by simp⟩) (fun _ => ⟨by simp, by simp⟩))
    (fun i j hj => degLE_chiralCharSym_apply E j i (fun _ => by simp)
      (fun _ => ⟨by simp, by simp⟩)
      (fun h => absurd (by rw [h]; exact (sub_add_cancel j 1).symm) hj))
    (fun i => by
      have hne1 : i + 1 ≠ i := (fin_ne_add_one hq i).symm
      have hne2 : i ≠ i + 1 + 1 := fun h => fin_add_one_ne_sub_one hq (i + 1) (by
        rw [add_sub_cancel_right]; exact h.symm)
      have he : chiralCharSym q p E (Equiv.addRight 1 i) i -
          AddMonoidAlgebra.single (0, 1) (I * rootPow p q i) =
          -(AddMonoidAlgebra.single (-1, 0) (I * (rootPow p q i)⁻¹)) := by
        simp only [chiralCharSym, chiralFloquetSym, Equiv.coe_addRight, Matrix.sub_apply,
          Matrix.of_apply, Matrix.diagonal_apply, add_sub_cancel_right, hne1, hne2, ↓reduceIte,
          zero_sub, zero_add]
        rw [neg_add, sub_eq_add_neg, add_assoc, add_comm (-AddMonoidAlgebra.single (-1, 0) _),
          ← add_assoc, ← AddMonoidAlgebra.single_neg, ← AddMonoidAlgebra.single_neg,
          ← AddMonoidAlgebra.single_add]
        have hzero : -(-I * rootPow p q i) + -(I * rootPow p q i) = 0 := by ring
        rw [hzero, AddMonoidAlgebra.single_zero, zero_add]
      rw [he]
      exact (degLE_single _ (by simp)).neg)
  have hsum : ∑ _i : Fin q, ((0 : ℤ), (1 : ℤ)) = (0, (q : ℤ)) := by
    simp [Finset.sum_const, Finset.card_univ]
  rw [hsum] at h
  rw [h, addRight_one_eq_finRotate, sign_finRotate,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, prod_rootPow]
  push_cast
  have h1 : ((-1 : ℂ) ^ (q - 1)) = 1 := by
    simpa [one_mul] using neg_one_pow_even_of_odd hodd 1
  rw [h1, neg_one_pow_even_of_odd hodd p]
  ring

private theorem coeff_chiralDet_v_bot {q p : ℕ} [NeZero q] (hq : 3 ≤ q) (hodd : Odd q) (E : ℂ) :
    (chiralCharSym q p E).det.coeff (0, -(q : ℤ)) = -(I ^ q) := by
  have h := coeff_det_eq (ℓ := linForm 0 (-1)) (chiralCharSym q p E) (Equiv.subRight 1)
    (fun _ => (0, -1)) (fun i => (-I) * (rootPow p q (i - 1 : Fin q))⁻¹) (fun _ => by simp)
    (fun j k => degLE_chiralCharSym_apply E j k (fun _ => by simp)
      (fun _ => ⟨by simp, by simp⟩) (fun _ => ⟨by simp, by simp⟩))
    (fun i j hj => degLE_chiralCharSym_apply E j i (fun _ => by simp)
      (fun h => absurd (eq_sub_of_add_eq h.symm) hj) (fun _ => ⟨by simp, by simp⟩))
    (fun i => by
      have hne1 : i - 1 ≠ i := (fin_ne_sub_one hq i).symm
      have hne2 : i ≠ i - 1 - 1 := fun h => fin_add_one_ne_sub_one hq (i - 1) (by
        rw [sub_add_cancel]; exact h)
      have he : chiralCharSym q p E (Equiv.subRight 1 i) i -
          AddMonoidAlgebra.single (0, -1) ((-I) * (rootPow p q (i - 1 : Fin q))⁻¹) =
          -(AddMonoidAlgebra.single (1, 0) ((-I) * rootPow p q (i - 1 : Fin q))) := by
        simp only [chiralCharSym, chiralFloquetSym, Equiv.subRight_apply, Matrix.sub_apply,
          Matrix.of_apply, Matrix.diagonal_apply, sub_add_cancel, hne1, hne2, ↓reduceIte,
          zero_sub, add_zero]
        rw [neg_add, sub_eq_add_neg, add_assoc]
        simp only [← AddMonoidAlgebra.single_neg]
        rw [← AddMonoidAlgebra.single_add]
        have hzero : -(I * (rootPow p q (i - 1 : Fin q))⁻¹) +
            -(-I * (rootPow p q (i - 1 : Fin q))⁻¹) = 0 := by ring
        rw [hzero, AddMonoidAlgebra.single_zero, add_zero]
      rw [he]
      exact (degLE_single _ (by simp)).neg)
  have hsum : ∑ _i : Fin q, ((0 : ℤ), (-1 : ℤ)) = (0, -(q : ℤ)) := by
    simp [Finset.sum_const, Finset.card_univ]
  rw [hsum] at h
  rw [h, subRight_one_eq_finRotate_symm, Equiv.Perm.sign_symm, sign_finRotate,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_inv_distrib, prod_rootPow_sub_one]
  push_cast
  have h1 : ((-1 : ℂ) ^ (q - 1)) = 1 := by
    simpa [one_mul] using neg_one_pow_even_of_odd hodd 1
  rw [h1, neg_one_pow_even_of_odd hodd p, inv_one, hodd.neg_pow]
  ring

/-- **Odd-`q` Chiral Chambers Formula:**
For odd `q ≥ 3` and `p.Coprime q`, the characteristic determinant of `chiralFloquetMatrix`
at shift `ℓ = 1 - q` separates cleanly as
`det(E I - B_{q, p, θ, κ, 1 - q}) = Q̃(E) - 4 (-1)^{(q-1)/2} sin(2π q θ) cos(2π q κ)`
where `Q̃(E) = (chiralCharSym q p E).det.coeff (0, 0)` is independent of both `θ` and `κ`. -/
public theorem det_chiralFloquetMatrix_eq_chiralChambers {q p : ℕ} [NeZero q] (hq : 3 ≤ q)
    (hodd : Odd q) (hpq : p.Coprime q) (θ κ : ℝ) (E : ℂ) :
    (E • (1 : Matrix (Fin q) (Fin q) ℂ) -
        chiralFloquetMatrix q (p : ℤ) θ κ (1 - (q : ℤ))).det =
      (chiralCharSym q p E).det.coeff (0, 0) -
        4 * ((-1 : ℂ) ^ ((q - 1) / 2)) *
          ((Real.sin (2 * Real.pi * (q : ℝ) * θ) *
            Real.cos (2 * Real.pi * (q : ℝ) * κ) : ℝ) : ℂ) := by
  set θ' : ℝ := θ + ((1 - (q : ℤ) : ℤ) : ℝ) * ((p : ℝ) / (q : ℝ))
  rw [chiralFloquetMatrix_shift_eq, det_chiralFloquetMatrix_zero_eq_uniform hq,
    det_chiralFloquetUniform_eq_evalAt]
  set f : Laurent2 := (chiralCharSym q p E).det
  set S : Finset (ℤ × ℤ) :=
    {(0, 0), ((q : ℤ), 0), (-(q : ℤ), 0), (0, (q : ℤ)), (0, -(q : ℤ))}
  have hf_sum : f = ∑ x ∈ S, AddMonoidAlgebra.single x (f.coeff x) := by
    ext x
    rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    by_cases hx : x ∈ S
    · rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [Finsupp.single_eq_of_ne (Ne.symm hy)]
      · intro h; exact absurd hx h
    · rw [Finset.sum_eq_zero]
      · exact coeff_chiralDet_eq_zero_of_notMem hodd hpq E x hx
      · intro y hy
        have hne : x ≠ y := fun h => hx (h ▸ hy)
        exact Finsupp.single_eq_of_ne hne
  have h5 : ∑ x ∈ S, evalAt (θ' + κ) (θ' - κ) (AddMonoidAlgebra.single x (f.coeff x)) =
      f.coeff (0, 0) +
        f.coeff ((q : ℤ), 0) * expChar (θ' + κ) (θ' - κ) (Multiplicative.ofAdd ((q : ℤ), 0)) +
        f.coeff (-(q : ℤ), 0) * expChar (θ' + κ) (θ' - κ) (Multiplicative.ofAdd (-(q : ℤ), 0)) +
        f.coeff (0, (q : ℤ)) * expChar (θ' + κ) (θ' - κ) (Multiplicative.ofAdd (0, (q : ℤ))) +
        f.coeff (0, -(q : ℤ)) * expChar (θ' + κ) (θ' - κ) (Multiplicative.ofAdd (0, -(q : ℤ))) := by
    have hnot1 : ((0 : ℤ), (0 : ℤ)) ∉ ({((q : ℤ), 0), (-(q : ℤ), 0), (0, (q : ℤ)), (0, -(q : ℤ))} :
        Finset (ℤ × ℤ)) := by simp; omega
    have hnot2 : ((q : ℤ), (0 : ℤ)) ∉ ({(-(q : ℤ), 0), (0, (q : ℤ)), (0, -(q : ℤ))} :
        Finset (ℤ × ℤ)) := by simp; omega
    have hnot3 : (-(q : ℤ), (0 : ℤ)) ∉ ({(0, (q : ℤ)), (0, -(q : ℤ))} :
        Finset (ℤ × ℤ)) := by simp; omega
    have hnot4 : ((0 : ℤ), (q : ℤ)) ∉ ({(0, -(q : ℤ))} : Finset (ℤ × ℤ)) := by simp; omega
    simp only [S, Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_insert hnot3,
      Finset.sum_insert hnot4, Finset.sum_singleton, evalAt_single]
    have h0 : expChar (θ' + κ) (θ' - κ) (Multiplicative.ofAdd (0, 0)) = 1 := by
      rw [expChar_apply]; simp
    rw [h0, mul_one]
    ring
  change evalAt (θ' + κ) (θ' - κ) f = _
  conv_lhs => rw [hf_sum, map_sum, h5]
  simp only [f, coeff_chiralDet_u_top hq hodd E, coeff_chiralDet_u_bot hq hodd E,
    coeff_chiralDet_v_top hq hodd E, coeff_chiralDet_v_bot hq hodd E]
  have hIq : I ^ q = I * ((-1 : ℂ) ^ ((q - 1) / 2)) := by
    obtain ⟨m, rfl⟩ := hodd
    have hm : (2 * m + 1 - 1) / 2 = m := by omega
    rw [hm, pow_succ, pow_mul, Complex.I_sq, mul_comm]
  have hexp_diff : ∀ y : ℝ,
      Complex.exp (2 * Real.pi * I * ((q : ℂ) * (y : ℂ))) -
        Complex.exp (2 * Real.pi * I * (-(q : ℂ) * (y : ℂ))) =
      2 * I * ((Real.sin (2 * Real.pi * (q : ℝ) * y) : ℝ) : ℂ) := fun y => by
    have h := two_mul_sin_eq_exp ((q : ℝ) * y)
    unfold e2pi at h
    have ha : (2 * Real.pi * ((q : ℝ) * y) : ℝ) * I = 2 * Real.pi * I * ((q : ℂ) * (y : ℂ)) := by
      push_cast; ring
    have hb : (2 * Real.pi * -((q : ℝ) * y) : ℝ) * I =
        2 * Real.pi * I * (-(q : ℂ) * (y : ℂ)) := by
      push_cast; ring
    rw [ha, hb, show 2 * Real.pi * ((q : ℝ) * y) = 2 * Real.pi * (q : ℝ) * y by ring] at h
    have hmul := congrArg (fun z => I * z) h
    simp only [mul_add, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg] at hmul
    push_cast at hmul ⊢
    rw [show 2 * Real.pi * I * ((q : ℂ) * (y : ℂ)) = 2 * Real.pi * I * (q : ℂ) * (y : ℂ) by ring,
      show 2 * Real.pi * I * (-(q : ℂ) * (y : ℂ)) = -(2 * Real.pi * I * (q : ℂ)) * (y : ℂ) by ring]
    linear_combination hmul.symm
  have hsin_shift :
      Real.sin (2 * Real.pi * (q : ℝ) * θ') = Real.sin (2 * Real.pi * (q : ℝ) * θ) := by
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    have harg : 2 * Real.pi * (q : ℝ) * θ' =
        2 * Real.pi * (q : ℝ) * θ + (((1 - (q : ℤ)) * (p : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
      dsimp only [θ']
      push_cast
      field_simp [hqR]
    rw [harg, Real.sin_add_int_mul_two_pi]
  have htrig : Real.sin (2 * Real.pi * (q : ℝ) * (θ' + κ)) +
      Real.sin (2 * Real.pi * (q : ℝ) * (θ' - κ)) =
      2 * Real.sin (2 * Real.pi * (q : ℝ) * θ') * Real.cos (2 * Real.pi * (q : ℝ) * κ) := by
    rw [show 2 * Real.pi * (q : ℝ) * (θ' + κ) =
          2 * Real.pi * (q : ℝ) * θ' + 2 * Real.pi * (q : ℝ) * κ by ring,
      show 2 * Real.pi * (q : ℝ) * (θ' - κ) =
          2 * Real.pi * (q : ℝ) * θ' - 2 * Real.pi * (q : ℝ) * κ by ring,
      Real.sin_add, Real.sin_sub]
    ring
  simp only [expChar_apply, Int.cast_neg, Int.cast_natCast, Int.cast_zero, zero_mul, add_zero,
    zero_add, ← Complex.ofReal_add, ← Complex.ofReal_sub]
  have hd1 := hexp_diff (θ' + κ)
  have hd2 := hexp_diff (θ' - κ)
  have htrigC : ((Real.sin (2 * Real.pi * (q : ℝ) * (θ' + κ)) : ℝ) : ℂ) +
      ((Real.sin (2 * Real.pi * (q : ℝ) * (θ' - κ)) : ℝ) : ℂ) =
      2 * ((Real.sin (2 * Real.pi * (q : ℝ) * θ) *
        Real.cos (2 * Real.pi * (q : ℝ) * κ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, htrig, hsin_shift]
    push_cast; ring
  rw [hIq]
  linear_combination I * (-1 : ℂ) ^ ((q - 1) / 2) * (hd1 + hd2) -
    2 * (-1 : ℂ) ^ ((q - 1) / 2) * htrigC +
    2 * (-1 : ℂ) ^ ((q - 1) / 2) *
      (((Real.sin (2 * Real.pi * (q : ℝ) * (θ' + κ)) : ℝ) : ℂ) +
        ((Real.sin (2 * Real.pi * (q : ℝ) * (θ' - κ)) : ℝ) : ℂ)) * (Complex.I_sq)

end ChiralChambersFormula

section BlochFloquetMeasureBound

open MathlibExt.Analysis.AlmostMathieu

/-- For any Hermitian matrix `A : Matrix (Fin q) (Fin q) ℂ` and real `E`,
`det(E I - A) = ∏ j, (E - λ_j(A))`. -/
private theorem det_sub_eq_prod_eigenvalues₀ {q : ℕ} {A : Matrix (Fin q) (Fin q) ℂ}
    (hA : A.IsHermitian) (E : ℝ) :
    ((E : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - A).det =
      ∏ j : Fin (Fintype.card (Fin q)), ((E : ℂ) - (hA.eigenvalues₀ j : ℂ)) := by
  set U : Matrix (Fin q) (Fin q) ℂ := (hA.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℂ)
  set D : Matrix (Fin q) (Fin q) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  have hU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.prop
  have hspec : A = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hsub : (E : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - A =
      U * ((E : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - D) * star U := by
    rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU, hspec]
  rw [hsub, Matrix.det_mul, Matrix.det_mul, mul_comm U.det, mul_assoc, ← Matrix.det_mul, hU,
    Matrix.det_one, mul_one]
  have hdiag : (E : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - D =
      Matrix.diagonal (fun k : Fin q => (E : ℂ) - (hA.eigenvalues k : ℂ)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      smul_eq_mul, D, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    split_ifs <;> simp
  rw [hdiag, Matrix.det_diagonal]
  let e : Fin (Fintype.card (Fin q)) ≃ Fin q :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin q)))
  rw [← e.prod_comp]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Matrix.IsHermitian.eigenvalues, e]

private theorem exists_eigenvalues₀_eq_iff_det_eq_zero {q : ℕ} {A : Matrix (Fin q) (Fin q) ℂ}
    (hA : A.IsHermitian) (E : ℝ) :
    (∃ j : Fin (Fintype.card (Fin q)), hA.eigenvalues₀ j = E) ↔
      ((E : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - A).det = 0 := by
  rw [det_sub_eq_prod_eigenvalues₀ hA E, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, Finset.mem_univ j, by rw [hj, sub_self]⟩
  · rintro ⟨j, -, hj⟩
    exact ⟨j, by exact_mod_cast (sub_eq_zero.mp hj).symm⟩

/-- Finite-dimensional Hermitian approximate-eigenvalue lemma:
if `∑ i, ‖(A *ᵥ v) i - E * v i‖² ≤ r² * ∑ i, ‖v i‖²` with `∑ i, ‖v i‖² > 0`, then
some eigenvalue of `A` lies within `r` of `E`. -/
private theorem exists_eigenvalues₀_dist_le_of_approx_eigen {q : ℕ} {A : Matrix (Fin q) (Fin q) ℂ}
    (hA : A.IsHermitian) (v : Fin q → ℂ) (hv : 0 < ∑ i : Fin q, ‖v i‖ ^ 2) (E : ℝ)
    {r : ℝ} (hr : 0 ≤ r)
    (happ : ∑ i : Fin q, ‖(A *ᵥ v) i - (E : ℂ) * v i‖ ^ 2 ≤ r ^ 2 * ∑ i : Fin q, ‖v i‖ ^ 2) :
    ∃ j : Fin (Fintype.card (Fin q)), |hA.eigenvalues₀ j - E| ≤ r := by
  set x : EuclideanSpace ℂ (Fin q) := WithLp.toLp 2 v
  set y : EuclideanSpace ℂ (Fin q) := WithLp.toLp 2 (fun i => (A *ᵥ v) i - (E : ℂ) * v i)
  set b := hA.eigenvectorBasis
  have hx_norm : ‖x‖ ^ 2 = ∑ i : Fin q, ‖v i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  have hy_norm : ‖y‖ ^ 2 = ∑ i : Fin q, ‖(A *ᵥ v) i - (E : ℂ) * v i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  have hinner : ∀ k : Fin q,
      inner ℂ (b k) y = ((hA.eigenvalues k - E : ℝ) : ℂ) * inner ℂ (b k) x := by
    intro k
    have heig : A *ᵥ (b k : Fin q → ℂ) = (hA.eigenvalues k : ℂ) • (b k : Fin q → ℂ) := by
      simpa [Complex.real_smul] using hA.mulVec_eigenvectorBasis k
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, x, y, Pi.star_apply]
    have hsum1 : ∑ i : Fin q, ((A *ᵥ v) i - (E : ℂ) * v i) * star (b k i) =
        (∑ i : Fin q, (A *ᵥ v) i * star (b k i)) -
          (E : ℂ) * ∑ i : Fin q, v i * star (b k i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hsum2 : ∑ i : Fin q, (A *ᵥ v) i * star (b k i) =
        (hA.eigenvalues k : ℂ) * ∑ j : Fin q, v j * star (b k j) := by
      have hcomm : ∑ i : Fin q, (A *ᵥ v) i * star (b k i) =
          ∑ j : Fin q, v j * star ((A *ᵥ (b k : Fin q → ℂ)) j) := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        have hji : star (A j i) = A i j := by
          have := congrFun (congrFun hA.eq i) j
          simpa [Matrix.conjTranspose_apply] using this
        rw [hji]; ring
      rw [hcomm, heig, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    rw [hsum1, hsum2]
    push_cast; ring
  have hP_x : ∑ k : Fin q, ‖inner ℂ (b k) x‖ ^ 2 = ∑ i : Fin q, ‖v i‖ ^ 2 := by
    simpa [hx_norm] using b.sum_sq_norm_inner_right x
  have hP_y : ∑ k : Fin q, |hA.eigenvalues k - E| ^ 2 * ‖inner ℂ (b k) x‖ ^ 2 =
      ∑ i : Fin q, ‖(A *ᵥ v) i - (E : ℂ) * v i‖ ^ 2 := by
    have h := b.sum_sq_norm_inner_right y
    rw [hy_norm] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hinner k, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  have hex : ∃ k : Fin q, |hA.eigenvalues k - E| ≤ r := by
    by_contra hall
    push Not at hall
    have hgt : r ^ 2 * ∑ k : Fin q, ‖inner ℂ (b k) x‖ ^ 2 <
        ∑ k : Fin q, |hA.eigenvalues k - E| ^ 2 * ‖inner ℂ (b k) x‖ ^ 2 := by
      rw [Finset.mul_sum]
      have hex_pos : ∃ k₀ : Fin q, 0 < ‖inner ℂ (b k₀) x‖ ^ 2 := by
        by_contra h0
        push Not at h0
        have hle0 : ∑ k : Fin q, ‖inner ℂ (b k) x‖ ^ 2 ≤ 0 :=
          Finset.sum_nonpos fun k _ => h0 k
        linarith
      obtain ⟨k₀, hk₀⟩ := hex_pos
      refine Finset.sum_lt_sum (fun k _ => ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
      · have hsq : r ^ 2 ≤ |hA.eigenvalues k - E| ^ 2 :=
          pow_le_pow_left₀ hr (hall k).le 2
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      · have hsq : r ^ 2 < |hA.eigenvalues k₀ - E| ^ 2 :=
          pow_lt_pow_left₀ (hall k₀) hr (by norm_num)
        exact mul_lt_mul_of_pos_right hsq hk₀
    rw [hP_x, hP_y] at hgt
    linarith
  obtain ⟨k, hk⟩ := hex
  let e : Fin (Fintype.card (Fin q)) ≃ Fin q :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin q)))
  refine ⟨e.symm k, ?_⟩
  simpa [Matrix.IsHermitian.eigenvalues, e] using hk

private theorem sum_sq_eigenvalues₀_eq_sum_norm_sq {q : ℕ} {C : Matrix (Fin q) (Fin q) ℂ}
    (hC : C.IsHermitian) :
    ∑ j : Fin (Fintype.card (Fin q)), (hC.eigenvalues₀ j) ^ 2 =
      ∑ i : Fin q, ∑ k : Fin q, ‖C i k‖ ^ 2 := by
  have htr1 : (C * C).trace =
      ∑ j : Fin (Fintype.card (Fin q)), ((hC.eigenvalues₀ j : ℝ) : ℂ) ^ 2 := by
    have hU := hC.eigenvectorUnitary.prop
    have hspec : C = (hC.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℂ) *
        Matrix.diagonal (RCLike.ofReal ∘ hC.eigenvalues) *
        star (hC.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℂ) := by
      simpa [Unitary.conjStarAlgAut_apply] using hC.spectral_theorem
    have hsq : C * C = (hC.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℂ) *
        (Matrix.diagonal (RCLike.ofReal ∘ hC.eigenvalues) *
          Matrix.diagonal (RCLike.ofReal ∘ hC.eigenvalues)) *
        star (hC.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℂ) := by
      conv_lhs => rw [hspec]
      simp only [Matrix.mul_assoc]
      have hmid : star (hC.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℂ) *
          (hC.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp hU
      rw [← Matrix.mul_assoc (star (hC.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℂ)), hmid,
        Matrix.one_mul]
    rw [hsq, Matrix.trace_mul_cycle, Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    let e : Fin (Fintype.card (Fin q)) ≃ Fin q :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin q)))
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.IsHermitian.eigenvalues, e, sq]
  have htr2 : (C * C).trace = ∑ i : Fin q, ∑ k : Fin q, ((‖C i k‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    have hki : C k i = star (C i k) := by
      have := congrFun (congrFun hC.eq k) i
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [hki, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have heq := htr1.symm.trans htr2
  exact_mod_cast heq

private theorem norm_e2pi_sub_le (x y : ℝ) :
    ‖e2pi x - e2pi y‖ ≤ 2 * Real.pi * |x - y| := by
  have hfac : e2pi x - e2pi y =
      e2pi ((x + y) / 2) * (e2pi ((x - y) / 2) - e2pi (-((x - y) / 2))) := by
    rw [mul_sub, ← e2pi_add, ← e2pi_add]
    congr 2 <;> ring
  have hdiff : e2pi ((x - y) / 2) - e2pi (-((x - y) / 2)) =
      2 * I * ((Real.sin (Real.pi * (x - y)) : ℝ) : ℂ) := by
    have h := two_mul_sin_eq_exp ((x - y) / 2)
    have harg : 2 * Real.pi * ((x - y) / 2) = Real.pi * (x - y) := by ring
    rw [harg] at h
    have hm := congrArg (fun z => I * z) h
    simp only [mul_add, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg] at hm
    push_cast at hm ⊢
    linear_combination hm.symm
  rw [hfac, hdiff, norm_mul, norm_e2pi, one_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
  have hsin : |Real.sin (Real.pi * (x - y))| ≤ Real.pi * |x - y| := by
    calc |Real.sin (Real.pi * (x - y))|
        ≤ |Real.pi * (x - y)| := Real.abs_sin_le_abs
      _ = Real.pi * |x - y| := by rw [abs_mul, abs_of_pos Real.pi_pos]
  linarith

/-- Continuity of every ordered eigenvalue `κ ↦ λ_j(chiralFloquetMatrix q p θ κ ℓ)`. -/
theorem continuous_chiralFloquet_eigenvalues₀ (q : ℕ) (p : ℤ) (θ : ℝ) (ℓ : ℤ)
    (j : Fin (Fintype.card (Fin q))) :
    Continuous fun κ : ℝ =>
      (isHermitian_chiralFloquetMatrix q p θ κ ℓ).eigenvalues₀ j := by
  refine Metric.continuous_iff.mpr fun κ₁ ε hε => ?_
  set M : ℝ := 8 * Real.pi * ((q : ℝ) ^ 2 + 1)
  have hM : 0 < M := by positivity
  refine ⟨ε / M, by positivity, fun κ₂ hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  set A := chiralFloquetMatrix q p θ κ₁ ℓ
  set B := chiralFloquetMatrix q p θ κ₂ ℓ
  set hA := isHermitian_chiralFloquetMatrix q p θ κ₁ ℓ
  set hB := isHermitian_chiralFloquetMatrix q p θ κ₂ ℓ
  have hL := lidskii_inequality hA hB (p := 2) (by norm_num)
  simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs] at hL
  have hsingle : (hA.eigenvalues₀ j - hB.eigenvalues₀ j) ^ 2 ≤
      ∑ i : Fin q, ∑ k : Fin q, ‖(B - A) i k‖ ^ 2 := by
    calc (hA.eigenvalues₀ j - hB.eigenvalues₀ j) ^ 2
        ≤ ∑ m : Fin (Fintype.card (Fin q)), (hA.eigenvalues₀ m - hB.eigenvalues₀ m) ^ 2 :=
          Finset.single_le_sum
            (f := fun m : Fin (Fintype.card (Fin q)) => (hA.eigenvalues₀ m - hB.eigenvalues₀ m) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ m : Fin (Fintype.card (Fin q)), ((hB.sub hA).eigenvalues₀ m) ^ 2 := hL
      _ = ∑ i : Fin q, ∑ k : Fin q, ‖(B - A) i k‖ ^ 2 :=
          sum_sq_eigenvalues₀_eq_sum_norm_sq (hB.sub hA)
  have hentry : ∀ i k : Fin q, ‖(B - A) i k‖ ≤ 8 * Real.pi * (q : ℝ) * |κ₂ - κ₁| := fun i k => by
    simp only [Matrix.sub_apply, A, B, chiralFloquetMatrix, Matrix.of_apply]
    set b : ℝ := chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (q : ℤ) - 1)
    have hb : |b| ≤ 2 := by
      dsimp only [b, chiralHopping]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [Real.abs_sin_le_one
        (2 * Real.pi * (θ + ((ℓ + (q : ℤ) - 1 : ℤ) : ℝ) * ((p : ℝ) / (q : ℝ))))]
    have hsub :
        ((if (k : ℕ) = (i : ℕ) + 1 then
            (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (i : ℤ)) : ℂ) else 0) +
          (if (i : ℕ) = (k : ℕ) + 1 then
            (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (k : ℤ)) : ℂ) else 0) +
          (if (i : ℕ) = 0 ∧ (k : ℕ) + 1 = q then e2pi (-((q : ℝ) * κ₂)) * (b : ℂ) else 0) +
          (if (i : ℕ) + 1 = q ∧ (k : ℕ) = 0 then e2pi ((q : ℝ) * κ₂) * (b : ℂ) else 0)) -
        ((if (k : ℕ) = (i : ℕ) + 1 then
            (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (i : ℤ)) : ℂ) else 0) +
          (if (i : ℕ) = (k : ℕ) + 1 then
            (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (k : ℤ)) : ℂ) else 0) +
          (if (i : ℕ) = 0 ∧ (k : ℕ) + 1 = q then e2pi (-((q : ℝ) * κ₁)) * (b : ℂ) else 0) +
          (if (i : ℕ) + 1 = q ∧ (k : ℕ) = 0 then e2pi ((q : ℝ) * κ₁) * (b : ℂ) else 0)) =
        (if (i : ℕ) = 0 ∧ (k : ℕ) + 1 = q then
          (e2pi (-((q : ℝ) * κ₂)) - e2pi (-((q : ℝ) * κ₁))) * (b : ℂ) else 0) +
        (if (i : ℕ) + 1 = q ∧ (k : ℕ) = 0 then
          (e2pi ((q : ℝ) * κ₂) - e2pi ((q : ℝ) * κ₁)) * (b : ℂ) else 0) := by
      split_ifs <;> ring
    rw [hsub]
    have ht1 : ‖if (i : ℕ) = 0 ∧ (k : ℕ) + 1 = q then
        (e2pi (-((q : ℝ) * κ₂)) - e2pi (-((q : ℝ) * κ₁))) * (b : ℂ) else 0‖ ≤
        4 * Real.pi * (q : ℝ) * |κ₂ - κ₁| := by
      split_ifs
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have he := norm_e2pi_sub_le (-((q : ℝ) * κ₂)) (-((q : ℝ) * κ₁))
        have harg : |-((q : ℝ) * κ₂) - -((q : ℝ) * κ₁)| = (q : ℝ) * |κ₂ - κ₁| := by
          rw [show -((q : ℝ) * κ₂) - -((q : ℝ) * κ₁) = -(q : ℝ) * (κ₂ - κ₁) by ring,
            abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg q)]
        rw [harg] at he
        nlinarith [abs_nonneg b, norm_nonneg (e2pi (-((q : ℝ) * κ₂)) - e2pi (-((q : ℝ) * κ₁)))]
      · simp only [norm_zero]; positivity
    have ht2 : ‖if (i : ℕ) + 1 = q ∧ (k : ℕ) = 0 then
        (e2pi ((q : ℝ) * κ₂) - e2pi ((q : ℝ) * κ₁)) * (b : ℂ) else 0‖ ≤
        4 * Real.pi * (q : ℝ) * |κ₂ - κ₁| := by
      split_ifs
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have he := norm_e2pi_sub_le ((q : ℝ) * κ₂) ((q : ℝ) * κ₁)
        have harg : |(q : ℝ) * κ₂ - (q : ℝ) * κ₁| = (q : ℝ) * |κ₂ - κ₁| := by
          rw [show (q : ℝ) * κ₂ - (q : ℝ) * κ₁ = (q : ℝ) * (κ₂ - κ₁) by ring,
            abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
        rw [harg] at he
        nlinarith [abs_nonneg b, norm_nonneg (e2pi ((q : ℝ) * κ₂) - e2pi ((q : ℝ) * κ₁))]
      · simp only [norm_zero]; positivity
    exact (norm_add_le _ _).trans (by linarith)
  have hsum_bd : ∑ i : Fin q, ∑ k : Fin q, ‖(B - A) i k‖ ^ 2 ≤
      (M * |κ₂ - κ₁|) ^ 2 := by
    have hle1 : ∑ i : Fin q, ∑ k : Fin q, ‖(B - A) i k‖ ^ 2 ≤
        ∑ _i : Fin q, ∑ _k : Fin q, (8 * Real.pi * (q : ℝ) * |κ₂ - κ₁|) ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hentry i k) 2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle1
    have hfac : (q : ℝ) * ((q : ℝ) * (8 * Real.pi * (q : ℝ) * |κ₂ - κ₁|) ^ 2) =
        (8 * Real.pi * (q : ℝ) ^ 2 * |κ₂ - κ₁|) ^ 2 := by ring
    rw [hfac] at hle1
    refine hle1.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    have : 8 * Real.pi * (q : ℝ) ^ 2 ≤ M := by dsimp [M]; nlinarith [Real.pi_pos]
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  have habs_le : |hB.eigenvalues₀ j - hA.eigenvalues₀ j| ≤ M * |κ₂ - κ₁| := by
    have hsq : |hB.eigenvalues₀ j - hA.eigenvalues₀ j| ^ 2 ≤ (M * |κ₂ - κ₁|) ^ 2 := by
      rw [sq_abs, show (hB.eigenvalues₀ j - hA.eigenvalues₀ j) ^ 2 =
        (hA.eigenvalues₀ j - hB.eigenvalues₀ j) ^ 2 by ring]
      exact hsingle.trans hsum_bd
    exact le_of_sq_le_sq hsq (by positivity)
  have hlt : M * |κ₂ - κ₁| < ε := (lt_div_iff₀' hM).mp hdist
  exact habs_le.trans_lt hlt

/-- Injectivity of `κ ↦ λ_j(B_{q, p, 1/(4q), κ, 1 - q})` on `[0, 1/(2q)]` for odd `q ≥ 3`,
`p.Coprime q`: follows immediately from the odd-`q` Chiral Chambers Formula since
`sin(2π q (1/(4q))) = 1 ≠ 0` and `cos` is strictly decreasing on `[0, π]`. -/
theorem injOn_chiralFloquet_eigenvalues₀ {q p : ℕ} [NeZero q] (hq : 3 ≤ q) (hodd : Odd q)
    (hpq : p.Coprime q) (j : Fin (Fintype.card (Fin q))) :
    Set.InjOn (fun κ : ℝ =>
      (isHermitian_chiralFloquetMatrix q (p : ℤ) (1 / (4 * (q : ℝ))) κ
        (1 - (q : ℤ))).eigenvalues₀ j)
      (Set.Icc 0 (1 / (2 * (q : ℝ)))) := by
  intro κ₁ hκ₁ κ₂ hκ₂ heq
  set θ₀ : ℝ := 1 / (4 * (q : ℝ))
  set E : ℝ := (isHermitian_chiralFloquetMatrix q (p : ℤ) θ₀ κ₁ (1 - (q : ℤ))).eigenvalues₀ j
  have hdet1 : ((E : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) -
      chiralFloquetMatrix q (p : ℤ) θ₀ κ₁ (1 - (q : ℤ))).det = 0 :=
    (exists_eigenvalues₀_eq_iff_det_eq_zero _ E).mp ⟨j, rfl⟩
  have hdet2 : ((E : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) -
      chiralFloquetMatrix q (p : ℤ) θ₀ κ₂ (1 - (q : ℤ))).det = 0 :=
    (exists_eigenvalues₀_eq_iff_det_eq_zero _ E).mp ⟨j, heq.symm⟩
  rw [det_chiralFloquetMatrix_eq_chiralChambers hq hodd hpq] at hdet1 hdet2
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hsin : Real.sin (2 * Real.pi * (q : ℝ) * θ₀) = 1 := by
    have : 2 * Real.pi * (q : ℝ) * θ₀ = Real.pi / 2 := by dsimp [θ₀]; field_simp [hqR]; ring
    rw [this, Real.sin_pi_div_two]
  rw [hsin, one_mul] at hdet1 hdet2
  have hdiff : 4 * ((-1 : ℂ) ^ ((q - 1) / 2)) *
      (((Real.cos (2 * Real.pi * (q : ℝ) * κ₂) : ℝ) : ℂ) -
        ((Real.cos (2 * Real.pi * (q : ℝ) * κ₁) : ℝ) : ℂ)) = 0 := by
    linear_combination hdet1 - hdet2
  have hfac_ne : (4 : ℂ) * ((-1 : ℂ) ^ ((q - 1) / 2)) ≠ 0 := by
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))
  have hcosC : ((Real.cos (2 * Real.pi * (q : ℝ) * κ₂) : ℝ) : ℂ) =
      ((Real.cos (2 * Real.pi * (q : ℝ) * κ₁) : ℝ) : ℂ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hfac_ne)
  have hcos : Real.cos (2 * Real.pi * (q : ℝ) * κ₂) = Real.cos (2 * Real.pi * (q : ℝ) * κ₁) := by
    exact_mod_cast hcosC
  have hmem1 : 2 * Real.pi * (q : ℝ) * κ₁ ∈ Set.Icc 0 Real.pi := by
    have hκ1_nn : 0 ≤ κ₁ := hκ₁.1
    refine ⟨by positivity, ?_⟩
    have hle := hκ₁.2
    have hmul : 2 * (q : ℝ) * κ₁ ≤ 1 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (q : ℝ))).mp hle
      linarith
    nlinarith [Real.pi_pos]
  have hmem2 : 2 * Real.pi * (q : ℝ) * κ₂ ∈ Set.Icc 0 Real.pi := by
    have hκ2_nn : 0 ≤ κ₂ := hκ₂.1
    refine ⟨by positivity, ?_⟩
    have hle := hκ₂.2
    have hmul : 2 * (q : ℝ) * κ₂ ≤ 1 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (q : ℝ))).mp hle
      linarith
    nlinarith [Real.pi_pos]
  have harg := Real.strictAntiOn_cos.injOn hmem2 hmem1 hcos
  have hcoeff_ne : (2 * Real.pi * (q : ℝ) : ℝ) ≠ 0 := by positivity
  exact (mul_left_cancel₀ hcoeff_ne harg).symm

/-- Self-contained discrete orthogonality on `Fin M` for `0 < |d| < M`. -/
private theorem chiral_sum_e2pi_div_eq (M : ℕ) (hM : 0 < M) (d : ℤ) (hd : |d| < M) :
    (∑ m : Fin M, e2pi (((m : ℕ) : ℝ) * (d : ℝ) / (M : ℝ))) =
      if d = 0 then (M : ℂ) else 0 := by
  split_ifs with h0
  · subst h0; simp [e2pi]
  · set ω : ℂ := e2pi ((d : ℝ) / (M : ℝ))
    have hpow : ∀ m : ℕ, e2pi (((m : ℕ) : ℝ) * (d : ℝ) / (M : ℝ)) = ω ^ m := fun m => by
      unfold ω e2pi
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    simp_rw [hpow]
    rw [Fin.sum_univ_eq_sum_range (fun m => ω ^ m) M]
    have hω_ne : ω ≠ 1 := by
      intro heq
      rw [show ω = Complex.exp (2 * Real.pi * ((d : ℝ) / (M : ℝ)) * I) by
        unfold ω e2pi; push_cast; rfl, Complex.exp_eq_one_iff] at heq
      obtain ⟨k, hk⟩ := heq
      have h2πI : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      have hC : ((d : ℝ) / (M : ℝ) : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ h2πI
        linear_combination hk
      have hR : (d : ℝ) / (M : ℝ) = (k : ℝ) := by exact_mod_cast hC
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have hdk : d = k * (M : ℤ) := by
        have h' : (d : ℝ) = (k : ℝ) * (M : ℝ) := (div_eq_iff hMpos.ne').mp hR
        exact_mod_cast h'
      have hk0 : k ≠ 0 := by intro h; rw [h, zero_mul] at hdk; exact h0 hdk
      have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
      have habs : |d| = |k| * (M : ℤ) := by
        rw [hdk, abs_mul, abs_of_nonneg (Int.natCast_nonneg M)]
      nlinarith
    have hωM : ω ^ M = 1 := by
      unfold ω e2pi
      rw [← Complex.exp_nat_mul]
      have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
      have harg : (M : ℂ) * ((2 * Real.pi * ((d : ℝ) / (M : ℝ)) : ℝ) * I) =
          (d : ℂ) * (2 * Real.pi * I) := by
        push_cast; field_simp [hMne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom := geom_sum_mul ω M
    rw [hωM, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne)

/-- Self-contained discrete Parseval identity for functions supported on `Icc (-N) N`. -/
private theorem chiral_discrete_parseval (N : ℕ) (a : ℤ → ℂ) :
    (∑ m : Fin (2 * N + 3),
        ‖∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          a r * e2pi (-((r : ℝ) * ((m : ℕ) : ℝ) / ((2 * N + 3 : ℕ) : ℝ)))‖ ^ 2) =
      ((2 * N + 3 : ℕ) : ℝ) * ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖a r‖ ^ 2 := by
  set M : ℕ := 2 * N + 3
  set S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hM : 0 < M := by omega
  have hC : ((∑ m : Fin M,
        ‖∑ r ∈ S, a r * e2pi (-((r : ℝ) * ((m : ℕ) : ℝ) / (M : ℝ)))‖ ^ 2 : ℝ) : ℂ) =
      (((M : ℝ) * ∑ r ∈ S, ‖a r‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hnorm : ∀ m : Fin M,
        ((‖∑ r ∈ S, a r * e2pi (-((r : ℝ) * ((m : ℕ) : ℝ) / (M : ℝ)))‖ : ℝ) : ℂ) ^ 2 =
        ∑ r₁ ∈ S, ∑ r₂ ∈ S,
          a r₁ * star (a r₂) * e2pi (((m : ℕ) : ℝ) * ((r₂ - r₁ : ℤ) : ℝ) / (M : ℝ)) := fun m => by
      rw [show ((‖∑ r ∈ S, a r * e2pi (-((r : ℝ) * ((m : ℕ) : ℝ) / (M : ℝ)))‖ : ℝ) : ℂ) ^ 2 =
          (∑ r ∈ S, a r * e2pi (-((r : ℝ) * ((m : ℕ) : ℝ) / (M : ℝ)))) *
            star (∑ r ∈ S, a r * e2pi (-((r : ℝ) * ((m : ℕ) : ℝ) / (M : ℝ)))) by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl]
      simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
      rw [show star (e2pi (-((r₂ : ℝ) * ((m : ℕ) : ℝ) / (M : ℝ)))) =
          e2pi ((r₂ : ℝ) * ((m : ℕ) : ℝ) / (M : ℝ)) by rw [← e2pi_neg, neg_neg]]
      rw [show a r₁ * e2pi (-((r₁ : ℝ) * ((m : ℕ) : ℝ) / (M : ℝ))) *
          (star (a r₂) * e2pi ((r₂ : ℝ) * ((m : ℕ) : ℝ) / (M : ℝ))) =
          a r₁ * star (a r₂) *
            (e2pi (-((r₁ : ℝ) * ((m : ℕ) : ℝ) / (M : ℝ))) *
              e2pi ((r₂ : ℝ) * ((m : ℕ) : ℝ) / (M : ℝ))) by ring, ← e2pi_add]
      congr 2; push_cast; ring
    simp_rw [hnorm]
    rw [Finset.sum_comm]
    have hinner : ∀ r₁ ∈ S,
        (∑ m : Fin M, ∑ r₂ ∈ S,
          a r₁ * star (a r₂) * e2pi (((m : ℕ) : ℝ) * ((r₂ - r₁ : ℤ) : ℝ) / (M : ℝ))) =
        (M : ℂ) * ((‖a r₁‖ : ℝ) : ℂ) ^ 2 := fun r₁ hr₁ => by
      rw [Finset.sum_comm]
      have hterm : ∀ r₂ ∈ S,
          (∑ m : Fin M, a r₁ * star (a r₂) *
              e2pi (((m : ℕ) : ℝ) * ((r₂ - r₁ : ℤ) : ℝ) / (M : ℝ))) =
          if r₂ = r₁ then (M : ℂ) * ((‖a r₁‖ : ℝ) : ℂ) ^ 2 else 0 := fun r₂ hr₂ => by
        rw [← Finset.mul_sum]
        have hd : |r₂ - r₁| < (M : ℤ) := by
          simp only [S, Finset.mem_Icc] at hr₁ hr₂
          have h1 : r₂ - r₁ ≤ 2 * (N : ℤ) := by omega
          have h2 : -(2 * (N : ℤ)) ≤ r₂ - r₁ := by omega
          rw [abs_lt]; omega
        rw [chiral_sum_e2pi_div_eq M hM (r₂ - r₁) hd]
        by_cases heq : r₂ = r₁
        · subst heq
          simp only [sub_self, ↓reduceIte, Complex.star_def, Complex.mul_conj,
            Complex.normSq_eq_norm_sq]
          push_cast; ring
        · have hne : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr heq
          simp only [heq, hne, ↓reduceIte, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S r₁]
      simp only [hr₁, ↓reduceIte]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  exact_mod_cast hC

/-- Chiral hopping is `q`-periodic at rational frequency `p / q`. -/
private theorem chiralHopping_periodic (q : ℕ) (hq : 0 < q) (p : ℤ) (θ : ℝ) (n : ℤ) :
    chiralHopping ((p : ℝ) / (q : ℝ)) θ (n + (q : ℤ)) =
      chiralHopping ((p : ℝ) / (q : ℝ)) θ n := by
  unfold chiralHopping
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have harg : 2 * Real.pi * (θ + ((n + (q : ℤ) : ℤ) : ℝ) * ((p : ℝ) / (q : ℝ))) =
      2 * Real.pi * (θ + (n : ℝ) * ((p : ℝ) / (q : ℝ))) + (p : ℝ) * (2 * Real.pi) := by
    push_cast; field_simp [hqR]; ring
  rw [harg, Real.sin_add_int_mul_two_pi]

private theorem chiralHopping_add_mul_q (q : ℕ) (hq : 0 < q) (p : ℤ) (θ : ℝ) (r n : ℤ) :
    chiralHopping ((p : ℝ) / (q : ℝ)) θ (r * (q : ℤ) + n) =
      chiralHopping ((p : ℝ) / (q : ℝ)) θ n := by
  unfold chiralHopping
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have harg : 2 * Real.pi * (θ + ((r * (q : ℤ) + n : ℤ) : ℝ) * ((p : ℝ) / (q : ℝ))) =
      2 * Real.pi * (θ + (n : ℝ) * ((p : ℝ) / (q : ℝ))) + ((r * p : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; field_simp [hqR]; ring
  rw [harg, Real.sin_add_int_mul_two_pi]

/-- Shifting a finite sum over `Icc (-N-1) (N+1)` by `±1` when `a` vanishes for `|r| > N`. -/
private theorem chiral_sum_Icc_shift {N : ℕ} {a : ℤ → ℂ}
    (hsupp : ∀ r : ℤ, (N : ℤ) < |r| → a r = 0) (d : ℤ) (hd : |d| ≤ 1) :
    ∑ r ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ), a (r + d) =
      ∑ r ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ), a r := by
  have h1 : ∑ r ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ), a (r + d) =
      ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a r := by
    rw [← Finset.sum_subset (s₁ := Finset.Icc (-(N : ℤ) - d) ((N : ℤ) - d))
      (s₂ := Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ))]
    · refine Finset.sum_bij (fun r _ => r + d) ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
      · intro r₁ _ r₂ _ h; omega
      · intro k hk; refine ⟨k - d, ?_, by ring⟩; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro r _; rfl
    · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; have := abs_le.mp hd; omega
    · intro r _ hr
      simp only [Finset.mem_Icc, not_and_or, not_le] at hr
      exact hsupp (r + d) (by
        rcases hr with h | h <;>
          [rw [abs_of_neg (by omega)]; rw [abs_of_pos (by omega)]] <;> omega)
  have h2 : ∑ r ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ), a r =
      ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a r := by
    rw [← Finset.sum_subset (s₁ := Finset.Icc (-(N : ℤ)) (N : ℤ))
      (s₂ := Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ))]
    · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
    · intro r _ hr
      simp only [Finset.mem_Icc, not_and_or, not_le] at hr
      exact hsupp r (by
        rcases hr with h | h <;>
          [rw [abs_of_neg (by omega)]; rw [abs_of_pos (by omega)]] <;> omega)
  exact h1.trans h2.symm

/-- **Finite-support Bloch slice identity:**
For `u : EllTwo` supported on block indices `|r| ≤ N` (meaning `u (ℓ + r * q + j) = 0` for
`|r| > N`), the `q`-vector Bloch slice `v_κ j = ∑_{|r| ≤ N+1} u(ℓ + r q + j) e2pi(-r q κ)`
intertwines `chiralMathieuCLM (p / q) θ` with `chiralFloquetMatrix q p θ κ ℓ`. -/
private theorem chiralFloquetMatrix_mulVec_blochSlice {q : ℕ} (hq : 3 ≤ q) (p : ℤ) (θ κ : ℝ)
    (ℓ : ℤ) (N : ℕ) (u : EllTwo)
    (hsupp : ∀ (r : ℤ) (j : Fin q), (N : ℤ) < |r| → u (ℓ + r * (q : ℤ) + (j : ℕ)) = 0) :
    chiralFloquetMatrix q p θ κ ℓ *ᵥ
        (fun j : Fin q =>
          ∑ r ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
            u (ℓ + r * (q : ℤ) + (j : ℕ)) * e2pi (-((r : ℝ) * ((q : ℝ) * κ)))) =
      fun i : Fin q =>
        ∑ r ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
          chiralMathieuCLM ((p : ℝ) / (q : ℝ)) θ u (ℓ + r * (q : ℤ) + (i : ℕ)) *
            e2pi (-((r : ℝ) * ((q : ℝ) * κ))) := by
  have hqpos : 0 < q := by omega
  set S : Finset ℤ := Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ)
  set v : Fin q → ℂ := fun j =>
    ∑ r ∈ S, u (ℓ + r * (q : ℤ) + (j : ℕ)) * e2pi (-((r : ℝ) * ((q : ℝ) * κ)))
  funext i
  simp only [Matrix.mulVec, dotProduct, chiralFloquetMatrix, Matrix.of_apply, add_mul,
    Finset.sum_add_distrib, chiralMathieuCLM_apply, Finset.sum_add_distrib]
  -- Evaluate the 4 terms of the row-i dot product against `v`:
  have hterm1 : (∑ j : Fin q,
      (if (j : ℕ) = (i : ℕ) + 1 then
        (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (i : ℤ)) : ℂ) else 0) * v j) +
      (∑ j : Fin q,
      (if (i : ℕ) + 1 = q ∧ (j : ℕ) = 0 then
        e2pi ((q : ℝ) * κ) * (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (q : ℤ) - 1) : ℂ)
        else 0) * v j) =
      ∑ r ∈ S, (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + r * (q : ℤ) + (i : ℕ)) : ℂ) *
        u (ℓ + r * (q : ℤ) + (i : ℕ) + 1) * e2pi (-((r : ℝ) * ((q : ℝ) * κ))) := by
    have hb : ∀ r : ℤ,
        chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + r * (q : ℤ) + (i : ℕ)) =
          chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (i : ℤ)) := fun r => by
      rw [show ℓ + r * (q : ℤ) + (i : ℕ) = r * (q : ℤ) + (ℓ + (i : ℤ)) by ring,
        chiralHopping_add_mul_q q hqpos]
    simp_rw [hb]
    by_cases hi : (i : ℕ) + 1 < q
    · have hiq : (i : ℕ) + 1 ≠ q := by omega
      have hs2 : (∑ j : Fin q,
          (if (i : ℕ) + 1 = q ∧ (j : ℕ) = 0 then
            e2pi ((q : ℝ) * κ) * (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (q : ℤ) - 1) : ℂ)
            else 0) * v j) = 0 := by simp [hiq]
      rw [hs2, add_zero]
      have hs1 : (∑ j : Fin q,
          (if (j : ℕ) = (i : ℕ) + 1 then
            (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (i : ℤ)) : ℂ) else 0) * v j) =
          (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (i : ℤ)) : ℂ) * v ⟨(i : ℕ) + 1, hi⟩ := by
        rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hi⟩]
        · simp
        · intro j _ hj
          have hne : (j : ℕ) ≠ (i : ℕ) + 1 := fun h => hj (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hs1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hidx : ℓ + r * (q : ℤ) + ((⟨(i : ℕ) + 1, hi⟩ : Fin q) : ℕ) =
          ℓ + r * (q : ℤ) + (i : ℕ) + 1 := by dsimp; ring
      rw [hidx]; ring
    · have hiq : (i : ℕ) + 1 = q := by omega
      have hs1 : (∑ j : Fin q,
          (if (j : ℕ) = (i : ℕ) + 1 then
            (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (i : ℤ)) : ℂ) else 0) * v j) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : (j : ℕ) ≠ (i : ℕ) + 1 := by omega
        simp [hne]
      rw [hs1, zero_add]
      have hs2 : (∑ j : Fin q,
          (if (i : ℕ) + 1 = q ∧ (j : ℕ) = 0 then
            e2pi ((q : ℝ) * κ) * (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (q : ℤ) - 1) : ℂ)
            else 0) * v j) =
          e2pi ((q : ℝ) * κ) * (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (q : ℤ) - 1) : ℂ) *
            v ⟨0, hqpos⟩ := by
        rw [Finset.sum_eq_single ⟨0, hqpos⟩]
        · simp [hiq]
        · intro j _ hj
          have hne : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hs2]
      have hi_eq : ℓ + (i : ℤ) = ℓ + (q : ℤ) - 1 := by omega
      rw [hi_eq, mul_assoc, Finset.mul_sum, Finset.mul_sum]
      have hshift := chiral_sum_Icc_shift (N := N)
        (a := fun r => (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (q : ℤ) - 1) : ℂ) *
          u (ℓ + r * (q : ℤ) + ((⟨0, hqpos⟩ : Fin q) : ℕ)) *
          e2pi (-(((r : ℝ) - 1) * ((q : ℝ) * κ))))
        (fun r hr => by rw [hsupp r ⟨0, hqpos⟩ hr]; ring) 1 (by norm_num)
      have hrew : ∀ r : ℤ,
          e2pi ((q : ℝ) * κ) * ((chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (q : ℤ) - 1) : ℂ) *
              (u (ℓ + r * (q : ℤ) + ((⟨0, hqpos⟩ : Fin q) : ℕ)) *
                e2pi (-((r : ℝ) * ((q : ℝ) * κ))))) =
          (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (q : ℤ) - 1) : ℂ) *
            u (ℓ + r * (q : ℤ) + ((⟨0, hqpos⟩ : Fin q) : ℕ)) *
            e2pi (-(((r : ℝ) - 1) * ((q : ℝ) * κ))) := fun r => by
        have hphase : e2pi ((q : ℝ) * κ) * e2pi (-((r : ℝ) * ((q : ℝ) * κ))) =
            e2pi (-(((r : ℝ) - 1) * ((q : ℝ) * κ))) := by
          rw [← e2pi_add]; congr 1; ring
        calc e2pi ((q : ℝ) * κ) * ((chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (q : ℤ) - 1) : ℂ) *
                (u (ℓ + r * (q : ℤ) + ((⟨0, hqpos⟩ : Fin q) : ℕ)) *
                  e2pi (-((r : ℝ) * ((q : ℝ) * κ)))))
            = (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (q : ℤ) - 1) : ℂ) *
                u (ℓ + r * (q : ℤ) + ((⟨0, hqpos⟩ : Fin q) : ℕ)) *
                (e2pi ((q : ℝ) * κ) * e2pi (-((r : ℝ) * ((q : ℝ) * κ)))) := by ring
          _ = _ := by rw [hphase]
      simp_rw [hrew]
      rw [← hshift]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hidx : ℓ + (r + 1) * (q : ℤ) + ((⟨0, hqpos⟩ : Fin q) : ℕ) =
          ℓ + r * (q : ℤ) + (i : ℕ) + 1 := by
        have hqZ : (i : ℤ) + 1 = (q : ℤ) := by exact_mod_cast hiq
        dsimp; linarith
      have hphase' : e2pi (-((((r + 1 : ℤ) : ℝ) - 1) * ((q : ℝ) * κ))) =
          e2pi (-((r : ℝ) * ((q : ℝ) * κ))) := by
        congr 1; push_cast; ring
      rw [hidx, hphase']
  have hterm2 : (∑ j : Fin q,
      (if (i : ℕ) = (j : ℕ) + 1 then
        (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (j : ℤ)) : ℂ) else 0) * v j) +
      (∑ j : Fin q,
      (if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = q then
        e2pi (-((q : ℝ) * κ)) * (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (q : ℤ) - 1) : ℂ)
        else 0) * v j) =
      ∑ r ∈ S, (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + r * (q : ℤ) + (i : ℕ) - 1) : ℂ) *
        u (ℓ + r * (q : ℤ) + (i : ℕ) - 1) * e2pi (-((r : ℝ) * ((q : ℝ) * κ))) := by
    by_cases hi0 : (i : ℕ) = 0
    · have hs1 : (∑ j : Fin q,
          (if (i : ℕ) = (j : ℕ) + 1 then
            (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (j : ℤ)) : ℂ) else 0) * v j) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
        simp [hne]
      rw [hs1, zero_add]
      have hqm1 : q - 1 < q := by omega
      have hs2 : (∑ j : Fin q,
          (if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = q then
            e2pi (-((q : ℝ) * κ)) * (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (q : ℤ) - 1) : ℂ)
            else 0) * v j) =
          e2pi (-((q : ℝ) * κ)) * (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (q : ℤ) - 1) : ℂ) *
            v ⟨q - 1, hqm1⟩ := by
        rw [Finset.sum_eq_single ⟨q - 1, hqm1⟩]
        · have : q - 1 + 1 = q := by omega
          simp [hi0, this]
        · intro j _ hj
          have hne : (j : ℕ) + 1 ≠ q := by
            intro h; apply hj; ext; dsimp; omega
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hs2, mul_assoc, Finset.mul_sum, Finset.mul_sum]
      have hshift := chiral_sum_Icc_shift (N := N)
        (a := fun r => (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (q : ℤ) - 1) : ℂ) *
          u (ℓ + r * (q : ℤ) + ((⟨q - 1, hqm1⟩ : Fin q) : ℕ)) *
          e2pi (-(((r : ℝ) + 1) * ((q : ℝ) * κ))))
        (fun r hr => by rw [hsupp r ⟨q - 1, hqm1⟩ hr]; ring) (-1) (by norm_num)
      have hrew : ∀ r : ℤ,
          e2pi (-((q : ℝ) * κ)) * ((chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (q : ℤ) - 1) : ℂ) *
              (u (ℓ + r * (q : ℤ) + ((⟨q - 1, hqm1⟩ : Fin q) : ℕ)) *
                e2pi (-((r : ℝ) * ((q : ℝ) * κ))))) =
          (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (q : ℤ) - 1) : ℂ) *
            u (ℓ + r * (q : ℤ) + ((⟨q - 1, hqm1⟩ : Fin q) : ℕ)) *
            e2pi (-(((r : ℝ) + 1) * ((q : ℝ) * κ))) := fun r => by
        have hphase : e2pi (-((q : ℝ) * κ)) * e2pi (-((r : ℝ) * ((q : ℝ) * κ))) =
            e2pi (-(((r : ℝ) + 1) * ((q : ℝ) * κ))) := by
          rw [← e2pi_add]; congr 1; ring
        calc e2pi (-((q : ℝ) * κ)) * ((chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (q : ℤ) - 1) : ℂ) *
              (u (ℓ + r * (q : ℤ) + ((⟨q - 1, hqm1⟩ : Fin q) : ℕ)) *
                e2pi (-((r : ℝ) * ((q : ℝ) * κ)))))
            = (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (q : ℤ) - 1) : ℂ) *
                u (ℓ + r * (q : ℤ) + ((⟨q - 1, hqm1⟩ : Fin q) : ℕ)) *
                (e2pi (-((q : ℝ) * κ)) * e2pi (-((r : ℝ) * ((q : ℝ) * κ)))) := by ring
          _ = _ := by rw [hphase]
      simp_rw [hrew]
      rw [← hshift]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hb : chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + r * (q : ℤ) + (i : ℕ) - 1) =
          chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (q : ℤ) - 1) := by
        rw [hi0, show ℓ + r * (q : ℤ) + ((0 : ℕ) : ℤ) - 1 =
            (r - 1) * (q : ℤ) + (ℓ + (q : ℤ) - 1) by ring,
          chiralHopping_add_mul_q q hqpos]
      have hidx : ℓ + (r + -1) * (q : ℤ) + ((⟨q - 1, hqm1⟩ : Fin q) : ℕ) =
          ℓ + r * (q : ℤ) + (i : ℕ) - 1 := by
        have hqm1Z : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
        have hi0Z : ((i : ℕ) : ℤ) = 0 := by exact_mod_cast hi0
        dsimp; linarith
      have hph : e2pi (-((((r + -1 : ℤ) : ℝ) + 1) * ((q : ℝ) * κ))) =
          e2pi (-((r : ℝ) * ((q : ℝ) * κ))) := by congr 1; push_cast; ring
      rw [hb, hidx, hph]
    · have him1 : (i : ℕ) - 1 < q := by omega
      have hs2 : (∑ j : Fin q,
          (if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = q then
            e2pi (-((q : ℝ) * κ)) * (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (q : ℤ) - 1) : ℂ)
            else 0) * v j) = 0 := by simp [hi0]
      rw [hs2, add_zero]
      have hs1 : (∑ j : Fin q,
          (if (i : ℕ) = (j : ℕ) + 1 then
            (chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + (j : ℤ)) : ℂ) else 0) * v j) =
          (chiralHopping ((p : ℝ) / (q : ℝ)) θ
            (ℓ + (((⟨(i : ℕ) - 1, him1⟩ : Fin q) : ℕ) : ℤ)) : ℂ) *
            v ⟨(i : ℕ) - 1, him1⟩ := by
        rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, him1⟩]
        · have heq : (i : ℕ) = ((⟨(i : ℕ) - 1, him1⟩ : Fin q) : ℕ) + 1 := by dsimp; omega
          simp only [eq_true heq, ↓reduceIte]
        · intro j _ hj
          have hne : (i : ℕ) ≠ (j : ℕ) + 1 := fun h => hj (Fin.ext (by dsimp; omega))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hs1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hb : chiralHopping ((p : ℝ) / (q : ℝ)) θ (ℓ + r * (q : ℤ) + (i : ℕ) - 1) =
          chiralHopping ((p : ℝ) / (q : ℝ)) θ
            (ℓ + (((⟨(i : ℕ) - 1, him1⟩ : Fin q) : ℕ) : ℤ)) := by
        have harg : ℓ + r * (q : ℤ) + (i : ℕ) - 1 =
            r * (q : ℤ) + (ℓ + (((⟨(i : ℕ) - 1, him1⟩ : Fin q) : ℕ) : ℤ)) := by dsimp; omega
        rw [harg, chiralHopping_add_mul_q q hqpos]
      have hidx : ℓ + r * (q : ℤ) + ((⟨(i : ℕ) - 1, him1⟩ : Fin q) : ℕ) =
          ℓ + r * (q : ℤ) + (i : ℕ) - 1 := by dsimp; omega
      rw [hb, hidx]; ring
  rw [← hterm1, ← hterm2]
  ring

/-- **Rational chiral interval cover (Jitomirskaya–Konstantinov–Krasovsky, Lemma 4.2):**
For every odd `q ≥ 3` and `p : ℕ` with `p.Coprime q`, there exist `q` closed intervals
`[a j, b j]` (`j : Fin q`) whose total length is at most `4 * π / q` and whose union covers
every real spectral point of `chiralMathieuCLM (p / q) θ` for ALL phases `θ : ℝ`. -/
public theorem exists_chiral_rational_interval_cover {q p : ℕ} (hq : 3 ≤ q) (hodd : Odd q)
    (hpq : p.Coprime q) :
    ∃ (a b : Fin q → ℝ),
      (∀ j, a j ≤ b j) ∧
      (∑ j : Fin q, (b j - a j) ≤ 4 * Real.pi / (q : ℝ)) ∧
      (∀ (θ : ℝ) (E : ℝ), (E : ℂ) ∈ spectrum ℂ (chiralMathieuCLM ((p : ℝ) / (q : ℝ)) θ) →
        ∃ j : Fin q, E ∈ Set.Icc (a j) (b j)) := by
  have : NeZero q := ⟨by omega⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set θ₀ : ℝ := 1 / (4 * (q : ℝ))
  set ℓ : ℤ := 1 - (q : ℤ)
  let idx : Fin q ≃ Fin (Fintype.card (Fin q)) := finCongr (Fintype.card_fin q).symm
  set lam0 : Fin q → ℝ :=
    fun j => (isHermitian_chiralFloquetMatrix q (p : ℤ) θ₀ 0 ℓ).eigenvalues₀ (idx j)
  set lam1 : Fin q → ℝ :=
    fun j => (isHermitian_chiralFloquetMatrix q (p : ℤ) θ₀ (1 / (2 * (q : ℝ))) ℓ).eigenvalues₀
      (idx j)
  set a : Fin q → ℝ := fun j => min (lam0 j) (lam1 j)
  set b : Fin q → ℝ := fun j => max (lam0 j) (lam1 j)
  refine ⟨a, b, fun j => min_le_max, ?_, ?_⟩
  · -- Total length `∑ j, (b j - a j) = ∑ j, |lam0 j - lam1 j| ≤ 16 π |θ₀| = 4 π / q`
    have hlen : ∀ j : Fin q, b j - a j = |lam0 j - lam1 j| := fun j => by
      dsimp only [a, b]
      rcases le_total (lam0 j) (lam1 j) with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (by linarith)]
    simp_rw [hlen]
    have hreindex : ∑ j : Fin q, |lam0 j - lam1 j| =
        ∑ j : Fin (Fintype.card (Fin q)),
          |(isHermitian_chiralFloquetMatrix q (p : ℤ) θ₀ 0 ℓ).eigenvalues₀ j -
            (isHermitian_chiralFloquetMatrix q (p : ℤ) θ₀ (1 / (2 * (q : ℝ))) ℓ).eigenvalues₀ j| :=
      idx.sum_comp (fun j =>
        |(isHermitian_chiralFloquetMatrix q (p : ℤ) θ₀ 0 ℓ).eigenvalues₀ j -
          (isHermitian_chiralFloquetMatrix q (p : ℤ) θ₀ (1 / (2 * (q : ℝ))) ℓ).eigenvalues₀ j|)
    rw [hreindex]
    have hbd := sum_abs_eigenvalues_chiralFloquet_shift_le (by omega : 2 ≤ q) (p : ℤ) θ₀
    have habs : 16 * Real.pi * |θ₀| = 4 * Real.pi / (q : ℝ) := by
      rw [abs_of_pos (by positivity : 0 < θ₀)]
      dsimp only [θ₀]
      field_simp [hqpos.ne']
      ring
    linarith
  · -- Spectral inclusion: `E ∈ K := ⋃ j, Set.Icc (a j) (b j)`
    intro θ E hE
    set K : Set ℝ := ⋃ j : Fin q, Set.Icc (a j) (b j)
    suffices hEK : E ∈ K by simpa [K] using hEK
    have hK_closed : IsClosed K :=
      isClosed_iUnion_of_finite fun j => isClosed_Icc
    rw [← hK_closed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    set H := chiralMathieuCLM ((p : ℝ) / (q : ℝ)) θ
    have hH_sa : IsSelfAdjoint H := isSelfAdjoint_chiralMathieuCLM _ _
    set η : ℝ := ε / 4
    have hη : 0 < η := by positivity
    obtain ⟨u, hu0, hu_app⟩ :=
      exists_approx_eigen_of_mem_spectrum hH_sa hE (show 0 < η / 2 by positivity)
    -- Truncate `u` to finitely many `q`-blocks `|r| ≤ N`
    have hpos2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
    have hu_sum : Summable fun n : ℤ => ‖u n‖ ^ 2 := by
      simpa only [h2, Real.rpow_two] using (lp.memℓp u).summable hpos2
    have hu_norm : ‖u‖ ^ 2 = ∑' n : ℤ, ‖u n‖ ^ 2 := by
      simpa only [h2, Real.rpow_two] using lp.norm_rpow_eq_tsum hpos2 u
    -- Define block truncation `uN` supported on `ℓ + r*q + j` with `|r| ≤ N`
    let truncB (N : ℕ) : EllTwo :=
      ⟨fun n =>
          if ℓ - (N : ℤ) * (q : ℤ) ≤ n ∧ n < ℓ + ((N : ℤ) + 1) * (q : ℤ) then u n else 0, by
        refine (lp.memℓp u).mono' fun n => ?_
        split_ifs <;> simp⟩
    have htrunc_tend : Filter.Tendsto (fun N : ℕ => truncB N) Filter.atTop (nhds u) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      have hhas := Metric.tendsto_nhds.mp hu_sum.hasSum (δ ^ 2 / 2) (by positivity)
      rw [SummationFilter.unconditional_filter, Filter.eventually_atTop] at hhas
      obtain ⟨F, hF⟩ := hhas
      -- Pick `N` large enough that `F ⊆ Ico (ℓ - N q) (ℓ + (N + 1) q)`
      set B : ℕ := F.sup (fun n : ℤ => (n - ℓ).natAbs) + 1
      refine Filter.eventually_atTop.mpr ⟨B, fun N hN => ?_⟩
      have hFsub : F ⊆ Finset.Ico (ℓ - (N : ℤ) * (q : ℤ)) (ℓ + ((N : ℤ) + 1) * (q : ℤ)) := by
        intro n hn
        have hle : (n - ℓ).natAbs < B :=
          Nat.lt_succ_of_le (Finset.le_sup (f := fun n : ℤ => (n - ℓ).natAbs) hn)
        have hle' : ((n - ℓ).natAbs : ℤ) ≤ (N : ℤ) := by omega
        have hq1 : (1 : ℤ) ≤ (q : ℤ) := by omega
        simp only [Finset.mem_Ico]
        have habs : -(N : ℤ) ≤ n - ℓ ∧ n - ℓ ≤ (N : ℤ) := by omega
        constructor <;> nlinarith
      set S_N := Finset.Ico (ℓ - (N : ℤ) * (q : ℤ)) (ℓ + ((N : ℤ) + 1) * (q : ℤ))
      have hdist_sq : dist (truncB N) u ^ 2 ≤ ∑' n : ℤ, ‖u n‖ ^ 2 - ∑ n ∈ S_N, ‖u n‖ ^ 2 := by
        rw [dist_eq_norm]
        have hnorm_diff : ‖truncB N - u‖ ^ 2 = ∑' n : ℤ, ‖(truncB N - u) n‖ ^ 2 := by
          simpa only [h2, Real.rpow_two] using lp.norm_rpow_eq_tsum hpos2 (truncB N - u)
        rw [hnorm_diff]
        have hdiff_sum : Summable fun n : ℤ => ‖(truncB N - u) n‖ ^ 2 := by
          simpa only [h2, Real.rpow_two] using (lp.memℓp (truncB N - u)).summable hpos2
        have hpt : ∀ n : ℤ,
            ‖(truncB N - u) n‖ ^ 2 + (if n ∈ S_N then ‖u n‖ ^ 2 else 0) = ‖u n‖ ^ 2 := by
          intro n
          change ‖(if ℓ - (N : ℤ) * (q : ℤ) ≤ n ∧ n < ℓ + ((N : ℤ) + 1) * (q : ℤ)
              then u n else 0) - u n‖ ^ 2 +
            (if n ∈ S_N then ‖u n‖ ^ 2 else 0) = ‖u n‖ ^ 2
          by_cases hn : n ∈ S_N
          · have hn' : ℓ - (N : ℤ) * (q : ℤ) ≤ n ∧ n < ℓ + ((N : ℤ) + 1) * (q : ℤ) :=
              Finset.mem_Ico.mp hn
            simp only [hn, eq_true hn', ↓reduceIte, sub_self, norm_zero, ne_eq,
              OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
          · have hn' : ¬(ℓ - (N : ℤ) * (q : ℤ) ≤ n ∧ n < ℓ + ((N : ℤ) + 1) * (q : ℤ)) :=
              fun h => hn (Finset.mem_Ico.mpr h)
            simp only [hn, hn', ↓reduceIte, zero_sub, norm_neg, add_zero]
        have hfin_sum : Summable fun n : ℤ => if n ∈ S_N then ‖u n‖ ^ 2 else 0 :=
          summable_of_ne_finset_zero (s := S_N) fun n hn => by simp [hn]
        have hadd := hdiff_sum.tsum_add hfin_sum
        simp_rw [hpt] at hadd
        have htsum_eq : (∑' n : ℤ, if n ∈ S_N then ‖u n‖ ^ 2 else 0) = ∑ n ∈ S_N, ‖u n‖ ^ 2 := by
          rw [tsum_eq_sum (s := S_N) fun n hn => by simp [hn]]
          exact Finset.sum_congr rfl fun n hn => by simp [hn]
        rw [htsum_eq] at hadd
        linarith
      have hclose := hF S_N hFsub
      rw [Real.dist_eq, abs_lt] at hclose
      have hsq_lt : dist (truncB N) u ^ 2 < δ ^ 2 := by linarith
      exact lt_of_pow_lt_pow_left₀ 2 hδ.le hsq_lt
    -- Pick large `N` so `uN = truncB N` is nonzero and `‖(H - E • 1) uN‖ ≤ η * ‖uN‖`
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hcont_norm : Filter.Tendsto (fun N => ‖truncB N‖) Filter.atTop (nhds ‖u‖) :=
      continuous_norm.continuousAt.tendsto.comp htrunc_tend
    have hcont_res : Filter.Tendsto (fun N => ‖(H - (E : ℂ) • 1) (truncB N)‖) Filter.atTop
        (nhds ‖(H - (E : ℂ) • 1) u‖) :=
      (continuous_norm.comp (H - (E : ℂ) • 1).continuous).continuousAt.tendsto.comp htrunc_tend
    have hcomb_tend : Filter.Tendsto
        (fun N => η * ‖truncB N‖ - ‖(H - (E : ℂ) • 1) (truncB N)‖) Filter.atTop
        (nhds (η * ‖u‖ - ‖(H - (E : ℂ) • 1) u‖)) :=
      (tendsto_const_nhds.mul hcont_norm).sub hcont_res
    have hev1 := hcont_norm.eventually (Ioi_mem_nhds hu_pos)
    have hev2 :=
      hcomb_tend.eventually (Ioi_mem_nhds (by nlinarith : 0 < η * ‖u‖ - ‖(H - (E : ℂ) • 1) u‖))
    obtain ⟨N, hN_pos, hN_app⟩ := (hev1.and hev2).exists
    set uN : EllTwo := truncB N
    -- Block-support properties of `uN` and `(H - E • 1) uN`
    have hsupp_uN : ∀ (r : ℤ) (j : Fin q), (N : ℤ) < |r| →
        uN (ℓ + r * (q : ℤ) + (j : ℕ)) = 0 := by
      intro r j hr
      change (if ℓ - (N : ℤ) * (q : ℤ) ≤ ℓ + r * (q : ℤ) + (j : ℕ) ∧
          ℓ + r * (q : ℤ) + (j : ℕ) < ℓ + ((N : ℤ) + 1) * (q : ℤ) then u _ else 0) = 0
      have hno : ¬(ℓ - (N : ℤ) * (q : ℤ) ≤ ℓ + r * (q : ℤ) + (j : ℕ) ∧
          ℓ + r * (q : ℤ) + (j : ℕ) < ℓ + ((N : ℤ) + 1) * (q : ℤ)) := by
        intro ⟨h1, h2⟩
        have hj1 : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := Int.natCast_nonneg _
        have hj2 : ((j : ℕ) : ℤ) < (q : ℤ) := Int.ofNat_lt.mpr j.isLt
        rcases le_or_gt 0 r with hr0 | hr0
        · rw [abs_of_nonneg hr0] at hr
          have : ((N : ℤ) + 1) * (q : ℤ) ≤ r * (q : ℤ) := by nlinarith
          linarith
        · rw [abs_of_neg hr0] at hr
          have : r * (q : ℤ) + (q : ℤ) ≤ -(N : ℤ) * (q : ℤ) := by nlinarith
          linarith
      simp only [hno, ↓reduceIte]
    have hsupp_res : ∀ (r : ℤ) (j : Fin q), ((N + 1 : ℕ) : ℤ) < |r| →
        (H - (E : ℂ) • 1) uN (ℓ + r * (q : ℤ) + (j : ℕ)) = 0 := by
      intro r j hr
      have hu0' : ∀ n : ℤ, n < ℓ - (N : ℤ) * (q : ℤ) ∨ ℓ + ((N : ℤ) + 1) * (q : ℤ) ≤ n →
          uN n = 0 := fun n hn => by
        change (if ℓ - (N : ℤ) * (q : ℤ) ≤ n ∧ n < ℓ + ((N : ℤ) + 1) * (q : ℤ)
            then u n else 0) = 0
        simp only [show ¬(ℓ - (N : ℤ) * (q : ℤ) ≤ n ∧ n < ℓ + ((N : ℤ) + 1) * (q : ℤ)) by omega,
          ↓reduceIte]
      change H uN (ℓ + r * (q : ℤ) + (j : ℕ)) - (E : ℂ) * uN (ℓ + r * (q : ℤ) + (j : ℕ)) = 0
      simp only [H, chiralMathieuCLM_apply]
      have hj1 : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := Int.natCast_nonneg _
      have hj2 : ((j : ℕ) : ℤ) < (q : ℤ) := Int.ofNat_lt.mpr j.isLt
      have hfar : ∀ d : ℤ, |d| ≤ 1 →
          (ℓ + r * (q : ℤ) + (j : ℕ) + d < ℓ - (N : ℤ) * (q : ℤ)) ∨
          (ℓ + ((N : ℤ) + 1) * (q : ℤ) ≤ ℓ + r * (q : ℤ) + (j : ℕ) + d) := fun d hd => by
        have hd' := abs_le.mp hd
        rcases le_or_gt 0 r with hr0 | hr0
        · right
          rw [abs_of_nonneg hr0] at hr
          have hr2 : (N : ℤ) + 2 ≤ r := by omega
          nlinarith
        · left
          rw [abs_of_neg hr0] at hr
          have hr2 : r ≤ -(N : ℤ) - 2 := by omega
          nlinarith
      rw [hu0' _ (hfar 1 (by norm_num)),
        hu0' _ (by simpa [sub_eq_add_neg] using hfar (-1) (by norm_num)),
        hu0' _ (by simpa using hfar 0 (by norm_num))]
      ring
    -- Discrete Parseval over `M = 2*(N+1) + 3` values of `κ_m = m / (M * q)`
    set M : ℕ := 2 * (N + 1) + 3
    set S : Finset ℤ := Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ)
    let κ_m (m : Fin M) : ℝ := ((m : ℕ) : ℝ) / ((M : ℝ) * (q : ℝ))
    let v_m (m : Fin M) (j : Fin q) : ℂ :=
      ∑ r ∈ S, uN (ℓ + r * (q : ℤ) + (j : ℕ)) * e2pi (-((r : ℝ) * ((q : ℝ) * κ_m m)))
    -- Helper: `∑_{m, j} ‖slice(w)‖² = M * ‖w‖²` for any `w : EllTwo` supported on `|r| ≤ N + 1`
    have hparseval_block : ∀ w : EllTwo,
        (∀ (r : ℤ) (j : Fin q), ((N + 1 : ℕ) : ℤ) < |r| → w (ℓ + r * (q : ℤ) + (j : ℕ)) = 0) →
        (∑ m : Fin M, ∑ j : Fin q,
            ‖∑ r ∈ S, w (ℓ + r * (q : ℤ) + (j : ℕ)) *
                e2pi (-((r : ℝ) * ((q : ℝ) * κ_m m)))‖ ^ 2) =
          (M : ℝ) * ‖w‖ ^ 2 := fun w hw_supp => by
      rw [Finset.sum_comm]
      have harg : ∀ (r : ℤ) (m : Fin M),
          (r : ℝ) * ((q : ℝ) * κ_m m) = (r : ℝ) * ((m : ℕ) : ℝ) / (M : ℝ) := fun r m => by
        dsimp only [κ_m]; field_simp [hqpos.ne']
      simp_rw [harg]
      have hper_j : ∀ j : Fin q,
          (∑ m : Fin M, ‖∑ r ∈ S, w (ℓ + r * (q : ℤ) + (j : ℕ)) *
              e2pi (-((r : ℝ) * ((m : ℕ) : ℝ) / (M : ℝ)))‖ ^ 2) =
            (M : ℝ) * ∑ r ∈ S, ‖w (ℓ + r * (q : ℤ) + (j : ℕ))‖ ^ 2 := fun j =>
        chiral_discrete_parseval (N + 1) (fun r => w (ℓ + r * (q : ℤ) + (j : ℕ)))
      simp_rw [hper_j, ← Finset.mul_sum]
      congr 1
      -- Biject `S × Fin q` with `Ico (ℓ - (N+1)*q) (ℓ + (N+2)*q)` and equate to `‖w‖²`
      have hw_norm : ‖w‖ ^ 2 = ∑' n : ℤ, ‖w n‖ ^ 2 := by
        simpa only [h2, Real.rpow_two] using lp.norm_rpow_eq_tsum hpos2 w
      rw [hw_norm]
      set T_S : Finset ℤ := Finset.Ico (ℓ - ((N + 1 : ℕ) : ℤ) * (q : ℤ))
        (ℓ + (((N + 1 : ℕ) : ℤ) + 1) * (q : ℤ))
      rw [tsum_eq_sum (s := T_S)]
      · rw [Finset.sum_comm]
        have hbij : ∑ r ∈ S, ∑ j : Fin q, ‖w (ℓ + r * (q : ℤ) + (j : ℕ))‖ ^ 2 =
            ∑ p ∈ S ×ˢ (Finset.univ : Finset (Fin q)),
              ‖w (ℓ + p.1 * (q : ℤ) + (p.2 : ℕ))‖ ^ 2 :=
          (Finset.sum_product S Finset.univ
            (fun p : ℤ × Fin q => ‖w (ℓ + p.1 * (q : ℤ) + (p.2 : ℕ))‖ ^ 2)).symm
        rw [hbij]
        refine Finset.sum_bij (fun p _ => ℓ + p.1 * (q : ℤ) + (p.2 : ℕ)) ?_ ?_ ?_ ?_
        · intro ⟨r, j⟩ hp
          simp only [Finset.mem_product, S, Finset.mem_Icc, Finset.mem_univ, and_true] at hp
          simp only [T_S, Finset.mem_Ico]
          have hj1 : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := Int.natCast_nonneg _
          have hj2 : ((j : ℕ) : ℤ) < (q : ℤ) := Int.ofNat_lt.mpr j.isLt
          constructor <;> nlinarith
        · intro ⟨r₁, j₁⟩ _ ⟨r₂, j₂⟩ _ heq
          dsimp only at heq
          have hj1 : (0 : ℤ) ≤ ((j₁ : ℕ) : ℤ) ∧ ((j₁ : ℕ) : ℤ) < (q : ℤ) :=
            ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr j₁.isLt⟩
          have hj2 : (0 : ℤ) ≤ ((j₂ : ℕ) : ℤ) ∧ ((j₂ : ℕ) : ℤ) < (q : ℤ) :=
            ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr j₂.isLt⟩
          have hqZ : (0 : ℤ) < (q : ℤ) := by omega
          have hr : r₁ = r₂ := by nlinarith
          subst hr
          have hj : j₁ = j₂ := Fin.ext (by omega)
          subst hj; rfl
        · intro n hn
          simp only [T_S, Finset.mem_Ico] at hn
          set r : ℤ := (n - ℓ) / (q : ℤ)
          set rem : ℤ := (n - ℓ) % (q : ℤ)
          have hqZ : (0 : ℤ) < (q : ℤ) := by omega
          have hrem_nn : 0 ≤ rem := Int.emod_nonneg (n - ℓ) hqZ.ne'
          have hrem_lt : rem < (q : ℤ) := Int.emod_lt_of_pos (n - ℓ) hqZ
          have hdiv : (n - ℓ) = r * (q : ℤ) + rem := by
            have := Int.mul_ediv_add_emod (n - ℓ) (q : ℤ)
            linarith
          set j : Fin q := ⟨rem.toNat, by omega⟩
          refine ⟨(r, j), ?_, ?_⟩
          · simp only [Finset.mem_product, S, Finset.mem_Icc, Finset.mem_univ, and_true]
            constructor <;> nlinarith
          · have hj_eq : ((j : ℕ) : ℤ) = rem := Int.toNat_of_nonneg hrem_nn
            linarith
        · intro _ _; rfl
      · intro n hn
        simp only [T_S, Finset.mem_Ico, not_and_or, not_lt, not_le] at hn
        set r : ℤ := (n - ℓ) / (q : ℤ)
        set rem : ℤ := (n - ℓ) % (q : ℤ)
        have hqZ : (0 : ℤ) < (q : ℤ) := by omega
        have hrem_nn : 0 ≤ rem := Int.emod_nonneg (n - ℓ) hqZ.ne'
        have hrem_lt : rem < (q : ℤ) := Int.emod_lt_of_pos (n - ℓ) hqZ
        have hdiv : n = ℓ + r * (q : ℤ) + rem := by
          have := Int.mul_ediv_add_emod (n - ℓ) (q : ℤ)
          linarith
        set j : Fin q := ⟨rem.toNat, by omega⟩
        have hj_eq : ((j : ℕ) : ℤ) = rem := Int.toNat_of_nonneg hrem_nn
        have hn_eq : n = ℓ + r * (q : ℤ) + (j : ℕ) := by linarith
        have hr_big : ((N + 1 : ℕ) : ℤ) < |r| := by
          rcases hn with hlt | hge
          · have : r < -((N + 1 : ℕ) : ℤ) := by nlinarith
            rw [abs_of_neg (by omega)]; omega
          · have : ((N + 1 : ℕ) : ℤ) < r := by nlinarith
            rw [abs_of_pos (by omega)]; omega
        rw [hn_eq, hw_supp r j hr_big]; simp
    have hP1 : (∑ m : Fin M, ∑ j : Fin q, ‖v_m m j‖ ^ 2) = (M : ℝ) * ‖uN‖ ^ 2 :=
      hparseval_block uN (fun r j hr => hsupp_uN r j (by omega))
    have hP2 : (∑ m : Fin M, ∑ j : Fin q,
        ‖(chiralFloquetMatrix q (p : ℤ) θ (κ_m m) ℓ *ᵥ v_m m) j - (E : ℂ) * v_m m j‖ ^ 2) =
        (M : ℝ) * ‖(H - (E : ℂ) • 1) uN‖ ^ 2 := by
      have hslice_eq : ∀ (m : Fin M) (j : Fin q),
          (chiralFloquetMatrix q (p : ℤ) θ (κ_m m) ℓ *ᵥ v_m m) j - (E : ℂ) * v_m m j =
            ∑ r ∈ S, (H - (E : ℂ) • 1) uN (ℓ + r * (q : ℤ) + (j : ℕ)) *
              e2pi (-((r : ℝ) * ((q : ℝ) * κ_m m))) := fun m j => by
        have h1 := congrFun (chiralFloquetMatrix_mulVec_blochSlice hq (p : ℤ) θ (κ_m m) ℓ N uN
          hsupp_uN) j
        rw [h1]
        change (∑ r ∈ S, H uN (ℓ + r * (q : ℤ) + (j : ℕ)) *
            e2pi (-((r : ℝ) * ((q : ℝ) * κ_m m)))) -
          (E : ℂ) * (∑ r ∈ S, uN (ℓ + r * (q : ℤ) + (j : ℕ)) *
            e2pi (-((r : ℝ) * ((q : ℝ) * κ_m m)))) =
          ∑ r ∈ S, (H uN (ℓ + r * (q : ℤ) + (j : ℕ)) -
              (E : ℂ) * uN (ℓ + r * (q : ℤ) + (j : ℕ))) *
            e2pi (-((r : ℝ) * ((q : ℝ) * κ_m m)))
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => by ring
      simp_rw [hslice_eq]
      exact hparseval_block ((H - (E : ℂ) • 1) uN) hsupp_res
    -- Pigeonhole over `m : Fin M`: find `m₀` with `‖(B_m₀ - E I) v_m₀‖² < (2 η)² ‖v_m₀‖²`
    have hsum_pos : 0 < ∑ m : Fin M,
        ((2 * η) ^ 2 * (∑ j : Fin q, ‖v_m m j‖ ^ 2) -
          ∑ j : Fin q, ‖(chiralFloquetMatrix q (p : ℤ) θ (κ_m m) ℓ *ᵥ v_m m) j -
            (E : ℂ) * v_m m j‖ ^ 2) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hP1, hP2]
      have hsq_app : ‖(H - (E : ℂ) • 1) uN‖ ^ 2 ≤ η ^ 2 * ‖uN‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖(H - (E : ℂ) • 1) uN‖ ≤ η * ‖uN‖) 2
        simpa [mul_pow] using this
      have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      have huN_sq : 0 < ‖uN‖ ^ 2 := sq_pos_of_pos hN_pos
      have hη_sq : 0 < η ^ 2 := sq_pos_of_pos hη
      have hM_mul := mul_le_mul_of_nonneg_left hsq_app hM_pos.le
      have hpos3 : 0 < (M : ℝ) * (η ^ 2 * ‖uN‖ ^ 2) := by positivity
      have h4 : (2 * η) ^ 2 * ((M : ℝ) * ‖uN‖ ^ 2) = 4 * ((M : ℝ) * (η ^ 2 * ‖uN‖ ^ 2)) := by ring
      linarith
    obtain ⟨m₀, -, hm₀⟩ : ∃ m₀ ∈ (Finset.univ : Finset (Fin M)),
        0 < (2 * η) ^ 2 * (∑ j : Fin q, ‖v_m m₀ j‖ ^ 2) -
          ∑ j : Fin q, ‖(chiralFloquetMatrix q (p : ℤ) θ (κ_m m₀) ℓ *ᵥ v_m m₀) j -
            (E : ℂ) * v_m m₀ j‖ ^ 2 := by
      by_contra hall
      push Not at hall
      have hle0 := Finset.sum_nonpos fun m hm => hall m hm
      linarith
    have hv_pos : 0 < ∑ j : Fin q, ‖v_m m₀ j‖ ^ 2 := by
      have hnn : 0 ≤ ∑ j : Fin q, ‖(chiralFloquetMatrix q (p : ℤ) θ (κ_m m₀) ℓ *ᵥ v_m m₀) j -
          (E : ℂ) * v_m m₀ j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h2η : 0 < (2 * η) ^ 2 := by positivity
      nlinarith
    obtain ⟨j₀, hj₀⟩ := exists_eigenvalues₀_dist_le_of_approx_eigen
      (isHermitian_chiralFloquetMatrix q (p : ℤ) θ (κ_m m₀) ℓ) (v_m m₀) hv_pos E
      (r := 2 * η) (by positivity) (by linarith)
    set y : ℝ := (isHermitian_chiralFloquetMatrix q (p : ℤ) θ (κ_m m₀) ℓ).eigenvalues₀ j₀
    -- Show `y ∈ K` by matching `sin(2π q θ) * cos(2π q κ_m₀) = 1 * cos(2π q κ')` via `Real.arccos`!
    set t : ℝ := Real.sin (2 * Real.pi * (q : ℝ) * θ) * Real.cos (2 * Real.pi * (q : ℝ) * κ_m m₀)
    have ht_mem : t ∈ Set.Icc (-1 : ℝ) 1 := by
      have hs := Real.abs_sin_le_one (2 * Real.pi * (q : ℝ) * θ)
      have hc := Real.abs_cos_le_one (2 * Real.pi * (q : ℝ) * κ_m m₀)
      have habs : |t| ≤ 1 := by
        dsimp only [t]
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans hc
      exact abs_le.mp habs
    set κ' : ℝ := Real.arccos t / (2 * Real.pi * (q : ℝ))
    have hκ'_mem : κ' ∈ Set.Icc (0 : ℝ) (1 / (2 * (q : ℝ))) := by
      refine ⟨div_nonneg (Real.arccos_nonneg t) (by positivity), ?_⟩
      dsimp only [κ']
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have harc := Real.arccos_le_pi t
      nlinarith [Real.pi_pos]
    have hdet_y : ((y : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) -
        chiralFloquetMatrix q (p : ℤ) θ₀ κ' ℓ).det = 0 := by
      have hdet0 : ((y : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) -
          chiralFloquetMatrix q (p : ℤ) θ (κ_m m₀) ℓ).det = 0 :=
        (exists_eigenvalues₀_eq_iff_det_eq_zero _ y).mp ⟨j₀, rfl⟩
      rw [det_chiralFloquetMatrix_eq_chiralChambers hq hodd hpq] at hdet0 ⊢
      have hsin0 : Real.sin (2 * Real.pi * (q : ℝ) * θ₀) = 1 := by
        have : 2 * Real.pi * (q : ℝ) * θ₀ = Real.pi / 2 := by
          dsimp [θ₀]; field_simp [hqpos.ne']; ring
        rw [this, Real.sin_pi_div_two]
      have hcos' : Real.cos (2 * Real.pi * (q : ℝ) * κ') = t := by
        have : 2 * Real.pi * (q : ℝ) * κ' = Real.arccos t := by
          dsimp [κ']; field_simp [hqpos.ne', Real.pi_ne_zero]
        rw [this, Real.cos_arccos ht_mem.1 ht_mem.2]
      rw [hsin0, one_mul, hcos']
      exact hdet0
    obtain ⟨j', hj'⟩ := (exists_eigenvalues₀_eq_iff_det_eq_zero _ y).mpr hdet_y
    have hy_in_uIcc : y ∈ Set.uIcc (lam0 (idx.symm j')) (lam1 (idx.symm j')) := by
      have himg := image_Icc_eq_uIcc_of_continuousOn_injOn
        (f := fun κ => (isHermitian_chiralFloquetMatrix q (p : ℤ) θ₀ κ ℓ).eigenvalues₀ j')
        (by positivity : (0 : ℝ) ≤ 1 / (2 * (q : ℝ)))
        (continuous_chiralFloquet_eigenvalues₀ q (p : ℤ) θ₀ ℓ j').continuousOn
        (injOn_chiralFloquet_eigenvalues₀ hq hodd hpq j')
      have hlam0 : lam0 (idx.symm j') =
          (isHermitian_chiralFloquetMatrix q (p : ℤ) θ₀ 0 ℓ).eigenvalues₀ j' := by
        simp [lam0]
      have hlam1 : lam1 (idx.symm j') =
          (isHermitian_chiralFloquetMatrix q (p : ℤ) θ₀ (1 / (2 * (q : ℝ))) ℓ).eigenvalues₀ j' := by
        simp [lam1]
      rw [hlam0, hlam1, ← himg]
      exact ⟨κ', hκ'_mem, hj'⟩
    have hy_in_K : y ∈ K := Set.mem_iUnion.mpr ⟨idx.symm j', hy_in_uIcc⟩
    refine ⟨y, hy_in_K, ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have : 2 * η < ε := by dsimp [η]; linarith
    linarith

/-- Adding an integer to the frequency leaves `chiralMathieuCLM` unchanged. -/
public theorem chiralMathieuCLM_add_int (α : ℝ) (k : ℤ) (θ : ℝ) :
    chiralMathieuCLM (α + (k : ℝ)) θ = chiralMathieuCLM α θ := by
  ext u n
  simp only [chiralMathieuCLM_apply]
  have hhop : ∀ m : ℤ, chiralHopping (α + (k : ℝ)) θ m = chiralHopping α θ m := fun m => by
    unfold chiralHopping
    have harg : 2 * Real.pi * (θ + (m : ℝ) * (α + (k : ℝ))) =
        2 * Real.pi * (θ + (m : ℝ) * α) + ((m * k : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [harg, Real.sin_add_int_mul_two_pi]
  rw [hhop, hhop]

/-- **Integer-numerator version of the rational chiral interval cover:**
For every odd `q ≥ 3` and `p : ℤ` with `IsCoprime p (q : ℤ)`, there exist `q` closed intervals
of total length at most `4 * π / q` covering `σ(chiralMathieuCLM (p / q) θ)` for ALL `θ : ℝ`. -/
public theorem exists_chiral_rational_interval_cover_int {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q)
    {p : ℤ} (hpq : IsCoprime p (q : ℤ)) :
    ∃ (a b : Fin q → ℝ),
      (∀ j, a j ≤ b j) ∧
      (∑ j : Fin q, (b j - a j) ≤ 4 * Real.pi / (q : ℝ)) ∧
      (∀ (θ : ℝ) (E : ℝ), (E : ℂ) ∈ spectrum ℂ (chiralMathieuCLM ((p : ℝ) / (q : ℝ)) θ) →
        ∃ j : Fin q, E ∈ Set.Icc (a j) (b j)) := by
  have hqZ : (0 : ℤ) < (q : ℤ) := by omega
  set r : ℤ := p % (q : ℤ)
  have hr_nn : 0 ≤ r := Int.emod_nonneg p hqZ.ne'
  set p₀ : ℕ := r.toNat
  have hp₀_eq : (p₀ : ℤ) = r := Int.toNat_of_nonneg hr_nn
  have hdiv : p = (q : ℤ) * (p / (q : ℤ)) + (p₀ : ℤ) := by
    rw [hp₀_eq]; exact (Int.mul_ediv_add_emod p (q : ℤ)).symm
  have hcopZ : IsCoprime (p₀ : ℤ) (q : ℤ) := by
    obtain ⟨u, v, huv⟩ := hpq
    refine ⟨u, v + u * (p / (q : ℤ)), ?_⟩
    rw [hdiv] at huv
    linear_combination huv
  have hcopN : p₀.Coprime q := Int.isCoprime_iff_nat_coprime.mp hcopZ
  obtain ⟨a, b, hab, hlen, hcov⟩ := exists_chiral_rational_interval_cover hq hodd hcopN
  refine ⟨a, b, hab, hlen, fun θ E hE => ?_⟩
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hfreq : (p : ℝ) / (q : ℝ) = (p₀ : ℝ) / (q : ℝ) + ((p / (q : ℤ) : ℤ) : ℝ) := by
    have hdivR : (p : ℝ) = (q : ℝ) * ((p / (q : ℤ) : ℤ) : ℝ) + (p₀ : ℝ) := by exact_mod_cast hdiv
    rw [hdivR]; field_simp [hqR]; ring
  rw [hfreq, chiralMathieuCLM_add_int] at hE
  exact hcov θ E hE

end BlochFloquetMeasureBound

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
