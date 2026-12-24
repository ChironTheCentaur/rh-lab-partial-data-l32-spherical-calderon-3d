/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
public import MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND

/-!
# Uniform `ℓ²` bound on the inverse frame-general Faddeev symbol (3D)

Rung 1 of extending plane-wave uniqueness (#747) from bounded to square-integrable contrasts.
The Faddeev–Hähner CGO remainder of `CGOProductsCompleteness3D` is built by a Neumann series in
`L²(𝕋³)` with `‖G_{ζ,b}‖_{L²→L²} ≤ L/(2πc)`; that needs a bounded contrast. For an `L²` contrast
the remainder must be built in a space of bounded functions, and the estimate that makes this
possible is `‖G f‖_∞ ≤ Σ_n ‖λ_n‖⁻¹ ‖f̂_n‖ ≤ (Σ_n ‖λ_n‖⁻²)^{1/2} ‖f‖_{L²}`. This file proves the
lattice sum `Σ_{n ∈ ℤ³} ‖λ_n(ζ, b)‖⁻²` is finite and bounded **uniformly** in every Faddeev
admissible `ζ` with `ζ · ζ = k²` at level `c ≥ 1`, for fixed `k` and box size `L`.

## Route (as for Hähner's symbol in `SquareIntegrableContrastUniqueContinuation3DND`)

With `ν = ν_L(n)`, `a_j = ⟨Re ζ, b_j⟩` and `Im ζ = β b₂`:
`Re λ_n = |ν|² + 2 a·ν`, `Im λ_n = 2 β ν₂`, and `|a|² = β² + k²`.

* **Far** (`|ν|² ≥ 16 |a|²`): `Re λ_n ≥ |ν|²/2`, so `‖λ_n‖⁻² ≤ 196 (L/2π)⁴ ∏ⱼ (1 + nⱼ²)^{-2/3}`
  (AM-GM), summable over `ℤ³`.
* **Near** (`|ν|² < 16 |a|²`): `|n₀|, |n₁| ≤ t = 2L|a|/π`, and `‖λ_n‖⁻² ≤ (Im λ_n)⁻² ≤
  2 (L/2π)² β⁻² (1 + n₂²)⁻¹`; summing the box gives `(2t + 1)² β⁻² = O(1 + k²)` for `|β| ≥ 1`.

## Main results

* `faddeevEigG_re`: the real part of the symbol.
* `inv_normSq_faddeevEigG_le`: the pointwise far + near bound.
* **`summable_and_tsum_inv_normSq_faddeevEigG_le`**: `∃ C, ∀` admissible `ζ` at level `c ≥ 1`
  with `ζ · ζ = k²`, `Σ_n ‖λ_n(ζ, b)‖⁻²` is summable and `≤ C`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.FaddeevLatticeSum3D

open MeasureTheory Filter Topology Metric Set
open scoped RealInnerProductSpace

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND

/-- Real part of the frame-general Faddeev symbol: `Re λ_n = Σⱼ (νⱼ² + 2 ⟨Re ζ, bⱼ⟩ νⱼ)`. -/
theorem faddeevEigG_re (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ)
    (n : Fin 3 → ℤ) :
    (faddeevEigG ζ b L n).re =
      ∑ j : Fin 3, (shiftedFreq L n j ^ 2 + 2 * ⟪ζ.re, b j⟫ * shiftedFreq L n j) := by
  unfold faddeevEigG
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [evalR, Complex.mul_re, sq]

/-- `|Re ζ|² = β² + k²` for `ζ · ζ = k²` and `Im ζ = β b₂`. -/
theorem sum_sq_inner_re (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) {k β : ℝ}
    (hζ : cdot ζ ζ = (k : ℂ) ^ 2) (him : ζ.im = β • b 2) :
    ∑ j : Fin 3, ⟪ζ.re, b j⟫ ^ 2 = β ^ 2 + k ^ 2 := by
  have hre : ∑ j : Fin 3, ⟪ζ.re, b j⟫ ^ 2 = ⟪ζ.re, ζ.re⟫ := by
    rw [← b.sum_inner_mul_inner ζ.re ζ.re]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sq, real_inner_comm (b j) ζ.re]
  have h1 := congrArg Complex.re hζ
  simp only [cdot, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero] at h1
  have hk : ((k : ℂ) ^ 2).re = k ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hk] at h1
  have him2 : ⟪ζ.im, ζ.im⟫ = β ^ 2 := by
    rw [him, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      b.orthonormal.1 2]
    ring
  rw [hre]
  simp only [add_zero] at h1
  linarith

/-- Cauchy–Schwarz for three terms. -/
theorem sq_sum3_mul_le (a ν : Fin 3 → ℝ) :
    (∑ j, a j * ν j) ^ 2 ≤ (∑ j, a j ^ 2) * ∑ j, ν j ^ 2 := by
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (a 0 * ν 1 - a 1 * ν 0), sq_nonneg (a 0 * ν 2 - a 2 * ν 0),
    sq_nonneg (a 1 * ν 2 - a 2 * ν 1)]

/-- `Σⱼ νⱼ² = (2π/L)² (n₀² + n₁² + (n₂ + ½)²)`. -/
theorem sum_sq_shiftedFreq (L : ℝ) (n : Fin 3 → ℤ) :
    ∑ j : Fin 3, shiftedFreq L n j ^ 2 =
      (2 * Real.pi / L) ^ 2 * ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2 + ((n 2 : ℝ) + 1 / 2) ^ 2) := by
  simp only [Fin.sum_univ_three, shiftedFreq]
  simp
  ring

/-- `1 + m² ≤ 8 (m + ½)²` for integers. -/
theorem latticeWeight_le_eight_sq (m : ℤ) : latticeWeight m ≤ 8 * ((m : ℝ) + 1 / 2) ^ 2 := by
  have := (odd_sq_bounds m).2
  nlinarith

/-- The three weights are dominated by the shifted squared radius. -/
theorem sum_latticeWeight_le (n : Fin 3 → ℤ) :
    latticeWeight (n 0) + latticeWeight (n 1) + latticeWeight (n 2) ≤
      21 * ((n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2 + ((n 2 : ℝ) + 1 / 2) ^ 2) := by
  have h2 := latticeWeight_le_eight_sq (n 2)
  have h1 := (odd_sq_bounds (n 2)).1
  unfold latticeWeight at h2 ⊢
  nlinarith [sq_nonneg (n 0 : ℝ), sq_nonneg (n 1 : ℝ)]

/-- Shifted squared radius `Q_n = n₀² + n₁² + (n₂ + ½)² ≥ ¼`. -/
def shiftedRadSq (n : Fin 3 → ℤ) : ℝ := (n 0 : ℝ) ^ 2 + (n 1 : ℝ) ^ 2 + ((n 2 : ℝ) + 1 / 2) ^ 2

theorem quarter_le_shiftedRadSq (n : Fin 3 → ℤ) : 1 / 4 ≤ shiftedRadSq n := by
  have h1 := (odd_sq_bounds (n 2)).1
  unfold shiftedRadSq
  nlinarith [sq_nonneg (n 0 : ℝ), sq_nonneg (n 1 : ℝ)]

/-- Far-region weight bound `Q_n⁻² ≤ 49 ∏ⱼ (1 + nⱼ²)^{-2/3}`. -/
theorem inv_sq_shiftedRadSq_le (n : Fin 3 → ℤ) :
    (shiftedRadSq n ^ 2)⁻¹ ≤ 49 * (latticeWeight (n 0) ^ (-(2 / 3) : ℝ) *
      latticeWeight (n 1) ^ (-(2 / 3) : ℝ) * latticeWeight (n 2) ^ (-(2 / 3) : ℝ)) := by
  have ha0 := latticeWeight_pos (n 0)
  have ha1 := latticeWeight_pos (n 1)
  have ha2 := latticeWeight_pos (n 2)
  have hW := sum_latticeWeight_le n
  have hAMGM := inv_sq_sum_le_rpow ha0 ha1 ha2
  have hQ := quarter_le_shiftedRadSq n
  obtain ⟨W, hWdef⟩ : ∃ W, W = latticeWeight (n 0) + latticeWeight (n 1) + latticeWeight (n 2) :=
    ⟨_, rfl⟩
  rw [← hWdef] at hW hAMGM
  have hWpos : 0 < W := by rw [hWdef]; positivity
  have hW' : W / 21 ≤ shiftedRadSq n := by unfold shiftedRadSq; linarith
  have h1 : (shiftedRadSq n ^ 2)⁻¹ ≤ ((W / 21) ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hW' 2)
  have h2 : ((W / 21) ^ 2)⁻¹ = 49 * (9 * (W ^ 2)⁻¹) := by field_simp; norm_num
  rw [h2] at h1
  linarith

/-- `‖z‖⁻² ≤ 4 S⁻²` when `Re z ≥ S/2 > 0`. -/
theorem inv_normSq_le_of_re {z : ℂ} {S : ℝ} (hS : 0 < S) (hre : S / 2 ≤ z.re) :
    (‖z‖ ^ 2)⁻¹ ≤ 4 * (S ^ 2)⁻¹ := by
  have hn : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h1 : (S / 2) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← hn]; nlinarith [sq_nonneg z.im, pow_le_pow_left₀ (by positivity) hre 2]
  calc (‖z‖ ^ 2)⁻¹ ≤ ((S / 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) h1
    _ = 4 * (S ^ 2)⁻¹ := by field_simp; norm_num

/-- `‖z‖⁻² ≤ (Im z)⁻²` when `Im z ≠ 0`. -/
theorem inv_normSq_le_of_im {z : ℂ} (him : z.im ≠ 0) : (‖z‖ ^ 2)⁻¹ ≤ (z.im ^ 2)⁻¹ := by
  have hn : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  exact inv_anti₀ (by positivity) (by rw [← hn]; nlinarith [sq_nonneg z.re])

/-- Real core of the far region: `P² ≤ A S` and `16 A ≤ S` give `S/2 ≤ S + 2P`. -/
theorem half_le_add_two_mul {S P A : ℝ} (hA : 0 ≤ A) (hCS : P ^ 2 ≤ A * S) (hfar : 16 * A ≤ S) :
    S / 2 ≤ S + 2 * P := by
  by_contra h
  push Not at h
  have hS : 0 ≤ S := by linarith
  have h1 : S / 4 < -P := by linarith
  have h2 : (S / 4) ^ 2 < P ^ 2 := by nlinarith
  nlinarith

/-- `Re λ_n = S + 2P` with `S = Σ νⱼ²`, `P = Σ aⱼ νⱼ`. -/
theorem faddeevEigG_re' (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ)
    (n : Fin 3 → ℤ) :
    (faddeevEigG ζ b L n).re = (2 * Real.pi / L) ^ 2 * shiftedRadSq n +
      2 * ∑ j : Fin 3, ⟪ζ.re, b j⟫ * shiftedFreq L n j := by
  rw [faddeevEigG_re, Finset.sum_add_distrib, sum_sq_shiftedFreq, Finset.mul_sum]
  unfold shiftedRadSq
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Far region of the frame-general symbol. -/
theorem inv_normSq_faddeevEigG_le_far {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3}
    {k β : ℝ} (hζ : cdot ζ ζ = (k : ℂ) ^ 2) (him : ζ.im = β • b 2) {L : ℝ} (hL : 0 < L)
    (n : Fin 3 → ℤ) (hfar : 16 * (β ^ 2 + k ^ 2) ≤ (2 * Real.pi / L) ^ 2 * shiftedRadSq n) :
    (‖faddeevEigG ζ b L n‖ ^ 2)⁻¹ ≤
      196 * (L / (2 * Real.pi)) ^ 4 *
        (latticeWeight (n 0) ^ (-(2 / 3) : ℝ) * latticeWeight (n 1) ^ (-(2 / 3) : ℝ) *
          latticeWeight (n 2) ^ (-(2 / 3) : ℝ)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hQ := quarter_le_shiftedRadSq n
  have hAsum := sum_sq_inner_re ζ b hζ him
  have hCS := sq_sum3_mul_le (fun j => ⟪ζ.re, b j⟫) (fun j => shiftedFreq L n j)
  rw [hAsum, sum_sq_shiftedFreq] at hCS
  change _ ≤ (β ^ 2 + k ^ 2) * ((2 * Real.pi / L) ^ 2 * shiftedRadSq n) at hCS
  have hre := half_le_add_two_mul (by positivity) hCS hfar
  rw [← faddeevEigG_re'] at hre
  have hS : 0 < (2 * Real.pi / L) ^ 2 * shiftedRadSq n := by
    have : 0 < shiftedRadSq n := by linarith
    positivity
  refine (inv_normSq_le_of_re hS hre).trans ?_
  have hw := inv_sq_shiftedRadSq_le n
  have e : 4 * (((2 * Real.pi / L) ^ 2 * shiftedRadSq n) ^ 2)⁻¹ =
      4 * (L / (2 * Real.pi)) ^ 4 * (shiftedRadSq n ^ 2)⁻¹ := by
    field_simp
  rw [e]
  calc 4 * (L / (2 * Real.pi)) ^ 4 * (shiftedRadSq n ^ 2)⁻¹
      ≤ 4 * (L / (2 * Real.pi)) ^ 4 * (49 * (latticeWeight (n 0) ^ (-(2 / 3) : ℝ) *
          latticeWeight (n 1) ^ (-(2 / 3) : ℝ) * latticeWeight (n 2) ^ (-(2 / 3) : ℝ))) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by ring

/-- Near region: `|nᵢ| ≤ 2 L √A / π` for `i = 0, 1` when `(2π/L)² Q_n < 16 A`. -/
theorem abs_le_of_near {L A : ℝ} (hL : 0 < L) (hA : 0 ≤ A) (n : Fin 3 → ℤ)
    (hnear : (2 * Real.pi / L) ^ 2 * shiftedRadSq n < 16 * A) (i : Fin 3) (hi : i ≠ 2) :
    |((n i : ℤ) : ℝ)| ≤ 2 * L * Real.sqrt A / Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc : 0 < (2 * Real.pi / L) ^ 2 := by positivity
  have hni : (n i : ℝ) ^ 2 ≤ shiftedRadSq n := by
    unfold shiftedRadSq
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]
      nlinarith [sq_nonneg (n 1 : ℝ), sq_nonneg ((n 2 : ℝ) + 1 / 2)]
    · simp only [Fin.mk_one, Fin.isValue]
      nlinarith [sq_nonneg (n 0 : ℝ), sq_nonneg ((n 2 : ℝ) + 1 / 2)]
    · exact absurd rfl hi
  have e : (2 * L * Real.sqrt A / Real.pi) ^ 2 = 16 * A / (2 * Real.pi / L) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hA]
    field_simp
    ring
  have h16 : (n i : ℝ) ^ 2 ≤ (2 * L * Real.sqrt A / Real.pi) ^ 2 := by
    rw [e, le_div_iff₀ hc]
    nlinarith
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs]
  exact h16

/-- Near region of the frame-general symbol. -/
theorem inv_normSq_faddeevEigG_le_near {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3}
    {β : ℝ} (him : ζ.im = β • b 2) (hβ : β ≠ 0) {L : ℝ} (hL : 0 < L) (n : Fin 3 → ℤ) :
    (‖faddeevEigG ζ b L n‖ ^ 2)⁻¹ ≤
      2 * (L / (2 * Real.pi)) ^ 2 / β ^ 2 * (latticeWeight (n 2))⁻¹ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have him' : (faddeevEigG ζ b L n).im = 2 * β * shiftedFreq L n 2 := faddeevEigG_im ζ b him L n
  have hν2 : shiftedFreq L n 2 = (2 * Real.pi / L) * ((n 2 : ℝ) + 1 / 2) := by
    simp [shiftedFreq]
  have hh : ((n 2 : ℝ) + 1 / 2) ≠ 0 := by
    have h1 := (odd_sq_bounds (n 2)).1
    intro h0; nlinarith
  have hne : (faddeevEigG ζ b L n).im ≠ 0 := by
    rw [him', hν2]
    have : (2 * Real.pi / L) ≠ 0 := by positivity
    exact mul_ne_zero (mul_ne_zero (by norm_num) hβ) (mul_ne_zero this hh)
  refine (inv_normSq_le_of_im hne).trans ?_
  have hw2 := latticeWeight_le_eight_sq (n 2)
  have ha2 := latticeWeight_pos (n 2)
  rw [him', hν2]
  have e : ((2 * β * (2 * Real.pi / L * ((n 2 : ℝ) + 1 / 2))) ^ 2)⁻¹ =
      (L / (2 * Real.pi)) ^ 2 / (4 * β ^ 2) * (((n 2 : ℝ) + 1 / 2) ^ 2)⁻¹ := by
    field_simp
    norm_num
  rw [e]
  have h8 : (((n 2 : ℝ) + 1 / 2) ^ 2)⁻¹ ≤ 8 * (latticeWeight (n 2))⁻¹ := by
    rw [show 8 * (latticeWeight (n 2))⁻¹ = (latticeWeight (n 2) / 8)⁻¹ by field_simp]
    exact inv_anti₀ (by positivity) (by linarith)
  calc (L / (2 * Real.pi)) ^ 2 / (4 * β ^ 2) * (((n 2 : ℝ) + 1 / 2) ^ 2)⁻¹
      ≤ (L / (2 * Real.pi)) ^ 2 / (4 * β ^ 2) * (8 * (latticeWeight (n 2))⁻¹) :=
        mul_le_mul_of_nonneg_left h8 (by positivity)
    _ = _ := by field_simp; ring

/-- **Pointwise far + near bound** on `‖λ_n(ζ, b)‖⁻²`, with `t = 2 L √(β² + k²) / π`. -/
theorem inv_normSq_faddeevEigG_le {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3}
    {k β : ℝ} (hζ : cdot ζ ζ = (k : ℂ) ^ 2) (him : ζ.im = β • b 2) (hβ : β ≠ 0) {L : ℝ}
    (hL : 0 < L) (n : Fin 3 → ℤ) :
    (‖faddeevEigG ζ b L n‖ ^ 2)⁻¹ ≤
      196 * (L / (2 * Real.pi)) ^ 4 *
          (latticeWeight (n 0) ^ (-(2 / 3) : ℝ) * latticeWeight (n 1) ^ (-(2 / 3) : ℝ) *
            latticeWeight (n 2) ^ (-(2 / 3) : ℝ)) +
        2 * (L / (2 * Real.pi)) ^ 2 / β ^ 2 *
          (boxIndicator (2 * L * Real.sqrt (β ^ 2 + k ^ 2) / Real.pi) (n 0) *
            boxIndicator (2 * L * Real.sqrt (β ^ 2 + k ^ 2) / Real.pi) (n 1) *
            (latticeWeight (n 2))⁻¹) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha0 := latticeWeight_pos (n 0)
  have ha1 := latticeWeight_pos (n 1)
  have ha2 := latticeWeight_pos (n 2)
  have hT1 : 0 ≤ 196 * (L / (2 * Real.pi)) ^ 4 *
      (latticeWeight (n 0) ^ (-(2 / 3) : ℝ) * latticeWeight (n 1) ^ (-(2 / 3) : ℝ) *
        latticeWeight (n 2) ^ (-(2 / 3) : ℝ)) := by positivity
  have hb0 := boxIndicator_nonneg (2 * L * Real.sqrt (β ^ 2 + k ^ 2) / Real.pi) (n 0)
  have hb1 := boxIndicator_nonneg (2 * L * Real.sqrt (β ^ 2 + k ^ 2) / Real.pi) (n 1)
  have hT2 : 0 ≤ 2 * (L / (2 * Real.pi)) ^ 2 / β ^ 2 *
      (boxIndicator (2 * L * Real.sqrt (β ^ 2 + k ^ 2) / Real.pi) (n 0) *
        boxIndicator (2 * L * Real.sqrt (β ^ 2 + k ^ 2) / Real.pi) (n 1) *
        (latticeWeight (n 2))⁻¹) := by positivity
  rcases le_or_gt (16 * (β ^ 2 + k ^ 2)) ((2 * Real.pi / L) ^ 2 * shiftedRadSq n) with hfar | hnear
  · exact (inv_normSq_faddeevEigG_le_far hζ him hL n hfar).trans (le_add_of_nonneg_right hT2)
  · refine (inv_normSq_faddeevEigG_le_near him hβ hL n).trans (le_trans (le_of_eq ?_)
      (le_add_of_nonneg_left hT1))
    have hA : 0 ≤ β ^ 2 + k ^ 2 := by positivity
    have e0 : boxIndicator (2 * L * Real.sqrt (β ^ 2 + k ^ 2) / Real.pi) (n 0) = 1 := by
      simp only [boxIndicator, abs_le_of_near hL hA n hnear 0 (by decide), ↓reduceIte]
    have e1 : boxIndicator (2 * L * Real.sqrt (β ^ 2 + k ^ 2) / Real.pi) (n 1) = 1 := by
      simp only [boxIndicator, abs_le_of_near hL hA n hnear 1 (by decide), ↓reduceIte]
    rw [e0, e1, one_mul, one_mul]

/-- **UNIFORM LATTICE-SUM BOUND FOR THE FRAME-GENERAL FADDEEV SYMBOL (3D).** For fixed `k` and
box size `L > 0` there is `C` such that for every orthonormal frame `b` and every `ζ` with
`ζ · ζ = k²` that is Faddeev-admissible for `b` at some level `c ≥ 1`,
`Σ_{n ∈ ℤ³} ‖λ_n(ζ, b)‖⁻²` is summable and at most `C`. -/
theorem summable_and_tsum_inv_normSq_faddeevEigG_le (k : ℝ) {L : ℝ} (hL : 0 < L) :
    ∃ C : ℝ, ∀ (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) (c : ℝ),
      FaddeevAdmissible ζ b c → 1 ≤ c → cdot ζ ζ = (k : ℂ) ^ 2 →
      Summable (fun n : Fin 3 → ℤ => (‖faddeevEigG ζ b L n‖ ^ 2)⁻¹) ∧
        ∑' n : Fin 3 → ℤ, (‖faddeevEigG ζ b L n‖ ^ 2)⁻¹ ≤ C := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set w : ℤ → ℝ := fun m => latticeWeight m ^ (-(2 / 3) : ℝ)
  set v : ℤ → ℝ := fun m => (latticeWeight m)⁻¹
  have hw0 : ∀ m, 0 ≤ w m := fun m => by have := latticeWeight_pos m; positivity
  have hv0 : ∀ m, 0 ≤ v m := fun m => by have := latticeWeight_pos m; positivity
  have hw : Summable w := summable_latticeWeight_rpow_neg (by norm_num)
  have hv : Summable v := summable_latticeWeight_inv
  obtain ⟨hW, hWeq⟩ := summable_prod3_and_tsum hw0 hw0 hw0 hw hw hw
  set K : ℝ := 2 * (L / (2 * Real.pi)) ^ 2 * (2 * (16 * L ^ 2 * (1 + k ^ 2) / Real.pi ^ 2 + 1))
  refine ⟨196 * (L / (2 * Real.pi)) ^ 4 * ((∑' m, w m) * (∑' m, w m) * ∑' m, w m) +
    K * ∑' m, v m, fun ζ b c hadm hc1 hζ => ?_⟩
  obtain ⟨β, him, hcβ⟩ := hadm.im_eq
  have hβ1 : 1 ≤ |β| := hc1.trans hcβ
  have hβ : β ≠ 0 := by intro h0; rw [h0, abs_zero] at hβ1; linarith
  have hβ2 : 1 ≤ β ^ 2 := by nlinarith [sq_abs β, abs_nonneg β]
  set t : ℝ := 2 * L * Real.sqrt (β ^ 2 + k ^ 2) / Real.pi with ht
  have ht0 : 0 ≤ t := by positivity
  obtain ⟨hB, hBle⟩ := summable_boxIndicator_and_tsum_le ht0
  obtain ⟨hV, hVeq⟩ := summable_prod3_and_tsum (boxIndicator_nonneg t) (boxIndicator_nonneg t)
    hv0 hB hB hv
  have hbound := inv_normSq_faddeevEigG_le hζ him hβ hL
  have hRHS : Summable fun n : Fin 3 → ℤ =>
      196 * (L / (2 * Real.pi)) ^ 4 * (w (n 0) * w (n 1) * w (n 2)) +
        2 * (L / (2 * Real.pi)) ^ 2 / β ^ 2 *
          (boxIndicator t (n 0) * boxIndicator t (n 1) * v (n 2)) :=
    (hW.mul_left _).add (hV.mul_left _)
  have hsum : Summable fun n : Fin 3 → ℤ => (‖faddeevEigG ζ b L n‖ ^ 2)⁻¹ :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hbound hRHS
  refine ⟨hsum, (Summable.tsum_le_tsum hbound hsum hRHS).trans ?_⟩
  rw [Summable.tsum_add (hW.mul_left _) (hV.mul_left _), tsum_mul_left, tsum_mul_left, hWeq,
    hVeq]
  refine add_le_add_right ?_ _
  have hBs : 0 ≤ ∑' m, boxIndicator t m := tsum_nonneg (boxIndicator_nonneg t)
  have hVs : 0 ≤ ∑' m, v m := tsum_nonneg hv0
  have hb2 : (∑' m, boxIndicator t m) * ∑' m, boxIndicator t m ≤ 2 * (4 * t ^ 2 + 1) := by
    have := mul_le_mul hBle hBle hBs (by linarith)
    nlinarith [sq_nonneg (2 * t - 1)]
  have ht2 : t ^ 2 = 4 * L ^ 2 * (β ^ 2 + k ^ 2) / Real.pi ^ 2 := by
    rw [ht, div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hkey : 2 * (4 * t ^ 2 + 1) / β ^ 2 ≤ 2 * (16 * L ^ 2 * (1 + k ^ 2) / Real.pi ^ 2 + 1) := by
    rw [div_le_iff₀ (by positivity), ht2]
    have hk2 : 0 ≤ k ^ 2 := sq_nonneg k
    have hL2 : 0 ≤ L ^ 2 / Real.pi ^ 2 := by positivity
    have e1 : 2 * (4 * (4 * L ^ 2 * (β ^ 2 + k ^ 2) / Real.pi ^ 2) + 1) =
        2 * (16 * (L ^ 2 / Real.pi ^ 2) * (β ^ 2 + k ^ 2) + 1) := by ring
    have e2 : 2 * (16 * L ^ 2 * (1 + k ^ 2) / Real.pi ^ 2 + 1) * β ^ 2 =
        2 * (16 * (L ^ 2 / Real.pi ^ 2) * (β ^ 2 + k ^ 2 * β ^ 2) + β ^ 2) := by ring
    rw [e1, e2]
    nlinarith [mul_le_mul_of_nonneg_left hβ2 hk2, mul_nonneg hL2 hk2]
  calc 2 * (L / (2 * Real.pi)) ^ 2 / β ^ 2 *
        ((∑' m, boxIndicator t m) * (∑' m, boxIndicator t m) * ∑' m, v m)
      ≤ 2 * (L / (2 * Real.pi)) ^ 2 * (2 * (4 * t ^ 2 + 1) / β ^ 2) * ∑' m, v m := by
        rw [show 2 * (L / (2 * Real.pi)) ^ 2 / β ^ 2 *
            ((∑' m, boxIndicator t m) * (∑' m, boxIndicator t m) * ∑' m, v m) =
            2 * (L / (2 * Real.pi)) ^ 2 *
              ((∑' m, boxIndicator t m) * (∑' m, boxIndicator t m) / β ^ 2) * ∑' m, v m by ring]
        gcongr
    _ ≤ K * ∑' m, v m := by
        gcongr
        exact mul_le_mul_of_nonneg_left hkey (by positivity)

end MathlibExt.Analysis.Scattering.FaddeevLatticeSum3D
