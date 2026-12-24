/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.FractalUncertaintyExactPSH
public import MathlibExt.Analysis.Fourier.FractalUncertaintyWeight

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Uniform Poisson-extension bounds and 1D plurisubharmonic Beurling–Malliavin

This module proves the uniform Poisson-extension difference estimate, dyadic radial-supremum
control, and the dimension `d = 1` case of Proposition 2.2 (`PSH-BM`) from A. Cohen, *Fractal
uncertainty in higher dimensions*, Ann. of Math. 202(1) (2025), 265–307:

1. **Uniform Poisson-extension difference bound (`abs_poissonExt_sub_le`):** for any compactly
   supported `C²` function `f : ℝᵈ → ℝ` vanishing on `closedBall 0 2` with Kohn–Nirenberg
   derivative bounds of order `0, 1, 2` controlled by `M_reg` and origin radial integrals bounded
   by `M_rad`, `|E f(x + i y) - f(x)| ≤ (20 M_reg + M_rad) ‖y‖` uniformly on `ℝᵈ × ℝᵈ`.
2. **Dyadic radial-supremum control (`dyadic_radial_integral_le`,
   `integral_abs_div_sq_le_of_isBMWeight`):** relates shell radial integrals
   `∫_{2^j}^{2^{j+1}} |ω(s u)| / s² ds` to `16 ∫_{2^j}^{2^{j+1}} G*(r)/(1 + r²) dr` uniformly in
   the unit direction `u ∈ S^{d-1}`, yielding `∫_ℝ |ω(s u)| / s² ds ≤ 32 C_gr`.
3. **Dimension `d = 1` `PSH-BM` (`exists_psh_bm_dim_one`):** in `d = 1`, `E ω` is harmonic off `ℝ`
   and no weight modification is required; reflection subharmonicity
   (`isPlurisubharmonic_of_dim_one`) directly establishes Cohen Proposition 2.2.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Fourier.FractalUncertaintyPoissonBounds

open MeasureTheory Metric Real Set Topology Filter
open MathlibExt.Analysis.Complex.Plurisubharmonic
open MathlibExt.Analysis.Fourier.FractalUncertaintyExactPSH
open MathlibExt.Analysis.Fourier.FractalUncertaintyWeight

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)
local notation "ℂᵈ" => EuclideanSpace ℂ (Fin d)

/-! ### 1. Uniform Poisson-extension difference bound and dyadic radial-sup control -/

private lemma integral_inv_sq_le {R T : ℝ} (hR : 0 < R) (hRT : R ≤ T) :
    ∫ s in R..T, (s ^ 2)⁻¹ ≤ R⁻¹ := by
  have hderiv : ∀ s ∈ uIcc R T, HasDerivAt (fun t : ℝ ↦ -t⁻¹) (s ^ 2)⁻¹ s := by
    intro s hs
    rw [Set.uIcc_of_le hRT] at hs
    have hs0 : s ≠ 0 := (lt_of_lt_of_le hR hs.1).ne'
    have h1 : HasDerivAt (fun t : ℝ ↦ -t⁻¹) (-(-(s ^ 2)⁻¹)) s := (hasDerivAt_inv hs0).neg
    rwa [neg_neg] at h1
  have hcont : ContinuousOn (fun s : ℝ ↦ (s ^ 2)⁻¹) (uIcc R T) :=
    (continuous_pow 2).continuousOn.inv₀ fun s hs ↦ by
      rw [Set.uIcc_of_le hRT] at hs
      exact pow_ne_zero 2 (lt_of_lt_of_le hR hs.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hT_pos : 0 < T := lt_of_lt_of_le hR hRT
  have hinv_nn : 0 ≤ T⁻¹ := inv_nonneg.mpr hT_pos.le
  linarith

private lemma symmetric_second_diff_le {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {s M : ℝ}
    (hs : 0 ≤ s) (hM : ∀ τ ∈ Icc (-s) s, |deriv (deriv g) τ| ≤ M) :
    |g s + g (-s) - 2 * g 0| ≤ M * s ^ 2 := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨by linarith, hs⟩)
  have hdiff1 : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ g r + g (-r)) (deriv g t - deriv g (-t)) t := by
    intro t
    have hg1 : DifferentiableAt ℝ g t := (hg.differentiable (by norm_num)).differentiableAt
    have hg2 : DifferentiableAt ℝ g (-t) := (hg.differentiable (by norm_num)).differentiableAt
    have hcomp : HasDerivAt (fun r : ℝ ↦ g (-r)) (-deriv g (-t)) t := by
      simpa [Function.comp_def] using hg2.hasDerivAt.comp t (hasDerivAt_id t).neg
    have hadd : HasDerivAt (fun r : ℝ ↦ g r + g (-r)) (deriv g t + -deriv g (-t)) t :=
      hg1.hasDerivAt.add hcomp
    rwa [← sub_eq_add_neg] at hadd
  have hcont1 : Continuous (fun t : ℝ ↦ deriv g t - deriv g (-t)) := by
    have hd : Continuous (deriv g) := hg.continuous_deriv (by norm_num)
    exact hd.sub (hd.comp continuous_neg)
  have hftc1 : g s + g (-s) - 2 * g 0 = ∫ t in (0 : ℝ)..s, (deriv g t - deriv g (-t)) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
      (fun t _ ↦ hdiff1 t) (hcont1.intervalIntegrable 0 s)
    simp only [neg_zero] at h
    linarith
  have hdg_c1 : ContDiff ℝ 1 (deriv g) := (show ContDiff ℝ (1 + 1) g from hg).deriv'
  have hdiff2 : ∀ τ : ℝ, HasDerivAt (deriv g) (deriv (deriv g) τ) τ := fun τ ↦
    (hdg_c1.differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hcont2 : Continuous (deriv (deriv g)) := hdg_c1.continuous_deriv le_rfl
  have hstep : ∀ t ∈ Icc (0 : ℝ) s, |deriv g t - deriv g (-t)| ≤ 2 * M * t := by
    intro t ht
    have hftc2 : deriv g t - deriv g (-t) = ∫ τ in (-t)..t, deriv (deriv g) τ :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -t) (b := t)
        (fun τ _ ↦ hdiff2 τ) (hcont2.intervalIntegrable (-t) t)).symm
    rw [hftc2, ← Real.norm_eq_abs]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
      (a := -t) (b := t) (f := deriv (deriv g)) fun τ hτ ↦ by
        rw [Set.uIoc_of_le (by linarith [ht.1] : -t ≤ t)] at hτ
        rw [Real.norm_eq_abs]
        exact hM τ ⟨by linarith [ht.2, hτ.1], by linarith [ht.2, hτ.2]⟩
    have habs : |t - -t| = 2 * t := by rw [sub_neg_eq_add, abs_of_nonneg (by linarith [ht.1])]; ring
    rw [habs] at hle
    linarith
  rw [hftc1]
  calc |∫ t in (0 : ℝ)..s, (deriv g t - deriv g (-t))|
      ≤ ∫ t in (0 : ℝ)..s, |deriv g t - deriv g (-t)| :=
        intervalIntegral.abs_integral_le_integral_abs hs
    _ ≤ ∫ t in (0 : ℝ)..s, (2 * M * t) :=
        intervalIntegral.integral_mono_on hs (hcont1.abs.intervalIntegrable 0 s)
          ((continuous_const.mul continuous_id).intervalIntegrable 0 s) hstep
    _ = M * s ^ 2 := by
        have hprim : ∀ t ∈ uIcc (0 : ℝ) s, HasDerivAt (fun r : ℝ ↦ M * r ^ 2) (2 * M * t) t := by
          intro t _
          have h := (hasDerivAt_pow 2 t).const_mul M
          convert h using 1; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
          ((continuous_const.mul continuous_id).intervalIntegrable 0 s)]
        ring

private lemma japBracket_add_ge_quarter {x ŷ : ℝᵈ} (hŷ : ‖ŷ‖ = 1) {τ : ℝ}
    (hτ : |τ| ≤ japBracket x / 4) :
    japBracket x / 4 ≤ japBracket (x + τ • ŷ) := by
  by_cases hx : ‖x‖ ≤ 2
  · have hjb : japBracket x ≤ 4 := by
      rw [japBracket, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg x])
    linarith [one_le_japBracket (x + τ • ŷ)]
  · push Not at hx
    have hjb : japBracket x ≤ 2 * ‖x‖ := japBracket_le_two_mul_norm (by linarith)
    have htri : ‖x‖ - |τ| ≤ ‖x + τ • ŷ‖ := by
      have h1 := norm_add_le (x + τ • ŷ) (-(τ • ŷ))
      rw [add_neg_cancel_right, norm_neg, norm_smul, Real.norm_eq_abs, hŷ, mul_one] at h1
      linarith
    have h1 : japBracket x / 4 ≤ ‖x + τ • ŷ‖ := by linarith
    exact h1.trans (norm_le_japBracket _)

private lemma japBracket_add_le_six {x ŷ : ℝᵈ} (hŷ : ‖ŷ‖ = 1) {s : ℝ}
    (hs : |s| ≤ 4 * japBracket x) :
    japBracket (x + s • ŷ) ≤ 6 * japBracket x := by
  have hjb_pos : 0 < japBracket x := japBracket_pos x
  have hnorm : ‖x + s • ŷ‖ ≤ 5 * japBracket x := by
    calc ‖x + s • ŷ‖ ≤ ‖x‖ + ‖s • ŷ‖ := norm_add_le x (s • ŷ)
      _ = ‖x‖ + |s| := by rw [norm_smul, Real.norm_eq_abs, hŷ, mul_one]
      _ ≤ japBracket x + 4 * japBracket x := add_le_add (norm_le_japBracket x) hs
      _ = 5 * japBracket x := by ring
  rw [japBracket, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 6 * japBracket x)]
  refine Real.sqrt_le_sqrt ?_
  have h1 : 1 ≤ japBracket x ^ 2 := by nlinarith [one_le_japBracket x]
  nlinarith [norm_nonneg (x + s • ŷ)]

/-- **Uniform Poisson-extension difference bound** in arbitrary dimension `d`:
for any compactly supported `C²` function `f : ℝᵈ → ℝ` vanishing on `closedBall 0 2` with
Kohn–Nirenberg derivative bounds of order `0, 1, 2` controlled by `M_reg` and origin radial
integrals `∫ |f(s u)| / s² ds ≤ M_rad`, we have `|E f(x + i y) - f(x)| ≤ (20 M_reg + M_rad) ‖y‖`
for all `x, y ∈ ℝᵈ`. -/
theorem abs_poissonExt_sub_le {f : ℝᵈ → ℝ}
    (hf_c2 : ContDiff ℝ 2 f) (hf_cs : HasCompactSupport f)
    (hf_ball : ∀ x : ℝᵈ, ‖x‖ ≤ 2 → f x = 0)
    {M_reg M_rad : ℝ} (hM_reg : 0 ≤ M_reg) (hM_rad : 0 ≤ M_rad)
    (hf0 : ∀ x : ℝᵈ, |f x| ≤ M_reg * japBracket x)
    (hf1 : ∀ x : ℝᵈ, ‖fderiv ℝ f x‖ ≤ M_reg)
    (hf2 : ∀ x : ℝᵈ, ‖iteratedFDeriv ℝ 2 f x‖ ≤ M_reg * (japBracket x)⁻¹)
    (hrad : ∀ u : ℝᵈ, ‖u‖ = 1 → (∫ s : ℝ, |f (s • u)| / s ^ 2) ≤ M_rad)
    (x y : ℝᵈ) :
    |poissonExt f (mkComplexVec x y) - f x| ≤ (20 * M_reg + M_rad) * ‖y‖ := by
  by_cases hy : y = 0
  · subst hy
    have hof : mkComplexVec x (0 : ℝᵈ) = ofRealVec x := by ext i; simp
    rw [hof, poissonExt_ofRealVec, sub_self, abs_zero, norm_zero, mul_zero]
  set r : ℝ := ‖y‖
  have hr : 0 < r := norm_pos_iff.mpr hy
  set ŷ : ℝᵈ := r⁻¹ • y
  have hŷ : ‖ŷ‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_cancel₀ hr.ne']
  have hy_eq : y = r • ŷ := (smul_inv_smul₀ hr.ne' y).symm
  -- Rewrite `E f(x + i y) - f(x)` in arc-length variable `s = r * t`.
  have hdiff_eq : poissonExt f (mkComplexVec x y) - f x =
      Real.pi⁻¹ * ∫ s : ℝ, r * (f (x + s • ŷ) - f x) / (s ^ 2 + r ^ 2) := by
    rw [poissonExt, reVec_mkComplexVec, imVec_mkComplexVec]
    have hfx : f x = Real.pi⁻¹ * ∫ t : ℝ, f x / (1 + t ^ 2) := by
      simp only [div_eq_mul_inv]
      rw [integral_const_mul, integral_univ_inv_one_add_sq]
      field_simp [Real.pi_ne_zero]
    conv_lhs => rw [hfx]
    rw [← mul_sub]
    congr 1
    obtain ⟨M, _, hM⟩ := exists_abs_bound_of_compactSupport hf_c2.continuous hf_cs
    have hint1 : Integrable (fun t : ℝ ↦ f (x + t • y) / (1 + t ^ 2)) := by
      refine (integrable_inv_one_add_sq.const_mul M).mono' ?_ ?_
      · let L : ℝ →L[ℝ] ℝᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) y
        exact ((hf_c2.continuous.comp (continuous_const.add L.continuous)).div
          (continuous_const.add (continuous_pow 2))
          fun t ↦ (by positivity : (0 : ℝ) < 1 + t ^ 2).ne').aestronglyMeasurable
      · refine Eventually.of_forall fun t ↦ ?_
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + t ^ 2),
          div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
    have hint2 : Integrable (fun t : ℝ ↦ f x / (1 + t ^ 2)) := by
      simp_rw [div_eq_mul_inv]
      exact integrable_inv_one_add_sq.const_mul (f x)
    rw [← integral_sub hint1 hint2]
    have hsub_t : (fun t : ℝ ↦ f (x + t • y) / (1 + t ^ 2) - f x / (1 + t ^ 2)) =
        fun t : ℝ ↦ r * (r * (f (x + (r * t) • ŷ) - f x) / ((r * t) ^ 2 + r ^ 2)) := by
      ext t
      have hty : t • y = (r * t) • ŷ := by rw [hy_eq, smul_smul, mul_comm]
      rw [hty]
      have hden1 : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
      have hden2 : (r * t) ^ 2 + r ^ 2 ≠ 0 := by positivity
      field_simp [hden1, hden2, hr.ne']
      ring
    rw [hsub_t, integral_const_mul,
      Measure.integral_comp_mul_left
        (fun s : ℝ ↦ r * (f (x + s • ŷ) - f x) / (s ^ 2 + r ^ 2)) r,
      abs_inv, abs_of_pos hr, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
  have hjb_pos : 0 < japBracket x := japBracket_pos x
  set R : ℝ := japBracket x / 4
  have hR : 0 < R := by dsimp only [R]; linarith [one_le_japBracket x]
  set S : ℝ := 4 * japBracket x
  have hRS : R ≤ S := by dsimp only [R, S]; linarith [one_le_japBracket x]
  -- Choose `T > S` large enough that `f(x + s ŷ) = 0` and `f(s ŷ) = 0` for `|s| ≥ T`.
  obtain ⟨Rsupp, hRsupp_pos, hsupp⟩ := exists_radius_support_subset hf_cs
  set T : ℝ := max (S + 1) (Rsupp + ‖x‖ + 2)
  have hST : S ≤ T := (by linarith : S ≤ S + 1).trans (le_max_left _ _)
  have hRT : R ≤ T := hRS.trans hST
  have hT : 0 < T := lt_of_lt_of_le hR hRT
  let Φ : ℝ → ℝ := fun s ↦ r * (f (x + s • ŷ) - f x) / (s ^ 2 + r ^ 2)
  have hΦ_cont : Continuous Φ := by
    let L : ℝ →L[ℝ] ℝᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) ŷ
    exact (continuous_const.mul
      ((hf_c2.continuous.comp (continuous_const.add L.continuous)).sub continuous_const)).div
      (continuous_pow 2 |>.add continuous_const)
        fun s ↦ (by positivity : (0 : ℝ) < s ^ 2 + r ^ 2).ne'
  have hΦ_int : Integrable Φ := by
    obtain ⟨M, _, hM⟩ := exists_abs_bound_of_compactSupport hf_c2.continuous hf_cs
    have hdom : Integrable (fun s : ℝ ↦ (r * (M + |f x|)) * (s ^ 2 + r ^ 2)⁻¹) := by
      have h1 : Integrable (fun s : ℝ ↦ (1 + (r⁻¹ * s) ^ 2)⁻¹) :=
        integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hr.ne')
      have heq : (fun s : ℝ ↦ (r * (M + |f x|)) * (s ^ 2 + r ^ 2)⁻¹) =
          fun s : ℝ ↦ ((M + |f x|) / r) * (1 + (r⁻¹ * s) ^ 2)⁻¹ := by
        ext s; field_simp [hr.ne']; ring
      rw [heq]
      exact h1.const_mul _
    refine hdom.mono' hΦ_cont.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < s ^ 2 + r ^ 2),
      abs_mul, abs_of_pos hr, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hr.le) (by positivity)
    exact (abs_sub _ _).trans (add_le_add (hM _) le_rfl)
  -- Split `∫_ℝ Φ` as `∫_{-R}^R Φ + ∫_{Iic (-R)} Φ + ∫_{Ioi R} Φ`.
  have hsplit_all : (∫ s : ℝ, Φ s) =
      (∫ s in (0 : ℝ)..R, (Φ s + Φ (-s))) +
        (∫ s in Iic (-R), Φ s) + (∫ s in Ioi R, Φ s) := by
    have hunion : (Set.univ : Set ℝ) = (Iic (-R) ∪ Ioc (-R) R) ∪ Ioi R := by
      ext s; simp only [mem_univ, mem_union, mem_Iic, mem_Ioc, mem_Ioi, true_iff]
      by_cases h1 : s ≤ -R
      · exact Or.inl (Or.inl h1)
      · push Not at h1
        by_cases h2 : s ≤ R
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · push Not at h2
          exact Or.inr h2
    have hdisj1 : Disjoint (Iic (-R)) (Ioc (-R) R) :=
      Set.disjoint_left.mpr fun s h1 h2 ↦ not_lt.mpr h1 h2.1
    have hdisj2 : Disjoint (Iic (-R) ∪ Ioc (-R) R) (Ioi R) :=
      Set.disjoint_left.mpr fun s h1 h2 ↦ by
        rcases h1 with h1 | h1
        · exact not_lt.mpr h1 (lt_trans (by linarith) h2)
        · exact not_lt.mpr h1.2 h2
    rw [← MeasureTheory.setIntegral_univ, hunion,
      MeasureTheory.setIntegral_union hdisj2 measurableSet_Ioi
        hΦ_int.integrableOn hΦ_int.integrableOn,
      MeasureTheory.setIntegral_union hdisj1 measurableSet_Ioc
        hΦ_int.integrableOn hΦ_int.integrableOn]
    have hmid : (∫ s in Ioc (-R) R, Φ s) = ∫ s in (0 : ℝ)..R, (Φ s + Φ (-s)) := by
      rw [← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
      have h3 := (intervalIntegral.integral_add_adjacent_intervals
        (hΦ_cont.intervalIntegrable (-R) 0 (μ := volume))
        (hΦ_cont.intervalIntegrable 0 R (μ := volume))).symm
      have hneg : (∫ s in (-R)..(0 : ℝ), Φ s) = ∫ s in (0 : ℝ)..R, Φ (-s) := by
        have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R) (f := Φ)
        simp only [neg_zero] at hcomp
        exact hcomp.symm
      have hneg_cont : Continuous (fun s : ℝ ↦ Φ (-s)) := hΦ_cont.comp continuous_neg
      rw [h3, hneg, add_comm, ← intervalIntegral.integral_add (hΦ_cont.intervalIntegrable 0 R)
        (hneg_cont.intervalIntegrable 0 R)]
    rw [hmid]; ring
  -- 1. Near region `|s| ≤ R`: symmetric second-difference bound gives `≤ M_reg * r`.
  have hnear : |∫ s in (0 : ℝ)..R, (Φ s + Φ (-s))| ≤ M_reg * r := by
    let g : ℝ → ℝ := fun s ↦ f (x + s • ŷ)
    have hg_c2 : ContDiff ℝ 2 g :=
      hf_c2.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hg_d2 : ∀ τ ∈ Icc (-R) R, |deriv (deriv g) τ| ≤ (4 * M_reg / japBracket x) := by
      intro τ hτ
      have hshift : deriv (deriv g) τ = iteratedFDeriv ℝ 2 f (x + τ • ŷ) ![ŷ, ŷ] := by
        have h1 : deriv (deriv g) τ = deriv (deriv (fun t : ℝ ↦ g (τ + t))) 0 := by
          have hd1 : deriv (fun t : ℝ ↦ g (τ + t)) = fun t : ℝ ↦ deriv g (τ + t) := by
            ext t
            have hda : HasDerivAt (fun s : ℝ ↦ g (τ + s)) (deriv g (τ + t)) t := by
              simpa [Function.comp_def] using
                (hg_c2.differentiable (by norm_num)).differentiableAt.hasDerivAt.comp t
                  ((hasDerivAt_id t).const_add τ)
            exact hda.deriv
          rw [hd1]
          have hdg_c1 : ContDiff ℝ 1 (deriv g) := (show ContDiff ℝ (1 + 1) g from hg_c2).deriv'
          have hda2 : HasDerivAt (fun t : ℝ ↦ deriv g (τ + t)) (deriv (deriv g) τ) 0 := by
            simpa [Function.comp_def] using
              (hdg_c1.differentiable one_ne_zero).differentiableAt.hasDerivAt.comp (0 : ℝ)
                ((hasDerivAt_id 0).const_add τ)
          exact hda2.deriv.symm
        rw [h1]
        have hline : (fun t : ℝ ↦ g (τ + t)) = fun t : ℝ ↦ f ((x + τ • ŷ) + t • ŷ) := by
          ext t; simp only [g]; congr 1; module
        rw [hline]
        exact deriv_deriv_line_eq_iteratedFDeriv hf_c2.contDiffAt
      rw [hshift, ← Real.norm_eq_abs]
      have hop := (iteratedFDeriv ℝ 2 f (x + τ • ŷ)).le_opNorm ![ŷ, ŷ]
      have hprod : (∏ i : Fin 2, ‖(![ŷ, ŷ] : Fin 2 → ℝᵈ) i‖) = 1 := by
        simp [Fin.prod_univ_two, hŷ]
      rw [hprod, mul_one] at hop
      have hjb_ge := japBracket_add_ge_quarter hŷ (abs_le.mpr hτ)
      have hinv_le : (japBracket (x + τ • ŷ))⁻¹ ≤ 4 / japBracket x := by
        have h1 : (japBracket (x + τ • ŷ))⁻¹ ≤ (japBracket x / 4)⁻¹ :=
          inv_anti₀ hR hjb_ge
        simpa [inv_div] using h1
      calc ‖iteratedFDeriv ℝ 2 f (x + τ • ŷ) ![ŷ, ŷ]‖
          ≤ ‖iteratedFDeriv ℝ 2 f (x + τ • ŷ)‖ := hop
        _ ≤ M_reg * (japBracket (x + τ • ŷ))⁻¹ := hf2 _
        _ ≤ M_reg * (4 / japBracket x) := mul_le_mul_of_nonneg_left hinv_le hM_reg
        _ = 4 * M_reg / japBracket x := by ring
    have hpt : ∀ s ∈ Icc (0 : ℝ) R, |Φ s + Φ (-s)| ≤ (4 * M_reg / japBracket x) * r := by
      intro s hs
      have hcomb : Φ s + Φ (-s) = r * (g s + g (-s) - 2 * g 0) / (s ^ 2 + r ^ 2) := by
        simp only [Φ, g, neg_sq, zero_smul, add_zero]
        ring
      rw [hcomb, abs_div, abs_of_pos (by positivity : (0 : ℝ) < s ^ 2 + r ^ 2), abs_mul,
        abs_of_pos hr]
      have hsd := symmetric_second_diff_le hg_c2 hs.1 fun τ hτ ↦
        hg_d2 τ ⟨by linarith [hs.2, hτ.1], by linarith [hs.2, hτ.2]⟩
      have hfrac : s ^ 2 / (s ^ 2 + r ^ 2) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by nlinarith)
      calc r * |g s + g (-s) - 2 * g 0| / (s ^ 2 + r ^ 2)
          ≤ r * ((4 * M_reg / japBracket x) * s ^ 2) / (s ^ 2 + r ^ 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsd hr.le) (by positivity)
        _ = (4 * M_reg / japBracket x) * r * (s ^ 2 / (s ^ 2 + r ^ 2)) := by ring
        _ ≤ (4 * M_reg / japBracket x) * r * 1 :=
            mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ = (4 * M_reg / japBracket x) * r := mul_one _
    calc |∫ s in (0 : ℝ)..R, (Φ s + Φ (-s))|
        ≤ ∫ s in (0 : ℝ)..R, |Φ s + Φ (-s)| :=
          intervalIntegral.abs_integral_le_integral_abs hR.le
      _ ≤ ∫ _s in (0 : ℝ)..R, (4 * M_reg / japBracket x) * r :=
          intervalIntegral.integral_mono_on hR.le
            ((hΦ_cont.add (hΦ_cont.comp continuous_neg)).abs.intervalIntegrable 0 R)
            intervalIntegrable_const hpt
      _ = (4 * M_reg / japBracket x) * r * R := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ = M_reg * r := by
          dsimp only [R]
          have hjb_ne : japBracket x ≠ 0 := (japBracket_pos x).ne'
          field_simp [hjb_ne]
  -- 2. Tail region `|s| ≥ R` (for any unit direction `u`, applied to `ŷ` and `-ŷ`):
  -- bound `∫ s in Ioi R, |r * (f(x + s u) - f x) / (s² + r²)|`.
  have htail_one : ∀ u : ℝᵈ, ‖u‖ = 1 →
      (∫ s in Ioi R, |r * (f (x + s • u) - f x) / (s ^ 2 + r ^ 2)|) ≤
        (29 * M_reg + ∫ s in Ioi (0 : ℝ), |f (s • u)| / s ^ 2) * r := by
    intro u hu
    have hvan_u : ∀ s : ℝ, T ≤ |s| → f (x + s • u) = 0 := by
      intro s hs
      refine hsupp _ ?_
      have htri : |s| - ‖x‖ ≤ ‖x + s • u‖ := by
        have h1 := norm_add_le (x + s • u) (-x)
        rw [add_neg_cancel_comm, norm_neg, norm_smul, Real.norm_eq_abs, hu, mul_one] at h1
        linarith
      have hT2 : Rsupp + ‖x‖ + 2 ≤ |s| := (le_max_right _ _).trans hs
      linarith
    have hvan_u0 : ∀ s : ℝ, T ≤ |s| → f (s • u) = 0 := by
      intro s hs
      refine hsupp _ ?_
      rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
      have hT2 : Rsupp + ‖x‖ + 2 ≤ |s| := (le_max_right _ _).trans hs
      linarith [norm_nonneg x]
    let ψ : ℝ → ℝ := fun s ↦ |r * (f (x + s • u) - f x) / (s ^ 2 + r ^ 2)|
    have hψ_cont : Continuous ψ := by
      let L : ℝ →L[ℝ] ℝᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) u
      exact ((continuous_const.mul
        ((hf_c2.continuous.comp (continuous_const.add L.continuous)).sub continuous_const)).div
        ((continuous_pow 2).add continuous_const)
        fun s ↦ (by positivity : (0 : ℝ) < s ^ 2 + r ^ 2).ne').abs
    have hψ_int : IntegrableOn ψ (Ioi R) volume := by
      obtain ⟨M, _, hM⟩ := exists_abs_bound_of_compactSupport hf_c2.continuous hf_cs
      have hdom : Integrable (fun s : ℝ ↦ (r * (M + |f x|)) * (s ^ 2 + r ^ 2)⁻¹) := by
        have h1 : Integrable (fun s : ℝ ↦ (1 + (r⁻¹ * s) ^ 2)⁻¹) :=
          integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hr.ne')
        have heq : (fun s : ℝ ↦ (r * (M + |f x|)) * (s ^ 2 + r ^ 2)⁻¹) =
            fun s : ℝ ↦ ((M + |f x|) / r) * (1 + (r⁻¹ * s) ^ 2)⁻¹ := by
          ext s; field_simp [hr.ne']; ring
        rw [heq]
        exact h1.const_mul _
      refine hdom.integrableOn.mono' hψ_cont.aestronglyMeasurable
        (Eventually.of_forall fun s ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _), abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < s ^ 2 + r ^ 2), abs_mul, abs_of_pos hr,
        div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hr.le) (by positivity)
      exact (abs_sub _ _).trans (add_le_add (hM _) le_rfl)
    -- Split `Ioi R = Ioc R S ∪ Ioc S T ∪ Ioi T`.
    have hunion1 : Ioi R = Ioc R S ∪ Ioi S := (Set.Ioc_union_Ioi_eq_Ioi hRS).symm
    have hunion2 : Ioi S = Ioc S T ∪ Ioi T := (Set.Ioc_union_Ioi_eq_Ioi hST).symm
    have hdisj1 : Disjoint (Ioc R S) (Ioi S) :=
      Set.disjoint_left.mpr fun s h1 h2 ↦ not_lt.mpr h1.2 h2
    have hdisj2 : Disjoint (Ioc S T) (Ioi T) :=
      Set.disjoint_left.mpr fun s h1 h2 ↦ not_lt.mpr h1.2 h2
    rw [hunion1, MeasureTheory.setIntegral_union hdisj1 measurableSet_Ioi
        (hψ_int.mono_set Set.Ioc_subset_Ioi_self) (hψ_int.mono_set (Set.Ioi_subset_Ioi hRS)),
      hunion2, MeasureTheory.setIntegral_union hdisj2 measurableSet_Ioi
        (hψ_int.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hRS)))
        (hψ_int.mono_set (Set.Ioi_subset_Ioi hRT))]
    -- Bound on `Ioc R S`: `|f(x + s u) - f x| ≤ 7 M_reg ⟨x⟩`.
    have hpart1 : (∫ s in Ioc R S, ψ s) ≤ 28 * M_reg * r := by
      rw [← intervalIntegral.integral_of_le hRS]
      have hle : ∀ s ∈ Icc R S, ψ s ≤ (7 * M_reg * japBracket x * r) * (s ^ 2)⁻¹ := by
        intro s hs
        have hs_pos : 0 < s := lt_of_lt_of_le hR hs.1
        have hden : s ^ 2 ≤ s ^ 2 + r ^ 2 := by nlinarith
        have hjb6 := japBracket_add_le_six hu (by rw [abs_of_pos hs_pos]; exact hs.2)
        have hdiff : |f (x + s • u) - f x| ≤ 7 * M_reg * japBracket x := by
          calc |f (x + s • u) - f x|
              ≤ |f (x + s • u)| + |f x| := abs_sub _ _
            _ ≤ M_reg * japBracket (x + s • u) + M_reg * japBracket x :=
                add_le_add (hf0 _) (hf0 _)
            _ ≤ M_reg * (6 * japBracket x) + M_reg * japBracket x :=
                add_le_add (mul_le_mul_of_nonneg_left hjb6 hM_reg) le_rfl
            _ = 7 * M_reg * japBracket x := by ring
        simp only [ψ]
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < s ^ 2 + r ^ 2), abs_mul, abs_of_pos hr]
        calc r * |f (x + s • u) - f x| / (s ^ 2 + r ^ 2)
            ≤ r * (7 * M_reg * japBracket x) / s ^ 2 := by
              refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff hr.le)
                (by positivity)).trans ?_
              exact div_le_div_of_nonneg_left (by positivity) (pow_pos hs_pos 2) hden
          _ = (7 * M_reg * japBracket x * r) * (s ^ 2)⁻¹ := by rw [div_eq_mul_inv]; ring
      have hcont_inv : ContinuousOn (fun s : ℝ ↦ (7 * M_reg * japBracket x * r) * (s ^ 2)⁻¹)
          (uIcc R S) :=
        continuousOn_const.mul ((continuous_pow 2).continuousOn.inv₀ fun s hs ↦ by
          rw [Set.uIcc_of_le hRS] at hs
          exact pow_ne_zero 2 (lt_of_lt_of_le hR hs.1).ne')
      calc ∫ s in R..S, ψ s
          ≤ ∫ s in R..S, (7 * M_reg * japBracket x * r) * (s ^ 2)⁻¹ :=
            intervalIntegral.integral_mono_on hRS (hψ_cont.intervalIntegrable R S)
              hcont_inv.intervalIntegrable hle
        _ = (7 * M_reg * japBracket x * r) * ∫ s in R..S, (s ^ 2)⁻¹ :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ (7 * M_reg * japBracket x * r) * R⁻¹ :=
            mul_le_mul_of_nonneg_left (integral_inv_sq_le hR hRS) (by positivity)
        _ = 28 * M_reg * r := by
            dsimp only [R]
            have hjb_ne : japBracket x ≠ 0 := (japBracket_pos x).ne'
            field_simp [hjb_ne]
            ring
    -- Bound on `Ioc S T`: MVT `|f(x + s u) - f(s u)| ≤ M_reg ⟨x⟩` + `|f x| ≤ M_reg ⟨x⟩`.
    have hpart2 : (∫ s in Ioc S T, ψ s) ≤
        ((1 / 2 : ℝ) * M_reg + ∫ s in Ioi (0 : ℝ), |f (s • u)| / s ^ 2) * r := by
      rw [← intervalIntegral.integral_of_le hST]
      have hS_pos : 0 < S := lt_of_lt_of_le hR hRS
      have hle : ∀ s ∈ Icc S T,
          ψ s ≤ (2 * M_reg * japBracket x * r) * (s ^ 2)⁻¹ + r * (|f (s • u)| / s ^ 2) := by
        intro s hs
        have hs_pos : 0 < s := lt_of_lt_of_le hS_pos hs.1
        have hden : s ^ 2 ≤ s ^ 2 + r ^ 2 := by nlinarith
        have hmvt : |f (x + s • u) - f (s • u)| ≤ M_reg * japBracket x := by
          have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le
            (f := f) (C := M_reg) (s := Set.univ)
            (fun z _ ↦ (hf_c2.differentiable (by norm_num)).differentiableAt)
            (fun z _ ↦ hf1 z) convex_univ (mem_univ (s • u)) (mem_univ (x + s • u))
          rw [Real.norm_eq_abs, add_sub_cancel_right] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left (norm_le_japBracket x) hM_reg)
        have htri : |f (x + s • u) - f x| ≤ 2 * M_reg * japBracket x + |f (s • u)| := by
          have h1 : f (x + s • u) - f x = (f (x + s • u) - f (s • u)) + f (s • u) - f x := by ring
          calc |f (x + s • u) - f x|
              ≤ |(f (x + s • u) - f (s • u)) + f (s • u)| + |f x| := by
                rw [h1]; exact abs_sub _ _
            _ ≤ |f (x + s • u) - f (s • u)| + |f (s • u)| + |f x| :=
                add_le_add (abs_add_le _ _) le_rfl
            _ ≤ M_reg * japBracket x + |f (s • u)| + M_reg * japBracket x :=
                add_le_add (add_le_add hmvt le_rfl) (hf0 x)
            _ = 2 * M_reg * japBracket x + |f (s • u)| := by ring
        simp only [ψ]
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < s ^ 2 + r ^ 2), abs_mul, abs_of_pos hr]
        calc r * |f (x + s • u) - f x| / (s ^ 2 + r ^ 2)
            ≤ r * (2 * M_reg * japBracket x + |f (s • u)|) / s ^ 2 := by
              refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htri hr.le)
                (by positivity)).trans ?_
              exact div_le_div_of_nonneg_left (by positivity) (pow_pos hs_pos 2) hden
          _ = (2 * M_reg * japBracket x * r) * (s ^ 2)⁻¹ + r * (|f (s • u)| / s ^ 2) := by
              rw [div_eq_mul_inv]; ring
      have hcont_inv : ContinuousOn (fun s : ℝ ↦ (2 * M_reg * japBracket x * r) * (s ^ 2)⁻¹)
          (uIcc S T) :=
        continuousOn_const.mul ((continuous_pow 2).continuousOn.inv₀ fun s hs ↦ by
          rw [Set.uIcc_of_le hST] at hs
          exact pow_ne_zero 2 (lt_of_lt_of_le hS_pos hs.1).ne')
      have hcont_fu : ContinuousOn (fun s : ℝ ↦ r * (|f (s • u)| / s ^ 2)) (uIcc S T) := by
        let L : ℝ →L[ℝ] ℝᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) u
        exact continuousOn_const.mul
          (((hf_c2.continuous.comp L.continuous).abs.continuousOn).div
            (continuous_pow 2).continuousOn fun s hs ↦ by
              rw [Set.uIcc_of_le hST] at hs
              exact pow_ne_zero 2 (lt_of_lt_of_le hS_pos hs.1).ne')
      have hfu_int_Ioi : IntegrableOn (fun s : ℝ ↦ |f (s • u)| / s ^ 2) (Ioi 0) volume := by
        have hcont_all : Continuous (fun s : ℝ ↦ |f (s • u)| / s ^ 2) := by
          rw [continuous_iff_continuousAt]
          intro s
          by_cases hs : s = 0
          · subst hs
            have hev : (fun t : ℝ ↦ |f (t • u)| / t ^ 2) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
              filter_upwards
                [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 2))] with t ht
              rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
              have hnorm : ‖t • u‖ ≤ 2 := by
                rw [norm_smul, Real.norm_eq_abs, hu, mul_one]; exact ht.le
              rw [hf_ball _ hnorm, abs_zero, zero_div]
            exact continuousAt_const.congr hev.symm
          · let L : ℝ →L[ℝ] ℝᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) u
            exact (((hf_c2.continuous.comp L.continuous).abs.continuousOn).div
              (continuous_pow 2).continuousOn fun t ht ↦ pow_ne_zero 2 ht).continuousAt
              (isOpen_ne.mem_nhds hs)
        have hcs_all : HasCompactSupport (fun s : ℝ ↦ |f (s • u)| / s ^ 2) :=
          HasCompactSupport.of_support_subset_isCompact
            (isCompact_Icc (a := -T) (b := T)) fun s hs ↦ by
            by_contra hnot
            have habs : T < |s| := by
              rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
              rcases hnot with hlt | hgt
              · rw [abs_of_neg (by linarith)]; linarith
              · rw [abs_of_pos (by linarith)]; linarith
            exact hs (by dsimp only; rw [hvan_u0 s habs.le, abs_zero, zero_div])
        exact (hcont_all.integrable_of_hasCompactSupport hcs_all).integrableOn
      have hfu_le : (∫ s in S..T, |f (s • u)| / s ^ 2) ≤
          ∫ s in Ioi (0 : ℝ), |f (s • u)| / s ^ 2 := by
        rw [intervalIntegral.integral_of_le hST]
        refine MeasureTheory.setIntegral_mono_set hfu_int_Ioi
          (Eventually.of_forall fun s ↦ div_nonneg (abs_nonneg _) (sq_nonneg _)) ?_
        exact Eventually.of_forall fun s hs ↦ lt_trans hS_pos hs.1
      calc ∫ s in S..T, ψ s
          ≤ ∫ s in S..T, ((2 * M_reg * japBracket x * r) * (s ^ 2)⁻¹ +
              r * (|f (s • u)| / s ^ 2)) :=
            intervalIntegral.integral_mono_on hST (hψ_cont.intervalIntegrable S T)
              (hcont_inv.intervalIntegrable.add hcont_fu.intervalIntegrable) hle
        _ = (2 * M_reg * japBracket x * r) * (∫ s in S..T, (s ^ 2)⁻¹) +
              r * ∫ s in S..T, |f (s • u)| / s ^ 2 := by
            rw [intervalIntegral.integral_add hcont_inv.intervalIntegrable
              hcont_fu.intervalIntegrable,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        _ ≤ (2 * M_reg * japBracket x * r) * S⁻¹ +
              r * ∫ s in Ioi (0 : ℝ), |f (s • u)| / s ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left (integral_inv_sq_le hS_pos hST) (by positivity))
              (mul_le_mul_of_nonneg_left hfu_le hr.le)
        _ = ((1 / 2 : ℝ) * M_reg + ∫ s in Ioi (0 : ℝ), |f (s • u)| / s ^ 2) * r := by
            dsimp only [S]
            have hjb_ne : japBracket x ≠ 0 := (japBracket_pos x).ne'
            field_simp [hjb_ne]
            ring
    -- Bound on `Ioi T`: `f(x + s u) = 0`, so `ψ s = r |f x| / (s² + r²) ≤ r |f x| / s²`.
    have hpart3 : (∫ s in Ioi T, ψ s) ≤ (1 / 4 : ℝ) * M_reg * r := by
      have hT_ge_S : 4 * japBracket x ≤ T := hST
      have hdom : IntegrableOn (fun s : ℝ ↦ (M_reg * japBracket x * r) * (s ^ 2)⁻¹)
          (Ioi T) volume := by
        have h1 : IntegrableOn (fun s : ℝ ↦ s ^ (-2 : ℝ)) (Ioi T) volume :=
          integrableOn_Ioi_rpow_of_lt (by norm_num) hT
        have h1m : IntegrableOn (fun s : ℝ ↦ (M_reg * japBracket x * r) * s ^ (-2 : ℝ))
            (Ioi T) volume := h1.const_mul _
        have heq : EqOn (fun s : ℝ ↦ (M_reg * japBracket x * r) * (s ^ 2)⁻¹)
            (fun s : ℝ ↦ (M_reg * japBracket x * r) * s ^ (-2 : ℝ)) (Ioi T) := by
          intro s hs
          dsimp only
          have hs_pos : 0 < s := lt_trans hT hs
          rw [Real.rpow_neg hs_pos.le, Real.rpow_two]
        exact h1m.congr_fun heq.symm measurableSet_Ioi
      have hle : ∀ s ∈ Ioi T, ψ s ≤ (M_reg * japBracket x * r) * (s ^ 2)⁻¹ := by
        intro s hs
        have hs_pos : 0 < s := lt_trans hT hs
        have hf0_s : f (x + s • u) = 0 := hvan_u s (by rw [abs_of_pos hs_pos]; exact hs.le)
        simp only [ψ, hf0_s, zero_sub, mul_neg, neg_div, abs_neg]
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < s ^ 2 + r ^ 2), abs_mul, abs_of_pos hr]
        have hden : s ^ 2 ≤ s ^ 2 + r ^ 2 := by nlinarith
        calc r * |f x| / (s ^ 2 + r ^ 2)
            ≤ r * (M_reg * japBracket x) / s ^ 2 := by
              refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hf0 x) hr.le)
                (by positivity)).trans ?_
              exact div_le_div_of_nonneg_left (by positivity) (pow_pos hs_pos 2) hden
          _ = (M_reg * japBracket x * r) * (s ^ 2)⁻¹ := by rw [div_eq_mul_inv]; ring
      have hint_rpow : (∫ s in Ioi T, (s ^ 2)⁻¹) = T⁻¹ := by
        have h1 := integral_Ioi_rpow_of_lt (a := -2) (c := T) (by norm_num) hT
        have heq : EqOn (fun s : ℝ ↦ (s ^ 2)⁻¹) (fun s : ℝ ↦ s ^ (-2 : ℝ)) (Ioi T) := by
          intro s hs
          dsimp only
          have hs_pos : 0 < s := lt_trans hT hs
          rw [Real.rpow_neg hs_pos.le, Real.rpow_two]
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq, h1]
        have h2 : (-2 : ℝ) + 1 = -1 := by norm_num
        rw [h2, Real.rpow_neg_one]
        ring
      calc ∫ s in Ioi T, ψ s
          ≤ ∫ s in Ioi T, (M_reg * japBracket x * r) * (s ^ 2)⁻¹ :=
            MeasureTheory.setIntegral_mono_on (hψ_int.mono_set (Set.Ioi_subset_Ioi hRT)) hdom
              measurableSet_Ioi hle
        _ = (M_reg * japBracket x * r) * ∫ s in Ioi T, (s ^ 2)⁻¹ := integral_const_mul _ _
        _ = (M_reg * japBracket x * r) * T⁻¹ := by rw [hint_rpow]
        _ ≤ (M_reg * japBracket x * r) * (4 * japBracket x)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hT_ge_S) (by positivity)
        _ = (1 / 4 : ℝ) * M_reg * r := by
            have hjb_ne : japBracket x ≠ 0 := (japBracket_pos x).ne'
            field_simp [hjb_ne]
    nlinarith [hpart1, hpart2, hpart3, hM_reg, hr]
  have hpos_tail : |∫ s in Ioi R, Φ s| ≤
      (29 * M_reg + ∫ s in Ioi (0 : ℝ), |f (s • ŷ)| / s ^ 2) * r := by
    calc |∫ s in Ioi R, Φ s|
        ≤ ∫ s in Ioi R, |Φ s| := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ _ := htail_one ŷ hŷ
  have hneg_tail : |∫ s in Iic (-R), Φ s| ≤
      (29 * M_reg + ∫ s in Ioi (0 : ℝ), |f (s • (-ŷ))| / s ^ 2) * r := by
    have hneg_eq : (∫ s in Iic (-R), Φ s) = ∫ s in Ioi R, Φ (-s) :=
      (integral_comp_neg_Ioi R Φ).symm
    rw [hneg_eq]
    calc |∫ s in Ioi R, Φ (-s)|
        ≤ ∫ s in Ioi R, |Φ (-s)| := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ = ∫ s in Ioi R, |r * (f (x + s • (-ŷ)) - f x) / (s ^ 2 + r ^ 2)| := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
          simp only [Φ, neg_smul, smul_neg, neg_sq]
      _ ≤ _ := htail_one (-ŷ) (by rw [norm_neg, hŷ])
  -- Sum the two half-line origin radial integrals into `∫_ℝ |f(s ŷ)| / s² ≤ M_rad`.
  have hrad_sum :
      (∫ s in Ioi (0 : ℝ), |f (s • ŷ)| / s ^ 2) +
        (∫ s in Ioi (0 : ℝ), |f (s • (-ŷ))| / s ^ 2) =
      ∫ s : ℝ, |f (s • ŷ)| / s ^ 2 := by
    have hcont_all : Continuous (fun s : ℝ ↦ |f (s • ŷ)| / s ^ 2) := by
      rw [continuous_iff_continuousAt]
      intro s
      by_cases hs : s = 0
      · subst hs
        have hev : (fun t : ℝ ↦ |f (t • ŷ)| / t ^ 2) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
          filter_upwards
            [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 2))] with t ht
          rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
          have hnorm : ‖t • ŷ‖ ≤ 2 := by
            rw [norm_smul, Real.norm_eq_abs, hŷ, mul_one]; exact ht.le
          rw [hf_ball _ hnorm, abs_zero, zero_div]
        exact continuousAt_const.congr hev.symm
      · let L : ℝ →L[ℝ] ℝᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) ŷ
        exact (((hf_c2.continuous.comp L.continuous).abs.continuousOn).div
          (continuous_pow 2).continuousOn fun t ht ↦ pow_ne_zero 2 ht).continuousAt
          (isOpen_ne.mem_nhds hs)
    have hcs_all : HasCompactSupport (fun s : ℝ ↦ |f (s • ŷ)| / s ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T) (b := T)) fun s hs ↦ by
        by_contra hnot
        have habs : T < |s| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with hlt | hgt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hnorm : Rsupp ≤ ‖s • ŷ‖ := by
          rw [norm_smul, Real.norm_eq_abs, hŷ, mul_one]
          linarith [le_max_right (S + 1) (Rsupp + ‖x‖ + 2), norm_nonneg x]
        exact hs (by dsimp only; rw [hsupp _ hnorm, abs_zero, zero_div])
    have hint_all : Integrable (fun s : ℝ ↦ |f (s • ŷ)| / s ^ 2) :=
      hcont_all.integrable_of_hasCompactSupport hcs_all
    have hneg_half : (∫ s in Ioi (0 : ℝ), |f (s • (-ŷ))| / s ^ 2) =
        ∫ s in Iic (0 : ℝ), |f (s • ŷ)| / s ^ 2 := by
      have h2 := integral_comp_neg_Ioi (0 : ℝ) (fun s : ℝ ↦ |f (s • ŷ)| / s ^ 2)
      simpa [neg_zero, neg_smul, smul_neg, neg_sq] using h2
    rw [hneg_half, add_comm, ← MeasureTheory.setIntegral_union
      (Set.disjoint_left.mpr fun s h1 h2 ↦ not_lt.mpr h1 h2) measurableSet_Ioi
      hint_all.integrableOn hint_all.integrableOn, Set.Iic_union_Ioi,
      MeasureTheory.setIntegral_univ]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have htotal : |∫ s : ℝ, Φ s| ≤ (59 * M_reg + M_rad) * r := by
    rw [hsplit_all]
    have htri : |(∫ s in (0 : ℝ)..R, (Φ s + Φ (-s))) + (∫ s in Iic (-R), Φ s) +
        (∫ s in Ioi R, Φ s)| ≤
        |∫ s in (0 : ℝ)..R, (Φ s + Φ (-s))| + |∫ s in Iic (-R), Φ s| + |∫ s in Ioi R, Φ s| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hrad_le := hrad ŷ hŷ
    nlinarith [htri, hnear, hpos_tail, hneg_tail, hrad_sum, hrad_le, hr]
  calc Real.pi⁻¹ * |∫ s : ℝ, Φ s|
      ≤ Real.pi⁻¹ * ((59 * M_reg + M_rad) * r) :=
        mul_le_mul_of_nonneg_left htotal (inv_nonneg.mpr Real.pi_pos.le)
    _ ≤ (20 * M_reg + M_rad) * r := by
        rw [inv_mul_le_iff₀ Real.pi_pos]
        calc (59 * M_reg + M_rad) * r
            ≤ 3 * ((20 * M_reg + M_rad) * r) := by nlinarith [hM_reg, hM_rad, hr]
          _ ≤ Real.pi * ((20 * M_reg + M_rad) * r) :=
              mul_le_mul_of_nonneg_right hpi.le (by positivity)

/-- Dyadic radial integral bound: for every `j : ℕ` and unit vector `u ∈ ℝᵈ`, the shell radial
integral `∫_{2^j}^{2^{j+1}} |ω(s u)| / s² ds` is bounded by
`16 ∫_{2^j}^{2^{j+1}} G*(r)/(1 + r²) dr`. -/
theorem dyadic_radial_integral_le (hd : 1 ≤ d) {C_reg C_gr : ℝ} {ω : ℝᵈ → ℝ}
    (hω : IsBMWeight C_reg C_gr ω) (j : ℕ) {u : ℝᵈ} (hu : ‖u‖ = 1) :
    (∫ s in ((2 : ℝ) ^ j)..((2 : ℝ) ^ (j + 1)), |ω (s • u)| / s ^ 2) ≤
      16 * ∫ r in ((2 : ℝ) ^ j)..((2 : ℝ) ^ (j + 1)), weightRadialSup ω r / (1 + r ^ 2) := by
  set a : ℝ := (2 : ℝ) ^ j
  have ha_ge1 : 1 ≤ a := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha_ge1
  have hab : a ≤ 2 * a := by linarith
  have h2a : (2 : ℝ) ^ (j + 1) = 2 * a := by simp only [a, pow_succ]; ring
  rw [h2a]
  have hcont_ω : Continuous (fun s : ℝ ↦ |ω (s • u)|) := by
    let L : ℝ →L[ℝ] ℝᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) u
    exact (hω.smooth.continuous.comp L.continuous).abs
  have hcont_lhs : ContinuousOn (fun s : ℝ ↦ |ω (s • u)| / s ^ 2) (uIcc a (2 * a)) :=
    hcont_ω.continuousOn.div (continuous_pow 2).continuousOn fun s hs ↦ by
      rw [Set.uIcc_of_le hab] at hs
      exact pow_ne_zero 2 (lt_of_lt_of_le ha_pos hs.1).ne'
  -- Step 1: for EVERY `r ∈ [a, 2a]`, `∫_a^{2a} |ω(s u)| / s² ds ≤ (2 / a) * G*(r)`.
  have hpt : ∀ r ∈ Icc a (2 * a),
      (∫ s in a..(2 * a), |ω (s • u)| / s ^ 2) ≤ (2 / a) * weightRadialSup ω r := by
    intro r hr_mem
    have hr_pos : 0 < r := lt_of_lt_of_le ha_pos hr_mem.1
    have hstep1 : (∫ s in a..(2 * a), |ω (s • u)| / s ^ 2) ≤
        a⁻¹ ^ 2 * ∫ s in a..(2 * a), |ω (s • u)| := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hab hcont_lhs.intervalIntegrable
        ((continuous_const.mul hcont_ω).intervalIntegrable a (2 * a)) fun s hs ↦ ?_
      rw [div_eq_mul_inv, mul_comm (a⁻¹ ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [inv_pow]
      exact inv_anti₀ (pow_pos ha_pos 2) (pow_le_pow_left₀ ha_pos.le hs.1 2)
    have hstep2 : (∫ s in a..(2 * a), |ω (s • u)|) ≤ r * weightRadialAvg ω (r • u) := by
      have hsub : (∫ s in a..(2 * a), |ω (s • u)|) =
          r * ∫ t in (a / r)..((2 * a) / r), |ω (t • (r • u))| := by
        have h := intervalIntegral.mul_integral_comp_mul_left (c := r)
          (a := a / r) (b := (2 * a) / r) (f := fun s : ℝ ↦ |ω (s • u)|)
        have h1 : r * (a / r) = a := mul_div_cancel₀ a hr_pos.ne'
        have h2 : r * ((2 * a) / r) = 2 * a := mul_div_cancel₀ (2 * a) hr_pos.ne'
        rw [h1, h2] at h
        rw [← h]
        congr 1
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [smul_smul, mul_comm t r]
      rw [hsub, weightRadialAvg]
      refine mul_le_mul_of_nonneg_left ?_ hr_pos.le
      have hlo : (1 / 2 : ℝ) ≤ a / r := by
        rw [le_div_iff₀ hr_pos]; linarith [hr_mem.2]
      have hhi : (2 * a) / r ≤ 2 := by
        rw [div_le_iff₀ hr_pos]; linarith [hr_mem.1]
      have hle_ab : a / r ≤ (2 * a) / r := div_le_div_of_nonneg_right hab hr_pos.le
      rw [intervalIntegral.integral_of_le hle_ab, intervalIntegral.integral_of_le (by norm_num)]
      have hcont_t : Continuous (fun t : ℝ ↦ |ω (t • (r • u))|) := by
        let L : ℝ →L[ℝ] ℝᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (r • u)
        exact (hω.smooth.continuous.comp L.continuous).abs
      refine MeasureTheory.setIntegral_mono_set
        (hcont_t.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      exact Eventually.of_forall fun t ht ↦ ⟨lt_of_le_of_lt hlo ht.1, ht.2.trans hhi⟩
    have hstep3 : weightRadialAvg ω (r • u) ≤ weightRadialSup ω r := by
      rw [weightRadialSup_eq_unitSphere hr_pos]
      have hbdd : BddAbove ((fun v : ℝᵈ ↦ weightRadialAvg ω (r • v)) '' sphere (0 : ℝᵈ) 1) :=
        ((isCompact_sphere (0 : ℝᵈ) 1).image
          ((continuous_weightRadialAvg hω.smooth.continuous).comp
            (continuous_const_smul r))).bddAbove
      exact le_csSup hbdd ⟨u, by simpa [mem_sphere_zero_iff_norm] using hu, rfl⟩
    calc (∫ s in a..(2 * a), |ω (s • u)| / s ^ 2)
        ≤ a⁻¹ ^ 2 * (r * weightRadialAvg ω (r • u)) :=
          hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))
      _ ≤ a⁻¹ ^ 2 * ((2 * a) * weightRadialSup ω r) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul hr_mem.2 hstep3 (weightRadialAvg_nonneg _ _) (by positivity)
      _ = (2 / a) * weightRadialSup ω r := by field_simp [ha_pos.ne']
  -- Step 2: integrate both sides over `r ∈ [a, 2a]` and use `2 / a² ≤ 16 / (1 + r²)`.
  have hcont_sup : ContinuousOn (fun r : ℝ ↦ weightRadialSup ω r) (uIcc a (2 * a)) :=
    (continuousOn_weightRadialSup hd hω.smooth.continuous).mono fun r hr ↦ by
      rw [Set.uIcc_of_le hab] at hr
      exact lt_of_lt_of_le ha_pos hr.1
  have hcont_rhs : ContinuousOn (fun r : ℝ ↦ weightRadialSup ω r / (1 + r ^ 2)) (uIcc a (2 * a)) :=
    hcont_sup.div (continuous_const.add (continuous_pow 2)).continuousOn
      fun r _ ↦ (by positivity : (0 : ℝ) < 1 + r ^ 2).ne'
  have hint_const : a * (∫ s in a..(2 * a), |ω (s • u)| / s ^ 2) =
      ∫ _r in a..(2 * a), (∫ s in a..(2 * a), |ω (s • u)| / s ^ 2) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have havg_le : a * (∫ s in a..(2 * a), |ω (s • u)| / s ^ 2) ≤
      ∫ r in a..(2 * a), (16 * a) * (weightRadialSup ω r / (1 + r ^ 2)) := by
    rw [hint_const]
    refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
      (continuousOn_const.mul hcont_rhs).intervalIntegrable fun r hr ↦ ?_
    have hr_pos : 0 < r := lt_of_lt_of_le ha_pos hr.1
    have hsup_nn : 0 ≤ weightRadialSup ω r :=
      weightRadialSup_nonneg hd hω.smooth.continuous hr_pos
    have hden : 1 + r ^ 2 ≤ 8 * a ^ 2 := by nlinarith [hr.2, ha_ge1]
    have hcoef : 2 / a ≤ (16 * a) / (1 + r ^ 2) := by
      rw [div_le_div_iff₀ ha_pos (by positivity)]
      nlinarith
    calc (∫ s in a..(2 * a), |ω (s • u)| / s ^ 2)
        ≤ (2 / a) * weightRadialSup ω r := hpt r hr
      _ ≤ ((16 * a) / (1 + r ^ 2)) * weightRadialSup ω r :=
          mul_le_mul_of_nonneg_right hcoef hsup_nn
      _ = (16 * a) * (weightRadialSup ω r / (1 + r ^ 2)) := by ring
  rw [intervalIntegral.integral_const_mul] at havg_le
  have h1 : a * (∫ s in a..(2 * a), |ω (s • u)| / s ^ 2) ≤
      a * (16 * ∫ r in a..(2 * a), weightRadialSup ω r / (1 + r ^ 2)) := by linarith
  exact le_of_mul_le_mul_left h1 ha_pos

/-- Origin radial integral bound for any compactly supported BM weight `ω`:
`∫_ℝ |ω(s u)| / s² ds ≤ 32 C_gr` for every unit vector `u ∈ ℝᵈ`. -/
theorem integral_abs_div_sq_le_of_isBMWeight (hd : 1 ≤ d) {C_reg C_gr : ℝ} {ω : ℝᵈ → ℝ}
    (hω : IsBMWeight C_reg C_gr ω) (hω_cs : HasCompactSupport ω)
    {u : ℝᵈ} (hu : ‖u‖ = 1) :
    (∫ s : ℝ, |ω (s • u)| / s ^ 2) ≤ 32 * C_gr := by
  obtain ⟨R, hR, hsupp⟩ := exists_radius_support_subset hω_cs
  obtain ⟨K, hK_nat⟩ := exists_nat_gt R
  have hK : R < (2 : ℝ) ^ K := hK_nat.trans (by exact_mod_cast Nat.lt_two_pow_self)
  have hhalf : ∀ v : ℝᵈ, ‖v‖ = 1 →
      (∫ s in Ioi (0 : ℝ), |ω (s • v)| / s ^ 2) ≤ 16 * C_gr := by
    intro v hv
    have hcont_all : Continuous (fun s : ℝ ↦ |ω (s • v)| / s ^ 2) := by
      rw [continuous_iff_continuousAt]
      intro s
      by_cases hs : s = 0
      · subst hs
        have hev : (fun t : ℝ ↦ |ω (t • v)| / t ^ 2) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
          filter_upwards
            [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 2))] with t ht
          rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
          have hnorm : ‖t • v‖ ≤ 2 := by
            rw [norm_smul, Real.norm_eq_abs, hv, mul_one]; exact ht.le
          rw [hω.zero_on_ball _ hnorm, abs_zero, zero_div]
        exact continuousAt_const.congr hev.symm
      · let L : ℝ →L[ℝ] ℝᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v
        exact (((hω.smooth.continuous.comp L.continuous).abs.continuousOn).div
          (continuous_pow 2).continuousOn fun t ht ↦ pow_ne_zero 2 ht).continuousAt
          (isOpen_ne.mem_nhds hs)
    have hEq_Ioc : (∫ s in Ioi (0 : ℝ), |ω (s • v)| / s ^ 2) =
        ∫ s in (1 : ℝ)..((2 : ℝ) ^ K), |ω (s • v)| / s ^ 2 := by
      have h1K : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      rw [intervalIntegral.integral_of_le h1K]
      have hcs_v : HasCompactSupport (fun s : ℝ ↦ |ω (s • v)| / s ^ 2) :=
        HasCompactSupport.of_support_subset_isCompact
          (isCompact_Icc (a := -R) (b := R)) fun s hs ↦ by
          by_contra hnot
          have habs : R < |s| := by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
            rcases hnot with hlt | hgt
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          have hnorm : R ≤ ‖s • v‖ := by
            rw [norm_smul, Real.norm_eq_abs, hv, mul_one]; exact habs.le
          exact hs (by dsimp only; rw [hsupp _ hnorm, abs_zero, zero_div])
      have hint_v : Integrable (fun s : ℝ ↦ |ω (s • v)| / s ^ 2) :=
        hcont_all.integrable_of_hasCompactSupport hcs_v
      have hunion1 : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
      have hunion2 : Ioi (1 : ℝ) = Ioc 1 ((2 : ℝ) ^ K) ∪ Ioi ((2 : ℝ) ^ K) :=
        (Set.Ioc_union_Ioi_eq_Ioi h1K).symm
      have hd1 : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
        Set.disjoint_left.mpr fun s h1 h2 ↦ not_lt.mpr h1.2 h2
      have hd2 : Disjoint (Ioc (1 : ℝ) ((2 : ℝ) ^ K)) (Ioi ((2 : ℝ) ^ K)) :=
        Set.disjoint_left.mpr fun s h1 h2 ↦ not_lt.mpr h1.2 h2
      have hz1 : (∫ s in Ioc (0 : ℝ) 1, |ω (s • v)| / s ^ 2) = 0 := by
        have hEq : EqOn (fun s : ℝ ↦ |ω (s • v)| / s ^ 2) (fun _ ↦ (0 : ℝ)) (Ioc 0 1) := by
          intro s hs; dsimp only
          have hnorm : ‖s • v‖ ≤ 2 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs.1, hv, mul_one]; linarith [hs.2]
          rw [hω.zero_on_ball _ hnorm, abs_zero, zero_div]
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hEq, integral_zero]
      have hz2 : (∫ s in Ioi ((2 : ℝ) ^ K), |ω (s • v)| / s ^ 2) = 0 := by
        have hEq : EqOn (fun s : ℝ ↦ |ω (s • v)| / s ^ 2) (fun _ ↦ (0 : ℝ))
            (Ioi ((2 : ℝ) ^ K)) := by
          intro s hs; dsimp only
          have hs_pos : 0 < s := lt_trans (by positivity) hs
          have hnorm : R ≤ ‖s • v‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, hv, mul_one]; linarith [hs.out]
          rw [hsupp _ hnorm, abs_zero, zero_div]
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hEq, integral_zero]
      rw [hunion1, MeasureTheory.setIntegral_union hd1 measurableSet_Ioi
          hint_v.integrableOn hint_v.integrableOn,
        hunion2, MeasureTheory.setIntegral_union hd2 measurableSet_Ioi
          hint_v.integrableOn hint_v.integrableOn, hz1, hz2, zero_add, add_zero]
    rw [hEq_Ioc]
    have hsum_lhs : (∫ s in (1 : ℝ)..((2 : ℝ) ^ K), |ω (s • v)| / s ^ 2) =
        ∑ j ∈ Finset.range K, ∫ s in ((2 : ℝ) ^ j)..((2 : ℝ) ^ (j + 1)), |ω (s • v)| / s ^ 2 := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
        (f := fun s : ℝ ↦ |ω (s • v)| / s ^ 2) (a := fun j : ℕ ↦ (2 : ℝ) ^ j) (n := K)
        fun j _ ↦ hcont_all.intervalIntegrable _ _
      simpa using h.symm
    have hsum_rhs :
        (∑ j ∈ Finset.range K,
          ∫ r in ((2 : ℝ) ^ j)..((2 : ℝ) ^ (j + 1)), weightRadialSup ω r / (1 + r ^ 2)) =
        ∫ r in (1 : ℝ)..((2 : ℝ) ^ K), weightRadialSup ω r / (1 + r ^ 2) := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
        (f := fun r : ℝ ↦ weightRadialSup ω r / (1 + r ^ 2)) (a := fun j : ℕ ↦ (2 : ℝ) ^ j) (n := K)
        fun j _ ↦ by
          have hab : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) :=
            pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
          exact ((continuousOn_weightRadialSup hd hω.smooth.continuous).mono fun r hr ↦ by
            rw [Set.uIcc_of_le hab] at hr
            exact lt_of_lt_of_le (by positivity) hr.1).div
            (continuous_const.add (continuous_pow 2)).continuousOn
            (fun r _ ↦ (by positivity : (0 : ℝ) < 1 + r ^ 2).ne') |>.intervalIntegrable
      simpa using h
    have hrhs_le : (∫ r in (1 : ℝ)..((2 : ℝ) ^ K), weightRadialSup ω r / (1 + r ^ 2)) ≤ C_gr := by
      rw [intervalIntegral.integral_of_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))]
      refine (MeasureTheory.setIntegral_mono_set hω.radialSup_integrable ?_ ?_).trans
        hω.growth_bound
      · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr ↦
          div_nonneg (weightRadialSup_nonneg hd hω.smooth.continuous hr) (by positivity))
      · exact Eventually.of_forall fun r hr ↦ lt_trans zero_lt_one hr.1
    rw [hsum_lhs]
    calc ∑ j ∈ Finset.range K, ∫ s in ((2 : ℝ) ^ j)..((2 : ℝ) ^ (j + 1)), |ω (s • v)| / s ^ 2
        ≤ ∑ j ∈ Finset.range K,
            16 * ∫ r in ((2 : ℝ) ^ j)..((2 : ℝ) ^ (j + 1)), weightRadialSup ω r / (1 + r ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ dyadic_radial_integral_le hd hω j hv
      _ = 16 * ∑ j ∈ Finset.range K,
            ∫ r in ((2 : ℝ) ^ j)..((2 : ℝ) ^ (j + 1)), weightRadialSup ω r / (1 + r ^ 2) :=
          (Finset.mul_sum _ _ _).symm
      _ = 16 * ∫ r in (1 : ℝ)..((2 : ℝ) ^ K), weightRadialSup ω r / (1 + r ^ 2) := by rw [hsum_rhs]
      _ ≤ 16 * C_gr := mul_le_mul_of_nonneg_left hrhs_le (by norm_num)
  -- Combine `Iic 0` and `Ioi 0`.
  have hcont_u : Continuous (fun s : ℝ ↦ |ω (s • u)| / s ^ 2) := by
    rw [continuous_iff_continuousAt]
    intro s
    by_cases hs : s = 0
    · subst hs
      have hev : (fun t : ℝ ↦ |ω (t • u)| / t ^ 2) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
        filter_upwards
          [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 2))] with t ht
        rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
        have hnorm : ‖t • u‖ ≤ 2 := by
          rw [norm_smul, Real.norm_eq_abs, hu, mul_one]; exact ht.le
        rw [hω.zero_on_ball _ hnorm, abs_zero, zero_div]
      exact continuousAt_const.congr hev.symm
    · let L : ℝ →L[ℝ] ℝᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) u
      exact (((hω.smooth.continuous.comp L.continuous).abs.continuousOn).div
        (continuous_pow 2).continuousOn fun t ht ↦ pow_ne_zero 2 ht).continuousAt
        (isOpen_ne.mem_nhds hs)
  have hcs_u : HasCompactSupport (fun s : ℝ ↦ |ω (s • u)| / s ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) fun s hs ↦ by
      by_contra hnot
      have habs : R < |s| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hnorm : R ≤ ‖s • u‖ := by
        rw [norm_smul, Real.norm_eq_abs, hu, mul_one]; exact habs.le
      exact hs (by dsimp only; rw [hsupp _ hnorm, abs_zero, zero_div])
  have hint_u : Integrable (fun s : ℝ ↦ |ω (s • u)| / s ^ 2) :=
    hcont_u.integrable_of_hasCompactSupport hcs_u
  have hsplit : (∫ s : ℝ, |ω (s • u)| / s ^ 2) =
      (∫ s in Ioi (0 : ℝ), |ω (s • (-u))| / s ^ 2) +
        (∫ s in Ioi (0 : ℝ), |ω (s • u)| / s ^ 2) := by
    have hneg_half : (∫ s in Ioi (0 : ℝ), |ω (s • (-u))| / s ^ 2) =
        ∫ s in Iic (0 : ℝ), |ω (s • u)| / s ^ 2 := by
      have h2 := integral_comp_neg_Ioi (0 : ℝ) (fun s : ℝ ↦ |ω (s • u)| / s ^ 2)
      simpa [neg_zero, neg_smul, smul_neg, neg_sq] using h2
    rw [hneg_half, ← MeasureTheory.setIntegral_union
      (Set.disjoint_left.mpr fun s h1 h2 ↦ not_lt.mpr h1 h2) measurableSet_Ioi
      hint_u.integrableOn hint_u.integrableOn, Set.Iic_union_Ioi,
      MeasureTheory.setIntegral_univ]
  rw [hsplit]
  linarith [hhalf (-u) (by rw [norm_neg, hu]), hhalf u hu]

/-! ### 2. Dimension `d = 1` Cohen Proposition 2.2 (`PSH-BM`) -/

private lemma orthComp_dim_one {ŷ : EuclideanSpace ℝ (Fin 1)} (hŷ : ‖ŷ‖ = 1)
    (w : EuclideanSpace ℝ (Fin 1)) : orthComp ŷ w = 0 := by
  ext i
  fin_cases i
  have hsq : ŷ 0 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq ŷ
    rw [hŷ] at h
    simpa [Fin.sum_univ_one, Real.norm_eq_abs] using h.symm
  have hinner : inner ℝ w ŷ = w 0 * ŷ 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp [mul_comm]
  change w 0 - inner ℝ w ŷ * ŷ 0 = 0
  rw [hinner, show w 0 - w 0 * ŷ 0 * ŷ 0 = w 0 * (1 - ŷ 0 ^ 2) by ring, hsq]
  ring

/-- **Cohen Proposition 2.2 (`PSH-BM`) in dimension `d = 1`:** no weight modification is needed;
`u(x + i y) = E ω(x + i y) + (21 C_reg + 32 C_gr) |y|` is plurisubharmonic via reflection
subharmonicity across `ℝ`. -/
theorem exists_psh_bm_dim_one {C_reg C_gr : ℝ} (hreg : 0 < C_reg) (hgr : 0 < C_gr)
    {ω : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hω : IsBMWeight C_reg C_gr ω) (hω_cs : HasCompactSupport ω) :
    ∃ u : EuclideanSpace ℂ (Fin 1) → ℝ,
      IsPlurisubharmonic u ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), u (ofRealVec x) ≤ ω x) ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), ‖x‖ ≤ 2 → u (ofRealVec x) = 0) ∧
      (∀ x₁ x₂ : EuclideanSpace ℝ (Fin 1),
        |u (ofRealVec x₁) - u (ofRealVec x₂)| ≤ C_reg * ‖x₁ - x₂‖) ∧
      (∀ x y : EuclideanSpace ℝ (Fin 1),
        u (ofRealVec x) ≤ u (mkComplexVec x y) ∧
        u (mkComplexVec x y) ≤ u (ofRealVec x) + (42 * C_reg + 64 * C_gr) * ‖y‖) := by
  let σ : ℝ := 21 * C_reg + 32 * C_gr
  let u : EuclideanSpace ℂ (Fin 1) → ℝ := fun z ↦ poissonExt ω z + σ * ‖imVec z‖
  have hω_c2 : ContDiff ℝ 2 ω := hω.smooth.of_le (by simp)
  have hdiff : ∀ x y : EuclideanSpace ℝ (Fin 1),
      |poissonExt ω (mkComplexVec x y) - ω x| ≤ (20 * C_reg + 32 * C_gr) * ‖y‖ := by
    intro x y
    refine abs_poissonExt_sub_le hω_c2 hω_cs hω.zero_on_ball hreg.le (by positivity)
      (fun z ↦ ?_) (fun z ↦ ?_) (fun z ↦ ?_)
      (fun u hu ↦ integral_abs_div_sq_le_of_isBMWeight le_rfl hω hω_cs hu) x y
    · simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hω.deriv_bound 0 (by omega) z
    · simpa [norm_iteratedFDeriv_one] using hω.deriv_bound 1 (by omega) z
    · simpa [zpow_neg_one] using hω.deriv_bound 2 (by omega) z
  have hu_ofReal : ∀ x : EuclideanSpace ℝ (Fin 1), u (ofRealVec x) = ω x := fun x ↦ by
    have him : imVec (ofRealVec x) = 0 := by ext i; simp
    simp [u, poissonExt_ofRealVec, him]
  have hu_cont : Continuous u :=
    (continuous_poissonExt hω.smooth.continuous hω_cs).add
      (continuous_const.mul (continuous_norm.comp continuous_imVec))
  have hu_c2 : ContDiffOn ℝ 2 u {z : EuclideanSpace ℂ (Fin 1) | imVec z ≠ 0} :=
    (contDiffOn_poissonExt_compl_real hω_c2 hω_cs).add
      (contDiffOn_const.mul contDiffOn_norm_imVec_compl_real)
  have hu_psh : IsPlurisubharmonic u := by
    refine isPlurisubharmonic_of_dim_one hreg hu_cont ?_ hu_c2 ?_ ?_
    · intro x y
      simp only [u, imVec_mkComplexVec]
      rw [show EuclideanSpace.single (0 : Fin 1) (-y) = -EuclideanSpace.single 0 y by
        ext i; fin_cases i; simp]
      rw [poissonExt_mkComplexVec_neg, norm_neg]
    · intro z hz
      let v : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 1
      have hpe_c2 : ContDiffAt ℝ 2 (poissonExt ω) z :=
        (contDiffOn_poissonExt_compl_real hω_c2 hω_cs).contDiffAt
          (isOpen_compl_realSubspace.mem_nhds hz)
      have hnm_c2 : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℂ (Fin 1) ↦ ‖imVec w‖) z :=
        contDiffOn_norm_imVec_compl_real.contDiffAt (isOpen_compl_realSubspace.mem_nhds hz)
      have hadd : ∀ w : EuclideanSpace ℂ (Fin 1),
          iteratedFDeriv ℝ 2 u z ![w, w] =
            iteratedFDeriv ℝ 2 (poissonExt ω) z ![w, w] +
              σ * iteratedFDeriv ℝ 2 (fun z' : EuclideanSpace ℂ (Fin 1) ↦ ‖imVec z'‖) z
                ![w, w] := by
        intro w
        have hsm : (fun z' : EuclideanSpace ℂ (Fin 1) ↦ σ * ‖imVec z'‖) =
            σ • (fun z' : EuclideanSpace ℂ (Fin 1) ↦ ‖imVec z'‖) := by ext z'; simp
        have h1 := iteratedFDeriv_add_apply (f := poissonExt ω)
          (g := fun z' : EuclideanSpace ℂ (Fin 1) ↦ σ * ‖imVec z'‖)
          hpe_c2 (contDiffAt_const.mul hnm_c2)
        have h2 : iteratedFDeriv ℝ 2 (fun z' : EuclideanSpace ℂ (Fin 1) ↦ σ * ‖imVec z'‖) z =
            σ • iteratedFDeriv ℝ 2 (fun z' : EuclideanSpace ℂ (Fin 1) ↦ ‖imVec z'‖) z := by
          rw [hsm]; exact iteratedFDeriv_const_smul_apply hnm_c2
        have h3 := congrArg
          (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin 1)) ℝ ↦
            M ![w, w]) h1
        simp only [add_apply] at h3
        change (iteratedFDeriv ℝ 2
          (poissonExt ω + fun z' : EuclideanSpace ℂ (Fin 1) ↦ σ * ‖imVec z'‖) z) ![w, w] = _
        rw [h3, h2, smul_apply, smul_eq_mul]
      change 0 ≤ iteratedFDeriv ℝ 2 u z ![v, v] +
        iteratedFDeriv ℝ 2 u z ![Complex.I • v, Complex.I • v]
      rw [hadd v, hadd (Complex.I • v)]
      have hsum_eq :
          (iteratedFDeriv ℝ 2 (poissonExt ω) z ![v, v] +
              σ * iteratedFDeriv ℝ 2 (fun z' ↦ ‖imVec z'‖) z ![v, v]) +
            (iteratedFDeriv ℝ 2 (poissonExt ω) z ![Complex.I • v, Complex.I • v] +
              σ * iteratedFDeriv ℝ 2 (fun z' ↦ ‖imVec z'‖) z ![Complex.I • v, Complex.I • v]) =
          (iteratedFDeriv ℝ 2 (poissonExt ω) z ![v, v] +
              iteratedFDeriv ℝ 2 (poissonExt ω) z ![Complex.I • v, Complex.I • v]) +
            σ * (iteratedFDeriv ℝ 2 (fun z' ↦ ‖imVec z'‖) z ![v, v] +
              iteratedFDeriv ℝ 2 (fun z' ↦ ‖imVec z'‖) z ![Complex.I • v, Complex.I • v]) := by
        ring
      rw [hsum_eq, slice_laplacian_poissonExt hω_c2 hω_cs hz v, slice_laplacian_norm_imVec hz v]
      have hŷ : ‖‖imVec z‖⁻¹ • imVec z‖ = 1 := by
        have hr : 0 < ‖imVec z‖ := norm_pos_iff.mpr hz
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_cancel₀ hr.ne']
      rw [orthComp_dim_one hŷ (reVec v), orthComp_dim_one hŷ (imVec v)]
      have h0 : ∀ s : ℝ,
          iteratedFDeriv ℝ 2 ω (reVec z + s • (‖imVec z‖⁻¹ • imVec z)) ![0, 0] = 0 := fun s ↦ by
        simp [iteratedFDeriv_two_apply]
      simp_rw [h0]
      simp
    · intro x y hy
      have hof : mkComplexVec (EuclideanSpace.single (0 : Fin 1) x) 0 =
          ofRealVec (EuclideanSpace.single 0 x) := by ext i; simp
      rw [hof, hu_ofReal]
      simp only [u, imVec_mkComplexVec]
      have hnorm : ‖EuclideanSpace.single (0 : Fin 1) y‖ = y := by
        simp [Real.norm_eq_abs, abs_of_pos hy]
      have hd := (abs_le.mp (hdiff (EuclideanSpace.single 0 x) (EuclideanSpace.single 0 y))).1
      rw [hnorm] at hd ⊢
      dsimp only [σ]
      linarith
  refine ⟨u, hu_psh, fun x ↦ by rw [hu_ofReal], fun x hx ↦ by rw [hu_ofReal, hω.zero_on_ball x hx],
    fun x₁ x₂ ↦ ?_, fun x y ↦ ?_⟩
  · rw [hu_ofReal, hu_ofReal]
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := ω) (C := C_reg) (s := Set.univ)
      (fun z _ ↦ (hω.smooth.differentiable (by simp)).differentiableAt)
      (fun z _ ↦ by simpa [norm_iteratedFDeriv_one] using hω.deriv_bound 1 (by omega) z)
      convex_univ (mem_univ x₂) (mem_univ x₁)
    simpa [Real.norm_eq_abs] using hmvt
  · simp only [u, hu_ofReal, imVec_mkComplexVec]
    have hd := abs_le.mp (hdiff x y)
    dsimp only [σ]
    constructor <;> nlinarith [hd.1, hd.2, norm_nonneg y, hreg, hgr]

end MathlibExt.Analysis.Fourier.FractalUncertaintyPoissonBounds
