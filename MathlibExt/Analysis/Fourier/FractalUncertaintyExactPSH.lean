/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.Plurisubharmonic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Exact plurisubharmonic extension operator for higher-dimensional Beurling–Malliavin

This module implements the extension operator `poissonExt` from A. Cohen, *Fractal uncertainty in
higher dimensions*, Ann. of Math. 202 (2025), §3 (and S. Dyatlov's expository note §4) in arbitrary
dimension `d`:

$$E\omega(x + i y) := \frac{1}{\pi} \int_{-\infty}^{\infty} \frac{\omega(x + t y)}{1 + t^2}\,dt.$$

Main results:
1. **Basic properties:** `poissonExt_ofRealVec` (`E ω(x) = ω(x)`), `poissonExt_mkComplexVec_neg`
   (evenness in `y`), `poissonExt_nonpos`, `continuous_poissonExt`, and
   `contDiffOn_poissonExt_compl_real` (`C²` regularity on `ℂᵈ \ ℝᵈ`).
2. **Exact slice Laplacian identity (`slice_laplacian_poissonExt`):** for any compactly supported
   `C²` function `ω : ℝᵈ → ℝ`, any `z = x + i y ∈ ℂᵈ \ ℝᵈ` (`r = ‖y‖ > 0`, `ŷ = r⁻¹ • y`), and any
   `v = a + i b ∈ ℂᵈ`, Schwarz symmetry cancels `(1 + t²)` and FTC drops longitudinal components
   along `ŷ`, yielding
   $$D^2(E\omega)(z)(v, v) + D^2(E\omega)(z)(i v, i v) =
     \frac{1}{\pi \|y\|} \left(\int_{\mathbb{R}} D^2\omega(x + s\hat y)(a_\perp, a_\perp)\,ds +
       \int_{\mathbb{R}} D^2\omega(x + s\hat y)(b_\perp, b_\perp)\,ds\right).$$
3. **Slice Laplacian of `‖Im z‖` (`slice_laplacian_norm_imVec`):**
   $$D^2(\|\operatorname{Im} z\|)(v, v) + D^2(\|\operatorname{Im} z\|)(i v, i v) =
     \frac{\|a_\perp\|^2 + \|b_\perp\|^2}{\|y\|}.$$
4. **Cohen Proposition 3.1 (`isPlurisubharmonic_poissonExt_add_norm_imVec`):** for `d ≥ 2`, if
   `∫ D²ω(x + s ŷ)(v_hat, v_hat) ds + π σ ≥ 0` for all `x ∈ ℝᵈ` and all orthonormal pairs
   `(ŷ, v_hat)`, then `z ↦ E ω(z) + σ ‖Im z‖` is continuous and plurisubharmonic on all of `ℂᵈ`.
5. **Two-plane spherical second-derivative identity
   (`integral_secondDeriv_eq_spherical_deriv`, `integral_secondDeriv_origin_eq_of_const_radial`):**
   if `ω = 0` on `closedBall 0 2` and `F θ = ∫ s⁻² ω(s (cos θ ŷ + sin θ v_hat)) ds`, then
   `∫ D²ω(s ŷ)(v_hat, v_hat) ds = F''(0) + F(0)`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Fourier.FractalUncertaintyExactPSH

open MeasureTheory Metric Real Set Topology Filter
open MathlibExt.Analysis.Complex.Plurisubharmonic

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)
local notation "ℂᵈ" => EuclideanSpace ℂ (Fin d)

/-! ### 1. Extension operator and basic properties -/

/-- The Poisson extension operator `E ω (x + i y) = π⁻¹ ∫ ω(x + t y) / (1 + t²) dt` on `ℂᵈ`. -/
noncomputable def poissonExt (ω : ℝᵈ → ℝ) (z : ℂᵈ) : ℝ :=
  Real.pi⁻¹ * ∫ t : ℝ, ω (reVec z + t • imVec z) / (1 + t ^ 2)

lemma poissonExt_ofRealVec (ω : ℝᵈ → ℝ) (x : ℝᵈ) :
    poissonExt ω (ofRealVec x) = ω x := by
  have hre : reVec (ofRealVec x) = x := by ext i; simp
  have him : imVec (ofRealVec x) = 0 := by ext i; simp
  rw [poissonExt, hre, him]
  simp only [smul_zero, add_zero, div_eq_mul_inv]
  rw [integral_const_mul, integral_univ_inv_one_add_sq]
  field_simp [Real.pi_ne_zero]

lemma poissonExt_mkComplexVec_neg (ω : ℝᵈ → ℝ) (x y : ℝᵈ) :
    poissonExt ω (mkComplexVec x (-y)) = poissonExt ω (mkComplexVec x y) := by
  rw [poissonExt, poissonExt, reVec_mkComplexVec, imVec_mkComplexVec,
    reVec_mkComplexVec, imVec_mkComplexVec]
  congr 1
  have h := Measure.integral_comp_mul_left (fun t : ℝ ↦ ω (x + t • y) / (1 + t ^ 2)) (-1)
  simpa [smul_neg, neg_smul, neg_sq] using h

lemma poissonExt_nonpos {ω : ℝᵈ → ℝ} (hω : ∀ x : ℝᵈ, ω x ≤ 0) (z : ℂᵈ) :
    poissonExt ω z ≤ 0 := by
  rw [poissonExt]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr Real.pi_pos.le) ?_
  exact integral_nonpos fun t ↦ div_nonpos_of_nonpos_of_nonneg (hω _) (by positivity)

lemma exists_radius_support_subset {ω : ℝᵈ → ℝ} (hω : HasCompactSupport ω) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : ℝᵈ, R ≤ ‖x‖ → ω x = 0 := by
  obtain ⟨R₀, hR₀⟩ := hω.isBounded.subset_closedBall (0 : ℝᵈ)
  refine ⟨max 1 (R₀ + 1), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x hx ↦ ?_⟩
  by_contra hne
  have hmem : x ∈ closedBall (0 : ℝᵈ) R₀ := hR₀ (subset_tsupport ω hne)
  rw [mem_closedBall_zero_iff] at hmem
  have h1 : R₀ + 1 ≤ ‖x‖ := (le_max_right 1 (R₀ + 1)).trans hx
  linarith

lemma exists_abs_bound_of_compactSupport {ω : ℝᵈ → ℝ}
    (hω_cont : Continuous ω) (hω_cs : HasCompactSupport ω) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝᵈ, |ω x| ≤ M := by
  obtain ⟨R, hR, hsupp⟩ := exists_radius_support_subset hω_cs
  obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall (0 : ℝᵈ) R).exists_isMaxOn
    ⟨0, mem_closedBall_self hR.le⟩ hω_cont.abs.continuousOn
  refine ⟨max 0 |ω x₀|, le_max_left _ _, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ R
  · exact (hx₀ (mem_closedBall_zero_iff.mpr hx)).trans (le_max_right _ _)
  · push Not at hx
    rw [hsupp x hx.le, abs_zero]
    exact le_max_left _ _

/-- `poissonExt ω` is continuous on all of `ℂᵈ` whenever `ω` is continuous with compact support. -/
theorem continuous_poissonExt {ω : ℝᵈ → ℝ}
    (hω_cont : Continuous ω) (hω_cs : HasCompactSupport ω) :
    Continuous (poissonExt ω) := by
  obtain ⟨M, hM_nn, hM⟩ := exists_abs_bound_of_compactSupport hω_cont hω_cs
  refine continuous_const.mul ?_
  refine MeasureTheory.continuous_of_dominated (bound := fun t : ℝ ↦ M / (1 + t ^ 2)) ?_ ?_ ?_ ?_
  · intro z
    let L : ℝ →L[ℝ] ℝᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (imVec z)
    have hc : Continuous (fun t : ℝ ↦ ω (reVec z + L t) / (1 + t ^ 2)) :=
      (hω_cont.comp (continuous_const.add L.continuous)).div
        (continuous_const.add (continuous_pow 2)) fun t ↦ (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'
    exact hc.aestronglyMeasurable
  · intro z
    refine Eventually.of_forall fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + t ^ 2)]
    exact div_le_div_of_nonneg_right (hM _) (by positivity)
  · simp_rw [div_eq_mul_inv]
    exact integrable_inv_one_add_sq.const_mul M
  · refine Eventually.of_forall fun t ↦ ?_
    refine Continuous.div ?_ continuous_const fun _ ↦ (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'
    exact hω_cont.comp (continuous_reVec.add ((continuous_const_smul t).comp continuous_imVec))

/-! ### 2. Compact-interval truncation and `C²` regularity on `ℂᵈ \ ℝᵈ` -/

private lemma iteratedFDeriv_eq_zero_of_support_subset {ω : ℝᵈ → ℝ} {R : ℝ}
    (hsupp : ∀ x : ℝᵈ, R ≤ ‖x‖ → ω x = 0) {x : ℝᵈ} (hx : R + 1 ≤ ‖x‖) (k : ℕ) :
    iteratedFDeriv ℝ k ω x = 0 := by
  have hev : ω =ᶠ[𝓝 x] (fun _ : ℝᵈ ↦ (0 : ℝ)) := by
    refine Filter.eventually_of_mem
      (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1))) fun w hw ↦ ?_
    have hwn : R ≤ ‖w‖ := by
      have hdist : ‖w - x‖ < 1 := mem_ball_iff_norm.mp hw
      have htri : ‖x‖ ≤ ‖w‖ + ‖w - x‖ := by
        have := norm_add_le w (x - w)
        rw [add_sub_cancel, norm_sub_rev] at this
        exact this
      linarith
    exact hsupp w hwn
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
  cases k with
  | zero => ext; simp
  | succ m =>
    exact congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := ℝᵈ) (Nat.succ_ne_zero m) 0) x

private lemma fderiv_eq_zero_of_support_subset {ω : ℝᵈ → ℝ} {R : ℝ}
    (hsupp : ∀ x : ℝᵈ, R ≤ ‖x‖ → ω x = 0) {x : ℝᵈ} (hx : R + 1 ≤ ‖x‖) :
    fderiv ℝ ω x = 0 := by
  have hev : ω =ᶠ[𝓝 x] (fun _ : ℝᵈ ↦ (0 : ℝ)) := by
    refine Filter.eventually_of_mem
      (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1))) fun w hw ↦ ?_
    have hwn : R ≤ ‖w‖ := by
      have hdist : ‖w - x‖ < 1 := mem_ball_iff_norm.mp hw
      have htri : ‖x‖ ≤ ‖w‖ + ‖w - x‖ := by
        have := norm_add_le w (x - w)
        rw [add_sub_cancel, norm_sub_rev] at this
        exact this
      linarith
    exact hsupp w hwn
  simpa using hev.fderiv_eq

private lemma integral_eq_intervalIntegral_of_vanish {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hvan : ∀ t : ℝ, T ≤ |t| → f t = 0) :
    (∫ t : ℝ, f t) = ∫ t in (-T)..T, f t := by
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  symm
  refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
  apply hvan t
  rcases ht with hle | hgt
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

lemma exists_local_truncation {ω : ℝᵈ → ℝ} (hω_cs : HasCompactSupport ω)
    {z₀ : ℂᵈ} (hz₀ : imVec z₀ ≠ 0) :
    ∃ (δ T : ℝ), 0 < δ ∧ 0 < T ∧
      (∀ z ∈ ball z₀ δ,
        poissonExt ω z =
          Real.pi⁻¹ * ∫ t in (-T)..T, ω (reVec z + t • imVec z) / (1 + t ^ 2)) ∧
      (∀ t : ℝ, T ≤ |t| → iteratedFDeriv ℝ 2 ω (reVec z₀ + t • imVec z₀) = 0) := by
  obtain ⟨R, hR, hsupp⟩ := exists_radius_support_subset hω_cs
  let r₀ : ℝ := ‖imVec z₀‖
  have hr₀ : 0 < r₀ := norm_pos_iff.mpr hz₀
  let δ : ℝ := min (r₀ / 2) 1
  have hδ : 0 < δ := lt_min (half_pos hr₀) zero_lt_one
  let T : ℝ := (R + ‖reVec z₀‖ + 2) / (r₀ / 2) + 1
  have hT : 0 < T := by positivity
  have hbound_ball : ∀ z ∈ ball z₀ δ, ∀ t : ℝ, T ≤ |t| →
      R + 1 ≤ ‖reVec z + t • imVec z‖ := by
    intro z hz t ht
    have hdist : ‖z - z₀‖ < δ := mem_ball_iff_norm.mp hz
    have hre_diff : ‖reVec z - reVec z₀‖ ≤ ‖z - z₀‖ := by
      have h1 := reVecCLM.le_opNorm (z - z₀)
      have h2 : ‖(reVecCLM (d := d))‖ ≤ 1 :=
        LinearMap.mkContinuous_norm_le _ zero_le_one _
      have h3 : reVec z - reVec z₀ = reVecCLM (z - z₀) := by rw [map_sub]; rfl
      rw [h3]
      exact h1.trans (by nlinarith [norm_nonneg (z - z₀)])
    have him_diff : ‖imVec z - imVec z₀‖ ≤ ‖z - z₀‖ := by
      have h1 := imVecCLM.le_opNorm (z - z₀)
      have h2 : ‖(imVecCLM (d := d))‖ ≤ 1 :=
        LinearMap.mkContinuous_norm_le _ zero_le_one _
      have h3 : imVec z - imVec z₀ = imVecCLM (z - z₀) := by rw [map_sub]; rfl
      rw [h3]
      exact h1.trans (by nlinarith [norm_nonneg (z - z₀)])
    have hre_le : ‖reVec z‖ ≤ ‖reVec z₀‖ + 1 := by
      have htri : ‖reVec z‖ ≤ ‖reVec z - reVec z₀‖ + ‖reVec z₀‖ := by
        have := norm_add_le (reVec z - reVec z₀) (reVec z₀)
        rwa [sub_add_cancel] at this
      have hle1 : ‖z - z₀‖ < 1 := lt_of_lt_of_le hdist (min_le_right _ _)
      linarith
    have him_ge : r₀ / 2 ≤ ‖imVec z‖ := by
      have htri : ‖imVec z₀‖ ≤ ‖imVec z - imVec z₀‖ + ‖imVec z‖ := by
        have := norm_add_le (imVec z₀ - imVec z) (imVec z)
        rw [sub_add_cancel, norm_sub_rev] at this
        exact this
      have hle2 : ‖z - z₀‖ < r₀ / 2 := lt_of_lt_of_le hdist (min_le_left _ _)
      dsimp only [r₀] at hle2 ⊢
      linarith
    have hrev_tri : ‖t • imVec z‖ - ‖reVec z‖ ≤ ‖reVec z + t • imVec z‖ := by
      have h1 := norm_add_le (reVec z + t • imVec z) (-reVec z)
      rw [add_neg_cancel_comm, norm_neg] at h1
      linarith
    rw [norm_smul, Real.norm_eq_abs] at hrev_tri
    have hmul : T * (r₀ / 2) ≤ |t| * ‖imVec z‖ :=
      mul_le_mul ht him_ge (half_pos hr₀).le (abs_nonneg t)
    have hT_mul : R + ‖reVec z₀‖ + 2 ≤ T * (r₀ / 2) := by
      dsimp only [T]
      have hne : r₀ / 2 ≠ 0 := (half_pos hr₀).ne'
      have h1 : ((R + ‖reVec z₀‖ + 2) / (r₀ / 2) + 1) * (r₀ / 2) =
          R + ‖reVec z₀‖ + 2 + r₀ / 2 := by field_simp [hne]
      rw [h1]
      linarith [half_pos hr₀]
    linarith
  refine ⟨δ, T, hδ, hT, fun z hz ↦ ?_, fun t ht ↦ ?_⟩
  · rw [poissonExt]
    congr 1
    refine integral_eq_intervalIntegral_of_vanish hT fun t ht ↦ ?_
    have h1 := hbound_ball z hz t ht
    rw [hsupp _ (by linarith), zero_div]
  · exact iteratedFDeriv_eq_zero_of_support_subset hsupp (hbound_ball z₀ (mem_ball_self hδ) t ht) 2

/-- `poissonExt ω` is `C²` on `ℂᵈ \ ℝᵈ` whenever `ω` is `C²` with compact support. -/
theorem contDiffOn_poissonExt_compl_real {ω : ℝᵈ → ℝ}
    (hω_c2 : ContDiff ℝ 2 ω) (hω_cs : HasCompactSupport ω) :
    ContDiffOn ℝ 2 (poissonExt ω) {z : ℂᵈ | imVec z ≠ 0} := by
  intro z₀ hz₀
  obtain ⟨δ, T, hδ, _, htrunc, _⟩ := exists_local_truncation hω_cs hz₀
  let F : ℂᵈ × ℝ → ℝ := fun p ↦ ω (reVecCLM p.1 + p.2 • imVecCLM p.1) / (1 + p.2 ^ 2)
  have hF_c2 : ContDiff ℝ 2 F := by
    have harg : ContDiff ℝ 2 (fun p : ℂᵈ × ℝ ↦ reVecCLM p.1 + p.2 • imVecCLM p.1) :=
      (reVecCLM.contDiff.comp contDiff_fst).add
        (contDiff_snd.smul (imVecCLM.contDiff.comp contDiff_fst))
    have hnum : ContDiff ℝ 2 (fun p : ℂᵈ × ℝ ↦ ω (reVecCLM p.1 + p.2 • imVecCLM p.1)) :=
      hω_c2.comp harg
    have hden : ContDiff ℝ 2 (fun p : ℂᵈ × ℝ ↦ (1 : ℝ) + p.2 ^ 2) :=
      contDiff_const.add (contDiff_snd.pow 2)
    exact hnum.div hden fun p ↦ by positivity
  have hint_c2 : ContDiff ℝ 2 (fun z : ℂᵈ ↦ Real.pi⁻¹ * ∫ t in (-T)..T, F (z, t)) :=
    contDiff_const.mul (hF_c2.parametric_intervalIntegral (n := 2))
  have hAt : ContDiffAt ℝ 2 (poissonExt ω) z₀ := by
    refine hint_c2.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with z hz
    exact htrunc z hz
  exact hAt.contDiffWithinAt

/-! ### 3. Parametric interval-integral second derivative and slice Laplacian of `poissonExt` -/

lemma hasDerivAt_intervalIntegral_of_contDiffOn_open {f : ℝ → ℝ → ℝ} {a b s₀ : ℝ}
    {V : Set ℝ} (hV : IsOpen V) (hIcc : uIcc a b ⊆ V)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Set.univ ×ˢ V)) :
    HasDerivAt (fun s : ℝ ↦ ∫ t in a..b, f s t)
      (∫ t in a..b, deriv (fun s : ℝ ↦ f s t) s₀) s₀ := by
  have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ V) := isOpen_univ.prod hV
  have hf_on : ContDiffOn ℝ 1 (Function.uncurry f) (Set.univ ×ˢ uIcc a b) :=
    hf.mono (Set.prod_mono Subset.rfl hIcc)
  have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (x₀ := s₀)
    univ_mem hf_on
  have hd : HasDerivAt (fun s : ℝ ↦ ∫ t in a..b, f s t)
      ((∫ t in a..b, fderiv ℝ (fun s : ℝ ↦ f s t) s₀) 1) s₀ := hfd.hasDerivAt
  have hcont : ContinuousOn (fun t : ℝ ↦ fderiv ℝ (fun s : ℝ ↦ f s t) s₀) (uIcc a b) := by
    have hgrad : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p) (Set.univ ×ˢ V) :=
      hf.continuousOn_fderiv_of_isOpen hopen le_rfl
    have hEq : Set.EqOn (fun t : ℝ ↦ fderiv ℝ (fun s : ℝ ↦ f s t) s₀)
        (fun t : ℝ ↦ (fderiv ℝ (Function.uncurry f) (s₀, t)).comp
          (ContinuousLinearMap.inl ℝ ℝ ℝ)) (uIcc a b) := by
      intro t ht
      have h1 : HasFDerivAt (fun s : ℝ ↦ (s, t)) (ContinuousLinearMap.inl ℝ ℝ ℝ) s₀ :=
        (hasFDerivAt_id s₀).prodMk (hasFDerivAt_const t s₀)
      have h2 : DifferentiableAt ℝ (Function.uncurry f) (s₀, t) :=
        (hf.differentiableOn one_ne_zero).differentiableAt
          (hopen.mem_nhds ⟨mem_univ s₀, hIcc ht⟩)
      exact (h2.hasFDerivAt.comp s₀ h1).fderiv
    have hcompCLM : Continuous (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦
        L.comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) :=
      ((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ ℝ ℝ)).continuous
    have hcont2 : ContinuousOn (fun t : ℝ ↦ (fderiv ℝ (Function.uncurry f) (s₀, t)).comp
        (ContinuousLinearMap.inl ℝ ℝ ℝ)) (uIcc a b) :=
      hcompCLM.comp_continuousOn (hgrad.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht ↦ ⟨mem_univ s₀, hIcc ht⟩)
    exact hcont2.congr hEq
  have hev := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm
    (a := a) (b := b) (μ := volume) (f := fun t ↦ fderiv ℝ (fun s : ℝ ↦ f s t) s₀)
    (hcont.intervalIntegrable)
  have hclm : (∫ t in a..b, fderiv ℝ (fun s : ℝ ↦ f s t) s₀) 1 =
      ∫ t in a..b, deriv (fun s : ℝ ↦ f s t) s₀ := by
    change (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (∫ t in a..b, fderiv ℝ (fun s ↦ f s t) s₀) = _
    rw [← hev]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [fderiv_eq_smul_deriv]
  rwa [hclm] at hd

private lemma deriv_deriv_intervalIntegral_comp {ω : ℝᵈ → ℝ}
    (hω_c2 : ContDiff ℝ 2 ω) (x y p q : ℝᵈ) (T : ℝ) :
    deriv (deriv (fun s : ℝ ↦
      ∫ t in (-T)..T, ω ((x + t • y) + s • (p + t • q)) / (1 + t ^ 2))) 0 =
      ∫ t in (-T)..T,
        iteratedFDeriv ℝ 2 ω (x + t • y) ![p + t • q, p + t • q] / (1 + t ^ 2) := by
  let f : ℝ → ℝ → ℝ := fun s t ↦ ω ((x + t • y) + s • (p + t • q)) / (1 + t ^ 2)
  let f' : ℝ → ℝ → ℝ := fun s t ↦
    fderiv ℝ ω ((x + t • y) + s • (p + t • q)) (p + t • q) / (1 + t ^ 2)
  have harg_c2 : ContDiff ℝ 2 (fun u : ℝ × ℝ ↦ (x + u.2 • y) + u.1 • (p + u.2 • q)) :=
    (contDiff_const.add (contDiff_snd.smul contDiff_const)).add
      (contDiff_fst.smul (contDiff_const.add (contDiff_snd.smul contDiff_const)))
  have hf_c1 : ContDiff ℝ 1 (Function.uncurry f) :=
    ((hω_c2.comp harg_c2).of_le (by norm_num)).div
      (contDiff_const.add (contDiff_snd.pow 2)) fun u ↦ (by positivity : (0 : ℝ) < 1 + u.2 ^ 2).ne'
  have hderiv_f : ∀ s t : ℝ, deriv (fun r : ℝ ↦ f r t) s = f' s t := by
    intro s t
    have hline : HasDerivAt (fun r : ℝ ↦ (x + t • y) + r • (p + t • q)) (p + t • q) s := by
      simpa using ((hasDerivAt_id s).smul_const (p + t • q)).const_add (x + t • y)
    have hω_diff : DifferentiableAt ℝ ω ((x + t • y) + s • (p + t • q)) :=
      (hω_c2.differentiable (by norm_num)).differentiableAt
    exact ((hω_diff.hasFDerivAt.comp_hasDerivAt s hline).div_const (1 + t ^ 2)).deriv
  have hfirst : deriv (fun s : ℝ ↦ ∫ t in (-T)..T, f s t) =
      fun s : ℝ ↦ ∫ t in (-T)..T, f' s t := by
    ext s
    rw [(hasDerivAt_intervalIntegral_of_contDiffOn_open isOpen_univ (subset_univ _)
      hf_c1.contDiffOn).deriv]
    exact intervalIntegral.integral_congr fun t _ ↦ hderiv_f s t
  change deriv (deriv (fun s : ℝ ↦ ∫ t in (-T)..T, f s t)) 0 = _
  rw [hfirst]
  have hf'_c1 : ContDiff ℝ 1 (Function.uncurry f') := by
    have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ ω) :=
      hω_c2.fderiv_right (m := 1) (by norm_num)
    have hcomp_c1 : ContDiff ℝ 1
        (fun u : ℝ × ℝ ↦ fderiv ℝ ω ((x + u.2 • y) + u.1 • (p + u.2 • q))) :=
      hfd_c1.comp (harg_c2.of_le (by norm_num))
    have hvec_c1 : ContDiff ℝ 1 (fun u : ℝ × ℝ ↦ p + u.2 • q) :=
      contDiff_const.add (contDiff_snd.smul contDiff_const)
    have happ_c1 : ContDiff ℝ 1 (fun u : ℝ × ℝ ↦
        (fderiv ℝ ω ((x + u.2 • y) + u.1 • (p + u.2 • q))) (p + u.2 • q)) :=
      hcomp_c1.clm_apply hvec_c1
    exact happ_c1.div (contDiff_const.add (contDiff_snd.pow 2)) fun u ↦
      (by positivity : (0 : ℝ) < 1 + u.2 ^ 2).ne'
  rw [(hasDerivAt_intervalIntegral_of_contDiffOn_open isOpen_univ (subset_univ _)
    hf'_c1.contDiffOn).deriv]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hline : HasDerivAt (fun r : ℝ ↦ (x + t • y) + r • (p + t • q)) (p + t • q) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (p + t • q)).const_add (x + t • y)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ ω) ((x + t • y) + (0 : ℝ) • (p + t • q)) :=
    ((hω_c2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).differentiableAt
  have hcomp : HasDerivAt (fun r : ℝ ↦ fderiv ℝ ω ((x + t • y) + r • (p + t • q)))
      (fderiv ℝ (fderiv ℝ ω) (x + t • y) (p + t • q)) 0 := by
    simpa [Function.comp_def] using hfd_diff.hasFDerivAt.comp_hasDerivAt 0 hline
  have happ : HasDerivAt (fun r : ℝ ↦ fderiv ℝ ω ((x + t • y) + r • (p + t • q)) (p + t • q))
      (fderiv ℝ (fderiv ℝ ω) (x + t • y) (p + t • q) (p + t • q)) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ (p + t • q)).hasFDerivAt.comp_hasDerivAt 0 hcomp
  rw [(happ.div_const (1 + t ^ 2)).deriv, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Orthogonal component of `w` perpendicular to a unit vector `ŷ`. -/
noncomputable def orthComp (ŷ w : ℝᵈ) : ℝᵈ :=
  w - inner ℝ w ŷ • ŷ

lemma inner_orthComp_eq_zero {ŷ : ℝᵈ} (hŷ : ‖ŷ‖ = 1) (w : ℝᵈ) :
    inner ℝ (orthComp ŷ w) ŷ = 0 := by
  rw [orthComp, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hŷ]
  simp

lemma norm_orthComp_sq {ŷ : ℝᵈ} (hŷ : ‖ŷ‖ = 1) (w : ℝᵈ) :
    ‖orthComp ŷ w‖ ^ 2 = ‖w‖ ^ 2 - (inner ℝ w ŷ) ^ 2 := by
  rw [orthComp, @norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hŷ, mul_one, sq_abs,
    inner_smul_right]
  ring

/-- Along any line `s ↦ x + s • ŷ`, the integral of a mixed second derivative `D²ω(x + s ŷ)(ŷ, u)`
vanishes by FTC when `ω` has compact support. -/
lemma integral_secondDeriv_along_line_eq_zero {ω : ℝᵈ → ℝ}
    (hω_c2 : ContDiff ℝ 2 ω) (hω_cs : HasCompactSupport ω)
    (x : ℝᵈ) {ŷ : ℝᵈ} (hŷ : ‖ŷ‖ = 1) (u : ℝᵈ) :
    ∫ s : ℝ, iteratedFDeriv ℝ 2 ω (x + s • ŷ) ![ŷ, u] = 0 := by
  obtain ⟨R, hR, hsupp⟩ := exists_radius_support_subset hω_cs
  let S : ℝ := R + ‖x‖ + 2
  have hS : 0 < S := by positivity
  have hnorm_ge : ∀ s : ℝ, S - 1 ≤ |s| → R + 1 ≤ ‖x + s • ŷ‖ := by
    intro s hs
    have htri : ‖s • ŷ‖ - ‖x‖ ≤ ‖x + s • ŷ‖ := by
      have h1 := norm_add_le (x + s • ŷ) (-x)
      rw [add_neg_cancel_comm, norm_neg] at h1
      linarith
    rw [norm_smul, Real.norm_eq_abs, hŷ, mul_one] at htri
    dsimp only [S] at hs; linarith
  have heq_int : (∫ s : ℝ, iteratedFDeriv ℝ 2 ω (x + s • ŷ) ![ŷ, u]) =
      ∫ s in (-S)..S, iteratedFDeriv ℝ 2 ω (x + s • ŷ) ![ŷ, u] :=
    integral_eq_intervalIntegral_of_vanish hS fun s hs ↦ by
      rw [iteratedFDeriv_eq_zero_of_support_subset hsupp (hnorm_ge s (by linarith)) 2]
      simp
  rw [heq_int]
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ fderiv ℝ ω (x + r • ŷ) u)
      (iteratedFDeriv ℝ 2 ω (x + s • ŷ) ![ŷ, u]) s := by
    intro s
    have hline : HasDerivAt (fun r : ℝ ↦ x + r • ŷ) ŷ s := by
      simpa using ((hasDerivAt_id s).smul_const ŷ).const_add x
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ ω) (x + s • ŷ) :=
      ((hω_c2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).differentiableAt
    have hcomp : HasDerivAt (fun r : ℝ ↦ fderiv ℝ ω (x + r • ŷ))
        (fderiv ℝ (fderiv ℝ ω) (x + s • ŷ) ŷ) s := by
      simpa [Function.comp_def] using hfd_diff.hasFDerivAt.comp_hasDerivAt s hline
    have happ := (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp_hasDerivAt s hcomp
    simpa [Function.comp_def, iteratedFDeriv_two_apply] using happ
  have hcont : Continuous (fun s : ℝ ↦ iteratedFDeriv ℝ 2 ω (x + s • ŷ) ![ŷ, u]) := by
    let L : ℝ →L[ℝ] ℝᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) ŷ
    have h2 : Continuous (iteratedFDeriv ℝ 2 ω) := hω_c2.continuous_iteratedFDeriv le_rfl
    have h1 : Continuous (fun s : ℝ ↦ iteratedFDeriv ℝ 2 ω (x + L s)) :=
      h2.comp (continuous_const.add L.continuous)
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝᵈ) ℝ ![ŷ, u]).continuous.comp h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
    (hcont.intervalIntegrable _ _)]
  rw [fderiv_eq_zero_of_support_subset hsupp (hnorm_ge S (by rw [abs_of_pos hS]; linarith)),
    fderiv_eq_zero_of_support_subset hsupp
      (hnorm_ge (-S) (by rw [abs_neg, abs_of_pos hS]; linarith))]
  simp

/-- Dropping longitudinal components along `ŷ` inside `∫ D²ω(x + s ŷ)(w, w) ds`. -/
lemma integral_secondDeriv_eq_orthComp {ω : ℝᵈ → ℝ}
    (hω_c2 : ContDiff ℝ 2 ω) (hω_cs : HasCompactSupport ω)
    (x : ℝᵈ) {ŷ : ℝᵈ} (hŷ : ‖ŷ‖ = 1) (w : ℝᵈ) :
    (∫ s : ℝ, iteratedFDeriv ℝ 2 ω (x + s • ŷ) ![w, w]) =
      ∫ s : ℝ, iteratedFDeriv ℝ 2 ω (x + s • ŷ) ![orthComp ŷ w, orthComp ŷ w] := by
  let c : ℝ := inner ℝ w ŷ
  let w_perp : ℝᵈ := orthComp ŷ w
  have hw_eq : w = c • ŷ + w_perp := by simp [c, w_perp, orthComp]
  have hpoint : ∀ s : ℝ,
      iteratedFDeriv ℝ 2 ω (x + s • ŷ) ![w, w] =
        (c ^ 2) * iteratedFDeriv ℝ 2 ω (x + s • ŷ) ![ŷ, ŷ] +
          (2 * c) * iteratedFDeriv ℝ 2 ω (x + s • ŷ) ![ŷ, w_perp] +
          iteratedFDeriv ℝ 2 ω (x + s • ŷ) ![w_perp, w_perp] := by
    intro s
    have hsymm : (fderiv ℝ (fderiv ℝ ω) (x + s • ŷ)) w_perp ŷ =
        (fderiv ℝ (fderiv ℝ ω) (x + s • ŷ)) ŷ w_perp :=
      (hω_c2.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq w_perp ŷ
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    conv_lhs => rw [hw_eq]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsymm]
    ring
  have hint_fn : ∀ u₁ u₂ : ℝᵈ,
      Integrable (fun s : ℝ ↦ iteratedFDeriv ℝ 2 ω (x + s • ŷ) ![u₁, u₂]) := by
    intro u₁ u₂
    obtain ⟨R, hR, hsupp⟩ := exists_radius_support_subset hω_cs
    let L : ℝ →L[ℝ] ℝᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) ŷ
    have hcont : Continuous (fun s : ℝ ↦ iteratedFDeriv ℝ 2 ω (x + s • ŷ) ![u₁, u₂]) := by
      have h2 : Continuous (iteratedFDeriv ℝ 2 ω) := hω_c2.continuous_iteratedFDeriv le_rfl
      have h1 : Continuous (fun s : ℝ ↦ iteratedFDeriv ℝ 2 ω (x + L s)) :=
        h2.comp (continuous_const.add L.continuous)
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝᵈ) ℝ ![u₁, u₂]).continuous.comp h1
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(R + ‖x‖ + 2))
      (b := R + ‖x‖ + 2)) fun s hs ↦ ?_
    by_contra hnot
    have habs : R + ‖x‖ + 2 < |s| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with hlt | hgt
      · rw [abs_of_neg (by linarith [norm_nonneg x])]; linarith
      · rw [abs_of_pos (by linarith [norm_nonneg x])]; linarith
    have hnorm : R + 1 ≤ ‖x + s • ŷ‖ := by
      have htri : ‖s • ŷ‖ - ‖x‖ ≤ ‖x + s • ŷ‖ := by
        have h1 := norm_add_le (x + s • ŷ) (-x)
        rw [add_neg_cancel_comm, norm_neg] at h1
        linarith
      rw [norm_smul, Real.norm_eq_abs, hŷ, mul_one] at htri
      linarith
    have hzero : iteratedFDeriv ℝ 2 ω (x + s • ŷ) ![u₁, u₂] = 0 := by
      rw [iteratedFDeriv_eq_zero_of_support_subset hsupp hnorm 2]; simp
    exact hs hzero
  have hint1 : Integrable (fun s : ℝ ↦ c ^ 2 * iteratedFDeriv ℝ 2 ω (x + s • ŷ) ![ŷ, ŷ]) :=
    (hint_fn ŷ ŷ).const_mul (c ^ 2)
  have hint2 : Integrable (fun s : ℝ ↦ 2 * c * iteratedFDeriv ℝ 2 ω (x + s • ŷ) ![ŷ, w_perp]) :=
    (hint_fn ŷ w_perp).const_mul (2 * c)
  have hint12 : Integrable (fun s : ℝ ↦
      c ^ 2 * iteratedFDeriv ℝ 2 ω (x + s • ŷ) ![ŷ, ŷ] +
        2 * c * iteratedFDeriv ℝ 2 ω (x + s • ŷ) ![ŷ, w_perp]) := hint1.add hint2
  simp_rw [hpoint]
  rw [integral_add hint12 (hint_fn w_perp w_perp), integral_add hint1 hint2,
    integral_const_mul, integral_const_mul,
    integral_secondDeriv_along_line_eq_zero hω_c2 hω_cs x hŷ ŷ,
    integral_secondDeriv_along_line_eq_zero hω_c2 hω_cs x hŷ w_perp]
  simp [w_perp]

/-- **Exact slice Laplacian of `poissonExt ω`** on `ℂᵈ \ ℝᵈ`. -/
theorem slice_laplacian_poissonExt {ω : ℝᵈ → ℝ}
    (hω_c2 : ContDiff ℝ 2 ω) (hω_cs : HasCompactSupport ω)
    {z : ℂᵈ} (hz : imVec z ≠ 0) (v : ℂᵈ) :
    iteratedFDeriv ℝ 2 (poissonExt ω) z ![v, v] +
        iteratedFDeriv ℝ 2 (poissonExt ω) z ![Complex.I • v, Complex.I • v] =
      (Real.pi * ‖imVec z‖)⁻¹ *
        ((∫ s : ℝ, iteratedFDeriv ℝ 2 ω (reVec z + s • (‖imVec z‖⁻¹ • imVec z))
            ![orthComp (‖imVec z‖⁻¹ • imVec z) (reVec v),
              orthComp (‖imVec z‖⁻¹ • imVec z) (reVec v)]) +
         (∫ s : ℝ, iteratedFDeriv ℝ 2 ω (reVec z + s • (‖imVec z‖⁻¹ • imVec z))
            ![orthComp (‖imVec z‖⁻¹ • imVec z) (imVec v),
              orthComp (‖imVec z‖⁻¹ • imVec z) (imVec v)])) := by
  let x : ℝᵈ := reVec z
  let y : ℝᵈ := imVec z
  let r : ℝ := ‖y‖
  have hr : 0 < r := norm_pos_iff.mpr hz
  let ŷ : ℝᵈ := r⁻¹ • y
  have hŷ : ‖ŷ‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_cancel₀ hr.ne']
  have hy_eq : y = r • ŷ := (smul_inv_smul₀ hr.ne' y).symm
  let a : ℝᵈ := reVec v
  let b : ℝᵈ := imVec v
  have hre_iv : reVec (Complex.I • v) = -b := by ext i; simp [b]
  have him_iv : imVec (Complex.I • v) = a := by ext i; simp [a]
  obtain ⟨δ, T, hδ, hT, htrunc, hvan_D2⟩ := exists_local_truncation hω_cs hz
  have hpe_c2 : ContDiffAt ℝ 2 (poissonExt ω) z :=
    (contDiffOn_poissonExt_compl_real hω_c2 hω_cs).contDiffAt
      (isOpen_compl_realSubspace.mem_nhds hz)
  rw [← deriv_deriv_line_eq_iteratedFDeriv hpe_c2,
    ← deriv_deriv_line_eq_iteratedFDeriv hpe_c2]
  have hline_eq : ∀ w : ℂᵈ,
      deriv (deriv (fun s : ℝ ↦ poissonExt ω (z + s • w))) 0 =
        Real.pi⁻¹ * ∫ t in (-T)..T,
          iteratedFDeriv ℝ 2 ω (x + t • y) ![reVec w + t • imVec w, reVec w + t • imVec w] /
            (1 + t ^ 2) := by
    intro w
    let L_w : ℝ →L[ℝ] ℂᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) w
    have hev : (fun s : ℝ ↦ poissonExt ω (z + s • w)) =ᶠ[𝓝 (0 : ℝ)]
        fun s : ℝ ↦ Real.pi⁻¹ * ∫ t in (-T)..T,
          ω ((x + t • y) + s • (reVec w + t • imVec w)) / (1 + t ^ 2) := by
      have hcont : Continuous (fun s : ℝ ↦ z + L_w s) := continuous_const.add L_w.continuous
      have hnhds : ball z δ ∈ 𝓝 (z + L_w (0 : ℝ)) := by
        simpa [L_w] using isOpen_ball.mem_nhds (mem_ball_self hδ)
      filter_upwards [(hcont.continuousAt (x := (0 : ℝ))).tendsto.eventually hnhds] with s hs
      have hs' : z + s • w ∈ ball z δ := hs
      rw [htrunc _ hs']
      congr 1
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have harg : reVec (z + s • w) + t • imVec (z + s • w) =
          (x + t • y) + s • (reVec w + t • imVec w) := by
        rw [reVec_add, reVec_smul, imVec_add, imVec_smul]
        dsimp only [x, y]; module
      rw [harg]
    have hderiv2 : deriv (deriv (fun s : ℝ ↦ poissonExt ω (z + s • w))) 0 =
        deriv (deriv (fun s : ℝ ↦ Real.pi⁻¹ * ∫ t in (-T)..T,
          ω ((x + t • y) + s • (reVec w + t • imVec w)) / (1 + t ^ 2))) 0 :=
      (hev.deriv.deriv).eq_of_nhds
    rw [hderiv2]
    have hpull1 : deriv (fun s : ℝ ↦ Real.pi⁻¹ * ∫ t in (-T)..T,
        ω ((x + t • y) + s • (reVec w + t • imVec w)) / (1 + t ^ 2)) =
        fun s : ℝ ↦ Real.pi⁻¹ * deriv (fun s' : ℝ ↦ ∫ t in (-T)..T,
          ω ((x + t • y) + s' • (reVec w + t • imVec w)) / (1 + t ^ 2)) s := by
      ext s
      exact deriv_const_mul_field Real.pi⁻¹
    rw [hpull1, deriv_const_mul_field Real.pi⁻¹,
      deriv_deriv_intervalIntegral_comp hω_c2 x y (reVec w) (imVec w) T]
  rw [hline_eq v, hline_eq (Complex.I • v), hre_iv, him_iv, ← mul_add]
  have hint_c : ∀ p q : ℝᵈ, IntervalIntegrable
      (fun t : ℝ ↦ iteratedFDeriv ℝ 2 ω (x + t • y) ![p + t • q, p + t • q] / (1 + t ^ 2))
      volume (-T) T := by
    intro p q
    let L_y : ℝ →L[ℝ] ℝᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) y
    let L_q : ℝ →L[ℝ] ℝᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) q
    have harg : Continuous (fun t : ℝ ↦ x + L_y t) := continuous_const.add L_y.continuous
    have hv1 : Continuous (fun t : ℝ ↦ p + L_q t) := continuous_const.add L_q.continuous
    have hnum : Continuous (fun t : ℝ ↦
        iteratedFDeriv ℝ 2 ω (x + t • y) ![p + t • q, p + t • q]) := by
      have hfd2 : Continuous (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ ω) (x + L_y t)) :=
        ((hω_c2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).comp harg
      have h1 : Continuous (fun t : ℝ ↦ (fderiv ℝ (fderiv ℝ ω) (x + L_y t)) (p + L_q t)) :=
        hfd2.clm_apply hv1
      have h2' : Continuous (fun t : ℝ ↦
          ((fderiv ℝ (fderiv ℝ ω) (x + L_y t)) (p + L_q t)) (p + L_q t)) :=
        h1.clm_apply hv1
      simpa [iteratedFDeriv_two_apply, L_y, L_q] using h2'
    exact (hnum.div (continuous_const.add (continuous_pow 2)) fun t ↦
      (by positivity : (0 : ℝ) < 1 + t ^ 2).ne').intervalIntegrable _ _
  rw [← intervalIntegral.integral_add (hint_c a b) (hint_c (-b) a)]
  have hcancel : ∀ t : ℝ,
      iteratedFDeriv ℝ 2 ω (x + t • y) ![a + t • b, a + t • b] / (1 + t ^ 2) +
        iteratedFDeriv ℝ 2 ω (x + t • y) ![-b + t • a, -b + t • a] / (1 + t ^ 2) =
      iteratedFDeriv ℝ 2 ω (x + t • y) ![a, a] + iteratedFDeriv ℝ 2 ω (x + t • y) ![b, b] := by
    intro t
    have hsymm : (fderiv ℝ (fderiv ℝ ω) (x + t • y)) b a =
        (fderiv ℝ (fderiv ℝ ω) (x + t • y)) a b :=
      (hω_c2.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq b a
    have hden_ne : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
    rw [← add_div, div_eq_iff hden_ne]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_add, map_neg, map_smul, add_apply, neg_apply, smul_apply,
      smul_eq_mul, hsymm]
    ring
  have hcongr : (∫ t in (-T)..T,
      (iteratedFDeriv ℝ 2 ω (x + t • y) ![a + t • b, a + t • b] / (1 + t ^ 2) +
       iteratedFDeriv ℝ 2 ω (x + t • y) ![-b + t • a, -b + t • a] / (1 + t ^ 2))) =
      ∫ t in (-T)..T,
        (iteratedFDeriv ℝ 2 ω (x + t • y) ![a, a] + iteratedFDeriv ℝ 2 ω (x + t • y) ![b, b]) :=
    intervalIntegral.integral_congr fun t _ ↦ hcancel t
  rw [hcongr]
  have hint_w : ∀ w : ℝᵈ, IntervalIntegrable
      (fun t : ℝ ↦ iteratedFDeriv ℝ 2 ω (x + t • y) ![w, w]) volume (-T) T := by
    intro w
    let L_y : ℝ →L[ℝ] ℝᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) y
    have h2 : Continuous (iteratedFDeriv ℝ 2 ω) := hω_c2.continuous_iteratedFDeriv le_rfl
    have h1 : Continuous (fun t : ℝ ↦ iteratedFDeriv ℝ 2 ω (x + L_y t)) :=
      h2.comp (continuous_const.add L_y.continuous)
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝᵈ) ℝ ![w, w]).continuous.comp
      h1).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hint_w a) (hint_w b)]
  have hfull : ∀ w : ℝᵈ,
      (∫ t in (-T)..T, iteratedFDeriv ℝ 2 ω (x + t • y) ![w, w]) =
        r⁻¹ * ∫ s : ℝ, iteratedFDeriv ℝ 2 ω (x + s • ŷ) ![orthComp ŷ w, orthComp ŷ w] := by
    intro w
    rw [← integral_eq_intervalIntegral_of_vanish hT fun t ht ↦ by
      rw [hvan_D2 t ht]; simp]
    have hsub : (fun t : ℝ ↦ iteratedFDeriv ℝ 2 ω (x + t • y) ![w, w]) =
        fun t : ℝ ↦ iteratedFDeriv ℝ 2 ω (x + (r * t) • ŷ) ![w, w] := by
      ext t
      have hty : t • y = (r * t) • ŷ := by rw [hy_eq, smul_smul, mul_comm]
      rw [hty]
    rw [hsub, Measure.integral_comp_mul_left
      (fun s : ℝ ↦ iteratedFDeriv ℝ 2 ω (x + s • ŷ) ![w, w]) r,
      abs_inv, abs_of_pos hr, smul_eq_mul, integral_secondDeriv_eq_orthComp hω_c2 hω_cs x hŷ w]
  rw [hfull a, hfull b, ← mul_add, ← mul_assoc, ← mul_inv]

/-! ### 4. Slice Laplacian of `‖Im z‖` and Cohen Proposition 3.1 (`d ≥ 2`) -/

/-- `z ↦ ‖imVec z‖` is `C²` on `ℂᵈ \ ℝᵈ`. -/
theorem contDiffOn_norm_imVec_compl_real :
    ContDiffOn ℝ 2 (fun z : ℂᵈ ↦ ‖imVec z‖) {z : ℂᵈ | imVec z ≠ 0} := by
  intro z₀ hz₀
  have hsq : ContDiff ℝ 2 (fun z : ℂᵈ ↦ ∑ i : Fin d, (imVecCLM z i) ^ 2) := by
    refine ContDiff.sum fun i _ ↦ ?_
    let coord : ℂᵈ →L[ℝ] ℝ := (EuclideanSpace.proj i).comp imVecCLM
    exact coord.contDiff.pow 2
  have hpos : 0 < ∑ i : Fin d, (imVecCLM z₀ i) ^ 2 := by
    have h1 : ∑ i : Fin d, (imVecCLM z₀ i) ^ 2 = ‖imVec z₀‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]
    rw [h1]
    exact pow_pos (norm_pos_iff.mpr hz₀) 2
  have hAt : ContDiffAt ℝ 2 (fun z : ℂᵈ ↦ Real.sqrt (∑ i : Fin d, (imVecCLM z i) ^ 2)) z₀ :=
    (Real.contDiffAt_sqrt hpos.ne').comp z₀ hsq.contDiffAt
  have heq : (fun z : ℂᵈ ↦ Real.sqrt (∑ i : Fin d, (imVecCLM z i) ^ 2)) =
      fun z : ℂᵈ ↦ ‖imVec z‖ := by
    ext z
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]
  rw [heq] at hAt
  exact hAt.contDiffWithinAt

private lemma deriv_deriv_norm_add_smul {y q : ℝᵈ} (hy : y ≠ 0) :
    deriv (deriv (fun s : ℝ ↦ ‖y + s • q‖)) 0 =
      ‖y‖⁻¹ * ‖orthComp (‖y‖⁻¹ • y) q‖ ^ 2 := by
  let r : ℝ := ‖y‖
  have hr : 0 < r := norm_pos_iff.mpr hy
  let ŷ : ℝᵈ := r⁻¹ • y
  have hŷ : ‖ŷ‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_cancel₀ hr.ne']
  let P : ℝ → ℝ := fun s ↦ r ^ 2 + 2 * inner ℝ y q * s + ‖q‖ ^ 2 * s ^ 2
  have hnorm_eq : (fun s : ℝ ↦ ‖y + s • q‖) = fun s : ℝ ↦ Real.sqrt (P s) := by
    ext s
    rw [← Real.sqrt_sq (norm_nonneg (y + s • q)), @norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, inner_smul_right]
    congr 1
    dsimp only [P, r]; ring
  rw [hnorm_eq]
  have hP0 : 0 < P 0 := by simp [P, hr]
  have hP_cont : Continuous P := by dsimp only [P]; fun_prop
  have hP_pos_ev : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), 0 < P s :=
    hP_cont.continuousAt.tendsto.eventually (Ioi_mem_nhds hP0)
  have hP_deriv : ∀ s : ℝ, HasDerivAt P (2 * inner ℝ y q + 2 * ‖q‖ ^ 2 * s) s := by
    intro s
    have h1 : HasDerivAt (fun t : ℝ ↦ r ^ 2 + 2 * inner ℝ y q * t) (2 * inner ℝ y q) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 * inner ℝ y q)).const_add (r ^ 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ ‖q‖ ^ 2 * t ^ 2) (2 * ‖q‖ ^ 2 * s) s := by
      have hp := (hasDerivAt_pow 2 s).const_mul (‖q‖ ^ 2)
      convert hp using 1; ring
    exact h1.add h2
  have hfirst_ev : deriv (fun s : ℝ ↦ Real.sqrt (P s)) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ ↦ (inner ℝ y q + ‖q‖ ^ 2 * s) / Real.sqrt (P s) := by
    filter_upwards [hP_pos_ev] with s hs
    have hd := (hP_deriv s).sqrt hs.ne'
    rw [hd.deriv]
    have hsqrt_ne : Real.sqrt (P s) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    field_simp [hsqrt_ne]
  rw [hfirst_ev.deriv_eq]
  have hnum_d : HasDerivAt (fun s : ℝ ↦ inner ℝ y q + ‖q‖ ^ 2 * s) (‖q‖ ^ 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (‖q‖ ^ 2)).const_add (inner ℝ y q)
  have hden_d : HasDerivAt (fun s : ℝ ↦ Real.sqrt (P s))
      ((2 * inner ℝ y q + 2 * ‖q‖ ^ 2 * 0) / (2 * Real.sqrt (P 0))) 0 :=
    (hP_deriv 0).sqrt hP0.ne'
  have hsqrt0 : Real.sqrt (P 0) = r := by
    simp [P, Real.sqrt_sq hr.le]
  have hquot := hnum_d.div hden_d (by rw [hsqrt0]; exact hr.ne')
  change deriv ((fun s : ℝ ↦ inner ℝ y q + ‖q‖ ^ 2 * s) / fun s : ℝ ↦ Real.sqrt (P s)) 0 = _
  rw [hquot.deriv, hsqrt0]
  have hinner_hat : inner ℝ q ŷ = r⁻¹ * inner ℝ y q := by
    rw [real_inner_comm, inner_smul_left]
    simp
  rw [norm_orthComp_sq hŷ q, hinner_hat]
  field_simp [hr.ne']
  ring

/-- **Exact slice Laplacian of `‖Im z‖`** on `ℂᵈ \ ℝᵈ`. -/
theorem slice_laplacian_norm_imVec {z : ℂᵈ} (hz : imVec z ≠ 0) (v : ℂᵈ) :
    iteratedFDeriv ℝ 2 (fun w : ℂᵈ ↦ ‖imVec w‖) z ![v, v] +
        iteratedFDeriv ℝ 2 (fun w : ℂᵈ ↦ ‖imVec w‖) z ![Complex.I • v, Complex.I • v] =
      ‖imVec z‖⁻¹ *
        (‖orthComp (‖imVec z‖⁻¹ • imVec z) (reVec v)‖ ^ 2 +
          ‖orthComp (‖imVec z‖⁻¹ • imVec z) (imVec v)‖ ^ 2) := by
  have hc2 : ContDiffAt ℝ 2 (fun w : ℂᵈ ↦ ‖imVec w‖) z :=
    contDiffOn_norm_imVec_compl_real.contDiffAt (isOpen_compl_realSubspace.mem_nhds hz)
  rw [← deriv_deriv_line_eq_iteratedFDeriv hc2, ← deriv_deriv_line_eq_iteratedFDeriv hc2]
  have h1 : (fun s : ℝ ↦ ‖imVec (z + s • v)‖) = fun s : ℝ ↦ ‖imVec z + s • imVec v‖ := by
    ext s; rw [imVec_add, imVec_smul]
  have h2 : (fun s : ℝ ↦ ‖imVec (z + s • (Complex.I • v))‖) =
      fun s : ℝ ↦ ‖imVec z + s • reVec v‖ := by
    ext s
    have him_iv : imVec (Complex.I • v) = reVec v := by ext i; simp
    rw [imVec_add, imVec_smul, him_iv]
  rw [h1, h2, deriv_deriv_norm_add_smul hz, deriv_deriv_norm_add_smul hz]
  ring

/-- **Cohen Proposition 3.1 (`d ≥ 2`):** if `ω : ℝᵈ → ℝ` is `C²` with compact support and
`∫ D²ω(x + s ŷ)(v_hat, v_hat) ds + π σ ≥ 0` for every `x ∈ ℝᵈ` and every orthonormal pair
`(ŷ, v_hat)`, then `z ↦ E ω(z) + σ ‖Im z‖` is continuous and plurisubharmonic on `ℂᵈ`. -/
theorem isPlurisubharmonic_poissonExt_add_norm_imVec (hd : 2 ≤ d) {ω : ℝᵈ → ℝ}
    (hω_c2 : ContDiff ℝ 2 ω) (hω_cs : HasCompactSupport ω) {σ : ℝ}
    (hcond : ∀ (x ŷ v_hat : ℝᵈ), ‖ŷ‖ = 1 → ‖v_hat‖ = 1 → inner ℝ ŷ v_hat = 0 →
      0 ≤ (∫ s : ℝ, iteratedFDeriv ℝ 2 ω (x + s • ŷ) ![v_hat, v_hat]) + Real.pi * σ) :
    IsPlurisubharmonic (fun z : ℂᵈ ↦ poissonExt ω z + σ * ‖imVec z‖) := by
  have hu_cont : Continuous (fun z : ℂᵈ ↦ poissonExt ω z + σ * ‖imVec z‖) :=
    (continuous_poissonExt hω_c2.continuous hω_cs).add
      (continuous_const.mul (continuous_norm.comp continuous_imVec))
  have hu_c2 : ContDiffOn ℝ 2 (fun z : ℂᵈ ↦ poissonExt ω z + σ * ‖imVec z‖)
      {z : ℂᵈ | imVec z ≠ 0} :=
    (contDiffOn_poissonExt_compl_real hω_c2 hω_cs).add
      (contDiffOn_const.mul contDiffOn_norm_imVec_compl_real)
  refine isPlurisubharmonic_of_secondDeriv_nonneg_off_real hd hu_cont hu_c2 fun z hz v ↦ ?_
  have hpe_c2 : ContDiffAt ℝ 2 (poissonExt ω) z :=
    (contDiffOn_poissonExt_compl_real hω_c2 hω_cs).contDiffAt
      (isOpen_compl_realSubspace.mem_nhds hz)
  have hnm_c2 : ContDiffAt ℝ 2 (fun w : ℂᵈ ↦ ‖imVec w‖) z :=
    contDiffOn_norm_imVec_compl_real.contDiffAt (isOpen_compl_realSubspace.mem_nhds hz)
  have hadd : ∀ w : ℂᵈ,
      iteratedFDeriv ℝ 2 (fun z' : ℂᵈ ↦ poissonExt ω z' + σ * ‖imVec z'‖) z ![w, w] =
        iteratedFDeriv ℝ 2 (poissonExt ω) z ![w, w] +
          σ * iteratedFDeriv ℝ 2 (fun z' : ℂᵈ ↦ ‖imVec z'‖) z ![w, w] := by
    intro w
    have hsm : (fun z' : ℂᵈ ↦ σ * ‖imVec z'‖) = σ • (fun z' : ℂᵈ ↦ ‖imVec z'‖) := by
      ext z'; simp
    have h1 := iteratedFDeriv_add_apply (f := poissonExt ω) (g := fun z' : ℂᵈ ↦ σ * ‖imVec z'‖)
      hpe_c2 (contDiffAt_const.mul hnm_c2)
    have h2 : iteratedFDeriv ℝ 2 (fun z' : ℂᵈ ↦ σ * ‖imVec z'‖) z =
        σ • iteratedFDeriv ℝ 2 (fun z' : ℂᵈ ↦ ‖imVec z'‖) z := by
      rw [hsm]; exact iteratedFDeriv_const_smul_apply hnm_c2
    have h3 := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ ℂᵈ) ℝ ↦ M ![w, w]) h1
    simp only [add_apply] at h3
    change (iteratedFDeriv ℝ 2 (poissonExt ω + fun z' : ℂᵈ ↦ σ * ‖imVec z'‖) z) ![w, w] = _
    rw [h3, h2, smul_apply, smul_eq_mul]
  rw [hadd v, hadd (Complex.I • v)]
  have hsum_eq :
      (iteratedFDeriv ℝ 2 (poissonExt ω) z ![v, v] +
          σ * iteratedFDeriv ℝ 2 (fun z' : ℂᵈ ↦ ‖imVec z'‖) z ![v, v]) +
        (iteratedFDeriv ℝ 2 (poissonExt ω) z ![Complex.I • v, Complex.I • v] +
          σ * iteratedFDeriv ℝ 2 (fun z' : ℂᵈ ↦ ‖imVec z'‖) z ![Complex.I • v, Complex.I • v]) =
      (iteratedFDeriv ℝ 2 (poissonExt ω) z ![v, v] +
          iteratedFDeriv ℝ 2 (poissonExt ω) z ![Complex.I • v, Complex.I • v]) +
        σ * (iteratedFDeriv ℝ 2 (fun z' : ℂᵈ ↦ ‖imVec z'‖) z ![v, v] +
          iteratedFDeriv ℝ 2 (fun z' : ℂᵈ ↦ ‖imVec z'‖) z ![Complex.I • v, Complex.I • v]) := by
    ring
  rw [hsum_eq, slice_laplacian_poissonExt hω_c2 hω_cs hz v, slice_laplacian_norm_imVec hz v]
  let r : ℝ := ‖imVec z‖
  have hr : 0 < r := norm_pos_iff.mpr hz
  let ŷ : ℝᵈ := r⁻¹ • imVec z
  have hŷ : ‖ŷ‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_cancel₀ hr.ne']
  have hterm_nn : ∀ w : ℝᵈ,
      0 ≤ (∫ s : ℝ, iteratedFDeriv ℝ 2 ω (reVec z + s • ŷ) ![orthComp ŷ w, orthComp ŷ w]) +
        Real.pi * σ * ‖orthComp ŷ w‖ ^ 2 := by
    intro w
    set w_perp : ℝᵈ := orthComp ŷ w
    by_cases hw0 : w_perp = 0
    · simp only [hw0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero]
      have h0 : ∀ s : ℝ, iteratedFDeriv ℝ 2 ω (reVec z + s • ŷ) ![0, 0] = 0 := fun s ↦ by
        simp [iteratedFDeriv_two_apply]
      simp_rw [h0]
      simp
    · have hwn_pos : 0 < ‖w_perp‖ := norm_pos_iff.mpr hw0
      let v_hat : ℝᵈ := ‖w_perp‖⁻¹ • w_perp
      have hv_hat : ‖v_hat‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hwn_pos, inv_mul_cancel₀ hwn_pos.ne']
      have horth : inner ℝ ŷ v_hat = 0 := by
        rw [real_inner_comm, inner_smul_left]
        simp [w_perp, inner_orthComp_eq_zero hŷ w]
      have hscale : ∀ s : ℝ,
          iteratedFDeriv ℝ 2 ω (reVec z + s • ŷ) ![w_perp, w_perp] =
            ‖w_perp‖ ^ 2 * iteratedFDeriv ℝ 2 ω (reVec z + s • ŷ) ![v_hat, v_hat] := by
        intro s
        have hw_eq : w_perp = ‖w_perp‖ • v_hat := (smul_inv_smul₀ hwn_pos.ne' w_perp).symm
        simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        conv_lhs => rw [hw_eq]
        simp only [map_smul, smul_apply, smul_eq_mul]
        ring
      simp_rw [hscale]
      rw [integral_const_mul]
      have hc := hcond (reVec z) ŷ v_hat hŷ hv_hat horth
      nlinarith [sq_nonneg ‖w_perp‖]
  have ha_nn := hterm_nn (reVec v)
  have hb_nn := hterm_nn (imVec v)
  have hcomb :
      (Real.pi * r)⁻¹ *
          ((∫ s : ℝ, iteratedFDeriv ℝ 2 ω (reVec z + s • ŷ)
              ![orthComp ŷ (reVec v), orthComp ŷ (reVec v)]) +
            (∫ s : ℝ, iteratedFDeriv ℝ 2 ω (reVec z + s • ŷ)
              ![orthComp ŷ (imVec v), orthComp ŷ (imVec v)])) +
        σ * (r⁻¹ * (‖orthComp ŷ (reVec v)‖ ^ 2 + ‖orthComp ŷ (imVec v)‖ ^ 2)) =
      (Real.pi * r)⁻¹ *
        (((∫ s : ℝ, iteratedFDeriv ℝ 2 ω (reVec z + s • ŷ)
            ![orthComp ŷ (reVec v), orthComp ŷ (reVec v)]) +
            Real.pi * σ * ‖orthComp ŷ (reVec v)‖ ^ 2) +
         ((∫ s : ℝ, iteratedFDeriv ℝ 2 ω (reVec z + s • ŷ)
            ![orthComp ŷ (imVec v), orthComp ŷ (imVec v)]) +
            Real.pi * σ * ‖orthComp ŷ (imVec v)‖ ^ 2)) := by
    field_simp [Real.pi_ne_zero, hr.ne']
    ring
  rw [hcomb]
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg Real.pi_pos.le hr.le)) (add_nonneg ha_nn hb_nn)

/-! ### 5. Two-plane spherical second-derivative identity (Dyatlov Lemma 2.2 in all `d`) -/

/-- **Two-plane spherical second-derivative identity:** if `ω : ℝᵈ → ℝ` is `C²` with compact
support and vanishes on `closedBall 0 2`, and `(ŷ, v_hat)` is any orthonormal pair in `ℝᵈ`, then
`F θ = ∫ s⁻² ω(s (cos θ ŷ + sin θ v_hat)) ds` satisfies
`F''(0) + F(0) = ∫ D²ω(s ŷ)(v_hat, v_hat) ds`. -/
theorem integral_secondDeriv_eq_spherical_deriv {ω : ℝᵈ → ℝ}
    (hω_c2 : ContDiff ℝ 2 ω) (hω_cs : HasCompactSupport ω)
    (hω_ball : ∀ x : ℝᵈ, ‖x‖ ≤ 2 → ω x = 0)
    {ŷ v_hat : ℝᵈ} (hŷ : ‖ŷ‖ = 1) (hv_hat : ‖v_hat‖ = 1) (horth : inner ℝ ŷ v_hat = 0) :
    (∫ s : ℝ, iteratedFDeriv ℝ 2 ω (s • ŷ) ![v_hat, v_hat]) =
      deriv (deriv (fun θ : ℝ ↦
          ∫ s : ℝ, ω (s • (Real.cos θ • ŷ + Real.sin θ • v_hat)) / s ^ 2)) 0 +
        ∫ s : ℝ, ω (s • ŷ) / s ^ 2 := by
  obtain ⟨R₀, hR₀, hsupp⟩ := exists_radius_support_subset hω_cs
  let R : ℝ := max 3 (R₀ + 2)
  have hR_gt2 : 2 < R := by dsimp only [R]; linarith [le_max_left (3 : ℝ) (R₀ + 2)]
  have hR_ge : R₀ + 2 ≤ R := le_max_right 3 (R₀ + 2)
  let γ : ℝ → ℝᵈ := fun θ ↦ Real.cos θ • ŷ + Real.sin θ • v_hat
  have hγ_norm : ∀ θ : ℝ, ‖γ θ‖ = 1 := by
    intro θ
    rw [← Real.sqrt_sq (norm_nonneg (γ θ)), @norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, hŷ, hv_hat, mul_one, sq_abs,
      inner_smul_left, inner_smul_right, horth]
    rw [mul_zero, mul_zero, mul_zero, add_zero, Real.cos_sq_add_sin_sq, Real.sqrt_one]
  have hγ0 : γ 0 = ŷ := by simp [γ]
  have hγ_deriv : ∀ θ : ℝ, HasDerivAt γ (-Real.sin θ • ŷ + Real.cos θ • v_hat) θ := fun θ ↦
    ((Real.hasDerivAt_cos θ).smul_const ŷ).add ((Real.hasDerivAt_sin θ).smul_const v_hat)
  have hγ'_deriv : ∀ θ : ℝ, HasDerivAt (fun t : ℝ ↦ -Real.sin t • ŷ + Real.cos t • v_hat)
      (-Real.cos θ • ŷ + (-Real.sin θ) • v_hat) θ := fun θ ↦
    (((Real.hasDerivAt_sin θ).neg).smul_const ŷ).add ((Real.hasDerivAt_cos θ).smul_const v_hat)
  -- Split `∫_ℝ g = ∫_{-R}^{-1} g + ∫_1^R g` for any continuous `g` vanishing on `[-1, 1]` and
  -- `{|s| ≥ R}`.
  have hsplit_any : ∀ g : ℝ → ℝ, Continuous g →
      (∀ s : ℝ, |s| ≤ 1 → g s = 0) → (∀ s : ℝ, R ≤ |s| → g s = 0) →
      (∫ s : ℝ, g s) = (∫ s in (-R)..(-1), g s) + ∫ s in (1 : ℝ)..R, g s := by
    intro g hg_cont hg_in hg_out
    rw [integral_eq_intervalIntegral_of_vanish (by linarith : 0 < R) hg_out]
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (-R) (-1) (μ := volume))
      (hg_cont.intervalIntegrable (-1) R (μ := volume))).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (-1) 1 (μ := volume))
      (hg_cont.intervalIntegrable 1 R (μ := volume))).symm
    have hmid : (∫ s in (-1 : ℝ)..1, g s) = 0 := by
      have hcongr : (∫ s in (-1 : ℝ)..1, g s) = ∫ _s in (-1 : ℝ)..1, (0 : ℝ) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
          exact hg_in s (abs_le.mpr hs)
      rw [hcongr, intervalIntegral.integral_zero]
    rw [h1, h2, hmid, zero_add]
  have hcont_of_vanish_zero : ∀ g : ℝ → ℝ,
      ContinuousOn g {s : ℝ | s ≠ 0} → (∀ s : ℝ, |s| < 2 → g s = 0) → Continuous g := by
    intro g hcont_ne hvan
    rw [continuous_iff_continuousAt]
    intro s
    by_cases hs : s = 0
    · subst hs
      have hev : g =ᶠ[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (0 : ℝ)) := by
        filter_upwards
          [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 2))] with t ht
        rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
        exact hvan t ht
      exact continuousAt_const.congr hev.symm
    · exact hcont_ne.continuousAt (isOpen_ne.mem_nhds hs)
  have hcont_F : ∀ θ : ℝ, Continuous (fun s : ℝ ↦ ω (s • γ θ) / s ^ 2) := by
    intro θ
    refine hcont_of_vanish_zero _ ?_ fun s hs ↦ ?_
    · let L : ℝ →L[ℝ] ℝᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (γ θ)
      have hnum : Continuous (fun s : ℝ ↦ ω (L s)) := hω_c2.continuous.comp L.continuous
      exact hnum.continuousOn.div (continuous_pow 2).continuousOn fun s hs ↦ pow_ne_zero 2 hs
    · have hnorm : ‖s • γ θ‖ ≤ 2 := by
        rw [norm_smul, Real.norm_eq_abs, hγ_norm θ, mul_one]; exact hs.le
      rw [hω_ball _ hnorm, zero_div]
  have hF_split : ∀ θ : ℝ,
      (∫ s : ℝ, ω (s • γ θ) / s ^ 2) =
        (∫ s in (-R)..(-1), ω (s • γ θ) / s ^ 2) + ∫ s in (1 : ℝ)..R, ω (s • γ θ) / s ^ 2 := by
    intro θ
    refine hsplit_any _ (hcont_F θ) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have hnorm : ‖s • γ θ‖ ≤ 2 := by
        rw [norm_smul, Real.norm_eq_abs, hγ_norm θ, mul_one]; linarith
      rw [hω_ball _ hnorm, zero_div]
    · have hnorm : R₀ ≤ ‖s • γ θ‖ := by
        rw [norm_smul, Real.norm_eq_abs, hγ_norm θ, mul_one]; linarith
      rw [hsupp _ hnorm, zero_div]
  have hD2_split :
      (∫ s : ℝ, iteratedFDeriv ℝ 2 ω (s • ŷ) ![v_hat, v_hat]) =
        (∫ s in (-R)..(-1), iteratedFDeriv ℝ 2 ω (s • ŷ) ![v_hat, v_hat]) +
          ∫ s in (1 : ℝ)..R, iteratedFDeriv ℝ 2 ω (s • ŷ) ![v_hat, v_hat] := by
    let L : ℝ →L[ℝ] ℝᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) ŷ
    have hcont_D2 : Continuous (fun s : ℝ ↦ iteratedFDeriv ℝ 2 ω (s • ŷ) ![v_hat, v_hat]) := by
      have h2 : Continuous (iteratedFDeriv ℝ 2 ω) := hω_c2.continuous_iteratedFDeriv le_rfl
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝᵈ) ℝ
        ![v_hat, v_hat]).continuous.comp (h2.comp L.continuous)
    refine hsplit_any _ hcont_D2 (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · have hev : ω =ᶠ[𝓝 (s • ŷ)] (fun _ : ℝᵈ ↦ (0 : ℝ)) := by
        refine Filter.eventually_of_mem
          (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1))) fun w hw ↦ ?_
        have hdist : ‖w - s • ŷ‖ < 1 := mem_ball_iff_norm.mp hw
        have hnorm : ‖w‖ ≤ 2 := by
          have htri : ‖w‖ ≤ ‖w - s • ŷ‖ + ‖s • ŷ‖ := by
            have := norm_add_le (w - s • ŷ) (s • ŷ)
            rwa [sub_add_cancel] at this
          rw [norm_smul, Real.norm_eq_abs, hŷ, mul_one] at htri
          linarith
        exact hω_ball w hnorm
      rw [(hev.iteratedFDeriv ℝ 2).eq_of_nhds, iteratedFDeriv_const_of_ne (by norm_num)]
      simp
    · have hnorm : R₀ + 1 ≤ ‖s • ŷ‖ := by
        rw [norm_smul, Real.norm_eq_abs, hŷ, mul_one]; linarith
      rw [iteratedFDeriv_eq_zero_of_support_subset hsupp hnorm 2]; simp
  let γ' : ℝ → ℝᵈ := fun θ ↦ -Real.sin θ • ŷ + Real.cos θ • v_hat
  have hpiece : ∀ {a b : ℝ} {V : Set ℝ}, IsOpen V → (∀ s ∈ V, s ≠ 0) → uIcc a b ⊆ V →
      ω (a • ŷ) = 0 → ω (b • ŷ) = 0 →
      (∀ θ : ℝ, HasDerivAt (fun t : ℝ ↦ ∫ s in a..b, ω (s • γ t) / s ^ 2)
        (∫ s in a..b, fderiv ℝ ω (s • γ θ) (γ' θ) / s) θ) ∧
      HasDerivAt (fun θ : ℝ ↦ ∫ s in a..b, fderiv ℝ ω (s • γ θ) (γ' θ) / s)
        ((∫ s in a..b, iteratedFDeriv ℝ 2 ω (s • ŷ) ![v_hat, v_hat]) -
          ∫ s in a..b, ω (s • ŷ) / s ^ 2) 0 := by
    intro a b V hV hV0 hIcc ha hb
    have hγ_c2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ p.2 • γ p.1) := by
      have h1 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Real.cos p.1 • ŷ + Real.sin p.1 • v_hat) :=
        ((Real.contDiff_cos.comp contDiff_fst).smul contDiff_const).add
          ((Real.contDiff_sin.comp contDiff_fst).smul contDiff_const)
      exact contDiff_snd.smul h1
    have hγ'_c1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ γ' p.1) :=
      (((Real.contDiff_sin (n := 1)).comp contDiff_fst).neg.smul contDiff_const).add
        (((Real.contDiff_cos (n := 1)).comp contDiff_fst).smul contDiff_const)
    have hf_c1 : ContDiffOn ℝ 1 (Function.uncurry fun t s : ℝ ↦ ω (s • γ t) / s ^ 2)
        (Set.univ ×ˢ V) := by
      have hnum : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ ω (p.2 • γ p.1)) (Set.univ ×ˢ V) :=
        ((hω_c2.comp hγ_c2).of_le (by norm_num)).contDiffOn
      have hden : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ p.2 ^ 2) (Set.univ ×ˢ V) :=
        (contDiff_snd.pow 2).contDiffOn
      exact hnum.div hden fun p hp ↦ pow_ne_zero 2 (hV0 p.2 hp.2)
    have hfirst : ∀ θ : ℝ, HasDerivAt (fun t : ℝ ↦ ∫ s in a..b, ω (s • γ t) / s ^ 2)
        (∫ s in a..b, fderiv ℝ ω (s • γ θ) (γ' θ) / s) θ := by
      intro θ
      have hd := hasDerivAt_intervalIntegral_of_contDiffOn_open (s₀ := θ) hV hIcc hf_c1
      have hcongr : (∫ s in a..b, deriv (fun t : ℝ ↦ ω (s • γ t) / s ^ 2) θ) =
          ∫ s in a..b, fderiv ℝ ω (s • γ θ) (γ' θ) / s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        have hs0 : s ≠ 0 := hV0 s (hIcc hs)
        have harg : HasDerivAt (fun t : ℝ ↦ s • γ t) (s • γ' θ) θ :=
          (hγ_deriv θ).const_smul s
        have hω_diff : DifferentiableAt ℝ ω (s • γ θ) :=
          (hω_c2.differentiable (by norm_num)).differentiableAt
        have hq : HasDerivAt (fun t : ℝ ↦ ω (s • γ t) / s ^ 2)
            (fderiv ℝ ω (s • γ θ) (s • γ' θ) / s ^ 2) θ :=
          (hω_diff.hasFDerivAt.comp_hasDerivAt θ harg).div_const (s ^ 2)
        rw [hq.deriv, map_smul, smul_eq_mul]
        field_simp [hs0]
      rwa [hcongr] at hd
    refine ⟨hfirst, ?_⟩
    have hf'_c1 : ContDiffOn ℝ 1
        (Function.uncurry fun θ s : ℝ ↦ fderiv ℝ ω (s • γ θ) (γ' θ) / s) (Set.univ ×ˢ V) := by
      have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ ω) := hω_c2.fderiv_right (m := 1) (by norm_num)
      have hcomp : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ ω (p.2 • γ p.1)) :=
        hfd_c1.comp (hγ_c2.of_le (by norm_num))
      have happ : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ ω (p.2 • γ p.1) (γ' p.1))
          (Set.univ ×ˢ V) := (hcomp.clm_apply hγ'_c1).contDiffOn
      exact happ.div contDiff_snd.contDiffOn fun p hp ↦ hV0 p.2 hp.2
    have hsec := hasDerivAt_intervalIntegral_of_contDiffOn_open (s₀ := 0) hV hIcc hf'_c1
    have hpt : ∀ s ∈ uIcc a b,
        deriv (fun θ : ℝ ↦ fderiv ℝ ω (s • γ θ) (γ' θ) / s) 0 =
          iteratedFDeriv ℝ 2 ω (s • ŷ) ![v_hat, v_hat] - fderiv ℝ ω (s • ŷ) ŷ / s := by
      intro s hs
      have hs0 : s ≠ 0 := hV0 s (hIcc hs)
      have hγ'0 : γ' 0 = v_hat := by simp [γ']
      have harg : HasDerivAt (fun θ : ℝ ↦ s • γ θ) (s • v_hat) 0 := by
        have h0 : HasDerivAt (fun θ : ℝ ↦ s • γ θ) (s • (-Real.sin 0 • ŷ + Real.cos 0 • v_hat)) 0 :=
          (hγ_deriv 0).const_smul s
        convert h0 using 1
        simp
      have hfd_diff : DifferentiableAt ℝ (fderiv ℝ ω) (s • γ 0) :=
        ((hω_c2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).differentiableAt
      have hL : HasDerivAt (fun θ : ℝ ↦ fderiv ℝ ω (s • γ θ))
          (fderiv ℝ (fderiv ℝ ω) (s • ŷ) (s • v_hat)) 0 := by
        simpa [Function.comp_def, hγ0] using hfd_diff.hasFDerivAt.comp_hasDerivAt 0 harg
      have hw : HasDerivAt γ' (-ŷ) 0 := by
        simpa [γ'] using hγ'_deriv 0
      have happ : HasDerivAt (fun θ : ℝ ↦ fderiv ℝ ω (s • γ θ) (γ' θ))
          ((fderiv ℝ (fderiv ℝ ω) (s • ŷ) (s • v_hat)) v_hat + fderiv ℝ ω (s • ŷ) (-ŷ)) 0 := by
        simpa [hγ0, hγ'0] using hL.clm_apply hw
      rw [(happ.div_const s).deriv]
      simp only [map_smul, map_neg, smul_apply, smul_eq_mul,
        iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      field_simp [hs0]
      ring
    have hcongr2 : (∫ s in a..b, deriv (fun θ : ℝ ↦ fderiv ℝ ω (s • γ θ) (γ' θ) / s) 0) =
        ∫ s in a..b, (iteratedFDeriv ℝ 2 ω (s • ŷ) ![v_hat, v_hat] - fderiv ℝ ω (s • ŷ) ŷ / s) :=
      intervalIntegral.integral_congr hpt
    -- Use FTC on `s ↦ ω (s • ŷ) / s` over `[a, b]` to replace `∫ Dω(s ŷ)(ŷ) / s` by
    -- `∫ ω(s ŷ) / s²`.
    have hftc : (∫ s in a..b, (fderiv ℝ ω (s • ŷ) ŷ / s - ω (s • ŷ) / s ^ 2)) = 0 := by
      have hderiv_s : ∀ s ∈ uIcc a b,
          HasDerivAt (fun t : ℝ ↦ ω (t • ŷ) / t)
            (fderiv ℝ ω (s • ŷ) ŷ / s - ω (s • ŷ) / s ^ 2) s := by
        intro s hs
        have hs0 : s ≠ 0 := hV0 s (hIcc hs)
        have hline : HasDerivAt (fun t : ℝ ↦ t • ŷ) ŷ s := by
          simpa using (hasDerivAt_id s).smul_const ŷ
        have hω_diff : DifferentiableAt ℝ ω (s • ŷ) :=
          (hω_c2.differentiable (by norm_num)).differentiableAt
        have hnum : HasDerivAt (fun t : ℝ ↦ ω (t • ŷ)) (fderiv ℝ ω (s • ŷ) ŷ) s :=
          hω_diff.hasFDerivAt.comp_hasDerivAt s hline
        have hq : HasDerivAt (fun t : ℝ ↦ ω (t • ŷ) / t)
            ((fderiv ℝ ω (s • ŷ) ŷ * s - ω (s • ŷ) * 1) / s ^ 2) s :=
          hnum.div (hasDerivAt_id s) hs0
        convert hq using 1
        field_simp [hs0]
      have hcont_s : ContinuousOn (fun s : ℝ ↦ fderiv ℝ ω (s • ŷ) ŷ / s - ω (s • ŷ) / s ^ 2)
          (uIcc a b) := by
        let L : ℝ →L[ℝ] ℝᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) ŷ
        have hc1 : Continuous (fun s : ℝ ↦ fderiv ℝ ω (L s) ŷ) :=
          (ContinuousLinearMap.apply ℝ ℝ ŷ).continuous.comp
            (((hω_c2.fderiv_right (m := 1) (by norm_num)).continuous).comp L.continuous)
        have hc2 : Continuous (fun s : ℝ ↦ ω (L s)) := hω_c2.continuous.comp L.continuous
        exact (hc1.continuousOn.div continuousOn_id fun s hs ↦ hV0 s (hIcc hs)).sub
          (hc2.continuousOn.div (continuous_pow 2).continuousOn fun s hs ↦
            pow_ne_zero 2 (hV0 s (hIcc hs)))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_s hcont_s.intervalIntegrable,
        ha, hb, zero_div, zero_div, sub_self]
    have hint_D2 : IntervalIntegrable (fun s : ℝ ↦ iteratedFDeriv ℝ 2 ω (s • ŷ) ![v_hat, v_hat])
        volume a b := by
      let L : ℝ →L[ℝ] ℝᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) ŷ
      have hc : Continuous (fun s : ℝ ↦ iteratedFDeriv ℝ 2 ω (L s) ![v_hat, v_hat]) :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝᵈ) ℝ ![v_hat, v_hat]).continuous.comp
          ((hω_c2.continuous_iteratedFDeriv le_rfl).comp L.continuous)
      exact hc.intervalIntegrable a b
    have hint_D1 : IntervalIntegrable (fun s : ℝ ↦ fderiv ℝ ω (s • ŷ) ŷ / s) volume a b := by
      let L : ℝ →L[ℝ] ℝᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) ŷ
      have hc : Continuous (fun s : ℝ ↦ fderiv ℝ ω (L s) ŷ) :=
        (ContinuousLinearMap.apply ℝ ℝ ŷ).continuous.comp
          (((hω_c2.fderiv_right (m := 1) (by norm_num)).continuous).comp L.continuous)
      exact (hc.continuousOn.div continuousOn_id fun s hs ↦ hV0 s (hIcc hs)).intervalIntegrable
    have hint_ω : IntervalIntegrable (fun s : ℝ ↦ ω (s • ŷ) / s ^ 2) volume a b := by
      let L : ℝ →L[ℝ] ℝᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) ŷ
      have hc : Continuous (fun s : ℝ ↦ ω (L s)) := hω_c2.continuous.comp L.continuous
      exact (hc.continuousOn.div (continuous_pow 2).continuousOn fun s hs ↦
        pow_ne_zero 2 (hV0 s (hIcc hs))).intervalIntegrable
    have hD1_eq : (∫ s in a..b, fderiv ℝ ω (s • ŷ) ŷ / s) = ∫ s in a..b, ω (s • ŷ) / s ^ 2 := by
      rw [intervalIntegral.integral_sub hint_D1 hint_ω] at hftc
      linarith
    have hval_eq :
        (∫ s in a..b, deriv (fun θ : ℝ ↦ fderiv ℝ ω (s • γ θ) (γ' θ) / s) 0) =
          (∫ s in a..b, iteratedFDeriv ℝ 2 ω (s • ŷ) ![v_hat, v_hat]) -
            ∫ s in a..b, ω (s • ŷ) / s ^ 2 := by
      rw [hcongr2, intervalIntegral.integral_sub hint_D2 hint_D1, hD1_eq]
    rwa [hval_eq] at hsec
  have hneg_Icc : uIcc (-R) (-1 : ℝ) ⊆ Iio (-1 / 2 : ℝ) := by
    rw [Set.uIcc_of_le (by linarith : -R ≤ -1)]
    intro s hs; simp only [mem_Icc] at hs; simp only [mem_Iio]; linarith
  have hpos_Icc : uIcc (1 : ℝ) R ⊆ Ioi (1 / 2 : ℝ) := by
    rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ R)]
    intro s hs; simp only [mem_Icc] at hs; simp only [mem_Ioi]; linarith
  have hvan_negR : ω ((-R) • ŷ) = 0 := hsupp ((-R) • ŷ) <| by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith), hŷ, mul_one]; linarith
  have hvan_neg1 : ω ((-1 : ℝ) • ŷ) = 0 := hω_ball ((-1 : ℝ) • ŷ) <| by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_one, hŷ, mul_one]; norm_num
  have hvan_pos1 : ω ((1 : ℝ) • ŷ) = 0 := hω_ball ((1 : ℝ) • ŷ) <| by
    rw [norm_smul, Real.norm_eq_abs, abs_one, hŷ, mul_one]; norm_num
  have hvan_posR : ω (R • ŷ) = 0 := hsupp (R • ŷ) <| by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hŷ, mul_one]; linarith
  have hneg_piece := hpiece isOpen_Iio (fun s hs ↦ by simp only [mem_Iio] at hs; linarith)
    hneg_Icc hvan_negR hvan_neg1
  have hpos_piece := hpiece isOpen_Ioi (fun s hs ↦ by simp only [mem_Ioi] at hs; linarith)
    hpos_Icc hvan_pos1 hvan_posR
  have hF_fun : (fun θ : ℝ ↦ ∫ s : ℝ, ω (s • γ θ) / s ^ 2) =
      fun θ : ℝ ↦ (∫ s in (-R)..(-1), ω (s • γ θ) / s ^ 2) +
        ∫ s in (1 : ℝ)..R, ω (s • γ θ) / s ^ 2 := funext hF_split
  have hderiv_F : deriv (fun θ : ℝ ↦ ∫ s : ℝ, ω (s • γ θ) / s ^ 2) =
      fun θ : ℝ ↦ (∫ s in (-R)..(-1), fderiv ℝ ω (s • γ θ) (γ' θ) / s) +
        ∫ s in (1 : ℝ)..R, fderiv ℝ ω (s • γ θ) (γ' θ) / s := by
    ext θ
    rw [hF_fun]
    exact ((hneg_piece.1 θ).add (hpos_piece.1 θ)).deriv
  have hderiv2_F : deriv (deriv (fun θ : ℝ ↦ ∫ s : ℝ, ω (s • γ θ) / s ^ 2)) 0 =
      ((∫ s in (-R)..(-1), iteratedFDeriv ℝ 2 ω (s • ŷ) ![v_hat, v_hat]) -
        ∫ s in (-R)..(-1), ω (s • ŷ) / s ^ 2) +
      ((∫ s in (1 : ℝ)..R, iteratedFDeriv ℝ 2 ω (s • ŷ) ![v_hat, v_hat]) -
        ∫ s in (1 : ℝ)..R, ω (s • ŷ) / s ^ 2) := by
    rw [hderiv_F]
    exact (hneg_piece.2.add hpos_piece.2).deriv
  have hF0 : (∫ s : ℝ, ω (s • ŷ) / s ^ 2) =
      (∫ s in (-R)..(-1), ω (s • ŷ) / s ^ 2) + ∫ s in (1 : ℝ)..R, ω (s • ŷ) / s ^ 2 := by
    simpa [hγ0] using hF_split 0
  change (∫ s : ℝ, iteratedFDeriv ℝ 2 ω (s • ŷ) ![v_hat, v_hat]) =
    deriv (deriv (fun θ : ℝ ↦ ∫ s : ℝ, ω (s • γ θ) / s ^ 2)) 0 + ∫ s : ℝ, ω (s • ŷ) / s ^ 2
  rw [hD2_split, hderiv2_F, hF0]
  ring

/-- If `ω : ℝᵈ → ℝ` is `C²` with compact support, vanishes on `closedBall 0 2`, and has constant
radial integral `∫ s⁻² ω(s u) ds = c` for every unit vector `u ∈ ℝᵈ`, then for every orthonormal
pair `(ŷ, v_hat)` in `ℝᵈ`, `∫ D²ω(s ŷ)(v_hat, v_hat) ds = c`. -/
theorem integral_secondDeriv_origin_eq_of_const_radial {ω : ℝᵈ → ℝ}
    (hω_c2 : ContDiff ℝ 2 ω) (hω_cs : HasCompactSupport ω)
    (hω_ball : ∀ x : ℝᵈ, ‖x‖ ≤ 2 → ω x = 0) {c : ℝ}
    (hconst : ∀ u : ℝᵈ, ‖u‖ = 1 → (∫ s : ℝ, ω (s • u) / s ^ 2) = c)
    {ŷ v_hat : ℝᵈ} (hŷ : ‖ŷ‖ = 1) (hv_hat : ‖v_hat‖ = 1) (horth : inner ℝ ŷ v_hat = 0) :
    (∫ s : ℝ, iteratedFDeriv ℝ 2 ω (s • ŷ) ![v_hat, v_hat]) = c := by
  rw [integral_secondDeriv_eq_spherical_deriv hω_c2 hω_cs hω_ball hŷ hv_hat horth]
  have hfun : (fun θ : ℝ ↦ ∫ s : ℝ, ω (s • (Real.cos θ • ŷ + Real.sin θ • v_hat)) / s ^ 2) =
      fun _ : ℝ ↦ c := by
    ext θ
    refine hconst _ ?_
    rw [← Real.sqrt_sq (norm_nonneg _), @norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, hŷ, hv_hat, mul_one, sq_abs,
      inner_smul_left, inner_smul_right, horth]
    rw [mul_zero, mul_zero, mul_zero, add_zero, Real.cos_sq_add_sin_sq, Real.sqrt_one]
  rw [hfun]
  simp [hconst ŷ hŷ]

end MathlibExt.Analysis.Fourier.FractalUncertaintyExactPSH
