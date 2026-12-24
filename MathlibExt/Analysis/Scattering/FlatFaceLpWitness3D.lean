/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FlatFaceLpCalderon3D
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# A non-vacuous unbounded witness for the flat-face `L^{3/2}` theorem (AH102b)

The potential `qSing x = ‖x‖^{-1/2}` on `ball 0 (1/2)` (zero elsewhere) lies in `L^{3/2}(ℝ³)`
(`memLp_qSing`), is not essentially bounded (`not_memLp_top_qSing`), and vanishes off
`closedBall 0 1 ∩ H 2`, the half-space `{⟪x, e₀⟫ > -1}` with hidden face `{⟪x, e₀⟫ = -1}`
(`qSing_support`). So the hypotheses of `flatFace_calderon_uniqueness_L32` are met by a potential
outside `L^∞`, which is exactly the case Isakov's `L^∞` theorem does not cover.

`flatFace_witness_separates`: the half-space data of `qSing` and of `0` are not included one in
the other, so the theorem has real content on this witness: it separates `qSing` from `0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal InnerProductSpace

namespace MathlibExt.Analysis.Scattering.FlatFaceLpWitness3D

open MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D
open MathlibExt.Analysis.Scattering.FlatFaceLpReflection3D
open MathlibExt.Analysis.Scattering.FlatFaceLpCalderon3D

/-- The singular potential `‖x‖^{-1/2}` on `ball 0 (1/2)`, zero elsewhere. -/
def qSing (x : R3) : ℂ :=
  (ball (0 : R3) (1 / 2)).indicator (fun y => ((‖y‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) x

theorem qSing_of_mem {x : R3} (hx : x ∈ ball (0 : R3) (1 / 2)) :
    qSing x = ((‖x‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  unfold qSing; rw [indicator_of_mem hx]

theorem qSing_of_notMem {x : R3} (hx : x ∉ ball (0 : R3) (1 / 2)) : qSing x = 0 := by
  unfold qSing; rw [indicator_of_notMem hx]

theorem norm_qSing_of_mem {x : R3} (hx : x ∈ ball (0 : R3) (1 / 2)) :
    ‖qSing x‖ = ‖x‖ ^ (-(1 / 2 : ℝ)) := by
  rw [qSing_of_mem hx, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]

theorem measurable_qSing : Measurable qSing := by
  unfold qSing
  refine Measurable.indicator ?_ measurableSet_ball
  exact Complex.measurable_ofReal.comp (measurable_norm.pow_const _)

/-- `qSing` vanishes off `closedBall 0 1 ∩ H 2`. -/
theorem qSing_support {x : R3} (hx : x ∉ closedBall (0 : R3) 1 ∩ H 2) : qSing x = 0 := by
  refine qSing_of_notMem fun hb => hx ⟨?_, ?_⟩
  · rw [mem_ball_zero_iff] at hb
    rw [mem_closedBall_zero_iff]; linarith
  · rw [mem_ball_zero_iff] at hb
    change -2 / 2 < ⟪x, e0⟫_ℝ
    have h1 : |⟪x, e0⟫_ℝ| ≤ ‖x‖ * ‖e0‖ := abs_real_inner_le_norm x e0
    rw [norm_e0, mul_one] at h1
    have := neg_abs_le ⟪x, e0⟫_ℝ
    linarith

/-- `qSing ∈ L^{3/2}(ℝ³)`: `‖qSing‖^{3/2} = ‖x‖^{-3/4}` on the ball, and `3/4 < 3`. -/
theorem memLp_qSing : MemLp qSing (3 / 2) volume := by
  have hm : AEStronglyMeasurable qSing volume := measurable_qSing.aestronglyMeasurable
  have h32 : ((3 / 2 : ℝ≥0∞)).toReal = 3 / 2 := by norm_num
  rw [← integrable_norm_rpow_iff hm (by norm_num)
    (ENNReal.div_ne_top (by simp) (by simp)), h32]
  have hball :
      IntegrableOn (fun x : R3 => ‖x‖ ^ (-(3 / 4 : ℝ))) (ball (0 : R3) (1 / 2)) volume := by
    refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 3 / 4) (by simp) (by simp; norm_num)
      (Eventually.of_forall fun x => ?_) ?_
    · rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
    · exact (measurable_norm.pow_const _).aestronglyMeasurable
  have heq : (fun x => ‖qSing x‖ ^ (3 / 2 : ℝ)) =
      (ball (0 : R3) (1 / 2)).indicator (fun x : R3 => ‖x‖ ^ (-(3 / 4 : ℝ))) := by
    funext x
    by_cases hx : x ∈ ball (0 : R3) (1 / 2)
    · rw [indicator_of_mem hx, norm_qSing_of_mem hx, ← Real.rpow_mul (norm_nonneg x)]
      norm_num
    · rw [indicator_of_notMem hx, qSing_of_notMem hx, norm_zero,
        Real.zero_rpow (by norm_num)]
  rw [heq, integrable_indicator_iff measurableSet_ball]
  exact hball

/-- On `ball 0 ρ \ {0}` with `ρ ≤ 1/2`, `‖qSing x‖ ≥ ρ^{-1/2}`. -/
theorem le_norm_qSing {ρ : ℝ} (hρ : ρ ≤ 1 / 2) {x : R3} (hx : x ∈ ball (0 : R3) ρ)
    (hx0 : x ≠ 0) : ρ ^ (-(1 / 2 : ℝ)) ≤ ‖qSing x‖ := by
  have hb : x ∈ ball (0 : R3) (1 / 2) := ball_subset_ball hρ hx
  rw [norm_qSing_of_mem hb]
  rw [mem_ball_zero_iff] at hx
  exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 hx0) hx.le (by norm_num)

/-- A set of positive measure on which `‖qSing‖ > M`: the punctured ball `ball 0 ρ \ {0}`. -/
theorem exists_large_qSing (M : ℝ) :
    ∃ ρ > 0, ∀ x ∈ ball (0 : R3) ρ, x ≠ 0 → M < ‖qSing x‖ := by
  set ρ : ℝ := min (1 / 2) (1 / (|M| + 1) ^ 2) with hρ
  have hM : 0 < |M| + 1 := by positivity
  have hρpos : 0 < ρ := lt_min (by norm_num) (by positivity)
  refine ⟨ρ, hρpos, fun x hx hx0 => ?_⟩
  have h1 := le_norm_qSing (min_le_left _ _) hx hx0
  have h2 : |M| + 1 ≤ ρ ^ (-(1 / 2 : ℝ)) := by
    have hle : ρ ≤ 1 / (|M| + 1) ^ 2 := min_le_right _ _
    have := Real.rpow_le_rpow_of_nonpos hρpos hle (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    refine le_trans (le_of_eq ?_) this
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (le_of_lt hM), ← Real.rpow_mul hM.le]
    norm_num
  have := le_abs_self M
  linarith

/-- The punctured ball has positive volume. -/
theorem volume_ball_diff_pos {ρ : ℝ} (hρ : 0 < ρ) :
    0 < (volume : Measure R3) (ball 0 ρ \ {0}) := by
  rw [measure_sdiff_null (measure_singleton 0)]
  exact measure_ball_pos volume 0 hρ

/-- `qSing` is **not** essentially bounded. -/
theorem not_memLp_top_qSing : ¬ MemLp qSing ∞ volume := by
  intro h
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ᵐ x ∂(volume : Measure R3), ‖qSing x‖ ≤ C := by
    have hfin : eLpNormEssSup qSing volume ≠ ∞ := by
      rw [← eLpNorm_exponent_top]
      · exact h.eLpNorm_ne_top
      · exact measurable_qSing.aestronglyMeasurable
    refine ⟨(eLpNormEssSup qSing volume).toReal, ?_⟩
    filter_upwards [ae_le_eLpNormEssSup (f := qSing) (μ := volume)] with x hx
    rw [← ofReal_norm] at hx
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 hx
  obtain ⟨ρ, hρ, hlarge⟩ := exists_large_qSing C
  have hnull : (volume : Measure R3) {x | ¬ ‖qSing x‖ ≤ C} = 0 := ae_iff.1 hC
  have hsub : ball (0 : R3) ρ \ {0} ⊆ {x | ¬ ‖qSing x‖ ≤ C} := fun x hx =>
    not_le.2 (hlarge x hx.1 hx.2)
  exact (volume_ball_diff_pos hρ).ne' (measure_mono_null hsub hnull)

/-- The witness as an element of `L^{3/2}`. -/
def qSingL : L32 := memLp_qSing.toLp qSing

theorem qSingL_support :
    ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) 1 ∩ H 2 → (qSingL : R3 → ℂ) x = 0 := by
  filter_upwards [memLp_qSing.coeFn_toLp] with x hx hxs
  rw [qSingL, hx]; exact qSing_support hxs

/-- The class `qSingL` has no bounded representative. -/
theorem not_memLp_top_qSingL : ¬ MemLp (qSingL : R3 → ℂ) ∞ volume := fun h =>
  not_memLp_top_qSing (h.ae_eq memLp_qSing.coeFn_toLp)

theorem qSingL_ne_zero : qSingL ≠ 0 := by
  intro h
  have h0 : (qSing : R3 → ℂ) =ᵐ[volume] 0 := by
    have := memLp_qSing.coeFn_toLp.symm
    rw [← qSingL, h] at this
    exact this.trans (Lp.coeFn_zero _ _ _)
  obtain ⟨ρ, hρ, hlarge⟩ := exists_large_qSing 0
  have hnull : (volume : Measure R3) {x | ¬ qSing x = 0} = 0 := ae_iff.1 h0
  have hsub : ball (0 : R3) ρ \ {0} ⊆ {x | ¬ qSing x = 0} := fun x hx h' => by
    have := hlarge x hx.1 hx.2
    rw [h', norm_zero] at this
    exact lt_irrefl _ this
  exact (volume_ball_diff_pos hρ).ne' (measure_mono_null hsub hnull)

/-- **The hypotheses are met by an unbounded potential.** `qSingL ∈ L^{3/2} \ L^∞` satisfies every
hypothesis of `flatFace_calderon_uniqueness_L32` (with `R = 1`, `L = 2`, `q₁ = q₂ = qSingL`). -/
theorem flatFace_witness_hyps :
    ¬ MemLp (qSingL : R3 → ℂ) ∞ volume ∧
      (∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) 1 ∩ H 2 → (qSingL : R3 → ℂ) x = 0) ∧
      HalfDataSubset 2 1 qSingL qSingL :=
  ⟨not_memLp_top_qSingL, qSingL_support, halfDataSubset_self 2 1 _⟩

/-- **The theorem separates the unbounded witness from `0`.** The half-space data (face
`{⟪x, e₀⟫ = -1}` hidden) of `qSingL` are not contained in those of `0`. -/
theorem flatFace_witness_separates : ¬ HalfDataSubset 2 1 qSingL (0 : L32) := by
  intro h
  refine qSingL_ne_zero (flatFace_calderon_uniqueness_L32 (R := 1) (L := 2) qSingL 0
    qSingL_support ?_ ?_)
  · filter_upwards [Lp.coeFn_zero ℂ (3 / 2 : ℝ≥0∞) (volume : Measure R3)] with x hx _
    rw [hx]; rfl
  · exact h

end MathlibExt.Analysis.Scattering.FlatFaceLpWitness3D
