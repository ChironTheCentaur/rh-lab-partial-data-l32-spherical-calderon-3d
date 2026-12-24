/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.HormanderBochner
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Radial mollification, holomorphic mean value, and Weyl's lemma for `∂̄` on `ℂᵈ`

This module provides the smoothing and elliptic-regularity toolkit for Hörmander's `L²` `∂̄`
method on `ℂᵈ = EuclideanSpace ℂ (Fin d)`:

1. **Explicit radial smooth mollifier (`radBumpRaw`, `radMoll`, `mollify`):** `C^∞` compactly
   supported radial bump normalized to unit `L¹` mass, invariant under all complex unit-circle
   rotations `z ↦ e^{i θ} • z`, with exact differentiation under convolution for `wirtingerZ`
   and `wirtingerZBar`.
2. **`L²` Young contraction and `L²` mollification convergence**
   (`memLp_mollify_and_integral_sq_le`, `tendsto_integral_norm_sq_mollify_sub`).
3. **Holomorphic mean-value identities on `ℂᵈ` via rotation invariance**
   (`mollify_eq_self_of_differentiable`, `integral_closedBall_eq_volume_mul_of_differentiable`,
   `norm_sq_le_div_volume_closedBall_integral_sq_of_differentiable`).
4. **Weyl's lemma for `∂̄` (`weyl_lemma_dbar`):** every locally `L²` weak solution of `∂̄ F = 0`
   on `ℂᵈ` agrees a.e. with an entire holomorphic function `G : ℂᵈ → ℂ`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Complex.HormanderMollifier

open MeasureTheory Metric Real Set Topology Filter
open MathlibExt.Analysis.Complex.HormanderBochner
open scoped ComplexConjugate ENNReal Convolution

variable {d : ℕ}

local notation "ℂᵈ" => EuclideanSpace ℂ (Fin d)

/-! ### 1. Explicit radial bump and radial mollifier on `ℂᵈ` -/

/-- Smooth radial cutoff on `ℂᵈ`: equals `1` on `closedBall 0 (1/2)`, vanishes outside `ball 0 1`,
and takes values in `[0, 1]`. -/
noncomputable def radBumpRaw (z : ℂᵈ) : ℝ :=
  1 - Real.smoothTransition (4 * (‖z‖ ^ 2 - 1 / 4))

lemma contDiff_radBumpRaw : ContDiff ℝ (⊤ : ℕ∞) (radBumpRaw (d := d)) := by
  unfold radBumpRaw
  refine contDiff_const.sub (Real.smoothTransition.contDiff.comp ?_)
  exact contDiff_const.mul ((contDiff_norm_sq ℝ).sub contDiff_const)

lemma radBumpRaw_nonneg (z : ℂᵈ) : 0 ≤ radBumpRaw z := by
  unfold radBumpRaw
  linarith [Real.smoothTransition.le_one (4 * (‖z‖ ^ 2 - 1 / 4))]

lemma radBumpRaw_le_one (z : ℂᵈ) : radBumpRaw z ≤ 1 := by
  unfold radBumpRaw
  linarith [Real.smoothTransition.nonneg (4 * (‖z‖ ^ 2 - 1 / 4))]

lemma radBumpRaw_eq_one_of_norm_le {z : ℂᵈ} (hz : ‖z‖ ≤ 1 / 2) : radBumpRaw z = 1 := by
  unfold radBumpRaw
  have hle : 4 * (‖z‖ ^ 2 - 1 / 4) ≤ 0 := by nlinarith [norm_nonneg z]
  rw [Real.smoothTransition.zero_of_nonpos hle, sub_zero]

lemma radBumpRaw_eq_zero_of_norm_ge {z : ℂᵈ} (hz : 1 ≤ ‖z‖) : radBumpRaw z = 0 := by
  unfold radBumpRaw
  have hge : 1 ≤ 4 * (‖z‖ ^ 2 - 1 / 4) := by nlinarith [norm_nonneg z]
  rw [Real.smoothTransition.one_of_one_le hge, sub_self]

lemma radBumpRaw_smul_unit {u : ℂ} (hu : ‖u‖ = 1) (z : ℂᵈ) :
    radBumpRaw (u • z) = radBumpRaw z := by
  unfold radBumpRaw
  rw [norm_smul, hu, one_mul]

lemma hasCompactSupport_radBumpRaw : HasCompactSupport (radBumpRaw (d := d)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂᵈ) 1) fun z hz ↦ by
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    exact hz (radBumpRaw_eq_zero_of_norm_ge (le_of_not_ge hlt))

/-- Total Lebesgue mass of `radBumpRaw` on `ℂᵈ`. -/
noncomputable def radBumpMass (d : ℕ) : ℝ :=
  ∫ z : EuclideanSpace ℂ (Fin d), radBumpRaw z

lemma radBumpMass_pos (d : ℕ) : 0 < radBumpMass d := by
  unfold radBumpMass
  have hint : Integrable (radBumpRaw (d := d)) volume :=
    contDiff_radBumpRaw.continuous.integrable_of_hasCompactSupport hasCompactSupport_radBumpRaw
  have hball_meas : MeasurableSet (ball (0 : EuclideanSpace ℂ (Fin d)) (1 / 2)) :=
    isOpen_ball.measurableSet
  have hball_pos : 0 < volume (ball (0 : EuclideanSpace ℂ (Fin d)) (1 / 2)) :=
    isOpen_ball.measure_pos volume ⟨0, mem_ball_self (by norm_num)⟩
  have hball_fin : volume (ball (0 : EuclideanSpace ℂ (Fin d)) (1 / 2)) ≠ ⊤ :=
    measure_ball_lt_top.ne
  have hge : (volume (ball (0 : EuclideanSpace ℂ (Fin d)) (1 / 2))).toReal ≤
      ∫ z : EuclideanSpace ℂ (Fin d), radBumpRaw z := by
    have h1 : (volume (ball (0 : EuclideanSpace ℂ (Fin d)) (1 / 2))).toReal =
        ∫ z : EuclideanSpace ℂ (Fin d),
          Set.indicator (ball (0 : EuclideanSpace ℂ (Fin d)) (1 / 2))
            (1 : EuclideanSpace ℂ (Fin d) → ℝ) z := by
      rw [integral_indicator_one hball_meas, Measure.real]
    have hind_int : Integrable
        (Set.indicator (ball (0 : EuclideanSpace ℂ (Fin d)) (1 / 2))
          (1 : EuclideanSpace ℂ (Fin d) → ℝ)) volume :=
      (integrable_indicator_iff hball_meas).mpr
        (integrableOn_const (C := (1 : ℝ)) (hs := hball_fin))
    rw [h1]
    refine MeasureTheory.integral_mono hind_int hint fun z ↦ ?_
    by_cases hz : z ∈ ball (0 : EuclideanSpace ℂ (Fin d)) (1 / 2)
    · rw [Set.indicator_of_mem hz, Pi.one_apply,
        radBumpRaw_eq_one_of_norm_le (mem_ball_zero_iff.mp hz).le]
    · rw [Set.indicator_of_notMem hz]
      exact radBumpRaw_nonneg z
  have htoReal_pos : 0 < (volume (ball (0 : EuclideanSpace ℂ (Fin d)) (1 / 2))).toReal :=
    ENNReal.toReal_pos hball_pos.ne' hball_fin
  linarith

lemma finrank_real_complex_euclideanSpace (d : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin d)) = 2 * d := by
  rw [(realCoordsEquiv (d := d)).toLinearEquiv.finrank_eq, finrank_euclideanSpace,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- Normalized `C^∞` compactly supported radial mollifier of scale `ε > 0` on `ℂᵈ`. -/
noncomputable def radMoll (ε : ℝ) (z : ℂᵈ) : ℝ :=
  (ε ^ (2 * d) * radBumpMass d)⁻¹ * radBumpRaw (ε⁻¹ • z)

lemma contDiff_radMoll (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (radMoll (d := d) ε) := by
  unfold radMoll
  have hsmul : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂᵈ ↦ ε⁻¹ • z) :=
    contDiff_const_smul ε⁻¹
  exact contDiff_const.mul (contDiff_radBumpRaw.comp hsmul)

lemma radMoll_nonneg {ε : ℝ} (hε : 0 < ε) (z : ℂᵈ) : 0 ≤ radMoll ε z := by
  unfold radMoll
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (pow_nonneg hε.le _) (radBumpMass_pos d).le))
    (radBumpRaw_nonneg _)

lemma radMoll_eq_zero_of_norm_ge {ε : ℝ} (hε : 0 < ε) {z : ℂᵈ} (hz : ε ≤ ‖z‖) :
    radMoll ε z = 0 := by
  unfold radMoll
  have hge : 1 ≤ ‖ε⁻¹ • z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε]
    exact (le_inv_mul_iff₀ hε).mpr (by linarith)
  rw [radBumpRaw_eq_zero_of_norm_ge hge, mul_zero]

lemma hasCompactSupport_radMoll {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (radMoll (d := d) ε) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂᵈ) ε) fun z hz ↦ by
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    exact hz (radMoll_eq_zero_of_norm_ge hε (le_of_not_ge hlt))

lemma radMoll_smul_unit (ε : ℝ) {u : ℂ} (hu : ‖u‖ = 1) (z : ℂᵈ) :
    radMoll ε (u • z) = radMoll ε z := by
  unfold radMoll
  rw [smul_comm, radBumpRaw_smul_unit hu]

lemma radMoll_neg (ε : ℝ) (z : ℂᵈ) : radMoll ε (-z) = radMoll ε z := by
  have h := radMoll_smul_unit ε (u := (-1 : ℂ)) (by simp) z
  simpa using h

lemma integral_radMoll {ε : ℝ} (hε : 0 < ε) : (∫ z : ℂᵈ, radMoll ε z) = 1 := by
  unfold radMoll
  rw [MeasureTheory.integral_const_mul,
    Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure ℂᵈ)) (radBumpRaw (d := d)) ε⁻¹
      (hR := inv_nonneg.mpr hε.le),
    inv_pow, inv_inv, smul_eq_mul, finrank_real_complex_euclideanSpace]
  change (ε ^ (2 * d) * radBumpMass d)⁻¹ * (ε ^ (2 * d) * radBumpMass d) = 1
  exact inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ hε.ne') (radBumpMass_pos d).ne')

lemma integrable_radMoll {ε : ℝ} (hε : 0 < ε) : Integrable (radMoll (d := d) ε) volume :=
  (contDiff_radMoll ε).continuous.integrable_of_hasCompactSupport (hasCompactSupport_radMoll hε)

/-- Radial mollification `mollify ε f = (radMoll ε) ⋆ f` of a function `f : ℂᵈ → ℂ`. -/
noncomputable def mollify (ε : ℝ) (f : ℂᵈ → ℂ) : ℂᵈ → ℂ :=
  MeasureTheory.convolution (radMoll ε) f (ContinuousLinearMap.lsmul ℝ ℝ) volume

lemma mollify_apply_sub (ε : ℝ) (f : ℂᵈ → ℂ) (z : ℂᵈ) :
    mollify ε f z = ∫ w : ℂᵈ, (radMoll ε w : ℂ) * f (z - w) := by
  unfold mollify
  rw [MeasureTheory.convolution_def]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  simp [Complex.real_smul]

lemma mollify_apply (ε : ℝ) (f : ℂᵈ → ℂ) (z : ℂᵈ) :
    mollify ε f z = ∫ w : ℂᵈ, (radMoll ε (z - w) : ℂ) * f w := by
  unfold mollify
  rw [MeasureTheory.convolution_eq_swap]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  simp [Complex.real_smul]

lemma mollify_eq_zero_of_norm_ge {ε R : ℝ} (hε : 0 < ε) {f : ℂᵈ → ℂ}
    (hf : ∀ w : ℂᵈ, R ≤ ‖w‖ → f w = 0) {z : ℂᵈ} (hz : R + ε ≤ ‖z‖) :
    mollify ε f z = 0 := by
  rw [mollify_apply]
  refine MeasureTheory.integral_eq_zero_of_ae (Eventually.of_forall fun w ↦ ?_)
  by_cases hw : R ≤ ‖w‖
  · simp [hf w hw]
  · have hzw : ε ≤ ‖z - w‖ := by
      have h1 := norm_sub_norm_le z w
      linarith
    simp [radMoll_eq_zero_of_norm_ge hε hzw]

lemma hasCompactSupport_mollify {ε : ℝ} (hε : 0 < ε) {f : ℂᵈ → ℂ} (hf_cs : HasCompactSupport f) :
    HasCompactSupport (mollify ε f) := by
  obtain ⟨R, hR⟩ := hf_cs.isCompact.isBounded.subset_closedBall (0 : ℂᵈ)
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂᵈ) (R + 1 + ε))
    fun z hz ↦ ?_
  rw [mem_closedBall_zero_iff]
  by_contra hlt
  refine hz (mollify_eq_zero_of_norm_ge hε (R := R + 1) ?_ (le_of_not_ge hlt))
  intro w hw
  by_contra hne
  have hmem := hR (subset_tsupport f hne)
  rw [mem_closedBall_zero_iff] at hmem
  linarith

lemma contDiff_mollify {ε : ℝ} (hε : 0 < ε) {f : ℂᵈ → ℂ} (hf : LocallyIntegrable f volume) :
    ContDiff ℝ (⊤ : ℕ∞) (mollify ε f) :=
  (hasCompactSupport_radMoll hε).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (contDiff_radMoll ε) hf

lemma fderiv_mollify_apply {ε : ℝ} (hε : 0 < ε) {f : ℂᵈ → ℂ} (hf : LocallyIntegrable f volume)
    (z v : ℂᵈ) :
    fderiv ℝ (mollify ε f) z v =
      ∫ w : ℂᵈ, (fderiv ℝ (radMoll ε) (z - w) v : ℂ) * f w := by
  have hdiff_m : DifferentiableAt ℝ (mollify ε f) z :=
    ((contDiff_mollify hε hf).differentiable (by simp)).differentiableAt
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • v) v (0 : ℝ) := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    simpa using h1
  have hd_lhs : HasDerivAt (fun t : ℝ ↦ mollify ε f (z + t • v))
      (fderiv ℝ (mollify ε f) z v) (0 : ℝ) := by
    have hdiff_m' : HasFDerivAt (mollify ε f) (fderiv ℝ (mollify ε f) z) (z + (0 : ℝ) • v) := by
      simpa using hdiff_m.hasFDerivAt
    simpa [Function.comp_def] using hdiff_m'.comp_hasDerivAt (0 : ℝ) hline
  let F : ℝ → ℂᵈ → ℂ := fun t w ↦ (radMoll ε (z + t • v - w) : ℂ) * f w
  let F' : ℝ → ℂᵈ → ℂ := fun t w ↦ (fderiv ℝ (radMoll ε) (z + t • v - w) v : ℂ) * f w
  obtain ⟨M, hM⟩ := ((contDiff_radMoll (d := d) ε).continuous_fderiv
    (by simp)).bounded_above_of_compact_support ((hasCompactSupport_radMoll hε).fderiv ℝ)
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  let R : ℝ := ε + ‖v‖ + 1
  let bound : ℂᵈ → ℝ := Set.indicator (closedBall z R) (fun w ↦ M * ‖v‖ * ‖f w‖)
  have hbound_int : Integrable bound volume :=
    (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
      (((hf.integrableOn_isCompact (isCompact_closedBall z R)).norm).const_mul (M * ‖v‖))
  have hF_meas : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) volume :=
    Eventually.of_forall fun t ↦
      (Complex.continuous_ofReal.comp ((contDiff_radMoll ε).continuous.comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hF_int : Integrable (F 0) volume := by
    have hcont : Continuous (fun w : ℂᵈ ↦ (radMoll ε (z + (0 : ℝ) • v - w) : ℂ)) :=
      Complex.continuous_ofReal.comp ((contDiff_radMoll ε).continuous.comp
        (continuous_const.sub continuous_id))
    have hcs : HasCompactSupport (fun w : ℂᵈ ↦ (radMoll ε (z + (0 : ℝ) • v - w) : ℂ)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z ε) fun w hw ↦ by
        rw [mem_closedBall_iff_norm]
        by_contra hlt
        have hge : ε ≤ ‖z - w‖ := by rw [norm_sub_rev]; linarith
        exact hw (by simp [radMoll_eq_zero_of_norm_ge hε hge])
    exact hf.integrable_smul_left_of_hasCompactSupport hcont hcs
  have hF'_meas : AEStronglyMeasurable (F' 0) volume :=
    (Complex.continuous_ofReal.comp (((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
      ((contDiff_radMoll ε).continuous_fderiv (by simp))).comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable.mul hf.aestronglyMeasurable
  have h_bound : ∀ᵐ w : ℂᵈ ∂volume, ∀ t ∈ ball (0 : ℝ) 1, ‖F' t w‖ ≤ bound w := by
    refine Eventually.of_forall fun w t ht ↦ ?_
    have ht_lt : ‖t‖ < 1 := mem_ball_zero_iff.mp ht
    dsimp only [bound, F']
    by_cases hw : w ∈ closedBall z R
    · rw [Set.indicator_of_mem hw, norm_mul, Complex.norm_real]
      have h1 : ‖fderiv ℝ (radMoll ε) (z + t • v - w) v‖ ≤ M * ‖v‖ :=
        ((fderiv ℝ (radMoll ε) (z + t • v - w)).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg v))
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    · rw [Set.indicator_of_notMem hw]
      have hgt_R : R < ‖w - z‖ := by
        rw [mem_closedBall_iff_norm, not_le] at hw; exact hw
      have hgt_ε : ε < ‖z + t • v - w‖ := by
        have htri : ‖w - z‖ ≤ ‖z + t • v - w‖ + ‖t • v‖ := by
          have h1 := norm_add_le (w - z - t • v) (t • v)
          have h2 : w - z - t • v = -(z + t • v - w) := by abel
          have h3 : w - z - t • v + t • v = w - z := by abel
          rw [h3, h2, norm_neg] at h1
          exact h1
        have htv : ‖t • v‖ ≤ ‖v‖ := by
          rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg v) ht_lt.le
        dsimp only [R] at hgt_R; linarith
      have hev : radMoll (d := d) ε =ᶠ[𝓝 (z + t • v - w)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_ball.mem_nhds
            (mem_ball_self (by linarith : 0 < ‖z + t • v - w‖ - ε))] with u hu
        have hd := mem_ball_iff_norm.mp hu
        have hge : ε ≤ ‖u‖ := by
          have h1 := norm_sub_norm_le (z + t • v - w) u
          rw [norm_sub_rev (z + t • v - w) u] at h1
          linarith
        exact radMoll_eq_zero_of_norm_ge hε hge
      have hfd0 : fderiv ℝ (radMoll ε) (z + t • v - w) = 0 := by
        rw [hev.fderiv_eq]; exact fderiv_const_apply 0
      simp [hfd0]
  have h_diff : ∀ᵐ w : ℂᵈ ∂volume, ∀ t ∈ ball (0 : ℝ) 1, HasDerivAt (F · w) (F' t w) t := by
    refine Eventually.of_forall fun w t _ ↦ ?_
    have hline_t : HasDerivAt (fun s : ℝ ↦ z + s • v - w) v t := by
      have h1 := (((hasDerivAt_id t).smul_const v).const_add z).sub_const w
      simpa using h1
    have hrad_d : DifferentiableAt ℝ (radMoll (d := d) ε) (z + t • v - w) :=
      ((contDiff_radMoll ε).differentiable (by simp)).differentiableAt
    have hcomp_r : HasDerivAt (fun s : ℝ ↦ radMoll ε (z + s • v - w))
        (fderiv ℝ (radMoll ε) (z + t • v - w) v) t := by
      simpa [Function.comp_def] using hrad_d.hasFDerivAt.comp_hasDerivAt t hline_t
    have hcomp_c : HasDerivAt (fun s : ℝ ↦ (radMoll ε (z + s • v - w) : ℂ))
        (fderiv ℝ (radMoll ε) (z + t • v - w) v : ℂ) t := by
      simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hcomp_r
    exact hcomp_c.mul_const (f w)
  have hd_rhs := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  have hfeq : (fun t : ℝ ↦ ∫ w : ℂᵈ, F t w) = fun t : ℝ ↦ mollify ε f (z + t • v) := by
    ext t; exact (mollify_apply ε f (z + t • v)).symm
  rw [hfeq] at hd_rhs
  have huniq := hd_lhs.unique hd_rhs
  simpa [F'] using huniq

private lemma fderiv_radMoll_ofReal (ε : ℝ) (z v : ℂᵈ) :
    fderiv ℝ (fun u : ℂᵈ ↦ (radMoll ε u : ℂ)) z v = (fderiv ℝ (radMoll ε) z v : ℂ) := by
  have hdiff : DifferentiableAt ℝ (radMoll (d := d) ε) z :=
    ((contDiff_radMoll ε).differentiable (by simp)).differentiableAt
  have h1 := (Complex.ofRealCLM.hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv
  exact congrArg (fun L : ℂᵈ →L[ℝ] ℂ ↦ L v) h1

private lemma integrable_fderiv_radMoll_mul {ε : ℝ} (hε : 0 < ε) {f : ℂᵈ → ℂ}
    (hf : LocallyIntegrable f volume) (z v : ℂᵈ) :
    Integrable (fun w : ℂᵈ ↦ (fderiv ℝ (radMoll ε) (z - w) v : ℂ) * f w) volume := by
  have hcont : Continuous (fun w : ℂᵈ ↦ (fderiv ℝ (radMoll ε) (z - w) v : ℂ)) :=
    Complex.continuous_ofReal.comp
      (((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
        ((contDiff_radMoll ε).continuous_fderiv (by simp))).comp
        (continuous_const.sub continuous_id))
  have hcs : HasCompactSupport (fun w : ℂᵈ ↦ (fderiv ℝ (radMoll ε) (z - w) v : ℂ)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall z (ε + 1)) fun w hw ↦ ?_
    rw [mem_closedBall_iff_norm]
    by_contra hlt
    have hgt : ε < ‖z - w‖ := by rw [norm_sub_rev]; linarith
    have hev : radMoll (d := d) ε =ᶠ[𝓝 (z - w)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by linarith : 0 < ‖z - w‖ - ε))]
        with u hu
      have hd : ‖u - (z - w)‖ < ‖z - w‖ - ε := mem_ball_iff_norm.mp hu
      have hge : ε ≤ ‖u‖ := by
        have h1 := norm_sub_norm_le (z - w) u
        rw [norm_sub_rev (z - w) u] at h1
        linarith
      exact radMoll_eq_zero_of_norm_ge hε hge
    have hfd0 : fderiv ℝ (radMoll ε) (z - w) = 0 := by
      rw [hev.fderiv_eq]; exact fderiv_const_apply 0
    exact hw (by simp [hfd0])
  exact hf.integrable_smul_left_of_hasCompactSupport hcont hcs

lemma wirtingerZBar_mollify {ε : ℝ} (hε : 0 < ε) {f : ℂᵈ → ℂ} (hf : LocallyIntegrable f volume)
    (j : Fin d) (z : ℂᵈ) :
    wirtingerZBar j (mollify ε f) z =
      ∫ w : ℂᵈ, wirtingerZBar j (fun u ↦ (radMoll ε u : ℂ)) (z - w) * f w := by
  unfold wirtingerZBar
  rw [fderiv_mollify_apply hε hf z (stdBasis j), fderiv_mollify_apply hε hf z (stdIBasis j)]
  have h1 := integrable_fderiv_radMoll_mul hε hf z (stdBasis j)
  have h2 := (integrable_fderiv_radMoll_mul hε hf z (stdIBasis j)).const_mul Complex.I
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_add h1 h2, div_eq_inv_mul,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [fderiv_radMoll_ofReal, fderiv_radMoll_ofReal]
  ring

lemma wirtingerZ_mollify {ε : ℝ} (hε : 0 < ε) {f : ℂᵈ → ℂ} (hf : LocallyIntegrable f volume)
    (j : Fin d) (z : ℂᵈ) :
    wirtingerZ j (mollify ε f) z =
      ∫ w : ℂᵈ, wirtingerZ j (fun u ↦ (radMoll ε u : ℂ)) (z - w) * f w := by
  unfold wirtingerZ
  rw [fderiv_mollify_apply hε hf z (stdBasis j), fderiv_mollify_apply hε hf z (stdIBasis j)]
  have h1 := integrable_fderiv_radMoll_mul hε hf z (stdBasis j)
  have h2 := (integrable_fderiv_radMoll_mul hε hf z (stdIBasis j)).const_mul Complex.I
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_sub h1 h2, div_eq_inv_mul,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [fderiv_radMoll_ofReal, fderiv_radMoll_ofReal]
  ring

private lemma fderiv_radMoll_sub_apply (ε : ℝ) (z w v : ℂᵈ) :
    fderiv ℝ (fun u : ℂᵈ ↦ (radMoll ε (z - u) : ℂ)) w v =
      -fderiv ℝ (fun u : ℂᵈ ↦ (radMoll ε u : ℂ)) (z - w) v := by
  have hdiff : DifferentiableAt ℝ (fun u : ℂᵈ ↦ (radMoll ε u : ℂ)) (z - w) :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_radMoll ε)).differentiable
      (by simp)).differentiableAt
  have hsub : HasFDerivAt (fun u : ℂᵈ ↦ z - u) (-ContinuousLinearMap.id ℝ ℂᵈ) w :=
    (hasFDerivAt_id (𝕜 := ℝ) w).const_sub z
  have hcomp : fderiv ℝ (fun u : ℂᵈ ↦ (radMoll ε (z - u) : ℂ)) w =
      (fderiv ℝ (fun u : ℂᵈ ↦ (radMoll ε u : ℂ)) (z - w)).comp
        (-ContinuousLinearMap.id ℝ ℂᵈ) :=
    (hdiff.hasFDerivAt.comp w hsub).fderiv
  rw [hcomp]
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply, map_neg]

lemma wirtingerZBar_radMoll_sub (ε : ℝ) (j : Fin d) (z w : ℂᵈ) :
    wirtingerZBar j (fun u : ℂᵈ ↦ (radMoll ε (z - u) : ℂ)) w =
      -wirtingerZBar j (fun u : ℂᵈ ↦ (radMoll ε u : ℂ)) (z - w) := by
  unfold wirtingerZBar
  rw [fderiv_radMoll_sub_apply, fderiv_radMoll_sub_apply]
  ring

lemma wirtingerZ_radMoll_sub (ε : ℝ) (j : Fin d) (z w : ℂᵈ) :
    wirtingerZ j (fun u : ℂᵈ ↦ (radMoll ε (z - u) : ℂ)) w =
      -wirtingerZ j (fun u : ℂᵈ ↦ (radMoll ε u : ℂ)) (z - w) := by
  unfold wirtingerZ
  rw [fderiv_radMoll_sub_apply, fderiv_radMoll_sub_apply]
  ring

/-! ### 2. `L²` Young inequality and `L²` convergence of mollification -/

private lemma norm_sq_mollify_le_integral {ε : ℝ} (hε : 0 < ε) {f : ℂᵈ → ℂ}
    (hf : MemLp f 2 volume) (z : ℂᵈ) :
    ‖mollify ε f z‖ ^ 2 ≤ ∫ w : ℂᵈ, radMoll ε w * ‖f (z - w)‖ ^ 2 := by
  have hf_sub : MemLp (fun w : ℂᵈ ↦ f (z - w)) 2 volume := by
    have hmp : MeasurePreserving (fun w : ℂᵈ ↦ z - w) volume volume :=
      Measure.measurePreserving_sub_left volume z
    exact hf.comp_measurePreserving hmp
  have hsq_int : Integrable (fun w : ℂᵈ ↦ ‖f (z - w)‖ ^ 2) volume := hf_sub.norm.integrable_sq
  obtain ⟨M, hM⟩ := ((contDiff_radMoll (d := d) ε).continuous).bounded_above_of_compact_support
    (hasCompactSupport_radMoll hε)
  have hrad_bdd : ∀ w : ℂᵈ, radMoll ε w ≤ M := fun w ↦ by
    have := hM w
    rwa [Real.norm_eq_abs, abs_of_nonneg (radMoll_nonneg hε w)] at this
  have hM_nn : 0 ≤ M := le_trans (radMoll_nonneg hε 0) (hrad_bdd 0)
  have hprod_sq_int : Integrable (fun w : ℂᵈ ↦ radMoll ε w * ‖f (z - w)‖ ^ 2) volume := by
    refine hsq_int.const_mul M |>.mono'
      (((contDiff_radMoll ε).continuous.aestronglyMeasurable).mul
        (hf_sub.aestronglyMeasurable.norm.pow 2)) ?_
    refine Eventually.of_forall fun w ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (radMoll_nonneg hε w) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hrad_bdd w) (sq_nonneg _)
  have hprod_int : Integrable (fun w : ℂᵈ ↦ radMoll ε w * ‖f (z - w)‖) volume := by
    have hdom : Integrable (fun w : ℂᵈ ↦ radMoll ε w + radMoll ε w * ‖f (z - w)‖ ^ 2) volume :=
      (integrable_radMoll hε).add hprod_sq_int
    refine hdom.mono'
      (((contDiff_radMoll ε).continuous.aestronglyMeasurable).mul
        hf_sub.aestronglyMeasurable.norm) ?_
    refine Eventually.of_forall fun w ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (radMoll_nonneg hε w) (norm_nonneg _))]
    have h1 : ‖f (z - w)‖ ≤ 1 + ‖f (z - w)‖ ^ 2 := by nlinarith [norm_nonneg (f (z - w))]
    nlinarith [radMoll_nonneg hε w]
  have hnorm_le : ‖mollify ε f z‖ ≤ ∫ w : ℂᵈ, radMoll ε w * ‖f (z - w)‖ := by
    rw [mollify_apply_sub]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (radMoll_nonneg hε w)]
  have hcs : (∫ w : ℂᵈ, radMoll ε w * ‖f (z - w)‖) ^ 2 ≤
      (∫ w : ℂᵈ, radMoll ε w) * (∫ w : ℂᵈ, radMoll ε w * ‖f (z - w)‖ ^ 2) := by
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ w : ℂᵈ, radMoll ε w) +
        2 * t * (∫ w : ℂᵈ, radMoll ε w * ‖f (z - w)‖) +
        (∫ w : ℂᵈ, radMoll ε w * ‖f (z - w)‖ ^ 2) := by
      intro t
      have hnn : 0 ≤ ∫ w : ℂᵈ, radMoll ε w * (t + ‖f (z - w)‖) ^ 2 :=
        MeasureTheory.integral_nonneg fun w ↦ mul_nonneg (radMoll_nonneg hε w) (sq_nonneg _)
      have hexp : (fun w : ℂᵈ ↦ radMoll ε w * (t + ‖f (z - w)‖) ^ 2) =
          fun w : ℂᵈ ↦ (t ^ 2 * radMoll ε w + 2 * t * (radMoll ε w * ‖f (z - w)‖)) +
            radMoll ε w * ‖f (z - w)‖ ^ 2 := by
        ext w; ring
      have ha1 : Integrable (fun w : ℂᵈ ↦ t ^ 2 * radMoll ε w) volume :=
        (integrable_radMoll hε).const_mul (t ^ 2)
      have ha2 : Integrable (fun w : ℂᵈ ↦ 2 * t * (radMoll ε w * ‖f (z - w)‖)) volume :=
        hprod_int.const_mul (2 * t)
      have ha12 : Integrable (fun w : ℂᵈ ↦
          t ^ 2 * radMoll ε w + 2 * t * (radMoll ε w * ‖f (z - w)‖)) volume := ha1.add ha2
      rw [hexp, MeasureTheory.integral_add ha12 hprod_sq_int,
        MeasureTheory.integral_add ha1 ha2,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hnn
      exact hnn
    have h1 := hquad (-(∫ w : ℂᵈ, radMoll ε w * ‖f (z - w)‖))
    rw [integral_radMoll hε] at h1 ⊢
    nlinarith
  rw [integral_radMoll hε, one_mul] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs

/-- **Young `L²` contraction for radial mollification:** `mollify ε` maps `L²(ℂᵈ)` into `L²(ℂᵈ)`
with `‖mollify ε f‖_{L²}² ≤ ‖f‖_{L²}²`. -/
theorem memLp_mollify_and_integral_sq_le {ε : ℝ} (hε : 0 < ε) {f : ℂᵈ → ℂ}
    (hf : MemLp f 2 volume) :
    MemLp (mollify ε f) 2 volume ∧
      (∫ z : ℂᵈ, ‖mollify ε f z‖ ^ 2) ≤ ∫ z : ℂᵈ, ‖f z‖ ^ 2 := by
  have hf_loc : LocallyIntegrable f volume := hf.locallyIntegrable (by norm_num)
  have hm_cont : Continuous (mollify ε f) := (contDiff_mollify hε hf_loc).continuous
  have hsq_int : Integrable (fun z : ℂᵈ ↦ ‖f z‖ ^ 2) volume := hf.norm.integrable_sq
  have hprod_int : Integrable (fun p : ℂᵈ × ℂᵈ ↦ radMoll ε p.2 * ‖f (p.1 - p.2)‖ ^ 2)
      (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : ℂᵈ × ℂᵈ ↦ radMoll ε p.2 * ‖f (p.1 - p.2)‖ ^ 2)
        (volume.prod volume) := by
      have h1 : AEStronglyMeasurable (fun p : ℂᵈ × ℂᵈ ↦ radMoll ε p.2) (volume.prod volume) :=
        ((contDiff_radMoll ε).continuous.comp continuous_snd).aestronglyMeasurable
      have hmp_sub : MeasurePreserving (fun p : ℂᵈ × ℂᵈ ↦ (p.1 - p.2, p.2))
          (volume.prod volume) (volume.prod volume) :=
        measurePreserving_sub_prod volume volume
      have h2 : AEStronglyMeasurable (fun p : ℂᵈ × ℂᵈ ↦ ‖f (p.1 - p.2)‖ ^ 2)
          (volume.prod volume) := by
        have hbase : AEStronglyMeasurable (fun p : ℂᵈ × ℂᵈ ↦ ‖f p.1‖ ^ 2) (volume.prod volume) :=
          (hf.aestronglyMeasurable.norm.pow 2).comp_fst
        exact hbase.comp_measurePreserving hmp_sub
      exact h1.mul h2
    refine (integrable_prod_iff' hmeas).mpr ⟨Eventually.of_forall fun w ↦ ?_, ?_⟩
    · have hmp : MeasurePreserving (fun z : ℂᵈ ↦ z - w) volume volume :=
        measurePreserving_sub_right volume w
      have hsub_sq : Integrable (fun z : ℂᵈ ↦ ‖f (z - w)‖ ^ 2) volume :=
        (hf.comp_measurePreserving hmp).norm.integrable_sq
      exact hsub_sq.const_mul (radMoll ε w)
    · have heq : (fun w : ℂᵈ ↦ ∫ z : ℂᵈ, ‖radMoll ε w * ‖f (z - w)‖ ^ 2‖) =
          fun w : ℂᵈ ↦ radMoll ε w * ∫ z : ℂᵈ, ‖f z‖ ^ 2 := by
        ext w
        have hpt : (fun z : ℂᵈ ↦ ‖radMoll ε w * ‖f (z - w)‖ ^ 2‖) =
            fun z : ℂᵈ ↦ radMoll ε w * ‖f (z - w)‖ ^ 2 := by
          ext z
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (radMoll_nonneg hε w) (sq_nonneg _))]
        rw [hpt, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_sub_right_eq_self (fun z : ℂᵈ ↦ ‖f z‖ ^ 2) w]
      rw [heq]
      exact (integrable_radMoll hε).mul_const _
  have hRHS_eq : (∫ z : ℂᵈ, ∫ w : ℂᵈ, radMoll ε w * ‖f (z - w)‖ ^ 2) = ∫ z : ℂᵈ, ‖f z‖ ^ 2 := by
    rw [MeasureTheory.integral_integral_swap hprod_int]
    have hinner : (fun w : ℂᵈ ↦ ∫ z : ℂᵈ, radMoll ε w * ‖f (z - w)‖ ^ 2) =
        fun w : ℂᵈ ↦ radMoll ε w * ∫ z : ℂᵈ, ‖f z‖ ^ 2 := by
      ext w
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_sub_right_eq_self (fun z : ℂᵈ ↦ ‖f z‖ ^ 2) w]
    rw [hinner, MeasureTheory.integral_mul_const, integral_radMoll hε, one_mul]
  have hdom_int : Integrable (fun z : ℂᵈ ↦ ∫ w : ℂᵈ, radMoll ε w * ‖f (z - w)‖ ^ 2) volume :=
    hprod_int.integral_prod_left
  have hm_sq_int : Integrable (fun z : ℂᵈ ↦ ‖mollify ε f z‖ ^ 2) volume := by
    refine hdom_int.mono' (hm_cont.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact norm_sq_mollify_le_integral hε hf z
  have hm_memLp : MemLp (mollify ε f) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hm_cont.aestronglyMeasurable).mpr hm_sq_int
  have hle : (∫ z : ℂᵈ, ‖mollify ε f z‖ ^ 2) ≤ ∫ z : ℂᵈ, ‖f z‖ ^ 2 := by
    rw [← hRHS_eq]
    exact MeasureTheory.integral_mono hm_sq_int hdom_int (norm_sq_mollify_le_integral hε hf)
  exact ⟨hm_memLp, hle⟩

private lemma mollify_sub {ε : ℝ} (hε : 0 < ε) {f g : ℂᵈ → ℂ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (z : ℂᵈ) :
    mollify ε (fun w ↦ f w - g w) z = mollify ε f z - mollify ε g z := by
  have hint_fn : ∀ h : ℂᵈ → ℂ, MemLp h 2 volume →
      Integrable (fun w : ℂᵈ ↦ (radMoll ε w : ℂ) * h (z - w)) volume := by
    intro h hh
    have hh_sub : MemLp (fun w : ℂᵈ ↦ h (z - w)) 2 volume :=
      hh.comp_measurePreserving (Measure.measurePreserving_sub_left volume z)
    have hrad_l2 : MemLp (fun w : ℂᵈ ↦ (radMoll ε w : ℂ)) 2 volume :=
      (Complex.continuous_ofReal.comp (contDiff_radMoll ε).continuous).memLp_of_hasCompactSupport
        ((hasCompactSupport_radMoll hε).comp_left Complex.ofReal_zero)
    exact hrad_l2.integrable_mul hh_sub
  rw [mollify_apply_sub, mollify_apply_sub, mollify_apply_sub]
  have hpt : (fun w : ℂᵈ ↦ (radMoll ε w : ℂ) * (f (z - w) - g (z - w))) =
      fun w : ℂᵈ ↦ (radMoll ε w : ℂ) * f (z - w) - (radMoll ε w : ℂ) * g (z - w) := by
    ext w; ring
  rw [hpt, MeasureTheory.integral_sub (hint_fn f hf) (hint_fn g hg)]

/-- **`L²` convergence of radial mollification:** for every `f ∈ L²(ℂᵈ)`,
`∫ ‖mollify ε f z - f z‖² dz → 0` as `ε → 0⁺`. -/
theorem tendsto_integral_norm_sq_mollify_sub {f : ℂᵈ → ℂ} (hf : MemLp f 2 volume) :
    Tendsto (fun ε : ℝ ↦ ∫ z : ℂᵈ, ‖mollify ε f z - f z‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hη_pos : 0 < Real.sqrt (δ / 10) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨g, hg_cs, hfg_eLp, hg_cont, hg_memLp⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (ENNReal.ofReal_pos.mpr hη_pos).ne'
  have hfg_sq : (∫ z : ℂᵈ, ‖f z - g z‖ ^ 2) ≤ δ / 10 := by
    have h1 : (∫ z : ℂᵈ, ‖f z - g z‖ ^ 2) = (eLpNorm (f - g) 2 volume).toReal ^ 2 := by
      have hmem : MemLp (f - g) 2 volume := hf.sub hg_memLp
      rw [hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
      have hnn : 0 ≤ ∫ z : ℂᵈ, ‖(f - g) z‖ ^ (2 : ℝ) :=
        MeasureTheory.integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg _) _
      simp only [ENNReal.toReal_ofNat]
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_natCast,
        ← Real.rpow_mul hnn]
      norm_num
    rw [h1]
    have htoReal : (eLpNorm (f - g) 2 volume).toReal ≤ Real.sqrt (δ / 10) := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfg_eLp
      rwa [ENNReal.toReal_ofReal hη_pos.le] at this
    calc (eLpNorm (f - g) 2 volume).toReal ^ 2
        ≤ (Real.sqrt (δ / 10)) ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg htoReal 2
      _ = δ / 10 := Real.sq_sqrt (by positivity)
  obtain ⟨R, hR⟩ := hg_cs.isCompact.isBounded.subset_closedBall (0 : ℂᵈ)
  let R₁ : ℝ := max R 0 + 1
  have hR₁_pos : 0 < R₁ := by positivity
  let V : ℝ := (volume (closedBall (0 : ℂᵈ) (R₁ + 1))).toReal
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  have hηg_pos : 0 < Real.sqrt (δ / (10 * (V + 1))) := Real.sqrt_pos.mpr (by positivity)
  have hg_uc : UniformContinuous g := hg_cs.uniformContinuous_of_continuous hg_cont
  obtain ⟨r, hr_pos, hr_uc⟩ := Metric.uniformContinuous_iff.mp hg_uc _ hηg_pos
  have hIoo : Set.Ioo (0 : ℝ) (min 1 r) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (lt_min zero_lt_one hr_pos)
  filter_upwards [hIoo] with ε hε
  have hε_pos : 0 < ε := hε.1
  have hε_le1 : ε ≤ 1 := (lt_of_lt_of_le hε.2 (min_le_left _ _)).le
  have hε_ltr : ε < r := lt_of_lt_of_le hε.2 (min_le_right _ _)
  have hgg_pt : ∀ z : ℂᵈ, ‖mollify ε g z - g z‖ ≤ Real.sqrt (δ / (10 * (V + 1))) := by
    intro z
    have hsub : mollify ε g z - g z = ∫ w : ℂᵈ, (radMoll ε w : ℂ) * (g (z - w) - g z) := by
      rw [mollify_apply_sub]
      have hg_int : Integrable (fun w : ℂᵈ ↦ (radMoll ε w : ℂ) * g (z - w)) volume := by
        have hcont : Continuous (fun w : ℂᵈ ↦ (radMoll ε w : ℂ) * g (z - w)) :=
          (Complex.continuous_ofReal.comp (contDiff_radMoll ε).continuous).mul
            (hg_cont.comp (continuous_const.sub continuous_id))
        have hcs : HasCompactSupport (fun w : ℂᵈ ↦ (radMoll ε w : ℂ) * g (z - w)) :=
          HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_radMoll hε_pos).isCompact
            fun w hw ↦ by
              by_contra hnot
              exact hw (by simp [image_eq_zero_of_notMem_tsupport hnot])
        exact hcont.integrable_of_hasCompactSupport hcs
      have hconst_int : Integrable (fun w : ℂᵈ ↦ (radMoll ε w : ℂ) * g z) volume :=
        (Complex.ofRealCLM.integrable_comp (integrable_radMoll hε_pos)).mul_const (g z)
      have h1 : (∫ w : ℂᵈ, (radMoll ε w : ℂ) * g z) = g z := by
        have hof : (∫ w : ℂᵈ, (radMoll ε w : ℂ)) = (∫ w : ℂᵈ, radMoll ε w : ℝ) :=
          Complex.ofRealCLM.integral_comp_comm (integrable_radMoll hε_pos)
        rw [MeasureTheory.integral_mul_const, hof, integral_radMoll hε_pos,
          Complex.ofReal_one, one_mul]
      conv_lhs => rw [← h1]
      rw [← MeasureTheory.integral_sub hg_int hconst_int]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      dsimp only; ring
    rw [hsub]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    have hbd : ∀ w : ℂᵈ, ‖(radMoll ε w : ℂ) * (g (z - w) - g z)‖ ≤
        radMoll ε w * Real.sqrt (δ / (10 * (V + 1))) := by
      intro w
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (radMoll_nonneg hε_pos w)]
      by_cases hw : ε ≤ ‖w‖
      · rw [radMoll_eq_zero_of_norm_ge hε_pos hw, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ (radMoll_nonneg hε_pos w)
        have hdist : dist (z - w) z < r := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
          linarith
        rw [← dist_eq_norm]
        exact (hr_uc hdist).le
    have hnorm_int : Integrable (fun w : ℂᵈ ↦ ‖(radMoll ε w : ℂ) * (g (z - w) - g z)‖) volume := by
      have hcont : Continuous (fun w : ℂᵈ ↦ ‖(radMoll ε w : ℂ) * (g (z - w) - g z)‖) :=
        ((Complex.continuous_ofReal.comp (contDiff_radMoll ε).continuous).mul
          ((hg_cont.comp (continuous_const.sub continuous_id)).sub continuous_const)).norm
      have hcs : HasCompactSupport (fun w : ℂᵈ ↦ ‖(radMoll ε w : ℂ) * (g (z - w) - g z)‖) :=
        HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_radMoll hε_pos).isCompact
          fun w hw ↦ by
            by_contra hnot
            exact hw (by simp [image_eq_zero_of_notMem_tsupport hnot])
      exact hcont.integrable_of_hasCompactSupport hcs
    calc ∫ w : ℂᵈ, ‖(radMoll ε w : ℂ) * (g (z - w) - g z)‖
        ≤ ∫ w : ℂᵈ, radMoll ε w * Real.sqrt (δ / (10 * (V + 1))) :=
          MeasureTheory.integral_mono hnorm_int ((integrable_radMoll hε_pos).mul_const _) hbd
      _ = Real.sqrt (δ / (10 * (V + 1))) := by
          rw [MeasureTheory.integral_mul_const, integral_radMoll hε_pos, one_mul]
  have hgg_van : ∀ z : ℂᵈ, R₁ + 1 < ‖z‖ → mollify ε g z - g z = 0 := by
    intro z hz
    have hg0 : ∀ w : ℂᵈ, R₁ ≤ ‖w‖ → g w = 0 := fun w hw ↦ by
      by_contra hne
      have hmem := hR (subset_tsupport g hne)
      rw [mem_closedBall_zero_iff] at hmem
      linarith [le_max_left R 0]
    rw [mollify_eq_zero_of_norm_ge hε_pos hg0 (by linarith), hg0 z (by linarith), sub_self]
  have hgg_sq : (∫ z : ℂᵈ, ‖mollify ε g z - g z‖ ^ 2) ≤ δ / 10 := by
    have hmem_mg : MemLp (mollify ε g) 2 volume :=
      (memLp_mollify_and_integral_sq_le hε_pos hg_memLp).1
    have hint_gg : Integrable (fun z : ℂᵈ ↦ ‖mollify ε g z - g z‖ ^ 2) volume :=
      (hmem_mg.sub hg_memLp).norm.integrable_sq
    let B : Set ℂᵈ := closedBall (0 : ℂᵈ) (R₁ + 1)
    have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
    have hB_fin : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
    have hdom_B : Integrable (Set.indicator B (fun _ : ℂᵈ ↦ δ / (10 * (V + 1)))) volume :=
      (integrable_indicator_iff hB_meas).mpr
        (integrableOn_const (C := δ / (10 * (V + 1))) (hs := hB_fin))
    have hle_B : ∀ z : ℂᵈ, ‖mollify ε g z - g z‖ ^ 2 ≤
        Set.indicator B (fun _ : ℂᵈ ↦ δ / (10 * (V + 1))) z := by
      intro z
      by_cases hz : z ∈ B
      · rw [Set.indicator_of_mem hz]
        calc ‖mollify ε g z - g z‖ ^ 2
            ≤ (Real.sqrt (δ / (10 * (V + 1)))) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hgg_pt z) 2
          _ = δ / (10 * (V + 1)) := Real.sq_sqrt (by positivity)
      · rw [Set.indicator_of_notMem hz]
        have hgt : R₁ + 1 < ‖z‖ := by
          change z ∉ closedBall (0 : ℂᵈ) (R₁ + 1) at hz
          rw [mem_closedBall_zero_iff, not_le] at hz
          exact hz
        rw [hgg_van z hgt, norm_zero, sq, mul_zero]
    calc ∫ z : ℂᵈ, ‖mollify ε g z - g z‖ ^ 2
        ≤ ∫ z : ℂᵈ, Set.indicator B (fun _ : ℂᵈ ↦ δ / (10 * (V + 1))) z :=
          MeasureTheory.integral_mono hint_gg hdom_B hle_B
      _ = V * (δ / (10 * (V + 1))) := by
          rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, Measure.real]
      _ ≤ (V + 1) * (δ / (10 * (V + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = δ / 10 := by field_simp [show V + 1 ≠ 0 by positivity]
  have hmem_mf := (memLp_mollify_and_integral_sq_le hε_pos hf).1
  have hmem_mg := (memLp_mollify_and_integral_sq_le hε_pos hg_memLp).1
  have hmem_mfg := (memLp_mollify_and_integral_sq_le hε_pos (hf.sub hg_memLp))
  have htri : ∀ z : ℂᵈ, ‖mollify ε f z - f z‖ ^ 2 ≤
      3 * ‖mollify ε (fun w ↦ f w - g w) z‖ ^ 2 +
        3 * ‖mollify ε g z - g z‖ ^ 2 + 3 * ‖f z - g z‖ ^ 2 := by
    intro z
    have hdec : mollify ε f z - f z =
        mollify ε (fun w ↦ f w - g w) z + (mollify ε g z - g z) - (f z - g z) := by
      rw [mollify_sub hε_pos hf hg_memLp z]; ring
    have hn : ‖mollify ε f z - f z‖ ≤
        ‖mollify ε (fun w ↦ f w - g w) z‖ + ‖mollify ε g z - g z‖ + ‖f z - g z‖ := by
      rw [hdec]
      linarith [norm_sub_le (mollify ε (fun w ↦ f w - g w) z + (mollify ε g z - g z)) (f z - g z),
        norm_add_le (mollify ε (fun w ↦ f w - g w) z) (mollify ε g z - g z)]
    have hsq3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := fun a b c ↦ by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (hsq3 _ _ _)
  have hint1 : Integrable (fun z : ℂᵈ ↦ ‖mollify ε (fun w ↦ f w - g w) z‖ ^ 2) volume :=
    hmem_mfg.1.norm.integrable_sq
  have hint2 : Integrable (fun z : ℂᵈ ↦ ‖mollify ε g z - g z‖ ^ 2) volume :=
    (hmem_mg.sub hg_memLp).norm.integrable_sq
  have hint3 : Integrable (fun z : ℂᵈ ↦ ‖f z - g z‖ ^ 2) volume :=
    (hf.sub hg_memLp).norm.integrable_sq
  have hint_lhs : Integrable (fun z : ℂᵈ ↦ ‖mollify ε f z - f z‖ ^ 2) volume :=
    (hmem_mf.sub hf).norm.integrable_sq
  have hle_tot : (∫ z : ℂᵈ, ‖mollify ε f z - f z‖ ^ 2) ≤
      3 * (∫ z : ℂᵈ, ‖mollify ε (fun w ↦ f w - g w) z‖ ^ 2) +
        3 * (∫ z : ℂᵈ, ‖mollify ε g z - g z‖ ^ 2) +
        3 * (∫ z : ℂᵈ, ‖f z - g z‖ ^ 2) := by
    have ha1 : Integrable (fun z : ℂᵈ ↦ 3 * ‖mollify ε (fun w ↦ f w - g w) z‖ ^ 2) volume :=
      hint1.const_mul 3
    have ha2 : Integrable (fun z : ℂᵈ ↦ 3 * ‖mollify ε g z - g z‖ ^ 2) volume :=
      hint2.const_mul 3
    have ha3 : Integrable (fun z : ℂᵈ ↦ 3 * ‖f z - g z‖ ^ 2) volume :=
      hint3.const_mul 3
    have ha12 : Integrable (fun z : ℂᵈ ↦
        3 * ‖mollify ε (fun w ↦ f w - g w) z‖ ^ 2 + 3 * ‖mollify ε g z - g z‖ ^ 2) volume :=
      ha1.add ha2
    have hmono : (∫ z : ℂᵈ, ‖mollify ε f z - f z‖ ^ 2) ≤
        ∫ z : ℂᵈ, (3 * ‖mollify ε (fun w ↦ f w - g w) z‖ ^ 2 +
          3 * ‖mollify ε g z - g z‖ ^ 2) + 3 * ‖f z - g z‖ ^ 2 :=
      MeasureTheory.integral_mono hint_lhs (ha12.add ha3) htri
    rw [MeasureTheory.integral_add ha12 ha3, MeasureTheory.integral_add ha1 ha2,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul] at hmono
    exact hmono
  have hnn : 0 ≤ ∫ z : ℂᵈ, ‖mollify ε f z - f z‖ ^ 2 :=
    MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hyoung : (∫ z : ℂᵈ, ‖mollify ε (fun w ↦ f w - g w) z‖ ^ 2) ≤
      ∫ z : ℂᵈ, ‖f z - g z‖ ^ 2 := hmem_mfg.2
  linarith

/-! ### 3. Holomorphic mean value via rotation invariance and Weyl's lemma for `∂̄` -/

/-- Complex phase rotation `w ↦ e^{i θ} • w` as a real-linear isometry of `ℂᵈ`. -/
noncomputable def rotEquiv (θ : ℝ) : ℂᵈ ≃ₗᵢ[ℝ] ℂᵈ where
  toFun w := Complex.exp (θ * Complex.I) • w
  map_add' w₁ w₂ := smul_add _ _ _
  map_smul' r w := smul_comm _ _ _
  invFun w := Complex.exp (-(θ * Complex.I)) • w
  left_inv w := by
    dsimp only
    rw [smul_smul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]
  right_inv w := by
    dsimp only
    rw [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
  norm_map' w := by
    change ‖Complex.exp (θ * Complex.I) • w‖ = ‖w‖
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **Radial mean-value identity for entire functions on `ℂᵈ`:** for any radial nonnegative
integrable kernel `ρ : ℂᵈ → ℝ` that is rotation-invariant (`ρ (e^{i θ} • w) = ρ w`) and compactly
supported (or with `ρ • H(z₀ + ·)` integrable), `∫ w, ρ w • H (z₀ + w) = (∫ w, ρ w) • H z₀`. -/
theorem integral_radial_mul_of_differentiable {ρ : ℂᵈ → ℝ} (hρ_meas : Measurable ρ)
    (hρ_rot : ∀ (θ : ℝ) (w : ℂᵈ), ρ (Complex.exp (θ * Complex.I) • w) = ρ w)
    (hρ_cs : ∃ R : ℝ, ∀ w : ℂᵈ, R < ‖w‖ → ρ w = 0)
    (hρ_bdd : ∃ M : ℝ, ∀ w : ℂᵈ, |ρ w| ≤ M)
    {H : ℂᵈ → ℂ} (hH : Differentiable ℂ H) (z₀ : ℂᵈ) :
    (∫ w : ℂᵈ, (ρ w : ℂ) * H (z₀ + w)) = (∫ w : ℂᵈ, ρ w : ℝ) • H z₀ := by
  obtain ⟨R, hR⟩ := hρ_cs
  obtain ⟨M, hM⟩ := hρ_bdd
  let R₀ : ℝ := max R 0
  have hrot_eq : ∀ θ : ℝ,
      (∫ w : ℂᵈ, (ρ w : ℂ) * H (z₀ + w)) =
        ∫ w : ℂᵈ, (ρ w : ℂ) * H (z₀ + Complex.exp (θ * Complex.I) • w) := by
    intro θ
    have hmp : MeasurePreserving (rotEquiv (d := d) θ).toHomeomorph.toMeasurableEquiv
        volume volume :=
      (rotEquiv (d := d) θ).measurePreserving
    rw [← hmp.integral_comp']
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    change (ρ (Complex.exp (θ * Complex.I) • w) : ℂ) * H (z₀ + Complex.exp (θ * Complex.I) • w) = _
    rw [hρ_rot θ w]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let μθ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have havg : (∫ w : ℂᵈ, (ρ w : ℂ) * H (z₀ + w)) =
      (2 * Real.pi)⁻¹ •
        ∫ θ : ℝ, (∫ w : ℂᵈ, (ρ w : ℂ) * H (z₀ + Complex.exp (θ * Complex.I) • w)) ∂μθ := by
    have hconst : (∫ _θ : ℝ, (∫ w : ℂᵈ, (ρ w : ℂ) * H (z₀ + w)) ∂μθ) =
        (2 * Real.pi) • (∫ w : ℂᵈ, (ρ w : ℂ) * H (z₀ + w)) := by
      rw [MeasureTheory.integral_const]
      simp only [μθ, Measure.restrict_apply_univ, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal h2pi_pos.le]
    conv_lhs =>
      rw [← inv_smul_smul₀ h2pi_pos.ne' (∫ w : ℂᵈ, (ρ w : ℂ) * H (z₀ + w)), ← hconst]
    congr 1
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun θ ↦ hrot_eq θ)
  rw [havg]
  have hprod_int : Integrable (fun p : ℝ × ℂᵈ ↦
      (ρ p.2 : ℂ) * H (z₀ + Complex.exp ((p.1 : ℂ) * Complex.I) • p.2)) (μθ.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℂᵈ ↦
        (ρ p.2 : ℂ) * H (z₀ + Complex.exp ((p.1 : ℂ) * Complex.I) • p.2)) (μθ.prod volume) := by
      have h1 : AEStronglyMeasurable (fun p : ℝ × ℂᵈ ↦ (ρ p.2 : ℂ)) (μθ.prod volume) :=
        (Complex.continuous_ofReal.measurable.comp
          (hρ_meas.comp measurable_snd)).aestronglyMeasurable
      have h2 : Continuous (fun p : ℝ × ℂᵈ ↦
          H (z₀ + Complex.exp ((p.1 : ℂ) * Complex.I) • p.2)) :=
        hH.continuous.comp (continuous_const.add
          ((Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).smul
            continuous_snd))
      exact h1.mul h2.aestronglyMeasurable
    obtain ⟨B, hB⟩ :=
      (isCompact_closedBall z₀ R₀).exists_bound_of_continuousOn hH.continuous.continuousOn
    have hdom : Integrable (fun p : ℝ × ℂᵈ ↦
        Set.indicator (Set.univ ×ˢ closedBall (0 : ℂᵈ) R₀) (fun _ ↦ M * B) p) (μθ.prod volume) := by
      have hfin : (μθ.prod volume) (Set.univ ×ˢ closedBall (0 : ℂᵈ) R₀) ≠ ⊤ := by
        rw [Measure.prod_prod]
        refine ENNReal.mul_ne_top ?_ measure_closedBall_lt_top.ne
        simp only [μθ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
        exact ENNReal.ofReal_ne_top
      exact (integrable_indicator_iff
        (MeasurableSet.univ.prod isClosed_closedBall.measurableSet)).mpr
        (integrableOn_const (C := M * B) (hs := hfin))
    refine hdom.mono' hmeas (Eventually.of_forall fun p ↦ ?_)
    rcases p with ⟨θ, w⟩
    by_cases hw : w ∈ closedBall (0 : ℂᵈ) R₀
    · rw [Set.indicator_of_mem (Set.mk_mem_prod (mem_univ _) hw),
        norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hmem : z₀ + Complex.exp ((θ : ℂ) * Complex.I) • w ∈ closedBall z₀ R₀ := by
        rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul,
          Complex.norm_exp_ofReal_mul_I, one_mul]
        exact mem_closedBall_zero_iff.mp hw
      have hMnn : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
      exact mul_le_mul (hM w) (hB _ hmem) (norm_nonneg _) hMnn
    · rw [Set.indicator_of_notMem (by simp [hw])]
      have hgt : R < ‖w‖ := by
        rw [mem_closedBall_zero_iff, not_le] at hw
        exact lt_of_le_of_lt (le_max_left R 0) hw
      simp [hR w hgt]
  rw [MeasureTheory.integral_integral_swap hprod_int]
  have hinner : ∀ w : ℂᵈ,
      (∫ θ : ℝ, (ρ w : ℂ) * H (z₀ + Complex.exp ((θ : ℂ) * Complex.I) • w) ∂μθ) =
        (2 * Real.pi : ℝ) • ((ρ w : ℂ) * H z₀) := by
    intro w
    rw [MeasureTheory.integral_const_mul]
    have hcirc : (2 * Real.pi)⁻¹ •
        (∫ θ : ℝ, H (z₀ + Complex.exp ((θ : ℂ) * Complex.I) • w) ∂μθ) = H z₀ := by
      have hslice : Differentiable ℂ (fun ζ : ℂ ↦ H (z₀ + ζ • w)) :=
        hH.comp ((differentiable_const z₀).add (differentiable_id.smul_const w))
      have hmv := hslice.diffContOnCl (s := ball (0 : ℂ) |(1 : ℝ)|) |>.circleAverage
      rw [Real.circleAverage_def, intervalIntegral.integral_of_le h2pi_pos.le] at hmv
      simpa [μθ, circleMap] using hmv
    have hmul := congrArg (fun c : ℂ ↦ (2 * Real.pi : ℝ) • c) hcirc
    rw [smul_inv_smul₀ h2pi_pos.ne'] at hmul
    rw [hmul, mul_smul_comm]
  simp_rw [hinner, MeasureTheory.integral_smul, inv_smul_smul₀ h2pi_pos.ne']
  have hρ_int : Integrable ρ volume := by
    have hdom : Integrable (Set.indicator (closedBall (0 : ℂᵈ) R₀) (fun _ : ℂᵈ ↦ M)) volume :=
      (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
        (integrableOn_const (C := M) (hs := measure_closedBall_lt_top.ne))
    refine hdom.mono' hρ_meas.aestronglyMeasurable (Eventually.of_forall fun w ↦ ?_)
    by_cases hw : w ∈ closedBall (0 : ℂᵈ) R₀
    · rw [Set.indicator_of_mem hw, Real.norm_eq_abs]; exact hM w
    · rw [Set.indicator_of_notMem hw]
      have hgt : R < ‖w‖ := by
        rw [mem_closedBall_zero_iff, not_le] at hw
        exact lt_of_le_of_lt (le_max_left R 0) hw
      simp [hR w hgt]
  have hof : (∫ w : ℂᵈ, (ρ w : ℂ)) = (∫ w : ℂᵈ, ρ w : ℝ) :=
    Complex.ofRealCLM.integral_comp_comm hρ_int
  rw [MeasureTheory.integral_mul_const, hof, Complex.real_smul]

/-- **Mean-value invariance of entire functions under radial mollification:**
`mollify ε H = H` for every `Differentiable ℂ H` and `ε > 0`. -/
theorem mollify_eq_self_of_differentiable {H : ℂᵈ → ℂ} (hH : Differentiable ℂ H)
    {ε : ℝ} (hε : 0 < ε) :
    mollify ε H = H := by
  ext z₀
  rw [mollify_apply_sub]
  have hneg : (∫ w : ℂᵈ, (radMoll ε w : ℂ) * H (z₀ - w)) =
      ∫ w : ℂᵈ, (radMoll ε w : ℂ) * H (z₀ + w) := by
    rw [← MeasureTheory.integral_neg_eq_self (fun w : ℂᵈ ↦ (radMoll ε w : ℂ) * H (z₀ + w))]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [radMoll_neg, sub_eq_add_neg]
  rw [hneg]
  obtain ⟨M, hM⟩ := ((contDiff_radMoll (d := d) ε).continuous).bounded_above_of_compact_support
    (hasCompactSupport_radMoll hε)
  have hmv := integral_radial_mul_of_differentiable
    (contDiff_radMoll ε).continuous.measurable
    (fun θ w ↦ radMoll_smul_unit ε (Complex.norm_exp_ofReal_mul_I θ) w)
    ⟨ε, fun w hw ↦ radMoll_eq_zero_of_norm_ge hε hw.le⟩
    ⟨M, fun w ↦ by simpa [Real.norm_eq_abs] using hM w⟩
    hH z₀
  rw [hmv, integral_radMoll hε, one_smul]

/-- **Volume mean-value identity on closed balls for entire functions on `ℂᵈ`:**
`∫ w in closedBall z₀ r, H w = (volume.real (closedBall 0 r)) • H z₀`. -/
theorem integral_closedBall_eq_volume_mul_of_differentiable {H : ℂᵈ → ℂ} (hH : Differentiable ℂ H)
    (z₀ : ℂᵈ) {r : ℝ} (_hr : 0 ≤ r) :
    (∫ w in closedBall z₀ r, H w) = (volume.real (closedBall (0 : ℂᵈ) r)) • H z₀ := by
  let ρ : ℂᵈ → ℝ := Set.indicator (closedBall (0 : ℂᵈ) r) (fun _ ↦ (1 : ℝ))
  have hmv := integral_radial_mul_of_differentiable (ρ := ρ)
    (measurable_const.indicator isClosed_closedBall.measurableSet)
    (fun θ w ↦ by
      simp only [ρ, Set.indicator, mem_closedBall_zero_iff, norm_smul,
        Complex.norm_exp_ofReal_mul_I, one_mul])
    ⟨r, fun w hw ↦ Set.indicator_of_notMem (by rw [mem_closedBall_zero_iff, not_le]; exact hw) _⟩
    ⟨1, fun w ↦ by
      by_cases hw : w ∈ closedBall (0 : ℂᵈ) r
      · simp [ρ, hw]
      · simp [ρ, hw]⟩
    hH z₀
  have hLHS : (∫ w in closedBall z₀ r, H w) = ∫ w : ℂᵈ, (ρ w : ℂ) * H (z₀ + w) := by
    rw [← MeasureTheory.integral_indicator isClosed_closedBall.measurableSet,
      ← MeasureTheory.integral_add_left_eq_self _ z₀]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    by_cases hw : w ∈ closedBall (0 : ℂᵈ) r
    · have hw' : z₀ + w ∈ closedBall z₀ r := by
        simpa [mem_closedBall_iff_norm] using mem_closedBall_zero_iff.mp hw
      simp [ρ, hw, hw']
    · have hw' : z₀ + w ∉ closedBall z₀ r := by
        simpa [mem_closedBall_iff_norm] using hw
      simp [ρ, hw, hw']
  have hRHS : (∫ w : ℂᵈ, ρ w) = volume.real (closedBall (0 : ℂᵈ) r) :=
    integral_indicator_one isClosed_closedBall.measurableSet
  rw [hLHS, hmv, hRHS]

/-- **Pointwise-by-`L²` bound on balls for entire functions on `ℂᵈ`:**
`‖H z₀‖² ≤ (volume.real (closedBall 0 r))⁻¹ * ∫ w in closedBall z₀ r, ‖H w‖²`. -/
theorem norm_sq_le_div_volume_closedBall_integral_sq_of_differentiable {H : ℂᵈ → ℂ}
    (hH : Differentiable ℂ H) (z₀ : ℂᵈ) {r : ℝ} (hr : 0 < r) :
    ‖H z₀‖ ^ 2 ≤ (volume.real (closedBall (0 : ℂᵈ) r))⁻¹ *
      ∫ w in closedBall z₀ r, ‖H w‖ ^ 2 := by
  let B : Set ℂᵈ := closedBall z₀ r
  have hV_pos : 0 < volume.real (closedBall (0 : ℂᵈ) r) := by
    rw [Measure.real]
    exact ENNReal.toReal_pos
      (lt_of_lt_of_le (isOpen_ball.measure_pos volume ⟨0, mem_ball_self hr⟩)
        (measure_mono ball_subset_closedBall)).ne'
      measure_closedBall_lt_top.ne
  have hV_eq : volume.real B = volume.real (closedBall (0 : ℂᵈ) r) := by
    rw [Measure.real, Measure.real]
    have hmeas : volume B = volume (closedBall (0 : ℂᵈ) r) := by
      have hpre : B = (fun w : ℂᵈ ↦ w - z₀) ⁻¹' closedBall (0 : ℂᵈ) r := by
        ext x
        simp only [B, mem_preimage, mem_closedBall_iff_norm, sub_zero]
      rw [hpre]
      exact (measurePreserving_sub_right volume z₀).measure_preimage
        isClosed_closedBall.measurableSet.nullMeasurableSet
    rw [hmeas]
  have hmv := integral_closedBall_eq_volume_mul_of_differentiable hH z₀ hr.le
  have hnorm : volume.real (closedBall (0 : ℂᵈ) r) * ‖H z₀‖ ≤ ∫ w in B, ‖H w‖ := by
    have h1 := congrArg norm hmv
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hV_pos] at h1
    rw [← h1]
    exact MeasureTheory.norm_integral_le_integral_norm _
  have hint_sq : IntegrableOn (fun w : ℂᵈ ↦ ‖H w‖ ^ 2) B volume :=
    (hH.continuous.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall z₀ r)
  have hint_1 : IntegrableOn (fun _ : ℂᵈ ↦ (1 : ℝ)) B volume :=
    integrableOn_const (C := (1 : ℝ)) (hs := measure_closedBall_lt_top.ne)
  have hint_n : IntegrableOn (fun w : ℂᵈ ↦ ‖H w‖) B volume :=
    hH.continuous.norm.continuousOn.integrableOn_compact (isCompact_closedBall z₀ r)
  have hcs : (∫ w in B, ‖H w‖) ^ 2 ≤ volume.real B * (∫ w in B, ‖H w‖ ^ 2) := by
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ _w in B, (1 : ℝ)) +
        2 * t * (∫ w in B, ‖H w‖) + (∫ w in B, ‖H w‖ ^ 2) := by
      intro t
      have hnn : 0 ≤ ∫ w in B, (t + ‖H w‖) ^ 2 :=
        MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : (fun w : ℂᵈ ↦ (t + ‖H w‖) ^ 2) =
          fun w : ℂᵈ ↦ (t ^ 2 * (1 : ℝ) + 2 * t * ‖H w‖) + ‖H w‖ ^ 2 := by
        ext w; ring
      have ha1 : IntegrableOn (fun _ : ℂᵈ ↦ t ^ 2 * (1 : ℝ)) B volume := hint_1.const_mul (t ^ 2)
      have ha2 : IntegrableOn (fun w : ℂᵈ ↦ 2 * t * ‖H w‖) B volume := hint_n.const_mul (2 * t)
      have ha12 : IntegrableOn (fun w : ℂᵈ ↦ t ^ 2 * (1 : ℝ) + 2 * t * ‖H w‖) B volume :=
        ha1.add ha2
      rw [hexp, MeasureTheory.integral_add ha12 hint_sq,
        MeasureTheory.integral_add ha1 ha2,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hnn
      exact hnn
    have h1 := hquad (-(∫ w in B, ‖H w‖) / volume.real B)
    have hV_B_pos : 0 < volume.real B := hV_eq ▸ hV_pos
    have hI1 : (∫ _w in B, (1 : ℝ)) = volume.real B := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
    rw [hI1] at h1
    have hne : volume.real B ≠ 0 := hV_B_pos.ne'
    have hmul := mul_nonneg hV_B_pos.le h1
    have halg : volume.real B *
        ((-(∫ w in B, ‖H w‖) / volume.real B) ^ 2 * volume.real B +
          2 * (-(∫ w in B, ‖H w‖) / volume.real B) * (∫ w in B, ‖H w‖) +
          (∫ w in B, ‖H w‖ ^ 2)) =
        volume.real B * (∫ w in B, ‖H w‖ ^ 2) - (∫ w in B, ‖H w‖) ^ 2 := by
      field_simp [hne]; ring
    linarith
  rw [hV_eq] at hcs
  have hsq : (volume.real (closedBall (0 : ℂᵈ) r) * ‖H z₀‖) ^ 2 ≤
      volume.real (closedBall (0 : ℂᵈ) r) * (∫ w in B, ‖H w‖ ^ 2) :=
    (pow_le_pow_left₀ (mul_nonneg hV_pos.le (norm_nonneg _)) hnorm 2).trans hcs
  rw [mul_pow] at hsq
  have hdiv : volume.real (closedBall (0 : ℂᵈ) r) * ‖H z₀‖ ^ 2 ≤ ∫ w in B, ‖H w‖ ^ 2 := by
    nlinarith
  exact (le_inv_mul_iff₀ hV_pos).mpr hdiv

/-- Commutativity of radial mollification: `mollify δ (mollify ε F) = mollify ε (mollify δ F)`
for every locally integrable `F : ℂᵈ → ℂ` and `ε, δ > 0`. -/
theorem mollify_mollify_comm {F : ℂᵈ → ℂ} (hF : LocallyIntegrable F volume)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    mollify δ (mollify ε F) = mollify ε (mollify δ F) := by
  ext z
  have h_dbl : ∀ (a b : ℝ), 0 < a → 0 < b →
      mollify b (mollify a F) z =
        ∫ u : ℂᵈ, ∫ v : ℂᵈ, (radMoll b u : ℂ) * ((radMoll a v : ℂ) * F (z - u - v)) := by
    intro a b ha hb
    rw [mollify_apply_sub]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [mollify_apply_sub, ← MeasureTheory.integral_const_mul]
  rw [h_dbl ε δ hε hδ, h_dbl δ ε hδ hε]
  have hprod_int : Integrable (fun p : ℂᵈ × ℂᵈ ↦
      (radMoll δ p.1 : ℂ) * ((radMoll ε p.2 : ℂ) * F (z - p.1 - p.2))) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : ℂᵈ × ℂᵈ ↦
        (radMoll δ p.1 : ℂ) * ((radMoll ε p.2 : ℂ) * F (z - p.1 - p.2))) (volume.prod volume) := by
      have h1 : Continuous (fun p : ℂᵈ × ℂᵈ ↦ (radMoll δ p.1 : ℂ)) :=
        Complex.continuous_ofReal.comp ((contDiff_radMoll δ).continuous.comp continuous_fst)
      have h2 : Continuous (fun p : ℂᵈ × ℂᵈ ↦ (radMoll ε p.2 : ℂ)) :=
        Complex.continuous_ofReal.comp ((contDiff_radMoll ε).continuous.comp continuous_snd)
      have h3 : AEStronglyMeasurable (fun p : ℂᵈ × ℂᵈ ↦ F (z - p.1 - p.2))
          (volume.prod volume) := by
        have hmp1 : MeasurePreserving (fun p : ℂᵈ × ℂᵈ ↦ (z - p.1 - p.2, p.2))
            (volume.prod volume) (volume.prod volume) := by
          have ha : MeasurePreserving (fun p : ℂᵈ × ℂᵈ ↦ (p.1 - p.2, p.2))
              (volume.prod volume) (volume.prod volume) :=
            measurePreserving_sub_prod volume volume
          have hb : MeasurePreserving (fun p : ℂᵈ × ℂᵈ ↦ (z - p.1, p.2))
              (volume.prod volume) (volume.prod volume) :=
            (Measure.measurePreserving_sub_left volume z).prod (MeasurePreserving.id volume)
          exact ha.comp hb
        exact hF.aestronglyMeasurable.comp_fst.comp_measurePreserving hmp1
      exact h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable.mul h3)
    obtain ⟨Mδ, hMδ⟩ :=
      ((contDiff_radMoll (d := d) δ).continuous).bounded_above_of_compact_support
        (hasCompactSupport_radMoll hδ)
    obtain ⟨Mε, hMε⟩ :=
      ((contDiff_radMoll (d := d) ε).continuous).bounded_above_of_compact_support
        (hasCompactSupport_radMoll hε)
    have hMδ_nn : 0 ≤ Mδ := le_trans (norm_nonneg _) (hMδ 0)
    have hMε_nn : 0 ≤ Mε := le_trans (norm_nonneg _) (hMε 0)
    have hint_F_shift : ∀ u : ℂᵈ,
        IntegrableOn (fun v : ℂᵈ ↦ F (z - u - v)) (closedBall (0 : ℂᵈ) ε) volume := by
      intro u
      have hpre : closedBall (0 : ℂᵈ) ε = (fun v : ℂᵈ ↦ (z - u) - v) ⁻¹' closedBall (z - u) ε := by
        ext v; simp
      rw [hpre]
      exact ((Measure.measurePreserving_sub_left volume (z - u)).integrableOn_comp_preimage
        (MeasurableEquiv.subLeft (z - u)).measurableEmbedding).mpr
        (hF.integrableOn_isCompact (isCompact_closedBall (z - u) ε))
    have hint_slice : ∀ u : ℂᵈ, Integrable (fun v : ℂᵈ ↦
        (radMoll δ u : ℂ) * ((radMoll ε v : ℂ) * F (z - u - v))) volume := by
      intro u
      have hmeas_v : AEStronglyMeasurable (fun v : ℂᵈ ↦
          (radMoll δ u : ℂ) * ((radMoll ε v : ℂ) * F (z - u - v))) volume :=
        ((continuous_const (y := (radMoll δ u : ℂ))).mul
          (Complex.continuous_ofReal.comp (contDiff_radMoll ε).continuous)).aestronglyMeasurable.mul
            (hF.aestronglyMeasurable.comp_measurePreserving
              (Measure.measurePreserving_sub_left volume (z - u))) |>.congr
            (Eventually.of_forall fun v ↦ by
              dsimp only [Function.comp_apply, Pi.mul_apply]; ring)
      have hdom_v : Integrable (fun v : ℂᵈ ↦
          Mδ * Mε * Set.indicator (closedBall (0 : ℂᵈ) ε) (fun v ↦ ‖F (z - u - v)‖) v) volume :=
        ((integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
          (hint_F_shift u).norm).const_mul (Mδ * Mε)
      refine hdom_v.mono' hmeas_v (Eventually.of_forall fun v ↦ ?_)
      by_cases hv : v ∈ closedBall (0 : ℂᵈ) ε
      · rw [Set.indicator_of_mem hv, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
        have h12 : ‖radMoll δ u‖ * ‖radMoll ε v‖ ≤ Mδ * Mε :=
          mul_le_mul (hMδ u) (hMε v) (norm_nonneg _) hMδ_nn
        calc ‖radMoll δ u‖ * (‖radMoll ε v‖ * ‖F (z - u - v)‖)
            = (‖radMoll δ u‖ * ‖radMoll ε v‖) * ‖F (z - u - v)‖ := by ring
          _ ≤ Mδ * Mε * ‖F (z - u - v)‖ := mul_le_mul_of_nonneg_right h12 (norm_nonneg _)
      · rw [Set.indicator_of_notMem hv, mul_zero]
        have hge : ε ≤ ‖v‖ := le_of_not_ge (by simpa [mem_closedBall_zero_iff] using hv)
        simp [radMoll_eq_zero_of_norm_ge hε hge]
    refine (integrable_prod_iff hmeas).mpr ⟨Eventually.of_forall hint_slice, ?_⟩
    let K : Set ℂᵈ := closedBall z (δ + ε)
    have hK_int : IntegrableOn (fun w : ℂᵈ ↦ ‖F w‖) K volume :=
      (hF.integrableOn_isCompact (isCompact_closedBall z (δ + ε))).norm
    have hdom : Integrable (Set.indicator (closedBall (0 : ℂᵈ) δ)
        (fun _ : ℂᵈ ↦ Mδ * Mε * ∫ w in K, ‖F w‖)) volume :=
      (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
        (integrableOn_const (C := Mδ * Mε * ∫ w in K, ‖F w‖)
          (hs := measure_closedBall_lt_top.ne))
    have hmeas_int : AEStronglyMeasurable
        (fun u : ℂᵈ ↦ ∫ v : ℂᵈ, ‖(radMoll δ u : ℂ) * ((radMoll ε v : ℂ) * F (z - u - v))‖)
        volume :=
      hmeas.norm.integral_prod_right'
    refine hdom.mono' hmeas_int (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)]
    by_cases hu : u ∈ closedBall (0 : ℂᵈ) δ
    · rw [Set.indicator_of_mem hu]
      have hbd_v : ∀ v : ℂᵈ,
          ‖(radMoll δ u : ℂ) * ((radMoll ε v : ℂ) * F (z - u - v))‖ ≤
            Mδ * Mε * Set.indicator (closedBall (0 : ℂᵈ) ε) (fun v ↦ ‖F (z - u - v)‖) v := by
        intro v
        by_cases hv : v ∈ closedBall (0 : ℂᵈ) ε
        · rw [Set.indicator_of_mem hv, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
          have h12 : ‖radMoll δ u‖ * ‖radMoll ε v‖ ≤ Mδ * Mε :=
            mul_le_mul (hMδ u) (hMε v) (norm_nonneg _) hMδ_nn
          calc ‖radMoll δ u‖ * (‖radMoll ε v‖ * ‖F (z - u - v)‖)
              = (‖radMoll δ u‖ * ‖radMoll ε v‖) * ‖F (z - u - v)‖ := by ring
            _ ≤ Mδ * Mε * ‖F (z - u - v)‖ := mul_le_mul_of_nonneg_right h12 (norm_nonneg _)
        · rw [Set.indicator_of_notMem hv, mul_zero]
          have hge : ε ≤ ‖v‖ := le_of_not_ge (by simpa [mem_closedBall_zero_iff] using hv)
          simp [radMoll_eq_zero_of_norm_ge hε hge]
      have hint_rhs : Integrable (fun v : ℂᵈ ↦
          Set.indicator (closedBall (0 : ℂᵈ) ε) (fun v ↦ ‖F (z - u - v)‖) v) volume :=
        (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr (hint_F_shift u).norm
      calc ∫ v : ℂᵈ, ‖(radMoll δ u : ℂ) * ((radMoll ε v : ℂ) * F (z - u - v))‖
          ≤ ∫ v : ℂᵈ, Mδ * Mε *
              Set.indicator (closedBall (0 : ℂᵈ) ε) (fun v ↦ ‖F (z - u - v)‖) v :=
            MeasureTheory.integral_mono (hint_slice u).norm (hint_rhs.const_mul _) hbd_v
        _ = Mδ * Mε * ∫ v in closedBall (0 : ℂᵈ) ε, ‖F (z - u - v)‖ := by
            rw [MeasureTheory.integral_const_mul,
              MeasureTheory.integral_indicator isClosed_closedBall.measurableSet]
        _ = Mδ * Mε * ∫ w in closedBall (z - u) ε, ‖F w‖ := by
            congr 1
            have hpre : closedBall (0 : ℂᵈ) ε =
                (fun v : ℂᵈ ↦ (z - u) - v) ⁻¹' closedBall (z - u) ε := by
              ext v
              simp
            rw [hpre]
            exact (Measure.measurePreserving_sub_left volume (z - u)).setIntegral_preimage_emb
              (MeasurableEquiv.subLeft (z - u)).measurableEmbedding (fun w ↦ ‖F w‖)
              (closedBall (z - u) ε)
        _ ≤ Mδ * Mε * ∫ w in K, ‖F w‖ := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hMδ_nn hMε_nn)
            have hsub : closedBall (z - u) ε ⊆ K := fun w hw ↦ by
              rw [mem_closedBall_iff_norm] at hw ⊢
              have hu_le : ‖u‖ ≤ δ := mem_closedBall_zero_iff.mp hu
              have htri : ‖w - z‖ ≤ ‖w - (z - u)‖ + ‖u‖ := by
                have h1 := norm_add_le (w - (z - u)) (-u)
                simpa [sub_eq_add_neg, add_assoc] using h1
              linarith
            exact MeasureTheory.setIntegral_mono_set hK_int
              (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]))
    · rw [Set.indicator_of_notMem hu]
      have hge : δ ≤ ‖u‖ := le_of_not_ge (by simpa [mem_closedBall_zero_iff] using hu)
      simp [radMoll_eq_zero_of_norm_ge hδ hge]
  rw [MeasureTheory.integral_integral_swap hprod_int]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun v ↦
    MeasureTheory.integral_congr_ae (Eventually.of_forall fun u ↦ ?_))
  dsimp only
  rw [sub_right_comm]
  ring

/-- **Weyl's lemma for `∂̄` on `ℂᵈ`:** every locally `L²` function `F : ℂᵈ → ℂ` satisfying
`∂̄ F = 0` in the weak sense against `C_c²(ℂᵈ, ℂ)` test functions agrees a.e. with an entire
holomorphic function `G : ℂᵈ → ℂ`. -/
theorem weyl_lemma_dbar {F : ℂᵈ → ℂ} (hF_loc : LocallyIntegrable F volume)
    (hF_l2 : ∀ R : ℝ, 0 < R → MemLp (Set.indicator (closedBall (0 : ℂᵈ) R) F) 2 volume)
    (hweak : ∀ (j : Fin d) (η : ℂᵈ → ℂ), ContDiff ℝ 2 η → HasCompactSupport η →
      (∫ z : ℂᵈ, F z * wirtingerZBar j η z) = 0) :
    ∃ G : ℂᵈ → ℂ, Differentiable ℂ G ∧ G =ᵐ[volume] F := by
  have hhol : ∀ ε : ℝ, 0 < ε → Differentiable ℂ (mollify ε F) := by
    intro ε hε z
    refine differentiableAt_complex_of_wirtingerZBar_eq_zero
      (((contDiff_mollify hε hF_loc).differentiable (by simp)).differentiableAt) fun j ↦ ?_
    rw [wirtingerZBar_mollify hε hF_loc j z]
    let η : ℂᵈ → ℂ := fun u ↦ (radMoll ε (z - u) : ℂ)
    have hη_c2 : ContDiff ℝ 2 η :=
      Complex.ofRealCLM.contDiff.comp
        (((contDiff_radMoll ε).of_le (by simp)).comp (contDiff_const.sub contDiff_id))
    have hη_cs : HasCompactSupport η :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z ε) fun u hu ↦ by
        rw [mem_closedBall_iff_norm]
        by_contra hlt
        have hge : ε ≤ ‖z - u‖ := by rw [norm_sub_rev]; linarith
        exact hu (by simp [η, radMoll_eq_zero_of_norm_ge hε hge])
    have hpt : (fun w : ℂᵈ ↦ wirtingerZBar j (fun u ↦ (radMoll ε u : ℂ)) (z - w) * F w) =
        fun w : ℂᵈ ↦ -(F w * wirtingerZBar j η w) := by
      ext w
      dsimp only [η]
      rw [wirtingerZBar_radMoll_sub]
      ring
    rw [hpt, MeasureTheory.integral_neg, hweak j η hη_c2 hη_cs, neg_zero]
  have heq_one : ∀ ε : ℝ, 0 < ε → mollify ε F = mollify 1 F := by
    intro ε hε
    calc mollify ε F
        = mollify 1 (mollify ε F) :=
          (mollify_eq_self_of_differentiable (hhol ε hε) zero_lt_one).symm
      _ = mollify ε (mollify 1 F) := mollify_mollify_comm hF_loc hε zero_lt_one
      _ = mollify 1 F := mollify_eq_self_of_differentiable (hhol 1 zero_lt_one) hε
  refine ⟨mollify 1 F, hhol 1 zero_lt_one, ?_⟩
  have hball : ∀ n : ℕ, (mollify 1 F) =ᵐ[volume.restrict (closedBall (0 : ℂᵈ) (n + 1))] F := by
    intro n
    let R : ℝ := (n : ℝ) + 1
    let Fcut : ℂᵈ → ℂ := Set.indicator (closedBall (0 : ℂᵈ) (R + 1)) F
    have hFcut_l2 : MemLp Fcut 2 volume := hF_l2 (R + 1) (by positivity)
    have htend := tendsto_integral_norm_sq_mollify_sub hFcut_l2
    have hle_eps : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        (∫ z in closedBall (0 : ℂᵈ) R, ‖mollify 1 F z - F z‖ ^ 2) ≤
          ∫ z : ℂᵈ, ‖mollify ε Fcut z - Fcut z‖ ^ 2 := by
      intro ε hε hε1
      have hagree : ∀ z ∈ closedBall (0 : ℂᵈ) R,
          mollify ε Fcut z = mollify 1 F z ∧ Fcut z = F z := by
        intro z hz
        have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
        refine ⟨?_, Set.indicator_of_mem (by rw [mem_closedBall_zero_iff]; linarith) _⟩
        rw [← heq_one ε hε, mollify_apply, mollify_apply]
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
        by_cases hzw : ε ≤ ‖z - w‖
        · simp [radMoll_eq_zero_of_norm_ge hε hzw]
        · have hw : w ∈ closedBall (0 : ℂᵈ) (R + 1) := by
            rw [mem_closedBall_zero_iff]
            have htri : ‖w‖ ≤ ‖z‖ + ‖z - w‖ := by
              have h1 := norm_add_le z (w - z)
              rw [add_sub_cancel, norm_sub_rev] at h1
              exact h1
            linarith
          simp [Fcut, hw]
      have hdom : Integrable (fun z : ℂᵈ ↦ ‖mollify ε Fcut z - Fcut z‖ ^ 2) volume :=
        ((memLp_mollify_and_integral_sq_le hε hFcut_l2).1.sub hFcut_l2).norm.integrable_sq
      have hsub_int : Integrable (Set.indicator (closedBall (0 : ℂᵈ) R)
          (fun z : ℂᵈ ↦ ‖mollify 1 F z - F z‖ ^ 2)) volume := by
        refine hdom.mono' (((((hhol 1 zero_lt_one).continuous.aestronglyMeasurable.sub
          hF_loc.aestronglyMeasurable).norm.pow 2)).indicator isClosed_closedBall.measurableSet)
          (Eventually.of_forall fun z ↦ ?_)
        by_cases hz : z ∈ closedBall (0 : ℂᵈ) R
        · rw [Set.indicator_of_mem hz, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
            (hagree z hz).1, (hagree z hz).2]
        · rw [Set.indicator_of_notMem hz, norm_zero]
          exact sq_nonneg _
      rw [← MeasureTheory.integral_indicator isClosed_closedBall.measurableSet]
      refine MeasureTheory.integral_mono hsub_int hdom fun z ↦ ?_
      by_cases hz : z ∈ closedBall (0 : ℂᵈ) R
      · rw [Set.indicator_of_mem hz, (hagree z hz).1, (hagree z hz).2]
      · rw [Set.indicator_of_notMem hz]; exact sq_nonneg _
    have hzero_int : (∫ z in closedBall (0 : ℂᵈ) R, ‖mollify 1 F z - F z‖ ^ 2) = 0 := by
      refine le_antisymm ?_ (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
      exact ge_of_tendsto htend (by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
        exact hle_eps ε hε.1 hε.2.le)
    have hint_B : IntegrableOn (fun z : ℂᵈ ↦ ‖mollify 1 F z - F z‖ ^ 2)
        (closedBall (0 : ℂᵈ) R) volume := by
      have h1 : MemLp (Set.indicator (closedBall (0 : ℂᵈ) R) (mollify 1 F)) 2 volume := by
        refine (memLp_two_iff_integrable_sq_norm
          ((hhol 1 zero_lt_one).continuous.aestronglyMeasurable.indicator
            isClosed_closedBall.measurableSet)).mpr ?_
        have hsq : Integrable (Set.indicator (closedBall (0 : ℂᵈ) R)
            (fun z : ℂᵈ ↦ ‖mollify 1 F z‖ ^ 2)) volume :=
          (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
            (((hhol 1 zero_lt_one).continuous.norm.pow 2).continuousOn.integrableOn_compact
              (isCompact_closedBall (0 : ℂᵈ) R))
        refine hsq.congr (Eventually.of_forall fun z ↦ ?_)
        by_cases hz : z ∈ closedBall (0 : ℂᵈ) R
        · simp [hz]
        · simp [hz]
      have h2 := hF_l2 R (by positivity)
      have h3 := (h1.sub h2).norm.integrable_sq
      refine (integrable_indicator_iff isClosed_closedBall.measurableSet).mp ?_
      refine h3.congr (Eventually.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ closedBall (0 : ℂᵈ) R
      · simp [hz]
      · simp [hz]
    have hae0 := (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_B).mp
      hzero_int
    filter_upwards [hae0] with z hz
    dsimp only [Pi.zero_apply] at hz
    have hnorm0 : ‖mollify 1 F z - F z‖ = 0 := by nlinarith [norm_nonneg (mollify 1 F z - F z)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  have huniv : (⋃ n : ℕ, closedBall (0 : ℂᵈ) ((n : ℝ) + 1)) = Set.univ := by
    ext z
    simp only [mem_iUnion, mem_closedBall_zero_iff, mem_univ, iff_true]
    exact ⟨Nat.ceil ‖z‖, by linarith [Nat.le_ceil ‖z‖]⟩
  rw [← Measure.restrict_univ (μ := (volume : Measure ℂᵈ)), ← huniv]
  simp_rw [EventuallyEq, ae_restrict_iUnion_eq, eventually_iSup]
  exact hball

end MathlibExt.Analysis.Complex.HormanderMollifier
