/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import MathlibExt.Analysis.Complex.HormanderBochner
public import MathlibExt.Analysis.Complex.HormanderMollifier
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Hörmander's `L²` `∂̄` existence theorem on `ℂᵈ`

This file proves Hörmander's weighted `L²` `∂̄` existence theorem on `ℂᵈ` for `C²` strictly
plurisubharmonic weights `φ : ℂᵈ → ℝ` with continuous positive Levi lower bound `c : ℂᵈ → ℝ`:

1. **Weighted Hilbert spaces (`weightMeasure`, `H₀`, `H₁`)** with weight density `e^{-φ(z)}`.
2. **Closed weak `∂̄` kernel (`weakDbarKernel`) and weak formal adjoint (`IsWeakDbarAdj`)**
   defined directly via inner products against compactly supported `C²` test forms.
3. **Cutoff + unweighting + radial mollification a priori estimate**
   (`integral_levi_le_norm_sq_of_weakDbarKernel_weakDbarAdj`): passes the smooth
   Bochner–Kodaira–Hörmander inequality (`bochner_kodaira_inequality`) to weak solutions via
   `radBumpRaw`, constant-coefficient unweighting, `mollify ε`, and monotone convergence.
4. **Hörmander `L²` `∂̄` existence (`exists_holomorphic_sub_l2_bound`):** orthogonal projection
   onto `weakDbarKernel`, `LinearMap.extendOfNorm`, Riesz representation
   (`InnerProductSpace.toDual`), and Weyl's lemma (`weyl_lemma_dbar`) yield an entire `F : ℂᵈ → ℂ`
   with `∫ ‖F - χ‖² e^{-φ} ≤ ∫ c⁻¹ ‖∂̄ χ‖² e^{-φ}`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Complex.HormanderDbar

open MeasureTheory Metric Real Set Topology Filter
open MathlibExt.Analysis.Complex.HormanderBochner
open MathlibExt.Analysis.Complex.HormanderMollifier
open scoped ComplexConjugate NNReal ENNReal InnerProductSpace

variable {d : ℕ}

local notation "ℂᵈ" => EuclideanSpace ℂ (Fin d)

/-! ### 1. Weighted Lebesgue measure `e^{-φ} dz` and `L²` Hilbert spaces -/

/-- Nonnegative real density `e^{-φ(z)}` as an `ℝ≥0`-valued function on `ℂᵈ`. -/
noncomputable def weightDensity (φ : ℂᵈ → ℝ) (z : ℂᵈ) : ℝ≥0 :=
  Real.toNNReal (Real.exp (-φ z))

/-- Weighted Lebesgue measure `μ_φ = e^{-φ(z)} dz` on `ℂᵈ`. -/
noncomputable def weightMeasure (φ : ℂᵈ → ℝ) : Measure ℂᵈ :=
  volume.withDensity (fun z ↦ (weightDensity φ z : ℝ≥0∞))

lemma coe_weightDensity (φ : ℂᵈ → ℝ) (z : ℂᵈ) :
    (weightDensity φ z : ℝ) = Real.exp (-φ z) :=
  Real.coe_toNNReal _ (Real.exp_pos _).le

lemma weightDensity_pos (φ : ℂᵈ → ℝ) (z : ℂᵈ) : 0 < weightDensity φ z := by
  rw [← NNReal.coe_pos, coe_weightDensity]
  exact Real.exp_pos _

lemma measurable_weightDensity {φ : ℂᵈ → ℝ} (hφ : Continuous φ) :
    Measurable (weightDensity φ) :=
  (Real.continuous_exp.comp hφ.neg).measurable.real_toNNReal

lemma weightMeasure_ac_volume (φ : ℂᵈ → ℝ) : weightMeasure φ ≪ volume :=
  withDensity_absolutelyContinuous volume _

lemma volume_ac_weightMeasure {φ : ℂᵈ → ℝ} (hφ : Continuous φ) :
    volume ≪ weightMeasure φ := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  unfold weightMeasure at h0
  rw [withDensity_apply _ hs] at h0
  have hmeas : Measurable (fun z : ℂᵈ ↦ (weightDensity φ z : ℝ≥0∞)) :=
    ENNReal.continuous_coe.measurable.comp (measurable_weightDensity hφ)
  have hae : (fun z : ℂᵈ ↦ (weightDensity φ z : ℝ≥0∞)) =ᵐ[volume.restrict s] 0 :=
    (lintegral_eq_zero_iff hmeas).mp h0
  have hfalse : ∀ᵐ z : ℂᵈ ∂(volume.restrict s), False := by
    filter_upwards [hae] with z hz
    have hpos : (weightDensity φ z : ℝ≥0∞) ≠ 0 := by
      simpa using (weightDensity_pos φ z).ne'
    exact hpos hz
  rw [ae_iff] at hfalse
  have huniv : {z : ℂᵈ | ¬False} = Set.univ := by ext; simp
  rw [huniv, Measure.restrict_apply_univ] at hfalse
  exact hfalse

lemma ae_weightMeasure_iff {φ : ℂᵈ → ℝ} (hφ : Continuous φ) {p : ℂᵈ → Prop} :
    (∀ᵐ z : ℂᵈ ∂(weightMeasure φ), p z) ↔ ∀ᵐ z : ℂᵈ ∂volume, p z :=
  ⟨fun h ↦ (volume_ac_weightMeasure hφ).ae_le h, fun h ↦ (weightMeasure_ac_volume φ).ae_le h⟩

lemma ae_eq_weightMeasure_iff {φ : ℂᵈ → ℝ} (hφ : Continuous φ) {α : Type*} {f g : ℂᵈ → α} :
    f =ᵐ[weightMeasure φ] g ↔ f =ᵐ[volume] g :=
  ae_weightMeasure_iff hφ

lemma aestronglyMeasurable_weightMeasure_iff {φ : ℂᵈ → ℝ} (hφ : Continuous φ)
    {E : Type*} [TopologicalSpace E] {f : ℂᵈ → E} :
    AEStronglyMeasurable f (weightMeasure φ) ↔ AEStronglyMeasurable f volume :=
  ⟨fun h ↦ h.mono_ac (volume_ac_weightMeasure hφ),
    fun h ↦ h.mono_ac (weightMeasure_ac_volume φ)⟩

lemma integral_weightMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℂᵈ → ℝ} (hφ : Continuous φ) (g : ℂᵈ → E) :
    (∫ z : ℂᵈ, g z ∂(weightMeasure φ)) = ∫ z : ℂᵈ, Real.exp (-φ z) • g z := by
  unfold weightMeasure
  rw [integral_withDensity_eq_integral_smul (measurable_weightDensity hφ)]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [NNReal.smul_def, coe_weightDensity]

lemma integrable_weightMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℂᵈ → ℝ} (hφ : Continuous φ) {g : ℂᵈ → E} :
    Integrable g (weightMeasure φ) ↔ Integrable (fun z : ℂᵈ ↦ Real.exp (-φ z) • g z) volume := by
  unfold weightMeasure
  rw [integrable_withDensity_iff_integrable_smul (measurable_weightDensity hφ)]
  have heq : (fun z : ℂᵈ ↦ weightDensity φ z • g z) = fun z ↦ Real.exp (-φ z) • g z := by
    ext z; rw [NNReal.smul_def, coe_weightDensity]
  rw [heq]

lemma memLp_two_weightMeasure_iff {E : Type*} [NormedAddCommGroup E]
    {φ : ℂᵈ → ℝ} (hφ : Continuous φ) {g : ℂᵈ → E} :
    MemLp g 2 (weightMeasure φ) ↔
      AEStronglyMeasurable g volume ∧
        Integrable (fun z : ℂᵈ ↦ ‖g z‖ ^ 2 * Real.exp (-φ z)) volume := by
  constructor
  · intro hg
    have hmeas : AEStronglyMeasurable g volume :=
      (aestronglyMeasurable_weightMeasure_iff hφ).mp hg.aestronglyMeasurable
    have hsq : Integrable (fun z : ℂᵈ ↦ ‖g z‖ ^ 2) (weightMeasure φ) :=
      (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
    rw [integrable_weightMeasure_iff hφ] at hsq
    refine ⟨hmeas, hsq.congr (Eventually.of_forall fun z ↦ ?_)⟩
    simp [smul_eq_mul, mul_comm]
  · rintro ⟨hmeas, hint⟩
    have hmeas' : AEStronglyMeasurable g (weightMeasure φ) :=
      (aestronglyMeasurable_weightMeasure_iff hφ).mpr hmeas
    refine (memLp_two_iff_integrable_sq_norm hmeas').mpr ?_
    rw [integrable_weightMeasure_iff hφ]
    exact hint.congr (Eventually.of_forall fun z ↦ by simp [smul_eq_mul, mul_comm])

lemma memLp_two_weightMeasure_of_continuous_hasCompactSupport
    {E : Type*} [NormedAddCommGroup E] {φ : ℂᵈ → ℝ} (hφ : Continuous φ)
    {g : ℂᵈ → E} (hg : Continuous g) (hg_cs : HasCompactSupport g) :
    MemLp g 2 (weightMeasure φ) := by
  rw [memLp_two_weightMeasure_iff hφ]
  refine ⟨hg.aestronglyMeasurable, ?_⟩
  have hcont : Continuous (fun z : ℂᵈ ↦ ‖g z‖ ^ 2 * Real.exp (-φ z)) :=
    (hg.norm.pow 2).mul (Real.continuous_exp.comp hφ.neg)
  have hcs : HasCompactSupport (fun z : ℂᵈ ↦ ‖g z‖ ^ 2 * Real.exp (-φ z)) :=
    HasCompactSupport.of_support_subset_isCompact hg_cs.isCompact fun z hz ↦ by
      by_contra hnot
      exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot])
  exact hcont.integrable_of_hasCompactSupport hcs

lemma memLp_two_volume_of_memLp_weightMeasure_of_vanish {E : Type*} [NormedAddCommGroup E]
    {φ : ℂᵈ → ℝ} (hφ : Continuous φ) {g : ℂᵈ → E} (hg : MemLp g 2 (weightMeasure φ))
    {R : ℝ} (hvan : ∀ z : ℂᵈ, R < ‖z‖ → g z = 0) :
    MemLp g 2 volume := by
  rw [memLp_two_weightMeasure_iff hφ] at hg
  refine (memLp_two_iff_integrable_sq_norm hg.1).mpr ?_
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂᵈ) (max R 0)).exists_bound_of_continuousOn
    (Real.continuous_exp.comp hφ).continuousOn
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simp))
  refine (hg.2.const_mul M).mono' (hg.1.norm.pow 2) (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases hz : ‖z‖ ≤ R
  · have hmem : z ∈ closedBall (0 : ℂᵈ) (max R 0) := by
      rw [mem_closedBall_zero_iff]; exact le_trans hz (le_max_left R 0)
    have hexp : Real.exp (φ z) ≤ M := by
      simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hM z hmem
    have hmul : ‖g z‖ ^ 2 = Real.exp (φ z) * (‖g z‖ ^ 2 * Real.exp (-φ z)) := by
      have : Real.exp (φ z) * Real.exp (-φ z) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc ‖g z‖ ^ 2 = (Real.exp (φ z) * Real.exp (-φ z)) * ‖g z‖ ^ 2 := by rw [this, one_mul]
        _ = Real.exp (φ z) * (‖g z‖ ^ 2 * Real.exp (-φ z)) := by ring
    conv_lhs => rw [hmul]
    exact mul_le_mul_of_nonneg_right hexp (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  · rw [hvan z (lt_of_not_ge hz), norm_zero, sq, mul_zero]
    positivity

lemma integrableOn_sq_of_memLp_weightMeasure {φ : ℂᵈ → ℝ} (hφ : Continuous φ)
    {g : ℂᵈ → ℂ} (hg : MemLp g 2 (weightMeasure φ)) (R : ℝ) :
    IntegrableOn (fun z : ℂᵈ ↦ ‖g z‖ ^ 2) (closedBall (0 : ℂᵈ) R) volume := by
  rw [memLp_two_weightMeasure_iff hφ] at hg
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂᵈ) R).exists_bound_of_continuousOn
    (Real.continuous_exp.comp hφ).continuousOn
  refine ((hg.2.const_mul M).integrableOn).mono' (hg.1.norm.pow 2).restrict ?_
  filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hexp : Real.exp (φ z) ≤ M := by
    simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hM z hz
  have hmul : ‖g z‖ ^ 2 = Real.exp (φ z) * (‖g z‖ ^ 2 * Real.exp (-φ z)) := by
    have : Real.exp (φ z) * Real.exp (-φ z) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc ‖g z‖ ^ 2 = (Real.exp (φ z) * Real.exp (-φ z)) * ‖g z‖ ^ 2 := by rw [this, one_mul]
      _ = Real.exp (φ z) * (‖g z‖ ^ 2 * Real.exp (-φ z)) := by ring
  conv_lhs => rw [hmul]
  exact mul_le_mul_of_nonneg_right hexp (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)

private lemma memLp_coord {φ : ℂᵈ → ℝ} (α : Lp ℂᵈ 2 (weightMeasure φ)) (j : Fin d) :
    MemLp (fun z : ℂᵈ ↦ α z j) 2 (weightMeasure φ) := by
  refine (Lp.memLp α).norm.mono'
    ((EuclideanSpace.proj (𝕜 := ℂ) j).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable α))
    (Eventually.of_forall fun z ↦ PiLp.norm_apply_le (α z) j)

private lemma contDiff_coord {n : ℕ∞} {α : ℂᵈ → ℂᵈ} (hα : ContDiff ℝ n α) (j : Fin d) :
    ContDiff ℝ n (fun w : ℂᵈ ↦ α w j) :=
  ((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ).contDiff.comp hα

private lemma fderiv_eq_zero_of_notMem_tsupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℂᵈ → E} {z : ℂᵈ} (hnot : z ∉ tsupport u) :
    fderiv ℝ u z = 0 := by
  have hev : u =ᶠ[𝓝 z] 0 :=
    Filter.mem_of_superset ((isClosed_tsupport u).isOpen_compl.mem_nhds hnot) fun w hw ↦
      image_eq_zero_of_notMem_tsupport hw
  rw [hev.fderiv_eq]; exact fderiv_const_apply 0

lemma inner_H0_eq {φ : ℂᵈ → ℝ} (hφ : Continuous φ)
    (f g : Lp ℂ 2 (weightMeasure φ)) :
    ⟪f, g⟫_ℂ = ∫ z : ℂᵈ, starRingEnd ℂ (f z) * g z * (Real.exp (-φ z) : ℂ) := by
  rw [L2.inner_def, integral_weightMeasure hφ]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, Complex.real_smul]
  ring

lemma inner_H1_eq {φ : ℂᵈ → ℝ} (hφ : Continuous φ)
    (α β : Lp ℂᵈ 2 (weightMeasure φ)) :
    ⟪α, β⟫_ℂ =
      ∫ z : ℂᵈ, (∑ j : Fin d, starRingEnd ℂ (α z j) * β z j) * (Real.exp (-φ z) : ℂ) := by
  rw [L2.inner_def, integral_weightMeasure hφ]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [PiLp.inner_apply, Complex.real_smul]
  have hsum : (∑ j : Fin d, ⟪α z j, β z j⟫_ℂ) = ∑ j : Fin d, starRingEnd ℂ (α z j) * β z j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, mul_comm]
  rw [hsum, mul_comm]

lemma norm_sq_H0_eq {φ : ℂᵈ → ℝ} (hφ : Continuous φ) (f : Lp ℂ 2 (weightMeasure φ)) :
    ‖f‖ ^ 2 = ∫ z : ℂᵈ, ‖f z‖ ^ 2 * Real.exp (-φ z) := by
  have h1 : (‖f‖ ^ 2 : ℝ) = (⟪f, f⟫_ℂ).re := by
    simpa [RCLike.re_to_complex] using (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm
  rw [h1, inner_H0_eq hφ]
  have hint : Integrable
      (fun z : ℂᵈ ↦ starRingEnd ℂ (f z) * f z * (Real.exp (-φ z) : ℂ)) volume := by
    have h := (integrable_weightMeasure_iff hφ).mp (L2.integrable_inner (𝕜 := ℂ) f f)
    refine h.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, Complex.real_smul]; ring
  change Complex.reCLM _ = _
  rw [← Complex.reCLM.integral_comp_comm hint]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  change (starRingEnd ℂ (f z) * f z * (Real.exp (-φ z) : ℂ)).re = _
  rw [mul_comm (starRingEnd ℂ (f z)), Complex.mul_conj', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]

lemma norm_sq_H1_eq {φ : ℂᵈ → ℝ} (hφ : Continuous φ) (α : Lp ℂᵈ 2 (weightMeasure φ)) :
    ‖α‖ ^ 2 = ∫ z : ℂᵈ, (∑ j : Fin d, ‖α z j‖ ^ 2) * Real.exp (-φ z) := by
  have h1 : (‖α‖ ^ 2 : ℝ) = (⟪α, α⟫_ℂ).re := by
    simpa [RCLike.re_to_complex] using (inner_self_eq_norm_sq (𝕜 := ℂ) α).symm
  rw [h1, inner_H1_eq hφ]
  have hint : Integrable (fun z : ℂᵈ ↦
      (∑ j : Fin d, starRingEnd ℂ (α z j) * α z j) * (Real.exp (-φ z) : ℂ)) volume := by
    have h := (integrable_weightMeasure_iff hφ).mp (L2.integrable_inner (𝕜 := ℂ) α α)
    refine h.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [PiLp.inner_apply, Complex.real_smul]
    have hs : (∑ j : Fin d, ⟪α z j, α z j⟫_ℂ) = ∑ j : Fin d, starRingEnd ℂ (α z j) * α z j := by
      refine Finset.sum_congr rfl fun j _ ↦ by rw [RCLike.inner_apply, mul_comm]
    rw [hs, mul_comm]
  change Complex.reCLM _ = _
  rw [← Complex.reCLM.integral_comp_comm hint]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  change ((∑ j : Fin d, starRingEnd ℂ (α z j) * α z j) * (Real.exp (-φ z) : ℂ)).re = _
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm (starRingEnd ℂ _), Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-! ### 2. Smooth test forms, closed weak `∂̄` kernel, and weak `∂̄*_φ` -/

/-- The `(0,1)`-form `∂̄ u` represented as a `ℂᵈ`-valued function on `ℂᵈ`. -/
noncomputable def dbarForm (u : ℂᵈ → ℂ) (z : ℂᵈ) : ℂᵈ :=
  ∑ j : Fin d, wirtingerZBar j u z • stdBasis j

lemma stdBasis_apply (j k : Fin d) : (stdBasis (d := d) j) k = if k = j then (1 : ℂ) else 0 := by
  unfold stdBasis
  simp [PiLp.single_apply]

lemma dbarForm_apply (u : ℂᵈ → ℂ) (z : ℂᵈ) (k : Fin d) :
    dbarForm u z k = wirtingerZBar k u z := by
  unfold dbarForm
  rw [WithLp.ofLp_sum]
  simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  trans ∑ j : Fin d, wirtingerZBar j u z * (if k = j then (1 : ℂ) else 0)
  · refine Finset.sum_congr rfl fun j _ ↦ by rw [stdBasis_apply]
  · simp

lemma continuous_wirtingerZBar {u : ℂᵈ → ℂ} (hu : ContDiff ℝ 1 u) (j : Fin d) :
    Continuous (wirtingerZBar j u) := by
  unfold wirtingerZBar
  have hf := hu.continuous_fderiv (by simp)
  have h1 : Continuous (fun z : ℂᵈ ↦ fderiv ℝ u z (stdBasis j)) :=
    (ContinuousLinearMap.apply ℝ ℂ (stdBasis j)).continuous.comp hf
  have h2 : Continuous (fun z : ℂᵈ ↦ fderiv ℝ u z (stdIBasis j)) :=
    (ContinuousLinearMap.apply ℝ ℂ (stdIBasis j)).continuous.comp hf
  exact (h1.add (continuous_const.mul h2)).div_const 2

lemma continuous_wirtingerZ {u : ℂᵈ → ℂ} (hu : ContDiff ℝ 1 u) (j : Fin d) :
    Continuous (wirtingerZ j u) := by
  unfold wirtingerZ
  have hf := hu.continuous_fderiv (by simp)
  have h1 : Continuous (fun z : ℂᵈ ↦ fderiv ℝ u z (stdBasis j)) :=
    (ContinuousLinearMap.apply ℝ ℂ (stdBasis j)).continuous.comp hf
  have h2 : Continuous (fun z : ℂᵈ ↦ fderiv ℝ u z (stdIBasis j)) :=
    (ContinuousLinearMap.apply ℝ ℂ (stdIBasis j)).continuous.comp hf
  exact (h1.sub (continuous_const.mul h2)).div_const 2

lemma hasCompactSupport_wirtingerZBar {u : ℂᵈ → ℂ} (hu_cs : HasCompactSupport u) (j : Fin d) :
    HasCompactSupport (wirtingerZBar j u) := by
  refine HasCompactSupport.of_support_subset_isCompact hu_cs.isCompact fun z hz ↦ ?_
  by_contra hnot
  exact hz (by simp [wirtingerZBar, fderiv_eq_zero_of_notMem_tsupport hnot])

lemma hasCompactSupport_wirtingerZ {u : ℂᵈ → ℂ} (hu_cs : HasCompactSupport u) (j : Fin d) :
    HasCompactSupport (wirtingerZ j u) := by
  refine HasCompactSupport.of_support_subset_isCompact hu_cs.isCompact fun z hz ↦ ?_
  by_contra hnot
  exact hz (by simp [wirtingerZ, fderiv_eq_zero_of_notMem_tsupport hnot])

lemma continuous_dbarForm {u : ℂᵈ → ℂ} (hu : ContDiff ℝ 1 u) : Continuous (dbarForm u) := by
  unfold dbarForm
  exact continuous_finsetSum _ fun j _ ↦ (continuous_wirtingerZBar hu j).smul continuous_const

lemma hasCompactSupport_dbarForm {u : ℂᵈ → ℂ} (hu_cs : HasCompactSupport u) :
    HasCompactSupport (dbarForm u) := by
  refine HasCompactSupport.of_support_subset_isCompact hu_cs.isCompact fun z hz ↦ ?_
  by_contra hnot
  have h0 : dbarForm u z = 0 := by
    unfold dbarForm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnotj : z ∉ tsupport (wirtingerZBar j u) := by
      intro hmem
      have hsub : tsupport (wirtingerZBar j u) ⊆ tsupport u :=
        closure_minimal (fun w hw ↦ by
          by_contra hw_not
          exact hw (by simp [wirtingerZBar, fderiv_eq_zero_of_notMem_tsupport hw_not]))
          (isClosed_tsupport u)
      exact hnot (hsub hmem)
    rw [image_eq_zero_of_notMem_tsupport hnotj, zero_smul]
  exact hz h0

/-- Smooth compactly supported `(0,1)`-form `∂̄ u` viewed as an element of `L²(ℂᵈ, ℂᵈ; μ_φ)`. -/
noncomputable def dbarFormLp (φ : ℂᵈ → ℝ) (hφ : Continuous φ) (u : ℂᵈ → ℂ)
    (hu : ContDiff ℝ 1 u) (hu_cs : HasCompactSupport u) : Lp ℂᵈ 2 (weightMeasure φ) :=
  (memLp_two_weightMeasure_of_continuous_hasCompactSupport hφ
    (continuous_dbarForm hu) (hasCompactSupport_dbarForm hu_cs)).toLp (dbarForm u)

/-- Test `(0,1)`-form whose weighted `L²` inner product with `α` equals the unweighted weak `∂̄`
pairing `∫ (α_k ∂̄_j ψ - α_j ∂̄_k ψ)`. -/
noncomputable def weakDbarTestFun (φ : ℂᵈ → ℝ) (j k : Fin d) (ψ : ℂᵈ → ℂ) (z : ℂᵈ) : ℂᵈ :=
  (Real.exp (φ z) : ℂ) •
    (starRingEnd ℂ (wirtingerZBar j ψ z) • stdBasis k -
      starRingEnd ℂ (wirtingerZBar k ψ z) • stdBasis j)

lemma continuous_weakDbarTestFun {φ : ℂᵈ → ℝ} (hφ : Continuous φ) (j k : Fin d)
    {ψ : ℂᵈ → ℂ} (hψ : ContDiff ℝ 1 ψ) :
    Continuous (weakDbarTestFun φ j k ψ) := by
  unfold weakDbarTestFun
  refine (Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφ)).smul ?_
  exact ((Complex.conjCLE.continuous.comp
    (continuous_wirtingerZBar hψ j)).smul continuous_const).sub
    ((Complex.conjCLE.continuous.comp (continuous_wirtingerZBar hψ k)).smul continuous_const)

lemma hasCompactSupport_weakDbarTestFun (φ : ℂᵈ → ℝ) (j k : Fin d)
    {ψ : ℂᵈ → ℂ} (hψ_cs : HasCompactSupport ψ) :
    HasCompactSupport (weakDbarTestFun φ j k ψ) := by
  refine HasCompactSupport.of_support_subset_isCompact hψ_cs.isCompact fun z hz ↦ ?_
  by_contra hnot
  exact hz (by simp [weakDbarTestFun, wirtingerZBar, fderiv_eq_zero_of_notMem_tsupport hnot])

/-- The test form `weakDbarTestFun` viewed in `L²(ℂᵈ, ℂᵈ; μ_φ)`. -/
noncomputable def weakDbarTestForm (φ : ℂᵈ → ℝ) (hφ : Continuous φ) (j k : Fin d)
    (ψ : ℂᵈ → ℂ) (hψ : ContDiff ℝ 2 ψ) (hψ_cs : HasCompactSupport ψ) :
    Lp ℂᵈ 2 (weightMeasure φ) :=
  (memLp_two_weightMeasure_of_continuous_hasCompactSupport hφ
    (continuous_weakDbarTestFun hφ j k (hψ.of_le (by norm_num)))
    (hasCompactSupport_weakDbarTestFun φ j k hψ_cs)).toLp (weakDbarTestFun φ j k ψ)

lemma inner_weakDbarTestForm_eq {φ : ℂᵈ → ℝ} (hφ : Continuous φ) (j k : Fin d)
    {ψ : ℂᵈ → ℂ} (hψ : ContDiff ℝ 2 ψ) (hψ_cs : HasCompactSupport ψ)
    (α : Lp ℂᵈ 2 (weightMeasure φ)) :
    ⟪weakDbarTestForm φ hφ j k ψ hψ hψ_cs, α⟫_ℂ =
      ∫ z : ℂᵈ, (α z k * wirtingerZBar j ψ z - α z j * wirtingerZBar k ψ z) := by
  rw [inner_H1_eq hφ]
  have hcoe : (weakDbarTestForm φ hφ j k ψ hψ hψ_cs : ℂᵈ → ℂᵈ) =ᵐ[volume]
      weakDbarTestFun φ j k ψ :=
    (ae_eq_weightMeasure_iff hφ).mp (MemLp.coeFn_toLp _)
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hcoe] with z hz
  rw [hz]
  have hcoord : ∀ m : Fin d, weakDbarTestFun φ j k ψ z m =
      (Real.exp (φ z) : ℂ) *
        (starRingEnd ℂ (wirtingerZBar j ψ z) * (if m = k then 1 else 0) -
          starRingEnd ℂ (wirtingerZBar k ψ z) * (if m = j then 1 else 0)) := by
    intro m
    unfold weakDbarTestFun
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, stdBasis_apply]
  have hsum : (∑ m : Fin d, starRingEnd ℂ (weakDbarTestFun φ j k ψ z m) * α z m) =
      (Real.exp (φ z) : ℂ) * (α z k * wirtingerZBar j ψ z - α z j * wirtingerZBar k ψ z) := by
    have h1 : ∀ m : Fin d,
        starRingEnd ℂ (weakDbarTestFun φ j k ψ z m) * α z m =
          (Real.exp (φ z) : ℂ) *
            ((if m = k then α z m * wirtingerZBar j ψ z else 0) -
              (if m = j then α z m * wirtingerZBar k ψ z else 0)) := by
      intro m
      rw [hcoord m, map_mul, Complex.conj_ofReal, map_sub, map_mul, map_mul, Complex.conj_conj,
        Complex.conj_conj]
      split_ifs <;> simp <;> ring
    simp_rw [h1]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp
  rw [hsum]
  have hexp : (Real.exp (φ z) : ℂ) * (Real.exp (-φ z) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  calc (Real.exp (φ z) : ℂ) * (α z k * wirtingerZBar j ψ z - α z j * wirtingerZBar k ψ z) *
          (Real.exp (-φ z) : ℂ)
      = ((Real.exp (φ z) : ℂ) * (Real.exp (-φ z) : ℂ)) *
          (α z k * wirtingerZBar j ψ z - α z j * wirtingerZBar k ψ z) := by ring
    _ = α z k * wirtingerZBar j ψ z - α z j * wirtingerZBar k ψ z := by rw [hexp, one_mul]

/-- The set of all smooth compactly supported weak-`∂̄` test forms in `L²(ℂᵈ, ℂᵈ; μ_φ)`. -/
def weakDbarTestSet (φ : ℂᵈ → ℝ) (hφ : Continuous φ) : Set (Lp ℂᵈ 2 (weightMeasure φ)) :=
  {ξ | ∃ (j k : Fin d) (ψ : ℂᵈ → ℂ) (hψ : ContDiff ℝ 2 ψ) (hψ_cs : HasCompactSupport ψ),
    ξ = weakDbarTestForm φ hφ j k ψ hψ hψ_cs}

/-- Closed subspace `K = ker(∂̄)` in `L²(ℂᵈ, ℂᵈ; μ_φ)`, defined as the orthogonal complement of
the span of all weak-`∂̄` test forms. -/
noncomputable def weakDbarKernel (φ : ℂᵈ → ℝ) (hφ : Continuous φ) :
    Submodule ℂ (Lp ℂᵈ 2 (weightMeasure φ)) :=
  (Submodule.span ℂ (weakDbarTestSet φ hφ))ᗮ

lemma isClosed_weakDbarKernel {φ : ℂᵈ → ℝ} (hφ : Continuous φ) :
    IsClosed (weakDbarKernel φ hφ : Set (Lp ℂᵈ 2 (weightMeasure φ))) :=
  Submodule.isClosed_orthogonal _

instance completeSpace_weakDbarKernel {φ : ℂᵈ → ℝ} (hφ : Continuous φ) :
    CompleteSpace (weakDbarKernel φ hφ) :=
  (isClosed_weakDbarKernel hφ).completeSpace_coe

instance hasOrthogonalProjection_weakDbarKernel {φ : ℂᵈ → ℝ} (hφ : Continuous φ) :
    (weakDbarKernel φ hφ).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (K := weakDbarKernel φ hφ)

lemma mem_weakDbarKernel_iff {φ : ℂᵈ → ℝ} (hφ : Continuous φ)
    {α : Lp ℂᵈ 2 (weightMeasure φ)} :
    α ∈ weakDbarKernel φ hφ ↔
      ∀ (j k : Fin d) (ψ : ℂᵈ → ℂ), ContDiff ℝ 2 ψ → HasCompactSupport ψ →
        (∫ z : ℂᵈ, (α z k * wirtingerZBar j ψ z - α z j * wirtingerZBar k ψ z)) = 0 := by
  unfold weakDbarKernel
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h j k ψ hψ hψ_cs
    have hmem : weakDbarTestForm φ hφ j k ψ hψ hψ_cs ∈
        Submodule.span ℂ (weakDbarTestSet φ hφ) :=
      Submodule.subset_span ⟨j, k, ψ, hψ, hψ_cs, rfl⟩
    rw [← inner_weakDbarTestForm_eq hφ j k hψ hψ_cs α]
    exact h _ hmem
  · intro h ξ hξ
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by
        rw [inner_add_left, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hξ
    rintro _ ⟨j, k, ψ, hψ, hψ_cs, rfl⟩
    rw [inner_weakDbarTestForm_eq hφ j k hψ hψ_cs α]
    exact h j k ψ hψ hψ_cs

lemma dbarFormLp_mem_weakDbarKernel {φ : ℂᵈ → ℝ} (hφ : Continuous φ)
    {u : ℂᵈ → ℂ} (hu : ContDiff ℝ 2 u) (hu_cs : HasCompactSupport u) :
    dbarFormLp φ hφ u (hu.of_le (by norm_num)) hu_cs ∈ weakDbarKernel φ hφ := by
  rw [mem_weakDbarKernel_iff hφ]
  intro j k ψ hψ hψ_cs
  have hcoe : (dbarFormLp φ hφ u (hu.of_le (by norm_num)) hu_cs : ℂᵈ → ℂᵈ) =ᵐ[volume]
      dbarForm u :=
    (ae_eq_weightMeasure_iff hφ).mp (MemLp.coeFn_toLp _)
  have hcongr : (∫ z : ℂᵈ,
        (dbarFormLp φ hφ u (hu.of_le (by norm_num)) hu_cs z k * wirtingerZBar j ψ z -
          dbarFormLp φ hφ u (hu.of_le (by norm_num)) hu_cs z j * wirtingerZBar k ψ z)) =
      ∫ z : ℂᵈ, (wirtingerZBar k u z * wirtingerZBar j ψ z -
        wirtingerZBar j u z * wirtingerZBar k ψ z) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hcoe] with z hz
    rw [hz, dbarForm_apply, dbarForm_apply]
  rw [hcongr]
  have hu_c1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hψ_c1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hdu_c1 : ∀ m : Fin d, ContDiff ℝ 1 (wirtingerZBar m u) := by
    intro m
    unfold wirtingerZBar
    have hf : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
    have h1 : ContDiff ℝ 1 (fun z : ℂᵈ ↦ fderiv ℝ u z (stdBasis m)) :=
      (ContinuousLinearMap.apply ℝ ℂ (stdBasis m)).contDiff.comp hf
    have h2 : ContDiff ℝ 1 (fun z : ℂᵈ ↦ fderiv ℝ u z (stdIBasis m)) :=
      (ContinuousLinearMap.apply ℝ ℂ (stdIBasis m)).contDiff.comp hf
    exact (h1.add (contDiff_const.mul h2)).div_const 2
  have hibp : ∀ a b : Fin d,
      (∫ z : ℂᵈ, wirtingerZBar b u z * wirtingerZBar a ψ z) =
        -(∫ z : ℂᵈ, wirtingerZBar a (wirtingerZBar b u) z * ψ z) := by
    intro a b
    have hprod_c1 : ContDiff ℝ 1 (fun z : ℂᵈ ↦ wirtingerZBar b u z * ψ z) :=
      (hdu_c1 b).mul hψ_c1
    have hprod_cs : HasCompactSupport (fun z : ℂᵈ ↦ wirtingerZBar b u z * ψ z) :=
      HasCompactSupport.of_support_subset_isCompact hψ_cs.isCompact fun z hz ↦ by
        by_contra hnot
        exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot])
    have hzero := integral_wirtingerZBar_eq_zero hprod_c1 hprod_cs a
    have hrule : (fun z : ℂᵈ ↦ wirtingerZBar a (fun w ↦ wirtingerZBar b u w * ψ w) z) =
        fun z ↦ wirtingerZBar a (wirtingerZBar b u) z * ψ z +
          wirtingerZBar b u z * wirtingerZBar a ψ z := by
      ext z
      exact wirtingerZBar_mul ((hdu_c1 b).differentiable (by simp)).differentiableAt
        (hψ_c1.differentiable (by simp)).differentiableAt a
    rw [hrule] at hzero
    have hint1 : Integrable (fun z : ℂᵈ ↦ wirtingerZBar a (wirtingerZBar b u) z * ψ z) volume := by
      have hc : Continuous (fun z : ℂᵈ ↦ wirtingerZBar a (wirtingerZBar b u) z * ψ z) :=
        (continuous_wirtingerZBar (hdu_c1 b) a).mul hψ_c1.continuous
      have hcs : HasCompactSupport (fun z : ℂᵈ ↦ wirtingerZBar a (wirtingerZBar b u) z * ψ z) :=
        HasCompactSupport.of_support_subset_isCompact hψ_cs.isCompact fun z hz ↦ by
          by_contra hnot
          exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot])
      exact hc.integrable_of_hasCompactSupport hcs
    have hint2 : Integrable (fun z : ℂᵈ ↦ wirtingerZBar b u z * wirtingerZBar a ψ z) volume := by
      have hc : Continuous (fun z : ℂᵈ ↦ wirtingerZBar b u z * wirtingerZBar a ψ z) :=
        (continuous_wirtingerZBar hu_c1 b).mul (continuous_wirtingerZBar hψ_c1 a)
      have hcs : HasCompactSupport (fun z : ℂᵈ ↦ wirtingerZBar b u z * wirtingerZBar a ψ z) :=
        HasCompactSupport.of_support_subset_isCompact hψ_cs.isCompact fun z hz ↦ by
          by_contra hnot
          exact hz (by simp [wirtingerZBar, fderiv_eq_zero_of_notMem_tsupport hnot])
      exact hc.integrable_of_hasCompactSupport hcs
    rw [MeasureTheory.integral_add hint1 hint2] at hzero
    exact eq_neg_of_add_eq_zero_right hzero
  have hint_jk : Integrable (fun z : ℂᵈ ↦ wirtingerZBar k u z * wirtingerZBar j ψ z) volume := by
    have hc : Continuous (fun z : ℂᵈ ↦ wirtingerZBar k u z * wirtingerZBar j ψ z) :=
      (continuous_wirtingerZBar hu_c1 k).mul (continuous_wirtingerZBar hψ_c1 j)
    have hcs : HasCompactSupport (fun z : ℂᵈ ↦ wirtingerZBar k u z * wirtingerZBar j ψ z) :=
      HasCompactSupport.of_support_subset_isCompact
        (hasCompactSupport_wirtingerZBar hψ_cs j).isCompact
        fun z hz ↦ by
          by_contra hnot; exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot])
    exact hc.integrable_of_hasCompactSupport hcs
  have hint_kj : Integrable (fun z : ℂᵈ ↦ wirtingerZBar j u z * wirtingerZBar k ψ z) volume := by
    have hc : Continuous (fun z : ℂᵈ ↦ wirtingerZBar j u z * wirtingerZBar k ψ z) :=
      (continuous_wirtingerZBar hu_c1 j).mul (continuous_wirtingerZBar hψ_c1 k)
    have hcs : HasCompactSupport (fun z : ℂᵈ ↦ wirtingerZBar j u z * wirtingerZBar k ψ z) :=
      HasCompactSupport.of_support_subset_isCompact
        (hasCompactSupport_wirtingerZBar hψ_cs k).isCompact
        fun z hz ↦ by
          by_contra hnot; exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot])
    exact hc.integrable_of_hasCompactSupport hcs
  rw [MeasureTheory.integral_sub hint_jk hint_kj, hibp j k, hibp k j]
  have hcomm : (fun z : ℂᵈ ↦ wirtingerZBar j (wirtingerZBar k u) z * ψ z) =
      fun z ↦ wirtingerZBar k (wirtingerZBar j u) z * ψ z := by
    ext z
    rw [wirtingerZBar_wirtingerZBar_comm hu.contDiffAt j k]
  rw [hcomm, sub_self]

/-- Weak formal adjoint relation `∑_j δ_j α_j = h` in `L²(μ_φ)`:
`⟪∂̄ u, α⟫_{H₁} = -⟪u, h⟫_{H₀}` for all `u ∈ C_c²(ℂᵈ, ℂ)`. -/
def IsWeakDbarAdj (φ : ℂᵈ → ℝ) (α : Lp ℂᵈ 2 (weightMeasure φ))
    (h : Lp ℂ 2 (weightMeasure φ)) : Prop :=
  ∀ (u : ℂᵈ → ℂ), ContDiff ℝ 2 u → HasCompactSupport u →
    (∫ z : ℂᵈ, (∑ j : Fin d, starRingEnd ℂ (wirtingerZBar j u z) * α z j) *
        (Real.exp (-φ z) : ℂ)) =
      -(∫ z : ℂᵈ, starRingEnd ℂ (u z) * h z * (Real.exp (-φ z) : ℂ))

lemma isWeakDbarAdj_iff_inner {φ : ℂᵈ → ℝ} (hφ : Continuous φ)
    {α : Lp ℂᵈ 2 (weightMeasure φ)} {h : Lp ℂ 2 (weightMeasure φ)} :
    IsWeakDbarAdj φ α h ↔
      ∀ (u : ℂᵈ → ℂ) (hu : ContDiff ℝ 2 u) (hu_cs : HasCompactSupport u),
        ⟪dbarFormLp φ hφ u (hu.of_le (by norm_num)) hu_cs, α⟫_ℂ =
          -⟪(memLp_two_weightMeasure_of_continuous_hasCompactSupport hφ
              hu.continuous hu_cs).toLp u, h⟫_ℂ := by
  constructor
  · intro hadj u hu hu_cs
    rw [inner_H1_eq hφ, inner_H0_eq hφ]
    have hcoe1 : (dbarFormLp φ hφ u (hu.of_le (by norm_num)) hu_cs : ℂᵈ → ℂᵈ) =ᵐ[volume]
        dbarForm u := (ae_eq_weightMeasure_iff hφ).mp (MemLp.coeFn_toLp _)
    have hcoe0 : ((memLp_two_weightMeasure_of_continuous_hasCompactSupport hφ
        hu.continuous hu_cs).toLp u : ℂᵈ → ℂ) =ᵐ[volume] u :=
      (ae_eq_weightMeasure_iff hφ).mp (MemLp.coeFn_toLp _)
    have hL : (∫ z : ℂᵈ, (∑ j : Fin d,
          starRingEnd ℂ (dbarFormLp φ hφ u (hu.of_le (by norm_num)) hu_cs z j) * α z j) *
            (Real.exp (-φ z) : ℂ)) =
        ∫ z : ℂᵈ, (∑ j : Fin d, starRingEnd ℂ (wirtingerZBar j u z) * α z j) *
          (Real.exp (-φ z) : ℂ) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hcoe1] with z hz
      simp only [hz, dbarForm_apply]
    have hR : (∫ z : ℂᵈ, starRingEnd ℂ
          (((memLp_two_weightMeasure_of_continuous_hasCompactSupport hφ
              hu.continuous hu_cs).toLp u) z) * h z * (Real.exp (-φ z) : ℂ)) =
        ∫ z : ℂᵈ, starRingEnd ℂ (u z) * h z * (Real.exp (-φ z) : ℂ) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hcoe0] with z hz
      rw [hz]
    rw [hL, hR]
    exact hadj u hu hu_cs
  · intro hinner u hu hu_cs
    have h1 := hinner u hu hu_cs
    rw [inner_H1_eq hφ, inner_H0_eq hφ] at h1
    have hcoe1 : (dbarFormLp φ hφ u (hu.of_le (by norm_num)) hu_cs : ℂᵈ → ℂᵈ) =ᵐ[volume]
        dbarForm u := (ae_eq_weightMeasure_iff hφ).mp (MemLp.coeFn_toLp _)
    have hcoe0 : ((memLp_two_weightMeasure_of_continuous_hasCompactSupport hφ
        hu.continuous hu_cs).toLp u : ℂᵈ → ℂ) =ᵐ[volume] u :=
      (ae_eq_weightMeasure_iff hφ).mp (MemLp.coeFn_toLp _)
    have hL : (∫ z : ℂᵈ, (∑ j : Fin d,
          starRingEnd ℂ (dbarFormLp φ hφ u (hu.of_le (by norm_num)) hu_cs z j) * α z j) *
            (Real.exp (-φ z) : ℂ)) =
        ∫ z : ℂᵈ, (∑ j : Fin d, starRingEnd ℂ (wirtingerZBar j u z) * α z j) *
          (Real.exp (-φ z) : ℂ) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hcoe1] with z hz
      simp only [hz, dbarForm_apply]
    have hR : (∫ z : ℂᵈ, starRingEnd ℂ
          (((memLp_two_weightMeasure_of_continuous_hasCompactSupport hφ
              hu.continuous hu_cs).toLp u) z) * h z * (Real.exp (-φ z) : ℂ)) =
        ∫ z : ℂᵈ, starRingEnd ℂ (u z) * h z * (Real.exp (-φ z) : ℂ) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hcoe0] with z hz
      rw [hz]
    rwa [hL, hR] at h1

lemma isWeakDbarAdj_starProjection {φ : ℂᵈ → ℝ} (hφ : Continuous φ)
    {α : Lp ℂᵈ 2 (weightMeasure φ)} {h : Lp ℂ 2 (weightMeasure φ)}
    (hadj : IsWeakDbarAdj φ α h) :
    IsWeakDbarAdj φ ((weakDbarKernel φ hφ).starProjection α) h := by
  rw [isWeakDbarAdj_iff_inner hφ] at hadj ⊢
  intro u hu hu_cs
  have hmem : dbarFormLp φ hφ u (hu.of_le (by norm_num)) hu_cs ∈ weakDbarKernel φ hφ :=
    dbarFormLp_mem_weakDbarKernel hφ hu hu_cs
  have horth : α - (weakDbarKernel φ hφ).starProjection α ∈ (weakDbarKernel φ hφ)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal α
  have hzero : ⟪dbarFormLp φ hφ u (hu.of_le (by norm_num)) hu_cs,
      α - (weakDbarKernel φ hφ).starProjection α⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp horth _ hmem
  rw [inner_sub_right, sub_eq_zero] at hzero
  rw [← hzero]
  exact hadj u hu hu_cs

/-! ### 3. Radial cutoff, unweighting, mollification, and Bochner–Kodaira a priori bound -/

/-- Smooth radial cutoff `η_R(z) = radBumpRaw ((2 R)⁻¹ • z)` equal to `1` on `closedBall 0 R`
and vanishing outside `ball 0 (2 R)`. -/
noncomputable def radCutoffR (R : ℝ) (z : ℂᵈ) : ℝ :=
  radBumpRaw ((2 * R)⁻¹ • z)

lemma contDiff_radCutoffR (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (radCutoffR (d := d) R) :=
  contDiff_radBumpRaw.comp (contDiff_const_smul (2 * R)⁻¹)

lemma radCutoffR_nonneg (R : ℝ) (z : ℂᵈ) : 0 ≤ radCutoffR R z :=
  radBumpRaw_nonneg _

lemma radCutoffR_le_one (R : ℝ) (z : ℂᵈ) : radCutoffR R z ≤ 1 :=
  radBumpRaw_le_one _

lemma radCutoffR_eq_one_of_norm_le {R : ℝ} (hR : 0 < R) {z : ℂᵈ} (hz : ‖z‖ ≤ R) :
    radCutoffR R z = 1 := by
  unfold radCutoffR
  refine radBumpRaw_eq_one_of_norm_le ?_
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : 0 < 2 * R)]
  rw [inv_mul_le_iff₀ (by positivity : 0 < 2 * R)]
  linarith

lemma radCutoffR_eq_zero_of_norm_ge {R : ℝ} (hR : 0 < R) {z : ℂᵈ} (hz : 2 * R ≤ ‖z‖) :
    radCutoffR R z = 0 := by
  unfold radCutoffR
  refine radBumpRaw_eq_zero_of_norm_ge ?_
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : 0 < 2 * R)]
  exact (le_inv_mul_iff₀ (by positivity : 0 < 2 * R)).mpr (by linarith)

lemma hasCompactSupport_radCutoffR {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (radCutoffR (d := d) R) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂᵈ) (2 * R))
    fun z hz ↦ by
      rw [mem_closedBall_zero_iff]
      by_contra hlt
      exact hz (radCutoffR_eq_zero_of_norm_ge hR (le_of_not_ge hlt))

lemma exists_bound_wirtinger_radCutoffR (d : ℕ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (R : ℝ), 1 ≤ R → ∀ (j : Fin d) (z : EuclideanSpace ℂ (Fin d)),
      ‖wirtingerZ j (fun w ↦ (radCutoffR R w : ℂ)) z‖ ≤ C₀ / R ∧
      ‖wirtingerZBar j (fun w ↦ (radCutoffR R w : ℂ)) z‖ ≤ C₀ / R := by
  obtain ⟨M, hM⟩ := ((contDiff_radBumpRaw (d := d)).continuous_fderiv
    (by simp)).bounded_above_of_compact_support (hasCompactSupport_radBumpRaw.fderiv ℝ)
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  refine ⟨M, hM_nn, fun R hR j z ↦ ?_⟩
  have hR_pos : 0 < R := by linarith
  have hfd_bound : ∀ v : EuclideanSpace ℂ (Fin d), ‖v‖ = 1 →
      ‖fderiv ℝ (fun w ↦ (radCutoffR R w : ℂ)) z v‖ ≤ M / (2 * R) := by
    intro v hv
    have hsmul : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin d) ↦ (2 * R)⁻¹ • w)
        ((2 * R)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin d))) z :=
      (hasFDerivAt_id (𝕜 := ℝ) z).const_smul (2 * R)⁻¹
    have hb_d : DifferentiableAt ℝ (radBumpRaw (d := d)) ((2 * R)⁻¹ • z) :=
      ((contDiff_radBumpRaw (d := d)).differentiable (by simp)).differentiableAt
    have hcomp1 : HasFDerivAt (radCutoffR R)
        ((fderiv ℝ (radBumpRaw (d := d)) ((2 * R)⁻¹ • z)).comp
          ((2 * R)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin d)))) z :=
      hb_d.hasFDerivAt.comp z hsmul
    have hcomp2 := (Complex.ofRealCLM.hasFDerivAt.comp z hcomp1).fderiv
    change ‖(fderiv ℝ (Complex.ofRealCLM ∘ radCutoffR R) z) v‖ ≤ M / (2 * R)
    rw [hcomp2]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      Complex.ofRealCLM_apply, Complex.norm_real]
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : 0 < 2 * R)]
    have hle := (fderiv ℝ (radBumpRaw (d := d)) ((2 * R)⁻¹ • z)).le_opNorm v
    rw [hv, mul_one] at hle
    have hleM : ‖fderiv ℝ (radBumpRaw (d := d)) ((2 * R)⁻¹ • z) v‖ ≤ M :=
      hle.trans (hM _)
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hleM (inv_nonneg.mpr (by positivity))
  have hnorm_e : ‖stdBasis (d := d) j‖ = 1 := by
    unfold stdBasis
    rw [PiLp.norm_eq_of_L2]
    simp [PiLp.single_apply, apply_ite norm]
  have hnorm_ie : ‖stdIBasis (d := d) j‖ = 1 := by
    unfold stdIBasis
    rw [PiLp.norm_eq_of_L2]
    simp [PiLp.single_apply, apply_ite norm]
  constructor
  · unfold wirtingerZ
    rw [norm_div, Complex.norm_ofNat]
    have htri := norm_sub_le (fderiv ℝ (fun w ↦ (radCutoffR R w : ℂ)) z (stdBasis j))
      (Complex.I * fderiv ℝ (fun w ↦ (radCutoffR R w : ℂ)) z (stdIBasis j))
    rw [norm_mul, Complex.norm_I, one_mul] at htri
    have h1 := hfd_bound (stdBasis j) hnorm_e
    have h2 := hfd_bound (stdIBasis j) hnorm_ie
    have hhalf : (M / (2 * R) + M / (2 * R)) / 2 ≤ M / R := by
      have : (M / (2 * R) + M / (2 * R)) / 2 = M / (2 * R) := by ring
      rw [this]
      exact div_le_div_of_nonneg_left hM_nn hR_pos (by linarith)
    exact (div_le_div_of_nonneg_right (htri.trans (add_le_add h1 h2)) (by norm_num)).trans hhalf
  · unfold wirtingerZBar
    rw [norm_div, Complex.norm_ofNat]
    have htri := norm_add_le (fderiv ℝ (fun w ↦ (radCutoffR R w : ℂ)) z (stdBasis j))
      (Complex.I * fderiv ℝ (fun w ↦ (radCutoffR R w : ℂ)) z (stdIBasis j))
    rw [norm_mul, Complex.norm_I, one_mul] at htri
    have h1 := hfd_bound (stdBasis j) hnorm_e
    have h2 := hfd_bound (stdIBasis j) hnorm_ie
    have hhalf : (M / (2 * R) + M / (2 * R)) / 2 ≤ M / R := by
      have : (M / (2 * R) + M / (2 * R)) / 2 = M / (2 * R) := by ring
      rw [this]
      exact div_le_div_of_nonneg_left hM_nn hR_pos (by linarith)
    exact (div_le_div_of_nonneg_right (htri.trans (add_le_add h1 h2)) (by norm_num)).trans hhalf

/-- If `f_ε → f` in unweighted `L²(volume)` as `ε → 0⁺` and all `f_ε`, `f` vanish outside a fixed
ball `closedBall 0 S`, then `∫ w(z) ‖f_ε(z)‖² → ∫ w(z) ‖f(z)‖²` for every continuous `w ≥ 0`. -/
private lemma tendsto_weighted_integral_sq_of_tendsto_l2 {w : ℂᵈ → ℝ}
    (hw : Continuous w) (hw_nn : ∀ z : ℂᵈ, 0 ≤ w z) {S : ℝ}
    {f_ε : ℝ → ℂᵈ → ℂ} {f : ℂᵈ → ℂ}
    (hf : MemLp f 2 volume) (hf_van : ∀ z : ℂᵈ, S < ‖z‖ → f z = 0)
    (hf_ε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), MemLp (f_ε ε) 2 volume)
    (hf_ε_van : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z : ℂᵈ, S < ‖z‖ → f_ε ε z = 0)
    (htend : Tendsto (fun ε : ℝ ↦ ∫ z : ℂᵈ, ‖f_ε ε z - f z‖ ^ 2) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε : ℝ ↦ ∫ z : ℂᵈ, w z * ‖f_ε ε z‖ ^ 2) (𝓝[>] 0)
      (𝓝 (∫ z : ℂᵈ, w z * ‖f z‖ ^ 2)) := by
  obtain ⟨W, hW⟩ := (isCompact_closedBall (0 : ℂᵈ) (max S 0)).exists_bound_of_continuousOn
    hw.continuousOn
  have hW_nn : 0 ≤ W := le_trans (norm_nonneg _) (hW 0 (by simp))
  let W₁ : ℝ := W + 1
  have hW₁_pos : 0 < W₁ := by positivity
  have hW_le : ∀ z : ℂᵈ, ‖z‖ ≤ S → w z ≤ W₁ := fun z hz ↦ by
    have hmem : z ∈ closedBall (0 : ℂᵈ) (max S 0) := by
      rw [mem_closedBall_zero_iff]; exact le_trans hz (le_max_left S 0)
    have h1 := hW z hmem
    rw [Real.norm_eq_abs, abs_of_nonneg (hw_nn z)] at h1
    linarith
  have hint_w : ∀ {g : ℂᵈ → ℂ}, MemLp g 2 volume → (∀ z : ℂᵈ, S < ‖z‖ → g z = 0) →
      Integrable (fun z : ℂᵈ ↦ w z * ‖g z‖ ^ 2) volume := by
    intro g hg hg_van
    refine (hg.norm.integrable_sq.const_mul W₁).mono'
      (hw.aestronglyMeasurable.mul (hg.aestronglyMeasurable.norm.pow 2))
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw_nn z) (sq_nonneg _))]
    by_cases hz : ‖z‖ ≤ S
    · exact mul_le_mul_of_nonneg_right (hW_le z hz) (sq_nonneg _)
    · rw [hg_van z (lt_of_not_ge hz), norm_zero, sq, mul_zero, mul_zero, mul_zero]
  have hint_wf : Integrable (fun z : ℂᵈ ↦ w z * ‖f z‖ ^ 2) volume := hint_w hf hf_van
  let I_f : ℝ := ∫ z : ℂᵈ, ‖f z‖ ^ 2
  have hI_f_nn : 0 ≤ I_f := MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  rw [Metric.tendsto_nhds] at htend ⊢
  intro η hη
  let δ : ℝ := η / (2 * W₁ * (I_f + 1))
  have hδ_pos : 0 < δ := by positivity
  let η' : ℝ := η / (2 * W₁ * (1 + δ⁻¹))
  have hη'_pos : 0 < η' := by positivity
  filter_upwards [hf_ε, hf_ε_van, htend η' hη'_pos] with ε hmem_ε hvan_ε hdist_ε
  have hdiff_lt : (∫ z : ℂᵈ, ‖f_ε ε z - f z‖ ^ 2) < η' := by
    have hnn : 0 ≤ ∫ z : ℂᵈ, ‖f_ε ε z - f z‖ ^ 2 :=
      MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
    simpa [Real.dist_eq, abs_of_nonneg hnn] using hdist_ε
  have hint_wfε : Integrable (fun z : ℂᵈ ↦ w z * ‖f_ε ε z‖ ^ 2) volume := hint_w hmem_ε hvan_ε
  have hsub_eq : (∫ z : ℂᵈ, w z * ‖f_ε ε z‖ ^ 2) - (∫ z : ℂᵈ, w z * ‖f z‖ ^ 2) =
      ∫ z : ℂᵈ, (w z * ‖f_ε ε z‖ ^ 2 - w z * ‖f z‖ ^ 2) :=
    (MeasureTheory.integral_sub hint_wfε hint_wf).symm
  rw [Real.dist_eq, hsub_eq]
  have hpt : ∀ z : ℂᵈ, ‖w z * ‖f_ε ε z‖ ^ 2 - w z * ‖f z‖ ^ 2‖ ≤
      W₁ * δ * ‖f z‖ ^ 2 + W₁ * (1 + δ⁻¹) * ‖f_ε ε z - f z‖ ^ 2 := by
    intro z
    by_cases hz : ‖z‖ ≤ S
    · rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hw_nn z), Real.norm_eq_abs]
      have hd_le : |‖f_ε ε z‖ - ‖f z‖| ≤ ‖f_ε ε z - f z‖ := abs_norm_sub_norm_le _ _
      have hsq_diff : |‖f_ε ε z‖ ^ 2 - ‖f z‖ ^ 2| ≤
          δ * ‖f z‖ ^ 2 + (1 + δ⁻¹) * ‖f_ε ε z - f z‖ ^ 2 := by
        have hfac : |‖f_ε ε z‖ ^ 2 - ‖f z‖ ^ 2| = |‖f_ε ε z‖ - ‖f z‖| * (‖f_ε ε z‖ + ‖f z‖) := by
          have : ‖f_ε ε z‖ ^ 2 - ‖f z‖ ^ 2 = (‖f_ε ε z‖ - ‖f z‖) * (‖f_ε ε z‖ + ‖f z‖) := by ring
          rw [this, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        have hsum_le : ‖f_ε ε z‖ + ‖f z‖ ≤ 2 * ‖f z‖ + |‖f_ε ε z‖ - ‖f z‖| := by
          have := le_abs_self (‖f_ε ε z‖ - ‖f z‖)
          linarith
        have hstep1 : |‖f_ε ε z‖ ^ 2 - ‖f z‖ ^ 2| ≤
            2 * ‖f z‖ * ‖f_ε ε z - f z‖ + ‖f_ε ε z - f z‖ ^ 2 := by
          rw [hfac]
          calc |‖f_ε ε z‖ - ‖f z‖| * (‖f_ε ε z‖ + ‖f z‖)
              ≤ |‖f_ε ε z‖ - ‖f z‖| * (2 * ‖f z‖ + |‖f_ε ε z‖ - ‖f z‖|) :=
                mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
            _ = 2 * ‖f z‖ * |‖f_ε ε z‖ - ‖f z‖| + |‖f_ε ε z‖ - ‖f z‖| ^ 2 := by ring
            _ ≤ 2 * ‖f z‖ * ‖f_ε ε z - f z‖ + ‖f_ε ε z - f z‖ ^ 2 := by
                have hsq := pow_le_pow_left₀ (abs_nonneg _) hd_le 2
                have hm := mul_le_mul_of_nonneg_left hd_le (by positivity : 0 ≤ 2 * ‖f z‖)
                linarith
        have hamgm : 2 * ‖f z‖ * ‖f_ε ε z - f z‖ ≤
            δ * ‖f z‖ ^ 2 + δ⁻¹ * ‖f_ε ε z - f z‖ ^ 2 := by
          have hsq := sq_nonneg (δ * ‖f z‖ - ‖f_ε ε z - f z‖)
          have hmul : 0 ≤ δ⁻¹ * (δ * ‖f z‖ - ‖f_ε ε z - f z‖) ^ 2 :=
            mul_nonneg (inv_nonneg.mpr hδ_pos.le) hsq
          have hexp : δ⁻¹ * (δ * ‖f z‖ - ‖f_ε ε z - f z‖) ^ 2 =
              δ * ‖f z‖ ^ 2 - 2 * ‖f z‖ * ‖f_ε ε z - f z‖ + δ⁻¹ * ‖f_ε ε z - f z‖ ^ 2 := by
            field_simp [hδ_pos.ne']; ring
          linarith
        linarith
      calc w z * |‖f_ε ε z‖ ^ 2 - ‖f z‖ ^ 2|
          ≤ W₁ * (δ * ‖f z‖ ^ 2 + (1 + δ⁻¹) * ‖f_ε ε z - f z‖ ^ 2) :=
            mul_le_mul (hW_le z hz) hsq_diff (abs_nonneg _) hW₁_pos.le
        _ = W₁ * δ * ‖f z‖ ^ 2 + W₁ * (1 + δ⁻¹) * ‖f_ε ε z - f z‖ ^ 2 := by ring
    · rw [hf_van z (lt_of_not_ge hz), hvan_ε z (lt_of_not_ge hz)]
      simp only [norm_zero, sq, mul_zero, sub_self]
      positivity
  have hint_dom1 : Integrable (fun z : ℂᵈ ↦ W₁ * δ * ‖f z‖ ^ 2) volume :=
    hf.norm.integrable_sq.const_mul _
  have hint_dom2 : Integrable (fun z : ℂᵈ ↦ W₁ * (1 + δ⁻¹) * ‖f_ε ε z - f z‖ ^ 2) volume :=
    (hmem_ε.sub hf).norm.integrable_sq.const_mul _
  have hnorm_le : |∫ z : ℂᵈ, (w z * ‖f_ε ε z‖ ^ 2 - w z * ‖f z‖ ^ 2)| ≤
      W₁ * δ * I_f + W₁ * (1 + δ⁻¹) * (∫ z : ℂᵈ, ‖f_ε ε z - f z‖ ^ 2) := by
    have h1 := (MeasureTheory.norm_integral_le_integral_norm _).trans
      (MeasureTheory.integral_mono (hint_wfε.sub hint_wf).norm (hint_dom1.add hint_dom2) hpt)
    rw [Real.norm_eq_abs] at h1
    have h2 : (∫ z : ℂᵈ, (W₁ * δ * ‖f z‖ ^ 2 + W₁ * (1 + δ⁻¹) * ‖f_ε ε z - f z‖ ^ 2)) =
        W₁ * δ * I_f + W₁ * (1 + δ⁻¹) * (∫ z : ℂᵈ, ‖f_ε ε z - f z‖ ^ 2) := by
      rw [MeasureTheory.integral_add hint_dom1 hint_dom2, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul]
    exact h1.trans_eq h2
  have ht1 : W₁ * δ * I_f < η / 2 := by
    have hlt : W₁ * δ * I_f < W₁ * δ * (I_f + 1) := by
      have : 0 < W₁ * δ := by positivity
      linarith
    have heq : W₁ * δ * (I_f + 1) = η / 2 := by
      dsimp only [δ]
      field_simp [hW₁_pos.ne', show I_f + 1 ≠ 0 by positivity]
    linarith
  have ht2 : W₁ * (1 + δ⁻¹) * (∫ z : ℂᵈ, ‖f_ε ε z - f z‖ ^ 2) < η / 2 := by
    have hpos : 0 < W₁ * (1 + δ⁻¹) := by positivity
    have hlt := mul_lt_mul_of_pos_left hdiff_lt hpos
    have heq : W₁ * (1 + δ⁻¹) * η' = η / 2 := by
      dsimp only [η']
      field_simp [hW₁_pos.ne', show 1 + δ⁻¹ ≠ 0 by positivity]
    linarith
  linarith

/-- Unweighted weak `∂̄*_φ` identity: testing `IsWeakDbarAdj` with `u = conj(v) e^φ` yields a
constant-coefficient weak divergence identity for `α`. -/
private lemma unweighted_weakDbarAdj {φ : ℂᵈ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {α : Lp ℂᵈ 2 (weightMeasure φ)} {h : Lp ℂ 2 (weightMeasure φ)}
    (hadj : IsWeakDbarAdj φ α h) {v : ℂᵈ → ℂ} (hv : ContDiff ℝ 2 v)
    (hv_cs : HasCompactSupport v) :
    (∫ z : ℂᵈ, ∑ j : Fin d, wirtingerZ j v z * α z j) =
      -(∫ z : ℂᵈ, v z * (h z + ∑ j : Fin d, wirtingerZ j (fun w ↦ (φ w : ℂ)) z * α z j)) := by
  let u : ℂᵈ → ℂ := fun z ↦ starRingEnd ℂ (v z) * (Real.exp (φ z) : ℂ)
  have hu : ContDiff ℝ 2 u :=
    (Complex.conjCLE.contDiff.comp hv).mul
      (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hφ))
  have hu_cs : HasCompactSupport u :=
    HasCompactSupport.of_support_subset_isCompact hv_cs.isCompact fun z hz ↦ by
      by_contra hnot; exact hz (by simp [u, image_eq_zero_of_notMem_tsupport hnot])
  have h1 := hadj u hu hu_cs
  have hL : ∀ z : ℂᵈ,
      (∑ j : Fin d, starRingEnd ℂ (wirtingerZBar j u z) * α z j) * (Real.exp (-φ z) : ℂ) =
        (∑ j : Fin d, wirtingerZ j v z * α z j) +
          v z * (∑ j : Fin d, wirtingerZ j (fun w ↦ (φ w : ℂ)) z * α z j) := by
    intro z
    have hconj_u : (fun w : ℂᵈ ↦ starRingEnd ℂ (u w)) =
        fun w ↦ v w * (Real.exp (φ w) : ℂ) := by
      ext w; simp only [u, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    have hexp_d : DifferentiableAt ℝ (fun w : ℂᵈ ↦ (Real.exp (φ w) : ℂ)) z :=
      Complex.ofRealCLM.differentiableAt.comp z
        (Real.differentiableAt_exp.comp z (hφ.differentiable (by simp)).differentiableAt)
    have hZexp : ∀ j : Fin d, wirtingerZ j (fun w ↦ (Real.exp (φ w) : ℂ)) z =
        wirtingerZ j (fun w ↦ (φ w : ℂ)) z * (Real.exp (φ z) : ℂ) := by
      intro j
      have hneg := wirtingerZ_exp_neg_ofReal (φ := fun w ↦ -φ w) (z := z)
        ((hφ.differentiable (by simp)).differentiableAt.neg) j
      have he1 : (fun w : ℂᵈ ↦ (Real.exp (- -φ w) : ℂ)) = fun w ↦ (Real.exp (φ w) : ℂ) := by
        ext w; simp
      have he2 : (fun w : ℂᵈ ↦ ((-φ w : ℝ) : ℂ)) = fun w ↦ (-1 : ℂ) * (φ w : ℂ) := by
        ext w; simp
      have hφc : DifferentiableAt ℝ (fun w : ℂᵈ ↦ (φ w : ℂ)) z :=
        Complex.ofRealCLM.differentiableAt.comp z (hφ.differentiable (by simp)).differentiableAt
      rw [he1, he2, wirtingerZ_const_mul hφc, neg_neg] at hneg
      rw [hneg]; ring
    have hterm : ∀ j : Fin d, starRingEnd ℂ (wirtingerZBar j u z) * (Real.exp (-φ z) : ℂ) =
        wirtingerZ j v z + v z * wirtingerZ j (fun w ↦ (φ w : ℂ)) z := by
      intro j
      rw [← wirtingerZ_conj (hu.differentiable (by simp)).differentiableAt j, hconj_u,
        wirtingerZ_mul (hv.differentiable (by simp)).differentiableAt hexp_d j, hZexp j]
      have hexp1 : (Real.exp (φ z) : ℂ) * (Real.exp (-φ z) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
      calc (wirtingerZ j v z * (Real.exp (φ z) : ℂ) +
              v z * (wirtingerZ j (fun w ↦ (φ w : ℂ)) z * (Real.exp (φ z) : ℂ))) *
              (Real.exp (-φ z) : ℂ)
          = (wirtingerZ j v z + v z * wirtingerZ j (fun w ↦ (φ w : ℂ)) z) *
              ((Real.exp (φ z) : ℂ) * (Real.exp (-φ z) : ℂ)) := by ring
        _ = wirtingerZ j v z + v z * wirtingerZ j (fun w ↦ (φ w : ℂ)) z := by rw [hexp1, mul_one]
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc starRingEnd ℂ (wirtingerZBar j u z) * α z j * (Real.exp (-φ z) : ℂ)
        = (starRingEnd ℂ (wirtingerZBar j u z) * (Real.exp (-φ z) : ℂ)) * α z j := by ring
      _ = (wirtingerZ j v z + v z * wirtingerZ j (fun w ↦ (φ w : ℂ)) z) * α z j := by rw [hterm j]
      _ = wirtingerZ j v z * α z j + v z * (wirtingerZ j (fun w ↦ (φ w : ℂ)) z * α z j) := by ring
  have hR : ∀ z : ℂᵈ, starRingEnd ℂ (u z) * h z * (Real.exp (-φ z) : ℂ) = v z * h z := by
    intro z
    simp only [u, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    have hexp1 : (Real.exp (φ z) : ℂ) * (Real.exp (-φ z) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    calc v z * (Real.exp (φ z) : ℂ) * h z * (Real.exp (-φ z) : ℂ)
        = v z * h z * ((Real.exp (φ z) : ℂ) * (Real.exp (-φ z) : ℂ)) := by ring
      _ = v z * h z := by rw [hexp1, mul_one]
  simp_rw [hL, hR] at h1
  have hloc_int : ∀ (f : ℂᵈ → ℂ), MemLp f 2 (weightMeasure φ) →
      ∀ (g : ℂᵈ → ℂ), Continuous g → HasCompactSupport g →
        Integrable (fun z : ℂᵈ ↦ g z * f z) volume := by
    intro f hf g hg hg_cs
    let gfun : ℂᵈ → ℂ := fun z ↦ starRingEnd ℂ (g z) * (Real.exp (φ z) : ℂ)
    have hgfun_cont : Continuous gfun :=
      (Complex.conjCLE.continuous.comp hg).mul
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφ.continuous))
    have hgfun_cs : HasCompactSupport gfun :=
      HasCompactSupport.of_support_subset_isCompact hg_cs.isCompact fun z hz ↦ by
        by_contra hnot; exact hz (by simp [gfun, image_eq_zero_of_notMem_tsupport hnot])
    have g_Lp : MemLp gfun 2 (weightMeasure φ) :=
      memLp_two_weightMeasure_of_continuous_hasCompactSupport hφ.continuous hgfun_cont hgfun_cs
    have hint := (integrable_weightMeasure_iff hφ.continuous).mp
      (L2.integrable_inner (𝕜 := ℂ) (g_Lp.toLp gfun) (hf.toLp f))
    refine hint.congr ?_
    have hcoe1 : (g_Lp.toLp gfun : ℂᵈ → ℂ) =ᵐ[volume] gfun :=
      (ae_eq_weightMeasure_iff hφ.continuous).mp (MemLp.coeFn_toLp _)
    have hcoe2 : (hf.toLp f : ℂᵈ → ℂ) =ᵐ[volume] f :=
      (ae_eq_weightMeasure_iff hφ.continuous).mp (MemLp.coeFn_toLp _)
    filter_upwards [hcoe1, hcoe2] with z hz1 hz2
    rw [hz1, hz2, RCLike.inner_apply, Complex.real_smul]
    dsimp only [gfun]
    rw [map_mul, Complex.conj_conj, Complex.conj_ofReal]
    have hexp1 : (Real.exp (φ z) : ℂ) * (Real.exp (-φ z) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    calc (Real.exp (-φ z) : ℂ) * (f z * (g z * (Real.exp (φ z) : ℂ)))
        = g z * f z * ((Real.exp (φ z) : ℂ) * (Real.exp (-φ z) : ℂ)) := by ring
      _ = g z * f z := by rw [hexp1, mul_one]
  have hα_comp : ∀ j : Fin d, MemLp (fun z : ℂᵈ ↦ α z j) 2 (weightMeasure φ) := by
    intro j
    exact memLp_coord α j
  have hint_a : Integrable (fun z : ℂᵈ ↦ ∑ j : Fin d, wirtingerZ j v z * α z j) volume :=
    integrable_finsetSum _ fun j _ ↦
      hloc_int _ (hα_comp j) _ (continuous_wirtingerZ (hv.of_le (by norm_num)) j)
        (hasCompactSupport_wirtingerZ hv_cs j)
  have hint_b : Integrable (fun z : ℂᵈ ↦
      v z * ∑ j : Fin d, wirtingerZ j (fun w ↦ (φ w : ℂ)) z * α z j) volume := by
    have heq : (fun z : ℂᵈ ↦ v z * ∑ j : Fin d, wirtingerZ j (fun w ↦ (φ w : ℂ)) z * α z j) =
        fun z ↦ ∑ j : Fin d, (v z * wirtingerZ j (fun w ↦ (φ w : ℂ)) z) * α z j := by
      ext z; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]
    refine integrable_finsetSum _ fun j _ ↦ hloc_int _ (hα_comp j) _
      (hv.continuous.mul (continuous_wirtingerZ (Complex.ofRealCLM.contDiff.comp
        (hφ.of_le (by norm_num))) j))
      (HasCompactSupport.of_support_subset_isCompact hv_cs.isCompact fun z hz ↦ by
        by_contra hnot; exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot]))
  have hint_vh : Integrable (fun z : ℂᵈ ↦ v z * h z) volume :=
    hloc_int _ (Lp.memLp h) _ hv.continuous hv_cs
  rw [MeasureTheory.integral_add hint_a hint_b] at h1
  have hsplit : (fun z : ℂᵈ ↦
        v z * (h z + ∑ j : Fin d, wirtingerZ j (fun w ↦ (φ w : ℂ)) z * α z j)) =
      fun z ↦ v z * h z + v z * ∑ j : Fin d, wirtingerZ j (fun w ↦ (φ w : ℂ)) z * α z j := by
    ext z; ring
  rw [hsplit, MeasureTheory.integral_add hint_vh hint_b]
  linear_combination h1

/-- Fixed-ball Bochner–Kodaira estimate for weak solutions `(α, h)` with `α ∈ ker(∂̄)` and
`IsWeakDbarAdj φ α h`: for every `R₀ ≥ 1`,
`∫_{closedBall 0 R₀} c(z) ∑_j ‖α_j(z)‖² e^{-φ(z)} ≤ ‖h‖²`. -/
private lemma integral_closedBall_levi_le_of_weakDbarKernel_weakDbarAdj
    {φ c : ℂᵈ → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : Continuous c) (hc_nn : ∀ z : ℂᵈ, 0 ≤ c z)
    (hlevi : ∀ (z : ℂᵈ) (w : Fin d → ℂ),
      c z * (∑ j : Fin d, ‖w j‖ ^ 2) ≤
        (∑ j : Fin d, ∑ k : Fin d,
          starRingEnd ℂ (w j) * MetaMathlibExt.complexHessian φ z k j * w k).re)
    {α : Lp ℂᵈ 2 (weightMeasure φ)} {h : Lp ℂ 2 (weightMeasure φ)}
    (hα_ker : α ∈ weakDbarKernel φ hφ.continuous) (hadj : IsWeakDbarAdj φ α h)
    {R₀ : ℝ} (hR₀ : 1 ≤ R₀) :
    (∫ z in closedBall (0 : ℂᵈ) R₀, c z * (∑ j : Fin d, ‖α z j‖ ^ 2) * Real.exp (-φ z)) ≤
      ‖h‖ ^ 2 := by
  have hφ_c1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hφ_cont : Continuous φ := hφ.continuous
  have hα_comp : ∀ j : Fin d, MemLp (fun z : ℂᵈ ↦ α z j) 2 (weightMeasure φ) := fun j ↦
    memLp_coord α j
  -- Helper: any smooth compactly supported function times a `weightMeasure` L² function is L²(vol)
  have hmul_vol_l2 : ∀ {S : ℝ} {q : ℂᵈ → ℂ} {f : ℂᵈ → ℂ},
      Continuous q → (∀ z : ℂᵈ, S < ‖z‖ → q z = 0) → MemLp f 2 (weightMeasure φ) →
        MemLp (fun z : ℂᵈ ↦ q z * f z) 2 volume := by
    intro S q f hq hq_van hf
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂᵈ) (max S 0)).exists_bound_of_continuousOn
      hq.continuousOn
    have hM_nn : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simp))
    have hmem_w : MemLp (fun z : ℂᵈ ↦ q z * f z) 2 (weightMeasure φ) := by
      rw [memLp_two_weightMeasure_iff hφ_cont] at hf ⊢
      refine ⟨hq.aestronglyMeasurable.mul hf.1, (hf.2.const_mul (M ^ 2)).mono'
        ((hq.aestronglyMeasurable.mul hf.1).norm.pow 2 |>.mul
          (Real.continuous_exp.comp hφ_cont.neg).aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ ?_)⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      by_cases hz : ‖z‖ ≤ S
      · have hq_le : ‖q z‖ ≤ M :=
          hM z (by rw [mem_closedBall_zero_iff]; exact le_trans hz (le_max_left S 0))
        rw [norm_mul, mul_pow]
        calc ‖q z‖ ^ 2 * ‖f z‖ ^ 2 * Real.exp (-φ z)
            ≤ M ^ 2 * ‖f z‖ ^ 2 * Real.exp (-φ z) := by
              have hsq := pow_le_pow_left₀ (norm_nonneg _) hq_le 2
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (sq_nonneg _))
                (Real.exp_pos _).le
          _ = M ^ 2 * (‖f z‖ ^ 2 * Real.exp (-φ z)) := by ring
      · rw [hq_van z (lt_of_not_ge hz), zero_mul, norm_zero, sq, mul_zero, zero_mul]
        exact mul_nonneg (sq_nonneg M) (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    exact memLp_two_volume_of_memLp_weightMeasure_of_vanish hφ_cont hmem_w (R := S) fun z hz ↦ by
      rw [hq_van z hz, zero_mul]
  -- Step 1: For every `R ≥ R₀`, prove the cutoff estimate at scale `R` by mollifying (ε → 0⁺)
  have hcutoff_est : ∀ R : ℝ, R₀ ≤ R →
      (∫ z in closedBall (0 : ℂᵈ) R₀, c z * (∑ j : Fin d, ‖α z j‖ ^ 2) * Real.exp (-φ z)) ≤
        (∫ z : ℂᵈ, ‖(radCutoffR R z : ℂ) * h z +
            ∑ j : Fin d, wirtingerZ j (fun w ↦ (radCutoffR R w : ℂ)) z * α z j‖ ^ 2 *
            Real.exp (-φ z)) +
          (1 / 2 : ℝ) * ∑ j : Fin d, ∑ k : Fin d,
            ∫ z : ℂᵈ, ‖wirtingerZBar j (fun w ↦ (radCutoffR R w : ℂ)) z * α z k -
              wirtingerZBar k (fun w ↦ (radCutoffR R w : ℂ)) z * α z j‖ ^ 2 *
              Real.exp (-φ z) := by
    intro R hR_ge
    have hR_pos : 0 < R := by linarith
    let ηR : ℂᵈ → ℂ := fun z ↦ (radCutoffR R z : ℂ)
    have hηR_c : ContDiff ℝ (⊤ : ℕ∞) ηR :=
      Complex.ofRealCLM.contDiff.comp (contDiff_radCutoffR R)
    have hηR_cs : HasCompactSupport ηR :=
      HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_radCutoffR hR_pos).isCompact
        fun z hz ↦ by by_contra hnot; exact hz (by simp [ηR, image_eq_zero_of_notMem_tsupport hnot])
    have hηR_van : ∀ z : ℂᵈ, 2 * R < ‖z‖ → ηR z = 0 := fun z hz ↦ by
      simp [ηR, radCutoffR_eq_zero_of_norm_ge hR_pos hz.le]
    have hdηR_van : ∀ (j : Fin d) (z : ℂᵈ), 2 * R < ‖z‖ →
        wirtingerZ j ηR z = 0 ∧ wirtingerZBar j ηR z = 0 := by
      intro j z hz
      have hev : ηR =ᶠ[𝓝 z] 0 := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by linarith : 0 < ‖z‖ - 2 * R))]
          with w hw
        have hd : ‖w - z‖ < ‖z‖ - 2 * R := mem_ball_iff_norm.mp hw
        have hgt : 2 * R < ‖w‖ := by
          have := norm_sub_norm_le z w
          rw [norm_sub_rev z w] at this
          linarith
        exact hηR_van w hgt
      have hfd0 : fderiv ℝ ηR z = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply 0
      simp [wirtingerZ, wirtingerZBar, hfd0]
    let αR : Fin d → ℂᵈ → ℂ := fun j z ↦ ηR z * α z j
    let BR : Fin d → Fin d → ℂᵈ → ℂ := fun j k z ↦
      wirtingerZBar j ηR z * α z k - wirtingerZBar k ηR z * α z j
    let gR : ℂᵈ → ℂ := fun z ↦
      ηR z * h z + (∑ j : Fin d, wirtingerZ j (fun w ↦ (φ w : ℂ)) z * αR j z) +
        ∑ j : Fin d, wirtingerZ j ηR z * α z j
    let hR_tgt : ℂᵈ → ℂ := fun z ↦ ηR z * h z + ∑ j : Fin d, wirtingerZ j ηR z * α z j
    have hαR_l2 : ∀ j : Fin d, MemLp (αR j) 2 volume := fun j ↦
      hmul_vol_l2 hηR_c.continuous hηR_van (hα_comp j)
    have hBR_l2 : ∀ j k : Fin d, MemLp (BR j k) 2 volume := fun j k ↦
      (hmul_vol_l2 (continuous_wirtingerZBar (hηR_c.of_le (by simp)) j)
        (fun z hz ↦ (hdηR_van j z hz).2) (hα_comp k)).sub
      (hmul_vol_l2 (continuous_wirtingerZBar (hηR_c.of_le (by simp)) k)
        (fun z hz ↦ (hdηR_van k z hz).2) (hα_comp j))
    have hsum_mem : ∀ (f : Fin d → ℂᵈ → ℂ), (∀ j, MemLp (f j) 2 volume) →
        MemLp (fun z : ℂᵈ ↦ ∑ j : Fin d, f j z) 2 volume := by
      intro f hf
      have heq : (fun z : ℂᵈ ↦ ∑ j : Fin d, f j z) = ∑ j : Fin d, f j := by
        ext z; simp
      rw [heq]
      exact memLp_finsetSum' (Finset.univ : Finset (Fin d)) fun j _ ↦ hf j
    have hgR_l2 : MemLp gR 2 volume := by
      have h1 : MemLp (fun z : ℂᵈ ↦ ηR z * h z) 2 volume :=
        hmul_vol_l2 hηR_c.continuous hηR_van (Lp.memLp h)
      have h2 : MemLp (fun z : ℂᵈ ↦ ∑ j : Fin d, wirtingerZ j (fun w ↦ (φ w : ℂ)) z * αR j z)
          2 volume := by
        refine hsum_mem _ fun j ↦ ?_
        have heq : (fun z : ℂᵈ ↦ wirtingerZ j (fun w ↦ (φ w : ℂ)) z * αR j z) =
            fun z ↦ (wirtingerZ j (fun w ↦ (φ w : ℂ)) z * ηR z) * α z j := by
          ext z; dsimp [αR]; ring
        rw [heq]
        exact hmul_vol_l2 (S := 2 * R)
          ((continuous_wirtingerZ (Complex.ofRealCLM.contDiff.comp hφ_c1) j).mul hηR_c.continuous)
          (fun z hz ↦ by simp [hηR_van z hz]) (hα_comp j)
      have h3 : MemLp (fun z : ℂᵈ ↦ ∑ j : Fin d, wirtingerZ j ηR z * α z j) 2 volume :=
        hsum_mem _ fun j ↦
          hmul_vol_l2 (continuous_wirtingerZ (hηR_c.of_le (by simp)) j)
            (fun z hz ↦ (hdηR_van j z hz).1) (hα_comp j)
      exact (h1.add h2).add h3
    have hhR_l2 : MemLp hR_tgt 2 volume :=
      (hmul_vol_l2 hηR_c.continuous hηR_van (Lp.memLp h)).add
        (hsum_mem _ fun j ↦
          hmul_vol_l2 (continuous_wirtingerZ (hηR_c.of_le (by simp)) j)
            (fun z hz ↦ (hdηR_van j z hz).1) (hα_comp j))
    -- Weak ∂̄ identity for `αR`
    have hweak_dbar_αR : ∀ (j k : Fin d) (ψ : ℂᵈ → ℂ),
        ContDiff ℝ 2 ψ → HasCompactSupport ψ →
          (∫ w : ℂᵈ, (αR k w * wirtingerZBar j ψ w - αR j w * wirtingerZBar k ψ w)) =
            -(∫ w : ℂᵈ, BR j k w * ψ w) := by
      intro j k ψ hψ hψ_cs
      have hηψ_c2 : ContDiff ℝ 2 (fun w : ℂᵈ ↦ ηR w * ψ w) :=
        (hηR_c.of_le (by simp)).mul hψ
      have hηψ_cs : HasCompactSupport (fun w : ℂᵈ ↦ ηR w * ψ w) :=
        HasCompactSupport.of_support_subset_isCompact hψ_cs.isCompact fun w hw ↦ by
          by_contra hnot; exact hw (by simp [image_eq_zero_of_notMem_tsupport hnot])
      have hker0 := (mem_weakDbarKernel_iff hφ_cont).mp hα_ker j k _ hηψ_c2 hηψ_cs
      have hsplit : (fun w : ℂᵈ ↦ α w k * wirtingerZBar j (fun x ↦ ηR x * ψ x) w -
            α w j * wirtingerZBar k (fun x ↦ ηR x * ψ x) w) =
          fun w ↦ (αR k w * wirtingerZBar j ψ w - αR j w * wirtingerZBar k ψ w) +
            BR j k w * ψ w := by
        ext w
        rw [wirtingerZBar_mul ((hηR_c.differentiable (by simp)).differentiableAt)
          ((hψ.differentiable (by simp)).differentiableAt) j,
          wirtingerZBar_mul ((hηR_c.differentiable (by simp)).differentiableAt)
          ((hψ.differentiable (by simp)).differentiableAt) k]
        dsimp only [αR, BR]; ring
      rw [hsplit] at hker0
      have hint1 : Integrable (fun w : ℂᵈ ↦
          αR k w * wirtingerZBar j ψ w - αR j w * wirtingerZBar k ψ w) volume := by
        have hia : Integrable (fun w : ℂᵈ ↦ αR k w * wirtingerZBar j ψ w) volume := by
          have hmem : MemLp (wirtingerZBar j ψ) 2 volume :=
            (continuous_wirtingerZBar (hψ.of_le (by norm_num)) j).memLp_of_hasCompactSupport
              (hasCompactSupport_wirtingerZBar hψ_cs j)
          exact (hαR_l2 k).integrable_mul hmem
        have hib : Integrable (fun w : ℂᵈ ↦ αR j w * wirtingerZBar k ψ w) volume := by
          have hmem : MemLp (wirtingerZBar k ψ) 2 volume :=
            (continuous_wirtingerZBar (hψ.of_le (by norm_num)) k).memLp_of_hasCompactSupport
              (hasCompactSupport_wirtingerZBar hψ_cs k)
          exact (hαR_l2 j).integrable_mul hmem
        exact hia.sub hib
      have hint2 : Integrable (fun w : ℂᵈ ↦ BR j k w * ψ w) volume :=
        (hBR_l2 j k).integrable_mul (hψ.continuous.memLp_of_hasCompactSupport (p := 2) hψ_cs)
      rw [MeasureTheory.integral_add hint1 hint2] at hker0
      exact eq_neg_of_add_eq_zero_left hker0
    -- Unweighted weak divergence identity for `αR`
    have hweak_div_αR : ∀ (v : ℂᵈ → ℂ), ContDiff ℝ 2 v → HasCompactSupport v →
        (∫ w : ℂᵈ, ∑ j : Fin d, wirtingerZ j v w * αR j w) = -(∫ w : ℂᵈ, v w * gR w) := by
      intro v hv hv_cs
      have hηv_c2 : ContDiff ℝ 2 (fun w : ℂᵈ ↦ ηR w * v w) :=
        (hηR_c.of_le (by simp)).mul hv
      have hηv_cs : HasCompactSupport (fun w : ℂᵈ ↦ ηR w * v w) :=
        HasCompactSupport.of_support_subset_isCompact hv_cs.isCompact fun w hw ↦ by
          by_contra hnot; exact hw (by simp [image_eq_zero_of_notMem_tsupport hnot])
      have huw := unweighted_weakDbarAdj hφ hadj hηv_c2 hηv_cs
      have hL : (fun w : ℂᵈ ↦ ∑ j : Fin d, wirtingerZ j (fun x ↦ ηR x * v x) w * α w j) =
          fun w ↦ (∑ j : Fin d, wirtingerZ j v w * αR j w) +
            v w * (∑ j : Fin d, wirtingerZ j ηR w * α w j) := by
        ext w
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [wirtingerZ_mul ((hηR_c.differentiable (by simp)).differentiableAt)
          ((hv.differentiable (by simp)).differentiableAt) j]
        dsimp only [αR]; ring
      have hR : (fun w : ℂᵈ ↦ (ηR w * v w) *
            (h w + ∑ j : Fin d, wirtingerZ j (fun x ↦ (φ x : ℂ)) w * α w j)) =
          fun w ↦ v w * (ηR w * h w +
            ∑ j : Fin d, wirtingerZ j (fun x ↦ (φ x : ℂ)) w * αR j w) := by
        ext w
        have : (ηR w * v w) * ∑ j : Fin d, wirtingerZ j (fun x ↦ (φ x : ℂ)) w * α w j =
            v w * ∑ j : Fin d, wirtingerZ j (fun x ↦ (φ x : ℂ)) w * αR j w := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [αR]; ring
        linear_combination this
      rw [hL, hR] at huw
      have hint1 : Integrable (fun w : ℂᵈ ↦ ∑ j : Fin d, wirtingerZ j v w * αR j w) volume :=
        integrable_finsetSum _ fun j _ ↦
          ((continuous_wirtingerZ (hv.of_le (by norm_num)) j).memLp_of_hasCompactSupport (p := 2)
            (hasCompactSupport_wirtingerZ hv_cs j)).integrable_mul (hαR_l2 j)
      have hint2 : Integrable (fun w : ℂᵈ ↦ v w * ∑ j : Fin d, wirtingerZ j ηR w * α w j) volume :=
        (hv.continuous.memLp_of_hasCompactSupport (p := 2) hv_cs).integrable_mul
          (hsum_mem _ fun j ↦
            hmul_vol_l2 (continuous_wirtingerZ (hηR_c.of_le (by simp)) j)
              (fun z hz ↦ (hdηR_van j z hz).1) (hα_comp j))
      have hint3 : Integrable (fun w : ℂᵈ ↦ v w * (ηR w * h w +
          ∑ j : Fin d, wirtingerZ j (fun x ↦ (φ x : ℂ)) w * αR j w)) volume := by
        have hmem : MemLp (fun w : ℂᵈ ↦ ηR w * h w +
            ∑ j : Fin d, wirtingerZ j (fun x ↦ (φ x : ℂ)) w * αR j w) 2 volume :=
          (hmul_vol_l2 hηR_c.continuous hηR_van (Lp.memLp h)).add
            (hsum_mem _ fun j ↦ by
              have heq : (fun w : ℂᵈ ↦ wirtingerZ j (fun x ↦ (φ x : ℂ)) w * αR j w) =
                  fun w ↦ (wirtingerZ j (fun x ↦ (φ x : ℂ)) w * ηR w) * α w j := by
                ext w; dsimp [αR]; ring
              rw [heq]
              exact hmul_vol_l2 (S := 2 * R)
                ((continuous_wirtingerZ (Complex.ofRealCLM.contDiff.comp hφ_c1) j).mul
                  hηR_c.continuous)
                (fun z hz ↦ by simp [hηR_van z hz]) (hα_comp j))
        exact (hv.continuous.memLp_of_hasCompactSupport (p := 2) hv_cs).integrable_mul hmem
      rw [MeasureTheory.integral_add hint1 hint2] at huw
      have hgR_split : (fun w : ℂᵈ ↦ v w * gR w) =
          fun w ↦ v w * (ηR w * h w + ∑ j : Fin d, wirtingerZ j (fun x ↦ (φ x : ℂ)) w * αR j w) +
            v w * ∑ j : Fin d, wirtingerZ j ηR w * α w j := by
        ext w; dsimp only [gR]; ring
      rw [hgR_split, MeasureTheory.integral_add hint3 hint2]
      linear_combination huw
    -- Now mollify `αR` at scale `ε ∈ (0, 1]` and apply `bochner_kodaira_inequality`
    let αRε : ℝ → Fin d → ℂᵈ → ℂ := fun ε j ↦ mollify ε (αR j)
    let divRε : ℝ → ℂᵈ → ℂ := fun ε z ↦ ∑ j : Fin d, dbarAdj φ j (αRε ε j) z
    let S : ℝ := 2 * R + 1
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    have hbk_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (∑ j : Fin d, ∫ z : ℂᵈ, (c z * Real.exp (-φ z)) * ‖αRε ε j z‖ ^ 2) ≤
          (∫ z : ℂᵈ, Real.exp (-φ z) * ‖divRε ε z‖ ^ 2) +
            (1 / 2 : ℝ) * ∑ j : Fin d, ∑ k : Fin d,
              ∫ z : ℂᵈ, Real.exp (-φ z) * ‖mollify ε (BR j k) z‖ ^ 2 := by
      filter_upwards [hIoo] with ε hε
      have hε_pos : 0 < ε := hε.1
      have hαR_cs : ∀ j : Fin d, HasCompactSupport (αR j) := fun j ↦
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂᵈ) (2 * R))
          fun z hz ↦ by
            rw [mem_closedBall_zero_iff]
            by_contra hlt; exact hz (by simp [αR, hηR_van z (lt_of_not_ge hlt)])
      have hbk := bochner_kodaira_inequality hφ hc hlevi
        (α := αRε ε)
        (fun j ↦ (contDiff_mollify hε_pos
          ((hαR_l2 j).locallyIntegrable (by norm_num))).of_le (by simp))
        (fun j ↦ hasCompactSupport_mollify hε_pos (hαR_cs j))
      -- Identify `∂̄_j (αRε k) - ∂̄_k (αRε j) = mollify ε (BR j k)`
      have hdbar_eq : ∀ j k z,
          wirtingerZBar j (αRε ε k) z - wirtingerZBar k (αRε ε j) z = mollify ε (BR j k) z := by
        intro j k z
        rw [wirtingerZBar_mollify hε_pos ((hαR_l2 k).locallyIntegrable (by norm_num)) j z,
          wirtingerZBar_mollify hε_pos ((hαR_l2 j).locallyIntegrable (by norm_num)) k z]
        let ψz : ℂᵈ → ℂ := fun w ↦ (radMoll ε (z - w) : ℂ)
        have hψz_c2 : ContDiff ℝ 2 ψz :=
          Complex.ofRealCLM.contDiff.comp
            (((contDiff_radMoll ε).of_le (by simp)).comp (contDiff_const.sub contDiff_id))
        have hψz_cs : HasCompactSupport ψz :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z ε) fun w hw ↦ by
            rw [mem_closedBall_iff_norm]
            by_contra hlt
            have hge : ε ≤ ‖z - w‖ := by rw [norm_sub_rev]; linarith
            exact hw (by simp [ψz, radMoll_eq_zero_of_norm_ge hε_pos hge])
        have hint_a : Integrable (fun w : ℂᵈ ↦
            wirtingerZBar j (fun u ↦ (radMoll ε u : ℂ)) (z - w) * αR k w) volume := by
          have h1 : Integrable (fun w : ℂᵈ ↦ (-wirtingerZBar j ψz w) * αR k w) volume :=
            ((continuous_wirtingerZBar (hψz_c2.of_le (by norm_num))
              j).neg.memLp_of_hasCompactSupport (p := 2)
              (hasCompactSupport_wirtingerZBar hψz_cs j).neg).integrable_mul (hαR_l2 k)
          refine h1.congr (Eventually.of_forall fun w ↦ ?_)
          dsimp only [ψz]
          rw [wirtingerZBar_radMoll_sub ε j z w, neg_neg]
        have hint_b : Integrable (fun w : ℂᵈ ↦
            wirtingerZBar k (fun u ↦ (radMoll ε u : ℂ)) (z - w) * αR j w) volume := by
          have h1 : Integrable (fun w : ℂᵈ ↦ (-wirtingerZBar k ψz w) * αR j w) volume :=
            ((continuous_wirtingerZBar (hψz_c2.of_le (by norm_num))
              k).neg.memLp_of_hasCompactSupport (p := 2)
              (hasCompactSupport_wirtingerZBar hψz_cs k).neg).integrable_mul (hαR_l2 j)
          refine h1.congr (Eventually.of_forall fun w ↦ ?_)
          dsimp only [ψz]
          rw [wirtingerZBar_radMoll_sub ε k z w, neg_neg]
        rw [← MeasureTheory.integral_sub hint_a hint_b]
        have hrew : (fun w : ℂᵈ ↦
              wirtingerZBar j (fun u ↦ (radMoll ε u : ℂ)) (z - w) * αR k w -
                wirtingerZBar k (fun u ↦ (radMoll ε u : ℂ)) (z - w) * αR j w) =
            fun w ↦ -(αR k w * wirtingerZBar j ψz w - αR j w * wirtingerZBar k ψz w) := by
          ext w
          have hj := wirtingerZBar_radMoll_sub ε j z w
          have hk := wirtingerZBar_radMoll_sub ε k z w
          dsimp only [ψz]
          rw [hj, hk]; ring
        rw [hrew, MeasureTheory.integral_neg, hweak_dbar_αR j k ψz hψz_c2 hψz_cs, neg_neg,
          mollify_apply]
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w ↦ by dsimp [ψz]; ring)
      have hLHS_eq : (∫ z : ℂᵈ, c z * (∑ j : Fin d, ‖αRε ε j z‖ ^ 2) * Real.exp (-φ z)) =
          ∑ j : Fin d, ∫ z : ℂᵈ, (c z * Real.exp (-φ z)) * ‖αRε ε j z‖ ^ 2 := by
        have hpt : (fun z : ℂᵈ ↦ c z * (∑ j : Fin d, ‖αRε ε j z‖ ^ 2) * Real.exp (-φ z)) =
            fun z ↦ ∑ j : Fin d, (c z * Real.exp (-φ z)) * ‖αRε ε j z‖ ^ 2 := by
          ext z; rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hpt, MeasureTheory.integral_finsetSum]
        intro j _
        have hcont : Continuous (fun z : ℂᵈ ↦ (c z * Real.exp (-φ z)) * ‖αRε ε j z‖ ^ 2) :=
          (hc.mul (Real.continuous_exp.comp hφ_cont.neg)).mul
            (((contDiff_mollify hε_pos
              ((hαR_l2 j).locallyIntegrable (by norm_num))).continuous.norm).pow 2)
        have hcs : HasCompactSupport (fun z : ℂᵈ ↦ (c z * Real.exp (-φ z)) * ‖αRε ε j z‖ ^ 2) :=
          HasCompactSupport.of_support_subset_isCompact
            (hasCompactSupport_mollify hε_pos (hαR_cs j)).isCompact fun z hz ↦ by
              by_contra hnot
              exact hz (by simp [αRε, image_eq_zero_of_notMem_tsupport hnot])
        exact hcont.integrable_of_hasCompactSupport hcs
      rw [hLHS_eq] at hbk
      refine hbk.trans_eq ?_
      congr 1
      · refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun z ↦ by dsimp [divRε]; ring)
      · congr 1
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun z ↦ by
          dsimp only; rw [hdbar_eq j k z]; ring)
    -- Identify `divRε ε z = mollify ε gR z - ∑ j, (∂_j φ z) * αRε ε j z` for `ε > 0`
    have hdiv_eq : ∀ {ε : ℝ}, 0 < ε → ∀ z : ℂᵈ,
        divRε ε z = mollify ε gR z -
          ∑ j : Fin d, wirtingerZ j (fun w ↦ (φ w : ℂ)) z * αRε ε j z := by
      intro ε hε_pos z
      have hsumZ : (∑ j : Fin d, wirtingerZ j (αRε ε j) z) = mollify ε gR z := by
        let vz : ℂᵈ → ℂ := fun w ↦ (radMoll ε (z - w) : ℂ)
        have hvz_c2 : ContDiff ℝ 2 vz :=
          Complex.ofRealCLM.contDiff.comp
            (((contDiff_radMoll ε).of_le (by simp)).comp (contDiff_const.sub contDiff_id))
        have hvz_cs : HasCompactSupport vz :=
          HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z ε) fun w hw ↦ by
            rw [mem_closedBall_iff_norm]
            by_contra hlt
            have hge : ε ≤ ‖z - w‖ := by rw [norm_sub_rev]; linarith
            exact hw (by simp [vz, radMoll_eq_zero_of_norm_ge hε_pos hge])
        have hstep1 : (∑ j : Fin d, wirtingerZ j (αRε ε j) z) =
            ∑ j : Fin d, ∫ w : ℂᵈ, wirtingerZ j (fun u ↦ (radMoll ε u : ℂ)) (z - w) * αR j w := by
          refine Finset.sum_congr rfl fun j _ ↦
            wirtingerZ_mollify hε_pos ((hαR_l2 j).locallyIntegrable (by norm_num)) j z
        rw [hstep1, ← MeasureTheory.integral_finsetSum]
        · have hrew : (fun w : ℂᵈ ↦
                ∑ j : Fin d, wirtingerZ j (fun u ↦ (radMoll ε u : ℂ)) (z - w) * αR j w) =
              fun w ↦ -(∑ j : Fin d, wirtingerZ j vz w * αR j w) := by
            ext w
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hj := wirtingerZ_radMoll_sub ε j z w
            dsimp only [vz]
            rw [hj]; ring
          rw [hrew, MeasureTheory.integral_neg, hweak_div_αR vz hvz_c2 hvz_cs, neg_neg,
            mollify_apply]
        · intro j _
          have h1 : Integrable (fun w : ℂᵈ ↦ (-wirtingerZ j vz w) * αR j w) volume :=
            ((continuous_wirtingerZ (hvz_c2.of_le (by norm_num))
              j).neg.memLp_of_hasCompactSupport (p := 2)
              (hasCompactSupport_wirtingerZ hvz_cs j).neg).integrable_mul (hαR_l2 j)
          refine h1.congr (Eventually.of_forall fun w ↦ ?_)
          dsimp only [vz]
          rw [wirtingerZ_radMoll_sub ε j z w, neg_neg]
      unfold divRε dbarAdj
      rw [Finset.sum_sub_distrib, hsumZ]
    -- Show `divRε ε → hR_tgt` in unweighted `L²(volume)` as `ε → 0⁺`
    have hdiv_tend : Tendsto (fun ε : ℝ ↦ ∫ z : ℂᵈ, ‖divRε ε z - hR_tgt z‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hsub_id : ∀ {ε : ℝ}, 0 < ε → ∀ z : ℂᵈ,
          divRε ε z - hR_tgt z = (mollify ε gR z - gR z) -
            ∑ j : Fin d, wirtingerZ j (fun w ↦ (φ w : ℂ)) z * (αRε ε j z - αR j z) := by
        intro ε hε_pos z
        rw [hdiv_eq hε_pos z]
        have hdiff_g : gR z - hR_tgt z =
            ∑ j : Fin d, wirtingerZ j (fun w ↦ (φ w : ℂ)) z * αR j z := by
          dsimp only [gR, hR_tgt]; ring
        have hsum_sub : (∑ j : Fin d, wirtingerZ j (fun w ↦ (φ w : ℂ)) z * (αRε ε j z - αR j z)) =
            (∑ j : Fin d, wirtingerZ j (fun w ↦ (φ w : ℂ)) z * αRε ε j z) -
              ∑ j : Fin d, wirtingerZ j (fun w ↦ (φ w : ℂ)) z * αR j z := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum_sub]; linear_combination hdiff_g
      -- Bound `‖wirtingerZ j φ z‖ ≤ Mφ` on `closedBall 0 S`
      have hMφ_ex : ∃ Mφ : ℝ, 0 ≤ Mφ ∧ ∀ (j : Fin d) (z : ℂᵈ), ‖z‖ ≤ S →
          ‖wirtingerZ j (fun w ↦ (φ w : ℂ)) z‖ ≤ Mφ := by
        have hbd : ∀ j : Fin d, ∃ Mj : ℝ, ∀ z ∈ closedBall (0 : ℂᵈ) (max S 0),
            ‖wirtingerZ j (fun w ↦ (φ w : ℂ)) z‖ ≤ Mj := fun j ↦
          (isCompact_closedBall (0 : ℂᵈ) (max S 0)).exists_bound_of_continuousOn
            (continuous_wirtingerZ (Complex.ofRealCLM.contDiff.comp hφ_c1) j).continuousOn
        choose Mj hMj using hbd
        refine ⟨∑ j : Fin d, max (Mj j) 0, Finset.sum_nonneg fun j _ ↦ le_max_right _ _,
          fun j z hz ↦ ?_⟩
        have h1 := hMj j z (by rw [mem_closedBall_zero_iff]; exact le_trans hz (le_max_left S 0))
        exact h1.trans ((le_max_left _ 0).trans
          (Finset.single_le_sum (f := fun i : Fin d ↦ max (Mj i) 0)
            (fun i _ ↦ le_max_right _ _) (Finset.mem_univ j)))
      obtain ⟨Mφ, hMφ_nn, hMφ⟩ := hMφ_ex
      have hdom_tend : Tendsto (fun ε : ℝ ↦
          2 * (∫ z : ℂᵈ, ‖mollify ε gR z - gR z‖ ^ 2) +
            2 * (d : ℝ) * Mφ ^ 2 * ∑ j : Fin d, ∫ z : ℂᵈ, ‖αRε ε j z - αR j z‖ ^ 2)
          (𝓝[>] 0) (𝓝 0) := by
        have ht0 := tendsto_integral_norm_sq_mollify_sub hgR_l2
        have htj : Tendsto (fun ε : ℝ ↦ ∑ j : Fin d, ∫ z : ℂᵈ, ‖αRε ε j z - αR j z‖ ^ 2)
            (𝓝[>] 0) (𝓝 (∑ _j : Fin d, (0 : ℝ))) :=
          tendsto_finsetSum _ fun j _ ↦ tendsto_integral_norm_sq_mollify_sub (hαR_l2 j)
        rw [Finset.sum_const_zero] at htj
        simpa using (ht0.const_mul 2).add (htj.const_mul (2 * (d : ℝ) * Mφ ^ 2))
      refine squeeze_zero' (Eventually.of_forall fun ε ↦
          MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _) ?_ hdom_tend
      filter_upwards [hIoo] with ε hε
      have hε_pos : 0 < ε := hε.1
      have hε_le1 : ε ≤ 1 := hε.2.le
      have hvan_αRε : ∀ (j : Fin d) (z : ℂᵈ), S < ‖z‖ → αRε ε j z = 0 := fun j z hz ↦
        mollify_eq_zero_of_norm_ge hε_pos (R := 2 * R)
          (fun w hw ↦ by simp [αR, ηR, radCutoffR_eq_zero_of_norm_ge hR_pos hw])
          (by dsimp [S] at hz; linarith)
      have hpt : ∀ z : ℂᵈ, ‖divRε ε z - hR_tgt z‖ ^ 2 ≤
          2 * ‖mollify ε gR z - gR z‖ ^ 2 +
            ∑ j : Fin d, (2 * (d : ℝ) * Mφ ^ 2) * ‖αRε ε j z - αR j z‖ ^ 2 := by
        intro z
        rw [hsub_id hε_pos z]
        have h1 : ‖(mollify ε gR z - gR z) -
              ∑ j : Fin d, wirtingerZ j (fun w ↦ (φ w : ℂ)) z * (αRε ε j z - αR j z)‖ ^ 2 ≤
            2 * ‖mollify ε gR z - gR z‖ ^ 2 +
              2 * ‖∑ j : Fin d, wirtingerZ j (fun w ↦ (φ w : ℂ)) z * (αRε ε j z - αR j z)‖ ^ 2 := by
          have htri := norm_sub_le (mollify ε gR z - gR z)
            (∑ j : Fin d, wirtingerZ j (fun w ↦ (φ w : ℂ)) z * (αRε ε j z - αR j z))
          have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith [sq_nonneg (‖mollify ε gR z - gR z‖ -
            ‖∑ j : Fin d, wirtingerZ j (fun w ↦ (φ w : ℂ)) z * (αRε ε j z - αR j z)‖)]
        have h2 : ‖∑ j : Fin d, wirtingerZ j (fun w ↦ (φ w : ℂ)) z * (αRε ε j z - αR j z)‖ ^ 2 ≤
            (d : ℝ) * Mφ ^ 2 * ∑ j : Fin d, ‖αRε ε j z - αR j z‖ ^ 2 := by
          by_cases hz : ‖z‖ ≤ S
          · have hsum_le :
                ‖∑ j : Fin d, wirtingerZ j (fun w ↦ (φ w : ℂ)) z * (αRε ε j z - αR j z)‖ ≤
                ∑ j : Fin d, Mφ * ‖αRε ε j z - αR j z‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_right (hMφ j z hz) (norm_nonneg _))
            have hcs : (∑ j : Fin d, ‖αRε ε j z - αR j z‖) ^ 2 ≤
                (d : ℝ) * ∑ j : Fin d, ‖αRε ε j z - αR j z‖ ^ 2 := by
              simpa [Fintype.card_fin] using
                sq_sum_le_card_mul_sum_sq (s := Finset.univ)
                  (f := fun j : Fin d ↦ ‖αRε ε j z - αR j z‖)
            rw [← Finset.mul_sum] at hsum_le
            calc ‖∑ j : Fin d, wirtingerZ j (fun w ↦ (φ w : ℂ)) z * (αRε ε j z - αR j z)‖ ^ 2
                ≤ (Mφ * ∑ j : Fin d, ‖αRε ε j z - αR j z‖) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
              _ = Mφ ^ 2 * (∑ j : Fin d, ‖αRε ε j z - αR j z‖) ^ 2 := by ring
              _ ≤ Mφ ^ 2 * ((d : ℝ) * ∑ j : Fin d, ‖αRε ε j z - αR j z‖ ^ 2) :=
                  mul_le_mul_of_nonneg_left hcs (sq_nonneg Mφ)
              _ = (d : ℝ) * Mφ ^ 2 * ∑ j : Fin d, ‖αRε ε j z - αR j z‖ ^ 2 := by ring
          · have hgt : S < ‖z‖ := lt_of_not_ge hz
            have h0 : ∀ j : Fin d, αRε ε j z - αR j z = 0 := fun j ↦ by
              have hα0 : αR j z = 0 := by simp [αR, hηR_van z (by dsimp [S] at hgt; linarith)]
              rw [hvan_αRε j z hgt, hα0,
                sub_self]
            simp [h0]
        calc ‖(mollify ε gR z - gR z) -
              ∑ j : Fin d, wirtingerZ j (fun w ↦ (φ w : ℂ)) z * (αRε ε j z - αR j z)‖ ^ 2
            ≤ 2 * ‖mollify ε gR z - gR z‖ ^ 2 +
                2 * ((d : ℝ) * Mφ ^ 2 * ∑ j : Fin d, ‖αRε ε j z - αR j z‖ ^ 2) := by linarith
          _ = 2 * ‖mollify ε gR z - gR z‖ ^ 2 +
                ∑ j : Fin d, (2 * (d : ℝ) * Mφ ^ 2) * ‖αRε ε j z - αR j z‖ ^ 2 := by
              rw [← Finset.mul_sum]; ring
      have hdiv_van_ε : ∀ z : ℂᵈ, S + 1 < ‖z‖ → divRε ε z = 0 := by
        intro z hz
        unfold divRε dbarAdj
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hev : αRε ε j =ᶠ[𝓝 z] 0 := by
          filter_upwards [isOpen_ball.mem_nhds
              (mem_ball_self (by linarith : 0 < ‖z‖ - (S + 1)))] with w hw
          have hd := mem_ball_iff_norm.mp hw
          have hnormw : S < ‖w‖ := by
            have := norm_sub_norm_le z w
            rw [norm_sub_rev z w] at this; linarith
          exact mollify_eq_zero_of_norm_ge hε_pos (R := 2 * R)
            (fun x hx ↦ by simp [αR, ηR, radCutoffR_eq_zero_of_norm_ge hR_pos hx])
            (by dsimp [S] at hnormw; linarith)
        have hval0 : αRε ε j z = 0 := hev.eq_of_nhds
        have hfd0 : fderiv ℝ (αRε ε j) z = 0 := by
          rw [hev.fderiv_eq]; exact fderiv_const_apply 0
        simp [wirtingerZ, hval0, hfd0]
      have hint_div : Integrable (fun z : ℂᵈ ↦ ‖divRε ε z - hR_tgt z‖ ^ 2) volume := by
        have hmem_div : MemLp (divRε ε) 2 volume := by
          have hcont : Continuous (divRε ε) := by
            unfold divRε dbarAdj
            refine continuous_finsetSum _ fun j _ ↦
              (continuous_wirtingerZ ((contDiff_mollify hε_pos
                ((hαR_l2 j).locallyIntegrable (by norm_num))).of_le (by simp)) j).sub
                ((continuous_wirtingerZ (Complex.ofRealCLM.contDiff.comp hφ_c1) j).mul
                  (contDiff_mollify hε_pos
                    ((hαR_l2 j).locallyIntegrable (by norm_num))).continuous)
          have hcs : HasCompactSupport (divRε ε) :=
            HasCompactSupport.of_support_subset_isCompact
              (isCompact_closedBall (0 : ℂᵈ) (S + 1)) fun z hz ↦ by
                rw [mem_closedBall_zero_iff]
                by_contra hlt
                exact hz (hdiv_van_ε z (lt_of_not_ge hlt))
          exact hcont.memLp_of_hasCompactSupport hcs
        exact (hmem_div.sub hhR_l2).norm.integrable_sq
      have hint_r1 : Integrable (fun z : ℂᵈ ↦ 2 * ‖mollify ε gR z - gR z‖ ^ 2) volume :=
        (((memLp_mollify_and_integral_sq_le hε_pos hgR_l2).1.sub
          hgR_l2).norm.integrable_sq).const_mul 2
      have hint_r2_j : ∀ j : Fin d, Integrable (fun z : ℂᵈ ↦
          (2 * (d : ℝ) * Mφ ^ 2) * ‖αRε ε j z - αR j z‖ ^ 2) volume := fun j ↦
        (((memLp_mollify_and_integral_sq_le hε_pos (hαR_l2 j)).1.sub
          (hαR_l2 j)).norm.integrable_sq).const_mul _
      have hint_r2 : Integrable (fun z : ℂᵈ ↦
          ∑ j : Fin d, (2 * (d : ℝ) * Mφ ^ 2) * ‖αRε ε j z - αR j z‖ ^ 2) volume :=
        integrable_finsetSum _ fun j _ ↦ hint_r2_j j
      have hmono : (∫ z : ℂᵈ, ‖divRε ε z - hR_tgt z‖ ^ 2) ≤
          ∫ z : ℂᵈ, 2 * ‖mollify ε gR z - gR z‖ ^ 2 +
            ∑ j : Fin d, (2 * (d : ℝ) * Mφ ^ 2) * ‖αRε ε j z - αR j z‖ ^ 2 :=
        MeasureTheory.integral_mono hint_div (hint_r1.add hint_r2) hpt
      rw [MeasureTheory.integral_add hint_r1 hint_r2, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_finsetSum _ fun j _ ↦ hint_r2_j j] at hmono
      simp_rw [MeasureTheory.integral_const_mul, ← Finset.mul_sum] at hmono
      exact hmono
    -- Pass `ε → 0⁺` in `hbk_ev`
    have hLHS_tend : Tendsto (fun ε : ℝ ↦
        ∑ j : Fin d, ∫ z : ℂᵈ, (c z * Real.exp (-φ z)) * ‖αRε ε j z‖ ^ 2) (𝓝[>] 0)
        (𝓝 (∑ j : Fin d, ∫ z : ℂᵈ, (c z * Real.exp (-φ z)) * ‖αR j z‖ ^ 2)) := by
      refine tendsto_finsetSum _ fun j _ ↦
        tendsto_weighted_integral_sq_of_tendsto_l2
          (hc.mul (Real.continuous_exp.comp hφ_cont.neg))
          (fun z ↦ mul_nonneg (hc_nn z) (Real.exp_pos _).le) (S := S)
          (hαR_l2 j)
          (fun z hz ↦ by simp [αR, hηR_van z (by dsimp [S] at hz; linarith)])
          (Filter.mem_of_superset hIoo fun ε hε ↦
            (memLp_mollify_and_integral_sq_le hε.1 (hαR_l2 j)).1)
          (Filter.mem_of_superset hIoo fun ε hε z hz ↦ mollify_eq_zero_of_norm_ge hε.1 (R := 2 * R)
            (fun w hw ↦ by simp [αR, ηR, radCutoffR_eq_zero_of_norm_ge hR_pos hw])
            (by dsimp [S] at hz; linarith [hε.2]))
          (tendsto_integral_norm_sq_mollify_sub (hαR_l2 j))
    have hRHS1_tend : Tendsto (fun ε : ℝ ↦ ∫ z : ℂᵈ, Real.exp (-φ z) * ‖divRε ε z‖ ^ 2) (𝓝[>] 0)
        (𝓝 (∫ z : ℂᵈ, Real.exp (-φ z) * ‖hR_tgt z‖ ^ 2)) := by
      refine tendsto_weighted_integral_sq_of_tendsto_l2
        (Real.continuous_exp.comp hφ_cont.neg) (fun z ↦ (Real.exp_pos _).le) (S := S + 1)
        hhR_l2
        (fun z hz ↦ by
          have hgt : 2 * R < ‖z‖ := by dsimp [S] at hz; linarith
          simp [hR_tgt, hηR_van z hgt, fun j ↦ (hdηR_van j z hgt).1])
        (Filter.mem_of_superset hIoo fun ε hε ↦ by
          have hcont : Continuous (divRε ε) := by
            unfold divRε dbarAdj
            refine continuous_finsetSum _ fun j _ ↦
              (continuous_wirtingerZ ((contDiff_mollify hε.1
                ((hαR_l2 j).locallyIntegrable (by norm_num))).of_le (by simp)) j).sub
                ((continuous_wirtingerZ (Complex.ofRealCLM.contDiff.comp hφ_c1) j).mul
                  (contDiff_mollify hε.1 ((hαR_l2 j).locallyIntegrable (by norm_num))).continuous)
          have hcs : HasCompactSupport (divRε ε) := by
            refine HasCompactSupport.of_support_subset_isCompact
              (isCompact_closedBall (0 : ℂᵈ) (S + 1)) fun z hz ↦ by
                rw [mem_closedBall_zero_iff]
                by_contra hlt
                have hgt : S + 1 < ‖z‖ := lt_of_not_ge hlt
                have h0 : divRε ε z = 0 := by
                  unfold divRε dbarAdj
                  refine Finset.sum_eq_zero fun j _ ↦ ?_
                  have hev : αRε ε j =ᶠ[𝓝 z] 0 := by
                    filter_upwards [isOpen_ball.mem_nhds
                        (mem_ball_self (by linarith : 0 < ‖z‖ - (S + 1)))] with w hw
                    have hd := mem_ball_iff_norm.mp hw
                    have hnormw : S < ‖w‖ := by
                      have := norm_sub_norm_le z w
                      rw [norm_sub_rev z w] at this; linarith
                    exact mollify_eq_zero_of_norm_ge hε.1 (R := 2 * R)
                      (fun x hx ↦ by simp [αR, ηR, radCutoffR_eq_zero_of_norm_ge hR_pos hx])
                      (by dsimp [S] at hnormw; linarith [hε.2])
                  have hval0 : αRε ε j z = 0 := hev.eq_of_nhds
                  have hfd0 : fderiv ℝ (αRε ε j) z = 0 := by
                    rw [hev.fderiv_eq]; exact fderiv_const_apply 0
                  simp [wirtingerZ, hval0, hfd0]
                exact hz h0
          exact hcont.memLp_of_hasCompactSupport hcs)
        (Filter.mem_of_superset hIoo fun ε hε z hz ↦ by
          unfold divRε dbarAdj
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hev : αRε ε j =ᶠ[𝓝 z] 0 := by
            filter_upwards [isOpen_ball.mem_nhds
                (mem_ball_self (by linarith : 0 < ‖z‖ - (S + 1)))] with w hw
            have hd := mem_ball_iff_norm.mp hw
            have hnormw : S < ‖w‖ := by
              have := norm_sub_norm_le z w
              rw [norm_sub_rev z w] at this; linarith
            exact mollify_eq_zero_of_norm_ge hε.1 (R := 2 * R)
              (fun x hx ↦ by simp [αR, ηR, radCutoffR_eq_zero_of_norm_ge hR_pos hx])
              (by dsimp [S] at hnormw; linarith [hε.2])
          have hval0 : αRε ε j z = 0 := hev.eq_of_nhds
          have hfd0 : fderiv ℝ (αRε ε j) z = 0 := by
            rw [hev.fderiv_eq]; exact fderiv_const_apply 0
          simp [wirtingerZ, hval0, hfd0])
        hdiv_tend
    have hRHS2_tend : Tendsto (fun ε : ℝ ↦
        (1 / 2 : ℝ) * ∑ j : Fin d, ∑ k : Fin d,
          ∫ z : ℂᵈ, Real.exp (-φ z) * ‖mollify ε (BR j k) z‖ ^ 2) (𝓝[>] 0)
        (𝓝 ((1 / 2 : ℝ) * ∑ j : Fin d, ∑ k : Fin d,
          ∫ z : ℂᵈ, Real.exp (-φ z) * ‖BR j k z‖ ^ 2)) := by
      refine Tendsto.const_mul (1 / 2 : ℝ)
        (tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun k _ ↦ ?_)
      refine tendsto_weighted_integral_sq_of_tendsto_l2
        (Real.continuous_exp.comp hφ_cont.neg) (fun z ↦ (Real.exp_pos _).le) (S := S + 1)
        (hBR_l2 j k)
        (fun z hz ↦ by
          have hgt : 2 * R < ‖z‖ := by dsimp [S] at hz; linarith
          simp [BR, (hdηR_van j z hgt).2, (hdηR_van k z hgt).2])
        (Filter.mem_of_superset hIoo fun ε hε ↦
          (memLp_mollify_and_integral_sq_le hε.1 (hBR_l2 j k)).1)
        (Filter.mem_of_superset hIoo fun ε hε z hz ↦
          mollify_eq_zero_of_norm_ge hε.1 (R := 2 * R + 1)
          (fun w hw ↦ by
            have hgt : 2 * R < ‖w‖ := by linarith
            simp [BR, (hdηR_van j w hgt).2, (hdηR_van k w hgt).2])
          (by dsimp [S] at hz; linarith [hε.2]))
        (tendsto_integral_norm_sq_mollify_sub (hBR_l2 j k))
    have hlim := le_of_tendsto_of_tendsto hLHS_tend (hRHS1_tend.add hRHS2_tend) hbk_ev
    -- Compare LHS with the ball integral over `closedBall 0 R₀`
    have hball_le : (∫ z in closedBall (0 : ℂᵈ) R₀,
          c z * (∑ j : Fin d, ‖α z j‖ ^ 2) * Real.exp (-φ z)) ≤
        ∑ j : Fin d, ∫ z : ℂᵈ, (c z * Real.exp (-φ z)) * ‖αR j z‖ ^ 2 := by
      have hLHS_rew : (∑ j : Fin d, ∫ z : ℂᵈ, (c z * Real.exp (-φ z)) * ‖αR j z‖ ^ 2) =
          ∫ z : ℂᵈ, c z * (∑ j : Fin d, ‖αR j z‖ ^ 2) * Real.exp (-φ z) := by
        rw [← MeasureTheory.integral_finsetSum]
        · refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun z ↦ by
            dsimp only; rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by ring)
        · intro j _
          obtain ⟨Mc, hMc⟩ := (isCompact_closedBall (0 : ℂᵈ) (2 * R)).exists_bound_of_continuousOn
            (hc.mul (Real.continuous_exp.comp hφ_cont.neg)).continuousOn
          have hMc_nn : 0 ≤ Mc := le_trans (norm_nonneg _) (hMc 0 (by simp [hR_pos.le]))
          refine ((hαR_l2 j).norm.integrable_sq.const_mul Mc).mono'
            ((hc.mul (Real.continuous_exp.comp hφ_cont.neg)).aestronglyMeasurable.mul
              ((hαR_l2 j).aestronglyMeasurable.norm.pow 2)) (Eventually.of_forall fun z ↦ ?_)
          rw [Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (mul_nonneg (hc_nn z) (Real.exp_pos _).le) (sq_nonneg _))]
          by_cases hz : ‖z‖ ≤ 2 * R
          · have h1 := hMc z (by rwa [mem_closedBall_zero_iff])
            dsimp only [Pi.mul_apply, Function.comp_apply, Pi.neg_apply] at h1
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hc_nn z) (Real.exp_pos _).le)] at h1
            exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          · rw [show αR j z = 0 by simp [αR, hηR_van z (lt_of_not_ge hz)], norm_zero, sq,
              mul_zero, mul_zero, mul_zero]
      rw [hLHS_rew, ← MeasureTheory.integral_indicator isClosed_closedBall.measurableSet]
      have hint_R : Integrable (fun z : ℂᵈ ↦
          c z * (∑ j : Fin d, ‖αR j z‖ ^ 2) * Real.exp (-φ z)) volume := by
        have hpt : (fun z : ℂᵈ ↦ c z * (∑ j : Fin d, ‖αR j z‖ ^ 2) * Real.exp (-φ z)) =
            fun z ↦ ∑ j : Fin d, (c z * Real.exp (-φ z)) * ‖αR j z‖ ^ 2 := by
          ext z; rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hpt]
        refine integrable_finsetSum _ fun j _ ↦ ?_
        obtain ⟨Mc, hMc⟩ := (isCompact_closedBall (0 : ℂᵈ) (2 * R)).exists_bound_of_continuousOn
          (hc.mul (Real.continuous_exp.comp hφ_cont.neg)).continuousOn
        refine ((hαR_l2 j).norm.integrable_sq.const_mul Mc).mono'
          ((hc.mul (Real.continuous_exp.comp hφ_cont.neg)).aestronglyMeasurable.mul
            ((hαR_l2 j).aestronglyMeasurable.norm.pow 2)) (Eventually.of_forall fun z ↦ ?_)
        rw [Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (mul_nonneg (hc_nn z) (Real.exp_pos _).le) (sq_nonneg _))]
        by_cases hz : ‖z‖ ≤ 2 * R
        · have h1 := hMc z (by rwa [mem_closedBall_zero_iff])
          dsimp only [Pi.mul_apply, Function.comp_apply, Pi.neg_apply] at h1
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hc_nn z) (Real.exp_pos _).le)] at h1
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        · rw [show αR j z = 0 by simp [αR, hηR_van z (lt_of_not_ge hz)], norm_zero, sq,
            mul_zero, mul_zero, mul_zero]
      have hint_ball : Integrable (Set.indicator (closedBall (0 : ℂᵈ) R₀)
          (fun z : ℂᵈ ↦ c z * (∑ j : Fin d, ‖α z j‖ ^ 2) * Real.exp (-φ z))) volume := by
        refine hint_R.mono' (((hc.aestronglyMeasurable.mul
          (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
            ((aestronglyMeasurable_weightMeasure_iff hφ_cont).mp
              (hα_comp j).aestronglyMeasurable).norm.pow 2)).mul
          (Real.continuous_exp.comp hφ_cont.neg).aestronglyMeasurable).indicator
            isClosed_closedBall.measurableSet) (Eventually.of_forall fun z ↦ ?_)
        by_cases hz : z ∈ closedBall (0 : ℂᵈ) R₀
        · rw [Set.indicator_of_mem hz, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg
              (mul_nonneg (hc_nn z) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
              (Real.exp_pos _).le)]
          have h1 : ηR z = 1 := by
            simp [ηR, radCutoffR_eq_one_of_norm_le hR_pos
              ((mem_closedBall_zero_iff.mp hz).trans hR_ge)]
          simp [αR, h1]
        · rw [Set.indicator_of_notMem hz, norm_zero]
          exact mul_nonneg (mul_nonneg (hc_nn z) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
            (Real.exp_pos _).le
      refine MeasureTheory.integral_mono hint_ball hint_R fun z ↦ ?_
      by_cases hz : z ∈ closedBall (0 : ℂᵈ) R₀
      · rw [Set.indicator_of_mem hz]
        have h1 : ηR z = 1 := by
          simp [ηR, radCutoffR_eq_one_of_norm_le hR_pos
            ((mem_closedBall_zero_iff.mp hz).trans hR_ge)]
        simp [αR, h1]
      · rw [Set.indicator_of_notMem hz]
        exact mul_nonneg (mul_nonneg (hc_nn z) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
          (Real.exp_pos _).le
    refine (hball_le.trans hlim).trans_eq ?_
    congr 1
    · refine MeasureTheory.integral_congr_ae
        (Eventually.of_forall fun z ↦ by dsimp [hR_tgt, ηR]; ring)
    · congr 1
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun z ↦ by dsimp [BR, ηR]; ring)
  -- Step 2: Send `R → ∞` using the uniform gradient bound `O(1/R)` on `radCutoffR R`
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_bound_wirtinger_radCutoffR d
  have hbound_R : ∀ R : ℝ, R₀ ≤ R →
      (∫ z in closedBall (0 : ℂᵈ) R₀, c z * (∑ j : Fin d, ‖α z j‖ ^ 2) * Real.exp (-φ z)) ≤
        (1 + R⁻¹) * ‖h‖ ^ 2 +
          ((1 + R) * (d : ℝ) * (C₀ / R) ^ 2 + 2 * (d : ℝ) * (C₀ / R) ^ 2) * ‖α‖ ^ 2 := by
    intro R hR_ge
    have hR1 : 1 ≤ R := hR₀.trans hR_ge
    have hR_pos : 0 < R := by linarith
    have hest := hcutoff_est R hR_ge
    have hint_hsq : Integrable (fun z : ℂᵈ ↦ ‖h z‖ ^ 2 * Real.exp (-φ z)) volume :=
      ((memLp_two_weightMeasure_iff hφ_cont).mp (Lp.memLp h)).2
    have hint_αsq : Integrable (fun z : ℂᵈ ↦ (∑ j : Fin d, ‖α z j‖ ^ 2) * Real.exp (-φ z))
        volume := by
      have h1 : (fun z : ℂᵈ ↦ (∑ j : Fin d, ‖α z j‖ ^ 2) * Real.exp (-φ z)) =
          fun z ↦ ∑ j : Fin d, ‖α z j‖ ^ 2 * Real.exp (-φ z) := by
        ext z; rw [Finset.sum_mul]
      rw [h1]
      exact integrable_finsetSum _ fun j _ ↦
        ((memLp_two_weightMeasure_iff hφ_cont).mp (hα_comp j)).2
    -- Term 1 bound
    have hT1 : (∫ z : ℂᵈ, ‖(radCutoffR R z : ℂ) * h z +
          ∑ j : Fin d, wirtingerZ j (fun w ↦ (radCutoffR R w : ℂ)) z * α z j‖ ^ 2 *
          Real.exp (-φ z)) ≤
        (1 + R⁻¹) * ‖h‖ ^ 2 + ((1 + R) * (d : ℝ) * (C₀ / R) ^ 2) * ‖α‖ ^ 2 := by
      have hpt : ∀ z : ℂᵈ,
          ‖(radCutoffR R z : ℂ) * h z +
              ∑ j : Fin d, wirtingerZ j (fun w ↦ (radCutoffR R w : ℂ)) z * α z j‖ ^ 2 *
              Real.exp (-φ z) ≤
            (1 + R⁻¹) * (‖h z‖ ^ 2 * Real.exp (-φ z)) +
              ((1 + R) * (d : ℝ) * (C₀ / R) ^ 2) *
                ((∑ j : Fin d, ‖α z j‖ ^ 2) * Real.exp (-φ z)) := by
        intro z
        let a : ℝ := ‖(radCutoffR R z : ℂ) * h z‖
        let b : ℝ := ‖∑ j : Fin d, wirtingerZ j (fun w ↦ (radCutoffR R w : ℂ)) z * α z j‖
        have ha_le : a ≤ ‖h z‖ := by
          dsimp only [a]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (radCutoffR_nonneg R z)]
          exact mul_le_of_le_one_left (norm_nonneg _) (radCutoffR_le_one R z)
        have hb_sq : b ^ 2 ≤ (d : ℝ) * (C₀ / R) ^ 2 * ∑ j : Fin d, ‖α z j‖ ^ 2 := by
          have hb_le : b ≤ (C₀ / R) * ∑ j : Fin d, ‖α z j‖ := by
            rw [Finset.mul_sum]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hC₀ R hR1 j z).1 (norm_nonneg _)
          have hcs : (∑ j : Fin d, ‖α z j‖) ^ 2 ≤ (d : ℝ) * ∑ j : Fin d, ‖α z j‖ ^ 2 := by
            simpa [Fintype.card_fin] using
              sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin d ↦ ‖α z j‖)
          calc b ^ 2 ≤ ((C₀ / R) * ∑ j : Fin d, ‖α z j‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hb_le 2
            _ = (C₀ / R) ^ 2 * (∑ j : Fin d, ‖α z j‖) ^ 2 := by ring
            _ ≤ (C₀ / R) ^ 2 * ((d : ℝ) * ∑ j : Fin d, ‖α z j‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
            _ = (d : ℝ) * (C₀ / R) ^ 2 * ∑ j : Fin d, ‖α z j‖ ^ 2 := by ring
        have hab : (a + b) ^ 2 ≤ (1 + R⁻¹) * a ^ 2 + (1 + R) * b ^ 2 := by
          have hsq := sq_nonneg (a - R * b)
          have hmul : 0 ≤ R⁻¹ * (a - R * b) ^ 2 := mul_nonneg (inv_nonneg.mpr hR_pos.le) hsq
          have hexp : R⁻¹ * (a - R * b) ^ 2 = R⁻¹ * a ^ 2 - 2 * a * b + R * b ^ 2 := by
            field_simp [hR_pos.ne']; ring
          linarith
        have htri := pow_le_pow_left₀ (norm_nonneg _)
          (norm_add_le ((radCutoffR R z : ℂ) * h z)
            (∑ j : Fin d, wirtingerZ j (fun w ↦ (radCutoffR R w : ℂ)) z * α z j)) 2
        have ha_sq : a ^ 2 ≤ ‖h z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha_le 2
        have hcomb : ‖(radCutoffR R z : ℂ) * h z +
              ∑ j : Fin d, wirtingerZ j (fun w ↦ (radCutoffR R w : ℂ)) z * α z j‖ ^ 2 ≤
            (1 + R⁻¹) * ‖h z‖ ^ 2 +
              (1 + R) * ((d : ℝ) * (C₀ / R) ^ 2 * ∑ j : Fin d, ‖α z j‖ ^ 2) := by
          have h1 : (1 + R⁻¹) * a ^ 2 ≤ (1 + R⁻¹) * ‖h z‖ ^ 2 :=
            mul_le_mul_of_nonneg_left ha_sq (by positivity)
          have h2 : (1 + R) * b ^ 2 ≤
              (1 + R) * ((d : ℝ) * (C₀ / R) ^ 2 * ∑ j : Fin d, ‖α z j‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hb_sq (by positivity)
          linarith
        have hmul := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos (-φ z)).le
        linarith
      have hint_lhs : Integrable (fun z : ℂᵈ ↦
          ‖(radCutoffR R z : ℂ) * h z +
              ∑ j : Fin d, wirtingerZ j (fun w ↦ (radCutoffR R w : ℂ)) z * α z j‖ ^ 2 *
              Real.exp (-φ z)) volume := by
        have hmeas : AEStronglyMeasurable (fun z : ℂᵈ ↦
            ‖(radCutoffR R z : ℂ) * h z +
                ∑ j : Fin d, wirtingerZ j (fun w ↦ (radCutoffR R w : ℂ)) z * α z j‖ ^ 2 *
                Real.exp (-φ z)) volume :=
          ((((Complex.continuous_ofReal.comp
              (contDiff_radCutoffR R).continuous).aestronglyMeasurable.mul
            ((aestronglyMeasurable_weightMeasure_iff hφ_cont).mp (Lp.aestronglyMeasurable h))).add
            (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
              (continuous_wirtingerZ ((Complex.ofRealCLM.contDiff.comp
                (contDiff_radCutoffR R)).of_le (by simp)) j).aestronglyMeasurable.mul
                ((aestronglyMeasurable_weightMeasure_iff hφ_cont).mp
                  (hα_comp j).aestronglyMeasurable))).norm.pow 2).mul
            (Real.continuous_exp.comp hφ_cont.neg).aestronglyMeasurable
        refine ((hint_hsq.const_mul (1 + R⁻¹)).add
          (hint_αsq.const_mul ((1 + R) * (d : ℝ) * (C₀ / R) ^ 2))).mono' hmeas
          (Eventually.of_forall fun z ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
            exact hpt z)
      have hmono : (∫ z : ℂᵈ, ‖(radCutoffR R z : ℂ) * h z +
            ∑ j : Fin d, wirtingerZ j (fun w ↦ (radCutoffR R w : ℂ)) z * α z j‖ ^ 2 *
            Real.exp (-φ z)) ≤
          ∫ z : ℂᵈ, (1 + R⁻¹) * (‖h z‖ ^ 2 * Real.exp (-φ z)) +
            ((1 + R) * (d : ℝ) * (C₀ / R) ^ 2) *
              ((∑ j : Fin d, ‖α z j‖ ^ 2) * Real.exp (-φ z)) :=
        MeasureTheory.integral_mono hint_lhs
          ((hint_hsq.const_mul (1 + R⁻¹)).add
            (hint_αsq.const_mul ((1 + R) * (d : ℝ) * (C₀ / R) ^ 2))) hpt
      rw [MeasureTheory.integral_add (hint_hsq.const_mul _) (hint_αsq.const_mul _),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        ← norm_sq_H0_eq hφ_cont h, ← norm_sq_H1_eq hφ_cont α] at hmono
      exact hmono
    -- Term 2 bound
    have hT2 : (1 / 2 : ℝ) * ∑ j : Fin d, ∑ k : Fin d,
          (∫ z : ℂᵈ, ‖wirtingerZBar j (fun w ↦ (radCutoffR R w : ℂ)) z * α z k -
              wirtingerZBar k (fun w ↦ (radCutoffR R w : ℂ)) z * α z j‖ ^ 2 * Real.exp (-φ z)) ≤
        (2 * (d : ℝ) * (C₀ / R) ^ 2) * ‖α‖ ^ 2 := by
      have hjk : ∀ j k : Fin d,
          (∫ z : ℂᵈ, ‖wirtingerZBar j (fun w ↦ (radCutoffR R w : ℂ)) z * α z k -
              wirtingerZBar k (fun w ↦ (radCutoffR R w : ℂ)) z * α z j‖ ^ 2 * Real.exp (-φ z)) ≤
            2 * (C₀ / R) ^ 2 * (∫ z : ℂᵈ, ‖α z k‖ ^ 2 * Real.exp (-φ z)) +
              2 * (C₀ / R) ^ 2 * (∫ z : ℂᵈ, ‖α z j‖ ^ 2 * Real.exp (-φ z)) := by
        intro j k
        have hpt : ∀ z : ℂᵈ,
            ‖wirtingerZBar j (fun w ↦ (radCutoffR R w : ℂ)) z * α z k -
                wirtingerZBar k (fun w ↦ (radCutoffR R w : ℂ)) z * α z j‖ ^ 2 * Real.exp (-φ z) ≤
              2 * (C₀ / R) ^ 2 * (‖α z k‖ ^ 2 * Real.exp (-φ z)) +
                2 * (C₀ / R) ^ 2 * (‖α z j‖ ^ 2 * Real.exp (-φ z)) := by
          intro z
          have htri := norm_sub_le (wirtingerZBar j (fun w ↦ (radCutoffR R w : ℂ)) z * α z k)
            (wirtingerZBar k (fun w ↦ (radCutoffR R w : ℂ)) z * α z j)
          rw [norm_mul, norm_mul] at htri
          have h1 := mul_le_mul_of_nonneg_right (hC₀ R hR1 j z).2 (norm_nonneg (α z k))
          have h2 := mul_le_mul_of_nonneg_right (hC₀ R hR1 k z).2 (norm_nonneg (α z j))
          have hsq : ‖wirtingerZBar j (fun w ↦ (radCutoffR R w : ℂ)) z * α z k -
                wirtingerZBar k (fun w ↦ (radCutoffR R w : ℂ)) z * α z j‖ ^ 2 ≤
              2 * (C₀ / R) ^ 2 * ‖α z k‖ ^ 2 + 2 * (C₀ / R) ^ 2 * ‖α z j‖ ^ 2 := by
            have hn : ‖wirtingerZBar j (fun w ↦ (radCutoffR R w : ℂ)) z * α z k -
                wirtingerZBar k (fun w ↦ (radCutoffR R w : ℂ)) z * α z j‖ ≤
                (C₀ / R) * ‖α z k‖ + (C₀ / R) * ‖α z j‖ := by linarith
            have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
            nlinarith [sq_nonneg ((C₀ / R) * ‖α z k‖ - (C₀ / R) * ‖α z j‖)]
          have hmul := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-φ z)).le
          linarith
        have hint_k : Integrable (fun z : ℂᵈ ↦ ‖α z k‖ ^ 2 * Real.exp (-φ z)) volume :=
          ((memLp_two_weightMeasure_iff hφ_cont).mp (hα_comp k)).2
        have hint_j : Integrable (fun z : ℂᵈ ↦ ‖α z j‖ ^ 2 * Real.exp (-φ z)) volume :=
          ((memLp_two_weightMeasure_iff hφ_cont).mp (hα_comp j)).2
        have hint_lhs : Integrable (fun z : ℂᵈ ↦
            ‖wirtingerZBar j (fun w ↦ (radCutoffR R w : ℂ)) z * α z k -
                wirtingerZBar k (fun w ↦ (radCutoffR R w : ℂ)) z * α z j‖ ^ 2 *
                Real.exp (-φ z)) volume := by
          have hmeas : AEStronglyMeasurable (fun z : ℂᵈ ↦
              ‖wirtingerZBar j (fun w ↦ (radCutoffR R w : ℂ)) z * α z k -
                  wirtingerZBar k (fun w ↦ (radCutoffR R w : ℂ)) z * α z j‖ ^ 2 *
                  Real.exp (-φ z)) volume :=
            ((((continuous_wirtingerZBar ((Complex.ofRealCLM.contDiff.comp
                (contDiff_radCutoffR R)).of_le (by simp)) j).aestronglyMeasurable.mul
                ((aestronglyMeasurable_weightMeasure_iff hφ_cont).mp
                  (hα_comp k).aestronglyMeasurable)).sub
              ((continuous_wirtingerZBar ((Complex.ofRealCLM.contDiff.comp
                (contDiff_radCutoffR R)).of_le (by simp)) k).aestronglyMeasurable.mul
                ((aestronglyMeasurable_weightMeasure_iff hφ_cont).mp
                  (hα_comp j).aestronglyMeasurable))).norm.pow 2).mul
              (Real.continuous_exp.comp hφ_cont.neg).aestronglyMeasurable
          refine ((hint_k.const_mul _).add (hint_j.const_mul _)).mono' hmeas
            (Eventually.of_forall fun z ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
              exact hpt z)
        have hmono : (∫ z : ℂᵈ, ‖wirtingerZBar j (fun w ↦ (radCutoffR R w : ℂ)) z * α z k -
              wirtingerZBar k (fun w ↦ (radCutoffR R w : ℂ)) z * α z j‖ ^ 2 * Real.exp (-φ z)) ≤
            ∫ z : ℂᵈ, 2 * (C₀ / R) ^ 2 * (‖α z k‖ ^ 2 * Real.exp (-φ z)) +
              2 * (C₀ / R) ^ 2 * (‖α z j‖ ^ 2 * Real.exp (-φ z)) :=
          MeasureTheory.integral_mono hint_lhs ((hint_k.const_mul _).add (hint_j.const_mul _)) hpt
        rw [MeasureTheory.integral_add (hint_k.const_mul _) (hint_j.const_mul _),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hmono
        exact hmono
      have hsum_le : (∑ j : Fin d, ∑ k : Fin d,
            ∫ z : ℂᵈ, ‖wirtingerZBar j (fun w ↦ (radCutoffR R w : ℂ)) z * α z k -
              wirtingerZBar k (fun w ↦ (radCutoffR R w : ℂ)) z * α z j‖ ^ 2 * Real.exp (-φ z)) ≤
          4 * (d : ℝ) * (C₀ / R) ^ 2 * ‖α‖ ^ 2 := by
        calc _ ≤ ∑ j : Fin d, ∑ k : Fin d,
                (2 * (C₀ / R) ^ 2 * (∫ z : ℂᵈ, ‖α z k‖ ^ 2 * Real.exp (-φ z)) +
                  2 * (C₀ / R) ^ 2 * (∫ z : ℂᵈ, ‖α z j‖ ^ 2 * Real.exp (-φ z))) :=
              Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hjk j k
          _ = 4 * (d : ℝ) * (C₀ / R) ^ 2 *
                ∑ j : Fin d, ∫ z : ℂᵈ, ‖α z j‖ ^ 2 * Real.exp (-φ z) := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
          _ = 4 * (d : ℝ) * (C₀ / R) ^ 2 * ‖α‖ ^ 2 := by
              rw [norm_sq_H1_eq hφ_cont α, ← MeasureTheory.integral_finsetSum]
              · congr 1
                refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun z ↦ by
                  dsimp only; rw [Finset.sum_mul])
              · intro j _; exact ((memLp_two_weightMeasure_iff hφ_cont).mp (hα_comp j)).2
      linarith
    linarith
  have htend_rhs : Tendsto (fun R : ℝ ↦
      (1 + R⁻¹) * ‖h‖ ^ 2 +
        ((1 + R) * (d : ℝ) * (C₀ / R) ^ 2 + 2 * (d : ℝ) * (C₀ / R) ^ 2) * ‖α‖ ^ 2)
      atTop (𝓝 (‖h‖ ^ 2)) := by
    have hinv : Tendsto (fun R : ℝ ↦ R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h1 : Tendsto (fun R : ℝ ↦ (1 + R⁻¹) * ‖h‖ ^ 2) atTop (𝓝 (‖h‖ ^ 2)) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add hinv).mul_const (‖h‖ ^ 2))
    have h2 : Tendsto (fun R : ℝ ↦ (1 + R) * (d : ℝ) * (C₀ / R) ^ 2) atTop (𝓝 0) := by
      have heq : (fun R : ℝ ↦ (1 + R) * (d : ℝ) * (C₀ / R) ^ 2) =ᶠ[atTop]
          fun R ↦ ((d : ℝ) * C₀ ^ 2) * (R⁻¹ ^ 2 + R⁻¹) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        field_simp [hR.ne']
      refine (Tendsto.congr' heq.symm ?_)
      simpa using (((hinv.pow 2).add hinv).const_mul ((d : ℝ) * C₀ ^ 2))
    have h3 : Tendsto (fun R : ℝ ↦ 2 * (d : ℝ) * (C₀ / R) ^ 2) atTop (𝓝 0) := by
      have heq : (fun R : ℝ ↦ 2 * (d : ℝ) * (C₀ / R) ^ 2) =
          fun R ↦ (2 * (d : ℝ) * C₀ ^ 2) * R⁻¹ ^ 2 := by ext R; ring
      rw [heq]
      simpa using ((hinv.pow 2).const_mul (2 * (d : ℝ) * C₀ ^ 2))
    simpa using h1.add (((h2.add h3).mul_const (‖α‖ ^ 2)))
  exact ge_of_tendsto htend_rhs (by
    filter_upwards [eventually_ge_atTop R₀] with R hR
    exact hbound_R R hR)

/-- **Global weak Bochner–Kodaira a priori estimate:** for any `α ∈ weakDbarKernel φ` with
`IsWeakDbarAdj φ α h`, the Levi-weighted norm `c(z) ∑ ‖α_j(z)‖² e^{-φ(z)}` is integrable on `ℂᵈ`
and bounded by `‖h‖²`. -/
theorem integral_levi_le_norm_sq_of_weakDbarKernel_weakDbarAdj
    {φ c : ℂᵈ → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : Continuous c) (hc_nn : ∀ z : ℂᵈ, 0 ≤ c z)
    (hlevi : ∀ (z : ℂᵈ) (w : Fin d → ℂ),
      c z * (∑ j : Fin d, ‖w j‖ ^ 2) ≤
        (∑ j : Fin d, ∑ k : Fin d,
          starRingEnd ℂ (w j) * MetaMathlibExt.complexHessian φ z k j * w k).re)
    {α : Lp ℂᵈ 2 (weightMeasure φ)} {h : Lp ℂ 2 (weightMeasure φ)}
    (hα_ker : α ∈ weakDbarKernel φ hφ.continuous) (hadj : IsWeakDbarAdj φ α h) :
    Integrable (fun z : ℂᵈ ↦ c z * (∑ j : Fin d, ‖α z j‖ ^ 2) * Real.exp (-φ z)) volume ∧
      (∫ z : ℂᵈ, c z * (∑ j : Fin d, ‖α z j‖ ^ 2) * Real.exp (-φ z)) ≤ ‖h‖ ^ 2 := by
  let F : ℂᵈ → ℝ := fun z ↦ c z * (∑ j : Fin d, ‖α z j‖ ^ 2) * Real.exp (-φ z)
  have hF_nn : ∀ z : ℂᵈ, 0 ≤ F z := fun z ↦
    mul_nonneg (mul_nonneg (hc_nn z) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (Real.exp_pos _).le
  have hF_meas : AEStronglyMeasurable F volume := by
    have hα_comp : ∀ j : Fin d, AEStronglyMeasurable (fun z : ℂᵈ ↦ α z j) volume := fun j ↦
      (aestronglyMeasurable_weightMeasure_iff hφ.continuous).mp
        (memLp_coord α j).aestronglyMeasurable
    exact (hc.aestronglyMeasurable.mul
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ (hα_comp j).norm.pow 2)).mul
      (Real.continuous_exp.comp hφ.continuous.neg).aestronglyMeasurable
  let g : ℕ → ℂᵈ → ℝ≥0∞ := fun n z ↦
    Set.indicator (closedBall (0 : ℂᵈ) ((n : ℝ) + 1)) (fun w ↦ ENNReal.ofReal (F w)) z
  have hg_meas : ∀ n : ℕ, AEMeasurable (g n) volume := fun n ↦
    (hF_meas.aemeasurable.ennreal_ofReal).indicator isClosed_closedBall.measurableSet
  have hg_mono : ∀ᵐ z : ℂᵈ ∂volume, Monotone (fun n : ℕ ↦ g n z) := by
    refine Eventually.of_forall fun z m n hmn ↦ ?_
    dsimp only [g]
    by_cases hm : z ∈ closedBall (0 : ℂᵈ) ((m : ℝ) + 1)
    · have hn : z ∈ closedBall (0 : ℂᵈ) ((n : ℝ) + 1) := by
        rw [mem_closedBall_zero_iff] at hm ⊢
        have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
        linarith
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hn]
    · rw [Set.indicator_of_notMem hm]; exact bot_le
  have hsup : ∀ z : ℂᵈ, (⨆ n : ℕ, g n z) = ENNReal.ofReal (F z) := by
    intro z
    refine le_antisymm (iSup_le fun n ↦ ?_) ?_
    · dsimp only [g]
      by_cases hn : z ∈ closedBall (0 : ℂᵈ) ((n : ℝ) + 1)
      · rw [Set.indicator_of_mem hn]
      · rw [Set.indicator_of_notMem hn]; exact bot_le
    · obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
      refine le_iSup_of_le n ?_
      have hmem : z ∈ closedBall (0 : ℂᵈ) ((n : ℝ) + 1) := by
        rw [mem_closedBall_zero_iff]; linarith
      simp [g, hmem]
  have hlint_le : (∫⁻ z : ℂᵈ, ENNReal.ofReal (F z)) ≤ ENNReal.ofReal (‖h‖ ^ 2) := by
    have heq : (∫⁻ z : ℂᵈ, ENNReal.ofReal (F z)) = ∫⁻ z : ℂᵈ, ⨆ n : ℕ, g n z := by
      congr 1; ext z; exact (hsup z).symm
    rw [heq, lintegral_iSup' hg_meas hg_mono]
    refine iSup_le fun n ↦ ?_
    have hball_int : IntegrableOn F (closedBall (0 : ℂᵈ) ((n : ℝ) + 1)) volume := by
      obtain ⟨Mc, hMc⟩ := (isCompact_closedBall (0 : ℂᵈ) ((n : ℝ) + 1)).exists_bound_of_continuousOn
        hc.continuousOn
      have hα_sq :
          Integrable (fun z : ℂᵈ ↦ (∑ j : Fin d, ‖α z j‖ ^ 2) * Real.exp (-φ z)) volume := by
        have h1 : (fun z : ℂᵈ ↦ (∑ j : Fin d, ‖α z j‖ ^ 2) * Real.exp (-φ z)) =
            fun z ↦ ∑ j : Fin d, ‖α z j‖ ^ 2 * Real.exp (-φ z) := by ext z; rw [Finset.sum_mul]
        rw [h1]
        exact integrable_finsetSum _ fun j _ ↦
          ((memLp_two_weightMeasure_iff hφ.continuous).mp
            (memLp_coord α j)).2
      refine ((hα_sq.const_mul Mc).integrableOn).mono' hF_meas.restrict ?_
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (hF_nn z)]
      have hc_le : c z ≤ Mc := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (hc_nn z)] using hMc z hz
      dsimp only [F]
      calc c z * (∑ j : Fin d, ‖α z j‖ ^ 2) * Real.exp (-φ z)
          = c z * ((∑ j : Fin d, ‖α z j‖ ^ 2) * Real.exp (-φ z)) := by ring
        _ ≤ Mc * ((∑ j : Fin d, ‖α z j‖ ^ 2) * Real.exp (-φ z)) :=
            mul_le_mul_of_nonneg_right hc_le
              (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Real.exp_pos _).le)
    have h1 : (∫⁻ z : ℂᵈ, g n z) =
        ENNReal.ofReal (∫ z in closedBall (0 : ℂᵈ) ((n : ℝ) + 1), F z) := by
      dsimp only [g]
      rw [lintegral_indicator isClosed_closedBall.measurableSet,
        ← ofReal_integral_eq_lintegral_ofReal hball_int (Eventually.of_forall hF_nn)]
    rw [h1]
    exact ENNReal.ofReal_le_ofReal
      (integral_closedBall_levi_le_of_weakDbarKernel_weakDbarAdj hφ hc hc_nn hlevi hα_ker hadj
        (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hF_int : Integrable F volume := by
    refine ⟨hF_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hF_nn)]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hF_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hF_int (Eventually.of_forall hF_nn)] at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hlint_le

/-! ### 4. Hörmander's `L²` `∂̄` existence theorem (`exists_holomorphic_sub_l2_bound`) -/

/-- The complex vector space of `C²` compactly supported `(0,1)`-forms `ℂᵈ → ℂᵈ`. -/
def smoothCompactForms (d : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin d)) where
  carrier := {α | ContDiff ℝ 2 α ∧ HasCompactSupport α}
  add_mem' := fun ha hb ↦ ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  smul_mem' := fun c _ ha ↦
    ⟨contDiff_const.smul ha.1, HasCompactSupport.of_support_subset_isCompact ha.2.isCompact
      fun z hz ↦ by by_contra hnot; exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot])⟩

private lemma dbarAdj_add {φ : ℂᵈ → ℝ} {f g : ℂᵈ → ℂ} {z : ℂᵈ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (j : Fin d) :
    dbarAdj φ j (fun w ↦ f w + g w) z = dbarAdj φ j f z + dbarAdj φ j g z := by
  unfold dbarAdj
  rw [wirtingerZ_add hf hg j]
  ring

private lemma dbarAdj_const_mul {φ : ℂᵈ → ℝ} {f : ℂᵈ → ℂ} {z : ℂᵈ}
    (hf : DifferentiableAt ℝ f z) (c : ℂ) (j : Fin d) :
    dbarAdj φ j (fun w ↦ c * f w) z = c * dbarAdj φ j f z := by
  unfold dbarAdj
  rw [wirtingerZ_const_mul hf c j]
  ring

private lemma isWeakDbarAdj_of_smooth {φ : ℂᵈ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (α : smoothCompactForms d) :
    let hfun : ℂᵈ → ℂ := fun z ↦ ∑ j : Fin d, dbarAdj φ j (fun w ↦ α.1 w j) z
    have hα_mem : MemLp α.1 2 (weightMeasure φ) :=
      memLp_two_weightMeasure_of_continuous_hasCompactSupport hφ.continuous α.2.1.continuous α.2.2
    have hh_mem : MemLp hfun 2 (weightMeasure φ) := by
      have hα_comp : ∀ j : Fin d, ContDiff ℝ 2 (fun w : ℂᵈ ↦ α.1 w j) := fun j ↦
        contDiff_coord α.2.1 j
      have hc : Continuous hfun := by
        refine continuous_finsetSum _ fun j _ ↦ ?_
        unfold dbarAdj
        exact (continuous_wirtingerZ ((hα_comp j).of_le (by norm_num)) j).sub
          ((continuous_wirtingerZ (Complex.ofRealCLM.contDiff.comp (hφ.of_le (by norm_num))) j).mul
            (hα_comp j).continuous)
      have hcs : HasCompactSupport hfun :=
        HasCompactSupport.of_support_subset_isCompact α.2.2.isCompact fun z hz ↦ by
          by_contra hnot
          have h0 : hfun z = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hev : (fun w : ℂᵈ ↦ α.1 w j) =ᶠ[𝓝 z] 0 :=
              Filter.mem_of_superset ((isClosed_tsupport α.1).isOpen_compl.mem_nhds hnot)
                fun w hw ↦ by simp [image_eq_zero_of_notMem_tsupport hw]
            have hval0 : α.1 z j = 0 := hev.eq_of_nhds
            have hfd0 : fderiv ℝ (fun w : ℂᵈ ↦ α.1 w j) z = 0 := by
              rw [hev.fderiv_eq]; exact fderiv_const_apply 0
            simp [dbarAdj, wirtingerZ, hval0, hfd0]
          exact hz h0
      exact memLp_two_weightMeasure_of_continuous_hasCompactSupport hφ.continuous hc hcs
    IsWeakDbarAdj φ (hα_mem.toLp α.1) (hh_mem.toLp hfun) := by
  intro hfun hα_mem hh_mem u hu hu_cs
  have hcoe1 : (hα_mem.toLp α.1 : ℂᵈ → ℂᵈ) =ᵐ[volume] α.1 :=
    (ae_eq_weightMeasure_iff hφ.continuous).mp (MemLp.coeFn_toLp _)
  have hcoe2 : (hh_mem.toLp hfun : ℂᵈ → ℂ) =ᵐ[volume] hfun :=
    (ae_eq_weightMeasure_iff hφ.continuous).mp (MemLp.coeFn_toLp _)
  have hL : (∫ z : ℂᵈ, (∑ j : Fin d, starRingEnd ℂ (wirtingerZBar j u z) *
        (hα_mem.toLp α.1) z j) * (Real.exp (-φ z) : ℂ)) =
      ∑ j : Fin d, ∫ z : ℂᵈ, starRingEnd ℂ (wirtingerZBar j u z) * α.1 z j *
        (Real.exp (-φ z) : ℂ) := by
    have h1 : (∫ z : ℂᵈ, (∑ j : Fin d, starRingEnd ℂ (wirtingerZBar j u z) *
          (hα_mem.toLp α.1) z j) * (Real.exp (-φ z) : ℂ)) =
        ∫ z : ℂᵈ, ∑ j : Fin d, starRingEnd ℂ (wirtingerZBar j u z) * α.1 z j *
          (Real.exp (-φ z) : ℂ) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hcoe1] with z hz
      rw [hz, Finset.sum_mul]
    rw [h1, MeasureTheory.integral_finsetSum]
    intro j _
    have hc : Continuous (fun z : ℂᵈ ↦ starRingEnd ℂ (wirtingerZBar j u z) * α.1 z j *
        (Real.exp (-φ z) : ℂ)) :=
      ((Complex.conjCLE.continuous.comp (continuous_wirtingerZBar (hu.of_le (by norm_num)) j)).mul
        ((contDiff_coord α.2.1 j).continuous)).mul
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφ.continuous.neg))
    have hcs : HasCompactSupport (fun z : ℂᵈ ↦ starRingEnd ℂ (wirtingerZBar j u z) * α.1 z j *
        (Real.exp (-φ z) : ℂ)) :=
      HasCompactSupport.of_support_subset_isCompact α.2.2.isCompact fun z hz ↦ by
        by_contra hnot; exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot])
    exact hc.integrable_of_hasCompactSupport hcs
  have hR : (∫ z : ℂᵈ, starRingEnd ℂ (u z) * (hh_mem.toLp hfun) z * (Real.exp (-φ z) : ℂ)) =
      ∑ j : Fin d, ∫ z : ℂᵈ, starRingEnd ℂ (u z) * dbarAdj φ j (fun w ↦ α.1 w j) z *
        (Real.exp (-φ z) : ℂ) := by
    have h1 : (∫ z : ℂᵈ, starRingEnd ℂ (u z) * (hh_mem.toLp hfun) z * (Real.exp (-φ z) : ℂ)) =
        ∫ z : ℂᵈ, ∑ j : Fin d, starRingEnd ℂ (u z) * dbarAdj φ j (fun w ↦ α.1 w j) z *
          (Real.exp (-φ z) : ℂ) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hcoe2] with z hz
      rw [hz]; dsimp only [hfun]; rw [Finset.mul_sum, Finset.sum_mul]
    rw [h1, MeasureTheory.integral_finsetSum]
    intro j _
    have hα_comp : ContDiff ℝ 1 (fun w : ℂᵈ ↦ α.1 w j) :=
      contDiff_coord (α.2.1.of_le (by norm_num)) j
    have hc : Continuous (fun z : ℂᵈ ↦ starRingEnd ℂ (u z) * dbarAdj φ j (fun w ↦ α.1 w j) z *
        (Real.exp (-φ z) : ℂ)) := by
      refine ((Complex.conjCLE.continuous.comp hu.continuous).mul ?_).mul
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφ.continuous.neg))
      unfold dbarAdj
      exact (continuous_wirtingerZ hα_comp j).sub
        ((continuous_wirtingerZ (Complex.ofRealCLM.contDiff.comp (hφ.of_le (by norm_num))) j).mul
          hα_comp.continuous)
    have hcs : HasCompactSupport (fun z : ℂᵈ ↦ starRingEnd ℂ (u z) *
        dbarAdj φ j (fun w ↦ α.1 w j) z * (Real.exp (-φ z) : ℂ)) :=
      HasCompactSupport.of_support_subset_isCompact hu_cs.isCompact fun z hz ↦ by
        by_contra hnot; exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot])
    exact hc.integrable_of_hasCompactSupport hcs
  rw [hL, hR, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦
    integral_conj_wirtingerZBar_mul_exp (hφ.of_le (by norm_num)) (hu.of_le (by norm_num))
      (contDiff_coord (α.2.1.of_le (by norm_num)) j) hu_cs j

/-- **Hörmander's `L²` `∂̄` existence theorem on `ℂᵈ`:** given a `C²` weight `φ : ℂᵈ → ℝ` whose
complex Hessian has continuous positive lower bound `c : ℂᵈ → ℝ`, and any `χ ∈ C_c²(ℂᵈ, ℂ)`,
there exists an entire holomorphic function `F : ℂᵈ → ℂ` satisfying
`∫ ‖F(z) - χ(z)‖² e^{-φ(z)} dz ≤ ∫ c(z)⁻¹ ‖∂̄ χ(z)‖² e^{-φ(z)} dz`. -/
theorem exists_holomorphic_sub_l2_bound {φ c : ℂᵈ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : Continuous c) (hc_pos : ∀ z : ℂᵈ, 0 < c z)
    (hlevi : ∀ (z : ℂᵈ) (w : Fin d → ℂ),
      c z * (∑ j : Fin d, ‖w j‖ ^ 2) ≤
        (∑ j : Fin d, ∑ k : Fin d,
          starRingEnd ℂ (w j) * MetaMathlibExt.complexHessian φ z k j * w k).re)
    {χ : ℂᵈ → ℂ} (hχ : ContDiff ℝ 2 χ) (hχ_cs : HasCompactSupport χ) :
    ∃ F : ℂᵈ → ℂ,
      Differentiable ℂ F ∧
      Integrable (fun z : ℂᵈ ↦ ‖F z - χ z‖ ^ 2 * Real.exp (-φ z)) volume ∧
      (∫ z : ℂᵈ, ‖F z - χ z‖ ^ 2 * Real.exp (-φ z)) ≤
        ∫ z : ℂᵈ, (c z)⁻¹ * (∑ j : Fin d, ‖wirtingerZBar j χ z‖ ^ 2) * Real.exp (-φ z) := by
  have hφ_cont : Continuous φ := hφ.continuous
  have hφ_c1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hc_nn : ∀ z : ℂᵈ, 0 ≤ c z := fun z ↦ (hc_pos z).le
  let M : ℝ := ∫ z : ℂᵈ, (c z)⁻¹ * (∑ j : Fin d, ‖wirtingerZBar j χ z‖ ^ 2) * Real.exp (-φ z)
  have hM_nn : 0 ≤ M := MeasureTheory.integral_nonneg fun z ↦
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (hc_nn z)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (Real.exp_pos _).le
  have hint_M : Integrable (fun z : ℂᵈ ↦
      (c z)⁻¹ * (∑ j : Fin d, ‖wirtingerZBar j χ z‖ ^ 2) * Real.exp (-φ z)) volume := by
    have hcont : Continuous (fun z : ℂᵈ ↦
        (c z)⁻¹ * (∑ j : Fin d, ‖wirtingerZBar j χ z‖ ^ 2) * Real.exp (-φ z)) :=
      ((hc.inv₀ (fun z ↦ (hc_pos z).ne')).mul
        (continuous_finsetSum _ fun j _ ↦
          (continuous_wirtingerZBar (hχ.of_le (by norm_num)) j).norm.pow 2)).mul
        (Real.continuous_exp.comp hφ_cont.neg)
    have hcs : HasCompactSupport (fun z : ℂᵈ ↦
        (c z)⁻¹ * (∑ j : Fin d, ‖wirtingerZBar j χ z‖ ^ 2) * Real.exp (-φ z)) :=
      HasCompactSupport.of_support_subset_isCompact hχ_cs.isCompact fun z hz ↦ by
        by_contra hnot
        exact hz (by simp [wirtingerZBar, fderiv_eq_zero_of_notMem_tsupport hnot])
    exact hcont.integrable_of_hasCompactSupport hcs
  -- Helpers mapping `smoothCompactForms d` into `H₁` and `H₀`
  let toH1 : smoothCompactForms d → Lp ℂᵈ 2 (weightMeasure φ) := fun α ↦
    (memLp_two_weightMeasure_of_continuous_hasCompactSupport
      hφ_cont α.2.1.continuous α.2.2).toLp α.1
  have hdiv_mem : ∀ α : smoothCompactForms d,
      MemLp (fun z : ℂᵈ ↦ ∑ j : Fin d, dbarAdj φ j (fun w ↦ α.1 w j) z) 2 (weightMeasure φ) := by
    intro α
    have hα_comp : ∀ j : Fin d, ContDiff ℝ 2 (fun w : ℂᵈ ↦ α.1 w j) := fun j ↦
      contDiff_coord α.2.1 j
    have hcont : Continuous (fun z : ℂᵈ ↦ ∑ j : Fin d, dbarAdj φ j (fun w ↦ α.1 w j) z) := by
      refine continuous_finsetSum _ fun j _ ↦ ?_
      unfold dbarAdj
      exact (continuous_wirtingerZ ((hα_comp j).of_le (by norm_num)) j).sub
        ((continuous_wirtingerZ (Complex.ofRealCLM.contDiff.comp hφ_c1) j).mul
          (hα_comp j).continuous)
    have hcs : HasCompactSupport (fun z : ℂᵈ ↦ ∑ j : Fin d, dbarAdj φ j (fun w ↦ α.1 w j) z) :=
      HasCompactSupport.of_support_subset_isCompact α.2.2.isCompact fun z hz ↦ by
        by_contra hnot
        have h0 : (∑ j : Fin d, dbarAdj φ j (fun w ↦ α.1 w j) z) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hev : (fun w : ℂᵈ ↦ α.1 w j) =ᶠ[𝓝 z] 0 :=
            Filter.mem_of_superset ((isClosed_tsupport α.1).isOpen_compl.mem_nhds hnot)
              fun w hw ↦ by simp [image_eq_zero_of_notMem_tsupport hw]
          have hval0 : α.1 z j = 0 := hev.eq_of_nhds
          have hfd0 : fderiv ℝ (fun w : ℂᵈ ↦ α.1 w j) z = 0 := by
            rw [hev.fderiv_eq]; exact fderiv_const_apply 0
          simp [dbarAdj, wirtingerZ, hval0, hfd0]
        exact hz h0
    exact memLp_two_weightMeasure_of_continuous_hasCompactSupport hφ_cont hcont hcs
  let e0 : smoothCompactForms d →ₗ[ℂ] Lp ℂ 2 (weightMeasure φ) :=
    { toFun := fun α ↦ (hdiv_mem α).toLp (fun z ↦ ∑ j : Fin d, dbarAdj φ j (fun w ↦ α.1 w j) z)
      map_add' := fun α β ↦ by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (hdiv_mem (α + β)),
          Lp.coeFn_add ((hdiv_mem α).toLp _) ((hdiv_mem β).toLp _),
          MemLp.coeFn_toLp (hdiv_mem α), MemLp.coeFn_toLp (hdiv_mem β)] with z hz1 hz2 hz3 hz4
        rw [hz1, hz2, Pi.add_apply, hz3, hz4, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hda : DifferentiableAt ℝ (fun w : ℂᵈ ↦ α.1 w j) z :=
          (contDiff_coord α.2.1 j).differentiable (by simp) |>.differentiableAt
        have hdb : DifferentiableAt ℝ (fun w : ℂᵈ ↦ β.1 w j) z :=
          (contDiff_coord β.2.1 j).differentiable (by simp) |>.differentiableAt
        exact dbarAdj_add hda hdb j
      map_smul' := fun c α ↦ by
        refine Lp.ext ?_
        filter_upwards [MemLp.coeFn_toLp (hdiv_mem (c • α)),
          Lp.coeFn_smul c ((hdiv_mem α).toLp _),
          MemLp.coeFn_toLp (hdiv_mem α)] with z hz1 hz2 hz3
        rw [hz1, RingHom.id_apply, hz2, Pi.smul_apply, hz3, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hda : DifferentiableAt ℝ (fun w : ℂᵈ ↦ α.1 w j) z :=
          (contDiff_coord α.2.1 j).differentiable (by simp) |>.differentiableAt
        exact dbarAdj_const_mul hda c j }
  let gχ : Lp ℂᵈ 2 (weightMeasure φ) := dbarFormLp φ hφ_cont χ (hχ.of_le (by norm_num)) hχ_cs
  have hmem_toH1 : ∀ γ : smoothCompactForms d, MemLp γ.1 2 (weightMeasure φ) := fun γ ↦
    memLp_two_weightMeasure_of_continuous_hasCompactSupport hφ_cont γ.2.1.continuous γ.2.2
  let fLin : smoothCompactForms d →ₗ[ℂ] ℂ :=
    { toFun := fun α ↦ -⟪gχ, toH1 α⟫_ℂ
      map_add' := fun α β ↦ by
        have hadd : toH1 (α + β) = toH1 α + toH1 β := by
          refine Lp.ext ?_
          filter_upwards [MemLp.coeFn_toLp (hmem_toH1 (α + β)),
            Lp.coeFn_add (toH1 α) (toH1 β),
            MemLp.coeFn_toLp (hmem_toH1 α),
            MemLp.coeFn_toLp (hmem_toH1 β)] with z hz1 hz2 hz3 hz4
          rw [hz1, hz2, Pi.add_apply, hz3, hz4]; rfl
        rw [hadd, inner_add_right, neg_add]
      map_smul' := fun c α ↦ by
        have hsmul : toH1 (c • α) = c • toH1 α := by
          refine Lp.ext ?_
          filter_upwards [MemLp.coeFn_toLp (hmem_toH1 (c • α)),
            Lp.coeFn_smul c (toH1 α),
            MemLp.coeFn_toLp (hmem_toH1 α)] with z hz1 hz2 hz3
          rw [hz1, hz2, Pi.smul_apply, hz3]; rfl
        rw [hsmul, inner_smul_right, RingHom.id_apply, smul_eq_mul, mul_neg] }
  -- Key norm bound: `‖fLin α‖ ≤ √M * ‖e0 α‖` for every `α ∈ smoothCompactForms d`
  have hnorm_bd : ∀ α : smoothCompactForms d, ‖fLin α‖ ≤ Real.sqrt M * ‖e0 α‖ := by
    intro α
    let K := weakDbarKernel φ hφ_cont
    let α₁ : Lp ℂᵈ 2 (weightMeasure φ) := K.starProjection (toH1 α)
    have hα₁_ker : α₁ ∈ K := Submodule.coe_mem _
    have hadj0 : IsWeakDbarAdj φ (toH1 α) (e0 α) := isWeakDbarAdj_of_smooth hφ α
    have hadj1 : IsWeakDbarAdj φ α₁ (e0 α) := isWeakDbarAdj_starProjection hφ_cont hadj0
    have hlevi_bd := integral_levi_le_norm_sq_of_weakDbarKernel_weakDbarAdj hφ hc hc_nn hlevi
      hα₁_ker hadj1
    -- Since `gχ ∈ K`, `⟪gχ, toH1 α⟫ = ⟪gχ, α₁⟫`
    have hgχ_ker : gχ ∈ K := dbarFormLp_mem_weakDbarKernel hφ_cont hχ hχ_cs
    have hinner_eq : ⟪gχ, toH1 α⟫_ℂ = ⟪gχ, α₁⟫_ℂ := by
      have horth : toH1 α - α₁ ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal (toH1 α)
      have h0 : ⟪gχ, toH1 α - α₁⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp horth _ hgχ_ker
      rw [inner_sub_right, sub_eq_zero] at h0
      exact h0
    have hcoe_gχ : (gχ : ℂᵈ → ℂᵈ) =ᵐ[volume] dbarForm χ :=
      (ae_eq_weightMeasure_iff hφ_cont).mp (MemLp.coeFn_toLp _)
    have hinner_val : ⟪gχ, α₁⟫_ℂ =
        ∫ z : ℂᵈ, (∑ j : Fin d, starRingEnd ℂ (wirtingerZBar j χ z) * α₁ z j) *
          (Real.exp (-φ z) : ℂ) := by
      rw [inner_H1_eq hφ_cont]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hcoe_gχ] with z hz
      simp only [hz, dbarForm_apply]
    let I : ℝ := ∫ z : ℂᵈ, (∑ j : Fin d, ‖wirtingerZBar j χ z‖ * ‖α₁ z j‖) * Real.exp (-φ z)
    have hI_nn : 0 ≤ I := MeasureTheory.integral_nonneg fun z ↦
      mul_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (Real.exp_pos _).le
    have hint_I : Integrable (fun z : ℂᵈ ↦
        (∑ j : Fin d, ‖wirtingerZBar j χ z‖ * ‖α₁ z j‖) * Real.exp (-φ z)) volume := by
      have hmeas : AEStronglyMeasurable (fun z : ℂᵈ ↦
          (∑ j : Fin d, ‖wirtingerZBar j χ z‖ * ‖α₁ z j‖) * Real.exp (-φ z)) volume :=
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
          (continuous_wirtingerZBar (hχ.of_le (by norm_num)) j).norm.aestronglyMeasurable.mul
            (((aestronglyMeasurable_weightMeasure_iff hφ_cont).mp
              (memLp_coord α₁ j).aestronglyMeasurable).norm)).mul
          (Real.continuous_exp.comp hφ_cont.neg).aestronglyMeasurable
      refine (hint_M.add hlevi_bd.1).mono' hmeas (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (Real.exp_pos _).le)]
      have hsum : (∑ j : Fin d, ‖wirtingerZBar j χ z‖ * ‖α₁ z j‖) ≤
          (c z)⁻¹ * (∑ j : Fin d, ‖wirtingerZBar j χ z‖ ^ 2) +
            c z * (∑ j : Fin d, ‖α₁ z j‖ ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hsq := mul_nonneg (inv_nonneg.mpr (hc_nn z))
          (sq_nonneg (‖wirtingerZBar j χ z‖ - c z * ‖α₁ z j‖))
        have hexp : (c z)⁻¹ * (‖wirtingerZBar j χ z‖ - c z * ‖α₁ z j‖) ^ 2 =
            (c z)⁻¹ * ‖wirtingerZBar j χ z‖ ^ 2 - 2 * (‖wirtingerZBar j χ z‖ * ‖α₁ z j‖) +
              c z * ‖α₁ z j‖ ^ 2 := by
          field_simp [(hc_pos z).ne']; ring
        have hnn_term : 0 ≤ ‖wirtingerZBar j χ z‖ * ‖α₁ z j‖ :=
          mul_nonneg (norm_nonneg _) (norm_nonneg _)
        linarith
      have hmul := mul_le_mul_of_nonneg_right hsum (Real.exp_pos (-φ z)).le
      dsimp only [Pi.add_apply]
      linarith
    have hnorm_le_I : ‖fLin α‖ ≤ I := by
      change ‖-⟪gχ, toH1 α⟫_ℂ‖ ≤ I
      rw [norm_neg, hinner_eq, hinner_val]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      have hint_in : Integrable (fun z : ℂᵈ ↦
          ‖(∑ j : Fin d, starRingEnd ℂ (wirtingerZBar j χ z) * α₁ z j) *
              (Real.exp (-φ z) : ℂ)‖) volume := by
        have h1 := (integrable_weightMeasure_iff hφ_cont).mp (L2.integrable_inner (𝕜 := ℂ) gχ α₁)
        refine h1.norm.congr ?_
        filter_upwards [hcoe_gχ] with z hz
        rw [Complex.real_smul, PiLp.inner_apply]
        have hs : (∑ j : Fin d, ⟪gχ z j, α₁ z j⟫_ℂ) =
            ∑ j : Fin d, starRingEnd ℂ (wirtingerZBar j χ z) * α₁ z j := by
          refine Finset.sum_congr rfl fun j _ ↦ by
            rw [hz, dbarForm_apply, RCLike.inner_apply, mul_comm]
        rw [hs, mul_comm]
      refine MeasureTheory.integral_mono hint_in hint_I fun z ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
        (Real.exp_pos _).le
      rw [norm_mul, Complex.norm_conj]
    -- Quadratic Cauchy–Schwarz: `I² ≤ M * ‖e0 α‖²`
    have hI_sq : I ^ 2 ≤ M * ‖e0 α‖ ^ 2 := by
      have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * M - 2 * t * I + ‖e0 α‖ ^ 2 := by
        intro t
        have hpt : ∀ z : ℂᵈ, 0 ≤
            t ^ 2 * ((c z)⁻¹ * (∑ j : Fin d, ‖wirtingerZBar j χ z‖ ^ 2) * Real.exp (-φ z)) -
              2 * t * ((∑ j : Fin d, ‖wirtingerZBar j χ z‖ * ‖α₁ z j‖) * Real.exp (-φ z)) +
              (c z * (∑ j : Fin d, ‖α₁ z j‖ ^ 2) * Real.exp (-φ z)) := by
          intro z
          have hsum : 0 ≤ ∑ j : Fin d,
              (c z)⁻¹ * (t * ‖wirtingerZBar j χ z‖ - c z * ‖α₁ z j‖) ^ 2 :=
            Finset.sum_nonneg fun j _ ↦ mul_nonneg (inv_nonneg.mpr (hc_nn z)) (sq_nonneg _)
          have hexp : (∑ j : Fin d,
                (c z)⁻¹ * (t * ‖wirtingerZBar j χ z‖ - c z * ‖α₁ z j‖) ^ 2) =
              t ^ 2 * ((c z)⁻¹ * ∑ j : Fin d, ‖wirtingerZBar j χ z‖ ^ 2) -
                2 * t * (∑ j : Fin d, ‖wirtingerZBar j χ z‖ * ‖α₁ z j‖) +
                c z * ∑ j : Fin d, ‖α₁ z j‖ ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            field_simp [(hc_pos z).ne']; ring
          rw [hexp] at hsum
          have hmul := mul_nonneg hsum (Real.exp_pos (-φ z)).le
          linarith
        have hnn : 0 ≤ ∫ z : ℂᵈ,
            (t ^ 2 * ((c z)⁻¹ * (∑ j : Fin d, ‖wirtingerZBar j χ z‖ ^ 2) * Real.exp (-φ z)) -
              2 * t * ((∑ j : Fin d, ‖wirtingerZBar j χ z‖ * ‖α₁ z j‖) * Real.exp (-φ z)) +
              (c z * (∑ j : Fin d, ‖α₁ z j‖ ^ 2) * Real.exp (-φ z))) :=
          MeasureTheory.integral_nonneg hpt
        have ha1 : Integrable (fun z : ℂᵈ ↦
            t ^ 2 * ((c z)⁻¹ * (∑ j : Fin d, ‖wirtingerZBar j χ z‖ ^ 2) * Real.exp (-φ z)))
            volume := hint_M.const_mul (t ^ 2)
        have ha2 : Integrable (fun z : ℂᵈ ↦
            2 * t * ((∑ j : Fin d, ‖wirtingerZBar j χ z‖ * ‖α₁ z j‖) * Real.exp (-φ z)))
            volume := hint_I.const_mul (2 * t)
        have ha12 : Integrable (fun z : ℂᵈ ↦
            t ^ 2 * ((c z)⁻¹ * (∑ j : Fin d, ‖wirtingerZBar j χ z‖ ^ 2) * Real.exp (-φ z)) -
              2 * t * ((∑ j : Fin d, ‖wirtingerZBar j χ z‖ * ‖α₁ z j‖) * Real.exp (-φ z)))
            volume := ha1.sub ha2
        rw [MeasureTheory.integral_add ha12 hlevi_bd.1,
          MeasureTheory.integral_sub ha1 ha2, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const_mul] at hnn
        linarith [hlevi_bd.2]
      by_cases hM0 : M = 0
      · have hI0 : I = 0 := by
          by_contra hne
          have hI_pos : 0 < I := lt_of_le_of_ne hI_nn (Ne.symm hne)
          have h1 := hquad ((‖e0 α‖ ^ 2 + 1) / (2 * I))
          rw [hM0, mul_zero, zero_sub] at h1
          have : 2 * ((‖e0 α‖ ^ 2 + 1) / (2 * I)) * I = ‖e0 α‖ ^ 2 + 1 := by
            field_simp [hI_pos.ne']
          linarith
        rw [hI0, hM0]; simp
      · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
        have h1 := hquad (I / M)
        have hmul := mul_nonneg hM_pos.le h1
        have halg : M * ((I / M) ^ 2 * M - 2 * (I / M) * I + ‖e0 α‖ ^ 2) =
            M * ‖e0 α‖ ^ 2 - I ^ 2 := by
          field_simp [hM_pos.ne']; ring
        linarith
    have hsqrt : I ≤ Real.sqrt M * ‖e0 α‖ := by
      have h1 : I ^ 2 ≤ (Real.sqrt M * ‖e0 α‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hM_nn]; exact hI_sq
      have hmul_nn : 0 ≤ Real.sqrt M * ‖e0 α‖ :=
        mul_nonneg (Real.sqrt_nonneg M) (norm_nonneg (e0 α))
      nlinarith
    exact hnorm_le_I.trans hsqrt
  -- Extend `fLin` continuously to the closure `Wcl` of `range e0` in `H₀`
  let W₀ : Submodule ℂ (Lp ℂ 2 (weightMeasure φ)) := LinearMap.range e0
  let Wcl : Submodule ℂ (Lp ℂ 2 (weightMeasure φ)) := W₀.topologicalClosure
  have : CompleteSpace Wcl := W₀.isClosed_topologicalClosure.completeSpace_coe
  let e : smoothCompactForms d →ₗ[ℂ] Wcl :=
    { toFun := fun α ↦ ⟨e0 α, W₀.le_topologicalClosure (LinearMap.mem_range_self e0 α)⟩
      map_add' := fun α β ↦ Subtype.ext (map_add e0 α β)
      map_smul' := fun c α ↦ Subtype.ext (map_smul e0 c α) }
  have he_dense : DenseRange e := by
    rw [denseRange_iff_closure_range, eq_univ_iff_forall]
    intro y
    rw [_root_.mem_closure_iff]
    intro U hU hyU
    rw [isOpen_induced_iff] at hU
    obtain ⟨V, hV_open, rfl⟩ := hU
    have hy_cl : (y : Lp ℂ 2 (weightMeasure φ)) ∈ closure (W₀ : Set (Lp ℂ 2 (weightMeasure φ))) :=
      y.2
    obtain ⟨w, hwV, hwW₀⟩ := _root_.mem_closure_iff.mp hy_cl V hV_open hyU
    obtain ⟨α, rfl⟩ := hwW₀
    exact ⟨e α, hwV, ⟨α, rfl⟩⟩
  have hnorm_e : ∀ α : smoothCompactForms d, ‖fLin α‖ ≤ Real.sqrt M * ‖e α‖ := hnorm_bd
  let L : StrongDual ℂ Wcl := fLin.extendOfNorm e
  have hL_norm : ‖L‖ ≤ Real.sqrt M :=
    LinearMap.opNorm_extendOfNorm_le he_dense (Real.sqrt_nonneg M) hnorm_e
  have hL_eq : ∀ α : smoothCompactForms d, L (e α) = fLin α :=
    LinearMap.extendOfNorm_eq he_dense ⟨Real.sqrt M, hnorm_e⟩
  let vSub : Wcl := (InnerProductSpace.toDual ℂ Wcl).symm L
  let v : Lp ℂ 2 (weightMeasure φ) := vSub
  have hv_norm_sq : ‖v‖ ^ 2 ≤ M := by
    have hnv : ‖v‖ ≤ Real.sqrt M := by
      change ‖vSub‖ ≤ Real.sqrt M
      rw [LinearIsometryEquiv.norm_map]
      exact hL_norm
    calc ‖v‖ ^ 2 ≤ (Real.sqrt M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnv 2
      _ = M := Real.sq_sqrt hM_nn
  have hv_inner : ∀ α : smoothCompactForms d, ⟪v, e0 α⟫_ℂ = -⟪gχ, toH1 α⟫_ℂ := by
    intro α
    have h1 : ⟪v, e0 α⟫_ℂ = ⟪vSub, e α⟫_ℂ := rfl
    rw [h1, InnerProductSpace.toDual_symm_apply, hL_eq α]
    rfl
  -- Deduce weak `∂̄ (χ - v) = 0` by testing with `α_k = e^φ conj(η)`
  have hweak_holo : ∀ (k : Fin d) (η : ℂᵈ → ℂ), ContDiff ℝ 2 η → HasCompactSupport η →
      (∫ z : ℂᵈ, (χ z - v z) * wirtingerZBar k η z) = 0 := by
    intro k η hη hη_cs
    let gfun : ℂᵈ → ℂ := fun z ↦ (Real.exp (φ z) : ℂ) * starRingEnd ℂ (η z)
    have hg_c2 : ContDiff ℝ 2 gfun :=
      (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hφ)).mul
        (Complex.conjCLE.contDiff.comp hη)
    have hg_cs : HasCompactSupport gfun :=
      HasCompactSupport.of_support_subset_isCompact hη_cs.isCompact fun z hz ↦ by
        by_contra hnot; exact hz (by simp [gfun, image_eq_zero_of_notMem_tsupport hnot])
    let α : smoothCompactForms d :=
      ⟨fun z ↦ gfun z • stdBasis k,
        hg_c2.smul contDiff_const,
        HasCompactSupport.of_support_subset_isCompact hg_cs.isCompact fun z hz ↦ by
          by_contra hnot; exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot])⟩
    have htest := hv_inner α
    rw [inner_H0_eq hφ_cont, inner_H1_eq hφ_cont] at htest
    have hcoe_e0 : (e0 α : ℂᵈ → ℂ) =ᵐ[volume]
        fun z ↦ ∑ j : Fin d, dbarAdj φ j (fun w ↦ α.1 w j) z :=
      (ae_eq_weightMeasure_iff hφ_cont).mp (MemLp.coeFn_toLp (hdiv_mem α))
    have hcoe_toH1 : (toH1 α : ℂᵈ → ℂᵈ) =ᵐ[volume] α.1 :=
      (ae_eq_weightMeasure_iff hφ_cont).mp (MemLp.coeFn_toLp (hmem_toH1 α))
    have hcoe_gχ : (gχ : ℂᵈ → ℂᵈ) =ᵐ[volume] dbarForm χ :=
      (ae_eq_weightMeasure_iff hφ_cont).mp (MemLp.coeFn_toLp _)
    have hα_coord : ∀ (j : Fin d) (z : ℂᵈ), α.1 z j = if j = k then gfun z else 0 := by
      intro j z
      change (gfun z • stdBasis k) j = _
      simp [PiLp.smul_apply, stdBasis_apply]
    have hdbarAdj_k : ∀ z : ℂᵈ,
        (∑ j : Fin d, dbarAdj φ j (fun w ↦ α.1 w j) z) =
          (Real.exp (φ z) : ℂ) * starRingEnd ℂ (wirtingerZBar k η z) := by
      intro z
      have hterm : ∀ j : Fin d,
          dbarAdj φ j (fun w ↦ α.1 w j) z =
            if j = k then (Real.exp (φ z) : ℂ) * starRingEnd ℂ (wirtingerZBar k η z) else 0 := by
        intro j
        by_cases hjk : j = k
        · subst hjk
          have heq : (fun w : ℂᵈ ↦ α.1 w j) = gfun := by ext w; simp [hα_coord]
          simp only [↓reduceIte]
          rw [heq]
          have hconj_d : DifferentiableAt ℝ (fun w : ℂᵈ ↦ starRingEnd ℂ (η w)) z :=
            Complex.conjCLE.differentiableAt.comp z (hη.differentiable (by simp)).differentiableAt
          dsimp only [gfun]
          rw [dbarAdj_exp_mul (hφ.differentiable (by simp)).differentiableAt hconj_d j,
            wirtingerZ_conj (hη.differentiable (by simp)).differentiableAt j]
        · simp only [hjk, ↓reduceIte]
          have heq : (fun w : ℂᵈ ↦ α.1 w j) = fun _ ↦ 0 := by ext w; simp [hα_coord, hjk]
          rw [heq]; simp [dbarAdj, wirtingerZ]
      simp_rw [hterm]
      simp
    have hLHS_eq : (∫ z : ℂᵈ, starRingEnd ℂ (v z) * (e0 α) z * (Real.exp (-φ z) : ℂ)) =
        starRingEnd ℂ (∫ z : ℂᵈ, v z * wirtingerZBar k η z) := by
      rw [← integral_conj]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hcoe_e0] with z hz
      rw [hz, hdbarAdj_k z]
      have hexp1 : (Real.exp (φ z) : ℂ) * (Real.exp (-φ z) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
      rw [map_mul]
      calc starRingEnd ℂ (v z) * ((Real.exp (φ z) : ℂ) * starRingEnd ℂ (wirtingerZBar k η z)) *
              (Real.exp (-φ z) : ℂ)
          = starRingEnd ℂ (v z) * starRingEnd ℂ (wirtingerZBar k η z) *
              ((Real.exp (φ z) : ℂ) * (Real.exp (-φ z) : ℂ)) := by ring
        _ = starRingEnd ℂ (v z) * starRingEnd ℂ (wirtingerZBar k η z) := by rw [hexp1, mul_one]
    have hRHS_eq : -(∫ z : ℂᵈ, (∑ j : Fin d, starRingEnd ℂ (gχ z j) * (toH1 α) z j) *
          (Real.exp (-φ z) : ℂ)) =
        starRingEnd ℂ (∫ z : ℂᵈ, χ z * wirtingerZBar k η z) := by
      have h1 : (∫ z : ℂᵈ, (∑ j : Fin d, starRingEnd ℂ (gχ z j) * (toH1 α) z j) *
            (Real.exp (-φ z) : ℂ)) =
          starRingEnd ℂ (∫ z : ℂᵈ, wirtingerZBar k χ z * η z) := by
        rw [← integral_conj]
        refine MeasureTheory.integral_congr_ae ?_
        filter_upwards [hcoe_gχ, hcoe_toH1] with z hzg hzα
        rw [hzg, hzα]
        have hsum : (∑ j : Fin d, starRingEnd ℂ (dbarForm χ z j) * α.1 z j) =
            starRingEnd ℂ (wirtingerZBar k χ z) * gfun z := by
          have ht : ∀ j : Fin d, starRingEnd ℂ (dbarForm χ z j) * α.1 z j =
              if j = k then starRingEnd ℂ (wirtingerZBar k χ z) * gfun z else 0 := by
            intro j
            rw [dbarForm_apply, hα_coord]
            split_ifs with hjk
            · subst hjk; rfl
            · simp
          simp_rw [ht]; simp
        rw [hsum]
        dsimp only [gfun]
        have hexp1 : (Real.exp (φ z) : ℂ) * (Real.exp (-φ z) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
            Complex.ofReal_one]
        rw [map_mul]
        calc starRingEnd ℂ (wirtingerZBar k χ z) *
                ((Real.exp (φ z) : ℂ) * starRingEnd ℂ (η z)) * (Real.exp (-φ z) : ℂ)
            = starRingEnd ℂ (wirtingerZBar k χ z) * starRingEnd ℂ (η z) *
                ((Real.exp (φ z) : ℂ) * (Real.exp (-φ z) : ℂ)) := by ring
          _ = starRingEnd ℂ (wirtingerZBar k χ z) * starRingEnd ℂ (η z) := by rw [hexp1, mul_one]
      rw [h1, ← map_neg]
      congr 1
      have hprod_c1 : ContDiff ℝ 1 (fun z : ℂᵈ ↦ χ z * η z) :=
        (hχ.of_le (by norm_num)).mul (hη.of_le (by norm_num))
      have hprod_cs : HasCompactSupport (fun z : ℂᵈ ↦ χ z * η z) :=
        HasCompactSupport.of_support_subset_isCompact hη_cs.isCompact fun z hz ↦ by
          by_contra hnot; exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot])
      have hzero := integral_wirtingerZBar_eq_zero hprod_c1 hprod_cs k
      have hrule : (fun z : ℂᵈ ↦ wirtingerZBar k (fun w ↦ χ w * η w) z) =
          fun z ↦ wirtingerZBar k χ z * η z + χ z * wirtingerZBar k η z := by
        ext z
        exact wirtingerZBar_mul (hχ.differentiable (by simp)).differentiableAt
          (hη.differentiable (by simp)).differentiableAt k
      rw [hrule] at hzero
      have hint1 : Integrable (fun z : ℂᵈ ↦ wirtingerZBar k χ z * η z) volume :=
        ((continuous_wirtingerZBar (hχ.of_le (by norm_num)) k).mul
          hη.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hη_cs.isCompact fun z hz ↦ by
            by_contra hnot; exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot]))
      have hint2 : Integrable (fun z : ℂᵈ ↦ χ z * wirtingerZBar k η z) volume :=
        (hχ.continuous.mul
          (continuous_wirtingerZBar (hη.of_le (by norm_num)) k)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact
            (hasCompactSupport_wirtingerZBar hη_cs k).isCompact fun z hz ↦ by
              by_contra hnot; exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot]))
      rw [MeasureTheory.integral_add hint1 hint2] at hzero
      exact (eq_neg_of_add_eq_zero_right hzero).symm
    rw [hLHS_eq, hRHS_eq] at htest
    have heq_int : (∫ z : ℂᵈ, v z * wirtingerZBar k η z) =
        ∫ z : ℂᵈ, χ z * wirtingerZBar k η z := by
      have := congrArg (starRingEnd ℂ) htest
      simpa using this
    have hint_χ : Integrable (fun z : ℂᵈ ↦ χ z * wirtingerZBar k η z) volume :=
      (hχ.continuous.mul
        (continuous_wirtingerZBar (hη.of_le (by norm_num)) k)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact
          (hasCompactSupport_wirtingerZBar hη_cs k).isCompact fun z hz ↦ by
            by_contra hnot; exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot]))
    have hint_v : Integrable (fun z : ℂᵈ ↦ v z * wirtingerZBar k η z) volume := by
      obtain ⟨R, hR⟩ :=
        (hasCompactSupport_wirtingerZBar hη_cs k).isCompact.isBounded.subset_closedBall
        (0 : ℂᵈ)
      have hv_loc : IntegrableOn (fun z : ℂᵈ ↦ ‖v z‖ ^ 2) (closedBall (0 : ℂᵈ) (max R 0)) volume :=
        integrableOn_sq_of_memLp_weightMeasure hφ_cont (Lp.memLp v) (max R 0)
      have hv_mem : MemLp (Set.indicator (closedBall (0 : ℂᵈ) (max R 0)) v) 2 volume := by
        refine (memLp_two_iff_integrable_sq_norm
          (((aestronglyMeasurable_weightMeasure_iff hφ_cont).mp
            (Lp.aestronglyMeasurable v)).indicator isClosed_closedBall.measurableSet)).mpr ?_
        have h1 : (fun z : ℂᵈ ↦ ‖Set.indicator (closedBall (0 : ℂᵈ) (max R 0)) v z‖ ^ 2) =
            Set.indicator (closedBall (0 : ℂᵈ) (max R 0)) (fun z ↦ ‖v z‖ ^ 2) := by
          ext z; by_cases hz : z ∈ closedBall (0 : ℂᵈ) (max R 0) <;> simp [hz]
        rw [h1]
        exact (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr hv_loc
      have hη_mem : MemLp (wirtingerZBar k η) 2 volume :=
        (continuous_wirtingerZBar (hη.of_le (by norm_num)) k).memLp_of_hasCompactSupport
          (hasCompactSupport_wirtingerZBar hη_cs k)
      refine (hv_mem.integrable_mul hη_mem).congr (Eventually.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ closedBall (0 : ℂᵈ) (max R 0)
      · simp [hz]
      · have hnot : z ∉ tsupport (wirtingerZBar k η) := fun hmem ↦ by
          have h1 := hR hmem
          rw [mem_closedBall_zero_iff] at h1 hz
          exact hz (h1.trans (le_max_left R 0))
        simp [hz, image_eq_zero_of_notMem_tsupport hnot]
    have hsub : (fun z : ℂᵈ ↦ (χ z - v z) * wirtingerZBar k η z) =
        fun z ↦ χ z * wirtingerZBar k η z - v z * wirtingerZBar k η z := by ext z; ring
    rw [hsub, MeasureTheory.integral_sub hint_χ hint_v, heq_int, sub_self]
  -- Apply Weyl's lemma to `χ - v`
  have hχv_meas : AEStronglyMeasurable (fun z : ℂᵈ ↦ χ z - v z) volume :=
    hχ.continuous.aestronglyMeasurable.sub
      ((aestronglyMeasurable_weightMeasure_iff hφ_cont).mp (Lp.aestronglyMeasurable v))
  have hχv_loc2 : ∀ R : ℝ, 0 < R →
      IntegrableOn (fun z : ℂᵈ ↦ ‖χ z - v z‖ ^ 2) (closedBall (0 : ℂᵈ) R) volume := by
    intro R _
    have hχ_sq : IntegrableOn (fun z : ℂᵈ ↦ ‖χ z‖ ^ 2) (closedBall (0 : ℂᵈ) R) volume :=
      (hχ.continuous.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
    have hv_sq : IntegrableOn (fun z : ℂᵈ ↦ ‖v z‖ ^ 2) (closedBall (0 : ℂᵈ) R) volume :=
      integrableOn_sq_of_memLp_weightMeasure hφ_cont (Lp.memLp v) R
    refine ((hχ_sq.const_mul 2).add (hv_sq.const_mul 2)).mono' (hχv_meas.norm.pow 2).restrict
      (Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (χ z) (v z)) 2
    nlinarith [sq_nonneg (‖χ z‖ - ‖v z‖)]
  have hχv_l2 : ∀ R : ℝ, 0 < R →
      MemLp (Set.indicator (closedBall (0 : ℂᵈ) R) (fun z : ℂᵈ ↦ χ z - v z)) 2 volume := by
    intro R hR
    refine (memLp_two_iff_integrable_sq_norm
      (hχv_meas.indicator isClosed_closedBall.measurableSet)).mpr ?_
    have heq : (fun z : ℂᵈ ↦ ‖Set.indicator (closedBall (0 : ℂᵈ) R) (fun w ↦ χ w - v w) z‖ ^ 2) =
        Set.indicator (closedBall (0 : ℂᵈ) R) (fun z ↦ ‖χ z - v z‖ ^ 2) := by
      ext z; by_cases hz : z ∈ closedBall (0 : ℂᵈ) R <;> simp [hz]
    rw [heq]
    exact (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr (hχv_loc2 R hR)
  have hχv_loc : LocallyIntegrable (fun z : ℂᵈ ↦ χ z - v z) volume := by
    intro z
    have hR_pos : 0 < ‖z‖ + 2 := by positivity
    refine ⟨closedBall (0 : ℂᵈ) (‖z‖ + 2), ?_, ?_⟩
    · exact Filter.mem_of_superset (closedBall_mem_nhds z one_pos) fun w hw ↦ by
        rw [mem_closedBall_zero_iff]
        have h1 := mem_closedBall_iff_norm.mp hw
        have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
          have := norm_add_le (w - z) z
          simpa using this
        linarith
    · have hdom : IntegrableOn (fun w : ℂᵈ ↦ (1 : ℝ) + ‖χ w - v w‖ ^ 2)
          (closedBall (0 : ℂᵈ) (‖z‖ + 2)) volume :=
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_closedBall_lt_top.ne)).add
          (hχv_loc2 (‖z‖ + 2) hR_pos)
      refine hdom.mono' hχv_meas.restrict (Eventually.of_forall fun w ↦ ?_)
      nlinarith [norm_nonneg (χ w - v w)]
  obtain ⟨F, hF_holo, hF_ae⟩ := weyl_lemma_dbar hχv_loc hχv_l2 hweak_holo
  have hv_sq_int : Integrable (fun z : ℂᵈ ↦ ‖v z‖ ^ 2 * Real.exp (-φ z)) volume :=
    ((memLp_two_weightMeasure_iff hφ_cont).mp (Lp.memLp v)).2
  have hcongr_sq : (fun z : ℂᵈ ↦ ‖F z - χ z‖ ^ 2 * Real.exp (-φ z)) =ᵐ[volume]
      fun z ↦ ‖v z‖ ^ 2 * Real.exp (-φ z) := by
    filter_upwards [hF_ae] with z hz
    rw [hz, sub_sub_cancel_left, norm_neg]
  refine ⟨F, hF_holo, hv_sq_int.congr hcongr_sq.symm, ?_⟩
  rw [MeasureTheory.integral_congr_ae hcongr_sq, ← norm_sq_H0_eq hφ_cont v]
  exact hv_norm_sq

end MathlibExt.Analysis.Complex.HormanderDbar
