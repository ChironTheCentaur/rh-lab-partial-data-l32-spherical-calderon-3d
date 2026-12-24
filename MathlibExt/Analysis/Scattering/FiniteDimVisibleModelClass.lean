/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import MathlibExt.Analysis.Scattering.RealApertureVisibleModelClass

/-!
# Every finite-dimensional model class is visible through any band with interior

`RestrictedVisibilityBornInversion3D` runs the Born branch of diffraction tomography on a model
class `V` of contrasts under `VisibleOn Y hY V c`, and `RealApertureVisibleModelClass` exhibits a
one-dimensional such class for a bounded (Ewald) aperture. This file removes the restriction to
that witness: **every** finite-dimensional class of contrasts supported in a bounded set is
visible, with some margin `c > 0`, as soon as the observed band contains a ball.

* `fourier_eq_zero_of_eqOn_ball`: the Fourier transform of an integrable function vanishing
  outside a ball is determined by its values on any ball of frequencies (analytic continuation
  along complex lines).
* `eq_zero_of_spectralProj_eq_zero`: `P_Ω` is injective on `L²` functions supported in a bounded
  set, when `Ω` contains a ball.
* `exists_visibleOn_of_finiteDimensional`: a finite-dimensional `V ≤ SupportedL2 X hX` satisfies
  `VisibleOn Y hY V c` for some `c > 0`.
* `exists_closedForm_of_finiteDimensional`: on such a class the inverse Born series,
  preconditioned by `visibleLeftInverse`, recovers every small contrast exactly.
* `finiteDimensional_visible_of_ewald`: for a bounded Ewald aperture the old hypothesis
  `‖P_X P_{jointMask Y}‖ ≤ α < 1` fails for every `α < 1`, while every finite-dimensional model
  class is visible.

The margin `c` is not quantified: it comes from compactness of the unit sphere of `V` and
degrades with the dimension and the conditioning of the class.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.FiniteDimVisibleModelClass

open MeasureTheory FourierTransform Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.RealApertureFUPObstruction
open MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D
open MathlibExt.Analysis.Scattering.RealApertureVisibleModelClass

/-! ### Section 1: The Fourier transform of a compactly supported function along a complex line -/

section Line

/-- The exponential kernel along the complex line `z ↦ a + z b`. -/
def lineKernel (a b : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I) * ((a : ℂ) + z * (b : ℂ)))

theorem norm_lineKernel (a b : ℝ) (z : ℂ) :
    ‖lineKernel a b z‖ = Real.exp (2 * Real.pi * (z.im * b)) := by
  unfold lineKernel
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem norm_lineKernel_le (a : ℝ) {b M : ℝ} (hb : |b| ≤ M) (z : ℂ) :
    ‖lineKernel a b z‖ ≤ Real.exp (2 * Real.pi * (‖z‖ * M)) := by
  rw [norm_lineKernel]
  apply Real.exp_le_exp.mpr
  have h1 : z.im * b ≤ |z.im| * |b| := by
    rw [← abs_mul]
    exact le_abs_self _
  have h2 : |z.im| * |b| ≤ ‖z‖ * M :=
    mul_le_mul (Complex.abs_im_le_norm z) hb (abs_nonneg b) (norm_nonneg z)
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  exact mul_le_mul_of_nonneg_left (h1.trans h2) hpi

theorem hasDerivAt_lineKernel (a b : ℝ) (z : ℂ) :
    HasDerivAt (lineKernel a b)
      (-(2 * Real.pi * Complex.I) * (b : ℂ) * lineKernel a b z) z := by
  unfold lineKernel
  have h1 : HasDerivAt (fun w : ℂ => -(2 * Real.pi * Complex.I) * ((a : ℂ) + w * (b : ℂ)))
      (-(2 * Real.pi * Complex.I) * (b : ℂ)) z := by
    have h0 : HasDerivAt (fun w : ℂ => (a : ℂ) + w * (b : ℂ)) (b : ℂ) z := by
      simpa using ((hasDerivAt_id z).mul_const (b : ℂ)).const_add (a : ℂ)
    exact h0.const_mul _
  have h2 := h1.cexp
  convert h2 using 1
  ring

theorem lineKernel_ofReal {d : ℕ} (x ξ₀ v : Rd d) (t : ℝ) :
    lineKernel ⟪x, ξ₀⟫ ⟪x, v⟫ (t : ℂ) = ((𝐞 (-⟪x, ξ₀ + t • v⟫) : Circle) : ℂ) := by
  unfold lineKernel
  rw [Real.fourierChar_apply, inner_add_right, inner_smul_right]
  congr 1
  push_cast
  ring

end Line

/-! ### Section 2: Analytic continuation of the Fourier transform -/

section Continuation

variable {d : ℕ}

/-- The Fourier transform along the complex line through `ξ₀` in the direction `v`. -/
def fourierLine (f : Rd d → ℂ) (ξ₀ v : Rd d) (z : ℂ) : ℂ :=
  ∫ x, lineKernel ⟪x, ξ₀⟫ ⟪x, v⟫ z * f x

theorem fourierLine_ofReal (f : Rd d → ℂ) (ξ₀ v : Rd d) (t : ℝ) :
    fourierLine f ξ₀ v (t : ℂ) = 𝓕 f (ξ₀ + t • v) := by
  unfold fourierLine
  rw [Real.fourier_eq]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change lineKernel ⟪x, ξ₀⟫ ⟪x, v⟫ (t : ℂ) * f x = (𝐞 (-⟪x, ξ₀ + t • v⟫) : Circle) • f x
  rw [lineKernel_ofReal, Circle.smul_def, smul_eq_mul]

theorem continuous_lineKernel_inner (ξ₀ v : Rd d) (z : ℂ) :
    Continuous fun x : Rd d => lineKernel ⟪x, ξ₀⟫ ⟪x, v⟫ z := by
  unfold lineKernel
  fun_prop

/-- Pointwise bound of the integrand of `fourierLine` for a function vanishing outside
`closedBall 0 R`. -/
theorem norm_lineKernel_mul_le {f : Rd d → ℂ} {R : ℝ}
    (hsupp : ∀ x, x ∉ closedBall (0 : Rd d) R → f x = 0) (ξ₀ v : Rd d) (z : ℂ) (x : Rd d) :
    ‖lineKernel ⟪x, ξ₀⟫ ⟪x, v⟫ z * f x‖ ≤
      Real.exp (2 * Real.pi * (‖z‖ * (R * ‖v‖))) * ‖f x‖ := by
  by_cases hx : x ∈ closedBall (0 : Rd d) R
  · rw [norm_mul]
    refine mul_le_mul_of_nonneg_right (norm_lineKernel_le _ ?_ z) (norm_nonneg _)
    have hxR : ‖x‖ ≤ R := by simpa using hx
    exact (abs_real_inner_le_norm x v).trans (mul_le_mul_of_nonneg_right hxR (norm_nonneg v))
  · rw [hsupp x hx, mul_zero, norm_zero, mul_zero]

theorem differentiable_fourierLine {f : Rd d → ℂ} (hf : Integrable f volume) {R : ℝ}
    (hR : 0 ≤ R) (hsupp : ∀ x, x ∉ closedBall (0 : Rd d) R → f x = 0) (ξ₀ v : Rd d) :
    Differentiable ℂ (fourierLine f ξ₀ v) := by
  intro z₀
  set F : ℂ → Rd d → ℂ := fun z x => lineKernel ⟪x, ξ₀⟫ ⟪x, v⟫ z * f x with hFdef
  set F' : ℂ → Rd d → ℂ := fun z x =>
    -(2 * Real.pi * Complex.I) * ((⟪x, v⟫ : ℝ) : ℂ) * lineKernel ⟪x, ξ₀⟫ ⟪x, v⟫ z * f x
    with hF'def
  set B : ℝ := Real.exp (2 * Real.pi * ((‖z₀‖ + 1) * (R * ‖v‖))) with hBdef
  have hFmeas : ∀ z, AEStronglyMeasurable (F z) volume := fun z =>
    (continuous_lineKernel_inner ξ₀ v z).aestronglyMeasurable.mul hf.1
  have hFint : Integrable (F z₀) volume :=
    (hf.norm.const_mul (Real.exp (2 * Real.pi * (‖z₀‖ * (R * ‖v‖))))).mono' (hFmeas z₀)
      (Eventually.of_forall fun x => norm_lineKernel_mul_le hsupp ξ₀ v z₀ x)
  have hF'meas : AEStronglyMeasurable (F' z₀) volume := by
    have hc : Continuous fun x : Rd d =>
        -(2 * Real.pi * Complex.I) * ((⟪x, v⟫ : ℝ) : ℂ) * lineKernel ⟪x, ξ₀⟫ ⟪x, v⟫ z₀ :=
      (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop))).mul
        (continuous_lineKernel_inner ξ₀ v z₀)
    exact hc.aestronglyMeasurable.mul hf.1
  have hbound : ∀ᵐ x ∂volume, ∀ z ∈ ball z₀ 1,
      ‖F' z x‖ ≤ 2 * Real.pi * (R * ‖v‖) * B * ‖f x‖ := by
    refine Eventually.of_forall fun x z hz => ?_
    have hzn : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have h1 : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
      calc ‖z‖ = ‖z₀ + (z - z₀)‖ := by rw [add_sub_cancel]
        _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le _ _
        _ ≤ ‖z₀‖ + 1 := by linarith
    by_cases hx : x ∈ closedBall (0 : Rd d) R
    · have hxR : ‖x‖ ≤ R := by simpa using hx
      have hb : |⟪x, v⟫| ≤ R * ‖v‖ :=
        (abs_real_inner_le_norm x v).trans (mul_le_mul_of_nonneg_right hxR (norm_nonneg v))
      have hk : ‖lineKernel ⟪x, ξ₀⟫ ⟪x, v⟫ z‖ ≤ B := by
        refine (norm_lineKernel_le _ hb z).trans (Real.exp_le_exp.mpr ?_)
        have hRv : 0 ≤ R * ‖v‖ := mul_nonneg hR (norm_nonneg v)
        have hpi : 0 ≤ 2 * Real.pi := by positivity
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hzn hRv) hpi
      have hpre : ‖-(2 * Real.pi * Complex.I) * ((⟪x, v⟫ : ℝ) : ℂ)‖ ≤
          2 * Real.pi * (R * ‖v‖) := by
        rw [norm_mul, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs]
        have h2pi : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
          rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        rw [h2pi]
        exact mul_le_mul_of_nonneg_left hb (by positivity)
      change ‖-(2 * Real.pi * Complex.I) * ((⟪x, v⟫ : ℝ) : ℂ) *
        lineKernel ⟪x, ξ₀⟫ ⟪x, v⟫ z * f x‖ ≤ _
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hpre hk (norm_nonneg _) (by positivity)) (norm_nonneg _)
    · change ‖-(2 * Real.pi * Complex.I) * ((⟪x, v⟫ : ℝ) : ℂ) *
        lineKernel ⟪x, ξ₀⟫ ⟪x, v⟫ z * f x‖ ≤ _
      rw [hsupp x hx, mul_zero, norm_zero, mul_zero]
  have hbint : Integrable (fun x => 2 * Real.pi * (R * ‖v‖) * B * ‖f x‖) volume :=
    hf.norm.const_mul _
  have hdiff : ∀ᵐ x ∂volume, ∀ z ∈ ball z₀ 1, HasDerivAt (F · x) (F' z x) z := by
    refine Eventually.of_forall fun x z _ => ?_
    exact (hasDerivAt_lineKernel ⟪x, ξ₀⟫ ⟪x, v⟫ z).mul_const (f x)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := F) (F' := F')
    (x₀ := z₀) (ball_mem_nhds z₀ one_pos) (Eventually.of_forall hFmeas) hFint hF'meas hbound
    hbint hdiff
  exact key.2.differentiableAt

/-- **Analytic continuation of the Fourier transform.** If `f` is integrable, vanishes outside
`closedBall 0 R`, and `𝓕 f` vanishes on a ball of frequencies, then `𝓕 f` vanishes everywhere. -/
theorem fourier_eq_zero_of_eqOn_ball {f : Rd d → ℂ} (hf : Integrable f volume) {R : ℝ}
    (hR : 0 ≤ R) (hsupp : ∀ x, x ∉ closedBall (0 : Rd d) R → f x = 0) {ξ₀ : Rd d} {ε : ℝ}
    (hε : 0 < ε) (hzero : ∀ ξ ∈ ball ξ₀ ε, 𝓕 f ξ = 0) (ξ : Rd d) : 𝓕 f ξ = 0 := by
  set v : Rd d := ξ - ξ₀ with hv
  have hdiff := differentiable_fourierLine hf hR hsupp ξ₀ v
  have han : AnalyticOnNhd ℂ (fourierLine f ξ₀ v) univ := fun z _ => hdiff.analyticAt z
  set δ : ℝ := ε / (‖v‖ + 1) with hδdef
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hsmall : ∀ t : ℝ, 0 ≤ t → t ≤ δ → fourierLine f ξ₀ v (t : ℂ) = 0 := by
    intro t ht0 htδ
    rw [fourierLine_ofReal]
    apply hzero
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht0]
    have h1 : t * ‖v‖ ≤ δ * ‖v‖ := mul_le_mul_of_nonneg_right htδ (norm_nonneg v)
    have h2 : δ * ‖v‖ < ε := by
      rw [hδdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg v]
    linarith
  set u : ℕ → ℂ := fun n => ((δ * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) with hudef
  have hu_tendsto : Tendsto u atTop (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h1 : Tendsto (fun n : ℕ => δ * (1 / ((n : ℝ) + 1))) atTop (𝓝 (δ * 0)) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
      rw [mul_zero] at h1
      have h2 := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h1
      rw [Complex.ofReal_zero] at h2
      exact h2
    · refine Eventually.of_forall fun n => ?_
      have hpos : 0 < δ * (1 / ((n : ℝ) + 1)) := by positivity
      simp only [hudef, mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero]
      exact hpos.ne'
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), fourierLine f ξ₀ v z = 0 := by
    refine hu_tendsto.frequently (Eventually.frequently (Eventually.of_forall fun n => ?_))
    refine hsmall _ (by positivity) ?_
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    nlinarith
  have hall := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (mem_univ (0 : ℂ)) hfreq
  have h1 : fourierLine f ξ₀ v ((1 : ℝ) : ℂ) = 0 := hall (mem_univ _)
  rw [fourierLine_ofReal, one_smul, hv, add_sub_cancel] at h1
  exact h1

end Continuation

/-! ### Section 3: `P_Ω` is injective on compactly supported `L²` functions -/

section Injective

variable {d : ℕ}

/-- **A band with interior sees every compactly supported `L²` function.** If `η` is supported
in a bounded set `X`, the band `Ω` contains a ball, and `P_Ω η = 0`, then `η = 0`. -/
theorem eq_zero_of_spectralProj_eq_zero {X Ω : Set (Rd d)} (hX : MeasurableSet X)
    (hΩ : MeasurableSet Ω) {R : ℝ} (hR : 0 ≤ R) (hXsub : X ⊆ closedBall (0 : Rd d) R)
    {ξ₀ : Rd d} {ε : ℝ} (hε : 0 < ε) (hball : ball ξ₀ ε ⊆ Ω) {η : L2R d}
    (hη : η ∈ SupportedL2 X hX) (hzero : spectralProj Ω hΩ η = 0) : η = 0 := by
  have hXfin : volume X ≠ ⊤ := ((measure_mono hXsub).trans_lt measure_closedBall_lt_top).ne
  set f : Rd d → ℂ := X.indicator (η : Rd d → ℂ) with hfdef
  have hf2 : MemLp f 2 volume := (Lp.memLp η).indicator hX.nullMeasurableSet
  have hf1 : Integrable f volume := by
    have : IsFiniteMeasure (volume.restrict X) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hXfin⟩
    rw [hfdef, integrable_indicator_iff hX]
    exact ((Lp.memLp η).restrict X).integrable (by norm_num)
  have hsupp : ∀ x, x ∉ closedBall (0 : Rd d) R → f x = 0 := fun x hx =>
    Set.indicator_of_notMem (fun hxX => hx (hXsub hxX)) _
  have hproj : spatialProj X hX η = η := (mem_supportedL2_iff X hX η).mp hη
  have htoLp : hf2.toLp f = η := by
    apply Lp.ext
    have h2 := spatialProj_coeFn X hX η
    rw [hproj] at h2
    exact hf2.coeFn_toLp.trans h2.symm
  set φ : Rd d → ℂ := 𝓕 f with hφdef
  have hcont : Continuous φ :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) hf1
  have hF : φ =ᵐ[volume] ((𝓕 η : L2R d) : Rd d → ℂ) := by
    have h := fourier_ae_eq_L2_Rd hf1 hf2
    rwa [htoLp] at h
  have hprojF : spatialProj Ω hΩ (𝓕 η) = 0 := by
    rw [← fourier_spectralProj, hzero]
    exact map_zero (fourierCLM d)
  have hae : Ω.indicator ((𝓕 η : L2R d) : Rd d → ℂ) =ᵐ[volume] 0 := by
    have h1 := spatialProj_coeFn Ω hΩ (𝓕 η)
    rw [hprojF] at h1
    exact h1.symm.trans (Lp.coeFn_zero _ _ _)
  have hφball : ∀ ξ ∈ ball ξ₀ ε, φ ξ = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨ξ₁, hξ₁, hφ₁⟩ := hne
    set U : Set (Rd d) := ball ξ₀ ε ∩ {ξ | φ ξ ≠ 0}
    have hUopen : IsOpen U := isOpen_ball.inter (isOpen_ne_fun hcont continuous_const)
    have hUpos : 0 < volume U := hUopen.measure_pos volume ⟨ξ₁, hξ₁, hφ₁⟩
    have hUnull : volume U = 0 := by
      have hboth : ∀ᵐ ξ ∂volume, ξ ∉ U := by
        filter_upwards [hF, hae] with ξ h1 h2 hξU
        have h3 : ((𝓕 η : L2R d) : Rd d → ℂ) ξ = 0 := by
          have := h2
          rwa [Set.indicator_of_mem (hball hξU.1)] at this
        exact hξU.2 (h1.trans h3)
      exact measure_eq_zero_iff_ae_notMem.mpr hboth
    exact hUpos.ne' hUnull
  have hφzero : ∀ ξ, φ ξ = 0 := fourier_eq_zero_of_eqOn_ball hf1 hR hsupp hε hφball
  have hFη : (𝓕 η : L2R d) = 0 := by
    apply Lp.ext
    filter_upwards [hF, Lp.coeFn_zero ℂ 2 (volume : Measure (Rd d))] with ξ h1 h2
    rw [← h1, hφzero ξ, h2]
    rfl
  have hinv : 𝓕⁻ (𝓕 η : L2R d) = η := fourierInv_fourier_eq η
  rw [← hinv, hFη]
  exact map_zero (fourierInvCLM d)

end Injective

/-! ### Section 4: Finite-dimensional model classes are visible -/

section FiniteDim

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- **Every finite-dimensional model class is visible.** If the contrasts of a
finite-dimensional class `V` are supported in a bounded set `X` and some view observes a ball of
frequencies, then `VisibleOn Y hY V c` holds for some margin `c > 0`. -/
theorem exists_visibleOn_of_finiteDimensional {X : Set (Rd d)} (hX : MeasurableSet X)
    (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 ≤ R)
    (hXsub : X ⊆ closedBall (0 : Rd d) R) {j₀ : ι} {ξ₀ : Rd d} {ε : ℝ} (hε : 0 < ε)
    (hband : ball ξ₀ ε ⊆ (Y j₀)ᶜ) (V : Submodule ℂ (L2R d)) [FiniteDimensional ℂ V]
    (hV : V ≤ SupportedL2 X hX) : ∃ c : ℝ, 0 < c ∧ VisibleOn Y hY V c := by
  have hobs : ball ξ₀ ε ⊆ (jointMask Y)ᶜ := fun ξ hξ hmem =>
    hband hξ (Set.mem_iInter.mp hmem j₀)
  have hker : LinearMap.ker (observedOp Y hY V : V →ₗ[ℂ] L2R d) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro η hη0
    have h0 : (η : L2R d) = 0 :=
      eq_zero_of_spectralProj_eq_zero hX (measurableSet_jointMask Y hY).compl hR hXsub hε hobs
        (hV η.2) hη0
    exact Subtype.ext h0
  obtain ⟨K, hK, hanti⟩ := LinearMap.exists_antilipschitzWith
    (observedOp Y hY V : V →ₗ[ℂ] L2R d) hker
  refine ⟨(K : ℝ)⁻¹, inv_pos.mpr (by exact_mod_cast hK), fun η => ?_⟩
  have h1 : ‖η‖ ≤ K * ‖observedOp Y hY V η‖ := by
    have h := hanti.le_mul_dist η 0
    simpa [dist_eq_norm] using h
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  rw [← observedOp_apply, inv_mul_le_iff₀ hKpos]
  exact h1

end FiniteDim

/-! ### Section 5: Three dimensions: recovery on every finite-dimensional class -/

section ThreeD

variable {ι : Type*} [Fintype ι]

/-- **Closed-form recovery on every finite-dimensional model class.** For a finite-dimensional
class `V` of contrasts supported in `X ⊆ closedBall 0 R`, and views one of which observes a ball
of frequencies, there is a margin `c > 0` such that the inverse Born series preconditioned by
`visibleLeftInverse` recovers every `η ∈ V` below the explicit threshold from the nonlinear
multi-view data. -/
theorem exists_closedForm_of_finiteDimensional (k : ι → ℝ) (θ : ι → R3) {X : Set R3}
    (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {j₀ : ι} {ξ₀ : R3} {ε : ℝ} (hε : 0 < ε)
    (hband : ball ξ₀ ε ⊆ (Y j₀)ᶜ) (V : Submodule ℂ (L2R 3)) [FiniteDimensional ℂ V]
    (hV : V ≤ SupportedL2 X hX) :
    ∃ (c : ℝ) (hc : 0 < c) (hvis : VisibleOn Y hY V c), ∀ η : V,
      maxWavenumber k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ <
        sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * c⁻¹) / 2 →
      HasSum
        ((visibleHelmholtz3DSystem k θ hX Y hY hR hXsub hV).invBornTerm
          (visibleLeftInverse Y hY V hc hvis)
          ((multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub).forwardMap (modelInclusion hV η)))
        η := by
  obtain ⟨c, hc, hvis⟩ :=
    exists_visibleOn_of_finiteDimensional hX Y hY hR.le hXsub hε hband V hV
  exact ⟨c, hc, hvis, fun η hη =>
    multiAngle_helmholtz3D_closedForm_of_visibleOn k θ hX Y hY hR hXsub hV hc hvis hη⟩

/-- **Old hypothesis fails, every finite-dimensional class is visible.** For views whose
observed bands lie in their Ewald balls `closedBall 0 (|k j| / π)`, one of which contains a ball
of frequencies, and a support `X` of positive volume inside a ball: no `α < 1` bounds
`‖P_X P_{jointMask Y}‖`, and yet every finite-dimensional `V ≤ SupportedL2 X hX` is visible with
some margin `c > 0`. -/
theorem finiteDimensional_visible_of_ewald (k : ι → ℝ) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 ≤ R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (hXpos : 0 < volume X)
    (hEwald : ∀ j, (Y j)ᶜ ⊆ closedBall (0 : R3) (|k j| / Real.pi)) {j₀ : ι} {ξ₀ : R3} {ε : ℝ}
    (hε : 0 < ε) (hband : ball ξ₀ ε ⊆ (Y j₀)ᶜ) :
    (∀ α : ℝ, α < 1 →
      ¬ ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α) ∧
    ∀ (V : Submodule ℂ (L2R 3)) [FiniteDimensional ℂ V], V ≤ SupportedL2 X hX →
      ∃ c : ℝ, 0 < c ∧ VisibleOn Y hY V c :=
  ⟨fun _ hα1 hnorm =>
      born_branch_fup_hypothesis_false_of_ewald k hX Y hY hXsub hXpos hEwald hnorm hα1,
    fun V _ hV => exists_visibleOn_of_finiteDimensional hX Y hY hR hXsub hε hband V hV⟩

end ThreeD

end MathlibExt.Analysis.Scattering.FiniteDimVisibleModelClass
