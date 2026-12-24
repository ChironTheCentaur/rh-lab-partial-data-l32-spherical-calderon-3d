/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BukhgeimCentreAverageL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# The Bukhgeim centre average tends to the identity in `L²` (DT link 5, rung L2b-2b)

For `f ∈ L¹ ∩ L²(ℝ²)`, `‖a E_a f - f‖_{L²} → 0` as `a → ∞`, where
`E_a f (z) = ∫ f(z₀) e^{2π i a (x - x₀)(y - y₀)} dz₀`. Together with the isometry
`BukhgeimCentreAverageL2.integral_norm_sq_centreAvg`, this is Blåsten–Imanuvilov–Yamamoto's
Lemma 3.3 in the case `s = 0`, the form their uniqueness proof uses for the leading term and
for the cross terms.

* `tendsto_eLpNorm_centreAvg_tensor_sub`: the convergence for a product test function
  `φ₁ ⊗ φ₂`, from R1's pointwise stationary phase, the isometry, and
  `‖u - t‖² = ‖u‖² + ‖t‖² - 2 Re ⟨t, u⟩`.
* `ae_eq_zero_of_memLp_two_of_tensor`, `dense_span_tensor`: product test functions span a dense
  subspace of `L²(ℝ²)` (R1's `L¹` separation lemma, localized with bump cut-offs, and the
  orthogonal complement in the Hilbert space `L²`).
* `tendsto_eLpNorm_centreAvg_sub`: the general case, by an `ε/3` argument using linearity and
  the isometry.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence

open MeasureTheory Real Filter Topology Complex
open scoped FourierTransform ENNReal ContDiff
open MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D
open MathlibExt.Analysis.Scattering.BukhgeimCentreAverage2D
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
open MathlibExt.Analysis.Scattering.BukhgeimCentreAverageL2

/-! ### Basic properties of the centre average -/

theorem integrable_mul_chirp_centred {f : ℝ × ℝ → ℂ} (hf : Integrable f) (a : ℝ) (z : ℝ × ℝ) :
    Integrable (fun z₀ : ℝ × ℝ => f z₀ * chirp a (z.1 - z₀.1) (z.2 - z₀.2)) := by
  have hc : Continuous fun z₀ : ℝ × ℝ => chirp a (z.1 - z₀.1) (z.2 - z₀.2) := by
    unfold chirp; fun_prop
  exact (hf.bdd_mul (c := 1) hc.aestronglyMeasurable
    (Eventually.of_forall fun _ => (norm_chirp _ _ _).le)).congr
    (Eventually.of_forall fun _ => mul_comm _ _)

theorem continuous_centreAvg {f : ℝ × ℝ → ℂ} (hf : Integrable f) (a : ℝ) :
    Continuous (centreAvg a f) := by
  change Continuous fun z : ℝ × ℝ => ∫ z₀, f z₀ * chirp a (z.1 - z₀.1) (z.2 - z₀.2)
  refine continuous_of_dominated (bound := fun z₀ => ‖f z₀‖) ?_ ?_ hf.norm ?_
  · intro z; exact (integrable_mul_chirp_centred hf a z).aestronglyMeasurable
  · intro z
    exact Eventually.of_forall fun z₀ => by rw [norm_mul, norm_chirp, mul_one]
  · exact Eventually.of_forall fun z₀ => by unfold chirp; fun_prop

theorem centreAvg_sub {f g : ℝ × ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (a : ℝ)
    (z : ℝ × ℝ) : centreAvg a (fun z₀ => f z₀ - g z₀) z = centreAvg a f z - centreAvg a g z := by
  rw [centreAvg, centreAvg, centreAvg, ← integral_sub (integrable_mul_chirp_centred hf a z)
    (integrable_mul_chirp_centred hg a z)]
  congr 1; ext z₀; ring

theorem centreAvg_sum {n : ℕ} {F : Fin n → ℝ × ℝ → ℂ} (hF : ∀ i, Integrable (F i)) (c : Fin n → ℂ)
    (a : ℝ) (z : ℝ × ℝ) :
    centreAvg a (fun z₀ => ∑ i, c i * F i z₀) z = ∑ i, c i * centreAvg a (F i) z := by
  simp only [centreAvg]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ =>
    (integrable_mul_chirp_centred (hF i) a z).const_mul (c i)]
  congr 1; ext z₀
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Pointwise form of the isometry. -/
theorem norm_sq_centreAvg_eq {a : ℝ} (ha : 0 < a) (f : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :
    ‖(a : ℂ) * centreAvg a f z‖ ^ 2 = a ^ 2 * ‖𝓕 (chirpedOnC a f) (a • swapToC z)‖ ^ 2 := by
  rw [centreAvg_eq_fourier, norm_mul, norm_mul, norm_chirp, one_mul, Complex.norm_real,
    Real.norm_of_nonneg ha.le, mul_pow, Complex.real_smul]

theorem memLp_two_centreAvg {a : ℝ} (ha : 0 < a) {f : ℝ × ℝ → ℂ} (hf1 : Integrable f)
    (hf2 : MemLp f 2) : MemLp (fun z => (a : ℂ) * centreAvg a f z) 2 := by
  have hmeas : AEStronglyMeasurable (fun z => (a : ℂ) * centreAvg a f z) :=
    (continuous_const.mul (continuous_centreAvg hf1 a)).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).2 ?_
  have hF := memLp_two_fourier (integrable_chirpedOnC (a := a) hf1)
    (memLp_two_chirpedOnC (a := a) hf2)
  have hG : Integrable (fun w : ℂ => ‖𝓕 (chirpedOnC a f) w‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF
  have hGs : Integrable (fun w : ℂ => ‖𝓕 (chirpedOnC a f) (a • w)‖ ^ 2) :=
    hG.comp_smul ha.ne'
  have hGt : Integrable (fun z : ℝ × ℝ => ‖𝓕 (chirpedOnC a f) (a • swapToC z)‖ ^ 2) :=
    (measurePreserving_swapToC.integrable_comp_emb swapToC.measurableEmbedding).2 hGs
  refine (hGt.const_mul (a ^ 2)).congr (Eventually.of_forall fun z => ?_)
  exact (norm_sq_centreAvg_eq ha f z).symm

/-- `eLpNorm _ 2` as the square root of `∫ ‖·‖²`. -/
theorem eLpNorm_two_eq_sqrt {g : ℝ × ℝ → ℂ} (hg : MemLp g 2) :
    eLpNorm g 2 volume = ENNReal.ofReal (√(∫ z, ‖g z‖ ^ 2)) := by
  rw [hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, Real.sqrt_eq_rpow]
  congr 2
  · congr 1; ext z
    rw [ENNReal.toReal_ofNat, Real.rpow_two]
  · rw [ENNReal.toReal_ofNat]; norm_num

/-- **The isometry in `eLpNorm` form.** -/
theorem eLpNorm_two_centreAvg {a : ℝ} (ha : 0 < a) {f : ℝ × ℝ → ℂ} (hf1 : Integrable f)
    (hf2 : MemLp f 2) :
    eLpNorm (fun z => (a : ℂ) * centreAvg a f z) 2 volume = eLpNorm f 2 volume := by
  rw [eLpNorm_two_eq_sqrt (memLp_two_centreAvg ha hf1 hf2), eLpNorm_two_eq_sqrt hf2,
    integral_norm_sq_centreAvg ha hf1 hf2]

/-! ### Product test functions -/

/-- The product test function `φ₁ ⊗ φ₂`. -/
def tensor (φ₁ φ₂ : ℝ → ℝ) (z : ℝ × ℝ) : ℂ := (φ₁ z.1 : ℂ) * (φ₂ z.2 : ℂ)

variable {φ₁ φ₂ : ℝ → ℝ}

theorem continuous_tensor (h₁ : IsTest φ₁) (h₂ : IsTest φ₂) : Continuous (tensor φ₁ φ₂) :=
  (Complex.continuous_ofReal.comp (h₁.1.continuous.comp continuous_fst)).mul
    (Complex.continuous_ofReal.comp (h₂.1.continuous.comp continuous_snd))

theorem hasCompactSupport_tensor (h₁ : IsTest φ₁) (h₂ : IsTest φ₂) :
    HasCompactSupport (tensor φ₁ φ₂) := by
  refine HasCompactSupport.intro (h₁.2.isCompact.prod h₂.2.isCompact) fun z hz => ?_
  rw [Set.mem_prod, not_and_or] at hz
  rcases hz with h | h
  · simp [tensor, image_eq_zero_of_notMem_tsupport h]
  · simp [tensor, image_eq_zero_of_notMem_tsupport h]

theorem integrable_tensor (h₁ : IsTest φ₁) (h₂ : IsTest φ₂) : Integrable (tensor φ₁ φ₂) :=
  (continuous_tensor h₁ h₂).integrable_of_hasCompactSupport (hasCompactSupport_tensor h₁ h₂)

theorem memLp_tensor (h₁ : IsTest φ₁) (h₂ : IsTest φ₂) (p : ℝ≥0∞) :
    MemLp (tensor φ₁ φ₂) p :=
  (continuous_tensor h₁ h₂).memLp_of_hasCompactSupport (hasCompactSupport_tensor h₁ h₂)

theorem conj_tensor (z : ℝ × ℝ) : starRingEnd ℂ (tensor φ₁ φ₂ z) = tensor φ₁ φ₂ z := by
  simp [tensor]

theorem IsTest.mul' {φ ψ : ℝ → ℝ} (hφ : IsTest φ) (hψ : IsTest ψ) :
    IsTest (fun x => φ x * ψ x) :=
  ⟨hφ.1.mul hψ.1, hφ.2.mul_right⟩

/-- `‖u - v‖² = ‖u‖² + ‖v‖² - 2 Re (v̄ u)`. -/
theorem norm_sub_sq_eq (u v : ℂ) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (starRingEnd ℂ v * u).re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, mul_comm u]

/-- **Convergence for a product test function.** -/
theorem tendsto_integral_norm_sq_centreAvg_tensor_sub (h₁ : IsTest φ₁) (h₂ : IsTest φ₂) :
    Tendsto (fun a : ℝ => ∫ z, ‖(a : ℂ) * centreAvg a (tensor φ₁ φ₂) z - tensor φ₁ φ₂ z‖ ^ 2)
      atTop (𝓝 0) := by
  set t := tensor φ₁ φ₂
  have ht1 := integrable_tensor h₁ h₂
  have ht2 := memLp_tensor h₁ h₂ 2
  set Φ₁ : ℝ → ℂ := fun x => (φ₁ x : ℂ)
  set Φ₂ : ℝ → ℂ := fun x => (φ₂ x : ℂ)
  have hc₁ : Continuous Φ₁ := Complex.continuous_ofReal.comp h₁.1.continuous
  have hc₂ : Continuous Φ₂ := Complex.continuous_ofReal.comp h₂.1.continuous
  obtain ⟨B₁, hB₁⟩ := h₁.bound
  have hu : ∀ a : ℝ, ∀ z, (a : ℂ) * centreAvg a t z = (a : ℂ) * chirpAvg a Φ₁ Φ₂ z.1 z.2 := by
    intro a z
    rw [show t = fun z₀ => Φ₁ z₀.1 * Φ₂ z₀.2 from rfl,
      centreAvg_tensor h₁.integrable_ofReal h₂.integrable_ofReal]
  -- the cross term converges
  have hcross : Tendsto (fun a : ℝ => ∫ z, starRingEnd ℂ (t z) * ((a : ℂ) * centreAvg a t z))
      atTop (𝓝 (∫ z, starRingEnd ℂ (t z) * t z)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => ‖t z‖ * (B₁ * ∫ s, ‖𝓕 Φ₂ s‖)) ?_ ?_ ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with a ha
      exact (Complex.continuous_conj.comp (continuous_tensor h₁ h₂)).aestronglyMeasurable.mul
        (continuous_const.mul (continuous_centreAvg ht1 a)).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with a ha
      refine Eventually.of_forall fun z => ?_
      rw [norm_mul, Complex.norm_conj, hu]
      exact mul_le_mul_of_nonneg_left
        (norm_chirpAvg_le ha hB₁ h₂.integrable_fourier z.1 z.2) (norm_nonneg _)
    · exact ht1.norm.mul_const _
    · refine Eventually.of_forall fun z => ?_
      simp_rw [hu]
      exact (tendsto_chirpAvg hc₁ hB₁ hc₂ h₂.integrable_ofReal h₂.integrable_fourier
        z.1 z.2).const_mul _
  have hcrossRe := (Complex.continuous_re.tendsto _).comp hcross
  have hval : (∫ z, starRingEnd ℂ (t z) * t z).re = ∫ z, ‖t z‖ ^ 2 := by
    simp_rw [Complex.conj_mul', ← Complex.ofReal_pow]
    rw [integral_complex_ofReal, Complex.ofReal_re]
  rw [hval] at hcrossRe
  have hlim := (tendsto_const_nhds (x := 2 * ∫ z, ‖t z‖ ^ 2)).sub (hcrossRe.const_mul 2)
  rw [sub_self] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  have hU := memLp_two_centreAvg ha ht1 ht2
  have i1 : Integrable (fun z => ‖(a : ℂ) * centreAvg a t z‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hU.aestronglyMeasurable).1 hU
  have i2 : Integrable (fun z => ‖t z‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm ht2.aestronglyMeasurable).1 ht2
  have i3 : Integrable (fun z => starRingEnd ℂ (t z) * ((a : ℂ) * centreAvg a t z)) := by
    have : MemLp (fun z => starRingEnd ℂ (t z)) 2 := by
      have e : (fun z => starRingEnd ℂ (t z)) = t := by ext z; exact conj_tensor z
      rw [e]; exact ht2
    exact this.integrable_mul hU
  simp_rw [norm_sub_sq_eq]
  have i4 : Integrable (fun z => (starRingEnd ℂ (t z) * ((a : ℂ) * centreAvg a t z)).re) := by
    simpa using i3.re
  have hre : ∫ z, (starRingEnd ℂ (t z) * ((a : ℂ) * centreAvg a t z)).re =
      (∫ z, starRingEnd ℂ (t z) * ((a : ℂ) * centreAvg a t z)).re := by
    simpa using integral_re i3
  rw [integral_sub (f := fun z => ‖(a : ℂ) * centreAvg a t z‖ ^ 2 + ‖t z‖ ^ 2)
    (g := fun z => 2 * (starRingEnd ℂ (t z) * ((a : ℂ) * centreAvg a t z)).re)
    (i1.add i2) (i4.const_mul 2), integral_add i1 i2, integral_const_mul, hre,
    integral_norm_sq_centreAvg ha ht1 ht2, Function.comp_apply]
  ring

theorem tendsto_eLpNorm_centreAvg_tensor_sub (h₁ : IsTest φ₁) (h₂ : IsTest φ₂) :
    Tendsto (fun a : ℝ => eLpNorm (fun z => (a : ℂ) * centreAvg a (tensor φ₁ φ₂) z -
      tensor φ₁ φ₂ z) 2 volume) atTop (𝓝 0) := by
  have h := tendsto_integral_norm_sq_centreAvg_tensor_sub h₁ h₂
  have h' : Tendsto (fun a : ℝ => ENNReal.ofReal (√(∫ z,
      ‖(a : ℂ) * centreAvg a (tensor φ₁ φ₂) z - tensor φ₁ φ₂ z‖ ^ 2))) atTop (𝓝 0) := by
    have := (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).tendsto 0 |>.comp h
    simp only [Function.comp_def, Real.sqrt_zero, ENNReal.ofReal_zero] at this
    exact this
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  exact (eLpNorm_two_eq_sqrt ((memLp_two_centreAvg ha (integrable_tensor h₁ h₂)
    (memLp_tensor h₁ h₂ 2)).sub (memLp_tensor h₁ h₂ 2))).symm

/-! ### Density of product test functions in `L²(ℝ²)` -/

/-- Smooth cut-off equal to `1` on `[-(n+1), n+1]`. -/
def cutoff (n : ℕ) : ℝ → ℝ :=
  (⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩ : ContDiffBump (0 : ℝ))

theorem isTest_cutoff (n : ℕ) : IsTest (cutoff n) :=
  ⟨ContDiffBump.contDiff _, ContDiffBump.hasCompactSupport _⟩

theorem cutoff_eq_one {n : ℕ} {x : ℝ} (hx : |x| ≤ n + 1) : cutoff n x = 1 := by
  refine ContDiffBump.one_of_mem_closedBall _ ?_
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  exact hx

/-- **Product test functions separate `L²(ℝ²)`.** -/
theorem ae_eq_zero_of_memLp_two_of_tensor {h : ℝ × ℝ → ℂ} (hh : MemLp h 2)
    (H : ∀ φ₁ φ₂ : ℝ → ℝ, IsTest φ₁ → IsTest φ₂ → ∫ z, tensor φ₁ φ₂ z * h z = 0) :
    h =ᵐ[volume] 0 := by
  have hn : ∀ n : ℕ, ∀ᵐ z ∂volume, tensor (cutoff n) (cutoff n) z * h z = 0 := by
    intro n
    have hq : Integrable (fun z => tensor (cutoff n) (cutoff n) z * h z) :=
      (memLp_tensor (isTest_cutoff n) (isTest_cutoff n) 2).integrable_mul hh
    have := ae_eq_zero_of_integral_tensor_eq_zero hq fun ψ₁ ψ₂ t₁ t₂ => by
      have e := H _ _ (IsTest.mul' t₁ (isTest_cutoff n)) (IsTest.mul' t₂ (isTest_cutoff n))
      rw [← e]; congr 1; ext z; simp only [tensor]; push_cast; ring
    filter_upwards [this] with z hz using hz
  filter_upwards [ae_all_iff.2 hn] with z hz
  obtain ⟨n, hn'⟩ := exists_nat_ge (max |z.1| |z.2|)
  have h1 : cutoff n z.1 = 1 := cutoff_eq_one (by linarith [le_max_left |z.1| |z.2|])
  have h2 : cutoff n z.2 = 1 := cutoff_eq_one (by linarith [le_max_right |z.1| |z.2|])
  have := hz n
  rw [tensor, h1, h2, Complex.ofReal_one, one_mul, one_mul] at this
  exact this

/-- The product test functions, as elements of `L²(ℝ²)`. -/
def tensorSet : Set (Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :=
  {u | ∃ (φ₁ φ₂ : ℝ → ℝ) (h₁ : IsTest φ₁) (h₂ : IsTest φ₂),
    u = (memLp_tensor h₁ h₂ 2).toLp (tensor φ₁ φ₂)}

/-- **Product test functions span a dense subspace of `L²(ℝ²)`.** -/
theorem dense_span_tensor :
    Dense ((Submodule.span ℂ tensorSet : Submodule ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) :
      Set (Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro v hv
  rw [Lp.eq_zero_iff_ae_eq_zero]
  refine ae_eq_zero_of_memLp_two_of_tensor (Lp.memLp v) fun φ₁ φ₂ h₁ h₂ => ?_
  have h0 := Submodule.inner_right_of_mem_orthogonal
    (Submodule.subset_span (show _ ∈ tensorSet from ⟨φ₁, φ₂, h₁, h₂, rfl⟩)) hv
  rw [L2.inner_def] at h0
  rw [← h0]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_tensor h₁ h₂ 2).coeFn_toLp] with z hz
  rw [hz, RCLike.inner_apply, conj_tensor, mul_comm]

/-- **Approximation by finite sums of product test functions** in `L²(ℝ²)`. -/
theorem exists_tensorSum_approx {f : ℝ × ℝ → ℂ} (hf : MemLp f 2) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (φ ψ : Fin n → ℝ → ℝ), (∀ i, IsTest (φ i)) ∧ (∀ i, IsTest (ψ i)) ∧
      eLpNorm (fun z => f z - ∑ i, c i * tensor (φ i) (ψ i) z) 2 volume < ε := by
  obtain ⟨r, hr0, hr, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hr' : 0 < r := ENNReal.ofReal_pos.1 hr
  obtain ⟨y, hyb, hys⟩ := Metric.dense_iff.1 dense_span_tensor (hf.toLp f) r hr'
  obtain ⟨n, c, g, hsum⟩ := Submodule.mem_span_set'.1 hys
  have hg : ∀ i, ∃ (φ ψ : ℝ → ℝ), IsTest φ ∧ IsTest ψ ∧
      ((g i : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) : ℝ × ℝ → ℂ) =ᵐ[volume] tensor φ ψ := by
    intro i
    obtain ⟨φ, ψ, h₁, h₂, he⟩ := (g i).2
    exact ⟨φ, ψ, h₁, h₂, he ▸ (memLp_tensor h₁ h₂ 2).coeFn_toLp⟩
  choose φ ψ hφ hψ hgi using hg
  refine ⟨n, c, φ, ψ, hφ, hψ, ?_⟩
  have hae : ((hf.toLp f - y : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun z => f z - ∑ i, c i * tensor (φ i) (ψ i) z := by
    have h5' : ∀ i, ⇑(c i • (g i : Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) =ᵐ[volume]
        c i • ⇑(g i : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) := fun i => Lp.coeFn_smul _ _
    rw [← hsum]
    filter_upwards [Lp.coeFn_sub (hf.toLp f) (∑ i, c i • (g i : Lp ℂ 2 volume)),
      hf.coeFn_toLp, Lp.coeFn_fun_finsetSum Finset.univ (fun i => c i • (g i : Lp ℂ 2 volume)),
      ae_all_iff.2 hgi, ae_all_iff.2 h5']
      with z h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h2, h3]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h5 i, Pi.smul_apply, smul_eq_mul, h4 i]
  have hnorm : ‖hf.toLp f - y‖ < r := by rwa [Metric.mem_ball, dist_comm, dist_eq_norm] at hyb
  rw [Lp.norm_def, eLpNorm_congr_ae hae] at hnorm
  calc eLpNorm (fun z => f z - ∑ i, c i * tensor (φ i) (ψ i) z) 2 volume
      = ENNReal.ofReal (eLpNorm (fun z => f z - ∑ i, c i * tensor (φ i) (ψ i) z) 2
          volume).toReal := by
        rw [ENNReal.ofReal_toReal]
        rw [← eLpNorm_congr_ae hae]; exact Lp.eLpNorm_ne_top _
    _ < ENNReal.ofReal r := (ENNReal.ofReal_lt_ofReal_iff hr').2 hnorm
    _ < ε := hrε

/-! ### The general case -/

/-- **BIY Lemma 3.3 (`s = 0`).** For `f ∈ L¹ ∩ L²(ℝ²)`, `a E_a f → f` in `L²` as `a → ∞`. -/
theorem tendsto_eLpNorm_centreAvg_sub {f : ℝ × ℝ → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    Tendsto (fun a : ℝ => eLpNorm (fun z => (a : ℂ) * centreAvg a f z - f z) 2 volume) atTop
      (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
  obtain ⟨n, c, φ, ψ, hφ, hψ, happ⟩ := exists_tensorSum_approx hf2 hε3
  set g : ℝ × ℝ → ℂ := fun z => ∑ i, c i * tensor (φ i) (ψ i) z
  have hg1 : Integrable g :=
    integrable_finsetSum _ fun i _ => (integrable_tensor (hφ i) (hψ i)).const_mul (c i)
  have hg2 : MemLp g 2 := by
    have : MemLp (∑ i, fun z => c i * tensor (φ i) (ψ i) z) 2 :=
      memLp_finsetSum' _ fun i _ => (memLp_tensor (hφ i) (hψ i) 2).const_mul (c i)
    refine this.ae_eq (Eventually.of_forall fun z => ?_)
    simp [g]
  -- convergence for the finite sum
  have hsum : Tendsto (fun a : ℝ => ∑ i, ‖c i‖ₑ * eLpNorm (fun z => (a : ℂ) *
      centreAvg a (tensor (φ i) (ψ i)) z - tensor (φ i) (ψ i) z) 2 volume) atTop
      (𝓝 (∑ i : Fin n, ‖c i‖ₑ * 0)) :=
    tendsto_finsetSum _ fun i _ =>
      ENNReal.Tendsto.const_mul (tendsto_eLpNorm_centreAvg_tensor_sub (hφ i) (hψ i))
        (Or.inr ENNReal.coe_ne_top)
  simp only [mul_zero, Finset.sum_const_zero] at hsum
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hsum) (ε / 3) hε3, eventually_gt_atTop 0]
    with a hsa ha
  have hlinG : ∀ z, (a : ℂ) * centreAvg a g z - g z =
      ∑ i, c i * ((a : ℂ) * centreAvg a (tensor (φ i) (ψ i)) z - tensor (φ i) (ψ i) z) := by
    intro z
    rw [centreAvg_sum (fun i => integrable_tensor (hφ i) (hψ i)) c a z, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hG : eLpNorm (fun z => (a : ℂ) * centreAvg a g z - g z) 2 volume ≤ ε / 3 := by
    refine le_trans ?_ hsa
    have e : (fun z => (a : ℂ) * centreAvg a g z - g z) = ∑ i, fun z =>
        c i * ((a : ℂ) * centreAvg a (tensor (φ i) (ψ i)) z - tensor (φ i) (ψ i) z) := by
      ext z; rw [hlinG, Finset.sum_apply]
    rw [e]
    refine (eLpNorm_sum_le one_le_two).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    exact eLpNorm_const_smul (c i) _ 2 volume
  have hdiff : (fun z => (a : ℂ) * centreAvg a f z - f z) = fun z =>
      (a : ℂ) * centreAvg a (fun z₀ => f z₀ - g z₀) z +
        ((a : ℂ) * centreAvg a g z - g z) + (g z - f z) := by
    ext z; rw [centreAvg_sub hf1 hg1]; ring
  have hfg1 : Integrable (fun z => f z - g z) := hf1.sub hg1
  have hfg2 : MemLp (fun z => f z - g z) 2 := hf2.sub hg2
  have hA := memLp_two_centreAvg ha hfg1 hfg2
  have hB := (memLp_two_centreAvg ha hg1 hg2).sub hg2
  rw [hdiff]
  calc eLpNorm (fun z => (a : ℂ) * centreAvg a (fun z₀ => f z₀ - g z₀) z +
        ((a : ℂ) * centreAvg a g z - g z) + (g z - f z)) 2 volume
      ≤ eLpNorm (fun z => (a : ℂ) * centreAvg a (fun z₀ => f z₀ - g z₀) z) 2 volume +
          eLpNorm (fun z => (a : ℂ) * centreAvg a g z - g z) 2 volume +
          eLpNorm (fun z => g z - f z) 2 volume := by
        refine (eLpNorm_add_le (f := fun z => (a : ℂ) * centreAvg a (fun z₀ => f z₀ - g z₀) z +
          ((a : ℂ) * centreAvg a g z - g z)) (g := fun z => g z - f z) one_le_two).trans ?_
        gcongr
        exact eLpNorm_add_le (f := fun z => (a : ℂ) * centreAvg a (fun z₀ => f z₀ - g z₀) z)
          (g := fun z => (a : ℂ) * centreAvg a g z - g z) one_le_two
    _ ≤ ε / 3 + ε / 3 + ε / 3 := by
        rw [eLpNorm_two_centreAvg ha hfg1 hfg2]
        have h1 : eLpNorm (fun z => f z - g z) 2 volume ≤ ε / 3 := happ.le
        have h3 : eLpNorm (fun z => g z - f z) 2 volume ≤ ε / 3 := by
          rw [show (fun z => g z - f z) = g - f from rfl, eLpNorm_sub_comm]; exact happ.le
        gcongr
    _ = ε := ENNReal.add_thirds ε

end MathlibExt.Analysis.Scattering.BukhgeimCentreAverageConvergence
