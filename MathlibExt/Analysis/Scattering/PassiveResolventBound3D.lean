/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D

/-!
# A resolvent bound from the contrast bound alone (3D, passive media)

Rung R6b of the noisy plane-wave stability line. `NoisyStabilityExplicitRate3D` (R6a) proves an
explicit logarithmic rate on the a priori class `‖ηⱼ‖_∞ ≤ M`, `‖(1 - G ηⱼ)⁻¹‖ ≤ Λ`, `H^α` bound.
Here the resolvent bound is derived from `M`: for every `k > 0`, bounded `X` and `M ≥ 0` there is
`Λ = Λ(k, X, R, M)` with `‖(1 - G η)⁻¹‖_{L^∞(X) → L^∞(X)} ≤ Λ` for every passive `η ∈ L^∞(X)`
with `‖η‖_∞ ≤ M`. The class of the rate theorem is then just `‖ηⱼ‖_∞ ≤ M` plus the `H^α` bound.

## Route (collective compactness)

`G η = a ∘ b_η` with the fixed potential `a : L²(X) → L^∞(X)` and `b_η u = η u`. By the
push-through identity `(1 - a b)⁻¹ = 1 + a (1 - b a)⁻¹ b` it is enough to bound `(1 - b_η a)⁻¹`
on the Hilbert space `L²(X)`, where `b_η a f = η · A f` with the fixed compact operator
`A = b_{1_X} a` (Hilbert–Schmidt).

* **Hilbert-space tools (Section 1).** Bounded sequences in a separable Hilbert space have weakly
  convergent subsequences (`exists_weak_subseq`, sequential Banach–Alaoglu through the Riesz map);
  closed convex sets are weakly sequentially closed (`mem_of_weak_tendsto`, via
  `Convex.toWeakSpace_closure`); weak limits are unique and bounded operators keep weak limits.
* **The passive cone (Section 2).** For fixed `v ∈ L²`, the set `{η v : |η| ≤ M, Im η ≥ 0 a.e.}`
  is described pointwise (`coneSet`); it is convex and closed, and every element is `η v` for a
  measurable passive `η` with `|η| ≤ M` (`exists_of_mem_coneSet`).
* **Lower bound by contradiction (`exists_lowerBound`).** If `‖f_n - η_n · A f_n‖ → 0` with
  `‖f_n‖ = 1`, pass to a subsequence with `A f_n → v` (compactness) and `f_n ⇀ f` (weak); then
  `A f = v`, `η_n v ⇀ f`, so `f = η v` with `η` passive, `‖η‖ ≤ M`, and `η · A f = f`. Uniqueness
  (`isUnit_of_passive`) forces `f = 0`, hence `v = 0` and `‖f_n‖ → 0`, a contradiction.
* **Assembly.** `exists_resolvent_bound_of_passive`, then the rate theorem without `Λ`
  (`norm_sub_le_rate_of_noisy_farField_passive`) and capstone clause 8.

## Not in this file

`Λ(M)` is not explicit: the argument is by contradiction. An explicit `Λ(M)` needs a quantitative
unique continuation (Carleman) estimate. Consequently `δ₀` of the rate theorem depends on `Λ(M)` and
is not explicit either; the rate constant `rateConst` does not involve `Λ` and stays explicit.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PassiveResolventBound3D

open MeasureTheory FourierTransform Filter Topology Metric Set Laplacian
open scoped SchwartzMap ENNReal

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.NoisyDualRunge3D
open MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3DNoisy
open MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D
open MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND
open MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND

/-! ### Section 1: weak limits in a separable Hilbert space -/

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Weak sequential compactness of bounded sequences in a separable Hilbert space. -/
theorem exists_weak_subseq [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (x : ℕ → H)
    {C : ℝ} (hx : ∀ n, ‖x n‖ ≤ C) :
    ∃ y : H, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ z : H, Tendsto (fun n => inner ℂ (x (φ n)) z) atTop (𝓝 (inner ℂ y z)) := by
  let ψ : ℕ → WeakDual ℂ H := fun n => StrongDual.toWeakDual (InnerProductSpace.toDual ℂ H (x n))
  have hmem : ∀ n, ψ n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ H) C := by
    intro n
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, ψ]
    rw [show WeakDual.toStrongDual (StrongDual.toWeakDual (InnerProductSpace.toDual ℂ H (x n))) =
      InnerProductSpace.toDual ℂ H (x n) from rfl, LinearIsometryEquiv.norm_map]
    exact hx n
  obtain ⟨ψ₀, -, φ, hφ, hlim⟩ := WeakDual.isSeqCompact_closedBall ℂ H 0 C hmem
  refine ⟨(InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual ψ₀), φ, hφ, fun z => ?_⟩
  have h := (WeakDual.eval_continuous z).continuousAt.tendsto.comp hlim
  simp only [Function.comp_def, ψ] at h
  rw [InnerProductSpace.toDual_symm_apply]
  exact h

/-- Weak limits are unique. -/
theorem eq_of_weak_tendsto {x : ℕ → H} {y y' : H}
    (h : ∀ z : H, Tendsto (fun n => inner ℂ (x n) z) atTop (𝓝 (inner ℂ y z)))
    (h' : ∀ z : H, Tendsto (fun n => inner ℂ (x n) z) atTop (𝓝 (inner ℂ y' z))) : y = y' := by
  have hz : inner ℂ (y - y') (y - y') = 0 := by
    rw [inner_sub_left]
    exact sub_eq_zero.mpr (tendsto_nhds_unique (h _) (h' _))
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

/-- Strong convergence implies weak convergence. -/
theorem weak_tendsto_of_tendsto {x : ℕ → H} {y : H} (h : Tendsto x atTop (𝓝 y)) (z : H) :
    Tendsto (fun n => inner ℂ (x n) z) atTop (𝓝 (inner ℂ y z)) :=
  ((continuous_id.inner continuous_const).tendsto y).comp h

/-- A weakly convergent sequence plus a strongly null one. -/
theorem weak_tendsto_add_null {x e : ℕ → H} {y : H}
    (h : ∀ z : H, Tendsto (fun n => inner ℂ (x n) z) atTop (𝓝 (inner ℂ y z)))
    (he : Tendsto e atTop (𝓝 0)) (z : H) :
    Tendsto (fun n => inner ℂ (x n + e n) z) atTop (𝓝 (inner ℂ y z)) := by
  have := (h z).add (weak_tendsto_of_tendsto he z)
  simpa [inner_add_left] using this

/-- Bounded operators preserve weak convergence. -/
theorem weak_tendsto_map [CompleteSpace H] {x : ℕ → H} {y : H} (A : H →L[ℂ] H)
    (h : ∀ z : H, Tendsto (fun n => inner ℂ (x n) z) atTop (𝓝 (inner ℂ y z))) (z : H) :
    Tendsto (fun n => inner ℂ (A (x n)) z) atTop (𝓝 (inner ℂ (A y) z)) := by
  simp only [← ContinuousLinearMap.adjoint_inner_right]
  exact h _

/-- Closed convex sets are weakly sequentially closed. -/
theorem mem_of_weak_tendsto [CompleteSpace H] {S : Set H} (hconv : Convex ℝ S) (hcl : IsClosed S)
    {x : ℕ → H} {y : H} (hxS : ∀ n, x n ∈ S)
    (h : ∀ z : H, Tendsto (fun n => inner ℂ (x n) z) atTop (𝓝 (inner ℂ y z))) : y ∈ S := by
  have hT : Tendsto (fun n => toWeakSpace ℂ H (x n)) atTop (𝓝 (toWeakSpace ℂ H y)) := by
    have hind : Topology.IsInducing
        (fun (w : WeakSpace ℂ H) (f : StrongDual ℂ H) => (topDualPairing ℂ H).flip w f) := ⟨rfl⟩
    rw [hind.tendsto_nhds_iff, tendsto_pi_nhds]
    intro f
    have hf := h ((InnerProductSpace.toDual ℂ H).symm f)
    have hc := (Complex.continuous_conj.tendsto _).comp hf
    simp only [Function.comp_def, inner_conj_symm, InnerProductSpace.toDual_symm_apply] at hc
    exact hc
  have hmem : toWeakSpace ℂ H y ∈ closure (toWeakSpace ℂ H '' S) :=
    mem_closure_of_tendsto hT (Eventually.of_forall fun n => ⟨x n, hxS n, rfl⟩)
  rw [← hconv.toWeakSpace_closure ℂ, hcl.closure_eq] at hmem
  obtain ⟨w, hw, hwy⟩ := hmem
  rwa [(toWeakSpace ℂ H).injective hwy] at hw

end Hilbert

/-! ### Section 2: the passive cone over a fixed `v ∈ L²` and the lower bound -/

section Cone

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The passive class `‖η‖ ≤ M`, `Im η ≥ 0` a.e. -/
def InClass (μ : Measure α) (M : ℝ) (η : Lp ℂ ∞ μ) : Prop :=
  ∀ᵐ y ∂μ, ‖η y‖ ≤ M ∧ 0 ≤ (η y).im

/-- `{η v : η passive, |η| ≤ M}` as a pointwise condition. -/
def coneSet (v : Lp ℂ 2 μ) (M : ℝ) : Set (Lp ℂ 2 μ) :=
  {w | ∀ᵐ y ∂μ, ∃ z : ℂ, ‖z‖ ≤ M ∧ 0 ≤ z.im ∧ w y = z * v y}

theorem smul_mem_coneSet {M : ℝ} {η : Lp ℂ ∞ μ} (hη : InClass μ M η) (v : Lp ℂ 2 μ) :
    η • v ∈ coneSet v M := by
  filter_upwards [hη, Lp.coeFn_lpSMul (r := 2) η v] with y h1 h2
  exact ⟨η y, h1.1, h1.2, by rw [h2, Pi.smul_apply', smul_eq_mul]⟩

theorem convex_coneSet (v : Lp ℂ 2 μ) (M : ℝ) : Convex ℝ (coneSet v M) := by
  intro w₁ h₁ w₂ h₂ a b ha hb hab
  simp only [coneSet, Set.mem_ofPred_eq] at h₁ h₂ ⊢
  filter_upwards [h₁, h₂, Lp.coeFn_add (a • w₁) (b • w₂), Lp.coeFn_smul a w₁,
    Lp.coeFn_smul b w₂] with y hy₁ hy₂ hs ha' hb'
  obtain ⟨z₁, hz₁, hi₁, he₁⟩ := hy₁
  obtain ⟨z₂, hz₂, hi₂, he₂⟩ := hy₂
  refine ⟨(a : ℂ) * z₁ + (b : ℂ) * z₂, ?_, ?_, ?_⟩
  · calc ‖(a : ℂ) * z₁ + (b : ℂ) * z₂‖ ≤ ‖(a : ℂ) * z₁‖ + ‖(b : ℂ) * z₂‖ := norm_add_le _ _
      _ = a * ‖z₁‖ + b * ‖z₂‖ := by
          rw [norm_mul, norm_mul, Complex.norm_of_nonneg ha, Complex.norm_of_nonneg hb]
      _ ≤ a * M + b * M := by gcongr
      _ = M := by rw [← add_mul, hab, one_mul]
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero]
    positivity
  · rw [hs, Pi.add_apply, ha', hb', Pi.smul_apply, Pi.smul_apply, he₁, he₂,
      Complex.real_smul, Complex.real_smul]
    ring

theorem isClosed_coneSet (v : Lp ℂ 2 μ) (M : ℝ) : IsClosed (coneSet v M) := by
  refine isSeqClosed_iff_isClosed.mp fun x w hxS hxw => ?_
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hxw
  obtain ⟨ns, -, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hxw).exists_seq_tendsto_ae
  have hall : ∀ᵐ y ∂μ, ∀ n, ∃ z : ℂ, ‖z‖ ≤ M ∧ 0 ≤ z.im ∧ x n y = z * v y :=
    ae_all_iff.mpr hxS
  filter_upwards [hall, hae] with y hy ht
  by_cases hv : v y = 0
  · refine ⟨0, ?_, le_rfl, ?_⟩
    · obtain ⟨z, hz, -, -⟩ := hy 0
      exact (norm_zero (E := ℂ)).le.trans ((norm_nonneg z).trans hz)
    · have h0 : ∀ n, x (ns n) y = 0 := fun n => by
        obtain ⟨z, -, -, he⟩ := hy (ns n); rw [he, hv, mul_zero]
      rw [zero_mul]
      exact tendsto_nhds_unique ht (by simp only [h0]; exact tendsto_const_nhds)
  · have hq : ∀ n, ‖x (ns n) y / v y‖ ≤ M ∧ 0 ≤ (x (ns n) y / v y).im := fun n => by
      obtain ⟨z, hz, hi, he⟩ := hy (ns n)
      rw [he, mul_div_cancel_right₀ _ hv]
      exact ⟨hz, hi⟩
    have hlim : Tendsto (fun n => x (ns n) y / v y) atTop (𝓝 (w y / v y)) :=
      ht.div_const _
    refine ⟨w y / v y, ?_, ?_, (div_mul_cancel₀ _ hv).symm⟩
    · exact le_of_tendsto' (continuous_norm.tendsto _ |>.comp hlim) fun n => (hq n).1
    · exact ge_of_tendsto' ((Complex.continuous_im.tendsto _).comp hlim) fun n => (hq n).2

theorem exists_of_mem_coneSet {v w : Lp ℂ 2 μ} {M : ℝ} (hM : 0 ≤ M) (hw : w ∈ coneSet v M) :
    ∃ η : Lp ℂ ∞ μ, InClass μ M η ∧ η • v = w := by
  set f : α → ℂ := fun y => w y * (v y)⁻¹ with hf
  have hpt : ∀ᵐ y ∂μ, ‖f y‖ ≤ M ∧ 0 ≤ (f y).im ∧ f y * v y = w y := by
    filter_upwards [hw] with y ⟨z, hz, hi, he⟩
    by_cases hv : v y = 0
    · simp only [hf, he, hv, mul_zero, inv_zero, norm_zero, Complex.zero_im]
      exact ⟨hM, le_rfl, trivial⟩
    · simp only [hf, he, mul_inv_cancel_right₀ hv]
      exact ⟨hz, hi, trivial⟩
  have hmeas : AEStronglyMeasurable f μ :=
    (Lp.aestronglyMeasurable w).mul
      ((Lp.aestronglyMeasurable v).aemeasurable.inv.aestronglyMeasurable)
  have hmem : MemLp f ∞ μ := memLp_top_of_bound hmeas M (hpt.mono fun y h => h.1)
  refine ⟨hmem.toLp f, ?_, ?_⟩
  · filter_upwards [hpt, hmem.coeFn_toLp] with y h1 h2
    rw [h2]; exact ⟨h1.1, h1.2.1⟩
  · apply Lp.ext
    filter_upwards [hpt, hmem.coeFn_toLp, Lp.coeFn_lpSMul (r := 2) (hmem.toLp f) v] with y h1 h2 h3
    rw [h3, Pi.smul_apply', h2, smul_eq_mul, h1.2.2]

theorem norm_smul_le_of_inClass [IsFiniteMeasure μ] {M : ℝ} (hM : 0 ≤ M) {η : Lp ℂ ∞ μ}
    (hη : InClass μ M η) (w : Lp ℂ 2 μ) : ‖η • w‖ ≤ M * ‖w‖ := by
  have hηM : ‖η‖ ≤ M := by
    have := Lp.norm_le_of_ae_bound (p := ∞) hM (hη.mono fun y h => h.1)
    simpa using this
  exact (Lp.norm_smul_le (r := 2) η w).trans (mul_le_mul_of_nonneg_right hηM (norm_nonneg _))

theorem norm_inverse_le_of_lowerBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (hT : IsUnit T) {c : ℝ} (hc : 0 < c) (hlow : ∀ f, c * ‖f‖ ≤ ‖T f‖) :
    ‖Ring.inverse T‖ ≤ c⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun g => ?_
  have hTg : T (Ring.inverse T g) = g := by
    have h := Ring.mul_inverse_cancel T hT
    exact congrArg (fun S : E →L[ℂ] E => S g) h
  have := hlow (Ring.inverse T g)
  rw [hTg] at this
  rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
  exact this

/-- **Collective-compactness lower bound.** -/
theorem exists_lowerBound [IsFiniteMeasure μ] [MeasurableSpace.CountablyGenerated α] {M : ℝ}
    (hM : 0 ≤ M) (A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hA : IsCompactOperator A)
    (huniq : ∀ η : Lp ℂ ∞ μ, InClass μ M η → ∀ f : Lp ℂ 2 μ, η • A f = f → f = 0) :
    ∃ c > 0, ∀ η : Lp ℂ ∞ μ, InClass μ M η → ∀ f : Lp ℂ 2 μ,
      c * ‖f‖ ≤ ‖f - η • A f‖ := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : TopologicalSpace.SeparableSpace (Lp ℂ 2 μ) := inferInstance
  by_contra hcon
  push Not at hcon
  choose η hη f hf using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  have hf0 : ∀ n, f n ≠ 0 := fun n h => by
    have := hf n
    rw [h, map_zero, Lp.smul_zero, sub_zero, norm_zero, mul_zero] at this
    exact lt_irrefl _ this
  set g : ℕ → Lp ℂ 2 μ := fun n => ((‖f n‖⁻¹ : ℝ) : ℂ) • f n with hg
  have hg1 : ∀ n, ‖g n‖ = 1 := fun n => by
    rw [hg, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hf0 n))]
  have hgs : ∀ n, ‖g n - η n • A (g n)‖ ≤ 1 / ((n : ℝ) + 1) := fun n => by
    have he : g n - η n • A (g n) = ((‖f n‖⁻¹ : ℝ) : ℂ) • (f n - η n • A (f n)) := by
      rw [hg, map_smul, ← Lp.smul_comm, smul_sub]
    have hfpos : 0 < ‖f n‖ := norm_pos_iff.mpr (hf0 n)
    rw [he, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hfpos.le)]
    calc ‖f n‖⁻¹ * ‖f n - η n • A (f n)‖ ≤ ‖f n‖⁻¹ * (1 / ((n : ℝ) + 1) * ‖f n‖) := by
          gcongr; exact (hf n).le
      _ = 1 / ((n : ℝ) + 1) := by field_simp
  -- compactness of `A` on the unit ball
  have hK := hA.isCompact_closure_image_closedBall (1 : ℝ)
  have hmemK : ∀ n, A (g n) ∈ closure (A '' Metric.closedBall 0 1) := fun n =>
    subset_closure ⟨g n, by rw [Metric.mem_closedBall, dist_zero_right, hg1 n], rfl⟩
  obtain ⟨v, -, φ₁, hφ₁, hv⟩ := hK.tendsto_subseq hmemK
  obtain ⟨f₀, φ₂, hφ₂, hw⟩ := exists_weak_subseq (fun n => g (φ₁ n)) (C := 1)
    (fun n => (hg1 _).le)
  set φ := φ₁ ∘ φ₂ with hφ
  have hφm : StrictMono φ := hφ₁.comp hφ₂
  have hAh : Tendsto (fun n => A (g (φ n))) atTop (𝓝 v) := hv.comp hφ₂.tendsto_atTop
  have hAf : A f₀ = v :=
    eq_of_weak_tendsto (weak_tendsto_map A hw) (weak_tendsto_of_tendsto hAh)
  -- the error `e n = g - η • v` tends to zero
  set e : ℕ → Lp ℂ 2 μ := fun n => g (φ n) - η (φ n) • v with he
  have he0 : Tendsto e atTop (𝓝 0) := by
    have hb : ∀ n, ‖e n‖ ≤ 1 / ((φ n : ℝ) + 1) + M * ‖A (g (φ n)) - v‖ := fun n => by
      have hsplit : e n = (g (φ n) - η (φ n) • A (g (φ n))) + η (φ n) • (A (g (φ n)) - v) := by
        rw [he, sub_eq_add_neg (A (g (φ n))), Lp.add_smul, Lp.smul_neg]; abel_nf
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add (hgs _) (norm_smul_le_of_inClass hM (hη _) _))
    have h1 : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφm.tendsto_atTop
    have h2 : Tendsto (fun n => M * ‖A (g (φ n)) - v‖) atTop (𝓝 0) := by
      have := ((continuous_norm.tendsto 0).comp (tendsto_sub_nhds_zero_iff.mpr hAh)).const_mul M
      simpa [Function.comp_def] using this
    have := h1.add h2
    rw [add_zero] at this
    exact squeeze_zero_norm hb this
  -- `η • v ⇀ f₀`, so `f₀ ∈ coneSet v M`
  have hxS : ∀ n, η (φ n) • v ∈ coneSet v M := fun n => smul_mem_coneSet (hη _) v
  have hwx : ∀ z, Tendsto (fun n => inner ℂ (η (φ n) • v) z) atTop (𝓝 (inner ℂ f₀ z)) := by
    intro z
    have hn : Tendsto (fun n => -e n) atTop (𝓝 0) := by simpa using he0.neg
    have := weak_tendsto_add_null hw hn z
    refine this.congr fun n => ?_
    congr 1
    change g (φ n) + -(g (φ n) - η (φ n) • v) = _
    abel
  have hf₀ := mem_of_weak_tendsto (convex_coneSet v M) (isClosed_coneSet v M) hxS hwx
  obtain ⟨η₀, hη₀, hη₀v⟩ := exists_of_mem_coneSet hM hf₀
  have hf₀0 : f₀ = 0 := huniq η₀ hη₀ f₀ (by rw [hAf, hη₀v])
  have hv0 : v = 0 := by rw [← hAf, hf₀0, map_zero]
  have hen : ∀ n, ‖e n‖ = 1 := fun n => by
    simp only [he, hv0, Lp.smul_zero, sub_zero]; exact hg1 _
  have := (continuous_norm.tendsto _).comp he0
  simp only [Function.comp_def, hen, norm_zero] at this
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)

end Cone

/-! ### Section 3: the uniform resolvent bound for passive contrasts -/

section Resolvent

variable {X : Set R3} (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
  (hXsub : X ⊆ Metric.closedBall (0 : R3) R)

include hXsub in
theorem isFiniteMeasure_volX : IsFiniteMeasure (volX X) :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hXsub).trans_lt measure_closedBall_lt_top⟩

/-- The fixed compact operator `A f = 1_X · a f` on `L²(X)`. -/
def potL2 : Lp ℂ 2 (volX X) →L[ℂ] Lp ℂ 2 (volX X) :=
  (mulOp hX (lInfToSupportedL2 hX hR hXsub (oneLInf X))).comp (potOp hX k hR hXsub)

theorem isCompactOperator_potL2 : IsCompactOperator (potL2 k hX hR hXsub) :=
  isCompactOperator_mulOp_comp_potOp hX k hR hXsub _

/-- `b_η (a f) = η · A f` for a bounded contrast `η`. -/
theorem mulOp_potOp_eq_smul (η : LInfR3 X) (f : Lp ℂ 2 (volX X)) :
    mulOp hX (lInfToSupportedL2 hX hR hXsub η) (potOp hX k hR hXsub f) =
      η • potL2 k hX hR hXsub f := by
  apply Lp.ext
  filter_upwards [mulOp_coeFn hX (lInfToSupportedL2 hX hR hXsub η) (potOp hX k hR hXsub f),
    ae_lInfToSupportedL2_eq hX hR hXsub η, ae_lInfToSupportedL2_eq hX hR hXsub (oneLInf X),
    oneLInf_coeFn X, Lp.coeFn_lpSMul (r := 2) η (potL2 k hX hR hXsub f),
    mulOp_coeFn hX (lInfToSupportedL2 hX hR hXsub (oneLInf X)) (potOp hX k hR hXsub f)]
    with y h1 h2 h3 h4 h5 h6
  rw [h1, h2, h5, Pi.smul_apply', smul_eq_mul, potL2, ContinuousLinearMap.comp_apply, h6, h3, h4,
    one_mul]

/-- Uniqueness for the swapped operator, from `isUnit_of_passive`. -/
theorem eq_zero_of_smul_potL2 {k : ℝ} (hk : 0 < k) {η : LInfR3 X}
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im)
    {f : Lp ℂ 2 (volX X)} (hf : η • potL2 k hX hR hXsub f = f) : f = 0 := by
  have hb : mulOp hX (lInfToSupportedL2 hX hR hXsub η) (potOp hX k hR hXsub f) = f := by
    rw [mulOp_potOp_eq_smul, hf]
  have hu : (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η))
      (potOp hX k hR hXsub f) = 0 := by
    rw [sub_apply, helmholtzVolumeBilin_eq_comp hX k hR hXsub,
      ContinuousLinearMap.comp_apply, hb, one_apply_eq_self, sub_self]
  have hinj := (ContinuousLinearMap.isUnit_iff_bijective.mp
    (isUnit_of_passive hk hX hR hXsub η hpassive)).1
  have hu0 : potOp hX k hR hXsub f = 0 := hinj (by rw [hu, map_zero])
  rw [← hb, hu0, map_zero]

/-- **Uniform lower bound on `L²(X)`:** for `k > 0` and `M ≥ 0` there is `c > 0` with
`c ‖f‖ ≤ ‖f - η · A f‖` for every passive `η` with `|η| ≤ M` a.e. and every `f ∈ L²(X)`. -/
theorem exists_lowerBound_of_passive {k : ℝ} (hk : 0 < k) {M : ℝ} (hM : 0 ≤ M) :
    ∃ c > 0, ∀ η : LInfR3 X, InClass (volX X) M η → ∀ f : Lp ℂ 2 (volX X),
      c * ‖f‖ ≤ ‖f - η • potL2 k hX hR hXsub f‖ := by
  have := isFiniteMeasure_volX hXsub
  exact exists_lowerBound hM _ (isCompactOperator_potL2 k hX hR hXsub)
    fun η hη f hf => eq_zero_of_smul_potL2 hX hR hXsub hk (hη.mono fun y h => h.2) hf

/-- The bound `Λ(M)` built from the lower-bound constant `c`. -/
def resolventBoundOf (c M : ℝ) : ℝ :=
  1 + ‖potOp hX k hR hXsub‖ * (c⁻¹ * (Real.sqrt (4 * Real.pi / 3 * R ^ 3) * M))

/-- **Rung R6b: a resolvent bound from the contrast bound alone (3D, passive media).** For every
`k > 0`, bounded measurable `X ⊆ B_R` and `M ≥ 0` there is `Λ ≥ 0` with
`‖(1 - G η)⁻¹‖_{L^∞(X) → L^∞(X)} ≤ Λ` for every passive `η ∈ L^∞(X)` with `‖η‖_∞ ≤ M`. -/
theorem exists_resolvent_bound_of_passive {k : ℝ} (hk : 0 < k) {M : ℝ} (hM : 0 ≤ M) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ η : LInfR3 X,
      (∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) → ‖η‖ ≤ M →
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ ≤ Λ := by
  obtain ⟨c, hc, hlow⟩ := exists_lowerBound_of_passive hX hR hXsub hk hM
  refine ⟨resolventBoundOf k hX hR hXsub c M, by unfold resolventBoundOf; positivity,
    fun η hp hηM => ?_⟩
  set a := potOp hX k hR hXsub
  set b := mulOp hX (lInfToSupportedL2 hX hR hXsub η)
  have hcls : InClass (volX X) M η := by
    filter_upwards [hp, RellichVolumePotential3DND.ae_norm_le_LInfR3_norm η] with y h1 h2
    exact ⟨h2.trans hηM, h1⟩
  have hlow' : ∀ f, c * ‖f‖ ≤ ‖(1 - b.comp a) f‖ := fun f => by
    have h := hlow η hcls f
    rwa [← mulOp_potOp_eq_smul] at h
  have hinj : Function.Injective ⇑(1 - b.comp a) := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have h := hlow' f
    rw [hf, norm_zero] at h
    have h0 : ‖f‖ ≤ 0 := by nlinarith [norm_nonneg f]
    exact norm_le_zero_iff.mp h0
  have hba : IsUnit (1 - b.comp a) :=
    (isUnit_one_sub_iff_injective (isCompactOperator_mulOp_comp_potOp hX k hR hXsub _)).mpr hinj
  have hinv := norm_inverse_le_of_lowerBound _ hba hc hlow'
  obtain ⟨-, hformula⟩ := AccretiveHilbertNonResonanceContinuationND.isUnit_one_sub_comp_of_isUnit
    a b hba
  have hG : helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) = a.comp b :=
    helmholtzVolumeBilin_eq_comp hX k hR hXsub _
  have hb : ‖b‖ ≤ Real.sqrt (4 * Real.pi / 3 * R ^ 3) * M :=
    ((LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _).trans
      (norm_lInfToSupportedL2_apply_le hX hR hXsub η)).trans
      (mul_le_mul_of_nonneg_left hηM (Real.sqrt_nonneg _))
  change ‖Ring.inverse (1 - helmholtzVolumeBilin k hX hR hXsub _)‖ ≤ _
  rw [hG, hformula]
  unfold resolventBoundOf
  calc ‖1 + a.comp ((Ring.inverse (1 - b.comp a)).comp b)‖
      ≤ ‖(1 : LInfR3 X →L[ℂ] LInfR3 X)‖ + ‖a‖ * (‖Ring.inverse (1 - b.comp a)‖ * ‖b‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))))
    _ ≤ 1 + ‖a‖ * (c⁻¹ * (Real.sqrt (4 * Real.pi / 3 * R ^ 3) * M)) := by
        exact add_le_add ContinuousLinearMap.norm_id_le (mul_le_mul_of_nonneg_left
          (mul_le_mul hinv hb (norm_nonneg _) (inv_nonneg.mpr hc.le)) (norm_nonneg _))

end Resolvent

/-! ### Section 4: the rate theorem on the class `‖ηⱼ‖_∞ ≤ M` plus `H^α` -/

/-- **Noisy plane-wave stability with an explicit rate, class `‖ηⱼ‖_∞ ≤ M` plus `H^α` (3D, passive
media).** R6a with its resolvent bound `Λ` discharged by `exists_resolvent_bound_of_passive`: for
every `γ > 0` there is `δ₀ > 0`, depending only on `k, X, R, L, M, α, S_H, γ`, such that plane-wave
far fields within `0 < δ < δ₀` on `S² × S²` give
`‖1_X (η₁ - η₂)‖_{L²} ≤ C (log (k²/(4πδ)))^{-θ/(1+γ)²}`, `θ = 2α/(2α+3)`,
`C = rateConst k R L M S_H α γ`. -/
theorem norm_sub_le_rate_of_noisy_farField_passive {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {L : ℝ} (hRL : 2 * R < L) {M α S_H γ : ℝ} (hM : 0 ≤ M) (hα : 0 < α)
    (hSH : 0 ≤ S_H) (hγ : 0 < γ) :
    ∃ δ₀ > 0, ∀ η₁ η₂ : LInfR3 X,
      (∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η₁ y).im) →
      (∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η₂ y).im) →
      ‖η₁‖ ≤ M → ‖η₂‖ ≤ M →
      Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume →
      ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2 →
      ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      (∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
        ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
          farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) →
      ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
        rateConst k R L M S_H α γ *
          Real.log (k ^ 2 / (4 * Real.pi * δ)) ^ (-rateExponent α γ) := by
  obtain ⟨Λ, hΛ, hres⟩ := exists_resolvent_bound_of_passive hX hR hXsub hk hM
  obtain ⟨δ₀, hδ₀, hrate⟩ := norm_sub_le_rate_of_noisy_farField hk hX hR hXsub hRL hM hΛ hα hSH hγ
  exact ⟨δ₀, hδ₀, fun η₁ η₂ hp₁ hp₂ hM₁ hM₂ =>
    hrate η₁ η₂ hp₁ hp₂ hM₁ hM₂ (hres η₁ hp₁ hM₁) (hres η₂ hp₂ hM₂)⟩

/-! ### Section 5: capstone clause 8 -/

variable {X : Set R3}

/-- **Noisy plane-wave stability with an explicit rate on the class `‖ηⱼ‖_∞ ≤ M` plus `H^α`**
(clause 8): no resolvent bound in the class. -/
def NoisyPlaneWaveStabilityRatePassive (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ} (_hRL : 2 * R < L) : Prop :=
  ∀ M α S_H γ : ℝ, 0 ≤ M → 0 < α → 0 ≤ S_H → 0 < γ →
    ∃ δ₀ > 0, ∀ η₁ η₂ : LInfR3 X, IsPassive η₁ → IsPassive η₂ → ‖η₁‖ ≤ M → ‖η₂‖ ≤ M →
      Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume →
      ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2 →
      ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      (∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
        ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
          farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) →
      ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
        rateConst k R L M S_H α γ *
          Real.log (k ^ 2 / (4 * Real.pi * δ)) ^ (-rateExponent α γ)

/-- **Clause 8 holds** for every `k > 0`, `X ⊆ closedBall 0 R` and box `L > 2R`. -/
theorem noisyPlaneWaveStabilityRatePassive {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L) :
    NoisyPlaneWaveStabilityRatePassive k hX hR hXsub hRL := by
  intro M α S_H γ hM hα hSH hγ
  exact norm_sub_le_rate_of_noisy_farField_passive hk hX hR hXsub hRL hM hα hSH hγ

/-- **Physical diffraction tomography in 3D with an explicit noisy-data stability rate on the
class `‖ηⱼ‖_∞ ≤ M` plus `H^α`.** Clauses 1-7 are those of `physical_diffraction_tomography_3D_rate`;
clause 8 is `NoisyPlaneWaveStabilityRatePassive` (no resolvent bound in the class). -/
theorem physical_diffraction_tomography_3D_rate_passive {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L) :
    -- 1. Forward problem: unique total field, which solves the Helmholtz equation
    (∀ η : SupportedL2 X hX, IsPassiveL2 η → ∀ θ : R3, ‖θ‖ = 1 →
      (∃! u : LInfR3 X, u = incidentPlaneWave k θ X + helmholtzVolumeBilin k hX hR hXsub η u) ∧
      totalField k hX hR hXsub η θ = incidentPlaneWave k θ X +
        helmholtzVolumeBilin k hX hR hXsub η (totalField k hX hR hXsub η θ) ∧
      ∀ φ : 𝓢(R3, ℂ),
        ∫ x : R3, totalWavefield3D k θ η (totalField k hX hR hXsub η θ) x *
          (Δ φ x + (k : ℂ) ^ 2 * (1 + X.indicator (η : L2R 3) x) * φ x) = 0) ∧
    -- 2. Uniqueness: plane-wave far fields at one k determine a passive contrast
    (∀ η₁ η₂ : LInfR3 X, IsPassive η₁ → IsPassive η₂ →
      SamePlaneWaveData k hX hR hXsub η₁ η₂ → η₁ = η₂) ∧
    -- 3. Plane-wave data determine the CGO scattering transform
    (∀ η₁ η₂ : LInfR3 X, IsPassive η₁ → IsPassive η₂ →
      SamePlaneWaveData k hX hR hXsub η₁ η₂ → ∀ (ξ : R3) (s : ℝ),
        cgoScatteringTransform hX hR hXsub k η₁ ξ s hRL =
          cgoScatteringTransform hX hR hXsub k η₂ ξ s hRL) ∧
    -- 4. Fourier limit of the (η-built) CGO transform, with explicit rate
    (∀ (η : LInfR3 X) (ξ : R3),
      Tendsto (fun s : ℝ => ((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransform hX hR hXsub k η ξ s hRL)
        atTop (𝓝 (𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ))) ∧
      ∀ s : ℝ, 0 < s → L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s →
        ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransform hX hR hXsub k η ξ s hRL -
            𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
          L ^ 4 * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖)) ∧
    -- 5. Stable Born branch on a visible model class
    (∀ {ι : Type} [Fintype ι] (θ : ι → R3) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
      {V : Submodule ℂ (L2R 3)} (hV : V ≤ SupportedL2 X hX) [CompleteSpace V] {c ρ : ℝ}
      (hc : 0 < c) (hvis : VisibleOn Y hY V c), 0 < ρ → ρ < 1 →
      ∀ (η : SupportedL2 X hX), IsPassiveL2 η → ∀ (hmem : (η : L2R 3) ∈ V),
        maxWavenumber (fun _ : ι => k) ^ 2 * Real.sqrt (R / (2 * Real.pi)) *
            ‖η‖ <
          (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * c⁻¹) →
        (multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).forwardMap
            η =
          multiAngleMeasBilin (fun _ => k) θ hX Y hY η
            (fun j => totalField k hX hR hXsub η (θ j)) ∧
        (visibleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub hV).invBornSum
            (visibleLeftInverse Y hY V hc hvis)
            ((multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).forwardMap
              η) = ⟨_, hmem⟩ ∧
        ∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
          ∀ (δ : ℝ) (ϕ_δ : ι → L2R 3), 0 < δ → δ < δ₀ →
            ‖ϕ_δ - (multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).forwardMap
              η‖ ≤ δ →
            ‖invBornPartialSum (visibleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub hV)
                (visibleLeftInverse Y hY V hc hvis) ϕ_δ
                (max 1 (optimalTruncOrder ρ δ)) - ⟨_, hmem⟩‖ ≤ C_opt * δ) ∧
    -- 6. Noisy plane-wave stability, uniform on an a priori class
    NoisyPlaneWaveStability k hX hR hXsub hRL ∧
    -- 7. Noisy plane-wave stability with an explicit logarithmic rate in `δ`
    NoisyPlaneWaveStabilityRate k hX hR hXsub hRL ∧
    -- 8. The same rate on the class `‖ηⱼ‖_∞ ≤ M` plus `H^α` (resolvent bound derived from `M`)
    NoisyPlaneWaveStabilityRatePassive k hX hR hXsub hRL := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := physical_diffraction_tomography_3D_rate hk hX hR hXsub hRL
  exact ⟨h1, h2, h3, h4, h5, h6, h7, noisyPlaneWaveStabilityRatePassive hk hX hR hXsub hRL⟩

end MathlibExt.Analysis.Scattering.PassiveResolventBound3D
