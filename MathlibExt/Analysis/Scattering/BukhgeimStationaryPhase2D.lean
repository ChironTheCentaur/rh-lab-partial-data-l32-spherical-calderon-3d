/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Bukhgeim Stationary Phase in Two Dimensions (DT closure link 5, rung 1)

In dimension two the linear-phase complex geometric optics (CGO) solutions used for `d ≥ 3`
cannot reach a fixed frequency with growing imaginary part (see the planar obstruction of
`Planar2DCGOInversion`, atlas-lean #570). Bukhgeim (2008) replaced the linear phase by the
quadratic holomorphic phase `Φ(z) = (z - z₀)²`. The leading parts of his CGO solutions are the
harmonic functions `e^{τ (z - z₀)²}` and `e^{-τ (z̄ - z̄₀)²}`; their product is the chirp
`e^{4 i τ (x - x₀)(y - y₀)}`, which concentrates at the stationary point `z₀` as `τ → ∞`.

This file proves the stationary-phase and uniqueness core of that argument, with no hypotheses
beyond integrability:

* `tendsto_chirpAvg`, `tendsto_stationary_phase`: for `φ₁` bounded continuous and `φ₂` with
  integrable Fourier transform, `a ∫∫ φ₁(x₀) φ₂(y₀) e^{2π i a (x - x₀)(y - y₀)} → φ₁(x) φ₂(y)`,
  with the uniform bound `norm_chirpAvg_le`.
* `ae_eq_zero_of_integral_tensor_eq_zero`: product test functions `φ₁ ⊗ φ₂` separate
  `L¹(ℝ²)` (slice argument + Dynkin's π-λ theorem).
* `ae_eq_zero_of_bukhgeimMoment_isLittleO`: if the Bukhgeim moments
  `∫ q(z) e^{2π i a (x - x₀)(y - y₀)} dz` are `o(1/a)` locally uniformly in `z₀`, then `q = 0`.
  This is the interface the nonlinear CGO remainder estimates (rung 2) must feed;
  `bukhgeimMoment_eq_neg_remainder` turns orthogonality to a CGO product `chirp · (1 + ρ)` into
  a remainder bound.
* `bukhgeimProduct_eq_chirp`, `harmonicAt_bukhgeim_holo`, `harmonicAt_bukhgeim_antiholo`,
  `ae_eq_zero_of_bukhgeimProduct_orthogonal`: the complex form. Products of holomorphic and
  antiholomorphic Bukhgeim factors are complete in `L¹(ℝ²)` (the zero-energy linearised 2D
  Calderón/Bukhgeim uniqueness).

## References

* A. L. Bukhgeim, *Recovering a potential from Cauchy data in the two-dimensional case*,
  J. Inverse Ill-Posed Probl. 16 (2008), 19-33.
* E. Blåsten, *On the Gel'fand-Calderón inverse problem in two dimensions*, PhD thesis,
  University of Helsinki (2013).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D

open MeasureTheory Real Filter Topology Complex
open scoped FourierTransform ContDiff


/-- Chirp kernel `exp(2π i a s t)`. -/
def chirp (a s t : ℝ) : ℂ := Complex.exp (((2 * π * a * s * t : ℝ) : ℂ) * I)

theorem norm_chirp (a s t : ℝ) : ‖chirp a s t‖ = 1 := by
  unfold chirp; exact Complex.norm_exp_ofReal_mul_I _

theorem chirp_neg_neg (a s t : ℝ) : chirp a (-s) (-t) = chirp a s t := by
  unfold chirp; congr 3; ring

theorem continuous_chirp (a : ℝ) : Continuous (fun p : ℝ × ℝ => chirp a p.1 p.2) := by
  unfold chirp; fun_prop

/-- The `y₀`-integral of the chirp against `φ₂` is a phase times `𝓕 φ₂ (a (x - x₀))`. -/
theorem integral_chirp_y (φ₂ : ℝ → ℂ) (a c y : ℝ) :
    ∫ y₀, φ₂ y₀ * chirp a c (y - y₀) =
      Complex.exp (((2 * π * (a * c) * y : ℝ) : ℂ) * I) * 𝓕 φ₂ (a * c) := by
  rw [Real.fourier_eq', ← integral_const_mul]
  congr 1; ext y₀
  simp only [chirp, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  rw [mul_comm (φ₂ y₀), ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Phase-weighted Fourier transform `g_y(t) = e^{2π i t y} 𝓕 φ₂ (t)`. -/
def phaseFourier (φ₂ : ℝ → ℂ) (y t : ℝ) : ℂ :=
  Complex.exp (((2 * π * t * y : ℝ) : ℂ) * I) * 𝓕 φ₂ t

theorem norm_phaseFourier (φ₂ : ℝ → ℂ) (y t : ℝ) : ‖phaseFourier φ₂ y t‖ = ‖𝓕 φ₂ t‖ := by
  rw [phaseFourier, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem integrable_phaseFourier {φ₂ : ℝ → ℂ} (h : Integrable (𝓕 φ₂)) (y : ℝ) :
    Integrable (phaseFourier φ₂ y) := by
  refine h.bdd_mul (c := 1) ?_ ?_
  · exact (by fun_prop : Continuous fun t : ℝ =>
      Complex.exp (((2 * π * t * y : ℝ) : ℂ) * I)).aestronglyMeasurable
  · exact Eventually.of_forall fun t => (Complex.norm_exp_ofReal_mul_I _).le

theorem integral_phaseFourier {φ₂ : ℝ → ℂ} (hc : Continuous φ₂) (hi : Integrable φ₂)
    (hF : Integrable (𝓕 φ₂)) (y : ℝ) : ∫ t, phaseFourier φ₂ y t = φ₂ y := by
  rw [← hi.fourierInv_fourier_eq hF hc.continuousAt, Real.fourierInv_eq']
  congr 1; ext t
  simp only [phaseFourier, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  congr 3; push_cast; ring

/-- Chirp average of `φ₁ ⊗ φ₂` centred at `(x, y)`. -/
def chirpAvg (a : ℝ) (φ₁ φ₂ : ℝ → ℂ) (x y : ℝ) : ℂ :=
  ∫ x₀, ∫ y₀, φ₁ x₀ * φ₂ y₀ * chirp a (x - x₀) (y - y₀)

theorem chirpAvg_eq {a : ℝ} (ha : 0 < a) (φ₁ φ₂ : ℝ → ℂ) (x y : ℝ) :
    (a : ℂ) * chirpAvg a φ₁ φ₂ x y = ∫ s, φ₁ (x - s / a) * phaseFourier φ₂ y s := by
  have h1 : ∀ x₀, ∫ y₀, φ₁ x₀ * φ₂ y₀ * chirp a (x - x₀) (y - y₀) =
      φ₁ x₀ * phaseFourier φ₂ y (a * (x - x₀)) := by
    intro x₀
    simp_rw [mul_assoc, integral_const_mul, integral_chirp_y, phaseFourier]
  have h2 : ∫ x₀, φ₁ x₀ * phaseFourier φ₂ y (a * (x - x₀)) =
      ∫ u, φ₁ (x - u) * phaseFourier φ₂ y (a * u) := by
    rw [← integral_sub_left_eq_self (fun u => φ₁ (x - u) * phaseFourier φ₂ y (a * u)) volume x]
    simp only [sub_sub_cancel]
  have h3 : ∫ u, φ₁ (x - u) * phaseFourier φ₂ y (a * u) =
      ∫ u, (fun v => φ₁ (x - v / a) * phaseFourier φ₂ y v) (a * u) := by
    congr 1; ext u; simp only; rw [mul_div_cancel_left₀ _ ha.ne']
  rw [chirpAvg, funext h1, h2, h3,
    Measure.integral_comp_mul_left (fun v => φ₁ (x - v / a) * phaseFourier φ₂ y v) a,
    abs_inv, abs_of_pos ha,
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne',
    Complex.ofReal_one, one_mul]

/-- **Uniform bound** for the scaled chirp average. -/
theorem norm_chirpAvg_le {a : ℝ} (ha : 0 < a) {φ₁ φ₂ : ℝ → ℂ} {B : ℝ}
    (hB : ∀ x, ‖φ₁ x‖ ≤ B) (hF : Integrable (𝓕 φ₂)) (x y : ℝ) :
    ‖(a : ℂ) * chirpAvg a φ₁ φ₂ x y‖ ≤ B * ∫ t, ‖𝓕 φ₂ t‖ := by
  rw [chirpAvg_eq ha, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (g := fun t => B * ‖𝓕 φ₂ t‖) ?_ ?_
  · exact hF.norm.const_mul B
  · refine Eventually.of_forall fun s => ?_
    rw [norm_mul, norm_phaseFourier]
    exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)

/-- **Scaled chirp averages converge** to `φ₁ x φ₂ y` (stationary phase, product form). -/
theorem tendsto_chirpAvg {φ₁ φ₂ : ℝ → ℂ} (h₁ : Continuous φ₁) {B : ℝ} (hB : ∀ x, ‖φ₁ x‖ ≤ B)
    (h₂ : Continuous φ₂) (hi : Integrable φ₂) (hF : Integrable (𝓕 φ₂)) (x y : ℝ) :
    Tendsto (fun a : ℝ => (a : ℂ) * chirpAvg a φ₁ φ₂ x y) atTop (𝓝 (φ₁ x * φ₂ y)) := by
  have hev : (fun a : ℝ => (a : ℂ) * chirpAvg a φ₁ φ₂ x y) =ᶠ[atTop]
      fun a => ∫ s, φ₁ (x - s / a) * phaseFourier φ₂ y s :=
    (eventually_gt_atTop 0).mono fun a ha => chirpAvg_eq ha φ₁ φ₂ x y
  refine Tendsto.congr' hev.symm ?_
  rw [← integral_phaseFourier h₂ hi hF y, ← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => B * ‖𝓕 φ₂ t‖) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun a => ?_
    exact ((h₁.comp (by fun_prop)).aestronglyMeasurable).mul
      (integrable_phaseFourier hF y).aestronglyMeasurable
  · refine Eventually.of_forall fun a => Eventually.of_forall fun s => ?_
    rw [norm_mul, norm_phaseFourier]
    exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  · exact hF.norm.const_mul B
  · refine Eventually.of_forall fun s => ?_
    refine Tendsto.mul_const _ ?_
    have : Tendsto (fun a : ℝ => x - s / a) atTop (𝓝 x) := by
      have h0 : Tendsto (fun a : ℝ => s / a) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using (tendsto_const_nhds (x := x)).sub h0
    exact (h₁.tendsto x).comp this

/-! ### Product test functions determine an `L¹(ℝ²)` function -/

theorem integrable_tensor_mul {q : ℝ × ℝ → ℂ} (hq : Integrable q) {α β : ℝ → ℂ}
    (hα : AEStronglyMeasurable α) (hβ : AEStronglyMeasurable β) {A B : ℝ}
    (hA : ∀ x, ‖α x‖ ≤ A) (hB : ∀ y, ‖β y‖ ≤ B) :
    Integrable (fun z : ℝ × ℝ => α z.1 * β z.2 * q z) := by
  refine hq.bdd_mul (c := A * B) ?_ ?_
  · rw [Measure.volume_eq_prod]
    exact (hα.comp_fst).mul (hβ.comp_snd)
  · refine Eventually.of_forall fun z => ?_
    rw [norm_mul]
    exact mul_le_mul (hA _) (hB _) (norm_nonneg _) ((norm_nonneg _).trans (hA z.1))

theorem integral_tensor_eq_left {q : ℝ × ℝ → ℂ} (hq : Integrable q) {α β : ℝ → ℂ}
    (hα : AEStronglyMeasurable α) (hβ : AEStronglyMeasurable β) {A B : ℝ}
    (hA : ∀ x, ‖α x‖ ≤ A) (hB : ∀ y, ‖β y‖ ≤ B) :
    ∫ z : ℝ × ℝ, α z.1 * β z.2 * q z = ∫ x, α x * ∫ y, β y * q (x, y) := by
  have hi := integrable_tensor_mul hq hα hβ hA hB
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod _ hi]
  congr 1; ext x
  rw [← integral_const_mul]; congr 1; ext y; ring

theorem integral_tensor_eq_right {q : ℝ × ℝ → ℂ} (hq : Integrable q) {α β : ℝ → ℂ}
    (hα : AEStronglyMeasurable α) (hβ : AEStronglyMeasurable β) {A B : ℝ}
    (hA : ∀ x, ‖α x‖ ≤ A) (hB : ∀ y, ‖β y‖ ≤ B) :
    ∫ z : ℝ × ℝ, α z.1 * β z.2 * q z = ∫ y, β y * ∫ x, α x * q (x, y) := by
  have hi := integrable_tensor_mul hq hα hβ hA hB
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod_symm _ hi]
  congr 1; ext y
  rw [← integral_const_mul]; congr 1; ext x; ring

theorem integrable_slice_right {q : ℝ × ℝ → ℂ} (hq : Integrable q) {α : ℝ → ℂ}
    (hα : AEStronglyMeasurable α) {A : ℝ} (hA : ∀ x, ‖α x‖ ≤ A) :
    Integrable (fun y => ∫ x, α x * q (x, y)) := by
  have hi := integrable_tensor_mul hq hα aestronglyMeasurable_const hA
    (fun _ => (norm_one (α := ℂ)).le)
  rw [Measure.volume_eq_prod] at hi
  simpa using hi.integral_prod_right

theorem integrable_slice_left {q : ℝ × ℝ → ℂ} (hq : Integrable q) {β : ℝ → ℂ}
    (hβ : AEStronglyMeasurable β) {B : ℝ} (hB : ∀ y, ‖β y‖ ≤ B) :
    Integrable (fun x => ∫ y, β y * q (x, y)) := by
  have hi := integrable_tensor_mul hq aestronglyMeasurable_const hβ
    (fun _ => (norm_one (α := ℂ)).le) hB
  rw [Measure.volume_eq_prod] at hi
  simpa using hi.integral_prod_left

/-- Smooth compactly supported real test function, viewed as complex-valued. -/
def IsTest (φ : ℝ → ℝ) : Prop := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

theorem IsTest.bound {φ : ℝ → ℝ} (h : IsTest φ) : ∃ C, ∀ x, ‖(φ x : ℂ)‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.1.continuous.bounded_above_of_compact_support h.2
  exact ⟨C, fun x => by simpa using hC x⟩

theorem IsTest.aesm {φ : ℝ → ℝ} (h : IsTest φ) :
    AEStronglyMeasurable (fun x => (φ x : ℂ)) :=
  (Complex.continuous_ofReal.comp h.1.continuous).aestronglyMeasurable

theorem ae_zero_of_test {f : ℝ → ℂ} (hf : Integrable f)
    (h : ∀ φ : ℝ → ℝ, IsTest φ → ∫ x, (φ x : ℂ) * f x = 0) : f =ᵐ[volume] 0 := by
  have := ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
    (fun g hg hgs => by simpa [Complex.real_smul] using h g ⟨hg, hgs⟩)
  filter_upwards [this] with x hx using hx

theorem indicator_one_bound (S : Set ℝ) (y : ℝ) : ‖S.indicator (fun _ => (1 : ℂ)) y‖ ≤ 1 := by
  by_cases hy : y ∈ S <;> simp [hy]

/-- **Product test functions separate `L¹(ℝ²)`.** -/
theorem ae_eq_zero_of_integral_tensor_eq_zero {q : ℝ × ℝ → ℂ} (hq : Integrable q)
    (h : ∀ φ₁ φ₂ : ℝ → ℝ, IsTest φ₁ → IsTest φ₂ →
      ∫ z : ℝ × ℝ, (φ₁ z.1 : ℂ) * (φ₂ z.2 : ℂ) * q z = 0) :
    q =ᵐ[volume] 0 := by
  -- step 1: x-slices against a test function vanish a.e. in y
  have step1 : ∀ φ₁ : ℝ → ℝ, IsTest φ₁ →
      (fun y => ∫ x, (φ₁ x : ℂ) * q (x, y)) =ᵐ[volume] 0 := by
    intro φ₁ h₁
    obtain ⟨C₁, hC₁⟩ := h₁.bound
    refine ae_zero_of_test (integrable_slice_right hq h₁.aesm hC₁) fun φ₂ h₂ => ?_
    obtain ⟨C₂, hC₂⟩ := h₂.bound
    rw [← integral_tensor_eq_right hq h₁.aesm h₂.aesm hC₁ hC₂]
    exact h φ₁ φ₂ h₁ h₂
  -- step 2: y-indicator slices vanish a.e. in x
  have step2 : ∀ S : Set ℝ, MeasurableSet S →
      (fun x => ∫ y, S.indicator (fun _ => (1 : ℂ)) y * q (x, y)) =ᵐ[volume] 0 := by
    intro S hS
    have hSm : AEStronglyMeasurable (S.indicator fun _ => (1 : ℂ)) :=
      (measurable_const.indicator hS).aestronglyMeasurable
    refine ae_zero_of_test (integrable_slice_left hq hSm (indicator_one_bound S)) fun φ₁ h₁ => ?_
    obtain ⟨C₁, hC₁⟩ := h₁.bound
    rw [← integral_tensor_eq_left hq h₁.aesm hSm hC₁ (indicator_one_bound S),
      integral_tensor_eq_right hq h₁.aesm hSm hC₁ (indicator_one_bound S)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [step1 φ₁ h₁] with y hy
    simp only [Pi.zero_apply] at hy ⊢
    rw [hy, mul_zero]
  -- step 3: rectangles
  have step3 : ∀ S T : Set ℝ, MeasurableSet S → MeasurableSet T →
      ∫ z in S ×ˢ T, q z = 0 := by
    intro S T hS hT
    have hSm : AEStronglyMeasurable (S.indicator fun _ => (1 : ℂ)) :=
      (measurable_const.indicator hS).aestronglyMeasurable
    have hTm : AEStronglyMeasurable (T.indicator fun _ => (1 : ℂ)) :=
      (measurable_const.indicator hT).aestronglyMeasurable
    rw [← integral_indicator (hS.prod hT)]
    have : (S ×ˢ T).indicator q = fun z => S.indicator (fun _ => (1 : ℂ)) z.1 *
        T.indicator (fun _ => (1 : ℂ)) z.2 * q z := by
      ext z
      by_cases h1 : z.1 ∈ S <;> by_cases h2 : z.2 ∈ T <;>
        simp [Set.indicator, Set.mem_prod, h1, h2]
    rw [this, integral_tensor_eq_left hq hSm hTm (indicator_one_bound S) (indicator_one_bound T)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [step2 T hT] with x hx
    simp only [Pi.zero_apply] at hx ⊢
    rw [hx, mul_zero]
  have hall : ∫ z, q z = 0 := by
    have := step3 Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
    rwa [Set.univ_prod_univ, Measure.restrict_univ] at this
  -- step 4: Dynkin
  refine hq.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => ?_
  refine MeasurableSpace.induction_on_inter (C := fun t _ => ∫ z in t, q z = 0)
    generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_ s hs
  · simp
  · rintro t ⟨S, hS, T, hT, rfl⟩
    exact step3 S T hS hT
  · intro t htm ht
    have := integral_add_compl htm hq
    rw [ht, zero_add, hall] at this
    exact this
  · intro f hdisj hfm hf
    rw [integral_iUnion hfm hdisj hq.integrableOn]
    simp [hf]

/-! ### Fourier data of test functions -/

theorem IsTest.hasCompactSupport_ofReal {φ : ℝ → ℝ} (h : IsTest φ) :
    HasCompactSupport (fun x => (φ x : ℂ)) :=
  h.2.comp_left Complex.ofReal_zero

theorem IsTest.contDiff_ofReal {φ : ℝ → ℝ} (h : IsTest φ) :
    ContDiff ℝ ∞ (fun x => (φ x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp h.1

theorem IsTest.integrable_ofReal {φ : ℝ → ℝ} (h : IsTest φ) :
    Integrable (fun x => (φ x : ℂ)) :=
  (h.hasCompactSupport_ofReal.toSchwartzMap h.contDiff_ofReal).integrable

theorem IsTest.integrable_fourier {φ : ℝ → ℝ} (h : IsTest φ) :
    Integrable (𝓕 (fun x => (φ x : ℂ))) :=
  (𝓕 (h.hasCompactSupport_ofReal.toSchwartzMap h.contDiff_ofReal)).integrable

theorem IsTest.exists_support_bound {φ : ℝ → ℝ} (h : IsTest φ) :
    ∃ R, ∀ x, R < ‖x‖ → φ x = 0 := by
  obtain ⟨R, hR⟩ := h.2.isCompact.isBounded.subset_closedBall 0
  refine ⟨R, fun x hx => image_eq_zero_of_notMem_tsupport fun hxs => ?_⟩
  have := hR hxs
  rw [Metric.mem_closedBall, dist_zero_right] at this
  linarith

/-! ### Bukhgeim moments and leading-order uniqueness -/

/-- The **Bukhgeim moment** `∫ q(z) e^{2π i a (x - x₀)(y - y₀)} dz`: the pairing of `q` with
the product of the leading parts of Bukhgeim's CGO solutions centred at `z₀` (see
`bukhgeimProduct_eq_chirp`). -/
def bukhgeimMoment (q : ℝ × ℝ → ℂ) (a : ℝ) (z₀ : ℝ × ℝ) : ℂ :=
  ∫ z, q z * chirp a (z.1 - z₀.1) (z.2 - z₀.2)

theorem norm_bukhgeimMoment_le (q : ℝ × ℝ → ℂ) (a : ℝ) (z₀ : ℝ × ℝ) :
    ‖bukhgeimMoment q a z₀‖ ≤ ∫ z, ‖q z‖ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; ext z; rw [norm_mul, norm_chirp, mul_one]

theorem continuous_chirpAvg_uncurry {a : ℝ} (ha : 0 < a) {φ₁ φ₂ : ℝ → ℂ} (h₁ : Continuous φ₁)
    {B : ℝ} (hB : ∀ x, ‖φ₁ x‖ ≤ B) (hF : Integrable (𝓕 φ₂)) :
    Continuous (fun z : ℝ × ℝ => (a : ℂ) * chirpAvg a φ₁ φ₂ z.1 z.2) := by
  simp_rw [chirpAvg_eq ha]
  refine continuous_of_dominated (bound := fun t => B * ‖𝓕 φ₂ t‖) ?_ ?_
    (hF.norm.const_mul B) ?_
  · intro z
    have hpf : Continuous (fun t : ℝ => Complex.exp (((2 * π * t * z.2 : ℝ) : ℂ) * I)) := by
      fun_prop
    exact ((h₁.comp (by fun_prop)).aestronglyMeasurable).mul
      (hpf.aestronglyMeasurable.mul hF.aestronglyMeasurable)
  · intro z
    refine Eventually.of_forall fun s => ?_
    rw [norm_mul, norm_phaseFourier]
    exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  · refine Eventually.of_forall fun s => ?_
    unfold phaseFourier
    fun_prop

/-- Swapping the `z₀`-average of Bukhgeim moments into a chirp average. -/
theorem integral_mul_bukhgeimMoment {q : ℝ × ℝ → ℂ} (hq : Integrable q) {φ₁ φ₂ : ℝ → ℂ}
    (hi₁ : Integrable φ₁) (hi₂ : Integrable φ₂)
    (a : ℝ) :
    ∫ z₀ : ℝ × ℝ, φ₁ z₀.1 * φ₂ z₀.2 * bukhgeimMoment q a z₀ =
      ∫ z, q z * chirpAvg a φ₁ φ₂ z.1 z.2 := by
  have hψ : Integrable (fun z₀ : ℝ × ℝ => φ₁ z₀.1 * φ₂ z₀.2) := by
    rw [Measure.volume_eq_prod]; exact hi₁.mul_prod hi₂
  obtain ⟨F, hF⟩ : ∃ F : ℝ × ℝ → ℝ × ℝ → ℂ, F = fun z₀ z =>
      φ₁ z₀.1 * φ₂ z₀.2 * (q z * chirp a (z.1 - z₀.1) (z.2 - z₀.2)) := ⟨_, rfl⟩
  have hjoint : Integrable (Function.uncurry F)
      ((volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))) := by
    have hprod : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (φ₁ p.1.1 * φ₂ p.1.2) * q p.2)
        ((volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))) := hψ.mul_prod hq
    have hK : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        chirp a (p.2.1 - p.1.1) (p.2.2 - p.1.2)) := by
      unfold chirp; fun_prop
    have h2 := hprod.bdd_mul (c := 1) hK.aestronglyMeasurable
      (Eventually.of_forall fun p => (norm_chirp _ _ _).le)
    refine h2.congr (Eventually.of_forall fun p => ?_)
    rcases p with ⟨z₀, z⟩
    rw [hF]; simp only [Function.uncurry_apply_pair]; ring
  have hL : ∀ z₀ : ℝ × ℝ, φ₁ z₀.1 * φ₂ z₀.2 * bukhgeimMoment q a z₀ = ∫ z, F z₀ z := by
    intro z₀; rw [hF, bukhgeimMoment, integral_const_mul]
  have hR : ∀ z : ℝ × ℝ, q z * chirpAvg a φ₁ φ₂ z.1 z.2 = ∫ z₀, F z₀ z := by
    intro z
    have hz : Integrable (fun z₀ : ℝ × ℝ => φ₁ z₀.1 * φ₂ z₀.2 *
        chirp a (z.1 - z₀.1) (z.2 - z₀.2)) (volume.prod volume) := by
      have hc : Continuous fun z₀ : ℝ × ℝ => chirp a (z.1 - z₀.1) (z.2 - z₀.2) := by
        unfold chirp; fun_prop
      have := hψ.bdd_mul (c := 1) hc.aestronglyMeasurable
        (Eventually.of_forall fun _ => (norm_chirp _ _ _).le)
      rw [Measure.volume_eq_prod] at this
      exact this.congr (Eventually.of_forall fun _ => mul_comm _ _)
    have e1 : ∫ z₀ : ℝ × ℝ, F z₀ z = q z * ∫ z₀ : ℝ × ℝ, φ₁ z₀.1 * φ₂ z₀.2 *
        chirp a (z.1 - z₀.1) (z.2 - z₀.2) := by
      rw [← integral_const_mul, hF]; congr 1; ext z₀; ring
    rw [e1, chirpAvg, Measure.volume_eq_prod, integral_prod _ hz]
  simp_rw [hL, hR]
  exact integral_integral_swap hjoint


/-- **Bukhgeim leading-order uniqueness, quantitative interface.** If the Bukhgeim moments of an
integrable `q` on `ℝ²` are `o(1/a)` as `a → ∞`, locally uniformly in the centre `z₀`, then
`q = 0` a.e. This is the exact statement that the CGO remainder estimates of rung 2 must
feed. -/
theorem ae_eq_zero_of_bukhgeimMoment_isLittleO {q : ℝ × ℝ → ℂ} (hq : Integrable q)
    (h : ∀ R : ℝ, ∃ ε : ℝ → ℝ, Tendsto (fun a => a * ε a) atTop (𝓝 0) ∧
      ∀ᶠ a in atTop, ∀ z₀ : ℝ × ℝ, ‖z₀‖ ≤ R → ‖bukhgeimMoment q a z₀‖ ≤ ε a) :
    q =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_integral_tensor_eq_zero hq fun φ₁ φ₂ t₁ t₂ => ?_
  set Φ₁ : ℝ → ℂ := fun x => (φ₁ x : ℂ)
  set Φ₂ : ℝ → ℂ := fun x => (φ₂ x : ℂ)
  have hc₁ : Continuous Φ₁ := Complex.continuous_ofReal.comp t₁.1.continuous
  have hc₂ : Continuous Φ₂ := Complex.continuous_ofReal.comp t₂.1.continuous
  obtain ⟨B₁, hB₁⟩ := t₁.bound
  obtain ⟨R₁, hR₁⟩ := t₁.exists_support_bound
  obtain ⟨R₂, hR₂⟩ := t₂.exists_support_bound
  obtain ⟨ε, hε, hεb⟩ := h (max R₁ R₂)
  set Iav : ℝ → ℂ := fun a => ∫ z₀ : ℝ × ℝ, Φ₁ z₀.1 * Φ₂ z₀.2 * bukhgeimMoment q a z₀
  have hψ : Integrable (fun z₀ : ℝ × ℝ => Φ₁ z₀.1 * Φ₂ z₀.2) := by
    rw [Measure.volume_eq_prod]; exact t₁.integrable_ofReal.mul_prod t₂.integrable_ofReal
  -- (A) the scaled average tends to zero
  have hA : Tendsto (fun a : ℝ => (a : ℂ) * Iav a) atTop (𝓝 0) := by
    set N : ℝ := ∫ z₀ : ℝ × ℝ, ‖Φ₁ z₀.1 * Φ₂ z₀.2‖
    have hbound : ∀ᶠ a : ℝ in atTop, ‖(a : ℂ) * Iav a‖ ≤ N * (a * ε a) := by
      filter_upwards [hεb, eventually_gt_atTop 0] with a ha hapos
      have hI : ‖Iav a‖ ≤ N * ε a := by
        rw [← integral_mul_const]
        refine norm_integral_le_of_norm_le (hψ.norm.mul_const _) (Eventually.of_forall
          fun z₀ => ?_)
        rw [norm_mul]
        by_cases hz : Φ₁ z₀.1 * Φ₂ z₀.2 = 0
        · rw [hz, norm_zero, zero_mul, zero_mul]
        · refine mul_le_mul_of_nonneg_left (ha z₀ ?_) (norm_nonneg _)
          have h1 : φ₁ z₀.1 ≠ 0 := fun h0 => hz (by simp [Φ₁, h0])
          have h2 : φ₂ z₀.2 ≠ 0 := fun h0 => hz (by simp [Φ₂, h0])
          have e1 : ‖z₀.1‖ ≤ R₁ := not_lt.1 fun hlt => h1 (hR₁ _ hlt)
          have e2 : ‖z₀.2‖ ≤ R₂ := not_lt.1 fun hlt => h2 (hR₂ _ hlt)
          rw [Prod.norm_def]
          exact max_le_max e1 e2
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hapos.le]
      calc a * ‖Iav a‖ ≤ a * (N * ε a) := mul_le_mul_of_nonneg_left hI hapos.le
        _ = N * (a * ε a) := by ring
    refine squeeze_zero_norm' hbound ?_
    simpa using hε.const_mul N
  -- (B) the same average equals a chirp average of `q`, which converges to `∫ q ψ`
  have hB : Tendsto (fun a : ℝ => (a : ℂ) * Iav a) atTop
      (𝓝 (∫ z : ℝ × ℝ, q z * (Φ₁ z.1 * Φ₂ z.2))) := by
    have heq : ∀ a : ℝ, (a : ℂ) * Iav a = ∫ z, q z * ((a : ℂ) * chirpAvg a Φ₁ Φ₂ z.1 z.2) := by
      intro a
      simp only [Iav]
      rw [integral_mul_bukhgeimMoment hq t₁.integrable_ofReal t₂.integrable_ofReal a,
        ← integral_const_mul]
      congr 1; ext z; ring
    simp_rw [heq]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => ‖q z‖ * (B₁ * ∫ t, ‖𝓕 Φ₂ t‖)) ?_ ?_ ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with a ha
      exact hq.aestronglyMeasurable.mul
        (continuous_chirpAvg_uncurry ha hc₁ hB₁ t₂.integrable_fourier).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with a ha
      refine Eventually.of_forall fun z => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_chirpAvg_le ha hB₁ t₂.integrable_fourier z.1 z.2) (norm_nonneg _)
    · exact hq.norm.mul_const _
    · refine Eventually.of_forall fun z => ?_
      exact (tendsto_chirpAvg hc₁ hB₁ hc₂ t₂.integrable_ofReal t₂.integrable_fourier
        z.1 z.2).const_mul (q z)
  have := tendsto_nhds_unique hB hA
  rw [← this]
  congr 1; ext z; ring

/-- **Bukhgeim leading-order uniqueness (exact form).** If all Bukhgeim moments of an integrable
`q` vanish for all centres and all large frequencies, then `q = 0` a.e. -/
theorem ae_eq_zero_of_bukhgeimMoment_eq_zero {q : ℝ × ℝ → ℂ} (hq : Integrable q)
    (h : ∀ᶠ a in atTop, ∀ z₀ : ℝ × ℝ, bukhgeimMoment q a z₀ = 0) :
    q =ᵐ[volume] 0 :=
  ae_eq_zero_of_bukhgeimMoment_isLittleO hq fun _ =>
    ⟨fun _ => 0, by simp, h.mono fun a ha z₀ _ => by rw [ha z₀, norm_zero]⟩

/-! ### Bukhgeim's complex phase -/

/-- Centred complex coordinate `w = (x - x₀) + i (y - y₀)`. -/
def centredZ (z₀ z : ℝ × ℝ) : ℂ := ((z.1 - z₀.1 : ℝ) : ℂ) + ((z.2 - z₀.2 : ℝ) : ℂ) * I

/-- Product of Bukhgeim's leading CGO factors: the holomorphic `e^{τ w²}` times the
antiholomorphic `e^{-τ w̄²}`, `w = z - z₀`. -/
def bukhgeimProduct (τ : ℝ) (z₀ z : ℝ × ℝ) : ℂ :=
  Complex.exp ((τ : ℂ) * centredZ z₀ z ^ 2) *
    Complex.exp (-((τ : ℂ) * (starRingEnd ℂ (centredZ z₀ z)) ^ 2))

/-- `e^{τ w²} e^{-τ w̄²} = e^{4 i τ (x - x₀)(y - y₀)}`, a chirp of rate `a = 2τ/π`. -/
theorem bukhgeimProduct_eq_chirp (τ : ℝ) (z₀ z : ℝ × ℝ) :
    bukhgeimProduct τ z₀ z = chirp (2 * τ / π) (z.1 - z₀.1) (z.2 - z₀.2) := by
  rw [bukhgeimProduct, chirp, ← Complex.exp_add]
  congr 1
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [centredZ, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  field_simp
  ring_nf

/-- The holomorphic Bukhgeim factor `w ↦ e^{τ (w - w₀)²}` is harmonic on `ℂ ≃ ℝ²`. -/
theorem harmonicAt_bukhgeim_holo (τ : ℂ) (w₀ x : ℂ) :
    InnerProductSpace.HarmonicAt (fun w : ℂ => Complex.exp (τ * (w - w₀) ^ 2)) x :=
  (by fun_prop : ContDiff ℂ 2 (fun w : ℂ => Complex.exp (τ * (w - w₀) ^ 2))).contDiffAt.harmonicAt

/-- The antiholomorphic Bukhgeim factor `w ↦ e^{-τ (w̄ - w̄₀)²}` (`τ` real) is harmonic. -/
theorem harmonicAt_bukhgeim_antiholo (τ : ℝ) (w₀ x : ℂ) :
    InnerProductSpace.HarmonicAt
      (fun w : ℂ => Complex.exp (-((τ : ℂ) * (starRingEnd ℂ (w - w₀)) ^ 2))) x := by
  have h : AnalyticAt ℂ (fun w : ℂ => Complex.exp (-((τ : ℂ) * (w - w₀) ^ 2))) x := by fun_prop
  have := h.harmonicAt_conj
  convert this using 1
  ext w
  simp [← Complex.exp_conj, map_neg, map_mul, map_pow]

/-- **Bukhgeim leading-order uniqueness, complex form.** If an integrable `q` on `ℝ² ≅ ℂ` is
orthogonal to every product `e^{τ (z - z₀)²} e^{-τ (z̄ - z̄₀)²}` of a holomorphic and an
antiholomorphic Bukhgeim factor, for all centres `z₀` and all large `τ`, then `q = 0` a.e. -/
theorem ae_eq_zero_of_bukhgeimProduct_orthogonal {q : ℝ × ℝ → ℂ} (hq : Integrable q)
    (h : ∀ᶠ τ : ℝ in atTop, ∀ z₀ : ℝ × ℝ, ∫ z, q z * bukhgeimProduct τ z₀ z = 0) :
    q =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_bukhgeimMoment_eq_zero hq ?_
  have hτ : Tendsto (fun a : ℝ => π / 2 * a) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  filter_upwards [hτ.eventually h] with a ha z₀
  have := ha z₀
  simp_rw [bukhgeimProduct_eq_chirp] at this
  have e : 2 * (π / 2 * a) / π = a := by field_simp
  rw [e] at this
  exact this

/-! ### Remainder interface and stationary-phase headline -/

/-- **Remainder interface.** If `q` is orthogonal to a perturbed Bukhgeim product
`chirp · (1 + ρ)` (the shape of a genuine CGO product `u₁ u₂`), the Bukhgeim moment equals the
remainder pairing. Rung 2 bounds the right side by `o(1/a)`. -/
theorem bukhgeimMoment_eq_neg_remainder {q : ℝ × ℝ → ℂ} (hq : Integrable q) (a : ℝ)
    (z₀ : ℝ × ℝ) {ρ : ℝ × ℝ → ℂ}
    (hρ : Integrable (fun z => q z * chirp a (z.1 - z₀.1) (z.2 - z₀.2) * ρ z))
    (h0 : ∫ z, q z * chirp a (z.1 - z₀.1) (z.2 - z₀.2) * (1 + ρ z) = 0) :
    bukhgeimMoment q a z₀ = -∫ z, q z * chirp a (z.1 - z₀.1) (z.2 - z₀.2) * ρ z := by
  have hK : Integrable (fun z => q z * chirp a (z.1 - z₀.1) (z.2 - z₀.2)) := by
    have hc : Continuous fun z : ℝ × ℝ => chirp a (z.1 - z₀.1) (z.2 - z₀.2) := by
      unfold chirp; fun_prop
    exact (hq.bdd_mul (c := 1) hc.aestronglyMeasurable
      (Eventually.of_forall fun _ => (norm_chirp _ _ _).le)).congr
      (Eventually.of_forall fun _ => mul_comm _ _)
  simp_rw [mul_add, mul_one] at h0
  rw [integral_add hK hρ] at h0
  rw [bukhgeimMoment, eq_neg_iff_add_eq_zero, h0]

/-- **2D stationary phase for the Bukhgeim phase (product form).** For `φ₁` continuous,
bounded and integrable and `φ₂` continuous, integrable with integrable Fourier transform,
`a ∫_{ℝ²} φ₁(x) φ₂(y) e^{2π i a x y} → φ₁(0) φ₂(0)` as `a → ∞`. -/
theorem tendsto_stationary_phase {φ₁ φ₂ : ℝ → ℂ} (h₁ : Continuous φ₁) {B : ℝ}
    (hB : ∀ x, ‖φ₁ x‖ ≤ B) (hi₁ : Integrable φ₁) (h₂ : Continuous φ₂) (hi₂ : Integrable φ₂)
    (hF : Integrable (𝓕 φ₂)) :
    Tendsto (fun a : ℝ => (a : ℂ) * ∫ z : ℝ × ℝ, φ₁ z.1 * φ₂ z.2 * chirp a z.1 z.2) atTop
      (𝓝 (φ₁ 0 * φ₂ 0)) := by
  have e : ∀ a : ℝ, ∫ z : ℝ × ℝ, φ₁ z.1 * φ₂ z.2 * chirp a z.1 z.2 = chirpAvg a φ₁ φ₂ 0 0 := by
    intro a
    have hψ : Integrable (fun z₀ : ℝ × ℝ => φ₁ z₀.1 * φ₂ z₀.2) (volume.prod volume) :=
      hi₁.mul_prod hi₂
    have hc : Continuous fun z : ℝ × ℝ => chirp a z.1 z.2 := by unfold chirp; fun_prop
    have hz : Integrable (fun z : ℝ × ℝ => φ₁ z.1 * φ₂ z.2 * chirp a z.1 z.2)
        (volume.prod volume) :=
      (hψ.bdd_mul (c := 1) hc.aestronglyMeasurable
        (Eventually.of_forall fun _ => (norm_chirp _ _ _).le)).congr
        (Eventually.of_forall fun _ => mul_comm _ _)
    rw [Measure.volume_eq_prod, integral_prod _ hz, chirpAvg]
    refine integral_congr_ae (Eventually.of_forall fun x₀ =>
      integral_congr_ae (Eventually.of_forall fun y₀ => ?_))
    change φ₁ x₀ * φ₂ y₀ * chirp a x₀ y₀ = φ₁ x₀ * φ₂ y₀ * chirp a (0 - x₀) (0 - y₀)
    rw [zero_sub, zero_sub, chirp_neg_neg]
  simp_rw [e]
  exact tendsto_chirpAvg h₁ hB h₂ hi₂ hF 0 0

end MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D

end
