/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LpPotentialCalderonUniqueness3D
public import MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Kelvin transport of `L^{3/2}` potentials and very weak solutions in 3D (AH105a, part 2)

`K = kelvin p 1` is the unit inversion at the pole `p`. Solutions and tests transform by
`kel p f y = ‖y - p‖⁻¹ f (K y)`, potentials by `kelPot p q y = ‖y - p‖⁻⁴ q (K y)`.

## Main results

* `eLpNorm_kelPot`: `‖kelPot p q‖_{3/2} = ‖q‖_{3/2}` exactly (`4 · 3/2 = 6`, the Jacobian exponent),
  so `L^{3/2}` is the scale-invariant class; `eLpNorm_kel`: `‖kel p u‖₆ = ‖u‖₆` (`1 · 6 = 6`).
* `isTest_kel`: a test function vanishing near `p` is carried to one vanishing near `p`.
* `setIntegral_kel`: `∫_S u (-Δφ + q φ) = ∫_{K⁻¹ S} kel u (-Δ (kel φ) + kelPot q · kel φ)`.
* The same for an affine isometry `z ↦ A z + b` (`rig`).

`abs_det_inversion_fderiv`, `inversion_image_compl` and `laplacian_kel` are adapted from
`SphericalKelvinCarleman3D` / `SphericalKelvinNonStationaryPhase3D` (AH80, #1200 stack), which are
not on this base; the Laplacian covariance itself is `laplacian_kelvin` of AH80.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal Laplacian InnerProductSpace
open MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D
open MathlibExt.Analysis.Scattering.LpPotentialCalderon3D
open MathlibExt.Analysis.Scattering.LpPotentialCalderonUniqueness3D
open MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D
  (kelvin kAmp kelvin_sub norm_kelvin_sub kelvin_ne kelvin_kelvin contDiffAt_kAmp contDiffAt_kelvin
    laplacian_kelvin)

namespace MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D

/-! ### Change of variables through the unit inversion -/

section ChangeOfVariables

variable (p : R3)

theorem kelvin_one_eq_inversion : kelvin p 1 = EuclideanGeometry.inversion p 1 := by
  funext x
  simp [EuclideanGeometry.inversion, kelvin, dist_eq_norm, add_comm]

theorem kelvin_self : kelvin p 1 p = p := by simp [kelvin]

theorem norm_kelvin_one (y : R3) : ‖kelvin p 1 y - p‖ = ‖y - p‖⁻¹ := by
  by_cases hy : y = p
  · subst hy; rw [kelvin_self]; simp
  · rw [norm_kelvin_sub hy, one_pow, one_div]

theorem kelvin_one_kelvin_one (y : R3) : kelvin p 1 (kelvin p 1 y) = y := by
  by_cases hy : y = p
  · subst hy; rw [kelvin_self, kelvin_self]
  · exact kelvin_kelvin one_ne_zero hy

theorem abs_det_inversion_fderiv {y : R3} (hy : y ≠ p) :
    |((1 / dist y p) ^ 2 • ((ℝ ∙ (y - p))ᗮ.reflection : R3 →L[ℝ] R3)).det| =
      (‖y - p‖ ^ 6)⁻¹ := by
  have h1 : 0 < ‖y - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
    finrank_euclideanSpace_fin]
  erw [Submodule.det_reflection]
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, dist_eq_norm]
  rw [abs_of_nonneg (by positivity)]
  field_simp

theorem inversion_image_compl : EuclideanGeometry.inversion p 1 '' {p}ᶜ = {p}ᶜ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact fun h => hx ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 h)
  · intro hy
    exact ⟨EuclideanGeometry.inversion p 1 y,
      fun h => hy ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 h),
      EuclideanGeometry.inversion_inversion p one_ne_zero y⟩

theorem compl_singleton_ae : ({p}ᶜ : Set R3) =ᵐ[volume] (Set.univ : Set R3) :=
  ae_eq_univ.2 (by rw [compl_compl]; exact measure_singleton p)

theorem ae_ne : ∀ᵐ y ∂(volume : Measure R3), y ≠ p := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton p)] with y hy
  simpa using hy

theorem hasFDerivWithinAt_inversion : ∀ x ∈ ({p}ᶜ : Set R3),
    HasFDerivWithinAt (EuclideanGeometry.inversion p (1 : ℝ))
      ((1 / dist x p) ^ 2 • ((ℝ ∙ (x - p))ᗮ.reflection : R3 →L[ℝ] R3)) {p}ᶜ x := fun _ hx =>
  (EuclideanGeometry.hasFDerivAt_inversion (R := (1 : ℝ)) hx).hasFDerivWithinAt

theorem injOn_inversion : Set.InjOn (EuclideanGeometry.inversion p (1 : ℝ)) {p}ᶜ :=
  (EuclideanGeometry.inversion_involutive p one_ne_zero).injective.injOn

/-- `∫ g = ∫ ‖y - p‖⁻⁶ g(K y)`. -/
theorem integral_kelvin_one (g : R3 → ℂ) :
    ∫ x, g x = ∫ y, ((‖y - p‖ ^ 6)⁻¹ : ℝ) • g (kelvin p 1 y) := by
  have hcompl : ∀ f : R3 → ℂ, ∫ x in ({p}ᶜ : Set R3), f x = ∫ x, f x := fun f => by
    rw [setIntegral_congr_set (compl_singleton_ae p), setIntegral_univ]
  rw [← hcompl, ← inversion_image_compl p,
    integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_singleton p).compl
      (hasFDerivWithinAt_inversion p) (injOn_inversion p), ← hcompl]
  refine setIntegral_congr_fun (measurableSet_singleton p).compl fun y hy => ?_
  simp only [kelvin_one_eq_inversion]
  rw [abs_det_inversion_fderiv p hy]

/-- `∫⁻ g = ∫⁻ ‖y - p‖⁻⁶ g(K y)`. -/
theorem lintegral_kelvin_one (g : R3 → ℝ≥0∞) :
    ∫⁻ x, g x = ∫⁻ y, ENNReal.ofReal (‖y - p‖ ^ 6)⁻¹ * g (kelvin p 1 y) := by
  have hcompl : ∀ f : R3 → ℝ≥0∞, ∫⁻ x in ({p}ᶜ : Set R3), f x = ∫⁻ x, f x := fun f => by
    rw [setLIntegral_congr (compl_singleton_ae p), setLIntegral_univ]
  rw [← hcompl, ← inversion_image_compl p,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_singleton p).compl
      (hasFDerivWithinAt_inversion p) (injOn_inversion p), ← hcompl]
  refine setLIntegral_congr_fun (measurableSet_singleton p).compl fun y hy => ?_
  simp only [kelvin_one_eq_inversion]
  rw [abs_det_inversion_fderiv p hy]

theorem measurable_kelvin : Measurable (kelvin p 1) := by
  unfold kelvin
  exact measurable_const.add ((measurable_const.div
    ((measurable_id.sub_const p).norm.pow_const 2)).smul (measurable_id.sub_const p))

theorem quasiMeasurePreserving_kelvin :
    QuasiMeasurePreserving (kelvin p 1) volume volume := by
  refine ⟨(measurable_kelvin p).aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply (measurable_kelvin p) hs]
  have h := lintegral_kelvin_one p (s.indicator 1)
  rw [lintegral_indicator_one hs, h0] at h
  have hm : Measurable fun y => ENNReal.ofReal (‖y - p‖ ^ 6)⁻¹ *
      s.indicator (1 : R3 → ℝ≥0∞) (kelvin p 1 y) :=
    (((measurable_id.sub_const p).norm.pow_const 6).inv.ennreal_ofReal).mul
      ((measurable_one.indicator hs).comp (measurable_kelvin p))
  have h1 := (lintegral_eq_zero_iff hm).1 h.symm
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [h1, ae_ne p] with y hy hne hmem
  have hpos : 0 < ‖y - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  rw [indicator_of_mem (show kelvin p 1 y ∈ s from hmem), Pi.one_apply, mul_one] at hy
  exact (ENNReal.ofReal_pos.2 (by positivity)).ne' hy

end ChangeOfVariables

/-! ### Weighted composition and `L^p` norms -/

section Norms

variable (p : R3)

/-- `‖y - p‖⁻ᵏ f(K y)`. -/
def kelW (k : ℕ) (f : R3 → ℂ) (y : R3) : ℂ := ((kAmp p y ^ k : ℝ) : ℂ) * f (kelvin p 1 y)

/-- Kelvin transform of solutions and tests: `‖y - p‖⁻¹ f(K y)`. -/
abbrev kel (f : R3 → ℂ) : R3 → ℂ := kelW p 1 f

/-- Kelvin transform of potentials: `‖y - p‖⁻⁴ q(K y)`. -/
abbrev kelPot (q : R3 → ℂ) : R3 → ℂ := kelW p 4 q

theorem kAmp_nonneg (y : R3) : 0 ≤ kAmp p y := inv_nonneg.2 (norm_nonneg _)

theorem kAmp_pos {y : R3} (hy : y ≠ p) : 0 < kAmp p y :=
  inv_pos.2 (norm_pos_iff.2 (sub_ne_zero.2 hy))

theorem kAmp_mul_kAmp_kelvin {y : R3} (hy : y ≠ p) : kAmp p y * kAmp p (kelvin p 1 y) = 1 := by
  rw [kAmp, kAmp, norm_kelvin_one, inv_inv]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hy))

/-- The Kelvin transform is an involution off the pole. -/
theorem kelW_kelW (k : ℕ) (f : R3 → ℂ) {y : R3} (hy : y ≠ p) :
    kelW p k (kelW p k f) y = f y := by
  simp only [kelW, kelvin_one_kelvin_one]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← mul_pow, kAmp_mul_kAmp_kelvin p hy, one_pow,
    Complex.ofReal_one, one_mul]

theorem aestronglyMeasurable_kelW (k : ℕ) {f : R3 → ℂ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (kelW p k f) volume := by
  have h1 : Measurable fun y => ((kAmp p y ^ k : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp ((measurable_id.sub_const p).norm.inv.pow_const k)
  exact h1.aestronglyMeasurable.mul
    (hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_kelvin p))

/-- **Exact `L^P` isometry** of `f ↦ ‖y - p‖⁻ᵏ f(K y)` when `k P = 6`. -/
theorem eLpNorm_kelW {k : ℕ} {P : ℝ≥0∞} (hP0 : P ≠ 0) (hPt : P ≠ ∞) (hk : (k : ℝ) * P.toReal = 6)
    {f : R3 → ℂ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (kelW p k f) P volume = eLpNorm f P volume := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hP0 hPt (aestronglyMeasurable_kelW p k hf),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hP0 hPt hf,
    lintegral_kelvin_one p (fun x => ‖f x‖ₑ ^ P.toReal)]
  congr 1
  refine lintegral_congr fun y => ?_
  rw [kelW, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg]
  congr 1
  have h0 := kAmp_nonneg p y
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 k),
    ENNReal.ofReal_rpow_of_nonneg (pow_nonneg h0 k) ENNReal.toReal_nonneg, ← Real.rpow_natCast,
    ← Real.rpow_mul h0, hk, kAmp, ← inv_pow]
  norm_cast

/-- `‖kelPot p q‖_{3/2} = ‖q‖_{3/2}`. -/
theorem eLpNorm_kelPot {q : R3 → ℂ} (hq : AEStronglyMeasurable q volume) :
    eLpNorm (kelPot p q) (3 / 2) volume = eLpNorm q (3 / 2) volume :=
  eLpNorm_kelW p (by norm_num) (ENNReal.div_ne_top (by simp) (by simp)) (by norm_num) hq

/-- `‖kel p u‖₆ = ‖u‖₆`. -/
theorem eLpNorm_kel {u : R3 → ℂ} (hu : AEStronglyMeasurable u volume) :
    eLpNorm (kel p u) 6 volume = eLpNorm u 6 volume :=
  eLpNorm_kelW p (by norm_num) (by norm_num) (by norm_num) hu

theorem memLp_kelPot {q : R3 → ℂ} (hq : MemLp q (3 / 2) volume) :
    MemLp (kelPot p q) (3 / 2) volume :=
  (eLpNorm_kelPot p hq.aestronglyMeasurable).trans_lt hq.eLpNorm_lt_top

theorem memLp_kel {u : R3 → ℂ} (hu : MemLp u 6 volume) : MemLp (kel p u) 6 volume :=
  (eLpNorm_kel p hu.aestronglyMeasurable).trans_lt hu.eLpNorm_lt_top

end Norms

/-! ### Tests and the Laplacian -/

section Tests

variable (p : R3)

theorem kel_zero_near {φ : R3 → ℂ} (hφ : IsTest φ) : ∀ᶠ y in 𝓝 p, kel p φ y = 0 := by
  obtain ⟨r, hr⟩ := hφ.2.isCompact.isBounded.subset_closedBall p
  have hr1 : 0 < |r| + 1 := by positivity
  filter_upwards [Metric.ball_mem_nhds p (inv_pos.2 hr1)] with y hy
  by_cases hyp : y = p
  · subst hyp; simp [kelW, kAmp]
  have hy0 : 0 < ‖y - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hyp)
  have h1 : kelvin p 1 y ∉ tsupport φ := fun h => by
    have h2 := hr h
    rw [Metric.mem_closedBall, dist_eq_norm, norm_kelvin_one] at h2
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have h3 := (lt_inv_comm₀ hy0 hr1).1 hy
    linarith [le_abs_self r]
  simp only [kelW, image_eq_zero_of_notMem_tsupport h1, mul_zero]

/-- A test function vanishing near the pole is carried to a test function. -/
theorem isTest_kel {φ : R3 → ℂ} (hφ : IsTest φ) (h0 : ∀ᶠ y in 𝓝 p, φ y = 0) :
    IsTest (kel p φ) := by
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y = p
    · subst hy
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (kel_zero_near y hφ)
    · have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => ((kAmp p y ^ 1 : ℝ) : ℂ)) y :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp y ((contDiffAt_kAmp hy).pow 1)
      exact h1.mul (hφ.1.contDiffAt.comp y (contDiffAt_kelvin 1 hy))
  · obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h0
    refine HasCompactSupport.intro (isCompact_closedBall p ε⁻¹) fun y hy => ?_
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
    have hK : φ (kelvin p 1 y) = 0 := by
      refine hb ?_
      rw [dist_eq_norm, norm_kelvin_one]
      exact inv_lt_of_inv_lt₀ hε hy
    simp only [kelW, hK, mul_zero]

/-- `Δ (kel p W)(y) = ‖y - p‖⁻⁵ (ΔW)(K y)`. -/
theorem laplacian_kel {y : R3} (hy : y ≠ p) {W : R3 → ℂ}
    (hW : ContDiffAt ℝ 2 W (kelvin p 1 y)) :
    Δ (kel p W) y = ((kAmp p y ^ 5 : ℝ) : ℂ) * Δ W (kelvin p 1 y) := by
  have hdef : kel p W = fun y => ((kAmp p y : ℝ) : ℂ) * W (kelvin p 1 y) := by
    funext z; simp only [kelW, pow_one]
  rw [hdef]
  set f : R3 → ℂ := fun y => ((kAmp p y : ℝ) : ℂ) * W (kelvin p 1 y) with hf_def
  have hf : ContDiffAt ℝ 2 f y :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp y (contDiffAt_kAmp hy)).mul
      (hW.comp y (contDiffAt_kelvin 1 hy))
  have key : ∀ l : ℂ →L[ℝ] ℝ, (∀ (a : ℝ) (z : ℂ), l ((a : ℂ) * z) = a * l z) →
      l (Δ f y) = kAmp p y ^ 5 * l (Δ W (kelvin p 1 y)) := by
    intro l hl
    have h1 := hf.laplacian_CLM_comp_left (l := l)
    have h2 := hW.laplacian_CLM_comp_left (l := l)
    simp only [Function.comp_def] at h1 h2
    have hcomp : (fun y => l (f y)) = fun y => kAmp p y * (fun z => l (W z)) (kelvin p 1 y) :=
      funext fun y => hl _ _
    rw [← h1, hcomp, laplacian_kelvin (u := fun z => l (W z)) 1 hy
      (l.contDiff.contDiffAt.comp _ hW), h2, one_pow, one_mul]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul]; exact key Complex.reCLM fun a z => by simp
  · rw [Complex.im_ofReal_mul]; exact key Complex.imCLM fun a z => by simp

/-- **Kelvin invariance of the very weak pairing** over any measurable set. -/
theorem setIntegral_kel {S : Set R3} (hS : MeasurableSet S) (u q : R3 → ℂ) {φ : R3 → ℂ}
    (hφ : ContDiff ℝ 2 φ) :
    ∫ x in S, u x * (-Δ φ x + q x * φ x) =
      ∫ y in kelvin p 1 ⁻¹' S, kel p u y * (-Δ (kel p φ) y + kelPot p q y * kel p φ y) := by
  rw [← integral_indicator hS, ← integral_indicator (measurable_kelvin p hS),
    integral_kelvin_one p]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne p] with y hy
  by_cases hyS : kelvin p 1 y ∈ S
  · rw [indicator_of_mem hyS, indicator_of_mem (show y ∈ kelvin p 1 ⁻¹' S from hyS),
      laplacian_kel p hy hφ.contDiffAt]
    simp only [kelW, Complex.real_smul]
    have : (‖y - p‖ ^ 6)⁻¹ = kAmp p y ^ 6 := by rw [kAmp, inv_pow]
    rw [this]; push_cast; ring
  · rw [indicator_of_notMem hyS, indicator_of_notMem (show y ∉ kelvin p 1 ⁻¹' S from hyS),
      smul_zero]

end Tests

/-! ### Affine isometries -/

section Rigid

variable (A : R3 ≃ₗᵢ[ℝ] R3) (b : R3)

/-- The affine isometry `z ↦ A z + b`. -/
def rigHomeo : R3 ≃ₜ R3 := A.toHomeomorph.trans (Homeomorph.addRight b)

theorem rigHomeo_apply (z : R3) : rigHomeo A b z = A z + b := rfl

theorem rigHomeo_symm_apply (y : R3) : (rigHomeo A b).symm y = A.symm (y - b) := by
  rw [Homeomorph.symm_apply_eq, rigHomeo_apply, LinearIsometryEquiv.apply_symm_apply,
    sub_add_cancel]

theorem measurePreserving_rig : MeasurePreserving (rigHomeo A b) volume volume :=
  (measurePreserving_add_right volume b).comp A.measurePreserving

theorem measurePreserving_rig_symm : MeasurePreserving (rigHomeo A b).symm volume volume :=
  (measurePreserving_rig A b).symm (rigHomeo A b).toMeasurableEquiv

theorem laplacian_rig {φ : R3 → ℂ} (hφ : ContDiff ℝ 2 φ) (z : R3) :
    Δ (fun y => φ (rigHomeo A b y)) z = Δ φ (rigHomeo A b z) := by
  have h2 : ContDiff ℝ 2 (fun y => φ (y + b)) := hφ.comp (contDiff_id.add contDiff_const)
  have h1 : (fun y => φ (rigHomeo A b y)) = (fun y => φ (y + b)) ∘ A := rfl
  rw [h1, laplacian_comp_isometry A h2 z,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e3,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e3]
  simp only [iteratedFDeriv_comp_add_right]
  rfl

theorem isTest_rig {φ : R3 → ℂ} (hφ : IsTest φ) : IsTest (fun z => φ (rigHomeo A b z)) :=
  ⟨hφ.1.comp (A.contDiff.add contDiff_const), hφ.2.comp_homeomorph (rigHomeo A b)⟩

theorem isTest_rig_symm {φ : R3 → ℂ} (hφ : IsTest φ) :
    IsTest (fun y => φ ((rigHomeo A b).symm y)) := by
  refine ⟨?_, hφ.2.comp_homeomorph (rigHomeo A b).symm⟩
  have : (fun y => φ ((rigHomeo A b).symm y)) = fun y => φ (A.symm (y - b)) :=
    funext fun y => by rw [rigHomeo_symm_apply]
  rw [this]
  exact hφ.1.comp (A.symm.contDiff.comp (contDiff_id.sub contDiff_const))

/-- Rigid invariance of the very weak pairing. -/
theorem setIntegral_rig {S : Set R3} (hS : MeasurableSet S) (u q : R3 → ℂ) {φ : R3 → ℂ}
    (hφ : ContDiff ℝ 2 φ) :
    ∫ x in S, u x * (-Δ φ x + q x * φ x) =
      ∫ z in rigHomeo A b ⁻¹' S, u (rigHomeo A b z) *
        (-Δ (fun y => φ (rigHomeo A b y)) z + q (rigHomeo A b z) * φ (rigHomeo A b z)) := by
  rw [← (measurePreserving_rig A b).setIntegral_preimage_emb
    (rigHomeo A b).measurableEmbedding]
  refine setIntegral_congr_fun ((rigHomeo A b).measurable hS) fun z _ => ?_
  simp only [laplacian_rig A b hφ]

end Rigid

end MathlibExt.Analysis.Scattering.SphericalKelvinLpTransport3D

end
