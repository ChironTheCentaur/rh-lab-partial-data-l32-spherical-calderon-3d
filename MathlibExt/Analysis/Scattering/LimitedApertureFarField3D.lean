/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D
public import MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D

/-!
# Limited-aperture far-field data: caps of `S²` determine everything (3D)

Measured far-field data `A(ω; θ)` are often known only for observation directions `ω` in an open
cap `C₁ ⊆ S²` and incident directions `θ` in an open cap `C₂ ⊆ S²`. This file proves that such
data determine `A` on all of `S² × S²`, hence (passive bounded contrasts) the contrast itself.

The mechanism is analyticity along great circles. For a continuous linear functional `Λ` on
`L²(X)` (`X` bounded), `v ↦ Λ(e^{ik⟨·,v⟩})` is `∫_X g(y) e^{ik⟨y,v⟩} dy` for some `g ∈ L¹(X)`
(Riesz). Along a great circle `t ↦ cos t • p + sin t • w` this extends to an entire function of
`t ∈ ℂ` (`circleFun`), so if it vanishes on an arc it vanishes on the whole circle; every point of
`S²` lies on a great circle through any given point (`exists_greatCircle`).

The far-field pattern of a non-resonant `η ∈ L^∞(X)` has this form in each variable separately:
`A(ω; θ) = (k²/4π) ⟨e^{-ik⟨·,ω⟩}, η U₀ e^{ik⟨·,θ⟩}⟩` with `U₀` the bounded total-field operator
(`farFieldData_eq_pairCLM`), linear in the plane wave in `ω` and in `θ`.

## Main results

* `eq_zero_on_sphere_of_cap_integral`: an integral `∫ g(y) e^{ic⟨y,v⟩} dμ`, `g ∈ L¹(μ)`, `μ`
  carried by a ball, that vanishes for unit `v` in a cap vanishes for every unit `v`.
* `clm_planeWave_eq_zero_of_cap`: the same for `v ↦ Λ(planeWaveL2 k v)`, `Λ ∈ L²(X)*`.
* `farFieldData_eq_of_caps`: two non-resonant bounded contrasts whose far fields agree for
  `ω ∈ C₁`, `θ ∈ C₂` (open caps) have equal far fields on all of `S² × S²`.
* `limitedAperture_uniqueness_of_passive`: **two passive `η₁, η₂ ∈ L^∞(X)` with equal far fields
  for `ω ∈ C₁`, `θ ∈ C₂` at one `k > 0` are equal.**
## Scope

Known mathematics (the far-field pattern is analytic on `S²` in each variable: Colton–Kress,
*Inverse Acoustic and Electromagnetic Scattering Theory*). The continuation from a cap is
severely ill-posed; nothing here is quantitative. No novelty claimed. A data-only reconstruction
map that reads only the cap values (Taylor continuation along great circles composed with
`NovikovDataOnlyReconstruction3D.dataReconstruction`) is the next rung.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.LimitedApertureFarField3D

open MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
open MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D
open MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D
open MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D
open MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D

/-! ### Section 1: the exponential kernel along a complexified great circle -/

section Kernel

/-- `z ↦ exp(i c (cos z · a + sin z · b))`, the plane-wave kernel along the complexified great
circle `z ↦ cos z • p + sin z • w`, with `a = ⟨y, p⟩`, `b = ⟨y, w⟩`. -/
def circleKernel (c a b : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * (c : ℂ) * (Complex.cos z * (a : ℂ) + Complex.sin z * (b : ℂ)))

theorem norm_exp_le_exp_norm (w : ℂ) : ‖Complex.exp w‖ ≤ Real.exp ‖w‖ := by
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr (Complex.re_le_norm w)

theorem norm_cos_le_exp (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp ‖z‖ := by
  have h2 : Complex.cos z = (Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)) / 2 := by
    rw [← Complex.two_cos]; ring
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp ‖z‖ :=
    (norm_exp_le_exp_norm _).trans (by rw [norm_mul, Complex.norm_I, mul_one])
  have h1' : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp ‖z‖ :=
    (norm_exp_le_exp_norm _).trans (by rw [norm_mul, Complex.norm_I, mul_one, norm_neg])
  rw [h2, norm_div, Complex.norm_two]
  have := norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))
  linarith

theorem norm_sin_le_exp (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp ‖z‖ := by
  have h2 : Complex.sin z =
      (Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2 := by
    rw [← Complex.two_sin]; ring
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp ‖z‖ :=
    (norm_exp_le_exp_norm _).trans (by rw [norm_mul, Complex.norm_I, mul_one])
  have h1' : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp ‖z‖ :=
    (norm_exp_le_exp_norm _).trans (by rw [norm_mul, Complex.norm_I, mul_one, norm_neg])
  rw [h2, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  have := norm_sub_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))
  linarith

/-- The exponent of `circleKernel` is bounded by `|c| (|a| + |b|) e^{‖z‖}`. -/
theorem norm_circleExponent_le (c a b : ℝ) (z : ℂ) :
    ‖Complex.I * (c : ℂ) * (Complex.cos z * (a : ℂ) + Complex.sin z * (b : ℂ))‖ ≤
      |c| * ((|a| + |b|) * Real.exp ‖z‖) := by
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have h1 := mul_le_mul_of_nonneg_right (norm_cos_le_exp z) (abs_nonneg a)
  have h2 := mul_le_mul_of_nonneg_right (norm_sin_le_exp z) (abs_nonneg b)
  nlinarith

theorem norm_circleKernel_le (c a b : ℝ) (z : ℂ) :
    ‖circleKernel c a b z‖ ≤ Real.exp (|c| * ((|a| + |b|) * Real.exp ‖z‖)) :=
  (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (norm_circleExponent_le c a b z))

theorem hasDerivAt_circleKernel (c a b : ℝ) (z : ℂ) :
    HasDerivAt (circleKernel c a b)
      (Complex.I * (c : ℂ) * (-Complex.sin z * (a : ℂ) + Complex.cos z * (b : ℂ)) *
        circleKernel c a b z) z := by
  unfold circleKernel
  have h0 : HasDerivAt (fun w : ℂ => Complex.cos w * (a : ℂ) + Complex.sin w * (b : ℂ))
      (-Complex.sin z * (a : ℂ) + Complex.cos z * (b : ℂ)) z :=
    ((Complex.hasDerivAt_cos z).mul_const (a : ℂ)).add
      ((Complex.hasDerivAt_sin z).mul_const (b : ℂ))
  have h1 := (h0.const_mul (Complex.I * (c : ℂ))).cexp
  convert h1 using 1
  ring

theorem continuous_circleKernel_inner (c : ℝ) (p w : R3) (z : ℂ) :
    Continuous fun y : R3 => circleKernel c ⟪y, p⟫ ⟪y, w⟫ z := by
  unfold circleKernel
  fun_prop

/-- On the real circle the kernel is the plane wave in direction `cos t • p + sin t • w`. -/
theorem circleKernel_ofReal (c : ℝ) (y p w : R3) (t : ℝ) :
    circleKernel c ⟪y, p⟫ ⟪y, w⟫ (t : ℂ) =
      Complex.exp (Complex.I * (c : ℂ) * ((⟪y, Real.cos t • p + Real.sin t • w⟫ : ℝ) : ℂ)) := by
  unfold circleKernel
  congr 1
  rw [inner_add_right, inner_smul_right, inner_smul_right, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  push_cast
  ring

end Kernel

/-! ### Section 2: the integral along a complexified great circle is entire -/

section CircleFun

variable {μ : Measure R3}

/-- `z ↦ ∫ g(y) exp(i c (cos z ⟨y,p⟩ + sin z ⟨y,w⟩)) dμ(y)`. -/
def circleFun (μ : Measure R3) (g : R3 → ℂ) (c : ℝ) (p w : R3) (z : ℂ) : ℂ :=
  ∫ y, g y * circleKernel c ⟪y, p⟫ ⟪y, w⟫ z ∂μ

theorem circleFun_ofReal (g : R3 → ℂ) (c : ℝ) (p w : R3) (t : ℝ) :
    circleFun μ g c p w (t : ℂ) =
      ∫ y, g y * Complex.exp (Complex.I * (c : ℂ) *
        ((⟪y, Real.cos t • p + Real.sin t • w⟫ : ℝ) : ℂ)) ∂μ := by
  unfold circleFun
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [circleKernel_ofReal]

theorem differentiable_circleFun {g : R3 → ℂ} (hg : Integrable g μ) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ᵐ y ∂μ, ‖y‖ ≤ R) (c : ℝ) {p w : R3} (hp : ‖p‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    Differentiable ℂ (circleFun μ g c p w) := by
  intro z₀
  set F : ℂ → R3 → ℂ := fun z y => g y * circleKernel c ⟪y, p⟫ ⟪y, w⟫ z with hFdef
  set F' : ℂ → R3 → ℂ := fun z y => g y *
    (Complex.I * (c : ℂ) * (-Complex.sin z * (⟪y, p⟫ : ℂ) + Complex.cos z * (⟪y, w⟫ : ℂ)) *
      circleKernel c ⟪y, p⟫ ⟪y, w⟫ z) with hF'def
  set E : ℝ := Real.exp (‖z₀‖ + 1) with hEdef
  set B : ℝ := Real.exp (|c| * ((R + R) * E)) with hBdef
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hinner : ∀ y : R3, ‖y‖ ≤ R → ∀ v : R3, ‖v‖ ≤ 1 → |⟪y, v⟫| ≤ R := fun y hy v hv =>
    (abs_real_inner_le_norm y v).trans
      (by nlinarith [norm_nonneg y, norm_nonneg v])
  have hzball : ∀ z ∈ ball z₀ 1, Real.exp ‖z‖ ≤ E := by
    intro z hz
    refine Real.exp_le_exp.mpr ?_
    have h1 : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
    calc ‖z‖ = ‖z₀ + (z - z₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le _ _
      _ ≤ ‖z₀‖ + 1 := by linarith
  have hkern : ∀ y : R3, ‖y‖ ≤ R → ∀ z ∈ ball z₀ 1,
      ‖circleKernel c ⟪y, p⟫ ⟪y, w⟫ z‖ ≤ B := by
    intro y hy z hz
    refine (norm_circleKernel_le c _ _ z).trans (Real.exp_le_exp.mpr ?_)
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    exact mul_le_mul (add_le_add (hinner y hy p hp) (hinner y hy w hw)) (hzball z hz)
      (Real.exp_pos _).le (by linarith)
  have hFmeas : ∀ z, AEStronglyMeasurable (F z) μ := fun z =>
    hg.1.mul (continuous_circleKernel_inner c p w z).aestronglyMeasurable
  have hFint : Integrable (F z₀) μ := by
    refine (hg.norm.mul_const B).mono' (hFmeas z₀) ?_
    filter_upwards [hsupp] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hkern y hy z₀ (mem_ball_self one_pos)) (norm_nonneg _)
  have hF'meas : AEStronglyMeasurable (F' z₀) μ := by
    refine hg.1.mul (Continuous.aestronglyMeasurable ?_)
    exact (continuous_const.mul (by fun_prop)).mul (continuous_circleKernel_inner c p w z₀)
  have hbound : ∀ᵐ y ∂μ, ∀ z ∈ ball z₀ 1, ‖F' z y‖ ≤ ‖g y‖ * (|c| * ((R + R) * E) * B) := by
    filter_upwards [hsupp] with y hy z hz
    change ‖g y * (Complex.I * (c : ℂ) *
      (-Complex.sin z * (⟪y, p⟫ : ℂ) + Complex.cos z * (⟪y, w⟫ : ℂ)) *
        circleKernel c ⟪y, p⟫ ⟪y, w⟫ z)‖ ≤ _
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [norm_mul]
    refine mul_le_mul ?_ (hkern y hy z hz) (norm_nonneg _) (by positivity)
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have ha := hinner y hy p hp
    have hb := hinner y hy w hw
    have hs := (norm_sin_le_exp z).trans (hzball z hz)
    have hc := (norm_cos_le_exp z).trans (hzball z hz)
    nlinarith [norm_nonneg (Complex.sin z), norm_nonneg (Complex.cos z), abs_nonneg ⟪y, p⟫,
      abs_nonneg ⟪y, w⟫]
  have hbint : Integrable (fun y => ‖g y‖ * (|c| * ((R + R) * E) * B)) μ :=
    hg.norm.mul_const _
  have hdiff : ∀ᵐ y ∂μ, ∀ z ∈ ball z₀ 1, HasDerivAt (F · y) (F' z y) z := by
    refine Eventually.of_forall fun y z _ => ?_
    exact (hasDerivAt_circleKernel c ⟪y, p⟫ ⟪y, w⟫ z).const_mul (g y)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F')
    (x₀ := z₀) (ball_mem_nhds z₀ one_pos) (Eventually.of_forall hFmeas) hFint hF'meas hbound
    hbint hdiff
  exact key.2.differentiableAt

end CircleFun

/-! ### Section 3: great circles through two points of the sphere -/

section GreatCircle

theorem norm_cos_smul_add_sin_smul {p w : R3} (hp : ‖p‖ = 1) (hw : ‖w‖ = 1)
    (hpw : ⟪p, w⟫ = 0) (t : ℝ) : ‖Real.cos t • p + Real.sin t • w‖ = 1 := by
  have h : ‖Real.cos t • p + Real.sin t • w‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hpw, hp, hw,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    simp only [conj_trivial, mul_zero, one_pow, mul_one, add_zero]
    exact Real.cos_sq_add_sin_sq t
  have h0 := norm_nonneg (Real.cos t • p + Real.sin t • w)
  nlinarith

/-- **Every unit vector `q` lies on a great circle through a given unit vector `p`:**
`q = cos α • p + sin α • w` with `w` a unit vector orthogonal to `p`. -/
theorem exists_greatCircle {p q : R3} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ∃ w : R3, ‖w‖ = 1 ∧ ⟪p, w⟫ = 0 ∧ ∃ α : ℝ, q = Real.cos α • p + Real.sin α • w := by
  set c : ℝ := ⟪p, q⟫ with hcdef
  set r : R3 := q - c • p with hrdef
  have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hpr : ⟪p, r⟫ = 0 := by
    rw [hrdef, inner_sub_right, inner_smul_right, hpp, mul_one, hcdef, sub_self]
  have hr2 : ‖r‖ ^ 2 = 1 - c ^ 2 := by
    rw [hrdef, norm_sub_sq_real, norm_smul, inner_smul_right, hp, hq, Real.norm_eq_abs,
      real_inner_comm, ← hcdef]
    rw [mul_pow, sq_abs]
    ring
  have hc1 : -1 ≤ c ∧ c ≤ 1 := by
    have h := abs_real_inner_le_norm p q
    rw [hp, hq, one_mul] at h
    exact abs_le.mp h
  have hsin : Real.sin (Real.arccos c) = ‖r‖ := by
    rw [Real.sin_arccos, ← hr2, Real.sqrt_sq (norm_nonneg r)]
  have hcos : Real.cos (Real.arccos c) = c := Real.cos_arccos hc1.1 hc1.2
  by_cases hr : r = 0
  · -- `q = ± p`: any unit vector orthogonal to `p` will do
    have : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨by simp⟩
    have hp0 : p ≠ 0 := by intro h; rw [h, norm_zero] at hp; exact zero_ne_one hp
    have hfin : Module.finrank ℝ (ℝ ∙ p)ᗮ = 2 := Submodule.finrank_orthogonal_span_singleton hp0
    have hne : (ℝ ∙ p)ᗮ ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at hfin
      exact absurd hfin (by norm_num)
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hpv : ⟪p, v⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv
    refine ⟨‖v‖⁻¹ • v, ?_, ?_, Real.arccos c, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    · rw [inner_smul_right, hpv, mul_zero]
    · rw [hcos, hsin, hr, norm_zero, zero_smul, add_zero]
      have : q = c • p + r := by rw [hrdef]; abel
      rw [this, hr, add_zero]
  · refine ⟨‖r‖⁻¹ • r, ?_, ?_, Real.arccos c, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr)]
    · rw [inner_smul_right, hpr, mul_zero]
    · rw [hcos, hsin, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hr), one_smul, hrdef]
      abel

end GreatCircle

/-! ### Section 4: vanishing on a cap implies vanishing on the sphere -/

section Cap

variable {μ : Measure R3}

/-- **Analytic continuation from a cap.** Let `g ∈ L¹(μ)` with `μ` carried by `closedBall 0 R`.
If `∫ g(y) e^{ic⟨y,v⟩} dμ(y) = 0` for every unit `v` within distance `ε` of the unit vector `p`,
then it vanishes for every unit `v`. -/
theorem eq_zero_on_sphere_of_cap_integral {g : R3 → ℂ} (hg : Integrable g μ) {R : ℝ}
    (hR : 0 ≤ R) (hsupp : ∀ᵐ y ∂μ, ‖y‖ ≤ R) (c : ℝ) {p : R3} (hp : ‖p‖ = 1) {ε : ℝ}
    (hε : 0 < ε)
    (hcap : ∀ v : R3, ‖v‖ = 1 → dist v p < ε →
      ∫ y, g y * Complex.exp (Complex.I * (c : ℂ) * ((⟪y, v⟫ : ℝ) : ℂ)) ∂μ = 0)
    (q : R3) (hq : ‖q‖ = 1) :
    ∫ y, g y * Complex.exp (Complex.I * (c : ℂ) * ((⟪y, q⟫ : ℝ) : ℂ)) ∂μ = 0 := by
  obtain ⟨w, hw, hpw, α, hqα⟩ := exists_greatCircle hp hq
  have hdiff := differentiable_circleFun hg hR hsupp c hp.le hw.le
  have han : AnalyticOnNhd ℂ (circleFun μ g c p w) univ := fun z _ => hdiff.analyticAt z
  -- the real great circle stays in the cap near `t = 0`
  have hγc : Continuous fun t : ℝ => Real.cos t • p + Real.sin t • w := by fun_prop
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), dist (Real.cos t • p + Real.sin t • w) p < ε := by
    have := hγc.tendsto 0
    simp only [Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero] at this
    exact this (ball_mem_nhds p hε)
  obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff.mp hev
  have hsmall : ∀ t : ℝ, 0 < t → t < δ → circleFun μ g c p w (t : ℂ) = 0 := by
    intro t ht0 htδ
    rw [circleFun_ofReal]
    refine hcap _ (norm_cos_smul_add_sin_smul hp hw hpw t) (hδball ?_)
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
    exact htδ
  set u : ℕ → ℂ := fun n => (((δ / 2) * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) with hudef
  have hu_tendsto : Tendsto u atTop (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h1 : Tendsto (fun n : ℕ => (δ / 2) * (1 / ((n : ℝ) + 1))) atTop (𝓝 ((δ / 2) * 0)) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (δ / 2)
      rw [mul_zero] at h1
      have h2 := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp h1
      rw [Complex.ofReal_zero] at h2
      exact h2
    · refine Eventually.of_forall fun n => ?_
      have hpos : 0 < (δ / 2) * (1 / ((n : ℝ) + 1)) := by positivity
      simp only [hudef, mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero]
      exact hpos.ne'
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), circleFun μ g c p w z = 0 := by
    refine hu_tendsto.frequently (Eventually.frequently (Eventually.of_forall fun n => ?_))
    refine hsmall _ (by positivity) ?_
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    nlinarith
  have hall := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (mem_univ 0) hfreq (mem_univ (α : ℂ))
  rw [Pi.zero_apply, circleFun_ofReal, ← hqα] at hall
  exact hall

end Cap

/-! ### Section 5: continuous linear functionals of a plane wave -/

section Functional

variable {X : Set R3}

/-- **Riesz form:** `Λ(e^{ik⟨·,v⟩}) = ∫_X conj(φ) e^{ik⟨y,v⟩}` with `φ = (toDual)⁻¹ Λ`. -/
theorem clm_planeWaveL2_eq_integral {R : ℝ} (hXsub : X ⊆ closedBall (0 : R3) R)
    (Λ : L2X X →L[ℂ] ℂ) (k : ℝ) (v : R3) :
    Λ (planeWaveL2 k v hXsub) =
      ∫ y in X, conj (((InnerProductSpace.toDual ℂ (L2X X)).symm Λ : L2X X) y) *
        Complex.exp (Complex.I * (k : ℂ) * ((⟪y, v⟫ : ℝ) : ℂ)) := by
  rw [← InnerProductSpace.toDual_symm_apply, inner_L2X_eq]
  refine integral_congr_ae ?_
  filter_upwards [planeWaveL2_ae k v hXsub] with y hy
  rw [hy, planeWaveFun]

/-- **A continuous linear functional of a plane wave that vanishes for directions in a cap
vanishes for every direction.** -/
theorem clm_planeWave_eq_zero_of_cap (hX : MeasurableSet X) {R : ℝ} (hR : 0 ≤ R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (Λ : L2X X →L[ℂ] ℂ) (k : ℝ) {p : R3} (hp : ‖p‖ = 1)
    {ε : ℝ} (hε : 0 < ε)
    (hcap : ∀ v : R3, ‖v‖ = 1 → dist v p < ε → Λ (planeWaveL2 k v hXsub) = 0)
    (q : R3) (hq : ‖q‖ = 1) : Λ (planeWaveL2 k q hXsub) = 0 := by
  set φ : L2X X := (InnerProductSpace.toDual ℂ (L2X X)).symm Λ
  have : IsFiniteMeasure ((volume : Measure R3).restrict X) := by
    rw [isFiniteMeasure_restrict]
    exact ne_of_lt ((measure_mono hXsub).trans_lt measure_closedBall_lt_top)
  have hg : Integrable (fun y => conj (φ y)) ((volume : Measure R3).restrict X) :=
    (Lp.memLp φ).star.integrable (by norm_num)
  have hsupp : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖y‖ ≤ R := by
    filter_upwards [ae_restrict_mem hX] with y hy
    simpa using hXsub hy
  rw [clm_planeWaveL2_eq_integral hXsub Λ k q]
  refine eq_zero_on_sphere_of_cap_integral hg hR hsupp k hp hε (fun v hv hvp => ?_) q hq
  rw [← clm_planeWaveL2_eq_integral hXsub Λ k v]
  exact hcap v hv hvp

end Functional

/-! ### Section 6: the far-field pattern in each variable; limited-aperture uniqueness -/

section FarField

variable {X : Set R3}

/-- **The far field as a bilinear pairing of two plane waves:**
`A(ω; θ) = (k²/4π) ⟨e^{-ik⟨·,ω⟩}, η U₀ e^{ik⟨·,θ⟩}⟩`, linear in each plane wave. -/
theorem farFieldData_eq_pairCLM (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (ω θ : R3) :
    farFieldData k hX hR hXsub η ω θ =
      ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
        pairCLM η (planeWaveL2 k (-ω) hXsub)
          (physTotalCLM k hX hR hXsub η hunit (planeWaveL2 k θ hXsub)) := by
  have h := herglotz_pairing_eq_farFieldData k hX hR hXsub η hunit (Finset.univ : Finset Unit)
    (fun _ => -ω) (fun _ => 1) (Finset.univ : Finset Unit) (fun _ => θ) (fun _ => 1)
  have hH : ∀ v : R3, herglotzL2 k (Finset.univ : Finset Unit) (fun _ => v) (fun _ => 1) hXsub =
      planeWaveL2 k v hXsub := by
    intro v
    simp [herglotzL2]
  simp only [hH] at h
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, neg_neg] at h
  rw [← h, integral_pairing_eq_pairCLM k hX hR hXsub η hunit]

/-- In the observation direction `ω`, `A(·; θ)` is a functional of the plane wave `e^{ik⟨·,-ω⟩}`. -/
theorem farFieldData_eq_obsFunctional (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (ω θ : R3) :
    farFieldData k hX hR hXsub η ω θ =
      ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
        ((pairCLM η).flip (physTotalCLM k hX hR hXsub η hunit (planeWaveL2 k θ hXsub)))
          (planeWaveL2 k (-ω) hXsub) := by
  rw [farFieldData_eq_pairCLM k hX hR hXsub η hunit ω θ]
  rfl

/-- In the incident direction `θ`, `A(ω; ·)` is a functional of the plane wave `e^{ik⟨·,θ⟩}`. -/
theorem farFieldData_eq_incFunctional (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (ω θ : R3) :
    farFieldData k hX hR hXsub η ω θ =
      ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
        ((pairCLM η (planeWaveL2 k (-ω) hXsub)).comp (physTotalCLM k hX hR hXsub η hunit))
          (planeWaveL2 k θ hXsub) := by
  rw [farFieldData_eq_pairCLM k hX hR hXsub η hunit ω θ]
  rfl

/-- **Abstract two-step continuation.** If `F₁ - F₂` is, in each variable separately, a
continuous linear functional of the plane wave in that variable (through `-ω` in the first), and
`F₁ = F₂` on `C₁ × C₂` (caps), then `F₁ = F₂` on `S² × S²`. -/
theorem eq_of_caps_of_functional (hX : MeasurableSet X) {R : ℝ} (hR : 0 ≤ R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (k : ℝ) (F₁ F₂ : R3 → R3 → ℂ)
    (hobs : ∀ θ : R3, ∃ Λ : L2X X →L[ℂ] ℂ, ∀ v : R3,
      F₁ (-v) θ - F₂ (-v) θ = Λ (planeWaveL2 k v hXsub))
    (hinc : ∀ ω : R3, ∃ Λ : L2X X →L[ℂ] ℂ, ∀ v : R3,
      F₁ ω v - F₂ ω v = Λ (planeWaveL2 k v hXsub))
    {p₁ p₂ : R3} (hp₁ : ‖p₁‖ = 1) (hp₂ : ‖p₂‖ = 1) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hdata : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
      F₁ ω θ = F₂ ω θ)
    (ω θ : R3) (hω : ‖ω‖ = 1) (hθ : ‖θ‖ = 1) : F₁ ω θ = F₂ ω θ := by
  have step1 : ∀ θ' : R3, ‖θ'‖ = 1 → dist θ' p₂ < ε₂ → ∀ ω' : R3, ‖ω'‖ = 1 →
      F₁ ω' θ' = F₂ ω' θ' := by
    intro θ' hθ' hθ'c
    obtain ⟨Λ, hΛ⟩ := hobs θ'
    have hp₁' : ‖-p₁‖ = 1 := by rw [norm_neg, hp₁]
    have hzero := clm_planeWave_eq_zero_of_cap hX hR hXsub Λ k hp₁' hε₁ (fun v hv hvc => by
      have h1 : dist (-v) p₁ < ε₁ := by rwa [← dist_neg_neg, neg_neg]
      rw [← hΛ v, hdata (-v) θ' (by rw [norm_neg, hv]) hθ' h1 hθ'c, sub_self])
    intro ω' hω'
    have h4 := hΛ (-ω')
    rw [neg_neg, hzero (-ω') (by rw [norm_neg, hω'])] at h4
    exact sub_eq_zero.mp h4
  obtain ⟨Λ, hΛ⟩ := hinc ω
  have hzero := clm_planeWave_eq_zero_of_cap hX hR hXsub Λ k hp₂ hε₂ (fun v hv hvc => by
    rw [← hΛ v, step1 v hv hvc ω hω, sub_self])
  have h4 := hΛ θ
  rw [hzero θ hθ] at h4
  exact sub_eq_zero.mp h4

theorem exists_obsFunctional (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η₁ η₂ : LInfR3 X)
    (hunit₁ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)))
    (hunit₂ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)))
    (θ : R3) : ∃ Λ : L2X X →L[ℂ] ℂ, ∀ v : R3,
      farFieldData k hX hR hXsub η₁ (-v) θ - farFieldData k hX hR hXsub η₂ (-v) θ =
        Λ (planeWaveL2 k v hXsub) := by
  refine ⟨((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) •
      ((pairCLM η₁).flip (physTotalCLM k hX hR hXsub η₁ hunit₁ (planeWaveL2 k θ hXsub)) -
        (pairCLM η₂).flip (physTotalCLM k hX hR hXsub η₂ hunit₂ (planeWaveL2 k θ hXsub))),
    fun v => ?_⟩
  rw [farFieldData_eq_obsFunctional k hX hR hXsub η₁ hunit₁,
    farFieldData_eq_obsFunctional k hX hR hXsub η₂ hunit₂, neg_neg]
  simp only [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, mul_sub]

theorem exists_incFunctional (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η₁ η₂ : LInfR3 X)
    (hunit₁ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)))
    (hunit₂ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)))
    (ω : R3) : ∃ Λ : L2X X →L[ℂ] ℂ, ∀ v : R3,
      farFieldData k hX hR hXsub η₁ ω v - farFieldData k hX hR hXsub η₂ ω v =
        Λ (planeWaveL2 k v hXsub) := by
  refine ⟨((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) •
      ((pairCLM η₁ (planeWaveL2 k (-ω) hXsub)).comp (physTotalCLM k hX hR hXsub η₁ hunit₁) -
        (pairCLM η₂ (planeWaveL2 k (-ω) hXsub)).comp (physTotalCLM k hX hR hXsub η₂ hunit₂)),
    fun v => ?_⟩
  rw [farFieldData_eq_incFunctional k hX hR hXsub η₁ hunit₁,
    farFieldData_eq_incFunctional k hX hR hXsub η₂ hunit₂]
  simp only [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul, mul_sub]

/-- **Limited-aperture data determine the full far field.** Two non-resonant bounded contrasts
whose far fields agree for observation directions `ω` in the open cap `B(p₁, ε₁) ∩ S²` and
incident directions `θ` in the open cap `B(p₂, ε₂) ∩ S²` have equal far fields on `S² × S²`. -/
theorem farFieldData_eq_of_caps {k : ℝ} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η₁ η₂ : LInfR3 X)
    (hunit₁ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)))
    (hunit₂ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)))
    {p₁ p₂ : R3} (hp₁ : ‖p₁‖ = 1) (hp₂ : ‖p₂‖ = 1) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hdata : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
      farFieldData k hX hR hXsub η₁ ω θ = farFieldData k hX hR hXsub η₂ ω θ)
    (ω θ : R3) (hω : ‖ω‖ = 1) (hθ : ‖θ‖ = 1) :
    farFieldData k hX hR hXsub η₁ ω θ = farFieldData k hX hR hXsub η₂ ω θ :=
  eq_of_caps_of_functional hX hR.le hXsub k _ _
    (exists_obsFunctional k hX hR hXsub η₁ η₂ hunit₁ hunit₂)
    (exists_incFunctional k hX hR hXsub η₁ η₂ hunit₁ hunit₂) hp₁ hp₂ hε₁ hε₂ hdata ω θ hω hθ

/-- **Limited-aperture inverse scattering uniqueness (3D, passive media), hypothesis-free:** two
passive bounded contrasts on `X` whose plane-wave far fields `A(ω; θ)` at one `k > 0` agree for
`ω` in an open cap `B(p₁, ε₁) ∩ S²` and `θ` in an open cap `B(p₂, ε₂) ∩ S²` are equal. -/
theorem limitedAperture_uniqueness_of_passive {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η₁ η₂ : LInfR3 X)
    (hpas₁ : IsPassive η₁) (hpas₂ : IsPassive η₂)
    {p₁ p₂ : R3} (hp₁ : ‖p₁‖ = 1) (hp₂ : ‖p₂‖ = 1) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hdata : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
      farFieldData k hX hR hXsub η₁ ω θ = farFieldData k hX hR hXsub η₂ ω θ) :
    η₁ = η₂ := by
  have hu₁ := isUnit_of_passive hk hX hR hXsub η₁ hpas₁
  have hu₂ := isUnit_of_passive hk hX hR hXsub η₂ hpas₂
  refine planeWave_farField_uniqueness_of_passive hk hX hR hXsub η₁ η₂ hpas₁ hpas₂
    (fun θ ω hθ hω => ?_)
  exact farFieldData_eq_of_caps hX hR hXsub η₁ η₂ hu₁ hu₂ hp₁ hp₂ hε₁ hε₂ hdata ω θ hω hθ

end FarField

end MathlibExt.Analysis.Scattering.LimitedApertureFarField3D
