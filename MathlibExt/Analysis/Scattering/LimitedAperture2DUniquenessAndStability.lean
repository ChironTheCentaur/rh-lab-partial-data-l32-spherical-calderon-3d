/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D
public import MathlibExt.Analysis.Scattering.LimitedApertureRealSphereContinuationND

/-!
# Limited-aperture far-field data in 2D: uniqueness and logarithmic stability

Measured 2D far-field data `A(θ; θ')` (incident direction `θ`, observation direction `θ'`) are
often known only for `θ` in an open arc `{θ ∈ S¹ : |θ - p| < ε}` and `θ'` in an open arc
`{θ' ∈ S¹ : |θ' - p'| < ε'}`. This file proves that such data determine the far field on all of
`S¹ × S¹` (for every `L²` contrast), hence the contrast (bounded passive contrasts), and makes the
step quantitative: closeness `δ` on the arcs gives closeness `arcRate2D δ = δ^κ C^{1-κ}` on
`S¹ × S¹`, which composed with the explicit full-aperture rate of
`NoisyPlaneWaveExplicitConstant2D` (#854) gives logarithmic stability from the arcs alone.
It is the 2D counterpart of `LimitedApertureFarField3D` (#810) and
`LimitedApertureStability3D` (#827).

## The mechanism

In 2D the circle through `p` with unit tangent `w ⟂ p` is all of `S¹` (`exists_circlePt`), so no
great-circle choice is needed. A function `F(v) = ∫ g(y) e^{ic⟨y,v⟩} dμ(y)` with `g ∈ L¹(μ)`, `μ`
carried by `closedBall 0 R`, restricts along `t ↦ cos t • p + sin t • w` to the entire,
`2π`-periodic `circleFun`, bounded by `‖g‖₁ e^{|c| 2R e}` on the strip `|Im z| ≤ 1`. The
Hadamard tool of main (`hadamard_periodic_patch_to_real_line`) turns a bound `δ` on the arc
`t ∈ [0, ε/2]` into `δ^κ (‖g‖₁ e^{|c| 2R e})^{1-κ}` on the whole circle, `κ = arcExponent ε`
(`norm_integral_le_of_arc`). The far field has such densities in each variable
(`hasDensity_inc`, `hasDensity_obs`): in `θ'` the density is `c_k k² η u`; in `θ` it is
`conj (T* ψ_{θ'})`, `T = (1 - V_k η)⁻¹`, `ψ_{θ'} = conj (c_k k² e^{-ik⟨·,θ'⟩} η)`, because
`A(θ') = ⟨ψ_{θ'}, u⟩_{L²}` (`lsFarField2D_eq_inner`). Two steps (`θ'` then `θ`) give
`norm_le_of_arcs`.

## Main results

* `ffData_eq_of_arcs`: for any `η₁, η₂ ∈ L²(X)`, far fields that agree on (open arc) × (open
  arc) agree on `S¹ × S¹`. No resonance hypothesis (the total field is `Ring.inverse` applied).
* `limitedAperture_uniqueness2D_of_isBddc`: **bounded passive contrasts with equal far fields on
  two open arcs are equal a.e.** (`limitedAperture_uniqueness2D_of_isLipc`: pointwise, Lipschitz).
* `norm_ffData2D_sub_le_arcRate`: arc closeness `δ` gives closeness
  `arcRate2D δ = δ^κ C^{1-κ}` on `S¹ × S¹` for passive `|ηⱼ| ≤ M`, with `κ = κ(ε') κ(ε)` and
  `C = 1 + 2 |D_ρ| Λ |c_k| k² M e^{2kρe}`, `Λ = explicitResolventBound2D`.
* `integral_norm_sq_sub_le_arcRate`: #854's rate at level `arcRate2D δ`.
* `integral_norm_sq_sub_le_log_of_arcs`: **2D limited-aperture log stability.** For `0 < δ ≤
  arcNoiseLevel2D`, `∫ |η₁ - η₂|² ≤ arcStabilityConst2D · (log (1/δ))^{-1/22}`, with
  `arcStabilityConst2D = explicitStabilityConst2D · (κ/2)^{-1/22}`, all constants closed forms.

## Scope

Known mathematics (analyticity of the far field in each direction, Hadamard three-lines,
Bukhgeim's 2D uniqueness, the full-aperture rate of #854); no novelty is claimed. Conditional
stability: both data are exact far fields of contrasts in the a-priori class; a measured `A`
within `δ` of the far field of `η` on the arcs reduces to this by the triangle inequality.
The constants are explicit but very poor: `κ = 2^{-N}` with `N = ⌈16π/ε⌉` for `ε ≤ 1`, and `C`
inherits the size of `Λ`. `|D_ρ|` is kept as `(volume (ballX ρ)).toReal`. The exponent `1/22`
is that of #854, not optimal. No instability witness (optimality of the logarithm) is proved.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability

open MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace

open MathlibExt.Analysis.Scattering.HankelGreen2D
open MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D
open MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D
open MathlibExt.Analysis.Scattering.ExplicitResolventBound2D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitThreshold2D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D
open MathlibExt.Analysis.Scattering.LimitedApertureRealSphereContinuationND

/-! ### Section 1: the plane-wave kernel along the complexified circle -/

section Kernel

/-- `z ↦ exp(i c (cos z · a + sin z · b))`, the plane-wave kernel along the complexified circle
`z ↦ cos z • p + sin z • w`, with `a = ⟨y, p⟩`, `b = ⟨y, w⟩`. -/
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

theorem continuous_circleKernel_inner (c : ℝ) (p w : R2) (z : ℂ) :
    Continuous fun y : R2 => circleKernel c ⟪y, p⟫ ⟪y, w⟫ z := by
  unfold circleKernel
  fun_prop

/-- On the real circle the kernel is the plane wave in direction `cos t • p + sin t • w`. -/
theorem circleKernel_ofReal (c : ℝ) (y p w : R2) (t : ℝ) :
    circleKernel c ⟪y, p⟫ ⟪y, w⟫ (t : ℂ) =
      Complex.exp (Complex.I * (c : ℂ) * ((⟪y, Real.cos t • p + Real.sin t • w⟫ : ℝ) : ℂ)) := by
  unfold circleKernel
  congr 1
  rw [inner_add_right, inner_smul_right, inner_smul_right, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  push_cast
  ring

theorem norm_cos_le_exp_abs_im (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  have h2 : Complex.cos z = (Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)) / 2 := by
    rw [← Complex.two_cos]; ring
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub]
    exact neg_le_abs _
  have h1' : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_sub, neg_neg]
    exact le_abs_self _
  rw [h2, norm_div, Complex.norm_two]
  have := norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))
  linarith

theorem norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have h2 : Complex.sin z =
      (Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2 := by
    rw [← Complex.two_sin]; ring
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub]
    exact neg_le_abs _
  have h1' : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_sub, neg_neg]
    exact le_abs_self _
  rw [h2, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  have := norm_sub_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))
  linarith

/-- On the strip `|Im z| ≤ H` the kernel is bounded uniformly in `Re z`. -/
theorem norm_circleKernel_le_strip (c a b : ℝ) {H : ℝ} {z : ℂ} (hz : |z.im| ≤ H) :
    ‖circleKernel c a b z‖ ≤ Real.exp (|c| * ((|a| + |b|) * Real.exp H)) := by
  refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have hE := Real.exp_le_exp.mpr hz
  have h1 := mul_le_mul_of_nonneg_right ((norm_cos_le_exp_abs_im z).trans hE) (abs_nonneg a)
  have h2 := mul_le_mul_of_nonneg_right ((norm_sin_le_exp_abs_im z).trans hE) (abs_nonneg b)
  nlinarith

end Kernel

/-! ### Section 2: the circle function on `ℝ²` is entire, periodic and bounded on strips -/

section CircleFun

variable {μ : Measure R2}

/-- `z ↦ ∫ g(y) exp(i c (cos z ⟨y,p⟩ + sin z ⟨y,w⟩)) dμ(y)`. -/
def circleFun (μ : Measure R2) (g : R2 → ℂ) (c : ℝ) (p w : R2) (z : ℂ) : ℂ :=
  ∫ y, g y * circleKernel c ⟪y, p⟫ ⟪y, w⟫ z ∂μ

theorem circleFun_ofReal (g : R2 → ℂ) (c : ℝ) (p w : R2) (t : ℝ) :
    circleFun μ g c p w (t : ℂ) =
      ∫ y, g y * Complex.exp (Complex.I * (c : ℂ) *
        ((⟪y, Real.cos t • p + Real.sin t • w⟫ : ℝ) : ℂ)) ∂μ := by
  unfold circleFun
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [circleKernel_ofReal]

theorem differentiable_circleFun {g : R2 → ℂ} (hg : Integrable g μ) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ᵐ y ∂μ, ‖y‖ ≤ R) (c : ℝ) {p w : R2} (hp : ‖p‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    Differentiable ℂ (circleFun μ g c p w) := by
  intro z₀
  set F : ℂ → R2 → ℂ := fun z y => g y * circleKernel c ⟪y, p⟫ ⟪y, w⟫ z with hFdef
  set F' : ℂ → R2 → ℂ := fun z y => g y *
    (Complex.I * (c : ℂ) * (-Complex.sin z * (⟪y, p⟫ : ℂ) + Complex.cos z * (⟪y, w⟫ : ℂ)) *
      circleKernel c ⟪y, p⟫ ⟪y, w⟫ z) with hF'def
  set E : ℝ := Real.exp (‖z₀‖ + 1) with hEdef
  set B : ℝ := Real.exp (|c| * ((R + R) * E)) with hBdef
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hinner : ∀ y : R2, ‖y‖ ≤ R → ∀ v : R2, ‖v‖ ≤ 1 → |⟪y, v⟫| ≤ R := fun y hy v hv =>
    (abs_real_inner_le_norm y v).trans
      (by nlinarith [norm_nonneg y, norm_nonneg v])
  have hzball : ∀ z ∈ ball z₀ 1, Real.exp ‖z‖ ≤ E := by
    intro z hz
    refine Real.exp_le_exp.mpr ?_
    have h1 : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
    calc ‖z‖ = ‖z₀ + (z - z₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le _ _
      _ ≤ ‖z₀‖ + 1 := by linarith
  have hkern : ∀ y : R2, ‖y‖ ≤ R → ∀ z ∈ ball z₀ 1,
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

/-- The circle function is `2π`-periodic on all of `ℂ`. -/
theorem circleFun_add_two_pi (μ : Measure R2) (g : R2 → ℂ) (c : ℝ) (p w : R2) (z : ℂ) :
    circleFun μ g c p w (z + ((2 * Real.pi : ℝ) : ℂ)) = circleFun μ g c p w z := by
  unfold circleFun circleKernel
  have hc : Complex.cos (z + ((2 * Real.pi : ℝ) : ℂ)) = Complex.cos z := by
    push_cast; exact Complex.cos_add_two_pi z
  have hs : Complex.sin (z + ((2 * Real.pi : ℝ) : ℂ)) = Complex.sin z := by
    push_cast; exact Complex.sin_add_two_pi z
  rw [hc, hs]

/-- **Strip bound for the circle function:**
`‖circleFun z‖ ≤ ‖g‖_{L¹} · exp(|c| · 2R · e^H)` for `|Im z| ≤ H`. -/
theorem norm_circleFun_le_strip {μ : Measure R2} {g : R2 → ℂ} (hg : Integrable g μ) {R : ℝ}
    (hsupp : ∀ᵐ y ∂μ, ‖y‖ ≤ R) (c : ℝ) {p w : R2} (hp : ‖p‖ ≤ 1) (hw : ‖w‖ ≤ 1) {H : ℝ}
    {z : ℂ} (hz : |z.im| ≤ H) :
    ‖circleFun μ g c p w z‖ ≤
      (∫ y, ‖g y‖ ∂μ) * Real.exp (|c| * ((R + R) * Real.exp H)) := by
  unfold circleFun
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hg.norm.mul_const _) ?_
  filter_upwards [hsupp] with y hy
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_circleKernel_le_strip c _ _ hz).trans ?_)
    (norm_nonneg _)
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (abs_nonneg c))
  refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (Real.exp_pos _).le
  · exact (abs_real_inner_le_norm y p).trans (by nlinarith [norm_nonneg y, norm_nonneg p])
  · exact (abs_real_inner_le_norm y w).trans (by nlinarith [norm_nonneg y, norm_nonneg w])

/-- **Quantitative continuation along a circle** (Hadamard three-lines tool of
`LimitedApertureRealSphereContinuationND`): if the circle function is at most `δ` on an arc
`[a, b]` and `δ ≤ M` (the strip bound at height `H`), then at every real `t` it is at most
`δ^{2^{-N}} M^{1 - 2^{-N}}` with `N = patchStepCount a b H`. -/
theorem norm_circleFun_le_of_arc {μ : Measure R2} {g : R2 → ℂ} (hg : Integrable g μ) {R : ℝ}
    (hR : 0 ≤ R) (hsupp : ∀ᵐ y ∂μ, ‖y‖ ≤ R) (c : ℝ) {p w : R2} (hp : ‖p‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    {H δ a b : ℝ} (hH : 0 < H) (hδ : 0 ≤ δ)
    (hδM : δ ≤ (∫ y, ‖g y‖ ∂μ) * Real.exp (|c| * ((R + R) * Real.exp H))) (hab : a < b)
    (harc : ∀ t ∈ Icc a b, ‖circleFun μ g c p w (t : ℂ)‖ ≤ δ) (t : ℝ) :
    ‖circleFun μ g c p w (t : ℂ)‖ ≤
      δ ^ ((1 / (2 : ℝ)) ^ patchStepCount a b H) *
        ((∫ y, ‖g y‖ ∂μ) * Real.exp (|c| * ((R + R) * Real.exp H))) ^
          (1 - (1 / (2 : ℝ)) ^ patchStepCount a b H) :=
  hadamard_periodic_patch_to_real_line (differentiable_circleFun hg hR hsupp c hp hw)
    (circleFun_add_two_pi μ g c p w) hH hδ hδM hab harc
    (fun _ hz => norm_circleFun_le_strip hg hsupp c hp hw hz) t

end CircleFun

/-! ### Section 3: the unit circle as one circle through any point -/

section Circle

/-- The point `cos t • p + sin t • w` of the circle through `p` with tangent `w`. -/
def circlePt (p w : R2) (t : ℝ) : R2 := Real.cos t • p + Real.sin t • w

theorem norm_circlePt {p w : R2} (hp : ‖p‖ = 1) (hw : ‖w‖ = 1) (hpw : ⟪p, w⟫ = 0) (t : ℝ) :
    ‖circlePt p w t‖ = 1 := by
  have h : ‖circlePt p w t‖ ^ 2 = 1 := by
    rw [circlePt, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hpw,
      hp, hw, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    simp only [conj_trivial, mul_zero, one_pow, mul_one, add_zero]
    exact Real.cos_sq_add_sin_sq t
  have h0 := norm_nonneg (circlePt p w t)
  nlinarith

/-- **Every unit vector `q ∈ S¹` lies on the circle through a given unit vector `p`:**
`q = cos α • p + sin α • w` with `w` a unit vector orthogonal to `p`. -/
theorem exists_circlePt {p q : R2} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ∃ w : R2, ‖w‖ = 1 ∧ ⟪p, w⟫ = 0 ∧ ∃ α : ℝ, q = circlePt p w α := by
  set c : ℝ := ⟪p, q⟫ with hcdef
  set r : R2 := q - c • p with hrdef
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
  · have : Fact (Module.finrank ℝ R2 = 1 + 1) := ⟨by simp⟩
    have hp0 : p ≠ 0 := by intro h; rw [h, norm_zero] at hp; exact zero_ne_one hp
    have hfin : Module.finrank ℝ (ℝ ∙ p)ᗮ = 1 := Submodule.finrank_orthogonal_span_singleton hp0
    have hne : (ℝ ∙ p)ᗮ ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at hfin
      exact absurd hfin (by norm_num)
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hpv : ⟪p, v⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv
    refine ⟨‖v‖⁻¹ • v, ?_, ?_, Real.arccos c, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    · rw [inner_smul_right, hpv, mul_zero]
    · rw [circlePt, hcos, hsin, hr, norm_zero, zero_smul, add_zero]
      have : q = c • p + r := by rw [hrdef]; abel
      rw [this, hr, add_zero]
  · refine ⟨‖r‖⁻¹ • r, ?_, ?_, Real.arccos c, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr)]
    · rw [inner_smul_right, hpr, mul_zero]
    · rw [circlePt, hcos, hsin, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hr), one_smul,
        hrdef]
      abel

/-- **The circle leaves `p` at most at unit speed:** `dist (circlePt p w t) p ≤ |t|`. -/
theorem dist_circlePt_le {p w : R2} (hp : ‖p‖ = 1) (hw : ‖w‖ = 1) (hpw : ⟪p, w⟫ = 0)
    (t : ℝ) : dist (circlePt p w t) p ≤ |t| := by
  have he : circlePt p w t - p = (Real.cos t - 1) • p + Real.sin t • w := by
    simp only [circlePt, sub_smul, one_smul]
    abel
  have hsq : ‖circlePt p w t - p‖ ^ 2 = 2 - 2 * Real.cos t := by
    rw [he, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hpw, hp,
      hw, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    simp only [conj_trivial, mul_zero, one_pow, mul_one, add_zero]
    linear_combination Real.cos_sq_add_sin_sq t
  have hc := Real.one_sub_sq_div_two_le_cos (x := t)
  rw [dist_eq_norm]
  have h0 := norm_nonneg (circlePt p w t - p)
  have h2 : ‖circlePt p w t - p‖ ^ 2 ≤ |t| ^ 2 := by rw [hsq, sq_abs]; linarith
  nlinarith [abs_nonneg t]

/-- Every point of `t ∈ [0, ε/2]` is a unit vector in the open arc `{v ∈ S¹ : |v - p| < ε}`. -/
theorem circlePt_mem_arc {p w : R2} (hp : ‖p‖ = 1) (hw : ‖w‖ = 1) (hpw : ⟪p, w⟫ = 0)
    {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t ∈ Icc 0 (ε / 2)) :
    ‖circlePt p w t‖ = 1 ∧ dist (circlePt p w t) p < ε :=
  ⟨norm_circlePt hp hw hpw t, (dist_circlePt_le hp hw hpw t).trans_lt (by
    rw [abs_of_nonneg ht.1]; linarith [ht.2])⟩

end Circle

/-! ### Section 4: one Hadamard step `δ ↦ δ^κ M^{1-κ}` -/

section HolderStep

/-- One Hadamard step: `δ ↦ δ^κ M^{1-κ}`. -/
def holderStep (κ M δ : ℝ) : ℝ := δ ^ κ * M ^ (1 - κ)

theorem holderStep_nonneg {κ M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ) : 0 ≤ holderStep κ M δ := by
  unfold holderStep
  exact mul_nonneg (Real.rpow_nonneg hδ _) (Real.rpow_nonneg hM _)

theorem holderStep_mono {κ M M' δ δ' : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hM : 0 ≤ M)
    (hMM : M ≤ M') (hδ : 0 ≤ δ) (hδδ : δ ≤ δ') : holderStep κ M δ ≤ holderStep κ M' δ' := by
  unfold holderStep
  exact mul_le_mul (Real.rpow_le_rpow hδ hδδ hκ0) (Real.rpow_le_rpow hM hMM (by linarith))
    (Real.rpow_nonneg hM _) (Real.rpow_nonneg (hδ.trans hδδ) _)

/-- If `x ≤ δ` and `x ≤ M` then `x ≤ δ^κ M^{1-κ}`. -/
theorem le_holderStep {κ M x δ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hx : 0 ≤ x) (hxδ : x ≤ δ)
    (hxM : x ≤ M) : x ≤ holderStep κ M δ := by
  have hxx : holderStep κ x x = x := by
    unfold holderStep
    rw [← Real.rpow_add' hx (by simp), add_sub_cancel, Real.rpow_one]
  calc x = holderStep κ x x := hxx.symm
    _ ≤ holderStep κ M δ := holderStep_mono hκ0 hκ1 hx hxM hx hxδ

/-- Two steps compose: `(δ^{κ₁} M^{1-κ₁})^{κ₂} M^{1-κ₂} = δ^{κ₁κ₂} M^{1-κ₁κ₂}`. -/
theorem holderStep_holderStep {κ₁ κ₂ M δ : ℝ} (hM : 0 < M) (hδ : 0 ≤ δ) :
    holderStep κ₂ M (holderStep κ₁ M δ) = holderStep (κ₁ * κ₂) M δ := by
  unfold holderStep
  rw [Real.mul_rpow (Real.rpow_nonneg hδ _) (Real.rpow_nonneg hM.le _), ← Real.rpow_mul hδ,
    ← Real.rpow_mul hM.le, mul_assoc, ← Real.rpow_add hM,
    show (1 - κ₁) * κ₂ + (1 - κ₂) = 1 - κ₁ * κ₂ by ring]

/-- Exact data stay exact: `holderStep κ M 0 = 0` for `κ > 0`. -/
theorem holderStep_zero {κ : ℝ} (hκ : 0 < κ) (M : ℝ) : holderStep κ M 0 = 0 := by
  unfold holderStep
  rw [Real.zero_rpow hκ.ne', zero_mul]

/-- The Hölder exponent of one arc step: `κ(ε) = 2^{-patchStepCount 0 (ε/2) 1}`. -/
def arcExponent (ε : ℝ) : ℝ := (1 / (2 : ℝ)) ^ patchStepCount 0 (ε / 2) 1

theorem arcExponent_pos (ε : ℝ) : 0 < arcExponent ε := by
  unfold arcExponent; positivity

theorem arcExponent_le_one (ε : ℝ) : arcExponent ε ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

/-- The strip constant at height `1`: `exp(|c| · 2R · e)`. -/
def stripConst (c R : ℝ) : ℝ := Real.exp (|c| * ((R + R) * Real.exp 1))

theorem stripConst_pos (c R : ℝ) : 0 < stripConst c R := Real.exp_pos _

theorem stripConst_neg (c R : ℝ) : stripConst (-c) R = stripConst c R := by
  rw [stripConst, stripConst, abs_neg]

end HolderStep

/-! ### Section 5: arc-to-circle continuation for a plane-wave integral -/

section ArcStep

variable {μ : Measure R2}

/-- **Quantitative arc-to-circle continuation (one variable).** Let `g ∈ L¹(μ)`, `μ` carried by
`closedBall 0 R`, `∫ ‖g‖ ≤ K`, and `F(v) = ∫ g(y) e^{ic⟨y,v⟩} dμ`. If `|F| ≤ δ` on the open arc
`{v ∈ S¹ : |v - p| < ε}`, then `|F| ≤ δ^κ (K e^{|c| 2R e})^{1-κ}` on all of `S¹`,
`κ = arcExponent ε`. -/
theorem norm_integral_le_of_arc {g : R2 → ℂ} (hg : Integrable g μ) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ᵐ y ∂μ, ‖y‖ ≤ R) (c : ℝ) {K : ℝ} (hK : ∫ y, ‖g y‖ ∂μ ≤ K) {p : R2}
    (hp : ‖p‖ = 1) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ)
    (harc : ∀ v : R2, ‖v‖ = 1 → dist v p < ε →
      ‖∫ y, g y * Complex.exp (Complex.I * (c : ℂ) * ((⟪y, v⟫ : ℝ) : ℂ)) ∂μ‖ ≤ δ)
    (q : R2) (hq : ‖q‖ = 1) :
    ‖∫ y, g y * Complex.exp (Complex.I * (c : ℂ) * ((⟪y, q⟫ : ℝ) : ℂ)) ∂μ‖ ≤
      holderStep (arcExponent ε) (K * stripConst c R) δ := by
  obtain ⟨w, hw, hpw, α, hqα⟩ := exists_circlePt hp hq
  have hΦ : ∀ s : ℝ, circleFun μ g c p w (s : ℂ) =
      ∫ y, g y * Complex.exp (Complex.I * (c : ℂ) * ((⟪y, circlePt p w s⟫ : ℝ) : ℂ)) ∂μ := by
    intro s
    rw [circleFun_ofReal]
    rfl
  have hκ0 := (arcExponent_pos ε).le
  have hκ1 := arcExponent_le_one ε
  set M₀ : ℝ := (∫ y, ‖g y‖ ∂μ) * Real.exp (|c| * ((R + R) * Real.exp 1)) with hM₀def
  have hM₀ : M₀ ≤ K * stripConst c R := mul_le_mul_of_nonneg_right hK (stripConst_pos c R).le
  have hM₀0 : 0 ≤ M₀ := mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (Real.exp_pos _).le
  rw [hqα, ← hΦ]
  by_cases hδM : δ ≤ M₀
  · have harc' : ∀ s ∈ Icc (0 : ℝ) (ε / 2), ‖circleFun μ g c p w (s : ℂ)‖ ≤ δ := fun s hs => by
      obtain ⟨h1, h2⟩ := circlePt_mem_arc hp hw hpw hε hs
      rw [hΦ]
      exact harc _ h1 h2
    exact (norm_circleFun_le_of_arc hg hR hsupp c hp.le hw.le one_pos hδ hδM (by linarith) harc'
      α).trans (holderStep_mono hκ0 hκ1 hM₀0 hM₀ hδ le_rfl)
  · replace hδM := lt_of_not_ge hδM
    have hst := norm_circleFun_le_strip hg hsupp c hp.le hw.le (H := 1) (z := (α : ℂ)) (by simp)
    exact le_holderStep hκ0 hκ1 (norm_nonneg _) (hst.trans hδM.le) (hst.trans hM₀)

end ArcStep

/-! ### Section 6: arcs to the whole of `S¹ × S¹`, abstract form -/

section Abstract

variable {μ : Measure R2}

theorem norm_exp_I_mul (c a : ℝ) : ‖Complex.exp (Complex.I * (c : ℂ) * (a : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

/-- `F` has a plane-wave density of mass `≤ K` at wavenumber `c`:
`F v = ∫ g(y) e^{ic⟨y,v⟩} dμ(y)` for every `v`, with `g ∈ L¹(μ)`, `∫ ‖g‖ ≤ K`. -/
def HasDensity (μ : Measure R2) (c K : ℝ) (F : R2 → ℂ) : Prop :=
  ∃ g : R2 → ℂ, Integrable g μ ∧ ∫ y, ‖g y‖ ∂μ ≤ K ∧
    ∀ v : R2, F v = ∫ y, g y * Complex.exp (Complex.I * (c : ℂ) * ((⟪y, v⟫ : ℝ) : ℂ)) ∂μ

theorem HasDensity.nonneg {c K : ℝ} {F : R2 → ℂ} (h : HasDensity μ c K F) : 0 ≤ K := by
  obtain ⟨g, -, hK, -⟩ := h
  exact (integral_nonneg fun _ => norm_nonneg _).trans hK

theorem HasDensity.mono {c K K' : ℝ} {F : R2 → ℂ} (h : HasDensity μ c K F) (hK : K ≤ K') :
    HasDensity μ c K' F := by
  obtain ⟨g, hg, hgK, hF⟩ := h
  exact ⟨g, hg, hgK.trans hK, hF⟩

/-- Densities subtract: `F₁ - F₂` has density mass `≤ K₁ + K₂`. -/
theorem HasDensity.sub {c K₁ K₂ : ℝ} {F₁ F₂ : R2 → ℂ} (h₁ : HasDensity μ c K₁ F₁)
    (h₂ : HasDensity μ c K₂ F₂) : HasDensity μ c (K₁ + K₂) (fun v => F₁ v - F₂ v) := by
  obtain ⟨g₁, hg₁, hK₁, hF₁⟩ := h₁
  obtain ⟨g₂, hg₂, hK₂, hF₂⟩ := h₂
  refine ⟨fun y => g₁ y - g₂ y, hg₁.sub hg₂, ?_, fun v => ?_⟩
  · calc ∫ y, ‖g₁ y - g₂ y‖ ∂μ ≤ ∫ y, (‖g₁ y‖ + ‖g₂ y‖) ∂μ :=
          integral_mono (hg₁.sub hg₂).norm (hg₁.norm.add hg₂.norm) fun y => norm_sub_le _ _
      _ = ∫ y, ‖g₁ y‖ ∂μ + ∫ y, ‖g₂ y‖ ∂μ := integral_add hg₁.norm hg₂.norm
      _ ≤ K₁ + K₂ := add_le_add hK₁ hK₂
  · have hb : ∀ g : R2 → ℂ, Integrable g μ → Integrable
        (fun y => g y * Complex.exp (Complex.I * (c : ℂ) * ((⟪y, v⟫ : ℝ) : ℂ))) μ := by
      intro g hg
      exact hg.mul_bdd (Continuous.aestronglyMeasurable (by fun_prop))
        (Eventually.of_forall fun y => (norm_exp_I_mul c _).le)
    change F₁ v - F₂ v = ∫ y, (g₁ y - g₂ y) *
      Complex.exp (Complex.I * (c : ℂ) * ((⟪y, v⟫ : ℝ) : ℂ)) ∂μ
    rw [hF₁, hF₂, ← integral_sub (hb g₁ hg₁) (hb g₂ hg₂)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    ring

/-- **Quantitative arcs-to-torus continuation (abstract form).** Let `F(θ, θ')` have, for every
fixed unit `θ'`, a plane-wave density of mass `≤ K` at wavenumber `c` in `θ`, and for every fixed
unit `θ`, one at wavenumber `-c` in `θ'`, all carried by `closedBall 0 R`. If `|F| ≤ δ` for `θ` in
the open arc `{|θ - p| < ε}` and `θ'` in the open arc `{|θ' - p'| < ε'}`, then on `S¹ × S¹`
`|F(θ, θ')| ≤ holderStep κ C (holderStep κ' C δ)`, `C = K e^{|c| 2R e}`, `κ = arcExponent ε`,
`κ' = arcExponent ε'`. -/
theorem norm_le_of_arcs {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ᵐ y ∂μ, ‖y‖ ≤ R) (c : ℝ)
    (F : R2 → R2 → ℂ) {K : ℝ}
    (hinc : ∀ θ' : R2, ‖θ'‖ = 1 → HasDensity μ c K fun θ => F θ θ')
    (hobs : ∀ θ : R2, ‖θ‖ = 1 → HasDensity μ (-c) K fun θ' => F θ θ')
    {p p' : R2} (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1) {ε ε' δ : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    (hδ : 0 ≤ δ)
    (harcs : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → dist θ p < ε → dist θ' p' < ε' →
      ‖F θ θ'‖ ≤ δ)
    (θ θ' : R2) (hθ : ‖θ‖ = 1) (hθ' : ‖θ'‖ = 1) :
    ‖F θ θ'‖ ≤ holderStep (arcExponent ε) (K * stripConst c R)
      (holderStep (arcExponent ε') (K * stripConst c R) δ) := by
  have hK0 : 0 ≤ K := (hinc θ' hθ').nonneg
  have hδ₁ : 0 ≤ holderStep (arcExponent ε') (K * stripConst c R) δ :=
    holderStep_nonneg (mul_nonneg hK0 (stripConst_pos c R).le) hδ
  -- step 1: in `θ'`, for `θ` in the incident arc
  have hstep1 : ∀ θ₁ θ₁' : R2, ‖θ₁‖ = 1 → ‖θ₁'‖ = 1 → dist θ₁ p < ε →
      ‖F θ₁ θ₁'‖ ≤ holderStep (arcExponent ε') (K * stripConst c R) δ := by
    intro θ₁ θ₁' h1 h1' hd
    obtain ⟨g, hg, hgK, hF⟩ := hobs θ₁ h1
    have h := norm_integral_le_of_arc hg hR hsupp (-c) hgK hp' hε' hδ
      (fun v hv hvd => by rw [← hF v]; exact harcs θ₁ v h1 hv hd hvd) θ₁' h1'
    rw [stripConst_neg, ← hF θ₁'] at h
    exact h
  -- step 2: in `θ`, for every unit `θ'`
  obtain ⟨g, hg, hgK, hF⟩ := hinc θ' hθ'
  have h := norm_integral_le_of_arc hg hR hsupp c hgK hp hε hδ₁
    (fun v hv hvd => by rw [← hF v]; exact hstep1 v θ' hv hθ' hvd) θ hθ
  rw [← hF θ] at h
  exact h

end Abstract

/-! ### Section 7: the 2D far field has plane-wave densities in both directions -/

section FarField

variable {X : Set R2}

/-- **`L²` norm as an integral:** `(∫ ‖f‖^2)^{1/2} = ‖f‖` on `L²`. -/
theorem integral_norm_rpow_two_rpow_half {μ : Measure R2} (f : Lp ℂ 2 μ) :
    (∫ a, ‖f a‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = ‖f‖ := by
  have h1 : ∫ a, ‖f a‖ ^ (2 : ℝ) ∂μ = ‖f‖ ^ 2 := by
    simp_rw [Real.rpow_two]
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) f, L2.inner_def, ← integral_re (L2.integrable_inner f f)]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    simp only
    rw [inner_self_eq_norm_sq]
  rw [h1, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]

/-- **Cauchy–Schwarz on `L²`:** `∫ ‖f h‖ ≤ ‖f‖ ‖h‖`. -/
theorem integral_norm_mul_le {μ : Measure R2} (f h : Lp ℂ 2 μ) :
    ∫ a, ‖f a * h a‖ ∂μ ≤ ‖f‖ * ‖h‖ := by
  have hf : MemLp (fun a => f a) (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat]; exact Lp.memLp f
  have hh : MemLp (fun a => h a) (ENNReal.ofReal 2) μ := by
    rw [ENNReal.ofReal_ofNat]; exact Lp.memLp h
  have H := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf hh
  simp_rw [norm_mul]
  rwa [integral_norm_rpow_two_rpow_half, integral_norm_rpow_two_rpow_half] at H

/-- `‖f‖_{L²(X)} ≤ |X|^{1/2} C` for `|f| ≤ C` a.e. on `X`. -/
theorem norm_le_of_ae_bound_volX' {R : ℝ} (hXsub : X ⊆ closedBall (0 : R2) R)
    {f : Lp ℂ 2 (volX X)} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ᵐ y ∂volX X, ‖f y‖ ≤ C) :
    ‖f‖ ≤ (volume X).toReal ^ (1 / 2 : ℝ) * C := by
  have := isFiniteMeasure_volX hXsub
  refine (Lp.norm_le_of_ae_bound hC hf).trans (le_of_eq ?_)
  simp only [measureUnivNNReal, Measure.restrict_apply_univ, ENNReal.toReal_ofNat, one_div]
  rfl

/-- **`‖φ‖_{L¹(X)} ≤ |X|^{1/2} ‖φ‖_{L²(X)}`**, for the conjugate. -/
theorem integral_norm_conj_le {R : ℝ} (hXsub : X ⊆ closedBall (0 : R2) R) (φ : Lp ℂ 2 (volX X)) :
    ∫ y, ‖conj (φ y)‖ ∂volX X ≤ (volume X).toReal ^ (1 / 2 : ℝ) * ‖φ‖ := by
  have := isFiniteMeasure_volX hXsub
  have hm1 : MemLp (fun _ : R2 => (1 : ℂ)) 2 (volX X) := memLp_const 1
  set e : Lp ℂ 2 (volX X) := hm1.toLp _ with hedef
  have h := integral_norm_mul_le φ e
  have hc : ∀ᵐ y ∂volX X, (e : R2 → ℂ) y = 1 := hm1.coeFn_toLp
  have hn : ‖e‖ ≤ (volume X).toReal ^ (1 / 2 : ℝ) := by
    have h1 := norm_le_of_ae_bound_volX' hXsub (f := e) zero_le_one
      (hc.mono fun y hy => by rw [hy, norm_one])
    rwa [mul_one] at h1
  calc ∫ y, ‖conj (φ y)‖ ∂volX X = ∫ y, ‖φ y * e y‖ ∂volX X := by
        refine integral_congr_ae (hc.mono fun y hy => ?_)
        simp only
        rw [hy, mul_one, RCLike.norm_conj]
    _ ≤ ‖φ‖ * ‖e‖ := h
    _ ≤ ‖φ‖ * (volume X).toReal ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    _ = _ := mul_comm _ _

/-- **The 2D far field as a plane-wave integral over `X`:**
`A(θ') = ∫_X c_k k² η u · e^{-ik⟨y,θ'⟩}`, `c_k = farFieldCoeff2D k`. -/
theorem lsFarField2D_eq_integral (hX : MeasurableSet X) (k : ℝ) (η u : Lp ℂ 2 (volX X))
    (θ' : R2) :
    lsFarField2D k η u θ' = ∫ y, (farFieldCoeff2D k * ((k ^ 2 : ℝ) : ℂ) * (η : R2 → ℂ) y * u y) *
      Complex.exp (Complex.I * ((-k : ℝ) : ℂ) * ((⟪y, θ'⟫ : ℝ) : ℂ)) ∂volX X := by
  unfold lsFarField2D farField2D lsSource2D
  have hind : ∀ y : R2, Complex.exp (((-(k * ⟪θ', y⟫)) : ℝ) * Complex.I) *
      X.indicator (fun y => ((k ^ 2 : ℝ) : ℂ) * (η : R2 → ℂ) y * u y) y =
      X.indicator (fun y => Complex.exp (((-(k * ⟪θ', y⟫)) : ℝ) * Complex.I) *
        (((k ^ 2 : ℝ) : ℂ) * (η : R2 → ℂ) y * u y)) y := by
    intro y
    by_cases hy : y ∈ X <;> simp [hy]
  simp_rw [hind]
  rw [integral_indicator hX, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have he : Complex.exp (((-(k * ⟪θ', y⟫)) : ℝ) * Complex.I) =
      Complex.exp (Complex.I * ((-k : ℝ) : ℂ) * ((⟪y, θ'⟫ : ℝ) : ℂ)) := by
    rw [real_inner_comm θ' y]
    congr 1
    push_cast
    ring
  simp only
  rw [he]
  ring

/-- The observation weight `c_k k² e^{-ik⟨y,θ'⟩}`, of modulus `|c_k| k²`. -/
def obsWeight (k : ℝ) (θ' y : R2) : ℂ :=
  farFieldCoeff2D k * ((k ^ 2 : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((-k : ℝ) : ℂ) * ((⟪y, θ'⟫ : ℝ) : ℂ))

theorem norm_obsWeight (k : ℝ) (θ' y : R2) :
    ‖obsWeight k θ' y‖ = ‖farFieldCoeff2D k‖ * k ^ 2 := by
  rw [obsWeight, norm_mul, norm_mul, norm_exp_I_mul, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg k)]

theorem continuous_obsWeight (k : ℝ) (θ' : R2) : Continuous (obsWeight k θ') := by
  unfold obsWeight; fun_prop

theorem memLp_obsVec (k : ℝ) (η : Lp ℂ 2 (volX X)) (θ' : R2) :
    MemLp (fun y => conj (obsWeight k θ' y) * conj ((η : R2 → ℂ) y)) 2 (volX X) :=
  memLp_bdd_mul (continuous_obsWeight k θ').star.aestronglyMeasurable
    (fun y => by rw [RCLike.norm_conj, norm_obsWeight]) (Lp.memLp η).star

/-- The `L²(X)` vector `ψ = conj(c_k k² e^{-ik⟨·,θ'⟩} η)` with `A(θ') = ⟨ψ, u⟩`. -/
def obsVec (k : ℝ) (η : Lp ℂ 2 (volX X)) (θ' : R2) : Lp ℂ 2 (volX X) :=
  (memLp_obsVec k η θ').toLp _

/-- **The 2D far field is an `L²` pairing:** `A(θ') = ⟨ψ_{θ'}, u⟩`. -/
theorem lsFarField2D_eq_inner (hX : MeasurableSet X) (k : ℝ) (η u : Lp ℂ 2 (volX X))
    (θ' : R2) : lsFarField2D k η u θ' = inner ℂ (obsVec k η θ') u := by
  rw [lsFarField2D_eq_integral hX, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_obsVec k η θ').coeFn_toLp] with y hy
  change _ = inner ℂ ((memLp_obsVec k η θ').toLp _ y) (u y)
  rw [hy, RCLike.inner_apply, map_mul, RCLike.conj_conj, RCLike.conj_conj, obsWeight]
  ring

theorem norm_obsVec_le (k : ℝ) (η : Lp ℂ 2 (volX X)) (θ' : R2) :
    ‖obsVec k η θ'‖ ≤ ‖farFieldCoeff2D k‖ * k ^ 2 * ‖η‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [(memLp_obsVec k η θ').coeFn_toLp] with y hy
  rw [obsVec, hy, norm_mul, RCLike.norm_conj, RCLike.norm_conj, norm_obsWeight]

/-- The total-field operator norm bound used below: `|X|^{1/2} ‖T‖ |c_k| k² ‖η‖`. -/
def densityBound (k : ℝ) (X : Set R2) (η : Lp ℂ 2 (volX X))
    (T : Lp ℂ 2 (volX X) →L[ℂ] Lp ℂ 2 (volX X)) : ℝ :=
  (volume X).toReal ^ (1 / 2 : ℝ) * ‖T‖ * (‖farFieldCoeff2D k‖ * k ^ 2 * ‖η‖)

/-- **Incident direction:** for fixed `θ'`, `θ ↦ A(T e^{ik⟨·,θ⟩}; θ')` has a plane-wave density
at wavenumber `k` of mass `≤ |X|^{1/2} ‖T‖ |c_k| k² ‖η‖` (density `conj (T* ψ_{θ'})`). -/
theorem hasDensity_inc (hX : MeasurableSet X) {R : ℝ} (hXsub : X ⊆ closedBall (0 : R2) R)
    (k : ℝ) (η : Lp ℂ 2 (volX X)) (T : Lp ℂ 2 (volX X) →L[ℂ] Lp ℂ 2 (volX X)) (θ' : R2) :
    HasDensity (volX X) k (densityBound k X η T)
      (fun θ => lsFarField2D k η (T (incidentPlaneWave2D hXsub k θ)) θ') := by
  have := isFiniteMeasure_volX hXsub
  set φ : Lp ℂ 2 (volX X) := ContinuousLinearMap.adjoint T (obsVec k η θ')
  refine ⟨fun y => conj (φ y), (Lp.memLp φ).star.integrable (by norm_num), ?_, fun θ => ?_⟩
  · refine (integral_norm_conj_le hXsub φ).trans ?_
    have h1 : ‖φ‖ ≤ ‖T‖ * (‖farFieldCoeff2D k‖ * k ^ 2 * ‖η‖) := by
      refine ((ContinuousLinearMap.adjoint T).le_opNorm _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_left (norm_obsVec_le k η θ') (norm_nonneg _)
    rw [densityBound, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  · change lsFarField2D k η (T (incidentPlaneWave2D hXsub k θ)) θ' = ∫ y, conj (φ y) *
      Complex.exp (Complex.I * (k : ℂ) * ((⟪y, θ⟫ : ℝ) : ℂ)) ∂volX X
    rw [lsFarField2D_eq_inner hX, ← ContinuousLinearMap.adjoint_inner_left, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_planeWave2D hXsub k θ).coeFn_toLp] with y hy
    change inner ℂ (φ y) ((memLp_planeWave2D hXsub k θ).toLp _ y) = _
    rw [hy, RCLike.inner_apply, planeWave2D, mul_comm]
    congr 2
    rw [real_inner_comm θ y]
    push_cast
    ring

/-- **Observation direction:** for fixed `u`, `θ' ↦ A(u; θ')` has a plane-wave density at
wavenumber `-k` of mass `≤ |c_k| k² ‖η‖ ‖u‖` (density `c_k k² η u`). -/
theorem hasDensity_obs (hX : MeasurableSet X) (k : ℝ) (η u : Lp ℂ 2 (volX X)) :
    HasDensity (volX X) (-k) (‖farFieldCoeff2D k‖ * k ^ 2 * ‖η‖ * ‖u‖)
      (fun θ' => lsFarField2D k η u θ') := by
  have hint : Integrable (fun y => (η : R2 → ℂ) y * u y) (volX X) :=
    (Lp.memLp η).integrable_mul (Lp.memLp u) (p := 2) (q := 2)
  refine ⟨fun y => farFieldCoeff2D k * ((k ^ 2 : ℝ) : ℂ) * (η : R2 → ℂ) y * u y, ?_, ?_,
    fun θ' => ?_⟩
  · exact (hint.const_mul (farFieldCoeff2D k * ((k ^ 2 : ℝ) : ℂ))).congr
      (Eventually.of_forall fun y => by simp only; ring)
  · have hn : ∀ y, ‖farFieldCoeff2D k * ((k ^ 2 : ℝ) : ℂ) * (η : R2 → ℂ) y * u y‖ =
        ‖farFieldCoeff2D k‖ * k ^ 2 * ‖(η : R2 → ℂ) y * u y‖ := fun y => by
      rw [mul_assoc _ ((η : R2 → ℂ) y), norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg k)]
    simp_rw [hn]
    rw [integral_const_mul, mul_assoc _ ‖η‖]
    exact mul_le_mul_of_nonneg_left (integral_norm_mul_le η u) (by positivity)
  · exact lsFarField2D_eq_integral hX k η u θ'

end FarField

/-! ### Section 8: arcs determine the far field; the arc-to-torus bound for far fields -/

section Torus

variable {k : ℝ} (hk : 0 < k) {X : Set R2} (hX : MeasurableSet X) {R : ℝ}
  (hXsub : X ⊆ closedBall (0 : R2) R)

/-- The far-field data `A_η(θ; θ')` (incident `θ`, observation `θ'`) of the 2D
Lippmann–Schwinger total field. -/
def ffData (η : Lp ℂ 2 (volX X)) (θ θ' : R2) : ℂ :=
  lsFarField2D k η (totalField2D hk hX hXsub η (incidentPlaneWave2D hXsub k θ)) θ'

/-- The total-field operator `(1 - V_k η)⁻¹`. -/
def totalOp (η : Lp ℂ 2 (volX X)) : Lp ℂ 2 (volX X) →L[ℂ] Lp ℂ 2 (volX X) :=
  Ring.inverse (1 - lsOp2D hk hX hXsub η)

include hXsub in
theorem norm_incidentPlaneWave2D_le (θ : R2) :
    ‖incidentPlaneWave2D hXsub k θ‖ ≤ (volume X).toReal ^ (1 / 2 : ℝ) := by
  have h := norm_le_of_ae_bound_volX' hXsub (f := incidentPlaneWave2D hXsub k θ) zero_le_one
    ((memLp_planeWave2D hXsub k θ).coeFn_toLp.mono fun y hy => by
      rw [incidentPlaneWave2D, hy, norm_planeWave2D])
  rwa [mul_one] at h

theorem hasDensity_ffData_inc (η : Lp ℂ 2 (volX X)) (θ' : R2) :
    HasDensity (volX X) k (densityBound k X η (totalOp hk hX hXsub η))
      (fun θ => ffData hk hX hXsub η θ θ') :=
  hasDensity_inc hX hXsub k η (totalOp hk hX hXsub η) θ'

theorem hasDensity_ffData_obs (η : Lp ℂ 2 (volX X)) (θ : R2) :
    HasDensity (volX X) (-k) (densityBound k X η (totalOp hk hX hXsub η))
      (fun θ' => ffData hk hX hXsub η θ θ') := by
  refine (hasDensity_obs hX k η _).mono ?_
  have hu : ‖totalField2D hk hX hXsub η (incidentPlaneWave2D hXsub k θ)‖ ≤
      ‖totalOp hk hX hXsub η‖ * (volume X).toReal ^ (1 / 2 : ℝ) :=
    ((totalOp hk hX hXsub η).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_incidentPlaneWave2D_le hXsub θ) (norm_nonneg _))
  calc ‖farFieldCoeff2D k‖ * k ^ 2 * ‖η‖ *
        ‖totalField2D hk hX hXsub η (incidentPlaneWave2D hXsub k θ)‖
      ≤ ‖farFieldCoeff2D k‖ * k ^ 2 * ‖η‖ *
          (‖totalOp hk hX hXsub η‖ * (volume X).toReal ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
    _ = densityBound k X η (totalOp hk hX hXsub η) := by rw [densityBound]; ring

include hX hXsub in
theorem ae_norm_le_volX : ∀ᵐ y ∂volX X, ‖y‖ ≤ R := by
  filter_upwards [ae_restrict_mem hX] with y hy
  simpa using hXsub hy

/-- **Arc-to-torus bound for far-field differences (any `L²` contrasts).** If the far fields of
`η₁, η₂ ∈ L²(X)` differ by at most `δ` for incident `θ` in the open arc `{|θ - p| < ε}` and
observation `θ'` in the open arc `{|θ' - p'| < ε'}`, then everywhere on `S¹ × S¹`
`|A₁ - A₂| ≤ holderStep κ C (holderStep κ' C δ)`, `C = (K₁ + K₂) e^{|k| 2R e}`,
`Kⱼ = |X|^{1/2} ‖(1 - V_k ηⱼ)⁻¹‖ |c_k| k² ‖ηⱼ‖`. -/
theorem norm_ffData_sub_le_of_arcs (hR : 0 ≤ R) (η₁ η₂ : Lp ℂ 2 (volX X)) {p p' : R2}
    (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1) {ε ε' δ : ℝ} (hε : 0 < ε) (hε' : 0 < ε') (hδ : 0 ≤ δ)
    (harcs : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → dist θ p < ε → dist θ' p' < ε' →
      ‖ffData hk hX hXsub η₁ θ θ' - ffData hk hX hXsub η₂ θ θ'‖ ≤ δ)
    (θ θ' : R2) (hθ : ‖θ‖ = 1) (hθ' : ‖θ'‖ = 1) :
    ‖ffData hk hX hXsub η₁ θ θ' - ffData hk hX hXsub η₂ θ θ'‖ ≤
      holderStep (arcExponent ε)
        ((densityBound k X η₁ (totalOp hk hX hXsub η₁) +
          densityBound k X η₂ (totalOp hk hX hXsub η₂)) * stripConst k R)
        (holderStep (arcExponent ε')
          ((densityBound k X η₁ (totalOp hk hX hXsub η₁) +
            densityBound k X η₂ (totalOp hk hX hXsub η₂)) * stripConst k R) δ) :=
  norm_le_of_arcs hR (ae_norm_le_volX hX hXsub) k
    (fun θ θ' => ffData hk hX hXsub η₁ θ θ' - ffData hk hX hXsub η₂ θ θ')
    (fun θ' _ => (hasDensity_ffData_inc hk hX hXsub η₁ θ').sub
      (hasDensity_ffData_inc hk hX hXsub η₂ θ'))
    (fun θ _ => (hasDensity_ffData_obs hk hX hXsub η₁ θ).sub
      (hasDensity_ffData_obs hk hX hXsub η₂ θ))
    hp hp' hε hε' hδ harcs θ θ' hθ hθ'

/-- **Arcs determine the far field (any `L²` contrasts, no resonance hypothesis).** Far fields
that agree for incident `θ` in an open arc and observation `θ'` in an open arc of `S¹` agree on
all of `S¹ × S¹`. -/
theorem ffData_eq_of_arcs (hR : 0 ≤ R) (η₁ η₂ : Lp ℂ 2 (volX X)) {p p' : R2}
    (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1) {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    (harcs : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → dist θ p < ε → dist θ' p' < ε' →
      ffData hk hX hXsub η₁ θ θ' = ffData hk hX hXsub η₂ θ θ')
    (θ θ' : R2) (hθ : ‖θ‖ = 1) (hθ' : ‖θ'‖ = 1) :
    ffData hk hX hXsub η₁ θ θ' = ffData hk hX hXsub η₂ θ θ' := by
  have h := norm_ffData_sub_le_of_arcs hk hX hXsub hR η₁ η₂ hp hp' hε hε' le_rfl
    (fun θ θ' h1 h2 h3 h4 => by rw [harcs θ θ' h1 h2 h3 h4, sub_self, norm_zero]) θ θ' hθ hθ'
  rw [holderStep_zero (arcExponent_pos ε'), holderStep_zero (arcExponent_pos ε)] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

end Torus

/-! ### Section 9: passive bounded contrasts on `D_ρ`: explicit constants -/

section ExplicitDefs

variable {ρ : ℝ} (k : ℝ) (hρ : 0 < ρ)

/-- The far-field difference bound `2 |D_ρ|^{1/2} Λ |c_k| k² |D_ρ|^{1/2} M`,
`Λ = explicitResolventBound2D k hρ M`. -/
def arcFarFieldBound2D (M : ℝ≥0) : ℝ :=
  2 * ((volume (ballX ρ)).toReal ^ (1 / 2 : ℝ) * explicitResolventBound2D k hρ M *
    (‖farFieldCoeff2D k‖ * k ^ 2 * ((volume (ballX ρ)).toReal ^ (1 / 2 : ℝ) * M)))

/-- The arc constant `C = 1 + arcFarFieldBound2D · e^{k 2ρ e}` (`≥ 1`). -/
def arcConst2D (M : ℝ≥0) : ℝ := 1 + arcFarFieldBound2D k hρ M * stripConst k ρ

/-- The combined Hölder exponent `κ = κ(ε') κ(ε)` of the two arc steps. -/
def arcExp2D (ε ε' : ℝ) : ℝ := arcExponent ε' * arcExponent ε

/-- **The arc rate** `δ ↦ δ^κ C^{1-κ}`. -/
def arcRate2D (M : ℝ≥0) (ε ε' δ : ℝ) : ℝ := holderStep (arcExp2D ε ε') (arcConst2D k hρ M) δ

end ExplicitDefs

section Explicit

variable {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ)

include hk in
theorem arcFarFieldBound2D_nonneg (M : ℝ≥0) : 0 ≤ arcFarFieldBound2D k hρ M := by
  have hΛ := (explicitResolventBound2D_pos hρ hk M.2).le
  have hV := Real.rpow_nonneg (ENNReal.toReal_nonneg (a := volume (ballX ρ))) (1 / 2 : ℝ)
  have hM := M.2
  unfold arcFarFieldBound2D
  have : 0 ≤ ‖farFieldCoeff2D k‖ * k ^ 2 * ((volume (ballX ρ)).toReal ^ (1 / 2 : ℝ) * M) :=
    mul_nonneg (by positivity) (mul_nonneg hV hM)
  exact mul_nonneg zero_le_two (mul_nonneg (mul_nonneg hV hΛ) this)

include hk in
theorem one_le_arcConst2D (M : ℝ≥0) : 1 ≤ arcConst2D k hρ M := by
  have := arcFarFieldBound2D_nonneg hk hρ M
  have := stripConst_pos k ρ
  unfold arcConst2D; nlinarith

theorem arcExp2D_pos (ε ε' : ℝ) : 0 < arcExp2D ε ε' :=
  mul_pos (arcExponent_pos _) (arcExponent_pos _)

theorem arcExp2D_le_one (ε ε' : ℝ) : arcExp2D ε ε' ≤ 1 :=
  calc arcExp2D ε ε' ≤ 1 * 1 := mul_le_mul (arcExponent_le_one _) (arcExponent_le_one _)
        (arcExponent_pos _).le zero_le_one
    _ = 1 := one_mul 1

/-- The far-field data of a contrast `η` on `D_ρ`. -/
def ffData2D (ρ : ℝ) (η : ℂ → ℂ) (θ θ' : R2) : ℂ :=
  ffData hk (measurableSet_ballX ρ) (ballX_subset ρ) (contrastLp ρ η) θ θ'

theorem ffData2D_eq (η : ℂ → ℂ) (θ θ' : R2) :
    ffData2D hk ρ η θ θ' = lsFarField2D k (contrastLp ρ η) (totalField2D hk (measurableSet_ballX ρ)
      (ballX_subset ρ) (contrastLp ρ η) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ' := rfl

include hρ in
theorem densityBound_le {η : ℂ → ℂ} (h : IsBddc ρ η) {M : ℝ≥0} (hM : ∀ z, ‖η z‖ ≤ M)
    (hp : ∀ z, 0 ≤ (η z).im) :
    densityBound k (ballX ρ) (contrastLp ρ η)
        (totalOp hk (measurableSet_ballX ρ) (ballX_subset ρ) (contrastLp ρ η)) ≤
      arcFarFieldBound2D k hρ M / 2 := by
  have hΛ : ‖totalOp hk (measurableSet_ballX ρ) (ballX_subset ρ) (contrastLp ρ η)‖ ≤
      explicitResolventBound2D k hρ M :=
    norm_lsResolvent2D_le_explicit hk (measurableSet_ballX ρ) (ballX_subset ρ) hρ
      (contrastLp ρ η) M.2 (contrastLp_bdd_of_isBddc h hM) (contrastLp_passive_of_isBddc h hp)
  have hη : ‖contrastLp ρ η‖ ≤ (volume (ballX ρ)).toReal ^ (1 / 2 : ℝ) * M :=
    norm_le_of_ae_bound_volX' (ballX_subset ρ) M.2 (contrastLp_bdd_of_isBddc h hM)
  have hV := Real.rpow_nonneg (ENNReal.toReal_nonneg (a := volume (ballX ρ))) (1 / 2 : ℝ)
  rw [arcFarFieldBound2D, mul_div_cancel_left₀ _ two_ne_zero, densityBound]
  refine mul_le_mul (mul_le_mul_of_nonneg_left hΛ hV)
    (mul_le_mul_of_nonneg_left hη (by positivity)) (by positivity)
    (mul_nonneg hV (explicitResolventBound2D_pos hρ hk M.2).le)

/-- **Explicit arc-to-torus bound (passive bounded contrasts).** If `η₁, η₂` are bounded,
measurable, supported in `D_ρ`, passive, with `|ηⱼ| ≤ M`, and their far fields differ by at most
`δ` for `θ` in the open arc `{|θ - p| < ε}` and `θ'` in `{|θ' - p'| < ε'}`, then on all of
`S¹ × S¹` they differ by at most `arcRate2D δ = δ^κ C^{1-κ}`. -/
theorem norm_ffData2D_sub_le_arcRate {η₁ η₂ : ℂ → ℂ} (h₁ : IsBddc ρ η₁) (h₂ : IsBddc ρ η₂)
    (M : ℝ≥0) (hM₁ : ∀ z, ‖η₁ z‖ ≤ M) (hM₂ : ∀ z, ‖η₂ z‖ ≤ M) (hp₁ : ∀ z, 0 ≤ (η₁ z).im)
    (hp₂ : ∀ z, 0 ≤ (η₂ z).im) {p p' : R2} (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1) {ε ε' δ : ℝ}
    (hε : 0 < ε) (hε' : 0 < ε') (hδ : 0 ≤ δ)
    (harcs : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → dist θ p < ε → dist θ' p' < ε' →
      ‖ffData2D hk ρ η₁ θ θ' - ffData2D hk ρ η₂ θ θ'‖ ≤ δ)
    (θ θ' : R2) (hθ : ‖θ‖ = 1) (hθ' : ‖θ'‖ = 1) :
    ‖ffData2D hk ρ η₁ θ θ' - ffData2D hk ρ η₂ θ θ'‖ ≤ arcRate2D k hρ M ε ε' δ := by
  have h := norm_ffData_sub_le_of_arcs hk (measurableSet_ballX ρ) (ballX_subset ρ) hρ.le
    (contrastLp ρ η₁) (contrastLp ρ η₂) hp hp' hε hε' hδ harcs θ θ' hθ hθ'
  set K := densityBound k (ballX ρ) (contrastLp ρ η₁)
      (totalOp hk (measurableSet_ballX ρ) (ballX_subset ρ) (contrastLp ρ η₁)) +
    densityBound k (ballX ρ) (contrastLp ρ η₂)
      (totalOp hk (measurableSet_ballX ρ) (ballX_subset ρ) (contrastLp ρ η₂))
  have hK : K ≤ arcFarFieldBound2D k hρ M := by
    have := densityBound_le hk hρ h₁ hM₁ hp₁
    have := densityBound_le hk hρ h₂ hM₂ hp₂
    linarith
  have hK0 : 0 ≤ K := by
    have h1 := (hasDensity_ffData_inc hk (measurableSet_ballX ρ) (ballX_subset ρ)
      (contrastLp ρ η₁) θ').nonneg
    have h2 := (hasDensity_ffData_inc hk (measurableSet_ballX ρ) (ballX_subset ρ)
      (contrastLp ρ η₂) θ').nonneg
    linarith
  have hs := stripConst_pos k ρ
  have hC0 : 0 ≤ K * stripConst k ρ := mul_nonneg hK0 hs.le
  have hC : K * stripConst k ρ ≤ arcConst2D k hρ M := by
    unfold arcConst2D
    nlinarith
  have hCpos : 0 < arcConst2D k hρ M := lt_of_lt_of_le one_pos (one_le_arcConst2D hk hρ M)
  have hin := holderStep_mono (arcExponent_pos ε').le (arcExponent_le_one ε') hC0 hC hδ le_rfl
  refine h.trans ((holderStep_mono (arcExponent_pos ε).le (arcExponent_le_one ε) hC0 hC
    (holderStep_nonneg hC0 hδ) hin).trans (le_of_eq ?_))
  rw [holderStep_holderStep hCpos hδ, arcRate2D, arcExp2D]

end Explicit

/-! ### Section 10: limited-aperture uniqueness and log stability in 2D -/

section Capstones

variable {k ρ : ℝ} (hk : 0 < k)

include hk in
/-- **2D limited-aperture uniqueness (bounded passive contrasts).** Let `η₁, η₂` be bounded
measurable contrasts vanishing outside `D_ρ`, passive. If their far fields agree for incident
directions `θ` in an open arc `{θ ∈ S¹ : |θ - p| < ε}` and observation directions `θ'` in an open
arc `{θ' ∈ S¹ : |θ' - p'| < ε'}`, then `η₁ = η₂` almost everywhere. -/
theorem limitedAperture_uniqueness2D_of_isBddc (hρ : 0 < ρ) {η₁ η₂ : ℂ → ℂ}
    (h₁ : IsBddc ρ η₁) (h₂ : IsBddc ρ η₂) (hp₁ : ∀ z, 0 ≤ (η₁ z).im) (hp₂ : ∀ z, 0 ≤ (η₂ z).im)
    {p p' : R2} (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1) {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    (harcs : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → dist θ p < ε → dist θ' p' < ε' →
      lsFarField2D k (contrastLp ρ η₁) (totalField2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
        (contrastLp ρ η₁) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ' =
      lsFarField2D k (contrastLp ρ η₂) (totalField2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
        (contrastLp ρ η₂) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ') :
    η₁ =ᵐ[volume] η₂ :=
  planeWave_farField_uniqueness2D_of_isBddc hk hρ h₁ h₂ hp₁ hp₂ fun θ θ' hθ hθ' =>
    ffData_eq_of_arcs hk (measurableSet_ballX ρ) (ballX_subset ρ) hρ.le _ _ hp hp' hε hε' harcs
      θ θ' hθ hθ'

include hk in
/-- **2D limited-aperture uniqueness (Lipschitz passive contrasts, pointwise).** -/
theorem limitedAperture_uniqueness2D_of_isLipc (hρ : 0 < ρ) {η₁ η₂ : ℂ → ℂ}
    (h₁ : IsLipc ρ η₁) (h₂ : IsLipc ρ η₂) (hp₁ : ∀ z, 0 ≤ (η₁ z).im) (hp₂ : ∀ z, 0 ≤ (η₂ z).im)
    {p p' : R2} (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1) {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    (harcs : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → dist θ p < ε → dist θ' p' < ε' →
      lsFarField2D k (contrastLp ρ η₁) (totalField2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
        (contrastLp ρ η₁) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ' =
      lsFarField2D k (contrastLp ρ η₂) (totalField2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
        (contrastLp ρ η₂) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ') :
    η₁ = η₂ :=
  planeWave_farField_uniqueness2D_of_isLipc hk hρ h₁ h₂ hp₁ hp₂ fun θ θ' hθ hθ' =>
    ffData_eq_of_arcs hk (measurableSet_ballX ρ) (ballX_subset ρ) hρ.le _ _ hp hp' hε hε' harcs
      θ θ' hθ hθ'

include hk in
/-- **2D limited-aperture stability at the arc rate.** For the class of
`NoisyPlaneWaveExplicitConstant2D` (Lipschitz `L`, `|ηⱼ| ≤ M`, supported in `D_ρ`, passive), if
the far fields differ by at most `δ > 0` for `θ` in the open arc `{|θ - p| < ε}` and `θ'` in
`{|θ' - p'| < ε'}`, and `arcRate2D δ ≤ explicitNoiseLevel2D`, then
`∫ |η₁ - η₂|² ≤ explicitStabilityConst2D · (log (1 / arcRate2D δ))^{-1/22}`. -/
theorem integral_norm_sq_sub_le_arcRate (hρ : 0 < ρ) (L M : ℝ≥0) {η₁ η₂ : ℂ → ℂ}
    (h₁ : IsLipc ρ η₁) (h₂ : IsLipc ρ η₂) (hL₁ : LipschitzWith L η₁) (hL₂ : LipschitzWith L η₂)
    (hM₁ : ∀ z, ‖η₁ z‖ ≤ M) (hM₂ : ∀ z, ‖η₂ z‖ ≤ M) (hp₁ : ∀ z, 0 ≤ (η₁ z).im)
    (hp₂ : ∀ z, 0 ≤ (η₂ z).im) {p p' : R2} (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1) {ε ε' δ : ℝ}
    (hε : 0 < ε) (hε' : 0 < ε') (hδ : 0 < δ)
    (hlevel : arcRate2D k hρ M ε ε' δ ≤ explicitNoiseLevel2D hk hρ M)
    (harcs : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → dist θ p < ε → dist θ' p' < ε' →
      ‖lsFarField2D k (contrastLp ρ η₁) (totalField2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
          (contrastLp ρ η₁) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ' -
        lsFarField2D k (contrastLp ρ η₂) (totalField2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
          (contrastLp ρ η₂) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ'‖ ≤ δ) :
    ∫ z, ‖η₁ z - η₂ z‖ ^ 2 ≤
      explicitStabilityConst2D hk hρ L M *
        (Real.log (arcRate2D k hρ M ε ε' δ)⁻¹) ^ (-(1 / 22 : ℝ)) := by
  have hC : 0 < arcConst2D k hρ M := lt_of_lt_of_le one_pos (one_le_arcConst2D hk hρ M)
  have hpos : 0 < arcRate2D k hρ M ε ε' δ :=
    mul_pos (Real.rpow_pos_of_pos hδ _) (Real.rpow_pos_of_pos hC _)
  exact integral_norm_sq_sub_le_log_rate_explicit_const hk hρ L M η₁ η₂ h₁ h₂ hL₁ hL₂ hM₁ hM₂
    hp₁ hp₂ _ hpos hlevel fun θ θ' hθ hθ' =>
      norm_ffData2D_sub_le_arcRate hk hρ (isBddc_of_isLipc h₁) (isBddc_of_isLipc h₂) M hM₁ hM₂
        hp₁ hp₂ hp hp' hε hε' hδ.le harcs θ θ' hθ hθ'

/-- The arc noise level: `min ((δ₀ / C^{1-κ})^{1/κ}) ((C^{1-κ})^{-2/κ})`, `δ₀` the full-aperture
level `explicitNoiseLevel2D`. -/
def arcNoiseLevel2D (hρ : 0 < ρ) (M : ℝ≥0) (ε ε' : ℝ) : ℝ :=
  min ((explicitNoiseLevel2D hk hρ M / arcConst2D k hρ M ^ (1 - arcExp2D ε ε')) ^ (arcExp2D ε ε')⁻¹)
    ((arcConst2D k hρ M ^ (1 - arcExp2D ε ε'))⁻¹ ^ (arcExp2D ε ε' / 2)⁻¹)

/-- The arc stability constant `explicitStabilityConst2D · (κ/2)^{-1/22}`. -/
def arcStabilityConst2D (hρ : 0 < ρ) (L M : ℝ≥0) (ε ε' : ℝ) : ℝ :=
  explicitStabilityConst2D hk hρ L M * (arcExp2D ε ε' / 2) ^ (-(1 / 22 : ℝ))

include hk in
/-- **2D limited-aperture logarithmic stability.** For the class of
`NoisyPlaneWaveExplicitConstant2D` (Lipschitz `L`, `|ηⱼ| ≤ M`, supported in `D_ρ`, passive), if
the far fields differ by at most `δ` for incident `θ` in the open arc `{|θ - p| < ε}` and
observation `θ'` in the open arc `{|θ' - p'| < ε'}` of `S¹`, and
`0 < δ ≤ arcNoiseLevel2D`, then
`∫ |η₁ - η₂|² ≤ arcStabilityConst2D · (log (1/δ))^{-1/22}`. All constants are closed forms in
`k, ρ, L, M, ε, ε'`. -/
theorem integral_norm_sq_sub_le_log_of_arcs (hρ : 0 < ρ) (L M : ℝ≥0) {η₁ η₂ : ℂ → ℂ}
    (h₁ : IsLipc ρ η₁) (h₂ : IsLipc ρ η₂) (hL₁ : LipschitzWith L η₁) (hL₂ : LipschitzWith L η₂)
    (hM₁ : ∀ z, ‖η₁ z‖ ≤ M) (hM₂ : ∀ z, ‖η₂ z‖ ≤ M) (hp₁ : ∀ z, 0 ≤ (η₁ z).im)
    (hp₂ : ∀ z, 0 ≤ (η₂ z).im) {p p' : R2} (hp : ‖p‖ = 1) (hp' : ‖p'‖ = 1) {ε ε' δ : ℝ}
    (hε : 0 < ε) (hε' : 0 < ε') (hδ : 0 < δ) (hδle : δ ≤ arcNoiseLevel2D hk hρ M ε ε')
    (harcs : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → dist θ p < ε → dist θ' p' < ε' →
      ‖lsFarField2D k (contrastLp ρ η₁) (totalField2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
          (contrastLp ρ η₁) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ' -
        lsFarField2D k (contrastLp ρ η₂) (totalField2D hk (measurableSet_ballX ρ) (ballX_subset ρ)
          (contrastLp ρ η₂) (incidentPlaneWave2D (ballX_subset ρ) k θ)) θ'‖ ≤ δ) :
    ∫ z, ‖η₁ z - η₂ z‖ ^ 2 ≤
      arcStabilityConst2D hk hρ L M ε ε' * (Real.log δ⁻¹) ^ (-(1 / 22 : ℝ)) := by
  set κ := arcExp2D ε ε' with hκdef
  set C := arcConst2D k hρ M with hCdef
  set A := C ^ (1 - κ) with hAdef
  set N := explicitNoiseLevel2D hk hρ M with hNdef
  have hκ0 : 0 < κ := arcExp2D_pos ε ε'
  have hκ1 : κ ≤ 1 := arcExp2D_le_one ε ε'
  have hC1 : 1 ≤ C := one_le_arcConst2D hk hρ M
  have hA1 : 1 ≤ A := Real.one_le_rpow hC1 (by linarith)
  have hA0 : 0 < A := lt_of_lt_of_le one_pos hA1
  have hN0 : 0 < N := explicitNoiseLevel2D_pos hk hρ M
  have hN1 : N < 1 := explicitNoiseLevel2D_lt_one hk hρ M
  have hδ1 : δ ≤ (N / A) ^ κ⁻¹ := hδle.trans (min_le_left _ _)
  have hδ2 : δ ≤ A⁻¹ ^ (κ / 2)⁻¹ := hδle.trans (min_le_right _ _)
  have hr : arcRate2D k hρ M ε ε' δ = δ ^ κ * A := rfl
  -- the arc rate is below the full-aperture level
  have hlevel : arcRate2D k hρ M ε ε' δ ≤ N := by
    have h1 : δ ^ κ ≤ N / A := by
      have := Real.rpow_le_rpow hδ.le hδ1 hκ0.le
      rwa [Real.rpow_inv_rpow (div_pos hN0 hA0).le hκ0.ne'] at this
    rw [hr]
    calc δ ^ κ * A ≤ N / A * A := mul_le_mul_of_nonneg_right h1 hA0.le
      _ = N := div_mul_cancel₀ N hA0.ne'
  -- and below `δ^{κ/2}`
  have hhalf : δ ^ (κ / 2) * A ≤ 1 := by
    have := Real.rpow_le_rpow hδ.le hδ2 (by linarith : (0 : ℝ) ≤ κ / 2)
    rw [Real.rpow_inv_rpow (inv_nonneg.mpr hA0.le) (by linarith : κ / 2 ≠ 0)] at this
    calc δ ^ (κ / 2) * A ≤ A⁻¹ * A := mul_le_mul_of_nonneg_right this hA0.le
      _ = 1 := inv_mul_cancel₀ hA0.ne'
  have hsplit : δ ^ κ = δ ^ (κ / 2) * δ ^ (κ / 2) := by
    rw [← Real.rpow_add hδ]; ring_nf
  have hrpos : 0 < arcRate2D k hρ M ε ε' δ := by
    rw [hr]; exact mul_pos (Real.rpow_pos_of_pos hδ _) hA0
  have hrle : arcRate2D k hρ M ε ε' δ ≤ δ ^ (κ / 2) := by
    rw [hr, hsplit, mul_assoc]
    have := Real.rpow_pos_of_pos hδ (κ / 2)
    calc δ ^ (κ / 2) * (δ ^ (κ / 2) * A) ≤ δ ^ (κ / 2) * 1 :=
          mul_le_mul_of_nonneg_left hhalf this.le
      _ = δ ^ (κ / 2) := mul_one _
  -- `δ < 1`
  have hδlt : δ < 1 := by
    by_contra hge
    have h1 : 1 ≤ δ ^ κ := Real.one_le_rpow (not_lt.mp hge) hκ0.le
    have h2 : δ ^ κ ≤ arcRate2D k hρ M ε ε' δ := by
      rw [hr]; exact le_mul_of_one_le_right (Real.rpow_pos_of_pos hδ _).le hA1
    linarith [hlevel]
  have hlogpos : 0 < Real.log δ⁻¹ := Real.log_pos (one_lt_inv₀ hδ |>.mpr hδlt)
  have hlogle : κ / 2 * Real.log δ⁻¹ ≤ Real.log (arcRate2D k hρ M ε ε' δ)⁻¹ := by
    have hpow : Real.log (δ ^ (κ / 2))⁻¹ = κ / 2 * Real.log δ⁻¹ := by
      rw [← Real.inv_rpow hδ.le, Real.log_rpow (inv_pos.mpr hδ)]
    rw [← hpow]
    exact Real.log_le_log (inv_pos.mpr (Real.rpow_pos_of_pos hδ _))
      ((inv_le_inv₀ (Real.rpow_pos_of_pos hδ _) hrpos).mpr hrle)
  have hmain := integral_norm_sq_sub_le_arcRate hk hρ L M h₁ h₂ hL₁ hL₂ hM₁ hM₂ hp₁ hp₂ hp hp'
    hε hε' hδ hlevel harcs
  have hS := explicitStabilityConst2D_nonneg hk hρ L M
  have hmono : (Real.log (arcRate2D k hρ M ε ε' δ)⁻¹) ^ (-(1 / 22 : ℝ)) ≤
      (κ / 2 * Real.log δ⁻¹) ^ (-(1 / 22 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos (by linarith) hlogpos) hlogle (by norm_num)
  refine hmain.trans ((mul_le_mul_of_nonneg_left hmono hS).trans (le_of_eq ?_))
  rw [Real.mul_rpow (by linarith) hlogpos.le, arcStabilityConst2D, ← hκdef]
  ring

end Capstones

end MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability
