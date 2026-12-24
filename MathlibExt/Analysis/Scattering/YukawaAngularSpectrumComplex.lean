/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.YukawaAngularSpectrum
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The Weyl representation of the Yukawa kernel for complex `α`, `Re α > 0`

Rung R2b-3 of the far-to-near-field estimate in the noisy diffraction tomography line. Rung R2b-2
(`YukawaAngularSpectrum`) proved, for real `a > 0` and `x₃ ≠ 0`,

  `∫_{ℝ²} e^{-2πi⟨x', ξ⟩} e^{-aρ}/(4πρ) dx' = e^{-|x₃| s}/(2s)`,  `s = √(a² + 4π²|ξ|²)`,

and the Weyl formula by Fourier inversion. Here `a` becomes a complex `α` with `Re α > 0`, the
square root being the principal one, `s(α, ξ) = (α² + 4π²|ξ|²)^{1/2}` (`rateC`). Since
`α² + 4π²|ξ|²` stays in the slit plane `ℂ \ (-∞, 0]`, `s` is holomorphic in `α` with `Re s > 0`.

## Main results

* `quadric_mem_slitPlane`: `α² + c ∈ slitPlane` for `Re α > 0`, `c ≥ 0`.
* `rateC_ofReal`: `rateC a ξ = transverseRate a ξ` for real `a > 0`.
* `re_rateC_sq_ge`: `(Re s)² ≥ λ ((Re α)² + 4π²|ξ|²)`, `λ = (Re α)² / (2 (Im α)² + (Re α)²)`;
  the decay of the complex angular spectrum is controlled by a real one.
* `fourier_yukawaC`: `𝓕 (yukawaC α · x₃) ξ = angularSpectrumC α x₃ ξ` for every `Re α > 0`,
  `x₃ ≠ 0`: both sides are holomorphic on the right half-plane (`differentiableAt_fourier_yukawaC`,
  `differentiableAt_angularSpectrumC`) and agree on `(0, ∞)` (R2b-2), so the identity theorem
  applies.
* `integrable_yukawaC`, `continuous_yukawaC`, `integrable_angularSpectrumC`.
* `yukawaC_eq_integral_angularSpectrumC`: the Weyl representation
  `e^{-αρ}/(4πρ) = ∫_{ℝ²} e^{2πi⟨ξ, x'⟩} e^{-|x₃| s(α, ξ)} / (2 s(α, ξ)) dξ`, every `x'`.

## Not in this file (rung R2b-4)

The boundary value `α = γ - ik`, `γ → 0⁺`, where `s → -i√(k² - |2πξ|²)` (propagating) or
`√(|2πξ|² - k²)` (evanescent), and the convolution with a contrast.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.YukawaAngularSpectrumComplex

open MeasureTheory Set Complex Filter Topology Metric FourierTransform
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.YukawaAngularSpectrum

/-! ### Holomorphic parametric integrals (as in `DampedGreen2D`, PR #757) -/

section Holo

variable {β : Type*} [MeasurableSpace β] {μ : Measure β}

private theorem aestronglyMeasurable_deriv' {F : ℂ → β → ℂ} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hF_meas : ∀ z ∈ ball z₀ R, AEStronglyMeasurable (F z) μ)
    (hF_diff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z => F z x) (ball z₀ R)) :
    AEStronglyMeasurable (fun x => deriv (fun z => F z x) z₀) μ := by
  set h : ℕ → ℂ := fun n => (((R / 2) * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) with hh
  have hpos : ∀ n : ℕ, 0 < (R / 2) * (1 / ((n : ℝ) + 1)) := fun n => by positivity
  have hmem : ∀ n, z₀ + h n ∈ ball z₀ R := fun n => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hh, Complex.norm_real,
      Real.norm_of_nonneg (hpos n).le]
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    nlinarith
  have hlim : Tendsto h atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h1 : Tendsto (fun n : ℕ => (R / 2) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (R / 2)
        rwa [mul_zero] at this
      have := (continuous_ofReal.tendsto 0).comp h1
      rw [ofReal_zero] at this
      exact this
    · simp only [mem_compl_iff, mem_singleton_iff, hh, ofReal_eq_zero]
      exact (hpos n).ne'
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n x => (h n)⁻¹ • (F (z₀ + h n) x - F z₀ x)) (fun n => ?_) ?_
  · exact (((hF_meas _ (hmem n)).sub (hF_meas _ (mem_ball_self hR))).const_smul (h n)⁻¹ :)
  · filter_upwards [hF_diff] with x hx
    have hd : HasDerivAt (fun z => F z x) (deriv (fun z => F z x) z₀) z₀ :=
      ((hx z₀ (mem_ball_self hR)).differentiableAt (isOpen_ball.mem_nhds
        (mem_ball_self hR))).hasDerivAt
    exact hd.tendsto_slope_zero.comp hlim

private theorem hasDerivAt_integral_of_holo' {F : ℂ → β → ℂ} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hF_meas : ∀ z ∈ ball z₀ R, AEStronglyMeasurable (F z) μ)
    (hF_diff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z => F z x) (ball z₀ R))
    {bound : β → ℝ} (hbound : ∀ᵐ x ∂μ, ∀ z ∈ ball z₀ R, ‖F z x‖ ≤ bound x)
    (hbound_int : Integrable bound μ) :
    HasDerivAt (fun z => ∫ x, F z x ∂μ) (∫ x, deriv (fun z => F z x) z₀ ∂μ) z₀ := by
  have hR2 : 0 < R / 2 := by positivity
  have hR4 : 0 < R / 4 := by positivity
  have hsub : ∀ z ∈ ball z₀ (R / 2), closedBall z (R / 4) ⊆ ball z₀ R := by
    intro z hz w hw
    rw [mem_ball] at hz ⊢; rw [mem_closedBall] at hw
    calc dist w z₀ ≤ dist w z + dist z z₀ := dist_triangle _ _ _
      _ < R := by linarith
  have hint : Integrable (F z₀) μ :=
    hbound_int.mono' (hF_meas _ (mem_ball_self hR))
      (hbound.mono fun x hx => hx z₀ (mem_ball_self hR))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun x => bound x / (R / 4))
    (ball_mem_nhds z₀ hR2) ?_ hint (F' := fun z x => deriv (fun z => F z x) z)
    (aestronglyMeasurable_deriv' hR hF_meas hF_diff) ?_ (hbound_int.div_const _) ?_).2
  · filter_upwards [ball_mem_nhds z₀ hR] with z hz using hF_meas z hz
  · filter_upwards [hF_diff, hbound] with x hx hb
    intro z hz
    refine norm_deriv_le_of_forall_mem_sphere_norm_le hR4 ?_ fun w hw => ?_
    · refine (hx.mono ?_).diffContOnCl_ball (le_refl _)
      exact hsub z hz
    · exact hb w (hsub z hz (sphere_subset_closedBall hw))
  · filter_upwards [hF_diff] with x hx
    intro z hz
    have hzR : z ∈ ball z₀ R := hsub z hz (mem_closedBall_self hR4.le)
    exact ((hx z hzR).differentiableAt (isOpen_ball.mem_nhds hzR)).hasDerivAt

end Holo

/-! ### Definitions -/

/-- The complex Yukawa kernel `e^{-αρ}/(4πρ)`, `ρ = √(‖x'‖² + x₃²)`. -/
def yukawaC (α : ℂ) (x : R2) (x₃ : ℝ) : ℂ :=
  Complex.exp (-α * (dist3 x x₃ : ℂ)) / ((4 * Real.pi * dist3 x x₃ : ℝ) : ℂ)

/-- The complex transverse rate `s(α, ξ) = (α² + 4π²‖ξ‖²)^{1/2}` (principal branch). -/
def rateC (α : ℂ) (ξ : R2) : ℂ := (α ^ 2 + ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)) ^ (2⁻¹ : ℂ)

/-- The complex angular spectrum `e^{-|x₃| s(α, ξ)} / (2 s(α, ξ))`. -/
def angularSpectrumC (α : ℂ) (x₃ : ℝ) (ξ : R2) : ℂ :=
  Complex.exp (-((|x₃| : ℝ) : ℂ) * rateC α ξ) / (2 * rateC α ξ)

/-! ### The principal square root -/

section Rate

/-- `α² + c` lies in the slit plane for `Re α > 0`, `c ≥ 0`. -/
theorem quadric_mem_slitPlane {α : ℂ} (hα : 0 < α.re) {c : ℝ} (hc : 0 ≤ c) :
    α ^ 2 + (c : ℂ) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases him : α.im = 0
  · left
    simp only [add_re, ofReal_re, pow_two, mul_re, him, mul_zero, sub_zero]
    nlinarith
  · right
    simp only [add_im, ofReal_im, add_zero, pow_two, mul_im]
    intro h
    have : α.re * α.im = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hα.ne' h1
    · exact him h1

theorem rateC_sq (α : ℂ) (ξ : R2) :
    rateC α ξ ^ 2 = α ^ 2 + ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) :=
  cpow_ofNat_inv_pow _ 2

/-- For real `a > 0` the complex rate is the real one. -/
theorem rateC_ofReal {a : ℝ} (ha : 0 < a) (ξ : R2) :
    rateC (a : ℂ) ξ = (transverseRate a ξ : ℂ) := by
  rw [rateC, transverseRate, Real.sqrt_eq_rpow, ← one_div,
    ofReal_cpow (by positivity)]
  push_cast
  ring_nf

/-- `(Re s)² = (‖q‖ + Re q)/2` for the principal root `s` of `q`. -/
theorem re_rateC_sq (α : ℂ) (ξ : R2) :
    (rateC α ξ).re ^ 2 =
      (‖α ^ 2 + ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)‖ +
        (α ^ 2 + ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)).re) / 2 := by
  rw [rateC, cpow_inv_two_re, Real.sq_sqrt]
  have := abs_re_le_norm (α ^ 2 + ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ))
  have := neg_abs_le (α ^ 2 + ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)).re
  linarith

/-- The decay constant `λ(α) = (Re α)² / (2 (Im α)² + (Re α)²) ∈ (0, 1]`. -/
def decayRatio (α : ℂ) : ℝ := α.re ^ 2 / (2 * α.im ^ 2 + α.re ^ 2)

theorem decayRatio_pos {α : ℂ} (hα : 0 < α.re) : 0 < decayRatio α := by
  unfold decayRatio; positivity

/-- **Decay of the complex rate:** `(Re s(α, ξ))² ≥ λ(α) s(Re α, ξ)²`. -/
theorem re_rateC_sq_ge {α : ℂ} (hα : 0 < α.re) (ξ : R2) :
    decayRatio α * transverseRate α.re ξ ^ 2 ≤ (rateC α ξ).re ^ 2 := by
  set c : ℝ := 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 with hcdef
  have hc : 0 ≤ c := by positivity
  set q : ℂ := α ^ 2 + (c : ℂ) with hq
  have hqre : q.re = α.re ^ 2 - α.im ^ 2 + c := by
    simp [hq, pow_two, mul_re]
  have hnα : ‖α ^ 2‖ = α.re ^ 2 + α.im ^ 2 := by
    rw [norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h1 : α.re ^ 2 + α.im ^ 2 - c ≤ ‖q‖ := by
    have : ‖α ^ 2‖ ≤ ‖q‖ + ‖(c : ℂ)‖ := by
      calc ‖α ^ 2‖ = ‖q - (c : ℂ)‖ := by rw [hq, add_sub_cancel_right]
        _ ≤ ‖q‖ + ‖(c : ℂ)‖ := norm_sub_le _ _
    rw [Complex.norm_real, Real.norm_of_nonneg hc] at this
    linarith
  have h2 : q.re ≤ ‖q‖ := re_le_norm q
  rw [re_rateC_sq, transverseRate_sq, decayRatio]
  rw [← hcdef, ← hq]
  set X : ℝ := (‖q‖ + q.re) / 2 with hX
  have hXA : α.re ^ 2 ≤ X := by rw [hX]; linarith
  have hXB : α.re ^ 2 - α.im ^ 2 + c ≤ X := by rw [hX]; linarith
  have hD : 0 < 2 * α.im ^ 2 + α.re ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hD]
  have e1 := mul_le_mul_of_nonneg_left hXB (sq_nonneg α.re)
  have e2 := mul_le_mul_of_nonneg_left hXA (by positivity : (0 : ℝ) ≤ 2 * α.im ^ 2)
  nlinarith [sq_nonneg α.re, sq_nonneg α.im, mul_nonneg (sq_nonneg α.re) (sq_nonneg α.im)]

theorem re_rateC_ge {α : ℂ} (hα : 0 < α.re) (ξ : R2) :
    Real.sqrt (decayRatio α) * transverseRate α.re ξ ≤ (rateC α ξ).re := by
  have hre : 0 ≤ (rateC α ξ).re := by rw [rateC, cpow_inv_two_re]; exact Real.sqrt_nonneg _
  rw [← Real.sqrt_sq hre, ← Real.sqrt_sq (transverseRate_pos hα ξ).le, ← Real.sqrt_mul
    (decayRatio_pos hα).le]
  exact Real.sqrt_le_sqrt (re_rateC_sq_ge hα ξ)

theorem re_rateC_pos {α : ℂ} (hα : 0 < α.re) (ξ : R2) : 0 < (rateC α ξ).re :=
  lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr (decayRatio_pos hα)) (transverseRate_pos hα ξ))
    (re_rateC_ge hα ξ)

theorem rateC_ne_zero {α : ℂ} (hα : 0 < α.re) (ξ : R2) : rateC α ξ ≠ 0 := fun h => by
  have := re_rateC_pos hα ξ; rw [h, zero_re] at this; exact lt_irrefl _ this

theorem differentiableAt_rateC {α : ℂ} (hα : 0 < α.re) (ξ : R2) :
    DifferentiableAt ℂ (fun β => rateC β ξ) α := by
  unfold rateC
  exact (by fun_prop : DifferentiableAt ℂ (fun β : ℂ =>
    β ^ 2 + ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)) α).cpow_const
    (quadric_mem_slitPlane hα (by positivity))

end Rate

/-! ### Agreement with the real case and holomorphy -/

section Holomorphy

theorem yukawaC_ofReal (a : ℝ) (x : R2) (x₃ : ℝ) : yukawaC (a : ℂ) x x₃ = yukawa a x x₃ := by
  rw [yukawaC, yukawa, ofReal_div, ofReal_exp]
  push_cast
  ring_nf

theorem angularSpectrumC_ofReal {a : ℝ} (ha : 0 < a) (x₃ : ℝ) (ξ : R2) :
    angularSpectrumC (a : ℂ) x₃ ξ = angularSpectrum a x₃ ξ := by
  rw [angularSpectrumC, angularSpectrum, rateC_ofReal ha, ofReal_div, ofReal_exp]
  push_cast
  ring_nf

theorem norm_yukawaC (α : ℂ) (x : R2) {x₃ : ℝ} (hx₃ : x₃ ≠ 0) :
    ‖yukawaC α x x₃‖ = Real.exp (-α.re * dist3 x x₃) / (4 * Real.pi * dist3 x x₃) := by
  have hd := dist3_pos x hx₃
  rw [yukawaC, norm_div, Complex.norm_exp, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  congr 2
  simp

theorem norm_yukawaC_le {α : ℂ} {c : ℝ} (hc : c ≤ α.re) (x : R2) {x₃ : ℝ} (hx₃ : x₃ ≠ 0) :
    ‖yukawaC α x x₃‖ ≤ ‖yukawa c x x₃‖ := by
  have hd := dist3_pos x hx₃
  rw [norm_yukawaC α x hx₃, yukawa, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  gcongr

theorem measurable_yukawaC (α : ℂ) (x₃ : ℝ) : Measurable (fun x : R2 => yukawaC α x x₃) := by
  unfold yukawaC dist3; fun_prop

theorem differentiableAt_fourier_yukawaC {α₀ : ℂ} (hα₀ : 0 < α₀.re) {x₃ : ℝ} (hx₃ : x₃ ≠ 0)
    (ξ : R2) : DifferentiableAt ℂ (fun α => 𝓕 (fun x => yukawaC α x x₃) ξ) α₀ := by
  have hc : 0 < α₀.re / 2 := by positivity
  have hball : ∀ α ∈ ball α₀ (α₀.re - α₀.re / 2), α₀.re / 2 < α.re := fun α h => by
    rw [mem_ball, dist_eq_norm] at h
    have := (abs_re_le_norm (α - α₀)).trans_lt h
    rw [sub_re] at this
    linarith [neg_abs_le (α.re - α₀.re)]
  simp_rw [Real.fourier_eq']
  refine (hasDerivAt_integral_of_holo' (μ := volume)
    (F := fun α x => Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫ : ℝ) : ℂ) * I) • yukawaC α x x₃)
    (z₀ := α₀) (R := α₀.re - α₀.re / 2) (by linarith)
    (fun z _ => ?_) ?_ (bound := fun x => ‖yukawa (α₀.re / 2) x x₃‖) ?_
    (integrable_yukawa hc hx₃).norm).differentiableAt
  · exact ((by fun_prop : Measurable fun x : R2 =>
      Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫ : ℝ) : ℂ) * I)).smul
      (measurable_yukawaC z x₃)).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    intro α _
    unfold yukawaC
    exact (by fun_prop : DifferentiableAt ℂ (fun β : ℂ =>
      Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫ : ℝ) : ℂ) * I) •
        (Complex.exp (-β * (dist3 x x₃ : ℂ)) / ((4 * Real.pi * dist3 x x₃ : ℝ) : ℂ))) α
      ).differentiableWithinAt
  · refine Eventually.of_forall fun x α hα => ?_
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact norm_yukawaC_le (hball α hα).le x hx₃

theorem differentiableAt_angularSpectrumC {α : ℂ} (hα : 0 < α.re) (x₃ : ℝ) (ξ : R2) :
    DifferentiableAt ℂ (fun β => angularSpectrumC β x₃ ξ) α := by
  unfold angularSpectrumC
  have hr := differentiableAt_rateC hα ξ
  exact ((hr.const_mul (-((|x₃| : ℝ) : ℂ))).cexp).div (hr.const_mul 2)
    (mul_ne_zero two_ne_zero (rateC_ne_zero hα ξ))

/-- **Partial Fourier transform of the complex Yukawa kernel:** for `Re α > 0`, `x₃ ≠ 0`,
`∫_{ℝ²} e^{-2πi⟨x', ξ⟩} e^{-αρ}/(4πρ) dx' = e^{-|x₃| s(α, ξ)} / (2 s(α, ξ))`. -/
theorem fourier_yukawaC {α : ℂ} (hα : 0 < α.re) {x₃ : ℝ} (hx₃ : x₃ ≠ 0) (ξ : R2) :
    𝓕 (fun x => yukawaC α x x₃) ξ = angularSpectrumC α x₃ ξ := by
  set U : Set ℂ := {α | 0 < α.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_gt (f := fun w : ℂ => w.re)
    Complex.reLm.isLinear 0).isPreconnected
  have hf : AnalyticOnNhd ℂ (fun α => 𝓕 (fun x => yukawaC α x x₃) ξ) U :=
    DifferentiableOn.analyticOnNhd (fun α hα =>
      (differentiableAt_fourier_yukawaC hα hx₃ ξ).differentiableWithinAt) hUo
  have hg : AnalyticOnNhd ℂ (fun α => angularSpectrumC α x₃ ξ) U :=
    DifferentiableOn.analyticOnNhd (fun α hα =>
      (differentiableAt_angularSpectrumC hα x₃ ξ).differentiableWithinAt) hUo
  have h1 : (1 : ℂ) ∈ U := by simp [hU]
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), 𝓕 (fun x => yukawaC z x x₃) ξ = angularSpectrumC z x₃ ξ := by
    set u : ℕ → ℂ := fun n => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) with hu
    have hlim : Tendsto u atTop (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h0 : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h0
        have := (continuous_ofReal.tendsto 1).comp h0
        rw [ofReal_one] at this
        exact this
      · simp only [mem_compl_iff, mem_singleton_iff, hu]
        intro h
        have : (1 + 1 / ((n : ℝ) + 1) : ℝ) = 1 := by exact_mod_cast h
        have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    refine hlim.frequently (Frequently.of_forall fun n => ?_)
    have hpos : (0 : ℝ) < 1 + 1 / ((n : ℝ) + 1) := by positivity
    simp only [hu, yukawaC_ofReal, angularSpectrumC_ofReal hpos]
    exact fourier_yukawa hpos hx₃ ξ
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hUc h1 hfreq hα

end Holomorphy

/-! ### Fourier inversion: the Weyl representation for complex `α` -/

section Inversion

theorem integrable_yukawaC {α : ℂ} (hα : 0 < α.re) {x₃ : ℝ} (hx₃ : x₃ ≠ 0) :
    Integrable (fun x : R2 => yukawaC α x x₃) :=
  (integrable_yukawa hα hx₃).norm.mono' (measurable_yukawaC α x₃).aestronglyMeasurable
    (Eventually.of_forall fun x => norm_yukawaC_le le_rfl x hx₃)

theorem continuous_yukawaC (α : ℂ) {x₃ : ℝ} (hx₃ : x₃ ≠ 0) :
    Continuous (fun x : R2 => yukawaC α x x₃) := by
  have hd : Continuous (fun x : R2 => dist3 x x₃) := by unfold dist3; fun_prop
  unfold yukawaC
  refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
  have := dist3_pos x hx₃
  exact_mod_cast (by positivity : (4 * Real.pi * dist3 x x₃ : ℝ) ≠ 0)

/-- `‖angularSpectrumC α x₃ ξ‖ ≤ λ^{-1/2} ‖angularSpectrum (Re α) (λ^{1/2} x₃) ξ‖`. -/
theorem norm_angularSpectrumC_le {α : ℂ} (hα : 0 < α.re) (x₃ : ℝ) (ξ : R2) :
    ‖angularSpectrumC α x₃ ξ‖ ≤
      (Real.sqrt (decayRatio α))⁻¹ * ‖angularSpectrum α.re (Real.sqrt (decayRatio α) * x₃) ξ‖ := by
  set m := Real.sqrt (decayRatio α) with hm
  have hm0 : 0 < m := Real.sqrt_pos.mpr (decayRatio_pos hα)
  set S := transverseRate α.re ξ with hS
  have hS0 : 0 < S := transverseRate_pos hα ξ
  have hge : m * S ≤ (rateC α ξ).re := re_rateC_ge hα ξ
  have hnorm : (rateC α ξ).re ≤ ‖rateC α ξ‖ := re_le_norm _
  rw [angularSpectrumC, angularSpectrum, norm_div, Complex.norm_exp, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_two]
  have hre : (-((|x₃| : ℝ) : ℂ) * rateC α ξ).re = -|x₃| * (rateC α ξ).re := by
    simp
  rw [hre, abs_mul, abs_of_pos hm0]
  have hx := abs_nonneg x₃
  calc Real.exp (-|x₃| * (rateC α ξ).re) / (2 * ‖rateC α ξ‖)
      ≤ Real.exp (-|x₃| * (m * S)) / (2 * (m * S)) := by
        refine div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by nlinarith))
          (by positivity) (by linarith)
    _ = m⁻¹ * (Real.exp (-(m * |x₃|) * S) / (2 * S)) := by
        rw [show -|x₃| * (m * S) = -(m * |x₃|) * S by ring]
        field_simp

theorem integrable_angularSpectrumC {α : ℂ} (hα : 0 < α.re) {x₃ : ℝ} (hx₃ : x₃ ≠ 0) :
    Integrable (angularSpectrumC α x₃) := by
  have hm0 : 0 < Real.sqrt (decayRatio α) := Real.sqrt_pos.mpr (decayRatio_pos hα)
  have hint := ((integrable_angularSpectrum hα (x₃ := Real.sqrt (decayRatio α) * x₃)
    (mul_ne_zero hm0.ne' hx₃)).norm).const_mul (Real.sqrt (decayRatio α))⁻¹
  refine hint.mono' ?_ (Eventually.of_forall fun ξ => norm_angularSpectrumC_le hα x₃ ξ)
  exact (by unfold angularSpectrumC rateC; fun_prop :
    Measurable (angularSpectrumC α x₃)).aestronglyMeasurable

/-- **Weyl (angular-spectrum) representation of the complex Yukawa kernel:** for `Re α > 0`,
`x₃ ≠ 0` and every `x' ∈ ℝ²`,
`e^{-αρ}/(4πρ) = ∫_{ℝ²} e^{2πi⟨ξ, x'⟩} e^{-|x₃| s(α, ξ)} / (2 s(α, ξ)) dξ`. -/
theorem yukawaC_eq_integral_angularSpectrumC {α : ℂ} (hα : 0 < α.re) {x₃ : ℝ} (hx₃ : x₃ ≠ 0)
    (x : R2) :
    yukawaC α x x₃ =
      ∫ ξ : R2, Complex.exp (((2 * Real.pi * ⟪ξ, x⟫ : ℝ) : ℂ) * I) * angularSpectrumC α x₃ ξ := by
  have hF : 𝓕 (fun x : R2 => yukawaC α x x₃) = angularSpectrumC α x₃ :=
    funext (fourier_yukawaC hα hx₃)
  have h := (integrable_yukawaC hα hx₃).fourierInv_fourier_eq
    (hF ▸ integrable_angularSpectrumC hα hx₃) ((continuous_yukawaC α hx₃).continuousAt (x := x))
  rw [← h, hF, Real.fourierInv_eq']
  rfl

end Inversion

end MathlibExt.Analysis.Scattering.YukawaAngularSpectrumComplex
