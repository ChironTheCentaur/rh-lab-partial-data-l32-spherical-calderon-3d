/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D
public import MathlibExt.Analysis.Scattering.YukawaAngularSpectrumComplex

/-!
# The Weyl representation of the damped 2D Green function for complex `α`, `Re α > 0`

Rung AB4-R2b of the 2D far-to-near-field estimate (noisy plane-wave stability, board packet AB4),
the 2D counterpart of `YukawaAngularSpectrumComplex`. Rung R2a (`DampedGreenAngularSpectrum2D`)
proved, for real `a > 0` and `x₁ ≠ 0`,

  `∫_ℝ e^{-2πi x₀ ξ} G_a(x₀, x₁) dx₀ = e^{-|x₁| s}/(2s)`,  `s = √(a² + 4π²ξ²)`,

and the Weyl formula by Fourier inversion. Here `a` becomes a complex `α` with `Re α > 0`, the
square root being the principal one, `s(α, ξ) = (α² + 4π²ξ²)^{1/2}` (`rate2C`). Since
`α² + 4π²ξ²` stays in the slit plane, `s` is holomorphic in `α` with `Re s > 0`.

## Main results

* `rate2C_ofReal`: `rate2C a ξ = transverseRate2D a ξ` for real `a > 0`.
* `re_rate2C_ge`: `Re s(α, ξ) ≥ λ^{1/2} s(Re α, ξ)`, `λ = decayRatio α`.
* `norm_dampedGreen2D_pt_le`: the majorant `|G_α(x₀, x₁)| ≤ e^{-c|x₀|} (2c|x₁|)^{-1/2} √π/(2π)`
  for `Re α ≥ c > 0`, integrable in `x₀` (`integrable_expAbsBound`).
* `fourier_dampedGreen2D_ptC`: `𝓕 (G_α(·, x₁)) ξ = angularSpectrum2DC α x₁ ξ` for every
  `Re α > 0`, `x₁ ≠ 0`: both sides are holomorphic on the right half-plane and agree on `(0, ∞)`
  (R2a), so the identity theorem applies.
* `integrable_dampedGreen2D_ptC`, `continuous_dampedGreen2D_ptC`, `integrable_angularSpectrum2DC`.
* `dampedGreen2D_pt_eq_integral_angularSpectrum2DC`: the Weyl representation
  `G_α(x₀, x₁) = ∫_ℝ e^{2πi ξ x₀} e^{-|x₁| s(α, ξ)} / (2 s(α, ξ)) dξ`, every `x₀`, every `x₁ ≠ 0`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex

open MeasureTheory Set Complex Filter Topology Metric FourierTransform
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.HankelGreen2D
open MathlibExt.Analysis.Scattering.DampedGreen2D
open MathlibExt.Analysis.Scattering.RellichVolumePotential2D
open MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D
open MathlibExt.Analysis.Scattering.YukawaAngularSpectrumComplex

/-! ### Definitions -/

/-- The complex transverse rate `s(α, ξ) = (α² + 4π²ξ²)^{1/2}` (principal branch). -/
def rate2C (α : ℂ) (ξ : ℝ) : ℂ := (α ^ 2 + ((4 * Real.pi ^ 2 * ξ ^ 2 : ℝ) : ℂ)) ^ (2⁻¹ : ℂ)

/-- The complex angular spectrum `e^{-|x₁| s(α, ξ)} / (2 s(α, ξ))`. -/
def angularSpectrum2DC (α : ℂ) (x₁ ξ : ℝ) : ℂ :=
  Complex.exp (-((|x₁| : ℝ) : ℂ) * rate2C α ξ) / (2 * rate2C α ξ)

/-- The majorant `e^{-c|x₀|} (2c|x₁|)^{-1/2} √π / (2π)` of `x₀ ↦ G_α(x₀, x₁)`. -/
def expAbsBound (c x₁ x₀ : ℝ) : ℝ :=
  Real.exp (-(c * ‖x₀‖)) * ((2 * c * |x₁|) ^ (-(1 / 2 : ℝ)) * Real.sqrt Real.pi / (2 * Real.pi))

/-! ### The principal square root -/

section Rate

theorem rate2C_sq (α : ℂ) (ξ : ℝ) :
    rate2C α ξ ^ 2 = α ^ 2 + ((4 * Real.pi ^ 2 * ξ ^ 2 : ℝ) : ℂ) :=
  cpow_ofNat_inv_pow _ 2

/-- For real `a > 0` the complex rate is the real one. -/
theorem rate2C_ofReal {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    rate2C (a : ℂ) ξ = (transverseRate2D a ξ : ℂ) := by
  rw [rate2C, transverseRate2D, Real.sqrt_eq_rpow, ← one_div,
    ofReal_cpow (by positivity)]
  push_cast
  ring_nf

/-- `(Re s)² = (‖q‖ + Re q)/2` for the principal root `s` of `q`. -/
theorem re_rate2C_sq (α : ℂ) (ξ : ℝ) :
    (rate2C α ξ).re ^ 2 =
      (‖α ^ 2 + ((4 * Real.pi ^ 2 * ξ ^ 2 : ℝ) : ℂ)‖ +
        (α ^ 2 + ((4 * Real.pi ^ 2 * ξ ^ 2 : ℝ) : ℂ)).re) / 2 := by
  rw [rate2C, cpow_inv_two_re, Real.sq_sqrt]
  have := abs_re_le_norm (α ^ 2 + ((4 * Real.pi ^ 2 * ξ ^ 2 : ℝ) : ℂ))
  have := neg_abs_le (α ^ 2 + ((4 * Real.pi ^ 2 * ξ ^ 2 : ℝ) : ℂ)).re
  linarith

/-- **Decay of the complex rate:** `(Re s(α, ξ))² ≥ λ(α) s(Re α, ξ)²`. -/
theorem re_rate2C_sq_ge {α : ℂ} (hα : 0 < α.re) (ξ : ℝ) :
    decayRatio α * transverseRate2D α.re ξ ^ 2 ≤ (rate2C α ξ).re ^ 2 := by
  set c : ℝ := 4 * Real.pi ^ 2 * ξ ^ 2 with hcdef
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
  rw [re_rate2C_sq, transverseRate2D_sq, decayRatio]
  rw [← hcdef, ← hq]
  set X : ℝ := (‖q‖ + q.re) / 2 with hX
  have hXA : α.re ^ 2 ≤ X := by rw [hX]; linarith
  have hXB : α.re ^ 2 - α.im ^ 2 + c ≤ X := by rw [hX]; linarith
  have hD : 0 < 2 * α.im ^ 2 + α.re ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hD]
  have e1 := mul_le_mul_of_nonneg_left hXB (sq_nonneg α.re)
  have e2 := mul_le_mul_of_nonneg_left hXA (by positivity : (0 : ℝ) ≤ 2 * α.im ^ 2)
  nlinarith [sq_nonneg α.re, sq_nonneg α.im, mul_nonneg (sq_nonneg α.re) (sq_nonneg α.im)]

theorem re_rate2C_ge {α : ℂ} (hα : 0 < α.re) (ξ : ℝ) :
    Real.sqrt (decayRatio α) * transverseRate2D α.re ξ ≤ (rate2C α ξ).re := by
  have hre : 0 ≤ (rate2C α ξ).re := by rw [rate2C, cpow_inv_two_re]; exact Real.sqrt_nonneg _
  rw [← Real.sqrt_sq hre, ← Real.sqrt_sq (transverseRate2D_pos hα ξ).le, ← Real.sqrt_mul
    (decayRatio_pos hα).le]
  exact Real.sqrt_le_sqrt (re_rate2C_sq_ge hα ξ)

theorem re_rate2C_pos {α : ℂ} (hα : 0 < α.re) (ξ : ℝ) : 0 < (rate2C α ξ).re :=
  lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr (decayRatio_pos hα)) (transverseRate2D_pos hα ξ))
    (re_rate2C_ge hα ξ)

theorem rate2C_ne_zero {α : ℂ} (hα : 0 < α.re) (ξ : ℝ) : rate2C α ξ ≠ 0 := fun h => by
  have := re_rate2C_pos hα ξ; rw [h, zero_re] at this; exact lt_irrefl _ this

theorem differentiableAt_rate2C {α : ℂ} (hα : 0 < α.re) (ξ : ℝ) :
    DifferentiableAt ℂ (fun β => rate2C β ξ) α := by
  unfold rate2C
  exact (by fun_prop : DifferentiableAt ℂ (fun β : ℂ =>
    β ^ 2 + ((4 * Real.pi ^ 2 * ξ ^ 2 : ℝ) : ℂ)) α).cpow_const
    (quadric_mem_slitPlane hα (by positivity))

end Rate

/-! ### The majorant in `x₀` -/

section Majorant

theorem abs_le_norm_pt (x₀ x₁ : ℝ) : |x₀| ≤ ‖pt x₀ x₁‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, norm_pt_sq]
  nlinarith [sq_nonneg x₁]

theorem abs_le_norm_pt' (x₀ x₁ : ℝ) : |x₁| ≤ ‖pt x₀ x₁‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, norm_pt_sq]
  nlinarith [sq_nonneg x₀]

/-- **Majorant:** `|G_α(x₀, x₁)| ≤ e^{-c|x₀|} (2c|x₁|)^{-1/2} √π/(2π)` for `0 < c ≤ Re α`,
`x₁ ≠ 0`. -/
theorem norm_dampedGreen2D_pt_le {α : ℂ} {c : ℝ} (hc : 0 < c) (hα : c ≤ α.re) (x₀ : ℝ) {x₁ : ℝ}
    (hx₁ : x₁ ≠ 0) : ‖dampedGreen2D α (pt x₀ x₁)‖ ≤ expAbsBound c x₁ x₀ := by
  refine (norm_dampedGreen2D_le_dampedBound hc hα _).trans ?_
  unfold dampedBound expAbsBound
  have h0 := abs_le_norm_pt x₀ x₁
  have h1 := abs_le_norm_pt' x₀ x₁
  have hx : 0 < |x₁| := abs_pos.mpr hx₁
  have he : Real.exp (-(c * ‖pt x₀ x₁‖)) ≤ Real.exp (-(c * ‖x₀‖)) := by
    rw [Real.norm_eq_abs]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hr : (2 * c * ‖pt x₀ x₁‖) ^ (-(1 / 2 : ℝ)) ≤ (2 * c * |x₁|) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by norm_num)
  have hr0 : 0 ≤ (2 * c * ‖pt x₀ x₁‖) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
  rw [mul_div_assoc, mul_div_assoc, ← mul_assoc]
  gcongr

theorem integrable_exp_neg_mul_norm {c : ℝ} (hc : 0 < c) :
    Integrable (fun x₀ : ℝ => Real.exp (-(c * ‖x₀‖))) := by
  rw [integrable_fun_norm_addHaar (volume : Measure ℝ) (f := fun y : ℝ => Real.exp (-(c * y)))]
  simp only [Module.finrank_self, Nat.sub_self, pow_zero, one_smul]
  exact (exp_neg_integrableOn_Ioi 0 hc).congr_fun (fun y _ => by simp only [neg_mul])
    measurableSet_Ioi

theorem integrable_expAbsBound {c : ℝ} (hc : 0 < c) (x₁ : ℝ) :
    Integrable (expAbsBound c x₁) :=
  (integrable_exp_neg_mul_norm hc).mul_const _

end Majorant

/-! ### Agreement with the real case and holomorphy -/

section Holomorphy

theorem angularSpectrum2DC_ofReal {a : ℝ} (ha : 0 < a) (x₁ ξ : ℝ) :
    angularSpectrum2DC (a : ℂ) x₁ ξ = angularSpectrum2D a x₁ ξ := by
  rw [angularSpectrum2DC, angularSpectrum2D, rate2C_ofReal ha, ofReal_div, ofReal_exp]
  push_cast
  ring_nf

theorem measurable_dampedGreen2D_pt (α : ℂ) (x₁ : ℝ) :
    Measurable (fun x₀ : ℝ => dampedGreen2D α (pt x₀ x₁)) :=
  (measurable_dampedGreen2D α).comp (continuous_pt x₁).measurable

theorem differentiableAt_fourier_dampedGreen2D_pt {α₀ : ℂ} (hα₀ : 0 < α₀.re) {x₁ : ℝ}
    (hx₁ : x₁ ≠ 0) (ξ : ℝ) :
    DifferentiableAt ℂ (fun α => 𝓕 (fun x₀ : ℝ => dampedGreen2D α (pt x₀ x₁)) ξ) α₀ := by
  have hc : 0 < α₀.re / 2 := by positivity
  have hball : ∀ α ∈ ball α₀ (α₀.re - α₀.re / 2), α₀.re / 2 < α.re := fun α h =>
    re_pos_of_mem_ball h
  simp_rw [Real.fourier_eq']
  refine (hasDerivAt_integral_of_holo (μ := volume)
    (F := fun α x₀ => Complex.exp (((-2 * Real.pi * ⟪x₀, ξ⟫ : ℝ) : ℂ) * I) •
      dampedGreen2D α (pt x₀ x₁))
    (z₀ := α₀) (R := α₀.re - α₀.re / 2) (by linarith)
    (fun z _ => ?_) ?_ (bound := expAbsBound (α₀.re / 2) x₁) ?_ (integrable_expAbsBound hc x₁)
    ).differentiableAt
  · exact ((by fun_prop : Measurable fun x₀ : ℝ =>
      Complex.exp (((-2 * Real.pi * ⟪x₀, ξ⟫ : ℝ) : ℂ) * I)).smul
      (measurable_dampedGreen2D_pt z x₁)).aestronglyMeasurable
  · refine Eventually.of_forall fun x₀ => ?_
    intro α hα
    have hd := differentiableAt_dampedGreen2D (hc.trans (hball α hα)) (pt_ne_zero x₀ hx₁)
    exact (hd.const_mul (Complex.exp (((-2 * Real.pi * ⟪x₀, ξ⟫ : ℝ) : ℂ) * I))
      ).differentiableWithinAt
  · refine Eventually.of_forall fun x₀ α hα => ?_
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact norm_dampedGreen2D_pt_le hc (hball α hα).le x₀ hx₁

theorem differentiableAt_angularSpectrum2DC {α : ℂ} (hα : 0 < α.re) (x₁ ξ : ℝ) :
    DifferentiableAt ℂ (fun β => angularSpectrum2DC β x₁ ξ) α := by
  unfold angularSpectrum2DC
  have hr := differentiableAt_rate2C hα ξ
  exact ((hr.const_mul (-((|x₁| : ℝ) : ℂ))).cexp).div (hr.const_mul 2)
    (mul_ne_zero two_ne_zero (rate2C_ne_zero hα ξ))

/-- **Partial Fourier transform of the complex damped 2D Green function:** for `Re α > 0`,
`x₁ ≠ 0`, `∫_ℝ e^{-2πi x₀ ξ} G_α(x₀, x₁) dx₀ = e^{-|x₁| s(α, ξ)} / (2 s(α, ξ))`. -/
theorem fourier_dampedGreen2D_ptC {α : ℂ} (hα : 0 < α.re) {x₁ : ℝ} (hx₁ : x₁ ≠ 0) (ξ : ℝ) :
    𝓕 (fun x₀ : ℝ => dampedGreen2D α (pt x₀ x₁)) ξ = angularSpectrum2DC α x₁ ξ := by
  set U : Set ℂ := {α | 0 < α.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_gt (f := fun w : ℂ => w.re)
    Complex.reLm.isLinear 0).isPreconnected
  have hf : AnalyticOnNhd ℂ (fun α => 𝓕 (fun x₀ : ℝ => dampedGreen2D α (pt x₀ x₁)) ξ) U :=
    DifferentiableOn.analyticOnNhd (fun α hα =>
      (differentiableAt_fourier_dampedGreen2D_pt hα hx₁ ξ).differentiableWithinAt) hUo
  have hg : AnalyticOnNhd ℂ (fun α => angularSpectrum2DC α x₁ ξ) U :=
    DifferentiableOn.analyticOnNhd (fun α hα =>
      (differentiableAt_angularSpectrum2DC hα x₁ ξ).differentiableWithinAt) hUo
  have h1 : (1 : ℂ) ∈ U := by simp [hU]
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ),
      𝓕 (fun x₀ : ℝ => dampedGreen2D z (pt x₀ x₁)) ξ = angularSpectrum2DC z x₁ ξ := by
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
    simp only [hu, angularSpectrum2DC_ofReal hpos]
    exact fourier_dampedGreen2D_pt hpos hx₁ ξ
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hUc h1 hfreq hα

end Holomorphy

/-! ### Fourier inversion: the Weyl representation for complex `α` -/

section Inversion

theorem integrable_dampedGreen2D_ptC {α : ℂ} (hα : 0 < α.re) {x₁ : ℝ} (hx₁ : x₁ ≠ 0) :
    Integrable (fun x₀ : ℝ => dampedGreen2D α (pt x₀ x₁)) :=
  (integrable_expAbsBound hα x₁).mono' (measurable_dampedGreen2D_pt α x₁).aestronglyMeasurable
    (Eventually.of_forall fun x₀ => norm_dampedGreen2D_pt_le hα le_rfl x₀ hx₁)

theorem continuous_dampedGreen2D_ptC {α : ℂ} (hα : 0 < α.re) {x₁ : ℝ} (hx₁ : x₁ ≠ 0) :
    Continuous (fun x₀ : ℝ => dampedGreen2D α (pt x₀ x₁)) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  exact ContinuousAt.comp (g := dampedGreen2D α) (f := fun x₀ : ℝ => pt x₀ x₁) (x := x₀)
    (continuousAt_dampedGreen2D_of_ne hα (pt_ne_zero x₀ hx₁)) (continuous_pt x₁).continuousAt

/-- `‖angularSpectrum2DC α x₁ ξ‖ ≤ λ^{-1/2} ‖angularSpectrum2D (Re α) (λ^{1/2} x₁) ξ‖`. -/
theorem norm_angularSpectrum2DC_le {α : ℂ} (hα : 0 < α.re) (x₁ ξ : ℝ) :
    ‖angularSpectrum2DC α x₁ ξ‖ ≤
      (Real.sqrt (decayRatio α))⁻¹ *
        ‖angularSpectrum2D α.re (Real.sqrt (decayRatio α) * x₁) ξ‖ := by
  set m := Real.sqrt (decayRatio α) with hm
  have hm0 : 0 < m := Real.sqrt_pos.mpr (decayRatio_pos hα)
  set S := transverseRate2D α.re ξ with hS
  have hS0 : 0 < S := transverseRate2D_pos hα ξ
  have hge : m * S ≤ (rate2C α ξ).re := re_rate2C_ge hα ξ
  have hreNorm : (rate2C α ξ).re ≤ ‖rate2C α ξ‖ := re_le_norm _
  rw [angularSpectrum2DC, angularSpectrum2D, norm_div, Complex.norm_exp, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_two]
  have hre : (-((|x₁| : ℝ) : ℂ) * rate2C α ξ).re = -|x₁| * (rate2C α ξ).re := by
    simp
  rw [hre, abs_mul, abs_of_pos hm0]
  have hx := abs_nonneg x₁
  calc Real.exp (-|x₁| * (rate2C α ξ).re) / (2 * ‖rate2C α ξ‖)
      ≤ Real.exp (-|x₁| * (m * S)) / (2 * (m * S)) := by
        refine div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by nlinarith))
          (by positivity) (by linarith)
    _ = m⁻¹ * (Real.exp (-(m * |x₁|) * S) / (2 * S)) := by
        rw [show -|x₁| * (m * S) = -(m * |x₁|) * S by ring]
        field_simp

theorem integrable_angularSpectrum2DC {α : ℂ} (hα : 0 < α.re) {x₁ : ℝ} (hx₁ : x₁ ≠ 0) :
    Integrable (angularSpectrum2DC α x₁) := by
  have hm0 : 0 < Real.sqrt (decayRatio α) := Real.sqrt_pos.mpr (decayRatio_pos hα)
  have hint := ((integrable_angularSpectrum2D hα (x₁ := Real.sqrt (decayRatio α) * x₁)
    (mul_ne_zero hm0.ne' hx₁)).norm).const_mul (Real.sqrt (decayRatio α))⁻¹
  refine hint.mono' ?_ (Eventually.of_forall fun ξ => norm_angularSpectrum2DC_le hα x₁ ξ)
  exact (by unfold angularSpectrum2DC rate2C; fun_prop :
    Measurable (angularSpectrum2DC α x₁)).aestronglyMeasurable

/-- **Weyl (angular-spectrum) representation of the complex damped 2D Green function:** for
`Re α > 0`, `x₁ ≠ 0` and every `x₀ ∈ ℝ`,
`G_α(x₀, x₁) = ∫_ℝ e^{2πi ξ x₀} e^{-|x₁| s(α, ξ)} / (2 s(α, ξ)) dξ`. -/
theorem dampedGreen2D_pt_eq_integral_angularSpectrum2DC {α : ℂ} (hα : 0 < α.re) {x₁ : ℝ}
    (hx₁ : x₁ ≠ 0) (x₀ : ℝ) :
    dampedGreen2D α (pt x₀ x₁) =
      ∫ ξ : ℝ, Complex.exp (((2 * Real.pi * (ξ * x₀) : ℝ) : ℂ) * I) *
        angularSpectrum2DC α x₁ ξ := by
  have hF : 𝓕 (fun x₀ : ℝ => dampedGreen2D α (pt x₀ x₁)) = angularSpectrum2DC α x₁ :=
    funext (fourier_dampedGreen2D_ptC hα hx₁)
  have h := (integrable_dampedGreen2D_ptC hα hx₁).fourierInv_fourier_eq
    (hF ▸ integrable_angularSpectrum2DC hα hx₁)
    ((continuous_dampedGreen2D_ptC hα hx₁).continuousAt (x := x₀))
  rw [← h, hF, Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have hin : ⟪ξ, x₀⟫ = ξ * x₀ := by simp [mul_comm]
  simp only [smul_eq_mul, hin]

end Inversion

end MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex
