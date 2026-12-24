/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.BeurlingAhlforsFormulas
public import MathlibExt.Analysis.BeurlingAhlforsInterpolation
public import MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# The `∂`-derivative of the Cauchy transform is the Beurling transform (DT link 5, rung L2b-R1)

With `∂ = (∂ₓ - i∂_y)/2` (`dz`), the Cauchy transform `∂̄⁻¹` on `D_ρ = {|z| < ρ}`
(`BukhgeimCauchyTransform2D.dbarInv`) and the principal-value Beurling–Ahlfors transform
`B f(z) = lim_{ε→0⁺} -(1/π) ∫_{|w-z|>ε} f(w)/(z-w)² dw` (`BeurlingAhlfors.beurlingTransform`),
this file proves:

* `integral_dz_div_sub`: `∫_ℂ ∂φ(w)/(w - z) dw = -π Bφ(z)` for every `C¹` `φ` with compact
  support and every `z` (polar coordinates around `z`; the radial term integrates to `0` against
  `e^{-2iθ}`, the angular term is integrated by parts on the circle). Companion of the
  Cauchy–Pompeiu formula `BukhgeimCGOWeakPDE2D.integral_dbar_div_sub`.
* `integral_beurlingTransform_mul_comm`: `∫ Bf · g = ∫ f · Bg` for `f, g ∈ C_c^∞(ℂ)` (Fourier
  side: the multiplier `ξ̄/ξ` is even).
* `integral_beurlingTransform_mul_eq`: `∫ Bq · φ = ∫ q · Bφ` for `q ∈ L²(ℂ)` and `φ ∈ C_c^∞`
  (density of `C_c^∞` in `L²`, almost-everywhere linearity and the `L²` bound of `B`).
* `integral_dbarInv_mul_dz` (**weak `∂ ∂̄⁻¹ f = B f`**): for `f ∈ L²(D_ρ)` and every
  `φ ∈ C_c^∞` supported in `D_ρ`, `∫_{D_ρ} (∂̄⁻¹f) ∂φ = -∫_{D_ρ} B(f̃) φ`, where `f̃` is `f`
  extended by `0`. With the weak `∂̄ ∂̄⁻¹ f = f` of `BukhgeimCGOWeakPDE2D` this identifies both
  weak first derivatives of `∂̄⁻¹ f`.
* `eLpNorm_beurlingTransform_le`, `cauchyTransform_weakDerivs` (headline): if moreover `f̃ ∈ L^b`
  for some `b ≥ 2`, then the weak `∂`-derivative `B f̃` lies in `L^b(ℂ)` with
  `‖B f̃‖_b ≤ 1.575 (b - 1) ‖f̃‖_b` (Bañuelos–Janakiraman for `b ≥ 2`,
  `BeurlingAhlforsInterpolation.isBound_banuelosJanakiraman_of_two_le`). So for bounded `f`,
  `∂̄⁻¹ f ∈ W^{1,b}(D_ρ)` for every `b < ∞`: the Calderón–Zygmund input of the bounded-contrast
  remainder series (Blåsten–Imanuvilov–Yamamoto 2015, Prop. 4.1; Cârstea–Wang, Lemma 2.1).

## References

* L. V. Ahlfors, *Lectures on Quasiconformal Mappings*, Ch. V.
* E. Blåsten, O. Yu. Imanuvilov, M. Yamamoto, *Stability and uniqueness for a two-dimensional
  inverse boundary value problem for less regular potentials*, Inverse Probl. Imaging 9 (2015)
  (arXiv:1504.02207), Prop. 4.1.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Real Complex
open scoped ComplexConjugate ENNReal NNReal FourierTransform
open MathlibExt.Analysis.BeurlingAhlfors
open MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D
open MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D

namespace MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D

/-! ### Translation of the principal value -/

theorem beurlingTrunc_comp_add (ε : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    beurlingTrunc ε f z = beurlingTrunc ε (fun u => f (z + u)) 0 := by
  have hm : ∀ c : ℂ, MeasurableSet {w : ℂ | ε < ‖w - c‖} := fun c =>
    (isOpen_lt continuous_const (by fun_prop)).measurableSet
  simp only [beurlingTrunc]
  congr 1
  rw [← integral_indicator (hm z), ← integral_indicator (hm 0),
    ← integral_add_left_eq_self _ z]
  congr 1
  funext u
  by_cases hu : ε < ‖u‖
  · rw [indicator_of_mem (show z + u ∈ {w : ℂ | ε < ‖w - z‖} by simpa using hu),
      indicator_of_mem (show u ∈ {w : ℂ | ε < ‖w - 0‖} by simpa using hu)]
    congr 1; ring
  · rw [indicator_of_notMem (show z + u ∉ {w : ℂ | ε < ‖w - z‖} by simpa using hu),
      indicator_of_notMem (show u ∉ {w : ℂ | ε < ‖w - 0‖} by simpa using hu)]

theorem beurlingTransform_comp_add (f : ℂ → ℂ) (z : ℂ) :
    beurlingTransform f z = beurlingTransform (fun u => f (z + u)) 0 := by
  simp only [beurlingTransform]
  congr 1
  funext ε
  exact beurlingTrunc_comp_add ε f z

/-! ### Polar form of `∂φ(z + w)/w` -/

variable {φ : ℂ → ℂ}

theorem polar_integrand_dz_eq (φ : ℂ → ℂ) (ζ : ℂ) {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    (r : ℂ) * (dz φ (ζ + circleMap 0 r θ) / circleMap 0 r θ) =
      (1 / 2 : ℂ) * exp (-(2 * θ) * I) * (fderiv ℝ φ (circleMap ζ r θ) (exp (θ * I)) -
        I * fderiv ℝ φ (circleMap ζ r θ) (exp (θ * I) * I)) := by
  have hc : ζ + circleMap 0 r θ = circleMap ζ r θ := by simp [circleMap]
  rw [hc, fderiv_apply_eq, fderiv_apply_eq, circleMap_zero, map_mul, Complex.conj_I]
  have hce : conj (exp (θ * I)) = (exp (θ * I))⁻¹ := by
    rw [← Complex.exp_conj, ← Complex.exp_neg]; simp [Complex.conj_ofReal]
  have h2 : exp (-(2 * θ) * I) = ((exp (θ * I))⁻¹) ^ 2 := by
    rw [← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have he0 : exp (θ * I) ≠ 0 := Complex.exp_ne_zero _
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  rw [hce, h2]
  field_simp
  linear_combination (dz φ (circleMap ζ r θ) * exp (θ * I) ^ 2 - dbar φ (circleMap ζ r θ)) * I_sq

theorem hasDerivAt_exp_neg_two (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => exp (-(2 * θ) * I)) (-(2 * I) * exp (-(2 * θ) * I)) θ := by
  have h : HasDerivAt (fun θ : ℝ => -(2 * (θ : ℂ)) * I) (-(2 * I)) θ := by
    have := ((hasDerivAt_id θ).ofReal_comp.const_mul (2 : ℂ)).neg.mul_const I
    simpa using this
  simpa [mul_comm] using h.cexp

theorem exp_neg_two_pi : exp (-(2 * (π : ℂ)) * I) = exp (-(2 * ((-π : ℝ) : ℂ)) * I) := by
  have h1 : exp (-(2 * (π : ℂ)) * I) = 1 := by
    rw [show -(2 * (π : ℂ)) * I = -(2 * π * I) by ring, Complex.exp_neg, Complex.exp_two_pi_mul_I,
      inv_one]
  have h2 : exp (-(2 * ((-π : ℝ) : ℂ)) * I) = 1 := by
    rw [show -(2 * ((-π : ℝ) : ℂ)) * I = 2 * π * I by push_cast; ring, Complex.exp_two_pi_mul_I]
  rw [h1, h2]

/-- `∫_{-π}^{π} e^{-2iθ} dθ = 0`. -/
theorem integral_exp_neg_two : ∫ θ in Ioo (-π) π, exp (-(2 * θ) * I) = 0 := by
  have hd : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => (-(2 * I))⁻¹ * exp (-(2 * θ) * I))
      (exp (-(2 * θ) * I)) θ := by
    intro θ
    have h2I : (-(2 * I)) ≠ 0 := by simp
    have := (hasDerivAt_exp_neg_two θ).const_mul (-(2 * I))⁻¹
    rwa [← mul_assoc, inv_mul_cancel₀ h2I, one_mul] at this
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -π) (b := π)
    (fun θ _ => hd θ) ((by fun_prop : Continuous fun θ : ℝ => exp (-(2 * θ) * I)).intervalIntegrable
      _ _)
  rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_Ioc_eq_integral_Ioo]
    at hftc
  rw [hftc, exp_neg_two_pi, sub_self]

/-- Integration by parts on the circle against `e^{-2iθ}`:
`r ∫ e^{-2iθ} Dφ(ζ + re^{iθ})(i e^{iθ}) dθ = 2i ∫ e^{-2iθ} φ(ζ + re^{iθ}) dθ`. -/
theorem integral_exp_mul_angular (hφ : ContDiff ℝ 1 φ) (ζ : ℂ) (r : ℝ) :
    (r : ℂ) * ∫ θ in Ioo (-π) π, exp (-(2 * θ) * I) *
        fderiv ℝ φ (circleMap ζ r θ) (exp (θ * I) * I) =
      2 * I * ∫ θ in Ioo (-π) π, exp (-(2 * θ) * I) * φ (circleMap ζ r θ) := by
  have hQc : Continuous fun θ : ℝ => fderiv ℝ φ (circleMap ζ r θ) (exp (θ * I) * I) :=
    continuous_fderiv_apply hφ (continuous_circleMap ζ r) (by fun_prop)
  have hΦc : Continuous fun θ : ℝ => φ (circleMap ζ r θ) :=
    hφ.continuous.comp (continuous_circleMap ζ r)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -π) (b := π)
    (u := fun θ : ℝ => exp (-(2 * θ) * I)) (u' := fun θ : ℝ => -(2 * I) * exp (-(2 * θ) * I))
    (v := fun θ : ℝ => φ (circleMap ζ r θ))
    (v' := fun θ : ℝ => (r : ℂ) * fderiv ℝ φ (circleMap ζ r θ) (exp (θ * I) * I))
    (fun θ _ => hasDerivAt_exp_neg_two θ) (fun θ _ => hasDerivAt_angular hφ ζ r θ)
    ((by fun_prop : Continuous fun θ : ℝ => -(2 * I) * exp (-(2 * θ) * I)).intervalIntegrable _ _)
    ((continuous_const.mul hQc).intervalIntegrable _ _)
  have hb : exp (-(2 * (π : ℂ)) * I) * φ (circleMap ζ r π) -
      exp (-(2 * ((-π : ℝ) : ℂ)) * I) * φ (circleMap ζ r (-π)) = 0 := by
    rw [exp_neg_two_pi, circleMap_neg_pi, sub_self]
  rw [hb, zero_sub] at hibp
  have hio : ∀ F : ℝ → ℂ, ∫ θ in (-π)..π, F θ = ∫ θ in Ioo (-π) π, F θ := fun F => by
    rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_Ioc_eq_integral_Ioo]
  rw [hio, hio] at hibp
  have e1 : ∀ θ : ℝ, exp (-(2 * θ) * I) * ((r : ℂ) * fderiv ℝ φ (circleMap ζ r θ) (exp (θ * I) * I))
      = (r : ℂ) * (exp (-(2 * θ) * I) * fderiv ℝ φ (circleMap ζ r θ) (exp (θ * I) * I)) :=
    fun θ => by ring
  have e2 : ∀ θ : ℝ, -(2 * I) * exp (-(2 * θ) * I) * φ (circleMap ζ r θ)
      = -(2 * I) * (exp (-(2 * θ) * I) * φ (circleMap ζ r θ)) := fun θ => by ring
  simp_rw [e1, e2] at hibp
  rw [integral_const_mul, integral_const_mul] at hibp
  rw [hibp]; ring

/-- The radial term integrates to zero against `e^{-2iθ}`. -/
theorem integral_radial_exp (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (ζ : ℂ) :
    ∫ r in Ioi (0 : ℝ), ∫ θ in Ioo (-π) π,
        exp (-(2 * θ) * I) * fderiv ℝ φ (circleMap ζ r θ) (exp (θ * I)) = 0 := by
  obtain ⟨R, hR0, hR⟩ := exists_radius hc ζ
  set P : ℝ → ℝ → ℂ := fun r θ =>
    exp (-(2 * θ) * I) * fderiv ℝ φ (circleMap ζ r θ) (exp (θ * I)) with hP
  have hPc : Continuous (Function.uncurry P) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ => exp (-(2 * p.2) * I)).mul
      (continuous_fderiv_apply hφ (by simp only [circleMap]; fun_prop) (by fun_prop))
  have hint : Integrable (Function.uncurry P)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-π) π))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← IntegrableOn]
    refine IntegrableOn.of_forall_sdiff_eq_zero
      (hPc.continuousOn.integrableOn_compact ((isCompact_Icc (a := -R) (b := R)).prod
        (isCompact_Icc (a := -π) (b := π)))) (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    rintro ⟨r, θ⟩ ⟨⟨hr, hθ⟩, hn⟩
    have hrR : R < r := by
      by_contra h
      exact hn ⟨⟨by linarith [mem_Ioi.1 hr], not_lt.1 h⟩, (mem_Ioo.1 hθ).1.le, (mem_Ioo.1 hθ).2.le⟩
    simp only [Function.uncurry_apply_pair, hP]
    rw [(hR _ (by rw [dist_circleMap, abs_of_pos (mem_Ioi.1 hr)]; exact hrR)).2]
    simp
  rw [integral_integral_swap hint]
  have hin : ∀ θ : ℝ, ∫ r in Ioi (0 : ℝ), P r θ = exp (-(2 * θ) * I) * -φ ζ := by
    intro θ
    simp only [hP]
    rw [integral_const_mul, integral_radial hφ hc ζ θ]
  simp_rw [hin]
  rw [integral_mul_const, integral_exp_neg_two, zero_mul]

theorem integrable_dz_div (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (z : ℂ) :
    Integrable fun u : ℂ => dz φ (z + u) / u := by
  obtain ⟨R, hR0, hR⟩ := exists_radius hc z
  obtain ⟨Cd, hCd⟩ := exists_bound_dz hφ hc
  have hdc := continuous_dz hφ
  refine Integrable.mono' (g := (Metric.ball (0 : ℂ) (R + 1)).indicator
    fun w => Cd * ‖w‖⁻¹) ?_
    (((hdc.comp (continuous_const.add continuous_id)).measurable).div
      measurable_id).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  · exact (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2
      ((MathlibExt.Analysis.BeurlingAhlforsFormulas.integrableOn_inv_norm_ball _).const_mul Cd)
  · by_cases hw : w ∈ Metric.ball (0 : ℂ) (R + 1)
    · rw [indicator_of_mem hw, norm_div, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hCd _) (inv_nonneg.2 (norm_nonneg _))
    · rw [indicator_of_notMem hw]
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hw
      have : R < dist (z + w) z := by
        rw [dist_eq_norm, add_sub_cancel_left]; linarith
      have h0 : dz φ (z + w) = 0 := by simp [dz, (hR _ this).2]
      simp [h0]

/-- **`∂` against the Cauchy kernel is the Beurling transform:**
`∫ ∂φ(w) / (w - z) dw = -π Bφ(z)` for `C¹` `φ` with compact support, at every `z`. -/
theorem integral_dz_div_sub (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (z : ℂ) :
    ∫ w, dz φ w / (w - z) = -(π : ℂ) * beurlingTransform φ z := by
  set G₁ : ℂ → ℂ := fun u => dz φ (z + u) / u with hG₁
  set e : ℂ → ℂ := (Metric.ball (0 : ℂ) 1).indicator fun _ => φ z with he
  set g : ℂ → ℂ := fun u => φ (z + u) - e u with hg
  set G₂ : ℂ → ℂ := fun u => g u / (0 - u) ^ 2 with hG₂
  have htrans : ∫ w, dz φ w / (w - z) = ∫ u, G₁ u := by
    rw [← integral_add_left_eq_self (fun w => dz φ w / (w - z)) z]
    simp [hG₁]
  -- Lipschitz bound near `0`
  obtain ⟨L, hL⟩ := hφ.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  have hφz : Continuous fun u => φ (z + u) :=
    hφ.continuous.comp (continuous_const.add continuous_id)
  have hφzi : Integrable fun u => φ (z + u) :=
    (hφz.integrable_of_hasCompactSupport (hc.comp_homeomorph (Homeomorph.addLeft z)))
  have hLip : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖φ (z + w) - e w‖ ≤ L * ‖w - 0‖ := by
    intro w hw
    rw [he, indicator_of_mem hw, sub_zero, ← dist_eq_norm]
    calc dist (φ (z + w)) (φ z) ≤ L * dist (z + w) z := hL.dist_le_mul _ _
      _ = L * ‖w‖ := by rw [dist_eq_norm, add_sub_cancel_left]
  have hem : Measurable e := measurable_const.indicator Metric.isOpen_ball.measurableSet
  have hei : Integrable e :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
      (integrableOn_const measure_ball_lt_top.ne)
  have hB : beurlingTransform φ z = -(1 / ((π : ℝ) : ℂ)) * ∫ u, G₂ u := by
    rw [beurlingTransform_comp_add]
    exact MathlibExt.Analysis.BeurlingAhlforsFormulas.beurlingTransform_eq_of_lipschitz
      hφz.measurable hφzi (φ z) (by simp) one_pos hLip
  have hG₁i : Integrable G₁ := integrable_dz_div hφ hc z
  have hG₂i : Integrable G₂ :=
    MathlibExt.Analysis.BeurlingAhlforsFormulas.integrable_div_sq (g := g)
      (hφz.measurable.sub hem) (hφzi.sub hei) one_pos hLip
  have hG₁m : Measurable G₁ :=
    ((continuous_dz hφ).comp (continuous_const.add continuous_id)).measurable.div measurable_id
  have hG₂m : Measurable G₂ := (hφz.measurable.sub hem).div (by fun_prop)
  -- the polar inner integrals
  have hinner : ∀ r ∈ Ioi (0 : ℝ), ∫ θ in Ioo (-π) π, (r : ℂ) * (G₁ - G₂) (circleMap 0 r θ) =
      (1 / 2 : ℂ) * ∫ θ in Ioo (-π) π,
        exp (-(2 * θ) * I) * fderiv ℝ φ (circleMap z r θ) (exp (θ * I)) := by
    intro r hr
    have hr0 : r ≠ 0 := (mem_Ioi.1 hr).ne'
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0
    set kr : ℂ := e (r : ℂ) with hkr
    have hek : ∀ θ : ℝ, e (circleMap 0 r θ) = kr := by
      intro θ
      simp only [hkr, he, Set.indicator, Metric.mem_ball, dist_zero_right, norm_circleMap_zero,
        Complex.norm_real, Real.norm_eq_abs]
    set Ex : ℝ → ℂ := fun θ => exp (-(2 * θ) * I) with hEx
    set P : ℝ → ℂ := fun θ => fderiv ℝ φ (circleMap z r θ) (exp (θ * I)) with hP
    set Q : ℝ → ℂ := fun θ => fderiv ℝ φ (circleMap z r θ) (exp (θ * I) * I) with hQ
    set Φ : ℝ → ℂ := fun θ => φ (circleMap z r θ) with hΦ
    have hpt : ∀ θ : ℝ, (r : ℂ) * (G₁ - G₂) (circleMap 0 r θ) =
        (1 / 2 : ℂ) * (Ex θ * P θ) - (I / 2) * (Ex θ * Q θ) - (r : ℂ)⁻¹ * (Ex θ * Φ θ) +
          (kr / r) * Ex θ := by
      intro θ
      have h1 := polar_integrand_dz_eq φ z hr0 θ
      have hc' : z + circleMap 0 r θ = circleMap z r θ := by simp [circleMap]
      have h2 : exp (-(2 * θ) * I) = ((exp (θ * I))⁻¹) ^ 2 := by
        rw [← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have he0 : exp (θ * I) ≠ 0 := Complex.exp_ne_zero _
      rw [Pi.sub_apply, mul_sub, show (r : ℂ) * G₁ (circleMap 0 r θ) = _ from h1]
      simp only [hG₂, hg, hek, hc', hEx, hP, hQ, hΦ]
      rw [circleMap_zero, h2]
      field_simp
      ring
    have hEc : Continuous Ex := by fun_prop
    have hPc : Continuous P := continuous_fderiv_apply hφ (continuous_circleMap z r) (by fun_prop)
    have hQc : Continuous Q := continuous_fderiv_apply hφ (continuous_circleMap z r) (by fun_prop)
    have hΦc : Continuous Φ := hφ.continuous.comp (continuous_circleMap z r)
    have hio : ∀ {F : ℝ → ℂ}, Continuous F → IntegrableOn F (Ioo (-π) π) := fun hF =>
      hF.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    simp_rw [hpt]
    change _ = (1 / 2 : ℂ) * ∫ θ in Ioo (-π) π, Ex θ * P θ
    rw [integral_add (hio (by fun_prop)) (hio (by fun_prop)),
      integral_sub (hio (by fun_prop)) (hio (by fun_prop)),
      integral_sub (hio (by fun_prop)) (hio (by fun_prop)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    have hA := integral_exp_mul_angular hφ z r
    have hD : ∫ θ in Ioo (-π) π, Ex θ = 0 := integral_exp_neg_two
    have hA' : (r : ℂ) * ∫ θ in Ioo (-π) π, Ex θ * Q θ = 2 * I * ∫ θ in Ioo (-π) π, Ex θ * Φ θ :=
      hA
    rw [hD]
    generalize ∫ θ in Ioo (-π) π, Ex θ * Q θ = BQ at hA' ⊢
    generalize ∫ θ in Ioo (-π) π, Ex θ * Φ θ = C at hA' ⊢
    generalize ∫ θ in Ioo (-π) π, Ex θ * P θ = A
    have hBQ : BQ = 2 * I * C / r := by rw [eq_div_iff hr', mul_comm]; exact hA'
    rw [hBQ]
    field_simp
    linear_combination (-2 * C) * I_sq
  have hdiff : ∫ u, (G₁ - G₂) u = 0 := by
    rw [MathlibExt.Analysis.BeurlingAhlforsFormulas.integral_eq_polar _ (hG₁m.sub hG₂m)
      (hG₁i.sub hG₂i), setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul,
      integral_radial_exp hφ hc z, mul_zero]
  have hEq : ∫ u, G₁ u = ∫ u, G₂ u := by
    rw [Pi.sub_def] at hdiff
    rw [integral_sub hG₁i hG₂i] at hdiff
    exact sub_eq_zero.1 hdiff
  rw [htrans, hEq, hB]
  have : ((π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  field_simp

/-! ### Symmetry of `B` -/

theorem conj_fourier_conj (g : ℂ → ℂ) (ξ : ℂ) :
    conj (𝓕 (fun x => conj (g x)) ξ) = 𝓕 g (-ξ) := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  congr 1
  funext v
  rw [smul_eq_mul, smul_eq_mul, map_mul, conj_conj, ← Complex.exp_conj]
  congr 2
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I, inner_neg_right]
  push_cast
  ring

theorem integrable_fourier_of_smooth {f : ℂ → ℂ} (hs : HasCompactSupport f)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : Integrable (𝓕 f) := by
  let s : SchwartzMap ℂ ℂ := 𝓕 (hs.toSchwartzMap hf)
  have h := s.integrable (μ := volume)
  have heq : (⇑s : ℂ → ℂ) = 𝓕 f := rfl
  rwa [heq] at h

theorem integral_beurlingTransform_mul_eq_fourier {f g : ℂ → ℂ} (hfs : HasCompactSupport f)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hgs : HasCompactSupport g) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∫ z, beurlingTransform f z * g z = ∫ ξ, conj ξ / ξ * 𝓕 f ξ * 𝓕 g (-ξ) := by
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfs
  have hgi : Integrable fun z => conj (g z) :=
    (Complex.continuous_conj.comp hg.continuous).integrable_of_hasCompactSupport
      (hgs.comp_left (by simp))
  have h := MathlibExt.Analysis.BeurlingAhlforsMartingaleBound.integral_beurlingTransform_mul_conj
    hf.continuous hfi (integrable_fourier_of_smooth hfs hf) hgi
  simp only [conj_conj] at h
  rw [h]
  congr 1
  funext ξ
  rw [conj_fourier_conj]

/-- **`B` is symmetric on `C_c^∞`:** `∫ Bf · g = ∫ f · Bg`. -/
theorem integral_beurlingTransform_mul_comm {f g : ℂ → ℂ} (hfs : HasCompactSupport f)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hgs : HasCompactSupport g) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∫ z, beurlingTransform f z * g z = ∫ z, f z * beurlingTransform g z := by
  have e : ∫ z, f z * beurlingTransform g z = ∫ z, beurlingTransform g z * f z := by
    congr 1; funext z; ring
  rw [e, integral_beurlingTransform_mul_eq_fourier hfs hf hgs hg,
    integral_beurlingTransform_mul_eq_fourier hgs hg hfs hf,
    ← integral_neg_eq_self (fun ξ => conj ξ / ξ * 𝓕 g ξ * 𝓕 f (-ξ))]
  congr 1
  funext ξ
  simp only [neg_neg, map_neg, neg_div_neg_eq]
  ring

/-- **`B` is symmetric against test functions on `L²`:** `∫ Bq · φ = ∫ q · Bφ` for `q ∈ L²(ℂ)`
and `φ ∈ C_c^∞(ℂ)`. -/
theorem integral_beurlingTransform_mul_eq {q φ : ℂ → ℂ} (hq : MemLp q 2)
    (hφs : HasCompactSupport φ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) :
    ∫ z, beurlingTransform q z * φ z = ∫ z, q z * beurlingTransform φ z := by
  have h2 : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by simp
  have hq' : MemLp q (ENNReal.ofReal 2) volume := by rwa [h2]
  have hφ2 : MemLp φ (ENNReal.ofReal 2) volume := by
    rw [h2]; exact hφ.continuous.memLp_of_hasCompactSupport hφs
  have hex : ∀ n : ℕ, ∃ u : ℂ → ℂ, HasCompactSupport u ∧ ContDiff ℝ (⊤ : ℕ∞) u ∧
      eLpNorm (q - u) 2 volume ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n =>
    MemLp.exist_eLpNorm_sub_le (μ := volume) (by simp) one_le_two hq (by positivity)
  choose u hus hu hun using hex
  have hu2 : ∀ n, MemLp (u n) (ENNReal.ofReal 2) volume := fun n => by
    rw [h2]; exact (hu n).continuous.memLp_of_hasCompactSupport (hus n)
  have hut : Tendsto (fun n => eLpNorm (u n - q) (ENNReal.ofReal 2) volume) atTop (𝓝 0) := by
    rw [h2]
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) fun n => ?_
    rw [eLpNorm_sub_comm]; exact hun n
  have hct : Tendsto (fun _ : ℕ => eLpNorm (φ - φ) (ENNReal.ofReal 2) volume) atTop (𝓝 0) := by
    simp
  have t1 := MathlibExt.Analysis.BeurlingAhlforsInterpolation.tendsto_integral_beurlingTransform_mul
    hu2 (fun _ => hφ2) hq' hφ2 hut hct
  have t2 := MathlibExt.Analysis.BeurlingAhlforsInterpolation.tendsto_integral_beurlingTransform_mul
    (fun _ => hφ2) hu2 hφ2 hq' hct hut
  have heq : ∀ n, ∫ z, beurlingTransform (u n) z * φ z = ∫ z, beurlingTransform φ z * u n z :=
    fun n => by
      rw [integral_beurlingTransform_mul_comm (hus n) (hu n) hφs hφ]
      congr 1; funext z; ring
  simp_rw [heq] at t1
  rw [tendsto_nhds_unique t1 t2]
  congr 1; funext z; ring

/-! ### Weak `∂ ∂̄⁻¹ f = B f` on a disc -/

/-- `∫ (1/(π(z - ζ))) ∂φ(z) dz = -Bφ(ζ)`. -/
theorem integral_cauchyKernel_mul_dz (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (ζ : ℂ) :
    ∫ z, cauchyKernel (z, ζ) * dz φ z = -beurlingTransform φ ζ := by
  have e : ∀ z, cauchyKernel (z, ζ) * dz φ z = (π : ℂ)⁻¹ * (dz φ z / (z - ζ)) := by
    intro z; simp only [cauchyKernel, mul_inv]; ring
  simp_rw [e]
  rw [integral_const_mul, integral_dz_div_sub hφ hc ζ]
  have : (π : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  field_simp

theorem memLp_indicator_disc {ρ : ℝ} (f : Lp ℂ 2 (μD ρ)) :
    MemLp ((disc ρ).indicator (f : ℂ → ℂ)) 2 :=
  (memLp_indicator_iff_restrict
    (measurableSet_ball : MeasurableSet (disc ρ)).nullMeasurableSet).2 (Lp.memLp f)

/-- **Weak `∂ ∂̄⁻¹ f = B f̃`** on `D_ρ`, where `f̃` is `f ∈ L²(D_ρ)` extended by zero:
`∫_{D_ρ} (∂̄⁻¹ f) ∂φ = -∫_{D_ρ} (B f̃) φ` for every `φ ∈ C_c^∞` supported in `D_ρ`. -/
theorem integral_dbarInv_mul_dz (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) {ρ : ℝ}
    (hs : tsupport φ ⊆ disc ρ) (f : Lp ℂ 2 (μD ρ)) :
    ∫ z, dbarInv ρ f z * dz φ z ∂μD ρ =
      -∫ z, beurlingTransform ((disc ρ).indicator (f : ℂ → ℂ)) z * φ z ∂μD ρ := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  obtain ⟨C, hC⟩ := exists_bound_dz hφ1 hc
  rw [dbarInv,
    integral_schurOp_mul isCauchyType_cauchyKernel ρ f (continuous_dz hφ1).measurable hC]
  have hin : ∀ ζ, ∫ z, cauchyKernel (z, ζ) * dz φ z ∂μD ρ = -beurlingTransform φ ζ := by
    intro ζ
    rw [integral_disc_eq_integral (fun z hz => by rw [dz_eq_zero_of_notMem fun h => hz (hs h),
      mul_zero]), integral_cauchyKernel_mul_dz hφ1 hc]
  simp_rw [hin]
  have hmeas : MeasurableSet (disc ρ) := Metric.isOpen_ball.measurableSet
  have h1 : ∫ ζ, (f : ℂ → ℂ) ζ * -beurlingTransform φ ζ ∂μD ρ =
      -∫ ζ, (disc ρ).indicator (f : ℂ → ℂ) ζ * beurlingTransform φ ζ := by
    rw [← integral_neg, ← integral_indicator hmeas]
    congr 1; funext ζ
    by_cases hζ : ζ ∈ disc ρ
    · simp [indicator_of_mem hζ]
    · simp [indicator_of_notMem hζ]
  rw [h1, ← integral_beurlingTransform_mul_eq (memLp_indicator_disc f) hc hφ,
    integral_disc_eq_integral (g := fun z => beurlingTransform ((disc ρ).indicator
      (f : ℂ → ℂ)) z * φ z) (fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hz (hs h), mul_zero])]

/-- **Bañuelos–Janakiraman for the weak derivative:** if `f̃ ∈ L^b` with `b ≥ 2`, then
`B f̃ ∈ L^b(ℂ)` and `‖B f̃‖_b ≤ 1.575 (b - 1) ‖f̃‖_b`. -/
theorem eLpNorm_beurlingTransform_le {b : ℝ} (hb : 2 ≤ b) {g : ℂ → ℂ}
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm (beurlingTransform g) (ENNReal.ofReal b) volume ≤
      ENNReal.ofReal ((1575 / 1000 : ℝ) * (b - 1)) * eLpNorm g (ENNReal.ofReal b) volume := by
  have h := MathlibExt.Analysis.BeurlingAhlforsInterpolation.isBound_banuelosJanakiraman_of_two_le
    hb g hg
  rwa [MathlibExt.Analysis.BeurlingAhlforsInterpolation.pstar_eq_self hb] at h

theorem memLp_beurlingTransform {b : ℝ} (hb : 2 ≤ b) {g : ℂ → ℂ}
    (hg : MemLp g (ENNReal.ofReal b)) : MemLp (beurlingTransform g) (ENNReal.ofReal b) := by
  exact lt_of_le_of_lt (eLpNorm_beurlingTransform_le hb hg.aestronglyMeasurable)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top)

/-- **Both weak first derivatives of the Cauchy transform** (rung R1 of the bounded-contrast
remainder series). For `f ∈ L²(D_ρ)` whose zero extension `f̃` lies in `L^b(ℂ)`, `b ≥ 2`:
`B f̃ ∈ L^b(ℂ)` with `‖B f̃‖_b ≤ 1.575 (b - 1) ‖f̃‖_b`, and for every `φ ∈ C_c^∞` supported in
`D_ρ`, `∂̄(∂̄⁻¹ f) = f` and `∂(∂̄⁻¹ f) = B f̃` weakly on `D_ρ`. -/
theorem dbarInv_weakDerivs {ρ b : ℝ} (hb : 2 ≤ b) (f : Lp ℂ 2 (μD ρ))
    (hfb : MemLp ((disc ρ).indicator (f : ℂ → ℂ)) (ENNReal.ofReal b)) :
    MemLp (beurlingTransform ((disc ρ).indicator (f : ℂ → ℂ))) (ENNReal.ofReal b) ∧
      eLpNorm (beurlingTransform ((disc ρ).indicator (f : ℂ → ℂ))) (ENNReal.ofReal b) volume ≤
        ENNReal.ofReal ((1575 / 1000 : ℝ) * (b - 1)) *
          eLpNorm ((disc ρ).indicator (f : ℂ → ℂ)) (ENNReal.ofReal b) volume ∧
      ∀ φ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ disc ρ →
        ∫ z, dbarInv ρ f z * dbar φ z ∂μD ρ = -∫ z, f z * φ z ∂μD ρ ∧
        ∫ z, dbarInv ρ f z * dz φ z ∂μD ρ =
          -∫ z, beurlingTransform ((disc ρ).indicator (f : ℂ → ℂ)) z * φ z ∂μD ρ := by
  exact ⟨memLp_beurlingTransform hb hfb, eLpNorm_beurlingTransform_le hb hfb.aestronglyMeasurable,
    fun φ hφ hc hs => ⟨integral_dbarInv_mul_dbar (hφ.of_le (by exact_mod_cast le_top)) hc hs f,
      integral_dbarInv_mul_dz hφ hc hs f⟩⟩

/-- A bounded `f ∈ L²(D_ρ)` has zero extension in every `L^b`. -/
theorem memLp_indicator_of_bound {ρ M : ℝ} (f : Lp ℂ 2 (μD ρ)) (hM : ∀ᵐ z ∂μD ρ, ‖f z‖ ≤ M)
    (b : ℝ≥0∞) : MemLp ((disc ρ).indicator (f : ℂ → ℂ)) b :=
  (memLp_indicator_iff_restrict (measurableSet_ball : MeasurableSet (disc ρ)).nullMeasurableSet).2
    (MemLp.of_bound (Lp.aestronglyMeasurable f) M hM)

/-- **Bounded contrasts:** for bounded `f ∈ L²(D_ρ)`, `∂̄⁻¹ f` has weak derivatives
`∂̄(∂̄⁻¹ f) = f` and `∂(∂̄⁻¹ f) = B f̃`, the latter in every `L^b`, `2 ≤ b < ∞`, with
`‖B f̃‖_b ≤ 1.575 (b - 1) ‖f̃‖_b`. -/
theorem dbarInv_weakDerivs_of_bound {ρ M : ℝ} (f : Lp ℂ 2 (μD ρ))
    (hM : ∀ᵐ z ∂μD ρ, ‖f z‖ ≤ M) {b : ℝ} (hb : 2 ≤ b) :
    MemLp (beurlingTransform ((disc ρ).indicator (f : ℂ → ℂ))) (ENNReal.ofReal b) ∧
      eLpNorm (beurlingTransform ((disc ρ).indicator (f : ℂ → ℂ))) (ENNReal.ofReal b) volume ≤
        ENNReal.ofReal ((1575 / 1000 : ℝ) * (b - 1)) *
          eLpNorm ((disc ρ).indicator (f : ℂ → ℂ)) (ENNReal.ofReal b) volume ∧
      ∀ φ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ disc ρ →
        ∫ z, dbarInv ρ f z * dbar φ z ∂μD ρ = -∫ z, f z * φ z ∂μD ρ ∧
        ∫ z, dbarInv ρ f z * dz φ z ∂μD ρ =
          -∫ z, beurlingTransform ((disc ρ).indicator (f : ℂ → ℂ)) z * φ z ∂μD ρ := by
  exact dbarInv_weakDerivs hb f (memLp_indicator_of_bound f hM _)

end MathlibExt.Analysis.Scattering.BukhgeimCauchyBeurling2D
