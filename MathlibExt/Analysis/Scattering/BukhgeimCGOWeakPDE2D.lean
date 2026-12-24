/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D

/-!
# Bukhgeim CGO: Weak PDE on a Disc (DT closure link 5, rung 2b, part 2)

With `∂ = (∂ₓ - i∂_y)/2`, `∂̄ = (∂ₓ + i∂_y)/2` (`dz`, `dbar`) and the Cauchy transforms of
`BukhgeimCauchyTransform2D` on `D_ρ = {|z| < ρ}`, this file proves:

* `integral_dbar_div_sub` (**Cauchy–Pompeiu**): `∫_ℂ ∂̄φ(z)/(z - ζ) dz = -π φ(ζ)` for `C¹` `φ`
  with compact support (polar coordinates around `ζ`; the angular term integrates to `0`).
* `integral_dbarInv_mul_dbar`, `integral_dInv_mul_dz`: the weak identities `∂̄ ∂̄⁻¹ f = f`,
  `∂ ∂⁻¹ f = f` on `D_ρ` for `f ∈ L²(D_ρ)` (Fubini on `D_ρ × D_ρ` with the Schur majorant), and
  the twisted version `integral_twistedDbarInv_mul_dbar`: `∂̄ A_τ f = e^{-2iτψ} f`.
* `laplacian_eq_four_dbar_dz`: `Δ = 4 ∂̄ ∂` on `C²` functions (Mathlib's `Δ`).
* `cgo_weak_pde`: if `r` solves the remainder equation
  `r = ∂̄⁻¹[e^{-2iτψ} ∂⁻¹(-(1/4) e^{2iτψ} V (1 + r))]` then `u = e^{τ(z - z₀)²}(1 + r)` satisfies
  `∫_{D_ρ} u (Δφ + Vφ) = 0` for every `C²` test function `φ` with compact support in `D_ρ`,
  i.e. `(Δ + V) u = 0` in `𝒟'(D_ρ)`.
* `bukhgeim_cgo_solution`: combined with `bukhgeim_cgo_remainder`, for every bounded measurable
  `V` there are `r_τ` with `‖r_τ‖_{L²(D_ρ)} → 0` such that for all large `τ` the function
  `e^{τ(z - z₀)²}(1 + r_τ)` is a distributional solution of `(Δ + V) u = 0` in `D_ρ`.

Not here: the `o(1/τ)` remainder pairing needed for stationary phase (rung 3) and the glue to
equal Cauchy data (rung 4).

## References

* A. L. Bukhgeim, *Recovering a potential from Cauchy data in the two-dimensional case*,
  J. Inverse Ill-Posed Probl. 16 (2008), 19-33.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology Set Real Complex
open scoped ComplexConjugate ENNReal NNReal Laplacian
open MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D

noncomputable section

namespace MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D

/-- `∂φ = (φ_x - i φ_y)/2`. -/
def dz (φ : ℂ → ℂ) (z : ℂ) : ℂ := (1 / 2 : ℂ) * (fderiv ℝ φ z 1 - I * fderiv ℝ φ z I)

/-- `∂̄φ = (φ_x + i φ_y)/2`. -/
def dbar (φ : ℂ → ℂ) (z : ℂ) : ℂ := (1 / 2 : ℂ) * (fderiv ℝ φ z 1 + I * fderiv ℝ φ z I)

theorem fderiv_apply_eq (φ : ℂ → ℂ) (z v : ℂ) :
    fderiv ℝ φ z v = dz φ z * v + dbar φ z * conj v := by
  have hv : v = (v.re : ℝ) • (1 : ℂ) + (v.im : ℝ) • I := by
    apply Complex.ext <;> simp
  have h1 : fderiv ℝ φ z v = (v.re : ℂ) * fderiv ℝ φ z 1 + (v.im : ℂ) * fderiv ℝ φ z I := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have h2 : conj v = (v.re : ℂ) - (v.im : ℂ) * I := by
    apply Complex.ext <;> simp
  have h3 : v = (v.re : ℂ) + (v.im : ℂ) * I := (Complex.re_add_im v).symm
  rw [h1, h2, dz, dbar]
  generalize (v.re : ℂ) = a at h3 ⊢
  generalize (v.im : ℂ) = b at h3 ⊢
  subst h3
  linear_combination (b * fderiv ℝ φ z I) * I_sq

theorem circleMap_neg_pi (c : ℂ) (r : ℝ) : circleMap c r (-π) = circleMap c r π := by
  simp [circleMap, Complex.exp_neg, Complex.exp_pi_mul_I]

variable {φ : ℂ → ℂ}

/-- `r ↦ φ(ζ + r e^{iθ})` has derivative `Dφ (e^{iθ})`. -/
theorem hasDerivAt_radial (hφ : ContDiff ℝ 1 φ) (ζ : ℂ) (θ r : ℝ) :
    HasDerivAt (fun r : ℝ => φ (circleMap ζ r θ))
      (fderiv ℝ φ (circleMap ζ r θ) (exp (θ * I))) r := by
  have hc : HasDerivAt (fun r : ℝ => circleMap ζ r θ) (exp (θ * I)) r := by
    have := ((hasDerivAt_id r).ofReal_comp.mul_const (exp (θ * I))).const_add ζ
    simpa [circleMap] using this
  exact ((hφ.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt r hc

/-- `θ ↦ φ(ζ + r e^{iθ})` has derivative `r Dφ (e^{iθ} i)`. -/
theorem hasDerivAt_angular (hφ : ContDiff ℝ 1 φ) (ζ : ℂ) (r θ : ℝ) :
    HasDerivAt (fun θ : ℝ => φ (circleMap ζ r θ))
      ((r : ℂ) * fderiv ℝ φ (circleMap ζ r θ) (exp (θ * I) * I)) θ := by
  have h := ((hφ.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt θ
    (hasDerivAt_circleMap ζ r θ)
  refine h.congr_deriv ?_
  rw [circleMap_zero, mul_assoc, ← Complex.real_smul, map_smul, Complex.real_smul]

theorem exp_mul_conj (θ : ℝ) : exp (θ * I) * conj (exp (θ * I)) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp [Complex.conj_ofReal]

theorem polar_integrand_eq (φ : ℂ → ℂ) (ζ : ℂ) {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    (r : ℂ) * (dbar φ (ζ + circleMap 0 r θ) / circleMap 0 r θ) =
      (1 / 2 : ℂ) * (fderiv ℝ φ (circleMap ζ r θ) (exp (θ * I)) +
        I * fderiv ℝ φ (circleMap ζ r θ) (exp (θ * I) * I)) := by
  have hc : ζ + circleMap 0 r θ = circleMap ζ r θ := by simp [circleMap]
  rw [hc, fderiv_apply_eq, fderiv_apply_eq, circleMap_zero, map_mul, Complex.conj_I]
  have hce : conj (exp (θ * I)) = (exp (θ * I))⁻¹ := by
    rw [← Complex.exp_conj, ← Complex.exp_neg]; simp [Complex.conj_ofReal]
  have he0 : exp (θ * I) ≠ 0 := Complex.exp_ne_zero _
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  rw [hce]
  field_simp
  linear_combination (dbar φ (circleMap ζ r θ) - exp (θ * I) ^ 2 * dz φ (circleMap ζ r θ)) * I_sq

theorem continuous_fderiv_apply (hφ : ContDiff ℝ 1 φ) {X : Type*} [TopologicalSpace X]
    {c v : X → ℂ} (hc : Continuous c) (hv : Continuous v) :
    Continuous fun x => fderiv ℝ φ (c x) (v x) :=
  ((hφ.continuous_fderiv one_ne_zero).comp hc).clm_apply hv

/-- The angular derivative integrates to zero over a full turn. -/
theorem integral_angular_eq_zero (hφ : ContDiff ℝ 1 φ) (ζ : ℂ) {r : ℝ} (hr : r ≠ 0) :
    ∫ θ in Ioo (-π) π, fderiv ℝ φ (circleMap ζ r θ) (exp (θ * I) * I) = 0 := by
  have hcont : Continuous fun θ : ℝ => fderiv ℝ φ (circleMap ζ r θ) (exp (θ * I) * I) :=
    continuous_fderiv_apply hφ (continuous_circleMap ζ r) (by fun_prop)
  have hftc : ∫ θ in (-π)..π, (r : ℂ) * fderiv ℝ φ (circleMap ζ r θ) (exp (θ * I) * I) =
      φ (circleMap ζ r π) - φ (circleMap ζ r (-π)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hasDerivAt_angular hφ ζ r θ)
      ((continuous_const.mul hcont).intervalIntegrable _ _)
  rw [circleMap_neg_pi, sub_self, intervalIntegral.integral_const_mul] at hftc
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have h0 := (mul_eq_zero.1 hftc).resolve_left hr'
  rw [intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_Ioc_eq_integral_Ioo] at h0
  exact h0

/-- A radius beyond which `φ` and `Dφ` vanish. -/
theorem exists_radius (hc : HasCompactSupport φ) (ζ : ℂ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z, R < dist z ζ → φ z = 0 ∧ fderiv ℝ φ z = 0 := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall ζ
  refine ⟨max R 0, le_max_right _ _, fun z hz => ?_⟩
  have hz' : z ∉ tsupport φ := fun h => by
    have := hR h
    rw [Metric.mem_closedBall] at this
    linarith [le_max_left R 0]
  exact ⟨image_eq_zero_of_notMem_tsupport hz',
    image_eq_zero_of_notMem_tsupport fun h => hz' (tsupport_fderiv_subset ℝ h)⟩

theorem dist_circleMap (ζ : ℂ) (r θ : ℝ) : dist (circleMap ζ r θ) ζ = |r| := by
  simp [circleMap, dist_eq_norm, Complex.norm_exp_ofReal_mul_I]

/-- The radial derivative integrates to `-φ(ζ)`. -/
theorem integral_radial (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (ζ : ℂ) (θ : ℝ) :
    ∫ r in Ioi (0 : ℝ), fderiv ℝ φ (circleMap ζ r θ) (exp (θ * I)) = -φ ζ := by
  obtain ⟨R, hR0, hR⟩ := exists_radius hc ζ
  have hcontP : Continuous fun r : ℝ => fderiv ℝ φ (circleMap ζ r θ) (exp (θ * I)) :=
    continuous_fderiv_apply hφ (by fun_prop [circleMap] : Continuous fun r : ℝ => circleMap ζ r θ)
      continuous_const
  have hcs : HasCompactSupport fun r : ℝ => fderiv ℝ φ (circleMap ζ r θ) (exp (θ * I)) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R) fun r hr => ?_
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hr
    rw [(hR _ (by rw [dist_circleMap]; exact hr)).2]; rfl
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (m := 0) (a := 0)
    (f := fun r : ℝ => φ (circleMap ζ r θ))
    ((hφ.continuous.comp
      (by fun_prop [circleMap] : Continuous fun r : ℝ => circleMap ζ r θ)).continuousWithinAt)
    (fun r _ => hasDerivAt_radial hφ ζ θ r)
    (hcontP.integrable_of_hasCompactSupport hcs).integrableOn ?_
  · rw [h]; simp [circleMap]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop R] with r hr
    rw [(hR _ (by rw [dist_circleMap, abs_of_pos (hR0.trans_lt hr)]; exact hr)).1]

theorem continuous_dbar (hφ : ContDiff ℝ 1 φ) : Continuous (dbar φ) := by
  unfold dbar
  have := hφ.continuous_fderiv one_ne_zero
  fun_prop

theorem dbar_eq_zero_of_fderiv {z : ℂ} (h : fderiv ℝ φ z = 0) : dbar φ z = 0 := by
  simp [dbar, h]

/-- **Cauchy–Pompeiu formula for compactly supported `C¹` functions:**
`∫ ∂̄φ(z) / (z - ζ) dz = -π φ(ζ)`. -/
theorem integral_dbar_div_sub (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (ζ : ℂ) :
    ∫ z, dbar φ z / (z - ζ) = -(π : ℂ) * φ ζ := by
  obtain ⟨R, hR0, hR⟩ := exists_radius hc ζ
  have hdc := continuous_dbar hφ
  obtain ⟨Cd, hCd⟩ := hdc.bounded_above_of_compact_support
    (hc.mono' fun z hz => by
      by_contra h
      exact hz (dbar_eq_zero_of_fderiv
        (image_eq_zero_of_notMem_tsupport fun h' => h (tsupport_fderiv_subset ℝ h'))))
  set G : ℂ → ℂ := fun w => dbar φ (ζ + w) / w with hG
  have htrans : ∫ z, dbar φ z / (z - ζ) = ∫ w, G w := by
    rw [← integral_add_left_eq_self (fun z => dbar φ z / (z - ζ)) ζ]
    simp [hG]
  have hGm : Measurable G := by
    rw [hG]; exact ((hdc.comp (continuous_const.add continuous_id)).measurable).div measurable_id
  have hGi : Integrable G := by
    refine Integrable.mono' (g := (Metric.ball (0 : ℂ) (R + 1)).indicator
      fun w => Cd * ‖w‖⁻¹) ?_ hGm.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    · exact (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2
        ((MathlibExt.Analysis.BeurlingAhlforsFormulas.integrableOn_inv_norm_ball _).const_mul Cd)
    · by_cases hw : w ∈ Metric.ball (0 : ℂ) (R + 1)
      · rw [indicator_of_mem hw, hG, norm_div]
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hCd _) (inv_nonneg.2 (norm_nonneg _))
      · rw [indicator_of_notMem hw]
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hw
        have : R < dist (ζ + w) ζ := by
          rw [dist_eq_norm, add_sub_cancel_left]; linarith
        rw [hG]; simp [dbar_eq_zero_of_fderiv (hR _ this).2]
  rw [htrans, MathlibExt.Analysis.BeurlingAhlforsFormulas.integral_eq_polar G hGm hGi]
  set P : ℝ → ℝ → ℂ := fun r θ => fderiv ℝ φ (circleMap ζ r θ) (exp (θ * I)) with hP
  have hPc : Continuous (Function.uncurry P) :=
    continuous_fderiv_apply hφ (by simp only [circleMap]; fun_prop) (by fun_prop)
  have hinner : ∀ r ∈ Ioi (0 : ℝ), ∫ θ in Ioo (-π) π, (r : ℂ) * G (circleMap 0 r θ) =
      (1 / 2 : ℂ) * ∫ θ in Ioo (-π) π, P r θ := by
    intro r hr
    have hr0 : r ≠ 0 := (mem_Ioi.1 hr).ne'
    have hQc : Continuous fun θ : ℝ => fderiv ℝ φ (circleMap ζ r θ) (exp (θ * I) * I) :=
      continuous_fderiv_apply hφ (continuous_circleMap ζ r) (by fun_prop)
    have hPθ : Continuous fun θ => P r θ :=
      continuous_fderiv_apply hφ (continuous_circleMap ζ r) (by fun_prop)
    have e : ∀ θ, (r : ℂ) * G (circleMap 0 r θ) = (1 / 2 : ℂ) * (P r θ +
        I * fderiv ℝ φ (circleMap ζ r θ) (exp (θ * I) * I)) := fun θ =>
      polar_integrand_eq φ ζ hr0 θ
    simp_rw [e]
    rw [integral_const_mul,
      integral_add (hPθ.integrableOn_Icc.mono_set Ioo_subset_Icc_self) ?_, integral_const_mul,
      integral_angular_eq_zero hφ ζ hr0, mul_zero, add_zero]
    exact (continuous_const.mul hQc).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul]
  -- Fubini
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
    rw [(hR _ (by rw [dist_circleMap, abs_of_pos (mem_Ioi.1 hr)]; exact hrR)).2]; rfl
  rw [integral_integral_swap hint]
  simp_rw [hP, integral_radial hφ hc ζ]
  rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [pi_pos])]
  simp only [Complex.real_smul]
  push_cast
  ring

section Weak

/-- **Fubini for Cauchy-type operators against bounded weights.** -/
theorem integral_schurOp_mul {k : ℂ × ℂ → ℂ} (hk : IsCauchyType k) (ρ : ℝ) (f : Lp ℂ 2 (μD ρ))
    {g : ℂ → ℂ} (hg : Measurable g) {Cg : ℝ} (hCg : ∀ z, ‖g z‖ ≤ Cg) :
    ∫ z, schurOp (hk.isSchurKernel ρ) f z * g z ∂μD ρ =
      ∫ ζ, f ζ * ∫ z, k (z, ζ) * g z ∂μD ρ ∂μD ρ := by
  have hS := hk.isSchurKernel ρ
  have hf1 : Integrable (f : ℂ → ℂ) (μD ρ) := (Lp.memLp f).integrable one_le_two
  set F : ℂ × ℂ → ℂ := fun p => k p * f p.2 * g p.1 with hF
  have hFm : AEStronglyMeasurable F ((μD ρ).prod (μD ρ)) :=
    (hk.meas.aestronglyMeasurable.mul (hf1.1.comp_snd)).mul
      (hg.aestronglyMeasurable.comp_fst)
  have hFi : Integrable F ((μD ρ).prod (μD ρ)) := by
    refine ⟨hFm, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_prod_symm _ hFm.aemeasurable.eNorm]
    calc ∫⁻ ζ, ∫⁻ z, ‖F (z, ζ)‖ₑ ∂μD ρ ∂μD ρ
        ≤ ∫⁻ ζ, ENNReal.ofReal Cg * (‖f ζ‖ₑ * ∫⁻ z, ‖k (z, ζ)‖ₑ ∂μD ρ) ∂μD ρ := by
          refine lintegral_mono fun ζ => ?_
          rw [← lintegral_const_mul' _ _ (by simp),
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono fun z => ?_
          simp only [hF, eNorm_mul]
          have : ‖g z‖ₑ ≤ ENNReal.ofReal Cg := by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hCg z)
          calc ‖k (z, ζ)‖ₑ * ‖f ζ‖ₑ * ‖g z‖ₑ ≤ ‖k (z, ζ)‖ₑ * ‖f ζ‖ₑ * ENNReal.ofReal Cg := by
                gcongr
            _ = _ := by ring
      _ ≤ ∫⁻ ζ, ENNReal.ofReal Cg * (‖f ζ‖ₑ * ((Real.toNNReal (4 * ρ) : ℝ≥0) : ℝ≥0∞)) ∂μD ρ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hS.col] with ζ hζ
          gcongr
      _ < ∞ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_mul_const' _ _ ENNReal.coe_ne_top]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (ENNReal.mul_lt_top hf1.2 ENNReal.coe_lt_top)
  calc ∫ z, schurOp hS f z * g z ∂μD ρ
      = ∫ z, ∫ ζ, F (z, ζ) ∂μD ρ ∂μD ρ := by
        refine integral_congr_ae ?_
        filter_upwards [schurOp_ae_eq hS f] with z hz
        rw [hz, kernelApply, ← integral_mul_const]
    _ = ∫ ζ, ∫ z, F (z, ζ) ∂μD ρ ∂μD ρ := integral_integral_swap hFi
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
        simp only [hF]
        rw [← integral_const_mul]
        congr 1; ext z; ring

end Weak

theorem dbar_eq_zero_of_notMem {z : ℂ} (hz : z ∉ tsupport φ) : dbar φ z = 0 :=
  dbar_eq_zero_of_fderiv (image_eq_zero_of_notMem_tsupport fun h => hz (tsupport_fderiv_subset ℝ h))

theorem dz_eq_zero_of_notMem {z : ℂ} (hz : z ∉ tsupport φ) : dz φ z = 0 := by
  simp [dz, image_eq_zero_of_notMem_tsupport fun h => hz (tsupport_fderiv_subset ℝ h)]

theorem continuous_dz (hφ : ContDiff ℝ 1 φ) : Continuous (dz φ) := by
  unfold dz
  have := hφ.continuous_fderiv one_ne_zero
  fun_prop

theorem exists_bound_dbar (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∃ C, ∀ z, ‖dbar φ z‖ ≤ C :=
  (continuous_dbar hφ).bounded_above_of_compact_support
    (hc.mono' fun z hz => by by_contra h; exact hz (dbar_eq_zero_of_notMem h))

theorem exists_bound_dz (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∃ C, ∀ z, ‖dz φ z‖ ≤ C :=
  (continuous_dz hφ).bounded_above_of_compact_support
    (hc.mono' fun z hz => by by_contra h; exact hz (dz_eq_zero_of_notMem h))

/-- `(1/π) ∫ ∂̄φ(z) / (z - ζ) dz = -φ(ζ)`. -/
theorem integral_cauchyKernel_mul_dbar (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (ζ : ℂ) :
    ∫ z, cauchyKernel (z, ζ) * dbar φ z = -φ ζ := by
  have e : ∀ z, cauchyKernel (z, ζ) * dbar φ z = (π : ℂ)⁻¹ * (dbar φ z / (z - ζ)) := by
    intro z; simp only [cauchyKernel, mul_inv]; ring
  simp_rw [e]
  rw [integral_const_mul, integral_dbar_div_sub hφ hc ζ]
  have : (π : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  field_simp

theorem fderiv_conj_comp (hφ : ContDiff ℝ 1 φ) (z v : ℂ) :
    fderiv ℝ (fun z => conj (φ z)) z v = conj (fderiv ℝ φ z v) := by
  have h : HasFDerivAt (fun z => conj (φ z))
      ((Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.comp (fderiv ℝ φ z)) z :=
    (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.hasFDerivAt.comp z
      ((hφ.differentiable one_ne_zero z).hasFDerivAt)
  rw [h.fderiv]; rfl

theorem dbar_conj (hφ : ContDiff ℝ 1 φ) (z : ℂ) :
    dbar (fun z => conj (φ z)) z = conj (dz φ z) := by
  simp only [dbar, dz, fderiv_conj_comp hφ, map_mul, map_sub, Complex.conj_I]
  simp only [map_div₀, map_one, map_ofNat]
  ring

/-- `(1/π) ∫ ∂φ(z) / (z̄ - ζ̄) dz = -φ(ζ)`. -/
theorem integral_conjCauchyKernel_mul_dz (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (ζ : ℂ) : ∫ z, conjCauchyKernel (z, ζ) * dz φ z = -φ ζ := by
  have hψ : ContDiff ℝ 1 (fun z => conj (φ z)) :=
    (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).contDiff.comp hφ
  have hψc : HasCompactSupport (fun z => conj (φ z)) := hc.comp_left (map_zero _)
  have h := integral_cauchyKernel_mul_dbar hψ hψc ζ
  simp_rw [dbar_conj hφ] at h
  have h2 := congrArg conj h
  rw [← integral_conj] at h2
  simpa [cauchyKernel, conjCauchyKernel, map_mul, map_inv₀, Complex.conj_ofReal] using h2

theorem integral_disc_eq_integral {g : ℂ → ℂ} {ρ : ℝ} (hg : ∀ z ∉ disc ρ, g z = 0) :
    ∫ z, g z ∂μD ρ = ∫ z, g z :=
  setIntegral_eq_integral_of_forall_compl_eq_zero hg

/-- **Weak `∂̄ ∂̄⁻¹ f = f`** on `D_ρ`. -/
theorem integral_dbarInv_mul_dbar (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) {ρ : ℝ}
    (hs : tsupport φ ⊆ disc ρ) (f : Lp ℂ 2 (μD ρ)) :
    ∫ z, dbarInv ρ f z * dbar φ z ∂μD ρ = -∫ z, f z * φ z ∂μD ρ := by
  obtain ⟨C, hC⟩ := exists_bound_dbar hφ hc
  rw [dbarInv,
    integral_schurOp_mul isCauchyType_cauchyKernel ρ f (continuous_dbar hφ).measurable hC,
    ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  dsimp only
  rw [integral_disc_eq_integral (fun z hz => by rw [dbar_eq_zero_of_notMem fun h => hz (hs h),
    mul_zero]), integral_cauchyKernel_mul_dbar hφ hc]
  ring

/-- **Weak `∂ ∂⁻¹ f = f`** on `D_ρ`. -/
theorem integral_dInv_mul_dz (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) {ρ : ℝ}
    (hs : tsupport φ ⊆ disc ρ) (f : Lp ℂ 2 (μD ρ)) :
    ∫ z, dInv ρ f z * dz φ z ∂μD ρ = -∫ z, f z * φ z ∂μD ρ := by
  obtain ⟨C, hC⟩ := exists_bound_dz hφ hc
  rw [dInv,
    integral_schurOp_mul isCauchyType_conjCauchyKernel ρ f (continuous_dz hφ).measurable hC,
    ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  dsimp only
  rw [integral_disc_eq_integral (fun z hz => by rw [dz_eq_zero_of_notMem fun h => hz (hs h),
    mul_zero]), integral_conjCauchyKernel_mul_dz hφ hc]
  ring

/-- **Weak `∂̄ A_τ f = e^{-2iτψ} f`** on `D_ρ`. -/
theorem integral_twistedDbarInv_mul_dbar (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    {ρ : ℝ} (hs : tsupport φ ⊆ disc ρ) (z₀ : ℂ) (τ : ℝ) (f : Lp ℂ 2 (μD ρ)) :
    ∫ z, twistedDbarInv ρ z₀ τ f z * dbar φ z ∂μD ρ =
      -∫ z, bukhgeimPhase z₀ (-τ) z * f z * φ z ∂μD ρ := by
  obtain ⟨C, hC⟩ := exists_bound_dbar hφ hc
  rw [twistedDbarInv, integral_schurOp_mul (isCauchyType_twistedKernel z₀ τ) ρ f
    (continuous_dbar hφ).measurable hC,
    ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  dsimp only
  simp only [twistedKernel]
  have e : ∀ z, cauchyKernel (z, ζ) * bukhgeimPhase z₀ (-τ) ζ * dbar φ z =
      bukhgeimPhase z₀ (-τ) ζ * (cauchyKernel (z, ζ) * dbar φ z) := fun z => by ring
  simp_rw [e]
  rw [integral_const_mul, integral_disc_eq_integral (fun z hz => by
    rw [dbar_eq_zero_of_notMem fun h => hz (hs h), mul_zero]), integral_cauchyKernel_mul_dbar hφ hc]
  ring

section Calculus

theorem dbar_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dbar (fun w => f w * g w) z = f z * dbar g z + g z * dbar f z := by
  simp only [dbar, fderiv_fun_mul hf hg, add_apply,
    smul_apply, smul_eq_mul]
  ring

theorem dz_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dz (fun w => f w * g w) z = f z * dz g z + g z * dz f z := by
  simp only [dz, fderiv_fun_mul hf hg, add_apply,
    smul_apply, smul_eq_mul]
  ring

/-- Holomorphic functions satisfy `∂̄ f = 0`. -/
theorem dbar_eq_zero_of_differentiableAt {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    dbar f z = 0 := by
  rw [dbar, hf.fderiv_restrictScalars ℝ]
  simp only [ContinuousLinearMap.coe_restrictScalars']
  have h1 : fderiv ℂ f z I = I * fderiv ℂ f z 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [h1]
  linear_combination (1 / 2 * fderiv ℂ f z 1) * I_sq

theorem fderiv_conj_comp' {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (v : ℂ) :
    fderiv ℝ (fun z => conj (f z)) z v = conj (fderiv ℝ f z v) := by
  have h : HasFDerivAt (fun z => conj (f z))
      ((Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.comp (fderiv ℝ f z)) z :=
    (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.hasFDerivAt.comp z hf.hasFDerivAt
  rw [h.fderiv]; rfl

theorem dz_conj {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dz (fun z => conj (f z)) z = conj (dbar f z) := by
  simp only [dbar, dz, fderiv_conj_comp' hf, map_mul, map_add, Complex.conj_I]
  simp only [map_div₀, map_one, map_ofNat]
  ring

/-- Antiholomorphic functions satisfy `∂ f̄ = 0`. -/
theorem dz_conj_eq_zero {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    dz (fun z => conj (f z)) z = 0 := by
  rw [dz_conj (hf.restrictScalars ℝ), dbar_eq_zero_of_differentiableAt hf, map_zero]

theorem hasFDerivAt_fderiv_apply (hφ : ContDiff ℝ 2 φ) (z u : ℂ) :
    HasFDerivAt (fun w => fderiv ℝ φ w u)
      ((ContinuousLinearMap.apply ℝ ℂ u).comp (fderiv ℝ (fderiv ℝ φ) z)) z := by
  have hd : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  exact (ContinuousLinearMap.apply ℝ ℂ u).hasFDerivAt.comp z (hd z).hasFDerivAt

theorem fderiv_dz_apply (hφ : ContDiff ℝ 2 φ) (z v : ℂ) :
    fderiv ℝ (dz φ) z v = (1 / 2 : ℂ) *
      (fderiv ℝ (fderiv ℝ φ) z v 1 - I * fderiv ℝ (fderiv ℝ φ) z v I) := by
  have h : HasFDerivAt (fun w => (1 / 2 : ℂ) * (fderiv ℝ φ w 1 - I * fderiv ℝ φ w I)) _ z :=
    ((hasFDerivAt_fderiv_apply hφ z 1).sub
      ((hasFDerivAt_fderiv_apply hφ z I).const_mul I)).const_mul (1 / 2 : ℂ)
  have e : dz φ = fun w => (1 / 2 : ℂ) * (fderiv ℝ φ w 1 - I * fderiv ℝ φ w I) := rfl
  rw [e, h.fderiv]
  simp

/-- `Δ = 4 ∂̄ ∂` on `C²` functions. -/
theorem laplacian_eq_four_dbar_dz (hφ : ContDiff ℝ 2 φ) (z : ℂ) :
    Δ φ z = 4 * dbar (dz φ) z := by
  have hsymm : IsSymmSndFDerivAt ℝ φ z := hφ.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [dbar, fderiv_dz_apply hφ, fderiv_dz_apply hφ, hsymm I 1]
  linear_combination (fderiv ℝ (fderiv ℝ φ) z I I) * I_sq

theorem contDiff_dz (hφ : ContDiff ℝ 2 φ) : ContDiff ℝ 1 (dz φ) := by
  have h : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (m := 1) le_rfl
  have h1 : ContDiff ℝ 1 (fun w => fderiv ℝ φ w 1) := h.clm_apply contDiff_const
  have h2 : ContDiff ℝ 1 (fun w => fderiv ℝ φ w I) := h.clm_apply contDiff_const
  exact contDiff_const.mul (h1.sub (contDiff_const.mul h2))

theorem integral_fderiv_apply_eq_zero {χ : ℂ → ℂ} (hχ : ContDiff ℝ 1 χ)
    (hc : HasCompactSupport χ) (v : ℂ) : ∫ z, fderiv ℝ χ z v = 0 := by
  have hcont : Continuous fun z => fderiv ℝ χ z v :=
    (hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hsupp : HasCompactSupport fun z => fderiv ℝ χ z v :=
    hc.fderiv_apply (𝕜 := ℝ) v
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : ℂ => (1 : ℂ)) (g := χ) (v := v) (by simp)
    (by simpa using hcont.integrable_of_hasCompactSupport hsupp)
    (by simpa using hχ.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hχ.differentiable one_ne_zero x)
  simpa using h

theorem integral_dbar_eq_zero {χ : ℂ → ℂ} (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) :
    ∫ z, dbar χ z = 0 := by
  have hcont : ∀ v, Continuous fun z => fderiv ℝ χ z v := fun v =>
    (hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi : ∀ v, Integrable fun z => fderiv ℝ χ z v := fun v =>
    (hcont v).integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) v)
  simp only [dbar]
  rw [integral_const_mul, integral_add (hi 1) ((hi I).const_mul I), integral_const_mul,
    integral_fderiv_apply_eq_zero hχ hc, integral_fderiv_apply_eq_zero hχ hc]
  simp

end Calculus

section PDE

/-- Bukhgeim's harmonic exponential `e^{τ (z - z₀)²}`. -/
def cgoExp (z₀ : ℂ) (τ : ℝ) (z : ℂ) : ℂ := Complex.exp (τ * (z - z₀) ^ 2)

theorem differentiable_cgoExp (z₀ : ℂ) (τ : ℝ) : Differentiable ℂ (cgoExp z₀ τ) := by
  unfold cgoExp; fun_prop

theorem contDiff_cgoExp (z₀ : ℂ) (τ : ℝ) : ContDiff ℝ 1 (cgoExp z₀ τ) := by
  unfold cgoExp; fun_prop

theorem bukhgeimPhase_neg_mul_cgoExp (z₀ : ℂ) (τ : ℝ) (z : ℂ) :
    bukhgeimPhase z₀ (-τ) z * cgoExp z₀ τ z = conj (cgoExp z₀ τ z) := by
  unfold bukhgeimPhase cgoExp
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  generalize (z - z₀) ^ 2 = w
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]; ring

theorem bukhgeimPhase_mul_conj_cgoExp (z₀ : ℂ) (τ : ℝ) (z : ℂ) :
    bukhgeimPhase z₀ τ z * conj (cgoExp z₀ τ z) = cgoExp z₀ τ z := by
  unfold bukhgeimPhase cgoExp
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  generalize (z - z₀) ^ 2 = w
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]; ring

theorem integrable_lp_mul {ρ : ℝ} (f : Lp ℂ 2 (μD ρ)) {g : ℂ → ℂ}
    (hg : AEStronglyMeasurable g (μD ρ)) {C : ℝ} (hC : ∀ z, ‖g z‖ ≤ C) :
    Integrable (fun z => f z * g z) (μD ρ) :=
  ((Lp.memLp f).integrable one_le_two).mul_bdd hg (Eventually.of_forall hC)

theorem tsupport_subset_of_eq_zero {χ : ℂ → ℂ} {s : Set ℂ} (hs : IsClosed s)
    (h : ∀ z ∉ s, χ z = 0) : tsupport χ ⊆ s :=
  closure_minimal (fun z hz => by by_contra h'; exact hz (h z h')) hs

/-- **Weak form of the Bukhgeim CGO equation.** If `r` solves the remainder equation
`r = ∂̄⁻¹[e^{-2iτψ} ∂⁻¹(-(1/4) e^{2iτψ} V (1 + r))]` on `D_ρ`, then
`u = e^{τ(z - z₀)²}(1 + r)` is a distributional solution of `(Δ + V) u = 0` in `D_ρ`:
`∫ u (Δφ + V φ) = 0` for every `C²` test function `φ` with compact support in `D_ρ`. -/
theorem cgo_weak_pde {ρ : ℝ} (z₀ : ℂ) {V : ℂ → ℂ} (hV : Measurable V) {M : ℝ≥0}
    (hVM : ∀ z, ‖V z‖ ≤ M) (τ : ℝ) {f r : Lp ℂ 2 (μD ρ)} (hf : f =ᵐ[μD ρ] fun _ => (1 : ℂ))
    (hr : r = twistedDbarInv ρ z₀ τ (dInv ρ (potentialOp ρ z₀ hV hVM τ (f + r))))
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ disc ρ) :
    ∫ z, cgoExp z₀ τ z * (1 + r z) * (Δ φ z + V z * φ z) ∂μD ρ = 0 := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hdz : ContDiff ℝ 1 (dz φ) := contDiff_dz hφ
  have hE : ContDiff ℝ 1 (cgoExp z₀ τ) := contDiff_cgoExp z₀ τ
  -- the two test functions
  have hχ₁ : ContDiff ℝ 1 (fun z => cgoExp z₀ τ z * dz φ z) := hE.mul hdz
  have hχ₂ : ContDiff ℝ 1 (fun z => conj (cgoExp z₀ τ z) * φ z) :=
    ((Complex.conjCLE : ℂ ≃L[ℝ] ℂ).contDiff.comp hE).mul hφ1
  have hs₁ : tsupport (fun z => cgoExp z₀ τ z * dz φ z) ⊆ tsupport φ :=
    tsupport_subset_of_eq_zero (isClosed_tsupport _) fun z hz => by
      rw [dz_eq_zero_of_notMem hz, mul_zero]
  have hc₁ : HasCompactSupport (fun z => cgoExp z₀ τ z * dz φ z) :=
    hc.mono' ((subset_tsupport _).trans hs₁)
  have hs₂ : tsupport (fun z => conj (cgoExp z₀ τ z) * φ z) ⊆ tsupport φ :=
    tsupport_mul_subset_right
  have hc₂ : HasCompactSupport (fun z => conj (cgoExp z₀ τ z) * φ z) :=
    hc.mono' ((subset_tsupport _).trans hs₂)
  -- pointwise calculus
  have hdb₁ : ∀ z, dbar (fun z => cgoExp z₀ τ z * dz φ z) z =
      cgoExp z₀ τ z * dbar (dz φ) z := fun z => by
    rw [dbar_mul (hE.differentiable one_ne_zero z) (hdz.differentiable one_ne_zero z),
      dbar_eq_zero_of_differentiableAt (differentiable_cgoExp z₀ τ z), mul_zero, add_zero]
  have hdz₂ : ∀ z, dz (fun z => conj (cgoExp z₀ τ z) * φ z) z =
      conj (cgoExp z₀ τ z) * dz φ z := fun z => by
    have hcE : Differentiable ℝ (fun z => conj (cgoExp z₀ τ z)) :=
      ((Complex.conjCLE : ℂ ≃L[ℝ] ℂ).contDiff.comp hE).differentiable one_ne_zero
    rw [dz_mul (hcE z) (hφ1.differentiable one_ne_zero z),
      dz_conj_eq_zero (differentiable_cgoExp z₀ τ z), mul_zero, add_zero]
  -- weak identities
  have hw₁ := integral_twistedDbarInv_mul_dbar hχ₁ hc₁ (hs₁.trans hs) z₀ τ
    (dInv ρ (potentialOp ρ z₀ hV hVM τ (f + r)))
  rw [← hr] at hw₁
  have hw₂ := integral_dInv_mul_dz hχ₂ hc₂ (hs₂.trans hs) (potentialOp ρ z₀ hV hVM τ (f + r))
  have hP : ∫ z, bukhgeimPhase z₀ (-τ) z * dInv ρ (potentialOp ρ z₀ hV hVM τ (f + r)) z *
      (cgoExp z₀ τ z * dz φ z) ∂μD ρ =
      ∫ z, dInv ρ (potentialOp ρ z₀ hV hVM τ (f + r)) z *
        dz (fun z => conj (cgoExp z₀ τ z) * φ z) z ∂μD ρ := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hdz₂, ← bukhgeimPhase_neg_mul_cgoExp z₀ τ z]
    ring
  -- the bounded weight `B = e^{τΦ} φ V`
  obtain ⟨C, hC⟩ := ((contDiff_cgoExp z₀ τ).continuous.mul hφ1.continuous
    ).bounded_above_of_compact_support (hc.mul_left (f := cgoExp z₀ τ))
  set B : ℂ → ℂ := fun z => cgoExp z₀ τ z * V z * φ z with hB
  have hBm : AEStronglyMeasurable B (μD ρ) :=
    (((contDiff_cgoExp z₀ τ).continuous.measurable.mul hV).mul
      hφ1.continuous.measurable).aestronglyMeasurable
  have hBC : ∀ z, ‖B z‖ ≤ C * M := fun z => by
    have := hC z
    simp only [Pi.mul_apply] at this
    rw [hB]; dsimp only
    rw [mul_right_comm, norm_mul]
    exact mul_le_mul this (hVM z) (norm_nonneg _) ((norm_nonneg _).trans this)
  have hBi : Integrable B (μD ρ) := Integrable.of_bound hBm (C * M) (Eventually.of_forall hBC)
  have hrBi : Integrable (fun z => r z * B z) (μD ρ) := integrable_lp_mul r hBm hBC
  have hG : ∫ z, potentialOp ρ z₀ hV hVM τ (f + r) z * (conj (cgoExp z₀ τ z) * φ z) ∂μD ρ =
      -(1 / 4 : ℂ) * (∫ z, B z ∂μD ρ + ∫ z, r z * B z ∂μD ρ) := by
    rw [← integral_add hBi hrBi, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [mulOp_ae_eq (measurable_potentialPhase hV z₀ τ)
      (norm_potentialPhase_le hVM z₀ τ) (f + r), Lp.coeFn_add f r, hf] with z h1 h2 h3
    rw [potentialOp, h1, h2, Pi.add_apply, h3, potentialPhase, hB]
    dsimp only
    linear_combination (-(1 / 4) * V z * φ z * (1 + r z)) * bukhgeimPhase_mul_conj_cgoExp z₀ τ z
  -- `∫ ∂̄χ₁ = 0`
  have hD : ∫ z, dbar (fun z => cgoExp z₀ τ z * dz φ z) z ∂μD ρ = 0 := by
    rw [integral_disc_eq_integral fun z hz => dbar_eq_zero_of_notMem fun h => hz (hs (hs₁ h)),
      integral_dbar_eq_zero hχ₁ hc₁]
  obtain ⟨C₁, hC₁⟩ := exists_bound_dbar hχ₁ hc₁
  have hDi : Integrable (fun z => dbar (fun z => cgoExp z₀ τ z * dz φ z) z) (μD ρ) :=
    ((continuous_dbar hχ₁).integrable_of_hasCompactSupport (hc₁.mono' fun z hz => by
      by_contra h; exact hz (dbar_eq_zero_of_notMem h))).restrict
  have hrDi : Integrable (fun z => r z * dbar (fun z => cgoExp z₀ τ z * dz φ z) z) (μD ρ) :=
    integrable_lp_mul r (continuous_dbar hχ₁).aestronglyMeasurable hC₁
  -- assembly
  have hpt : ∀ z, cgoExp z₀ τ z * (1 + r z) * (Δ φ z + V z * φ z) =
      4 * dbar (fun z => cgoExp z₀ τ z * dz φ z) z +
        4 * (r z * dbar (fun z => cgoExp z₀ τ z * dz φ z) z) + (B z + r z * B z) := fun z => by
    rw [laplacian_eq_four_dbar_dz hφ, hdb₁, hB]
    ring
  simp_rw [hpt]
  have hi₁ : Integrable (fun z => 4 * dbar (fun z => cgoExp z₀ τ z * dz φ z) z +
      4 * (r z * dbar (fun z => cgoExp z₀ τ z * dz φ z) z)) (μD ρ) :=
    (hDi.const_mul 4).add (hrDi.const_mul 4)
  have hi₂ : Integrable (fun z => B z + r z * B z) (μD ρ) := hBi.add hrBi
  rw [integral_add hi₁ hi₂,
    integral_add (hDi.const_mul 4) (hrDi.const_mul 4), integral_const_mul, integral_const_mul,
    integral_add hBi hrBi, hD, hw₁, hP, hw₂, hG]
  ring

/-- The constant function `1` in `L²(D_ρ)`. -/
def oneLp (ρ : ℝ) : Lp ℂ 2 (μD ρ) := (memLp_const (1 : ℂ)).toLp _

theorem oneLp_ae_eq (ρ : ℝ) : (oneLp ρ : ℂ → ℂ) =ᵐ[μD ρ] fun _ => (1 : ℂ) :=
  MemLp.coeFn_toLp _

/-- **Bukhgeim CGO solutions on a disc.** For a bounded measurable potential `V` and any centre
`z₀`, there are remainders `r_τ ∈ L²(D_ρ)` with `‖r_τ‖ → 0` such that, for all large `τ`,
`u_τ = e^{τ(z - z₀)²}(1 + r_τ)` solves `(Δ + V) u_τ = 0` in `D_ρ` in the sense of distributions;
`r_τ` is the unique solution of the remainder equation. -/
theorem bukhgeim_cgo_solution (ρ : ℝ) (z₀ : ℂ) {V : ℂ → ℂ} (hV : Measurable V) {M : ℝ≥0}
    (hVM : ∀ z, ‖V z‖ ≤ M) :
    ∃ r : ℝ → Lp ℂ 2 (μD ρ), Tendsto (fun τ => ‖r τ‖) atTop (𝓝 0) ∧
      ∀ᶠ τ in atTop,
        r τ = twistedDbarInv ρ z₀ τ (dInv ρ (potentialOp ρ z₀ hV hVM τ (oneLp ρ + r τ))) ∧
        ∀ φ : ℂ → ℂ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ disc ρ →
          ∫ z, cgoExp z₀ τ z * (1 + r τ z) * (Δ φ z + V z * φ z) ∂μD ρ = 0 := by
  obtain ⟨r, hr, hlim⟩ := bukhgeim_cgo_remainder ρ z₀ hV hVM (oneLp ρ)
  refine ⟨r, hlim, ?_⟩
  filter_upwards [hr] with τ hτ
  exact ⟨hτ.1, fun φ hφ hc hs => cgo_weak_pde z₀ hV hVM τ (oneLp_ae_eq ρ) hτ.1 hφ hc hs⟩

end PDE

end MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D

end
