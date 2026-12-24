/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FaddeevResolventLp3D
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# CGO solutions for `L^{3/2}` potentials supported in a ball (AH85, rung 5)

For `ζ = τ (e₀ - i e₁)`, `τ ≥ 0`, the Faddeev kernel `G_ζ = faddeevKernel3D τ` and the uniform
resolvent `R_ζ = faddeevResolventOp hτ : L^{6/5} → L^6` (`‖R_ζ‖ ≤ 32 S²`, rung 4):

* **5a, `tendsto_lintegral_faddeevKernel3D_closedBall`**: `‖G_ζ‖_{L¹(B_ρ)} → 0` as `τ → ∞`,
  for every radius `ρ`. Pointwise decay of the angular average `faddeevAvg` by Riemann–Lebesgue
  after `s = cos θ`, then dominated convergence with the dominator `32 Φ` of rung 3a.
* **5b, `eLpNorm_lconv_le`**: Young's inequality in lintegral form,
  `‖∫⁻ k(t) |f(x - t)| dt‖_p ≤ (∫⁻ k) ‖f‖_p` for `1 ≤ p < ∞`. The proof (Hölder for the
  measure `k dt`, Tonelli, translation invariance) is adapted from the Minkowski/Young lemmas
  of `MathlibExt.Analysis.Scattering.HabermanLittlewoodPaley3D` (AH81, atlas-lean draft PR #1061).
* **5c**: the ball-restricted operator `S_τ v = q · R_ζ(1_B v)` on `L^{6/5}`
  (**`cgoBallOp`**) obeys `‖S_τ‖ ≤ 32 S² ‖q₁‖_{3/2} + M ‖G_ζ‖_{L¹(B_{2R})}` for any split
  `q = q₁ + q₂`, `|q₂| ≤ M`, `q₂ = 0` off `B` (**`eLpNorm_cgoBallOp_le`**), hence
  `‖S_τ‖ ≤ 1/2` for all large `τ` (**`exists_tau_norm_cgoBallOp_le`**) for **every**
  `q ∈ L^{3/2}` vanishing off `B = closedBall 0 R`, with no smallness assumption on `q`.
  Consequences, by the Neumann series for `1 - S_τ`:
  - **`exists_tau_cgo`**: for large `τ`, `u = f + R_ζ(q u)` has exactly one solution in `L^6`
    for every `f ∈ L^6`, and `‖u‖ ≤ (1 + 64 S² ‖q‖) ‖f‖`;
  - **`exists_tau_cgo_psi`**: the CGO correction `ψ = R_ζ(q(1 + ψ))` exists uniquely, with
    `‖ψ‖₆ ≤ 64 S² ‖q‖_{6/5}` and `‖1_B ψ‖_{6/5} ≤ 2 ‖G_ζ‖_{L¹(B_{2R})} ‖q‖_{6/5}`;
  - **`tendsto_eLpNorm_indicator_cgo_psi`**: `‖1_B ψ_τ‖_{6/5} → 0` as `τ → ∞`.

Only the direction pair `ζ = τ (e₀ - i e₁)` is treated; rotations and general `ζ · ζ = 0` are
left to rung 6. That `e^{x·ζ}(1 + ψ)` is a weak solution of `(-Δ + q) u = 0` is not proved here.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal FourierTransform Convolution
open MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D
open MathlibExt.Analysis.Scattering.FaddeevKernelFundamental3D
open MathlibExt.Analysis.Scattering.FaddeevResolventLp3D

namespace MathlibExt.Analysis.Scattering.FaddeevCGOBall3D

theorem cos_image_Ioo : cos '' Ioo 0 π = Ioo (-1) 1 := by
  ext s; constructor
  · rintro ⟨θ, ⟨h0, hπ⟩, rfl⟩
    have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 hπ
    have h1 : cos θ ^ 2 < 1 := by nlinarith [sin_sq_add_cos_sq θ]
    have : |cos θ| < 1 := by simpa using h1
    exact abs_lt.1 this
  · rintro ⟨h1, h2⟩
    exact ⟨arccos s, ⟨arccos_pos.2 h2, arccos_lt_pi.2 h1⟩, cos_arccos h1.le h2.le⟩

/-- Change of variables `s = cos θ` on `(0, π)`. -/
theorem integral_Ioo_cos (F : ℝ → ℂ) :
    ∫ θ in Ioo 0 π, F (cos θ) = ∫ s in Ioo (-1) 1, ((√(1 - s ^ 2))⁻¹ : ℝ) • F s := by
  rw [← cos_image_Ioo, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (f' := fun θ => -sin θ) (fun θ _ => (hasDerivAt_cos θ).hasDerivWithinAt)
    (strictAntiOn_cos.mono Ioo_subset_Icc_self).injOn]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ ⟨h0, hπ⟩ => ?_
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 hπ
  have hsq : √(1 - cos θ ^ 2) = sin θ := by
    rw [← sin_sq, sqrt_sq hs.le]
  simp only [abs_neg, abs_of_pos hs, hsq, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

/-- `∫₀^{2π} F(cos θ) = 2 ∫₀^π F(cos θ)`. -/
theorem integral_two_pi_cos {F : ℝ → ℂ} (hF : Continuous F) :
    ∫ θ in (0 : ℝ)..2 * π, F (cos θ) = 2 * ∫ θ in (0 : ℝ)..π, F (cos θ) := by
  have hc : ∀ a b : ℝ, IntervalIntegrable (fun θ => F (cos θ)) volume a b := fun a b =>
    (hF.comp continuous_cos).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc 0 π) (hc π (2 * π))]
  have h2 : ∫ θ in π..2 * π, F (cos θ) = ∫ θ in (0 : ℝ)..π, F (cos θ) := by
    have := intervalIntegral.integral_comp_sub_left (fun θ => F (cos θ)) (2 * π) (a := 0) (b := π)
    simp only [cos_two_pi_sub, sub_zero, show 2 * π - π = π by ring] at this
    rw [this]
  rw [h2]; ring

/-- Complex form of the angular integrand. -/
noncomputable def avgC (τ x r s : ℝ) : ℂ :=
  Complex.exp (((τ * r * s : ℝ) : ℂ) * Complex.I) / ((x : ℂ) + Complex.I * ((r * s : ℝ) : ℂ))

theorem continuous_avgC (τ : ℝ) {x : ℝ} (hx : x ≠ 0) (r : ℝ) : Continuous (avgC τ x r) := by
  have hden : ∀ s : ℝ, (x : ℂ) + Complex.I * ((r * s : ℝ) : ℂ) ≠ 0 := fun s h => by
    apply hx
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.zero_re] at this
    linarith
  have h1 : Continuous fun s : ℝ => Complex.exp (((τ * r * s : ℝ) : ℂ) * Complex.I) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)
  have h2 : Continuous fun s : ℝ => (x : ℂ) + Complex.I * ((r * s : ℝ) : ℂ) :=
    continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))
  exact h1.div h2 hden

theorem avgIntegrand_eq_re (τ x r θ : ℝ) : avgIntegrand τ x r θ = (avgC τ x r (cos θ)).re := by
  unfold avgIntegrand avgC
  rw [Complex.div_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.normSq_apply]
  ring_nf

theorem faddeevAvg_eq (τ : ℝ) {x : ℝ} (hx : x ≠ 0) (r : ℝ) :
    faddeevAvg τ x r = (2 * π)⁻¹ * (2 * ∫ s in Ioo (-1) 1,
      ((√(1 - s ^ 2))⁻¹ : ℝ) • avgC τ x r s).re := by
  unfold faddeevAvg
  simp_rw [avgIntegrand_eq_re]
  have hc := continuous_avgC τ hx r
  rw [← integral_Ioo_cos, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le pi_pos.le,
    ← integral_two_pi_cos hc]
  congr 1
  exact (Complex.reCLM.intervalIntegral_comp_comm
    ((hc.comp continuous_cos).intervalIntegrable (μ := volume) 0 (2 * π)))

/-- **Riemann–Lebesgue for the angular average**: `A_τ(x₁, r) → 0` as `τ → ∞`, `x₁ ≠ 0`,
`r > 0`. -/
theorem tendsto_faddeevAvg {x r : ℝ} (hx : x ≠ 0) (hr : 0 < r) :
    Tendsto (fun τ => faddeevAvg τ x r) atTop (𝓝 0) := by
  set ψ : ℝ → ℂ := (Ioo (-1 : ℝ) 1).indicator fun s =>
    ((√(1 - s ^ 2))⁻¹ : ℝ) • ((x : ℂ) + Complex.I * ((r * s : ℝ) : ℂ))⁻¹
  set ω : ℝ → ℝ := fun τ => -(τ * r) / (2 * π)
  have hrep : ∀ τ, (∫ s in Ioo (-1) 1, ((√(1 - s ^ 2))⁻¹ : ℝ) • avgC τ x r s) =
      ∫ v : ℝ, 𝐞 (-(v * ω τ)) • ψ v := fun τ => by
    rw [← integral_indicator measurableSet_Ioo]
    congr 1; funext v
    by_cases hv : v ∈ Ioo (-1 : ℝ) 1
    · rw [indicator_of_mem hv]
      simp only [ψ]
      rw [indicator_of_mem hv, Circle.smul_def, Real.fourierChar_apply,
        avgC, smul_eq_mul, Complex.real_smul, Complex.real_smul, div_eq_mul_inv]
      have : 2 * π * -(v * ω τ) = τ * r * v := by
        simp only [ω]; field_simp
      rw [this]; ring
    · rw [indicator_of_notMem hv]
      simp only [ψ]
      rw [indicator_of_notMem hv, smul_zero]
  have hω : Tendsto ω atTop (cocompact ℝ) := by
    refine Tendsto.mono_right ?_ atBot_le_cocompact
    have : Tendsto (fun τ : ℝ => τ * (r / (2 * π))) atTop atTop :=
      tendsto_id.atTop_mul_const (by positivity)
    refine (tendsto_neg_atTop_atBot.comp this).congr fun τ => ?_
    simp only [ω, Function.comp]; ring
  have hRL := (Real.tendsto_integral_exp_smul_cocompact ψ).comp hω
  have h2 : Tendsto (fun τ => (2 * π)⁻¹ * (2 * ∫ v : ℝ, 𝐞 (-(v * ω τ)) • ψ v).re) atTop
      (𝓝 ((2 * π)⁻¹ * (2 * (0 : ℂ)).re)) :=
    ((Complex.continuous_re.tendsto _).comp (hRL.const_mul 2)).const_mul _
  simp only [mul_zero, Complex.zero_re] at h2
  refine h2.congr fun τ => ?_
  rw [faddeevAvg_eq τ hx r, hrep]

theorem ae_coord_one_ne_zero : ∀ᵐ x : R3, x 1 ≠ 0 := by
  have h : (volume : Measure R3)
      (LinearMap.ker ((EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ) : R3 →ₗ[ℝ] ℝ)) = 0 := by
    apply Measure.addHaar_submodule
    intro htop
    have : EuclideanSpace.single (1 : Fin 3) (1 : ℝ) ∈ LinearMap.ker
        ((EuclideanSpace.proj (1 : Fin 3) : R3 →L[ℝ] ℝ) : R3 →ₗ[ℝ] ℝ) := htop ▸ Submodule.mem_top
    simp at this
  rw [ae_iff]
  convert h using 2
  ext x; simp

/-- Pointwise decay of the explicit kernel, off the coordinate planes `x₀ = 0` and `x₁ = 0`. -/
theorem tendsto_faddeevKernel3D {x : R3} (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) :
    Tendsto (fun τ => faddeevKernel3D τ x) atTop (𝓝 0) := by
  have hr : 0 < √(x 1 ^ 2 + x 2 ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hn : ∀ τ, ‖faddeevKernel3D τ x‖ = |faddeevProfile τ (x 0) √(x 1 ^ 2 + x 2 ^ 2)| := by
    intro τ
    unfold faddeevKernel3D
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  simp_rw [hn]
  refine (tendsto_zero_iff_abs_tendsto_zero _).1 ?_
  have hA := tendsto_faddeevAvg h0 hr
  have hE : Tendsto (fun τ => 2 * (if 0 < x 0 then exp (-(τ * x 0)) else 0) /
      √(x 0 ^ 2 + √(x 1 ^ 2 + x 2 ^ 2) ^ 2)) atTop (𝓝 0) := by
    by_cases hp : 0 < x 0
    · simp only [hp, ite_true]
      have : Tendsto (fun τ => exp (-(τ * x 0))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          (tendsto_id.atTop_mul_const hp))
      simpa using (this.const_mul 2).div_const _
    · simp [hp]
  have := (hA.sub hE).const_mul (4 * π)⁻¹
  simp only [sub_zero, mul_zero] at this
  exact this

/-- **Rung 5a.** The `L¹` mass of the Faddeev kernel on any ball tends to `0` as `τ → ∞`. -/
theorem tendsto_lintegral_faddeevKernel3D_closedBall (ρ : ℝ) :
    Tendsto (fun τ => ∫⁻ x in Metric.closedBall (0 : R3) ρ, ‖faddeevKernel3D τ x‖ₑ) atTop
      (𝓝 0) := by
  have h0 : (∫⁻ _x in Metric.closedBall (0 : R3) ρ, (0 : ℝ≥0∞)) = 0 := lintegral_zero
  rw [← h0]
  refine tendsto_lintegral_filter_of_dominated_convergence'
    (fun x => 32 * ENNReal.ofReal (newtonKernel3D x)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun τ => (aestronglyMeasurable_faddeevKernel3D τ).eNorm.restrict
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    exact ae_restrict_of_ae (faddeevKernel_le_newton hτ)
  · have hI : IntegrableOn newtonKernel3D (Metric.closedBall (0 : R3) ρ) volume :=
      locallyIntegrable_newtonKernel3D.integrableOn_isCompact (isCompact_closedBall _ _)
    rw [lintegral_const_mul' _ _ (by simp)]
    refine ENNReal.mul_ne_top (by simp) ?_
    have := hI.2
    rw [HasFiniteIntegral] at this
    refine (lt_of_le_of_lt (lintegral_mono fun x => ?_) this).ne
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  · filter_upwards [ae_restrict_of_ae ae_coord_ne_zero, ae_restrict_of_ae ae_coord_one_ne_zero]
      with x hx0 hx1
    have := (continuous_eNorm.tendsto (0 : ℂ)).comp (tendsto_faddeevKernel3D hx0 hx1)
    simp only [eNorm_zero] at this
    exact this


theorem lintegral_mul_rpow_le {T : Type*} [MeasurableSpace T] (ν : Measure T) {r : ℝ} (hr : 1 ≤ r)
    {w φ : T → ℝ≥0∞} (hw : AEMeasurable w ν) (hφ : AEMeasurable φ ν) :
    (∫⁻ t, w t * φ t ∂ν) ^ r ≤ (∫⁻ t, w t ∂ν) ^ (r - 1) * ∫⁻ t, w t * φ t ^ r ∂ν := by
  rcases hr.eq_or_lt with rfl | hr1
  · simp
  set q := Real.conjExponent r
  have hpq : r.HolderConjugate q := .conjExponent hr1
  have hr0 : 0 < r := by linarith
  have hq0 : 0 < q := hpq.symm.pos
  have hsplit : ∀ t, w t * φ t = w t ^ (1 / q) * (w t ^ (1 / r) * φ t) := by
    intro t
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
      add_comm, hpq.one_div_add_one_div, div_one, ENNReal.rpow_one]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq.symm
    (f := fun t => w t ^ (1 / q)) (g := fun t => w t ^ (1 / r) * φ t)
    (hw.pow_const _) ((hw.pow_const _).mul (hφ))
  simp only [Pi.mul_apply] at hH
  have e1 : ∀ t, (w t ^ (1 / q)) ^ q = w t := fun t => by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  have e2 : ∀ t, (w t ^ (1 / r) * φ t) ^ r = w t * φ t ^ r := fun t => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne',
      ENNReal.rpow_one]
  simp only [e1, e2, ← hsplit] at hH
  calc (∫⁻ t, w t * φ t ∂ν) ^ r
      ≤ ((∫⁻ t, w t ∂ν) ^ (1 / q) * (∫⁻ t, w t * φ t ^ r ∂ν) ^ (1 / r)) ^ r :=
        ENNReal.rpow_le_rpow hH hr0.le
    _ = (∫⁻ t, w t ∂ν) ^ (r - 1) * ∫⁻ t, w t * φ t ^ r ∂ν := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hr0.ne']
        have hq' : 1 / q = 1 - 1 / r := by
          have h := hpq.one_div_add_one_div; rw [div_one] at h; linarith
        rw [hq', ENNReal.rpow_one]
        congr 2
        field_simp

/-- Young in `ℝ≥0∞` form, measurable data. -/
theorem eLpNorm_lconv_le_of_measurable {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : R3 → ℝ≥0∞}
    (hk : Measurable k) {f : R3 → ℂ} (hf : Measurable f) :
    eLpNorm (fun x => ∫⁻ t, k t * ‖f (x - t)‖ₑ) p volume ≤ (∫⁻ t, k t) * eLpNorm f p volume := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp1).ne'
  set r := p.toReal
  have hr1 : 1 ≤ r := by
    have := ENNReal.toReal_mono hp hp1; simpa using this
  have hr0 : 0 < r := by linarith
  set W := ∫⁻ t, k t
  set X := ∫⁻ x, ‖f x‖ₑ ^ r
  have hmeas : Measurable (fun z : R3 × R3 => ‖f (z.1 - z.2)‖ₑ) :=
    (hf.comp (measurable_fst.sub measurable_snd)).eNorm
  have hgm : AEStronglyMeasurable (fun x => ∫⁻ t, k t * ‖f (x - t)‖ₑ) volume :=
    (((hk.comp measurable_snd).mul hmeas).lintegral_prod_right').aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hgm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf.aestronglyMeasurable]
  have key : ∫⁻ x, ‖∫⁻ t, k t * ‖f (x - t)‖ₑ‖ₑ ^ r ≤ W ^ r * X := by
    calc ∫⁻ x, ‖∫⁻ t, k t * ‖f (x - t)‖ₑ‖ₑ ^ r
        = ∫⁻ x, ((∫⁻ t, k t * ‖f (x - t)‖ₑ) ^ r) := by simp
      _ ≤ ∫⁻ x, W ^ (r - 1) * (∫⁻ t, k t * ‖f (x - t)‖ₑ ^ r) :=
          lintegral_mono fun x => lintegral_mul_rpow_le volume hr1 hk.aemeasurable
            (hmeas.comp (measurable_const.prodMk measurable_id)).aemeasurable
      _ = W ^ (r - 1) * ∫⁻ t, k t * (∫⁻ x, ‖f (x - t)‖ₑ ^ r) := by
          have hG : Measurable (fun z : R3 × R3 => k z.2 * ‖f (z.1 - z.2)‖ₑ ^ r) :=
            (hk.comp measurable_snd).mul (hmeas.pow_const r)
          rw [lintegral_const_mul _ hG.lintegral_prod_right']
          congr 1
          rw [lintegral_lintegral_swap (f := fun x t => k t * ‖f (x - t)‖ₑ ^ r)
            hG.aemeasurable]
          congr 1; ext t
          exact lintegral_const_mul _ ((hf.comp (measurable_id.sub_const t)).eNorm.pow_const r)
      _ = W ^ (r - 1) * (W * X) := by
          congr 1
          rw [← lintegral_mul_const _ hk]
          congr 1; ext t
          congr 1
          exact lintegral_sub_right_eq_self (fun x => ‖f x‖ₑ ^ r) t
      _ = W ^ r * X := by
          rw [← mul_assoc]
          congr 1
          conv_lhs => rhs; rw [← ENNReal.rpow_one W]
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one]
          ring_nf
  calc (∫⁻ x, ‖∫⁻ t, k t * ‖f (x - t)‖ₑ‖ₑ ^ r) ^ (1 / r)
      ≤ (W ^ r * X) ^ (1 / r) := ENNReal.rpow_le_rpow key (by positivity)
    _ = W * X ^ (1 / r) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hr0.ne', ENNReal.rpow_one]

/-- **Young's inequality in `ℝ≥0∞` form** (rung 5b). -/
theorem eLpNorm_lconv_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : R3 → ℝ≥0∞}
    (hk : Measurable k) {f : R3 → ℂ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun x => ∫⁻ t, k t * ‖f (x - t)‖ₑ) p volume ≤ (∫⁻ t, k t) * eLpNorm f p volume := by
  have hfm := hf.stronglyMeasurable_mk.measurable
  have heq : (fun x => ∫⁻ t, k t * ‖f (x - t)‖ₑ) = fun x => ∫⁻ t, k t * ‖hf.mk f (x - t)‖ₑ := by
    funext x
    refine lintegral_congr_ae ?_
    have hq : ∀ᵐ t ∂(volume : Measure R3), f (x - t) = hf.mk f (x - t) :=
      (QuasiMeasurePreserving.ae_eq_comp
        ((volume : Measure R3).measurePreserving_sub_left x).quasiMeasurePreserving hf.ae_eq_mk)
    filter_upwards [hq] with t ht
    rw [ht]
  rw [heq, eLpNorm_congr_ae hf.ae_eq_mk]
  exact eLpNorm_lconv_le_of_measurable hp1 hp hk hfm


/-- Young with an a.e.-measurable kernel. -/
theorem eLpNorm_lconv_le' {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : R3 → ℝ≥0∞}
    (hk : AEMeasurable k volume) {f : R3 → ℂ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun x => ∫⁻ t, k t * ‖f (x - t)‖ₑ) p volume ≤ (∫⁻ t, k t) * eLpNorm f p volume := by
  have heq : (fun x => ∫⁻ t, k t * ‖f (x - t)‖ₑ) = fun x => ∫⁻ t, hk.mk k t * ‖f (x - t)‖ₑ := by
    funext x
    refine lintegral_congr_ae ?_
    filter_upwards [hk.ae_eq_mk] with t ht
    rw [ht]
  rw [heq, lintegral_congr_ae hk.ae_eq_mk]
  exact eLpNorm_lconv_le hp1 hp hk.measurable_mk hf

section Rung5c

local notation "Lc" => ContinuousLinearMap.lsmul ℝ ℂ

/-- Multiplication by `1_{closedBall 0 R}` on `L^{6/5}`. -/
noncomputable def ballProj (R : ℝ) : L65 →L[ℂ] L65 :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL (volume : Measure R3) ⊤ (6 / 5) (6 / 5)
    (indicatorConstLp ⊤ (measurableSet_closedBall (x := (0 : R3)) (ε := R))
      (measure_closedBall_lt_top (μ := (volume : Measure R3))).ne (1 : ℂ))

theorem ballProj_ae (R : ℝ) (v : L65) :
    (ballProj R v : R3 → ℂ) =ᵐ[volume] (Metric.closedBall (0 : R3) R).indicator v := by
  have h1 := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := (6 / 5 : ℝ≥0∞))
    (indicatorConstLp ⊤ (measurableSet_closedBall (x := (0 : R3)) (ε := R))
      (measure_closedBall_lt_top (μ := (volume : Measure R3))).ne (1 : ℂ)) v
  have h2 := indicatorConstLp_coeFn (p := ⊤) (hs := measurableSet_closedBall (x := (0 : R3))
    (ε := R)) (hμs := (measure_closedBall_lt_top (μ := (volume : Measure R3))).ne) (c := (1 : ℂ))
  filter_upwards [h1, h2] with x hx1 hx2
  rw [ballProj, ContinuousLinearMap.holderL_apply_apply, hx1, hx2]
  by_cases hx : x ∈ Metric.closedBall (0 : R3) R
  · simp [indicator_of_mem hx]
  · simp [indicator_of_notMem hx]

theorem eLpNorm_ballProj_le (R : ℝ) (v : L65) :
    eLpNorm (ballProj R v) (6 / 5) volume ≤ eLpNorm v (6 / 5) volume := by
  rw [eLpNorm_congr_ae (ballProj_ae R v)]
  exact eLpNorm_indicator_le _ measurableSet_closedBall.nullMeasurableSet

theorem ballProj_eq_self {R : ℝ} {w : L65}
    (hw : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → w x = 0) : ballProj R w = w := by
  refine Lp.ext ?_
  filter_upwards [ballProj_ae R w, hw] with x hx hwx
  rw [hx]
  by_cases hb : x ∈ Metric.closedBall (0 : R3) R
  · rw [indicator_of_mem hb]
  · rw [indicator_of_notMem hb, hwx hb]

/-- The ball-restricted CGO operator on sources, `S_τ v = q · R_ζ(1_B v)`. -/
noncomputable def cgoBallOp {τ : ℝ} (hτ : 0 ≤ τ) (q : L32) (R : ℝ) : L65 →L[ℂ] L65 :=
  (mulPot q).comp ((faddeevResolventOp hτ).comp (ballProj R))

/-- Pointwise: on the ball, `|(G ⋆ 1_B v)(x)| ≤ ∫ 1_{B_{2R}}(t) |G(t)| |v(x - t)| dt`. -/
theorem enorm_conv_le_ball (τ : ℝ) {R : ℝ} {w v : R3 → ℂ}
    (hw : w =ᵐ[volume] (Metric.closedBall (0 : R3) R).indicator v) {x : R3}
    (hx : x ∈ Metric.closedBall (0 : R3) R) :
    ‖(faddeevKernel3D τ ⋆[Lc, volume] w) x‖ₑ ≤
      ∫⁻ t, (Metric.closedBall (0 : R3) (2 * R)).indicator (fun t => ‖faddeevKernel3D τ t‖ₑ) t *
        ‖v (x - t)‖ₑ := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have htr : ∀ᵐ t ∂(volume : Measure R3),
      w (x - t) = (Metric.closedBall (0 : R3) R).indicator v (x - t) := by
    have hq : QuasiMeasurePreserving (fun t : R3 => x - t) volume volume :=
      ((volume : Measure R3).measurePreserving_sub_left x).quasiMeasurePreserving
    have h := hq.ae_eq_comp hw
    filter_upwards [h] with t ht
    exact ht
  have hc : (∫⁻ t, ‖(Lc (faddeevKernel3D τ t)) (w (x - t))‖ₑ) =
      ∫⁻ t, ‖faddeevKernel3D τ t‖ₑ * ‖(Metric.closedBall (0 : R3) R).indicator v (x - t)‖ₑ := by
    refine lintegral_congr_ae ?_
    filter_upwards [htr] with t ht
    rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul, eNorm_mul, ht]
  rw [hc]
  refine lintegral_mono fun t => ?_
  by_cases ht : x - t ∈ Metric.closedBall (0 : R3) R
  · rw [indicator_of_mem ht]
    have htB : t ∈ Metric.closedBall (0 : R3) (2 * R) := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx ht ⊢
      calc ‖t‖ = ‖x - (x - t)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖x‖ + ‖x - t‖ := norm_sub_le _ _
        _ ≤ 2 * R := by linarith
    rw [indicator_of_mem htB]
  · rw [indicator_of_notMem ht]; simp

/-- **The `L^{6/5}` estimate for `S_τ`.** If `q = Q₁ + Q₂` with `|Q₂| ≤ M` and `Q₂ = 0` off the
ball, then `‖S_τ v‖ ≤ (32 S² ‖Q₁‖_{3/2} + M ‖G_τ‖_{L¹(B_{2R})}) ‖v‖`. -/
theorem eLpNorm_cgoBallOp_le {τ : ℝ} (hτ : 0 ≤ τ) (q : L32) {R : ℝ}
    {Q₁ Q₂ : R3 → ℂ} (hQ₁ : AEStronglyMeasurable Q₁ volume) (hQ₂ : AEStronglyMeasurable Q₂ volume)
    (hsplit : ∀ᵐ x ∂volume, q x = Q₁ x + Q₂ x) {M : ℝ≥0} (hM : ∀ᵐ x ∂volume, ‖Q₂ x‖ₑ ≤ M)
    (hQ₂B : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → Q₂ x = 0) (v : L65) :
    eLpNorm (cgoBallOp hτ q R v) (6 / 5) volume ≤
      (eLpNorm Q₁ (3 / 2) volume * ((32 * gnsConst ^ 2 : ℝ≥0) : ℝ≥0∞) +
        M * ∫⁻ t in Metric.closedBall (0 : R3) (2 * R), ‖faddeevKernel3D τ t‖ₑ) *
        eLpNorm v (6 / 5) volume := by
  set B := Metric.closedBall (0 : R3) R
  set w := ballProj R v
  set u := faddeevResolventOp hτ w
  have hS : (cgoBallOp hτ q R v : R3 → ℂ) =ᵐ[volume] fun x => Q₁ x * u x + Q₂ x * u x := by
    filter_upwards [mulPot_apply_ae q u, hsplit] with x hx hq
    change (mulPot q u : R3 → ℂ) x = _
    rw [hx, hq]; ring
  have hu : AEStronglyMeasurable (u : R3 → ℂ) volume := Lp.aestronglyMeasurable u
  rw [eLpNorm_congr_ae hS]
  refine (eLpNorm_add_le (f := fun x => Q₁ x * u x) (g := fun x => Q₂ x * u x)
    fact_one_le_sixFifths.out).trans ?_
  -- the small part
  have h1 : eLpNorm (fun x => Q₁ x * u x) (6 / 5) volume ≤
      eLpNorm Q₁ (3 / 2) volume *
        (((32 * gnsConst ^ 2 : ℝ≥0) : ℝ≥0∞) * eLpNorm v (6 / 5) volume) := by
    have hH : eLpNorm (Q₁ • (u : R3 → ℂ)) (6 / 5) volume ≤
        eLpNorm Q₁ (3 / 2) volume * eLpNorm u 6 volume :=
      eLpNorm_smul_le_mul_eLpNorm (p := 3 / 2) (q := 6) (r := 6 / 5) hQ₁ hu
    refine hH.trans ?_
    gcongr
    rw [eLpNorm_congr_ae (faddeevResolventOp_ae hτ w)]
    exact (eLpNorm_faddeevConv_le hτ (Lp.memLp w)).trans (by gcongr; exact eLpNorm_ballProj_le R v)
  -- the bounded part
  set k : R3 → ℝ≥0∞ :=
    (Metric.closedBall (0 : R3) (2 * R)).indicator fun t => ‖faddeevKernel3D τ t‖ₑ
  have hk : AEMeasurable k volume :=
    ((aestronglyMeasurable_faddeevKernel3D τ).eNorm).indicator measurableSet_closedBall
  have hpt : ∀ᵐ x ∂volume, ‖Q₂ x * u x‖ₑ ≤ M * ‖∫⁻ t, k t * ‖(v : R3 → ℂ) (x - t)‖ₑ‖ₑ := by
    filter_upwards [faddeevResolventOp_ae hτ w, hM, hQ₂B] with x hux hMx hBx
    by_cases hx : x ∈ B
    · rw [eNorm_mul, eNorm_eq_self]
      gcongr
      rw [hux]
      exact enorm_conv_le_ball τ (ballProj_ae R v) hx
    · rw [hBx hx]; simp
  have h2 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (c := M)
    (hQ₂.mul hu) hpt (6 / 5)
  have hY := eLpNorm_lconv_le' fact_one_le_sixFifths.out
    (ENNReal.div_ne_top (by simp) (by simp)) hk (Lp.aestronglyMeasurable v)
  rw [lintegral_indicator measurableSet_closedBall] at hY
  calc _ ≤ eLpNorm Q₁ (3 / 2) volume * (((32 * gnsConst ^ 2 : ℝ≥0) : ℝ≥0∞) *
        eLpNorm v (6 / 5) volume) + M * ((∫⁻ t in Metric.closedBall (0 : R3) (2 * R),
          ‖faddeevKernel3D τ t‖ₑ) * eLpNorm v (6 / 5) volume) := by
        gcongr
        exact h2.trans (by gcongr)
    _ = _ := by ring

/-- **Rung 5c, the key step.** For `q ∈ L^{3/2}` vanishing off `closedBall 0 R`, the
ball-restricted operator `S_τ v = q · R_ζ(1_B v)` has norm `≤ 1/2` for all large `τ`. -/
theorem exists_tau_norm_cgoBallOp_le (q : L32) {R : ℝ}
    (hqB : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → q x = 0) :
    ∃ τ₀ : ℝ, 0 ≤ τ₀ ∧ ∀ (τ : ℝ) (hτ : 0 ≤ τ), τ₀ ≤ τ → ‖cgoBallOp hτ q R‖ ≤ 1 / 2 := by
  set C : ℝ≥0 := 32 * gnsConst ^ 2
  set ε : ℝ := 1 / (4 * ((C : ℝ) + 1)) with hε_def
  have hε : 0 < ε := by positivity
  obtain ⟨M, hM0, hMε⟩ := (Lp.memLp q).eLpNorm_indicator_norm_ge_pos_le
    (ε := ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  set S : Set R3 := {x | M ≤ ‖q x‖₊}
  have hS : NullMeasurableSet S volume :=
    nullMeasurableSet_le aemeasurable_const
      (Lp.aestronglyMeasurable q).nnNorm.aemeasurable.coe_nnreal_real
  set Q₁ := S.indicator (q : R3 → ℂ)
  set Q₂ := Sᶜ.indicator (q : R3 → ℂ)
  have hQ₁ : AEStronglyMeasurable Q₁ volume := (Lp.aestronglyMeasurable q).indicator₀ hS
  have hQ₂ : AEStronglyMeasurable Q₂ volume := (Lp.aestronglyMeasurable q).indicator₀ hS.compl
  have hsplit : ∀ᵐ x ∂volume, q x = Q₁ x + Q₂ x :=
    Eventually.of_forall fun x => (indicator_self_add_compl_apply S _ x).symm
  have hM : ∀ᵐ x ∂volume, ‖Q₂ x‖ₑ ≤ (M.toNNReal : ℝ≥0∞) := Eventually.of_forall fun x => by
    by_cases hx : x ∈ S
    · simp [Q₂, indicator_of_notMem (notMem_compl_iff.2 hx)]
    · simp only [Q₂]
      rw [indicator_of_mem (mem_compl hx), ← ofReal_norm, ENNReal.ofReal_coe_nnreal.symm]
      simp only [S, mem_ofPred_eq, not_le] at hx
      exact ENNReal.ofReal_le_ofReal ((by exact_mod_cast hx.le : ‖q x‖ ≤ M).trans
        (Real.le_coe_toNNReal M))
  have hQ₂B : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → Q₂ x = 0 := by
    filter_upwards [hqB] with x hx hxB
    simp only [Q₂, indicator_apply]; split_ifs <;> simp [hx hxB]
  -- the kernel part is eventually small
  have hJ := tendsto_lintegral_faddeevKernel3D_closedBall (2 * R)
  have hJ' := ENNReal.Tendsto.const_mul hJ (Or.inr (ENNReal.coe_ne_top (r := M.toNNReal)))
  rw [mul_zero] at hJ'
  have hev := (tendsto_order.1 hJ').2 (1 / 4) (by norm_num)
  obtain ⟨a, ha⟩ := eventually_atTop.1 hev
  refine ⟨max a 0, le_max_right _ _, fun τ hτ hτa => ?_⟩
  have hsmallJ := ha τ ((le_max_left _ _).trans hτa)
  have hQ₁C : eLpNorm Q₁ (3 / 2) volume * (C : ℝ≥0∞) ≤ 1 / 4 := by
    calc eLpNorm Q₁ (3 / 2) volume * (C : ℝ≥0∞) ≤ ENNReal.ofReal ε * ENNReal.ofReal (C : ℝ) := by
          rw [ENNReal.ofReal_coe_nnreal]; gcongr
      _ = ENNReal.ofReal (ε * C) := (ENNReal.ofReal_mul hε.le).symm
      _ ≤ ENNReal.ofReal (1 / 4) := by
          apply ENNReal.ofReal_le_ofReal
          rw [hε_def, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
          linarith [C.coe_nonneg]
      _ = 1 / 4 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  have hE := eLpNorm_cgoBallOp_le hτ q hQ₁ hQ₂ hsplit hM hQ₂B v
  have hc : eLpNorm Q₁ (3 / 2) volume * (C : ℝ≥0∞) +
      (M.toNNReal : ℝ≥0∞) * ∫⁻ t in Metric.closedBall (0 : R3) (2 * R), ‖faddeevKernel3D τ t‖ₑ ≤
      1 / 2 := by
    calc _ ≤ 1 / 4 + 1 / 4 := add_le_add hQ₁C hsmallJ.le
      _ = 1 / 2 := by
          rw [ENNReal.div_add_div_same, ENNReal.div_eq_div_iff (by norm_num) (by norm_num)
            (by norm_num) (by norm_num)]
          norm_num
  have hE2 : eLpNorm (cgoBallOp hτ q R v) (6 / 5) volume ≤ 1 / 2 * eLpNorm v (6 / 5) volume :=
    hE.trans (by gcongr)
  rw [Lp.norm_def, Lp.norm_def]
  calc (eLpNorm (cgoBallOp hτ q R v) (6 / 5) volume).toReal
      ≤ (1 / 2 * eLpNorm v (6 / 5) volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (Lp.memLp v).eLpNorm_ne_top) hE2
    _ = 1 / 2 * (eLpNorm v (6 / 5) volume).toReal := by
        rw [ENNReal.toReal_mul]; congr 1; simp

theorem cgoBallOp_apply {τ : ℝ} (hτ : 0 ≤ τ) (q : L32) (R : ℝ) (v : L65) :
    cgoBallOp hτ q R v = mulPot q (faddeevResolventOp hτ (ballProj R v)) := rfl

/-- A potential supported in the ball makes `q u` supported in the ball. -/
theorem ballProj_mulPot {q : L32} {R : ℝ}
    (hqB : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → q x = 0) (u : L6) :
    ballProj R (mulPot q u) = mulPot q u := by
  refine ballProj_eq_self ?_
  filter_upwards [mulPot_apply_ae q u, hqB] with x hx hqx hxB
  rw [hx, hqx hxB, zero_mul]

/-- The fixed-point equation for `q u` that every solution of `u = f + R_ζ(q u)` satisfies. -/
theorem mulPot_eq_of_cgo {τ : ℝ} (hτ : 0 ≤ τ) {q : L32} {R : ℝ}
    (hqB : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → q x = 0) {f u : L6}
    (hu : u = f + faddeevResolventOp hτ (mulPot q u)) :
    mulPot q u = mulPot q f + cgoBallOp hτ q R (mulPot q u) := by
  conv_lhs => rw [hu]
  rw [map_add, cgoBallOp_apply, ballProj_mulPot hqB]

/-- **Rung 5c, CGO solutions.** Let `q ∈ L^{3/2}(ℝ³)` vanish off `closedBall 0 R`. For all
large `τ`, every `f ∈ L⁶` has exactly one `u ∈ L⁶` with `u = f + R_ζ(q u)`, where
`R_ζ = faddeevResolventOp hτ` is the Faddeev resolvent (convolution with `G_ζ`, inverting
`Δ + 2ζ·∇` on `C_c²` data, `ζ = τ(e₀ - i e₁)`),
and every such solution obeys `‖u‖ ≤ (1 + 64 S²‖q‖)‖f‖` with `S` the Sobolev constant `gnsConst`. -/
theorem exists_tau_cgo (q : L32) {R : ℝ}
    (hqB : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → q x = 0) :
    ∃ τ₀ : ℝ, 0 ≤ τ₀ ∧ ∀ (τ : ℝ) (hτ : 0 ≤ τ), τ₀ ≤ τ → ∀ f : L6,
      (∃! u : L6, u = f + faddeevResolventOp hτ (mulPot q u)) ∧
      ∀ u : L6, u = f + faddeevResolventOp hτ (mulPot q u) →
        ‖u‖ ≤ (1 + 64 * (gnsConst : ℝ) ^ 2 * ‖q‖) * ‖f‖ := by
  obtain ⟨τ₀, hτ₀, hS⟩ := exists_tau_norm_cgoBallOp_le q hqB
  refine ⟨τ₀, hτ₀, fun τ hτ hτ₀τ f => ?_⟩
  set S := cgoBallOp hτ q R
  have hSn : ‖S‖ ≤ 1 / 2 := hS τ hτ hτ₀τ
  have hRn := norm_faddeevResolventOp_le hτ
  set g := mulPot q f
  -- every solution: bound
  have hbound : ∀ u : L6, u = f + faddeevResolventOp hτ (mulPot q u) →
      ‖u‖ ≤ (1 + 64 * (gnsConst : ℝ) ^ 2 * ‖q‖) * ‖f‖ := by
    intro u hu
    have hv := norm_le_of_eq_add S hSn (by norm_num) (mulPot_eq_of_cgo hτ hqB hu)
    have hg : ‖g‖ ≤ ‖q‖ * ‖f‖ :=
      ((mulPot q).le_opNorm f).trans (by gcongr; exact norm_mulPot_le q)
    have hRv : ‖faddeevResolventOp hτ (mulPot q u)‖ ≤
        32 * (gnsConst : ℝ) ^ 2 * (2 * (‖q‖ * ‖f‖)) := by
      refine ((faddeevResolventOp hτ).le_opNorm _).trans ?_
      gcongr
      calc ‖mulPot q u‖ ≤ ‖g‖ / (1 - 1 / 2) := hv
        _ = 2 * ‖g‖ := by ring
        _ ≤ 2 * (‖q‖ * ‖f‖) := by gcongr
    calc ‖u‖ = ‖f + faddeevResolventOp hτ (mulPot q u)‖ := by rw [← hu]
      _ ≤ ‖f‖ + ‖faddeevResolventOp hτ (mulPot q u)‖ := norm_add_le _ _
      _ ≤ ‖f‖ + 32 * (gnsConst : ℝ) ^ 2 * (2 * (‖q‖ * ‖f‖)) := by gcongr
      _ = (1 + 64 * (gnsConst : ℝ) ^ 2 * ‖q‖) * ‖f‖ := by ring
  refine ⟨?_, hbound⟩
  -- existence via the Neumann inverse of `1 - S`
  have hlt : ‖S‖ < 1 := hSn.trans_lt (by norm_num)
  obtain ⟨v, hv⟩ : ∃ v : L65, v - S v = g := by
    refine ⟨(↑(Units.oneSub S hlt)⁻¹ : L65 →L[ℂ] L65) g, ?_⟩
    have h := congrArg (fun A : L65 →L[ℂ] L65 => A g) (Units.mul_inv (Units.oneSub S hlt))
    simpa [Units.val_oneSub] using h
  obtain ⟨u, hu⟩ : ∃ u : L6, u = f + faddeevResolventOp hτ (mulPot q u) := by
    refine ⟨f + faddeevResolventOp hτ (ballProj R v), ?_⟩
    have hqu : mulPot q (f + faddeevResolventOp hτ (ballProj R v)) = v := by
      have : mulPot q (f + faddeevResolventOp hτ (ballProj R v)) = g + S v := by
        rw [map_add]; rfl
      rw [this, ← hv, sub_add_cancel]
    conv_rhs => rw [← ballProj_mulPot hqB, hqu]
  refine ⟨u, hu, fun u' hu' => ?_⟩
  -- uniqueness: `w = q (u' - u)` solves `w = S w`
  have h1 := mulPot_eq_of_cgo hτ hqB hu'
  have h2 := mulPot_eq_of_cgo hτ hqB hu
  have hw : mulPot q (u' - u) = 0 + S (mulPot q (u' - u)) := by
    rw [zero_add, map_sub, map_sub]
    conv_lhs => rw [h1, h2]
    abel
  have h0 := norm_le_of_eq_add S hSn (by norm_num) hw
  rw [norm_zero, zero_div] at h0
  have hw0 : mulPot q (u' - u) = 0 := norm_le_zero_iff.1 h0
  have : u' - u = 0 := by
    calc u' - u = (f + faddeevResolventOp hτ (mulPot q u')) -
          (f + faddeevResolventOp hτ (mulPot q u)) := by rw [← hu', ← hu]
      _ = faddeevResolventOp hτ (mulPot q (u' - u)) := by
          rw [map_sub, map_sub]; abel
      _ = 0 := by rw [hw0, map_zero]
  exact sub_eq_zero.1 this

/-- On the ball, the resolvent of a source supported in the ball is small in `L^{6/5}`:
`‖1_B R_ζ w‖_{6/5} ≤ ‖G_τ‖_{L¹(B_{2R})} ‖w‖_{6/5}`. -/
theorem eLpNorm_indicator_resolvent_le {τ : ℝ} (hτ : 0 ≤ τ) {R : ℝ} {w : L65}
    (hw : ballProj R w = w) :
    eLpNorm ((Metric.closedBall (0 : R3) R).indicator (faddeevResolventOp hτ w)) (6 / 5) volume ≤
      (∫⁻ t in Metric.closedBall (0 : R3) (2 * R), ‖faddeevKernel3D τ t‖ₑ) *
        eLpNorm w (6 / 5) volume := by
  set k : R3 → ℝ≥0∞ :=
    (Metric.closedBall (0 : R3) (2 * R)).indicator fun t => ‖faddeevKernel3D τ t‖ₑ
  have hk : AEMeasurable k volume :=
    ((aestronglyMeasurable_faddeevKernel3D τ).eNorm).indicator measurableSet_closedBall
  have hwB : (w : R3 → ℂ) =ᵐ[volume] (Metric.closedBall (0 : R3) R).indicator w := by
    have h := ballProj_ae R w
    rw [hw] at h
    exact h
  have hpt : ∀ᵐ x ∂volume,
      ‖(Metric.closedBall (0 : R3) R).indicator (faddeevResolventOp hτ w) x‖ₑ ≤
        ‖∫⁻ t, k t * ‖(w : R3 → ℂ) (x - t)‖ₑ‖ₑ := by
    filter_upwards [faddeevResolventOp_ae hτ w] with x hux
    by_cases hx : x ∈ Metric.closedBall (0 : R3) R
    · rw [indicator_of_mem hx, eNorm_eq_self, hux]
      exact enorm_conv_le_ball τ hwB hx
    · rw [indicator_of_notMem hx]; simp
  have hY := eLpNorm_lconv_le' fact_one_le_sixFifths.out
    (ENNReal.div_ne_top (by simp) (by simp)) hk (Lp.aestronglyMeasurable w)
  rw [lintegral_indicator measurableSet_closedBall] at hY
  exact (eLpNorm_mono_eNorm_ae ((Lp.aestronglyMeasurable _).indicator measurableSet_closedBall)
    hpt).trans hY

/-- The potential restricted to the ball, as an element of `L^{6/5}`: `q · 1_B`. -/
noncomputable def potBall (q : L32) (R : ℝ) : L65 :=
  mulPot q (indicatorConstLp 6 (measurableSet_closedBall (x := (0 : R3)) (ε := R))
    (measure_closedBall_lt_top (μ := (volume : Measure R3))).ne (1 : ℂ))

theorem potBall_ae {q : L32} {R : ℝ}
    (hqB : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → q x = 0) :
    (potBall q R : R3 → ℂ) =ᵐ[volume] q := by
  have h2 := indicatorConstLp_coeFn (p := 6) (hs := measurableSet_closedBall (x := (0 : R3))
    (ε := R)) (hμs := (measure_closedBall_lt_top (μ := (volume : Measure R3))).ne) (c := (1 : ℂ))
  filter_upwards [mulPot_apply_ae q _, h2, hqB] with x hx hx2 hqx
  rw [potBall, hx, hx2]
  by_cases hb : x ∈ Metric.closedBall (0 : R3) R
  · simp [indicator_of_mem hb]
  · simp [indicator_of_notMem hb, hqx hb]

/-- **Rung 5, the CGO correction.** Let `q ∈ L^{3/2}(ℝ³)` vanish off `B = closedBall 0 R`, and
`q_B = potBall q R` (`= q` a.e., as an element of `L^{6/5}`). For all large `τ` there is exactly
one `ψ ∈ L⁶` with `ψ = R_ζ(q_B + q ψ)`, i.e. `ψ = R_ζ(q(1 + ψ))` (the correction in the CGO ansatz
`e^{x·ζ}(1 + ψ)`; that this ansatz solves `(-Δ + q)u = 0` weakly is not proved here), and it
obeys `‖ψ‖₆ ≤ 64 S² ‖q_B‖_{6/5}` and
`‖1_B ψ‖_{6/5} ≤ 2 ‖G_τ‖_{L¹(B_{2R})} ‖q_B‖_{6/5}`. -/
theorem exists_tau_cgo_psi (q : L32) {R : ℝ}
    (hqB : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → q x = 0) :
    ∃ τ₀ : ℝ, 0 ≤ τ₀ ∧ ∀ (τ : ℝ) (hτ : 0 ≤ τ), τ₀ ≤ τ →
      (∃! ψ : L6, ψ = faddeevResolventOp hτ (potBall q R + mulPot q ψ)) ∧
      ∀ ψ : L6, ψ = faddeevResolventOp hτ (potBall q R + mulPot q ψ) →
        ‖ψ‖ ≤ 64 * (gnsConst : ℝ) ^ 2 * ‖potBall q R‖ ∧
        eLpNorm ((Metric.closedBall (0 : R3) R).indicator ψ) (6 / 5) volume ≤
          2 * (∫⁻ t in Metric.closedBall (0 : R3) (2 * R), ‖faddeevKernel3D τ t‖ₑ) *
            eLpNorm (potBall q R) (6 / 5) volume := by
  obtain ⟨τ₀, hτ₀, hS⟩ := exists_tau_norm_cgoBallOp_le q hqB
  obtain ⟨τ₁, hτ₁, hU⟩ := exists_tau_cgo q hqB
  refine ⟨max τ₀ τ₁, le_max_of_le_left hτ₀, fun τ hτ hτm => ⟨?_, fun ψ hψ => ?_⟩⟩
  · obtain ⟨⟨u, hu, huniq⟩, -⟩ :=
      hU τ hτ ((le_max_right _ _).trans hτm) (faddeevResolventOp hτ (potBall q R))
    refine ⟨u, ?_, fun u' hu' => huniq u' ?_⟩
    · beta_reduce; rw [map_add]; exact hu
    · beta_reduce at hu' ⊢; rw [← map_add]; exact hu'
  set e : L6 := indicatorConstLp 6 (measurableSet_closedBall (x := (0 : R3)) (ε := R))
    (measure_closedBall_lt_top (μ := (volume : Measure R3))).ne (1 : ℂ)
  set v : L65 := potBall q R + mulPot q ψ
  have hvB : ballProj R v = v := by
    have : v = mulPot q (e + ψ) := by rw [map_add]; rfl
    rw [this, ballProj_mulPot hqB]
  have hSn := hS τ hτ ((le_max_left _ _).trans hτm)
  have hv : v = potBall q R + cgoBallOp hτ q R v := by
    conv_lhs => rw [show v = potBall q R + mulPot q ψ from rfl, hψ]
    rw [cgoBallOp_apply, hvB]
  have hvn := norm_le_of_eq_add _ hSn (by norm_num) hv
  have hvn2 : ‖v‖ ≤ 2 * ‖potBall q R‖ := by
    calc ‖v‖ ≤ ‖potBall q R‖ / (1 - 1 / 2) := hvn
      _ = 2 * ‖potBall q R‖ := by ring
  constructor
  · rw [hψ]
    calc ‖faddeevResolventOp hτ v‖ ≤ ‖faddeevResolventOp hτ‖ * ‖v‖ :=
          (faddeevResolventOp hτ).le_opNorm v
      _ ≤ 32 * (gnsConst : ℝ) ^ 2 * (2 * ‖potBall q R‖) := by
          gcongr; exact norm_faddeevResolventOp_le hτ
      _ = 64 * (gnsConst : ℝ) ^ 2 * ‖potBall q R‖ := by ring
  · have hE : eLpNorm v (6 / 5) volume ≤ 2 * eLpNorm (potBall q R) (6 / 5) volume := by
      refine (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top v)
        (ENNReal.mul_ne_top (by simp) (Lp.eLpNorm_ne_top (potBall q R)))).1 ?_
      rw [ENNReal.toReal_mul, ← Lp.norm_def, ← Lp.norm_def]
      simpa using hvn2
    rw [hψ]
    refine (eLpNorm_indicator_resolvent_le hτ hvB).trans ?_
    calc _ ≤ (∫⁻ t in Metric.closedBall (0 : R3) (2 * R), ‖faddeevKernel3D τ t‖ₑ) *
          (2 * eLpNorm (potBall q R) (6 / 5) volume) := by gcongr
      _ = _ := by ring

/-- The CGO correction is small on the ball as `τ → ∞`: `‖1_B ψ_τ‖_{6/5} → 0`, for any choice
of solutions `ψ_τ` of `ψ = R_ζ(q_B + q ψ)` at large `τ`. -/
theorem tendsto_eLpNorm_indicator_cgo_psi (q : L32) {R : ℝ}
    (hqB : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → q x = 0) (ψ : ℝ → L6)
    (τ₁ : ℝ) (hψ : ∀ (τ : ℝ) (hτ : 0 ≤ τ), τ₁ ≤ τ →
      ψ τ = faddeevResolventOp hτ (potBall q R + mulPot q (ψ τ))) :
    Tendsto (fun τ => eLpNorm ((Metric.closedBall (0 : R3) R).indicator (ψ τ)) (6 / 5) volume)
      atTop (𝓝 0) := by
  obtain ⟨τ₀, hτ₀, hC⟩ := exists_tau_cgo_psi q hqB
  have hJ := tendsto_lintegral_faddeevKernel3D_closedBall (2 * R)
  have hJ' : Tendsto (fun τ => 2 * (∫⁻ t in Metric.closedBall (0 : R3) (2 * R),
      ‖faddeevKernel3D τ t‖ₑ) * eLpNorm (potBall q R) (6 / 5) volume) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul hJ (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
    have h2 := ENNReal.Tendsto.mul_const h1 (Or.inr (Lp.eLpNorm_ne_top (potBall q R)))
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hJ'
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_ge_atTop (max (max τ₀ τ₁) 0)] with τ hτ
  have h0 : 0 ≤ τ := (le_max_right _ _).trans hτ
  exact ((hC τ h0 ((le_max_left _ _).trans ((le_max_left _ _).trans hτ))).2 (ψ τ)
    (hψ τ h0 ((le_max_right _ _).trans ((le_max_left _ _).trans hτ)))).2

end Rung5c

end MathlibExt.Analysis.Scattering.FaddeevCGOBall3D

end
