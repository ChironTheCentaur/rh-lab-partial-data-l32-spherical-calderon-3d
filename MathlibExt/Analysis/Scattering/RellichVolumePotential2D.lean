/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DampedGreen2D

/-!
# Rellich's Lemma for 2D Helmholtz Volume Potentials

Rung R5d-2 of the 2D forward theory (diffraction-tomography link 5). A radiating Helmholtz field
in `ℝ²` produced by a compactly supported source, i.e. the volume potential
`u(x) = ∫ Φ_k(x - y) s(y) dy` with `Φ_k(z) = (i/4) H₀⁽¹⁾(k|z|)` (`volumePotential2D`), whose
far-field pattern `farField2D k s θ = e^{iπ/4}/√(8πk) ∫ e^{-ik⟨θ,y⟩} s(y) dy` vanishes on the unit
circle, vanishes identically outside every ball containing the support of `s`.

## Main results

* `rellich_volumePotential2D`: for `k > 0`, `s ∈ L¹ ∩ L²(ℝ²)` vanishing outside `closedBall 0 R`,
  `farField2D k s θ = 0` for all `θ ∈ S¹` gives `volumePotential2D k s x = 0` for every `‖x‖ > R`.
* `volumePotential2D_eq_zero_of_fourier_circle`: the Fourier-side form: if `𝓕 s` vanishes on the
  circle of radius `κ = k / 2π`, the potential vanishes outside the ball.

## Route (no Bessel expansions; the 2D port of `RellichVolumePotential3DND`, atlas-lean #744)

1. `integral_exp_eq_zero_of_sq_eq`: `ζ ↦ ∫ exp(-2πi⟨y, ζ⟩) s(y) dy` is entire along the complex
   circle `ζ · ζ = κ²` (identity theorem along entire slices `w ↦ (cos w) p + (κ sin w) e`).
2. `fiber_integral_eq_zero`: on each line `t ↦ (ρ/κ) p + t e` the integrand
   `exp(2πirt) 𝓕 s / (4π²(ρ² + t²) - 4π²κ²)` has removable singularities at the complex zeros of
   the denominator, so a contour shift to `Im t → +∞` shows the line integral is zero for `r > R`.
3. `integral_fourierInv_div_eq_zero`: rotate `x` onto the second vector of an orthonormal basis;
   in `ℝ²` the fiber orthogonal to `e` is one-dimensional (`Fin 1 → ℝ`), and Fubini gives
   `∫ exp(2πi⟨ξ, x⟩) 𝓕 s(ξ) / (4π²‖ξ‖² - 4π²κ²) dξ = 0` for `‖x‖ > R`.
4. Limiting absorption with `α = γ - ik`: the damped potential equals the Fourier integral with
   denominator `4π²‖ξ‖² + α²` (`damped_potential2D_eq_fourier`, from `fourier_dampedGreen2D`
   and Fourier inversion); as `γ → 0⁺` the physical side tends to the potential
   (`tendsto_damped_volumePotential2D`) and the Fourier side, dominated by `domBound`
   (Lipschitz bound near the circle; `L² · L²` far away, using `∫_{ℝ²} (1 + |ξ|²)^{-2} < ∞`),
   tends to the integral of step 3 (`tendsto_fourier_side`).

## Scope

As in 3D: volume potentials of `L¹ ∩ L²` sources with bounded support. Radiating solutions given
only through the Sommerfeld condition need a Green representation formula, not formalised here.
-/

set_option autoImplicit false

@[expose] public section

open scoped RealInnerProductSpace FourierTransform
open MeasureTheory Complex Filter Topology
open MathlibExt.Analysis.Scattering.HankelGreen2D
open MathlibExt.Analysis.Scattering.DampedGreen2D

namespace MathlibExt.Analysis.Scattering.RellichVolumePotential2D

/-! ### Step 1-2: complex circle and contour shift (dimension-free proofs, stated on `ℝ²`) -/

theorem norm_exp_le_exp_norm' (w : ℂ) : ‖Complex.exp w‖ ≤ Real.exp ‖w‖ := by
  rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (abs_re_le_norm w))

theorem differentiable_integral_exp_mul {s : R2 → ℂ} (hs : Integrable s) {R : ℝ}
    (hsupp : ∀ y : R2, R < ‖y‖ → s y = 0) (p q : R2) {g₁ g₂ : ℂ → ℂ}
    (hg₁ : Differentiable ℂ g₁) (hg₂ : Differentiable ℂ g₂) :
    Differentiable ℂ (fun z =>
      ∫ y, Complex.exp (g₁ z * (⟪y, p⟫ : ℂ) + g₂ z * (⟪y, q⟫ : ℂ)) * s y) := by
  intro z₀
  set R' : ℝ := max R 0
  have hsupp' : ∀ y : R2, R' < ‖y‖ → s y = 0 := fun y hy =>
    hsupp y (lt_of_le_of_lt (le_max_left _ _) hy)
  have hK : IsCompact (Metric.closedBall z₀ 1) := isCompact_closedBall _ _
  have hc1 := hg₁.continuous.norm.add hg₂.continuous.norm
  have hd₁ : Continuous (deriv g₁) := (hg₁.contDiff (n := ⊤)).continuous_deriv (by simp)
  have hd₂ : Continuous (deriv g₂) := (hg₂.contDiff (n := ⊤)).continuous_deriv (by simp)
  have hc2 := hd₁.norm.add hd₂.norm
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨B₂, hB₂⟩ := hK.exists_bound_of_continuousOn hc2.continuousOn
  set P : ℝ := ‖p‖ + ‖q‖
  set F : ℂ → R2 → ℂ := fun z y => Complex.exp (g₁ z * (⟪y, p⟫ : ℂ) + g₂ z * (⟪y, q⟫ : ℂ)) * s y
  set F' : ℂ → R2 → ℂ := fun z y => Complex.exp (g₁ z * (⟪y, p⟫ : ℂ) + g₂ z * (⟪y, q⟫ : ℂ)) *
    (deriv g₁ z * (⟪y, p⟫ : ℂ) + deriv g₂ z * (⟪y, q⟫ : ℂ)) * s y
  set bound : R2 → ℝ := fun y => Real.exp (|B₁| * R' * P) * (|B₂| * R' * P) * ‖s y‖
  have hlin : ∀ (a b : ℂ) (y : R2), ‖y‖ ≤ R' →
      ‖a * (⟪y, p⟫ : ℂ) + b * (⟪y, q⟫ : ℂ)‖ ≤ (‖a‖ + ‖b‖) * R' * P := by
    intro a b y hy
    have hp : ‖(⟪y, p⟫ : ℂ)‖ ≤ R' * ‖p‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm y p).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
    have hq : ‖(⟪y, q⟫ : ℂ)‖ ≤ R' * ‖q‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm y q).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
    have hR' : 0 ≤ R' := le_max_right _ _
    calc ‖a * (⟪y, p⟫ : ℂ) + b * (⟪y, q⟫ : ℂ)‖ ≤ ‖a‖ * (R' * ‖p‖) + ‖b‖ * (R' * ‖q‖) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul] <;>
            exact mul_le_mul_of_nonneg_left (by assumption) (norm_nonneg _)
      _ ≤ (‖a‖ + ‖b‖) * R' * P := by
          simp only [P]; nlinarith [mul_nonneg (mul_nonneg (norm_nonneg a) hR') (norm_nonneg q),
            mul_nonneg (mul_nonneg (norm_nonneg b) hR') (norm_nonneg p)]
  have hmeas : ∀ z, AEStronglyMeasurable (F z) volume := by
    intro z
    refine (Continuous.aestronglyMeasurable ?_).mul hs.aestronglyMeasurable
    fun_prop
  have hF'meas : AEStronglyMeasurable (F' z₀) volume := by
    refine (Continuous.aestronglyMeasurable ?_).mul hs.aestronglyMeasurable
    fun_prop
  have hFint : Integrable (F z₀) volume := by
    refine (hs.norm.const_mul (Real.exp ((‖g₁ z₀‖ + ‖g₂ z₀‖) * R' * P))).mono' (hmeas z₀) ?_
    refine Eventually.of_forall fun y => ?_
    by_cases hy : ‖y‖ ≤ R'
    · simp only [F, norm_mul]
      exact mul_le_mul_of_nonneg_right ((norm_exp_le_exp_norm' _).trans
        (Real.exp_le_exp.mpr (hlin _ _ y hy))) (norm_nonneg _)
    · simp [F, hsupp' y (not_le.mp hy)]
  have hbound : ∀ᵐ y ∂(volume : Measure R2), ∀ z ∈ Metric.ball z₀ 1, ‖F' z y‖ ≤ bound y := by
    refine Eventually.of_forall fun y z hz => ?_
    have hz' : z ∈ Metric.closedBall z₀ 1 := Metric.ball_subset_closedBall hz
    by_cases hy : ‖y‖ ≤ R'
    · simp only [F', bound, norm_mul]
      have h1 : ‖g₁ z‖ + ‖g₂ z‖ ≤ |B₁| := by
        have := hB₁ z hz'; simp only [Pi.add_apply, Real.norm_eq_abs] at this
        exact (le_abs_self _).trans (this.trans (le_abs_self _))
      have h2 : ‖deriv g₁ z‖ + ‖deriv g₂ z‖ ≤ |B₂| := by
        have := hB₂ z hz'; simp only [Pi.add_apply, Real.norm_eq_abs] at this
        exact (le_abs_self _).trans (this.trans (le_abs_self _))
      have hR' : 0 ≤ R' := le_max_right _ _
      have hP : 0 ≤ P := by positivity
      refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (norm_nonneg _) (Real.exp_pos _).le)
        (norm_nonneg _)
      · refine (norm_exp_le_exp_norm' _).trans (Real.exp_le_exp.mpr ((hlin _ _ y hy).trans ?_))
        gcongr
      · exact (hlin _ _ y hy).trans (by gcongr)
    · simp [F', bound, hsupp' y (not_le.mp hy)]
  have hbint : Integrable bound volume := hs.norm.const_mul _
  have hderiv : ∀ᵐ y ∂(volume : Measure R2), ∀ z ∈ Metric.ball z₀ 1,
      HasDerivAt (fun w => F w y) (F' z y) z := by
    refine Eventually.of_forall fun y z _ => ?_
    have h1 := ((hg₁ z).hasDerivAt.mul_const (⟪y, p⟫ : ℂ)).add
      ((hg₂ z).hasDerivAt.mul_const (⟪y, q⟫ : ℂ))
    exact (h1.cexp).mul_const (s y)
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall hmeas) hFint hF'meas hbound hbint hderiv
  exact this.2.differentiableAt
theorem fourier_eq_integral_exp (s : R2 → ℂ) (a e : R2) (c d : ℝ) :
    𝓕 s (c • a + d • e) = ∫ y, Complex.exp ((-2 * Real.pi * I * c) * (⟪y, a⟫ : ℂ) +
      (-2 * Real.pi * I * d) * (⟪y, e⟫ : ℂ)) * s y := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [smul_eq_mul, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  congr 2
  push_cast; ring

theorem eq_zero_of_frequently_real {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : ∀ t : ℝ, f t = 0) : ∀ z, f z = 0 := by
  have han : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  have hseq : Tendsto (fun n : ℕ => (((1 : ℝ) / (n + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have := (continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      rw [ofReal_zero] at this
      refine this.congr (fun n => ?_)
      simp
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, ofReal_eq_zero]
      positivity
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0 :=
    hseq.frequently (Eventually.of_forall fun n => h _).frequently
  intro z
  exact han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ 0) hfreq (Set.mem_univ z)

/-- Complex-quadric vanishing. -/
theorem integral_exp_eq_zero_of_sq_eq {s : R2 → ℂ} (hs : Integrable s) {R : ℝ}
    (hsupp : ∀ y : R2, R < ‖y‖ → s y = 0) {κ : ℝ} (hκ : 0 < κ)
    (hff : ∀ ω : R2, ‖ω‖ = 1 → 𝓕 s (κ • ω) = 0) {p e : R2} (hpe : ⟪p, e⟫ = 0)
    (hp : ‖p‖ = κ) (he : ‖e‖ = 1) (ρ : ℝ) {z : ℂ} (hz : z ^ 2 = (κ : ℂ) ^ 2 - (ρ : ℂ) ^ 2) :
    ∫ y, Complex.exp ((-2 * Real.pi * I) * (⟪y, (ρ / κ) • p⟫ : ℂ) +
      (-2 * Real.pi * I * z) * (⟪y, e⟫ : ℂ)) * s y = 0 := by
  set Φ : ℂ → ℂ := fun w => ∫ y, Complex.exp ((-2 * Real.pi * I * Complex.cos w) * (⟪y, p⟫ : ℂ) +
      (-2 * Real.pi * I * κ * Complex.sin w) * (⟪y, e⟫ : ℂ)) * s y with hΦ
  have hΦd : Differentiable ℂ Φ :=
    differentiable_integral_exp_mul hs hsupp p e (Complex.differentiable_cos.const_mul _)
      (Complex.differentiable_sin.const_mul _)
  have hκc : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  have hΦreal : ∀ t : ℝ, Φ t = 0 := by
    intro t
    have hω : ‖(Real.cos t / κ) • p + (Real.sin t) • e‖ = 1 := by
      have h2 : ‖(Real.cos t / κ) • p + (Real.sin t) • e‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
          hpe, hp, he, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
          div_pow]
        field_simp
        linear_combination κ * Real.cos_sq_add_sin_sq t
      have := norm_nonneg ((Real.cos t / κ) • p + (Real.sin t) • e)
      nlinarith
    have h0 := hff _ hω
    rw [smul_add, smul_smul, smul_smul, fourier_eq_integral_exp] at h0
    rw [← h0, hΦ]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    congr 2
    push_cast; field_simp
  have hall := eq_zero_of_frequently_real hΦd hΦreal
  -- choose w with cos w = ρ/κ, sin w = z/κ
  set c : ℂ := (ρ : ℂ) / κ
  set sn : ℂ := z / κ
  have hcs : c ^ 2 + sn ^ 2 = 1 := by
    simp only [c, sn]; field_simp; rw [hz]; ring
  have hne : c + I * sn ≠ 0 := by
    intro h0
    have : (c + I * sn) * (c - I * sn) = 1 := by
      rw [← hcs]; ring_nf; rw [I_sq]; ring
    rw [h0, zero_mul] at this; exact zero_ne_one this
  set w : ℂ := -I * Complex.log (c + I * sn)
  have hexp1 : Complex.exp (w * I) = c + I * sn := by
    simp only [w]; rw [show -I * Complex.log (c + I * sn) * I = Complex.log (c + I * sn) by
      ring_nf; rw [I_sq]; ring]
    exact Complex.exp_log hne
  have hexp2 : Complex.exp (-w * I) = c - I * sn := by
    rw [show -w * I = -(w * I) by ring, Complex.exp_neg, hexp1]
    have : (c + I * sn) * (c - I * sn) = 1 := by
      rw [← hcs]; ring_nf; rw [I_sq]; ring
    exact (eq_comm.mp (eq_inv_of_mul_eq_one_right this))
  have hcos : Complex.cos w = c := by
    rw [Complex.cos, hexp1, hexp2]; ring
  have hsin : Complex.sin w = sn := by
    rw [Complex.sin, hexp1, hexp2]; ring_nf; rw [I_sq]; ring
  have := hall w
  rw [hΦ] at this
  simp only [hcos, hsin] at this
  rw [← this]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  congr 2
  rw [real_inner_smul_right]
  simp only [c, sn]; push_cast; field_simp
theorem norm_integral_exp_le {s : R2 → ℂ} (hs : Integrable s) {R : ℝ}
    (hsupp : ∀ y : R2, R < ‖y‖ → s y = 0) (a e : R2) (he : ‖e‖ = 1) (z : ℂ) :
    ‖∫ v, Complex.exp ((-2 * Real.pi * I) * (⟪v, a⟫ : ℂ) +
        (-2 * Real.pi * I * z) * (⟪v, e⟫ : ℂ)) * s v‖
      ≤ Real.exp (2 * Real.pi * R * |z.im|) * ∫ v, ‖s v‖ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hs.norm.const_mul _) (Eventually.of_forall fun v => ?_)
  by_cases hv : ‖v‖ ≤ R
  · rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have hre : ((-2 * Real.pi * I) * (⟪v, a⟫ : ℂ) + (-2 * Real.pi * I * z) * (⟪v, e⟫ : ℂ)).re
        = 2 * Real.pi * z.im * ⟪v, e⟫ := by
      simp [mul_re, mul_im]
    rw [hre]
    have h1 : |⟪v, e⟫| ≤ R := (abs_real_inner_le_norm v e).trans (by rw [he, mul_one]; exact hv)
    have h2 : z.im * ⟪v, e⟫ ≤ |z.im| * R := by
      calc z.im * ⟪v, e⟫ ≤ |z.im * ⟪v, e⟫| := le_abs_self _
        _ = |z.im| * |⟪v, e⟫| := abs_mul _ _
        _ ≤ |z.im| * R := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    nlinarith [Real.pi_pos]
  · simp [hsupp v (not_le.mp hv)]

theorem le_norm_sq_sub (t y c : ℝ) (h : |c| ≤ t ^ 2 + y ^ 2) :
    t ^ 2 + y ^ 2 - |c| ≤ ‖((t : ℂ) + y * I) ^ 2 - c‖ := by
  have hsq : ‖((t : ℂ) + y * I) ^ 2 - c‖ ^ 2 = (t ^ 2 - y ^ 2 - c) ^ 2 + (2 * t * y) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq, mul_re, mul_im]; ring
  have h0 : 0 ≤ t ^ 2 + y ^ 2 - |c| := by linarith
  have hge : (t ^ 2 + y ^ 2 - |c|) ^ 2 ≤ ‖((t : ℂ) + y * I) ^ 2 - c‖ ^ 2 := by
    rw [hsq]
    rcases le_total 0 c with hc | hc
    · rw [abs_of_nonneg hc]; nlinarith [sq_nonneg y, sq_nonneg t, mul_nonneg hc (sq_nonneg y)]
    · rw [abs_of_nonpos hc]
      nlinarith [sq_nonneg y, sq_nonneg t, mul_nonneg (neg_nonneg.mpr hc) (sq_nonneg t)]
  by_contra hcon
  push Not at hcon
  nlinarith [norm_nonneg (((t : ℂ) + y * I) ^ 2 - c)]
theorem integral_eq_integral_add_mul_I_of_decay (f : ℂ → ℂ) (hf : Differentiable ℂ f) (T : ℝ)
    (h0 : Integrable (fun t : ℝ => f t)) (hT : Integrable (fun t : ℝ => f (t + T * I)))
    (hdecay : ∀ ε > 0, ∃ M : ℝ, ∀ t : ℝ, M ≤ |t| → ∀ y ∈ Set.uIcc (0 : ℝ) T,
      ‖f (t + y * I)‖ ≤ ε) :
    ∫ t : ℝ, f t = ∫ t : ℝ, f (t + T * I) := by
  have key : ∀ M : ℝ, ((∫ x in (-M)..M, f x) - ∫ x in (-M)..M, f (x + T * I)) =
      I • (∫ y in (0:ℝ)..T, f ((-M : ℝ) + y * I)) - I • (∫ y in (0:ℝ)..T, f ((M : ℝ) + y * I)) := by
    intro M
    have h := integral_boundary_rect_eq_zero_of_differentiableOn f ((-M : ℝ) : ℂ)
      ((M : ℂ) + T * I) hf.differentiableOn
    simp only [neg_re, neg_im, ofReal_re, ofReal_im, add_re, add_im, mul_re, mul_im, I_re, I_im,
      mul_zero, mul_one, sub_zero, zero_add, add_zero, neg_zero, ofReal_zero, zero_mul, smul_eq_mul,
      ofReal_neg] at h ⊢
    linear_combination h
  have hA : Tendsto (fun M : ℝ => (∫ x in (-M)..M, f x) - ∫ x in (-M)..M, f (x + T * I)) atTop
      (𝓝 ((∫ t : ℝ, f t) - ∫ t : ℝ, f (t + T * I))) :=
    (intervalIntegral_tendsto_integral h0 tendsto_neg_atTop_atBot tendsto_id).sub
      (intervalIntegral_tendsto_integral hT tendsto_neg_atTop_atBot tendsto_id)
  have hV : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      Tendsto (fun M : ℝ => ∫ y in (0:ℝ)..T, f ((σ * M : ℝ) + y * I)) atTop (𝓝 0) := by
    intro σ hσ
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := hdecay (ε / (2 * (|T| + 1))) (by positivity)
    refine ⟨max M₀ 0, fun M hM => ?_⟩
    rw [dist_zero_right]
    have hb : ∀ y ∈ Set.uIoc (0:ℝ) T, ‖f ((σ * M : ℝ) + y * I)‖ ≤ ε / (2 * (|T| + 1)) := by
      intro y hy
      refine hM₀ _ ?_ y (Set.uIoc_subset_uIcc hy)
      have : |σ * M| = M := by
        rcases hσ with rfl | rfl <;> simp [abs_of_nonneg (le_trans (le_max_right _ _) hM)]
      rw [this]; exact le_trans (le_max_left _ _) hM
    calc ‖∫ y in (0:ℝ)..T, f ((σ * M : ℝ) + y * I)‖
        ≤ ε / (2 * (|T| + 1)) * |T - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hb
      _ < ε := by
        rw [sub_zero, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg T]
  have hV1 := hV (-1) (Or.inr rfl)
  have hV2 := hV 1 (Or.inl rfl)
  simp only [neg_one_mul, one_mul] at hV1 hV2
  have hB : Tendsto (fun M : ℝ => I • (∫ y in (0:ℝ)..T, f ((-M : ℝ) + y * I)) -
      I • (∫ y in (0:ℝ)..T, f ((M : ℝ) + y * I))) atTop (𝓝 0) := by
    simpa using (hV1.const_smul I).sub (hV2.const_smul I)
  have := tendsto_nhds_unique hA (hB.congr (fun M => (key M).symm))
  exact sub_eq_zero.mp this

theorem fiber_integral_eq_zero {s : R2 → ℂ} (hs : Integrable s) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ y : R2, R < ‖y‖ → s y = 0) {κ : ℝ} (hκ : 0 < κ)
    (hff : ∀ ω : R2, ‖ω‖ = 1 → 𝓕 s (κ • ω) = 0) {p e : R2} (hpe : ⟪p, e⟫ = 0)
    (hp : ‖p‖ = κ) (he : ‖e‖ = 1) {ρ : ℝ} (hρ : ρ ^ 2 ≠ κ ^ 2) {r : ℝ} (hr : R < r) :
    ∫ t : ℝ, Complex.exp (((2 * Real.pi * r * t : ℝ) : ℂ) * I) *
      (𝓕 s ((ρ / κ) • p + t • e) /
        (((4 * Real.pi ^ 2 * (ρ ^ 2 + t ^ 2) - 4 * Real.pi ^ 2 * κ ^ 2 : ℝ)) : ℂ)) = 0 := by
  set c : ℝ := κ ^ 2 - ρ ^ 2 with hc_def
  have hc : c ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ)
  set a : R2 := (ρ / κ) • p
  set Sc : ℂ → ℂ := fun z => ∫ v, Complex.exp ((-2 * Real.pi * I) * (⟪v, a⟫ : ℂ) +
    (-2 * Real.pi * I * z) * (⟪v, e⟫ : ℂ)) * s v with hSc
  have hScd : Differentiable ℂ Sc :=
    differentiable_integral_exp_mul (g₁ := fun _ => -2 * Real.pi * I)
      (g₂ := fun z => -2 * Real.pi * I * z) hs hsupp a e (differentiable_const _)
      (differentiable_id.const_mul _)
  have hScreal : ∀ t : ℝ, Sc t = 𝓕 s (a + t • e) := by
    intro t
    have := fourier_eq_integral_exp s a e 1 t
    rw [one_smul, ofReal_one, mul_one] at this
    rw [this]
  obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_pow_nat_eq ((c : ℝ) : ℂ) two_pos
  have hz₀' : z₀ ^ 2 = (κ : ℂ) ^ 2 - (ρ : ℂ) ^ 2 := by rw [hz₀, hc_def]; push_cast; ring
  have hz₀ne : z₀ ≠ 0 := by
    rintro rfl
    apply hc; exact_mod_cast (by rw [← hz₀]; ring : ((c : ℝ) : ℂ) = 0)
  have hS1 : Sc z₀ = 0 := integral_exp_eq_zero_of_sq_eq hs hsupp hκ hff hpe hp he ρ hz₀'
  have hS2 : Sc (-z₀) = 0 :=
    integral_exp_eq_zero_of_sq_eq hs hsupp hκ hff hpe hp he ρ (by rw [neg_sq]; exact hz₀')
  set g : ℂ → ℂ := dslope Sc z₀
  set h : ℂ → ℂ := dslope g (-z₀)
  have hgd : Differentiable ℂ g := by
    rw [← differentiableOn_univ] at hScd ⊢
    exact (differentiableOn_dslope Filter.univ_mem).mpr hScd
  have hhd : Differentiable ℂ h := by
    rw [← differentiableOn_univ] at hgd ⊢
    exact (differentiableOn_dslope Filter.univ_mem).mpr hgd
  have hne2 : -z₀ ≠ z₀ := by
    intro h'; apply hz₀ne; linear_combination -h' / 2
  have hkey : ∀ z, z ≠ z₀ → z ≠ -z₀ → Sc z = (z ^ 2 - (c : ℂ)) * h z := by
    intro z h1 h2
    have hg0 : g (-z₀) = 0 := by
      simp only [g]; rw [dslope_of_ne _ hne2, slope_def_field, hS1, hS2, sub_zero, zero_div]
    simp only [h]
    rw [dslope_of_ne _ h2, slope_def_field, hg0, sub_zero]
    simp only [g]
    rw [dslope_of_ne _ h1, slope_def_field, hS1, sub_zero, ← hz₀]
    have h1' : z - z₀ ≠ 0 := sub_ne_zero.mpr h1
    have h2' : z - -z₀ ≠ 0 := sub_ne_zero.mpr h2
    field_simp
    ring
  set K : ℝ := 4 * Real.pi ^ 2
  have hK : 0 < K := by positivity
  set F : ℂ → ℂ := fun z => Complex.exp (2 * Real.pi * r * z * I) * h z / K
  have hFd : Differentiable ℂ F := by
    simp only [F]; fun_prop
  -- the integrand agrees with F off two points
  have hae : ∀ᵐ t : ℝ, Complex.exp (((2 * Real.pi * r * t : ℝ) : ℂ) * I) *
      (𝓕 s ((ρ / κ) • p + t • e) /
        (((4 * Real.pi ^ 2 * (ρ ^ 2 + t ^ 2) - 4 * Real.pi ^ 2 * κ ^ 2 : ℝ)) : ℂ)) = F t := by
    have hnull : volume {t : ℝ | (t : ℂ) = z₀ ∨ (t : ℂ) = -z₀} = 0 := by
      refine measure_mono_null (t := ({z₀.re, (-z₀).re} : Set ℝ)) ?_
        (Set.Finite.measure_zero (Set.toFinite _) _)
      rintro t (ht | ht)
      · left; rw [← ht, ofReal_re]
      · right; rw [← ht, ofReal_re]; exact Set.mem_singleton _
    refine measure_mono_null ?_ hnull
    intro t ht
    simp only [Set.mem_ofPred_eq] at ht ⊢
    by_contra hcon
    push Not at hcon
    apply ht
    change _ = F t
    rw [show 𝓕 s ((ρ / κ) • p + t • e) = Sc t from (hScreal t).symm, hkey t hcon.1 hcon.2]
    have hden : (((4 * Real.pi ^ 2 * (ρ ^ 2 + t ^ 2) - 4 * Real.pi ^ 2 * κ ^ 2 : ℝ)) : ℂ) =
        (K : ℂ) * ((t : ℂ) ^ 2 - (c : ℂ)) := by
      simp only [K, hc_def]; push_cast; ring
    have hq : (t : ℂ) ^ 2 - (c : ℂ) ≠ 0 := by
      rw [← hz₀]
      have : (t : ℂ) ^ 2 - z₀ ^ 2 = ((t : ℂ) - z₀) * ((t : ℂ) + z₀) := by ring
      rw [this]
      exact mul_ne_zero (sub_ne_zero.mpr hcon.1) (by
        intro h'; apply hcon.2; linear_combination h')
    have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
    simp only [F]
    rw [hden]
    push_cast
    field_simp
  rw [integral_congr_ae hae]
  set Ns : ℝ := ∫ v, ‖s v‖
  have hNs : 0 ≤ Ns := integral_nonneg fun _ => norm_nonneg _
  have hr0 : 0 < r := lt_of_le_of_lt hR hr
  have hcz : ‖z₀‖ ^ 2 = |c| := by rw [← norm_pow, hz₀, Complex.norm_real, Real.norm_eq_abs]
  have hbound : ∀ t y : ℝ, |c| + 1 ≤ t ^ 2 + y ^ 2 →
      ‖F (t + y * I)‖ ≤ Real.exp (-2 * Real.pi * r * y + 2 * Real.pi * R * |y|) * Ns /
        (K * (t ^ 2 + y ^ 2 - |c|)) := by
    intro t y hty
    set z : ℂ := t + y * I with hz
    have hzn : ‖z‖ ^ 2 = t ^ 2 + y ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [z]; ring
    have h1 : z ≠ z₀ := by
      intro h'; have := hcz; rw [← h', hzn] at this; linarith
    have h2 : z ≠ -z₀ := by
      intro h'; have := hcz; rw [← norm_neg, ← h', hzn] at this; linarith
    have hq := le_norm_sq_sub t y c (by linarith)
    have hqpos : 0 < t ^ 2 + y ^ 2 - |c| := by linarith
    have hqne : z ^ 2 - (c : ℂ) ≠ 0 := by
      intro h0; rw [← hz, h0, norm_zero] at hq; linarith
    have hhz : h z = Sc z / (z ^ 2 - c) := by rw [hkey z h1 h2]; field_simp
    have hexp : ‖Complex.exp (2 * Real.pi * r * z * I)‖ = Real.exp (-2 * Real.pi * r * y) := by
      rw [Complex.norm_exp]; congr 1; simp [z, mul_re, mul_im]
    have hSb : ‖Sc z‖ ≤ Real.exp (2 * Real.pi * R * |y|) * Ns := by
      have := norm_integral_exp_le hs hsupp a e he z
      have hzi : z.im = y := by simp [z]
      rw [hzi] at this
      exact this
    change ‖Complex.exp (2 * Real.pi * r * z * I) * h z / K‖ ≤ _
    rw [norm_div, norm_mul, hexp, hhz, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK]
    calc Real.exp (-2 * Real.pi * r * y) * (‖Sc z‖ / ‖z ^ 2 - (c : ℂ)‖) / K
        ≤ Real.exp (-2 * Real.pi * r * y) * (Real.exp (2 * Real.pi * R * |y|) * Ns /
            (t ^ 2 + y ^ 2 - |c|)) / K := by
          gcongr
      _ = Real.exp (-2 * Real.pi * r * y + 2 * Real.pi * R * |y|) * Ns /
            (K * (t ^ 2 + y ^ 2 - |c|)) := by
          rw [Real.exp_add]; field_simp
  have hlineT : ∀ T : ℝ, 0 ≤ T → |c| + 1 ≤ T ^ 2 →
      Integrable (fun t : ℝ => F (t + T * I)) ∧
      ‖∫ t : ℝ, F (t + T * I)‖ ≤ Real.pi * (Real.exp (-2 * Real.pi * (r - R) * T) * Ns / K) := by
    intro T hT hT2
    set C : ℝ := Real.exp (-2 * Real.pi * (r - R) * T) * Ns / K with hC
    have hC0 : 0 ≤ C := by positivity
    have hb : ∀ t : ℝ, ‖F (t + T * I)‖ ≤ C * (1 + t ^ 2)⁻¹ := by
      intro t
      refine (hbound t T (by nlinarith [sq_nonneg t])).trans ?_
      rw [abs_of_nonneg hT]
      have e1 : -2 * Real.pi * r * T + 2 * Real.pi * R * T = -2 * Real.pi * (r - R) * T := by ring
      rw [e1, show C * (1 + t ^ 2)⁻¹ = Real.exp (-2 * Real.pi * (r - R) * T) * Ns /
          (K * (1 + t ^ 2)) by rw [hC]; field_simp]
      gcongr
      linarith
    have hmeas : AEStronglyMeasurable (fun t : ℝ => F (t + T * I)) volume :=
      (hFd.continuous.comp (by fun_prop)).aestronglyMeasurable
    have hgi : Integrable (fun t : ℝ => C * (1 + t ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.const_mul C
    refine ⟨hgi.mono' hmeas (Eventually.of_forall hb), ?_⟩
    calc ‖∫ t : ℝ, F (t + T * I)‖ ≤ ∫ t : ℝ, C * (1 + t ^ 2)⁻¹ :=
          norm_integral_le_of_norm_le hgi (Eventually.of_forall hb)
      _ = Real.pi * C := by rw [integral_const_mul, integral_univ_inv_one_add_sq, mul_comm]
  have hline0 : Integrable (fun t : ℝ => F t) volume := by
    set M : ℝ := Real.sqrt (2 * |c| + 1)
    have hM2 : M ^ 2 = 2 * |c| + 1 := Real.sq_sqrt (by positivity)
    have hM0 : 0 ≤ M := Real.sqrt_nonneg _
    have hcont : Continuous (fun t : ℝ => F t) := hFd.continuous.comp continuous_ofReal
    obtain ⟨C0, hC0⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
      hcont.continuousOn
    set C' : ℝ := max (|C0| * (1 + M ^ 2)) (2 * Ns / K)
    refine (integrable_inv_one_add_sq.const_mul C').mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    have hpos : 0 < 1 + t ^ 2 := by positivity
    by_cases ht : |t| ≤ M
    · have h1 := hC0 t ⟨(abs_le.mp ht).1, (abs_le.mp ht).2⟩
      have ht2 : t ^ 2 ≤ M ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
      calc ‖F t‖ ≤ |C0| := h1.trans (le_abs_self _)
        _ ≤ |C0| * (1 + M ^ 2) * (1 + t ^ 2)⁻¹ := by
          rw [mul_assoc]
          refine le_mul_of_one_le_right (abs_nonneg _) ?_
          rw [← div_eq_mul_inv, one_le_div hpos]; linarith
        _ ≤ C' * (1 + t ^ 2)⁻¹ := by gcongr; exact le_max_left _ _
    · have ht2 : 2 * |c| + 1 ≤ t ^ 2 := by
        have : M < |t| := not_le.mp ht
        nlinarith [sq_abs t, abs_nonneg t]
      have hb := hbound t 0 (by nlinarith [abs_nonneg c])
      simp only [ofReal_zero, zero_mul, add_zero, mul_zero, abs_zero, Real.exp_zero, one_mul,
        zero_pow two_ne_zero] at hb
      have hden : 0 < t ^ 2 - |c| := by linarith [abs_nonneg c]
      calc ‖F t‖ ≤ Ns / (K * (t ^ 2 - |c|)) := hb
        _ ≤ 2 * Ns / K * (1 + t ^ 2)⁻¹ := by
          rw [show 2 * Ns / K * (1 + t ^ 2)⁻¹ = Ns / (K * ((1 + t ^ 2) / 2)) by field_simp]
          gcongr
          linarith
        _ ≤ C' * (1 + t ^ 2)⁻¹ := by gcongr; exact le_max_right _ _
  have hdecay : ∀ T : ℝ, 0 ≤ T → ∀ ε > 0, ∃ M : ℝ, ∀ t : ℝ, M ≤ |t| →
      ∀ y ∈ Set.uIcc (0 : ℝ) T, ‖F (t + y * I)‖ ≤ ε := by
    intro T hT ε hε
    set A : ℝ := Real.exp (2 * Real.pi * R * T) * Ns / K with hA_def
    have hA : 0 ≤ A := by positivity
    have hAe : 0 ≤ A / ε := div_nonneg hA hε.le
    refine ⟨|c| + 1 + A / ε, fun t ht y hy => ?_⟩
    rw [Set.uIcc_of_le hT] at hy
    have ht1 : 1 ≤ |t| := by linarith [abs_nonneg c]
    have ht2 : |t| ≤ t ^ 2 := by nlinarith [sq_abs t]
    have htc : |c| + 1 + A / ε ≤ t ^ 2 := le_trans ht ht2
    refine (hbound t y (by nlinarith [sq_nonneg y])).trans ?_
    have hexp : Real.exp (-2 * Real.pi * r * y + 2 * Real.pi * R * |y|) ≤
        Real.exp (2 * Real.pi * R * T) := by
      apply Real.exp_le_exp.mpr
      rw [abs_of_nonneg hy.1]
      have h1 : 0 ≤ Real.pi * r * y := mul_nonneg (mul_nonneg Real.pi_pos.le hr0.le) hy.1
      have h2 : Real.pi * R * y ≤ Real.pi * R * T := by
        have := Real.pi_pos.le
        exact mul_le_mul_of_nonneg_left hy.2 (by positivity)
      linarith
    have hden : A / ε < t ^ 2 + y ^ 2 - |c| := by nlinarith [sq_nonneg y]
    have hdpos : 0 < t ^ 2 + y ^ 2 - |c| := lt_of_le_of_lt hAe hden
    calc Real.exp (-2 * Real.pi * r * y + 2 * Real.pi * R * |y|) * Ns / (K * (t ^ 2 + y ^ 2 - |c|))
        ≤ Real.exp (2 * Real.pi * R * T) * Ns / (K * (t ^ 2 + y ^ 2 - |c|)) := by gcongr
      _ = A / (t ^ 2 + y ^ 2 - |c|) := by rw [hA_def]; field_simp
      _ ≤ ε := by
          rw [div_le_iff₀ hdpos]
          rw [div_lt_iff₀ hε] at hden
          linarith
  set T₁ : ℝ := Real.sqrt (|c| + 1)
  have hT₁ : 0 ≤ T₁ := Real.sqrt_nonneg _
  have hT₁sq : T₁ ^ 2 = |c| + 1 := Real.sq_sqrt (by positivity)
  have hle : ∀ T ≥ T₁, ‖∫ t : ℝ, F t‖ ≤
      Real.pi * (Real.exp (-2 * Real.pi * (r - R) * T) * Ns / K) := by
    intro T hT
    have hT0 : 0 ≤ T := le_trans hT₁ hT
    have hT2 : |c| + 1 ≤ T ^ 2 := by nlinarith
    rw [integral_eq_integral_add_mul_I_of_decay F hFd T hline0 (hlineT T hT0 hT2).1
      (hdecay T hT0)]
    exact (hlineT T hT0 hT2).2
  have htend : Tendsto (fun T : ℝ => Real.pi * (Real.exp (-2 * Real.pi * (r - R) * T) * Ns / K))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => (-2 * Real.pi * (r - R)) * T) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos])
    have h2 := Real.tendsto_exp_atBot.comp h1
    have := ((h2.mul_const Ns).div_const K).const_mul Real.pi
    simpa [Function.comp_def] using this
  have h0 : ‖∫ t : ℝ, F t‖ ≤ 0 :=
    ge_of_tendsto htend ((eventually_ge_atTop T₁).mono hle)
  exact norm_le_zero_iff.mp h0

/-! ### Step 3: rotation and Fubini; the fiber orthogonal to `e` is a line -/

theorem exists_orthonormalBasis_one_eq {e : R2} (he : ‖e‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ R2, b 1 = e := by
  have hon : Orthonormal ℝ (({1} : Set (Fin 2)).domRestrict (fun _ : Fin 2 => e)) := by
    refine ⟨fun i => he, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb 1 rfl⟩

theorem sq_coord_null (κ : ℝ) :
    (volume : Measure (Fin 1 → ℝ)) {c : Fin 1 → ℝ | c 0 ^ 2 = κ ^ 2} = 0 := by
  have hf : ({t : ℝ | t ^ 2 = κ ^ 2}).Finite := by
    refine Set.Finite.subset (Set.toFinite ({κ, -κ} : Set ℝ)) fun t ht => ?_
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with h | h
    · left; exact h
    · right; exact h
  have hpre : {c : Fin 1 → ℝ | c 0 ^ 2 = κ ^ 2} =
      (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' {t : ℝ | t ^ 2 = κ ^ 2} := by
    ext c; rfl
  rw [hpre]
  exact ((volume_preserving_funUnique (Fin 1) ℝ).measure_preimage
    hf.measurableSet.nullMeasurableSet).trans (hf.measure_zero _)

theorem integral_fourierInv_div_eq_zero {s : R2 → ℂ} (hs : Integrable s) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ y : R2, R < ‖y‖ → s y = 0) {κ : ℝ} (hκ : 0 < κ)
    (hff : ∀ ω : R2, ‖ω‖ = 1 → 𝓕 s (κ • ω) = 0) {x : R2} (hx : R < ‖x‖) :
    ∫ ξ : R2, Complex.exp (((2 * Real.pi * ⟪ξ, x⟫ : ℝ) : ℂ) * I) *
      (𝓕 s ξ / (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - 4 * Real.pi ^ 2 * κ ^ 2 : ℝ)) : ℂ)) = 0 := by
  set r : ℝ := ‖x‖
  have hr0 : 0 < r := lt_of_le_of_lt hR hx
  set e : R2 := r⁻¹ • x
  have he : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le]; exact inv_mul_cancel₀ hr0.ne'
  have hxe : x = r • e := by simp only [e, smul_smul]; field_simp; simp
  clear_value e
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_one_eq he
  set G : R2 → ℂ := fun ξ => Complex.exp (((2 * Real.pi * ⟪ξ, x⟫ : ℝ) : ℂ) * I) *
      (𝓕 s ξ / (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - 4 * Real.pi ^ 2 * κ ^ 2 : ℝ)) : ℂ)) with hG
  set E : ℝ × (Fin 1 → ℝ) ≃ᵐ R2 :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 1).symm.trans
      ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).trans b.repr.symm.toMeasurableEquiv)
  have hE : MeasurePreserving E (volume.prod volume) volume := by
    have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin 2 => (volume : Measure ℝ)) 1).symm
    have h2 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) volume volume :=
      PiLp.volume_preserving_toLp (Fin 2)
    have h3 : MeasurePreserving b.repr.symm.toMeasurableEquiv volume volume :=
      b.repr.symm.measurePreserving
    exact h1.trans (h2.trans h3)
  have hEapply : ∀ (t : ℝ) (c : Fin 1 → ℝ), E (t, c) = c 0 • b 0 + t • e := by
    intro t c
    simp only [E, MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
      LinearIsometryEquiv.coe_toMeasurableEquiv, MeasurableEquiv.toLp_apply]
    rw [← b.sum_repr_symm, Fin.sum_univ_two, hb]
    simp [Fin.insertNth]
    rfl
  have ho := b.orthonormal
  have hb0e : ⟪b 0, e⟫ = 0 := by rw [← hb]; exact ho.2 (show (0 : Fin 2) ≠ 1 by decide)
  have hb0 : ‖b 0‖ = 1 := ho.1 0
  rw [← hE.integral_comp' G]
  by_cases hint : Integrable (fun q => G (E q)) (volume.prod volume)
  swap
  · exact integral_undef hint
  rw [integral_prod_symm _ hint]
  refine (integral_congr_ae ?_).trans (integral_zero _ ℂ)
  refine measure_mono_null ?_ (sq_coord_null κ)
  intro c hc
  simp only [Set.mem_ofPred_eq] at hc ⊢
  by_contra hne
  apply hc
  set a : R2 := c 0 • b 0 with ha
  set ρ : ℝ := |c 0|
  have hρ0 : 0 ≤ ρ := abs_nonneg _
  have hρ2 : ρ ^ 2 = c 0 ^ 2 := sq_abs _
  have hae : ⟪a, e⟫ = 0 := by rw [ha, real_inner_smul_left, hb0e, mul_zero]
  have hanorm : ‖a‖ ^ 2 = ρ ^ 2 := by
    rw [ha, norm_smul, hb0, mul_one, Real.norm_eq_abs]
  clear_value a
  obtain ⟨p, hpe, hpn, hap⟩ : ∃ p : R2, ⟪p, e⟫ = 0 ∧ ‖p‖ = κ ∧ (ρ / κ) • p = a := by
    by_cases hρ : ρ = 0
    · refine ⟨κ • b 0, by rw [real_inner_smul_left, hb0e, mul_zero], ?_, ?_⟩
      · rw [norm_smul, hb0, mul_one, Real.norm_of_nonneg hκ.le]
      · have ha0 : ‖a‖ = 0 := by
          have : ‖a‖ ^ 2 = 0 := by rw [hanorm, hρ]; ring
          exact pow_eq_zero_iff (two_ne_zero) |>.mp this
        rw [norm_eq_zero.mp ha0, hρ, zero_div, zero_smul]
    · have hρpos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm hρ)
      have hanorm' : ‖a‖ = ρ := by
        have := hanorm
        rwa [sq_eq_sq₀ (norm_nonneg _) hρ0] at this
      refine ⟨(κ / ρ) • a, by rw [real_inner_smul_left, hae, mul_zero], ?_, ?_⟩
      · rw [norm_smul, hanorm', Real.norm_of_nonneg (by positivity)]; field_simp
      · rw [smul_smul]; field_simp; simp
  have hρκ : ρ ^ 2 ≠ κ ^ 2 := by rw [hρ2]; exact hne
  have hfib := fiber_integral_eq_zero hs hR hsupp hκ hff hpe hpn he hρκ hx
  rw [← hfib]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have hin : ⟪a + t • e, x⟫ = r * t := by
    have hx' : ⟪a + t • e, x⟫ = ⟪a + t • e, r • e⟫ := congrArg (fun v => ⟪a + t • e, v⟫) hxe
    rw [hx', inner_add_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hae, real_inner_self_eq_norm_sq, he]
    ring
  have hn2 : ‖a + t • e‖ ^ 2 = ρ ^ 2 + t ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, hae, norm_smul, he, hanorm, Real.norm_eq_abs,
      mul_one, sq_abs]
    simp [sq_abs]
  simp only [G]
  rw [hEapply, ← ha]
  change Complex.exp (((2 * Real.pi * ⟪a + t • e, x⟫ : ℝ) : ℂ) * I) *
      (𝓕 s (a + t • e) /
        (((4 * Real.pi ^ 2 * ‖a + t • e‖ ^ 2 - 4 * Real.pi ^ 2 * κ ^ 2 : ℝ)) : ℂ)) = _
  rw [hin, hn2, hap, ← mul_assoc]

/-! ### Step 4: the Fourier-side majorant -/

/-- Fourier transform of an `L¹ ∩ L²` function on `ℝ²` agrees a.e. with its `L²` Fourier
transform (the `ℝ²` copy of `FaddeevCGOInversion3D`'s private `fourier_ae_eq_L2_R3`). -/
theorem fourier_ae_eq_L2_R2 {f : R2 → ℂ} (h₁ : Integrable f volume)
    (h₂ : MemLp f 2 volume) :
    𝓕 f =ᵐ[volume] (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure R2)) := by
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) h₁
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp _).locallyIntegrable (by norm_num))
  intro g hg hgc
  let φ := (hgc.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  have hflip : (innerₗ R2).flip = innerₗ R2 := by
    ext x y; exact real_inner_comm x y
  have hswap : ∫ x, 𝓕 f x * φ x = ∫ x, f x * (𝓕 φ) x := by
    have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (μ := (volume : Measure R2)) (ν := (volume : Measure R2)) (L := innerₗ R2)
      (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) h₁ φ.integrable
    rw [hflip] at h
    simp_rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    simpa only [ContinuousLinearMap.mul_apply', VectorFourier.fourierIntegral,
      innerₗ_apply_apply] using h
  have hd := congrArg (fun d : TemperedDistribution R2 ℂ => d φ)
    (Lp.fourier_toTemperedDistribution_eq (h₂.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply, smul_eq_mul]
    at hd
  calc (∫ x, g x • 𝓕 f x)
      = ∫ x, 𝓕 f x * φ x := by
        congr with x; rw [Complex.real_smul, mul_comm]; rfl
    _ = ∫ x, f x * 𝓕 φ x := hswap
    _ = ∫ x, 𝓕 φ x * h₂.toLp f x := by
        apply integral_congr_ae
        filter_upwards [h₂.coeFn_toLp] with x hx
        rw [hx, mul_comm]
    _ = ∫ x, g x • (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure R2)) x := by
        rw [hd]; simp only [Complex.real_smul]; rfl

theorem norm_den_ge (n k γ : ℝ) :
    |4 * Real.pi ^ 2 * n ^ 2 - k ^ 2| / 2 ≤
      ‖(((4 * Real.pi ^ 2 * n ^ 2 : ℝ)) : ℂ) + ((γ : ℂ) - I * k) ^ 2‖ := by
  set q : ℝ := 4 * Real.pi ^ 2 * n ^ 2 - k ^ 2 with hq
  have hqk : -k ^ 2 ≤ q := by have : 0 ≤ 4 * Real.pi ^ 2 * n ^ 2 := by positivity
                              linarith
  have hD : (((4 * Real.pi ^ 2 * n ^ 2 : ℝ)) : ℂ) + ((γ : ℂ) - I * k) ^ 2 =
      ((q + γ ^ 2 : ℝ) : ℂ) + ((-2 * γ * k : ℝ) : ℂ) * I := by
    rw [hq]; push_cast; ring_nf; rw [I_sq]; ring
  have hsq : ‖(((4 * Real.pi ^ 2 * n ^ 2 : ℝ)) : ℂ) + ((γ : ℂ) - I * k) ^ 2‖ ^ 2 =
      (q + γ ^ 2) ^ 2 + (2 * γ * k) ^ 2 := by
    rw [hD, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]; ring
  have hge : (|q| / 2) ^ 2 ≤ (q + γ ^ 2) ^ 2 + (2 * γ * k) ^ 2 := by
    rw [div_pow, sq_abs]
    rcases le_total 0 q with h0 | h0
    · nlinarith [sq_nonneg γ, sq_nonneg (2 * γ * k)]
    · rcases le_total (2 * γ ^ 2) (-q) with h1 | h1
      · nlinarith [sq_nonneg (2 * γ * k)]
      · have h2 : q ^ 2 ≤ -q * k ^ 2 := by nlinarith
        nlinarith [sq_nonneg (q + γ ^ 2), sq_nonneg k, mul_nonneg (sq_nonneg γ) (sq_nonneg k)]
  rw [← hsq] at hge
  have h0 : 0 ≤ |q| / 2 := by positivity
  by_contra hcon
  push Not at hcon
  nlinarith [norm_nonneg ((((4 * Real.pi ^ 2 * n ^ 2 : ℝ)) : ℂ) + ((γ : ℂ) - I * k) ^ 2)]

theorem norm_fourier_sub_le {s : R2 → ℂ} (hs : Integrable s) {R : ℝ}
    (hsupp : ∀ y : R2, R < ‖y‖ → s y = 0) (ξ η : R2) :
    ‖𝓕 s ξ - 𝓕 s η‖ ≤ 2 * Real.pi * R * (∫ v, ‖s v‖) * ‖ξ - η‖ := by
  have hint : ∀ w : R2,
      Integrable (fun v => Complex.exp (((-2 * Real.pi * ⟪v, w⟫ : ℝ) : ℂ) * I) • s v) := by
    intro w
    refine hs.norm.mono' ?_ (Eventually.of_forall fun v => ?_)
    · have hc : Continuous (fun v : R2 => Complex.exp (((-2 * Real.pi * ⟪v, w⟫ : ℝ) : ℂ) * I)) :=
        Complex.continuous_exp.comp ((continuous_ofReal.comp
          (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
      exact hc.aestronglyMeasurable.smul hs.aestronglyMeasurable
    · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_sub (hint ξ) (hint η)]
  rw [show 2 * Real.pi * R * (∫ v, ‖s v‖) * ‖ξ - η‖ =
      ∫ v, 2 * Real.pi * R * ‖ξ - η‖ * ‖s v‖ by rw [integral_const_mul]; ring]
  refine norm_integral_le_of_norm_le (hs.norm.const_mul (2 * Real.pi * R * ‖ξ - η‖))
    (Eventually.of_forall fun v => ?_)
  by_cases hv : ‖v‖ ≤ R
  · rw [← sub_smul, norm_smul]
    have h1 : ‖Complex.exp (((-2 * Real.pi * ⟪v, ξ⟫ : ℝ) : ℂ) * I) -
        Complex.exp (((-2 * Real.pi * ⟪v, η⟫ : ℝ) : ℂ) * I)‖ ≤ 2 * Real.pi * R * ‖ξ - η‖ := by
      have hfac : Complex.exp (((-2 * Real.pi * ⟪v, ξ⟫ : ℝ) : ℂ) * I) -
          Complex.exp (((-2 * Real.pi * ⟪v, η⟫ : ℝ) : ℂ) * I) =
          Complex.exp (((-2 * Real.pi * ⟪v, η⟫ : ℝ) : ℂ) * I) *
            (Complex.exp (I * ((-2 * Real.pi * ⟪v, ξ - η⟫ : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add, inner_sub_right]
        congr 2; push_cast; ring
      rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos Real.pi_pos]
      have := abs_real_inner_le_norm v (ξ - η)
      have h3 : ‖v‖ * ‖ξ - η‖ ≤ R * ‖ξ - η‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg _)
      nlinarith [Real.pi_pos]
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  · simp [hsupp v (not_le.mp hv)]

theorem continuous_fourier_R2 {f : R2 → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (continuous_inner (𝕜 := ℝ)) hf

theorem norm_fourier_le_dist_sphere {s : R2 → ℂ} (hs : Integrable s) {R : ℝ}
    (hsupp : ∀ y : R2, R < ‖y‖ → s y = 0) {κ : ℝ} (hκ : 0 < κ)
    (hff : ∀ ω : R2, ‖ω‖ = 1 → 𝓕 s (κ • ω) = 0) (ξ : R2) :
    ‖𝓕 s ξ‖ ≤ 2 * Real.pi * R * (∫ v, ‖s v‖) * |‖ξ‖ - κ| := by
  obtain ⟨ω, hω, hdist⟩ : ∃ ω : R2, ‖ω‖ = 1 ∧ ‖ξ - κ • ω‖ = |‖ξ‖ - κ| := by
    by_cases hξ : ξ = 0
    · have h1 : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : R2)‖ = 1 := by simp
      refine ⟨EuclideanSpace.single 0 1, h1, ?_⟩
      rw [hξ, zero_sub, norm_neg, norm_smul, h1, mul_one,
        norm_zero, zero_sub, abs_neg, Real.norm_of_nonneg hκ.le, abs_of_pos hκ]
    · have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      refine ⟨‖ξ‖⁻¹ • ξ, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'], ?_⟩
      rw [smul_smul, show ξ - (κ * ‖ξ‖⁻¹) • ξ = (1 - κ * ‖ξ‖⁻¹) • ξ by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs, ← abs_of_pos hn, ← abs_mul, abs_of_pos hn]
      congr 1
      field_simp
  have := norm_fourier_sub_le hs hsupp ξ (κ • ω)
  rwa [hff ω hω, sub_zero, hdist] at this

/-- The dominating function for the limiting-absorption limit on the Fourier side. -/
noncomputable def domBound (s : R2 → ℂ) (R κ : ℝ) (ξ : R2) : ℝ :=
  (Metric.closedBall (0 : R2) (2 * κ)).indicator
      (fun _ => 2 * Real.pi * R * (∫ v, ‖s v‖) / (2 * Real.pi ^ 2 * κ)) ξ +
    2 / (3 * Real.pi ^ 2) * (1 + 1 / (4 * κ ^ 2)) * (‖𝓕 s ξ‖ * (1 + ‖ξ‖ ^ 2)⁻¹)

theorem domBound_nonneg (s : R2 → ℂ) {R κ : ℝ} (hR : 0 ≤ R) (hκ : 0 < κ) (ξ : R2) :
    0 ≤ domBound s R κ ξ := by
  unfold domBound
  have hNs : 0 ≤ ∫ v, ‖s v‖ := integral_nonneg fun _ => norm_nonneg _
  refine add_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _) (by positivity)

theorem norm_div_den_le_domBound {s : R2 → ℂ} (hs : Integrable s) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ y : R2, R < ‖y‖ → s y = 0) {κ : ℝ} (hκ : 0 < κ)
    (hff : ∀ ω : R2, ‖ω‖ = 1 → 𝓕 s (κ • ω) = 0) (γ : ℝ) (ξ : R2) :
    ‖𝓕 s ξ / ((((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) +
      ((γ : ℂ) - I * ((2 * Real.pi * κ : ℝ) : ℂ)) ^ 2)‖ ≤ domBound s R κ ξ := by
  set n : ℝ := ‖ξ‖ with hn_def
  have hn0 : 0 ≤ n := norm_nonneg _
  set D : ℂ := (((4 * Real.pi ^ 2 * n ^ 2 : ℝ)) : ℂ) +
      ((γ : ℂ) - I * ((2 * Real.pi * κ : ℝ) : ℂ)) ^ 2
  have hD := norm_den_ge n (2 * Real.pi * κ) γ
  have hq : 4 * Real.pi ^ 2 * n ^ 2 - (2 * Real.pi * κ) ^ 2 =
      4 * Real.pi ^ 2 * ((n - κ) * (n + κ)) := by ring
  rw [hq] at hD
  set Ns : ℝ := ∫ v, ‖s v‖
  have hNs : 0 ≤ Ns := integral_nonneg fun _ => norm_nonneg _
  have hpi : 0 < Real.pi := Real.pi_pos
  have hB := domBound_nonneg s hR hκ ξ
  rw [norm_div]
  by_cases hnk : n ≤ 2 * κ
  · have hind : domBound s R κ ξ ≥ 2 * Real.pi * R * Ns / (2 * Real.pi ^ 2 * κ) := by
      unfold domBound
      rw [Set.indicator_of_mem (by rw [Metric.mem_closedBall, dist_zero_right]; exact hnk)]
      have : 0 ≤ 2 / (3 * Real.pi ^ 2) * (1 + 1 / (4 * κ ^ 2)) * (‖𝓕 s ξ‖ * (1 + ‖ξ‖ ^ 2)⁻¹) := by
        positivity
      linarith
    by_cases hnκ : n = κ
    · have h0 : 𝓕 s ξ = 0 := by
        have := norm_fourier_le_dist_sphere hs hsupp hκ hff ξ
        rw [← hn_def, hnκ, sub_self, abs_zero, mul_zero] at this
        exact norm_le_zero_iff.mp this
      rw [h0, norm_zero, zero_div]; exact hB
    · have hd : 0 < |n - κ| := abs_pos.mpr (sub_ne_zero.mpr hnκ)
      have hD' : 2 * Real.pi ^ 2 * κ * |n - κ| ≤ ‖D‖ := by
        refine le_trans ?_ hD
        rw [abs_mul (4 * Real.pi ^ 2) ((n - κ) * (n + κ)), abs_mul (n - κ) (n + κ),
          abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi ^ 2),
          abs_of_pos (by linarith : 0 < n + κ)]
        have hP : 0 ≤ Real.pi ^ 2 * |n - κ| := by positivity
        nlinarith [mul_nonneg hP hn0]
      have hDpos : 0 < ‖D‖ := lt_of_lt_of_le (by positivity) hD'
      have hS := norm_fourier_le_dist_sphere hs hsupp hκ hff ξ
      refine le_trans ?_ hind
      rw [div_le_div_iff₀ hDpos (by positivity)]
      calc ‖𝓕 s ξ‖ * (2 * Real.pi ^ 2 * κ)
          ≤ 2 * Real.pi * R * Ns * |n - κ| * (2 * Real.pi ^ 2 * κ) :=
            mul_le_mul_of_nonneg_right hS (by positivity)
        _ = 2 * Real.pi * R * Ns * (2 * Real.pi ^ 2 * κ * |n - κ|) := by ring
        _ ≤ 2 * Real.pi * R * Ns * ‖D‖ := mul_le_mul_of_nonneg_left hD' (by positivity)
  · have hnk' : 2 * κ < n := not_le.mp hnk
    have hsec : domBound s R κ ξ ≥
        2 / (3 * Real.pi ^ 2) * (1 + 1 / (4 * κ ^ 2)) * (‖𝓕 s ξ‖ * (1 + n ^ 2)⁻¹) := by
      unfold domBound
      have : 0 ≤ (Metric.closedBall (0 : R2) (2 * κ)).indicator
          (fun _ => 2 * Real.pi * R * Ns / (2 * Real.pi ^ 2 * κ)) ξ :=
        Set.indicator_nonneg (fun _ _ => by positivity) _
      linarith
    have hnpos : 0 < n := by linarith
    have h4 : 4 * κ ^ 2 ≤ n ^ 2 := by nlinarith
    have hD' : 3 / 2 * Real.pi ^ 2 * n ^ 2 ≤ ‖D‖ := by
      refine le_trans ?_ hD
      have hprod : 0 ≤ (n - κ) * (n + κ) := mul_nonneg (by linarith) (by linarith)
      rw [abs_of_nonneg (by positivity : 0 ≤ 4 * Real.pi ^ 2 * ((n - κ) * (n + κ)))]
      nlinarith [mul_nonneg (sq_nonneg Real.pi) (sub_nonneg.mpr h4)]
    have hDpos : 0 < ‖D‖ := lt_of_lt_of_le (by positivity) hD'
    refine le_trans ?_ hsec
    have h1n : 1 + n ^ 2 ≤ (1 + 1 / (4 * κ ^ 2)) * n ^ 2 := by
      have : 1 ≤ n ^ 2 / (4 * κ ^ 2) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have e : (1 + 1 / (4 * κ ^ 2)) * n ^ 2 = n ^ 2 + n ^ 2 / (4 * κ ^ 2) := by ring
      linarith
    rw [div_le_iff₀ hDpos]
    have hF := norm_nonneg (𝓕 s ξ)
    have hpos1 : 0 < 1 + n ^ 2 := by positivity
    calc ‖𝓕 s ξ‖ = 2 / (3 * Real.pi ^ 2) * (1 + 1 / (4 * κ ^ 2)) * (‖𝓕 s ξ‖ * (1 + n ^ 2)⁻¹) *
          ((1 + n ^ 2) / ((1 + 1 / (4 * κ ^ 2)) * (2 / (3 * Real.pi ^ 2)))) := by
          field_simp
      _ ≤ 2 / (3 * Real.pi ^ 2) * (1 + 1 / (4 * κ ^ 2)) * (‖𝓕 s ξ‖ * (1 + n ^ 2)⁻¹) * ‖D‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_iff₀ (by positivity)]
          have hc : 0 ≤ 1 + 1 / (4 * κ ^ 2) := by positivity
          calc 1 + n ^ 2 ≤ (1 + 1 / (4 * κ ^ 2)) * n ^ 2 := h1n
            _ = (1 + 1 / (4 * κ ^ 2)) * (2 / (3 * Real.pi ^ 2)) *
                (3 / 2 * Real.pi ^ 2 * n ^ 2) := by
                field_simp
            _ ≤ (1 + 1 / (4 * κ ^ 2)) * (2 / (3 * Real.pi ^ 2)) * ‖D‖ :=
                mul_le_mul_of_nonneg_left hD' (by positivity)
            _ = ‖D‖ * ((1 + 1 / (4 * κ ^ 2)) * (2 / (3 * Real.pi ^ 2))) := by ring

theorem integrable_domBound {s : R2 → ℂ} (hs : Integrable s) (hs2 : MemLp s 2) (R : ℝ)
    (κ : ℝ) : Integrable (domBound s R κ) := by
  unfold domBound
  refine Integrable.add ?_ ?_
  · refine (integrableOn_const ?_ (by simp)).integrable_indicator measurableSet_closedBall
    exact (measure_closedBall_lt_top).ne
  · refine Integrable.const_mul ?_ _
    have hF2 : MemLp (𝓕 s) 2 volume :=
      (Lp.memLp (𝓕 (hs2.toLp s) : Lp ℂ 2 (volume : Measure R2))).ae_eq
        (fourier_ae_eq_L2_R2 hs hs2).symm
    have hw_meas : AEStronglyMeasurable (fun ξ : R2 => (1 + ‖ξ‖ ^ 2)⁻¹) volume :=
      (Continuous.inv₀ (by fun_prop) (fun ξ => by positivity) :
        Continuous fun ξ : R2 => (1 + ‖ξ‖ ^ 2)⁻¹).aestronglyMeasurable
    have hw : MemLp (fun ξ : R2 => (1 + ‖ξ‖ ^ 2)⁻¹) 2 volume := by
      rw [memLp_two_iff_integrable_sq hw_meas]
      have hfin : ((Module.finrank ℝ R2 : ℕ) : ℝ) < 4 := by simp; norm_num
      refine ((integrable_one_add_norm (μ := (volume : Measure R2)) hfin).const_mul 4).mono'
        (hw_meas.pow 2) (Eventually.of_forall fun ξ => ?_)
      have hn := norm_nonneg ξ
      have h2 : (1 + ‖ξ‖) ^ 2 ≤ 2 * (1 + ‖ξ‖ ^ 2) := by nlinarith [sq_nonneg (‖ξ‖ - 1)]
      have h4 : (1 + ‖ξ‖) ^ 4 ≤ 4 * (1 + ‖ξ‖ ^ 2) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (1 + ‖ξ‖) ^ 2) h2 2
        nlinarith [this]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg (by positivity),
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow, ← div_eq_mul_inv,
        ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      linarith
    have := hF2.norm.integrable_mul hw
    exact this

/-! ### Step 4: limiting absorption on the physical side -/

/-- `x ↦ G_α(x)` is continuous away from the origin for `Re α > 0`. -/
theorem continuousAt_dampedGreen2D_of_ne {α : ℂ} (hα : 0 < α.re) {z : R2} (hz : z ≠ 0) :
    ContinuousAt (dampedGreen2D α) z := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hα0 : α ≠ 0 := fun h => by rw [h, zero_re] at hα; exact lt_irrefl _ hα
  have hz0 : I * α * (‖z‖ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero I_ne_zero hα0) (by exact_mod_cast hr.ne')
  have hH : ContinuousAt (fun y : R2 => hankelInt (I * α * ‖y‖)) z := by
    have hc := continuousWithinAt_hankelInt hz0
      (by rw [im_I_mul_mul]; exact mul_nonneg hα.le (norm_nonneg _))
    have hmaps : Set.MapsTo (fun y : R2 => I * α * (‖y‖ : ℂ)) Set.univ {w : ℂ | 0 ≤ w.im} :=
      fun y _ => by
        change 0 ≤ (I * α * (‖y‖ : ℂ)).im
        rw [im_I_mul_mul]; exact mul_nonneg hα.le (norm_nonneg _)
    have hg : ContinuousAt (fun y : R2 => I * α * (‖y‖ : ℂ)) z := by fun_prop
    exact (ContinuousWithinAt.comp (g := hankelInt) (f := fun y : R2 => I * α * (‖y‖ : ℂ)) hc
      hg.continuousWithinAt hmaps).continuousAt Filter.univ_mem
  have hslit : 2 * α * (‖z‖ : ℂ) ∈ Complex.slitPlane := by
    have hre : (2 * α * (‖z‖ : ℂ)).re = 2 * α.re * ‖z‖ := by simp [Complex.mul_re]
    left; rw [hre]; positivity
  unfold dampedGreen2D
  refine ContinuousAt.div_const (ContinuousAt.mul (ContinuousAt.mul (by fun_prop) ?_) hH) _
  exact ContinuousAt.cpow (by fun_prop) continuousAt_const hslit

theorem norm_dampedGreen2D_mul_source_le {s : R2 → ℂ} {R : ℝ}
    (hsupp : ∀ y : R2, R < ‖y‖ → s y = 0) {k : ℝ} (hk : 0 < k) {γ : ℝ} (hγ : 0 ≤ γ) {x : R2}
    {δ : ℝ} (hδ : 0 < δ) (hx : R + δ ≤ ‖x‖) (t : R2) :
    ‖dampedGreen2D ((γ : ℂ) - I * k) (x - t) * s t‖ ≤
      (2 * k * δ) ^ (-(1 / 2 : ℝ)) * Real.sqrt Real.pi / (2 * Real.pi) * ‖s t‖ := by
  by_cases ht : ‖t‖ ≤ R
  · rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine norm_dampedGreen2D_le_of_le (by simpa using hγ) hk (norm_sub_I_mul_ge hk γ) hδ ?_
    have := norm_sub_norm_le x t
    linarith
  · simp [hsupp t (not_le.mp ht)]

/-- The damped potential is the Fourier integral with denominator `4π²|ξ|² + α²`,
`α = γ - 2πiκ`, at every exterior point. -/
theorem damped_potential2D_eq_fourier {s : R2 → ℂ} (hs : Integrable s) (hs2 : MemLp s 2) {R : ℝ}
    (hR : 0 ≤ R) (hsupp : ∀ y : R2, R < ‖y‖ → s y = 0) {κ : ℝ} (hκ : 0 < κ)
    (hff : ∀ ω : R2, ‖ω‖ = 1 → 𝓕 s (κ • ω) = 0) {γ : ℝ} (hγ : 0 < γ) {x : R2}
    (hx : R < ‖x‖) :
    ∫ y, dampedGreen2D ((γ : ℂ) - I * ((2 * Real.pi * κ : ℝ) : ℂ)) (x - y) * s y =
      ∫ ξ, Complex.exp (((2 * Real.pi * ⟪ξ, x⟫ : ℝ) : ℂ) * I) *
        (𝓕 s ξ / ((((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) +
          ((γ : ℂ) - I * ((2 * Real.pi * κ : ℝ) : ℂ)) ^ 2)) := by
  set k : ℝ := 2 * Real.pi * κ with hk_def
  have hk : 0 < k := by positivity
  set α : ℂ := (γ : ℂ) - I * (k : ℂ) with hα_def
  have hα : 0 < α.re := by simpa [hα_def] using hγ
  have hG1 := integrable_dampedGreen2D hα
  set f : R2 → ℂ := convolution s (dampedGreen2D α) (ContinuousLinearMap.mul ℂ ℂ) volume
    with hf_def
  have hfx : ∀ x', f x' = ∫ t, s t * dampedGreen2D α (x' - t) := fun x' => by
    rw [hf_def, convolution_def]; rfl
  have hf1 : Integrable f := hs.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hG1
  have hFf : ∀ ξ, 𝓕 f ξ = 𝓕 s ξ / ((((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) + α ^ 2) := by
    intro ξ
    rw [hf_def, Real.fourier_mul_convolution_eq hs hG1, fourier_dampedGreen2D hα, div_eq_mul_inv]
  have hFf1 : Integrable (𝓕 f) := by
    refine (integrable_domBound hs hs2 R κ).mono' (continuous_fourier_R2 hf1).aestronglyMeasurable
      (ae_of_all _ fun ξ => ?_)
    rw [hFf]; exact norm_div_den_le_domBound hs hR hsupp hκ hff γ ξ
  have hcont : ContinuousAt f x := by
    have hfeq : f = fun x' => ∫ t, s t * dampedGreen2D α (x' - t) := funext hfx
    rw [hfeq]
    set δ : ℝ := (‖x‖ - R) / 2 with hδ_def
    have hδ : 0 < δ := by rw [hδ_def]; linarith
    refine continuousAt_of_dominated
      (bound := fun t => (2 * k * δ) ^ (-(1 / 2 : ℝ)) * Real.sqrt Real.pi / (2 * Real.pi) * ‖s t‖)
      ?_ ?_ (hs.norm.const_mul _) ?_
    · exact Eventually.of_forall fun x' => hs.aestronglyMeasurable.mul
        ((measurable_dampedGreen2D α).comp
          (measurable_const.sub measurable_id)).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds x hδ] with x' hx'
      refine ae_of_all _ fun t => ?_
      rw [mul_comm]
      refine norm_dampedGreen2D_mul_source_le hsupp hk hγ.le hδ ?_ t
      have := norm_sub_norm_le x x'
      rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hx'
      linarith
    · refine ae_of_all _ fun t => ?_
      by_cases hst : s t = 0
      · simp only [hst, zero_mul]; exact continuousAt_const
      · have ht : ‖t‖ ≤ R := by
          by_contra h; exact hst (hsupp t (not_le.mp h))
        have hxt : x - t ≠ 0 := by
          intro h0
          have : ‖x‖ = ‖t‖ := by rw [sub_eq_zero.mp h0]
          linarith
        change ContinuousAt (fun x' => s t * dampedGreen2D α (x' - t)) x
        have hc : ContinuousAt (fun x' : R2 => dampedGreen2D α (x' - t)) x :=
          ContinuousAt.comp (f := fun x' : R2 => x' - t) (g := dampedGreen2D α)
            (continuousAt_dampedGreen2D_of_ne hα hxt) (by fun_prop)
        exact continuousAt_const.mul hc
  have hinv := hf1.fourierInv_fourier_eq hFf1 hcont
  have hL : (∫ y, dampedGreen2D α (x - y) * s y) = f x := by
    rw [hfx]; exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)
  rw [hL, ← hinv, Real.fourierInv_eq']
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [smul_eq_mul]
  rw [hFf]

theorem tendsto_fourier_side {s : R2 → ℂ} (hs : Integrable s) (hs2 : MemLp s 2) {R : ℝ}
    (hR : 0 ≤ R) (hsupp : ∀ y : R2, R < ‖y‖ → s y = 0) {κ : ℝ} (hκ : 0 < κ)
    (hff : ∀ ω : R2, ‖ω‖ = 1 → 𝓕 s (κ • ω) = 0) (x : R2) :
    Tendsto (fun γ : ℝ => ∫ ξ, Complex.exp (((2 * Real.pi * ⟪ξ, x⟫ : ℝ) : ℂ) * I) *
        (𝓕 s ξ / ((((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) +
          ((γ : ℂ) - I * ((2 * Real.pi * κ : ℝ) : ℂ)) ^ 2))) (𝓝[>] 0)
      (𝓝 (∫ ξ, Complex.exp (((2 * Real.pi * ⟪ξ, x⟫ : ℝ) : ℂ) * I) *
        (𝓕 s ξ / (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - 4 * Real.pi ^ 2 * κ ^ 2 : ℝ)) : ℂ)))) := by
  have hFc := continuous_fourier_R2 hs
  have hE : Continuous (fun ξ : R2 => Complex.exp (((2 * Real.pi * ⟪ξ, x⟫ : ℝ) : ℂ) * I)) :=
    Complex.continuous_exp.comp ((continuous_ofReal.comp
      (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
  refine tendsto_integral_filter_of_dominated_convergence (domBound s R κ) ?_ ?_
    (integrable_domBound hs hs2 R κ) ?_
  · refine Eventually.of_forall fun γ => ?_
    have hden : Continuous (fun ξ : R2 => (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) +
        ((γ : ℂ) - I * ((2 * Real.pi * κ : ℝ) : ℂ)) ^ 2) := by fun_prop
    exact (hE.measurable.mul (hFc.measurable.div hden.measurable)).aestronglyMeasurable
  · refine Eventually.of_forall fun γ => ae_of_all _ fun ξ => ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact norm_div_den_le_domBound hs hR hsupp hκ hff γ ξ
  · refine ae_of_all _ fun ξ => ?_
    by_cases hξ : ‖ξ‖ = κ
    · have h0 : 𝓕 s ξ = 0 := by
        have h1 : ‖κ⁻¹ • ξ‖ = 1 := by
          rw [norm_smul, norm_inv, Real.norm_of_nonneg hκ.le, hξ, inv_mul_cancel₀ hκ.ne']
        have := hff _ h1
        rwa [smul_smul, mul_inv_cancel₀ hκ.ne', one_smul] at this
      simp only [h0, zero_div, mul_zero]
      exact tendsto_const_nhds
    · have hne : (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) +
          (((0 : ℝ) : ℂ) - I * ((2 * Real.pi * κ : ℝ) : ℂ)) ^ 2 ≠ 0 := by
        have he : (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) +
            (((0 : ℝ) : ℂ) - I * ((2 * Real.pi * κ : ℝ) : ℂ)) ^ 2 =
            (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - 4 * Real.pi ^ 2 * κ ^ 2 : ℝ)) : ℂ) := by
          push_cast; ring_nf; rw [I_sq]; ring
        rw [he, ofReal_ne_zero]
        intro h
        have : (‖ξ‖ - κ) * (‖ξ‖ + κ) = 0 := by
          have hp : (4 * Real.pi ^ 2) ≠ 0 := by positivity
          have : 4 * Real.pi ^ 2 * ((‖ξ‖ - κ) * (‖ξ‖ + κ)) = 0 := by linear_combination h
          exact (mul_eq_zero.mp this).resolve_left hp
        rcases mul_eq_zero.mp this with h1 | h1
        · exact hξ (by linarith)
        · have := norm_nonneg ξ; linarith
      have hc : ContinuousAt (fun γ : ℝ => Complex.exp (((2 * Real.pi * ⟪ξ, x⟫ : ℝ) : ℂ) * I) *
          (𝓕 s ξ / ((((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) +
            ((γ : ℂ) - I * ((2 * Real.pi * κ : ℝ) : ℂ)) ^ 2))) 0 := by
        refine continuousAt_const.mul (continuousAt_const.div (by fun_prop) hne)
      have hv : Complex.exp (((2 * Real.pi * ⟪ξ, x⟫ : ℝ) : ℂ) * I) *
          (𝓕 s ξ / ((((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) +
            (((0 : ℝ) : ℂ) - I * ((2 * Real.pi * κ : ℝ) : ℂ)) ^ 2)) =
          Complex.exp (((2 * Real.pi * ⟪ξ, x⟫ : ℝ) : ℂ) * I) *
          (𝓕 s ξ / (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - 4 * Real.pi ^ 2 * κ ^ 2 : ℝ)) : ℂ)) := by
        congr 2; push_cast; ring_nf; rw [I_sq]; ring
      rw [← hv]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-! ### Assembly -/

/-- **Rellich's lemma for 2D volume potentials, Fourier normalisation.** If `𝓕 s` vanishes on
the circle of radius `κ`, the outgoing potential with `k = 2πκ` vanishes outside the ball. -/
theorem volumePotential2D_eq_zero_of_fourier_circle {s : R2 → ℂ} (hs : Integrable s)
    (hs2 : MemLp s 2) {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ y : R2, R < ‖y‖ → s y = 0) {κ : ℝ}
    (hκ : 0 < κ) (hff : ∀ ω : R2, ‖ω‖ = 1 → 𝓕 s (κ • ω) = 0) {x : R2} (hx : R < ‖x‖) :
    volumePotential2D (2 * Real.pi * κ) s x = 0 := by
  have h1 := tendsto_damped_volumePotential2D (by positivity : 0 < 2 * Real.pi * κ) hs hsupp hx
  have h2 := tendsto_fourier_side hs hs2 hR hsupp hκ hff x
  have heq : (fun γ : ℝ => ∫ y, dampedGreen2D ((γ : ℂ) - I * ((2 * Real.pi * κ : ℝ) : ℂ))
        (x - y) * s y) =ᶠ[𝓝[>] 0]
      (fun γ : ℝ => ∫ ξ, Complex.exp (((2 * Real.pi * ⟪ξ, x⟫ : ℝ) : ℂ) * I) *
        (𝓕 s ξ / ((((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) +
          ((γ : ℂ) - I * ((2 * Real.pi * κ : ℝ) : ℂ)) ^ 2))) := by
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    exact damped_potential2D_eq_fourier hs hs2 hR hsupp hκ hff hγ hx
  rw [tendsto_nhds_unique (h1.congr' heq) h2]
  exact integral_fourierInv_div_eq_zero hs hR hsupp hκ hff hx

theorem fourier_smul_eq_farField_integral2D (s : R2 → ℂ) (k : ℝ) (θ : R2) :
    𝓕 s ((k / (2 * Real.pi)) • θ) =
      ∫ y, Complex.exp (((-(k * ⟪θ, y⟫)) : ℝ) * I) * s y := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [smul_eq_mul]
  rw [real_inner_smul_right, real_inner_comm y θ]
  congr 4
  field_simp

theorem farFieldCoeff2D_ne_zero {k : ℝ} (hk : 0 < k) : farFieldCoeff2D k ≠ 0 := by
  unfold farFieldCoeff2D
  refine div_ne_zero (Complex.exp_ne_zero _) ?_
  exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 8 * Real.pi * k)).ne'

/-- **Rellich's lemma for 2D Helmholtz volume potentials.** Let `k > 0` and let
`s ∈ L¹ ∩ L²(ℝ²)` vanish outside `closedBall 0 R`. If the far field
`farField2D k s θ = e^{iπ/4}/√(8πk) ∫ e^{-ik⟨θ,y⟩} s(y) dy` vanishes for every `θ ∈ S¹`, then the
outgoing volume potential `u(x) = ∫ Φ_k(x - y) s(y) dy` vanishes at every `x` with `‖x‖ > R`. -/
theorem rellich_volumePotential2D {k : ℝ} (hk : 0 < k) {s : R2 → ℂ} (hs : Integrable s)
    (hs2 : MemLp s 2) {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ y : R2, R < ‖y‖ → s y = 0)
    (hff : ∀ θ : R2, ‖θ‖ = 1 → farField2D k s θ = 0) {x : R2} (hx : R < ‖x‖) :
    volumePotential2D k s x = 0 := by
  have hκ : 0 < k / (2 * Real.pi) := by positivity
  have hc := farFieldCoeff2D_ne_zero hk
  have h := volumePotential2D_eq_zero_of_fourier_circle hs hs2 hR hsupp hκ
    (fun θ hθ => by
      rw [fourier_smul_eq_farField_integral2D s k θ]
      exact (mul_eq_zero.mp (hff θ hθ)).resolve_left hc) hx
  rwa [show 2 * Real.pi * (k / (2 * Real.pi)) = k by field_simp] at h

end MathlibExt.Analysis.Scattering.RellichVolumePotential2D
