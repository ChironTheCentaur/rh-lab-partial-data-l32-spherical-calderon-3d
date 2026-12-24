/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND
public import MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography

/-!
# Rellich's Lemma for 3D Helmholtz Volume Potentials

A radiating Helmholtz field in `ℝ³` produced by a compactly supported source, i.e. the volume
potential `u(x) = ∫ G_k(x - y) s(y) dy` with `G_k(z) = exp(i k |z|) / (4π |z|)`, whose far-field
pattern `ω ↦ ∫ exp(-i k ⟪y, ω⟫) s(y) dy` vanishes on the unit sphere, vanishes identically
outside every ball containing the support of `s`.

## Main results

* `rellich_volumePotential3D`: for `k > 0`, `s ∈ L¹ ∩ L²(ℝ³)` vanishing outside `closedBall 0 R`,
  a zero far field on `S²` gives `∫ G_k(x - y) s(y) dy = 0` for every `‖x‖ > R`.
* `helmholtzVolumeRaw_eq_zero_of_farField_eq_zero`: the same for the scattered field
  `helmholtzVolumeRaw k η u` of `MultiAngleFarFieldTomography`, with `η ∈ L²(X)`, `u ∈ L^∞(X)`,
  `X ⊆ closedBall 0 R`, whose amplitude `farFieldAmplitude3D k η u` vanishes on `S²`.
* `volumePotential_eq_zero_of_fourier_sphere`: the Fourier-side form: if `𝓕 s` vanishes on the
  sphere of radius `κ = k / 2π`, the potential vanishes outside the ball.

## Route (no spherical harmonics)

1. `integral_exp_eq_zero_of_sq_eq`: the parametric integral `∫ exp(-2πi⟪y, ζ⟫) s(y) dy` is entire
   in complex directions; vanishing on the real sphere `‖ξ‖ = κ` forces vanishing on the complex
   quadric `ζ · ζ = κ²` (identity theorem along entire slices).
2. `integral_eq_integral_add_mul_I_of_decay`, `fiber_integral_eq_zero`: on each line
   `t ↦ (ρ/κ) p + t e` the integrand `exp(2πirt) 𝓕 s / (4π²(ρ² + t²) - 4π²κ²)` has removable
   singularities at the complex zeros of the denominator (step 1), so a horizontal contour shift
   to `Im t → +∞` shows the line integral is zero for `r > R`.
3. `integral_fourierInv_div_eq_zero`: rotation (`exists_orthonormalBasis_two_eq`) and Fubini turn
   step 2 into `∫ exp(2πi⟪ξ, x⟫) 𝓕 s(ξ) / (4π²‖ξ‖² - 4π²κ²) dξ = 0` for `‖x‖ > R`.
4. Limiting absorption: for `γ > 0` the damped field `s ⋆ G_{α}` with `α = γ - i k` equals the
   Fourier integral with denominator `4π²‖ξ‖² + α²` (`damped_potential_eq_fourier`, from
   `fourier_dampedGreen3D` and Fourier inversion). As `γ → 0⁺` the physical side tends to the
   volume potential (`tendsto_damped_potential`) and the Fourier side, dominated by
   `domBound` (Lipschitz bound of `𝓕 s` near the sphere, where `𝓕 s` vanishes; `L² · L²` far
   away), tends to the integral of step 3 (`tendsto_fourier_side`).

## Scope

The radiating fields covered are volume potentials of `L¹ ∩ L²` sources with bounded support,
which is how every scattered field of the Lippmann-Schwinger setting on `main` is defined. A
radiating solution given only through the Sommerfeld condition is not covered: that needs the
Green representation formula, which is not formalised here.
-/

set_option autoImplicit false

@[expose] public section

open scoped RealInnerProductSpace FourierTransform
open MeasureTheory Complex Filter Topology
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence

namespace MathlibExt.Analysis.Scattering.RellichVolumePotential3DND

theorem norm_exp_le_exp_norm' (w : ℂ) : ‖Complex.exp w‖ ≤ Real.exp ‖w‖ := by
  rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (abs_re_le_norm w))

theorem differentiable_integral_exp_mul {s : R3 → ℂ} (hs : Integrable s) {R : ℝ}
    (hsupp : ∀ y : R3, R < ‖y‖ → s y = 0) (p q : R3) {g₁ g₂ : ℂ → ℂ}
    (hg₁ : Differentiable ℂ g₁) (hg₂ : Differentiable ℂ g₂) :
    Differentiable ℂ (fun z =>
      ∫ y, Complex.exp (g₁ z * (⟪y, p⟫ : ℂ) + g₂ z * (⟪y, q⟫ : ℂ)) * s y) := by
  intro z₀
  set R' : ℝ := max R 0
  have hsupp' : ∀ y : R3, R' < ‖y‖ → s y = 0 := fun y hy =>
    hsupp y (lt_of_le_of_lt (le_max_left _ _) hy)
  have hK : IsCompact (Metric.closedBall z₀ 1) := isCompact_closedBall _ _
  have hc1 := hg₁.continuous.norm.add hg₂.continuous.norm
  have hd₁ : Continuous (deriv g₁) := (hg₁.contDiff (n := ⊤)).continuous_deriv (by simp)
  have hd₂ : Continuous (deriv g₂) := (hg₂.contDiff (n := ⊤)).continuous_deriv (by simp)
  have hc2 := hd₁.norm.add hd₂.norm
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨B₂, hB₂⟩ := hK.exists_bound_of_continuousOn hc2.continuousOn
  set P : ℝ := ‖p‖ + ‖q‖
  set F : ℂ → R3 → ℂ := fun z y => Complex.exp (g₁ z * (⟪y, p⟫ : ℂ) + g₂ z * (⟪y, q⟫ : ℂ)) * s y
  set F' : ℂ → R3 → ℂ := fun z y => Complex.exp (g₁ z * (⟪y, p⟫ : ℂ) + g₂ z * (⟪y, q⟫ : ℂ)) *
    (deriv g₁ z * (⟪y, p⟫ : ℂ) + deriv g₂ z * (⟪y, q⟫ : ℂ)) * s y
  set bound : R3 → ℝ := fun y => Real.exp (|B₁| * R' * P) * (|B₂| * R' * P) * ‖s y‖
  have hlin : ∀ (a b : ℂ) (y : R3), ‖y‖ ≤ R' →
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
  have hbound : ∀ᵐ y ∂(volume : Measure R3), ∀ z ∈ Metric.ball z₀ 1, ‖F' z y‖ ≤ bound y := by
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
  have hderiv : ∀ᵐ y ∂(volume : Measure R3), ∀ z ∈ Metric.ball z₀ 1,
      HasDerivAt (fun w => F w y) (F' z y) z := by
    refine Eventually.of_forall fun y z _ => ?_
    have h1 := ((hg₁ z).hasDerivAt.mul_const (⟪y, p⟫ : ℂ)).add
      ((hg₂ z).hasDerivAt.mul_const (⟪y, q⟫ : ℂ))
    exact (h1.cexp).mul_const (s y)
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall hmeas) hFint hF'meas hbound hbint hderiv
  exact this.2.differentiableAt
theorem fourier_eq_integral_exp (s : R3 → ℂ) (a e : R3) (c d : ℝ) :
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
theorem integral_exp_eq_zero_of_sq_eq {s : R3 → ℂ} (hs : Integrable s) {R : ℝ}
    (hsupp : ∀ y : R3, R < ‖y‖ → s y = 0) {κ : ℝ} (hκ : 0 < κ)
    (hff : ∀ ω : R3, ‖ω‖ = 1 → 𝓕 s (κ • ω) = 0) {p e : R3} (hpe : ⟪p, e⟫ = 0)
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
theorem norm_integral_exp_le {s : R3 → ℂ} (hs : Integrable s) {R : ℝ}
    (hsupp : ∀ y : R3, R < ‖y‖ → s y = 0) (a e : R3) (he : ‖e‖ = 1) (z : ℂ) :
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

theorem fiber_integral_eq_zero {s : R3 → ℂ} (hs : Integrable s) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ y : R3, R < ‖y‖ → s y = 0) {κ : ℝ} (hκ : 0 < κ)
    (hff : ∀ ω : R3, ‖ω‖ = 1 → 𝓕 s (κ • ω) = 0) {p e : R3} (hpe : ⟪p, e⟫ = 0)
    (hp : ‖p‖ = κ) (he : ‖e‖ = 1) {ρ : ℝ} (hρ : ρ ^ 2 ≠ κ ^ 2) {r : ℝ} (hr : R < r) :
    ∫ t : ℝ, Complex.exp (((2 * Real.pi * r * t : ℝ) : ℂ) * I) *
      (𝓕 s ((ρ / κ) • p + t • e) /
        (((4 * Real.pi ^ 2 * (ρ ^ 2 + t ^ 2) - 4 * Real.pi ^ 2 * κ ^ 2 : ℝ)) : ℂ)) = 0 := by
  set c : ℝ := κ ^ 2 - ρ ^ 2 with hc_def
  have hc : c ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ)
  set a : R3 := (ρ / κ) • p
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

theorem exists_orthonormalBasis_two_eq {e : R3} (he : ‖e‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ R3, b 2 = e := by
  have hon : Orthonormal ℝ (({2} : Set (Fin 3)).domRestrict (fun _ : Fin 3 => e)) := by
    refine ⟨fun i => he, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, hb 2 rfl⟩

theorem sphere_coord_null (κ : ℝ) :
    (volume : Measure (Fin 2 → ℝ)) {c : Fin 2 → ℝ | c 0 ^ 2 + c 1 ^ 2 = κ ^ 2} = 0 := by
  refine measure_mono_null
    (t := (WithLp.toLp 2) ⁻¹' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) |κ|)
    ?_ ?_
  · intro c hc
    simp only [Set.mem_ofPred_eq] at hc
    simp only [Set.mem_preimage, mem_sphere_iff_norm, sub_zero, EuclideanSpace.norm_eq,
      Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [hc, Real.sqrt_sq_eq_abs]
  · rw [(PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
      (Metric.isClosed_sphere.measurableSet.nullMeasurableSet)]
    exact Measure.addHaar_sphere _ _ _

theorem integral_fourierInv_div_eq_zero {s : R3 → ℂ} (hs : Integrable s) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ y : R3, R < ‖y‖ → s y = 0) {κ : ℝ} (hκ : 0 < κ)
    (hff : ∀ ω : R3, ‖ω‖ = 1 → 𝓕 s (κ • ω) = 0) {x : R3} (hx : R < ‖x‖) :
    ∫ ξ : R3, Complex.exp (((2 * Real.pi * ⟪ξ, x⟫ : ℝ) : ℂ) * I) *
      (𝓕 s ξ / (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - 4 * Real.pi ^ 2 * κ ^ 2 : ℝ)) : ℂ)) = 0 := by
  set r : ℝ := ‖x‖
  have hr0 : 0 < r := lt_of_le_of_lt hR hx
  set e : R3 := r⁻¹ • x
  have he : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr0.le]; exact inv_mul_cancel₀ hr0.ne'
  have hxe : x = r • e := by simp only [e, smul_smul]; field_simp; simp
  clear_value e
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_two_eq he
  set G : R3 → ℂ := fun ξ => Complex.exp (((2 * Real.pi * ⟪ξ, x⟫ : ℝ) : ℂ) * I) *
      (𝓕 s ξ / (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - 4 * Real.pi ^ 2 * κ ^ 2 : ℝ)) : ℂ)) with hG
  set E : ℝ × (Fin 2 → ℝ) ≃ᵐ R3 :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm.trans
      ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).trans b.repr.symm.toMeasurableEquiv)
  have hE : MeasurePreserving E (volume.prod volume) volume := by
    have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ)) 2).symm
    have h2 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) volume volume :=
      PiLp.volume_preserving_toLp (Fin 3)
    have h3 : MeasurePreserving b.repr.symm.toMeasurableEquiv volume volume :=
      b.repr.symm.measurePreserving
    exact h1.trans (h2.trans h3)
  have hEapply : ∀ (t : ℝ) (c : Fin 2 → ℝ), E (t, c) = (c 0 • b 0 + c 1 • b 1) + t • e := by
    intro t c
    simp only [E, MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
      LinearIsometryEquiv.coe_toMeasurableEquiv, MeasurableEquiv.toLp_apply]
    rw [← b.sum_repr_symm, Fin.sum_univ_three, hb]
    simp [Fin.insertNth]
    rfl
  have ho := b.orthonormal
  have hb0e : ⟪b 0, e⟫ = 0 := by rw [← hb]; exact ho.2 (show (0 : Fin 3) ≠ 2 by decide)
  have hb1e : ⟪b 1, e⟫ = 0 := by rw [← hb]; exact ho.2 (show (1 : Fin 3) ≠ 2 by decide)
  have hb01 : ⟪b 0, b 1⟫ = 0 := ho.2 (show (0 : Fin 3) ≠ 1 by decide)
  have hb0 : ‖b 0‖ = 1 := ho.1 0
  have hb1 : ‖b 1‖ = 1 := ho.1 1
  rw [← hE.integral_comp' G]
  by_cases hint : Integrable (fun q => G (E q)) (volume.prod volume)
  swap
  · exact integral_undef hint
  rw [integral_prod_symm _ hint]
  refine (integral_congr_ae ?_).trans (integral_zero _ ℂ)
  refine measure_mono_null ?_ (sphere_coord_null κ)
  intro c hc
  simp only [Set.mem_ofPred_eq] at hc ⊢
  by_contra hne
  apply hc
  set a : R3 := c 0 • b 0 + c 1 • b 1 with ha
  set ρ : ℝ := Real.sqrt (c 0 ^ 2 + c 1 ^ 2)
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ2 : ρ ^ 2 = c 0 ^ 2 + c 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hae : ⟪a, e⟫ = 0 := by
    rw [ha, inner_add_left, real_inner_smul_left, real_inner_smul_left, hb0e, hb1e]; ring
  have hanorm : ‖a‖ ^ 2 = ρ ^ 2 := by
    rw [hρ2, ha, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, hb01, hb0, hb1, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs]
    ring
  obtain ⟨p, hpe, hpn, hap⟩ : ∃ p : R3, ⟪p, e⟫ = 0 ∧ ‖p‖ = κ ∧ (ρ / κ) • p = a := by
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
    ring
  simp only [G]
  rw [hEapply]
  change Complex.exp (((2 * Real.pi * ⟪a + t • e, x⟫ : ℝ) : ℂ) * I) *
      (𝓕 s (a + t • e) /
        (((4 * Real.pi ^ 2 * ‖a + t • e‖ ^ 2 - 4 * Real.pi ^ 2 * κ ^ 2 : ℝ)) : ℂ)) = _
  rw [hin, hn2, hap, ← mul_assoc]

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

theorem norm_fourier_sub_le {s : R3 → ℂ} (hs : Integrable s) {R : ℝ}
    (hsupp : ∀ y : R3, R < ‖y‖ → s y = 0) (ξ η : R3) :
    ‖𝓕 s ξ - 𝓕 s η‖ ≤ 2 * Real.pi * R * (∫ v, ‖s v‖) * ‖ξ - η‖ := by
  have hint : ∀ w : R3,
      Integrable (fun v => Complex.exp (((-2 * Real.pi * ⟪v, w⟫ : ℝ) : ℂ) * I) • s v) := by
    intro w
    refine hs.norm.mono' ?_ (Eventually.of_forall fun v => ?_)
    · have hc : Continuous (fun v : R3 => Complex.exp (((-2 * Real.pi * ⟪v, w⟫ : ℝ) : ℂ) * I)) :=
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

theorem continuous_fourier_R3 {f : R3 → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (continuous_inner (𝕜 := ℝ)) hf

theorem norm_fourier_le_dist_sphere {s : R3 → ℂ} (hs : Integrable s) {R : ℝ}
    (hsupp : ∀ y : R3, R < ‖y‖ → s y = 0) {κ : ℝ} (hκ : 0 < κ)
    (hff : ∀ ω : R3, ‖ω‖ = 1 → 𝓕 s (κ • ω) = 0) (ξ : R3) :
    ‖𝓕 s ξ‖ ≤ 2 * Real.pi * R * (∫ v, ‖s v‖) * |‖ξ‖ - κ| := by
  obtain ⟨ω, hω, hdist⟩ : ∃ ω : R3, ‖ω‖ = 1 ∧ ‖ξ - κ • ω‖ = |‖ξ‖ - κ| := by
    by_cases hξ : ξ = 0
    · have h1 : ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : R3)‖ = 1 := by simp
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
noncomputable def domBound (s : R3 → ℂ) (R κ : ℝ) (ξ : R3) : ℝ :=
  (Metric.closedBall (0 : R3) (2 * κ)).indicator
      (fun _ => 2 * Real.pi * R * (∫ v, ‖s v‖) / (2 * Real.pi ^ 2 * κ)) ξ +
    2 / (3 * Real.pi ^ 2) * (1 + 1 / (4 * κ ^ 2)) * (‖𝓕 s ξ‖ * (1 + ‖ξ‖ ^ 2)⁻¹)

theorem domBound_nonneg (s : R3 → ℂ) {R κ : ℝ} (hR : 0 ≤ R) (hκ : 0 < κ) (ξ : R3) :
    0 ≤ domBound s R κ ξ := by
  unfold domBound
  have hNs : 0 ≤ ∫ v, ‖s v‖ := integral_nonneg fun _ => norm_nonneg _
  refine add_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _) (by positivity)

theorem norm_div_den_le_domBound {s : R3 → ℂ} (hs : Integrable s) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ y : R3, R < ‖y‖ → s y = 0) {κ : ℝ} (hκ : 0 < κ)
    (hff : ∀ ω : R3, ‖ω‖ = 1 → 𝓕 s (κ • ω) = 0) (γ : ℝ) (ξ : R3) :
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
      have : 0 ≤ (Metric.closedBall (0 : R3) (2 * κ)).indicator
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

theorem integrable_domBound {s : R3 → ℂ} (hs : Integrable s) (hs2 : MemLp s 2) (R : ℝ)
    (κ : ℝ) : Integrable (domBound s R κ) := by
  unfold domBound
  refine Integrable.add ?_ ?_
  · refine (integrableOn_const ?_ (by simp)).integrable_indicator measurableSet_closedBall
    exact (measure_closedBall_lt_top).ne
  · refine Integrable.const_mul ?_ _
    have hF2 : MemLp (𝓕 s) 2 volume :=
      (Lp.memLp (𝓕 (hs2.toLp s) : L2R 3)).ae_eq (fourier_ae_eq_L2_R3 hs hs2).symm
    have hw_meas : AEStronglyMeasurable (fun ξ : R3 => (1 + ‖ξ‖ ^ 2)⁻¹) volume :=
      (Continuous.inv₀ (by fun_prop) (fun ξ => by positivity) :
        Continuous fun ξ : R3 => (1 + ‖ξ‖ ^ 2)⁻¹).aestronglyMeasurable
    have hw : MemLp (fun ξ : R3 => (1 + ‖ξ‖ ^ 2)⁻¹) 2 volume := by
      rw [memLp_two_iff_integrable_sq hw_meas]
      have hfin : ((Module.finrank ℝ R3 : ℕ) : ℝ) < 4 := by simp; norm_num
      refine ((integrable_one_add_norm (μ := (volume : Measure R3)) hfin).const_mul 4).mono'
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

theorem norm_dampedGreen3D_le_of_le {α : ℂ} (hα : 0 ≤ α.re) {z : R3} {δ : ℝ} (hδ : 0 < δ)
    (hz : δ ≤ ‖z‖) : ‖dampedGreen3D α z‖ ≤ (4 * Real.pi * δ)⁻¹ := by
  rw [norm_dampedGreen3D]
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le hδ hz
  have h1 : Real.exp (-α.re * ‖z‖) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [div_le_iff₀ (by positivity)]
  calc Real.exp (-α.re * ‖z‖) ≤ 1 := h1
    _ ≤ (4 * Real.pi * δ)⁻¹ * (4 * Real.pi * ‖z‖) := by
      rw [← div_eq_inv_mul, one_le_div (by positivity)]
      have := Real.pi_pos
      nlinarith

theorem continuousAt_dampedGreen3D (α : ℂ) {z : R3} (hz : z ≠ 0) :
    ContinuousAt (dampedGreen3D α) z := by
  unfold dampedGreen3D
  have hz' : ((4 * Real.pi * ‖z‖ : ℝ) : ℂ) ≠ 0 := by
    have := norm_pos_iff.mpr hz
    exact_mod_cast (by positivity : (4 * Real.pi * ‖z‖ : ℝ) ≠ 0)
  exact ContinuousAt.div (by fun_prop) (by fun_prop) hz'

/-- Dominated continuity / convergence helper: the damped potential near an exterior point. -/
theorem norm_source_mul_dampedGreen_le {s : R3 → ℂ} {R : ℝ}
    (hsupp : ∀ y : R3, R < ‖y‖ → s y = 0) {α : ℂ} (hα : 0 ≤ α.re) {x : R3} {δ : ℝ} (hδ : 0 < δ)
    (hx : R + δ ≤ ‖x‖) (t : R3) :
    ‖s t * dampedGreen3D α (x - t)‖ ≤ ‖s t‖ * (4 * Real.pi * δ)⁻¹ := by
  by_cases ht : ‖t‖ ≤ R
  · rw [norm_mul]
    refine mul_le_mul_of_nonneg_left (norm_dampedGreen3D_le_of_le hα hδ ?_) (norm_nonneg _)
    have := norm_sub_norm_le x t
    linarith
  · simp [hsupp t (not_le.mp ht)]

theorem damped_potential_eq_fourier {s : R3 → ℂ} (hs : Integrable s) (hs2 : MemLp s 2) {R : ℝ}
    (hR : 0 ≤ R) (hsupp : ∀ y : R3, R < ‖y‖ → s y = 0) {κ : ℝ} (hκ : 0 < κ)
    (hff : ∀ ω : R3, ‖ω‖ = 1 → 𝓕 s (κ • ω) = 0) {γ : ℝ} (hγ : 0 < γ) {x : R3}
    (hx : R < ‖x‖) :
    ∫ t, s t * dampedGreen3D (dampedHelmholtzAlpha (2 * Real.pi * κ) γ) (x - t) =
      ∫ ξ, Complex.exp (((2 * Real.pi * ⟪ξ, x⟫ : ℝ) : ℂ) * I) *
        (𝓕 s ξ / ((((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) +
          ((γ : ℂ) - I * ((2 * Real.pi * κ : ℝ) : ℂ)) ^ 2)) := by
  set α := dampedHelmholtzAlpha (2 * Real.pi * κ) γ with hα_def
  have hα : 0 < α.re := by rw [hα_def, dampedHelmholtzAlpha_re]; exact hγ
  have hG1 := integrable_dampedGreen3D hα
  set f : R3 → ℂ := convolution s (dampedGreen3D α) (ContinuousLinearMap.mul ℂ ℂ) volume with hf_def
  have hfx : ∀ x', f x' = ∫ t, s t * dampedGreen3D α (x' - t) := fun x' => by
    rw [hf_def, convolution_def]; rfl
  have hf1 : Integrable f := hs.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hG1
  have hFf : ∀ ξ, 𝓕 f ξ = 𝓕 s ξ / ((((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) +
      ((γ : ℂ) - I * ((2 * Real.pi * κ : ℝ) : ℂ)) ^ 2) := by
    intro ξ
    rw [hf_def, Real.fourier_mul_convolution_eq hs hG1, fourier_dampedGreen3D hα, div_eq_mul_inv]
    rfl
  have hFf1 : Integrable (𝓕 f) := by
    refine (integrable_domBound hs hs2 R κ).mono' (continuous_fourier_R3 hf1).aestronglyMeasurable
      (ae_of_all _ fun ξ => ?_)
    rw [hFf]; exact norm_div_den_le_domBound hs hR hsupp hκ hff γ ξ
  have hcont : ContinuousAt f x := by
    have hfeq : f = fun x' => ∫ t, s t * dampedGreen3D α (x' - t) := funext hfx
    rw [hfeq]
    set δ : ℝ := (‖x‖ - R) / 2 with hδ_def
    have hδ : 0 < δ := by rw [hδ_def]; linarith
    refine continuousAt_of_dominated (bound := fun t => ‖s t‖ * (4 * Real.pi * δ)⁻¹) ?_ ?_
      (hs.norm.mul_const _) ?_
    · exact Eventually.of_forall fun x' => hs.aestronglyMeasurable.mul
        ((measurable_dampedGreen3D α).comp
          (measurable_const.sub measurable_id)).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds x hδ] with x' hx'
      refine ae_of_all _ fun t => norm_source_mul_dampedGreen_le hsupp hα.le hδ ?_ t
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
        change ContinuousAt (fun x' => s t * dampedGreen3D α (x' - t)) x
        have hc : ContinuousAt (fun x' : R3 => dampedGreen3D α (x' - t)) x :=
          ContinuousAt.comp (f := fun x' : R3 => x' - t) (g := dampedGreen3D α)
            (continuousAt_dampedGreen3D α hxt) (by fun_prop)
        exact continuousAt_const.mul hc
  have hinv := hf1.fourierInv_fourier_eq hFf1 hcont
  rw [← hfx x, ← hinv, Real.fourierInv_eq']
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [smul_eq_mul]
  rw [hFf]

theorem tendsto_damped_potential {s : R3 → ℂ} (hs : Integrable s) {R : ℝ}
    (hsupp : ∀ y : R3, R < ‖y‖ → s y = 0) (κ : ℝ) {x : R3} (hx : R < ‖x‖) :
    Tendsto (fun γ : ℝ =>
        ∫ t, s t * dampedGreen3D (dampedHelmholtzAlpha (2 * Real.pi * κ) γ) (x - t))
      (𝓝[>] 0) (𝓝 (∫ t, s t * helmholtzGreen3D (2 * Real.pi * κ) (x - t))) := by
  set δ : ℝ := ‖x‖ - R with hδ_def
  have hδ : 0 < δ := by rw [hδ_def]; linarith
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => ‖s t‖ * (4 * Real.pi * δ)⁻¹) ?_ ?_ (hs.norm.mul_const _) ?_
  · exact Eventually.of_forall fun γ => hs.aestronglyMeasurable.mul
      ((measurable_dampedGreen3D _).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with γ hγ
    refine ae_of_all _ fun t => norm_source_mul_dampedGreen_le hsupp ?_ hδ (by linarith) t
    rw [dampedHelmholtzAlpha_re]; exact le_of_lt hγ
  · refine ae_of_all _ fun t => tendsto_const_nhds.mul ?_
    have hc : Continuous (fun γ : ℝ =>
        dampedGreen3D (dampedHelmholtzAlpha (2 * Real.pi * κ) γ) (x - t)) := by
      unfold dampedGreen3D dampedHelmholtzAlpha; fun_prop
    have h0 : dampedGreen3D (dampedHelmholtzAlpha (2 * Real.pi * κ) 0) (x - t) =
        helmholtzGreen3D (2 * Real.pi * κ) (x - t) := by
      unfold dampedGreen3D dampedHelmholtzAlpha helmholtzGreen3D
      congr 1; push_cast; ring_nf
    rw [← h0]
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds

theorem tendsto_fourier_side {s : R3 → ℂ} (hs : Integrable s) (hs2 : MemLp s 2) {R : ℝ}
    (hR : 0 ≤ R) (hsupp : ∀ y : R3, R < ‖y‖ → s y = 0) {κ : ℝ} (hκ : 0 < κ)
    (hff : ∀ ω : R3, ‖ω‖ = 1 → 𝓕 s (κ • ω) = 0) (x : R3) :
    Tendsto (fun γ : ℝ => ∫ ξ, Complex.exp (((2 * Real.pi * ⟪ξ, x⟫ : ℝ) : ℂ) * I) *
        (𝓕 s ξ / ((((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) +
          ((γ : ℂ) - I * ((2 * Real.pi * κ : ℝ) : ℂ)) ^ 2))) (𝓝[>] 0)
      (𝓝 (∫ ξ, Complex.exp (((2 * Real.pi * ⟪ξ, x⟫ : ℝ) : ℂ) * I) *
        (𝓕 s ξ / (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - 4 * Real.pi ^ 2 * κ ^ 2 : ℝ)) : ℂ)))) := by
  have hFc := continuous_fourier_R3 hs
  have hE : Continuous (fun ξ : R3 => Complex.exp (((2 * Real.pi * ⟪ξ, x⟫ : ℝ) : ℂ) * I)) :=
    Complex.continuous_exp.comp ((continuous_ofReal.comp
      (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
  refine tendsto_integral_filter_of_dominated_convergence (domBound s R κ) ?_ ?_
    (integrable_domBound hs hs2 R κ) ?_
  · refine Eventually.of_forall fun γ => ?_
    have hden : Continuous (fun ξ : R3 => (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) +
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

/-- **Rellich's lemma for volume potentials, Fourier normalisation.** -/
theorem volumePotential_eq_zero_of_fourier_sphere {s : R3 → ℂ} (hs : Integrable s)
    (hs2 : MemLp s 2) {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ y : R3, R < ‖y‖ → s y = 0) {κ : ℝ}
    (hκ : 0 < κ) (hff : ∀ ω : R3, ‖ω‖ = 1 → 𝓕 s (κ • ω) = 0) {x : R3} (hx : R < ‖x‖) :
    ∫ t, s t * helmholtzGreen3D (2 * Real.pi * κ) (x - t) = 0 := by
  have h1 := tendsto_damped_potential hs hsupp κ hx
  have h2 := tendsto_fourier_side hs hs2 hR hsupp hκ hff x
  have heq : (fun γ : ℝ => ∫ t, s t *
        dampedGreen3D (dampedHelmholtzAlpha (2 * Real.pi * κ) γ) (x - t)) =ᶠ[𝓝[>] 0]
      (fun γ : ℝ => ∫ ξ, Complex.exp (((2 * Real.pi * ⟪ξ, x⟫ : ℝ) : ℂ) * I) *
        (𝓕 s ξ / ((((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) +
          ((γ : ℂ) - I * ((2 * Real.pi * κ : ℝ) : ℂ)) ^ 2))) := by
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    exact damped_potential_eq_fourier hs hs2 hR hsupp hκ hff hγ hx
  rw [tendsto_nhds_unique (h1.congr' heq) h2]
  exact integral_fourierInv_div_eq_zero hs hR hsupp hκ hff hx

theorem fourier_smul_eq_farField_integral (s : R3 → ℂ) (k : ℝ) (ω : R3) :
    𝓕 s ((k / (2 * Real.pi)) • ω) =
      ∫ y, Complex.exp (-(I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * s y := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [smul_eq_mul]
  rw [real_inner_smul_right]
  congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  push_cast
  field_simp

/-- **Rellich's lemma for 3D Helmholtz volume potentials.** Let `s ∈ L¹ ∩ L²(ℝ³)` vanish outside
`closedBall 0 R` and let its far field vanish in every direction,
`∫ e^{-ik⟨y,ω⟩} s(y) dy = 0` for all `ω ∈ S²`. Then the outgoing volume potential
`u(x) = ∫ G_k(x - y) s(y) dy` vanishes at every point `x` with `‖x‖ > R`. -/
theorem rellich_volumePotential3D {k : ℝ} (hk : 0 < k) {s : R3 → ℂ} (hs : Integrable s)
    (hs2 : MemLp s 2) {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ y : R3, R < ‖y‖ → s y = 0)
    (hff : ∀ ω : R3, ‖ω‖ = 1 → ∫ y, Complex.exp (-(I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * s y = 0)
    {x : R3} (hx : R < ‖x‖) : ∫ y, helmholtzGreen3D k (x - y) * s y = 0 := by
  have hκ : 0 < k / (2 * Real.pi) := by positivity
  have h := volumePotential_eq_zero_of_fourier_sphere hs hs2 hR hsupp hκ
    (fun ω hω => by rw [fourier_smul_eq_farField_integral s k ω]; exact hff ω hω) hx
  rw [show 2 * Real.pi * (k / (2 * Real.pi)) = k by field_simp] at h
  rw [← h]
  exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)

theorem ae_norm_le_LInfR3_norm {X : Set R3} (v : LInfR3 X) :
    ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖(v : R3 → ℂ) y‖ ≤ ‖v‖ := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have h := ae_le_eLpNormEssSup (f := (v : R3 → ℂ)) (μ := μX)
  filter_upwards [h] with y hy
  have hfin : eLpNormEssSup (v : R3 → ℂ) μX ≠ ⊤ := by
    have hm := (Lp.memLp v).eLpNorm_ne_top
    rwa [eLpNorm_exponent_top (Lp.aestronglyMeasurable v)] at hm
  have heq : ‖v‖ = (eLpNormEssSup (v : R3 → ℂ) μX).toReal := by
    rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable v)]
  rw [heq]
  have h2 := ENNReal.toReal_mono hfin hy
  rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h2

/-- **Rellich's lemma for the nonlinear scattered field.** For every scatterer
`X ⊆ closedBall 0 R`, every `L²` contrast `η` supported in `X` and every `u ∈ L^∞(X)`: if the far
field `farFieldAmplitude3D k η u` vanishes on `S²` (`k > 0`), then the volume potential
`helmholtzVolumeRaw k η u = k² ∫_X G_k(· - y) η(y) u(y) dy` vanishes outside `closedBall 0 R`. -/
theorem helmholtzVolumeRaw_eq_zero_of_farField_eq_zero {k : ℝ} (hk : 0 < k) {X : Set R3}
    {hX : MeasurableSet X} {R : ℝ} (hR : 0 ≤ R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X)
    (hff : ∀ ω : R3, ‖ω‖ = 1 → farFieldAmplitude3D k η u ω = 0) {x : R3} (hx : R < ‖x‖) :
    helmholtzVolumeRaw k η u x = 0 := by
  set f : R3 → ℂ := fun y => (η : L2R 3) y * u y
  set s : R3 → ℂ := X.indicator f with hs_def
  have hsupp : ∀ y : R3, R < ‖y‖ → s y = 0 := by
    intro y hy
    refine Set.indicator_of_notMem (fun hyX => ?_) _
    have := hXsub hyX
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  have hmeas : AEStronglyMeasurable s volume := by
    rw [hs_def, aestronglyMeasurable_indicator_iff hX]
    exact (Lp.aestronglyMeasurable (η : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u)
  have hbound : ∀ᵐ y ∂(volume : Measure R3), ‖s y‖ ≤ ‖‖u‖ • (η : L2R 3) y‖ := by
    have h := ae_norm_le_LInfR3_norm u
    rw [ae_restrict_iff' hX] at h
    filter_upwards [h] with y hy
    rw [norm_smul, norm_norm]
    by_cases hyX : y ∈ X
    · rw [hs_def, Set.indicator_of_mem hyX, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hy hyX) (norm_nonneg _)
    · rw [hs_def, Set.indicator_of_notMem hyX, norm_zero]; positivity
  have hs2 : MemLp s 2 volume := ((Lp.memLp (η : L2R 3)).const_smul ‖u‖).of_le hmeas hbound
  have hXfin : volume X < ⊤ :=
    lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top
  have hs1 : Integrable s volume := by
    have hfinX : IsFiniteMeasure ((volume : Measure R3).restrict X) :=
      isFiniteMeasure_restrict.mpr hXfin.ne
    have hon : IntegrableOn s X volume := (hs2.restrict X).integrable (by norm_num)
    exact (integrableOn_iff_integrable_of_support_subset (Set.support_indicator_subset)).mp hon
  have hind : ∀ g : R3 → ℂ, ∫ y in X, g y * f y = ∫ y, g y * s y := by
    intro g
    rw [← integral_indicator hX]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hyX : y ∈ X
    · simp only [hs_def, Set.indicator_of_mem hyX]
    · simp only [hs_def, Set.indicator_of_notMem hyX, mul_zero]
  have hff' : ∀ ω : R3, ‖ω‖ = 1 →
      ∫ y, Complex.exp (-(I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) * s y = 0 := by
    intro ω hω
    have h := hff ω hω
    unfold farFieldAmplitude3D at h
    have hc : ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) ≠ 0 := by
      have : (0 : ℝ) < k ^ 2 / (4 * Real.pi) := by positivity
      exact_mod_cast this.ne'
    rw [← hind]
    exact (mul_eq_zero.mp h).resolve_left hc
  unfold helmholtzVolumeRaw
  rw [show (∫ y in X, helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u y)) =
      ∫ y, helmholtzGreen3D k (x - y) * s y from hind _,
    rellich_volumePotential3D hk hs1 hs2 hR hsupp hff' hx, mul_zero]

end MathlibExt.Analysis.Scattering.RellichVolumePotential3DND
