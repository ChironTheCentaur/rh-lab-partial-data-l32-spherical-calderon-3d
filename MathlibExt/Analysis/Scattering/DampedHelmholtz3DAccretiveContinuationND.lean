/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND

/-!
# Literal Oscillatory Damped Outgoing 3D Helmholtz Accretive Beyond-Born Continuation (`Step 40`)

This module extends Step 39's zero-hypothesis Hilbert-accretive beyond-Born breakthrough from the
non-oscillatory 3D Yukawa operator `(-Δ + α²)⁻¹` (`k = 0`) to the **literal oscillatory damped
outgoing 3D Helmholtz scattering PDE** `(Δ + (k + i γ)²) u = -ω² (1_X η u)` at **EVERY positive
wavenumber `k > 0`**, **EVERY arbitrarily tiny damping `γ > 0`**, and **EVERY incident wavevector
`θ : ℝ³`** (including all unit directions `‖θ‖ = 1`)!

## Main Results

1. **Analytic Continuation of the 3D Fourier Transform of `dampedGreen3D` Across `{0 < Re α}`
   (`Section 1`):**
   - `integrable_dampedGreen3D` & `differentiableOn_fourier_dampedGreen3D`: parametric complex
     differentiation under the integral sign dominated by `yukawaGreen3D (ε / 2)`.
   - `fourier_dampedGreen3D`: exact identity `𝓕 (dampedGreen3D α) ξ = (4 π² ‖ξ‖² + α²)⁻¹` for
     EVERY `α ∈ ℂ` with `0 < α.re` and EVERY `ξ ∈ ℝ³` via analytic continuation across the open
     right half-plane `{w : ℂ | 0 < w.re}`.

2. **Literal Oscillatory Damped Outgoing 3D Helmholtz Operator (`α = γ - i k`, `k > 0, γ > 0`,
   `Section 2`):**
   - `dampedHelmholtzSymbol k γ ξ = ((4 π² ‖ξ‖² - k² + γ²) - i (2 k γ))⁻¹`: proves uniform bound
     `‖dampedHelmholtzSymbol k γ ξ‖ ≤ (2 k γ)⁻¹` AND strict positivity
     `((-i) * dampedHelmholtzSymbol k γ ξ).re = (2 k γ) / denom > 0` EVERYWHERE on `ℝ³` — even
     across the oscillatory Ewald sphere `2 π ‖ξ‖ = k`!
   - `dampedHelmholtzFourierOp3D`: Plancherel accretivity `0 ≤ Re ⟨u, (-i) • H_{k,γ} u⟩` for ALL
     `k > 0, γ > 0`, AND full passive-quadrant accretivity
     `0 ≤ Re ⟨u, (a - i b) • H_{k,γ} u⟩` (`a ≥ 0, b ≥ 0`) whenever `γ ≥ k > 0`.
   - `dampedHelmholtzL2ToLInfOp : L2R 3 →L[ℂ] LInfR3 X` (`‖·‖ ≤ √(R / (2π))`) and
     `dampedHelmholtzConv_memLp_and_eq_fourierOp` (Young `L¹ * L² → L²` + `fourier_dampedGreen3D`).

3. **Unconditional Beyond-Born Non-Resonance, Exact Whole-Space Distributional Damped 3D Helmholtz
   PDE, & Zero-Hypothesis Oscillatory Arbitrary-`B` Witness (`Section 3`):**
   - `dampedHelmholtz_volumeRaw_distributional`: literal whole-space distributional PDE
     `∫ x, (ω² G_{γ - i k} ⋆ (1_X η u))(x) * (Δ φ x + (k + i γ)² φ x) = -ω² ∫_X η u φ`
     for every Schwartz test function `φ ∈ 𝓢(ℝ³, ℂ)`.
   - `isUnit_one_sub_G_dampedHelmholtz3D_of_absorbing`: **UNCONDITIONAL beyond-Born non-resonance**
     (`ZERO` Born smallness!) for EVERY `k > 0`, EVERY arbitrarily tiny `γ > 0`, EVERY `ω ∈ ℝ`,
     and EVERY absorbing contrast `η = i σ` (`σ ≥ 0` a.e.), with explicit `L²` resolvent bound
     `‖Ring.inverse (1 - b ∘ a)‖ ≤ 1 + ω² ‖σ‖ / (2 k γ)`!
   - `isUnit_one_sub_G_dampedHelmholtz3D_of_passive_quadrant`: full passive-quadrant unconditional
     beyond-Born non-resonance (`γ ≥ k > 0`, `η = (-a + i b) σ`, `a ≥ 0, b ≥ 0, σ ≥ 0`).
   - `exists_distortedBorn_leftInv_dampedHelmholtz3D_of_nonvanishing`: exact closed-form
     distorted-Born left inverse for ANY nonvanishing total field (`|u_*(x)| ≥ c₀ > 0` a.e. on `X`)
     and ANY `k > 0, γ > 0, θ : ℝ³`.
   - `dampedHelmholtz3D_absorbing_oracleFree_beyondBorn_continuation` &
     `exists_infiniteDim_3D_dampedHelmholtz_bornToBeyondBorn_witness`: **ZERO-ABSTRACT-HYPOTHESIS**
     strictly infinite-dimensional oscillatory arbitrary-`B` (`∀ B > 0`) Born-to-beyond-Born
     witness firing Step 38's 100% oracle-free all-stage Morozov finite-dimensional Galerkin
     continuation directly from vacuum!
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Complex Filter Topology Set FourierTransform Metric Laplacian
open scoped ENNReal NNReal ComplexConjugate Pointwise RealInnerProductSpace Convolution SchwartzMap

open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.BeltramiCGOInversion
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND
open MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND
open MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND
open MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND
open MathlibExt.Analysis.Scattering.FiniteDimGalerkinMultiFreqContinuationND
open MathlibExt.Analysis.Scattering.AdaptiveMultiFreqDiscrepancyContinuationND
open MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND

namespace MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND

/-!
## Section 1: Analytic Continuation of `𝓕 (dampedGreen3D α) ξ` Across `{α : ℂ | 0 < α.re}`
-/

section FourierDampedGreen3D

theorem measurable_dampedGreen3D (α : ℂ) : Measurable (dampedGreen3D α) := by
  unfold dampedGreen3D
  exact (Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      continuous_norm.measurable))).div
    (Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul continuous_norm.measurable))

theorem norm_dampedGreen3D (α : ℂ) (z : R3) :
    ‖dampedGreen3D α z‖ = Real.exp (-α.re * ‖z‖) / (4 * Real.pi * ‖z‖) := by
  unfold dampedGreen3D
  rw [norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  congr 2
  rw [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, neg_mul]

theorem norm_dampedGreen3D_eq_yukawa (α : ℂ) (z : R3) :
    ‖dampedGreen3D α z‖ = ‖yukawaGreen3D α.re z‖ := by
  rw [norm_dampedGreen3D, norm_yukawaGreen3D_eq_re]
  unfold yukawaGreen3D
  rw [Complex.ofReal_re]

theorem norm_dampedGreen3D_le_helmholtzGreen3D {α : ℂ} (hα : 0 < α.re) (z : R3) :
    ‖dampedGreen3D α z‖ ≤ ‖helmholtzGreen3D 0 z‖ := by
  rw [norm_dampedGreen3D_eq_yukawa]
  exact norm_yukawaGreen3D_le_helmholtzGreen3D hα z

theorem integrable_dampedGreen3D {α : ℂ} (hα : 0 < α.re) :
    Integrable (dampedGreen3D α) (volume : Measure R3) := by
  refine (integrable_yukawaGreen3D hα).mono (measurable_dampedGreen3D α).aestronglyMeasurable ?_
  filter_upwards with z
  rw [norm_dampedGreen3D_eq_yukawa]

theorem four_pi_sq_norm_sq_add_sq_ne_zero {α : ℂ} (hα : 0 < α.re) (ξ : R3) :
    (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + α ^ 2) ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.zero_im, sq,
    Complex.mul_im] at him
  have hαim : α.im = 0 := by nlinarith only [hα, him]
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re, sq, Complex.mul_re,
    hαim, mul_zero, sub_zero] at hre
  have hpos : 0 < 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + α.re * α.re := by positivity
  linarith only [hre, hpos]

/-- **Holomorphicity of `α ↦ 𝓕 (dampedGreen3D α) ξ` on the Entire Open Right Half-Plane
`{w : ℂ | 0 < w.re}`** via parametric differentiation under the integral sign dominated by
`(ε / 2)⁻¹ * ‖yukawaGreen3D (ε / 2) z‖`. -/
theorem differentiableOn_fourier_dampedGreen3D (ξ : R3) :
    DifferentiableOn ℂ (fun α : ℂ => 𝓕 (dampedGreen3D α) ξ) {w : ℂ | 0 < w.re} := by
  intro α₀ hα₀
  have hα₀_pos : 0 < α₀.re := hα₀
  let ε : ℝ := α₀.re / 2
  have hε : 0 < ε := half_pos hα₀_pos
  have hball_re : ∀ α ∈ Metric.ball α₀ ε, ε < α.re := fun α hα => by
    have hlt : ‖α - α₀‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hα
    have habs : |α.re - α₀.re| < ε :=
      (Complex.abs_re_le_norm (α - α₀)).trans_lt hlt
    have hge := (abs_lt.mp habs).1
    dsimp only [ε] at hge ⊢
    linarith only [hge]
  let phase : R3 → ℂ := fun z =>
    Complex.exp (((-2 * Real.pi * inner ℝ z ξ : ℝ) : ℂ) * Complex.I)
  have hphase_cont : Continuous phase :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.inner continuous_const))).mul continuous_const)
  have hphase_norm : ∀ z : R3, ‖phase z‖ = 1 := fun z =>
    Complex.norm_exp_ofReal_mul_I _
  let F : ℂ → R3 → ℂ := fun α z => phase z * dampedGreen3D α z
  let F' : ℂ → R3 → ℂ := fun α z => phase z * (-(‖z‖ : ℂ) * dampedGreen3D α z)
  have hF_eq : ∀ α : ℂ, 𝓕 (dampedGreen3D α) ξ = ∫ z : R3, F α z := fun α => by
    rw [Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp [F, phase, smul_eq_mul]
  have hF_meas : ∀ᶠ α in 𝓝 α₀, AEStronglyMeasurable (F α) volume :=
    Eventually.of_forall fun α =>
      hphase_cont.aestronglyMeasurable.mul (measurable_dampedGreen3D α).aestronglyMeasurable
  have hF_int : Integrable (F α₀) volume := by
    refine (integrable_dampedGreen3D hα₀_pos).mono (hF_meas.self_of_nhds) ?_
    filter_upwards with z
    dsimp only [F]
    rw [norm_mul, hphase_norm z, one_mul]
  have hF'_meas : AEStronglyMeasurable (F' α₀) volume := by
    have hnormC : Measurable (fun z : R3 => -(‖z‖ : ℂ)) :=
      (Complex.continuous_ofReal.measurable.comp continuous_norm.measurable).neg
    exact hphase_cont.aestronglyMeasurable.mul
      (hnormC.aestronglyMeasurable.mul (measurable_dampedGreen3D α₀).aestronglyMeasurable)
  let bound : R3 → ℝ := fun z => (ε / 2)⁻¹ * ‖yukawaGreen3D (ε / 2) z‖
  have hbound_int : Integrable bound volume :=
    (integrable_yukawaGreen3D (half_pos hε)).norm.const_mul (ε / 2)⁻¹
  have hbound : ∀ᵐ z ∂volume, ∀ α ∈ Metric.ball α₀ ε, ‖F' α z‖ ≤ bound z := by
    filter_upwards with z α hα
    have hα_re : ε < α.re := hball_re α hα
    dsimp only [F', bound]
    rw [norm_mul, hphase_norm z, one_mul, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z), norm_dampedGreen3D,
      norm_yukawaGreen3D_eq_re]
    unfold yukawaGreen3D
    rw [Complex.ofReal_re]
    have hexp_le : Real.exp (-α.re * ‖z‖) ≤
        Real.exp (-(ε / 2) * ‖z‖) * Real.exp (-(ε / 2) * ‖z‖) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : -(ε / 2) * ‖z‖ + -(ε / 2) * ‖z‖ = -ε * ‖z‖ := by ring
      rw [h1]
      nlinarith only [hα_re, norm_nonneg z]
    have hlin_exp : ‖z‖ * Real.exp (-(ε / 2) * ‖z‖) ≤ (ε / 2)⁻¹ := by
      have h1 : (ε / 2) * ‖z‖ ≤ Real.exp ((ε / 2) * ‖z‖) := by
        linarith only [Real.add_one_le_exp ((ε / 2) * ‖z‖)]
      have h2 : (ε / 2) * ‖z‖ * Real.exp (-(ε / 2) * ‖z‖) ≤ 1 := by
        have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(ε / 2) * ‖z‖)).le
        rw [← Real.exp_add, show (ε / 2) * ‖z‖ + -(ε / 2) * ‖z‖ = 0 by ring, Real.exp_zero] at hm
        exact hm
      have h3 : (ε / 2) * (‖z‖ * Real.exp (-(ε / 2) * ‖z‖)) ≤ 1 := by linarith only [h2]
      rw [inv_eq_one_div, le_div_iff₀ (half_pos hε)]
      linarith only [h3]
    have hden_nn : 0 ≤ (4 * Real.pi * ‖z‖)⁻¹ := by positivity
    calc ‖z‖ * (Real.exp (-α.re * ‖z‖) / (4 * Real.pi * ‖z‖))
        = (‖z‖ * Real.exp (-α.re * ‖z‖)) * (4 * Real.pi * ‖z‖)⁻¹ := by ring
      _ ≤ (‖z‖ * (Real.exp (-(ε / 2) * ‖z‖) * Real.exp (-(ε / 2) * ‖z‖))) *
            (4 * Real.pi * ‖z‖)⁻¹ := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg z)) hden_nn
      _ = (‖z‖ * Real.exp (-(ε / 2) * ‖z‖)) *
            (Real.exp (-(ε / 2) * ‖z‖) / (4 * Real.pi * ‖z‖)) := by ring
      _ ≤ (ε / 2)⁻¹ * (Real.exp (-(ε / 2) * ‖z‖) / (4 * Real.pi * ‖z‖)) :=
          mul_le_mul_of_nonneg_right hlin_exp (by positivity)
  have hdiff : ∀ᵐ z ∂volume, ∀ α ∈ Metric.ball α₀ ε, HasDerivAt (F · z) (F' α z) α := by
    filter_upwards with z α _
    have hdG : HasDerivAt (fun w : ℂ => dampedGreen3D w z)
        (-(‖z‖ : ℂ) * dampedGreen3D α z) α := by
      unfold dampedGreen3D
      have hexp : HasDerivAt (fun w : ℂ => Complex.exp (-w * (‖z‖ : ℂ)))
          (Complex.exp (-α * (‖z‖ : ℂ)) * -(‖z‖ : ℂ)) α := by
        have hlin : HasDerivAt (fun w : ℂ => -w * (‖z‖ : ℂ)) (-1 * (‖z‖ : ℂ)) α :=
          (hasDerivAt_id α).neg.mul_const (‖z‖ : ℂ)
        simpa only [neg_one_mul] using hlin.cexp
      convert hexp.div_const ((4 * Real.pi * ‖z‖ : ℝ) : ℂ) using 1
      ring
    exact hdG.const_mul (phase z)
  have hda := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds α₀ hε)
    hF_meas hF_int hF'_meas hbound hbound_int hdiff).2
  have hfun_eq : (fun α : ℂ => 𝓕 (dampedGreen3D α) ξ) = fun α => ∫ z : R3, F α z :=
    funext hF_eq
  rw [hfun_eq]
  exact hda.differentiableAt.differentiableWithinAt

/-- **Exact 3D Fourier Transform of `dampedGreen3D α` Across the Entire Right Half-Plane
`{α : ℂ | 0 < α.re}`:**
`𝓕 (dampedGreen3D α) ξ = (4 π² ‖ξ‖² + α²)⁻¹` for EVERY `α : ℂ` with `0 < α.re` and EVERY
`ξ ∈ ℝ³`! -/
theorem fourier_dampedGreen3D {α : ℂ} (hα : 0 < α.re) (ξ : R3) :
    𝓕 (dampedGreen3D α) ξ = (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + α ^ 2)⁻¹ := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  let H : ℂ → ℂ := fun w => (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + w ^ 2) *
    𝓕 (dampedGreen3D w) ξ
  have hH_diff : DifferentiableOn ℂ H U := by
    have hpoly : DifferentiableOn ℂ
        (fun w : ℂ => (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + w ^ 2)) U :=
      (differentiableOn_const _).add (differentiableOn_id.pow 2)
    exact hpoly.mul (differentiableOn_fourier_dampedGreen3D ξ)
  have hH_an : AnalyticOnNhd ℂ H U := hH_diff.analyticOnNhd hU_open
  have hH_real : ∀ r : ℝ, 0 < r → H (r : ℂ) = 1 := fun r hr => by
    have hG_eq : dampedGreen3D (r : ℂ) = yukawaGreen3D r := by
      ext z
      unfold dampedGreen3D yukawaGreen3D
      rw [Complex.ofReal_div, Complex.ofReal_exp]
      push_cast
      ring_nf
    dsimp only [H]
    rw [hG_eq, (fourier_yukawaGreen3D hr ξ).2]
    have hden : (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + r ^ 2 : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have hcast : (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + (r : ℂ) ^ 2) =
        (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + r ^ 2 : ℝ) : ℂ)) := by push_cast; ring
    rw [hcast, mul_inv_cancel₀ hden]
  have h1_mem : (1 : ℂ) ∈ U := by simp [U]
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), H w = 1 := by
    rw [Filter.frequently_iff]
    intro s hs
    rw [mem_nhdsWithin] at hs
    obtain ⟨t, ht_open, h1t, ht_sub⟩ := hs
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp ht_open 1 h1t
    let r : ℝ := 1 + δ / 2
    have hr_pos : 0 < r := by dsimp only [r]; linarith only [hδ]
    have hr_ne : (r : ℂ) ≠ 1 := by
      intro h
      have hR : r = 1 := Complex.ofReal_inj.mp (by simpa using h)
      dsimp only [r] at hR; linarith only [hδ, hR]
    have hr_mem : (r : ℂ) ∈ t := hball (by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : (r : ℂ) - 1 = ((δ / 2 : ℝ) : ℂ) := by dsimp only [r]; push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      linarith only [hδ])
    exact ⟨(r : ℂ), ht_sub ⟨hr_mem, hr_ne⟩, hH_real r hr_pos⟩
  have hH_eq : H α = 1 :=
    hH_an.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hU_pre h1_mem hfreq hα
  have hden_ne : (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + α ^ 2) ≠ 0 :=
    four_pi_sq_norm_sq_add_sq_ne_zero hα ξ
  exact eq_inv_of_mul_eq_one_right hH_eq

end FourierDampedGreen3D

/-!
## Section 2: Literal Oscillatory Damped Outgoing 3D Helmholtz Operator (`α = γ - i k`)
-/

section DampedHelmholtzOperator3D

/-- Complex damping parameter `α = γ - i k` corresponding to outgoing wavenumber `k + i γ`
(`-α² = (k + i γ)²`, `Re α = γ > 0`). -/
def dampedHelmholtzAlpha (k γ : ℝ) : ℂ :=
  (γ : ℂ) - Complex.I * (k : ℂ)

theorem dampedHelmholtzAlpha_re (k γ : ℝ) : (dampedHelmholtzAlpha k γ).re = γ := by
  simp [dampedHelmholtzAlpha]

theorem dampedHelmholtzAlpha_im (k γ : ℝ) : (dampedHelmholtzAlpha k γ).im = -k := by
  simp [dampedHelmholtzAlpha]

theorem neg_dampedHelmholtzAlpha_sq (k γ : ℝ) :
    -(dampedHelmholtzAlpha k γ) ^ 2 = ((k : ℂ) + Complex.I * (γ : ℂ)) ^ 2 := by
  unfold dampedHelmholtzAlpha
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Exact Fourier symbol `(4 π² ‖ξ‖² + (γ - i k)²)⁻¹ = ((4 π² ‖ξ‖² - k² + γ²) - i (2 k γ))⁻¹`
of the damped outgoing 3D Helmholtz operator `(-Δ - (k + i γ)²)⁻¹`. -/
def dampedHelmholtzSymbol (k γ : ℝ) (ξ : R3) : ℂ :=
  (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + (dampedHelmholtzAlpha k γ) ^ 2)⁻¹

theorem dampedHelmholtzSymbol_denom_eq (k γ : ℝ) (ξ : R3) :
    (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + (dampedHelmholtzAlpha k γ) ^ 2) =
      (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2 + γ ^ 2 : ℝ) : ℂ)) -
        Complex.I * (((2 * k * γ : ℝ) : ℂ)) := by
  unfold dampedHelmholtzAlpha
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem dampedHelmholtzSymbol_eq_re_add_I_im {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ) (ξ : R3) :
    let A : ℝ := 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2 + γ ^ 2
    let D : ℝ := A ^ 2 + (2 * k * γ) ^ 2
    dampedHelmholtzSymbol k γ ξ =
      (((A / D : ℝ) : ℂ)) + Complex.I * (((2 * k * γ / D : ℝ) : ℂ)) := by
  intro A D
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  unfold dampedHelmholtzSymbol
  rw [dampedHelmholtzSymbol_denom_eq]
  refine inv_eq_of_mul_eq_one_right ?_
  have hmul : (((A : ℝ) : ℂ) - Complex.I * ((2 * k * γ : ℝ) : ℂ)) *
      (((A / D : ℝ) : ℂ) + Complex.I * ((2 * k * γ / D : ℝ) : ℂ)) =
      (((A ^ 2 + (2 * k * γ) ^ 2) / D : ℝ) : ℂ) := by
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hmul]
  have hdiv : (A ^ 2 + (2 * k * γ) ^ 2) / D = 1 := div_self hD_pos.ne'
  rw [hdiv, Complex.ofReal_one]

theorem continuous_dampedHelmholtzSymbol {k γ : ℝ} (hγ : 0 < γ) :
    Continuous (dampedHelmholtzSymbol k γ) := by
  unfold dampedHelmholtzSymbol
  have hden : Continuous (fun ξ : R3 =>
      (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) + (dampedHelmholtzAlpha k γ) ^ 2)) :=
    (Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_norm.pow 2))).add continuous_const
  exact hden.inv₀ fun ξ =>
    four_pi_sq_norm_sq_add_sq_ne_zero (by rw [dampedHelmholtzAlpha_re]; exact hγ) ξ

theorem norm_dampedHelmholtzSymbol_le {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ) (ξ : R3) :
    ‖dampedHelmholtzSymbol k γ ξ‖ ≤ (2 * k * γ)⁻¹ := by
  unfold dampedHelmholtzSymbol
  rw [norm_inv, dampedHelmholtzSymbol_denom_eq]
  have hge : 2 * k * γ ≤ ‖(((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2 + γ ^ 2 : ℝ) : ℂ)) -
      Complex.I * (((2 * k * γ : ℝ) : ℂ))‖ := by
    have him : ((((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2 + γ ^ 2 : ℝ) : ℂ)) -
        Complex.I * (((2 * k * γ : ℝ) : ℂ))).im = -(2 * k * γ) := by
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_add, zero_sub]
    have habs := Complex.abs_im_le_norm ((((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2 + γ ^ 2 : ℝ) : ℂ)) -
      Complex.I * (((2 * k * γ : ℝ) : ℂ)))
    rw [him, abs_neg, abs_of_pos (by positivity)] at habs
    exact habs
  exact inv_anti₀ (by positivity) hge

/-- **Strict Positivity Across the Entire Oscillatory Spectrum (Including the Ewald Sphere
`2 π ‖ξ‖ = k`!):** `0 < ((-i) * dampedHelmholtzSymbol k γ ξ).re` for EVERY `k > 0, γ > 0, ξ`. -/
theorem neg_I_mul_dampedHelmholtzSymbol_re_pos {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ) (ξ : R3) :
    0 < ((-Complex.I) * dampedHelmholtzSymbol k γ ξ).re := by
  rw [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg,
    dampedHelmholtzSymbol_eq_re_add_I_im hk hγ ξ]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re, zero_add]
  positivity

/-- **Full Passive-Quadrant Symbol Accretivity (`γ ≥ k > 0`):**
for EVERY `a ≥ 0, b ≥ 0, ξ ∈ ℝ³`, `0 ≤ ((a - i b) * dampedHelmholtzSymbol k γ ξ).re`! -/
theorem passive_mul_dampedHelmholtzSymbol_re_nonneg {k γ a b : ℝ} (hk : 0 < k) (hγ : 0 < γ)
    (hγk : k ≤ γ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ξ : R3) :
    0 ≤ ((((a : ℂ) - Complex.I * (b : ℂ)) * dampedHelmholtzSymbol k γ ξ)).re := by
  rw [dampedHelmholtzSymbol_eq_re_add_I_im hk hγ ξ]
  simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero,
    Complex.sub_im, Complex.add_re, Complex.add_im, one_mul, zero_add, zero_sub, neg_mul,
    sub_neg_eq_add]
  have hA_nn : 0 ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2 + γ ^ 2 := by
    have hsq : k ^ 2 ≤ γ ^ 2 := sq_le_sq' (by linarith only [hk, hγ]) hγk
    have h1 : 0 ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by positivity
    linarith only [hsq, h1]
  have hD_pos : 0 < (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2 + γ ^ 2) ^ 2 + (2 * k * γ) ^ 2 := by
    positivity
  have h1 : 0 ≤ a * ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2 + γ ^ 2) /
      ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2 + γ ^ 2) ^ 2 + (2 * k * γ) ^ 2)) :=
    mul_nonneg ha (div_nonneg hA_nn hD_pos.le)
  have h2 : 0 ≤ b * (2 * k * γ /
      ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2 + γ ^ 2) ^ 2 + (2 * k * γ) ^ 2)) := by positivity
  linarith only [h1, h2]

/-- **Fourier-Side Oscillatory Damped Outgoing 3D Helmholtz Operator
`(-Δ - (k + i γ)²)⁻¹ : L²(ℝ³) →L[ℂ] L²(ℝ³)`:**
`dampedHelmholtzFourierOp3D hk hγ := 𝓕⁻¹ ∘ M_{dampedHelmholtzSymbol k γ} ∘ 𝓕`. -/
def dampedHelmholtzFourierOp3D {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ) : L2R 3 →L[ℂ] L2R 3 :=
  (fourierInvCLM 3).comp
    ((mulBoundedL2Op (dampedHelmholtzSymbol k γ)
      (continuous_dampedHelmholtzSymbol hγ).aestronglyMeasurable
      (by positivity : 0 ≤ (2 * k * γ)⁻¹)
      (Eventually.of_forall (norm_dampedHelmholtzSymbol_le hk hγ))).comp (fourierCLM 3))

theorem fourier_dampedHelmholtzFourierOp3D {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ) (u : L2R 3) :
    𝓕 (dampedHelmholtzFourierOp3D hk hγ u) =
      mulBoundedL2Op (dampedHelmholtzSymbol k γ)
        (continuous_dampedHelmholtzSymbol hγ).aestronglyMeasurable
        (by positivity : 0 ≤ (2 * k * γ)⁻¹)
        (Eventually.of_forall (norm_dampedHelmholtzSymbol_le hk hγ)) (𝓕 u) := by
  change 𝓕 (𝓕⁻ (_ : L2R 3)) = _
  exact fourier_fourierInv_eq _

theorem norm_dampedHelmholtzFourierOp3D_le {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ) :
    ‖dampedHelmholtzFourierOp3D hk hγ‖ ≤ (2 * k * γ)⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have hiso1 : ‖dampedHelmholtzFourierOp3D hk hγ u‖ = ‖𝓕 (dampedHelmholtzFourierOp3D hk hγ u)‖ :=
    ((Lp.fourierTransformₗᵢ R3 ℂ).norm_map _).symm
  have hiso2 : ‖(𝓕 u : L2R 3)‖ = ‖u‖ := (Lp.fourierTransformₗᵢ R3 ℂ).norm_map u
  rw [hiso1, fourier_dampedHelmholtzFourierOp3D hk hγ u]
  have hle := (mulBoundedL2Op (dampedHelmholtzSymbol k γ)
    (continuous_dampedHelmholtzSymbol hγ).aestronglyMeasurable
    (by positivity : 0 ≤ (2 * k * γ)⁻¹)
    (Eventually.of_forall (norm_dampedHelmholtzSymbol_le hk hγ))).le_opNorm (𝓕 u)
  have hM : ‖mulBoundedL2Op (dampedHelmholtzSymbol k γ)
      (continuous_dampedHelmholtzSymbol hγ).aestronglyMeasurable
      (by positivity : 0 ≤ (2 * k * γ)⁻¹)
      (Eventually.of_forall (norm_dampedHelmholtzSymbol_le hk hγ))‖ ≤ (2 * k * γ)⁻¹ :=
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  calc ‖mulBoundedL2Op _ _ _ _ (𝓕 u)‖
      ≤ (2 * k * γ)⁻¹ * ‖(𝓕 u : L2R 3)‖ :=
        hle.trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
    _ = (2 * k * γ)⁻¹ * ‖u‖ := by rw [hiso2]

/-- **Master Plancherel Accretivity of `z • dampedHelmholtzFourierOp3D hk hγ` on `L²(ℝ³)`:**
whenever `∀ ξ, 0 ≤ (z * dampedHelmholtzSymbol k γ ξ).re`, proves
`0 ≤ (inner ℂ u ((z • dampedHelmholtzFourierOp3D hk hγ) u)).re` for every `u ∈ L²(ℝ³)`! -/
theorem re_inner_smul_dampedHelmholtzFourierOp3D_nonneg {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ)
    (z : ℂ) (hz : ∀ ξ : R3, 0 ≤ (z * dampedHelmholtzSymbol k γ ξ).re) (u : L2R 3) :
    0 ≤ (inner ℂ u ((z • dampedHelmholtzFourierOp3D hk hγ) u)).re := by
  rw [smul_apply, ← Lp.inner_fourier_eq u (z • dampedHelmholtzFourierOp3D hk hγ u),
    FourierTransform.fourier_smul, fourier_dampedHelmholtzFourierOp3D hk hγ u, L2.inner_def]
  let M_op := mulBoundedL2Op (dampedHelmholtzSymbol k γ)
    (continuous_dampedHelmholtzSymbol hγ).aestronglyMeasurable
    (by positivity : 0 ≤ (2 * k * γ)⁻¹)
    (Eventually.of_forall (norm_dampedHelmholtzSymbol_le hk hγ))
  have hint : Integrable (fun ξ : R3 =>
      inner ℂ ((𝓕 u : L2R 3) ξ) ((z • M_op (𝓕 u) : L2R 3) ξ)) volume :=
    L2.integrable_inner _ _
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint]
  refine integral_nonneg_of_ae ?_
  filter_upwards [Lp.coeFn_smul z (M_op (𝓕 u)),
    mulBoundedL2Op_coeFn (dampedHelmholtzSymbol k γ)
      (continuous_dampedHelmholtzSymbol hγ).aestronglyMeasurable
      (by positivity : 0 ≤ (2 * k * γ)⁻¹)
      (Eventually.of_forall (norm_dampedHelmholtzSymbol_le hk hγ)) (𝓕 u)] with ξ hsmul hM
  simp only [Complex.reCLM_apply, hsmul, Pi.smul_apply, smul_eq_mul, RCLike.inner_apply,
    Pi.zero_apply]
  dsimp only [M_op]
  rw [hM]
  have heq : z * (dampedHelmholtzSymbol k γ ξ * (𝓕 u : L2R 3) ξ) *
      (starRingEnd ℂ) ((𝓕 u : L2R 3) ξ) =
      (z * dampedHelmholtzSymbol k γ ξ) * (((‖(𝓕 u : L2R 3) ξ‖ ^ 2 : ℝ) : ℂ)) := by
    have hcm : (𝓕 u : L2R 3) ξ * (starRingEnd ℂ) ((𝓕 u : L2R 3) ξ) =
        (((‖(𝓕 u : L2R 3) ξ‖ ^ 2 : ℝ) : ℂ)) := by
      rw [mul_comm, Complex.conj_mul']
      push_cast
      ring
    calc z * (dampedHelmholtzSymbol k γ ξ * (𝓕 u : L2R 3) ξ) *
            (starRingEnd ℂ) ((𝓕 u : L2R 3) ξ)
        = (z * dampedHelmholtzSymbol k γ ξ) *
            ((𝓕 u : L2R 3) ξ * (starRingEnd ℂ) ((𝓕 u : L2R 3) ξ)) := by ring
      _ = (z * dampedHelmholtzSymbol k γ ξ) * (((‖(𝓕 u : L2R 3) ξ‖ ^ 2 : ℝ) : ℂ)) := by
            rw [hcm]
  rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonneg (hz ξ) (sq_nonneg _)

/-- **Unconditional Oscillatory Absorbing Accretivity (`∀ k > 0, ∀ γ > 0` arbitrarily tiny!):**
`0 ≤ Re ⟨u, (-i) • H_{k,γ} u⟩` for every `u ∈ L²(ℝ³)`. -/
theorem re_inner_neg_I_smul_dampedHelmholtzFourierOp3D_nonneg {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ)
    (u : L2R 3) :
    0 ≤ (inner ℂ u (((-Complex.I) • dampedHelmholtzFourierOp3D hk hγ) u)).re :=
  re_inner_smul_dampedHelmholtzFourierOp3D_nonneg hk hγ (-Complex.I)
    (fun ξ => (neg_I_mul_dampedHelmholtzSymbol_re_pos hk hγ ξ).le) u

/-- **Full Passive-Quadrant Oscillatory Accretivity (`γ ≥ k > 0`, `a ≥ 0, b ≥ 0`):**
`0 ≤ Re ⟨u, (a - i b) • H_{k,γ} u⟩` for every `u ∈ L²(ℝ³)`. -/
theorem re_inner_passive_smul_dampedHelmholtzFourierOp3D_nonneg {k γ a b : ℝ} (hk : 0 < k)
    (hγ : 0 < γ) (hγk : k ≤ γ) (ha : 0 ≤ a) (hb : 0 ≤ b) (u : L2R 3) :
    0 ≤ (inner ℂ u ((((a : ℂ) - Complex.I * (b : ℂ)) •
      dampedHelmholtzFourierOp3D hk hγ) u)).re :=
  re_inner_smul_dampedHelmholtzFourierOp3D_nonneg hk hγ ((a : ℂ) - Complex.I * (b : ℂ))
    (passive_mul_dampedHelmholtzSymbol_re_nonneg hk hγ hγk ha hb) u

/-- **Real-Space Damped 3D Helmholtz Volume Integral `L²(ℝ³) → L^∞(X)`:**
`x ↦ ∫ y in X, dampedGreen3D (γ - i k) (x - y) * f y`. -/
def dampedHelmholtzL2ToLInfRaw (k γ : ℝ) (X : Set R3) (f : L2R 3) (x : R3) : ℂ :=
  ∫ y in X, dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) * f y

theorem integrable_dampedGreen3D_mul_L2 {k γ R : ℝ} (hγ : 0 < γ) (hR : 0 < R)
    {X : Set R3} (hX : MeasurableSet X) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (f : L2R 3) {x : R3} (hx : x ∈ X) :
    IntegrableOn (fun y : R3 => dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) * f y) X volume ∧
      ‖dampedHelmholtzL2ToLInfRaw k γ X f x‖ ≤ Real.sqrt (R / (2 * Real.pi)) * ‖f‖ := by
  have hyuk := integrable_yukawaGreen3D_mul_L2 hγ hR hX hXsub f hx
  have hmeas : AEStronglyMeasurable
      (fun y : R3 => dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) * f y)
      ((volume : Measure R3).restrict X) :=
    (((measurable_dampedGreen3D (dampedHelmholtzAlpha k γ)).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable f).restrict
  have hint : IntegrableOn
      (fun y : R3 => dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) * f y) X volume := by
    refine Integrable.mono hyuk.1 hmeas ?_
    filter_upwards with y
    rw [norm_mul, norm_mul, norm_dampedGreen3D_eq_yukawa, dampedHelmholtzAlpha_re]
  refine ⟨hint, ?_⟩
  unfold dampedHelmholtzL2ToLInfRaw
  calc ‖∫ y in X, dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) * f y‖
      ≤ ∫ y in X, ‖dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) * f y‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ y in X, ‖yukawaGreen3D γ (x - y) * f y‖ := by
        refine setIntegral_congr_fun hX fun y _ => ?_
        rw [norm_mul, norm_mul, norm_dampedGreen3D_eq_yukawa, dampedHelmholtzAlpha_re]
    _ ≤ Real.sqrt (R / (2 * Real.pi)) * ‖f‖ := by
        have h2 : ∫ y in X, ‖yukawaGreen3D γ (x - y) * f y‖ ≤
            Real.sqrt (R / (2 * Real.pi)) * ‖f‖ := by
          have hmeas_g : AEStronglyMeasurable
              (fun y : R3 => ((‖(f : R3 → ℂ) y‖ : ℝ) : ℂ)) volume :=
            Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f).norm
          have heq_norm : eLpNorm (fun y : R3 => ((‖(f : R3 → ℂ) y‖ : ℝ) : ℂ)) 2 volume =
              eLpNorm (f : R3 → ℂ) 2 volume :=
            eLpNorm_congr_norm_ae hmeas_g (Lp.aestronglyMeasurable f) (Eventually.of_forall fun y =>
              by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)])
          have hmem : MemLp (fun y : R3 => ((‖(f : R3 → ℂ) y‖ : ℝ) : ℂ)) 2 volume := by
            rw [memLp_iff, heq_norm]
            exact (Lp.memLp f).eLpNorm_lt_top
          let g : L2R 3 := hmem.toLp _
          have hg_ae : (g : R3 → ℂ) =ᵐ[volume] fun y => ((‖(f : R3 → ℂ) y‖ : ℝ) : ℂ) :=
            hmem.coeFn_toLp
          have hg_norm : ‖g‖ = ‖f‖ := by
            dsimp only [g]
            rw [Lp.norm_toLp, Lp.norm_def, heq_norm]
          have hg_bd := (integrable_yukawaGreen3D_mul_L2 hγ hR hX hXsub g hx).2
          rw [hg_norm] at hg_bd
          have heq_int : ∫ y in X, ‖yukawaGreen3D γ (x - y) * f y‖ =
              (yukawaL2ToLInfRaw γ X g x).re := by
            unfold yukawaL2ToLInfRaw
            have hg_int := (integrable_yukawaGreen3D_mul_L2 hγ hR hX hXsub g hx).1
            rw [← Complex.reCLM_apply,
              ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hg_int]
            refine integral_congr_ae ?_
            filter_upwards [ae_restrict_of_ae hg_ae] with y hy
            rw [Complex.reCLM_apply, hy, norm_mul, norm_yukawaGreen3D_eq_re, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          rw [heq_int]
          exact (Complex.re_le_norm _).trans hg_bd
        exact h2

theorem memLp_dampedHelmholtzL2ToLInfRaw {k γ R : ℝ} (hγ : 0 < γ) (hR : 0 < R)
    {X : Set R3} (hX : MeasurableSet X) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (f : L2R 3) :
    MemLp (dampedHelmholtzL2ToLInfRaw k γ X f) ∞ ((volume : Measure R3).restrict X) := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hmeas : AEStronglyMeasurable (dampedHelmholtzL2ToLInfRaw k γ X f) μX := by
    have hG_prod : Measurable (fun p : R3 × R3 =>
        dampedGreen3D (dampedHelmholtzAlpha k γ) (p.1 - p.2)) :=
      (measurable_dampedGreen3D _).comp (measurable_fst.sub measurable_snd)
    have hf_prod : AEStronglyMeasurable (fun p : R3 × R3 => (f : R3 → ℂ) p.2) (μX.prod μX) :=
      (Lp.aestronglyMeasurable f).restrict.comp_snd
    exact (hG_prod.aestronglyMeasurable.mul hf_prod).integral_prod_right'
  have hae : ∀ᵐ x ∂μX,
      ‖dampedHelmholtzL2ToLInfRaw k γ X f x‖ ≤ Real.sqrt (R / (2 * Real.pi)) * ‖f‖ := by
    filter_upwards [ae_restrict_mem hX] with x hx
    exact (integrable_dampedGreen3D_mul_L2 hγ hR hX hXsub f hx).2
  rw [MemLp, eLpNorm_exponent_top hmeas]
  exact lt_of_le_of_lt (eLpNormEssSup_le_of_ae_bound hae) ENNReal.ofReal_lt_top

/-- **Bounded Damped Outgoing 3D Helmholtz `L²(ℝ³) →L[ℂ] L^∞(X)` Volume-Integral Propagator**
(`‖dampedHelmholtzL2ToLInfOp‖ ≤ √(R / (2π))`). -/
def dampedHelmholtzL2ToLInfOp {k γ R : ℝ} (hγ : 0 < γ) {X : Set R3} (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) : L2R 3 →L[ℂ] LInfR3 X :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        (memLp_dampedHelmholtzL2ToLInfRaw hγ hR hX hXsub f).toLp
          (dampedHelmholtzL2ToLInfRaw k γ X f)
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [
          (memLp_dampedHelmholtzL2ToLInfRaw hγ hR hX hXsub (f + g)).coeFn_toLp,
          Lp.coeFn_add
            ((memLp_dampedHelmholtzL2ToLInfRaw hγ hR hX hXsub f).toLp
              (dampedHelmholtzL2ToLInfRaw k γ X f))
            ((memLp_dampedHelmholtzL2ToLInfRaw hγ hR hX hXsub g).toLp
              (dampedHelmholtzL2ToLInfRaw k γ X g)),
          (memLp_dampedHelmholtzL2ToLInfRaw hγ hR hX hXsub f).coeFn_toLp,
          (memLp_dampedHelmholtzL2ToLInfRaw hγ hR hX hXsub g).coeFn_toLp,
          ae_restrict_mem hX] with x h1 h2 h3 h4 hx
        rw [h1, h2, Pi.add_apply, h3, h4]
        unfold dampedHelmholtzL2ToLInfRaw
        have hcongr : (fun y : R3 => dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) * (f + g) y)
            =ᵐ[(volume : Measure R3).restrict X]
            fun y : R3 => dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) * f y +
              dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) * g y := by
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_add f g)] with y hy
          rw [hy, Pi.add_apply, mul_add]
        rw [integral_congr_ae hcongr,
          integral_add (integrable_dampedGreen3D_mul_L2 hγ hR hX hXsub f hx).1
            (integrable_dampedGreen3D_mul_L2 hγ hR hX hXsub g hx).1]
      map_smul' := fun c f => by
        apply Lp.ext
        simp only [RingHom.id_apply]
        filter_upwards [
          (memLp_dampedHelmholtzL2ToLInfRaw hγ hR hX hXsub (c • f)).coeFn_toLp,
          Lp.coeFn_smul c
            ((memLp_dampedHelmholtzL2ToLInfRaw hγ hR hX hXsub f).toLp
              (dampedHelmholtzL2ToLInfRaw k γ X f)),
          (memLp_dampedHelmholtzL2ToLInfRaw hγ hR hX hXsub f).coeFn_toLp] with x h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
        unfold dampedHelmholtzL2ToLInfRaw
        have hcongr : (fun y : R3 => dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) * (c • f) y)
            =ᵐ[(volume : Measure R3).restrict X]
            fun y : R3 => c * (dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) * f y) := by
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c f)] with y hy
          rw [hy, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hcongr, integral_const_mul] }
    (Real.sqrt (R / (2 * Real.pi)))
    fun f => by
      change ‖(memLp_dampedHelmholtzL2ToLInfRaw hγ hR hX hXsub f).toLp
        (dampedHelmholtzL2ToLInfRaw k γ X f)‖ ≤ _
      rw [Lp.norm_toLp, eLpNorm_exponent_top
        (memLp_dampedHelmholtzL2ToLInfRaw hγ hR hX hXsub f).aestronglyMeasurable]
      have hae : ∀ᵐ x ∂((volume : Measure R3).restrict X),
          ‖dampedHelmholtzL2ToLInfRaw k γ X f x‖ ≤ Real.sqrt (R / (2 * Real.pi)) * ‖f‖ := by
        filter_upwards [ae_restrict_mem hX] with x hx
        exact (integrable_dampedGreen3D_mul_L2 hγ hR hX hXsub f hx).2
      calc (eLpNormEssSup (dampedHelmholtzL2ToLInfRaw k γ X f)
            ((volume : Measure R3).restrict X)).toReal
          ≤ (ENNReal.ofReal (Real.sqrt (R / (2 * Real.pi)) * ‖f‖)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hae)
        _ = Real.sqrt (R / (2 * Real.pi)) * ‖f‖ := ENNReal.toReal_ofReal (by positivity)

theorem dampedHelmholtzL2ToLInfOp_coeFn {k γ R : ℝ} (hγ : 0 < γ) {X : Set R3}
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (f : L2R 3) :
    (dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR hXsub f : R3 → ℂ)
      =ᵐ[(volume : Measure R3).restrict X] dampedHelmholtzL2ToLInfRaw k γ X f := by
  simp only [dampedHelmholtzL2ToLInfOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  exact (memLp_dampedHelmholtzL2ToLInfRaw hγ hR hX hXsub f).coeFn_toLp

theorem norm_dampedHelmholtzL2ToLInfOp_le {k γ R : ℝ} (hγ : 0 < γ) {X : Set R3}
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    ‖dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR hXsub‖ ≤ Real.sqrt (R / (2 * Real.pi)) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

/-- **Real-Space Convolution Agreement with `dampedHelmholtzFourierOp3D` for every
`f ∈ L¹(ℝ³) ∩ L²(ℝ³)`:** via domination by `yukawaConv_memLp_and_eq_fourierOp`,
`Real.fourier_mul_convolution_eq`, and `fourier_dampedGreen3D`! -/
theorem dampedHelmholtzConv_memLp_and_eq_fourierOp {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ)
    {f : R3 → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    let g : R3 → ℂ := fun x => ∫ y : R3, dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) * f y
    Integrable g volume ∧ MemLp g 2 volume ∧
      (∀ hg2 : MemLp g 2 volume, hg2.toLp g = dampedHelmholtzFourierOp3D hk hγ (hf2.toLp f)) := by
  intro g
  have hα_re : 0 < (dampedHelmholtzAlpha k γ).re := by rw [dampedHelmholtzAlpha_re]; exact hγ
  have hG1 : Integrable (dampedGreen3D (dampedHelmholtzAlpha k γ)) volume :=
    integrable_dampedGreen3D hα_re
  have hconv_eq : g = f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
      dampedGreen3D (dampedHelmholtzAlpha k γ) := by
    ext x
    simp only [g, MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
    congr with y
    exact mul_comm _ _
  have hg1 : Integrable g volume := by
    rw [hconv_eq]
    exact hf1.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hG1
  have hg2 : MemLp g 2 volume := by
    let f_abs : R3 → ℂ := fun y => ((‖f y‖ : ℝ) : ℂ)
    have hfa1 : Integrable f_abs volume :=
      Complex.ofRealCLM.integrable_comp hf1.norm
    have hfa2 : MemLp f_abs 2 volume := by
      have heq : eLpNorm f_abs 2 volume = eLpNorm f 2 volume :=
        eLpNorm_congr_norm_ae hfa1.aestronglyMeasurable hf2.aestronglyMeasurable
          (Eventually.of_forall fun y => by
            dsimp only [f_abs]
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)])
      rw [memLp_iff, heq]
      exact hf2.eLpNorm_lt_top
    have hyuk2 : MemLp (fun x : R3 => ∫ y : R3, yukawaGreen3D γ (x - y) * f_abs y) 2 volume :=
      (yukawaConv_memLp_and_eq_fourierOp hγ hfa1 hfa2).2.1
    refine hyuk2.mono hg1.aestronglyMeasurable ?_
    filter_upwards [hfa1.ae_convolution_exists (ContinuousLinearMap.mul ℂ ℂ)
      (integrable_yukawaGreen3D hγ)] with x hx_int
    have hInt_fa : Integrable (fun y : R3 => yukawaGreen3D γ (x - y) * f_abs y) volume := by
      refine hx_int.congr (Eventually.of_forall fun y => ?_)
      simp [ContinuousLinearMap.mul_apply', mul_comm]
    have hre_eq : ∫ y : R3, ‖dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) * f y‖ =
        (∫ y : R3, yukawaGreen3D γ (x - y) * f_abs y).re := by
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hInt_fa]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only [f_abs]
      rw [Complex.reCLM_apply, norm_mul, norm_dampedGreen3D_eq_yukawa, dampedHelmholtzAlpha_re,
        norm_yukawaGreen3D_eq_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
    calc ‖g x‖
        ≤ ∫ y : R3, ‖dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) * f y‖ :=
          norm_integral_le_integral_norm _
      _ = (∫ y : R3, yukawaGreen3D γ (x - y) * f_abs y).re := hre_eq
      _ ≤ ‖∫ y : R3, yukawaGreen3D γ (x - y) * f_abs y‖ := Complex.re_le_norm _
  refine ⟨hg1, hg2, fun hg2' => ?_⟩
  apply (Lp.fourierTransformₗᵢ R3 ℂ).injective
  change 𝓕 (hg2'.toLp g) = 𝓕 (dampedHelmholtzFourierOp3D hk hγ (hf2.toLp f))
  rw [fourier_dampedHelmholtzFourierOp3D hk hγ (hf2.toLp f)]
  apply Lp.ext
  filter_upwards [(fourier_ae_eq_L2_Rd hg1 hg2').symm,
    (fourier_ae_eq_L2_Rd hf1 hf2).symm,
    mulBoundedL2Op_coeFn (dampedHelmholtzSymbol k γ)
      (continuous_dampedHelmholtzSymbol hγ).aestronglyMeasurable
      (by positivity : 0 ≤ (2 * k * γ)⁻¹)
      (Eventually.of_forall (norm_dampedHelmholtzSymbol_le hk hγ)) (𝓕 (hf2.toLp f))]
    with ξ hFg hFf hM
  rw [hFg, hM, hFf, hconv_eq, Real.fourier_mul_convolution_eq hf1 hG1 ξ,
    fourier_dampedGreen3D hα_re ξ, mul_comm]
  rfl

end DampedHelmholtzOperator3D

/-!
## Section 3: Literal Oscillatory Damped 3D Helmholtz PDE, Unconditional Non-Resonance, &
Zero-Hypothesis Arbitrary-`B` Infinite-Dimensional Beyond-Born Continuation
-/

section DampedHelmholtzBeyondBornSystem3D

/-- Whole-space damped outgoing 3D Helmholtz volume potential
`x ↦ ω² ∫_{y ∈ X} G_{γ - i k}(x - y) · (η(y) u(y)) dy`. -/
def dampedHelmholtzVolumeRaw (k γ ω : ℝ) {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfR3 X) (x : R3) : ℂ :=
  ((ω ^ 2 : ℝ) : ℂ) *
    ∫ y in X, dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) * ((η : L2R 3) y * u y)

private def schwartzTranslateDamped (y : R3) (φ : 𝓢(R3, ℂ)) : 𝓢(R3, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ
    (g := fun z : R3 => y + z)
    ((Function.HasTemperateGrowth.const y).add Function.HasTemperateGrowth.id)
    (isometry_add_left y).antilipschitzWith φ

private theorem schwartzTranslateDamped_apply (y : R3) (φ : 𝓢(R3, ℂ)) (z : R3) :
    schwartzTranslateDamped y φ z = φ (y + z) := rfl

private theorem schwartzTranslateDamped_laplacian_apply (y : R3) (φ : 𝓢(R3, ℂ)) (z : R3) :
    Δ (schwartzTranslateDamped y φ) z = Δ φ (y + z) := by
  rw [SchwartzMap.laplacian_apply, SchwartzMap.laplacian_apply,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfun : (schwartzTranslateDamped y φ : R3 → ℂ) = fun w => φ (y + w) := rfl
  rw [hfun, iteratedFDeriv_comp_add_left 2 y z]

/-- **Literal Whole-Space Distributional Damped Outgoing 3D Helmholtz PDE:**
`∫ x : R3, dampedHelmholtzVolumeRaw k γ ω η u x * (Δ φ x + (k + i γ)² φ x) =
  -ω² ∫ y in X, (η(y) u(y)) φ(y)`
for EVERY wavenumber `k : ℝ`, EVERY damping `γ > 0`, EVERY frequency scale `ω : ℝ`,
EVERY bounded measurable `X ⊆ closedBall 0 R`, EVERY `η ∈ SupportedL2 X hX`, `u ∈ L^∞(X)`,
and EVERY Schwartz test function `φ ∈ 𝓢(ℝ³, ℂ)`! -/
theorem dampedHelmholtz_volumeRaw_distributional (k : ℝ) {γ : ℝ} (hγ : 0 < γ) (ω : ℝ)
    {X : Set R3} {hX : MeasurableSet X} {R : ℝ} (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) (φ : 𝓢(R3, ℂ)) :
    ∫ x : R3, dampedHelmholtzVolumeRaw k γ ω η u x *
        (Δ φ x + ((k : ℂ) + Complex.I * (γ : ℂ)) ^ 2 * φ x) =
      -((ω ^ 2 : ℝ) : ℂ) * ∫ y in X, ((η : L2R 3) y * u y) * φ y := by
  set α : ℂ := dampedHelmholtzAlpha k γ
  have hα_re : 0 < α.re := by dsimp only [α]; rw [dampedHelmholtzAlpha_re]; exact hγ
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have hρ_int : Integrable (fun y : R3 => (η : L2R 3) y * u y) μX :=
    (integrable_eta_mul_u_X hXfin η u).1
  let ψ : 𝓢(R3, ℂ) := Δ φ - (α ^ 2) • φ
  have hψ_apply : ∀ x : R3, ψ x = Δ φ x + ((k : ℂ) + Complex.I * (γ : ℂ)) ^ 2 * φ x := fun x => by
    simp only [ψ, sub_apply, smul_apply, smul_eq_mul]
    rw [← neg_dampedHelmholtzAlpha_sq k γ]
    ring
  let K : R3 × R3 → ℂ := fun p =>
    dampedGreen3D α (p.1 - p.2) * ((η : L2R 3) p.2 * u p.2) * ψ p.1
  have hK_meas : AEStronglyMeasurable K ((volume : Measure R3).prod μX) := by
    have h1 : AEStronglyMeasurable (fun p : R3 × R3 => dampedGreen3D α (p.1 - p.2))
        ((volume : Measure R3).prod μX) :=
      ((measurable_dampedGreen3D α).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun p : R3 × R3 => (η : L2R 3) p.2 * u p.2)
        ((volume : Measure R3).prod μX) := hρ_int.aestronglyMeasurable.comp_snd
    have h3 : AEStronglyMeasurable (fun p : R3 × R3 => ψ p.1) ((volume : Measure R3).prod μX) :=
      (ψ.continuous.comp continuous_fst).aestronglyMeasurable
    exact (h1.mul h2).mul h3
  let C_ψ : ℝ := SchwartzMap.seminorm ℝ 0 0 ψ
  have hCψ_nn : 0 ≤ C_ψ := apply_nonneg _ _
  have hG1 : Integrable (dampedGreen3D α) volume := integrable_dampedGreen3D hα_re
  have hinner_bd : ∀ y : R3,
      Integrable (fun x : R3 => ‖dampedGreen3D α (x - y)‖ * ‖ψ x‖) volume ∧
        ∫ x : R3, ‖dampedGreen3D α (x - y)‖ * ‖ψ x‖ ≤ C_ψ * γ⁻¹ ^ 2 := fun y => by
    have hdom : Integrable (fun x : R3 => C_ψ * ‖dampedGreen3D α (x - y)‖) volume :=
      (hG1.comp_sub_right y).norm.const_mul C_ψ
    have hG_m : AEStronglyMeasurable (fun x : R3 => ‖dampedGreen3D α (x - y)‖) volume :=
      ((measurable_dampedGreen3D α).comp
        (measurable_id.sub measurable_const)).norm.aestronglyMeasurable
    have hmeas_x : AEStronglyMeasurable (fun x : R3 => ‖dampedGreen3D α (x - y)‖ * ‖ψ x‖)
        volume := hG_m.mul ψ.continuous.norm.aestronglyMeasurable
    have hle_pt : ∀ x : R3, ‖dampedGreen3D α (x - y)‖ * ‖ψ x‖ ≤ C_ψ * ‖dampedGreen3D α (x - y)‖ :=
      fun x => by
        rw [mul_comm C_ψ]
        exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ ψ x) (norm_nonneg _)
    have hint_x : Integrable (fun x : R3 => ‖dampedGreen3D α (x - y)‖ * ‖ψ x‖) volume := by
      refine hdom.mono' hmeas_x (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact hle_pt x
    refine ⟨hint_x, ?_⟩
    calc ∫ x : R3, ‖dampedGreen3D α (x - y)‖ * ‖ψ x‖
        ≤ ∫ x : R3, C_ψ * ‖dampedGreen3D α (x - y)‖ :=
          integral_mono hint_x hdom hle_pt
      _ = C_ψ * ∫ x : R3, ‖dampedGreen3D α (x - y)‖ := integral_const_mul _ _
      _ = C_ψ * ∫ z : R3, ‖dampedGreen3D α z‖ := by
          rw [integral_sub_right_eq_self (fun z : R3 => ‖dampedGreen3D α z‖) y]
      _ = C_ψ * ∫ z : R3, ‖yukawaGreen3D γ z‖ := by
          congr 1; refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          dsimp only
          rw [norm_dampedGreen3D_eq_yukawa, dampedHelmholtzAlpha_re]
      _ = C_ψ * γ⁻¹ ^ 2 := by rw [integral_norm_yukawaGreen3D hγ]
  have hK_int : Integrable K ((volume : Measure R3).prod μX) := by
    rw [integrable_prod_iff' hK_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards with y
      have h1 := ((hinner_bd y).1.const_mul ‖(η : L2R 3) y * u y‖)
      have hGx_m : AEStronglyMeasurable (fun x : R3 => dampedGreen3D α (x - y)) volume :=
        ((measurable_dampedGreen3D α).comp
          (measurable_id.sub measurable_const)).aestronglyMeasurable
      have hmeas_x : AEStronglyMeasurable (fun x : R3 => K (x, y)) volume := by
        dsimp only [K]
        exact (hGx_m.mul aestronglyMeasurable_const).mul ψ.continuous.aestronglyMeasurable
      refine h1.mono' hmeas_x (Eventually.of_forall fun x => ?_)
      dsimp only [K]; rw [norm_mul, norm_mul]
      linarith only [show ‖dampedGreen3D α (x - y)‖ * ‖(η : L2R 3) y * u y‖ * ‖ψ x‖ =
          ‖(η : L2R 3) y * u y‖ * (‖dampedGreen3D α (x - y)‖ * ‖ψ x‖) by ring]
    · have hmeas_y : AEStronglyMeasurable (fun y : R3 => ∫ x : R3, ‖K (x, y)‖) μX :=
        hK_meas.norm.prod_swap.integral_prod_right'
      refine (hρ_int.norm.const_mul (C_ψ * γ⁻¹ ^ 2)).mono' hmeas_y ?_
      filter_upwards with y
      have hpull : ∫ x : R3, ‖K (x, y)‖ =
          ‖(η : L2R 3) y * u y‖ * ∫ x : R3, ‖dampedGreen3D α (x - y)‖ * ‖ψ x‖ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only [K]; rw [norm_mul, norm_mul]; ring
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), hpull,
        mul_comm (C_ψ * γ⁻¹ ^ 2)]
      exact mul_le_mul_of_nonneg_left (hinner_bd y).2 (norm_nonneg _)
  have hK_eq_lhs : ∫ x : R3, dampedHelmholtzVolumeRaw k γ ω η u x *
        (Δ φ x + ((k : ℂ) + Complex.I * (γ : ℂ)) ^ 2 * φ x) =
      ((ω ^ 2 : ℝ) : ℂ) * ∫ x : R3, ∫ y, K (x, y) ∂μX := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [K]
    unfold dampedHelmholtzVolumeRaw
    rw [← hψ_apply x, mul_assoc, ← integral_mul_const]
  rw [hK_eq_lhs, integral_integral_swap hK_int]
  have hinner_eval : ∀ y : R3, ∫ x : R3, K (x, y) = -(((η : L2R 3) y * u y) * φ y) := fun y => by
    have hpull : ∫ x : R3, K (x, y) =
        ((η : L2R 3) y * u y) * ∫ x : R3, dampedGreen3D α (x - y) * ψ x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [K]; ring
    rw [hpull]
    have hshift : ∫ x : R3, dampedGreen3D α (x - y) * ψ x =
        dampedGreenPairing (schwartzTranslateDamped y φ) α := by
      unfold dampedGreenPairing
      rw [← integral_add_left_eq_self (fun z : R3 => dampedGreen3D α z *
        (Δ (schwartzTranslateDamped y φ) z - α ^ 2 * schwartzTranslateDamped y φ z)) (-y)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [schwartzTranslateDamped_laplacian_apply, schwartzTranslateDamped_apply,
        show -y + x = x - y by abel, show y + (x - y) = x by abel]
      have hψ_eq : ψ x = Δ φ x - α ^ 2 * φ x := by
        simp [ψ, smul_eq_mul]
      rw [hψ_eq]
    rw [hshift, dampedGreenPairing_eq_neg_eval_zero (schwartzTranslateDamped y φ) hα_re,
      schwartzTranslateDamped_apply, add_zero]
    ring
  simp_rw [hinner_eval]
  rw [integral_neg]
  ring

/-- **Bounded Frequency-Scaled Damped Outgoing 3D Helmholtz Bilinear Volume Operator**
`η ↦ u ↦ +ω² · G_{γ - i k} ⋆ (1_X · η · u)` parameterized directly by `ω : ℝ`. -/
def dampedHelmholtzVolumeBilin3D {k γ R : ℝ} (hγ : 0 < γ) {X : Set R3} (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (ω : ℝ) :
    SupportedL2 X hX →L[ℂ] LInfR3 X →L[ℂ] LInfR3 X :=
  LinearMap.mkContinuous
    { toFun := fun η =>
        (((ω ^ 2 : ℝ) : ℂ) • dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR hXsub).comp
          (scatteredSourceOp 0 0 hX η)
      map_add' := fun η₁ η₂ => by
        ext1 u
        simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply]
        have hsrc : scatteredSourceOp 0 0 hX (η₁ + η₂) u =
            scatteredSourceOp 0 0 hX η₁ u + scatteredSourceOp 0 0 hX η₂ u := by
          apply Lp.ext
          filter_upwards [scatteredSourceOp_coeFn 0 0 hX (η₁ + η₂) u,
            Lp.coeFn_add (scatteredSourceOp 0 0 hX η₁ u) (scatteredSourceOp 0 0 hX η₂ u),
            scatteredSourceOp_coeFn 0 0 hX η₁ u,
            scatteredSourceOp_coeFn 0 0 hX η₂ u,
            Lp.coeFn_add (η₁ : L2R 3) (η₂ : L2R 3)] with x h1 h2 h3 h4 hη
          rw [h1, h2, Pi.add_apply, h3, h4]
          by_cases hx : x ∈ X
          · simp only [scatteredSourceFun, Set.indicator_of_mem hx, Submodule.coe_add, hη,
              Pi.add_apply]; ring
          · simp [scatteredSourceFun, Set.indicator_of_notMem hx]
        rw [hsrc, map_add, smul_add]
      map_smul' := fun c η => by
        ext1 u
        simp only [RingHom.id_apply, smul_apply, ContinuousLinearMap.comp_apply]
        have hsrc : scatteredSourceOp 0 0 hX (c • η) u =
            c • scatteredSourceOp 0 0 hX η u := by
          apply Lp.ext
          filter_upwards [scatteredSourceOp_coeFn 0 0 hX (c • η) u,
            Lp.coeFn_smul c (scatteredSourceOp 0 0 hX η u),
            scatteredSourceOp_coeFn 0 0 hX η u,
            Lp.coeFn_smul c (η : L2R 3)] with x h1 h2 h3 hη
          rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
          by_cases hx : x ∈ X
          · simp only [scatteredSourceFun, Set.indicator_of_mem hx, Submodule.coe_smul, hη,
              Pi.smul_apply, smul_eq_mul]; ring
          · simp [scatteredSourceFun, Set.indicator_of_notMem hx]
        rw [hsrc, map_smul, smul_comm] }
    (ω ^ 2 * Real.sqrt (R / (2 * Real.pi)))
    fun η => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      change ‖((ω ^ 2 : ℝ) : ℂ) •
          dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR hXsub (scatteredSourceOp 0 0 hX η u)‖ ≤
        ω ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ω)]
      have h1 : ‖dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR hXsub
            (scatteredSourceOp 0 0 hX η u)‖ ≤
          Real.sqrt (R / (2 * Real.pi)) * (‖η‖ * ‖u‖) := by
        calc ‖dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR hXsub
                (scatteredSourceOp 0 0 hX η u)‖
            ≤ ‖dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR hXsub‖ *
                ‖scatteredSourceOp 0 0 hX η u‖ :=
              (dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR hXsub).le_opNorm _
          _ ≤ Real.sqrt (R / (2 * Real.pi)) * (‖scatteredSourceOp 0 0 hX η‖ * ‖u‖) :=
              mul_le_mul (norm_dampedHelmholtzL2ToLInfOp_le (k := k) hγ hX hR hXsub)
                ((scatteredSourceOp 0 0 hX η).le_opNorm u) (norm_nonneg _) (Real.sqrt_nonneg _)
          _ ≤ Real.sqrt (R / (2 * Real.pi)) * (‖η‖ * ‖u‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (norm_scatteredSourceOp_le 0 0 hX η) (norm_nonneg u))
                (Real.sqrt_nonneg _)
      calc ω ^ 2 * ‖dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR hXsub
              (scatteredSourceOp 0 0 hX η u)‖
          ≤ ω ^ 2 * (Real.sqrt (R / (2 * Real.pi)) * (‖η‖ * ‖u‖)) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg ω)
        _ = ω ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖ := by ring

theorem dampedHelmholtzVolumeBilin3D_apply {k γ R : ℝ} (hγ : 0 < γ) {X : Set R3}
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (ω : ℝ) (η : SupportedL2 X hX) (u : LInfR3 X) :
    dampedHelmholtzVolumeBilin3D (k := k) hγ hX hR hXsub ω η u =
      ((ω ^ 2 : ℝ) : ℂ) •
        dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR hXsub (scatteredSourceOp 0 0 hX η u) := by
  simp only [dampedHelmholtzVolumeBilin3D, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk, ContinuousLinearMap.comp_apply, smul_apply]

theorem norm_dampedHelmholtzVolumeBilin3D_le {k γ R : ℝ} (hγ : 0 < γ) {X : Set R3}
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (ω : ℝ) :
    ‖dampedHelmholtzVolumeBilin3D (k := k) hγ hX hR hXsub ω‖ ≤
      ω ^ 2 * Real.sqrt (R / (2 * Real.pi)) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

theorem norm_dampedHelmholtzVolumeBilin3D_sub_le {k γ R : ℝ} (hγ : 0 < γ) {X : Set R3}
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (r t : ℝ) :
    ‖dampedHelmholtzVolumeBilin3D (k := k) hγ hX hR hXsub r -
        dampedHelmholtzVolumeBilin3D (k := k) hγ hX hR hXsub t‖ ≤
      |r ^ 2 - t ^ 2| * Real.sqrt (R / (2 * Real.pi)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
  rw [sub_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  rw [sub_apply, dampedHelmholtzVolumeBilin3D_apply, dampedHelmholtzVolumeBilin3D_apply]
  have hdiff : ((r ^ 2 : ℝ) : ℂ) •
        dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR hXsub (scatteredSourceOp 0 0 hX η u) -
      ((t ^ 2 : ℝ) : ℂ) •
        dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR hXsub (scatteredSourceOp 0 0 hX η u) =
      (((r ^ 2 - t ^ 2 : ℝ) : ℂ)) •
        dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR hXsub (scatteredSourceOp 0 0 hX η u) := by
    rw [← sub_smul]; congr 1; push_cast; ring
  rw [hdiff, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hop : ‖dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR hXsub
        (scatteredSourceOp 0 0 hX η u)‖ ≤
      Real.sqrt (R / (2 * Real.pi)) * (‖η‖ * ‖u‖) := by
    calc ‖dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR hXsub (scatteredSourceOp 0 0 hX η u)‖
        ≤ ‖dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR hXsub‖ *
            ‖scatteredSourceOp 0 0 hX η u‖ :=
          (dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR hXsub).le_opNorm _
      _ ≤ Real.sqrt (R / (2 * Real.pi)) * (‖scatteredSourceOp 0 0 hX η‖ * ‖u‖) :=
          mul_le_mul (norm_dampedHelmholtzL2ToLInfOp_le (k := k) hγ hX hR hXsub)
            ((scatteredSourceOp 0 0 hX η).le_opNorm u) (norm_nonneg _) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (R / (2 * Real.pi)) * (‖η‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (norm_scatteredSourceOp_le 0 0 hX η) (norm_nonneg u))
            (Real.sqrt_nonneg _)
  calc |r ^ 2 - t ^ 2| * ‖dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR hXsub
          (scatteredSourceOp 0 0 hX η u)‖
      ≤ |r ^ 2 - t ^ 2| * (Real.sqrt (R / (2 * Real.pi)) * (‖η‖ * ‖u‖)) :=
        mul_le_mul_of_nonneg_left hop (abs_nonneg _)
    _ = |r ^ 2 - t ^ 2| * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ * ‖u‖ := by ring

/-- **Literal Oscillatory Damped Outgoing 3D Helmholtz Frequency-Scaled Scattering System**
(`(Δ + (k + i γ)²) u = -ω² (1_X η u)` on `(SupportedL2 X hX, LInfR3 X, L2R 3)` with arbitrary
wavenumber `k > 0`, damping `γ > 0`, incident wavevector `θ : R3`, and partial-spectrum mask `Y`):
- `G(ω)(η) u = +ω² G_{γ - i k} ⋆ (1_X η u)` (literal physical damped Helmholtz volume potential);
- `M(η) u = P_{Yᶜ} (1_X η u e^{-i k ⟨·, θ⟩})` (literal far-field masked measurement);
- `u₀ = e^{i k ⟨·, θ⟩}|_X` (literal incident plane wave). -/
def dampedHelmholtzFreqScaledSystem3D {k γ R : ℝ} (hγ : 0 < γ) (θ : R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : Set R3) (hY : MeasurableSet Y)
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (ω : ℝ) :
    LippmannSchwingerSystem ℂ (SupportedL2 X hX) (LInfR3 X) (L2R 3) where
  G := dampedHelmholtzVolumeBilin3D (k := k) hγ hX hR hXsub ω
  M := helmholtzMaskedMeasBilin k θ hX hY
  u₀ := incidentPlaneWave k θ X

theorem continuousOnSystem_dampedHelmholtzFreqScaledSystem3D {k γ R : ℝ} (hγ : 0 < γ) (θ : R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : Set R3) (hY : MeasurableSet Y)
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    ContinuousOnSystem (dampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub)
      (Set.Icc (0 : ℝ) 1) := by
  intro t ht ε hε
  let C₀ : ℝ := Real.sqrt (R / (2 * Real.pi))
  have hC₀_nn : 0 ≤ C₀ := Real.sqrt_nonneg _
  refine ⟨ε / (2 * (C₀ + 1)), by positivity, fun r hr hrt => ?_⟩
  have hGnorm : ‖(dampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub r).G -
      (dampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub t).G‖ < ε := by
    have hbd := norm_dampedHelmholtzVolumeBilin3D_sub_le (k := k) hγ hX hR hXsub r t
    have hfac : |r ^ 2 - t ^ 2| ≤ 2 * |r - t| := by
      have heq : r ^ 2 - t ^ 2 = (r + t) * (r - t) := by ring
      rw [heq, abs_mul, abs_of_nonneg (by linarith only [ht.1, hr.1])]
      exact mul_le_mul_of_nonneg_right (by linarith only [ht.2, hr.2]) (abs_nonneg _)
    have hlt : 2 * |r - t| * C₀ < ε := by
      have hstep1 : 2 * |r - t| * C₀ ≤ 2 * |r - t| * (C₀ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only) (by positivity)
      have hstep2 : 2 * |r - t| * (C₀ + 1) < 2 * (ε / (2 * (C₀ + 1))) * (C₀ + 1) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hrt two_pos) (by positivity)
      have h2 : 2 * (ε / (2 * (C₀ + 1))) * (C₀ + 1) = ε := by
        have hne : (C₀ + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hne]
      linarith only [hstep1, hstep2, h2]
    exact hbd.trans_lt ((mul_le_mul_of_nonneg_right hfac hC₀_nn).trans_lt hlt)
  have hM_lt : ‖(dampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub r).M -
      (dampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub t).M‖ < ε :=
    norm_sub_self_lt (helmholtzMaskedMeasBilin k θ hX hY) hε
  have hu_lt : ‖(dampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub r).u₀ -
      (dampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub t).u₀‖ < ε :=
    norm_sub_self_lt (incidentPlaneWave k θ X) hε
  unfold systemDist
  exact max_lt (max_lt hGnorm hM_lt) hu_lt

private theorem lInfToSupportedL2ND_coeFn_damped {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : LInfR3 X) :
    ((lInfToSupportedL2ND hX hR hXsub η : SupportedL2 X hX) : L2R 3) =ᵐ[volume]
      X.indicator (η : R3 → ℂ) := by
  have hcoe := lInfToSupportedL2ND_coe hX hR hXsub η
  have h1 := contrastExtL2ND_coeFn hX hR hXsub η
  filter_upwards [h1] with x hx
  rw [hcoe]; exact hx

private theorem ae_norm_indicator_LInfR3_le_damped {X : Set R3} (hX : MeasurableSet X)
    (η : LInfR3 X) :
    ∀ᵐ x ∂(volume : Measure R3), ‖X.indicator (η : R3 → ℂ) x‖ ≤ ‖η‖ := by
  have hres : ∀ᵐ x ∂((volume : Measure R3).restrict X), ‖(η : R3 → ℂ) x‖ ≤ ‖η‖ := by
    have h := ae_le_eLpNormEssSup (f := (η : R3 → ℂ)) (μ := (volume : Measure R3).restrict X)
    filter_upwards [h] with x hx
    have hfin : eLpNormEssSup (η : R3 → ℂ) ((volume : Measure R3).restrict X) ≠ ⊤ := by
      have hm := (Lp.memLp η).eLpNorm_ne_top
      rwa [eLpNorm_exponent_top (Lp.aestronglyMeasurable η)] at hm
    have hη_eq : ‖η‖ = (eLpNormEssSup (η : R3 → ℂ) ((volume : Measure R3).restrict X)).toReal := by
      rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable η)]
    rw [hη_eq]
    have h2 := ENNReal.toReal_mono hfin hx
    rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h2
  filter_upwards [(ae_restrict_iff' hX).mp hres] with x hx
  by_cases hmem : x ∈ X
  · rw [Set.indicator_of_mem hmem]; exact hx hmem
  · rw [Set.indicator_of_notMem hmem, norm_zero]; exact norm_nonneg η

/-- Key intertwining identity on `L²(ℝ³)`:
`scatteredSourceOp 0 0 hX (z • η_σ) ∘ dampedHelmholtzL2ToLInfOp =
  z • M_{1_X σ} ∘ dampedHelmholtzFourierOp3D ∘ P_X`. -/
theorem scatteredSource_comp_dampedHelmholtzL2ToLInf_eq {k γ R : ℝ} (hk : 0 < k) (hγ : 0 < γ)
    {X : Set R3} (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (σ : LInfR3 X)
    (mσ_meas : AEStronglyMeasurable (X.indicator (σ : R3 → ℂ)) volume)
    (mσ_bd : ∀ᵐ x ∂(volume : Measure R3), ‖X.indicator (σ : R3 → ℂ) x‖ ≤ ‖σ‖) :
    (scatteredSourceOp 0 0 hX (lInfToSupportedL2ND hX hR hXsub σ)).comp
        (dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR hXsub) =
      (mulBoundedL2Op (X.indicator (σ : R3 → ℂ)) mσ_meas (norm_nonneg σ) mσ_bd).comp
        ((dampedHelmholtzFourierOp3D hk hγ).comp (spatialProj X hX)) := by
  ext1 f
  have hvolX : volume X < ⊤ := lt_of_le_of_lt (measure_mono hXsub)
    (by rw [volume_closedBall_R3 0 hR.le]; exact ENNReal.ofReal_lt_top)
  let pf : L2R 3 := spatialProj X hX f
  have hpf2 : MemLp (pf : R3 → ℂ) 2 volume := Lp.memLp pf
  have hpf1 : Integrable (pf : R3 → ℂ) volume := by
    have : IsFiniteMeasure ((volume : Measure R3).restrict X) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hvolX⟩
    have hres1 : IntegrableOn (pf : R3 → ℂ) X volume := (hpf2.restrict X).integrable one_le_two
    have hae_ind : (pf : R3 → ℂ) =ᵐ[volume] X.indicator (f : R3 → ℂ) := spatialProj_coeFn X hX f
    have hae_eq : X.indicator (pf : R3 → ℂ) =ᵐ[volume] (pf : R3 → ℂ) := by
      filter_upwards [hae_ind] with y hy
      by_cases hmem : y ∈ X
      · rw [Set.indicator_of_mem hmem]
      · rw [Set.indicator_of_notMem hmem, hy, Set.indicator_of_notMem hmem]
    exact (hres1.integrable_indicator hX).congr hae_eq
  obtain ⟨_, hg2, hg_eq⟩ := dampedHelmholtzConv_memLp_and_eq_fourierOp hk hγ hpf1 hpf2
  have hpf_toLp : hpf2.toLp (pf : R3 → ℂ) = pf := Lp.toLp_coeFn pf hpf2
  have hg_fourier : hg2.toLp _ = dampedHelmholtzFourierOp3D hk hγ pf := by
    rw [hg_eq hg2, hpf_toLp]
  have hconv_eq_raw : ∀ x : R3,
      (∫ y : R3, dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) * pf y) =
        dampedHelmholtzL2ToLInfRaw k γ X f x := fun x => by
    unfold dampedHelmholtzL2ToLInfRaw
    rw [← integral_indicator hX]
    refine integral_congr_ae ?_
    filter_upwards [spatialProj_coeFn X hX f] with y hy
    change dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) * (spatialProj X hX f : R3 → ℂ) y = _
    rw [hy]
    by_cases hmem : y ∈ X
    · simp [Set.indicator_of_mem hmem]
    · simp [Set.indicator_of_notMem hmem]
  have hcoe_X : ∀ᵐ x ∂(volume : Measure R3), x ∈ X →
      (dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR hXsub f : R3 → ℂ) x =
        (dampedHelmholtzFourierOp3D hk hγ pf : R3 → ℂ) x := by
    have h1 := (ae_restrict_iff' hX).mp (dampedHelmholtzL2ToLInfOp_coeFn (k := k) hγ hX hR hXsub f)
    have h2 : (dampedHelmholtzFourierOp3D hk hγ pf : R3 → ℂ) =ᵐ[volume]
        fun x => ∫ y : R3, dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) * pf y := by
      rw [← hg_fourier]; exact hg2.coeFn_toLp
    filter_upwards [h1, h2] with x hx1 hx2 hmem
    rw [hx1 hmem, hx2, hconv_eq_raw x]
  apply Lp.ext
  change (scatteredSourceOp 0 0 hX (lInfToSupportedL2ND hX hR hXsub σ)
      (dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR hXsub f) : R3 → ℂ) =ᵐ[volume]
    (mulBoundedL2Op (X.indicator (σ : R3 → ℂ)) mσ_meas (norm_nonneg σ) mσ_bd
      (dampedHelmholtzFourierOp3D hk hγ (spatialProj X hX f)) : R3 → ℂ)
  filter_upwards [scatteredSourceOp_coeFn 0 0 hX (lInfToSupportedL2ND hX hR hXsub σ)
      (dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR hXsub f),
    mulBoundedL2Op_coeFn (X.indicator (σ : R3 → ℂ)) mσ_meas (norm_nonneg σ) mσ_bd
      (dampedHelmholtzFourierOp3D hk hγ (spatialProj X hX f)),
    lInfToSupportedL2ND_coeFn_damped hX hR hXsub σ, hcoe_X] with x h1 h2 hσx hux
  rw [h1, h2]
  by_cases hx : x ∈ X
  · simp only [scatteredSourceFun, Set.indicator_of_mem hx, planeWaveFun, neg_zero,
      inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    rw [hσx, Set.indicator_of_mem hx, hux hx]
  · simp [scatteredSourceFun, Set.indicator_of_notMem hx]

private theorem norm_I_smul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (x : E) :
    ‖Complex.I • x‖ = ‖x‖ := by
  rw [norm_smul, Complex.norm_I, one_mul]

private theorem isUnit_one_sub_comp_of_accretive_factor
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    (a : H →L[ℂ] U) (b : U →L[ℂ] H) (R_op A_op P_op : H →L[ℂ] H)
    {ω r_R r_A : ℝ} (hrR : 0 ≤ r_R)
    (hR_norm : ‖R_op‖ ≤ r_R) (hA_norm : ‖A_op‖ ≤ r_A) (hP_norm : ‖P_op‖ ≤ 1)
    (hA_acc : ∀ u : H, 0 ≤ (inner ℂ u (A_op u)).re)
    (hR_symm : ∀ u v : H, inner ℂ (R_op u) v = inner ℂ u (R_op v))
    (hPR : P_op.comp R_op = R_op)
    (hba : b.comp a = -(((ω ^ 2 : ℝ) : ℂ)) • (R_op.comp R_op).comp (A_op.comp P_op)) :
    IsUnit (1 - a.comp b) ∧ IsUnit (1 - b.comp a) ∧
      ‖Ring.inverse (1 - b.comp a)‖ ≤ 1 + ω ^ 2 * r_R ^ 2 * r_A := by
  have hsym_pack := isUnit_one_add_accretive_mul_sq A_op R_op hA_acc hR_symm (sq_nonneg ω)
  have hsym_unit : IsUnit (1 + ((ω ^ 2 : ℝ) : ℂ) • R_op.comp (A_op.comp R_op)) := hsym_pack.1.1
  have hsym_inv : ‖Ring.inverse (1 + ((ω ^ 2 : ℝ) : ℂ) • R_op.comp (A_op.comp R_op))‖ ≤ 1 :=
    hsym_pack.1.2
  let B : H →L[ℂ] H := ((((ω ^ 2 : ℝ) : ℂ)) • R_op).comp (A_op.comp P_op)
  have hba_eq : 1 - b.comp a = 1 + R_op.comp B := by
    rw [hba]
    ext1 u
    simp [B, sub_eq_add_neg]
  have hinner_eq : 1 + B.comp R_op = 1 + ((ω ^ 2 : ℝ) : ℂ) • R_op.comp (A_op.comp R_op) := by
    ext1 u
    simp only [B, add_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply, smul_apply]
    have h1 : P_op (R_op u) = R_op u := congrArg (fun T : H →L[ℂ] H => T u) hPR
    rw [h1]
  have hpush1 := isUnit_one_add_comp_of_isUnit R_op B (by rw [hinner_eq]; exact hsym_unit)
  have hba_unit : IsUnit (1 - b.comp a) := hba_eq ▸ hpush1.1
  have hba_norm : ‖Ring.inverse (1 - b.comp a)‖ ≤ 1 + ω ^ 2 * r_R ^ 2 * r_A := by
    rw [hba_eq, hpush1.2, hinner_eq]
    have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hB_norm : ‖B‖ ≤ ω ^ 2 * r_R * r_A := by
      calc ‖((((ω ^ 2 : ℝ) : ℂ)) • R_op).comp (A_op.comp P_op)‖
          ≤ ‖((ω ^ 2 : ℝ) : ℂ) • R_op‖ * ‖A_op.comp P_op‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (ω ^ 2 * r_R) * (‖A_op‖ * 1) := by
            refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
            · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ω)]
              exact mul_le_mul_of_nonneg_left hR_norm (sq_nonneg ω)
            · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_left hP_norm (norm_nonneg A_op))
        _ ≤ (ω ^ 2 * r_R) * r_A := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left hA_norm (by positivity)
        _ = ω ^ 2 * r_R * r_A := by ring
    let InvS : H →L[ℂ] H :=
      Ring.inverse (1 + ((ω ^ 2 : ℝ) : ℂ) • R_op.comp (A_op.comp R_op))
    have hterm : ‖R_op.comp (InvS.comp B)‖ ≤ ω ^ 2 * r_R ^ 2 * r_A := by
      calc ‖R_op.comp (InvS.comp B)‖
          ≤ ‖R_op‖ * ‖InvS.comp B‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ r_R * (1 * (ω ^ 2 * r_R * r_A)) := by
            refine mul_le_mul hR_norm ?_ (norm_nonneg _) hrR
            exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul hsym_inv hB_norm (norm_nonneg _) zero_le_one)
        _ = ω ^ 2 * r_R ^ 2 * r_A := by ring
    exact (norm_sub_le _ _).trans (add_le_add h1 hterm)
  exact ⟨(isUnit_one_sub_comp_of_isUnit a b hba_unit).1, hba_unit, hba_norm⟩

/-- **MASTER UNCONDITIONAL BEYOND-BORN NON-RESONANCE + EXPLICIT `L²` RESOLVENT BOUND ON LITERAL
OSCILLATORY DAMPED OUTGOING 3D HELMHOLTZ PDE (`∀ k > 0, ∀ γ > 0, ∀ ω ∈ ℝ`):**
for ANY complex phase `z : ℂ` such that `∀ ξ, 0 ≤ ((-z) * dampedHelmholtzSymbol k γ ξ).re` and
ANY arbitrarily strong nonnegative bounded profile `σ : LInfR3 X` (`σ ≥ 0` a.e., ZERO Born
smallness!), proves BOTH:
1. `IsUnit (1 - (dampedHelmholtzFreqScaledSystem3D ... ω).G (z • lInfToSupportedL2ND ... σ))`
   on `L^∞(X)`; AND
2. `IsUnit (1 - b ∘ a)` on `L²(ℝ³)` with explicit resolvent norm bound
   `‖Ring.inverse (1 - b ∘ a)‖ ≤ 1 + ω² * ‖σ‖ * (‖z‖ * (2 * k * γ)⁻¹)`! -/
theorem isUnit_one_sub_G_dampedHelmholtz3D_of_z_accretive {k γ R : ℝ} (hk : 0 < k) (hγ : 0 < γ)
    (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : Set R3) (hY : MeasurableSet Y)
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (ω : ℝ)
    (z : ℂ) (hz : ∀ ξ : R3, 0 ≤ ((-z) * dampedHelmholtzSymbol k γ ξ).re)
    (σ : LInfR3 X)
    (hσ_nn : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ (σ x).re ∧ (σ x).im = 0) :
    let η_star : SupportedL2 X hX := z • lInfToSupportedL2ND hX hR hXsub σ
    let a : L2R 3 →L[ℂ] LInfR3 X :=
      ((ω ^ 2 : ℝ) : ℂ) • dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR hXsub
    let b : LInfR3 X →L[ℂ] L2R 3 := scatteredSourceOp 0 0 hX η_star
    IsUnit (1 - (dampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub ω).G η_star) ∧
      IsUnit (1 - b.comp a) ∧
      ‖Ring.inverse (1 - b.comp a)‖ ≤ 1 + ω ^ 2 * ‖σ‖ * (‖z‖ * (2 * k * γ)⁻¹) := by
  intro η_star a b
  let mσ : R3 → ℂ := X.indicator (σ : R3 → ℂ)
  have hmσ_meas : AEStronglyMeasurable mσ volume :=
    (aestronglyMeasurable_indicator_iff hX).mpr (Lp.aestronglyMeasurable σ)
  have hmσ_bd : ∀ᵐ x ∂(volume : Measure R3), ‖mσ x‖ ≤ ‖σ‖ :=
    ae_norm_indicator_LInfR3_le_damped hX σ
  have hmσ_nn : ∀ᵐ x ∂(volume : Measure R3), 0 ≤ (mσ x).re ∧ (mσ x).im = 0 := by
    filter_upwards [(ae_restrict_iff' hX).mp hσ_nn] with x hx
    dsimp only [mσ]
    by_cases hmem : x ∈ X
    · rw [Set.indicator_of_mem hmem]; exact hx hmem
    · rw [Set.indicator_of_notMem hmem]; simp
  let msq : R3 → ℂ := fun x => ((Real.sqrt (mσ x).re : ℝ) : ℂ)
  have hmsq_meas : AEStronglyMeasurable msq volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (Real.continuous_sqrt.comp_aestronglyMeasurable
        (Complex.continuous_re.comp_aestronglyMeasurable hmσ_meas))
  have hmsq_bd : ∀ᵐ x ∂(volume : Measure R3), ‖msq x‖ ≤ Real.sqrt ‖σ‖ := by
    filter_upwards [hmσ_bd] with x hx
    dsimp only [msq]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((Complex.re_le_norm (mσ x)).trans hx)
  have hmsq_real : ∀ᵐ x ∂(volume : Measure R3), (msq x).im = 0 :=
    Eventually.of_forall fun _ => Complex.ofReal_im _
  let R_op : L2R 3 →L[ℂ] L2R 3 :=
    mulBoundedL2Op msq hmsq_meas (Real.sqrt_nonneg _) hmsq_bd
  have hR_norm : ‖R_op‖ ≤ Real.sqrt ‖σ‖ :=
    LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
  have hR_symm : ∀ u v : L2R 3, inner ℂ (R_op u) v = inner ℂ u (R_op v) :=
    mulBoundedL2Op_symm msq hmsq_meas (Real.sqrt_nonneg _) hmsq_bd hmsq_real
  have hPX_R : (spatialProj X hX).comp R_op = R_op := by
    ext1 u
    apply Lp.ext
    filter_upwards [spatialProj_coeFn X hX (R_op u),
      mulBoundedL2Op_coeFn msq hmsq_meas (Real.sqrt_nonneg _) hmsq_bd u] with x hsp hru
    change ((spatialProj X hX) (R_op u) : R3 → ℂ) x = (R_op u : R3 → ℂ) x
    dsimp only [R_op] at hsp ⊢
    rw [hsp]
    by_cases hx : x ∈ X
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hru]
      simp [msq, mσ, Set.indicator_of_notMem hx]
  have hRR : R_op.comp R_op = mulBoundedL2Op mσ hmσ_meas (norm_nonneg σ) hmσ_bd := by
    ext1 u
    apply Lp.ext
    filter_upwards [mulBoundedL2Op_coeFn msq hmsq_meas (Real.sqrt_nonneg _) hmsq_bd (R_op u),
      mulBoundedL2Op_coeFn msq hmsq_meas (Real.sqrt_nonneg _) hmsq_bd u,
      mulBoundedL2Op_coeFn mσ hmσ_meas (norm_nonneg σ) hmσ_bd u, hmσ_nn] with x h1 h2 h3 ⟨hre, him⟩
    change (R_op (R_op u) : R3 → ℂ) x = _
    dsimp only [R_op] at h1 ⊢
    rw [h1, h2, h3]
    have hsq : msq x * msq x = mσ x := by
      dsimp only [msq]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hre]
      exact Complex.ext rfl (by simpa using him.symm)
    rw [← mul_assoc, hsq]
  let A_op : L2R 3 →L[ℂ] L2R 3 := (-z) • dampedHelmholtzFourierOp3D hk hγ
  have hA_acc : ∀ u : L2R 3, 0 ≤ (inner ℂ u (A_op u)).re :=
    re_inner_smul_dampedHelmholtzFourierOp3D_nonneg hk hγ (-z) hz
  have hA_norm : ‖A_op‖ ≤ ‖z‖ * (2 * k * γ)⁻¹ := by
    dsimp only [A_op]
    rw [norm_smul, norm_neg]
    exact mul_le_mul_of_nonneg_left (norm_dampedHelmholtzFourierOp3D_le hk hγ) (norm_nonneg z)
  have hb_smul : b = z • scatteredSourceOp 0 0 hX (lInfToSupportedL2ND hX hR hXsub σ) := by
    ext1 u
    apply Lp.ext
    filter_upwards [scatteredSourceOp_coeFn 0 0 hX η_star u,
      Lp.coeFn_smul z (scatteredSourceOp 0 0 hX (lInfToSupportedL2ND hX hR hXsub σ) u),
      scatteredSourceOp_coeFn 0 0 hX (lInfToSupportedL2ND hX hR hXsub σ) u,
      Lp.coeFn_smul z (lInfToSupportedL2ND hX hR hXsub σ : L2R 3)] with x h1 h2 h3 hη
    simp only [smul_apply]
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
    by_cases hx : x ∈ X
    · simp only [η_star, scatteredSourceFun, Set.indicator_of_mem hx, Submodule.coe_smul, hη,
        Pi.smul_apply, smul_eq_mul]; ring
    · simp [scatteredSourceFun, Set.indicator_of_notMem hx]
  have hba : b.comp a =
      -(((ω ^ 2 : ℝ) : ℂ)) • (R_op.comp R_op).comp (A_op.comp (spatialProj X hX)) := by
    rw [hRR]
    have hsc :=
      scatteredSource_comp_dampedHelmholtzL2ToLInf_eq hk hγ hX hR hXsub σ hmσ_meas hmσ_bd
    ext1 u
    dsimp only [a, A_op]
    rw [hb_smul]
    simp only [ContinuousLinearMap.comp_apply, smul_apply, neg_smul, map_smul, map_neg, smul_neg,
      neg_neg]
    have hsc_u := congrArg (fun T : L2R 3 →L[ℂ] L2R 3 => T u) hsc
    simp only [ContinuousLinearMap.comp_apply] at hsc_u
    rw [hsc_u]
  have hpack := isUnit_one_sub_comp_of_accretive_factor a b R_op A_op (spatialProj X hX)
    (Real.sqrt_nonneg _) hR_norm hA_norm (norm_spatialProj_le_one X hX)
    hA_acc hR_symm hPX_R hba
  have hab_eq : (dampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub ω).G η_star =
      a.comp b := by
    ext1 u
    exact dampedHelmholtzVolumeBilin3D_apply (k := k) hγ hX hR hXsub ω η_star u
  refine ⟨hab_eq ▸ hpack.1, hpack.2.1, ?_⟩
  have hsq : Real.sqrt ‖σ‖ ^ 2 = ‖σ‖ := Real.sq_sqrt (norm_nonneg σ)
  simpa only [hsq] using hpack.2.2

/-- **UNCONDITIONAL BEYOND-BORN NON-RESONANCE FOR LITERAL OSCILLATORY DAMPED 3D HELMHOLTZ
ABSORBING MEDIA (`∀ k > 0`, `∀ γ > 0` ARBITRARILY TINY, `∀ ω ∈ ℝ`, `∀ σ ≥ 0` ARBITRARILY LARGE!):**
ZERO Born smallness restriction! Even across the oscillatory Ewald sphere `2 π ‖ξ‖ = k`,
every absorbing contrast `η = i σ` (`σ ≥ 0` a.e.) is unconditionally non-resonant on BOTH
`L^∞(X)` AND `L²(ℝ³)` with explicit resolvent bound `‖(1 - b ∘ a)⁻¹‖ ≤ 1 + ω² ‖σ‖ / (2 k γ)`! -/
theorem isUnit_one_sub_G_dampedHelmholtz3D_of_absorbing {k γ R : ℝ} (hk : 0 < k) (hγ : 0 < γ)
    (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : Set R3) (hY : MeasurableSet Y)
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (ω : ℝ) (σ : LInfR3 X)
    (hσ_nn : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ (σ x).re ∧ (σ x).im = 0) :
    let η_star : SupportedL2 X hX := Complex.I • lInfToSupportedL2ND hX hR hXsub σ
    let a : L2R 3 →L[ℂ] LInfR3 X :=
      ((ω ^ 2 : ℝ) : ℂ) • dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR hXsub
    let b : LInfR3 X →L[ℂ] L2R 3 := scatteredSourceOp 0 0 hX η_star
    IsUnit (1 - (dampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub ω).G η_star) ∧
      IsUnit (1 - b.comp a) ∧
      ‖Ring.inverse (1 - b.comp a)‖ ≤ 1 + ω ^ 2 * ‖σ‖ * (2 * k * γ)⁻¹ := by
  have h := isUnit_one_sub_G_dampedHelmholtz3D_of_z_accretive hk hγ θ hX Y hY hR hXsub ω
    Complex.I (fun ξ => (neg_I_mul_dampedHelmholtzSymbol_re_pos hk hγ ξ).le) σ hσ_nn
  simpa only [Complex.norm_I, one_mul] using h

/-- **FULL PASSIVE-QUADRANT UNCONDITIONAL BEYOND-BORN NON-RESONANCE (`γ ≥ k > 0`):**
for EVERY `a ≥ 0, b ≥ 0`, EVERY `ω ∈ ℝ`, and EVERY arbitrarily large nonnegative `σ : LInfR3 X`,
the passive contrast `η = (-a + i b) • σ` is unconditionally non-resonant on `L^∞(X)`! -/
theorem isUnit_one_sub_G_dampedHelmholtz3D_of_passive_quadrant {k γ R a_re b_im : ℝ}
    (hk : 0 < k) (hγ : 0 < γ) (hγk : k ≤ γ) (ha : 0 ≤ a_re) (hb : 0 ≤ b_im)
    (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : Set R3) (hY : MeasurableSet Y)
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (ω : ℝ) (σ : LInfR3 X)
    (hσ_nn : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ (σ x).re ∧ (σ x).im = 0) :
    IsUnit (1 - (dampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub ω).G
      (((-(a_re : ℂ) + Complex.I * (b_im : ℂ))) • lInfToSupportedL2ND hX hR hXsub σ)) := by
  have hneg : -(-(a_re : ℂ) + Complex.I * (b_im : ℂ)) = (a_re : ℂ) - Complex.I * (b_im : ℂ) := by
    ring
  exact (isUnit_one_sub_G_dampedHelmholtz3D_of_z_accretive hk hγ θ hX Y hY hR hXsub ω
    (-(a_re : ℂ) + Complex.I * (b_im : ℂ))
    (fun ξ => by
      rw [hneg]
      exact passive_mul_dampedHelmholtzSymbol_re_nonneg hk hγ hγk ha hb ξ)
    σ hσ_nn).1

/-- Unitary plane-wave modulation/demodulation operator `f ↦ planeWaveFun k θ · f` on `L²(ℝ³)`. -/
def demodOp (k : ℝ) (θ : R3) : L2R 3 →L[ℂ] L2R 3 :=
  mulBoundedL2Op (planeWaveFun k θ)
    (by
      unfold planeWaveFun
      exact (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.inner continuous_const)))).aestronglyMeasurable)
    zero_le_one
    (Eventually.of_forall fun x => by rw [norm_planeWaveFun])

theorem demodOp_coeFn (k : ℝ) (θ : R3) (f : L2R 3) :
    (demodOp k θ f : R3 → ℂ) =ᵐ[volume] fun x => planeWaveFun k θ x * f x :=
  mulBoundedL2Op_coeFn (planeWaveFun k θ) _ zero_le_one _ f

theorem demodOp_apply_demodOp_neg (k : ℝ) (θ : R3) (f : L2R 3) :
    demodOp k θ (demodOp (-k) θ f) = f := by
  apply Lp.ext
  filter_upwards [demodOp_coeFn k θ (demodOp (-k) θ f), demodOp_coeFn (-k) θ f] with x h1 h2
  rw [h1, h2, ← mul_assoc]
  have hpw : planeWaveFun k θ x * planeWaveFun (-k) θ x = 1 := by
    unfold planeWaveFun
    rw [← Complex.exp_add]
    have harg : Complex.I * (k : ℂ) * ((inner ℝ x θ : ℝ) : ℂ) +
        Complex.I * ((-k : ℝ) : ℂ) * ((inner ℝ x θ : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [harg, Complex.exp_zero]
  rw [hpw, one_mul]

theorem scatteredSourceOp_eq_demodOp_zero (k : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X)
    (η : SupportedL2 X hX) (u : LInfR3 X) :
    scatteredSourceOp k θ hX η u = demodOp (-k) θ (scatteredSourceOp 0 0 hX η u) := by
  apply Lp.ext
  filter_upwards [scatteredSourceOp_coeFn k θ hX η u,
    demodOp_coeFn (-k) θ (scatteredSourceOp 0 0 hX η u),
    scatteredSourceOp_coeFn 0 0 hX η u] with x h1 h2 h3
  rw [h1, h2, h3]
  by_cases hx : x ∈ X
  · simp only [scatteredSourceFun, Set.indicator_of_mem hx, planeWaveFun, neg_zero,
      inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    ring
  · simp [scatteredSourceFun, Set.indicator_of_notMem hx]

/-- **EXACT CLOSED-FORM DISTORTED-BORN LEFT INVERSE ON LITERAL OSCILLATORY DAMPED 3D HELMHOLTZ
(`∀ k > 0, ∀ γ > 0, ∀ θ : R3, ∀ ω ∈ ℝ`):**
whenever `1 - (S ω).G η_*` is invertible and `|u_*(x)| ≥ c₀ > 0` a.e. on `X`, constructs the
explicit bounded linear left inverse
`K_ω := projectToSupportedL2 ∘ invUOp ∘ (1 - b_0 ∘ a) ∘ demodOp k θ ∘ K_PG`
satisfying `∀ x : SupportedL2 X hX, K_ω (distortedBornDeriv (S ω) η_* x) = x`! -/
theorem exists_distortedBorn_leftInv_dampedHelmholtz3D_of_nonvanishing {k γ R : ℝ} (hγ : 0 < γ)
    (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : Set R3) (hY : MeasurableSet Y)
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hT : ‖spatialProj X hX * spectralProj Y hY‖ < 1) (ω : ℝ)
    (η_star : SupportedL2 X hX)
    (hunit : IsUnit (1 - (dampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub ω).G
      η_star))
    {c0 : ℝ} (hc0_pos : 0 < c0)
    (hu_pos : ∀ᵐ x ∂((volume : Measure R3).restrict X),
      c0 ≤ ‖resolventTotalField
        (dampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub ω) η_star x‖) :
    let S := dampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub ω
    ∃ K_ω : L2R 3 →L[ℂ] SupportedL2 X hX,
      ∀ x : SupportedL2 X hX, K_ω (distortedBornDeriv S η_star x) = x := by
  intro S
  obtain ⟨invUOp, hinvU⟩ := exists_invUOp_scatteredSource_leftInv 0 0 hX
    (resolventTotalField S η_star) hc0_pos hu_pos
  let a : L2R 3 →L[ℂ] LInfR3 X :=
    ((ω ^ 2 : ℝ) : ℂ) • dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR hXsub
  let b : LInfR3 X →L[ℂ] L2R 3 := scatteredSourceOp 0 0 hX η_star
  let D_L2 : L2R 3 →L[ℂ] L2R 3 := 1 - b.comp a
  let K_PG : L2R 3 →L[ℂ] SupportedL2 X hX := papoulisGerchbergCLM X Y hX hY hT
  let K_ω : L2R 3 →L[ℂ] SupportedL2 X hX :=
    (projectToSupportedL2 hX).comp
      (invUOp.comp (D_L2.comp ((demodOp k θ).comp ((SupportedL2 X hX).subtypeL.comp K_PG))))
  refine ⟨K_ω, fun x => ?_⟩
  let u_star : LInfR3 X := resolventTotalField S η_star
  let src_x : L2R 3 := scatteredSourceOp 0 0 hX x u_star
  let w_x : LInfR3 X := lsResolvent S η_star (a src_x)
  let z_x : L2R 3 := src_x + b w_x
  have hG_eq : ∀ (ζ : SupportedL2 X hX) (u : LInfR3 X),
      S.G ζ u = a (scatteredSourceOp 0 0 hX ζ u) := fun ζ u =>
    dampedHelmholtzVolumeBilin3D_apply (k := k) hγ hX hR hXsub ω ζ u
  have hM_eq : ∀ (ζ : SupportedL2 X hX) (u : LInfR3 X),
      S.M ζ u = ((spectralProj Yᶜ hY.compl).comp (demodOp (-k) θ))
        (scatteredSourceOp 0 0 hX ζ u) := fun ζ u => by
    have h1 : S.M ζ u = spectralProj Yᶜ hY.compl (scatteredSourceOp k θ hX ζ u) := by
      simp only [S, dampedHelmholtzFreqScaledSystem3D, helmholtzMaskedMeasBilin,
        LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        ContinuousLinearMap.comp_apply]
    rw [h1, scatteredSourceOp_eq_demodOp_zero k θ hX ζ u, ContinuousLinearMap.comp_apply]
  have hderiv_eq : distortedBornDeriv S η_star x =
      spectralProj Yᶜ hY.compl (demodOp (-k) θ z_x) :=
    distortedBornDeriv_eq_map_add S a ((spectralProj Yᶜ hY.compl).comp (demodOp (-k) θ))
      (fun ζ u => scatteredSourceOp 0 0 hX ζ u) hG_eq hM_eq η_star x
  have hdz_supp : demodOp (-k) θ z_x ∈ SupportedL2 X hX := (mem_supportedL2_iff X hX _).mpr <| by
    apply Lp.ext
    filter_upwards [spatialProj_coeFn X hX (demodOp (-k) θ z_x),
      demodOp_coeFn (-k) θ z_x, Lp.coeFn_add src_x (b w_x),
      scatteredSourceOp_coeFn 0 0 hX x u_star,
      scatteredSourceOp_coeFn 0 0 hX η_star w_x] with y hsp hdm hadd hs1 hs2
    rw [hsp]
    by_cases hy : y ∈ X
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, hdm, hadd, Pi.add_apply, hs1, hs2]
      simp [scatteredSourceFun, Set.indicator_of_notMem hy]
  have hPG_val : K_PG (spectralProj Yᶜ hY.compl (demodOp (-k) θ z_x)) =
      ⟨demodOp (-k) θ z_x, hdz_supp⟩ :=
    papoulisGerchbergCLM_leftInverse X Y hX hY hT ⟨demodOp (-k) θ z_x, hdz_supp⟩
  have hPG_z : ((SupportedL2 X hX).subtypeL (K_PG (distortedBornDeriv S η_star x))) =
      demodOp (-k) θ z_x := by
    rw [hderiv_eq, hPG_val]
    rfl
  have hD_z : D_L2 z_x = src_x :=
    one_sub_comp_apply_lsResolvent S η_star a b (fun u => hG_eq η_star u) hunit src_x
  simp only [K_ω, ContinuousLinearMap.comp_apply]
  rw [hPG_z, demodOp_apply_demodOp_neg, hD_z]
  exact hinvU x

/-- Automatic low-frequency Born-ball entry for `dampedHelmholtzFreqScaledSystem3D`
(ZERO prior guess, arbitrary `k > 0, γ > 0, θ : R3`!). -/
theorem exists_lowFreq_bornBall_entry_dampedHelmholtz3D {k γ R : ℝ} (hγ : 0 < γ) (θ : R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : Set R3) (hY : MeasurableSet Y) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hT : ‖spatialProj X hX * spectralProj Y hY‖ < 1)
    (η_star : SupportedL2 X hX) {r_target : ℝ} (hr_pos : 0 < r_target) :
    let K_PG := papoulisGerchbergCLM X Y hX hY hT
    ∃ ω_0 : ℝ, 0 < ω_0 ∧ ω_0 ≤ 1 ∧
      let S_0 := dampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub ω_0
      ‖S_0.G‖ * ‖η_star‖ < 1 / 2 ∧
        ‖K_PG (resolventForwardMap S_0 η_star) - η_star‖ ≤ r_target / 4 ∧
        (∀ (ϕ_0 : L2R 3) (δ : ℝ),
          ‖ϕ_0 - resolventForwardMap S_0 η_star‖ ≤ δ →
          ‖K_PG‖ * δ ≤ r_target / 4 →
          ‖K_PG ϕ_0 - η_star‖ ≤ r_target / 2) := by
  intro K_PG
  let C_0 : ℝ := Real.sqrt (R / (2 * Real.pi))
  have hC0_nn : 0 ≤ C_0 := Real.sqrt_nonneg _
  obtain ⟨ω_0, hω0_pos, hω0_le1, hborn_alg, hquad_alg⟩ :=
    exists_lowFreq_scale_algebra hC0_nn (norm_nonneg K_PG) (norm_nonneg η_star) hr_pos
  refine ⟨ω_0, hω0_pos, hω0_le1, ?_⟩
  intro S_0
  have hG0_le : ‖S_0.G‖ ≤ ω_0 ^ 2 * C_0 :=
    norm_dampedHelmholtzVolumeBilin3D_le (k := k) hγ hX hR hXsub ω_0
  have hGη_lt : ‖S_0.G‖ * ‖η_star‖ < 1 / 2 := by
    have h1 : ‖S_0.G‖ * ‖η_star‖ ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_right hG0_le (norm_nonneg η_star)).trans hborn_alg
    linarith only [h1]
  have hclean : ‖K_PG (resolventForwardMap S_0 η_star) - η_star‖ ≤ r_target / 4 := by
    have hleft : K_PG (S_0.firstBorn η_star) = η_star := by
      have hfb : S_0.firstBorn η_star = spectralProj Yᶜ hY.compl (η_star : L2R 3) :=
        helmholtzMaskedMeasBilin_incidentPlaneWave k θ hX hY η_star
      rw [hfb]
      exact papoulisGerchbergCLM_leftInverse X Y hX hY hT η_star
    have hM_le1 : ‖S_0.M‖ ≤ 1 := norm_helmholtzMaskedMeasBilin_le_one k θ hX hY
    have hu0_le1 : ‖S_0.u₀‖ ≤ 1 := norm_incidentPlaneWave_le_one k θ X
    have hborn := norm_K_resolventForwardMap_sub_le_of_born S_0 K_PG η_star hleft hGη_lt
      hM_le1 hu0_le1
    exact hborn.trans
      ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hG0_le (mul_nonneg zero_le_two (norm_nonneg K_PG)))
        (sq_nonneg ‖η_star‖)).trans hquad_alg)
  exact ⟨hGη_lt, hclean, fun ϕ_0 δ hnoise hKδ =>
    norm_K_apply_sub_le_of_clean K_PG ϕ_0 (resolventForwardMap S_0 η_star) η_star
      hclean hnoise hKδ⟩

/-- **LITERAL OSCILLATORY DAMPED OUTGOING 3D HELMHOLTZ ABSORBING MEDIUM ORACLE-FREE
BEYOND-BORN CONTINUATION (`∀ k > 0, ∀ γ > 0, ∀ θ : R3`, ZERO NON-RESONANCE HYPOTHESIS!):**
for EVERY absorbing contrast `η_* = i σ` (`σ ≥ 0` a.e. on `X`) whose total field is nonvanishing
on `X` along `[0, 1]`:
1. AUTOMATICALLY discharges unconditional beyond-Born non-resonance at every `ω ∈ [0, 1]` via
   oscillatory Plancherel accretivity (ZERO Born smallness!);
2. Constructively builds the exact closed-form distorted-Born left inverse `K_ω` at every `ω`;
3. Fires Step 38's 100% oracle-free all-stage Morozov finite-dimensional Galerkin continuation! -/
theorem dampedHelmholtz3D_absorbing_oracleFree_beyondBorn_continuation {k γ R : ℝ} (hk : 0 < k)
    (hγ : 0 < γ) (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : Set R3) (hY : MeasurableSet Y)
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hT : ‖spatialProj X hX * spectralProj Y hY‖ < 1) (σ : LInfR3 X)
    (hσ_nn : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ (σ x).re ∧ (σ x).im = 0)
    (hnonvan : ∀ ω ∈ Set.Icc (0 : ℝ) 1, ∃ c0 : ℝ, 0 < c0 ∧
      ∀ᵐ x ∂((volume : Measure R3).restrict X),
        c0 ≤ ‖resolventTotalField
          (dampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub ω)
          (Complex.I • lInfToSupportedL2ND hX hR hXsub σ) x‖) :
    let S_H := dampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub
    let η_star := Complex.I • lInfToSupportedL2ND hX hR hXsub σ
    let K_PG := papoulisGerchbergCLM X Y hX hY hT
    (∀ ω ∈ Set.Icc (0 : ℝ) 1,
      IsUnit (1 - (S_H ω).G η_star) ∧
        ∃ K_ω : L2R 3 →L[ℂ] SupportedL2 X hX,
          ∀ x : SupportedL2 X hX, K_ω (distortedBornDeriv (S_H ω) η_star x) = x) ∧
    ∃ (ω_0 κ_path M_path r_path : ℝ) (M : ℕ)
      (K_param : ℝ → SupportedL2 X hX → (L2R 3 →L[ℂ] SupportedL2 X hX)),
      0 < ω_0 ∧ ω_0 ≤ 1 ∧ 0 < κ_path ∧ 0 ≤ M_path ∧ 0 < r_path ∧ 1 ≤ M ∧
      ‖(S_H ω_0).G‖ * ‖η_star‖ < 1 / 2 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ η_bg : SupportedL2 X hX, ‖η_bg - η_star‖ ≤ r_path →
        IsUniformGalerkinDbimTubePoint (S_H t) κ_path M_path r_path η_bg (K_param t η_bg)) ∧
      let t_seq : ℕ → ℝ := fun j => ω_0 + ((j : ℝ) / (M : ℝ)) * (1 - ω_0)
      let S_seq : ℕ → _ := fun j => S_H (t_seq j)
      let K_sel : ℕ → _ := fun j => K_param (t_seq j)
      ∀ (P_tower : ℕ → (SupportedL2 X hX →L[ℂ] SupportedL2 X hX)),
        (∀ t : ℕ, ∀ x : SupportedL2 X hX, P_tower t (P_tower t x) = P_tower t x) →
        (∀ t : ℕ, ‖P_tower t‖ ≤ 1) →
        ∀ (N : ℕ) (ϕ_seq : ℕ → L2R 3) {δ : ℝ},
          1 ≤ N → 0 < δ →
          64 * κ_path * (1 + 10 * κ_path * M_path) * δ ≤ r_path →
          ‖K_PG‖ * δ ≤ r_path / 24 →
          (∀ j : ℕ, j ≤ M → ‖ϕ_seq j - resolventForwardMap (S_seq j) η_star‖ ≤ δ) →
          ∀ (t₀ : ℕ) {ε_P0 : ℝ},
            0 ≤ ε_P0 →
            ‖η_star - P_tower t₀ η_star‖ ≤ ε_P0 →
            (1 + 4 * κ_path * M_path) * ε_P0 ≤ 4 * κ_path * δ →
            Nat.ceil (Real.log (r_path / (4 * κ_path * δ)) / Real.log 2) ≤ t₀ + 2 →
            let η_init := K_PG (ϕ_seq 0)
            let u := multiFreqGalerkinTowerStage S_seq K_sel P_tower N ϕ_seq η_init
            let τ := (1 + 20 * κ_path * M_path) * δ
            let t_stop := multiFreqMorozovStopIndex S_seq M r_path τ ϕ_seq η_init u
            let recon_stage := multiFreqMorozovStageRecon S_seq M r_path τ ϕ_seq η_init u
            t_stop ≤ t₀ ∧
              (∀ j : ℕ, j ≤ M →
                P_tower t_stop (recon_stage j) = recon_stage j ∧
                  ‖recon_stage j - η_star‖ ≤ r_path / 2 ∧
                  IsUnit (1 - (S_seq j).G (recon_stage j))) ∧
              (∀ j : ℕ, 1 ≤ j → j ≤ M →
                ‖recon_stage j - η_star‖ ≤ 8 * κ_path * (1 + 10 * κ_path * M_path) * δ) := by
  intro S_H η_star K_PG
  have hgood : ∀ ω ∈ Set.Icc (0 : ℝ) 1,
      IsUnit (1 - (S_H ω).G η_star) ∧
        ∃ K_ω : L2R 3 →L[ℂ] SupportedL2 X hX,
          ∀ x : SupportedL2 X hX, K_ω (distortedBornDeriv (S_H ω) η_star x) = x := fun ω hω => by
    have hunit : IsUnit (1 - (S_H ω).G η_star) :=
      (isUnit_one_sub_G_dampedHelmholtz3D_of_absorbing hk hγ θ hX Y hY hR hXsub ω σ hσ_nn).1
    obtain ⟨c0, hc0, hu⟩ := hnonvan ω hω
    exact ⟨hunit, exists_distortedBorn_leftInv_dampedHelmholtz3D_of_nonvanishing hγ θ hX Y hY hR
      hXsub hT ω η_star hunit hc0 hu⟩
  exact ⟨hgood, abstract_vacuum_oracleFree_multiFreq_morozov S_H K_PG η_star
    (continuousOnSystem_dampedHelmholtzFreqScaledSystem3D hγ θ hX Y hY hR hXsub) hgood
    (fun r hr => exists_lowFreq_bornBall_entry_dampedHelmholtz3D hγ θ hX Y hY hR hXsub hT
      η_star hr)⟩

/-- Helper 1: exact positive lower bound `c_G ≤ ‖dampedHelmholtzVolumeBilin3D hk hγ ... 1‖`
on `X = closedBall 0 R` for EVERY oscillatory `k > 0, γ > 0, R > 0` using the coherent ball
`ball 0 (r₀ / 2)` where `r₀ = min (R / 2) (π / (3 k))` guarantees `cos(k ‖x - y‖) ≥ 1 / 2`! -/
private theorem dampedHelmholtz3D_opNorm_lower_bound {k γ R : ℝ} (hk : 0 < k) (hγ : 0 < γ)
    (hR : 0 < R) :
    let X := Metric.closedBall (0 : R3) R
    let hX : MeasurableSet X := measurableSet_closedBall
    ∃ c_G : ℝ, 0 < c_G ∧
      c_G ≤ ‖dampedHelmholtzVolumeBilin3D (k := k) hγ hX hR Subset.rfl 1‖ := by
  intro X hX
  let r₀ : ℝ := min (R / 2) (Real.pi / (3 * k))
  let c_G : ℝ := (Real.exp (-γ * r₀) * r₀ ^ 2 / 48) / Real.sqrt (Real.pi * r₀ ^ 3 / 6)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hR) (by positivity)
  have hr₀_le_R : r₀ ≤ R / 2 := min_le_left _ _
  have hr₀_le_pi : r₀ ≤ Real.pi / (3 * k) := min_le_right _ _
  have hcG_pos : 0 < c_G := by dsimp only [c_G]; positivity
  refine ⟨c_G, hcG_pos, ?_⟩
  let B0 : Set R3 := Metric.ball (0 : R3) (r₀ / 2)
  have hB0_sub : B0 ⊆ X := fun y hy => by
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Metric.mem_ball, dist_zero_right] at hy
    linarith only [hy, hr₀_le_R, hR]
  have hB0_vol : volume B0 = ENNReal.ofReal (Real.pi * r₀ ^ 3 / 6) := by
    rw [volume_ball_R3 0 (by positivity)]
    congr 1; ring
  have hmem0 : MemLp (B0.indicator (fun _ : R3 => (1 : ℂ))) ∞ ((volume : Measure R3).restrict X) :=
    (memLp_top_const (1 : ℂ)).indicator measurableSet_ball.nullMeasurableSet
  let η0 : LInfR3 X := hmem0.toLp (B0.indicator (fun _ : R3 => (1 : ℂ)))
  let ζ0 : SupportedL2 X hX := lInfToSupportedL2ND hX hR Subset.rfl η0
  let u0 : LInfR3 X := incidentPlaneWave 0 0 X
  have hu0_le1 : ‖u0‖ ≤ 1 := norm_incidentPlaneWave_le_one 0 0 X
  have hζ0_ae : ((ζ0 : L2R 3) : R3 → ℂ) =ᵐ[volume] B0.indicator (fun _ : R3 => (1 : ℂ)) := by
    filter_upwards [lInfToSupportedL2ND_coeFn_damped hX hR Subset.rfl η0,
      (ae_restrict_iff' hX).mp hmem0.coeFn_toLp] with y h1 h2
    rw [h1]
    by_cases hy : y ∈ X
    · rw [Set.indicator_of_mem hy, h2 hy]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (fun hb => hy (hB0_sub hb))]
  have hζ0_norm : ‖ζ0‖ = Real.sqrt (Real.pi * r₀ ^ 3 / 6) := by
    have hmem2 : MemLp (B0.indicator (fun _ : R3 => (1 : ℂ))) 2 volume :=
      memLp_indicator_const 2 measurableSet_ball.nullMeasurableSet (1 : ℂ)
        (Or.inr (by rw [hB0_vol]; exact ENNReal.ofReal_ne_top))
    have hcoe : (ζ0 : L2R 3) = hmem2.toLp _ := by
      apply Lp.ext
      exact hζ0_ae.trans hmem2.coeFn_toLp.symm
    change ‖(ζ0 : L2R 3)‖ = _
    have hB0_vol' : volume (Metric.ball (0 : R3) (r₀ / 2)) =
        ENNReal.ofReal (Real.pi * r₀ ^ 3 / 6) := hB0_vol
    rw [hcoe, Lp.norm_toLp,
      eLpNorm_indicator_const measurableSet_ball.nullMeasurableSet (by norm_num) (by norm_num),
      hB0_vol', eNorm_one, one_mul, ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]
  have hlow_pt : ∀ x ∈ B0,
      Real.exp (-γ * r₀) * r₀ ^ 2 / 48 ≤
        ‖dampedHelmholtzL2ToLInfRaw k γ X (scatteredSourceOp 0 0 hX ζ0 u0) x‖ := fun x hx => by
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hsrc : scatteredSourceOp 0 0 hX ζ0 u0 = (ζ0 : L2R 3) :=
      scatteredSourceOp_incidentPlaneWave 0 0 hX ζ0
    rw [hsrc]
    unfold dampedHelmholtzL2ToLInfRaw
    have hint_eq : ∫ y in X, dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) * (ζ0 : L2R 3) y =
        ∫ y in B0, dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) := by
      have h1 : ∫ y in X, dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) * (ζ0 : L2R 3) y =
          ∫ y in X, B0.indicator (fun y => dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y)) y := by
        refine setIntegral_congr_ae hX ?_
        filter_upwards [hζ0_ae] with y hy _
        rw [hy]
        by_cases hby : y ∈ B0 <;> simp [hby]
      rw [h1, setIntegral_indicator measurableSet_ball, Set.inter_eq_right.mpr hB0_sub]
    rw [hint_eq]
    have hG_int : IntegrableOn (fun y : R3 => dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y))
        B0 volume :=
      ((integrable_dampedGreen3D
        (by rw [dampedHelmholtzAlpha_re]; exact hγ)).comp_sub_left x).integrableOn
    have hre_le : ∫ y in B0, (dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y)).re ≤
        ‖∫ y in B0, dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y)‖ := by
      have hre : (∫ y in B0, dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y)).re =
          ∫ y in B0, (dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y)).re := by
        rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hG_int]
        rfl
      rw [← hre]
      exact Complex.re_le_norm _
    have hae_ne : ∀ᵐ y ∂((volume : Measure R3).restrict B0), y ≠ x := by
      refine ae_restrict_of_ae ?_
      rw [ae_iff]; simp
    have hconst_int : IntegrableOn (fun _ : R3 => Real.exp (-γ * r₀) / (8 * Real.pi * r₀))
        B0 volume := integrableOn_const (hs := by rw [hB0_vol]; exact ENNReal.ofReal_lt_top.ne)
          (hC := eNorm_ne_top)
    have hlb : Real.exp (-γ * r₀) * r₀ ^ 2 / 48 ≤
        ∫ y in B0, (dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y)).re := by
      have h1 : ∫ y in B0, Real.exp (-γ * r₀) / (8 * Real.pi * r₀) ≤
          ∫ y in B0, (dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y)).re := by
        refine setIntegral_mono_ae_restrict hconst_int (Complex.reCLM.integrable_comp hG_int) ?_
        filter_upwards [ae_restrict_mem measurableSet_ball, hae_ne] with y hyB hyne
        rw [Metric.mem_ball, dist_zero_right] at hyB
        have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyne.symm)
        have hlt : ‖x - y‖ < r₀ := by
          calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
            _ < r₀ / 2 + r₀ / 2 := add_lt_add hx hyB
            _ = r₀ := by ring
        have hre_pt : (dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y)).re =
            Real.exp (-γ * ‖x - y‖) * Real.cos (k * ‖x - y‖) / (4 * Real.pi * ‖x - y‖) := by
          unfold dampedGreen3D dampedHelmholtzAlpha
          rw [Complex.div_ofReal_re, Complex.exp_re]
          have h1re : (-((γ : ℂ) - Complex.I * (k : ℂ)) * (‖x - y‖ : ℂ)).re = -γ * ‖x - y‖ := by
            simp [Complex.mul_re]
          have h1im : (-((γ : ℂ) - Complex.I * (k : ℂ)) * (‖x - y‖ : ℂ)).im = k * ‖x - y‖ := by
            simp [Complex.mul_im]
          rw [h1re, h1im]
        rw [hre_pt]
        have hexp : Real.exp (-γ * r₀) ≤ Real.exp (-γ * ‖x - y‖) :=
          Real.exp_le_exp.mpr (by nlinarith only [hγ, hlt])
        have hcos : (1 / 2 : ℝ) ≤ Real.cos (k * ‖x - y‖) := by
          have hk_le : k * ‖x - y‖ ≤ Real.pi / 3 := by
            calc k * ‖x - y‖ ≤ k * r₀ := mul_le_mul_of_nonneg_left hlt.le hk.le
              _ ≤ k * (Real.pi / (3 * k)) := mul_le_mul_of_nonneg_left hr₀_le_pi hk.le
              _ = Real.pi / 3 := by field_simp [hk.ne']
          have hmem1 : k * ‖x - y‖ ∈ Set.Icc (0 : ℝ) Real.pi :=
            ⟨by positivity, hk_le.trans (by linarith only [Real.pi_pos])⟩
          have hmem2 : Real.pi / 3 ∈ Set.Icc (0 : ℝ) Real.pi :=
            ⟨by positivity, by linarith only [Real.pi_pos]⟩
          rw [← Real.cos_pi_div_three]
          exact Real.antitoneOn_cos hmem1 hmem2 hk_le
        have hinv : (4 * Real.pi * r₀)⁻¹ ≤ (4 * Real.pi * ‖x - y‖)⁻¹ :=
          inv_anti₀ (by positivity) (by nlinarith only [Real.pi_pos, hlt])
        have hnum : Real.exp (-γ * r₀) * (1 / 2 : ℝ) ≤
            Real.exp (-γ * ‖x - y‖) * Real.cos (k * ‖x - y‖) :=
          mul_le_mul hexp hcos (by norm_num) (Real.exp_pos _).le
        rw [show Real.exp (-γ * r₀) / (8 * Real.pi * r₀) =
            (Real.exp (-γ * r₀) * (1 / 2)) * (4 * Real.pi * r₀)⁻¹ by ring,
          div_eq_mul_inv]
        exact mul_le_mul hnum hinv (by positivity) (by positivity)
      have h2 : ∫ y in B0, Real.exp (-γ * r₀) / (8 * Real.pi * r₀) =
          Real.exp (-γ * r₀) * r₀ ^ 2 / 48 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, hB0_vol,
          ENNReal.toReal_ofReal (by positivity)]
        field_simp [Real.pi_ne_zero, hr₀_pos.ne']
        ring
      linarith only [h1, h2]
    exact hlb.trans hre_le
  have hnorm_G : Real.exp (-γ * r₀) * r₀ ^ 2 / 48 ≤
      ‖dampedHelmholtzVolumeBilin3D (k := k) hγ hX hR Subset.rfl 1 ζ0 u0‖ := by
    have hG1 : dampedHelmholtzVolumeBilin3D (k := k) hγ hX hR Subset.rfl 1 ζ0 u0 =
        dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR Subset.rfl
          (scatteredSourceOp 0 0 hX ζ0 u0) := by
      have h := dampedHelmholtzVolumeBilin3D_apply (k := k) hγ hX hR Subset.rfl 1 ζ0 u0
      simpa using h
    rw [hG1]
    let w : LInfR3 X :=
      dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR Subset.rfl (scatteredSourceOp 0 0 hX ζ0 u0)
    have hpos_m : ((volume : Measure R3).restrict X) B0 ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_ball, Set.inter_eq_left.mpr hB0_sub, hB0_vol]
      exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have : NeZero (((volume : Measure R3).restrict X).restrict B0) :=
      ⟨by
        intro hμ
        have := congrArg (fun μ : Measure R3 => μ Set.univ) hμ
        rw [Measure.restrict_apply_univ] at this
        exact hpos_m (by simpa using this)⟩
    have hw_ae : ∀ᵐ x ∂((volume : Measure R3).restrict X), ‖(w : R3 → ℂ) x‖ ≤ ‖w‖ := by
      have h := ae_le_eLpNormEssSup (f := (w : R3 → ℂ)) (μ := (volume : Measure R3).restrict X)
      filter_upwards [h] with x hx
      have hfin : eLpNormEssSup (w : R3 → ℂ) ((volume : Measure R3).restrict X) ≠ ⊤ := by
        have hm := (Lp.memLp w).eLpNorm_ne_top
        rwa [eLpNorm_exponent_top (Lp.aestronglyMeasurable w)] at hm
      have hw_eq : ‖w‖ =
          (eLpNormEssSup (w : R3 → ℂ) ((volume : Measure R3).restrict X)).toReal := by
        rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable w)]
      rw [hw_eq]
      have h2 := ENNReal.toReal_mono hfin hx
      rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h2
    have hae_ex : ∀ᵐ x ∂(((volume : Measure R3).restrict X).restrict B0),
        Real.exp (-γ * r₀) * r₀ ^ 2 / 48 ≤ ‖w‖ := by
      filter_upwards [ae_restrict_of_ae hw_ae,
        ae_restrict_of_ae (dampedHelmholtzL2ToLInfOp_coeFn (k := k) hγ hX hR Subset.rfl
          (scatteredSourceOp 0 0 hX ζ0 u0)),
        ae_restrict_mem measurableSet_ball] with x h1 h2 hmem
      exact (hlow_pt x hmem).trans (by rw [← h2]; exact h1)
    obtain ⟨_, hres⟩ := hae_ex.exists
    exact hres
  have hupper : ‖dampedHelmholtzVolumeBilin3D (k := k) hγ hX hR Subset.rfl 1 ζ0 u0‖ ≤
      ‖dampedHelmholtzVolumeBilin3D (k := k) hγ hX hR Subset.rfl 1‖ *
        Real.sqrt (Real.pi * r₀ ^ 3 / 6) := by
    rw [← hζ0_norm]
    calc ‖dampedHelmholtzVolumeBilin3D (k := k) hγ hX hR Subset.rfl 1 ζ0 u0‖
        ≤ ‖dampedHelmholtzVolumeBilin3D (k := k) hγ hX hR Subset.rfl 1 ζ0‖ * ‖u0‖ :=
          (dampedHelmholtzVolumeBilin3D (k := k) hγ hX hR Subset.rfl 1 ζ0).le_opNorm u0
      _ ≤ (‖dampedHelmholtzVolumeBilin3D (k := k) hγ hX hR Subset.rfl 1‖ * ‖ζ0‖) * 1 :=
          mul_le_mul ((dampedHelmholtzVolumeBilin3D (k := k) hγ hX hR Subset.rfl 1).le_opNorm ζ0)
            hu0_le1 (norm_nonneg u0) (by positivity)
      _ = ‖dampedHelmholtzVolumeBilin3D (k := k) hγ hX hR Subset.rfl 1‖ * ‖ζ0‖ := mul_one _
  have hsq_pos : 0 < Real.sqrt (Real.pi * r₀ ^ 3 / 6) := by positivity
  rw [div_le_iff₀ hsq_pos]
  exact hnorm_G.trans hupper

/-- Helper 2: exact uniform `L¹` ball bound `∫⁻ y in ball 0 ρ, ‖G₀(x - y)‖ₑ ≤ ENNReal.ofReal (ρ²)`
for EVERY `ρ > 0` and EVERY `x ∈ ℝ³` via `(3 ρ / (4 π)) * ((4 / 3) π ρ³) = ρ⁴`! -/
private theorem lintegral_eNorm_helmholtzGreen3D_ball_le {ρ : ℝ} (hρ : 0 < ρ) (x : R3) :
    ∫⁻ y in Metric.ball (0 : R3) ρ, ‖helmholtzGreen3D 0 (x - y)‖ₑ ≤ ENNReal.ofReal (ρ ^ 2) := by
  have hL2 : ∫⁻ y in Metric.ball (0 : R3) ρ, ‖helmholtzGreen3D 0 (x - y)‖ₑ ^ 2 ≤
      ENNReal.ofReal (3 * ρ / (4 * Real.pi)) := by
    by_cases hx : ‖x‖ ≤ 2 * ρ
    · have hsub : (fun y : R3 => (Metric.ball (0 : R3) ρ).indicator
          (fun y => ‖helmholtzGreen3D 0 (x - y)‖ₑ ^ 2) y) ≤
          fun y => (Metric.closedBall (0 : R3) (3 * ρ)).indicator
            (fun z => ‖helmholtzGreen3D 0 z‖ₑ ^ 2) (x - y) := fun y => by
        dsimp only
        by_cases hy : y ∈ Metric.ball (0 : R3) ρ
        · rw [Set.indicator_of_mem hy]
          rw [Metric.mem_ball, dist_zero_right] at hy
          have hmem : x - y ∈ Metric.closedBall (0 : R3) (3 * ρ) := by
            rw [Metric.mem_closedBall, dist_zero_right]
            calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
              _ ≤ 2 * ρ + ρ := by linarith only [hx, hy]
              _ = 3 * ρ := by ring
          rw [Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hy]; exact bot_le
      calc ∫⁻ y in Metric.ball (0 : R3) ρ, ‖helmholtzGreen3D 0 (x - y)‖ₑ ^ 2
          = ∫⁻ y : R3, (Metric.ball (0 : R3) ρ).indicator
              (fun y => ‖helmholtzGreen3D 0 (x - y)‖ₑ ^ 2) y :=
            (lintegral_indicator measurableSet_ball _).symm
        _ ≤ ∫⁻ y : R3, (Metric.closedBall (0 : R3) (3 * ρ)).indicator
              (fun z => ‖helmholtzGreen3D 0 z‖ₑ ^ 2) (x - y) := lintegral_mono hsub
        _ = ∫⁻ z : R3, (Metric.closedBall (0 : R3) (3 * ρ)).indicator
              (fun z => ‖helmholtzGreen3D 0 z‖ₑ ^ 2) z :=
            lintegral_sub_left_eq_self _ x
        _ = ∫⁻ z in Metric.closedBall (0 : R3) (3 * ρ), ‖helmholtzGreen3D 0 z‖ₑ ^ 2 :=
            lintegral_indicator measurableSet_closedBall _
        _ = ENNReal.ofReal (3 * ρ / (4 * Real.pi)) :=
            lintegral_eNorm_sq_helmholtzGreen3D_closedBall 0 (by positivity)
    · push Not at hx
      have hpt : ∀ y ∈ Metric.ball (0 : R3) ρ,
          ‖helmholtzGreen3D 0 (x - y)‖ₑ ^ 2 ≤ ENNReal.ofReal ((4 * Real.pi * ρ)⁻¹ ^ 2) :=
        fun y hy => by
          rw [Metric.mem_ball, dist_zero_right] at hy
          have hge : ρ ≤ ‖x - y‖ := by
            have htri := norm_sub_norm_le x y
            linarith only [hx, hy, htri]
          rw [← ofReal_norm, norm_helmholtzGreen3D, ← ENNReal.ofReal_pow (by positivity)]
          exact ENNReal.ofReal_le_ofReal
            (pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity)
              (by nlinarith only [Real.pi_pos, hge])) 2)
      calc ∫⁻ y in Metric.ball (0 : R3) ρ, ‖helmholtzGreen3D 0 (x - y)‖ₑ ^ 2
          ≤ ∫⁻ _ in Metric.ball (0 : R3) ρ, ENNReal.ofReal ((4 * Real.pi * ρ)⁻¹ ^ 2) :=
            setLIntegral_mono' measurableSet_ball hpt
        _ = ENNReal.ofReal ((4 * Real.pi * ρ)⁻¹ ^ 2) * volume (Metric.ball (0 : R3) ρ) :=
            setLIntegral_const _ _
        _ = ENNReal.ofReal ((4 * Real.pi * ρ)⁻¹ ^ 2) *
              ENNReal.ofReal (4 * Real.pi / 3 * ρ ^ 3) := by
            rw [volume_ball_R3 0 hρ.le]
        _ = ENNReal.ofReal ((4 * Real.pi * ρ)⁻¹ ^ 2 * (4 * Real.pi / 3 * ρ ^ 3)) :=
            (ENNReal.ofReal_mul (by positivity)).symm
        _ ≤ ENNReal.ofReal (3 * ρ / (4 * Real.pi)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have heq : (4 * Real.pi * ρ)⁻¹ ^ 2 * (4 * Real.pi / 3 * ρ ^ 3) =
                ρ / (12 * Real.pi) := by
              field_simp [Real.pi_ne_zero, hρ.ne']
              ring
            rw [heq]
            have h1 : ρ / (12 * Real.pi) ≤ 9 * (ρ / (12 * Real.pi)) := by
              have hnn : 0 ≤ ρ / (12 * Real.pi) := by positivity
              linarith only [hnn]
            have h2 : 9 * (ρ / (12 * Real.pi)) = 3 * ρ / (4 * Real.pi) := by ring
            linarith only [h1, h2]
  have hG_m : AEMeasurable (fun y : R3 => ‖helmholtzGreen3D 0 (x - y)‖ₑ)
      ((volume : Measure R3).restrict (Metric.ball (0 : R3) ρ)) :=
    ((measurable_helmholtzGreen3D 0).comp (measurable_const.sub measurable_id)).eNorm.aemeasurable
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq
    ((volume : Measure R3).restrict (Metric.ball (0 : R3) ρ))
    Real.HolderConjugate.two_two hG_m aemeasurable_const (g := fun _ : R3 => (1 : ℝ≥0∞))
  calc ∫⁻ y in Metric.ball (0 : R3) ρ, ‖helmholtzGreen3D 0 (x - y)‖ₑ
      = ∫⁻ y in Metric.ball (0 : R3) ρ, ‖helmholtzGreen3D 0 (x - y)‖ₑ * 1 := by simp
    _ ≤ (∫⁻ y in Metric.ball (0 : R3) ρ, ‖helmholtzGreen3D 0 (x - y)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
          (∫⁻ _ in Metric.ball (0 : R3) ρ, (1 : ℝ≥0∞) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := hhold
    _ ≤ (ENNReal.ofReal (3 * ρ / (4 * Real.pi))) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal (4 * Real.pi / 3 * ρ ^ 3)) ^ (1 / 2 : ℝ) := by
        have hG2 : ∫⁻ y in Metric.ball (0 : R3) ρ, ‖helmholtzGreen3D 0 (x - y)‖ₑ ^ (2 : ℝ) ≤
            ENNReal.ofReal (3 * ρ / (4 * Real.pi)) := by
          have heq : (fun y : R3 => ‖helmholtzGreen3D 0 (x - y)‖ₑ ^ (2 : ℝ)) =
              fun y => ‖helmholtzGreen3D 0 (x - y)‖ₑ ^ 2 := funext fun y => ENNReal.rpow_two _
          rw [heq]; exact hL2
        have h1vol : ∫⁻ _ in Metric.ball (0 : R3) ρ, (1 : ℝ≥0∞) ^ (2 : ℝ) =
            ENNReal.ofReal (4 * Real.pi / 3 * ρ ^ 3) := by
          simp only [ENNReal.one_rpow, setLIntegral_const, one_mul, volume_ball_R3 0 hρ.le]
        rw [h1vol]
        exact mul_le_mul' (ENNReal.rpow_le_rpow hG2 (by norm_num)) le_rfl
    _ = ENNReal.ofReal (Real.sqrt (3 * ρ / (4 * Real.pi))) *
          ENNReal.ofReal (Real.sqrt (4 * Real.pi / 3 * ρ ^ 3)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    _ = ENNReal.ofReal (Real.sqrt (3 * ρ / (4 * Real.pi)) *
          Real.sqrt (4 * Real.pi / 3 * ρ ^ 3)) :=
        (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm
    _ = ENNReal.ofReal (ρ ^ 2) := by
        congr 1
        rw [← Real.sqrt_mul (by positivity)]
        have hprod : 3 * ρ / (4 * Real.pi) * (4 * Real.pi / 3 * ρ ^ 3) = (ρ ^ 2) ^ 2 := by
          field_simp [Real.pi_ne_zero]
        rw [hprod, Real.sqrt_sq (sq_nonneg ρ)]

/-- Concentrated absorbing ball contrast profile `σ_ρ = (4 ρ²)⁻¹ · 1_{ball 0 ρ}` in
`L^∞(closedBall 0 R)`. -/
private def concentratedBallContrast (R ρ : ℝ) : LInfR3 (Metric.closedBall (0 : R3) R) :=
  ((memLp_top_const (((4 * ρ ^ 2)⁻¹ : ℝ) : ℂ)
      (μ := (volume : Measure R3).restrict (Metric.closedBall (0 : R3) R))).indicator
    (s := Metric.ball (0 : R3) ρ) measurableSet_ball.nullMeasurableSet).toLp
    ((Metric.ball (0 : R3) ρ).indicator (fun _ : R3 => (((4 * ρ ^ 2)⁻¹ : ℝ) : ℂ)))

private theorem concentratedBallContrast_coeFn (R ρ : ℝ) :
    (concentratedBallContrast R ρ : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict
        (Metric.closedBall (0 : R3) R)]
      (Metric.ball (0 : R3) ρ).indicator (fun _ : R3 => (((4 * ρ ^ 2)⁻¹ : ℝ) : ℂ)) :=
  ((memLp_top_const (((4 * ρ ^ 2)⁻¹ : ℝ) : ℂ)
      (μ := (volume : Measure R3).restrict (Metric.closedBall (0 : R3) R))).indicator
    (s := Metric.ball (0 : R3) ρ) measurableSet_ball.nullMeasurableSet).coeFn_toLp

private theorem ae_nonneg_concentratedBallContrast (R : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᵐ x ∂((volume : Measure R3).restrict (Metric.closedBall (0 : R3) R)),
      0 ≤ (concentratedBallContrast R ρ x).re ∧ (concentratedBallContrast R ρ x).im = 0 := by
  filter_upwards [concentratedBallContrast_coeFn R ρ] with x hx
  rw [hx]
  by_cases hbx : x ∈ Metric.ball (0 : R3) ρ
  · rw [Set.indicator_of_mem hbx, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by positivity, rfl⟩
  · rw [Set.indicator_of_notMem hbx, Complex.zero_re, Complex.zero_im]
    exact ⟨le_rfl, rfl⟩

/-- Helper 3: for the concentrated absorbing ball contrast `σ_ρ = (4 ρ²)⁻¹ · 1_{ball 0 ρ}`
(`0 < ρ ≤ R`), proves `‖(S ω).G (i σ_ρ)‖ ≤ 1 / 4` AND `2 / 3 ≤ ‖u_* x‖` a.e. on `X` for EVERY
`ω ∈ [0, 1]`, EVERY `k > 0`, EVERY `γ > 0`, and EVERY `θ : R3`! -/
private theorem dampedHelmholtz3D_concentrated_ball_totalField_lower {k γ R ρ : ℝ} (hk : 0 < k)
    (hγ : 0 < γ) (θ : R3) (hR : 0 < R) (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (Y : Set R3) (hY : MeasurableSet Y) :
    let X := Metric.closedBall (0 : R3) R
    let hX : MeasurableSet X := measurableSet_closedBall
    let σ : LInfR3 X := concentratedBallContrast R ρ
    let η_star : SupportedL2 X hX := Complex.I • lInfToSupportedL2ND hX hR Subset.rfl σ
    ∀ ω ∈ Set.Icc (0 : ℝ) 1,
      ∀ᵐ x ∂((volume : Measure R3).restrict X),
        (2 / 3 : ℝ) ≤ ‖resolventTotalField
          (dampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR Subset.rfl ω) η_star x‖ := by
  intro X hX σ η_star ω hω
  let c_ρ : ℝ := (4 * ρ ^ 2)⁻¹
  let S := dampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR Subset.rfl ω
  have hBρ_sub : Metric.ball (0 : R3) ρ ⊆ X := fun y hy => by
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Metric.mem_ball, dist_zero_right] at hy
    linarith only [hy, hρR]
  have hσ_nn : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ (σ x).re ∧ (σ x).im = 0 :=
    ae_nonneg_concentratedBallContrast R hρ
  have hunit : IsUnit (1 - S.G η_star) :=
    (isUnit_one_sub_G_dampedHelmholtz3D_of_absorbing hk hγ θ hX Y hY hR Subset.rfl ω σ hσ_nn).1
  have hη_ae : ((η_star : L2R 3) : R3 → ℂ) =ᵐ[volume]
      (Metric.ball (0 : R3) ρ).indicator (fun _ : R3 => Complex.I * (c_ρ : ℂ)) := by
    filter_upwards [Lp.coeFn_smul Complex.I (lInfToSupportedL2ND hX hR Subset.rfl σ : L2R 3),
      lInfToSupportedL2ND_coeFn_damped hX hR Subset.rfl σ,
      (ae_restrict_iff' hX).mp (concentratedBallContrast_coeFn R ρ)] with y h1 h2 h3
    simp only [η_star, Submodule.coe_smul]
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    by_cases hy : y ∈ X
    · rw [Set.indicator_of_mem hy, h3 hy]
      by_cases hby : y ∈ Metric.ball (0 : R3) ρ <;> simp [c_ρ, hby]
    · rw [Set.indicator_of_notMem hy, mul_zero,
        Set.indicator_of_notMem (fun hb => hy (hBρ_sub hb))]
  have hG_le : ‖S.G η_star‖ ≤ (1 / 4 : ℝ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u => ?_
    have hu_ae : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖(u : R3 → ℂ) y‖ ≤ ‖u‖ := by
      have h := ae_le_eLpNormEssSup (f := (u : R3 → ℂ)) (μ := (volume : Measure R3).restrict X)
      filter_upwards [h] with y hy
      have hfin : eLpNormEssSup (u : R3 → ℂ) ((volume : Measure R3).restrict X) ≠ ⊤ := by
        have hm := (Lp.memLp u).eLpNorm_ne_top
        rwa [eLpNorm_exponent_top (Lp.aestronglyMeasurable u)] at hm
      have hu_eq : ‖u‖ =
          (eLpNormEssSup (u : R3 → ℂ) ((volume : Measure R3).restrict X)).toReal := by
        rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable u)]
      rw [hu_eq]
      have h2 := ENNReal.toReal_mono hfin hy
      rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h2
    dsimp only [S, dampedHelmholtzFreqScaledSystem3D]
    rw [dampedHelmholtzVolumeBilin3D_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg ω)]
    have hLInf_le : ‖dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR Subset.rfl
          (scatteredSourceOp 0 0 hX η_star u)‖ ≤ (1 / 4 : ℝ) * ‖u‖ := by
      rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
      have hae_x : ∀ᵐ x ∂((volume : Measure R3).restrict X),
          ‖(dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR Subset.rfl
            (scatteredSourceOp 0 0 hX η_star u) : R3 → ℂ) x‖ ≤ (1 / 4 : ℝ) * ‖u‖ := by
        filter_upwards [dampedHelmholtzL2ToLInfOp_coeFn (k := k) hγ hX hR Subset.rfl
            (scatteredSourceOp 0 0 hX η_star u), ae_restrict_mem hX] with x hx_coe hx
        rw [hx_coe]
        unfold dampedHelmholtzL2ToLInfRaw
        have hraw_eq : ∫ y in X, dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) *
              (scatteredSourceOp 0 0 hX η_star u : R3 → ℂ) y =
            ∫ y in Metric.ball (0 : R3) ρ, dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) *
              ((Complex.I * (c_ρ : ℂ)) * u y) := by
          have h1 : ∫ y in X, dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) *
                (scatteredSourceOp 0 0 hX η_star u : R3 → ℂ) y =
              ∫ y in X, (Metric.ball (0 : R3) ρ).indicator
                (fun y => dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) *
                  ((Complex.I * (c_ρ : ℂ)) * u y)) y := by
            refine setIntegral_congr_ae hX ?_
            filter_upwards [scatteredSourceOp_coeFn 0 0 hX η_star u, hη_ae] with y hsy hηy hyX
            rw [hsy]
            simp only [scatteredSourceFun, Set.indicator_of_mem hyX, planeWaveFun, neg_zero,
              inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hηy]
            by_cases hby : y ∈ Metric.ball (0 : R3) ρ <;> simp [hby]
          rw [h1, setIntegral_indicator measurableSet_ball, Set.inter_eq_right.mpr hBρ_sub]
        rw [hraw_eq]
        have hpt_eNorm : ∫⁻ y in Metric.ball (0 : R3) ρ,
            ‖dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) *
              ((Complex.I * (c_ρ : ℂ)) * u y)‖ₑ ≤
            ENNReal.ofReal ((1 / 4 : ℝ) * ‖u‖) := by
          have hae_le : ∀ᵐ y ∂((volume : Measure R3).restrict (Metric.ball (0 : R3) ρ)),
              ‖dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) *
                ((Complex.I * (c_ρ : ℂ)) * u y)‖ₑ ≤
              ENNReal.ofReal (c_ρ * ‖u‖) * ‖helmholtzGreen3D 0 (x - y)‖ₑ := by
            have hu_B : ∀ᵐ y ∂((volume : Measure R3).restrict (Metric.ball (0 : R3) ρ)),
                ‖(u : R3 → ℂ) y‖ ≤ ‖u‖ :=
              ae_mono (Measure.restrict_mono hBρ_sub le_rfl) hu_ae
            filter_upwards [hu_B] with y huy
            rw [← ofReal_norm, ← ofReal_norm,
              ← ENNReal.ofReal_mul (by dsimp only [c_ρ]; positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos (by dsimp only [c_ρ]; positivity)]
            have hG0 : ‖dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y)‖ ≤
                ‖helmholtzGreen3D 0 (x - y)‖ :=
              norm_dampedGreen3D_le_helmholtzGreen3D
                (by rw [dampedHelmholtzAlpha_re]; exact hγ) (x - y)
            have hcρ_nn : 0 ≤ c_ρ := by dsimp only [c_ρ]; positivity
            have h1 := mul_le_mul hG0
              (mul_le_mul_of_nonneg_left huy hcρ_nn) (by positivity) (norm_nonneg _)
            calc ‖dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y)‖ * (c_ρ * ‖(u : R3 → ℂ) y‖)
                ≤ ‖helmholtzGreen3D 0 (x - y)‖ * (c_ρ * ‖u‖) := h1
              _ = c_ρ * ‖u‖ * ‖helmholtzGreen3D 0 (x - y)‖ := by ring
          calc ∫⁻ y in Metric.ball (0 : R3) ρ,
                ‖dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) *
                  ((Complex.I * (c_ρ : ℂ)) * u y)‖ₑ
              ≤ ∫⁻ y in Metric.ball (0 : R3) ρ,
                  ENNReal.ofReal (c_ρ * ‖u‖) * ‖helmholtzGreen3D 0 (x - y)‖ₑ :=
                lintegral_mono_ae hae_le
            _ = ENNReal.ofReal (c_ρ * ‖u‖) *
                  ∫⁻ y in Metric.ball (0 : R3) ρ, ‖helmholtzGreen3D 0 (x - y)‖ₑ :=
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
            _ ≤ ENNReal.ofReal (c_ρ * ‖u‖) * ENNReal.ofReal (ρ ^ 2) :=
                mul_le_mul' le_rfl (lintegral_eNorm_helmholtzGreen3D_ball_le hρ x)
            _ = ENNReal.ofReal (c_ρ * ‖u‖ * ρ ^ 2) :=
                (ENNReal.ofReal_mul (by dsimp only [c_ρ]; positivity)).symm
            _ = ENNReal.ofReal ((1 / 4 : ℝ) * ‖u‖) := by
                congr 1; dsimp only [c_ρ]; field_simp [hρ.ne']
        have hnorm_e : ‖∫ y in Metric.ball (0 : R3) ρ,
            dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) *
              ((Complex.I * (c_ρ : ℂ)) * u y)‖ₑ ≤ ENNReal.ofReal ((1 / 4 : ℝ) * ‖u‖) :=
          (eNorm_integral_le_lintegral_eNorm _).trans hpt_eNorm
        have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm_e
        rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
          ENNReal.toReal_ofReal (by positivity)] at h2
      calc (eLpNormEssSup _ ((volume : Measure R3).restrict X)).toReal
          ≤ (ENNReal.ofReal ((1 / 4 : ℝ) * ‖u‖)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hae_x)
        _ = (1 / 4 : ℝ) * ‖u‖ := ENNReal.toReal_ofReal (by positivity)
    have hω_sq : ω ^ 2 ≤ 1 := by nlinarith only [hω.1, hω.2]
    calc ω ^ 2 * ‖dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR Subset.rfl
            (scatteredSourceOp 0 0 hX η_star u)‖
        ≤ 1 * ((1 / 4 : ℝ) * ‖u‖) :=
          mul_le_mul hω_sq hLInf_le (norm_nonneg _) zero_le_one
      _ = (1 / 4 : ℝ) * ‖u‖ := one_mul _
  -- 4-line nonvanishing bound: `u_* - G u_* = u₀`, `‖G‖ ≤ 1/4`, `‖u₀‖ ≤ 1` ⇒ `‖u_* - u₀‖ ≤ 1/3`!
  let u_star : LInfR3 X := resolventTotalField S η_star
  have hu_eq : u_star - S.G η_star u_star = S.u₀ :=
    one_sub_apply_lsResolvent S η_star hunit S.u₀
  have hu0_le1 : ‖S.u₀‖ ≤ 1 := norm_incidentPlaneWave_le_one k θ X
  have hGu_le : ‖S.G η_star u_star‖ ≤ (1 / 4 : ℝ) * ‖u_star‖ :=
    ((S.G η_star).le_opNorm u_star).trans (mul_le_mul_of_nonneg_right hG_le (norm_nonneg _))
  have hu_norm_le : ‖u_star‖ ≤ (4 / 3 : ℝ) := by
    have htri : ‖u_star‖ ≤ ‖S.u₀‖ + ‖S.G η_star u_star‖ := by
      have hadd : u_star = S.u₀ + S.G η_star u_star := eq_add_of_sub_eq hu_eq
      conv_lhs => rw [hadd]
      exact norm_add_le _ _
    linarith only [htri, hu0_le1, hGu_le]
  have hdiff_le : ‖u_star - S.u₀‖ ≤ (1 / 3 : ℝ) := by
    have hsub : u_star - S.u₀ = S.G η_star u_star := sub_eq_of_eq_add' (eq_add_of_sub_eq hu_eq)
    rw [hsub]
    linarith only [hGu_le, hu_norm_le]
  have hdiff_ae : ∀ᵐ x ∂((volume : Measure R3).restrict X),
      ‖(u_star - S.u₀ : LInfR3 X) x‖ ≤ (1 / 3 : ℝ) := by
    have h := ae_le_eLpNormEssSup (f := ((u_star - S.u₀ : LInfR3 X) : R3 → ℂ))
      (μ := (volume : Measure R3).restrict X)
    filter_upwards [h] with x hx
    have hfin : eLpNormEssSup ((u_star - S.u₀ : LInfR3 X) : R3 → ℂ)
        ((volume : Measure R3).restrict X) ≠ ⊤ := by
      have hm := (Lp.memLp (u_star - S.u₀)).eLpNorm_ne_top
      rwa [eLpNorm_exponent_top (Lp.aestronglyMeasurable _)] at hm
    have heq : ‖u_star - S.u₀‖ = (eLpNormEssSup ((u_star - S.u₀ : LInfR3 X) : R3 → ℂ)
        ((volume : Measure R3).restrict X)).toReal := by
      rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    have h2 := ENNReal.toReal_mono hfin hx
    rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), ← heq] at h2
    exact h2.trans hdiff_le
  filter_upwards [hdiff_ae, Lp.coeFn_sub u_star S.u₀, incidentPlaneWave_coeFn k θ X]
    with x hd hsub hu0
  have hnorm_sub : ‖u_star x - S.u₀ x‖ ≤ (1 / 3 : ℝ) := by
    rw [← Pi.sub_apply, ← hsub]; exact hd
  have hu0_norm : ‖S.u₀ x‖ = 1 := by
    change ‖(incidentPlaneWave k θ X : R3 → ℂ) x‖ = 1
    rw [hu0, norm_planeWaveFun]
  have htri := norm_sub_norm_le (S.u₀ x) (u_star x)
  rw [norm_sub_rev] at htri
  linarith only [htri, hu0_norm, hnorm_sub]

/-- Helper 4: exact `L²` norm `‖i • lInfToSupportedL2ND (concentratedBallContrast R ρ)‖ =
√(π / (12 ρ))` parameterized by opaque `(R, ρ)` so kernel `whnf` never unfolds `ρ`. -/
private theorem norm_I_smul_ball_indicator_L2 {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hρR : ρ ≤ R) :
    let X := Metric.closedBall (0 : R3) R
    let hX : MeasurableSet X := measurableSet_closedBall
    ‖Complex.I • lInfToSupportedL2ND hX hR Subset.rfl (concentratedBallContrast R ρ)‖ =
      Real.sqrt (Real.pi / (12 * ρ)) := by
  intro X hX
  let c_ρ : ℝ := (4 * ρ ^ 2)⁻¹
  have hcρ_pos : 0 < c_ρ := by dsimp only [c_ρ]; positivity
  have hBρ_sub : Metric.ball (0 : R3) ρ ⊆ X := fun y hy => by
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Metric.mem_ball, dist_zero_right] at hy
    linarith only [hy, hρR]
  let σ : LInfR3 X := concentratedBallContrast R ρ
  have hI : ‖Complex.I • lInfToSupportedL2ND hX hR Subset.rfl σ‖ =
      ‖lInfToSupportedL2ND hX hR Subset.rfl σ‖ :=
    norm_I_smul_eq (lInfToSupportedL2ND hX hR Subset.rfl σ)
  rw [hI]
  have hσ_ae : ((lInfToSupportedL2ND hX hR Subset.rfl σ : L2R 3) : R3 → ℂ) =ᵐ[volume]
      (Metric.ball (0 : R3) ρ).indicator (fun _ : R3 => (c_ρ : ℂ)) := by
    filter_upwards [lInfToSupportedL2ND_coeFn_damped hX hR Subset.rfl σ,
      (ae_restrict_iff' hX).mp (concentratedBallContrast_coeFn R ρ)] with y h1 h2
    rw [h1]
    by_cases hy : y ∈ X
    · rw [Set.indicator_of_mem hy, h2 hy]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (fun hb => hy (hBρ_sub hb))]
  have hmem2 : MemLp ((Metric.ball (0 : R3) ρ).indicator (fun _ : R3 => (c_ρ : ℂ))) 2 volume :=
    memLp_indicator_const 2 measurableSet_ball.nullMeasurableSet (c_ρ : ℂ)
      (Or.inr (by rw [volume_ball_R3 0 hρ.le]; exact ENNReal.ofReal_ne_top))
  have hcoe : (lInfToSupportedL2ND hX hR Subset.rfl σ : L2R 3) = hmem2.toLp _ := by
    apply Lp.ext; exact hσ_ae.trans hmem2.coeFn_toLp.symm
  change ‖(lInfToSupportedL2ND hX hR Subset.rfl σ : L2R 3)‖ = _
  rw [hcoe, Lp.norm_toLp,
    eLpNorm_indicator_const measurableSet_ball.nullMeasurableSet (by norm_num) (by norm_num),
    volume_ball_R3 0 hρ.le, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hcρ_pos, ENNReal.toReal_ofNat, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hcρ_pos.le, ENNReal.toReal_ofReal (by positivity), ← Real.sqrt_eq_rpow]
  rw [← Real.sqrt_sq hcρ_pos.le, ← Real.sqrt_mul (sq_nonneg c_ρ)]
  congr 1
  dsimp only [c_ρ]
  field_simp [hρ.ne']
  ring

private theorem witness_B_lt_of_rho_le {B c_G ρ G_norm η_norm : ℝ} (hB : 0 < B)
    (hcG : 0 < c_G) (hρ : 0 < ρ) (hρB : ρ ≤ Real.pi * c_G ^ 2 / (12 * (B + 1) ^ 2))
    (hG : c_G ≤ G_norm) (hη : η_norm = Real.sqrt (Real.pi / (12 * ρ))) :
    B < G_norm * η_norm := by
  have hsq : (B + 1) ^ 2 ≤ c_G ^ 2 * (Real.pi / (12 * ρ)) := by
    have h1 : 12 * (B + 1) ^ 2 * ρ ≤ Real.pi * c_G ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hρB (by positivity : 0 ≤ 12 * (B + 1) ^ 2)
      have hcancel : 12 * (B + 1) ^ 2 * (Real.pi * c_G ^ 2 / (12 * (B + 1) ^ 2)) =
          Real.pi * c_G ^ 2 :=
        mul_div_cancel₀ (Real.pi * c_G ^ 2) (by positivity)
      linarith only [hmul, hcancel]
    rw [mul_div_assoc', le_div_iff₀ (by positivity : 0 < 12 * ρ)]
    linarith only [h1]
  have hprod_ge : B + 1 ≤ c_G * Real.sqrt (Real.pi / (12 * ρ)) := by
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by linarith only [hB]), Real.sqrt_mul (sq_nonneg c_G),
      Real.sqrt_sq hcG.le] at h1
    exact h1
  have h2 : c_G * Real.sqrt (Real.pi / (12 * ρ)) ≤ G_norm * η_norm := by
    rw [hη]
    exact mul_le_mul_of_nonneg_right hG (Real.sqrt_nonneg _)
  linarith only [hprod_ge, h2]

private theorem exists_concentrated_ball_beyondBorn_radius {k γ R B : ℝ}
    (hk : 0 < k) (hγ : 0 < γ) (θ : R3) (hR : 0 < R) (hB : 0 < B)
    (Y : Set R3) (hY : MeasurableSet Y) :
    let X := Metric.closedBall (0 : R3) R
    let hX : MeasurableSet X := measurableSet_closedBall
    let S_H := dampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR Subset.rfl
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R ∧
      B < ‖(S_H 1).G‖ *
        ‖Complex.I • lInfToSupportedL2ND hX hR Subset.rfl (concentratedBallContrast R ρ)‖ := by
  intro X hX S_H
  obtain ⟨c_G, hcG_pos, hcG_le⟩ := dampedHelmholtz3D_opNorm_lower_bound hk hγ hR
  let ρ : ℝ := min R (Real.pi * c_G ^ 2 / (12 * (B + 1) ^ 2))
  have hρ_pos : 0 < ρ := lt_min hR (by positivity)
  have hρ_le_R : ρ ≤ R := min_le_left _ _
  have hρ_le_B : ρ ≤ Real.pi * c_G ^ 2 / (12 * (B + 1) ^ 2) := min_le_right _ _
  have hη_norm :
      ‖Complex.I • lInfToSupportedL2ND hX hR Subset.rfl (concentratedBallContrast R ρ)‖ =
        Real.sqrt (Real.pi / (12 * ρ)) :=
    norm_I_smul_ball_indicator_L2 hR hρ_pos hρ_le_R
  exact ⟨ρ, hρ_pos, hρ_le_R,
    witness_B_lt_of_rho_le hB hcG_pos hρ_pos hρ_le_B hcG_le hη_norm⟩

private theorem exists_infiniteDim_3D_dampedHelmholtz_bornToBeyondBorn_witness_of_sigma
    {k γ R B : ℝ} (hk : 0 < k) (hγ : 0 < γ) (θ : R3) (hR : 0 < R)
    {X : Set R3} (hX : MeasurableSet X) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (Y : Set R3) (hY : MeasurableSet Y)
    (hT : ‖spatialProj X hX * spectralProj Y hY‖ < 1)
    (σ : LInfR3 X)
    (hσ_nn : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ (σ x).re ∧ (σ x).im = 0)
    (hB_lt : B < ‖(dampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub 1).G‖ *
      ‖Complex.I • lInfToSupportedL2ND hX hR hXsub σ‖)
    (hnonvan_all : ∀ ω ∈ Set.Icc (0 : ℝ) 1,
      ∀ᵐ x ∂((volume : Measure R3).restrict X),
        (2 / 3 : ℝ) ≤ ‖resolventTotalField
          (dampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub ω)
          (Complex.I • lInfToSupportedL2ND hX hR hXsub σ) x‖) :
    let S_H := dampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub
    let η_star := Complex.I • lInfToSupportedL2ND hX hR hXsub σ
    (∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ (σ x).re ∧ (σ x).im = 0) ∧
    B < ‖(S_H 1).G‖ * ‖η_star‖ ∧
    (∀ ω ∈ Set.Icc (0 : ℝ) 1,
      IsUnit (1 - (S_H ω).G η_star) ∧
        (∀ᵐ x ∂((volume : Measure R3).restrict X),
          (2 / 3 : ℝ) ≤ ‖resolventTotalField (S_H ω) η_star x‖) ∧
        (∃ K_ω : L2R 3 →L[ℂ] SupportedL2 X hX,
          ∀ x : SupportedL2 X hX, K_ω (distortedBornDeriv (S_H ω) η_star x) = x) ∧
        (∀ φ : 𝓢(R3, ℂ),
          ∫ x : R3, dampedHelmholtzVolumeRaw k γ ω η_star (resolventTotalField (S_H ω) η_star) x *
              (Δ φ x + ((k : ℂ) + Complex.I * (γ : ℂ)) ^ 2 * φ x) =
            -((ω ^ 2 : ℝ) : ℂ) *
              ∫ y in X, ((η_star : L2R 3) y * resolventTotalField (S_H ω) η_star y) * φ y)) ∧
    ∃ (ω_0 κ_path M_path r_path : ℝ) (M : ℕ)
      (K_param : ℝ → SupportedL2 X hX → (L2R 3 →L[ℂ] SupportedL2 X hX)),
      0 < ω_0 ∧ ω_0 ≤ 1 ∧ 0 < κ_path ∧ 0 ≤ M_path ∧ 0 < r_path ∧ 1 ≤ M ∧
      ‖(S_H ω_0).G‖ * ‖η_star‖ < 1 / 2 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ η_bg : SupportedL2 X hX, ‖η_bg - η_star‖ ≤ r_path →
        IsUniformGalerkinDbimTubePoint (S_H t) κ_path M_path r_path η_bg (K_param t η_bg)) := by
  intro S_H η_star
  obtain ⟨hgood, ω_0, κ_path, M_path, r_path, M, K_param, hω0_pos, hω0_le1, hκ_pos, hM_nn,
    hr_pos, hM, hborn, htube, _⟩ :=
    dampedHelmholtz3D_absorbing_oracleFree_beyondBorn_continuation hk hγ θ hX Y hY hR hXsub hT
      σ hσ_nn (fun ω hω => ⟨2 / 3, by norm_num, hnonvan_all ω hω⟩)
  refine ⟨hσ_nn, hB_lt, fun ω hω => ?_, ω_0, κ_path, M_path, r_path, M, K_param, hω0_pos,
    hω0_le1, hκ_pos, hM_nn, hr_pos, hM, hborn, htube⟩
  exact ⟨(hgood ω hω).1, hnonvan_all ω hω, (hgood ω hω).2,
    fun φ => dampedHelmholtz_volumeRaw_distributional k hγ ω hXsub η_star
      (resolventTotalField (S_H ω) η_star) φ⟩

/-- **CROWN ZERO-ABSTRACT-HYPOTHESIS STRICTLY INFINITE-DIMENSIONAL LITERAL OSCILLATORY DAMPED
OUTGOING 3D HELMHOLTZ ARBITRARY-`B` BORN-TO-BEYOND-BORN WITNESS (`∀ k > 0, ∀ γ > 0, ∀ θ : R3,
∀ R > 0, ∀ B > 0`):**
constructs an explicit absorbing ball contrast `η_B = i σ_ρ` (`σ_ρ ≥ 0` a.e. on `closedBall 0 R`)
satisfying with **ZERO abstract hypotheses**:
1. Both `SupportedL2 (closedBall 0 R)` and `LInfR3 (closedBall 0 R)` are **strictly
   infinite-dimensional** (`¬ FiniteDimensional ℂ`);
2. At target frequency `ω = 1`, **`B < ‖(S_H 1).G‖ * ‖η_star‖`** (arbitrarily deep past Born's
   radius!);
3. At EVERY `ω ∈ [0, 1]`, unconditional non-resonance, exact closed-form distorted-Born left
   invertibility, `2 / 3 ≤ ‖u_* x‖` a.e. on `X`, AND literal whole-space distributional damped
   3D Helmholtz PDE `(Δ + (k + i γ)²) (ω² G_{γ - i k} ⋆ (1_X η_* u_*)) = -ω² (1_X η_* u_*)`;
4. Fires Step 38's 100% oracle-free all-stage Morozov finite-dimensional Galerkin continuation
   directly from vacuum (`‖(S_H ω_0).G‖ * ‖η_star‖ < 1 / 2`)! -/
theorem exists_infiniteDim_3D_dampedHelmholtz_bornToBeyondBorn_witness {k γ R B : ℝ}
    (hk : 0 < k) (hγ : 0 < γ) (θ : R3) (hR : 0 < R) (hB : 0 < B)
    (Y : Set R3) (hY : MeasurableSet Y)
    (hT : ‖spatialProj (Metric.closedBall (0 : R3) R) measurableSet_closedBall *
      spectralProj Y hY‖ < 1) :
    let X := Metric.closedBall (0 : R3) R
    let hX : MeasurableSet X := measurableSet_closedBall
    let S_H := dampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR Subset.rfl
    ¬ FiniteDimensional ℂ (SupportedL2 X hX) ∧
    ¬ FiniteDimensional ℂ (LInfR3 X) ∧
    ∃ σ : LInfR3 X,
      (∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ (σ x).re ∧ (σ x).im = 0) ∧
      let η_star := Complex.I • lInfToSupportedL2ND hX hR Subset.rfl σ
      B < ‖(S_H 1).G‖ * ‖η_star‖ ∧
      (∀ ω ∈ Set.Icc (0 : ℝ) 1,
        IsUnit (1 - (S_H ω).G η_star) ∧
          (∀ᵐ x ∂((volume : Measure R3).restrict X),
            (2 / 3 : ℝ) ≤ ‖resolventTotalField (S_H ω) η_star x‖) ∧
          (∃ K_ω : L2R 3 →L[ℂ] SupportedL2 X hX,
            ∀ x : SupportedL2 X hX, K_ω (distortedBornDeriv (S_H ω) η_star x) = x) ∧
          (∀ φ : 𝓢(R3, ℂ),
            ∫ x : R3, dampedHelmholtzVolumeRaw k γ ω η_star (resolventTotalField (S_H ω) η_star) x *
                (Δ φ x + ((k : ℂ) + Complex.I * (γ : ℂ)) ^ 2 * φ x) =
              -((ω ^ 2 : ℝ) : ℂ) *
                ∫ y in X, ((η_star : L2R 3) y * resolventTotalField (S_H ω) η_star y) * φ y)) ∧
      ∃ (ω_0 κ_path M_path r_path : ℝ) (M : ℕ)
        (K_param : ℝ → SupportedL2 X hX → (L2R 3 →L[ℂ] SupportedL2 X hX)),
        0 < ω_0 ∧ ω_0 ≤ 1 ∧ 0 < κ_path ∧ 0 ≤ M_path ∧ 0 < r_path ∧ 1 ≤ M ∧
        ‖(S_H ω_0).G‖ * ‖η_star‖ < 1 / 2 ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ η_bg : SupportedL2 X hX, ‖η_bg - η_star‖ ≤ r_path →
          IsUniformGalerkinDbimTubePoint (S_H t) κ_path M_path r_path η_bg (K_param t η_bg)) := by
  intro X hX S_H
  obtain ⟨ρ, hρ_pos, hρ_le_R, hB_lt⟩ :=
    exists_concentrated_ball_beyondBorn_radius hk hγ θ hR hB Y hY
  exact ⟨not_finiteDimensional_SupportedL2_closedBall hR,
    not_finiteDimensional_LInfR3_closedBall hR,
    concentratedBallContrast R ρ,
    exists_infiniteDim_3D_dampedHelmholtz_bornToBeyondBorn_witness_of_sigma
      hk hγ θ hR hX Subset.rfl Y hY hT (concentratedBallContrast R ρ)
      (ae_nonneg_concentratedBallContrast R hρ_pos) hB_lt
      (dampedHelmholtz3D_concentrated_ball_totalField_lower hk hγ θ hR hρ_pos hρ_le_R Y hY)⟩

end DampedHelmholtzBeyondBornSystem3D

end MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND

