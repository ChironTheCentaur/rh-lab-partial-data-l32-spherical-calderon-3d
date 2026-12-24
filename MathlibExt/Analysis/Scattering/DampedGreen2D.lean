/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HankelGreen2D

/-!
# The damped 2D Green's function, its Fourier transform, and limiting absorption

Rung R5d-1 of the 2D forward theory (diffraction-tomography link 5): the 2D counterpart of the
Fourier input that the 3D Rellich lemma (`RellichVolumePotential3DND`) takes from
`DampedHelmholtz3DAccretiveContinuationND`. In 3D the damped Green's function is explicit; in 2D it
is a Bessel function, `G_α(x) = K₀(α|x|) / (2π) = (i/4) H₀⁽¹⁾(iα|x|)`, so its Fourier transform has
to be computed.

## Main definitions

* `dampedGreen2D α x = e^{-α|x|} (2α|x|)^{-1/2} hankelInt(iα|x|) / (2π)`, through Hankel's integral
  `hankelInt` of `HankelGreen2D` (complex argument `iα|x|`, which lies in the closed upper
  half-plane whenever `Re α ≥ 0`, so the R5a estimates apply).

## Main results

* `fourier_dampedGreen2D`: for every `Re α > 0`, `𝓕 G_α (ξ) = 1 / (4π²|ξ|² + α²)`.
* `integrable_dampedGreen2D`: `G_α ∈ L¹(ℝ²)` for `Re α > 0`.
* `dampedGreen2D_neg_I_mul`: `G_{-ik} = Φ_k = green2D k` away from the origin (`k > 0`).
* `tendsto_dampedGreen2D`: `G_{γ-ik}(x) → Φ_k(x)` as `γ → 0⁺` (`x ≠ 0`), with the uniform bound
  `norm_dampedGreen2D_le_of_le` away from the origin.
* `tendsto_damped_volumePotential2D`: for `s ∈ L¹` vanishing outside `closedBall 0 R` and
  `|x| > R`, `∫ G_{γ-ik}(x - y) s(y) dy → volumePotential2D k s x` as `γ → 0⁺`.
* `hasDerivAt_integral_of_holo`: a general tool, holomorphy of `z ↦ ∫ F z x dμ` from
  holomorphy in `z` and a uniform integrable bound (Cauchy estimates give the derivative bound).

## Route

1. Real `a > 0` (`dampedGreen2D_ofReal_eq`): Hankel's integral at `iw` is real; the substitution
   `u = w (cosh θ - 1)` turns it into `√(2w) ∫₀^∞ e^{-w(cosh θ - 1)} dθ`; `v = e^θ` and
   `v = (2a/r)t` give the heat-kernel (subordination) form
   `G_a(x) = ∫₀^∞ (4πt)⁻¹ e^{-a²t - |x|²/(4t)} dt`.
2. `fourier_dampedGreen2D_ofReal`: Gaussian Fourier transform in `x` and Fubini give
   `∫₀^∞ e^{-(a² + 4π²|ξ|²)t} dt = 1/(a² + 4π²|ξ|²)`.
3. Analytic continuation in `α` over the right half-plane (identity theorem), using
   `hasDerivAt_integral_of_holo` twice (for `hankelInt(iα|x|)` and for the Fourier integral) with
   the majorant `e^{-c|x|} (2c|x|)^{-1/2} √π / (2π)`, integrable on `ℝ²`.
4. Continuity of Hankel's integral on the closed upper half-plane (dominated by `e^{-u}u^{-1/2}`)
   gives the boundary value `α = -ik`, where the closed form reduces to `(i/4) H₀⁽¹⁾(k|x|)`.

## Not in this file (rung R5d-2)

The quadric / contour-shift / rotation steps in `ℝ²`, the Fourier-side dominated convergence
(`domBound` in 3D), and the assembly `rellich_volumePotential2D`.
-/

set_option autoImplicit false

@[expose] public section

open scoped RealInnerProductSpace FourierTransform
open MeasureTheory Complex Filter Topology Set Metric
open MathlibExt.Analysis.Scattering.HankelGreen2D

namespace MathlibExt.Analysis.Scattering.DampedGreen2D

/-! ### Holomorphic parametric integrals -/

section Holo

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The derivative of an a.e.-holomorphic family is a.e.-strongly measurable. -/
theorem aestronglyMeasurable_deriv {F : ℂ → α → ℂ} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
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

/-- **Holomorphy of parametric integrals.** If `z ↦ F z x` is holomorphic on `ball z₀ R` for a.e.
`x`, with an integrable bound uniform on the ball, then `z ↦ ∫ F z x` has a complex derivative at
`z₀` (Cauchy estimates turn the bound into a derivative bound). -/
theorem hasDerivAt_integral_of_holo {F : ℂ → α → ℂ} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hF_meas : ∀ z ∈ ball z₀ R, AEStronglyMeasurable (F z) μ)
    (hF_diff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z => F z x) (ball z₀ R))
    {bound : α → ℝ} (hbound : ∀ᵐ x ∂μ, ∀ z ∈ ball z₀ R, ‖F z x‖ ≤ bound x)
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
    (aestronglyMeasurable_deriv hR hF_meas hF_diff) ?_ (hbound_int.div_const _) ?_).2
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

/-! ### Continuity of Hankel's integral on the closed upper half-plane -/

theorem continuousAt_hankelKernel {z₀ : ℂ} (hz₀ : z₀ ≠ 0) (hz : 0 ≤ z₀.im) {u : ℝ} (hu : 0 ≤ u) :
    ContinuousAt (fun z => hankelKernel z u) z₀ := by
  unfold hankelKernel
  have h2 : (2 * z₀) ≠ 0 := mul_ne_zero two_ne_zero hz₀
  exact ((continuousAt_const.add (continuousAt_const.div (continuousAt_const.mul
    continuousAt_id) h2)).cpow continuousAt_const
    (one_add_mem_slitPlane (re_I_mul_div_nonneg hz hu)))

theorem continuousWithinAt_hankelInt {z₀ : ℂ} (hz₀ : z₀ ≠ 0) (hz : 0 ≤ z₀.im) :
    ContinuousWithinAt hankelInt {z | 0 ≤ z.im} z₀ := by
  unfold hankelInt
  have hW : Measurable hankelWeight := by unfold hankelWeight; fun_prop
  refine continuousWithinAt_of_dominated (bound := hankelWeight) ?_ ?_
    integrableOn_hankelWeight ?_
  · exact Eventually.of_forall fun z => ((Complex.measurable_ofReal.comp hW).mul
      (measurable_hankelKernel_uncurry.comp (measurable_const.prodMk measurable_id))
      ).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with z (hz' : 0 ≤ z.im)
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hankelWeight_nonneg (le_of_lt hu))]
    exact mul_le_of_le_one_right (hankelWeight_nonneg (le_of_lt hu))
      (norm_hankelKernel_le_one hz' (le_of_lt hu))
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
    exact (continuousAt_const.mul
      (continuousAt_hankelKernel hz₀ hz (le_of_lt hu))).continuousWithinAt

/-! ### The damped Green's function -/

/-- The damped 2D Green's function `G_α(x) = K₀(α|x|) / (2π) = (i/4) H₀⁽¹⁾(iα|x|)`, through
Hankel's integral: `G_α(x) = e^{-α|x|} (2α|x|)^{-1/2} hankelInt(iα|x|) / (2π)`. For `Re α > 0` it
is the fundamental solution of `-Δ + α²`; at `α = -ik` it is the outgoing `Φ_k = green2D k`. -/
noncomputable def dampedGreen2D (α : ℂ) (x : R2) : ℂ :=
  Complex.exp (-(α * ‖x‖)) * (2 * α * ‖x‖) ^ (-(1 / 2 : ℂ)) * hankelInt (I * α * ‖x‖) /
    (2 * Real.pi)

theorem im_I_mul_mul (α : ℂ) (r : ℝ) : (I * α * r).im = α.re * r := by
  simp [Complex.mul_im, Complex.mul_re]

theorem norm_cpow_neg_half (w : ℂ) : ‖w ^ (-(1 / 2 : ℂ))‖ = ‖w‖ ^ (-(1 / 2 : ℝ)) := by
  have := Complex.norm_cpow_real w (-(1 / 2))
  push_cast at this
  exact this

/-- `‖G_α(x)‖ ≤ e^{-Re α |x|} (2|α||x|)^{-1/2} √π / (2π)` on the closed right half-plane. -/
theorem norm_dampedGreen2D_le {α : ℂ} (hα : 0 ≤ α.re) (x : R2) :
    ‖dampedGreen2D α x‖ ≤
      Real.exp (-(α.re * ‖x‖)) * (2 * ‖α‖ * ‖x‖) ^ (-(1 / 2 : ℝ)) * Real.sqrt Real.pi /
        (2 * Real.pi) := by
  unfold dampedGreen2D
  rw [norm_div, norm_mul, norm_mul, Complex.norm_exp, norm_cpow_neg_half]
  have h2 : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [h2]
  have hre : (-(α * (‖x‖ : ℂ))).re = -(α.re * ‖x‖) := by simp
  have hn : ‖2 * α * (‖x‖ : ℂ)‖ = 2 * ‖α‖ * ‖x‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]; simp
  rw [hre, hn]
  gcongr
  exact norm_hankelInt_le (by rw [im_I_mul_mul]; exact mul_nonneg hα (norm_nonneg _))

/-- Continuity of `α ↦ G_α(x)` on the closed right half-plane at a nonzero point `α₀` with
`α₀ |x|` off the slit. -/
theorem continuousWithinAt_dampedGreen2D {α₀ : ℂ} (hα₀ : α₀ ≠ 0) (hre : 0 ≤ α₀.re) {x : R2}
    (hx : x ≠ 0) (hslit : 2 * α₀ * (‖x‖ : ℂ) ∈ Complex.slitPlane) :
    ContinuousWithinAt (fun α => dampedGreen2D α x) {α | 0 ≤ α.re} α₀ := by
  unfold dampedGreen2D
  have hx0 : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
  have hH : ContinuousWithinAt (fun α : ℂ => hankelInt (I * α * ‖x‖)) {α | 0 ≤ α.re} α₀ := by
    have hz : I * α₀ * ‖x‖ ≠ 0 := mul_ne_zero (mul_ne_zero I_ne_zero hα₀) hx0
    have hc := continuousWithinAt_hankelInt hz
      (by rw [im_I_mul_mul]; exact mul_nonneg hre (norm_nonneg _))
    refine ContinuousWithinAt.comp (g := hankelInt) (f := fun α : ℂ => I * α * ‖x‖) hc
      (by fun_prop : Continuous fun α : ℂ => I * α * ‖x‖).continuousWithinAt ?_
    intro α (hα : 0 ≤ α.re)
    change 0 ≤ (I * α * ‖x‖).im
    rw [im_I_mul_mul]; exact mul_nonneg hα (norm_nonneg _)
  refine ContinuousWithinAt.div (ContinuousWithinAt.mul (ContinuousWithinAt.mul
    (by fun_prop) ?_) hH) continuousWithinAt_const (by
      exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0))
  exact ((by fun_prop : Continuous fun α : ℂ => 2 * α * ‖x‖).continuousAt.cpow
    continuousAt_const hslit).continuousWithinAt

/-- `(c · (-i))^{-1/2} = c^{-1/2} e^{iπ/4}` for `c > 0`. -/
theorem cpow_neg_half_mul_neg_I {c : ℝ} (hc : 0 < c) :
    ((c : ℂ) * -I) ^ (-(1 / 2 : ℂ)) =
      ((Real.sqrt c)⁻¹ : ℝ) * Complex.exp ((Real.pi / 4 : ℝ) * I) := by
  have hne : (c : ℂ) * -I ≠ 0 := mul_ne_zero (by exact_mod_cast hc.ne') (neg_ne_zero.mpr I_ne_zero)
  rw [Complex.cpow_def_of_ne_zero hne, Complex.log_ofReal_mul hc (neg_ne_zero.mpr I_ne_zero),
    Complex.log_neg_I]
  have hs : ((Real.sqrt c)⁻¹ : ℝ) = Real.exp (Real.log c * (-(1 / 2))) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hc.le, Real.rpow_def_of_pos hc]
  rw [hs, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem sqrt_two_div_eq {c : ℝ} (hc : 0 < c) :
    Real.sqrt (2 / (Real.pi * (c / 2))) = 2 / (Real.sqrt Real.pi * Real.sqrt c) := by
  have hpi := Real.pi_pos
  rw [show 2 / (Real.pi * (c / 2)) = 4 / (Real.pi * c) by field_simp; ring,
    Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ Real.pi * c),
    Real.sqrt_mul hpi.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- At `α = -ik` the damped Green's function is the outgoing one, `G_{-ik} = Φ_k`. -/
theorem dampedGreen2D_neg_I_mul {k : ℝ} (hk : 0 < k) {x : R2} (hx : x ≠ 0) :
    dampedGreen2D (-(I * k)) x = green2D k x := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hc : 0 < 2 * k * ‖x‖ := by positivity
  unfold dampedGreen2D green2D hankel0 hankelLead
  have h1 : -(-(I * (k : ℂ)) * (‖x‖ : ℂ)) = ((k * ‖x‖ : ℝ) : ℂ) * I := by push_cast; ring
  have h2 : 2 * -(I * (k : ℂ)) * (‖x‖ : ℂ) = ((2 * k * ‖x‖ : ℝ) : ℂ) * -I := by push_cast; ring
  have h3 : I * -(I * (k : ℂ)) * (‖x‖ : ℂ) = ((k * ‖x‖ : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [h1, h2, h3, cpow_neg_half_mul_neg_I hc,
    show k * ‖x‖ = (2 * k * ‖x‖) / 2 by ring, sqrt_two_div_eq hc]
  set c := 2 * k * ‖x‖
  have hpi := Real.pi_pos
  have hsp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  rw [show (((c / 2 - Real.pi / 4 : ℝ)) : ℂ) * I =
      ((c / 2 : ℝ) : ℂ) * I - ((Real.pi / 4 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_sub]
  set E1 := Complex.exp (((c / 2 : ℝ) : ℂ) * I)
  set E2 := Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * I) with hE2def
  have hI : E2 ^ 2 = I := by
    rw [hE2def, ← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * (((Real.pi / 4 : ℝ) : ℂ) * I) = Real.pi / 2 * I by push_cast; ring]
    exact Complex.exp_pi_div_two_mul_I
  have hE2 : E2 ≠ 0 := Complex.exp_ne_zero _
  set H := hankelInt ((c / 2 : ℝ) : ℂ)
  have hspi : ((Real.sqrt Real.pi : ℝ) : ℂ) ^ 2 = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hpi.le]
  have hspne : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsp.ne'
  have hscne : ((Real.sqrt c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsc.ne'
  have hpine : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  rw [← hI, ← hspi]
  push_cast
  field_simp
  ring

/-- **Limiting absorption, pointwise.** `G_{γ - ik}(x) → Φ_k(x)` as `γ → 0⁺`, for `x ≠ 0`. -/
theorem tendsto_dampedGreen2D {k : ℝ} (hk : 0 < k) {x : R2} (hx : x ≠ 0) :
    Tendsto (fun γ : ℝ => dampedGreen2D ((γ : ℂ) - I * k) x) (𝓝[>] 0)
      (𝓝 (green2D k x)) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hα₀ : -(I * (k : ℂ)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero I_ne_zero (by exact_mod_cast hk.ne'))
  have hslit : 2 * -(I * (k : ℂ)) * (‖x‖ : ℂ) ∈ Complex.slitPlane := by
    have him : (2 * -(I * (k : ℂ)) * (‖x‖ : ℂ)).im = -(2 * k * ‖x‖) := by
      simp [Complex.mul_im]
    rw [Complex.mem_slitPlane_iff]; right
    rw [him]; exact neg_ne_zero.mpr (by positivity)
  have hc : Tendsto (fun α => dampedGreen2D α x) (𝓝[{α : ℂ | 0 ≤ α.re}] (-(I * k)))
      (𝓝 (dampedGreen2D (-(I * k)) x)) :=
    continuousWithinAt_dampedGreen2D hα₀ (by simp) hx hslit
  rw [dampedGreen2D_neg_I_mul hk hx] at hc
  have hmap : Tendsto (fun γ : ℝ => (γ : ℂ) - I * k) (𝓝[>] 0)
      (𝓝[{α : ℂ | 0 ≤ α.re}] (-(I * k))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun γ : ℝ => (γ : ℂ) - I * k) (𝓝 0) (𝓝 ((0 : ℝ) - I * k)) :=
        ((continuous_ofReal.sub continuous_const).tendsto 0)
      rw [ofReal_zero, zero_sub] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
      simpa using hγ.le
  exact hc.comp hmap

/-- Uniform bound away from the origin, for the limiting-absorption dominated convergence. -/
theorem norm_dampedGreen2D_le_of_le {α : ℂ} (hα : 0 ≤ α.re) {a : ℝ} (ha : 0 < a) (haα : a ≤ ‖α‖)
    {δ : ℝ} (hδ : 0 < δ) {x : R2} (hx : δ ≤ ‖x‖) :
    ‖dampedGreen2D α x‖ ≤ (2 * a * δ) ^ (-(1 / 2 : ℝ)) * Real.sqrt Real.pi / (2 * Real.pi) := by
  refine (norm_dampedGreen2D_le hα x).trans ?_
  have he : Real.exp (-(α.re * ‖x‖)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg x])
  have hr : (2 * ‖α‖ * ‖x‖) ^ (-(1 / 2 : ℝ)) ≤ (2 * a * δ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (mul_le_mul (by linarith) hx hδ.le (by positivity)) (by norm_num)
  have h0 : 0 ≤ (2 * ‖α‖ * ‖x‖) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
  gcongr
  calc Real.exp (-(α.re * ‖x‖)) * (2 * ‖α‖ * ‖x‖) ^ (-(1 / 2 : ℝ))
      ≤ 1 * (2 * ‖α‖ * ‖x‖) ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right he h0
    _ ≤ (2 * a * δ) ^ (-(1 / 2 : ℝ)) := by rw [one_mul]; exact hr

/-! ### Real `α`: Hankel's integral becomes `K₀` and then a heat-kernel integral -/

/-- On the positive imaginary axis Hankel's integral is real. -/
theorem hankelInt_I_mul_ofReal {w : ℝ} (hw : 0 < w) :
    hankelInt (I * w) =
      ((∫ u in Ioi 0, hankelWeight u * (1 + u / (2 * w)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  unfold hankelInt
  rw [← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu : 0 < u := hu
  rw [Complex.ofReal_mul]
  congr 1
  unfold hankelKernel
  have hb : (1 + I * (u : ℂ) / (2 * (I * w))) = ((1 + u / (2 * w) : ℝ) : ℂ) := by
    have : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
    push_cast; field_simp
  rw [hb, Complex.ofReal_cpow (by positivity)]
  push_cast; ring_nf

theorem abs_le_cosh (θ : ℝ) : |θ| ≤ Real.cosh θ := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have h1 := Real.quadratic_le_exp_of_nonneg (abs_nonneg θ)
  have h2 := Real.exp_pos (-|θ|)
  nlinarith [sq_nonneg (|θ| - 1)]

/-- The substitution `u = w (cosh θ - 1)` in Hankel's integral, pointwise. -/
theorem hankel_cosh_subst_pointwise {w : ℝ} (hw : 0 < w) {θ : ℝ} (hθ : 0 < θ) :
    hankelWeight (w * (Real.cosh θ - 1)) * (1 + w * (Real.cosh θ - 1) / (2 * w)) ^
        (-(1 / 2 : ℝ)) * (w * Real.sinh θ) =
      Real.sqrt (2 * w) * Real.exp (-(w * (Real.cosh θ - 1))) := by
  have hc : 1 < Real.cosh θ := Real.one_lt_cosh.mpr hθ.ne'
  have hs : 0 < Real.sinh θ := Real.sinh_pos_iff.mpr hθ
  have hcs := Real.cosh_sq θ
  set c := Real.cosh θ
  set sn := Real.sinh θ
  have hu : 0 < w * (c - 1) := mul_pos hw (by linarith)
  have h1 : 0 < 1 + w * (c - 1) / (2 * w) := by positivity
  unfold hankelWeight
  have hneg : ∀ X : ℝ, 0 < X → X ^ (-(1 / 2 : ℝ)) = (Real.sqrt X)⁻¹ := fun X hX => by
    rw [Real.rpow_neg hX.le, Real.sqrt_eq_rpow]
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, hneg _ hu, hneg _ h1]
  have hprod : Real.sqrt (w * (c - 1)) * Real.sqrt (1 + w * (c - 1) / (2 * w)) =
      Real.sqrt (w / 2) * sn := by
    rw [← Real.sqrt_mul hu.le]
    have : w * (c - 1) * (1 + w * (c - 1) / (2 * w)) = w / 2 * sn ^ 2 := by
      field_simp; nlinarith [hcs]
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
  have hw2 : Real.sqrt (2 * w) * Real.sqrt (w / 2) = w := by
    rw [← Real.sqrt_mul (by positivity), show 2 * w * (w / 2) = w ^ 2 by ring,
      Real.sqrt_sq hw.le]
  have hsw : 0 < Real.sqrt (w / 2) := Real.sqrt_pos.mpr (by positivity)
  have ha : 0 < Real.sqrt (w * (c - 1)) := Real.sqrt_pos.mpr hu
  have hb : 0 < Real.sqrt (1 + w * (c - 1) / (2 * w)) := Real.sqrt_pos.mpr h1
  calc Real.exp (-(w * (c - 1))) * (Real.sqrt (w * (c - 1)))⁻¹ *
        (Real.sqrt (1 + w * (c - 1) / (2 * w)))⁻¹ * (w * sn)
      = Real.exp (-(w * (c - 1))) * (w * sn) /
          (Real.sqrt (w * (c - 1)) * Real.sqrt (1 + w * (c - 1) / (2 * w))) := by
        field_simp
    _ = Real.exp (-(w * (c - 1))) * (w * sn) / (Real.sqrt (w / 2) * sn) := by rw [hprod]
    _ = Real.exp (-(w * (c - 1))) * (w / Real.sqrt (w / 2)) := by field_simp
    _ = Real.sqrt (2 * w) * Real.exp (-(w * (c - 1))) := by
        rw [show w / Real.sqrt (w / 2) = Real.sqrt (2 * w) by rw [div_eq_iff hsw.ne', hw2]]
        ring

theorem integrableOn_exp_neg_mul_cosh_sub {w : ℝ} (hw : 0 < w) :
    IntegrableOn (fun θ => Real.exp (-(w * (Real.cosh θ - 1)))) (Ioi 0) := by
  refine ((exp_neg_integrableOn_Ioi 0 hw).const_mul (Real.exp w)).mono' (by fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun θ hθ => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have := abs_le_cosh θ
  rw [abs_of_pos hθ] at this
  nlinarith

/-- Hankel's integral at `iw` in its `cosh` form: `∫ e^{-u} u^{-1/2} (1 + u/2w)^{-1/2} du =
√(2w) ∫₀^∞ e^{-w (cosh θ - 1)} dθ`. -/
theorem integral_hankel_real_eq {w : ℝ} (hw : 0 < w) :
    ∫ u in Ioi 0, hankelWeight u * (1 + u / (2 * w)) ^ (-(1 / 2 : ℝ)) =
      Real.sqrt (2 * w) * ∫ θ in Ioi 0, Real.exp (-(w * (Real.cosh θ - 1))) := by
  set g : ℝ → ℝ := fun u => hankelWeight u * (1 + u / (2 * w)) ^ (-(1 / 2 : ℝ)) with hg
  set f : ℝ → ℝ := fun θ => w * (Real.cosh θ - 1) with hf
  have hgm : Measurable g := by rw [hg]; unfold hankelWeight; fun_prop
  have hg_le : ∀ u, 0 ≤ u → ‖g u‖ ≤ hankelWeight u := fun u hu => by
    have hu2 : 0 ≤ u / (2 * w) := by positivity
    have h1 : (1 + u / (2 * w)) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have h0 : 0 ≤ (1 + u / (2 * w)) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
    rw [hg, Real.norm_of_nonneg (mul_nonneg (hankelWeight_nonneg hu) h0)]
    exact mul_le_of_le_one_right (hankelWeight_nonneg hu) h1
  have hgI : IntegrableOn g (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_hankelWeight.mono' hgm.aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => hg_le u
      (le_of_lt hu))
  have hfimg : f '' Ici 0 ⊆ Ici 0 := by
    rintro _ ⟨θ, -, rfl⟩
    exact mul_nonneg hw.le (by linarith [Real.one_le_cosh θ])
  have hfimg' : f '' Ioi 0 ⊆ Ioi 0 := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact mul_pos hw (by linarith [Real.one_lt_cosh.mpr (ne_of_gt hθ)])
  have hpt : ∀ θ ∈ Ioi (0 : ℝ), (g ∘ f) θ * (w * Real.sinh θ) =
      Real.sqrt (2 * w) * Real.exp (-(w * (Real.cosh θ - 1))) := fun θ hθ =>
    hankel_cosh_subst_pointwise hw hθ
  have key := integral_comp_mul_deriv_Ioi (f := f) (f' := fun θ => w * Real.sinh θ) (g := g)
    (a := 0) (by rw [hf]; fun_prop) ?_ ?_ ?_ (hgI.mono_set hfimg) ?_
  · rw [hf] at key
    simp only [Real.cosh_zero, sub_self, mul_zero] at key
    rw [← key, setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
  · have h1 : Tendsto (fun θ : ℝ => w * (θ + -1)) atTop atTop :=
      (tendsto_atTop_add_const_right _ (-1) tendsto_id).const_mul_atTop hw
    refine tendsto_atTop_mono (fun θ => ?_) h1
    have := abs_le_cosh θ
    rw [hf]; dsimp only
    nlinarith [le_abs_self θ]
  · intro θ _
    have := ((Real.hasDerivAt_cosh θ).sub_const 1).const_mul w
    exact this.hasDerivWithinAt
  · intro u hu
    have hu : 0 < u := hfimg' hu
    refine ContinuousAt.continuousWithinAt ?_
    rw [hg]; unfold hankelWeight
    refine ContinuousAt.mul (ContinuousAt.mul (by fun_prop) ?_) ?_
    · exact Real.continuousAt_rpow_const _ _ (Or.inl hu.ne')
    · exact ContinuousAt.rpow_const (by fun_prop) (Or.inl (by positivity))
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact IntegrableOn.congr_fun ((integrableOn_exp_neg_mul_cosh_sub hw).const_mul _)
      (fun θ hθ => (hpt θ hθ).symm) measurableSet_Ioi

/-- `∫₀^∞ e^{-w cosh θ} dθ = ½ ∫₀^∞ v⁻¹ e^{-(w/2)(v + v⁻¹)} dv` (`v = e^θ`). -/
theorem integral_exp_neg_cosh {w : ℝ} :
    ∫ θ in Ioi 0, Real.exp (-(w * Real.cosh θ)) =
      (1 / 2) * ∫ v in Ioi 0, v⁻¹ * Real.exp (-(w / 2 * (v + v⁻¹))) := by
  have h1 := integral_comp_abs (f := fun θ => Real.exp (-(w * Real.cosh θ)))
  simp only [Real.cosh_abs] at h1
  have h2 := integral_comp_exp (fun v => v⁻¹ * Real.exp (-(w / 2 * (v + v⁻¹))))
  have h3 : (fun x : ℝ => Real.exp x • (fun v => v⁻¹ * Real.exp (-(w / 2 * (v + v⁻¹))))
      (Real.exp x)) = fun θ => Real.exp (-(w * Real.cosh θ)) := by
    funext x
    simp only [smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ (Real.exp_pos x).ne', one_mul, Real.cosh_eq]
    congr 1; rw [Real.exp_neg]; ring
  rw [h3, h1] at h2
  rw [← h2]; ring

/-- The scaling `v = (2a/r) t`: `∫ v⁻¹ e^{-(ar/2)(v + v⁻¹)} dv = ∫ t⁻¹ e^{-(a² t + r²/(4t))} dt`. -/
theorem integral_inv_mul_exp_scale {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ v in Ioi 0, v⁻¹ * Real.exp (-(a * r / 2 * (v + v⁻¹))) =
      ∫ t in Ioi 0, t⁻¹ * Real.exp (-(a ^ 2 * t + r ^ 2 / (4 * t))) := by
  have hb : 0 < 2 * a / r := by positivity
  have h := integral_comp_mul_left_Ioi' (fun v => v⁻¹ * Real.exp (-(a * r / 2 * (v + v⁻¹))))
    0 hb
  rw [mul_zero] at h
  rw [← h, smul_eq_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht : 0 < t := ht
  rw [← mul_assoc, mul_inv, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
  congr 2
  field_simp
  ring

/-- **Heat-kernel (subordination) form of the damped Green's function for real `a > 0`**:
`G_a(x) = ∫₀^∞ (4πt)⁻¹ e^{-a² t - |x|²/(4t)} dt` for `x ≠ 0`. -/
theorem dampedGreen2D_ofReal_eq {a : ℝ} (ha : 0 < a) {x : R2} (hx : x ≠ 0) :
    dampedGreen2D a x =
      ((∫ t in Ioi 0, (4 * Real.pi * t)⁻¹ * Real.exp (-(a ^ 2 * t + ‖x‖ ^ 2 / (4 * t))) : ℝ) :
        ℂ) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set w := a * ‖x‖ with hwdef
  have hw : 0 < w := mul_pos ha hr
  unfold dampedGreen2D
  rw [show I * (a : ℂ) * (‖x‖ : ℂ) = I * ((w : ℝ) : ℂ) by rw [hwdef]; push_cast; ring,
    hankelInt_I_mul_ofReal hw, integral_hankel_real_eq hw,
    show -((a : ℂ) * (‖x‖ : ℂ)) = ((-w : ℝ) : ℂ) by rw [hwdef]; push_cast; ring,
    show 2 * (a : ℂ) * (‖x‖ : ℂ) = ((2 * w : ℝ) : ℂ) by rw [hwdef]; push_cast; ring,
    ← Complex.ofReal_exp]
  rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (by positivity)]
  have hpi : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [hpi, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  congr 1
  -- real computation
  have hsq : (2 * w) ^ (-(1 / 2) : ℝ) * Real.sqrt (2 * w) = 1 := by
    rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow, inv_mul_cancel₀]
    exact (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hcosh : Real.exp (-w) * ∫ θ in Ioi 0, Real.exp (-(w * (Real.cosh θ - 1))) =
      ∫ θ in Ioi 0, Real.exp (-(w * Real.cosh θ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun θ _ => ?_
    rw [← Real.exp_add]; congr 1; ring
  have hv := integral_exp_neg_cosh (w := w)
  have hs := integral_inv_mul_exp_scale ha hr
  rw [show a * ‖x‖ / 2 = w / 2 by rw [hwdef]] at hs
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  calc Real.exp (-w) * (2 * w) ^ (-(1 / 2) : ℝ) *
        (Real.sqrt (2 * w) * ∫ θ in Ioi 0, Real.exp (-(w * (Real.cosh θ - 1)))) /
        (2 * Real.pi)
      = ((2 * w) ^ (-(1 / 2) : ℝ) * Real.sqrt (2 * w)) *
          (Real.exp (-w) * ∫ θ in Ioi 0, Real.exp (-(w * (Real.cosh θ - 1)))) /
          (2 * Real.pi) := by ring
    _ = (∫ t in Ioi 0, t⁻¹ * Real.exp (-(a ^ 2 * t + ‖x‖ ^ 2 / (4 * t)))) / (4 * Real.pi) := by
        rw [hsq, hcosh, hv, hs]; ring
    _ = ∫ t in Ioi 0, (4 * Real.pi * t)⁻¹ *
          Real.exp (-(a ^ 2 * t + ‖x‖ ^ 2 / (4 * t))) := by
        rw [div_eq_inv_mul, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        rw [mul_inv]; ring

/-! ### The Fourier transform for real `α` -/

theorem finrank_R2 : Module.finrank ℝ R2 = 2 := finrank_euclideanSpace_fin

theorem integrable_rexp_neg_mul_sq_norm_R2 {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : R2 => Real.exp (-b * ‖v‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := R2) (b := (b : ℂ))
    (by simpa using hb) 0 0).norm
  refine h.congr (Eventually.of_forall fun v => ?_)
  simp only [zero_mul, add_zero]
  rw [Complex.norm_exp]
  congr 1
  simp [← Complex.ofReal_pow]

theorem integral_rexp_neg_mul_sq_norm_R2 {b : ℝ} (hb : 0 < b) :
    ∫ v : R2, Real.exp (-b * ‖v‖ ^ 2) = Real.pi / b := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb, finrank_R2]
  norm_num

theorem fourier_gaussian_R2 {b : ℝ} (hb : 0 < b) (ξ : R2) :
    𝓕 (fun v : R2 => Complex.exp (-(b : ℂ) * ‖v‖ ^ 2)) ξ =
      ((Real.pi / b : ℝ) : ℂ) * Complex.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2 / b : ℝ)) := by
  rw [fourier_gaussian_innerProductSpace (by simpa using hb), finrank_R2]
  push_cast
  have h22 : ((2 : ℂ) / 2) = 1 := by norm_num
  rw [h22, cpow_one]
  congr 2; ring

/-- The heat-kernel integrand of the Fourier transform. -/
noncomputable def heatIntegrand (a : ℝ) (ξ : R2) (x : R2) (t : ℝ) : ℂ :=
  Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫ : ℝ) : ℂ) * I) *
    (((4 * Real.pi * t)⁻¹ * Real.exp (-(a ^ 2 * t + ‖x‖ ^ 2 / (4 * t))) : ℝ) : ℂ)

theorem heatIntegrand_eq (a : ℝ) (ξ x : R2) (t : ℝ) :
    heatIntegrand a ξ x t =
      (((4 * Real.pi * t)⁻¹ * Real.exp (-(a ^ 2 * t)) : ℝ) : ℂ) *
        (Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫ : ℝ) : ℂ) * I) •
          Complex.exp (-((1 / (4 * t) : ℝ) : ℂ) * ‖x‖ ^ 2)) := by
  unfold heatIntegrand
  rw [smul_eq_mul, show -(a ^ 2 * t + ‖x‖ ^ 2 / (4 * t)) = -(a ^ 2 * t) + -(1 / (4 * t)) * ‖x‖ ^ 2
    by ring, Real.exp_add]
  push_cast
  ring

theorem norm_heatIntegrand (a : ℝ) (ξ x : R2) {t : ℝ} (ht : 0 < t) :
    ‖heatIntegrand a ξ x t‖ =
      (4 * Real.pi * t)⁻¹ * Real.exp (-(a ^ 2 * t)) * Real.exp (-(1 / (4 * t)) * ‖x‖ ^ 2) := by
  unfold heatIntegrand
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), show -(a ^ 2 * t + ‖x‖ ^ 2 / (4 * t)) =
      -(a ^ 2 * t) + -(1 / (4 * t)) * ‖x‖ ^ 2 by ring, Real.exp_add]
  ring

theorem measurable_heatIntegrand (a : ℝ) (ξ : R2) :
    Measurable (Function.uncurry (heatIntegrand a ξ)) := by
  unfold heatIntegrand Function.uncurry; fun_prop

theorem integral_norm_heatIntegrand (a : ℝ) (ξ : R2) {t : ℝ} (ht : 0 < t) :
    ∫ x, ‖heatIntegrand a ξ x t‖ = Real.exp (-(a ^ 2 * t)) := by
  simp_rw [norm_heatIntegrand a ξ _ ht]
  rw [integral_const_mul, integral_rexp_neg_mul_sq_norm_R2 (by positivity)]
  have hpi := Real.pi_pos
  field_simp

theorem integrable_heatIntegrand {a : ℝ} (ha : 0 < a) (ξ : R2) :
    Integrable (Function.uncurry (heatIntegrand a ξ)) (volume.prod (volume.restrict (Ioi 0))) := by
  rw [integrable_prod_iff' (measurable_heatIntegrand a ξ).aestronglyMeasurable]
  constructor
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht : 0 < t := ht
    refine ((integrable_rexp_neg_mul_sq_norm_R2 (b := 1 / (4 * t)) (by positivity)).const_mul
      ((4 * Real.pi * t)⁻¹ * Real.exp (-(a ^ 2 * t)))).mono'
      ((measurable_heatIntegrand a ξ).comp (measurable_id.prodMk measurable_const)
        ).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    simp only [Function.uncurry]
    rw [norm_heatIntegrand a ξ x ht]
  · refine IntegrableOn.congr_fun (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < a ^ 2))
      (fun t ht => ?_) measurableSet_Ioi
    simp only [Function.uncurry]
    rw [integral_norm_heatIntegrand a ξ ht, neg_mul]

theorem integral_heatIntegrand_x {a : ℝ} (ξ : R2) {t : ℝ} (ht : 0 < t) :
    ∫ x, heatIntegrand a ξ x t =
      Complex.exp (-(((a ^ 2 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * t)) := by
  simp_rw [heatIntegrand_eq a ξ _ t]
  rw [integral_const_mul, ← Real.fourier_eq', fourier_gaussian_R2 (by positivity)]
  have hpi := Real.pi_pos
  set P := (4 * Real.pi * t)⁻¹ * Real.exp (-(a ^ 2 * t))
  set Q := Real.pi / (1 / (4 * t))
  set R := Real.pi ^ 2 * ‖ξ‖ ^ 2 / (1 / (4 * t))
  have hc : ((P : ℝ) : ℂ) * (((Q : ℝ) : ℂ) * Complex.exp (-((R : ℝ) : ℂ))) =
      ((P * Q * Real.exp (-R) : ℝ) : ℂ) := by push_cast; ring
  rw [hc, show -((((a ^ 2 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) * (t : ℂ)) =
      (((-((a ^ 2 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * t)) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp]
  congr 1
  have hPQ : P * Q = Real.exp (-(a ^ 2 * t)) := by
    simp only [P, Q]; field_simp
  rw [hPQ, ← Real.exp_add]
  congr 1
  simp only [R]; field_simp; ring

/-- `∫₀^∞ e^{-c t} dt = 1/c` for `c > 0` (complex-valued). -/
theorem integral_cexp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-((c : ℂ) * t)) = ((c : ℂ))⁻¹ := by
  have h := integral_exp_mul_complex_Ioi (a := -(c : ℂ)) (by simpa using hc) 0
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, neg_mul] at h
  rw [h]; field_simp

/-- **Fourier transform of the damped Green's function, real `a > 0`.**
`𝓕 G_a (ξ) = 1 / (4π²|ξ|² + a²)` (Mathlib's normalisation `𝓕 f ξ = ∫ e^{-2πi⟪x, ξ⟫} f x dx`). -/
theorem fourier_dampedGreen2D_ofReal {a : ℝ} (ha : 0 < a) (ξ : R2) :
    𝓕 (dampedGreen2D a) ξ =
      ((((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) + (a : ℂ) ^ 2)⁻¹ := by
  have h1 : 𝓕 (dampedGreen2D a) ξ = ∫ x, ∫ t in Ioi 0, heatIntegrand a ξ x t := by
    rw [Real.fourier_eq']
    refine integral_congr_ae ?_
    have hne : ∀ᵐ x : R2, x ≠ 0 := by
      rw [ae_iff]; simp only [ne_eq, not_not, ofPred_eq_eq_singleton]; exact measure_singleton 0
    filter_upwards [hne] with x hx
    rw [smul_eq_mul, dampedGreen2D_ofReal_eq ha hx, ← integral_complex_ofReal,
      ← integral_const_mul]
    rfl
  rw [h1, integral_integral_swap (integrable_heatIntegrand ha ξ),
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => integral_heatIntegrand_x ξ ht),
    integral_cexp_neg_mul_Ioi (by positivity)]
  push_cast; ring

/-! ### Analytic continuation to `Re α > 0` -/

theorem re_pos_of_mem_ball {α₀ α : ℂ} {c : ℝ} (h : α ∈ ball α₀ (α₀.re - c)) : c < α.re := by
  rw [mem_ball, dist_eq_norm] at h
  have := Complex.abs_re_le_norm (α - α₀)
  rw [Complex.sub_re] at this
  linarith [neg_abs_le (α.re - α₀.re)]

theorem differentiableAt_hankelKernel_I_mul {α : ℂ} (hα : 0 < α.re) {r : ℝ} (hr : 0 < r) {u : ℝ}
    (hu : 0 ≤ u) : DifferentiableAt ℂ (fun β : ℂ => hankelKernel (I * β * r) u) α := by
  unfold hankelKernel
  have hα0 : α ≠ 0 := fun h => by rw [h, Complex.zero_re] at hα; exact lt_irrefl _ hα
  have hne : 2 * (I * α * r) ≠ 0 :=
    mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero I_ne_zero hα0) (by exact_mod_cast hr.ne'))
  have hz : 0 ≤ (I * α * r).im := by rw [im_I_mul_mul]; positivity
  refine DifferentiableAt.cpow ?_ (differentiableAt_const _)
    (one_add_mem_slitPlane (re_I_mul_div_nonneg hz hu))
  exact (differentiableAt_const _).add ((differentiableAt_const _).div (by fun_prop) hne)

theorem differentiableAt_hankelInt_I_mul {α₀ : ℂ} (hα₀ : 0 < α₀.re) {r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℂ (fun α : ℂ => hankelInt (I * α * r)) α₀ := by
  have hW : Measurable hankelWeight := by unfold hankelWeight; fun_prop
  have hmeas : ∀ z : ℂ, AEStronglyMeasurable (fun u : ℝ => (hankelWeight u : ℂ) *
      hankelKernel z u) (volume.restrict (Ioi 0)) := fun z =>
    ((Complex.measurable_ofReal.comp hW).mul (measurable_hankelKernel_uncurry.comp
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  have hball : ∀ α ∈ ball α₀ (α₀.re - 0), 0 < α.re := fun α h => re_pos_of_mem_ball h
  have h := hasDerivAt_integral_of_holo (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun α u => (hankelWeight u : ℂ) * hankelKernel (I * α * r) u) (z₀ := α₀)
    (R := α₀.re - 0) (by linarith) (fun z _ => hmeas _) ?_ (bound := hankelWeight) ?_
    integrableOn_hankelWeight
  · exact h.differentiableAt
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
    intro α hα
    exact ((differentiableAt_const _).mul (differentiableAt_hankelKernel_I_mul (hball α hα) hr
      (le_of_lt hu))).differentiableWithinAt
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
    intro α hα
    have hz : 0 ≤ (I * α * r).im := by rw [im_I_mul_mul]; exact mul_nonneg (hball α hα).le hr.le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hankelWeight_nonneg (le_of_lt hu))]
    exact mul_le_of_le_one_right (hankelWeight_nonneg (le_of_lt hu))
      (norm_hankelKernel_le_one hz (le_of_lt hu))

theorem differentiableAt_dampedGreen2D {α₀ : ℂ} (hα₀ : 0 < α₀.re) {x : R2} (hx : x ≠ 0) :
    DifferentiableAt ℂ (fun α => dampedGreen2D α x) α₀ := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  unfold dampedGreen2D
  have hslit : 2 * α₀ * (‖x‖ : ℂ) ∈ Complex.slitPlane := by
    have hre : (2 * α₀ * (‖x‖ : ℂ)).re = 2 * α₀.re * ‖x‖ := by simp [Complex.mul_re]
    left; rw [hre]; positivity
  refine DifferentiableAt.div_const (DifferentiableAt.mul (DifferentiableAt.mul (by fun_prop)
    ?_) (differentiableAt_hankelInt_I_mul hα₀ hr)) _
  exact DifferentiableAt.cpow (by fun_prop) (differentiableAt_const _) hslit

theorem measurable_dampedGreen2D (α : ℂ) : Measurable (dampedGreen2D α) := by
  unfold dampedGreen2D
  have h := measurable_hankelInt
  fun_prop

/-- The radial majorant `e^{-c|x|} (2c|x|)^{-1/2} √π / (2π)`. -/
noncomputable def dampedBound (c : ℝ) (x : R2) : ℝ :=
  Real.exp (-(c * ‖x‖)) * (2 * c * ‖x‖) ^ (-(1 / 2 : ℝ)) * Real.sqrt Real.pi / (2 * Real.pi)

theorem integrable_dampedBound {c : ℝ} (hc : 0 < c) : Integrable (dampedBound c) := by
  have h := (integrable_fun_norm_addHaar (volume : Measure R2)
    (f := fun y : ℝ => Real.exp (-(c * y)) * (2 * c * y) ^ (-(1 / 2 : ℝ)) *
      Real.sqrt Real.pi / (2 * Real.pi))).2
  refine h ?_
  have hI := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1 / 2) (p := 1) (b := c)
    (by norm_num) one_pos hc).const_mul ((2 * c) ^ (-(1 / 2 : ℝ)) * Real.sqrt Real.pi /
      (2 * Real.pi))
  refine IntegrableOn.congr_fun hI (fun y hy => ?_) measurableSet_Ioi
  have hy : 0 < y := hy
  have h12 : y ^ (1 / 2 : ℝ) = y * y ^ (-(1 / 2) : ℝ) := by
    have := Real.rpow_add hy 1 (-(1 / 2))
    rw [Real.rpow_one] at this
    rw [← this]; norm_num
  simp only [finrank_R2, smul_eq_mul, Real.rpow_one, Nat.add_one_sub_one, pow_one, neg_mul]
  rw [Real.mul_rpow (by positivity) hy.le, h12]
  ring

theorem norm_dampedGreen2D_le_dampedBound {α : ℂ} {c : ℝ} (hc : 0 < c) (hα : c ≤ α.re)
    (x : R2) : ‖dampedGreen2D α x‖ ≤ dampedBound c x := by
  refine (norm_dampedGreen2D_le (hc.le.trans hα) x).trans ?_
  unfold dampedBound
  have he : Real.exp (-(α.re * ‖x‖)) ≤ Real.exp (-(c * ‖x‖)) :=
    Real.exp_le_exp.mpr (by nlinarith [norm_nonneg x])
  have hr : (2 * ‖α‖ * ‖x‖) ^ (-(1 / 2 : ℝ)) ≤ (2 * c * ‖x‖) ^ (-(1 / 2 : ℝ)) := by
    rcases eq_or_lt_of_le (norm_nonneg x) with h0 | hpos
    · rw [← h0]; simp
    · exact Real.rpow_le_rpow_of_nonpos (by positivity)
        (by have := (hα.trans (Complex.re_le_norm α)); nlinarith) (by norm_num)
  gcongr

/-- The damped Green's function is integrable for `Re α > 0`. -/
theorem integrable_dampedGreen2D {α : ℂ} (hα : 0 < α.re) : Integrable (dampedGreen2D α) :=
  (integrable_dampedBound hα).mono' (measurable_dampedGreen2D α).aestronglyMeasurable
    (Eventually.of_forall fun x => norm_dampedGreen2D_le_dampedBound hα le_rfl x)

theorem differentiableAt_fourier_dampedGreen2D {α₀ : ℂ} (hα₀ : 0 < α₀.re) (ξ : R2) :
    DifferentiableAt ℂ (fun α => 𝓕 (dampedGreen2D α) ξ) α₀ := by
  have hc : 0 < α₀.re / 2 := by positivity
  have hball : ∀ α ∈ ball α₀ (α₀.re - α₀.re / 2), α₀.re / 2 < α.re := fun α h =>
    re_pos_of_mem_ball h
  simp_rw [Real.fourier_eq']
  have hne : ∀ᵐ x : R2, x ≠ 0 := by
    rw [ae_iff]; simp only [ne_eq, not_not, ofPred_eq_eq_singleton]; exact measure_singleton 0
  refine (hasDerivAt_integral_of_holo (μ := volume)
    (F := fun α x => Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫ : ℝ) : ℂ) * I) • dampedGreen2D α x)
    (z₀ := α₀) (R := α₀.re - α₀.re / 2) (by linarith)
    (fun z _ => ?_) ?_ (bound := dampedBound (α₀.re / 2)) ?_ (integrable_dampedBound hc)
    ).differentiableAt
  · exact ((by fun_prop : Measurable fun x : R2 =>
      Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫ : ℝ) : ℂ) * I)).smul
      (measurable_dampedGreen2D z)).aestronglyMeasurable
  · filter_upwards [hne] with x hx
    intro α hα
    have hd := differentiableAt_dampedGreen2D (hc.trans (hball α hα)) hx
    exact (hd.const_mul (Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫ : ℝ) : ℂ) * I))
      ).differentiableWithinAt
  · refine Eventually.of_forall fun x α hα => ?_
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact norm_dampedGreen2D_le_dampedBound hc (hball α hα).le x

theorem quadric_ne_zero {α : ℂ} (hα : 0 < α.re) (ξ : R2) :
    (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) + α ^ 2 ≠ 0 := by
  intro h
  have hre : 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + (α.re * α.re - α.im * α.im) = 0 := by
    have := congrArg Complex.re h; simpa [pow_two, Complex.mul_re] using this
  have him : α.re * α.im + α.im * α.re = 0 := by
    have := congrArg Complex.im h; simpa [pow_two, Complex.mul_im] using this
  have hb : α.im = 0 := by
    have h2 : α.re * α.im = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hα.ne'
    · exact h3
  rw [hb] at hre
  nlinarith [sq_nonneg ‖ξ‖, Real.pi_pos, sq_nonneg α.re]

/-- **Fourier transform of the damped 2D Green's function**, for every `Re α > 0`:
`𝓕 G_α (ξ) = 1 / (4π²|ξ|² + α²)`. Real `α` by the heat kernel, then analytic continuation. -/
theorem fourier_dampedGreen2D {α : ℂ} (hα : 0 < α.re) (ξ : R2) :
    𝓕 (dampedGreen2D α) ξ = ((((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) + α ^ 2)⁻¹ := by
  set U : Set ℂ := {α | 0 < α.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_gt (f := fun w : ℂ => w.re)
    Complex.reLm.isLinear 0).isPreconnected
  have hf : AnalyticOnNhd ℂ (fun α => 𝓕 (dampedGreen2D α) ξ) U :=
    DifferentiableOn.analyticOnNhd (fun α hα =>
      (differentiableAt_fourier_dampedGreen2D hα ξ).differentiableWithinAt) hUo
  have hg : AnalyticOnNhd ℂ (fun α : ℂ => ((((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) + α ^ 2)⁻¹)
      U :=
    DifferentiableOn.analyticOnNhd (fun α hα =>
      ((by fun_prop : DifferentiableAt ℂ (fun β : ℂ =>
        (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) + β ^ 2) α).inv
        (quadric_ne_zero hα ξ)).differentiableWithinAt) hUo
  have h1 : (1 : ℂ) ∈ U := by simp [hU]
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), 𝓕 (dampedGreen2D z) ξ =
      ((((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) + z ^ 2)⁻¹ := by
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
    exact fourier_dampedGreen2D_ofReal hpos ξ
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hUc h1 hfreq hα

/-! ### Limiting absorption for the volume potential -/

theorem norm_sub_I_mul_ge {k : ℝ} (hk : 0 < k) (γ : ℝ) : k ≤ ‖(γ : ℂ) - I * k‖ := by
  have := Complex.abs_im_le_norm ((γ : ℂ) - I * k)
  have h2 : ((γ : ℂ) - I * k).im = -k := by simp
  rwa [h2, abs_neg, abs_of_pos hk] at this

/-- **Limiting absorption for 2D volume potentials** (physical side): for `s ∈ L¹` vanishing
outside `closedBall 0 R` and `|x| > R`, `∫ G_{γ - ik}(x - y) s(y) dy → u(x)` as `γ → 0⁺`, where
`u = volumePotential2D k s` is the outgoing potential. -/
theorem tendsto_damped_volumePotential2D {k : ℝ} (hk : 0 < k) {s : R2 → ℂ} (hs : Integrable s)
    {R : ℝ} (hsupp : ∀ y : R2, R < ‖y‖ → s y = 0) {x : R2} (hx : R < ‖x‖) :
    Tendsto (fun γ : ℝ => ∫ y, dampedGreen2D ((γ : ℂ) - I * k) (x - y) * s y) (𝓝[>] 0)
      (𝓝 (volumePotential2D k s x)) := by
  set δ : ℝ := ‖x‖ - R with hδ_def
  have hδ : 0 < δ := by rw [hδ_def]; linarith
  set C : ℝ := (2 * k * δ) ^ (-(1 / 2 : ℝ)) * Real.sqrt Real.pi / (2 * Real.pi)
  unfold volumePotential2D
  refine tendsto_integral_filter_of_dominated_convergence (fun y => C * ‖s y‖) ?_ ?_
    (hs.norm.const_mul _) ?_
  · exact Eventually.of_forall fun γ => (((measurable_dampedGreen2D _).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable).mul hs.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    refine Eventually.of_forall fun y => ?_
    rw [norm_mul]
    by_cases hy : ‖y‖ ≤ R
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine norm_dampedGreen2D_le_of_le (by simpa using hγ.le) hk (norm_sub_I_mul_ge hk γ) hδ ?_
      have := norm_sub_norm_le x y
      linarith
    · simp [hsupp y (not_le.mp hy)]
  · refine Eventually.of_forall fun y => ?_
    by_cases hsy : s y = 0
    · simp only [hsy, mul_zero]; exact tendsto_const_nhds
    · have hy : ‖y‖ ≤ R := by
        by_contra h; exact hsy (hsupp y (not_le.mp h))
      have hxy : x - y ≠ 0 := by
        intro h0
        have : ‖x‖ = ‖y‖ := by rw [sub_eq_zero.mp h0]
        linarith
      exact (tendsto_dampedGreen2D hk hxy).mul tendsto_const_nhds

end MathlibExt.Analysis.Scattering.DampedGreen2D
