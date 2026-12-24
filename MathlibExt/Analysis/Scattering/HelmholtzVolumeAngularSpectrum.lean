/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum
public import MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering

/-!
# Angular-spectrum representation of a Helmholtz volume potential above its support

Rung R2c-1 of the far-to-near-field estimate in the noisy diffraction tomography line. Rung R2b-4
(`HelmholtzAngularSpectrum`) proved the Weyl formula for the outgoing kernel in coordinates
`(x', x₃) ∈ ℝ² × ℝ`. Here it is transported to `helmholtzGreen3D` on `ℝ³` and integrated against a
source `f ∈ L¹(ℝ³)` supported in the half-space `{y₃ ≤ a}`. For `x₃ ≥ a + d`, `d > 0`,

  `∫_{ℝ³} G_k(x - y) f(y) dy = ∫_{ℝ²} e^{2πi⟨ξ, x'⟩} e^{-x₃ t(ξ)} / (2 t(ξ)) · f̂(ξ) dξ`,

with `t(ξ) = √((4π²|ξ|² - k²)₊) - i √((k² - 4π²|ξ|²)₊)` and the **spectral factor**
`f̂(ξ) = ∫ f(y) e^{-2πi⟨ξ, y'⟩} e^{y₃ t(ξ)} dy`, the Fourier transform of `f` at the complex
frequency `(ξ, -i t(ξ)/(2π))`, a point of the Helmholtz quadric. Fubini is justified by the
dominating function of R2b-4, uniform for `x₃ - y₃ ≥ d`.

## Main results

* `norm_eq_dist3`, `helmholtzGreen3D_eq_helmholtzKernel`: `G_k(z) = e^{ik|z|}/(4π|z|)` in the
  coordinates `z = (z', z₃)`.
* `helmholtzGreen3D_eq_integral_angularSpectrum0`: the Weyl formula for `helmholtzGreen3D`,
  `z₃ ≠ 0`.
* `integral_helmholtzGreen3D_mul_eq`: the angular-spectrum representation of the volume potential.
* `norm_spectralFactor_le`: `|f̂(ξ)| ≤ e^{a √((4π²|ξ|²-k²)₊)} ‖f‖₁` (the Paley–Wiener side of the
  shell estimate; the evanescent factor `e^{-x₃ √(...)}` beats it for `x₃ > a`).

## Not in this file (rung R2c-2)

The shell estimate: `f̂` on the propagating disc `2π|ξ| ≤ k` and on a band beyond it is a far field
at complex directions, bounded by the noisy data through `QuantitativeFarFieldContinuation3D`; the
tail is bounded by `norm_spectralFactor_le`. Gradients of the potential.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum

open MeasureTheory Set _root_.Complex Filter Topology Metric
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.YukawaAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering

/-- The horizontal part `z' = (z₀, z₁)` of a point of `ℝ³`. -/
def horiz (z : R3) : R2 := !₂[z 0, z 1]

/-- The spectral factor `f̂(ξ) = ∫ f(y) e^{-2πi⟨ξ, y'⟩} e^{y₃ t(ξ)} dy`. -/
def spectralFactor (k : ℝ) (f : R3 → ℂ) (ξ : R2) : ℂ :=
  ∫ y : R3, f y * Complex.exp (-(((2 * Real.pi * ⟪ξ, horiz y⟫ : ℝ) : ℂ) * I)) *
    Complex.exp (((y 2 : ℝ) : ℂ) * rate0 k ξ)

/-! ### Coordinates -/

theorem horiz_sub (x y : R3) : horiz (x - y) = horiz x - horiz y := by
  ext i; fin_cases i <;> simp [horiz]

theorem norm_eq_dist3 (z : R3) : ‖z‖ = dist3 (horiz z) (z 2) := by
  rw [dist3, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  congr 1
  simp [horiz, Fin.sum_univ_three, Fin.sum_univ_two]

theorem helmholtzGreen3D_eq_helmholtzKernel (k : ℝ) (z : R3) :
    helmholtzGreen3D k z = helmholtzKernel k (horiz z) (z 2) := by
  rw [helmholtzGreen3D, helmholtzKernel, norm_eq_dist3]

/-- **Weyl formula for `helmholtzGreen3D`:** for `k > 0` and `z₃ ≠ 0`,
`G_k(z) = ∫_{ℝ²} e^{2πi⟨ξ, z'⟩} e^{-|z₃| t(ξ)}/(2 t(ξ)) dξ`. -/
theorem helmholtzGreen3D_eq_integral_angularSpectrum0 {k : ℝ} (hk : 0 < k) {z : R3}
    (hz : z 2 ≠ 0) :
    helmholtzGreen3D k z = ∫ ξ : R2, Complex.exp (((2 * Real.pi * ⟪ξ, horiz z⟫ : ℝ) : ℂ) * I) *
      angularSpectrum0 k (z 2) ξ := by
  rw [helmholtzGreen3D_eq_helmholtzKernel]
  exact helmholtzKernel_eq_integral_angularSpectrum0 hk hz _

/-! ### The volume potential above its support -/

/-- The dominating function decreases in `|x₃|`. -/
theorem helmholtzBoundRadial_le_of_le {k d x₃ : ℝ} (hd : 0 ≤ d) (h : d ≤ |x₃|) (r : ℝ) :
    helmholtzBoundRadial k x₃ r ≤ helmholtzBoundRadial k d r := by
  unfold helmholtzBoundRadial
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [abs_of_nonneg hd]
  have := Real.sqrt_nonneg (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)
  nlinarith

/-- Exponential bookkeeping for the factorisation of the `y` integral. -/
theorem exp_factor (A B t : ℂ) (u v : ℝ) (c : ℂ) :
    c * (Complex.exp (A - B) * (Complex.exp (-((u - v : ℝ) : ℂ) * t) / (2 * t))) =
      Complex.exp A * (Complex.exp (-(u : ℂ) * t) / (2 * t)) *
        (c * Complex.exp (-B) * Complex.exp ((v : ℂ) * t)) := by
  rw [show -((u - v : ℝ) : ℂ) * t = -(u : ℂ) * t + (v : ℂ) * t by push_cast; ring,
    Complex.exp_add, show A - B = A + -B by ring, Complex.exp_add]
  ring

/-- **Angular-spectrum representation of a volume potential:** for `k > 0`, `f ∈ L¹(ℝ³)` vanishing
on `{y₃ > a}`, and `x₃ ≥ a + d` with `d > 0`,
`∫ G_k(x - y) f(y) dy = ∫_{ℝ²} e^{2πi⟨ξ, x'⟩} e^{-x₃ t(ξ)}/(2 t(ξ)) f̂(ξ) dξ`. -/
theorem integral_helmholtzGreen3D_mul_eq {k : ℝ} (hk : 0 < k) {f : R3 → ℂ} (hf : Integrable f)
    {a d : ℝ} (hd : 0 < d) (hsupp : ∀ y : R3, a < y 2 → f y = 0) {x : R3} (hx : a + d ≤ x 2) :
    ∫ y : R3, helmholtzGreen3D k (x - y) * f y =
      ∫ ξ : R2, Complex.exp (((2 * Real.pi * ⟪ξ, horiz x⟫ : ℝ) : ℂ) * I) *
        (Complex.exp (-((x 2 : ℝ) : ℂ) * rate0 k ξ) / (2 * rate0 k ξ)) * spectralFactor k f ξ := by
  set F : R3 → R2 → ℂ := fun y ξ => f y *
    (Complex.exp (((2 * Real.pi * ⟪ξ, horiz x - horiz y⟫ : ℝ) : ℂ) * I) *
      angularSpectrum0 k (x 2 - y 2) ξ) with hFdef
  have hsep : ∀ y : R3, f y ≠ 0 → d ≤ x 2 - y 2 := fun y hy => by
    by_contra h; exact hy (hsupp y (by linarith))
  -- step 1: insert the Weyl formula under the `y` integral
  have h1 : ∫ y : R3, helmholtzGreen3D k (x - y) * f y = ∫ y : R3, ∫ ξ : R2, F y ξ := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : f y = 0
    · simp [hFdef, hy]
    have hz : (x - y) 2 ≠ 0 := by
      have := hsep y hy; simp only [PiLp.sub_apply]; linarith
    simp only [hFdef]
    rw [integral_const_mul, mul_comm, helmholtzGreen3D_eq_integral_angularSpectrum0 hk hz,
      horiz_sub]
    simp only [PiLp.sub_apply]
  -- step 2: Fubini
  have hbound : ∀ y ξ, ‖F y ξ‖ ≤ ‖f y‖ * helmholtzBoundRadial k d ‖ξ‖ := by
    intro y ξ
    by_cases hy : f y = 0
    · simp [hFdef, hy]
    simp only [hFdef]
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_angularSpectrum0]
    have := hsep y hy
    exact mul_le_mul_of_nonneg_left
      (helmholtzBoundRadial_le_of_le hd.le (by rw [abs_of_pos (by linarith)]; exact this) _)
      (norm_nonneg _)
  have hmeas : AEStronglyMeasurable (Function.uncurry F)
      ((volume : Measure R3).prod (volume : Measure R2)) := by
    have hm : Measurable (fun p : R3 × R2 =>
        Complex.exp (((2 * Real.pi * ⟪p.2, horiz x - horiz p.1⟫ : ℝ) : ℂ) * I) *
          angularSpectrum0 k (x 2 - p.1 2) p.2) := by
      unfold angularSpectrum0 rate0 horiz; fun_prop
    exact hf.aestronglyMeasurable.comp_fst.mul hm.aestronglyMeasurable
  have hint : Integrable (Function.uncurry F) ((volume : Measure R3).prod (volume : Measure R2)) :=
    (hf.norm.mul_prod (integrable_helmholtzBound hk hd.ne')).mono' hmeas
      (Eventually.of_forall fun p => hbound p.1 p.2)
  rw [h1, integral_integral_swap hint]
  -- step 3: factor the `y` integral
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [spectralFactor, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : f y = 0
  · simp [hFdef, hy]
  have hpos : 0 < x 2 - y 2 := by linarith [hsep y hy]
  simp only [hFdef, angularSpectrum0, abs_of_pos hpos]
  rw [show (((2 * Real.pi * ⟪ξ, horiz x - horiz y⟫ : ℝ) : ℂ) * I) =
      ((2 * Real.pi * ⟪ξ, horiz x⟫ : ℝ) : ℂ) * I - ((2 * Real.pi * ⟪ξ, horiz y⟫ : ℝ) : ℂ) * I by
    rw [inner_sub_right]; push_cast; ring]
  exact exp_factor _ _ _ _ _ _

/-- **Paley–Wiener side of the shell estimate:** for `f ∈ L¹` vanishing on `{y₃ > a}`,
`|f̂(ξ)| ≤ e^{a √((4π²|ξ|²-k²)₊)} ‖f‖₁`. -/
theorem norm_spectralFactor_le (k : ℝ) {f : R3 → ℂ} (hf : Integrable f) {a : ℝ}
    (hsupp : ∀ y : R3, a < y 2 → f y = 0) (ξ : R2) :
    ‖spectralFactor k f ξ‖ ≤
      Real.exp (a * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) * ∫ y : R3, ‖f y‖ := by
  rw [spectralFactor, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hf.norm.const_mul _) (Eventually.of_forall fun y => ?_)
  by_cases hy : f y = 0
  · simp [hy]
  have hya : y 2 ≤ a := by by_contra h; exact hy (hsupp y (by linarith))
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
  have h0 : (-(((2 * Real.pi * ⟪ξ, horiz y⟫ : ℝ) : ℂ) * I)).re = 0 := by simp
  have h1 : (((y 2 : ℝ) : ℂ) * rate0 k ξ).re =
      y 2 * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2) := by
    rw [re_ofReal_mul, rate0_re]
  rw [h0, h1, Real.exp_zero, mul_one, mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right hya (Real.sqrt_nonneg _)

end MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum
