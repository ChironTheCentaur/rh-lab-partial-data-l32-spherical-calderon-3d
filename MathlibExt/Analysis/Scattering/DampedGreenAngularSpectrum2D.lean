/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RellichVolumePotential2D
public import MathlibExt.Analysis.Scattering.YukawaAngularSpectrum

/-!
# Angular-spectrum (Weyl) representation of the damped 2D Green function

Write a point of `ℝ²` as `(x₀, x₁)`. For real `a > 0` the damped Green function
`G_a = K₀(a|x|)/(2π)` of `-Δ + a²` on `ℝ²` (`DampedGreen2D.dampedGreen2D`) has the partial
Fourier transform in the transverse variable `x₀`

  `∫_ℝ e^{-2πi x₀ ξ} G_a(x₀, x₁) dx₀ = e^{-|x₁| s(ξ)} / (2 s(ξ))`,   `s(ξ) = √(a² + 4π²ξ²)`,

for every `x₁ ≠ 0`, and Fourier inversion in `x₀` gives the Weyl (angular-spectrum)
representation

  `G_a(x₀, x₁) = ∫_ℝ e^{2πi ξ x₀} e^{-|x₁| s(ξ)} / (2 s(ξ)) dξ`.

This is the first step (AB4-R2a) of the 2D far-to-near-field estimate in the noisy plane-wave
stability line (board packet AB4), the 2D counterpart of `YukawaAngularSpectrum` (3D rung R2b-2):
the transverse space is `ℝ` instead of `ℝ²`, and the kernel is the 2D damped Green function of
`DampedGreen2D` instead of the Yukawa kernel. The later steps continue `a` to `Re a > 0`, take
`a = γ - ik`, `γ → 0⁺` (which turns `s(ξ)` into `-i√(k² - 4π²ξ²)` and gives the
plane-wave/evanescent expansion of the outgoing Green function `green2D k`), and bound a volume
potential above its source from far-field data on `S¹` by three lines in one complex angle.

The route uses no Bessel functions and no residues:

1. **Subordination** (`dampedGreen2D_pt_eq_integral_heat`, from
   `DampedGreen2D.dampedGreen2D_ofReal_eq`):
   `G_a(x) = ∫₀^∞ (4πt)^{-1} e^{-a²t - |x|²/(4t)} dt`.
2. **Gaussian Fourier transform in `ℝ`** under the `t`-integral (Fubini; absolute integrability
   from `∫ t^{-1/2} e^{-a²t} < ∞`) leaves `∫₀^∞ (4πt)^{-1/2} e^{-x₁²/(4t) - s²t} dt`, which is
   `YukawaAngularSpectrum.integral_heat1D` (`fourier_dampedGreen2D_pt`).
3. **Fourier inversion** (`dampedGreen2D_pt_eq_integral_angularSpectrum2D`): `G_a(·, x₁)` is
   continuous and integrable on `ℝ` (`integrable_dampedGreen2D_pt`), and so is its transform
   (`integrable_angularSpectrum2D`), so Mathlib's `Integrable.fourierInv_fourier_eq` applies at
   every point.

## Main definitions

* `pt x₀ x₁ = (x₀, x₁) ∈ ℝ²`.
* `transverseRate2D a ξ = √(a² + 4π²ξ²)`, `angularSpectrum2D a x₁ ξ = e^{-|x₁| s}/(2s)`.
* `heatKernel2 a x₀ x₁ t = (4πt)^{-1} e^{-(a²t + (x₀² + x₁²)/(4t))}`.

## Main results

* `dampedGreen2D_pt_eq_integral_heat`: `G_a(x₀, x₁) = ∫₀^∞ heatKernel2 a x₀ x₁ t dt`, `x₁ ≠ 0`.
* `fourier_dampedGreen2D_pt`: `𝓕 (G_a(·, x₁)) ξ = angularSpectrum2D a x₁ ξ`.
* `integrable_dampedGreen2D_pt`, `continuous_dampedGreen2D_pt`, `integrable_angularSpectrum2D`.
* `dampedGreen2D_pt_eq_integral_angularSpectrum2D`: the Weyl representation, every `x₀`, every
  `x₁ ≠ 0`.
* `norm_angularSpectrum2D_le`: `|e^{-|x₁|s}/(2s)| ≤ e^{-2π|x₁||ξ|}/(2a)`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D

open MeasureTheory Set Complex Filter FourierTransform
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.HankelGreen2D
open MathlibExt.Analysis.Scattering.DampedGreen2D
open MathlibExt.Analysis.Scattering.RellichVolumePotential2D

/-! ### Definitions -/

/-- The point `(x₀, x₁) ∈ ℝ²`. -/
def pt (x₀ x₁ : ℝ) : R2 := !₂[x₀, x₁]

/-- The transverse decay rate `s(ξ) = √(a² + 4π²ξ²)`. -/
def transverseRate2D (a ξ : ℝ) : ℝ := Real.sqrt (a ^ 2 + 4 * Real.pi ^ 2 * ξ ^ 2)

/-- The angular spectrum `e^{-|x₁| s(ξ)} / (2 s(ξ))` of the damped 2D Green function at height
`x₁`. -/
def angularSpectrum2D (a x₁ ξ : ℝ) : ℂ :=
  ((Real.exp (-|x₁| * transverseRate2D a ξ) / (2 * transverseRate2D a ξ) : ℝ) : ℂ)

/-- The damped 2D heat kernel `(4πt)^{-1} e^{-(a²t + (x₀² + x₁²)/(4t))}`. -/
def heatKernel2 (a x₀ x₁ t : ℝ) : ℝ :=
  (4 * Real.pi * t)⁻¹ * Real.exp (-(a ^ 2 * t + (x₀ ^ 2 + x₁ ^ 2) / (4 * t)))

theorem pt_apply_zero (x₀ x₁ : ℝ) : pt x₀ x₁ 0 = x₀ := by simp [pt]

theorem pt_apply_one (x₀ x₁ : ℝ) : pt x₀ x₁ 1 = x₁ := by simp [pt]

theorem norm_pt_sq (x₀ x₁ : ℝ) : ‖pt x₀ x₁‖ ^ 2 = x₀ ^ 2 + x₁ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [pt, Fin.sum_univ_two]

theorem pt_ne_zero (x₀ : ℝ) {x₁ : ℝ} (hx₁ : x₁ ≠ 0) : pt x₀ x₁ ≠ 0 := by
  intro h
  apply hx₁
  have h1 := congrArg (fun v : R2 => v 1) h
  simpa [pt_apply_one] using h1

theorem continuous_pt (x₁ : ℝ) : Continuous (fun x₀ : ℝ => pt x₀ x₁) := by
  unfold pt
  fun_prop

theorem transverseRate2D_pos {a : ℝ} (ha : 0 < a) (ξ : ℝ) : 0 < transverseRate2D a ξ :=
  Real.sqrt_pos.mpr (by positivity)

theorem transverseRate2D_sq (a ξ : ℝ) :
    transverseRate2D a ξ ^ 2 = a ^ 2 + 4 * Real.pi ^ 2 * ξ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- `s(ξ) ≥ a`. -/
theorem le_transverseRate2D (a ξ : ℝ) : a ≤ transverseRate2D a ξ :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ξ, Real.pi_pos])

/-- `s(ξ) ≥ 2π|ξ|`. -/
theorem two_pi_mul_abs_le_transverseRate2D (a ξ : ℝ) :
    2 * Real.pi * |ξ| ≤ transverseRate2D a ξ := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, sq_abs]
  nlinarith [sq_nonneg a]

/-! ### Subordination -/

/-- **Subordination:** `G_a(x₀, x₁) = ∫₀^∞ heatKernel2 a x₀ x₁ t dt` for `a > 0`, `x₁ ≠ 0`. -/
theorem dampedGreen2D_pt_eq_integral_heat {a : ℝ} (ha : 0 < a) (x₀ : ℝ) {x₁ : ℝ}
    (hx₁ : x₁ ≠ 0) :
    dampedGreen2D a (pt x₀ x₁) = ∫ t in Ioi 0, (heatKernel2 a x₀ x₁ t : ℂ) := by
  rw [integral_complex_ofReal, dampedGreen2D_ofReal_eq ha (pt_ne_zero x₀ hx₁), norm_pt_sq]
  rfl

/-! ### Gaussians on `ℝ` -/

section Gaussian

theorem integrable_rexp_neg_mul_sq_norm_R1 {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : ℝ => Real.exp (-b * ‖v‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℝ) (b := (b : ℂ))
    (by simpa using hb) 0 0).norm
  refine h.congr (Eventually.of_forall fun v => ?_)
  simp only [zero_mul, add_zero]
  rw [Complex.norm_exp]
  congr 1
  simp [← Complex.ofReal_pow]

theorem integral_rexp_neg_mul_sq_norm_R1 {b : ℝ} (hb : 0 < b) :
    ∫ v : ℝ, Real.exp (-b * ‖v‖ ^ 2) = Real.sqrt (Real.pi / b) := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb, Module.finrank_self,
    Real.sqrt_eq_rpow]
  norm_num

theorem fourier_gaussian_R1 {b : ℝ} (hb : 0 < b) (ξ : ℝ) :
    𝓕 (fun v : ℝ => Complex.exp (-(b : ℂ) * ‖v‖ ^ 2)) ξ =
      ((Real.sqrt (Real.pi / b) : ℝ) : ℂ) * Complex.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2 / b : ℝ)) := by
  rw [fourier_gaussian_innerProductSpace (by simpa using hb), Module.finrank_self]
  have hpb : (0 : ℝ) ≤ Real.pi / b := by positivity
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hpb]
  push_cast
  congr 2
  ring

end Gaussian

/-! ### The partial Fourier transform -/

section Fourier

/-- The transverse prefactor `(4πt)^{-1} e^{-a²t - x₁²/(4t)}` of the heat kernel. -/
def heatPrefactor2 (a x₁ t : ℝ) : ℝ :=
  (4 * Real.pi * t)⁻¹ * Real.exp (-(a ^ 2 * t + x₁ ^ 2 / (4 * t)))

theorem heatKernel2_eq (a x₀ x₁ t : ℝ) :
    heatKernel2 a x₀ x₁ t = heatPrefactor2 a x₁ t * Real.exp (-(1 / (4 * t)) * ‖x₀‖ ^ 2) := by
  rw [heatKernel2, heatPrefactor2, mul_assoc _ (Real.exp _), ← Real.exp_add, Real.norm_eq_abs,
    sq_abs]
  congr 2
  ring

theorem heatPrefactor2_nonneg (a x₁ : ℝ) {t : ℝ} (ht : 0 < t) : 0 ≤ heatPrefactor2 a x₁ t := by
  unfold heatPrefactor2; positivity

theorem heatKernel2_nonneg (a x₀ x₁ : ℝ) {t : ℝ} (ht : 0 < t) : 0 ≤ heatKernel2 a x₀ x₁ t := by
  unfold heatKernel2; positivity

/-- `(4πt)⁻¹ √(4πt) = (√(4πt))⁻¹` for `t > 0`. -/
theorem inv_mul_sqrt_four_pi_mul {t : ℝ} (ht : 0 < t) :
    (4 * Real.pi * t)⁻¹ * Real.sqrt (4 * Real.pi * t) = (Real.sqrt (4 * Real.pi * t))⁻¹ := by
  have hsq : Real.sqrt (4 * Real.pi * t) * Real.sqrt (4 * Real.pi * t) = 4 * Real.pi * t :=
    Real.mul_self_sqrt (by positivity)
  have hs : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  set s := Real.sqrt (4 * Real.pi * t)
  rw [← hsq]
  field_simp

/-- `∫_ℝ heatKernel2 a x₀ x₁ t dx₀ = (4πt)^{-1/2} e^{-x₁²/(4t) - a²t}` for `t > 0`. -/
theorem integral_heatKernel2_x (a x₁ : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x₀ : ℝ, heatKernel2 a x₀ x₁ t =
      (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-x₁ ^ 2 / (4 * t) - a ^ 2 * t) := by
  simp_rw [heatKernel2_eq]
  rw [integral_const_mul, integral_rexp_neg_mul_sq_norm_R1 (by positivity), heatPrefactor2,
    show Real.pi / (1 / (4 * t)) = 4 * Real.pi * t by field_simp]
  rw [show -x₁ ^ 2 / (4 * t) - a ^ 2 * t = -(a ^ 2 * t + x₁ ^ 2 / (4 * t)) by ring,
    mul_right_comm, inv_mul_sqrt_four_pi_mul ht]

/-- The integrand of the partial Fourier transform: `e^{-2πi⟨x₀, ξ⟩} heatKernel2 a x₀ x₁ t`. -/
def heatIntegrand2 (a x₁ ξ x₀ t : ℝ) : ℂ :=
  Complex.exp (((-2 * Real.pi * ⟪x₀, ξ⟫ : ℝ) : ℂ) * I) * (heatKernel2 a x₀ x₁ t : ℂ)

theorem norm_heatIntegrand2 (a x₁ ξ x₀ : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖heatIntegrand2 a x₁ ξ x₀ t‖ = heatKernel2 a x₀ x₁ t := by
  rw [heatIntegrand2, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (heatKernel2_nonneg a x₀ x₁ ht)]

theorem measurable_heatIntegrand2 (a x₁ ξ : ℝ) :
    Measurable (Function.uncurry (heatIntegrand2 a x₁ ξ)) := by
  unfold heatIntegrand2 heatKernel2 Function.uncurry; fun_prop

theorem integrable_heatIntegrand2 {a : ℝ} (ha : 0 < a) (x₁ ξ : ℝ) :
    Integrable (Function.uncurry (heatIntegrand2 a x₁ ξ))
      (volume.prod (volume.restrict (Ioi 0))) := by
  rw [integrable_prod_iff' (measurable_heatIntegrand2 a x₁ ξ).aestronglyMeasurable]
  constructor
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht : 0 < t := ht
    refine ((integrable_rexp_neg_mul_sq_norm_R1 (b := 1 / (4 * t)) (by positivity)).const_mul
      (heatPrefactor2 a x₁ t)).mono'
      ((measurable_heatIntegrand2 a x₁ ξ).comp (measurable_id.prodMk measurable_const)
        ).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    simp only [Function.uncurry]
    rw [norm_heatIntegrand2 a x₁ ξ x ht, heatKernel2_eq, neg_mul]
  · have hint := (YukawaAngularSpectrum.integrableOn_inv_sqrt_mul_exp (c := a ^ 2)
      (by positivity)).const_mul (Real.sqrt (4 * Real.pi))⁻¹
    refine hint.mono' ?_ ?_
    · refine (Measurable.aestronglyMeasurable ?_)
      exact (measurable_heatIntegrand2 a x₁ ξ).norm.stronglyMeasurable.integral_prod_left'
        |>.measurable
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      have ht : 0 < t := ht
      simp only [Function.uncurry]
      rw [integral_congr_ae (Eventually.of_forall fun x => norm_heatIntegrand2 a x₁ ξ x ht),
        integral_heatKernel2_x a x₁ ht, Real.norm_of_nonneg (by positivity),
        Real.sqrt_mul (by positivity) t, mul_inv, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (by positivity)
      refine Real.exp_le_exp.mpr ?_
      have : 0 ≤ x₁ ^ 2 / (4 * t) := by positivity
      rw [neg_div]
      linarith

/-- The Gaussian Fourier transform in `x₀` of the heat kernel at a fixed time `t > 0`. -/
theorem integral_heatIntegrand2_x (a x₁ ξ : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x₀, heatIntegrand2 a x₁ ξ x₀ t =
      (((Real.sqrt (4 * Real.pi * t))⁻¹ *
        Real.exp (-x₁ ^ 2 / (4 * t) - transverseRate2D a ξ ^ 2 * t) : ℝ) : ℂ) := by
  have hrw : ∀ x₀ : ℝ, heatIntegrand2 a x₁ ξ x₀ t =
      ((heatPrefactor2 a x₁ t : ℝ) : ℂ) *
        (Complex.exp (((-2 * Real.pi * ⟪x₀, ξ⟫ : ℝ) : ℂ) * I) •
          Complex.exp (-((1 / (4 * t) : ℝ) : ℂ) * ‖x₀‖ ^ 2)) := by
    intro x₀
    rw [heatIntegrand2, heatKernel2_eq, smul_eq_mul]
    push_cast
    ring
  simp_rw [hrw]
  rw [integral_const_mul, ← Real.fourier_eq', fourier_gaussian_R1 (by positivity),
    transverseRate2D_sq]
  have hpi := Real.pi_pos
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [heatPrefactor2, show Real.pi ^ 2 * ‖ξ‖ ^ 2 / (1 / (4 * t)) = 4 * Real.pi ^ 2 * ξ ^ 2 * t
    by rw [Real.norm_eq_abs, sq_abs]; field_simp,
    show Real.pi / (1 / (4 * t)) = 4 * Real.pi * t by field_simp]
  rw [show -x₁ ^ 2 / (4 * t) - (a ^ 2 + 4 * Real.pi ^ 2 * ξ ^ 2) * t =
      -(a ^ 2 * t + x₁ ^ 2 / (4 * t)) + -(4 * Real.pi ^ 2 * ξ ^ 2 * t) by ring, Real.exp_add,
    ← inv_mul_sqrt_four_pi_mul ht]
  ring

/-- **Partial Fourier transform of the damped 2D Green function:** for `a > 0`, `x₁ ≠ 0`,
`∫_ℝ e^{-2πi x₀ ξ} G_a(x₀, x₁) dx₀ = e^{-|x₁| s(ξ)} / (2 s(ξ))`, `s(ξ) = √(a² + 4π²ξ²)`. -/
theorem fourier_dampedGreen2D_pt {a : ℝ} (ha : 0 < a) {x₁ : ℝ} (hx₁ : x₁ ≠ 0) (ξ : ℝ) :
    𝓕 (fun x₀ => dampedGreen2D a (pt x₀ x₁)) ξ = angularSpectrum2D a x₁ ξ := by
  have h1 : 𝓕 (fun x₀ => dampedGreen2D a (pt x₀ x₁)) ξ =
      ∫ x₀, ∫ t in Ioi 0, heatIntegrand2 a x₁ ξ x₀ t := by
    rw [Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun x₀ => ?_)
    simp only [smul_eq_mul]
    rw [dampedGreen2D_pt_eq_integral_heat ha x₀ hx₁, ← integral_const_mul]
    rfl
  rw [h1, integral_integral_swap (integrable_heatIntegrand2 ha x₁ ξ),
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => integral_heatIntegrand2_x a x₁ ξ ht),
    integral_complex_ofReal,
    YukawaAngularSpectrum.integral_heat1D hx₁ (transverseRate2D_pos ha ξ)]
  rfl

end Fourier

/-! ### Fourier inversion: the Weyl representation -/

section Inversion

/-- `x₀ ↦ G_a(x₀, x₁)` is integrable on `ℝ` (`a > 0`, `x₁ ≠ 0`). -/
theorem integrable_dampedGreen2D_pt {a : ℝ} (ha : 0 < a) {x₁ : ℝ} (hx₁ : x₁ ≠ 0) :
    Integrable (fun x₀ : ℝ => dampedGreen2D a (pt x₀ x₁)) := by
  refine (integrable_heatIntegrand2 ha x₁ 0).integral_prod_left.congr
    (Eventually.of_forall fun x₀ => ?_)
  simp only [Function.uncurry, heatIntegrand2, inner_zero_right, mul_zero, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, one_mul]
  exact (dampedGreen2D_pt_eq_integral_heat ha x₀ hx₁).symm

/-- `x₀ ↦ G_a(x₀, x₁)` is continuous for `a > 0`, `x₁ ≠ 0`. -/
theorem continuous_dampedGreen2D_pt {a : ℝ} (ha : 0 < a) {x₁ : ℝ} (hx₁ : x₁ ≠ 0) :
    Continuous (fun x₀ : ℝ => dampedGreen2D a (pt x₀ x₁)) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  have hre : 0 < (a : ℂ).re := by simpa using ha
  exact ContinuousAt.comp (g := dampedGreen2D a) (f := fun x₀ : ℝ => pt x₀ x₁) (x := x₀)
    (continuousAt_dampedGreen2D_of_ne hre (pt_ne_zero x₀ hx₁)) (continuous_pt x₁).continuousAt

/-- The heat representation of the angular spectrum, as a function of `(ξ, t)`. -/
def spectrumIntegrand2 (a x₁ ξ t : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-x₁ ^ 2 / (4 * t) - transverseRate2D a ξ ^ 2 * t)

theorem spectrumIntegrand2_eq (a x₁ ξ t : ℝ) :
    spectrumIntegrand2 a x₁ ξ t =
      (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-x₁ ^ 2 / (4 * t) - a ^ 2 * t) *
        Real.exp (-(4 * Real.pi ^ 2 * t) * ‖ξ‖ ^ 2) := by
  rw [spectrumIntegrand2, transverseRate2D_sq, mul_assoc _ (Real.exp _), ← Real.exp_add,
    Real.norm_eq_abs, sq_abs]
  congr 2
  ring

theorem measurable_spectrumIntegrand2 (a x₁ : ℝ) :
    Measurable (Function.uncurry (spectrumIntegrand2 a x₁)) := by
  have : Function.uncurry (spectrumIntegrand2 a x₁) = fun p : ℝ × ℝ =>
      (Real.sqrt (4 * Real.pi * p.2))⁻¹ * Real.exp (-x₁ ^ 2 / (4 * p.2) - a ^ 2 * p.2) *
        Real.exp (-(4 * Real.pi ^ 2 * p.2) * ‖p.1‖ ^ 2) := by
    funext p; exact spectrumIntegrand2_eq a x₁ p.1 p.2
  rw [this]; fun_prop

theorem integrable_spectrumIntegrand2 {a : ℝ} (ha : 0 < a) {x₁ : ℝ} (hx₁ : x₁ ≠ 0) :
    Integrable (Function.uncurry (spectrumIntegrand2 a x₁))
      (volume.prod (volume.restrict (Ioi 0))) := by
  rw [integrable_prod_iff' (measurable_spectrumIntegrand2 a x₁).aestronglyMeasurable]
  have hx : 0 < x₁ ^ 2 := by positivity
  constructor
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht : 0 < t := ht
    refine ((integrable_rexp_neg_mul_sq_norm_R1 (b := 4 * Real.pi ^ 2 * t)
      (by positivity)).const_mul ((Real.sqrt (4 * Real.pi * t))⁻¹ *
        Real.exp (-x₁ ^ 2 / (4 * t) - a ^ 2 * t))).congr (Eventually.of_forall fun ξ => ?_)
    simp only [Function.uncurry]
    rw [spectrumIntegrand2_eq]
  · have hint := (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < a ^ 2)).const_mul
      (Real.pi * x₁ ^ 2)⁻¹
    refine hint.mono' ?_ ?_
    · refine (Measurable.aestronglyMeasurable ?_)
      exact (measurable_spectrumIntegrand2 a x₁).norm.stronglyMeasurable.integral_prod_left'
        |>.measurable
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      have ht : 0 < t := ht
      simp only [Function.uncurry]
      have hpi := Real.pi_pos
      have hnn : ∀ ξ : ℝ, ‖spectrumIntegrand2 a x₁ ξ t‖ = spectrumIntegrand2 a x₁ ξ t :=
        fun ξ => Real.norm_of_nonneg (by unfold spectrumIntegrand2; positivity)
      rw [integral_congr_ae (Eventually.of_forall hnn)]
      simp_rw [spectrumIntegrand2_eq]
      rw [integral_const_mul, integral_rexp_neg_mul_sq_norm_R1 (by positivity),
        Real.norm_of_nonneg (by positivity), sub_eq_add_neg, Real.exp_add]
      have hy : 0 < x₁ ^ 2 / (4 * t) := by positivity
      have he := YukawaAngularSpectrum.exp_neg_le_inv hy
      rw [neg_div] at *
      have hs : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
      have hsq : Real.sqrt (4 * Real.pi * t) ^ 2 = 4 * Real.pi * t :=
        Real.sq_sqrt (by positivity)
      have hq : Real.sqrt (Real.pi / (4 * Real.pi ^ 2 * t)) =
          (Real.sqrt (4 * Real.pi * t))⁻¹ := by
        rw [show Real.pi / (4 * Real.pi ^ 2 * t) = (4 * Real.pi * t)⁻¹ by field_simp,
          Real.sqrt_inv]
      rw [hq]
      have hE : 0 < Real.exp (-(a ^ 2 * t)) := Real.exp_pos _
      calc (Real.sqrt (4 * Real.pi * t))⁻¹ *
              (Real.exp (-(x₁ ^ 2 / (4 * t))) * Real.exp (-(a ^ 2 * t))) *
              (Real.sqrt (4 * Real.pi * t))⁻¹
          ≤ (Real.sqrt (4 * Real.pi * t))⁻¹ *
              ((x₁ ^ 2 / (4 * t))⁻¹ * Real.exp (-(a ^ 2 * t))) *
              (Real.sqrt (4 * Real.pi * t))⁻¹ := by gcongr
        _ = (Real.pi * x₁ ^ 2)⁻¹ * Real.exp (-a ^ 2 * t) := by
          rw [neg_mul]
          have : (Real.sqrt (4 * Real.pi * t))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ =
              (4 * Real.pi * t)⁻¹ := by rw [← mul_inv, ← sq, hsq]
          calc (Real.sqrt (4 * Real.pi * t))⁻¹ *
                ((x₁ ^ 2 / (4 * t))⁻¹ * Real.exp (-(a ^ 2 * t))) *
                (Real.sqrt (4 * Real.pi * t))⁻¹
              = ((Real.sqrt (4 * Real.pi * t))⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹) *
                  ((x₁ ^ 2 / (4 * t))⁻¹ * Real.exp (-(a ^ 2 * t))) := by ring
            _ = (Real.pi * x₁ ^ 2)⁻¹ * Real.exp (-(a ^ 2 * t)) := by
              rw [this]; field_simp

/-- The angular spectrum `ξ ↦ e^{-|x₁| s(ξ)}/(2 s(ξ))` is integrable on `ℝ` (`a > 0`, `x₁ ≠ 0`). -/
theorem integrable_angularSpectrum2D {a : ℝ} (ha : 0 < a) {x₁ : ℝ} (hx₁ : x₁ ≠ 0) :
    Integrable (angularSpectrum2D a x₁) := by
  have h := (integrable_spectrumIntegrand2 ha hx₁).integral_prod_left
  refine (h.ofReal (𝕜 := ℂ)).congr (Eventually.of_forall fun ξ => ?_)
  simp only [Function.uncurry]
  rw [angularSpectrum2D, ← YukawaAngularSpectrum.integral_heat1D hx₁ (transverseRate2D_pos ha ξ)]
  rfl

/-- **Weyl (angular-spectrum) representation of the damped 2D Green function:** for `a > 0`,
`x₁ ≠ 0` and every `x₀ ∈ ℝ`,
`G_a(x₀, x₁) = ∫_ℝ e^{2πi ξ x₀} e^{-|x₁| s(ξ)} / (2 s(ξ)) dξ`, `s(ξ) = √(a² + 4π²ξ²)`. -/
theorem dampedGreen2D_pt_eq_integral_angularSpectrum2D {a : ℝ} (ha : 0 < a) {x₁ : ℝ}
    (hx₁ : x₁ ≠ 0) (x₀ : ℝ) :
    dampedGreen2D a (pt x₀ x₁) =
      ∫ ξ : ℝ, Complex.exp (((2 * Real.pi * (ξ * x₀) : ℝ) : ℂ) * I) * angularSpectrum2D a x₁ ξ := by
  have hF : 𝓕 (fun x₀ : ℝ => dampedGreen2D a (pt x₀ x₁)) = angularSpectrum2D a x₁ :=
    funext (fourier_dampedGreen2D_pt ha hx₁)
  have h := (integrable_dampedGreen2D_pt ha hx₁).fourierInv_fourier_eq
    (hF ▸ integrable_angularSpectrum2D ha hx₁)
    ((continuous_dampedGreen2D_pt ha hx₁).continuousAt (x := x₀))
  rw [← h, hF, Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have hin : ⟪ξ, x₀⟫ = ξ * x₀ := by simp [mul_comm]
  simp only [smul_eq_mul, hin]

/-- **Size of the angular spectrum:** `|e^{-|x₁|s}/(2s)| ≤ e^{-2π|x₁||ξ|}/(2a)` for `a > 0`. -/
theorem norm_angularSpectrum2D_le {a : ℝ} (ha : 0 < a) (x₁ ξ : ℝ) :
    ‖angularSpectrum2D a x₁ ξ‖ ≤ Real.exp (-(2 * Real.pi * |x₁| * |ξ|)) / (2 * a) := by
  have hs := transverseRate2D_pos ha ξ
  rw [angularSpectrum2D, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 := two_pi_mul_abs_le_transverseRate2D a ξ
  have h2 := le_transverseRate2D a ξ
  calc Real.exp (-|x₁| * transverseRate2D a ξ) / (2 * transverseRate2D a ξ)
      ≤ Real.exp (-(2 * Real.pi * |x₁| * |ξ|)) / (2 * transverseRate2D a ξ) := by
        gcongr
        have : |x₁| * (2 * Real.pi * |ξ|) ≤ |x₁| * transverseRate2D a ξ :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        nlinarith
    _ ≤ Real.exp (-(2 * Real.pi * |x₁| * |ξ|)) / (2 * a) := by gcongr

end Inversion

end MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D
