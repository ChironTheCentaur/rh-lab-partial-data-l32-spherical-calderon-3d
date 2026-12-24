/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SubordinationLaplaceIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Fourier.Inversion

/-!
# Angular-spectrum (Weyl) representation of the Yukawa kernel

Write a point of `ℝ³` as `(x', x₃)` with `x' ∈ ℝ²`, and let `ρ = √(|x'|² + x₃²)`. For real `a > 0`
the Yukawa kernel `Y_a = e^{-aρ}/(4πρ)` (the Green function of `-Δ + a²` in `ℝ³`) has the
partial Fourier transform in the transverse variable `x'`

  `∫_{ℝ²} e^{-2πi⟨x', ξ⟩} Y_a(x', x₃) dx' = e^{-|x₃| s(ξ)} / (2 s(ξ))`,
  `s(ξ) = √(a² + 4π²|ξ|²)`,

for every `x₃ ≠ 0`, and Fourier inversion in `x'` gives the Weyl (angular-spectrum)
representation

  `Y_a(x', x₃) = ∫_{ℝ²} e^{2πi⟨x', ξ⟩} e^{-|x₃| s(ξ)} / (2 s(ξ)) dξ`.

This is rung R2b-2 of the far-to-near-field estimate in the noisy diffraction tomography line;
R2b-3 continues `a` to `Re a > 0` and R2b-4 takes `a = γ - ik`, `γ → 0⁺`, which turns `s(ξ)` into
`-i√(k² - |2πξ|²)` and gives the plane-wave/evanescent expansion of the Helmholtz Green function.

The route uses no Bessel functions and no residues:

1. **Subordination** (`exp_neg_mul_div_eq_integral_heat`, `yukawa_eq_integral_heat`):
   `e^{-ar}/(4πr) = ∫₀^∞ (4πt)^{-3/2} e^{-r²/(4t) - a²t} dt`, the `1/(t√t)` Laplace identity of
   `SubordinationLaplaceIntegrals` with `b = r²/4`, `c = a²`.
2. **Gaussian Fourier transform in `ℝ²`** under the `t`-integral (Fubini; absolute integrability
   from `∫ t^{-1/2} e^{-a²t} < ∞`) leaves `∫₀^∞ (4πt)^{-1/2} e^{-x₃²/(4t) - s²t} dt`, which is the
   `1/√t` Laplace identity with `b = x₃²/4`, `c = s²` (`fourier_yukawa`).
3. **Fourier inversion** (`yukawa_eq_integral_angularSpectrum`): `Y_a(·, x₃)` is continuous and
   integrable (`integrable_yukawa`), and so is its transform (`integrable_angularSpectrum`, by the
   same subordination with the Gaussian now in `ξ`), so Mathlib's
   `Integrable.fourierInv_fourier_eq` applies at every point.

## Main definitions

* `dist3 x x₃ = √(‖x‖² + x₃²)`, `yukawa a x x₃ = e^{-a ρ}/(4πρ)` (complex-valued), `ρ = dist3 x x₃`.
* `transverseRate a ξ = √(a² + 4π²‖ξ‖²)`, `angularSpectrum a x₃ ξ = e^{-|x₃| s}/(2s)`.
* `heatKernel3 a x x₃ t = (4πt)^{-3/2} e^{-(‖x‖² + x₃²)/(4t) - a²t}`.

## Main results

* `exp_neg_mul_div_eq_integral_heat`: the scalar subordination identity, `a, r > 0`.
* `yukawa_eq_integral_heat`: `yukawa a x x₃ = ∫₀^∞ heatKernel3 a x x₃ t dt`, `x₃ ≠ 0`.
* `integral_heat1D`: `∫₀^∞ (4πt)^{-1/2} e^{-x₃²/(4t) - s²t} dt = e^{-|x₃|s}/(2s)`.
* `fourier_yukawa`: `𝓕 (yukawa a · x₃) ξ = angularSpectrum a x₃ ξ`.
* `integrable_yukawa`, `continuous_yukawa`, `integrable_angularSpectrum`.
* `yukawa_eq_integral_angularSpectrum`: the Weyl representation, every `x'`, every `x₃ ≠ 0`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.YukawaAngularSpectrum

open MeasureTheory Set Complex Filter FourierTransform
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.SubordinationLaplaceIntegrals

/-- The transverse plane `ℝ²`. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-! ### Definitions -/

/-- The distance `√(‖x'‖² + x₃²)` from `(x', x₃)` to the origin of `ℝ³`. -/
def dist3 (x : R2) (x₃ : ℝ) : ℝ := Real.sqrt (‖x‖ ^ 2 + x₃ ^ 2)

/-- The Yukawa kernel `e^{-aρ}/(4πρ)`, `ρ = √(‖x'‖² + x₃²)`, in transverse coordinates. -/
def yukawa (a : ℝ) (x : R2) (x₃ : ℝ) : ℂ :=
  ((Real.exp (-a * dist3 x x₃) / (4 * Real.pi * dist3 x x₃) : ℝ) : ℂ)

/-- The transverse decay rate `s(ξ) = √(a² + 4π²‖ξ‖²)`. -/
def transverseRate (a : ℝ) (ξ : R2) : ℝ := Real.sqrt (a ^ 2 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)

/-- The angular spectrum `e^{-|x₃| s(ξ)} / (2 s(ξ))` of the Yukawa kernel at height `x₃`. -/
def angularSpectrum (a x₃ : ℝ) (ξ : R2) : ℂ :=
  ((Real.exp (-|x₃| * transverseRate a ξ) / (2 * transverseRate a ξ) : ℝ) : ℂ)

/-- The damped 3D heat kernel `(4πt)^{-3/2} e^{-(‖x'‖² + x₃²)/(4t) - a²t}`. -/
def heatKernel3 (a : ℝ) (x : R2) (x₃ t : ℝ) : ℝ :=
  (4 * Real.pi * t)⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ *
    Real.exp (-(‖x‖ ^ 2 + x₃ ^ 2) / (4 * t) - a ^ 2 * t)

theorem dist3_pos (x : R2) {x₃ : ℝ} (hx₃ : x₃ ≠ 0) : 0 < dist3 x x₃ :=
  Real.sqrt_pos.mpr (by positivity)

theorem dist3_sq (x : R2) (x₃ : ℝ) : dist3 x x₃ ^ 2 = ‖x‖ ^ 2 + x₃ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem transverseRate_pos {a : ℝ} (ha : 0 < a) (ξ : R2) : 0 < transverseRate a ξ :=
  Real.sqrt_pos.mpr (by positivity)

theorem transverseRate_sq (a : ℝ) (ξ : R2) :
    transverseRate a ξ ^ 2 = a ^ 2 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-! ### Scalar identities -/

section Scalar

private theorem sqrt_four_pi : Real.sqrt (4 * Real.pi) = 2 * Real.sqrt Real.pi := by
  rw [show (4 : ℝ) * Real.pi = 2 ^ 2 * Real.pi by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]

private theorem sqrt_mul_sq_eq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt (u ^ 2 / 4 * v ^ 2) = u * v / 2 := by
  rw [show u ^ 2 / 4 * v ^ 2 = (u * v / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]

private theorem sqrt_pi_div_sq {u : ℝ} (hu : 0 < u) :
    Real.sqrt (Real.pi / u ^ 2) = Real.sqrt Real.pi / u := by
  rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hu.le]

/-- `t^{-1/2} e^{-ct}` is integrable on `(0, ∞)` for `c > 0`. -/
theorem integrableOn_inv_sqrt_mul_exp {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => (Real.sqrt t)⁻¹ * Real.exp (-c * t)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := -(1 / 2)) (p := 1) (b := c)
    (by norm_num) one_pos hc
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have ht : (0 : ℝ) < t := ht
  simp only [Real.rpow_one]
  rw [Real.rpow_neg ht.le, Real.sqrt_eq_rpow]

/-- **Subordination of the Yukawa kernel:** for `a, r > 0`,
`e^{-ar}/(4πr) = ∫₀^∞ (4πt)^{-3/2} e^{-r²/(4t) - a²t} dt`. -/
theorem exp_neg_mul_div_eq_integral_heat {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Real.exp (-a * r) / (4 * Real.pi * r) =
      ∫ t in Ioi 0, (4 * Real.pi * t)⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ *
        Real.exp (-r ^ 2 / (4 * t) - a ^ 2 * t) := by
  have key := integral_Ioi_exp_neg_div_sub_mul_div_mul_sqrt (b := r ^ 2 / 4) (c := a ^ 2)
    (by positivity) (by positivity)
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      (4 * Real.pi * t)⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ *
          Real.exp (-r ^ 2 / (4 * t) - a ^ 2 * t) =
        ((4 * Real.pi)⁻¹ * (Real.sqrt (4 * Real.pi))⁻¹) *
          (Real.exp (-(r ^ 2 / 4) / t - a ^ 2 * t) / (t * Real.sqrt t)) := by
    intro t ht
    have ht : (0 : ℝ) < t := ht
    rw [Real.sqrt_mul (by positivity) t,
      show -r ^ 2 / (4 * t) = -(r ^ 2 / 4) / t by field_simp]
    have : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, key,
    sqrt_mul_sq_eq hr.le ha.le,
    show Real.pi / (r ^ 2 / 4) = Real.pi / (r / 2) ^ 2 by ring, sqrt_pi_div_sq (by positivity),
    sqrt_four_pi]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [show -2 * (r * a / 2) = -a * r by ring]
  field_simp

/-- **The one-dimensional angular spectrum:** for `x₃ ≠ 0`, `s > 0`,
`∫₀^∞ (4πt)^{-1/2} e^{-x₃²/(4t) - s²t} dt = e^{-|x₃|s}/(2s)`. -/
theorem integral_heat1D {x₃ s : ℝ} (hx₃ : x₃ ≠ 0) (hs : 0 < s) :
    ∫ t in Ioi 0, (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-x₃ ^ 2 / (4 * t) - s ^ 2 * t) =
      Real.exp (-|x₃| * s) / (2 * s) := by
  have hx : 0 < |x₃| := abs_pos.mpr hx₃
  have key := integral_Ioi_exp_neg_div_sub_mul_div_sqrt (b := |x₃| ^ 2 / 4) (c := s ^ 2)
    (by positivity) (by positivity)
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-x₃ ^ 2 / (4 * t) - s ^ 2 * t) =
        (Real.sqrt (4 * Real.pi))⁻¹ *
          (Real.exp (-(|x₃| ^ 2 / 4) / t - s ^ 2 * t) / Real.sqrt t) := by
    intro t ht
    have ht : (0 : ℝ) < t := ht
    rw [Real.sqrt_mul (by positivity) t, sq_abs,
      show -x₃ ^ 2 / (4 * t) = -(x₃ ^ 2 / 4) / t by field_simp]
    have : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, key,
    sqrt_mul_sq_eq hx.le hs.le, sqrt_pi_div_sq hs, sqrt_four_pi,
    show -2 * (|x₃| * s / 2) = -|x₃| * s by ring]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  field_simp

end Scalar

/-! ### Subordination of the kernel -/

/-- **Subordination:** `yukawa a x x₃ = ∫₀^∞ heatKernel3 a x x₃ t dt` for `a > 0`, `x₃ ≠ 0`. -/
theorem yukawa_eq_integral_heat {a : ℝ} (ha : 0 < a) (x : R2) {x₃ : ℝ} (hx₃ : x₃ ≠ 0) :
    yukawa a x x₃ = ∫ t in Ioi 0, (heatKernel3 a x x₃ t : ℂ) := by
  rw [integral_complex_ofReal, yukawa, exp_neg_mul_div_eq_integral_heat ha (dist3_pos x hx₃),
    dist3_sq]
  rfl

/-! ### Gaussians on `ℝ²` -/

section Gaussian

private theorem finrank_R2 : Module.finrank ℝ R2 = 2 := finrank_euclideanSpace_fin

private theorem integrable_rexp_neg_mul_sq_norm_R2 {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : R2 => Real.exp (-b * ‖v‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := R2) (b := (b : ℂ))
    (by simpa using hb) 0 0).norm
  refine h.congr (Eventually.of_forall fun v => ?_)
  simp only [zero_mul, add_zero]
  rw [Complex.norm_exp]
  congr 1
  simp [← Complex.ofReal_pow]

private theorem integral_rexp_neg_mul_sq_norm_R2 {b : ℝ} (hb : 0 < b) :
    ∫ v : R2, Real.exp (-b * ‖v‖ ^ 2) = Real.pi / b := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb, finrank_R2]
  norm_num

private theorem fourier_gaussian_R2 {b : ℝ} (hb : 0 < b) (ξ : R2) :
    𝓕 (fun v : R2 => Complex.exp (-(b : ℂ) * ‖v‖ ^ 2)) ξ =
      ((Real.pi / b : ℝ) : ℂ) * Complex.exp (-(Real.pi ^ 2 * ‖ξ‖ ^ 2 / b : ℝ)) := by
  rw [fourier_gaussian_innerProductSpace (by simpa using hb), finrank_R2]
  push_cast
  have h22 : ((2 : ℂ) / 2) = 1 := by norm_num
  rw [h22, cpow_one]
  congr 2; ring

end Gaussian

/-! ### The partial Fourier transform -/

section Fourier

/-- The transverse prefactor `(4πt)^{-3/2} e^{-x₃²/(4t) - a²t}` of the heat kernel. -/
def heatPrefactor (a x₃ t : ℝ) : ℝ :=
  (4 * Real.pi * t)⁻¹ * (Real.sqrt (4 * Real.pi * t))⁻¹ *
    Real.exp (-x₃ ^ 2 / (4 * t) - a ^ 2 * t)

theorem heatKernel3_eq (a : ℝ) (x : R2) (x₃ t : ℝ) :
    heatKernel3 a x x₃ t = heatPrefactor a x₃ t * Real.exp (-(1 / (4 * t)) * ‖x‖ ^ 2) := by
  rw [heatKernel3, heatPrefactor, mul_assoc _ (Real.exp _), ← Real.exp_add]
  congr 2
  ring

theorem heatPrefactor_nonneg (a x₃ : ℝ) {t : ℝ} (ht : 0 < t) : 0 ≤ heatPrefactor a x₃ t := by
  unfold heatPrefactor; positivity

theorem heatKernel3_nonneg (a : ℝ) (x : R2) (x₃ : ℝ) {t : ℝ} (ht : 0 < t) :
    0 ≤ heatKernel3 a x x₃ t := by
  unfold heatKernel3; positivity

/-- `∫_{ℝ²} heatKernel3 a x x₃ t dx = (4πt)^{-1/2} e^{-x₃²/(4t) - a²t}` for `t > 0`. -/
theorem integral_heatKernel3_x (a x₃ : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x : R2, heatKernel3 a x x₃ t =
      (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-x₃ ^ 2 / (4 * t) - a ^ 2 * t) := by
  simp_rw [heatKernel3_eq]
  rw [integral_const_mul, integral_rexp_neg_mul_sq_norm_R2 (by positivity), heatPrefactor]
  have hpi := Real.pi_pos
  field_simp

/-- The integrand of the partial Fourier transform: `e^{-2πi⟨x, ξ⟩} heatKernel3 a x x₃ t`. -/
def heatIntegrand (a x₃ : ℝ) (ξ : R2) (x : R2) (t : ℝ) : ℂ :=
  Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫ : ℝ) : ℂ) * I) * (heatKernel3 a x x₃ t : ℂ)

theorem norm_heatIntegrand (a x₃ : ℝ) (ξ x : R2) {t : ℝ} (ht : 0 < t) :
    ‖heatIntegrand a x₃ ξ x t‖ = heatKernel3 a x x₃ t := by
  rw [heatIntegrand, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (heatKernel3_nonneg a x x₃ ht)]

theorem measurable_heatIntegrand (a x₃ : ℝ) (ξ : R2) :
    Measurable (Function.uncurry (heatIntegrand a x₃ ξ)) := by
  unfold heatIntegrand heatKernel3 Function.uncurry; fun_prop

theorem integrable_heatIntegrand {a : ℝ} (ha : 0 < a) (x₃ : ℝ) (ξ : R2) :
    Integrable (Function.uncurry (heatIntegrand a x₃ ξ))
      (volume.prod (volume.restrict (Ioi 0))) := by
  rw [integrable_prod_iff' (measurable_heatIntegrand a x₃ ξ).aestronglyMeasurable]
  constructor
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht : 0 < t := ht
    refine ((integrable_rexp_neg_mul_sq_norm_R2 (b := 1 / (4 * t)) (by positivity)).const_mul
      (heatPrefactor a x₃ t)).mono'
      ((measurable_heatIntegrand a x₃ ξ).comp (measurable_id.prodMk measurable_const)
        ).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    simp only [Function.uncurry]
    rw [norm_heatIntegrand a x₃ ξ x ht, heatKernel3_eq, neg_mul]
  · have hint := (integrableOn_inv_sqrt_mul_exp (c := a ^ 2) (by positivity)).const_mul
      (Real.sqrt (4 * Real.pi))⁻¹
    refine hint.mono' ?_ ?_
    · refine (Measurable.aestronglyMeasurable ?_)
      exact (measurable_heatIntegrand a x₃ ξ).norm.stronglyMeasurable.integral_prod_left'
        |>.measurable
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      have ht : 0 < t := ht
      simp only [Function.uncurry]
      rw [integral_congr_ae (Eventually.of_forall fun x => norm_heatIntegrand a x₃ ξ x ht),
        integral_heatKernel3_x a x₃ ht, Real.norm_of_nonneg (by positivity),
        Real.sqrt_mul (by positivity) t, mul_inv, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (by positivity)
      refine Real.exp_le_exp.mpr ?_
      have : 0 ≤ x₃ ^ 2 / (4 * t) := by positivity
      rw [neg_div]
      linarith

/-- The Gaussian Fourier transform in `x'` of the heat kernel at a fixed time `t > 0`. -/
theorem integral_heatIntegrand_x (a x₃ : ℝ) (ξ : R2) {t : ℝ} (ht : 0 < t) :
    ∫ x, heatIntegrand a x₃ ξ x t =
      (((Real.sqrt (4 * Real.pi * t))⁻¹ *
        Real.exp (-x₃ ^ 2 / (4 * t) - transverseRate a ξ ^ 2 * t) : ℝ) : ℂ) := by
  have hrw : ∀ x : R2, heatIntegrand a x₃ ξ x t =
      ((heatPrefactor a x₃ t : ℝ) : ℂ) *
        (Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫ : ℝ) : ℂ) * I) •
          Complex.exp (-((1 / (4 * t) : ℝ) : ℂ) * ‖x‖ ^ 2)) := by
    intro x
    rw [heatIntegrand, heatKernel3_eq, smul_eq_mul]
    push_cast
    ring
  simp_rw [hrw]
  rw [integral_const_mul, ← Real.fourier_eq', fourier_gaussian_R2 (by positivity),
    transverseRate_sq]
  have hpi := Real.pi_pos
  rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [heatPrefactor, show Real.pi ^ 2 * ‖ξ‖ ^ 2 / (1 / (4 * t)) = 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * t
    by field_simp]
  rw [show -x₃ ^ 2 / (4 * t) - (a ^ 2 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * t =
      (-x₃ ^ 2 / (4 * t) - a ^ 2 * t) + -(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * t) by ring, Real.exp_add]
  field_simp

/-- **Partial Fourier transform of the Yukawa kernel:** for `a > 0`, `x₃ ≠ 0`,
`∫_{ℝ²} e^{-2πi⟨x', ξ⟩} Y_a(x', x₃) dx' = e^{-|x₃| s(ξ)} / (2 s(ξ))`,
`s(ξ) = √(a² + 4π²‖ξ‖²)`. -/
theorem fourier_yukawa {a : ℝ} (ha : 0 < a) {x₃ : ℝ} (hx₃ : x₃ ≠ 0) (ξ : R2) :
    𝓕 (fun x => yukawa a x x₃) ξ = angularSpectrum a x₃ ξ := by
  have h1 : 𝓕 (fun x => yukawa a x x₃) ξ = ∫ x, ∫ t in Ioi 0, heatIntegrand a x₃ ξ x t := by
    rw [Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul]
    rw [yukawa_eq_integral_heat ha x hx₃, ← integral_const_mul]
    rfl
  rw [h1, integral_integral_swap (integrable_heatIntegrand ha x₃ ξ),
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => integral_heatIntegrand_x a x₃ ξ ht),
    integral_complex_ofReal, integral_heat1D hx₃ (transverseRate_pos ha ξ)]
  rfl

end Fourier

/-! ### Fourier inversion: the Weyl representation -/

section Inversion

/-- `x' ↦ Y_a(x', x₃)` is integrable on `ℝ²` (`a > 0`, `x₃ ≠ 0`). -/
theorem integrable_yukawa {a : ℝ} (ha : 0 < a) {x₃ : ℝ} (hx₃ : x₃ ≠ 0) :
    Integrable (fun x : R2 => yukawa a x x₃) := by
  refine (integrable_heatIntegrand ha x₃ 0).integral_prod_left.congr
    (Eventually.of_forall fun x => ?_)
  simp only [Function.uncurry, heatIntegrand, inner_zero_right, mul_zero, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, one_mul]
  exact (yukawa_eq_integral_heat ha x hx₃).symm

/-- `x' ↦ Y_a(x', x₃)` is continuous for `x₃ ≠ 0`. -/
theorem continuous_yukawa (a : ℝ) {x₃ : ℝ} (hx₃ : x₃ ≠ 0) :
    Continuous (fun x : R2 => yukawa a x x₃) := by
  have hd : Continuous (fun x : R2 => dist3 x x₃) := by unfold dist3; fun_prop
  exact Complex.continuous_ofReal.comp ((Real.continuous_exp.comp (continuous_const.mul hd)).div
    (continuous_const.mul hd) fun x => by have := dist3_pos x hx₃; positivity)

/-- `e^{-y} ≤ 1/y` for `y > 0`. -/
theorem exp_neg_le_inv {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ y⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ hy (by linarith [Real.add_one_le_exp y])

/-- The heat representation of the angular spectrum, as a function of `(ξ, t)`. -/
def spectrumIntegrand (a x₃ : ℝ) (ξ : R2) (t : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-x₃ ^ 2 / (4 * t) - transverseRate a ξ ^ 2 * t)

theorem spectrumIntegrand_eq (a x₃ : ℝ) (ξ : R2) (t : ℝ) :
    spectrumIntegrand a x₃ ξ t =
      (Real.sqrt (4 * Real.pi * t))⁻¹ * Real.exp (-x₃ ^ 2 / (4 * t) - a ^ 2 * t) *
        Real.exp (-(4 * Real.pi ^ 2 * t) * ‖ξ‖ ^ 2) := by
  rw [spectrumIntegrand, transverseRate_sq, mul_assoc _ (Real.exp _), ← Real.exp_add]
  congr 2
  ring

theorem measurable_spectrumIntegrand (a x₃ : ℝ) :
    Measurable (Function.uncurry (spectrumIntegrand a x₃)) := by
  have : Function.uncurry (spectrumIntegrand a x₃) = fun p : R2 × ℝ =>
      (Real.sqrt (4 * Real.pi * p.2))⁻¹ * Real.exp (-x₃ ^ 2 / (4 * p.2) - a ^ 2 * p.2) *
        Real.exp (-(4 * Real.pi ^ 2 * p.2) * ‖p.1‖ ^ 2) := by
    funext p; exact spectrumIntegrand_eq a x₃ p.1 p.2
  rw [this]; fun_prop

theorem integrable_spectrumIntegrand {a : ℝ} (ha : 0 < a) {x₃ : ℝ} (hx₃ : x₃ ≠ 0) :
    Integrable (Function.uncurry (spectrumIntegrand a x₃))
      (volume.prod (volume.restrict (Ioi 0))) := by
  rw [integrable_prod_iff' (measurable_spectrumIntegrand a x₃).aestronglyMeasurable]
  have hx : 0 < x₃ ^ 2 := by positivity
  constructor
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    have ht : 0 < t := ht
    refine ((integrable_rexp_neg_mul_sq_norm_R2 (b := 4 * Real.pi ^ 2 * t)
      (by positivity)).const_mul ((Real.sqrt (4 * Real.pi * t))⁻¹ *
        Real.exp (-x₃ ^ 2 / (4 * t) - a ^ 2 * t))).congr (Eventually.of_forall fun ξ => ?_)
    simp only [Function.uncurry]
    rw [spectrumIntegrand_eq]
  · have hint := (integrableOn_inv_sqrt_mul_exp (c := a ^ 2) (by positivity)).const_mul
      ((Real.sqrt (4 * Real.pi))⁻¹ * (Real.pi * x₃ ^ 2)⁻¹)
    refine hint.mono' ?_ ?_
    · refine (Measurable.aestronglyMeasurable ?_)
      exact (measurable_spectrumIntegrand a x₃).norm.stronglyMeasurable.integral_prod_left'
        |>.measurable
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      have ht : 0 < t := ht
      simp only [Function.uncurry]
      have hpi := Real.pi_pos
      have hnn : ∀ ξ : R2, ‖spectrumIntegrand a x₃ ξ t‖ = spectrumIntegrand a x₃ ξ t :=
        fun ξ => Real.norm_of_nonneg (by unfold spectrumIntegrand; positivity)
      rw [integral_congr_ae (Eventually.of_forall hnn)]
      simp_rw [spectrumIntegrand_eq]
      rw [integral_const_mul, integral_rexp_neg_mul_sq_norm_R2 (by positivity),
        Real.norm_of_nonneg (by positivity), sub_eq_add_neg, Real.exp_add,
        Real.sqrt_mul (by positivity) t]
      have hy : 0 < x₃ ^ 2 / (4 * t) := by positivity
      have he := exp_neg_le_inv hy
      rw [neg_div] at *
      have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      have h4 : 0 < Real.sqrt (4 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      have hE : 0 < Real.exp (-(a ^ 2 * t)) := Real.exp_pos _
      calc (Real.sqrt (4 * Real.pi) * Real.sqrt t)⁻¹ *
              (Real.exp (-(x₃ ^ 2 / (4 * t))) * Real.exp (-(a ^ 2 * t))) *
              (Real.pi / (4 * Real.pi ^ 2 * t))
          ≤ (Real.sqrt (4 * Real.pi) * Real.sqrt t)⁻¹ *
              ((x₃ ^ 2 / (4 * t))⁻¹ * Real.exp (-(a ^ 2 * t))) *
              (Real.pi / (4 * Real.pi ^ 2 * t)) := by gcongr
        _ = (Real.sqrt (4 * Real.pi))⁻¹ * (Real.pi * x₃ ^ 2)⁻¹ *
              ((Real.sqrt t)⁻¹ * Real.exp (-a ^ 2 * t)) := by
          rw [neg_mul]; field_simp

/-- The angular spectrum `ξ ↦ e^{-|x₃| s(ξ)}/(2 s(ξ))` is integrable on `ℝ²` (`a > 0`, `x₃ ≠ 0`). -/
theorem integrable_angularSpectrum {a : ℝ} (ha : 0 < a) {x₃ : ℝ} (hx₃ : x₃ ≠ 0) :
    Integrable (angularSpectrum a x₃) := by
  have h := (integrable_spectrumIntegrand ha hx₃).integral_prod_left
  refine (h.ofReal (𝕜 := ℂ)).congr (Eventually.of_forall fun ξ => ?_)
  simp only [Function.uncurry]
  rw [angularSpectrum, ← integral_heat1D hx₃ (transverseRate_pos ha ξ)]
  rfl

/-- **Weyl (angular-spectrum) representation of the Yukawa kernel:** for `a > 0`, `x₃ ≠ 0` and
every `x' ∈ ℝ²`,
`e^{-aρ}/(4πρ) = ∫_{ℝ²} e^{2πi⟨ξ, x'⟩} e^{-|x₃| s(ξ)} / (2 s(ξ)) dξ`, `ρ = √(|x'|² + x₃²)`,
`s(ξ) = √(a² + 4π²|ξ|²)`. -/
theorem yukawa_eq_integral_angularSpectrum {a : ℝ} (ha : 0 < a) {x₃ : ℝ} (hx₃ : x₃ ≠ 0)
    (x : R2) :
    yukawa a x x₃ =
      ∫ ξ : R2, Complex.exp (((2 * Real.pi * ⟪ξ, x⟫ : ℝ) : ℂ) * I) * angularSpectrum a x₃ ξ := by
  have hF : 𝓕 (fun x : R2 => yukawa a x x₃) = angularSpectrum a x₃ :=
    funext (fourier_yukawa ha hx₃)
  have h := (integrable_yukawa ha hx₃).fourierInv_fourier_eq
    (hF ▸ integrable_angularSpectrum ha hx₃) ((continuous_yukawa a hx₃).continuousAt (x := x))
  rw [← h, hF, Real.fourierInv_eq']
  rfl

end Inversion

end MathlibExt.Analysis.Scattering.YukawaAngularSpectrum
