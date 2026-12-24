/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum2D
public import MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField

/-!
# The spectral factor of a 2D volume source from its noisy far field on `S¹`

Rung AB4-R2e of the 2D far-to-near-field estimate (board packet AB4), the 2D counterpart of
`HelmholtzSpectralFactorFarField`. Rung R2d (`HelmholtzVolumeAngularSpectrum2D`) bounds a volume
potential `u = Φ_k * s` above the support of `s` once the spectral factor

  `ŝ(ξ) = ∫ s(y) e^{-2πi ξ y₀} e^{y₁ t(ξ)} dy`,   `t(ξ)² = 4π²ξ² - k²`,

is at most `E` on `|ξ| ≤ K`. Here `E` comes from far-field data
`|∫ s(y) e^{-ik⟨y, ω⟩} dy| ≤ ε` on the unit circle. The entire function

  `g(θ) = ∫ s(y) e^{-ik(sin θ y₀ + cos θ y₁)} dy`

is the far field at the unit direction `(sin θ, cos θ)` for real `θ`, so `|g| ≤ ε` on the real
line, and `|g| ≤ ‖s‖₁ e^{2kRe^τ}` on the strip `|Im θ| ≤ τ` when `s` vanishes outside `B_R`. The
spectral factor is `ŝ(ξ) = g(θ(ξ))` at `θ(ξ) = -i log(i t/k + i 2πξ/k)`, `sin θ(ξ) = 2πξ/k`,
`cos θ(ξ) = i t/k`, with `|Im θ(ξ)| ≤ log(1 + 4πK/k)` for `|ξ| ≤ K`. Hadamard three lines
(`QuantitativeFarFieldContinuation3D.norm_le_of_real_line_of_strip`) gives

  `|ŝ(ξ)| ≤ ε ^ (1 - L/τ) (‖s‖₁ e^{2kRe^τ}) ^ (L/τ)`,   `L = log(1 + 4πK/k) ≤ τ`.

On the circle the angle is a single complex variable and the transverse frequency is a signed
real number, so no unit-vector decomposition of `ξ` is needed.

## Main results

* `differentiable_angleTransform2D`: `g` is entire (parametric holomorphy, bound `‖s‖ e^{2kRe^τ}`).
* `spectralFactor2D_eq_angleTransform2D`: `ŝ(ξ) = g(θ(ξ))`.
* `abs_im_spectralAngle2D_le`: `|Im θ(ξ)| ≤ log(1 + 4πK/k)` for `|ξ| ≤ K`.
* `norm_spectralFactor2D_le_of_farField`: the three-lines bound above.
* `norm_volumePotential2D_le_of_farField`: with R2d, the near-field bound at height
  `x₁ ≥ R + d` from far-field data alone.
* `norm_volumePotential2D_le_of_farField_of_norm`: the same bound at every `|x| ≥ R + d`, by the
  reflection `toAxis2D x` of `ℝ²` mapping `x` to `|x| e₁`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.HankelGreen2D
open MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D
open MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex
open MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D
open MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum2D
open MathlibExt.Analysis.Scattering.QuantitativeFarFieldContinuation3D

/-! ### The angle transform -/

/-- The far field continued to complex angles:
`g(θ) = ∫ s(y) e^{-ik(sin θ y₀ + cos θ y₁)} dy`. -/
def angleTransform2D (k : ℝ) (s : R2 → ℂ) (θ : ℂ) : ℂ :=
  ∫ y : R2, s y * Complex.exp (-Complex.I * (k : ℂ) *
    (Complex.sin θ * ((y 0 : ℝ) : ℂ) + Complex.cos θ * ((y 1 : ℝ) : ℂ)))

theorem norm_pt_sin_cos (x : ℝ) : ‖pt (Real.sin x) (Real.cos x)‖ = 1 := by
  have h := norm_pt_sq (Real.sin x) (Real.cos x)
  rw [Real.sin_sq_add_cos_sq] at h
  nlinarith [norm_nonneg (pt (Real.sin x) (Real.cos x))]

theorem inner_pt (y : R2) (a b : ℝ) : ⟪y, pt a b⟫ = y 0 * a + y 1 * b := by
  simp [pt, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- At a real angle the angle transform is the far field at the unit direction
`(sin θ, cos θ)`. -/
theorem angleTransform2D_ofReal (k : ℝ) (s : R2 → ℂ) (x : ℝ) :
    angleTransform2D k s x = ∫ y : R2, s y *
      Complex.exp (-(Complex.I * (k : ℂ) *
        ((⟪y, pt (Real.sin x) (Real.cos x)⟫ : ℝ) : ℂ))) := by
  unfold angleTransform2D
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [inner_pt]
  push_cast
  simp only [← Complex.ofReal_sin, ← Complex.ofReal_cos]
  ring_nf

theorem abs_le_norm_zero (y : R2) : |y 0| ≤ ‖y‖ := by
  conv_rhs => rw [eq_pt y]
  exact abs_le_norm_pt _ _

theorem abs_le_norm_one (y : R2) : |y 1| ≤ ‖y‖ := by
  conv_rhs => rw [eq_pt y]
  exact abs_le_norm_pt' _ _

/-- The kernel on the strip `|Im θ| ≤ τ`: `|e^{-ik(sin θ y₀ + cos θ y₁)}| ≤ e^{2kRe^τ}` for
`‖y‖ ≤ R`. -/
theorem norm_exp_angle_le {k : ℝ} (hk : 0 ≤ k) {R : ℝ} {y : R2} (hyR : ‖y‖ ≤ R) {τ : ℝ}
    {t : ℂ} (ht : |t.im| ≤ τ) :
    ‖Complex.exp (-Complex.I * (k : ℂ) *
      (Complex.sin t * ((y 0 : ℝ) : ℂ) + Complex.cos t * ((y 1 : ℝ) : ℂ)))‖ ≤
      Real.exp (2 * k * R * Real.exp τ) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hre : (-Complex.I * (k : ℂ) * (Complex.sin t * ((y 0 : ℝ) : ℂ) +
      Complex.cos t * ((y 1 : ℝ) : ℂ))).re =
      k * ((Complex.sin t).im * y 0 + (Complex.cos t).im * y 1) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]
  have ha : |y 0| ≤ R := (abs_le_norm_zero y).trans hyR
  have hb : |y 1| ≤ R := (abs_le_norm_one y).trans hyR
  have hs : |(Complex.sin t).im| ≤ Real.exp τ :=
    (Complex.abs_im_le_norm _).trans ((norm_csin_le_exp_abs_im t).trans (Real.exp_le_exp.mpr ht))
  have hc : |(Complex.cos t).im| ≤ Real.exp τ :=
    (Complex.abs_im_le_norm _).trans ((norm_ccos_le_exp_abs_im t).trans (Real.exp_le_exp.mpr ht))
  have h1 : (Complex.sin t).im * y 0 ≤ Real.exp τ * R := by
    calc _ ≤ |(Complex.sin t).im * y 0| := le_abs_self _
      _ = |(Complex.sin t).im| * |y 0| := abs_mul _ _
      _ ≤ Real.exp τ * R := mul_le_mul hs ha (abs_nonneg _) (Real.exp_pos _).le
  have h2 : (Complex.cos t).im * y 1 ≤ Real.exp τ * R := by
    calc _ ≤ |(Complex.cos t).im * y 1| := le_abs_self _
      _ = |(Complex.cos t).im| * |y 1| := abs_mul _ _
      _ ≤ Real.exp τ * R := mul_le_mul hc hb (abs_nonneg _) (Real.exp_pos _).le
  nlinarith

/-- The angle transform is entire. -/
theorem differentiable_angleTransform2D {k : ℝ} (hk : 0 ≤ k) {R : ℝ} {s : R2 → ℂ}
    (hs : Integrable s) (hsupp : ∀ y : R2, R < ‖y‖ → s y = 0) :
    Differentiable ℂ (angleTransform2D k s) := by
  intro z₀
  set τ := |z₀.im| + 1 with hτ
  have hball : ∀ z ∈ ball z₀ 1, |z.im| ≤ τ := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz
    have h1 := (Complex.abs_im_le_norm (z - z₀)).trans hz.le
    rw [Complex.sub_im] at h1
    have := abs_sub_abs_le_abs_sub z.im z₀.im
    rw [hτ]; linarith
  refine (DampedGreen2D.hasDerivAt_integral_of_holo (μ := volume)
    (F := fun θ y => s y * Complex.exp (-Complex.I * (k : ℂ) *
      (Complex.sin θ * ((y 0 : ℝ) : ℂ) + Complex.cos θ * ((y 1 : ℝ) : ℂ))))
    (z₀ := z₀) (R := 1) one_pos (fun z _ => ?_) ?_
    (bound := fun y => ‖s y‖ * Real.exp (2 * k * R * Real.exp τ)) ?_
    (hs.norm.mul_const _)).differentiableAt
  · exact hs.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
  · exact Eventually.of_forall fun y =>
      (by fun_prop : Differentiable ℂ (fun θ : ℂ => s y * Complex.exp (-Complex.I * (k : ℂ) *
        (Complex.sin θ * ((y 0 : ℝ) : ℂ) + Complex.cos θ * ((y 1 : ℝ) : ℂ))))).differentiableOn
  · refine Eventually.of_forall fun y z hz => ?_
    rw [norm_mul]
    by_cases hy : s y = 0
    · rw [hy, norm_zero, zero_mul, zero_mul]
    have hyR : ‖y‖ ≤ R := by by_contra h; exact hy (hsupp y (lt_of_not_ge h))
    exact mul_le_mul_of_nonneg_left (norm_exp_angle_le hk hyR (hball z hz)) (norm_nonneg _)

/-- On the real line the angle transform is bounded by the far-field data. -/
theorem norm_angleTransform2D_ofReal_le (k : ℝ) {s : R2 → ℂ} {ε : ℝ}
    (hdata : ∀ ω : R2, ‖ω‖ = 1 →
      ‖∫ y : R2, s y * Complex.exp (-(Complex.I * (k : ℂ) * ((⟪y, ω⟫ : ℝ) : ℂ)))‖ ≤ ε)
    (x : ℝ) : ‖angleTransform2D k s x‖ ≤ ε := by
  rw [angleTransform2D_ofReal]
  exact hdata _ (norm_pt_sin_cos x)

/-- Paley–Wiener bound on the strip `|Im θ| ≤ τ`: `|g(θ)| ≤ ‖s‖₁ e^{2kRe^τ}`. -/
theorem norm_angleTransform2D_le {k : ℝ} (hk : 0 ≤ k) {R : ℝ} {s : R2 → ℂ} (hs : Integrable s)
    (hsupp : ∀ y : R2, R < ‖y‖ → s y = 0) {τ : ℝ} {t : ℂ} (ht : |t.im| ≤ τ) :
    ‖angleTransform2D k s t‖ ≤ (∫ y : R2, ‖s y‖) * Real.exp (2 * k * R * Real.exp τ) := by
  unfold angleTransform2D
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hs.norm.mul_const _) (Eventually.of_forall fun y => ?_)
  rw [norm_mul]
  by_cases hy : s y = 0
  · rw [hy, norm_zero, zero_mul, zero_mul]
  have hyR : ‖y‖ ≤ R := by by_contra h; exact hy (hsupp y (lt_of_not_ge h))
  exact mul_le_mul_of_nonneg_left (norm_exp_angle_le hk hyR ht) (norm_nonneg _)

/-! ### The spectral angle -/

/-- The complex point `w(ξ) = i t(ξ)/k + i 2πξ/k = e^{iθ(ξ)}`. -/
def spectralPoint2D (k ξ : ℝ) : ℂ :=
  Complex.I * rate02 k ξ / (k : ℂ) + Complex.I * ((2 * Real.pi * ξ / k : ℝ) : ℂ)

/-- The complex angle `θ(ξ) = -i log w(ξ)`, with `sin θ(ξ) = 2πξ/k`, `cos θ(ξ) = i t(ξ)/k`. -/
def spectralAngle2D (k ξ : ℝ) : ℂ :=
  -Complex.I * Complex.log (spectralPoint2D k ξ)

theorem cos_sq_add_sin_sq_spectral2D {k : ℝ} (hk : 0 < k) (ξ : ℝ) :
    (Complex.I * rate02 k ξ / (k : ℂ)) ^ 2 + ((2 * Real.pi * ξ / k : ℝ) : ℂ) ^ 2 = 1 := by
  have hk0 : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  rw [div_pow, mul_pow, Complex.I_sq, rate02_sq]
  push_cast
  field_simp
  ring

theorem spectralPoint2D_mul_conj {k : ℝ} (hk : 0 < k) (ξ : ℝ) :
    spectralPoint2D k ξ * (Complex.I * rate02 k ξ / (k : ℂ) -
      Complex.I * ((2 * Real.pi * ξ / k : ℝ) : ℂ)) = 1 := by
  rw [← cos_sq_add_sin_sq_spectral2D hk ξ, spectralPoint2D]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem spectralPoint2D_ne_zero {k : ℝ} (hk : 0 < k) (ξ : ℝ) : spectralPoint2D k ξ ≠ 0 := by
  intro h
  have := spectralPoint2D_mul_conj hk ξ
  rw [h, zero_mul] at this
  exact zero_ne_one this

theorem cos_spectralAngle2D {k : ℝ} (hk : 0 < k) (ξ : ℝ) :
    Complex.cos (spectralAngle2D k ξ) = Complex.I * rate02 k ξ / (k : ℂ) := by
  have hw := spectralPoint2D_ne_zero hk ξ
  have hinv := eq_inv_of_mul_eq_one_right (spectralPoint2D_mul_conj hk ξ)
  have h1 : spectralAngle2D k ξ * Complex.I = Complex.log (spectralPoint2D k ξ) := by
    rw [spectralAngle2D]; ring_nf; rw [Complex.I_sq]; ring
  rw [Complex.cos, h1, neg_mul, h1, Complex.exp_neg, Complex.exp_log hw, ← hinv, spectralPoint2D]
  ring

theorem sin_spectralAngle2D {k : ℝ} (hk : 0 < k) (ξ : ℝ) :
    Complex.sin (spectralAngle2D k ξ) = ((2 * Real.pi * ξ / k : ℝ) : ℂ) := by
  have hw := spectralPoint2D_ne_zero hk ξ
  have hinv := eq_inv_of_mul_eq_one_right (spectralPoint2D_mul_conj hk ξ)
  have h1 : spectralAngle2D k ξ * Complex.I = Complex.log (spectralPoint2D k ξ) := by
    rw [spectralAngle2D]; ring_nf; rw [Complex.I_sq]; ring
  rw [Complex.sin, h1, neg_mul, h1, Complex.exp_neg, Complex.exp_log hw, ← hinv, spectralPoint2D]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem im_spectralAngle2D (k ξ : ℝ) :
    (spectralAngle2D k ξ).im = -Real.log ‖spectralPoint2D k ξ‖ := by
  simp [spectralAngle2D, Complex.log_re]

/-- On `|ξ| ≤ K` the spectral angle stays in the strip `|Im θ| ≤ log(1 + 4πK/k)`. -/
theorem abs_im_spectralAngle2D_le {k : ℝ} (hk : 0 < k) {ξ K : ℝ} (hξ : |ξ| ≤ K) :
    |(spectralAngle2D k ξ).im| ≤ Real.log (1 + 4 * Real.pi * K / k) := by
  have hπ := Real.pi_pos
  have hw := spectralPoint2D_ne_zero hk ξ
  have hinv := eq_inv_of_mul_eq_one_right (spectralPoint2D_mul_conj hk ξ)
  set A := 1 + 4 * Real.pi * K / k with hA
  have hr := abs_nonneg ξ
  have hξ2 : ξ ^ 2 = |ξ| ^ 2 := (sq_abs ξ).symm
  have hc : ‖Complex.I * rate02 k ξ / (k : ℂ)‖ ≤ (2 * Real.pi * |ξ| + k) / k := by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hk, norm_rate02]
    refine div_le_div_of_nonneg_right ?_ hk.le
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.pi * |ξ| + k)]
    refine Real.sqrt_le_sqrt ?_
    have h4 : 0 ≤ Real.pi * |ξ| * k := by positivity
    rw [hξ2, abs_le]; constructor <;> nlinarith
  have hs : ‖Complex.I * ((2 * Real.pi * ξ / k : ℝ) : ℂ)‖ = 2 * Real.pi * |ξ| / k := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_of_pos hk]
  have hsum : (2 * Real.pi * |ξ| + k) / k + 2 * Real.pi * |ξ| / k ≤ A := by
    have e1 : (2 * Real.pi * |ξ| + k) / k + 2 * Real.pi * |ξ| / k =
        1 + 4 * Real.pi * |ξ| / k := by
      field_simp; ring
    have h2 : 4 * Real.pi * |ξ| / k ≤ 4 * Real.pi * K / k :=
      div_le_div_of_nonneg_right (by nlinarith) hk.le
    rw [e1, hA]; linarith
  have hwle : ‖spectralPoint2D k ξ‖ ≤ A := by
    rw [spectralPoint2D]
    refine (norm_add_le _ _).trans ?_
    rw [hs]; linarith
  have hwinvle : ‖spectralPoint2D k ξ‖⁻¹ ≤ A := by
    rw [← norm_inv, ← hinv]
    refine (norm_sub_le _ _).trans ?_
    rw [hs]; linarith
  have hwpos : 0 < ‖spectralPoint2D k ξ‖ := norm_pos_iff.mpr hw
  rw [im_spectralAngle2D, abs_neg, abs_le]
  constructor
  · have := Real.log_le_log (inv_pos.mpr hwpos) hwinvle
    rw [Real.log_inv] at this
    linarith
  · exact Real.log_le_log hwpos hwle

/-- **Identification:** `ŝ(ξ) = g(θ(ξ))`. -/
theorem spectralFactor2D_eq_angleTransform2D {k : ℝ} (hk : 0 < k) (s : R2 → ℂ) (ξ : ℝ) :
    spectralFactor2D k s ξ = angleTransform2D k s (spectralAngle2D k ξ) := by
  have hk0 : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  unfold spectralFactor2D angleTransform2D
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [sin_spectralAngle2D hk, cos_spectralAngle2D hk, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ### The low-frequency bound -/

/-- **Spectral factor from noisy far-field data on `S¹`.** Let `k > 0`, `s ∈ L¹(ℝ²)` vanish
outside `B_R`, and `|∫ s(y) e^{-ik⟨y, ω⟩} dy| ≤ ε` at every unit `ω ∈ ℝ²`. Then for `|ξ| ≤ K`,
`L = log(1 + 4πK/k) ≤ τ`, `0 < τ`: `|ŝ(ξ)| ≤ ε ^ (1 - L/τ) (‖s‖₁ e^{2kRe^τ}) ^ (L/τ)`. -/
theorem norm_spectralFactor2D_le_of_farField {k : ℝ} (hk : 0 < k) {R : ℝ} {s : R2 → ℂ}
    (hs : Integrable s) (hsupp : ∀ y : R2, R < ‖y‖ → s y = 0) {ε : ℝ}
    (hdata : ∀ ω : R2, ‖ω‖ = 1 →
      ‖∫ y : R2, s y * Complex.exp (-(Complex.I * (k : ℂ) * ((⟪y, ω⟫ : ℝ) : ℂ)))‖ ≤ ε)
    {K τ : ℝ} (hτ : 0 < τ) (hKτ : Real.log (1 + 4 * Real.pi * K / k) ≤ τ) {ξ : ℝ}
    (hξ : |ξ| ≤ K) :
    ‖spectralFactor2D k s ξ‖ ≤
      ε ^ (1 - Real.log (1 + 4 * Real.pi * K / k) / τ) *
        ((∫ y : R2, ‖s y‖) * Real.exp (2 * k * R * Real.exp τ)) ^
          (Real.log (1 + 4 * Real.pi * K / k) / τ) := by
  set M := (∫ y : R2, ‖s y‖) * Real.exp (2 * k * R * Real.exp τ) with hM
  set L := Real.log (1 + 4 * Real.pi * K / k) with hL
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (norm_angleTransform2D_ofReal_le k hdata 0)
  set ε' := min ε M with hε'
  have hM0 : 0 ≤ M := by
    rw [hM]; exact mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (Real.exp_pos _).le
  have hε'0 : 0 ≤ ε' := le_min hε0 hM0
  have hstrip : ∀ t : ℂ, |t.im| ≤ τ → ‖angleTransform2D k s t‖ ≤ M :=
    fun t ht => norm_angleTransform2D_le hk.le hs hsupp ht
  have hreal : ∀ x : ℝ, ‖angleTransform2D k s x‖ ≤ ε' := fun x =>
    le_min (norm_angleTransform2D_ofReal_le k hdata x) (hstrip x (by simp [hτ.le]))
  have himθ := abs_im_spectralAngle2D_le hk hξ
  have h3 := QuantitativeFarFieldContinuation3D.norm_le_of_real_line_of_strip
    (differentiable_angleTransform2D hk.le hs hsupp) hτ hreal hstrip (himθ.trans hKτ)
  rw [spectralFactor2D_eq_angleTransform2D hk s ξ]
  refine h3.trans ?_
  refine (HelmholtzSpectralFactorFarField.rpow_interp_mono hε'0 (min_le_right _ _)
    (div_nonneg (abs_nonneg _) hτ.le) (div_le_div_of_nonneg_right himθ hτ.le)
    ((div_le_one hτ).mpr hKτ)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hM0 _)
  exact Real.rpow_le_rpow hε'0 (min_le_left _ _) (by
    have := (div_le_one hτ).mpr hKτ; linarith)

/-- **Near field from noisy far-field data on `S¹`.** With `s` as in
`norm_spectralFactor2D_le_of_farField`, `0 < R`, and a point `x` with `x₁ ≥ R + d`, `d > 0`,
every `K ≥ k/π` and `τ ≥ L = log(1 + 4πK/k)`, `τ > 0`:
`|u(x)| ≤ E ∫ B_d + e^{-π d K/2} ‖s‖₁ ∫ B_{d/2}`, `E = ε ^ (1 - L/τ) (‖s‖₁ e^{2kRe^τ}) ^ (L/τ)`,
`u = volumePotential2D k s`, `B_d = helmholtzBound2D k d`. -/
theorem norm_volumePotential2D_le_of_farField {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R)
    {s : R2 → ℂ} (hs : Integrable s) (hsupp : ∀ y : R2, R < ‖y‖ → s y = 0) {ε : ℝ}
    (hdata : ∀ ω : R2, ‖ω‖ = 1 →
      ‖∫ y : R2, s y * Complex.exp (-(Complex.I * (k : ℂ) * ((⟪y, ω⟫ : ℝ) : ℂ)))‖ ≤ ε)
    {d : ℝ} (hd : 0 < d) {x : R2} (hx : R + d ≤ x 1) {K τ : ℝ} (hK : k / Real.pi ≤ K)
    (hτ : 0 < τ) (hKτ : Real.log (1 + 4 * Real.pi * K / k) ≤ τ) :
    ‖volumePotential2D k s x‖ ≤
      ε ^ (1 - Real.log (1 + 4 * Real.pi * K / k) / τ) *
          ((∫ y : R2, ‖s y‖) * Real.exp (2 * k * R * Real.exp τ)) ^
            (Real.log (1 + 4 * Real.pi * K / k) / τ) *
          (∫ ξ : ℝ, helmholtzBound2D k d ξ) +
        Real.exp (-(Real.pi * d * K / 2)) * (∫ y : R2, ‖s y‖) *
          ∫ ξ : ℝ, helmholtzBound2D k (d / 2) ξ := by
  have hsupp1 : ∀ y : R2, R < y 1 → s y = 0 := fun y hy =>
    hsupp y (lt_of_lt_of_le hy ((le_abs_self _).trans (abs_le_norm_one y)))
  exact norm_volumePotential2D_le hk hs hR.le hd hsupp1 hx hK
    (fun ξ hξ => norm_spectralFactor2D_le_of_farField hk hs hsupp hdata hτ hKτ hξ)

/-! ### Reflection of a point onto the `x₁` axis -/

/-- The unit vector `e₁ = (0, 1)`. -/
def e1 : R2 := EuclideanSpace.single 1 1

/-- The reflection of `ℝ²` that maps `x` to `|x| e₁`. -/
def toAxis2D (x : R2) : R2 ≃ₗᵢ[ℝ] R2 := Submodule.reflection (ℝ ∙ (x - ‖x‖ • e1))ᗮ

theorem toAxis2D_apply_self (x : R2) : toAxis2D x x = ‖x‖ • e1 :=
  Submodule.reflection_sub (by simp [e1, norm_smul])

theorem toAxis2D_apply_self_one (x : R2) : toAxis2D x x 1 = ‖x‖ := by
  rw [toAxis2D_apply_self]; simp [e1]

theorem toAxis2D_toAxis2D (x y : R2) : toAxis2D x (toAxis2D x y) = y :=
  Submodule.reflection_reflection _ _

theorem inner_toAxis2D (x y ω : R2) : ⟪toAxis2D x y, ω⟫ = ⟪y, toAxis2D x ω⟫ := by
  conv_lhs => rw [← toAxis2D_toAxis2D x ω]
  exact LinearIsometryEquiv.inner_map_map _ _ _

theorem norm_toAxis2D (x y : R2) : ‖toAxis2D x y‖ = ‖y‖ := LinearIsometryEquiv.norm_map _ _

theorem measurePreserving_toAxis2D (x : R2) : MeasurePreserving (toAxis2D x) :=
  LinearIsometryEquiv.measurePreserving _

theorem measurableEmbedding_toAxis2D (x : R2) : MeasurableEmbedding (toAxis2D x) :=
  (toAxis2D x).toHomeomorph.measurableEmbedding

theorem integral_comp_toAxis2D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : R2)
    (g : R2 → E) : ∫ z : R2, g (toAxis2D x z) = ∫ y : R2, g y :=
  (measurePreserving_toAxis2D x).integral_comp (measurableEmbedding_toAxis2D x) g

/-- The volume potential at `x` equals the potential of the reflected source at `|x| e₁`. -/
theorem volumePotential2D_toAxis2D (k : ℝ) (s : R2 → ℂ) (x : R2) :
    volumePotential2D k s x =
      volumePotential2D k (fun z => s (toAxis2D x z)) (toAxis2D x x) := by
  unfold volumePotential2D
  rw [← integral_comp_toAxis2D x (fun y => green2D k (x - y) * s y)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  have h : ‖x - toAxis2D x z‖ = ‖toAxis2D x x - z‖ := by
    rw [← norm_toAxis2D x (x - toAxis2D x z), map_sub, toAxis2D_toAxis2D]
  unfold green2D
  rw [h]

/-- **Near field at every point outside `B_{R+d}` from noisy far-field data on `S¹`.** Let
`k > 0`, `s ∈ L¹(ℝ²)` vanish outside `B_R`, `|∫ s(y) e^{-ik⟨y, ω⟩} dy| ≤ ε` for all unit
`ω ∈ ℝ²`. Then for `|x| ≥ R + d`, `d > 0`, `K ≥ k/π`, `0 < τ`, `L = log(1 + 4πK/k) ≤ τ`:
`|u(x)| ≤ ε ^ (1 - L/τ) (‖s‖₁ e^{2kRe^τ}) ^ (L/τ) ∫ B_d + e^{-π d K/2} ‖s‖₁ ∫ B_{d/2}`. -/
theorem norm_volumePotential2D_le_of_farField_of_norm {k : ℝ} (hk : 0 < k) {R : ℝ}
    (hR : 0 < R) {s : R2 → ℂ} (hs : Integrable s) (hsupp : ∀ y : R2, R < ‖y‖ → s y = 0)
    {ε : ℝ}
    (hdata : ∀ ω : R2, ‖ω‖ = 1 →
      ‖∫ y : R2, s y * Complex.exp (-(Complex.I * (k : ℂ) * ((⟪y, ω⟫ : ℝ) : ℂ)))‖ ≤ ε)
    {d : ℝ} (hd : 0 < d) {x : R2} (hx : R + d ≤ ‖x‖) {K τ : ℝ} (hK : k / Real.pi ≤ K)
    (hτ : 0 < τ) (hKτ : Real.log (1 + 4 * Real.pi * K / k) ≤ τ) :
    ‖volumePotential2D k s x‖ ≤
      ε ^ (1 - Real.log (1 + 4 * Real.pi * K / k) / τ) *
          ((∫ y : R2, ‖s y‖) * Real.exp (2 * k * R * Real.exp τ)) ^
            (Real.log (1 + 4 * Real.pi * K / k) / τ) *
          (∫ ξ : ℝ, helmholtzBound2D k d ξ) +
        Real.exp (-(Real.pi * d * K / 2)) * (∫ y : R2, ‖s y‖) *
          ∫ ξ : ℝ, helmholtzBound2D k (d / 2) ξ := by
  have hsQ : Integrable (fun z => s (toAxis2D x z)) :=
    ((measurePreserving_toAxis2D x).integrable_comp_emb (measurableEmbedding_toAxis2D x)).mpr hs
  have hsuppQ : ∀ z : R2, R < ‖z‖ → s (toAxis2D x z) = 0 := fun z hz =>
    hsupp _ (by rw [norm_toAxis2D]; exact hz)
  have hdataQ : ∀ ω : R2, ‖ω‖ = 1 →
      ‖∫ z : R2, s (toAxis2D x z) *
        Complex.exp (-(Complex.I * (k : ℂ) * ((⟪z, ω⟫ : ℝ) : ℂ)))‖ ≤ ε := by
    intro ω hω
    have h := hdata (toAxis2D x ω) (by rw [norm_toAxis2D]; exact hω)
    rw [← integral_comp_toAxis2D x]
    refine le_of_eq_of_le ?_ h
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [toAxis2D_toAxis2D, inner_toAxis2D]
  have hL1 : (∫ z : R2, ‖s (toAxis2D x z)‖) = ∫ y : R2, ‖s y‖ :=
    integral_comp_toAxis2D x (fun y => ‖s y‖)
  rw [volumePotential2D_toAxis2D, ← hL1]
  exact norm_volumePotential2D_le_of_farField hk hR hsQ hsuppQ hdataQ hd
    (by rw [toAxis2D_apply_self_one]; exact hx) hK hτ hKτ

end MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField2D
