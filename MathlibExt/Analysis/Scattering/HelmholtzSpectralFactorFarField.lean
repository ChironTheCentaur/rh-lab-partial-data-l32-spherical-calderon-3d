/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HelmholtzVolumeNearFieldBound
public import MathlibExt.Analysis.Scattering.QuantitativeFarFieldContinuation3D

/-!
# The spectral factor of a volume source from its noisy far field

Rung R2c-2b of the far-to-near-field estimate in the noisy diffraction tomography line. Rung R2c-2a
(`HelmholtzVolumeNearFieldBound`) bounds a volume potential `W = G_k * f` above the support of `f`
once the spectral factor

  `f̂(ξ) = ∫ f(y) e^{-2πi⟨ξ, y'⟩} e^{y₃ t(ξ)} dy`,   `t(ξ)² = 4π²|ξ|² - k²`,

is at most `E` on a disc `|ξ| ≤ K`. Here `E` is produced from the far-field data
`|∫ f(y) e^{-ik⟨y, ω⟩} dy| ≤ ε` on the unit sphere.

Write `ξ = r e` with `|e| = 1`. Along the plane of `e` and the vertical axis, the entire function

  `g_e(θ) = ∫ f(y) e^{-ik(sin θ ⟨e, y'⟩ + cos θ y₃)} dy`

is the far field at the real unit direction `(sin θ e, cos θ)` for real `θ`, so `|g_e| ≤ ε` on the
real line; on the strip `|Im θ| ≤ τ` it is at most `‖f‖₁ e^{2kRe^τ}` when `f` is supported in the
ball `B_R`. The spectral factor is `f̂(ξ) = g_e(θ(ξ))` at the complex angle
`θ(ξ) = -i log(i t/k + i 2πr/k)`: `sin θ(ξ) = 2πr/k`, `cos θ(ξ) = i t/k`. On the propagating disc
`2πr ≤ k` this angle is real (the far field itself); on the evanescent band it has
`|Im θ(ξ)| ≤ log(1 + 4πK/k)`. Hadamard three lines (`norm_le_of_real_line_of_strip`, rung R2a)
then gives

  `|f̂(ξ)| ≤ ε ^ (1 - L/τ) (‖f‖₁ e^{2kRe^τ}) ^ (L/τ)`,   `L = log(1 + 4πK/k) ≤ τ`.

No chart of the complex sphere is needed: one angle variable suffices.

## Main results

* `spectralFactor_eq_angleTransform`: `f̂(ξ) = g_e(θ(ξ))` for `ξ = |ξ| e`.
* `abs_im_spectralAngle_le`: `|Im θ(ξ)| ≤ log(1 + 4πK/k)` for `|ξ| ≤ K`.
* `norm_spectralFactor_le_of_farField`: the bound above (rung R2c-2b).
* `norm_integral_helmholtzGreen3D_mul_le_of_farField`: combined with rung R2c-2a, the near-field
  bound for `W(x)` at height `x₃ ≥ R + d` from far-field data alone.
* `norm_integral_helmholtzGreen3D_mul_le_of_farField_of_norm`: the same bound at every point
  `|x| ≥ R + d`, by the reflection `toAxis x` that maps `x` to `|x| e₃` (first half of R2c-2c; the
  far-field data, the support and `‖f‖₁` are invariant under it).
* `norm_integral_helmholtzGreen3D_farFieldSource_le`: the physical form for two contrasts,
  `f = 1_X (η₁ u₁ - η₂ u₂)`, far fields `farFieldAmplitude3D` within `ε` on `S²`: `ε` becomes
  `4πε/k²`.

## Not in this file

Gradients of the potential (second half of R2c-2c).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal
open MathlibExt.Analysis.Scattering.YukawaAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzVolumeNearFieldBound
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D
open MathlibExt.Analysis.Scattering.QuantitativeFarFieldContinuation3D

/-! ### Coordinates -/

/-- The point `(v, c) ∈ ℝ³` with horizontal part `v ∈ ℝ²` and height `c`. -/
def lift3 (v : R2) (c : ℝ) : R3 := !₂[v 0, v 1, c]

theorem inner_lift3 (y : R3) (v : R2) (c : ℝ) :
    ⟪y, lift3 v c⟫ = ⟪v, horiz y⟫ + y 2 * c := by
  simp [lift3, horiz, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  ring

theorem horiz_lift3 (v : R2) (c : ℝ) : horiz (lift3 v c) = v := by
  ext i; fin_cases i <;> simp [lift3, horiz]

theorem lift3_two (v : R2) (c : ℝ) : lift3 v c 2 = c := by
  simp [lift3]

theorem norm_lift3_sq (v : R2) (c : ℝ) : ‖lift3 v c‖ ^ 2 = ‖v‖ ^ 2 + c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_lift3, horiz_lift3, lift3_two,
    real_inner_self_eq_norm_sq]
  ring

theorem norm_horiz_le (y : R3) : ‖horiz y‖ ≤ ‖y‖ := by
  rw [norm_eq_dist3, dist3]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (y 2)])

theorem abs_two_le (y : R3) : |y 2| ≤ ‖y‖ := by
  rw [norm_eq_dist3, dist3]
  exact Real.abs_le_sqrt (by nlinarith [sq_nonneg ‖horiz y‖])

/-- Every `ξ ∈ ℝ²` is `|ξ| e` for a unit vector `e`. -/
theorem exists_unit_smul (ξ : R2) : ∃ e : R2, ‖e‖ = 1 ∧ ξ = ‖ξ‖ • e := by
  by_cases h : ξ = 0
  · refine ⟨EuclideanSpace.single 0 1, by simp, by simp [h]⟩
  · have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.mpr h
    refine ⟨‖ξ‖⁻¹ • ξ, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

/-! ### The angle transform -/

/-- The far field along the plane of a horizontal direction `e` and the vertical axis,
continued to complex angles: `g_e(θ) = ∫ f(y) e^{-ik(sin θ ⟨e, y'⟩ + cos θ y₃)} dy`. -/
def angleTransform (k : ℝ) (f : R3 → ℂ) (e : R2) (θ : ℂ) : ℂ :=
  ∫ y : R3, f y * Complex.exp (-Complex.I * (k : ℂ) *
    (Complex.sin θ * ((⟪e, horiz y⟫ : ℝ) : ℂ) + Complex.cos θ * ((y 2 : ℝ) : ℂ)))

/-- At a real angle the angle transform is the far field at the unit direction
`(sin θ e, cos θ)`. -/
theorem angleTransform_ofReal (k : ℝ) (f : R3 → ℂ) (e : R2) (x : ℝ) :
    angleTransform k f e x = ∫ y : R3, f y *
      Complex.exp (-(Complex.I * (k : ℂ) *
        ((⟪y, lift3 (Real.sin x • e) (Real.cos x)⟫ : ℝ) : ℂ))) := by
  unfold angleTransform
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [inner_lift3, inner_smul_left]
  push_cast
  simp only [RCLike.conj_to_real, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  ring_nf

theorem norm_lift3_sin_cos {e : R2} (he : ‖e‖ = 1) (x : ℝ) :
    ‖lift3 (Real.sin x • e) (Real.cos x)‖ = 1 := by
  have h := norm_lift3_sq (Real.sin x • e) (Real.cos x)
  rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, Real.sin_sq_add_cos_sq] at h
  nlinarith [norm_nonneg (lift3 (Real.sin x • e) (Real.cos x))]

/-- The angle transform is entire. -/
theorem differentiable_angleTransform (k : ℝ) {R : ℝ} (hR : 0 < R) {f : R3 → ℂ}
    (hf : Integrable f) (hsupp : ∀ y : R3, R < ‖y‖ → f y = 0) (e : R2) :
    Differentiable ℂ (angleTransform k f e) := by
  set b := EuclideanSpace.basisFun (Fin 3) ℝ
  set γ : Fin 3 → ℂ → ℂ := ![fun t => Complex.sin t * ((e 0 : ℝ) : ℂ),
    fun t => Complex.sin t * ((e 1 : ℝ) : ℂ), fun t => Complex.cos t] with hγ
  have hγd : ∀ j : Fin 3, Differentiable ℂ (γ j) := by
    intro j; fin_cases j <;> simp [hγ]
  have h := differentiable_complexAngleIntegral k measurableSet_closedBall hR subset_rfl
    (w := f) hf.integrableOn b γ hγd
  convert h using 1
  funext t
  unfold angleTransform
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : R3) R)]
  · refine setIntegral_congr_fun measurableSet_closedBall fun y _ => ?_
    simp only
    rw [evalR_complexVecOfCoords, Fin.sum_univ_three, mul_comm (f y)]
    congr 2
    simp only [b, hγ, horiz, PiLp.inner_apply, Fin.sum_univ_two, EuclideanSpace.basisFun_apply,
      neg_mul, Fin.isValue, Matrix.cons_val_zero, RCLike.inner_apply, Real.ringHom_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_add, Complex.ofReal_mul,
      Matrix.cons_val', PiLp.single_apply, MonoidWithZeroHom.map_ite_one_zero, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.cons_val, neg_inj,
      mul_eq_mul_left_iff, add_left_inj, mul_eq_zero, Complex.I_ne_zero, Complex.ofReal_eq_zero,
      false_or]
    exact Or.inl (by ring)
  · intro y hy
    rw [mem_closedBall, dist_zero_right, not_le] at hy
    rw [hsupp y hy, zero_mul]

/-- On the real line the angle transform is bounded by the far-field data. -/
theorem norm_angleTransform_ofReal_le (k : ℝ) {f : R3 → ℂ} {ε : ℝ}
    (hdata : ∀ ω : R3, ‖ω‖ = 1 →
      ‖∫ y : R3, f y * Complex.exp (-(Complex.I * (k : ℂ) * ((⟪y, ω⟫ : ℝ) : ℂ)))‖ ≤ ε)
    {e : R2} (he : ‖e‖ = 1) (x : ℝ) :
    ‖angleTransform k f e x‖ ≤ ε := by
  rw [angleTransform_ofReal]
  exact hdata _ (norm_lift3_sin_cos he x)

/-- Paley–Wiener bound on the strip `|Im θ| ≤ τ`: `|g_e(θ)| ≤ ‖f‖₁ e^{2kRe^τ}`. -/
theorem norm_angleTransform_le {k : ℝ} (hk : 0 ≤ k) {R : ℝ} {f : R3 → ℂ} (hf : Integrable f)
    (hsupp : ∀ y : R3, R < ‖y‖ → f y = 0) {e : R2} (he : ‖e‖ = 1) {τ : ℝ} {t : ℂ}
    (ht : |t.im| ≤ τ) :
    ‖angleTransform k f e t‖ ≤
      (∫ y : R3, ‖f y‖) * Real.exp (2 * k * R * Real.exp τ) := by
  unfold angleTransform
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hf.norm.mul_const _) (Eventually.of_forall fun y => ?_)
  rw [norm_mul]
  by_cases hy : f y = 0
  · rw [hy, norm_zero, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hyR : ‖y‖ ≤ R := by
    by_contra h; exact hy (hsupp y (lt_of_not_ge h))
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hre : (-Complex.I * (k : ℂ) * (Complex.sin t * ((⟪e, horiz y⟫ : ℝ) : ℂ) +
      Complex.cos t * ((y 2 : ℝ) : ℂ))).re =
      k * ((Complex.sin t).im * ⟪e, horiz y⟫ + (Complex.cos t).im * y 2) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]
  have ha : |⟪e, horiz y⟫| ≤ R :=
    (abs_real_inner_le_norm _ _).trans (by rw [he, one_mul]; exact (norm_horiz_le y).trans hyR)
  have hb : |y 2| ≤ R := (abs_two_le y).trans hyR
  have hs : |(Complex.sin t).im| ≤ Real.exp τ :=
    (Complex.abs_im_le_norm _).trans ((norm_csin_le_exp_abs_im t).trans (Real.exp_le_exp.mpr ht))
  have hc : |(Complex.cos t).im| ≤ Real.exp τ :=
    (Complex.abs_im_le_norm _).trans ((norm_ccos_le_exp_abs_im t).trans (Real.exp_le_exp.mpr ht))
  have h1 : (Complex.sin t).im * ⟪e, horiz y⟫ ≤ Real.exp τ * R := by
    calc _ ≤ |(Complex.sin t).im * ⟪e, horiz y⟫| := le_abs_self _
      _ = |(Complex.sin t).im| * |⟪e, horiz y⟫| := abs_mul _ _
      _ ≤ Real.exp τ * R := mul_le_mul hs ha (abs_nonneg _) (Real.exp_pos _).le
  have h2 : (Complex.cos t).im * y 2 ≤ Real.exp τ * R := by
    calc _ ≤ |(Complex.cos t).im * y 2| := le_abs_self _
      _ = |(Complex.cos t).im| * |y 2| := abs_mul _ _
      _ ≤ Real.exp τ * R := mul_le_mul hc hb (abs_nonneg _) (Real.exp_pos _).le
  nlinarith

/-! ### The spectral angle -/

/-- The complex point `w(ξ) = i t(ξ)/k + i 2π|ξ|/k = e^{iθ(ξ)}`. -/
def spectralPoint (k : ℝ) (ξ : R2) : ℂ :=
  Complex.I * rate0 k ξ / (k : ℂ) + Complex.I * ((2 * Real.pi * ‖ξ‖ / k : ℝ) : ℂ)

/-- The complex angle `θ(ξ) = -i log w(ξ)`, with `sin θ(ξ) = 2π|ξ|/k`, `cos θ(ξ) = i t(ξ)/k`. -/
def spectralAngle (k : ℝ) (ξ : R2) : ℂ :=
  -Complex.I * Complex.log (spectralPoint k ξ)

theorem cos_sq_add_sin_sq_spectral {k : ℝ} (hk : 0 < k) (ξ : R2) :
    (Complex.I * rate0 k ξ / (k : ℂ)) ^ 2 + ((2 * Real.pi * ‖ξ‖ / k : ℝ) : ℂ) ^ 2 = 1 := by
  have hk0 : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  rw [div_pow, mul_pow, Complex.I_sq, rate0_sq]
  push_cast
  field_simp
  ring

theorem spectralPoint_mul_conj {k : ℝ} (hk : 0 < k) (ξ : R2) :
    spectralPoint k ξ * (Complex.I * rate0 k ξ / (k : ℂ) -
      Complex.I * ((2 * Real.pi * ‖ξ‖ / k : ℝ) : ℂ)) = 1 := by
  rw [← cos_sq_add_sin_sq_spectral hk ξ, spectralPoint]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem spectralPoint_ne_zero {k : ℝ} (hk : 0 < k) (ξ : R2) : spectralPoint k ξ ≠ 0 := by
  intro h
  have := spectralPoint_mul_conj hk ξ
  rw [h, zero_mul] at this
  exact zero_ne_one this

theorem cos_spectralAngle {k : ℝ} (hk : 0 < k) (ξ : R2) :
    Complex.cos (spectralAngle k ξ) = Complex.I * rate0 k ξ / (k : ℂ) := by
  have hw := spectralPoint_ne_zero hk ξ
  have hinv := eq_inv_of_mul_eq_one_right (spectralPoint_mul_conj hk ξ)
  have h1 : spectralAngle k ξ * Complex.I = Complex.log (spectralPoint k ξ) := by
    rw [spectralAngle]; ring_nf; rw [Complex.I_sq]; ring
  rw [Complex.cos, h1, neg_mul, h1, Complex.exp_neg, Complex.exp_log hw, ← hinv, spectralPoint]
  ring

theorem sin_spectralAngle {k : ℝ} (hk : 0 < k) (ξ : R2) :
    Complex.sin (spectralAngle k ξ) = ((2 * Real.pi * ‖ξ‖ / k : ℝ) : ℂ) := by
  have hw := spectralPoint_ne_zero hk ξ
  have hinv := eq_inv_of_mul_eq_one_right (spectralPoint_mul_conj hk ξ)
  have h1 : spectralAngle k ξ * Complex.I = Complex.log (spectralPoint k ξ) := by
    rw [spectralAngle]; ring_nf; rw [Complex.I_sq]; ring
  rw [Complex.sin, h1, neg_mul, h1, Complex.exp_neg, Complex.exp_log hw, ← hinv, spectralPoint]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem im_spectralAngle (k : ℝ) (ξ : R2) :
    (spectralAngle k ξ).im = -Real.log ‖spectralPoint k ξ‖ := by
  simp [spectralAngle, Complex.log_re]

/-- On the disc `|ξ| ≤ K` the spectral angle stays in the strip `|Im θ| ≤ log(1 + 4πK/k)`. -/
theorem abs_im_spectralAngle_le {k : ℝ} (hk : 0 < k) {ξ : R2} {K : ℝ} (hξ : ‖ξ‖ ≤ K) :
    |(spectralAngle k ξ).im| ≤ Real.log (1 + 4 * Real.pi * K / k) := by
  have hπ := Real.pi_pos
  have hw := spectralPoint_ne_zero hk ξ
  have hinv := eq_inv_of_mul_eq_one_right (spectralPoint_mul_conj hk ξ)
  have hk0 : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  -- both `w` and `w⁻¹` have modulus at most `A`
  set A := 1 + 4 * Real.pi * K / k with hA
  have hc : ‖Complex.I * rate0 k ξ / (k : ℂ)‖ ≤ (2 * Real.pi * ‖ξ‖ + k) / k := by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hk, norm_rate0]
    refine div_le_div_of_nonneg_right ?_ hk.le
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.pi * ‖ξ‖ + k)]
    refine Real.sqrt_le_sqrt ?_
    have hr := norm_nonneg ξ
    have h4 : 0 ≤ Real.pi * ‖ξ‖ * k := by positivity
    rw [abs_le]; constructor <;> nlinarith
  have hs : ‖Complex.I * ((2 * Real.pi * ‖ξ‖ / k : ℝ) : ℂ)‖ = 2 * Real.pi * ‖ξ‖ / k := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  have hsum : (2 * Real.pi * ‖ξ‖ + k) / k + 2 * Real.pi * ‖ξ‖ / k ≤ A := by
    have e1 : (2 * Real.pi * ‖ξ‖ + k) / k + 2 * Real.pi * ‖ξ‖ / k =
        1 + 4 * Real.pi * ‖ξ‖ / k := by
      field_simp; ring
    have h2 : 4 * Real.pi * ‖ξ‖ / k ≤ 4 * Real.pi * K / k :=
      div_le_div_of_nonneg_right (by nlinarith) hk.le
    rw [e1, hA]; linarith
  have hwle : ‖spectralPoint k ξ‖ ≤ A := by
    rw [spectralPoint]
    refine (norm_add_le _ _).trans ?_
    rw [hs]; linarith
  have hwinvle : ‖spectralPoint k ξ‖⁻¹ ≤ A := by
    rw [← norm_inv, ← hinv]
    refine (norm_sub_le _ _).trans ?_
    rw [hs]; linarith
  have hwpos : 0 < ‖spectralPoint k ξ‖ := norm_pos_iff.mpr hw
  rw [im_spectralAngle, abs_neg, abs_le]
  constructor
  · have := Real.log_le_log (inv_pos.mpr hwpos) hwinvle
    rw [Real.log_inv] at this
    linarith
  · exact Real.log_le_log hwpos hwle

/-- **Identification:** `f̂(ξ) = g_e(θ(ξ))` for `ξ = |ξ| e`. -/
theorem spectralFactor_eq_angleTransform {k : ℝ} (hk : 0 < k) (f : R3 → ℂ) {ξ e : R2}
    (he : ξ = ‖ξ‖ • e) :
    spectralFactor k f ξ = angleTransform k f e (spectralAngle k ξ) := by
  have hk0 : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  unfold spectralFactor angleTransform
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [sin_spectralAngle hk, cos_spectralAngle hk, mul_assoc, ← Complex.exp_add]
  congr 2
  have hin : ⟪ξ, horiz y⟫ = ‖ξ‖ * ⟪e, horiz y⟫ := by
    conv_lhs => rw [he]
    rw [real_inner_smul_left]
  rw [hin]
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ### The low-frequency bound -/

/-- `x^(1-a) M^a` increases with `a ∈ [0, 1]` when `0 ≤ x ≤ M`. -/
theorem rpow_interp_mono {x M a b : ℝ} (hx : 0 ≤ x) (hxM : x ≤ M) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) : x ^ (1 - a) * M ^ a ≤ x ^ (1 - b) * M ^ b := by
  have hM : 0 ≤ M := hx.trans hxM
  have e1 : x ^ (1 - a) = x ^ (1 - b) * x ^ (b - a) := by
    rw [← Real.rpow_add_of_nonneg hx (by linarith) (by linarith)]; ring_nf
  have e2 : M ^ b = M ^ (b - a) * M ^ a := by
    rw [← Real.rpow_add_of_nonneg hM (by linarith) ha]; ring_nf
  rw [e1, e2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hx _)
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx hxM (by linarith))
    (Real.rpow_nonneg hM _)

/-- **Spectral factor from noisy far-field data.** Let `k > 0`, `f ∈ L¹(ℝ³)` vanish outside the
ball `B_R`, and `|∫ f(y) e^{-ik⟨y, ω⟩} dy| ≤ ε` at every unit direction `ω`. Then for `|ξ| ≤ K`,
`L = log(1 + 4πK/k) ≤ τ`, `0 < τ`:
`|f̂(ξ)| ≤ ε ^ (1 - L/τ) (‖f‖₁ e^{2kRe^τ}) ^ (L/τ)`. -/
theorem norm_spectralFactor_le_of_farField {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R)
    {f : R3 → ℂ} (hf : Integrable f) (hsupp : ∀ y : R3, R < ‖y‖ → f y = 0) {ε : ℝ}
    (hdata : ∀ ω : R3, ‖ω‖ = 1 →
      ‖∫ y : R3, f y * Complex.exp (-(Complex.I * (k : ℂ) * ((⟪y, ω⟫ : ℝ) : ℂ)))‖ ≤ ε)
    {K τ : ℝ} (hτ : 0 < τ) (hKτ : Real.log (1 + 4 * Real.pi * K / k) ≤ τ) {ξ : R2}
    (hξ : ‖ξ‖ ≤ K) :
    ‖spectralFactor k f ξ‖ ≤
      ε ^ (1 - Real.log (1 + 4 * Real.pi * K / k) / τ) *
        ((∫ y : R3, ‖f y‖) * Real.exp (2 * k * R * Real.exp τ)) ^
          (Real.log (1 + 4 * Real.pi * K / k) / τ) := by
  obtain ⟨e, he1, he⟩ := exists_unit_smul ξ
  set M := (∫ y : R3, ‖f y‖) * Real.exp (2 * k * R * Real.exp τ) with hM
  set L := Real.log (1 + 4 * Real.pi * K / k) with hL
  have hK0 : 0 ≤ K := (norm_nonneg ξ).trans hξ
  have hA1 : 1 ≤ 1 + 4 * Real.pi * K / k := by
    have : 0 ≤ 4 * Real.pi * K / k := by have := Real.pi_pos; positivity
    linarith
  have hL0 : 0 ≤ L := Real.log_nonneg hA1
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans
    (norm_angleTransform_ofReal_le k hdata he1 0)
  set ε' := min ε M with hε'
  have hM0 : 0 ≤ M := by
    rw [hM]; exact mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (Real.exp_pos _).le
  have hε'0 : 0 ≤ ε' := le_min hε0 hM0
  have hstrip : ∀ t : ℂ, |t.im| ≤ τ → ‖angleTransform k f e t‖ ≤ M :=
    fun t ht => norm_angleTransform_le hk.le hf hsupp he1 ht
  have hreal : ∀ x : ℝ, ‖angleTransform k f e x‖ ≤ ε' := fun x =>
    le_min (norm_angleTransform_ofReal_le k hdata he1 x)
      (hstrip x (by simp [hτ.le]))
  have himθ := abs_im_spectralAngle_le hk hξ
  have h3 := norm_le_of_real_line_of_strip (differentiable_angleTransform k hR hf hsupp e) hτ
    hreal hstrip (himθ.trans hKτ)
  rw [spectralFactor_eq_angleTransform hk f he]
  refine h3.trans ?_
  refine (rpow_interp_mono hε'0 (min_le_right _ _) (div_nonneg (abs_nonneg _) hτ.le)
    (div_le_div_of_nonneg_right himθ hτ.le) ((div_le_one hτ).mpr hKτ)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hM0 _)
  exact Real.rpow_le_rpow hε'0 (min_le_left _ _) (by
    have := (div_le_one hτ).mpr hKτ; linarith)

/-- **Near field from noisy far-field data.** With `f` as in
`norm_spectralFactor_le_of_farField` and a point `x` at height `x₃ ≥ R + d`, `d > 0`, every
`K ≥ k/π` and `τ ≥ L = log(1 + 4πK/k)`, `τ > 0`:
`|∫ G_k(x - y) f(y) dy| ≤ E ∫ B_d + e^{-π d K/2} ‖f‖₁ ∫ B_{d/2}`,
`E = ε ^ (1 - L/τ) (‖f‖₁ e^{2kRe^τ}) ^ (L/τ)`. -/
theorem norm_integral_helmholtzGreen3D_mul_le_of_farField {k : ℝ} (hk : 0 < k) {R : ℝ}
    (hR : 0 < R) {f : R3 → ℂ} (hf : Integrable f) (hsupp : ∀ y : R3, R < ‖y‖ → f y = 0) {ε : ℝ}
    (hdata : ∀ ω : R3, ‖ω‖ = 1 →
      ‖∫ y : R3, f y * Complex.exp (-(Complex.I * (k : ℂ) * ((⟪y, ω⟫ : ℝ) : ℂ)))‖ ≤ ε)
    {d : ℝ} (hd : 0 < d) {x : R3} (hx : R + d ≤ x 2) {K τ : ℝ} (hK : k / Real.pi ≤ K)
    (hτ : 0 < τ) (hKτ : Real.log (1 + 4 * Real.pi * K / k) ≤ τ) :
    ‖∫ y : R3, helmholtzGreen3D k (x - y) * f y‖ ≤
      ε ^ (1 - Real.log (1 + 4 * Real.pi * K / k) / τ) *
          ((∫ y : R3, ‖f y‖) * Real.exp (2 * k * R * Real.exp τ)) ^
            (Real.log (1 + 4 * Real.pi * K / k) / τ) *
          (∫ ξ : R2, helmholtzBoundRadial k d ‖ξ‖) +
        Real.exp (-(Real.pi * d * K / 2)) * (∫ y : R3, ‖f y‖) *
          ∫ ξ : R2, helmholtzBoundRadial k (d / 2) ‖ξ‖ := by
  have hsupp3 : ∀ y : R3, R < y 2 → f y = 0 := fun y hy =>
    hsupp y (lt_of_lt_of_le hy ((le_abs_self _).trans (abs_two_le y)))
  exact norm_integral_helmholtzGreen3D_mul_le hk hf hR.le hd hsupp3 hx hK
    (fun ξ hξ => norm_spectralFactor_le_of_farField hk hR hf hsupp hdata hτ hKτ hξ)

/-! ### Rotation of a point onto the vertical axis -/

/-- The vertical unit vector `e₃`. -/
def e3 : R3 := EuclideanSpace.single 2 1

/-- The reflection of `ℝ³` that maps `x` to `|x| e₃`. -/
def toAxis (x : R3) : R3 ≃ₗᵢ[ℝ] R3 := Submodule.reflection (ℝ ∙ (x - ‖x‖ • e3))ᗮ

theorem toAxis_apply_self (x : R3) : toAxis x x = ‖x‖ • e3 :=
  Submodule.reflection_sub (by simp [e3, norm_smul])

theorem toAxis_apply_self_two (x : R3) : toAxis x x 2 = ‖x‖ := by
  rw [toAxis_apply_self]; simp [e3]

theorem toAxis_toAxis (x y : R3) : toAxis x (toAxis x y) = y :=
  Submodule.reflection_reflection _ _

theorem inner_toAxis (x y ω : R3) : ⟪toAxis x y, ω⟫ = ⟪y, toAxis x ω⟫ := by
  conv_lhs => rw [← toAxis_toAxis x ω]
  exact LinearIsometryEquiv.inner_map_map _ _ _

theorem norm_toAxis (x y : R3) : ‖toAxis x y‖ = ‖y‖ := LinearIsometryEquiv.norm_map _ _

theorem measurePreserving_toAxis (x : R3) : MeasurePreserving (toAxis x) :=
  LinearIsometryEquiv.measurePreserving _

theorem measurableEmbedding_toAxis (x : R3) : MeasurableEmbedding (toAxis x) :=
  (toAxis x).toHomeomorph.measurableEmbedding

theorem integral_comp_toAxis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : R3)
    (g : R3 → E) : ∫ z : R3, g (toAxis x z) = ∫ y : R3, g y :=
  (measurePreserving_toAxis x).integral_comp (measurableEmbedding_toAxis x) g

/-- The volume potential at `x` equals the potential of the reflected source at `|x| e₃`. -/
theorem integral_helmholtzGreen3D_mul_toAxis (k : ℝ) (f : R3 → ℂ) (x : R3) :
    ∫ y : R3, helmholtzGreen3D k (x - y) * f y =
      ∫ z : R3, helmholtzGreen3D k (toAxis x x - z) * f (toAxis x z) := by
  rw [← integral_comp_toAxis x (fun y => helmholtzGreen3D k (x - y) * f y)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  have h : ‖x - toAxis x z‖ = ‖toAxis x x - z‖ := by
    rw [← norm_toAxis x (x - toAxis x z), map_sub, toAxis_toAxis]
  unfold helmholtzGreen3D
  rw [h]

/-- **Near field at every point outside `B_{R+d}` from noisy far-field data.** Let `k > 0`,
`f ∈ L¹(ℝ³)` vanish outside `B_R`, `|∫ f(y) e^{-ik⟨y, ω⟩} dy| ≤ ε` for all unit `ω`. Then for
`|x| ≥ R + d`, `d > 0`, `K ≥ k/π`, `0 < τ`, `L = log(1 + 4πK/k) ≤ τ`:
`|∫ G_k(x - y) f(y) dy| ≤ ε ^ (1 - L/τ) (‖f‖₁ e^{2kRe^τ}) ^ (L/τ) ∫ B_d
  + e^{-π d K/2} ‖f‖₁ ∫ B_{d/2}`. -/
theorem norm_integral_helmholtzGreen3D_mul_le_of_farField_of_norm {k : ℝ} (hk : 0 < k) {R : ℝ}
    (hR : 0 < R) {f : R3 → ℂ} (hf : Integrable f) (hsupp : ∀ y : R3, R < ‖y‖ → f y = 0) {ε : ℝ}
    (hdata : ∀ ω : R3, ‖ω‖ = 1 →
      ‖∫ y : R3, f y * Complex.exp (-(Complex.I * (k : ℂ) * ((⟪y, ω⟫ : ℝ) : ℂ)))‖ ≤ ε)
    {d : ℝ} (hd : 0 < d) {x : R3} (hx : R + d ≤ ‖x‖) {K τ : ℝ} (hK : k / Real.pi ≤ K)
    (hτ : 0 < τ) (hKτ : Real.log (1 + 4 * Real.pi * K / k) ≤ τ) :
    ‖∫ y : R3, helmholtzGreen3D k (x - y) * f y‖ ≤
      ε ^ (1 - Real.log (1 + 4 * Real.pi * K / k) / τ) *
          ((∫ y : R3, ‖f y‖) * Real.exp (2 * k * R * Real.exp τ)) ^
            (Real.log (1 + 4 * Real.pi * K / k) / τ) *
          (∫ ξ : R2, helmholtzBoundRadial k d ‖ξ‖) +
        Real.exp (-(Real.pi * d * K / 2)) * (∫ y : R3, ‖f y‖) *
          ∫ ξ : R2, helmholtzBoundRadial k (d / 2) ‖ξ‖ := by
  have hfQ : Integrable (fun z => f (toAxis x z)) :=
    ((measurePreserving_toAxis x).integrable_comp_emb (measurableEmbedding_toAxis x)).mpr hf
  have hsuppQ : ∀ z : R3, R < ‖z‖ → f (toAxis x z) = 0 := fun z hz =>
    hsupp _ (by rw [norm_toAxis]; exact hz)
  have hdataQ : ∀ ω : R3, ‖ω‖ = 1 →
      ‖∫ z : R3, f (toAxis x z) *
        Complex.exp (-(Complex.I * (k : ℂ) * ((⟪z, ω⟫ : ℝ) : ℂ)))‖ ≤ ε := by
    intro ω hω
    have h := hdata (toAxis x ω) (by rw [norm_toAxis]; exact hω)
    rw [← integral_comp_toAxis x]
    refine le_of_eq_of_le ?_ h
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [toAxis_toAxis, inner_toAxis]
  have hL1 : (∫ z : R3, ‖f (toAxis x z)‖) = ∫ y : R3, ‖f y‖ :=
    integral_comp_toAxis x (fun y => ‖f y‖)
  rw [integral_helmholtzGreen3D_mul_toAxis, ← hL1]
  exact norm_integral_helmholtzGreen3D_mul_le_of_farField hk hR hfQ hsuppQ hdataQ hd
    (by rw [toAxis_apply_self_two]; exact hx) hK hτ hKτ

/-! ### Physical far fields of two contrasts -/

theorem integrableOn_mul_lInfR3 {X : Set R3} {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX) (u : LInfR3 X) :
    IntegrableOn (fun y : R3 => (η : L2R 3) y * u y) X := by
  have hfin : ((volume : Measure R3).restrict X) Set.univ < ∞ := by
    rw [Measure.restrict_apply_univ]
    calc volume X ≤ volume (closedBall (0 : R3) R) := measure_mono hXsub
      _ = ENNReal.ofReal (4 * Real.pi / 3 * R ^ 3) := volume_closedBall_R3 0 hR.le
      _ < ∞ := ENNReal.ofReal_lt_top
  have : IsFiniteMeasure ((volume : Measure R3).restrict X) := ⟨hfin⟩
  have hη_int : Integrable (fun y : R3 => ‖((η : L2R 3) : R3 → ℂ) y‖)
      ((volume : Measure R3).restrict X) :=
    (((Lp.memLp (η : L2R 3)).restrict X).norm.mono_exponent
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl
  refine (hη_int.const_mul ‖u‖).mono'
    ((Lp.aestronglyMeasurable (η : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u)) ?_
  filter_upwards [ae_norm_lInfR3_le_self u] with y huy
  rw [norm_mul, mul_comm ‖u‖]
  exact mul_le_mul_of_nonneg_left huy (norm_nonneg _)

/-- The source `1_X (η₁ u₁ - η₂ u₂)` whose far field is the difference of two far fields. -/
def farFieldSource {X : Set R3} {hX : MeasurableSet X} (η₁ η₂ : SupportedL2 X hX)
    (u₁ u₂ : LInfR3 X) : R3 → ℂ :=
  X.indicator fun y => (η₁ : L2R 3) y * u₁ y - (η₂ : L2R 3) y * u₂ y

theorem integrable_farFieldSource {X : Set R3} {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η₁ η₂ : SupportedL2 X hX) (u₁ u₂ : LInfR3 X) :
    Integrable (farFieldSource η₁ η₂ u₁ u₂) :=
  ((integrableOn_mul_lInfR3 hR hXsub η₁ u₁).sub
    (integrableOn_mul_lInfR3 hR hXsub η₂ u₂)).integrable_indicator hX

theorem farFieldSource_eq_zero {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) (η₁ η₂ : SupportedL2 X hX) (u₁ u₂ : LInfR3 X)
    (y : R3) (hy : R < ‖y‖) : farFieldSource η₁ η₂ u₁ u₂ y = 0 := by
  refine Set.indicator_of_notMem (fun hyX => ?_) _
  have := hXsub hyX
  rw [mem_closedBall, dist_zero_right] at this
  linarith

/-- The far-field integral of the source is `4π/k²` times the far-field difference. -/
theorem integral_farFieldSource_mul_exp {k : ℝ} (hk : k ≠ 0) {X : Set R3}
    {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (η₁ η₂ : SupportedL2 X hX) (u₁ u₂ : LInfR3 X) (ω : R3) :
    ∫ y : R3, farFieldSource η₁ η₂ u₁ u₂ y *
        Complex.exp (-(Complex.I * (k : ℂ) * ((⟪y, ω⟫ : ℝ) : ℂ))) =
      ((4 * Real.pi / k ^ 2 : ℝ) : ℂ) *
        (farFieldAmplitude3D k η₁ u₁ ω - farFieldAmplitude3D k η₂ u₂ ω) := by
  have he1 : ∀ y : R3, ‖Complex.exp (-(Complex.I * (k : ℂ) * ((⟪y, ω⟫ : ℝ) : ℂ)))‖ = 1 :=
    fun y => by rw [Complex.norm_exp]; simp
  have hecont : Continuous (fun y : R3 =>
      Complex.exp (-(Complex.I * (k : ℂ) * ((⟪y, ω⟫ : ℝ) : ℂ)))) := by fun_prop
  have hint : ∀ (g : R3 → ℂ), IntegrableOn g X → IntegrableOn (fun y =>
      Complex.exp (-(Complex.I * (k : ℂ) * ((⟪y, ω⟫ : ℝ) : ℂ))) * g y) X := by
    intro g hg
    unfold IntegrableOn at hg ⊢
    exact hg.norm.mono' (hecont.aestronglyMeasurable.restrict.mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun y => by rw [norm_mul, he1, one_mul])
  have h1 := hint _ (integrableOn_mul_lInfR3 hR hXsub η₁ u₁)
  have h2 := hint _ (integrableOn_mul_lInfR3 hR hXsub η₂ u₂)
  have hπ := Real.pi_pos
  unfold farFieldSource farFieldAmplitude3D
  rw [← mul_sub, ← integral_sub h1 h2, ← mul_assoc, ← Complex.ofReal_mul,
    show 4 * Real.pi / k ^ 2 * (k ^ 2 / (4 * Real.pi)) = 1 by field_simp, Complex.ofReal_one,
    one_mul, ← integral_indicator hX]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  by_cases hy : y ∈ X
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; ring
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]

/-- **Near field of two contrasts from their noisy far fields.** `X ⊆ B_R`, far fields of
`(η₁, u₁)` and `(η₂, u₂)` within `ε` on `S²`, `k > 0`. For `|x| ≥ R + d`, `d > 0`, `K ≥ k/π`,
`0 < τ`, `L = log(1 + 4πK/k) ≤ τ`, and `f = 1_X (η₁ u₁ - η₂ u₂)`:
`|∫ G_k(x - y) f(y) dy| ≤ (4πε/k²) ^ (1 - L/τ) (‖f‖₁ e^{2kRe^τ}) ^ (L/τ) ∫ B_d
  + e^{-π d K/2} ‖f‖₁ ∫ B_{d/2}`. -/
theorem norm_integral_helmholtzGreen3D_farFieldSource_le {k : ℝ} (hk : 0 < k) {X : Set R3}
    {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (η₁ η₂ : SupportedL2 X hX) (u₁ u₂ : LInfR3 X) {ε : ℝ}
    (hfar : ∀ ω : R3, ‖ω‖ = 1 →
      ‖farFieldAmplitude3D k η₁ u₁ ω - farFieldAmplitude3D k η₂ u₂ ω‖ ≤ ε)
    {d : ℝ} (hd : 0 < d) {x : R3} (hx : R + d ≤ ‖x‖) {K τ : ℝ} (hK : k / Real.pi ≤ K)
    (hτ : 0 < τ) (hKτ : Real.log (1 + 4 * Real.pi * K / k) ≤ τ) :
    ‖∫ y : R3, helmholtzGreen3D k (x - y) * farFieldSource η₁ η₂ u₁ u₂ y‖ ≤
      (4 * Real.pi * ε / k ^ 2) ^ (1 - Real.log (1 + 4 * Real.pi * K / k) / τ) *
          ((∫ y : R3, ‖farFieldSource η₁ η₂ u₁ u₂ y‖) * Real.exp (2 * k * R * Real.exp τ)) ^
            (Real.log (1 + 4 * Real.pi * K / k) / τ) *
          (∫ ξ : R2, helmholtzBoundRadial k d ‖ξ‖) +
        Real.exp (-(Real.pi * d * K / 2)) * (∫ y : R3, ‖farFieldSource η₁ η₂ u₁ u₂ y‖) *
          ∫ ξ : R2, helmholtzBoundRadial k (d / 2) ‖ξ‖ := by
  have hπ := Real.pi_pos
  refine norm_integral_helmholtzGreen3D_mul_le_of_farField_of_norm hk hR
    (integrable_farFieldSource hR hXsub η₁ η₂ u₁ u₂)
    (farFieldSource_eq_zero hXsub η₁ η₂ u₁ u₂) (fun ω hω => ?_) hd hx hK hτ hKτ
  rw [integral_farFieldSource_mul_exp hk.ne' hR hXsub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc 4 * Real.pi / k ^ 2 * ‖farFieldAmplitude3D k η₁ u₁ ω - farFieldAmplitude3D k η₂ u₂ ω‖
      ≤ 4 * Real.pi / k ^ 2 * ε := mul_le_mul_of_nonneg_left (hfar ω hω) (by positivity)
    _ = 4 * Real.pi * ε / k ^ 2 := by ring

end MathlibExt.Analysis.Scattering.HelmholtzSpectralFactorFarField
