/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# AH80 step 3: spherical-reflection non-stationary phase setup in 3D

Setting: the sphere `∂B_R(x₀) ⊂ ℝ³`, Kelvin inversion `K` across it (`kelvin x₀ R`), a pole
`p` on the sphere and `c = p - x₀` (so `‖c‖ = R`). The Kelvin-linear weights of
`SphericalKelvinReflectionKSU3D` are `ψ_v(x) = ⟨x - p, v⟩ / ‖x - p‖²`.

In the reflection approach (Isakov 2007, Kenig–Salo 2013 §3), one multiplies a CGO solution by
the Kelvin reflection of a second one. The product has a main term and a cross term; the cross
term must vanish as `τ → ∞`. This file proves that, for every amplitude, with the exact phase.

## Results

* `kelvinLinWeight_kelvin_general`: for **every** direction `v`,
  `ψ_v ∘ K = ψ_v - (⟨c, v⟩ / R²) (2 ψ_c + 1)`. The tangent case `⟨c, v⟩ = 0` is the
  invariance `kelvinLinWeight_kelvin` of step 1; the normal case is `ψ_c ∘ K = -ψ_c - 1`.
* `kelvinLinWeight_eq_inner_inversion`: `ψ_v(x) = ⟨I_p(x) - p, v⟩` with `I_p` the unit
  inversion centred at `p` (Mathlib's `EuclideanGeometry.inversion p 1`), for all `x`.
  So every `ψ_v` is linear in `I_p(x)` and `v ↦ ψ_v` is linear.
* `kelvinLinWeight_kelvin_eq_reflect`: `ψ_v ∘ K = ψ_{S v} - ⟨c, v⟩ / R²`, `S` the reflection
  `v ↦ v - (2⟨c, v⟩ / R²) c` across the tangent plane at `p`.
* `cgo_cross_phase`: with complex weights `Φ₁ = ψ_e + i ψ_w`, `Φ₂ = -ψ_e + i ψ_{w'}` and `e`
  tangent, the real parts cancel **exactly** in the cross term:
  `exp(τ Φ₁(x)) · exp(τ Φ₂(K x)) = exp(-i τ ⟨c, w'⟩ / R²) · exp(i τ ψ_{w + S w'}(x))`,
  while the main term is `exp(i τ ψ_{w + w'}(x))` (`cgo_main_phase`).
* `tendsto_integral_kelvinLinWeight_phase`: **spherical non-stationary phase.** For every
  `F : ℝ³ → ℂ` (no integrability or smoothness needed: a non-integrable `F` has integral `0`) and
  every `v ≠ 0`, `∫ F(x) exp(i τ ψ_v(x)) dx → 0` as `τ → ∞`. Route: change variables by the
  inversion `I_p` (Mathlib Jacobian theorem), which turns the phase into a linear one, then
  Riemann–Lebesgue.
* `tendsto_cgo_cross_term`: the cross term `∫ F(x) exp(τ Φ₁(x)) exp(τ Φ₂(K x)) dx → 0` whenever
  `w + S w' ≠ 0`; `tendsto_cgo_cross_term_of_opposite`: in particular for `w' = -w` (main term
  not oscillating) whenever `⟨c, w⟩ ≠ 0`.

## Scope

No rate (Riemann–Lebesgue gives `o(1)`, which is what the uniqueness argument uses). Not done
here: the limiting-Carleman-weight property of `ψ_e + i ψ_w` (`‖e‖ = ‖w‖`, `e ⊥ w`), the
Carleman estimate, the CGO construction with remainders, and the uniqueness theorem itself.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SphericalKelvinNonStationaryPhase3D

open Real Filter Topology MeasureTheory
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.SphericalKelvinReflectionKSU3D
open scoped FourierTransform

/-! ## Section 1 — Exact transformation of every Kelvin-linear weight -/

lemma norm_smul_sub_sq_aux {a c : R3} {R : ℝ} (hc : ‖c‖ = R) (ha : 0 < ‖a‖) :
    ‖(R ^ 2 / ‖a‖ ^ 2) • a - c‖ ^ 2 = R ^ 2 / ‖a‖ ^ 2 * ‖a - c‖ ^ 2 := by
  rw [@norm_sub_sq_real, norm_sub_sq_real (x := a) (y := c), norm_smul, real_inner_smul_left, hc]
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity)]
  field_simp
  ring

lemma kelvinLinWeight_general_aux {a c v : R3} {R : ℝ} (hR : 0 < R) (hc : ‖c‖ = R)
    (ha : 0 < ‖a‖) (hac : 0 < ‖a - c‖) :
    ⟪(R ^ 2 / ‖a‖ ^ 2) • a - c, v⟫ / ‖(R ^ 2 / ‖a‖ ^ 2) • a - c‖ ^ 2 =
      ⟪a - c, v⟫ / ‖a - c‖ ^ 2 - ⟪c, v⟫ / R ^ 2 * (2 * (⟪a - c, c⟫ / ‖a - c‖ ^ 2) + 1) := by
  have hcc : ⟪c, c⟫ = R ^ 2 := by rw [real_inner_self_eq_norm_sq, hc]
  have hnorm : ‖a - c‖ ^ 2 = ‖a‖ ^ 2 - 2 * ⟪a, c⟫ + R ^ 2 := by
    rw [norm_sub_sq_real, hc]
  rw [norm_smul_sub_sq_aux hc ha, inner_sub_left ((R ^ 2 / ‖a‖ ^ 2) • a), real_inner_smul_left,
    inner_sub_left a c v, inner_sub_left a c c, hcc]
  have hac2 : 0 < ‖a - c‖ ^ 2 := by positivity
  have hR2 : 0 < R ^ 2 := by positivity
  field_simp
  rw [hnorm]
  ring

/-- **General transformation of a Kelvin-linear weight under `K`**, pole `p` on the sphere,
`c = p - x₀`, any direction `v`. -/
theorem kelvinLinWeight_kelvin_general {x₀ p v x : R3} {R : ℝ} (hR : 0 < R)
    (hp : ‖p - x₀‖ = R) (hx : x ≠ x₀) (hxp : x ≠ p) :
    kelvinLinWeight p v (kelvin x₀ R x) =
      kelvinLinWeight p v x -
        ⟪p - x₀, v⟫ / R ^ 2 * (2 * kelvinLinWeight p (p - x₀) x + 1) := by
  have ha : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have hxp' : x - p = (x - x₀) - (p - x₀) := by abel
  have hac : 0 < ‖(x - x₀) - (p - x₀)‖ := by
    rw [← hxp']; exact norm_pos_iff.2 (sub_ne_zero.2 hxp)
  have hK : kelvin x₀ R x - p = (R ^ 2 / ‖x - x₀‖ ^ 2) • (x - x₀) - (p - x₀) := by
    simp only [kelvin]; abel
  unfold kelvinLinWeight
  rw [hK, kelvinLinWeight_general_aux hR hp ha hac, hxp']

/-- The normal Kelvin-linear weight is reflected: `ψ_c ∘ K = -ψ_c - 1`. -/
theorem kelvinLinWeight_normal_kelvin {x₀ p x : R3} {R : ℝ} (hR : 0 < R)
    (hp : ‖p - x₀‖ = R) (hx : x ≠ x₀) (hxp : x ≠ p) :
    kelvinLinWeight p (p - x₀) (kelvin x₀ R x) = -kelvinLinWeight p (p - x₀) x - 1 := by
  rw [kelvinLinWeight_kelvin_general hR hp hx hxp, real_inner_self_eq_norm_sq, hp]
  have : R ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-! ## Section 2 — Kelvin-linear weights are linear in the inversion centred at the pole -/

/-- `ψ_v(x) = ⟨I_p(x) - p, v⟩`, `I_p` the unit inversion centred at `p`, for **all** `x`
(both sides vanish at `x = p`). -/
theorem kelvinLinWeight_eq_inner_inversion (p v x : R3) :
    kelvinLinWeight p v x = ⟪EuclideanGeometry.inversion p 1 x - p, v⟫ := by
  have h := EuclideanGeometry.inversion_vsub_center p (1 : ℝ) x
  rw [vsub_eq_sub, vsub_eq_sub, dist_eq_norm] at h
  rw [h, real_inner_smul_left, kelvinLinWeight]
  ring

lemma kelvinLinWeight_add (p v w x : R3) :
    kelvinLinWeight p (v + w) x = kelvinLinWeight p v x + kelvinLinWeight p w x := by
  simp only [kelvinLinWeight_eq_inner_inversion, inner_add_right]

lemma kelvinLinWeight_smul (p v x : R3) (t : ℝ) :
    kelvinLinWeight p (t • v) x = t * kelvinLinWeight p v x := by
  simp only [kelvinLinWeight_eq_inner_inversion, real_inner_smul_right]

lemma kelvinLinWeight_neg (p v x : R3) :
    kelvinLinWeight p (-v) x = -kelvinLinWeight p v x := by
  simp only [kelvinLinWeight_eq_inner_inversion, inner_neg_right]

/-- Reflection of directions across the tangent plane of the sphere at `p` (`c = p - x₀`). -/
def tangentReflect (c v : R3) : R3 := v - (2 * ⟪c, v⟫ / ‖c‖ ^ 2) • c

/-- `ψ_v ∘ K = ψ_{S v} - ⟨c, v⟩ / R²`. -/
theorem kelvinLinWeight_kelvin_eq_reflect {x₀ p v x : R3} {R : ℝ} (hR : 0 < R)
    (hp : ‖p - x₀‖ = R) (hx : x ≠ x₀) (hxp : x ≠ p) :
    kelvinLinWeight p v (kelvin x₀ R x) =
      kelvinLinWeight p (tangentReflect (p - x₀) v) x - ⟪p - x₀, v⟫ / R ^ 2 := by
  rw [kelvinLinWeight_kelvin_general hR hp hx hxp, tangentReflect, sub_eq_add_neg v,
    kelvinLinWeight_add, ← neg_smul, kelvinLinWeight_smul, hp]
  ring

/-! ## Section 3 — The CGO phases: exact cancellation of the real parts in the cross term -/

/-- The complex CGO phase `ψ_e + i ψ_w`. -/
def cgoPhase (p e w : R3) (x : R3) : ℂ :=
  (kelvinLinWeight p e x : ℂ) + Complex.I * (kelvinLinWeight p w x : ℂ)

/-- **Main term**: `exp(τ Φ₁) · exp(τ Φ₂) = exp(i τ ψ_{w + w'})`. -/
theorem cgo_main_phase (p e w w' x : R3) (τ : ℝ) :
    Complex.exp (τ * cgoPhase p e w x) * Complex.exp (τ * cgoPhase p (-e) w' x) =
      Complex.exp (Complex.I * τ * kelvinLinWeight p (w + w') x) := by
  rw [← Complex.exp_add]
  congr 1
  simp only [cgoPhase, kelvinLinWeight_neg, kelvinLinWeight_add]
  push_cast
  ring

/-- **Cross term**, `e` tangent at `p`: the real exponents cancel exactly and only an
oscillating factor with phase `ψ_{w + S w'}` is left. -/
theorem cgo_cross_phase {x₀ p e w w' x : R3} {R : ℝ} (hR : 0 < R) (hp : ‖p - x₀‖ = R)
    (he : ⟪p - x₀, e⟫ = 0) (hx : x ≠ x₀) (hxp : x ≠ p) (τ : ℝ) :
    Complex.exp (τ * cgoPhase p e w x) *
        Complex.exp (τ * cgoPhase p (-e) w' (kelvin x₀ R x)) =
      Complex.exp (-(Complex.I * τ * (⟪p - x₀, w'⟫ / R ^ 2 : ℝ))) *
        Complex.exp (Complex.I * τ * kelvinLinWeight p (w + tangentReflect (p - x₀) w') x) := by
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [cgoPhase, kelvinLinWeight_neg]
  rw [kelvinLinWeight_kelvin hR hp he hx hxp, kelvinLinWeight_kelvin_eq_reflect hR hp hx hxp,
    kelvinLinWeight_add]
  push_cast
  ring

/-! ## Section 4 — Spherical non-stationary phase (inversion + Riemann–Lebesgue) -/

lemma inversion_image_compl (p : R3) :
    EuclideanGeometry.inversion p 1 '' {p}ᶜ = {p}ᶜ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact fun h => hx ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 h)
  · intro hy
    refine ⟨EuclideanGeometry.inversion p 1 y, fun h => hy ?_,
      EuclideanGeometry.inversion_inversion p one_ne_zero y⟩
    exact (EuclideanGeometry.inversion_eq_center one_ne_zero).1 h

lemma setIntegral_compl_singleton_eq (p : R3) (g : R3 → ℂ) :
    ∫ x in ({p}ᶜ : Set R3), g x = ∫ x, g x := by
  have h : ({p}ᶜ : Set R3) =ᵐ[volume] (Set.univ : Set R3) :=
    ae_eq_univ.2 (by rw [compl_compl]; exact measure_singleton p)
  rw [setIntegral_congr_set h, setIntegral_univ]

/-- **Spherical non-stationary phase.** For every amplitude `F` and every direction `v ≠ 0`,
`∫ F(x) exp(i τ ψ_v(x)) dx → 0` as `τ → ∞`. -/
theorem tendsto_integral_kelvinLinWeight_phase (p v : R3) (hv : v ≠ 0) (F : R3 → ℂ) :
    Tendsto (fun τ : ℝ => ∫ x, F x * Complex.exp (Complex.I * τ * kelvinLinWeight p v x))
      atTop (𝓝 0) := by
  set inv := EuclideanGeometry.inversion p (1 : ℝ)
  set D : R3 → R3 →L[ℝ] R3 := fun x =>
    (1 / dist x p) ^ 2 • ((ℝ ∙ (x - p))ᗮ.reflection : R3 →L[ℝ] R3)
  have hD : ∀ x ∈ ({p}ᶜ : Set R3), HasFDerivWithinAt inv (D x) {p}ᶜ x := fun x hx =>
    (EuclideanGeometry.hasFDerivAt_inversion (R := (1 : ℝ)) hx).hasFDerivWithinAt
  have hinj : Set.InjOn inv {p}ᶜ :=
    (EuclideanGeometry.inversion_involutive p one_ne_zero).injective.injOn
  set G : R3 → ℂ := fun y => ((|(D y).det| : ℝ) : ℂ) * F (inv y)
  -- change of variables: the phase becomes linear
  have hcv : ∀ τ : ℝ, ∫ x, F x * Complex.exp (Complex.I * τ * kelvinLinWeight p v x) =
      Complex.exp (-(Complex.I * τ * (⟪p, v⟫ : ℂ))) *
        ∫ y, 𝐞 (-⟪y, -(τ / (2 * π)) • v⟫) • G y := by
    intro τ
    rw [← setIntegral_compl_singleton_eq p, ← inversion_image_compl p,
      integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_singleton p).compl
        hD hinj, setIntegral_compl_singleton_eq p, ← integral_const_mul]
    congr 1
    ext y
    simp only [G, inv, kelvinLinWeight_eq_inner_inversion,
      EuclideanGeometry.inversion_inversion p one_ne_zero, Circle.smul_def,
      Real.fourierChar_apply, inner_sub_left, real_inner_smul_right,
      Complex.real_smul, smul_eq_mul]
    have h2π : (2 * π : ℝ) ≠ 0 := by positivity
    have h1 : 2 * π * -(-(τ / (2 * π)) * ⟪y, v⟫) = τ * ⟪y, v⟫ := by field_simp
    rw [h1, show Complex.I * τ * ((⟪y, v⟫ - ⟪p, v⟫ : ℝ) : ℂ) =
        -(Complex.I * τ * ((⟪p, v⟫ : ℝ) : ℂ)) + ((τ * ⟪y, v⟫ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_add]
    ring
  -- Riemann–Lebesgue along `τ ↦ -(τ / 2π) • v`, which tends to the cocompact filter
  have hcoc : Tendsto (fun τ : ℝ => -(τ / (2 * π)) • v) atTop (cocompact R3) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
    have : (fun τ : ℝ => ‖-(τ / (2 * π)) • v‖) =ᶠ[atTop] fun τ => τ * (‖v‖ / (2 * π)) := by
      filter_upwards [eventually_ge_atTop 0] with τ hτ
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
      ring
    rw [tendsto_congr' this]
    exact tendsto_id.atTop_mul_const (by positivity)
  have hRL := (tendsto_integral_exp_inner_smul_cocompact G).comp hcoc
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine (tendsto_zero_iff_norm_tendsto_zero.1 hRL).congr fun τ => ?_
  rw [hcv τ, norm_mul,
    show -(Complex.I * τ * ((⟪p, v⟫ : ℝ) : ℂ)) = ((-(τ * ⟪p, v⟫)) : ℝ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  rfl

/-! ## Section 5 — The cross term vanishes -/

lemma ae_ne_two (a b : R3) : ∀ᵐ x ∂(volume : Measure R3), x ≠ a ∧ x ≠ b := by
  have h : (volume : Measure R3) {a, b} = 0 := (Set.toFinite _).measure_zero _
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
  exact hx

/-- **Cross term vanishes**: with `e` tangent at `p` and `w + S w' ≠ 0`, for every amplitude `F`,
`∫ F(x) exp(τ Φ₁(x)) exp(τ Φ₂(K x)) dx → 0` as `τ → ∞`. -/
theorem tendsto_cgo_cross_term {x₀ p e w w' : R3} {R : ℝ} (hR : 0 < R) (hp : ‖p - x₀‖ = R)
    (he : ⟪p - x₀, e⟫ = 0) (hw : w + tangentReflect (p - x₀) w' ≠ 0) (F : R3 → ℂ) :
    Tendsto (fun τ : ℝ => ∫ x, F x * (Complex.exp (τ * cgoPhase p e w x) *
        Complex.exp (τ * cgoPhase p (-e) w' (kelvin x₀ R x)))) atTop (𝓝 0) := by
  have h := tendsto_integral_kelvinLinWeight_phase p _ hw F
  rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
  refine h.congr fun τ => ?_
  have hae : (fun x => F x * (Complex.exp (τ * cgoPhase p e w x) *
        Complex.exp (τ * cgoPhase p (-e) w' (kelvin x₀ R x)))) =ᵐ[volume]
      fun x => Complex.exp (-(Complex.I * τ * (⟪p - x₀, w'⟫ / R ^ 2 : ℝ))) *
        (F x * Complex.exp (Complex.I * τ *
          kelvinLinWeight p (w + tangentReflect (p - x₀) w') x)) := by
    filter_upwards [ae_ne_two x₀ p] with x hx
    rw [cgo_cross_phase hR hp he hx.1 hx.2]
    ring
  rw [integral_congr_ae hae, integral_const_mul, norm_mul,
    show -(Complex.I * τ * ((⟪p - x₀, w'⟫ / R ^ 2 : ℝ) : ℂ)) =
      ((-(τ * (⟪p - x₀, w'⟫ / R ^ 2)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The case used when the main term does not oscillate (`w' = -w`): the cross term vanishes as
soon as `w` is not tangent at `p`. -/
theorem tendsto_cgo_cross_term_of_opposite {x₀ p e w : R3} {R : ℝ} (hR : 0 < R)
    (hp : ‖p - x₀‖ = R) (he : ⟪p - x₀, e⟫ = 0) (hw : ⟪p - x₀, w⟫ ≠ 0) (F : R3 → ℂ) :
    Tendsto (fun τ : ℝ => ∫ x, F x * (Complex.exp (τ * cgoPhase p e w x) *
        Complex.exp (τ * cgoPhase p (-e) (-w) (kelvin x₀ R x)))) atTop (𝓝 0) := by
  refine tendsto_cgo_cross_term hR hp he ?_ F
  have hc : p - x₀ ≠ 0 := by
    intro h; rw [h, inner_zero_left] at hw; exact hw rfl
  have hcn : ‖p - x₀‖ ^ 2 ≠ 0 := by positivity
  have heq : w + tangentReflect (p - x₀) (-w) =
      (2 * ⟪p - x₀, w⟫ / ‖p - x₀‖ ^ 2) • (p - x₀) := by
    rw [tangentReflect, inner_neg_right, mul_neg, neg_div, neg_smul, sub_neg_eq_add,
      add_neg_cancel_left]
  rw [heq, smul_ne_zero_iff]
  refine ⟨div_ne_zero (mul_ne_zero two_ne_zero hw) hcn, hc⟩

/-- With `w' = -w` the main term carries no oscillation: it is identically `1`. -/
theorem cgo_main_phase_opposite (p e w x : R3) (τ : ℝ) :
    Complex.exp (τ * cgoPhase p e w x) * Complex.exp (τ * cgoPhase p (-e) (-w) x) = 1 := by
  rw [cgo_main_phase, add_neg_cancel, kelvinLinWeight_eq_inner_inversion, inner_zero_right]
  simp

end MathlibExt.Analysis.Scattering.SphericalKelvinNonStationaryPhase3D
