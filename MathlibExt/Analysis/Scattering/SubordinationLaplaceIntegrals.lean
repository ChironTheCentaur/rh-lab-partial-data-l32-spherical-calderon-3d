/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Cauchy–Schlömilch Laplace integrals of `e^{-b/t - c t}`

For `b, c > 0`,

  `∫₀^∞ e^{-b/t - c t} / √t dt = √(π/c) e^{-2√(bc)}`,
  `∫₀^∞ e^{-b/t - c t} / (t √t) dt = √(π/b) e^{-2√(bc)}`.

These are the two scalar identities behind Gaussian subordination of the Yukawa kernel,
`e^{-a|x|}/(4π|x|) = ∫₀^∞ (4πt)^{-3/2} e^{-|x|²/(4t) - a² t} dt`, and of its partial Fourier
transform in two variables, `e^{-|x₃|√(a²+|ξ'|²)} / (2√(a²+|ξ'|²))`. Together with the Gaussian
Fourier transform in Mathlib they give the Weyl (angular-spectrum) representation of the
Helmholtz Green function without Bessel functions or residues (rung R2b-1 of the far-to-near-field
estimate in the noisy diffraction tomography line).

The proof is the Cauchy–Schlömilch substitution: with `φ(s) = α s - β/s` and `γ = β/α`, the map
`s ↦ γ/s` preserves `e^{-φ(s)²}`, so averaging gives
`2α ∫₀^∞ e^{-φ²} = ∫₀^∞ φ'(s) e^{-φ(s)²} ds = ∫_ℝ e^{-u²} du = √π`.

## Main results

* `integral_Ioi_comp_div`: `∫₀^∞ f = ∫₀^∞ (γ/t²) f(γ/t)` for `γ > 0`.
* `integral_Ioi_exp_neg_sq_sub_div`: `∫₀^∞ e^{-(αs - β/s)²} ds = √π / (2α)`.
* `integral_Ioi_inv_sq_mul_exp_neg_sq_sub_div`: `∫₀^∞ s⁻² e^{-(αs - β/s)²} ds = √π / (2β)`.
* `integral_Ioi_exp_neg_div_sub_mul_div_sqrt`: the `1/√t` identity.
* `integral_Ioi_exp_neg_div_sub_mul_div_mul_sqrt`: the `1/(t√t)` identity.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.SubordinationLaplaceIntegrals

open MeasureTheory Set

/-! ### Substitutions on `(0, ∞)` -/

section Substitutions

private theorem image_mul_inv_Ioi {γ : ℝ} (hγ : 0 < γ) :
    (fun t : ℝ => γ * t⁻¹) '' Ioi 0 = Ioi 0 := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact mul_pos hγ (inv_pos.mpr ht)
  · intro hx
    refine ⟨γ * x⁻¹, mul_pos hγ (inv_pos.mpr hx), ?_⟩
    change γ * (γ * x⁻¹)⁻¹ = x
    have hx0 : x ≠ 0 := (ne_of_gt hx)
    field_simp

private theorem hasDerivAt_mul_inv (γ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun t : ℝ => γ * t⁻¹) (-(γ * (t ^ 2)⁻¹)) t := by
  have h := (hasDerivAt_inv ht).const_mul γ
  convert h using 1
  ring

private theorem injOn_mul_inv {γ : ℝ} (hγ : 0 < γ) : InjOn (fun t : ℝ => γ * t⁻¹) (Ioi 0) := by
  intro s hs t ht hst
  have hs0 : s ≠ 0 := ne_of_gt hs
  have ht0 : t ≠ 0 := ne_of_gt ht
  have := mul_left_cancel₀ hγ.ne' hst
  exact inv_injective this

/-- **Inversion substitution on `(0, ∞)`:** `∫₀^∞ f(t) dt = ∫₀^∞ (γ/t²) f(γ/t) dt` for `γ > 0`. -/
theorem integral_Ioi_comp_div {γ : ℝ} (hγ : 0 < γ) (f : ℝ → ℝ) :
    ∫ t in Ioi 0, f t = ∫ t in Ioi 0, γ * (t ^ 2)⁻¹ * f (γ * t⁻¹) := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ))
    (f := fun t : ℝ => γ * t⁻¹) (f' := fun t => -(γ * (t ^ 2)⁻¹)) measurableSet_Ioi
    (fun t ht => (hasDerivAt_mul_inv γ (ne_of_gt ht)).hasDerivWithinAt) (injOn_mul_inv hγ) f
  rw [image_mul_inv_Ioi hγ] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht' : (0 : ℝ) < t := ht
  rw [abs_neg, abs_of_pos (by positivity), smul_eq_mul]

/-- Integrability transfers along the inversion substitution. -/
theorem integrableOn_Ioi_comp_div_iff {γ : ℝ} (hγ : 0 < γ) (f : ℝ → ℝ) :
    IntegrableOn f (Ioi 0) ↔ IntegrableOn (fun t => γ * (t ^ 2)⁻¹ * f (γ * t⁻¹)) (Ioi 0) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Ioi (0 : ℝ))
    (f := fun t : ℝ => γ * t⁻¹) (f' := fun t => -(γ * (t ^ 2)⁻¹)) measurableSet_Ioi
    (fun t ht => (hasDerivAt_mul_inv γ (ne_of_gt ht)).hasDerivWithinAt) (injOn_mul_inv hγ) f
  rw [image_mul_inv_Ioi hγ] at h
  rw [h]
  refine integrableOn_congr_fun (fun t ht => ?_) measurableSet_Ioi
  have ht' : (0 : ℝ) < t := ht
  change |-(γ * (t ^ 2)⁻¹)| • f (γ * t⁻¹) = γ * (t ^ 2)⁻¹ * f (γ * t⁻¹)
  rw [abs_neg, abs_of_pos (by positivity), smul_eq_mul]

end Substitutions

/-! ### The Cauchy–Schlömilch Gaussian integral -/

section CauchySchlomilch

private theorem image_sub_div_Ioi {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (fun s : ℝ => α * s - β * s⁻¹) '' Ioi 0 = univ := by
  refine eq_univ_of_forall fun u => ?_
  set D := Real.sqrt (u ^ 2 + 4 * α * β) with hD
  have hD2 : D ^ 2 = u ^ 2 + 4 * α * β := Real.sq_sqrt (by positivity)
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hDu : -u < D := by
    have : |u| < D := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    linarith [neg_abs_le u, neg_le_abs u]
  have hs : 0 < (u + D) / (2 * α) := div_pos (by linarith) (by positivity)
  refine ⟨(u + D) / (2 * α), hs, ?_⟩
  have hs0 : (u + D) ≠ 0 := by linarith
  change α * ((u + D) / (2 * α)) - β * ((u + D) / (2 * α))⁻¹ = u
  field_simp
  nlinarith [hD2]

private theorem hasDerivAt_sub_div (α β : ℝ) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun s : ℝ => α * s - β * s⁻¹) (α + β * (s ^ 2)⁻¹) s := by
  have h := ((hasDerivAt_id s).const_mul α).sub ((hasDerivAt_inv hs).const_mul β)
  convert h using 1
  · rfl
  · ring

private theorem injOn_sub_div {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    InjOn (fun s : ℝ => α * s - β * s⁻¹) (Ioi 0) := by
  refine StrictMonoOn.injOn fun s hs t ht hst => ?_
  have hs' : (0 : ℝ) < s := hs
  have ht' : (0 : ℝ) < t := ht
  have h1 : α * s < α * t := mul_lt_mul_of_pos_left hst hα
  have h2 : β * t⁻¹ < β * s⁻¹ := mul_lt_mul_of_pos_left (inv_strictAnti₀ hs' hst) hβ
  change α * s - β * s⁻¹ < α * t - β * t⁻¹
  linarith

private theorem csGauss_symm {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {t : ℝ} (ht : 0 < t) :
    Real.exp (-(α * (β / α * t⁻¹) - β * (β / α * t⁻¹)⁻¹) ^ 2) =
      Real.exp (-(α * t - β * t⁻¹) ^ 2) := by
  congr 1
  have hβ0 : β ≠ 0 := ne_of_gt hβ
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hα0 : α ≠ 0 := ne_of_gt hα
  field_simp
  ring

/-- **Cauchy–Schlömilch:** `∫₀^∞ e^{-(αs - β/s)²} ds = √π / (2α)` and the weighted form
`∫₀^∞ s⁻² e^{-(αs - β/s)²} ds = √π / (2β)`, with both integrands integrable. -/
theorem cauchySchlomilch_gaussian {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn (fun s : ℝ => Real.exp (-(α * s - β * s⁻¹) ^ 2)) (Ioi 0) ∧
      IntegrableOn (fun s : ℝ => (s ^ 2)⁻¹ * Real.exp (-(α * s - β * s⁻¹) ^ 2)) (Ioi 0) ∧
      ∫ s in Ioi 0, Real.exp (-(α * s - β * s⁻¹) ^ 2) = Real.sqrt Real.pi / (2 * α) ∧
      ∫ s in Ioi 0, (s ^ 2)⁻¹ * Real.exp (-(α * s - β * s⁻¹) ^ 2) =
        Real.sqrt Real.pi / (2 * β) := by
  set g : ℝ → ℝ := fun s => Real.exp (-(α * s - β * s⁻¹) ^ 2) with hgdef
  set γ := β / α with hγdef
  have hγ : 0 < γ := div_pos hβ hα
  -- Gaussian on ℝ
  have hgauss_int : Integrable (fun u : ℝ => Real.exp (-u ^ 2)) := by
    have := integrable_exp_neg_mul_sq (b := 1) one_pos
    simpa using this
  have hgauss : ∫ u : ℝ, Real.exp (-u ^ 2) = Real.sqrt Real.pi := by
    have := integral_gaussian 1
    simpa using this
  -- change of variables u = φ(s)
  have himg := image_sub_div_Ioi hα hβ
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun s : ℝ => α * s - β * s⁻¹)
      (α + β * (s ^ 2)⁻¹) (Ioi 0) s :=
    fun s hs => (hasDerivAt_sub_div α β (ne_of_gt hs)).hasDerivWithinAt
  have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv
    (injOn_sub_div hα hβ) (fun u : ℝ => Real.exp (-u ^ 2))
  have hcv_int := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv
    (injOn_sub_div hα hβ) (fun u : ℝ => Real.exp (-u ^ 2))).mp
    (by rw [himg]; exact hgauss_int.integrableOn)
  rw [himg, Measure.restrict_univ, hgauss] at hcv
  have habs : ∀ s ∈ Ioi (0 : ℝ),
      |α + β * (s ^ 2)⁻¹| • Real.exp (-(α * s - β * s⁻¹) ^ 2) =
        α * g s + α * (γ * (s ^ 2)⁻¹ * g s) := by
    intro s hs
    have hs' : (0 : ℝ) < s := hs
    rw [abs_of_pos (by positivity), smul_eq_mul, hγdef]
    simp only [hgdef]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi habs] at hcv
  have hcv_int' : IntegrableOn (fun s => α * g s + α * (γ * (s ^ 2)⁻¹ * g s)) (Ioi 0) :=
    (integrableOn_congr_fun habs measurableSet_Ioi).mp hcv_int
  -- integrability of g and of the weighted g, by domination
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)) := by
    refine (Measurable.aestronglyMeasurable ?_)
    simp only [hgdef]
    fun_prop
  have hg_int : IntegrableOn g (Ioi 0) := by
    refine (hcv_int'.div_const α).mono' hg_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : (0 : ℝ) < s := hs
    have hgs : 0 ≤ g s := (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hgs]
    have hw : 0 ≤ α * (γ * (s ^ 2)⁻¹ * g s) := by positivity
    rw [le_div_iff₀ hα]
    linarith
  have hw_int : IntegrableOn (fun s => γ * (s ^ 2)⁻¹ * g s) (Ioi 0) := by
    have h := (integrableOn_Ioi_comp_div_iff hγ g).mp hg_int
    refine (integrableOn_congr_fun (fun s hs => ?_) measurableSet_Ioi).mp h
    have hs' : (0 : ℝ) < s := hs
    simp only [hgdef]
    rw [csGauss_symm hα hβ hs']
  -- the symmetry `∫ g = ∫ (γ/s²) g`
  have hsymm : ∫ s in Ioi 0, g s = ∫ s in Ioi 0, γ * (s ^ 2)⁻¹ * g s := by
    rw [integral_Ioi_comp_div hγ g]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs' : (0 : ℝ) < s := hs
    simp only [hgdef]
    rw [csGauss_symm hα hβ hs']
  rw [integral_add (hg_int.const_mul α) (hw_int.const_mul α), integral_const_mul,
    integral_const_mul, ← hsymm] at hcv
  have hI : ∫ s in Ioi 0, g s = Real.sqrt Real.pi / (2 * α) := by
    rw [eq_div_iff (by positivity)]
    linear_combination -hcv
  have hw_int2 : IntegrableOn (fun s => (s ^ 2)⁻¹ * g s) (Ioi 0) := by
    have := hw_int.const_mul γ⁻¹
    refine (integrableOn_congr_fun (fun s _ => ?_) measurableSet_Ioi).mp this
    field_simp
  refine ⟨hg_int, hw_int2, hI, ?_⟩
  have h2 : ∫ s in Ioi 0, γ * (s ^ 2)⁻¹ * g s = γ * ∫ s in Ioi 0, (s ^ 2)⁻¹ * g s := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    ring
  rw [← hsymm, hI] at h2
  rw [hγdef] at h2
  generalize ∫ s in Ioi 0, (s ^ 2)⁻¹ * g s = J at h2 ⊢
  field_simp at h2 ⊢
  linarith

end CauchySchlomilch

/-! ### Laplace integrals of `e^{-b/t - ct}` -/

section Laplace

private theorem image_sq_Ioi : (fun s : ℝ => s ^ 2) '' Ioi 0 = Ioi 0 := by
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact pow_pos hs 2
  · intro hx
    refine ⟨Real.sqrt x, Real.sqrt_pos.mpr hx, Real.sq_sqrt (le_of_lt hx)⟩

private theorem sq_substitution (F : ℝ → ℝ) :
    ∫ t in Ioi 0, F t = ∫ s in Ioi 0, 2 * s * F (s ^ 2) := by
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun s : ℝ => s ^ 2) (2 * s) (Ioi 0) s :=
    fun s _ => by
      have := (hasDerivAt_pow 2 s).hasDerivWithinAt (s := Ioi 0)
      simpa using this
  have hinj : InjOn (fun s : ℝ => s ^ 2) (Ioi 0) := by
    intro s hs t ht h
    have hs' : (0 : ℝ) < s := hs
    have ht' : (0 : ℝ) < t := ht
    change s ^ 2 = t ^ 2 at h
    nlinarith
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj F
  rw [image_sq_Ioi] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs' : (0 : ℝ) < s := hs
  rw [abs_of_pos (by positivity), smul_eq_mul]

private theorem exp_split {b c s : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 < s) :
    Real.exp (-b / s ^ 2 - c * s ^ 2) =
      Real.exp (-2 * Real.sqrt (b * c)) *
        Real.exp (-(Real.sqrt c * s - Real.sqrt b * s⁻¹) ^ 2) := by
  rw [← Real.exp_add]
  congr 1
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hbc : Real.sqrt (b * c) = Real.sqrt b * Real.sqrt c := Real.sqrt_mul hb c
  have hb2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  have hc2 : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc
  rw [hbc]
  field_simp
  linear_combination hb2 + s ^ 4 * hc2

/-- **Laplace integral, `1/√t` weight:** for `b, c > 0`,
`∫₀^∞ e^{-b/t - c t} / √t dt = √(π/c) e^{-2√(bc)}`. -/
theorem integral_Ioi_exp_neg_div_sub_mul_div_sqrt {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∫ t in Ioi 0, Real.exp (-b / t - c * t) / Real.sqrt t =
      Real.sqrt (Real.pi / c) * Real.exp (-2 * Real.sqrt (b * c)) := by
  obtain ⟨-, -, hI, -⟩ := cauchySchlomilch_gaussian (Real.sqrt_pos.mpr hc) (Real.sqrt_pos.mpr hb)
  rw [sq_substitution]
  have hpt : ∀ s ∈ Ioi (0 : ℝ),
      2 * s * (Real.exp (-b / s ^ 2 - c * s ^ 2) / Real.sqrt (s ^ 2)) =
        2 * Real.exp (-2 * Real.sqrt (b * c)) *
          Real.exp (-(Real.sqrt c * s - Real.sqrt b * s⁻¹) ^ 2) := by
    intro s hs
    have hs' : (0 : ℝ) < s := hs
    rw [Real.sqrt_sq hs'.le, exp_split hb.le hc.le hs']
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, hI,
    Real.sqrt_div' _ hc.le]
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  field_simp

/-- **Laplace integral, `1/(t√t)` weight:** for `b, c > 0`,
`∫₀^∞ e^{-b/t - c t} / (t √t) dt = √(π/b) e^{-2√(bc)}`. -/
theorem integral_Ioi_exp_neg_div_sub_mul_div_mul_sqrt {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∫ t in Ioi 0, Real.exp (-b / t - c * t) / (t * Real.sqrt t) =
      Real.sqrt (Real.pi / b) * Real.exp (-2 * Real.sqrt (b * c)) := by
  obtain ⟨-, -, -, hJ⟩ := cauchySchlomilch_gaussian (Real.sqrt_pos.mpr hc) (Real.sqrt_pos.mpr hb)
  rw [sq_substitution]
  have hpt : ∀ s ∈ Ioi (0 : ℝ),
      2 * s * (Real.exp (-b / s ^ 2 - c * s ^ 2) / (s ^ 2 * Real.sqrt (s ^ 2))) =
        2 * Real.exp (-2 * Real.sqrt (b * c)) *
          ((s ^ 2)⁻¹ * Real.exp (-(Real.sqrt c * s - Real.sqrt b * s⁻¹) ^ 2)) := by
    intro s hs
    have hs' : (0 : ℝ) < s := hs
    rw [Real.sqrt_sq hs'.le, exp_split hb.le hc.le hs']
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, hJ,
    Real.sqrt_div' _ hb.le]
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  field_simp

end Laplace

end MathlibExt.Analysis.Scattering.SubordinationLaplaceIntegrals
