/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex
public import MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum

/-!
# The Weyl representation of the outgoing 2D Helmholtz Green function (limiting absorption)

Rung AB4-R2c of the 2D far-to-near-field estimate (board packet AB4), the 2D counterpart of
`HelmholtzAngularSpectrum`. Rung R2b (`DampedGreenAngularSpectrum2DComplex`) proved, for
`Re α > 0`, `x₁ ≠ 0` and every `x₀ ∈ ℝ`,

  `G_α(x₀, x₁) = ∫_ℝ e^{2πi ξ x₀} e^{-|x₁| s(α, ξ)} / (2 s(α, ξ)) dξ`,

`s(α, ξ) = (α² + 4π²ξ²)^{1/2}` (principal root). Here `α = γ - ik`, `k > 0`, `γ → 0⁺`; the left
side tends to the outgoing Green function `Φ_k = green2D k = (i/4) H₀⁽¹⁾(k|x|)`
(`DampedGreen2D.tendsto_dampedGreen2D`), and the right side to the angular spectrum with the
boundary rate

  `t(ξ) = √((4π²ξ² - k²)₊) - i √((k² - 4π²ξ²)₊)`   (`rate02`),

which is `-i√(k² - 4π²ξ²)` on the propagating interval `2π|ξ| < k` (so `e^{-|x₁|t}` is the
outgoing plane wave `e^{i|x₁|√(k²-4π²ξ²)}`) and `√(4π²ξ² - k²)` beyond it (evanescent waves).
The radicand approaches the branch cut from below, so the limit `s → t` is proved by hand, as in
3D: `|s - t|² ≤ |s² - t²| = |γ² - 2iγk| ≤ γ² + 2γk` in the closed quarter plane
(`HelmholtzAngularSpectrum.norm_sub_sq_le_of_quarter`). The dominating function
`e^{-|x₁|√((4π²ξ²-k²)₊)} / (2√|4π²ξ² - k²|)` has an `|ξ ∓ k/(2π)|^{-1/2}` singularity at the two
Ewald points and is integrable on `ℝ` for `x₁ ≠ 0` (`integrable_helmholtzBound2D`).

## Main results

* `rate02_sq`: `t(ξ)² = 4π²ξ² - k²`.
* `norm_rate2C_sub_rate02_sq_le`: `|s(γ - ik, ξ) - t(ξ)|² ≤ γ² + 2γk` (explicit rate).
* `tendsto_rate2C`: `s(γ - ik, ξ) → t(ξ)` as `γ → 0⁺`, every `ξ`.
* `norm_angularSpectrum2DC_le_helmholtzBound2D`: the uniform bound for every `γ`.
* `integrable_helmholtzBound2D`, `integrable_angularSpectrum02`.
* `green2D_pt_eq_integral_angularSpectrum02`: the **Weyl representation of the outgoing 2D
  Green function**: for `k > 0`, `x₁ ≠ 0` and every `x₀`,
  `Φ_k(x₀, x₁) = ∫_ℝ e^{2πi ξ x₀} e^{-|x₁| t(ξ)} / (2 t(ξ)) dξ`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D

open MeasureTheory Set Complex Filter Topology Metric
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.HankelGreen2D
open MathlibExt.Analysis.Scattering.DampedGreen2D
open MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D
open MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2DComplex

/-! ### Definitions -/

/-- The boundary rate `t(ξ) = √((4π²ξ² - k²)₊) - i √((k² - 4π²ξ²)₊)`. -/
def rate02 (k ξ : ℝ) : ℂ :=
  (Real.sqrt (4 * Real.pi ^ 2 * ξ ^ 2 - k ^ 2) : ℂ) -
    I * (Real.sqrt (k ^ 2 - 4 * Real.pi ^ 2 * ξ ^ 2) : ℂ)

/-- The outgoing angular spectrum `e^{-|x₁| t(ξ)} / (2 t(ξ))`. -/
def angularSpectrum02 (k x₁ ξ : ℝ) : ℂ :=
  Complex.exp (-((|x₁| : ℝ) : ℂ) * rate02 k ξ) / (2 * rate02 k ξ)

/-- The dominating function `e^{-|x₁|√((4π²ξ² - k²)₊)} / (2√|4π²ξ² - k²|)`. -/
def helmholtzBound2D (k x₁ ξ : ℝ) : ℝ :=
  Real.exp (-|x₁| * Real.sqrt (4 * Real.pi ^ 2 * ξ ^ 2 - k ^ 2)) /
    (2 * Real.sqrt |4 * Real.pi ^ 2 * ξ ^ 2 - k ^ 2|)

/-! ### The boundary rate -/

section Rate0

theorem rate02_re (k ξ : ℝ) : (rate02 k ξ).re = Real.sqrt (4 * Real.pi ^ 2 * ξ ^ 2 - k ^ 2) := by
  simp [rate02]

theorem rate02_im (k ξ : ℝ) : (rate02 k ξ).im = -Real.sqrt (k ^ 2 - 4 * Real.pi ^ 2 * ξ ^ 2) := by
  simp [rate02]

theorem rate02_sq (k ξ : ℝ) :
    rate02 k ξ ^ 2 = ((4 * Real.pi ^ 2 * ξ ^ 2 - k ^ 2 : ℝ) : ℂ) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 4 * Real.pi ^ 2 * ξ ^ 2 := ⟨_, rfl⟩
  rw [rate02, ← hc]
  rcases le_total (k ^ 2) c with h | h
  · rw [Real.sqrt_eq_zero'.mpr (by linarith : k ^ 2 - c ≤ 0), ofReal_zero, mul_zero, sub_zero,
      ← ofReal_pow, Real.sq_sqrt (by linarith)]
  · rw [Real.sqrt_eq_zero'.mpr (by linarith : c - k ^ 2 ≤ 0), ofReal_zero, zero_sub, neg_sq,
      mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast
    ring

theorem norm_rate02 (k ξ : ℝ) :
    ‖rate02 k ξ‖ = Real.sqrt |4 * Real.pi ^ 2 * ξ ^ 2 - k ^ 2| := by
  have h : ‖rate02 k ξ‖ ^ 2 = |4 * Real.pi ^ 2 * ξ ^ 2 - k ^ 2| := by
    rw [← norm_pow, rate02_sq, Complex.norm_real, Real.norm_eq_abs]
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

/-- Off the two Ewald points `2π|ξ| = k` the boundary rate does not vanish. -/
theorem rate02_ne_zero {k : ℝ} (hk : 0 < k) {ξ : ℝ} (hξ : |ξ| ≠ k / (2 * Real.pi)) :
    rate02 k ξ ≠ 0 := by
  intro h
  have h2 := rate02_sq k ξ
  rw [h, zero_pow two_ne_zero] at h2
  have h3 : 4 * Real.pi ^ 2 * ξ ^ 2 - k ^ 2 = 0 := by exact_mod_cast h2.symm
  have hfac : (2 * Real.pi * |ξ| - k) * (2 * Real.pi * |ξ| + k) = 0 := by
    rw [← h3]; ring_nf; rw [sq_abs]
  have hpos : 0 < 2 * Real.pi * |ξ| + k := by positivity
  rcases mul_eq_zero.mp hfac with h4 | h4
  · exact hξ (by field_simp; linarith)
  · linarith

end Rate0

/-! ### The limit of the principal root, by hand -/

section Limit

theorem quadric2_im (γ k ξ : ℝ) :
    (((γ : ℂ) - (k : ℂ) * I) ^ 2 + ((4 * Real.pi ^ 2 * ξ ^ 2 : ℝ) : ℂ)).im = -2 * γ * k := by
  simp [pow_two]
  ring

theorem quadric2_re (γ k ξ : ℝ) :
    (((γ : ℂ) - (k : ℂ) * I) ^ 2 + ((4 * Real.pi ^ 2 * ξ ^ 2 : ℝ) : ℂ)).re =
      γ ^ 2 + (4 * Real.pi ^ 2 * ξ ^ 2 - k ^ 2) := by
  simp [pow_two]
  ring

theorem rate2C_re_nonneg (α : ℂ) (ξ : ℝ) : 0 ≤ (rate2C α ξ).re := by
  rw [rate2C, cpow_inv_two_re]; exact Real.sqrt_nonneg _

theorem rate2C_im_nonpos {γ k : ℝ} (hγ : 0 < γ) (hk : 0 < k) (ξ : ℝ) :
    (rate2C ((γ : ℂ) - (k : ℂ) * I) ξ).im ≤ 0 := by
  have him := quadric2_im γ k ξ
  rw [rate2C, cpow_inv_two_im_eq_neg_sqrt (by rw [him]; nlinarith)]
  exact neg_nonpos.mpr (Real.sqrt_nonneg _)

/-- **Explicit rate of the limiting absorption:** `|s(γ - ik, ξ) - t(ξ)|² ≤ γ² + 2γk`. -/
theorem norm_rate2C_sub_rate02_sq_le {γ k : ℝ} (hγ : 0 < γ) (hk : 0 < k) (ξ : ℝ) :
    ‖rate2C ((γ : ℂ) - (k : ℂ) * I) ξ - rate02 k ξ‖ ^ 2 ≤ γ ^ 2 + 2 * γ * k := by
  refine (HelmholtzAngularSpectrum.norm_sub_sq_le_of_quarter (rate2C_re_nonneg _ ξ)
    (rate2C_im_nonpos hγ hk ξ)
    (by rw [rate02_re]; exact Real.sqrt_nonneg _)
    (by rw [rate02_im]; exact neg_nonpos.mpr (Real.sqrt_nonneg _))).trans ?_
  rw [rate2C_sq, rate02_sq]
  have he : ((γ : ℂ) - (k : ℂ) * I) ^ 2 + ((4 * Real.pi ^ 2 * ξ ^ 2 : ℝ) : ℂ) -
      ((4 * Real.pi ^ 2 * ξ ^ 2 - k ^ 2 : ℝ) : ℂ) =
        ((γ ^ 2 : ℝ) : ℂ) - ((2 * γ * k : ℝ) : ℂ) * I := by
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [he]
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]

/-- `s(γ - ik, ξ) → t(ξ)` as `γ → 0⁺`, for every `ξ`. -/
theorem tendsto_rate2C {k : ℝ} (hk : 0 < k) (ξ : ℝ) :
    Tendsto (fun γ : ℝ => rate2C ((γ : ℂ) - (k : ℂ) * I) ξ) (𝓝[>] 0) (𝓝 (rate02 k ξ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun γ : ℝ => Real.sqrt (γ ^ 2 + 2 * γ * k)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun γ : ℝ => Real.sqrt (γ ^ 2 + 2 * γ * k)) := by fun_prop
    have := hc.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      add_zero, Real.sqrt_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (norm_rate2C_sub_rate02_sq_le hγ hk ξ)

theorem abs_le_norm_quadric2 (γ k ξ : ℝ) :
    |4 * Real.pi ^ 2 * ξ ^ 2 - k ^ 2| ≤
      ‖((γ : ℂ) - (k : ℂ) * I) ^ 2 + ((4 * Real.pi ^ 2 * ξ ^ 2 : ℝ) : ℂ)‖ := by
  have hsq : ‖((γ : ℂ) - (k : ℂ) * I) ^ 2 + ((4 * Real.pi ^ 2 * ξ ^ 2 : ℝ) : ℂ)‖ ^ 2 =
      (γ ^ 2 + (4 * Real.pi ^ 2 * ξ ^ 2 - k ^ 2)) ^ 2 + (-2 * γ * k) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, quadric2_re, quadric2_im]; ring
  have hc : 0 ≤ 4 * Real.pi ^ 2 * ξ ^ 2 := by positivity
  rw [← pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) two_ne_zero, sq_abs, hsq]
  nlinarith [sq_nonneg γ, sq_nonneg k, mul_nonneg (sq_nonneg γ) hc,
    mul_nonneg (sq_nonneg γ) (sq_nonneg k), sq_nonneg (γ ^ 2)]

theorem norm_rate2C_ge (γ k ξ : ℝ) :
    Real.sqrt |4 * Real.pi ^ 2 * ξ ^ 2 - k ^ 2| ≤ ‖rate2C ((γ : ℂ) - (k : ℂ) * I) ξ‖ := by
  have h : ‖rate2C ((γ : ℂ) - (k : ℂ) * I) ξ‖ ^ 2 =
      ‖((γ : ℂ) - (k : ℂ) * I) ^ 2 + ((4 * Real.pi ^ 2 * ξ ^ 2 : ℝ) : ℂ)‖ := by
    rw [← norm_pow, rate2C_sq]
  rw [← Real.sqrt_sq (norm_nonneg (rate2C _ ξ)), h]
  exact Real.sqrt_le_sqrt (abs_le_norm_quadric2 γ k ξ)

theorem re_rate2C_ge_rate02 (γ k ξ : ℝ) :
    Real.sqrt (4 * Real.pi ^ 2 * ξ ^ 2 - k ^ 2) ≤ (rate2C ((γ : ℂ) - (k : ℂ) * I) ξ).re := by
  rw [rate2C, cpow_inv_two_re]
  apply Real.sqrt_le_sqrt
  have h1 := abs_le_norm_quadric2 γ k ξ
  have h2 := quadric2_re γ k ξ
  have h3 := le_abs_self (4 * Real.pi ^ 2 * ξ ^ 2 - k ^ 2)
  nlinarith [sq_nonneg γ]

end Limit

/-! ### The uniform bound and its integrability -/

section Bound

/-- **Uniform bound:** for every real `γ`, off the two Ewald points,
`|e^{-|x₁|s}/(2s)| ≤ e^{-|x₁|√((4π²ξ²-k²)₊)} / (2√|4π²ξ²-k²|)`. -/
theorem norm_angularSpectrum2DC_le_helmholtzBound2D (γ : ℝ) {k : ℝ} (hk : 0 < k) (x₁ : ℝ)
    {ξ : ℝ} (hξ : |ξ| ≠ k / (2 * Real.pi)) :
    ‖angularSpectrum2DC ((γ : ℂ) - (k : ℂ) * I) x₁ ξ‖ ≤ helmholtzBound2D k x₁ ξ := by
  have ht : 0 < Real.sqrt |4 * Real.pi ^ 2 * ξ ^ 2 - k ^ 2| := by
    rw [← norm_rate02]; exact norm_pos_iff.mpr (rate02_ne_zero hk hξ)
  rw [angularSpectrum2DC, helmholtzBound2D, norm_div, Complex.norm_exp, norm_mul,
    Complex.norm_two]
  have hre : (-((|x₁| : ℝ) : ℂ) * rate2C ((γ : ℂ) - (k : ℂ) * I) ξ).re =
      -|x₁| * (rate2C ((γ : ℂ) - (k : ℂ) * I) ξ).re := by simp
  rw [hre]
  refine div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_) (by positivity) ?_
  · have := re_rate2C_ge_rate02 γ k ξ
    nlinarith [abs_nonneg x₁]
  · have := norm_rate2C_ge γ k ξ
    linarith

theorem norm_angularSpectrum02 (k x₁ ξ : ℝ) :
    ‖angularSpectrum02 k x₁ ξ‖ = helmholtzBound2D k x₁ ξ := by
  rw [angularSpectrum02, helmholtzBound2D, norm_div, Complex.norm_exp, norm_mul,
    Complex.norm_two, norm_rate02]
  congr 2
  simp [rate02_re]

/-- The two Ewald points form a null set. -/
theorem ae_ne_ewald2 (k : ℝ) : ∀ᵐ ξ : ℝ, |ξ| ≠ k / (2 * Real.pi) := by
  have h := measure_eq_zero_iff_ae_notMem.mp
    (Measure.addHaar_sphere (volume : Measure ℝ) (0 : ℝ) (k / (2 * Real.pi)))
  filter_upwards [h] with ξ hξ
  simpa [mem_sphere_iff_norm, Real.norm_eq_abs] using hξ

theorem helmholtzBound2D_eq_radial (k x₁ ξ : ℝ) :
    helmholtzBound2D k x₁ ξ = HelmholtzAngularSpectrum.helmholtzBoundRadial k x₁ ‖ξ‖ := by
  rw [helmholtzBound2D, HelmholtzAngularSpectrum.helmholtzBoundRadial, Real.norm_eq_abs, sq_abs]

/-- `1/√|4π²r² - k²|` is integrable on `(0, k/π]`: near the Ewald point `r₀ = k/(2π)` it is at
most `(2/r₀) r/√|4π²r² - k²|` (`HelmholtzAngularSpectrum.integrableOn_singular`), and below
`r₀/2` it is at most `2/k`. -/
theorem integrableOn_inv_sqrt {k : ℝ} (hk : 0 < k) :
    IntegrableOn (fun r : ℝ => (Real.sqrt |4 * Real.pi ^ 2 * r ^ 2 - k ^ 2|)⁻¹)
      (Ioc 0 (k / Real.pi)) := by
  have hπ := Real.pi_pos
  set r₀ := k / (2 * Real.pi) with hr₀
  have hr₀pos : 0 < r₀ := by positivity
  have hint := (((HelmholtzAngularSpectrum.integrableOn_singular hk).const_mul (2 / r₀)).add
    (integrableOn_const (C := 2 / k) (s := Ioc 0 (k / Real.pi)) (by simp)))
  refine hint.mono' (by fun_prop) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun r hr => ?_)
  have hr0 : 0 < r := hr.1
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  simp only [Pi.add_apply]
  set S := Real.sqrt |4 * Real.pi ^ 2 * r ^ 2 - k ^ 2| with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hterm : 0 ≤ 2 / r₀ * (r / S) := by positivity
  rcases le_or_gt (r₀ / 2) r with h | h
  · -- near the Ewald point
    have : S⁻¹ ≤ 2 / r₀ * (r / S) := by
      rcases hS0.eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · rw [div_eq_mul_inv r S, ← mul_assoc]
        refine le_mul_of_one_le_left (inv_nonneg.mpr h0.le) ?_
        rw [div_mul_eq_mul_div, le_div_iff₀ hr₀pos]; linarith
    linarith [(by positivity : (0 : ℝ) ≤ 2 / k)]
  · -- far from it: `|4π²r² - k²| ≥ 3k²/4`
    have hrr : 4 * Real.pi ^ 2 * r ^ 2 < k ^ 2 / 4 := by
      have h2 : 2 * Real.pi * r < k / 2 := by
        have := mul_lt_mul_of_pos_left h (by positivity : (0 : ℝ) < 2 * Real.pi)
        rw [hr₀] at this
        calc 2 * Real.pi * r < 2 * Real.pi * (k / (2 * Real.pi) / 2) := by linarith
          _ = k / 2 := by field_simp
      nlinarith [mul_pos (by positivity : (0 : ℝ) < 2 * Real.pi) hr0]
    have hkk := pow_pos hk 2
    have habs : k ^ 2 / 4 ≤ |4 * Real.pi ^ 2 * r ^ 2 - k ^ 2| := by
      rw [abs_of_neg (by linarith)]; linarith
    have hk2 : k / 2 ≤ S := by
      rw [hS, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ k / 2)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have : S⁻¹ ≤ 2 / k := by
      rw [show (2 : ℝ) / k = (k / 2)⁻¹ by field_simp]
      exact inv_anti₀ (by positivity) hk2
    linarith

/-- `helmholtzBoundRadial` is integrable on `(0, ∞)` for `x₁ ≠ 0`. -/
theorem integrableOn_radial0 {k : ℝ} (hk : 0 < k) {x₁ : ℝ} (hx₁ : x₁ ≠ 0) :
    IntegrableOn (HelmholtzAngularSpectrum.helmholtzBoundRadial k x₁) (Ioi 0) := by
  have hπ := Real.pi_pos
  have hmeas := HelmholtzAngularSpectrum.measurable_helmholtzBoundRadial k x₁
  have hsplit : Ioi (0 : ℝ) = Ioc 0 (k / Real.pi) ∪ Ioi (k / Real.pi) :=
    (Ioc_union_Ioi_eq_Ioi (by positivity)).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · refine ((integrableOn_inv_sqrt hk).div_const 2).mono' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun r hr => ?_)
    rw [Real.norm_of_nonneg (by unfold HelmholtzAngularSpectrum.helmholtzBoundRadial; positivity),
      HelmholtzAngularSpectrum.helmholtzBoundRadial]
    have hs0 := Real.sqrt_nonneg (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)
    have hexp : Real.exp (-|x₁| * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg x₁])
    rw [div_eq_mul_inv, mul_inv, mul_comm (2⁻¹ : ℝ), ← div_eq_mul_inv]
    rw [div_eq_mul_inv (Real.sqrt _)⁻¹]
    have hi : 0 ≤ (Real.sqrt |4 * Real.pi ^ 2 * r ^ 2 - k ^ 2|)⁻¹ :=
      inv_nonneg.mpr (Real.sqrt_nonneg _)
    calc Real.exp (-|x₁| * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)) *
          ((Real.sqrt |4 * Real.pi ^ 2 * r ^ 2 - k ^ 2|)⁻¹ * 2⁻¹)
        ≤ 1 * ((Real.sqrt |4 * Real.pi ^ 2 * r ^ 2 - k ^ 2|)⁻¹ * 2⁻¹) := by gcongr
      _ = (Real.sqrt |4 * Real.pi ^ 2 * r ^ 2 - k ^ 2|)⁻¹ * 2⁻¹ := one_mul _
  · have hexpint := (exp_neg_integrableOn_Ioi (k / Real.pi)
      (by positivity : 0 < |x₁| * Real.pi)).div_const (2 * k)
    refine hexpint.mono' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr => ?_)
    have hr0 : 0 < r := lt_trans (by positivity) hr
    have hr' : k / Real.pi < r := hr
    have hkr : k < Real.pi * r := by rwa [div_lt_iff₀ hπ, mul_comm] at hr'
    have hsq : Real.pi * r ≤ Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.pi * r)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have habs : |4 * Real.pi ^ 2 * r ^ 2 - k ^ 2| = 4 * Real.pi ^ 2 * r ^ 2 - k ^ 2 :=
      abs_of_nonneg (by nlinarith)
    rw [Real.norm_of_nonneg (by unfold HelmholtzAngularSpectrum.helmholtzBoundRadial; positivity),
      HelmholtzAngularSpectrum.helmholtzBoundRadial, habs]
    have hexp : Real.exp (-|x₁| * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2)) ≤
        Real.exp (-(|x₁| * Real.pi) * r) :=
      Real.exp_le_exp.mpr (by nlinarith [abs_nonneg x₁])
    have hk2 : 2 * k ≤ 2 * Real.sqrt (4 * Real.pi ^ 2 * r ^ 2 - k ^ 2) := by linarith
    exact div_le_div₀ (Real.exp_pos _).le hexp (by positivity) hk2

/-- The dominating function is integrable on `ℝ` for `x₁ ≠ 0`. -/
theorem integrable_helmholtzBound2D {k : ℝ} (hk : 0 < k) {x₁ : ℝ} (hx₁ : x₁ ≠ 0) :
    Integrable (helmholtzBound2D k x₁) := by
  have h : helmholtzBound2D k x₁ =
      fun ξ : ℝ => HelmholtzAngularSpectrum.helmholtzBoundRadial k x₁ ‖ξ‖ :=
    funext (helmholtzBound2D_eq_radial k x₁)
  rw [h, integrable_fun_norm_addHaar (volume : Measure ℝ)
    (f := HelmholtzAngularSpectrum.helmholtzBoundRadial k x₁)]
  simp only [Module.finrank_self, Nat.sub_self, pow_zero, one_smul]
  exact integrableOn_radial0 hk hx₁

theorem integrable_angularSpectrum02 {k : ℝ} (hk : 0 < k) {x₁ : ℝ} (hx₁ : x₁ ≠ 0) :
    Integrable (angularSpectrum02 k x₁) := by
  refine (integrable_helmholtzBound2D hk hx₁).mono' ?_
    (Eventually.of_forall fun ξ => (norm_angularSpectrum02 k x₁ ξ).le)
  exact (by unfold angularSpectrum02 rate02; fun_prop :
    Measurable (angularSpectrum02 k x₁)).aestronglyMeasurable

end Bound

/-! ### The Weyl representation of the outgoing 2D Green function -/

section Weyl

theorem tendsto_angularSpectrum2DC {k : ℝ} (hk : 0 < k) (x₁ : ℝ) {ξ : ℝ}
    (hξ : |ξ| ≠ k / (2 * Real.pi)) :
    Tendsto (fun γ : ℝ => angularSpectrum2DC ((γ : ℂ) - (k : ℂ) * I) x₁ ξ) (𝓝[>] 0)
      (𝓝 (angularSpectrum02 k x₁ ξ)) := by
  have ht := rate02_ne_zero hk hξ
  have hφ : ContinuousAt (fun z : ℂ => Complex.exp (-((|x₁| : ℝ) : ℂ) * z) / (2 * z))
      (rate02 k ξ) :=
    (by fun_prop : ContinuousAt (fun z : ℂ => Complex.exp (-((|x₁| : ℝ) : ℂ) * z)) _).div
      (by fun_prop) (mul_ne_zero two_ne_zero ht)
  exact hφ.tendsto.comp (tendsto_rate2C hk ξ)

/-- **Weyl (angular-spectrum) representation of the outgoing 2D Green function:** for `k > 0`,
`x₁ ≠ 0` and every `x₀ ∈ ℝ`,
`Φ_k(x₀, x₁) = ∫_ℝ e^{2πi ξ x₀} e^{-|x₁| t(ξ)} / (2 t(ξ)) dξ`, with
`t(ξ) = √((4π²ξ² - k²)₊) - i √((k² - 4π²ξ²)₊)`. -/
theorem green2D_pt_eq_integral_angularSpectrum02 {k : ℝ} (hk : 0 < k) {x₁ : ℝ} (hx₁ : x₁ ≠ 0)
    (x₀ : ℝ) :
    green2D k (pt x₀ x₁) =
      ∫ ξ : ℝ, Complex.exp (((2 * Real.pi * (ξ * x₀) : ℝ) : ℂ) * I) * angularSpectrum02 k x₁ ξ := by
  have hlim : Tendsto (fun γ : ℝ => ∫ ξ : ℝ, Complex.exp (((2 * Real.pi * (ξ * x₀) : ℝ) : ℂ) * I) *
      angularSpectrum2DC ((γ : ℂ) - (k : ℂ) * I) x₁ ξ) (𝓝[>] 0)
      (𝓝 (∫ ξ : ℝ, Complex.exp (((2 * Real.pi * (ξ * x₀) : ℝ) : ℂ) * I) *
        angularSpectrum02 k x₁ ξ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (helmholtzBound2D k x₁) ?_ ?_
      (integrable_helmholtzBound2D hk hx₁) ?_
    · filter_upwards [self_mem_nhdsWithin] with γ hγ
      exact (by unfold angularSpectrum2DC rate2C; fun_prop : Measurable (fun ξ : ℝ =>
        Complex.exp (((2 * Real.pi * (ξ * x₀) : ℝ) : ℂ) * I) *
          angularSpectrum2DC ((γ : ℂ) - (k : ℂ) * I) x₁ ξ)).aestronglyMeasurable
    · refine Eventually.of_forall fun γ => ?_
      filter_upwards [ae_ne_ewald2 k] with ξ hξ
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact norm_angularSpectrum2DC_le_helmholtzBound2D γ hk x₁ hξ
    · filter_upwards [ae_ne_ewald2 k] with ξ hξ
      exact (tendsto_angularSpectrum2DC hk x₁ hξ).const_mul _
  have hweyl : (fun γ : ℝ => dampedGreen2D ((γ : ℂ) - I * k) (pt x₀ x₁)) =ᶠ[𝓝[>] 0]
      (fun γ : ℝ => ∫ ξ : ℝ, Complex.exp (((2 * Real.pi * (ξ * x₀) : ℝ) : ℂ) * I) *
        angularSpectrum2DC ((γ : ℂ) - (k : ℂ) * I) x₁ ξ) := by
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    rw [mul_comm I]
    exact dampedGreen2D_pt_eq_integral_angularSpectrum2DC (by simpa using hγ) hx₁ x₀
  exact tendsto_nhds_unique ((tendsto_dampedGreen2D hk (pt_ne_zero x₀ hx₁)).congr' hweyl) hlim

end Weyl

end MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D
