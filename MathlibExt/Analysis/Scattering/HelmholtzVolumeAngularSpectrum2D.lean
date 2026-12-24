/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D
public import MathlibExt.Analysis.Scattering.HelmholtzVolumeNearFieldBound

/-!
# Angular-spectrum representation of a 2D volume potential above its source, near-field bound

Rung AB4-R2d of the 2D far-to-near-field estimate (board packet AB4), the 2D counterpart of
`HelmholtzVolumeAngularSpectrum` and `HelmholtzVolumeNearFieldBound`. Rung R2c
(`HelmholtzAngularSpectrum2D`) proved the Weyl formula for the outgoing Green function
`Φ_k = green2D k` in coordinates `(x₀, x₁)`. Here it is integrated against a source
`s ∈ L¹(ℝ²)` vanishing on the half-plane `{y₁ > a}`: for `x₁ ≥ a + d`, `d > 0`,

  `u(x) = ∫ Φ_k(x - y) s(y) dy = ∫_ℝ e^{2πi ξ x₀} e^{-x₁ t(ξ)} / (2 t(ξ)) · ŝ(ξ) dξ`,

with `t(ξ) = √((4π²ξ² - k²)₊) - i √((k² - 4π²ξ²)₊)` and the **spectral factor**
`ŝ(ξ) = ∫ s(y) e^{-2πi ξ y₀} e^{y₁ t(ξ)} dy` (the Fourier transform of `s` at a point of the
complex Helmholtz quadric). Fubini is justified by the dominating function of R2c, uniform for
`x₁ - y₁ ≥ d`.

The frequency integral is then split at `|ξ| = K ≥ k/π`: if `|ŝ| ≤ E` on `|ξ| ≤ K` (to be
supplied from far-field data on `S¹`, rung R2e), the low frequencies give `E ∫ B_d`, and the
Paley–Wiener bound `|ŝ(ξ)| ≤ e^{a √((4π²ξ²-k²)₊)} ‖s‖₁` against the evanescent decay gives
`e^{-π d K/2} ‖s‖₁ ∫ B_{d/2}` for the rest, `B_d = helmholtzBound2D k d`.

## Main results

* `eq_pt`, `green2D_eq_integral_angularSpectrum02`: the Weyl formula for `green2D k z`, `z₁ ≠ 0`.
* `volumePotential2D_eq_integral_spectralFactor2D`: the angular-spectrum representation of the
  volume potential above its source.
* `norm_spectralFactor2D_le`: `|ŝ(ξ)| ≤ e^{a √((4π²ξ²-k²)₊)} ‖s‖₁`.
* `helmholtzBound2D_le_tail`: `B_d(ξ) ≤ e^{-π d K/2} B_{d/2}(ξ)` for `|ξ| > K ≥ k/π`.
* `norm_volumePotential2D_le`: the split near-field bound
  `|u(x)| ≤ E ∫ B_d + e^{-π d K/2} ‖s‖₁ ∫ B_{d/2}`, `0 ≤ a`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum2D

open MeasureTheory Set _root_.Complex Filter Topology Metric
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.HankelGreen2D
open MathlibExt.Analysis.Scattering.DampedGreenAngularSpectrum2D
open MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum2D

/-- The spectral factor `ŝ(ξ) = ∫ s(y) e^{-2πi ξ y₀} e^{y₁ t(ξ)} dy`. -/
def spectralFactor2D (k : ℝ) (s : R2 → ℂ) (ξ : ℝ) : ℂ :=
  ∫ y : R2, s y * Complex.exp (-(((2 * Real.pi * (ξ * y 0) : ℝ) : ℂ) * I)) *
    Complex.exp (((y 1 : ℝ) : ℂ) * rate02 k ξ)

/-! ### Coordinates -/

theorem eq_pt (z : R2) : z = pt (z 0) (z 1) := by
  ext i; fin_cases i <;> simp [pt]

/-- **Weyl formula for `green2D`:** for `k > 0` and `z₁ ≠ 0`,
`Φ_k(z) = ∫_ℝ e^{2πi ξ z₀} e^{-|z₁| t(ξ)}/(2 t(ξ)) dξ`. -/
theorem green2D_eq_integral_angularSpectrum02 {k : ℝ} (hk : 0 < k) {z : R2} (hz : z 1 ≠ 0) :
    green2D k z = ∫ ξ : ℝ, Complex.exp (((2 * Real.pi * (ξ * z 0) : ℝ) : ℂ) * I) *
      angularSpectrum02 k (z 1) ξ := by
  conv_lhs => rw [eq_pt z]
  exact green2D_pt_eq_integral_angularSpectrum02 hk hz _

/-! ### The volume potential above its source -/

/-- The dominating function decreases in `|x₁|`. -/
theorem helmholtzBound2D_le_of_le {k d x₁ : ℝ} (hd : 0 ≤ d) (h : d ≤ |x₁|) (ξ : ℝ) :
    helmholtzBound2D k x₁ ξ ≤ helmholtzBound2D k d ξ := by
  rw [helmholtzBound2D_eq_radial, helmholtzBound2D_eq_radial]
  exact HelmholtzVolumeAngularSpectrum.helmholtzBoundRadial_le_of_le hd h _

/-- **Angular-spectrum representation of a 2D volume potential:** for `k > 0`, `s ∈ L¹(ℝ²)`
vanishing on `{y₁ > a}`, and `x₁ ≥ a + d` with `d > 0`,
`∫ Φ_k(x - y) s(y) dy = ∫_ℝ e^{2πi ξ x₀} e^{-x₁ t(ξ)}/(2 t(ξ)) ŝ(ξ) dξ`. -/
theorem volumePotential2D_eq_integral_spectralFactor2D {k : ℝ} (hk : 0 < k) {s : R2 → ℂ}
    (hs : Integrable s) {a d : ℝ} (hd : 0 < d) (hsupp : ∀ y : R2, a < y 1 → s y = 0) {x : R2}
    (hx : a + d ≤ x 1) :
    volumePotential2D k s x =
      ∫ ξ : ℝ, Complex.exp (((2 * Real.pi * (ξ * x 0) : ℝ) : ℂ) * I) *
        (Complex.exp (-((x 1 : ℝ) : ℂ) * rate02 k ξ) / (2 * rate02 k ξ)) *
          spectralFactor2D k s ξ := by
  set F : R2 → ℝ → ℂ := fun y ξ => s y *
    (Complex.exp (((2 * Real.pi * (ξ * (x 0 - y 0)) : ℝ) : ℂ) * I) *
      angularSpectrum02 k (x 1 - y 1) ξ) with hFdef
  have hsep : ∀ y : R2, s y ≠ 0 → d ≤ x 1 - y 1 := fun y hy => by
    by_contra h; exact hy (hsupp y (by linarith))
  -- step 1: insert the Weyl formula under the `y` integral
  have h1 : volumePotential2D k s x = ∫ y : R2, ∫ ξ : ℝ, F y ξ := by
    unfold volumePotential2D
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : s y = 0
    · simp [hFdef, hy]
    have hz : (x - y) 1 ≠ 0 := by
      have := hsep y hy; simp only [PiLp.sub_apply]; linarith
    simp only [hFdef]
    rw [integral_const_mul, mul_comm, green2D_eq_integral_angularSpectrum02 hk hz]
    simp only [PiLp.sub_apply]
  -- step 2: Fubini
  have hbound : ∀ y ξ, ‖F y ξ‖ ≤ ‖s y‖ * helmholtzBound2D k d ξ := by
    intro y ξ
    by_cases hy : s y = 0
    · simp [hFdef, hy]
    simp only [hFdef]
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_angularSpectrum02]
    have := hsep y hy
    exact mul_le_mul_of_nonneg_left
      (helmholtzBound2D_le_of_le hd.le (by rw [abs_of_pos (by linarith)]; exact this) _)
      (norm_nonneg _)
  have hmeas : AEStronglyMeasurable (Function.uncurry F)
      ((volume : Measure R2).prod (volume : Measure ℝ)) := by
    have hm : Measurable (fun p : R2 × ℝ =>
        Complex.exp (((2 * Real.pi * (p.2 * (x 0 - p.1 0)) : ℝ) : ℂ) * I) *
          angularSpectrum02 k (x 1 - p.1 1) p.2) := by
      unfold angularSpectrum02 rate02; fun_prop
    exact hs.aestronglyMeasurable.comp_fst.mul hm.aestronglyMeasurable
  have hint : Integrable (Function.uncurry F) ((volume : Measure R2).prod (volume : Measure ℝ)) :=
    (hs.norm.mul_prod (integrable_helmholtzBound2D hk hd.ne')).mono' hmeas
      (Eventually.of_forall fun p => hbound p.1 p.2)
  rw [h1, integral_integral_swap hint]
  -- step 3: factor the `y` integral
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [spectralFactor2D, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : s y = 0
  · simp [hFdef, hy]
  have hpos : 0 < x 1 - y 1 := by linarith [hsep y hy]
  simp only [hFdef, angularSpectrum02, abs_of_pos hpos]
  rw [show (((2 * Real.pi * (ξ * (x 0 - y 0)) : ℝ) : ℂ) * I) =
      ((2 * Real.pi * (ξ * x 0) : ℝ) : ℂ) * I - ((2 * Real.pi * (ξ * y 0) : ℝ) : ℂ) * I by
    push_cast; ring]
  exact HelmholtzVolumeAngularSpectrum.exp_factor _ _ _ _ _ _

/-- **Paley–Wiener side:** for `s ∈ L¹` vanishing on `{y₁ > a}`,
`|ŝ(ξ)| ≤ e^{a √((4π²ξ²-k²)₊)} ‖s‖₁`. -/
theorem norm_spectralFactor2D_le (k : ℝ) {s : R2 → ℂ} (hs : Integrable s) {a : ℝ}
    (hsupp : ∀ y : R2, a < y 1 → s y = 0) (ξ : ℝ) :
    ‖spectralFactor2D k s ξ‖ ≤
      Real.exp (a * Real.sqrt (4 * Real.pi ^ 2 * ξ ^ 2 - k ^ 2)) * ∫ y : R2, ‖s y‖ := by
  rw [spectralFactor2D, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hs.norm.const_mul _) (Eventually.of_forall fun y => ?_)
  by_cases hy : s y = 0
  · simp [hy]
  have hya : y 1 ≤ a := by by_contra h; exact hy (hsupp y (by linarith))
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
  have h0 : (-(((2 * Real.pi * (ξ * y 0) : ℝ) : ℂ) * I)).re = 0 := by simp
  have h1 : (((y 1 : ℝ) : ℂ) * rate02 k ξ).re =
      y 1 * Real.sqrt (4 * Real.pi ^ 2 * ξ ^ 2 - k ^ 2) := by
    rw [re_ofReal_mul, rate02_re]
  rw [h0, h1, Real.exp_zero, mul_one, mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right hya (Real.sqrt_nonneg _)

/-! ### The split near-field bound -/

/-- **Evanescent tail:** for `|ξ| > K ≥ k/π` and `d > 0`, `B_d(ξ) ≤ e^{-π d K/2} B_{d/2}(ξ)`. -/
theorem helmholtzBound2D_le_tail {k d K ξ : ℝ} (hk : 0 < k) (hd : 0 < d) (hK : k / Real.pi ≤ K)
    (hξ : K < |ξ|) :
    helmholtzBound2D k d ξ ≤ Real.exp (-(Real.pi * d * K / 2)) * helmholtzBound2D k (d / 2) ξ := by
  rw [helmholtzBound2D_eq_radial, helmholtzBound2D_eq_radial]
  exact HelmholtzVolumeNearFieldBound.helmholtzBoundRadial_le_tail hk hd hK
    (by rwa [Real.norm_eq_abs])

/-- **Split near-field bound:** for `k > 0`, `s ∈ L¹(ℝ²)` vanishing on `{y₁ > a}` with `0 ≤ a`,
`x₁ ≥ a + d`, `d > 0`, `K ≥ k/π` and `|ŝ(ξ)| ≤ E` on `|ξ| ≤ K`,
`|u(x)| ≤ E ∫ B_d + e^{-π d K/2} ‖s‖₁ ∫ B_{d/2}`, `u = volumePotential2D k s`. -/
theorem norm_volumePotential2D_le {k : ℝ} (hk : 0 < k) {s : R2 → ℂ} (hs : Integrable s)
    {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (hsupp : ∀ y : R2, a < y 1 → s y = 0) {x : R2}
    (hx : a + d ≤ x 1) {K E : ℝ} (hK : k / Real.pi ≤ K)
    (hE : ∀ ξ : ℝ, |ξ| ≤ K → ‖spectralFactor2D k s ξ‖ ≤ E) :
    ‖volumePotential2D k s x‖ ≤
      E * (∫ ξ : ℝ, helmholtzBound2D k d ξ) +
        Real.exp (-(Real.pi * d * K / 2)) * (∫ y : R2, ‖s y‖) *
          ∫ ξ : ℝ, helmholtzBound2D k (d / 2) ξ := by
  have hπ := Real.pi_pos
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hE 0 (by simpa using hK0))
  have hx0 : 0 ≤ x 1 := by linarith
  have hL : 0 ≤ ∫ y : R2, ‖s y‖ := integral_nonneg fun _ => norm_nonneg _
  have hB : ∀ c ξ, 0 ≤ helmholtzBound2D k c ξ := fun c ξ => by
    unfold helmholtzBound2D; positivity
  rw [volumePotential2D_eq_integral_spectralFactor2D hk hs hd hsupp hx]
  set C := Real.exp (-(Real.pi * d * K / 2)) * ∫ y : R2, ‖s y‖ with hC
  have hC0 : 0 ≤ C := by positivity
  have hint : Integrable (fun ξ : ℝ => E * helmholtzBound2D k d ξ +
      C * helmholtzBound2D k (d / 2) ξ) :=
    ((integrable_helmholtzBound2D hk hd.ne').const_mul E).add
      ((integrable_helmholtzBound2D hk (by positivity : d / 2 ≠ 0)).const_mul C)
  refine (norm_integral_le_of_norm_le hint (Eventually.of_forall fun ξ => ?_)).trans
    (le_of_eq ?_)
  · have hA : Complex.exp (-((x 1 : ℝ) : ℂ) * rate02 k ξ) / (2 * rate02 k ξ) =
        angularSpectrum02 k (x 1) ξ := by
      rw [angularSpectrum02, abs_of_nonneg hx0]
    rw [hA, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_angularSpectrum02]
    rcases le_or_gt |ξ| K with hξ | hξ
    · have h1 := helmholtzBound2D_le_of_le (k := k) hd.le
        (by rw [abs_of_nonneg hx0]; linarith) ξ
      have h2 := hE ξ hξ
      have := mul_nonneg hC0 (hB (d / 2) ξ)
      calc helmholtzBound2D k (x 1) ξ * ‖spectralFactor2D k s ξ‖
          ≤ helmholtzBound2D k d ξ * E :=
            mul_le_mul h1 h2 (norm_nonneg _) (hB _ _)
        _ ≤ _ := by linarith [mul_comm E (helmholtzBound2D k d ξ)]
    · have hPW := norm_spectralFactor2D_le k hs hsupp ξ
      set S := Real.sqrt (4 * Real.pi ^ 2 * ξ ^ 2 - k ^ 2) with hS
      have hS0 : 0 ≤ S := Real.sqrt_nonneg _
      -- `B_{x₁} e^{aS} ≤ B_d`
      have hmove : helmholtzBound2D k (x 1) ξ * Real.exp (a * S) ≤ helmholtzBound2D k d ξ := by
        unfold helmholtzBound2D
        rw [← hS, abs_of_nonneg hx0, abs_of_pos hd, div_mul_eq_mul_div, ← Real.exp_add]
        refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
        nlinarith
      have htail := helmholtzBound2D_le_tail hk hd hK hξ
      have := mul_nonneg hE0 (hB d ξ)
      calc helmholtzBound2D k (x 1) ξ * ‖spectralFactor2D k s ξ‖
          ≤ helmholtzBound2D k (x 1) ξ * (Real.exp (a * S) * ∫ y : R2, ‖s y‖) :=
            mul_le_mul_of_nonneg_left hPW (hB _ _)
        _ = helmholtzBound2D k (x 1) ξ * Real.exp (a * S) * ∫ y : R2, ‖s y‖ := by ring
        _ ≤ helmholtzBound2D k d ξ * ∫ y : R2, ‖s y‖ :=
            mul_le_mul_of_nonneg_right hmove hL
        _ ≤ Real.exp (-(Real.pi * d * K / 2)) * helmholtzBound2D k (d / 2) ξ *
              ∫ y : R2, ‖s y‖ :=
            mul_le_mul_of_nonneg_right htail hL
        _ = C * helmholtzBound2D k (d / 2) ξ := by rw [hC]; ring
        _ ≤ _ := by linarith
  · rw [integral_add ((integrable_helmholtzBound2D hk hd.ne').const_mul E)
      ((integrable_helmholtzBound2D hk (by positivity : d / 2 ≠ 0)).const_mul C),
      integral_const_mul, integral_const_mul]

end MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum2D
