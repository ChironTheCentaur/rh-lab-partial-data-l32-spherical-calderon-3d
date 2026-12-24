/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D

/-!
# An explicit threshold for the Bukhgeim CGO remainder (AB4 rung R8, part 1)

`BukhgeimUniformConstants2D.exists_norm_cgoOp_le_unif` produces the threshold `T` with
`‖S_τ‖ ≤ 1/2` for `|τ| ≥ T` from the compactness limit `‖A_τ ∂⁻¹‖ → 0`
(`BukhgeimUniqueness2D.tendsto_opNorm_twistedDbarInv_comp_dInv`), so `T` is an existential. This
file proves the limit with a rate,

  `‖A_τ ∂⁻¹‖ ≤ thresholdConst ρ · |τ|^{-1/11}`   for `|τ| ≥ 1`, every centre `z₀`,

and hence the explicit threshold `T = cgoThreshold ρ M = max 1 ((2 Q M)¹¹)`.

Route (no compactness). Split the kernel of `∂⁻¹` at scale `t = |τ|^{-1/11}` with the Lipschitz
radial cut `φ_t(r) = clamp((r/t) - 1)`:

* the near part `(1 - φ_t) / (π z̄)` is dominated by the Coulomb kernel cut at `2t`, so its
  Schur constant is `4t` (`isSchurKernel_nearKer`);
* the far part `φ_t(|v|) / (π v̄)` is bounded by `1/(πt)` and `2/(πt²)`-Lipschitz
  (`farFun`), so `u = F y` is bounded and Lipschitz with constants `‖y‖₁` times those;
* a Lipschitz cutoff `χ` (`= 1` on `D_{ρ-h}`, `0` off `D_{ρ-h/2}`, `h = ρt⁴/2`) puts `χ u` in the
  a priori class `IsLipB` of rung R5, where the uniform Bukhgeim decay
  `decayConst ρ (M + 1) C |τ|^{-6/11}` applies; the collar `(1 - χ) u` costs
  `sup |u| · √(area of the collar)`.

The three terms are `16ρt`, `4ρ³t` and `t^{-5} D₀ |τ|^{-6/11} = D₀ t`.

* `norm_twistedDbarInv_comp_dInv_le`: the rate.
* `norm_cgoOp_le_explicit`: `‖S_τ‖ ≤ 1/2` for `|τ| ≥ cgoThreshold ρ M`, every potential `|V| ≤ M`.
* `integral_norm_sq_le_of_pairing_explicit`: rung R4 with uniform constants
  (`exists_integral_norm_sq_le_of_pairing_unif`) with the explicit threshold in place of `∃ T`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Real Complex
open scoped ComplexConjugate ENNReal NNReal
open MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D
open MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D
open MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D
open MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D
open MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D
open MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D
open MathlibExt.Analysis.Scattering.BukhgeimQuantitativeStationaryPhase2D
open MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveStabilityAssembly2D

namespace MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D

/-! ### Clamped cutoffs -/

section Clamp

/-- Clamp to `[0, 1]`. -/
def clamp01 (x : ℝ) : ℝ := min 1 (max 0 x)

theorem clamp01_nonneg (x : ℝ) : 0 ≤ clamp01 x := le_min zero_le_one (le_max_left _ _)

theorem clamp01_le_one (x : ℝ) : clamp01 x ≤ 1 := min_le_left _ _

theorem clamp01_of_nonpos {x : ℝ} (hx : x ≤ 0) : clamp01 x = 0 := by
  rw [clamp01, max_eq_left hx, min_eq_right zero_le_one]

theorem clamp01_of_one_le {x : ℝ} (hx : 1 ≤ x) : clamp01 x = 1 := by
  rw [clamp01, max_eq_right (zero_le_one.trans hx), min_eq_left hx]

theorem clamp01_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : clamp01 x ≤ x := by
  rw [clamp01, max_eq_right hx]; exact min_le_right _ _

theorem abs_clamp01_sub_le (x y : ℝ) : |clamp01 x - clamp01 y| ≤ |x - y| := by
  unfold clamp01
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_comm 0 x, max_comm 0 y]
  exact max_le (abs_nonneg _) (abs_max_sub_max_le_abs _ _ _)

/-- The radial cut `φ_t(r) = clamp(r/t - 1)`: `0` for `r ≤ t`, `1` for `r ≥ 2t`. -/
def radCut (t r : ℝ) : ℝ := clamp01 (r / t - 1)

theorem radCut_nonneg (t r : ℝ) : 0 ≤ radCut t r := clamp01_nonneg _

theorem radCut_le_one (t r : ℝ) : radCut t r ≤ 1 := clamp01_le_one _

theorem radCut_of_le {t r : ℝ} (ht : 0 < t) (hr : r ≤ t) : radCut t r = 0 :=
  clamp01_of_nonpos (by rw [sub_nonpos, div_le_one ht]; exact hr)

theorem radCut_of_ge {t r : ℝ} (ht : 0 < t) (hr : 2 * t ≤ r) : radCut t r = 1 :=
  clamp01_of_one_le (by rw [le_sub_iff_add_le, le_div_iff₀ ht]; linarith)

theorem radCut_le {t r : ℝ} (ht : 0 < t) (hr : t ≤ r) : radCut t r ≤ (r - t) / t := by
  have h : 0 ≤ r / t - 1 := by rw [sub_nonneg, le_div_iff₀ ht]; linarith
  refine (clamp01_le_self_of_nonneg h).trans (le_of_eq ?_)
  field_simp

theorem abs_radCut_sub_le {t : ℝ} (ht : 0 < t) (r s : ℝ) :
    |radCut t r - radCut t s| ≤ |r - s| / t := by
  refine (abs_clamp01_sub_le _ _).trans (le_of_eq ?_)
  rw [show r / t - 1 - (s / t - 1) = (r - s) / t by ring, abs_div, abs_of_pos ht]

end Clamp

/-! ### The far part of the kernel of `∂⁻¹` -/

section Far

variable {t : ℝ}

/-- The far part `φ_t(|v|) / (π v̄)` of the kernel `1 / (π v̄)` of `∂⁻¹`. -/
def farFun (t : ℝ) (v : ℂ) : ℂ := ((radCut t ‖v‖ : ℝ) : ℂ) * ((π : ℂ) * conj v)⁻¹

theorem farFun_of_le (ht : 0 < t) {v : ℂ} (hv : ‖v‖ ≤ t) : farFun t v = 0 := by
  rw [farFun, radCut_of_le ht hv, Complex.ofReal_zero, zero_mul]

theorem norm_farFun_eq (v : ℂ) : ‖farFun t v‖ = radCut t ‖v‖ * (π * ‖v‖)⁻¹ := by
  rw [farFun, norm_mul, Complex.norm_real, Real.norm_of_nonneg (radCut_nonneg _ _), norm_inv,
    norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg pi_pos.le]

/-- `‖φ_t(|v|)/(π v̄)‖ ≤ (|v| - t)/(π t |v|)` beyond `t`. -/
theorem norm_farFun_le_of_lt (ht : 0 < t) {v : ℂ} (hv : t < ‖v‖) :
    ‖farFun t v‖ ≤ (‖v‖ - t) / (π * t * ‖v‖) := by
  rw [norm_farFun_eq]
  have hv0 : 0 < ‖v‖ := ht.trans hv
  calc radCut t ‖v‖ * (π * ‖v‖)⁻¹ ≤ (‖v‖ - t) / t * (π * ‖v‖)⁻¹ :=
        mul_le_mul_of_nonneg_right (radCut_le ht hv.le) (by positivity)
    _ = (‖v‖ - t) / (π * t * ‖v‖) := by field_simp

theorem norm_farFun_le (ht : 0 < t) (v : ℂ) : ‖farFun t v‖ ≤ (π * t)⁻¹ := by
  by_cases hv : ‖v‖ ≤ t
  · rw [farFun_of_le ht hv, norm_zero]; positivity
  · push Not at hv
    rw [norm_farFun_eq]
    have hv0 : 0 < ‖v‖ := ht.trans hv
    calc radCut t ‖v‖ * (π * ‖v‖)⁻¹ ≤ 1 * (π * t)⁻¹ := by
          refine mul_le_mul (radCut_le_one _ _) ?_ (by positivity) zero_le_one
          exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hv.le pi_pos.le)
      _ = (π * t)⁻¹ := one_mul _

/-- One side of the Lipschitz bound: from inside `B_t` to outside. -/
theorem norm_farFun_le_of_inner (ht : 0 < t) {a b : ℂ} (ha : ‖a‖ ≤ t) :
    ‖farFun t b‖ ≤ 2 / (π * t ^ 2) * ‖a - b‖ := by
  by_cases hb : ‖b‖ ≤ t
  · rw [farFun_of_le ht hb, norm_zero]; positivity
  · push Not at hb
    have hb0 : 0 < ‖b‖ := ht.trans hb
    have hab : ‖b‖ - t ≤ ‖a - b‖ := by
      have := norm_sub_norm_le b a
      rw [norm_sub_rev] at this; linarith
    have h1 : π * t ^ 2 ≤ π * t * ‖b‖ := by
      rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hb.le (by positivity)
    calc ‖farFun t b‖ ≤ (‖b‖ - t) / (π * t * ‖b‖) := norm_farFun_le_of_lt ht hb
      _ ≤ ‖a - b‖ / (π * t * ‖b‖) := div_le_div_of_nonneg_right hab (by positivity)
      _ ≤ ‖a - b‖ / (π * t ^ 2) := div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) h1
      _ ≤ 2 * ‖a - b‖ / (π * t ^ 2) :=
          div_le_div_of_nonneg_right (by linarith [norm_nonneg (a - b)]) (by positivity)
      _ = 2 / (π * t ^ 2) * ‖a - b‖ := by ring

/-- The far kernel is `2/(π t²)`-Lipschitz. -/
theorem dist_farFun_le (ht : 0 < t) (a b : ℂ) :
    ‖farFun t a - farFun t b‖ ≤ 2 / (π * t ^ 2) * ‖a - b‖ := by
  by_cases ha : ‖a‖ ≤ t
  · rw [farFun_of_le ht ha, zero_sub, norm_neg]; exact norm_farFun_le_of_inner ht ha
  by_cases hb : ‖b‖ ≤ t
  · rw [farFun_of_le ht hb, sub_zero, norm_sub_rev a b]; exact norm_farFun_le_of_inner ht hb
  push Not at ha hb
  have ha0 : 0 < ‖a‖ := ht.trans ha
  have hb0 : 0 < ‖b‖ := ht.trans hb
  have ha0' : a ≠ 0 := norm_pos_iff.1 ha0
  have hb0' : b ≠ 0 := norm_pos_iff.1 hb0
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_pos.ne'
  have hca : conj a ≠ 0 := (map_ne_zero _).2 ha0'
  have hcb : conj b ≠ 0 := (map_ne_zero _).2 hb0'
  have hsplit : farFun t a - farFun t b =
      ((radCut t ‖a‖ - radCut t ‖b‖ : ℝ) : ℂ) * ((π : ℂ) * conj a)⁻¹ +
        ((radCut t ‖b‖ : ℝ) : ℂ) * (conj (b - a) * ((π : ℂ) * conj a * conj b)⁻¹) := by
    simp only [farFun, map_sub, Complex.ofReal_sub]
    field_simp
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_inv, Complex.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg pi_pos.le]
  rw [Real.norm_of_nonneg (radCut_nonneg _ _), norm_sub_rev b a]
  have h1 : ‖radCut t ‖a‖ - radCut t ‖b‖‖ ≤ ‖a - b‖ / t := by
    rw [Real.norm_eq_abs]
    exact (abs_radCut_sub_le ht _ _).trans
      (div_le_div_of_nonneg_right (abs_norm_sub_norm_le a b) ht.le)
  have h2 : (π * ‖a‖)⁻¹ ≤ (π * t)⁻¹ :=
    inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left ha.le pi_pos.le)
  have h3 : (π * ‖a‖ * ‖b‖)⁻¹ ≤ (π * t ^ 2)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    rw [sq, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ha.le pi_pos.le) hb.le ht.le (by positivity)
  have e1 : ‖radCut t ‖a‖ - radCut t ‖b‖‖ * (π * ‖a‖)⁻¹ ≤ ‖a - b‖ / t * (π * t)⁻¹ :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have e2 : radCut t ‖b‖ * (‖a - b‖ * (π * ‖a‖ * ‖b‖)⁻¹) ≤ 1 * (‖a - b‖ * (π * t ^ 2)⁻¹) :=
    mul_le_mul (radCut_le_one _ _) (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
      (by positivity) zero_le_one
  have e3 : ‖a - b‖ / t * (π * t)⁻¹ + 1 * (‖a - b‖ * (π * t ^ 2)⁻¹) =
      2 / (π * t ^ 2) * ‖a - b‖ := by
    field_simp; ring
  linarith

theorem continuous_farFun (ht : 0 < t) : Continuous (farFun t) := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (2 / (π * t ^ 2)))
    fun a b => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  exact dist_farFun_le ht a b

end Far

/-! ### Splitting `∂⁻¹` into a near and a far part -/

section Split

variable {ρ t : ℝ}

theorem continuous_radCut (t : ℝ) : Continuous (radCut t) :=
  continuous_const.min (continuous_const.max ((continuous_id.div_const t).sub continuous_const))

/-- The near part `(1 - φ_t(|z - ζ|)) / (π (z - ζ)‾)` of the kernel of `∂⁻¹`. -/
def nearKer (t : ℝ) (p : ℂ × ℂ) : ℂ :=
  ((1 - radCut t (dist p.1 p.2) : ℝ) : ℂ) * conjCauchyKernel p

theorem conjCauchyKernel_eq (t : ℝ) (p : ℂ × ℂ) :
    conjCauchyKernel p = nearKer t p + farFun t (p.1 - p.2) := by
  simp only [nearKer, farFun, conjCauchyKernel, dist_eq_norm, Complex.ofReal_sub,
    Complex.ofReal_one, map_sub]
  ring

theorem conjCauchyKernel_eq' (t : ℝ) (z w : ℂ) :
    conjCauchyKernel (z, w) = nearKer t (z, w) + farFun t (z - w) :=
  conjCauchyKernel_eq t (z, w)

theorem measurable_nearKer (t : ℝ) : Measurable (nearKer t) :=
  (Complex.measurable_ofReal.comp
    (continuous_const.sub ((continuous_radCut t).comp continuous_dist)).measurable).mul
    isCauchyType_conjCauchyKernel.meas

/-- **The near part has Schur constant `4t`**: it is dominated by the Coulomb kernel cut at
distance `2t`. -/
theorem isSchurKernel_nearKer (ht : 0 < t) (ρ : ℝ) :
    IsSchurKernel (μD ρ) (nearKer t) (Real.toNNReal (2 * (2 * t))) := by
  refine isSchurKernel_of_le_coulombCut (measurable_nearKer t).aestronglyMeasurable
    fun z _ ζ _ => ?_
  by_cases hp : dist z ζ < 2 * t
  · rw [coulombCut, indicator_of_mem (show (z, ζ) ∈ {q : ℂ × ℂ | dist q.1 q.2 < 2 * t} from hp),
      ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [nearKer, norm_mul, norm_conjCauchyKernel, Complex.norm_real, Real.norm_eq_abs]
    have h0 := radCut_nonneg t (dist z ζ)
    have h1 := radCut_le_one t (dist z ζ)
    have habs : |1 - radCut t (dist z ζ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc |1 - radCut t (dist z ζ)| * (π⁻¹ * (dist z ζ)⁻¹)
        ≤ 1 * (π⁻¹ * (dist z ζ)⁻¹) := mul_le_mul_of_nonneg_right habs (by positivity)
      _ = π⁻¹ * (dist z ζ)⁻¹ := one_mul _
  · push Not at hp
    rw [nearKer, radCut_of_ge ht hp, sub_self, Complex.ofReal_zero, zero_mul, eNorm_zero]
    exact zero_le

/-- The far part applied to `y`: `u(ζ) = ∫_{D_ρ} φ_t(|ζ - w|) / (π (ζ - w)‾) y(w) dw`. -/
def uFun (ρ t : ℝ) (y : ℂ → ℂ) (ζ : ℂ) : ℂ := ∫ w, farFun t (ζ - w) * y w ∂μD ρ

theorem integrable_farFun_mul (ht : 0 < t) {y : ℂ → ℂ} (hy : Integrable y (μD ρ)) (ζ : ℂ) :
    Integrable (fun w => farFun t (ζ - w) * y w) (μD ρ) :=
  hy.bdd_mul ((continuous_farFun ht).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun _ => norm_farFun_le ht _)

theorem norm_uFun_le (ht : 0 < t) {y : ℂ → ℂ} (hy : Integrable y (μD ρ)) (ζ : ℂ) :
    ‖uFun ρ t y ζ‖ ≤ (π * t)⁻¹ * ∫ w, ‖y w‖ ∂μD ρ := by
  unfold uFun
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (hy.norm.const_mul _) (Eventually.of_forall fun w => ?_)
  simp only [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_farFun_le ht _) (norm_nonneg _)

theorem norm_uFun_sub_le (ht : 0 < t) {y : ℂ → ℂ} (hy : Integrable y (μD ρ)) (a b : ℂ) :
    ‖uFun ρ t y a - uFun ρ t y b‖ ≤ 2 / (π * t ^ 2) * (∫ w, ‖y w‖ ∂μD ρ) * ‖a - b‖ := by
  unfold uFun
  rw [← integral_sub (integrable_farFun_mul ht hy a) (integrable_farFun_mul ht hy b)]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [show 2 / (π * t ^ 2) * (∫ w, ‖y w‖ ∂μD ρ) * ‖a - b‖ =
      ∫ w, 2 / (π * t ^ 2) * ‖a - b‖ * ‖y w‖ ∂μD ρ by rw [integral_const_mul]; ring]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (hy.norm.const_mul _) (Eventually.of_forall fun w => ?_)
  simp only
  rw [← sub_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h := dist_farFun_le ht (a - w) (b - w)
  rwa [sub_sub_sub_cancel_right] at h

theorem continuous_uFun (ht : 0 < t) {y : ℂ → ℂ} (hy : Integrable y (μD ρ)) :
    Continuous (uFun ρ t y) := by
  refine (LipschitzWith.of_dist_le_mul
    (K := Real.toNNReal (2 / (π * t ^ 2) * ∫ w, ‖y w‖ ∂μD ρ)) fun a b => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by
    have : 0 ≤ ∫ w, ‖y w‖ ∂μD ρ := integral_nonneg fun _ => norm_nonneg _
    positivity)]
  exact norm_uFun_sub_le ht hy a b

end Split

/-! ### The collar cutoff -/

section Collar

variable {ρ h : ℝ}

/-- `χ(ζ) = clamp(2(ρ - |ζ|)/h - 1)`: `1` on `D̄_{ρ-h}`, `0` outside `D_{ρ-h/2}`. -/
def collarCut (ρ h : ℝ) (ζ : ℂ) : ℝ := clamp01 (2 * (ρ - ‖ζ‖) / h - 1)

theorem abs_collarCut_sub_le (hh : 0 < h) (a b : ℂ) :
    |collarCut ρ h a - collarCut ρ h b| ≤ 2 / h * ‖a - b‖ := by
  refine (abs_clamp01_sub_le _ _).trans ?_
  rw [show 2 * (ρ - ‖a‖) / h - 1 - (2 * (ρ - ‖b‖) / h - 1) = 2 / h * (‖b‖ - ‖a‖) by ring,
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / h)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [norm_sub_rev a b]
  exact abs_norm_sub_norm_le b a

theorem collarCut_of_le (hh : 0 < h) {ζ : ℂ} (hζ : ‖ζ‖ ≤ ρ - h) : collarCut ρ h ζ = 1 :=
  clamp01_of_one_le (by rw [le_sub_iff_add_le, le_div_iff₀ hh]; linarith)

theorem collarCut_of_ge (hh : 0 < h) {ζ : ℂ} (hζ : ρ - h / 2 ≤ ‖ζ‖) : collarCut ρ h ζ = 0 :=
  clamp01_of_nonpos (by rw [sub_nonpos, div_le_one hh]; linarith)

theorem lipschitzWith_collarCut (hh : 0 < h) :
    LipschitzWith (Real.toNNReal (2 / h)) (fun ζ => ((collarCut ρ h ζ : ℝ) : ℂ)) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity), ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact abs_collarCut_sub_le hh a b

theorem norm_collarCut_le (ζ : ℂ) : ‖((collarCut ρ h ζ : ℝ) : ℂ)‖ ≤ (1 : ℝ≥0) := by
  have h0 : 0 ≤ collarCut ρ h ζ := clamp01_nonneg _
  rw [Complex.norm_real, Real.norm_of_nonneg h0, NNReal.coe_one]
  exact clamp01_le_one _

theorem norm_collarCut_le' (ζ : ℂ) : ‖((collarCut ρ h ζ : ℝ) : ℂ)‖ ≤ 1 := by
  have h := norm_collarCut_le (ρ := ρ) (h := h) ζ
  rwa [NNReal.coe_one] at h

theorem norm_one_sub_collarCut_le (ζ : ℂ) : ‖(1 : ℂ) - ((collarCut ρ h ζ : ℝ) : ℂ)‖ ≤ 1 := by
  have h0 : 0 ≤ collarCut ρ h ζ := clamp01_nonneg _
  have h1 : collarCut ρ h ζ ≤ 1 := clamp01_le_one _
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem tsupport_collarCut_mul_subset (hh : 0 < h) (g : ℂ → ℂ) :
    tsupport (fun ζ => ((collarCut ρ h ζ : ℝ) : ℂ) * g ζ) ⊆ disc ρ := by
  refine (closure_minimal (s := Function.support _) (t := Metric.closedBall 0 (ρ - h / 2))
    (fun ζ hζ => ?_) Metric.isClosed_closedBall).trans
    (Metric.closedBall_subset_ball (by linarith))
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push Not at hlt
  exact hζ (by simp only; rw [collarCut_of_ge hh hlt.le, Complex.ofReal_zero, zero_mul])

end Collar

/-! ### Uniform decay of `A_τ` on the class -/

/-- `‖A_τ f‖ ≤ decayConst ρ (M + 1) C |τ|^{-6/11}` for every `f` of the class `IsLipB ρ C M`. -/
theorem norm_twistedDbarInv_le_unif {ρ : ℝ} (hρ : 0 < ρ) {C : ℝ≥0} {M : ℝ} {f : ℂ → ℂ}
    (hf : IsLipB ρ C M f) {τ : ℝ} (hτ : 1 ≤ |τ|) (z₀ : ℂ) (y : Lp ℂ 2 (μD ρ))
    (hy : y =ᵐ[μD ρ] f) :
    ‖twistedDbarInv ρ z₀ τ y‖ ≤ decayConst ρ (M + 1) C * |τ| ^ (-(6 / 11 : ℝ)) := by
  have hM := hf.nonneg
  have hd : 0 ≤ decayConst ρ (M + 1) C := decayConst_nonneg hρ.le (by linarith) C.2
  have h := eLpNorm_cauchyT_phase_le_unif hρ hf (σ := -τ) (by rwa [abs_neg]) z₀
  rw [abs_neg] at h
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (le_of_eq ?_) h)
  refine eLpNorm_congr_ae ((twistedDbarInv_ae_eq ρ z₀ τ y).trans
    (Eventually.of_forall fun z => ?_))
  simp only [cauchyT, kernelApply]
  refine integral_congr_ae ?_
  filter_upwards [hy] with ζ hζ
  rw [hζ, mul_assoc]

theorem decayConst_mono {ρ M₁ M₂ N₁ N₂ : ℝ} (hρ : 0 ≤ ρ) (hM : M₁ ≤ M₂) (hN : N₁ ≤ N₂) :
    decayConst ρ M₁ N₁ ≤ decayConst ρ M₂ N₂ := by
  have := radialConst_nonneg
  unfold decayConst
  gcongr

theorem decayConst_div {ρ M N s : ℝ} (hs : s ≠ 0) :
    decayConst ρ (M / s) (N / s) = decayConst ρ M N / s := by
  unfold decayConst
  field_simp

theorem norm_oneLp_le {ρ : ℝ} (hρ : 0 ≤ ρ) : ‖oneLp ρ‖ ≤ √π * ρ := by
  rw [oneLp, Lp.norm_toLp]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((eLpNorm_le_of_bound hρ
    aestronglyMeasurable_const zero_le_one (fun _ => by simp)).trans (le_of_eq ?_))
  rw [one_mul]

/-! ### The rate for `A_τ ∂⁻¹` -/

section Rate

variable {ρ : ℝ}

/-- **The three-piece bound at scale `t ∈ (0, 1]`** for `‖y‖ ≤ 1`: near kernel `16ρt`, collar
`4ρ³t`, Bukhgeim decay of the cut-off far part `D₀ t^{-5} |τ|^{-6/11}`. -/
theorem norm_twistedDbarInv_dInv_le_of_scale (hρ : 0 < ρ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    {τ : ℝ} (hτ : 1 ≤ |τ|) (z₀ : ℂ) (y : Lp ℂ 2 (μD ρ)) (hy : ‖y‖ ≤ 1) :
    ‖twistedDbarInv ρ z₀ τ (dInv ρ y)‖ ≤
      16 * ρ * t + 4 * ρ ^ 3 * t +
        decayConst ρ (ρ / √π + 1) ((2 * ρ + 4) / √π) / t ^ 5 * |τ| ^ (-(6 / 11 : ℝ)) := by
  have hpi := pi_pos
  have hs : 0 < √π := Real.sqrt_pos.2 hpi
  have hss : √π * √π = π := Real.mul_self_sqrt hpi.le
  have hy1 : Integrable (y : ℂ → ℂ) (μD ρ) := (Lp.memLp y).integrable one_le_two
  set N : ℝ := ∫ w, ‖y w‖ ∂μD ρ with hNdef
  have hN0 : 0 ≤ N := integral_nonneg fun _ => norm_nonneg _
  have hN : N ≤ √π * ρ := by
    have h1 := integral_norm_le_mul_eLpNorm (Lp.memLp y)
    rw [← Lp.norm_def] at h1
    calc N ≤ ‖oneLp ρ‖ * ‖y‖ := h1
      _ ≤ √π * ρ * 1 := mul_le_mul (norm_oneLp_le hρ.le) hy (norm_nonneg _) (by positivity)
      _ = √π * ρ := mul_one _
  set u : ℂ → ℂ := uFun ρ t y with hudef
  have hu : Continuous u := continuous_uFun ht0 hy1
  set G : ℝ := (π * t)⁻¹ * N with hGdef
  have hG0 : 0 ≤ G := by positivity
  have hub : ∀ ζ, ‖u ζ‖ ≤ G := norm_uFun_le ht0 hy1
  set h : ℝ := ρ * t ^ 4 / 2 with hhdef
  have ht4 : t ^ 4 ≤ 1 := pow_le_one₀ ht0.le ht1
  have hh0 : 0 < h := by positivity
  have hhρ : h < ρ := by rw [hhdef]; nlinarith
  set χ : ℂ → ℂ := fun ζ => ((collarCut ρ h ζ : ℝ) : ℂ) with hχdef
  have hχc : Continuous χ := (lipschitzWith_collarCut hh0).continuous
  set gIn : ℂ → ℂ := fun ζ => χ ζ * u ζ with hgIndef
  set gOut : ℂ → ℂ := fun ζ => (1 - χ ζ) * u ζ with hgOutdef
  have hInb : ∀ ζ, ‖gIn ζ‖ ≤ G := fun ζ => by
    simp only [hgIndef, norm_mul]
    calc ‖χ ζ‖ * ‖u ζ‖ ≤ 1 * G := mul_le_mul (norm_collarCut_le' ζ) (hub ζ) (norm_nonneg _)
          zero_le_one
      _ = G := one_mul G
  have hOutb : ∀ ζ, ‖gOut ζ‖ ≤ G := fun ζ => by
    simp only [hgOutdef, norm_mul]
    calc ‖1 - χ ζ‖ * ‖u ζ‖ ≤ 1 * G := mul_le_mul (norm_one_sub_collarCut_le ζ) (hub ζ)
          (norm_nonneg _) zero_le_one
      _ = G := one_mul G
  have hInm : AEStronglyMeasurable gIn (μD ρ) := (hχc.mul hu).aestronglyMeasurable
  have hOutm : AEStronglyMeasurable gOut (μD ρ) :=
    ((continuous_const.sub hχc).mul hu).aestronglyMeasurable
  have hmIn : MemLp gIn 2 (μD ρ) := MemLp.of_bound hInm G (Eventually.of_forall hInb)
  have hmOut : MemLp gOut 2 (μD ρ) := MemLp.of_bound hOutm G (Eventually.of_forall hOutb)
  have hn := isSchurKernel_nearKer ht0 ρ
  -- the decomposition `∂⁻¹ y = near + χ u + (1 - χ) u`
  have hdec : dInv ρ y = schurOp hn y + hmIn.toLp gIn + hmOut.toLp gOut := by
    apply Lp.ext
    filter_upwards [dInv_ae_eq ρ y, Lp.coeFn_add (schurOp hn y + hmIn.toLp gIn) (hmOut.toLp gOut),
      Lp.coeFn_add (schurOp hn y) (hmIn.toLp gIn), schurOp_ae_eq hn y, hmIn.coeFn_toLp,
      hmOut.coeFn_toLp, ae_integrable_section_of_isSchurKernel
        (isCauchyType_conjCauchyKernel.isSchurKernel ρ) (Lp.memLp y)] with ζ e1 e2 e3 e4 e5 e6 hint
    rw [e1, e2, Pi.add_apply, e3, Pi.add_apply, e4, e5, e6]
    have hfar := integrable_farFun_mul ht0 hy1 ζ
    have hfun : (fun w => conjCauchyKernel (ζ, w) * y w) =
        fun w => nearKer t (ζ, w) * y w + farFun t (ζ - w) * y w := by
      ext w; rw [conjCauchyKernel_eq' t]; ring
    have hnear : Integrable (fun w => nearKer t (ζ, w) * y w) (μD ρ) := by
      refine (hint.sub hfar).congr (Eventually.of_forall fun w => ?_)
      simp only [Pi.sub_apply, conjCauchyKernel_eq' t]; ring
    simp only [kernelApply] at hint ⊢
    rw [hfun, integral_add hnear hfar]
    simp only [hgIndef, hgOutdef, hudef, uFun]
    ring
  -- the three pieces
  have hA : ∀ v : Lp ℂ 2 (μD ρ), ‖twistedDbarInv ρ z₀ τ v‖ ≤ 4 * ρ * ‖v‖ := fun v =>
    ((twistedDbarInv ρ z₀ τ).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (norm_twistedDbarInv_le' hρ.le _ _) (norm_nonneg _))
  have h1 : ‖twistedDbarInv ρ z₀ τ (schurOp hn y)‖ ≤ 16 * ρ * t := by
    refine (hA _).trans ?_
    have hS : ‖schurOp hn y‖ ≤ 2 * (2 * t) * 1 := by
      refine ((schurOp hn).le_opNorm y).trans (mul_le_mul ?_ hy (norm_nonneg _) (by positivity))
      have := norm_schurOp_le hn
      rwa [Real.coe_toNNReal _ (by positivity)] at this
    nlinarith
  have h2 : ‖twistedDbarInv ρ z₀ τ (hmOut.toLp gOut)‖ ≤ 4 * ρ ^ 3 * t := by
    refine (hA _).trans ?_
    have hr : 0 < ρ - h := by linarith
    have hz : ∀ ζ ∈ Metric.closedBall (0 : ℂ) (ρ - h), gOut ζ = 0 := fun ζ hζ => by
      rw [Metric.mem_closedBall, dist_zero_right] at hζ
      simp only [hgOutdef, hχdef, collarCut_of_le hh0 hζ, Complex.ofReal_one, sub_self, zero_mul]
    have hE := eLpNorm_annulus_le hr (by linarith) hOutm hG0 hOutb hz
    have hOutNorm : ‖hmOut.toLp gOut‖ ≤ G * √(π * (ρ ^ 2 - (ρ - h) ^ 2)) := by
      rw [Lp.norm_toLp]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hE
    have hsq : √(π * (ρ ^ 2 - (ρ - h) ^ 2)) ≤ √π * (ρ * t ^ 2) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ρ * t ^ 2), ← Real.sqrt_mul hpi.le]
      refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ hpi.le)
      rw [hhdef]; nlinarith [sq_nonneg (ρ * t ^ 4 / 2)]
    have hGb : G ≤ (π * t)⁻¹ * (√π * ρ) := mul_le_mul_of_nonneg_left hN (by positivity)
    calc 4 * ρ * ‖hmOut.toLp gOut‖ ≤ 4 * ρ * ((π * t)⁻¹ * (√π * ρ) * (√π * (ρ * t ^ 2))) := by
          refine mul_le_mul_of_nonneg_left (hOutNorm.trans ?_) (by positivity)
          exact mul_le_mul hGb hsq (Real.sqrt_nonneg _) (by positivity)
      _ = 4 * ρ ^ 3 * t := by
          field_simp
          rw [Real.sq_sqrt hpi.le]
  have h3 : ‖twistedDbarInv ρ z₀ τ (hmIn.toLp gIn)‖ ≤
      decayConst ρ (ρ / √π + 1) ((2 * ρ + 4) / √π) / t ^ 5 * |τ| ^ (-(6 / 11 : ℝ)) := by
    set Lu : ℝ := 2 / (π * t ^ 2) * N with hLudef
    have hLu0 : 0 ≤ Lu := by positivity
    have huL : LipschitzWith (Real.toNNReal Lu) u := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hLu0]
      exact norm_uFun_sub_le ht0 hy1 a b
    have hubN : ∀ ζ, ‖u ζ‖ ≤ (Real.toNNReal G : ℝ) := fun ζ => by
      rw [Real.coe_toNNReal _ hG0]; exact hub ζ
    have hLip := lipschitzWith_mul_of_bounds (lipschitzWith_collarCut (ρ := ρ) hh0) huL
      (fun ζ => norm_collarCut_le (ρ := ρ) ζ) hubN
    have hcls : IsLipB ρ (1 * Real.toNNReal Lu + Real.toNNReal (2 / h) * Real.toNNReal G) G gIn :=
      ⟨hLip, hInb, tsupport_collarCut_mul_subset hh0 u⟩
    refine (norm_twistedDbarInv_le_unif hρ hcls hτ z₀ _ hmIn.coeFn_toLp).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hCval : ((1 * Real.toNNReal Lu + Real.toNNReal (2 / h) * Real.toNNReal G : ℝ≥0) : ℝ) =
        Lu + 2 / h * G := by
      rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_one,
        Real.coe_toNNReal _ hLu0, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ hG0,
        one_mul]
    rw [hCval, ← decayConst_div (pow_ne_zero 5 ht0.ne')]
    have ht5 : t ^ 5 ≤ t := by
      calc t ^ 5 = t * t ^ 4 := by ring
        _ ≤ t * 1 := mul_le_mul_of_nonneg_left ht4 ht0.le
        _ = t := mul_one t
    have ht5' : t ^ 5 ≤ t ^ 2 := by
      calc t ^ 5 = t ^ 2 * t ^ 3 := by ring
        _ ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht0.le ht1) (by positivity)
        _ = t ^ 2 := mul_one _
    have ht50 : 0 < t ^ 5 := by positivity
    have hGb : G ≤ ρ / √π / t := by
      calc G ≤ (π * t)⁻¹ * (√π * ρ) := mul_le_mul_of_nonneg_left hN (by positivity)
        _ = ρ / √π / t := by
            generalize √π = s at hss hs ⊢
            rw [← hss]; field_simp
    refine decayConst_mono hρ.le ?_ ?_
    · -- `G + 1 ≤ (ρ/√π + 1)/t⁵`
      rw [add_div]
      have e1 : ρ / √π / t ≤ ρ / √π / t ^ 5 :=
        div_le_div_of_nonneg_left (by positivity) ht50 ht5
      have e2 : (1 : ℝ) ≤ 1 / t ^ 5 := by
        rw [le_div_iff₀ ht50, one_mul]; exact pow_le_one₀ ht0.le ht1
      linarith
    · -- `Lu + (2/h) G ≤ ((2ρ + 4)/√π)/t⁵`
      have e1 : Lu ≤ 2 * ρ / √π / t ^ 5 := by
        calc Lu ≤ 2 / (π * t ^ 2) * (√π * ρ) := mul_le_mul_of_nonneg_left hN (by positivity)
          _ = 2 * ρ / √π / t ^ 2 := by
              generalize √π = s at hss hs ⊢
              rw [← hss]; field_simp
          _ ≤ 2 * ρ / √π / t ^ 5 := div_le_div_of_nonneg_left (by positivity) ht50 ht5'
      have e2 : 2 / h * G ≤ 4 / √π / t ^ 5 := by
        calc 2 / h * G ≤ 2 / h * (ρ / √π / t) := mul_le_mul_of_nonneg_left hGb (by positivity)
          _ = 4 / √π / t ^ 5 := by rw [hhdef]; field_simp; ring
      have e3 : 2 * ρ / √π / t ^ 5 + 4 / √π / t ^ 5 = (2 * ρ + 4) / √π / t ^ 5 := by ring
      linarith
  rw [hdec, map_add, map_add]
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ((norm_add_le _ _).trans (add_le_add h1 h3)) h2 |>.trans (le_of_eq ?_)
  ring

/-- The constant of the rate: `Q(ρ) = 16ρ + 4ρ³ + decayConst ρ (ρ/√π + 1) ((2ρ + 4)/√π)`. -/
def thresholdConst (ρ : ℝ) : ℝ :=
  16 * ρ + 4 * ρ ^ 3 + decayConst ρ (ρ / √π + 1) ((2 * ρ + 4) / √π)

theorem thresholdConst_nonneg (hρ : 0 ≤ ρ) : 0 ≤ thresholdConst ρ := by
  have := decayConst_nonneg hρ (by positivity : 0 ≤ ρ / √π + 1)
    (by positivity : 0 ≤ (2 * ρ + 4) / √π)
  unfold thresholdConst; positivity

/-- **Rate for the Bukhgeim operator** `A_τ ∂⁻¹ = ∂̄⁻¹ e^{-2iτψ} ∂⁻¹` on `L²(D_ρ)`:
`‖A_τ ∂⁻¹‖ ≤ thresholdConst ρ · |τ|^{-1/11}` for `|τ| ≥ 1`, every centre `z₀ ∈ ℂ`. This is the
quantitative form of `BukhgeimUniqueness2D.tendsto_opNorm_twistedDbarInv_comp_dInv`. -/
theorem norm_twistedDbarInv_comp_dInv_le (hρ : 0 < ρ) {τ : ℝ} (hτ : 1 ≤ |τ|) (z₀ : ℂ) :
    ‖(twistedDbarInv ρ z₀ τ).comp (dInv ρ)‖ ≤ thresholdConst ρ * |τ| ^ (-(1 / 11 : ℝ)) := by
  have hτ0 : 0 < |τ| := lt_of_lt_of_le one_pos hτ
  set t : ℝ := |τ| ^ (-(1 / 11 : ℝ)) with htdef
  have ht0 : 0 < t := Real.rpow_pos_of_pos hτ0 _
  have ht1 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hτ (by norm_num)
  have hkey : 1 / t ^ 5 * |τ| ^ (-(6 / 11 : ℝ)) = t := by
    have h5 : t ^ 5 = |τ| ^ (-(5 / 11 : ℝ)) := by
      rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul hτ0.le]; norm_num
    rw [h5, one_div, ← Real.rpow_neg hτ0.le, ← Real.rpow_add hτ0, htdef]
    norm_num
  refine ContinuousLinearMap.opNorm_le_of_unit_norm
    (mul_nonneg (thresholdConst_nonneg hρ.le) ht0.le) fun y hy => ?_
  rw [ContinuousLinearMap.comp_apply]
  refine (norm_twistedDbarInv_dInv_le_of_scale hρ ht0 ht1 hτ z₀ y hy.le).trans (le_of_eq ?_)
  rw [show decayConst ρ (ρ / √π + 1) ((2 * ρ + 4) / √π) / t ^ 5 * |τ| ^ (-(6 / 11 : ℝ)) =
      decayConst ρ (ρ / √π + 1) ((2 * ρ + 4) / √π) * (1 / t ^ 5 * |τ| ^ (-(6 / 11 : ℝ))) by ring,
    hkey]
  unfold thresholdConst
  ring

/-- **The explicit CGO threshold** `T(ρ, M) = max 1 ((2 Q(ρ) M)¹¹)`, `Q = thresholdConst`. -/
def cgoThreshold (ρ M : ℝ) : ℝ := max 1 ((2 * thresholdConst ρ * M) ^ 11)

theorem one_le_cgoThreshold (ρ M : ℝ) : 1 ≤ cgoThreshold ρ M := le_max_left _ _

/-- **`‖S_τ‖ ≤ 1/2` beyond the explicit threshold**: for `|τ| ≥ cgoThreshold ρ M`, every centre
and every measurable potential `|V| ≤ M`. Replaces the existential threshold of
`BukhgeimUniformConstants2D.exists_norm_cgoOp_le_unif`. -/
theorem norm_cgoOp_le_explicit (hρ : 0 < ρ) (M : ℝ≥0) :
    ∀ τ : ℝ, cgoThreshold ρ M ≤ |τ| → ∀ z₀ : ℂ, ∀ V : ℂ → ℂ, ∀ (hV : Measurable V)
      (hVM : ∀ z, ‖V z‖ ≤ M), ‖cgoOp hV hVM ρ z₀ τ‖ ≤ 1 / 2 := by
  intro τ hτ z₀ V hV hVM
  have hτ1 : 1 ≤ |τ| := (one_le_cgoThreshold ρ M).trans hτ
  have hτ0 : 0 < |τ| := lt_of_lt_of_le one_pos hτ1
  have hQ := thresholdConst_nonneg hρ.le
  set a : ℝ := |τ| ^ (1 / 11 : ℝ) with hadef
  have ha0 : 0 < a := Real.rpow_pos_of_pos hτ0 _
  have hX : 0 ≤ 2 * thresholdConst ρ * M := by positivity
  have ha : 2 * thresholdConst ρ * M ≤ a := by
    have h1 : (2 * thresholdConst ρ * M) ^ 11 ≤ |τ| := (le_max_right _ _).trans hτ
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 11)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hX, show ((11 : ℕ) : ℝ) * (1 / 11) = 1 by norm_num,
      Real.rpow_one] at h2
  have hneg : |τ| ^ (-(1 / 11 : ℝ)) = a⁻¹ := by rw [Real.rpow_neg hτ0.le]
  calc ‖cgoOp hV hVM ρ z₀ τ‖
      ≤ ‖(twistedDbarInv ρ z₀ τ).comp (dInv ρ)‖ * ‖potentialOp ρ z₀ hV hVM τ‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ thresholdConst ρ * |τ| ^ (-(1 / 11 : ℝ)) * M :=
        mul_le_mul (norm_twistedDbarInv_comp_dInv_le hρ hτ1 z₀) (norm_mulOp_le _ _)
          (norm_nonneg _) (by positivity)
    _ ≤ 1 / 2 := by
        rw [hneg, mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ ha0]
        linarith

end Rate

/-! ### Rung R4 with the explicit threshold -/

section Pairing

/-- **Rung R4 with uniform constants and the explicit threshold.** For the class `(C, M)`, with
`D = pairConst ρ C M`, `K = 64 π ρ³ (2C)² / √(2/π)` and `T = cgoThreshold ρ M`: for all `V₁, V₂`
in the class, every `τ ≥ T` and every `η`, if at every centre `z₀ ∈ [-ρ, ρ]²` some pair of
Bukhgeim CGO solutions has `|∫ (V₁ - V₂) u₁ u₂| ≤ η`, then
`‖V₁ - V₂‖²_{L²} ≤ 8 ρ² ((2τ/π)(η + D τ^{-12/11}))² + K / √τ`. Same as
`exists_integral_norm_sq_le_of_pairing_unif` with `∃ T` replaced by `cgoThreshold ρ M`. -/
theorem integral_norm_sq_le_of_pairing_explicit {ρ : ℝ} (hρ : 0 < ρ) (C : ℝ≥0) (M : ℝ≥0) :
    ∀ V₁ V₂ : ℂ → ℂ, IsLipB ρ C M V₁ → IsLipB ρ C M V₂ →
      ∀ (hV₁ : Measurable V₁) (hM₁ : ∀ z, ‖V₁ z‖ ≤ M)
        (hW : Measurable (fun z => conj (V₂ z))) (hM₂ : ∀ z, ‖conj (V₂ z)‖ ≤ M),
      ∀ τ : ℝ, cgoThreshold ρ M ≤ τ → ∀ η : ℝ,
      (∀ z₀ : ℂ, |z₀.re| ≤ ρ → |z₀.im| ≤ ρ → ∃ r₁ r₂ : Lp ℂ 2 (μD ρ),
        r₁ = cgoOp hV₁ hM₁ ρ z₀ τ (oneLp ρ + r₁) ∧
        r₂ = cgoOp hW hM₂ ρ z₀ (-τ) (oneLp ρ + r₂) ∧
        ‖∫ z, (V₁ z - V₂ z) * bukhgeimPhase z₀ τ z * ((1 + r₁ z) * (1 + conj (r₂ z))) ∂μD ρ‖
          ≤ η) →
      ∫ z, ‖V₁ z - V₂ z‖ ^ 2 ≤
        8 * ρ ^ 2 * (2 * τ / π * (η + pairConst ρ C M * τ ^ (-(12 / 11 : ℝ)))) ^ 2 +
          64 * π * ρ ^ 3 * ((C + C : ℝ≥0) : ℝ) ^ 2 / √(2 / π) / √τ := by
  intro V₁ V₂ h₁ h₂ hV₁ hM₁ hW hM₂ τ hτ η hη
  set T : ℝ := cgoThreshold ρ M with hTdef
  have hT1 : 1 ≤ T := one_le_cgoThreshold ρ M
  have hT := norm_cgoOp_le_explicit hρ M
  set D : ℝ := pairConst ρ C M with hDdef
  have hqB : IsLipB ρ (C + C) (M + M) (fun z => V₁ z - V₂ z) := h₁.sub h₂
  have hτ0 : 0 < τ := lt_of_lt_of_le one_pos (hT1.trans hτ)
  have hτa : T ≤ |τ| := by rw [abs_of_pos hτ0]; exact hτ
  have key := integral_norm_sq_le_of_phase_moment_le hqB.lipschitz hρ.le hqB.tsupport_subset hτ0
    (ε := 2 * τ / π * (η + D * τ ^ (-(12 / 11 : ℝ)))) fun z₀ h1 h2 => by
      obtain ⟨r₁, r₂, hr₁, hr₂, hpair⟩ := hη z₀ h1 h2
      have hd := pairing_sub_moment_le_unif hρ hT1 hT h₁ h₂ hV₁ hM₁ hW hM₂ hτa z₀ r₁ r₂ hr₁ hr₂
      rw [abs_of_pos hτ0] at hd
      set m := ∫ z, (V₁ z - V₂ z) * bukhgeimPhase z₀ τ z ∂μD ρ with hm
      set pr := ∫ z, (V₁ z - V₂ z) * bukhgeimPhase z₀ τ z * ((1 + r₁ z) * (1 + conj (r₂ z)))
        ∂μD ρ with hpr
      have hm' : ‖m‖ ≤ η + D * τ ^ (-(12 / 11 : ℝ)) := by
        have : ‖m‖ ≤ ‖pr‖ + ‖pr - m‖ := by
          calc ‖m‖ = ‖pr - (pr - m)‖ := by rw [sub_sub_cancel]
            _ ≤ _ := norm_sub_le _ _
        linarith
      have hzero : ∀ z ∉ disc ρ, (V₁ z - V₂ z) * bukhgeimPhase z₀ τ z = 0 := by
        intro z hz
        rw [image_eq_zero_of_notMem_tsupport (f := fun z => V₁ z - V₂ z)
          fun h => hz (hqB.tsupport_subset h), zero_mul]
      rw [hm, integral_disc_eq_integral hzero] at hm'
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hm' (by positivity)
  refine key.trans (le_of_eq ?_)
  rw [show 2 * τ / π = 2 / π * τ by ring, Real.sqrt_mul (by positivity), div_div]

end Pairing

end MathlibExt.Analysis.Scattering.BukhgeimExplicitThreshold2D
