/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.BeurlingAhlforsLehto
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

namespace MathlibExt.Analysis.BeurlingAhlforsFormulas

open MeasureTheory Set Real Filter Topology Complex
open MathlibExt.Analysis.BeurlingAhlfors MathlibExt.Analysis.BeurlingAhlforsLehto

/-!
# Closed forms of the Beurling--Ahlfors transform on Lehto's test functions

For `-2 < α` (and `α ≠ 0` for the second family) and `z ∉ {0} ∪ ∂𝔻`:

* `B(|w|^α 1_𝔻)(z) = (α/(2+α)) |z|^(α-2) z̄²` for `|z| < 1` and `-(2/(2+α)) z⁻²` for `|z| > 1`
  (`beurling_radialTest_in`, `beurling_radialTest_out`);
* `B(w²|w|^(α-2) 1_𝔻)(z) = ((2+α)/α)|z|^α - 2/α` for `|z| < 1` and `0` for `|z| > 1`
  (`beurling_quadTest_in`, `beurling_quadTest_out`).

Here `B` is `beurlingTransform`, the limit as `ε → 0⁺` of the truncated integrals
`-(1/π) ∫_{|w-z|>ε} f(w)/(z-w)² dw`. Together these discharge the named hypothesis
`BeurlingTestFormulas` of `BeurlingAhlforsLehto` (`beurlingTestFormulas`), so Lehto's lower bound
`p* - 1 ≤ C` for every admissible `L^p` bound `C` holds with no hypothesis
(`lehto_lower_bound`), and the catalogue statement `p* - 1 ≤ ‖B‖_p` rests on
`BeurlingLpBounded` alone (`lehtoLowerBound_of_lpBounded`).

## Method

No Green or Cauchy--Pompeiu formula is used.

1. **Disk principal value** (`setIntegral_kerOn_ball`): for `|z| < R` and `0 < ε < R - |z|`,
   `∫_{|w-z|>ε, |w|<R} (z-w)⁻² dw = 0`. The integral over `ε < |w-z| < S` vanishes (polar
   coordinates about `z`); the integral over `R ≤ |w| < S` vanishes (polar coordinates about `0`
   and a circle integral); the two regions `{|w|<S}` and `{|w-z|<S}` differ by a set of area
   `O(S)` on which the kernel is `O(S⁻²)`; let `S → ∞`.
2. **Subtracting a disk** (`beurlingTransform_eq_of_lipschitz`): if `f - c 1_{|w|<R}` is
   `O(|w-z|)` near `z`, the truncations converge (dominated convergence) and
   `Bf(z) = -(1/π) ∫ (f - c 1_{|w|<R})(w)/(z-w)² dw`, an absolutely convergent integral.
3. **Polar evaluation** (`integral_eq_polar_two_terms`): the angular integrals
   `∫ (z - re^{iθ})⁻² dθ` and `∫ (re^{iθ})² (z - re^{iθ})⁻² dθ` are circle integrals evaluated by
   partial fractions (`angular_kernel`, `angular_sq_kernel`); the radial integrals are powers.
-/


/-- Angular integral over `(-π, π)` as a circle integral. -/
theorem setIntegral_Ioo_circleMap (G : ℂ → ℂ) {r : ℝ} (hr : 0 < r) :
    ∫ θ in Ioo (-π) π, G (circleMap 0 r θ) =
      ∮ w in C(0, r), G w / (w * I) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
    circleIntegral]
  have hper : Function.Periodic (fun θ => G (circleMap 0 r θ)) (2 * π) := fun θ => by
    simp only [periodic_circleMap 0 r θ]
  have := hper.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2 * π = π by ring, zero_add] at this
  rw [this]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have h0 : circleMap 0 r θ ≠ 0 := by
    rw [circleMap_zero]; exact mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)
  rw [deriv_circleMap, smul_eq_mul]
  field_simp

theorem circleIntegral_sub_inv_of_lt {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (hz : r < ‖z‖) :
    ∮ w in C(0, r), (w - z)⁻¹ = 0 := by
  refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr countable_empty
    ?_ ?_
  · refine ContinuousOn.inv₀ (by fun_prop) fun w hw => sub_ne_zero.mpr ?_
    rintro rfl
    simp only [Metric.mem_closedBall, dist_zero_right] at hw
    linarith
  · intro w hw
    refine DifferentiableAt.inv (by fun_prop) (sub_ne_zero.mpr ?_)
    rintro rfl
    simp only [sdiff_empty, Metric.mem_ball, dist_zero_right] at hw
    linarith

theorem circleIntegrable_sub_zpow {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (hz : r ≠ ‖z‖) (a : ℂ) (n : ℤ) :
    CircleIntegrable (fun w => a * (w - z) ^ n) 0 r := by
  refine ContinuousOn.circleIntegrable hr fun w hw => ?_
  refine (continuousAt_const.mul
    (ContinuousAt.zpow₀ (by fun_prop) n (Or.inl (sub_ne_zero.mpr ?_)))).continuousWithinAt
  rintro rfl
  simp only [Metric.mem_sphere, dist_zero_right] at hw
  exact hz hw.symm

/-- `∮ (w - z)⁻¹` over `C(0,r)`, both cases. -/
theorem circleIntegral_sub_inv' {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (hz : r ≠ ‖z‖) :
    ∮ w in C(0, r), (w - z)⁻¹ = if ‖z‖ < r then 2 * π * I else 0 := by
  split_ifs with h
  · exact circleIntegral.integral_sub_inv_of_mem_ball (by simpa using h)
  · exact circleIntegral_sub_inv_of_lt hr (lt_of_le_of_ne (not_lt.mp h) hz)

/-- **Angular integral of the kernel.** -/
theorem angular_kernel {z : ℂ} (hz0 : z ≠ 0) {r : ℝ} (hr : 0 < r) (hrz : r ≠ ‖z‖) :
    ∫ θ in Ioo (-π) π, ((z - circleMap 0 r θ) ^ 2)⁻¹ =
      if r < ‖z‖ then 2 * π / z ^ 2 else 0 := by
  rw [setIntegral_Ioo_circleMap (fun w => ((z - w) ^ 2)⁻¹) hr]
  have hs : EqOn (fun w => ((z - w) ^ 2)⁻¹ / (w * I))
      (fun w => (z ^ 2)⁻¹ * I⁻¹ * (w - 0) ^ (-1 : ℤ) - (z ^ 2)⁻¹ * I⁻¹ * (w - z) ^ (-1 : ℤ) +
        z⁻¹ * I⁻¹ * (w - z) ^ (-2 : ℤ)) (Metric.sphere 0 r) := by
    intro w hw
    simp only [Metric.mem_sphere, dist_zero_right] at hw
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw; linarith
    have hwz : w - z ≠ 0 := fun h => hrz (by rw [← hw, sub_eq_zero.mp h])
    have hzw : z - w ≠ 0 := fun h => hwz (by rw [← neg_sub, h, neg_zero])
    simp only [sub_zero, zpow_neg, zpow_one, zpow_two]
    field_simp
    ring
  rw [circleIntegral.integral_congr hr.le hs]
  have i0 : CircleIntegrable (fun w : ℂ => (z ^ 2)⁻¹ * I⁻¹ * (w - 0) ^ (-1 : ℤ)) 0 r :=
    circleIntegrable_sub_zpow hr.le (by simpa using hr.ne') _ _
  have i1 := circleIntegrable_sub_zpow hr.le hrz ((z ^ 2)⁻¹ * I⁻¹) (-1)
  have i2 := circleIntegrable_sub_zpow hr.le hrz (z⁻¹ * I⁻¹) (-2)
  have i01 : CircleIntegrable (fun w : ℂ => (z ^ 2)⁻¹ * I⁻¹ * (w - 0) ^ (-1 : ℤ) -
      (z ^ 2)⁻¹ * I⁻¹ * (w - z) ^ (-1 : ℤ)) 0 r := i0.sub i1
  rw [circleIntegral.integral_add i01 i2, circleIntegral.integral_sub i0 i1,
    circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
    circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_zpow_of_ne (n := -2) (by norm_num),
    ]
  simp only [zpow_neg_one]
  rw [circleIntegral.integral_sub_inv_of_mem_ball (by simpa using hr),
    circleIntegral_sub_inv' hr.le hrz]
  have hI : I ≠ 0 := I_ne_zero
  split_ifs with h1 h2 h2
  · exact absurd h1 (not_lt.mpr h2.le)
  · simp
  · field_simp; ring
  · exact absurd (lt_of_le_of_ne (not_lt.mp h1) hrz) h2

/-- **Angular integral of `w²` times the kernel.** -/
theorem angular_sq_kernel {z : ℂ} {r : ℝ} (hr : 0 < r) (hrz : r ≠ ‖z‖) :
    ∫ θ in Ioo (-π) π, (circleMap 0 r θ) ^ 2 * ((z - circleMap 0 r θ) ^ 2)⁻¹ =
      if r < ‖z‖ then 0 else (2 * π : ℂ) := by
  rw [setIntegral_Ioo_circleMap (fun w => w ^ 2 * ((z - w) ^ 2)⁻¹) hr]
  have hs : EqOn (fun w => w ^ 2 * ((z - w) ^ 2)⁻¹ / (w * I))
      (fun w => I⁻¹ * (w - z) ^ (-1 : ℤ) + (z * I⁻¹) * (w - z) ^ (-2 : ℤ))
      (Metric.sphere 0 r) := by
    intro w hw
    simp only [Metric.mem_sphere, dist_zero_right] at hw
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw; linarith
    have hwz : w - z ≠ 0 := fun h => hrz (by rw [← hw, sub_eq_zero.mp h])
    have hzw : z - w ≠ 0 := fun h => hwz (by rw [← neg_sub, h, neg_zero])
    simp only [zpow_neg, zpow_one, zpow_two]
    field_simp
    ring
  rw [circleIntegral.integral_congr hr.le hs]
  have i1 := circleIntegrable_sub_zpow hr.le hrz I⁻¹ (-1)
  have i2 := circleIntegrable_sub_zpow hr.le hrz (z * I⁻¹) (-2)
  rw [circleIntegral.integral_add i1 i2,
    circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_zpow_of_ne (n := -2) (by norm_num)]
  simp only [zpow_neg_one]
  rw [circleIntegral_sub_inv' hr.le hrz]
  have hI : I ≠ 0 := I_ne_zero
  split_ifs with h1 h2 h2
  · exact absurd h1 (not_lt.mpr h2.le)
  · simp only [Complex.inv_I, mul_zero, add_zero]
    linear_combination (-2 * (π : ℂ)) * I_sq
  · simp
  · exact absurd (lt_of_le_of_ne (not_lt.mp h1) hrz) h2

/-- **Angular integral of `w⁻²`.** -/
theorem angular_inv_sq {r : ℝ} (hr : 0 < r) :
    ∫ θ in Ioo (-π) π, ((circleMap 0 r θ) ^ 2)⁻¹ = 0 := by
  rw [setIntegral_Ioo_circleMap (fun w => (w ^ 2)⁻¹) hr]
  have hs : EqOn (fun w => (w ^ 2)⁻¹ / (w * I)) (fun w => I⁻¹ * (w - 0) ^ (-3 : ℤ))
      (Metric.sphere 0 r) := by
    intro w hw
    simp only [Metric.mem_sphere, dist_zero_right] at hw
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw; linarith
    simp only [sub_zero, zpow_neg]
    field_simp
  rw [circleIntegral.integral_congr hr.le hs, circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_zpow_of_ne (by norm_num), mul_zero]


theorem polarCoord_symm_eq_circleMap (r θ : ℝ) :
    Complex.polarCoord.symm (r, θ) = circleMap 0 r θ := by
  rw [Complex.polarCoord_symm_apply, circleMap_zero, Complex.exp_mul_I]
  push_cast
  ring

/-- **Polar coordinates, iterated form.** -/
theorem integral_eq_polar (F : ℂ → ℂ) (hm : Measurable F) (hF : Integrable F) :
    ∫ w, F w = ∫ r in Ioi (0 : ℝ), ∫ θ in Ioo (-π) π, (r : ℂ) * F (circleMap 0 r θ) := by
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod,
    setIntegral_prod]
  · refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    simp only [polarCoord_symm_eq_circleMap, Complex.real_smul]
  · refine ⟨?_, ?_⟩
    · have hc : Continuous fun p : ℝ × ℝ => Complex.polarCoord.symm p := by
        simp only [Complex.polarCoord_symm_apply]
        fun_prop
      exact (measurable_fst.smul (hm.comp hc.measurable)).aestronglyMeasurable
    · rw [HasFiniteIntegral, ← Measure.volume_eq_prod]
      calc ∫⁻ p in polarCoord.target, ‖p.1 • F (Complex.polarCoord.symm p)‖ₑ
          = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • ‖F (Complex.polarCoord.symm p)‖ₑ := by
            refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
            rw [eNorm_smul, smul_eq_mul, Real.eNorm_eq_ofReal (le_of_lt hp.1)]
        _ = ∫⁻ w, ‖F w‖ₑ := Complex.lintegral_comp_polarCoord_symm (fun w => ‖F w‖ₑ)
        _ < ⊤ := hF.2


/-- **Dominated convergence for the truncations.** -/
theorem tendsto_setIntegral_trunc {F : ℂ → ℂ} (z : ℂ) (hF : Integrable F) :
    Tendsto (fun ε : ℝ => ∫ w in {w : ℂ | ε < ‖w - z‖}, F w) (𝓝[>] 0)
      (𝓝 (∫ w, F w)) := by
  have hmeas : ∀ ε : ℝ, MeasurableSet {w : ℂ | ε < ‖w - z‖} := fun ε =>
    (isOpen_lt continuous_const (by fun_prop)).measurableSet
  simp_rw [← integral_indicator (hmeas _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun w => ‖F w‖)
    (Eventually.of_forall fun ε => hF.1.indicator (hmeas ε))
    (Eventually.of_forall fun ε => Eventually.of_forall fun w => ?_) hF.norm ?_
  · exact norm_indicator_le_norm_self _ _
  · have hnull : volume ({z} : Set ℂ) = 0 := measure_singleton z
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with w hw
    have hpos : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
    rw [indicator_of_mem (show w ∈ {w : ℂ | ε < ‖w - z‖} from hε.2)]

/-- `‖u‖⁻¹` is integrable on every ball about `0`. -/
theorem integrableOn_inv_norm_ball (δ : ℝ) :
    IntegrableOn (fun u : ℂ => ‖u‖⁻¹) (Metric.ball 0 δ) := by
  refine ⟨(by fun_prop : Measurable fun u : ℂ => ‖u‖⁻¹).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, ← lintegral_indicator Metric.isOpen_ball.measurableSet]
  have hg : Measurable ((Iio δ).indicator fun r : ℝ => ENNReal.ofReal r⁻¹) :=
    (by fun_prop : Measurable fun r : ℝ => ENNReal.ofReal r⁻¹).indicator measurableSet_Iio
  have h1 : (fun u : ℂ => (Metric.ball (0 : ℂ) δ).indicator (fun u => ‖‖u‖⁻¹‖ₑ) u) =
      fun u => (Iio δ).indicator (fun r : ℝ => ENNReal.ofReal r⁻¹) ‖u‖ := by
    ext u
    by_cases h : ‖u‖ < δ
    · simp [Set.indicator, h, Real.eNorm_eq_ofReal (inv_nonneg.mpr (norm_nonneg u))]
    · simp [Set.indicator, h]
  rw [h1, lintegral_comp_norm _ hg]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  calc ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * (Iio δ).indicator (fun r => ENNReal.ofReal r⁻¹) r
      ≤ ∫⁻ r in Ioi (0 : ℝ), (Iio δ).indicator (fun _ => (1 : ENNReal)) r := by
        refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
        by_cases h : r < δ
        · simp only [Set.indicator, mem_Iio, h, ite_true]
          rw [← ENNReal.ofReal_mul (le_of_lt hr), mul_inv_cancel₀ (ne_of_gt hr),
            ENNReal.ofReal_one]
        · simp [Set.indicator, h]
    _ = volume (Iio δ ∩ Ioi 0) := by
        rw [lintegral_indicator_const measurableSet_Iio, one_mul,
          Measure.restrict_apply measurableSet_Iio]
    _ < ⊤ := by
        refine lt_of_le_of_lt (measure_mono
          (show Iio δ ∩ Ioi 0 ⊆ Ioo 0 δ from fun r hr => ⟨hr.2, hr.1⟩)) ?_
        simp

/-- **Integrability of `g(w)/(z-w)²` for `g` vanishing linearly at `z`.** -/
theorem integrable_div_sq {g : ℂ → ℂ} {z : ℂ} (hgm : Measurable g) (hg : Integrable g)
    {δ L : ℝ} (hδ : 0 < δ) (hL : ∀ w ∈ Metric.ball z δ, ‖g w‖ ≤ L * ‖w - z‖) :
    Integrable (fun w => g w / (z - w) ^ 2) := by
  have hm : Measurable fun w => g w / (z - w) ^ 2 := hgm.div (by fun_prop)
  rw [← integrableOn_univ, ← union_compl_self (Metric.ball z δ), integrableOn_union]
  refine ⟨?_, ?_⟩
  · -- near `z`
    have hb : IntegrableOn (fun w : ℂ => L * ‖w - z‖⁻¹) (Metric.ball z δ) := by
      have h0 : Integrable ((Metric.ball (0 : ℂ) δ).indicator fun u : ℂ => L * ‖u‖⁻¹) :=
        (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
          ((integrableOn_inv_norm_ball δ).const_mul L)
      have h1 := h0.comp_sub_right z
      rw [← integrable_indicator_iff Metric.isOpen_ball.measurableSet]
      convert h1 using 1
      ext w
      simp [Set.indicator, Metric.mem_ball, dist_eq_norm]
    refine hb.mono' hm.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with w hw
    have hgw := hL w hw
    by_cases hwz : w = z
    · subst hwz; simp
    · have hn : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwz)
      rw [norm_div, norm_pow, norm_sub_rev, div_le_iff₀ (by positivity)]
      calc ‖g w‖ ≤ L * ‖w - z‖ := hgw
        _ = L * ‖w - z‖⁻¹ * ‖w - z‖ ^ 2 := by field_simp
  · -- away from `z`
    refine (hg.norm.const_mul (δ ^ 2)⁻¹).integrableOn.mono' hm.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with w hw
    have hd : δ ≤ ‖w - z‖ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hw
    rw [norm_div, norm_pow, norm_sub_rev, div_le_iff₀ (pow_pos (hδ.trans_le hd) 2)]
    calc ‖g w‖ = (δ ^ 2)⁻¹ * ‖g w‖ * δ ^ 2 := by field_simp
      _ ≤ (δ ^ 2)⁻¹ * ‖g w‖ * ‖w - z‖ ^ 2 := by gcongr


/-- `angular_kernel` without the hypothesis `z ≠ 0` (for `z = 0` both sides vanish when
`r > 0`). -/
theorem angular_kernel' {z : ℂ} {r : ℝ} (hr : 0 < r) (hrz : r ≠ ‖z‖) :
    ∫ θ in Ioo (-π) π, ((z - circleMap 0 r θ) ^ 2)⁻¹ =
      if r < ‖z‖ then 2 * π / z ^ 2 else 0 := by
  by_cases hz : z = 0
  · subst hz
    simp only [norm_zero, zero_sub, neg_sq]
    rw [angular_inv_sq hr]
    simp [show ¬ r < 0 by linarith]
  · exact angular_kernel hz hr hrz

/-! ### The principal value of the kernel over a disk -/

/-- The kernel `w ↦ (z - w)⁻²` restricted to a set `A`, as a function. -/
noncomputable def kerOn (z : ℂ) (A : Set ℂ) : ℂ → ℂ :=
  A.indicator fun w => ((z - w) ^ 2)⁻¹

theorem measurable_kerOn (z : ℂ) {A : Set ℂ} (hA : MeasurableSet A) : Measurable (kerOn z A) :=
  (by fun_prop : Measurable fun w : ℂ => ((z - w) ^ 2)⁻¹).indicator hA

/-- `kerOn z A` is integrable if `A` has finite measure and stays at distance `≥ d > 0`
from `z`. -/
theorem integrable_kerOn {z : ℂ} {A : Set ℂ} (hA : MeasurableSet A) (hAf : volume A < ⊤)
    {d : ℝ} (hd : 0 < d) (hAd : ∀ w ∈ A, d ≤ ‖w - z‖) : Integrable (kerOn z A) := by
  have hb : Integrable (A.indicator fun _ : ℂ => (d ^ 2)⁻¹) :=
    (integrable_indicator_iff hA).mpr (integrableOn_const hAf.ne)
  refine hb.mono' (measurable_kerOn z hA).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
  by_cases hw : w ∈ A
  · have hdw := hAd w hw
    simp only [kerOn, indicator_of_mem hw, norm_inv, norm_pow, norm_sub_rev z w]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hd.le hdw 2)
  · simp [kerOn, indicator_of_notMem hw]

/-- The kernel over the annulus `R ≤ |w| < S` about `0` integrates to `0` when `|z| < R`. -/
theorem integral_kerOn_annulus {z : ℂ} {R S : ℝ} (hR : ‖z‖ < R) :
    ∫ w, kerOn z (Metric.ball 0 S \ Metric.ball 0 R) w = 0 := by
  have hA : MeasurableSet (Metric.ball (0 : ℂ) S \ Metric.ball 0 R) :=
    Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
  have hint : Integrable (kerOn z (Metric.ball 0 S \ Metric.ball 0 R)) := by
    refine integrable_kerOn hA (lt_of_le_of_lt (measure_mono sdiff_subset) measure_ball_lt_top)
      (sub_pos.mpr hR) fun w hw => ?_
    have h1 : R ≤ ‖w‖ := by simpa using hw.2
    have h2 := norm_sub_norm_le w z
    linarith
  rw [integral_eq_polar _ (measurable_kerOn z hA) hint]
  refine (setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℂ))
    fun r hr => ?_).trans (integral_zero _ _)
  have hr0 : 0 < r := hr
  by_cases hin : R ≤ r ∧ r < S
  · have hrz : r ≠ ‖z‖ := by linarith [hin.1]
    have : EqOn (fun θ => (r : ℂ) * kerOn z (Metric.ball 0 S \ Metric.ball 0 R) (circleMap 0 r θ))
        (fun θ => (r : ℂ) * ((z - circleMap 0 r θ) ^ 2)⁻¹) (Ioo (-π) π) := by
      intro θ _
      have hm : circleMap 0 r θ ∈ Metric.ball (0 : ℂ) S \ Metric.ball 0 R := by
        simp [abs_of_pos hr0, hin.1, hin.2]
      simp only [kerOn, indicator_of_mem hm]
    rw [setIntegral_congr_fun measurableSet_Ioo this, integral_const_mul,
      angular_kernel' hr0 hrz]
    simp [show ¬ r < ‖z‖ by linarith [hin.1]]
  · have : EqOn (fun θ => (r : ℂ) * kerOn z (Metric.ball 0 S \ Metric.ball 0 R) (circleMap 0 r θ))
        (fun _ => (0 : ℂ)) (Ioo (-π) π) := by
      intro θ _
      have hm : circleMap 0 r θ ∉ Metric.ball (0 : ℂ) S \ Metric.ball 0 R := by
        simp only [Set.mem_sdiff, Metric.mem_ball, dist_zero_right, norm_circleMap_zero,
          abs_of_pos hr0, not_lt]
        tauto
      simp only [kerOn, indicator_of_notMem hm, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioo this, integral_zero]

/-- The kernel over an annulus `ε < |w - z| < S` about `z` integrates to `0`. -/
theorem integral_kerOn_annulus_center {z : ℂ} {ε S : ℝ} (hε : 0 < ε) :
    ∫ w, kerOn z (Metric.ball z S ∩ {w | ε < ‖w - z‖}) w = 0 := by
  set A := Metric.ball z S ∩ {w : ℂ | ε < ‖w - z‖}
  have hA : MeasurableSet A := Metric.isOpen_ball.measurableSet.inter
    (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hint : Integrable (kerOn z A) :=
    integrable_kerOn hA (lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top)
      hε fun w hw => hw.2.le
  rw [← integral_add_right_eq_self _ z]
  set A0 := Metric.ball (0 : ℂ) S ∩ {u : ℂ | ε < ‖u‖}
  have hA0 : MeasurableSet A0 := Metric.isOpen_ball.measurableSet.inter
    (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have heq : (fun u => kerOn z A (u + z)) = A0.indicator fun u => (u ^ 2)⁻¹ := by
    ext u
    have hiff : u + z ∈ A ↔ u ∈ A0 := by
      simp [A, A0, Metric.mem_ball, dist_eq_norm]
    by_cases hu : u ∈ A0
    · simp only [kerOn, indicator_of_mem (hiff.mpr hu), indicator_of_mem hu]
      ring_nf
    · simp only [kerOn, indicator_of_notMem (mt hiff.mp hu), indicator_of_notMem hu]
  have hint0 : Integrable (A0.indicator fun u : ℂ => (u ^ 2)⁻¹) := by
    rw [← heq]; exact hint.comp_add_right z
  rw [heq, integral_eq_polar _ ((by fun_prop : Measurable fun u : ℂ => (u ^ 2)⁻¹).indicator hA0)
    hint0]
  refine (setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℂ))
    fun r hr => ?_).trans (integral_zero _ _)
  have hr0 : 0 < r := hr
  by_cases hin : r < S ∧ ε < r
  · have : EqOn (fun θ => (r : ℂ) * A0.indicator (fun u : ℂ => (u ^ 2)⁻¹) (circleMap 0 r θ))
        (fun θ => (r : ℂ) * ((circleMap 0 r θ) ^ 2)⁻¹) (Ioo (-π) π) := by
      intro θ _
      have hm : circleMap 0 r θ ∈ A0 := by
        simp [A0, abs_of_pos hr0, hin.1, hin.2]
      simp only [indicator_of_mem hm]
    rw [setIntegral_congr_fun measurableSet_Ioo this, integral_const_mul, angular_inv_sq hr0,
      mul_zero]
  · have : EqOn (fun θ => (r : ℂ) * A0.indicator (fun u : ℂ => (u ^ 2)⁻¹) (circleMap 0 r θ))
        (fun _ => (0 : ℂ)) (Ioo (-π) π) := by
      intro θ _
      have hm : circleMap 0 r θ ∉ A0 := by
        simp only [A0, mem_inter_iff, Metric.mem_ball, dist_zero_right, mem_ofPred_eq,
          norm_circleMap_zero, abs_of_pos hr0]
        tauto
      simp only [indicator_of_notMem hm, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioo this, integral_zero]

/-- Volume of a centred annulus. -/
theorem volume_real_annulus {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    volume.real (Metric.ball (0 : ℂ) b \ Metric.ball 0 a) = π * (b ^ 2 - a ^ 2) := by
  rw [measureReal_sdiff (Metric.ball_subset_ball hab) Metric.isOpen_ball.measurableSet
    (measure_ball_lt_top).ne,
    measureReal_def, measureReal_def, Complex.volume_ball, Complex.volume_ball]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal (ha.trans hab), ENNReal.coe_toReal, NNReal.coe_real_pi]
  ring

/-- **The kernel has principal value `0` over a disk containing `z`.** For `|z| < R` and
`0 < ε < R - |z|`, `∫_{|w - z| > ε} 1_{|w| < R} (z - w)⁻² dw = 0`. -/
theorem setIntegral_kerOn_ball {z : ℂ} {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R - ‖z‖) :
    ∫ w in {w : ℂ | ε < ‖w - z‖}, kerOn z (Metric.ball 0 R) w = 0 := by
  set U := {w : ℂ | ε < ‖w - z‖} with hU
  have hUm : MeasurableSet U := (isOpen_lt continuous_const (by fun_prop)).measurableSet
  set a := ‖z‖ with ha
  have ha0 : 0 ≤ a := norm_nonneg z
  -- integrability of the pieces
  have hintU : ∀ c : ℂ, ∀ S : ℝ, Integrable (kerOn z (Metric.ball c S ∩ U)) := fun c S =>
    integrable_kerOn (Metric.isOpen_ball.measurableSet.inter hUm)
      (lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top) hε
      fun w hw => hw.2.le
  set F : ℝ → ℂ := fun S => ∫ w, kerOn z (Metric.ball 0 S ∩ U) w with hF
  have hstart : ∫ w in U, kerOn z (Metric.ball 0 R) w = F R := by
    rw [← integral_indicator hUm, hF]
    congr 1
    ext w
    simp only [kerOn, indicator_indicator, inter_comm]
  -- (a) `F` is constant for `S ≥ R`
  have hconst : ∀ S, R ≤ S → F S = F R := by
    intro S hS
    have hsplit : kerOn z (Metric.ball 0 S ∩ U) =
        kerOn z (Metric.ball 0 R ∩ U) + kerOn z (Metric.ball 0 S \ Metric.ball 0 R) := by
      have hsub : Metric.ball (0 : ℂ) S \ Metric.ball 0 R ⊆ U := fun w hw => by
        have h1 : R ≤ ‖w‖ := by simpa using hw.2
        have h2 := norm_sub_norm_le w z
        change ε < ‖w - z‖
        linarith
      have hset : Metric.ball (0 : ℂ) S ∩ U =
          (Metric.ball 0 R ∩ U) ∪ (Metric.ball 0 S \ Metric.ball 0 R) := by
        ext w
        constructor
        · rintro ⟨h1, h2⟩
          by_cases h : w ∈ Metric.ball (0 : ℂ) R
          · exact Or.inl ⟨h, h2⟩
          · exact Or.inr ⟨h1, h⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨Metric.ball_subset_ball hS h1, h2⟩
          · exact ⟨h1, hsub ⟨h1, h2⟩⟩
      have hdisj : Disjoint (Metric.ball (0 : ℂ) R ∩ U) (Metric.ball 0 S \ Metric.ball 0 R) :=
        disjoint_left.mpr fun w h1 h2 => h2.2 h1.1
      simp only [kerOn]
      rw [hset, indicator_union_of_disjoint hdisj]
      rfl
    have hint2 : Integrable (kerOn z (Metric.ball 0 S \ Metric.ball 0 R)) := by
      refine integrable_kerOn (Metric.isOpen_ball.measurableSet.diff
        Metric.isOpen_ball.measurableSet)
        (lt_of_le_of_lt (measure_mono sdiff_subset) measure_ball_lt_top)
        (show 0 < R - a by linarith) fun w hw => ?_
      have h1 : R ≤ ‖w‖ := by simpa using hw.2
      have h2 := norm_sub_norm_le w z
      linarith
    simp only [hF]
    rw [hsplit]
    simp only [Pi.add_apply]
    rw [integral_add (hintU 0 R) hint2, integral_kerOn_annulus (by linarith), add_zero]
  -- (b) and (c): comparison with the disk about `z`
  have hbound : ∀ S, R ≤ S → 2 * a ≤ S → ‖F R‖ ≤ 16 * π * a / S := by
    intro S hRS haS
    have hS0 : 0 < S := by linarith
    have hSa : 0 < S - a := by linarith
    have hG : ∫ w, kerOn z (Metric.ball z S ∩ U) w = 0 := integral_kerOn_annulus_center hε
    have hdiff : F R =
        ∫ w, (kerOn z (Metric.ball 0 S ∩ U) w - kerOn z (Metric.ball z S ∩ U) w) := by
      rw [integral_sub (hintU 0 S) (hintU z S), hG, sub_zero, ← hconst S hRS]
    set A := Metric.ball (0 : ℂ) (S + a) \ Metric.ball 0 (S - a)
    have hAm : MeasurableSet A :=
      Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
    set c := ((S - a) ^ 2)⁻¹
    have hpt : ∀ w, ‖kerOn z (Metric.ball 0 S ∩ U) w - kerOn z (Metric.ball z S ∩ U) w‖ ≤
        A.indicator (fun _ => c) w := by
      intro w
      have hk : ∀ d : ℝ, 0 < d → d ≤ ‖w - z‖ → ‖((z - w) ^ 2)⁻¹‖ ≤ (d ^ 2)⁻¹ := fun d hd hdw => by
        rw [norm_inv, norm_pow, norm_sub_rev]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hd.le hdw 2)
      have hzw := norm_sub_norm_le w z
      have hzw' := norm_sub_le w z
      have hwz : ‖w‖ ≤ ‖w - z‖ + a := by
        have := norm_add_le (w - z) z
        simpa using this
      by_cases h1 : w ∈ Metric.ball (0 : ℂ) S ∩ U <;> by_cases h2 : w ∈ Metric.ball z S ∩ U
      · simp only [kerOn, indicator_of_mem h1, indicator_of_mem h2, sub_self, norm_zero]
        exact indicator_nonneg (fun _ _ => by positivity) w
      · have hw2 : S ≤ ‖w - z‖ := by
          by_contra hh
          exact h2 ⟨by simpa [Metric.mem_ball, dist_eq_norm] using not_le.mp hh, h1.2⟩
        have hw1 : ‖w‖ < S := by simpa using h1.1
        have hA : w ∈ A := by
          simp only [A, Set.mem_sdiff, Metric.mem_ball, dist_zero_right, not_lt]
          constructor <;> linarith
        simp only [kerOn, indicator_of_mem h1, indicator_of_notMem h2, sub_zero,
          indicator_of_mem hA]
        exact hk (S - a) hSa (by linarith)
      · have hw1 : S ≤ ‖w‖ := by
          by_contra hh
          exact h1 ⟨by simpa using not_le.mp hh, h2.2⟩
        have hw2 : ‖w - z‖ < S := by simpa [Metric.mem_ball, dist_eq_norm] using h2.1
        have hA : w ∈ A := by
          simp only [A, Set.mem_sdiff, Metric.mem_ball, dist_zero_right, not_lt]
          constructor <;> linarith
        simp only [kerOn, indicator_of_notMem h1, indicator_of_mem h2, zero_sub, norm_neg,
          indicator_of_mem hA]
        exact hk (S - a) hSa (by linarith)
      · simp only [kerOn, indicator_of_notMem h1, indicator_of_notMem h2, sub_zero, norm_zero]
        exact indicator_nonneg (fun _ _ => by positivity) w
    have hbint : Integrable (A.indicator fun _ : ℂ => c) :=
      (integrable_indicator_iff hAm).mpr
        (integrableOn_const (lt_of_le_of_lt (measure_mono sdiff_subset) measure_ball_lt_top).ne)
    rw [hdiff]
    refine (norm_integral_le_of_norm_le hbint (Eventually.of_forall hpt)).trans ?_
    rw [integral_indicator_const _ hAm, volume_real_annulus hSa.le (by linarith), smul_eq_mul]
    have hc : c ≤ 4 / S ^ 2 := by
      simp only [c]
      rw [inv_le_comm₀ (by positivity) (by positivity), inv_div,
        div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
      nlinarith
    calc π * ((S + a) ^ 2 - (S - a) ^ 2) * c ≤ π * ((S + a) ^ 2 - (S - a) ^ 2) * (4 / S ^ 2) := by
          gcongr
          exact mul_nonneg pi_pos.le (by nlinarith)
      _ = 16 * π * a / S := by field_simp; ring
  -- conclusion
  rw [hstart]
  have hlim : Tendsto (fun S : ℝ => 16 * π * a / S) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hle : ‖F R‖ ≤ 0 := ge_of_tendsto hlim
    (eventually_atTop.mpr ⟨max R (2 * a), fun S hS =>
      hbound S (le_of_max_le_left hS) (le_of_max_le_right hS)⟩)
  exact norm_le_zero_iff.mp hle

/-! ### Evaluating the transform by subtracting a disk -/

/-- **Principal value by subtracting a disk.** If, near `z`, `f` differs from the constant `c`
times the indicator of a disk `|w| < R` containing `z` by `O(|w - z|)`, then the
Beurling–Ahlfors transform of `f` at `z` exists as a limit and equals the absolutely convergent
integral `-(1/π) ∫ (f(w) - c 1_{|w|<R}) / (z - w)² dw`. -/
theorem beurlingTransform_eq_of_lipschitz {f : ℂ → ℂ} {z : ℂ} (hfm : Measurable f)
    (hf : Integrable f) (c : ℂ) {R δ L : ℝ} (hR : ‖z‖ < R) (hδ : 0 < δ)
    (hL : ∀ w ∈ Metric.ball z δ,
      ‖f w - (Metric.ball 0 R).indicator (fun _ => c) w‖ ≤ L * ‖w - z‖) :
    beurlingTransform f z = -(1 / ((π : ℝ) : ℂ)) *
      ∫ w, (f w - (Metric.ball 0 R).indicator (fun _ => c) w) / (z - w) ^ 2 := by
  set e : ℂ → ℂ := (Metric.ball 0 R).indicator (fun _ => c) with he
  have hem : Measurable e := measurable_const.indicator Metric.isOpen_ball.measurableSet
  have hei : Integrable e :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
      (integrableOn_const measure_ball_lt_top.ne)
  have hgi : Integrable fun w => (f w - e w) / (z - w) ^ 2 :=
    integrable_div_sq (g := fun w => f w - e w) (hfm.sub hem) (hf.sub hei) hδ hL
  refine Tendsto.limUnder_eq ?_
  refine ((tendsto_setIntegral_trunc z hgi).const_mul (-(1 / ((π : ℝ) : ℂ)))).congr' ?_
  have hpos : 0 < R - ‖z‖ := sub_pos.mpr hR
  filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
  set U := {w : ℂ | ε < ‖w - z‖}
  have hUm : MeasurableSet U := (isOpen_lt continuous_const (by fun_prop)).measurableSet
  have hk : IntegrableOn (kerOn z (Metric.ball 0 R)) U := by
    rw [← integrable_indicator_iff hUm]
    have : U.indicator (kerOn z (Metric.ball 0 R)) = kerOn z (Metric.ball 0 R ∩ U) := by
      ext w; simp only [kerOn, indicator_indicator, inter_comm]
    rw [this]
    exact integrable_kerOn (Metric.isOpen_ball.measurableSet.inter hUm)
      (lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top) hε.1
      fun w hw => hw.2.le
  have hsplit : ∀ w, f w / (z - w) ^ 2 =
      (f w - e w) / (z - w) ^ 2 + c * kerOn z (Metric.ball 0 R) w := by
    intro w
    by_cases hw : w ∈ Metric.ball (0 : ℂ) R
    · simp only [he, kerOn, indicator_of_mem hw]
      ring
    · simp only [he, kerOn, indicator_of_notMem hw]
      ring
  simp only [beurlingTrunc]
  congr 1
  simp_rw [hsplit]
  rw [integral_add hgi.integrableOn (hk.const_mul c), integral_const_mul,
    setIntegral_kerOn_ball hε.1 hε.2, mul_zero, add_zero]

/-! ### Polar evaluation and the Lipschitz hypothesis -/

theorem continuous_kernel_circle {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (hrz : r ≠ ‖z‖) :
    Continuous fun θ : ℝ => ((z - circleMap 0 r θ) ^ 2)⁻¹ := by
  refine Continuous.inv₀ (by fun_prop) fun θ h => hrz ?_
  have : circleMap 0 r θ = z := (sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)).symm
  rw [← this, norm_circleMap_zero, abs_of_nonneg hr]

/-- **Polar evaluation for integrands with angular frequencies `0` and `2`.** -/
theorem integral_eq_polar_two_terms {F : ℂ → ℂ} {z : ℂ} (hz0 : z ≠ 0) (hFm : Measurable F)
    (hFi : Integrable F) (p q : ℝ → ℂ)
    (hpq : ∀ r : ℝ, 0 < r → ∀ θ : ℝ, F (circleMap 0 r θ) =
      p r * ((z - circleMap 0 r θ) ^ 2)⁻¹ +
        q r * ((circleMap 0 r θ) ^ 2 * ((z - circleMap 0 r θ) ^ 2)⁻¹)) :
    ∫ w, F w = ∫ r in Ioi (0 : ℝ), (r : ℂ) *
      (p r * (if r < ‖z‖ then 2 * π / z ^ 2 else 0) +
        q r * (if r < ‖z‖ then 0 else (2 * π : ℂ))) := by
  rw [integral_eq_polar F hFm hFi]
  have hae : ∀ᵐ r : ℝ, r ∉ ({‖z‖} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton ‖z‖)
  refine setIntegral_congr_ae measurableSet_Ioi (hae.mono fun r hrz' hr => ?_)
  have hrz : r ≠ ‖z‖ := hrz'
  have hr0 : 0 < r := hr
  simp_rw [hpq r hr0]
  have hk := continuous_kernel_circle (z := z) hr0.le hrz
  have i1 : IntegrableOn (fun θ => p r * ((z - circleMap 0 r θ) ^ 2)⁻¹) (Ioo (-π) π) :=
    ((continuous_const.mul hk).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have i2 : IntegrableOn (fun θ => q r * ((circleMap 0 r θ) ^ 2 * ((z - circleMap 0 r θ) ^ 2)⁻¹))
      (Ioo (-π) π) :=
    ((continuous_const.mul ((by fun_prop : Continuous fun θ => (circleMap 0 r θ) ^ 2).mul
      hk)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  simp_rw [mul_add]
  rw [integral_add (i1.const_mul _) (i2.const_mul _)]
  simp only [integral_const_mul]
  rw [angular_kernel hz0 hr0 hrz, angular_sq_kernel hr0 hrz]

/-- **The Lipschitz hypothesis from smoothness.** If `f` agrees near `z` with a function `f₀`
that is `C¹` at `z`, and `|z| < R`, then near `z`, `f` differs from `f₀(z) 1_{|w|<R}` by
`O(|w - z|)`. -/
theorem exists_lipschitz_of_contDiffAt {f f₀ : ℂ → ℂ} {z : ℂ} {R : ℝ} (hR : ‖z‖ < R)
    (hf₀ : ContDiffAt ℝ 1 f₀ z) (heq : f =ᶠ[𝓝 z] f₀) :
    ∃ δ > 0, ∃ L : ℝ, ∀ w ∈ Metric.ball z δ,
      ‖f w - (Metric.ball 0 R).indicator (fun _ => f₀ z) w‖ ≤ L * ‖w - z‖ := by
  obtain ⟨K, t, ht, hK⟩ := hf₀.exists_lipschitzOnWith
  have hball : Metric.ball (0 : ℂ) R ∈ 𝓝 z :=
    Metric.isOpen_ball.mem_nhds (by simpa using hR)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem ht hball) heq)
  refine ⟨δ, hδ, K, fun w hw => ?_⟩
  have hw : w ∈ (t ∩ Metric.ball 0 R) ∩ {x | f x = f₀ x} := hsub hw
  have hz : z ∈ t := mem_of_mem_nhds ht
  rw [indicator_of_mem hw.1.2, show f w = f₀ w from hw.2, ← dist_eq_norm, ← dist_eq_norm]
  exact hK.dist_le_mul w hw.1.1 z hz

/-- `∫_{(0,∞)} 1_{r<a} g(r) dr = ∫_0^a g`. -/
theorem setIntegral_Ioi_indicator_Iio {g : ℝ → ℂ} {a : ℝ} (ha : 0 ≤ a) :
    ∫ r in Ioi (0 : ℝ), (Iio a).indicator g r = ∫ r in (0 : ℝ)..a, g r := by
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le ha]

/-- `∫_{(0,∞)} 1_{a<r<b} g(r) dr = ∫_a^b g`. -/
theorem setIntegral_Ioi_indicator_Ioo {g : ℝ → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ r in Ioi (0 : ℝ), (Ioo a b).indicator g r = ∫ r in a..b, g r := by
  rw [setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr fun r (hr : r ∈ Ioo a b) => lt_of_le_of_lt ha hr.1,
    ← integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hab]

/-- **Evaluation formula.** Combines `beurlingTransform_eq_of_lipschitz` with the polar
evaluation: if on the circle of radius `r` about `0`, `f - c 1_{|w|<R}` equals
`p(r) + q(r) w²`, then `Bf(z) = -(1/π) ∫₀^∞ r (p(r) A₀(r) + q(r) A₂(r)) dr`, where
`A₀(r) = 2π/z²` for `r < |z|` (else `0`) and `A₂(r) = 2π` for `r > |z|` (else `0`). -/
theorem beurlingTransform_eq_polar {f : ℂ → ℂ} {z : ℂ} (hz0 : z ≠ 0) (hfm : Measurable f)
    (hf : Integrable f) (c : ℂ) {R δ L : ℝ} (hR : ‖z‖ < R) (hδ : 0 < δ)
    (hL : ∀ w ∈ Metric.ball z δ,
      ‖f w - (Metric.ball 0 R).indicator (fun _ => c) w‖ ≤ L * ‖w - z‖)
    (p q : ℝ → ℂ)
    (hpq : ∀ r : ℝ, 0 < r → ∀ θ : ℝ,
      f (circleMap 0 r θ) - (Metric.ball 0 R).indicator (fun _ => c) (circleMap 0 r θ) =
        p r + q r * (circleMap 0 r θ) ^ 2) :
    beurlingTransform f z = -(1 / ((π : ℝ) : ℂ)) * ∫ r in Ioi (0 : ℝ), (r : ℂ) *
      (p r * (if r < ‖z‖ then 2 * π / z ^ 2 else 0) +
        q r * (if r < ‖z‖ then 0 else (2 * π : ℂ))) := by
  rw [beurlingTransform_eq_of_lipschitz hfm hf c hR hδ hL]
  congr 1
  set e : ℂ → ℂ := (Metric.ball 0 R).indicator (fun _ => c)
  have hem : Measurable e := measurable_const.indicator Metric.isOpen_ball.measurableSet
  have hei : Integrable e :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
      (integrableOn_const measure_ball_lt_top.ne)
  refine integral_eq_polar_two_terms hz0 ((hfm.sub hem).div (by fun_prop))
    (integrable_div_sq (g := fun w => f w - e w) (hfm.sub hem) (hf.sub hei) hδ hL) p q
    fun r hr θ => ?_
  simp only [e] at hpq ⊢
  simp only [Pi.div_apply, Pi.sub_apply]
  rw [hpq r hr θ]
  ring

theorem norm_circleMap_zero_of_pos {r : ℝ} (hr : 0 < r) (θ : ℝ) : ‖circleMap 0 r θ‖ = r := by
  rw [norm_circleMap_zero, abs_of_pos hr]

theorem radialTest_circleMap (α : ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    radialTest α (circleMap 0 r θ) = if r < 1 then ((r ^ α : ℝ) : ℂ) else 0 := by
  simp only [radialTest, indicator, Metric.mem_ball, dist_zero_right,
    norm_circleMap_zero_of_pos hr]

theorem quadTest_circleMap (α : ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    quadTest α (circleMap 0 r θ) =
      (if r < 1 then ((r ^ (α - 2) : ℝ) : ℂ) else 0) * (circleMap 0 r θ) ^ 2 := by
  simp only [quadTest, indicator, Metric.mem_ball, dist_zero_right,
    norm_circleMap_zero_of_pos hr]
  split_ifs <;> ring

theorem integrable_radialTest {α : ℝ} (hα : -2 < α) : Integrable (radialTest α) := by
  rw [← memLp_one_iff_integrable]
  have h := eLpNorm_radialTest (α := α) (p := 1) one_pos (by linarith)
  rw [ENNReal.ofReal_one] at h
  rw [memLp_iff, h]
  exact (testNorm_pos_ne_top one_pos (by linarith)).2.lt_top

theorem integrable_quadTest {α : ℝ} (hα : -2 < α) (hα0 : α ≠ 0) : Integrable (quadTest α) := by
  rw [← memLp_one_iff_integrable]
  have h := eLpNorm_quadTest (α := α) (p := 1) hα0 one_pos (by linarith)
  rw [ENNReal.ofReal_one] at h
  rw [memLp_iff, h]
  exact (testNorm_pos_ne_top one_pos (by linarith)).2.lt_top

/-- `IntegrableOn` on `(0, ∞)` of an interval indicator. -/
theorem integrableOn_Ioi_indicator_Ioo {g : ℝ → ℂ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) : IntegrableOn ((Ioo a b).indicator g) (Ioi 0) :=
  ((integrable_indicator_iff measurableSet_Ioo).mpr
    ((hg.1.mono_set Ioo_subset_Ioc_self))).integrableOn

/-! ### The four closed forms -/

/-- **Radial test function, outside the disk.** -/
theorem beurling_radialTest_out {α : ℝ} (hα : -2 < α) {z : ℂ} (hz : 1 < ‖z‖) :
    beurlingTransform (radialTest α) z = -((2 / (2 + α) : ℝ) : ℂ) / z ^ 2 := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz; linarith
  have hlip : ∀ w ∈ Metric.ball z (‖z‖ - 1), ‖radialTest α w -
      (Metric.ball 0 (‖z‖ + 1)).indicator (fun _ => (0 : ℂ)) w‖ ≤ 0 * ‖w - z‖ := by
    intro w hw
    have h1 : ‖w - z‖ < ‖z‖ - 1 := by simpa [dist_eq_norm] using hw
    have h2 := norm_sub_norm_le z w
    rw [norm_sub_rev] at h1
    have hnot : w ∉ Metric.ball (0 : ℂ) 1 := by
      simp only [Metric.mem_ball, dist_zero_right]; linarith
    simp [radialTest, indicator_of_notMem hnot]
  rw [beurlingTransform_eq_polar hz0 (measurable_radialTest α) (integrable_radialTest hα) 0
    (by linarith) (by linarith) hlip (fun r => if r < 1 then ((r ^ α : ℝ) : ℂ) else 0) 0
    (fun r hr θ => by simp [radialTest_circleMap α hr])]
  have hcongr : ∀ r ∈ Ioi (0 : ℝ), (r : ℂ) * ((if r < 1 then ((r ^ α : ℝ) : ℂ) else 0) *
      (if r < ‖z‖ then 2 * π / z ^ 2 else 0) + (0 : ℝ → ℂ) r *
        (if r < ‖z‖ then 0 else (2 * π : ℂ))) =
      (Ioo 0 1).indicator (fun r => 2 * π / z ^ 2 * ((r ^ (α + 1) : ℝ) : ℂ)) r := by
    intro r hr
    have hr0 : 0 < r := hr
    by_cases h1 : r < 1
    · have hz' : r < ‖z‖ := by linarith
      rw [indicator_of_mem (show r ∈ Ioo 0 1 from ⟨hr0, h1⟩), Real.rpow_add_one hr0.ne']
      simp only [h1, hz', ↓reduceIte, Pi.zero_apply, zero_mul, add_zero]
      push_cast
      ring
    · rw [indicator_of_notMem (fun (h : r ∈ Ioo 0 1) => h1 h.2)]
      simp [h1]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    setIntegral_Ioi_indicator_Ioo le_rfl zero_le_one, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, integral_rpow (Or.inl (by linarith)), Real.one_rpow,
    Real.zero_rpow (by linarith)]
  have h2α : (2 + α : ℂ) ≠ 0 := by exact_mod_cast (show (2 + α) ≠ 0 by linarith)
  have h2α' : (α + 1 + 1 : ℂ) ≠ 0 := by exact_mod_cast (show (α + 1 + 1) ≠ 0 by linarith)
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  push_cast
  field_simp
  ring

/-- **Quadratic test function, outside the disk.** -/
theorem beurling_quadTest_out {α : ℝ} (hα : -2 < α) (hα0 : α ≠ 0) {z : ℂ} (hz : 1 < ‖z‖) :
    beurlingTransform (quadTest α) z = 0 := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz; linarith
  have hlip : ∀ w ∈ Metric.ball z (‖z‖ - 1), ‖quadTest α w -
      (Metric.ball 0 (‖z‖ + 1)).indicator (fun _ => (0 : ℂ)) w‖ ≤ 0 * ‖w - z‖ := by
    intro w hw
    have h1 : ‖w - z‖ < ‖z‖ - 1 := by simpa [dist_eq_norm] using hw
    have h2 := norm_sub_norm_le z w
    rw [norm_sub_rev] at h1
    have hnot : w ∉ Metric.ball (0 : ℂ) 1 := by
      simp only [Metric.mem_ball, dist_zero_right]; linarith
    simp [quadTest, indicator_of_notMem hnot]
  rw [beurlingTransform_eq_polar hz0 (measurable_quadTest α) (integrable_quadTest hα hα0) 0
    (by linarith) (by linarith) hlip 0 (fun r => if r < 1 then ((r ^ (α - 2) : ℝ) : ℂ) else 0)
    (fun r hr θ => by simp [quadTest_circleMap α hr])]
  have hcongr : ∀ r ∈ Ioi (0 : ℝ), (r : ℂ) * ((0 : ℝ → ℂ) r *
      (if r < ‖z‖ then 2 * π / z ^ 2 else 0) + (if r < 1 then ((r ^ (α - 2) : ℝ) : ℂ) else 0) *
        (if r < ‖z‖ then 0 else (2 * π : ℂ))) = 0 := by
    intro r _
    by_cases h1 : r < 1
    · simp [show r < ‖z‖ by linarith]
    · simp [h1]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_zero, mul_zero]

theorem contDiffAt_ofReal_comp {g : ℂ → ℝ} {z : ℂ} (hg : ContDiffAt ℝ 1 g z) :
    ContDiffAt ℝ 1 (fun w => ((g w : ℝ) : ℂ)) z :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp z hg

theorem contDiffAt_norm_rpow {z : ℂ} (hz : z ≠ 0) (s : ℝ) :
    ContDiffAt ℝ 1 (fun w : ℂ => ((‖w‖ ^ s : ℝ) : ℂ)) z :=
  contDiffAt_ofReal_comp ((contDiffAt_norm ℝ hz).rpow_const_of_ne (norm_ne_zero_iff.mpr hz))

theorem indicator_ball_circleMap (R : ℝ) (c : ℂ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    (Metric.ball (0 : ℂ) R).indicator (fun _ => c) (circleMap 0 r θ) = if r < R then c else 0 := by
  simp only [indicator, Metric.mem_ball, dist_zero_right, norm_circleMap_zero_of_pos hr]

theorem conj_eq_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) / z := by
  rw [eq_div_iff hz, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Radial test function, inside the disk.** -/
theorem beurling_radialTest_in {α : ℝ} (hα : -2 < α) {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    beurlingTransform (radialTest α) z =
      ((α / (2 + α) * ‖z‖ ^ (α - 2) : ℝ) : ℂ) * (starRingEnd ℂ z) ^ 2 := by
  set a := ‖z‖ with ha_def
  have ha : 0 < a := norm_pos_iff.mpr hz0
  set R := (a + 1) / 2
  have haR : a < R := by simp only [R]; linarith
  have hR1 : R < 1 := by simp only [R]; linarith
  set f₀ : ℂ → ℂ := fun w => ((‖w‖ ^ α : ℝ) : ℂ)
  have heq : radialTest α =ᶠ[𝓝 z] f₀ :=
    Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds (by simpa using hz))
      fun w hw => indicator_of_mem hw _
  obtain ⟨δ, hδ, L, hL⟩ := exists_lipschitz_of_contDiffAt haR (contDiffAt_norm_rpow hz0 α) heq
  set c : ℂ := f₀ z
  rw [beurlingTransform_eq_polar hz0 (measurable_radialTest α) (integrable_radialTest hα) c
    haR hδ hL (fun r => (if r < 1 then ((r ^ α : ℝ) : ℂ) else 0) - (if r < R then c else 0)) 0
    (fun r hr θ => by
      rw [radialTest_circleMap α hr, indicator_ball_circleMap R c hr]; simp)]
  have hcongr : ∀ r ∈ Ioi (0 : ℝ), (r : ℂ) * (((if r < 1 then ((r ^ α : ℝ) : ℂ) else 0) -
      (if r < R then c else 0)) * (if r < a then 2 * π / z ^ 2 else 0) + (0 : ℝ → ℂ) r *
        (if r < a then 0 else (2 * π : ℂ))) =
      (Ioo 0 a).indicator (fun r => 2 * π / z ^ 2 * ((r ^ (α + 1) - a ^ α * r : ℝ) : ℂ)) r := by
    intro r hr
    have hr0 : 0 < r := hr
    by_cases h1 : r < a
    · have h2 : r < 1 := by linarith
      have h3 : r < R := by linarith
      rw [indicator_of_mem (show r ∈ Ioo 0 a from ⟨hr0, h1⟩), Real.rpow_add_one hr0.ne']
      simp only [h1, h2, h3, ↓reduceIte, Pi.zero_apply, zero_mul, add_zero, c, f₀]
      push_cast
      ring
    · rw [indicator_of_notMem (fun (h : r ∈ Ioo 0 a) => h1 h.2)]
      simp [h1]
  have hi1 : IntervalIntegrable (fun r : ℝ => r ^ (α + 1)) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hi2 : IntervalIntegrable (fun r : ℝ => a ^ α * r) volume 0 a :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    setIntegral_Ioi_indicator_Ioo le_rfl ha.le, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_sub hi1 hi2,
    integral_rpow (Or.inl (by linarith)), intervalIntegral.integral_const_mul, integral_id,
    Real.zero_rpow (by linarith), conj_eq_of_ne_zero hz0]
  have hp2 : a ^ (α + 1 + 1) = a ^ α * a ^ 2 := by
    rw [add_assoc, Real.rpow_add ha, one_add_one_eq_two, Real.rpow_two]
  have hm2 : a ^ (α - 2) = a ^ α / a ^ 2 := by
    rw [Real.rpow_sub ha, Real.rpow_two]
  rw [hp2, hm2]
  have h2α : (2 + α : ℂ) ≠ 0 := by exact_mod_cast (show (2 + α) ≠ 0 by linarith)
  have h2α' : (α + 1 + 1 : ℂ) ≠ 0 := by exact_mod_cast (show (α + 1 + 1) ≠ 0 by linarith)
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  push_cast
  field_simp
  ring

/-- **Quadratic test function, inside the disk.** -/
theorem beurling_quadTest_in {α : ℝ} (hα : -2 < α) (hα0 : α ≠ 0) {z : ℂ} (hz0 : z ≠ 0)
    (hz : ‖z‖ < 1) :
    beurlingTransform (quadTest α) z = (((2 + α) / α * ‖z‖ ^ α - 2 / α : ℝ) : ℂ) := by
  set a := ‖z‖ with ha_def
  have ha : 0 < a := norm_pos_iff.mpr hz0
  set R := (a + 1) / 2
  have haR : a < R := by simp only [R]; linarith
  have hR1 : R < 1 := by simp only [R]; linarith
  set f₀ : ℂ → ℂ := fun w => w ^ 2 * ((‖w‖ ^ (α - 2) : ℝ) : ℂ)
  have heq : quadTest α =ᶠ[𝓝 z] f₀ :=
    Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds (by simpa using hz))
      fun w hw => indicator_of_mem hw _
  have hf₀ : ContDiffAt ℝ 1 f₀ z :=
    (contDiffAt_id.pow 2).mul (contDiffAt_norm_rpow hz0 (α - 2))
  obtain ⟨δ, hδ, L, hL⟩ := exists_lipschitz_of_contDiffAt haR hf₀ heq
  set c : ℂ := f₀ z
  rw [beurlingTransform_eq_polar hz0 (measurable_quadTest α) (integrable_quadTest hα hα0) c
    haR hδ hL (fun r => -(if r < R then c else 0))
    (fun r => if r < 1 then ((r ^ (α - 2) : ℝ) : ℂ) else 0)
    (fun r hr θ => by
      rw [quadTest_circleMap α hr, indicator_ball_circleMap R c hr]; ring)]
  have hae : ∀ᵐ r : ℝ, r ∉ ({a} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton a)
  have hcongr : ∀ᵐ r : ℝ, r ∈ Ioi (0 : ℝ) → (r : ℂ) * ((-(if r < R then c else 0)) *
      (if r < a then 2 * π / z ^ 2 else 0) + (if r < 1 then ((r ^ (α - 2) : ℝ) : ℂ) else 0) *
        (if r < a then 0 else (2 * π : ℂ))) =
      (Ioo 0 a).indicator (fun r => -(2 * π * c / z ^ 2) * ((r : ℝ) : ℂ)) r +
        (Ioo a 1).indicator (fun r => 2 * π * ((r ^ (α - 1) : ℝ) : ℂ)) r := by
    filter_upwards [hae] with r hra hr
    have hra' : r ≠ a := hra
    have hr0 : 0 < r := hr
    by_cases h1 : r < a
    · have h2 : r < 1 := by linarith
      have h3 : r < R := by linarith
      rw [indicator_of_mem (show r ∈ Ioo 0 a from ⟨hr0, h1⟩),
        indicator_of_notMem (fun (h : r ∈ Ioo a 1) => absurd h.1 (not_lt.mpr h1.le))]
      simp only [h1, h2, h3, ↓reduceIte]
      ring
    · have h1' : a < r := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm hra')
      rw [indicator_of_notMem (fun (h : r ∈ Ioo 0 a) => h1 h.2)]
      by_cases h2 : r < 1
      · rw [indicator_of_mem (show r ∈ Ioo a 1 from ⟨h1', h2⟩)]
        have : r ^ (α - 1) = r ^ (α - 2) * r := by
          rw [← Real.rpow_add_one hr0.ne']; ring_nf
        simp only [h1, h2, ↓reduceIte, this]
        push_cast
        ring
      · rw [indicator_of_notMem (fun (h : r ∈ Ioo a 1) => h2 h.2)]
        simp [h1, h2]
  have hi1 : IntervalIntegrable (fun r : ℝ => -(2 * π * c / z ^ 2) * ((r : ℝ) : ℂ)) volume 0 a :=
    (continuous_const.mul Complex.continuous_ofReal).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun r : ℝ => 2 * π * ((r ^ (α - 1) : ℝ) : ℂ)) volume a 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_id.rpow_const fun x hx => Or.inl ?_))
    have : a ≤ x := by
      rw [uIcc_of_le hz.le] at hx
      exact hx.1
    exact (ha.trans_le this).ne'
  rw [setIntegral_congr_ae measurableSet_Ioi hcongr,
    integral_add (integrableOn_Ioi_indicator_Ioo hi1) (integrableOn_Ioi_indicator_Ioo hi2),
    setIntegral_Ioi_indicator_Ioo le_rfl ha.le, setIntegral_Ioi_indicator_Ioo ha.le hz.le,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, integral_id,
    integral_rpow (Or.inr ⟨by intro h; apply hα0; linarith, by
      rw [uIcc_of_le hz.le]; exact fun h => absurd h.1 (not_le.mpr ha)⟩)]
  simp only [sub_add_cancel, Real.one_rpow, c, f₀]
  have hm2 : a ^ (α - 2) = a ^ α / a ^ 2 := by
    rw [Real.rpow_sub ha, Real.rpow_two]
  rw [hm2]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα0
  push_cast
  field_simp
  ring

/-! ### Main results -/

/-- **Lehto's test formulas hold.** For every real $\alpha$ with $-2 < \alpha < 0$, the
Beurling–Ahlfors transforms of $|w|^\alpha \mathbf{1}_{|w|<1}$ and of
$w^2 |w|^{\alpha-2} \mathbf{1}_{|w|<1}$ have the closed forms `RadialTestFormula α` and
`QuadTestFormula α`. This discharges the named hypothesis `BeurlingTestFormulas`. -/
theorem beurlingTestFormulas : BeurlingTestFormulas := by
  intro α hα hα0
  refine ⟨fun z hz0 hz1 => ?_, fun z hz0 hz1 => ?_⟩
  · split_ifs with h
    · exact beurling_radialTest_in hα hz0 h
    · exact beurling_radialTest_out hα (lt_of_le_of_ne (not_lt.mp h) (Ne.symm hz1))
  · split_ifs with h
    · exact beurling_quadTest_in hα hα0.ne hz0 h
    · exact beurling_quadTest_out hα hα0.ne (lt_of_le_of_ne (not_lt.mp h) (Ne.symm hz1))

/-- **Lehto's lower bound, unconditional form.** For every real $p > 1$, every admissible
$L^p$ bound constant $C$ for the Beurling–Ahlfors transform satisfies $p^* - 1 \le C$. -/
theorem lehto_lower_bound {p C : ℝ} (hp : 1 < p) (hB : IsBound p C) : pstar p - 1 ≤ C :=
  lehto_lower_bound_of_isBound beurlingTestFormulas hp hB

/-- **Lehto's lower bound for the norm.** If the Beurling–Ahlfors transform has some admissible
$L^p$ bound for a real $p > 1$, then $p^* - 1 \le \|B\|_p$. -/
theorem lehto_lower_bound_norm {p : ℝ} (hp : 1 < p) (hex : ∃ C, IsBound p C) :
    pstar p - 1 ≤ beurlingNorm p :=
  lehto_lower_bound_of_bounded beurlingTestFormulas hp hex

/-- **Lehto's lower bound, catalogue form, from boundedness alone.** From the named
Calderón–Zygmund hypothesis `BeurlingLpBounded`: for every real $p > 1$,
$p^* - 1 \le \|B\|_p$ (the statement of `lehtoLowerBound_wanted`). -/
theorem lehtoLowerBound_of_lpBounded (hL : BeurlingLpBounded) :
    ∀ p : ℝ, 1 < p → pstar p - 1 ≤ beurlingNorm p :=
  lehtoLowerBound_of_props beurlingTestFormulas hL

end MathlibExt.Analysis.BeurlingAhlforsFormulas
