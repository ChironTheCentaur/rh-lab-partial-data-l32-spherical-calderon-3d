/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.BeurlingAhlfors
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

@[expose] public section

namespace MathlibExt.Analysis.BeurlingAhlforsLehto

open MeasureTheory Set Real Filter Topology
open MathlibExt.Analysis.BeurlingAhlfors

/-!
# Lehto's lower bound for the Beurling--Ahlfors transform

Lehto (1965): `p* - 1 ≤ ‖B‖ₚ` for every `1 < p`. The proof tests the
`L^p` bound on two explicit families supported on the unit disk `𝔻`, for
exponents `-2/p < α < 0`:

* `radialTest α = |w|^α 1_𝔻`, with
  `B(radialTest α) = (α/(2+α)) z̄² |z|^(α-2)` on `𝔻` and
  `-(2/(2+α)) z⁻²` off the closed disk (it is `∂u` for
  `u = z̄|z|^α` on `𝔻`, `u = 1/z` outside, with `∂̄u = (1+α/2)|z|^α 1_𝔻`);
* `quadTest α = w² |w|^(α-2) 1_𝔻`, with
  `B(quadTest α) = ((2+α)/α) |z|^α - 2/α` on `𝔻` and `0` off the closed disk
  (it is `(2/α) ∂u` for `u = z(|z|^α - 1) 1_𝔻`).

Both have `L^p` norm `(2π/(αp+2))^(1/p)`, which blows up as `α ↓ -2/p`. On
`𝔻` the transforms are `c(α)` times the test function up to a bounded
term, with `c(α) → 1/(p-1)` (radial family) and `c(α) → p-1`
(quadratic family); so any admissible bound `C` satisfies
`p* - 1 ≤ C`.

## What is proved and what is named

Proved here (standard axioms): every step of the argument above **given**
the two closed forms of the transform (`RadialTestFormula`,
`QuadTestFormula`), namely the polar-coordinate norm computation
`eLpNorm_radialTest`, the comparison for each fixed `α`, and the limit
`α ↓ -2/p`:

* `lehto_lower_bound_of_isBound` : every admissible `L^p` bound constant
  `C` for `B` satisfies `pstar p - 1 ≤ C`;
* `lehto_lower_bound_of_bounded` : if some admissible bound exists, then
  `pstar p - 1 ≤ beurlingNorm p`;
* `lehtoLowerBound_of_props` : the catalogue statement
  `WantedExt.lehtoLowerBound_wanted`, from `BeurlingTestFormulas` and
  `BeurlingLpBounded`.

Named, not proved here:

* `BeurlingTestFormulas` : the two pointwise closed forms above, for
  every `-2 < α < 0` and every `z` off `{0} ∪ ∂𝔻`. These are principal-value
  integral evaluations (a Cauchy--Pompeiu / Green computation on
  `𝔻 \ B(z, ε)`). Checked numerically (not a proof) at three points each
  for `α ∈ {-1/2, -13/10, -9/5}`.
* `BeurlingLpBounded` : `B` has some admissible `L^p` bound for every
  `1 < p` (the Calderón--Zygmund theorem for `B`). This is unavoidable for
  the catalogue statement: `beurlingNorm p` is `0` when no admissible
  bound exists, so `p* - 1 ≤ beurlingNorm p` itself asserts boundedness.
-/

/-! ### Test functions -/

/-- **Radial test function.** For a real number $\alpha$, the function
$w \mapsto |w|^\alpha$ on the open unit disk of $\mathbb{C}$, extended by $0$ outside it (with
$0^\alpha = 0$ for $\alpha \ne 0$). -/
noncomputable def radialTest (α : ℝ) : ℂ → ℂ :=
  (Metric.ball (0 : ℂ) 1).indicator fun w => ((‖w‖ ^ α : ℝ) : ℂ)

/-- **Quadratic test function.** For a real number $\alpha$, the function
$w \mapsto w^2 |w|^{\alpha - 2}$ on the open unit disk of $\mathbb{C}$, extended by $0$ outside
it. -/
noncomputable def quadTest (α : ℝ) : ℂ → ℂ :=
  (Metric.ball (0 : ℂ) 1).indicator fun w => w ^ 2 * ((‖w‖ ^ (α - 2) : ℝ) : ℂ)

/-- **Closed form of the transform of the radial test function.** For a real number $\alpha$,
the Beurling–Ahlfors transform of $f(w) = |w|^\alpha \mathbf{1}_{|w| < 1}$ is
$Bf(z) = \frac{\alpha}{2 + \alpha} |z|^{\alpha - 2} \bar z^2$ for $0 < |z| < 1$ and
$Bf(z) = -\frac{2}{2 + \alpha} z^{-2}$ for $|z| > 1$. (True for $-2 < \alpha < 0$; not proved
here.) -/
def RadialTestFormula (α : ℝ) : Prop :=
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≠ 1 →
    beurlingTransform (radialTest α) z =
      if ‖z‖ < 1 then ((α / (2 + α) * ‖z‖ ^ (α - 2) : ℝ) : ℂ) * (starRingEnd ℂ z) ^ 2
      else -((2 / (2 + α) : ℝ) : ℂ) / z ^ 2

/-- **Closed form of the transform of the quadratic test function.** For a real number
$\alpha$, the Beurling–Ahlfors transform of $f(w) = w^2 |w|^{\alpha - 2} \mathbf{1}_{|w| < 1}$ is
$Bf(z) = \frac{2 + \alpha}{\alpha} |z|^\alpha - \frac{2}{\alpha}$ for $0 < |z| < 1$ and
$Bf(z) = 0$ for $|z| > 1$. (True for $-2 < \alpha < 0$; not proved here.) -/
def QuadTestFormula (α : ℝ) : Prop :=
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≠ 1 →
    beurlingTransform (quadTest α) z =
      if ‖z‖ < 1 then (((2 + α) / α * ‖z‖ ^ α - 2 / α : ℝ) : ℂ) else 0

/-- **Both closed forms, for every exponent in $(-2, 0)$.** For every real $\alpha$ with
$-2 < \alpha < 0$, the Beurling–Ahlfors transforms of $|w|^\alpha \mathbf{1}_{|w|<1}$ and of
$w^2 |w|^{\alpha-2} \mathbf{1}_{|w|<1}$ have the closed forms of `RadialTestFormula` and
`QuadTestFormula` off $\{0\} \cup \{|z| = 1\}$. Named hypothesis; not proved here. -/
def BeurlingTestFormulas : Prop :=
  ∀ α : ℝ, -2 < α → α < 0 → RadialTestFormula α ∧ QuadTestFormula α

/-- **$L^p$ boundedness of the Beurling–Ahlfors transform.** For every real $p > 1$ the
Beurling–Ahlfors transform has some admissible $L^p$ bound constant. Named hypothesis
(Calderón–Zygmund); not proved here. -/
def BeurlingLpBounded : Prop :=
  ∀ p : ℝ, 1 < p → ∃ C : ℝ, IsBound p C

/-! ### Measurability and norms of the test functions -/

theorem measurable_radialTest (α : ℝ) : Measurable (radialTest α) :=
  (by fun_prop : Measurable fun w : ℂ => ((‖w‖ ^ α : ℝ) : ℂ)).indicator
    Metric.isOpen_ball.measurableSet

theorem measurable_quadTest (α : ℝ) : Measurable (quadTest α) :=
  (by fun_prop : Measurable fun w : ℂ => w ^ 2 * ((‖w‖ ^ (α - 2) : ℝ) : ℂ)).indicator
    Metric.isOpen_ball.measurableSet

/-- Polar coordinates for a radial nonnegative integrand on `ℂ`. -/
theorem lintegral_comp_norm (g : ℝ → ENNReal) (hg : Measurable g) :
    ∫⁻ w : ℂ, g ‖w‖ =
      ENNReal.ofReal (2 * π) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * g r := by
  rw [← Complex.lintegral_comp_polarCoord_symm]
  simp only [Complex.norm_polarCoord_symm, polarCoord_target, smul_eq_mul]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have := lintegral_prod_mul (μ := volume.restrict (Ioi (0 : ℝ)))
    (ν := volume.restrict (Ioo (-π) π))
    (f := fun x : ℝ => ENNReal.ofReal x * g |x|) (g := fun _ : ℝ => (1 : ENNReal))
    (by fun_prop) (by fun_prop)
  simp only [mul_one] at this
  rw [this, setLIntegral_one, Real.volume_Ioo, mul_comm]
  congr 1
  · ring_nf
  · refine setLIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) fun x hx => ?_
    simp only [abs_of_pos (mem_Ioi.mp hx)]

/-- `∫_𝔻 |w|^s dA = 2π/(s+2)` for `s > -2`. -/
theorem lintegral_ball_norm_rpow {s : ℝ} (hs : -2 < s) :
    ∫⁻ w : ℂ, (Metric.ball (0 : ℂ) 1).indicator (fun w => ENNReal.ofReal (‖w‖ ^ s)) w =
      ENNReal.ofReal (2 * π / (s + 2)) := by
  have hg : Measurable ((Iio (1 : ℝ)).indicator fun r : ℝ => ENNReal.ofReal (r ^ s)) :=
    (by fun_prop : Measurable fun r : ℝ => ENNReal.ofReal (r ^ s)).indicator measurableSet_Iio
  have h1 : (fun w : ℂ =>
      (Metric.ball (0 : ℂ) 1).indicator (fun w => ENNReal.ofReal (‖w‖ ^ s)) w) =
      fun w => (Iio (1 : ℝ)).indicator (fun r : ℝ => ENNReal.ofReal (r ^ s)) ‖w‖ := by
    ext w
    by_cases h : ‖w‖ < 1 <;> simp [Set.indicator, h]
  rw [h1, lintegral_comp_norm _ hg]
  have h2 : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
      (Iio (1 : ℝ)).indicator (fun r : ℝ => ENNReal.ofReal (r ^ s)) r =
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (s + 1)) := by
    rw [← Ioi_inter_Iio, inter_comm, ← Measure.restrict_restrict measurableSet_Iio,
      ← lintegral_indicator measurableSet_Iio]
    refine setLIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) fun x hx => ?_
    have hx0 : 0 < x := hx
    by_cases h : x < 1
    · simp only [Set.indicator, mem_Iio, h, ite_true]
      rw [← ENNReal.ofReal_mul hx0.le, Real.rpow_add_one hx0.ne', mul_comm]
    · simp [Set.indicator, h]
  rw [h2]
  have hint : IntegrableOn (fun r : ℝ => r ^ (s + 1)) (Ioo 0 1) := by
    have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by linarith : -1 < s + 1)
    rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at this
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall
      fun x hx => Real.rpow_nonneg hx.1.le _))]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith)), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.one_rpow, Real.zero_rpow (by linarith)]
  field_simp
  ring_nf

/-- Pointwise: `‖radialTest α w‖ₑ ^ p` is the indicator of `|w|^(αp)` on the disk. -/
theorem enorm_radialTest_rpow {α p : ℝ} (hp : 0 < p) (w : ℂ) :
    ‖radialTest α w‖ₑ ^ p =
      (Metric.ball (0 : ℂ) 1).indicator (fun w => ENNReal.ofReal (‖w‖ ^ (α * p))) w := by
  by_cases h : w ∈ Metric.ball (0 : ℂ) 1
  · simp only [radialTest, indicator_of_mem h]
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hp.le,
      ← Real.rpow_mul (norm_nonneg _)]
  · simp only [radialTest, indicator_of_notMem h, eNorm_zero, ENNReal.zero_rpow_of_pos hp]

/-- **`L^p` norm of the radial test function.** `‖|w|^α 1_𝔻‖_p = (2π/(αp+2))^(1/p)` for
`p > 0` and `αp > -2`. -/
theorem eLpNorm_radialTest {α p : ℝ} (hp : 0 < p) (hαp : -2 < α * p) :
    eLpNorm (radialTest α) (ENNReal.ofReal p) volume =
      ENNReal.ofReal (2 * π / (α * p + 2)) ^ (1 / p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simpa using hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
    (measurable_radialTest α).aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  simp_rw [enorm_radialTest_rpow hp]
  rw [lintegral_ball_norm_rpow hαp]

theorem norm_quadTest (α : ℝ) (hα : α ≠ 0) (w : ℂ) : ‖quadTest α w‖ = ‖radialTest α w‖ := by
  by_cases h : w ∈ Metric.ball (0 : ℂ) 1
  · simp only [quadTest, radialTest, indicator_of_mem h]
    rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    by_cases hw : w = 0
    · subst hw
      simp [Real.zero_rpow hα]
    · have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
      rw [← Real.rpow_natCast, ← Real.rpow_add hw']
      norm_num
  · simp [quadTest, radialTest, indicator_of_notMem h]

theorem eLpNorm_quadTest {α p : ℝ} (hα : α ≠ 0) (hp : 0 < p) (hαp : -2 < α * p) :
    eLpNorm (quadTest α) (ENNReal.ofReal p) volume =
      ENNReal.ofReal (2 * π / (α * p + 2)) ^ (1 / p) := by
  rw [← eLpNorm_radialTest hp hαp]
  exact eLpNorm_congr_norm_ae (measurable_quadTest α).aestronglyMeasurable
    (measurable_radialTest α).aestronglyMeasurable
    (Eventually.of_forall fun w => norm_quadTest α hα w)

/-- Almost every `z ∈ ℂ` is neither `0` nor on the unit circle. -/
theorem ae_ne_zero_norm_ne_one : ∀ᵐ z : ℂ, z ≠ 0 ∧ ‖z‖ ≠ 1 := by
  have h : volume ({(0 : ℂ)} ∪ Metric.sphere (0 : ℂ) 1) = 0 :=
    measure_union_null (measure_singleton _) (Measure.addHaar_sphere _ _ _)
  refine measure_mono_null (fun z hz => ?_) h
  have hz' : ¬ (z ≠ 0 ∧ ‖z‖ ≠ 1) := hz
  by_cases h0 : z = 0
  · exact Or.inl h0
  · right
    simp only [Metric.mem_sphere, dist_zero_right]
    by_contra h1
    exact hz' ⟨h0, h1⟩

/-- Positivity and finiteness of the common test-function norm. -/
theorem testNorm_pos_ne_top {α p : ℝ} (hp : 0 < p) (hαp : -2 < α * p) :
    ENNReal.ofReal (2 * π / (α * p + 2)) ^ (1 / p) ≠ 0 ∧
      ENNReal.ofReal (2 * π / (α * p + 2)) ^ (1 / p) ≠ ⊤ := by
  have hA : 0 < 2 * π / (α * p + 2) := div_pos (by positivity) (by linarith)
  refine ⟨?_, ?_⟩
  · exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hA) ENNReal.ofReal_ne_top).ne'
  · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

/-! ### The comparison for a fixed exponent -/

theorem two_add_pos_of {α p : ℝ} (hp : 1 < p) (hαp : -2 < α * p) (hα0 : α < 0) :
    0 < 2 + α := by
  nlinarith

/-- **Radial family, fixed `α`.** If `C` is an admissible `L^p` bound and the radial closed
form holds at `α ∈ (-2/p, 0)`, then `-α/(2+α) ≤ C`. -/
theorem radial_le_of_isBound {p α C : ℝ} (hp : 1 < p) (hαp : -2 < α * p) (hα0 : α < 0)
    (hF : RadialTestFormula α) (hB : IsBound p C) : -α / (2 + α) ≤ C := by
  have hp0 : 0 < p := by linarith
  have h2α := two_add_pos_of hp hαp hα0
  have hc : 0 < -α / (2 + α) := div_pos (by linarith) h2α
  set main : ℂ → ℂ := (Metric.ball (0 : ℂ) 1).indicator
    fun z => ((α / (2 + α) * ‖z‖ ^ (α - 2) : ℝ) : ℂ) * (starRingEnd ℂ z) ^ 2 with hmain_def
  have hmain_meas : Measurable main :=
    (by fun_prop : Measurable fun z : ℂ =>
      ((α / (2 + α) * ‖z‖ ^ (α - 2) : ℝ) : ℂ) * (starRingEnd ℂ z) ^ 2).indicator
      Metric.isOpen_ball.measurableSet
  have hnorm : eLpNorm main (ENNReal.ofReal p) volume =
      ENNReal.ofReal (-α / (2 + α)) * ENNReal.ofReal (2 * π / (α * p + 2)) ^ (1 / p) := by
    have hpt : ∀ z, ‖main z‖ = ‖((((-α / (2 + α)) : ℝ) : ℂ) • radialTest α) z‖ := by
      intro z
      rw [Pi.smul_apply]
      by_cases h : z ∈ Metric.ball (0 : ℂ) 1
      · simp only [hmain_def, radialTest, indicator_of_mem h, smul_eq_mul, norm_mul,
          norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
        rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), abs_of_pos hc,
          abs_div, abs_of_neg hα0, abs_of_pos h2α]
        by_cases hz : z = 0
        · subst hz
          simp [Real.zero_rpow hα0.ne, Real.zero_rpow (by linarith : α - 2 ≠ 0)]
        · have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
          rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hz']
          norm_num
      · simp [hmain_def, radialTest, indicator_of_notMem h]
    rw [eLpNorm_congr_norm_ae hmain_meas.aestronglyMeasurable
      ((measurable_radialTest α).const_smul _).aestronglyMeasurable
      (Eventually.of_forall hpt), eLpNorm_const_smul, eLpNorm_radialTest hp0 hαp,
      ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  have hle : eLpNorm main (ENNReal.ofReal p) volume ≤
      eLpNorm (beurlingTransform (radialTest α)) (ENNReal.ofReal p) volume := by
    refine eLpNorm_mono_ae hmain_meas.aestronglyMeasurable
      (ae_ne_zero_norm_ne_one.mono fun z hz => ?_)
    by_cases h : ‖z‖ < 1
    · have hm : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr h
      rw [hF z hz.1 hz.2, hmain_def, indicator_of_mem hm]
      simp only [h, ↓reduceIte, le_refl]
    · have hm : z ∉ Metric.ball (0 : ℂ) 1 := fun hm => h (mem_ball_zero_iff.mp hm)
      rw [hmain_def, indicator_of_notMem hm, norm_zero]
      exact norm_nonneg _
  have key := hle.trans (hB _ (measurable_radialTest α).aestronglyMeasurable)
  rw [hnorm, eLpNorm_radialTest hp0 hαp] at key
  obtain ⟨hN0, hNt⟩ := testNorm_pos_ne_top hp0 hαp
  rcases (ENNReal.ofReal_le_ofReal_iff').mp ((ENNReal.mul_le_mul_iff_left hN0 hNt).mp key)
    with h | h
  · exact h
  · linarith

/-- **Quadratic family, fixed `α`.** If `C` is an admissible `L^p` bound and the quadratic
closed form holds at `α ∈ (-2/p, 0)`, then, with `n = (2π/(αp+2))^(1/p)` the test-function
norm and `k = |𝔻|^(1/p)`, `((2+α)/(-α)) n ≤ max C 0 · n + (2/(-α)) k`. -/
theorem quad_le_of_isBound {p α C : ℝ} (hp : 1 < p) (hαp : -2 < α * p) (hα0 : α < 0)
    (hF : QuadTestFormula α) (hB : IsBound p C) :
    (2 + α) / (-α) * (2 * π / (α * p + 2)) ^ (1 / p) ≤
      max C 0 * (2 * π / (α * p + 2)) ^ (1 / p) +
        2 / (-α) * (volume (Metric.ball (0 : ℂ) 1) ^ (1 / p)).toReal := by
  have hp0 : 0 < p := by linarith
  have h2α := two_add_pos_of hp hαp hα0
  have hc : 0 < (2 + α) / (-α) := div_pos h2α (by linarith)
  have hd : 0 < 2 / (-α) := div_pos two_pos (by linarith)
  have hq1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp.le
  have hq0 : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  set q := ENNReal.ofReal p
  set main : ℂ → ℂ := (Metric.ball (0 : ℂ) 1).indicator
    fun z => (((2 + α) / α * ‖z‖ ^ α : ℝ) : ℂ) with hmain_def
  set e : ℂ → ℂ := (Metric.ball (0 : ℂ) 1).indicator fun _ => ((-(2 / α) : ℝ) : ℂ) with he_def
  have hmain_meas : Measurable main :=
    (by fun_prop : Measurable fun z : ℂ => (((2 + α) / α * ‖z‖ ^ α : ℝ) : ℂ)).indicator
      Metric.isOpen_ball.measurableSet
  have hae : beurlingTransform (quadTest α) =ᵐ[volume] main + e := by
    filter_upwards [ae_ne_zero_norm_ne_one] with z hz
    rw [hF z hz.1 hz.2, Pi.add_apply]
    by_cases h : ‖z‖ < 1
    · have hm : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr h
      simp only [h, ↓reduceIte, hmain_def, he_def, indicator_of_mem hm]
      push_cast
      ring
    · have hm : z ∉ Metric.ball (0 : ℂ) 1 := fun hm => h (mem_ball_zero_iff.mp hm)
      simp only [h, ↓reduceIte, hmain_def, he_def, indicator_of_notMem hm, add_zero]
  have hnorm : eLpNorm main q volume =
      ENNReal.ofReal ((2 + α) / (-α)) * ENNReal.ofReal (2 * π / (α * p + 2)) ^ (1 / p) := by
    have hpt : ∀ z, ‖main z‖ = ‖(((((2 + α) / (-α)) : ℝ) : ℂ) • radialTest α) z‖ := by
      intro z
      rw [Pi.smul_apply]
      by_cases h : z ∈ Metric.ball (0 : ℂ) 1
      · simp only [hmain_def, radialTest, indicator_of_mem h, smul_eq_mul, norm_mul,
          Complex.norm_real, Real.norm_eq_abs]
        rw [div_neg, abs_neg]
      · simp [hmain_def, radialTest, indicator_of_notMem h]
    rw [eLpNorm_congr_norm_ae hmain_meas.aestronglyMeasurable
      ((measurable_radialTest α).const_smul _).aestronglyMeasurable
      (Eventually.of_forall hpt), eLpNorm_const_smul, eLpNorm_radialTest hp0 hαp,
      ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  have hV : volume (Metric.ball (0 : ℂ) 1) ^ (1 / p) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_ball_lt_top.ne
  have he : eLpNorm e q volume =
      ENNReal.ofReal (2 / (-α)) * volume (Metric.ball (0 : ℂ) 1) ^ (1 / p) := by
    rw [he_def, eLpNorm_indicator_const Metric.isOpen_ball.measurableSet.nullMeasurableSet
      hq0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le, ← ofReal_norm,
      Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_div, abs_of_neg hα0,
      abs_of_pos two_pos]
  have hsplit : main = (main + e) - e := by
    funext z
    simp
  have key : ENNReal.ofReal ((2 + α) / (-α)) * ENNReal.ofReal (2 * π / (α * p + 2)) ^ (1 / p) ≤
      ENNReal.ofReal C * ENNReal.ofReal (2 * π / (α * p + 2)) ^ (1 / p) +
        ENNReal.ofReal (2 / (-α)) * volume (Metric.ball (0 : ℂ) 1) ^ (1 / p) := by
    rw [← hnorm, ← he, ← eLpNorm_quadTest hα0.ne hp0 hαp]
    calc eLpNorm main q volume = eLpNorm ((main + e) - e) q volume := by rw [← hsplit]
      _ ≤ eLpNorm (main + e) q volume + eLpNorm e q volume := eLpNorm_sub_le hq1
      _ = eLpNorm (beurlingTransform (quadTest α)) q volume + eLpNorm e q volume := by
          rw [eLpNorm_congr_ae hae]
      _ ≤ ENNReal.ofReal C * eLpNorm (quadTest α) q volume + eLpNorm e q volume := by
          gcongr
          exact hB _ (measurable_quadTest α).aestronglyMeasurable
  obtain ⟨_, hNt⟩ := testNorm_pos_ne_top hp0 hαp
  have hR : ENNReal.ofReal C * ENNReal.ofReal (2 * π / (α * p + 2)) ^ (1 / p) +
      ENNReal.ofReal (2 / (-α)) * volume (Metric.ball (0 : ℂ) 1) ^ (1 / p) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hNt,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV⟩
  have := ENNReal.toReal_mono hR key
  rwa [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hNt)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, ENNReal.toReal_ofReal hd.le,
    ENNReal.toReal_ofReal', ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (div_pos (by positivity) (by linarith)).le] at this

/-! ### The limit `α ↓ -2/p` -/

theorem pstar_of_two_le {p : ℝ} (hp : 2 ≤ p) : pstar p = p := by
  rw [pstar, max_eq_left]
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem pstar_of_le_two {p : ℝ} (hp1 : 1 < p) (hp : p ≤ 2) : pstar p = p / (p - 1) := by
  rw [pstar, max_eq_right]
  rw [le_div_iff₀ (by linarith)]
  nlinarith

theorem mem_window {p α : ℝ} (hp : 1 < p) (hα : α ∈ Ioo (-2 / p) 0) : -2 < α * p :=
  (div_lt_iff₀ (by linarith)).mp hα.1

/-- **Lehto's lower bound, for `1 < p ≤ 2`, from the radial closed forms.** -/
theorem lehto_le_two {p C : ℝ} (hp : 1 < p) (hp2 : p ≤ 2)
    (hF : ∀ α ∈ Ioo (-2 / p) 0, RadialTestFormula α) (hB : IsBound p C) :
    pstar p - 1 ≤ C := by
  have hp0 : 0 < p := by linarith
  set α₀ := -2 / p
  have h2 : 2 + α₀ ≠ 0 := by
    have : α₀ * p = -2 := by simp only [α₀]; field_simp
    nlinarith
  have hcont : ContinuousAt (fun α : ℝ => -α / (2 + α)) α₀ :=
    ContinuousAt.div (by fun_prop) (by fun_prop) h2
  have hval : -α₀ / (2 + α₀) = pstar p - 1 := by
    have h1 : p - 1 ≠ 0 := by linarith
    have e1 : -α₀ / (2 + α₀) = 1 / (p - 1) := by
      rw [div_eq_div_iff h2 h1]
      simp only [α₀]
      field_simp
      ring
    rw [e1, pstar_of_le_two hp hp2, div_sub_one h1]
    congr 1
    ring
  rw [← hval]
  refine le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi α₀))) ?_
  have hneg : α₀ < 0 := div_neg_of_neg_of_pos (by norm_num) hp0
  filter_upwards [Ioo_mem_nhdsGT hneg] with α hα
  exact radial_le_of_isBound hp (mem_window hp hα) hα.2 (hF α hα) hB

/-- **Lehto's lower bound, for `p ≥ 2`, from the quadratic closed forms.** -/
theorem lehto_two_le {p C : ℝ} (hp2 : 2 ≤ p)
    (hF : ∀ α ∈ Ioo (-2 / p) 0, QuadTestFormula α) (hB : IsBound p C) :
    pstar p - 1 ≤ C := by
  have hp : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  set k := (volume (Metric.ball (0 : ℂ) 1) ^ (1 / p)).toReal
  set α₀ := -2 / p
  have hα₀p : α₀ * p = -2 := by simp only [α₀]; field_simp
  have hα₀ : α₀ ≠ 0 := by simp only [α₀]; exact div_ne_zero (by norm_num) hp0.ne'
  set G : ℝ → ℝ := fun α =>
    (2 + α) / (-α) - 2 / (-α) * k * ((α * p + 2) / (2 * π)) ^ (1 / p) with hG
  have hcont : ContinuousAt G α₀ := by
    have hneg : -α₀ ≠ 0 := neg_ne_zero.mpr hα₀
    refine ContinuousAt.sub (ContinuousAt.div (by fun_prop) (by fun_prop) hneg)
      (ContinuousAt.mul (ContinuousAt.mul (ContinuousAt.div (by fun_prop) (by fun_prop) hneg)
        continuousAt_const) (ContinuousAt.rpow_const (by fun_prop) (Or.inr (by positivity))))
  have hval : G α₀ = pstar p - 1 := by
    rw [pstar_of_two_le hp2, hG]
    simp only
    rw [hα₀p, show (-2 : ℝ) + 2 = 0 by norm_num, zero_div,
      Real.zero_rpow (one_div_ne_zero hp0.ne')]
    simp only [α₀]
    field_simp
    ring
  have hmax : pstar p - 1 ≤ max C 0 := by
    rw [← hval]
    refine le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi α₀))) ?_
    have hneg : α₀ < 0 := div_neg_of_neg_of_pos (by norm_num) hp0
    filter_upwards [Ioo_mem_nhdsGT hneg] with α hα
    have hαp := mem_window hp hα
    have h := quad_le_of_isBound hp hαp hα.2 (hF α hα) hB
    have hA : 0 < 2 * π / (α * p + 2) := div_pos (by positivity) (by linarith)
    have hn : 0 < (2 * π / (α * p + 2)) ^ (1 / p) := Real.rpow_pos_of_pos hA _
    have hinv : ((α * p + 2) / (2 * π)) ^ (1 / p) = ((2 * π / (α * p + 2)) ^ (1 / p))⁻¹ := by
      rw [← Real.inv_rpow hA.le, inv_div]
    simp only [hG, hinv]
    rw [sub_le_iff_le_add, mul_assoc, ← div_eq_mul_inv, ← sub_le_iff_le_add', mul_div_assoc',
      le_div_iff₀ hn]
    linarith
  rcases le_max_iff.mp hmax with h | h
  · exact h
  · linarith [one_le_pstar_sub_one hp]

/-! ### Main results -/

/-- **Lehto's lower bound for admissible constants.** Assume the closed forms
`BeurlingTestFormulas`. Then for every real $p > 1$, every admissible $L^p$ bound constant $C$
for the Beurling–Ahlfors transform satisfies $p^* - 1 \le C$. -/
theorem lehto_lower_bound_of_isBound (hF : BeurlingTestFormulas) {p C : ℝ} (hp : 1 < p)
    (hB : IsBound p C) : pstar p - 1 ≤ C := by
  have hwin : ∀ α ∈ Ioo (-2 / p) 0, -2 < α ∧ α < 0 := fun α hα => by
    have := mem_window hp hα
    exact ⟨by nlinarith [hα.2], hα.2⟩
  rcases le_total p 2 with h | h
  · exact lehto_le_two hp h (fun α hα => (hF α (hwin α hα).1 (hwin α hα).2).1) hB
  · exact lehto_two_le h (fun α hα => (hF α (hwin α hα).1 (hwin α hα).2).2) hB

/-- **Lehto's lower bound for the norm, given boundedness at `p`.** Assume the closed forms
`BeurlingTestFormulas`. If the Beurling–Ahlfors transform has some admissible $L^p$ bound for a
real $p > 1$, then $p^* - 1 \le \|B\|_p$. -/
theorem lehto_lower_bound_of_bounded (hF : BeurlingTestFormulas) {p : ℝ} (hp : 1 < p)
    (hex : ∃ C, IsBound p C) : pstar p - 1 ≤ beurlingNorm p := by
  obtain ⟨C, hC⟩ := hex
  exact le_csInf ⟨max C 0, le_max_right _ _, hC.mono (le_max_left _ _)⟩
    fun D hD => lehto_lower_bound_of_isBound hF hp hD.2

/-- **Lehto's lower bound, catalogue form.** From the named closed forms
`BeurlingTestFormulas` and the named boundedness `BeurlingLpBounded`: for every real $p > 1$,
$p^* - 1 \le \|B\|_p$. This is the statement of
`MathlibExt.Analysis.BeurlingAhlforsWanted.lehtoLowerBound_wanted`. -/
theorem lehtoLowerBound_of_props (hF : BeurlingTestFormulas) (hL : BeurlingLpBounded) :
    ∀ p : ℝ, 1 < p → pstar p - 1 ≤ beurlingNorm p :=
  fun p hp => lehto_lower_bound_of_bounded hF hp (hL p hp)

end MathlibExt.Analysis.BeurlingAhlforsLehto
