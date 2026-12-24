/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D

/-!
# Sup-Norm Bukhgeim Decay (bounded-contrast remainder series, rung R3a)

Rung R2 (`BukhgeimSobolevDecay2D`) bounds `∂̄⁻¹(e^{2iσψ} f)` in `L²(D_ρ)` by `|σ|^{-6/11}` for
bounded `f` with weak `∂̄ f ∈ L²`. The Neumann operator of the bounded-contrast CGO series,
`S^q f = ∂ψ⁻¹ χ ∂̄ψ⁻¹(q f)`, must contract on `L^∞`, so it needs the same oscillatory decay in the
**sup norm** (Cârstea–Wang, Lemma 3.1, there with a `log τ` loss). This file proves it, log-free,
for bounded `f` whose weak derivative lies in `L^b` for some `b > 2`:

* `lintegral_inv_dist_mul_bracket_le`: `∫ |z - ζ|⁻¹ (|ζ - z₀|² + δ²)⁻¹ dζ ≤ 2π²/δ` for every
  `z, z₀` (split by which of `z`, `z₀` is closer to `ζ`; the radial integral is `π²/δ`).
* `lintegral_kernel_mul_le` (**Hölder step**): for `z ∈ D_ρ`, a Cauchy-type kernel against
  `g ∈ L^b`: `∫_{D_ρ} |k(z, ζ)| |g(ζ)| dζ ≤ holdConst ρ b · ‖g‖_{L^b}`
  (`lintegral_ball_rpow_neg`: `∫_{B(z,R)} |ζ - z|^{-s} = 2πR^{2-s}/(2-s)`, `s < 2`).
* `ae_norm_cauchyT_phase_le_explicit`: rung 3a's weak integration by parts
  (`phase_mul_eq_weak`), every term bounded pointwise:
  `|∂̄⁻¹(e^{2iσψ} f)(z)| ≤ (2|σ|)⁻¹M(2δ)⁻¹ + 2πMδ + (2|σ|)⁻¹((2δ)⁻¹ H_b N + 2πM/δ)` a.e. on `D_ρ`.
* `ae_norm_cauchyT_phase_le`: with `δ = |σ|^{-1/2}`,
  `|∂̄⁻¹(e^{2iσψ} f)(z)| ≤ supConst ρ b M N · |σ|^{-1/2}` for a.e. `z ∈ D_ρ`, every `σ ≠ 0`, every
  centre `z₀`; the constant sees `f` only through `(ρ, b, M, N)` (`M ≥ sup|f|`,
  `N ≥ ‖∂̄f‖_{L^b}`), so it is uniform over families of `f` depending on `z₀`.
* `ae_norm_conjCauchyT_phase_le`: the same for `∂⁻¹` on weak `∂`-Sobolev data (`IsDzSob`), the
  form the Neumann operator uses.

On the rate: `|σ|^{-1/2}` in `L^∞` (here) and `|σ|^{-6/11}` in `L²` (R2) add to more than `1`,
which is what the one-sided Born terms of the averaged Alessandrini identity need.

## References

* A. L. Bukhgeim, *Recovering a potential from Cauchy data in the two-dimensional case*,
  J. Inverse Ill-Posed Probl. 16 (2008), 19-33.
* C. I. Cârstea, J.-N. Wang, arXiv:2609.28046 (unreviewed), Lemma 3.1 (the `W^{1,b} → L^∞`
  estimate, `τ^{-1/2} log τ`) and Lemma 4.1 (the Neumann operator).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Real Complex
open scoped ComplexConjugate ENNReal NNReal
open MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D
open MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D
open MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D
open MathlibExt.Analysis.Scattering.BukhgeimSobolevDecay2D

namespace MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D

/-! ### Kernel integrals -/

section Kernel

/-- `∫_0^∞ (r² + δ²)⁻¹ dr = π / (2δ)`. -/
theorem integral_Ioi_inv_sq_add_sq {δ : ℝ} (hδ : 0 < δ) :
    ∫ r in Ioi (0 : ℝ), (r ^ 2 + δ ^ 2)⁻¹ = π / (2 * δ) := by
  have e : (fun r : ℝ => (r ^ 2 + δ ^ 2)⁻¹) = fun r => (δ ^ 2)⁻¹ * (1 + (δ⁻¹ * r) ^ 2)⁻¹ := by
    ext r; field_simp; ring
  rw [e, integral_const_mul, integral_comp_mul_left_Ioi (fun x => (1 + x ^ 2)⁻¹) 0
    (inv_pos.2 hδ), mul_zero, integral_Ioi_inv_one_add_sq, arctan_zero, sub_zero,
    smul_eq_mul, inv_inv]
  field_simp

theorem integrableOn_Ioi_inv_sq_add_sq {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun r : ℝ => (r ^ 2 + δ ^ 2)⁻¹) (Ioi 0) := by
  have e : (fun r : ℝ => (r ^ 2 + δ ^ 2)⁻¹) = fun r => (δ ^ 2)⁻¹ * (1 + (δ⁻¹ * r) ^ 2)⁻¹ := by
    ext r; field_simp; ring
  rw [e]
  exact ((integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hδ.ne')).const_mul _).integrableOn

/-- `∫_ℂ (|w|² + δ²)⁻¹ |w|⁻¹ dw = π² / δ`. -/
theorem lintegral_bracket_inv_dist (z₀ : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ ζ, ENNReal.ofReal ((‖ζ - z₀‖ ^ 2 + δ ^ 2)⁻¹ * (dist ζ z₀)⁻¹) =
      ENNReal.ofReal (π ^ 2 / δ) := by
  simp_rw [dist_eq_norm]
  rw [lintegral_sub_right_eq_self (fun w : ℂ =>
    ENNReal.ofReal ((‖w‖ ^ 2 + δ ^ 2)⁻¹ * ‖w‖⁻¹)) z₀]
  rw [MathlibExt.Analysis.BeurlingAhlforsLehto.lintegral_comp_norm
    (fun r : ℝ => ENNReal.ofReal ((r ^ 2 + δ ^ 2)⁻¹ * r⁻¹)) (by fun_prop)]
  have h2 : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * ENNReal.ofReal ((r ^ 2 + δ ^ 2)⁻¹ * r⁻¹) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal ((r ^ 2 + δ ^ 2)⁻¹) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : 0 < r := hr
    rw [← ENNReal.ofReal_mul hr0.le]
    congr 1; field_simp
  rw [h2, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_inv_sq_add_sq hδ)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ => by positivity),
    integral_Ioi_inv_sq_add_sq hδ, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp

/-- **Pointwise kernel bound**: `∫ |z - ζ|⁻¹ (|ζ - z₀|² + δ²)⁻¹ dζ ≤ 2π²/δ` for every `z`, `z₀`.
Split according to which of `z`, `z₀` is closer to `ζ`. -/
theorem lintegral_inv_dist_mul_bracket_le (z z₀ : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ ζ, ENNReal.ofReal ((dist z ζ)⁻¹ * (‖ζ - z₀‖ ^ 2 + δ ^ 2)⁻¹) ≤
      ENNReal.ofReal (2 * π ^ 2 / δ) := by
  calc ∫⁻ ζ, ENNReal.ofReal ((dist z ζ)⁻¹ * (‖ζ - z₀‖ ^ 2 + δ ^ 2)⁻¹)
      ≤ ∫⁻ ζ, (ENNReal.ofReal ((‖ζ - z₀‖ ^ 2 + δ ^ 2)⁻¹ * (dist ζ z₀)⁻¹) +
          ENNReal.ofReal ((‖ζ - z‖ ^ 2 + δ ^ 2)⁻¹ * (dist ζ z)⁻¹)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [Measure.ae_ne volume z₀] with ζ hζ
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h0 : 0 < dist ζ z₀ := dist_pos.2 hζ
        rw [dist_comm z ζ, ← dist_eq_norm, ← dist_eq_norm]
        rcases le_total (dist ζ z) (dist ζ z₀) with h | h
        · have : (dist ζ z₀ ^ 2 + δ ^ 2)⁻¹ ≤ (dist ζ z ^ 2 + δ ^ 2)⁻¹ := by
            gcongr
          nlinarith [inv_nonneg.2 (dist_nonneg (x := ζ) (y := z)),
            inv_nonneg.2 (by positivity : (0 : ℝ) ≤ dist ζ z₀ ^ 2 + δ ^ 2),
            mul_nonneg (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ dist ζ z₀ ^ 2 + δ ^ 2))
              (inv_nonneg.2 h0.le)]
        · have : (dist ζ z)⁻¹ ≤ (dist ζ z₀)⁻¹ := inv_anti₀ h0 h
          nlinarith [inv_nonneg.2 (dist_nonneg (x := ζ) (y := z)),
            inv_nonneg.2 (by positivity : (0 : ℝ) ≤ dist ζ z₀ ^ 2 + δ ^ 2),
            mul_nonneg (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ dist ζ z ^ 2 + δ ^ 2))
              (inv_nonneg.2 (dist_nonneg (x := ζ) (y := z)))]
    _ = ENNReal.ofReal (π ^ 2 / δ) + ENNReal.ofReal (π ^ 2 / δ) := by
        rw [lintegral_add_left (by fun_prop), lintegral_bracket_inv_dist z₀ hδ,
          lintegral_bracket_inv_dist z hδ]
    _ = ENNReal.ofReal (2 * π ^ 2 / δ) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring


/-- `∫_{B(z,R)} |ζ - z|^{-s} dζ = 2π R^{2-s}/(2-s)` for `s < 2`. -/
theorem lintegral_ball_rpow_neg (z : ℂ) {R s : ℝ} (hR : 0 ≤ R) (hs : s < 2) :
    ∫⁻ ζ, (Metric.ball z R).indicator (fun ζ => ENNReal.ofReal (dist ζ z ^ (-s))) ζ =
      ENNReal.ofReal (2 * π * (R ^ (2 - s) / (2 - s))) := by
  have e : (fun ζ : ℂ => (Metric.ball z R).indicator
      (fun ζ => ENNReal.ofReal (dist ζ z ^ (-s))) ζ) =
      fun ζ => (fun w : ℂ => (Iio R).indicator
        (fun r : ℝ => ENNReal.ofReal (r ^ (-s))) ‖w‖) (ζ - z) := by
    ext ζ
    by_cases h : dist ζ z < R <;>
      simp [Set.indicator, Metric.mem_ball, dist_eq_norm]
  rw [e, lintegral_sub_right_eq_self (fun w : ℂ =>
    (Iio R).indicator (fun r : ℝ => ENNReal.ofReal (r ^ (-s))) ‖w‖) z]
  rw [MathlibExt.Analysis.BeurlingAhlforsLehto.lintegral_comp_norm _
    ((by fun_prop : Measurable fun r : ℝ => ENNReal.ofReal (r ^ (-s))).indicator
      measurableSet_Iio)]
  have h2 : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
      (Iio R).indicator (fun r : ℝ => ENNReal.ofReal (r ^ (-s))) r =
        ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (1 - s)) := by
    rw [← Ioi_inter_Iio, inter_comm, ← Measure.restrict_restrict measurableSet_Iio,
      ← lintegral_indicator measurableSet_Iio]
    refine setLIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) fun x hx => ?_
    have hx0 : 0 < x := hx
    by_cases h : x < R
    · simp only [Set.indicator, mem_Iio, h, ite_true]
      rw [← ENNReal.ofReal_mul hx0.le, sub_eq_add_neg, Real.rpow_add hx0, Real.rpow_one]
    · simp [Set.indicator, h]
  have hint : IntegrableOn (fun r : ℝ => r ^ (1 - s)) (Ioo 0 R) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).mono_set Ioo_subset_Ioc_self
  rw [h2, ← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => Real.rpow_nonneg hr.1.le _),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR,
    integral_rpow (Or.inl (by linarith)), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show 1 - s + 1 = 2 - s by ring, Real.zero_rpow (by linarith), sub_zero]

/-- The Hölder exponent conjugate to `b`. -/
def holdExp (b : ℝ) : ℝ := b / (b - 1)

theorem one_lt_holdExp {b : ℝ} (hb : 2 < b) : 1 < holdExp b := by
  unfold holdExp; rw [lt_div_iff₀ (by linarith)]; linarith

theorem holdExp_lt_two {b : ℝ} (hb : 2 < b) : holdExp b < 2 := by
  unfold holdExp; rw [div_lt_iff₀ (by linarith)]; linarith

theorem holderConjugate_holdExp {b : ℝ} (hb : 2 < b) : (holdExp b).HolderConjugate b := by
  rw [Real.holderConjugate_iff]
  refine ⟨one_lt_holdExp hb, ?_⟩
  unfold holdExp
  have : b - 1 ≠ 0 := by linarith
  have : b ≠ 0 := by linarith
  field_simp; ring

/-- The constant of the Hölder step: `‖|z - ·|⁻¹/π‖_{L^{b'}(B(z, 2ρ))}`, `b' = b/(b-1)`. -/
def holdConst (ρ b : ℝ) : ℝ :=
  (π ^ (-holdExp b) * (2 * π * ((2 * ρ) ^ (2 - holdExp b) / (2 - holdExp b)))) ^
    (1 / holdExp b)

theorem holdConst_nonneg {ρ b : ℝ} (hρ : 0 ≤ ρ) (hb : 2 < b) : 0 ≤ holdConst ρ b := by
  have : 0 < 2 - holdExp b := by linarith [holdExp_lt_two hb]
  unfold holdConst
  exact Real.rpow_nonneg (by positivity) _

/-- **Hölder step**: for `z ∈ D_ρ`, a Cauchy-type kernel tested against `g ∈ L^b` (`b > 2`):
`∫_{D_ρ} |k(z, ζ)| |g(ζ)| dζ ≤ holdConst ρ b · ‖g‖_{L^b}`. -/
theorem lintegral_kernel_mul_le {k : ℂ × ℂ → ℂ} (hk : IsCauchyType k) {ρ : ℝ} (hρ : 0 < ρ)
    {b : ℝ} (hb : 2 < b) {z : ℂ} (hz : z ∈ disc ρ) {g : ℂ → ℂ} (hg : AEStronglyMeasurable g) :
    ∫⁻ ζ, ‖k (z, ζ)‖ₑ * ‖g ζ‖ₑ ∂μD ρ ≤
      ENNReal.ofReal (holdConst ρ b) * eLpNorm g (ENNReal.ofReal b) volume := by
  set p := holdExp b
  have hp1 := one_lt_holdExp hb
  have hp2 := holdExp_lt_two hb
  have hpq := holderConjugate_holdExp hb
  have hkm : AEMeasurable (fun ζ => ‖k (z, ζ)‖ₑ) (μD ρ) :=
    (hk.meas.comp (by fun_prop : Measurable fun ζ : ℂ => (z, ζ))).eNorm.aemeasurable
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq (μD ρ) hpq hkm hg.restrict.eNorm
  simp only [Pi.mul_apply] at H
  refine H.trans (mul_le_mul' ?_ ?_)
  · -- the kernel factor
    have hball : ∫⁻ ζ, ‖k (z, ζ)‖ₑ ^ p ∂μD ρ ≤ ENNReal.ofReal (π ^ (-p)) *
        ENNReal.ofReal (2 * π * ((2 * ρ) ^ (2 - p) / (2 - p))) := by
      rw [← lintegral_ball_rpow_neg z (by linarith : (0 : ℝ) ≤ 2 * ρ) hp2,
        ← lintegral_const_mul _ ((by fun_prop : Measurable fun ζ : ℂ =>
          ENNReal.ofReal (dist ζ z ^ (-p))).indicator measurableSet_ball),
        ← lintegral_indicator measurableSet_ball]
      refine lintegral_mono fun ζ => ?_
      by_cases hζ : ζ ∈ disc ρ
      · have hζ' : ζ ∈ Metric.ball z (2 * ρ) := by
          rw [Metric.mem_ball]; exact (dist_lt_of_mem_disc hζ hz)
        rw [indicator_of_mem hζ, indicator_of_mem hζ']
        calc ‖k (z, ζ)‖ₑ ^ p ≤ ENNReal.ofReal (π⁻¹ * (dist z ζ)⁻¹) ^ p := by
              gcongr
              rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hk.le _)
          _ = ENNReal.ofReal (π ^ (-p)) * ENNReal.ofReal (dist ζ z ^ (-p)) := by
              rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith),
                ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by positivity)
                  (by positivity), Real.inv_rpow pi_pos.le, Real.inv_rpow dist_nonneg,
                Real.rpow_neg pi_pos.le, Real.rpow_neg dist_nonneg, dist_comm]
      · rw [indicator_of_notMem hζ]; exact bot_le
    calc (∫⁻ ζ, ‖k (z, ζ)‖ₑ ^ p ∂μD ρ) ^ (1 / p)
        ≤ (ENNReal.ofReal (π ^ (-p)) *
            ENNReal.ofReal (2 * π * ((2 * ρ) ^ (2 - p) / (2 - p)))) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hball (by positivity)
      _ = ENNReal.ofReal (holdConst ρ b) := by
          rw [← ENNReal.ofReal_mul (by positivity), holdConst,
            ENNReal.ofReal_rpow_of_nonneg (by
              have : 0 < 2 - p := by linarith
              positivity) (by positivity)]
  · -- the `L^b` factor
    have hb0 : (ENNReal.ofReal b) ≠ 0 := by simp; linarith
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hb0 ENNReal.ofReal_ne_top hg,
      ENNReal.toReal_ofReal (by linarith)]
    exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by positivity)

end Kernel

/-! ### The sup-norm decay -/

section Decay
variable {ρ : ℝ} {f g : ℂ → ℂ} {z₀ : ℂ} {σ δ : ℝ}

theorem norm_le_of_enorm_le {x : ℂ} {C : ℝ} (hC : 0 ≤ C) (h : ‖x‖ₑ ≤ ENNReal.ofReal C) :
    ‖x‖ ≤ C := by
  rw [← ofReal_norm] at h
  exact (ENNReal.ofReal_le_ofReal_iff hC).1 h

/-- The kernel row bound against a concentrated majorant:
`∫_{D_ρ} |k(z, ζ)| · K (|ζ - z₀|² + δ²)⁻¹ dζ ≤ 2πK/δ` for every `z`. -/
theorem lintegral_kernel_mul_bracket_le {k : ℂ × ℂ → ℂ} (hk : IsCauchyType k) (ρ : ℝ) (z : ℂ)
    (hδ : 0 < δ) {u : ℂ → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hu : ∀ ζ, ‖u ζ‖ ≤ K * (‖ζ - z₀‖ ^ 2 + δ ^ 2)⁻¹) :
    ∫⁻ ζ, ‖k (z, ζ)‖ₑ * ‖u ζ‖ₑ ∂μD ρ ≤ ENNReal.ofReal (2 * π * K / δ) := by
  calc ∫⁻ ζ, ‖k (z, ζ)‖ₑ * ‖u ζ‖ₑ ∂μD ρ ≤ ∫⁻ ζ, ‖k (z, ζ)‖ₑ * ‖u ζ‖ₑ :=
        setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ ζ, ENNReal.ofReal (π⁻¹ * K) *
          ENNReal.ofReal ((dist z ζ)⁻¹ * (‖ζ - z₀‖ ^ 2 + δ ^ 2)⁻¹) := by
        refine lintegral_mono fun ζ => ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_mul (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ‖k (z, ζ)‖ * ‖u ζ‖ ≤ (π⁻¹ * (dist z ζ)⁻¹) * (K * (‖ζ - z₀‖ ^ 2 + δ ^ 2)⁻¹) :=
              mul_le_mul (hk.le _) (hu ζ) (norm_nonneg _) (by positivity)
          _ = _ := by ring
    _ = ENNReal.ofReal (π⁻¹ * K) *
          ∫⁻ ζ, ENNReal.ofReal ((dist z ζ)⁻¹ * (‖ζ - z₀‖ ^ 2 + δ ^ 2)⁻¹) :=
        lintegral_const_mul _ (by fun_prop)
    _ ≤ ENNReal.ofReal (π⁻¹ * K) * ENNReal.ofReal (2 * π ^ 2 / δ) := by
        gcongr; exact lintegral_inv_dist_mul_bracket_le z z₀ hδ
    _ = ENNReal.ofReal (2 * π * K / δ) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp

/-- **Sup-norm Bukhgeim decay, explicit form.** For weak `∂̄`-Sobolev data with `‖f‖ ≤ M` and
`‖∂̄f‖_{L^b} ≤ N` for some `b > 2`, every `δ > 0` and every centre `z₀`, for a.e. `z ∈ D_ρ`
`|∂̄⁻¹(e^{2iσψ} f)(z)| ≤ (2|σ|)⁻¹ M (2δ)⁻¹ + 2πMδ + (2|σ|)⁻¹((2δ)⁻¹ H_b N + 2πM/δ)`,
with `H_b = holdConst ρ b`. -/
theorem ae_norm_cauchyT_phase_le_explicit (hρ : 0 < ρ) (hσ : σ ≠ 0) (hδ : 0 < δ)
    (hf : IsDbarSob ρ f g) {M : ℝ} (hM : ∀ ζ, ‖f ζ‖ ≤ M) {b : ℝ} (hb : 2 < b) {N : ℝ} (hN0 : 0 ≤ N)
    (hN : eLpNorm g (ENNReal.ofReal b) volume ≤ ENNReal.ofReal N) (z₀ : ℂ) :
    ∀ᵐ z ∂μD ρ, ‖cauchyT ρ (fun ζ => bukhgeimPhase z₀ σ ζ * f ζ) z‖ ≤
      (2 * |σ|)⁻¹ * (M * (2 * δ)⁻¹) + 2 * π * M * δ +
        (2 * |σ|)⁻¹ * ((2 * δ)⁻¹ * (holdConst ρ b * N) + 2 * π * M / δ) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hH0 := holdConst_nonneg hρ.le hb
  set P := ibpP z₀ σ δ
  set G : ℂ → ℂ := fun ζ => P ζ * g ζ + dbar P ζ * f ζ
  set H : ℂ → ℂ := fun ζ => P ζ * f ζ
  have hH : IsDbarSob ρ H G := hf.mul_left (contDiff_ibpP hδ)
  have hTG := hH.cauchyT_ae_eq
  have hEm := measurable_bukhgeimPhase z₀ σ
  have hfD : AEStronglyMeasurable f (μD ρ) := hf.aesm.restrict
  have hgD : MemLp g 2 (μD ρ) := hf.memLp_disc
  have hcmeas : AEStronglyMeasurable (concTerm z₀ σ δ f) (μD ρ) :=
    ((hEm.aestronglyMeasurable.mul hfD).mul
      (continuous_const.mul (continuous_bracketC_inv z₀ hδ)).aestronglyMeasurable)
  have hcm : MemLp (concTerm z₀ σ δ f) 2 (μD ρ) :=
    MemLp.of_bound hcmeas M (Eventually.of_forall (norm_concTerm_le_const hM hδ))
  have hGm : MemLp G 2 (μD ρ) := hH.memLp_disc
  have hr1 : ContDiff ℝ 1 (regInv z₀ δ) := (contDiff_regInv z₀ hδ).of_le le_top
  set D1 : ℂ → ℂ := fun ζ => bukhgeimPhase z₀ σ ζ * (regInv z₀ δ ζ * g ζ)
  set D2 : ℂ → ℂ := fun ζ => bukhgeimPhase z₀ σ ζ * (f ζ * dbar (regInv z₀ δ) ζ)
  have hD1m : AEStronglyMeasurable D1 (μD ρ) :=
    hEm.aestronglyMeasurable.mul (hr1.continuous.aestronglyMeasurable.mul hgD.aestronglyMeasurable)
  have hD2m : AEStronglyMeasurable D2 (μD ρ) :=
    hEm.aestronglyMeasurable.mul (hfD.mul (continuous_dbar hr1).aestronglyMeasurable)
  have hD1le : ∀ ζ, ‖D1 ζ‖ ≤ (2 * δ)⁻¹ * ‖g ζ‖ := fun ζ => by
    simp only [D1, norm_mul, norm_bukhgeimPhase, one_mul]
    exact mul_le_mul_of_nonneg_right (norm_regInv_le z₀ hδ ζ) (norm_nonneg _)
  have hD2le : ∀ ζ, ‖D2 ζ‖ ≤ M * (‖ζ - z₀‖ ^ 2 + δ ^ 2)⁻¹ := fun ζ => by
    simp only [D2, norm_mul, norm_bukhgeimPhase, one_mul]
    exact mul_le_mul (hM ζ) (norm_dbar_regInv_le z₀ hδ ζ) (norm_nonneg _) hM0
  have hD1L : MemLp D1 2 (μD ρ) :=
    (hgD.const_mul (((2 * δ)⁻¹ : ℝ) : ℂ)).of_le hD1m (Eventually.of_forall fun ζ => by
      refine (hD1le ζ).trans (le_of_eq ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)])
  have hD2L : MemLp D2 2 (μD ρ) :=
    MemLp.of_bound hD2m (M * (δ ^ 2)⁻¹) (Eventually.of_forall fun ζ =>
      (hD2le ζ).trans (by gcongr; nlinarith [sq_nonneg ‖ζ - z₀‖]))
  have hDe : derivTermW z₀ σ δ f g = fun ζ => D1 ζ + D2 ζ := by
    ext ζ; simp only [derivTermW, D1, D2]; ring
  have hDm : MemLp (derivTermW z₀ σ δ f g) 2 (μD ρ) := by rw [hDe]; exact hD1L.add hD2L
  set c : ℂ := (2 * σ : ℂ)⁻¹
  have hsum : (fun ζ => bukhgeimPhase z₀ σ ζ * f ζ) =
      fun ζ => ((-c) * G ζ + concTerm z₀ σ δ f ζ) + c * derivTermW z₀ σ δ f g ζ := by
    ext ζ
    rw [phase_mul_eq_weak (g := g) hσ hδ ζ]
  have m1 : MemLp (fun ζ => (-c) * G ζ) 2 (μD ρ) := hGm.const_mul _
  have m12 : MemLp (fun ζ => (-c) * G ζ + concTerm z₀ σ δ f ζ) 2 (μD ρ) := m1.add hcm
  have m4 : MemLp (fun ζ => c * derivTermW z₀ σ δ f g ζ) 2 (μD ρ) := hDm.const_mul _
  have hae : cauchyT ρ (fun ζ => bukhgeimPhase z₀ σ ζ * f ζ) =ᵐ[μD ρ]
      fun z => -c * H z + cauchyT ρ (concTerm z₀ σ δ f) z +
        c * cauchyT ρ (derivTermW z₀ σ δ f g) z := by
    rw [hsum]
    filter_upwards [cauchyT_add_ae m12 m4, cauchyT_add_ae m1 hcm, hTG] with z h1 h2 h4
    rw [h1, h2, cauchyT_const_mul, cauchyT_const_mul]
    simp only
    rw [h4]
  filter_upwards [hae, ae_restrict_mem (measurableSet_ball : MeasurableSet (disc ρ))]
    with z hz hzD
  rw [hz]
  have hc : ‖c‖ = (2 * |σ|)⁻¹ := norm_cinv σ
  -- the three bounds
  have b1 : ‖-c * H z‖ ≤ (2 * |σ|)⁻¹ * (M * (2 * δ)⁻¹) := by
    rw [norm_mul, norm_neg, hc]
    gcongr
    simp only [H, P, ibpP, norm_mul, norm_bukhgeimPhase, one_mul]
    rw [mul_comm]
    exact mul_le_mul (hM z) (norm_regInv_le z₀ hδ z) (norm_nonneg _) hM0
  have b2 : ‖cauchyT ρ (concTerm z₀ σ δ f) z‖ ≤ 2 * π * M * δ := by
    refine norm_le_of_enorm_le (by positivity) ((enorm_kernelApply_le _ _ z).trans ?_)
    refine (lintegral_kernel_mul_bracket_le isCauchyType_cauchyKernel ρ z hδ
      (K := M * δ ^ 2) (by positivity) (fun ζ => norm_concTerm_le hM hδ ζ)).trans
      (le_of_eq ?_)
    congr 1; field_simp
  have b3 : ‖cauchyT ρ (derivTermW z₀ σ δ f g) z‖ ≤
      (2 * δ)⁻¹ * (holdConst ρ b * N) + 2 * π * M / δ := by
    refine norm_le_of_enorm_le (by positivity) ((enorm_kernelApply_le _ _ z).trans ?_)
    calc ∫⁻ ζ, ‖cauchyKernel (z, ζ)‖ₑ * ‖derivTermW z₀ σ δ f g ζ‖ₑ ∂μD ρ
        ≤ ∫⁻ ζ, (ENNReal.ofReal (2 * δ)⁻¹ * (‖cauchyKernel (z, ζ)‖ₑ * ‖g ζ‖ₑ) +
            ‖cauchyKernel (z, ζ)‖ₑ * ‖D2 ζ‖ₑ) ∂μD ρ := by
          refine lintegral_mono fun ζ => ?_
          rw [hDe]
          calc ‖cauchyKernel (z, ζ)‖ₑ * ‖D1 ζ + D2 ζ‖ₑ
              ≤ ‖cauchyKernel (z, ζ)‖ₑ * (‖D1 ζ‖ₑ + ‖D2 ζ‖ₑ) := by gcongr; exact eNorm_add_le _ _
            _ ≤ ‖cauchyKernel (z, ζ)‖ₑ * (ENNReal.ofReal (2 * δ)⁻¹ * ‖g ζ‖ₑ) +
                ‖cauchyKernel (z, ζ)‖ₑ * ‖D2 ζ‖ₑ := by
                rw [mul_add]
                gcongr
                rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
                exact ENNReal.ofReal_le_ofReal (hD1le ζ)
            _ = _ := by ring
      _ = ENNReal.ofReal (2 * δ)⁻¹ * ∫⁻ ζ, ‖cauchyKernel (z, ζ)‖ₑ * ‖g ζ‖ₑ ∂μD ρ +
            ∫⁻ ζ, ‖cauchyKernel (z, ζ)‖ₑ * ‖D2 ζ‖ₑ ∂μD ρ := by
          have hA : AEMeasurable (fun ζ => ENNReal.ofReal (2 * δ)⁻¹ *
              (‖cauchyKernel (z, ζ)‖ₑ * ‖g ζ‖ₑ)) (μD ρ) :=
            (((isCauchyType_cauchyKernel.meas.comp
              (by fun_prop : Measurable fun ζ : ℂ => (z, ζ))).eNorm.aemeasurable).mul
                hgD.aestronglyMeasurable.eNorm).const_mul _
          rw [lintegral_add_left' hA, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (2 * δ)⁻¹ * (ENNReal.ofReal (holdConst ρ b) * ENNReal.ofReal N) +
            ENNReal.ofReal (2 * π * M / δ) := by
          gcongr
          · exact (lintegral_kernel_mul_le isCauchyType_cauchyKernel hρ hb hzD
              hf.memLp.aestronglyMeasurable).trans (by gcongr)
          · exact lintegral_kernel_mul_bracket_le isCauchyType_cauchyKernel ρ z hδ hM0 hD2le
      _ = ENNReal.ofReal ((2 * δ)⁻¹ * (holdConst ρ b * N) + 2 * π * M / δ) := by
          rw [← ENNReal.ofReal_mul hH0, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
  calc ‖-c * H z + cauchyT ρ (concTerm z₀ σ δ f) z + c * cauchyT ρ (derivTermW z₀ σ δ f g) z‖
      ≤ ‖-c * H z‖ + ‖cauchyT ρ (concTerm z₀ σ δ f) z‖ +
          ‖c * cauchyT ρ (derivTermW z₀ σ δ f g) z‖ := norm_add₃_le
    _ ≤ _ := by
        rw [norm_mul c, hc]
        gcongr

/-- The constant of the sup-norm decay, as a function of `sup |f| ≤ M` and `‖∂̄f‖_{L^b} ≤ N`. -/
def supConst (ρ b M N : ℝ) : ℝ := M / 4 + 3 * π * M + holdConst ρ b * N / 4

theorem supConst_nonneg {ρ b M N : ℝ} (hρ : 0 ≤ ρ) (hb : 2 < b) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    0 ≤ supConst ρ b M N := by
  have := holdConst_nonneg hρ hb
  unfold supConst; positivity

/-- **Sup-norm Bukhgeim decay** (`∂̄` direction). If `∂̄ f = g` weakly (`IsDbarSob`), `‖f‖ ≤ M`
and `‖g‖_{L^b} ≤ N` for some `b > 2`, then for every `σ ≠ 0` and every centre `z₀`,
`|∂̄⁻¹(e^{2iσψ} f)(z)| ≤ supConst ρ b M N · |σ|^{-1/2}` for a.e. `z ∈ D_ρ`. The constant sees `f`
only through `(ρ, b, M, N)`. -/
theorem ae_norm_cauchyT_phase_le (hρ : 0 < ρ) (hf : IsDbarSob ρ f g) {M : ℝ}
    (hM : ∀ ζ, ‖f ζ‖ ≤ M) {b : ℝ} (hb : 2 < b) {N : ℝ} (hN0 : 0 ≤ N)
    (hN : eLpNorm g (ENNReal.ofReal b) volume ≤ ENNReal.ofReal N) (hσ : σ ≠ 0) (z₀ : ℂ) :
    ∀ᵐ z ∂μD ρ, ‖cauchyT ρ (fun ζ => bukhgeimPhase z₀ σ ζ * f ζ) z‖ ≤
      supConst ρ b M N * |σ| ^ (-(1 / 2 : ℝ)) := by
  have hs : 0 < |σ| := abs_pos.2 hσ
  set u : ℝ := |σ| ^ (-(1 / 2 : ℝ)) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hs _
  have hsu : |σ| = (u ^ 2)⁻¹ := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
    rw [Real.rpow_neg_one, inv_inv]
  filter_upwards [ae_norm_cauchyT_phase_le_explicit hρ hσ hu0 hf hM hb hN0 hN z₀] with z hz
  refine hz.trans (le_of_eq ?_)
  rw [hsu]
  unfold supConst
  field_simp
  ring

/-- **Sup-norm Bukhgeim decay for `∂⁻¹`** on weak `∂`-Sobolev data: `∂ f = g` weakly,
`‖f‖ ≤ M`, `‖g‖_{L^b} ≤ N` (`b > 2`) give
`|∂⁻¹(e^{2iσψ} f)(z)| ≤ supConst ρ b M N · |σ|^{-1/2}` for a.e. `z ∈ D_ρ`, every `z₀`, `σ ≠ 0`. -/
theorem ae_norm_conjCauchyT_phase_le (hρ : 0 < ρ) (hf : IsDzSob ρ f g) {M : ℝ}
    (hM : ∀ ζ, ‖f ζ‖ ≤ M) {b : ℝ} (hb : 2 < b) {N : ℝ} (hN0 : 0 ≤ N)
    (hN : eLpNorm g (ENNReal.ofReal b) volume ≤ ENNReal.ofReal N) (hσ : σ ≠ 0) (z₀ : ℂ) :
    ∀ᵐ z ∂μD ρ, ‖kernelApply (μD ρ) conjCauchyKernel
        (fun ζ => bukhgeimPhase z₀ σ ζ * f ζ) z‖ ≤
      supConst ρ b M N * |σ| ^ (-(1 / 2 : ℝ)) := by
  have hg := hf.conj
  have h := ae_norm_cauchyT_phase_le hρ hg (fun ζ => by rw [Complex.norm_conj]; exact hM ζ) hb
    hN0 (by rw [eLpNorm_conj hf.memLp.aestronglyMeasurable]; exact hN) (neg_ne_zero.2 hσ) z₀
  rw [abs_neg] at h
  have he : kernelApply (μD ρ) conjCauchyKernel (fun ζ => bukhgeimPhase z₀ σ ζ * f ζ) =
      fun z => conj (cauchyT ρ (fun ζ => bukhgeimPhase z₀ (-σ) ζ * conj (f ζ)) z) := by
    have hfun : (fun ζ => conj (bukhgeimPhase z₀ σ ζ * f ζ)) =
        fun ζ => bukhgeimPhase z₀ (-σ) ζ * conj (f ζ) := by
      ext ζ; rw [map_mul, ← bukhgeimPhase_neg]
    ext z
    rw [kernelApply_conjCauchyKernel, hfun]
  filter_upwards [h] with z hz
  rw [he]
  simp only [Complex.norm_conj]
  exact hz

end Decay

end MathlibExt.Analysis.Scattering.BukhgeimSupDecay2D

end
