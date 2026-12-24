/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.BeurlingAhlforsDuality
public import MathlibExt.Analysis.BeurlingAhlforsInterpolation
public import MathlibExt.Analysis.FunctionalAnalysis.RieszThorinGeneral
public import MathlibExt.Probability.Martingale.ConformalBellmanSharp
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Sharper global `L^p` bound `‖B‖_p ≤ 1.547 (p* - 1)` for the Beurling–Ahlfors transform

Improves Bañuelos–Janakiraman's (2008) global constant `1.575 (p* - 1)` to `1.547 (p* - 1)` for
all `1 < p < ∞`:

* `L²`: `‖B‖₂ ≤ 1` (`isBound_two_one`),
* `L⁵`: `‖B‖₅ ≤ 309 / 50 = 6.18` (`isBound_five_sharp`, degree-5 polynomial conformal Bellman
  function, improving `√40 ≈ 6.3246`),
* `L⁶`: `‖B‖₆ ≤ 38 / 5 = 7.60` (`isBound_six_sharp`, degree-6 polynomial conformal Bellman
  function, improving `√60 ≈ 7.7460`),
* `L^p` for `p ≥ 7`: `‖B‖_p ≤ √(2 p (p - 1)) ≤ 1.528 (p - 1)` (`isBound_sqrt_two_mul_mul_sub_one`).

Two-endpoint Riesz–Thorin interpolation (`isBound_interp_general`) across `[2, 5]`, `[5, 6]`, and
`[6, 7]` yields `IsBound p ((1547 / 1000) * (p - 1))` for all `p ≥ 2`, and duality
(`isBound_pstar_of_ge_two`) extends this to all `1 < p < ∞`.

## Main results

* `isBound_interp_general`: two-endpoint Riesz–Thorin interpolation for `IsBound` between any
  `r₀, r₁ ≥ 2`.
* `isBound_sharp_ge_two`: `IsBound p ((1547 / 1000) * (p - 1))` for every `p ≥ 2`.
* `isBound_sharp`: `IsBound p ((1547 / 1000) * (pstar p - 1))` for every `1 < p`.
* `beurlingNorm_le_sharp`: `beurlingNorm p ≤ (1547 / 1000) * (pstar p - 1)` for every `1 < p`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.BeurlingAhlforsSharpBound

open MeasureTheory Filter Topology Set Complex
open scoped ComplexConjugate ENNReal

open MathlibExt.Analysis.BeurlingAhlfors MathlibExt.Analysis.BeurlingAhlforsMartingaleBound
open MathlibExt.Analysis.BeurlingAhlforsConformalBound
open MathlibExt.Analysis.BeurlingAhlforsDuality
open MathlibExt.Analysis.BeurlingAhlforsInterpolation
open MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep
open MathlibExt.Analysis.FunctionalAnalysis.RieszThorinGeneral
open MathlibExt.Probability.Martingale.ConformalBellmanSharp

/-! ### General two-endpoint Riesz–Thorin interpolation for `B` -/

theorem norm_integral_beurlingTransform_simple_le_general {r₀ r₁ M₀ M₁ p q θ : ℝ}
    (hr₀ : 1 < r₀) (hr₁ : 1 < r₁) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hp : 1 / p = (1 - θ) / r₀ + θ / r₁) (hpq : p.HolderConjugate q)
    (h₀ : IsBound r₀ M₀) (h₁ : IsBound r₁ M₁)
    (φ ψ : SimpleFunc ℂ ℂ) (hφ : MemLp φ (ENNReal.ofReal 2) volume)
    (hψ : MemLp ψ (ENNReal.ofReal 2) volume) :
    ‖∫ z, beurlingTransform φ z * ψ z‖ ≤
      M₀ ^ (1 - θ) * M₁ ^ θ * (eLpNorm φ (ENNReal.ofReal p) volume).toReal *
        (eLpNorm ψ (ENNReal.ofReal q) volume).toReal := by
  have h2 : ENNReal.ofReal 2 ≠ 0 := by simp
  have hAm : ∀ k ∈ φ.range.filter (· ≠ 0), MeasurableSet ((φ : ℂ → ℂ) ⁻¹' {k}) :=
    fun k _ => φ.measurableSet_preimage _
  have hAf : ∀ k ∈ φ.range.filter (· ≠ 0), volume ((φ : ℂ → ℂ) ⁻¹' {k}) < ⊤ := fun k hk =>
    SimpleFunc.measure_preimage_lt_top_of_memLp h2 ENNReal.ofReal_ne_top φ hφ k
      (Finset.mem_filter.mp hk).2
  have hBm : ∀ k ∈ ψ.range.filter (· ≠ 0), MeasurableSet ((ψ : ℂ → ℂ) ⁻¹' {k}) :=
    fun k _ => ψ.measurableSet_preimage _
  have hBf : ∀ k ∈ ψ.range.filter (· ≠ 0), volume ((ψ : ℂ → ℂ) ⁻¹' {k}) < ⊤ := fun k hk =>
    SimpleFunc.measure_preimage_lt_top_of_memLp h2 ENNReal.ofReal_ne_top ψ hψ k
      (Finset.mem_filter.mp hk).2
  have H := norm_integral_mul_le_interp_general (μ := volume) beurlingTransform
    hr₀ hr₁ hθ0 hθ1 hM₀ hM₁ hp hpq (fun f hf => h₀ f hf) (fun f hf => h₁ f hf)
    hAm hAf (pairwiseDisjoint_preimage_singleton φ _) hBm hBf
    (pairwiseDisjoint_preimage_singleton ψ _) (beurlingTransform_stepFun_ae _ hAm hAf) id id
  rw [← simpleFunc_eq_stepFun, ← simpleFunc_eq_stepFun] at H
  exact H

theorem norm_integral_beurlingTransform_mul_conj_le_interp_general {r₀ r₁ M₀ M₁ p q θ : ℝ}
    (hr₀ : 1 < r₀) (hr₁ : 1 < r₁) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hp : 1 / p = (1 - θ) / r₀ + θ / r₁) (hpq : p.HolderConjugate q)
    (h₀ : IsBound r₀ M₀) (h₁ : IsBound r₁ M₁) {f g : ℂ → ℂ}
    (hf_supp : HasCompactSupport f) (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg_supp : HasCompactSupport g) (hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g) :
    ‖∫ z, beurlingTransform f z * conj (g z)‖ ≤
      M₀ ^ (1 - θ) * M₁ ^ θ * (∫ w, ‖f w‖ ^ p) ^ (1 / p) * (∫ w, ‖g w‖ ^ q) ^ (1 / q) := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have := fact_one_le_ofReal hpq.lt.le
  have := fact_one_le_ofReal hpq.symm.lt.le
  have hfc : Continuous f := hf_smooth.continuous
  set h : ℂ → ℂ := fun z => conj (g z) with hh_def
  have hhc : Continuous h := Complex.continuous_conj.comp hg_smooth.continuous
  have hh_supp : HasCompactSupport h := hg_supp.comp_left (by simp)
  have hfm := hfc.measurable
  have hhm := hhc.measurable
  have hf2 : MemLp f (ENNReal.ofReal 2) volume := hfc.memLp_of_hasCompactSupport hf_supp
  have hh2 : MemLp h (ENNReal.ofReal 2) volume := hhc.memLp_of_hasCompactSupport hh_supp
  have hfp : MemLp f (ENNReal.ofReal p) volume := hfc.memLp_of_hasCompactSupport hf_supp
  have hhq : MemLp h (ENNReal.ofReal q) volume := hhc.memLp_of_hasCompactSupport hh_supp
  have hlim := tendsto_integral_beurlingTransform_mul
    (fun n => memLp_approx hfm hf2 n) (fun n => memLp_approx hhm hh2 n) hf2 hh2
    (tendsto_eLpNorm_approx_sub hfm ENNReal.ofReal_ne_top hf2)
    (tendsto_eLpNorm_approx_sub hhm ENNReal.ofReal_ne_top hh2)
  have hnf := tendsto_toReal_eLpNorm (fun n => memLp_approx hfm hfp n) hfp
    (tendsto_eLpNorm_approx_sub hfm ENNReal.ofReal_ne_top hfp)
  have hnh := tendsto_toReal_eLpNorm (fun n => memLp_approx hhm hhq n) hhq
    (tendsto_eLpNorm_approx_sub hhm ENNReal.ofReal_ne_top hhq)
  have hle := le_of_tendsto_of_tendsto' hlim.norm
    ((hnf.const_mul (M₀ ^ (1 - θ) * M₁ ^ θ)).mul hnh)
    fun n => norm_integral_beurlingTransform_simple_le_general hr₀ hr₁ hM₀ hM₁ hθ0 hθ1 hp hpq
      h₀ h₁ _ _ (memLp_approx hfm hf2 n) (memLp_approx hhm hh2 n)
  have ef : (eLpNorm f (ENNReal.ofReal p) volume).toReal = (∫ w, ‖f w‖ ^ p) ^ (1 / p) := by
    rw [eLpNorm_eq_ofReal_integral hp0 hf_supp hfc, ENNReal.toReal_ofReal
      (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)]
  have eh : (eLpNorm h (ENNReal.ofReal q) volume).toReal = (∫ w, ‖g w‖ ^ q) ^ (1 / q) := by
    rw [eLpNorm_eq_ofReal_integral hq0 hh_supp hhc, ENNReal.toReal_ofReal
      (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)]
    simp [hh_def]
  rw [ef, eh] at hle
  exact hle

/-- **General two-endpoint Riesz–Thorin interpolation for the Beurling–Ahlfors transform.**
Interpolates `IsBound r₀ M₀` and `IsBound r₁ M₁` (`2 ≤ r₀`, `2 ≤ r₁`, `M₀, M₁ > 0`) to
`IsBound p (M₀ ^ (1 - θ) * M₁ ^ θ)` whenever `1 / p = (1 - θ) / r₀ + θ / r₁`. -/
theorem isBound_interp_general {r₀ r₁ M₀ M₁ p θ : ℝ} (hr₀ : 2 ≤ r₀) (hr₁ : 2 ≤ r₁)
    (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hp : 1 / p = (1 - θ) / r₀ + θ / r₁) (h₀ : IsBound r₀ M₀) (h₁ : IsBound r₁ M₁) :
    IsBound p (M₀ ^ (1 - θ) * M₁ ^ θ) := by
  have hr₀0 : 0 < r₀ := by linarith
  have hr₁0 : 0 < r₁ := by linarith
  have hinv_pos : 0 < 1 / p := by rw [hp]; positivity
  have hp0 : 0 < p := by simpa using hinv_pos
  have hp2 : 2 ≤ p := by
    have h1 : (1 - θ) / r₀ ≤ (1 - θ) / 2 := div_le_div_of_nonneg_left (by linarith) two_pos hr₀
    have h2 : θ / r₁ ≤ θ / 2 := div_le_div_of_nonneg_left hθ0.le two_pos hr₁
    have h3 : 1 / p ≤ 1 / 2 := by rw [hp]; linarith
    rwa [one_div_le_one_div hp0 two_pos] at h3
  have hpq : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent (by linarith)
  have hC : 0 < M₀ ^ (1 - θ) * M₁ ^ θ :=
    mul_pos (Real.rpow_pos_of_pos hM₀ _) (Real.rpow_pos_of_pos hM₁ _)
  exact isBound_of_smooth_bound (by linarith) hC fun f hf_supp hf_smooth =>
    eLpNorm_beurlingTransform_le_of_pairing hp2 hpq hC.le hf_supp hf_smooth
      fun g hg_supp hg_smooth => norm_integral_beurlingTransform_mul_conj_le_interp_general
        (by linarith) (by linarith) hM₀.le hM₁.le hθ0 hθ1 hp hpq h₀ h₁ hf_supp hf_smooth
        hg_supp hg_smooth

/-! ### Exact rational certificate on `[2, 5]`: `(309/50)^{5(p-2)/(3p)} ≤ 1.547 (p - 1)` -/

private lemma interval_cert_25 {a b ea eb : ℝ} (hab : a < b) (ha : 1 ≤ a)
    (hea : (309 / 50 : ℝ) ^ ea ≤ 1547 / 1000 * (a - 1))
    (heb : (309 / 50 : ℝ) ^ eb ≤ 1547 / 1000 * (b - 1))
    (hlin : ∀ q ∈ Icc a b, 5 * (q - 2) / (3 * q) ≤ ea + (eb - ea) * ((q - a) / (b - a)))
    {p : ℝ} (hp : p ∈ Icc a b) :
    (309 / 50 : ℝ) ^ (5 * (p - 2) / (3 * p)) ≤ 1547 / 1000 * (p - 1) := by
  set t := (p - a) / (b - a) with ht
  have hba : 0 < b - a := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith [hp.1]) hba.le
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hba]; linarith [hp.2]
  have hX : (1 : ℝ) ≤ 309 / 50 := by norm_num
  have hX0 : (0 : ℝ) ≤ 309 / 50 := by norm_num
  calc (309 / 50 : ℝ) ^ (5 * (p - 2) / (3 * p)) ≤ (309 / 50 : ℝ) ^ (ea + (eb - ea) * t) :=
        Real.rpow_le_rpow_of_exponent_le hX (hlin p hp)
    _ = ((309 / 50 : ℝ) ^ ea) ^ (1 - t) * ((309 / 50 : ℝ) ^ eb) ^ t := by
        rw [← Real.rpow_mul hX0, ← Real.rpow_mul hX0, ← Real.rpow_add (by norm_num)]
        congr 1; ring
    _ ≤ (1547 / 1000 * (a - 1)) ^ (1 - t) * (1547 / 1000 * (b - 1)) ^ t := by gcongr
    _ ≤ (1 - t) * (1547 / 1000 * (a - 1)) + t * (1547 / 1000 * (b - 1)) :=
        Real.geom_mean_le_arith_mean2_weighted (by linarith) ht0 (by nlinarith) (by nlinarith)
          (by ring)
    _ = 1547 / 1000 * (p - 1) := by rw [ht]; field_simp; ring

set_option exponentiation.threshold 200 in
private lemma cert25_1 {p : ℝ} (hp : p ∈ Icc (2 : ℝ) (5 / 2 : ℝ)) :
    (309 / 50 : ℝ) ^ (5 * (p - 2) / (3 * p)) ≤ 1547 / 1000 * (p - 1) :=
  interval_cert_25 (ea := (11 / 46 : ℝ)) (eb := (6 / 13 : ℝ)) (by norm_num) (by norm_num)
    (rpow_le_of_pow_le 11 46 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow_le 6 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (fun q hq => by
      have hq0 : 0 < 3 * q := by linarith [hq.1]
      rw [div_le_iff₀ hq0]; ring_nf
      nlinarith [sq_nonneg (q - (4157 / 1596 : ℝ)), hq.1, hq.2]) hp

set_option exponentiation.threshold 200 in
private lemma cert25_2 {p : ℝ} (hp : p ∈ Icc (5 / 2 : ℝ) (3 : ℝ)) :
    (309 / 50 : ℝ) ^ (5 * (p - 2) / (3 * p)) ≤ 1547 / 1000 * (p - 1) :=
  interval_cert_25 (ea := (6 / 13 : ℝ)) (eb := (31 / 50 : ℝ)) (by norm_num) (by norm_num)
    (rpow_le_of_pow_le 6 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow_le 31 50 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (fun q hq => by
      have hq0 : 0 < 3 * q := by linarith [hq.1]
      rw [div_le_iff₀ hq0]; ring_nf
      nlinarith [sq_nonneg (q - (3895 / 1236 : ℝ)), hq.1, hq.2]) hp

set_option exponentiation.threshold 200 in
private lemma cert25_3 {p : ℝ} (hp : p ∈ Icc (3 : ℝ) (7 / 2 : ℝ)) :
    (309 / 50 : ℝ) ^ (5 * (p - 2) / (3 * p)) ≤ 1547 / 1000 * (p - 1) :=
  interval_cert_25 (ea := (31 / 50 : ℝ)) (eb := (23 / 31 : ℝ)) (by norm_num) (by norm_num)
    (rpow_le_of_pow_le 31 50 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow_le 23 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (fun q hq => by
      have hq0 : 0 < 3 * q := by linarith [hq.1]
      rw [div_le_iff₀ hq0]; ring_nf
      nlinarith [sq_nonneg (q - (8269 / 2268 : ℝ)), hq.1, hq.2]) hp

set_option exponentiation.threshold 200 in
private lemma cert25_4 {p : ℝ} (hp : p ∈ Icc (7 / 2 : ℝ) (4 : ℝ)) :
    (309 / 50 : ℝ) ^ (5 * (p - 2) / (3 * p)) ≤ 1547 / 1000 * (p - 1) :=
  interval_cert_25 (ea := (23 / 31 : ℝ)) (eb := (16 / 19 : ℝ)) (by norm_num) (by norm_num)
    (rpow_le_of_pow_le 23 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow_le 16 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (fun q hq => by
      have hq0 : 0 < 3 * q := by linarith [hq.1]
      rw [div_le_iff₀ hq0]; ring_nf
      nlinarith [sq_nonneg (q - (2873 / 708 : ℝ)), hq.1, hq.2]) hp

set_option exponentiation.threshold 200 in
private lemma cert25_5 {p : ℝ} (hp : p ∈ Icc (4 : ℝ) (17 / 4 : ℝ)) :
    (309 / 50 : ℝ) ^ (5 * (p - 2) / (3 * p)) ≤ 1547 / 1000 * (p - 1) :=
  interval_cert_25 (ea := (16 / 19 : ℝ)) (eb := (39 / 44 : ℝ)) (by norm_num) (by norm_num)
    (rpow_le_of_pow_le 16 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow_le 39 44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (fun q hq => by
      have hq0 : 0 < 3 * q := by linarith [hq.1]
      rw [div_le_iff₀ hq0]; ring_nf
      nlinarith [sq_nonneg (q - (961 / 222 : ℝ)), hq.1, hq.2]) hp

set_option exponentiation.threshold 200 in
private lemma cert25_6 {p : ℝ} (hp : p ∈ Icc (17 / 4 : ℝ) (9 / 2 : ℝ)) :
    (309 / 50 : ℝ) ^ (5 * (p - 2) / (3 * p)) ≤ 1547 / 1000 * (p - 1) :=
  interval_cert_25 (ea := (39 / 44 : ℝ)) (eb := (38 / 41 : ℝ)) (by norm_num) (by norm_num)
    (rpow_le_of_pow_le 39 44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow_le 38 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (fun q hq => by
      have hq0 : 0 < 3 * q := by linarith [hq.1]
      rw [div_le_iff₀ hq0]; ring_nf
      nlinarith [sq_nonneg (q - (3973 / 876 : ℝ)), hq.1, hq.2]) hp

set_option exponentiation.threshold 200 in
private lemma cert25_7 {p : ℝ} (hp : p ∈ Icc (9 / 2 : ℝ) (37 / 8 : ℝ)) :
    (309 / 50 : ℝ) ^ (5 * (p - 2) / (3 * p)) ≤ 1547 / 1000 * (p - 1) :=
  interval_cert_25 (ea := (38 / 41 : ℝ)) (eb := (35 / 37 : ℝ)) (by norm_num) (by norm_num)
    (rpow_le_of_pow_le 38 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow_le 35 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (fun q hq => by
      have hq0 : 0 < 3 * q := by linarith [hq.1]
      rw [div_le_iff₀ hq0]; ring_nf
      nlinarith [sq_nonneg (q - (6499 / 1392 : ℝ)), hq.1, hq.2]) hp

set_option exponentiation.threshold 200 in
private lemma cert25_8 {p : ℝ} (hp : p ∈ Icc (37 / 8 : ℝ) (19 / 4 : ℝ)) :
    (309 / 50 : ℝ) ^ (5 * (p - 2) / (3 * p)) ≤ 1547 / 1000 * (p - 1) :=
  interval_cert_25 (ea := (53 / 56 : ℝ)) (eb := (83 / 86 : ℝ)) (by norm_num) (by norm_num)
    (rpow_le_of_pow_le 53 56 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow_le 83 86 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (fun q hq => by
      have hq0 : 0 < 3 * q := by linarith [hq.1]
      rw [div_le_iff₀ hq0]; ring_nf
      nlinarith [sq_nonneg (q - (5099 / 1080 : ℝ)), hq.1, hq.2]) hp

set_option exponentiation.threshold 200 in
private lemma cert25_9 {p : ℝ} (hp : p ∈ Icc (19 / 4 : ℝ) (39 / 8 : ℝ)) :
    (309 / 50 : ℝ) ^ (5 * (p - 2) / (3 * p)) ≤ 1547 / 1000 * (p - 1) :=
  interval_cert_25 (ea := (83 / 86 : ℝ)) (eb := (58 / 59 : ℝ)) (by norm_num) (by norm_num)
    (rpow_le_of_pow_le 83 86 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow_le 58 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (fun q hq => by
      have hq0 : 0 < 3 * q := by linarith [hq.1]
      rw [div_le_iff₀ hq0]; ring_nf
      nlinarith [sq_nonneg (q - (21053 / 4368 : ℝ)), hq.1, hq.2]) hp

set_option exponentiation.threshold 200 in
private lemma cert25_10 {p : ℝ} (hp : p ∈ Icc (39 / 8 : ℝ) (79 / 16 : ℝ)) :
    (309 / 50 : ℝ) ^ (5 * (p - 2) / (3 * p)) ≤ 1547 / 1000 * (p - 1) :=
  interval_cert_25 (ea := (117 / 119 : ℝ)) (eb := (118 / 119 : ℝ)) (by norm_num) (by norm_num)
    (rpow_le_of_pow_le 117 119 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (rpow_le_of_pow_le 118 119 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (fun q hq => by
      have hq0 : 0 < 3 * q := by linarith [hq.1]
      rw [div_le_iff₀ hq0]; ring_nf
      nlinarith [sq_nonneg (q - (239 / 48 : ℝ)), hq.1, hq.2]) hp

set_option exponentiation.threshold 200 in
private lemma cert25_11 {p : ℝ} (hp : p ∈ Icc (79 / 16 : ℝ) (5 : ℝ)) :
    (309 / 50 : ℝ) ^ (5 * (p - 2) / (3 * p)) ≤ 1547 / 1000 * (p - 1) :=
  interval_cert_25 (ea := (119 / 120 : ℝ)) (eb := (1 : ℝ)) (by norm_num) (by norm_num)
    (rpow_le_of_pow_le 119 120 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (by norm_num)
    (fun q hq => by
      have hq0 : 0 < 3 * q := by linarith [hq.1]
      rw [div_le_iff₀ hq0]; ring_nf
      nlinarith [sq_nonneg (q - 5), hq.1, hq.2]) hp

private lemma rpow_interp_25_le {p : ℝ} (hp2 : 2 ≤ p) (hp5 : p ≤ 5) :
    (309 / 50 : ℝ) ^ (5 * (p - 2) / (3 * p)) ≤ 1547 / 1000 * (p - 1) := by
  rcases le_or_gt p (5 / 2 : ℝ) with h1 | h1
  · exact cert25_1 ⟨hp2, h1⟩
  rcases le_or_gt p (3 : ℝ) with h2 | h2
  · exact cert25_2 ⟨h1.le, h2⟩
  rcases le_or_gt p (7 / 2 : ℝ) with h3 | h3
  · exact cert25_3 ⟨h2.le, h3⟩
  rcases le_or_gt p (4 : ℝ) with h4 | h4
  · exact cert25_4 ⟨h3.le, h4⟩
  rcases le_or_gt p (17 / 4 : ℝ) with h5 | h5
  · exact cert25_5 ⟨h4.le, h5⟩
  rcases le_or_gt p (9 / 2 : ℝ) with h6 | h6
  · exact cert25_6 ⟨h5.le, h6⟩
  rcases le_or_gt p (37 / 8 : ℝ) with h7 | h7
  · exact cert25_7 ⟨h6.le, h7⟩
  rcases le_or_gt p (19 / 4 : ℝ) with h8 | h8
  · exact cert25_8 ⟨h7.le, h8⟩
  rcases le_or_gt p (39 / 8 : ℝ) with h9 | h9
  · exact cert25_9 ⟨h8.le, h9⟩
  rcases le_or_gt p (79 / 16 : ℝ) with h10 | h10
  · exact cert25_10 ⟨h9.le, h10⟩
  exact cert25_11 ⟨h10.le, hp5⟩

/-! ### Exact rational certificate on `[5, 6]` -/

private lemma interval_cert_56 {a b ea eb : ℝ} (hab : a < b) (ha : 1 ≤ a)
    (hea : (380 / 309 : ℝ) ^ ea ≤ 1547 / 6180 * (a - 1))
    (heb : (380 / 309 : ℝ) ^ eb ≤ 1547 / 6180 * (b - 1))
    (hlin : ∀ q ∈ Icc a b, 6 * (q - 5) / q ≤ ea + (eb - ea) * ((q - a) / (b - a)))
    {p : ℝ} (hp : p ∈ Icc a b) :
    (380 / 309 : ℝ) ^ (6 * (p - 5) / p) ≤ 1547 / 6180 * (p - 1) := by
  set t := (p - a) / (b - a) with ht
  have hba : 0 < b - a := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith [hp.1]) hba.le
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hba]; linarith [hp.2]
  have hY : (1 : ℝ) ≤ 380 / 309 := by norm_num
  have hY0 : (0 : ℝ) ≤ 380 / 309 := by norm_num
  calc (380 / 309 : ℝ) ^ (6 * (p - 5) / p) ≤ (380 / 309 : ℝ) ^ (ea + (eb - ea) * t) :=
        Real.rpow_le_rpow_of_exponent_le hY (hlin p hp)
    _ = ((380 / 309 : ℝ) ^ ea) ^ (1 - t) * ((380 / 309 : ℝ) ^ eb) ^ t := by
        rw [← Real.rpow_mul hY0, ← Real.rpow_mul hY0, ← Real.rpow_add (by norm_num)]
        congr 1; ring
    _ ≤ (1547 / 6180 * (a - 1)) ^ (1 - t) * (1547 / 6180 * (b - 1)) ^ t := by gcongr
    _ ≤ (1 - t) * (1547 / 6180 * (a - 1)) + t * (1547 / 6180 * (b - 1)) :=
        Real.geom_mean_le_arith_mean2_weighted (by linarith) ht0 (by nlinarith) (by nlinarith)
          (by ring)
    _ = 1547 / 6180 * (p - 1) := by rw [ht]; field_simp; ring

set_option exponentiation.threshold 200 in
private lemma cert56_1 {p : ℝ} (hp : p ∈ Icc (5 : ℝ) (21 / 4 : ℝ)) :
    (380 / 309 : ℝ) ^ (6 * (p - 5) / p) ≤ 1547 / 6180 * (p - 1) :=
  interval_cert_56 (ea := (1 / 160 : ℝ)) (eb := (47 / 157 : ℝ)) (by norm_num) (by norm_num)
    (rpow_le_of_pow_le 1 160 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (rpow_le_of_pow_le 47 157 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (fun q hq => by
      have hq0 : 0 < q := by linarith [hq.1]
      rw [div_le_iff₀ hq0]; ring_nf
      nlinarith [sq_nonneg (q - (297823 / 58904 : ℝ)), hq.1, hq.2]) hp

set_option exponentiation.threshold 200 in
private lemma cert56_2 {p : ℝ} (hp : p ∈ Icc (21 / 4 : ℝ) (11 / 2 : ℝ)) :
    (380 / 309 : ℝ) ^ (6 * (p - 5) / p) ≤ 1547 / 6180 * (p - 1) :=
  interval_cert_56 (ea := (17 / 57 : ℝ)) (eb := (23 / 40 : ℝ)) (by norm_num) (by norm_num)
    (rpow_le_of_pow_le 17 57 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow_le 23 40 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (fun q hq => by
      have hq0 : 0 < q := by linarith [hq.1]
      rw [div_le_iff₀ hq0]; ring_nf
      nlinarith [sq_nonneg (q - (26251 / 5048 : ℝ)), hq.1, hq.2]) hp

set_option exponentiation.threshold 200 in
private lemma cert56_3 {p : ℝ} (hp : p ∈ Icc (11 / 2 : ℝ) (6 : ℝ)) :
    (380 / 309 : ℝ) ^ (6 * (p - 5) / p) ≤ 1547 / 6180 * (p - 1) :=
  interval_cert_56 (ea := (23 / 40 : ℝ)) (eb := (51 / 47 : ℝ)) (by norm_num) (by norm_num)
    (rpow_le_of_pow_le 23 40 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (rpow_le_of_pow_le 51 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (fun q hq => by
      have hq0 : 0 < q := by linarith [hq.1]
      rw [div_le_iff₀ hq0]; ring_nf
      nlinarith [sq_nonneg (q - (741 / 137 : ℝ)), hq.1, hq.2]) hp

private lemma rpow_interp_56_le {p : ℝ} (hp5 : 5 ≤ p) (hp6 : p ≤ 6) :
    (309 / 50 : ℝ) ^ (1 - 6 * (p - 5) / p) * (38 / 5 : ℝ) ^ (6 * (p - 5) / p) ≤
      1547 / 1000 * (p - 1) := by
  set θ := 6 * (p - 5) / p
  have hrew : (309 / 50 : ℝ) ^ (1 - θ) * (38 / 5 : ℝ) ^ θ =
      (309 / 50 : ℝ) * (380 / 309 : ℝ) ^ θ := by
    have hsplit : (38 / 5 : ℝ) = (309 / 50 : ℝ) * (380 / 309 : ℝ) := by norm_num
    rw [hsplit, Real.mul_rpow (by norm_num) (by norm_num), ← mul_assoc,
      ← Real.rpow_add (by norm_num), sub_add_cancel, Real.rpow_one]
  rw [hrew]
  have h1 : (380 / 309 : ℝ) ^ θ ≤ 1547 / 6180 * (p - 1) := by
    rcases le_or_gt p (21 / 4 : ℝ) with h1 | h1
    · exact cert56_1 ⟨hp5, h1⟩
    rcases le_or_gt p (11 / 2 : ℝ) with h2 | h2
    · exact cert56_2 ⟨h1.le, h2⟩
    exact cert56_3 ⟨h2.le, hp6⟩
  have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 309 / 50)
  linarith

/-! ### Exact AM–GM bound on `[6, 7]` -/

private lemma rpow_interp_67_le {p : ℝ} (hp6 : 6 ≤ p) (hp7 : p ≤ 7) :
    (38 / 5 : ℝ) ^ (1 - 7 * (p - 6) / p) * (917 / 100 : ℝ) ^ (7 * (p - 6) / p) ≤
      1547 / 1000 * (p - 1) := by
  have hp0 : 0 < p := by linarith
  set θ := 7 * (p - 6) / p with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hp0.le
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hp0]; linarith
  have ham : (38 / 5 : ℝ) ^ (1 - θ) * (917 / 100 : ℝ) ^ θ ≤
      (1 - θ) * (38 / 5 : ℝ) + θ * (917 / 100 : ℝ) :=
    Real.geom_mean_le_arith_mean2_weighted (by linarith) hθ0 (by norm_num) (by norm_num) (by ring)
  refine ham.trans ?_
  have hmul : p * ((1 - θ) * (38 / 5 : ℝ) + θ * (917 / 100 : ℝ)) ≤
      p * (1547 / 1000 * (p - 1)) := by
    have heq : p * ((1 - θ) * (38 / 5 : ℝ) + θ * (917 / 100 : ℝ)) =
        6 * (7 - p) * (38 / 5 : ℝ) + 7 * (p - 6) * (917 / 100 : ℝ) := by
      rw [hθ]; field_simp; ring
    rw [heq]
    nlinarith [sq_nonneg (p - (6508 / 1000 : ℝ))]
  exact le_of_mul_le_mul_left hmul hp0

/-! ### The global sharp bound `‖B‖_p ≤ 1.547 (p* - 1)` -/

/-- **Sharp `L^p` bound for `p ≥ 2`:** `IsBound p ((1547 / 1000) * (p - 1))` for every `p ≥ 2`. -/
theorem isBound_sharp_ge_two : ∀ p : ℝ, 2 ≤ p → IsBound p ((1547 / 1000 : ℝ) * (p - 1)) := by
  intro p hp
  rcases hp.eq_or_lt with rfl | hp2
  · exact isBound_two_one.mono (by norm_num)
  rcases lt_or_ge p 5 with hp5 | hp5
  · set θ := 5 * (p - 2) / (3 * p) with hθ
    have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
    have hθ1 : θ < 1 := by rw [hθ, div_lt_one (by linarith)]; linarith
    have hpθ : 1 / p = (1 - θ) / 2 + θ / 5 := by rw [hθ]; field_simp; ring
    have h := isBound_interp_general (by norm_num) (by norm_num) one_pos (by norm_num)
      hθ0 hθ1 hpθ isBound_two_one isBound_five_sharp
    rw [Real.one_rpow, one_mul] at h
    exact h.mono (rpow_interp_25_le hp hp5.le)
  rcases hp5.eq_or_lt with rfl | hp5'
  · exact isBound_five_sharp.mono (by norm_num)
  rcases lt_or_ge p 6 with hp6 | hp6
  · set θ := 6 * (p - 5) / p with hθ
    have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
    have hθ1 : θ < 1 := by rw [hθ, div_lt_one (by linarith)]; linarith
    have hpθ : 1 / p = (1 - θ) / 5 + θ / 6 := by rw [hθ]; field_simp; ring
    have h := isBound_interp_general (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hθ0 hθ1 hpθ isBound_five_sharp isBound_six_sharp
    exact h.mono (rpow_interp_56_le hp5 hp6.le)
  rcases hp6.eq_or_lt with rfl | hp6'
  · exact isBound_six_sharp.mono (by norm_num)
  rcases lt_or_ge p 7 with hp7 | hp7
  · set θ := 7 * (p - 6) / p with hθ
    have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
    have hθ1 : θ < 1 := by rw [hθ, div_lt_one (by linarith)]; linarith
    have hpθ : 1 / p = (1 - θ) / 6 + θ / 7 := by rw [hθ]; field_simp; ring
    have h7 : IsBound 7 (917 / 100 : ℝ) :=
      (isBound_sqrt_two_mul_mul_sub_one (by norm_num : (2 : ℝ) ≤ 7)).mono (by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num)
    have h := isBound_interp_general (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hθ0 hθ1 hpθ isBound_six_sharp h7
    exact h.mono (rpow_interp_67_le hp6 hp7.le)
  · refine (isBound_sqrt_two_mul_mul_sub_one hp).mono ?_
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith

/-- **Sharper global Beurling–Ahlfors `L^p` bound (`IsBound` form).**
For every real `p > 1`, `1.547 (p* - 1)` is an admissible `L^p` bound constant for the
Beurling–Ahlfors transform `B` on `ℂ`, strictly improving Bañuelos–Janakiraman's (2008) global
constant `1.575 (p* - 1)`. -/
theorem isBound_sharp : ∀ p : ℝ, 1 < p → IsBound p ((1547 / 1000 : ℝ) * (pstar p - 1)) :=
  isBound_pstar_of_ge_two (by norm_num) isBound_sharp_ge_two

/-- **Sharper global Beurling–Ahlfors norm bound:**
`‖B‖_p ≤ 1.547 (p* - 1)` for every `1 < p < ∞`. -/
theorem beurlingNorm_le_sharp {p : ℝ} (hp : 1 < p) :
    beurlingNorm p ≤ (1547 / 1000 : ℝ) * (pstar p - 1) :=
  beurlingNorm_le_of_isBound (by linarith [two_le_pstar hp]) (isBound_sharp p hp)

end MathlibExt.Analysis.BeurlingAhlforsSharpBound
