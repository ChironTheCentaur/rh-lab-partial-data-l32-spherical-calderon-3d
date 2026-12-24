/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# General two-endpoint Riesz–Thorin interpolation for step functions

Generalizes `RieszThorinStep.norm_integral_mul_le_interp` from the fixed left endpoint `r₀ = 2`
to arbitrary endpoints `1 < r₀` and `1 < r₁`: if `‖Tf‖_{r₀} ≤ M₀ ‖f‖_{r₀}` and
`‖Tf‖_{r₁} ≤ M₁ ‖f‖_{r₁}`, then for `θ ∈ (0, 1)`, `1/p = (1 - θ)/r₀ + θ/r₁`, and conjugate `q`,

`|∫ Tf · g| ≤ M₀^{1 - θ} M₁^θ ‖f‖_p ‖g‖_q`

on step functions over disjoint families of measurable sets of finite measure.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.FunctionalAnalysis.RieszThorinGeneral

open MeasureTheory Complex Filter Set
open scoped ENNReal
open MathlibExt.Analysis.FunctionalAnalysis.RieszThorinStep

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **General bilinear Riesz–Thorin bound for step functions.** Interpolates `L^{r₀}` and `L^{r₁}`
bounds (`1 < r₀`, `1 < r₁`) to `1/p = (1 - θ)/r₀ + θ/r₁` with no constant lost. -/
theorem norm_integral_mul_le_interp_general (T : (α → ℂ) → α → ℂ) {r₀ r₁ M₀ M₁ θ p q : ℝ}
    (hr₀ : 1 < r₀) (hr₁ : 1 < r₁) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hp : 1 / p = (1 - θ) / r₀ + θ / r₁) (hpq : p.HolderConjugate q)
    (h₀ : ∀ f : α → ℂ, AEStronglyMeasurable f μ →
      eLpNorm (T f) (ENNReal.ofReal r₀) μ ≤ ENNReal.ofReal M₀ * eLpNorm f (ENNReal.ofReal r₀) μ)
    (h₁ : ∀ f : α → ℂ, AEStronglyMeasurable f μ →
      eLpNorm (T f) (ENNReal.ofReal r₁) μ ≤ ENNReal.ofReal M₁ * eLpNorm f (ENNReal.ofReal r₁) μ)
    {ι κ : Type*} {s : Finset ι} {A : ι → Set α} {t : Finset κ} {B : κ → Set α}
    (hAm : ∀ k ∈ s, MeasurableSet (A k)) (hAf : ∀ k ∈ s, μ (A k) < ⊤)
    (hAd : (s : Set ι).PairwiseDisjoint A)
    (hBm : ∀ l ∈ t, MeasurableSet (B l)) (hBf : ∀ l ∈ t, μ (B l) < ⊤)
    (hBd : (t : Set κ).PairwiseDisjoint B)
    (hlin : ∀ c : ι → ℂ, T (stepFun s c A) =ᵐ[μ] fun x => ∑ k ∈ s, c k * T ((A k).indicator 1) x)
    (a : ι → ℂ) (b : κ → ℂ) :
    ‖∫ x, T (stepFun s a A) x * stepFun t b B x ∂μ‖ ≤
      M₀ ^ (1 - θ) * M₁ ^ θ * (eLpNorm (stepFun s a A) (ENNReal.ofReal p) μ).toReal *
        (eLpNorm (stepFun t b B) (ENNReal.ofReal q) μ).toReal := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hr₀0 : 0 < r₀ := by linarith
  have hr₁0 : 0 < r₁ := by linarith
  have hrr₀ : r₀.HolderConjugate r₀.conjExponent := Real.HolderConjugate.conjExponent hr₀
  have hrr₁ : r₁.HolderConjugate r₁.conjExponent := Real.HolderConjugate.conjExponent hr₁
  have hr₀'0 : 0 < r₀.conjExponent := hrr₀.symm.pos
  have hr₁'0 : 0 < r₁.conjExponent := hrr₁.symm.pos
  set f := stepFun s a A with hf_def
  set g := stepFun t b B with hg_def
  set Nf := (∑ k ∈ s, ‖a k‖ ^ p * (μ (A k)).toReal) ^ (1 / p) with hNf
  set Ng := (∑ l ∈ t, ‖b l‖ ^ q * (μ (B l)).toReal) ^ (1 / q) with hNg
  have hNf0 : 0 ≤ Nf := Real.rpow_nonneg (Finset.sum_nonneg fun k _ => by positivity) _
  have hNg0 : 0 ≤ Ng := Real.rpow_nonneg (Finset.sum_nonneg fun l _ => by positivity) _
  have hfp : eLpNorm f (ENNReal.ofReal p) μ = ENNReal.ofReal Nf :=
    eLpNorm_stepFun hAm hAf hAd a hp0
  have hgq : eLpNorm g (ENNReal.ofReal q) μ = ENNReal.ofReal Ng :=
    eLpNorm_stepFun hBm hBf hBd b hq0
  rw [hfp, hgq, ENNReal.toReal_ofReal hNf0, ENNReal.toReal_ofReal hNg0]
  have hRHS0 : 0 ≤ M₀ ^ (1 - θ) * M₁ ^ θ * Nf * Ng := by positivity
  by_cases hNf_pos : Nf = 0
  · have hf0 : f =ᵐ[μ] 0 :=
      (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp0).ne').mp (by rw [hfp, hNf_pos]; simp)
    have hfr₀ : eLpNorm f (ENNReal.ofReal r₀) μ = 0 := by rw [eLpNorm_congr_ae hf0]; simp
    have hTf : T f =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hr₀0).ne').mp
      (le_antisymm ((h₀ f (aestronglyMeasurable_stepFun hAm a)).trans (by rw [hfr₀, mul_zero]))
        zero_le)
    have : (fun x => T f x * g x) =ᵐ[μ] 0 := by
      filter_upwards [hTf] with x hx
      simp [hx]
    rw [integral_congr_ae this]
    simpa using hRHS0
  by_cases hNg_pos : Ng = 0
  · have hg0 : g =ᵐ[μ] 0 :=
      (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hq0).ne').mp (by rw [hgq, hNg_pos]; simp)
    have : (fun x => T f x * g x) =ᵐ[μ] 0 := by
      filter_upwards [hg0] with x hx
      simp [hx]
    rw [integral_congr_ae this]
    simpa using hRHS0
  have hNfp : 0 < Nf := lt_of_le_of_ne hNf0 (Ne.symm hNf_pos)
  have hNgp : 0 < Ng := lt_of_le_of_ne hNg0 (Ne.symm hNg_pos)
  have hmemA : ∀ k ∈ s, MemLp (T ((A k).indicator 1)) (ENNReal.ofReal r₀) μ := by
    intro k hk
    have hind : MemLp ((A k).indicator (1 : α → ℂ)) (ENNReal.ofReal r₀) μ :=
      memLp_indicator_const _ (hAm k hk).nullMeasurableSet 1 (Or.inr (hAf k hk).ne)
    exact lt_of_le_of_lt (h₀ _ hind.aestronglyMeasurable)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hind.eLpNorm_lt_top)
  have hint : ∀ k ∈ s, ∀ l ∈ t,
      Integrable (fun x => T ((A k).indicator 1) x * (B l).indicator (1 : α → ℂ) x) μ := by
    intro k hk l hl
    have := hrr₀.ennrealOfReal
    exact (hmemA k hk).integrable_mul (q := ENNReal.ofReal r₀.conjExponent)
      (memLp_indicator_const _ (hBm l hl).nullMeasurableSet 1 (Or.inr (hBf l hl).ne))
  let lam : ℂ → ℂ := fun z => (p : ℂ) * ((1 - z) / r₀ + z / r₁)
  let nu : ℂ → ℂ := fun z => (q : ℂ) * ((1 - z) * (1 - 1 / r₀) + z * (1 - 1 / r₁))
  let I : ι → κ → ℂ := fun k l => ∫ x, T ((A k).indicator 1) x * (B l).indicator 1 x ∂μ
  let fz : ℂ → α → ℂ := fun z => stepFun s (fun k => phase (lam z) Nf (a k)) A
  let gz : ℂ → α → ℂ := fun z => stepFun t (fun l => phase (nu z) Ng (b l)) B
  let F : ℂ → ℂ := fun z => ∑ k ∈ s, ∑ l ∈ t,
    phase (lam z) Nf (a k) * phase (nu z) Ng (b l) * I k l
  have hF : ∀ z, F z = ∫ x, T (fz z) x * gz z x ∂μ := fun z =>
    (integral_stepFun_mul_stepFun T hlin hint _ _).symm
  have hlam_re : ∀ z : ℂ, (lam z).re = p * ((1 - z.re) / r₀ + z.re / r₁) := by
    intro z
    have : lam z = (p : ℂ) * ((1 - z) * ((r₀⁻¹ : ℝ) : ℂ) + z * ((r₁⁻¹ : ℝ) : ℂ)) := by
      simp only [lam, Complex.ofReal_inv, div_eq_mul_inv]
    rw [this, Complex.re_ofReal_mul, Complex.add_re, Complex.mul_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, mul_zero, sub_zero, sub_zero, Complex.sub_re, Complex.one_re,
      div_eq_mul_inv, div_eq_mul_inv]
  have hnu_re : ∀ z : ℂ,
      (nu z).re = q * ((1 - z.re) * (1 - 1 / r₀) + z.re * (1 - 1 / r₁)) := by
    intro z
    have : nu z = (q : ℂ) * ((1 - z) * (((1 - 1 / r₀ : ℝ) : ℂ)) +
        z * (((1 - 1 / r₁ : ℝ) : ℂ))) := by
      simp only [nu]; push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.add_re, Complex.mul_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, mul_zero, sub_zero, sub_zero, Complex.sub_re, Complex.one_re]
  have hdiff : Differentiable ℂ F := by
    simp only [F, phase]
    fun_prop
  have hbdd : BddAbove ((norm ∘ F) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨∑ k ∈ s, ∑ l ∈ t,
      Real.exp (p * |Real.log ‖a k‖ - Real.log Nf| + |Real.log Nf|) *
        Real.exp (q * |Real.log ‖b l‖ - Real.log Ng| + |Real.log Ng|) * ‖I k l‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz0 : 0 ≤ z.re := hz.1
    have hz1 : z.re ≤ 1 := hz.2
    have hr₀_le1 : 1 / r₀ ≤ 1 := by rw [div_le_one hr₀0]; linarith
    have hr₁_le1 : 1 / r₁ ≤ 1 := by rw [div_le_one hr₁0]; linarith
    have hr₀_nn : 0 ≤ 1 / r₀ := by positivity
    have hr₁_nn : 0 ≤ 1 / r₁ := by positivity
    have hl : |(lam z).re| ≤ p := by
      have hmid0 : 0 ≤ (1 - z.re) / r₀ + z.re / r₁ := by
        have h1 : 0 ≤ (1 - z.re) / r₀ := div_nonneg (by linarith) hr₀0.le
        have h2 : 0 ≤ z.re / r₁ := div_nonneg hz0 hr₁0.le
        linarith
      have hmid1 : (1 - z.re) / r₀ + z.re / r₁ ≤ 1 := by
        have h1 : (1 - z.re) / r₀ ≤ 1 - z.re := div_le_self (by linarith) hr₀.le
        have h2 : z.re / r₁ ≤ z.re := div_le_self hz0 hr₁.le
        linarith
      rw [hlam_re, abs_of_nonneg (mul_nonneg hp0.le hmid0)]
      nlinarith
    have hn : |(nu z).re| ≤ q := by
      have hmid0 : 0 ≤ (1 - z.re) * (1 - 1 / r₀) + z.re * (1 - 1 / r₁) := by
        have h1 : 0 ≤ (1 - z.re) * (1 - 1 / r₀) := mul_nonneg (by linarith) (by linarith)
        have h2 : 0 ≤ z.re * (1 - 1 / r₁) := mul_nonneg hz0 (by linarith)
        linarith
      have hmid1 : (1 - z.re) * (1 - 1 / r₀) + z.re * (1 - 1 / r₁) ≤ 1 := by
        nlinarith
      rw [hnu_re, abs_of_nonneg (mul_nonneg hq0.le hmid0)]
      nlinarith
    simp only [Function.comp, F]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [norm_mul, norm_mul]
    gcongr
    · exact norm_phase_le _ _ _ hl
    · exact norm_phase_le _ _ _ hn
  have hline0 : ∀ z ∈ Complex.re ⁻¹' {(0 : ℝ)}, ‖F z‖ ≤ M₀ * Nf * Ng := by
    intro z hz
    have hz' : z.re = 0 := hz
    have hfz : eLpNorm (fz z) (ENNReal.ofReal r₀) μ = ENNReal.ofReal Nf :=
      eLpNorm_stepFun_phase hAm hAf hAd a hr₀0 hp0 (by rw [hlam_re, hz']; field_simp; ring) hNfp
    have hgz : eLpNorm (gz z) (ENNReal.ofReal r₀.conjExponent) μ = ENNReal.ofReal Ng :=
      eLpNorm_stepFun_phase hBm hBf hBd b hr₀'0 hq0 (by
        rw [hnu_re, hz', Real.conjExponent]
        have : r₀ - 1 ≠ 0 := by linarith
        field_simp
        ring) hNgp
    have hT := h₀ (fz z) (aestronglyMeasurable_stepFun hAm _)
    rw [hF, ← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm]
    refine (enorm_integral_mul_le hrr₀).trans ?_
    calc eLpNorm (T (fz z)) (ENNReal.ofReal r₀) μ *
          eLpNorm (gz z) (ENNReal.ofReal r₀.conjExponent) μ
        ≤ ENNReal.ofReal M₀ * ENNReal.ofReal Nf * ENNReal.ofReal Ng := by
          rw [hgz, ← hfz]; gcongr
      _ = ENNReal.ofReal (M₀ * Nf * Ng) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hM₀]
  have hline1 : ∀ z ∈ Complex.re ⁻¹' {(1 : ℝ)}, ‖F z‖ ≤ M₁ * Nf * Ng := by
    intro z hz
    have hz' : z.re = 1 := hz
    have hfz : eLpNorm (fz z) (ENNReal.ofReal r₁) μ = ENNReal.ofReal Nf :=
      eLpNorm_stepFun_phase hAm hAf hAd a hr₁0 hp0 (by rw [hlam_re, hz']; field_simp; ring) hNfp
    have hgz : eLpNorm (gz z) (ENNReal.ofReal r₁.conjExponent) μ = ENNReal.ofReal Ng :=
      eLpNorm_stepFun_phase hBm hBf hBd b hr₁'0 hq0 (by
        rw [hnu_re, hz', Real.conjExponent]
        have : r₁ - 1 ≠ 0 := by linarith
        field_simp
        ring) hNgp
    have hT := h₁ (fz z) (aestronglyMeasurable_stepFun hAm _)
    rw [hF, ← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm]
    refine (enorm_integral_mul_le hrr₁).trans ?_
    calc eLpNorm (T (fz z)) (ENNReal.ofReal r₁) μ *
          eLpNorm (gz z) (ENNReal.ofReal r₁.conjExponent) μ
        ≤ ENNReal.ofReal M₁ * ENNReal.ofReal Nf * ENNReal.ofReal Ng := by
          rw [hgz, ← hfz]; gcongr
      _ = ENNReal.ofReal (M₁ * Nf * Ng) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hM₁]
  have hθmem : (θ : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
    simp only [Complex.HadamardThreeLines.verticalClosedStrip, Set.mem_preimage, Complex.ofReal_re,
      Set.mem_Icc]
    exact ⟨hθ0.le, hθ1.le⟩
  have h3 := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' F hθmem
    hdiff.diffContOnCl hbdd hline0 hline1
  rw [Complex.ofReal_re] at h3
  have hlamθ : lam θ = 1 := by
    have : p * ((1 - θ) / r₀ + θ / r₁) = 1 := by rw [← hp]; field_simp
    simp only [lam]
    exact_mod_cast this
  have hnuθ : nu θ = 1 := by
    have hpq' := hpq.inv_add_inv_eq_one
    have : q * ((1 - θ) * (1 - 1 / r₀) + θ * (1 - 1 / r₁)) = 1 := by
      have e1 : (1 - θ) * (1 - 1 / r₀) + θ * (1 - 1 / r₁) = 1 - 1 / p := by
        rw [hp]; ring
      have e2 : 1 - 1 / p = q⁻¹ := by rw [one_div]; linarith [hpq']
      rw [e1, e2, mul_inv_cancel₀ hq0.ne']
    simp only [nu]
    exact_mod_cast this
  have hfθ : fz θ = f := by
    simp only [fz, hlamθ, phase_one]; rfl
  have hgθ : gz θ = g := by
    simp only [gz, hnuθ, phase_one]; rfl
  rw [hF, hfθ, hgθ] at h3
  refine h3.trans (le_of_eq ?_)
  have hX : 0 < Nf * Ng := mul_pos hNfp hNgp
  rw [mul_assoc M₀, mul_assoc M₁, Real.mul_rpow hM₀ hX.le, Real.mul_rpow hM₁ hX.le]
  have : (Nf * Ng) ^ (1 - θ) * (Nf * Ng) ^ θ = Nf * Ng := by
    rw [← Real.rpow_add hX]; simp
  calc M₀ ^ (1 - θ) * (Nf * Ng) ^ (1 - θ) * (M₁ ^ θ * (Nf * Ng) ^ θ)
      = M₀ ^ (1 - θ) * M₁ ^ θ * ((Nf * Ng) ^ (1 - θ) * (Nf * Ng) ^ θ) := by ring
    _ = M₀ ^ (1 - θ) * M₁ ^ θ * Nf * Ng := by rw [this]; ring

end MathlibExt.Analysis.FunctionalAnalysis.RieszThorinGeneral
