/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.FractalUncertaintyPoissonBounds

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Higher-dimensional plurisubharmonic Beurling–Malliavin theorem (`PSH-BM`)

This module proves Proposition 2.2 (`PSH-BM`) of A. Cohen, *Fractal uncertainty in higher
dimensions*, Ann. of Math. 202(1) (2025), 265–307 (following Cohen §§3–4 and S. Dyatlov's
expository note §§4–5) in arbitrary dimension `d ≥ 1`:

Given any compactly supported Kohn–Nirenberg Beurling–Malliavin weight `ω : ℝᵈ → ℝ≤0` satisfying
`IsBMWeight C_reg C_gr ω` (`C_reg, C_gr > 0`), there exists a continuous plurisubharmonic function
`u : ℂᵈ → ℝ` such that:
1. `u(x) ≤ ω(x)` for all `x ∈ ℝᵈ` and `u(x) = 0` for `‖x‖ ≤ 2`,
2. `u ∘ ofRealVec` is `(C_d · C_reg)`-Lipschitz on `ℝᵈ`,
3. `u(x) ≤ u(x + i y) ≤ u(x) + C_d · (C_reg + C_gr) · ‖y‖` for all `x, y ∈ ℝᵈ`,

where `C_d > 0` depends **only** on the dimension `d` (independent of `C_reg`, `C_gr`, `ω`, and
`supp ω`).

Main components:
1. **Smooth telescoping radial partition of unity** (`radCutoff`, `dyadicPart₀`, `dyadicPart`).
2. **Globally smooth regularized norm, unit projection, and radial bump** (`regNorm`,
   `unitProjReg`, `chiRad`) built from `Real.smoothTransition`, with `∫_ℝ chiRad(s u) / s² ds = 1`.
3. **Parametric radial integral (`radialInt`)** and exact `iteratedFDeriv` commutation bounds.
4. **Dyadic radial equalization (`ω̃_k = ω_k - ψ_k`)** for `d ≥ 2`, spherical identity, off-origin
   FTC shift bound, and the unified `PSH-BM` theorem (`exists_psh_bm`) in all `d ≥ 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Fourier.FractalUncertaintyPSHBM

open MeasureTheory Metric Real Set Topology Filter
open MathlibExt.Analysis.Complex.Plurisubharmonic
open MathlibExt.Analysis.Fourier.FractalUncertaintyExactPSH
open MathlibExt.Analysis.Fourier.FractalUncertaintyWeight
open MathlibExt.Analysis.Fourier.FractalUncertaintyPoissonBounds

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)
local notation "ℂᵈ" => EuclideanSpace ℂ (Fin d)

/-! ### 1. Smooth telescoping radial partition of unity -/

private lemma contDiff_norm_sq : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝᵈ ↦ ‖y‖ ^ 2) := by
  have heq : (fun y : ℝᵈ ↦ ‖y‖ ^ 2) = fun y : ℝᵈ ↦ ∑ i : Fin d, (EuclideanSpace.proj i y) ^ 2 := by
    ext y
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]
  rw [heq]
  exact ContDiff.sum fun i _ ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff (n := (⊤ : ℕ∞))).pow 2

/-- Smooth radial cutoff equal to `1` on `‖y‖ ≤ 1`, `0` on `‖y‖ ≥ 2`, and antitone in `‖y‖`. -/
noncomputable def radCutoff (y : ℝᵈ) : ℝ :=
  1 - Real.smoothTransition ((‖y‖ ^ 2 - 1) / 3)

lemma contDiff_radCutoff : ContDiff ℝ (⊤ : ℕ∞) (radCutoff (d := d)) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_norm_sq.sub contDiff_const).div_const 3))

lemma radCutoff_nonneg (y : ℝᵈ) : 0 ≤ radCutoff y :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

lemma radCutoff_le_one (y : ℝᵈ) : radCutoff y ≤ 1 := by
  unfold radCutoff; linarith [Real.smoothTransition.nonneg ((‖y‖ ^ 2 - 1) / 3)]

lemma radCutoff_eq_one_of_norm_le {y : ℝᵈ} (hy : ‖y‖ ≤ 1) : radCutoff y = 1 := by
  unfold radCutoff
  have hle : (‖y‖ ^ 2 - 1) / 3 ≤ 0 := by nlinarith [norm_nonneg y]
  rw [Real.smoothTransition.zero_of_nonpos hle, sub_zero]

lemma radCutoff_eq_zero_of_norm_ge {y : ℝᵈ} (hy : 2 ≤ ‖y‖) : radCutoff y = 0 := by
  unfold radCutoff
  have hge : 1 ≤ (‖y‖ ^ 2 - 1) / 3 := by nlinarith [norm_nonneg y]
  rw [Real.smoothTransition.one_of_one_le hge, sub_self]

lemma radCutoff_antitone {y₁ y₂ : ℝᵈ} (h : ‖y₁‖ ≤ ‖y₂‖) : radCutoff y₂ ≤ radCutoff y₁ := by
  unfold radCutoff
  have hle : (‖y₁‖ ^ 2 - 1) / 3 ≤ (‖y₂‖ ^ 2 - 1) / 3 := by
    have hsq : ‖y₁‖ ^ 2 ≤ ‖y₂‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg y₁) h 2
    linarith
  linarith [Real.smoothTransition.monotone hle]

/-- Base dyadic annulus function `η₀(y) = radCutoff(y) - radCutoff(2 y)`, supported in
`{1/2 ≤ ‖y‖ ≤ 2}`. -/
noncomputable def dyadicPart₀ (y : ℝᵈ) : ℝ :=
  radCutoff y - radCutoff ((2 : ℝ) • y)

/-- Dyadic partition-of-unity piece `η_k(x) = η₀(2^{-k} x)`. -/
noncomputable def dyadicPart (k : ℕ) (x : ℝᵈ) : ℝ :=
  dyadicPart₀ (((2 : ℝ) ^ k)⁻¹ • x)

lemma contDiff_dyadicPart₀ : ContDiff ℝ (⊤ : ℕ∞) (dyadicPart₀ (d := d)) :=
  contDiff_radCutoff.sub (contDiff_radCutoff.comp (contDiff_id.const_smul (2 : ℝ)))

lemma contDiff_dyadicPart (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (dyadicPart (d := d) k) :=
  contDiff_dyadicPart₀.comp (contDiff_id.const_smul ((2 : ℝ) ^ k)⁻¹)

lemma dyadicPart₀_nonneg (y : ℝᵈ) : 0 ≤ dyadicPart₀ y := by
  unfold dyadicPart₀
  have hle : ‖y‖ ≤ ‖(2 : ℝ) • y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [norm_nonneg y]
  exact sub_nonneg.mpr (radCutoff_antitone hle)

lemma dyadicPart₀_le_one (y : ℝᵈ) : dyadicPart₀ y ≤ 1 := by
  unfold dyadicPart₀
  linarith [radCutoff_le_one y, radCutoff_nonneg ((2 : ℝ) • y)]

lemma dyadicPart_nonneg (k : ℕ) (x : ℝᵈ) : 0 ≤ dyadicPart k x :=
  dyadicPart₀_nonneg _

lemma dyadicPart_le_one (k : ℕ) (x : ℝᵈ) : dyadicPart k x ≤ 1 :=
  dyadicPart₀_le_one _

lemma dyadicPart₀_eq_zero_of_norm_le {y : ℝᵈ} (hy : ‖y‖ ≤ 1 / 2) : dyadicPart₀ y = 0 := by
  unfold dyadicPart₀
  have h1 : radCutoff y = 1 := radCutoff_eq_one_of_norm_le (by linarith)
  have h2 : radCutoff ((2 : ℝ) • y) = 1 := radCutoff_eq_one_of_norm_le (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
  rw [h1, h2, sub_self]

lemma dyadicPart₀_eq_zero_of_norm_ge {y : ℝᵈ} (hy : 2 ≤ ‖y‖) : dyadicPart₀ y = 0 := by
  unfold dyadicPart₀
  have h1 : radCutoff y = 0 := radCutoff_eq_zero_of_norm_ge hy
  have h2 : radCutoff ((2 : ℝ) • y) = 0 := radCutoff_eq_zero_of_norm_ge (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
  rw [h1, h2, sub_self]

lemma dyadicPart_eq_zero_of_norm_le {k : ℕ} (hk : 1 ≤ k) {x : ℝᵈ}
    (hx : ‖x‖ ≤ (2 : ℝ) ^ (k - 1)) : dyadicPart k x = 0 := by
  refine dyadicPart₀_eq_zero_of_norm_le ?_
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
  have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    have hk' : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk', pow_succ]
    ring
  rw [hpow, inv_mul_le_iff₀ (by positivity)]
  linarith

lemma dyadicPart_eq_zero_of_norm_ge (k : ℕ) {x : ℝᵈ} (hx : (2 : ℝ) ^ (k + 1) ≤ ‖x‖) :
    dyadicPart k x = 0 := by
  refine dyadicPart₀_eq_zero_of_norm_ge ?_
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
  rw [le_inv_mul_iff₀ (by positivity)]
  have hpow : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := pow_succ (2 : ℝ) k
  linarith

lemma sum_dyadicPart_eq_sub (K : ℕ) (x : ℝᵈ) :
    ∑ k ∈ Finset.Icc 1 K, dyadicPart k x = radCutoff (((2 : ℝ) ^ K)⁻¹ • x) - radCutoff x := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hsplit : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : K + 1 ∉ Finset.Icc 1 K := by simp
    rw [hsplit, Finset.sum_insert hnot, ih]
    simp only [dyadicPart, dyadicPart₀]
    have hsmul : (2 : ℝ) • (((2 : ℝ) ^ (K + 1))⁻¹ • x) = ((2 : ℝ) ^ K)⁻¹ • x := by
      rw [smul_smul]
      congr 1
      rw [pow_succ]
      have hne : (2 : ℝ) ^ K ≠ 0 := by positivity
      field_simp [hne]
    rw [hsmul]
    ring

lemma sum_dyadicPart_eq_one {K : ℕ} {x : ℝᵈ} (hlo : 2 ≤ ‖x‖) (hhi : ‖x‖ ≤ (2 : ℝ) ^ K) :
    ∑ k ∈ Finset.Icc 1 K, dyadicPart k x = 1 := by
  rw [sum_dyadicPart_eq_sub, radCutoff_eq_zero_of_norm_ge hlo, sub_zero]
  refine radCutoff_eq_one_of_norm_le ?_
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)]
  rw [inv_mul_le_iff₀ (by positivity), mul_one]
  exact hhi

/-! ### 2. Globally smooth regularized norm, unit projection, and normalized radial bump -/

/-- Smooth positive regularization of `‖y‖²`, equal to `‖y‖²` for `‖y‖ ≥ 1` and `≤ 1` for
`‖y‖ ≤ 1`. -/
noncomputable def regNormSq (y : ℝᵈ) : ℝ :=
  ‖y‖ ^ 2 + (1 / 4 : ℝ) * Real.smoothTransition (1 - 2 * ‖y‖ ^ 2)

lemma contDiff_regNormSq : ContDiff ℝ (⊤ : ℕ∞) (regNormSq (d := d)) :=
  contDiff_norm_sq.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul contDiff_norm_sq))))

lemma regNormSq_pos (y : ℝᵈ) : 0 < regNormSq y := by
  unfold regNormSq
  by_cases h : ‖y‖ ^ 2 < 1 / 2
  · have hpos : 0 < Real.smoothTransition (1 - 2 * ‖y‖ ^ 2) :=
      Real.smoothTransition.pos_of_pos (by linarith)
    nlinarith [sq_nonneg ‖y‖]
  · push Not at h
    have hnn := Real.smoothTransition.nonneg (1 - 2 * ‖y‖ ^ 2)
    linarith

lemma regNormSq_eq_norm_sq {y : ℝᵈ} (hy : 1 ≤ ‖y‖) : regNormSq y = ‖y‖ ^ 2 := by
  unfold regNormSq
  have hle : 1 - 2 * ‖y‖ ^ 2 ≤ 0 := by nlinarith
  rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero, add_zero]

lemma regNormSq_le_one {y : ℝᵈ} (hy : ‖y‖ ≤ 1) : regNormSq y ≤ 1 := by
  unfold regNormSq
  by_cases h : ‖y‖ ^ 2 ≤ 1 / 2
  · linarith [Real.smoothTransition.le_one (1 - 2 * ‖y‖ ^ 2)]
  · push Not at h
    have hle : 1 - 2 * ‖y‖ ^ 2 ≤ 0 := by linarith
    rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero, add_zero]
    nlinarith [norm_nonneg y]

/-- Globally smooth regularized norm `regNorm y = √(regNormSq y)` on `ℝᵈ`. -/
noncomputable def regNorm (y : ℝᵈ) : ℝ :=
  Real.sqrt (regNormSq y)

lemma regNorm_pos (y : ℝᵈ) : 0 < regNorm y :=
  Real.sqrt_pos.mpr (regNormSq_pos y)

lemma contDiff_regNorm : ContDiff ℝ (⊤ : ℕ∞) (regNorm (d := d)) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  exact (Real.contDiffAt_sqrt (regNormSq_pos y).ne').comp y contDiff_regNormSq.contDiffAt

lemma regNorm_eq_norm {y : ℝᵈ} (hy : 1 ≤ ‖y‖) : regNorm y = ‖y‖ := by
  rw [regNorm, regNormSq_eq_norm_sq hy, Real.sqrt_sq (norm_nonneg y)]

lemma regNorm_le_one {y : ℝᵈ} (hy : ‖y‖ ≤ 1) : regNorm y ≤ 1 := by
  rw [regNorm, ← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (regNormSq_le_one hy)

/-- Globally smooth regularized unit projection `y ↦ (regNorm y)⁻¹ • y`, agreeing with
`‖y‖⁻¹ • y` for `‖y‖ ≥ 1`. -/
noncomputable def unitProjReg (y : ℝᵈ) : ℝᵈ :=
  (regNorm y)⁻¹ • y

lemma contDiff_unitProjReg : ContDiff ℝ (⊤ : ℕ∞) (unitProjReg (d := d)) :=
  (contDiff_regNorm.inv fun y ↦ (regNorm_pos y).ne').smul contDiff_id

lemma unitProjReg_eq_smul {y : ℝᵈ} (hy : 1 ≤ ‖y‖) : unitProjReg y = ‖y‖⁻¹ • y := by
  rw [unitProjReg, regNorm_eq_norm hy]

/-- Unnormalized smooth bump on `(1, 2)`, equal to `1` on `[5/4, 7/4]`. -/
noncomputable def chiRaw (t : ℝ) : ℝ :=
  Real.smoothTransition (4 * (t - 1)) * (1 - Real.smoothTransition (4 * (t - 7 / 4)))

lemma contDiff_chiRaw : ContDiff ℝ (⊤ : ℕ∞) chiRaw :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))))

lemma chiRaw_nonneg (t : ℝ) : 0 ≤ chiRaw t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (Real.smoothTransition.le_one _))

lemma chiRaw_eq_zero_of_le_one {t : ℝ} (ht : t ≤ 1) : chiRaw t = 0 := by
  unfold chiRaw
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

lemma chiRaw_eq_zero_of_two_le {t : ℝ} (ht : 2 ≤ t) : chiRaw t = 0 := by
  unfold chiRaw
  rw [Real.smoothTransition.one_of_one_le (x := 4 * (t - 7 / 4)) (by linarith), sub_self, mul_zero]

lemma chiRaw_eq_one_of_mem {t : ℝ} (h1 : 5 / 4 ≤ t) (h2 : t ≤ 7 / 4) : chiRaw t = 1 := by
  unfold chiRaw
  rw [Real.smoothTransition.one_of_one_le (x := 4 * (t - 1)) (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, mul_one]

/-- Positive normalization constant `∫_1^2 chiRaw(t) / t² dt`. -/
noncomputable def chiNormConst : ℝ :=
  ∫ t in (1 : ℝ)..2, chiRaw t / t ^ 2

lemma chiNormConst_pos : 0 < chiNormConst := by
  have hcont : ContinuousOn (fun t : ℝ ↦ chiRaw t / t ^ 2) (Icc 1 2) :=
    contDiff_chiRaw.continuous.continuousOn.div (continuous_pow 2).continuousOn fun t ht ↦
      pow_ne_zero 2 (by linarith [ht.1])
  have h1 : (∫ t in (5 / 4 : ℝ)..(7 / 4 : ℝ), chiRaw t / t ^ 2) ≤ chiNormConst := by
    rw [chiNormConst, intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num)]
    refine MeasureTheory.setIntegral_mono_set
      (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (Eventually.of_forall fun t ↦ div_nonneg (chiRaw_nonneg t) (sq_nonneg t)) ?_
    exact Eventually.of_forall fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h2 : (1 / 8 : ℝ) ≤ ∫ t in (5 / 4 : ℝ)..(7 / 4 : ℝ), chiRaw t / t ^ 2 := by
    have hlow : (1 / 8 : ℝ) = ∫ _t in (5 / 4 : ℝ)..(7 / 4 : ℝ), (1 / 4 : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
    rw [hlow]
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      ((hcont.mono (by
        rw [Set.uIcc_of_le (by norm_num)]
        intro t ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)).intervalIntegrable)
      fun t ht ↦ ?_
    rw [chiRaw_eq_one_of_mem ht.1 ht.2]
    rw [div_le_div_iff₀ (by norm_num) (pow_pos (by linarith [ht.1]) 2)]
    nlinarith [ht.1, ht.2]
  linarith

/-- Normalized smooth 1D bump supported in `(1, 2)` with `∫_1^2 chiBump₀(t) / t² dt = 1 / 2`. -/
noncomputable def chiBump₀ (t : ℝ) : ℝ :=
  (2 * chiNormConst)⁻¹ * chiRaw t

lemma contDiff_chiBump₀ : ContDiff ℝ (⊤ : ℕ∞) chiBump₀ :=
  contDiff_const.mul contDiff_chiRaw

lemma chiBump₀_nonneg (t : ℝ) : 0 ≤ chiBump₀ t :=
  mul_nonneg (inv_nonneg.mpr (by linarith [chiNormConst_pos])) (chiRaw_nonneg t)

lemma chiBump₀_eq_zero_of_le_one {t : ℝ} (ht : t ≤ 1) : chiBump₀ t = 0 := by
  simp [chiBump₀, chiRaw_eq_zero_of_le_one ht]

lemma chiBump₀_eq_zero_of_two_le {t : ℝ} (ht : 2 ≤ t) : chiBump₀ t = 0 := by
  simp [chiBump₀, chiRaw_eq_zero_of_two_le ht]

lemma integral_chiBump₀_div_sq : (∫ t in (1 : ℝ)..2, chiBump₀ t / t ^ 2) = 1 / 2 := by
  simp only [chiBump₀, mul_div_assoc]
  rw [intervalIntegral.integral_const_mul]
  change (2 * chiNormConst)⁻¹ * chiNormConst = 1 / 2
  have hc_ne : chiNormConst ≠ 0 := chiNormConst_pos.ne'
  field_simp [hc_ne]

/-- Globally smooth radial bump `chiRad y = chiBump₀ (regNorm y)` supported in `{1 < ‖y‖ < 2}`
with `∫_ℝ chiRad(s u) / s² ds = 1` for every unit vector `u ∈ ℝᵈ`. -/
noncomputable def chiRad (y : ℝᵈ) : ℝ :=
  chiBump₀ (regNorm y)

lemma contDiff_chiRad : ContDiff ℝ (⊤ : ℕ∞) (chiRad (d := d)) :=
  contDiff_chiBump₀.comp contDiff_regNorm

lemma chiRad_nonneg (y : ℝᵈ) : 0 ≤ chiRad y :=
  chiBump₀_nonneg _

lemma chiRad_eq_zero_of_norm_le {y : ℝᵈ} (hy : ‖y‖ ≤ 1) : chiRad y = 0 :=
  chiBump₀_eq_zero_of_le_one (regNorm_le_one hy)

lemma chiRad_eq_zero_of_norm_ge {y : ℝᵈ} (hy : 2 ≤ ‖y‖) : chiRad y = 0 := by
  rw [chiRad, regNorm_eq_norm (by linarith)]
  exact chiBump₀_eq_zero_of_two_le hy

lemma integral_chiRad_div_sq {u : ℝᵈ} (hu : ‖u‖ = 1) :
    (∫ s : ℝ, chiRad (s • u) / s ^ 2) = 1 := by
  have hcont : Continuous (fun s : ℝ ↦ chiRad (s • u) / s ^ 2) := by
    rw [continuous_iff_continuousAt]
    intro s
    by_cases hs : s = 0
    · subst hs
      have hev : (fun t : ℝ ↦ chiRad (t • u) / t ^ 2) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
        filter_upwards
          [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1))] with t ht
        rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
        have hnorm : ‖t • u‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, hu, mul_one]; exact ht.le
        rw [chiRad_eq_zero_of_norm_le hnorm, zero_div]
      exact continuousAt_const.congr hev.symm
    · let L : ℝ →L[ℝ] ℝᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) u
      exact ((contDiff_chiRad.continuous.comp L.continuous).continuousOn.div
        (continuous_pow 2).continuousOn fun t ht ↦ pow_ne_zero 2 ht).continuousAt
        (isOpen_ne.mem_nhds hs)
  have hfull : (∫ s : ℝ, chiRad (s • u) / s ^ 2) = ∫ s in (-2 : ℝ)..2, chiRad (s • u) / s ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
    symm
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
    have hnorm : 2 ≤ ‖s • u‖ := by
      rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
      rcases hs with hle | hgt
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [chiRad_eq_zero_of_norm_ge hnorm, zero_div]
  rw [hfull]
  have h1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable (-2) (-1)) (hcont.intervalIntegrable (-1) 2)).symm
  have h2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable (-1) 1) (hcont.intervalIntegrable 1 2)).symm
  have hmid : (∫ s in (-1 : ℝ)..1, chiRad (s • u) / s ^ 2) = 0 := by
    have hcongr : (∫ s in (-1 : ℝ)..1, chiRad (s • u) / s ^ 2) = ∫ _s in (-1 : ℝ)..1, (0 : ℝ) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
        have hnorm : ‖s • u‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, hu, mul_one]; exact abs_le.mpr hs
        rw [chiRad_eq_zero_of_norm_le hnorm, zero_div]
    rw [hcongr, intervalIntegral.integral_zero]
  have hpos : (∫ s in (1 : ℝ)..2, chiRad (s • u) / s ^ 2) = 1 / 2 := by
    have hcongr : (∫ s in (1 : ℝ)..2, chiRad (s • u) / s ^ 2) =
        ∫ s in (1 : ℝ)..2, chiBump₀ s / s ^ 2 :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hs
        have hnorm : ‖s • u‖ = s := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hs.1]), hu, mul_one]
        rw [chiRad, regNorm_eq_norm (by rw [hnorm]; exact hs.1), hnorm]
    rw [hcongr, integral_chiBump₀_div_sq]
  have hneg : (∫ s in (-2 : ℝ)..(-1 : ℝ), chiRad (s • u) / s ^ 2) = 1 / 2 := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (1 : ℝ)) (b := 2)
      (f := fun s : ℝ ↦ chiRad (s • u) / s ^ 2)
    rw [← hcomp]
    have hcongr : (∫ s in (1 : ℝ)..2, chiRad ((-s) • u) / (-s) ^ 2) =
        ∫ s in (1 : ℝ)..2, chiBump₀ s / s ^ 2 :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hs
        have hnorm : ‖(-s) • u‖ = s := by
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith [hs.1]), hu, mul_one]
        rw [chiRad, regNorm_eq_norm (by rw [hnorm]; exact hs.1), hnorm, neg_sq]
    rw [hcongr, integral_chiBump₀_div_sq]
  rw [h1, h2, hmid, zero_add, hpos, hneg]
  norm_num

/-! ### 3. Parametric radial integral and `iteratedFDeriv` commutation -/

/-- Parametric radial integral of a shell function `g` supported in `{1/2 ≤ ‖y‖ ≤ 2}`. -/
noncomputable def radialInt (g : ℝᵈ → ℝ) (u : ℝᵈ) : ℝ :=
  (∫ t in (-2 : ℝ)..(-1 / 2 : ℝ), g (t • u) / t ^ 2) +
    (∫ t in (1 / 2 : ℝ)..2, g (t • u) / t ^ 2)

lemma contDiff_intervalIntegral_smul_div_sq {g : ℝᵈ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {a b : ℝ} {V : Set ℝ} (_hV : IsOpen V) (hV0 : ∀ t ∈ V, t ≠ 0) (hIcc : uIcc a b ⊆ V) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝᵈ ↦ ∫ t in a..b, g (t • u) / t ^ 2) := by
  rw [← contDiffOn_univ]
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry fun (u : ℝᵈ) (t : ℝ) ↦ g (t • u) / t ^ 2)
      (Set.univ ×ˢ uIcc a b) := by
    have hnum : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝᵈ × ℝ ↦ g (p.2 • p.1)) (Set.univ ×ˢ uIcc a b) :=
      (hg.comp (contDiff_snd.smul contDiff_fst)).contDiffOn
    have hden : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝᵈ × ℝ ↦ p.2 ^ 2) (Set.univ ×ˢ uIcc a b) :=
      (contDiff_snd.pow 2).contDiffOn
    exact hnum.div hden fun p hp ↦ pow_ne_zero 2 (hV0 p.2 (hIcc hp.2))
  exact hF.parametric_intervalIntegral isOpen_univ

lemma contDiff_radialInt {g : ℝᵈ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (radialInt g) := by
  have hneg : uIcc (-2 : ℝ) (-1 / 2 : ℝ) ⊆ Iio (0 : ℝ) := by
    rw [Set.uIcc_of_le (by norm_num)]
    intro t ht; simp only [mem_Iio]; linarith [ht.2]
  have hpos : uIcc (1 / 2 : ℝ) (2 : ℝ) ⊆ Ioi (0 : ℝ) := by
    rw [Set.uIcc_of_le (by norm_num)]
    intro t ht; simp only [mem_Ioi]; linarith [ht.1]
  exact (contDiff_intervalIntegral_smul_div_sq hg isOpen_Iio (fun t ht ↦ ne_of_lt ht) hneg).add
    (contDiff_intervalIntegral_smul_div_sq hg isOpen_Ioi (fun t ht ↦ ne_of_gt ht) hpos)

lemma iteratedFDeriv_intervalIntegral_smul_div_sq {g : ℝᵈ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {a b : ℝ} {V : Set ℝ} (_hV : IsOpen V) (hV0 : ∀ t ∈ V, t ≠ 0) (hIcc : uIcc a b ⊆ V) :
    ∀ (n : ℕ) (u : ℝᵈ),
      iteratedFDeriv ℝ n (fun u' : ℝᵈ ↦ ∫ t in a..b, g (t • u') / t ^ 2) u =
        ∫ t in a..b, (t ^ n / t ^ 2) • iteratedFDeriv ℝ n g (t • u) := by
  intro n
  induction n with
  | zero =>
    intro u
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    let e0 := (continuousMultilinearCurryFin0 ℝ ℝᵈ ℝ).symm.toLinearIsometry
    have hcomm := e0.intervalIntegral_comp_comm (a := a) (b := b) (μ := volume)
      (fun t : ℝ ↦ g (t • u) / t ^ 2)
    change e0 (∫ t in a..b, g (t • u) / t ^ 2) = _
    rw [← hcomm]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ext m
    simp [e0, iteratedFDeriv_zero_apply, div_eq_mul_inv, mul_comm]
  | succ n ih =>
    intro u
    have hfun : iteratedFDeriv ℝ n (fun u' : ℝᵈ ↦ ∫ t in a..b, g (t • u') / t ^ 2) =
        fun u' : ℝᵈ ↦ ∫ t in a..b, (t ^ n / t ^ 2) • iteratedFDeriv ℝ n g (t • u') :=
      funext ih
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hfun]
    let H : ℝᵈ → ℝ → (ℝᵈ [×n]→L[ℝ] ℝ) := fun u' t ↦ (t ^ n / t ^ 2) • iteratedFDeriv ℝ n g (t • u')
    have hH_c1 : ContDiffOn ℝ 1 (Function.uncurry H) (Set.univ ×ˢ uIcc a b) := by
      have hcoef : ContDiffOn ℝ 1 (fun p : ℝᵈ × ℝ ↦ p.2 ^ n / p.2 ^ 2) (Set.univ ×ˢ uIcc a b) :=
        (contDiff_snd.pow n).contDiffOn.div (contDiff_snd.pow 2).contDiffOn
          fun p hp ↦ pow_ne_zero 2 (hV0 p.2 (hIcc hp.2))
      have hder : ContDiff ℝ 1 (iteratedFDeriv ℝ n g) :=
        hg.iteratedFDeriv_right (m := 1) (by simp)
      have hcomp : ContDiffOn ℝ 1 (fun p : ℝᵈ × ℝ ↦ iteratedFDeriv ℝ n g (p.2 • p.1))
          (Set.univ ×ˢ uIcc a b) :=
        (hder.comp (contDiff_snd.smul contDiff_fst : ContDiff ℝ 1 _)).contDiffOn
      exact hcoef.smul hcomp
    have hfd := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (x₀ := u)
      univ_mem hH_c1).fderiv
    change (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ ℝᵈ) ℝ).symm
      (fderiv ℝ (fun u' : ℝᵈ ↦ ∫ t in a..b, H u' t) u) = _
    rw [hfd]
    let fL := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ ℝᵈ) ℝ).symm
    let eL : @LinearIsometry ℝ ℝ _ _ (RingHom.id ℝ)
        (ℝᵈ →L[ℝ] (ℝᵈ [×n]→L[ℝ] ℝ)) (ℝᵈ [×n + 1]→L[ℝ] ℝ)
        NormedAddCommGroup.toSeminormedAddCommGroup
        NormedAddCommGroup.toSeminormedAddCommGroup
        NormedSpace.toModule NormedSpace.toModule :=
      { toFun := fL
        map_add' := fL.map_add
        map_smul' := fL.map_smul
        norm_map' := fL.norm_map }
    have hpt_fd : ∀ t ∈ uIcc a b,
        fderiv ℝ (fun u' : ℝᵈ ↦ H u' t) u =
          (t ^ (n + 1) / t ^ 2) •
            continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ ℝᵈ) ℝ
              (iteratedFDeriv ℝ (n + 1) g (t • u)) := by
      intro t _
      have hg_diff : DifferentiableAt ℝ (iteratedFDeriv ℝ n g) (t • u) :=
        ((hg.iteratedFDeriv_right (m := 1) (by simp)).differentiable one_ne_zero).differentiableAt
      have hcomp_diff : DifferentiableAt ℝ (fun u' : ℝᵈ ↦ iteratedFDeriv ℝ n g (t • u')) u :=
        hg_diff.comp u (differentiableAt_id.const_smul t)
      change fderiv ℝ ((t ^ n / t ^ 2) • fun u' : ℝᵈ ↦ iteratedFDeriv ℝ n g (t • u')) u = _
      rw [fderiv_const_smul hcomp_diff, fderiv_comp_smul t (f := iteratedFDeriv ℝ n g),
        fderiv_iteratedFDeriv, Function.comp_apply, smul_smul]
      congr 1
      rw [pow_succ]
      ring
    have hcomm := eL.intervalIntegral_comp_comm (a := a) (b := b) (μ := volume)
      (fun t : ℝ ↦ fderiv ℝ (fun u' : ℝᵈ ↦ H u' t) u)
    change eL (∫ t in a..b, fderiv ℝ (fun u' : ℝᵈ ↦ H u' t) u) = _
    rw [← hcomm]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [hpt_fd t ht]
    change fL ((t ^ (n + 1) / t ^ 2) •
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ ℝᵈ) ℝ
        (iteratedFDeriv ℝ (n + 1) g (t • u))) = _
    simp [fL]

lemma norm_iteratedFDeriv_radialInt_le {g : ℝᵈ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {n : ℕ} (hn : n ≤ 3) {M : ℝ} (_hM : 0 ≤ M)
    (hg_bd : ∀ y : ℝᵈ, ‖iteratedFDeriv ℝ n g y‖ ≤ M) (u : ℝᵈ) :
    ‖iteratedFDeriv ℝ n (radialInt g) u‖ ≤ 12 * M := by
  have hneg_Icc : uIcc (-2 : ℝ) (-1 / 2 : ℝ) ⊆ Iio (0 : ℝ) := by
    rw [Set.uIcc_of_le (by norm_num)]; intro t ht; simp only [mem_Iio]; linarith [ht.2]
  have hpos_Icc : uIcc (1 / 2 : ℝ) (2 : ℝ) ⊆ Ioi (0 : ℝ) := by
    rw [Set.uIcc_of_le (by norm_num)]; intro t ht; simp only [mem_Ioi]; linarith [ht.1]
  have hc1 := contDiff_intervalIntegral_smul_div_sq hg isOpen_Iio (fun t ht ↦ ne_of_lt ht) hneg_Icc
  have hc2 := contDiff_intervalIntegral_smul_div_sq hg isOpen_Ioi (fun t ht ↦ ne_of_gt ht) hpos_Icc
  have hadd : iteratedFDeriv ℝ n (radialInt g) u =
      iteratedFDeriv ℝ n (fun u' : ℝᵈ ↦ ∫ t in (-2 : ℝ)..(-1 / 2 : ℝ), g (t • u') / t ^ 2) u +
      iteratedFDeriv ℝ n (fun u' : ℝᵈ ↦ ∫ t in (1 / 2 : ℝ)..2, g (t • u') / t ^ 2) u := by
    change iteratedFDeriv ℝ n
      ((fun u' : ℝᵈ ↦ ∫ t in (-2 : ℝ)..(-1 / 2 : ℝ), g (t • u') / t ^ 2) +
       (fun u' : ℝᵈ ↦ ∫ t in (1 / 2 : ℝ)..2, g (t • u') / t ^ 2)) u = _
    exact iteratedFDeriv_add_apply (hc1.contDiffAt.of_le (by simp)) (hc2.contDiffAt.of_le (by simp))
  have hpiece : ∀ {a b : ℝ} {V : Set ℝ}, IsOpen V → (∀ t ∈ V, t ≠ 0) → uIcc a b ⊆ V →
      (∀ t ∈ uIcc a b, 1 / 2 ≤ |t| ∧ |t| ≤ 2) → |b - a| = 3 / 2 →
      ‖iteratedFDeriv ℝ n (fun u' : ℝᵈ ↦ ∫ t in a..b, g (t • u') / t ^ 2) u‖ ≤ 6 * M := by
    intro a b V hV hV0 hIcc hrange hlen
    rw [iteratedFDeriv_intervalIntegral_smul_div_sq hg hV hV0 hIcc n u]
    have hle : ‖∫ t in a..b, (t ^ n / t ^ 2) • iteratedFDeriv ℝ n g (t • u)‖ ≤
        (4 * M) * |b - a| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
      have ht_icc : t ∈ uIcc a b := Set.uIoc_subset_uIcc ht
      obtain ⟨hlo, hhi⟩ := hrange t ht_icc
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_pow]
      have hcoef : |t| ^ n / |t| ^ 2 ≤ 4 := by
        have hpos : 0 < |t| := by linarith
        rw [div_le_iff₀ (pow_pos hpos 2)]
        interval_cases n
        · nlinarith
        · nlinarith
        · nlinarith
        · nlinarith
      exact mul_le_mul hcoef (hg_bd _) (norm_nonneg _) (by norm_num)
    rw [hlen] at hle
    linarith
  have h1 := hpiece isOpen_Iio (fun t ht ↦ ne_of_lt ht) hneg_Icc (fun t ht ↦ by
    rw [Set.uIcc_of_le (by norm_num)] at ht
    rw [abs_of_neg (by linarith [ht.2])]; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (by norm_num)
  have h2 := hpiece isOpen_Ioi (fun t ht ↦ ne_of_gt ht) hpos_Icc (fun t ht ↦ by
    rw [Set.uIcc_of_le (by norm_num)] at ht
    rw [abs_of_pos (by linarith [ht.1])]; exact ⟨ht.1, ht.2⟩) (by norm_num)
  rw [hadd]
  exact (norm_add_le _ _).trans (by linarith)

lemma radialInt_eq_full_integral {g : ℝᵈ → ℝ} (hg : Continuous g)
    (hlo : ∀ y : ℝᵈ, ‖y‖ ≤ 1 / 2 → g y = 0) (hhi : ∀ y : ℝᵈ, 2 ≤ ‖y‖ → g y = 0)
    {u : ℝᵈ} (hu : ‖u‖ = 1) :
    radialInt g u = ∫ s : ℝ, g (s • u) / s ^ 2 := by
  have hcont : Continuous (fun s : ℝ ↦ g (s • u) / s ^ 2) := by
    rw [continuous_iff_continuousAt]
    intro s
    by_cases hs : s = 0
    · subst hs
      have hev : (fun t : ℝ ↦ g (t • u) / t ^ 2) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
        filter_upwards
          [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))] with t ht
        rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
        have hnorm : ‖t • u‖ ≤ 1 / 2 := by
          rw [norm_smul, Real.norm_eq_abs, hu, mul_one]; exact ht.le
        rw [hlo _ hnorm, zero_div]
      exact continuousAt_const.congr hev.symm
    · let L : ℝ →L[ℝ] ℝᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) u
      exact ((hg.comp L.continuous).continuousOn.div (continuous_pow 2).continuousOn
        fun t ht ↦ pow_ne_zero 2 ht).continuousAt (isOpen_ne.mem_nhds hs)
  have hfull : (∫ s : ℝ, g (s • u) / s ^ 2) = ∫ s in (-2 : ℝ)..2, g (s • u) / s ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
    symm
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
    have hnorm : 2 ≤ ‖s • u‖ := by
      rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
      rcases hs with hle | hgt
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [hhi _ hnorm, zero_div]
  rw [hfull]
  have h1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable (-2) (-1 / 2)) (hcont.intervalIntegrable (-1 / 2) 2)).symm
  have h2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable (-1 / 2) (1 / 2)) (hcont.intervalIntegrable (1 / 2) 2)).symm
  have hmid : (∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g (s • u) / s ^ 2) = 0 := by
    have hcongr : (∫ s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g (s • u) / s ^ 2) =
        ∫ _s in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (0 : ℝ) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hs
        have hnorm : ‖s • u‖ ≤ 1 / 2 := by
          rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
          exact abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
        rw [hlo _ hnorm, zero_div]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [h1, h2, hmid, zero_add, radialInt]

/-! ### 4. Dyadic radial equalization (`d ≥ 2`) and Cohen Proposition 2.2 (`PSH-BM`) -/

lemma radialInt_neg (g : ℝᵈ → ℝ) (u : ℝᵈ) : radialInt g (-u) = radialInt g u := by
  unfold radialInt
  have h1 : (∫ t in (-2 : ℝ)..(-1 / 2 : ℝ), g (t • (-u)) / t ^ 2) =
      ∫ t in (1 / 2 : ℝ)..2, g (t • u) / t ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (-2 : ℝ)) (b := (-1 / 2 : ℝ))
      (f := fun t : ℝ ↦ g (t • u) / t ^ 2)
    have hsimp : (fun t : ℝ ↦ g (t • (-u)) / t ^ 2) = fun t : ℝ ↦ g ((-t) • u) / (-t) ^ 2 := by
      ext t; simp [smul_neg, neg_smul]
    rw [hsimp]
    simpa [neg_div] using hcomp
  have h2 : (∫ t in (1 / 2 : ℝ)..2, g (t • (-u)) / t ^ 2) =
      ∫ t in (-2 : ℝ)..(-1 / 2 : ℝ), g (t • u) / t ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (1 / 2 : ℝ)) (b := 2)
      (f := fun t : ℝ ↦ g (t • u) / t ^ 2)
    have hsimp : (fun t : ℝ ↦ g (t • (-u)) / t ^ 2) = fun t : ℝ ↦ g ((-t) • u) / (-t) ^ 2 := by
      ext t; simp [smul_neg, neg_smul]
    rw [hsimp]
    simpa [neg_div] using hcomp
  rw [h1, h2, add_comm]

private lemma iteratedFDeriv_eq_zero_of_eventually_zero {f : ℝᵈ → ℝ} {x : ℝᵈ}
    (hev : f =ᶠ[𝓝 x] (fun _ : ℝᵈ ↦ (0 : ℝ))) (a : ℕ) :
    iteratedFDeriv ℝ a f x = 0 := by
  cases a with
  | zero =>
    ext m
    simpa [iteratedFDeriv_zero_apply] using hev.eq_of_nhds
  | succ m =>
    rw [(hev.iteratedFDeriv ℝ (m + 1)).eq_of_nhds]
    exact congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := ℝᵈ) (Nat.succ_ne_zero m) 0) x

private lemma exists_geom_deriv_bounds (d : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧
      (∀ a ≤ 3, ∀ y : EuclideanSpace ℝ (Fin d),
        ‖iteratedFDeriv ℝ a (dyadicPart₀ (d := d)) y‖ ≤ B) ∧
      (∀ a ≤ 3, ∀ y : EuclideanSpace ℝ (Fin d),
        ‖iteratedFDeriv ℝ a (chiRad (d := d)) y‖ ≤ B) ∧
      (∀ a ≤ 3, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 2,
        ‖iteratedFDeriv ℝ a (unitProjReg (d := d)) y‖ ≤ B) := by
  have hcomp : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin d)) 2) := isCompact_closedBall _ _
  have hbd_compact : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (f : EuclideanSpace ℝ (Fin d) → F), ContDiff ℝ (⊤ : ℕ∞) f →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ a ≤ 3, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 2,
        ‖iteratedFDeriv ℝ a f y‖ ≤ M := by
    intro F _ _ f hf
    have h1 : ∀ a : Fin 4, ∃ M : ℝ, 0 ≤ M ∧
        ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 2, ‖iteratedFDeriv ℝ a.val f y‖ ≤ M := by
      intro a
      obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
        (hf.continuous_iteratedFDeriv (by simp)).continuousOn
      exact ⟨max 0 M, le_max_left _ _, fun y hy ↦ (hM y hy).trans (le_max_right _ _)⟩
    choose M hM0 hM using h1
    refine ⟨∑ a : Fin 4, M a, Finset.sum_nonneg fun a _ ↦ hM0 a, fun a ha y hy ↦ ?_⟩
    have ha4 : a < 4 := by omega
    exact (hM ⟨a, ha4⟩ y hy).trans
      (Finset.single_le_sum (fun i _ ↦ hM0 i) (Finset.mem_univ (⟨a, ha4⟩ : Fin 4)))
  obtain ⟨M1, hM1_0, hM1⟩ := hbd_compact (dyadicPart₀ (d := d)) contDiff_dyadicPart₀
  obtain ⟨M2, hM2_0, hM2⟩ := hbd_compact (chiRad (d := d)) contDiff_chiRad
  obtain ⟨M3, hM3_0, hM3⟩ := hbd_compact (unitProjReg (d := d)) contDiff_unitProjReg
  let B : ℝ := max 1 (max M1 (max M2 M3))
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBM1 : M1 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hBM2 : M2 ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hBM3 : M3 ≤ B := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨B, hB1, fun a ha y ↦ ?_, fun a ha y ↦ ?_, fun a ha y hy ↦ (hM3 a ha y hy).trans hBM3⟩
  · by_cases hy : ‖y‖ ≤ 2
    · exact (hM1 a ha y (by simpa [mem_closedBall_zero_iff] using hy)).trans hBM1
    · push Not at hy
      have hev : (dyadicPart₀ (d := d)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards
          [isOpen_ball.mem_nhds (mem_ball_self (by linarith : 0 < ‖y‖ - 2))] with z hz
        have hdist : ‖z - y‖ < ‖y‖ - 2 := mem_ball_iff_norm.mp hz
        have htri : 2 ≤ ‖z‖ := by
          have := norm_sub_norm_le y z
          rw [norm_sub_rev] at this
          linarith
        exact dyadicPart₀_eq_zero_of_norm_ge htri
      rw [iteratedFDeriv_eq_zero_of_eventually_zero hev a, norm_zero]
      linarith
  · by_cases hy : ‖y‖ ≤ 2
    · exact (hM2 a ha y (by simpa [mem_closedBall_zero_iff] using hy)).trans hBM2
    · push Not at hy
      have hev : (chiRad (d := d)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards
          [isOpen_ball.mem_nhds (mem_ball_self (by linarith : 0 < ‖y‖ - 2))] with z hz
        have hdist : ‖z - y‖ < ‖y‖ - 2 := mem_ball_iff_norm.mp hz
        have htri : 2 ≤ ‖z‖ := by
          have := norm_sub_norm_le y z
          rw [norm_sub_rev] at this
          linarith
        exact chiRad_eq_zero_of_norm_ge htri
      rw [iteratedFDeriv_eq_zero_of_eventually_zero hev a, norm_zero]
      linarith

private noncomputable def geomBound (d : ℕ) : ℝ :=
  Classical.choose (exists_geom_deriv_bounds d)

private lemma one_le_geomBound (d : ℕ) : 1 ≤ geomBound d :=
  (Classical.choose_spec (exists_geom_deriv_bounds d)).1

private lemma norm_iteratedFDeriv_dyadicPart₀_le {a : ℕ} (ha : a ≤ 3) (y : ℝᵈ) :
    ‖iteratedFDeriv ℝ a (dyadicPart₀ (d := d)) y‖ ≤ geomBound d :=
  (Classical.choose_spec (exists_geom_deriv_bounds d)).2.1 a ha y

private lemma norm_iteratedFDeriv_chiRad_le {a : ℕ} (ha : a ≤ 3) (y : ℝᵈ) :
    ‖iteratedFDeriv ℝ a (chiRad (d := d)) y‖ ≤ geomBound d :=
  (Classical.choose_spec (exists_geom_deriv_bounds d)).2.2.1 a ha y

private lemma norm_iteratedFDeriv_unitProjReg_le {a : ℕ} (ha : a ≤ 3) {y : ℝᵈ} (hy : ‖y‖ ≤ 2) :
    ‖iteratedFDeriv ℝ a (unitProjReg (d := d)) y‖ ≤ geomBound d :=
  (Classical.choose_spec (exists_geom_deriv_bounds d)).2.2.2 a ha y
    (by simpa [mem_closedBall_zero_iff] using hy)

private lemma active_dyadic_shells_card_le (K : ℕ) (r : ℝ) :
    ((Finset.Icc 1 K).filter fun k ↦ (2 : ℝ) ^ (k - 1) ≤ r ∧ r ≤ (2 : ℝ) ^ (k + 1)).card ≤ 3 := by
  let S := (Finset.Icc 1 K).filter fun k ↦ (2 : ℝ) ^ (k - 1) ≤ r ∧ r ≤ (2 : ℝ) ^ (k + 1)
  change S.card ≤ 3
  by_cases hne : S.Nonempty
  · let k₁ : ℕ := S.min' hne
    have hk₁_mem : k₁ ∈ S := Finset.min'_mem S hne
    have hk₁_hi : r ≤ (2 : ℝ) ^ (k₁ + 1) := (Finset.mem_filter.mp hk₁_mem).2.2
    have hsub : S ⊆ Finset.Icc k₁ (k₁ + 2) := by
      intro k hk
      rw [Finset.mem_Icc]
      have hge : k₁ ≤ k := Finset.min'_le S k hk
      have hk_lo : (2 : ℝ) ^ (k - 1) ≤ r := (Finset.mem_filter.mp hk).2.1
      have hpow : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ (k₁ + 1) := hk_lo.trans hk₁_hi
      have hexp : k - 1 ≤ k₁ + 1 := by
        by_contra hgt
        push Not at hgt
        have hlt : (2 : ℝ) ^ (k₁ + 1) < (2 : ℝ) ^ (k - 1) :=
          pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hgt
        linarith
      exact ⟨hge, by omega⟩
    have hcard : (Finset.Icc k₁ (k₁ + 2)).card = 3 := by simp; omega
    exact (Finset.card_le_card hsub).trans (by omega)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma geom_active_tail_sum_le (K : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∑ k ∈ (Finset.Icc 1 K).filter (fun k ↦ r < (2 : ℝ) ^ (k + 1)), r / (2 : ℝ) ^ k ≤ 4 := by
  let S := (Finset.Icc 1 K).filter (fun k ↦ r < (2 : ℝ) ^ (k + 1))
  change ∑ k ∈ S, r / (2 : ℝ) ^ k ≤ 4
  by_cases hne : S.Nonempty
  · let k₀ : ℕ := S.min' hne
    have hk₀_mem : k₀ ∈ S := Finset.min'_mem S hne
    have hk₀_lt : r < (2 : ℝ) ^ (k₀ + 1) := (Finset.mem_filter.mp hk₀_mem).2
    have hk₀_leK : k₀ ≤ K := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk₀_mem).1).2
    have hsub : S ⊆ Finset.Icc k₀ K := fun k hk ↦
      Finset.mem_Icc.mpr ⟨Finset.min'_le S k hk, (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2⟩
    have hsum1 : ∑ k ∈ S, r / (2 : ℝ) ^ k ≤ ∑ k ∈ Finset.Icc k₀ K, r / (2 : ℝ) ^ k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ by positivity
    have hreindex : ∑ k ∈ Finset.Icc k₀ K, r / (2 : ℝ) ^ k =
        (r / (2 : ℝ) ^ k₀) * ∑ m ∈ Finset.range (K - k₀ + 1), (1 / 2 : ℝ) ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ ↦ k - k₀) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
        (fun m hm ↦ ?_) (fun k hk ↦ ?_)
      · rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · rw [Finset.mem_range] at hm
        exact ⟨k₀ + m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · rw [Finset.mem_Icc] at hk
        have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ k₀ * (2 : ℝ) ^ (k - k₀) := by
          rw [← pow_add, Nat.add_sub_of_le hk.1]
        rw [hpow, one_div, inv_pow]
        ring
    have hgeom : ∑ m ∈ Finset.range (K - k₀ + 1), (1 / 2 : ℝ) ^ m ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ (K - k₀ + 1) := by positivity
      have halg : ((1 / 2 : ℝ) ^ (K - k₀ + 1) - 1) / (1 / 2 - 1) =
          2 - 2 * (1 / 2 : ℝ) ^ (K - k₀ + 1) := by ring
      linarith
    have hrat : r / (2 : ℝ) ^ k₀ ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hpow : (2 : ℝ) ^ (k₀ + 1) = 2 * (2 : ℝ) ^ k₀ := by rw [pow_succ]; ring
      linarith
    calc ∑ k ∈ S, r / (2 : ℝ) ^ k
        ≤ (r / (2 : ℝ) ^ k₀) * ∑ m ∈ Finset.range (K - k₀ + 1), (1 / 2 : ℝ) ^ m := by
          rwa [hreindex] at hsum1
      _ ≤ 2 * 2 := mul_le_mul hrat hgeom
          (Finset.sum_nonneg fun m _ ↦ by positivity) (by norm_num)
      _ = 4 := by norm_num
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Dyadic weight piece `ω_k(x) = dyadicPart k x * ω x`. -/
private noncomputable def shellPiece (ω : ℝᵈ → ℝ) (k : ℕ) (x : ℝᵈ) : ℝ :=
  dyadicPart k x * ω x

/-- Unit-scale rescaled dyadic piece `g_k(y) = 2^{-k} ω_k(2^k y)`. -/
private noncomputable def shellRescaled (ω : ℝᵈ → ℝ) (k : ℕ) (y : ℝᵈ) : ℝ :=
  ((2 : ℝ) ^ k)⁻¹ * shellPiece ω k ((2 : ℝ) ^ k • y)

/-- Maximal negative radial integral `q_k = sup_{‖u‖=1} (-radialInt g_k u)`. -/
private noncomputable def shellSup (ω : ℝᵈ → ℝ) (k : ℕ) : ℝ :=
  sSup ((fun u : ℝᵈ ↦ -radialInt (shellRescaled ω k) u) '' Metric.sphere (0 : ℝᵈ) 1)

/-- Unit-scale radial equalization correction `h_k(y) = chiRad y * (radialInt g_k (U y) + q_k)`. -/
private noncomputable def shellCorr (ω : ℝᵈ → ℝ) (k : ℕ) (y : ℝᵈ) : ℝ :=
  chiRad y * (radialInt (shellRescaled ω k) (unitProjReg y) + shellSup ω k)

/-- Equalized dyadic shell `ω̃_k(x) = 2^k (g_k(2^{-k} x) - h_k(2^{-k} x))`. -/
private noncomputable def shellEqualized (ω : ℝᵈ → ℝ) (k : ℕ) (x : ℝᵈ) : ℝ :=
  (2 : ℝ) ^ k *
    (shellRescaled ω k (((2 : ℝ) ^ k)⁻¹ • x) - shellCorr ω k (((2 : ℝ) ^ k)⁻¹ • x))

private lemma shellRescaled_eq_mul (ω : ℝᵈ → ℝ) (k : ℕ) (y : ℝᵈ) :
    shellRescaled ω k y = dyadicPart₀ y * (((2 : ℝ) ^ k)⁻¹ * ω ((2 : ℝ) ^ k • y)) := by
  unfold shellRescaled shellPiece dyadicPart
  have hsmul : ((2 : ℝ) ^ k)⁻¹ • ((2 : ℝ) ^ k • y) = y := by
    rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  rw [hsmul]
  ring

private lemma contDiff_shellRescaled {C_reg C_gr : ℝ} {ω : ℝᵈ → ℝ}
    (hω : IsBMWeight C_reg C_gr ω) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (shellRescaled ω k) := by
  have heq : shellRescaled ω k =
      fun y : ℝᵈ ↦ dyadicPart₀ y * (((2 : ℝ) ^ k)⁻¹ * ω ((2 : ℝ) ^ k • y)) :=
    funext (shellRescaled_eq_mul ω k)
  rw [heq]
  exact contDiff_dyadicPart₀.mul
    (contDiff_const.mul (hω.smooth.comp (contDiff_id.const_smul ((2 : ℝ) ^ k))))

private lemma shellRescaled_nonpos {C_reg C_gr : ℝ} {ω : ℝᵈ → ℝ}
    (hω : IsBMWeight C_reg C_gr ω) (k : ℕ) (y : ℝᵈ) :
    shellRescaled ω k y ≤ 0 := by
  rw [shellRescaled_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (dyadicPart₀_nonneg y)
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hω.nonpos _))

private lemma shellRescaled_eq_zero_of_norm_le (ω : ℝᵈ → ℝ) (k : ℕ) {y : ℝᵈ} (hy : ‖y‖ ≤ 1 / 2) :
    shellRescaled ω k y = 0 := by
  rw [shellRescaled_eq_mul, dyadicPart₀_eq_zero_of_norm_le hy, zero_mul]

private lemma shellRescaled_eq_zero_of_norm_ge (ω : ℝᵈ → ℝ) (k : ℕ) {y : ℝᵈ} (hy : 2 ≤ ‖y‖) :
    shellRescaled ω k y = 0 := by
  rw [shellRescaled_eq_mul, dyadicPart₀_eq_zero_of_norm_ge hy, zero_mul]

private lemma abs_shellRescaled_le {C_reg C_gr : ℝ} (hreg : 0 < C_reg) {ω : ℝᵈ → ℝ}
    (hω : IsBMWeight C_reg C_gr ω) {k : ℕ} (_hk : 1 ≤ k) (y : ℝᵈ) :
    |shellRescaled ω k y| ≤ 3 * C_reg := by
  by_cases hy : ‖y‖ ≤ 2
  · rw [shellRescaled_eq_mul, abs_mul, abs_of_nonneg (dyadicPart₀_nonneg y), abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < ((2 : ℝ) ^ k)⁻¹)]
    have h0 : |ω ((2 : ℝ) ^ k • y)| ≤ C_reg * japBracket ((2 : ℝ) ^ k • y) := by
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
        hω.deriv_bound 0 (by omega) ((2 : ℝ) ^ k • y)
    have hjb : japBracket ((2 : ℝ) ^ k • y) ≤ 3 * (2 : ℝ) ^ k := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have hnorm : ‖(2 : ℝ) ^ k • y‖ ≤ 2 * (2 : ℝ) ^ k := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
        nlinarith
      have hsq : 1 + ‖(2 : ℝ) ^ k • y‖ ^ 2 ≤ (3 * (2 : ℝ) ^ k) ^ 2 := by
        have hnsq : ‖(2 : ℝ) ^ k • y‖ ^ 2 ≤ (2 * (2 : ℝ) ^ k) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        nlinarith
      calc japBracket ((2 : ℝ) ^ k • y) = Real.sqrt (1 + ‖(2 : ℝ) ^ k • y‖ ^ 2) := rfl
        _ ≤ Real.sqrt ((3 * (2 : ℝ) ^ k) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 3 * (2 : ℝ) ^ k := Real.sqrt_sq (by positivity)
    have hfk : ((2 : ℝ) ^ k)⁻¹ * |ω ((2 : ℝ) ^ k • y)| ≤ 3 * C_reg := by
      have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
      calc ((2 : ℝ) ^ k)⁻¹ * |ω ((2 : ℝ) ^ k • y)|
          ≤ ((2 : ℝ) ^ k)⁻¹ * (C_reg * (3 * (2 : ℝ) ^ k)) :=
            mul_le_mul_of_nonneg_left (h0.trans (mul_le_mul_of_nonneg_left hjb hreg.le))
              (by positivity)
        _ = 3 * C_reg := by field_simp [hne]
    exact (mul_le_mul_of_nonneg_right (dyadicPart₀_le_one y) (by positivity)).trans
      (by simpa using hfk)
  · push Not at hy
    rw [shellRescaled_eq_zero_of_norm_ge ω k hy.le, abs_zero]
    positivity

private lemma norm_iteratedFDeriv_shellRescaled_le {C_reg C_gr : ℝ} (hreg : 0 < C_reg)
    {ω : ℝᵈ → ℝ} (hω : IsBMWeight C_reg C_gr ω) {k : ℕ} (_hk : 1 ≤ k)
    {a : ℕ} (ha : a ≤ 3) (y : ℝᵈ) :
    ‖iteratedFDeriv ℝ a (shellRescaled ω k) y‖ ≤ 32 * geomBound d * C_reg := by
  have hB : 1 ≤ geomBound d := one_le_geomBound d
  by_cases hlo : ‖y‖ < 1 / 2
  · have hev : shellRescaled ω k =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards
        [isOpen_ball.mem_nhds (mem_ball_self (by linarith : 0 < 1 / 2 - ‖y‖))] with z hz
      have hdist : ‖z - y‖ < 1 / 2 - ‖y‖ := mem_ball_iff_norm.mp hz
      have htri : ‖z‖ ≤ 1 / 2 := by
        have := norm_add_le (z - y) y
        rw [sub_add_cancel] at this
        linarith
      exact shellRescaled_eq_zero_of_norm_le ω k htri
    rw [iteratedFDeriv_eq_zero_of_eventually_zero hev a, norm_zero]
    positivity
  · by_cases hhi : 2 < ‖y‖
    · have hev : shellRescaled ω k =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards
          [isOpen_ball.mem_nhds (mem_ball_self (by linarith : 0 < ‖y‖ - 2))] with z hz
        have hdist : ‖z - y‖ < ‖y‖ - 2 := mem_ball_iff_norm.mp hz
        have htri : 2 ≤ ‖z‖ := by
          have := norm_sub_norm_le y z
          rw [norm_sub_rev] at this
          linarith
        exact shellRescaled_eq_zero_of_norm_ge ω k htri
      rw [iteratedFDeriv_eq_zero_of_eventually_zero hev a, norm_zero]
      positivity
    · push Not at hlo hhi
      let f_k : ℝᵈ → ℝ := fun z ↦ ((2 : ℝ) ^ k)⁻¹ * ω ((2 : ℝ) ^ k • z)
      have hf_k_cd : ContDiff ℝ (⊤ : ℕ∞) f_k :=
        contDiff_const.mul (hω.smooth.comp (contDiff_id.const_smul ((2 : ℝ) ^ k)))
      have hres_eq : shellRescaled ω k = fun z ↦ dyadicPart₀ z * f_k z :=
        funext (shellRescaled_eq_mul ω k)
      have hfk_bd : ∀ j ≤ 3, ‖iteratedFDeriv ℝ j f_k y‖ ≤ 4 * C_reg := by
        intro j hj
        have hcomp_eq : iteratedFDeriv ℝ j f_k y =
            (((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k) ^ j) •
              iteratedFDeriv ℝ j ω ((2 : ℝ) ^ k • y) := by
          have hsm : f_k = ((2 : ℝ) ^ k)⁻¹ • fun z : ℝᵈ ↦ ω ((2 : ℝ) ^ k • z) := by
            ext z; simp [f_k]
          have hcomp_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝᵈ ↦ ω ((2 : ℝ) ^ k • z)) :=
            hω.smooth.comp (contDiff_id.const_smul ((2 : ℝ) ^ k))
          rw [hsm, iteratedFDeriv_const_smul_apply (hcomp_cd.contDiffAt.of_le (by simp)),
            iteratedFDeriv_comp_const_smul ((2 : ℝ) ^ k) (hω.smooth.of_le (by simp)), smul_smul]
        rw [hcomp_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have hωj := hω.deriv_bound j (by omega) ((2 : ℝ) ^ k • y)
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        have hjb_lo : (2 : ℝ) ^ k / 2 ≤ japBracket ((2 : ℝ) ^ k • y) := by
          have hnorm : (2 : ℝ) ^ k / 2 ≤ ‖(2 : ℝ) ^ k • y‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpow_pos]; nlinarith
          exact hnorm.trans (norm_le_japBracket _)
        have hjb_hi : japBracket ((2 : ℝ) ^ k • y) ≤ 3 * (2 : ℝ) ^ k := by
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
          have hnorm : ‖(2 : ℝ) ^ k • y‖ ≤ 2 * (2 : ℝ) ^ k := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpow_pos]; nlinarith
          have hsq : 1 + ‖(2 : ℝ) ^ k • y‖ ^ 2 ≤ (3 * (2 : ℝ) ^ k) ^ 2 := by
            have hnsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
            nlinarith
          calc japBracket ((2 : ℝ) ^ k • y) = Real.sqrt (1 + ‖(2 : ℝ) ^ k • y‖ ^ 2) := rfl
            _ ≤ Real.sqrt ((3 * (2 : ℝ) ^ k) ^ 2) := Real.sqrt_le_sqrt hsq
            _ = 3 * (2 : ℝ) ^ k := Real.sqrt_sq (by positivity)
        have hstep := mul_le_mul_of_nonneg_left hωj
          (by positivity : 0 ≤ ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k) ^ j)
        refine hstep.trans ?_
        have hjb_pos : 0 < japBracket ((2 : ℝ) ^ k • y) := japBracket_pos _
        interval_cases j
        · simp only [pow_zero, mul_one, Nat.cast_zero, sub_zero, zpow_one]
          have hne : (2 : ℝ) ^ k ≠ 0 := hpow_pos.ne'
          calc ((2 : ℝ) ^ k)⁻¹ * (C_reg * japBracket ((2 : ℝ) ^ k • y))
              ≤ ((2 : ℝ) ^ k)⁻¹ * (C_reg * (3 * (2 : ℝ) ^ k)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hjb_hi hreg.le) (by positivity)
            _ = 3 * C_reg := by field_simp [hne]
            _ ≤ 4 * C_reg := by linarith
        · simp only [pow_one, Nat.cast_one, sub_self, zpow_zero, mul_one]
          rw [inv_mul_cancel₀ hpow_pos.ne', one_mul]; linarith
        · simp only [Nat.cast_ofNat, show (1 : ℤ) - 2 = -1 by norm_num, zpow_neg_one]
          have hinv : (japBracket ((2 : ℝ) ^ k • y))⁻¹ ≤ ((2 : ℝ) ^ k / 2)⁻¹ :=
            inv_anti₀ (by positivity) hjb_lo
          have hne : (2 : ℝ) ^ k ≠ 0 := hpow_pos.ne'
          calc ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k) ^ 2 *
                (C_reg * (japBracket ((2 : ℝ) ^ k • y))⁻¹)
              ≤ ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k) ^ 2 * (C_reg * ((2 : ℝ) ^ k / 2)⁻¹) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv hreg.le) (by positivity)
            _ = 2 * C_reg := by field_simp [hne]
            _ ≤ 4 * C_reg := by linarith
        · simp only [Nat.cast_ofNat, show (1 : ℤ) - 3 = -2 by norm_num, zpow_neg, zpow_ofNat]
          have hinv : ((japBracket ((2 : ℝ) ^ k • y)) ^ 2)⁻¹ ≤ (((2 : ℝ) ^ k / 2) ^ 2)⁻¹ :=
            inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hjb_lo 2)
          have hne : (2 : ℝ) ^ k ≠ 0 := hpow_pos.ne'
          calc ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k) ^ 3 *
                (C_reg * ((japBracket ((2 : ℝ) ^ k • y)) ^ 2)⁻¹)
              ≤ ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k) ^ 3 * (C_reg * (((2 : ℝ) ^ k / 2) ^ 2)⁻¹) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv hreg.le) (by positivity)
            _ = 4 * C_reg := by field_simp [hne]; ring
      rw [hres_eq]
      have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := (⊤ : ℕ∞)) (n := a)
        contDiff_dyadicPart₀ hf_k_cd y (by simp)
      refine hmul.trans ?_
      have hsum : ∑ i ∈ Finset.range (a + 1),
          (a.choose i : ℝ) * ‖iteratedFDeriv ℝ i (dyadicPart₀ (d := d)) y‖ *
            ‖iteratedFDeriv ℝ (a - i) f_k y‖ ≤
          ∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ) * (geomBound d * (4 * C_reg)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_le : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact mul_le_mul (norm_iteratedFDeriv_dyadicPart₀_le (by omega) y)
          (hfk_bd (a - i) (by omega)) (norm_nonneg _) (by linarith)
      refine hsum.trans ?_
      rw [← Finset.sum_mul]
      have hbin : (∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ)) = (2 : ℝ) ^ a := by
        exact_mod_cast Nat.sum_range_choose a
      rw [hbin]
      have hpow : (2 : ℝ) ^ a ≤ 8 := by
        calc (2 : ℝ) ^ a ≤ (2 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) ha
          _ = 8 := by norm_num
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ geomBound d by linarith) hreg.le]

private lemma radialInt_shellRescaled_eq_integral {C_reg C_gr : ℝ} {ω : ℝᵈ → ℝ}
    (hω : IsBMWeight C_reg C_gr ω) (k : ℕ) {u : ℝᵈ} (hu : ‖u‖ = 1) :
    radialInt (shellRescaled ω k) u = ∫ s : ℝ, shellPiece ω k (s • u) / s ^ 2 := by
  rw [radialInt_eq_full_integral (contDiff_shellRescaled hω k).continuous
    (fun y hy ↦ shellRescaled_eq_zero_of_norm_le ω k hy)
    (fun y hy ↦ shellRescaled_eq_zero_of_norm_ge ω k hy) hu]
  have hrew : (fun s : ℝ ↦ shellRescaled ω k (s • u) / s ^ 2) =
      fun s : ℝ ↦ (2 : ℝ) ^ k * (shellPiece ω k (((2 : ℝ) ^ k * s) • u) /
        ((2 : ℝ) ^ k * s) ^ 2) := by
    ext s
    unfold shellRescaled
    rw [mul_smul]
    have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
    by_cases hs : s = 0
    · simp [hs]
    · field_simp [hne, hs]
  rw [hrew, MeasureTheory.integral_const_mul,
    Measure.integral_comp_mul_left (fun t : ℝ ↦ shellPiece ω k (t • u) / t ^ 2) ((2 : ℝ) ^ k),
    abs_inv, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k), smul_eq_mul,
    mul_inv_cancel_left₀ (by positivity)]

private lemma shellSup_nonneg (hd : 2 ≤ d) {C_reg C_gr : ℝ} (hreg : 0 < C_reg) {ω : ℝᵈ → ℝ}
    (hω : IsBMWeight C_reg C_gr ω) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ shellSup ω k := by
  let u₀ : ℝᵈ := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hu₀ : ‖u₀‖ = 1 := by simp [u₀]
  have hbdd : BddAbove ((fun u : ℝᵈ ↦ -radialInt (shellRescaled ω k) u) ''
      Metric.sphere (0 : ℝᵈ) 1) := by
    refine ⟨36 * C_reg, ?_⟩
    rintro _ ⟨u, _, rfl⟩
    have h0 := norm_iteratedFDeriv_radialInt_le (contDiff_shellRescaled hω k) (n := 0)
      (M := 3 * C_reg) (by omega) (by positivity)
      (fun y ↦ by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
        abs_shellRescaled_le hreg hω hk y) u
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    linarith [(abs_le.mp h0).1]
  have hle : -radialInt (shellRescaled ω k) u₀ ≤ shellSup ω k :=
    le_csSup hbdd ⟨u₀, by simpa [Metric.mem_sphere] using hu₀, rfl⟩
  have hnn : 0 ≤ -radialInt (shellRescaled ω k) u₀ := by
    rw [radialInt_shellRescaled_eq_integral hω k hu₀, ← MeasureTheory.integral_neg]
    refine MeasureTheory.integral_nonneg fun s ↦ ?_
    change 0 ≤ -(shellPiece ω k (s • u₀) / s ^ 2)
    rw [← neg_div]
    exact div_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (dyadicPart_nonneg k _)
      (hω.nonpos _))) (sq_nonneg s)
  exact hnn.trans hle

private lemma le_shellSup {C_reg C_gr : ℝ} (hreg : 0 < C_reg) {ω : ℝᵈ → ℝ}
    (hω : IsBMWeight C_reg C_gr ω) {k : ℕ} (hk : 1 ≤ k) {u : ℝᵈ} (hu : ‖u‖ = 1) :
    -radialInt (shellRescaled ω k) u ≤ shellSup ω k := by
  have hbdd : BddAbove ((fun v : ℝᵈ ↦ -radialInt (shellRescaled ω k) v) ''
      Metric.sphere (0 : ℝᵈ) 1) := by
    refine ⟨36 * C_reg, ?_⟩
    rintro _ ⟨v, _, rfl⟩
    have h0 := norm_iteratedFDeriv_radialInt_le (contDiff_shellRescaled hω k) (n := 0)
      (M := 3 * C_reg) (by omega) (by positivity)
      (fun y ↦ by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
        abs_shellRescaled_le hreg hω hk y) v
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    linarith [(abs_le.mp h0).1]
  exact le_csSup hbdd ⟨u, by simpa [Metric.mem_sphere] using hu, rfl⟩

private lemma shellSup_le_reg (hd : 2 ≤ d) {C_reg C_gr : ℝ} (hreg : 0 < C_reg) {ω : ℝᵈ → ℝ}
    (hω : IsBMWeight C_reg C_gr ω) {k : ℕ} (hk : 1 ≤ k) :
    shellSup ω k ≤ 36 * C_reg := by
  let u₀ : ℝᵈ := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hu₀ : ‖u₀‖ = 1 := by simp [u₀]
  refine csSup_le ⟨-radialInt (shellRescaled ω k) u₀,
    ⟨u₀, by simpa [Metric.mem_sphere] using hu₀, rfl⟩⟩ ?_
  rintro _ ⟨u, _, rfl⟩
  have h0 := norm_iteratedFDeriv_radialInt_le (contDiff_shellRescaled hω k) (n := 0)
    (M := 3 * C_reg) (by omega) (by positivity)
    (fun y ↦ by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      abs_shellRescaled_le hreg hω hk y) u
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
  linarith [(abs_le.mp h0).1]

private lemma shellSup_le_growth (hd : 2 ≤ d) {C_reg C_gr : ℝ} {ω : ℝᵈ → ℝ}
    (hω : IsBMWeight C_reg C_gr ω) {k : ℕ} (hk : 1 ≤ k) :
    shellSup ω k ≤
      32 * ((∫ r in ((2 : ℝ) ^ (k - 1))..((2 : ℝ) ^ k), weightRadialSup ω r / (1 + r ^ 2)) +
        ∫ r in ((2 : ℝ) ^ k)..((2 : ℝ) ^ (k + 1)), weightRadialSup ω r / (1 + r ^ 2)) := by
  let u₀ : ℝᵈ := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hu₀ : ‖u₀‖ = 1 := by simp [u₀]
  refine csSup_le ⟨-radialInt (shellRescaled ω k) u₀,
    ⟨u₀, by simpa [Metric.mem_sphere] using hu₀, rfl⟩⟩ ?_
  rintro _ ⟨u, hu_mem, rfl⟩
  have hu : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu_mem
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have hhalf : ∀ v : ℝᵈ, ‖v‖ = 1 →
      (∫ s in Ioi (0 : ℝ), |shellPiece ω k (s • v)| / s ^ 2) ≤
        16 * ((∫ r in ((2 : ℝ) ^ (k - 1))..((2 : ℝ) ^ k), weightRadialSup ω r / (1 + r ^ 2)) +
          ∫ r in ((2 : ℝ) ^ k)..((2 : ℝ) ^ (k + 1)), weightRadialSup ω r / (1 + r ^ 2)) := by
    intro v hv
    have hcont_sp : Continuous (fun s : ℝ ↦ |shellPiece ω k (s • v)| / s ^ 2) := by
      rw [continuous_iff_continuousAt]
      intro s
      by_cases hs : s = 0
      · subst hs
        have hev : (fun t : ℝ ↦ |shellPiece ω k (t • v)| / t ^ 2) =ᶠ[𝓝 (0 : ℝ)]
            fun _ ↦ (0 : ℝ) := by
          filter_upwards
            [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1))] with t ht
          rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
          have hnorm : ‖t • v‖ ≤ (2 : ℝ) ^ (k - 1) := by
            rw [norm_smul, Real.norm_eq_abs, hv, mul_one]
            exact ht.le.trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
          rw [shellPiece, dyadicPart_eq_zero_of_norm_le hk hnorm, zero_mul, abs_zero, zero_div]
        exact continuousAt_const.congr hev.symm
      · let L : ℝ →L[ℝ] ℝᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v
        have hsp_cont : Continuous (fun t : ℝ ↦ |shellPiece ω k (L t)|) :=
          (((contDiff_dyadicPart k).continuous.mul hω.smooth.continuous).comp L.continuous).abs
        exact (hsp_cont.continuousOn.div (continuous_pow 2).continuousOn
          fun t ht ↦ pow_ne_zero 2 ht).continuousAt (isOpen_ne.mem_nhds hs)
    have hcs_sp : HasCompactSupport (fun s : ℝ ↦ |shellPiece ω k (s • v)| / s ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := -(2 : ℝ) ^ (k + 1)) (b := (2 : ℝ) ^ (k + 1))) fun s hs ↦ by
          by_contra hnot
          have habs : (2 : ℝ) ^ (k + 1) < |s| := by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
            rcases hnot with hlt | hgt
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          have hnorm : (2 : ℝ) ^ (k + 1) ≤ ‖s • v‖ := by
            rw [norm_smul, Real.norm_eq_abs, hv, mul_one]; exact habs.le
          exact hs (by
            dsimp only; rw [shellPiece, dyadicPart_eq_zero_of_norm_ge k hnorm, zero_mul,
              abs_zero, zero_div])
    have hint_sp : Integrable (fun s : ℝ ↦ |shellPiece ω k (s • v)| / s ^ 2) :=
      hcont_sp.integrable_of_hasCompactSupport hcs_sp
    have hlo_pos : (0 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by positivity
    have hmid_le : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)
    have hhi_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
    have hlohi : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ (k + 1) := hmid_le.trans hhi_le
    have hIoi_eq : (∫ s in Ioi (0 : ℝ), |shellPiece ω k (s • v)| / s ^ 2) =
        ∫ s in ((2 : ℝ) ^ (k - 1))..((2 : ℝ) ^ (k + 1)), |shellPiece ω k (s • v)| / s ^ 2 := by
      rw [intervalIntegral.integral_of_le hlohi]
      have hu1 : Ioi (0 : ℝ) = Ioc 0 ((2 : ℝ) ^ (k - 1)) ∪ Ioi ((2 : ℝ) ^ (k - 1)) :=
        (Set.Ioc_union_Ioi_eq_Ioi hlo_pos).symm
      have hu2 : Ioi ((2 : ℝ) ^ (k - 1)) =
          Ioc ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ (k + 1)) ∪ Ioi ((2 : ℝ) ^ (k + 1)) :=
        (Set.Ioc_union_Ioi_eq_Ioi hlohi).symm
      have hd1 : Disjoint (Ioc (0 : ℝ) ((2 : ℝ) ^ (k - 1))) (Ioi ((2 : ℝ) ^ (k - 1))) :=
        Set.disjoint_left.mpr fun s h1 h2 ↦ not_lt.mpr h1.2 h2
      have hd2 : Disjoint (Ioc ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ (k + 1)))
          (Ioi ((2 : ℝ) ^ (k + 1))) :=
        Set.disjoint_left.mpr fun s h1 h2 ↦ not_lt.mpr h1.2 h2
      have hz1 : (∫ s in Ioc (0 : ℝ) ((2 : ℝ) ^ (k - 1)), |shellPiece ω k (s • v)| / s ^ 2) = 0 :=
        MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
          have hnorm : ‖s • v‖ ≤ (2 : ℝ) ^ (k - 1) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs.1, hv, mul_one]; exact hs.2
          rw [shellPiece, dyadicPart_eq_zero_of_norm_le hk hnorm, zero_mul, abs_zero, zero_div]
      have hz2 : (∫ s in Ioi ((2 : ℝ) ^ (k + 1)), |shellPiece ω k (s • v)| / s ^ 2) = 0 :=
        MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
          have hnorm : (2 : ℝ) ^ (k + 1) ≤ ‖s • v‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_trans (by positivity) hs), hv, mul_one]
            exact le_of_lt hs
          rw [shellPiece, dyadicPart_eq_zero_of_norm_ge k hnorm, zero_mul, abs_zero, zero_div]
      rw [hu1, MeasureTheory.setIntegral_union hd1 measurableSet_Ioi
        hint_sp.integrableOn hint_sp.integrableOn,
        hu2, MeasureTheory.setIntegral_union hd2 measurableSet_Ioi
        hint_sp.integrableOn hint_sp.integrableOn, hz1, hz2, zero_add, add_zero]
    rw [hIoi_eq]
    have hsplit_int := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_sp.intervalIntegrable ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ k))
      (hcont_sp.intervalIntegrable ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)))).symm
    rw [hsplit_int]
    have hcont_ω : ContinuousOn (fun s : ℝ ↦ |ω (s • v)| / s ^ 2)
        (Icc ((2 : ℝ) ^ (k - 1)) ((2 : ℝ) ^ (k + 1))) := by
      let L : ℝ →L[ℝ] ℝᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v
      exact (hω.smooth.continuous.comp L.continuous).abs.continuousOn.div
        (continuous_pow 2).continuousOn fun s hs ↦
          pow_ne_zero 2 (lt_of_lt_of_le (by positivity) hs.1).ne'
    have hle_pt : ∀ s : ℝ, |shellPiece ω k (s • v)| / s ^ 2 ≤ |ω (s • v)| / s ^ 2 := fun s ↦ by
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg s)
      rw [shellPiece, abs_mul, abs_of_nonneg (dyadicPart_nonneg k _)]
      exact (mul_le_mul_of_nonneg_right (dyadicPart_le_one k _) (abs_nonneg _)).trans
        (by rw [one_mul])
    have h1 : (∫ s in ((2 : ℝ) ^ (k - 1))..((2 : ℝ) ^ k), |shellPiece ω k (s • v)| / s ^ 2) ≤
        16 * ∫ r in ((2 : ℝ) ^ (k - 1))..((2 : ℝ) ^ k), weightRadialSup ω r / (1 + r ^ 2) := by
      have hmono : (∫ s in ((2 : ℝ) ^ (k - 1))..((2 : ℝ) ^ k), |shellPiece ω k (s • v)| / s ^ 2) ≤
          ∫ s in ((2 : ℝ) ^ (k - 1))..((2 : ℝ) ^ k), |ω (s • v)| / s ^ 2 :=
        intervalIntegral.integral_mono_on hmid_le (hcont_sp.intervalIntegrable _ _)
          ((hcont_ω.mono (by
            rw [Set.uIcc_of_le hmid_le]
            exact Set.Icc_subset_Icc le_rfl hhi_le)).intervalIntegrable) fun s _ ↦ hle_pt s
      have hk_eq : (k - 1) + 1 = k := by omega
      have hdy := dyadic_radial_integral_le (by omega) hω (k - 1) hv
      rw [hk_eq] at hdy
      exact hmono.trans hdy
    have h2 : (∫ s in ((2 : ℝ) ^ k)..((2 : ℝ) ^ (k + 1)), |shellPiece ω k (s • v)| / s ^ 2) ≤
        16 * ∫ r in ((2 : ℝ) ^ k)..((2 : ℝ) ^ (k + 1)), weightRadialSup ω r / (1 + r ^ 2) := by
      have hmono : (∫ s in ((2 : ℝ) ^ k)..((2 : ℝ) ^ (k + 1)), |shellPiece ω k (s • v)| / s ^ 2) ≤
          ∫ s in ((2 : ℝ) ^ k)..((2 : ℝ) ^ (k + 1)), |ω (s • v)| / s ^ 2 :=
        intervalIntegral.integral_mono_on hhi_le (hcont_sp.intervalIntegrable _ _)
          ((hcont_ω.mono (by
            rw [Set.uIcc_of_le hhi_le]
            exact Set.Icc_subset_Icc hmid_le le_rfl)).intervalIntegrable) fun s _ ↦ hle_pt s
      exact hmono.trans (dyadic_radial_integral_le (by omega) hω k hv)
    linarith
  have hcont_u : Continuous (fun s : ℝ ↦ |shellPiece ω k (s • u)| / s ^ 2) := by
    rw [continuous_iff_continuousAt]
    intro s
    by_cases hs : s = 0
    · subst hs
      have hev : (fun t : ℝ ↦ |shellPiece ω k (t • u)| / t ^ 2) =ᶠ[𝓝 (0 : ℝ)]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards
          [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1))] with t ht
        rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
        have hnorm : ‖t • u‖ ≤ (2 : ℝ) ^ (k - 1) := by
          rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
          exact ht.le.trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
        rw [shellPiece, dyadicPart_eq_zero_of_norm_le hk hnorm, zero_mul, abs_zero, zero_div]
      exact continuousAt_const.congr hev.symm
    · let L : ℝ →L[ℝ] ℝᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) u
      have hsp_cont : Continuous (fun t : ℝ ↦ |shellPiece ω k (L t)|) :=
        (((contDiff_dyadicPart k).continuous.mul hω.smooth.continuous).comp L.continuous).abs
      exact (hsp_cont.continuousOn.div (continuous_pow 2).continuousOn
        fun t ht ↦ pow_ne_zero 2 ht).continuousAt (isOpen_ne.mem_nhds hs)
  have hcs_u : HasCompactSupport (fun s : ℝ ↦ |shellPiece ω k (s • u)| / s ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(2 : ℝ) ^ (k + 1)) (b := (2 : ℝ) ^ (k + 1))) fun s hs ↦ by
        by_contra hnot
        have habs : (2 : ℝ) ^ (k + 1) < |s| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with hlt | hgt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hnorm : (2 : ℝ) ^ (k + 1) ≤ ‖s • u‖ := by
          rw [norm_smul, Real.norm_eq_abs, hu, mul_one]; exact habs.le
        exact hs (by
          dsimp only; rw [shellPiece, dyadicPart_eq_zero_of_norm_ge k hnorm, zero_mul,
            abs_zero, zero_div])
  have hint_u : Integrable (fun s : ℝ ↦ |shellPiece ω k (s • u)| / s ^ 2) :=
    hcont_u.integrable_of_hasCompactSupport hcs_u
  have hneg_eq : -radialInt (shellRescaled ω k) u = ∫ s : ℝ, |shellPiece ω k (s • u)| / s ^ 2 := by
    rw [radialInt_shellRescaled_eq_integral hω k hu, ← MeasureTheory.integral_neg]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only
    have hnp : shellPiece ω k (s • u) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (dyadicPart_nonneg k _) (hω.nonpos _)
    rw [abs_of_nonpos hnp, neg_div]
  have hsplit : (∫ s : ℝ, |shellPiece ω k (s • u)| / s ^ 2) =
      (∫ s in Ioi (0 : ℝ), |shellPiece ω k (s • (-u))| / s ^ 2) +
        (∫ s in Ioi (0 : ℝ), |shellPiece ω k (s • u)| / s ^ 2) := by
    have hneg_half : (∫ s in Ioi (0 : ℝ), |shellPiece ω k (s • (-u))| / s ^ 2) =
        ∫ s in Iic (0 : ℝ), |shellPiece ω k (s • u)| / s ^ 2 := by
      have h2 := integral_comp_neg_Ioi (0 : ℝ) (fun s : ℝ ↦ |shellPiece ω k (s • u)| / s ^ 2)
      simpa [neg_zero, neg_smul, smul_neg, neg_sq] using h2
    rw [hneg_half, ← MeasureTheory.setIntegral_union
      (Set.disjoint_left.mpr fun s h1 h2 ↦ not_lt.mpr h1 h2) measurableSet_Ioi
      hint_u.integrableOn hint_u.integrableOn, Set.Iic_union_Ioi,
      MeasureTheory.setIntegral_univ]
  dsimp only
  rw [hneg_eq, hsplit]
  linarith [hhalf (-u) (by rw [norm_neg, hu]), hhalf u hu]

private lemma contDiff_shellCorr {C_reg C_gr : ℝ} {ω : ℝᵈ → ℝ}
    (hω : IsBMWeight C_reg C_gr ω) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (shellCorr ω k) :=
  contDiff_chiRad.mul (((contDiff_radialInt (contDiff_shellRescaled hω k)).comp
    contDiff_unitProjReg).add contDiff_const)

private lemma shellCorr_nonneg {C_reg C_gr : ℝ} (hreg : 0 < C_reg) {ω : ℝᵈ → ℝ}
    (hω : IsBMWeight C_reg C_gr ω) {k : ℕ} (hk : 1 ≤ k) (y : ℝᵈ) :
    0 ≤ shellCorr ω k y := by
  by_cases hy : ‖y‖ ≤ 1
  · rw [shellCorr, chiRad_eq_zero_of_norm_le hy, zero_mul]
  · push Not at hy
    have hunit : ‖unitProjReg y‖ = 1 := by
      rw [unitProjReg_eq_smul hy.le, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)]
    have hle := le_shellSup hreg hω hk hunit
    exact mul_nonneg (chiRad_nonneg y) (by linarith)

private lemma shellCorr_eq_zero_of_norm_le (ω : ℝᵈ → ℝ) (k : ℕ) {y : ℝᵈ} (hy : ‖y‖ ≤ 1) :
    shellCorr ω k y = 0 := by
  rw [shellCorr, chiRad_eq_zero_of_norm_le hy, zero_mul]

private lemma shellCorr_eq_zero_of_norm_ge (ω : ℝᵈ → ℝ) (k : ℕ) {y : ℝᵈ} (hy : 2 ≤ ‖y‖) :
    shellCorr ω k y = 0 := by
  rw [shellCorr, chiRad_eq_zero_of_norm_ge hy, zero_mul]

private lemma norm_iteratedFDeriv_shellCorr_le (hd : 2 ≤ d) {C_reg C_gr : ℝ} (hreg : 0 < C_reg)
    {ω : ℝᵈ → ℝ} (hω : IsBMWeight C_reg C_gr ω) {k : ℕ} (hk : 1 ≤ k)
    {a : ℕ} (ha : a ≤ 3) (y : ℝᵈ) :
    ‖iteratedFDeriv ℝ a (shellCorr ω k) y‖ ≤ 18720 * (geomBound d) ^ 5 * C_reg := by
  have hB : 1 ≤ geomBound d := one_le_geomBound d
  by_cases hy : ‖y‖ ≤ 2
  · let F : ℝᵈ → ℝ := fun z ↦ radialInt (shellRescaled ω k) (unitProjReg z) + shellSup ω k
    have hF_cd : ContDiff ℝ (⊤ : ℕ∞) F :=
      ((contDiff_radialInt (contDiff_shellRescaled hω k)).comp contDiff_unitProjReg).add
        contDiff_const
    have hF_bd : ∀ j ≤ 3, ‖iteratedFDeriv ℝ j F y‖ ≤ 2340 * (geomBound d) ^ 4 * C_reg := by
      intro j hj
      have hcomp_bd : ‖iteratedFDeriv ℝ j
          (radialInt (shellRescaled ω k) ∘ unitProjReg) y‖ ≤
            2304 * (geomBound d) ^ 4 * C_reg := by
        have h1 := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (N := (⊤ : ℕ∞)) (n := j)
          (contDiff_radialInt (contDiff_shellRescaled hω k)) contDiff_unitProjReg
          (by simp) y (C := 384 * geomBound d * C_reg) (D := geomBound d)
          (fun i hi ↦ by
            have hri := norm_iteratedFDeriv_radialInt_le (contDiff_shellRescaled hω k)
              (n := i) (M := 32 * geomBound d * C_reg) (by omega) (by positivity)
              (fun z ↦ norm_iteratedFDeriv_shellRescaled_le hreg hω hk (by omega) z)
              (unitProjReg y)
            linarith)
          (fun i hi1 hi2 ↦ (norm_iteratedFDeriv_unitProjReg_le (by omega) hy).trans
            (le_self_pow₀ hB (by omega)))
        refine h1.trans ?_
        have hfac : ((Nat.factorial j : ℕ) : ℝ) ≤ 6 := by
          interval_cases j <;> norm_num
        have hBj : (geomBound d) ^ j ≤ (geomBound d) ^ 3 := pow_le_pow_right₀ hB hj
        have hprod : ((Nat.factorial j : ℕ) : ℝ) * (384 * geomBound d * C_reg) *
            (geomBound d) ^ j ≤
            6 * (384 * geomBound d * C_reg) * (geomBound d) ^ 3 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hfac (by positivity)) hBj
            (by positivity) (by positivity)
        linarith [show 6 * (384 * geomBound d * C_reg) * (geomBound d) ^ 3 =
          2304 * (geomBound d) ^ 4 * C_reg by ring]
      cases j with
      | zero =>
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
        have hcomp0 : |radialInt (shellRescaled ω k) (unitProjReg y)| ≤
            2304 * (geomBound d) ^ 4 * C_reg := by
          simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hcomp_bd
        have hq0 : |shellSup ω k| ≤ 36 * C_reg := by
          rw [abs_of_nonneg (shellSup_nonneg hd hreg hω hk)]
          exact shellSup_le_reg hd hreg hω hk
        have hB4 : 1 ≤ (geomBound d) ^ 4 := one_le_pow₀ hB
        calc |F y| ≤ |radialInt (shellRescaled ω k) (unitProjReg y)| + |shellSup ω k| :=
              abs_add_le _ _
          _ ≤ 2304 * (geomBound d) ^ 4 * C_reg + 36 * C_reg := add_le_add hcomp0 hq0
          _ ≤ 2304 * (geomBound d) ^ 4 * C_reg + 36 * (geomBound d) ^ 4 * C_reg := by
              nlinarith
          _ = 2340 * (geomBound d) ^ 4 * C_reg := by ring
      | succ m =>
        have hadd : iteratedFDeriv ℝ (m + 1) F y =
            iteratedFDeriv ℝ (m + 1) (radialInt (shellRescaled ω k) ∘ unitProjReg) y := by
          have h1 := iteratedFDeriv_add_apply
            (f := radialInt (shellRescaled ω k) ∘ unitProjReg)
            (g := fun _ : ℝᵈ ↦ shellSup ω k)
            (((contDiff_radialInt (contDiff_shellRescaled hω k)).comp
              contDiff_unitProjReg).contDiffAt.of_le (by simp))
            ((contDiffAt_const (n := (⊤ : ℕ∞))).of_le (by simp)) (x := y) (i := m + 1)
          have h2 : iteratedFDeriv ℝ (m + 1) (fun _ : ℝᵈ ↦ shellSup ω k) y = 0 :=
            congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := ℝᵈ) (Nat.succ_ne_zero m) _) y
          change iteratedFDeriv ℝ (m + 1)
            ((radialInt (shellRescaled ω k) ∘ unitProjReg) + fun _ : ℝᵈ ↦ shellSup ω k) y = _
          rw [h1, h2, add_zero]
        rw [hadd]
        have hB4 : 0 ≤ (geomBound d) ^ 4 * C_reg := by positivity
        linarith
    have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := (⊤ : ℕ∞)) (n := a)
      contDiff_chiRad hF_cd y (by simp)
    refine hmul.trans ?_
    have hsum : ∑ i ∈ Finset.range (a + 1),
        (a.choose i : ℝ) * ‖iteratedFDeriv ℝ i (chiRad (d := d)) y‖ *
          ‖iteratedFDeriv ℝ (a - i) F y‖ ≤
        ∑ i ∈ Finset.range (a + 1),
          (a.choose i : ℝ) * (geomBound d * (2340 * (geomBound d) ^ 4 * C_reg)) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_le : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact mul_le_mul (norm_iteratedFDeriv_chiRad_le (by omega) y)
        (hF_bd (a - i) (by omega)) (norm_nonneg _) (by linarith)
    refine hsum.trans ?_
    rw [← Finset.sum_mul]
    have hbin : (∑ i ∈ Finset.range (a + 1), (a.choose i : ℝ)) = (2 : ℝ) ^ a := by
      exact_mod_cast Nat.sum_range_choose a
    rw [hbin]
    have hpow : (2 : ℝ) ^ a ≤ 8 := by
      calc (2 : ℝ) ^ a ≤ (2 : ℝ) ^ 3 := pow_le_pow_right₀ (by norm_num) ha
        _ = 8 := by norm_num
    have hterm_nn : 0 ≤ geomBound d * (2340 * (geomBound d) ^ 4 * C_reg) := by positivity
    calc (2 : ℝ) ^ a * (geomBound d * (2340 * (geomBound d) ^ 4 * C_reg))
        ≤ 8 * (geomBound d * (2340 * (geomBound d) ^ 4 * C_reg)) :=
          mul_le_mul_of_nonneg_right hpow hterm_nn
      _ = 18720 * (geomBound d) ^ 5 * C_reg := by ring
  · push Not at hy
    have hev : shellCorr ω k =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards
        [isOpen_ball.mem_nhds (mem_ball_self (by linarith : 0 < ‖y‖ - 2))] with z hz
      have hdist : ‖z - y‖ < ‖y‖ - 2 := mem_ball_iff_norm.mp hz
      have htri : 2 ≤ ‖z‖ := by
        have := norm_sub_norm_le y z
        rw [norm_sub_rev] at this
        linarith
      exact shellCorr_eq_zero_of_norm_ge ω k htri
    rw [iteratedFDeriv_eq_zero_of_eventually_zero hev a, norm_zero]
    positivity

private lemma integral_shellCorr_div_sq (ω : ℝᵈ → ℝ) (k : ℕ) {u : ℝᵈ} (hu : ‖u‖ = 1) :
    (∫ s : ℝ, shellCorr ω k (s • u) / s ^ 2) =
      radialInt (shellRescaled ω k) u + shellSup ω k := by
  have hpt : ∀ s : ℝ, shellCorr ω k (s • u) / s ^ 2 =
      (radialInt (shellRescaled ω k) u + shellSup ω k) * (chiRad (s • u) / s ^ 2) := by
    intro s
    by_cases hs : |s| ≤ 1
    · have hnorm : ‖s • u‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, hu, mul_one]; exact hs
      rw [shellCorr, chiRad_eq_zero_of_norm_le hnorm, zero_mul, zero_div, mul_zero]
    · push Not at hs
      have hnorm : 1 ≤ ‖s • u‖ := by
        rw [norm_smul, Real.norm_eq_abs, hu, mul_one]; exact hs.le
      have hproj : radialInt (shellRescaled ω k) (unitProjReg (s • u)) =
          radialInt (shellRescaled ω k) u := by
        rw [unitProjReg_eq_smul hnorm, norm_smul, Real.norm_eq_abs, hu, mul_one, smul_smul]
        by_cases hpos : 0 < s
        · rw [abs_of_pos hpos, inv_mul_cancel₀ hpos.ne', one_smul]
        · have hneg : s < 0 := by
            rcases lt_or_eq_of_le (not_lt.mp hpos) with hlt | rfl
            · exact hlt
            · exfalso; simp at hs; linarith
          rw [abs_of_neg hneg, inv_neg, neg_mul, inv_mul_cancel₀ hneg.ne, neg_one_smul,
            radialInt_neg]
      rw [shellCorr, hproj]
      ring
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul, integral_chiRad_div_sq hu, mul_one]

private lemma contDiff_shellEqualized {C_reg C_gr : ℝ} {ω : ℝᵈ → ℝ}
    (hω : IsBMWeight C_reg C_gr ω) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (shellEqualized ω k) :=
  contDiff_const.mul (((contDiff_shellRescaled hω k).sub (contDiff_shellCorr hω k)).comp
    (contDiff_id.const_smul ((2 : ℝ) ^ k)⁻¹))

private lemma shellEqualized_le_shellPiece {C_reg C_gr : ℝ} (hreg : 0 < C_reg) {ω : ℝᵈ → ℝ}
    (hω : IsBMWeight C_reg C_gr ω) {k : ℕ} (hk : 1 ≤ k) (x : ℝᵈ) :
    shellEqualized ω k x ≤ shellPiece ω k x := by
  have h1 : (2 : ℝ) ^ k * shellRescaled ω k (((2 : ℝ) ^ k)⁻¹ • x) = shellPiece ω k x := by
    unfold shellRescaled
    rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul, mul_inv_cancel_left₀ (by positivity)]
  have hcorr : 0 ≤ (2 : ℝ) ^ k * shellCorr ω k (((2 : ℝ) ^ k)⁻¹ • x) :=
    mul_nonneg (by positivity) (shellCorr_nonneg hreg hω hk _)
  unfold shellEqualized
  rw [mul_sub, h1]
  linarith

private lemma shellEqualized_nonpos {C_reg C_gr : ℝ} (hreg : 0 < C_reg) {ω : ℝᵈ → ℝ}
    (hω : IsBMWeight C_reg C_gr ω) {k : ℕ} (hk : 1 ≤ k) (x : ℝᵈ) :
    shellEqualized ω k x ≤ 0 :=
  (shellEqualized_le_shellPiece hreg hω hk x).trans
    (mul_nonpos_of_nonneg_of_nonpos (dyadicPart_nonneg k x) (hω.nonpos x))

private lemma shellEqualized_eq_zero_of_norm_le_two {C_reg C_gr : ℝ} {ω : ℝᵈ → ℝ}
    (hω : IsBMWeight C_reg C_gr ω) {k : ℕ} (hk : 1 ≤ k) {x : ℝᵈ} (hx : ‖x‖ ≤ 2) :
    shellEqualized ω k x = 0 := by
  have hnorm : ‖((2 : ℝ) ^ k)⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k),
      inv_mul_le_iff₀ (by positivity), mul_one]
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    linarith
  have hres : shellRescaled ω k (((2 : ℝ) ^ k)⁻¹ • x) = 0 := by
    unfold shellRescaled shellPiece
    rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul, hω.zero_on_ball x hx,
      mul_zero, mul_zero]
  rw [shellEqualized, hres, shellCorr_eq_zero_of_norm_le ω k hnorm, sub_self, mul_zero]

private lemma shellEqualized_eq_zero_of_norm_le (ω : ℝᵈ → ℝ) {k : ℕ} (hk : 1 ≤ k)
    {x : ℝᵈ} (hx : ‖x‖ ≤ (2 : ℝ) ^ (k - 1)) :
    shellEqualized ω k x = 0 := by
  have hnorm : ‖((2 : ℝ) ^ k)⁻¹ • x‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
    have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      have hk' : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk', pow_succ]
      ring
    rw [hpow, inv_mul_le_iff₀ (by positivity)]
    linarith
  rw [shellEqualized, shellRescaled_eq_zero_of_norm_le ω k hnorm,
    shellCorr_eq_zero_of_norm_le ω k (by linarith), sub_self, mul_zero]

private lemma shellEqualized_eq_zero_of_norm_ge (ω : ℝᵈ → ℝ) (k : ℕ)
    {x : ℝᵈ} (hx : (2 : ℝ) ^ (k + 1) ≤ ‖x‖) :
    shellEqualized ω k x = 0 := by
  have hnorm : 2 ≤ ‖((2 : ℝ) ^ k)⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k),
      le_inv_mul_iff₀ (by positivity)]
    have hpow : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := pow_succ (2 : ℝ) k
    linarith
  rw [shellEqualized, shellRescaled_eq_zero_of_norm_ge ω k hnorm,
    shellCorr_eq_zero_of_norm_ge ω k hnorm, sub_self, mul_zero]

private lemma hasCompactSupport_shellEqualized (ω : ℝᵈ → ℝ) (k : ℕ) :
    HasCompactSupport (shellEqualized ω k) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝᵈ) ((2 : ℝ) ^ (k + 1)))
    fun x hx ↦ by
      rw [mem_closedBall_zero_iff]
      by_contra hgt
      push Not at hgt
      exact hx (shellEqualized_eq_zero_of_norm_ge ω k hgt.le)

private lemma norm_iteratedFDeriv_shellEqualized_le (hd : 2 ≤ d) {C_reg C_gr : ℝ}
    (hreg : 0 < C_reg) {ω : ℝᵈ → ℝ} (hω : IsBMWeight C_reg C_gr ω) {k : ℕ} (hk : 1 ≤ k)
    {a : ℕ} (ha : a ≤ 3) (x : ℝᵈ) :
    ‖iteratedFDeriv ℝ a (shellEqualized ω k) x‖ ≤
      18752 * (geomBound d) ^ 5 * C_reg * ((2 : ℝ) ^ k) ^ (1 - (a : ℤ)) := by
  have hB : 1 ≤ geomBound d := one_le_geomBound d
  let D : ℝᵈ → ℝ := fun y ↦ shellRescaled ω k y - shellCorr ω k y
  have hD_cd : ContDiff ℝ (⊤ : ℕ∞) D :=
    (contDiff_shellRescaled hω k).sub (contDiff_shellCorr hω k)
  have hD_bd : ∀ y : ℝᵈ, ‖iteratedFDeriv ℝ a D y‖ ≤ 18752 * (geomBound d) ^ 5 * C_reg := by
    intro y
    have hsub : iteratedFDeriv ℝ a D y =
        iteratedFDeriv ℝ a (shellRescaled ω k) y - iteratedFDeriv ℝ a (shellCorr ω k) y :=
      iteratedFDeriv_sub_apply ((contDiff_shellRescaled hω k).contDiffAt.of_le (by simp))
        ((contDiff_shellCorr hω k).contDiffAt.of_le (by simp))
    rw [hsub]
    have h1 := norm_iteratedFDeriv_shellRescaled_le hreg hω hk ha y
    have h2 := norm_iteratedFDeriv_shellCorr_le hd hreg hω hk ha y
    have hB15 : geomBound d ≤ (geomBound d) ^ 5 := le_self_pow₀ hB (by norm_num)
    calc ‖iteratedFDeriv ℝ a (shellRescaled ω k) y - iteratedFDeriv ℝ a (shellCorr ω k) y‖
        ≤ ‖iteratedFDeriv ℝ a (shellRescaled ω k) y‖ +
            ‖iteratedFDeriv ℝ a (shellCorr ω k) y‖ := norm_sub_le _ _
      _ ≤ 32 * geomBound d * C_reg + 18720 * (geomBound d) ^ 5 * C_reg := add_le_add h1 h2
      _ ≤ 32 * (geomBound d) ^ 5 * C_reg + 18720 * (geomBound d) ^ 5 * C_reg := by nlinarith
      _ = 18752 * (geomBound d) ^ 5 * C_reg := by ring
  have heq : shellEqualized ω k = (2 : ℝ) ^ k • fun z : ℝᵈ ↦ D (((2 : ℝ) ^ k)⁻¹ • z) := by
    ext z; simp [shellEqualized, D]
  have hcomp_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝᵈ ↦ D (((2 : ℝ) ^ k)⁻¹ • z)) :=
    hD_cd.comp (contDiff_id.const_smul ((2 : ℝ) ^ k)⁻¹)
  rw [heq, iteratedFDeriv_const_smul_apply (hcomp_cd.contDiffAt.of_le (by simp)),
    iteratedFDeriv_comp_const_smul ((2 : ℝ) ^ k)⁻¹ (hD_cd.of_le (by simp)), smul_smul,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hpow_eq : (2 : ℝ) ^ k * (((2 : ℝ) ^ k)⁻¹) ^ a = ((2 : ℝ) ^ k) ^ (1 - (a : ℤ)) := by
    rw [zpow_sub₀ (by positivity), zpow_one, zpow_natCast, inv_pow, div_eq_mul_inv]
  rw [hpow_eq, mul_comm]
  exact mul_le_mul_of_nonneg_right (hD_bd _) (by positivity)

private lemma integral_shellEqualized_div_sq {C_reg C_gr : ℝ} {ω : ℝᵈ → ℝ}
    (hω : IsBMWeight C_reg C_gr ω) {k : ℕ} (_hk : 1 ≤ k) {u : ℝᵈ} (hu : ‖u‖ = 1) :
    (∫ s : ℝ, shellEqualized ω k (s • u) / s ^ 2) = -shellSup ω k := by
  have hscale : (fun s : ℝ ↦ shellEqualized ω k (s • u) / s ^ 2) =
      fun s : ℝ ↦ ((2 : ℝ) ^ k)⁻¹ *
        ((shellRescaled ω k ((((2 : ℝ) ^ k)⁻¹ * s) • u) -
          shellCorr ω k ((((2 : ℝ) ^ k)⁻¹ * s) • u)) / (((2 : ℝ) ^ k)⁻¹ * s) ^ 2) := by
    ext s
    unfold shellEqualized
    rw [smul_smul]
    have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
    by_cases hs : s = 0
    · simp [hs]
    · field_simp [hne, hs]
  rw [hscale, MeasureTheory.integral_const_mul,
    Measure.integral_comp_mul_left (fun t : ℝ ↦
      (shellRescaled ω k (t • u) - shellCorr ω k (t • u)) / t ^ 2) ((2 : ℝ) ^ k)⁻¹,
    inv_inv, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k), smul_eq_mul,
    inv_mul_cancel_left₀ (by positivity)]
  have hcont_sub : ∀ {f : ℝᵈ → ℝ}, Continuous f → (∀ y, ‖y‖ ≤ 1 / 2 → f y = 0) →
      (∀ y, 2 ≤ ‖y‖ → f y = 0) → Integrable (fun t : ℝ ↦ f (t • u) / t ^ 2) := by
    intro f hf hlo hhi
    have hcont : Continuous (fun t : ℝ ↦ f (t • u) / t ^ 2) := by
      rw [continuous_iff_continuousAt]
      intro t
      by_cases ht : t = 0
      · subst ht
        have hev : (fun s : ℝ ↦ f (s • u) / s ^ 2) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
          filter_upwards
            [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))] with s hs
          rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs
          have hnorm : ‖s • u‖ ≤ 1 / 2 := by
            rw [norm_smul, Real.norm_eq_abs, hu, mul_one]; exact hs.le
          rw [hlo _ hnorm, zero_div]
        exact continuousAt_const.congr hev.symm
      · let L : ℝ →L[ℝ] ℝᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) u
        exact ((hf.comp L.continuous).continuousOn.div (continuous_pow 2).continuousOn
          fun s hs ↦ pow_ne_zero 2 hs).continuousAt (isOpen_ne.mem_nhds ht)
    have hcs : HasCompactSupport (fun t : ℝ ↦ f (t • u) / t ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -2) (b := 2))
        fun t ht ↦ by
          by_contra hnot
          have habs : 2 < |t| := by
            rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
            rcases hnot with hlt | hgt
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          have hnorm : 2 ≤ ‖t • u‖ := by
            rw [norm_smul, Real.norm_eq_abs, hu, mul_one]; exact habs.le
          exact ht (by dsimp only; rw [hhi _ hnorm, zero_div])
    exact hcont.integrable_of_hasCompactSupport hcs
  have hint1 : Integrable (fun t : ℝ ↦ shellRescaled ω k (t • u) / t ^ 2) :=
    hcont_sub (contDiff_shellRescaled hω k).continuous
      (fun y hy ↦ shellRescaled_eq_zero_of_norm_le ω k hy)
      (fun y hy ↦ shellRescaled_eq_zero_of_norm_ge ω k hy)
  have hint2 : Integrable (fun t : ℝ ↦ shellCorr ω k (t • u) / t ^ 2) :=
    hcont_sub (contDiff_shellCorr hω k).continuous
      (fun y hy ↦ shellCorr_eq_zero_of_norm_le ω k (by linarith))
      (fun y hy ↦ shellCorr_eq_zero_of_norm_ge ω k hy)
  have hsplit : (fun t : ℝ ↦ (shellRescaled ω k (t • u) - shellCorr ω k (t • u)) / t ^ 2) =
      fun t : ℝ ↦ shellRescaled ω k (t • u) / t ^ 2 - shellCorr ω k (t • u) / t ^ 2 := by
    ext t; exact sub_div _ _ _
  rw [hsplit, MeasureTheory.integral_sub hint1 hint2,
    ← radialInt_eq_full_integral (contDiff_shellRescaled hω k).continuous
      (fun y hy ↦ shellRescaled_eq_zero_of_norm_le ω k hy)
      (fun y hy ↦ shellRescaled_eq_zero_of_norm_ge ω k hy) hu,
    integral_shellCorr_div_sq ω k hu]
  ring

private lemma integral_secondDeriv_shellEqualized_ge (hd : 2 ≤ d) {C_reg C_gr : ℝ}
    (hreg : 0 < C_reg) {ω : ℝᵈ → ℝ} (hω : IsBMWeight C_reg C_gr ω) {k : ℕ} (hk : 1 ≤ k)
    (x : ℝᵈ) {ŷ v_hat : ℝᵈ} (hŷ : ‖ŷ‖ = 1) (hv_hat : ‖v_hat‖ = 1)
    (horth : inner ℝ ŷ v_hat = 0) :
    ((2 : ℝ) ^ (k + 1) ≤ ‖orthComp ŷ x‖ →
      (∫ s : ℝ, iteratedFDeriv ℝ 2 (shellEqualized ω k) (x + s • ŷ) ![v_hat, v_hat]) = 0) ∧
    (‖orthComp ŷ x‖ < (2 : ℝ) ^ (k + 1) →
      -shellSup ω k - 4 * (18752 * (geomBound d) ^ 5 * C_reg) * (‖orthComp ŷ x‖ / (2 : ℝ) ^ k) ≤
        ∫ s : ℝ, iteratedFDeriv ℝ 2 (shellEqualized ω k) (x + s • ŷ) ![v_hat, v_hat]) := by
  let x_perp : ℝᵈ := orthComp ŷ x
  let t₀ : ℝ := inner ℝ x ŷ
  have hshift : (∫ s : ℝ, iteratedFDeriv ℝ 2 (shellEqualized ω k) (x + s • ŷ) ![v_hat, v_hat]) =
      ∫ s : ℝ, iteratedFDeriv ℝ 2 (shellEqualized ω k) (x_perp + s • ŷ) ![v_hat, v_hat] := by
    have hpt : ∀ s : ℝ, x + (s - t₀) • ŷ = x_perp + s • ŷ := fun s ↦ by
      simp only [x_perp, orthComp, t₀]; module
    have htr := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun s : ℝ ↦ iteratedFDeriv ℝ 2 (shellEqualized ω k) (x + s • ŷ) ![v_hat, v_hat]) (-t₀)
    rw [← htr]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [← sub_eq_add_neg, hpt s]
  have hperp_orth : inner ℝ x_perp ŷ = 0 := by
    simp only [x_perp, orthComp, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hŷ,
      conj_trivial]
    ring
  have hpyth : ∀ s : ℝ, ‖x_perp + s • ŷ‖ ^ 2 = ‖x_perp‖ ^ 2 + s ^ 2 := fun s ↦ by
    rw [@norm_add_sq_real, norm_smul, Real.norm_eq_abs, hŷ, mul_one, sq_abs,
      inner_smul_right, hperp_orth]
    ring
  have hvan_gt : ∀ z : ℝᵈ, (2 : ℝ) ^ (k + 1) < ‖z‖ →
      iteratedFDeriv ℝ 2 (shellEqualized ω k) z = 0 := by
    intro z hz
    have hev : shellEqualized ω k =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
      filter_upwards
        [isOpen_ball.mem_nhds (mem_ball_self (by linarith : 0 < ‖z‖ - (2 : ℝ) ^ (k + 1)))]
        with w hw
      have hdist : ‖w - z‖ < ‖z‖ - (2 : ℝ) ^ (k + 1) := mem_ball_iff_norm.mp hw
      have htri : (2 : ℝ) ^ (k + 1) ≤ ‖w‖ := by
        have := norm_sub_norm_le z w
        rw [norm_sub_rev] at this
        linarith
      exact shellEqualized_eq_zero_of_norm_ge ω k htri
    exact iteratedFDeriv_eq_zero_of_eventually_zero hev 2
  have hvan_ge : ∀ z : ℝᵈ, (2 : ℝ) ^ (k + 1) ≤ ‖z‖ →
      iteratedFDeriv ℝ 2 (shellEqualized ω k) z = 0 := by
    intro z hz
    have h2_c2 : ContDiff ℝ 2 (shellEqualized ω k) :=
      (contDiff_shellEqualized hω k).of_le (by simp)
    have h2_cont : Continuous (iteratedFDeriv ℝ 2 (shellEqualized ω k)) :=
      h2_c2.continuous_iteratedFDeriv le_rfl
    have hseq : ∀ n : ℕ,
        iteratedFDeriv ℝ 2 (shellEqualized ω k) ((1 + 1 / ((n : ℝ) + 1)) • z) = 0 := by
      intro n
      refine hvan_gt _ ?_
      have hpos_z : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz
      have hinv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
      nlinarith
    have htend_z : Tendsto (fun n : ℕ ↦ (1 + 1 / ((n : ℝ) + 1)) • z) atTop (𝓝 z) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [add_zero, one_smul] using h1.smul_const z
    have hlim1 : Tendsto
        (fun n : ℕ ↦ iteratedFDeriv ℝ 2 (shellEqualized ω k) ((1 + 1 / ((n : ℝ) + 1)) • z))
        atTop (𝓝 (iteratedFDeriv ℝ 2 (shellEqualized ω k) z)) :=
      h2_cont.continuousAt.tendsto.comp htend_z
    have hlim0 : Tendsto
        (fun n : ℕ ↦ iteratedFDeriv ℝ 2 (shellEqualized ω k) ((1 + 1 / ((n : ℝ) + 1)) • z))
        atTop (𝓝 0) := by
      have hfun0 :
          (fun n : ℕ ↦ iteratedFDeriv ℝ 2 (shellEqualized ω k) ((1 + 1 / ((n : ℝ) + 1)) • z)) =
          fun _ : ℕ ↦ 0 := funext hseq
      rw [hfun0]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim1 hlim0
  rw [hshift]
  constructor
  · intro hge
    have hzero_all : ∀ s : ℝ,
        iteratedFDeriv ℝ 2 (shellEqualized ω k) (x_perp + s • ŷ) ![v_hat, v_hat] = 0 := by
      intro s
      have hnorm : (2 : ℝ) ^ (k + 1) ≤ ‖x_perp + s • ŷ‖ := by
        have hsq : ((2 : ℝ) ^ (k + 1)) ^ 2 ≤ ‖x_perp + s • ŷ‖ ^ 2 := by
          rw [hpyth s]
          have h1 : ((2 : ℝ) ^ (k + 1)) ^ 2 ≤ ‖x_perp‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) hge 2
          linarith [sq_nonneg s]
        nlinarith [norm_nonneg (x_perp + s • ŷ), show (0 : ℝ) < (2 : ℝ) ^ (k + 1) by positivity]
      rw [hvan_ge _ hnorm]
      simp
    simp_rw [hzero_all]
    simp
  · intro _
    have h0_eq : (∫ s : ℝ, iteratedFDeriv ℝ 2 (shellEqualized ω k) (s • ŷ) ![v_hat, v_hat]) =
        -shellSup ω k :=
      integral_secondDeriv_origin_eq_of_const_radial
        ((contDiff_shellEqualized hω k).of_le (by simp))
        (hasCompactSupport_shellEqualized ω k)
        (fun z hz ↦ shellEqualized_eq_zero_of_norm_le_two hω hk hz)
        (fun u hu ↦ integral_shellEqualized_div_sq hω hk hu) hŷ hv_hat horth
    let R : ℝ := (2 : ℝ) ^ (k + 1)
    have hR_pos : 0 < R := by positivity
    let φ : ℝᵈ → ℝ := fun z ↦ iteratedFDeriv ℝ 2 (shellEqualized ω k) z ![v_hat, v_hat]
    have hφ_c1 : ContDiff ℝ 1 φ := by
      let ev : (ℝᵈ [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝᵈ) ℝ ![v_hat, v_hat]
      exact ev.contDiff.comp
        ((contDiff_shellEqualized hω k).iteratedFDeriv_right (m := 1) (by simp))
    have hφ_diff : ∀ z : ℝᵈ, DifferentiableAt ℝ φ z := fun z ↦
      (hφ_c1.differentiable one_ne_zero).differentiableAt
    have hφ_lip : ∀ z : ℝᵈ,
        ‖fderiv ℝ φ z‖ ≤ (18752 * (geomBound d) ^ 5 * C_reg) / ((2 : ℝ) ^ k) ^ 2 := by
      intro z
      let ev : (ℝᵈ [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝᵈ) ℝ ![v_hat, v_hat]
      have hev_norm : ‖ev‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound ev zero_le_one fun M ↦ ?_
        have hle := M.le_opNorm ![v_hat, v_hat]
        have hprod : (∏ i : Fin 2, ‖(![v_hat, v_hat] : Fin 2 → ℝᵈ) i‖) = 1 := by
          simp [Fin.prod_univ_two, hv_hat]
        simpa [ev, hprod] using hle
      have hfd : fderiv ℝ φ z = ev.comp (fderiv ℝ (iteratedFDeriv ℝ 2 (shellEqualized ω k)) z) := by
        have h1 : HasFDerivAt (iteratedFDeriv ℝ 2 (shellEqualized ω k))
            (fderiv ℝ (iteratedFDeriv ℝ 2 (shellEqualized ω k)) z) z :=
          (((contDiff_shellEqualized hω k).iteratedFDeriv_right (m := 1)
            (by simp)).differentiable one_ne_zero).differentiableAt.hasFDerivAt
        exact (ev.hasFDerivAt.comp z h1).fderiv
      rw [hfd]
      calc ‖ev.comp (fderiv ℝ (iteratedFDeriv ℝ 2 (shellEqualized ω k)) z)‖
          ≤ ‖ev‖ * ‖fderiv ℝ (iteratedFDeriv ℝ 2 (shellEqualized ω k)) z‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * ‖iteratedFDeriv ℝ 3 (shellEqualized ω k) z‖ := by
            rw [norm_fderiv_iteratedFDeriv]
            exact mul_le_mul_of_nonneg_right hev_norm (norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ 3 (shellEqualized ω k) z‖ := one_mul _
        _ ≤ 18752 * (geomBound d) ^ 5 * C_reg * ((2 : ℝ) ^ k) ^ (1 - (3 : ℤ)) :=
            norm_iteratedFDeriv_shellEqualized_le hd hreg hω hk le_rfl z
        _ = (18752 * (geomBound d) ^ 5 * C_reg) / ((2 : ℝ) ^ k) ^ 2 := by
            rw [show (1 : ℤ) - 3 = -2 by norm_num, zpow_neg, zpow_ofNat, div_eq_mul_inv]
    have hdiff_pt : ∀ s : ℝ, |φ (x_perp + s • ŷ) - φ (s • ŷ)| ≤
        ((18752 * (geomBound d) ^ 5 * C_reg) / ((2 : ℝ) ^ k) ^ 2) * ‖x_perp‖ := by
      intro s
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := φ)
        (C := (18752 * (geomBound d) ^ 5 * C_reg) / ((2 : ℝ) ^ k) ^ 2) (s := Set.univ)
        (fun z _ ↦ hφ_diff z) (fun z _ ↦ hφ_lip z) convex_univ
        (mem_univ (s • ŷ)) (mem_univ (x_perp + s • ŷ))
      simpa [Real.norm_eq_abs, add_sub_cancel_right] using hmvt
    have hInt1 : (∫ s : ℝ, φ (x_perp + s • ŷ)) = ∫ s in (-R)..R, φ (x_perp + s • ŷ) := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      symm
      refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_
      have hge_s : R ≤ |s| := by
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
        rcases hs with hle | hgt
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hnorm_ge : R ≤ ‖x_perp + s • ŷ‖ := by
        have hsq : R ^ 2 ≤ ‖x_perp + s • ŷ‖ ^ 2 := by
          rw [hpyth s]
          have h1 : R ^ 2 ≤ |s| ^ 2 := pow_le_pow_left₀ hR_pos.le hge_s 2
          rw [sq_abs] at h1
          linarith [sq_nonneg ‖x_perp‖]
        nlinarith [norm_nonneg (x_perp + s • ŷ)]
      simp only [φ, hvan_ge _ hnorm_ge, zero_apply]
    have hInt2 : (∫ s : ℝ, φ (s • ŷ)) = ∫ s in (-R)..R, φ (s • ŷ) := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      symm
      refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_
      have hge_s : R ≤ |s| := by
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
        rcases hs with hle | hgt
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hnorm_ge : R ≤ ‖s • ŷ‖ := by
        rwa [norm_smul, Real.norm_eq_abs, hŷ, mul_one]
      simp only [φ, hvan_ge _ hnorm_ge, zero_apply]
    have hcont1 : Continuous (fun s : ℝ ↦ φ (x_perp + s • ŷ)) := by
      let L : ℝ →L[ℝ] ℝᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) ŷ
      exact hφ_c1.continuous.comp (continuous_const.add L.continuous)
    have hcont2 : Continuous (fun s : ℝ ↦ φ (s • ŷ)) := by
      let L : ℝ →L[ℝ] ℝᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) ŷ
      exact hφ_c1.continuous.comp L.continuous
    have herr : |(∫ s : ℝ, φ (x_perp + s • ŷ)) - ∫ s : ℝ, φ (s • ŷ)| ≤
        4 * (18752 * (geomBound d) ^ 5 * C_reg) * (‖x_perp‖ / (2 : ℝ) ^ k) := by
      rw [hInt1, hInt2, ← intervalIntegral.integral_sub
        (hcont1.intervalIntegrable (-R) R) (hcont2.intervalIntegrable (-R) R)]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := ((18752 * (geomBound d) ^ 5 * C_reg) / ((2 : ℝ) ^ k) ^ 2) * ‖x_perp‖)
        (a := -R) (b := R) (f := fun s : ℝ ↦ φ (x_perp + s • ŷ) - φ (s • ŷ))
        fun s _ ↦ by simpa [Real.norm_eq_abs] using hdiff_pt s
      rw [Real.norm_eq_abs] at hle
      refine hle.trans ?_
      have hlen : |R - -R| = 4 * (2 : ℝ) ^ k := by
        rw [sub_neg_eq_add, abs_of_pos (by linarith)]
        dsimp only [R]; rw [pow_succ]; ring
      rw [hlen]
      have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
      have heq_alg : ((18752 * (geomBound d) ^ 5 * C_reg) / ((2 : ℝ) ^ k) ^ 2) * ‖x_perp‖ *
          (4 * (2 : ℝ) ^ k) =
          4 * (18752 * (geomBound d) ^ 5 * C_reg) * (‖x_perp‖ / (2 : ℝ) ^ k) := by
        field_simp [hne]
      linarith
    have hlo_err := (abs_le.mp herr).1
    change -shellSup ω k - 4 * (18752 * (geomBound d) ^ 5 * C_reg) * (‖x_perp‖ / (2 : ℝ) ^ k) ≤
      ∫ s : ℝ, φ (x_perp + s • ŷ)
    change (∫ s : ℝ, φ (s • ŷ)) = -shellSup ω k at h0_eq
    linarith

/-- **Cohen Proposition 2.2 (`PSH-BM`) in dimensions `d ≥ 2`:**
every compactly supported `IsBMWeight C_reg C_gr ω` admits a continuous plurisubharmonic
majorant-minorant `u` with constants depending only on `d`. -/
theorem exists_psh_bm_of_two_le (hd : 2 ≤ d) :
    ∃ C_d : ℝ, 0 < C_d ∧
      ∀ {C_reg C_gr : ℝ}, 0 < C_reg → 0 < C_gr →
        ∀ {ω : ℝᵈ → ℝ}, IsBMWeight C_reg C_gr ω → HasCompactSupport ω →
          ∃ u : ℂᵈ → ℝ,
            IsPlurisubharmonic u ∧
            (∀ x : ℝᵈ, u (ofRealVec x) ≤ ω x) ∧
            (∀ x : ℝᵈ, ‖x‖ ≤ 2 → u (ofRealVec x) = 0) ∧
            (∀ x₁ x₂ : ℝᵈ,
              |u (ofRealVec x₁) - u (ofRealVec x₂)| ≤ C_d * C_reg * ‖x₁ - x₂‖) ∧
            (∀ x y : ℝᵈ, u (ofRealVec x) ≤ u (mkComplexVec x y) ∧
              u (mkComplexVec x y) ≤ u (ofRealVec x) + C_d * (C_reg + C_gr) * ‖y‖) := by
  let B : ℝ := geomBound d
  have hB : 1 ≤ B := one_le_geomBound d
  let C₁ : ℝ := 18752 * B ^ 5
  have hC₁_ge : 18752 ≤ C₁ := by
    have hB5 : 1 ≤ B ^ 5 := one_le_pow₀ hB
    dsimp only [C₁]; nlinarith
  let C_d : ℝ := 480 * C₁
  refine ⟨C_d, by positivity, ?_⟩
  intro C_reg C_gr hreg hgr ω hω hω_cs
  obtain ⟨R₀, hR₀⟩ := hω_cs.isCompact.isBounded.subset_closedBall (0 : ℝᵈ)
  let R₁ : ℝ := max R₀ 2 + 1
  have hsupp₀ : ∀ x : ℝᵈ, R₁ ≤ ‖x‖ → ω x = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ closedBall (0 : ℝᵈ) R₀ := hR₀ (subset_tsupport ω hne)
    rw [mem_closedBall_zero_iff] at hmem
    linarith [le_max_left R₀ 2]
  obtain ⟨N, hN⟩ := exists_nat_gt R₁
  let K : ℕ := max 1 N
  have hK1 : 1 ≤ K := le_max_left 1 N
  have hR_le_pow : R₁ ≤ (2 : ℝ) ^ K := by
    have hN_le : (N : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_max_right 1 N
    have hlt : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self (n := K)
    linarith
  have hω_sum : ∀ x : ℝᵈ, ω x = ∑ k ∈ Finset.Icc 1 K, shellPiece ω k x := by
    intro x
    by_cases h2 : ‖x‖ ≤ 2
    · rw [hω.zero_on_ball x h2]
      symm
      exact Finset.sum_eq_zero fun k _ ↦ by simp [shellPiece, hω.zero_on_ball x h2]
    · push Not at h2
      by_cases hhi : ‖x‖ ≤ (2 : ℝ) ^ K
      · simp only [shellPiece, ← Finset.sum_mul, sum_dyadicPart_eq_one h2.le hhi, one_mul]
      · push Not at hhi
        have hR : R₁ ≤ ‖x‖ := hR_le_pow.trans hhi.le
        rw [hsupp₀ x hR]
        symm
        exact Finset.sum_eq_zero fun k _ ↦ by simp [shellPiece, hsupp₀ x hR]
  let ωtilde : ℝᵈ → ℝ := fun x ↦ ∑ k ∈ Finset.Icc 1 K, shellEqualized ω k x
  have hωt_cd : ContDiff ℝ (⊤ : ℕ∞) ωtilde :=
    ContDiff.sum fun k _ ↦ contDiff_shellEqualized hω k
  have hωt_c2 : ContDiff ℝ 2 ωtilde := hωt_cd.of_le (by simp)
  have hωt_cs : HasCompactSupport ωtilde :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℝᵈ) ((2 : ℝ) ^ (K + 1))) fun x hx ↦ by
        rw [mem_closedBall_zero_iff]
        by_contra hgt
        push Not at hgt
        refine hx (Finset.sum_eq_zero fun k hk ↦ ?_)
        have hk_le : k ≤ K := (Finset.mem_Icc.mp hk).2
        have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (K + 1) :=
          pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hk_le 1)
        exact shellEqualized_eq_zero_of_norm_ge ω k (hpow.trans hgt.le)
  have hωt_ball : ∀ x : ℝᵈ, ‖x‖ ≤ 2 → ωtilde x = 0 := fun x hx ↦
    Finset.sum_eq_zero fun k hk ↦
      shellEqualized_eq_zero_of_norm_le_two hω (Finset.mem_Icc.mp hk).1 hx
  have hωt_le : ∀ x : ℝᵈ, ωtilde x ≤ ω x := fun x ↦ by
    rw [hω_sum x]
    exact Finset.sum_le_sum fun k hk ↦
      shellEqualized_le_shellPiece hreg hω (Finset.mem_Icc.mp hk).1 x
  -- Total `∑ q_k ≤ 64 * C_gr`.
  have hsum_q : ∑ k ∈ Finset.Icc 1 K, shellSup ω k ≤ 64 * C_gr := by
    let I : ℕ → ℝ := fun j ↦
      ∫ r in ((2 : ℝ) ^ j)..((2 : ℝ) ^ (j + 1)), weightRadialSup ω r / (1 + r ^ 2)
    have hI_nn : ∀ j : ℕ, 0 ≤ I j := fun j ↦ by
      have hab : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
      rw [show I j = ∫ r in Ioc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)),
          weightRadialSup ω r / (1 + r ^ 2) from intervalIntegral.integral_of_le hab]
      refine MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun r hr ↦ ?_
      exact div_nonneg (weightRadialSup_nonneg (by omega) hω.smooth.continuous
        (lt_trans (by positivity) hr.1)) (by positivity)
    have hsum_I : ∑ j ∈ Finset.range (K + 1), I j ≤ C_gr := by
      have hglue : (∑ j ∈ Finset.range (K + 1), I j) =
          ∫ r in (1 : ℝ)..((2 : ℝ) ^ (K + 1)), weightRadialSup ω r / (1 + r ^ 2) := by
        have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
          (f := fun r : ℝ ↦ weightRadialSup ω r / (1 + r ^ 2))
          (a := fun j : ℕ ↦ (2 : ℝ) ^ j) (n := K + 1) fun j _ ↦ by
            have hab : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) :=
              pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
            exact ((continuousOn_weightRadialSup (by omega) hω.smooth.continuous).mono
              fun r hr ↦ by
                rw [Set.uIcc_of_le hab] at hr
                exact lt_of_lt_of_le (by positivity) hr.1).div
              (continuous_const.add (continuous_pow 2)).continuousOn
              (fun r _ ↦ (by positivity : (0 : ℝ) < 1 + r ^ 2).ne') |>.intervalIntegrable
        simpa [I] using h
      rw [hglue, intervalIntegral.integral_of_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))]
      refine (MeasureTheory.setIntegral_mono_set hω.radialSup_integrable ?_ ?_).trans
        hω.growth_bound
      · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr ↦
          div_nonneg (weightRadialSup_nonneg (by omega) hω.smooth.continuous hr) (by positivity))
      · exact Eventually.of_forall fun r hr ↦ lt_trans zero_lt_one hr.1
    have hstep : ∑ k ∈ Finset.Icc 1 K, shellSup ω k ≤
        32 * (∑ k ∈ Finset.Icc 1 K, (I (k - 1) + I k)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hsub1 : (k - 1) + 1 = k := by omega
      have hq := shellSup_le_growth hd hω hk1
      simpa [I, hsub1] using hq
    have hshift1 : ∑ k ∈ Finset.Icc 1 K, I (k - 1) ≤ ∑ j ∈ Finset.range (K + 1), I j := by
      have heq : ∑ k ∈ Finset.Icc 1 K, I (k - 1) = ∑ j ∈ Finset.range K, I j := by
        refine Finset.sum_bij (fun k _ ↦ k - 1) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
          (fun j hj ↦ ?_) (fun k _ ↦ rfl)
        · rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
        · rw [Finset.mem_Icc] at hk₁ hk₂; omega
        · rw [Finset.mem_range] at hj
          exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ K))
        fun j _ _ ↦ hI_nn j
    have hshift2 : ∑ k ∈ Finset.Icc 1 K, I k ≤ ∑ j ∈ Finset.range (K + 1), I j :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2))
        fun j _ _ ↦ hI_nn j
    rw [Finset.sum_add_distrib] at hstep
    linarith
  -- Global derivative bounds `a ≤ 2` for `ωtilde`: `M_reg = 12 * C₁ * C_reg`.
  have hωt_deriv : ∀ a ≤ 2, ∀ x : ℝᵈ,
      ‖iteratedFDeriv ℝ a ωtilde x‖ ≤ (12 * C₁ * C_reg) * (japBracket x) ^ (1 - (a : ℤ)) := by
    intro a ha x
    have hsum_d : iteratedFDeriv ℝ a ωtilde x =
        ∑ k ∈ Finset.Icc 1 K, iteratedFDeriv ℝ a (shellEqualized ω k) x := by
      have h := iteratedFDeriv_sum (𝕜 := ℝ) (u := Finset.Icc 1 K) (i := a)
        (f := fun k ↦ shellEqualized ω k)
        fun k _ ↦ (contDiff_shellEqualized hω k).of_le (by simp)
      exact (congrFun h x).trans (Finset.sum_apply x _ _)
    rw [hsum_d]
    let S := (Finset.Icc 1 K).filter
      fun k ↦ (2 : ℝ) ^ (k - 1) ≤ ‖x‖ ∧ ‖x‖ ≤ (2 : ℝ) ^ (k + 1)
    have hfilter : ∑ k ∈ Finset.Icc 1 K, iteratedFDeriv ℝ a (shellEqualized ω k) x =
        ∑ k ∈ S, iteratedFDeriv ℝ a (shellEqualized ω k) x := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
      rw [Finset.mem_filter, not_and, not_and_or, not_le, not_le] at hnot
      rcases hnot hk with hlt | hgt
      · have hev : shellEqualized ω k =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
          filter_upwards
            [isOpen_ball.mem_nhds (mem_ball_self (by linarith : 0 < (2 : ℝ) ^ (k - 1) - ‖x‖))]
            with z hz
          have hdist : ‖z - x‖ < (2 : ℝ) ^ (k - 1) - ‖x‖ := mem_ball_iff_norm.mp hz
          have htri : ‖z‖ ≤ (2 : ℝ) ^ (k - 1) := by
            have := norm_add_le (z - x) x
            rw [sub_add_cancel] at this
            linarith
          exact shellEqualized_eq_zero_of_norm_le ω (Finset.mem_Icc.mp hk).1 htri
        exact iteratedFDeriv_eq_zero_of_eventually_zero hev a
      · have hev : shellEqualized ω k =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
          filter_upwards
            [isOpen_ball.mem_nhds (mem_ball_self (by linarith : 0 < ‖x‖ - (2 : ℝ) ^ (k + 1)))]
            with z hz
          have hdist : ‖z - x‖ < ‖x‖ - (2 : ℝ) ^ (k + 1) := mem_ball_iff_norm.mp hz
          have htri : (2 : ℝ) ^ (k + 1) ≤ ‖z‖ := by
            have := norm_sub_norm_le x z
            rw [norm_sub_rev] at this
            linarith
          exact shellEqualized_eq_zero_of_norm_ge ω k htri
        exact iteratedFDeriv_eq_zero_of_eventually_zero hev a
    rw [hfilter]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ S, ‖iteratedFDeriv ℝ a (shellEqualized ω k) x‖ ≤
        4 * C₁ * C_reg * (japBracket x) ^ (1 - (a : ℤ)) := by
      intro k hk
      obtain ⟨hk_icc, hlo, hhi⟩ := Finset.mem_filter.mp hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_icc).1
      have h1_le_x : 1 ≤ ‖x‖ := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hlo
      have hjb_lo : ‖x‖ ≤ japBracket x := norm_le_japBracket x
      have hjb_hi : japBracket x ≤ 2 * ‖x‖ := by
        have hsq : 1 + ‖x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by nlinarith
        calc japBracket x = Real.sqrt (1 + ‖x‖ ^ 2) := rfl
          _ ≤ Real.sqrt ((2 * ‖x‖) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = 2 * ‖x‖ := Real.sqrt_sq (by linarith)
      have h2k_eq : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
        have hk' : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hk', pow_succ]
        ring
      have h2k1_eq : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
      have hpow_le : ((2 : ℝ) ^ k) ^ (1 - (a : ℤ)) ≤ 4 * (japBracket x) ^ (1 - (a : ℤ)) := by
        interval_cases a
        · simp only [Nat.cast_zero, sub_zero, zpow_one]; linarith
        · simp only [Nat.cast_one, sub_self, zpow_zero]; norm_num
        · simp only [Nat.cast_ofNat, show (1 : ℤ) - 2 = -1 by norm_num, zpow_neg_one]
          have hjb_le_4 : japBracket x ≤ 4 * (2 : ℝ) ^ k := by linarith
          have hjb_pos : 0 < japBracket x := japBracket_pos x
          have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          rw [inv_le_iff_one_le_mul₀ h2k_pos]
          have : 1 ≤ (4 * (2 : ℝ) ^ k) * (japBracket x)⁻¹ :=
            (le_mul_inv_iff₀ hjb_pos).mpr (by linarith)
          linarith
      calc ‖iteratedFDeriv ℝ a (shellEqualized ω k) x‖
          ≤ C₁ * C_reg * ((2 : ℝ) ^ k) ^ (1 - (a : ℤ)) :=
            norm_iteratedFDeriv_shellEqualized_le hd hreg hω hk1 (by omega) x
        _ ≤ C₁ * C_reg * (4 * (japBracket x) ^ (1 - (a : ℤ))) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = 4 * C₁ * C_reg * (japBracket x) ^ (1 - (a : ℤ)) := by ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_nat : S.card ≤ 3 := active_dyadic_shells_card_le K ‖x‖
    have hcard : (S.card : ℝ) ≤ 3 := by exact_mod_cast hcard_nat
    have hjb_pos : 0 < japBracket x := japBracket_pos x
    have hnn : 0 ≤ 4 * C₁ * C_reg * (japBracket x) ^ (1 - (a : ℤ)) := by positivity
    calc (S.card : ℝ) * (4 * C₁ * C_reg * (japBracket x) ^ (1 - (a : ℤ)))
        ≤ 3 * (4 * C₁ * C_reg * (japBracket x) ^ (1 - (a : ℤ))) :=
          mul_le_mul_of_nonneg_right hcard hnn
      _ = (12 * C₁ * C_reg) * (japBracket x) ^ (1 - (a : ℤ)) := by ring
  -- Radial integral bound for `ωtilde`: `M_rad = 64 * C_gr`.
  have hωt_rad : ∀ u : ℝᵈ, ‖u‖ = 1 → (∫ s : ℝ, |ωtilde (s • u)| / s ^ 2) ≤ 64 * C_gr := by
    intro u hu
    have hpt : ∀ s : ℝ, |ωtilde (s • u)| / s ^ 2 =
        ∑ k ∈ Finset.Icc 1 K, -(shellEqualized ω k (s • u) / s ^ 2) := fun s ↦ by
      have hnp : ωtilde (s • u) ≤ 0 :=
        Finset.sum_nonpos fun k hk ↦ shellEqualized_nonpos hreg hω (Finset.mem_Icc.mp hk).1 _
      rw [abs_of_nonpos hnp, Finset.sum_neg_distrib, ← Finset.sum_div, neg_div]
    have hint_k : ∀ k ∈ Finset.Icc 1 K,
        Integrable (fun s : ℝ ↦ -(shellEqualized ω k (s • u) / s ^ 2)) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
      have hcont : Continuous (fun s : ℝ ↦ -(shellEqualized ω k (s • u) / s ^ 2)) := by
        rw [continuous_iff_continuousAt]
        intro s
        by_cases hs : s = 0
        · subst hs
          have hev : (fun t : ℝ ↦ -(shellEqualized ω k (t • u) / t ^ 2)) =ᶠ[𝓝 (0 : ℝ)]
              fun _ ↦ (0 : ℝ) := by
            filter_upwards
              [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 2))] with t ht
            rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
            have hnorm : ‖t • u‖ ≤ 2 := by
              rw [norm_smul, Real.norm_eq_abs, hu, mul_one]; exact ht.le
            rw [shellEqualized_eq_zero_of_norm_le_two hω hk1 hnorm, zero_div, neg_zero]
          exact continuousAt_const.congr hev.symm
        · let L : ℝ →L[ℝ] ℝᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) u
          exact ((((contDiff_shellEqualized hω k).continuous.comp L.continuous).continuousOn.div
            (continuous_pow 2).continuousOn fun t ht ↦ pow_ne_zero 2 ht).neg).continuousAt
            (isOpen_ne.mem_nhds hs)
      have hcs : HasCompactSupport (fun s : ℝ ↦ -(shellEqualized ω k (s • u) / s ^ 2)) :=
        HasCompactSupport.of_support_subset_isCompact
          (isCompact_Icc (a := -(2 : ℝ) ^ (k + 1)) (b := (2 : ℝ) ^ (k + 1))) fun s hs ↦ by
            by_contra hnot
            have habs : (2 : ℝ) ^ (k + 1) < |s| := by
              rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
              rcases hnot with hlt | hgt
              · rw [abs_of_neg (by linarith)]; linarith
              · rw [abs_of_pos (by linarith)]; linarith
            have hnorm : (2 : ℝ) ^ (k + 1) ≤ ‖s • u‖ := by
              rw [norm_smul, Real.norm_eq_abs, hu, mul_one]; exact habs.le
            exact hs (by
              dsimp only; rw [shellEqualized_eq_zero_of_norm_ge ω k hnorm, zero_div, neg_zero])
      exact hcont.integrable_of_hasCompactSupport hcs
    simp_rw [hpt]
    rw [MeasureTheory.integral_finsetSum _ hint_k]
    have hsum_eq : ∑ k ∈ Finset.Icc 1 K, (∫ s : ℝ, -(shellEqualized ω k (s • u) / s ^ 2)) =
        ∑ k ∈ Finset.Icc 1 K, shellSup ω k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [MeasureTheory.integral_neg,
        integral_shellEqualized_div_sq hω (Finset.mem_Icc.mp hk).1 hu, neg_neg]
    rw [hsum_eq]
    exact hsum_q
  -- Choose `σ := 240 * C₁ * C_reg + 64 * C_gr` and form `u(z) = E ωtilde(z) + σ ‖Im z‖`.
  let σ : ℝ := 240 * C₁ * C_reg + 64 * C_gr
  let u : ℂᵈ → ℝ := fun z ↦ poissonExt ωtilde z + σ * ‖imVec z‖
  have hu_ofReal : ∀ x : ℝᵈ, u (ofRealVec x) = ωtilde x := fun x ↦ by
    have him : imVec (ofRealVec x) = 0 := by ext i; simp
    simp [u, poissonExt_ofRealVec, him]
  -- PSH verification via `isPlurisubharmonic_poissonExt_add_norm_imVec`.
  have hu_psh : IsPlurisubharmonic u := by
    refine isPlurisubharmonic_poissonExt_add_norm_imVec hd hωt_c2 hωt_cs fun x ŷ v_hat
        hŷ hv_hat horth ↦ ?_
    have hsum_d2 : (fun s : ℝ ↦ iteratedFDeriv ℝ 2 ωtilde (x + s • ŷ) ![v_hat, v_hat]) =
        fun s : ℝ ↦ ∑ k ∈ Finset.Icc 1 K,
          iteratedFDeriv ℝ 2 (shellEqualized ω k) (x + s • ŷ) ![v_hat, v_hat] := by
      ext s
      have h := iteratedFDeriv_sum (𝕜 := ℝ) (u := Finset.Icc 1 K) (i := 2)
        (f := fun k ↦ shellEqualized ω k)
        fun k _ ↦ (contDiff_shellEqualized hω k).of_le (by simp)
      rw [congrFun h (x + s • ŷ), Finset.sum_apply]
      simp
    have hint_d2 : ∀ k ∈ Finset.Icc 1 K,
        Integrable (fun s : ℝ ↦
          iteratedFDeriv ℝ 2 (shellEqualized ω k) (x + s • ŷ) ![v_hat, v_hat]) := by
      intro k _
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
      let L : ℝ →L[ℝ] ℝᵈ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) ŷ
      have h2_c2 : ContDiff ℝ 2 (shellEqualized ω k) :=
        (contDiff_shellEqualized hω k).of_le (by simp)
      have h2_cont : Continuous (iteratedFDeriv ℝ 2 (shellEqualized ω k)) :=
        h2_c2.continuous_iteratedFDeriv le_rfl
      have hcont : Continuous (fun s : ℝ ↦
          iteratedFDeriv ℝ 2 (shellEqualized ω k) (x + s • ŷ) ![v_hat, v_hat]) :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℝᵈ) ℝ ![v_hat, v_hat]).continuous.comp
          (h2_cont.comp (continuous_const.add L.continuous))
      have hcs : HasCompactSupport (fun s : ℝ ↦
          iteratedFDeriv ℝ 2 (shellEqualized ω k) (x + s • ŷ) ![v_hat, v_hat]) :=
        HasCompactSupport.of_support_subset_isCompact
          (isCompact_Icc (a := -((2 : ℝ) ^ (k + 1) + ‖x‖ + 1))
            (b := (2 : ℝ) ^ (k + 1) + ‖x‖ + 1)) fun s hs ↦ by
              by_contra hnot
              have habs : (2 : ℝ) ^ (k + 1) + ‖x‖ + 1 < |s| := by
                rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
                rcases hnot with hlt | hgt
                · rw [abs_of_neg (by linarith [norm_nonneg x])]; linarith
                · rw [abs_of_pos (by linarith [norm_nonneg x])]; linarith
              have htri : (2 : ℝ) ^ (k + 1) + 1 < ‖x + s • ŷ‖ := by
                have h1 := norm_add_le (x + s • ŷ) (-x)
                rw [add_neg_cancel_comm, norm_neg, norm_smul, Real.norm_eq_abs, hŷ, mul_one] at h1
                linarith
              have hev : shellEqualized ω k =ᶠ[𝓝 (x + s • ŷ)] fun _ ↦ (0 : ℝ) := by
                filter_upwards
                  [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with w hw
                have hdist : ‖w - (x + s • ŷ)‖ < 1 := mem_ball_iff_norm.mp hw
                have hnorm : (2 : ℝ) ^ (k + 1) ≤ ‖w‖ := by
                  have := norm_sub_norm_le (x + s • ŷ) w
                  rw [norm_sub_rev] at this
                  linarith
                exact shellEqualized_eq_zero_of_norm_ge ω k hnorm
              exact hs (by
                dsimp only; rw [iteratedFDeriv_eq_zero_of_eventually_zero hev 2]
                simp)
      exact hcont.integrable_of_hasCompactSupport hcs
    rw [hsum_d2, MeasureTheory.integral_finsetSum _ hint_d2]
    let S_act := (Finset.Icc 1 K).filter fun k ↦ ‖orthComp ŷ x‖ < (2 : ℝ) ^ (k + 1)
    have hlow_sum : -(∑ k ∈ Finset.Icc 1 K, shellSup ω k) -
        4 * (C₁ * C_reg) * (∑ k ∈ S_act, ‖orthComp ŷ x‖ / (2 : ℝ) ^ k) ≤
        ∑ k ∈ Finset.Icc 1 K,
          ∫ s : ℝ, iteratedFDeriv ℝ 2 (shellEqualized ω k) (x + s • ŷ) ![v_hat, v_hat] := by
      have hterm : ∀ k ∈ Finset.Icc 1 K,
          -shellSup ω k -
            (if ‖orthComp ŷ x‖ < (2 : ℝ) ^ (k + 1) then
              4 * (C₁ * C_reg) * (‖orthComp ŷ x‖ / (2 : ℝ) ^ k) else 0) ≤
          ∫ s : ℝ, iteratedFDeriv ℝ 2 (shellEqualized ω k) (x + s • ŷ) ![v_hat, v_hat] := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hpair := integral_secondDeriv_shellEqualized_ge hd hreg hω hk1 x hŷ hv_hat horth
        by_cases hlt : ‖orthComp ŷ x‖ < (2 : ℝ) ^ (k + 1)
        · simp only [hlt, ↓reduceIte]
          exact hpair.2 hlt
        · simp only [hlt, ↓reduceIte, sub_zero, hpair.1 (not_lt.mp hlt)]
          linarith [shellSup_nonneg hd hreg hω hk1]
      have h1 := Finset.sum_le_sum hterm
      rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_filter,
        ← Finset.mul_sum] at h1
      exact h1
    have htail_le : ∑ k ∈ S_act, ‖orthComp ŷ x‖ / (2 : ℝ) ^ k ≤ 4 :=
      geom_active_tail_sum_le K (norm_nonneg _)
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hpiσ : 64 * C_gr + 16 * C₁ * C_reg ≤ Real.pi * σ := by
      dsimp only [σ]
      nlinarith [show (0 : ℝ) < C₁ * C_reg by positivity, hgr]
    have h4tail : 4 * (C₁ * C_reg) * (∑ k ∈ S_act, ‖orthComp ŷ x‖ / (2 : ℝ) ^ k) ≤
        16 * C₁ * C_reg := by
      nlinarith [show (0 : ℝ) < C₁ * C_reg by positivity]
    linarith
  -- Poisson error bound for `ωtilde`: `|E ωtilde(x + i y) - ωtilde x| ≤ σ ‖y‖`.
  have hdiff : ∀ x y : ℝᵈ, |poissonExt ωtilde (mkComplexVec x y) - ωtilde x| ≤ σ * ‖y‖ := by
    intro x y
    have h := abs_poissonExt_sub_le hωt_c2 hωt_cs hωt_ball
      (by positivity : 0 ≤ 12 * C₁ * C_reg) (by positivity : 0 ≤ 64 * C_gr)
      (fun z ↦ by
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hωt_deriv 0 (by omega) z)
      (fun z ↦ by simpa [norm_iteratedFDeriv_one] using hωt_deriv 1 (by omega) z)
      (fun z ↦ by simpa [zpow_neg_one] using hωt_deriv 2 (by omega) z)
      hωt_rad x y
    have hσ_eq : 20 * (12 * C₁ * C_reg) + 64 * C_gr = σ := by dsimp only [σ]; ring
    rwa [hσ_eq] at h
  refine ⟨u, hu_psh, fun x ↦ by rw [hu_ofReal]; exact hωt_le x,
    fun x hx ↦ by rw [hu_ofReal, hωt_ball x hx], fun x₁ x₂ ↦ ?_, fun x y ↦ ?_⟩
  · rw [hu_ofReal, hu_ofReal]
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := ωtilde)
      (C := 12 * C₁ * C_reg) (s := Set.univ)
      (fun z _ ↦ (hωt_cd.differentiable (by simp)).differentiableAt)
      (fun z _ ↦ by simpa [norm_iteratedFDeriv_one] using hωt_deriv 1 (by omega) z)
      convex_univ (mem_univ x₂) (mem_univ x₁)
    rw [Real.norm_eq_abs] at hmvt
    refine hmvt.trans ?_
    have h12 : 12 * C₁ * C_reg ≤ C_d * C_reg := by dsimp only [C_d]; nlinarith
    exact mul_le_mul_of_nonneg_right h12 (norm_nonneg _)
  · simp only [u, hu_ofReal, imVec_mkComplexVec]
    have hd_abs := abs_le.mp (hdiff x y)
    have h2σ : 2 * σ ≤ C_d * (C_reg + C_gr) := by
      dsimp only [σ, C_d]
      nlinarith
    constructor
    · linarith [hd_abs.1]
    · have hup : poissonExt ωtilde (mkComplexVec x y) + σ * ‖y‖ ≤ ωtilde x + 2 * σ * ‖y‖ := by
        linarith [hd_abs.2]
      exact hup.trans (by
        have := mul_le_mul_of_nonneg_right h2σ (norm_nonneg y)
        linarith)

/-- **Higher-dimensional plurisubharmonic Beurling–Malliavin theorem (`PSH-BM`, Cohen
Proposition 2.2):** for every dimension `d ≥ 1`, there is a constant `C_d > 0` depending only on
`d` such that every compactly supported Kohn–Nirenberg Beurling–Malliavin weight
`ω : ℝᵈ → ℝ≤0` with `IsBMWeight C_reg C_gr ω` admits a continuous plurisubharmonic function
`u : ℂᵈ → ℝ` satisfying:
1. `u(x) ≤ ω(x)` for all `x ∈ ℝᵈ` and `u(x) = 0` for `‖x‖ ≤ 2`,
2. `|u(x₁) - u(x₂)| ≤ C_d · C_reg · ‖x₁ - x₂‖` for all `x₁, x₂ ∈ ℝᵈ`,
3. `u(x) ≤ u(x + i y) ≤ u(x) + C_d · (C_reg + C_gr) · ‖y‖` for all `x, y ∈ ℝᵈ`. -/
theorem exists_psh_bm (hd : 1 ≤ d) :
    ∃ C_d : ℝ, 0 < C_d ∧
      ∀ {C_reg C_gr : ℝ}, 0 < C_reg → 0 < C_gr →
        ∀ {ω : ℝᵈ → ℝ}, IsBMWeight C_reg C_gr ω → HasCompactSupport ω →
          ∃ u : ℂᵈ → ℝ,
            IsPlurisubharmonic u ∧
            (∀ x : ℝᵈ, u (ofRealVec x) ≤ ω x) ∧
            (∀ x : ℝᵈ, ‖x‖ ≤ 2 → u (ofRealVec x) = 0) ∧
            (∀ x₁ x₂ : ℝᵈ,
              |u (ofRealVec x₁) - u (ofRealVec x₂)| ≤ C_d * C_reg * ‖x₁ - x₂‖) ∧
            (∀ x y : ℝᵈ, u (ofRealVec x) ≤ u (mkComplexVec x y) ∧
              u (mkComplexVec x y) ≤ u (ofRealVec x) + C_d * (C_reg + C_gr) * ‖y‖) := by
  by_cases h1 : d = 1
  · subst h1
    refine ⟨64, by norm_num, fun {C_reg C_gr} hreg hgr {ω} hω hω_cs ↦ ?_⟩
    obtain ⟨u, hpsh, hle, hball, hlip, hgrowth⟩ := exists_psh_bm_dim_one hreg hgr hω hω_cs
    refine ⟨u, hpsh, hle, hball, fun x₁ x₂ ↦ (hlip x₁ x₂).trans ?_, fun x y ↦ ?_⟩
    · nlinarith [norm_nonneg (x₁ - x₂)]
    · refine ⟨(hgrowth x y).1, (hgrowth x y).2.trans ?_⟩
      nlinarith [norm_nonneg y]
  · exact exists_psh_bm_of_two_le (by omega)

end MathlibExt.Analysis.Fourier.FractalUncertaintyPSHBM
