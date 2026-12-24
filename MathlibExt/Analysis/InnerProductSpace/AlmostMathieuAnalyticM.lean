/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuKotaniM
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Covering.Besicovitch

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic Phase Extension of the Weyl `m`-Function and Harmonic Two-Constants Continuation

This module implements Sections 3 and 4 of Avila–Jitomirskaya (*Annals of Math.* 170 (2009),
303–342):

1. **Complex-phase operator and large-`Im z` Fourier decay:**
   We express `H_w := S + S⁻¹ + λ e^{2πi w} D_+ + λ e^{-2πi w} D_-` using four fixed operators
   on `ℓ²(ℤ, ℂ)`. For `z.im ≥ 16 + 24 |λ|` and `|Im w| ≤ 1 / (2π)`, a 6-line Neumann-series
   estimate yields `‖cayley(m_+(z, w))‖ ≤ 3`, and a rectangular Cauchy contour shift gives
   uniform exponential Fourier decay `‖c_k(z)‖ ≤ 3 exp(-|k| / 2)`.
2. **Hadamard Three-Circles chaining and AJ09 Theorems 3.1 / 3.2:**
   An elementary 20-line proof of the Hadamard Three-Circles theorem via `AbsMax` chains the
   exponential Fourier decay vertically down from `z.im ≥ 16 + 24 |λ|` to any real energy
   `E₀ ∈ (a₁, b₁)` where `L = 0`, producing joint holomorphic continuation of `M(z, w)` to
   `ball E₀ r₀ × {|Im w| < δ}` (Theorem 3.1) and the analytic `SL(2, ℝ)` conjugacy
   `C_E(x + α) A_E(x + α) C_E(x)⁻¹ = R_{ψ_E(x)}` with strictly decreasing mean rotation angle
   `∫₀¹ ψ_E(x) dx` (Theorem 3.2).
3. **Harmonic two-constants theorem from positive-measure real sets (AJ09 §4):**
   Using the explicit reflected Cauchy-Poisson kernel `Φ_K(z) = H_K(z) + H_K(1 / z)` on the
   upper half-disk, inner regularity, `AbsMax`, and one Hadamard Three-Circles step, we
   propagate smallness (and hence exponential Fourier decay) from any positive-measure real
   subset `A` to a complex ball around a Lebesgue density point `E_* ∈ A`.
-/

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAnalyticM

open Complex Filter MeasureTheory Matrix Topology
open scoped _root_.lp _root_.InnerProduct _root_.InnerProductSpace ENNReal
open MathlibExt.Analysis.InnerProductSpace.BilateralShiftOperator
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuSpectrumLyapunov
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuKotaniM

/-! ## Section 1: Complex-Phase Operator `H_w` and Large-`Im z` Fourier Decay -/

section ComplexPhaseOperator

public theorem diagComplexCLM_mem (v : ℤ → ℂ) (M : ℝ) (_hM : 0 ≤ M)
    (hv : ∀ n, ‖v n‖ ≤ M) (u : EllTwo) : Memℓp (fun n : ℤ => v n * u n) 2 := by
  have hsu : Memℓp (u : ℤ → ℂ) 2 := lp.memℓp u
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hsu ⊢
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (hsu.mul_left (M ^ 2))
  rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [h2]
  have hsq : ‖v n‖ ^ (2 : ℝ) ≤ M ^ 2 := by
    rw [Real.rpow_two]; exact pow_le_pow_left₀ (norm_nonneg _) (hv n) 2
  exact mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg (norm_nonneg _) _)

/-- Complex diagonal multiplication operator on `ℓ²(ℤ, ℂ)` by a bounded sequence `v : ℤ → ℂ`. -/
public noncomputable def diagComplexCLM (v : ℤ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hv : ∀ n, ‖v n‖ ≤ M) : EllTwo →L[ℂ] EllTwo :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨fun n => v n * u n, diagComplexCLM_mem v M hM hv u⟩
      map_add' := fun u w => by
        ext n
        change v n * (u n + w n) = v n * u n + v n * w n
        ring
      map_smul' := fun c u => by
        ext n
        change v n * (c * u n) = c * (v n * u n)
        ring } M fun u => by
    change ‖(⟨fun n => v n * u n, diagComplexCLM_mem v M hM hv u⟩ : EllTwo)‖ ≤ M * ‖u‖
    have hnorm_sq :
        ‖(⟨fun n => v n * u n, diagComplexCLM_mem v M hM hv u⟩ : EllTwo)‖ ^ 2 ≤ (M * ‖u‖) ^ 2 := by
      rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal),
        lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ENNReal).toReal)]
      have h2 : (2 : ENNReal).toReal = 2 := by norm_num
      simp only [h2, one_div]
      have hrp : ∀ s : ℝ, 0 ≤ s → (s ^ (2 : ℝ)⁻¹) ^ (2 : ℕ) = s := fun s hs => by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs]; norm_num
      rw [mul_pow, hrp _ (tsum_nonneg fun _ => by positivity),
        hrp _ (tsum_nonneg fun _ => by positivity), ← tsum_mul_left]
      have hsu : Memℓp (u : ℤ → ℂ) 2 := lp.memℓp u
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hsu
      simp only [h2, Real.rpow_two] at hsu
      simp_rw [Real.rpow_two]
      refine Summable.tsum_le_tsum (fun n => ?_) ?_ (hsu.mul_left (M ^ 2))
      · rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hv n) 2) (sq_nonneg _)
      · exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
          (fun n => by
            rw [norm_mul, mul_pow]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hv n) 2)
              (sq_nonneg _))
          (hsu.mul_left (M ^ 2))
    nlinarith [norm_nonneg (⟨fun n => v n * u n, diagComplexCLM_mem v M hM hv u⟩ : EllTwo),
      mul_nonneg hM (norm_nonneg u)]

private theorem diagComplexCLM_apply (v : ℤ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hv : ∀ n, ‖v n‖ ≤ M) (u : EllTwo) (n : ℤ) :
    diagComplexCLM v M hM hv u n = v n * u n := rfl

private theorem norm_diagComplexCLM_le (v : ℤ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hv : ∀ n, ‖v n‖ ≤ M) : ‖diagComplexCLM v M hM hv‖ ≤ M :=
  LinearMap.mkContinuous_norm_le _ hM _

/-- Fixed unitary diagonal phase operator `(D_+ u)(n) = exp(2πi n α) u(n)`. -/
public noncomputable def diagPhasePlusCLM (α : ℝ) : EllTwo →L[ℂ] EllTwo :=
  diagComplexCLM (fun n => Complex.exp (2 * Real.pi * I * (n : ℂ) * (α : ℂ))) 1 zero_le_one
    fun n => by
      have harg : 2 * Real.pi * I * (n : ℂ) * (α : ℂ) =
          ((2 * Real.pi * (n : ℝ) * α : ℝ) : ℂ) * I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Fixed unitary diagonal phase operator `(D_- u)(n) = exp(-2πi n α) u(n)`. -/
public noncomputable def diagPhaseMinusCLM (α : ℝ) : EllTwo →L[ℂ] EllTwo :=
  diagComplexCLM (fun n => Complex.exp (-(2 * Real.pi * I * (n : ℂ) * (α : ℂ)))) 1 zero_le_one
    fun n => by
      have harg : -(2 * Real.pi * I * (n : ℂ) * (α : ℂ)) =
          ((-(2 * Real.pi * (n : ℝ) * α) : ℝ) : ℂ) * I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Complex-phase almost Mathieu operator `H_w = S + S⁻¹ + λ e^{2πi w} D_+ + λ e^{-2πi w} D_-`. -/
public noncomputable def complexPhaseAMCLM (α coupling : ℝ) (w : ℂ) : EllTwo →L[ℂ] EllTwo :=
  bilateralShiftCLM + bilateralBackwardCLM +
    ((coupling : ℂ) * Complex.exp (2 * Real.pi * I * w)) • diagPhasePlusCLM α +
    ((coupling : ℂ) * Complex.exp (-(2 * Real.pi * I * w))) • diagPhaseMinusCLM α

public theorem complexPhaseAMCLM_add_one (α coupling : ℝ) (w : ℂ) :
    complexPhaseAMCLM α coupling (w + 1) = complexPhaseAMCLM α coupling w := by
  unfold complexPhaseAMCLM
  have h1 : Complex.exp (2 * Real.pi * I * (w + 1)) = Complex.exp (2 * Real.pi * I * w) := by
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have h2 : Complex.exp (-(2 * Real.pi * I * (w + 1))) =
      Complex.exp (-(2 * Real.pi * I * w)) := by
    have harg : -(2 * Real.pi * I * (w + 1)) = -(2 * Real.pi * I * w) - 2 * Real.pi * I := by ring
    rw [harg, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
  rw [h1, h2]

public theorem complexPhaseAMCLM_ofReal (α coupling x : ℝ) :
    complexPhaseAMCLM α coupling (x : ℂ) = almostMathieuCLM α coupling x := by
  ext u n
  simp only [complexPhaseAMCLM, add_apply, smul_apply,
    lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    bilateralShiftCLM_apply, bilateralBackwardCLM_apply, bilateralShiftFun, bilateralBackwardFun,
    diagPhasePlusCLM, diagPhaseMinusCLM, diagComplexCLM_apply, almostMathieuCLM_apply]
  have hcos : ((2 * coupling * Real.cos (2 * Real.pi * (x + (n : ℝ) * α)) : ℝ) : ℂ) =
      (coupling : ℂ) * Complex.exp (2 * Real.pi * I * (x : ℂ)) *
        Complex.exp (2 * Real.pi * I * (n : ℂ) * (α : ℂ)) +
      (coupling : ℂ) * Complex.exp (-(2 * Real.pi * I * (x : ℂ))) *
        Complex.exp (-(2 * Real.pi * I * (n : ℂ) * (α : ℂ))) := by
    rw [mul_assoc (coupling : ℂ), mul_assoc (coupling : ℂ), ← Complex.exp_add, ← Complex.exp_add]
    have ha : 2 * Real.pi * I * (x : ℂ) + 2 * Real.pi * I * (n : ℂ) * (α : ℂ) =
        ((2 * Real.pi * (x + (n : ℝ) * α) : ℝ) : ℂ) * I := by push_cast; ring
    have hb : -(2 * Real.pi * I * (x : ℂ)) + -(2 * Real.pi * I * (n : ℂ) * (α : ℂ)) =
        -(((2 * Real.pi * (x + (n : ℝ) * α) : ℝ) : ℂ) * I) := by push_cast; ring
    rw [ha, hb, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_cos, Complex.cos, neg_mul]
    ring
  linear_combination -(hcos * (u n))

private theorem differentiable_complexPhaseAMCLM (α coupling : ℝ) :
    Differentiable ℂ (complexPhaseAMCLM α coupling) := by
  unfold complexPhaseAMCLM
  have h1 : Differentiable ℂ (fun w : ℂ => (coupling : ℂ) * Complex.exp (2 * Real.pi * I * w)) :=
    (differentiable_const _).mul ((differentiable_const _).mul differentiable_id).cexp
  have h2 : Differentiable ℂ (fun w : ℂ => (coupling : ℂ) * Complex.exp (-(2 * Real.pi * I * w))) :=
    (differentiable_const _).mul (((differentiable_const _).mul differentiable_id).neg).cexp
  exact (((differentiable_const _).add (differentiable_const _)).add
    (h1.smul (differentiable_const _))).add (h2.smul (differentiable_const _))

private theorem norm_complexPhaseAMCLM_le (α coupling : ℝ) {w : ℂ}
    (hw : |w.im| ≤ 1 / (2 * Real.pi)) :
    ‖complexPhaseAMCLM α coupling w‖ ≤ 2 + 6 * |coupling| := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hexp1 : ‖Complex.exp (2 * Real.pi * I * w)‖ ≤ 3 := by
    rw [Complex.norm_exp]
    have hre : (2 * Real.pi * I * w).re = -(2 * Real.pi * w.im) := by
      simp [Complex.mul_re]
    rw [hre]
    have hle : -(2 * Real.pi * w.im) ≤ 1 := by
      have h1 := (abs_le.mp hw).1
      have h2 := mul_le_mul_of_nonneg_left h1 hpi.le
      rw [mul_neg, mul_div_cancel₀ 1 hpi.ne'] at h2
      linarith
    exact (Real.exp_le_exp.mpr hle).trans (by linarith [Real.exp_one_lt_d9])
  have hexp2 : ‖Complex.exp (-(2 * Real.pi * I * w))‖ ≤ 3 := by
    rw [Complex.norm_exp]
    have hre : (-(2 * Real.pi * I * w)).re = 2 * Real.pi * w.im := by
      simp [Complex.mul_re]
    rw [hre]
    have hle : 2 * Real.pi * w.im ≤ 1 := by
      have h1 := (abs_le.mp hw).2
      have h2 := mul_le_mul_of_nonneg_left h1 hpi.le
      rw [mul_div_cancel₀ 1 hpi.ne'] at h2
      linarith
    exact (Real.exp_le_exp.mpr hle).trans (by linarith [Real.exp_one_lt_d9])
  unfold complexPhaseAMCLM
  have h1 := norm_add_le
    ((bilateralShiftCLM (𝕜 := ℂ)) + (bilateralBackwardCLM (𝕜 := ℂ)) +
      ((coupling : ℂ) * Complex.exp (2 * Real.pi * I * w)) • diagPhasePlusCLM α)
    (((coupling : ℂ) * Complex.exp (-(2 * Real.pi * I * w))) • diagPhaseMinusCLM α)
  have h2 := norm_add_le
    ((bilateralShiftCLM (𝕜 := ℂ)) + (bilateralBackwardCLM (𝕜 := ℂ)))
    (((coupling : ℂ) * Complex.exp (2 * Real.pi * I * w)) • diagPhasePlusCLM α)
  have h3 := norm_add_le (bilateralShiftCLM (𝕜 := ℂ)) (bilateralBackwardCLM (𝕜 := ℂ))
  have hs : ‖(bilateralShiftCLM (𝕜 := ℂ))‖ = 1 := norm_bilateralShiftCLM
  have hb : ‖(bilateralBackwardCLM (𝕜 := ℂ))‖ = 1 := norm_bilateralBackwardCLM
  have hp : ‖diagPhasePlusCLM α‖ ≤ 1 := norm_diagComplexCLM_le _ 1 zero_le_one _
  have hm : ‖diagPhaseMinusCLM α‖ ≤ 1 := norm_diagComplexCLM_le _ 1 zero_le_one _
  have ht1 : ‖((coupling : ℂ) * Complex.exp (2 * Real.pi * I * w)) • diagPhasePlusCLM α‖ ≤
      3 * |coupling| := by
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have := mul_le_mul (mul_le_mul_of_nonneg_left hexp1 (abs_nonneg coupling)) hp
      (norm_nonneg _) (by positivity)
    linarith
  have ht2 : ‖((coupling : ℂ) * Complex.exp (-(2 * Real.pi * I * w))) • diagPhaseMinusCLM α‖ ≤
      3 * |coupling| := by
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have := mul_le_mul (mul_le_mul_of_nonneg_left hexp2 (abs_nonneg coupling)) hm
      (norm_nonneg _) (by positivity)
    linarith
  linarith [h1, h2, h3, hs, hb, ht1, ht2]

/-- Threshold `Y₀ := 16 + 24 |λ|` above which the Neumann series gives `‖cayley(m_+)‖ ≤ 3`. -/
public noncomputable def largeImThreshold (coupling : ℝ) : ℝ := 16 + 24 * |coupling|

public theorem largeImThreshold_pos (coupling : ℝ) : 0 < largeImThreshold coupling := by
  unfold largeImThreshold; positivity

/-- Neumann series inverse bound: if `‖T‖ ≤ 1/4`, then `1 - T` is a unit with
`‖(1 - T)⁻¹ - 1‖ ≤ 1/3`. -/
private theorem isUnit_one_sub_and_norm_le {T : EllTwo →L[ℂ] EllTwo} (hT : ‖T‖ ≤ 1 / 4) :
    IsUnit (1 - T) ∧ ‖Ring.inverse (1 - T) - 1‖ ≤ 1 / 3 := by
  have hT_lt : ‖T‖ < 1 := lt_of_le_of_lt hT (by norm_num)
  let u := Units.oneSub T hT_lt
  have hu_val : (u : EllTwo →L[ℂ] EllTwo) = 1 - T := Units.val_oneSub T hT_lt
  have hinv_eq : Ring.inverse (1 - T) = (u⁻¹ : (EllTwo →L[ℂ] EllTwo)ˣ) := by
    rw [← hu_val, Ring.inverse_unit]
  have hdiff : ((u⁻¹ : (EllTwo →L[ℂ] EllTwo)ˣ) : EllTwo →L[ℂ] EllTwo) - 1 =
      T * ((u⁻¹ : (EllTwo →L[ℂ] EllTwo)ˣ) : EllTwo →L[ℂ] EllTwo) := by
    have hmul : (1 - T) * ((u⁻¹ : (EllTwo →L[ℂ] EllTwo)ˣ) : EllTwo →L[ℂ] EllTwo) = 1 := by
      rw [← hu_val]; exact u.mul_inv
    rw [sub_mul, one_mul] at hmul
    calc ((u⁻¹ : (EllTwo →L[ℂ] EllTwo)ˣ) : EllTwo →L[ℂ] EllTwo) - 1
        = ((u⁻¹ : (EllTwo →L[ℂ] EllTwo)ˣ) : EllTwo →L[ℂ] EllTwo) -
            (((u⁻¹ : (EllTwo →L[ℂ] EllTwo)ˣ) : EllTwo →L[ℂ] EllTwo) -
              T * ((u⁻¹ : (EllTwo →L[ℂ] EllTwo)ˣ) : EllTwo →L[ℂ] EllTwo)) := by rw [hmul]
      _ = T * ((u⁻¹ : (EllTwo →L[ℂ] EllTwo)ˣ) : EllTwo →L[ℂ] EllTwo) := by abel
  have h1_le : ‖(1 : EllTwo →L[ℂ] EllTwo)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
  have hnorm_u : ‖((u⁻¹ : (EllTwo →L[ℂ] EllTwo)ˣ) : EllTwo →L[ℂ] EllTwo)‖ ≤ 4 / 3 := by
    have htri : ‖((u⁻¹ : (EllTwo →L[ℂ] EllTwo)ˣ) : EllTwo →L[ℂ] EllTwo)‖ ≤
        ‖(1 : EllTwo →L[ℂ] EllTwo)‖ +
          ‖T * ((u⁻¹ : (EllTwo →L[ℂ] EllTwo)ˣ) : EllTwo →L[ℂ] EllTwo)‖ := by
      calc ‖((u⁻¹ : (EllTwo →L[ℂ] EllTwo)ˣ) : EllTwo →L[ℂ] EllTwo)‖
          = ‖(1 : EllTwo →L[ℂ] EllTwo) +
              (((u⁻¹ : (EllTwo →L[ℂ] EllTwo)ˣ) : EllTwo →L[ℂ] EllTwo) - 1)‖ := by
            rw [add_sub_cancel]
        _ ≤ ‖(1 : EllTwo →L[ℂ] EllTwo)‖ +
              ‖((u⁻¹ : (EllTwo →L[ℂ] EllTwo)ˣ) : EllTwo →L[ℂ] EllTwo) - 1‖ := norm_add_le _ _
        _ = ‖(1 : EllTwo →L[ℂ] EllTwo)‖ +
              ‖T * ((u⁻¹ : (EllTwo →L[ℂ] EllTwo)ˣ) : EllTwo →L[ℂ] EllTwo)‖ := by rw [hdiff]
    have hmul := norm_mul_le T ((u⁻¹ : (EllTwo →L[ℂ] EllTwo)ˣ) : EllTwo →L[ℂ] EllTwo)
    nlinarith [norm_nonneg ((u⁻¹ : (EllTwo →L[ℂ] EllTwo)ˣ) : EllTwo →L[ℂ] EllTwo)]
  refine ⟨hu_val ▸ u.isUnit, ?_⟩
  rw [hinv_eq, hdiff]
  exact (norm_mul_le _ _).trans
    (by nlinarith [norm_nonneg ((u⁻¹ : (EllTwo →L[ℂ] EllTwo)ˣ) : EllTwo →L[ℂ] EllTwo)])

/-- Complex-phase Cayley `m`-function `g(z, w)` for large `Im z` and `|Im w| ≤ 1/(2π)`. -/
private noncomputable def complexPhaseCayley (α coupling : ℝ) (z w : ℂ) : ℂ :=
  let R := Ring.inverse (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - complexPhaseAMCLM α coupling w)
  let u0 := R (unitSiteVec 0) 0
  let u1 := R (unitSiteVec 0) 1
  cayley (-(u1 / u0))

/-- For `z.im ≥ 16 + 24 |λ|`, `w ↦ complexPhaseCayley α coupling z w` is holomorphic on
`{|Im w| < 1/(2π)}`, `1`-periodic, bounded by `3`, and equals `cayleyM α coupling x z` on `ℝ`. -/
private theorem complexPhaseCayley_props (α coupling : ℝ) {z : ℂ}
    (hz : largeImThreshold coupling ≤ z.im) :
    DifferentiableOn ℂ (complexPhaseCayley α coupling z)
      {w : ℂ | |w.im| < 1 / (2 * Real.pi)} ∧
    (∀ w : ℂ, |w.im| ≤ 1 / (2 * Real.pi) → ‖complexPhaseCayley α coupling z w‖ ≤ 3) ∧
    (∀ w : ℂ, complexPhaseCayley α coupling z (w + 1) = complexPhaseCayley α coupling z w) ∧
    (∀ x : ℝ, complexPhaseCayley α coupling z (x : ℂ) = cayleyM α coupling x z) := by
  have hz_pos : 0 < z.im := lt_of_lt_of_le (largeImThreshold_pos coupling) hz
  have hz_norm : largeImThreshold coupling ≤ ‖z‖ := by
    have := Complex.abs_im_le_norm z
    rw [abs_of_pos hz_pos] at this; linarith
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (largeImThreshold_pos coupling) hz_norm)
  have hunit_bd : ∀ w : ℂ, |w.im| ≤ 1 / (2 * Real.pi) →
      let A := algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - complexPhaseAMCLM α coupling w
      let R := Ring.inverse A
      IsUnit A ∧
      ‖R (unitSiteVec 0) 0 - z⁻¹‖ ≤ 1 / (3 * ‖z‖) ∧
      ‖R (unitSiteVec 0) 1‖ ≤ 1 / (3 * ‖z‖) ∧
      2 / (3 * ‖z‖) ≤ ‖R (unitSiteVec 0) 0‖ ∧
      ‖-(R (unitSiteVec 0) 1 / R (unitSiteVec 0) 0)‖ ≤ 1 / 2 := by
    intro w hw
    set T : EllTwo →L[ℂ] EllTwo := z⁻¹ • complexPhaseAMCLM α coupling w
    have hT_le : ‖T‖ ≤ 1 / 4 := by
      rw [norm_smul, norm_inv]
      have hH := norm_complexPhaseAMCLM_le α coupling hw
      have h1 : ‖z‖⁻¹ * ‖complexPhaseAMCLM α coupling w‖ ≤ ‖z‖⁻¹ * (2 + 6 * |coupling|) :=
        mul_le_mul_of_nonneg_left hH (inv_nonneg.mpr (norm_nonneg z))
      have h2 : ‖z‖⁻¹ * (2 + 6 * |coupling|) = (2 + 6 * |coupling|) / ‖z‖ := by ring
      rw [h2] at h1
      refine h1.trans ?_
      rw [div_le_iff₀ (norm_pos_iff.mpr hz_ne)]
      unfold largeImThreshold at hz_norm
      linarith
    obtain ⟨h1T_unit, h1T_diff⟩ := isUnit_one_sub_and_norm_le hT_le
    have hA_eq : algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - complexPhaseAMCLM α coupling w =
        algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z * (1 - T) := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_sub, smul_smul,
        mul_inv_cancel₀ hz_ne, one_smul]
    have hA_unit :
        IsUnit (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - complexPhaseAMCLM α coupling w) := by
      rw [hA_eq]
      exact ((IsUnit.mk0 z hz_ne).map (algebraMap ℂ (EllTwo →L[ℂ] EllTwo))).mul h1T_unit
    have hR_eq :
        Ring.inverse (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - complexPhaseAMCLM α coupling w) =
        z⁻¹ • Ring.inverse (1 - T) := by
      obtain ⟨u, hu⟩ := h1T_unit
      have hsm : (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - complexPhaseAMCLM α coupling w) *
          (z⁻¹ • Ring.inverse (1 - T)) = 1 := by
        rw [hA_eq, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, ← hu,
          Ring.inverse_unit, smul_mul_smul_comm, mul_inv_cancel₀ hz_ne, one_smul, u.mul_inv]
      calc Ring.inverse (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - complexPhaseAMCLM α coupling w)
          = Ring.inverse (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - complexPhaseAMCLM α coupling w) *
              1 := (mul_one _).symm
        _ = Ring.inverse (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - complexPhaseAMCLM α coupling w) *
              ((algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - complexPhaseAMCLM α coupling w) *
                (z⁻¹ • Ring.inverse (1 - T))) := by rw [hsm]
        _ = (Ring.inverse (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - complexPhaseAMCLM α coupling w) *
              (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - complexPhaseAMCLM α coupling w)) *
              (z⁻¹ • Ring.inverse (1 - T)) := by rw [mul_assoc]
        _ = 1 * (z⁻¹ • Ring.inverse (1 - T)) := by rw [Ring.inverse_mul_cancel _ hA_unit]
        _ = z⁻¹ • Ring.inverse (1 - T) := one_mul _
    set R := Ring.inverse (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - complexPhaseAMCLM α coupling w)
    have hvec_diff : ‖R (unitSiteVec 0) - z⁻¹ • unitSiteVec 0‖ ≤ 1 / (3 * ‖z‖) := by
      have heq : R (unitSiteVec 0) - z⁻¹ • unitSiteVec 0 =
          (z⁻¹ • (Ring.inverse (1 - T) - 1)) (unitSiteVec 0) := by
        simp [R, hR_eq, smul_sub]
      rw [heq]
      have h1 := ContinuousLinearMap.le_opNorm (z⁻¹ • (Ring.inverse (1 - T) - 1)) (unitSiteVec 0)
      rw [norm_unitSiteVec, mul_one, norm_smul, norm_inv] at h1
      have h2 : ‖z‖⁻¹ * ‖Ring.inverse (1 - T) - 1‖ ≤ ‖z‖⁻¹ * (1 / 3) :=
        mul_le_mul_of_nonneg_left h1T_diff (inv_nonneg.mpr (norm_nonneg z))
      linarith [show ‖z‖⁻¹ * (1 / 3) = 1 / (3 * ‖z‖) by field_simp [norm_ne_zero_iff.mpr hz_ne]]
    have h0_diff : ‖R (unitSiteVec 0) 0 - z⁻¹‖ ≤ 1 / (3 * ‖z‖) := by
      have heq : R (unitSiteVec 0) 0 - z⁻¹ = (R (unitSiteVec 0) - z⁻¹ • unitSiteVec 0) 0 := by
        simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          unitSiteVec_apply, ↓reduceIte, mul_one]
      rw [heq]
      exact (lp.norm_apply_le_norm (by norm_num) _ 0).trans hvec_diff
    have h1_bd : ‖R (unitSiteVec 0) 1‖ ≤ 1 / (3 * ‖z‖) := by
      have heq : R (unitSiteVec 0) 1 = (R (unitSiteVec 0) - z⁻¹ • unitSiteVec 0) 1 := by
        simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          unitSiteVec_apply, one_ne_zero, ↓reduceIte, mul_zero, sub_zero]
      rw [heq]
      exact (lp.norm_apply_le_norm (by norm_num) _ 1).trans hvec_diff
    have h0_ge : 2 / (3 * ‖z‖) ≤ ‖R (unitSiteVec 0) 0‖ := by
      have htri := norm_sub_norm_le z⁻¹ (R (unitSiteVec 0) 0)
      rw [norm_sub_rev, norm_inv] at htri
      have hrew : ‖z‖⁻¹ - 1 / (3 * ‖z‖) = 2 / (3 * ‖z‖) := by
        field_simp [norm_ne_zero_iff.mpr hz_ne]; ring
      linarith
    have hm_le : ‖-(R (unitSiteVec 0) 1 / R (unitSiteVec 0) 0)‖ ≤ 1 / 2 := by
      rw [norm_neg, norm_div]
      have h0_pos : 0 < ‖R (unitSiteVec 0) 0‖ := lt_of_lt_of_le (by positivity) h0_ge
      rw [div_le_iff₀ h0_pos]
      have hhalf : 1 / (3 * ‖z‖) = 1 / 2 * (2 / (3 * ‖z‖)) := by ring
      linarith
    exact ⟨hA_unit, h0_diff, h1_bd, h0_ge, hm_le⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Holomorphicity on `{|Im w| < 1 / (2π)}`
    intro w hw
    have hw_le : |w.im| ≤ 1 / (2 * Real.pi) := le_of_lt hw
    obtain ⟨hA_unit, _, _, h0_ge, hm_le⟩ := hunit_bd w hw_le
    set Afun : ℂ → (EllTwo →L[ℂ] EllTwo) := fun t =>
      algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - complexPhaseAMCLM α coupling t
    have hA_diff : DifferentiableAt ℂ Afun w :=
      (differentiableAt_const _).sub
        ((differentiable_complexPhaseAMCLM α coupling).differentiableAt)
    have hR_diff : DifferentiableAt ℂ (fun t => Ring.inverse (Afun t)) w := by
      have hcont_A : Continuous Afun :=
        continuous_const.sub (differentiable_complexPhaseAMCLM α coupling).continuous
      have hopen_u : IsOpen {t : ℂ | IsUnit (Afun t)} := Units.isOpen.preimage hcont_A
      have hinv_cont : ContinuousAt Ring.inverse (Afun w) := by
        dsimp only [Afun]
        rw [← hA_unit.unit_spec]
        exact NormedRing.inverse_continuousAt hA_unit.unit
      have hR_cont : ContinuousAt (fun t => Ring.inverse (Afun t)) w :=
        hinv_cont.comp (x := w) hcont_A.continuousAt
      have hhd_A := hA_diff.hasDerivAt
      rw [hasDerivAt_iff_tendsto_slope] at hhd_A
      have hslope_eq : (fun t => slope (fun s => Ring.inverse (Afun s)) w t) =ᶠ[𝓝[≠] w]
          fun t => -(Ring.inverse (Afun t) * slope Afun w t * Ring.inverse (Afun w)) := by
        filter_upwards [nhdsWithin_le_nhds (hopen_u.mem_nhds hA_unit), self_mem_nhdsWithin]
          with t ht hne
        rw [slope_def_module, slope_def_module]
        have hres_id : Ring.inverse (Afun t) - Ring.inverse (Afun w) =
            -(Ring.inverse (Afun t) * (Afun t - Afun w) * Ring.inverse (Afun w)) := by
          have h1 : Ring.inverse (Afun t) * Afun t = 1 := Ring.inverse_mul_cancel _ ht
          have h2 : Afun w * Ring.inverse (Afun w) = 1 := Ring.mul_inverse_cancel _ hA_unit
          calc Ring.inverse (Afun t) - Ring.inverse (Afun w)
              = Ring.inverse (Afun t) * (Afun w * Ring.inverse (Afun w)) -
                  (Ring.inverse (Afun t) * Afun t) * Ring.inverse (Afun w) := by
                rw [h1, h2, mul_one, one_mul]
            _ = -(Ring.inverse (Afun t) * (Afun t - Afun w) * Ring.inverse (Afun w)) := by
                simp only [mul_sub, sub_mul, mul_assoc]; abel
        rw [hres_id, smul_neg, mul_smul_comm, smul_mul_assoc]
      have htend : Tendsto (fun t => slope (fun s => Ring.inverse (Afun s)) w t) (𝓝[≠] w)
          (𝓝 (-(Ring.inverse (Afun w) * deriv Afun w * Ring.inverse (Afun w)))) :=
        Tendsto.congr' hslope_eq.symm
          ((((hR_cont.tendsto.mono_left nhdsWithin_le_nhds).mul hhd_A).mul tendsto_const_nhds).neg)
      exact (hasDerivAt_iff_tendsto_slope.mpr htend).differentiableAt
    have hu_diff : ∀ n : ℤ, DifferentiableAt ℂ
        (fun t => Ring.inverse (Afun t) (unitSiteVec 0) n) w := fun n => by
      have h1 :=
        ((ContinuousLinearMap.apply ℂ EllTwo (unitSiteVec 0)).differentiableAt).comp w hR_diff
      have h2 := (innerSL ℂ (unitSiteVec n)).differentiableAt.comp w h1
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp only [Function.comp_apply, innerSL_apply_apply, inner_unitSiteVec_eq,
        ContinuousLinearMap.apply_apply]
    have h0_ne : Ring.inverse (Afun w) (unitSiteVec 0) 0 ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h0_ge)
    have hm_diff : DifferentiableAt ℂ
        (fun t => -(Ring.inverse (Afun t) (unitSiteVec 0) 1 /
          Ring.inverse (Afun t) (unitSiteVec 0) 0)) w :=
      ((hu_diff 1).div (hu_diff 0) h0_ne).neg
    have hden_ne : -(Ring.inverse (Afun w) (unitSiteVec 0) 1 /
        Ring.inverse (Afun w) (unitSiteVec 0) 0) + I ≠ 0 := by
      have htri := norm_sub_norm_le I (-(-(Ring.inverse (Afun w) (unitSiteVec 0) 1 /
        Ring.inverse (Afun w) (unitSiteVec 0) 0)))
      rw [sub_neg_eq_add, add_comm, norm_neg, Complex.norm_I] at htri
      exact norm_pos_iff.mp (by linarith)
    exact ((hm_diff.sub (differentiableAt_const I)).div
      (hm_diff.add (differentiableAt_const I)) hden_ne).differentiableWithinAt
  · -- Uniform bound `‖complexPhaseCayley α coupling z w‖ ≤ 3`
    intro w hw
    obtain ⟨_, _, _, _, hm_le⟩ := hunit_bd w hw
    set m := -(Ring.inverse (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z -
        complexPhaseAMCLM α coupling w) (unitSiteVec 0) 1 /
      Ring.inverse (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z -
        complexPhaseAMCLM α coupling w) (unitSiteVec 0) 0)
    change ‖cayley m‖ ≤ 3
    unfold cayley
    rw [norm_div]
    have hnum : ‖m - I‖ ≤ 3 / 2 := (norm_sub_le m I).trans (by rw [Complex.norm_I]; linarith)
    have hden : 1 / 2 ≤ ‖m + I‖ := by
      have htri := norm_sub_norm_le I (-m)
      rw [sub_neg_eq_add, add_comm, norm_neg, Complex.norm_I] at htri
      linarith
    rw [div_le_iff₀ (by linarith)]
    linarith
  · -- `1`-periodicity in `w`
    intro w
    simp [complexPhaseCayley, complexPhaseAMCLM_add_one]
  · -- Agreement with `cayleyM` on `ℝ`
    intro x
    unfold complexPhaseCayley cayleyM weylExt weylMPlus resolventVec resolvent
    simp only [hz_pos, ↓reduceIte, complexPhaseAMCLM_ofReal, neg_div]

/-- **Large-`Im z` exponential Fourier decay** by rectangular Cauchy contour shift on
`[0, 1] × [0, ±1 / (4π)]`: for all `z.im ≥ 16 + 24 |λ|` and `k : ℤ`,
`‖∫₀¹ exp(-2πi k x) cayleyM(z, x) dx‖ ≤ 3 * exp (-|k| / 2)`. -/
public theorem norm_fourier_cayleyM_large_im (α coupling : ℝ) {z : ℂ}
    (hz : largeImThreshold coupling ≤ z.im) (k : ℤ) :
    ‖∫ x in (0 : ℝ)..1,
      Complex.exp (-2 * Real.pi * I * (k : ℂ) * (x : ℂ)) * cayleyM α coupling x z‖ ≤
      3 * Real.exp (-(|(k : ℝ)| / 2)) := by
  obtain ⟨hdiff, hbd, hper, hreal⟩ := complexPhaseCayley_props α coupling hz
  set g : ℂ → ℂ := complexPhaseCayley α coupling z
  set η : ℝ := 1 / (4 * Real.pi)
  have hη_pos : 0 < η := by positivity
  have hη_lt : η < 1 / (2 * Real.pi) := by
    dsimp only [η]
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  -- Choose shift sign `s := -η` for `k ≥ 0` and `s := +η` for `k < 0`.
  set s : ℝ := if 0 ≤ k then -η else η
  have hs_abs : |s| = η := by
    dsimp only [s]; split_ifs <;> simp [abs_of_pos hη_pos]
  have hrect_sub : Set.uIcc (0 : ℝ) 1 ×ℂ Set.uIcc 0 s ⊆ {w : ℂ | |w.im| < 1 / (2 * Real.pi)} := by
    intro w hw
    have him : |w.im| ≤ η := by
      dsimp only [s] at hw
      split_ifs at hw
      · rw [Set.uIcc_of_ge (by linarith : -η ≤ 0)] at hw
        exact abs_le.mpr ⟨hw.2.1, hw.2.2.trans hη_pos.le⟩
      · rw [Set.uIcc_of_le hη_pos.le] at hw
        exact abs_le.mpr ⟨by linarith [hw.2.1], hw.2.2⟩
    exact him.trans_lt hη_lt
  set F : ℂ → ℂ := fun w => Complex.exp (-2 * Real.pi * I * (k : ℂ) * w) * g w
  have hF_diff : DifferentiableOn ℂ F (Set.uIcc (0 : ℝ) 1 ×ℂ Set.uIcc 0 s) :=
    ((((differentiable_const _).mul differentiable_id).cexp).differentiableOn).mul
      (hdiff.mono hrect_sub)
  have hF_per : ∀ w : ℂ, F (w + 1) = F w := fun w => by
    dsimp only [F]
    rw [hper w]
    congr 1
    have harg : -2 * Real.pi * I * (k : ℂ) * (w + 1) =
        -2 * Real.pi * I * (k : ℂ) * w + ((-k : ℤ) : ℂ) * (2 * Real.pi * I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
    (0 : ℂ) ((1 : ℂ) + (s : ℂ) * I)
    (by
      have hr1 : (0 : ℂ).re = 0 := by simp
      have hi1 : (0 : ℂ).im = 0 := by simp
      have hr2 : ((1 : ℂ) + (s : ℂ) * I).re = 1 := by simp
      have hi2 : ((1 : ℂ) + (s : ℂ) * I).im = s := by simp
      simpa [hr1, hi1, hr2, hi2] using hF_diff)
  have hvert : (∫ y in (0 : ℝ)..s, F ((1 : ℂ) + (y : ℂ) * I)) =
      ∫ y in (0 : ℝ)..s, F ((0 : ℂ) + (y : ℂ) * I) :=
    intervalIntegral.integral_congr fun y _ => by
      rw [zero_add, add_comm (1 : ℂ), hF_per]
  have hshift : (∫ x in (0 : ℝ)..1, F (x : ℂ)) =
      ∫ x in (0 : ℝ)..1, F ((x : ℂ) + (s : ℂ) * I) := by
    simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_zero, zero_mul, add_zero,
      Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, Complex.add_im, Complex.one_im,
      Complex.mul_im, mul_one, zero_add, Complex.ofReal_one] at hcauchy
    rw [show (∫ y in (0 : ℝ)..s, F (1 + (y : ℂ) * I)) =
        ∫ y in (0 : ℝ)..s, F ((y : ℂ) * I) by simpa using hvert] at hcauchy
    linear_combination hcauchy
  have hreal_eq : (∫ x in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * I * (k : ℂ) * (x : ℂ)) * cayleyM α coupling x z) =
      ∫ x in (0 : ℝ)..1, F (x : ℂ) :=
    intervalIntegral.integral_congr fun x _ => by simp [F, g, hreal x]
  rw [hreal_eq, hshift]
  have hbound : ∀ x ∈ Set.uIoc (0 : ℝ) 1,
      ‖F ((x : ℂ) + (s : ℂ) * I)‖ ≤ 3 * Real.exp (-(|(k : ℝ)| / 2)) := by
    intro x _
    dsimp only [F]
    rw [norm_mul, Complex.norm_exp]
    have hre : (-2 * Real.pi * I * (k : ℂ) * ((x : ℂ) + (s : ℂ) * I)).re =
        2 * Real.pi * (k : ℝ) * s := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]
    have hexp_eq : 2 * Real.pi * (k : ℝ) * s = -(|(k : ℝ)| / 2) := by
      dsimp only [s, η]
      split_ifs with hk
      · have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        rw [abs_of_nonneg hk']; field_simp [Real.pi_ne_zero]; ring
      · push Not at hk
        have hk' : (k : ℝ) < 0 := by exact_mod_cast hk
        rw [abs_of_neg hk']; field_simp [Real.pi_ne_zero]; ring
    rw [hexp_eq]
    have hg_le : ‖g ((x : ℂ) + (s : ℂ) * I)‖ ≤ 3 :=
      hbd _ (by
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, hs_abs]
        exact hη_lt.le)
    have := mul_le_mul_of_nonneg_left hg_le (Real.exp_pos (-(|(k : ℝ)| / 2))).le
    linarith
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa using hle

end ComplexPhaseOperator

/-! ## Section 2: Hadamard Three-Circles Chaining and AJ09 Theorems 3.1 & 3.2 -/

section HadamardAndTheorem3

/-- **Hadamard Three-Circles Theorem** via `Complex.norm_le_of_forall_mem_frontier_norm_le`
applied to `(z - c)^p * f(z)^q` on the open annulus `ball c r₃ \ closedBall c r₁`. -/
public theorem hadamard_three_circles {f : ℂ → ℂ} {c : ℂ} {r₁ r₂ r₃ M₁ M₃ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃)
    (hM₁ : 0 < M₁) (hM₃ : 0 < M₃)
    (hf : DiffContOnCl ℂ f (Metric.ball c r₃))
    (h1 : ∀ z ∈ Metric.closedBall c r₁, ‖f z‖ ≤ M₁)
    (h3 : ∀ z ∈ Metric.closedBall c r₃, ‖f z‖ ≤ M₃) :
    let θ : ℝ := Real.log (r₂ / r₁) / Real.log (r₃ / r₁)
    ∀ z ∈ Metric.closedBall c r₂, ‖f z‖ ≤ M₁ ^ (1 - θ) * M₃ ^ θ := by
  intro θ z hz
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr₁₂
  have hr₃ : 0 < r₃ := lt_trans hr₂ hr₂₃
  have hlog31 : 0 < Real.log (r₃ / r₁) := Real.log_pos (by rw [one_lt_div hr₁]; linarith)
  have hlog21 : 0 < Real.log (r₂ / r₁) := Real.log_pos (by rw [one_lt_div hr₁]; linarith)
  have hθ_pos : 0 < θ := div_pos hlog21 hlog31
  have hθ_lt : θ < 1 := by
    dsimp only [θ]; rw [div_lt_one hlog31]
    exact Real.log_lt_log (div_pos hr₂ hr₁) (by rw [div_lt_div_iff_of_pos_right hr₁]; exact hr₂₃)
  suffices hsph : ∀ w ∈ Metric.sphere c r₂, ‖f w‖ ≤ M₁ ^ (1 - θ) * M₃ ^ θ by
    have hball : DiffContOnCl ℂ f (Metric.ball c r₂) :=
      hf.mono (Metric.ball_subset_ball hr₂₃.le)
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hball
      (fun w hw => hsph w ?_) (by rwa [closure_ball c hr₂.ne'])
    rw [frontier_ball c hr₂.ne'] at hw; exact hw
  intro w hw
  have hw_norm : ‖w - c‖ = r₂ := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
  have hrat_bd : ∀ (p : ℤ) (q : ℕ), 0 < q →
      r₂ ^ p * ‖f w‖ ^ q ≤ max (r₁ ^ p * M₁ ^ q) (r₃ ^ p * M₃ ^ q) := by
    intro p q hq
    set U : Set ℂ := Metric.ball c r₃ \ Metric.closedBall c r₁
    have hU_bdd : Bornology.IsBounded U := Metric.isBounded_ball.subset Set.sdiff_subset
    have hU_cl : closure U ⊆ Metric.closedBall c r₃ \ Metric.ball c r₁ := by
      refine closure_minimal ?_ (Metric.isClosed_closedBall.sdiff Metric.isOpen_ball)
      intro u hu
      exact ⟨Metric.ball_subset_closedBall hu.1, fun h => hu.2 (Metric.ball_subset_closedBall h)⟩
    have hU_fr : frontier U ⊆ Metric.sphere c r₁ ∪ Metric.sphere c r₃ := by
      intro u hu
      have hcl := hU_cl hu.1
      have hU_open : IsOpen U := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
      have hnot : u ∉ U := by have h2 := hu.2; rwa [hU_open.interior_eq] at h2
      by_cases h3' : u ∈ Metric.ball c r₃
      · left
        have hcb : u ∈ Metric.closedBall c r₁ := by
          by_contra hc; exact hnot ⟨h3', hc⟩
        rw [Metric.mem_sphere]; rw [Metric.mem_closedBall] at hcb
        have hnb : ¬ dist u c < r₁ := by simpa [Metric.mem_ball] using hcl.2
        linarith
      · right
        have hcl1 : u ∈ Metric.closedBall c r₃ := hcl.1
        rw [Metric.mem_sphere]; rw [Metric.mem_closedBall] at hcl1; rw [Metric.mem_ball] at h3'
        linarith
    set G : ℂ → ℂ := fun u => (u - c) ^ p * (f u) ^ q
    have hG_diff : DiffContOnCl ℂ G U := by
      have hne_cl : ∀ u ∈ closure U, u - c ≠ 0 := fun u hu h0 => by
        have hcl := hU_cl hu
        have heq : u = c := sub_eq_zero.mp h0
        rw [heq] at hcl
        exact hcl.2 (Metric.mem_ball_self hr₁)
      have hzpow_diff : DifferentiableOn ℂ (fun u => (u - c) ^ p) U := fun u hu =>
        ((differentiableAt_id.sub (differentiableAt_const c)).zpow
          (Or.inl (hne_cl u (subset_closure hu)))).differentiableWithinAt
      have hzpow_cont : ContinuousOn (fun u => (u - c) ^ p) (closure U) :=
        ((continuousOn_id.sub continuousOn_const).zpow₀ p fun u hu => Or.inl (hne_cl u hu))
      have hfq : DiffContOnCl ℂ (fun u => (f u) ^ q) U :=
        ⟨(hf.1.mono Set.sdiff_subset).pow q, (hf.2.mono (closure_mono Set.sdiff_subset)).pow q⟩
      exact ⟨hzpow_diff.mul hfq.1, hzpow_cont.mul hfq.2⟩
    have hG_fr : ∀ u ∈ frontier U, ‖G u‖ ≤ max (r₁ ^ p * M₁ ^ q) (r₃ ^ p * M₃ ^ q) := by
      intro u hu
      dsimp only [G]
      rw [norm_mul, norm_zpow, norm_pow]
      rcases hU_fr hu with hu1 | hu3
      · have hnu : ‖u - c‖ = r₁ := by simpa [Metric.mem_sphere, dist_eq_norm] using hu1
        rw [hnu]
        have hf1 : ‖f u‖ ≤ M₁ := h1 u (Metric.sphere_subset_closedBall hu1)
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hf1 q)
          (zpow_nonneg hr₁.le p)).trans (le_max_left _ _)
      · have hnu : ‖u - c‖ = r₃ := by simpa [Metric.mem_sphere, dist_eq_norm] using hu3
        rw [hnu]
        have hf3 : ‖f u‖ ≤ M₃ := h3 u (Metric.sphere_subset_closedBall hu3)
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hf3 q)
          (zpow_nonneg hr₃.le p)).trans (le_max_right _ _)
    have hw_U : w ∈ closure U := subset_closure ⟨by
      rw [Metric.mem_ball, dist_eq_norm, hw_norm]; exact hr₂₃,
      by rw [Metric.mem_closedBall, dist_eq_norm, hw_norm]; linarith⟩
    have hG_w := Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hG_diff hG_fr hw_U
    simpa [G, norm_mul, norm_zpow, norm_pow, hw_norm] using hG_w
  -- Take logs for any `ε > 0` using density of `ℚ` in `ℝ`.
  by_cases hfw : f w = 0
  · rw [hfw, norm_zero]; positivity
  have hfw_pos : 0 < ‖f w‖ := norm_pos_iff.mpr hfw
  suffices hlog : Real.log ‖f w‖ ≤ (1 - θ) * Real.log M₁ + θ * Real.log M₃ by
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hfw_pos, Real.exp_add, mul_comm (1 - θ), mul_comm θ,
      ← Real.rpow_def_of_pos hM₁, ← Real.rpow_def_of_pos hM₃] at hexp
    exact hexp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set α : ℝ := -Real.log (M₃ / M₁) / Real.log (r₃ / r₁)
  set δ : ℝ := ε / (2 * Real.log (r₃ / r₁))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨r, hr_gt, hr_lt⟩ := exists_rat_btwn (show α < α + δ by linarith)
  have hq_pos : 0 < r.den := r.pos
  have hrat_eq : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
  have hbd := hrat_bd r.num r.den hq_pos
  have hqR : (0 : ℝ) < (r.den : ℝ) := by exact_mod_cast hq_pos
  have hlog_lhs : (r.num : ℝ) * Real.log r₂ + (r.den : ℝ) * Real.log ‖f w‖ ≤
      max ((r.num : ℝ) * Real.log r₁ + (r.den : ℝ) * Real.log M₁)
        ((r.num : ℝ) * Real.log r₃ + (r.den : ℝ) * Real.log M₃) := by
    have hl : 0 < r₂ ^ r.num * ‖f w‖ ^ r.den := mul_pos (zpow_pos hr₂ _) (pow_pos hfw_pos _)
    have h1 : 0 < r₁ ^ r.num * M₁ ^ r.den := mul_pos (zpow_pos hr₁ _) (pow_pos hM₁ _)
    have h3' : 0 < r₃ ^ r.num * M₃ ^ r.den := mul_pos (zpow_pos hr₃ _) (pow_pos hM₃ _)
    have hlg := Real.log_le_log hl hbd
    rw [Real.log_mul (zpow_pos hr₂ _).ne' (pow_pos hfw_pos _).ne',
      Real.log_zpow, Real.log_pow] at hlg
    rcases le_total (r₁ ^ r.num * M₁ ^ r.den) (r₃ ^ r.num * M₃ ^ r.den) with hle | hle
    · rw [max_eq_right hle, Real.log_mul (zpow_pos hr₃ _).ne' (pow_pos hM₃ _).ne',
        Real.log_zpow, Real.log_pow] at hlg
      exact hlg.trans (le_max_right _ _)
    · rw [max_eq_left hle, Real.log_mul (zpow_pos hr₁ _).ne' (pow_pos hM₁ _).ne',
        Real.log_zpow, Real.log_pow] at hlg
      exact hlg.trans (le_max_left _ _)
  have hdiv : (r : ℝ) * Real.log r₂ + Real.log ‖f w‖ ≤
      max ((r : ℝ) * Real.log r₁ + Real.log M₁) ((r : ℝ) * Real.log r₃ + Real.log M₃) := by
    have h1 := div_le_div_of_nonneg_right hlog_lhs hqR.le
    rw [hrat_eq]
    have hl : ((r.num : ℝ) * Real.log r₂ + (r.den : ℝ) * Real.log ‖f w‖) / (r.den : ℝ) =
        (r.num : ℝ) / (r.den : ℝ) * Real.log r₂ + Real.log ‖f w‖ := by field_simp [hqR.ne']
    rw [hl] at h1
    refine h1.trans ?_
    rcases le_total ((r.num : ℝ) * Real.log r₁ + (r.den : ℝ) * Real.log M₁)
        ((r.num : ℝ) * Real.log r₃ + (r.den : ℝ) * Real.log M₃) with hle | hle
    · rw [max_eq_right hle]
      have hr' : ((r.num : ℝ) * Real.log r₃ + (r.den : ℝ) * Real.log M₃) / (r.den : ℝ) =
          (r.num : ℝ) / (r.den : ℝ) * Real.log r₃ + Real.log M₃ := by field_simp [hqR.ne']
      rw [hr']; exact le_max_right _ _
    · rw [max_eq_left hle]
      have hr' : ((r.num : ℝ) * Real.log r₁ + (r.den : ℝ) * Real.log M₁) / (r.den : ℝ) =
          (r.num : ℝ) / (r.den : ℝ) * Real.log r₁ + Real.log M₁ := by field_simp [hqR.ne']
      rw [hr']; exact le_max_left _ _
  have hlog_div31 : Real.log r₃ - Real.log r₁ = Real.log (r₃ / r₁) :=
    (Real.log_div hr₃.ne' hr₁.ne').symm
  have hlog_div21 : Real.log r₂ - Real.log r₁ = Real.log (r₂ / r₁) :=
    (Real.log_div hr₂.ne' hr₁.ne').symm
  have hlog_M : Real.log M₃ - Real.log M₁ = Real.log (M₃ / M₁) :=
    (Real.log_div hM₃.ne' hM₁.ne').symm
  -- Since `r > α`, the `r₃` term dominates the `r₁` term!
  have hmax_eq : (r : ℝ) * Real.log r₁ + Real.log M₁ ≤ (r : ℝ) * Real.log r₃ + Real.log M₃ := by
    have hmul : α * Real.log (r₃ / r₁) < (r : ℝ) * Real.log (r₃ / r₁) :=
      mul_lt_mul_of_pos_right hr_gt hlog31
    have hα_mul : α * Real.log (r₃ / r₁) = -Real.log (M₃ / M₁) := by
      dsimp only [α]; field_simp [hlog31.ne']
    have hrew : (r : ℝ) * Real.log (r₃ / r₁) = (r : ℝ) * Real.log r₃ - (r : ℝ) * Real.log r₁ := by
      rw [← hlog_div31]; ring
    linarith [hα_mul, hrew, hlog_M]
  rw [max_eq_right hmax_eq] at hdiv
  have h32 : Real.log r₃ - Real.log r₂ = (1 - θ) * Real.log (r₃ / r₁) := by
    dsimp only [θ]; field_simp [hlog31.ne']; linarith [hlog_div31, hlog_div21]
  have hα_val : α * (Real.log r₃ - Real.log r₂) + Real.log M₃ =
      (1 - θ) * Real.log M₁ + θ * Real.log M₃ := by
    rw [h32]
    dsimp only [α]
    field_simp [hlog31.ne']
    rw [← hlog_M]; ring
  have hdiff_r : ((r : ℝ) - α) * (Real.log r₃ - Real.log r₂) ≤ ε := by
    have h1 : 0 ≤ Real.log r₃ - Real.log r₂ := by
      rw [h32]; exact mul_nonneg (by linarith) hlog31.le
    have h2 : Real.log r₃ - Real.log r₂ ≤ Real.log (r₃ / r₁) := by
      rw [h32]; nlinarith
    have h3' : ((r : ℝ) - α) * (Real.log r₃ - Real.log r₂) ≤ δ * Real.log (r₃ / r₁) := by
      nlinarith
    have h4 : δ * Real.log (r₃ / r₁) = ε / 2 := by dsimp only [δ]; field_simp [hlog31.ne']
    linarith
  linarith

/-- Reusable vertical Hadamard Three-Circles chaining from `z.im ≥ Y₀` down to `E₀`:
if `f` is holomorphic on `(a₁, b₁) ×ℂ (-r, ∞)` with `‖f‖ ≤ 3` everywhere and
`‖f z‖ ≤ 3 * exp (-η₀)` whenever `z.im ≥ Y₀`, then on `closedBall (E₀ : ℂ) (d / 4)`
we have `‖f z‖ ≤ 3 * exp (-c_chain * η₀)` where `c_chain > 0` depends on `E₀, a₁, b₁, r, Y₀`. -/
private theorem hadamard_vertical_chain {a₁ b₁ r Y₀ E₀ : ℝ}
    (hE₁ : a₁ < E₀) (hE₂ : E₀ < b₁) (hr : 0 < r) (hY₀ : 0 < Y₀) :
    let d : ℝ := min (min (E₀ - a₁) (b₁ - E₀)) r
    ∃ c_chain : ℝ, 0 < c_chain ∧
      ∀ (f : ℂ → ℂ) (η₀ : ℝ), 0 ≤ η₀ →
        DifferentiableOn ℂ f (Set.Ioo a₁ b₁ ×ℂ Set.Ioi (-r)) →
        (∀ z ∈ Set.Ioo a₁ b₁ ×ℂ Set.Ioi (-r), ‖f z‖ ≤ 3) →
        (∀ z ∈ Set.Ioo a₁ b₁ ×ℂ Set.Ioi (-r), Y₀ ≤ z.im → ‖f z‖ ≤ 3 * Real.exp (-η₀)) →
        ∀ z ∈ Metric.closedBall (E₀ : ℂ) (d / 4), ‖f z‖ ≤ 3 * Real.exp (-(c_chain * η₀)) := by
  intro d
  have hd_pos : 0 < d := lt_min (lt_min (by linarith) (by linarith)) hr
  set step : ℝ := d / 4
  have hstep_pos : 0 < step := by positivity
  set N : ℕ := Nat.ceil ((Y₀ + step) / step)
  have hN_ge : Y₀ + step ≤ (N : ℝ) * step := by
    have h1 := Nat.le_ceil ((Y₀ + step) / step)
    have h2 := mul_le_mul_of_nonneg_right h1 hstep_pos.le
    rwa [div_mul_cancel₀ _ hstep_pos.ne'] at h2
  set γ : ℝ := 1 - Real.log ((d / 2) / (d / 4)) / Real.log ((3 * d / 4) / (d / 4))
  have hγ_pos : 0 < γ := by
    have h2 : (d / 2) / (d / 4) = 2 := by field_simp [hd_pos.ne']; ring
    have h3 : (3 * d / 4) / (d / 4) = 3 := by field_simp [hd_pos.ne']
    dsimp only [γ]; rw [h2, h3]
    have hlt : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
    have h3p : 0 < Real.log 3 := Real.log_pos (by norm_num)
    rw [sub_pos, div_lt_one h3p]; exact hlt
  refine ⟨γ ^ N, pow_pos hγ_pos N, fun f η₀ hη₀ hf hbd3 htop => ?_⟩
  -- Induct `j = 0, 1, ..., N` on centers `c_j := E₀ + i * ((N - j) * step)`.
  have hind : ∀ j : ℕ, j ≤ N →
      ∀ z ∈ Metric.closedBall ((E₀ : ℂ) + (((N - j : ℕ) : ℝ) * step : ℝ) * I) step,
        ‖f z‖ ≤ 3 * Real.exp (-(γ ^ j * η₀)) := by
    intro j
    induction j with
    | zero =>
      intro _ z hz
      simp only [Nat.sub_zero, pow_zero, one_mul] at hz ⊢
      have hdist : ‖z - ((E₀ : ℂ) + (((N : ℝ) * step : ℝ) : ℂ) * I)‖ ≤ step := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hre : |z.re - E₀| ≤ step := by
        have := (Complex.abs_re_le_norm _).trans hdist; simpa using this
      have him : |z.im - (N : ℝ) * step| ≤ step := by
        have := (Complex.abs_im_le_norm _).trans hdist; simpa using this
      have hz_im : Y₀ ≤ z.im := by linarith [(abs_le.mp him).1, hN_ge]
      have hz_mem : z ∈ Set.Ioo a₁ b₁ ×ℂ Set.Ioi (-r) := by
        have hd1 : d ≤ E₀ - a₁ := (min_le_left _ _).trans (min_le_left _ _)
        have hd2 : d ≤ b₁ - E₀ := (min_le_left _ _).trans (min_le_right _ _)
        dsimp only [step] at hre
        exact ⟨⟨by linarith [(abs_le.mp hre).1], by linarith [(abs_le.mp hre).2]⟩,
          by change -r < z.im; linarith⟩
      exact htop z hz_mem hz_im
    | succ j ih =>
      intro hj z hz
      have hj_le : j ≤ N := Nat.le_of_succ_le hj
      set y_j : ℝ := ((N - j : ℕ) : ℝ) * step
      set y_next : ℝ := ((N - (j + 1) : ℕ) : ℝ) * step
      have hy_diff : y_j - y_next = step := by
        dsimp only [y_j, y_next]
        have hsub : N - j = (N - (j + 1)) + 1 := by omega
        rw [hsub, Nat.cast_add, Nat.cast_one]; ring
      set c_j : ℂ := (E₀ : ℂ) + (y_j : ℂ) * I
      have hc_ball_sub : Metric.closedBall c_j (3 * d / 4) ⊆ Set.Ioo a₁ b₁ ×ℂ Set.Ioi (-r) := by
        intro u hu
        have hdist : ‖u - c_j‖ ≤ 3 * d / 4 := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hu
        have hre : |u.re - E₀| ≤ 3 * d / 4 := by
          have := (Complex.abs_re_le_norm _).trans hdist; simpa [c_j] using this
        have him : |u.im - y_j| ≤ 3 * d / 4 := by
          have := (Complex.abs_im_le_norm _).trans hdist; simpa [c_j] using this
        have hd1 : d ≤ E₀ - a₁ := (min_le_left _ _).trans (min_le_left _ _)
        have hd2 : d ≤ b₁ - E₀ := (min_le_left _ _).trans (min_le_right _ _)
        have hd3 : d ≤ r := min_le_right _ _
        have hy_nn : 0 ≤ y_j := by positivity
        exact ⟨⟨by linarith [(abs_le.mp hre).1], by linarith [(abs_le.mp hre).2]⟩,
          by change -r < u.im; linarith [(abs_le.mp him).1]⟩
      have hΩ_open : IsOpen (Set.Ioo a₁ b₁ ×ℂ Set.Ioi (-r)) := isOpen_Ioo.reProdIm isOpen_Ioi
      have hdiff_cl : DiffContOnCl ℂ f (Metric.ball c_j (3 * d / 4)) := by
        refine ⟨hf.mono (Metric.ball_subset_closedBall.trans hc_ball_sub), ?_⟩
        rw [closure_ball c_j (by positivity : (3 * d / 4 : ℝ) ≠ 0)]
        exact hf.continuousOn.mono hc_ball_sub
      have hz_in_mid : z ∈ Metric.closedBall c_j (d / 2) := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
        have hshift : ((E₀ : ℂ) + (y_next : ℂ) * I) - c_j = -(step : ℂ) * I := by
          dsimp only [c_j]; rw [← hy_diff]; push_cast; ring
        calc ‖z - c_j‖ = ‖(z - ((E₀ : ℂ) + (y_next : ℂ) * I)) +
              (((E₀ : ℂ) + (y_next : ℂ) * I) - c_j)‖ := by ring_nf
          _ ≤ ‖z - ((E₀ : ℂ) + (y_next : ℂ) * I)‖ +
              ‖((E₀ : ℂ) + (y_next : ℂ) * I) - c_j‖ := norm_add_le _ _
          _ ≤ step + step := by
              rw [hshift, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one,
                Real.norm_eq_abs, abs_of_pos hstep_pos]
              linarith
          _ = d / 2 := by dsimp only [step]; ring
      have h3c := hadamard_three_circles (c := c_j) (r₁ := d / 4) (r₂ := d / 2) (r₃ := 3 * d / 4)
        (M₁ := 3 * Real.exp (-(γ ^ j * η₀))) (M₃ := 3)
        (by positivity) (by linarith) (by linarith) (by positivity) (by norm_num)
        hdiff_cl (ih hj_le) (fun u hu => hbd3 u (hc_ball_sub hu)) z hz_in_mid
      refine h3c.trans_eq ?_
      set θ : ℝ := Real.log ((d / 2) / (d / 4)) / Real.log ((3 * d / 4) / (d / 4))
      have h1θ : 1 - θ = γ := rfl
      rw [h1θ, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (Real.exp_pos _).le,
        mul_right_comm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
        show γ + θ = 1 by dsimp only [γ, θ]; ring, Real.rpow_one,
        ← Real.exp_mul, pow_succ']
      congr 2; ring
  have hfinal := hind N le_rfl
  simpa [Nat.sub_self, step] using hfinal

/-- Fourier coefficient `c_k(z) := ∫₀¹ exp(-2πi k x) f(x, z) dx` of a `1`-periodic function. -/
private noncomputable def periodicFourierCoeff (f : ℝ → ℂ → ℂ) (k : ℤ) (z : ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * I * (k : ℂ) * (x : ℂ)) * f x z

/-- Pointwise Fourier series inversion for a continuous `1`-periodic function with summable
Fourier coefficients. -/
private theorem hasSum_periodic_fourier {f : ℝ → ℂ} (hf : Continuous f)
    (hper : Function.Periodic f 1)
    (hs : Summable fun k : ℤ => ∫ x in (0 : ℝ)..1,
      Complex.exp (-2 * Real.pi * I * (k : ℂ) * (x : ℂ)) * f x) (x : ℝ) :
    HasSum (fun k : ℤ =>
      (∫ t in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)) * f t) *
        Complex.exp (2 * Real.pi * I * (k : ℂ) * (x : ℂ))) (f x) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hf01 : f 0 = f (0 + 1) := (hper 0).symm
  let F : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco (1 : ℝ) 0 f, AddCircle.liftIco_zero_continuous (by simpa using hf01)
      hf.continuousOn⟩
  have hcoeff : ∀ k : ℤ, fourierCoeff F k =
      ∫ t in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)) * f t := by
    intro k
    change fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 f) k = _
    rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral]
    simp only [zero_add, sub_zero, div_one, one_smul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [smul_eq_mul, fourier_coe_apply]
    congr 1; congr 1; push_cast; ring
  have hsF : Summable (fourierCoeff F) := by
    have hfun : fourierCoeff F = fun k : ℤ =>
        ∫ t in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)) * f t :=
      funext hcoeff
    rw [hfun]; exact hs
  have hsum := has_pointwise_sum_fourier_series_of_summable (f := F) hsF (x : AddCircle (1 : ℝ))
  have hFx : F (x : AddCircle (1 : ℝ)) = f x := by
    change AddCircle.liftIco (1 : ℝ) 0 f (x : AddCircle (1 : ℝ)) = f x
    have hfract_coe : ((Int.fract x : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := by
      have hsub : Int.fract x = x - (⌊x⌋ : ℝ) := rfl
      rw [hsub, QuotientAddGroup.mk_sub,
        show ((⌊x⌋ : ℝ) : AddCircle (1 : ℝ)) = ((⌊x⌋ • (1 : ℝ) : ℝ) : AddCircle (1 : ℝ)) by simp,
        QuotientAddGroup.mk_zsmul, AddCircle.coe_period, smul_zero, sub_zero]
    rw [← hfract_coe, AddCircle.liftIco_zero_coe_apply ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩]
    have hper_z : ∀ (n : ℤ) (y : ℝ), f (y + (n : ℝ)) = f y := fun n y => by
      induction n with
      | zero => simp
      | succ m ih =>
        push_cast; rw [show y + ((m : ℝ) + 1) = (y + (m : ℝ)) + 1 by ring, hper]; exact ih
      | pred m ih =>
        push_cast at ih ⊢
        have harg : y + (-(m : ℝ) - 1) + 1 = y + -(m : ℝ) := by ring
        rw [← hper (y + (-(m : ℝ) - 1)), harg]; exact ih
    have hfeq : Int.fract x + (⌊x⌋ : ℝ) = x := by rw [Int.fract]; ring
    exact (hper_z ⌊x⌋ (Int.fract x)).symm.trans (congrArg f hfeq)
  rw [hFx] at hsum
  refine hsum.congr_fun fun k => ?_
  rw [hcoeff k, smul_eq_mul, fourier_coe_apply]
  congr 1; congr 1; push_cast; ring

/-- **Avila–Jitomirskaya (2009) Theorem 3.1:**
whenever `L(E) = 0` on `(a, b)` and `E₀ ∈ (a, b)`, there exist `r₀ > 0`, `δ > 0`, and a
jointly continuous function `M_w : ℂ → ℂ → ℂ` on `ball (E₀ : ℂ) r₀ × {|Im w| < δ}` that is
holomorphic in `z`, holomorphic in `w`, `1`-periodic in `w`, has `Im M_w(z, x) > 0` for real
`x`, agrees with `weylMPlus α coupling x z` for `z.im > 0` and real `x`, satisfies the real
Riccati equation and reflectionlessness on `(E₀ - r₀, E₀ + r₀)`, and has
`d/dE (∫₀¹ (M_w(E, x)).arg dx) = ∫₀¹ (2 * (M_w(E, x)).im)⁻¹ dx > 0` on `(E₀ - r₀, E₀ + r₀)`. -/
public theorem aj09_theorem_3_1 (α coupling : ℝ) {a b E₀ : ℝ}
    (ha : a < E₀) (hb : E₀ < b)
    (hL0 : ∀ E ∈ Set.Ioo a b, lyapunovExponent α coupling E = 0) :
    ∃ (r₀ δ : ℝ) (M_w : ℂ → ℂ → ℂ),
      0 < r₀ ∧ 0 < δ ∧
      (∀ z ∈ Metric.ball (E₀ : ℂ) r₀, DifferentiableOn ℂ (M_w z) {w : ℂ | |w.im| < δ}) ∧
      (∀ w : ℂ, |w.im| < δ → DifferentiableOn ℂ (fun z => M_w z w) (Metric.ball (E₀ : ℂ) r₀)) ∧
      ContinuousOn (fun p : ℂ × ℂ => M_w p.1 p.2)
        (Metric.ball (E₀ : ℂ) r₀ ×ˢ {w : ℂ | |w.im| < δ}) ∧
      (∀ z ∈ Metric.ball (E₀ : ℂ) r₀, ∀ w : ℂ, |w.im| < δ → M_w z (w + 1) = M_w z w) ∧
      (∀ z ∈ Metric.ball (E₀ : ℂ) r₀, ∀ x : ℝ, 0 < z.im →
        M_w z (x : ℂ) = weylMPlus α coupling x z) ∧
      (∀ z ∈ Metric.ball (E₀ : ℂ) r₀, ∀ x : ℝ, 0 < (M_w z (x : ℂ)).im) ∧
      (∀ E ∈ Set.Ioo (E₀ - r₀) (E₀ + r₀), ∀ x : ℝ,
        M_w (E : ℂ) ((x + α : ℝ) : ℂ) + (M_w (E : ℂ) (x : ℂ))⁻¹ =
          (almostMathieuPotential α coupling x 1 : ℂ) - (E : ℂ)) ∧
      (∀ E ∈ Set.Ioo (E₀ - r₀) (E₀ + r₀), ∀ x : ℝ,
        M_w (E : ℂ) (x : ℂ) = (almostMathieuPotential α coupling x 0 : ℂ) - (E : ℂ) -
          starRingEnd ℂ (M_w (E : ℂ) ((-x : ℝ) : ℂ))) ∧
      (∀ E ∈ Set.Ioo (E₀ - r₀) (E₀ + r₀),
        HasDerivAt (fun t : ℝ => ∫ x in (0 : ℝ)..1, (M_w (t : ℂ) (x : ℂ)).arg)
          (∫ x in (0 : ℝ)..1, (2 * (M_w (E : ℂ) (x : ℂ)).im)⁻¹) E ∧
        0 < ∫ x in (0 : ℝ)..1, (2 * (M_w (E : ℂ) (x : ℂ)).im)⁻¹) := by
  classical
  -- Step 1: obtain `M` on `R = (a₁, b₁) × (-r, r)` containing `E₀` from `aj09_theorem_2_2`.
  obtain ⟨a₁, b₁, r, M, _, ha₁', hb₁', _, hr, hM_diff, hM_cont, hM_per, hM_pos, hM_im_pos,
    hM_ricc, hM_refl, hM_arg⟩ :=
    aj09_theorem_2_2 α coupling ha le_rfl hb hL0
  set R : Set ℂ := Set.Ioo a₁ b₁ ×ℂ Set.Ioo (-r) r
  set Ω : Set ℂ := Set.Ioo a₁ b₁ ×ℂ Set.Ioi (-r)
  have hR_open : IsOpen R := isOpen_Ioo.reProdIm isOpen_Ioo
  have hΩ_open : IsOpen Ω := isOpen_Ioo.reProdIm isOpen_Ioi
  -- Glue `cayley (M x z)` on `R` with `cayleyM α coupling x z` on `ℍ` to get `G` on `Ω × ℝ`.
  set G : ℝ → ℂ → ℂ := fun x z => if 0 < z.im then cayleyM α coupling x z else cayley (M x z)
  have hG_eq_R : ∀ x : ℝ, ∀ z ∈ R, G x z = cayley (M x z) := by
    intro x z hz
    dsimp only [G]
    split_ifs with hpos
    · rw [hM_pos x z hz hpos]; simp [cayleyM, weylExt, hpos]
    · rfl
  have hG_eq_H : ∀ x : ℝ, ∀ z : ℂ, 0 < z.im → G x z = cayleyM α coupling x z := fun x z hz => by
    simp [G, hz]
  have hG_lt_one : ∀ x : ℝ, ∀ z ∈ Ω, ‖G x z‖ < 1 := by
    intro x z hz
    dsimp only [G]
    split_ifs with hpos
    · exact norm_cayleyM_lt_one α coupling x hpos.ne'
    · have hzR : z ∈ R := ⟨hz.1, hz.2, by linarith⟩
      exact norm_cayley_lt_one (hM_im_pos x z hzR)
  have hG_diff : ∀ x : ℝ, DifferentiableOn ℂ (G x) Ω := by
    intro x z hz
    by_cases hpos : 0 < z.im
    · have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
      have heq : G x =ᶠ[𝓝 z] cayleyM α coupling x := by
        filter_upwards [hopen.mem_nhds hpos] with w hw
        exact hG_eq_H x w hw
      exact ((differentiableOn_cayleyM_pos α coupling x).differentiableAt
        (hopen.mem_nhds hpos) |>.congr_of_eventuallyEq heq).differentiableWithinAt
    · have hzR : z ∈ R := ⟨hz.1, hz.2, by linarith⟩
      have heq : G x =ᶠ[𝓝 z] fun w => cayley (M x w) := by
        filter_upwards [hR_open.mem_nhds hzR] with w hw
        exact hG_eq_R x w hw
      have hMd := (hM_diff x).differentiableAt (hR_open.mem_nhds hzR)
      have hc := (hMd.sub (differentiableAt_const I)).div (hMd.add (differentiableAt_const I))
        (cayley_add_I_ne_zero (hM_im_pos x z hzR))
      exact (hc.congr_of_eventuallyEq heq).differentiableWithinAt
  have hG_cont : ContinuousOn (fun p : ℂ × ℝ => G p.2 p.1) (Ω ×ˢ Set.univ) := by
    intro p hp
    by_cases hpos : 0 < p.1.im
    · have hopen : IsOpen ({w : ℂ | 0 < w.im} ×ˢ (Set.univ : Set ℝ)) :=
        (isOpen_lt continuous_const Complex.continuous_im).prod isOpen_univ
      have heq : (fun q : ℂ × ℝ => G q.2 q.1) =ᶠ[𝓝 p] fun q => cayleyM α coupling q.2 q.1 := by
        filter_upwards [hopen.mem_nhds ⟨hpos, trivial⟩] with q hq
        exact hG_eq_H q.2 q.1 hq.1
      have hopen_ne : IsOpen ({w : ℂ | w.im ≠ 0} ×ˢ (Set.univ : Set ℝ)) :=
        (isOpen_ne_fun Complex.continuous_im continuous_const).prod isOpen_univ
      have hc := (continuousOn_cayleyM_joint α coupling).continuousAt
        (hopen_ne.mem_nhds ⟨hpos.ne', trivial⟩)
      exact (hc.congr heq.symm).continuousWithinAt
    · have hpR : p.1 ∈ R := ⟨hp.1.1, hp.1.2, by linarith⟩
      have hopen : IsOpen (R ×ˢ (Set.univ : Set ℝ)) := hR_open.prod isOpen_univ
      have heq : (fun q : ℂ × ℝ => G q.2 q.1) =ᶠ[𝓝 p] fun q => cayley (M q.2 q.1) := by
        filter_upwards [hopen.mem_nhds ⟨hpR, trivial⟩] with q hq
        exact hG_eq_R q.2 q.1 hq.1
      have hc := ((hM_cont.sub (continuousOn_const (c := I))).div
        (hM_cont.add (continuousOn_const (c := I)))
        fun q hq => cayley_add_I_ne_zero (hM_im_pos q.2 q.1 hq.1)).continuousAt
        (hopen.mem_nhds ⟨hpR, trivial⟩)
      exact (hc.congr heq.symm).continuousWithinAt
  -- Step 2: Fourier coeffs `c_k(z)` are holomorphic on `Ω`, `‖c_k‖ ≤ 3`, decay for `Im z ≥ Y₀`.
  set c : ℤ → ℂ → ℂ := fun k z => periodicFourierCoeff G k z
  have hc_diff : ∀ k : ℤ, DifferentiableOn ℂ (c k) Ω := by
    intro k z₀ hz₀
    obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp hΩ_open z₀ hz₀
    set ρ' : ℝ := ρ / 2
    have hρ'_pos : 0 < ρ' := half_pos hρ_pos
    have hcb : Metric.closedBall z₀ ρ' ⊆ Ω :=
      (Metric.closedBall_subset_ball (half_lt_self hρ_pos)).trans hball
    -- Use Cauchy's derivative bound `‖deriv (G x) w‖ ≤ 1 / (ρ / 4)` on `ball z₀ (ρ / 4)`!
    set ρ₁ : ℝ := ρ' / 2
    have hρ₁_pos : 0 < ρ₁ := half_pos hρ'_pos
    have hcauchy_bd : ∀ x : ℝ, ∀ w ∈ Metric.ball z₀ ρ₁, ‖deriv (G x) w‖ ≤ 1 / ρ₁ := by
      intro x w hw
      have hcb_w : Metric.closedBall w ρ₁ ⊆ Ω := fun u hu => hcb (by
        rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
        rw [Metric.mem_ball, dist_eq_norm] at hw
        calc ‖u - z₀‖ = ‖(u - w) + (w - z₀)‖ := by ring_nf
          _ ≤ ‖u - w‖ + ‖w - z₀‖ := norm_add_le _ _
          _ ≤ ρ₁ + ρ₁ := by linarith
          _ = ρ' := by dsimp only [ρ₁]; ring)
      have hdiff_w : DiffContOnCl ℂ (G x) (Metric.ball w ρ₁) :=
        ⟨(hG_diff x).mono (Metric.ball_subset_closedBall.trans hcb_w),
          by rw [closure_ball w hρ₁_pos.ne']; exact (hG_diff x).continuousOn.mono hcb_w⟩
      have hbd_sph : ∀ u ∈ Metric.sphere w ρ₁, ‖G x u‖ ≤ 1 := fun u hu =>
        (hG_lt_one x u (hcb_w (Metric.sphere_subset_closedBall hu))).le
      have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ₁_pos hdiff_w hbd_sph
      simpa using h1
    have hcont_G_w : ∀ w ∈ Ω, Continuous fun x : ℝ => G x w := fun w hw =>
      hG_cont.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨hw, trivial⟩
    -- `c k` is holomorphic on `ball z₀ ρ₁` via `hasDerivAt_integral_of_dominated_loc_of_deriv_le`.
    have hder_aem : AEStronglyMeasurable
        (fun x : ℝ => Complex.exp (-2 * Real.pi * I * (k : ℂ) * (x : ℂ)) * deriv (G x) z₀)
        (volume.restrict (Set.Ioc 0 1)) := by
      -- `deriv (G x) z₀ = lim (G x (z₀ + 1/(n+M)) - G x z₀) * (n+M)` is a limit of continuous fns.
      set M₀ : ℕ := Nat.ceil (1 / ρ₁) + 1
      have hM₀ : ∀ n : ℕ, (1 : ℝ) / ((n + M₀ : ℕ) : ℝ) < ρ₁ := fun n => by
        have h1 : 1 / ρ₁ < ((n + M₀ : ℕ) : ℝ) := by
          have hceil := Nat.le_ceil (1 / ρ₁)
          dsimp only [M₀]; push_cast; linarith
        exact (div_lt_iff₀ (by positivity)).mpr (by
          have := mul_lt_mul_of_pos_right h1 hρ₁_pos
          rw [div_mul_cancel₀ 1 hρ₁_pos.ne'] at this
          linarith)
      have hseq_cont : ∀ n : ℕ, Continuous fun x : ℝ =>
          Complex.exp (-2 * Real.pi * I * (k : ℂ) * (x : ℂ)) *
            (((n + M₀ : ℕ) : ℂ) * (G x (z₀ + (((1 : ℝ) / ((n + M₀ : ℕ) : ℝ) : ℝ) : ℂ)) -
              G x z₀)) := fun n => by
        have hmem : z₀ + (((1 : ℝ) / ((n + M₀ : ℕ) : ℝ) : ℝ) : ℂ) ∈ Ω := by
          apply hcb; rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          dsimp only [ρ₁] at hM₀
          linarith [hM₀ n]
        exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          (continuous_const.mul ((hcont_G_w _ hmem).sub (hcont_G_w z₀ hz₀))))
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (fun n => (hseq_cont n).aestronglyMeasurable) ?_
      filter_upwards with x
      have hd := ((hG_diff x).differentiableAt (hΩ_open.mem_nhds hz₀)).hasDerivAt
      rw [hasDerivAt_iff_tendsto_slope] at hd
      have hlim_seq : Tendsto (fun n : ℕ => z₀ + (((1 : ℝ) / ((n + M₀ : ℕ) : ℝ) : ℝ) : ℂ))
          atTop (𝓝[≠] z₀) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + M₀ : ℕ) : ℝ)) atTop (𝓝 0) := by
            have hbase := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
              (tendsto_add_atTop_nat (Nat.ceil (1 / ρ₁)))
            refine hbase.congr fun n => ?_
            simp only [Function.comp_apply, M₀, Nat.cast_add, Nat.cast_one]
            ring_nf
          simpa using tendsto_const_nhds.add (Complex.continuous_ofReal.tendsto 0 |>.comp h0)
        · filter_upwards with n
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero]
          positivity
      have hcomp :=
        (hd.comp hlim_seq).const_mul (Complex.exp (-2 * Real.pi * I * (k : ℂ) * (x : ℂ)))
      refine hcomp.congr fun n => ?_
      simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left]
      have hne : (((n + M₀ : ℕ) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (show (n + M₀ : ℕ) ≠ 0 by omega)
      push_cast; field_simp [hne]
    have hhd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w x => Complex.exp (-2 * Real.pi * I * (k : ℂ) * (x : ℂ)) * G x w)
      (F' := fun w x => Complex.exp (-2 * Real.pi * I * (k : ℂ) * (x : ℂ)) * deriv (G x) w)
      (bound := fun _ => 1 / ρ₁) (Metric.ball_mem_nhds z₀ hρ₁_pos)
      (by
        filter_upwards [Metric.ball_mem_nhds z₀ hρ₁_pos] with w hw
        rw [Set.uIoc_of_le zero_le_one]
        have hwΩ : w ∈ Ω := hcb (Metric.ball_subset_closedBall (Metric.ball_subset_ball
          (half_lt_self hρ'_pos).le hw))
        exact (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          (hcont_G_w w hwΩ)).aestronglyMeasurable))
      (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (hcont_G_w z₀ hz₀)).intervalIntegrable 0 1)
      (by rwa [Set.uIoc_of_le zero_le_one])
      (by
        filter_upwards with x _ w hw
        rw [norm_mul]
        have hexp : ‖Complex.exp (-2 * Real.pi * I * (k : ℂ) * (x : ℂ))‖ = 1 := by
          have harg : -2 * Real.pi * I * (k : ℂ) * (x : ℂ) =
              ((-(2 * Real.pi * (k : ℝ) * x) : ℝ) : ℂ) * I := by push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        rw [hexp, one_mul]
        exact hcauchy_bd x w hw)
      intervalIntegrable_const
      (by
        filter_upwards with x _ w hw
        have hwΩ : w ∈ Ω := hcb (Metric.ball_subset_closedBall (Metric.ball_subset_ball
          (half_lt_self hρ'_pos).le hw))
        exact (((hG_diff x).differentiableAt (hΩ_open.mem_nhds hwΩ)).hasDerivAt).const_mul _)).2
    exact hhd.differentiableAt.differentiableWithinAt
  have hc_bd3 : ∀ k : ℤ, ∀ z ∈ Ω, ‖c k z‖ ≤ 3 := by
    intro k z hz
    have hbd1 : ∀ x ∈ Set.uIoc (0 : ℝ) 1,
        ‖Complex.exp (-2 * Real.pi * I * (k : ℂ) * (x : ℂ)) * G x z‖ ≤ 1 := fun x _ => by
      rw [norm_mul]
      have hexp : ‖Complex.exp (-2 * Real.pi * I * (k : ℂ) * (x : ℂ))‖ = 1 := by
        have harg : -2 * Real.pi * I * (k : ℂ) * (x : ℂ) =
            ((-(2 * Real.pi * (k : ℝ) * x) : ℝ) : ℂ) * I := by push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [hexp, one_mul]
      exact (hG_lt_one x z hz).le
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbd1
    simpa [c, periodicFourierCoeff] using hle.trans (by norm_num : (1 : ℝ) * |1 - 0| ≤ 3)
  have hc_top : ∀ k : ℤ, ∀ z ∈ Ω, largeImThreshold coupling ≤ z.im →
      ‖c k z‖ ≤ 3 * Real.exp (-(|(k : ℝ)| / 2)) := by
    intro k z hz him
    have hz_pos : 0 < z.im := lt_of_lt_of_le (largeImThreshold_pos coupling) him
    have heq : c k z = ∫ x in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * I * (k : ℂ) * (x : ℂ)) * cayleyM α coupling x z :=
      intervalIntegral.integral_congr fun x _ => by rw [hG_eq_H x z hz_pos]
    rw [heq]
    exact norm_fourier_cayleyM_large_im α coupling him k
  -- Step 3: Hadamard vertical chain gives `‖c k z‖ ≤ 3 * exp (-η_* * |k|)` on `closedBall`.
  set d : ℝ := min (min (E₀ - a₁) (b₁ - E₀)) r
  have hd_pos : 0 < d := lt_min (lt_min (by linarith) (by linarith)) hr
  obtain ⟨c_chain, hc_chain_pos, hchain⟩ :=
    hadamard_vertical_chain ha₁' hb₁' hr (largeImThreshold_pos coupling)
  set η_star : ℝ := c_chain / 2
  have hη_star : 0 < η_star := half_pos hc_chain_pos
  have hc_decay : ∀ k : ℤ, ∀ z ∈ Metric.closedBall (E₀ : ℂ) (d / 4),
      ‖c k z‖ ≤ 3 * Real.exp (-(η_star * |(k : ℝ)|)) := by
    intro k z hz
    have h1 := hchain (c k) (|(k : ℝ)| / 2) (by positivity) (hc_diff k) (hc_bd3 k) (hc_top k) z hz
    refine h1.trans_eq ?_
    congr 2; dsimp only [η_star]; ring
  -- Step 4: define `g_w(z, w) := ∑' k, c k z * exp(2πi k w)` on `ball E₀ (d/4) × {|Im w| < δ₁}`.
  set δ₁ : ℝ := η_star / (4 * Real.pi)
  have hδ₁_pos : 0 < δ₁ := by positivity
  have hterm_bd : ∀ k : ℤ, ∀ z ∈ Metric.closedBall (E₀ : ℂ) (d / 4), ∀ w : ℂ, |w.im| ≤ δ₁ →
      ‖c k z * Complex.exp (2 * Real.pi * I * (k : ℂ) * w)‖ ≤
        3 * Real.exp (-(η_star / 2 * |(k : ℝ)|)) := by
    intro k z hz w hw
    rw [norm_mul, Complex.norm_exp]
    have hre : (2 * Real.pi * I * (k : ℂ) * w).re = -(2 * Real.pi * (k : ℝ) * w.im) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hre]
    have hle1 : -(2 * Real.pi * (k : ℝ) * w.im) ≤ η_star / 2 * |(k : ℝ)| := by
      have h1 : |-(2 * Real.pi * (k : ℝ) * w.im)| = 2 * Real.pi * |(k : ℝ)| * |w.im| := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have h2 := le_abs_self (-(2 * Real.pi * (k : ℝ) * w.im))
      rw [h1] at h2
      have h3 : 2 * Real.pi * |(k : ℝ)| * |w.im| ≤ 2 * Real.pi * |(k : ℝ)| * δ₁ :=
        mul_le_mul_of_nonneg_left hw (by positivity)
      have h4 : 2 * Real.pi * |(k : ℝ)| * δ₁ = η_star / 2 * |(k : ℝ)| := by
        dsimp only [δ₁]; field_simp [Real.pi_ne_zero]; ring
      linarith
    have hck := hc_decay k z hz
    have hmul := mul_le_mul hck (Real.exp_le_exp.mpr hle1) (Real.exp_pos _).le (by positivity)
    refine hmul.trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hsum_bound : Summable fun k : ℤ => 3 * Real.exp (-(η_star / 2 * |(k : ℝ)|)) := by
    have hpos_r : Real.exp (-(η_star / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hnn_r : 0 ≤ Real.exp (-(η_star / 2)) := (Real.exp_pos _).le
    have hs_nat : Summable fun n : ℕ => 3 * Real.exp (-(η_star / 2 * (n : ℝ))) := by
      have hrew : (fun n : ℕ => 3 * Real.exp (-(η_star / 2 * (n : ℝ)))) =
          fun n => 3 * (Real.exp (-(η_star / 2))) ^ n := by
        funext n; rw [← Real.exp_nat_mul]; congr 2; ring
      rw [hrew]
      exact (summable_geometric_of_lt_one hnn_r hpos_r).mul_left 3
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
    · exact hs_nat.congr fun n => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    · exact hs_nat.congr fun n => by simp [abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  set g_w : ℂ → ℂ → ℂ := fun z w =>
    ∑' k : ℤ, c k z * Complex.exp (2 * Real.pi * I * (k : ℂ) * w)
  have hg_w_real : ∀ z ∈ Metric.closedBall (E₀ : ℂ) (d / 4), ∀ x : ℝ,
      g_w z (x : ℂ) = G x z := by
    intro z hz x
    have hzΩ : z ∈ Ω := by
      have hdist : ‖z - (E₀ : ℂ)‖ ≤ d / 4 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hre : |z.re - E₀| ≤ d / 4 := by
        have := (Complex.abs_re_le_norm _).trans hdist; simpa using this
      have him : |z.im| ≤ d / 4 := by
        have := (Complex.abs_im_le_norm _).trans hdist; simpa using this
      have hd1 : d ≤ E₀ - a₁ := (min_le_left _ _).trans (min_le_left _ _)
      have hd2 : d ≤ b₁ - E₀ := (min_le_left _ _).trans (min_le_right _ _)
      have hd3 : d ≤ r := min_le_right _ _
      exact ⟨⟨by linarith [(abs_le.mp hre).1], by linarith [(abs_le.mp hre).2]⟩,
        by change -r < z.im; linarith [(abs_le.mp him).1]⟩
    have hcont_x : Continuous fun t : ℝ => G t z :=
      hG_cont.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨hzΩ, trivial⟩
    have hper_x : Function.Periodic (fun t : ℝ => G t z) 1 := fun t => by
      dsimp only [G]; split_ifs with hpos
      · exact cayleyM_phase_add_one α coupling t z
      · simp [hM_per]
    have hs_c : Summable fun k : ℤ => c k z :=
      Summable.of_norm_bounded (g := fun k : ℤ => 3 * Real.exp (-(η_star / 2 * |(k : ℝ)|)))
        hsum_bound fun k => (hc_decay k z hz).trans (by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg (k : ℝ)]))
    exact (hasSum_periodic_fourier hcont_x hper_x hs_c x).tsum_eq
  have hg_w_per : ∀ z w : ℂ, g_w z (w + 1) = g_w z w := fun z w => by
    dsimp only [g_w]
    congr 1; funext k; congr 1
    have harg : 2 * Real.pi * I * (k : ℂ) * (w + 1) =
        2 * Real.pi * I * (k : ℂ) * w + (k : ℂ) * (2 * Real.pi * I) := by ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  -- Joint continuity of `g_w` on `closedBall E₀ (d/4) × {|Im w| ≤ δ₁}` by Weierstrass M-test!
  have hg_w_cont : ContinuousOn (fun p : ℂ × ℂ => g_w p.1 p.2)
      (Metric.closedBall (E₀ : ℂ) (d / 4) ×ˢ {w : ℂ | |w.im| ≤ δ₁}) := by
    have hcb_sub : Metric.closedBall (E₀ : ℂ) (d / 4) ⊆ Ω := fun z hz => by
      have hdist : ‖z - (E₀ : ℂ)‖ ≤ d / 4 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hre : |z.re - E₀| ≤ d / 4 := by
        have := (Complex.abs_re_le_norm _).trans hdist; simpa using this
      have him : |z.im| ≤ d / 4 := by
        have := (Complex.abs_im_le_norm _).trans hdist; simpa using this
      have hd1 : d ≤ E₀ - a₁ := (min_le_left _ _).trans (min_le_left _ _)
      have hd2 : d ≤ b₁ - E₀ := (min_le_left _ _).trans (min_le_right _ _)
      have hd3 : d ≤ r := min_le_right _ _
      exact ⟨⟨by linarith [(abs_le.mp hre).1], by linarith [(abs_le.mp hre).2]⟩,
        by change -r < z.im; linarith [(abs_le.mp him).1]⟩
    refine continuousOn_tsum (fun k => ?_) hsum_bound (fun k p hp => hterm_bd k p.1 hp.1 p.2 hp.2)
    have hc_c : ContinuousOn (fun p : ℂ × ℂ => c k p.1)
        (Metric.closedBall (E₀ : ℂ) (d / 4) ×ˢ {w : ℂ | |w.im| ≤ δ₁}) :=
      ((hc_diff k).continuousOn.mono hcb_sub).comp continuousOn_fst fun p hp => hp.1
    exact hc_c.mul (Complex.continuous_exp.comp
      (continuous_const.mul continuous_snd)).continuousOn
  have hg_w_diff_w : ∀ z ∈ Metric.closedBall (E₀ : ℂ) (d / 4),
      DifferentiableOn ℂ (g_w z) {w : ℂ | |w.im| < δ₁} := by
    intro z hz w₀ hw₀
    have hopen_s : IsOpen {w : ℂ | |w.im| < δ₁} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp hopen_s w₀ hw₀
    set ρ' : ℝ := ρ / 2
    have hρ'_pos : 0 < ρ' := half_pos hρ_pos
    have hsub_s : Metric.ball w₀ ρ' ⊆ {w : ℂ | |w.im| ≤ δ₁} := fun w hw =>
      show |w.im| ≤ δ₁ from le_of_lt (hball (Metric.ball_subset_ball (half_lt_self hρ_pos).le hw))
    have htend : TendstoUniformlyOn
        (fun (s : Finset ℤ) (w : ℂ) => ∑ k ∈ s, c k z * Complex.exp (2 * Real.pi * I * (k : ℂ) * w))
        (g_w z) atTop (Metric.ball w₀ ρ') :=
      tendstoUniformlyOn_tsum hsum_bound fun k w hw => hterm_bd k z hz w (hsub_s hw)
    have hdiff_s : ∀ s : Finset ℤ, DifferentiableOn ℂ
        (fun w => ∑ k ∈ s, c k z * Complex.exp (2 * Real.pi * I * (k : ℂ) * w))
        (Metric.ball w₀ ρ') := fun s =>
      DifferentiableOn.fun_sum fun k _ =>
        ((differentiable_const _).mul
          (((differentiable_const _).mul differentiable_id).cexp)).differentiableOn
    exact ((htend.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall hdiff_s) Metric.isOpen_ball).differentiableAt
        (Metric.ball_mem_nhds w₀ hρ'_pos)).differentiableWithinAt
  have hg_w_diff_z : ∀ w : ℂ, |w.im| ≤ δ₁ →
      DifferentiableOn ℂ (fun z => g_w z w) (Metric.ball (E₀ : ℂ) (d / 4)) := by
    intro w hw
    have hcb_sub : Metric.ball (E₀ : ℂ) (d / 4) ⊆ Ω := fun z hz => by
      have hdist : ‖z - (E₀ : ℂ)‖ < d / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hre : |z.re - E₀| < d / 4 := by
        have := (Complex.abs_re_le_norm _).trans_lt hdist; simpa using this
      have him : |z.im| < d / 4 := by
        have := (Complex.abs_im_le_norm _).trans_lt hdist; simpa using this
      have hd1 : d ≤ E₀ - a₁ := (min_le_left _ _).trans (min_le_left _ _)
      have hd2 : d ≤ b₁ - E₀ := (min_le_left _ _).trans (min_le_right _ _)
      have hd3 : d ≤ r := min_le_right _ _
      exact ⟨⟨by linarith [(abs_lt.mp hre).1], by linarith [(abs_lt.mp hre).2]⟩,
        by change -r < z.im; linarith [(abs_lt.mp him).1]⟩
    have htend : TendstoUniformlyOn
        (fun (s : Finset ℤ) (z : ℂ) => ∑ k ∈ s, c k z * Complex.exp (2 * Real.pi * I * (k : ℂ) * w))
        (fun z => g_w z w) atTop (Metric.ball (E₀ : ℂ) (d / 4)) :=
      tendstoUniformlyOn_tsum hsum_bound fun k z hz =>
        hterm_bd k z (Metric.ball_subset_closedBall hz) w hw
    have hdiff_s : ∀ s : Finset ℤ, DifferentiableOn ℂ
        (fun z => ∑ k ∈ s, c k z * Complex.exp (2 * Real.pi * I * (k : ℂ) * w))
        (Metric.ball (E₀ : ℂ) (d / 4)) := fun s =>
      DifferentiableOn.fun_sum fun k _ =>
        ((hc_diff k).mono hcb_sub).mul (differentiableOn_const _)
    exact htend.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall hdiff_s) Metric.isOpen_ball
  -- Step 5: shrink `r₀ ≤ d/4` and `δ ≤ δ₁` so `‖g_w z w‖ < 1` on `ball E₀ r₀ × {|Im w| < δ}`.
  have hlt1_E0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖g_w (E₀ : ℂ) (x : ℂ)‖ < 1 := fun x _ => by
    rw [hg_w_real (E₀ : ℂ) (Metric.mem_closedBall_self (by positivity)) x]
    have hE0_Ω : (E₀ : ℂ) ∈ Ω := ⟨by simpa using ⟨ha₁', hb₁'⟩, by change -r < 0; linarith⟩
    exact hG_lt_one x (E₀ : ℂ) hE0_Ω
  have hK_cpt :
      IsCompact (({(E₀ : ℂ)} : Set ℂ) ×ˢ ((Complex.ofReal : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1)) :=
    isCompact_singleton.prod (isCompact_Icc.image Complex.continuous_ofReal)
  have hK_sub : ({(E₀ : ℂ)} ×ˢ ((Complex.ofReal : ℝ → ℂ) '' Set.Icc (0 : ℝ) 1)) ⊆
      Metric.closedBall (E₀ : ℂ) (d / 4) ×ˢ {w : ℂ | |w.im| ≤ δ₁} := by
    rintro ⟨z, w⟩ ⟨hz, ⟨x, hx, rfl⟩⟩
    rw [Set.mem_singleton_iff] at hz; subst hz
    exact ⟨Metric.mem_closedBall_self (by positivity), by simp [hδ₁_pos.le]⟩
  -- For each `x ∈ [0, 1]`, pick `ρ_x > 0` with `‖g_w‖ < 1` on `ball E₀ ρ_x × ball x ρ_x`.
  have hloc_lt1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ ρ > 0, ρ ≤ min (d / 4) δ₁ ∧
      ∀ z ∈ Metric.ball (E₀ : ℂ) ρ, ∀ w ∈ Metric.ball (x : ℂ) ρ, ‖g_w z w‖ < 1 := by
    intro x hx
    have hopen_dom : IsOpen (Metric.ball (E₀ : ℂ) (d / 4) ×ˢ {w : ℂ | |w.im| < δ₁}) :=
      Metric.isOpen_ball.prod
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
    have hcont_at : ContinuousAt (fun p : ℂ × ℂ => ‖g_w p.1 p.2‖) ((E₀ : ℂ), (x : ℂ)) :=
      ((hg_w_cont.mono
        (Set.prod_mono Metric.ball_subset_closedBall
          fun w hw => show |w.im| ≤ δ₁ from le_of_lt hw)).continuousAt
        (hopen_dom.mem_nhds ⟨Metric.mem_ball_self (by positivity), by simp [hδ₁_pos]⟩)).norm
    have hlt := hlt1_E0 x hx
    have hopen_lt : {p : ℂ × ℂ | ‖g_w p.1 p.2‖ < 1} ∈ 𝓝 ((E₀ : ℂ), (x : ℂ)) :=
      hcont_at.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt)
    rw [Metric.mem_nhds_iff] at hopen_lt
    obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := hopen_lt
    refine ⟨min ρ₁ (min (d / 4) δ₁), lt_min hρ₁_pos (lt_min (by positivity) hδ₁_pos),
      min_le_right _ _, fun z hz w hw => ?_⟩
    exact hρ₁ (show (z, w) ∈ Metric.ball ((E₀ : ℂ), (x : ℂ)) ρ₁ by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _),
        lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_left _ _)⟩)
  choose ρx hρx_pos hρx_le hρx_lt using hloc_lt1
  let Ucov : {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1} → Set ℝ := fun p => Metric.ball p.1 (ρx p.1 p.2 / 2)
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ p : {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1}, Ucov p := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hρx_pos x hx))⟩
  obtain ⟨s_fin, hs_fin⟩ :=
    isCompact_Icc.elim_finite_subcover Ucov (fun _ => Metric.isOpen_ball) hcov
  have hs_ne : s_fin.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hs_fin (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩); simp [h] at this
  set ρ_min : ℝ := s_fin.inf' hs_ne fun p => ρx p.1 p.2
  have hρ_min_pos : 0 < ρ_min := (Finset.lt_inf'_iff hs_ne).mpr fun p _ => hρx_pos p.1 p.2
  set r₀ : ℝ := min (ρ_min / 2) (min (d / 4) δ₁)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hρ_min_pos) (lt_min (by positivity) hδ₁_pos)
  set δ : ℝ := r₀
  have hδ_pos : 0 < δ := hr₀_pos
  have hr₀_le_d4 : r₀ ≤ d / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_δ₁ : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hg_w_lt1 : ∀ z ∈ Metric.ball (E₀ : ℂ) r₀, ∀ w : ℂ, |w.im| < δ → ‖g_w z w‖ < 1 := by
    intro z hz w hw
    -- Shift `w` by `-⌊w.re⌋` so its real part lies in `[0, 1]`.
    set w' : ℂ := w - ((⌊w.re⌋ : ℝ) : ℂ)
    have hper_z : ∀ (n : ℤ) (u : ℂ), g_w z (u + (n : ℂ)) = g_w z u := fun n u => by
      induction n with
      | zero => simp
      | succ m ih =>
        push_cast; rw [show u + ((m : ℂ) + 1) = (u + (m : ℂ)) + 1 by ring, hg_w_per]; exact ih
      | pred m ih =>
        push_cast at ih ⊢
        have harg : u + (-(m : ℂ) - 1) + 1 = u + -(m : ℂ) := by ring
        rw [← hg_w_per z (u + (-(m : ℂ) - 1)), harg]; exact ih
    have heq : g_w z w = g_w z w' := by
      have hw_eq : w' + ((⌊w.re⌋ : ℤ) : ℂ) = w := by dsimp only [w']; push_cast; ring
      rw [← hw_eq, hper_z]
    rw [heq]
    have hw'_re : w'.re ∈ Set.Icc (0 : ℝ) 1 := by
      have hre : w'.re = Int.fract w.re := by
        dsimp only [w']; rw [Complex.sub_re, Complex.ofReal_re, Int.fract]
      rw [hre]; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have hw'_im : |w'.im| < δ := by simpa [w'] using hw
    obtain ⟨p, hp, hwp⟩ := Set.mem_iUnion₂.mp (hs_fin hw'_re)
    have hρp : ρ_min ≤ ρx p.1 p.2 :=
      Finset.inf'_le (fun q : {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1} => ρx q.1 q.2) hp
    have hz_p : z ∈ Metric.ball (E₀ : ℂ) (ρx p.1 p.2) :=
      Metric.ball_subset_ball ((min_le_left _ _).trans (by linarith)) hz
    have hw_p : w' ∈ Metric.ball (p.1 : ℂ) (ρx p.1 p.2) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hre_d : |w'.re - p.1| < ρx p.1 p.2 / 2 := by
        simpa [Ucov, Metric.mem_ball, Real.dist_eq] using hwp
      have htri := Complex.norm_le_abs_re_add_abs_im (w' - (p.1 : ℂ))
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
        sub_zero] at htri
      have hδ_le : δ ≤ ρx p.1 p.2 / 2 := (min_le_left _ _).trans (by linarith)
      linarith
    exact hρx_lt p.1 p.2 z hz_p w' hw_p
  -- Step 6: define `M_w z w := I * (1 + g_w z w) / (1 - g_w z w)` and read off all properties!
  set M_w : ℂ → ℂ → ℂ := fun z w => I * (1 + g_w z w) / (1 - g_w z w)
  have h1_sub_ne : ∀ z ∈ Metric.ball (E₀ : ℂ) r₀, ∀ w : ℂ, |w.im| < δ → 1 - g_w z w ≠ 0 := by
    intro z hz w hw h0
    have h1 : g_w z w = 1 := by linear_combination -h0
    have hlt := hg_w_lt1 z hz w hw
    rw [h1, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hball_R : Metric.ball (E₀ : ℂ) r₀ ⊆ R := fun z hz => by
    have hdist : ‖z - (E₀ : ℂ)‖ < d / 4 :=
      lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_eq_norm] using hz) hr₀_le_d4
    have hre : |z.re - E₀| < d / 4 := by
      have := (Complex.abs_re_le_norm (z - (E₀ : ℂ))).trans_lt hdist; simpa using this
    have him : |z.im| < d / 4 := by
      have := (Complex.abs_im_le_norm (z - (E₀ : ℂ))).trans_lt hdist; simpa using this
    have hd1 : d ≤ E₀ - a₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hd2 : d ≤ b₁ - E₀ := (min_le_left _ _).trans (min_le_right _ _)
    have hd3 : d ≤ r := min_le_right _ _
    exact ⟨⟨by linarith [(abs_lt.mp hre).1], by linarith [(abs_lt.mp hre).2]⟩,
      ⟨by linarith [(abs_lt.mp him).1], by linarith [(abs_lt.mp him).2]⟩⟩
  have hMw_eq_M : ∀ z ∈ Metric.ball (E₀ : ℂ) r₀, ∀ x : ℝ, M_w z (x : ℂ) = M x z := by
    intro z hz x
    dsimp only [M_w]
    rw [hg_w_real z (Metric.ball_subset_closedBall (Metric.ball_subset_ball hr₀_le_d4 hz)) x,
      hG_eq_R x z (hball_R hz)]
    exact cayley_inv (hM_im_pos x z (hball_R hz))
  have hIoo_sub : Set.Ioo (E₀ - r₀) (E₀ + r₀) ⊆ Set.Ioo a₁ b₁ := fun E hE => by
    have hmem : (E : ℂ) ∈ Metric.ball (E₀ : ℂ) r₀ := by
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_sub_lt_iff]
      exact ⟨by linarith [hE.2], by linarith [hE.1]⟩
    simpa using (hball_R hmem).1
  have hE_ball : ∀ E ∈ Set.Ioo (E₀ - r₀) (E₀ + r₀), (E : ℂ) ∈ Metric.ball (E₀ : ℂ) r₀ :=
    fun E hE => by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_sub_lt_iff]
    exact ⟨by linarith [hE.2], by linarith [hE.1]⟩
  refine ⟨r₀, δ, M_w, hr₀_pos, hδ_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz w hw
    have hd := (hg_w_diff_w z
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball hr₀_le_d4 hz))).differentiableAt
      ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds
        (lt_of_lt_of_le hw hδ_le_δ₁))
    exact (((differentiableAt_const I).mul ((differentiableAt_const 1).add hd)).div
      ((differentiableAt_const 1).sub hd) (h1_sub_ne z hz w hw)).differentiableWithinAt
  · intro w hw z hz
    have hd := (hg_w_diff_z w (le_of_lt (lt_of_lt_of_le hw hδ_le_δ₁))).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hr₀_le_d4 hz))
    exact (((differentiableAt_const I).mul ((differentiableAt_const 1).add hd)).div
      ((differentiableAt_const 1).sub hd) (h1_sub_ne z hz w hw)).differentiableWithinAt
  · have hsub : Metric.ball (E₀ : ℂ) r₀ ×ˢ {w : ℂ | |w.im| < δ} ⊆
        Metric.closedBall (E₀ : ℂ) (d / 4) ×ˢ {w : ℂ | |w.im| ≤ δ₁} :=
      Set.prod_mono
        (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr₀_le_d4))
        fun w hw => le_of_lt (lt_of_lt_of_le hw hδ_le_δ₁)
    have hc := hg_w_cont.mono hsub
    exact (continuousOn_const.mul (continuousOn_const.add hc)).div
      (continuousOn_const.sub hc) fun p hp => h1_sub_ne p.1 hp.1 p.2 hp.2
  · intro z _ w _; simp [M_w, hg_w_per]
  · intro z hz x him; rw [hMw_eq_M z hz x]; exact hM_pos x z (hball_R hz) him
  · intro z hz x; rw [hMw_eq_M z hz x]; exact hM_im_pos x z (hball_R hz)
  · intro E hE x
    rw [hMw_eq_M (E : ℂ) (hE_ball E hE) (x + α), hMw_eq_M (E : ℂ) (hE_ball E hE) x]
    exact hM_ricc x E (hIoo_sub hE)
  · intro E hE x
    rw [hMw_eq_M (E : ℂ) (hE_ball E hE) x, hMw_eq_M (E : ℂ) (hE_ball E hE) (-x)]
    exact hM_refl x E (hIoo_sub hE)
  · intro E hE
    obtain ⟨hder, hpos⟩ := hM_arg E (hIoo_sub hE)
    have hcongr_val : (∫ x in (0 : ℝ)..1, (2 * (M_w (E : ℂ) (x : ℂ)).im)⁻¹) =
        ∫ x in (0 : ℝ)..1, (2 * (M x (E : ℂ)).im)⁻¹ :=
      intervalIntegral.integral_congr fun x _ => by rw [hMw_eq_M (E : ℂ) (hE_ball E hE) x]
    rw [hcongr_val]
    refine ⟨?_, hpos⟩
    refine hder.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hE] with t ht
    exact intervalIntegral.integral_congr fun x _ =>
      congrArg Complex.arg (hMw_eq_M (t : ℂ) (hE_ball t ht) x)

/-- Standard `SO(2)` rotation matrix `R_ψ = !![cos ψ, -sin ψ; sin ψ, cos ψ]`. -/
public noncomputable def rotMat (ψ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos ψ, -Real.sin ψ], ![Real.sin ψ, Real.cos ψ]]

/-- Complex `2 × 2` rotation matrix for analytic continuation of `rotMat`. -/
public noncomputable def rotMatC (ψ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![Complex.cos ψ, -Complex.sin ψ], ![Complex.sin ψ, Complex.cos ψ]]

private theorem aj09_shrink_im_pos {E₀ r₁ δ₁ : ℝ} {M_w : ℂ → ℂ → ℂ}
    (hr₁ : 0 < r₁) (hδ₁ : 0 < δ₁)
    (hMw_cont : ContinuousOn (fun p : ℂ × ℂ => M_w p.1 p.2)
      (Metric.ball (E₀ : ℂ) r₁ ×ˢ {w : ℂ | |w.im| < δ₁}))
    (hMw_per : ∀ z ∈ Metric.ball (E₀ : ℂ) r₁, ∀ w : ℂ, |w.im| < δ₁ → M_w z (w + 1) = M_w z w)
    (hMw_im_pos : ∀ z ∈ Metric.ball (E₀ : ℂ) r₁, ∀ x : ℝ, 0 < (M_w z (x : ℂ)).im) :
    ∃ r₀ δ : ℝ, 0 < r₀ ∧ 0 < δ ∧ r₀ < r₁ ∧ δ < δ₁ ∧
      ∀ z ∈ Metric.ball (E₀ : ℂ) r₀, ∀ w : ℂ, |w.im| < δ → 0 < (M_w z w).im := by
  classical
  have hloc_im : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ ρ > 0, ρ ≤ min (r₁ / 2) (δ₁ / 2) ∧
      ∀ z ∈ Metric.ball (E₀ : ℂ) ρ, ∀ w ∈ Metric.ball (x : ℂ) ρ, 0 < (M_w z w).im := by
    intro x _
    have hopen_dom : IsOpen (Metric.ball (E₀ : ℂ) r₁ ×ˢ {w : ℂ | |w.im| < δ₁}) :=
      Metric.isOpen_ball.prod
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
    have hcont_im : ContinuousAt (fun p : ℂ × ℂ => (M_w p.1 p.2).im) ((E₀ : ℂ), (x : ℂ)) :=
      Complex.continuous_im.continuousAt.comp
        (hMw_cont.continuousAt (hopen_dom.mem_nhds
          ⟨Metric.mem_ball_self hr₁, by simp [hδ₁]⟩))
    have hpos := hMw_im_pos (E₀ : ℂ) (Metric.mem_ball_self hr₁) x
    have hnhds : {p : ℂ × ℂ | 0 < (M_w p.1 p.2).im} ∈ 𝓝 ((E₀ : ℂ), (x : ℂ)) :=
      hcont_im.preimage_mem_nhds (isOpen_Ioi.mem_nhds hpos)
    rw [Metric.mem_nhds_iff] at hnhds
    obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := hnhds
    refine ⟨min ρ₁ (min (r₁ / 2) (δ₁ / 2)), lt_min hρ₁_pos (lt_min (half_pos hr₁) (half_pos hδ₁)),
      min_le_right _ _, fun z hz w hw => ?_⟩
    exact hρ₁ (show (z, w) ∈ Metric.ball ((E₀ : ℂ), (x : ℂ)) ρ₁ by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _),
        lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_left _ _)⟩)
  choose ρx hρx_pos hρx_le hρx_im using hloc_im
  let Ucov : {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1} → Set ℝ := fun p => Metric.ball p.1 (ρx p.1 p.2 / 2)
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ p : {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1}, Ucov p := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hρx_pos x hx))⟩
  obtain ⟨s_fin, hs_fin⟩ :=
    isCompact_Icc.elim_finite_subcover Ucov (fun _ => Metric.isOpen_ball) hcov
  have hs_ne : s_fin.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hs_fin (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩); simp [h] at this
  set ρ_min : ℝ := s_fin.inf' hs_ne fun p => ρx p.1 p.2
  have hρ_min_pos : 0 < ρ_min := (Finset.lt_inf'_iff hs_ne).mpr fun p _ => hρx_pos p.1 p.2
  set r₀ : ℝ := min (ρ_min / 2) (min (r₁ / 2) (δ₁ / 2))
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hρ_min_pos) (lt_min (half_pos hr₁) (half_pos hδ₁))
  have hr₀_lt_r₁ : r₀ < r₁ :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hr₁)
  have hr₀_lt_δ₁ : r₀ < δ₁ :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hδ₁)
  have hM_per_z : ∀ z ∈ Metric.ball (E₀ : ℂ) r₀, ∀ (n : ℤ) (w : ℂ), |w.im| < δ₁ →
      M_w z (w + (n : ℂ)) = M_w z w := by
    intro z hz n w hw
    have hz1 : z ∈ Metric.ball (E₀ : ℂ) r₁ := Metric.ball_subset_ball hr₀_lt_r₁.le hz
    induction n with
    | zero => simp
    | succ m ih =>
      push_cast; rw [show w + ((m : ℂ) + 1) = (w + (m : ℂ)) + 1 by ring,
        hMw_per z hz1 _ (by simpa using hw)]
      exact ih
    | pred m ih =>
      push_cast at ih ⊢
      have harg : w + (-(m : ℂ) - 1) + 1 = w + -(m : ℂ) := by ring
      have hstep := hMw_per z hz1 (w + (-(m : ℂ) - 1)) (by simpa using hw)
      rw [harg] at hstep
      exact hstep.symm.trans ih
  refine ⟨r₀, r₀, hr₀_pos, hr₀_pos, hr₀_lt_r₁, hr₀_lt_δ₁, fun z hz w hw => ?_⟩
  set w' : ℂ := w - ((⌊w.re⌋ : ℝ) : ℂ)
  have heq : M_w z w = M_w z w' := by
    have hw_eq : w' + ((⌊w.re⌋ : ℤ) : ℂ) = w := by dsimp only [w']; push_cast; ring
    rw [← hw_eq, hM_per_z z hz _ _ (by simpa [w'] using lt_trans hw hr₀_lt_δ₁)]
  rw [heq]
  have hw'_re : w'.re ∈ Set.Icc (0 : ℝ) 1 := by
    have hre : w'.re = Int.fract w.re := by
      dsimp only [w']; rw [Complex.sub_re, Complex.ofReal_re, Int.fract]
    rw [hre]; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  obtain ⟨p, hp, hwp⟩ := Set.mem_iUnion₂.mp (hs_fin hw'_re)
  have hρp : ρ_min ≤ ρx p.1 p.2 :=
    Finset.inf'_le (fun q : {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1} => ρx q.1 q.2) hp
  have hz_p : z ∈ Metric.ball (E₀ : ℂ) (ρx p.1 p.2) :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (by linarith)) hz
  have hw_p : w' ∈ Metric.ball (p.1 : ℂ) (ρx p.1 p.2) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hre_d : |w'.re - p.1| < ρx p.1 p.2 / 2 := by
      simpa [Ucov, Metric.mem_ball, Real.dist_eq] using hwp
    have htri := Complex.norm_le_abs_re_add_abs_im (w' - (p.1 : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
      sub_zero] at htri
    have hw'_im : |w'.im| < r₀ := by simpa [w'] using hw
    have hr₀_le : r₀ ≤ ρx p.1 p.2 / 2 := (min_le_left _ _).trans (by linarith)
    linarith
  exact hρx_im p.1 p.2 z hz_p w' hw_p

/-- **Avila–Jitomirskaya (2009) Theorem 3.2 (Analytic `SL(2, ℝ)` Reducibility to Rotations):**
whenever `L(E) = 0` on `(a, b)` and `E₀ ∈ (a, b)`, there exist `r₀ > 0`, `δ > 0`, and for each
`E ∈ (E₀ - r₀, E₀ + r₀)` an analytic `1`-periodic `SL(2, ℂ)` matrix family `C_E(w)` (real-valued
on `ℝ`, `det C_E(w) = 1`) and an analytic `1`-periodic angle `ψ_E(w)` (real-valued on `ℝ`) on
`{|Im w| < δ}` such that:
1. `C_E(x + α) * A_E(x + α) * C_E(x)⁻¹ = rotMat (ψ_E(x))` for every `x ∈ ℝ`,
2. `E ↦ ∫₀¹ (ψ_E(x)).re dx` is strictly decreasing on `(E₀ - r₀, E₀ + r₀)`. -/
public theorem aj09_theorem_3_2 (α coupling : ℝ) {a b E₀ : ℝ}
    (ha : a < E₀) (hb : E₀ < b)
    (hL0 : ∀ E ∈ Set.Ioo a b, lyapunovExponent α coupling E = 0) :
    ∃ (r₀ δ : ℝ) (C_fam : ℝ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ψ_fam : ℝ → ℂ → ℂ),
      0 < r₀ ∧ 0 < δ ∧
      (∀ E ∈ Set.Ioo (E₀ - r₀) (E₀ + r₀),
        (∀ i j, DifferentiableOn ℂ (fun w => C_fam E w i j) {w : ℂ | |w.im| < δ}) ∧
        DifferentiableOn ℂ (ψ_fam E) {w : ℂ | |w.im| < δ} ∧
        (∀ w : ℂ, |w.im| < δ → C_fam E (w + 1) = C_fam E w) ∧
        (∀ w : ℂ, |w.im| < δ → ψ_fam E (w + 1) = ψ_fam E w) ∧
        (∀ w : ℂ, |w.im| < δ → (C_fam E w).det = 1) ∧
        (∀ x : ℝ, ∀ i j, (C_fam E (x : ℂ) i j).im = 0) ∧
        (∀ x : ℝ, (ψ_fam E (x : ℂ)).im = 0) ∧
        (∀ x : ℝ,
          let CR : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => (C_fam E (t : ℂ)).map Complex.re
          CR (x + α) * almostMathieuTransferMatrix α coupling x E 1 * (CR x)⁻¹ =
            rotMat (ψ_fam E (x : ℂ)).re)) ∧
      (∀ i j, ContinuousOn (fun p : ℝ × ℂ => C_fam p.1 p.2 i j)
        (Set.Ioo (E₀ - r₀) (E₀ + r₀) ×ˢ {w : ℂ | |w.im| < δ})) ∧
      ContinuousOn (fun p : ℝ × ℂ => ψ_fam p.1 p.2)
        (Set.Ioo (E₀ - r₀) (E₀ + r₀) ×ˢ {w : ℂ | |w.im| < δ}) ∧
      StrictAntiOn (fun E : ℝ => ∫ x in (0 : ℝ)..1, (ψ_fam E (x : ℂ)).re)
        (Set.Ioo (E₀ - r₀) (E₀ + r₀)) ∧
      (∃ ψ_hol : ℂ → ℂ → ℂ,
        (∀ E ∈ Set.Ioo (E₀ - r₀) (E₀ + r₀), ∀ w : ℂ, |w.im| < δ →
          ψ_hol (E : ℂ) w = ψ_fam E w) ∧
        (∀ w : ℂ, |w.im| < δ → DifferentiableOn ℂ (fun z => ψ_hol z w) (Metric.ball (E₀ : ℂ) r₀)) ∧
        (∀ z ∈ Metric.ball (E₀ : ℂ) r₀, DifferentiableOn ℂ (ψ_hol z) {w : ℂ | |w.im| < δ}) ∧
        (∀ z ∈ Metric.ball (E₀ : ℂ) r₀, ∀ w : ℂ, |w.im| < δ →
          ψ_hol z (w + 1) = ψ_hol z w) ∧
        ContinuousOn (fun p : ℂ × ℂ => ψ_hol p.1 p.2)
          (Metric.ball (E₀ : ℂ) r₀ ×ˢ {w : ℂ | |w.im| < δ})) := by
  classical
  obtain ⟨r₁, δ₁, M_w, hr₁, hδ₁, hMw_diff_w, hMw_diff_z, hMw_cont, hMw_per, _, hMw_im_pos,
    hMw_ricc, _, hMw_arg⟩ := aj09_theorem_3_1 α coupling ha hb hL0
  obtain ⟨r₀, δ, hr₀_pos, hδ_pos, hr₀_lt_r₁, hδ_lt_δ₁, hMw_im_strip_C⟩ :=
    aj09_shrink_im_pos hr₁ hδ₁ hMw_cont hMw_per hMw_im_pos
  have hE_ball₀ : ∀ E ∈ Set.Ioo (E₀ - r₀) (E₀ + r₀), (E : ℂ) ∈ Metric.ball (E₀ : ℂ) r₀ :=
    fun E hE => by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_lt_iff]
    exact ⟨by linarith [hE.2], by linarith [hE.1]⟩
  have hE_ball : ∀ E ∈ Set.Ioo (E₀ - r₀) (E₀ + r₀), (E : ℂ) ∈ Metric.ball (E₀ : ℂ) r₁ :=
    fun E hE => Metric.ball_subset_ball hr₀_lt_r₁.le (hE_ball₀ E hE)
  have hconj_ball : ∀ {R : ℝ} {z : ℂ}, z ∈ Metric.ball (E₀ : ℂ) R →
      starRingEnd ℂ z ∈ Metric.ball (E₀ : ℂ) R := fun {R} {z} hz => by
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have heq : starRingEnd ℂ z - (E₀ : ℂ) = starRingEnd ℂ (z - (E₀ : ℂ)) := by
      rw [map_sub, Complex.conj_ofReal]
    rw [heq, Complex.norm_conj]; exact hz
  have hMw_im_strip : ∀ E ∈ Set.Ioo (E₀ - r₀) (E₀ + r₀), ∀ w : ℂ, |w.im| < δ →
      0 < (M_w (E : ℂ) w).im := fun E hE w hw => hMw_im_strip_C (E : ℂ) (hE_ball₀ E hE) w hw
  -- Define real-analytic `u_E(w)`, `v_E(w)`, `s_E(w)`, `C_E`, `ψ_hol(z, w)`, `ψ_E(w)`.
  let u_fam : ℝ → ℂ → ℂ := fun E w =>
    (1 / 2 : ℂ) * (M_w (E : ℂ) w + starRingEnd ℂ (M_w (E : ℂ) (starRingEnd ℂ w)))
  let v_fam : ℝ → ℂ → ℂ := fun E w =>
    (1 / (2 * I)) * (M_w (E : ℂ) w - starRingEnd ℂ (M_w (E : ℂ) (starRingEnd ℂ w)))
  let s_fam : ℝ → ℂ → ℂ := fun E w => Complex.exp ((1 / 2 : ℂ) * Complex.log (v_fam E w))
  let C_fam : ℝ → ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun E w =>
    (s_fam E w)⁻¹ • Matrix.of ![![0, v_fam E w], ![-1, -u_fam E w]]
  let ψ_hol : ℂ → ℂ → ℂ := fun z w =>
    (Real.pi : ℂ) - (1 / (2 * I)) *
      (Complex.log (M_w z w) -
        Complex.log (starRingEnd ℂ (M_w (starRingEnd ℂ z) (starRingEnd ℂ w))))
  let ψ_fam : ℝ → ℂ → ℂ := fun E w => ψ_hol (E : ℂ) w
  -- Helper: Schwarz reflection preserves holomorphicity in `w` and in `z`!
  have hrefl_diff_w : ∀ z ∈ Metric.ball (E₀ : ℂ) r₀,
      DifferentiableOn ℂ (fun w => starRingEnd ℂ (M_w (starRingEnd ℂ z) (starRingEnd ℂ w)))
        {w : ℂ | |w.im| < δ} := by
    intro z hz w hw
    have hcw : |(starRingEnd ℂ w).im| < δ₁ := by
      simp only [Complex.conj_im, abs_neg]; exact lt_trans hw hδ_lt_δ₁
    have hopen : IsOpen {t : ℂ | |t.im| < δ₁} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    have hz1 : starRingEnd ℂ z ∈ Metric.ball (E₀ : ℂ) r₁ :=
      Metric.ball_subset_ball hr₀_lt_r₁.le (hconj_ball hz)
    have hd := (hMw_diff_w (starRingEnd ℂ z) hz1).differentiableAt (hopen.mem_nhds hcw)
    have hslope : Tendsto
        (slope (fun t => starRingEnd ℂ (M_w (starRingEnd ℂ z) (starRingEnd ℂ t))) w)
        (𝓝[≠] w) (𝓝 (starRingEnd ℂ (deriv (M_w (starRingEnd ℂ z)) (starRingEnd ℂ w)))) := by
      have hf := hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
      have hconj_t : Tendsto (starRingEnd ℂ) (𝓝[≠] w) (𝓝[≠] (starRingEnd ℂ w)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with t ht heq
        exact ht (by simpa using congrArg (starRingEnd ℂ) heq)
      have hcomp := (Complex.continuous_conj.tendsto _).comp (hf.comp hconj_t)
      refine hcomp.congr fun t => ?_
      simp only [Function.comp_apply, slope_def_field, map_div₀, map_sub, Complex.conj_conj]
    exact (hasDerivAt_iff_tendsto_slope.mpr hslope).differentiableAt.differentiableWithinAt
  have hrefl_diff_z : ∀ w : ℂ, |w.im| < δ →
      DifferentiableOn ℂ (fun z => starRingEnd ℂ (M_w (starRingEnd ℂ z) (starRingEnd ℂ w)))
        (Metric.ball (E₀ : ℂ) r₀) := by
    intro w hw z hz
    have hcw : |(starRingEnd ℂ w).im| < δ₁ := by
      simp only [Complex.conj_im, abs_neg]; exact lt_trans hw hδ_lt_δ₁
    have hcz : starRingEnd ℂ z ∈ Metric.ball (E₀ : ℂ) r₁ :=
      Metric.ball_subset_ball hr₀_lt_r₁.le (hconj_ball hz)
    have hd := (hMw_diff_z (starRingEnd ℂ w) hcw).differentiableAt (Metric.isOpen_ball.mem_nhds hcz)
    have hslope : Tendsto
        (slope (fun t => starRingEnd ℂ (M_w (starRingEnd ℂ t) (starRingEnd ℂ w))) z)
        (𝓝[≠] z)
        (𝓝 (starRingEnd ℂ (deriv (fun t => M_w t (starRingEnd ℂ w)) (starRingEnd ℂ z)))) := by
      have hf := hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
      have hconj_t : Tendsto (starRingEnd ℂ) (𝓝[≠] z) (𝓝[≠] (starRingEnd ℂ z)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with t ht heq
        exact ht (by simpa using congrArg (starRingEnd ℂ) heq)
      have hcomp := (Complex.continuous_conj.tendsto _).comp (hf.comp hconj_t)
      refine hcomp.congr fun t => ?_
      simp only [Function.comp_apply, slope_def_field, map_div₀, map_sub, Complex.conj_conj]
    exact (hasDerivAt_iff_tendsto_slope.mpr hslope).differentiableAt.differentiableWithinAt
  have hrefl_diff : ∀ E ∈ Set.Ioo (E₀ - r₀) (E₀ + r₀),
      DifferentiableOn ℂ (fun w => starRingEnd ℂ (M_w (E : ℂ) (starRingEnd ℂ w)))
        {w : ℂ | |w.im| < δ} := fun E hE => by
    simpa [Complex.conj_ofReal] using hrefl_diff_w (E : ℂ) (hE_ball₀ E hE)
  have hv_re_pos : ∀ E ∈ Set.Ioo (E₀ - r₀) (E₀ + r₀), ∀ w : ℂ, |w.im| < δ →
      0 < (v_fam E w).re := by
    intro E hE w hw
    have h1 := hMw_im_strip E hE w hw
    have h2 := hMw_im_strip E hE (starRingEnd ℂ w) (by simpa using hw)
    dsimp only [v_fam]
    have hrew : (1 / (2 * I)) * (M_w (E : ℂ) w - starRingEnd ℂ (M_w (E : ℂ) (starRingEnd ℂ w))) =
        (-I / 2) * (M_w (E : ℂ) w - starRingEnd ℂ (M_w (E : ℂ) (starRingEnd ℂ w))) := by
      have : (1 : ℂ) / (2 * I) = -I / 2 := by
        field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
      rw [this]
    rw [hrew]
    simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.neg_re, Complex.I_re, neg_zero,
      zero_div, zero_mul, Complex.div_ofNat_im, Complex.neg_im, Complex.I_im, Complex.sub_im,
      Complex.conj_im]
    linarith
  have hu_real : ∀ E x : ℝ, u_fam E (x : ℂ) = ((M_w (E : ℂ) (x : ℂ)).re : ℂ) := fun E x => by
    dsimp only [u_fam]; rw [Complex.conj_ofReal, Complex.add_conj]; push_cast; ring
  have hv_real : ∀ E x : ℝ, v_fam E (x : ℂ) = ((M_w (E : ℂ) (x : ℂ)).im : ℂ) := fun E x => by
    dsimp only [v_fam]; rw [Complex.conj_ofReal, Complex.sub_conj]
    push_cast; field_simp [Complex.I_ne_zero]
  have hs_real : ∀ E ∈ Set.Ioo (E₀ - r₀) (E₀ + r₀), ∀ x : ℝ,
      s_fam E (x : ℂ) = (Real.sqrt (M_w (E : ℂ) (x : ℂ)).im : ℂ) := by
    intro E hE x
    dsimp only [s_fam]
    rw [hv_real]
    have hv_pos : 0 < (M_w (E : ℂ) (x : ℂ)).im := hMw_im_pos (E : ℂ) (hE_ball E hE) x
    rw [← Complex.ofReal_log hv_pos.le,
      show (1 / 2 : ℂ) * ((Real.log (M_w (E : ℂ) (x : ℂ)).im : ℝ) : ℂ) =
        (((1 / 2 : ℝ) * Real.log (M_w (E : ℂ) (x : ℂ)).im : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hv_pos, mul_comm]
  have hψ_real : ∀ E ∈ Set.Ioo (E₀ - r₀) (E₀ + r₀), ∀ x : ℝ,
      ψ_fam E (x : ℂ) = ((Real.pi - (M_w (E : ℂ) (x : ℂ)).arg : ℝ) : ℂ) := by
    intro E hE x
    dsimp only [ψ_fam, ψ_hol]
    rw [Complex.conj_ofReal, Complex.conj_ofReal]
    have him : 0 < (M_w (E : ℂ) (x : ℂ)).im := hMw_im_pos (E : ℂ) (hE_ball E hE) x
    have hne_neg : (M_w (E : ℂ) (x : ℂ)).im ≠ 0 := him.ne'
    have hlc : Complex.log (starRingEnd ℂ (M_w (E : ℂ) (x : ℂ))) =
        starRingEnd ℂ (Complex.log (M_w (E : ℂ) (x : ℂ))) :=
      Complex.log_conj _ (by intro h; exact hne_neg (Complex.arg_eq_pi_iff.mp h).2)
    rw [hlc, Complex.sub_conj, Complex.log_im]
    push_cast; field_simp [Complex.I_ne_zero]
  have hψ_hol_diff_w : ∀ z ∈ Metric.ball (E₀ : ℂ) r₀,
      DifferentiableOn ℂ (ψ_hol z) {w : ℂ | |w.im| < δ} := by
    intro z hz w hw
    have hopen : IsOpen {t : ℂ | |t.im| < δ} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    have hM_d : DifferentiableOn ℂ (M_w z) {t : ℂ | |t.im| < δ} :=
      (hMw_diff_w z (Metric.ball_subset_ball hr₀_lt_r₁.le hz)).mono
        fun t ht => lt_trans ht hδ_lt_δ₁
    have hd1 := (hM_d.differentiableAt (hopen.mem_nhds hw)).hasDerivAt.clog
      (Or.inr (hMw_im_strip_C z hz w hw).ne')
    have hcm_im : (starRingEnd ℂ (M_w (starRingEnd ℂ z) (starRingEnd ℂ w))).im ≠ 0 := by
      simp only [Complex.conj_im, neg_ne_zero]
      exact (hMw_im_strip_C (starRingEnd ℂ z) (hconj_ball hz) (starRingEnd ℂ w)
        (by simpa using hw)).ne'
    have hd2 := ((hrefl_diff_w z hz).differentiableAt (hopen.mem_nhds hw)).hasDerivAt.clog
      (Or.inr hcm_im)
    exact ((hasDerivAt_const w (Real.pi : ℂ)).fun_sub
      ((hd1.fun_sub hd2).const_mul (1 / (2 * I)))).differentiableAt.differentiableWithinAt
  have hψ_hol_diff_z : ∀ w : ℂ, |w.im| < δ →
      DifferentiableOn ℂ (fun z => ψ_hol z w) (Metric.ball (E₀ : ℂ) r₀) := by
    intro w hw z hz
    have hM_dz : DifferentiableOn ℂ (fun t => M_w t w) (Metric.ball (E₀ : ℂ) r₀) :=
      (hMw_diff_z w (lt_trans hw hδ_lt_δ₁)).mono (Metric.ball_subset_ball hr₀_lt_r₁.le)
    have hd1 := (hM_dz.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt.clog
      (Or.inr (hMw_im_strip_C z hz w hw).ne')
    have hcm_im : (starRingEnd ℂ (M_w (starRingEnd ℂ z) (starRingEnd ℂ w))).im ≠ 0 := by
      simp only [Complex.conj_im, neg_ne_zero]
      exact (hMw_im_strip_C (starRingEnd ℂ z) (hconj_ball hz) (starRingEnd ℂ w)
        (by simpa using hw)).ne'
    have hd2 := ((hrefl_diff_z w hw).differentiableAt
      (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt.clog (Or.inr hcm_im)
    exact ((hasDerivAt_const z (Real.pi : ℂ)).fun_sub
      ((hd1.fun_sub hd2).const_mul (1 / (2 * I)))).differentiableAt.differentiableWithinAt
  have hψ_hol_per : ∀ z ∈ Metric.ball (E₀ : ℂ) r₀, ∀ w : ℂ, |w.im| < δ →
      ψ_hol z (w + 1) = ψ_hol z w := by
    intro z hz w hw
    have h1 : M_w z (w + 1) = M_w z w :=
      hMw_per z (Metric.ball_subset_ball hr₀_lt_r₁.le hz) w (lt_trans hw hδ_lt_δ₁)
    have h2 : M_w (starRingEnd ℂ z) (starRingEnd ℂ w + 1) =
        M_w (starRingEnd ℂ z) (starRingEnd ℂ w) :=
      hMw_per (starRingEnd ℂ z) (Metric.ball_subset_ball hr₀_lt_r₁.le (hconj_ball hz))
        (starRingEnd ℂ w) (by simpa using lt_trans hw hδ_lt_δ₁)
    dsimp only [ψ_hol]
    rw [map_add, map_one, h1, h2]
  have hψ_hol_cont : ContinuousOn (fun p : ℂ × ℂ => ψ_hol p.1 p.2)
      (Metric.ball (E₀ : ℂ) r₀ ×ˢ {w : ℂ | |w.im| < δ}) := by
    set DC : Set (ℂ × ℂ) := Metric.ball (E₀ : ℂ) r₀ ×ˢ {w : ℂ | |w.im| < δ}
    have hM_j : ContinuousOn (fun p : ℂ × ℂ => M_w p.1 p.2) DC :=
      hMw_cont.mono (Set.prod_mono (Metric.ball_subset_ball hr₀_lt_r₁.le)
        fun w hw => lt_trans (show |w.im| < δ from hw) hδ_lt_δ₁)
    have hR_j : ContinuousOn (fun p : ℂ × ℂ =>
        starRingEnd ℂ (M_w (starRingEnd ℂ p.1) (starRingEnd ℂ p.2))) DC :=
      Complex.continuous_conj.comp_continuousOn
        (hMw_cont.comp
          ((Complex.continuous_conj.comp continuous_fst).prodMk
            (Complex.continuous_conj.comp continuous_snd)).continuousOn
          fun p hp => ⟨Metric.ball_subset_ball hr₀_lt_r₁.le (hconj_ball hp.1), by
            change |(starRingEnd ℂ p.2).im| < δ₁
            rw [Complex.conj_im, abs_neg]
            exact lt_trans (show |p.2.im| < δ from hp.2) hδ_lt_δ₁⟩)
    have hlog1 : ContinuousOn (fun p : ℂ × ℂ => Complex.log (M_w p.1 p.2)) DC := fun p hp =>
      (continuousAt_clog (Or.inr (hMw_im_strip_C p.1 hp.1 p.2 hp.2).ne')).comp_continuousWithinAt
        (f := fun q : ℂ × ℂ => M_w q.1 q.2) (hM_j p hp)
    have hlog2 : ContinuousOn
        (fun p : ℂ × ℂ => Complex.log (starRingEnd ℂ (M_w (starRingEnd ℂ p.1) (starRingEnd ℂ p.2))))
        DC := fun p hp =>
      (continuousAt_clog (Or.inr (by
        simp only [Complex.conj_im, neg_ne_zero]
        exact (hMw_im_strip_C (starRingEnd ℂ p.1) (hconj_ball hp.1) (starRingEnd ℂ p.2)
          (by simpa using hp.2)).ne'))).comp_continuousWithinAt
        (f := fun q : ℂ × ℂ => starRingEnd ℂ (M_w (starRingEnd ℂ q.1) (starRingEnd ℂ q.2)))
        (hR_j p hp)
    exact continuousOn_const.sub (continuousOn_const.mul (hlog1.sub hlog2))
  refine ⟨r₀, δ, C_fam, ψ_fam, hr₀_pos, hδ_pos, ?_, ?_, ?_, ?_,
    ⟨ψ_hol, fun _ _ _ _ => rfl, hψ_hol_diff_z, hψ_hol_diff_w, hψ_hol_per, hψ_hol_cont⟩⟩
  · intro E hE
    have hM_d : DifferentiableOn ℂ (M_w (E : ℂ)) {w : ℂ | |w.im| < δ} :=
      (hMw_diff_w (E : ℂ) (hE_ball E hE)).mono fun w hw => lt_trans hw hδ_lt_δ₁
    have hR_d := hrefl_diff E hE
    have hu_d : DifferentiableOn ℂ (u_fam E) {w : ℂ | |w.im| < δ} :=
      (differentiableOn_const _).mul (hM_d.add hR_d)
    have hv_d : DifferentiableOn ℂ (v_fam E) {w : ℂ | |w.im| < δ} :=
      (differentiableOn_const _).mul (hM_d.sub hR_d)
    have hs_d : DifferentiableOn ℂ (s_fam E) {w : ℂ | |w.im| < δ} := fun w hw => by
      have hv_at := hv_d.differentiableAt ((isOpen_lt (continuous_abs.comp Complex.continuous_im)
        continuous_const).mem_nhds hw)
      have hlog := hv_at.hasDerivAt.clog (Or.inl (hv_re_pos E hE w hw))
      exact ((hlog.const_mul (1 / 2 : ℂ)).cexp).differentiableAt.differentiableWithinAt
    have hs_ne : ∀ w : ℂ, s_fam E w ≠ 0 := fun w => Complex.exp_ne_zero _
    have hs_sq : ∀ w : ℂ, |w.im| < δ → s_fam E w * s_fam E w = v_fam E w := fun w hw => by
      dsimp only [s_fam]
      rw [← Complex.exp_add, show (1 / 2 : ℂ) * Complex.log (v_fam E w) +
          (1 / 2 : ℂ) * Complex.log (v_fam E w) = Complex.log (v_fam E w) by ring,
        Complex.exp_log]
      intro h0; have := hv_re_pos E hE w hw; rw [h0, Complex.zero_re] at this
      exact lt_irrefl 0 this
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j
      · change DifferentiableOn ℂ (fun w => (s_fam E w)⁻¹ * (0 : ℂ)) {w : ℂ | |w.im| < δ}
        exact (hs_d.inv fun w _ => hs_ne w).mul (differentiableOn_const (0 : ℂ))
      · change DifferentiableOn ℂ (fun w => (s_fam E w)⁻¹ * v_fam E w) {w : ℂ | |w.im| < δ}
        exact (hs_d.inv fun w _ => hs_ne w).mul hv_d
      · change DifferentiableOn ℂ (fun w => (s_fam E w)⁻¹ * (-1 : ℂ)) {w : ℂ | |w.im| < δ}
        exact (hs_d.inv fun w _ => hs_ne w).mul (differentiableOn_const (-1 : ℂ))
      · change DifferentiableOn ℂ (fun w => (s_fam E w)⁻¹ * (-u_fam E w)) {w : ℂ | |w.im| < δ}
        exact (hs_d.inv fun w _ => hs_ne w).mul hu_d.neg
    · exact hψ_hol_diff_w (E : ℂ) (hE_ball₀ E hE)
    · intro w hw
      have h1 : M_w (E : ℂ) (w + 1) = M_w (E : ℂ) w :=
        hMw_per (E : ℂ) (hE_ball E hE) w (lt_trans hw hδ_lt_δ₁)
      have h2 : M_w (E : ℂ) (starRingEnd ℂ w + 1) = M_w (E : ℂ) (starRingEnd ℂ w) :=
        hMw_per (E : ℂ) (hE_ball E hE) (starRingEnd ℂ w) (by simpa using lt_trans hw hδ_lt_δ₁)
      dsimp only [C_fam, s_fam, u_fam, v_fam]
      rw [map_add, map_one, h1, h2]
    · intro w hw
      exact hψ_hol_per (E : ℂ) (hE_ball₀ E hE) w hw
    · intro w hw
      simp only [C_fam, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsq := hs_sq w hw
      have hne := hs_ne w
      rw [← hsq]; field_simp [hne]; ring
    · intro x i j
      fin_cases i <;> fin_cases j <;>
        simp [C_fam, hu_real, hv_real, hs_real E hE]
    · intro x; rw [hψ_real E hE x]; simp
    · intro x
      -- Pure 2×2 matrix check of `CR (x + α) * A_E(x + α) * (CR x)⁻¹ = rotMat (π - arg M(x))`.
      set u : ℝ := (M_w (E : ℂ) (x : ℂ)).re
      set v : ℝ := (M_w (E : ℂ) (x : ℂ)).im
      set u₁ : ℝ := (M_w (E : ℂ) ((x + α : ℝ) : ℂ)).re
      set v₁ : ℝ := (M_w (E : ℂ) ((x + α : ℝ) : ℂ)).im
      have hv_pos : 0 < v := hMw_im_pos (E : ℂ) (hE_ball E hE) x
      have hv₁_pos : 0 < v₁ := hMw_im_pos (E : ℂ) (hE_ball E hE) (x + α)
      have hM_norm_sq : u ^ 2 + v ^ 2 = ‖M_w (E : ℂ) (x : ℂ)‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hM_norm_pos : 0 < ‖M_w (E : ℂ) (x : ℂ)‖ := norm_pos_iff.mpr fun h0 => by
        have := hv_pos; rw [show v = (M_w (E : ℂ) (x : ℂ)).im from rfl, h0, Complex.zero_im] at this
        exact lt_irrefl 0 this
      have hricc := hMw_ricc E (by exact ⟨by linarith [hE.1], by linarith [hE.2]⟩) x
      have hricc_re := congrArg Complex.re hricc
      have hricc_im := congrArg Complex.im hricc
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.inv_re, Complex.inv_im,
        Complex.normSq_eq_norm_sq, sub_zero] at hricc_re hricc_im
      have hv₁_eq : v₁ = v / ‖M_w (E : ℂ) (x : ℂ)‖ ^ 2 := by
        rw [neg_div] at hricc_im
        dsimp only [v₁, v] at hricc_im ⊢; linarith
      have hEV_eq : E - almostMathieuPotential α coupling x 1 =
          -u₁ - u / ‖M_w (E : ℂ) (x : ℂ)‖ ^ 2 := by
        dsimp only [u₁, u] at hricc_re ⊢; linarith
      have hsqrt_ratio : Real.sqrt v / Real.sqrt v₁ = ‖M_w (E : ℂ) (x : ℂ)‖ := by
        rw [hv₁_eq, Real.sqrt_div hv_pos.le, Real.sqrt_sq hM_norm_pos.le]
        field_simp [(Real.sqrt_pos.mpr hv_pos).ne']
      have hCR_eq : ∀ t : ℝ, (C_fam E (t : ℂ)).map Complex.re =
          (Real.sqrt (M_w (E : ℂ) (t : ℂ)).im)⁻¹ •
            Matrix.of ![![0, (M_w (E : ℂ) (t : ℂ)).im], ![-1, -(M_w (E : ℂ) (t : ℂ)).re]] := by
        intro t
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [C_fam, hu_real, hv_real, hs_real E hE]
      have hCR_inv : ((C_fam E (x : ℂ)).map Complex.re)⁻¹ =
          (Real.sqrt v)⁻¹ • Matrix.of ![![-u, -v], ![1, 0]] := by
        rw [hCR_eq x]
        set B : Matrix (Fin 2) (Fin 2) ℝ := (Real.sqrt v)⁻¹ • Matrix.of ![![-u, -v], ![1, 0]]
        have hmul : ((Real.sqrt v)⁻¹ • Matrix.of ![![0, v], ![-1, -u]]) * B = 1 := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp only [B, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, Fin.sum_univ_two,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, smul_eq_mul,
              ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq]
          · have hsq : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt hv_pos.le
            have hne : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
            field_simp [hne]; linarith
          · ring
          · ring
          · have hsq : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt hv_pos.le
            have hne : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
            field_simp [hne]; linarith
        exact Matrix.inv_eq_right_inv hmul
      have hψ_val : (ψ_fam E (x : ℂ)).re = Real.pi - (M_w (E : ℂ) (x : ℂ)).arg := by
        rw [hψ_real E hE x]; simp
      have hcos_ψ :
          Real.cos (Real.pi - (M_w (E : ℂ) (x : ℂ)).arg) = -u / ‖M_w (E : ℂ) (x : ℂ)‖ := by
        rw [Real.cos_pi_sub, Complex.cos_arg (norm_pos_iff.mp hM_norm_pos)]; ring
      have hsin_ψ : Real.sin (Real.pi - (M_w (E : ℂ) (x : ℂ)).arg) = v / ‖M_w (E : ℂ) (x : ℂ)‖ := by
        rw [Real.sin_pi_sub, Complex.sin_arg]
      dsimp only
      rw [hCR_inv, hCR_eq (x + α), hψ_val]
      have hne_sv : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
      have hne_sv1 : Real.sqrt v₁ ≠ 0 := (Real.sqrt_pos.mpr hv₁_pos).ne'
      have hne_n : ‖M_w (E : ℂ) (x : ℂ)‖ ≠ 0 := hM_norm_pos.ne'
      have hsv_prod : (Real.sqrt v₁)⁻¹ * (Real.sqrt v)⁻¹ = ‖M_w (E : ℂ) (x : ℂ)‖ / v := by
        have h1 : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt hv_pos.le
        have h2 : Real.sqrt v₁ = Real.sqrt v / ‖M_w (E : ℂ) (x : ℂ)‖ := by
          rw [eq_div_iff hne_n, ← hsqrt_ratio]; field_simp [hne_sv1]
        rw [h2]; field_simp [hne_sv, hne_n, hv_pos.ne']; linarith
      have hsq_sv1 : (Real.sqrt v₁)⁻¹ * (Real.sqrt v)⁻¹ * v₁ = 1 / ‖M_w (E : ℂ) (x : ℂ)‖ := by
        rw [hsv_prod, hv₁_eq]; field_simp [hv_pos.ne', hne_n]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [rotMat, almostMathieuTransferMatrix, Matrix.mul_apply, Matrix.smul_apply,
          Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue, hcos_ψ, hsin_ψ, hEV_eq]
      · -- `(0, 0)`
        change ((Real.sqrt v₁)⁻¹ * 0 * (-u₁ - u / ‖M_w (E : ℂ) (x : ℂ)‖ ^ 2) +
            (Real.sqrt v₁)⁻¹ * v₁ * 1) * ((Real.sqrt v)⁻¹ * -u) +
          ((Real.sqrt v₁)⁻¹ * 0 * -1 + (Real.sqrt v₁)⁻¹ * v₁ * 0) * ((Real.sqrt v)⁻¹ * 1) =
          -u / ‖M_w (E : ℂ) (x : ℂ)‖
        calc _ = -((Real.sqrt v₁)⁻¹ * (Real.sqrt v)⁻¹ * v₁) * u := by ring
          _ = -(1 / ‖M_w (E : ℂ) (x : ℂ)‖) * u := by rw [hsq_sv1]
          _ = -u / ‖M_w (E : ℂ) (x : ℂ)‖ := by ring
      · -- `(0, 1)`
        change ((Real.sqrt v₁)⁻¹ * 0 * (-u₁ - u / ‖M_w (E : ℂ) (x : ℂ)‖ ^ 2) +
            (Real.sqrt v₁)⁻¹ * v₁ * 1) * ((Real.sqrt v)⁻¹ * -v) +
          ((Real.sqrt v₁)⁻¹ * 0 * -1 + (Real.sqrt v₁)⁻¹ * v₁ * 0) * ((Real.sqrt v)⁻¹ * 0) =
          -(v / ‖M_w (E : ℂ) (x : ℂ)‖)
        calc _ = -((Real.sqrt v₁)⁻¹ * (Real.sqrt v)⁻¹ * v₁) * v := by ring
          _ = -(1 / ‖M_w (E : ℂ) (x : ℂ)‖) * v := by rw [hsq_sv1]
          _ = -(v / ‖M_w (E : ℂ) (x : ℂ)‖) := by ring
      · -- `(1, 0)`
        change ((Real.sqrt v₁)⁻¹ * -1 * (-u₁ - u / ‖M_w (E : ℂ) (x : ℂ)‖ ^ 2) +
            (Real.sqrt v₁)⁻¹ * -u₁ * 1) * ((Real.sqrt v)⁻¹ * -u) +
          ((Real.sqrt v₁)⁻¹ * -1 * -1 + (Real.sqrt v₁)⁻¹ * -u₁ * 0) * ((Real.sqrt v)⁻¹ * 1) =
          v / ‖M_w (E : ℂ) (x : ℂ)‖
        calc _ = ((Real.sqrt v₁)⁻¹ * (Real.sqrt v)⁻¹) *
              (1 - u ^ 2 / ‖M_w (E : ℂ) (x : ℂ)‖ ^ 2) := by ring
          _ = (‖M_w (E : ℂ) (x : ℂ)‖ / v) * (1 - u ^ 2 / ‖M_w (E : ℂ) (x : ℂ)‖ ^ 2) := by
              rw [hsv_prod]
          _ = v / ‖M_w (E : ℂ) (x : ℂ)‖ := by
              field_simp [hv_pos.ne', hne_n]; nlinarith [hM_norm_sq]
      · -- `(1, 1)`
        change ((Real.sqrt v₁)⁻¹ * -1 * (-u₁ - u / ‖M_w (E : ℂ) (x : ℂ)‖ ^ 2) +
            (Real.sqrt v₁)⁻¹ * -u₁ * 1) * ((Real.sqrt v)⁻¹ * -v) +
          ((Real.sqrt v₁)⁻¹ * -1 * -1 + (Real.sqrt v₁)⁻¹ * -u₁ * 0) * ((Real.sqrt v)⁻¹ * 0) =
          -u / ‖M_w (E : ℂ) (x : ℂ)‖
        calc _ = -((Real.sqrt v₁)⁻¹ * (Real.sqrt v)⁻¹) *
              (u * v / ‖M_w (E : ℂ) (x : ℂ)‖ ^ 2) := by ring
          _ = -(‖M_w (E : ℂ) (x : ℂ)‖ / v) * (u * v / ‖M_w (E : ℂ) (x : ℂ)‖ ^ 2) := by
              rw [hsv_prod]
          _ = -u / ‖M_w (E : ℂ) (x : ℂ)‖ := by field_simp [hv_pos.ne', hne_n]
  · -- Joint continuity of `C_fam` on `(E₀ - r₀, E₀ + r₀) × {|Im w| < δ}`.
    set D : Set (ℝ × ℂ) := Set.Ioo (E₀ - r₀) (E₀ + r₀) ×ˢ {w : ℂ | |w.im| < δ}
    have hM_j : ContinuousOn (fun p : ℝ × ℂ => M_w (p.1 : ℂ) p.2) D :=
      hMw_cont.comp
        ((Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun p hp => ⟨hE_ball p.1 hp.1, lt_trans (show |p.2.im| < δ from hp.2) hδ_lt_δ₁⟩
    have hR_j : ContinuousOn (fun p : ℝ × ℂ =>
        starRingEnd ℂ (M_w (p.1 : ℂ) (starRingEnd ℂ p.2))) D :=
      Complex.continuous_conj.comp_continuousOn
        (hMw_cont.comp
          ((Complex.continuous_ofReal.comp continuous_fst).prodMk
            (Complex.continuous_conj.comp continuous_snd)).continuousOn
          fun p hp => ⟨hE_ball p.1 hp.1, by
            change |(starRingEnd ℂ p.2).im| < δ₁
            rw [Complex.conj_im, abs_neg]
            exact lt_trans (show |p.2.im| < δ from hp.2) hδ_lt_δ₁⟩)
    have hu_j : ContinuousOn (fun p : ℝ × ℂ => u_fam p.1 p.2) D :=
      continuousOn_const.mul (hM_j.add hR_j)
    have hv_j : ContinuousOn (fun p : ℝ × ℂ => v_fam p.1 p.2) D :=
      continuousOn_const.mul (hM_j.sub hR_j)
    have hs_j : ContinuousOn (fun p : ℝ × ℂ => s_fam p.1 p.2) D := by
      have hlog : ContinuousOn (fun p : ℝ × ℂ => Complex.log (v_fam p.1 p.2)) D := fun p hp =>
        (continuousAt_clog (Or.inl (hv_re_pos p.1 hp.1 p.2 hp.2))).comp_continuousWithinAt
          (f := fun q : ℝ × ℂ => v_fam q.1 q.2) (hv_j p hp)
      exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hlog)
    have hs_inv : ContinuousOn (fun p : ℝ × ℂ => (s_fam p.1 p.2)⁻¹) D :=
      hs_j.inv₀ fun p _ => Complex.exp_ne_zero _
    intro i j
    fin_cases i <;> fin_cases j
    · change ContinuousOn (fun p : ℝ × ℂ => (s_fam p.1 p.2)⁻¹ * (0 : ℂ)) D
      exact hs_inv.mul continuousOn_const
    · change ContinuousOn (fun p : ℝ × ℂ => (s_fam p.1 p.2)⁻¹ * v_fam p.1 p.2) D
      exact hs_inv.mul hv_j
    · change ContinuousOn (fun p : ℝ × ℂ => (s_fam p.1 p.2)⁻¹ * (-1 : ℂ)) D
      exact hs_inv.mul continuousOn_const
    · change ContinuousOn (fun p : ℝ × ℂ => (s_fam p.1 p.2)⁻¹ * (-u_fam p.1 p.2)) D
      exact hs_inv.mul hu_j.neg
  · -- Joint continuity of `ψ_fam` on `(E₀ - r₀, E₀ + r₀) × {|Im w| < δ}`.
    change ContinuousOn (fun p : ℝ × ℂ => ψ_hol (p.1 : ℂ) p.2)
      (Set.Ioo (E₀ - r₀) (E₀ + r₀) ×ˢ {w : ℂ | |w.im| < δ})
    exact hψ_hol_cont.comp
      (f := fun p : ℝ × ℂ => ((p.1 : ℂ), p.2))
      ((Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun p hp => ⟨hE_ball₀ p.1 hp.1, hp.2⟩
  · -- Strict antitonicity of `E ↦ ∫₀¹ (ψ_fam E x).re dx = π - ∫₀¹ (M_w E x).arg dx`!
    have heq_on : ∀ E ∈ Set.Ioo (E₀ - r₀) (E₀ + r₀),
        (∫ x in (0 : ℝ)..1, (ψ_fam E (x : ℂ)).re) =
          Real.pi - ∫ x in (0 : ℝ)..1, (M_w (E : ℂ) (x : ℂ)).arg := by
      intro E hE
      have hcongr : (∫ x in (0 : ℝ)..1, (ψ_fam E (x : ℂ)).re) =
          ∫ x in (0 : ℝ)..1, (Real.pi - (M_w (E : ℂ) (x : ℂ)).arg) :=
        intervalIntegral.integral_congr fun x _ => by rw [hψ_real E hE x]; simp
      rw [hcongr]
      have hcont_arg : Continuous fun x : ℝ => (M_w (E : ℂ) (x : ℂ)).arg := by
        have hcw : Continuous fun x : ℝ => M_w (E : ℂ) (x : ℂ) :=
          hMw_cont.comp_continuous (continuous_const.prodMk Complex.continuous_ofReal)
            fun _ => ⟨hE_ball E hE, by simp [hδ₁]⟩
        have hclog : Continuous fun x : ℝ => Complex.log (M_w (E : ℂ) (x : ℂ)) :=
          Continuous.clog hcw fun x => Or.inr (hMw_im_pos (E : ℂ) (hE_ball E hE) x).ne'
        simpa [Complex.log_im, Function.comp_def] using Complex.continuous_im.comp hclog
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont_arg.intervalIntegrable 0 1),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    have hanti_aux :
        StrictAntiOn (fun E : ℝ => Real.pi - ∫ x in (0 : ℝ)..1, (M_w (E : ℂ) (x : ℂ)).arg)
        (Set.Ioo (E₀ - r₀) (E₀ + r₀)) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) ?_ ?_
      · intro E hE
        have hE1 : E ∈ Set.Ioo (E₀ - r₁) (E₀ + r₁) :=
          ⟨by linarith [hE.1, hr₀_lt_r₁], by linarith [hE.2, hr₀_lt_r₁]⟩
        exact ((hasDerivAt_const E Real.pi).fun_sub
          (hMw_arg E hE1).1).continuousAt.continuousWithinAt
      · intro E hE
        rw [interior_Ioo] at hE
        have hE1 : E ∈ Set.Ioo (E₀ - r₁) (E₀ + r₁) :=
          ⟨by linarith [hE.1, hr₀_lt_r₁], by linarith [hE.2, hr₀_lt_r₁]⟩
        have hd := (hasDerivAt_const E Real.pi).fun_sub (hMw_arg E hE1).1
        rw [hd.deriv, zero_sub]
        linarith [(hMw_arg E hE1).2]
    intro E₁ hE₁ E₂ hE₂ hlt
    dsimp only
    rw [heq_on E₁ hE₁, heq_on E₂ hE₂]
    exact hanti_aux hE₁ hE₂ hlt

end HadamardAndTheorem3

/-! ## Section 3: Harmonic Two-Constants Continuation from Positive-Measure Real Sets (AJ09 §4) -/

section HarmonicTwoConstants

/-- Cauchy-Poisson kernel `H_K(z) := (π I)⁻¹ ∫_{t ∈ K} (t - z)⁻¹ dt` on `ℂ \ K`. -/
private noncomputable def cauchyPoissonSet (K : Set ℝ) (z : ℂ) : ℂ :=
  (Real.pi * I)⁻¹ * ∫ t in K, ((t : ℂ) - z)⁻¹

private theorem re_cauchyPoissonSet (K : Set ℝ) (hK_cpt : IsCompact K) {z : ℂ} (hz : z.im ≠ 0) :
    (cauchyPoissonSet K z).re =
      (1 / Real.pi) * ∫ t in K, z.im / ((t - z.re) ^ 2 + z.im ^ 2) := by
  unfold cauchyPoissonSet
  have hcont : ContinuousOn (fun t : ℝ => ((t : ℂ) - z)⁻¹) K :=
    (Complex.continuous_ofReal.sub continuous_const).continuousOn.inv₀ fun t _ h0 => by
      have him := congrArg Complex.im h0
      simp only [Pi.sub_apply, Complex.sub_im, Complex.ofReal_im, Complex.zero_im, zero_sub,
        neg_eq_zero] at him
      exact hz him
  have hint : IntegrableOn (fun t : ℝ => ((t : ℂ) - z)⁻¹) K volume :=
    hcont.integrableOn_compact hK_cpt
  have hpiI : ((Real.pi * I : ℂ)⁻¹) = -(((1 / Real.pi : ℝ) : ℂ) * I) := by
    push_cast
    field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [Complex.I_sq]; ring
  rw [hpiI, Complex.mul_re]
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, mul_zero, mul_one, sub_zero, neg_zero, zero_mul, Complex.neg_im, Complex.mul_im]
  rw [add_zero, neg_mul, sub_neg_eq_add, zero_add,
    ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun hK_cpt.measurableSet fun t _ => ?_
  change (((t : ℂ) - z)⁻¹).im = z.im / ((t - z.re) ^ 2 + z.im ^ 2)
  rw [Complex.inv_im, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_sub, neg_neg]
  ring

private theorem re_cauchyPoissonSet_le_one (K : Set ℝ) (hK_cpt : IsCompact K) {z : ℂ}
    (hz : 0 < z.im) : (cauchyPoissonSet K z).re ≤ 1 := by
  rw [re_cauchyPoissonSet K hK_cpt hz.ne']
  obtain ⟨R, hR⟩ := hK_cpt.isBounded.subset_closedBall (0 : ℝ)
  set M : ℝ := max R 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK_sub : K ⊆ Set.Icc (-M) M := fun t ht => by
    have h1 := hR ht
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at h1
    exact ⟨by linarith [le_max_left R 1], by linarith [le_max_left R 1]⟩
  have hcont : Continuous fun t : ℝ => z.im / ((t - z.re) ^ 2 + z.im ^ 2) :=
    continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const)
      fun t => by positivity
  have hmono := MeasureTheory.setIntegral_mono_set (μ := volume)
    (hcont.continuousOn.integrableOn_Icc)
    (Eventually.of_forall fun t => by positivity) (Eventually.of_forall hK_sub)
  have hftc : (∫ t in (-M)..M, z.im / ((t - z.re) ^ 2 + z.im ^ 2)) =
      Real.arctan ((M - z.re) / z.im) - Real.arctan ((-M - z.re) / z.im) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => Real.arctan ((s - z.re) / z.im)) (fun t _ => ?_)
      (hcont.intervalIntegrable _ _)
    have hlin : HasDerivAt (fun s : ℝ => (s - z.re) / z.im) (1 / z.im) t := by
      simpa using ((hasDerivAt_id t).sub_const z.re).div_const z.im
    have hat : HasDerivAt (fun s : ℝ => Real.arctan ((s - z.re) / z.im))
        (1 / (1 + ((t - z.re) / z.im) ^ 2) * (1 / z.im)) t := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_arctan ((t - z.re) / z.im)).comp t hlin
    refine hat.congr_deriv ?_
    have h1 : 1 + ((t - z.re) / z.im) ^ 2 = ((t - z.re) ^ 2 + z.im ^ 2) / z.im ^ 2 := by
      field_simp [hz.ne']; ring
    rw [h1]; field_simp [hz.ne', show (t - z.re) ^ 2 + z.im ^ 2 ≠ 0 by positivity]
  have hIcc_eq : (∫ t in Set.Icc (-M) M, z.im / ((t - z.re) ^ 2 + z.im ^ 2)) =
      ∫ t in (-M)..M, z.im / ((t - z.re) ^ 2 + z.im ^ 2) := by
    rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hpi_le : Real.arctan ((M - z.re) / z.im) - Real.arctan ((-M - z.re) / z.im) ≤ Real.pi := by
    linarith [Real.arctan_lt_pi_div_two ((M - z.re) / z.im),
      Real.neg_pi_div_two_lt_arctan ((-M - z.re) / z.im)]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  calc (1 / Real.pi) * ∫ t in K, z.im / ((t - z.re) ^ 2 + z.im ^ 2)
      ≤ (1 / Real.pi) * Real.pi := by
        refine mul_le_mul_of_nonneg_left (hmono.trans ?_) (by positivity)
        rw [hIcc_eq, hftc]; exact hpi_le
    _ = 1 := by field_simp [hpi_pos.ne']

private theorem differentiableOn_cauchyPoissonSet (K : Set ℝ) (hK_cpt : IsCompact K) :
    DifferentiableOn ℂ (cauchyPoissonSet K) {z : ℂ | z.im ≠ 0} := by
  intro z₀ hz₀
  set δ : ℝ := |z₀.im| / 2
  have hδ_pos : 0 < δ := half_pos (abs_pos.mpr hz₀)
  have hsep : ∀ w ∈ Metric.ball z₀ δ, ∀ t : ℝ, δ ≤ ‖(t : ℂ) - w‖ := fun w hw t => by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have him : |w.im - z₀.im| < δ := (Complex.abs_im_le_norm _).trans_lt hw
    have h1 : δ ≤ |w.im| := by
      have htri := abs_sub_abs_le_abs_sub z₀.im w.im
      rw [abs_sub_comm] at htri
      dsimp only [δ] at him ⊢; linarith
    have h2 := Complex.abs_im_le_norm ((t : ℂ) - w)
    simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at h2
    linarith
  have hhd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict K)
    (F := fun w (t : ℝ) => ((t : ℂ) - w)⁻¹)
    (F' := fun w (t : ℝ) => (((t : ℂ) - w) ^ 2)⁻¹)
    (bound := fun _ => 1 / δ ^ 2) (Metric.ball_mem_nhds z₀ hδ_pos)
    (by
      filter_upwards [Metric.ball_mem_nhds z₀ hδ_pos] with w hw
      have hc : Continuous fun t : ℝ => ((t : ℂ) - w)⁻¹ :=
        (Complex.continuous_ofReal.sub continuous_const).inv₀ fun t =>
          norm_pos_iff.mp (lt_of_lt_of_le hδ_pos (hsep w hw t))
      exact hc.aestronglyMeasurable)
    (by
      have hc : Continuous fun t : ℝ => ((t : ℂ) - z₀)⁻¹ :=
        (Complex.continuous_ofReal.sub continuous_const).inv₀ fun t =>
          norm_pos_iff.mp (lt_of_lt_of_le hδ_pos (hsep z₀ (Metric.mem_ball_self hδ_pos) t))
      exact hc.continuousOn.integrableOn_compact hK_cpt)
    (by
      have hc : Continuous fun t : ℝ => (((t : ℂ) - z₀) ^ 2)⁻¹ :=
        (((Complex.continuous_ofReal.sub continuous_const).pow 2).inv₀ fun t =>
          pow_ne_zero 2 (norm_pos_iff.mp (lt_of_lt_of_le hδ_pos
            (hsep z₀ (Metric.mem_ball_self hδ_pos) t))))
      exact hc.aestronglyMeasurable)
    (by
      filter_upwards with t w hw
      rw [norm_inv, norm_pow, one_div]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hδ_pos.le (hsep w hw t) 2))
    (integrableOn_const (hs := hK_cpt.measure_lt_top.ne))
    (by
      filter_upwards with t w hw
      have hne : (t : ℂ) - w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hδ_pos (hsep w hw t))
      have hsub : HasDerivAt (fun u : ℂ => (t : ℂ) - u) (-1) w := by
        simpa using (hasDerivAt_const w (t : ℂ)).fun_sub (hasDerivAt_id w)
      simpa [neg_neg] using hsub.fun_inv hne)).2
  exact (hhd.const_mul (Real.pi * I)⁻¹).differentiableAt.differentiableWithinAt

private theorem arctan_ge_pi_div_two_sub_inv {u : ℝ} (hu : 0 < u) :
    Real.pi / 2 - u⁻¹ ≤ Real.arctan u := by
  have harctan_le : ∀ v : ℝ, 0 ≤ v → Real.arctan v ≤ v := fun v hv => by
    have hmono : MonotoneOn (fun t : ℝ => t - Real.arctan t) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (continuous_id.sub Real.continuous_arctan).continuousOn
        (fun t _ => ((hasDerivAt_id t).fun_sub (Real.hasDerivAt_arctan t)).differentiableAt
          |>.differentiableWithinAt) fun t _ => ?_
      have hd : HasDerivAt (fun s : ℝ => s - Real.arctan s) (1 - 1 / (1 + t ^ 2)) t :=
        (hasDerivAt_id t).fun_sub (Real.hasDerivAt_arctan t)
      rw [hd.deriv]
      have h1 : 1 / (1 + t ^ 2) ≤ (1 : ℝ) := div_le_one_of_le₀ (by nlinarith) (by positivity)
      linarith
    have h0 := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hv hv
    simp only [Real.arctan_zero, sub_zero] at h0
    linarith
  have hsum : Real.arctan u + Real.arctan u⁻¹ = Real.pi / 2 := by
    have hderiv_zero : ∀ t ∈ Set.Ioi (0 : ℝ),
        deriv (fun s : ℝ => Real.arctan s + Real.arctan s⁻¹) t = 0 := fun t ht => by
      have ht' : (0 : ℝ) < t := ht
      have hd1 := Real.hasDerivAt_arctan t
      have hd2 : HasDerivAt (fun s : ℝ => Real.arctan s⁻¹)
          (1 / (1 + (t⁻¹) ^ 2) * -(t ^ 2)⁻¹) t :=
        (Real.hasDerivAt_arctan t⁻¹).comp t (hasDerivAt_inv ht'.ne')
      have hd := hd1.fun_add hd2
      rw [hd.deriv]
      have hsq : 1 + (t⁻¹) ^ 2 = (1 + t ^ 2) / t ^ 2 := by field_simp [ht'.ne']; ring
      rw [hsq]
      field_simp [ht'.ne', show 1 + t ^ 2 ≠ 0 by positivity]
      ring
    have hdiff : DifferentiableOn ℝ (fun s : ℝ => Real.arctan s + Real.arctan s⁻¹) (Set.Ioi 0) :=
      fun t ht => by
        have ht' : (0 : ℝ) < t := ht
        exact ((Real.hasDerivAt_arctan t).fun_add
          ((Real.hasDerivAt_arctan t⁻¹).comp t (hasDerivAt_inv ht'.ne'))).differentiableAt
            |>.differentiableWithinAt
    have hmono : MonotoneOn (fun s : ℝ => Real.arctan s + Real.arctan s⁻¹) (Set.Ioi 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ioi 0) hdiff.continuousOn
        (hdiff.mono interior_subset) fun t ht => by
          rw [hderiv_zero t (interior_subset ht)]
    have hanti : AntitoneOn (fun s : ℝ => Real.arctan s + Real.arctan s⁻¹) (Set.Ioi 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ioi 0) hdiff.continuousOn
        (hdiff.mono interior_subset) fun t ht => by
          rw [hderiv_zero t (interior_subset ht)]
    have hconst : Real.arctan u + Real.arctan u⁻¹ = Real.arctan 1 + Real.arctan (1 : ℝ)⁻¹ := by
      rcases le_total u 1 with hle | hle
      · exact le_antisymm (hmono hu zero_lt_one hle) (hanti hu zero_lt_one hle)
      · exact le_antisymm (hanti zero_lt_one hu hle) (hmono zero_lt_one hu hle)
    rw [hconst, inv_one, Real.arctan_one]
    ring
  linarith [harctan_le u⁻¹ (inv_nonneg.mpr hu.le)]

private theorem harmonic_two_constants_phi_lower {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 16)
    {K : Set ℝ} (hK_cpt : IsCompact K) (hK_sub : K ⊆ Set.Icc (-1 : ℝ) 1)
    (hcomp_vol : volume.real (Set.Icc (-1 : ℝ) 1 \ K) ≤ h ^ 2 / 4)
    {z : ℂ} (hz : z ∈ Metric.closedBall ((h : ℂ) * I) (h / 2)) :
    1 - 7 * h ≤ (1 / Real.pi) * ∫ t in K, z.im * (1 / ((t - z.re) ^ 2 + z.im ^ 2) -
      1 / (t ^ 2 * (z.re ^ 2 + z.im ^ 2) - 2 * t * z.re + 1)) := by
  have hdist : ‖z - (h : ℂ) * I‖ ≤ h / 2 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hx_le : |z.re| ≤ h / 2 := by
    have := (Complex.abs_re_le_norm _).trans hdist; simpa using this
  have hy_bd : |z.im - h| ≤ h / 2 := by
    have := (Complex.abs_im_le_norm _).trans hdist; simpa using this
  have hy_lo : h / 2 ≤ z.im := by linarith [(abs_le.mp hy_bd).1]
  have hy_hi : z.im ≤ 3 * h / 2 := by linarith [(abs_le.mp hy_bd).2]
  have hhz_pos : 0 < z.im := by linarith
  have hz_sq : z.re ^ 2 + z.im ^ 2 ≤ 1 / 4 := by
    have h1 : z.re ^ 2 ≤ (h / 2) ^ 2 := by rw [← sq_abs z.re]; nlinarith [abs_nonneg z.re]
    nlinarith
  set g_int : ℝ → ℝ := fun t =>
    z.im * (1 / ((t - z.re) ^ 2 + z.im ^ 2) -
      1 / (t ^ 2 * (z.re ^ 2 + z.im ^ 2) - 2 * t * z.re + 1))
  have hden2_lo : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      (1 / 4 : ℝ) ≤ t ^ 2 * (z.re ^ 2 + z.im ^ 2) - 2 * t * z.re + 1 := fun t ht => by
    have hrew : t ^ 2 * (z.re ^ 2 + z.im ^ 2) - 2 * t * z.re + 1 =
        (t * z.re - 1) ^ 2 + (t * z.im) ^ 2 := by ring
    rw [hrew]
    have htx : |t * z.re| ≤ 1 / 2 := by
      rw [abs_mul]
      have ht1 : |t| ≤ 1 := abs_le.mpr ht
      nlinarith [abs_nonneg t, abs_nonneg z.re]
    have h1 : 1 / 2 ≤ 1 - t * z.re := by linarith [(abs_le.mp htx).2]
    nlinarith [sq_nonneg (t * z.im)]
  have hg_cont : ContinuousOn g_int (Set.Icc (-1 : ℝ) 1) := by
    refine continuousOn_const.mul ((continuousOn_const.div
      (((continuousOn_id.sub continuousOn_const).pow 2).add continuousOn_const)
      fun t _ => (by positivity : (t - z.re) ^ 2 + z.im ^ 2 ≠ 0)).sub (continuousOn_const.div
        (((continuousOn_id.pow 2).mul continuousOn_const).sub
          ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)
            |>.add continuousOn_const)
        fun t ht => by linarith [hden2_lo t ht]))
  have hg_int_Icc : IntegrableOn g_int (Set.Icc (-1 : ℝ) 1) volume :=
    hg_cont.integrableOn_Icc
  have hunion : K ∪ (Set.Icc (-1 : ℝ) 1 \ K) = Set.Icc (-1 : ℝ) 1 := Set.union_sdiff_cancel hK_sub
  have hsplit : (∫ t in Set.Icc (-1 : ℝ) 1, g_int t) =
      (∫ t in K, g_int t) + ∫ t in Set.Icc (-1 : ℝ) 1 \ K, g_int t := by
    conv_lhs => rw [← hunion]
    exact MeasureTheory.setIntegral_union disjoint_sdiff_self_right
      (measurableSet_Icc.diff hK_cpt.measurableSet)
      (hg_int_Icc.mono_set hK_sub) (hg_int_Icc.mono_set Set.sdiff_subset)
  have hIcc_lo : Real.pi * (1 - 6 * h) ≤ ∫ t in Set.Icc (-1 : ℝ) 1, g_int t := by
    have hc1 : Continuous fun t : ℝ => z.im / ((t - z.re) ^ 2 + z.im ^ 2) :=
      continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const)
        fun t => (by positivity : (t - z.re) ^ 2 + z.im ^ 2 ≠ 0)
    have hc2 : ContinuousOn (fun t : ℝ =>
        z.im / (t ^ 2 * (z.re ^ 2 + z.im ^ 2) - 2 * t * z.re + 1)) (Set.Icc (-1 : ℝ) 1) :=
      continuousOn_const.div
        (((continuousOn_id.pow 2).mul continuousOn_const).sub
          ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)
            |>.add continuousOn_const)
        fun t ht => by linarith [hden2_lo t ht]
    have hg_rew : ∀ t ∈ Set.Icc (-1 : ℝ) 1, g_int t =
        z.im / ((t - z.re) ^ 2 + z.im ^ 2) -
        z.im / (t ^ 2 * (z.re ^ 2 + z.im ^ 2) - 2 * t * z.re + 1) := fun t _ => by
      dsimp only [g_int]; ring
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hg_rew,
      MeasureTheory.integral_sub (hc1.continuousOn.integrableOn_Icc) hc2.integrableOn_Icc]
    have hterm1 : Real.pi - 6 * h ≤
        ∫ t in Set.Icc (-1 : ℝ) 1, z.im / ((t - z.re) ^ 2 + z.im ^ 2) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      have hftc : (∫ t in (-1 : ℝ)..1, z.im / ((t - z.re) ^ 2 + z.im ^ 2)) =
          Real.arctan ((1 - z.re) / z.im) - Real.arctan ((-1 - z.re) / z.im) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ => Real.arctan ((s - z.re) / z.im)) (fun t _ => ?_)
          (hc1.intervalIntegrable _ _)
        have hlin : HasDerivAt (fun s : ℝ => (s - z.re) / z.im) (1 / z.im) t := by
          simpa using ((hasDerivAt_id t).sub_const z.re).div_const z.im
        have hat : HasDerivAt (fun s : ℝ => Real.arctan ((s - z.re) / z.im))
            (1 / (1 + ((t - z.re) / z.im) ^ 2) * (1 / z.im)) t := by
          simpa only [Function.comp_def] using
            (Real.hasDerivAt_arctan ((t - z.re) / z.im)).comp t hlin
        refine hat.congr_deriv ?_
        have h1 : 1 + ((t - z.re) / z.im) ^ 2 = ((t - z.re) ^ 2 + z.im ^ 2) / z.im ^ 2 := by
          field_simp [hhz_pos.ne']; ring
        rw [h1]; field_simp [hhz_pos.ne', show (t - z.re) ^ 2 + z.im ^ 2 ≠ 0 by positivity]
      rw [hftc, show (-1 - z.re) / z.im = -((1 + z.re) / z.im) by ring, Real.arctan_neg,
        sub_neg_eq_add]
      have h1x : 1 / 2 ≤ 1 - z.re := by linarith [(abs_le.mp hx_le).2]
      have h2x : 1 / 2 ≤ 1 + z.re := by linarith [(abs_le.mp hx_le).1]
      have ha1 := arctan_ge_pi_div_two_sub_inv (div_pos (by linarith : 0 < 1 - z.re) hhz_pos)
      have ha2 := arctan_ge_pi_div_two_sub_inv (div_pos (by linarith : 0 < 1 + z.re) hhz_pos)
      rw [inv_div] at ha1 ha2
      have hb1 : z.im / (1 - z.re) ≤ 2 * z.im := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have hb2 : z.im / (1 + z.re) ≤ 2 * z.im := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have hterm2 : (∫ t in Set.Icc (-1 : ℝ) 1,
        z.im / (t ^ 2 * (z.re ^ 2 + z.im ^ 2) - 2 * t * z.re + 1)) ≤ 12 * h := by
      have hpt : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
          z.im / (t ^ 2 * (z.re ^ 2 + z.im ^ 2) - 2 * t * z.re + 1) ≤ 6 * h := fun t ht => by
        rw [div_le_iff₀ (by linarith [hden2_lo t ht])]
        nlinarith [hden2_lo t ht]
      have hm := MeasureTheory.setIntegral_mono_on hc2.integrableOn_Icc
        (integrableOn_const (μ := volume) (hs := isCompact_Icc.measure_lt_top.ne))
        measurableSet_Icc hpt
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
        Real.volume_Icc, show (1 : ℝ) - -1 = 2 by ring, ENNReal.toReal_ofReal (by norm_num)] at hm
      linarith
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  have hdiff_hi : (∫ t in Set.Icc (-1 : ℝ) 1 \ K, g_int t) ≤ h / 2 := by
    have hpt : ∀ t ∈ Set.Icc (-1 : ℝ) 1 \ K, g_int t ≤ 2 / h := fun t ht => by
      have hpos2 : 0 < t ^ 2 * (z.re ^ 2 + z.im ^ 2) - 2 * t * z.re + 1 := by
        linarith [hden2_lo t ht.1]
      have h1 : g_int t ≤ z.im / ((t - z.re) ^ 2 + z.im ^ 2) := by
        dsimp only [g_int]; rw [mul_sub, mul_one_div, mul_one_div]
        have : 0 ≤ z.im / (t ^ 2 * (z.re ^ 2 + z.im ^ 2) - 2 * t * z.re + 1) := by positivity
        linarith
      have h2 : z.im / ((t - z.re) ^ 2 + z.im ^ 2) ≤ 1 / z.im := by
        rw [div_le_div_iff₀ (by positivity) hhz_pos]
        nlinarith [sq_nonneg (t - z.re)]
      have h3 : 1 / z.im ≤ 2 / h := by
        rw [div_le_div_iff₀ hhz_pos hh0]; linarith
      linarith
    have hfin : volume (Set.Icc (-1 : ℝ) 1 \ K) ≠ ⊤ :=
      ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne (measure_mono Set.sdiff_subset)
    have hm := MeasureTheory.setIntegral_mono_on (hg_int_Icc.mono_set Set.sdiff_subset)
      (integrableOn_const (μ := volume) (hs := hfin))
      (measurableSet_Icc.diff hK_cpt.measurableSet) hpt
    rw [MeasureTheory.setIntegral_const, smul_eq_mul] at hm
    have hprod : volume.real (Set.Icc (-1 : ℝ) 1 \ K) * (2 / h) ≤ (h ^ 2 / 4) * (2 / h) :=
      mul_le_mul_of_nonneg_right hcomp_vol (by positivity)
    have hrew : (h ^ 2 / 4) * (2 / h) = h / 2 := by field_simp [hh0.ne']; ring
    linarith
  have hK_lo : Real.pi * (1 - 7 * h) ≤ ∫ t in K, g_int t := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left hK_lo (by positivity : (0 : ℝ) ≤ 1 / Real.pi)
  have hrew : (1 / Real.pi) * (Real.pi * (1 - 7 * h)) = 1 - 7 * h := by
    field_simp [Real.pi_ne_zero]
  linarith

/-- **Normalized Arbitrary-Exponent Harmonic Two-Constants Theorem on `ball 0 2`:**
for any `0 < h ≤ 1/16`, if `f` is holomorphic on `ball 0 2` with `‖f‖ ≤ M`, `A ⊆ [-1, 1]` is
measurable with `volume A ≥ ENNReal.ofReal (2 - h² / 8)`, and `‖f (t : ℂ)‖ ≤ ε` on `A`, then on
`closedBall 0 h` we have `‖f z‖ ≤ M ^ (1 - γ') * ε ^ γ'` where
`γ' := (1 - 7 * h) * (1 - Real.log 4 / Real.log (2 / h))`. -/
private theorem harmonic_two_constants_unit_any_exp {f : ℂ → ℂ} {M ε h : ℝ}
    (hε : 0 < ε) (hεM : ε ≤ M) (hh0 : 0 < h) (hh1 : h ≤ 1 / 16)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 2))
    (hM : ∀ z ∈ Metric.ball (0 : ℂ) 2, ‖f z‖ ≤ M)
    {A : Set ℝ} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ Set.Icc (-1) 1)
    (hA_vol : ENNReal.ofReal (2 - h ^ 2 / 8) ≤ volume A)
    (hA_bd : ∀ t ∈ A, ‖f (t : ℂ)‖ ≤ ε) :
    let γ' : ℝ := (1 - 7 * h) * (1 - Real.log 4 / Real.log (2 / h))
    ∀ z ∈ Metric.closedBall (0 : ℂ) h, ‖f z‖ ≤ M ^ (1 - γ') * ε ^ γ' := by
  intro γ'
  have hM_pos : 0 < M := lt_of_lt_of_le hε hεM
  -- Step 1: pick compact `K ⊆ A` with `vol(A \ K) < h² / 8`, so `vol([-1, 1] \ K) ≤ h² / 4`.
  have hA_fin : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_Icc.measure_lt_top.ne) (measure_mono hA_sub)
  obtain ⟨K, hKA, hK_cpt, _, hAK_lt⟩ :=
    hA_meas.exists_isCompact_isClosed_sdiff_lt hA_fin
      (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < h ^ 2 / 8)).ne'
  have hK_sub : K ⊆ Set.Icc (-1) 1 := hKA.trans hA_sub
  -- Define `Φ(z) := H_K(z) + H_K(1 / z)` on `D_+ := ball 0 1 ∩ ℍ`.
  set Φ : ℂ → ℂ := fun z => cauchyPoissonSet K z + cauchyPoissonSet K z⁻¹
  have hΦ_diff : DifferentiableOn ℂ Φ {z : ℂ | 0 < z.im} := by
    intro z hz
    have hzim : 0 < z.im := hz
    have h1 := (differentiableOn_cauchyPoissonSet K hK_cpt).differentiableAt
      ((isOpen_ne_fun Complex.continuous_im continuous_const).mem_nhds hzim.ne')
    have hz_ne : z ≠ 0 := fun h0 => by
      rw [h0, Complex.zero_im] at hzim; exact lt_irrefl 0 hzim
    have hinv_im : z⁻¹.im < 0 := by
      rw [Complex.inv_im]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hzim) (Complex.normSq_pos.mpr hz_ne)
    have h2 := ((differentiableOn_cauchyPoissonSet K hK_cpt).differentiableAt
      ((isOpen_ne_fun Complex.continuous_im continuous_const).mem_nhds hinv_im.ne)).comp z
      (differentiableAt_id.inv hz_ne)
    exact (h1.add h2).differentiableWithinAt
  have hΦ_re_eq : ∀ z : ℂ, 0 < z.im →
      (Φ z).re = (1 / Real.pi) * ∫ t in K,
        z.im * (1 / ((t - z.re) ^ 2 + z.im ^ 2) -
          1 / (t ^ 2 * (z.re ^ 2 + z.im ^ 2) - 2 * t * z.re + 1)) := by
    intro z hz
    have hz_ne : z ≠ 0 := fun h0 => by rw [h0, Complex.zero_im] at hz; exact lt_irrefl 0 hz
    have hns_pos : 0 < z.re ^ 2 + z.im ^ 2 := by nlinarith
    have hinv_im : z⁻¹.im < 0 := by
      rw [Complex.inv_im]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hz) (Complex.normSq_pos.mpr hz_ne)
    dsimp only [Φ]
    rw [Complex.add_re, re_cauchyPoissonSet K hK_cpt hz.ne',
      re_cauchyPoissonSet K hK_cpt hinv_im.ne, ← mul_add]
    congr 1
    have hc1 : Continuous fun t : ℝ => z.im / ((t - z.re) ^ 2 + z.im ^ 2) :=
      continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const)
        fun _ => by positivity
    have hc2 : Continuous fun t : ℝ => z⁻¹.im / ((t - z⁻¹.re) ^ 2 + z⁻¹.im ^ 2) :=
      continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const)
        fun t => by have := hinv_im.ne; positivity
    rw [← MeasureTheory.integral_add (hc1.continuousOn.integrableOn_compact hK_cpt)
      (hc2.continuousOn.integrableOn_compact hK_cpt)]
    refine MeasureTheory.setIntegral_congr_fun hK_cpt.measurableSet fun t _ => ?_
    rw [Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
    have hns_eq : z.re * z.re + z.im * z.im = z.re ^ 2 + z.im ^ 2 := by ring
    rw [hns_eq]
    have hden1 : (t - z.re) ^ 2 + z.im ^ 2 ≠ 0 := by positivity
    have hden2 : t ^ 2 * (z.re ^ 2 + z.im ^ 2) - 2 * t * z.re + 1 ≠ 0 := by
      have : t ^ 2 * (z.re ^ 2 + z.im ^ 2) - 2 * t * z.re + 1 =
          (t * z.re - 1) ^ 2 + (t * z.im) ^ 2 := by ring
      rw [this]
      intro h0
      have htz : t * z.im = 0 := by nlinarith [sq_nonneg (t * z.re - 1), sq_nonneg (t * z.im)]
      have ht0 : t = 0 := (mul_eq_zero.mp htz).resolve_right hz.ne'
      rw [ht0] at h0; norm_num at h0
    have hden3 : (t - z.re / (z.re ^ 2 + z.im ^ 2)) ^ 2 + (-z.im / (z.re ^ 2 + z.im ^ 2)) ^ 2 =
        (t ^ 2 * (z.re ^ 2 + z.im ^ 2) - 2 * t * z.re + 1) / (z.re ^ 2 + z.im ^ 2) := by
      field_simp [hns_pos.ne']; ring
    rw [hden3]
    field_simp [hns_pos.ne', hden1, hden2]; ring
  have hΦ_le_H : ∀ z : ℂ, 0 < z.im → (Φ z).re ≤ (cauchyPoissonSet K z).re := by
    intro z hz
    have hz_ne : z ≠ 0 := fun h0 => by rw [h0, Complex.zero_im] at hz; exact lt_irrefl 0 hz
    have hinv_im : z⁻¹.im < 0 := by
      rw [Complex.inv_im]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hz) (Complex.normSq_pos.mpr hz_ne)
    dsimp only [Φ]; rw [Complex.add_re]
    have hneg : (cauchyPoissonSet K z⁻¹).re ≤ 0 := by
      rw [re_cauchyPoissonSet K hK_cpt hinv_im.ne]
      refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
      refine MeasureTheory.setIntegral_nonpos hK_cpt.measurableSet fun t _ =>
        div_nonpos_of_nonpos_of_nonneg hinv_im.le (by positivity)
    linarith
  have hΦ_le_one : ∀ z : ℂ, 0 < z.im → (Φ z).re ≤ 1 := fun z hz =>
    (hΦ_le_H z hz).trans (re_cauchyPoissonSet_le_one K hK_cpt hz)
  have hΦ_sphere_zero : ∀ z : ℂ, 0 < z.im → ‖z‖ = 1 → (Φ z).re = 0 := by
    intro z hz hnorm
    rw [hΦ_re_eq z hz]
    have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Complex.normSq_eq_norm_sq z
      rw [hnorm, one_pow, Complex.normSq_apply] at this; linarith
    have hzero : ∀ t ∈ K,
        z.im * (1 / ((t - z.re) ^ 2 + z.im ^ 2) -
          1 / (t ^ 2 * (z.re ^ 2 + z.im ^ 2) - 2 * t * z.re + 1)) = 0 := fun t _ => by
      rw [hsq]
      have : t ^ 2 * 1 - 2 * t * z.re + 1 = (t - z.re) ^ 2 + z.im ^ 2 := by nlinarith
      rw [this, sub_self, mul_zero]
    rw [MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero hzero, mul_zero]
  -- Step 2: `AbsMax` on `D_+^η` (`η → 0+`, `δ → 0+`) gives `‖f z‖ * exp(α * Re Φ(z)) ≤ M`.
  set α : ℝ := Real.log (M / ε)
  have hα_nn : 0 ≤ α := Real.log_nonneg ((one_le_div hε).mpr hεM)
  have hbd_Dpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < z.im →
      ‖f z‖ * Real.exp (α * (Φ z).re) ≤ M := by
    intro z hz hzim
    have hf_uc : UniformContinuousOn f (Metric.closedBall (0 : ℂ) (3 / 2)) :=
      (isCompact_closedBall (0 : ℂ) (3 / 2)).uniformContinuousOn_of_continuous
        (hf.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num)))
    refine le_of_forall_pos_le_add fun τ hτ => ?_
    rw [Metric.uniformContinuousOn_iff] at hf_uc
    obtain ⟨δu, hδu_pos, hδu⟩ := hf_uc (τ * ε / (2 * M)) (by positivity)
    set δk : ℝ := min (δu / 2) (1 / 4)
    have hδk_pos : 0 < δk := lt_min (half_pos hδu_pos) (by norm_num)
    set c_log : ℝ := Real.log (1 + τ / (2 * M))
    have hc_log_pos : 0 < c_log := Real.log_pos (by linarith [show 0 < τ / (2 * M) by positivity])
    set η : ℝ := min (z.im / 2) (min (δk / 2) (Real.pi * δk ^ 2 * c_log / (4 * (α + 1))))
    have hη_pos : 0 < η :=
      lt_min (half_pos hzim) (lt_min (half_pos hδk_pos) (by positivity))
    set Uη : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ {w : ℂ | η < w.im}
    have hUη_open : IsOpen Uη :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
    have hUη_bdd : Bornology.IsBounded Uη := Metric.isBounded_ball.subset Set.inter_subset_left
    have hUη_cl : closure Uη ⊆ Metric.closedBall (0 : ℂ) 1 ∩ {w : ℂ | η ≤ w.im} :=
      closure_minimal
        (fun w hw => ⟨Metric.ball_subset_closedBall hw.1, show η ≤ w.im from le_of_lt hw.2⟩)
        (Metric.isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_im))
    set G : ℂ → ℂ := fun w => f w * Complex.exp ((α : ℂ) * Φ w)
    have hG_diff : DiffContOnCl ℂ G Uη := by
      have hcb_sub2 : closure Uη ⊆ Metric.ball (0 : ℂ) 2 := fun w hw =>
        Metric.closedBall_subset_ball (by norm_num) (hUη_cl hw).1
      have hcb_pos : closure Uη ⊆ {w : ℂ | 0 < w.im} := fun w hw =>
        lt_of_lt_of_le hη_pos (hUη_cl hw).2
      refine ⟨(hf.mono (subset_closure.trans hcb_sub2)).mul
        (((differentiableOn_const _).mul (hΦ_diff.mono (subset_closure.trans hcb_pos))).cexp), ?_⟩
      exact (hf.continuousOn.mono hcb_sub2).mul
        (Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (hΦ_diff.continuousOn.mono hcb_pos)))
    have hG_fr : ∀ w ∈ frontier Uη, ‖G w‖ ≤ M + τ := by
      intro w hw
      have hcl := hUη_cl hw.1
      have hnot : w ∉ Uη := by have h2 := hw.2; rwa [hUη_open.interior_eq] at h2
      have hw_pos : 0 < w.im := lt_of_lt_of_le hη_pos hcl.2
      have hG_norm : ‖G w‖ = ‖f w‖ * Real.exp (α * (Φ w).re) := by
        dsimp only [G]; rw [norm_mul, Complex.norm_exp]; simp
      rw [hG_norm]
      by_cases hball : w ∈ Metric.ball (0 : ℂ) 1
      · have hw_im_eq : w.im = η := by
          by_contra hne
          exact hnot ⟨hball, lt_of_le_of_ne hcl.2 (Ne.symm hne)⟩
        by_cases hnear : ∃ t ∈ K, |t - w.re| < δk
        · obtain ⟨t, htK, htw⟩ := hnear
          have hdist_wt : dist w (t : ℂ) < δu := by
            rw [dist_eq_norm]
            have htri := Complex.norm_le_abs_re_add_abs_im (w - (t : ℂ))
            simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
              sub_zero, hw_im_eq, abs_of_pos hη_pos] at htri
            rw [abs_sub_comm] at htri
            have hη_le : η ≤ δk / 2 := (min_le_right _ _).trans (min_le_left _ _)
            have hδk_le : δk ≤ δu / 2 := min_le_left _ _
            linarith
          have hw_cb : w ∈ Metric.closedBall (0 : ℂ) (3 / 2) :=
            Metric.closedBall_subset_closedBall (by norm_num) hcl.1
          have ht_cb : (t : ℂ) ∈ Metric.closedBall (0 : ℂ) (3 / 2) := by
            rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_le]
            have := hK_sub htK; exact ⟨by linarith [this.1], by linarith [this.2]⟩
          have hfu := hδu w hw_cb (t : ℂ) ht_cb hdist_wt
          rw [dist_eq_norm] at hfu
          have hfw_le : ‖f w‖ ≤ ε + τ * ε / (2 * M) := by
            have htri := norm_sub_norm_le (f w) (f (t : ℂ))
            linarith [hA_bd t (hKA htK)]
          have hexp_le : Real.exp (α * (Φ w).re) ≤ M / ε := by
            have h1 : α * (Φ w).re ≤ α := mul_le_of_le_one_right hα_nn (hΦ_le_one w hw_pos)
            exact (Real.exp_le_exp.mpr h1).trans_eq (Real.exp_log (div_pos hM_pos hε))
          have hprod := mul_le_mul hfw_le hexp_le (Real.exp_pos _).le (by positivity)
          have hrew : (ε + τ * ε / (2 * M)) * (M / ε) = M + τ / 2 := by
            field_simp [hε.ne', hM_pos.ne']
          linarith
        · push Not at hnear
          have hRe_le : (Φ w).re ≤ 2 * η / (Real.pi * δk ^ 2) := by
            refine (hΦ_le_H w hw_pos).trans ?_
            rw [re_cauchyPoissonSet K hK_cpt hw_pos.ne', hw_im_eq]
            have hpt : ∀ t ∈ K, η / ((t - w.re) ^ 2 + η ^ 2) ≤ η / δk ^ 2 := fun t ht => by
              have h1 := hnear t ht
              have hsq : δk ^ 2 ≤ (t - w.re) ^ 2 + η ^ 2 := by
                have : δk ^ 2 ≤ |t - w.re| ^ 2 := pow_le_pow_left₀ hδk_pos.le h1 2
                rw [sq_abs] at this; nlinarith
              exact div_le_div_of_nonneg_left hη_pos.le (by positivity) hsq
            have hc_int : Continuous fun t : ℝ => η / ((t - w.re) ^ 2 + η ^ 2) :=
              continuous_const.div
                (((continuous_id.sub continuous_const).pow 2).add continuous_const)
                fun _ => by positivity
            have hmono := MeasureTheory.setIntegral_mono_on
              (hc_int.continuousOn.integrableOn_compact hK_cpt)
              (integrableOn_const (μ := volume) (hs := hK_cpt.measure_lt_top.ne))
              hK_cpt.measurableSet hpt
            rw [MeasureTheory.setIntegral_const, smul_eq_mul] at hmono
            have hvol_le : volume.real K ≤ 2 := by
              have h1 : volume K ≤ volume (Set.Icc (-1 : ℝ) 1) := measure_mono hK_sub
              rw [Real.volume_Icc, show (1 : ℝ) - -1 = 2 by ring] at h1
              rw [MeasureTheory.measureReal_def]
              exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
                (ENNReal.toReal_ofReal (by norm_num))
            have hmul : (1 / Real.pi) * (volume.real K * (η / δk ^ 2)) ≤
                (1 / Real.pi) * (2 * (η / δk ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hvol_le (by positivity))
                (by positivity)
            have hrew : (1 / Real.pi) * (2 * (η / δk ^ 2)) = 2 * η / (Real.pi * δk ^ 2) := by
              field_simp [Real.pi_ne_zero, hδk_pos.ne']
            linarith [mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 1 / Real.pi)]
          have hα_re : α * (Φ w).re ≤ c_log := by
            have hη_le : η ≤ Real.pi * δk ^ 2 * c_log / (4 * (α + 1)) :=
              (min_le_right _ _).trans (min_le_right _ _)
            have h1 : α * (Φ w).re ≤ (α + 1) * (2 * η / (Real.pi * δk ^ 2)) := by
              rcases le_or_gt (Φ w).re 0 with hle | hgt
              · exact (mul_nonpos_of_nonneg_of_nonpos hα_nn hle).trans (by positivity)
              · exact mul_le_mul (by linarith) hRe_le hgt.le (by positivity)
            have h2 : (α + 1) * (2 * η / (Real.pi * δk ^ 2)) ≤
                (α + 1) * (2 * (Real.pi * δk ^ 2 * c_log / (4 * (α + 1))) / (Real.pi * δk ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hη_le (by norm_num))
                  (by positivity)) (by positivity)
            have h3 :
                (α + 1) * (2 * (Real.pi * δk ^ 2 * c_log / (4 * (α + 1))) / (Real.pi * δk ^ 2)) =
                c_log / 2 := by
              field_simp [Real.pi_ne_zero, hδk_pos.ne', show α + 1 ≠ 0 by linarith]; ring
            linarith
          have hexp_le : Real.exp (α * (Φ w).re) ≤ 1 + τ / (2 * M) :=
            (Real.exp_le_exp.mpr hα_re).trans_eq
              (Real.exp_log (by linarith [show 0 < τ / (2 * M) by positivity]))
          have hfw_le : ‖f w‖ ≤ M := hM w (Metric.closedBall_subset_ball (by norm_num) hcl.1)
          have hprod := mul_le_mul hfw_le hexp_le (Real.exp_pos _).le hM_pos.le
          have hrew : M * (1 + τ / (2 * M)) = M + τ / 2 := by field_simp [hM_pos.ne']
          linarith
      · have hw_norm : ‖w‖ = 1 := by
          have h1 : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hcl.1
          have h2 : ¬ ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hball
          linarith
        rw [hΦ_sphere_zero w hw_pos hw_norm, mul_zero, Real.exp_zero, mul_one]
        exact (hM w (Metric.closedBall_subset_ball (by norm_num) hcl.1)).trans (by linarith)
    have hz_Uη : z ∈ closure Uη := subset_closure ⟨hz, by
      change η < z.im
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hzim)⟩
    have hGz := Complex.norm_le_of_forall_mem_frontier_norm_le hUη_bdd hG_diff hG_fr hz_Uη
    simpa [G, norm_mul, Complex.norm_exp] using hGz
  -- Step 3: uniform lower bound `1 - 7 * h ≤ Re Φ(z)` on `closedBall ((h : ℂ) * I) (h / 2)`!
  have hcomp_vol : volume.real (Set.Icc (-1 : ℝ) 1 \ K) ≤ h ^ 2 / 4 := by
    have hvol_K : ENNReal.ofReal (2 - h ^ 2 / 4) ≤ volume K := by
      have hun : A ⊆ K ∪ (A \ K) := fun x hx => by
        by_cases hxK : x ∈ K <;> [exact Or.inl hxK; exact Or.inr ⟨hx, hxK⟩]
      have h1 : volume A ≤ volume K + volume (A \ K) :=
        (measure_mono hun).trans (measure_union_le _ _)
      have h2 : ENNReal.ofReal (2 - h ^ 2 / 8) ≤ volume K + ENNReal.ofReal (h ^ 2 / 8) :=
        hA_vol.trans (h1.trans (add_le_add le_rfl hAK_lt.le))
      have hrew : ENNReal.ofReal (2 - h ^ 2 / 8) =
          ENNReal.ofReal (2 - h ^ 2 / 4) + ENNReal.ofReal (h ^ 2 / 8) := by
        rw [← ENNReal.ofReal_add (by nlinarith) (by positivity)]
        congr 1; ring
      rw [hrew] at h2
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h2
    have hdiff_eq : volume (Set.Icc (-1 : ℝ) 1 \ K) = volume (Set.Icc (-1 : ℝ) 1) - volume K :=
      measure_sdiff hK_sub hK_cpt.measurableSet.nullMeasurableSet hK_cpt.measure_lt_top.ne
    have hIcc_v : volume (Set.Icc (-1 : ℝ) 1) = ENNReal.ofReal 2 := by
      rw [Real.volume_Icc]; congr 1; ring
    have hdiff_le : volume (Set.Icc (-1 : ℝ) 1 \ K) ≤ ENNReal.ofReal (h ^ 2 / 4) := by
      rw [hdiff_eq, hIcc_v]
      refine (tsub_le_tsub_left hvol_K _).trans ?_
      rw [← ENNReal.ofReal_sub _ (by nlinarith)]
      exact ENNReal.ofReal_le_ofReal (by ring_nf; linarith)
    rw [MeasureTheory.measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiff_le).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hΦ_lower : ∀ z ∈ Metric.closedBall ((h : ℂ) * I) (h / 2), 1 - 7 * h ≤ (Φ z).re := by
    intro z hz
    have hdist : ‖z - (h : ℂ) * I‖ ≤ h / 2 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hy_bd : |z.im - h| ≤ h / 2 := by
      have := (Complex.abs_im_le_norm _).trans hdist; simpa using this
    have hhz_pos : 0 < z.im := by linarith [(abs_le.mp hy_bd).1]
    rw [hΦ_re_eq z hhz_pos]
    exact harmonic_two_constants_phi_lower hh0 hh1 hK_cpt hK_sub hcomp_vol hz
  -- Therefore on `closedBall ((h : ℂ) * I) (h / 2)`: `‖f z‖ ≤ M^(1 - (1 - 7h)) * ε^(1 - 7h)`!
  have hball_small : ∀ z ∈ Metric.closedBall ((h : ℂ) * I) (h / 2),
      ‖f z‖ ≤ M ^ (1 - (1 - 7 * h)) * ε ^ (1 - 7 * h) := by
    intro z hz
    have hdist : ‖z - (h : ℂ) * I‖ ≤ h / 2 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hz_ball1 : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖z‖ = ‖(z - (h : ℂ) * I) + (h : ℂ) * I‖ := by ring_nf
        _ ≤ ‖z - (h : ℂ) * I‖ + ‖(h : ℂ) * I‖ := norm_add_le _ _
        _ ≤ h / 2 + h := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0, Complex.norm_I,
              mul_one]
            linarith
        _ < 1 := by linarith
    have hz_im : 0 < z.im := by
      have him : |z.im - h| ≤ h / 2 := by
        have := (Complex.abs_im_le_norm _).trans hdist; simpa using this
      linarith [(abs_le.mp him).1]
    have hbd := hbd_Dpos z hz_ball1 hz_im
    have hlo := hΦ_lower z hz
    have h1 : ‖f z‖ * Real.exp (α * (1 - 7 * h)) ≤ M := by
      have hle : Real.exp (α * (1 - 7 * h)) ≤ Real.exp (α * (Φ z).re) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlo hα_nn)
      exact (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans hbd
    have hdiv := (le_div_iff₀ (Real.exp_pos _)).mpr h1
    refine hdiv.trans_eq ?_
    rw [div_eq_mul_inv, ← Real.exp_neg, Real.rpow_def_of_pos hM_pos, Real.rpow_def_of_pos hε,
      ← Real.exp_add]
    conv_lhs => rw [← Real.exp_log hM_pos]
    rw [← Real.exp_add]
    congr 1
    dsimp only [α]
    rw [Real.log_div hM_pos.ne' hε.ne']; ring
  -- Step 4: Hadamard Three-Circles centered at `(h : ℂ) * I` with `(r₁, r₂, r₃) = (h/2, 2h, 1)`.
  have hcb1_sub2 : Metric.closedBall ((h : ℂ) * I) 1 ⊆ Metric.ball (0 : ℂ) 2 := fun u hu => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖u‖ = ‖(u - (h : ℂ) * I) + (h : ℂ) * I‖ := by ring_nf
      _ ≤ ‖u - (h : ℂ) * I‖ + ‖(h : ℂ) * I‖ := norm_add_le _ _
      _ ≤ 1 + h := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0, Complex.norm_I,
            mul_one]
          linarith
      _ < 2 := by linarith
  have hdiff_cl : DiffContOnCl ℂ f (Metric.ball ((h : ℂ) * I) 1) :=
    ⟨hf.mono (Metric.ball_subset_closedBall.trans hcb1_sub2),
      by rw [closure_ball _ one_ne_zero]; exact hf.continuousOn.mono hcb1_sub2⟩
  intro z hz
  have hz_mid : z ∈ Metric.closedBall ((h : ℂ) * I) (2 * h) := by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖z - (h : ℂ) * I‖ ≤ ‖z‖ + ‖(h : ℂ) * I‖ := norm_sub_le _ _
      _ ≤ h + h := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh0, Complex.norm_I,
            mul_one]
          linarith
      _ = 2 * h := by ring
  have h3c := hadamard_three_circles (c := (h : ℂ) * I) (r₁ := h / 2) (r₂ := 2 * h) (r₃ := 1)
    (M₁ := M ^ (1 - (1 - 7 * h)) * ε ^ (1 - 7 * h)) (M₃ := M)
    (by positivity) (by linarith) (by linarith) (by positivity) hM_pos
    hdiff_cl hball_small (fun u hu => hM u (hcb1_sub2 hu)) z hz_mid
  have hθ_val : Real.log ((2 * h) / (h / 2)) / Real.log (1 / (h / 2)) =
      Real.log 4 / Real.log (2 / h) := by
    rw [show (2 * h) / (h / 2) = 4 by field_simp [hh0.ne']; ring,
      show (1 : ℝ) / (h / 2) = 2 / h by field_simp [hh0.ne']]
  refine h3c.trans_eq ?_
  rw [hθ_val, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hM_pos.le, ← Real.rpow_mul hε.le,
    mul_right_comm, ← Real.rpow_add hM_pos]
  congr 1
  congr 1; dsimp only [γ']; ring

/-- **Arbitrary-Exponent Harmonic Two-Constants Continuation from ANY Positive-Measure Real Set:**
for ANY target exponent `γ ∈ (0, 1)` (arbitrarily close to `1`!), given `ball (E₀ : ℂ) R` and a
measurable subset `A ⊆ Set.Ioo (E₀ - R/2) (E₀ + R/2)` with `volume A > 0`, there exist a density
point `E_* ∈ A` and a radius `r₀ > 0` (independent of `f, M, ε`!) such that for EVERY function
`f` holomorphic on `ball (E₀ : ℂ) R` with `‖f‖ ≤ M` on `ball (E₀ : ℂ) R` and `‖f (t : ℂ)‖ ≤ ε`
for all `t ∈ A` (`0 < ε ≤ M`), `‖f z‖ ≤ M ^ (1 - γ) * ε ^ γ` for ALL `z ∈ closedBall E_* r₀`! -/
public theorem harmonic_two_constants_of_pos_measure_any_exp {E₀ R γ : ℝ} (hR : 0 < R)
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {A : Set ℝ} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ Set.Ioo (E₀ - R / 2) (E₀ + R / 2))
    (hA_pos : 0 < volume A) :
    ∃ E_star ∈ A, ∃ r₀ > 0, Metric.closedBall (E_star : ℂ) r₀ ⊆ Metric.ball (E₀ : ℂ) R ∧
      ∀ (f : ℂ → ℂ) (M ε : ℝ), 0 < ε → ε ≤ M →
        DifferentiableOn ℂ f (Metric.ball (E₀ : ℂ) R) →
        (∀ z ∈ Metric.ball (E₀ : ℂ) R, ‖f z‖ ≤ M) →
        (∀ t ∈ A, ‖f (t : ℂ)‖ ≤ ε) →
        ∀ z ∈ Metric.closedBall (E_star : ℂ) r₀,
          ‖f z‖ ≤ M ^ (1 - γ) * ε ^ γ := by
  set δ : ℝ := (1 - γ) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hδ_lt : δ < 1 := by dsimp only [δ]; linarith
  set h : ℝ := min (1 / 16) (min (δ / 7) (2 * Real.exp (-(Real.log 4 / δ))))
  have hh0 : 0 < h := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hh1 : h ≤ 1 / 16 := min_le_left _ _
  have hγ_le : γ ≤ (1 - 7 * h) * (1 - Real.log 4 / Real.log (2 / h)) := by
    have h7h : 7 * h ≤ δ := by
      have : h ≤ δ / 7 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have h2h_gt : 1 < 2 / h := by rw [one_lt_div hh0]; linarith
    have hlog2h_pos : 0 < Real.log (2 / h) := Real.log_pos h2h_gt
    have hexp_le : Real.exp (Real.log 4 / δ) ≤ 2 / h := by
      have hh_e : h ≤ 2 * Real.exp (-(Real.log 4 / δ)) :=
        (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ hh0]
      have hmul := mul_le_mul_of_nonneg_left hh_e (Real.exp_pos (Real.log 4 / δ)).le
      have hcancel : Real.exp (Real.log 4 / δ) * (2 * Real.exp (-(Real.log 4 / δ))) = 2 := by
        rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      linarith
    have hlog_ge : Real.log 4 / δ ≤ Real.log (2 / h) := by
      have := Real.log_le_log (Real.exp_pos _) hexp_le
      rwa [Real.log_exp] at this
    have hθ_le : Real.log 4 / Real.log (2 / h) ≤ δ := by
      rw [div_le_iff₀ hlog2h_pos]
      have h1 := (div_le_iff₀ hδ_pos).mp hlog_ge
      linarith
    have h2δ : 1 - 2 * δ = γ := by dsimp only [δ]; ring
    have hprod : (1 - δ) * (1 - δ) ≤ (1 - 7 * h) * (1 - Real.log 4 / Real.log (2 / h)) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith [sq_nonneg δ]
  -- Step 1: Lebesgue density point `E_star ∈ A` via `Besicovitch.ae_tendsto_measure_inter_div`.
  have hae := Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ) A
  have hne_bot : (ae (volume.restrict A)).NeBot := by
    rw [MeasureTheory.ae_neBot, ne_eq, MeasureTheory.Measure.restrict_eq_zero]
    exact hA_pos.ne'
  have hex : ∃ E_star ∈ A,
      Tendsto
        (fun r => volume (A ∩ Metric.closedBall E_star r) / volume (Metric.closedBall E_star r))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hae2 : ∀ᵐ x ∂volume.restrict A, x ∈ A ∧
        Tendsto (fun r => volume (A ∩ Metric.closedBall x r) / volume (Metric.closedBall x r))
          (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      filter_upwards [ae_restrict_mem hA_meas, hae] with x hx1 hx2
      exact ⟨hx1, hx2⟩
    exact hae2.exists
  obtain ⟨E_star, hE_star_A, hdens⟩ := hex
  have hIoi : Set.Ioi (ENNReal.ofReal (1 - h ^ 2 / 16)) ∈ 𝓝 (1 : ENNReal) :=
    isOpen_Ioi.mem_nhds (by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by nlinarith))
  have hev := hdens.eventually hIoi
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.mem_nhdsWithin_iff.mp hev
  set s : ℝ := min (δ₀ / 2) (R / 8)
  have hs_pos : 0 < s := lt_min (half_pos hδ₀_pos) (by positivity)
  have hs_dens : ENNReal.ofReal (1 - h ^ 2 / 16) <
      volume (A ∩ Metric.closedBall E_star s) / volume (Metric.closedBall E_star s) :=
    hδ₀ ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos),
      hs_pos⟩
  have hcb_vol : volume (Metric.closedBall E_star s) = ENNReal.ofReal (2 * s) := by
    rw [Real.closedBall_eq_Icc, Real.volume_Icc]; congr 1; ring
  have hvol_As : ENNReal.ofReal ((2 - h ^ 2 / 8) * s) ≤
      volume (A ∩ Metric.closedBall E_star s) := by
    rw [hcb_vol] at hs_dens
    have hne0 : ENNReal.ofReal (2 * s) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hmul := (ENNReal.lt_div_iff_mul_lt (Or.inl hne0) (Or.inl ENNReal.ofReal_ne_top)).mp hs_dens
    rw [← ENNReal.ofReal_mul (by nlinarith)] at hmul
    have heq : (1 - h ^ 2 / 16) * (2 * s) = (2 - h ^ 2 / 8) * s := by ring
    rw [heq] at hmul; exact hmul.le
  have h2s_sub :
      ∀ w ∈ Metric.ball (0 : ℂ) 2, (E_star : ℂ) + (s : ℂ) * w ∈ Metric.ball (E₀ : ℂ) R := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [Metric.mem_ball, dist_eq_norm]
    have hE_d : |E_star - E₀| < R / 2 := by
      have := hA_sub hE_star_A; rw [abs_sub_lt_iff]
      exact ⟨by linarith [this.2], by linarith [this.1]⟩
    have hs_le : s ≤ R / 8 := min_le_right _ _
    calc ‖(E_star : ℂ) + (s : ℂ) * w - (E₀ : ℂ)‖
        = ‖((E_star - E₀ : ℝ) : ℂ) + (s : ℂ) * w‖ := by push_cast; ring_nf
      _ ≤ ‖((E_star - E₀ : ℝ) : ℂ)‖ + ‖(s : ℂ) * w‖ := norm_add_le _ _
      _ = |E_star - E₀| + s * ‖w‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hs_pos]
      _ < R / 2 + (R / 8) * 2 := by nlinarith
      _ < R := by linarith
  refine ⟨E_star, hE_star_A, s * h, by positivity, fun z hz => ?_,
    fun f M ε hε hεM hf hM hA_bd z hz => ?_⟩
  · have hw : (z - (E_star : ℂ)) / (s : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      rw [Metric.mem_ball, dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hs_pos, div_lt_iff₀ hs_pos]
      nlinarith
    have heq : (E_star : ℂ) + (s : ℂ) * ((z - (E_star : ℂ)) / (s : ℂ)) = z := by
      field_simp [Complex.ofReal_ne_zero.mpr hs_pos.ne']; ring
    rw [← heq]; exact h2s_sub _ hw
  · set g : ℂ → ℂ := fun w => f ((E_star : ℂ) + (s : ℂ) * w)
    set A' : Set ℝ := (fun t : ℝ => E_star + s * t) ⁻¹' (A ∩ Metric.closedBall E_star s)
    have hA'_meas : MeasurableSet A' :=
      (hA_meas.inter Metric.isClosed_closedBall.measurableSet).preimage
        (measurable_const.add (measurable_const.mul measurable_id))
    have hA'_sub : A' ⊆ Set.Icc (-1) 1 := fun t ht => by
      have hcb : E_star + s * t ∈ Metric.closedBall E_star s := ht.2
      rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_mul,
        abs_of_pos hs_pos] at hcb
      exact abs_le.mp (by nlinarith)
    have hA'_vol : ENNReal.ofReal (2 - h ^ 2 / 8) ≤ volume A' := by
      have hpre : A' = (s * ·) ⁻¹' ((E_star + ·) ⁻¹' (A ∩ Metric.closedBall E_star s)) := rfl
      rw [hpre, Real.volume_preimage_mul_left hs_pos.ne', MeasureTheory.measure_preimage_add,
        abs_of_pos (inv_pos.mpr hs_pos)]
      calc ENNReal.ofReal (2 - h ^ 2 / 8)
          = ENNReal.ofReal s⁻¹ * ENNReal.ofReal ((2 - h ^ 2 / 8) * s) := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hs_pos.le)]
            congr 1; field_simp [hs_pos.ne']
        _ ≤ ENNReal.ofReal s⁻¹ * volume (A ∩ Metric.closedBall E_star s) :=
            mul_le_mul' le_rfl hvol_As
    have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 2) :=
      hf.comp
        ((differentiable_const _).add
          ((differentiable_const _).mul differentiable_id)).differentiableOn
        h2s_sub
    have hw_mem : (z - (E_star : ℂ)) / (s : ℂ) ∈ Metric.closedBall (0 : ℂ) h := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      rw [Metric.mem_closedBall, dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hs_pos, div_le_iff₀ hs_pos]
      linarith
    have hbd_g := harmonic_two_constants_unit_any_exp hε hεM hh0 hh1 hg_diff
      (fun w hw => hM _ (h2s_sub w hw)) hA'_meas hA'_sub hA'_vol
      (fun t ht => by
        dsimp only [g]
        rw [show (E_star : ℂ) + (s : ℂ) * (t : ℂ) = ((E_star + s * t : ℝ) : ℂ) by push_cast; ring]
        exact hA_bd _ ht.1)
      ((z - (E_star : ℂ)) / (s : ℂ)) hw_mem
    have heq_z : g ((z - (E_star : ℂ)) / (s : ℂ)) = f z := by
      dsimp only [g]; congr 1; field_simp [Complex.ofReal_ne_zero.mpr hs_pos.ne']; ring
    rw [heq_z] at hbd_g
    -- Monotonicity `M^(1 - γ') * ε^γ' ≤ M^(1 - γ) * ε^γ` since `ε ≤ M` and `γ ≤ γ'`.
    have hM_pos : 0 < M := lt_of_lt_of_le hε hεM
    set γ' : ℝ := (1 - 7 * h) * (1 - Real.log 4 / Real.log (2 / h))
    refine hbd_g.trans ?_
    have hrew_rpow : ∀ t : ℝ, M ^ (1 - t) * ε ^ t = M * (ε / M) ^ t := fun t => by
      rw [Real.div_rpow hε.le hM_pos.le, Real.rpow_sub hM_pos, Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos hM_pos t).ne']
    rw [hrew_rpow γ', hrew_rpow γ]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (div_pos hε hM_pos)
        ((div_le_one hM_pos).mpr hεM) hγ_le) hM_pos.le

/-- **Harmonic Two-Constants Continuation from ANY Positive-Measure Real Set (AJ09 §4):**
specialization of `harmonic_two_constants_of_pos_measure_any_exp` to `γ = 1 / 1800`. -/
public theorem harmonic_two_constants_of_pos_measure {E₀ R : ℝ} (hR : 0 < R)
    {A : Set ℝ} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ Set.Ioo (E₀ - R / 2) (E₀ + R / 2))
    (hA_pos : 0 < volume A) :
    ∃ E_star ∈ A, ∃ r₀ > 0, Metric.closedBall (E_star : ℂ) r₀ ⊆ Metric.ball (E₀ : ℂ) R ∧
      ∀ (f : ℂ → ℂ) (M ε : ℝ), 0 < ε → ε ≤ M →
        DifferentiableOn ℂ f (Metric.ball (E₀ : ℂ) R) →
        (∀ z ∈ Metric.ball (E₀ : ℂ) R, ‖f z‖ ≤ M) →
        (∀ t ∈ A, ‖f (t : ℂ)‖ ≤ ε) →
        ∀ z ∈ Metric.closedBall (E_star : ℂ) r₀,
          ‖f z‖ ≤ M ^ (1 - (1 / 1800 : ℝ)) * ε ^ (1 / 1800 : ℝ) :=
  harmonic_two_constants_of_pos_measure_any_exp hR (by norm_num) (by norm_num) hA_meas hA_sub
    hA_pos

/-- **AJ09 §4 Exponential Fourier Decay Continuation from a Positive-Measure Real Set:**
if a sequence of holomorphic functions `c : ℤ → ℂ → ℂ` on `ball (E₀ : ℂ) R` is uniformly bounded
(`‖c k z‖ ≤ M`) and decays exponentially (`‖c k (t : ℂ)‖ ≤ M * exp(-η * |k|)`) on a
positive-measure measurable subset `A ⊆ (E₀ - R/2, E₀ + R/2)`, then on `closedBall (E_* : ℂ) r₀`
around a density point `E_* ∈ A`, `‖c k z‖ ≤ M * exp(-(η / 1800) * |k|)` for ALL `k : ℤ`! -/
public theorem aj09_section_4_fourier_continuation {E₀ R M η : ℝ} (hR : 0 < R)
    (hM_pos : 0 < M) (hη : 0 < η)
    {A : Set ℝ} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ Set.Ioo (E₀ - R / 2) (E₀ + R / 2))
    (hA_pos : 0 < volume A) :
    ∃ E_star ∈ A, ∃ r₀ > 0, Metric.closedBall (E_star : ℂ) r₀ ⊆ Metric.ball (E₀ : ℂ) R ∧
      ∀ (c : ℤ → ℂ → ℂ),
        (∀ k : ℤ, DifferentiableOn ℂ (c k) (Metric.ball (E₀ : ℂ) R)) →
        (∀ k : ℤ, ∀ z ∈ Metric.ball (E₀ : ℂ) R, ‖c k z‖ ≤ M) →
        (∀ k : ℤ, ∀ t ∈ A, ‖c k (t : ℂ)‖ ≤ M * Real.exp (-(η * |(k : ℝ)|))) →
        ∀ k : ℤ, ∀ z ∈ Metric.closedBall (E_star : ℂ) r₀,
          ‖c k z‖ ≤ M * Real.exp (-((η / 1800) * |(k : ℝ)|)) := by
  obtain ⟨E_star, hE_star, r₀, hr₀, hsub, htwo⟩ :=
    harmonic_two_constants_of_pos_measure hR hA_meas hA_sub hA_pos
  refine ⟨E_star, hE_star, r₀, hr₀, hsub, fun c hdiff hM hA k z hz => ?_⟩
  set ε : ℝ := M * Real.exp (-(η * |(k : ℝ)|))
  have hε_pos : 0 < ε := mul_pos hM_pos (Real.exp_pos _)
  have hεM : ε ≤ M := by
    have h1 : Real.exp (-(η * |(k : ℝ)|)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (k : ℝ)])
    nlinarith
  have hbd := htwo (c k) M ε hε_pos hεM (hdiff k) (hM k) (hA k) z hz
  refine hbd.trans_eq ?_
  dsimp only [ε]
  rw [Real.mul_rpow hM_pos.le (Real.exp_pos _).le, ← mul_assoc,
    ← Real.rpow_add hM_pos, show (1 - (1 / 1800 : ℝ)) + 1 / 1800 = 1 by norm_num, Real.rpow_one,
    ← Real.exp_mul]
  congr 2; ring

end HarmonicTwoConstants

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAnalyticM
