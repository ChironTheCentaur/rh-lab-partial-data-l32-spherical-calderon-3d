/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAnalyticM
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuChambersBridge
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuCriticalTenMartini
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuLiouvilleTenMartini
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuLocalization
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuPerfect
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuZeroBetaAndLiouville
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.ContinuousMap.Weierstrass

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complete Proof of the Ten Martini Problem (Avila–Jitomirskaya 2009)

This module closes the final remaining regime (`0 < β(α) < ∞`, `|λ| ≤ e^{-2 β}` or
`|λ| ≥ e^{2 β}`) of Avila–Jitomirskaya (*Annals of Math.* 170 (2009), 303–342) and assembles all
five parameter regimes into the unconditional Ten Martini theorem for every irrational frequency
`α`, every nonzero coupling `λ ≠ 0`, and every phase `θ ∈ ℝ`.

## Architecture

1. **4-Cycle Combinatorial Aubry Duality for Moments (`moment_aubry_duality`):**
   Expanding `(H_{α, λ, θ})^n δ_0` over paths in `Fin n → Fin 4` and applying the 90° step
   involution `(Δx, Δy) ↦ (Δy, -Δx)` gives the exact moment identity
   `∫₀¹ ⟪δ_0, H_{α, λ, θ}^n δ_0⟫ dθ = λ^n ∫₀¹ ⟪δ_0, H_{α, λ⁻¹, θ}^n δ_0⟫ dθ` for all `n : ℕ`.
2. **Spectral Measures, Averaged IDS Measure, and Aubry Pushforward:**
   Via `RealRMK.rieszMeasure` and `cfc`, we construct the individual spectral measure
   `μ_{α, λ, θ}` and averaged spectral measure `ν_{α, λ}`, prove
   `ν_{α, λ}(B) = ∫₀¹ μ_{α, λ, θ}(B) dθ` (by `MeasurableSpace.induction_on_inter`), and prove
   `ν_{α, λ}(B) = ν_{α, λ⁻¹}((λ * ·)⁻¹' B)` (by Weierstrass polynomial approximation).
3. **Poisson-Kernel Bounds from AJ09 Theorem 3.1:**
   Using `aj09_theorem_3_1` and `greenDiag_inv_eq`, whenever `L(E) = 0` on `(a, b)`, we obtain
   uniform `0 < c₁ ≤ ∫₀¹ Im G_{0,0}(E + i y, x) dx ≤ C₁` near `E₀`, implying both
   `0 < ν_{α, λ}((E₁, E₂))` and `ν_{α, λ}(B) ≤ (C₁ / π) * volume B` for all Borel
   `B ⊆ (E₁, E₂)`.
4. **Schnol–Berezanskii Generalized Eigenfunctions (`schnol_berezanskii_ae`):**
   Via `InnerProductSpace.toDual` on `Lp ℂ 2 μ_{α, λ', θ}` and density of `C_c(ℝ, ℂ)` in `L²`,
   for `μ_{α, λ', θ}`-a.e. `E' ∈ σ(H_{α, λ', θ})` there exists a polynomially bounded solution
   `u : ℤ → ℂ` of `IsAMSolution α λ' θ E' u` with `u 0 = 1`.
5. **Dual Eigenfunction → Analytic Reducibility (`fourier_decay_of_dual_eigenfunction`):**
   For any `E ∈ (E₀ - r₀, E₀ + r₀)` admitting an exponentially decaying dual eigenfunction `u` at
   `E / λ`, the Bloch transform `b(w) = ∑ u_k e^{2πi k w}` pulls back via `C_fam E` to an analytic
   nonzero eigen-section `z(w)` on `{|Im w| < δ₁}`, whose logarithmic derivative gives exponential
   decay of `ψ̂_E(k) / (e^{2πi k α} - 1)`.
6. **Harmonic Two-Constants → Puig Contradiction → Five-Regime Ten Martini Assembly:**
   Combining Steps 1–5 with arithmetic localization (`exp_decay_of_isGoodPhase_of_ge_exp_two_beta`)
   gives a positive-measure closed set `A(N₀, m₀)`, which
   `harmonic_two_constants_of_pos_measure_any_exp`
   propagates to a whole interval `(E_* - r_*, E_* + r_*)`, contradicting
   `not_analytic_rot_reducible_at_resonant_angle` at a resonant energy. Combining all five regimes
   yields `ten_martini_unconditional`.
-/

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieuTenMartini

open Complex Filter MeasureTheory Matrix Topology Polynomial
open scoped _root_.lp _root_.InnerProduct _root_.InnerProductSpace ENNReal CompactlySupported
open MathlibExt.Analysis.InnerProductSpace.BilateralShiftOperator
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuSpectrumLyapunov
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuKotaniM
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAnalyticM
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuZeroBeta
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuLocalization

/-! ## Section 1: 4-Cycle Combinatorial Aubry Duality for Moments -/

section MomentAubryDuality

/-- Step displacement `Δx ∈ {-1, +1, 0, 0}` for the 4 summands of `H_{α, λ, θ}`. -/
private def stepDx : Fin 4 → ℤ
  | 0 => -1
  | 1 => 1
  | 2 => 0
  | 3 => 0

/-- Dual phase step `Δy ∈ {0, 0, +1, -1}` for the 4 summands of `H_{α, λ, θ}`. -/
private def stepDy : Fin 4 → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => -1

/-- Coupling weight for each of the 4 summands of `H_{α, λ, θ}`. -/
private def stepWt (coupling : ℝ) : Fin 4 → ℂ
  | 0 => 1
  | 1 => 1
  | 2 => (coupling : ℂ)
  | 3 => (coupling : ℂ)

/-- The 90° rotation bijection on `Fin 4` implementing Aubry duality `(Δx, Δy) ↦ (Δy, -Δx)`. -/
private def stepRot : Fin 4 ≃ Fin 4 where
  toFun
    | 0 => 2
    | 1 => 3
    | 2 => 1
    | 3 => 0
  invFun
    | 0 => 3
    | 1 => 2
    | 2 => 0
    | 3 => 1
  left_inv s := by fin_cases s <;> rfl
  right_inv s := by fin_cases s <;> rfl

private theorem stepDx_rot (s : Fin 4) : stepDx (stepRot s) = stepDy s := by
  fin_cases s <;> rfl

private theorem stepDy_rot (s : Fin 4) : stepDy (stepRot s) = -stepDx s := by
  fin_cases s <;> rfl

private theorem stepDx_mul_stepDy (s : Fin 4) : stepDx s * stepDy s = 0 := by
  fin_cases s <;> rfl

private theorem coupling_mul_stepWt_inv_rot {coupling : ℝ} (hc : coupling ≠ 0) (s : Fin 4) :
    (coupling : ℂ) * stepWt coupling⁻¹ s = stepWt coupling (stepRot s) := by
  have hcC : (coupling : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  fin_cases s <;> simp [stepWt, stepRot, hcC]

/-- Action of `H_{α, λ, θ}` on a basis vector `δ_x`: sum over the 4 step directions `s : Fin 4`. -/
private theorem almostMathieuCLM_unitSiteVec (α coupling θ : ℝ) (x : ℤ) :
    almostMathieuCLM α coupling θ (unitSiteVec x) =
      ∑ s : Fin 4,
        (stepWt coupling s *
          cexp (2 * Real.pi * I * (stepDy s : ℂ) * ((θ : ℂ) + (x : ℂ) * (α : ℂ)))) •
        unitSiteVec (x + stepDx s) := by
  apply lp.ext
  funext k
  rw [almostMathieuCLM_apply]
  have hsum_apply : (∑ s : Fin 4,
      (stepWt coupling s *
        cexp (2 * Real.pi * I * (stepDy s : ℂ) * ((θ : ℂ) + (x : ℂ) * (α : ℂ)))) •
      unitSiteVec (x + stepDx s) : EllTwo) k =
      ∑ s : Fin 4,
        (stepWt coupling s *
          cexp (2 * Real.pi * I * (stepDy s : ℂ) * ((θ : ℂ) + (x : ℂ) * (α : ℂ)))) *
        unitSiteVec (x + stepDx s) k := by
    have hcoe : ∀ (S : Finset (Fin 4)) (f : Fin 4 → EllTwo),
        (∑ s ∈ S, f s : EllTwo) k = ∑ s ∈ S, f s k := by
      intro S f
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]
    rw [hcoe]
    refine Finset.sum_congr rfl fun s _ => by simp
  rw [hsum_apply, Fin.sum_univ_four]
  simp only [stepWt, stepDy, stepDx, unitSiteVec_apply, Int.cast_zero, Int.cast_one,
    Int.cast_neg, mul_zero, zero_mul, Complex.exp_zero, mul_one, one_mul, add_zero]
  have h1 : (k + 1 = x) ↔ (k = x + -1) := by omega
  have h2 : (k - 1 = x) ↔ (k = x + 1) := by omega
  have hcos : ((2 * coupling * Real.cos (2 * Real.pi * (θ + (k : ℝ) * α)) : ℝ) : ℂ) =
      (coupling : ℂ) * cexp (2 * Real.pi * I * 1 * ((θ : ℂ) + (k : ℂ) * (α : ℂ))) +
      (coupling : ℂ) * cexp (2 * Real.pi * I * (-1) * ((θ : ℂ) + (k : ℂ) * (α : ℂ))) := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos,
      Complex.cos]
    have harg : (2 * Real.pi * (θ + (k : ℝ) * α) : ℝ) * I =
        2 * Real.pi * I * 1 * ((θ : ℂ) + (k : ℂ) * (α : ℂ)) := by push_cast; ring
    have harg' : -((2 * Real.pi * (θ + (k : ℝ) * α) : ℝ) : ℂ) * I =
        2 * Real.pi * I * (-1) * ((θ : ℂ) + (k : ℂ) * (α : ℂ)) := by push_cast; ring
    rw [harg, harg']
    ring
  by_cases hkx : k = x
  · subst hkx
    have hne1 : ¬ (k + 1 = k) := by omega
    have hne2 : ¬ (k - 1 = k) := by omega
    have hne3 : ¬ (k = k + -1) := by omega
    have hne4 : ¬ (k = k + 1) := by omega
    simp only [hne1, hne2, hne3, hne4, ↓reduceIte, mul_one, zero_add, add_zero, hcos]
  · simp only [hkx, ↓reduceIte, mul_zero, add_zero, h1, h2]

/-- Running position along a path `w : Fin n → Fin 4` before step `j`. -/
private def pathPos {n : ℕ} (w : Fin n → Fin 4) (j : Fin n) : ℤ :=
  ∑ i : Fin n with i < j, stepDx (w i)

/-- Total `x`-displacement of a path `w : Fin n → Fin 4`. -/
private def pathTotalDx {n : ℕ} (w : Fin n → Fin 4) : ℤ :=
  ∑ i : Fin n, stepDx (w i)

/-- Total `y`-displacement of a path `w : Fin n → Fin 4`. -/
private def pathTotalDy {n : ℕ} (w : Fin n → Fin 4) : ℤ :=
  ∑ i : Fin n, stepDy (w i)

/-- Signed area phase exponent `∑_{i < j} Δx(w_i) Δy(w_j)` of a path `w : Fin n → Fin 4`. -/
private def pathArea {n : ℕ} (w : Fin n → Fin 4) : ℤ :=
  ∑ j : Fin n, pathPos w j * stepDy (w j)

/-- Exact path expansion of `(H_{α, λ, θ})^n δ_0`. -/
private theorem almostMathieuCLM_pow_unitSiteVec_zero (α coupling θ : ℝ) (n : ℕ) :
    ((almostMathieuCLM α coupling θ) ^ n) (unitSiteVec 0) =
      ∑ w : Fin n → Fin 4,
        ((∏ j : Fin n, stepWt coupling (w j)) *
          cexp (2 * Real.pi * I *
            ((pathTotalDy w : ℂ) * (θ : ℂ) + (pathArea w : ℂ) * (α : ℂ)))) •
        unitSiteVec (pathTotalDx w) := by
  induction n with
  | zero =>
    simp [pathTotalDx, pathTotalDy, pathArea]
  | succ n ih =>
    rw [pow_succ']
    change almostMathieuCLM α coupling θ
        (((almostMathieuCLM α coupling θ) ^ n) (unitSiteVec 0)) = _
    rw [ih, map_sum]
    simp_rw [map_smul, almostMathieuCLM_unitSiteVec α coupling θ, Finset.smul_sum, smul_smul]
    -- Reindex `(w, s) : (Fin n → Fin 4) × Fin 4` to `Fin (n + 1) → Fin 4` via `Fin.snoc`.
    let e : ((Fin n → Fin 4) × Fin 4) ≃ (Fin (n + 1) → Fin 4) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun v => (Fin.init v, v (Fin.last n))
        left_inv := fun ⟨w, s⟩ => by simp [Fin.init_snoc, Fin.snoc_last]
        right_inv := fun v => Fin.snoc_init_self v }
    rw [← Finset.sum_product']
    refine Fintype.sum_equiv e _ _ fun ⟨w, s⟩ => ?_
    have hdx : pathTotalDx (Fin.snoc w s) = pathTotalDx w + stepDx s := by
      simp only [pathTotalDx, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    have hdy : pathTotalDy (Fin.snoc w s) = pathTotalDy w + stepDy s := by
      simp only [pathTotalDy, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    have hwt : (∏ j : Fin (n + 1), stepWt coupling (Fin.snoc (α := fun _ => Fin 4) w s j)) =
        (∏ j : Fin n, stepWt coupling (w j)) * stepWt coupling s := by
      simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    have harea : pathArea (Fin.snoc w s) = pathArea w + pathTotalDx w * stepDy s := by
      simp only [pathArea, Fin.sum_univ_castSucc, Fin.snoc_last]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fin.snoc_castSucc]
        congr 1
        simp only [pathPos]
        rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
        have hlast : ¬ (Fin.last n < j.castSucc) := not_lt.mpr (Fin.le_last _)
        simp only [hlast, ↓reduceIte, add_zero, Fin.snoc_castSucc]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Fin.castSucc_lt_castSucc_iff]
      · congr 1
        simp only [pathPos, pathTotalDx]
        rw [Finset.sum_filter, Fin.sum_univ_castSucc]
        have hlast : ¬ (Fin.last n < Fin.last n) := lt_irrefl _
        simp only [hlast, ↓reduceIte, add_zero, Fin.snoc_castSucc]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Fin.castSucc_lt_last]
    dsimp only [e, Equiv.coe_fn_mk]
    rw [hdx, hdy, hwt, harea]
    congr 1
    calc (∏ j : Fin n, stepWt coupling (w j)) *
          cexp (2 * Real.pi * I * ((pathTotalDy w : ℂ) * θ + (pathArea w : ℂ) * α)) *
          (stepWt coupling s *
            cexp (2 * Real.pi * I * (stepDy s : ℂ) * (θ + (pathTotalDx w : ℂ) * α)))
        = ((∏ j : Fin n, stepWt coupling (w j)) * stepWt coupling s) *
          (cexp (2 * Real.pi * I * ((pathTotalDy w : ℂ) * θ + (pathArea w : ℂ) * α)) *
            cexp (2 * Real.pi * I * (stepDy s : ℂ) * (θ + (pathTotalDx w : ℂ) * α))) := by ring
      _ = _ := by
          congr 1
          rw [← Complex.exp_add]
          congr 1; push_cast; ring

/-- On any closed loop (`∑ Δx = 0` and `∑ Δy = 0`), rotating every step by `stepRot` preserves
the signed area `pathArea`. -/
private theorem pathArea_comp_rot {n : ℕ} {w : Fin n → Fin 4}
    (hx : pathTotalDx w = 0) (_hy : pathTotalDy w = 0) :
    pathArea (stepRot ∘ w) = pathArea w := by
  -- `pathArea (stepRot ∘ w) = - ∑_{i < j} dy(w_i) dx(w_j)` and
  -- `∑_{i < j} dx(w_i) dy(w_j) + ∑_{i < j} dy(w_i) dx(w_j) = (∑ dx)(∑ dy) - ∑ dx dy = 0`.
  have hrot : pathArea (stepRot ∘ w) =
      -(∑ j : Fin n, (∑ i : Fin n with i < j, stepDy (w i)) * stepDx (w j)) := by
    simp only [pathArea, pathPos, Function.comp_apply, stepDx_rot, stepDy_rot, mul_neg,
      Finset.sum_neg_distrib]
  rw [hrot]
  have hsum_all : (∑ i : Fin n, ∑ j : Fin n, stepDx (w i) * stepDy (w j)) = 0 := by
    rw [← Finset.sum_mul_sum]
    change pathTotalDx w * pathTotalDy w = 0
    rw [hx, zero_mul]
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, stepDx (w i) * stepDy (w j)) =
      (∑ j : Fin n, (∑ i : Fin n with i < j, stepDx (w i)) * stepDy (w j)) +
      (∑ j : Fin n, (∑ i : Fin n with i < j, stepDy (w i)) * stepDx (w j)) +
      (∑ i : Fin n, stepDx (w i) * stepDy (w i)) := by
    have hdiag : ∀ i j : Fin n,
        stepDx (w i) * stepDy (w j) =
          (if i < j then stepDx (w i) * stepDy (w j) else 0) +
          (if j < i then stepDx (w i) * stepDy (w j) else 0) +
          (if i = j then stepDx (w i) * stepDy (w j) else 0) := by
      intro i j
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, not_lt.mpr h.le, ne_of_lt h]
      · simp
      · simp [h, not_lt.mpr h.le, ne_of_gt h]
    calc (∑ i : Fin n, ∑ j : Fin n, stepDx (w i) * stepDy (w j))
        = (∑ i : Fin n, ∑ j : Fin n, if i < j then stepDx (w i) * stepDy (w j) else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if j < i then stepDx (w i) * stepDy (w j) else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if i = j then stepDx (w i) * stepDy (w j) else 0) := by
            simp_rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hdiag i j
      _ = _ := by
            congr 1
            · congr 1
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.sum_mul, Finset.sum_filter]
              · refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_mul, Finset.sum_filter]
                refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
            · refine Finset.sum_congr rfl fun i _ => ?_
              simp
  have hdiag0 : (∑ i : Fin n, stepDx (w i) * stepDy (w i)) = 0 :=
    Finset.sum_eq_zero fun i _ => stepDx_mul_stepDy (w i)
  rw [hsum_all, hdiag0, add_zero] at hsplit
  change 0 = pathArea w + _ at hsplit
  linarith

/-- **4-Cycle Combinatorial Aubry Duality for Moments:**
for every `α`, nonzero `coupling`, and `n : ℕ`,
`∫₀¹ ⟪δ_0, H_{α, λ, θ}^n δ_0⟫ dθ = λ^n ∫₀¹ ⟪δ_0, H_{α, λ⁻¹, θ}^n δ_0⟫ dθ`. -/
public theorem moment_aubry_duality (α : ℝ) {coupling : ℝ} (hc : coupling ≠ 0) (n : ℕ) :
    (∫ θ in (0 : ℝ)..1,
        ⟪unitSiteVec 0, ((almostMathieuCLM α coupling θ) ^ n) (unitSiteVec 0)⟫_ℂ) =
      (coupling : ℂ) ^ n *
        (∫ θ in (0 : ℝ)..1,
          ⟪unitSiteVec 0, ((almostMathieuCLM α coupling⁻¹ θ) ^ n) (unitSiteVec 0)⟫_ℂ) := by
  have hortho : ∀ m : ℤ,
      (∫ θ in (0 : ℝ)..1, cexp (2 * Real.pi * I * (m : ℂ) * (θ : ℂ))) =
        if m = 0 then 1 else 0 := by
    intro m
    split_ifs with hm
    · subst hm; simp
    · have hc_ne : (2 * (Real.pi : ℂ) * I * (m : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
          (Int.cast_ne_zero.mpr hm)
      rw [integral_exp_mul_complex hc_ne]
      have h1 : cexp (2 * Real.pi * I * (m : ℂ) * (1 : ℂ)) = 1 := by
        rw [mul_one, show 2 * (Real.pi : ℂ) * I * (m : ℂ) = (m : ℂ) * (2 * Real.pi * I) by ring,
          Complex.exp_int_mul_two_pi_mul_I]
      simp only [Complex.ofReal_one, Complex.ofReal_zero]
      rw [h1, mul_zero, Complex.exp_zero, sub_self, zero_div]
  have hformula : ∀ (μ : ℝ),
      (∫ θ in (0 : ℝ)..1,
          ⟪unitSiteVec 0, ((almostMathieuCLM α μ θ) ^ n) (unitSiteVec 0)⟫_ℂ) =
        ∑ w : Fin n → Fin 4,
          if pathTotalDx w = 0 ∧ pathTotalDy w = 0 then
            (∏ j : Fin n, stepWt μ (w j)) * cexp (2 * Real.pi * I * (pathArea w : ℂ) * (α : ℂ))
          else 0 := by
    intro μ
    have hinner : ∀ θ : ℝ,
        ⟪unitSiteVec 0, ((almostMathieuCLM α μ θ) ^ n) (unitSiteVec 0)⟫_ℂ =
          ∑ w : Fin n → Fin 4,
            if pathTotalDx w = 0 then
              (∏ j : Fin n, stepWt μ (w j)) *
                cexp (2 * Real.pi * I * (pathArea w : ℂ) * (α : ℂ)) *
                cexp (2 * Real.pi * I * (pathTotalDy w : ℂ) * (θ : ℂ))
            else 0 := by
      intro θ
      rw [almostMathieuCLM_pow_unitSiteVec_zero α μ θ n, inner_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [inner_smul_right, inner_unitSiteVec_eq, unitSiteVec_apply]
      by_cases h0 : pathTotalDx w = 0
      · simp only [h0, ↓reduceIte, mul_one]
        symm
        rw [mul_assoc, ← Complex.exp_add]
        congr 2; ring
      · have h0' : (0 : ℤ) ≠ pathTotalDx w := Ne.symm h0
        simp [h0, h0']
    simp_rw [hinner]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hx : pathTotalDx w = 0
      · simp only [hx, ↓reduceIte, true_and, intervalIntegral.integral_const_mul, hortho]
        split_ifs <;> simp
      · simp [hx]
    · intro w _
      by_cases hx : pathTotalDx w = 0
      · simp only [hx, ↓reduceIte]
        exact (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 1
      · simp only [hx, ↓reduceIte]
        exact intervalIntegrable_const
  rw [hformula coupling, hformula coupling⁻¹, Finset.mul_sum]
  let e : (Fin n → Fin 4) ≃ (Fin n → Fin 4) := Equiv.piCongrRight fun _ => stepRot
  refine (Fintype.sum_equiv e _ _ fun w => ?_).symm
  have he_eq : e w = stepRot ∘ w := rfl
  simp only [he_eq]
  have hdx' : pathTotalDx (stepRot ∘ w) = pathTotalDy w := by
    simp only [pathTotalDx, pathTotalDy, Function.comp_apply, stepDx_rot]
  have hdy' : pathTotalDy (stepRot ∘ w) = -pathTotalDx w := by
    simp only [pathTotalDx, pathTotalDy, Function.comp_apply, stepDy_rot, Finset.sum_neg_distrib]
  by_cases hloop : pathTotalDx w = 0 ∧ pathTotalDy w = 0
  · rcases hloop with ⟨hx, hy⟩
    simp only [hx, hy, hdx', hdy', neg_zero, and_self, ↓reduceIte]
    rw [pathArea_comp_rot hx hy, ← mul_assoc]
    congr 1
    have hpow : (coupling : ℂ) ^ n = ∏ _j : Fin n, (coupling : ℂ) := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => coupling_mul_stepWt_inv_rot hc (w j)
  · have hloop' : ¬ (pathTotalDx (stepRot ∘ w) = 0 ∧ pathTotalDy (stepRot ∘ w) = 0) := by
      rw [hdx', hdy', neg_eq_zero]
      exact fun ⟨a, b⟩ => hloop ⟨b, a⟩
    simp [hloop, hloop']

end MomentAubryDuality

/-! ## Section 2: Spectral Measures, Averaged IDS Measure, and Aubry Pushforward -/

section SpectralMeasuresAndIDS

/-- Real isometric continuous functional calculus for self-adjoint bounded operators on `EllTwo`.
(Explicitly instantiated because `EllTwo = lp (fun _ : ℤ => ℂ) 2` carries a direct `ℝ`-module
structure from `lp.module` rather than `Algebra.restrictScalars ℝ ℂ`.) -/
private noncomputable instance :
    IsometricContinuousFunctionalCalculus ℝ (EllTwo →L[ℂ] EllTwo) IsSelfAdjoint :=
  SpectrumRestricts.isometric_cfc (A := EllTwo →L[ℂ] EllTwo) Complex.reCLM
    Complex.isometry_ofReal (.zero _) fun a => by
      refine ⟨fun ha => ⟨ha.isStarNormal, ⟨fun x hx => ?_, Complex.ofReal_re⟩⟩, ?_⟩
      · rcases (quasispectrum_eq_spectrum_union_zero ℂ a).subset hx with hx' | hx0
        · have h1 : cfc (fun z : ℂ => star z) a = cfc (fun z : ℂ => z) a := by
            rw [cfc_star, cfc_id' ℂ a]; exact ha.star_eq
          have h2 := eqOn_of_cfc_eq_cfc h1
          exact Complex.conj_eq_iff_re.mp (by simpa using h2 hx')
        · rw [Set.mem_singleton_iff.mp hx0]; simp
      · rintro ⟨ha₁, ha₂⟩
        rw [isSelfAdjoint_iff]
        nth_rw 2 [← cfc_id ℂ a]
        rw [← cfc_star_id a (R := ℂ)]
        refine cfc_congr fun x hx => ?_
        obtain ⟨r, -, rfl⟩ := ha₂.algebraMap_image.symm ▸ hx
        exact Complex.conj_ofReal _

/-- Compactly supported real bump equal to `1` on `[-R, R]` and vanishing outside
`[-R - 1, R + 1]`. -/
private noncomputable def bumpCc (R : ℝ) : C_c(ℝ, ℝ) :=
  { toFun := fun t => max 0 (min 1 (R + 1 - |t|))
    continuous_toFun := by fun_prop
    hasCompactSupport' := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := -(R + 2)) (b := R + 2)) fun t ht => ?_
      rw [Function.mem_support] at ht
      have hpos : 0 < R + 1 - |t| := by
        by_contra hle; push Not at hle
        have hle1 : R + 1 - |t| ≤ 1 := by linarith
        exact ht (by rw [min_eq_right hle1, max_eq_left hle])
      have habs : |t| ≤ R + 2 := by linarith
      exact abs_le.mp habs }

private theorem bumpCc_eq_one {R t : ℝ} (ht : |t| ≤ R) : bumpCc R t = 1 := by
  change max 0 (min 1 (R + 1 - |t|)) = 1
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private theorem bumpCc_nonneg (R t : ℝ) : 0 ≤ bumpCc R t := le_max_left _ _

private theorem bumpCc_le_one (R t : ℝ) : bumpCc R t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private theorem real_smul_ellTwo (r : ℝ) (v : EllTwo) : r • v = (r : ℂ) • v :=
  (algebraMap_smul ℂ r v).symm

private theorem real_smul_clm (r : ℝ) (T : EllTwo →L[ℂ] EllTwo) : r • T = (r : ℂ) • T :=
  ContinuousLinearMap.ext fun u => by
    rw [smul_apply, smul_apply]
    exact real_smul_ellTwo r (T u)

/-- For a self-adjoint operator `H : EllTwo →L[ℂ] EllTwo`, `⟪e₀, cfc f H e₀⟫_ℂ` is real for every
continuous `f : ℝ → ℝ`, and nonnegative whenever `0 ≤ f`. -/
private theorem inner_cfc_selfAdjoint_im_zero {H : EllTwo →L[ℂ] EllTwo}
    (_hH : IsSelfAdjoint H) (f : ℝ → ℝ) :
    (⟪unitSiteVec 0, cfc f H (unitSiteVec 0)⟫_ℂ).im = 0 := by
  have hTsa : IsSelfAdjoint (cfc f H) := cfc_predicate f H
  have hconj : starRingEnd ℂ ⟪unitSiteVec 0, cfc f H (unitSiteVec 0)⟫_ℂ =
      ⟪unitSiteVec 0, cfc f H (unitSiteVec 0)⟫_ℂ := by
    rw [inner_conj_symm]
    have hadj : ContinuousLinearMap.adjoint (cfc f H) = cfc f H := hTsa
    rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
  exact Complex.conj_eq_iff_im.mp hconj

private theorem inner_cfc_nonneg {H : EllTwo →L[ℂ] EllTwo} (_hH : IsSelfAdjoint H)
    {f : ℝ → ℝ} (hf : Continuous f) (hnn : ∀ t : ℝ, 0 ≤ f t) :
    0 ≤ (⟪unitSiteVec 0, cfc f H (unitSiteVec 0)⟫_ℂ).re := by
  let g : ℝ → ℝ := fun t => Real.sqrt (f t)
  have hg : Continuous g := Real.continuous_sqrt.comp hf
  have hsq : cfc f H = cfc g H * cfc g H := by
    rw [← cfc_mul g g H hg.continuousOn hg.continuousOn]
    exact cfc_congr fun t _ => (Real.mul_self_sqrt (hnn t)).symm
  have hgsa : ContinuousLinearMap.adjoint (cfc g H) = cfc g H := cfc_predicate g H
  rw [hsq]
  change 0 ≤ (⟪unitSiteVec 0, cfc g H (cfc g H (unitSiteVec 0))⟫_ℂ).re
  rw [← ContinuousLinearMap.adjoint_inner_left, hgsa, inner_self_eq_norm_sq_to_K]
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re]
  positivity

/-- Spectral positive linear functional `f ↦ Re ⟪δ₀, cfc f H δ₀⟫_ℂ` on `C_c(ℝ, ℝ)`. -/
private noncomputable def specFunctional (H : EllTwo →L[ℂ] EllTwo) (hH : IsSelfAdjoint H) :
    C_c(ℝ, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun f => (⟪unitSiteVec 0, cfc (f : ℝ → ℝ) H (unitSiteVec 0)⟫_ℂ).re
      map_add' := fun f g => by
        have hadd : cfc (fun t => f t + g t) H = cfc (f : ℝ → ℝ) H + cfc (g : ℝ → ℝ) H :=
          cfc_add (a := H) (f : ℝ → ℝ) (g : ℝ → ℝ) f.continuous.continuousOn
            g.continuous.continuousOn
        change (⟪unitSiteVec 0, cfc (fun t => f t + g t) H (unitSiteVec 0)⟫_ℂ).re = _
        rw [hadd, add_apply, inner_add_right, Complex.add_re]
      map_smul' := fun c f => by
        have hsmul : cfc (fun t => c * f t) H = c • cfc (f : ℝ → ℝ) H :=
          cfc_smul c (f : ℝ → ℝ) H f.continuous.continuousOn
        change (⟪unitSiteVec 0, cfc (fun t => c * f t) H (unitSiteVec 0)⟫_ℂ).re = _
        rw [hsmul, smul_apply, real_smul_ellTwo, inner_smul_right,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          RingHom.id_apply, smul_eq_mul] }
    fun f hf => inner_cfc_nonneg hH f.continuous hf

/-- Spectral measure `μ_H := RealRMK.rieszMeasure (specFunctional H hH)` at site `δ₀`. -/
private noncomputable def specMeasure (H : EllTwo →L[ℂ] EllTwo) (hH : IsSelfAdjoint H) :
    Measure ℝ :=
  RealRMK.rieszMeasure (specFunctional H hH)

private instance regular_specMeasure (H : EllTwo →L[ℂ] EllTwo) (hH : IsSelfAdjoint H) :
    (specMeasure H hH).Regular :=
  RealRMK.regular_rieszMeasure (specFunctional H hH)

private theorem integral_specMeasure_Cc {H : EllTwo →L[ℂ] EllTwo} (hH : IsSelfAdjoint H)
    (f : C_c(ℝ, ℝ)) :
    ∫ t, f t ∂(specMeasure H hH) =
      (⟪unitSiteVec 0, cfc (f : ℝ → ℝ) H (unitSiteVec 0)⟫_ℂ).re :=
  RealRMK.integral_rieszMeasure (specFunctional H hH) f

/-- `specMeasure H hH` vanishes outside `spectrum ℝ H`. -/
private theorem specMeasure_compl_spectrum_eq_zero {H : EllTwo →L[ℂ] EllTwo}
    (hH : IsSelfAdjoint H) :
    specMeasure H hH (spectrum ℝ H)ᶜ = 0 := by
  have hopen : IsOpen (spectrum ℝ H)ᶜ := (spectrum.isClosed H).isOpen_compl
  rw [hopen.measure_eq_iSup_isCompact (specMeasure H hH)]
  refine ENNReal.iSup_eq_zero.mpr fun K => ENNReal.iSup_eq_zero.mpr fun hKU =>
    ENNReal.iSup_eq_zero.mpr fun hK => ?_
  obtain ⟨f, hfK, hfcpt, hftsupp, hf01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK hopen hKU
  let fc : C_c(ℝ, ℝ) := ⟨f, hasCompactSupport_def.mpr hfcpt⟩
  have hle : specMeasure H hH K ≤ ENNReal.ofReal (specFunctional H hH fc) :=
    RealRMK.rieszMeasure_le_of_eq_one (specFunctional H hH) (fun x => (hf01 x).1) hK hfK
  have hzero : specFunctional H hH fc = 0 := by
    change (⟪unitSiteVec 0, cfc (fc : ℝ → ℝ) H (unitSiteVec 0)⟫_ℂ).re = 0
    have hcfc0 : cfc (fc : ℝ → ℝ) H = 0 := by
      rw [← cfc_zero ℝ H]
      refine cfc_congr fun t ht => ?_
      have hnot : t ∉ tsupport (fc : ℝ → ℝ) := fun hmem => hftsupp hmem ht
      exact image_eq_zero_of_notMem_tsupport hnot
    rw [hcfc0, zero_apply, inner_zero_right, Complex.zero_re]
  rw [hzero, ENNReal.ofReal_zero] at hle
  exact le_antisymm hle zero_le

private theorem specMeasure_compl_Icc_eq_zero (H : EllTwo →L[ℂ] EllTwo)
    (hH : IsSelfAdjoint H) :
    specMeasure H hH (Set.Icc (-(‖H‖ + 1)) (‖H‖ + 1))ᶜ = 0 := by
  have hspec_sub : spectrum ℝ H ⊆ Set.Icc (-(‖H‖ + 1)) (‖H‖ + 1) := fun t ht => by
    have hle : ‖t‖ ≤ ‖H‖ := spectrum.norm_le_norm_of_mem ht
    rw [Real.norm_eq_abs] at hle
    exact abs_le.mp (by linarith)
  exact measure_mono_null (Set.compl_subset_compl.mpr hspec_sub)
    (specMeasure_compl_spectrum_eq_zero hH)

/-- Every `specMeasure H hH` is a probability measure (`specMeasure H hH univ = 1`). -/
private theorem specMeasure_univ_eq_one {H : EllTwo →L[ℂ] EllTwo} (hH : IsSelfAdjoint H) :
    specMeasure H hH Set.univ = 1 := by
  set R : ℝ := ‖H‖ + 1
  have hspec_sub : spectrum ℝ H ⊆ Set.Icc (-R) R := fun t ht => by
    have hle : ‖t‖ ≤ ‖H‖ := spectrum.norm_le_norm_of_mem ht
    rw [Real.norm_eq_abs] at hle
    exact abs_le.mp (by dsimp only [R]; linarith)
  have hb_eq1 : ∀ t ∈ spectrum ℝ H, bumpCc R t = 1 := fun t ht =>
    bumpCc_eq_one (abs_le.mpr (hspec_sub ht))
  have hb_int : ∫ t, bumpCc R t ∂(specMeasure H hH) = 1 := by
    rw [integral_specMeasure_Cc hH]
    have hcfc1 : cfc (bumpCc R : ℝ → ℝ) H = 1 := by
      rw [← cfc_one ℝ H (ha := hH)]
      exact cfc_congr hb_eq1
    rw [hcfc1, one_apply_eq_self, inner_self_eq_norm_sq_to_K, norm_unitSiteVec]
    simp
  have hK_cpt : IsCompact (Set.Icc (-R) R) := isCompact_Icc
  have hcompl0 : specMeasure H hH (Set.Icc (-R) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hspec_sub) (specMeasure_compl_spectrum_eq_zero hH)
  have huniv_eq : specMeasure H hH Set.univ = specMeasure H hH (Set.Icc (-R) R) := by
    have h1 := measure_add_measure_compl (μ := specMeasure H hH) (s := Set.Icc (-R) R)
      measurableSet_Icc
    rw [hcompl0, add_zero] at h1
    exact h1.symm
  have hfin : specMeasure H hH Set.univ < ⊤ := by
    rw [huniv_eq]
    exact hK_cpt.measure_lt_top
  have : IsFiniteMeasure (specMeasure H hH) := ⟨hfin⟩
  have hae : (fun t => bumpCc R t) =ᵐ[specMeasure H hH] fun _ => (1 : ℝ) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun t ht => ?_) (specMeasure_compl_spectrum_eq_zero hH)
    intro hspec
    exact ht (hb_eq1 t hspec)
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one, Measure.real] at hb_int
  exact (ENNReal.toReal_eq_one_iff _).mp hb_int

private instance isProbabilityMeasure_specMeasure {H : EllTwo →L[ℂ] EllTwo}
    (hH : IsSelfAdjoint H) : IsProbabilityMeasure (specMeasure H hH) :=
  ⟨specMeasure_univ_eq_one hH⟩

/-- Integration identity `∫ t, f t ∂(specMeasure H hH) = Re ⟪δ₀, cfc f H δ₀⟫_ℂ` for ALL
continuous `f : ℝ → ℝ` (not just compactly supported!). -/
private theorem integral_specMeasure_continuous {H : EllTwo →L[ℂ] EllTwo} (hH : IsSelfAdjoint H)
    {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ t, f t ∂(specMeasure H hH) = (⟪unitSiteVec 0, cfc f H (unitSiteVec 0)⟫_ℂ).re := by
  set R : ℝ := ‖H‖ + 1
  have hspec_sub : spectrum ℝ H ⊆ Set.Icc (-R) R := fun t ht => by
    have hle : ‖t‖ ≤ ‖H‖ := spectrum.norm_le_norm_of_mem ht
    rw [Real.norm_eq_abs] at hle
    exact abs_le.mp (by dsimp only [R]; linarith)
  let fc : C_c(ℝ, ℝ) :=
    { toFun := fun t => f t * bumpCc R t
      continuous_toFun := hf.mul (bumpCc R).continuous
      hasCompactSupport' := (bumpCc R).hasCompactSupport.mul_left }
  have hagree : ∀ t ∈ spectrum ℝ H, fc t = f t := fun t ht => by
    change f t * bumpCc R t = f t
    rw [bumpCc_eq_one (abs_le.mpr (hspec_sub ht)), mul_one]
  have hae : (fun t => f t) =ᵐ[specMeasure H hH] fun t => fc t := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun t ht => ?_) (specMeasure_compl_spectrum_eq_zero hH)
    intro hspec; exact ht (hagree t hspec).symm
  rw [integral_congr_ae hae, integral_specMeasure_Cc hH fc]
  congr 2
  exact congrArg (fun T : EllTwo →L[ℂ] EllTwo => T (unitSiteVec 0))
    (cfc_congr hagree)

/-- Continuity of `θ ↦ cfc f (almostMathieuCLM α coupling θ)` for every continuous `f : ℝ → ℝ`. -/
private theorem continuous_cfc_almostMathieuCLM_phase (α coupling : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) :
    Continuous fun θ : ℝ => cfc f (almostMathieuCLM α coupling θ) := by
  set M : ℝ := 2 + 2 * |coupling|
  refine Continuous.cfc' (isCompact_Icc (a := -M) (b := M)) f
    (continuous_almostMathieuCLM_phase α coupling) (fun θ t ht => ?_)
    hf.continuousOn (fun θ => isSelfAdjoint_almostMathieuCLM α coupling θ)
  have htC : (t : ℂ) ∈ spectrum ℂ (almostMathieuCLM α coupling θ) := by
    have := (spectrum.algebraMap_mem_iff ℂ).mpr ht
    simpa using this
  have hle : |t| ≤ M := by
    simpa [Complex.norm_real] using norm_le_of_mem_spectrum_almostMathieuCLM htC
  exact abs_le.mp hle

private theorem continuous_inner_cfc_phase (α coupling : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun θ : ℝ =>
      (⟪unitSiteVec 0, cfc f (almostMathieuCLM α coupling θ) (unitSiteVec 0)⟫_ℂ).re :=
  Complex.continuous_re.comp
    (continuous_const.inner
      ((continuous_cfc_almostMathieuCLM_phase α coupling hf).clm_apply continuous_const))

/-- Averaged spectral positive linear functional `f ↦ ∫₀¹ Re ⟪δ₀, cfc f H_{α,λ,θ} δ₀⟫ dθ`. -/
private noncomputable def avgSpecFunctional (α coupling : ℝ) : C_c(ℝ, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun f =>
        ∫ θ in (0 : ℝ)..1,
          (⟪unitSiteVec 0,
            cfc (f : ℝ → ℝ) (almostMathieuCLM α coupling θ) (unitSiteVec 0)⟫_ℂ).re
      map_add' := fun f g => by
        have hpt : ∀ θ : ℝ,
            (⟪unitSiteVec 0,
              cfc (fun t => f t + g t) (almostMathieuCLM α coupling θ) (unitSiteVec 0)⟫_ℂ).re =
            (⟪unitSiteVec 0,
              cfc (f : ℝ → ℝ) (almostMathieuCLM α coupling θ) (unitSiteVec 0)⟫_ℂ).re +
            (⟪unitSiteVec 0,
              cfc (g : ℝ → ℝ) (almostMathieuCLM α coupling θ) (unitSiteVec 0)⟫_ℂ).re := fun θ => by
          have hadd := cfc_add (a := almostMathieuCLM α coupling θ) (f : ℝ → ℝ) (g : ℝ → ℝ)
            f.continuous.continuousOn g.continuous.continuousOn
          rw [hadd, add_apply, inner_add_right, Complex.add_re]
        change ∫ θ in (0 : ℝ)..1, (⟪unitSiteVec 0,
          cfc (fun t => f t + g t) (almostMathieuCLM α coupling θ) (unitSiteVec 0)⟫_ℂ).re = _
        simp_rw [hpt]
        exact intervalIntegral.integral_add
          ((continuous_inner_cfc_phase α coupling f.continuous).intervalIntegrable 0 1)
          ((continuous_inner_cfc_phase α coupling g.continuous).intervalIntegrable 0 1)
      map_smul' := fun c f => by
        have hpt : ∀ θ : ℝ,
            (⟪unitSiteVec 0,
              cfc (fun t => c * f t) (almostMathieuCLM α coupling θ) (unitSiteVec 0)⟫_ℂ).re =
            c * (⟪unitSiteVec 0,
              cfc (f : ℝ → ℝ) (almostMathieuCLM α coupling θ) (unitSiteVec 0)⟫_ℂ).re := fun θ => by
          have hsmul : cfc (fun t => c * f t) (almostMathieuCLM α coupling θ) =
              c • cfc (f : ℝ → ℝ) (almostMathieuCLM α coupling θ) :=
            cfc_smul c (f : ℝ → ℝ) (almostMathieuCLM α coupling θ) f.continuous.continuousOn
          rw [hsmul, smul_apply, real_smul_ellTwo, inner_smul_right,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        change ∫ θ in (0 : ℝ)..1, (⟪unitSiteVec 0,
          cfc (fun t => c * f t) (almostMathieuCLM α coupling θ) (unitSiteVec 0)⟫_ℂ).re = _
        simp_rw [hpt]
        rw [intervalIntegral.integral_const_mul, RingHom.id_apply, smul_eq_mul] }
    fun f hf =>
      intervalIntegral.integral_nonneg zero_le_one fun θ _ =>
        inner_cfc_nonneg (isSelfAdjoint_almostMathieuCLM α coupling θ) f.continuous hf

/-- Averaged spectral (IDS) measure `ν_{α, λ} := RealRMK.rieszMeasure (avgSpecFunctional α λ)`. -/
private noncomputable def avgSpecMeasure (α coupling : ℝ) : Measure ℝ :=
  RealRMK.rieszMeasure (avgSpecFunctional α coupling)

private instance regular_avgSpecMeasure (α coupling : ℝ) :
    (avgSpecMeasure α coupling).Regular :=
  RealRMK.regular_rieszMeasure (avgSpecFunctional α coupling)

private theorem integral_avgSpecMeasure_Cc (α coupling : ℝ) (f : C_c(ℝ, ℝ)) :
    ∫ t, f t ∂(avgSpecMeasure α coupling) =
      ∫ θ in (0 : ℝ)..1,
        (⟪unitSiteVec 0,
          cfc (f : ℝ → ℝ) (almostMathieuCLM α coupling θ) (unitSiteVec 0)⟫_ℂ).re :=
  RealRMK.integral_rieszMeasure (avgSpecFunctional α coupling) f

/-- `avgSpecMeasure α coupling` is supported on `[-(2 + 2|λ|), 2 + 2|λ|]` and is a probability
measure. -/
private theorem avgSpecMeasure_compl_Icc_eq_zero (α coupling : ℝ) :
    avgSpecMeasure α coupling (Set.Icc (-(2 + 2 * |coupling|)) (2 + 2 * |coupling|))ᶜ = 0 := by
  set M : ℝ := 2 + 2 * |coupling|
  have hopen : IsOpen (Set.Icc (-M) M)ᶜ := isClosed_Icc.isOpen_compl
  rw [hopen.measure_eq_iSup_isCompact (avgSpecMeasure α coupling)]
  refine ENNReal.iSup_eq_zero.mpr fun K => ENNReal.iSup_eq_zero.mpr fun hKU =>
    ENNReal.iSup_eq_zero.mpr fun hK => ?_
  obtain ⟨f, hfK, hfcpt, hftsupp, hf01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK hopen hKU
  let fc : C_c(ℝ, ℝ) := ⟨f, hasCompactSupport_def.mpr hfcpt⟩
  have hle : avgSpecMeasure α coupling K ≤ ENNReal.ofReal (avgSpecFunctional α coupling fc) :=
    RealRMK.rieszMeasure_le_of_eq_one (avgSpecFunctional α coupling) (fun x => (hf01 x).1) hK hfK
  have hzero : avgSpecFunctional α coupling fc = 0 := by
    change ∫ θ in (0 : ℝ)..1,
      (⟪unitSiteVec 0, cfc (fc : ℝ → ℝ) (almostMathieuCLM α coupling θ) (unitSiteVec 0)⟫_ℂ).re = 0
    have hpt : ∀ θ : ℝ, cfc (fc : ℝ → ℝ) (almostMathieuCLM α coupling θ) = 0 := fun θ => by
      rw [← cfc_zero ℝ (almostMathieuCLM α coupling θ)]
      refine cfc_congr fun t ht => ?_
      have htC : (t : ℂ) ∈ spectrum ℂ (almostMathieuCLM α coupling θ) := by
        simpa using (spectrum.algebraMap_mem_iff ℂ).mpr ht
      have hleM : |t| ≤ M := by
        simpa [Complex.norm_real] using norm_le_of_mem_spectrum_almostMathieuCLM htC
      have hnot : t ∉ tsupport (fc : ℝ → ℝ) := fun hmem => hftsupp hmem (abs_le.mp hleM)
      exact image_eq_zero_of_notMem_tsupport hnot
    simp_rw [hpt]
    simp
  rw [hzero, ENNReal.ofReal_zero] at hle
  exact le_antisymm hle zero_le

private theorem avgSpecMeasure_univ_eq_one (α coupling : ℝ) :
    avgSpecMeasure α coupling Set.univ = 1 := by
  set M : ℝ := 2 + 2 * |coupling|
  have hcompl0 := avgSpecMeasure_compl_Icc_eq_zero α coupling
  have huniv_eq : avgSpecMeasure α coupling Set.univ =
      avgSpecMeasure α coupling (Set.Icc (-M) M) := by
    have h1 := measure_add_measure_compl (μ := avgSpecMeasure α coupling) (s := Set.Icc (-M) M)
      measurableSet_Icc
    rw [hcompl0, add_zero] at h1
    exact h1.symm
  have hfin : avgSpecMeasure α coupling Set.univ < ⊤ := by
    rw [huniv_eq]; exact isCompact_Icc.measure_lt_top
  have : IsFiniteMeasure (avgSpecMeasure α coupling) := ⟨hfin⟩
  have hb_int : ∫ t, bumpCc M t ∂(avgSpecMeasure α coupling) = 1 := by
    rw [integral_avgSpecMeasure_Cc]
    have hpt : ∀ θ : ℝ,
        (⟪unitSiteVec 0,
          cfc (bumpCc M : ℝ → ℝ) (almostMathieuCLM α coupling θ) (unitSiteVec 0)⟫_ℂ).re = 1 := by
      intro θ
      have hcfc1 : cfc (bumpCc M : ℝ → ℝ) (almostMathieuCLM α coupling θ) = 1 := by
        rw [← cfc_one ℝ (almostMathieuCLM α coupling θ)
          (ha := isSelfAdjoint_almostMathieuCLM α coupling θ)]
        refine cfc_congr fun t ht => ?_
        have htC : (t : ℂ) ∈ spectrum ℂ (almostMathieuCLM α coupling θ) := by
          simpa using (spectrum.algebraMap_mem_iff ℂ).mpr ht
        have hleM : |t| ≤ M := by
          simpa [Complex.norm_real] using norm_le_of_mem_spectrum_almostMathieuCLM htC
        exact bumpCc_eq_one hleM
      rw [hcfc1, one_apply_eq_self, inner_self_eq_norm_sq_to_K, norm_unitSiteVec]
      simp
    simp_rw [hpt]
    simp
  have hae : (fun t => bumpCc M t) =ᵐ[avgSpecMeasure α coupling] fun _ => (1 : ℝ) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun t ht => ?_) hcompl0
    intro hIcc; exact ht (bumpCc_eq_one (abs_le.mpr hIcc))
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one, Measure.real] at hb_int
  exact (ENNReal.toReal_eq_one_iff _).mp hb_int

private instance isProbabilityMeasure_avgSpecMeasure (α coupling : ℝ) :
    IsProbabilityMeasure (avgSpecMeasure α coupling) :=
  ⟨avgSpecMeasure_univ_eq_one α coupling⟩

private theorem integral_avgSpecMeasure_continuous (α coupling : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) :
    ∫ t, f t ∂(avgSpecMeasure α coupling) =
      ∫ θ in (0 : ℝ)..1,
        (⟪unitSiteVec 0, cfc f (almostMathieuCLM α coupling θ) (unitSiteVec 0)⟫_ℂ).re := by
  set M : ℝ := 2 + 2 * |coupling|
  let fc : C_c(ℝ, ℝ) :=
    { toFun := fun t => f t * bumpCc M t
      continuous_toFun := hf.mul (bumpCc M).continuous
      hasCompactSupport' := (bumpCc M).hasCompactSupport.mul_left }
  have hae : (fun t => f t) =ᵐ[avgSpecMeasure α coupling] fun t => fc t := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun t ht => ?_) (avgSpecMeasure_compl_Icc_eq_zero α coupling)
    intro hIcc
    exact ht (show f t = f t * bumpCc M t by rw [bumpCc_eq_one (abs_le.mpr hIcc), mul_one])
  rw [integral_congr_ae hae, integral_avgSpecMeasure_Cc]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  congr 2
  refine congrArg (fun T : EllTwo →L[ℂ] EllTwo => T (unitSiteVec 0)) (cfc_congr fun t ht => ?_)
  have htC : (t : ℂ) ∈ spectrum ℂ (almostMathieuCLM α coupling θ) := by
    simpa using (spectrum.algebraMap_mem_iff ℂ).mpr ht
  have hleM : |t| ≤ M := by
    simpa [Complex.norm_real] using norm_le_of_mem_spectrum_almostMathieuCLM htC
  change f t * bumpCc M t = f t
  rw [bumpCc_eq_one hleM, mul_one]

/-- **Disintegration of the averaged spectral measure:** for every Borel set `B : Set ℝ`,
`θ ↦ specMeasure (H_{α, λ, θ}) B` is measurable and
`∫⁻ θ in Ioc 0 1, specMeasure (H_{α, λ, θ}) B = avgSpecMeasure α λ B`. -/
private theorem avgSpecMeasure_eq_lintegral_specMeasure (α coupling : ℝ) {B : Set ℝ}
    (hB : MeasurableSet B) :
    Measurable (fun θ : ℝ =>
        specMeasure (almostMathieuCLM α coupling θ)
          (isSelfAdjoint_almostMathieuCLM α coupling θ) B) ∧
      (∫⁻ θ in Set.Ioc (0 : ℝ) 1,
        specMeasure (almostMathieuCLM α coupling θ)
          (isSelfAdjoint_almostMathieuCLM α coupling θ) B) =
        avgSpecMeasure α coupling B := by
  let μ : ℝ → Measure ℝ := fun θ =>
    specMeasure (almostMathieuCLM α coupling θ) (isSelfAdjoint_almostMathieuCLM α coupling θ)
  let ν : Measure ℝ := avgSpecMeasure α coupling
  change Measurable (fun θ => μ θ B) ∧ (∫⁻ θ in Set.Ioc (0 : ℝ) 1, μ θ B) = ν B
  let C : Set (Set ℝ) := ⋃ (a : ℚ) (b : ℚ) (_ : a < b), {Set.Ioo (a : ℝ) (b : ℝ)}
  refine MeasurableSpace.induction_on_inter Real.borel_eq_generateFrom_Ioo_rat
    Real.isPiSystem_Ioo_rat ?_ ?_ ?_ ?_ B hB
  · exact ⟨by simp [measurable_const], by simp⟩
  · intro s hs
    simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hs
    rcases hs with ⟨a, b, hab, rfl⟩
    have habR : (a : ℝ) < (b : ℝ) := Rat.cast_lt.mpr hab
    let fn : ℕ → C_c(ℝ, ℝ) := fun n =>
      { toFun := fun t => min 1 (max 0 (((n : ℝ) + 1) * min (t - (a : ℝ)) ((b : ℝ) - t)))
        continuous_toFun := by fun_prop
        hasCompactSupport' := by
          refine HasCompactSupport.of_support_subset_isCompact
            (isCompact_Icc (a := (a : ℝ)) (b := (b : ℝ))) fun t ht => ?_
          rw [Function.mem_support] at ht
          have hpos : 0 < min (t - (a : ℝ)) ((b : ℝ) - t) := by
            by_contra hle; push Not at hle
            have hmul : ((n : ℝ) + 1) * min (t - (a : ℝ)) ((b : ℝ) - t) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
            exact ht (by simp [max_eq_left hmul])
          exact ⟨by linarith [(lt_min_iff.mp hpos).1], by linarith [(lt_min_iff.mp hpos).2]⟩ }
    have hfn_nn : ∀ n t, 0 ≤ fn n t := fun n t => le_min zero_le_one (le_max_left _ _)
    have hfn_mono : ∀ t, Monotone fun n => ENNReal.ofReal (fn n t) := fun t m n hmn => by
      refine ENNReal.ofReal_le_ofReal (min_le_min le_rfl ?_)
      rcases le_or_gt 0 (min (t - (a : ℝ)) ((b : ℝ) - t)) with h | h
      · exact max_le_max le_rfl
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hmn 1) h)
      · have h1 : ((m : ℝ) + 1) * min (t - (a : ℝ)) ((b : ℝ) - t) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) h.le
        have h2 : ((n : ℝ) + 1) * min (t - (a : ℝ)) ((b : ℝ) - t) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) h.le
        rw [max_eq_left h1, max_eq_left h2]
    have hfn_sup : ∀ t, (⨆ n : ℕ, ENNReal.ofReal (fn n t)) =
        (Set.Ioo (a : ℝ) (b : ℝ)).indicator (1 : ℝ → ℝ≥0∞) t := by
      intro t
      by_cases ht : t ∈ Set.Ioo (a : ℝ) (b : ℝ)
      · rw [Set.indicator_of_mem ht]
        refine le_antisymm (iSup_le fun n =>
          (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq ENNReal.ofReal_one) ?_
        have hmin_pos : 0 < min (t - (a : ℝ)) ((b : ℝ) - t) :=
          lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / min (t - (a : ℝ)) ((b : ℝ) - t))
        have hge1 : 1 ≤ ((N : ℝ) + 1) * min (t - (a : ℝ)) ((b : ℝ) - t) := by
          have := (div_lt_iff₀ hmin_pos).mp hN
          nlinarith
        have hval : fn N t = 1 := by
          change min 1 (max 0 (((N : ℝ) + 1) * min (t - (a : ℝ)) ((b : ℝ) - t))) = 1
          rw [max_eq_right (zero_le_one.trans hge1), min_eq_left hge1]
        exact le_iSup_of_le N (by rw [hval, ENNReal.ofReal_one]; rfl)
      · rw [Set.indicator_of_notMem ht]
        refine le_antisymm (iSup_le fun n => ?_) zero_le
        have hmin_le : min (t - (a : ℝ)) ((b : ℝ) - t) ≤ 0 := by
          by_contra hpos; push Not at hpos
          exact ht ⟨by linarith [(lt_min_iff.mp hpos).1], by linarith [(lt_min_iff.mp hpos).2]⟩
        have hmul : ((n : ℝ) + 1) * min (t - (a : ℝ)) ((b : ℝ) - t) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hmin_le
        have hval : fn n t = 0 := by
          change min 1 (max 0 (((n : ℝ) + 1) * min (t - (a : ℝ)) ((b : ℝ) - t))) = 0
          rw [max_eq_left hmul, min_eq_right zero_le_one]
        rw [hval, ENNReal.ofReal_zero]
    have hμ_eq : ∀ θ : ℝ, μ θ (Set.Ioo (a : ℝ) (b : ℝ)) =
        ⨆ n : ℕ, ENNReal.ofReal
          ((⟪unitSiteVec 0,
            cfc (fn n : ℝ → ℝ) (almostMathieuCLM α coupling θ) (unitSiteVec 0)⟫_ℂ).re) := by
      intro θ
      have hmct : (∫⁻ t, ⨆ n : ℕ, ENNReal.ofReal (fn n t) ∂(μ θ)) =
          ⨆ n : ℕ, ∫⁻ t, ENNReal.ofReal (fn n t) ∂(μ θ) :=
        lintegral_iSup (fun n => (ENNReal.continuous_ofReal.comp (fn n).continuous).measurable)
          fun m n hmn t => hfn_mono t hmn
      have hlhs : (∫⁻ t, ⨆ n : ℕ, ENNReal.ofReal (fn n t) ∂(μ θ)) =
          μ θ (Set.Ioo (a : ℝ) (b : ℝ)) := by
        simp_rw [hfn_sup]
        rw [lintegral_indicator_one measurableSet_Ioo]
      rw [← hlhs, hmct]
      refine iSup_congr fun n => ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (fn n).integrable
        (Filter.Eventually.of_forall (hfn_nn n)), integral_specMeasure_Cc]
    have hν_eq : ν (Set.Ioo (a : ℝ) (b : ℝ)) =
        ⨆ n : ℕ, ENNReal.ofReal (∫ θ in (0 : ℝ)..1,
          (⟪unitSiteVec 0,
            cfc (fn n : ℝ → ℝ) (almostMathieuCLM α coupling θ) (unitSiteVec 0)⟫_ℂ).re) := by
      have hmct : (∫⁻ t, ⨆ n : ℕ, ENNReal.ofReal (fn n t) ∂ν) =
          ⨆ n : ℕ, ∫⁻ t, ENNReal.ofReal (fn n t) ∂ν :=
        lintegral_iSup (fun n => (ENNReal.continuous_ofReal.comp (fn n).continuous).measurable)
          fun m n hmn t => hfn_mono t hmn
      have hlhs : (∫⁻ t, ⨆ n : ℕ, ENNReal.ofReal (fn n t) ∂ν) =
          ν (Set.Ioo (a : ℝ) (b : ℝ)) := by
        simp_rw [hfn_sup]
        rw [lintegral_indicator_one measurableSet_Ioo]
      rw [← hlhs, hmct]
      refine iSup_congr fun n => ?_
      rw [← ofReal_integral_eq_lintegral_ofReal (fn n).integrable
        (Filter.Eventually.of_forall (hfn_nn n)), integral_avgSpecMeasure_Cc]
    have hmeas_n : ∀ n : ℕ, Measurable fun θ : ℝ =>
        ENNReal.ofReal ((⟪unitSiteVec 0,
          cfc (fn n : ℝ → ℝ) (almostMathieuCLM α coupling θ) (unitSiteVec 0)⟫_ℂ).re) := fun n =>
      (ENNReal.continuous_ofReal.comp
        (continuous_inner_cfc_phase α coupling (fn n).continuous)).measurable
    have hmono_n : Monotone fun (n : ℕ) (θ : ℝ) =>
        ENNReal.ofReal ((⟪unitSiteVec 0,
          cfc (fn n : ℝ → ℝ) (almostMathieuCLM α coupling θ) (unitSiteVec 0)⟫_ℂ).re) := by
      intro m n hmn θ
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← integral_specMeasure_Cc (isSelfAdjoint_almostMathieuCLM α coupling θ),
        ← integral_specMeasure_Cc (isSelfAdjoint_almostMathieuCLM α coupling θ)]
      refine integral_mono (fn m).integrable (fn n).integrable fun t => ?_
      have := hfn_mono t hmn
      exact (ENNReal.ofReal_le_ofReal_iff (hfn_nn n t)).mp this
    refine ⟨?_, ?_⟩
    · have : (fun θ : ℝ => μ θ (Set.Ioo (a : ℝ) (b : ℝ))) =
          fun θ => ⨆ n : ℕ, ENNReal.ofReal ((⟪unitSiteVec 0,
            cfc (fn n : ℝ → ℝ) (almostMathieuCLM α coupling θ) (unitSiteVec 0)⟫_ℂ).re) :=
        funext hμ_eq
      rw [this]
      exact Measurable.iSup hmeas_n
    · simp_rw [hμ_eq]
      rw [lintegral_iSup hmeas_n hmono_n, hν_eq]
      refine iSup_congr fun n => ?_
      have hint_n : IntegrableOn (fun θ : ℝ => (⟪unitSiteVec 0,
            cfc (fn n : ℝ → ℝ) (almostMathieuCLM α coupling θ) (unitSiteVec 0)⟫_ℂ).re)
          (Set.Ioc 0 1) volume :=
        ((continuous_inner_cfc_phase α coupling (fn n).continuous).continuousOn.integrableOn_Icc)
          |>.mono_set Set.Ioc_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint_n
          (Filter.Eventually.of_forall fun θ =>
            inner_cfc_nonneg (isSelfAdjoint_almostMathieuCLM α coupling θ)
              (fn n).continuous (hfn_nn n)),
        intervalIntegral.integral_of_le zero_le_one]
  · intro s hs ⟨hmeas, hint⟩
    have hcompl_eq : ∀ θ : ℝ, μ θ sᶜ = 1 - μ θ s := fun θ => by
      rw [measure_compl hs (measure_ne_top (μ θ) s), measure_univ]
    refine ⟨?_, ?_⟩
    · simp_rw [hcompl_eq]
      exact measurable_const.sub hmeas
    · have hadd : (∫⁻ θ in Set.Ioc (0 : ℝ) 1, μ θ sᶜ) +
          (∫⁻ θ in Set.Ioc (0 : ℝ) 1, μ θ s) = 1 := by
        rw [← lintegral_add_left (by simp_rw [hcompl_eq]; exact measurable_const.sub hmeas)]
        have hsum1 : ∀ θ : ℝ, μ θ sᶜ + μ θ s = 1 := fun θ => by
          rw [add_comm, measure_add_measure_compl hs, measure_univ]
        simp_rw [hsum1, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
        norm_num
      have hadd_ν : ν sᶜ + ν s = 1 := by
        rw [add_comm, measure_add_measure_compl hs, measure_univ]
      rw [hint] at hadd
      exact (ENNReal.add_left_inj (measure_ne_top ν s)).mp (hadd.trans hadd_ν.symm)
  · intro f hdisj hf_meas ih
    have hμ_u : ∀ θ : ℝ, μ θ (⋃ n, f n) = ∑' n, μ θ (f n) := fun θ =>
      measure_iUnion hdisj hf_meas
    refine ⟨?_, ?_⟩
    · have htsum_eq : (fun θ : ℝ => μ θ (⋃ n, f n)) =
          fun θ => ⨆ N : ℕ, ∑ n ∈ Finset.range N, μ θ (f n) :=
        funext fun θ => (hμ_u θ).trans ENNReal.tsum_eq_iSup_nat
      rw [htsum_eq]
      exact Measurable.iSup fun N => Finset.measurable_sum _ fun n _ => (ih n).1
    · simp_rw [hμ_u]
      rw [lintegral_tsum fun n => (ih n).1.aemeasurable, measure_iUnion hdisj hf_meas]
      exact tsum_congr fun n => (ih n).2

/-- Every continuous function is integrable against `avgSpecMeasure α coupling` (since the
measure is a probability measure supported on `[-(2 + 2|λ|), 2 + 2|λ|]`). -/
private theorem integrable_of_continuous_avgSpecMeasure (α coupling : ℝ) {g : ℝ → ℝ}
    (hg : Continuous g) : Integrable g (avgSpecMeasure α coupling) := by
  set R : ℝ := 2 + 2 * |coupling|
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable B ?_
  rw [ae_iff]
  refine measure_mono_null (fun t ht => ?_) (avgSpecMeasure_compl_Icc_eq_zero α coupling)
  intro hmem; exact ht (hB t hmem)

/-- **Aubry Duality for the Averaged Spectral Measure:**
for every `α`, nonzero `coupling`, and Borel set `B : Set ℝ`,
`avgSpecMeasure α coupling B = avgSpecMeasure α coupling⁻¹ ((fun t => coupling * t) ⁻¹' B)`. -/
private theorem avgSpecMeasure_aubry_duality (α : ℝ) {coupling : ℝ} (hc : coupling ≠ 0)
    {B : Set ℝ} (hB : MeasurableSet B) :
    avgSpecMeasure α coupling B =
      avgSpecMeasure α coupling⁻¹ ((fun t : ℝ => coupling * t) ⁻¹' B) := by
  have hmul_meas : Measurable (fun t : ℝ => coupling * t) := by fun_prop
  have hmap_eq : avgSpecMeasure α coupling =
      (avgSpecMeasure α coupling⁻¹).map (fun t : ℝ => coupling * t) := by
    have : IsFiniteMeasure ((avgSpecMeasure α coupling⁻¹).map (fun t : ℝ => coupling * t)) :=
      Measure.isFiniteMeasure_map (avgSpecMeasure α coupling⁻¹) _
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
    have hf_aesm : AEStronglyMeasurable (fun x : ℝ => f x)
        ((avgSpecMeasure α coupling⁻¹).map (fun t : ℝ => coupling * t)) :=
      f.continuous.aestronglyMeasurable
    rw [integral_map hmul_meas.aemeasurable hf_aesm]
    -- Approximate `f` uniformly by polynomials on `[-M, M]` covering both supports!
    set M : ℝ := max (2 + 2 * |coupling|) ((2 + 2 * |coupling⁻¹|) * |coupling|) + 1
    -- First verify monomial moments match via `moment_aubry_duality`!
    have hmonom : ∀ n : ℕ,
        (∫ t, t ^ n ∂(avgSpecMeasure α coupling)) =
          ∫ t, (coupling * t) ^ n ∂(avgSpecMeasure α coupling⁻¹) := by
      intro n
      have hpow_cfc : ∀ (μ θ : ℝ),
          cfc (fun t : ℝ => t ^ n) (almostMathieuCLM α μ θ) =
            (almostMathieuCLM α μ θ) ^ n := fun μ θ =>
        cfc_pow_id (R := ℝ) (almostMathieuCLM α μ θ) n (isSelfAdjoint_almostMathieuCLM α μ θ)
      rw [integral_avgSpecMeasure_continuous α coupling (continuous_pow n)]
      simp_rw [hpow_cfc]
      have hmul_pow : (fun t : ℝ => (coupling * t) ^ n) =
          fun t : ℝ => coupling ^ n * t ^ n := by funext t; ring
      rw [hmul_pow, integral_const_mul,
        integral_avgSpecMeasure_continuous α coupling⁻¹ (continuous_pow n)]
      simp_rw [hpow_cfc]
      have hm := congrArg Complex.re (moment_aubry_duality α hc n)
      have hre_int : ∀ (μ : ℝ),
          (∫ θ in (0 : ℝ)..1,
            ⟪unitSiteVec 0, ((almostMathieuCLM α μ θ) ^ n) (unitSiteVec 0)⟫_ℂ).re =
          ∫ θ in (0 : ℝ)..1,
            (⟪unitSiteVec 0, ((almostMathieuCLM α μ θ) ^ n) (unitSiteVec 0)⟫_ℂ).re := fun μ => by
        have hc_int : Continuous fun θ : ℝ =>
            ⟪unitSiteVec 0, ((almostMathieuCLM α μ θ) ^ n) (unitSiteVec 0)⟫_ℂ :=
          continuous_const.inner
            (((continuous_almostMathieuCLM_phase α μ).pow n).clm_apply continuous_const)
        exact (Complex.reCLM.intervalIntegral_comp_comm (hc_int.intervalIntegrable 0 1)).symm
      rw [hre_int coupling, Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hre_int coupling⁻¹] at hm
      exact hm
    have hpoly : ∀ p : ℝ[X],
        (∫ t, p.eval t ∂(avgSpecMeasure α coupling)) =
          ∫ t, p.eval (coupling * t) ∂(avgSpecMeasure α coupling⁻¹) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q ihp ihq =>
        simp_rw [Polynomial.eval_add]
        have hp_c : Continuous fun t : ℝ => p.eval (coupling * t) := by
          exact p.continuous.comp (by fun_prop)
        have hq_c : Continuous fun t : ℝ => q.eval (coupling * t) := by
          exact q.continuous.comp (by fun_prop)
        rw [integral_add
          (integrable_of_continuous_avgSpecMeasure α coupling p.continuous)
          (integrable_of_continuous_avgSpecMeasure α coupling q.continuous),
          integral_add
          (integrable_of_continuous_avgSpecMeasure α coupling⁻¹ hp_c)
          (integrable_of_continuous_avgSpecMeasure α coupling⁻¹ hq_c),
          ihp, ihq]
      | monomial n a =>
        simp_rw [Polynomial.eval_monomial]
        rw [integral_const_mul, integral_const_mul, hmonom n]
    -- Conclude by Weierstrass approximation on `[-M, M]`.
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-M) M (f : ℝ → ℝ)
      f.continuous.continuousOn (ε / 2) (half_pos hε)
    have h1 : |∫ t, (p.eval t - f t) ∂(avgSpecMeasure α coupling)| ≤ ε / 2 := by
      have hae : ∀ᵐ t ∂(avgSpecMeasure α coupling), ‖p.eval t - f t‖ ≤ ε / 2 := by
        rw [ae_iff]
        refine measure_mono_null (fun t ht => ?_) (avgSpecMeasure_compl_Icc_eq_zero α coupling)
        intro hIcc
        have hM : t ∈ Set.Icc (-M) M := by
          have habs : |t| ≤ 2 + 2 * |coupling| := abs_le.mpr hIcc
          have hle : |t| ≤ M :=
            habs.trans (le_trans (le_max_left _ _) (le_add_of_nonneg_right zero_le_one))
          exact abs_le.mp hle
        exact ht (by simpa [Real.norm_eq_abs] using (hp t hM).le)
      have hle := MeasureTheory.norm_integral_le_of_norm_le_const hae
      simpa [Real.norm_eq_abs, Measure.real] using hle
    have h2 : |∫ t, (p.eval (coupling * t) - f (coupling * t)) ∂(avgSpecMeasure α coupling⁻¹)| ≤
        ε / 2 := by
      have hae : ∀ᵐ t ∂(avgSpecMeasure α coupling⁻¹),
          ‖p.eval (coupling * t) - f (coupling * t)‖ ≤ ε / 2 := by
        rw [ae_iff]
        refine measure_mono_null (fun t ht => ?_) (avgSpecMeasure_compl_Icc_eq_zero α coupling⁻¹)
        intro hIcc
        have hM : coupling * t ∈ Set.Icc (-M) M := by
          have habs : |t| ≤ 2 + 2 * |coupling⁻¹| := abs_le.mpr hIcc
          have hmul : |coupling * t| ≤ (2 + 2 * |coupling⁻¹|) * |coupling| := by
            rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)
          exact abs_le.mp
            (hmul.trans (le_trans (le_max_right _ _) (le_add_of_nonneg_right zero_le_one)))
        exact ht (by simpa [Real.norm_eq_abs] using (hp (coupling * t) hM).le)
      have hle := MeasureTheory.norm_integral_le_of_norm_le_const hae
      simpa [Real.norm_eq_abs, Measure.real] using hle
    have hf_cont : Continuous fun t : ℝ => f t := f.continuous
    have hp_c : Continuous fun t : ℝ => p.eval (coupling * t) := p.continuous.comp (by fun_prop)
    have hf_c : Continuous fun t : ℝ => f (coupling * t) := f.continuous.comp (by fun_prop)
    rw [integral_sub
      (integrable_of_continuous_avgSpecMeasure α coupling p.continuous)
      (integrable_of_continuous_avgSpecMeasure α coupling hf_cont)] at h1
    rw [integral_sub
      (integrable_of_continuous_avgSpecMeasure α coupling⁻¹ hp_c)
      (integrable_of_continuous_avgSpecMeasure α coupling⁻¹ hf_c)] at h2
    rw [Real.dist_eq, show (∫ t, f t ∂(avgSpecMeasure α coupling)) -
        (∫ t, f (coupling * t) ∂(avgSpecMeasure α coupling⁻¹)) =
        ((∫ t, p.eval (coupling * t) ∂(avgSpecMeasure α coupling⁻¹)) -
          (∫ t, f (coupling * t) ∂(avgSpecMeasure α coupling⁻¹))) -
        ((∫ t, p.eval t ∂(avgSpecMeasure α coupling)) -
          (∫ t, f t ∂(avgSpecMeasure α coupling))) by linear_combination hpoly p]
    exact (abs_sub _ _).trans (by rw [← add_halves ε]; exact add_le_add h2 h1)
  rw [hmap_eq, Measure.map_apply hmul_meas hB]

end SpectralMeasuresAndIDS

/-! ## Section 3: Poisson-Kernel Bounds from AJ09 Theorem 3.1 -/

section PoissonBoundsFromAJ31

/-- Exact Poisson representation of `Im G_{0,0}(E + i y, x)` via `specMeasure`. -/
private theorem greenDiag_im_eq_poisson_integral (α coupling x E : ℝ) {y : ℝ} (hy : 0 < y) :
    (greenDiag α coupling x ((E : ℂ) + (y : ℂ) * I)).im =
      ∫ t, y / ((t - E) ^ 2 + y ^ 2) ∂(specMeasure (almostMathieuCLM α coupling x)
        (isSelfAdjoint_almostMathieuCLM α coupling x)) := by
  set H := almostMathieuCLM α coupling x
  have hH : IsSelfAdjoint H := isSelfAdjoint_almostMathieuCLM α coupling x
  set z : ℂ := (E : ℂ) + (y : ℂ) * I
  have hz_im : z.im = y := by simp [z]
  have hz_ne : z.im ≠ 0 := by rw [hz_im]; exact hy.ne'
  let fRe : ℝ → ℝ := fun t => (t - E) / ((t - E) ^ 2 + y ^ 2)
  let fIm : ℝ → ℝ := fun t => y / ((t - E) ^ 2 + y ^ 2)
  have hden_pos : ∀ t : ℝ, 0 < (t - E) ^ 2 + y ^ 2 := fun t => by positivity
  have hfRe_cont : Continuous fRe :=
    (continuous_id.sub continuous_const).div
      (((continuous_id.sub continuous_const).pow 2).add continuous_const)
      fun t => (hden_pos t).ne'
  have hfIm_cont : Continuous fIm :=
    continuous_const.div
      (((continuous_id.sub continuous_const).pow 2).add continuous_const)
      fun t => (hden_pos t).ne'
  set R : EllTwo →L[ℂ] EllTwo := cfc fRe H + I • cfc fIm H
  -- Verify `(z • 1 - H) * (-R) = 1`, hence `resolvent H z = -R`.
  have hmul_id : (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - H) * (-R) = 1 := by
    have hH_sub : H - algebraMap ℝ (EllTwo →L[ℂ] EllTwo) E = cfc (fun t : ℝ => t - E) H := by
      rw [cfc_sub (fun t => t) (fun _ => E) H, cfc_id' ℝ H, cfc_const E H]
    have h1 : cfc (fun t : ℝ => t - E) H * cfc fRe H +
        (y : ℝ) • cfc fIm H = 1 := by
      rw [← cfc_mul (fun t => t - E) fRe H (by fun_prop) hfRe_cont.continuousOn,
        ← cfc_smul y fIm H hfIm_cont.continuousOn,
        ← cfc_add (a := H) _ _ (by fun_prop) (by fun_prop), ← cfc_one ℝ H (ha := hH)]
      refine cfc_congr fun t _ => ?_
      dsimp only [fRe, fIm]
      simp only [smul_eq_mul, Pi.one_apply]
      field_simp [(hden_pos t).ne']
    have h2 : cfc (fun t : ℝ => t - E) H * cfc fIm H -
        (y : ℝ) • cfc fRe H = 0 := by
      rw [← cfc_mul (fun t => t - E) fIm H (by fun_prop) hfIm_cont.continuousOn,
        ← cfc_smul y fRe H hfRe_cont.continuousOn,
        ← cfc_sub _ _ H (by fun_prop) (by fun_prop), ← cfc_zero ℝ H]
      refine cfc_congr fun t _ => ?_
      dsimp only [fRe, fIm]
      simp only [smul_eq_mul, Pi.zero_apply]
      field_simp [(hden_pos t).ne']; ring
    have halg_z : algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z =
        algebraMap ℝ (EllTwo →L[ℂ] EllTwo) E + (I * (y : ℂ)) • (1 : EllTwo →L[ℂ] EllTwo) := by
      ext u n
      simp only [z, add_apply, smul_apply, one_apply_eq_self, Algebra.algebraMap_eq_smul_one]
      change (((E : ℂ) + (y : ℂ) * I) • u) n = ((E : ℂ) • u) n + ((I * (y : ℂ)) • u) n
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring
    have hfactor : (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - H) * (-R) =
        (H - algebraMap ℝ (EllTwo →L[ℂ] EllTwo) E -
          (I * (y : ℂ)) • (1 : EllTwo →L[ℂ] EllTwo)) * (cfc fRe H + I • cfc fIm H) := by
      dsimp only [R]; rw [halg_z]
      refine ContinuousLinearMap.ext fun u => ?_
      change (algebraMap ℝ (EllTwo →L[ℂ] EllTwo) E + (I * (y : ℂ)) • 1 - H)
          (-(cfc fRe H + I • cfc fIm H) u) =
        (H - algebraMap ℝ (EllTwo →L[ℂ] EllTwo) E - (I * (y : ℂ)) • 1)
          ((cfc fRe H + I • cfc fIm H) u)
      rw [map_neg, sub_apply, sub_apply, sub_apply, add_apply]
      abel
    rw [hfactor, hH_sub]
    have h2' : I • (cfc (fun t : ℝ => t - E) H * cfc fIm H - (y : ℝ) • cfc fRe H) = 0 := by
      rw [h2]
      exact ContinuousLinearMap.ext fun u => by simp [smul_apply]
    have hcomb : (cfc (fun t : ℝ => t - E) H - (I * (y : ℂ)) • (1 : EllTwo →L[ℂ] EllTwo)) *
          (cfc fRe H + I • cfc fIm H) =
        (cfc (fun t : ℝ => t - E) H * cfc fRe H + (y : ℝ) • cfc fIm H) +
          I • (cfc (fun t : ℝ => t - E) H * cfc fIm H - (y : ℝ) • cfc fRe H) := by
      refine ContinuousLinearMap.ext fun u => ?_
      change (cfc (fun t : ℝ => t - E) H - (I * (y : ℂ)) • (1 : EllTwo →L[ℂ] EllTwo))
          ((cfc fRe H + I • cfc fIm H) u) = _
      simp only [sub_apply, add_apply, smul_apply, one_apply_eq_self, map_add, map_smul,
        real_smul_ellTwo, mul_apply_eq_comp, smul_sub, smul_smul]
      have hIy1 : I * (I * (y : ℂ)) = -(y : ℂ) := by rw [← mul_assoc, Complex.I_mul_I]; ring
      rw [hIy1, neg_smul, sub_neg_eq_add]
      abel
    rw [hcomb, h1, h2', add_zero]
  have hres_eq : resolvent H z = -R := by
    have hmem := mem_resolventSet_of_im_ne_zero α coupling x hz_ne
    have hleft : resolvent H z * (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - H) = 1 := by
      rw [resolvent, Ring.inverse_of_isUnit hmem]
      exact hmem.unit.inv_mul
    calc resolvent H z = resolvent H z * 1 := (mul_one _).symm
      _ = resolvent H z * ((algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - H) * (-R)) := by rw [hmul_id]
      _ = (resolvent H z * (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - H)) * (-R) :=
            (mul_assoc _ _ _).symm
      _ = -R := by rw [hleft, one_mul]
  have hg_eq : greenDiag α coupling x z = ⟪unitSiteVec 0, R (unitSiteVec 0)⟫_ℂ := by
    unfold greenDiag resolventVec
    rw [hres_eq, neg_apply, lp.coeFn_neg, Pi.neg_apply, neg_neg, inner_unitSiteVec_eq]
  rw [hg_eq]
  dsimp only [R]
  rw [add_apply, smul_apply, inner_add_right,
    inner_smul_right, Complex.add_im, inner_cfc_selfAdjoint_im_zero hH fRe, zero_add,
    Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    integral_specMeasure_continuous hH hfIm_cont]

/-- Averaged Poisson kernel identity:
`∫ x in 0..1, Im G_{0,0}(E + i y, x) = ∫ t, y / ((t - E)^2 + y^2) ∂(avgSpecMeasure α λ)`. -/
private theorem avg_greenDiag_im_eq_poisson_integral (α coupling E : ℝ) {y : ℝ} (hy : 0 < y) :
    (∫ x in (0 : ℝ)..1, (greenDiag α coupling x ((E : ℂ) + (y : ℂ) * I)).im) =
      ∫ t, y / ((t - E) ^ 2 + y ^ 2) ∂(avgSpecMeasure α coupling) := by
  let fIm : ℝ → ℝ := fun t => y / ((t - E) ^ 2 + y ^ 2)
  have hfIm_cont : Continuous fIm :=
    continuous_const.div
      (((continuous_id.sub continuous_const).pow 2).add continuous_const)
      fun t => by positivity
  rw [integral_avgSpecMeasure_continuous α coupling hfIm_cont]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [greenDiag_im_eq_poisson_integral α coupling x E hy,
    integral_specMeasure_continuous (isSelfAdjoint_almostMathieuCLM α coupling x) hfIm_cont]

/-- Elementary Poisson convolution identity: for any continuous compactly supported `f : ℝ → ℝ`
with `tsupport f ⊆ Ioo E₁ E₂`, as `y → 0⁺`,
`∫ E in E₁..E₂, f E * (y / ((t - E)^2 + y^2)) → π * f t` uniformly bounded by `π * sup |f|`. -/
private theorem tendsto_poisson_conv_Icc {E₁ E₂ : ℝ} (hE12 : E₁ < E₂) (f : C_c(ℝ, ℝ))
    (hsupp : tsupport (f : ℝ → ℝ) ⊆ Set.Ioo E₁ E₂) (t : ℝ) :
    Tendsto (fun y : ℝ => ∫ E in E₁..E₂, f E * (y / ((t - E) ^ 2 + y ^ 2)))
      (𝓝[>] 0) (𝓝 (Real.pi * f t)) := by
  -- Antiderivative of `y / ((t - E)^2 + y^2)` wrt `E` is `arctan ((E - t) / y)`.
  have hkern_int : ∀ {u v y : ℝ}, 0 < y →
      (∫ E in u..v, y / ((t - E) ^ 2 + y ^ 2)) =
        Real.arctan ((v - t) / y) - Real.arctan ((u - t) / y) := by
    intro u v y hy
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun E => Real.arctan ((E - t) / y))
      (fun E _ => ?_)
      ((continuous_const.div
        (((continuous_const.sub continuous_id).pow 2).add continuous_const)
        fun E => (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hy 2)).ne').intervalIntegrable
        u v)
    have h1 : HasDerivAt (fun E => (E - t) / y) (1 / y) E := by
      simpa using ((hasDerivAt_id E).sub_const t).div_const y
    have h2 := h1.arctan
    convert h2 using 1
    field_simp [hy.ne']
    ring
  -- Bound `|f| ≤ M_f` globally.
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := E₁) (b := E₂)).exists_bound_of_continuousOn
    f.continuous.continuousOn
  set M_f : ℝ := max M₀ 1
  have hMf_pos : 0 < M_f := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hf_bd : ∀ E : ℝ, |f E| ≤ M_f := fun E => by
    by_cases hmem : E ∈ Set.Icc E₁ E₂
    · have hE : |f E| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ E hmem
      exact hE.trans (le_max_left _ _)
    · have hnot : E ∉ tsupport (f : ℝ → ℝ) := fun h => hmem (Set.Ioo_subset_Icc_self (hsupp h))
      rw [image_eq_zero_of_notMem_tsupport hnot, abs_zero]
      exact hMf_pos.le
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hcont_t⟩ := Metric.continuousAt_iff.mp f.continuous.continuousAt
    (ε / (4 * Real.pi)) (by positivity)
  by_cases ht_in : t ∈ Set.Ioo E₁ E₂
  · set δ : ℝ := min (δ₀ / 2) (min (t - E₁) (E₂ - t))
    have hδ_pos : 0 < δ :=
      lt_min (half_pos hδ₀) (lt_min (sub_pos.mpr ht_in.1) (sub_pos.mpr ht_in.2))
    have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)
    have ht_lo : E₁ ≤ t - δ := by
      have h : δ ≤ t - E₁ := (min_le_right (δ₀ / 2) _).trans (min_le_left (t - E₁) (E₂ - t))
      linarith
    have ht_hi : t + δ ≤ E₂ := by
      have h : δ ≤ E₂ - t := (min_le_right (δ₀ / 2) _).trans (min_le_right (t - E₁) (E₂ - t))
      linarith
    set η : ℝ := min 1 (δ * ε / (16 * M_f + 4 * Real.pi + 1))
    refine ⟨η, by positivity, fun y hy_pos hy_dist => ?_⟩
    have hy0 : 0 < y := hy_pos
    have hy_lt : y < η := by
      have : |y| < η := by simpa [Real.dist_eq] using hy_dist
      rwa [abs_of_pos hy0] at this
    have hcont_K : Continuous fun E : ℝ => y / ((t - E) ^ 2 + y ^ 2) :=
      continuous_const.div (((continuous_const.sub continuous_id).pow 2).add continuous_const)
        fun _ => (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hy0 2)).ne'
    have hsplit : (∫ E in E₁..E₂, f E * (y / ((t - E) ^ 2 + y ^ 2))) =
        f t * (∫ E in E₁..E₂, y / ((t - E) ^ 2 + y ^ 2)) +
          ∫ E in E₁..E₂, (f E - f t) * (y / ((t - E) ^ 2 + y ^ 2)) := by
      have hconst := intervalIntegral.integral_const_mul (μ := volume) (f t)
        (fun E : ℝ => y / ((t - E) ^ 2 + y ^ 2)) (a := E₁) (b := E₂)
      have hadd := intervalIntegral.integral_add (μ := volume) (a := E₁) (b := E₂)
        (f := fun E : ℝ => f t * (y / ((t - E) ^ 2 + y ^ 2)))
        (g := fun E : ℝ => (f E - f t) * (y / ((t - E) ^ 2 + y ^ 2)))
        ((continuous_const.mul hcont_K).intervalIntegrable E₁ E₂)
        (((f.continuous.sub continuous_const).mul hcont_K).intervalIntegrable E₁ E₂)
      rw [← hconst, ← hadd]
      exact intervalIntegral.integral_congr fun E _ => by ring
    rw [Real.dist_eq, hsplit, hkern_int hy0]
    have harctan_tail : ∀ u : ℝ, 0 < u → Real.pi / 2 - Real.arctan u ≤ 1 / u := fun u hu => by
      rw [← Real.arctan_inv_of_pos hu, one_div]
      exact Real.arctan_le_self (inv_nonneg.mpr hu.le)
    have hK_diff : |Real.pi - (Real.arctan ((E₂ - t) / y) - Real.arctan ((E₁ - t) / y))| ≤
        2 * y / δ := by
      have hpos2 : 0 < (E₂ - t) / y := div_pos (sub_pos.mpr ht_in.2) hy0
      have hpos1 : 0 < (t - E₁) / y := div_pos (sub_pos.mpr ht_in.1) hy0
      have hneg1 : Real.arctan ((E₁ - t) / y) = -Real.arctan ((t - E₁) / y) := by
        rw [show (E₁ - t) / y = -((t - E₁) / y) by ring, Real.arctan_neg]
      rw [hneg1, sub_neg_eq_add]
      have hnn : 0 ≤ Real.pi - (Real.arctan ((E₂ - t) / y) + Real.arctan ((t - E₁) / y)) := by
        linarith [Real.arctan_lt_pi_div_two ((E₂ - t) / y),
          Real.arctan_lt_pi_div_two ((t - E₁) / y)]
      rw [abs_of_nonneg hnn]
      have hb1 := harctan_tail ((E₂ - t) / y) hpos2
      have hb2 := harctan_tail ((t - E₁) / y) hpos1
      have h1 : 1 / ((E₂ - t) / y) ≤ y / δ := by
        rw [one_div_div]; exact div_le_div_of_nonneg_left hy0.le hδ_pos (by linarith)
      have h2 : 1 / ((t - E₁) / y) ≤ y / δ := by
        rw [one_div_div]; exact div_le_div_of_nonneg_left hy0.le hδ_pos (by linarith)
      have hsum : y / δ + y / δ = 2 * y / δ := by ring
      linarith
    have hint_diff : ∀ a b : ℝ,
        IntervalIntegrable (fun E => (f E - f t) * (y / ((t - E) ^ 2 + y ^ 2))) volume a b :=
      fun a b => ((f.continuous.sub continuous_const).mul hcont_K).intervalIntegrable a b
    have hsplit3 : (∫ E in E₁..E₂, (f E - f t) * (y / ((t - E) ^ 2 + y ^ 2))) =
        (∫ E in E₁..(t - δ), (f E - f t) * (y / ((t - E) ^ 2 + y ^ 2))) +
        (∫ E in (t - δ)..(t + δ), (f E - f t) * (y / ((t - E) ^ 2 + y ^ 2))) +
        (∫ E in (t + δ)..E₂, (f E - f t) * (y / ((t - E) ^ 2 + y ^ 2))) := by
      symm
      rw [intervalIntegral.integral_add_adjacent_intervals (hint_diff E₁ (t - δ))
            (hint_diff (t - δ) (t + δ)),
        intervalIntegral.integral_add_adjacent_intervals (hint_diff E₁ (t + δ))
            (hint_diff (t + δ) E₂)]
    have hmid : |∫ E in (t - δ)..(t + δ), (f E - f t) * (y / ((t - E) ^ 2 + y ^ 2))| ≤ ε / 4 := by
      calc |∫ E in (t - δ)..(t + δ), (f E - f t) * (y / ((t - E) ^ 2 + y ^ 2))|
          ≤ ∫ E in (t - δ)..(t + δ), |(f E - f t) * (y / ((t - E) ^ 2 + y ^ 2))| :=
            intervalIntegral.abs_integral_le_integral_abs (by linarith)
        _ ≤ ∫ E in (t - δ)..(t + δ), (ε / (4 * Real.pi)) * (y / ((t - E) ^ 2 + y ^ 2)) := by
            refine intervalIntegral.integral_mono_on (by linarith)
              (((f.continuous.sub continuous_const).mul hcont_K).abs.intervalIntegrable _ _)
              ((continuous_const.mul hcont_K).intervalIntegrable _ _) fun E hE => ?_
            rw [abs_mul, abs_of_pos (div_pos hy0 (by positivity))]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hEd : dist E t < δ₀ := by
              rw [Real.dist_eq, abs_lt]
              exact ⟨by linarith [hE.1], by linarith [hE.2]⟩
            simpa [Real.dist_eq] using (hcont_t hEd).le
        _ = (ε / (4 * Real.pi)) * (Real.arctan (δ / y) - Real.arctan (-δ / y)) := by
            rw [intervalIntegral.integral_const_mul, hkern_int hy0]
            congr 1; congr 1 <;> ring_nf
        _ ≤ (ε / (4 * Real.pi)) * Real.pi := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [Real.arctan_lt_pi_div_two (δ / y), Real.neg_pi_div_two_lt_arctan (-δ / y)]
        _ = ε / 4 := by field_simp [Real.pi_ne_zero]
    have hleft : |∫ E in E₁..(t - δ), (f E - f t) * (y / ((t - E) ^ 2 + y ^ 2))| ≤
        2 * M_f * (y / δ) := by
      calc |∫ E in E₁..(t - δ), (f E - f t) * (y / ((t - E) ^ 2 + y ^ 2))|
          ≤ ∫ E in E₁..(t - δ), |(f E - f t) * (y / ((t - E) ^ 2 + y ^ 2))| :=
            intervalIntegral.abs_integral_le_integral_abs ht_lo
        _ ≤ ∫ E in E₁..(t - δ), (2 * M_f) * (y / ((t - E) ^ 2 + y ^ 2)) := by
            refine intervalIntegral.integral_mono_on ht_lo
              (((f.continuous.sub continuous_const).mul hcont_K).abs.intervalIntegrable _ _)
              ((continuous_const.mul hcont_K).intervalIntegrable _ _) fun E _ => ?_
            rw [abs_mul, abs_of_pos (div_pos hy0 (by positivity))]
            exact mul_le_mul_of_nonneg_right
              ((abs_sub _ _).trans (by linarith [hf_bd E, hf_bd t])) (by positivity)
        _ = 2 * M_f * (Real.arctan (-δ / y) - Real.arctan ((E₁ - t) / y)) := by
            rw [intervalIntegral.integral_const_mul, hkern_int hy0]
            congr 1; congr 1; ring_nf
        _ ≤ 2 * M_f * (y / δ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h1 : Real.arctan (-δ / y) = -Real.arctan (δ / y) := by
              rw [neg_div, Real.arctan_neg]
            have h2 := harctan_tail (δ / y) (div_pos hδ_pos hy0)
            rw [one_div_div] at h2
            linarith [Real.neg_pi_div_two_lt_arctan ((E₁ - t) / y)]
    have hright : |∫ E in (t + δ)..E₂, (f E - f t) * (y / ((t - E) ^ 2 + y ^ 2))| ≤
        2 * M_f * (y / δ) := by
      calc |∫ E in (t + δ)..E₂, (f E - f t) * (y / ((t - E) ^ 2 + y ^ 2))|
          ≤ ∫ E in (t + δ)..E₂, |(f E - f t) * (y / ((t - E) ^ 2 + y ^ 2))| :=
            intervalIntegral.abs_integral_le_integral_abs ht_hi
        _ ≤ ∫ E in (t + δ)..E₂, (2 * M_f) * (y / ((t - E) ^ 2 + y ^ 2)) := by
            refine intervalIntegral.integral_mono_on ht_hi
              (((f.continuous.sub continuous_const).mul hcont_K).abs.intervalIntegrable _ _)
              ((continuous_const.mul hcont_K).intervalIntegrable _ _) fun E _ => ?_
            rw [abs_mul, abs_of_pos (div_pos hy0 (by positivity))]
            exact mul_le_mul_of_nonneg_right
              ((abs_sub _ _).trans (by linarith [hf_bd E, hf_bd t])) (by positivity)
        _ = 2 * M_f * (Real.arctan ((E₂ - t) / y) - Real.arctan (δ / y)) := by
            rw [intervalIntegral.integral_const_mul, hkern_int hy0]
            congr 1; congr 1; ring_nf
        _ ≤ 2 * M_f * (y / δ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h2 := harctan_tail (δ / y) (div_pos hδ_pos hy0)
            rw [one_div_div] at h2
            linarith [Real.arctan_lt_pi_div_two ((E₂ - t) / y)]
    have hyδ_lt : 6 * M_f * (y / δ) < ε / 2 := by
      have hy_bd : y < δ * ε / (16 * M_f + 4 * Real.pi + 1) :=
        lt_of_lt_of_le hy_lt (min_le_right _ _)
      have h1 : y / δ < ε / (16 * M_f + 4 * Real.pi + 1) := by
        rw [div_lt_iff₀ hδ_pos]; linarith [show ε / (16 * M_f + 4 * Real.pi + 1) * δ =
          δ * ε / (16 * M_f + 4 * Real.pi + 1) by ring]
      have h2 : 6 * M_f * (ε / (16 * M_f + 4 * Real.pi + 1)) < ε / 2 := by
        rw [show 6 * M_f * (ε / (16 * M_f + 4 * Real.pi + 1)) =
            (6 * M_f * ε) / (16 * M_f + 4 * Real.pi + 1) by ring,
          div_lt_div_iff₀ (by positivity) two_pos]
        nlinarith [Real.pi_pos]
      exact (mul_lt_mul_of_pos_left h1 (by positivity)).trans h2
    have hterm1 : |f t * (Real.arctan ((E₂ - t) / y) - Real.arctan ((E₁ - t) / y)) -
        Real.pi * f t| ≤ 2 * M_f * (y / δ) := by
      rw [show f t * (Real.arctan ((E₂ - t) / y) - Real.arctan ((E₁ - t) / y)) - Real.pi * f t =
          -(f t * (Real.pi - (Real.arctan ((E₂ - t) / y) - Real.arctan ((E₁ - t) / y)))) by ring,
        abs_neg, abs_mul]
      calc |f t| * |Real.pi - (Real.arctan ((E₂ - t) / y) - Real.arctan ((E₁ - t) / y))|
          ≤ M_f * (2 * y / δ) := mul_le_mul (hf_bd t) hK_diff (abs_nonneg _) hMf_pos.le
        _ = 2 * M_f * (y / δ) := by ring
    have htri : |f t * (Real.arctan ((E₂ - t) / y) - Real.arctan ((E₁ - t) / y)) +
        (∫ E in E₁..E₂, (f E - f t) * (y / ((t - E) ^ 2 + y ^ 2))) - Real.pi * f t| ≤
        |f t * (Real.arctan ((E₂ - t) / y) - Real.arctan ((E₁ - t) / y)) - Real.pi * f t| +
        |∫ E in E₁..E₂, (f E - f t) * (y / ((t - E) ^ 2 + y ^ 2))| := by
      rw [show f t * (Real.arctan ((E₂ - t) / y) - Real.arctan ((E₁ - t) / y)) +
          (∫ E in E₁..E₂, (f E - f t) * (y / ((t - E) ^ 2 + y ^ 2))) - Real.pi * f t =
          (f t * (Real.arctan ((E₂ - t) / y) - Real.arctan ((E₁ - t) / y)) - Real.pi * f t) +
          (∫ E in E₁..E₂, (f E - f t) * (y / ((t - E) ^ 2 + y ^ 2))) by ring]
      exact abs_add_le _ _
    have hdiff_bd : |∫ E in E₁..E₂, (f E - f t) * (y / ((t - E) ^ 2 + y ^ 2))| ≤
        ε / 4 + 4 * M_f * (y / δ) := by
      rw [hsplit3]
      have ha1 := abs_add_le
        ((∫ E in E₁..(t - δ), (f E - f t) * (y / ((t - E) ^ 2 + y ^ 2))) +
          (∫ E in (t - δ)..(t + δ), (f E - f t) * (y / ((t - E) ^ 2 + y ^ 2))))
        (∫ E in (t + δ)..E₂, (f E - f t) * (y / ((t - E) ^ 2 + y ^ 2)))
      have ha2 := abs_add_le
        (∫ E in E₁..(t - δ), (f E - f t) * (y / ((t - E) ^ 2 + y ^ 2)))
        (∫ E in (t - δ)..(t + δ), (f E - f t) * (y / ((t - E) ^ 2 + y ^ 2)))
      linarith
    linarith
  · -- Case 2: `t ∉ Ioo E₁ E₂`, so `t ∉ tsupport f`, hence `f t = 0` and `f = 0` near `t`!
    have ht_not_supp : t ∉ tsupport (f : ℝ → ℝ) := fun h => ht_in (hsupp h)
    have hft0 : f t = 0 := image_eq_zero_of_notMem_tsupport ht_not_supp
    have hopen : IsOpen (tsupport (f : ℝ → ℝ))ᶜ := (isClosed_tsupport _).isOpen_compl
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen t ht_not_supp
    set η : ℝ := min 1 (δ ^ 2 * ε / (2 * M_f * (E₂ - E₁) + 1))
    refine ⟨η, by positivity, fun y hy_pos hy_dist => ?_⟩
    have hy0 : 0 < y := hy_pos
    have hy_lt : y < η := by
      have : |y| < η := by simpa [Real.dist_eq] using hy_dist
      rwa [abs_of_pos hy0] at this
    rw [Real.dist_eq, hft0, mul_zero, sub_zero]
    have hle : |∫ E in E₁..E₂, f E * (y / ((t - E) ^ 2 + y ^ 2))| ≤
        (M_f * (y / δ ^ 2)) * (E₂ - E₁) := by
      have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := E₁) (b := E₂)
        (C := M_f * (y / δ ^ 2))
        (f := fun E : ℝ => f E * (y / ((t - E) ^ 2 + y ^ 2))) fun E _ => ?_
      · simpa [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hE12)] using hbound
      · by_cases hEd : |E - t| < δ
        · have hmem : E ∈ Metric.ball t δ := by simpa [Metric.mem_ball, Real.dist_eq] using hEd
          have h0 : f E = 0 := image_eq_zero_of_notMem_tsupport (hball hmem)
          rw [h0, zero_mul, norm_zero]; positivity
        · push Not at hEd
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos hy0 (by positivity))]
          refine mul_le_mul (hf_bd E) ?_ (by positivity) hMf_pos.le
          refine div_le_div_of_nonneg_left hy0.le (by positivity) ?_
          have hsq : δ ^ 2 ≤ (t - E) ^ 2 := by
            have : δ ≤ |t - E| := by rwa [abs_sub_comm] at hEd
            nlinarith [sq_abs (t - E)]
          linarith [sq_nonneg y]
    have hy_bd : y < δ ^ 2 * ε / (2 * M_f * (E₂ - E₁) + 1) :=
      lt_of_lt_of_le hy_lt (min_le_right _ _)
    have hlt : M_f * (y / δ ^ 2) * (E₂ - E₁) < ε := by
      have h1 : y / δ ^ 2 < ε / (2 * M_f * (E₂ - E₁) + 1) := by
        rw [div_lt_iff₀ (by positivity)]
        linarith [show ε / (2 * M_f * (E₂ - E₁) + 1) * δ ^ 2 =
          δ ^ 2 * ε / (2 * M_f * (E₂ - E₁) + 1) by ring]
      have h2 : M_f * (ε / (2 * M_f * (E₂ - E₁) + 1)) * (E₂ - E₁) < ε := by
        rw [show M_f * (ε / (2 * M_f * (E₂ - E₁) + 1)) * (E₂ - E₁) =
            (M_f * (E₂ - E₁) * ε) / (2 * M_f * (E₂ - E₁) + 1) by ring,
          div_lt_iff₀ (by positivity)]
        have hpos : 0 < M_f * (E₂ - E₁) := mul_pos hMf_pos (sub_pos.mpr hE12)
        nlinarith [hpos, hε]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h1 hMf_pos)
        (sub_pos.mpr hE12)) h2.le
    exact lt_of_le_of_lt hle hlt

/-- **AJ09 Theorem 3.1 ⇒ Uniform Poisson Bounds and Absolute Continuity of `avgSpecMeasure`:**
whenever `lyapunovExponent α coupling E = 0` on `(a, b)` and `a < E₀ < b`, there exists `r₁ > 0`
and `C₁ > 0` such that for any `E₁ < E₂` in `(E₀ - r₁, E₀ + r₁)`:
1. `0 < avgSpecMeasure α coupling (Set.Ioo E₁ E₂)`, and
2. `avgSpecMeasure α coupling B ≤ ENNReal.ofReal (C₁ / Real.pi) * volume B` for EVERY set
   `B ⊆ Set.Ioo E₁ E₂`! -/
private theorem avgSpecMeasure_pos_and_le_volume_of_lyapunov_zero (α coupling : ℝ) {a b E₀ : ℝ}
    (ha : a < E₀) (hb : E₀ < b)
    (hL0 : ∀ E ∈ Set.Ioo a b, lyapunovExponent α coupling E = 0) :
    ∃ r₁ > 0, ∃ C₁ > 0,
      ∀ {E₁ E₂ : ℝ}, E₀ - r₁ < E₁ → E₁ < E₂ → E₂ < E₀ + r₁ →
        0 < avgSpecMeasure α coupling (Set.Ioo E₁ E₂) ∧
        ∀ B : Set ℝ, B ⊆ Set.Ioo E₁ E₂ →
          avgSpecMeasure α coupling B ≤ ENNReal.ofReal (C₁ / Real.pi) * volume B := by
  obtain ⟨r₀, δ, M_w, hr₀, hδ, _, _, hMw_cont, _, hMw_pos, hMw_im_pos, _, hMw_refl, _⟩ :=
    aj09_theorem_3_1 α coupling ha hb hL0
  -- Define `D(z, x) := -M_w z x - M_w z (-x) + V(x, 0) - z` on `ball E₀ r₀ × [0, 1]`.
  -- For `z = E ∈ (E₀ - r₀, E₀ + r₀)` and `x ∈ [0, 1]`, `D(E, x) = -2 i Im(M_w E (-x)) ≠ 0`!
  let D : ℂ → ℝ → ℂ := fun z x =>
    -M_w z (x : ℂ) - M_w z ((-x : ℝ) : ℂ) + (almostMathieuPotential α coupling x 0 : ℂ) - z
  have hD_cont : ContinuousOn (fun p : ℂ × ℝ => D p.1 p.2)
      (Metric.ball (E₀ : ℂ) r₀ ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hc1 : ContinuousOn (fun p : ℂ × ℝ => M_w p.1 (p.2 : ℂ))
        (Metric.ball (E₀ : ℂ) r₀ ×ˢ Set.Icc (0 : ℝ) 1) :=
      hMw_cont.comp
        (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)).continuousOn
        fun p hp => ⟨hp.1, by simp [hδ]⟩
    have hc2 : ContinuousOn (fun p : ℂ × ℝ => M_w p.1 ((-p.2 : ℝ) : ℂ))
        (Metric.ball (E₀ : ℂ) r₀ ×ˢ Set.Icc (0 : ℝ) 1) :=
      hMw_cont.comp
        (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd.neg)).continuousOn
        fun p hp => ⟨hp.1, by simp [hδ]⟩
    have hcV : Continuous fun p : ℂ × ℝ => (almostMathieuPotential α coupling p.2 0 : ℂ) := by
      simp only [almostMathieuPotential]; fun_prop
    exact ((hc1.neg.sub hc2).add hcV.continuousOn).sub continuous_fst.continuousOn
  have hD_real : ∀ E ∈ Set.Ioo (E₀ - r₀) (E₀ + r₀), ∀ x : ℝ,
      D (E : ℂ) x = -2 * I * ((M_w (E : ℂ) ((-x : ℝ) : ℂ)).im : ℂ) := by
    intro E hE x
    dsimp only [D]
    rw [hMw_refl E hE x]
    have hconj_sub : starRingEnd ℂ (M_w (E : ℂ) ((-x : ℝ) : ℂ)) - M_w (E : ℂ) ((-x : ℝ) : ℂ) =
        -2 * I * ((M_w (E : ℂ) ((-x : ℝ) : ℂ)).im : ℂ) := by
      apply Complex.ext
      · simp
      · simp; ring
    linear_combination hconj_sub
  -- On compact `[E₀ - r₀ / 2, E₀ + r₀ / 2] × [0, 1]`, `D(E, x) ≠ 0` and `(D(E, x)⁻¹).im > 0`.
  set r₁ : ℝ := r₀ / 2
  have hr₁ : 0 < r₁ := half_pos hr₀
  let K_real : Set (ℂ × ℝ) :=
    ((fun E : ℝ => (E : ℂ)) '' Set.Icc (E₀ - r₁) (E₀ + r₁)) ×ˢ Set.Icc (0 : ℝ) 1
  have hK_cpt : IsCompact K_real :=
    (isCompact_Icc.image Complex.continuous_ofReal).prod isCompact_Icc
  have hK_sub : K_real ⊆ Metric.ball (E₀ : ℂ) r₀ ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨z, x⟩ ⟨⟨E, hE, rfl⟩, hx⟩
    refine ⟨?_, hx⟩
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_lt_iff]
    exact ⟨by dsimp only [r₁] at hE; linarith [hE.2], by dsimp only [r₁] at hE; linarith [hE.1]⟩
  have hD_ne_K : ∀ p ∈ K_real, D p.1 p.2 ≠ 0 := by
    rintro ⟨z, x⟩ ⟨⟨E, hE, rfl⟩, _⟩
    have hE_Ioo : E ∈ Set.Ioo (E₀ - r₀) (E₀ + r₀) :=
      ⟨by dsimp only [r₁] at hE; linarith [hE.1], by dsimp only [r₁] at hE; linarith [hE.2]⟩
    rw [hD_real E hE_Ioo x]
    have hE_ball : (E : ℂ) ∈ Metric.ball (E₀ : ℂ) r₀ :=
      (hK_sub (show ((E : ℂ), (0 : ℝ)) ∈ K_real from ⟨⟨E, hE, rfl⟩, ⟨le_rfl, zero_le_one⟩⟩)).1
    have him : 0 < (M_w (E : ℂ) ((-x : ℝ) : ℂ)).im := hMw_im_pos (E : ℂ) hE_ball (-x)
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr him.ne')
  have hDinv_im_pos_K : ∀ p ∈ K_real, 0 < ((D p.1 p.2)⁻¹).im := by
    rintro ⟨z, x⟩ ⟨⟨E, hE, rfl⟩, _⟩
    have hE_Ioo : E ∈ Set.Ioo (E₀ - r₀) (E₀ + r₀) :=
      ⟨by dsimp only [r₁] at hE; linarith [hE.1], by dsimp only [r₁] at hE; linarith [hE.2]⟩
    have hE_ball : (E : ℂ) ∈ Metric.ball (E₀ : ℂ) r₀ :=
      (hK_sub (show ((E : ℂ), (0 : ℝ)) ∈ K_real from ⟨⟨E, hE, rfl⟩, ⟨le_rfl, zero_le_one⟩⟩)).1
    have him : 0 < (M_w (E : ℂ) ((-x : ℝ) : ℂ)).im := hMw_im_pos (E : ℂ) hE_ball (-x)
    rw [hD_real E hE_Ioo x]
    have hinv : (-2 * I * ((M_w (E : ℂ) ((-x : ℝ) : ℂ)).im : ℂ))⁻¹ =
        ((2 * (M_w (E : ℂ) ((-x : ℝ) : ℂ)).im)⁻¹ : ℝ) * I := by
      refine inv_eq_of_mul_eq_one_right ?_
      have hne : ((M_w (E : ℂ) ((-x : ℝ) : ℂ)).im : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr him.ne'
      simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
      calc (-2 * I * ((M_w (E : ℂ) ((-x : ℝ) : ℂ)).im : ℂ)) *
            ((2 * ((M_w (E : ℂ) ((-x : ℝ) : ℂ)).im : ℂ))⁻¹ * I)
          = -(I * I) * ((2 * ((M_w (E : ℂ) ((-x : ℝ) : ℂ)).im : ℂ)) *
              (2 * ((M_w (E : ℂ) ((-x : ℝ) : ℂ)).im : ℂ))⁻¹) := by ring
        _ = 1 := by rw [Complex.I_mul_I, mul_inv_cancel₀ (mul_ne_zero two_ne_zero hne)]; ring
    rw [hinv]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero]
    positivity
  -- By compactness of `K_real`, extend `D ≠ 0` and uniform positive bounds on `Im (D⁻¹)` to a
  -- small rectangle `[E₀ - r₁, E₀ + r₁] × [0, y₀] × [0, 1]`!
  have hD_pos_dist : ∃ c_D > 0, ∀ p ∈ K_real, c_D ≤ ‖D p.1 p.2‖ := by
    have hne : K_real.Nonempty := ⟨((E₀ : ℂ), 0), ⟨E₀, ⟨by linarith, by linarith⟩, rfl⟩,
      ⟨le_rfl, zero_le_one⟩⟩
    obtain ⟨p₀, hp₀, hmin⟩ := hK_cpt.exists_isMinOn hne
      (continuous_norm.comp_continuousOn (hD_cont.mono hK_sub))
    exact ⟨‖D p₀.1 p₀.2‖, norm_pos_iff.mpr (hD_ne_K p₀ hp₀), fun p hp => hmin hp⟩
  obtain ⟨c_D, hcD_pos, hD_ge_K⟩ := hD_pos_dist
  -- Also uniform lower and upper bounds on `Im (D⁻¹)` on `K_real`:
  have hDinv_cont_K : ContinuousOn (fun p : ℂ × ℝ => ((D p.1 p.2)⁻¹).im) K_real :=
    Complex.continuous_im.comp_continuousOn ((hD_cont.mono hK_sub).inv₀ hD_ne_K)
  have hK_ne : K_real.Nonempty := ⟨((E₀ : ℂ), 0), ⟨E₀, ⟨by linarith, by linarith⟩, rfl⟩,
    ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨p_min, hp_min, hmin_im⟩ := hK_cpt.exists_isMinOn hK_ne hDinv_cont_K
  obtain ⟨p_max, hp_max, hmax_im⟩ := hK_cpt.exists_isMaxOn hK_ne hDinv_cont_K
  set c₀ : ℝ := ((D p_min.1 p_min.2)⁻¹).im
  set C₀ : ℝ := ((D p_max.1 p_max.2)⁻¹).im
  have hc₀_pos : 0 < c₀ := hDinv_im_pos_K p_min hp_min
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le hc₀_pos (hmax_im hp_min)
  -- Uniform continuity of `D` on the compact slab `[E₀ - r₁, E₀ + r₁] ×ℂ [0, r₁/2] × [0, 1]`.
  let S_slab : Set (ℂ × ℝ) :=
    (Set.Icc (E₀ - r₁) (E₀ + r₁) ×ℂ Set.Icc (0 : ℝ) (r₁ / 2)) ×ˢ Set.Icc (0 : ℝ) 1
  have hS_cpt : IsCompact S_slab := (isCompact_Icc.reProdIm isCompact_Icc).prod isCompact_Icc
  have hS_sub : S_slab ⊆ Metric.ball (E₀ : ℂ) r₀ ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨z, x⟩ ⟨⟨hre, him⟩, hx⟩
    refine ⟨?_, hx⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : |z.re - E₀| ≤ r₁ := abs_le.mpr ⟨by linarith [hre.1], by linarith [hre.2]⟩
    have h2 : |z.im| ≤ r₁ / 2 := abs_le.mpr ⟨by linarith [him.1], by linarith [him.2]⟩
    have hsq : ‖z - (E₀ : ℂ)‖ ^ 2 = (z.re - E₀) ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    have hlt : (z.re - E₀) ^ 2 + z.im ^ 2 < r₀ ^ 2 := by
      have hs1 : (z.re - E₀) ^ 2 ≤ r₁ ^ 2 := by
        nlinarith [sq_abs (z.re - E₀), abs_nonneg (z.re - E₀), h1, hr₁]
      have hs2 : z.im ^ 2 ≤ (r₁ / 2) ^ 2 := by
        nlinarith [sq_abs z.im, abs_nonneg z.im, h2, hr₁]
      dsimp only [r₁] at hs1 hs2 ⊢; nlinarith [hr₀]
    nlinarith [norm_nonneg (z - (E₀ : ℂ))]
  have hD_uc : UniformContinuousOn (fun p : ℂ × ℝ => D p.1 p.2) S_slab :=
    hS_cpt.uniformContinuousOn_of_continuous (hD_cont.mono hS_sub)
  set η_D : ℝ := min (c_D / 2) (c_D ^ 2 * c₀ / 4)
  have hηD_pos : 0 < η_D := lt_min (half_pos hcD_pos) (by positivity)
  obtain ⟨y₁, hy₁_pos, hy₁_uc⟩ := Metric.uniformContinuousOn_iff.mp hD_uc η_D hηD_pos
  set y₀ : ℝ := min (r₁ / 2) (y₁ / 2)
  have hy₀_pos : 0 < y₀ := lt_min (half_pos hr₁) (half_pos hy₁_pos)
  -- For every `E ∈ [E₀ - r₁, E₀ + r₁]`, `0 < y ≤ y₀`, `x ∈ [0, 1]`:
  -- `c₀ / 2 ≤ Im G_{0,0}(E + i y, x) ≤ C₀ + c₀ / 2`!
  have hG_bounds : ∀ E ∈ Set.Icc (E₀ - r₁) (E₀ + r₁), ∀ y : ℝ, 0 < y → y ≤ y₀ →
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        c₀ / 2 ≤ (greenDiag α coupling x ((E : ℂ) + (y : ℂ) * I)).im ∧
        (greenDiag α coupling x ((E : ℂ) + (y : ℂ) * I)).im ≤ C₀ + c₀ / 2 := by
    intro E hE y hy0 hy_le x hx
    set z : ℂ := (E : ℂ) + (y : ℂ) * I
    have hz_S : (z, x) ∈ S_slab :=
      ⟨⟨by simpa [z] using hE,
        by simpa [z] using (⟨hy0.le, hy_le.trans (min_le_left _ _)⟩ : y ∈ Set.Icc 0 (r₁ / 2))⟩, hx⟩
    have hE_S : ((E : ℂ), x) ∈ S_slab :=
      ⟨⟨by simpa using hE, by simp [(half_pos hr₁).le]⟩, hx⟩
    have hE_K : ((E : ℂ), x) ∈ K_real := ⟨⟨E, hE, rfl⟩, hx⟩
    have hz_ball : z ∈ Metric.ball (E₀ : ℂ) r₀ := (hS_sub hz_S).1
    have hdist_lt : dist (z, x) ((E : ℂ), x) < y₁ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
      have hsub : z - (E : ℂ) = (y : ℂ) * I := by dsimp only [z]; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0, Complex.norm_I,
        mul_one]
      exact lt_of_le_of_lt (hy_le.trans (min_le_right _ _)) (half_lt_self hy₁_pos)
    have hD_diff : ‖D z x - D (E : ℂ) x‖ < η_D := by
      simpa [dist_eq_norm] using hy₁_uc (z, x) hz_S ((E : ℂ), x) hE_S hdist_lt
    have hDE_ge : c_D ≤ ‖D (E : ℂ) x‖ := hD_ge_K _ hE_K
    have hDz_ge : c_D / 2 ≤ ‖D z x‖ := by
      have htri := norm_sub_norm_le (D (E : ℂ) x) (D z x)
      rw [norm_sub_rev (D (E : ℂ) x) (D z x)] at htri
      have hle : ‖D z x - D (E : ℂ) x‖ ≤ c_D / 2 := hD_diff.le.trans (min_le_left _ _)
      linarith
    have hDz_ne : D z x ≠ 0 := norm_pos_iff.mp (by linarith)
    have hDE_ne : D (E : ℂ) x ≠ 0 := hD_ne_K _ hE_K
    have hinv_diff : ‖(D z x)⁻¹ - (D (E : ℂ) x)⁻¹‖ ≤ c₀ / 2 := by
      rw [inv_sub_inv hDz_ne hDE_ne, norm_div, norm_mul, norm_sub_rev]
      calc ‖D z x - D (E : ℂ) x‖ / (‖D z x‖ * ‖D (E : ℂ) x‖)
          ≤ (c_D ^ 2 * c₀ / 4) / ((c_D / 2) * c_D) := by
            refine div_le_div₀ (by positivity) (hD_diff.le.trans (min_le_right _ _))
              (by positivity) (mul_le_mul hDz_ge hDE_ge hcD_pos.le (by positivity))
        _ = c₀ / 2 := by field_simp [hcD_pos.ne']; ring
    have him_diff : |((D z x)⁻¹).im - ((D (E : ℂ) x)⁻¹).im| ≤ c₀ / 2 := by
      have h1 : ((D z x)⁻¹).im - ((D (E : ℂ) x)⁻¹).im = ((D z x)⁻¹ - (D (E : ℂ) x)⁻¹).im := by
        simp
      rw [h1]
      exact (Complex.abs_im_le_norm _).trans hinv_diff
    -- Connect `D z x` to `(greenDiag α coupling x z)⁻¹`!
    have hG_inv : greenDiag α coupling x z = (D z x)⁻¹ := by
      have hzim : 0 < z.im := by simp [z, hy0]
      have h1 := greenDiag_inv_eq α coupling x hzim
      rw [weylMMinus_eq_weylMPlus_neg α coupling x hzim.ne',
        ← hMw_pos z hz_ball x hzim, ← hMw_pos z hz_ball (-x) hzim] at h1
      change (greenDiag α coupling x z)⁻¹ = D z x at h1
      rw [← h1, inv_inv]
    rw [hG_inv]
    have hmin_E : c₀ ≤ ((D (E : ℂ) x)⁻¹).im := hmin_im hE_K
    have hmax_E : ((D (E : ℂ) x)⁻¹).im ≤ C₀ := hmax_im hE_K
    have habs := abs_le.mp him_diff
    exact ⟨by linarith, by linarith⟩
  -- Set `C₁ := C₀ + c₀ / 2` and establish both conclusions on `(E₁, E₂) ⊂ (E₀ - r₁, E₀ + r₁)`.
  refine ⟨r₁, hr₁, C₀ + c₀ / 2, by positivity, fun {E₁ E₂} hE1 hE12 hE2 => ?_⟩
  set ν := avgSpecMeasure α coupling
  set C₁ : ℝ := C₀ + c₀ / 2
  -- Key Poisson-limit identity for ANY nonnegative `f : C_c(ℝ, ℝ)` with `tsupport f ⊆ Ioo E₁ E₂`:
  -- `c₀ / 2 * ∫ f ≤ π * ∫ f ∂ν ≤ C₁ * ∫ f`!
  have hpoisson_sandwich : ∀ f : C_c(ℝ, ℝ), (∀ t, 0 ≤ f t) →
      tsupport (f : ℝ → ℝ) ⊆ Set.Ioo E₁ E₂ →
      (c₀ / 2) * (∫ E in E₁..E₂, f E) ≤ Real.pi * (∫ t, f t ∂ν) ∧
      Real.pi * (∫ t, f t ∂ν) ≤ C₁ * (∫ E in E₁..E₂, f E) := by
    intro f hf_nn hf_supp
    have hstep : ∀ y : ℝ, 0 < y → y ≤ y₀ →
        (c₀ / 2) * (∫ E in E₁..E₂, f E) ≤
          (∫ t, (∫ E in E₁..E₂, f E * (y / ((t - E) ^ 2 + y ^ 2))) ∂ν) ∧
        (∫ t, (∫ E in E₁..E₂, f E * (y / ((t - E) ^ 2 + y ^ 2))) ∂ν) ≤
          C₁ * (∫ E in E₁..E₂, f E) := by
      intro y hy0 hy_le
      -- Fubini on finite product measure `volume.restrict (Ioc E₁ E₂) × ν`!
      have hswap : (∫ t, (∫ E in E₁..E₂, f E * (y / ((t - E) ^ 2 + y ^ 2))) ∂ν) =
          ∫ E in E₁..E₂, f E * (∫ t, y / ((t - E) ^ 2 + y ^ 2) ∂ν) := by
        simp_rw [intervalIntegral.integral_of_le hE12.le]
        have hcont2 : Continuous fun p : ℝ × ℝ => f p.2 * (y / ((p.1 - p.2) ^ 2 + y ^ 2)) :=
          (f.continuous.comp continuous_snd).mul
            (continuous_const.div
              (((continuous_fst.sub continuous_snd).pow 2).add continuous_const)
              fun _ => (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hy0 2)).ne')
        obtain ⟨Mf, hMf⟩ := (isCompact_Icc (a := E₁) (b := E₂)).exists_bound_of_continuousOn
          f.continuous.continuousOn
        have hint2 : Integrable
            (fun p : ℝ × ℝ => f p.2 * (y / ((p.1 - p.2) ^ 2 + y ^ 2)))
            (ν.prod (volume.restrict (Set.Ioc E₁ E₂))) := by
          refine Integrable.of_bound hcont2.aestronglyMeasurable (max Mf 0 / y) ?_
          filter_upwards with p
          by_cases hp2 : p.2 ∈ Set.Icc E₁ E₂
          · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos hy0 (by positivity))]
            have h1_0 : |f p.2| ≤ Mf := by simpa [Real.norm_eq_abs] using hMf p.2 hp2
            have h1 : |f p.2| ≤ max Mf 0 := h1_0.trans (le_max_left _ _)
            have h2 : y / ((p.1 - p.2) ^ 2 + y ^ 2) ≤ 1 / y := by
              rw [div_le_div_iff₀ (by positivity) hy0]; nlinarith [sq_nonneg (p.1 - p.2)]
            calc |f p.2| * (y / ((p.1 - p.2) ^ 2 + y ^ 2))
                ≤ max Mf 0 * (1 / y) := mul_le_mul h1 h2 (by positivity) (le_max_right _ _)
              _ = max Mf 0 / y := by ring
          · have h0 : f p.2 = 0 :=
              image_eq_zero_of_notMem_tsupport fun h => hp2 (Set.Ioo_subset_Icc_self (hf_supp h))
            rw [h0, zero_mul, norm_zero]; positivity
        rw [MeasureTheory.integral_integral_swap hint2]
        refine setIntegral_congr_fun measurableSet_Ioc fun E _ => ?_
        rw [integral_const_mul]
      rw [hswap]
      have havg_bd : ∀ E ∈ Set.Icc E₁ E₂,
          c₀ / 2 ≤ (∫ t, y / ((t - E) ^ 2 + y ^ 2) ∂ν) ∧
          (∫ t, y / ((t - E) ^ 2 + y ^ 2) ∂ν) ≤ C₁ := by
        intro E hE
        have hE_big : E ∈ Set.Icc (E₀ - r₁) (E₀ + r₁) :=
          ⟨by linarith [hE.1], by linarith [hE.2]⟩
        rw [← avg_greenDiag_im_eq_poisson_integral α coupling E hy0]
        have hcont_x : ContinuousOn
            (fun x : ℝ => (greenDiag α coupling x ((E : ℂ) + (y : ℂ) * I)).im) (Set.Icc 0 1) := by
          have hz_S_of : ∀ x ∈ Set.Icc (0 : ℝ) 1, (((E : ℂ) + (y : ℂ) * I), x) ∈ S_slab :=
            fun x hx => ⟨⟨by simpa using hE_big,
              by simpa using (⟨hy0.le, hy_le.trans (min_le_left _ _)⟩ :
                y ∈ Set.Icc 0 (r₁ / 2))⟩, hx⟩
          have hrew : Set.EqOn
              (fun x : ℝ => (greenDiag α coupling x ((E : ℂ) + (y : ℂ) * I)).im)
              (fun x : ℝ => ((D ((E : ℂ) + (y : ℂ) * I) x)⁻¹).im) (Set.Icc 0 1) := by
            intro x hx
            have hzim : 0 < ((E : ℂ) + (y : ℂ) * I).im := by simp [hy0]
            have hz_ball : ((E : ℂ) + (y : ℂ) * I) ∈ Metric.ball (E₀ : ℂ) r₀ :=
              (hS_sub (hz_S_of x hx)).1
            have h1 := greenDiag_inv_eq α coupling x hzim
            rw [weylMMinus_eq_weylMPlus_neg α coupling x hzim.ne',
              ← hMw_pos _ hz_ball x hzim, ← hMw_pos _ hz_ball (-x) hzim] at h1
            change (greenDiag α coupling x _ )⁻¹ = D _ x at h1
            dsimp only
            rw [← h1, inv_inv]
          refine ContinuousOn.congr ?_ hrew
          refine Complex.continuous_im.comp_continuousOn
            ((hD_cont.comp (continuous_const.prodMk continuous_id).continuousOn
              fun x hx => hS_sub (hz_S_of x hx)).inv₀ fun x hx => ?_)
          have hz_S : (((E : ℂ) + (y : ℂ) * I), x) ∈ S_slab := hz_S_of x hx
          have hE_S : ((E : ℂ), x) ∈ S_slab :=
            ⟨⟨by simpa using hE_big, by simp [(half_pos hr₁).le]⟩, hx⟩
          have hE_K : ((E : ℂ), x) ∈ K_real := ⟨⟨E, hE_big, rfl⟩, hx⟩
          have hdist : dist (((E : ℂ) + (y : ℂ) * I), x) ((E : ℂ), x) < y₁ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
            have hsub : (E : ℂ) + (y : ℂ) * I - (E : ℂ) = (y : ℂ) * I := by ring
            rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0,
              Complex.norm_I, mul_one]
            exact lt_of_le_of_lt (hy_le.trans (min_le_right _ _)) (half_lt_self hy₁_pos)
          have hdiff : ‖D ((E : ℂ) + (y : ℂ) * I) x - D (E : ℂ) x‖ < η_D := by
            simpa [dist_eq_norm] using hy₁_uc _ hz_S _ hE_S hdist
          have hDE : c_D ≤ ‖D (E : ℂ) x‖ := hD_ge_K _ hE_K
          have htri := norm_sub_norm_le (D (E : ℂ) x) (D ((E : ℂ) + (y : ℂ) * I) x)
          rw [norm_sub_rev (D (E : ℂ) x) (D ((E : ℂ) + (y : ℂ) * I) x)] at htri
          have hle : ‖D ((E : ℂ) + (y : ℂ) * I) x - D (E : ℂ) x‖ ≤ c_D / 2 :=
            hdiff.le.trans (min_le_left _ _)
          change D ((E : ℂ) + (y : ℂ) * I) x ≠ 0
          exact norm_pos_iff.mp (by linarith)
        have hint_x := hcont_x.intervalIntegrable_of_Icc (μ := volume) zero_le_one
        constructor
        · have h1 := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint_x
            fun x hx => (hG_bounds E hE_big y hy0 hy_le x hx).1
          simpa using h1
        · have h2 := intervalIntegral.integral_mono_on zero_le_one hint_x intervalIntegrable_const
            fun x hx => (hG_bounds E hE_big y hy0 hy_le x hx).2
          simpa using h2
      have hcont_P : Continuous fun E : ℝ => ∫ t, y / ((t - E) ^ 2 + y ^ 2) ∂ν := by
        refine MeasureTheory.continuous_of_dominated (bound := fun _ => 1 / y) ?_ ?_
          (integrable_const _) ?_
        · intro E
          refine (continuous_const.div
            (((continuous_id.sub continuous_const).pow 2).add continuous_const)
            fun _ => (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hy0 2)).ne'
            ).aestronglyMeasurable
        · intro E
          filter_upwards with t
          rw [Real.norm_eq_abs, abs_of_pos (div_pos hy0 (by positivity)),
            div_le_div_iff₀ (by positivity) hy0]
          nlinarith [sq_nonneg (t - E)]
        · filter_upwards with t
          exact continuous_const.div
            (((continuous_const.sub continuous_id).pow 2).add continuous_const)
            fun _ => (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hy0 2)).ne'
      have hint_P : IntervalIntegrable (fun E => f E * (∫ t, y / ((t - E) ^ 2 + y ^ 2) ∂ν))
          volume E₁ E₂ :=
        (f.continuous.mul hcont_P).intervalIntegrable E₁ E₂
      constructor
      · rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hE12.le
          ((continuous_const.mul f.continuous).intervalIntegrable E₁ E₂) hint_P fun E hE => ?_
        rw [mul_comm (c₀ / 2)]
        exact mul_le_mul_of_nonneg_left (havg_bd E hE).1 (hf_nn E)
      · rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hE12.le hint_P
          ((continuous_const.mul f.continuous).intervalIntegrable E₁ E₂) fun E hE => ?_
        rw [mul_comm C₁]
        exact mul_le_mul_of_nonneg_left (havg_bd E hE).2 (hf_nn E)
    -- Pass to the limit `y → 0⁺` via Dominated Convergence on probability measure `ν`!
    obtain ⟨Mf, hMf⟩ := (isCompact_Icc (a := E₁) (b := E₂)).exists_bound_of_continuousOn
      f.continuous.continuousOn
    set M_f : ℝ := max Mf 0
    have hlim : Tendsto
        (fun y : ℝ => ∫ t, (∫ E in E₁..E₂, f E * (y / ((t - E) ^ 2 + y ^ 2))) ∂ν)
        (𝓝[>] 0) (𝓝 (∫ t, Real.pi * f t ∂ν)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (bound := fun _ => M_f * Real.pi) ?_ ?_ (integrable_const _) ?_
      · filter_upwards [self_mem_nhdsWithin] with y hy
        have hcont_t : Continuous fun t : ℝ =>
            ∫ E in E₁..E₂, f E * (y / ((t - E) ^ 2 + y ^ 2)) := by
          have hy0 : 0 < y := hy
          simp_rw [intervalIntegral.integral_of_le hE12.le]
          refine MeasureTheory.continuous_of_dominated (bound := fun _ => M_f / y) ?_ ?_
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
          · intro t
            refine (f.continuous.mul (continuous_const.div
              (((continuous_const.sub continuous_id).pow 2).add continuous_const)
              fun _ => (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hy0 2)).ne')
              ).aestronglyMeasurable
          · intro t
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with E hE
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos hy0 (by positivity))]
            have h1_0 : |f E| ≤ Mf := by
              simpa [Real.norm_eq_abs] using hMf E (Set.Ioc_subset_Icc_self hE)
            have h1 : |f E| ≤ M_f := h1_0.trans (le_max_left _ _)
            have h2 : y / ((t - E) ^ 2 + y ^ 2) ≤ 1 / y := by
              rw [div_le_div_iff₀ (by positivity) hy0]; nlinarith [sq_nonneg (t - E)]
            calc |f E| * (y / ((t - E) ^ 2 + y ^ 2))
                ≤ M_f * (1 / y) := mul_le_mul h1 h2 (by positivity) (le_max_right _ _)
              _ = M_f / y := by ring
          · filter_upwards with E
            exact continuous_const.mul (continuous_const.div
              (((continuous_id.sub continuous_const).pow 2).add continuous_const)
              fun _ => (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hy0 2)).ne')
        exact hcont_t.aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with y hy
        have hy0 : 0 < y := hy
        filter_upwards with t
        rw [Real.norm_eq_abs]
        have hnn_int : 0 ≤ ∫ E in E₁..E₂, f E * (y / ((t - E) ^ 2 + y ^ 2)) :=
          intervalIntegral.integral_nonneg hE12.le fun E _ => mul_nonneg (hf_nn E) (by positivity)
        rw [abs_of_nonneg hnn_int]
        have hkern_le : (∫ E in E₁..E₂, y / ((t - E) ^ 2 + y ^ 2)) ≤ Real.pi := by
          have hint : (∫ E in E₁..E₂, y / ((t - E) ^ 2 + y ^ 2)) =
              Real.arctan ((E₂ - t) / y) - Real.arctan ((E₁ - t) / y) := by
            have hkern_c : Continuous fun E : ℝ => y / ((t - E) ^ 2 + y ^ 2) :=
              continuous_const.div
                (((continuous_const.sub continuous_id).pow 2).add continuous_const)
                fun _ => (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hy0 2)).ne'
            refine intervalIntegral.integral_eq_sub_of_hasDerivAt
              (f := fun E => Real.arctan ((E - t) / y))
              (fun E _ => ?_)
              (hkern_c.intervalIntegrable E₁ E₂)
            have h1 : HasDerivAt (fun E => (E - t) / y) (1 / y) E := by
              simpa using ((hasDerivAt_id E).sub_const t).div_const y
            convert h1.arctan using 1
            field_simp [hy0.ne']; ring
          rw [hint]
          linarith [Real.arctan_lt_pi_div_two ((E₂ - t) / y),
            Real.neg_pi_div_two_lt_arctan ((E₁ - t) / y)]
        have hkern_c : Continuous fun E : ℝ => y / ((t - E) ^ 2 + y ^ 2) :=
          continuous_const.div
            (((continuous_const.sub continuous_id).pow 2).add continuous_const)
            fun _ => (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hy0 2)).ne'
        calc (∫ E in E₁..E₂, f E * (y / ((t - E) ^ 2 + y ^ 2)))
            ≤ ∫ E in E₁..E₂, M_f * (y / ((t - E) ^ 2 + y ^ 2)) :=
              intervalIntegral.integral_mono_on hE12.le
                ((f.continuous.mul hkern_c).intervalIntegrable E₁ E₂)
                ((continuous_const.mul hkern_c).intervalIntegrable E₁ E₂)
                fun E hE => by
                  have h1_0 : |f E| ≤ Mf := by simpa [Real.norm_eq_abs] using hMf E hE
                  exact mul_le_mul_of_nonneg_right
                    ((le_abs_self (f E)).trans (h1_0.trans (le_max_left _ _))) (by positivity)
          _ = M_f * (∫ E in E₁..E₂, y / ((t - E) ^ 2 + y ^ 2)) :=
              intervalIntegral.integral_const_mul _ _
          _ ≤ M_f * Real.pi := mul_le_mul_of_nonneg_left hkern_le (le_max_right _ _)
      · filter_upwards with t
        exact tendsto_poisson_conv_Icc hE12 f hf_supp t
    rw [integral_const_mul] at hlim
    have hev_lo : ∀ᶠ y in 𝓝[>] (0 : ℝ),
        (c₀ / 2) * (∫ E in E₁..E₂, f E) ≤
          ∫ t, (∫ E in E₁..E₂, f E * (y / ((t - E) ^ 2 + y ^ 2))) ∂ν := by
      filter_upwards [Ioo_mem_nhdsGT hy₀_pos] with y hy
      exact (hstep y hy.1 hy.2.le).1
    have hev_hi : ∀ᶠ y in 𝓝[>] (0 : ℝ),
        (∫ t, (∫ E in E₁..E₂, f E * (y / ((t - E) ^ 2 + y ^ 2))) ∂ν) ≤
          C₁ * (∫ E in E₁..E₂, f E) := by
      filter_upwards [Ioo_mem_nhdsGT hy₀_pos] with y hy
      exact (hstep y hy.1 hy.2.le).2
    exact ⟨ge_of_tendsto hlim hev_lo, le_of_tendsto hlim hev_hi⟩
  -- Deduce BOTH conclusions immediately!
  constructor
  · -- (1) `0 < ν (Ioo E₁ E₂)`: pick a bump `f₀` equal to `1` on `[E₁ + Δ, E₂ - Δ]`.
    set Δ : ℝ := (E₂ - E₁) / 4
    have hΔ : 0 < Δ := by dsimp only [Δ]; linarith
    have hK0_cpt : IsCompact (Set.Icc (E₁ + Δ) (E₂ - Δ)) := isCompact_Icc
    have hK0_sub : Set.Icc (E₁ + Δ) (E₂ - Δ) ⊆ Set.Ioo E₁ E₂ := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨f₀, hf₀K, hf₀cpt, hf₀tsupp, hf₀01⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK0_cpt isOpen_Ioo hK0_sub
    let fc₀ : C_c(ℝ, ℝ) := ⟨f₀, hasCompactSupport_def.mpr hf₀cpt⟩
    have hlo := (hpoisson_sandwich fc₀ (fun t => (hf₀01 t).1) hf₀tsupp).1
    have hf₀_int_pos : 0 < ∫ E in E₁..E₂, fc₀ E := by
      have h1 : (∫ E in (E₁ + Δ)..(E₂ - Δ), (1 : ℝ)) ≤ ∫ E in E₁..E₂, fc₀ E := by
        have hsub : Set.Ioc (E₁ + Δ) (E₂ - Δ) ⊆ Set.Ioc E₁ E₂ := fun t ht =>
          ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [intervalIntegral.integral_of_le (by dsimp only [Δ]; linarith),
          intervalIntegral.integral_of_le hE12.le]
        calc (∫ E in Set.Ioc (E₁ + Δ) (E₂ - Δ), (1 : ℝ))
            ≤ ∫ E in Set.Ioc (E₁ + Δ) (E₂ - Δ), fc₀ E :=
              setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
                (fc₀.continuous.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
                measurableSet_Ioc fun t ht => (hf₀K (Set.Ioc_subset_Icc_self ht)).ge
          _ ≤ ∫ E in Set.Ioc E₁ E₂, fc₀ E :=
              setIntegral_mono_set
                (fc₀.continuous.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
                (Filter.Eventually.of_forall fun t => (hf₀01 t).1)
                (Filter.Eventually.of_forall hsub)
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
      dsimp only [Δ] at h1; linarith
    have hν_pos_int : 0 < ∫ t, fc₀ t ∂ν := by
      have : 0 < Real.pi * ∫ t, fc₀ t ∂ν := lt_of_lt_of_le (by positivity) hlo
      nlinarith [Real.pi_pos]
    have hle_meas : ENNReal.ofReal (∫ t, fc₀ t ∂ν) ≤ ν (Set.Ioo E₁ E₂) := by
      rw [integral_avgSpecMeasure_Cc]
      exact RealRMK.le_rieszMeasure_tsupport_subset (avgSpecFunctional α coupling) (f := fc₀)
        (fun t => ⟨(hf₀01 t).1, (hf₀01 t).2⟩) hf₀tsupp
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hν_pos_int) hle_meas
  · -- (2) `ν B ≤ ENNReal.ofReal (C₁ / π) * volume B` for ALL `B ⊆ Ioo E₁ E₂`!
    -- First for every open `U ⊆ Ioo E₁ E₂`, via inner regularity of `ν` (`RealRMK`)!
    have hopen_le : ∀ U : Set ℝ, IsOpen U → U ⊆ Set.Ioo E₁ E₂ →
        ν U ≤ ENNReal.ofReal (C₁ / Real.pi) * volume U := by
      intro U hU hUsub
      rw [hU.measure_eq_iSup_isCompact ν]
      refine iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => ?_
      obtain ⟨f, hfK, hfcpt, hftsupp, hf01⟩ :=
        exists_continuousMap_one_of_isCompact_subset_isOpen hK hU hKU
      let fc : C_c(ℝ, ℝ) := ⟨f, hasCompactSupport_def.mpr hfcpt⟩
      have hK_le : ν K ≤ ENNReal.ofReal (∫ t, fc t ∂ν) := by
        rw [integral_avgSpecMeasure_Cc]
        exact RealRMK.rieszMeasure_le_of_eq_one (avgSpecFunctional α coupling)
          (fun t => (hf01 t).1) hK hfK
      have hhi := (hpoisson_sandwich fc (fun t => (hf01 t).1) (hftsupp.trans hUsub)).2
      have hf_int_le : ∫ t, fc t ∂ν ≤ (C₁ / Real.pi) * ∫ E in E₁..E₂, fc E := by
        rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]; linarith
      have hvol_le : ENNReal.ofReal (∫ E in E₁..E₂, fc E) ≤ volume U := by
        have hfc_int : IntegrableOn (fun E : ℝ => fc E) (Set.Ioc E₁ E₂) volume :=
          (fc.continuous.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
        rw [intervalIntegral.integral_of_le hE12.le,
          ofReal_integral_eq_lintegral_ofReal hfc_int
            (Filter.Eventually.of_forall fun t => (hf01 t).1)]
        calc (∫⁻ E in Set.Ioc E₁ E₂, ENNReal.ofReal (fc E))
            ≤ ∫⁻ E in Set.univ, ENNReal.ofReal (fc E) := lintegral_mono_set (Set.subset_univ _)
          _ = ∫⁻ E, ENNReal.ofReal (fc E) := by rw [Measure.restrict_univ]
          _ ≤ ∫⁻ E, U.indicator (1 : ℝ → ℝ≥0∞) E := lintegral_mono fun E => by
              by_cases hEU : E ∈ U
              · rw [Set.indicator_of_mem hEU]
                exact (ENNReal.ofReal_le_ofReal (hf01 E).2).trans_eq ENNReal.ofReal_one
              · rw [Set.indicator_of_notMem hEU]
                have hnot : E ∉ tsupport (fc : ℝ → ℝ) := fun h => hEU (hftsupp h)
                rw [image_eq_zero_of_notMem_tsupport hnot, ENNReal.ofReal_zero]
          _ = volume U := lintegral_indicator_one hU.measurableSet
      calc ν K ≤ ENNReal.ofReal (∫ t, fc t ∂ν) := hK_le
        _ ≤ ENNReal.ofReal ((C₁ / Real.pi) * ∫ E in E₁..E₂, fc E) :=
              ENNReal.ofReal_le_ofReal hf_int_le
        _ = ENNReal.ofReal (C₁ / Real.pi) * ENNReal.ofReal (∫ E in E₁..E₂, fc E) :=
              ENNReal.ofReal_mul (by positivity)
        _ ≤ ENNReal.ofReal (C₁ / Real.pi) * volume U := by gcongr
    -- Upgrade to arbitrary `B ⊆ Ioo E₁ E₂` via outer regularity of `volume`!
    intro B hBsub
    have hC_ne0 : ENNReal.ofReal (C₁ / Real.pi) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hC_neT : ENNReal.ofReal (C₁ / Real.pi) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hdiv : (ENNReal.ofReal (C₁ / Real.pi))⁻¹ * ν B ≤ volume B := by
      rw [B.measure_eq_iInf_isOpen volume]
      refine le_iInf fun U => le_iInf fun hBU => le_iInf fun hU => ?_
      have h1 : ν B ≤ ENNReal.ofReal (C₁ / Real.pi) * volume U :=
        calc ν B ≤ ν (U ∩ Set.Ioo E₁ E₂) := measure_mono (Set.subset_inter hBU hBsub)
          _ ≤ ENNReal.ofReal (C₁ / Real.pi) * volume (U ∩ Set.Ioo E₁ E₂) :=
                hopen_le _ (hU.inter isOpen_Ioo) Set.inter_subset_right
          _ ≤ ENNReal.ofReal (C₁ / Real.pi) * volume U := by
                gcongr; exact Set.inter_subset_left
      calc (ENNReal.ofReal (C₁ / Real.pi))⁻¹ * ν B
          ≤ (ENNReal.ofReal (C₁ / Real.pi))⁻¹ * (ENNReal.ofReal (C₁ / Real.pi) * volume U) := by
              gcongr
        _ = ((ENNReal.ofReal (C₁ / Real.pi))⁻¹ * ENNReal.ofReal (C₁ / Real.pi)) * volume U := by
              rw [mul_assoc]
        _ = volume U := by rw [ENNReal.inv_mul_cancel hC_ne0 hC_neT, one_mul]
    calc ν B = (ENNReal.ofReal (C₁ / Real.pi) * (ENNReal.ofReal (C₁ / Real.pi))⁻¹) * ν B := by
          rw [ENNReal.mul_inv_cancel hC_ne0 hC_neT, one_mul]
      _ = ENNReal.ofReal (C₁ / Real.pi) * ((ENNReal.ofReal (C₁ / Real.pi))⁻¹ * ν B) := by
          rw [mul_assoc]
      _ ≤ ENNReal.ofReal (C₁ / Real.pi) * volume B := by gcongr

end PoissonBoundsFromAJ31

/-! ## Section 4: Schnol–Berezanskii Generalized Eigenfunctions -/

section SchnolBerezanskii

/-- Complex-valued continuous functional calculus for a self-adjoint operator `H`:
`cfcC f H := cfc (Complex.re ∘ f) H + I • cfc (Complex.im ∘ f) H`. -/
private noncomputable def cfcC (f : ℝ → ℂ) (H : EllTwo →L[ℂ] EllTwo) : EllTwo →L[ℂ] EllTwo :=
  cfc (fun t => (f t).re) H + I • cfc (fun t => (f t).im) H

private theorem cfcC_norm_sq_unitSiteVec_zero {H : EllTwo →L[ℂ] EllTwo} (hH : IsSelfAdjoint H)
    {f : ℝ → ℂ} (hf : Continuous f) :
    ‖cfcC f H (unitSiteVec 0)‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂(specMeasure H hH) := by
  set A := cfc (fun t => (f t).re) H
  set B := cfc (fun t => (f t).im) H
  have hAre : Continuous fun t => (f t).re := Complex.continuous_re.comp hf
  have hBim : Continuous fun t => (f t).im := Complex.continuous_im.comp hf
  have hAsa_sa : IsSelfAdjoint A := cfc_predicate (R := ℝ) (fun t => (f t).re) H
  have hBsa_sa : IsSelfAdjoint B := cfc_predicate (R := ℝ) (fun t => (f t).im) H
  have hAsa : ContinuousLinearMap.adjoint A = A := hAsa_sa
  have hBsa : ContinuousLinearMap.adjoint B = B := hBsa_sa
  have hcomm : A * B = B * A := by
    rw [← cfc_mul _ _ H hAre.continuousOn hBim.continuousOn,
      ← cfc_mul _ _ H hBim.continuousOn hAre.continuousOn]
    exact cfc_congr fun t _ => mul_comm _ _
  have hsq : ContinuousLinearMap.adjoint (cfcC f H) * cfcC f H =
      cfc (fun t => ‖f t‖ ^ 2) H := by
    have hadj : ContinuousLinearMap.adjoint (cfcC f H) = A - I • B := by
      dsimp only [cfcC]
      rw [map_add, map_smulₛₗ, Complex.conj_I, hAsa, hBsa, neg_smul, sub_eq_add_neg]
    rw [hadj]
    dsimp only [cfcC]
    have hexp : (A - I • B) * (A + I • B) = A * A + B * B := by
      refine ContinuousLinearMap.ext fun u => ?_
      change (A - I • B) ((A + I • B) u) = (A * A + B * B) u
      simp only [sub_apply, add_apply, smul_apply, map_add, map_smul,
        mul_apply_eq_comp]
      have hBA : B (A u) = A (B u) := by
        have := congrArg (fun T : EllTwo →L[ℂ] EllTwo => T u) hcomm
        exact this.symm
      rw [hBA, smul_sub, smul_smul, Complex.I_mul_I, neg_smul, one_smul]
      abel
    rw [hexp, ← cfc_mul _ _ H hAre.continuousOn hAre.continuousOn,
      ← cfc_mul _ _ H hBim.continuousOn hBim.continuousOn,
      ← cfc_add (a := H) (fun t => (f t).re * (f t).re) (fun t => (f t).im * (f t).im)
        (hAre.mul hAre).continuousOn (hBim.mul hBim).continuousOn]
    refine cfc_congr fun t _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hinner : ⟪unitSiteVec 0, (cfc (fun t => ‖f t‖ ^ 2) H) (unitSiteVec 0)⟫_ℂ =
      ((‖cfcC f H (unitSiteVec 0)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hsq]
    change ⟪unitSiteVec 0, ContinuousLinearMap.adjoint (cfcC f H) (cfcC f H (unitSiteVec 0))⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    simp [Complex.coe_algebraMap]
  have hnormsq : Continuous fun t => ‖f t‖ ^ 2 := hf.norm.pow 2
  rw [integral_specMeasure_continuous hH hnormsq, hinner, Complex.ofReal_re]

/-- If `g ∈ L²(μ)` (for a probability measure `μ` on `ℝ`) satisfies `∫ g * f ∂μ = 0` for all
`f : C_c(ℝ, ℂ)`, then `g =ᵐ[μ] 0`. -/
private theorem ae_eq_zero_of_forall_integral_Cc_mul_eq_zero (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {g : ℝ → ℂ} (hg : MemLp g 2 μ)
    (horth : ∀ f : C_c(ℝ, ℂ), ∫ t, g t * f t ∂μ = 0) :
    g =ᵐ[μ] 0 := by
  have hg_conj : MemLp (fun t => starRingEnd ℂ (g t)) 2 μ :=
    hg.continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap
  set u : Lp ℂ 2 μ := hg_conj.toLp (fun t => starRingEnd ℂ (g t))
  have hnorm0 : ‖u‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    set ε : ℝ := ‖u‖ / 2
    have hε : 0 < ε := half_pos hpos
    obtain ⟨f_fun, hf_supp, hf_dist, hf_cont, hf_mem⟩ :=
      hg_conj.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num)
        (ENNReal.ofReal_pos.mpr hε).ne'
    let f : C_c(ℝ, ℂ) := ⟨⟨f_fun, hf_cont⟩, hf_supp⟩
    set v : Lp ℂ 2 μ := hf_mem.toLp f_fun
    have hinner_uv : ⟪u, v⟫_ℂ = 0 := by
      rw [L2.inner_def]
      have hae : (fun t => ⟪u t, v t⟫_ℂ) =ᵐ[μ] fun t => g t * f t := by
        filter_upwards [hg_conj.coeFn_toLp, hf_mem.coeFn_toLp] with t ht1 ht2
        rw [ht1, ht2, RCLike.inner_apply, starRingEnd_self_apply, mul_comm]
        rfl
      rw [integral_congr_ae hae]
      exact horth f
    have hdiff_le : ‖u - v‖ ≤ ε := by
      rw [Lp.norm_def]
      have hae : (fun t => (u - v) t) =ᵐ[μ] (fun t => starRingEnd ℂ (g t)) - f_fun := by
        filter_upwards [Lp.coeFn_sub u v, hg_conj.coeFn_toLp, hf_mem.coeFn_toLp] with t hsub h1 h2
        rw [hsub, Pi.sub_apply, Pi.sub_apply]
        exact congrArg₂ (· - ·) h1 h2
      rw [eLpNorm_congr_ae hae]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hf_dist).trans_eq
        (ENNReal.toReal_ofReal hε.le)
    have hsq : ‖u‖ ^ 2 ≤ ‖u‖ * ε := by
      have h1 : ((‖u‖ ^ 2 : ℝ) : ℂ) = ⟪u, u - v⟫_ℂ := by
        rw [inner_sub_right, hinner_uv, sub_zero, inner_self_eq_norm_sq_to_K]
        simp [Complex.coe_algebraMap]
      have h2 : ‖u‖ ^ 2 = ‖⟪u, u - v⟫_ℂ‖ := by
        rw [← h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      rw [h2]
      exact (norm_inner_le_norm u (u - v)).trans
        (mul_le_mul_of_nonneg_left hdiff_le (norm_nonneg _))
    dsimp only [ε] at hsq
    nlinarith [hpos]
  have hu0 : u = 0 := norm_eq_zero.mp hnorm0
  have hconj0 : (fun t => starRingEnd ℂ (g t)) =ᵐ[μ] 0 := by
    filter_upwards [hg_conj.coeFn_toLp, Lp.coeFn_zero ℂ 2 μ] with t h1 h2
    dsimp only [u] at hu0
    rw [← h1, hu0, h2]
  filter_upwards [hconj0] with t ht
  have h0 : starRingEnd ℂ (starRingEnd ℂ (g t)) = starRingEnd ℂ (0 : ℂ) :=
    congrArg (starRingEnd ℂ) ht
  simpa only [starRingEnd_self_apply, map_zero, Pi.zero_apply] using h0

private theorem cfcC_add {H : EllTwo →L[ℂ] EllTwo} (_hH : IsSelfAdjoint H)
    {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    cfcC (fun t => f t + g t) H = cfcC f H + cfcC g H := by
  dsimp only [cfcC]
  have hre : cfc (fun t => (f t + g t).re) H =
      cfc (fun t => (f t).re) H + cfc (fun t => (g t).re) H := by
    simp only [Complex.add_re]
    exact cfc_add (a := H) (fun t => (f t).re) (fun t => (g t).re)
      (Complex.continuous_re.comp hf).continuousOn (Complex.continuous_re.comp hg).continuousOn
  have him : cfc (fun t => (f t + g t).im) H =
      cfc (fun t => (f t).im) H + cfc (fun t => (g t).im) H := by
    simp only [Complex.add_im]
    exact cfc_add (a := H) (fun t => (f t).im) (fun t => (g t).im)
      (Complex.continuous_im.comp hf).continuousOn (Complex.continuous_im.comp hg).continuousOn
  rw [hre, him, smul_add]; abel

private theorem cfcC_smul {H : EllTwo →L[ℂ] EllTwo} (_hH : IsSelfAdjoint H)
    (c : ℂ) {f : ℝ → ℂ} (hf : Continuous f) :
    cfcC (fun t => c * f t) H = c • cfcC f H := by
  have hfre : Continuous fun t => (f t).re := Complex.continuous_re.comp hf
  have hfim : Continuous fun t => (f t).im := Complex.continuous_im.comp hf
  have hre : cfc (fun t => (c * f t).re) H =
      c.re • cfc (fun t => (f t).re) H - c.im • cfc (fun t => (f t).im) H := by
    have h1 : (fun t => (c * f t).re) = fun t => c.re • (f t).re - c.im • (f t).im := by
      funext t; simp [Complex.mul_re]
    rw [h1,
      cfc_sub (fun t => c.re • (f t).re) (fun t => c.im • (f t).im) H
        (continuous_const.mul hfre).continuousOn (continuous_const.mul hfim).continuousOn,
      cfc_smul c.re (fun t => (f t).re) H hfre.continuousOn,
      cfc_smul c.im (fun t => (f t).im) H hfim.continuousOn]
  have him : cfc (fun t => (c * f t).im) H =
      c.re • cfc (fun t => (f t).im) H + c.im • cfc (fun t => (f t).re) H := by
    have h1 : (fun t => (c * f t).im) = fun t => c.re • (f t).im + c.im • (f t).re := by
      funext t; simp [Complex.mul_im]
    rw [h1,
      cfc_add (a := H) (fun t => c.re • (f t).im) (fun t => c.im • (f t).re)
        (continuous_const.mul hfim).continuousOn (continuous_const.mul hfre).continuousOn,
      cfc_smul c.re (fun t => (f t).im) H hfim.continuousOn,
      cfc_smul c.im (fun t => (f t).re) H hfre.continuousOn]
  dsimp only [cfcC]
  rw [hre, him]
  refine ContinuousLinearMap.ext fun u => ?_
  simp only [add_apply, sub_apply, smul_apply, real_smul_ellTwo]
  have hc : c = (c.re : ℂ) + (c.im : ℂ) * I := (Complex.re_add_im c).symm
  conv_rhs => rw [hc]
  simp only [add_smul, smul_add, smul_smul, add_mul]
  have hI2 : (c.im : ℂ) * I * I = -(c.im : ℂ) := by rw [mul_assoc, Complex.I_mul_I]; ring
  have hIcomm : I * (c.im : ℂ) = (c.im : ℂ) * I := mul_comm _ _
  have hIcomm2 : I * (c.re : ℂ) = (c.re : ℂ) * I := mul_comm _ _
  rw [hI2, hIcomm, hIcomm2, neg_smul]
  abel

private theorem cfcC_id_mul {H : EllTwo →L[ℂ] EllTwo} (_hH : IsSelfAdjoint H)
    {f : ℝ → ℂ} (hf : Continuous f) :
    cfcC (fun t : ℝ => (t : ℂ) * f t) H = H * cfcC f H := by
  have hfre : Continuous fun t => (f t).re := Complex.continuous_re.comp hf
  have hfim : Continuous fun t => (f t).im := Complex.continuous_im.comp hf
  have hre : cfc (fun t : ℝ => ((t : ℂ) * f t).re) H = H * cfc (fun t => (f t).re) H := by
    have h1 : (fun t : ℝ => ((t : ℂ) * f t).re) = fun t : ℝ => id t * (f t).re := by
      funext t; simp [Complex.mul_re]
    rw [h1, cfc_mul id (fun t => (f t).re) H continuous_id.continuousOn hfre.continuousOn,
      cfc_id ℝ H]
  have him : cfc (fun t : ℝ => ((t : ℂ) * f t).im) H = H * cfc (fun t => (f t).im) H := by
    have h1 : (fun t : ℝ => ((t : ℂ) * f t).im) = fun t : ℝ => id t * (f t).im := by
      funext t; simp [Complex.mul_im]
    rw [h1, cfc_mul id (fun t => (f t).im) H continuous_id.continuousOn hfim.continuousOn,
      cfc_id ℝ H]
  dsimp only [cfcC]
  rw [hre, him, mul_add, mul_smul_comm]

private theorem inner_unitSiteVec_zero_cfcC {H : EllTwo →L[ℂ] EllTwo} (hH : IsSelfAdjoint H)
    {f : ℝ → ℂ} (hf : Continuous f) :
    ⟪unitSiteVec 0, cfcC f H (unitSiteVec 0)⟫_ℂ = ∫ t, f t ∂(specMeasure H hH) := by
  set μ := specMeasure H hH
  have hfre : Continuous fun t => (f t).re := Complex.continuous_re.comp hf
  have hfim : Continuous fun t => (f t).im := Complex.continuous_im.comp hf
  have hre : ⟪unitSiteVec 0, cfc (fun t => (f t).re) H (unitSiteVec 0)⟫_ℂ =
      ((∫ t, (f t).re ∂μ : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [integral_specMeasure_continuous hH hfre, Complex.ofReal_re]
    · rw [inner_cfc_selfAdjoint_im_zero hH, Complex.ofReal_im]
  have him : ⟪unitSiteVec 0, cfc (fun t => (f t).im) H (unitSiteVec 0)⟫_ℂ =
      ((∫ t, (f t).im ∂μ : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [integral_specMeasure_continuous hH hfim, Complex.ofReal_re]
    · rw [inner_cfc_selfAdjoint_im_zero hH, Complex.ofReal_im]
  have h1 : ⟪unitSiteVec 0, cfcC f H (unitSiteVec 0)⟫_ℂ =
      ((∫ t, (f t).re ∂μ : ℝ) : ℂ) + I * ((∫ t, (f t).im ∂μ : ℝ) : ℂ) := by
    dsimp only [cfcC]
    rw [add_apply, smul_apply,
      inner_add_right, inner_smul_right, hre, him]
  have : IsProbabilityMeasure μ := isProbabilityMeasure_specMeasure hH
  have hbdd_re : Integrable (fun t => (f t).re) μ := by
    have hsup := specMeasure_compl_Icc_eq_zero H hH
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(‖H‖ + 1)) (b := ‖H‖ + 1)).exists_bound_of_continuousOn
      hfre.continuousOn
    refine Integrable.of_bound hfre.aestronglyMeasurable M ?_
    have hae : ∀ᵐ t ∂μ, t ∈ Set.Icc (-(‖H‖ + 1)) (‖H‖ + 1) := by
      rw [ae_iff]; exact hsup
    filter_upwards [hae] with t ht
    exact hM t ht
  have hbdd_im : Integrable (fun t => (f t).im) μ := by
    have hsup := specMeasure_compl_Icc_eq_zero H hH
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(‖H‖ + 1)) (b := ‖H‖ + 1)).exists_bound_of_continuousOn
      hfim.continuousOn
    refine Integrable.of_bound hfim.aestronglyMeasurable M ?_
    have hae : ∀ᵐ t ∂μ, t ∈ Set.Icc (-(‖H‖ + 1)) (‖H‖ + 1) := by
      rw [ae_iff]; exact hsup
    filter_upwards [hae] with t ht
    exact hM t ht
  have hInt_re : Integrable (fun t => ((f t).re : ℂ)) μ :=
    Complex.ofRealCLM.integrable_comp hbdd_re
  have hInt_im : Integrable (fun t => I * ((f t).im : ℂ)) μ :=
    (Complex.ofRealCLM.integrable_comp hbdd_im).const_mul I
  have hre_int : ((∫ t, (f t).re ∂μ : ℝ) : ℂ) = ∫ t, ((f t).re : ℂ) ∂μ :=
    (Complex.ofRealCLM.integral_comp_comm hbdd_re).symm
  have him_int : ((∫ t, (f t).im ∂μ : ℝ) : ℂ) = ∫ t, ((f t).im : ℂ) ∂μ :=
    (Complex.ofRealCLM.integral_comp_comm hbdd_im).symm
  rw [h1, hre_int, him_int, ← integral_const_mul, ← integral_add hInt_re hInt_im]
  congr 1; funext t
  have := (Complex.re_add_im (f t)).symm
  simpa [mul_comm] using this.symm

private theorem almostMathieuCLM_unitSiteVec_three_term (α coupling θ : ℝ) (k : ℤ) :
    almostMathieuCLM α coupling θ (unitSiteVec k) =
      unitSiteVec (k + 1) + unitSiteVec (k - 1) +
        ((almostMathieuPotential α coupling θ k : ℝ) : ℂ) • unitSiteVec k := by
  ext n
  rw [almostMathieuCLM_apply]
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    unitSiteVec_apply, almostMathieuPotential]
  have h1 : (if n + 1 = k then (1 : ℂ) else 0) = if n = k - 1 then 1 else 0 := by
    split_ifs <;> first | rfl | omega
  have h2 : (if n - 1 = k then (1 : ℂ) else 0) = if n = k + 1 then 1 else 0 := by
    split_ifs <;> first | rfl | omega
  have h3 : ((2 * coupling * Real.cos (2 * Real.pi * (θ + (n : ℝ) * α)) : ℝ) : ℂ) *
        (if n = k then 1 else 0) =
      ((2 * coupling * Real.cos (2 * Real.pi * (θ + (k : ℝ) * α)) : ℝ) : ℂ) *
        (if n = k then 1 else 0) := by
    split_ifs with h
    · subst h; rfl
    · simp
  rw [h1, h2, h3]; ring

/-- Riesz representation of the site functional `f ↦ ⟪δ_k, cfcC f H δ_0⟫_ℂ` in
`L²(specMeasure H hH)` with `L²`-norm `≤ 1`. -/
private theorem exists_specMeasure_site_repr (H : EllTwo →L[ℂ] EllTwo) (hH : IsSelfAdjoint H)
    (k : ℤ) :
    ∃ u_k : Lp ℂ 2 (specMeasure H hH), ‖u_k‖ ≤ 1 ∧
      ∀ f : C_c(ℝ, ℂ),
        ∫ t, starRingEnd ℂ (u_k t) * f t ∂(specMeasure H hH) =
          ⟪unitSiteVec k, cfcC (f : ℝ → ℂ) H (unitSiteVec 0)⟫_ℂ := by
  classical
  set μ := specMeasure H hH
  have : IsProbabilityMeasure μ := isProbabilityMeasure_specMeasure hH
  have hmemCc : ∀ f : C_c(ℝ, ℂ), MemLp (f : ℝ → ℂ) 2 μ := fun f => by
    obtain ⟨C, hC⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
    exact MemLp.of_bound f.continuous.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  let ι : C_c(ℝ, ℂ) →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun f => (hmemCc f).toLp (f : ℝ → ℂ)
      map_add' := fun f g => (hmemCc f).toLp_add (hmemCc g)
      map_smul' := fun c f => (hmemCc f).toLp_const_smul c }
  have hnorm_ι : ∀ f : C_c(ℝ, ℂ), ‖ι f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂μ := fun f => by
    have h1 : ((‖ι f‖ ^ 2 : ℝ) : ℂ) = ⟪ι f, ι f⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; simp [Complex.coe_algebraMap]
    have h2 : ⟪ι f, ι f⟫_ℂ = ∫ t, ((‖f t‖ ^ 2 : ℝ) : ℂ) ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hmemCc f).coeFn_toLp] with t ht
      dsimp only [ι, LinearMap.coe_mk, AddHom.coe_mk]
      rw [ht, inner_self_eq_norm_sq_to_K]; simp [Complex.coe_algebraMap]
    have hofR : (∫ t, ((‖f t‖ ^ 2 : ℝ) : ℂ) ∂μ) = ((∫ t, ‖f t‖ ^ 2 ∂μ : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm ((hmemCc f).norm).integrable_sq
    rw [h2, hofR] at h1
    exact_mod_cast h1
  have hnorm_cfcC : ∀ f : C_c(ℝ, ℂ), ‖cfcC (f : ℝ → ℂ) H (unitSiteVec 0)‖ = ‖ι f‖ := fun f => by
    have hf_cont : Continuous (f : ℝ → ℂ) := f.continuous
    have hsq : ‖cfcC (f : ℝ → ℂ) H (unitSiteVec 0)‖ ^ 2 = ‖ι f‖ ^ 2 := by
      rw [cfcC_norm_sq_unitSiteVec_zero hH hf_cont, hnorm_ι f]
    nlinarith [norm_nonneg (cfcC (f : ℝ → ℂ) H (unitSiteVec 0)), norm_nonneg (ι f)]
  set S : Submodule ℂ (Lp ℂ 2 μ) := LinearMap.range ι
  have hwd : ∀ f₁ f₂ : C_c(ℝ, ℂ), ι f₁ = ι f₂ →
      ⟪unitSiteVec k, cfcC (f₁ : ℝ → ℂ) H (unitSiteVec 0)⟫_ℂ =
        ⟪unitSiteVec k, cfcC (f₂ : ℝ → ℂ) H (unitSiteVec 0)⟫_ℂ := fun f₁ f₂ hEq => by
    have h0 : ‖cfcC ((f₁ - f₂ : C_c(ℝ, ℂ)) : ℝ → ℂ) H (unitSiteVec 0)‖ = 0 := by
      rw [hnorm_cfcC (f₁ - f₂), map_sub, hEq, sub_self, norm_zero]
    have hsub : cfcC ((f₁ - f₂ : C_c(ℝ, ℂ)) : ℝ → ℂ) H =
        cfcC (f₁ : ℝ → ℂ) H - cfcC (f₂ : ℝ → ℂ) H := by
      have hrew : ((f₁ - f₂ : C_c(ℝ, ℂ)) : ℝ → ℂ) = fun t => f₁ t + (-1 : ℂ) * f₂ t := by
        funext t; simp [sub_eq_add_neg]
      have hf1 : Continuous (f₁ : ℝ → ℂ) := f₁.continuous
      have hf2 : Continuous (f₂ : ℝ → ℂ) := f₂.continuous
      have hnegf2 : Continuous fun t => (-1 : ℂ) * f₂ t := continuous_const.mul hf2
      rw [hrew, cfcC_add hH hf1 hnegf2, cfcC_smul hH (-1) hf2]
      refine ContinuousLinearMap.ext fun u => ?_
      simp only [add_apply, smul_apply, neg_smul, one_smul, sub_eq_add_neg, neg_apply]
    rw [hsub, sub_apply, norm_eq_zero, sub_eq_zero] at h0
    rw [h0]
  let φ_lin : S →ₗ[ℂ] ℂ :=
    { toFun := fun y => ⟪unitSiteVec k, cfcC (y.2.choose : ℝ → ℂ) H (unitSiteVec 0)⟫_ℂ
      map_add' := fun y₁ y₂ => by
        have hc1 : ι y₁.2.choose = y₁.1 := y₁.2.choose_spec
        have hc2 : ι y₂.2.choose = y₂.1 := y₂.2.choose_spec
        have hc12 : ι (y₁ + y₂).2.choose = ι (y₁.2.choose + y₂.2.choose) := by
          rw [map_add, hc1, hc2]; exact (y₁ + y₂).2.choose_spec
        rw [hwd _ _ hc12]
        have hadd : cfcC ((y₁.2.choose + y₂.2.choose : C_c(ℝ, ℂ)) : ℝ → ℂ) H =
            cfcC (y₁.2.choose : ℝ → ℂ) H + cfcC (y₂.2.choose : ℝ → ℂ) H :=
          cfcC_add hH (show Continuous (y₁.2.choose : ℝ → ℂ) from y₁.2.choose.continuous)
            (show Continuous (y₂.2.choose : ℝ → ℂ) from y₂.2.choose.continuous)
        rw [hadd, add_apply, inner_add_right]
      map_smul' := fun c y => by
        have hc : ι y.2.choose = y.1 := y.2.choose_spec
        have hcy : ι (c • y).2.choose = ι (c • y.2.choose) := by
          rw [map_smul, hc]; exact (c • y).2.choose_spec
        rw [hwd _ _ hcy]
        have hsm : cfcC ((c • y.2.choose : C_c(ℝ, ℂ)) : ℝ → ℂ) H =
            c • cfcC (y.2.choose : ℝ → ℂ) H :=
          cfcC_smul hH c (show Continuous (y.2.choose : ℝ → ℂ) from y.2.choose.continuous)
        rw [hsm, smul_apply, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
  have hφ_bd : ∀ y : S, ‖φ_lin y‖ ≤ 1 * ‖y‖ := fun y => by
    dsimp only [φ_lin, LinearMap.coe_mk, AddHom.coe_mk]
    calc ‖⟪unitSiteVec k, cfcC (y.2.choose : ℝ → ℂ) H (unitSiteVec 0)⟫_ℂ‖
        ≤ ‖unitSiteVec k‖ * ‖cfcC (y.2.choose : ℝ → ℂ) H (unitSiteVec 0)‖ := norm_inner_le_norm _ _
      _ = 1 * ‖ι y.2.choose‖ := by rw [norm_unitSiteVec, hnorm_cfcC]
      _ = 1 * ‖y‖ := by rw [y.2.choose_spec]; rfl
  let φ : StrongDual ℂ S := φ_lin.mkContinuous 1 hφ_bd
  have hφ_norm : ‖φ‖ ≤ 1 := LinearMap.mkContinuous_norm_le φ_lin zero_le_one hφ_bd
  obtain ⟨Ψ, hΨ_ext, hΨ_norm⟩ := exists_extension_norm_eq S φ
  let u_k : Lp ℂ 2 μ := (InnerProductSpace.toDual ℂ (Lp ℂ 2 μ)).symm Ψ
  refine ⟨u_k, ?_, fun f => ?_⟩
  · rw [show ‖u_k‖ = ‖Ψ‖ from LinearIsometryEquiv.norm_map _ Ψ, hΨ_norm]; exact hφ_norm
  · have hinner : ⟪u_k, ι f⟫_ℂ = ⟪unitSiteVec k, cfcC (f : ℝ → ℂ) H (unitSiteVec 0)⟫_ℂ := by
      have hdual : ⟪u_k, ι f⟫_ℂ = Ψ (ι f) := by
        change InnerProductSpace.toDual ℂ (Lp ℂ 2 μ) u_k (ι f) = Ψ (ι f)
        simp [u_k]
      rw [hdual]
      let y : S := ⟨ι f, ⟨f, rfl⟩⟩
      have hext := hΨ_ext y
      rw [hext]
      exact hwd y.2.choose f y.2.choose_spec
    rw [← hinner, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hmemCc f).coeFn_toLp] with t ht
    dsimp only [ι, LinearMap.coe_mk, AddHom.coe_mk]
    rw [ht, RCLike.inner_apply, mul_comm]

/-- Tonelli polynomial growth bound: any sequence `u_Lp : ℤ → Lp ℂ 2 μ` with `‖u_Lp k‖ ≤ 1`
satisfies `‖conj (u_Lp k E)‖ ≤ C_u * (1 + |k|)` for `μ`-a.e. `E`. -/
private theorem ae_poly_growth_of_L2_unit_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (u_Lp : ℤ → Lp ℂ 2 μ) (hu_norm : ∀ k : ℤ, ‖u_Lp k‖ ≤ 1) :
    ∀ᵐ (E : ℝ) ∂μ, ∃ C_u > 0, ∀ k : ℤ,
      ‖starRingEnd ℂ (u_Lp k E)‖ ≤ C_u * (1 + |(k : ℝ)|) := by
  let v : ℤ → ℝ → ℂ := fun k t => starRingEnd ℂ (u_Lp k t)
  have hv_mem : ∀ k : ℤ, MemLp (v k) 2 μ := fun k =>
    (Lp.memLp (u_Lp k)).continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap
  let w : ℤ → ℝ → ℝ≥0∞ := fun k E =>
    ENNReal.ofReal (‖v k E‖ ^ 2 / (1 + |(k : ℝ)|) ^ 2)
  have hw_meas : ∀ k : ℤ, AEMeasurable (w k) μ := fun k => by
    have hcont_w : Continuous fun x : ℝ => ENNReal.ofReal (x ^ 2 / (1 + |(k : ℝ)|) ^ 2) :=
      ENNReal.continuous_ofReal.comp ((continuous_pow 2).div_const _)
    exact hcont_w.measurable.comp_aemeasurable (hv_mem k).aestronglyMeasurable.norm.aemeasurable
  have hlint_vk : ∀ k : ℤ, ∫⁻ E, ENNReal.ofReal (‖v k E‖ ^ 2) ∂μ ≤ 1 := fun k => by
    have hInt : Integrable (fun E => ‖v k E‖ ^ 2) μ := (hv_mem k).norm.integrable_sq
    have hsq : ∫ E, ‖v k E‖ ^ 2 ∂μ = ‖u_Lp k‖ ^ 2 := by
      have h1 : ((‖u_Lp k‖ ^ 2 : ℝ) : ℂ) = ⟪u_Lp k, u_Lp k⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K]; simp [Complex.coe_algebraMap]
      have h2 : ⟪u_Lp k, u_Lp k⟫_ℂ = ∫ E, ((‖v k E‖ ^ 2 : ℝ) : ℂ) ∂μ := by
        rw [L2.inner_def]
        congr 1; funext E
        rw [inner_self_eq_norm_sq_to_K]
        simp [v, Complex.coe_algebraMap]
      have hofR : (∫ E, ((‖v k E‖ ^ 2 : ℝ) : ℂ) ∂μ) = ((∫ E, ‖v k E‖ ^ 2 ∂μ : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm hInt
      rw [h2, hofR] at h1
      exact (Complex.ofReal_injective h1).symm
    rw [← ofReal_integral_eq_lintegral_ofReal hInt
        (Filter.Eventually.of_forall fun _ => sq_nonneg _),
      hsq]
    have hle : ‖u_Lp k‖ ^ 2 ≤ 1 := by
      nlinarith [hu_norm k, norm_nonneg (u_Lp k)]
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq ENNReal.ofReal_one
  have hsum_fin : (∫⁻ E, ∑' k : ℤ, w k E ∂μ) < ⊤ := by
    rw [lintegral_tsum hw_meas]
    have hterm : ∀ k : ℤ, (∫⁻ E, w k E ∂μ) ≤ ENNReal.ofReal (1 / (1 + |(k : ℝ)|) ^ 2) := fun k => by
      have hpull : (fun E => w k E) =
          fun E => ENNReal.ofReal (1 / (1 + |(k : ℝ)|) ^ 2) * ENNReal.ofReal (‖v k E‖ ^ 2) := by
        funext E; dsimp only [w]
        rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div]
      rw [hpull, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ENNReal.ofReal (1 / (1 + |(k : ℝ)|) ^ 2) * ∫⁻ E, ENNReal.ofReal (‖v k E‖ ^ 2) ∂μ
          ≤ ENNReal.ofReal (1 / (1 + |(k : ℝ)|) ^ 2) * 1 := by gcongr; exact hlint_vk k
        _ = ENNReal.ofReal (1 / (1 + |(k : ℝ)|) ^ 2) := mul_one _
    refine lt_of_le_of_lt (tsum_le_tsum hterm) ?_
    have hsumR : Summable fun k : ℤ => 1 / (1 + |(k : ℝ)|) ^ 2 := by
      have hnat : Summable fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
        have h2 : Summable fun n : ℕ => ((n : ℝ) ^ 2)⁻¹ :=
          Real.summable_nat_pow_inv.mpr one_lt_two
        simpa [one_div] using (summable_nat_add_iff 1).mpr h2
      have hpos : Summable fun n : ℕ => 1 / (1 + |(n : ℝ)|) ^ 2 :=
        hnat.congr fun n => by
          rw [abs_of_nonneg (Nat.cast_nonneg n)]; push_cast; ring_nf
      exact summable_int_iff_summable_nat_and_neg.mpr
        ⟨by simpa using hpos, by simpa [abs_neg] using hpos⟩
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsumR]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hw_meas) hsum_fin.ne] with E hE
  refine ⟨Real.sqrt (∑' k : ℤ, w k E).toReal + 1, by positivity, fun k => ?_⟩
  have hle_enn : w k E ≤ ∑' j : ℤ, w j E := le_tsum (fun j : ℤ => w j E) k
  have hle_R : ‖v k E‖ ^ 2 / (1 + |(k : ℝ)|) ^ 2 ≤ (∑' j : ℤ, w j E).toReal := by
    have := ENNReal.toReal_mono hE.ne hle_enn
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hsq_le : ‖v k E‖ ^ 2 ≤ (∑' j : ℤ, w j E).toReal * (1 + |(k : ℝ)|) ^ 2 :=
    (div_le_iff₀ (by positivity)).mp hle_R
  have hsqrt : ‖v k E‖ ≤ Real.sqrt (∑' j : ℤ, w j E).toReal * (1 + |(k : ℝ)|) := by
    have h1 := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul ENNReal.toReal_nonneg,
      Real.sqrt_sq (by positivity)] at h1
    exact h1
  have hpos1 : 0 ≤ 1 + |(k : ℝ)| := by positivity
  nlinarith [hsqrt, hpos1]

/-- Per-site Schrödinger equation for the Schnol–Berezanskii spectral representation. -/
private theorem schnol_schrodinger_ae_k (α coupling θ : ℝ)
    (u_Lp : ℤ → Lp ℂ 2 (specMeasure (almostMathieuCLM α coupling θ)
      (isSelfAdjoint_almostMathieuCLM α coupling θ)))
    (hu_int : ∀ (k : ℤ) (f : C_c(ℝ, ℂ)),
      ∫ t, starRingEnd ℂ (u_Lp k t) * f t ∂(specMeasure (almostMathieuCLM α coupling θ)
        (isSelfAdjoint_almostMathieuCLM α coupling θ)) =
        ⟪unitSiteVec k, cfcC (f : ℝ → ℂ) (almostMathieuCLM α coupling θ) (unitSiteVec 0)⟫_ℂ)
    (k : ℤ) :
    ∀ᵐ (E : ℝ) ∂(specMeasure (almostMathieuCLM α coupling θ)
        (isSelfAdjoint_almostMathieuCLM α coupling θ)),
      starRingEnd ℂ (u_Lp (k + 1) E) + starRingEnd ℂ (u_Lp (k - 1) E) +
          ((almostMathieuPotential α coupling θ k : ℝ) : ℂ) * starRingEnd ℂ (u_Lp k E) =
        (E : ℂ) * starRingEnd ℂ (u_Lp k E) := by
  let H := almostMathieuCLM α coupling θ
  have hH : IsSelfAdjoint H := isSelfAdjoint_almostMathieuCLM α coupling θ
  let μ := specMeasure H hH
  have : IsProbabilityMeasure μ := isProbabilityMeasure_specMeasure hH
  have hmemCc : ∀ f : C_c(ℝ, ℂ), MemLp (f : ℝ → ℂ) 2 μ := fun f => by
    obtain ⟨C, hC⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
    exact MemLp.of_bound f.continuous.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  let v : ℤ → ℝ → ℂ := fun j t => starRingEnd ℂ (u_Lp j t)
  have hv_mem : ∀ j : ℤ, MemLp (v j) 2 μ := fun j =>
    (Lp.memLp (u_Lp j)).continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap
  have hv_int : ∀ (j : ℤ) (f : C_c(ℝ, ℂ)),
      ∫ t, v j t * f t ∂μ = ⟪unitSiteVec j, cfcC (f : ℝ → ℂ) H (unitSiteVec 0)⟫_ℂ :=
    fun j f => hu_int j f
  have hspec_ae : ∀ᵐ (E : ℝ) ∂μ, (E : ℂ) ∈ spectrum ℂ H := by
    have hspecR : ∀ᵐ (E : ℝ) ∂μ, E ∈ spectrum ℝ H := by
      rw [ae_iff]; exact specMeasure_compl_spectrum_eq_zero hH
    filter_upwards [hspecR] with E hE
    simpa using (spectrum.algebraMap_mem_iff ℂ).mpr hE
  have hEv_mem : MemLp (fun t : ℝ => (t : ℂ) * v k t) 2 μ := by
    have hae_bd : ∀ᵐ (t : ℝ) ∂μ, ‖(t : ℂ) * v k t‖ ≤ ‖((‖H‖ : ℝ) : ℂ) * v k t‖ := by
      filter_upwards [hspec_ae] with t ht
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg H)]
      have hle : |t| ≤ ‖H‖ := by
        have h1 : ‖(t : ℂ)‖ ≤ ‖H‖ := spectrum.norm_le_norm_of_mem ht
        simpa only [Complex.norm_real, Real.norm_eq_abs] using h1
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    exact ((hv_mem k).const_mul ((‖H‖ : ℝ) : ℂ)).norm.mono'
      (Complex.continuous_ofReal.aestronglyMeasurable.mul (hv_mem k).aestronglyMeasurable) hae_bd
  have hVk : MemLp (fun t : ℝ => ((almostMathieuPotential α coupling θ k : ℝ) : ℂ) * v k t) 2 μ :=
    (hv_mem k).const_mul _
  have hdiff_mem : MemLp (fun t : ℝ => v (k + 1) t + v (k - 1) t +
      ((almostMathieuPotential α coupling θ k : ℝ) : ℂ) * v k t - (t : ℂ) * v k t) 2 μ :=
    (((hv_mem (k + 1)).add (hv_mem (k - 1))).add hVk).sub hEv_mem
  have hzero : (fun t : ℝ => v (k + 1) t + v (k - 1) t +
      ((almostMathieuPotential α coupling θ k : ℝ) : ℂ) * v k t - (t : ℂ) * v k t) =ᵐ[μ] 0 := by
    refine ae_eq_zero_of_forall_integral_Cc_mul_eq_zero μ hdiff_mem fun f => ?_
    let tf_fun : ℝ → ℂ := fun t => (t : ℂ) * f t
    have htf_cont : Continuous tf_fun := Complex.continuous_ofReal.mul f.continuous
    have htf_supp : HasCompactSupport tf_fun := f.hasCompactSupport.mul_left
    let tf : C_c(ℝ, ℂ) := ⟨⟨tf_fun, htf_cont⟩, htf_supp⟩
    have hint_p : Integrable (fun t : ℝ => v (k + 1) t * f t) μ :=
      (hv_mem (k + 1)).integrable_mul (hmemCc f)
    have hint_m : Integrable (fun t : ℝ => v (k - 1) t * f t) μ :=
      (hv_mem (k - 1)).integrable_mul (hmemCc f)
    have hint_V : Integrable
        (fun t : ℝ => (((almostMathieuPotential α coupling θ k : ℝ) : ℂ) * v k t) * f t) μ :=
      hVk.integrable_mul (hmemCc f)
    have hint_E : Integrable (fun t : ℝ => ((t : ℂ) * v k t) * f t) μ :=
      hEv_mem.integrable_mul (hmemCc f)
    have hint_pm : Integrable (fun t : ℝ => v (k + 1) t * f t + v (k - 1) t * f t) μ :=
      hint_p.add hint_m
    have hint_pmV : Integrable (fun t : ℝ => v (k + 1) t * f t + v (k - 1) t * f t +
        (((almostMathieuPotential α coupling θ k : ℝ) : ℂ) * v k t) * f t) μ :=
      hint_pm.add hint_V
    have hrew : (fun t : ℝ => (v (k + 1) t + v (k - 1) t +
          ((almostMathieuPotential α coupling θ k : ℝ) : ℂ) * v k t - (t : ℂ) * v k t) * f t) =
        fun t : ℝ => (v (k + 1) t * f t + v (k - 1) t * f t +
          (((almostMathieuPotential α coupling θ k : ℝ) : ℂ) * v k t) * f t) -
          ((t : ℂ) * v k t) * f t := by
      funext t; ring
    rw [hrew, integral_sub hint_pmV hint_E,
      integral_add hint_pm hint_V, integral_add hint_p hint_m]
    have hV_pull : (∫ t : ℝ,
          (((almostMathieuPotential α coupling θ k : ℝ) : ℂ) * v k t) * f t ∂μ) =
        ((almostMathieuPotential α coupling θ k : ℝ) : ℂ) * ∫ t : ℝ, v k t * f t ∂μ := by
      rw [← integral_const_mul]; congr 1; funext t; ring
    have hE_eq : (∫ t : ℝ, ((t : ℂ) * v k t) * f t ∂μ) =
        ⟪unitSiteVec k, H (cfcC (f : ℝ → ℂ) H (unitSiteVec 0))⟫_ℂ := by
      have h1 : (fun t : ℝ => ((t : ℂ) * v k t) * f t) = fun t : ℝ => v k t * tf t := by
        funext t; dsimp only [tf, tf_fun, CompactlySupportedContinuousMap.coe_mk,
          ContinuousMap.coe_mk]; ring
      rw [h1, hv_int k tf]
      have htf_eq : (tf : ℝ → ℂ) = fun t : ℝ => (t : ℂ) * f t := rfl
      have h2 : cfcC (tf : ℝ → ℂ) H = H * cfcC (f : ℝ → ℂ) H := by
        rw [htf_eq]; exact cfcC_id_mul hH (show Continuous (f : ℝ → ℂ) from f.continuous)
      rw [h2]; rfl
    rw [hV_pull, hE_eq, hv_int (k + 1) f, hv_int (k - 1) f, hv_int k f]
    have hadj : ⟪unitSiteVec k, H (cfcC (f : ℝ → ℂ) H (unitSiteVec 0))⟫_ℂ =
        ⟪H (unitSiteVec k), cfcC (f : ℝ → ℂ) H (unitSiteVec 0)⟫_ℂ := by
      have h1 := ContinuousLinearMap.adjoint_inner_right H (unitSiteVec k)
        (cfcC (f : ℝ → ℂ) H (unitSiteVec 0))
      have hHsa : ContinuousLinearMap.adjoint H = H := hH
      rwa [hHsa] at h1
    have hthree : H (unitSiteVec k) =
        unitSiteVec (k + 1) + unitSiteVec (k - 1) +
          ((almostMathieuPotential α coupling θ k : ℝ) : ℂ) • unitSiteVec k :=
      almostMathieuCLM_unitSiteVec_three_term α coupling θ k
    rw [hadj, hthree, inner_add_left, inner_add_left, inner_smul_left, Complex.conj_ofReal,
      sub_self]
  filter_upwards [hzero] with t ht
  exact sub_eq_zero.mp ht

/-- **Schnol–Berezanskii Generalized Eigenfunction Expansion:** for `specMeasure (H_{α, λ, θ})`-a.e.
energy `E`, `(E : ℂ) ∈ spectrum ℂ (H_{α, λ, θ})` and there exists a polynomially bounded generalized
eigenfunction `u : ℤ → ℂ` solving `IsAMSolution α λ θ E u` with `u 0 = 1` and
`‖u k‖ ≤ C_u * (1 + |k|)`. -/
private theorem schnol_berezanskii_ae (α coupling θ : ℝ) :
    ∀ᵐ (E : ℝ) ∂(specMeasure (almostMathieuCLM α coupling θ)
        (isSelfAdjoint_almostMathieuCLM α coupling θ)),
      (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM α coupling θ) ∧
      ∃ u : ℤ → ℂ, IsAMSolution α coupling θ E u ∧ u 0 = 1 ∧
        ∃ C_u > 0, ∀ k : ℤ, ‖u k‖ ≤ C_u * (1 + |(k : ℝ)|) := by
  classical
  set H := almostMathieuCLM α coupling θ
  have hH : IsSelfAdjoint H := isSelfAdjoint_almostMathieuCLM α coupling θ
  set μ := specMeasure H hH
  have : IsProbabilityMeasure μ := isProbabilityMeasure_specMeasure hH
  have hmemCc : ∀ f : C_c(ℝ, ℂ), MemLp (f : ℝ → ℂ) 2 μ := fun f => by
    obtain ⟨C, hC⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
    exact MemLp.of_bound f.continuous.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  choose u_Lp hu_norm hu_int using fun k : ℤ => exists_specMeasure_site_repr H hH k
  let v : ℤ → ℝ → ℂ := fun k t => starRingEnd ℂ (u_Lp k t)
  have hv_mem : ∀ k : ℤ, MemLp (v k) 2 μ := fun k =>
    (Lp.memLp (u_Lp k)).continuousLinearMap_comp Complex.conjCLE.toContinuousLinearMap
  have hv_int : ∀ (k : ℤ) (f : C_c(ℝ, ℂ)),
      ∫ t, v k t * f t ∂μ = ⟪unitSiteVec k, cfcC (f : ℝ → ℂ) H (unitSiteVec 0)⟫_ℂ :=
    fun k f => hu_int k f
  -- (1) Support: `(E : ℂ) ∈ spectrum ℂ H` for `μ`-a.e. `E`.
  have hspec_ae : ∀ᵐ (E : ℝ) ∂μ, (E : ℂ) ∈ spectrum ℂ H := by
    have hspecR : ∀ᵐ (E : ℝ) ∂μ, E ∈ spectrum ℝ H := by
      rw [ae_iff]; exact specMeasure_compl_spectrum_eq_zero hH
    filter_upwards [hspecR] with E hE
    simpa using (spectrum.algebraMap_mem_iff ℂ).mpr hE
  -- (2) Normalization: `v 0 =ᵐ[μ] 1`.
  have hv0_ae : ∀ᵐ (E : ℝ) ∂μ, v 0 E = 1 := by
    have hdiff : (fun t => v 0 t - 1) =ᵐ[μ] 0 := by
      refine ae_eq_zero_of_forall_integral_Cc_mul_eq_zero μ
        ((hv_mem 0).sub (memLp_const 1)) fun f => ?_
      have hint1 : Integrable (fun t => v 0 t * f t) μ :=
        (hv_mem 0).integrable_mul (hmemCc f)
      have hint2 : Integrable (fun t => (f t : ℂ)) μ := (hmemCc f).integrable one_le_two
      have hrew : (fun t => (v 0 t - 1) * f t) = fun t => v 0 t * f t - f t := by
        funext t; ring
      rw [hrew, integral_sub hint1 hint2, hv_int 0 f,
        inner_unitSiteVec_zero_cfcC hH (show Continuous (f : ℝ → ℂ) from f.continuous), sub_self]
    filter_upwards [hdiff] with t ht
    exact sub_eq_zero.mp ht
  -- (3) Schrödinger equation: for each `k : ℤ`, `v (k + 1) + v (k - 1) + V_k * v k =ᵐ[μ] E * v k`.
  have hschrod_ae : ∀ᵐ (E : ℝ) ∂μ, IsAMSolution α coupling θ E (fun k => v k E) := by
    filter_upwards [ae_all_iff.mpr fun k => schnol_schrodinger_ae_k α coupling θ u_Lp hu_int k]
      with E hE k
    simpa [almostMathieuPotential] using hE k
  have hpoly_ae : ∀ᵐ (E : ℝ) ∂μ, ∃ C_u > 0, ∀ k : ℤ, ‖v k E‖ ≤ C_u * (1 + |(k : ℝ)|) :=
    ae_poly_growth_of_L2_unit_bound μ u_Lp hu_norm
  filter_upwards [hspec_ae, hv0_ae, hschrod_ae, hpoly_ae] with E hspec hv0 hsol hpoly
  exact ⟨hspec, fun k => v k E, hsol, hv0, hpoly⟩

end SchnolBerezanskii

/-! ## Section 5: Dual Eigenfunction to Analytic Reducibility (Piece 2) -/

section Piece2_DualEigenfunctionToFourierDecay

/-- Exponential decay of Fourier coefficients of a `1`-periodic function holomorphic on
`{|Im w| < δ}` via Cauchy rectangle contour shifting. -/
private theorem norm_periodicFourier_le_of_strip {f : ℂ → ℂ} {δ η M : ℝ}
    (hη : 0 < η) (hηδ : η < δ) (_hM : 0 ≤ M)
    (hdiff : DifferentiableOn ℂ f {w : ℂ | |w.im| < δ})
    (hper : ∀ w : ℂ, |w.im| < δ → f (w + 1) = f w)
    (hbd : ∀ w : ℂ, w.re ∈ Set.Icc (0 : ℝ) 1 → |w.im| ≤ η → ‖f w‖ ≤ M)
    (k : ℤ) :
    ‖∫ x in (0 : ℝ)..1, f (x : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (x : ℂ))‖ ≤
      M * Real.exp (-2 * Real.pi * η * |(k : ℝ)|) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, abs_zero,
      Real.exp_zero]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := M) (f := fun x : ℝ => f (x : ℂ)) fun x hx => by
        rw [Set.uIoc_of_le zero_le_one] at hx
        exact hbd (x : ℂ) ⟨hx.1.le, hx.2⟩ (by simp [hη.le])
    simpa using h1
  · set y : ℝ := if 0 < k then -η else η
    have hy_abs : |y| = η := by
      dsimp only [y]; split_ifs <;> simp [abs_of_pos hη]
    have hky : -2 * Real.pi * (k : ℝ) * y = 2 * Real.pi * η * |(k : ℝ)| := by
      dsimp only [y]
      split_ifs with hpos
      · have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hpos
        rw [abs_of_pos hkR]; ring
      · have hkR : (k : ℝ) < 0 := by
          have : k < 0 := lt_of_le_of_ne (not_lt.mp hpos) hk0
          exact_mod_cast this
        rw [abs_of_neg hkR]; ring
    set g : ℂ → ℂ := fun w => f w * Complex.exp (-2 * Real.pi * I * (k : ℂ) * w)
    have hg_diff : DifferentiableOn ℂ g {w : ℂ | |w.im| < δ} :=
      hdiff.mul (Differentiable.differentiableOn
        (Complex.differentiable_exp.comp (differentiable_const _ |>.mul differentiable_id)))
    have hg_per : ∀ w : ℂ, |w.im| < δ → g (w + 1) = g w := by
      intro w hw
      dsimp only [g]
      rw [hper w hw]
      congr 1
      rw [mul_add, mul_one, Complex.exp_add]
      have hexp1 : Complex.exp (-2 * Real.pi * I * (k : ℂ)) = 1 := by
        rw [show (-2 * Real.pi * I * (k : ℂ)) = ((-k : ℤ) : ℂ) * (2 * Real.pi * I) by
          push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I (-k)
      rw [hexp1, mul_one]
    have hrect_sub : Set.uIcc (0 : ℝ) 1 ×ℂ Set.uIcc (0 : ℝ) y ⊆ {w : ℂ | |w.im| < δ} := by
      intro w hw
      have him : |w.im| ≤ η := by
        rcases le_or_gt 0 y with hy0 | hy0
        · rw [Set.uIcc_of_le hy0] at hw
          have hyeq : y = η := by have := abs_of_nonneg hy0; linarith
          rw [abs_of_nonneg hw.2.1]; linarith [hw.2.2]
        · rw [Set.uIcc_of_ge hy0.le] at hw
          have hyeq : y = -η := by have := abs_of_neg hy0; linarith
          rw [abs_of_nonpos hw.2.2]; linarith [hw.2.1]
      exact lt_of_le_of_lt him hηδ
    have hzero := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable g
      (0 : ℂ) ((1 : ℝ) + (y : ℂ) * I) ∅ Set.countable_empty
      (hg_diff.continuousOn.mono (by simpa using hrect_sub))
      (fun w hw => (hg_diff.differentiableAt
        ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds
          (hrect_sub ⟨Set.Ioo_subset_Icc_self (by simpa using hw.1.1),
            Set.Ioo_subset_Icc_self (by simpa using hw.1.2)⟩))))
    simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, mul_one,
      sub_zero, add_zero, Complex.add_im, Complex.mul_im, zero_add, Complex.ofReal_zero,
      Complex.ofReal_one, Complex.one_re, Complex.one_im] at hzero
    have hvert : (∫ s in (0 : ℝ)..y, g (1 + (s : ℂ) * I)) =
        ∫ s in (0 : ℝ)..y, g ((s : ℂ) * I) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      have hs_im : |((s : ℂ) * I).im| < δ := by
        have hmem : ((s : ℂ) * I) ∈ Set.uIcc (0 : ℝ) 1 ×ℂ Set.uIcc (0 : ℝ) y :=
          ⟨by simp, by simpa using hs⟩
        exact hrect_sub hmem
      rw [show (1 : ℂ) + (s : ℂ) * I = (s : ℂ) * I + 1 by ring]
      exact hg_per _ hs_im
    rw [hvert, add_sub_cancel_right, sub_eq_zero] at hzero
    have hlhs : (∫ x in (0 : ℝ)..1,
          f (x : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (x : ℂ))) =
        ∫ x in (0 : ℝ)..1, g ((x : ℂ) + (y : ℂ) * I) := by
      simpa [g] using hzero
    rw [hlhs]
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := M * Real.exp (-2 * Real.pi * η * |(k : ℝ)|))
      (f := fun x : ℝ => g ((x : ℂ) + (y : ℂ) * I)) fun x hx => by
        rw [Set.uIoc_of_le zero_le_one] at hx
        dsimp only [g]
        rw [norm_mul, Complex.norm_exp]
        have hre : (-2 * Real.pi * I * (k : ℂ) * ((x : ℂ) + (y : ℂ) * I)).re =
            -2 * Real.pi * η * |(k : ℝ)| := by
          have h1 : -2 * Real.pi * I * (k : ℂ) * ((x : ℂ) + (y : ℂ) * I) =
              ((2 * Real.pi * (k : ℝ) * y : ℝ) : ℂ) +
                ((-2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) * I := by
            push_cast; ring_nf; rw [Complex.I_sq]; ring
          rw [h1]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
          linarith [hky]
        rw [hre]
        have hf_bd : ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ M :=
          hbd ((x : ℂ) + (y : ℂ) * I)
            (by
              simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
                Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Set.mem_Icc]
              exact ⟨hx.1.le, hx.2⟩)
            (by simp [hy_abs])
        exact mul_le_mul_of_nonneg_right hf_bd (Real.exp_pos _).le
    simpa using hbound

/-- Fourier inversion for a `1`-periodic function holomorphic on `{|Im w| < δ}`. -/
private theorem periodic_eq_tsum_fourier {f : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hdiff : DifferentiableOn ℂ f {w : ℂ | |w.im| < δ})
    (hper : ∀ w : ℂ, |w.im| < δ → f (w + 1) = f w) (x : ℝ) :
    f (x : ℂ) = ∑' k : ℤ,
      (∫ t in (0 : ℝ)..1, f (t : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))) *
        Complex.exp (2 * Real.pi * I * (k : ℂ) * (x : ℂ)) := by
  set η : ℝ := δ / 2
  have hη : 0 < η := half_pos hδ
  have hηδ : η < δ := half_lt_self hδ
  have hK_cpt : IsCompact (Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-η) η) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hK_sub : Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-η) η ⊆ {w : ℂ | |w.im| < δ} := fun w hw =>
    lt_of_le_of_lt (abs_le.mpr hw.2) hηδ
  obtain ⟨M₀, hM₀⟩ := hK_cpt.exists_bound_of_continuousOn (hdiff.continuousOn.mono hK_sub)
  set M : ℝ := max M₀ 0
  have hdecay : ∀ k : ℤ,
      ‖∫ t in (0 : ℝ)..1, f (t : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))‖ ≤
        M * Real.exp (-2 * Real.pi * η * |(k : ℝ)|) :=
    norm_periodicFourier_le_of_strip hη hηδ (le_max_right _ _) hdiff hper
      (fun w hre him => (hM₀ w ⟨hre, abs_le.mp him⟩).trans (le_max_left _ _))
  have hcont_R : Continuous fun t : ℝ => f (t : ℂ) :=
    hdiff.continuousOn.comp_continuous Complex.continuous_ofReal fun _ => by simp [hδ]
  have hper_R : Function.Periodic (fun t : ℝ => f (t : ℂ)) 1 := fun t => by
    have := hper (t : ℂ) (by simp [hδ])
    simpa [Complex.ofReal_add] using this
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let F : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco (1 : ℝ) 0 (fun t : ℝ => f (t : ℂ)),
      AddCircle.liftIco_zero_continuous (by simpa using (hper_R 0).symm) hcont_R.continuousOn⟩
  have hF_apply : ∀ t : ℝ, F (t : AddCircle (1 : ℝ)) = f (t : ℂ) := fun t => by
    have hper_int : ∀ (n : ℤ) (s : ℝ), f ((s + (n : ℝ) : ℝ) : ℂ) = f (s : ℂ) := fun n s => by
      simpa using hper_R.int_mul n s
    have hmod : (t : AddCircle (1 : ℝ)) = ((Int.fract t : ℝ) : AddCircle (1 : ℝ)) := by
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      refine ⟨-⌊t⌋, ?_⟩
      simp only [zsmul_eq_mul, Int.cast_neg, mul_one]
      rw [Int.fract]; ring
    rw [hmod]
    change AddCircle.liftIco (1 : ℝ) 0 (fun s : ℝ => f (s : ℂ))
      ((Int.fract t : ℝ) : AddCircle (1 : ℝ)) = _
    rw [AddCircle.liftIco_coe_apply ⟨Int.fract_nonneg t, by simpa using Int.fract_lt_one t⟩]
    have hsum : Int.fract t + (⌊t⌋ : ℝ) = t := by rw [Int.fract]; ring
    conv_rhs => rw [← hsum]
    exact (hper_int ⌊t⌋ (Int.fract t)).symm
  have hcoeff : ∀ k : ℤ, fourierCoeff F k =
      ∫ t in (0 : ℝ)..1, f (t : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)) := by
    intro k
    change fourierCoeff (AddCircle.liftIco (1 : ℝ) 0 (fun s : ℝ => f (s : ℂ))) k = _
    rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral]
    simp only [zero_add, sub_zero, div_one, one_smul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [smul_eq_mul, fourier_coe_apply, mul_comm]
    congr 1; congr 1; push_cast; ring
  have hsum_coeff : Summable fun k : ℤ => fourierCoeff F k := by
    refine Summable.of_norm_bounded (g := fun k : ℤ => M * Real.exp (-2 * Real.pi * η * |(k : ℝ)|))
      ?_ fun k => by rw [hcoeff k]; exact hdecay k
    have hr : Real.exp (-2 * Real.pi * η) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    have hnat : Summable fun n : ℕ => M * (Real.exp (-2 * Real.pi * η)) ^ n :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left M
    have hpos : Summable fun n : ℕ => M * Real.exp (-2 * Real.pi * η * |(n : ℝ)|) := by
      refine hnat.congr fun n => ?_
      rw [← Real.exp_nat_mul, abs_of_nonneg (Nat.cast_nonneg n)]; congr 2; ring
    exact summable_int_iff_summable_nat_and_neg.mpr
      ⟨by simpa using hpos, by simpa [abs_neg] using hpos⟩
  have hhas := has_pointwise_sum_fourier_series_of_summable hsum_coeff (x : AddCircle (1 : ℝ))
  rw [hF_apply x] at hhas
  rw [← hhas.tsum_eq]
  congr 1; funext k
  rw [hcoeff k, fourier_coe_apply, smul_eq_mul]
  congr 1; congr 1; push_cast; ring

/-- **Piece 2 (Winding-Free Log-Derivative Aubry Reducibility):**
If the dual operator `H_{α, μ⁻¹, θ}` has an exponentially decaying eigenfunction `u` (`u 0 ≠ 0`) at
dual energy `E / μ`, and `C_E` analytically conjugates the primal transfer cocycle `A_{α, μ, E}` to
`rotMat (ψ_E x)`, then the cohomological quotients `ψ̂_E(k) / (e^{2πi k α} - 1)` decay
exponentially in `|k|`. -/
private theorem fourier_decay_of_dual_eigenfunction
    {α μ θ E δ C_u c_u : ℝ} (hα : Irrational α) (hμ0 : 0 < μ) (hδ : 0 < δ)
    (hCu_pos : 0 < C_u) (hcu_pos : 0 < c_u)
    {u : ℤ → ℂ} (hu_sol : IsAMSolution α μ⁻¹ θ (E / μ) u)
    (hu0 : u 0 ≠ 0) (hu_dec : ∀ k : ℤ, ‖u k‖ ≤ C_u * Real.exp (-c_u * |(k : ℝ)|))
    {C_E : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {ψ_E : ℂ → ℂ}
    (hC_diff : ∀ i j, DifferentiableOn ℂ (fun w => C_E w i j) {w : ℂ | |w.im| < δ})
    (hψ_diff : DifferentiableOn ℂ ψ_E {w : ℂ | |w.im| < δ})
    (hC_per : ∀ w : ℂ, |w.im| < δ → C_E (w + 1) = C_E w)
    (hψ_per : ∀ w : ℂ, |w.im| < δ → ψ_E (w + 1) = ψ_E w)
    (hC_det : ∀ w : ℂ, |w.im| < δ → (C_E w).det = 1)
    (hC_real : ∀ x : ℝ, ∀ i j, (C_E (x : ℂ) i j).im = 0)
    (hψ_real : ∀ x : ℝ, (ψ_E (x : ℂ)).im = 0)
    (hC_conj : ∀ x : ℝ,
      let CR : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => (C_E (t : ℂ)).map Complex.re
      CR (x + α) * almostMathieuTransferMatrix α μ x E 1 * (CR x)⁻¹ =
        rotMat (ψ_E (x : ℂ)).re) :
    ∃ M_h > 0, ∃ c_h > 0, ∀ k : ℤ, k ≠ 0 →
      ‖(∫ t in (0 : ℝ)..1,
          ψ_E (t : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))) /
        (Complex.exp (2 * Real.pi * I * (k : ℂ) * (α : ℂ)) - 1)‖ ≤
        M_h * Real.exp (-c_h * |(k : ℝ)|) := by
  -- Step 1: Dual Bloch wave `b(w) := ∑' k : ℤ, u k * cexp (2πi k w)` on `{|Im w| < δ_b}`.
  set δ_b : ℝ := min δ (c_u / (4 * Real.pi))
  have hδb_pos : 0 < δ_b := lt_min hδ (by positivity)
  have hδb_le_δ : δ_b ≤ δ := min_le_left _ _
  let b : ℂ → ℂ := fun w => ∑' k : ℤ, u k * Complex.exp (2 * Real.pi * I * (k : ℂ) * w)
  have hterm_b : ∀ (k : ℤ) (w : ℂ), |w.im| < δ_b →
      ‖u k * Complex.exp (2 * Real.pi * I * (k : ℂ) * w)‖ ≤
        C_u * Real.exp (-(c_u / 2) * |(k : ℝ)|) := fun k w hw => by
    rw [norm_mul, Complex.norm_exp]
    have hre : (2 * Real.pi * I * (k : ℂ) * w).re = -2 * Real.pi * (k : ℝ) * w.im := by
      have h1 : 2 * Real.pi * I * (k : ℂ) * w =
          ((-2 * Real.pi * (k : ℝ) * w.im : ℝ) : ℂ) +
            ((2 * Real.pi * (k : ℝ) * w.re : ℝ) : ℂ) * I := by
        have hw_eq : w = (w.re : ℂ) + (w.im : ℂ) * I := (Complex.re_add_im w).symm
        conv_lhs => rw [hw_eq]
        push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [h1]; simp
    rw [hre]
    have hexp_le : Real.exp (-2 * Real.pi * (k : ℝ) * w.im) ≤
        Real.exp ((c_u / 2) * |(k : ℝ)|) := by
      refine Real.exp_le_exp.mpr ?_
      have hw_cu : |w.im| ≤ c_u / (4 * Real.pi) := hw.le.trans (min_le_right _ _)
      have h1 : -2 * Real.pi * (k : ℝ) * w.im ≤ |(-2 * Real.pi * (k : ℝ) * w.im)| := le_abs_self _
      have h2 : |(-2 * Real.pi * (k : ℝ) * w.im)| = 2 * Real.pi * |(k : ℝ)| * |w.im| := by
        rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
      have h3 : 2 * Real.pi * |(k : ℝ)| * |w.im| ≤
          2 * Real.pi * |(k : ℝ)| * (c_u / (4 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hw_cu (by positivity)
      have h4 : 2 * Real.pi * |(k : ℝ)| * (c_u / (4 * Real.pi)) = (c_u / 2) * |(k : ℝ)| := by
        field_simp [Real.pi_pos.ne']; ring
      linarith
    calc ‖u k‖ * Real.exp (-2 * Real.pi * (k : ℝ) * w.im)
        ≤ (C_u * Real.exp (-c_u * |(k : ℝ)|)) * Real.exp ((c_u / 2) * |(k : ℝ)|) :=
          mul_le_mul (hu_dec k) hexp_le (Real.exp_pos _).le (by positivity)
      _ = C_u * Real.exp (-(c_u / 2) * |(k : ℝ)|) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hsum_b_bd : Summable fun k : ℤ => C_u * Real.exp (-(c_u / 2) * |(k : ℝ)|) := by
    have hr : Real.exp (-(c_u / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hnat : Summable fun n : ℕ => C_u * (Real.exp (-(c_u / 2))) ^ n :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left C_u
    have hpos : Summable fun n : ℕ => C_u * Real.exp (-(c_u / 2) * |(n : ℝ)|) :=
      hnat.congr fun n => by rw [← Real.exp_nat_mul, abs_of_nonneg (Nat.cast_nonneg n)]; ring_nf
    exact summable_int_iff_summable_nat_and_neg.mpr
      ⟨by simpa using hpos, by simpa [abs_neg] using hpos⟩
  have hb_summ : ∀ w : ℂ, |w.im| < δ_b →
      Summable fun k : ℤ => u k * Complex.exp (2 * Real.pi * I * (k : ℂ) * w) := fun w hw =>
    Summable.of_norm_bounded hsum_b_bd fun k => hterm_b k w hw
  have hb_diff : DifferentiableOn ℂ b {w : ℂ | |w.im| < δ_b} :=
    differentiableOn_tsum_of_summable_norm hsum_b_bd
      (fun k => Differentiable.differentiableOn ((differentiable_const _).mul
        (Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id))))
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
      fun k w hw => hterm_b k w hw
  have hb_per : ∀ w : ℂ, |w.im| < δ_b → b (w + 1) = b w := fun w _ => by
    dsimp only [b]
    congr 1; funext k
    rw [mul_add, mul_one, Complex.exp_add]
    have hexp1 : Complex.exp (2 * Real.pi * I * (k : ℂ)) = 1 := by
      rw [show 2 * Real.pi * I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hexp1, mul_one]
  -- `∫₀¹ b(t) dt = u 0 ≠ 0`, so `∃ x₀ : ℝ, b x₀ ≠ 0`.
  have hb_int : (∫ t in (0 : ℝ)..1, b (t : ℂ)) = u 0 := by
    have hhas := intervalIntegral.hasSum_integral_of_dominated_convergence
      (μ := volume) (a := (0 : ℝ)) (b := 1)
      (F := fun (k : ℤ) (t : ℝ) => u k * Complex.exp (2 * Real.pi * I * (k : ℂ) * (t : ℂ)))
      (f := fun t : ℝ => b (t : ℂ))
      (bound := fun (k : ℤ) (_ : ℝ) => C_u * Real.exp (-(c_u / 2) * |(k : ℝ)|))
      (fun k => (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable)
      (fun k => Filter.Eventually.of_forall fun t _ => hterm_b k (t : ℂ) (by simp [hδb_pos]))
      (Filter.Eventually.of_forall fun _ _ => hsum_b_bd)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun t _ => (hb_summ (t : ℂ) (by simp [hδb_pos])).hasSum)
    rw [← hhas.tsum_eq]
    have hterm_int : ∀ k : ℤ,
        (∫ t in (0 : ℝ)..1, u k * Complex.exp (2 * Real.pi * I * (k : ℂ) * (t : ℂ))) =
          if k = 0 then u 0 else 0 := fun k => by
      rw [intervalIntegral.integral_const_mul]
      split_ifs with hk0
      · subst hk0; simp
      · have hne : (2 * Real.pi * I * (k : ℂ)) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
            (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk0)
        have hprim : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ => Complex.exp (2 * Real.pi * I * (k : ℂ) * (s : ℂ)) /
              (2 * Real.pi * I * (k : ℂ)))
              (Complex.exp (2 * Real.pi * I * (k : ℂ) * (t : ℂ))) t := fun t _ => by
          have hd : HasDerivAt (fun s : ℝ => (2 * Real.pi * I * (k : ℂ)) * (s : ℂ))
              (2 * Real.pi * I * (k : ℂ)) t := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
              (2 * Real.pi * I * (k : ℂ))
          have hce := hd.cexp.div_const (2 * Real.pi * I * (k : ℂ))
          convert hce using 1
          field_simp [hne]
        have hcont : Continuous fun s : ℝ => Complex.exp (2 * Real.pi * I * (k : ℂ) * (s : ℂ)) :=
          Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hcont.intervalIntegrable 0 1)]
        have hexp1 : Complex.exp (2 * Real.pi * I * (k : ℂ)) = 1 := by
          rw [show 2 * Real.pi * I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * I) by ring]
          exact Complex.exp_int_mul_two_pi_mul_I k
        simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero,
          Complex.exp_zero, hexp1, sub_self, mul_zero]
    simp only [hterm_int, tsum_ite_eq]
  have hb_ex_ne : ∃ x₀ : ℝ, b (x₀ : ℂ) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : (∫ t in (0 : ℝ)..1, b (t : ℂ)) = 0 := by simp [hall]
    exact hu0 (hb_int.symm.trans h0)
  obtain ⟨x₀, hbx₀⟩ := hb_ex_ne
  -- Step 2: Aubry functional equation for the dual Bloch wave `b`.
  have hb_aubry : ∀ x : ℝ,
      Complex.exp (2 * Real.pi * I * (θ : ℂ)) * b ((x + α : ℝ) : ℂ) +
        Complex.exp (-2 * Real.pi * I * (θ : ℂ)) * b ((x - α : ℝ) : ℂ) +
        ((2 * μ * Real.cos (2 * Real.pi * x) : ℝ) : ℂ) * b (x : ℂ) =
      (E : ℂ) * b (x : ℂ) := by
    intro x
    have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ0.ne'
    have hsol_mul : ∀ k : ℤ,
        (μ : ℂ) * u (k + 1) + (μ : ℂ) * u (k - 1) +
            (Complex.exp (2 * Real.pi * I * ((θ + (k : ℝ) * α : ℝ) : ℂ)) +
              Complex.exp (-2 * Real.pi * I * ((θ + (k : ℝ) * α : ℝ) : ℂ))) * u k =
          (E : ℂ) * u k := fun k => by
      have hk := hu_sol k
      have hcos : ((2 * μ⁻¹ * Real.cos (2 * Real.pi * (θ + (k : ℝ) * α)) : ℝ) : ℂ) =
          (μ : ℂ)⁻¹ * (Complex.exp (2 * Real.pi * I * ((θ + (k : ℝ) * α : ℝ) : ℂ)) +
            Complex.exp (-2 * Real.pi * I * ((θ + (k : ℝ) * α : ℝ) : ℂ))) := by
        have h2c : (2 : ℂ) * Complex.cos ((2 * Real.pi * (θ + (k : ℝ) * α) : ℝ) : ℂ) =
            Complex.exp (2 * Real.pi * I * ((θ + (k : ℝ) * α : ℝ) : ℂ)) +
              Complex.exp (-2 * Real.pi * I * ((θ + (k : ℝ) * α : ℝ) : ℂ)) := by
          rw [Complex.cos]
          have h1 : ((2 * Real.pi * (θ + (k : ℝ) * α) : ℝ) : ℂ) * I =
              2 * Real.pi * I * ((θ + (k : ℝ) * α : ℝ) : ℂ) := by push_cast; ring
          have h2 : -((2 * Real.pi * (θ + (k : ℝ) * α) : ℝ) : ℂ) * I =
              -2 * Real.pi * I * ((θ + (k : ℝ) * α : ℝ) : ℂ) := by push_cast; ring
          rw [h1, h2]; ring
        rw [← h2c]
        simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_inv,
          Complex.ofReal_cos]
        ring
      have hmul := congrArg (fun z : ℂ => (μ : ℂ) * z) hk
      simp only [almostMathieuPotential, hcos, Complex.ofReal_div] at hmul
      rw [div_eq_mul_inv] at hmul
      linear_combination hmul -
        (u k * (Complex.exp (2 * Real.pi * I * ((θ + (k : ℝ) * α : ℝ) : ℂ)) +
          Complex.exp (-2 * Real.pi * I * ((θ + (k : ℝ) * α : ℝ) : ℂ)))) *
          (mul_inv_cancel₀ hμC) +
        (E : ℂ) * u k * (mul_inv_cancel₀ hμC)
    have hs0 := hb_summ (x : ℂ) (by simp [hδb_pos])
    have hsp := hb_summ ((x + α : ℝ) : ℂ) (by simp [hδb_pos])
    have hsm := hb_summ ((x - α : ℝ) : ℂ) (by simp [hδb_pos])
    have hadd1 : ∀ m : ℤ, (Equiv.addRight (1 : ℤ)) m = m + 1 := fun _ => rfl
    have hS1 : (∑' k : ℤ, (μ : ℂ) * u (k + 1) *
        Complex.exp (2 * Real.pi * I * (k : ℂ) * (x : ℂ))) =
        (μ : ℂ) * Complex.exp (-2 * Real.pi * I * (x : ℂ)) * b (x : ℂ) := by
      rw [← (Equiv.subRight (1 : ℤ)).tsum_eq]
      dsimp only [b]; rw [← tsum_mul_left]
      congr 1; funext m
      simp only [Equiv.subRight_apply, sub_add_cancel, Int.cast_sub, Int.cast_one]
      have hexp : Complex.exp (2 * Real.pi * I * ((m : ℂ) - 1) * (x : ℂ)) =
          Complex.exp (-2 * Real.pi * I * (x : ℂ)) *
            Complex.exp (2 * Real.pi * I * (m : ℂ) * (x : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hexp]; ring
    have hS2 : (∑' k : ℤ, (μ : ℂ) * u (k - 1) *
        Complex.exp (2 * Real.pi * I * (k : ℂ) * (x : ℂ))) =
        (μ : ℂ) * Complex.exp (2 * Real.pi * I * (x : ℂ)) * b (x : ℂ) := by
      rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
      dsimp only [b]; rw [← tsum_mul_left]
      congr 1; funext m
      simp only [hadd1, add_sub_cancel_right, Int.cast_add, Int.cast_one]
      have hexp : Complex.exp (2 * Real.pi * I * ((m : ℂ) + 1) * (x : ℂ)) =
          Complex.exp (2 * Real.pi * I * (x : ℂ)) *
            Complex.exp (2 * Real.pi * I * (m : ℂ) * (x : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hexp]; ring
    have hS3 : (∑' k : ℤ, Complex.exp (2 * Real.pi * I * ((θ + (k : ℝ) * α : ℝ) : ℂ)) * u k *
        Complex.exp (2 * Real.pi * I * (k : ℂ) * (x : ℂ))) =
        Complex.exp (2 * Real.pi * I * (θ : ℂ)) * b ((x + α : ℝ) : ℂ) := by
      dsimp only [b]; rw [← tsum_mul_left]
      congr 1; funext k
      have hexp : Complex.exp (2 * Real.pi * I * ((θ + (k : ℝ) * α : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * I * (k : ℂ) * (x : ℂ)) =
          Complex.exp (2 * Real.pi * I * (θ : ℂ)) *
            Complex.exp (2 * Real.pi * I * (k : ℂ) * ((x + α : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination u k * hexp
    have hS4 : (∑' k : ℤ, Complex.exp (-2 * Real.pi * I * ((θ + (k : ℝ) * α : ℝ) : ℂ)) * u k *
        Complex.exp (2 * Real.pi * I * (k : ℂ) * (x : ℂ))) =
        Complex.exp (-2 * Real.pi * I * (θ : ℂ)) * b ((x - α : ℝ) : ℂ) := by
      dsimp only [b]; rw [← tsum_mul_left]
      congr 1; funext k
      have hexp : Complex.exp (-2 * Real.pi * I * ((θ + (k : ℝ) * α : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * I * (k : ℂ) * (x : ℂ)) =
          Complex.exp (-2 * Real.pi * I * (θ : ℂ)) *
            Complex.exp (2 * Real.pi * I * (k : ℂ) * ((x - α : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination u k * hexp
    have hsum1 : Summable fun k : ℤ =>
        (μ : ℂ) * u (k + 1) * Complex.exp (2 * Real.pi * I * (k : ℂ) * (x : ℂ)) := by
      refine ((Equiv.subRight (1 : ℤ)).summable_iff).mp ?_
      refine (hs0.mul_left ((μ : ℂ) * Complex.exp (-2 * Real.pi * I * (x : ℂ)))).congr fun m => ?_
      simp only [Function.comp_apply, Equiv.subRight_apply, sub_add_cancel,
        Int.cast_sub, Int.cast_one]
      have hexp : Complex.exp (2 * Real.pi * I * ((m : ℂ) - 1) * (x : ℂ)) =
          Complex.exp (-2 * Real.pi * I * (x : ℂ)) *
            Complex.exp (2 * Real.pi * I * (m : ℂ) * (x : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hexp]; ring
    have hsum2 : Summable fun k : ℤ =>
        (μ : ℂ) * u (k - 1) * Complex.exp (2 * Real.pi * I * (k : ℂ) * (x : ℂ)) := by
      refine ((Equiv.addRight (1 : ℤ)).summable_iff).mp ?_
      refine (hs0.mul_left ((μ : ℂ) * Complex.exp (2 * Real.pi * I * (x : ℂ)))).congr fun m => ?_
      simp only [Function.comp_apply, hadd1, add_sub_cancel_right, Int.cast_add,
        Int.cast_one]
      have hexp : Complex.exp (2 * Real.pi * I * ((m : ℂ) + 1) * (x : ℂ)) =
          Complex.exp (2 * Real.pi * I * (x : ℂ)) *
            Complex.exp (2 * Real.pi * I * (m : ℂ) * (x : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hexp]; ring
    have hsum3 : Summable fun k : ℤ =>
        Complex.exp (2 * Real.pi * I * ((θ + (k : ℝ) * α : ℝ) : ℂ)) * u k *
          Complex.exp (2 * Real.pi * I * (k : ℂ) * (x : ℂ)) := by
      refine (hsp.mul_left (Complex.exp (2 * Real.pi * I * (θ : ℂ)))).congr fun k => ?_
      have hexp : Complex.exp (2 * Real.pi * I * ((θ + (k : ℝ) * α : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * I * (k : ℂ) * (x : ℂ)) =
          Complex.exp (2 * Real.pi * I * (θ : ℂ)) *
            Complex.exp (2 * Real.pi * I * (k : ℂ) * ((x + α : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination -u k * hexp
    have hsum4 : Summable fun k : ℤ =>
        Complex.exp (-2 * Real.pi * I * ((θ + (k : ℝ) * α : ℝ) : ℂ)) * u k *
          Complex.exp (2 * Real.pi * I * (k : ℂ) * (x : ℂ)) := by
      refine (hsm.mul_left (Complex.exp (-2 * Real.pi * I * (θ : ℂ)))).congr fun k => ?_
      have hexp : Complex.exp (-2 * Real.pi * I * ((θ + (k : ℝ) * α : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * I * (k : ℂ) * (x : ℂ)) =
          Complex.exp (-2 * Real.pi * I * (θ : ℂ)) *
            Complex.exp (2 * Real.pi * I * (k : ℂ) * ((x - α : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination -u k * hexp
    have htot : (∑' k : ℤ, (E : ℂ) * u k * Complex.exp (2 * Real.pi * I * (k : ℂ) * (x : ℂ))) =
        (E : ℂ) * b (x : ℂ) := by
      dsimp only [b]; rw [← tsum_mul_left]; congr 1; funext k; ring
    have hterm_eq : ∀ k : ℤ,
        ((μ : ℂ) * u (k + 1) * Complex.exp (2 * Real.pi * I * (k : ℂ) * (x : ℂ)) +
          (μ : ℂ) * u (k - 1) * Complex.exp (2 * Real.pi * I * (k : ℂ) * (x : ℂ))) +
        (Complex.exp (2 * Real.pi * I * ((θ + (k : ℝ) * α : ℝ) : ℂ)) * u k *
          Complex.exp (2 * Real.pi * I * (k : ℂ) * (x : ℂ)) +
          Complex.exp (-2 * Real.pi * I * ((θ + (k : ℝ) * α : ℝ) : ℂ)) * u k *
          Complex.exp (2 * Real.pi * I * (k : ℂ) * (x : ℂ))) =
        (E : ℂ) * u k * Complex.exp (2 * Real.pi * I * (k : ℂ) * (x : ℂ)) := fun k => by
      linear_combination Complex.exp (2 * Real.pi * I * (k : ℂ) * (x : ℂ)) * hsol_mul k
    have hsum_all : (μ : ℂ) * Complex.exp (-2 * Real.pi * I * (x : ℂ)) * b (x : ℂ) +
        (μ : ℂ) * Complex.exp (2 * Real.pi * I * (x : ℂ)) * b (x : ℂ) +
        (Complex.exp (2 * Real.pi * I * (θ : ℂ)) * b ((x + α : ℝ) : ℂ) +
          Complex.exp (-2 * Real.pi * I * (θ : ℂ)) * b ((x - α : ℝ) : ℂ)) =
        (E : ℂ) * b (x : ℂ) := by
      rw [← hS1, ← hS2, ← hS3, ← hS4, ← hsum1.tsum_add hsum2, ← hsum3.tsum_add hsum4,
        ← (hsum1.add hsum2).tsum_add (hsum3.add hsum4), ← htot]
      congr 1; funext k; exact hterm_eq k
    have hcos_x : ((2 * μ * Real.cos (2 * Real.pi * x) : ℝ) : ℂ) =
        (μ : ℂ) * (Complex.exp (2 * Real.pi * I * (x : ℂ)) +
          Complex.exp (-2 * Real.pi * I * (x : ℂ))) := by
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
      have h1 : 2 * (Real.pi : ℂ) * (x : ℂ) * I = 2 * Real.pi * I * (x : ℂ) := by ring
      have h2 : -(2 * (Real.pi : ℂ) * (x : ℂ)) * I = -2 * Real.pi * I * (x : ℂ) := by ring
      rw [h1, h2]; ring
    rw [hcos_x]; linear_combination hsum_all
  -- Step 3: Eigensection `v(w) := ![e^{2πi θ} b(w + α), b(w)]` and `Z(w) := C_E w *ᵥ v(w)`.
  let v : ℂ → Fin 2 → ℂ := fun w =>
    ![Complex.exp (2 * Real.pi * I * (θ : ℂ)) * b (w + (α : ℂ)), b w]
  let Z : ℂ → Fin 2 → ℂ := fun w => C_E w *ᵥ v w
  have hv_cocycle : ∀ x : ℝ,
      (almostMathieuTransferMatrix α μ x E 1).map Complex.ofReal *ᵥ v (x : ℂ) =
        Complex.exp (2 * Real.pi * I * (θ : ℂ)) • v ((x + α : ℝ) : ℂ) := by
    intro x
    ext i; fin_cases i
    · have h0l : ((almostMathieuTransferMatrix α μ x E 1).map Complex.ofReal *ᵥ v (x : ℂ)) 0 =
          ((E - almostMathieuPotential α μ x 1 : ℝ) : ℂ) *
            (Complex.exp (2 * Real.pi * I * (θ : ℂ)) * b ((x : ℂ) + (α : ℂ))) +
          ((-1 : ℝ) : ℂ) * b (x : ℂ) := by
        simp [almostMathieuTransferMatrix, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h0r : (Complex.exp (2 * Real.pi * I * (θ : ℂ)) • v ((x + α : ℝ) : ℂ)) 0 =
          Complex.exp (2 * Real.pi * I * (θ : ℂ)) *
            (Complex.exp (2 * Real.pi * I * (θ : ℂ)) * b (((x + α : ℝ) : ℂ) + (α : ℂ))) := by
        simp [v]
      change ((almostMathieuTransferMatrix α μ x E 1).map Complex.ofReal *ᵥ v (x : ℂ)) 0 =
        (Complex.exp (2 * Real.pi * I * (θ : ℂ)) • v ((x + α : ℝ) : ℂ)) 0
      rw [h0l, h0r]
      simp only [almostMathieuPotential, Int.cast_one, one_mul, Complex.ofReal_sub,
        Complex.ofReal_neg, Complex.ofReal_one]
      have hA := hb_aubry (x + α)
      have harg1 : (((x + α + α : ℝ) : ℂ)) = ((x + α : ℝ) : ℂ) + (α : ℂ) := by push_cast; ring
      have harg2 : (((x + α - α : ℝ) : ℂ)) = (x : ℂ) := by push_cast; ring
      have harg3 : (x : ℂ) + (α : ℂ) = ((x + α : ℝ) : ℂ) := by push_cast; ring
      rw [harg1, harg2] at hA
      rw [harg3]
      have hexp_inv : Complex.exp (2 * Real.pi * I * (θ : ℂ)) *
          Complex.exp (-2 * Real.pi * I * (θ : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      linear_combination -Complex.exp (2 * Real.pi * I * (θ : ℂ)) * hA + b (x : ℂ) * hexp_inv
    · change ((almostMathieuTransferMatrix α μ x E 1).map Complex.ofReal *ᵥ v (x : ℂ)) 1 =
        (Complex.exp (2 * Real.pi * I * (θ : ℂ)) • v ((x + α : ℝ) : ℂ)) 1
      simp only [almostMathieuTransferMatrix, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one,
        Complex.ofReal_zero, one_mul, zero_mul, add_zero]
      congr 2; push_cast; ring
  have hZ_rot : ∀ x : ℝ,
      Complex.exp (2 * Real.pi * I * (θ : ℂ)) • Z ((x + α : ℝ) : ℂ) =
        rotMatC (ψ_E (x : ℂ)) *ᵥ Z (x : ℂ) := by
    intro x
    have hconjC : C_E ((x + α : ℝ) : ℂ) *
        (almostMathieuTransferMatrix α μ x E 1).map Complex.ofReal =
        rotMatC (ψ_E (x : ℂ)) * C_E (x : ℂ) := by
      set CR : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => (C_E (t : ℂ)).map Complex.re
      have hCR_lift : ∀ t : ℝ, (CR t).map Complex.ofReal = C_E (t : ℂ) := fun t => by
        ext i j; apply Complex.ext <;> simp [CR, hC_real t i j]
      have hdetCR : (CR x).det = 1 := by
        have h1 := (Complex.ofRealHom.map_det (CR x)).symm
        change ((CR x).map Complex.ofReal).det = ((CR x).det : ℂ) at h1
        rw [hCR_lift x, hC_det (x : ℂ) (by simp [hδ])] at h1
        exact_mod_cast h1.symm
      have hR_eq : CR (x + α) * almostMathieuTransferMatrix α μ x E 1 =
          rotMat (ψ_E (x : ℂ)).re * CR x := by
        have h1 := congrArg (fun M => M * CR x) (hC_conj x)
        simp only [Matrix.mul_assoc] at h1
        rwa [Matrix.nonsing_inv_mul _ (by rw [hdetCR]; exact isUnit_one), Matrix.mul_one] at h1
      have hrot_lift : (rotMat (ψ_E (x : ℂ)).re).map Complex.ofReal = rotMatC (ψ_E (x : ℂ)) := by
        have hψr : ψ_E (x : ℂ) = ((ψ_E (x : ℂ)).re : ℂ) := by
          apply Complex.ext <;> simp [hψ_real x]
        rw [hψr]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [rotMat, rotMatC, Complex.ofReal_cos, Complex.ofReal_sin]
      have hmap := congrArg (Matrix.map · Complex.ofReal) hR_eq
      change (CR (x + α) * almostMathieuTransferMatrix α μ x E 1).map Complex.ofRealHom =
        (rotMat (ψ_E (x : ℂ)).re * CR x).map Complex.ofRealHom at hmap
      rw [Matrix.map_mul, Matrix.map_mul] at hmap
      change (CR (x + α)).map Complex.ofReal *
          (almostMathieuTransferMatrix α μ x E 1).map Complex.ofReal =
        (rotMat (ψ_E (x : ℂ)).re).map Complex.ofReal * (CR x).map Complex.ofReal at hmap
      rwa [hCR_lift (x + α), hCR_lift x, hrot_lift] at hmap
    calc Complex.exp (2 * Real.pi * I * (θ : ℂ)) • Z ((x + α : ℝ) : ℂ)
        = C_E ((x + α : ℝ) : ℂ) *ᵥ
            (Complex.exp (2 * Real.pi * I * (θ : ℂ)) • v ((x + α : ℝ) : ℂ)) := by
          dsimp only [Z]; rw [Matrix.mulVec_smul]
      _ = C_E ((x + α : ℝ) : ℂ) *ᵥ
            ((almostMathieuTransferMatrix α μ x E 1).map Complex.ofReal *ᵥ v (x : ℂ)) := by
          rw [hv_cocycle x]
      _ = (C_E ((x + α : ℝ) : ℂ) *
            (almostMathieuTransferMatrix α μ x E 1).map Complex.ofReal) *ᵥ v (x : ℂ) := by
          rw [Matrix.mulVec_mulVec]
      _ = (rotMatC (ψ_E (x : ℂ)) * C_E (x : ℂ)) *ᵥ v (x : ℂ) := by rw [hconjC]
      _ = rotMatC (ψ_E (x : ℂ)) *ᵥ Z (x : ℂ) := by rw [Matrix.mulVec_mulVec]
  -- Step 4: Scalar eigencomponent `z(w) := Z w 0 + sgn * I * Z w 1` nonvanishing at `x₀`.
  have hZx₀_ne : Z (x₀ : ℂ) 0 ≠ 0 ∨ Z (x₀ : ℂ) 1 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have hZ0 : Z (x₀ : ℂ) = 0 := by ext i; fin_cases i <;> simp [hboth]
    have hdet : IsUnit (C_E (x₀ : ℂ)).det := by
      rw [hC_det (x₀ : ℂ) (by simp [hδ])]; exact isUnit_one
    have hv0 : v (x₀ : ℂ) = 0 := by
      have h1 := congrArg (fun vec => (C_E (x₀ : ℂ))⁻¹ *ᵥ vec) hZ0
      dsimp only [Z] at h1
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
      exact h1
    have h1 := congrFun hv0 1
    exact hbx₀ (by simpa [v] using h1)
  have hsgn_ex : ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧
      Z (x₀ : ℂ) 0 + (sgn : ℂ) * I * Z (x₀ : ℂ) 1 ≠ 0 := by
    by_cases hp : Z (x₀ : ℂ) 0 + I * Z (x₀ : ℂ) 1 ≠ 0
    · exact ⟨1, Or.inl rfl, by simpa using hp⟩
    · push Not at hp
      refine ⟨-1, Or.inr rfl, fun hm => ?_⟩
      simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul] at hm
      have h0 : Z (x₀ : ℂ) 0 = 0 := by
        have hsum : (2 : ℂ) * Z (x₀ : ℂ) 0 = 0 := by linear_combination hp + hm
        exact (mul_eq_zero.mp hsum).resolve_left two_ne_zero
      have h1 : Z (x₀ : ℂ) 1 = 0 := by
        rw [h0, zero_add] at hp
        exact (mul_eq_zero.mp hp).resolve_left Complex.I_ne_zero
      exact hZx₀_ne.elim (fun h => h h0) (fun h => h h1)
  obtain ⟨sgn, hsgn_pm, hzx₀_ne⟩ := hsgn_ex
  let z : ℂ → ℂ := fun w => Z w 0 + (sgn : ℂ) * I * Z w 1
  have hz_diff : DifferentiableOn ℂ z {w : ℂ | |w.im| < δ_b} := by
    have hv_diff : ∀ j : Fin 2, DifferentiableOn ℂ (fun w => v w j) {w : ℂ | |w.im| < δ_b} := by
      intro j; fin_cases j
      · change DifferentiableOn ℂ
          (fun w => Complex.exp (2 * Real.pi * I * (θ : ℂ)) * b (w + (α : ℂ))) _
        refine DifferentiableOn.const_mul ?_ _
        exact hb_diff.comp (differentiable_id.add (differentiable_const _)).differentiableOn
          fun w hw => by simpa [Complex.add_im] using hw
      · exact hb_diff
    have hZ_diff : ∀ i : Fin 2, DifferentiableOn ℂ (fun w => Z w i) {w : ℂ | |w.im| < δ_b} := by
      intro i
      have hrew : (fun w => Z w i) = fun w => C_E w i 0 * v w 0 + C_E w i 1 * v w 1 := by
        funext w; fin_cases i <;> simp [Z]
      rw [hrew]
      exact (((hC_diff i 0).mono fun w hw => lt_of_lt_of_le hw hδb_le_δ).mul (hv_diff 0)).add
        (((hC_diff i 1).mono fun w hw => lt_of_lt_of_le hw hδb_le_δ).mul (hv_diff 1))
    exact (hZ_diff 0).add ((hZ_diff 1).const_mul ((sgn : ℂ) * I))
  have hz_per : ∀ w : ℂ, |w.im| < δ_b → z (w + 1) = z w := fun w hw => by
    have hv_per : v (w + 1) = v w := by
      ext j; fin_cases j
      · change Complex.exp (2 * Real.pi * I * (θ : ℂ)) * b (w + 1 + (α : ℂ)) =
          Complex.exp (2 * Real.pi * I * (θ : ℂ)) * b (w + (α : ℂ))
        rw [show w + 1 + (α : ℂ) = (w + (α : ℂ)) + 1 by ring,
          hb_per (w + (α : ℂ)) (by simpa [Complex.add_im] using hw)]
      · change b (w + 1) = b w
        exact hb_per w hw
    dsimp only [z, Z]
    rw [hC_per w (lt_of_lt_of_le hw hδb_le_δ), hv_per]
  have hz_eq : ∀ x : ℝ,
      z ((x + α : ℝ) : ℂ) =
        Complex.exp (I * ((sgn : ℂ) * ψ_E (x : ℂ) - 2 * Real.pi * (θ : ℂ))) * z (x : ℂ) := by
    intro x
    have h0 := congrFun (hZ_rot x) 0
    have h1 := congrFun (hZ_rot x) 1
    simp only [Pi.smul_apply, smul_eq_mul, rotMatC, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    have hcomb : Complex.exp (2 * Real.pi * I * (θ : ℂ)) * z ((x + α : ℝ) : ℂ) =
        Complex.exp ((sgn : ℂ) * I * ψ_E (x : ℂ)) * z (x : ℂ) := by
      have heuler : Complex.exp ((sgn : ℂ) * I * ψ_E (x : ℂ)) =
          Complex.cos (ψ_E (x : ℂ)) + (sgn : ℂ) * I * Complex.sin (ψ_E (x : ℂ)) := by
        rcases hsgn_pm with rfl | rfl
        · rw [Complex.ofReal_one, one_mul, mul_comm I, Complex.exp_mul_I]; ring
        · rw [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul,
            show -I * ψ_E (x : ℂ) = (-ψ_E (x : ℂ)) * I by ring,
            Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
      have hsgn2 : (sgn : ℂ) * (sgn : ℂ) = 1 := by
        rcases hsgn_pm with rfl | rfl <;> norm_num
      have hsgnI : (sgn : ℂ) * (sgn : ℂ) * (I * I) + 1 = 0 := by
        rw [hsgn2, Complex.I_mul_I]; ring
      dsimp only [z]
      rw [heuler]
      linear_combination h0 + (sgn : ℂ) * I * h1 -
        Complex.sin (ψ_E (x : ℂ)) * Z (x : ℂ) 1 * hsgnI
    have hexp_mul : Complex.exp (-2 * Real.pi * I * (θ : ℂ)) *
        Complex.exp (2 * Real.pi * I * (θ : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    have hexp_rhs : Complex.exp (-2 * Real.pi * I * (θ : ℂ)) *
        Complex.exp ((sgn : ℂ) * I * ψ_E (x : ℂ)) =
        Complex.exp (I * ((sgn : ℂ) * ψ_E (x : ℂ) - 2 * Real.pi * (θ : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; ring
    linear_combination Complex.exp (-2 * Real.pi * I * (θ : ℂ)) * hcomb -
      z ((x + α : ℝ) : ℂ) * hexp_mul + z (x : ℂ) * hexp_rhs
  -- Step 5: Constant modulus `‖z x‖ = ‖z x₀‖ > 0` on `ℝ`, hence `z ≠ 0` on `{|Im w| < δ₁}`.
  have hz_norm_R : ∀ x : ℝ, ‖z (x : ℂ)‖ = ‖z (x₀ : ℂ)‖ := by
    have hstep_α : ∀ x : ℝ, ‖z ((x + α : ℝ) : ℂ)‖ = ‖z (x : ℂ)‖ := fun x => by
      rw [hz_eq x, norm_mul]
      have hψr : ψ_E (x : ℂ) = ((ψ_E (x : ℂ)).re : ℂ) := by
        apply Complex.ext <;> simp [hψ_real x]
      have harg : I * ((sgn : ℂ) * ψ_E (x : ℂ) - 2 * Real.pi * (θ : ℂ)) =
          ((sgn * (ψ_E (x : ℂ)).re - 2 * Real.pi * θ : ℝ) : ℂ) * I := by
        conv_lhs => rw [hψr]
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hstep_1 : ∀ x : ℝ, ‖z ((x + 1 : ℝ) : ℂ)‖ = ‖z (x : ℂ)‖ := fun x => by
      rw [Complex.ofReal_add, Complex.ofReal_one, hz_per (x : ℂ) (by simp [hδb_pos])]
    have hsubgrp : ∀ y ∈ AddSubgroup.closure ({α, 1} : Set ℝ),
        ∀ x : ℝ, ‖z ((x + y : ℝ) : ℂ)‖ = ‖z (x : ℂ)‖ := by
      intro y hy
      refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hy
      · intro s hs x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
        rcases hs with rfl | rfl
        · exact hstep_α x
        · exact hstep_1 x
      · intro x; simp
      · intro u v _ _ ihu ihv x
        rw [show x + (u + v) = (x + u) + v by ring, ihv, ihu]
      · intro u _ ihu x
        have := ihu (x - u)
        simpa [sub_add_cancel, sub_eq_add_neg] using this.symm
    have hcont_norm : Continuous fun x : ℝ => ‖z (x : ℂ)‖ :=
      continuous_norm.comp (hz_diff.continuousOn.comp_continuous Complex.continuous_ofReal
        fun _ => by simp [hδb_pos])
    have hdense :
        Dense ((fun y : ℝ => x₀ + y) '' (AddSubgroup.closure ({α, 1} : Set ℝ) : Set ℝ)) := by
      intro x
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hd0 : Dense (AddSubgroup.closure ({α, 1} : Set ℝ) : Set ℝ) :=
        dense_addSubgroupClosure_pair_iff.mpr (by simpa using hα)
      obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp (hd0 (x - x₀)) ε hε
      refine ⟨x₀ + y, ⟨y, hy, rfl⟩, ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      rwa [show x - (x₀ + y) = (x - x₀) - y by ring]
    intro x
    have hagree : Set.EqOn (fun t : ℝ => ‖z (t : ℂ)‖) (fun _ => ‖z (x₀ : ℂ)‖)
        ((fun y : ℝ => x₀ + y) '' (AddSubgroup.closure ({α, 1} : Set ℝ) : Set ℝ)) := by
      rintro _ ⟨y, hy, rfl⟩
      exact hsubgrp y hy x₀
    exact congrFun (hcont_norm.ext_on hdense continuous_const hagree) x
  have hnorm0_pos : 0 < ‖z (x₀ : ℂ)‖ := norm_pos_iff.mpr hzx₀_ne
  set K : Set ℂ := Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-(δ_b / 2)) (δ_b / 2)
  have hK_cpt : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK_sub : K ⊆ {w : ℂ | |w.im| < δ_b} := fun w hw =>
    lt_of_le_of_lt (abs_le.mpr hw.2) (half_lt_self hδb_pos)
  have hz_uc := hK_cpt.uniformContinuousOn_of_continuous (hz_diff.continuousOn.mono hK_sub)
  rw [Metric.uniformContinuousOn_iff] at hz_uc
  obtain ⟨ρ, hρ_pos, hρ⟩ := hz_uc (‖z (x₀ : ℂ)‖ / 2) (half_pos hnorm0_pos)
  set δ₁ : ℝ := min (δ_b / 2) (ρ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδb_pos) (half_pos hρ_pos)
  have hδ₁_lt_δb : δ₁ < δ_b := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδb_pos)
  have hδ₁_lt_δ : δ₁ < δ := lt_of_lt_of_le hδ₁_lt_δb hδb_le_δ
  have hz_per_int : ∀ (n : ℤ) (w : ℂ), |w.im| < δ_b → z (w + (n : ℂ)) = z w := by
    intro n
    induction n using Int.induction_on with
    | zero => intro w _; simp
    | succ k ih =>
      intro w hw
      rw [Int.cast_add, Int.cast_one, ← add_assoc, hz_per _ (by simpa [Complex.add_im] using hw)]
      exact ih w hw
    | pred k ih =>
      intro w hw
      have h1 := hz_per (w + ((-k : ℤ) : ℂ) - 1)
        (by simpa [Complex.sub_im, Complex.add_im] using hw)
      rw [sub_add_cancel] at h1
      rw [Int.cast_sub, Int.cast_one, ← add_sub_assoc, ← h1]
      exact ih w hw
  have hz_ne_strip : ∀ w : ℂ, |w.im| < δ₁ → z w ≠ 0 := fun w hw => by
    set w' : ℂ := w + ((-⌊w.re⌋ : ℤ) : ℂ)
    have hw'_re : w'.re ∈ Set.Icc (0 : ℝ) 1 := by
      have hre : w'.re = Int.fract w.re := by
        rw [Int.fract]
        simp only [w', Complex.add_re, Int.cast_neg, Complex.neg_re, Complex.intCast_re]
        ring
      rw [hre]; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have hw'_im : w'.im = w.im := by simp [w']
    have hw'_K : w' ∈ K := ⟨hw'_re, abs_le.mp (by rw [hw'_im]; exact hw.le.trans (min_le_left _ _))⟩
    have hre_K : (w'.re : ℂ) ∈ K :=
      ⟨by simpa using hw'_re,
        ⟨by simp only [Complex.ofReal_im]; linarith [hδb_pos],
         by simp only [Complex.ofReal_im]; linarith [hδb_pos]⟩⟩
    have hdist : dist w' (w'.re : ℂ) < ρ := by
      rw [dist_eq_norm]
      have hsub : w' - (w'.re : ℂ) = (w'.im : ℂ) * I := by
        have := Complex.re_add_im w'; linear_combination this.symm
      rw [hsub, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, hw'_im]
      exact lt_of_lt_of_le hw ((min_le_right _ _).trans (half_lt_self hρ_pos).le)
    have hclose : ‖z w' - z (w'.re : ℂ)‖ < ‖z (x₀ : ℂ)‖ / 2 := by
      simpa [dist_eq_norm] using hρ w' hw'_K (w'.re : ℂ) hre_K hdist
    have hzeq : z w' = z w := hz_per_int (-⌊w.re⌋) w (lt_trans hw hδ₁_lt_δb)
    have htri := norm_sub_norm_le (z (w'.re : ℂ)) (z w')
    rw [norm_sub_rev, hz_norm_R w'.re, hzeq] at htri
    rw [hzeq] at hclose
    exact norm_pos_iff.mp (by linarith)
  -- Step 6: Winding-free log-derivative `h(w) := deriv z w / z w` on `{|Im w| < δ₁}`!
  let h : ℂ → ℂ := fun w => deriv z w / z w
  have hopen1 : IsOpen {w : ℂ | |w.im| < δ₁} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hz_diff1 : DifferentiableOn ℂ z {w : ℂ | |w.im| < δ₁} :=
    hz_diff.mono fun w hw => lt_trans hw hδ₁_lt_δb
  have hh_diff : DifferentiableOn ℂ h {w : ℂ | |w.im| < δ₁} :=
    (hz_diff1.deriv hopen1).div hz_diff1 fun w hw => hz_ne_strip w hw
  have hh_per : ∀ w : ℂ, |w.im| < δ₁ → h (w + 1) = h w := fun w hw => by
    have hderiv_per : deriv z (w + 1) = deriv z w := by
      have hd1 : HasDerivAt (fun s : ℂ => z (s + 1)) (deriv z (w + 1)) w := by
        have h1 : HasDerivAt (fun s : ℂ => s + 1) 1 w := (hasDerivAt_id' w).add_const (1 : ℂ)
        have h2 : HasDerivAt z (deriv z (w + 1)) (w + 1) :=
          (hz_diff1.differentiableAt (hopen1.mem_nhds
            (by simpa [Complex.add_im] using hw : |(w + 1).im| < δ₁))).hasDerivAt
        have hcomp : HasDerivAt (z ∘ fun s : ℂ => s + 1) (deriv z (w + 1) * 1) w :=
          h2.comp w h1
        rw [mul_one] at hcomp
        exact hcomp
      have hloc : (fun s : ℂ => z (s + 1)) =ᶠ[𝓝 w] z := by
        filter_upwards [hopen1.mem_nhds hw] with s hs
        exact hz_per s (lt_trans hs hδ₁_lt_δb)
      have hd2 : HasDerivAt z (deriv z (w + 1)) w := hd1.congr_of_eventuallyEq hloc.symm
      exact hd2.deriv.symm
    dsimp only [h]
    rw [hderiv_per, hz_per w (lt_trans hw hδ₁_lt_δb)]
  -- Differentiate `z(x + α) = cexp (I * (sgn * ψ_E x - 2π θ)) * z(x)` along `ℝ`!
  have hh_cohom : ∀ x : ℝ,
      h ((x + α : ℝ) : ℂ) - h (x : ℂ) = (sgn : ℂ) * I * deriv ψ_E (x : ℂ) := by
    intro x
    have hdz_x : HasDerivAt (fun t : ℝ => z (t : ℂ)) (deriv z (x : ℂ)) x :=
      (hz_diff1.differentiableAt (hopen1.mem_nhds (by simp [hδ₁_pos]))).hasDerivAt.comp_ofReal
    have hdz_xα : HasDerivAt (fun t : ℝ => z ((t + α : ℝ) : ℂ))
        (deriv z ((x + α : ℝ) : ℂ)) x := by
      have h1 : HasDerivAt (fun t : ℝ => z (t : ℂ)) (deriv z ((x + α : ℝ) : ℂ)) (x + α) :=
        (hz_diff1.differentiableAt (hopen1.mem_nhds (by simp [hδ₁_pos]))).hasDerivAt.comp_ofReal
      have h2 : HasDerivAt (fun t : ℝ => t + α) 1 x := (hasDerivAt_id' x).add_const α
      have hcomp : HasDerivAt (fun t : ℝ => z ((t + α : ℝ) : ℂ))
          ((1 : ℝ) • deriv z ((x + α : ℝ) : ℂ)) x := h1.scomp x h2
      rwa [one_smul] at hcomp
    have hdψ_x : HasDerivAt (fun t : ℝ => ψ_E (t : ℂ)) (deriv ψ_E (x : ℂ)) x :=
      (hψ_diff.differentiableAt ((isOpen_lt (continuous_abs.comp Complex.continuous_im)
        continuous_const).mem_nhds (by simp [hδ]))).hasDerivAt.comp_ofReal
    set Efac : ℂ := Complex.exp (I * ((sgn : ℂ) * ψ_E (x : ℂ) - 2 * Real.pi * (θ : ℂ)))
    have hdexp : HasDerivAt
        (fun t : ℝ => Complex.exp (I * ((sgn : ℂ) * ψ_E (t : ℂ) - 2 * Real.pi * (θ : ℂ))))
        (Efac * (I * ((sgn : ℂ) * deriv ψ_E (x : ℂ)))) x := by
      have harg : HasDerivAt (fun t : ℝ => I * ((sgn : ℂ) * ψ_E (t : ℂ) - 2 * Real.pi * (θ : ℂ)))
          (I * ((sgn : ℂ) * deriv ψ_E (x : ℂ))) x :=
        ((hdψ_x.const_mul (sgn : ℂ)).sub_const (2 * Real.pi * (θ : ℂ))).const_mul I
      simpa [Efac] using harg.cexp
    have hdRHS : HasDerivAt
        (fun t : ℝ => Complex.exp (I * ((sgn : ℂ) * ψ_E (t : ℂ) - 2 * Real.pi * (θ : ℂ))) *
          z (t : ℂ))
        (Efac * (I * ((sgn : ℂ) * deriv ψ_E (x : ℂ))) * z (x : ℂ) + Efac * deriv z (x : ℂ)) x :=
      hdexp.mul hdz_x
    have hfun_eq : (fun t : ℝ => z ((t + α : ℝ) : ℂ)) =
        fun t : ℝ => Complex.exp (I * ((sgn : ℂ) * ψ_E (t : ℂ) - 2 * Real.pi * (θ : ℂ))) *
          z (t : ℂ) := funext hz_eq
    have hd_eq : deriv z ((x + α : ℝ) : ℂ) =
        Efac * (I * ((sgn : ℂ) * deriv ψ_E (x : ℂ))) * z (x : ℂ) + Efac * deriv z (x : ℂ) :=
      hdz_xα.unique (hfun_eq ▸ hdRHS)
    have hzx_ne : z (x : ℂ) ≠ 0 := hz_ne_strip (x : ℂ) (by simp [hδ₁_pos])
    have hEfac_ne : Efac ≠ 0 := Complex.exp_ne_zero _
    dsimp only [h]
    rw [hz_eq x, hd_eq]
    change (Efac * (I * ((sgn : ℂ) * deriv ψ_E (x : ℂ))) * z (x : ℂ) + Efac * deriv z (x : ℂ)) /
        (Efac * z (x : ℂ)) - deriv z (x : ℂ) / z (x : ℂ) =
      (sgn : ℂ) * I * deriv ψ_E (x : ℂ)
    field_simp [hEfac_ne, hzx_ne]
    ring
  -- Step 7: Extract Fourier decay of `ψ̂_E(k) / (e^{2πi k α} - 1)` from `ĥ(k)` via IBP!
  set η₁ : ℝ := δ₁ / 2
  have hη₁ : 0 < η₁ := half_pos hδ₁_pos
  have hK1_cpt : IsCompact (Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-η₁) η₁) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hK1_sub : Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-η₁) η₁ ⊆ {w : ℂ | |w.im| < δ₁} := fun w hw =>
    lt_of_le_of_lt (abs_le.mpr hw.2) (half_lt_self hδ₁_pos)
  obtain ⟨M₀, hM₀⟩ := hK1_cpt.exists_bound_of_continuousOn (hh_diff.continuousOn.mono hK1_sub)
  set M_h : ℝ := max M₀ 1
  have hMh_pos : 0 < M_h := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hh_fourier : ∀ k : ℤ,
      ‖∫ t in (0 : ℝ)..1, h (t : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))‖ ≤
        M_h * Real.exp (-2 * Real.pi * η₁ * |(k : ℝ)|) :=
    norm_periodicFourier_le_of_strip hη₁ (half_lt_self hδ₁_pos) hMh_pos.le hh_diff hh_per
      (fun w hre him => (hM₀ w ⟨hre, abs_le.mp him⟩).trans (le_max_left _ _))
  refine ⟨M_h, hMh_pos, 2 * Real.pi * η₁, by positivity, fun k hk0 => ?_⟩
  set hhat_k : ℂ :=
    ∫ t in (0 : ℝ)..1, h (t : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))
  set ψhat_k : ℂ :=
    ∫ t in (0 : ℝ)..1, ψ_E (t : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))
  -- LHS Fourier coeff: `∫₀¹ (h(t + α) - h(t)) e^{-2πi k t} dt = (e^{2πi k α} - 1) * hhat_k`.
  have hLHS : (∫ t in (0 : ℝ)..1,
      (h ((t + α : ℝ) : ℂ) - h (t : ℂ)) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))) =
      (Complex.exp (2 * Real.pi * I * (k : ℂ) * (α : ℂ)) - 1) * hhat_k := by
    have hcont_h : Continuous fun t : ℝ => h (t : ℂ) :=
      hh_diff.continuousOn.comp_continuous Complex.continuous_ofReal fun _ => by simp [hδ₁_pos]
    have hcont_e : Continuous fun t : ℝ => Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hshift : (∫ t in (0 : ℝ)..1,
        h ((t + α : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))) =
        Complex.exp (2 * Real.pi * I * (k : ℂ) * (α : ℂ)) * hhat_k := by
      have hrew : (fun t : ℝ => h ((t + α : ℝ) : ℂ) *
            Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))) =
          fun t : ℝ => Complex.exp (2 * Real.pi * I * (k : ℂ) * (α : ℂ)) *
            (h ((t + α : ℝ) : ℂ) *
              Complex.exp (-2 * Real.pi * I * (k : ℂ) * ((t + α : ℝ) : ℂ))) := by
        funext t
        have h1 : Complex.exp (2 * Real.pi * I * (k : ℂ) * (α : ℂ)) *
            Complex.exp (-2 * Real.pi * I * (k : ℂ) * ((t + α : ℝ) : ℂ)) =
            Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        linear_combination -h ((t + α : ℝ) : ℂ) * h1
      rw [hrew, intervalIntegral.integral_const_mul]
      congr 1
      have hper_g : Function.Periodic
          (fun s : ℝ => h (s : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (s : ℂ))) 1 := by
        intro s
        have hexp1 : Complex.exp (-2 * Real.pi * I * (k : ℂ) * ((s + 1 : ℝ) : ℂ)) =
            Complex.exp (-2 * Real.pi * I * (k : ℂ) * (s : ℂ)) := by
          rw [Complex.ofReal_add, Complex.ofReal_one, mul_add, mul_one, Complex.exp_add]
          have h1 : Complex.exp (-2 * Real.pi * I * (k : ℂ)) = 1 := by
            rw [show -2 * Real.pi * I * (k : ℂ) = ((-k : ℤ) : ℂ) * (2 * Real.pi * I) by
              push_cast; ring]
            exact Complex.exp_int_mul_two_pi_mul_I (-k)
          rw [h1, mul_one]
        dsimp only
        rw [Complex.ofReal_add, Complex.ofReal_one, hh_per (s : ℂ) (by simp [hδ₁_pos]),
          ← Complex.ofReal_one, ← Complex.ofReal_add, hexp1]
      rw [intervalIntegral.integral_comp_add_right
        (fun s : ℝ => h (s : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (s : ℂ))) α,
        zero_add, add_comm (1 : ℝ) α]
      have hper_eq := hper_g.intervalIntegral_add_eq α 0
      rw [zero_add] at hper_eq
      exact hper_eq
    have hsplit : (fun t : ℝ => (h ((t + α : ℝ) : ℂ) - h (t : ℂ)) *
          Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))) =
        fun t : ℝ => h ((t + α : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)) -
          h (t : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)) := by
      funext t; ring
    have h1_int : IntervalIntegrable (fun t : ℝ => h ((t + α : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))) volume 0 1 :=
      ((hcont_h.comp (continuous_id.add continuous_const)).mul hcont_e).intervalIntegrable 0 1
    have h2_int : IntervalIntegrable (fun t : ℝ => h (t : ℂ) *
        Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))) volume 0 1 :=
      (hcont_h.mul hcont_e).intervalIntegrable 0 1
    rw [hsplit, intervalIntegral.integral_sub h1_int h2_int, hshift]
    dsimp only [hhat_k]; ring
  -- RHS Fourier coeff via IBP: equals `-sgn * 2π k * ψhat_k`.
  have hRHS : (∫ t in (0 : ℝ)..1,
      ((sgn : ℂ) * I * deriv ψ_E (t : ℂ)) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))) =
      -((sgn : ℂ) * (2 * Real.pi * (k : ℂ))) * ψhat_k := by
    have hopenδ : IsOpen {w : ℂ | |w.im| < δ} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    have hψ_cont : Continuous fun t : ℝ => ψ_E (t : ℂ) :=
      hψ_diff.continuousOn.comp_continuous Complex.continuous_ofReal fun _ => by simp [hδ]
    have hdψ_cont : Continuous fun t : ℝ => deriv ψ_E (t : ℂ) :=
      (hψ_diff.deriv hopenδ).continuousOn.comp_continuous Complex.continuous_ofReal
        fun _ => by simp [hδ]
    have hexp_cont : Continuous fun t : ℝ => Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1)
      (u := fun t : ℝ => ψ_E (t : ℂ)) (u' := fun t : ℝ => deriv ψ_E (t : ℂ))
      (v := fun t : ℝ => Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)))
      (v' := fun t : ℝ => (-2 * Real.pi * I * (k : ℂ)) *
        Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)))
      hψ_cont.continuousOn hexp_cont.continuousOn
      (fun t _ =>
        (hψ_diff.differentiableAt (hopenδ.mem_nhds (by simp [hδ]))).hasDerivAt.comp_ofReal)
      (fun t _ => by
        have hd : HasDerivAt (fun s : ℝ => (-2 * Real.pi * I * (k : ℂ)) * (s : ℂ))
            (-2 * Real.pi * I * (k : ℂ)) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
            (-2 * Real.pi * I * (k : ℂ))
        simpa [mul_comm] using hd.cexp)
      (hdψ_cont.intervalIntegrable 0 1)
      ((continuous_const.mul hexp_cont).intervalIntegrable 0 1)
    have hbdry : ψ_E ((1 : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * ((1 : ℝ) : ℂ)) -
        ψ_E ((0 : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * ((0 : ℝ) : ℂ)) = 0 := by
      have hψ1 : ψ_E ((1 : ℝ) : ℂ) = ψ_E ((0 : ℝ) : ℂ) := by
        simpa using hψ_per 0 (by simp [hδ])
      have hexp1 : Complex.exp (-2 * Real.pi * I * (k : ℂ) * ((1 : ℝ) : ℂ)) = 1 := by
        rw [Complex.ofReal_one, mul_one,
          show -2 * Real.pi * I * (k : ℂ) = ((-k : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I (-k)
      rw [hψ1, hexp1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, sub_self]
    rw [hbdry, zero_sub] at hibp
    have hmul_c : (∫ t in (0 : ℝ)..1,
        ψ_E (t : ℂ) * ((-2 * Real.pi * I * (k : ℂ)) *
          Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)))) =
        (-2 * Real.pi * I * (k : ℂ)) * ψhat_k := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext t; ring
    have hdψ_int : (∫ t in (0 : ℝ)..1,
        deriv ψ_E (t : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))) =
        (2 * Real.pi * I * (k : ℂ)) * ψhat_k := by
      rw [hmul_c] at hibp; linear_combination hibp
    have hpull : (∫ t in (0 : ℝ)..1,
        ((sgn : ℂ) * I * deriv ψ_E (t : ℂ)) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))) =
        ((sgn : ℂ) * I) * ∫ t in (0 : ℝ)..1,
          deriv ψ_E (t : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; funext t; ring
    rw [hpull, hdψ_int]
    have hI2 : I * I = -1 := Complex.I_mul_I
    linear_combination (sgn : ℂ) * (2 * Real.pi * (k : ℂ)) * ψhat_k * hI2
  have hrel : (Complex.exp (2 * Real.pi * I * (k : ℂ) * (α : ℂ)) - 1) * hhat_k =
      -((sgn : ℂ) * (2 * Real.pi * (k : ℂ))) * ψhat_k := by
    rw [← hLHS, ← hRHS]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [hh_cohom t]
  have hden_ne : Complex.exp (2 * Real.pi * I * (k : ℂ) * (α : ℂ)) - 1 ≠ 0 := by
    intro h0
    have h1 : Complex.exp (2 * Real.pi * I * (k : ℂ) * (α : ℂ)) = 1 := sub_eq_zero.mp h0
    rw [show 2 * Real.pi * I * (k : ℂ) * (α : ℂ) = (((k : ℝ) * α : ℝ) : ℂ) * (2 * Real.pi * I) by
      push_cast; ring] at h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1
    have h2pi_ne : (2 * Real.pi * I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hEqC : (((k : ℝ) * α : ℝ) : ℂ) = (m : ℂ) := mul_right_cancel₀ h2pi_ne hm
    have hEqR : (k : ℝ) * α = (m : ℝ) := by exact_mod_cast hEqC
    have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk0
    have hα_rat : α = ((m / k : ℚ) : ℝ) := by
      rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, eq_div_iff hkR]
      linarith
    exact hα ⟨(m / k : ℚ), hα_rat.symm⟩
  have hcoeff_ne : -((sgn : ℂ) * (2 * Real.pi * (k : ℂ))) ≠ 0 := by
    have hsgn_ne : (sgn : ℂ) ≠ 0 := by rcases hsgn_pm with rfl | rfl <;> norm_num
    exact neg_ne_zero.mpr (mul_ne_zero hsgn_ne (mul_ne_zero
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Int.cast_ne_zero.mpr hk0)))
  have hquot : ψhat_k / (Complex.exp (2 * Real.pi * I * (k : ℂ) * (α : ℂ)) - 1) =
      hhat_k / (-((sgn : ℂ) * (2 * Real.pi * (k : ℂ)))) := by
    rw [div_eq_div_iff hden_ne hcoeff_ne]
    linear_combination -hrel
  change ‖ψhat_k / (Complex.exp (2 * Real.pi * I * (k : ℂ) * (α : ℂ)) - 1)‖ ≤ _
  rw [hquot, norm_div, norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_ofNat, Complex.norm_real, Complex.norm_intCast]
  have hsgn_abs : ‖sgn‖ = 1 := by rcases hsgn_pm with rfl | rfl <;> norm_num
  have h2pi_ge1 : (1 : ℝ) ≤ 2 * Real.pi * |(k : ℝ)| := by
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  rw [hsgn_abs, one_mul, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc ‖hhat_k‖ / (2 * Real.pi * |(k : ℝ)|)
      ≤ ‖hhat_k‖ / 1 := div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one h2pi_ge1
    _ = ‖hhat_k‖ := div_one _
    _ ≤ M_h * Real.exp (-2 * Real.pi * η₁ * |(k : ℝ)|) := hh_fourier k
    _ = M_h * Real.exp (-(2 * Real.pi * η₁) * |(k : ℝ)|) := by congr 2; ring

end Piece2_DualEigenfunctionToFourierDecay

/-! ## Section 6: Harmonic Two-Constants, Puig Contradiction, and Five-Regime Assembly -/

section Piece1_HarmonicTwoConstantsAndPuig

/-- Holomorphy of Fourier coefficients `z ↦ ∫₀¹ ψ_hol z t * e^{-2πi k t} dt` on `ball E₀ R`
(`0 < R < r₀`) via Cauchy's derivative estimate and
`hasDerivAt_integral_of_dominated_loc_of_deriv_le`. -/
private theorem differentiableOn_fourierCoeff_of_holomorphic
    {E₀ r₀ R δ : ℝ} (_hR : 0 < R) (hRr₀ : R < r₀) (hδ : 0 < δ)
    {ψ_hol : ℂ → ℂ → ℂ}
    (hdiff_z : ∀ w : ℂ, |w.im| < δ →
      DifferentiableOn ℂ (fun z => ψ_hol z w) (Metric.ball (E₀ : ℂ) r₀))
    (hcont : ContinuousOn (fun p : ℂ × ℂ => ψ_hol p.1 p.2)
      (Metric.ball (E₀ : ℂ) r₀ ×ˢ {w : ℂ | |w.im| < δ}))
    (k : ℤ) :
    DifferentiableOn ℂ
      (fun z => ∫ t in (0 : ℝ)..1,
        ψ_hol z (t : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)))
      (Metric.ball (E₀ : ℂ) R) := by
  intro z₀ hz₀
  have hz₀_r₀ : z₀ ∈ Metric.ball (E₀ : ℂ) r₀ := Metric.ball_subset_ball hRr₀.le hz₀
  obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z₀ hz₀_r₀
  set ρ' : ℝ := ρ / 2
  have hρ'_pos : 0 < ρ' := half_pos hρ_pos
  have hcb : Metric.closedBall z₀ ρ' ⊆ Metric.ball (E₀ : ℂ) r₀ :=
    (Metric.closedBall_subset_ball (half_lt_self hρ_pos)).trans hball
  set ρ₁ : ℝ := ρ' / 2
  have hρ₁_pos : 0 < ρ₁ := half_pos hρ'_pos
  -- Uniform bound `M` on `closedBall z₀ ρ' × [0, 1]`.
  have hK_cpt : IsCompact (Metric.closedBall z₀ ρ' ×ˢ
      ((fun t : ℝ => (t : ℂ)) '' Set.Icc (0 : ℝ) 1)) :=
    (isCompact_closedBall z₀ ρ').prod (isCompact_Icc.image Complex.continuous_ofReal)
  have hK_sub : Metric.closedBall z₀ ρ' ×ˢ ((fun t : ℝ => (t : ℂ)) '' Set.Icc (0 : ℝ) 1) ⊆
      Metric.ball (E₀ : ℂ) r₀ ×ˢ {w : ℂ | |w.im| < δ} := by
    rintro ⟨z, w⟩ ⟨hz, ⟨t, _, rfl⟩⟩
    exact ⟨hcb hz, by simp [hδ]⟩
  obtain ⟨M₀, hM₀⟩ := hK_cpt.exists_bound_of_continuousOn (hcont.mono hK_sub)
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbd_M : ∀ z ∈ Metric.closedBall z₀ ρ', ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖ψ_hol z (t : ℂ)‖ ≤ M :=
    fun z hz t ht => (hM₀ (z, (t : ℂ)) ⟨hz, ⟨t, ht, rfl⟩⟩).trans (le_max_left _ _)
  -- Cauchy derivative bound `‖deriv (fun z => ψ_hol z t) w‖ ≤ M / ρ₁` on `ball z₀ ρ₁ × [0, 1]`.
  have hcauchy_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Metric.ball z₀ ρ₁,
      ‖deriv (fun z => ψ_hol z (t : ℂ)) w‖ ≤ M / ρ₁ := by
    intro t ht w hw
    have hcb_w : Metric.closedBall w ρ₁ ⊆ Metric.closedBall z₀ ρ' := fun u hu => by
      rw [Metric.mem_closedBall, dist_eq_norm] at hu ⊢
      rw [Metric.mem_ball, dist_eq_norm] at hw
      calc ‖u - z₀‖ = ‖(u - w) + (w - z₀)‖ := by ring_nf
        _ ≤ ‖u - w‖ + ‖w - z₀‖ := norm_add_le _ _
        _ ≤ ρ₁ + ρ₁ := by linarith
        _ = ρ' := by dsimp only [ρ₁]; ring
    have hdiff_w : DiffContOnCl ℂ (fun z => ψ_hol z (t : ℂ)) (Metric.ball w ρ₁) :=
      ⟨(hdiff_z (t : ℂ) (by simp [hδ])).mono
          (Metric.ball_subset_closedBall.trans (hcb_w.trans hcb)),
        by
          rw [closure_ball w hρ₁_pos.ne']
          exact (hdiff_z (t : ℂ) (by simp [hδ])).continuousOn.mono (hcb_w.trans hcb)⟩
    have hbd_sph : ∀ u ∈ Metric.sphere w ρ₁, ‖ψ_hol u (t : ℂ)‖ ≤ M := fun u hu =>
      hbd_M u (hcb_w (Metric.sphere_subset_closedBall hu)) t ht
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ₁_pos hdiff_w hbd_sph
  have hcont_t : ∀ w ∈ Metric.ball (E₀ : ℂ) r₀, Continuous fun t : ℝ => ψ_hol w (t : ℂ) :=
    fun w hw => hcont.comp_continuous (continuous_const.prodMk Complex.continuous_ofReal)
      fun _ => ⟨hw, by simp [hδ]⟩
  have hexp_cont : Continuous fun t : ℝ => Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  -- Measurability of `t ↦ deriv (fun z => ψ_hol z t) z₀ * e^{-2πi k t}` on `(0, 1]`.
  have hder_aem : AEStronglyMeasurable
      (fun t : ℝ => deriv (fun z => ψ_hol z (t : ℂ)) z₀ *
        Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)))
      (volume.restrict (Set.Ioc 0 1)) := by
    set N₀ : ℕ := Nat.ceil (1 / ρ₁) + 1
    have hN₀ : ∀ n : ℕ, (1 : ℝ) / ((n + N₀ : ℕ) : ℝ) < ρ₁ := fun n => by
      have h1 : 1 / ρ₁ < ((n + N₀ : ℕ) : ℝ) := by
        have hceil := Nat.le_ceil (1 / ρ₁)
        dsimp only [N₀]; push_cast; linarith
      exact (div_lt_iff₀ (by positivity)).mpr (by
        have := mul_lt_mul_of_pos_right h1 hρ₁_pos
        rw [div_mul_cancel₀ 1 hρ₁_pos.ne'] at this
        linarith)
    have hseq_cont : ∀ n : ℕ, Continuous fun t : ℝ =>
        (((n + N₀ : ℕ) : ℂ) * (ψ_hol (z₀ + (((1 : ℝ) / ((n + N₀ : ℕ) : ℝ) : ℝ) : ℂ)) (t : ℂ) -
          ψ_hol z₀ (t : ℂ))) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)) := fun n => by
      have hmem : z₀ + (((1 : ℝ) / ((n + N₀ : ℕ) : ℝ) : ℝ) : ℂ) ∈ Metric.ball (E₀ : ℂ) r₀ := by
        apply hcb
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by positivity)]
        dsimp only [ρ₁] at hN₀
        linarith [hN₀ n]
      exact (continuous_const.mul ((hcont_t _ hmem).sub (hcont_t z₀ hz₀_r₀))).mul hexp_cont
    refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (fun n => (hseq_cont n).aestronglyMeasurable) ?_
    filter_upwards with t
    have hd := ((hdiff_z (t : ℂ) (by simp [hδ])).differentiableAt
      (Metric.isOpen_ball.mem_nhds hz₀_r₀)).hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope] at hd
    have hlim_seq : Filter.Tendsto
        (fun n : ℕ => z₀ + (((1 : ℝ) / ((n + N₀ : ℕ) : ℝ) : ℝ) : ℂ))
        Filter.atTop (𝓝[≠] z₀) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n + N₀ : ℕ) : ℝ))
            Filter.atTop (𝓝 0) := by
          have hbase := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (Filter.tendsto_add_atTop_nat (Nat.ceil (1 / ρ₁)))
          refine hbase.congr fun n => ?_
          simp only [Function.comp_apply, N₀, Nat.cast_add, Nat.cast_one]; ring_nf
        simpa using tendsto_const_nhds.add (Complex.continuous_ofReal.tendsto 0 |>.comp h0)
      · filter_upwards with n
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero]
        positivity
    have hcomp := (hd.comp hlim_seq).mul_const
      (Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)))
    refine hcomp.congr fun n => ?_
    simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left]
    have hne : (((n + N₀ : ℕ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show (n + N₀ : ℕ) ≠ 0 by omega)
    push_cast; field_simp [hne]
  have hhd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w t => ψ_hol w (t : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)))
    (F' := fun w t => deriv (fun z => ψ_hol z (t : ℂ)) w *
      Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)))
    (bound := fun _ => M / ρ₁) (Metric.ball_mem_nhds z₀ hρ₁_pos)
    (by
      filter_upwards [Metric.ball_mem_nhds z₀ hρ₁_pos] with w hw
      rw [Set.uIoc_of_le zero_le_one]
      have hw_r₀ : w ∈ Metric.ball (E₀ : ℂ) r₀ :=
        hcb (Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_lt_self hρ'_pos).le hw))
      exact ((hcont_t w hw_r₀).mul hexp_cont).aestronglyMeasurable)
    (((hcont_t z₀ hz₀_r₀).mul hexp_cont).intervalIntegrable 0 1)
    (by rwa [Set.uIoc_of_le zero_le_one])
    (by
      filter_upwards with t ht w hw
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [norm_mul]
      have hexp : ‖Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))‖ = 1 := by
        have harg : -2 * Real.pi * I * (k : ℂ) * (t : ℂ) =
            ((-(2 * Real.pi * (k : ℝ) * t) : ℝ) : ℂ) * I := by push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [hexp, mul_one]
      exact hcauchy_bd t ⟨ht.1.le, ht.2⟩ w hw)
    intervalIntegrable_const
    (by
      filter_upwards with t _ w hw
      have hw_r₀ : w ∈ Metric.ball (E₀ : ℂ) r₀ :=
        hcb (Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_lt_self hρ'_pos).le hw))
      exact ((hdiff_z (t : ℂ) (by simp [hδ])).differentiableAt
        (Metric.isOpen_ball.mem_nhds hw_r₀)).hasDerivAt.mul_const _)).2
  exact hhd.differentiableAt.differentiableWithinAt

/-- **No-Interval Contradiction in the Outer Regime (`0 < β(α) < ∞`, `0 < μ ≤ e^{-2 β(α)}`):**
Combines AJ09 Theorem 3.1/3.2, IDS Aubry duality, Schnol–Berezanskii, Anderson localization
(`exp_decay_of_isGoodPhase_of_ge_exp_two_beta`), Piece 2 (`fourier_decay_of_dual_eigenfunction`),
Piece 1 (`harmonic_two_constants_of_pos_measure_any_exp`), and the Puig / Wronskian contradiction
(`not_analytic_rot_reducible_at_resonant_angle`). -/
private theorem not_interval_subset_spectrum_of_pos_beta_le_exp_neg_two_beta
    {α μ θ a b : ℝ} (hα : Irrational α) (hne : (expDiophantineSet α).Nonempty)
    (hβ_pos : 0 < diophantineBetaFinite α) (hμ0 : 0 < μ)
    (hμ_le : μ ≤ Real.exp (-2 * diophantineBetaFinite α)) (hab : a < b)
    (hsub : Set.Ioo a b ⊆ {E : ℝ | (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM α μ θ)}) : False := by
  set β : ℝ := diophantineBetaFinite α
  have hμ1 : μ < 1 := lt_of_le_of_lt hμ_le (Real.exp_lt_one_iff.mpr (by linarith))
  -- Step 1: `lyapunovExponent α μ E = 0` on `(a, b)`.
  have hL0 : ∀ E ∈ Set.Ioo a b, lyapunovExponent α μ E = 0 := fun E hE => by
    rw [lyapunovExponent_eq_max_log_of_mem_spectrum hα μ θ E (hsub hE),
      abs_of_pos hμ0, max_eq_left (Real.log_nonpos hμ0.le hμ1.le)]
  -- Step 2: AJ09 Theorem 3.2 (analytic rotation family) + Theorem 3.1 (IDS lower/upper bounds).
  set E₀ : ℝ := (a + b) / 2
  have haE₀ : a < E₀ := by dsimp only [E₀]; linarith
  have hE₀b : E₀ < b := by dsimp only [E₀]; linarith
  obtain ⟨r₀, δ, C_fam, ψ_fam, hr₀, hδ, hfam, _, hψ_cont, hanti,
      ⟨ψ_hol, hψ_hol_eq, hψ_hol_diff_z, _, _, hψ_hol_cont⟩⟩ :=
    aj09_theorem_3_2 α μ haE₀ hE₀b hL0
  obtain ⟨r₁, hr₁, C₁, hC₁_pos, hν_bounds⟩ :=
    avgSpecMeasure_pos_and_le_volume_of_lyapunov_zero α μ haE₀ hE₀b hL0
  set r : ℝ := min r₀ r₁
  have hr_pos : 0 < r := lt_min hr₀ hr₁
  set R : ℝ := r / 2
  have hR_pos : 0 < R := half_pos hr_pos
  have hRr₀ : R < r₀ := lt_of_lt_of_le (half_lt_self hr_pos) (min_le_left _ _)
  have hRr₁ : R < r₁ := lt_of_lt_of_le (half_lt_self hr_pos) (min_le_right _ _)
  set E₁' : ℝ := E₀ - R / 4
  set E₂' : ℝ := E₀ + R / 4
  have hE12' : E₁' < E₂' := by dsimp only [E₁', E₂']; linarith
  -- Step 3: Holomorphic Fourier coefficients `ψhat_hol k z` on `ball E₀ R` and uniform bound `M_ψ`.
  let ψhat_hol : ℤ → ℂ → ℂ := fun k z =>
    ∫ t in (0 : ℝ)..1, ψ_hol z (t : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))
  have hψhat_diff : ∀ k : ℤ, DifferentiableOn ℂ (ψhat_hol k) (Metric.ball (E₀ : ℂ) R) :=
    fun k => differentiableOn_fourierCoeff_of_holomorphic hR_pos hRr₀ hδ hψ_hol_diff_z hψ_hol_cont k
  have hKψ_cpt : IsCompact (Metric.closedBall (E₀ : ℂ) R ×ˢ
      ((fun t : ℝ => (t : ℂ)) '' Set.Icc (0 : ℝ) 1)) :=
    (isCompact_closedBall (E₀ : ℂ) R).prod (isCompact_Icc.image Complex.continuous_ofReal)
  have hKψ_sub : Metric.closedBall (E₀ : ℂ) R ×ˢ
      ((fun t : ℝ => (t : ℂ)) '' Set.Icc (0 : ℝ) 1) ⊆
      Metric.ball (E₀ : ℂ) r₀ ×ˢ {w : ℂ | |w.im| < δ} := by
    rintro ⟨z, w⟩ ⟨hz, ⟨t, _, rfl⟩⟩
    exact ⟨Metric.closedBall_subset_ball hRr₀ hz, by simp [hδ]⟩
  obtain ⟨M₀, hM₀⟩ := hKψ_cpt.exists_bound_of_continuousOn (hψ_hol_cont.mono hKψ_sub)
  set M_ψ : ℝ := max M₀ 1
  have hMψ_pos : 0 < M_ψ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hψhat_bd : ∀ k : ℤ, ∀ z ∈ Metric.ball (E₀ : ℂ) R, ‖ψhat_hol k z‖ ≤ M_ψ := by
    intro k z hz
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := M_ψ)
      (f := fun t : ℝ => ψ_hol z (t : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)))
      fun t ht => by
        rw [Set.uIoc_of_le zero_le_one] at ht
        rw [norm_mul]
        have hexp : ‖Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))‖ = 1 := by
          have harg : -2 * Real.pi * I * (k : ℂ) * (t : ℂ) =
              ((-(2 * Real.pi * (k : ℝ) * t) : ℝ) : ℂ) * I := by push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        rw [hexp, mul_one]
        exact (hM₀ (z, (t : ℂ)) ⟨Metric.ball_subset_closedBall hz, ⟨t, ⟨ht.1.le, ht.2⟩, rfl⟩⟩).trans
          (le_max_left _ _)
    dsimp only [ψhat_hol]
    simpa using h1
  -- Small-divisor lower bound for `β + 1 > β`.
  have hdioph : isExpDiophantine α (β + 1) :=
    isExpDiophantine_of_gt_diophantineBetaFinite hne (by linarith)
  obtain ⟨C_d, hCd_pos, hCd⟩ := norm_exp_sub_one_ge_of_isExpDiophantine hdioph
  let f_k : ℤ → ℂ → ℂ := fun k z =>
    ψhat_hol k z / (Complex.exp (2 * Real.pi * I * (k : ℂ) * (α : ℂ)) - 1)
  have hfk_diff : ∀ k : ℤ, DifferentiableOn ℂ (f_k k) (Metric.ball (E₀ : ℂ) R) := fun k =>
    (hψhat_diff k).div_const _
  have hfk_bd : ∀ k : ℤ, k ≠ 0 → ∀ z ∈ Metric.ball (E₀ : ℂ) R,
      ‖f_k k z‖ ≤ (M_ψ / C_d) * Real.exp ((β + 1) * |(k : ℝ)|) := by
    intro k hk0 z hz
    dsimp only [f_k]
    rw [norm_div]
    have hden_pos : 0 < C_d * Real.exp (-(β + 1) * |(k : ℝ)|) := by positivity
    calc ‖ψhat_hol k z‖ / ‖Complex.exp (2 * Real.pi * I * (k : ℂ) * (α : ℂ)) - 1‖
        ≤ M_ψ / (C_d * Real.exp (-(β + 1) * |(k : ℝ)|)) :=
          div_le_div₀ hMψ_pos.le (hψhat_bd k z hz) hden_pos (hCd k hk0)
      _ = (M_ψ / C_d) * Real.exp ((β + 1) * |(k : ℝ)|) := by
          rw [div_mul_eq_div_div, div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring
  -- Step 4: Closed measurable sets `A N m ⊆ Icc E₁' E₂'` covering dual-localized energies!
  let A : ℕ → ℕ → Set ℝ := fun N m =>
    {E ∈ Set.Icc E₁' E₂' | ∀ k : ℤ, k ≠ 0 →
      ‖f_k k (E : ℂ)‖ ≤ ((N + 1 : ℕ) : ℝ) * Real.exp (-(1 / ((m + 1 : ℕ) : ℝ)) * |(k : ℝ)|)}
  have hIcc_ball : ∀ E ∈ Set.Icc E₁' E₂', (E : ℂ) ∈ Metric.ball (E₀ : ℂ) R := fun E hE => by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_lt_iff]
    exact ⟨by dsimp only [E₂'] at hE; linarith [hE.2], by dsimp only [E₁'] at hE; linarith [hE.1]⟩
  have hA_closed : ∀ N m : ℕ, IsClosed (A N m) := fun N m => by
    have hA_eq : A N m = Set.Icc E₁' E₂' ∩ ⋂ (k : ℤ), ⋂ (_ : k ≠ 0),
        (Set.Icc E₁' E₂' ∩ {E : ℝ | ‖f_k k (E : ℂ)‖ ≤ ((N + 1 : ℕ) : ℝ) *
          Real.exp (-(1 / ((m + 1 : ℕ) : ℝ)) * |(k : ℝ)|)}) := by
      ext E; simp only [A, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun k hk => ⟨h1, h2 k hk⟩⟩,
        fun ⟨h1, h2⟩ => ⟨h1, fun k hk => (h2 k hk).2⟩⟩
    rw [hA_eq]
    refine isClosed_Icc.inter (isClosed_iInter fun k => isClosed_iInter fun _ => ?_)
    have hcont_k : ContinuousOn (fun E : ℝ => ‖f_k k (E : ℂ)‖) (Set.Icc E₁' E₂') :=
      continuous_norm.comp_continuousOn
        ((hfk_diff k).continuousOn.comp Complex.continuous_ofReal.continuousOn hIcc_ball)
    have hpre : Set.Icc E₁' E₂' ∩ {E : ℝ | ‖f_k k (E : ℂ)‖ ≤ ((N + 1 : ℕ) : ℝ) *
        Real.exp (-(1 / ((m + 1 : ℕ) : ℝ)) * |(k : ℝ)|)} =
        Set.Icc E₁' E₂' ∩ (fun E : ℝ => ‖f_k k (E : ℂ)‖) ⁻¹'
          Set.Iic (((N + 1 : ℕ) : ℝ) * Real.exp (-(1 / ((m + 1 : ℕ) : ℝ)) * |(k : ℝ)|)) := rfl
    rw [hpre]
    exact hcont_k.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  -- Step 5: `avgSpecMeasure α μ (Ioo E₁' E₂' \ ⋃ N m, A N m) = 0` via Aubry + Schnol + Piece 2.
  set U : Set ℝ := ⋃ N : ℕ, ⋃ m : ℕ, A N m
  have hU_meas : MeasurableSet U :=
    MeasurableSet.iUnion fun N => MeasurableSet.iUnion fun m => (hA_closed N m).measurableSet
  set B : Set ℝ := Set.Ioo E₁' E₂' \ U
  have hB_meas : MeasurableSet B := measurableSet_Ioo.diff hU_meas
  have hνB_zero' : avgSpecMeasure α μ B = 0 := by
    rw [avgSpecMeasure_aubry_duality α hμ0.ne' hB_meas,
      ← (avgSpecMeasure_eq_lintegral_specMeasure α μ⁻¹ ((measurable_const_mul μ) hB_meas)).2]
    have hμinv_ge : Real.exp (2 * β) ≤ |μ⁻¹| := by
      rw [abs_of_pos (inv_pos.mpr hμ0), show 2 * β = -(-2 * β) by ring, Real.exp_neg]
      exact inv_anti₀ hμ0 hμ_le
    have hae_good : ∀ᵐ φ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), IsGoodPhase hα φ :=
      ae_restrict_of_ae (ae_isGoodPhase hα)
    have hae_zero : (fun φ : ℝ => specMeasure (almostMathieuCLM α μ⁻¹ φ)
        (isSelfAdjoint_almostMathieuCLM α μ⁻¹ φ) ((fun E' : ℝ => μ * E') ⁻¹' B))
        =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] fun _ => (0 : ℝ≥0∞) := by
      filter_upwards [hae_good] with φ hgood
      set μ_φ := specMeasure (almostMathieuCLM α μ⁻¹ φ) (isSelfAdjoint_almostMathieuCLM α μ⁻¹ φ)
      have hdisj : ∀ᵐ E' ∂μ_φ, E' ∉ (fun E' : ℝ => μ * E') ⁻¹' B := by
        filter_upwards [schnol_berezanskii_ae α μ⁻¹ φ] with E'
          ⟨hspec', u, husol, hu0, Cu, hCu_pos, hCu⟩
        intro hmemB
        have hE_Ioo : μ * E' ∈ Set.Ioo E₁' E₂' := hmemB.1
        have hE_notU : μ * E' ∉ U := hmemB.2
        have hpoly : ∃ C_u > 0, ∃ d_u : ℕ, ∀ x : ℤ, ‖u x‖ ≤ C_u * (1 + |(x : ℝ)|) ^ d_u :=
          ⟨Cu, hCu_pos, 1, fun x => by simpa using hCu x⟩
        obtain ⟨C_dec, hCdec_pos, c_dec, hcdec_pos, hdec⟩ :=
          exp_decay_of_isGoodPhase_of_ge_exp_two_beta hα hne hβ_pos hμinv_ge hgood hspec'
            husol (by rw [hu0]; exact one_ne_zero) hpoly
        set E : ℝ := μ * E'
        have hE_r₀ : E ∈ Set.Ioo (E₀ - r₀) (E₀ + r₀) := by
          have : E₁' ≥ E₀ - r₀ := by dsimp only [E₁']; linarith
          have : E₂' ≤ E₀ + r₀ := by dsimp only [E₂']; linarith
          exact ⟨by linarith [hE_Ioo.1], by linarith [hE_Ioo.2]⟩
        obtain ⟨hC_diff, hψ_diff, hC_per, hψ_per, hC_det, hC_real, hψ_real, hC_conj⟩ :=
          hfam E hE_r₀
        have hE'_eq : E / μ = E' := mul_div_cancel_left₀ E' hμ0.ne'
        obtain ⟨M_h, hMh_pos, c_h, hch_pos, hMh_bd⟩ :=
          fourier_decay_of_dual_eigenfunction hα hμ0 hδ hCdec_pos hcdec_pos
            (hE'_eq.symm ▸ husol) (by rw [hu0]; exact one_ne_zero) hdec
            hC_diff hψ_diff hC_per hψ_per hC_det hC_real hψ_real hC_conj
        set N : ℕ := Nat.ceil M_h
        set m : ℕ := Nat.ceil (1 / c_h)
        have hE_in_A : E ∈ A N m := by
          refine ⟨⟨hE_Ioo.1.le, hE_Ioo.2.le⟩, fun k hk0 => ?_⟩
          have hf_eq : f_k k (E : ℂ) =
              (∫ t in (0 : ℝ)..1, ψ_fam E (t : ℂ) *
                Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))) /
              (Complex.exp (2 * Real.pi * I * (k : ℂ) * (α : ℂ)) - 1) := by
            dsimp only [f_k, ψhat_hol]
            congr 1
            refine intervalIntegral.integral_congr fun t _ => ?_
            rw [hψ_hol_eq E hE_r₀ (t : ℂ) (by simp [hδ])]
          rw [hf_eq]
          have hMN : M_h ≤ ((N + 1 : ℕ) : ℝ) := by
            have := Nat.le_ceil M_h; dsimp only [N]; push_cast; linarith
          have hcm : 1 / ((m + 1 : ℕ) : ℝ) ≤ c_h := by
            have h1 : 1 / c_h ≤ (m : ℝ) := Nat.le_ceil (1 / c_h)
            have h2 : 1 / c_h ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
            rw [div_le_iff₀ (by positivity)]
            have h3 := mul_le_mul_of_nonneg_right h2 hch_pos.le
            rw [div_mul_cancel₀ 1 hch_pos.ne'] at h3
            linarith
          calc _ ≤ M_h * Real.exp (-c_h * |(k : ℝ)|) := hMh_bd k hk0
            _ ≤ ((N + 1 : ℕ) : ℝ) * Real.exp (-(1 / ((m + 1 : ℕ) : ℝ)) * |(k : ℝ)|) := by
                refine mul_le_mul hMN (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
                nlinarith [abs_nonneg (k : ℝ)]
        exact hE_notU (Set.mem_iUnion.mpr ⟨N, Set.mem_iUnion.mpr ⟨m, hE_in_A⟩⟩)
      exact measure_mono_null (fun E' hE' => not_not.mpr hE') (ae_iff.mp hdisj)
    rw [lintegral_congr_ae hae_zero, lintegral_zero]
  -- Step 6: Extract `N₀, m₀` with `0 < volume (A N₀ m₀)`!
  have hν_pos : 0 < avgSpecMeasure α μ (Set.Ioo E₁' E₂') :=
    (hν_bounds (by dsimp only [E₁']; linarith) hE12' (by dsimp only [E₂']; linarith)).1
  have hνU_pos : 0 < avgSpecMeasure α μ U := by
    by_contra h0
    push Not at h0
    have hU0 : avgSpecMeasure α μ U = 0 := le_antisymm h0 zero_le
    have hsub_BU : Set.Ioo E₁' E₂' ⊆ B ∪ U := fun E hE => by
      by_cases hEU : E ∈ U
      · exact Or.inr hEU
      · exact Or.inl ⟨hE, hEU⟩
    have hle : avgSpecMeasure α μ (Set.Ioo E₁' E₂') ≤ 0 :=
      (measure_mono hsub_BU).trans ((measure_union_le B U).trans (by rw [hνB_zero', hU0, add_zero]))
    exact not_le_of_gt hν_pos hle
  have hex_Nm : ∃ N₀ m₀ : ℕ, 0 < avgSpecMeasure α μ (A N₀ m₀) := by
    by_contra hall
    push Not at hall
    have hzero : avgSpecMeasure α μ U = 0 := by
      refine le_antisymm ?_ zero_le
      have hall0 : ∀ N m, avgSpecMeasure α μ (A N m) = 0 :=
        fun N m => le_antisymm (hall N m) zero_le
      calc avgSpecMeasure α μ U
          ≤ ∑' N : ℕ, avgSpecMeasure α μ (⋃ m : ℕ, A N m) := measure_iUnion_le _
        _ ≤ ∑' N : ℕ, ∑' m : ℕ, avgSpecMeasure α μ (A N m) :=
            tsum_le_tsum fun N => measure_iUnion_le _
        _ = 0 := by simp [hall0]
    exact hνU_pos.ne' hzero
  obtain ⟨N₀, m₀, hνA_pos⟩ := hex_Nm
  have hA_sub_Ioo : A N₀ m₀ ⊆ Set.Ioo (E₀ - R / 2) (E₀ + R / 2) := fun E hE =>
    ⟨by have h1 := hE.1.1; dsimp only [E₁'] at h1; linarith,
     by have h2 := hE.1.2; dsimp only [E₂'] at h2; linarith⟩
  have hA_vol_pos : 0 < volume (A N₀ m₀) := by
    have hle := (hν_bounds (by linarith : E₀ - r₁ < E₀ - R / 2)
      (by linarith : E₀ - R / 2 < E₀ + R / 2)
      (by linarith : E₀ + R / 2 < E₀ + r₁)).2 (A N₀ m₀) hA_sub_Ioo
    by_contra h0
    push Not at h0
    have hv0 : volume (A N₀ m₀) = 0 := le_antisymm h0 zero_le
    rw [hv0, mul_zero] at hle
    exact not_le_of_gt hνA_pos hle
  -- Step 7: Piece 1 (`harmonic_two_constants_of_pos_measure_any_exp`) propagates decay to a ball!
  set c₀ : ℝ := 1 / ((m₀ + 1 : ℕ) : ℝ)
  have hc₀_pos : 0 < c₀ := by positivity
  set M_const : ℝ := max (M_ψ / C_d) ((N₀ + 1 : ℕ) : ℝ)
  have hMc_pos : 0 < M_const := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  set γ : ℝ := (β + 1 + c₀ / 2) / (β + 1 + c₀)
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨E_star, hE_star_A, r_star, hr_star_pos, hcb_sub, htwo⟩ :=
    harmonic_two_constants_of_pos_measure_any_exp hR_pos hγ0 hγ1
      (hA_closed N₀ m₀).measurableSet hA_sub_Ioo hA_vol_pos
  have hfk_ball_decay : ∀ k : ℤ, k ≠ 0 → ∀ z ∈ Metric.closedBall (E_star : ℂ) r_star,
      ‖f_k k z‖ ≤ M_const * Real.exp (-(c₀ / 2) * |(k : ℝ)|) := by
    intro k hk0 z hz
    set M_k : ℝ := M_const * Real.exp ((β + 1) * |(k : ℝ)|)
    set ε_k : ℝ := M_const * Real.exp (-c₀ * |(k : ℝ)|)
    have hεk_pos : 0 < ε_k := by positivity
    have hεM : ε_k ≤ M_k := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hMc_pos.le
      nlinarith [abs_nonneg (k : ℝ)]
    have hbd_M : ∀ w ∈ Metric.ball (E₀ : ℂ) R, ‖f_k k w‖ ≤ M_k := fun w hw =>
      (hfk_bd k hk0 w hw).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    have hbd_A : ∀ t ∈ A N₀ m₀, ‖f_k k (t : ℂ)‖ ≤ ε_k := fun t ht =>
      (ht.2 k hk0).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    have hres := htwo (f_k k) M_k ε_k hεk_pos hεM (hfk_diff k) hbd_M hbd_A z hz
    refine hres.trans_eq ?_
    dsimp only [M_k, ε_k]
    rw [Real.mul_rpow hMc_pos.le (Real.exp_pos _).le,
      Real.mul_rpow hMc_pos.le (Real.exp_pos _).le,
      ← Real.exp_mul, ← Real.exp_mul]
    have hM_comb : M_const ^ (1 - γ) * M_const ^ γ = M_const := by
      rw [← Real.rpow_add hMc_pos, sub_add_cancel, Real.rpow_one]
    have hexp_comb : ((β + 1) * |(k : ℝ)|) * (1 - γ) + (-c₀ * |(k : ℝ)|) * γ =
        -(c₀ / 2) * |(k : ℝ)| := by
      dsimp only [γ]
      have hden : β + 1 + c₀ ≠ 0 := by positivity
      field_simp [hden]; ring
    calc M_const ^ (1 - γ) * Real.exp ((β + 1) * |(k : ℝ)| * (1 - γ)) *
          (M_const ^ γ * Real.exp (-c₀ * |(k : ℝ)| * γ))
        = (M_const ^ (1 - γ) * M_const ^ γ) *
            (Real.exp ((β + 1) * |(k : ℝ)| * (1 - γ)) * Real.exp (-c₀ * |(k : ℝ)| * γ)) := by ring
      _ = M_const * Real.exp (-(c₀ / 2) * |(k : ℝ)|) := by
          rw [hM_comb, ← Real.exp_add, hexp_comb]
  -- Step 8: Pick resonant `E_res ∈ [E_star - r_res, E_star + r_res]` and trigger Puig.
  set r_res : ℝ := min (r_star / 2) (R / 4)
  have hr_res_pos : 0 < r_res := lt_min (half_pos hr_star_pos) (by positivity)
  set a_res : ℝ := E_star - r_res
  set b_res : ℝ := E_star + r_res
  have hab_res : a_res < b_res := by dsimp only [a_res, b_res]; linarith
  have hIcc_res_r₀ : Set.Icc a_res b_res ⊆ Set.Ioo (E₀ - r₀) (E₀ + r₀) := fun E hE => by
    have hE_star_Ioo := hA_sub_Ioo hE_star_A
    have hr_le : r_res ≤ R / 4 := min_le_right _ _
    exact ⟨by dsimp only [a_res] at hE; linarith [hE.1, hE_star_Ioo.1],
      by dsimp only [b_res] at hE; linarith [hE.2, hE_star_Ioo.2]⟩
  set ρ : ℝ → ℝ := fun E => ∫ x in (0 : ℝ)..1, (ψ_fam E (x : ℂ)).re
  have hρ_lt : ρ b_res < ρ a_res :=
    hanti (hIcc_res_r₀ (Set.left_mem_Icc.mpr hab_res.le))
      (hIcc_res_r₀ (Set.right_mem_Icc.mpr hab_res.le)) hab_res
  have hρ_cont : ContinuousOn ρ (Set.Icc a_res b_res) := by
    have hcont2 : ContinuousOn (fun p : ℝ × ℝ => (ψ_fam p.1 (p.2 : ℂ)).re)
        (Set.Icc a_res b_res ×ˢ Set.Icc (0 : ℝ) 1) :=
      Complex.continuous_re.comp_continuousOn
        (hψ_cont.comp
          (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)).continuousOn
          fun p hp => ⟨hIcc_res_r₀ hp.1, by simp [hδ]⟩)
    obtain ⟨B_ρ, hB_ρ⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont2
    intro E hE
    refine ContinuousWithinAt.congr
      (f := fun t : ℝ => ∫ x in Set.Ioc (0 : ℝ) 1, (ψ_fam t (x : ℂ)).re)
      ?_ (fun _ _ => intervalIntegral.integral_of_le zero_le_one)
      (intervalIntegral.integral_of_le zero_le_one)
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => B_ρ)
      ?_ ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hct : ContinuousOn (fun x : ℝ => (ψ_fam t (x : ℂ)).re) (Set.Icc 0 1) :=
        hcont2.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx => ⟨ht, hx⟩
      exact (hct.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hB_ρ (t, x) ⟨ht, Set.Ioc_subset_Icc_self hx⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact (hcont2.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht => ⟨ht, Set.Ioc_subset_Icc_self hx⟩) E hE
  have hdense : Dense (AddSubgroup.closure ({α, 1} : Set ℝ) : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using hα)
  have hIoo_ne : (Set.Ioo (ρ b_res / Real.pi) (ρ a_res / Real.pi)).Nonempty :=
    ⟨(ρ b_res / Real.pi + ρ a_res / Real.pi) / 2, by
      have hlt : ρ b_res / Real.pi < ρ a_res / Real.pi := div_lt_div_of_pos_right hρ_lt Real.pi_pos
      exact ⟨by linarith, by linarith⟩⟩
  obtain ⟨y_rat, hy_Ioo, hy_mem⟩ := hdense.inter_open_nonempty _ isOpen_Ioo hIoo_ne
  have hform : ∀ y ∈ AddSubgroup.closure ({α, 1} : Set ℝ),
      ∃ m n : ℤ, y = (m : ℝ) * α + (n : ℝ) := by
    intro y hy
    refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hy
    · intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    · exact ⟨0, 0, by simp⟩
    · rintro _ _ _ _ ⟨m₁, n₁, rfl⟩ ⟨m₂, n₂, rfl⟩; exact ⟨m₁ + m₂, n₁ + n₂, by push_cast; ring⟩
    · rintro _ _ ⟨m, n, rfl⟩; exact ⟨-m, -n, by push_cast; ring⟩
  obtain ⟨m_res, n_res, rfl⟩ := hform y_rat hy_mem
  set ρ_star : ℝ := Real.pi * ((m_res : ℝ) * α + (n_res : ℝ))
  have hρ_star_mem : ρ_star ∈ Set.Icc (ρ b_res) (ρ a_res) :=
    ⟨((div_lt_iff₀ Real.pi_pos).mp hy_Ioo.1).le.trans_eq (by dsimp only [ρ_star]; ring),
      (by dsimp only [ρ_star]; linarith [(lt_div_iff₀ Real.pi_pos).mp hy_Ioo.2])⟩
  obtain ⟨E_res, hE_res_Icc, hρ_eq⟩ := intermediate_value_Icc' hab_res.le hρ_cont hρ_star_mem
  have hE_res_r₀ : E_res ∈ Set.Ioo (E₀ - r₀) (E₀ + r₀) := hIcc_res_r₀ hE_res_Icc
  have hE_res_cb : (E_res : ℂ) ∈ Metric.closedBall (E_star : ℂ) r_star := by
    rw [Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_sub_le_iff]
    have hle : r_res ≤ r_star / 2 := min_le_left _ _
    exact ⟨by dsimp only [b_res] at hE_res_Icc; linarith [hE_res_Icc.2],
      by dsimp only [a_res] at hE_res_Icc; linarith [hE_res_Icc.1]⟩
  obtain ⟨hC_diff, hψ_diff, hC_per, hψ_per, hC_det, hC_real, hψ_real, hC_conj⟩ :=
    hfam E_res hE_res_r₀
  -- Step 9: Solve the cohomological equation `g(x + α) - g(x) = ψ_fam E_res x - ρ_star`.
  let ψhat : ℤ → ℂ := fun k =>
    ∫ t in (0 : ℝ)..1, ψ_fam E_res (t : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))
  let ghat : ℤ → ℂ := fun k =>
    if k = 0 then 0 else ψhat k / (Complex.exp (2 * Real.pi * I * (k : ℂ) * (α : ℂ)) - 1)
  have hghat_bd : ∀ k : ℤ, ‖ghat k‖ ≤ M_const * Real.exp (-(c₀ / 2) * |(k : ℝ)|) := by
    intro k
    dsimp only [ghat]
    split_ifs with hk0
    · simp only [norm_zero]; positivity
    · have hEq : ψhat k / (Complex.exp (2 * Real.pi * I * (k : ℂ) * (α : ℂ)) - 1) =
          f_k k (E_res : ℂ) := by
        dsimp only [f_k, ψhat, ψhat_hol]
        congr 1
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [hψ_hol_eq E_res hE_res_r₀ (t : ℂ) (by simp [hδ])]
      rw [hEq]
      exact hfk_ball_decay k hk0 (E_res : ℂ) hE_res_cb
  set δ' : ℝ := min (δ / 2) (c₀ / (16 * Real.pi))
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ) (by positivity)
  have hδ'_lt_δ : δ' < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  let g : ℂ → ℂ := fun w => ∑' k : ℤ, ghat k * Complex.exp (2 * Real.pi * I * (k : ℂ) * w)
  have hterm_g : ∀ (k : ℤ) (w : ℂ), |w.im| ≤ 2 * δ' →
      ‖ghat k * Complex.exp (2 * Real.pi * I * (k : ℂ) * w)‖ ≤
        M_const * Real.exp (-(c₀ / 4) * |(k : ℝ)|) := by
    intro k w hw
    rw [norm_mul, Complex.norm_exp]
    have hre : (2 * Real.pi * I * (k : ℂ) * w).re = -2 * Real.pi * (k : ℝ) * w.im := by
      have h1 : 2 * Real.pi * I * (k : ℂ) * w =
          ((-2 * Real.pi * (k : ℝ) * w.im : ℝ) : ℂ) +
            ((2 * Real.pi * (k : ℝ) * w.re : ℝ) : ℂ) * I := by
        have hw_eq : w = (w.re : ℂ) + (w.im : ℂ) * I := (Complex.re_add_im w).symm
        conv_lhs => rw [hw_eq]
        push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [h1]; simp
    rw [hre]
    have hexp_le : Real.exp (-2 * Real.pi * (k : ℝ) * w.im) ≤
        Real.exp ((c₀ / 4) * |(k : ℝ)|) := by
      refine Real.exp_le_exp.mpr ?_
      have hw_c : |w.im| ≤ c₀ / (8 * Real.pi) := by
        have hδ'_le : δ' ≤ c₀ / (16 * Real.pi) := min_le_right _ _
        calc |w.im| ≤ 2 * δ' := hw
          _ ≤ 2 * (c₀ / (16 * Real.pi)) := by linarith
          _ = c₀ / (8 * Real.pi) := by field_simp [Real.pi_pos.ne']; ring
      have h1 : -2 * Real.pi * (k : ℝ) * w.im ≤ |(-2 * Real.pi * (k : ℝ) * w.im)| := le_abs_self _
      have h2 : |(-2 * Real.pi * (k : ℝ) * w.im)| = 2 * Real.pi * |(k : ℝ)| * |w.im| := by
        rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
      have h3 : 2 * Real.pi * |(k : ℝ)| * |w.im| ≤
          2 * Real.pi * |(k : ℝ)| * (c₀ / (8 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hw_c (by positivity)
      have h4 : 2 * Real.pi * |(k : ℝ)| * (c₀ / (8 * Real.pi)) = (c₀ / 4) * |(k : ℝ)| := by
        field_simp [Real.pi_pos.ne']; ring
      linarith
    calc ‖ghat k‖ * Real.exp (-2 * Real.pi * (k : ℝ) * w.im)
        ≤ (M_const * Real.exp (-(c₀ / 2) * |(k : ℝ)|)) * Real.exp ((c₀ / 4) * |(k : ℝ)|) :=
          mul_le_mul (hghat_bd k) hexp_le (Real.exp_pos _).le (by positivity)
      _ = M_const * Real.exp (-(c₀ / 4) * |(k : ℝ)|) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hsum_g : Summable fun k : ℤ => M_const * Real.exp (-(c₀ / 4) * |(k : ℝ)|) := by
    have hr : Real.exp (-(c₀ / 4)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hnat : Summable fun n : ℕ => M_const * (Real.exp (-(c₀ / 4))) ^ n :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left M_const
    have hpos : Summable fun n : ℕ => M_const * Real.exp (-(c₀ / 4) * |(n : ℝ)|) :=
      hnat.congr fun n => by rw [← Real.exp_nat_mul, abs_of_nonneg (Nat.cast_nonneg n)]; ring_nf
    exact summable_int_iff_summable_nat_and_neg.mpr
      ⟨by simpa using hpos, by simpa [abs_neg] using hpos⟩
  have hg_diff : DifferentiableOn ℂ g {w : ℂ | |w.im| < δ'} :=
    differentiableOn_tsum_of_summable_norm hsum_g
      (fun k => Differentiable.differentiableOn ((differentiable_const _).mul
        (Complex.differentiable_exp.comp ((differentiable_const _).mul differentiable_id))))
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
      fun k w hw => hterm_g k w (by have : |w.im| < δ' := hw; linarith)
  have hg_per : ∀ w : ℂ, |w.im| < δ' → g (w + 1) = g w := fun w _ => by
    dsimp only [g]
    congr 1; funext k
    rw [mul_add, mul_one, Complex.exp_add]
    have hexp1 : Complex.exp (2 * Real.pi * I * (k : ℂ)) = 1 := by
      rw [show 2 * Real.pi * I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hexp1, mul_one]
  have hghat_conj : ∀ k : ℤ, ghat (-k) = starRingEnd ℂ (ghat k) := by
    intro k
    have hψ_conj : ψhat (-k) = starRingEnd ℂ (ψhat k) := by
      dsimp only [ψhat]
      have hc : Continuous fun t : ℝ => ψ_fam E_res (t : ℂ) *
          Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)) :=
        (hψ_diff.continuousOn.comp_continuous Complex.continuous_ofReal fun _ => by simp [hδ]).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      change _ = Complex.conjCLE.toContinuousLinearMap
        (∫ t in (0 : ℝ)..1, ψ_fam E_res (t : ℂ) *
          Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)))
      rw [← Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
        (hc.intervalIntegrable 0 1)]
      refine intervalIntegral.integral_congr fun t _ => ?_
      change ψ_fam E_res (t : ℂ) * Complex.exp (-2 * Real.pi * I * ((-k : ℤ) : ℂ) * (t : ℂ)) =
        starRingEnd ℂ
          (ψ_fam E_res (t : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)))
      rw [map_mul, ← Complex.exp_conj, Complex.conj_eq_iff_im.mpr (hψ_real t)]
      congr 2
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]
      push_cast; ring
    dsimp only [ghat]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk0
      simp only [hk0, hnk, ↓reduceIte, map_div₀, map_sub, map_one, ← Complex.exp_conj, ← hψ_conj]
      congr 3
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]
      push_cast; ring
  have hg_real : ∀ x : ℝ, (g (x : ℂ)).im = 0 := fun x => by
    rw [← Complex.conj_eq_iff_im]
    dsimp only [g]
    rw [← Complex.conjCLE_apply, Complex.conjCLE.map_tsum, ← (Equiv.neg ℤ).tsum_eq]
    congr 1; funext k
    simp only [Equiv.neg_apply, Complex.conjCLE_apply, map_mul, ← Complex.exp_conj,
      hghat_conj k, starRingEnd_self_apply]
    congr 2
    simp only [Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]
    push_cast; ring
  have hg_cohom : ∀ x : ℝ, (g ((x + α : ℝ) : ℂ)).re - (g (x : ℂ)).re =
      (ψ_fam E_res (x : ℂ)).re - ρ_star := by
    intro x
    have hC : g ((x + α : ℝ) : ℂ) - g (x : ℂ) = ψ_fam E_res (x : ℂ) - (ρ_star : ℂ) := by
      have hsum1 : Summable fun k : ℤ =>
          ghat k * Complex.exp (2 * Real.pi * I * (k : ℂ) * ((x + α : ℝ) : ℂ)) :=
        Summable.of_norm_bounded hsum_g fun k => hterm_g k _ (by simp [hδ'_pos.le])
      have hsum2 : Summable fun k : ℤ =>
          ghat k * Complex.exp (2 * Real.pi * I * (k : ℂ) * (x : ℂ)) :=
        Summable.of_norm_bounded hsum_g fun k => hterm_g k _ (by simp [hδ'_pos.le])
      have hdiff_sum : g ((x + α : ℝ) : ℂ) - g (x : ℂ) =
          ∑' k : ℤ, (if k = 0 then (0 : ℂ) else ψhat k) *
            Complex.exp (2 * Real.pi * I * (k : ℂ) * (x : ℂ)) := by
        dsimp only [g]
        rw [← hsum1.tsum_sub hsum2]
        congr 1; funext k
        dsimp only [ghat]
        split_ifs with hk0
        · simp
        · have hne : Complex.exp (2 * Real.pi * I * (k : ℂ) * (α : ℂ)) - 1 ≠ 0 :=
            norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hCd k hk0))
          have hexp : Complex.exp (2 * Real.pi * I * (k : ℂ) * ((x + α : ℝ) : ℂ)) =
              Complex.exp (2 * Real.pi * I * (k : ℂ) * (α : ℂ)) *
                Complex.exp (2 * Real.pi * I * (k : ℂ) * (x : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [hexp]; field_simp [hne]
      have hψ0 : ψhat 0 = (ρ_star : ℂ) := by
        dsimp only [ψhat]
        simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
        rw [← hρ_eq]; dsimp only [ρ]
        have hre_eq : (fun t : ℝ => ψ_fam E_res (t : ℂ)) =
            fun t : ℝ => ((ψ_fam E_res (t : ℂ)).re : ℂ) := by
          funext t; apply Complex.ext <;> simp [hψ_real t]
        rw [hre_eq, intervalIntegral.integral_ofReal]
      have hinv := periodic_eq_tsum_fourier hδ hψ_diff hψ_per x
      have hsum_ψ : Summable fun k : ℤ =>
          ψhat k * Complex.exp (2 * Real.pi * I * (k : ℂ) * (x : ℂ)) := by
        set η : ℝ := δ / 2
        have hη : 0 < η := half_pos hδ
        have hK_cpt : IsCompact (Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-η) η) :=
          isCompact_Icc.reProdIm isCompact_Icc
        obtain ⟨M₁, hM₁⟩ := hK_cpt.exists_bound_of_continuousOn
          (hψ_diff.continuousOn.mono fun w hw => lt_of_le_of_lt (abs_le.mpr hw.2) (half_lt_self hδ))
        set M' : ℝ := max M₁ 0
        have hψ_dec : ∀ k : ℤ, ‖ψhat k‖ ≤ M' * Real.exp (-2 * Real.pi * η * |(k : ℝ)|) :=
          norm_periodicFourier_le_of_strip hη (half_lt_self hδ) (le_max_right _ _) hψ_diff hψ_per
            (fun w hre him => (hM₁ w ⟨hre, abs_le.mp him⟩).trans (le_max_left _ _))
        have hr : Real.exp (-2 * Real.pi * η) < 1 :=
          Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
        have hnat : Summable fun n : ℕ => M' * (Real.exp (-2 * Real.pi * η)) ^ n :=
          (summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left M'
        have hpos : Summable fun n : ℕ => M' * Real.exp (-2 * Real.pi * η * |(n : ℝ)|) :=
          hnat.congr fun n => by rw [← Real.exp_nat_mul, abs_of_nonneg (Nat.cast_nonneg n)]; ring_nf
        have hsum_bd : Summable fun k : ℤ => M' * Real.exp (-2 * Real.pi * η * |(k : ℝ)|) :=
          summable_int_iff_summable_nat_and_neg.mpr
            ⟨by simpa using hpos, by simpa [abs_neg] using hpos⟩
        refine Summable.of_norm_bounded hsum_bd fun k => ?_
        rw [norm_mul, show 2 * Real.pi * I * (k : ℂ) * (x : ℂ) =
            ((2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hψ_dec k
      rw [hdiff_sum, hinv]
      have hsplit0 := hsum_ψ.tsum_eq_add_tsum_ite 0
      change ∑' k : ℤ, (if k = 0 then (0 : ℂ) else ψhat k) *
          Complex.exp (2 * Real.pi * I * (k : ℂ) * (x : ℂ)) =
        (∑' k : ℤ, ψhat k * Complex.exp (2 * Real.pi * I * (k : ℂ) * (x : ℂ))) - (ρ_star : ℂ)
      rw [hsplit0]
      have h0term : ψhat 0 * Complex.exp (2 * Real.pi * I * ((0 : ℤ) : ℂ) * (x : ℂ)) =
          (ρ_star : ℂ) := by simp [hψ0]
      rw [h0term, add_sub_cancel_left]
      congr 1; funext k; split_ifs <;> simp
    simpa using congrArg Complex.re hC
  -- Step 10: Construct `B(w) := rotMatC (-g w) * C_fam E_res w` and invoke Puig contradiction!
  let B_mat : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun w => rotMatC (-g w) * C_fam E_res w
  refine not_analytic_rot_reducible_at_resonant_angle (E := E_res) hα hμ0.ne' m_res n_res hδ'_pos
    (B := B_mat) ?_ ?_ ?_ ?_ ?_
  · intro i j
    have hR : ∀ a b, DifferentiableOn ℂ (fun w => rotMatC (-g w) a b) {w : ℂ | |w.im| < δ'} := by
      intro a b; fin_cases a <;> fin_cases b
      · exact Complex.differentiable_cos.comp_differentiableOn hg_diff.neg
      · exact (Complex.differentiable_sin.comp_differentiableOn hg_diff.neg).neg
      · exact Complex.differentiable_sin.comp_differentiableOn hg_diff.neg
      · exact Complex.differentiable_cos.comp_differentiableOn hg_diff.neg
    have hrew : (fun w => B_mat w i j) =
        fun w => rotMatC (-g w) i 0 * C_fam E_res w 0 j +
          rotMatC (-g w) i 1 * C_fam E_res w 1 j := by
      funext w; simp [B_mat, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hrew]
    exact ((hR i 0).mul ((hC_diff 0 j).mono fun w hw => lt_trans hw hδ'_lt_δ)).add
      ((hR i 1).mul ((hC_diff 1 j).mono fun w hw => lt_trans hw hδ'_lt_δ))
  · intro w hw
    dsimp only [B_mat]; rw [hg_per w hw, hC_per w (lt_trans hw hδ'_lt_δ)]
  · intro w hw
    dsimp only [B_mat]
    rw [Matrix.det_mul, hC_det w (lt_trans hw hδ'_lt_δ), mul_one]
    simp only [rotMatC, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination Complex.cos_sq_add_sin_sq (-g w)
  · intro x i j
    have hgr : g (x : ℂ) = ((g (x : ℂ)).re : ℂ) := by apply Complex.ext <;> simp [hg_real x]
    have hRr : ∀ a b, (rotMatC (-g (x : ℂ)) a b).im = 0 := by
      intro a b; rw [hgr]
      fin_cases a <;> fin_cases b <;>
        simp [rotMatC, ← Complex.ofReal_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [B_mat, Matrix.mul_apply, Fin.sum_univ_two, Complex.add_im, Complex.mul_im,
      hRr, hC_real, mul_zero, zero_mul, add_zero]
  · intro x
    set BR : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => (B_mat (t : ℂ)).map Complex.re
    set CR : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => (C_fam E_res (t : ℂ)).map Complex.re
    have hBR_eq : ∀ t : ℝ, BR t = rotMat (-(g (t : ℂ)).re) * CR t := fun t => by
      have hgr : g (t : ℂ) = ((g (t : ℂ)).re : ℂ) := by apply Complex.ext <;> simp [hg_real t]
      have hRr : ∀ a b, (rotMatC (-g (t : ℂ)) a b) = ((rotMat (-(g (t : ℂ)).re) a b : ℝ) : ℂ) := by
        intro a b; rw [hgr]
        fin_cases a <;> fin_cases b <;>
          simp [rotMatC, rotMat, ← Complex.ofReal_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hCr : ∀ a b, C_fam E_res (t : ℂ) a b = ((CR t a b : ℝ) : ℂ) := fun a b => by
        apply Complex.ext <;> simp [CR, hC_real t a b]
      ext i j
      simp only [BR, B_mat, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, hRr, hCr]
      norm_cast
    have hrot_mul : ∀ φ₁ φ₂ : ℝ, rotMat φ₁ * rotMat φ₂ = rotMat (φ₁ + φ₂) := fun φ₁ φ₂ => by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [rotMat, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring
    have hBR_inv : (BR x)⁻¹ = (CR x)⁻¹ * rotMat ((g (x : ℂ)).re) := by
      rw [hBR_eq x]
      have hdetC : (CR x).det = 1 := by
        have h1 := (Complex.ofRealHom.map_det (CR x)).symm
        change ((CR x).map Complex.ofReal).det = ((CR x).det : ℂ) at h1
        have h2 : (CR x).map Complex.ofReal = C_fam E_res (x : ℂ) := by
          ext i j; apply Complex.ext <;> simp [CR, hC_real x i j]
        rw [h2, hC_det (x : ℂ) (by simp [hδ])] at h1; exact_mod_cast h1.symm
      apply Matrix.inv_eq_right_inv
      calc rotMat (-(g (x : ℂ)).re) * CR x * ((CR x)⁻¹ * rotMat (g (x : ℂ)).re)
          = rotMat (-(g (x : ℂ)).re) * (CR x * (CR x)⁻¹) * rotMat (g (x : ℂ)).re := by
            simp only [Matrix.mul_assoc]
        _ = rotMat (-(g (x : ℂ)).re) * 1 * rotMat (g (x : ℂ)).re := by
            rw [Matrix.mul_nonsing_inv _ (by rw [hdetC]; exact isUnit_one)]
        _ = rotMat (-(g (x : ℂ)).re) * rotMat (g (x : ℂ)).re := by rw [Matrix.mul_one]
        _ = rotMat (-(g (x : ℂ)).re + (g (x : ℂ)).re) := hrot_mul _ _
        _ = 1 := by
            rw [neg_add_cancel]; ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat]
    change BR (x + α) * almostMathieuTransferMatrix α μ x E_res 1 * (BR x)⁻¹ = rotMat ρ_star
    rw [hBR_eq (x + α), hBR_inv]
    calc rotMat (-(g ((x + α : ℝ) : ℂ)).re) * CR (x + α) *
          almostMathieuTransferMatrix α μ x E_res 1 * ((CR x)⁻¹ * rotMat (g (x : ℂ)).re)
        = rotMat (-(g ((x + α : ℝ) : ℂ)).re) *
            (CR (x + α) * almostMathieuTransferMatrix α μ x E_res 1 * (CR x)⁻¹) *
            rotMat (g (x : ℂ)).re := by simp only [Matrix.mul_assoc]
      _ = rotMat (-(g ((x + α : ℝ) : ℂ)).re) * rotMat (ψ_fam E_res (x : ℂ)).re *
            rotMat (g (x : ℂ)).re := by rw [hC_conj x]
      _ = rotMat (-(g ((x + α : ℝ) : ℂ)).re + (ψ_fam E_res (x : ℂ)).re + (g (x : ℂ)).re) := by
          rw [hrot_mul, hrot_mul]
      _ = rotMat ρ_star := by congr 1; linarith [hg_cohom x]

end Piece1_HarmonicTwoConstantsAndPuig

/-! ## Section 7: Final Five-Regime Assembly of the Ten Martini Problem -/

section FiveRegimeAssembly

/-- **Outer-Regime Ten Martini (`0 < β(α) < ∞`, `|λ| ≤ e^{-2 β(α)}` or `|λ| ≥ e^{2 β(α)}`):**
for every irrational `α` with `0 < β(α) < ∞`, coupling `λ ≠ 0` satisfying either
`|λ| ≤ e^{-2 β(α)}` or `e^{2 β(α)} ≤ |λ|`, and every phase `θ : ℝ`, the spectrum of
`almostMathieuCLM α λ θ` is totally disconnected. -/
public theorem isTotallyDisconnected_spectrum_of_pos_beta_ge_exp_two_beta {α coupling θ : ℝ}
    (hα : Irrational α) (hne : (expDiophantineSet α).Nonempty)
    (hβ_pos : 0 < diophantineBetaFinite α) (hc : coupling ≠ 0)
    (houter : |coupling| ≤ Real.exp (-2 * diophantineBetaFinite α) ∨
      Real.exp (2 * diophantineBetaFinite α) ≤ |coupling|) :
    IsTotallyDisconnected (spectrum ℂ (almostMathieuCLM α coupling θ)) := by
  have hne1 : |coupling| ≠ 1 := by
    rcases houter with hlo | hhi
    · exact ne_of_lt (lt_of_le_of_lt hlo (Real.exp_lt_one_iff.mpr (by linarith)))
    · exact ne_of_gt (lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by linarith)) hhi)
  refine isTotallyDisconnected_spectrum_of_pos_subcrit hα hc hne1
    fun μ hμ0 hμ1 hcase _ _ hab => ?_
  have hμ_le : μ ≤ Real.exp (-2 * diophantineBetaFinite α) := by
    rcases hcase with rfl | rfl
    · rcases houter with hlo | hhi
      · exact hlo
      · exfalso
        have hgt1 : 1 < |coupling| :=
          lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by linarith)) hhi
        linarith [hμ1]
    · rcases houter with hlo | hhi
      · exfalso
        have hlt1 : |coupling| < 1 :=
          lt_of_le_of_lt hlo (Real.exp_lt_one_iff.mpr (by linarith))
        have hgt1 : 1 < |coupling|⁻¹ := one_lt_inv_iff₀.mpr ⟨abs_pos.mpr hc, hlt1⟩
        linarith [hμ1]
      · rw [show -2 * diophantineBetaFinite α = -(2 * diophantineBetaFinite α) by ring,
          Real.exp_neg]
        exact inv_anti₀ (Real.exp_pos _) hhi
  exact not_interval_subset_spectrum_of_pos_beta_le_exp_neg_two_beta hα hne hβ_pos hμ0 hμ_le hab

/-- **The Ten Martini Problem (Avila–Jitomirskaya, *Annals of Math.* 170 (2009), 303–342):**
for EVERY irrational frequency `α`, EVERY nonzero coupling `coupling ≠ 0`, and EVERY phase `θ : ℝ`,
there exists an almost Mathieu operator `H` on `ℓ²(ℤ, ℂ)` whose spectrum is a Cantor set
(nonempty, compact, perfect, and totally disconnected). -/
public theorem ten_martini_unconditional {α coupling θ : ℝ}
    (hα : Irrational α) (hc : coupling ≠ 0) :
    ∃ H : EllTwo →L[ℂ] EllTwo,
      (∀ (u : EllTwo) (n : ℤ),
        H u n =
          u (n + 1) + u (n - 1) +
            ((2 * coupling * Real.cos (2 * Real.pi * (θ + (n : ℝ) * α) : ℝ) : ℂ) * u n)) ∧
      (spectrum ℂ H).Nonempty ∧
      IsCompact (spectrum ℂ H) ∧
      Perfect (spectrum ℂ H) ∧
      IsTotallyDisconnected (spectrum ℂ H) := by
  have htd : IsTotallyDisconnected (spectrum ℂ (almostMathieuCLM α coupling θ)) := by
    by_cases hc1 : |coupling| = 1
    · exact isTotallyDisconnected_spectrum_critical hα hc1 θ
    · by_cases hne : (expDiophantineSet α).Nonempty
      · rcases eq_or_lt_of_le (diophantineBetaFinite_nonneg α) with hβ0 | hβ_pos
        · exact isTotallyDisconnected_spectrum_of_zero_beta hα hne hβ0.symm hc hc1
        · by_cases houter : |coupling| ≤ Real.exp (-2 * diophantineBetaFinite α) ∨
              Real.exp (2 * diophantineBetaFinite α) ≤ |coupling|
          · exact isTotallyDisconnected_spectrum_of_pos_beta_ge_exp_two_beta hα hne hβ_pos hc houter
          · push Not at houter
            exact isTotallyDisconnected_spectrum_of_pos_beta_window hα hne hβ_pos hc hc1
              houter.1 houter.2
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        obtain ⟨H, hHop, _, _, _, htdH⟩ :=
          super_liouville_ten_martini hα hc θ (super_liouville_of_expDiophantineSet_empty hα hne)
        have hEq : H = almostMathieuCLM α coupling θ := by
          ext u n
          rw [hHop u n, almostMathieuCLM_apply]
        rwa [← hEq]
  obtain ⟨H, hHop, hneS, hcompS, hperfS⟩ :=
    exists_ten_martini_nonempty_compact_perfect hα coupling θ
  have hEq : H = almostMathieuCLM α coupling θ := by
    ext u n
    rw [hHop u n, almostMathieuCLM_apply]
  refine ⟨H, fun u n => by simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using hHop u n,
    hneS, hcompS, hperfS, by rwa [hEq]⟩

end FiveRegimeAssembly

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieuTenMartini
