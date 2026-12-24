/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAnalyticM
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuChambersBridge
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuLiouvilleTenMartini
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuWronskian

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Ten Martini Problem for `β(α) = 0` and Subcritical Liouville `e^{-2 β(α)} < |λ| < 1`

This module implements the Avila–Jitomirskaya (2009) §3 and §4-base reducibility contradictions
for the Almost Mathieu operator `H_{α, λ, θ}`:

1. **Diophantine exponent `β(α)` and trichotomy (`expDiophantineSet`, `diophantineBetaFinite`):**
   Every irrational `α` either has `expDiophantineSet α = ∅` (`β(α) = ∞`, closed by
   `super_liouville_ten_martini`), or has finite exponent `β := diophantineBetaFinite α ≥ 0`
   satisfying both `∀ c > β, isExpDiophantine α c` and (when `β > 0`) infinitely many coprime
   rational approximations `|q α - p| ≤ exp(-c q)` for every `0 < c < β`.
2. **Puig / Wronskian contradiction (`not_analytic_rot_reducible_at_resonant_angle`):**
   If the transfer cocycle `A_{α, λ, E}` (`λ ≠ 0`) is analytically reducible on a strip
   `{|Im w| < δ}` to a constant rotation `rotMat ρ` at a resonant angle `ρ = π (m α + n)`,
   Fourier duality produces two `ℓ²` eigenvectors of `H_{α, λ⁻¹, (m α + n)/2}` at `E / λ`,
   whose proportionality (`eigen_eq_smul_of_eigen`) contradicts `det = 1`.
3. **Zero-beta Ten Martini (`isTotallyDisconnected_spectrum_of_zero_beta`):**
   When `β(α) = 0` and `|λ| ≠ 1`, the Fourier cohomological equation solves `ψ_E - ρ(E)`
   analytically on a strip for every `E` in a purported spectral interval `(a, b)`, hitting a
   dense resonant angle `ρ(E_*) = π (m α + n)` and contradicting (2).
4. **Liouville Ten Martini for `e^{-2 β(α)} < |λ| < 1` and `1 < |λ| < e^{2 β(α)}`:**
   Using an `SO(2)` quadratic trace perturbation bound (`|tr M| ≤ 2 + ε²`) together with the
   3-line log-derivative real-root identity (`not_exists_crit_between_splits`), we rule out any
   open interval in `σ(H_{α, λ, θ})` whenever `0 < β(α) < ∞` and `e^{-2 β(α)} < |λ| < 1` (and
   by Aubry duality, `1 < |λ| < e^{2 β(α)}`).
-/

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieuZeroBeta

open Complex Filter MeasureTheory Matrix Topology
open scoped _root_.lp _root_.InnerProduct _root_.InnerProductSpace ENNReal
open MathlibExt.Analysis.AlmostMathieu
open MathlibExt.Analysis.InnerProductSpace.BilateralShiftOperator
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuSpectrumLyapunov
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuKotaniM
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAnalyticM

/-! ## Section 1: Diophantine Exponent `β(α)` and Trichotomy -/

section DiophantineBeta

/-- Exponential Diophantine condition of rate `c`: `∃ C > 0`, `|q α - p| ≥ C exp(-c q)` for all
`q ≥ 1` and `p : ℤ`. -/
public def isExpDiophantine (α c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 1 ≤ q → ∀ p : ℤ, C * Real.exp (-c * (q : ℝ)) ≤ |(q : ℝ) * α - p|

/-- The set of nonnegative exponential Diophantine exponents for `α`. Empty iff `β(α) = ∞`. -/
public def expDiophantineSet (α : ℝ) : Set ℝ :=
  {c : ℝ | 0 ≤ c ∧ isExpDiophantine α c}

/-- Finite Diophantine exponent `β(α) := inf expDiophantineSet α` (meaningful when nonempty). -/
public noncomputable def diophantineBetaFinite (α : ℝ) : ℝ :=
  sInf (expDiophantineSet α)

public theorem diophantineBetaFinite_nonneg (α : ℝ) : 0 ≤ diophantineBetaFinite α := by
  by_cases h : (expDiophantineSet α).Nonempty
  · exact Real.sInf_nonneg fun c hc => hc.1
  · rw [diophantineBetaFinite, Set.not_nonempty_iff_eq_empty.mp h, Real.sInf_empty]

public theorem expDiophantineSet_add_int (α : ℝ) (k : ℤ) :
    expDiophantineSet (α + (k : ℝ)) = expDiophantineSet α := by
  ext c
  simp only [expDiophantineSet, Set.mem_ofPred_eq, isExpDiophantine]
  constructor <;> rintro ⟨hc, C, hC, hbd⟩ <;> refine ⟨hc, C, hC, fun q hq p => ?_⟩
  · have h := hbd q hq (p + (q : ℤ) * k)
    convert h using 2; push_cast; ring
  · have h := hbd q hq (p - (q : ℤ) * k)
    convert h using 2; push_cast; ring

public theorem diophantineBetaFinite_add_int (α : ℝ) (k : ℤ) :
    diophantineBetaFinite (α + (k : ℝ)) = diophantineBetaFinite α := by
  simp [diophantineBetaFinite, expDiophantineSet_add_int]

public theorem isExpDiophantine_mono {α c₁ c₂ : ℝ} (h12 : c₁ ≤ c₂)
    (h : isExpDiophantine α c₁) : isExpDiophantine α c₂ := by
  obtain ⟨C, hC, hbd⟩ := h
  refine ⟨C, hC, fun q hq p => (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le).trans
    (hbd q hq p)⟩
  nlinarith [Nat.cast_nonneg (α := ℝ) q]

public theorem isExpDiophantine_of_gt_diophantineBetaFinite {α c : ℝ}
    (hne : (expDiophantineSet α).Nonempty) (hc : diophantineBetaFinite α < c) :
    isExpDiophantine α c := by
  have hbdd : BddBelow (expDiophantineSet α) := ⟨0, fun _ hx => hx.1⟩
  obtain ⟨c₁, hc₁, hc₁_lt⟩ := exists_lt_of_csInf_lt hne hc
  exact isExpDiophantine_mono hc₁_lt.le hc₁.2

/-- For irrational `α` and any `N : ℕ`, there is a positive lower bound on `|q α - p|` over all
`1 ≤ q < N` and all `p : ℤ`. -/
private theorem exists_pos_lower_bound_lt {α : ℝ} (hα : Irrational α) (N : ℕ) :
    ∃ m : ℝ, 0 < m ∧ ∀ q : ℕ, 1 ≤ q → q < N → ∀ p : ℤ, m ≤ |(q : ℝ) * α - p| := by
  induction N with
  | zero => exact ⟨1, zero_lt_one, fun _ _ hlt => absurd hlt (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨m, hm_pos, hm⟩ := ih
    by_cases hk : k = 0
    · exact ⟨m, hm_pos, fun q hq hlt => hm q hq (by omega)⟩
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      set p₀ : ℤ := round ((k : ℝ) * α)
      have hne0 : (k : ℝ) * α - (p₀ : ℝ) ≠ 0 := by
        intro h0
        have heq : α = (p₀ : ℝ) / (k : ℝ) := by
          have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
          field_simp [hkR]; linarith
        exact hα ⟨(p₀ : ℚ) / (k : ℚ), by push_cast; exact heq.symm⟩
      set d : ℝ := |(k : ℝ) * α - (p₀ : ℝ)|
      have hd_pos : 0 < d := abs_pos.mpr hne0
      have hd_le : ∀ p : ℤ, d ≤ |(k : ℝ) * α - p| := by
        intro p
        have hround : |(k : ℝ) * α - (p₀ : ℝ)| ≤ 1 / 2 := abs_sub_round _
        by_cases hp : p = p₀
        · subst hp; exact le_rfl
        · have hdiff : (1 : ℝ) ≤ |(p : ℝ) - (p₀ : ℝ)| := by
            have h1 : (1 : ℤ) ≤ |p - p₀| := Int.one_le_abs (sub_ne_zero.mpr hp)
            exact_mod_cast h1
          have htri : |(p : ℝ) - (p₀ : ℝ)| ≤ |(k : ℝ) * α - p| + |(k : ℝ) * α - (p₀ : ℝ)| := by
            have : (p : ℝ) - (p₀ : ℝ) = ((k : ℝ) * α - (p₀ : ℝ)) - ((k : ℝ) * α - p) := by ring
            rw [this]
            calc |((k : ℝ) * α - (p₀ : ℝ)) - ((k : ℝ) * α - p)|
                ≤ |(k : ℝ) * α - (p₀ : ℝ)| + |(k : ℝ) * α - p| := abs_sub _ _
              _ = |(k : ℝ) * α - p| + |(k : ℝ) * α - (p₀ : ℝ)| := add_comm _ _
          linarith
      refine ⟨min m d, lt_min hm_pos hd_pos, fun q hq hlt p => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
      · exact (min_le_left _ _).trans (hm q hq hlt' p)
      · exact (min_le_right _ _).trans (hd_le p)

/-- Coprime rational approximations whenever `¬ isExpDiophantine α c` (`c > 0`) and `α` is
irrational. -/
public theorem exists_coprime_approx_of_not_isExpDiophantine {α c : ℝ} (hα : Irrational α)
    (hc : 0 < c) (hnot : ¬ isExpDiophantine α c) (N : ℕ) :
    ∃ (p : ℤ) (q : ℕ), N ≤ q ∧ 2 ≤ q ∧ IsCoprime p (q : ℤ) ∧
      |(q : ℝ) * α - (p : ℝ)| ≤ Real.exp (-c * (q : ℝ)) := by
  set M : ℕ := max N 2
  obtain ⟨m, hm_pos, hm⟩ := exists_pos_lower_bound_lt hα M
  set C : ℝ := min 1 (m / 2)
  have hC_pos : 0 < C := lt_min zero_lt_one (half_pos hm_pos)
  have hnotC : ¬ ∀ (q : ℕ), 1 ≤ q → ∀ p : ℤ, C * Real.exp (-c * (q : ℝ)) ≤ |(q : ℝ) * α - p| :=
    fun h => hnot ⟨C, hC_pos, h⟩
  push Not at hnotC
  obtain ⟨q₀, hq₀1, p₀, hlt⟩ := hnotC
  set g : ℕ := Int.gcd p₀ (q₀ : ℤ)
  have hg_pos : 0 < g := by
    have hne : (q₀ : ℤ) ≠ 0 := by omega
    exact Nat.pos_of_ne_zero fun h0 => hne (Int.gcd_eq_zero_iff.mp h0).2
  have hg_dvd_q : g ∣ q₀ := by
    have h1 : (g : ℤ) ∣ (q₀ : ℤ) := Int.gcd_dvd_right p₀ (q₀ : ℤ)
    exact Int.ofNat_dvd.mp h1
  have hg_dvd_p : (g : ℤ) ∣ p₀ := Int.gcd_dvd_left p₀ (q₀ : ℤ)
  set q : ℕ := q₀ / g
  set p : ℤ := p₀ / (g : ℤ)
  have hq_mul : q * g = q₀ := Nat.div_mul_cancel hg_dvd_q
  have hp_mul : p * (g : ℤ) = p₀ := Int.ediv_mul_cancel hg_dvd_p
  have hq_pos : 1 ≤ q := by
    by_contra h0
    have hq0 : q = 0 := Nat.lt_one_iff.mp (not_le.mp h0)
    rw [hq0, zero_mul] at hq_mul; omega
  have hq_le : q ≤ q₀ := Nat.div_le_self q₀ g
  have hcop : IsCoprime p (q : ℤ) := by
    have hgcd1 : Int.gcd p (q : ℤ) = 1 := by
      have h1 : Int.gcd (p * (g : ℤ)) ((q : ℤ) * (g : ℤ)) = g := by
        rw [hp_mul, show (q : ℤ) * (g : ℤ) = (q₀ : ℤ) by exact_mod_cast hq_mul]
      have h2 : Int.gcd (p * (g : ℤ)) ((q : ℤ) * (g : ℤ)) = Int.gcd p (q : ℤ) * g := by
        simp [Int.gcd, Int.natAbs_mul, Nat.gcd_mul_right]
      have h3 : Int.gcd p (q : ℤ) * g = 1 * g := by rw [← h2, h1, one_mul]
      exact Nat.eq_of_mul_eq_mul_right hg_pos h3
    exact Int.isCoprime_iff_gcd_eq_one.mpr hgcd1
  have hdist_le : |(q : ℝ) * α - (p : ℝ)| ≤ |(q₀ : ℝ) * α - (p₀ : ℝ)| := by
    have hgR : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
    have hrew : (q₀ : ℝ) * α - (p₀ : ℝ) = (g : ℝ) * ((q : ℝ) * α - (p : ℝ)) := by
      have hqR : (q₀ : ℝ) = (q : ℝ) * (g : ℝ) := by exact_mod_cast hq_mul.symm
      have hpR : (p₀ : ℝ) = (p : ℝ) * (g : ℝ) := by exact_mod_cast hp_mul.symm
      rw [hqR, hpR]; ring
    rw [hrew, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (g : ℝ))]
    nlinarith [abs_nonneg ((q : ℝ) * α - (p : ℝ))]
  have hexp_mono : Real.exp (-c * (q₀ : ℝ)) ≤ Real.exp (-c * (q : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith [show (q : ℝ) ≤ (q₀ : ℝ) by exact_mod_cast hq_le])
  have hdist_lt_m : |(q : ℝ) * α - (p : ℝ)| < m := by
    have hexp1 : Real.exp (-c * (q₀ : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) q₀])
    have hC_m : C ≤ m / 2 := min_le_right _ _
    have h1 : C * Real.exp (-c * (q₀ : ℝ)) ≤ C :=
      mul_le_of_le_one_right hC_pos.le hexp1
    linarith
  have hq_ge_M : M ≤ q := by
    by_contra hltM
    push Not at hltM
    linarith [hm q hq_pos hltM p]
  refine ⟨p, q, (le_max_left N 2).trans hq_ge_M, (le_max_right N 2).trans hq_ge_M, hcop, ?_⟩
  have hC1 : C ≤ 1 := min_le_left _ _
  have h1 : C * Real.exp (-c * (q₀ : ℝ)) ≤ Real.exp (-c * (q₀ : ℝ)) :=
    mul_le_of_le_one_left (Real.exp_pos _).le hC1
  linarith

/-- If `expDiophantineSet α = ∅` (`β(α) = ∞`), then `α` satisfies the super-Liouville hypothesis of
`super_liouville_ten_martini`. -/
public theorem super_liouville_of_expDiophantineSet_empty {α : ℝ} (hα : Irrational α)
    (hempty : expDiophantineSet α = ∅) :
    ∀ (c : ℝ) (N : ℕ), ∃ (p : ℤ) (q : ℕ), N ≤ q ∧ IsCoprime p (q : ℤ) ∧
      |α - (p : ℝ) / (q : ℝ)| ≤ Real.exp (-c * (q : ℝ)) := by
  intro c N
  set c' : ℝ := max c 1
  have hc'_pos : 0 < c' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hnot : ¬ isExpDiophantine α c' := fun h => by
    have : c' ∈ expDiophantineSet α := ⟨hc'_pos.le, h⟩
    rw [hempty] at this; exact this
  obtain ⟨p, q, hqN, hq2, hcop, hbd⟩ :=
    exists_coprime_approx_of_not_isExpDiophantine hα hc'_pos hnot N
  refine ⟨p, q, hqN, hcop, ?_⟩
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have hrew : |α - (p : ℝ) / (q : ℝ)| = |(q : ℝ) * α - (p : ℝ)| / (q : ℝ) := by
    rw [show α - (p : ℝ) / (q : ℝ) = ((q : ℝ) * α - (p : ℝ)) / (q : ℝ) by
        field_simp [show (q : ℝ) ≠ 0 by linarith],
      abs_div, abs_of_pos (by linarith : (0 : ℝ) < (q : ℝ))]
  rw [hrew]
  calc |(q : ℝ) * α - (p : ℝ)| / (q : ℝ)
      ≤ |(q : ℝ) * α - (p : ℝ)| := div_le_self (abs_nonneg _) hqR
    _ ≤ Real.exp (-c' * (q : ℝ)) := hbd
    _ ≤ Real.exp (-c * (q : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith [le_max_left c 1])

/-- Lower bound `‖exp(2πi k α) - 1‖ ≥ 4 * C * exp(-c |k|)` from `isExpDiophantine α c`. -/
public theorem norm_exp_sub_one_ge_of_isExpDiophantine {α c : ℝ} (h : isExpDiophantine α c) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℤ, k ≠ 0 →
      C * Real.exp (-c * |(k : ℝ)|) ≤
        ‖Complex.exp (2 * Real.pi * I * (k : ℂ) * (α : ℂ)) - 1‖ := by
  obtain ⟨C₀, hC₀, hbd⟩ := h
  refine ⟨4 * C₀, by positivity, fun k hk => ?_⟩
  have hnorm_eq : ‖Complex.exp (2 * Real.pi * I * (k : ℂ) * (α : ℂ)) - 1‖ =
      2 * |Real.sin (Real.pi * (k : ℝ) * α)| := by
    set θ : ℝ := Real.pi * (k : ℝ) * α
    have h1 : Complex.exp (2 * Real.pi * I * (k : ℂ) * (α : ℂ)) - 1 =
        Complex.exp ((θ : ℂ) * I) * (Complex.exp ((θ : ℂ) * I) - Complex.exp (-(θ : ℂ) * I)) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      have ha : (θ : ℂ) * I + (θ : ℂ) * I = 2 * Real.pi * I * (k : ℂ) * (α : ℂ) := by
        dsimp only [θ]; push_cast; ring
      have hb : (θ : ℂ) * I + -(θ : ℂ) * I = 0 := by ring
      rw [ha, hb, Complex.exp_zero]
    rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hsin : Complex.exp ((θ : ℂ) * I) - Complex.exp (-(θ : ℂ) * I) =
        2 * I * (Real.sin θ : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin, neg_mul]
      field_simp [Complex.I_ne_zero]
      ring_nf; rw [Complex.I_sq]; ring
    rw [hsin, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq]
  set p : ℤ := round ((k : ℝ) * α)
  set δ : ℝ := (k : ℝ) * α - (p : ℝ)
  have hδ_le : |δ| ≤ 1 / 2 := abs_sub_round _
  have hsin_eq : |Real.sin (Real.pi * (k : ℝ) * α)| = |Real.sin (Real.pi * δ)| := by
    have harg : Real.pi * (k : ℝ) * α = Real.pi * δ + (p : ℝ) * Real.pi := by
      dsimp only [δ]; ring
    rw [harg, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, _root_.one_zpow,
      one_mul]
  rw [hsin_eq]
  have hsin_ge : 2 * |δ| ≤ |Real.sin (Real.pi * δ)| := by
    have hu_nn : 0 ≤ Real.pi * |δ| := mul_nonneg Real.pi_pos.le (abs_nonneg _)
    have hu_le : Real.pi * |δ| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have habs_sin : |Real.sin (Real.pi * δ)| = Real.sin (Real.pi * |δ|) := by
      rcases le_or_gt 0 δ with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
          (by nlinarith [Real.pi_pos, abs_of_nonneg h0])
      · have hneg_sin : Real.sin (Real.pi * δ) ≤ 0 := by
          rw [show Real.pi * δ = -(Real.pi * (-δ)) by ring, Real.sin_neg]
          have hpos_sin : 0 ≤ Real.sin (Real.pi * (-δ)) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
              (by nlinarith [Real.pi_pos, abs_of_neg h0])
          linarith
        rw [abs_of_neg h0, mul_neg, Real.sin_neg, abs_of_nonpos hneg_sin]
    rw [habs_sin]
    have h1 := Real.mul_le_sin hu_nn hu_le
    have h2 : 2 / Real.pi * (Real.pi * |δ|) = 2 * |δ| := by field_simp [Real.pi_ne_zero]
    linarith
  have hk_abs : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk
  have hbd_k : C₀ * Real.exp (-c * |(k : ℝ)|) ≤ |δ| := by
    have habs_cast : |(k : ℝ)| = (k.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs_cast]
    rcases Int.natAbs_eq k with hpos | hneg
    · have hk_eq : (k : ℝ) = (k.natAbs : ℝ) := by conv_lhs => rw [hpos]; exact Int.cast_natCast _
      have h1 := hbd k.natAbs hk_abs p
      have h2 : |(k.natAbs : ℝ) * α - (p : ℝ)| = |δ| := by dsimp only [δ]; rw [hk_eq]
      rwa [h2] at h1
    · have hk_eq : (k : ℝ) = -(k.natAbs : ℝ) := by
        conv_lhs => rw [hneg]
        simp
      have h1 := hbd k.natAbs hk_abs (-p)
      have h2 : |(k.natAbs : ℝ) * α - ((-p : ℤ) : ℝ)| = |δ| := by
        dsimp only [δ]; push_cast; rw [hk_eq, ← abs_neg]; congr 1; ring
      rwa [h2] at h1
  linarith

end DiophantineBeta

/-! ## Section 2: Puig / Wronskian Contradiction and `β(α) = 0` Ten Martini -/

section ZeroBetaTenMartini

/-- Elementary Fourier decay of a `1`-periodic function holomorphic on `{|Im w| < δ}`:
for any `0 < η < δ`, `‖∫₀¹ f(x) e^{-2πi k x} dx‖ ≤ M * exp(-2π η |k|)` where `M` bounds `‖f‖` on
`[0, 1] × [-η, η]`. -/
private theorem norm_periodicFourier_le_of_strip {f : ℂ → ℂ} {δ η M : ℝ} (hη : 0 < η)
    (hηδ : η < δ) (_hM : 0 ≤ M)
    (hdiff : DifferentiableOn ℂ f {w : ℂ | |w.im| < δ})
    (hper : ∀ w : ℂ, |w.im| < δ → f (w + 1) = f w)
    (hbd : ∀ w : ℂ, w.re ∈ Set.Icc (0 : ℝ) 1 → |w.im| ≤ η → ‖f w‖ ≤ M) (k : ℤ) :
    ‖∫ x in (0 : ℝ)..1, f (x : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (x : ℂ))‖ ≤
      M * Real.exp (-2 * Real.pi * η * |(k : ℝ)|) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, abs_zero,
      Real.exp_zero]
    have hc : ContinuousOn (fun x : ℝ => f (x : ℂ)) (Set.Icc 0 1) :=
      hdiff.continuousOn.comp Complex.continuous_ofReal.continuousOn fun x _ => by
        simp [lt_trans hη hηδ]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := M) (f := fun x : ℝ => f (x : ℂ)) fun x hx => by
        rw [Set.uIoc_of_le zero_le_one] at hx
        exact hbd (x : ℂ) ⟨hx.1.le, hx.2⟩ (by simp [hη.le])
    simpa using h1
  · -- Contour shift from `y = 0` to `y = -sign(k) * η` via Cauchy rectangle theorem!
    set y : ℝ := if 0 < k then -η else η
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
          have hyeq : y = η := by
            have := abs_of_nonneg hy0; linarith
          rw [abs_of_nonneg hw.2.1]; linarith [hw.2.2]
        · rw [Set.uIcc_of_ge hy0.le] at hw
          have hyeq : y = -η := by
            have := abs_of_neg hy0; linarith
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

/-- Fourier inversion for a `1`-periodic function holomorphic on `{|Im w| < δ}`:
`f(x) = ∑' k : ℤ, c_k * exp(2πi k x)` for all `x : ℝ`. -/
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
  have hK_sub : Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-η) η ⊆ {w : ℂ | |w.im| < δ} := fun w hw => by
    exact lt_of_le_of_lt (abs_le.mpr hw.2) hηδ
  obtain ⟨M₀, hM₀⟩ := hK_cpt.exists_bound_of_continuousOn (hdiff.continuousOn.mono hK_sub)
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hbd : ∀ w : ℂ, w.re ∈ Set.Icc (0 : ℝ) 1 → |w.im| ≤ η → ‖f w‖ ≤ M := fun w hre him =>
    (hM₀ w ⟨hre, abs_le.mp him⟩).trans (le_max_left _ _)
  have hdecay : ∀ k : ℤ,
      ‖∫ t in (0 : ℝ)..1, f (t : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))‖ ≤
        M * Real.exp (-2 * Real.pi * η * |(k : ℝ)|) :=
    norm_periodicFourier_le_of_strip hη hηδ hM_nn hdiff hper hbd
  -- Lift `f` to `C(AddCircle (1 : ℝ), ℂ)` and apply `has_pointwise_sum_fourier_series_of_summable`!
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
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
    · refine hpos.congr fun n => by simp
    · refine hpos.congr fun n => by simp [abs_neg]
  have hhas := has_pointwise_sum_fourier_series_of_summable hsum_coeff (x : AddCircle (1 : ℝ))
  rw [hF_apply x] at hhas
  rw [← hhas.tsum_eq]
  congr 1; funext k
  rw [hcoeff k, fourier_coe_apply, smul_eq_mul]
  congr 1; congr 1; push_cast; ring

/-- **Puig / Wronskian Contradiction:** for irrational `α` and `coupling ≠ 0`, the almost Mathieu
transfer cocycle `A_{α, λ, E}` CANNOT be analytically reducible on `{|Im w| < δ}` to a constant
rotation `rotMat ρ` at any resonant angle `ρ = π (m α + n)`. -/
public theorem not_analytic_rot_reducible_at_resonant_angle {α coupling E : ℝ}
    (hα : Irrational α) (hcoupling : coupling ≠ 0) (m n : ℤ) {δ : ℝ} (hδ : 0 < δ)
    {B : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hB_diff : ∀ i j, DifferentiableOn ℂ (fun w => B w i j) {w : ℂ | |w.im| < δ})
    (hB_per : ∀ w : ℂ, |w.im| < δ → B (w + 1) = B w)
    (hB_det : ∀ w : ℂ, |w.im| < δ → (B w).det = 1)
    (hB_real : ∀ x : ℝ, ∀ i j, (B (x : ℂ) i j).im = 0)
    (hconj : ∀ x : ℝ,
      let BR : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => (B (t : ℂ)).map Complex.re
      BR (x + α) * almostMathieuTransferMatrix α coupling x E 1 * (BR x)⁻¹ =
        rotMat (Real.pi * ((m : ℝ) * α + (n : ℝ)))) : False := by
  let _ := hα
  set ρ : ℝ := Real.pi * ((m : ℝ) * α + (n : ℝ))
  -- Define `U(w) := adjugate (B w)` (which equals `(B w)⁻¹` since `det B w = 1`).
  let U : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun w => Matrix.adjugate (B w)
  have hU_diff : ∀ i j, DifferentiableOn ℂ (fun w => U w i j) {w : ℂ | |w.im| < δ} := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [U, Matrix.adjugate_fin_two, Matrix.of_apply]
    · exact hB_diff 1 1
    · exact (hB_diff 0 1).neg
    · exact (hB_diff 1 0).neg
    · exact hB_diff 0 0
  have hU_per : ∀ w : ℂ, |w.im| < δ → U (w + 1) = U w := fun w hw => by
    dsimp only [U]; rw [hB_per w hw]
  have hU_det : ∀ w : ℂ, |w.im| < δ → (U w).det = 1 := fun w hw => by
    dsimp only [U]; rw [Matrix.det_adjugate, Fintype.card_fin, pow_one, hB_det w hw]
  -- Complexify the real conjugacy identity: `A_E(x) * U(x) = U(x + α) * rotMatC ρ`.
  have hU_conj : ∀ x : ℝ,
      (almostMathieuTransferMatrix α coupling x E 1).map Complex.ofReal * U (x : ℂ) =
        U ((x + α : ℝ) : ℂ) * rotMatC (ρ : ℂ) := by
    intro x
    set BR : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => (B (t : ℂ)).map Complex.re
    have hBR_ofReal : ∀ t : ℝ, (BR t).map Complex.ofReal = B (t : ℂ) := fun t => by
      ext i j; simp only [BR, Matrix.map_apply]
      apply Complex.ext
      · simp
      · simp [hB_real t i j]
    have hBR_det : ∀ t : ℝ, (BR t).det = 1 := fun t => by
      have h1 := (Complex.ofRealHom.map_det (BR t)).symm
      change ((BR t).map Complex.ofReal).det = ((BR t).det : ℂ) at h1
      rw [hBR_ofReal t, hB_det (t : ℂ) (by simp [hδ])] at h1
      exact_mod_cast h1.symm
    have hUR : ∀ t : ℝ, ((BR t)⁻¹).map Complex.ofReal = U (t : ℂ) := fun t => by
      have hinv_eq : (BR t)⁻¹ = (BR t).adjugate := by
        rw [Matrix.inv_def, hBR_det t, Ring.inverse_one, one_smul]
      rw [hinv_eq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [U, Matrix.adjugate_fin_two, ← hBR_ofReal t]
    have hmul : almostMathieuTransferMatrix α coupling x E 1 * (BR x)⁻¹ =
        (BR (x + α))⁻¹ * rotMat ρ := by
      have h1 := hconj x
      have hinvL : (BR (x + α))⁻¹ * BR (x + α) = 1 :=
        Matrix.nonsing_inv_mul _ (by rw [hBR_det]; exact isUnit_one)
      calc almostMathieuTransferMatrix α coupling x E 1 * (BR x)⁻¹
          = 1 * (almostMathieuTransferMatrix α coupling x E 1 * (BR x)⁻¹) := (Matrix.one_mul _).symm
        _ = ((BR (x + α))⁻¹ * BR (x + α)) *
              (almostMathieuTransferMatrix α coupling x E 1 * (BR x)⁻¹) := by rw [hinvL]
        _ = (BR (x + α))⁻¹ * (BR (x + α) * almostMathieuTransferMatrix α coupling x E 1 *
              (BR x)⁻¹) := by simp only [Matrix.mul_assoc]
        _ = (BR (x + α))⁻¹ * rotMat ρ := by rw [h1]
    have hmap := congrArg Complex.ofRealHom.mapMatrix hmul
    rw [map_mul, map_mul] at hmap
    change (almostMathieuTransferMatrix α coupling x E 1).map Complex.ofReal *
        ((BR x)⁻¹).map Complex.ofReal =
      ((BR (x + α))⁻¹).map Complex.ofReal * (rotMat ρ).map Complex.ofReal at hmap
    rw [hUR x, hUR (x + α)] at hmap
    have hrot : (rotMat ρ).map Complex.ofReal = rotMatC (ρ : ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [rotMat, rotMatC, Complex.ofReal_cos, Complex.ofReal_sin]
    rwa [hrot] at hmap
  -- Define eigenvectors `v_±(w) = U(w) * ![1, ∓ I]` and bottom components `b_±(w) := v_±(w) 1`.
  let v_p : ℂ → Fin 2 → ℂ := fun w => U w *ᵥ ![1, -I]
  let v_m : ℂ → Fin 2 → ℂ := fun w => U w *ᵥ ![1, I]
  let b_p : ℂ → ℂ := fun w => v_p w 1
  let b_m : ℂ → ℂ := fun w => v_m w 1
  have hrot_p : rotMatC (ρ : ℂ) *ᵥ ![1, -I] = Complex.exp ((ρ : ℂ) * I) • ![1, -I] := by
    ext i; fin_cases i
    · simp [rotMatC, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.exp_mul_I]
    · simp [rotMatC, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.exp_mul_I]
      ring_nf; rw [Complex.I_sq]; ring
  have hrot_m : rotMatC (ρ : ℂ) *ᵥ ![1, I] = Complex.exp (-(ρ : ℂ) * I) • ![1, I] := by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ext i; fin_cases i
    · simp [rotMatC, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [rotMatC, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring_nf; rw [Complex.I_sq]; ring
  have hvp_step : ∀ x : ℝ,
      (almostMathieuTransferMatrix α coupling x E 1).map Complex.ofReal *ᵥ v_p (x : ℂ) =
        Complex.exp ((ρ : ℂ) * I) • v_p ((x + α : ℝ) : ℂ) := fun x => by
    dsimp only [v_p]
    rw [Matrix.mulVec_mulVec, hU_conj x, ← Matrix.mulVec_mulVec, hrot_p, Matrix.mulVec_smul]
  have hvm_step : ∀ x : ℝ,
      (almostMathieuTransferMatrix α coupling x E 1).map Complex.ofReal *ᵥ v_m (x : ℂ) =
        Complex.exp (-(ρ : ℂ) * I) • v_m ((x + α : ℝ) : ℂ) := fun x => by
    dsimp only [v_m]
    rw [Matrix.mulVec_mulVec, hU_conj x, ← Matrix.mulVec_mulVec, hrot_m, Matrix.mulVec_smul]
  -- Extract top coordinate and Bloch difference equation for `b_p` and `b_m`!
  have hvp0 : ∀ x : ℝ, v_p (x : ℂ) 0 = Complex.exp ((ρ : ℂ) * I) * b_p ((x + α : ℝ) : ℂ) := by
    intro x
    have h := congrFun (hvp_step x) 1
    simpa [almostMathieuTransferMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, b_p] using h
  have hvm0 : ∀ x : ℝ, v_m (x : ℂ) 0 = Complex.exp (-(ρ : ℂ) * I) * b_m ((x + α : ℝ) : ℂ) := by
    intro x
    have h := congrFun (hvm_step x) 1
    simpa [almostMathieuTransferMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, b_m] using h
  have hbp_eq : ∀ y : ℝ,
      Complex.exp ((ρ : ℂ) * I) * b_p ((y + α : ℝ) : ℂ) +
        Complex.exp (-(ρ : ℂ) * I) * b_p ((y - α : ℝ) : ℂ) +
        ((2 * coupling * Real.cos (2 * Real.pi * y) : ℝ) : ℂ) * b_p (y : ℂ) =
        (E : ℂ) * b_p (y : ℂ) := by
    intro y
    have h := congrFun (hvp_step (y - α)) 0
    simp only [almostMathieuTransferMatrix, Matrix.map_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul, sub_add_cancel] at h
    rw [hvp0 (y - α), hvp0 y, sub_add_cancel] at h
    have hV : almostMathieuPotential α coupling (y - α) 1 =
        2 * coupling * Real.cos (2 * Real.pi * y) := by
      simp [almostMathieuPotential]
    rw [hV] at h
    have hmul := congrArg (Complex.exp (-(ρ : ℂ) * I) * ·) h
    have hinv1 : Complex.exp (-(ρ : ℂ) * I) * Complex.exp ((ρ : ℂ) * I) = 1 := by
      rw [← Complex.exp_add]; simp
    have hinv2 : Complex.exp (-(ρ : ℂ) * I) *
        (Complex.exp ((ρ : ℂ) * I) * Complex.exp ((ρ : ℂ) * I)) =
        Complex.exp ((ρ : ℂ) * I) := by
      rw [← mul_assoc, hinv1, one_mul]
    rw [Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_one] at hmul
    linear_combination -hmul + (b_p (y : ℂ) * ((E : ℂ) -
      ((2 * coupling * Real.cos (2 * Real.pi * y) : ℝ) : ℂ))) * hinv1 -
      b_p ((y + α : ℝ) : ℂ) * hinv2
  have hbm_eq : ∀ y : ℝ,
      Complex.exp (-(ρ : ℂ) * I) * b_m ((y + α : ℝ) : ℂ) +
        Complex.exp ((ρ : ℂ) * I) * b_m ((y - α : ℝ) : ℂ) +
        ((2 * coupling * Real.cos (2 * Real.pi * y) : ℝ) : ℂ) * b_m (y : ℂ) =
        (E : ℂ) * b_m (y : ℂ) := by
    intro y
    have h := congrFun (hvm_step (y - α)) 0
    simp only [almostMathieuTransferMatrix, Matrix.map_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul, sub_add_cancel] at h
    rw [hvm0 (y - α), hvm0 y, sub_add_cancel] at h
    have hV : almostMathieuPotential α coupling (y - α) 1 =
        2 * coupling * Real.cos (2 * Real.pi * y) := by
      simp [almostMathieuPotential]
    rw [hV] at h
    have hmul := congrArg (Complex.exp ((ρ : ℂ) * I) * ·) h
    have hinv1 : Complex.exp ((ρ : ℂ) * I) * Complex.exp (-(ρ : ℂ) * I) = 1 := by
      rw [← Complex.exp_add]; simp
    have hinv2 : Complex.exp ((ρ : ℂ) * I) *
        (Complex.exp (-(ρ : ℂ) * I) * Complex.exp (-(ρ : ℂ) * I)) =
        Complex.exp (-(ρ : ℂ) * I) := by
      rw [← mul_assoc, hinv1, one_mul]
    rw [Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_one] at hmul
    linear_combination -hmul + (b_m (y : ℂ) * ((E : ℂ) -
      ((2 * coupling * Real.cos (2 * Real.pi * y) : ℝ) : ℂ))) * hinv1 -
      b_m ((y + α : ℝ) : ℂ) * hinv2
  -- Holomorphicity, periodicity, and exponential Fourier decay of `b_p` and `b_m`.
  have hbp_diff : DifferentiableOn ℂ b_p {w : ℂ | |w.im| < δ} := by
    have hrew : b_p = fun w => U w 1 0 * 1 + U w 1 1 * (-I) := by
      funext w; simp [b_p, v_p]
    rw [hrew]
    exact ((hU_diff 1 0).mul (differentiableOn_const _)).add
      ((hU_diff 1 1).mul (differentiableOn_const _))
  have hbm_diff : DifferentiableOn ℂ b_m {w : ℂ | |w.im| < δ} := by
    have hrew : b_m = fun w => U w 1 0 * 1 + U w 1 1 * I := by
      funext w; simp [b_m, v_m]
    rw [hrew]
    exact ((hU_diff 1 0).mul (differentiableOn_const _)).add
      ((hU_diff 1 1).mul (differentiableOn_const _))
  have hbp_per : ∀ w : ℂ, |w.im| < δ → b_p (w + 1) = b_p w := fun w hw => by
    dsimp only [b_p, v_p]; rw [hU_per w hw]
  have hbm_per : ∀ w : ℂ, |w.im| < δ → b_m (w + 1) = b_m w := fun w hw => by
    dsimp only [b_m, v_m]; rw [hU_per w hw]
  -- Construct `ℓ²` sequences `u_p(k) := b̂_p(k)` and `u_m(k) := b̂_m(k + m)`.
  let cp : ℤ → ℂ := fun k =>
    ∫ t in (0 : ℝ)..1, b_p (t : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))
  let cm : ℤ → ℂ := fun k =>
    ∫ t in (0 : ℝ)..1, b_m (t : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))
  have hmem_l2 : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f {w : ℂ | |w.im| < δ} →
      (∀ w : ℂ, |w.im| < δ → f (w + 1) = f w) →
      Memℓp (fun k : ℤ =>
        ∫ t in (0 : ℝ)..1, f (t : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))) 2 := by
    intro f hfd hfper
    set η : ℝ := δ / 2
    have hη : 0 < η := half_pos hδ
    have hηδ : η < δ := half_lt_self hδ
    have hK_cpt : IsCompact (Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-η) η) :=
      isCompact_Icc.reProdIm isCompact_Icc
    have hK_sub : Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-η) η ⊆ {w : ℂ | |w.im| < δ} := fun w hw =>
      lt_of_le_of_lt (abs_le.mpr hw.2) hηδ
    obtain ⟨M₀, hM₀⟩ := hK_cpt.exists_bound_of_continuousOn (hfd.continuousOn.mono hK_sub)
    set M : ℝ := max M₀ 0
    have hdec := norm_periodicFourier_le_of_strip hη hηδ (le_max_right _ _) hfd hfper
      (fun w hre him => (hM₀ w ⟨hre, abs_le.mp him⟩).trans (le_max_left _ _))
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    have h2 : (2 : ENNReal).toReal = 2 := by norm_num
    simp_rw [h2, Real.rpow_two]
    have hr : Real.exp (-4 * Real.pi * η) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    have hnat : Summable fun n : ℕ => M ^ 2 * (Real.exp (-4 * Real.pi * η)) ^ n :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left (M ^ 2)
    have hpos : Summable fun n : ℕ => M ^ 2 * Real.exp (-4 * Real.pi * η * |(n : ℝ)|) := by
      refine hnat.congr fun n => ?_
      rw [← Real.exp_nat_mul, abs_of_nonneg (Nat.cast_nonneg n)]; congr 2; ring
    have hdom : Summable fun k : ℤ => M ^ 2 * Real.exp (-4 * Real.pi * η * |(k : ℝ)|) :=
      summable_int_iff_summable_nat_and_neg.mpr
        ⟨hpos.congr fun n => by simp, hpos.congr fun n => by simp⟩
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_) hdom
    have h1 := hdec k
    have h2' : (M * Real.exp (-2 * Real.pi * η * |(k : ℝ)|)) ^ 2 =
        M ^ 2 * Real.exp (-4 * Real.pi * η * |(k : ℝ)|) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    rw [← h2']
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  let up : AlmostMathieu.EllTwo := ⟨cp, hmem_l2 hbp_diff hbp_per⟩
  let um : AlmostMathieu.EllTwo := ⟨fun k => cm (k + m), by
    have h : Memℓp cm 2 := hmem_l2 hbm_diff hbm_per
    change Memℓp (fun k => cm (k + m)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at h ⊢
    exact (Equiv.addRight m).summable_iff.mpr h⟩
  -- Verify `H_{α, λ⁻¹, θ_*} up = (E / λ) • up` and `H_{α, λ⁻¹, θ_*} um = (E / λ) • um`!
  set θ_star : ℝ := ((m : ℝ) * α + (n : ℝ)) / 2
  have hfour_shift : ∀ {f : ℂ → ℂ} (hfd : DifferentiableOn ℂ f {w : ℂ | |w.im| < δ})
      (hfper : ∀ w : ℂ, |w.im| < δ → f (w + 1) = f w) (s : ℝ) (k : ℤ),
      (∫ t in (0 : ℝ)..1,
        f ((t + s : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))) =
        Complex.exp (2 * Real.pi * I * (k : ℂ) * (s : ℂ)) *
          ∫ t in (0 : ℝ)..1, f (t : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)) := by
    intro f hfd hfper s k
    have hrew : (fun t : ℝ =>
          f ((t + s : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))) =
        fun t : ℝ => Complex.exp (2 * Real.pi * I * (k : ℂ) * (s : ℂ)) *
          (f ((t + s : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * ((t + s : ℝ) : ℂ))) := by
      funext t; rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hrew, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right
        (fun u : ℝ => f (u : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (u : ℂ))) s]
    congr 1
    have hper_g : Function.Periodic
        (fun u : ℝ => f (u : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (u : ℂ))) 1 := by
      intro u
      have hf1 : f (((u + 1 : ℝ) : ℂ)) = f (u : ℂ) := by
        simpa [Complex.ofReal_add] using hfper (u : ℂ) (by simp [hδ])
      change f ((u + 1 : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * ((u + 1 : ℝ) : ℂ)) =
        f (u : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (u : ℂ))
      rw [hf1]; congr 1
      rw [Complex.ofReal_add, Complex.ofReal_one, mul_add, mul_one, Complex.exp_add]
      have hexp1 : Complex.exp (-2 * Real.pi * I * (k : ℂ)) = 1 := by
        rw [show (-2 * Real.pi * I * (k : ℂ)) = ((-k : ℤ) : ℂ) * (2 * Real.pi * I) by
          push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I (-k)
      rw [hexp1, mul_one]
    simpa [zero_add, add_comm s 1] using hper_g.intervalIntegral_add_eq s 0
  have hfour_cos : ∀ {f : ℂ → ℂ} (hfd : DifferentiableOn ℂ f {w : ℂ | |w.im| < δ}) (k : ℤ),
      (∫ t in (0 : ℝ)..1,
          ((2 * coupling * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) * f (t : ℂ) *
            Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))) =
        (coupling : ℂ) *
          ((∫ t in (0 : ℝ)..1,
              f (t : ℂ) * Complex.exp (-2 * Real.pi * I * ((k + 1 : ℤ) : ℂ) * (t : ℂ))) +
            (∫ t in (0 : ℝ)..1,
              f (t : ℂ) * Complex.exp (-2 * Real.pi * I * ((k - 1 : ℤ) : ℂ) * (t : ℂ)))) := by
    intro f hfd k
    have hc_f : Continuous fun t : ℝ => f (t : ℂ) :=
      hfd.continuousOn.comp_continuous Complex.continuous_ofReal fun _ => by simp [hδ]
    have hrew : (fun t : ℝ => ((2 * coupling * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) * f (t : ℂ) *
          Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))) =
        fun t : ℝ => (coupling : ℂ) *
          (f (t : ℂ) * Complex.exp (-2 * Real.pi * I * ((k + 1 : ℤ) : ℂ) * (t : ℂ)) +
            f (t : ℂ) * Complex.exp (-2 * Real.pi * I * ((k - 1 : ℤ) : ℂ) * (t : ℂ))) := by
      funext t
      have hcos : ((2 * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) =
          Complex.exp (2 * Real.pi * I * (t : ℂ)) + Complex.exp (-2 * Real.pi * I * (t : ℂ)) := by
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
        have h1 : ((2 * Real.pi * t : ℝ) : ℂ) * I = 2 * Real.pi * I * (t : ℂ) := by push_cast; ring
        have h2 : -((2 * Real.pi * t : ℝ) : ℂ) * I = -2 * Real.pi * I * (t : ℂ) := by
          push_cast; ring
        rw [h1, h2]; ring
      have hL : ((2 * coupling * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) =
          (coupling : ℂ) * ((2 * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) := by push_cast; ring
      rw [hL, hcos]
      have he1 : Complex.exp (2 * Real.pi * I * (t : ℂ)) *
          Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)) =
          Complex.exp (-2 * Real.pi * I * ((k - 1 : ℤ) : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have he2 : Complex.exp (-2 * Real.pi * I * (t : ℂ)) *
          Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)) =
          Complex.exp (-2 * Real.pi * I * ((k + 1 : ℤ) : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination (coupling : ℂ) * f (t : ℂ) * (he1 + he2)
    rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_add]
    · exact (hc_f.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 1
    · exact (hc_f.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 1
  have heig_p : almostMathieuCLM α coupling⁻¹ θ_star up = ((E / coupling : ℝ) : ℂ) • up := by
    rw [almostMathieu_eigen_iff]
    intro k
    have hc_bp : Continuous fun t : ℝ => b_p (t : ℂ) :=
      hbp_diff.continuousOn.comp_continuous Complex.continuous_ofReal fun _ => by simp [hδ]
    have hint_eq : (∫ t in (0 : ℝ)..1,
        (Complex.exp ((ρ : ℂ) * I) * b_p ((t + α : ℝ) : ℂ) +
          Complex.exp (-(ρ : ℂ) * I) * b_p ((t - α : ℝ) : ℂ) +
          ((2 * coupling * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) * b_p (t : ℂ)) *
          Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))) =
        ∫ t in (0 : ℝ)..1,
          (E : ℂ) * b_p (t : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)) :=
      intervalIntegral.integral_congr fun t _ => by rw [hbp_eq t]
    have hsplit : (∫ t in (0 : ℝ)..1,
        (Complex.exp ((ρ : ℂ) * I) * b_p ((t + α : ℝ) : ℂ) +
          Complex.exp (-(ρ : ℂ) * I) * b_p ((t - α : ℝ) : ℂ) +
          ((2 * coupling * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) * b_p (t : ℂ)) *
          Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))) =
        (Complex.exp ((ρ : ℂ) * I) * Complex.exp (2 * Real.pi * I * (k : ℂ) * (α : ℂ)) +
          Complex.exp (-(ρ : ℂ) * I) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (α : ℂ))) * cp k +
        (coupling : ℂ) * (cp (k + 1) + cp (k - 1)) := by
      have hrew1 : (fun t : ℝ =>
          (Complex.exp ((ρ : ℂ) * I) * b_p ((t + α : ℝ) : ℂ) +
            Complex.exp (-(ρ : ℂ) * I) * b_p ((t - α : ℝ) : ℂ) +
            ((2 * coupling * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) * b_p (t : ℂ)) *
            Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))) =
          fun t : ℝ =>
            (Complex.exp ((ρ : ℂ) * I) * (b_p ((t + α : ℝ) : ℂ) *
                Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))) +
              Complex.exp (-(ρ : ℂ) * I) * (b_p ((t + (-α) : ℝ) : ℂ) *
                Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)))) +
            ((2 * coupling * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) * b_p (t : ℂ) *
              Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)) := by
        funext t; rw [sub_eq_add_neg]; ring
      have hc1 : Continuous fun t : ℝ => Complex.exp ((ρ : ℂ) * I) *
          (b_p ((t + α : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))) :=
        continuous_const.mul ((hc_bp.comp (continuous_id.add continuous_const)).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
      have hc2 : Continuous fun t : ℝ => Complex.exp (-(ρ : ℂ) * I) *
          (b_p ((t + (-α) : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))) :=
        continuous_const.mul ((hc_bp.comp (continuous_id.add continuous_const)).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
      have hc3 : Continuous fun t : ℝ => ((2 * coupling * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) *
          b_p (t : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)) :=
        ((Complex.continuous_ofReal.comp
            (continuous_const.mul
              (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).mul
          hc_bp).mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      rw [hrew1, intervalIntegral.integral_add ((hc1.fun_add hc2).intervalIntegrable 0 1)
          (hc3.intervalIntegrable 0 1),
        intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hfour_shift hbp_diff hbp_per α k, hfour_shift hbp_diff hbp_per (-α) k,
        hfour_cos hbp_diff k]
      simp only [Complex.ofReal_neg, mul_neg, neg_mul, cp]; ring
    have hrhs_eq : (∫ t in (0 : ℝ)..1,
        (E : ℂ) * b_p (t : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))) =
        (E : ℂ) * cp k := by
      have : (fun t : ℝ =>
            (E : ℂ) * b_p (t : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))) =
          fun t : ℝ => (E : ℂ) *
            (b_p (t : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))) := by
        funext t; ring
      rw [this, intervalIntegral.integral_const_mul]
    rw [hsplit, hrhs_eq] at hint_eq
    have hcos_eq : Complex.exp ((ρ : ℂ) * I) * Complex.exp (2 * Real.pi * I * (k : ℂ) * (α : ℂ)) +
        Complex.exp (-(ρ : ℂ) * I) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (α : ℂ)) =
        ((2 * Real.cos (2 * Real.pi * (θ_star + (k : ℝ) * α)) : ℝ) : ℂ) := by
      have hrhs : ((2 * Real.cos (2 * Real.pi * (θ_star + (k : ℝ) * α)) : ℝ) : ℂ) =
          2 * Complex.cos ((2 * Real.pi * (θ_star + (k : ℝ) * α) : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos]
      have h1 : (ρ : ℂ) * I + 2 * Real.pi * I * (k : ℂ) * (α : ℂ) =
          ((2 * Real.pi * (θ_star + (k : ℝ) * α) : ℝ) : ℂ) * I := by
        dsimp only [ρ, θ_star]; push_cast; ring
      have h2 : -(ρ : ℂ) * I + -2 * Real.pi * I * (k : ℂ) * (α : ℂ) =
          (-((2 * Real.pi * (θ_star + (k : ℝ) * α) : ℝ) : ℂ)) * I := by
        dsimp only [ρ, θ_star]; push_cast; ring
      rw [hrhs, Complex.cos, ← Complex.exp_add, ← Complex.exp_add, h1, h2]; ring
    rw [hcos_eq] at hint_eq
    change cp (k + 1) + cp (k - 1) + (almostMathieuPotential α coupling⁻¹ θ_star k : ℂ) * cp k =
      ((E / coupling : ℝ) : ℂ) * cp k
    have hc_ne : (coupling : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcoupling
    apply mul_left_cancel₀ hc_ne
    simp only [almostMathieuPotential]
    push_cast at hint_eq ⊢
    field_simp [hc_ne]
    linear_combination hint_eq
  have heig_m : almostMathieuCLM α coupling⁻¹ θ_star um = ((E / coupling : ℝ) : ℂ) • um := by
    rw [almostMathieu_eigen_iff]
    intro k
    have hc_bm : Continuous fun t : ℝ => b_m (t : ℂ) :=
      hbm_diff.continuousOn.comp_continuous Complex.continuous_ofReal fun _ => by simp [hδ]
    set j : ℤ := k + m
    have hint_eq : (∫ t in (0 : ℝ)..1,
        (Complex.exp (-(ρ : ℂ) * I) * b_m ((t + α : ℝ) : ℂ) +
          Complex.exp ((ρ : ℂ) * I) * b_m ((t - α : ℝ) : ℂ) +
          ((2 * coupling * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) * b_m (t : ℂ)) *
          Complex.exp (-2 * Real.pi * I * (j : ℂ) * (t : ℂ))) =
        ∫ t in (0 : ℝ)..1,
          (E : ℂ) * b_m (t : ℂ) * Complex.exp (-2 * Real.pi * I * (j : ℂ) * (t : ℂ)) :=
      intervalIntegral.integral_congr fun t _ => by rw [hbm_eq t]
    have hsplit : (∫ t in (0 : ℝ)..1,
        (Complex.exp (-(ρ : ℂ) * I) * b_m ((t + α : ℝ) : ℂ) +
          Complex.exp ((ρ : ℂ) * I) * b_m ((t - α : ℝ) : ℂ) +
          ((2 * coupling * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) * b_m (t : ℂ)) *
          Complex.exp (-2 * Real.pi * I * (j : ℂ) * (t : ℂ))) =
        (Complex.exp (-(ρ : ℂ) * I) * Complex.exp (2 * Real.pi * I * (j : ℂ) * (α : ℂ)) +
          Complex.exp ((ρ : ℂ) * I) * Complex.exp (-2 * Real.pi * I * (j : ℂ) * (α : ℂ))) * cm j +
        (coupling : ℂ) * (cm (j + 1) + cm (j - 1)) := by
      have hrew1 : (fun t : ℝ =>
          (Complex.exp (-(ρ : ℂ) * I) * b_m ((t + α : ℝ) : ℂ) +
            Complex.exp ((ρ : ℂ) * I) * b_m ((t - α : ℝ) : ℂ) +
            ((2 * coupling * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) * b_m (t : ℂ)) *
            Complex.exp (-2 * Real.pi * I * (j : ℂ) * (t : ℂ))) =
          fun t : ℝ =>
            (Complex.exp (-(ρ : ℂ) * I) * (b_m ((t + α : ℝ) : ℂ) *
                Complex.exp (-2 * Real.pi * I * (j : ℂ) * (t : ℂ))) +
              Complex.exp ((ρ : ℂ) * I) * (b_m ((t + (-α) : ℝ) : ℂ) *
                Complex.exp (-2 * Real.pi * I * (j : ℂ) * (t : ℂ)))) +
            ((2 * coupling * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) * b_m (t : ℂ) *
              Complex.exp (-2 * Real.pi * I * (j : ℂ) * (t : ℂ)) := by
        funext t; rw [sub_eq_add_neg]; ring
      have hc1 : Continuous fun t : ℝ => Complex.exp (-(ρ : ℂ) * I) *
          (b_m ((t + α : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * I * (j : ℂ) * (t : ℂ))) :=
        continuous_const.mul ((hc_bm.comp (continuous_id.add continuous_const)).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
      have hc2 : Continuous fun t : ℝ => Complex.exp ((ρ : ℂ) * I) *
          (b_m ((t + (-α) : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * I * (j : ℂ) * (t : ℂ))) :=
        continuous_const.mul ((hc_bm.comp (continuous_id.add continuous_const)).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
      have hc3 : Continuous fun t : ℝ => ((2 * coupling * Real.cos (2 * Real.pi * t) : ℝ) : ℂ) *
          b_m (t : ℂ) * Complex.exp (-2 * Real.pi * I * (j : ℂ) * (t : ℂ)) :=
        ((Complex.continuous_ofReal.comp
            (continuous_const.mul
              (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).mul
          hc_bm).mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      rw [hrew1, intervalIntegral.integral_add ((hc1.fun_add hc2).intervalIntegrable 0 1)
          (hc3.intervalIntegrable 0 1),
        intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hfour_shift hbm_diff hbm_per α j, hfour_shift hbm_diff hbm_per (-α) j,
        hfour_cos hbm_diff j]
      simp only [Complex.ofReal_neg, mul_neg, neg_mul, cm]; ring
    have hrhs_eq : (∫ t in (0 : ℝ)..1,
        (E : ℂ) * b_m (t : ℂ) * Complex.exp (-2 * Real.pi * I * (j : ℂ) * (t : ℂ))) =
        (E : ℂ) * cm j := by
      have : (fun t : ℝ =>
            (E : ℂ) * b_m (t : ℂ) * Complex.exp (-2 * Real.pi * I * (j : ℂ) * (t : ℂ))) =
          fun t : ℝ => (E : ℂ) *
            (b_m (t : ℂ) * Complex.exp (-2 * Real.pi * I * (j : ℂ) * (t : ℂ))) := by
        funext t; ring
      rw [this, intervalIntegral.integral_const_mul]
    rw [hsplit, hrhs_eq] at hint_eq
    have hcos_eq : Complex.exp (-(ρ : ℂ) * I) * Complex.exp (2 * Real.pi * I * (j : ℂ) * (α : ℂ)) +
        Complex.exp ((ρ : ℂ) * I) * Complex.exp (-2 * Real.pi * I * (j : ℂ) * (α : ℂ)) =
        ((2 * Real.cos (2 * Real.pi * (θ_star + (k : ℝ) * α)) : ℝ) : ℂ) := by
      have hrhs : ((2 * Real.cos (2 * Real.pi * (θ_star + (k : ℝ) * α)) : ℝ) : ℂ) =
          2 * Complex.cos ((2 * Real.pi * (θ_star + (k : ℝ) * α) : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos]
      have harg1 : -(ρ : ℂ) * I + 2 * Real.pi * I * (j : ℂ) * (α : ℂ) =
          ((2 * Real.pi * (θ_star + (k : ℝ) * α) : ℝ) : ℂ) * I +
            ((-n : ℤ) : ℂ) * (2 * Real.pi * I) := by
        dsimp only [ρ, θ_star, j]; push_cast; ring
      have harg2 : (ρ : ℂ) * I + -2 * Real.pi * I * (j : ℂ) * (α : ℂ) =
          (-((2 * Real.pi * (θ_star + (k : ℝ) * α) : ℝ) : ℂ)) * I +
            (n : ℂ) * (2 * Real.pi * I) := by
        dsimp only [ρ, θ_star, j]; push_cast; ring
      rw [hrhs, Complex.cos, ← Complex.exp_add, ← Complex.exp_add, harg1, harg2,
        Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
        Complex.exp_int_mul_two_pi_mul_I, mul_one, mul_one]
      ring
    rw [hcos_eq] at hint_eq
    change cm (k + 1 + m) + cm (k - 1 + m) +
        (almostMathieuPotential α coupling⁻¹ θ_star k : ℂ) * cm (k + m) =
      ((E / coupling : ℝ) : ℂ) * cm (k + m)
    have hj1 : k + 1 + m = j + 1 := by dsimp only [j]; ring
    have hj2 : k - 1 + m = j - 1 := by dsimp only [j]; ring
    rw [hj1, hj2]
    have hc_ne : (coupling : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcoupling
    apply mul_left_cancel₀ hc_ne
    simp only [almostMathieuPotential]
    push_cast at hint_eq ⊢
    field_simp [hc_ne]
    linear_combination hint_eq
  -- Nonzero `up ≠ 0`: otherwise `b_p ≡ 0` on `ℝ`, whence `v_p 0 = 0`, contradicting `det U 0 = 1`.
  have hup_ne : up ≠ 0 := by
    intro h0
    have hcp0 : ∀ k : ℤ, cp k = 0 := fun k => by
      have := congrFun (congrArg Subtype.val h0) k; simpa [up] using this
    have hbp0 : ∀ x : ℝ, b_p (x : ℂ) = 0 := fun x => by
      rw [periodic_eq_tsum_fourier hδ hbp_diff hbp_per x]
      simp [cp] at hcp0; simp [hcp0]
    have hvp00 : v_p (0 : ℂ) 0 = 0 := by
      have := hvp0 0; rw [Complex.ofReal_zero, hbp0 (0 + α), mul_zero] at this; exact this
    have hvp01 : v_p (0 : ℂ) 1 = 0 := by
      simpa using hbp0 0
    have hvp_zero : U 0 *ᵥ ![1, -I] = 0 := by
      ext i; fin_cases i <;> [exact hvp00; exact hvp01]
    have hdet0 : (U 0).det = 0 := by
      by_contra hne
      have hinv := congrArg ((U 0)⁻¹ *ᵥ ·) hvp_zero
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hne),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
      have := congrFun hinv 0; simp at this
    rw [hU_det 0 (by simp [hδ])] at hdet0
    exact one_ne_zero hdet0
  -- Apply Wronskian simplicity (`eigen_eq_smul_of_eigen`): `um = c • up`!
  obtain ⟨c, hc⟩ := eigen_eq_smul_of_eigen heig_m heig_p hup_ne
  have hcm_eq : ∀ k : ℤ, cm (k + m) = c * cp k := fun k => by
    have := congrFun (congrArg Subtype.val hc) k
    simpa [up, um] using this
  -- By Fourier inversion, `b_m(x) = c * exp(2πi m x) * b_p(x)` for ALL `x : ℝ`!
  have hbm_prop : ∀ x : ℝ, b_m (x : ℂ) = c * Complex.exp (2 * Real.pi * I * (m : ℂ) * (x : ℂ)) *
      b_p (x : ℂ) := by
    intro x
    rw [periodic_eq_tsum_fourier hδ hbm_diff hbm_per x,
      periodic_eq_tsum_fourier hδ hbp_diff hbp_per x]
    change ∑' j : ℤ, cm j * Complex.exp (2 * Real.pi * I * (j : ℂ) * (x : ℂ)) =
      c * Complex.exp (2 * Real.pi * I * (m : ℂ) * (x : ℂ)) *
        ∑' k : ℤ, cp k * Complex.exp (2 * Real.pi * I * (k : ℂ) * (x : ℂ))
    rw [← (Equiv.addRight m).tsum_eq, ← tsum_mul_left]
    congr 1; funext k
    change cm (k + m) * Complex.exp (2 * Real.pi * I * ((k + m : ℤ) : ℂ) * (x : ℂ)) = _
    have hexp : Complex.exp (2 * Real.pi * I * ((k + m : ℤ) : ℂ) * (x : ℂ)) =
        Complex.exp (2 * Real.pi * I * (m : ℂ) * (x : ℂ)) *
          Complex.exp (2 * Real.pi * I * (k : ℂ) * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hcm_eq k, hexp]; ring
  -- Hence `v_m(0) = c • v_p(0)`, contradicting `det (U 0 * !![1, 1; -I, I]) = 2 * I ≠ 0`!
  have hvm_0 : v_m (0 : ℂ) 0 = c * v_p (0 : ℂ) 0 := by
    have hvm00 := hvm0 0
    have hvp00 := hvp0 0
    rw [Complex.ofReal_zero] at hvm00 hvp00
    rw [hvm00, hvp00, hbm_prop (0 + α)]
    have hexp : Complex.exp (-(ρ : ℂ) * I) *
        Complex.exp (2 * Real.pi * I * (m : ℂ) * ((0 + α : ℝ) : ℂ)) =
        Complex.exp ((ρ : ℂ) * I) := by
      rw [← Complex.exp_add]
      have harg : -(ρ : ℂ) * I + 2 * Real.pi * I * (m : ℂ) * ((0 + α : ℝ) : ℂ) =
          (ρ : ℂ) * I + ((-n : ℤ) : ℂ) * (2 * Real.pi * I) := by
        dsimp only [ρ]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    linear_combination c * b_p ((0 + α : ℝ) : ℂ) * hexp
  have hvm_1 : v_m (0 : ℂ) 1 = c * v_p (0 : ℂ) 1 := by
    simpa [b_m, b_p] using hbm_prop 0
  have hdep : U 0 *ᵥ (![1, I] - c • ![1, -I]) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
    ext i; fin_cases i
    · change v_m 0 0 - c * v_p 0 0 = 0; rw [hvm_0, sub_self]
    · change v_m 0 1 - c * v_p 0 1 = 0; rw [hvm_1, sub_self]
  have hvec_ne : (![1, I] - c • ![1, -I] : Fin 2 → ℂ) ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    have h01 := congrFun h0 1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.zero_apply, sub_eq_zero, mul_one] at h00 h01
    rw [← h00] at h01
    have : (2 : ℂ) * I = 0 := by linear_combination h01
    exact mul_ne_zero two_ne_zero Complex.I_ne_zero this
  have hinv := congrArg ((U 0)⁻¹ *ᵥ ·) hdep
  rw [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (by rw [hU_det 0 (by simp [hδ])]; exact isUnit_one),
    Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
  exact hvec_ne hinv

/-- **Avila–Jitomirskaya (2009) Zero-Beta Ten Martini (`β(α) = 0`, `|λ| ≠ 1`):**
if `α` is irrational with `(expDiophantineSet α).Nonempty` and `diophantineBetaFinite α = 0`,
then for every `0 < coupling < 1` and every phase `θ`, no nontrivial open interval `(a, b)` lies
inside `{E : ℝ | (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM α coupling θ)}`. -/
public theorem not_interval_subset_spectrum_of_zero_beta {α coupling : ℝ} (hα : Irrational α)
    (hne : (expDiophantineSet α).Nonempty) (hβ0 : diophantineBetaFinite α = 0)
    (hc0 : 0 < coupling) (hc1 : coupling < 1) (θ : ℝ) {a b : ℝ} (hab : a < b) :
    ¬ (Set.Ioo a b ⊆ {E : ℝ | (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM α coupling θ)}) := by
  intro hsub
  have hL0 : ∀ E ∈ Set.Ioo a b, lyapunovExponent α coupling E = 0 := by
    intro E hE
    rw [lyapunovExponent_eq_max_log_of_mem_spectrum hα coupling θ E (hsub hE),
      abs_of_pos hc0, max_eq_left (Real.log_nonpos hc0.le hc1.le)]
  set E₀ : ℝ := (a + b) / 2
  obtain ⟨r₀, δ, C_fam, ψ_fam, hr₀, hδ, hfam, _, hψ_cont, hanti, _⟩ :=
    aj09_theorem_3_2 α coupling
      (by dsimp only [E₀]; linarith : a < E₀) (by dsimp only [E₀]; linarith : E₀ < b) hL0
  -- Continuity and strict antitonicity of `ρ(E) := ∫₀¹ (ψ_fam E x).re dx` on `(E₀ - r₀, E₀ + r₀)`.
  set ρ : ℝ → ℝ := fun E => ∫ x in (0 : ℝ)..1, (ψ_fam E (x : ℂ)).re
  set E₁ : ℝ := E₀ - r₀ / 2
  set E₂ : ℝ := E₀ + r₀ / 2
  have hE1_mem : E₁ ∈ Set.Ioo (E₀ - r₀) (E₀ + r₀) :=
    ⟨by dsimp only [E₁]; linarith, by dsimp only [E₁]; linarith⟩
  have hE2_mem : E₂ ∈ Set.Ioo (E₀ - r₀) (E₀ + r₀) :=
    ⟨by dsimp only [E₂]; linarith, by dsimp only [E₂]; linarith⟩
  have hρ_lt : ρ E₂ < ρ E₁ := hanti hE1_mem hE2_mem (by dsimp only [E₁, E₂]; linarith)
  have hρ_cont : ContinuousOn ρ (Set.Icc E₁ E₂) := by
    have hcont2 : ContinuousOn (fun p : ℝ × ℝ => (ψ_fam p.1 (p.2 : ℂ)).re)
        (Set.Icc E₁ E₂ ×ˢ Set.Icc (0 : ℝ) 1) :=
      Complex.continuous_re.comp_continuousOn
        (hψ_cont.comp
          (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)).continuousOn
          fun p hp => ⟨⟨by dsimp only [E₁] at hp; linarith [hp.1.1],
            by dsimp only [E₂] at hp; linarith [hp.1.2]⟩, by simp [hδ]⟩)
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont2
    intro E hE
    refine ContinuousWithinAt.congr
      (f := fun t : ℝ => ∫ x in Set.Ioc (0 : ℝ) 1, (ψ_fam t (x : ℂ)).re)
      ?_ (fun t _ => intervalIntegral.integral_of_le zero_le_one)
      (intervalIntegral.integral_of_le zero_le_one)
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => B)
      ?_ ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hct : ContinuousOn (fun x : ℝ => (ψ_fam t (x : ℂ)).re) (Set.Icc 0 1) :=
        hcont2.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx => ⟨ht, hx⟩
      exact (hct.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hB (t, x) ⟨ht, Set.Ioc_subset_Icc_self hx⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact (hcont2.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht => ⟨ht, Set.Ioc_subset_Icc_self hx⟩) E hE
  -- Density of `ℤ α + ℤ` in `ℝ`: find `m, n : ℤ` with `π (m α + n) ∈ (ρ E₂, ρ E₁)`.
  have hdense : Dense (AddSubgroup.closure ({α, 1} : Set ℝ) : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using hα)
  have hIoo_ne : (Set.Ioo (ρ E₂ / Real.pi) (ρ E₁ / Real.pi)).Nonempty :=
    ⟨(ρ E₂ / Real.pi + ρ E₁ / Real.pi) / 2, by
      have hlt : ρ E₂ / Real.pi < ρ E₁ / Real.pi := div_lt_div_of_pos_right hρ_lt Real.pi_pos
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
    · rintro u v _ _ ⟨m₁, n₁, rfl⟩ ⟨m₂, n₂, rfl⟩
      exact ⟨m₁ + m₂, n₁ + n₂, by push_cast; ring⟩
    · rintro u _ ⟨m, n, rfl⟩
      exact ⟨-m, -n, by push_cast; ring⟩
  obtain ⟨m, n, rfl⟩ := hform y_rat hy_mem
  set ρ_star : ℝ := Real.pi * ((m : ℝ) * α + (n : ℝ))
  have hρ_star_mem : ρ_star ∈ Set.Icc (ρ E₂) (ρ E₁) := by
    have h1 : ρ E₂ < ρ_star := by
      have := (div_lt_iff₀ Real.pi_pos).mp hy_Ioo.1; dsimp only [ρ_star]; linarith
    have h2 : ρ_star < ρ E₁ := by
      have := (lt_div_iff₀ Real.pi_pos).mp hy_Ioo.2; dsimp only [ρ_star]; linarith
    exact ⟨h1.le, h2.le⟩
  obtain ⟨E_star, hE_star_Icc, hρ_eq⟩ :=
    intermediate_value_Icc' (by dsimp only [E₁, E₂]; linarith : E₁ ≤ E₂) hρ_cont hρ_star_mem
  have hE_star : E_star ∈ Set.Ioo (E₀ - r₀) (E₀ + r₀) :=
    ⟨by dsimp only [E₁] at hE_star_Icc; linarith [hE_star_Icc.1],
     by dsimp only [E₂] at hE_star_Icc; linarith [hE_star_Icc.2]⟩
  obtain ⟨hC_diff, hψ_diff, hC_per, hψ_per, hC_det, hC_real, hψ_real, hC_conj⟩ :=
    hfam E_star hE_star
  -- Solve the cohomological equation `g(x + α) - g(x) = ψ(x) - ρ_star` on `{|Im w| < δ / 8}`!
  set η : ℝ := δ / 2
  have hη : 0 < η := half_pos hδ
  have hηδ : η < δ := half_lt_self hδ
  have hK_cpt : IsCompact (Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-η) η) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hK_sub : Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-η) η ⊆ {w : ℂ | |w.im| < δ} := fun w hw =>
    lt_of_le_of_lt (abs_le.mpr hw.2) hηδ
  obtain ⟨M₀, hM₀⟩ := hK_cpt.exists_bound_of_continuousOn (hψ_diff.continuousOn.mono hK_sub)
  set M : ℝ := max M₀ 0
  have hψ_dec : ∀ k : ℤ,
      ‖∫ t in (0 : ℝ)..1, ψ_fam E_star (t : ℂ) *
          Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))‖ ≤
        M * Real.exp (-2 * Real.pi * η * |(k : ℝ)|) :=
    norm_periodicFourier_le_of_strip hη hηδ (le_max_right _ _) hψ_diff hψ_per
      (fun w hre him => (hM₀ w ⟨hre, abs_le.mp him⟩).trans (le_max_left _ _))
  have hdioph : isExpDiophantine α (Real.pi * η / 2) :=
    isExpDiophantine_of_gt_diophantineBetaFinite hne (by rw [hβ0]; positivity)
  obtain ⟨C_d, hCd_pos, hCd⟩ := norm_exp_sub_one_ge_of_isExpDiophantine hdioph
  let ψhat : ℤ → ℂ := fun k =>
    ∫ t in (0 : ℝ)..1, ψ_fam E_star (t : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ))
  let ghat : ℤ → ℂ := fun k =>
    if k = 0 then 0 else ψhat k / (Complex.exp (2 * Real.pi * I * (k : ℂ) * (α : ℂ)) - 1)
  have hghat_bd : ∀ k : ℤ,
      ‖ghat k‖ ≤ (M / C_d) * Real.exp (-(3 * Real.pi * η / 2) * |(k : ℝ)|) := by
    intro k
    dsimp only [ghat]
    split_ifs with hk0
    · simp only [norm_zero, neg_mul]; positivity
    · rw [norm_div]
      have hnum := hψ_dec k
      have hden := hCd k hk0
      have hden_pos : 0 < C_d * Real.exp (-(Real.pi * η / 2) * |(k : ℝ)|) := by positivity
      calc ‖ψhat k‖ / ‖Complex.exp (2 * Real.pi * I * (k : ℂ) * (α : ℂ)) - 1‖
          ≤ (M * Real.exp (-2 * Real.pi * η * |(k : ℝ)|)) /
              (C_d * Real.exp (-(Real.pi * η / 2) * |(k : ℝ)|)) :=
            div_le_div₀ (by positivity) hnum hden_pos hden
        _ = (M / C_d) * Real.exp (-(3 * Real.pi * η / 2) * |(k : ℝ)|) := by
            rw [mul_div_mul_comm, ← Real.exp_sub]; congr 2; ring
  set δ' : ℝ := η / 4
  have hδ'_pos : 0 < δ' := by positivity
  have hδ'_lt_δ : δ' < δ := by dsimp only [δ', η]; linarith
  let g : ℂ → ℂ := fun w => ∑' k : ℤ, ghat k * Complex.exp (2 * Real.pi * I * (k : ℂ) * w)
  have hterm_bd : ∀ (k : ℤ) (w : ℂ), |w.im| ≤ 2 * δ' →
      ‖ghat k * Complex.exp (2 * Real.pi * I * (k : ℂ) * w)‖ ≤
        (M / C_d) * Real.exp (-(Real.pi * η / 2) * |(k : ℝ)|) := by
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
        Real.exp (Real.pi * η * |(k : ℝ)|) := by
      apply Real.exp_le_exp.mpr
      have h1 : -2 * Real.pi * (k : ℝ) * w.im ≤ |(-2 * Real.pi * (k : ℝ) * w.im)| := le_abs_self _
      have h2 : |(-2 * Real.pi * (k : ℝ) * w.im)| = 2 * Real.pi * |(k : ℝ)| * |w.im| := by
        rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos, abs_of_pos Real.pi_pos]
      have h3 : 2 * Real.pi * |(k : ℝ)| * |w.im| ≤ 2 * Real.pi * |(k : ℝ)| * (2 * δ') :=
        mul_le_mul_of_nonneg_left hw (by positivity)
      have h4 : 2 * Real.pi * |(k : ℝ)| * (2 * δ') = Real.pi * η * |(k : ℝ)| := by
        dsimp only [δ']; ring
      linarith
    calc ‖ghat k‖ * Real.exp (-2 * Real.pi * (k : ℝ) * w.im)
        ≤ ((M / C_d) * Real.exp (-(3 * Real.pi * η / 2) * |(k : ℝ)|)) *
            Real.exp (Real.pi * η * |(k : ℝ)|) :=
          mul_le_mul (hghat_bd k) hexp_le (Real.exp_pos _).le (by positivity)
      _ = (M / C_d) * Real.exp (-(Real.pi * η / 2) * |(k : ℝ)|) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hsum_bd : Summable fun k : ℤ => (M / C_d) * Real.exp (-(Real.pi * η / 2) * |(k : ℝ)|) := by
    have hr : Real.exp (-(Real.pi * η / 2)) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    have hnat : Summable fun n : ℕ => (M / C_d) * (Real.exp (-(Real.pi * η / 2))) ^ n :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left (M / C_d)
    have hpos : Summable fun n : ℕ => (M / C_d) * Real.exp (-(Real.pi * η / 2) * |(n : ℝ)|) := by
      refine hnat.congr fun n => ?_
      rw [← Real.exp_nat_mul, abs_of_nonneg (Nat.cast_nonneg n)]; congr 2; ring
    exact summable_int_iff_summable_nat_and_neg.mpr
      ⟨by simpa using hpos, by simpa [abs_neg] using hpos⟩
  have hg_diff : DifferentiableOn ℂ g {w : ℂ | |w.im| < δ'} := by
    refine differentiableOn_tsum_of_summable_norm hsum_bd
      (fun k => (Differentiable.differentiableOn
        ((differentiable_const _).mul (Complex.differentiable_exp.comp
          ((differentiable_const _).mul differentiable_id)))))
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
      fun k w hw => hterm_bd k w (by have : |w.im| < δ' := hw; linarith)
  have hg_per : ∀ w : ℂ, |w.im| < δ' → g (w + 1) = g w := fun w _ => by
    dsimp only [g]
    congr 1; funext k
    rw [mul_add, mul_one, Complex.exp_add]
    have hexp1 : Complex.exp (2 * Real.pi * I * (k : ℂ)) = 1 := by
      rw [show 2 * Real.pi * I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hexp1, mul_one]
  -- Reality of `g` on `ℝ`: `ψ_fam E_star` is real on `ℝ`, so `ghat (-k) = conj (ghat k)`.
  have hghat_conj : ∀ k : ℤ, ghat (-k) = starRingEnd ℂ (ghat k) := by
    intro k
    have hψ_conj : ψhat (-k) = starRingEnd ℂ (ψhat k) := by
      dsimp only [ψhat]
      have hc : Continuous fun t : ℝ => ψ_fam E_star (t : ℂ) *
          Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)) :=
        (hψ_diff.continuousOn.comp_continuous Complex.continuous_ofReal
          fun _ => by simp [hδ]).mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      change _ = Complex.conjCLE.toContinuousLinearMap
        (∫ t in (0 : ℝ)..1, ψ_fam E_star (t : ℂ) *
          Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)))
      rw [← Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
        (hc.intervalIntegrable 0 1)]
      refine intervalIntegral.integral_congr fun t _ => ?_
      change ψ_fam E_star (t : ℂ) * Complex.exp (-2 * Real.pi * I * ((-k : ℤ) : ℂ) * (t : ℂ)) =
        starRingEnd ℂ
          (ψ_fam E_star (t : ℂ) * Complex.exp (-2 * Real.pi * I * (k : ℂ) * (t : ℂ)))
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
  have hg_real : ∀ x : ℝ, (g (x : ℂ)).im = 0 := by
    intro x
    rw [← Complex.conj_eq_iff_im]
    -- Compare `conj (g x)` with `g x` by reindexing `k ↦ -k`!
    dsimp only [g]
    rw [← Complex.conjCLE_apply, Complex.conjCLE.map_tsum, ← (Equiv.neg ℤ).tsum_eq]
    congr 1; funext k
    simp only [Equiv.neg_apply, Complex.conjCLE_apply, map_mul, ← Complex.exp_conj,
      hghat_conj k, starRingEnd_self_apply]
    congr 2
    simp only [Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]
    push_cast; ring
  -- Exact cohomological equation: `g(x + α) - g(x) = ψ_fam E_star x - ρ_star` for all `x : ℝ`!
  have hg_cohom : ∀ x : ℝ, (g ((x + α : ℝ) : ℂ)).re - (g (x : ℂ)).re =
      (ψ_fam E_star (x : ℂ)).re - ρ_star := by
    intro x
    have hC : g ((x + α : ℝ) : ℂ) - g (x : ℂ) = ψ_fam E_star (x : ℂ) - (ρ_star : ℂ) := by
      have hsum1 : Summable fun k : ℤ =>
          ghat k * Complex.exp (2 * Real.pi * I * (k : ℂ) * ((x + α : ℝ) : ℂ)) :=
        Summable.of_norm_bounded hsum_bd fun k => hterm_bd k _ (by simp [hδ'_pos.le])
      have hsum2 : Summable fun k : ℤ =>
          ghat k * Complex.exp (2 * Real.pi * I * (k : ℂ) * (x : ℂ)) :=
        Summable.of_norm_bounded hsum_bd fun k => hterm_bd k _ (by simp [hδ'_pos.le])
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
          rw [hexp]
          field_simp [hne]
      have hψ0 : ψhat 0 = (ρ_star : ℂ) := by
        dsimp only [ψhat]
        simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
        rw [← hρ_eq]
        dsimp only [ρ]
        have hre_eq : (fun t : ℝ => ψ_fam E_star (t : ℂ)) =
            fun t : ℝ => ((ψ_fam E_star (t : ℂ)).re : ℂ) := by
          funext t; apply Complex.ext <;> simp [hψ_real t]
        rw [hre_eq, intervalIntegral.integral_ofReal]
      have hinv := periodic_eq_tsum_fourier hδ hψ_diff hψ_per x
      have hsum_ψ : Summable fun k : ℤ =>
          ψhat k * Complex.exp (2 * Real.pi * I * (k : ℂ) * (x : ℂ)) := by
        have hterm : ∀ k : ℤ, ‖ψhat k * Complex.exp (2 * Real.pi * I * (k : ℂ) * (x : ℂ))‖ ≤
            M * Real.exp (-2 * Real.pi * η * |(k : ℝ)|) := fun k => by
          rw [norm_mul, show 2 * Real.pi * I * (k : ℂ) * (x : ℂ) =
              ((2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) * I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hψ_dec k
        have hr : Real.exp (-2 * Real.pi * η) < 1 :=
          Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
        have hnat : Summable fun n : ℕ => M * (Real.exp (-2 * Real.pi * η)) ^ n :=
          (summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left M
        have hpos : Summable fun n : ℕ => M * Real.exp (-2 * Real.pi * η * |(n : ℝ)|) := by
          refine hnat.congr fun n => ?_
          rw [← Real.exp_nat_mul, abs_of_nonneg (Nat.cast_nonneg n)]; congr 2; ring
        exact Summable.of_norm_bounded
          (summable_int_iff_summable_nat_and_neg.mpr
            ⟨by simpa using hpos, by simpa [abs_neg] using hpos⟩) hterm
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
    have hre := congrArg Complex.re hC
    simpa using hre
  -- Define `B(w) := rotMatC (-g w) * C_fam E_star w` and invoke Puig/Wronskian contradiction!
  let B : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun w => rotMatC (-g w) * C_fam E_star w
  refine not_analytic_rot_reducible_at_resonant_angle (E := E_star) hα hc0.ne' m n hδ'_pos (B := B)
    ?_ ?_ ?_ ?_ ?_
  · intro i j
    have hR : ∀ a b, DifferentiableOn ℂ (fun w => rotMatC (-g w) a b) {w : ℂ | |w.im| < δ'} := by
      intro a b
      fin_cases a <;> fin_cases b
      · change DifferentiableOn ℂ (fun w => Complex.cos (-g w)) _
        exact Complex.differentiable_cos.comp_differentiableOn hg_diff.neg
      · change DifferentiableOn ℂ (fun w => -Complex.sin (-g w)) _
        exact (Complex.differentiable_sin.comp_differentiableOn hg_diff.neg).neg
      · change DifferentiableOn ℂ (fun w => Complex.sin (-g w)) _
        exact Complex.differentiable_sin.comp_differentiableOn hg_diff.neg
      · change DifferentiableOn ℂ (fun w => Complex.cos (-g w)) _
        exact Complex.differentiable_cos.comp_differentiableOn hg_diff.neg
    have hrew : (fun w => B w i j) =
        fun w => rotMatC (-g w) i 0 * C_fam E_star w 0 j +
          rotMatC (-g w) i 1 * C_fam E_star w 1 j := by
      funext w; simp [B, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hrew]
    exact ((hR i 0).mul ((hC_diff 0 j).mono fun w hw => lt_trans hw hδ'_lt_δ)).add
      ((hR i 1).mul ((hC_diff 1 j).mono fun w hw => lt_trans hw hδ'_lt_δ))
  · intro w hw
    dsimp only [B]; rw [hg_per w hw, hC_per w (lt_trans hw hδ'_lt_δ)]
  · intro w hw
    dsimp only [B]
    rw [Matrix.det_mul, hC_det w (lt_trans hw hδ'_lt_δ), mul_one]
    simp only [rotMatC, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination Complex.cos_sq_add_sin_sq (-g w)
  · intro x i j
    have hgr : g (x : ℂ) = ((g (x : ℂ)).re : ℂ) := by apply Complex.ext <;> simp [hg_real x]
    have hRr : ∀ a b, (rotMatC (-g (x : ℂ)) a b).im = 0 := by
      intro a b
      rw [hgr]
      fin_cases a <;> fin_cases b <;>
        simp [rotMatC, ← Complex.ofReal_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [B, Matrix.mul_apply, Fin.sum_univ_two, Complex.add_im, Complex.mul_im,
      hRr, hC_real, mul_zero, zero_mul, add_zero]
  · intro x
    set BR : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => (B (t : ℂ)).map Complex.re
    set CR : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => (C_fam E_star (t : ℂ)).map Complex.re
    have hBR_eq : ∀ t : ℝ, BR t = rotMat (-(g (t : ℂ)).re) * CR t := fun t => by
      have hgr : g (t : ℂ) = ((g (t : ℂ)).re : ℂ) := by apply Complex.ext <;> simp [hg_real t]
      have hRr : ∀ a b, (rotMatC (-g (t : ℂ)) a b) = ((rotMat (-(g (t : ℂ)).re) a b : ℝ) : ℂ) := by
        intro a b; rw [hgr]
        fin_cases a <;> fin_cases b <;>
          simp [rotMatC, rotMat, ← Complex.ofReal_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hCr : ∀ a b, C_fam E_star (t : ℂ) a b = ((CR t a b : ℝ) : ℂ) := fun a b => by
        apply Complex.ext <;> simp [CR, hC_real t a b]
      ext i j
      simp only [BR, B, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, hRr, hCr]
      norm_cast
    have hrot_mul : ∀ φ₁ φ₂ : ℝ, rotMat φ₁ * rotMat φ₂ = rotMat (φ₁ + φ₂) := fun φ₁ φ₂ => by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [rotMat, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring
    have hBR_inv : (BR x)⁻¹ = (CR x)⁻¹ * rotMat ((g (x : ℂ)).re) := by
      rw [hBR_eq x]
      have hdetC : (CR x).det = 1 := by
        have h1 := (Complex.ofRealHom.map_det (CR x)).symm
        change ((CR x).map Complex.ofReal).det = ((CR x).det : ℂ) at h1
        have h2 : (CR x).map Complex.ofReal = C_fam E_star (x : ℂ) := by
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
    change BR (x + α) * almostMathieuTransferMatrix α coupling x E_star 1 * (BR x)⁻¹ = rotMat ρ_star
    rw [hBR_eq (x + α), hBR_inv]
    calc rotMat (-(g ((x + α : ℝ) : ℂ)).re) * CR (x + α) *
          almostMathieuTransferMatrix α coupling x E_star 1 *
          ((CR x)⁻¹ * rotMat (g (x : ℂ)).re)
        = rotMat (-(g ((x + α : ℝ) : ℂ)).re) *
            (CR (x + α) * almostMathieuTransferMatrix α coupling x E_star 1 * (CR x)⁻¹) *
            rotMat (g (x : ℂ)).re := by simp only [Matrix.mul_assoc]
      _ = rotMat (-(g ((x + α : ℝ) : ℂ)).re) * rotMat (ψ_fam E_star (x : ℂ)).re *
            rotMat (g (x : ℂ)).re := by rw [hC_conj x]
      _ = rotMat (-(g ((x + α : ℝ) : ℂ)).re + (ψ_fam E_star (x : ℂ)).re + (g (x : ℂ)).re) := by
            rw [hrot_mul, hrot_mul]
      _ = rotMat ρ_star := by congr 1; linarith [hg_cohom x]

end ZeroBetaTenMartini

/-! ## Section 3: Subcritical Liouville Ten Martini (`0 < β(α) < ∞`, `e^{-2 β(α)} < |λ| < 1`) -/

section LiouvilleSubcritical

/-- Squared Frobenius norm of a real `2 × 2` matrix. -/
private def frobSq (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2

private theorem frobSq_nonneg (A : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ frobSq A := by
  dsimp only [frobSq]; positivity

private theorem frobSq_mul_le (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    frobSq (A * B) ≤ frobSq A * frobSq B := by
  dsimp only [frobSq]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  nlinarith [sq_nonneg (A 0 0 * B 1 0 - A 0 1 * B 0 0),
    sq_nonneg (A 0 0 * B 1 1 - A 0 1 * B 0 1),
    sq_nonneg (A 1 0 * B 1 0 - A 1 1 * B 0 0),
    sq_nonneg (A 1 0 * B 1 1 - A 1 1 * B 0 1)]

private theorem frobSq_rotMat_mul (φ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    frobSq (rotMat φ * A) = frobSq A := by
  dsimp only [frobSq]
  simp only [rotMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hc := Real.cos_sq_add_sin_sq φ
  linear_combination (A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2) * hc

private theorem frobSq_mul_rotMat (A : Matrix (Fin 2) (Fin 2) ℝ) (φ : ℝ) :
    frobSq (A * rotMat φ) = frobSq A := by
  dsimp only [frobSq]
  simp only [rotMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hc := Real.cos_sq_add_sin_sq φ
  linear_combination (A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2) * hc

/-- **8-line `SL(2, ℝ)` / `SO(2)` Quadratic Trace Perturbation Lemma:**
for every `M ∈ SL(2, ℝ)` (`det M = 1`) and every rotation `rotMat Φ` with
`frobSq (M - rotMat Φ) ≤ ε ^ 2` (`0 ≤ ε`), we have BOTH:
1. `|M.trace| ≤ 2 + ε ^ 2` (quadratic overshoot for ALL `Φ`!), and
2. `|M.trace - 2 * cos Φ| ≤ 2 * ε + ε ^ 2`. -/
private theorem sl2_trace_perturb_rotMat {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1)
    {Φ ε : ℝ} (hε : 0 ≤ ε) (hclose : frobSq (M - rotMat Φ) ≤ ε ^ 2) :
    |M.trace| ≤ 2 + ε ^ 2 ∧ |M.trace - 2 * Real.cos Φ| ≤ 2 * ε + ε ^ 2 := by
  set E : Matrix (Fin 2) (Fin 2) ℝ := rotMat (-Φ) * (M - rotMat Φ)
  have hE_frob : frobSq E ≤ ε ^ 2 := by
    dsimp only [E]; rwa [frobSq_rotMat_mul]
  have hrot_inv : rotMat (-Φ) * rotMat Φ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotMat, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]
    · ring_nf; linarith [Real.cos_sq_add_sin_sq Φ]
    · ring
    · ring
    · linarith [Real.cos_sq_add_sin_sq Φ]
  have hrot_inv' : rotMat Φ * rotMat (-Φ) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotMat, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]
    · ring_nf; linarith [Real.cos_sq_add_sin_sq Φ]
    · ring
    · ring
    · linarith [Real.cos_sq_add_sin_sq Φ]
  have hM_eq : M = rotMat Φ * (1 + E) := by
    dsimp only [E]
    rw [Matrix.mul_sub, hrot_inv, add_sub_cancel, ← Matrix.mul_assoc, hrot_inv', Matrix.one_mul]
  have hdet_IE : (1 + E).det = 1 := by
    have hdetR : (rotMat Φ).det = 1 := by
      simp [rotMat, Matrix.det_fin_two]; linarith [Real.cos_sq_add_sin_sq Φ]
    have h1 := congrArg Matrix.det hM_eq
    rw [hdet, Matrix.det_mul, hdetR, one_mul] at h1
    exact h1.symm
  have htrE : E 0 0 + E 1 1 = -(E 0 0 * E 1 1 - E 0 1 * E 1 0) := by
    simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)] at hdet_IE
    linarith
  have htrM : M.trace = Real.cos Φ * (2 + (E 0 0 + E 1 1)) + Real.sin Φ * (E 0 1 - E 1 0) := by
    rw [hM_eq]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, rotMat, Matrix.mul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.add_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    ring
  have hdetE_le : |E 0 0 + E 1 1| ≤ ε ^ 2 / 2 := by
    rw [htrE, abs_neg, abs_le]
    dsimp only [frobSq] at hE_frob
    constructor
    · nlinarith [sq_nonneg (E 0 0 + E 1 1), sq_nonneg (E 0 1 - E 1 0)]
    · nlinarith [sq_nonneg (E 0 0 - E 1 1), sq_nonneg (E 0 1 + E 1 0)]
  have hskew_sq : (E 0 1 - E 1 0) ^ 2 ≤ 2 * ε ^ 2 := by
    dsimp only [frobSq] at hE_frob
    nlinarith [sq_nonneg (E 0 0), sq_nonneg (E 1 1), sq_nonneg (E 0 1 + E 1 0)]
  constructor
  · -- `|M.trace|^2 ≤ (2 + |E 0 0 + E 1 1|)^2 + (E 0 1 - E 1 0)^2 ≤ (2 + ε^2)^2`!
    have hcs : M.trace ^ 2 ≤ (2 + (E 0 0 + E 1 1)) ^ 2 + (E 0 1 - E 1 0) ^ 2 := by
      rw [htrM]
      have hc := Real.cos_sq_add_sin_sq Φ
      nlinarith [sq_nonneg (Real.sin Φ * (2 + (E 0 0 + E 1 1)) - Real.cos Φ * (E 0 1 - E 1 0))]
    have hsq_le : M.trace ^ 2 ≤ (2 + ε ^ 2) ^ 2 := by
      have h1 := (abs_le.mp hdetE_le).1
      have h2 := (abs_le.mp hdetE_le).2
      nlinarith [sq_nonneg (E 0 0 + E 1 1), sq_nonneg ε]
    have habs : |M.trace| ≤ 2 + ε ^ 2 := by
      nlinarith [sq_abs M.trace, abs_nonneg M.trace]
    exact habs
  · -- `|M.trace - 2 cos Φ| ≤ |E 0 0 + E 1 1| + |E 0 1 - E 1 0| ≤ ε^2 / 2 + 2 ε ≤ 2 ε + ε^2`!
    have hskew_abs : |E 0 1 - E 1 0| ≤ 2 * ε := by
      nlinarith [sq_abs (E 0 1 - E 1 0), abs_nonneg (E 0 1 - E 1 0)]
    have hsub : M.trace - 2 * Real.cos Φ =
        Real.cos Φ * (E 0 0 + E 1 1) + Real.sin Φ * (E 0 1 - E 1 0) := by
      rw [htrM]; ring
    rw [hsub]
    calc |Real.cos Φ * (E 0 0 + E 1 1) + Real.sin Φ * (E 0 1 - E 1 0)|
        ≤ |Real.cos Φ * (E 0 0 + E 1 1)| + |Real.sin Φ * (E 0 1 - E 1 0)| := abs_add_le _ _
      _ = |Real.cos Φ| * |E 0 0 + E 1 1| + |Real.sin Φ| * |E 0 1 - E 1 0| := by
          rw [abs_mul, abs_mul]
      _ ≤ 1 * (ε ^ 2 / 2) + 1 * (2 * ε) :=
          add_le_add
            (mul_le_mul (Real.abs_cos_le_one Φ) hdetE_le (abs_nonneg _) zero_le_one)
            (mul_le_mul (Real.abs_sin_le_one Φ) hskew_abs (abs_nonneg _) zero_le_one)
      _ ≤ 2 * ε + ε ^ 2 := by nlinarith [sq_nonneg ε]

private theorem hasDerivAt_finset_prod_sub {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (r : ι → ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => ∏ j ∈ s, (t - r j))
      (∑ j ∈ s, ∏ k ∈ s.erase j, (x - r k)) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | @insert a s ha ih =>
    have hfun : (fun t : ℝ => ∏ j ∈ insert a s, (t - r j)) =
        fun t : ℝ => (t - r a) * ∏ j ∈ s, (t - r j) := by
      funext t; exact Finset.prod_insert ha
    rw [hfun]
    have hmul : HasDerivAt (fun t : ℝ => (t - r a) * ∏ j ∈ s, (t - r j))
        (1 * (∏ j ∈ s, (x - r j)) + (x - r a) * ∑ j ∈ s, ∏ k ∈ s.erase j, (x - r k)) x :=
      ((hasDerivAt_id x).sub_const (r a)).mul ih
    refine hmul.congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hja : a ≠ j := fun h => ha (h ▸ hj)
    rw [Finset.erase_insert_of_ne hja,
      Finset.prod_insert (by intro h'; exact ha (Finset.mem_of_mem_erase h'))]

/-- **3-Line Log-Derivative Identity for Real-Rooted Polynomials:**
if `f(x) = ∏ j : Fin q, (x - r j)` (`q ≥ 1`) has `f x₀ ≠ 0` and `deriv f x₀ = 0`, then
`deriv (deriv f) x₀ / f x₀ < 0`! -/
private theorem deriv_deriv_div_neg_of_prod_linear {q : ℕ} (hq : 1 ≤ q) (r : Fin q → ℝ)
    {x₀ : ℝ} (hfx : (∏ j : Fin q, (x₀ - r j)) ≠ 0)
    (hdf : deriv (fun x : ℝ => ∏ j : Fin q, (x - r j)) x₀ = 0) :
    deriv (deriv (fun x : ℝ => ∏ j : Fin q, (x - r j))) x₀ / (∏ j : Fin q, (x₀ - r j)) < 0 := by
  let f : ℝ → ℝ := fun x => ∏ j : Fin q, (x - r j)
  have hne : ∀ j : Fin q, x₀ - r j ≠ 0 := fun j h0 =>
    hfx (Finset.prod_eq_zero (Finset.mem_univ j) h0)
  have hf_diff : Differentiable ℝ f := fun x =>
    (hasDerivAt_finset_prod_sub Finset.univ r x).differentiableAt
  have hf_logderiv : ∀ x : ℝ, (∀ j : Fin q, x - r j ≠ 0) →
      deriv f x / f x = ∑ j : Fin q, (x - r j)⁻¹ := by
    intro x hxj
    have hd := hasDerivAt_finset_prod_sub Finset.univ r x
    rw [hd.deriv]
    have hfx' : f x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hxj j
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsplit : f x = (x - r j) * ∏ k ∈ Finset.univ.erase j, (x - r k) :=
      (Finset.mul_prod_erase Finset.univ (fun k => x - r k) (Finset.mem_univ j)).symm
    rw [hsplit]
    have hprod_ne : (∏ k ∈ Finset.univ.erase j, (x - r k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => hxj k
    field_simp [hxj j, hprod_ne]
  have hopen : IsOpen {x : ℝ | ∀ j : Fin q, x - r j ≠ 0} := by
    have heq : {x : ℝ | ∀ j : Fin q, x - r j ≠ 0} = ⋂ j : Fin q, {x : ℝ | x - r j ≠ 0} := by
      ext x; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_ne_fun (continuous_id.sub continuous_const) continuous_const
  have hev : (fun x => deriv f x / f x) =ᶠ[𝓝 x₀] fun x => ∑ j : Fin q, (x - r j)⁻¹ := by
    filter_upwards [hopen.mem_nhds hne] with x hx
    exact hf_logderiv x hx
  have hderiv_rhs : HasDerivAt (fun x : ℝ => ∑ j : Fin q, (x - r j)⁻¹)
      (∑ j : Fin q, -((x₀ - r j) ^ 2)⁻¹) x₀ := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have h1 := ((hasDerivAt_id x₀).sub_const (r j)).fun_inv (hne j)
    simpa [neg_div, one_div] using h1
  have hdf_diff : DifferentiableAt ℝ (deriv f) x₀ := by
    have hmul : (fun x => (deriv f x / f x) * f x) =ᶠ[𝓝 x₀] deriv f := by
      filter_upwards [hopen.mem_nhds hne] with x hx
      have hfx' : f x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hx j
      exact div_mul_cancel₀ _ hfx'
    have hq_diff : DifferentiableAt ℝ (fun x => deriv f x / f x) x₀ :=
      hderiv_rhs.differentiableAt.congr_of_eventuallyEq hev
    exact (hq_diff.mul (hf_diff x₀)).congr_of_eventuallyEq hmul.symm
  have hderiv_lhs : HasDerivAt (fun x : ℝ => deriv f x / f x)
      (deriv (deriv f) x₀ / f x₀) x₀ := by
    have hq := hdf_diff.hasDerivAt.div (hf_diff x₀).hasDerivAt hfx
    convert hq using 1
    rw [hdf, zero_mul, sub_zero]
    field_simp [hfx]
  have heq_d : deriv (deriv f) x₀ / f x₀ = ∑ j : Fin q, -((x₀ - r j) ^ 2)⁻¹ :=
    (hderiv_lhs.congr_of_eventuallyEq hev.symm).unique hderiv_rhs
  rw [heq_d]
  have hj0 : Fin q := ⟨0, hq⟩
  have hpos_sum : 0 < ∑ j : Fin q, ((x₀ - r j) ^ 2)⁻¹ :=
    Finset.sum_pos' (fun j _ => by positivity)
      ⟨hj0, Finset.mem_univ hj0, inv_pos.mpr (sq_pos_of_ne_zero (hne hj0))⟩
  rw [Finset.sum_neg_distrib]
  linarith

/-- **Contradiction for a critical point strictly between two real-rooted shifts:**
if `Q(x) = ∏ j, (x - μ j)` and `Q(x) + 2 = ∏ j, (x - ν j)` (`q ≥ 1`), then `Q` has NO critical
point `r_*` with `-2 < Q r_* < 0`! -/
private theorem not_exists_crit_between_splits {q : ℕ} (hq : 1 ≤ q) (μ ν : Fin q → ℝ)
    (hshift : ∀ x : ℝ, (∏ j : Fin q, (x - μ j)) + 2 = ∏ j : Fin q, (x - ν j))
    {r_star : ℝ} (hcrit : deriv (fun x : ℝ => ∏ j : Fin q, (x - μ j)) r_star = 0)
    (hlo : -2 < ∏ j : Fin q, (r_star - μ j)) (hhi : ∏ j : Fin q, (r_star - μ j) < 0) : False := by
  let Q : ℝ → ℝ := fun x => ∏ j : Fin q, (x - μ j)
  have h1 := deriv_deriv_div_neg_of_prod_linear hq μ hhi.ne hcrit
  have hQ2_pos : 0 < ∏ j : Fin q, (r_star - ν j) := by rw [← hshift]; linarith
  have hderiv_eq : deriv (fun x : ℝ => ∏ j : Fin q, (x - ν j)) = deriv Q := by
    funext x
    have hrew : (fun t : ℝ => ∏ j : Fin q, (t - ν j)) = fun t => Q t + 2 :=
      funext fun t => (hshift t).symm
    rw [hrew, deriv_add_const]
  have hcrit2 : deriv (fun x : ℝ => ∏ j : Fin q, (x - ν j)) r_star = 0 := by
    rw [hderiv_eq]; exact hcrit
  have h2 := deriv_deriv_div_neg_of_prod_linear hq ν hQ2_pos.ne' hcrit2
  rw [hderiv_eq] at h2
  have hdd_pos : 0 < deriv (deriv Q) r_star := by
    have := (div_neg_iff.mp h1).resolve_right fun h => not_lt.mpr hhi.le h.2
    exact this.1
  have hdd_neg : deriv (deriv Q) r_star < 0 := by
    have := (div_neg_iff.mp h2).resolve_left fun h => not_lt.mpr hQ2_pos.le h.2
    exact this.1
  linarith

private theorem det_sub_eq_prod_eigenvalues₀ {q : ℕ} {A : Matrix (Fin q) (Fin q) ℂ}
    (hA : A.IsHermitian) (E : ℝ) :
    ((E : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - A).det =
      ∏ j : Fin (Fintype.card (Fin q)), ((E : ℂ) - (hA.eigenvalues₀ j : ℂ)) := by
  set U : Matrix (Fin q) (Fin q) ℂ := (hA.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℂ)
  set D : Matrix (Fin q) (Fin q) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  have hU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.prop
  have hspec : A = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hsub : (E : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - A =
      U * ((E : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - D) * star U := by
    rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU, hspec]
  rw [hsub, Matrix.det_mul, Matrix.det_mul, mul_comm U.det, mul_assoc, ← Matrix.det_mul, hU,
    Matrix.det_one, mul_one]
  have hdiag : (E : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - D =
      Matrix.diagonal (fun k : Fin q => (E : ℂ) - (hA.eigenvalues k : ℂ)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      smul_eq_mul, D, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    split_ifs <;> simp
  rw [hdiag, Matrix.det_diagonal]
  let e : Fin (Fintype.card (Fin q)) ≃ Fin q :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin q)))
  rw [← e.prod_comp]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Matrix.IsHermitian.eigenvalues, e]

/-- `chambersQReal q p coupling E + 2` splits completely over `ℝ` into the eigenvalues of
`floquetMatrix q p coupling (1 / (4 * q)) (1 / (2 * q))`! -/
private theorem chambersQReal_add_two_eq_prod {q p : ℕ} [NeZero q] (hpq : p.Coprime q)
    (coupling E : ℝ) :
    chambersQReal q p coupling E + 2 =
      ∏ j : Fin (Fintype.card (Fin q)),
        (E - (isHermitian_floquetMatrix q p coupling
          (1 / (4 * (q : ℝ))) (1 / (2 * (q : ℝ)))).eigenvalues₀ j) := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hcos1 : Real.cos (2 * Real.pi * (q : ℝ) * (1 / (4 * (q : ℝ)))) = 0 := by
    have harg : 2 * Real.pi * (q : ℝ) * (1 / (4 * (q : ℝ))) = Real.pi / 2 := by
      field_simp [hqR]; ring
    rw [harg, Real.cos_pi_div_two]
  have hcos2 : Real.cos (2 * Real.pi * (q : ℝ) * (1 / (2 * (q : ℝ)))) = -1 := by
    have harg : 2 * Real.pi * (q : ℝ) * (1 / (2 * (q : ℝ))) = Real.pi := by
      field_simp [hqR]
    rw [harg, Real.cos_pi]
  have hch := chambers_formula q p hpq coupling (1 / (4 * (q : ℝ))) (1 / (2 * (q : ℝ))) (E : ℂ)
  rw [chambersQ_ofReal_eq_chambersQReal hpq, hcos1, hcos2,
    det_sub_eq_prod_eigenvalues₀ (isHermitian_floquetMatrix q p coupling _ _) E] at hch
  have hC : ((chambersQReal q p coupling E + 2 : ℝ) : ℂ) =
      ((∏ j : Fin (Fintype.card (Fin q)),
        (E - (isHermitian_floquetMatrix q p coupling
          (1 / (4 * (q : ℝ))) (1 / (2 * (q : ℝ)))).eigenvalues₀ j) : ℝ) : ℂ) := by
    push_cast at hch ⊢; linear_combination -hch
  exact_mod_cast hC

private theorem strip_periodic_add_int {α : Type*} {δ : ℝ} {f : ℂ → α}
    (hper : ∀ w : ℂ, |w.im| < δ → f (w + 1) = f w) :
    ∀ (k : ℤ) (u : ℂ), |u.im| < δ → f (u + (k : ℂ)) = f u := by
  intro k u hu
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have harg : u + ((n + 1 : ℤ) : ℂ) = (u + ((n : ℤ) : ℂ)) + 1 := by push_cast; ring
    have him : |(u + ((n : ℤ) : ℂ)).im| < δ := by simpa using hu
    rw [harg, hper _ him, ih]
  | pred n ih =>
    have harg : (u + (((-n - 1 : ℤ) : ℂ))) + 1 = u + ((-n : ℤ) : ℂ) := by push_cast; ring
    have him : |(u + (((-n - 1 : ℤ) : ℂ))).im| < δ := by simpa using hu
    rw [← hper _ him, harg, ih]

private theorem frobSq_add_sqrt_le (X Y : Matrix (Fin 2) (Fin 2) ℝ) :
    Real.sqrt (frobSq (X + Y)) ≤ Real.sqrt (frobSq X) + Real.sqrt (frobSq Y) := by
  have h1 : frobSq (X + Y) ≤ (Real.sqrt (frobSq X) + Real.sqrt (frobSq Y)) ^ 2 := by
    rw [add_sq, Real.sq_sqrt (frobSq_nonneg X), Real.sq_sqrt (frobSq_nonneg Y)]
    have hcs : X 0 0 * Y 0 0 + X 0 1 * Y 0 1 + X 1 0 * Y 1 0 + X 1 1 * Y 1 1 ≤
        Real.sqrt (frobSq X) * Real.sqrt (frobSq Y) := by
      have hid : frobSq X * frobSq Y -
          (X 0 0 * Y 0 0 + X 0 1 * Y 0 1 + X 1 0 * Y 1 0 + X 1 1 * Y 1 1) ^ 2 =
          (X 0 0 * Y 0 1 - X 0 1 * Y 0 0) ^ 2 + (X 0 0 * Y 1 0 - X 1 0 * Y 0 0) ^ 2 +
          (X 0 0 * Y 1 1 - X 1 1 * Y 0 0) ^ 2 + (X 0 1 * Y 1 0 - X 1 0 * Y 0 1) ^ 2 +
          (X 0 1 * Y 1 1 - X 1 1 * Y 0 1) ^ 2 + (X 1 0 * Y 1 1 - X 1 1 * Y 1 0) ^ 2 := by
        dsimp only [frobSq]; ring
      have hsq_cs : (X 0 0 * Y 0 0 + X 0 1 * Y 0 1 + X 1 0 * Y 1 0 + X 1 1 * Y 1 1) ^ 2 ≤
          frobSq X * frobSq Y := by
        linarith [sq_nonneg (X 0 0 * Y 0 1 - X 0 1 * Y 0 0),
          sq_nonneg (X 0 0 * Y 1 0 - X 1 0 * Y 0 0),
          sq_nonneg (X 0 0 * Y 1 1 - X 1 1 * Y 0 0),
          sq_nonneg (X 0 1 * Y 1 0 - X 1 0 * Y 0 1),
          sq_nonneg (X 0 1 * Y 1 1 - X 1 1 * Y 0 1),
          sq_nonneg (X 1 0 * Y 1 1 - X 1 1 * Y 1 0)]
      have h2 := Real.sqrt_le_sqrt hsq_cs
      rw [Real.sqrt_mul (frobSq_nonneg X)] at h2
      exact (le_abs_self _).trans (by rwa [Real.sqrt_sq_eq_abs] at h2)
    dsimp only [frobSq] at hcs ⊢; simp only [Matrix.add_apply]; linarith
  calc Real.sqrt (frobSq (X + Y))
      ≤ Real.sqrt ((Real.sqrt (frobSq X) + Real.sqrt (frobSq Y)) ^ 2) := Real.sqrt_le_sqrt h1
    _ = Real.sqrt (frobSq X) + Real.sqrt (frobSq Y) := Real.sqrt_sq (by positivity)

/-- Step-A cocycle perturbation helper: given an analytic conjugacy `(C_E, ψ_E)` at irrational
frequency `α'` with uniform bound `M_C` and Lipschitz constant `M_C / η`, the rational `q`-step
cocycle at `ω = p / q` satisfies both `|tr| ≤ 2 + ε_q^2` and `|tr - 2 cos Φ| ≤ 2 ε_q + ε_q^2`. -/
private theorem tr_close_of_approx_rot_conjugacy {α' coupling E δ η M_C ε_q : ℝ}
    {p q : ℕ} (hq1 : 1 ≤ q) (hδ : 0 < δ) (hη : 0 < η) (_hMC : 0 ≤ M_C)
    (hεq_pos : 0 < ε_q) (hεq_lt : ε_q < 1 / 4)
    {CE : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {ψE : ℂ → ℂ}
    (hC_per : ∀ w : ℂ, |w.im| < δ → CE (w + 1) = CE w)
    (hC_det : ∀ w : ℂ, |w.im| < δ → (CE w).det = 1)
    (hC_real : ∀ (x : ℝ) (i j : Fin 2), (CE (x : ℂ) i j).im = 0)
    (hC_conj : ∀ x : ℝ,
      let CR : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => (CE (t : ℂ)).map Complex.re
      CR (x + α') * almostMathieuTransferMatrix α' coupling x E 1 * (CR x)⁻¹ =
        rotMat (ψE (x : ℂ)).re)
    (hC_bd : ∀ (x : ℝ) (i j : Fin 2), ‖CE (x : ℂ) i j‖ ≤ M_C)
    (hC_lip : ∀ (x₁ x₂ : ℝ) (i j : Fin 2),
      |(CE (x₁ : ℂ) i j).re - (CE (x₂ : ℂ) i j).re| ≤ (M_C / η) * |x₁ - x₂|)
    (hstep_bd : (q : ℝ) * ((4 * M_C ^ 2 / η) * |α' - (p : ℝ) / (q : ℝ)|) ≤ ε_q / 2)
    (x₀ : ℝ) :
    let ω : ℝ := (p : ℝ) / (q : ℝ)
    let Φ : ℝ := ∑ k ∈ Finset.range q, (ψE (((x₀ + (k : ℝ) * ω - α' : ℝ) : ℂ))).re
    |(almostMathieuCocycle ω coupling x₀ E q).trace| ≤ 2 + ε_q ^ 2 ∧
    |(almostMathieuCocycle ω coupling x₀ E q).trace - 2 * Real.cos Φ| ≤ 2 * ε_q + ε_q ^ 2 := by
  set ω : ℝ := (p : ℝ) / (q : ℝ)
  set Φ : ℝ := ∑ k ∈ Finset.range q, (ψE (((x₀ + (k : ℝ) * ω - α' : ℝ) : ℂ))).re
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  let CR : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => (CE (t : ℂ)).map Complex.re
  let D : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => CR (t - α')
  have hCR_det : ∀ t : ℝ, (CR t).det = 1 := fun t => by
    have h1 := (Complex.ofRealHom.map_det (CR t)).symm
    change ((CR t).map Complex.ofReal).det = ((CR t).det : ℂ) at h1
    have h2 : (CR t).map Complex.ofReal = CE (t : ℂ) := by
      ext i j; apply Complex.ext <;> simp [CR, hC_real t i j]
    rw [h2, hC_det (t : ℂ) (by simp [hδ])] at h1; exact_mod_cast h1.symm
  have hD_det : ∀ t : ℝ, (D t).det = 1 := fun t => hCR_det (t - α')
  have hD_per_int : ∀ (k : ℕ) (t : ℝ), D (t + (k : ℝ)) = D t := by
    intro k t
    induction k with
    | zero => simp
    | succ n ih =>
      push_cast
      have h1 : t + ((n : ℝ) + 1) - α' = (t + (n : ℝ) - α') + 1 := by ring
      have h2 : CE (((t + (n : ℝ) - α' + 1 : ℝ) : ℂ)) = CE ((t + (n : ℝ) - α' : ℝ) : ℂ) := by
        simpa [Complex.ofReal_add] using hC_per ((t + (n : ℝ) - α' : ℝ) : ℂ) (by simp [hδ])
      have h3 : D (t + ((n : ℝ) + 1)) = D (t + (n : ℝ)) := by
        dsimp only [D, CR]; rw [h1, h2]
      exact h3.trans ih
  set K_P : ℝ := 4 * M_C ^ 2 / η
  set η_step : ℝ := K_P * |α' - ω|
  have hη_step_nn : 0 ≤ η_step := by positivity
  have hP_bd : ∀ y : ℝ, frobSq (D (y + ω) * (D (y + α'))⁻¹ - 1) ≤ η_step ^ 2 := by
    intro y
    have hinvR : (D (y + α'))⁻¹ = Matrix.adjugate (D (y + α')) := by
      rw [Matrix.inv_def, hD_det, Ring.inverse_one, one_smul]
    have hdiff_eq : D (y + ω) * (D (y + α'))⁻¹ - 1 =
        (D (y + ω) - D (y + α')) * (D (y + α'))⁻¹ := by
      rw [Matrix.sub_mul, Matrix.mul_nonsing_inv _ (by rw [hD_det]; exact isUnit_one)]
    rw [hdiff_eq]
    have hA_bd : frobSq (D (y + ω) - D (y + α')) ≤ 4 * (M_C / η * |α' - ω|) ^ 2 := by
      dsimp only [frobSq]
      have hij : ∀ i j, |(D (y + ω) - D (y + α')) i j| ≤ M_C / η * |α' - ω| := fun i j => by
        dsimp only [D, CR]
        have h1 := hC_lip (y + ω - α') (y + α' - α') i j
        have h2 : |(y + ω - α') - (y + α' - α')| = |α' - ω| := by
          rw [show (y + ω - α') - (y + α' - α') = -(α' - ω) by ring, abs_neg]
        rw [h2] at h1; exact h1
      have hsq : ∀ i j,
          (D (y + ω) - D (y + α')) i j ^ 2 ≤ (M_C / η * |α' - ω|) ^ 2 := fun i j => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hij i j) 2
      linarith [hsq 0 0, hsq 0 1, hsq 1 0, hsq 1 1]
    have hB_bd : frobSq (D (y + α'))⁻¹ ≤ 4 * M_C ^ 2 := by
      rw [hinvR]
      have hcr : ∀ i j, |CR (y + α' - α') i j| ≤ M_C := fun i j =>
        (Complex.abs_re_le_norm _).trans (hC_bd _ i j)
      have hsq : ∀ i j, CR (y + α' - α') i j ^ 2 ≤ M_C ^ 2 := fun i j => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcr i j) 2
      dsimp only [frobSq, D]
      simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, neg_sq]
      linarith [hsq 0 0, hsq 0 1, hsq 1 0, hsq 1 1]
    calc frobSq ((D (y + ω) - D (y + α')) * (D (y + α'))⁻¹)
        ≤ frobSq (D (y + ω) - D (y + α')) * frobSq (D (y + α'))⁻¹ := frobSq_mul_le _ _
      _ ≤ (4 * (M_C / η * |α' - ω|) ^ 2) * (4 * M_C ^ 2) :=
          mul_le_mul hA_bd hB_bd (frobSq_nonneg _) (by positivity)
      _ = η_step ^ 2 := by dsimp only [η_step, K_P]; ring
  let Mn : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun n =>
    D (x₀ + (n : ℝ) * ω) * almostMathieuCocycle ω coupling x₀ E n * (D x₀)⁻¹
  let Φn : ℕ → ℝ := fun n =>
    ∑ k ∈ Finset.range n, (ψE (((x₀ + (k : ℝ) * ω - α' : ℝ) : ℂ))).re
  have hrot_mul : ∀ φ₁ φ₂ : ℝ, rotMat φ₁ * rotMat φ₂ = rotMat (φ₁ + φ₂) := fun φ₁ φ₂ => by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotMat, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring
  have hind : ∀ n : ℕ, Real.sqrt (frobSq (Mn n - rotMat (Φn n))) ≤ (1 + η_step) ^ n - 1 := by
    intro n
    induction n with
    | zero =>
      have hM0 : Mn 0 = 1 := by
        dsimp only [Mn]; simp only [Nat.cast_zero, zero_mul, add_zero, almostMathieuCocycle_zero,
          Matrix.mul_one]
        exact Matrix.mul_nonsing_inv _ (by rw [hD_det]; exact isUnit_one)
      have hR0 : rotMat (Φn 0) = 1 := by
        dsimp only [Φn]; simp only [Finset.range_zero, Finset.sum_empty]
        ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat]
      rw [hM0, hR0, sub_self]
      simp [frobSq]
    | succ k ih =>
      set y : ℝ := x₀ + (k : ℝ) * ω
      set Δ : Matrix (Fin 2) (Fin 2) ℝ := D (y + ω) * (D (y + α'))⁻¹ - 1
      set Rk : Matrix (Fin 2) (Fin 2) ℝ := rotMat (ψE ((y - α' : ℝ) : ℂ)).re
      have hA_eq : almostMathieuTransferMatrix ω coupling x₀ E k =
          almostMathieuTransferMatrix α' coupling (y - α') E 1 := by
        have hpot : almostMathieuPotential ω coupling x₀ k =
            almostMathieuPotential α' coupling (y - α') 1 := by
          simp only [almostMathieuPotential, Int.cast_natCast, Int.cast_one]
          congr 2; dsimp only [y]; ring
        simp only [almostMathieuTransferMatrix, hpot]
      have hstep_M : Mn (k + 1) = (1 + Δ) * Rk * Mn k := by
        dsimp only [Mn, Δ, Rk]
        have harg : x₀ + ((k + 1 : ℕ) : ℝ) * ω = y + ω := by dsimp only [y]; push_cast; ring
        rw [harg, almostMathieuCocycle_succ, hA_eq, add_sub_cancel]
        have hconj_y : D (y + α') * almostMathieuTransferMatrix α' coupling (y - α') E 1 *
            (D y)⁻¹ = rotMat (ψE ((y - α' : ℝ) : ℂ)).re := by
          dsimp only [D]
          rw [show y + α' - α' = (y - α') + α' by ring]
          exact hC_conj (y - α')
        have hDinv_y : (D y)⁻¹ * D y = 1 :=
          Matrix.nonsing_inv_mul _ (by rw [hD_det]; exact isUnit_one)
        have hDinv_ya : (D (y + α'))⁻¹ * D (y + α') = 1 :=
          Matrix.nonsing_inv_mul _ (by rw [hD_det]; exact isUnit_one)
        calc D (y + ω) *
              (almostMathieuTransferMatrix α' coupling (y - α') E 1 *
                almostMathieuCocycle ω coupling x₀ E k) * (D x₀)⁻¹
            = D (y + ω) * ((D (y + α'))⁻¹ * D (y + α')) *
                almostMathieuTransferMatrix α' coupling (y - α') E 1 *
                ((D y)⁻¹ * D y) * almostMathieuCocycle ω coupling x₀ E k * (D x₀)⁻¹ := by
              rw [hDinv_ya, hDinv_y]; simp only [Matrix.mul_one, Matrix.mul_assoc]
          _ = D (y + ω) * (D (y + α'))⁻¹ *
                (D (y + α') * almostMathieuTransferMatrix α' coupling (y - α') E 1 * (D y)⁻¹) *
                (D y * almostMathieuCocycle ω coupling x₀ E k * (D x₀)⁻¹) := by
              simp only [Matrix.mul_assoc]
          _ = D (y + ω) * (D (y + α'))⁻¹ * rotMat (ψE ((y - α' : ℝ) : ℂ)).re *
                (D y * almostMathieuCocycle ω coupling x₀ E k * (D x₀)⁻¹) := by rw [hconj_y]
      have hstep_R : rotMat (Φn (k + 1)) = Rk * rotMat (Φn k) := by
        dsimp only [Φn, Rk, y]
        rw [Finset.sum_range_succ, add_comm, hrot_mul]
      have hdiff_split : Mn (k + 1) - rotMat (Φn (k + 1)) =
          Rk * (Mn k - rotMat (Φn k)) +
            Δ * (Rk * (Mn k - rotMat (Φn k))) +
            Δ * (Rk * rotMat (Φn k)) := by
        rw [hstep_M, hstep_R]
        simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]
        abel
      have hΔ_bd : Real.sqrt (frobSq Δ) ≤ η_step := by
        calc Real.sqrt (frobSq Δ) ≤ Real.sqrt (η_step ^ 2) := Real.sqrt_le_sqrt (hP_bd y)
          _ = η_step := Real.sqrt_sq hη_step_nn
      have ht1 : Real.sqrt (frobSq (Rk * (Mn k - rotMat (Φn k)))) =
          Real.sqrt (frobSq (Mn k - rotMat (Φn k))) := by
        dsimp only [Rk]; rw [frobSq_rotMat_mul]
      have ht2 : Real.sqrt (frobSq (Δ * (Rk * (Mn k - rotMat (Φn k))))) ≤
          η_step * Real.sqrt (frobSq (Mn k - rotMat (Φn k))) := by
        calc Real.sqrt (frobSq (Δ * (Rk * (Mn k - rotMat (Φn k)))))
            ≤ Real.sqrt (frobSq Δ * frobSq (Rk * (Mn k - rotMat (Φn k)))) :=
              Real.sqrt_le_sqrt (frobSq_mul_le _ _)
          _ = Real.sqrt (frobSq Δ) * Real.sqrt (frobSq (Mn k - rotMat (Φn k))) := by
              rw [Real.sqrt_mul (frobSq_nonneg Δ), ht1]
          _ ≤ η_step * Real.sqrt (frobSq (Mn k - rotMat (Φn k))) :=
              mul_le_mul_of_nonneg_right hΔ_bd (Real.sqrt_nonneg _)
      have ht3 : Real.sqrt (frobSq (Δ * (Rk * rotMat (Φn k)))) ≤ η_step := by
        dsimp only [Rk]
        rw [hrot_mul, frobSq_mul_rotMat]
        exact hΔ_bd
      rw [hdiff_split]
      calc Real.sqrt (frobSq (Rk * (Mn k - rotMat (Φn k)) +
              Δ * (Rk * (Mn k - rotMat (Φn k))) + Δ * (Rk * rotMat (Φn k))))
          ≤ Real.sqrt (frobSq (Rk * (Mn k - rotMat (Φn k)) +
              Δ * (Rk * (Mn k - rotMat (Φn k))))) +
            Real.sqrt (frobSq (Δ * (Rk * rotMat (Φn k)))) := frobSq_add_sqrt_le _ _
        _ ≤ Real.sqrt (frobSq (Rk * (Mn k - rotMat (Φn k)))) +
            Real.sqrt (frobSq (Δ * (Rk * (Mn k - rotMat (Φn k))))) +
            Real.sqrt (frobSq (Δ * (Rk * rotMat (Φn k)))) := by
              linarith [frobSq_add_sqrt_le (Rk * (Mn k - rotMat (Φn k)))
                (Δ * (Rk * (Mn k - rotMat (Φn k))))]
        _ ≤ (1 + η_step) * Real.sqrt (frobSq (Mn k - rotMat (Φn k))) + η_step := by
              rw [ht1]; linarith
        _ ≤ (1 + η_step) * ((1 + η_step) ^ k - 1) + η_step := by nlinarith [ih]
        _ = (1 + η_step) ^ (k + 1) - 1 := by ring
  have hpow_le : (1 + η_step) ^ q - 1 ≤ ε_q := by
    have h1 : (1 + η_step) ^ q ≤ Real.exp ((q : ℝ) * η_step) := by
      calc (1 + η_step) ^ q ≤ (Real.exp η_step) ^ q :=
            pow_le_pow_left₀ (by linarith) (by rw [add_comm]; exact Real.add_one_le_exp η_step) q
        _ = Real.exp ((q : ℝ) * η_step) := by rw [← Real.exp_nat_mul]
    have h2 : Real.exp ((q : ℝ) * η_step) ≤ 1 + 2 * ((q : ℝ) * η_step) := by
      have ht : (q : ℝ) * η_step ≤ 1 := by linarith
      have := Real.exp_bound (x := (q : ℝ) * η_step) (n := 2)
        (by rw [abs_of_nonneg (by positivity)]; exact ht) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, pow_zero, pow_one, div_one, Nat.cast_one, Nat.cast_mul,
        Nat.cast_ofNat] at this
      have habs := (abs_le.mp this).2
      rw [abs_of_nonneg (mul_nonneg hqR_pos.le hη_step_nn)] at habs
      norm_num at habs
      have hsq : ((q : ℝ) * η_step) ^ 2 ≤ (q : ℝ) * η_step := by
        nlinarith [mul_nonneg hqR_pos.le hη_step_nn]
      nlinarith [mul_nonneg hqR_pos.le hη_step_nn]
    linarith
  have hfrob_q : frobSq (Mn q - rotMat Φ) ≤ ε_q ^ 2 := by
    have h1 : Real.sqrt (frobSq (Mn q - rotMat Φ)) ≤ ε_q := (hind q).trans hpow_le
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (frobSq_nonneg _)] at h2
  have hMq_det : (Mn q).det = 1 := by
    dsimp only [Mn]
    have hqω : (q : ℝ) * ω = (p : ℝ) := by dsimp only [ω]; field_simp [hqR_pos.ne']
    rw [hqω, hD_per_int p x₀, Matrix.det_mul, Matrix.det_mul, hD_det x₀,
      Matrix.det_nonsing_inv, hD_det x₀, Ring.inverse_one, one_mul, mul_one,
      det_almostMathieuCocycle]
  have hMq_tr : (Mn q).trace = (almostMathieuCocycle ω coupling x₀ E q).trace := by
    dsimp only [Mn]
    have hqω : (q : ℝ) * ω = (p : ℝ) := by dsimp only [ω]; field_simp [hqR_pos.ne']
    rw [hqω, hD_per_int p x₀, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _
      (by rw [hD_det]; exact isUnit_one), Matrix.one_mul]
  dsimp only
  rw [← hMq_tr]
  exact sl2_trace_perturb_rotMat hMq_det hεq_pos.le hfrob_q

/-- Step-C Chambers oscillation contradiction: if `Φ` sweeps across `> 6π` on `[E₁, E₂]` while
`tr(A_{p/q, λ, E}^{(q)}(0))` tracks `2 cos(Φ E)` within `2 ε_q + ε_q^2` (`ε_q < 1/4`, `λ^q < 1/2`)
and `|chambersQReal| < 2` on `[E₁, E₂]`, then `chambersQReal` has an interior minimum in `(-2, 0)`,
contradicting real-rootedness of `chambersQReal + 2` and `chambersQReal`. -/
private theorem chambers_contradiction_of_phase_sweep (p q : ℕ) [NeZero q] (hq1 : 1 ≤ q)
    (hpq : Nat.Coprime p q) {coupling E₁ E₂ ε_q : ℝ} (hc0 : 0 < coupling)
    (hcp_half : coupling ^ q < 1 / 2) (hE12 : E₁ ≤ E₂)
    (hεq_pos : 0 < ε_q) (hεq_lt : ε_q < 1 / 4) (Φ : ℝ → ℝ)
    (hΦ_cont : ContinuousOn Φ (Set.Icc E₁ E₂)) (hΦ_sweep : 6 * Real.pi < Φ E₁ - Φ E₂)
    (htr0 : ∀ E ∈ Set.Icc E₁ E₂,
      |(almostMathieuCocycle ((p : ℝ) / (q : ℝ)) coupling 0 E q).trace - 2 * Real.cos (Φ E)| ≤
        2 * ε_q + ε_q ^ 2)
    (hQ_lt_two : ∀ E ∈ Set.Icc E₁ E₂, |chambersQReal q p coupling E| < 2) : False := by
  have hε2 : ε_q ^ 2 < 1 / 16 := by nlinarith only [hεq_pos, hεq_lt]
  have hcp_pos : 0 < coupling ^ q := pow_pos hc0 q
  set k₀ : ℤ := ⌈Φ E₂ / (2 * Real.pi)⌉ + 1
  have h2k_lo : Φ E₂ ≤ (2 * (k₀ : ℝ)) * Real.pi := by
    have h1 := Int.le_ceil (Φ E₂ / (2 * Real.pi))
    have h2 : Φ E₂ / (2 * Real.pi) ≤ (k₀ : ℝ) := by dsimp only [k₀]; push_cast; linarith
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp h2
    linarith
  have h2k2_hi : (2 * (k₀ : ℝ) + 2) * Real.pi ≤ Φ E₁ := by
    have h1 := Int.ceil_lt_add_one (Φ E₂ / (2 * Real.pi))
    have h2 : (k₀ : ℝ) < Φ E₂ / (2 * Real.pi) + 2 := by dsimp only [k₀]; push_cast; linarith
    have h3 : (2 * (k₀ : ℝ)) * Real.pi < Φ E₂ + 4 * Real.pi := by
      have hmul := mul_lt_mul_of_pos_right h2 (by positivity : (0 : ℝ) < 2 * Real.pi)
      have hrew : (Φ E₂ / (2 * Real.pi) + 2) * (2 * Real.pi) = Φ E₂ + 4 * Real.pi := by
        field_simp [Real.pi_ne_zero]; ring
      linarith
    linarith
  obtain ⟨E_a, hEa, hΦ_a⟩ := intermediate_value_Icc' hE12 hΦ_cont
    (show (2 * (k₀ : ℝ) + 2) * Real.pi ∈ Set.Icc (Φ E₂) (Φ E₁) from
      ⟨by linarith [Real.pi_pos], h2k2_hi⟩)
  obtain ⟨E_b', hEb', hΦ_b'⟩ := intermediate_value_Icc' hEa.2
    (hΦ_cont.mono fun x hx => ⟨hEa.1.trans hx.1, hx.2⟩)
    (show (2 * (k₀ : ℝ) + 1) * Real.pi ∈ Set.Icc (Φ E₂) (Φ E_a) from
      ⟨by linarith [Real.pi_pos], by rw [hΦ_a]; linarith [Real.pi_pos]⟩)
  obtain ⟨E_c', hEc', hΦ_c'⟩ := intermediate_value_Icc' hEb'.2
    (hΦ_cont.mono fun x hx => ⟨(hEa.1.trans hEb'.1).trans hx.1, hx.2⟩)
    (show (2 * (k₀ : ℝ)) * Real.pi ∈ Set.Icc (Φ E₂) (Φ E_b') from
      ⟨h2k_lo, by rw [hΦ_b']; linarith [Real.pi_pos]⟩)
  have hEb'_Icc : E_b' ∈ Set.Icc E₁ E₂ := ⟨hEa.1.trans hEb'.1, hEb'.2⟩
  have hEc'_Icc : E_c' ∈ Set.Icc E₁ E₂ := ⟨hEb'_Icc.1.trans hEc'.1, hEc'.2⟩
  have hQ_pos_a : 0 < chambersQReal q p coupling E_a := by
    have htr := htr0 E_a hEa
    rw [trace_almostMathieuCocycle_eq_chambersQReal q p hpq coupling 0 E_a,
      show Real.cos (2 * Real.pi * (q : ℝ) * 0) = 1 by simp, mul_one, hΦ_a,
      show (2 * (k₀ : ℝ) + 2) * Real.pi = ((k₀ + 1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_int_mul_two_pi, mul_one] at htr
    have h1 := (abs_le.mp htr).1
    linarith
  have hQ_neg_b : chambersQReal q p coupling E_b' < 0 := by
    have htr := htr0 E_b' hEb'_Icc
    rw [trace_almostMathieuCocycle_eq_chambersQReal q p hpq coupling 0 E_b',
      show Real.cos (2 * Real.pi * (q : ℝ) * 0) = 1 by simp, mul_one, hΦ_b',
      show (2 * (k₀ : ℝ) + 1) * Real.pi = Real.pi + (k₀ : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_pi, mul_neg_one] at htr
    have h1 := (abs_le.mp htr).2
    linarith
  have hQ_pos_c : 0 < chambersQReal q p coupling E_c' := by
    have htr := htr0 E_c' hEc'_Icc
    rw [trace_almostMathieuCocycle_eq_chambersQReal q p hpq coupling 0 E_c',
      show Real.cos (2 * Real.pi * (q : ℝ) * 0) = 1 by simp, mul_one, hΦ_c',
      show (2 * (k₀ : ℝ)) * Real.pi = (k₀ : ℝ) * (2 * Real.pi) by ring,
      Real.cos_int_mul_two_pi, mul_one] at htr
    have h1 := (abs_le.mp htr).1
    linarith
  obtain ⟨r_star, hr_mem, hr_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨E_b', hEb'.1, hEc'.1⟩
      (continuous_chambersQReal q p coupling).continuousOn
  have hr_neg : chambersQReal q p coupling r_star < 0 :=
    (hr_min ⟨hEb'.1, hEc'.1⟩).trans_lt hQ_neg_b
  have hr_ne_a : r_star ≠ E_a := fun h => by rw [h] at hr_neg; linarith
  have hr_ne_c : r_star ≠ E_c' := fun h => by rw [h] at hr_neg; linarith
  have hr_Ioo : r_star ∈ Set.Ioo E_a E_c' :=
    ⟨lt_of_le_of_ne hr_mem.1 hr_ne_a.symm, lt_of_le_of_ne hr_mem.2 hr_ne_c⟩
  have hcrit : deriv (chambersQReal q p coupling) r_star = 0 :=
    (hr_min.isLocalMin (Icc_mem_nhds hr_Ioo.1 hr_Ioo.2)).deriv_eq_zero
  have hr_Icc12 : r_star ∈ Set.Icc E₁ E₂ := ⟨hEa.1.trans hr_mem.1, hr_mem.2.trans hEc'.2⟩
  have hr_gt_neg2 : -2 < chambersQReal q p coupling r_star :=
    (abs_lt.mp (hQ_lt_two r_star hr_Icc12)).1
  exact not_exists_crit_between_splits (q := Fintype.card (Fin q))
    (by rw [Fintype.card_fin]; exact hq1)
    (isHermitian_floquetMatrix q p coupling (1 / (4 * (q : ℝ))) (1 / (4 * (q : ℝ)))).eigenvalues₀
    (isHermitian_floquetMatrix q p coupling (1 / (4 * (q : ℝ))) (1 / (2 * (q : ℝ)))).eigenvalues₀
    (fun x => chambersQReal_add_two_eq_prod hpq coupling x)
    hcrit hr_gt_neg2 hr_neg

/-- **Avila–Jitomirskaya (2009) §3 Subcritical Liouville Ten Martini (`0 < β < ∞`,
`e^{-2 β} < λ < 1`):** no nontrivial open interval `(a, b)` lies inside
`{E : ℝ | (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM α coupling θ)}`. -/
public theorem not_interval_subset_spectrum_of_pos_beta_subcrit {α coupling : ℝ}
    (hα : Irrational α) (hne : (expDiophantineSet α).Nonempty)
    (hβ_pos : 0 < diophantineBetaFinite α)
    (hc_lo : Real.exp (-2 * diophantineBetaFinite α) < coupling)
    (hc_hi : coupling < 1) (θ : ℝ) {a b : ℝ} (hab : a < b) :
    ¬ (Set.Ioo a b ⊆ {E : ℝ | (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM α coupling θ)}) := by
  -- Reduce to `α' := Int.fract α ∈ (0, 1)` so rational approximants have `p : ℕ`.
  set α' : ℝ := Int.fract α
  have hα'_eq : α = α' + (⌊α⌋ : ℝ) := by dsimp only [α']; rw [Int.fract]; ring
  have hα'_irr : Irrational α' := fun ⟨r, hr⟩ =>
    hα ⟨r + (⌊α⌋ : ℚ), by push_cast; linarith⟩
  have hα'_pos : 0 < α' := lt_of_le_of_ne (Int.fract_nonneg α) (fun h0 =>
    hα'_irr ⟨0, by simpa using h0⟩)
  have hβ_eq : diophantineBetaFinite α' = diophantineBetaFinite α := by
    rw [hα'_eq, diophantineBetaFinite_add_int]
  have hne' : (expDiophantineSet α').Nonempty := by
    rwa [hα'_eq, expDiophantineSet_add_int] at hne
  have hspec_eq : spectrum ℂ (almostMathieuCLM α coupling θ) =
      spectrum ℂ (almostMathieuCLM α' coupling θ) := by
    rw [hα'_eq, almostMathieuCLM_freq_add_int]
  rw [hspec_eq]
  intro hsub
  have hc0 : 0 < coupling := lt_trans (Real.exp_pos _) hc_lo
  have hL0 : ∀ E ∈ Set.Ioo a b, lyapunovExponent α' coupling E = 0 := by
    intro E hE
    rw [lyapunovExponent_eq_max_log_of_mem_spectrum hα'_irr coupling θ E (hsub hE),
      abs_of_pos hc0, max_eq_left (Real.log_nonpos hc0.le hc_hi.le)]
  set E₀ : ℝ := (a + b) / 2
  obtain ⟨r₀, δ, C_fam, ψ_fam, hr₀, hδ, hfam, hC_cont, hψ_cont, hanti, _⟩ :=
    aj09_theorem_3_2 α' coupling
      (by dsimp only [E₀]; linarith : a < E₀) (by dsimp only [E₀]; linarith : E₀ < b) hL0
  set E₁ : ℝ := E₀ - r₀ / 2
  set E₂ : ℝ := E₀ + r₀ / 2
  have hE_sub : ∀ E ∈ Set.Icc E₁ E₂, E ∈ Set.Ioo (E₀ - r₀) (E₀ + r₀) := fun E hE =>
    ⟨by dsimp only [E₁] at hE; linarith [hE.1], by dsimp only [E₂] at hE; linarith [hE.2]⟩
  -- Uniform bound `M_C` on `C_fam` over `[E₁, E₂] × ([0, 1] × [-δ/2, δ/2])`, hence uniform
  -- Lipschitz bound `L_C` on `x ↦ (C_fam E x).map re` and `x ↦ ((C_fam E x).map re)⁻¹`!
  set η : ℝ := δ / 2
  have hη : 0 < η := half_pos hδ
  have hK_cpt : IsCompact (Set.Icc E₁ E₂ ×ˢ (Set.Icc (-1 : ℝ) 2 ×ℂ Set.Icc (-η) η)) :=
    isCompact_Icc.prod (isCompact_Icc.reProdIm isCompact_Icc)
  have hK_sub : Set.Icc E₁ E₂ ×ˢ (Set.Icc (-1 : ℝ) 2 ×ℂ Set.Icc (-η) η) ⊆
      Set.Ioo (E₀ - r₀) (E₀ + r₀) ×ˢ {w : ℂ | |w.im| < δ} := fun p hp =>
    ⟨hE_sub p.1 hp.1, lt_of_le_of_lt (abs_le.mpr hp.2.2) (half_lt_self hδ)⟩
  have hMC_exists : ∃ M_C : ℝ, 1 ≤ M_C ∧ ∀ E ∈ Set.Icc E₁ E₂, ∀ w : ℂ, |w.im| ≤ η →
      ∀ i j, ‖C_fam E w i j‖ ≤ M_C := by
    have hbd_ij : ∀ i j, ∃ B : ℝ, ∀ p ∈ Set.Icc E₁ E₂ ×ˢ (Set.Icc (-1 : ℝ) 2 ×ℂ Set.Icc (-η) η),
        ‖C_fam p.1 p.2 i j‖ ≤ B := fun i j =>
      hK_cpt.exists_bound_of_continuousOn ((hC_cont i j).mono hK_sub)
    choose Bij hBij using hbd_ij
    set M_C : ℝ := max 1 (max (max (Bij 0 0) (Bij 0 1)) (max (Bij 1 0) (Bij 1 1)))
    refine ⟨M_C, le_max_left _ _, fun E hE w hw i j => ?_⟩
    set w' : ℂ := ((Int.fract w.re : ℝ) : ℂ) + (w.im : ℂ) * I
    have hw'_eq : C_fam E w = C_fam E w' := by
      have hw_rew : w = w' + ((⌊w.re⌋ : ℤ) : ℂ) := by
        apply Complex.ext
        · dsimp only [w']; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
            Complex.intCast_re]; rw [Int.fract]; ring
        · simp [w']
      rw [hw_rew, strip_periodic_add_int (hfam E (hE_sub E hE)).2.2.1 ⌊w.re⌋ w'
        (by simpa [w'] using lt_of_le_of_lt hw (half_lt_self hδ))]
    rw [hw'_eq]
    have hw'_mem : w' ∈ Set.Icc (-1 : ℝ) 2 ×ℂ Set.Icc (-η) η :=
      ⟨by
        have hre : w'.re = Int.fract w.re := by simp [w']
        change -1 ≤ w'.re ∧ w'.re ≤ 2; rw [hre]
        exact ⟨by linarith [Int.fract_nonneg w.re], by linarith [Int.fract_lt_one w.re]⟩,
       by
        have him : w'.im = w.im := by simp [w']
        change -η ≤ w'.im ∧ w'.im ≤ η; rw [him]; exact abs_le.mp hw⟩
    have h1 := hBij i j (E, w') ⟨hE, hw'_mem⟩
    fin_cases i <;> fin_cases j
    · exact h1.trans (le_max_of_le_right (le_max_of_le_left (le_max_left _ _)))
    · exact h1.trans (le_max_of_le_right (le_max_of_le_left (le_max_right _ _)))
    · exact h1.trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    · exact h1.trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  obtain ⟨M_C, hMC1, hMC⟩ := hMC_exists
  -- Cauchy derivative bound on `C_fam E w i j` for `w ∈ ℝ`: `‖deriv (C_fam E · i j) x‖ ≤ M_C / η`!
  have hC_lip : ∀ E ∈ Set.Icc E₁ E₂, ∀ x₁ x₂ : ℝ, ∀ i j,
      |(C_fam E (x₁ : ℂ) i j).re - (C_fam E (x₂ : ℂ) i j).re| ≤ (M_C / η) * |x₁ - x₂| := by
    intro E hE x₁ x₂ i j
    have hdiff := (hfam E (hE_sub E hE)).1 i j
    have hder_bd : ∀ t : ℝ, ‖deriv (fun w => C_fam E w i j) (t : ℂ)‖ ≤ M_C / η := by
      intro t
      have hcb_sub : Metric.closedBall (t : ℂ) η ⊆ {w : ℂ | |w.im| < δ} := fun u hu => by
        rw [Metric.mem_closedBall, dist_eq_norm] at hu
        have him : |u.im| ≤ η := by
          have := (Complex.abs_im_le_norm (u - (t : ℂ))).trans hu; simpa using this
        exact lt_of_le_of_lt him (half_lt_self hδ)
      have hcl : DiffContOnCl ℂ (fun w => C_fam E w i j) (Metric.ball (t : ℂ) η) :=
        ⟨hdiff.mono (Metric.ball_subset_closedBall.trans hcb_sub),
          by rw [closure_ball (t : ℂ) hη.ne']; exact hdiff.continuousOn.mono hcb_sub⟩
      have hsph : ∀ u ∈ Metric.sphere (t : ℂ) η, ‖C_fam E u i j‖ ≤ M_C := fun u hu => by
        have hle : ‖u - (t : ℂ)‖ ≤ η := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using Metric.sphere_subset_closedBall hu
        have him : |u.im| ≤ η := by
          have := (Complex.abs_im_le_norm (u - (t : ℂ))).trans hle; simpa using this
        exact hMC E hE u him i j
      exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hη hcl hsph
    let gR : ℝ → ℝ := fun t => (C_fam E (t : ℂ) i j).re
    have hgR_d : ∀ t : ℝ, HasDerivAt gR ((deriv (fun w => C_fam E w i j) (t : ℂ)).re) t :=
      fun t => by
      have hd := (hdiff.differentiableAt
        ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds
          (show |(t : ℂ).im| < δ by simp [hδ]))).hasDerivAt
      simpa [gR, Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd.comp_ofReal
    have hgR_bd : ∀ t : ℝ, ‖(deriv (fun w => C_fam E w i j) (t : ℂ)).re‖ ≤ M_C / η := fun t => by
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (hder_bd t)
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := gR) (f' := fun t => (deriv (fun w => C_fam E w i j) (t : ℂ)).re)
      (s := Set.univ) (x := x₂) (y := x₁) (C := M_C / η)
      (fun t _ => (hgR_d t).hasDerivWithinAt) (fun t _ => hgR_bd t) convex_univ trivial trivial
    simpa [gR, Real.norm_eq_abs] using hlip
  -- Uniform perturbation constant `K_P := 4 * M_C ^ 2 / η` for `frobSq (D(x+ω) D(x+α')⁻¹ - I)`:
  set K_P : ℝ := 4 * M_C ^ 2 / η
  have hKP_pos : 0 < K_P := by positivity
  -- Choose `β_eff` strictly between `-log(coupling) / 2` and `β`:
  set β : ℝ := diophantineBetaFinite α
  have hlog_lt : -Real.log coupling / 2 < β := by
    have h1 := Real.log_lt_log (Real.exp_pos _) hc_lo
    rw [Real.log_exp] at h1; linarith
  set c_app : ℝ := (β + max 0 (-Real.log coupling / 2)) / 2
  have hc_app_pos : 0 < c_app := by
    dsimp only [c_app]; linarith [le_max_left 0 (-Real.log coupling / 2)]
  have hc_app_lt_β : c_app < β := by
    dsimp only [c_app]; linarith [max_lt hβ_pos hlog_lt]
  have hgap_exp : 0 < 2 * c_app + Real.log coupling := by
    dsimp only [c_app]; linarith [le_max_right 0 (-Real.log coupling / 2)]
  -- Also compute uniform oscillation bound on `ψ_fam E` so `Φ_E(0)` sweeps ≥ 4π on `[E₁, E₂]`!
  set ρ : ℝ → ℝ := fun E => ∫ x in (0 : ℝ)..1, (ψ_fam E (x : ℂ)).re
  have hρ_lt : ρ E₂ < ρ E₁ := hanti
    (hE_sub E₁ (Set.left_mem_Icc.mpr (by dsimp only [E₁, E₂]; linarith)))
    (hE_sub E₂ (Set.right_mem_Icc.mpr (by dsimp only [E₁, E₂]; linarith)))
    (by dsimp only [E₁, E₂]; linarith)
  have hMψ_exists : ∃ M_ψ : ℝ, 0 ≤ M_ψ ∧ ∀ E ∈ Set.Icc E₁ E₂, ∀ x : ℝ,
      |(ψ_fam E (x : ℂ)).re| ≤ M_ψ := by
    obtain ⟨B, hB⟩ := hK_cpt.exists_bound_of_continuousOn (hψ_cont.mono hK_sub)
    refine ⟨max B 0, le_max_right _ _, fun E hE x => ?_⟩
    have hrew : (x : ℂ) = ((Int.fract x : ℝ) : ℂ) + ((⌊x⌋ : ℤ) : ℂ) := by
      rw [Int.fract]; push_cast; ring
    rw [hrew, strip_periodic_add_int (hfam E (hE_sub E hE)).2.2.2.1 ⌊x⌋ _ (by simp [hδ])]
    have hmem : ((Int.fract x : ℝ) : ℂ) ∈ Set.Icc (-1 : ℝ) 2 ×ℂ Set.Icc (-η) η :=
      ⟨by
        simp only [Set.mem_preimage, Complex.ofReal_re, Set.mem_Icc]
        exact ⟨by linarith [Int.fract_nonneg x], by linarith [Int.fract_lt_one x]⟩,
       by simp [hη.le]⟩
    exact ((Complex.abs_re_le_norm _).trans (hB (E, _) ⟨hE, hmem⟩)).trans (le_max_left _ _)
  obtain ⟨M_ψ, hMψ_nn, hMψ⟩ := hMψ_exists
  -- Uniform Lipschitz bound `L_ψ` on `x ↦ (ψ_fam E x).re` over `[E₁, E₂]` (Cauchy bound):
  have hψ_lip : ∃ L_ψ : ℝ, 0 ≤ L_ψ ∧ ∀ E ∈ Set.Icc E₁ E₂, ∀ x₁ x₂ : ℝ,
      |(ψ_fam E (x₁ : ℂ)).re - (ψ_fam E (x₂ : ℂ)).re| ≤ L_ψ * |x₁ - x₂| := by
    obtain ⟨B₀, hB₀⟩ := hK_cpt.exists_bound_of_continuousOn (hψ_cont.mono hK_sub)
    set B : ℝ := max B₀ 0
    refine ⟨B / η, by positivity, fun E hE x₁ x₂ => ?_⟩
    have hdiff := (hfam E (hE_sub E hE)).2.1
    have hder_bd : ∀ t : ℝ, ‖deriv (ψ_fam E) (t : ℂ)‖ ≤ B / η := by
      intro t
      have hcb_sub : Metric.closedBall (t : ℂ) η ⊆ {w : ℂ | |w.im| < δ} := fun u hu => by
        rw [Metric.mem_closedBall, dist_eq_norm] at hu
        have him : |u.im| ≤ η := by
          have := (Complex.abs_im_le_norm (u - (t : ℂ))).trans hu; simpa using this
        exact lt_of_le_of_lt him (half_lt_self hδ)
      have hcl : DiffContOnCl ℂ (ψ_fam E) (Metric.ball (t : ℂ) η) :=
        ⟨hdiff.mono (Metric.ball_subset_closedBall.trans hcb_sub),
          by rw [closure_ball (t : ℂ) hη.ne']; exact hdiff.continuousOn.mono hcb_sub⟩
      have hsph : ∀ u ∈ Metric.sphere (t : ℂ) η, ‖ψ_fam E u‖ ≤ B := fun u hu => by
        have hle : ‖u - (t : ℂ)‖ ≤ η := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using Metric.sphere_subset_closedBall hu
        have him : |u.im| ≤ η := by
          have := (Complex.abs_im_le_norm (u - (t : ℂ))).trans hle; simpa using this
        set u' : ℂ := ((Int.fract u.re : ℝ) : ℂ) + (u.im : ℂ) * I
        have hu_rew : u = u' + ((⌊u.re⌋ : ℤ) : ℂ) := by
          apply Complex.ext
          · dsimp only [u']; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
              Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
              Complex.intCast_re]; rw [Int.fract]; ring
          · simp [u']
        rw [hu_rew, strip_periodic_add_int (hfam E (hE_sub E hE)).2.2.2.1 ⌊u.re⌋ u'
          (by simpa [u'] using lt_of_le_of_lt him (half_lt_self hδ))]
        have hu'_mem : u' ∈ Set.Icc (-1 : ℝ) 2 ×ℂ Set.Icc (-η) η :=
          ⟨by
            have hre : u'.re = Int.fract u.re := by simp [u']
            change -1 ≤ u'.re ∧ u'.re ≤ 2; rw [hre]
            exact ⟨by linarith [Int.fract_nonneg u.re], by linarith [Int.fract_lt_one u.re]⟩,
           by
            have him' : u'.im = u.im := by simp [u']
            change -η ≤ u'.im ∧ u'.im ≤ η; rw [him']; exact abs_le.mp him⟩
        exact (hB₀ (E, u') ⟨hE, hu'_mem⟩).trans (le_max_left _ _)
      exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hη hcl hsph
    let gR : ℝ → ℝ := fun t => (ψ_fam E (t : ℂ)).re
    have hgR_d : ∀ t : ℝ, HasDerivAt gR ((deriv (ψ_fam E) (t : ℂ)).re) t := fun t => by
      have hd := (hdiff.differentiableAt
        ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds
          (show |(t : ℂ).im| < δ by simp [hδ]))).hasDerivAt
      simpa [gR, Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd.comp_ofReal
    have hgR_bd : ∀ t : ℝ, ‖(deriv (ψ_fam E) (t : ℂ)).re‖ ≤ B / η := fun t => by
      rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans (hder_bd t)
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := gR) (f' := fun t => (deriv (ψ_fam E) (t : ℂ)).re)
      (s := Set.univ) (x := x₂) (y := x₁) (C := B / η)
      (fun t _ => (hgR_d t).hasDerivWithinAt) (fun t _ => hgR_bd t) convex_univ trivial trivial
    simpa [gR, Real.norm_eq_abs] using hlip
  obtain ⟨L_ψ, hLψ_nn, hLψ⟩ := hψ_lip
  -- Pick `q` large enough so:
  -- (1) `exp(-c_app * q) < min α' (1 / (2 * K_P))` (`p ≥ 1` and `ε_q := 2 K_P e^{-c_app q} ≤ 1`),
  -- (2) `ε_q ^ 2 < 2 * coupling ^ q` (since `2 * c_app + log coupling > 0`!),
  -- (3) `ε_q < 1 / 4` (so `2 - 2 * ε_q - ε_q ^ 2 > 1 > 0`!),
  -- (4) `q * (ρ E₁ - ρ E₂) > 6 * Real.pi + 2 * L_ψ` (ensures `Φ_E(0)` sweeps ≥ `4 π`!).
  have hnot_c : ¬ isExpDiophantine α' c_app := fun h => by
    have hmem : c_app ∈ expDiophantineSet α' := ⟨hc_app_pos.le, h⟩
    have hle : diophantineBetaFinite α' ≤ c_app := csInf_le ⟨0, fun _ hx => hx.1⟩ hmem
    linarith [hβ_eq]
  have hexp_zero : Tendsto (fun q : ℕ =>
      (2 * K_P) ^ 2 * Real.exp (-(2 * c_app + Real.log coupling) * (q : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun q : ℕ => -(2 * c_app + Real.log coupling) * (q : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul ((2 * K_P) ^ 2)
  have hexp_zero2 : Tendsto (fun q : ℕ => Real.exp (-c_app * (q : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun q : ℕ => -c_app * (q : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
    exact Real.tendsto_exp_atBot.comp h1
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hexp_zero) 1 zero_lt_one
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hexp_zero2)
    (min α' (1 / (8 * K_P))) (lt_min hα'_pos (by positivity))
  set N₃ : ℕ := Nat.ceil ((6 * Real.pi + 2 * L_ψ) / (ρ E₁ - ρ E₂)) + 1
  obtain ⟨N₄, hN₄⟩ := (Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc_hi)) (1 / 2) (by positivity)
  obtain ⟨pZ, q, hqN, hq2, hcopZ, happrox⟩ :=
    exists_coprime_approx_of_not_isExpDiophantine hα'_irr hc_app_pos hnot_c
      (max (max (max N₁ N₂) N₃) N₄)
  have : NeZero q := ⟨by omega⟩
  have hq1 : 1 ≤ q := by omega
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hqN1 : N₁ ≤ q :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hqN))
  have hqN2 : N₂ ≤ q :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hqN))
  have hqN3 : N₃ ≤ q := (le_max_right _ _).trans ((le_max_left _ _).trans hqN)
  have hqN4 : N₄ ≤ q := (le_max_right _ _).trans hqN
  have hcp_half : coupling ^ q < 1 / 2 := by
    have h := hN₄ q hqN4
    rwa [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hc0 q)] at h
  have hsmall2 : Real.exp (-c_app * (q : ℝ)) < min α' (1 / (8 * K_P)) := by
    have h := hN₂ q hqN2
    rwa [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at h
  -- Since `|q α' - pZ| ≤ exp(-c_app q) < α' < q α'`, we have `0 < pZ`, so `p := pZ.toNat`!
  have hpZ_pos : 0 < pZ := by
    by_contra hle
    push Not at hle
    have hleR : (pZ : ℝ) ≤ 0 := by exact_mod_cast hle
    have h1 : α' ≤ |(q : ℝ) * α' - (pZ : ℝ)| := by
      have : α' ≤ (q : ℝ) * α' - (pZ : ℝ) := by
        nlinarith [show (1 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq1]
      exact this.trans (le_abs_self _)
    linarith [hsmall2.trans_le (min_le_left _ _)]
  set p : ℕ := pZ.toNat
  have hp_cast : (p : ℤ) = pZ := Int.toNat_of_nonneg hpZ_pos.le
  have hp_castR : (p : ℝ) = (pZ : ℝ) := by exact_mod_cast hp_cast
  have hpq : p.Coprime q := by
    rw [← hp_cast] at hcopZ
    have hgcd : Int.gcd (p : ℤ) (q : ℤ) = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcopZ
    simpa [Nat.Coprime] using hgcd
  set ω : ℝ := (p : ℝ) / (q : ℝ)
  have hω_dist : |α' - ω| ≤ Real.exp (-c_app * (q : ℝ)) / (q : ℝ) := by
    have hrew : α' - ω = ((q : ℝ) * α' - (pZ : ℝ)) / (q : ℝ) := by
      dsimp only [ω]; rw [hp_castR]; field_simp [hqR_pos.ne']
    rw [hrew, abs_div, abs_of_pos hqR_pos]
    exact div_le_div_of_nonneg_right happrox hqR_pos.le
  -- Set `ε_q := 2 * K_P * exp(-c_app q) < 1 / 4` and verify `ε_q ^ 2 < 2 * coupling ^ q`!
  set ε_q : ℝ := 2 * K_P * Real.exp (-c_app * (q : ℝ))
  have hεq_pos : 0 < ε_q := by positivity
  have hεq_lt : ε_q < 1 / 4 := by
    have h1 : Real.exp (-c_app * (q : ℝ)) < 1 / (8 * K_P) :=
      lt_of_lt_of_le hsmall2 (min_le_right _ _)
    have h2 : 2 * K_P * (1 / (8 * K_P)) = 1 / 4 := by field_simp [hKP_pos.ne']; ring
    nlinarith
  have hεq_sq_lt : ε_q ^ 2 < 2 * coupling ^ q := by
    have h1 := hN₁ q hqN1
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
    have hrew : ε_q ^ 2 / coupling ^ q =
        (2 * K_P) ^ 2 * Real.exp (-(2 * c_app + Real.log coupling) * (q : ℝ)) := by
      dsimp only [ε_q]
      rw [mul_pow, ← Real.exp_nat_mul, show coupling ^ q = Real.exp (Real.log coupling * (q : ℝ)) by
          rw [mul_comm, Real.exp_nat_mul, Real.exp_log hc0],
        mul_div_assoc, ← Real.exp_sub]
      congr 2; push_cast; ring
    have hlt1 : ε_q ^ 2 / coupling ^ q < 1 := by rwa [hrew]
    have h2 := (div_lt_one (pow_pos hc0 q)).mp hlt1
    linarith [pow_pos hc0 q]
  -- Step A: For EVERY `E ∈ [E₁, E₂]` and EVERY `x₀ : ℝ`, the rational `q`-cocycle has
  -- `|tr(A_{ω, E}^{(q)}(x₀))| ≤ 2 + ε_q ^ 2` AND `|tr - 2 cos(Φ_E(x₀))| ≤ 2 ε_q + ε_q ^ 2`!
  let Φ_E : ℝ → ℝ → ℝ := fun E x₀ =>
    ∑ k ∈ Finset.range q, (ψ_fam E (((x₀ + (k : ℝ) * ω - α' : ℝ) : ℂ))).re
  have hstep_bd : (q : ℝ) * ((4 * M_C ^ 2 / η) * |α' - (p : ℝ) / (q : ℝ)|) ≤ ε_q / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hω_dist (by positivity : (0 : ℝ) ≤ (q : ℝ) * K_P)
    have h2 : (q : ℝ) * K_P * (Real.exp (-c_app * (q : ℝ)) / (q : ℝ)) =
        K_P * Real.exp (-c_app * (q : ℝ)) := by field_simp [hqR_pos.ne']
    dsimp only [K_P, ε_q, ω] at h1 h2 ⊢
    linarith
  have htr_close : ∀ E ∈ Set.Icc E₁ E₂, ∀ x₀ : ℝ,
      |(almostMathieuCocycle ω coupling x₀ E q).trace| ≤ 2 + ε_q ^ 2 ∧
      |(almostMathieuCocycle ω coupling x₀ E q).trace - 2 * Real.cos (Φ_E E x₀)| ≤
        2 * ε_q + ε_q ^ 2 := fun E hE x₀ => by
    obtain ⟨_, _, hC_per, _, hC_det, hC_real, _, hC_conj⟩ := hfam E (hE_sub E hE)
    exact tr_close_of_approx_rot_conjugacy hq1 hδ hη (by linarith) hεq_pos hεq_lt
      hC_per hC_det hC_real hC_conj (fun x i j => hMC E hE (x : ℂ) (by simp [hη.le]) i j)
      (hC_lip E hE) hstep_bd x₀
  -- Step B: For EVERY `E ∈ [E₁, E₂]`, `|chambersQReal q p coupling E| < 2`!
  have hQ_lt_two : ∀ E ∈ Set.Icc E₁ E₂, |chambersQReal q p coupling E| < 2 := by
    intro E hE
    have h0 := (htr_close E hE 0).1
    have h1 := (htr_close E hE (1 / (2 * (q : ℝ)))).1
    rw [trace_almostMathieuCocycle_eq_chambersQReal q p hpq coupling 0 E] at h0
    rw [trace_almostMathieuCocycle_eq_chambersQReal q p hpq coupling (1 / (2 * (q : ℝ))) E] at h1
    have hc0_val : Real.cos (2 * Real.pi * (q : ℝ) * 0) = 1 := by simp
    have hc1_val : Real.cos (2 * Real.pi * (q : ℝ) * (1 / (2 * (q : ℝ)))) = -1 := by
      have : 2 * Real.pi * (q : ℝ) * (1 / (2 * (q : ℝ))) = Real.pi := by field_simp [hqR_pos.ne']
      rw [this, Real.cos_pi]
    rw [hc0_val, mul_one] at h0
    rw [hc1_val, mul_neg_one, sub_neg_eq_add] at h1
    rw [abs_le] at h0 h1
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  -- Step C: `Φ_E E 0` is continuous on `[E₁, E₂]` and satisfies `Φ_E E₁ 0 - Φ_E E₂ 0 > 4 π`, so
  -- there exist `E_a < E_b < E_c` in `[E₁, E₂]` where `Q(E_a) > 0`, `Q(E_b) < 0`, `Q(E_c) > 0`!
  have hΦ_riemann : ∀ E ∈ Set.Icc E₁ E₂, |Φ_E E 0 - (q : ℝ) * ρ E| ≤ L_ψ := by
    intro E hE
    -- Since `p.Coprime q`, `{k * p mod q | k < q} = {0, ..., q - 1}`, so `Φ_E E 0` is the
    -- uniform Riemann sum `∑_{j=0}^{q-1} g(j / q)` of `g(t) := (ψ_fam E (t - α')).re`!
    let g : ℝ → ℝ := fun t => (ψ_fam E ((t - α' : ℝ) : ℂ)).re
    have hg_per : Function.Periodic g 1 := fun t => by
      dsimp only [g]
      have h1 := (hfam E (hE_sub E hE)).2.2.2.1 ((t - α' : ℝ) : ℂ) (by simp [hδ])
      have h2 : ((t + 1 - α' : ℝ) : ℂ) = ((t - α' : ℝ) : ℂ) + 1 := by push_cast; ring
      rw [h2, h1]
    have hg_int : (∫ t in (0 : ℝ)..1, g t) = ρ E := by
      dsimp only [g, ρ]
      rw [intervalIntegral.integral_comp_sub_right (fun u => (ψ_fam E (u : ℂ)).re) α']
      have hper_ψ : Function.Periodic (fun u : ℝ => (ψ_fam E (u : ℂ)).re) 1 := fun u => by
        have h1 := (hfam E (hE_sub E hE)).2.2.2.1 (u : ℂ) (by simp [hδ])
        simpa [Complex.ofReal_add] using congrArg Complex.re h1
      have h1 := hper_ψ.intervalIntegral_add_eq (-α') 0
      simpa [sub_eq_add_neg, add_comm] using h1
    have hbij : ∑ k ∈ Finset.range q, g ((k : ℝ) * ω) =
        ∑ j ∈ Finset.range q, g ((j : ℝ) / (q : ℝ)) := by
      refine Finset.sum_bij (fun k _ => (k * p) % q)
        (fun k _ => Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
        (fun k₁ hk₁ k₂ hk₂ heq => ?_) (fun j hj => ?_) (fun k _ => ?_)
      · have h1 := Finset.mem_range.mp hk₁
        have h2 := Finset.mem_range.mp hk₂
        have hmod : k₁ * p ≡ k₂ * p [MOD q] := heq
        have hcancel := Nat.ModEq.cancel_right_of_coprime hpq.symm hmod
        rw [Nat.ModEq] at hcancel
        exact (Nat.mod_eq_of_lt h1).symm.trans (hcancel.trans (Nat.mod_eq_of_lt h2))
      · have hj' := Finset.mem_range.mp hj
        -- Solve `k * p ≡ j [MOD q]` using `Nat.gcd_eq_gcd_ab`!
        have huv := Nat.gcd_eq_gcd_ab p q
        rw [hpq.gcd_eq_one, Nat.cast_one] at huv
        set u : ℤ := Nat.gcdA p q
        set v : ℤ := Nat.gcdB p q
        set kZ : ℤ := (j : ℤ) * u % (q : ℤ)
        have hkZ_nn : 0 ≤ kZ := Int.emod_nonneg _ (by exact_mod_cast (show q ≠ 0 by omega))
        have hkZ_lt : kZ < (q : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast (show 0 < q by omega))
        refine ⟨kZ.toNat, Finset.mem_range.mpr (by omega), ?_⟩
        have hcast : (kZ.toNat : ℤ) = kZ := Int.toNat_of_nonneg hkZ_nn
        have hcong : ((kZ.toNat * p : ℕ) : ℤ) ≡ (j : ℤ) [ZMOD (q : ℤ)] := by
          rw [Nat.cast_mul, hcast]
          calc kZ * (p : ℤ) ≡ ((j : ℤ) * u) * (p : ℤ) [ZMOD (q : ℤ)] :=
                (Int.mod_modEq _ _).mul_right _
            _ = (j : ℤ) * ((p : ℤ) * u) := by ring
            _ ≡ (j : ℤ) * 1 [ZMOD (q : ℤ)] := by
                refine Int.ModEq.mul_left _ ?_
                rw [Int.modEq_iff_dvd]; refine ⟨v, ?_⟩; linarith
            _ = (j : ℤ) := mul_one _
        have hnat : kZ.toNat * p ≡ j [MOD q] := Int.natCast_modEq_iff.mp hcong
        rw [Nat.ModEq] at hnat
        exact hnat.trans (Nat.mod_eq_of_lt hj')
      · set m_div : ℕ := (k * p) / q
        have hdiv_eq : (k : ℝ) * ω = ((k * p % q : ℕ) : ℝ) / (q : ℝ) + (m_div : ℝ) := by
          dsimp only [ω, m_div]
          have h1 : k * p = (k * p) % q + q * ((k * p) / q) := (Nat.mod_add_div (k * p) q).symm
          have h2 : (k : ℝ) * (p : ℝ) =
              ((k * p % q : ℕ) : ℝ) + (q : ℝ) * (((k * p) / q : ℕ) : ℝ) := by
            exact_mod_cast h1
          field_simp [hqR_pos.ne']; linarith
        rw [hdiv_eq]
        simpa using hg_per.nat_mul m_div (((k * p % q : ℕ) : ℝ) / (q : ℝ))
    have hΦ_eq : Φ_E E 0 = ∑ j ∈ Finset.range q, g ((j : ℝ) / (q : ℝ)) := by
      dsimp only [Φ_E]; simpa [g, zero_add] using hbij
    have hρ_sum : (q : ℝ) * ρ E = ∑ j ∈ Finset.range q, (q : ℝ) *
        ∫ t in ((j : ℝ) / (q : ℝ))..(((j + 1 : ℕ) : ℝ) / (q : ℝ)), g t := by
      rw [← hg_int, ← Finset.mul_sum]
      congr 1
      have hcont_g : Continuous g :=
        Complex.continuous_re.comp ((hfam E (hE_sub E hE)).2.1.continuousOn.comp_continuous
          (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const))
          fun _ => by simp [hδ])
      have hpart : ∀ n : ℕ, (∫ t in (0 : ℝ)..((n : ℝ) / (q : ℝ)), g t) =
          ∑ j ∈ Finset.range n, ∫ t in ((j : ℝ) / (q : ℝ))..(((j + 1 : ℕ) : ℝ) / (q : ℝ)), g t := by
        intro n
        induction n with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ← ih,
            intervalIntegral.integral_add_adjacent_intervals
              (hcont_g.intervalIntegrable _ _) (hcont_g.intervalIntegrable _ _)]
      have hq_div : ((q : ℝ) / (q : ℝ)) = 1 := div_self hqR_pos.ne'
      rw [← hq_div, hpart q]
    rw [hΦ_eq, hρ_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm_le : ∀ j ∈ Finset.range q,
        |g ((j : ℝ) / (q : ℝ)) -
            (q : ℝ) * ∫ t in ((j : ℝ) / (q : ℝ))..(((j + 1 : ℕ) : ℝ) / (q : ℝ)), g t| ≤
          L_ψ / (q : ℝ) := by
      intro j _
      set a_j : ℝ := (j : ℝ) / (q : ℝ)
      set b_j : ℝ := ((j + 1 : ℕ) : ℝ) / (q : ℝ)
      have hab_j : b_j - a_j = 1 / (q : ℝ) := by
        dsimp only [a_j, b_j]; push_cast; field_simp [hqR_pos.ne']; ring
      have hle_j : a_j ≤ b_j := by linarith [show (0 : ℝ) < 1 / (q : ℝ) by positivity]
      have hconst_int : g a_j = (q : ℝ) * ∫ _ in a_j..b_j, g a_j := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hab_j]
        field_simp [hqR_pos.ne']
      have hcont_g : Continuous g :=
        Complex.continuous_re.comp ((hfam E (hE_sub E hE)).2.1.continuousOn.comp_continuous
          (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const))
          fun _ => by simp [hδ])
      rw [hconst_int, ← mul_sub, ← intervalIntegral.integral_sub intervalIntegrable_const
        (hcont_g.intervalIntegrable a_j b_j), abs_mul, abs_of_pos hqR_pos]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := a_j) (b := b_j)
        (C := L_ψ / (q : ℝ)) (f := fun t => g a_j - g t) fun t ht => by
          rw [Set.uIoc_of_le hle_j] at ht
          rw [Real.norm_eq_abs]
          have h1 := hLψ E hE (a_j - α') (t - α')
          have h2 : |(a_j - α') - (t - α')| = |a_j - t| := by congr 1; ring
          have h3 : |a_j - t| ≤ 1 / (q : ℝ) := by
            rw [abs_le]; exact ⟨by linarith [ht.2, hab_j], by linarith [ht.1]⟩
          calc |g a_j - g t| ≤ L_ψ * |a_j - t| := by simpa [g, h2] using h1
            _ ≤ L_ψ * (1 / (q : ℝ)) := mul_le_mul_of_nonneg_left h3 hLψ_nn
            _ = L_ψ / (q : ℝ) := by ring
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle_j), hab_j] at hbd
      have hmul := mul_le_mul_of_nonneg_left hbd hqR_pos.le
      have hrhs : (q : ℝ) * (L_ψ / (q : ℝ) * (1 / (q : ℝ))) = L_ψ / (q : ℝ) := by
        field_simp [hqR_pos.ne']
      linarith
    calc ∑ j ∈ Finset.range q, |g ((j : ℝ) / (q : ℝ)) -
            (q : ℝ) * ∫ t in ((j : ℝ) / (q : ℝ))..(((j + 1 : ℕ) : ℝ) / (q : ℝ)), g t|
        ≤ ∑ _j ∈ Finset.range q, (L_ψ / (q : ℝ)) := Finset.sum_le_sum hterm_le
      _ = (q : ℝ) * (L_ψ / (q : ℝ)) := by simp [Finset.sum_const]
      _ = L_ψ := by field_simp [hqR_pos.ne']
  have hΦ_sweep : 6 * Real.pi < Φ_E E₁ 0 - Φ_E E₂ 0 := by
    have hq3 : (6 * Real.pi + 2 * L_ψ) / (ρ E₁ - ρ E₂) < (q : ℝ) := by
      have h1 : (N₃ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqN3
      have h2 := Nat.le_ceil ((6 * Real.pi + 2 * L_ψ) / (ρ E₁ - ρ E₂))
      dsimp only [N₃] at h1; push_cast at h1; linarith
    have hq_rho : 6 * Real.pi + 2 * L_ψ < (q : ℝ) * (ρ E₁ - ρ E₂) :=
      (div_lt_iff₀ (sub_pos.mpr hρ_lt)).mp hq3
    have h1 := (abs_le.mp (hΦ_riemann E₁
      (Set.left_mem_Icc.mpr (by dsimp only [E₁, E₂]; linarith)))).1
    have h2 := (abs_le.mp (hΦ_riemann E₂
      (Set.right_mem_Icc.mpr (by dsimp only [E₁, E₂]; linarith)))).2
    linarith
  have hΦ_cont : ContinuousOn (fun E : ℝ => Φ_E E 0) (Set.Icc E₁ E₂) := by
    dsimp only [Φ_E]
    refine continuousOn_finsetSum _ fun k _ => ?_
    exact Complex.continuous_re.comp_continuousOn
      (hψ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun E hE => ⟨hE_sub E hE, by simp [hδ]⟩)
  exact chambers_contradiction_of_phase_sweep p q hq1 hpq hc0 hcp_half
    (by dsimp only [E₁, E₂]; linarith) hεq_pos hεq_lt (fun E => Φ_E E 0) hΦ_cont hΦ_sweep
    (fun E hE => (htr_close E hE 0).2) hQ_lt_two

/-- Helper: if no nontrivial open interval lies in `{E : ℝ | (E : ℂ) ∈ spectrum ℂ (H_{α, λ, θ})}`,
then `spectrum ℂ (H_{α, λ, θ})` is totally disconnected. -/
public theorem isTotallyDisconnected_spectrum_of_no_open_interval {α coupling θ : ℝ}
    (hno : ∀ a b : ℝ, a < b →
      ¬ (Set.Ioo a b ⊆ {E : ℝ | (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM α coupling θ)})) :
    IsTotallyDisconnected (spectrum ℂ (almostMathieuCLM α coupling θ)) := by
  refine isTotallyDisconnected_of_dense_real_compl
    (fun _ hz => (isSelfAdjoint_almostMathieuCLM α coupling θ).im_eq_zero_of_mem_spectrum hz) ?_
  rw [dense_iff_inter_open]
  intro U hU ⟨x, hx⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  have hIoo : Set.Ioo (x - r) (x + r) ⊆ U := fun t ht =>
    hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  apply hno (x - r) (x + r) (by linarith)
  intro t ht
  by_contra hnot
  have hmem : t ∈ U ∩ {E : ℝ | (E : ℂ) ∉ spectrum ℂ (almostMathieuCLM α coupling θ)} :=
    ⟨hIoo ht, hnot⟩
  rw [hemp] at hmem; exact hmem

/-- **Aubry + sign duality wrapper:** transfers total disconnectedness from `0 < |coupling| < 1`
to all `coupling ≠ 0` (`|coupling| ≠ 1`) via `spectrum_almostMathieuCLM_neg_coupling_of_irrational`
and `spectrum_almostMathieuCLM_eq_smul_inv`. -/
public theorem isTotallyDisconnected_spectrum_of_pos_subcrit {α coupling θ : ℝ}
    (hα : Irrational α) (hc : coupling ≠ 0) (hne1 : |coupling| ≠ 1)
    (hsub : ∀ μ : ℝ, 0 < μ → μ < 1 →
      (μ = |coupling| ∨ μ = |coupling|⁻¹) →
      ∀ a b : ℝ, a < b →
        ¬ (Set.Ioo a b ⊆ {E : ℝ | (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM α μ θ)})) :
    IsTotallyDisconnected (spectrum ℂ (almostMathieuCLM α coupling θ)) := by
  have habs_pos : 0 < |coupling| := abs_pos.mpr hc
  have hpos_spec : spectrum ℂ (almostMathieuCLM α coupling θ) =
      spectrum ℂ (almostMathieuCLM α |coupling| θ) := by
    rcases le_or_gt 0 coupling with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, spectrum_almostMathieuCLM_neg_coupling_of_irrational hα]
  rw [hpos_spec]
  rcases lt_or_gt_of_ne hne1 with hlt | hgt
  · exact isTotallyDisconnected_spectrum_of_no_open_interval
      (hsub |coupling| habs_pos hlt (Or.inl rfl))
  · have hinv_pos : 0 < |coupling|⁻¹ := inv_pos.mpr habs_pos
    have hinv_lt : |coupling|⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
    have htd := isTotallyDisconnected_spectrum_of_no_open_interval
      (hsub |coupling|⁻¹ hinv_pos hinv_lt (Or.inr rfl))
    rw [spectrum_almostMathieuCLM_eq_smul_inv hα habs_pos.ne' θ θ]
    intro C hCsub hCconn z₁ hz₁ z₂ hz₂
    set S := spectrum ℂ (almostMathieuCLM α |coupling|⁻¹ θ)
    have hscale : (fun z : ℂ => (((|coupling| : ℝ) : ℂ))⁻¹ * z) '' C ⊆ S := by
      rintro w ⟨z, hz, rfl⟩
      obtain ⟨s, hs, rfl⟩ := hCsub hz
      have hneC : ((|coupling| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr habs_pos.ne'
      simpa [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hneC] using hs
    have himg_conn : IsPreconnected ((fun z : ℂ => (((|coupling| : ℝ) : ℂ))⁻¹ * z) '' C) :=
      hCconn.image _ (continuous_const.mul continuous_id).continuousOn
    have heq := htd _ hscale himg_conn ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
    exact mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.mpr habs_pos.ne')) heq

/-- **Complete Zero-Beta Ten Martini (`β(α) = 0`, ALL `λ ≠ 0`, ALL `θ`):** -/
public theorem isTotallyDisconnected_spectrum_of_zero_beta {α coupling θ : ℝ}
    (hα : Irrational α) (hne : (expDiophantineSet α).Nonempty)
    (hβ0 : diophantineBetaFinite α = 0) (hc : coupling ≠ 0) (hne1 : |coupling| ≠ 1) :
    IsTotallyDisconnected (spectrum ℂ (almostMathieuCLM α coupling θ)) :=
  isTotallyDisconnected_spectrum_of_pos_subcrit hα hc hne1
    fun _ hμ0 hμ1 _ _ _ hab => not_interval_subset_spectrum_of_zero_beta hα hne hβ0 hμ0 hμ1 θ hab

/-- **Complete Subcritical/Dual Liouville Ten Martini (`0 < β(α) < ∞`,
`e^{-2 β} < |λ| < e^{2 β}`, `|λ| ≠ 1`, ALL `θ`):** -/
public theorem isTotallyDisconnected_spectrum_of_pos_beta_window {α coupling θ : ℝ}
    (hα : Irrational α) (hne : (expDiophantineSet α).Nonempty)
    (hβ_pos : 0 < diophantineBetaFinite α) (hc : coupling ≠ 0) (hne1 : |coupling| ≠ 1)
    (hlo : Real.exp (-2 * diophantineBetaFinite α) < |coupling|)
    (hhi : |coupling| < Real.exp (2 * diophantineBetaFinite α)) :
    IsTotallyDisconnected (spectrum ℂ (almostMathieuCLM α coupling θ)) := by
  refine isTotallyDisconnected_spectrum_of_pos_subcrit hα hc hne1
    fun μ hμ0 hμ1 hcase _ _ hab => ?_
  have hμ_lo : Real.exp (-2 * diophantineBetaFinite α) < μ := by
    rcases hcase with rfl | rfl
    · exact hlo
    · rw [show -2 * diophantineBetaFinite α = -(2 * diophantineBetaFinite α) by ring,
        Real.exp_neg]
      exact inv_strictAnti₀ (abs_pos.mpr hc) hhi
  exact not_interval_subset_spectrum_of_pos_beta_subcrit hα hne hβ_pos hμ_lo hμ1 θ hab

end LiouvilleSubcritical

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieuZeroBeta

