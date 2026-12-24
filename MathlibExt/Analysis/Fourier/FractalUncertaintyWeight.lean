/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims

/-!
# Kohn–Nirenberg Beurling–Malliavin weights for line-porous sets

This module constructs smooth Kohn–Nirenberg Beurling–Malliavin weight functions `ω : ℝᵈ → ℝ≤0`
adapted to line-porous sets `Y ⊆ [-3 h⁻¹, 3 h⁻¹]^d`, following §1.4, §6.1, and §A.2 of A. Cohen,
*Fractal uncertainty in higher dimensions*, Ann. of Math. 202(1) (2025), 265–307:

1. **Line-porosity 1D slice measure decay** (`volume_lineSlice_thickening_decay`,
   `volume_lineSlice_thickening_power`, `volume_lineSlice_thickening_subdivide`): for any
   `ν`-line-porous set `Y`, the 1D Lebesgue measure of the intersection of any line segment of
   length `L` with `thickening ρ Y` decays as a power `(τ / L)^γ₁` of the scale ratio.
2. **Smooth dyadic annulus cutoff and rescaled mollifiers** (`dyadicCutoff₀`, `mollifier`,
   `iteratedFDeriv_convolution_lsmul_right`, `smoothThickIndicator`): exact commutation of
   `iteratedFDeriv` with scalar convolution yields uniform `O(ρ⁻ⁿ)` derivative bounds for all
   orders `n`.
3. **Coordinate-free Kohn–Nirenberg Beurling–Malliavin weight predicate** (`IsBMWeight`):
   captures Cohen's conditions (1.11)–(1.13) with radial average `G(x) = ∫_{1/2}^2 |ω(s x)| ds`,
   radial supremum `G*(r) = sup_{|x|=r} G(x)`, and `‖Dᵃ ω(x)‖ ≤ C_reg ⟨x⟩^{1-a}` (`0 ≤ a ≤ 3`).
4. **Dyadic weight construction for line-porous sets** (`exists_bmWeight_of_porousOnLines` and
   `exists_bmWeight_of_porousOnLines_pos`): constructs a compactly supported `ω` with `IsBMWeight`
   constants `C_reg, C_gr` and exponent `α ∈ (0, 1)` completely independent of `h` and `Y`,
   satisfying `ω(x) ≤ -(1/2) ‖x‖ / (log(2 + ‖x‖))^α` for all `x ∈ Y` with `‖x‖ ≥ 8`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Fourier.FractalUncertaintyWeight

open MeasureTheory Metric Set Filter Topology
open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open scoped ENNReal Convolution

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Porosity monotonicity and 1D line-porosity slice measure decay -/

/-- Ball-porosity is antitone in the porosity constant `ν`. -/
theorem porousOnBalls_mono_nu {ν ν' α₀ α₁ : ℝ} (hν : ν' ≤ ν) {X : Set ℝᵈ}
    (hX : PorousOnBalls ν α₀ α₁ X) (hα₀ : 0 ≤ α₀) :
    PorousOnBalls ν' α₀ α₁ X := by
  intro y R hR
  obtain ⟨x, hx_ball, hx_disj⟩ := hX y R hR
  refine ⟨x, hx_ball, ?_⟩
  have hR_pos : 0 < R := lt_of_le_of_lt hα₀ hR.1
  have hsub : closedBall x (ν' * R) ⊆ closedBall x (ν * R) :=
    closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hν hR_pos.le)
  exact Set.eq_empty_of_subset (Set.inter_subset_inter_left X hsub) hx_disj

/-- Line-porosity is antitone in the porosity constant `ν`. -/
theorem porousOnLines_mono_nu {ν ν' α₀ α₁ : ℝ} (hν : ν' ≤ ν) {X : Set ℝᵈ}
    (hX : PorousOnLines ν α₀ α₁ X) (hα₀ : 0 ≤ α₀) :
    PorousOnLines ν' α₀ α₁ X := by
  intro R hR y₁ y₂ hdist
  obtain ⟨x, hx_seg, hx_disj⟩ := hX R hR y₁ y₂ hdist
  refine ⟨x, hx_seg, ?_⟩
  have hR_pos : 0 < R := lt_of_le_of_lt hα₀ hR.1
  have hsub : closedBall x (ν' * R) ⊆ closedBall x (ν * R) :=
    closedBall_subset_closedBall (mul_le_mul_of_nonneg_right hν hR_pos.le)
  exact Set.eq_empty_of_subset (Set.inter_subset_inter_left X hsub) hx_disj

/-- 1D `M`-adic refinement for the line slice `{t | x₀ + t • v ∈ thickening ρ Y}` of a
`ν`-line-porous set `Y`: each step removes at least one of `M` equal subintervals. -/
theorem volume_lineSlice_thickening_decay {ν α₀ α₁ ρ : ℝ} {M : ℕ}
    (hν : 0 < ν) (hα₀ : 0 ≤ α₀) (_hρ : 0 ≤ ρ) (hM : 2 ≤ M)
    (hMν : (1 : ℝ) / (M : ℝ) ≤ ν / 4)
    {Y : Set ℝᵈ} (hY : PorousOnLines ν α₀ α₁ Y)
    (x₀ v : ℝᵈ) (hv : ‖v‖ = 1) :
    ∀ (k : ℕ) (c s : ℝ), 0 < s → s < α₁ →
      max α₀ (4 * ρ / ν) * (M : ℝ) ^ k < (M : ℝ) * s →
      volume ({t : ℝ | x₀ + t • v ∈ thickening ρ Y} ∩ Icc c (c + s)) ≤
        ENNReal.ofReal ((((M : ℝ) - 1) / (M : ℝ)) ^ k * s) := by
  have hMpos : (0 : ℝ) < M := by positivity
  set E : Set ℝ := {t : ℝ | x₀ + t • v ∈ thickening ρ Y}
  intro k
  induction k with
  | zero =>
    intro c s hs _ _
    simp only [pow_zero, one_mul]
    calc volume (E ∩ Icc c (c + s))
        ≤ volume (Icc c (c + s)) := measure_mono Set.inter_subset_right
      _ = ENNReal.ofReal s := by rw [Real.volume_Icc, add_sub_cancel_left]
  | succ k ih =>
    intro c s hs hs_lt hscale
    have hMpow_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ k :=
      one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ M))
    have hτ_nn : 0 ≤ max α₀ (4 * ρ / ν) := le_trans hα₀ (le_max_left _ _)
    have hτMk_lt_s : max α₀ (4 * ρ / ν) * (M : ℝ) ^ k < s := by
      have h1 : max α₀ (4 * ρ / ν) * (M : ℝ) ^ k * (M : ℝ) < (M : ℝ) * s := by
        simpa [pow_succ, mul_assoc] using hscale
      nlinarith
    have hτ_lt_s : max α₀ (4 * ρ / ν) < s := by
      calc max α₀ (4 * ρ / ν)
          = max α₀ (4 * ρ / ν) * 1 := (mul_one _).symm
        _ ≤ max α₀ (4 * ρ / ν) * (M : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left hMpow_ge1 hτ_nn
        _ < s := hτMk_lt_s
    have hα₀_lt_s : α₀ < s := lt_of_le_of_lt (le_max_left _ _) hτ_lt_s
    have h4ρ_lt_s : 4 * ρ / ν < s := lt_of_le_of_lt (le_max_right _ _) hτ_lt_s
    have hρ_lt : ρ < ν / 4 * s := by
      have h1 : 4 * ρ < s * ν := (div_lt_iff₀ hν).mp h4ρ_lt_s
      linarith
    let y₁ : ℝᵈ := x₀ + c • v
    let y₂ : ℝᵈ := x₀ + (c + s) • v
    have hdist : dist y₁ y₂ = s := by
      rw [dist_eq_norm]
      have hsub : y₁ - y₂ = (-s) • v := by simp only [y₁, y₂]; module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hs, hv, mul_one]
    obtain ⟨x, hx_seg, hx_disj⟩ := hY s ⟨hα₀_lt_s, hs_lt⟩ y₁ y₂ hdist
    rcases hx_seg with ⟨a, b, ha, hb, hab, rfl⟩
    let tstar : ℝ := c + b * s
    have hx_eq : a • y₁ + b • y₂ = x₀ + tstar • v := by
      have h1 : a + b = 1 := hab
      have hx0 : x₀ = (a + b) • x₀ := by rw [h1, one_smul]
      calc a • y₁ + b • y₂
          = (a + b) • x₀ + (a * c + b * (c + s)) • v := by simp only [y₁, y₂]; module
        _ = x₀ + ((a + b) * c + b * s) • v := by rw [← hx0]; congr 2; ring
        _ = x₀ + tstar • v := by rw [h1, one_mul]
    have htstar_mem : c ≤ tstar ∧ tstar ≤ c + s := by
      refine ⟨by nlinarith, by nlinarith⟩
    let s' : ℝ := s / (M : ℝ)
    have hs'_pos : 0 < s' := div_pos hs hMpos
    let m : ℕ := min (M - 1) ⌊(tstar - c) / s'⌋₊
    have hm_lt : m < M := by omega
    let kstar : Fin M := ⟨m, hm_lt⟩
    have htstar_sub : c + (kstar : ℝ) * s' ≤ tstar ∧ tstar ≤ c + ((kstar : ℝ) + 1) * s' := by
      constructor
      · have hle : (m : ℝ) ≤ (tstar - c) / s' :=
          (show (m : ℝ) ≤ (⌊(tstar - c) / s'⌋₊ : ℝ) by exact_mod_cast Nat.min_le_right _ _).trans
            (Nat.floor_le (div_nonneg (sub_nonneg.mpr htstar_mem.1) hs'_pos.le))
        have := (le_div_iff₀ hs'_pos).mp hle
        change c + (m : ℝ) * s' ≤ tstar
        linarith
      · change tstar ≤ c + ((m : ℝ) + 1) * s'
        by_cases hcase : ⌊(tstar - c) / s'⌋₊ ≤ M - 1
        · have hm_eq : m = ⌊(tstar - c) / s'⌋₊ := min_eq_right hcase
          have hlt : (tstar - c) / s' < (m : ℝ) + 1 := by
            rw [hm_eq]; exact Nat.lt_floor_add_one _
          have := (div_lt_iff₀ hs'_pos).mp hlt
          linarith
        · have hm_eq : m = M - 1 := min_eq_left (by omega)
          have hM1 : ((m : ℝ) + 1) * s' = s := by
            rw [hm_eq]
            have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
              rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]; ring
            rw [hcast]
            exact mul_div_cancel₀ s hMpos.ne'
          linarith [htstar_mem.2]
    have hkstar_disj : E ∩ Icc (c + (kstar : ℝ) * s') (c + (kstar : ℝ) * s' + s') = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro t ⟨htE, htI⟩
      rw [Set.mem_ofPred_eq, mem_thickening_iff] at htE
      obtain ⟨y, hyY, hdy⟩ := htE
      have hts_abs : |t - tstar| ≤ s' := abs_le.mpr ⟨by linarith [htI.1, htstar_sub.2],
        by linarith [htI.2, htstar_sub.1]⟩
      have hdist_xt : dist (a • y₁ + b • y₂) (x₀ + t • v) ≤ s' := by
        rw [hx_eq, dist_eq_norm]
        have hsub : (x₀ + tstar • v) - (x₀ + t • v) = (tstar - t) • v := by module
        rw [hsub, norm_smul, Real.norm_eq_abs, hv, mul_one, abs_sub_comm]
        exact hts_abs
      have hs'_le : s' ≤ ν / 4 * s := by
        calc s' = (1 / (M : ℝ)) * s := by simp only [s']; ring
          _ ≤ (ν / 4) * s := mul_le_mul_of_nonneg_right hMν hs.le
      have hy_ball : y ∈ closedBall (a • y₁ + b • y₂) (ν * s) := by
        rw [mem_closedBall, dist_comm]
        have htri := dist_triangle (a • y₁ + b • y₂) (x₀ + t • v) y
        linarith
      exact Set.eq_empty_iff_forall_notMem.mp hx_disj y ⟨hy_ball, hyY⟩
    have hcover : E ∩ Icc c (c + s) ⊆
        ⋃ j ∈ (Finset.univ : Finset (Fin M)).erase kstar,
          E ∩ Icc (c + (j : ℝ) * s') (c + (j : ℝ) * s' + s') := by
      intro t ⟨htE, htI⟩
      let n : ℕ := min (M - 1) ⌊(t - c) / s'⌋₊
      have hn_lt : n < M := by omega
      let j : Fin M := ⟨n, hn_lt⟩
      have htJ : t ∈ Icc (c + (j : ℝ) * s') (c + (j : ℝ) * s' + s') := by
        constructor
        · have hle : (n : ℝ) ≤ (t - c) / s' :=
            (show (n : ℝ) ≤ (⌊(t - c) / s'⌋₊ : ℝ) by exact_mod_cast Nat.min_le_right _ _).trans
              (Nat.floor_le (div_nonneg (sub_nonneg.mpr htI.1) hs'_pos.le))
          have := (le_div_iff₀ hs'_pos).mp hle
          change c + (n : ℝ) * s' ≤ t
          linarith
        · change t ≤ c + (n : ℝ) * s' + s'
          by_cases hcase : ⌊(t - c) / s'⌋₊ ≤ M - 1
          · have hn_eq : n = ⌊(t - c) / s'⌋₊ := min_eq_right hcase
            have hlt : (t - c) / s' < (n : ℝ) + 1 := by
              rw [hn_eq]; exact Nat.lt_floor_add_one _
            have := (div_lt_iff₀ hs'_pos).mp hlt
            linarith
          · have hn_eq : n = M - 1 := min_eq_left (by omega)
            have hM1 : ((n : ℝ) + 1) * s' = s := by
              rw [hn_eq]
              have hcast : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
                rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]; ring
              rw [hcast]
              exact mul_div_cancel₀ s hMpos.ne'
            linarith [htI.2]
      have hjne : j ≠ kstar := by
        intro heq
        rw [heq] at htJ
        exact Set.eq_empty_iff_forall_notMem.mp hkstar_disj t ⟨htE, htJ⟩
      exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j⟩) ⟨htE, htJ⟩
    have hs'_lt_α1 : s' < α₁ := by
      have hs'_lt_s : s' < s := div_lt_self hs (by exact_mod_cast (by omega : 1 < M))
      exact hs'_lt_s.trans hs_lt
    have hscale' : max α₀ (4 * ρ / ν) * (M : ℝ) ^ k < (M : ℝ) * s' := by
      rw [show (M : ℝ) * s' = s from mul_div_cancel₀ s hMpos.ne']
      exact hτMk_lt_s
    have hcard : ((Finset.univ : Finset (Fin M)).erase kstar).card = M - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ kstar), Finset.card_univ, Fintype.card_fin]
    calc volume (E ∩ Icc c (c + s))
        ≤ volume (⋃ j ∈ (Finset.univ : Finset (Fin M)).erase kstar,
            E ∩ Icc (c + (j : ℝ) * s') (c + (j : ℝ) * s' + s')) := measure_mono hcover
      _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin M)).erase kstar,
            volume (E ∩ Icc (c + (j : ℝ) * s') (c + (j : ℝ) * s' + s')) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin M)).erase kstar,
            ENNReal.ofReal ((((M : ℝ) - 1) / (M : ℝ)) ^ k * s') :=
          Finset.sum_le_sum fun j _ ↦ ih (c + (j : ℝ) * s') s' hs'_pos hs'_lt_α1 hscale'
      _ = ((M - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((((M : ℝ) - 1) / (M : ℝ)) ^ k * s') := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ = ENNReal.ofReal ((((M : ℝ) - 1) / (M : ℝ)) ^ (k + 1) * s) := by
          have hnat : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hnat]
          congr 1
          simp only [s', pow_succ]
          field_simp [hMpos.ne']

/-- Power-law version of `volume_lineSlice_thickening_decay`: holds for EVERY `s ∈ (0, α₁)` with
no lower threshold on `s / τ`. -/
theorem volume_lineSlice_thickening_power {ν α₀ α₁ ρ : ℝ} {M : ℕ}
    (hν : 0 < ν) (hα₀ : 0 < α₀) (hρ : 0 ≤ ρ) (hM : 3 ≤ M)
    (hMν : (1 : ℝ) / (M : ℝ) ≤ ν / 4)
    {Y : Set ℝᵈ} (hY : PorousOnLines ν α₀ α₁ Y)
    (x₀ v : ℝᵈ) (hv : ‖v‖ = 1) (c s : ℝ) (hs : 0 < s) (hs_lt : s < α₁) :
    let γ₁ : ℝ := -Real.log (((M : ℝ) - 1) / (M : ℝ)) / Real.log (M : ℝ)
    let τ : ℝ := max α₀ (4 * ρ / ν)
    volume ({t : ℝ | x₀ + t • v ∈ thickening ρ Y} ∩ Icc c (c + s)) ≤
      ENNReal.ofReal ((M : ℝ) ^ γ₁ * (τ / s) ^ γ₁ * s) := by
  intro γ₁ τ
  have hMpos : (0 : ℝ) < M := by positivity
  have hM1 : (1 : ℝ) < M := by exact_mod_cast (by omega : 1 < M)
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos hM1
  set q : ℝ := ((M : ℝ) - 1) / (M : ℝ)
  have hq_pos : 0 < q := div_pos (by linarith) hMpos
  have hq_lt1 : q < 1 := by rw [div_lt_one hMpos]; linarith
  have hγ₁_pos : 0 < γ₁ := div_pos (neg_pos.mpr (Real.log_neg hq_pos hq_lt1)) hlogM_pos
  have hτ_pos : 0 < τ := lt_of_lt_of_le hα₀ (le_max_left _ _)
  by_cases hcase : τ < s
  · have hratio_gt1 : 1 < s / τ := (one_lt_div hτ_pos).mpr hcase
    have hlog_pos : 0 < Real.log (s / τ) / Real.log (M : ℝ) :=
      div_pos (Real.log_pos hratio_gt1) hlogM_pos
    let k : ℕ := ⌊Real.log (s / τ) / Real.log (M : ℝ)⌋₊
    have hMk_le : (M : ℝ) ^ k ≤ s / τ := by
      have h1 : (k : ℝ) * Real.log (M : ℝ) ≤ Real.log (s / τ) :=
        (le_div_iff₀ hlogM_pos).mp (Nat.floor_le hlog_pos.le)
      have h2 : Real.log ((M : ℝ) ^ k) ≤ Real.log (s / τ) := by rwa [Real.log_pow]
      exact (Real.log_le_log_iff (by positivity) (by positivity)).mp h2
    have hMk_gt : s / τ < (M : ℝ) ^ (k + 1) := by
      have h1 : Real.log (s / τ) < ((k + 1 : ℕ) : ℝ) * Real.log (M : ℝ) := by
        have := (div_lt_iff₀ hlogM_pos).mp (Nat.lt_floor_add_one (Real.log (s / τ) / Real.log M))
        simpa [Nat.cast_add, Nat.cast_one] using this
      have h2 : Real.log (s / τ) < Real.log ((M : ℝ) ^ (k + 1)) := by rwa [Real.log_pow]
      exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp h2
    have hscale : τ * (M : ℝ) ^ k < (M : ℝ) * s := by
      have h1 : τ * (M : ℝ) ^ k ≤ s := by
        have := (le_div_iff₀ hτ_pos).mp hMk_le
        linarith
      nlinarith
    have hdec := volume_lineSlice_thickening_decay hν hα₀.le hρ (by omega) hMν hY x₀ v hv k c s
      hs hs_lt hscale
    refine hdec.trans (ENNReal.ofReal_le_ofReal ?_)
    have hlogq : Real.log q = -γ₁ * Real.log (M : ℝ) := by
      simp only [γ₁, q]; field_simp [hlogM_pos.ne']
    have hq_eq : q ^ k = ((M : ℝ) ^ k) ^ (-γ₁) := by
      rw [← Real.rpow_natCast q k, ← Real.rpow_natCast (M : ℝ) k,
        ← Real.rpow_mul hMpos.le, Real.rpow_def_of_pos hq_pos, Real.rpow_def_of_pos hMpos, hlogq]
      congr 1; ring
    have hMk_lb : s / ((M : ℝ) * τ) < (M : ℝ) ^ k := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : s < (M : ℝ) ^ (k + 1) * τ := (div_lt_iff₀ hτ_pos).mp hMk_gt
      rw [pow_succ] at h1
      linarith
    have hq_le : q ^ k ≤ (M : ℝ) ^ γ₁ * (τ / s) ^ γ₁ := by
      rw [hq_eq, Real.rpow_neg (by positivity)]
      have h1 : (s / ((M : ℝ) * τ)) ^ γ₁ ≤ ((M : ℝ) ^ k) ^ γ₁ :=
        Real.rpow_le_rpow (by positivity) hMk_lb.le hγ₁_pos.le
      have h2 : (((M : ℝ) ^ k) ^ γ₁)⁻¹ ≤ ((s / ((M : ℝ) * τ)) ^ γ₁)⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos (by positivity) γ₁) h1
      refine h2.trans_eq ?_
      rw [← Real.inv_rpow (by positivity), inv_div, ← Real.mul_rpow hMpos.le (by positivity)]
      congr 1; ring
    exact mul_le_mul_of_nonneg_right hq_le hs.le
  · push Not at hcase
    have h1 : (1 : ℝ) ≤ (M : ℝ) ^ γ₁ := Real.one_le_rpow hM1.le hγ₁_pos.le
    have h2 : (1 : ℝ) ≤ (τ / s) ^ γ₁ :=
      Real.one_le_rpow ((one_le_div hs).mpr hcase) hγ₁_pos.le
    have h12 : (1 : ℝ) ≤ (M : ℝ) ^ γ₁ * (τ / s) ^ γ₁ := one_le_mul_of_one_le_of_one_le h1 h2
    calc volume ({t : ℝ | x₀ + t • v ∈ thickening ρ Y} ∩ Icc c (c + s))
        ≤ volume (Icc c (c + s)) := measure_mono Set.inter_subset_right
      _ = ENNReal.ofReal s := by rw [Real.volume_Icc, add_sub_cancel_left]
      _ ≤ ENNReal.ofReal ((M : ℝ) ^ γ₁ * (τ / s) ^ γ₁ * s) :=
          ENNReal.ofReal_le_ofReal (by nlinarith)

/-- Subdivided line-slice measure bound: dividing `[a, a + L]` into `K ≥ 1` equal subintervals of
length `L / K < α₁` yields a uniform power decay bound valid even when `L ≥ α₁`. -/
theorem volume_lineSlice_thickening_subdivide {ν α₀ α₁ ρ : ℝ} {M K : ℕ}
    (hν : 0 < ν) (hα₀ : 0 < α₀) (hρ : 0 ≤ ρ) (hM : 3 ≤ M) (hK : 1 ≤ K)
    (hMν : (1 : ℝ) / (M : ℝ) ≤ ν / 4)
    {Y : Set ℝᵈ} (hY : PorousOnLines ν α₀ α₁ Y)
    (x₀ v : ℝᵈ) (hv : ‖v‖ = 1) (a L : ℝ) (hL : 0 < L) (hLK : L / (K : ℝ) < α₁) :
    let γ₁ : ℝ := -Real.log (((M : ℝ) - 1) / (M : ℝ)) / Real.log (M : ℝ)
    let τ : ℝ := max α₀ (4 * ρ / ν)
    volume ({t : ℝ | x₀ + t • v ∈ thickening ρ Y} ∩ Icc a (a + L)) ≤
      ENNReal.ofReal ((M : ℝ) ^ γ₁ * ((K : ℝ) * τ / L) ^ γ₁ * L) := by
  intro γ₁ τ
  have hKpos : (0 : ℝ) < K := by positivity
  set s₀ : ℝ := L / (K : ℝ)
  have hs₀_pos : 0 < s₀ := div_pos hL hKpos
  set E : Set ℝ := {t : ℝ | x₀ + t • v ∈ thickening ρ Y}
  have hcover : E ∩ Icc a (a + L) ⊆
      ⋃ i : Fin K, E ∩ Icc (a + (i : ℝ) * s₀) (a + (i : ℝ) * s₀ + s₀) := by
    intro t ⟨htE, htI⟩
    let n : ℕ := min (K - 1) ⌊(t - a) / s₀⌋₊
    have hn_lt : n < K := by omega
    refine Set.mem_iUnion.mpr ⟨⟨n, hn_lt⟩, htE, ?_, ?_⟩
    · have hle : (n : ℝ) ≤ (t - a) / s₀ :=
        (show (n : ℝ) ≤ (⌊(t - a) / s₀⌋₊ : ℝ) by exact_mod_cast Nat.min_le_right _ _).trans
          (Nat.floor_le (div_nonneg (sub_nonneg.mpr htI.1) hs₀_pos.le))
      have := (le_div_iff₀ hs₀_pos).mp hle
      change a + (n : ℝ) * s₀ ≤ t
      linarith
    · change t ≤ a + (n : ℝ) * s₀ + s₀
      by_cases hcase : ⌊(t - a) / s₀⌋₊ ≤ K - 1
      · have hn_eq : n = ⌊(t - a) / s₀⌋₊ := min_eq_right hcase
        have hlt : (t - a) / s₀ < (n : ℝ) + 1 := by
          rw [hn_eq]; exact Nat.lt_floor_add_one _
        have := (div_lt_iff₀ hs₀_pos).mp hlt
        linarith
      · have hn_eq : n = K - 1 := min_eq_left (by omega)
        have hK1 : ((n : ℝ) + 1) * s₀ = L := by
          rw [hn_eq]
          have hcast : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
            rw [Nat.cast_sub hK, Nat.cast_one]; ring
          rw [hcast]
          exact mul_div_cancel₀ L hKpos.ne'
        linarith [htI.2]
  have hτ_div : τ / s₀ = (K : ℝ) * τ / L := by
    simp only [s₀]
    field_simp [hKpos.ne', hL.ne']
  calc volume (E ∩ Icc a (a + L))
      ≤ volume (⋃ i : Fin K, E ∩ Icc (a + (i : ℝ) * s₀) (a + (i : ℝ) * s₀ + s₀)) :=
        measure_mono hcover
    _ ≤ ∑ i : Fin K, volume (E ∩ Icc (a + (i : ℝ) * s₀) (a + (i : ℝ) * s₀ + s₀)) :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Fin K, ENNReal.ofReal ((M : ℝ) ^ γ₁ * (τ / s₀) ^ γ₁ * s₀) :=
        Finset.sum_le_sum fun i _ ↦
          volume_lineSlice_thickening_power hν hα₀ hρ hM hMν hY x₀ v hv
            (a + (i : ℝ) * s₀) s₀ hs₀_pos hLK
    _ = (K : ℝ≥0∞) * ENNReal.ofReal ((M : ℝ) ^ γ₁ * (τ / s₀) ^ γ₁ * s₀) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ENNReal.ofReal ((M : ℝ) ^ γ₁ * ((K : ℝ) * τ / L) ^ γ₁ * L) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hτ_div]
        congr 1
        simp only [s₀]
        field_simp [hKpos.ne']

/-! ### 2. Smooth dyadic annulus cutoff and rescaled mollifiers -/

/-- Outer bump function on `ℝᵈ`: equals `1` on `closedBall 0 2` and vanishes outside `ball 0 4`. -/
def dyadicBumpOut : ContDiffBump (0 : ℝᵈ) :=
  ⟨2, 4, by norm_num, by norm_num⟩

/-- Inner bump function on `ℝᵈ`: equals `1` on `closedBall 0 (1/2)` and vanishes outside
`ball 0 1`. -/
noncomputable def dyadicBumpIn : ContDiffBump (0 : ℝᵈ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- Smooth radial dyadic annulus cutoff `ψ₀ : ℝᵈ → ℝ`: equals `1` on `1 ≤ ‖y‖ ≤ 2`, takes values
in `[0, 1]`, and is supported in `{y | 1/2 ≤ ‖y‖ ≤ 4}`. -/
noncomputable def dyadicCutoff₀ (y : ℝᵈ) : ℝ :=
  dyadicBumpOut y * (1 - dyadicBumpIn y)

lemma contDiff_dyadicCutoff₀ : ContDiff ℝ (⊤ : ℕ∞) (dyadicCutoff₀ (d := d)) :=
  dyadicBumpOut.contDiff.mul (contDiff_const.sub dyadicBumpIn.contDiff)

lemma dyadicCutoff₀_nonneg (y : ℝᵈ) : 0 ≤ dyadicCutoff₀ y :=
  mul_nonneg dyadicBumpOut.nonneg (sub_nonneg.mpr dyadicBumpIn.le_one)

lemma dyadicCutoff₀_le_one (y : ℝᵈ) : dyadicCutoff₀ y ≤ 1 := by
  have h1 : dyadicBumpOut y ≤ 1 := dyadicBumpOut.le_one
  have h2 : 1 - dyadicBumpIn y ≤ 1 := by linarith [dyadicBumpIn.nonneg (x := y)]
  have h3 : 0 ≤ 1 - dyadicBumpIn y := sub_nonneg.mpr dyadicBumpIn.le_one
  unfold dyadicCutoff₀
  nlinarith [dyadicBumpOut.nonneg (x := y)]

lemma dyadicCutoff₀_eq_one_of_mem {y : ℝᵈ} (h1 : 1 ≤ ‖y‖) (h2 : ‖y‖ ≤ 2) :
    dyadicCutoff₀ y = 1 := by
  have hout : dyadicBumpOut y = 1 :=
    dyadicBumpOut.one_of_mem_closedBall
      (by simpa [mem_closedBall, dist_zero_right, dyadicBumpOut] using h2)
  have hin : dyadicBumpIn y = 0 :=
    dyadicBumpIn.zero_of_le_dist (by simpa [dist_zero_right, dyadicBumpIn] using h1)
  simp [dyadicCutoff₀, hout, hin]

lemma dyadicCutoff₀_eq_zero_of_norm_le {y : ℝᵈ} (hy : ‖y‖ ≤ 1 / 2) :
    dyadicCutoff₀ y = 0 := by
  have hin : dyadicBumpIn y = 1 :=
    dyadicBumpIn.one_of_mem_closedBall
      (by simpa [mem_closedBall, dist_zero_right, dyadicBumpIn] using hy)
  simp [dyadicCutoff₀, hin]

lemma dyadicCutoff₀_eq_zero_of_norm_ge {y : ℝᵈ} (hy : 4 ≤ ‖y‖) :
    dyadicCutoff₀ y = 0 := by
  have hout : dyadicBumpOut y = 0 :=
    dyadicBumpOut.zero_of_le_dist (by simpa [dist_zero_right, dyadicBumpOut] using hy)
  simp [dyadicCutoff₀, hout]

lemma tsupport_dyadicCutoff₀_subset :
    tsupport (dyadicCutoff₀ (d := d)) ⊆ {y : ℝᵈ | 1 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 4} := by
  have hclosed : IsClosed {y : ℝᵈ | 1 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 4} :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  refine closure_minimal (fun y hy ↦ ?_) hclosed
  rw [Function.mem_support] at hy
  constructor
  · by_contra hlt
    exact hy (dyadicCutoff₀_eq_zero_of_norm_le (le_of_not_ge hlt))
  · by_contra hgt
    exact hy (dyadicCutoff₀_eq_zero_of_norm_ge (le_of_not_ge hgt))

lemma hasCompactSupport_dyadicCutoff₀ : HasCompactSupport (dyadicCutoff₀ (d := d)) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝᵈ) 4) ?_
  intro y hy
  have h := tsupport_dyadicCutoff₀_subset (subset_closure hy)
  simpa [mem_closedBall, dist_zero_right] using h.2

/-- Uniform bound on all `n`-th Fréchet derivatives of `dyadicCutoff₀`, depending only on `d, n`. -/
lemma exists_bound_iteratedFDeriv_dyadicCutoff₀ (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝᵈ, ‖iteratedFDeriv ℝ n (dyadicCutoff₀ (d := d)) y‖ ≤ B := by
  have hcont : Continuous (fun y : ℝᵈ ↦ ‖iteratedFDeriv ℝ n (dyadicCutoff₀ (d := d)) y‖) :=
    (contDiff_dyadicCutoff₀.continuous_iteratedFDeriv
      (by simp : (n : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).norm
  have hcomp : IsCompact (closedBall (0 : ℝᵈ) 4) := isCompact_closedBall 0 4
  have hne : (closedBall (0 : ℝᵈ) 4).Nonempty := ⟨0, mem_closedBall_self (by norm_num)⟩
  obtain ⟨y₀, _, hy₀⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  refine ⟨max 0 ‖iteratedFDeriv ℝ n (dyadicCutoff₀ (d := d)) y₀‖, le_max_left _ _, fun y ↦ ?_⟩
  by_cases hy : y ∈ closedBall (0 : ℝᵈ) 4
  · exact (hy₀ hy).trans (le_max_right _ _)
  · have hnot : y ∉ tsupport (dyadicCutoff₀ (d := d)) := by
      intro hmem
      have h4 := (tsupport_dyadicCutoff₀_subset hmem).2
      exact hy (by simpa [mem_closedBall, dist_zero_right] using h4)
    have hzero : iteratedFDeriv ℝ n (dyadicCutoff₀ (d := d)) y = 0 := by
      by_contra hne0
      exact hnot (support_iteratedFDeriv_subset n hne0)
    rw [hzero, norm_zero]
    exact le_max_left _ _

/-- Base unit-scale smooth normalized mollifier `φ₀` on `ℝᵈ`, supported in `ball 0 1`. -/
noncomputable def mollifierBump : ContDiffBump (0 : ℝᵈ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- Base normalized mollifier `φ₀ : ℝᵈ → ℝ` (`∫ φ₀ = 1`, `φ₀ ≥ 0`, `support φ₀ = ball 0 1`). -/
noncomputable def mollifier₀ : ℝᵈ → ℝ :=
  mollifierBump.normed volume

/-- Rescaled mollifier `φ_ρ(z) = ρ⁻ᵈ φ₀(ρ⁻¹ • z)` at scale `ρ > 0`. -/
noncomputable def mollifier (ρ : ℝ) (z : ℝᵈ) : ℝ :=
  (ρ ^ d)⁻¹ * mollifier₀ (ρ⁻¹ • z)

lemma contDiff_mollifier₀ : ContDiff ℝ (⊤ : ℕ∞) (mollifier₀ (d := d)) :=
  mollifierBump.contDiff_normed

lemma hasCompactSupport_mollifier₀ : HasCompactSupport (mollifier₀ (d := d)) :=
  mollifierBump.hasCompactSupport_normed

lemma mollifier₀_nonneg (z : ℝᵈ) : 0 ≤ mollifier₀ z :=
  mollifierBump.nonneg_normed z

lemma integral_mollifier₀ : ∫ z : ℝᵈ, mollifier₀ z = 1 :=
  mollifierBump.integral_normed

lemma support_mollifier₀ : Function.support (mollifier₀ (d := d)) = ball (0 : ℝᵈ) 1 :=
  mollifierBump.support_normed_eq

lemma contDiff_mollifier (ρ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (mollifier (d := d) ρ) :=
  contDiff_const.mul (contDiff_mollifier₀.comp (contDiff_id.const_smul ρ⁻¹))

lemma mollifier_nonneg {ρ : ℝ} (hρ : 0 < ρ) (z : ℝᵈ) : 0 ≤ mollifier ρ z :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg hρ.le d)) (mollifier₀_nonneg _)

lemma support_mollifier_subset {ρ : ℝ} (hρ : 0 < ρ) :
    Function.support (mollifier (d := d) ρ) ⊆ ball (0 : ℝᵈ) ρ := by
  intro z hz
  rw [Function.mem_support, mollifier] at hz
  have h0 : mollifier₀ (ρ⁻¹ • z) ≠ 0 := right_ne_zero_of_mul hz
  have hball : ρ⁻¹ • z ∈ ball (0 : ℝᵈ) 1 := by
    rwa [← support_mollifier₀, Function.mem_support]
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ] at hball
  rw [mem_ball_zero_iff]
  have := mul_lt_mul_of_pos_left hball hρ
  rwa [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul, mul_one] at this

lemma hasCompactSupport_mollifier {ρ : ℝ} (hρ : 0 < ρ) :
    HasCompactSupport (mollifier (d := d) ρ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ρ)
    ((support_mollifier_subset hρ).trans ball_subset_closedBall)

lemma integral_mollifier {ρ : ℝ} (hρ : 0 < ρ) : ∫ z : ℝᵈ, mollifier ρ z = 1 := by
  simp only [mollifier]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume mollifier₀ hρ.le,
    finrank_euclideanSpace_fin, smul_eq_mul, integral_mollifier₀, mul_one,
    inv_mul_cancel₀ (pow_pos hρ d).ne']

lemma integrable_norm_iteratedFDeriv_mollifier₀ (n : ℕ) :
    Integrable (fun z : ℝᵈ ↦ ‖iteratedFDeriv ℝ n (mollifier₀ (d := d)) z‖) volume := by
  have hcont : Continuous (fun z : ℝᵈ ↦ ‖iteratedFDeriv ℝ n (mollifier₀ (d := d)) z‖) :=
    (contDiff_mollifier₀.continuous_iteratedFDeriv
      (by simp : (n : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).norm
  have hcs : HasCompactSupport (fun z : ℝᵈ ↦ ‖iteratedFDeriv ℝ n (mollifier₀ (d := d)) z‖) := by
    refine HasCompactSupport.of_support_subset_isCompact hasCompactSupport_mollifier₀ ?_
    intro z hz
    rw [Function.mem_support, norm_ne_zero_iff] at hz
    exact support_iteratedFDeriv_subset n hz
  exact hcont.integrable_of_hasCompactSupport hcs

lemma integral_norm_iteratedFDeriv_mollifier {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    ∫ z : ℝᵈ, ‖iteratedFDeriv ℝ n (mollifier (d := d) ρ) z‖ =
      ρ⁻¹ ^ n * ∫ w : ℝᵈ, ‖iteratedFDeriv ℝ n (mollifier₀ (d := d)) w‖ := by
  have hderiv : ∀ z : ℝᵈ,
      ‖iteratedFDeriv ℝ n (mollifier (d := d) ρ) z‖ =
        (ρ ^ d)⁻¹ * ρ⁻¹ ^ n * ‖iteratedFDeriv ℝ n (mollifier₀ (d := d)) (ρ⁻¹ • z)‖ := by
    intro z
    have hcomp_cd : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝᵈ ↦ mollifier₀ (ρ⁻¹ • u)) :=
      contDiff_mollifier₀.comp (contDiff_id.const_smul ρ⁻¹)
    have h1 : iteratedFDeriv ℝ n (mollifier (d := d) ρ) z =
        (ρ ^ d)⁻¹ • iteratedFDeriv ℝ n (fun u : ℝᵈ ↦ mollifier₀ (ρ⁻¹ • u)) z := by
      have hsm : (mollifier (d := d) ρ) =
          (ρ ^ d)⁻¹ • (fun u : ℝᵈ ↦ mollifier₀ (ρ⁻¹ • u)) := rfl
      rw [hsm]
      exact iteratedFDeriv_const_smul_apply
        (hcomp_cd.contDiffAt.of_le (by simp : (n : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))
    have h2 : iteratedFDeriv ℝ n (fun u : ℝᵈ ↦ mollifier₀ (ρ⁻¹ • u)) z =
        (ρ⁻¹) ^ n • iteratedFDeriv ℝ n (mollifier₀ (d := d)) (ρ⁻¹ • z) :=
      congrFun (iteratedFDeriv_comp_const_smul ρ⁻¹
        (contDiff_mollifier₀.of_le (by simp : (n : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))) z
    rw [h1, h2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hρ.le d)),
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hρ.le) n), mul_assoc]
  simp_rw [hderiv]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume
      (fun w : ℝᵈ ↦ ‖iteratedFDeriv ℝ n (mollifier₀ (d := d)) w‖) hρ.le,
    finrank_euclideanSpace_fin, smul_eq_mul]
  have hρd_ne : ρ ^ d ≠ 0 := (pow_pos hρ d).ne'
  field_simp [hρd_ne]

private lemma integrable_smul_comp_sub {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : ℝᵈ → ℝ} {h : ℝᵈ → E'} (hf : LocallyIntegrable f volume)
    (hch : HasCompactSupport h) (hh : Continuous h) (x : ℝᵈ) :
    Integrable (fun t : ℝᵈ ↦ f t • h (x - t)) volume := by
  have hcomp_t : IsCompact (tsupport h) := hch
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ y : ℝᵈ, ‖h y‖ ≤ C := by
    by_cases hne : (tsupport h).Nonempty
    · obtain ⟨y₀, _, hy₀⟩ := hcomp_t.exists_isMaxOn hne hh.norm.continuousOn
      refine ⟨max 0 ‖h y₀‖, fun y ↦ ?_⟩
      by_cases hy : y ∈ tsupport h
      · exact (hy₀ hy).trans (le_max_right _ _)
      · have h0 : h y = 0 := by
          by_contra hne0
          exact hy (subset_closure hne0)
        rw [h0, norm_zero]
        exact le_max_left _ _
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨0, fun y ↦ ?_⟩
      have h0 : h y = 0 := by
        by_contra hne0
        have : y ∈ tsupport h := subset_closure hne0
        rw [hne] at this
        exact this
      rw [h0, norm_zero]
  let K : Set ℝᵈ := (fun z : ℝᵈ ↦ x - z) '' tsupport h
  have hK : IsCompact K := hcomp_t.image (continuous_const.sub continuous_id)
  have hint_dom : Integrable (K.indicator (fun t : ℝᵈ ↦ ‖f t‖ * C)) volume :=
    (integrable_indicator_iff hK.measurableSet).mpr
      ((hf.integrableOn_isCompact hK).norm.mul_const C)
  have haesm : AEStronglyMeasurable (fun t : ℝᵈ ↦ f t • h (x - t)) volume :=
    hf.aestronglyMeasurable.smul (hh.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  refine hint_dom.mono' haesm (Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ K
  · simp only [Set.indicator_of_mem ht, norm_smul]
    exact mul_le_mul_of_nonneg_left (hC (x - t)) (norm_nonneg _)
  · simp only [Set.indicator_of_notMem ht]
    have h0 : h (x - t) = 0 := by
      by_contra hne0
      apply ht
      exact ⟨x - t, subset_closure hne0, sub_sub_cancel x t⟩
    rw [h0, smul_zero, norm_zero]

private lemma comp_integral_smul_comp_sub {E' G : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [CompleteSpace E'] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {f : ℝᵈ → ℝ} {h : ℝᵈ → E'} (hf : LocallyIntegrable f volume)
    (hch : HasCompactSupport h) (hh : Continuous h) (e : E' →L[ℝ] G) (x : ℝᵈ) :
    e (∫ t : ℝᵈ, f t • h (x - t)) = ∫ t : ℝᵈ, f t • e (h (x - t)) := by
  have hint := integrable_smul_comp_sub hf hch hh x
  rw [← e.integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ map_smul e (f t) _)

private lemma comp_fderiv_convolution_lsmul_right {M G : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M] [CompleteSpace M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {f : ℝᵈ → ℝ} {h : ℝᵈ → M} (hf : LocallyIntegrable f volume)
    (hch : HasCompactSupport h) (hh : ContDiff ℝ (1 : ℕ∞) h)
    (e : (ℝᵈ →L[ℝ] M) →L[ℝ] G) (x : ℝᵈ) :
    e (fderiv ℝ (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x) =
      (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (e ∘ fderiv ℝ h)) x := by
  set L : ℝ →L[ℝ] M →L[ℝ] M := ContinuousLinearMap.lsmul ℝ ℝ
  have hfderiv := hch.hasFDerivAt_convolution_right L hf hh x
  rw [hfderiv.fderiv]
  have hpre_fun : (fun t : ℝᵈ ↦ (L.precompR ℝᵈ) (f t) (fderiv ℝ h (x - t))) =
      (fun t : ℝᵈ ↦ f t • fderiv ℝ h (x - t)) := by
    ext t v; rfl
  change e (∫ t : ℝᵈ, (L.precompR ℝᵈ) (f t) (fderiv ℝ h (x - t))) =
    ∫ t : ℝᵈ, f t • e (fderiv ℝ h (x - t))
  rw [hpre_fun]
  exact comp_integral_smul_comp_sub hf (hch.fderiv ℝ) (hh.continuous_fderiv one_ne_zero) e x

/-- Exact commutation of `iteratedFDeriv` with scalar convolution `f ⋆[lsmul, volume] g`. -/
theorem iteratedFDeriv_convolution_lsmul_right {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F]
    {f : ℝᵈ → ℝ} {g : ℝᵈ → F} (hf : LocallyIntegrable f volume)
    (hcg : HasCompactSupport g) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∀ (n : ℕ) (x : ℝᵈ),
      iteratedFDeriv ℝ n (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x =
        (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] iteratedFDeriv ℝ n g) x := by
  intro n
  induction n with
  | zero =>
    intro x
    set e₀ : F →L[ℝ] (ℝᵈ [×0]→L[ℝ] F) :=
      (continuousMultilinearCurryFin0 ℝ ℝᵈ F).symm.toLinearIsometry.toContinuousLinearMap
    have h0 : iteratedFDeriv ℝ 0 (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x =
        e₀ ((f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x) := by
      rw [iteratedFDeriv_zero_eq_comp]; rfl
    have hg0 : iteratedFDeriv ℝ 0 g = fun y ↦ e₀ (g y) := by
      ext y m; rw [iteratedFDeriv_zero_eq_comp]; rfl
    rw [h0, hg0]
    change e₀ (∫ t : ℝᵈ, f t • g (x - t)) = ∫ t : ℝᵈ, f t • e₀ (g (x - t))
    exact comp_integral_smul_comp_sub hf hcg hg.continuous e₀ x
  | succ n ih =>
    intro x
    have hfn : iteratedFDeriv ℝ n (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) =
        f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] iteratedFDeriv ℝ n g := funext ih
    have hcg_n : HasCompactSupport (iteratedFDeriv ℝ n g) :=
      HasCompactSupport.of_support_subset_isCompact hcg (support_iteratedFDeriv_subset n)
    have hg_n : ContDiff ℝ (1 : ℕ∞) (iteratedFDeriv ℝ n g) := by
      have hinf : ContDiff ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ n g) := by
        rw [contDiff_infty]
        intro m
        exact hg.iteratedFDeriv_right (by simp)
      exact hinf.of_le (WithTop.coe_le_coe.mpr le_top)
    set e : (ℝᵈ →L[ℝ] (ℝᵈ [×n]→L[ℝ] F)) →L[ℝ] (ℝᵈ [×(n + 1)]→L[ℝ] F) :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ ℝᵈ)
        F).symm.toLinearIsometry.toContinuousLinearMap
    have hstep := comp_fderiv_convolution_lsmul_right hf hcg_n hg_n e x
    have hlhs : iteratedFDeriv ℝ (n + 1) (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x =
        e (fderiv ℝ (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] iteratedFDeriv ℝ n g) x) := by
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hfn]; rfl
    have hrhs : e ∘ fderiv ℝ (iteratedFDeriv ℝ n g) = iteratedFDeriv ℝ (n + 1) g := by
      ext y m; rw [iteratedFDeriv_succ_eq_comp_left]; rfl
    rw [hlhs, hstep, hrhs]

/-- Smooth indicator of the `2ρ`-thickening of `Y`, mollified at scale `ρ`:
`g_{ρ, Y} = 1_{thickening (2ρ) Y} ⋆ φ_ρ`. -/
noncomputable def smoothThickIndicator (ρ : ℝ) (Y : Set ℝᵈ) : ℝᵈ → ℝ :=
  ((thickening (2 * ρ) Y).indicator (fun _ : ℝᵈ ↦ (1 : ℝ))) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
    mollifier ρ

lemma locallyIntegrable_indicator_thickening (ρ : ℝ) (Y : Set ℝᵈ) :
    LocallyIntegrable ((thickening (2 * ρ) Y).indicator (fun _ : ℝᵈ ↦ (1 : ℝ))) volume := by
  have hmeas : MeasurableSet (thickening (2 * ρ) Y) := isOpen_thickening.measurableSet
  exact (locallyIntegrable_const (1 : ℝ)).indicator hmeas

lemma contDiff_smoothThickIndicator {ρ : ℝ} (hρ : 0 < ρ) (Y : Set ℝᵈ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothThickIndicator ρ Y) :=
  (hasCompactSupport_mollifier hρ).contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (locallyIntegrable_indicator_thickening ρ Y) (contDiff_mollifier ρ)

lemma smoothThickIndicator_nonneg {ρ : ℝ} (hρ : 0 < ρ) (Y : Set ℝᵈ) (x : ℝᵈ) :
    0 ≤ smoothThickIndicator ρ Y x := by
  refine integral_nonneg fun t ↦ ?_
  change 0 ≤ (thickening (2 * ρ) Y).indicator (fun _ : ℝᵈ ↦ (1 : ℝ)) t * mollifier ρ (x - t)
  refine mul_nonneg ?_ (mollifier_nonneg hρ _)
  by_cases ht : t ∈ thickening (2 * ρ) Y <;> simp [ht]

lemma smoothThickIndicator_le_one {ρ : ℝ} (hρ : 0 < ρ) (Y : Set ℝᵈ) (x : ℝᵈ) :
    smoothThickIndicator ρ Y x ≤ 1 := by
  have hint1 : Integrable (fun t : ℝᵈ ↦
      ((thickening (2 * ρ) Y).indicator (fun _ : ℝᵈ ↦ (1 : ℝ)) t) • mollifier ρ (x - t)) volume :=
    (hasCompactSupport_mollifier hρ).convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (locallyIntegrable_indicator_thickening ρ Y) (contDiff_mollifier ρ).continuous x
  have hint2 : Integrable (fun t : ℝᵈ ↦ mollifier ρ (x - t)) volume := by
    have h0 : Integrable (mollifier (d := d) ρ) volume :=
      (contDiff_mollifier ρ).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_mollifier hρ)
    exact h0.comp_sub_left x
  calc smoothThickIndicator ρ Y x
      ≤ ∫ t : ℝᵈ, mollifier ρ (x - t) := by
        refine integral_mono hint1 hint2 fun t ↦ ?_
        change (thickening (2 * ρ) Y).indicator (fun _ : ℝᵈ ↦ (1 : ℝ)) t * mollifier ρ (x - t) ≤
          mollifier ρ (x - t)
        by_cases ht : t ∈ thickening (2 * ρ) Y
        · simp [ht]
        · simp [ht, mollifier_nonneg hρ]
    _ = ∫ z : ℝᵈ, mollifier ρ z := MeasureTheory.integral_sub_left_eq_self (mollifier ρ) volume x
    _ = 1 := integral_mollifier hρ

lemma smoothThickIndicator_eq_one_of_mem {ρ : ℝ} (hρ : 0 < ρ) {Y : Set ℝᵈ} {x : ℝᵈ} (hx : x ∈ Y) :
    smoothThickIndicator ρ Y x = 1 := by
  have heq : ∀ t : ℝᵈ,
      ((thickening (2 * ρ) Y).indicator (fun _ : ℝᵈ ↦ (1 : ℝ)) t) • mollifier ρ (x - t) =
        mollifier ρ (x - t) := by
    intro t
    by_cases hzero : mollifier ρ (x - t) = 0
    · simp [hzero]
    · have hball : x - t ∈ ball (0 : ℝᵈ) ρ := support_mollifier_subset hρ hzero
      have ht_mem : t ∈ thickening (2 * ρ) Y := by
        rw [mem_thickening_iff]
        refine ⟨x, hx, ?_⟩
        rw [dist_comm, dist_eq_norm]
        have hlt : ‖x - t‖ < ρ := by simpa [mem_ball_zero_iff] using hball
        linarith
      simp [ht_mem]
  calc smoothThickIndicator ρ Y x
      = ∫ t : ℝᵈ, mollifier ρ (x - t) := by
        change ∫ t : ℝᵈ, ((thickening (2 * ρ) Y).indicator (fun _ : ℝᵈ ↦ (1 : ℝ)) t) •
            mollifier ρ (x - t) = _
        simp_rw [heq]
    _ = ∫ z : ℝᵈ, mollifier ρ z := MeasureTheory.integral_sub_left_eq_self (mollifier ρ) volume x
    _ = 1 := integral_mollifier hρ

lemma smoothThickIndicator_eq_zero_of_not_mem {ρ : ℝ} (hρ : 0 < ρ) {Y : Set ℝᵈ} {x : ℝᵈ}
    (hx : x ∉ thickening (3 * ρ) Y) :
    smoothThickIndicator ρ Y x = 0 := by
  have heq : ∀ t : ℝᵈ,
      ((thickening (2 * ρ) Y).indicator (fun _ : ℝᵈ ↦ (1 : ℝ)) t) • mollifier ρ (x - t) = 0 := by
    intro t
    by_cases hzero : mollifier ρ (x - t) = 0
    · simp [hzero]
    · have hball : x - t ∈ ball (0 : ℝᵈ) ρ := support_mollifier_subset hρ hzero
      have hdist_xt : dist x t < ρ := by
        rw [dist_eq_norm]; simpa [mem_ball_zero_iff] using hball
      have ht_not : t ∉ thickening (2 * ρ) Y := by
        intro ht
        rw [mem_thickening_iff] at ht
        obtain ⟨y, hyY, hdy⟩ := ht
        apply hx
        rw [mem_thickening_iff]
        exact ⟨y, hyY, by linarith [dist_triangle x t y]⟩
      simp [ht_not]
  change ∫ t : ℝᵈ, ((thickening (2 * ρ) Y).indicator (fun _ : ℝᵈ ↦ (1 : ℝ)) t) •
      mollifier ρ (x - t) = 0
  simp_rw [heq]
  exact integral_zero _ _

/-- Uniform `n`-th derivative bound for `smoothThickIndicator`: `O(ρ⁻ⁿ)` with constant depending
only on `d` and `n`. -/
theorem norm_iteratedFDeriv_smoothThickIndicator_le {ρ : ℝ} (hρ : 0 < ρ) (Y : Set ℝᵈ)
    (n : ℕ) (x : ℝᵈ) :
    ‖iteratedFDeriv ℝ n (smoothThickIndicator ρ Y) x‖ ≤
      (∫ w : ℝᵈ, ‖iteratedFDeriv ℝ n (mollifier₀ (d := d)) w‖) * ρ⁻¹ ^ n := by
  rw [smoothThickIndicator,
    iteratedFDeriv_convolution_lsmul_right (locallyIntegrable_indicator_thickening ρ Y)
      (hasCompactSupport_mollifier hρ) (contDiff_mollifier ρ)]
  have hint_norm : Integrable
      (fun t : ℝᵈ ↦ ‖iteratedFDeriv ℝ n (mollifier (d := d) ρ) (x - t)‖) volume := by
    have h0 : Integrable (fun z : ℝᵈ ↦ ‖iteratedFDeriv ℝ n (mollifier (d := d) ρ) z‖) volume := by
      have hcont : Continuous (fun z : ℝᵈ ↦ ‖iteratedFDeriv ℝ n (mollifier (d := d) ρ) z‖) :=
        ((contDiff_mollifier ρ).continuous_iteratedFDeriv
          (by simp : (n : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).norm
      have hcs : HasCompactSupport
          (fun z : ℝᵈ ↦ ‖iteratedFDeriv ℝ n (mollifier (d := d) ρ) z‖) := by
        refine HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_mollifier hρ) ?_
        intro z hz
        rw [Function.mem_support, norm_ne_zero_iff] at hz
        exact support_iteratedFDeriv_subset n hz
      exact hcont.integrable_of_hasCompactSupport hcs
    exact h0.comp_sub_left x
  have hint_lhs : Integrable (fun t : ℝᵈ ↦
      ‖((thickening (2 * ρ) Y).indicator (fun _ : ℝᵈ ↦ (1 : ℝ)) t) •
        iteratedFDeriv ℝ n (mollifier (d := d) ρ) (x - t)‖) volume := by
    have hcs_n : HasCompactSupport (iteratedFDeriv ℝ n (mollifier (d := d) ρ)) :=
      HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_mollifier hρ)
        (support_iteratedFDeriv_subset n)
    have hcont_n : Continuous (iteratedFDeriv ℝ n (mollifier (d := d) ρ)) :=
      (contDiff_mollifier ρ).continuous_iteratedFDeriv
        (by simp : (n : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
    exact (hcs_n.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (locallyIntegrable_indicator_thickening ρ Y) hcont_n x).norm
  calc ‖∫ t : ℝᵈ, ((thickening (2 * ρ) Y).indicator (fun _ : ℝᵈ ↦ (1 : ℝ)) t) •
          iteratedFDeriv ℝ n (mollifier (d := d) ρ) (x - t)‖
      ≤ ∫ t : ℝᵈ, ‖((thickening (2 * ρ) Y).indicator (fun _ : ℝᵈ ↦ (1 : ℝ)) t) •
          iteratedFDeriv ℝ n (mollifier (d := d) ρ) (x - t)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝᵈ, ‖iteratedFDeriv ℝ n (mollifier (d := d) ρ) (x - t)‖ := by
        refine integral_mono hint_lhs hint_norm fun t ↦ ?_
        rw [norm_smul]
        by_cases ht : t ∈ thickening (2 * ρ) Y <;> simp [ht]
    _ = ∫ z : ℝᵈ, ‖iteratedFDeriv ℝ n (mollifier (d := d) ρ) z‖ :=
        MeasureTheory.integral_sub_left_eq_self
          (fun z ↦ ‖iteratedFDeriv ℝ n (mollifier (d := d) ρ) z‖) volume x
    _ = (∫ w : ℝᵈ, ‖iteratedFDeriv ℝ n (mollifier₀ (d := d)) w‖) * ρ⁻¹ ^ n := by
        rw [integral_norm_iteratedFDeriv_mollifier hρ n, mul_comm]

/-! ### 3. Coordinate-free Kohn–Nirenberg Beurling–Malliavin weight predicate -/

/-- Japanese bracket `⟨x⟩ = √(1 + ‖x‖²)`. -/
noncomputable def japBracket (x : ℝᵈ) : ℝ :=
  Real.sqrt (1 + ‖x‖ ^ 2)

lemma one_le_japBracket (x : ℝᵈ) : 1 ≤ japBracket x := by
  rw [japBracket]
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [norm_nonneg x])

lemma japBracket_pos (x : ℝᵈ) : 0 < japBracket x :=
  lt_of_lt_of_le zero_lt_one (one_le_japBracket x)

lemma norm_le_japBracket (x : ℝᵈ) : ‖x‖ ≤ japBracket x := by
  rw [japBracket]
  calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ ≤ Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)

lemma japBracket_le_two_mul_norm {x : ℝᵈ} (hx : 1 ≤ ‖x‖) : japBracket x ≤ 2 * ‖x‖ := by
  rw [japBracket, ← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 2 * ‖x‖)]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- Radial dyadic average `G(x) = ∫_{1/2}^2 |ω(s • x)| ds` (Cohen, eq. (1.9)). -/
noncomputable def weightRadialAvg (ω : ℝᵈ → ℝ) (x : ℝᵈ) : ℝ :=
  ∫ s in (1 / 2 : ℝ)..2, |ω (s • x)|

/-- Radial supremum `G*(r) = sup_{‖x‖ = r} G(x)` (Cohen, eq. (1.10)). -/
noncomputable def weightRadialSup (ω : ℝᵈ → ℝ) (r : ℝ) : ℝ :=
  sSup (weightRadialAvg ω '' sphere (0 : ℝᵈ) r)

lemma weightRadialAvg_nonneg (ω : ℝᵈ → ℝ) (x : ℝᵈ) : 0 ≤ weightRadialAvg ω x :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ abs_nonneg _

lemma continuous_weightRadialAvg {ω : ℝᵈ → ℝ} (hω : Continuous ω) :
    Continuous (weightRadialAvg ω) := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  have hcont2 : Continuous (fun p : ℝ × ℝᵈ ↦ |ω (p.1 • p.2)|) :=
    (hω.comp (continuous_fst.smul continuous_snd)).abs
  have hcomp : IsCompact (Icc (1 / 2 : ℝ) 2 ×ˢ closedBall x₀ 1) :=
    isCompact_Icc.prod (isCompact_closedBall x₀ 1)
  have huc := hcomp.uniformContinuousOn_of_continuous hcont2.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (by positivity)
  refine ⟨min (min δ 1) 1, lt_min (lt_min hδ_pos zero_lt_one) zero_lt_one, fun x hx ↦ ?_⟩
  have hx_lt1 : dist x x₀ < 1 := lt_of_lt_of_le hx (min_le_right _ _)
  have hx_ltδ : dist x x₀ < δ := lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_left _ _))
  rw [Real.dist_eq, weightRadialAvg, weightRadialAvg, ← intervalIntegral.integral_sub]
  · have hle : |∫ s in (1 / 2 : ℝ)..2, (|ω (s • x)| - |ω (s • x₀)|)| ≤
        (ε / 2) * |2 - (1 / 2 : ℝ)| := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      have hs_ioc : s ∈ Ioc (1 / 2 : ℝ) 2 := by
        rwa [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hs
      have hsI : s ∈ Icc (1 / 2 : ℝ) 2 := Set.Ioc_subset_Icc_self hs_ioc
      have hp1 : (s, x) ∈ Icc (1 / 2 : ℝ) 2 ×ˢ closedBall x₀ 1 :=
        ⟨hsI, mem_closedBall.mpr hx_lt1.le⟩
      have hp0 : (s, x₀) ∈ Icc (1 / 2 : ℝ) 2 ×ˢ closedBall x₀ 1 :=
        ⟨hsI, mem_closedBall_self zero_le_one⟩
      have hdp : dist (s, x) (s, x₀) < δ := by
        simpa [Prod.dist_eq, dist_self] using hx_ltδ
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact (hδ (s, x) hp1 (s, x₀) hp0 hdp).le
    have habs : |(2 : ℝ) - 1 / 2| = 3 / 2 := by norm_num
    rw [habs] at hle
    linarith
  · exact ((hω.comp (continuous_id.smul continuous_const)).abs).intervalIntegrable _ _
  · exact ((hω.comp (continuous_id.smul continuous_const)).abs).intervalIntegrable _ _

lemma sphere_eq_image_unitSphere {r : ℝ} (hr : 0 < r) :
    sphere (0 : ℝᵈ) r = (fun v : ℝᵈ ↦ r • v) '' sphere (0 : ℝᵈ) 1 := by
  ext x
  simp only [mem_sphere_zero_iff_norm, mem_image]
  constructor
  · intro hx
    refine ⟨r⁻¹ • x, ?_, smul_inv_smul₀ hr.ne' x⟩
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, hx, inv_mul_cancel₀ hr.ne']
  · rintro ⟨v, hv, rfl⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hv, mul_one]

lemma unitSphere_nonempty (hd : 1 ≤ d) : (sphere (0 : ℝᵈ) 1).Nonempty :=
  ⟨EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), by simp⟩

lemma weightRadialSup_eq_unitSphere {ω : ℝᵈ → ℝ} {r : ℝ} (hr : 0 < r) :
    weightRadialSup ω r = sSup ((fun v : ℝᵈ ↦ weightRadialAvg ω (r • v)) '' sphere (0 : ℝᵈ) 1) := by
  rw [weightRadialSup, sphere_eq_image_unitSphere hr, ← Set.image_comp]
  rfl

lemma weightRadialSup_nonneg (hd : 1 ≤ d) {ω : ℝᵈ → ℝ} (hω : Continuous ω) {r : ℝ} (hr : 0 < r) :
    0 ≤ weightRadialSup ω r := by
  rw [weightRadialSup_eq_unitSphere hr]
  obtain ⟨v₀, hv₀⟩ := unitSphere_nonempty (d := d) hd
  have hcont_v : Continuous (fun v : ℝᵈ ↦ weightRadialAvg ω (r • v)) :=
    (continuous_weightRadialAvg hω).comp (continuous_const_smul r)
  have hbdd : BddAbove ((fun v : ℝᵈ ↦ weightRadialAvg ω (r • v)) '' sphere (0 : ℝᵈ) 1) :=
    ((isCompact_sphere (0 : ℝᵈ) 1).image hcont_v).bddAbove
  exact le_trans (weightRadialAvg_nonneg ω (r • v₀)) (le_csSup hbdd ⟨v₀, hv₀, rfl⟩)

lemma weightRadialSup_le_of_forall (hd : 1 ≤ d) {ω : ℝᵈ → ℝ} {r B : ℝ} (hr : 0 < r)
    (hB : ∀ v ∈ sphere (0 : ℝᵈ) 1, weightRadialAvg ω (r • v) ≤ B) :
    weightRadialSup ω r ≤ B := by
  rw [weightRadialSup_eq_unitSphere hr]
  obtain ⟨v₀, hv₀⟩ := unitSphere_nonempty (d := d) hd
  refine csSup_le ⟨weightRadialAvg ω (r • v₀), v₀, hv₀, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  exact hB v hv

lemma continuousOn_weightRadialSup (hd : 1 ≤ d) {ω : ℝᵈ → ℝ} (hω : Continuous ω) :
    ContinuousOn (weightRadialSup ω) (Ioi 0) := by
  rw [Metric.continuousOn_iff]
  intro r₀ hr₀ ε hε
  have hr₀_pos : 0 < r₀ := hr₀
  let a : ℝ := r₀ / 2
  let b : ℝ := r₀ + 1
  have hcomp : IsCompact (Icc a b ×ˢ sphere (0 : ℝᵈ) 1) :=
    isCompact_Icc.prod (isCompact_sphere 0 1)
  have hcont : Continuous (fun p : ℝ × ℝᵈ ↦ weightRadialAvg ω (p.1 • p.2)) :=
    (continuous_weightRadialAvg hω).comp (continuous_fst.smul continuous_snd)
  have huc := hcomp.uniformContinuousOn_of_continuous hcont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (by positivity)
  refine ⟨min (min δ (r₀ / 2)) 1, lt_min (lt_min hδ_pos (by positivity)) zero_lt_one,
    fun r hr hdist ↦ ?_⟩
  have hr_pos : 0 < r := hr
  have hr_Icc : r ∈ Icc a b := by
    rw [Real.dist_eq, abs_lt] at hdist
    have h1 : |r - r₀| < r₀ / 2 := lt_of_lt_of_le (abs_lt.mpr hdist)
      ((min_le_left _ _).trans (min_le_right _ _))
    have h2 : |r - r₀| < 1 := lt_of_lt_of_le (abs_lt.mpr hdist) (min_le_right _ _)
    rw [abs_lt] at h1 h2
    exact ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
  have hr₀_Icc : r₀ ∈ Icc a b := ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
  have hdist_δ : dist r r₀ < δ :=
    lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_left _ _))
  have hpt : ∀ v ∈ sphere (0 : ℝᵈ) 1,
      |weightRadialAvg ω (r • v) - weightRadialAvg ω (r₀ • v)| ≤ ε / 2 := by
    intro v hv
    have hdp : dist (r, v) (r₀, v) < δ := by
      simpa [Prod.dist_eq, dist_self] using hdist_δ
    exact (hδ (r, v) ⟨hr_Icc, hv⟩ (r₀, v) ⟨hr₀_Icc, hv⟩ hdp).le
  have hbdd_r : BddAbove ((fun v : ℝᵈ ↦ weightRadialAvg ω (r • v)) '' sphere (0 : ℝᵈ) 1) :=
    ((isCompact_sphere (0 : ℝᵈ) 1).image
      ((continuous_weightRadialAvg hω).comp (continuous_const_smul r))).bddAbove
  have hbdd_r0 : BddAbove ((fun v : ℝᵈ ↦ weightRadialAvg ω (r₀ • v)) '' sphere (0 : ℝᵈ) 1) :=
    ((isCompact_sphere (0 : ℝᵈ) 1).image
      ((continuous_weightRadialAvg hω).comp (continuous_const_smul r₀))).bddAbove
  have hle1 : weightRadialSup ω r ≤ weightRadialSup ω r₀ + ε / 2 := by
    refine weightRadialSup_le_of_forall hd hr_pos fun v hv ↦ ?_
    have h1 := (abs_le.mp (hpt v hv)).2
    have h2 : weightRadialAvg ω (r₀ • v) ≤ weightRadialSup ω r₀ := by
      rw [weightRadialSup_eq_unitSphere hr₀_pos]
      exact le_csSup hbdd_r0 ⟨v, hv, rfl⟩
    linarith
  have hle2 : weightRadialSup ω r₀ ≤ weightRadialSup ω r + ε / 2 := by
    refine weightRadialSup_le_of_forall hd hr₀_pos fun v hv ↦ ?_
    have h1 := (abs_le.mp (hpt v hv)).1
    have h2 : weightRadialAvg ω (r • v) ≤ weightRadialSup ω r := by
      rw [weightRadialSup_eq_unitSphere hr_pos]
      exact le_csSup hbdd_r ⟨v, hv, rfl⟩
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma integrableOn_weightRadialSup_div_of_support_subset (hd : 1 ≤ d) {ω : ℝᵈ → ℝ}
    (hω : Continuous ω) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ x : ℝᵈ, R ≤ ‖x‖ → ω x = 0) :
    IntegrableOn (fun r : ℝ ↦ weightRadialSup ω r / (1 + r ^ 2)) (Ioi 0) volume := by
  have hzero_big : ∀ r : ℝ, 2 * R < r → weightRadialSup ω r = 0 := by
    intro r hr
    have hr_pos : 0 < r := by linarith
    refine le_antisymm ?_ (weightRadialSup_nonneg hd hω hr_pos)
    refine weightRadialSup_le_of_forall hd hr_pos fun v hv ↦ ?_
    have hv_norm : ‖v‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hv
    have havg : weightRadialAvg ω (r • v) = 0 := by
      rw [weightRadialAvg]
      refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans intervalIntegral.integral_zero
      rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hs
      have hnorm : R ≤ ‖s • r • v‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (by linarith [hs.1]), abs_of_pos hr_pos, hv_norm, mul_one]
        nlinarith [hs.1]
      rw [hsupp _ hnorm, abs_zero]
    linarith
  have hcont_Icc : ContinuousOn (fun r : ℝ ↦ weightRadialSup ω r / (1 + r ^ 2)) (Ioi 0) :=
    (continuousOn_weightRadialSup hd hω).div
      (continuous_const.add (continuous_pow 2)).continuousOn
      fun r _ ↦ by positivity
  -- Bound `weightRadialSup ω r` uniformly on `(0, 2R]` by a constant `M`.
  have hcomp : IsCompact (closedBall (0 : ℝᵈ) (4 * R)) := isCompact_closedBall 0 (4 * R)
  have hne : (closedBall (0 : ℝᵈ) (4 * R)).Nonempty := ⟨0, mem_closedBall_self (by positivity)⟩
  obtain ⟨x₀, _, hx₀⟩ := hcomp.exists_isMaxOn hne hω.abs.continuousOn
  let M : ℝ := max 0 |ω x₀|
  have hle_M : ∀ x : ℝᵈ, |ω x| ≤ M := by
    intro x
    by_cases hx : ‖x‖ ≤ 4 * R
    · exact (hx₀ (by simpa [mem_closedBall, dist_zero_right] using hx)).trans (le_max_right _ _)
    · rw [hsupp x (by linarith), abs_zero]
      exact le_max_left _ _
  have hdom : ∀ r ∈ Ioc 0 (2 * R), ‖weightRadialSup ω r / (1 + r ^ 2)‖ ≤ 2 * M := by
    intro r hr
    have hnn : 0 ≤ weightRadialSup ω r / (1 + r ^ 2) :=
      div_nonneg (weightRadialSup_nonneg hd hω hr.1) (by positivity)
    rw [Real.norm_of_nonneg hnn]
    have hsup_le : weightRadialSup ω r ≤ (3 / 2 : ℝ) * M := by
      refine weightRadialSup_le_of_forall hd hr.1 fun v _ ↦ ?_
      calc weightRadialAvg ω (r • v)
          ≤ ∫ _s in (1 / 2 : ℝ)..2, M :=
            intervalIntegral.integral_mono_on (by norm_num)
              ((hω.comp (continuous_id.smul continuous_const)).abs.intervalIntegrable _ _)
              intervalIntegrable_const fun s _ ↦ hle_M _
        _ = (3 / 2 : ℝ) * M := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hden : (1 : ℝ) ≤ 1 + r ^ 2 := by nlinarith
    calc weightRadialSup ω r / (1 + r ^ 2)
        ≤ weightRadialSup ω r / 1 := div_le_div_of_nonneg_left (weightRadialSup_nonneg hd hω hr.1)
          zero_lt_one hden
      _ = weightRadialSup ω r := div_one _
      _ ≤ (3 / 2 : ℝ) * M := hsup_le
      _ ≤ 2 * M := by linarith [le_max_left 0 |ω x₀|]
  have hint_Ioc : IntegrableOn (fun r : ℝ ↦ weightRadialSup ω r / (1 + r ^ 2))
      (Ioc 0 (2 * R)) volume := by
    have haesm : AEStronglyMeasurable (fun r : ℝ ↦ weightRadialSup ω r / (1 + r ^ 2))
        (volume.restrict (Ioc 0 (2 * R))) :=
      (hcont_Icc.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := 2 * M))
      haesm ?_
    exact (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hdom)
  have hint_tail : IntegrableOn (fun r : ℝ ↦ weightRadialSup ω r / (1 + r ^ 2))
      (Ioi (2 * R)) volume := by
    refine (integrableOn_zero (μ := volume) (s := Ioi (2 * R))).congr_fun ?_ measurableSet_Ioi
    intro r hr
    simp [hzero_big r hr]
  have hunion : Ioi (0 : ℝ) = Ioc 0 (2 * R) ∪ Ioi (2 * R) :=
    (Set.Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ 2 * R)).symm
  rw [hunion]
  exact hint_Ioc.union hint_tail

lemma weightRadialSup_finset_sum_le (hd : 1 ≤ d) {ι : Type*} (S : Finset ι)
    (f : ι → ℝᵈ → ℝ) (hf_cont : ∀ i ∈ S, Continuous (f i)) (hf_nn : ∀ i ∈ S, ∀ x, 0 ≤ f i x)
    {r : ℝ} (hr : 0 < r) :
    weightRadialSup (fun x ↦ -(∑ i ∈ S, f i x)) r ≤ ∑ i ∈ S, weightRadialSup (f i) r := by
  refine weightRadialSup_le_of_forall hd hr fun v hv ↦ ?_
  have hsum_nn : ∀ s : ℝ, 0 ≤ ∑ i ∈ S, f i (s • r • v) := fun s ↦
    Finset.sum_nonneg fun i hi ↦ hf_nn i hi _
  have habs_eq : ∀ s : ℝ, |-(∑ i ∈ S, f i (s • r • v))| = ∑ i ∈ S, |f i (s • r • v)| := by
    intro s
    rw [abs_neg, abs_of_nonneg (hsum_nn s)]
    refine Finset.sum_congr rfl fun i hi ↦ (abs_of_nonneg (hf_nn i hi _)).symm
  rw [weightRadialAvg]
  simp_rw [habs_eq]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [weightRadialSup_eq_unitSphere hr]
    have hbdd : BddAbove ((fun u : ℝᵈ ↦ weightRadialAvg (f i) (r • u)) '' sphere (0 : ℝᵈ) 1) :=
      ((isCompact_sphere (0 : ℝᵈ) 1).image
        ((continuous_weightRadialAvg (hf_cont i hi)).comp (continuous_const_smul r))).bddAbove
    exact le_csSup hbdd ⟨v, hv, rfl⟩
  · intro i hi
    exact (((hf_cont i hi).comp (continuous_id.smul continuous_const)).abs).intervalIntegrable _ _

/-- **Kohn–Nirenberg Beurling–Malliavin weight predicate** (Cohen, Theorem 1.4, eqs. (1.11)–(1.13)),
stated coordinate-freely via `iteratedFDeriv` (which implies the multi-index bound `|Dᵃ ω| ≤
C_reg ⟨x⟩^{1-a}` in every orthonormal frame). -/
structure IsBMWeight (C_reg C_gr : ℝ) (ω : ℝᵈ → ℝ) : Prop where
  nonpos : ∀ x : ℝᵈ, ω x ≤ 0
  smooth : ContDiff ℝ (⊤ : ℕ∞) ω
  zero_on_ball : ∀ x : ℝᵈ, ‖x‖ ≤ 2 → ω x = 0
  deriv_bound : ∀ a : ℕ, a ≤ 3 → ∀ x : ℝᵈ,
    ‖iteratedFDeriv ℝ a ω x‖ ≤ C_reg * japBracket x ^ (1 - (a : ℤ))
  radialSup_integrable :
    IntegrableOn (fun r : ℝ ↦ weightRadialSup ω r / (1 + r ^ 2)) (Ioi 0) volume
  growth_bound :
    ∫ r in Ioi (0 : ℝ), weightRadialSup ω r / (1 + r ^ 2) ≤ C_gr

/-! ### 4. Dyadic shell weight estimates -/

/-- Dyadic radius `r_j = 2^j`. -/
noncomputable def shellRad (j : ℕ) : ℝ := (2 : ℝ) ^ j

/-- Logarithmic scale factor `L_j = (log(2 + 2^j))^(α/3)`. -/
noncomputable def shellLog (α : ℝ) (j : ℕ) : ℝ :=
  (Real.log (2 + shellRad j)) ^ (α / 3)

/-- Mollification radius `ρ_j = r_j / (16 L_j)`. -/
noncomputable def shellMollRad (α : ℝ) (j : ℕ) : ℝ :=
  shellRad j / (16 * shellLog α j)

/-- Shell amplitude `A_j = r_j / (log(2 + r_j))^α`. -/
noncomputable def shellAmp (α : ℝ) (j : ℕ) : ℝ :=
  shellRad j / (Real.log (2 + shellRad j)) ^ α

/-- Single positive dyadic shell contribution `ω_j(x) = A_j ψ₀(r_j⁻¹ x) g_{ρ_j, Y}(x)`. -/
noncomputable def shellWeight (α : ℝ) (Y : Set ℝᵈ) (j : ℕ) (x : ℝᵈ) : ℝ :=
  shellAmp α j * dyadicCutoff₀ ((shellRad j)⁻¹ • x) *
    smoothThickIndicator (shellMollRad α j) Y x

lemma shellRad_pos (j : ℕ) : 0 < shellRad j := by
  unfold shellRad; positivity

lemma eight_le_shellRad {j : ℕ} (hj : 3 ≤ j) : (8 : ℝ) ≤ shellRad j := by
  unfold shellRad
  calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    _ ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hj

lemma one_lt_log_two_add_shellRad {j : ℕ} (hj : 3 ≤ j) :
    1 < Real.log (2 + shellRad j) := by
  have h8 : (8 : ℝ) ≤ shellRad j := eight_le_shellRad hj
  have hexp : Real.exp 1 < 2 + shellRad j := by
    have h := Real.exp_one_lt_d9
    linarith
  exact (Real.lt_log_iff_exp_lt (by linarith)).mpr hexp

lemma one_le_shellLog {α : ℝ} (hα : 0 < α) {j : ℕ} (hj : 3 ≤ j) :
    1 ≤ shellLog α j :=
  Real.one_le_rpow (one_lt_log_two_add_shellRad hj).le (by positivity)

lemma shellLog_pos {α : ℝ} (hα : 0 < α) {j : ℕ} (hj : 3 ≤ j) :
    0 < shellLog α j :=
  lt_of_lt_of_le zero_lt_one (one_le_shellLog hα hj)

lemma shellMollRad_pos {α : ℝ} (hα : 0 < α) {j : ℕ} (hj : 3 ≤ j) :
    0 < shellMollRad α j :=
  div_pos (shellRad_pos j) (mul_pos (by norm_num) (shellLog_pos hα hj))

lemma shellAmp_pos {α : ℝ} (_hα : 0 < α) {j : ℕ} (hj : 3 ≤ j) :
    0 < shellAmp α j :=
  div_pos (shellRad_pos j)
    (Real.rpow_pos_of_pos (lt_trans zero_lt_one (one_lt_log_two_add_shellRad hj)) α)

lemma shellLog_pow_three {α : ℝ} {j : ℕ} (hj : 3 ≤ j) :
    (shellLog α j) ^ 3 = (Real.log (2 + shellRad j)) ^ α := by
  have hlog_nn : 0 ≤ Real.log (2 + shellRad j) :=
    (lt_trans zero_lt_one (one_lt_log_two_add_shellRad hj)).le
  rw [shellLog, ← Real.rpow_natCast, ← Real.rpow_mul hlog_nn]
  congr 1; ring

lemma contDiff_shellWeight {α : ℝ} (hα : 0 < α) (Y : Set ℝᵈ) {j : ℕ} (hj : 3 ≤ j) :
    ContDiff ℝ (⊤ : ℕ∞) (shellWeight α Y j) :=
  (contDiff_const.mul (contDiff_dyadicCutoff₀.comp (contDiff_id.const_smul (shellRad j)⁻¹))).mul
    (contDiff_smoothThickIndicator (shellMollRad_pos hα hj) Y)

lemma shellWeight_nonneg {α : ℝ} (hα : 0 < α) (Y : Set ℝᵈ) {j : ℕ} (hj : 3 ≤ j) (x : ℝᵈ) :
    0 ≤ shellWeight α Y j x :=
  mul_nonneg (mul_nonneg (shellAmp_pos hα hj).le (dyadicCutoff₀_nonneg _))
    (smoothThickIndicator_nonneg (shellMollRad_pos hα hj) Y x)

lemma shellWeight_eq_zero_of_norm_le {α : ℝ} (Y : Set ℝᵈ) (j : ℕ) {x : ℝᵈ}
    (hx : ‖x‖ ≤ shellRad j / 2) : shellWeight α Y j x = 0 := by
  have hnorm : ‖(shellRad j)⁻¹ • x‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (shellRad_pos j), inv_mul_eq_div]
    rw [div_le_iff₀ (shellRad_pos j)]
    linarith
  simp [shellWeight, dyadicCutoff₀_eq_zero_of_norm_le hnorm]

lemma shellWeight_eq_zero_of_norm_ge {α : ℝ} (Y : Set ℝᵈ) (j : ℕ) {x : ℝᵈ}
    (hx : 4 * shellRad j ≤ ‖x‖) : shellWeight α Y j x = 0 := by
  have hnorm : 4 ≤ ‖(shellRad j)⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (shellRad_pos j), inv_mul_eq_div]
    rw [le_div_iff₀ (shellRad_pos j)]
    linarith
  simp [shellWeight, dyadicCutoff₀_eq_zero_of_norm_ge hnorm]

lemma tsupport_shellWeight_subset {α : ℝ} (Y : Set ℝᵈ) (j : ℕ) :
    tsupport (shellWeight α Y j) ⊆ {x : ℝᵈ | shellRad j / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 4 * shellRad j} := by
  have hclosed : IsClosed {x : ℝᵈ | shellRad j / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 4 * shellRad j} :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  refine closure_minimal (fun x hx ↦ ?_) hclosed
  rw [Function.mem_support] at hx
  constructor
  · by_contra hlt
    exact hx (shellWeight_eq_zero_of_norm_le Y j (le_of_not_ge hlt))
  · by_contra hgt
    exact hx (shellWeight_eq_zero_of_norm_ge Y j (le_of_not_ge hgt))

/-- Uniform Kohn–Nirenberg derivative bound on a single dyadic shell `j ≥ 3` for `a ≤ 3`, with
constant depending ONLY on the dimension `d`. -/
theorem exists_shellWeight_deriv_bound (d : ℕ) :
    ∃ C_s : ℝ, 0 < C_s ∧ ∀ {α : ℝ}, 0 < α → ∀ (Y : Set (EuclideanSpace ℝ (Fin d)))
      {j : ℕ}, 3 ≤ j → ∀ (a : ℕ), a ≤ 3 → ∀ x : EuclideanSpace ℝ (Fin d),
        ‖iteratedFDeriv ℝ a (shellWeight α Y j) x‖ ≤
          C_s * japBracket x ^ (1 - (a : ℤ)) := by
  choose B hB_nn hB using fun n ↦ exists_bound_iteratedFDeriv_dyadicCutoff₀ (d := d) n
  let M : ℕ → ℝ := fun n ↦ ∫ w : EuclideanSpace ℝ (Fin d),
    ‖iteratedFDeriv ℝ n (mollifier₀ (d := d)) w‖
  have hM_nn : ∀ n, 0 ≤ M n := fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _
  let Bmax : ℝ := max 1 (Finset.sum (Finset.range 4) B)
  let Mmax : ℝ := max 1 (Finset.sum (Finset.range 4) M)
  have hBmax_pos : 0 < Bmax := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMmax_pos : 0 < Mmax := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hB_le : ∀ i ≤ 3, B i ≤ Bmax := fun i hi ↦
    (Finset.single_le_sum (fun k _ ↦ hB_nn k) (Finset.mem_range.mpr (by omega))).trans
      (le_max_right _ _)
  have hM_le : ∀ k ≤ 3, M k ≤ Mmax := fun k hk ↦
    (Finset.single_le_sum (fun m _ ↦ hM_nn m) (Finset.mem_range.mpr (by omega))).trans
      (le_max_right _ _)
  refine ⟨4 * 64 * 8 * 4096 * Bmax * Mmax, by positivity, fun {α} hα Y {j} hj a ha x ↦ ?_⟩
  by_cases hmem : x ∈ tsupport (shellWeight α Y j)
  · have hnorm_bounds := tsupport_shellWeight_subset Y j hmem
    have hr_pos : 0 < shellRad j := shellRad_pos j
    have h8 : (8 : ℝ) ≤ shellRad j := eight_le_shellRad hj
    have h1_le_x : 1 ≤ ‖x‖ := by linarith [hnorm_bounds.1]
    have hbr_lo : shellRad j / 2 ≤ japBracket x :=
      hnorm_bounds.1.trans (norm_le_japBracket x)
    have hbr_hi : japBracket x ≤ 8 * shellRad j :=
      (japBracket_le_two_mul_norm h1_le_x).trans (by linarith [hnorm_bounds.2])
    have hr_jap : shellRad j ^ (1 - (a : ℤ)) ≤ 64 * japBracket x ^ (1 - (a : ℤ)) := by
      have hjb_pos : 0 < japBracket x := japBracket_pos x
      interval_cases a
      · simp only [Nat.cast_zero, sub_zero, zpow_one]
        linarith
      · simp only [Nat.cast_one, sub_self, zpow_zero]
        norm_num
      · change shellRad j ^ (-1 : ℤ) ≤ 64 * japBracket x ^ (-1 : ℤ)
        rw [zpow_neg_one, zpow_neg_one]
        have h1 : (8 * shellRad j)⁻¹ ≤ (japBracket x)⁻¹ :=
          inv_anti₀ hjb_pos hbr_hi
        rw [mul_inv] at h1
        have h2 : (shellRad j)⁻¹ ≤ 8 * (japBracket x)⁻¹ := by linarith
        have : 0 ≤ (japBracket x)⁻¹ := inv_nonneg.mpr hjb_pos.le
        linarith
      · change shellRad j ^ (-2 : ℤ) ≤ 64 * japBracket x ^ (-2 : ℤ)
        rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        have h1 : ((8 * shellRad j) ^ 2)⁻¹ ≤ (japBracket x ^ 2)⁻¹ :=
          inv_anti₀ (pow_pos hjb_pos 2) (pow_le_pow_left₀ hjb_pos.le hbr_hi 2)
        have h2 : (8 * shellRad j) ^ 2 = 64 * shellRad j ^ 2 := by ring
        rw [h2, mul_inv] at h1
        linarith
    set f₁ : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun u ↦ shellAmp α j * dyadicCutoff₀ ((shellRad j)⁻¹ • u)
    set f₂ : EuclideanSpace ℝ (Fin d) → ℝ := smoothThickIndicator (shellMollRad α j) Y
    have hf₁_cd : ContDiff ℝ (⊤ : ℕ∞) f₁ :=
      contDiff_const.mul (contDiff_dyadicCutoff₀.comp (contDiff_id.const_smul (shellRad j)⁻¹))
    have hf₂_cd : ContDiff ℝ (⊤ : ℕ∞) f₂ :=
      contDiff_smoothThickIndicator (shellMollRad_pos hα hj) Y
    have hmul := norm_iteratedFDeriv_mul_le hf₁_cd hf₂_cd x (n := a) (by simp)
    have hterm : ∀ i ∈ Finset.range (a + 1),
        (a.choose i : ℝ) * ‖iteratedFDeriv ℝ i f₁ x‖ * ‖iteratedFDeriv ℝ (a - i) f₂ x‖ ≤
          8 * 4096 * Bmax * Mmax * shellRad j ^ (1 - (a : ℤ)) := by
      intro i hi
      have hi_le : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hchoose : (a.choose i : ℝ) ≤ 8 := by
        have : a.choose i ≤ 2 ^ a := Nat.choose_le_two_pow a i
        have h2a : 2 ^ a ≤ 8 := by
          calc 2 ^ a ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) ha
            _ = 8 := by norm_num
        exact_mod_cast this.trans h2a
      have hamp_rad_nn : 0 ≤ shellAmp α j * (shellRad j)⁻¹ ^ i :=
        mul_nonneg (shellAmp_pos hα hj).le (pow_nonneg (inv_nonneg.mpr hr_pos.le) i)
      have hf1_bd : ‖iteratedFDeriv ℝ i f₁ x‖ ≤
          shellAmp α j * (shellRad j)⁻¹ ^ i * B i := by
        have h1 : iteratedFDeriv ℝ i f₁ x =
            shellAmp α j • iteratedFDeriv ℝ i
              (fun u : EuclideanSpace ℝ (Fin d) ↦ dyadicCutoff₀ ((shellRad j)⁻¹ • u)) x := by
          have hsm : f₁ = shellAmp α j • (fun u ↦ dyadicCutoff₀ ((shellRad j)⁻¹ • u)) := rfl
          rw [hsm]
          exact iteratedFDeriv_const_smul_apply
            ((contDiff_dyadicCutoff₀.comp
              (contDiff_id.const_smul (shellRad j)⁻¹)).contDiffAt.of_le (by simp))
        have h2 : iteratedFDeriv ℝ i
            (fun u : EuclideanSpace ℝ (Fin d) ↦ dyadicCutoff₀ ((shellRad j)⁻¹ • u)) x =
            ((shellRad j)⁻¹) ^ i • iteratedFDeriv ℝ i dyadicCutoff₀ ((shellRad j)⁻¹ • x) :=
          congrFun (iteratedFDeriv_comp_const_smul (shellRad j)⁻¹
            (contDiff_dyadicCutoff₀.of_le (by simp))) x
        rw [h1, h2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (shellAmp_pos hα hj),
          abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hr_pos.le) i), ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hB i _) hamp_rad_nn
      have hf2_bd : ‖iteratedFDeriv ℝ (a - i) f₂ x‖ ≤
          M (a - i) * (shellMollRad α j)⁻¹ ^ (a - i) :=
        norm_iteratedFDeriv_smoothThickIndicator_le (shellMollRad_pos hα hj) Y (a - i) x
      have hL_ge1 : 1 ≤ shellLog α j := one_le_shellLog hα hj
      have hL_pos : 0 < shellLog α j := shellLog_pos hα hj
      have hpow_comb : shellAmp α j * (shellRad j)⁻¹ ^ i * (shellMollRad α j)⁻¹ ^ (a - i) ≤
          4096 * shellRad j ^ (1 - (a : ℤ)) := by
        have h16 : (16 : ℝ) ^ (a - i) ≤ 4096 := by
          calc (16 : ℝ) ^ (a - i) ≤ (16 : ℝ) ^ 3 :=
                pow_le_pow_right₀ (by norm_num) (by omega)
            _ = 4096 := by norm_num
        have hL_le : (shellLog α j) ^ (a - i) ≤ (shellLog α j) ^ 3 :=
          pow_le_pow_right₀ hL_ge1 (by omega)
        have hamp : shellAmp α j = shellRad j / (shellLog α j) ^ 3 := by
          rw [shellAmp, shellLog_pow_three hj]
        have hmoll : (shellMollRad α j)⁻¹ = 16 * shellLog α j * (shellRad j)⁻¹ := by
          rw [shellMollRad, inv_div, div_eq_mul_inv]
        rw [hamp, hmoll, mul_pow, mul_pow]
        have hrad : shellRad j * (shellRad j)⁻¹ ^ i * (shellRad j)⁻¹ ^ (a - i) =
            shellRad j ^ (1 - (a : ℤ)) := by
          calc shellRad j * (shellRad j)⁻¹ ^ i * (shellRad j)⁻¹ ^ (a - i)
              = shellRad j ^ (1 : ℤ) * shellRad j ^ (-(a : ℤ)) := by
                rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hi_le, inv_pow,
                  ← zpow_natCast, ← zpow_neg, zpow_one]
            _ = shellRad j ^ ((1 : ℤ) + -(a : ℤ)) := (zpow_add₀ hr_pos.ne' _ _).symm
            _ = shellRad j ^ (1 - (a : ℤ)) := by rw [sub_eq_add_neg]
        have hrew : shellRad j / shellLog α j ^ 3 * (shellRad j)⁻¹ ^ i *
            (16 ^ (a - i) * shellLog α j ^ (a - i) * (shellRad j)⁻¹ ^ (a - i)) =
            (16 ^ (a - i) * (shellLog α j ^ (a - i) / shellLog α j ^ 3)) *
              (shellRad j * (shellRad j)⁻¹ ^ i * (shellRad j)⁻¹ ^ (a - i)) := by ring
        rw [hrew, hrad]
        refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg hr_pos.le _)
        have hdiv : shellLog α j ^ (a - i) / shellLog α j ^ 3 ≤ 1 :=
          (div_le_one (pow_pos hL_pos 3)).mpr hL_le
        calc (16 : ℝ) ^ (a - i) * (shellLog α j ^ (a - i) / shellLog α j ^ 3)
            ≤ (16 : ℝ) ^ (a - i) * 1 := mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ ≤ 4096 := by linarith
      have hB_i : B i ≤ Bmax := hB_le i (by omega)
      have hM_ai : M (a - i) ≤ Mmax := hM_le (a - i) (by omega)
      have hprod_nn : 0 ≤ shellAmp α j * (shellRad j)⁻¹ ^ i * (shellMollRad α j)⁻¹ ^ (a - i) :=
        mul_nonneg hamp_rad_nn (pow_nonneg (inv_nonneg.mpr (shellMollRad_pos hα hj).le) _)
      calc (a.choose i : ℝ) * ‖iteratedFDeriv ℝ i f₁ x‖ * ‖iteratedFDeriv ℝ (a - i) f₂ x‖
          ≤ 8 * (shellAmp α j * (shellRad j)⁻¹ ^ i * B i) *
              (M (a - i) * (shellMollRad α j)⁻¹ ^ (a - i)) := by
            have h1 : (a.choose i : ℝ) * ‖iteratedFDeriv ℝ i f₁ x‖ ≤
                8 * (shellAmp α j * (shellRad j)⁻¹ ^ i * B i) :=
              mul_le_mul hchoose hf1_bd (norm_nonneg _) (by positivity)
            exact mul_le_mul h1 hf2_bd (norm_nonneg _)
              (mul_nonneg (by norm_num) (mul_nonneg hamp_rad_nn (hB_nn i)))
        _ = 8 * B i * M (a - i) *
              (shellAmp α j * (shellRad j)⁻¹ ^ i * (shellMollRad α j)⁻¹ ^ (a - i)) := by ring
        _ ≤ 8 * Bmax * Mmax * (4096 * shellRad j ^ (1 - (a : ℤ))) := by
            have h1 : 8 * B i * M (a - i) ≤ 8 * Bmax * Mmax := by
              have hBi : 8 * B i ≤ 8 * Bmax := by linarith
              exact mul_le_mul hBi hM_ai (hM_nn _) (by positivity)
            exact mul_le_mul h1 hpow_comb hprod_nn (by positivity)
        _ = 8 * 4096 * Bmax * Mmax * shellRad j ^ (1 - (a : ℤ)) := by ring
    have hcard : ((Finset.range (a + 1)).card : ℝ) ≤ 4 := by
      rw [Finset.card_range]; exact_mod_cast (by omega : a + 1 ≤ 4)
    calc ‖iteratedFDeriv ℝ a (shellWeight α Y j) x‖
        ≤ ∑ i ∈ Finset.range (a + 1),
            (a.choose i : ℝ) * ‖iteratedFDeriv ℝ i f₁ x‖ *
              ‖iteratedFDeriv ℝ (a - i) f₂ x‖ := hmul
      _ ≤ ∑ _i ∈ Finset.range (a + 1),
            8 * 4096 * Bmax * Mmax * shellRad j ^ (1 - (a : ℤ)) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.range (a + 1)).card : ℝ) *
            (8 * 4096 * Bmax * Mmax * shellRad j ^ (1 - (a : ℤ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (8 * 4096 * Bmax * Mmax * shellRad j ^ (1 - (a : ℤ))) :=
          mul_le_mul_of_nonneg_right hcard
            (mul_nonneg (by positivity) (zpow_nonneg hr_pos.le _))
      _ ≤ 4 * 64 * 8 * 4096 * Bmax * Mmax * japBracket x ^ (1 - (a : ℤ)) := by
          have h1 := mul_le_mul_of_nonneg_left hr_jap
            (show (0 : ℝ) ≤ 4 * 8 * 4096 * Bmax * Mmax by positivity)
          linarith
  · have hzero : iteratedFDeriv ℝ a (shellWeight α Y j) x = 0 := by
      by_contra hne0
      exact hmem (support_iteratedFDeriv_subset a hne0)
    rw [hzero, norm_zero]
    exact mul_nonneg (by positivity) (zpow_nonneg (japBracket_pos x).le _)

lemma weightRadialSup_shellWeight_eq_zero_of_lt (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α)
    (Y : Set ℝᵈ) {j : ℕ} (hj : 3 ≤ j) {r : ℝ} (hr0 : 0 < r) (hr : r < shellRad j / 4) :
    weightRadialSup (shellWeight α Y j) r = 0 := by
  refine le_antisymm ?_ (weightRadialSup_nonneg hd (contDiff_shellWeight hα Y hj).continuous hr0)
  refine weightRadialSup_le_of_forall hd hr0 fun v hv ↦ ?_
  have hv_norm : ‖v‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hv
  rw [weightRadialAvg]
  have heq : ∫ s in (1 / 2 : ℝ)..2, |shellWeight α Y j (s • r • v)| = 0 := by
    refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hs
    have hnorm : ‖s • r • v‖ ≤ shellRad j / 2 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by linarith [hs.1]), abs_of_pos hr0, hv_norm, mul_one]
      nlinarith [hs.2]
    rw [shellWeight_eq_zero_of_norm_le Y j hnorm, abs_zero]
  linarith

lemma weightRadialSup_shellWeight_eq_zero_of_gt (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α)
    (Y : Set ℝᵈ) {j : ℕ} (hj : 3 ≤ j) {r : ℝ} (hr : 8 * shellRad j < r) :
    weightRadialSup (shellWeight α Y j) r = 0 := by
  have hr0 : 0 < r := lt_trans (mul_pos (by norm_num) (shellRad_pos j)) hr
  refine le_antisymm ?_ (weightRadialSup_nonneg hd (contDiff_shellWeight hα Y hj).continuous hr0)
  refine weightRadialSup_le_of_forall hd hr0 fun v hv ↦ ?_
  have hv_norm : ‖v‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hv
  rw [weightRadialAvg]
  have heq : ∫ s in (1 / 2 : ℝ)..2, |shellWeight α Y j (s • r • v)| = 0 := by
    refine (intervalIntegral.integral_congr fun s hs ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hs
    have hnorm : 4 * shellRad j ≤ ‖s • r • v‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by linarith [hs.1]), abs_of_pos hr0, hv_norm, mul_one]
      nlinarith [hs.1]
    rw [shellWeight_eq_zero_of_norm_ge Y j hnorm, abs_zero]
  linarith

/-- Helper: integrating a nonnegative function supported in `[r_j / 4, 8 r_j]` with uniform bound
`B` against `(1 + r²)⁻¹` yields at most `128 * B / r_j`. -/
lemma integral_shell_div_le {f : ℝ → ℝ} {r_j B : ℝ} (hr_j : 0 < r_j) (hB : 0 ≤ B)
    (hint : IntegrableOn (fun r ↦ f r / (1 + r ^ 2)) (Ioi 0) volume)
    (hsupp_lo : ∀ r, 0 < r → r < r_j / 4 → f r = 0)
    (hsupp_hi : ∀ r, 8 * r_j < r → f r = 0)
    (hle : ∀ r ∈ Icc (r_j / 4) (8 * r_j), f r ≤ B) :
    ∫ r in Ioi (0 : ℝ), f r / (1 + r ^ 2) ≤ 128 * B / r_j := by
  let I : Set ℝ := Icc (r_j / 4) (8 * r_j)
  have hI_sub : I ⊆ Ioi (0 : ℝ) := fun r hr ↦ lt_of_lt_of_le (by positivity) hr.1
  have hI_meas : MeasurableSet I := measurableSet_Icc
  have heq : ∫ r in Ioi (0 : ℝ), f r / (1 + r ^ 2) = ∫ r in I, f r / (1 + r ^ 2) := by
    rw [← integral_indicator hI_meas, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    by_cases hr : r ∈ I
    · simp [hr, hI_sub hr]
    · simp only [Set.indicator_of_notMem hr]
      by_cases hr0 : r ∈ Ioi (0 : ℝ)
      · simp only [Set.indicator_of_mem hr0]
        by_cases hlo : r < r_j / 4
        · simp [hsupp_lo r hr0 hlo]
        · have hhi : 8 * r_j < r := by
            by_contra hle'
            exact hr ⟨le_of_not_gt hlo, le_of_not_gt hle'⟩
          simp [hsupp_hi r hhi]
      · simp [hr0]
  rw [heq]
  have hbound : ∀ r ∈ I, f r / (1 + r ^ 2) ≤ 16 * B / r_j ^ 2 := by
    intro r hr
    have hr_lo : r_j / 4 ≤ r := hr.1
    have hden_ge : r_j ^ 2 / 16 ≤ 1 + r ^ 2 := by nlinarith
    have hden_pos : 0 < r_j ^ 2 / 16 := by positivity
    calc f r / (1 + r ^ 2)
        ≤ B / (1 + r ^ 2) := div_le_div_of_nonneg_right (hle r hr) (by positivity)
      _ ≤ B / (r_j ^ 2 / 16) := div_le_div_of_nonneg_left hB hden_pos hden_ge
      _ = 16 * B / r_j ^ 2 := by ring
  calc ∫ r in I, f r / (1 + r ^ 2)
      ≤ ∫ _r in I, 16 * B / r_j ^ 2 := by
        refine setIntegral_mono_on (hint.mono_set hI_sub)
          (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hbound
    _ = (volume I).toReal * (16 * B / r_j ^ 2) := by simp [Measure.real]
    _ = (8 * r_j - r_j / 4) * (16 * B / r_j ^ 2) := by
        simp only [I, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ 8 * r_j - r_j / 4)]
    _ ≤ (8 * r_j) * (16 * B / r_j ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 128 * B / r_j := by field_simp [hr_j.ne']; ring

/-- Trivial (non-porous) growth integral bound for any single dyadic shell `j ≥ 3`:
at most `192`. -/
lemma integral_shellWeight_trivial (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) (Y : Set ℝᵈ)
    {j : ℕ} (hj : 3 ≤ j) :
    ∫ r in Ioi (0 : ℝ), weightRadialSup (shellWeight α Y j) r / (1 + r ^ 2) ≤ 192 := by
  have hint := integrableOn_weightRadialSup_div_of_support_subset hd
    (contDiff_shellWeight hα Y hj).continuous (mul_pos (by norm_num) (shellRad_pos j))
    (fun x hx ↦ shellWeight_eq_zero_of_norm_ge Y j hx)
  have hle : ∀ r ∈ Icc (shellRad j / 4) (8 * shellRad j),
      weightRadialSup (shellWeight α Y j) r ≤ (3 / 2 : ℝ) * shellRad j := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le (by positivity [shellRad_pos j]) hr.1
    refine weightRadialSup_le_of_forall hd hr0 fun v _ ↦ ?_
    have hamp_le : shellAmp α j ≤ shellRad j := by
      rw [shellAmp]
      exact div_le_self (shellRad_pos j).le
        (Real.one_le_rpow (one_lt_log_two_add_shellRad hj).le hα.le)
    calc weightRadialAvg (shellWeight α Y j) (r • v)
        ≤ ∫ _s in (1 / 2 : ℝ)..2, shellRad j := by
          refine intervalIntegral.integral_mono_on (by norm_num)
            (((contDiff_shellWeight hα Y hj).continuous.comp
              (continuous_id.smul continuous_const)).abs.intervalIntegrable _ _)
            intervalIntegrable_const fun s _ ↦ ?_
          rw [abs_of_nonneg (shellWeight_nonneg hα Y hj _)]
          have h1 : dyadicCutoff₀ ((shellRad j)⁻¹ • s • r • v) ≤ 1 := dyadicCutoff₀_le_one _
          have h2 : smoothThickIndicator (shellMollRad α j) Y (s • r • v) ≤ 1 :=
            smoothThickIndicator_le_one (shellMollRad_pos hα hj) Y _
          have h3 : 0 ≤ dyadicCutoff₀ ((shellRad j)⁻¹ • s • r • v) := dyadicCutoff₀_nonneg _
          have h4 : 0 ≤ smoothThickIndicator (shellMollRad α j) Y (s • r • v) :=
            smoothThickIndicator_nonneg (shellMollRad_pos hα hj) Y _
          have h12 : dyadicCutoff₀ ((shellRad j)⁻¹ • s • r • v) *
              smoothThickIndicator (shellMollRad α j) Y (s • r • v) ≤ 1 := by
            calc _ ≤ 1 * 1 := mul_le_mul h1 h2 h4 zero_le_one
              _ = 1 := one_mul 1
          unfold shellWeight
          nlinarith [shellAmp_pos hα hj]
      _ = (3 / 2 : ℝ) * shellRad j := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hbd := integral_shell_div_le (shellRad_pos j) (by positivity [shellRad_pos j]) hint
    (fun r hr0 hlt ↦ weightRadialSup_shellWeight_eq_zero_of_lt hd hα Y hj hr0 hlt)
    (fun r hgt ↦ weightRadialSup_shellWeight_eq_zero_of_gt hd hα Y hj hgt) hle
  refine hbd.trans_eq ?_
  field_simp [(shellRad_pos j).ne']
  norm_num

/-- Elementary bound `log(2 + x) ≤ 4 √x` for `x ≥ 8`. -/
lemma log_two_add_le_four_sqrt {x : ℝ} (hx : 8 ≤ x) :
    Real.log (2 + x) ≤ 4 * Real.sqrt x := by
  have hu_pos : 0 < 2 + x := by linarith
  have hsq : Real.log (Real.sqrt (2 + x)) ≤ Real.sqrt (2 + x) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu_pos)
    linarith
  have hlog : Real.log (2 + x) = 2 * Real.log (Real.sqrt (2 + x)) := by
    rw [Real.log_sqrt hu_pos.le]; ring
  have hsqrt : Real.sqrt (2 + x) ≤ 2 * Real.sqrt x := by
    calc Real.sqrt (2 + x) ≤ Real.sqrt (4 * x) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt 4 * Real.sqrt x := Real.sqrt_mul (by norm_num) x
      _ = 2 * Real.sqrt x := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

/-- Porous decay estimate for the growth integral of a single dyadic shell `j ≥ 3` whenever
`36 μ² ≤ r_j` and `8 r_j ≤ 48 √d h⁻¹`. -/
lemma integral_shellWeight_porous (hd : 1 ≤ d) {ν μ h : ℝ} {M : ℕ}
    (hν : 0 < ν) (hν1 : ν ≤ 1 / 3) (hμ : 1 < μ) (hh : 0 < h)
    (hM : 3 ≤ M) (hMν : (1 : ℝ) / (M : ℝ) ≤ ν / 4)
    {Y : Set ℝᵈ} (hY : PorousOnLines ν μ h⁻¹ Y)
    {j : ℕ} (hj : 3 ≤ j) (hμj : 36 * μ ^ 2 ≤ shellRad j)
    (hJ : shellRad j ≤ 6 * Real.sqrt d * h⁻¹) :
    let γ₁ : ℝ := -Real.log (((M : ℝ) - 1) / (M : ℝ)) / Real.log (M : ℝ)
    let α : ℝ := 1 - γ₁ / 6
    let K : ℕ := 72 * d + 1
    ∫ r in Ioi (0 : ℝ), weightRadialSup (shellWeight α Y j) r / (1 + r ^ 2) ≤
      192 * (M : ℝ) ^ γ₁ * ((2 * (K : ℝ)) / ν) ^ γ₁ /
        ((j : ℝ) * Real.log 2) ^ (1 + γ₁ / 9) := by
  intro γ₁ α K
  have hMpos : (0 : ℝ) < M := by positivity
  have hM1 : (1 : ℝ) < M := by exact_mod_cast (by omega : 1 < M)
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos hM1
  set q : ℝ := ((M : ℝ) - 1) / (M : ℝ)
  have hq_pos : 0 < q := div_pos (by linarith) hMpos
  have hq_lt1 : q < 1 := by rw [div_lt_one hMpos]; linarith
  have hγ₁_pos : 0 < γ₁ := div_pos (neg_pos.mpr (Real.log_neg hq_pos hq_lt1)) hlogM_pos
  have hγ₁_lt1 : γ₁ < 1 := by
    rw [show γ₁ = Real.log ((M : ℝ) / ((M : ℝ) - 1)) / Real.log (M : ℝ) by
      simp only [γ₁, ← Real.log_inv, inv_div]]
    rw [div_lt_one hlogM_pos]
    refine Real.log_lt_log (div_pos hMpos (by linarith)) ?_
    rw [div_lt_iff₀ (by linarith)]
    have hM3 : (3 : ℝ) ≤ M := by exact_mod_cast hM
    nlinarith
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hα_lt1 : α < 1 := by dsimp only [α]; linarith
  have hlog_gt1 : 1 < Real.log (2 + shellRad j) := one_lt_log_two_add_shellRad hj
  have hL_pos : 0 < shellLog α j := shellLog_pos hα_pos hj
  have hρ_pos : 0 < shellMollRad α j := shellMollRad_pos hα_pos hj
  have hhint := integrableOn_weightRadialSup_div_of_support_subset hd
    (contDiff_shellWeight hα_pos Y hj).continuous (mul_pos (by norm_num) (shellRad_pos j))
    (fun x hx ↦ shellWeight_eq_zero_of_norm_ge Y j hx)
  -- Show `max μ (12 ρ_j / ν) = 12 ρ_j / ν`.
  have hμ_le : μ ≤ 4 * (3 * shellMollRad α j) / ν := by
    have hL_le : shellLog α j ≤ 4 * Real.sqrt (shellRad j) := by
      have h1 : shellLog α j ≤ Real.log (2 + shellRad j) := by
        rw [shellLog]
        calc (Real.log (2 + shellRad j)) ^ (α / 3)
            ≤ (Real.log (2 + shellRad j)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hlog_gt1.le (by linarith)
          _ = Real.log (2 + shellRad j) := Real.rpow_one _
      exact h1.trans (log_two_add_le_four_sqrt (eight_le_shellRad hj))
    have hsq_ge : 6 * μ ≤ Real.sqrt (shellRad j) := by
      rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ 6 * μ)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hrew : 4 * (3 * shellMollRad α j) / ν =
        3 * shellRad j / (4 * ν * shellLog α j) := by
      rw [shellMollRad]; field_simp [hν.ne', hL_pos.ne']; ring
    rw [hrew, le_div_iff₀ (by positivity)]
    have hsq2 : Real.sqrt (shellRad j) * Real.sqrt (shellRad j) = shellRad j :=
      Real.mul_self_sqrt (shellRad_pos j).le
    have h1 : 4 * ν * shellLog α j ≤ 16 * Real.sqrt (shellRad j) := by
      have hν_le1 : ν ≤ 1 := by linarith
      nlinarith [hL_pos, Real.sqrt_nonneg (shellRad j)]
    nlinarith [Real.sqrt_nonneg (shellRad j)]
  have hτ_eq : max μ (4 * (3 * shellMollRad α j) / ν) =
      3 * shellRad j / (4 * ν * shellLog α j) := by
    rw [max_eq_right hμ_le, shellMollRad]
    field_simp [hν.ne', hL_pos.ne']; ring
  -- Bound `weightRadialSup` on `[r_j / 4, 8 r_j]` via 1D line-slice decay.
  set B : ℝ := (3 / 2 : ℝ) * (M : ℝ) ^ γ₁ * ((2 * (K : ℝ)) / ν) ^ γ₁ *
      (shellAmp α j * (shellLog α j) ^ (-γ₁))
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg hMpos.le _)) (Real.rpow_nonneg (by positivity) _))
      (mul_nonneg (shellAmp_pos hα_pos hj).le (Real.rpow_nonneg hL_pos.le _))
  have hsup_bd : ∀ r ∈ Icc (shellRad j / 4) (8 * shellRad j),
      weightRadialSup (shellWeight α Y j) r ≤ B := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le (by positivity [shellRad_pos j]) hr.1
    refine weightRadialSup_le_of_forall hd hr_pos fun v hv ↦ ?_
    have hv_norm : ‖v‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hv
    set E : Set ℝ := {t : ℝ | (0 : ℝᵈ) + t • v ∈ thickening (3 * shellMollRad α j) Y}
    have hE_meas : MeasurableSet E := by
      have hcont : Continuous (fun t : ℝ ↦ (0 : ℝᵈ) + t • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact (isOpen_thickening.preimage hcont).measurableSet
    -- Bound integrand by `A_j * 1_E(s * r)`.
    have hint_f : IntervalIntegrable (fun s : ℝ ↦ |shellWeight α Y j (s • r • v)|)
        volume (1 / 2) 2 :=
      (((contDiff_shellWeight hα_pos Y hj).continuous.comp
        (continuous_id.smul continuous_const)).abs).intervalIntegrable _ _
    have hpre_meas : MeasurableSet ((fun s : ℝ ↦ s * r) ⁻¹' E) :=
      hE_meas.preimage (continuous_id.mul continuous_const).measurable
    have hint_g : IntervalIntegrable
        (fun s : ℝ ↦ ((fun s : ℝ ↦ s * r) ⁻¹' E).indicator (fun _ ↦ shellAmp α j) s)
        volume (1 / 2) 2 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)]
      exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator hpre_meas
    have hle1 : weightRadialAvg (shellWeight α Y j) (r • v) ≤
        ∫ s in (1 / 2 : ℝ)..2,
          ((fun s : ℝ ↦ s * r) ⁻¹' E).indicator (fun _ ↦ shellAmp α j) s := by
      rw [weightRadialAvg]
      refine intervalIntegral.integral_mono_on (by norm_num) hint_f hint_g fun s _ ↦ ?_
      rw [abs_of_nonneg (shellWeight_nonneg hα_pos Y hj _)]
      by_cases hsE : s * r ∈ E
      · have hsE' : s ∈ (fun s : ℝ ↦ s * r) ⁻¹' E := hsE
        simp only [Set.indicator_of_mem hsE']
        have h1 := dyadicCutoff₀_le_one ((shellRad j)⁻¹ • s • r • v)
        have h2 := smoothThickIndicator_le_one hρ_pos Y (s • r • v)
        have h3 := dyadicCutoff₀_nonneg ((shellRad j)⁻¹ • s • r • v)
        have h4 := smoothThickIndicator_nonneg hρ_pos Y (s • r • v)
        have h12 : dyadicCutoff₀ ((shellRad j)⁻¹ • s • r • v) *
            smoothThickIndicator (shellMollRad α j) Y (s • r • v) ≤ 1 := by
          calc _ ≤ 1 * 1 := mul_le_mul h1 h2 h4 zero_le_one
            _ = 1 := one_mul 1
        unfold shellWeight
        nlinarith [shellAmp_pos hα_pos hj]
      · have hnot : s • r • v ∉ thickening (3 * shellMollRad α j) Y := by
          simpa [E, smul_smul, zero_add] using hsE
        have hnot' : s ∉ (fun s : ℝ ↦ s * r) ⁻¹' E := hsE
        simp only [Set.indicator_of_notMem hnot', shellWeight,
          smoothThickIndicator_eq_zero_of_not_mem hρ_pos hnot, mul_zero, le_refl]
    -- Change of variables `t = s * r` converts the integral to `(A_j / r) * volume(E ∩ [r/2, 2r])`.
    have hchg : ∫ s in (1 / 2 : ℝ)..2,
          ((fun s : ℝ ↦ s * r) ⁻¹' E).indicator (fun _ ↦ shellAmp α j) s =
        (shellAmp α j / r) * (volume (E ∩ Ioc (r / 2) (2 * r))).toReal := by
      have hrew : ∀ s : ℝ, ((fun s : ℝ ↦ s * r) ⁻¹' E).indicator (fun _ ↦ shellAmp α j) s =
          E.indicator (fun _ ↦ shellAmp α j) (s * r) := fun s ↦ by
        by_cases h : s * r ∈ E <;> simp [h]
      simp_rw [hrew]
      rw [intervalIntegral.integral_comp_mul_right
        (f := E.indicator (fun _ : ℝ ↦ shellAmp α j)) hr_pos.ne',
        intervalIntegral.integral_of_le (by linarith : 1 / 2 * r ≤ 2 * r),
        setIntegral_indicator hE_meas, setIntegral_const, smul_eq_mul,
        show (1 / 2 : ℝ) * r = r / 2 by ring, Measure.real,
        Set.inter_comm (Ioc (r / 2) (2 * r)) E]
      simp only [smul_eq_mul]
      ring
    -- Apply `volume_lineSlice_thickening_subdivide` to `[r/2, 2r]` with `K = 72 d + 1`.
    have hLK : (3 / 2 * r) / (K : ℝ) < h⁻¹ := by
      have hK_pos : (0 : ℝ) < K := by positivity
      rw [div_lt_iff₀ hK_pos]
      have hsqrt_le : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
        calc Real.sqrt (d : ℝ) ≤ Real.sqrt ((d : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = (d : ℝ) := Real.sqrt_sq (by linarith)
      have h72 : 3 / 2 * r ≤ 72 * Real.sqrt d * h⁻¹ := by linarith [hr.2]
      have hK_gt : 72 * Real.sqrt d < (K : ℝ) := by
        dsimp only [K]; push_cast; linarith
      have hinv_pos : 0 < h⁻¹ := inv_pos.mpr hh
      nlinarith
    have hsubd := volume_lineSlice_thickening_subdivide (d := d) hν (by linarith)
      (by positivity : 0 ≤ 3 * shellMollRad α j) hM (by omega : 1 ≤ K) hMν hY
      0 v hv_norm (r / 2) (3 / 2 * r) (by positivity) hLK
    have hIcc_eq : r / 2 + 3 / 2 * r = 2 * r := by ring
    rw [hIcc_eq, hτ_eq] at hsubd
    have hfrac_nn : 0 ≤ (K : ℝ) * (3 * shellRad j / (4 * ν * shellLog α j)) / (3 / 2 * r) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg K)
        (div_nonneg (mul_nonneg (by norm_num) (shellRad_pos j).le)
          (mul_nonneg (mul_nonneg (by norm_num) hν.le) hL_pos.le))) (by positivity)
    have hvol_le : (volume (E ∩ Ioc (r / 2) (2 * r))).toReal ≤
        (M : ℝ) ^ γ₁ * ((K : ℝ) * (3 * shellRad j / (4 * ν * shellLog α j)) / (3 / 2 * r)) ^ γ₁ *
          (3 / 2 * r) := by
      have hmono : volume (E ∩ Ioc (r / 2) (2 * r)) ≤ volume (E ∩ Icc (r / 2) (2 * r)) :=
        measure_mono (Set.inter_subset_inter_right E Set.Ioc_subset_Icc_self)
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmono.trans hsubd)
      have hnn_rhs : 0 ≤ (M : ℝ) ^ γ₁ *
          ((K : ℝ) * (3 * shellRad j / (4 * ν * shellLog α j)) / (3 / 2 * r)) ^ γ₁ *
            (3 / 2 * r) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hMpos.le _) (Real.rpow_nonneg hfrac_nn _))
          (by positivity)
      rwa [ENNReal.toReal_ofReal hnn_rhs] at htr
    have hratio_le : (K : ℝ) * (3 * shellRad j / (4 * ν * shellLog α j)) / (3 / 2 * r) ≤
        ((2 * (K : ℝ)) / ν) * (shellLog α j)⁻¹ := by
      have h1 : (K : ℝ) * (3 * shellRad j / (4 * ν * shellLog α j)) / (3 / 2 * r) =
          ((K : ℝ) * shellRad j / (2 * r * ν)) * (shellLog α j)⁻¹ := by
        field_simp [hν.ne', hL_pos.ne', hr_pos.ne']; ring
      rw [h1]
      refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hL_pos.le)
      have h2 : shellRad j / (2 * r) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [hr.1]
      calc (K : ℝ) * shellRad j / (2 * r * ν)
          = ((K : ℝ) / ν) * (shellRad j / (2 * r)) := by field_simp [hr_pos.ne', hν.ne']
        _ ≤ ((K : ℝ) / ν) * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (2 * (K : ℝ)) / ν := by ring
    have hrpow_le :
        ((K : ℝ) * (3 * shellRad j / (4 * ν * shellLog α j)) / (3 / 2 * r)) ^ γ₁ ≤
          ((2 * (K : ℝ)) / ν) ^ γ₁ * (shellLog α j) ^ (-γ₁) := by
      calc ((K : ℝ) * (3 * shellRad j / (4 * ν * shellLog α j)) / (3 / 2 * r)) ^ γ₁
          ≤ (((2 * (K : ℝ)) / ν) * (shellLog α j)⁻¹) ^ γ₁ :=
            Real.rpow_le_rpow hfrac_nn hratio_le hγ₁_pos.le
        _ = ((2 * (K : ℝ)) / ν) ^ γ₁ * ((shellLog α j)⁻¹) ^ γ₁ :=
            Real.mul_rpow (by positivity) (inv_nonneg.mpr hL_pos.le)
        _ = ((2 * (K : ℝ)) / ν) ^ γ₁ * (shellLog α j) ^ (-γ₁) := by
            rw [Real.inv_rpow hL_pos.le, Real.rpow_neg hL_pos.le]
    calc weightRadialAvg (shellWeight α Y j) (r • v)
        ≤ (shellAmp α j / r) * (volume (E ∩ Ioc (r / 2) (2 * r))).toReal := hle1.trans_eq hchg
      _ ≤ (shellAmp α j / r) *
            ((M : ℝ) ^ γ₁ * (((2 * (K : ℝ)) / ν) ^ γ₁ * (shellLog α j) ^ (-γ₁)) *
              (3 / 2 * r)) := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (shellAmp_pos hα_pos hj).le hr_pos.le)
          refine hvol_le.trans ?_
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg hMpos.le _)) (by positivity)
      _ = B := by dsimp only [B]; field_simp [hr_pos.ne']
  -- Integrate `B` against `(1 + r²)⁻¹` over `[r_j / 4, 8 r_j]` and simplify the log exponent.
  have hint_bd := integral_shell_div_le (shellRad_pos j) hB_nn hhint
    (fun r hr0 hlt ↦ weightRadialSup_shellWeight_eq_zero_of_lt hd hα_pos Y hj hr0 hlt)
    (fun r hgt ↦ weightRadialSup_shellWeight_eq_zero_of_gt hd hα_pos Y hj hgt) hsup_bd
  refine hint_bd.trans ?_
  have hexp_ge : 1 + γ₁ / 9 ≤ α + α * γ₁ / 3 := by
    dsimp only [α]; nlinarith
  have hlog_ge : (j : ℝ) * Real.log 2 ≤ Real.log (2 + shellRad j) := by
    have h1 : Real.log ((2 : ℝ) ^ j) = (j : ℝ) * Real.log 2 := Real.log_pow 2 j
    rw [← h1]
    exact Real.log_le_log (shellRad_pos j) (by unfold shellRad; linarith)
  have hjlog_pos : 0 < (j : ℝ) * Real.log 2 :=
    mul_pos (by exact_mod_cast (by omega : 0 < j)) (Real.log_pos (by norm_num))
  have hlog_pow_ge : ((j : ℝ) * Real.log 2) ^ (1 + γ₁ / 9) ≤
      (Real.log (2 + shellRad j)) ^ (α + α * γ₁ / 3) := by
    calc ((j : ℝ) * Real.log 2) ^ (1 + γ₁ / 9)
        ≤ (Real.log (2 + shellRad j)) ^ (1 + γ₁ / 9) :=
          Real.rpow_le_rpow hjlog_pos.le hlog_ge (by positivity)
      _ ≤ (Real.log (2 + shellRad j)) ^ (α + α * γ₁ / 3) :=
          Real.rpow_le_rpow_of_exponent_le hlog_gt1.le hexp_ge
  have hcomb : shellAmp α j * (shellLog α j) ^ (-γ₁) / shellRad j =
      ((Real.log (2 + shellRad j)) ^ (α + α * γ₁ / 3))⁻¹ := by
    have hlog_pos : 0 < Real.log (2 + shellRad j) := lt_trans zero_lt_one hlog_gt1
    rw [shellAmp, shellLog, ← Real.rpow_mul hlog_pos.le]
    have h1 : shellRad j / (Real.log (2 + shellRad j)) ^ α *
          (Real.log (2 + shellRad j)) ^ (α / 3 * -γ₁) / shellRad j =
        (Real.log (2 + shellRad j)) ^ (α / 3 * -γ₁) *
          ((Real.log (2 + shellRad j)) ^ α)⁻¹ := by
      field_simp [(shellRad_pos j).ne']
    rw [h1, ← Real.rpow_neg hlog_pos.le, ← Real.rpow_add hlog_pos, ← Real.rpow_neg hlog_pos.le]
    congr 1; ring
  have hrew : 128 * B / shellRad j =
      192 * (M : ℝ) ^ γ₁ * ((2 * (K : ℝ)) / ν) ^ γ₁ *
        (shellAmp α j * (shellLog α j) ^ (-γ₁) / shellRad j) := by
    dsimp only [B]; ring
  rw [hrew, hcomb, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hMpos.le _))
      (Real.rpow_nonneg (by positivity) _))
  exact inv_anti₀ (Real.rpow_pos_of_pos hjlog_pos _) hlog_pow_ge

/-! ### 5. Main theorem: existence of Kohn–Nirenberg BM weights for line-porous sets -/

/-- At most `4` dyadic integers `j` satisfy `2^j / 2 ≤ r ≤ 4 * 2^j`. -/
lemma card_active_dyadic_shells_le_four (S : Finset ℕ) (r : ℝ) (_hr : 0 < r) :
    (S.filter fun j ↦ shellRad j / 2 ≤ r ∧ r ≤ 4 * shellRad j).card ≤ 4 := by
  set F := S.filter fun j ↦ shellRad j / 2 ≤ r ∧ r ≤ 4 * shellRad j
  by_cases hne : F.Nonempty
  · let jmin := F.min' hne
    have hjmin : jmin ∈ F := Finset.min'_mem F hne
    have hmin_bd := (Finset.mem_filter.mp hjmin).2
    have hsub : F ⊆ Finset.Icc jmin (jmin + 3) := by
      intro j hj
      have hj_ge : jmin ≤ j := Finset.min'_le F j hj
      have hj_bd := (Finset.mem_filter.mp hj).2
      have hpow_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (jmin + 3) := by
        have h1 : shellRad j ≤ 8 * shellRad jmin := by linarith [hj_bd.1, hmin_bd.2]
        calc (2 : ℝ) ^ j = shellRad j := rfl
          _ ≤ 8 * shellRad jmin := h1
          _ = (2 : ℝ) ^ (jmin + 3) := by unfold shellRad; rw [pow_add]; ring
      have hj_le : j ≤ jmin + 3 := by
        by_contra hgt
        have hlt : (2 : ℝ) ^ (jmin + 3) < (2 : ℝ) ^ j :=
          pow_lt_pow_right₀ (by norm_num) (by omega)
        linarith
      exact Finset.mem_Icc.mpr ⟨hj_ge, hj_le⟩
    calc F.card ≤ (Finset.Icc jmin (jmin + 3)).card := Finset.card_le_card hsub
      _ = 4 := by rw [Nat.card_Icc]; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

/-- **Cohen's Kohn–Nirenberg Beurling–Malliavin weight construction for line-porous sets**
(Cohen §6.1): for every `d ≥ 1`, `ν ∈ (0, 1/3]`, and `μ > 1`, there exist `α ∈ (0, 1)`,
`C_reg > 0`, and `C_gr > 0` (independent of `h` and `Y`) such that every `ν`-line-porous subset
`Y ⊆ [-3 h⁻¹, 3 h⁻¹]^d` from scales `μ` to `h⁻¹` (`h ∈ (0, 1/100)`) admits a compactly supported
weight `ω : ℝᵈ → ℝ` satisfying `IsBMWeight C_reg C_gr ω` and
`ω(x) ≤ -(1/2) ‖x‖ / (log(2 + ‖x‖))^α` for all `x ∈ Y` with `‖x‖ ≥ 8`. -/
theorem exists_bmWeight_of_porousOnLines (hd : 1 ≤ d) {ν μ : ℝ}
    (hν : 0 < ν) (hν1 : ν ≤ 1 / 3) (hμ : 1 < μ) :
    ∃ (α C_reg C_gr : ℝ), α ∈ Ioo (0 : ℝ) 1 ∧ 0 < C_reg ∧ 0 < C_gr ∧
      ∀ (h : ℝ) (Y : Set ℝᵈ), h ∈ Ioo (0 : ℝ) (1 / 100) →
        Y ⊆ cube (-3 * h⁻¹) (3 * h⁻¹) → PorousOnLines ν μ h⁻¹ Y →
        ∃ ω : ℝᵈ → ℝ, IsBMWeight C_reg C_gr ω ∧ HasCompactSupport ω ∧
          ∀ x ∈ Y, 8 ≤ ‖x‖ → ω x ≤ -(1 / 2) * ‖x‖ / (Real.log (2 + ‖x‖)) ^ α := by
  let M : ℕ := max 3 (Nat.ceil (4 / ν))
  have hM3 : 3 ≤ M := le_max_left _ _
  have hMpos : (0 : ℝ) < M := by positivity
  have hM1 : (1 : ℝ) < M := by exact_mod_cast (by omega : 1 < M)
  have hMν : (1 : ℝ) / (M : ℝ) ≤ ν / 4 := by
    have hceil : 4 / ν ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 3 _)
    rw [div_le_div_iff₀ hMpos (by norm_num)]
    have := (div_le_iff₀ hν).mp hceil
    linarith
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos hM1
  set q : ℝ := ((M : ℝ) - 1) / (M : ℝ)
  have hq_pos : 0 < q := div_pos (by linarith) hMpos
  have hq_lt1 : q < 1 := by rw [div_lt_one hMpos]; linarith
  let γ₁ : ℝ := -Real.log q / Real.log (M : ℝ)
  have hγ₁_pos : 0 < γ₁ := div_pos (neg_pos.mpr (Real.log_neg hq_pos hq_lt1)) hlogM_pos
  have hγ₁_lt1 : γ₁ < 1 := by
    rw [show γ₁ = Real.log ((M : ℝ) / ((M : ℝ) - 1)) / Real.log (M : ℝ) by
      simp only [γ₁, q, ← Real.log_inv, inv_div]]
    rw [div_lt_one hlogM_pos]
    refine Real.log_lt_log (div_pos hMpos (by linarith)) ?_
    rw [div_lt_iff₀ (by linarith)]
    have hM3' : (3 : ℝ) ≤ M := by exact_mod_cast hM3
    nlinarith
  let α : ℝ := 1 - γ₁ / 6
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hα_lt1 : α < 1 := by dsimp only [α]; linarith
  obtain ⟨C_s, hCs_pos, hCs⟩ := exists_shellWeight_deriv_bound d
  let K : ℕ := 72 * d + 1
  let J₀ : ℕ := Nat.ceil (Real.log (36 * μ ^ 2) / Real.log 2) + 1
  have hsumm : Summable (fun j : ℕ ↦ ((j : ℝ) ^ (1 + γ₁ / 9))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  let C_dec : ℝ := 192 * (M : ℝ) ^ γ₁ * ((2 * (K : ℝ)) / ν) ^ γ₁ /
      (Real.log 2) ^ (1 + γ₁ / 9)
  have hCdec_pos : 0 < C_dec :=
    div_pos (mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hMpos _))
      (Real.rpow_pos_of_pos (by positivity) _))
      (Real.rpow_pos_of_pos (Real.log_pos (by norm_num)) _)
  let C_reg : ℝ := 4 * C_s
  let C_gr : ℝ := 192 * (J₀ : ℝ) + C_dec * ∑' j : ℕ, ((j : ℝ) ^ (1 + γ₁ / 9))⁻¹ + 1
  have hCgr_pos : 0 < C_gr := by
    have htsum_nn : 0 ≤ ∑' j : ℕ, ((j : ℝ) ^ (1 + γ₁ / 9))⁻¹ :=
      tsum_nonneg fun j ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg j) _)
    dsimp only [C_gr]; positivity
  refine ⟨α, C_reg, C_gr, ⟨hα_pos, hα_lt1⟩, by positivity, hCgr_pos,
    fun h Y hh hYsub hYpor ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  have hinv_gt : 100 < h⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hh_pos]
    simpa using hh.2
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt d := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
  have h6_gt8 : (8 : ℝ) < 6 * Real.sqrt d * h⁻¹ := by nlinarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let J_max : ℕ := ⌊Real.log (6 * Real.sqrt d * h⁻¹) / Real.log 2⌋₊
  have hJ_ge3 : 3 ≤ J_max := by
    have h3 : (3 : ℝ) ≤ Real.log (6 * Real.sqrt d * h⁻¹) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]
      have hlog8 : 3 * Real.log 2 = Real.log 8 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
      rw [hlog8]
      exact Real.log_le_log (by norm_num) h6_gt8.le
    exact Nat.le_floor h3
  have h2J_le : shellRad J_max ≤ 6 * Real.sqrt d * h⁻¹ := by
    have hpos : 0 ≤ Real.log (6 * Real.sqrt d * h⁻¹) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le
    have h1 : (J_max : ℝ) * Real.log 2 ≤ Real.log (6 * Real.sqrt d * h⁻¹) :=
      (le_div_iff₀ hlog2_pos).mp (Nat.floor_le hpos)
    have h2 : Real.log ((2 : ℝ) ^ J_max) ≤ Real.log (6 * Real.sqrt d * h⁻¹) := by
      rwa [Real.log_pow]
    exact (Real.log_le_log_iff (shellRad_pos J_max) (by linarith)).mp h2
  have h3_lt_2J : 3 * Real.sqrt d * h⁻¹ < shellRad J_max := by
    have h1 : Real.log (6 * Real.sqrt d * h⁻¹) < ((J_max + 1 : ℕ) : ℝ) * Real.log 2 := by
      have := (div_lt_iff₀ hlog2_pos).mp
        (Nat.lt_floor_add_one (Real.log (6 * Real.sqrt d * h⁻¹) / Real.log 2))
      simpa [Nat.cast_add, Nat.cast_one] using this
    have h2 : Real.log (6 * Real.sqrt d * h⁻¹) < Real.log ((2 : ℝ) ^ (J_max + 1)) := by
      rwa [Real.log_pow]
    have h3 : 6 * Real.sqrt d * h⁻¹ < (2 : ℝ) ^ (J_max + 1) :=
      (Real.log_lt_log_iff (by linarith) (by positivity)).mp h2
    rw [pow_succ] at h3
    unfold shellRad
    linarith
  let S : Finset ℕ := Finset.Icc 3 J_max
  let ω : ℝᵈ → ℝ := fun x ↦ -(∑ j ∈ S, shellWeight α Y j x)
  have hω_smooth : ContDiff ℝ (⊤ : ℕ∞) ω :=
    (ContDiff.sum fun j hj ↦ contDiff_shellWeight hα_pos Y (Finset.mem_Icc.mp hj).1).neg
  have hω_nonpos : ∀ x : ℝᵈ, ω x ≤ 0 := fun x ↦
    neg_nonpos.mpr (Finset.sum_nonneg fun j hj ↦
      shellWeight_nonneg hα_pos Y (Finset.mem_Icc.mp hj).1 x)
  have hω_zero_ball : ∀ x : ℝᵈ, ‖x‖ ≤ 2 → ω x = 0 := by
    intro x hx
    simp only [ω, neg_eq_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have h8 : (8 : ℝ) ≤ shellRad j := eight_le_shellRad (Finset.mem_Icc.mp hj).1
    exact shellWeight_eq_zero_of_norm_le Y j (by linarith)
  have hω_supp : ∀ x : ℝᵈ, 4 * shellRad J_max ≤ ‖x‖ → ω x = 0 := by
    intro x hx
    simp only [ω, neg_eq_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hle : shellRad j ≤ shellRad J_max :=
      pow_le_pow_right₀ (by norm_num) (Finset.mem_Icc.mp hj).2
    exact shellWeight_eq_zero_of_norm_ge Y j (by linarith)
  have hω_cs : HasCompactSupport ω := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall 0 (4 * shellRad J_max)) fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    rw [mem_closedBall, dist_zero_right]
    by_contra hgt
    exact hx (hω_supp x (le_of_not_ge hgt))
  -- Regularity bound (1.12): at most 4 active shells at each `x`.
  have hω_deriv : ∀ a : ℕ, a ≤ 3 → ∀ x : ℝᵈ,
      ‖iteratedFDeriv ℝ a ω x‖ ≤ C_reg * japBracket x ^ (1 - (a : ℤ)) := by
    intro a ha x
    by_cases hx0 : ‖x‖ = 0
    · have hnot : x ∉ tsupport ω := by
        have hopen : IsOpen (ball (0 : ℝᵈ) 2) := isOpen_ball
        have hdisj : Disjoint (ball (0 : ℝᵈ) 2) (Function.support ω) := by
          rw [Set.disjoint_left]
          intro y hy hy'
          rw [mem_ball_zero_iff] at hy
          exact hy' (hω_zero_ball y hy.le)
        have h0_mem : x ∈ ball (0 : ℝᵈ) 2 := by rw [mem_ball_zero_iff, hx0]; norm_num
        exact Set.disjoint_left.mp (hdisj.closure_right hopen) h0_mem
      have hzero : iteratedFDeriv ℝ a ω x = 0 := by
        by_contra hne
        exact hnot (support_iteratedFDeriv_subset a hne)
      rw [hzero, norm_zero]
      exact mul_nonneg (by positivity) (zpow_nonneg (japBracket_pos x).le _)
    · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      have hneg : iteratedFDeriv ℝ a ω x =
          -iteratedFDeriv ℝ a (fun u ↦ ∑ j ∈ S, shellWeight α Y j u) x :=
        iteratedFDeriv_neg_apply
      have hsum : iteratedFDeriv ℝ a (fun u ↦ ∑ j ∈ S, shellWeight α Y j u) x =
          ∑ j ∈ S, iteratedFDeriv ℝ a (shellWeight α Y j) x := by
        have hfn : (fun u ↦ ∑ j ∈ S, shellWeight α Y j u) = ∑ j ∈ S, shellWeight α Y j := by
          ext u; simp
        rw [hfn]
        exact iteratedFDeriv_sum_apply fun j hj ↦
          (contDiff_shellWeight hα_pos Y (Finset.mem_Icc.mp hj).1).contDiffAt.of_le (by simp)
      set F := S.filter fun j ↦ shellRad j / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 4 * shellRad j
      have hfilt : ∑ j ∈ S, iteratedFDeriv ℝ a (shellWeight α Y j) x =
          ∑ j ∈ F, iteratedFDeriv ℝ a (shellWeight α Y j) x := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hcond
        · rfl
        · symm
          by_contra hne
          exact hcond
            (tsupport_shellWeight_subset Y j (support_iteratedFDeriv_subset a (Ne.symm hne)))
      rw [hneg, norm_neg, hsum, hfilt]
      calc ‖∑ j ∈ F, iteratedFDeriv ℝ a (shellWeight α Y j) x‖
          ≤ ∑ j ∈ F, ‖iteratedFDeriv ℝ a (shellWeight α Y j) x‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ F, C_s * japBracket x ^ (1 - (a : ℤ)) :=
            Finset.sum_le_sum fun j hj ↦
              hCs hα_pos Y (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1 a ha x
        _ = (F.card : ℝ) * (C_s * japBracket x ^ (1 - (a : ℤ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 4 * (C_s * japBracket x ^ (1 - (a : ℤ))) := by
            refine mul_le_mul_of_nonneg_right ?_
              (mul_nonneg hCs_pos.le (zpow_nonneg (japBracket_pos x).le _))
            exact_mod_cast card_active_dyadic_shells_le_four S ‖x‖ hx_pos
        _ = C_reg * japBracket x ^ (1 - (a : ℤ)) := by dsimp only [C_reg]; ring
  -- Growth integral bound (1.13).
  have hω_int : IntegrableOn (fun r : ℝ ↦ weightRadialSup ω r / (1 + r ^ 2)) (Ioi 0) volume :=
    integrableOn_weightRadialSup_div_of_support_subset hd hω_smooth.continuous
      (mul_pos (by norm_num) (shellRad_pos J_max)) hω_supp
  have hshell_int : ∀ j ∈ S,
      IntegrableOn (fun r : ℝ ↦ weightRadialSup (shellWeight α Y j) r / (1 + r ^ 2))
        (Ioi 0) volume := fun j hj ↦
    integrableOn_weightRadialSup_div_of_support_subset hd
      (contDiff_shellWeight hα_pos Y (Finset.mem_Icc.mp hj).1).continuous
      (mul_pos (by norm_num) (shellRad_pos j))
      (fun x hx ↦ shellWeight_eq_zero_of_norm_ge Y j hx)
  have hω_growth : ∫ r in Ioi (0 : ℝ), weightRadialSup ω r / (1 + r ^ 2) ≤ C_gr := by
    have hpt : ∀ r ∈ Ioi (0 : ℝ),
        weightRadialSup ω r / (1 + r ^ 2) ≤
          ∑ j ∈ S, weightRadialSup (shellWeight α Y j) r / (1 + r ^ 2) := by
      intro r hr
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact weightRadialSup_finset_sum_le hd S (shellWeight α Y)
        (fun j hj ↦ (contDiff_shellWeight hα_pos Y (Finset.mem_Icc.mp hj).1).continuous)
        (fun j hj ↦ shellWeight_nonneg hα_pos Y (Finset.mem_Icc.mp hj).1) hr
    have hsum_int : ∫ r in Ioi (0 : ℝ), weightRadialSup ω r / (1 + r ^ 2) ≤
        ∑ j ∈ S, ∫ r in Ioi (0 : ℝ), weightRadialSup (shellWeight α Y j) r / (1 + r ^ 2) := by
      calc ∫ r in Ioi (0 : ℝ), weightRadialSup ω r / (1 + r ^ 2)
          ≤ ∫ r in Ioi (0 : ℝ),
              ∑ j ∈ S, weightRadialSup (shellWeight α Y j) r / (1 + r ^ 2) :=
            setIntegral_mono_on hω_int (integrable_finsetSum S hshell_int) measurableSet_Ioi hpt
        _ = ∑ j ∈ S, ∫ r in Ioi (0 : ℝ),
              weightRadialSup (shellWeight α Y j) r / (1 + r ^ 2) :=
            integral_finsetSum S hshell_int
    -- Split `S` into small shells (`j < J₀`) and large shells (`J₀ ≤ j`).
    let S_small := S.filter fun j ↦ j < J₀
    let S_large := S.filter fun j ↦ ¬ j < J₀
    have hsplit :
        ∑ j ∈ S, ∫ r in Ioi (0 : ℝ), weightRadialSup (shellWeight α Y j) r / (1 + r ^ 2) =
          (∑ j ∈ S_small,
              ∫ r in Ioi (0 : ℝ), weightRadialSup (shellWeight α Y j) r / (1 + r ^ 2)) +
          (∑ j ∈ S_large,
              ∫ r in Ioi (0 : ℝ), weightRadialSup (shellWeight α Y j) r / (1 + r ^ 2)) :=
      (Finset.sum_filter_add_sum_filter_not S (fun j ↦ j < J₀) _).symm
    have hsmall_bd : ∑ j ∈ S_small,
        ∫ r in Ioi (0 : ℝ), weightRadialSup (shellWeight α Y j) r / (1 + r ^ 2) ≤
        192 * (J₀ : ℝ) := by
      have hcard_le : S_small.card ≤ J₀ := by
        have hsub : S_small ⊆ Finset.range J₀ := fun j hj ↦
          Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
      calc ∑ j ∈ S_small,
              ∫ r in Ioi (0 : ℝ), weightRadialSup (shellWeight α Y j) r / (1 + r ^ 2)
          ≤ ∑ _j ∈ S_small, (192 : ℝ) :=
            Finset.sum_le_sum fun j hj ↦
              integral_shellWeight_trivial hd hα_pos Y
                (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
        _ = (S_small.card : ℝ) * 192 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (J₀ : ℝ) * 192 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by norm_num)
        _ = 192 * (J₀ : ℝ) := by ring
    have hlarge_bd : ∑ j ∈ S_large,
        ∫ r in Ioi (0 : ℝ), weightRadialSup (shellWeight α Y j) r / (1 + r ^ 2) ≤
        C_dec * ∑' j : ℕ, ((j : ℝ) ^ (1 + γ₁ / 9))⁻¹ := by
      have hterm : ∀ j ∈ S_large,
          ∫ r in Ioi (0 : ℝ), weightRadialSup (shellWeight α Y j) r / (1 + r ^ 2) ≤
            C_dec * ((j : ℝ) ^ (1 + γ₁ / 9))⁻¹ := by
        intro j hj
        have hjS := (Finset.mem_filter.mp hj).1
        have hj3 : 3 ≤ j := (Finset.mem_Icc.mp hjS).1
        have hjJ : j ≤ J_max := (Finset.mem_Icc.mp hjS).2
        have hjJ0 : J₀ ≤ j := Nat.le_of_not_lt (Finset.mem_filter.mp hj).2
        have hμj : 36 * μ ^ 2 ≤ shellRad j := by
          have h1 : Real.log (36 * μ ^ 2) / Real.log 2 ≤ (j : ℝ) := by
            have hceil : Real.log (36 * μ ^ 2) / Real.log 2 ≤
                (Nat.ceil (Real.log (36 * μ ^ 2) / Real.log 2) : ℝ) := Nat.le_ceil _
            have hj_ge : (Nat.ceil (Real.log (36 * μ ^ 2) / Real.log 2) : ℝ) ≤ (j : ℝ) := by
              exact_mod_cast (show Nat.ceil (Real.log (36 * μ ^ 2) / Real.log 2) ≤ j by omega)
            exact hceil.trans hj_ge
          have h2 : Real.log (36 * μ ^ 2) ≤ (j : ℝ) * Real.log 2 :=
            (div_le_iff₀ hlog2_pos).mp h1
          have h3 : Real.log (36 * μ ^ 2) ≤ Real.log ((2 : ℝ) ^ j) := by
            rwa [Real.log_pow]
          exact (Real.log_le_log_iff (by positivity) (shellRad_pos j)).mp h3
        have hrad_le : shellRad j ≤ 6 * Real.sqrt d * h⁻¹ :=
          (pow_le_pow_right₀ (by norm_num) hjJ).trans h2J_le
        have hpor := integral_shellWeight_porous hd hν hν1 hμ hh_pos hM3 hMν hYpor hj3 hμj hrad_le
        refine hpor.trans_eq ?_
        dsimp only [C_dec, γ₁, q, K]
        rw [Real.mul_rpow (Nat.cast_nonneg j) hlog2_pos.le]
        ring
      calc ∑ j ∈ S_large,
              ∫ r in Ioi (0 : ℝ), weightRadialSup (shellWeight α Y j) r / (1 + r ^ 2)
          ≤ ∑ j ∈ S_large, C_dec * ((j : ℝ) ^ (1 + γ₁ / 9))⁻¹ := Finset.sum_le_sum hterm
        _ = C_dec * ∑ j ∈ S_large, ((j : ℝ) ^ (1 + γ₁ / 9))⁻¹ := by rw [Finset.mul_sum]
        _ ≤ C_dec * ∑' j : ℕ, ((j : ℝ) ^ (1 + γ₁ / 9))⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ hCdec_pos.le
            exact hsumm.sum_le_tsum S_large fun j _ ↦
              inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg j) _)
    linarith [hsum_int, hsplit, hsmall_bd, hlarge_bd]
  -- Lower bound on `Y ∩ {‖x‖ ≥ 8}`.
  have hω_on_Y : ∀ x ∈ Y, 8 ≤ ‖x‖ → ω x ≤ -(1 / 2) * ‖x‖ / (Real.log (2 + ‖x‖)) ^ α := by
    intro x hxY hx8
    have hx_pos : 0 < ‖x‖ := by linarith
    have hx_norm_le : ‖x‖ ≤ 3 * Real.sqrt d * h⁻¹ := by
      have hx_cube := hYsub hxY
      rw [EuclideanSpace.norm_eq]
      have hsum_le : ∑ i : Fin d, ‖x i‖ ^ 2 ≤ (d : ℝ) * (3 * h⁻¹) ^ 2 := by
        calc ∑ i : Fin d, ‖x i‖ ^ 2
            ≤ ∑ _i : Fin d, (3 * h⁻¹) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hxi : -3 * h⁻¹ ≤ x i ∧ x i ≤ 3 * h⁻¹ := hx_cube i (Set.mem_univ i)
              have habs : |x i| ≤ 3 * h⁻¹ := abs_le.mpr ⟨by linarith, hxi.2⟩
              rw [Real.norm_eq_abs]
              nlinarith [abs_nonneg (x i)]
          _ = (d : ℝ) * (3 * h⁻¹) ^ 2 := by simp
      calc Real.sqrt (∑ i : Fin d, ‖x i‖ ^ 2)
          ≤ Real.sqrt ((d : ℝ) * (3 * h⁻¹) ^ 2) := Real.sqrt_le_sqrt hsum_le
        _ = Real.sqrt d * (3 * h⁻¹) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]
        _ = 3 * Real.sqrt d * h⁻¹ := by ring
    have hx_lt_2J : ‖x‖ < shellRad J_max := hx_norm_le.trans_lt h3_lt_2J
    let j : ℕ := ⌊Real.log ‖x‖ / Real.log 2⌋₊
    have hj3 : 3 ≤ j := by
      have h3 : (3 : ℝ) ≤ Real.log ‖x‖ / Real.log 2 := by
        rw [le_div_iff₀ hlog2_pos]
        have hlog8 : 3 * Real.log 2 = Real.log 8 := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
        rw [hlog8]
        exact Real.log_le_log (by norm_num) hx8
      exact Nat.le_floor h3
    have h2j_le : shellRad j ≤ ‖x‖ := by
      have hpos : 0 ≤ Real.log ‖x‖ / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le
      have h1 : (j : ℝ) * Real.log 2 ≤ Real.log ‖x‖ :=
        (le_div_iff₀ hlog2_pos).mp (Nat.floor_le hpos)
      have h2 : Real.log ((2 : ℝ) ^ j) ≤ Real.log ‖x‖ := by rwa [Real.log_pow]
      exact (Real.log_le_log_iff (shellRad_pos j) hx_pos).mp h2
    have hx_lt_2j1 : ‖x‖ < 2 * shellRad j := by
      have h1 : Real.log ‖x‖ < ((j + 1 : ℕ) : ℝ) * Real.log 2 := by
        have := (div_lt_iff₀ hlog2_pos).mp (Nat.lt_floor_add_one (Real.log ‖x‖ / Real.log 2))
        simpa [Nat.cast_add, Nat.cast_one] using this
      have h2 : Real.log ‖x‖ < Real.log ((2 : ℝ) ^ (j + 1)) := by rwa [Real.log_pow]
      have h3 : ‖x‖ < (2 : ℝ) ^ (j + 1) := (Real.log_lt_log_iff hx_pos (by positivity)).mp h2
      rw [pow_succ] at h3
      unfold shellRad; linarith
    have hj_le_J : j ≤ J_max := by
      by_contra hgt
      have hlt : shellRad J_max < shellRad j := pow_lt_pow_right₀ (by norm_num) (by omega)
      linarith
    have hjS : j ∈ S := Finset.mem_Icc.mpr ⟨hj3, hj_le_J⟩
    have hshell_eq : shellWeight α Y j x = shellAmp α j := by
      have hnorm1 : 1 ≤ ‖(shellRad j)⁻¹ • x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (shellRad_pos j), inv_mul_eq_div,
          one_le_div (shellRad_pos j)]
        exact h2j_le
      have hnorm2 : ‖(shellRad j)⁻¹ • x‖ ≤ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (shellRad_pos j), inv_mul_eq_div,
          div_le_iff₀ (shellRad_pos j)]
        linarith
      rw [shellWeight, dyadicCutoff₀_eq_one_of_mem hnorm1 hnorm2,
        smoothThickIndicator_eq_one_of_mem (shellMollRad_pos hα_pos hj3) hxY, mul_one, mul_one]
    have hsum_ge : shellAmp α j ≤ ∑ k ∈ S, shellWeight α Y k x := by
      rw [← hshell_eq]
      exact Finset.single_le_sum
        (fun k hk ↦ shellWeight_nonneg hα_pos Y (Finset.mem_Icc.mp hk).1 x) hjS
    have hamp_ge : (1 / 2 : ℝ) * ‖x‖ / (Real.log (2 + ‖x‖)) ^ α ≤ shellAmp α j := by
      rw [shellAmp]
      have hlog_pos : 0 < Real.log (2 + shellRad j) :=
        lt_trans zero_lt_one (one_lt_log_two_add_shellRad hj3)
      have hlog_mono : (Real.log (2 + shellRad j)) ^ α ≤ (Real.log (2 + ‖x‖)) ^ α :=
        Real.rpow_le_rpow hlog_pos.le (Real.log_le_log (by linarith [shellRad_pos j]) (by linarith))
          hα_pos.le
      calc (1 / 2 : ℝ) * ‖x‖ / (Real.log (2 + ‖x‖)) ^ α
          ≤ shellRad j / (Real.log (2 + ‖x‖)) ^ α :=
            div_le_div_of_nonneg_right (by linarith)
              (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
        _ ≤ shellRad j / (Real.log (2 + shellRad j)) ^ α :=
            div_le_div_of_nonneg_left (shellRad_pos j).le
              (Real.rpow_pos_of_pos hlog_pos α) hlog_mono
    have hneg_eq : -(1 / 2) * ‖x‖ / (Real.log (2 + ‖x‖)) ^ α =
        -((1 / 2 : ℝ) * ‖x‖ / (Real.log (2 + ‖x‖)) ^ α) := by ring
    rw [hneg_eq]
    dsimp only [ω]
    linarith
  exact ⟨ω, ⟨hω_nonpos, hω_smooth, hω_zero_ball, hω_deriv, hω_int, hω_growth⟩, hω_cs, hω_on_Y⟩

/-- Version of `exists_bmWeight_of_porousOnLines` removing the `ν ≤ 1/3` assumption via
`porousOnLines_mono_nu`. -/
theorem exists_bmWeight_of_porousOnLines_pos (hd : 1 ≤ d) {ν μ : ℝ}
    (hν : 0 < ν) (hμ : 1 < μ) :
    ∃ (α C_reg C_gr : ℝ), α ∈ Ioo (0 : ℝ) 1 ∧ 0 < C_reg ∧ 0 < C_gr ∧
      ∀ (h : ℝ) (Y : Set ℝᵈ), h ∈ Ioo (0 : ℝ) (1 / 100) →
        Y ⊆ cube (-3 * h⁻¹) (3 * h⁻¹) → PorousOnLines ν μ h⁻¹ Y →
        ∃ ω : ℝᵈ → ℝ, IsBMWeight C_reg C_gr ω ∧ HasCompactSupport ω ∧
          ∀ x ∈ Y, 8 ≤ ‖x‖ → ω x ≤ -(1 / 2) * ‖x‖ / (Real.log (2 + ‖x‖)) ^ α := by
  let ν' : ℝ := min ν (1 / 3)
  have hν'_pos : 0 < ν' := lt_min hν (by norm_num)
  have hν'_le : ν' ≤ 1 / 3 := min_le_right _ _
  obtain ⟨α, C_reg, C_gr, hα, hCreg, hCgr, hmain⟩ :=
    exists_bmWeight_of_porousOnLines (d := d) hd hν'_pos hν'_le hμ
  exact ⟨α, C_reg, C_gr, hα, hCreg, hCgr, fun h Y hh hYsub hYpor ↦
    hmain h Y hh hYsub (porousOnLines_mono_nu (min_le_left _ _) hYpor (by linarith))⟩

end MathlibExt.Analysis.Fourier.FractalUncertaintyWeight
