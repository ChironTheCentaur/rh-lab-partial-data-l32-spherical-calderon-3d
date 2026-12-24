/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.AddCircle
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuChiralGauge

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Singular Weighted-Tent Spectral Continuity for the Chiral Almost Mathieu Operator

This module proves the `o(1/q)` spectral approximation estimate needed to close the critical
(`|λ| = 1`) Ten Martini problem for every irrational frequency `α`:

1. **Odd-denominator Dirichlet approximation (`exists_odd_dirichlet_approx`):**
   for every irrational `β` and every `M : ℕ`, there exist `p : ℤ` and odd `q : ℕ` with `M < q`,
   `3 ≤ q`, `IsCoprime p (q : ℤ)`, and `|β - p / q| < 1 / q²`. Proved elementarily from Dirichlet
   pigeonhole and consecutive strict record-breakers (no continued-fraction machinery required).
2. **Uniform Weyl ergodic lower bound (`exists_uniform_chiralWeight_sum_ge`):**
   for the smooth 1-periodic weight `chiralWeight R x = (4 sin²(2πx) + R⁻²)^{-1/2}`, which
   satisfies `|2 sin(2πx)| · chiralWeight R x ≤ 1` everywhere and has diverging integral
   `∫₀¹ chiralWeight R ≥ (8π)⁻¹ log R`, density of trigonometric polynomials
   (`span_fourier_closure_eq_top`) plus uniform geometric-sum cancellation for irrational rotations
   gives arbitrarily large uniform ergodic averages `∑_{n < L} chiralWeight R (θ + n β) ≥ B · L`
   for all `L ≥ L₀` and all `θ : ℝ`.
3. **Flat-top weighted-tent spectral approximation (`exists_chiral_singular_approx`):**
   using stride-`L` flat-top cutoffs whose left and right ramps increment proportionally to
   `chiralWeight R (θ + n β)`, every commutator bond satisfies `|b_n (χ(n+1) - χ(n))| ≤ (B L)⁻¹`,
   yielding `dist z w ≤ 8 / (B L) + 24 π L |β - p / q|` to a rational chiral spectrum.
4. **Combined `o(1/q)` approximation (`exists_odd_rational_chiral_approx`):**
   for every irrational `β` and `ε > 0`, there exist `p : ℤ`, odd `q ≥ 3` (`IsCoprime p q`), and
   `δ > 0` with `4 π / q + 2 q δ < ε` such that every `z ∈ σ(chiralMathieuCLM β θ)` lies within
   `δ` of `σ(chiralMathieuCLM (p / q) θ')` for some `θ' : ℝ`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

open Complex Filter Topology MeasureTheory
open scoped ENNReal

section OddDirichletApproximation

/-- Distance of `s * β` to the nearest integer. -/
private noncomputable def distInt (β : ℝ) (s : ℕ) : ℝ :=
  |(s : ℝ) * β - (round ((s : ℝ) * β) : ℝ)|

private theorem distInt_le_abs (β : ℝ) (s : ℕ) (r : ℤ) :
    distInt β s ≤ |(s : ℝ) * β - (r : ℝ)| := by
  unfold distInt
  have h1 : |(s : ℝ) * β - (round ((s : ℝ) * β) : ℝ)| ≤ 1 / 2 := abs_sub_round _
  by_cases h : r = round ((s : ℝ) * β)
  · rw [h]
  · have hge1 : (1 : ℝ) ≤ |(round ((s : ℝ) * β) : ℝ) - (r : ℝ)| := by
      have hne : round ((s : ℝ) * β) - r ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      have h1Z : (1 : ℤ) ≤ |round ((s : ℝ) * β) - r| := Int.one_le_abs hne
      have h1R : (1 : ℝ) ≤ ((|round ((s : ℝ) * β) - r| : ℤ) : ℝ) := by exact_mod_cast h1Z
      simpa [Int.cast_abs, Int.cast_sub] using h1R
    have htri : |(round ((s : ℝ) * β) : ℝ) - (r : ℝ)| ≤
        |(s : ℝ) * β - (round ((s : ℝ) * β) : ℝ)| + |(s : ℝ) * β - (r : ℝ)| := by
      have heq : (round ((s : ℝ) * β) : ℝ) - (r : ℝ) =
          -((s : ℝ) * β - (round ((s : ℝ) * β) : ℝ)) + ((s : ℝ) * β - (r : ℝ)) := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    linarith

private theorem distInt_pos {β : ℝ} (hβ : Irrational β) {s : ℕ} (hs : 1 ≤ s) :
    0 < distInt β s := by
  unfold distInt
  rw [abs_pos, sub_ne_zero]
  intro heq
  have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have hrat : β = (((round ((s : ℝ) * β) : ℚ) / (s : ℚ) : ℚ) : ℝ) := by
    push_cast
    exact (eq_div_iff hs0).mpr (by linarith)
  exact hβ ⟨(round ((s : ℝ) * β) : ℚ) / (s : ℚ), hrat.symm⟩

/-- Standard Dirichlet pigeonhole: for every `Q ≥ 1`, some `1 ≤ s ≤ Q` satisfies
`distInt β s < 1 / Q` (strict since `β` is irrational). -/
private theorem exists_dirichlet_pigeonhole {β : ℝ} (_hβ : Irrational β) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ Q ∧ distInt β s < 1 / (Q : ℝ) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  let bucket : Fin (Q + 1) → Fin Q := fun k =>
    ⟨Nat.floor ((Q : ℝ) * Int.fract ((k : ℕ) * β)), by
      have hfr := Int.fract_lt_one (((k : ℕ) : ℝ) * β)
      have hlt : (Q : ℝ) * Int.fract (((k : ℕ) : ℝ) * β) < (Q : ℝ) := by nlinarith
      exact (Nat.floor_lt (by positivity)).mpr hlt⟩
  have hcard : Fintype.card (Fin Q) < Fintype.card (Fin (Q + 1)) := by simp
  obtain ⟨k₁, k₂, hne, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  wlog hlt : (k₁ : ℕ) < (k₂ : ℕ) generalizing k₁ k₂
  · exact this k₂ k₁ hne.symm hbeq.symm (by omega)
  set s : ℕ := (k₂ : ℕ) - (k₁ : ℕ)
  set r : ℤ := ⌊((k₂ : ℕ) : ℝ) * β⌋ - ⌊((k₁ : ℕ) : ℝ) * β⌋
  have hs1 : 1 ≤ s := by omega
  have hsQ : s ≤ Q := by omega
  have hval : Nat.floor ((Q : ℝ) * Int.fract (((k₁ : ℕ) : ℝ) * β)) =
      Nat.floor ((Q : ℝ) * Int.fract (((k₂ : ℕ) : ℝ) * β)) := congrArg Fin.val hbeq
  set m : ℕ := Nat.floor ((Q : ℝ) * Int.fract (((k₁ : ℕ) : ℝ) * β))
  have hm1_lo : (m : ℝ) ≤ (Q : ℝ) * Int.fract (((k₁ : ℕ) : ℝ) * β) :=
    Nat.floor_le (by positivity)
  have hm1_hi : (Q : ℝ) * Int.fract (((k₁ : ℕ) : ℝ) * β) < (m : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hm2_lo : (m : ℝ) ≤ (Q : ℝ) * Int.fract (((k₂ : ℕ) : ℝ) * β) := by
    rw [hval]; exact Nat.floor_le (by positivity)
  have hm2_hi : (Q : ℝ) * Int.fract (((k₂ : ℕ) : ℝ) * β) < (m : ℝ) + 1 := by
    rw [hval]; exact Nat.lt_floor_add_one _
  have hdiff_lt :
      |Int.fract (((k₂ : ℕ) : ℝ) * β) - Int.fract (((k₁ : ℕ) : ℝ) * β)| < 1 / (Q : ℝ) := by
    rw [abs_lt]
    constructor
    · have h1 :
          -1 < (Q : ℝ) * (Int.fract (((k₂ : ℕ) : ℝ) * β) - Int.fract (((k₁ : ℕ) : ℝ) * β)) := by
        linarith
      have h2 := (div_lt_iff₀' hQpos).mpr h1
      rw [neg_div] at h2
      linarith
    · have h1 :
          (Q : ℝ) * (Int.fract (((k₂ : ℕ) : ℝ) * β) - Int.fract (((k₁ : ℕ) : ℝ) * β)) < 1 := by
        linarith
      have h2 := (lt_div_iff₀' hQpos).mpr h1
      linarith
  have heq : (s : ℝ) * β - (r : ℝ) =
      Int.fract (((k₂ : ℕ) : ℝ) * β) - Int.fract (((k₁ : ℕ) : ℝ) * β) := by
    have hs_cast : (s : ℝ) = ((k₂ : ℕ) : ℝ) - ((k₁ : ℕ) : ℝ) := by
      dsimp only [s]; rw [Nat.cast_sub hlt.le]
    rw [hs_cast]
    simp only [r, Int.cast_sub, Int.fract]
    ring
  refine ⟨s, hs1, hsQ, (distInt_le_abs β s r).trans_lt ?_⟩
  rwa [heq]

/-- Given any `t ≥ 1`, there exists a minimal strict record-breaker `s > t` of `distInt β`,
automatically satisfying `IsCoprime (round (s * β)) s`, `distInt β s < 1 / s`, and
`∀ 1 ≤ k < s, distInt β s < distInt β k` (in fact `min_{1 ≤ j ≤ t} distInt β j ≤ distInt β k`). -/
private theorem exists_minimal_record_breaker {β : ℝ} (hβ : Irrational β) {t : ℕ} (ht : 1 ≤ t) :
    ∃ s : ℕ, t < s ∧
      (∀ k : ℕ, 1 ≤ k → k < s → distInt β s < distInt β k) ∧
      (∀ k : ℕ, 1 ≤ k → k < s → ∃ j : ℕ, 1 ≤ j ∧ j ≤ t ∧ distInt β j ≤ distInt β k) ∧
      IsCoprime (round ((s : ℝ) * β)) (s : ℤ) ∧
      distInt β s < 1 / (s : ℝ) := by
  classical
  set S_t : Finset ℕ := Finset.Icc 1 t
  have hS_ne : S_t.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ht⟩⟩
  obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := S_t.exists_min_image (distInt β) hS_ne
  set δ : ℝ := distInt β j₀
  have hδ_pos : 0 < δ := distInt_pos hβ (Finset.mem_Icc.mp hj₀_mem).1
  have hex : ∃ s : ℕ, 1 ≤ s ∧ distInt β s < δ := by
    set Q : ℕ := max t (Nat.ceil (1 / δ) + 1)
    have hQ1 : 1 ≤ Q := by omega
    obtain ⟨s, hs1, _, hsd⟩ := exists_dirichlet_pigeonhole hβ hQ1
    refine ⟨s, hs1, hsd.trans ?_⟩
    have hQ_gt : 1 / δ < (Q : ℝ) := by
      have hceil := Nat.le_ceil (1 / δ)
      have hlt : (Nat.ceil (1 / δ) : ℝ) < (Q : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (1 / δ) < Q)
      linarith
    exact (div_lt_iff₀ (by exact_mod_cast (by omega : 0 < Q))).mpr
      ((div_lt_iff₀ hδ_pos).mp hQ_gt |> fun h => by linarith)
  set s : ℕ := Nat.find hex
  have hs_spec : 1 ≤ s ∧ distInt β s < δ := Nat.find_spec hex
  have hs_min : ∀ k : ℕ, 1 ≤ k → k < s → δ ≤ distInt β k := fun k hk1 hks => by
    by_contra hlt
    push Not at hlt
    exact Nat.find_min hex hks ⟨hk1, hlt⟩
  have hst : t < s := by
    by_contra hle
    push Not at hle
    have hmem : s ∈ S_t := Finset.mem_Icc.mpr ⟨hs_spec.1, by omega⟩
    have := hj₀_min s hmem
    linarith
  have hlt_all : ∀ k : ℕ, 1 ≤ k → k < s → distInt β s < distInt β k := fun k hk1 hks =>
    hs_spec.2.trans_le (hs_min k hk1 hks)
  have hcop : IsCoprime (round ((s : ℝ) * β)) (s : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    set g : ℕ := (round ((s : ℝ) * β)).gcd (s : ℤ)
    by_contra hg1
    have hgs : g ∣ s := by
      have := Int.gcd_dvd_right (round ((s : ℝ) * β)) (s : ℤ)
      exact Int.natCast_dvd_natCast.mp this
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hgs (by omega)
    have hg2 : 2 ≤ g := by omega
    have hgr : (g : ℤ) ∣ round ((s : ℝ) * β) := Int.gcd_dvd_left _ _
    obtain ⟨k, hk_eq⟩ := hgs
    obtain ⟨m, hm_eq⟩ := hgr
    have hk1 : 1 ≤ k := by nlinarith
    have hks : k < s := by nlinarith
    have hle_k : distInt β k ≤ distInt β s / (g : ℝ) := by
      have h1 := distInt_le_abs β k m
      have h2 : |(k : ℝ) * β - (m : ℝ)| = distInt β s / (g : ℝ) := by
        unfold distInt
        have hsR : (s : ℝ) = (g : ℝ) * (k : ℝ) := by exact_mod_cast hk_eq
        have hrR : (round ((s : ℝ) * β) : ℝ) = (g : ℝ) * (m : ℝ) := by exact_mod_cast hm_eq
        rw [hrR, hsR]
        have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
        rw [show (g : ℝ) * (k : ℝ) * β - (g : ℝ) * (m : ℝ) =
            (g : ℝ) * ((k : ℝ) * β - (m : ℝ)) by ring,
          abs_mul, abs_of_pos hgR, mul_div_cancel_left₀ _ hgR.ne']
      exact h1.trans_eq h2
    have hlt_k := hlt_all k hk1 hks
    have hgR : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg2
    have hs_pos : 0 < distInt β s := distInt_pos hβ hs_spec.1
    have hdiv_lt : distInt β s / (g : ℝ) < distInt β s :=
      (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
    linarith
  have hdir : distInt β s < 1 / (s : ℝ) := by
    obtain ⟨k, hk1, hks, hkd⟩ := exists_dirichlet_pigeonhole hβ hs_spec.1
    rcases eq_or_lt_of_le hks with rfl | hlt
    · exact hkd
    · exact (hlt_all k hk1 hlt).trans hkd
  refine ⟨s, hst, hlt_all,
    fun k hk1 hks => ⟨j₀, (Finset.mem_Icc.mp hj₀_mem).1, (Finset.mem_Icc.mp hj₀_mem).2,
      hs_min k hk1 hks⟩, hcop, hdir⟩

/-- **Odd-denominator Dirichlet approximation (elementary, zero continued fractions):**
For every irrational `β : ℝ` and lower bound `M : ℕ`, there exist `p : ℤ` and odd `q : ℕ`
with `M < q`, `3 ≤ q`, `IsCoprime p (q : ℤ)`, and `|β - p / q| < 1 / q²`. -/
public theorem exists_odd_dirichlet_approx {β : ℝ} (hβ : Irrational β) (M : ℕ) :
    ∃ (p : ℤ) (q : ℕ), M < q ∧ 3 ≤ q ∧ Odd q ∧ IsCoprime p (q : ℤ) ∧
      |β - (p : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 := by
  have hfinish : ∀ (s : ℕ), M < s → 3 ≤ s → Odd s →
      IsCoprime (round ((s : ℝ) * β)) (s : ℤ) → distInt β s < 1 / (s : ℝ) →
      ∃ (p : ℤ) (q : ℕ), M < q ∧ 3 ≤ q ∧ Odd q ∧ IsCoprime p (q : ℤ) ∧
        |β - (p : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 := by
    intro s hMs hs3 hsodd hcop hdir
    refine ⟨round ((s : ℝ) * β), s, hMs, hs3, hsodd, hcop, ?_⟩
    have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have heq : |β - (round ((s : ℝ) * β) : ℝ) / (s : ℝ)| = distInt β s / (s : ℝ) := by
      unfold distInt
      rw [show β - (round ((s : ℝ) * β) : ℝ) / (s : ℝ) =
          ((s : ℝ) * β - (round ((s : ℝ) * β) : ℝ)) / (s : ℝ) by field_simp [hspos.ne'],
        abs_div, abs_of_pos hspos]
    rw [heq, div_lt_iff₀ hspos]
    calc distInt β s < 1 / (s : ℝ) := hdir
      _ = 1 / (s : ℝ) ^ 2 * (s : ℝ) := by field_simp [hspos.ne']
  set t₀ : ℕ := max M 2
  obtain ⟨s₁, hs₁_gt, hs₁_lt, _, hcop₁, hdir₁⟩ :=
    exists_minimal_record_breaker hβ (t := t₀) (by omega)
  rcases Nat.even_or_odd s₁ with hs₁_ev | hs₁_odd
  · obtain ⟨s₂, hs₂_gt, hs₂_lt, hs₂_min, hcop₂, hdir₂⟩ :=
      exists_minimal_record_breaker hβ (t := s₁) (by omega)
    have hs₁_le_all : ∀ k : ℕ, 1 ≤ k → k < s₂ → distInt β s₁ ≤ distInt β k := by
      intro k hk1 hks₂
      obtain ⟨j, hj1, hjs₁, hjk⟩ := hs₂_min k hk1 hks₂
      rcases eq_or_lt_of_le hjs₁ with rfl | hjlt
      · exact hjk
      · exact (hs₁_lt j hj1 hjlt).le.trans hjk
    have hs₂_odd : Odd s₂ := by
      by_contra hnot
      have hs₂_ev : Even s₂ := Nat.not_odd_iff_even.mp hnot
      set r₁ : ℤ := round ((s₁ : ℝ) * β)
      set r₂ : ℤ := round ((s₂ : ℝ) * β)
      have hr₁_odd : ¬ (2 : ℤ) ∣ r₁ := by
        intro h2r
        have h2s : (2 : ℤ) ∣ (s₁ : ℤ) := by obtain ⟨a, ha⟩ := hs₁_ev; exact ⟨a, by omega⟩
        obtain ⟨u, v, huv⟩ := hcop₁
        have h21 : (2 : ℤ) ∣ 1 := by
          rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right h2r u) (dvd_mul_of_dvd_right h2s v)
        omega
      have hr₂_odd : ¬ (2 : ℤ) ∣ r₂ := by
        intro h2r
        have h2s : (2 : ℤ) ∣ (s₂ : ℤ) := by obtain ⟨a, ha⟩ := hs₂_ev; exact ⟨a, by omega⟩
        obtain ⟨u, v, huv⟩ := hcop₂
        have h21 : (2 : ℤ) ∣ 1 := by
          rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right h2r u) (dvd_mul_of_dvd_right h2s v)
        omega
      set e₁ : ℝ := (s₁ : ℝ) * β - (r₁ : ℝ)
      set e₂ : ℝ := (s₂ : ℝ) * β - (r₂ : ℝ)
      have he₁_eq : distInt β s₁ = |e₁| := rfl
      have he₂_pos : 0 < |e₂| := distInt_pos hβ (by omega)
      have he₂_lt : |e₂| < |e₁| := hs₂_lt s₁ (by omega) hs₂_gt
      by_cases hsign : 0 ≤ e₁ * e₂
      · -- Same sign: `k = s₂ - s₁` has `1 ≤ k < s₂` and `|e₂ - e₁| = |e₁| - |e₂| < |e₁|`
        set k : ℕ := s₂ - s₁
        set m : ℤ := r₂ - r₁
        have hk1 : 1 ≤ k := by omega
        have hks₂ : k < s₂ := by omega
        have hdiff : (k : ℝ) * β - (m : ℝ) = e₂ - e₁ := by
          have hkR : (k : ℝ) = (s₂ : ℝ) - (s₁ : ℝ) := by dsimp [k]; rw [Nat.cast_sub hs₂_gt.le]
          rw [hkR]; dsimp [m, e₁, e₂]; push_cast; ring
        have habs_lt : |e₂ - e₁| < |e₁| := by
          rcases lt_or_gt_of_ne (abs_pos.mp he₂_pos) with h2neg | h2pos
          · have h1neg : e₁ ≤ 0 := by nlinarith
            rw [abs_of_nonpos h1neg] at he₂_lt ⊢
            rw [abs_of_neg h2neg] at he₂_lt
            rw [abs_of_pos (by linarith)]; linarith
          · have h1pos : 0 ≤ e₁ := by nlinarith
            rw [abs_of_nonneg h1pos] at he₂_lt ⊢
            rw [abs_of_pos h2pos] at he₂_lt
            rw [abs_of_neg (by linarith)]; linarith
        have hle := hs₁_le_all k hk1 hks₂
        have hbd : distInt β k ≤ |e₂ - e₁| := by rw [← hdiff]; exact distInt_le_abs β k m
        linarith
      · -- Opposite sign: `k = (s₁ + s₂) / 2`, `m = (r₁ + r₂) / 2` satisfy `1 ≤ k < s₂` and
        -- `|k β - m| = |e₁ + e₂| / 2 < |e₁|`
        push Not at hsign
        obtain ⟨a₁, ha₁⟩ := hs₁_ev
        obtain ⟨a₂, ha₂⟩ := hs₂_ev
        set k : ℕ := a₁ + a₂
        have hk1 : 1 ≤ k := by omega
        have hks₂ : k < s₂ := by omega
        have h2r : (2 : ℤ) ∣ r₁ + r₂ := by omega
        obtain ⟨m, hm_eq⟩ := h2r
        have havg : (k : ℝ) * β - (m : ℝ) = (e₁ + e₂) / 2 := by
          have hs_sum : (s₁ : ℝ) + (s₂ : ℝ) = 2 * (k : ℝ) := by
            have : s₁ + s₂ = 2 * k := by omega
            exact_mod_cast this
          have hr_sum : (r₁ : ℝ) + (r₂ : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm_eq
          have hmul : ((s₁ : ℝ) + (s₂ : ℝ)) * β = 2 * (k : ℝ) * β := by rw [hs_sum]
          dsimp [e₁, e₂]; linarith
        have habs_lt : |(e₁ + e₂) / 2| < |e₁| := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have htri : |e₁ + e₂| ≤ |e₁| + |e₂| := abs_add_le e₁ e₂
          linarith
        have hle := hs₁_le_all k hk1 hks₂
        have hbd : distInt β k ≤ |(e₁ + e₂) / 2| := by rw [← havg]; exact distInt_le_abs β k m
        linarith
    exact hfinish s₂ (by omega) (by omega) hs₂_odd hcop₂ hdir₂
  · exact hfinish s₁ (by omega) (by omega) hs₁_odd hcop₁ hdir₁

end OddDirichletApproximation

section UniformWeylLowerBound

/-- Smooth, strictly positive, 1-periodic singular weight
`chiralWeight R x = 1 / √(4 sin²(2π x) + R⁻²)`. -/
noncomputable def chiralWeight (R : ℝ) (x : ℝ) : ℝ :=
  1 / Real.sqrt (4 * Real.sin (2 * Real.pi * x) ^ 2 + R⁻¹ ^ 2)

private theorem chiralWeight_pos {R : ℝ} (hR : 0 < R) (x : ℝ) : 0 < chiralWeight R x := by
  unfold chiralWeight
  have h1 : 0 < 4 * Real.sin (2 * Real.pi * x) ^ 2 + R⁻¹ ^ 2 := by positivity
  exact one_div_pos.mpr (Real.sqrt_pos.mpr h1)

private theorem chiralWeight_periodic (R : ℝ) : Function.Periodic (chiralWeight R) 1 := by
  intro x
  unfold chiralWeight
  have harg : 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi := by ring
  rw [harg, Real.sin_add_two_pi]

private theorem continuous_chiralWeight {R : ℝ} (hR : 0 < R) : Continuous (chiralWeight R) := by
  unfold chiralWeight
  refine continuous_const.div ?_ (fun x => (Real.sqrt_pos.mpr (by positivity)).ne')
  fun_prop

private theorem abs_chiralHopping_mul_chiralWeight_le {R : ℝ} (hR : 0 < R) (x : ℝ) :
    |2 * Real.sin (2 * Real.pi * x)| * chiralWeight R x ≤ 1 := by
  unfold chiralWeight
  set s := Real.sqrt (4 * Real.sin (2 * Real.pi * x) ^ 2 + R⁻¹ ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  rw [mul_one_div, div_le_one hs]
  have hsq : |2 * Real.sin (2 * Real.pi * x)| ^ 2 ≤ s ^ 2 := by
    rw [sq_abs, Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg R⁻¹]
  exact le_of_sq_le_sq hsq hs.le

/-- Elementary logarithmic divergence of `∫₀¹ chiralWeight R x dx ≥ (8π)⁻¹ log R` for `R ≥ 1`. -/
private theorem integral_chiralWeight_ge {R : ℝ} (hR : 1 ≤ R) :
    (1 / (8 * Real.pi)) * Real.log R ≤ ∫ x in (0 : ℝ)..1, chiralWeight R x := by
  have hRpos : 0 < R := by linarith
  set a : ℝ := 1 / (4 * Real.pi * R)
  set b : ℝ := 1 / 4
  have ha_pos : 0 < a := by positivity
  have hab : a ≤ b := by
    dsimp [a, b]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    nlinarith
  have hb1 : b ≤ 1 := by dsimp [b]; norm_num
  have hcont : Continuous (chiralWeight R) := continuous_chiralWeight hRpos
  have hsplit1 : ∫ x in (0 : ℝ)..1, chiralWeight R x =
      (∫ x in (0 : ℝ)..a, chiralWeight R x) + ∫ x in a..1, chiralWeight R x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 a) (hcont.intervalIntegrable a 1)).symm
  have hsplit2 : ∫ x in a..1, chiralWeight R x =
      (∫ x in a..b, chiralWeight R x) + ∫ x in b..1, chiralWeight R x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable a b) (hcont.intervalIntegrable b 1)).symm
  have hnn1 : 0 ≤ ∫ x in (0 : ℝ)..a, chiralWeight R x :=
    intervalIntegral.integral_nonneg ha_pos.le fun x _ => (chiralWeight_pos hRpos x).le
  have hnn2 : 0 ≤ ∫ x in b..1, chiralWeight R x :=
    intervalIntegral.integral_nonneg hb1 fun x _ => (chiralWeight_pos hRpos x).le
  have hmid : (1 / (8 * Real.pi)) * Real.log (b / a) ≤ ∫ x in a..b, chiralWeight R x := by
    have hinv_int : ∫ x in a..b, (1 / (8 * Real.pi)) * x⁻¹ =
        (1 / (8 * Real.pi)) * Real.log (b / a) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha_pos (by linarith)]
    rw [← hinv_int]
    refine intervalIntegral.integral_mono_on hab ?_ (hcont.intervalIntegrable a b) fun x hx => ?_
    · refine (continuousOn_const.mul ?_).intervalIntegrable_of_Icc hab
      exact continuousOn_inv₀.mono fun x hx => (ha_pos.trans_le hx.1).ne'
    · have hx_pos : 0 < x := ha_pos.trans_le hx.1
      have hsin : |2 * Real.sin (2 * Real.pi * x)| ≤ 4 * Real.pi * x := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hs := Real.abs_sin_le_abs (x := 2 * Real.pi * x)
        rw [abs_of_pos (by positivity : 0 < 2 * Real.pi * x)] at hs
        linarith
      have hinvR : R⁻¹ ≤ 4 * Real.pi * x := by
        have h1 : 1 / (4 * Real.pi * R) ≤ x := hx.1
        have h2 := (div_le_iff₀ (by positivity : 0 < 4 * Real.pi * R)).mp h1
        rw [inv_eq_one_div, div_le_iff₀ hRpos]
        linarith [show 4 * Real.pi * x * R = x * (4 * Real.pi * R) by ring]
      have hrad : 4 * Real.sin (2 * Real.pi * x) ^ 2 + R⁻¹ ^ 2 ≤ (8 * Real.pi * x) ^ 2 := by
        have h1 : 4 * Real.sin (2 * Real.pi * x) ^ 2 ≤ (4 * Real.pi * x) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) hsin 2
          rw [sq_abs] at this; linarith
        have h2 : R⁻¹ ^ 2 ≤ (4 * Real.pi * x) ^ 2 := pow_le_pow_left₀ (by positivity) hinvR 2
        nlinarith [sq_nonneg (4 * Real.pi * x)]
      have hsqrt : Real.sqrt (4 * Real.sin (2 * Real.pi * x) ^ 2 + R⁻¹ ^ 2) ≤ 8 * Real.pi * x :=
        Real.sqrt_le_iff.mpr ⟨by positivity, hrad⟩
      unfold chiralWeight
      rw [show (1 / (8 * Real.pi)) * x⁻¹ = 1 / (8 * Real.pi * x) by
        field_simp [Real.pi_ne_zero, hx_pos.ne']]
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hsqrt
  have hlog : Real.log R ≤ Real.log (b / a) := by
    refine Real.log_le_log hRpos ?_
    have hba : b / a = Real.pi * R := by dsimp [a, b]; field_simp [Real.pi_ne_zero, hRpos.ne']
    rw [hba]
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    nlinarith
  have hmul : (1 / (8 * Real.pi)) * Real.log R ≤ (1 / (8 * Real.pi)) * Real.log (b / a) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  linarith

/-- Uniform Weyl ergodic lower bound for any continuous 1-periodic `f : ℝ → ℝ` on an irrational
rotation `θ ↦ θ + β`. Proved via `span_fourier_closure_eq_top` and uniform geometric sums. -/
private theorem exists_uniform_ergodic_lower_bound {β : ℝ} (hβ : Irrational β)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_per : Function.Periodic f 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ (L : ℕ), L₀ ≤ L → ∀ θ : ℝ,
      ((∫ x in (0 : ℝ)..1, f x) - ε) * (L : ℝ) ≤
        ∑ n ∈ Finset.range L, f (θ + (n : ℝ) * β) := by
  have : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  -- Lift `fun x => (f x : ℂ)` to `F : C(AddCircle (1 : ℝ), ℂ)`
  have hfC_per : Function.Periodic (fun x : ℝ => (f x : ℂ)) 1 := fun x => by
    simp [hf_per x]
  let F : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨hfC_per.lift, Continuous.quotient_lift (Complex.continuous_ofReal.comp hf_cont) _⟩
  have hF_apply : ∀ x : ℝ, F (x : AddCircle (1 : ℝ)) = (f x : ℂ) := fun x => rfl
  -- Approximate `F` uniformly within `ε / 3` via `span_fourier_closure_eq_top`
  have hmem : F ∈ (Submodule.span ℂ (Set.range (@fourier 1))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  have hmem' :
      F ∈ closure (Submodule.span ℂ (Set.range (@fourier 1)) : Set C(AddCircle (1 : ℝ), ℂ)) :=
    hmem
  obtain ⟨P, hP_span, hFP_dist⟩ := Metric.mem_closure_iff.mp hmem' (ε / 3) (by positivity)
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hP_span
  obtain ⟨c, hcP⟩ := hP_span
  have hP_eval : ∀ x : ℝ, P (x : AddCircle (1 : ℝ)) =
      ∑ k ∈ c.support, c k * e2pi ((k : ℝ) * x) := fun x => by
    rw [← hcP]
    simp only [Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul,
      Pi.smul_apply, smul_eq_mul, fourier_coe_apply, e2pi]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2; push_cast; ring
  have hFP_pt : ∀ x : ℝ, ‖(f x : ℂ) - P (x : AddCircle (1 : ℝ))‖ < ε / 3 := fun x => by
    calc ‖(f x : ℂ) - P (x : AddCircle (1 : ℝ))‖
        = dist (F (x : AddCircle (1 : ℝ))) (P (x : AddCircle (1 : ℝ))) := by
          rw [hF_apply, dist_eq_norm]
      _ ≤ dist F P := ContinuousMap.dist_apply_le_dist _
      _ < ε / 3 := hFP_dist
  -- Integral of `P` over `[0, 1]` equals `c 0`
  have hint_P : ∫ x in (0 : ℝ)..1, P (x : AddCircle (1 : ℝ)) = c 0 := by
    simp_rw [hP_eval]
    rw [intervalIntegral.integral_finsetSum fun k _ => by
      refine (continuous_const.mul ?_).intervalIntegrable 0 1
      unfold e2pi; fun_prop]
    have hterm : ∀ k ∈ c.support,
        (∫ x in (0 : ℝ)..1, c k * e2pi ((k : ℝ) * x)) = if k = 0 then c 0 else 0 := fun k _ => by
      rw [intervalIntegral.integral_const_mul]
      by_cases hk : k = 0
      · subst hk; simp [e2pi]
      · simp only [hk, ↓reduceIte]
        have harg : ∀ x : ℝ,
            e2pi ((k : ℝ) * x) = Complex.exp ((2 * Real.pi * (k : ℂ) * I) * (x : ℂ)) :=
          fun x => by unfold e2pi; congr 1; push_cast; ring
        simp_rw [harg]
        have hne : (2 * Real.pi * (k : ℂ) * I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, I_ne_zero, hk]
        rw [integral_exp_mul_complex hne]
        have h1 : Complex.exp (2 * Real.pi * (k : ℂ) * I) = 1 := by
          rw [show 2 * Real.pi * (k : ℂ) * I = (k : ℂ) * (2 * Real.pi * I) by ring,
            Complex.exp_int_mul_two_pi_mul_I]
        simp [h1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' c.support 0]
    split_ifs with h0
    · rfl
    · exact (Finsupp.notMem_support_iff.mp h0).symm
  -- Hence `|(∫ f) - (c 0).re| ≤ ε / 3`
  have hc0_close : |(∫ x in (0 : ℝ)..1, f x) - (c 0).re| ≤ ε / 3 := by
    have h1 : Complex.ofReal (∫ x in (0 : ℝ)..1, f x) - c 0 =
        ∫ x in (0 : ℝ)..1, ((f x : ℂ) - P (x : AddCircle (1 : ℝ))) := by
      rw [← hint_P, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_sub]
      · exact (Complex.continuous_ofReal.comp hf_cont).intervalIntegrable 0 1
      · exact (P.continuous.comp QuotientAddGroup.continuous_mk).intervalIntegrable 0 1
    have hnorm : ‖Complex.ofReal (∫ x in (0 : ℝ)..1, f x) - c 0‖ ≤ ε / 3 := by
      rw [h1]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := ε / 3) (fun x _ => (hFP_pt x).le)
      simpa using hbd
    have hre : |(∫ x in (0 : ℝ)..1, f x) - (c 0).re| ≤
        ‖Complex.ofReal (∫ x in (0 : ℝ)..1, f x) - c 0‖ := by
      have := Complex.abs_re_le_norm (Complex.ofReal (∫ x in (0 : ℝ)..1, f x) - c 0)
      simpa using this
    exact hre.trans hnorm
  -- Uniform geometric-sum bound for all `k ∈ c.support.erase 0`
  have hgeom_bd : ∀ k ∈ c.support.erase 0, ∀ (L : ℕ) (θ : ℝ),
      ‖∑ n ∈ Finset.range L, e2pi ((k : ℝ) * (θ + (n : ℝ) * β))‖ ≤
        2 / ‖e2pi ((k : ℝ) * β) - 1‖ := fun k hk L θ => by
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have hω_ne : e2pi ((k : ℝ) * β) ≠ 1 := by
      intro heq
      rw [show e2pi ((k : ℝ) * β) = Complex.exp (2 * Real.pi * ((k : ℝ) * β) * I) by
          unfold e2pi; push_cast; rfl,
        Complex.exp_eq_one_iff] at heq
      obtain ⟨m, hm⟩ := heq
      have h2πI : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      have hC : (((k : ℝ) * β : ℝ) : ℂ) = (m : ℂ) := by
        apply mul_left_cancel₀ h2πI; push_cast at hm ⊢; linear_combination hm
      have hR : (k : ℝ) * β = (m : ℝ) := by exact_mod_cast hC
      have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
      have hrat : β = (((m : ℚ) / (k : ℚ) : ℚ) : ℝ) := by
        push_cast; exact (eq_div_iff hkR).mpr (by linarith)
      exact hβ ⟨(m : ℚ) / (k : ℚ), hrat.symm⟩
    have hfac : (∑ n ∈ Finset.range L, e2pi ((k : ℝ) * (θ + (n : ℝ) * β))) =
        e2pi ((k : ℝ) * θ) * ∑ n ∈ Finset.range L, (e2pi ((k : ℝ) * β)) ^ n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [show e2pi ((k : ℝ) * β) ^ n = e2pi ((n : ℝ) * ((k : ℝ) * β)) by
        unfold e2pi; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring, ← e2pi_add]
      congr 1; ring
    rw [hfac, norm_mul, norm_e2pi, one_mul]
    have hgs := geom_sum_mul (e2pi ((k : ℝ) * β)) L
    have hnorm_eq : ‖∑ n ∈ Finset.range L, (e2pi ((k : ℝ) * β)) ^ n‖ *
        ‖e2pi ((k : ℝ) * β) - 1‖ = ‖(e2pi ((k : ℝ) * β)) ^ L - 1‖ := by
      rw [← norm_mul, hgs]
    have hnum : ‖(e2pi ((k : ℝ) * β)) ^ L - 1‖ ≤ 2 := by
      calc ‖(e2pi ((k : ℝ) * β)) ^ L - 1‖
          ≤ ‖(e2pi ((k : ℝ) * β)) ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_pow, norm_e2pi, one_pow, norm_one]
        _ = 2 := by norm_num
    have hden_pos : 0 < ‖e2pi ((k : ℝ) * β) - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hω_ne)
    exact (le_div_iff₀ hden_pos).mpr (hnorm_eq.le.trans hnum)
  -- Define total error constant `C_err` and threshold `L₀`
  set C_err : ℝ := ∑ k ∈ c.support.erase 0, ‖c k‖ * (2 / ‖e2pi ((k : ℝ) * β) - 1‖)
  set L₀ : ℕ := max 1 (Nat.ceil (3 * C_err / ε) + 1)
  refine ⟨L₀, le_max_left _ _, fun L hL θ => ?_⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hC_le : C_err ≤ (ε / 3) * (L : ℝ) := by
    have h1 : 3 * C_err / ε ≤ (L : ℝ) := by
      have hceil := Nat.le_ceil (3 * C_err / ε)
      have hle : (Nat.ceil (3 * C_err / ε) : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (3 * C_err / ε) ≤ L)
      exact hceil.trans hle
    have h2 := (div_le_iff₀ hε).mp h1
    linarith
  -- Compare `∑ f(θ + n β)` with `∑ (P(θ + n β)).re`, then with `L * (c 0).re`
  have hdiff1 : |(∑ n ∈ Finset.range L, f (θ + (n : ℝ) * β)) -
      (∑ n ∈ Finset.range L, (P ((θ + (n : ℝ) * β : ℝ) : AddCircle (1 : ℝ))).re)| ≤
      (ε / 3) * (L : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ n ∈ Finset.range L,
          (f (θ + (n : ℝ) * β) - (P ((θ + (n : ℝ) * β : ℝ) : AddCircle (1 : ℝ))).re)|
        ≤ ∑ n ∈ Finset.range L,
            |f (θ + (n : ℝ) * β) - (P ((θ + (n : ℝ) * β : ℝ) : AddCircle (1 : ℝ))).re| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.range L, (ε / 3) := Finset.sum_le_sum fun n _ => by
          have hre := Complex.abs_re_le_norm
            ((f (θ + (n : ℝ) * β) : ℂ) - P ((θ + (n : ℝ) * β : ℝ) : AddCircle (1 : ℝ)))
          simpa using hre.trans (hFP_pt (θ + (n : ℝ) * β)).le
      _ = (ε / 3) * (L : ℝ) := by simp [mul_comm]
  have hdiff2 : |(∑ n ∈ Finset.range L, (P ((θ + (n : ℝ) * β : ℝ) : AddCircle (1 : ℝ))).re) -
      (L : ℝ) * (c 0).re| ≤ C_err := by
    have hsum_P : (∑ n ∈ Finset.range L, P ((θ + (n : ℝ) * β : ℝ) : AddCircle (1 : ℝ))) -
        (L : ℂ) * c 0 =
        ∑ k ∈ c.support.erase 0,
          c k * ∑ n ∈ Finset.range L, e2pi ((k : ℝ) * (θ + (n : ℝ) * β)) := by
      simp_rw [hP_eval]
      rw [Finset.sum_comm]
      have hterm : ∀ k ∈ c.support,
          (∑ n ∈ Finset.range L, c k * e2pi ((k : ℝ) * (θ + (n : ℝ) * β))) =
            c k * ∑ n ∈ Finset.range L, e2pi ((k : ℝ) * (θ + (n : ℝ) * β)) := fun k _ => by
        rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl hterm]
      by_cases h0 : (0 : ℤ) ∈ c.support
      · rw [← Finset.add_sum_erase _ _ h0]
        simp [e2pi, mul_comm]
      · have hc0 : c 0 = 0 := Finsupp.notMem_support_iff.mp h0
        rw [hc0, mul_zero, sub_zero, Finset.erase_eq_of_notMem h0]
    have hnorm2 : ‖(∑ n ∈ Finset.range L, P ((θ + (n : ℝ) * β : ℝ) : AddCircle (1 : ℝ))) -
        (L : ℂ) * c 0‖ ≤ C_err := by
      rw [hsum_P]
      calc ‖∑ k ∈ c.support.erase 0,
            c k * ∑ n ∈ Finset.range L, e2pi ((k : ℝ) * (θ + (n : ℝ) * β))‖
          ≤ ∑ k ∈ c.support.erase 0,
              ‖c k * ∑ n ∈ Finset.range L, e2pi ((k : ℝ) * (θ + (n : ℝ) * β))‖ :=
            norm_sum_le _ _
        _ ≤ C_err := Finset.sum_le_sum fun k hk => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hgeom_bd k hk L θ) (norm_nonneg _)
    have hre := Complex.abs_re_le_norm
      ((∑ n ∈ Finset.range L, P ((θ + (n : ℝ) * β : ℝ) : AddCircle (1 : ℝ))) - (L : ℂ) * c 0)
    have hre_eq : ((∑ n ∈ Finset.range L, P ((θ + (n : ℝ) * β : ℝ) : AddCircle (1 : ℝ))) -
        (L : ℂ) * c 0).re =
        (∑ n ∈ Finset.range L, (P ((θ + (n : ℝ) * β : ℝ) : AddCircle (1 : ℝ))).re) -
          (L : ℝ) * (c 0).re := by
      simp [Complex.sub_re, Complex.re_sum, Complex.mul_re]
    rw [hre_eq] at hre
    exact hre.trans hnorm2
  rw [abs_le] at hc0_close hdiff1 hdiff2
  nlinarith

/-- For any irrational `β` and any target density `B > 0`, there exist `R ≥ 1` and `L₀ ≥ 1`
such that for all `L ≥ L₀` and all phases `θ : ℝ`,
`B * L ≤ ∑_{n < L} chiralWeight R (θ + n * β)`. -/
public theorem exists_uniform_chiralWeight_sum_ge {β : ℝ} (hβ : Irrational β) (B : ℝ) (hB : 0 < B) :
    ∃ (R : ℝ) (L₀ : ℕ), 1 ≤ R ∧ 1 ≤ L₀ ∧ ∀ (L : ℕ), L₀ ≤ L → ∀ θ : ℝ,
      B * (L : ℝ) ≤ ∑ n ∈ Finset.range L, chiralWeight R (θ + (n : ℝ) * β) := by
  set R : ℝ := Real.exp (16 * Real.pi * B)
  have hR1 : 1 ≤ R := Real.one_le_exp (by positivity)
  have hint := integral_chiralWeight_ge hR1
  have hlog : Real.log R = 16 * Real.pi * B := Real.log_exp _
  rw [hlog] at hint
  have hge : 2 * B ≤ ∫ x in (0 : ℝ)..1, chiralWeight R x := by
    have : (1 / (8 * Real.pi)) * (16 * Real.pi * B) = 2 * B := by field_simp [Real.pi_ne_zero]; ring
    linarith
  obtain ⟨L₀, hL₀1, hbound⟩ := exists_uniform_ergodic_lower_bound hβ
    (continuous_chiralWeight (by linarith)) (chiralWeight_periodic R) hB
  refine ⟨R, L₀, hR1, hL₀1, fun L hL θ => ?_⟩
  have h1 := hbound L hL θ
  have hLnn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  nlinarith

end UniformWeylLowerBound

section FlatTopWeightedTent

/-- Flat-top weighted-tent cutoff `χ_k` of stride `L` centered on `[k*L, (k+1)*L)`:
- `1` on `[k*L, (k+1)*L)`
- rises monotonically from `0` to `1` on `[k*L - L, k*L)` with increments `w(n) / S_L(k)`
- falls monotonically from `1` to `0` on `[(k+1)*L, (k+2)*L)` with decrements `w(n) / S_R(k)`
- `0` outside `[k*L - L, (k+2)*L)`. -/
private noncomputable def weightedTent (w : ℤ → ℝ) (L : ℕ) (k : ℤ) (n : ℤ) : ℝ :=
  if n < (k - 1) * (L : ℤ) then 0
  else if n < k * (L : ℤ) then
    (∑ j ∈ Finset.range (n - (k - 1) * (L : ℤ)).toNat, w ((k - 1) * (L : ℤ) + (j : ℤ))) /
      (∑ j ∈ Finset.range L, w ((k - 1) * (L : ℤ) + (j : ℤ)))
  else if n < (k + 1) * (L : ℤ) then 1
  else if n < (k + 2) * (L : ℤ) then
    (∑ j ∈ Finset.Ico (n - (k + 1) * (L : ℤ)).toNat L, w ((k + 1) * (L : ℤ) + (j : ℤ))) /
      (∑ j ∈ Finset.range L, w ((k + 1) * (L : ℤ) + (j : ℤ)))
  else 0

private theorem weightedTent_bounds {w : ℤ → ℝ} (hw : ∀ m, 0 < w m) {L : ℕ} (hL : 1 ≤ L)
    (k n : ℤ) : 0 ≤ weightedTent w L k n ∧ weightedTent w L k n ≤ 1 := by
  have hS_pos : ∀ a : ℤ, 0 < ∑ j ∈ Finset.range L, w (a + (j : ℤ)) := fun a =>
    Finset.sum_pos (fun j _ => hw _) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hL1 : (k - 1) * (L : ℤ) + (L : ℤ) = k * (L : ℤ) := by ring
  unfold weightedTent
  split_ifs with h1 h2 h3 h4
  · exact ⟨le_rfl, zero_le_one⟩
  · have hS := hS_pos ((k - 1) * (L : ℤ))
    refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => (hw _).le) hS.le, (div_le_one hS).mpr ?_⟩
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun _ _ _ => (hw _).le
  · exact ⟨zero_le_one, le_rfl⟩
  · have hS := hS_pos ((k + 1) * (L : ℤ))
    refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => (hw _).le) hS.le, (div_le_one hS).mpr ?_⟩
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
      fun _ _ _ => (hw _).le
  · exact ⟨le_rfl, zero_le_one⟩

private theorem weightedTent_step {w : ℤ → ℝ} (hw : ∀ m, 0 < w m) {L : ℕ} (hL : 1 ≤ L)
    {M : ℝ} (hM : 0 < M) (hsum : ∀ a : ℤ, M ≤ ∑ j ∈ Finset.range L, w (a + (j : ℤ)))
    (k n : ℤ) :
    |weightedTent w L k (n + 1) - weightedTent w L k n| ≤
      if ((k - 1) * (L : ℤ) ≤ n ∧ n < k * (L : ℤ)) ∨
          ((k + 1) * (L : ℤ) ≤ n ∧ n < (k + 2) * (L : ℤ)) then w n / M else 0 := by
  have hS_pos : ∀ a : ℤ, 0 < ∑ j ∈ Finset.range L, w (a + (j : ℤ)) := fun a =>
    hM.trans_le (hsum a)
  have hL1 : (k - 1) * (L : ℤ) + (L : ℤ) = k * (L : ℤ) := by ring
  have hL2 : k * (L : ℤ) + (L : ℤ) = (k + 1) * (L : ℤ) := by ring
  have hL3 : (k + 1) * (L : ℤ) + (L : ℤ) = (k + 2) * (L : ℤ) := by ring
  unfold weightedTent
  by_cases hA : n + 1 < (k - 1) * (L : ℤ)
  · have hcond : ¬(((k - 1) * (L : ℤ) ≤ n ∧ n < k * (L : ℤ)) ∨
        ((k + 1) * (L : ℤ) ≤ n ∧ n < (k + 2) * (L : ℤ))) := by omega
    have hB : n < (k - 1) * (L : ℤ) := by omega
    simp only [hcond, ↓reduceIte]
    simp only [hA, hB, ↓reduceIte, sub_self, abs_zero, le_rfl]
  · by_cases hB : n < (k - 1) * (L : ℤ)
    · -- `n + 1 = (k - 1) * L`, so both sides are `0`!
      have heq : n + 1 = (k - 1) * (L : ℤ) := by omega
      have hcond : ¬(((k - 1) * (L : ℤ) ≤ n ∧ n < k * (L : ℤ)) ∨
          ((k + 1) * (L : ℤ) ≤ n ∧ n < (k + 2) * (L : ℤ))) := by omega
      have hlt : n + 1 < k * (L : ℤ) := by omega
      simp only [hcond, ↓reduceIte]
      simp only [hA, hB, hlt, ↓reduceIte]
      rw [heq, sub_self, Int.toNat_zero, Finset.range_zero, Finset.sum_empty, zero_div, sub_self,
        abs_zero]
    · by_cases hC : n < k * (L : ℤ)
      · -- Left ramp `(k-1)*L ≤ n < k*L`: step equals `w n / S_L`
        have hcond : ((k - 1) * (L : ℤ) ≤ n ∧ n < k * (L : ℤ)) ∨
            ((k + 1) * (L : ℤ) ≤ n ∧ n < (k + 2) * (L : ℤ)) := Or.inl ⟨by omega, hC⟩
        simp only [hcond, ↓reduceIte]
        set S := ∑ j ∈ Finset.range L, w ((k - 1) * (L : ℤ) + (j : ℤ))
        have hS : M ≤ S := hsum ((k - 1) * (L : ℤ))
        have hSpos : 0 < S := hM.trans_le hS
        set m : ℕ := (n - (k - 1) * (L : ℤ)).toNat
        have hm_eq : (m : ℤ) = n - (k - 1) * (L : ℤ) := Int.toNat_of_nonneg (by omega)
        have hm_lt : m < L := by omega
        have hdiff_eq :
            (if n + 1 < (k - 1) * (L : ℤ) then 0
             else if n + 1 < k * (L : ℤ) then
               (∑ j ∈ Finset.range (n + 1 - (k - 1) * (L : ℤ)).toNat,
                 w ((k - 1) * (L : ℤ) + (j : ℤ))) / S
             else if n + 1 < (k + 1) * (L : ℤ) then 1
             else if n + 1 < (k + 2) * (L : ℤ) then
               (∑ j ∈ Finset.Ico (n + 1 - (k + 1) * (L : ℤ)).toNat L,
                 w ((k + 1) * (L : ℤ) + (j : ℤ))) /
                 (∑ j ∈ Finset.range L, w ((k + 1) * (L : ℤ) + (j : ℤ)))
             else 0) -
            (if n < (k - 1) * (L : ℤ) then 0
             else if n < k * (L : ℤ) then
               (∑ j ∈ Finset.range (n - (k - 1) * (L : ℤ)).toNat,
                 w ((k - 1) * (L : ℤ) + (j : ℤ))) / S
             else if n < (k + 1) * (L : ℤ) then 1
             else if n < (k + 2) * (L : ℤ) then
               (∑ j ∈ Finset.Ico (n - (k + 1) * (L : ℤ)).toNat L,
                 w ((k + 1) * (L : ℤ) + (j : ℤ))) /
                 (∑ j ∈ Finset.range L, w ((k + 1) * (L : ℤ) + (j : ℤ)))
             else 0) = w n / S := by
          simp only [hA, hB, hC, ↓reduceIte]
          by_cases hC1 : n + 1 < k * (L : ℤ)
          · simp only [hC1, ↓reduceIte]
            have hm1 : (n + 1 - (k - 1) * (L : ℤ)).toNat = m + 1 := by omega
            rw [hm1, Finset.sum_range_succ, add_div, add_sub_cancel_left]
            congr 2; omega
          · have hC2 : n + 1 < (k + 1) * (L : ℤ) := by omega
            simp only [hC1, hC2, ↓reduceIte]
            have hm1 : m + 1 = L := by omega
            have h1 : (1 : ℝ) = S / S := (div_self hSpos.ne').symm
            rw [h1, ← sub_div]
            have hsum_split : S - ∑ j ∈ Finset.range m, w ((k - 1) * (L : ℤ) + (j : ℤ)) = w n := by
              have hS_eq : S = (∑ j ∈ Finset.range m, w ((k - 1) * (L : ℤ) + (j : ℤ))) +
                  w ((k - 1) * (L : ℤ) + (m : ℤ)) := by
                have hR : Finset.range L = Finset.range (m + 1) := by rw [hm1]
                dsimp only [S]
                rw [hR, Finset.sum_range_succ]
              rw [hS_eq, add_sub_cancel_left]
              congr 1; omega
            rw [hsum_split]
        rw [hdiff_eq, abs_of_pos (div_pos (hw n) hSpos)]
        exact div_le_div_of_nonneg_left (hw n).le hM hS
      · by_cases hD : n + 1 < (k + 1) * (L : ℤ)
        · -- Strictly inside flat top: `1 - 1 = 0`
          have hD0 : n < (k + 1) * (L : ℤ) := by omega
          have hcond : ¬(((k - 1) * (L : ℤ) ≤ n ∧ n < k * (L : ℤ)) ∨
              ((k + 1) * (L : ℤ) ≤ n ∧ n < (k + 2) * (L : ℤ))) := by omega
          simp only [hcond, ↓reduceIte]
          simp only [hA, hB, hC, hD, hD0, show ¬(n + 1 < k * (L : ℤ)) by omega, ↓reduceIte,
            sub_self, abs_zero, le_rfl]
        · by_cases hD0 : n < (k + 1) * (L : ℤ)
          · -- `n + 1 = (k + 1) * L`: `S_R / S_R - 1 = 0`!
            have heq : n + 1 = (k + 1) * (L : ℤ) := by omega
            have hcond : ¬(((k - 1) * (L : ℤ) ≤ n ∧ n < k * (L : ℤ)) ∨
                ((k + 1) * (L : ℤ) ≤ n ∧ n < (k + 2) * (L : ℤ))) := by omega
            have hlt2 : n + 1 < (k + 2) * (L : ℤ) := by omega
            have hSpos := hS_pos ((k + 1) * (L : ℤ))
            have hnk : ¬(n + 1 < k * (L : ℤ)) := by omega
            simp only [hcond, ↓reduceIte]
            simp only [hA, hnk, hD, hlt2, hB, hC, hD0, ↓reduceIte]
            have hzero : (n + 1 - (k + 1) * (L : ℤ)).toNat = 0 := by omega
            rw [hzero, Nat.Ico_zero_eq_range, div_self hSpos.ne', sub_self, abs_zero]
          · by_cases hE : n < (k + 2) * (L : ℤ)
            · -- Right ramp `(k+1)*L ≤ n < (k+2)*L`: step equals `-w n / S_R`
              have hcond : ((k - 1) * (L : ℤ) ≤ n ∧ n < k * (L : ℤ)) ∨
                  ((k + 1) * (L : ℤ) ≤ n ∧ n < (k + 2) * (L : ℤ)) := Or.inr ⟨by omega, hE⟩
              simp only [hcond, ↓reduceIte]
              set S := ∑ j ∈ Finset.range L, w ((k + 1) * (L : ℤ) + (j : ℤ))
              have hS : M ≤ S := hsum ((k + 1) * (L : ℤ))
              have hSpos : 0 < S := hM.trans_le hS
              set m : ℕ := (n - (k + 1) * (L : ℤ)).toNat
              have hm_eq : (m : ℤ) = n - (k + 1) * (L : ℤ) := Int.toNat_of_nonneg (by omega)
              have hm_lt : m < L := by omega
              have hdiff_eq :
                  (if n + 1 < (k - 1) * (L : ℤ) then 0
                   else if n + 1 < k * (L : ℤ) then
                     (∑ j ∈ Finset.range (n + 1 - (k - 1) * (L : ℤ)).toNat,
                       w ((k - 1) * (L : ℤ) + (j : ℤ))) /
                       (∑ j ∈ Finset.range L, w ((k - 1) * (L : ℤ) + (j : ℤ)))
                   else if n + 1 < (k + 1) * (L : ℤ) then 1
                   else if n + 1 < (k + 2) * (L : ℤ) then
                     (∑ j ∈ Finset.Ico (n + 1 - (k + 1) * (L : ℤ)).toNat L,
                       w ((k + 1) * (L : ℤ) + (j : ℤ))) / S
                   else 0) -
                  (if n < (k - 1) * (L : ℤ) then 0
                   else if n < k * (L : ℤ) then
                     (∑ j ∈ Finset.range (n - (k - 1) * (L : ℤ)).toNat,
                       w ((k - 1) * (L : ℤ) + (j : ℤ))) /
                       (∑ j ∈ Finset.range L, w ((k - 1) * (L : ℤ) + (j : ℤ)))
                   else if n < (k + 1) * (L : ℤ) then 1
                   else if n < (k + 2) * (L : ℤ) then
                     (∑ j ∈ Finset.Ico (n - (k + 1) * (L : ℤ)).toNat L,
                       w ((k + 1) * (L : ℤ) + (j : ℤ))) / S
                   else 0) = -(w n / S) := by
                have hnk : ¬(n + 1 < k * (L : ℤ)) := by omega
                simp only [hA, hnk, hD, hB, hC, hD0, hE, ↓reduceIte]
                by_cases hE1 : n + 1 < (k + 2) * (L : ℤ)
                · simp only [hE1, ↓reduceIte]
                  have hm1 : (n + 1 - (k + 1) * (L : ℤ)).toNat = m + 1 := by omega
                  have hidx : (k + 1) * (L : ℤ) + (m : ℤ) = n := by omega
                  rw [hm1, ← sub_div, Finset.sum_eq_sum_Ico_succ_bot hm_lt, hidx]
                  ring
                · simp only [hE1, ↓reduceIte, zero_sub, ← neg_div]
                  have hm1 : m + 1 = L := by omega
                  have hidx : (k + 1) * (L : ℤ) + (m : ℤ) = n := by omega
                  have hIco_empty : Finset.Ico (m + 1) L = ∅ := by rw [hm1, Finset.Ico_self]
                  rw [Finset.sum_eq_sum_Ico_succ_bot hm_lt, hidx, hIco_empty,
                    Finset.sum_empty, add_zero]
              rw [hdiff_eq, abs_neg, abs_of_pos (div_pos (hw n) hSpos)]
              exact div_le_div_of_nonneg_left (hw n).le hM hS
            · -- Outside right support: `0 - 0 = 0`
              have hcond : ¬(((k - 1) * (L : ℤ) ≤ n ∧ n < k * (L : ℤ)) ∨
                  ((k + 1) * (L : ℤ) ≤ n ∧ n < (k + 2) * (L : ℤ))) := by omega
              simp only [hcond, ↓reduceIte]
              simp only [hA, hB, hC, hD, hD0, hE, show ¬(n + 1 < k * (L : ℤ)) by omega,
                show ¬(n + 1 < (k + 2) * (L : ℤ)) by omega, ↓reduceIte, sub_self, abs_zero, le_rfl]

private lemma norm_add3_sq_le (x y z : ℂ) :
    ‖x + (y + z)‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 4 * ‖y‖ ^ 2 + 4 * ‖z‖ ^ 2 := by
  have h1 : ‖x + (y + z)‖ ≤ ‖x‖ + (‖y‖ + ‖z‖) :=
    (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖x‖ - (‖y‖ + ‖z‖)), sq_nonneg (‖y‖ - ‖z‖)]

private lemma norm_add2_sq_le (x y : ℂ) {C a b : ℝ}
    (hx : ‖x‖ ≤ C * a) (hy : ‖y‖ ≤ C * b) :
    ‖x + y‖ ^ 2 ≤ 2 * C ^ 2 * (a ^ 2 + b ^ 2) := by
  have h1 : ‖x + y‖ ≤ C * a + C * b := (norm_add_le x y).trans (add_le_add hx hy)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (C * a - C * b)]

private lemma weightedTent_eq_zero_of_outside (w : ℤ → ℝ) {L : ℕ} (hL : 1 ≤ L) (k₀ n : ℤ)
    (hn : n < (k₀ - 1) * (L : ℤ) ∨ (k₀ + 2) * (L : ℤ) ≤ n) :
    weightedTent w L k₀ n = 0 := by
  have hL1 : (k₀ - 1) * (L : ℤ) + (L : ℤ) = k₀ * (L : ℤ) := by ring
  have hL2 : k₀ * (L : ℤ) + (L : ℤ) = (k₀ + 1) * (L : ℤ) := by ring
  have hL3 : (k₀ + 1) * (L : ℤ) + (L : ℤ) = (k₀ + 2) * (L : ℤ) := by ring
  unfold weightedTent
  rcases hn with hlt | hge
  · simp only [hlt, ↓reduceIte]
  · simp only [show ¬(n < (k₀ - 1) * (L : ℤ)) by omega,
      show ¬(n < k₀ * (L : ℤ)) by omega,
      show ¬(n < (k₀ + 1) * (L : ℤ)) by omega,
      show ¬(n < (k₀ + 2) * (L : ℤ)) by omega, ↓reduceIte]

private lemma weightedTent_sum_sq_le_three {w : ℤ → ℝ} (hw : ∀ m, 0 < w m) {L : ℕ} (hL : 1 ≤ L)
    (K_set : Finset ℤ) (n : ℤ) :
    ∑ k ∈ K_set, (weightedTent w L k n) ^ 2 ≤ 3 := by
  have hLZ : (0 : ℤ) < (L : ℤ) := by omega
  set k₀ : ℤ := n / (L : ℤ)
  set A3 : Finset ℤ := {k₀ - 1, k₀, k₀ + 1}
  have hsub : ∑ k ∈ K_set, (weightedTent w L k n) ^ 2 ≤ ∑ _k ∈ A3, (1 : ℝ) := by
    have hle_filter : ∑ k ∈ K_set, (weightedTent w L k n) ^ 2 ≤
        ∑ k ∈ K_set ∩ A3, (weightedTent w L k n) ^ 2 := by
      refine le_of_eq (Finset.sum_subset Finset.inter_subset_left fun k hk hnot => ?_).symm
      have hnotA : k ∉ A3 := fun hA => hnot (Finset.mem_inter.mpr ⟨hk, hA⟩)
      simp only [A3, Finset.mem_insert, Finset.mem_singleton, not_or] at hnotA
      have hrem_nn := Int.emod_nonneg n hLZ.ne'
      have hrem_lt := Int.emod_lt_of_pos n hLZ
      have hdiv := Int.mul_ediv_add_emod n (L : ℤ)
      have hout : n < (k - 1) * (L : ℤ) ∨ (k + 2) * (L : ℤ) ≤ n := by
        rcases lt_or_gt_of_ne hnotA.2.1 with hlt | hgt
        · right; have : k ≤ k₀ - 2 := by omega
          nlinarith
        · left; have : k₀ + 2 ≤ k := by omega
          nlinarith
      rw [weightedTent_eq_zero_of_outside w hL k n hout]
      simp
    refine hle_filter.trans ?_
    refine (Finset.sum_le_sum fun k _ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun _ _ _ => zero_le_one)
    have hb := weightedTent_bounds hw hL k n
    nlinarith
  have hcard3 : (A3.card : ℝ) ≤ 3 := by
    have hle : A3.card ≤ 3 := by
      dsimp [A3]
      calc ({k₀ - 1, k₀, k₀ + 1} : Finset ℤ).card
          ≤ ({k₀, k₀ + 1} : Finset ℤ).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({k₀ + 1} : Finset ℤ).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 3 := by simp
    exact_mod_cast hle
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsub
  exact hsub.trans hcard3

private lemma weightedTent_ramp_sum_le_two {L : ℕ} (hL : 1 ≤ L) (K_set : Finset ℤ)
    (c : ℝ) (hc : 0 ≤ c) (m : ℤ) :
    (∑ k ∈ K_set, (if ((k - 1) * (L : ℤ) ≤ m ∧ m < k * (L : ℤ)) ∨
        ((k + 1) * (L : ℤ) ≤ m ∧ m < (k + 2) * (L : ℤ)) then c else 0)) ≤ 2 * c := by
  have hLZ : (0 : ℤ) < (L : ℤ) := by omega
  set k₀ : ℤ := m / (L : ℤ)
  set A2 : Finset ℤ := {k₀ + 1, k₀ - 1}
  have hrem_nn := Int.emod_nonneg m hLZ.ne'
  have hrem_lt := Int.emod_lt_of_pos m hLZ
  have hdiv := Int.mul_ediv_add_emod m (L : ℤ)
  have hsub : (∑ k ∈ K_set, (if ((k - 1) * (L : ℤ) ≤ m ∧ m < k * (L : ℤ)) ∨
        ((k + 1) * (L : ℤ) ≤ m ∧ m < (k + 2) * (L : ℤ)) then c else 0)) ≤
      ∑ _k ∈ A2, c := by
    have hle_f : (∑ k ∈ K_set, (if ((k - 1) * (L : ℤ) ≤ m ∧ m < k * (L : ℤ)) ∨
          ((k + 1) * (L : ℤ) ≤ m ∧ m < (k + 2) * (L : ℤ)) then c else 0)) ≤
        ∑ k ∈ K_set ∩ A2, (if ((k - 1) * (L : ℤ) ≤ m ∧ m < k * (L : ℤ)) ∨
          ((k + 1) * (L : ℤ) ≤ m ∧ m < (k + 2) * (L : ℤ)) then c else 0) := by
      refine le_of_eq (Finset.sum_subset Finset.inter_subset_left fun k hk hnot => ?_).symm
      have hnotA : k ∉ A2 := fun hA => hnot (Finset.mem_inter.mpr ⟨hk, hA⟩)
      simp only [A2, Finset.mem_insert, Finset.mem_singleton, not_or] at hnotA
      have hno : ¬(((k - 1) * (L : ℤ) ≤ m ∧ m < k * (L : ℤ)) ∨
          ((k + 1) * (L : ℤ) ≤ m ∧ m < (k + 2) * (L : ℤ))) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have : k = k₀ + 1 := by nlinarith
          exact hnotA.1 this
        · have : k = k₀ - 1 := by nlinarith
          exact hnotA.2 this
      simp only [hno, ↓reduceIte]
    refine hle_f.trans ?_
    refine (Finset.sum_le_sum fun k _ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => hc)
    split_ifs <;> [exact le_rfl; exact hc]
  have hcard2 : (A2.card : ℝ) ≤ 2 := by
    have : A2.card ≤ 2 := by
      dsimp [A2]
      exact (Finset.card_insert_le _ _).trans (by simp)
    exact_mod_cast this
  simp only [Finset.sum_const, nsmul_eq_mul] at hsub
  exact hsub.trans (mul_le_mul_of_nonneg_right hcard2 hc)

private lemma chiral_localized_perturbation (β α' θ : ℝ) {L : ℕ} (hL : 1 ≤ L) (k₀ : ℤ)
    (v : EllTwo)
    (hv_supp : ∀ n : ℤ, n < (k₀ - 1) * (L : ℤ) ∨ (k₀ + 2) * (L : ℤ) ≤ n → v n = 0) :
    ‖(chiralMathieuCLM α' (θ + ((k₀ * (L : ℤ) : ℤ) : ℝ) * (β - α')) -
      chiralMathieuCLM β θ) v‖ ≤ 24 * Real.pi * (L : ℝ) * |β - α'| * ‖v‖ := by
  set θ' : ℝ := θ + ((k₀ * (L : ℤ) : ℤ) : ℝ) * (β - α')
  set H := chiralMathieuCLM β θ
  set H' := chiralMathieuCLM α' θ'
  set C : ℝ := 12 * Real.pi * (L : ℝ) * |β - α'|
  have hL1 : (1 : ℤ) ≤ (L : ℤ) := by omega
  have hpos2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  have hhop_diff : ∀ m : ℤ, (k₀ - 1) * (L : ℤ) - 1 ≤ m → m ≤ (k₀ + 2) * (L : ℤ) →
      |chiralHopping α' θ' m - chiralHopping β θ m| ≤ C := fun m hm1 hm2 => by
    unfold chiralHopping
    have harg_diff : 2 * Real.pi * (θ' + (m : ℝ) * α') - 2 * Real.pi * (θ + (m : ℝ) * β) =
        -2 * Real.pi * ((m : ℝ) - ((k₀ * (L : ℤ) : ℤ) : ℝ)) * (β - α') := by
      dsimp only [θ']; ring
    have hsin := Real.abs_sin_sub_sin_le (2 * Real.pi * (θ' + (m : ℝ) * α'))
      (2 * Real.pi * (θ + (m : ℝ) * β))
    rw [harg_diff] at hsin
    have hm_bd : |(m : ℝ) - ((k₀ * (L : ℤ) : ℤ) : ℝ)| ≤ 3 * (L : ℝ) := by
      rw [abs_le]
      have h1 : -3 * (L : ℤ) ≤ m - k₀ * (L : ℤ) := by nlinarith
      have h2' : m - k₀ * (L : ℤ) ≤ 3 * (L : ℤ) := by nlinarith
      have h1R : (-3 : ℝ) * (L : ℝ) ≤ (m : ℝ) - ((k₀ * (L : ℤ) : ℤ) : ℝ) := by exact_mod_cast h1
      have h2R : (m : ℝ) - ((k₀ * (L : ℤ) : ℤ) : ℝ) ≤ 3 * (L : ℝ) := by exact_mod_cast h2'
      exact ⟨by linarith, by linarith⟩
    have h2sin : |2 * Real.sin (2 * Real.pi * (θ' + (m : ℝ) * α')) -
        2 * Real.sin (2 * Real.pi * (θ + (m : ℝ) * β))| =
        2 * |Real.sin (2 * Real.pi * (θ' + (m : ℝ) * α')) -
          Real.sin (2 * Real.pi * (θ + (m : ℝ) * β))| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [h2sin]
    have habs_arg : |-2 * Real.pi * ((m : ℝ) - ((k₀ * (L : ℤ) : ℤ) : ℝ)) * (β - α')| =
        2 * Real.pi * |(m : ℝ) - ((k₀ * (L : ℤ) : ℤ) : ℝ)| * |β - α'| := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos Real.pi_pos]
    rw [habs_arg] at hsin
    calc 2 * |Real.sin (2 * Real.pi * (θ' + (m : ℝ) * α')) -
            Real.sin (2 * Real.pi * (θ + (m : ℝ) * β))|
        ≤ 2 * (2 * Real.pi * |(m : ℝ) - ((k₀ * (L : ℤ) : ℤ) : ℝ)| * |β - α'|) :=
          mul_le_mul_of_nonneg_left hsin (by norm_num)
      _ ≤ 2 * (2 * Real.pi * (3 * (L : ℝ)) * |β - α'|) := by gcongr
      _ = C := by dsimp only [C]; ring
  have hsq_le : ‖(H' - H) v‖ ^ 2 ≤ (2 * C * ‖v‖) ^ 2 := by
    have hH_norm : ‖(H' - H) v‖ ^ 2 = ∑' n : ℤ, ‖(H' - H) v n‖ ^ 2 := by
      simpa only [h2, Real.rpow_two] using lp.norm_rpow_eq_tsum hpos2 ((H' - H) v)
    have hv_norm : ‖v‖ ^ 2 = ∑' n : ℤ, ‖v n‖ ^ 2 := by
      simpa only [h2, Real.rpow_two] using lp.norm_rpow_eq_tsum hpos2 v
    have hv_sum : Summable fun n : ℤ => ‖v n‖ ^ 2 := by
      simpa only [h2, Real.rpow_two] using (lp.memℓp v).summable hpos2
    have hvp1 :
        Summable (fun n : ℤ => ‖v (n + 1)‖ ^ 2) ∧ ∑' n : ℤ, ‖v (n + 1)‖ ^ 2 = ‖v‖ ^ 2 := by
      let e : ℤ ≃ ℤ := Equiv.addRight 1
      exact ⟨(e.summable_iff (f := fun n => ‖v n‖ ^ 2)).mpr hv_sum,
        (e.tsum_eq (fun n => ‖v n‖ ^ 2)).trans hv_norm.symm⟩
    have hvm1 :
        Summable (fun n : ℤ => ‖v (n - 1)‖ ^ 2) ∧ ∑' n : ℤ, ‖v (n - 1)‖ ^ 2 = ‖v‖ ^ 2 := by
      let e : ℤ ≃ ℤ := Equiv.subRight 1
      exact ⟨(e.summable_iff (f := fun n => ‖v n‖ ^ 2)).mpr hv_sum,
        (e.tsum_eq (fun n => ‖v n‖ ^ 2)).trans hv_norm.symm⟩
    have hpt : ∀ n : ℤ,
        ‖(H' - H) v n‖ ^ 2 ≤ 2 * C ^ 2 * (‖v (n + 1)‖ ^ 2 + ‖v (n - 1)‖ ^ 2) := fun n => by
      change ‖H' v n - H v n‖ ^ 2 ≤ _
      simp only [H', H, chiralMathieuCLM_apply]
      have hrew : ((chiralHopping α' θ' n : ℂ) * v (n + 1) +
            (chiralHopping α' θ' (n - 1) : ℂ) * v (n - 1)) -
          ((chiralHopping β θ n : ℂ) * v (n + 1) +
            (chiralHopping β θ (n - 1) : ℂ) * v (n - 1)) =
          ((chiralHopping α' θ' n - chiralHopping β θ n : ℝ) : ℂ) * v (n + 1) +
          ((chiralHopping α' θ' (n - 1) - chiralHopping β θ (n - 1) : ℝ) : ℂ) * v (n - 1) := by
        push_cast; ring
      rw [hrew]
      have ht1 : ‖((chiralHopping α' θ' n - chiralHopping β θ n : ℝ) : ℂ) * v (n + 1)‖ ≤
          C * ‖v (n + 1)‖ := by
        by_cases hn1 : (k₀ - 1) * (L : ℤ) ≤ n + 1 ∧ n + 1 < (k₀ + 2) * (L : ℤ)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hhop_diff n (by omega) (by omega)) (norm_nonneg _)
        · rw [hv_supp (n + 1) (by omega)]; simp
      have ht2 :
          ‖((chiralHopping α' θ' (n - 1) - chiralHopping β θ (n - 1) : ℝ) : ℂ) * v (n - 1)‖ ≤
          C * ‖v (n - 1)‖ := by
        by_cases hn2 : (k₀ - 1) * (L : ℤ) ≤ n - 1 ∧ n - 1 < (k₀ + 2) * (L : ℤ)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right
            (hhop_diff (n - 1) (by omega) (by omega)) (norm_nonneg _)
        · rw [hv_supp (n - 1) (by omega)]; simp
      exact norm_add2_sq_le _ _ ht1 ht2
    have hdiff_sum : Summable fun n : ℤ => ‖(H' - H) v n‖ ^ 2 := by
      simpa only [h2, Real.rpow_two] using (lp.memℓp ((H' - H) v)).summable hpos2
    rw [hH_norm]
    refine (Summable.tsum_le_tsum hpt hdiff_sum ((hvp1.1.add hvm1.1).mul_left _)).trans_eq ?_
    rw [tsum_mul_left, hvp1.1.tsum_add hvm1.1, hvp1.2, hvm1.2]
    ring
  have h2C : 2 * C * ‖v‖ = 24 * Real.pi * (L : ℝ) * |β - α'| * ‖v‖ := by dsimp [C]; ring
  rw [← h2C]
  exact le_of_sq_le_sq hsq_le (by positivity)

private lemma exists_compactly_supported_approx_eigen {β θ : ℝ} {z : ℂ}
    (hz : z ∈ spectrum ℂ (chiralMathieuCLM β θ)) {L : ℕ} (hL : 1 ≤ L) {η : ℝ} (hη : 0 < η) :
    ∃ (N : ℕ) (uN : EllTwo),
      0 < ‖uN‖ ∧
      ‖(chiralMathieuCLM β θ - z • 1) uN‖ ≤ η * ‖uN‖ ∧
      (∀ n : ℤ, n < -(N : ℤ) * (L : ℤ) ∨ (N : ℤ) * (L : ℤ) ≤ n → uN n = 0) := by
  set H := chiralMathieuCLM β θ
  have hH_sa : IsSelfAdjoint H := isSelfAdjoint_chiralMathieuCLM β θ
  obtain ⟨u, hu0, hu_app⟩ :=
    exists_approx_eigen_of_mem_spectrum hH_sa hz (show 0 < η / 2 by positivity)
  have hpos2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  have hu_sum : Summable fun n : ℤ => ‖u n‖ ^ 2 := by
    simpa only [h2, Real.rpow_two] using (lp.memℓp u).summable hpos2
  let truncL (N : ℕ) : EllTwo :=
    ⟨fun n => if -(N : ℤ) * (L : ℤ) ≤ n ∧ n < (N : ℤ) * (L : ℤ) then u n else 0,
      (lp.memℓp u).mono' fun n => by split_ifs <;> simp⟩
  have htrunc_tend : Tendsto (fun N : ℕ => truncL N) atTop (𝓝 u) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hhas := Metric.tendsto_nhds.mp hu_sum.hasSum (δ ^ 2 / 2) (by positivity)
    rw [SummationFilter.unconditional_filter, Filter.eventually_atTop] at hhas
    obtain ⟨F, hF⟩ := hhas
    set K : ℕ := F.sup (fun n : ℤ => n.natAbs) + 1
    refine Filter.eventually_atTop.mpr ⟨K, fun N hN => ?_⟩
    set S_N := Finset.Ico (-(N : ℤ) * (L : ℤ)) ((N : ℤ) * (L : ℤ))
    have hFsub : F ⊆ S_N := by
      intro n hn
      have hle : n.natAbs < K := Nat.lt_succ_of_le (Finset.le_sup (f := fun n : ℤ => n.natAbs) hn)
      have habs : -(N : ℤ) ≤ n ∧ n < (N : ℤ) := by omega
      have hL1 : (1 : ℤ) ≤ (L : ℤ) := by omega
      simp only [S_N, Finset.mem_Ico]
      constructor <;> nlinarith
    have hdist_sq : dist (truncL N) u ^ 2 ≤ ∑' n : ℤ, ‖u n‖ ^ 2 - ∑ n ∈ S_N, ‖u n‖ ^ 2 := by
      rw [dist_eq_norm]
      have hnorm_diff : ‖truncL N - u‖ ^ 2 = ∑' n : ℤ, ‖(truncL N - u) n‖ ^ 2 := by
        simpa only [h2, Real.rpow_two] using lp.norm_rpow_eq_tsum hpos2 (truncL N - u)
      rw [hnorm_diff]
      have hdiff_sum : Summable fun n : ℤ => ‖(truncL N - u) n‖ ^ 2 := by
        simpa only [h2, Real.rpow_two] using (lp.memℓp (truncL N - u)).summable hpos2
      have hpt : ∀ n : ℤ,
          ‖(truncL N - u) n‖ ^ 2 + (if n ∈ S_N then ‖u n‖ ^ 2 else 0) = ‖u n‖ ^ 2 := by
        intro n
        change ‖(if -(N : ℤ) * (L : ℤ) ≤ n ∧ n < (N : ℤ) * (L : ℤ) then u n else 0) - u n‖ ^ 2 +
          (if n ∈ S_N then ‖u n‖ ^ 2 else 0) = ‖u n‖ ^ 2
        by_cases hn : n ∈ S_N
        · have hn' := Finset.mem_Ico.mp hn
          simp only [hn, eq_true hn', ↓reduceIte, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, zero_add]
        · have hn' : ¬(-(N : ℤ) * (L : ℤ) ≤ n ∧ n < (N : ℤ) * (L : ℤ)) :=
            fun h => hn (Finset.mem_Ico.mpr h)
          simp only [hn, hn', ↓reduceIte, zero_sub, norm_neg, add_zero]
      have hfin_sum : Summable fun n : ℤ => if n ∈ S_N then ‖u n‖ ^ 2 else 0 :=
        summable_of_ne_finset_zero (s := S_N) fun n hn => by simp [hn]
      have hadd := hdiff_sum.tsum_add hfin_sum
      simp_rw [hpt] at hadd
      have htsum_eq : (∑' n : ℤ, if n ∈ S_N then ‖u n‖ ^ 2 else 0) = ∑ n ∈ S_N, ‖u n‖ ^ 2 := by
        rw [tsum_eq_sum (s := S_N) fun n hn => by simp [hn]]
        exact Finset.sum_congr rfl fun n hn => by simp [hn]
      rw [htsum_eq] at hadd
      linarith
    have hclose := hF S_N hFsub
    rw [Real.dist_eq, abs_lt] at hclose
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le (by linarith)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hcont_norm : Tendsto (fun N => ‖truncL N‖) atTop (𝓝 ‖u‖) :=
    continuous_norm.continuousAt.tendsto.comp htrunc_tend
  have hcont_res : Tendsto (fun N => ‖(H - z • 1) (truncL N)‖) atTop (𝓝 ‖(H - z • 1) u‖) :=
    (continuous_norm.comp (H - z • 1).continuous).continuousAt.tendsto.comp htrunc_tend
  have hcomb_tend : Tendsto (fun N => η * ‖truncL N‖ - ‖(H - z • 1) (truncL N)‖) atTop
      (𝓝 (η * ‖u‖ - ‖(H - z • 1) u‖)) :=
    (tendsto_const_nhds.mul hcont_norm).sub hcont_res
  obtain ⟨N, hN_pos, hN_app⟩ :=
    ((hcont_norm.eventually (Ioi_mem_nhds hu_pos)).and
      (hcomb_tend.eventually
        (Ioi_mem_nhds (by nlinarith : 0 < η * ‖u‖ - ‖(H - z • 1) u‖)))).exists
  refine ⟨N, truncL N, hN_pos, by linarith, fun n hn => ?_⟩
  change (if -(N : ℤ) * (L : ℤ) ≤ n ∧ n < (N : ℤ) * (L : ℤ) then u n else 0) = 0
  simp only [show ¬(-(N : ℤ) * (L : ℤ) ≤ n ∧ n < (N : ℤ) * (L : ℤ)) by omega, ↓reduceIte]

/-- **Flat-top weighted-tent singular spectral approximation:**
If `chiralWeight R` satisfies the uniform ergodic lower bound
`∀ φ, B * L ≤ ∑_{j < L} chiralWeight R (φ + j * β)`, then every spectral point
`z ∈ σ(chiralMathieuCLM β θ)` lies within `8 / (B * L) + 24 * π * L * |β - α'|` of
`σ(chiralMathieuCLM α' θ')` for some phase `θ' : ℝ`. -/
public theorem exists_chiral_singular_approx {β α' R B : ℝ} (hR : 1 ≤ R) (hB : 0 < B)
    {L : ℕ} (hL : 1 ≤ L)
    (herg : ∀ φ : ℝ, B * (L : ℝ) ≤ ∑ j ∈ Finset.range L, chiralWeight R (φ + (j : ℝ) * β))
    (θ : ℝ) {z : ℂ} (hz : z ∈ spectrum ℂ (chiralMathieuCLM β θ)) :
    ∃ (θ' : ℝ) (w : ℂ), w ∈ spectrum ℂ (chiralMathieuCLM α' θ') ∧
      dist z w ≤ 8 / (B * (L : ℝ)) + 24 * Real.pi * (L : ℝ) * |β - α'| := by
  set H := chiralMathieuCLM β θ
  have hBL_pos : 0 < B * (L : ℝ) := by positivity
  set η : ℝ := 1 / (B * (L : ℝ))
  have hη_pos : 0 < η := by positivity
  have hpos2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  obtain ⟨N, uN, hN_pos, hN_app, huN_supp⟩ :=
    exists_compactly_supported_approx_eigen hz hL hη_pos
  have hRpos : 0 < R := by linarith
  have hL1 : (1 : ℤ) ≤ (L : ℤ) := by omega
  have hN4 : ((N + 4 : ℕ) : ℤ) = (N : ℤ) + 4 := by push_cast; ring
  have hN2 : ((N + 2 : ℕ) : ℤ) = (N : ℤ) + 2 := by push_cast; ring
  set w : ℤ → ℝ := fun m => chiralWeight R (θ + (m : ℝ) * β)
  have hw_pos : ∀ m : ℤ, 0 < w m := fun m => chiralWeight_pos hRpos _
  have hw_sum : ∀ a : ℤ, B * (L : ℝ) ≤ ∑ j ∈ Finset.range L, w (a + (j : ℤ)) := fun a => by
    have h1 := herg (θ + (a : ℝ) * β)
    refine h1.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    dsimp only [w]; congr 1; push_cast; ring
  have hw_hop : ∀ m : ℤ, |chiralHopping β θ m| * w m ≤ 1 := fun m =>
    abs_chiralHopping_mul_chiralWeight_le hRpos _
  -- Define localized vector `v_k := (weightedTent w L k) * uN` for `k ∈ K_set = Icc (-N-2) (N+2)`
  set K_set : Finset ℤ := Finset.Icc (-((N + 2 : ℕ) : ℤ)) ((N + 2 : ℕ) : ℤ)
  let v_k (k : ℤ) : EllTwo :=
    ⟨fun n => (weightedTent w L k n : ℂ) * uN n,
      (lp.memℓp uN).mono' fun n => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hb := weightedTent_bounds hw_pos hL k n
        rw [abs_of_nonneg hb.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hb.2⟩
  -- Finite support set `T_N = Ico (-(N+4)*L) ((N+4)*L)` covers `uN`, `v_k`, and `(H - z)` images
  set T_N : Finset ℤ := Finset.Ico (-((N + 4 : ℕ) : ℤ) * (L : ℤ)) (((N + 4 : ℕ) : ℤ) * (L : ℤ))
  have hvk_norm : ∀ k : ℤ,
      ‖v_k k‖ ^ 2 = ∑ n ∈ T_N, (weightedTent w L k n) ^ 2 * ‖uN n‖ ^ 2 := fun k => by
    have h := lp.norm_rpow_eq_tsum hpos2 (v_k k)
    simp only [h2, Real.rpow_two] at h
    rw [h, tsum_eq_sum (s := T_N)]
    · refine Finset.sum_congr rfl fun n _ => ?_
      change ‖(weightedTent w L k n : ℂ) * uN n‖ ^ 2 = _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    · intro n hn
      simp only [T_N, Finset.mem_Ico, not_and_or, not_le, not_lt] at hn
      have hu0' : uN n = 0 :=
        huN_supp n (by rcases hn with h' | h' <;> [left; right] <;> nlinarith)
      change ‖(weightedTent w L k n : ℂ) * uN n‖ ^ 2 = 0
      simp [hu0']
  have huN_norm : ‖uN‖ ^ 2 = ∑ n ∈ T_N, ‖uN n‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum hpos2 uN
    simp only [h2, Real.rpow_two] at h
    rw [h, tsum_eq_sum (s := T_N)]
    intro n hn
    simp only [T_N, Finset.mem_Ico, not_and_or, not_le, not_lt] at hn
    rw [huN_supp n (by rcases hn with h' | h' <;> [left; right] <;> nlinarith)]
    simp
  have hres_norm : ‖(H - z • 1) uN‖ ^ 2 = ∑ n ∈ T_N, ‖(H - z • 1) uN n‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum hpos2 ((H - z • 1) uN)
    simp only [h2, Real.rpow_two] at h
    rw [h, tsum_eq_sum (s := T_N)]
    intro n hn
    simp only [T_N, Finset.mem_Ico, not_and_or, not_le, not_lt] at hn
    change ‖H uN n - z * uN n‖ ^ 2 = 0
    simp only [H, chiralMathieuCLM_apply]
    have h1 : uN (n + 1) = 0 :=
      huN_supp (n + 1) (by rcases hn with h' | h' <;> [left; right] <;> nlinarith)
    have h2' : uN (n - 1) = 0 :=
      huN_supp (n - 1) (by rcases hn with h' | h' <;> [left; right] <;> nlinarith)
    have h3 : uN n = 0 :=
      huN_supp n (by rcases hn with h' | h' <;> [left; right] <;> nlinarith)
    simp [h1, h2', h3]
  -- Lower bound: `‖uN‖² ≤ ∑ k ∈ K_set, ‖v_k k‖²`
  have hsum_v_ge : ‖uN‖ ^ 2 ≤ ∑ k ∈ K_set, ‖v_k k‖ ^ 2 := by
    rw [huN_norm]
    simp_rw [hvk_norm]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun n hn => ?_
    by_cases hsupp_n : -(N : ℤ) * (L : ℤ) ≤ n ∧ n < (N : ℤ) * (L : ℤ)
    · set k₀ : ℤ := n / (L : ℤ)
      have hLZ : (0 : ℤ) < (L : ℤ) := by omega
      have hk₀_mem : k₀ ∈ K_set := by
        simp only [K_set, Finset.mem_Icc]
        have hrem_nn := Int.emod_nonneg n hLZ.ne'
        have hrem_lt := Int.emod_lt_of_pos n hLZ
        have hdiv := Int.mul_ediv_add_emod n (L : ℤ)
        constructor <;> nlinarith
      have htent1 : weightedTent w L k₀ n = 1 := by
        have hrem_nn := Int.emod_nonneg n hLZ.ne'
        have hrem_lt := Int.emod_lt_of_pos n hLZ
        have hdiv := Int.mul_ediv_add_emod n (L : ℤ)
        unfold weightedTent
        simp only [show ¬(n < (k₀ - 1) * (L : ℤ)) by nlinarith,
          show ¬(n < k₀ * (L : ℤ)) by nlinarith,
          show n < (k₀ + 1) * (L : ℤ) by nlinarith, ↓reduceIte]
      calc ‖uN n‖ ^ 2
          = (weightedTent w L k₀ n) ^ 2 * ‖uN n‖ ^ 2 := by rw [htent1]; ring
        _ ≤ ∑ k ∈ K_set, (weightedTent w L k n) ^ 2 * ‖uN n‖ ^ 2 :=
            Finset.single_le_sum
              (f := fun k => (weightedTent w L k n) ^ 2 * ‖uN n‖ ^ 2)
              (fun k _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hk₀_mem
    · have hu0' : uN n = 0 := huN_supp n (by omega)
      simp [hu0']
  -- Upper bound on `∑ k ∈ K_set, ‖(H - z) (v_k k)‖²`:
  -- Decompose `(H - z)(v_k k) n = χ_k n * ((H - z) uN n) + [H, χ_k] uN n`!
  have hsum_res_le : ∑ k ∈ K_set, ‖(H - z • 1) (v_k k)‖ ^ 2 ≤
      (6 * η ^ 2 + 16 / (B * (L : ℝ)) ^ 2) * ‖uN‖ ^ 2 := by
    have hper_k : ∀ k ∈ K_set, ‖(H - z • 1) (v_k k)‖ ^ 2 ≤
        ∑ n ∈ T_N, (2 * (weightedTent w L k n) ^ 2 * ‖(H - z • 1) uN n‖ ^ 2 +
          4 * (if ((k - 1) * (L : ℤ) ≤ n ∧ n < k * (L : ℤ)) ∨
              ((k + 1) * (L : ℤ) ≤ n ∧ n < (k + 2) * (L : ℤ))
              then (1 / (B * (L : ℝ))) ^ 2 else 0) *
            ‖uN (n + 1)‖ ^ 2 +
          4 * (if ((k - 1) * (L : ℤ) ≤ n - 1 ∧ n - 1 < k * (L : ℤ)) ∨
              ((k + 1) * (L : ℤ) ≤ n - 1 ∧ n - 1 < (k + 2) * (L : ℤ))
              then (1 / (B * (L : ℝ))) ^ 2 else 0) *
            ‖uN (n - 1)‖ ^ 2) := fun k _ => by
      have h := lp.norm_rpow_eq_tsum hpos2 ((H - z • 1) (v_k k))
      simp only [h2, Real.rpow_two] at h
      rw [h, tsum_eq_sum (s := T_N)]
      · refine Finset.sum_le_sum fun n _ => ?_
        have hdecomp : (H - z • 1) (v_k k) n =
            (weightedTent w L k n : ℂ) * ((H - z • 1) uN n) +
            ((chiralHopping β θ n : ℂ) *
                ((weightedTent w L k (n + 1) - weightedTent w L k n : ℝ) : ℂ) * uN (n + 1) +
             (chiralHopping β θ (n - 1) : ℂ) *
                ((weightedTent w L k (n - 1) - weightedTent w L k n : ℝ) : ℂ) * uN (n - 1)) := by
          change H (v_k k) n - z * v_k k n = _
          simp only [H, chiralMathieuCLM_apply]
          change (chiralHopping β θ n : ℂ) * ((weightedTent w L k (n + 1) : ℂ) * uN (n + 1)) +
              (chiralHopping β θ (n - 1) : ℂ) * ((weightedTent w L k (n - 1) : ℂ) * uN (n - 1)) -
              z * ((weightedTent w L k n : ℂ) * uN n) =
            (weightedTent w L k n : ℂ) * ((chiralHopping β θ n : ℂ) * uN (n + 1) +
              (chiralHopping β θ (n - 1) : ℂ) * uN (n - 1) - z * uN n) + _
          push_cast; ring
        rw [hdecomp]
        set a1 := (weightedTent w L k n : ℂ) * ((H - z • 1) uN n)
        set a2 := (chiralHopping β θ n : ℂ) *
          ((weightedTent w L k (n + 1) - weightedTent w L k n : ℝ) : ℂ) * uN (n + 1)
        set a3 := (chiralHopping β θ (n - 1) : ℂ) *
          ((weightedTent w L k (n - 1) - weightedTent w L k n : ℝ) : ℂ) * uN (n - 1)
        have htri := norm_add3_sq_le a1 a2 a3
        have ha1 : ‖a1‖ ^ 2 = (weightedTent w L k n) ^ 2 * ‖(H - z • 1) uN n‖ ^ 2 := by
          dsimp [a1]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        have ha2 : ‖a2‖ ^ 2 ≤
            (if ((k - 1) * (L : ℤ) ≤ n ∧ n < k * (L : ℤ)) ∨
                ((k + 1) * (L : ℤ) ≤ n ∧ n < (k + 2) * (L : ℤ))
                then (1 / (B * (L : ℝ))) ^ 2 else 0) *
              ‖uN (n + 1)‖ ^ 2 := by
          dsimp [a2]
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, mul_pow, mul_pow]
          have hstep := weightedTent_step hw_pos hL hBL_pos hw_sum k n
          split_ifs at hstep ⊢
          · have hprod :
                |chiralHopping β θ n| * |weightedTent w L k (n + 1) - weightedTent w L k n| ≤
                1 / (B * (L : ℝ)) := by
              calc |chiralHopping β θ n| * |weightedTent w L k (n + 1) - weightedTent w L k n|
                  ≤ |chiralHopping β θ n| * (w n / (B * (L : ℝ))) :=
                    mul_le_mul_of_nonneg_left hstep (abs_nonneg _)
                _ = (|chiralHopping β θ n| * w n) / (B * (L : ℝ)) := by ring
                _ ≤ 1 / (B * (L : ℝ)) := div_le_div_of_nonneg_right (hw_hop n) hBL_pos.le
            have hsq := pow_le_pow_left₀ (by positivity) hprod 2
            rw [mul_pow] at hsq
            exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
          · have h0 : weightedTent w L k (n + 1) - weightedTent w L k n = 0 :=
              abs_eq_zero.mp (le_antisymm hstep (abs_nonneg _))
            simp [h0]
        have ha3 : ‖a3‖ ^ 2 ≤
            (if ((k - 1) * (L : ℤ) ≤ n - 1 ∧ n - 1 < k * (L : ℤ)) ∨
                ((k + 1) * (L : ℤ) ≤ n - 1 ∧ n - 1 < (k + 2) * (L : ℤ))
                then (1 / (B * (L : ℝ))) ^ 2 else 0) *
              ‖uN (n - 1)‖ ^ 2 := by
          dsimp [a3]
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, mul_pow, mul_pow]
          have hstep := weightedTent_step hw_pos hL hBL_pos hw_sum k (n - 1)
          have heq_sub : |weightedTent w L k (n - 1) - weightedTent w L k n| =
              |weightedTent w L k (n - 1 + 1) - weightedTent w L k (n - 1)| := by
            rw [sub_add_cancel, abs_sub_comm]
          rw [heq_sub]
          split_ifs at hstep ⊢
          · have hprod : |chiralHopping β θ (n - 1)| *
                |weightedTent w L k (n - 1 + 1) - weightedTent w L k (n - 1)| ≤
                1 / (B * (L : ℝ)) := by
              calc |chiralHopping β θ (n - 1)| *
                    |weightedTent w L k (n - 1 + 1) - weightedTent w L k (n - 1)|
                  ≤ |chiralHopping β θ (n - 1)| * (w (n - 1) / (B * (L : ℝ))) :=
                    mul_le_mul_of_nonneg_left hstep (abs_nonneg _)
                _ = (|chiralHopping β θ (n - 1)| * w (n - 1)) / (B * (L : ℝ)) := by ring
                _ ≤ 1 / (B * (L : ℝ)) := div_le_div_of_nonneg_right (hw_hop (n - 1)) hBL_pos.le
            have hsq := pow_le_pow_left₀ (by positivity) hprod 2
            rw [mul_pow] at hsq
            exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
          · have h0 : weightedTent w L k n - weightedTent w L k (n - 1) = 0 := by
              simpa only [sub_add_cancel] using abs_eq_zero.mp (le_antisymm hstep (abs_nonneg _))
            simp [h0]
        linarith
      · intro n hn
        simp only [T_N, Finset.mem_Ico, not_and_or, not_le, not_lt] at hn
        change ‖H (v_k k) n - z * v_k k n‖ ^ 2 = 0
        simp only [H, chiralMathieuCLM_apply]
        have h1 : uN (n + 1) = 0 :=
          huN_supp (n + 1) (by rcases hn with h' | h' <;> [left; right] <;> nlinarith)
        have h2' : uN (n - 1) = 0 :=
          huN_supp (n - 1) (by rcases hn with h' | h' <;> [left; right] <;> nlinarith)
        have h3 : uN n = 0 := huN_supp n (by rcases hn with h' | h' <;> [left; right] <;> nlinarith)
        change ‖(chiralHopping β θ n : ℂ) * ((weightedTent w L k (n + 1) : ℂ) * uN (n + 1)) +
            (chiralHopping β θ (n - 1) : ℂ) * ((weightedTent w L k (n - 1) : ℂ) * uN (n - 1)) -
            z * ((weightedTent w L k n : ℂ) * uN n)‖ ^ 2 = 0
        simp [h1, h2', h3]
    -- Sum over `k ∈ K_set` and exchange sums!
    have htot := Finset.sum_le_sum hper_k
    simp_rw [Finset.sum_add_distrib] at htot
    -- Bound part 1: for each `n`, `∑ k ∈ K_set, (weightedTent w L k n)² ≤ 3`
    have hpart1 :
        (∑ k ∈ K_set, ∑ n ∈ T_N, 2 * (weightedTent w L k n) ^ 2 * ‖(H - z • 1) uN n‖ ^ 2) ≤
        6 * ‖(H - z • 1) uN‖ ^ 2 := by
      rw [Finset.sum_comm, hres_norm, Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      have h3 := weightedTent_sum_sq_le_three hw_pos hL K_set n
      have hfac : ∑ k ∈ K_set, 2 * (weightedTent w L k n) ^ 2 * ‖(H - z • 1) uN n‖ ^ 2 =
          2 * (∑ k ∈ K_set, (weightedTent w L k n) ^ 2) * ‖(H - z • 1) uN n‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hfac]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num))
        (sq_nonneg _)).trans_eq (by ring)
    -- Helper: for any integer `m`, at most 2 values of `k` place `m` in the left/right ramp of `k`
    have hramp_card : ∀ m : ℤ,
        (∑ k ∈ K_set, (if ((k - 1) * (L : ℤ) ≤ m ∧ m < k * (L : ℤ)) ∨
            ((k + 1) * (L : ℤ) ≤ m ∧ m < (k + 2) * (L : ℤ))
            then (1 / (B * (L : ℝ))) ^ 2 else 0)) ≤
          2 * (1 / (B * (L : ℝ))) ^ 2 := fun m =>
      weightedTent_ramp_sum_le_two hL K_set ((1 / (B * (L : ℝ))) ^ 2) (sq_nonneg _) m
    -- Part 2 & Part 3: shifted sums `∑_{n ∈ T_N} ‖uN (n ± 1)‖² = ‖uN‖²`
    have hshift_uN : ∀ d : ℤ, |d| ≤ 1 → ∑ n ∈ T_N, ‖uN (n + d)‖ ^ 2 = ‖uN‖ ^ 2 := fun d hd => by
      have hd' := abs_le.mp hd
      have hnorm := lp.norm_rpow_eq_tsum hpos2 uN
      simp only [h2, Real.rpow_two] at hnorm
      rw [hnorm]
      let e : ℤ ≃ ℤ := Equiv.addRight d
      rw [← e.tsum_eq (fun n => ‖uN n‖ ^ 2), tsum_eq_sum (s := T_N)]
      · rfl
      · intro n hn
        simp only [T_N, Finset.mem_Ico, not_and_or, not_le, not_lt] at hn
        simp [e, huN_supp (n + d) (by rcases hn with h' | h' <;> [left; right] <;> nlinarith)]
    have hpart2 : (∑ k ∈ K_set, ∑ n ∈ T_N,
        4 * (if ((k - 1) * (L : ℤ) ≤ n ∧ n < k * (L : ℤ)) ∨
            ((k + 1) * (L : ℤ) ≤ n ∧ n < (k + 2) * (L : ℤ))
            then (1 / (B * (L : ℝ))) ^ 2 else 0) *
          ‖uN (n + 1)‖ ^ 2) ≤ 8 / (B * (L : ℝ)) ^ 2 * ‖uN‖ ^ 2 := by
      rw [Finset.sum_comm, ← hshift_uN 1 (by norm_num), Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      have hfac : (∑ k ∈ K_set,
          4 * (if ((k - 1) * (L : ℤ) ≤ n ∧ n < k * (L : ℤ)) ∨
              ((k + 1) * (L : ℤ) ≤ n ∧ n < (k + 2) * (L : ℤ))
              then (1 / (B * (L : ℝ))) ^ 2 else 0) *
            ‖uN (n + 1)‖ ^ 2) =
          4 * (∑ k ∈ K_set, (if ((k - 1) * (L : ℤ) ≤ n ∧ n < k * (L : ℤ)) ∨
              ((k + 1) * (L : ℤ) ≤ n ∧ n < (k + 2) * (L : ℤ))
              then (1 / (B * (L : ℝ))) ^ 2 else 0)) *
            ‖uN (n + 1)‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hfac]
      have h1 : 4 * (2 * (1 / (B * (L : ℝ))) ^ 2) = 8 / (B * (L : ℝ)) ^ 2 := by ring
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hramp_card n) (by norm_num))
        (sq_nonneg _)).trans_eq (by rw [h1])
    have hpart3 : (∑ k ∈ K_set, ∑ n ∈ T_N,
        4 * (if ((k - 1) * (L : ℤ) ≤ n - 1 ∧ n - 1 < k * (L : ℤ)) ∨
            ((k + 1) * (L : ℤ) ≤ n - 1 ∧ n - 1 < (k + 2) * (L : ℤ))
            then (1 / (B * (L : ℝ))) ^ 2 else 0) *
          ‖uN (n - 1)‖ ^ 2) ≤ 8 / (B * (L : ℝ)) ^ 2 * ‖uN‖ ^ 2 := by
      rw [Finset.sum_comm, ← hshift_uN (-1) (by norm_num), Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      have hfac : (∑ k ∈ K_set,
          4 * (if ((k - 1) * (L : ℤ) ≤ n - 1 ∧ n - 1 < k * (L : ℤ)) ∨
              ((k + 1) * (L : ℤ) ≤ n - 1 ∧ n - 1 < (k + 2) * (L : ℤ))
              then (1 / (B * (L : ℝ))) ^ 2 else 0) *
            ‖uN (n - 1)‖ ^ 2) =
          4 * (∑ k ∈ K_set, (if ((k - 1) * (L : ℤ) ≤ n - 1 ∧ n - 1 < k * (L : ℤ)) ∨
              ((k + 1) * (L : ℤ) ≤ n - 1 ∧ n - 1 < (k + 2) * (L : ℤ))
              then (1 / (B * (L : ℝ))) ^ 2 else 0)) *
            ‖uN (n - 1)‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hfac, show n + -1 = n - 1 by ring]
      have h1 : 4 * (2 * (1 / (B * (L : ℝ))) ^ 2) = 8 / (B * (L : ℝ)) ^ 2 := by ring
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hramp_card (n - 1)) (by norm_num))
        (sq_nonneg _)).trans_eq (by rw [h1])
    have hsq_app : ‖(H - z • 1) uN‖ ^ 2 ≤ η ^ 2 * ‖uN‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖(H - z • 1) uN‖ ≤ η * ‖uN‖) 2
      simpa [mul_pow] using this
    have hsum_bd : 6 * ‖(H - z • 1) uN‖ ^ 2 + 8 / (B * (L : ℝ)) ^ 2 * ‖uN‖ ^ 2 +
        8 / (B * (L : ℝ)) ^ 2 * ‖uN‖ ^ 2 ≤ (6 * η ^ 2 + 16 / (B * (L : ℝ)) ^ 2) * ‖uN‖ ^ 2 := by
      have heq : (6 * η ^ 2 + 16 / (B * (L : ℝ)) ^ 2) * ‖uN‖ ^ 2 =
          6 * (η ^ 2 * ‖uN‖ ^ 2) + 8 / (B * (L : ℝ)) ^ 2 * ‖uN‖ ^ 2 +
          8 / (B * (L : ℝ)) ^ 2 * ‖uN‖ ^ 2 := by ring
      linarith
    exact htot.trans ((add_le_add (add_le_add hpart1 hpart2) hpart3).trans hsum_bd)
  -- Pigeonhole over `k ∈ K_set`: since `6 η² + 16 / (BL)² = 22 / (BL)² < (8 / (BL))² = 64 / (BL)²`,
  -- some `k₀ ∈ K_set` has `v_k k₀ ≠ 0` and `‖(H - z)(v_k k₀)‖ ≤ (8 / (B L)) * ‖v_k k₀‖`!
  have hsum_pos : 0 < ∑ k ∈ K_set,
      ((8 / (B * (L : ℝ))) ^ 2 * ‖v_k k‖ ^ 2 - ‖(H - z • 1) (v_k k)‖ ^ 2) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have huN_sq : 0 < ‖uN‖ ^ 2 := sq_pos_of_pos hN_pos
    have hcoeff : 6 * η ^ 2 + 16 / (B * (L : ℝ)) ^ 2 < (8 / (B * (L : ℝ))) ^ 2 := by
      dsimp only [η]
      have h1 : 6 * (1 / (B * (L : ℝ))) ^ 2 + 16 / (B * (L : ℝ)) ^ 2 =
          22 / (B * (L : ℝ)) ^ 2 := by ring
      have h2 : (8 / (B * (L : ℝ))) ^ 2 = 64 / (B * (L : ℝ)) ^ 2 := by ring
      rw [h1, h2]
      exact div_lt_div_of_pos_right (by norm_num) (sq_pos_of_pos hBL_pos)
    have h1 := mul_lt_mul_of_pos_right hcoeff huN_sq
    have h2 := mul_le_mul_of_nonneg_left hsum_v_ge (sq_nonneg (8 / (B * (L : ℝ))))
    linarith
  obtain ⟨k₀, -, hk₀⟩ : ∃ k₀ ∈ K_set,
      0 < (8 / (B * (L : ℝ))) ^ 2 * ‖v_k k₀‖ ^ 2 - ‖(H - z • 1) (v_k k₀)‖ ^ 2 := by
    by_contra hall
    push Not at hall
    have hle0 := Finset.sum_nonpos fun k hk => hall k hk
    linarith
  set v : EllTwo := v_k k₀
  have hv_ne : v ≠ 0 := by
    intro h0
    have hk₀' : 0 < (8 / (B * (L : ℝ))) ^ 2 * ‖v‖ ^ 2 - ‖(H - z • 1) v‖ ^ 2 := hk₀
    rw [h0, map_zero, norm_zero] at hk₀'
    norm_num at hk₀'
  have hv_app : ‖(H - z • 1) v‖ ≤ (8 / (B * (L : ℝ))) * ‖v‖ := by
    have hsq : ‖(H - z • 1) v‖ ^ 2 ≤ ((8 / (B * (L : ℝ))) * ‖v‖) ^ 2 := by
      rw [mul_pow]; linarith
    exact le_of_sq_le_sq hsq (by positivity)
  -- Phase shift `θ' := θ + (k₀ * L) * (β - α')` matches hopping on `supp v ⊆ [k₀ L - L, k₀ L + 2L)`
  set θ' : ℝ := θ + ((k₀ * (L : ℤ) : ℤ) : ℝ) * (β - α')
  set H' := chiralMathieuCLM α' θ'
  have hv_supp : ∀ n : ℤ, n < (k₀ - 1) * (L : ℤ) ∨ (k₀ + 2) * (L : ℤ) ≤ n → v n = 0 :=
    fun n hn => by
      change (weightedTent w L k₀ n : ℂ) * uN n = 0
      rw [weightedTent_eq_zero_of_outside w hL k₀ n hn]
      simp
  have hpert : ‖(H' - H) v‖ ≤ 24 * Real.pi * (L : ℝ) * |β - α'| * ‖v‖ :=
    chiral_localized_perturbation β α' θ hL k₀ v hv_supp
  have hv_app' :
      ‖(H' - z • 1) v‖ ≤ (8 / (B * (L : ℝ)) + 24 * Real.pi * (L : ℝ) * |β - α'|) * ‖v‖ := by
    have hdecomp : (H' - z • 1) v = (H - z • 1) v + (H' - H) v := by
      simp only [sub_apply]; abel
    rw [hdecomp, add_mul]
    exact (norm_add_le _ _).trans (by linarith)
  obtain ⟨w, hw_mem, hw_dist⟩ :=
    exists_mem_spectrum_dist_le_of_approx_eigen (isSelfAdjoint_chiralMathieuCLM α' θ') hv_ne hv_app'
  exact ⟨θ', w, hw_mem, hw_dist⟩

/-- **Combined `o(1/q)` odd-rational approximation for the chiral operator:**
For every irrational `β` and `ε > 0`, there exist `p : ℤ`, odd `q ≥ 3` (`IsCoprime p q`), and
`δ > 0` satisfying `4 * π / q + 2 * q * δ < ε` such that every `z ∈ σ(chiralMathieuCLM β θ)`
(for any phase `θ : ℝ`) lies within distance `δ` of `σ(chiralMathieuCLM (p / q) θ')` for some
`θ' : ℝ`. -/
public theorem exists_odd_rational_chiral_approx {β : ℝ} (hβ : Irrational β) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : ℤ) (q : ℕ) (δ : ℝ),
      3 ≤ q ∧ Odd q ∧ IsCoprime p (q : ℤ) ∧ 0 < δ ∧
      4 * Real.pi / (q : ℝ) + 2 * (q : ℝ) * δ < ε ∧
      ∀ (θ : ℝ) (z : ℂ), z ∈ spectrum ℂ (chiralMathieuCLM β θ) →
        ∃ (θ' : ℝ) (w : ℂ), w ∈ spectrum ℂ (chiralMathieuCLM ((p : ℝ) / (q : ℝ)) θ') ∧
          dist z w ≤ δ := by
  -- Step 1: Choose integer stride divisor `K ≥ 1` so `48 * π / K < ε / 4`
  set K : ℕ := max 1 (Nat.ceil (200 * Real.pi / ε) + 1)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK_big : 48 * Real.pi / (K : ℝ) < ε / 4 := by
    have hceil : 200 * Real.pi / ε < (K : ℝ) := by
      have h1 := Nat.le_ceil (200 * Real.pi / ε)
      have h2 : (Nat.ceil (200 * Real.pi / ε) : ℝ) < (K : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (200 * Real.pi / ε) < K)
      linarith
    have h1 := (div_lt_iff₀ hε).mp hceil
    rw [div_lt_iff₀ hKpos]
    nlinarith [Real.pi_pos]
  -- Step 2: Choose ergodic weight density `B > 0` so `32 * K / B < ε / 4`
  set B : ℝ := 200 * (K : ℝ) / ε
  have hBpos : 0 < B := by positivity
  obtain ⟨R, L₀, hR1, hL₀1, herg⟩ := exists_uniform_chiralWeight_sum_ge hβ B hBpos
  -- Step 3: Pick odd `q` sufficiently large with `|β - p/q| < 1/q²`
  set M : ℕ := max (2 * K * L₀) (Nat.ceil (16 * Real.pi / ε) + 1)
  obtain ⟨p, q, hMq, hq3, hodd, hcop, happrox⟩ := exists_odd_dirichlet_approx hβ M
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set L : ℕ := q / K
  have hL_ge : L₀ ≤ L := by
    have hq_ge : K * L₀ ≤ q := by
      have : 2 * K * L₀ < q := lt_of_le_of_lt (le_max_left _ _) hMq
      nlinarith
    exact (Nat.le_div_iff_mul_le (by omega : 0 < K)).mpr (by linarith)
  have hL1 : 1 ≤ L := hL₀1.trans hL_ge
  have hL_le : (L : ℝ) ≤ (q : ℝ) / (K : ℝ) := by
    rw [le_div_iff₀ hKpos]
    have : L * K ≤ q := Nat.div_mul_le_self q K
    exact_mod_cast this
  have hL_ge_half : (q : ℝ) / (2 * (K : ℝ)) ≤ (L : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (K : ℝ))]
    have h1 : q < (L + 1) * K := by
      rw [add_mul, one_mul]
      exact Nat.lt_div_mul_add (a := q) (b := K) (by omega)
    have h1R : (q : ℝ) < ((L : ℝ) + 1) * (K : ℝ) := by exact_mod_cast h1
    have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    nlinarith
  set δ : ℝ := 8 / (B * (L : ℝ)) + 24 * Real.pi * (L : ℝ) * |β - (p : ℝ) / (q : ℝ)|
  have hδ_pos : 0 < δ := by positivity
  refine ⟨p, q, δ, hq3, hodd, hcop, hδ_pos, ?_, ?_⟩
  · have hterm_q : 4 * Real.pi / (q : ℝ) < ε / 4 := by
      have hceil : 16 * Real.pi / ε < (q : ℝ) := by
        have h1 := Nat.le_ceil (16 * Real.pi / ε)
        have h2 : (Nat.ceil (16 * Real.pi / ε) : ℝ) < (q : ℝ) := by
          have : Nat.ceil (16 * Real.pi / ε) + 1 ≤ M := le_max_right _ _
          exact_mod_cast (by omega : Nat.ceil (16 * Real.pi / ε) < q)
        linarith
      have h1 := (div_lt_iff₀ hε).mp hceil
      rw [div_lt_iff₀ hqpos]
      linarith
    have hterm_comm : 2 * (q : ℝ) * (8 / (B * (L : ℝ))) < ε / 4 := by
      have hBL_ge : B * ((q : ℝ) / (2 * (K : ℝ))) ≤ B * (L : ℝ) :=
        mul_le_mul_of_nonneg_left hL_ge_half hBpos.le
      have h1 : 2 * (q : ℝ) * (8 / (B * (L : ℝ))) ≤
          2 * (q : ℝ) * (8 / (B * ((q : ℝ) / (2 * (K : ℝ))))) := by
        gcongr
      have h2 : 2 * (q : ℝ) * (8 / (B * ((q : ℝ) / (2 * (K : ℝ))))) = 32 * (K : ℝ) / B := by
        field_simp [hBpos.ne', hqpos.ne', hKpos.ne']; ring
      have h3 : 32 * (K : ℝ) / B = (32 / 200) * ε := by
        dsimp only [B]; field_simp [hKpos.ne', hε.ne']
      linarith
    have hterm_pert :
        2 * (q : ℝ) * (24 * Real.pi * (L : ℝ) * |β - (p : ℝ) / (q : ℝ)|) < ε / 4 := by
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      calc 2 * (q : ℝ) * (24 * Real.pi * (L : ℝ) * |β - (p : ℝ) / (q : ℝ)|)
          < 2 * (q : ℝ) * (24 * Real.pi * (L : ℝ) * (1 / (q : ℝ) ^ 2)) :=
            mul_lt_mul_of_pos_left
              (mul_lt_mul_of_pos_left happrox (by positivity)) (by positivity)
        _ = 48 * Real.pi * ((L : ℝ) / (q : ℝ)) := by field_simp [hqpos.ne']; ring
        _ ≤ 48 * Real.pi * (1 / (K : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_div_iff₀ hqpos hKpos, one_mul]
            exact (le_div_iff₀ hKpos).mp hL_le
        _ = 48 * Real.pi / (K : ℝ) := by ring
        _ < ε / 4 := hK_big
    dsimp only [δ]
    linarith
  · intro θ z hz
    exact exists_chiral_singular_approx hR1 hBpos hL1
      (fun φ => herg L hL_ge φ) θ hz

end FlatTopWeightedTent

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
