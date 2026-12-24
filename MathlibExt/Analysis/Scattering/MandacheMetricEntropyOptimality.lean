/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Abstract Mandache (2001) Metric-Entropy & Pigeonhole Optimality Framework

This module formalizes the abstract metric-entropy / pigeonhole optimality engine of
N. Mandache (*Exponential instability in an inverse problem for the Schrödinger equation*,
Inverse Problems **17** (2001), 1435–1445) for **arbitrary (possibly nonlinear)** forward maps
`F : E → Y` between metric spaces.

Unlike linearized two-point constructions (which rely on `F(η) - F(0) = F(η)` vanishing
exponentially for a single high-frequency wave), metric-entropy optimality applies directly to
nonlinear physical forward operators such as the 3D and 2D Lippmann–Schwinger far-field maps
(both full-aperture and limited-aperture).

## Main Results

1. **Pigeonhole Packing-vs-Partition Engine (`Section 1`):**
   - `HasDiamPartition F K δ N`: `K` admits a partition into at most `N` pieces whose `F`-images
     each have diameter at most `δ`.
   - `hasDiamPartition_of_lipschitz_comp`: transfers any `δ`-partition along a `C`-Lipschitz
     observation restriction (e.g., full sphere → open cap/arc with `C = 1`).
   - `exists_ne_dist_le_of_partition_lt`: if `S ⊆ K` is finite with `N < S.card`, there exist
     distinct `x₁, x₂ ∈ S` with `dist (F x₁) (F x₂) ≤ δ`, yielding the algorithm-independent
     Le Cam minimax lower bound `dist x₁ x₂ / 2 ≤ max (dist (ℛ (F x₁)) x₁) (dist (ℛ (F x₁)) x₂)`
     for every reconstruction map `ℛ : Y → E`.
2. **Constructive Varshamov–Gilbert Binary Hypercube Packing (`Section 2`):**
   - `hammingBall_card`: exact Hamming ball cardinality `∑ r ∈ range (t + 1), K.choose r`.
   - `binomial_partial_sum_le_pow`: `3 ^ K * ∑ r ∈ range (t + 1), K.choose r ≤ 3 ^ t * 4 ^ K`.
   - `exists_varshamov_gilbert_code`: for every `K : ℕ`, a binary code `C ⊆ (Fin K → Bool)`
     with `2 ^ (K / 4) ≤ C.card` and pairwise Hamming distance `> K / 8`.
   - `exists_orthogonal_packet_packing`: turns any `K` packets satisfying an `ℓ²` Hamming lower
     bound into a `2 ^ (K / 4)`-element packing with separation `> a * √(K / 8)`.
3. **Explicit Finite Partitions for `ℝ`, `ℂ`, and Weighted Basis Spaces (`Section 3`):**
   - `exists_real_interval_partition`, `exists_complex_ball_partition`, and
     `exists_weighted_coeff_partition`: explicit finite partitions controlled by basis coefficients
     `Φ : Y → ι → ℂ`, without requiring a right inverse from coefficients back into `Y`.
4. **Exponential Basis Decay → Polynomial-Logarithmic Covering Entropy (`Section 4`):**
   - `exists_exp_decay_partition`: turns polynomial mode growth `|I L| ≤ A (L + 1)^r` and
     exponential tail decay `C₀ exp(-c₀ L)` into an explicit closed-form partition cardinality
     `≤ exp(C_cov * (log (2 C₀ e / δ))^(r + 1))` for all `0 < δ ≤ C₀`.
5. **Mandache Metric-Entropy Logarithmic Lower Bound & No-Hölder Impossibility (`Section 5`):**
   - `mandache_entropy_log_minimax_lower_bound`: pairs any `exp(c₁ n^p)` packing at separation
     `c₂ n^{-α}` with any `exp(C₃ (log (C₄ / δ))^q)` covering bound to produce explicit `δ₀ > 0`
     and `c_out > 0` such that for every `0 < δ ≤ δ₀`, two elements `x₁, x₂ ∈ K` satisfy
     `dist (F x₁) (F x₂) ≤ δ`, `c_out * (log (C₄ / δ))^{-(α q / p)} ≤ dist x₁ x₂`, and every
     reconstruction map `ℛ : Y → E` incurs error at least `(c_out / 2) (log (C₄ / δ))^{-(α q / p)}`.
   - `mandache_entropy_rules_out_conditional_holder` and
     `mandache_entropy_rules_out_every_holder_rate`: total impossibility of every Hölder stability
     exponent `γ > 0` (both conditional stability and every reconstruction algorithm `ℛ : Y → E`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality

open Finset Metric Set

/-! ### Section 1: Pigeonhole packing-vs-partition minimax engine -/

section PigeonholeEngine

variable {E Y : Type*}

/-- A set `K ⊆ E` has an `N`-piece `δ`-diameter partition under `F : E → Y` if there is a map
`κ : K → Fin N` such that any two points of `K` in the same fiber have `F`-images within `δ`. -/
def HasDiamPartition [PseudoMetricSpace Y] (F : E → Y) (K : Set E) (δ : ℝ) (N : ℕ) : Prop :=
  ∃ κ : K → Fin N, ∀ x₁ x₂ : K, κ x₁ = κ x₂ → dist (F x₁.1) (F x₂.1) ≤ δ

/-- Monotonicity of `HasDiamPartition` in the number of pieces `N`. -/
theorem hasDiamPartition_mono_card [PseudoMetricSpace Y] {F : E → Y} {K : Set E} {δ : ℝ} {N N' : ℕ}
    (h : HasDiamPartition F K δ N) (hle : N ≤ N') : HasDiamPartition F K δ N' := by
  obtain ⟨κ, hκ⟩ := h
  refine ⟨fun x => Fin.castLE hle (κ x), fun x₁ x₂ heq => hκ x₁ x₂ ?_⟩
  exact Fin.ext (by simpa using congrArg Fin.val heq)

/-- Monotonicity of `HasDiamPartition` in the diameter bound `δ`. -/
theorem hasDiamPartition_mono_diam [PseudoMetricSpace Y] {F : E → Y} {K : Set E} {δ δ' : ℝ} {N : ℕ}
    (h : HasDiamPartition F K δ N) (hle : δ ≤ δ') : HasDiamPartition F K δ' N := by
  obtain ⟨κ, hκ⟩ := h
  exact ⟨κ, fun x₁ x₂ heq => (hκ x₁ x₂ heq).trans hle⟩

/-- Monotonicity of `HasDiamPartition` under shrinking the parameter class `K`. -/
theorem hasDiamPartition_mono_set [PseudoMetricSpace Y] {F : E → Y} {K K' : Set E} {δ : ℝ} {N : ℕ}
    (h : HasDiamPartition F K δ N) (hsub : K' ⊆ K) : HasDiamPartition F K' δ N := by
  obtain ⟨κ, hκ⟩ := h
  exact ⟨fun x => κ ⟨x.1, hsub x.2⟩, fun x₁ x₂ heq => hκ ⟨x₁.1, hsub x₁.2⟩ ⟨x₂.1, hsub x₂.2⟩ heq⟩

/-- A `δ/2`-ball cover of `F(K)` by `N` centers yields a `δ`-diameter partition of `K`. -/
theorem hasDiamPartition_of_ball_cover [PseudoMetricSpace Y] {F : E → Y} {K : Set E} {δ : ℝ}
    {N : ℕ} (c : Fin N → Y) (hcov : ∀ x ∈ K, ∃ j : Fin N, dist (F x) (c j) ≤ δ / 2) :
    HasDiamPartition F K δ N := by
  refine ⟨fun x => (hcov x.1 x.2).choose, fun x₁ x₂ heq => ?_⟩
  dsimp only at heq
  have h1 := (hcov x₁.1 x₁.2).choose_spec
  have h2 := (hcov x₂.1 x₂.2).choose_spec
  rw [heq] at h1
  calc dist (F x₁.1) (F x₂.1) ≤ dist (F x₁.1) (c (hcov x₂.1 x₂.2).choose) +
        dist (F x₂.1) (c (hcov x₂.1 x₂.2).choose) := dist_triangle_right _ _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add h1 h2
    _ = δ := add_halves δ

/-- **Observation contraction / restriction transfer:** if `G` is `C`-Lipschitz relative to `F` on
`K` (e.g., restricting full-sphere far fields to open caps or arcs with `C = 1`), any
`δ`-partition for `F` is immediately a `(C * δ)`-partition for `G` of the same cardinality. -/
theorem hasDiamPartition_of_dist_le [PseudoMetricSpace Y] {Z : Type*} [PseudoMetricSpace Z]
    {F : E → Y} {G : E → Z} {K : Set E} {δ C : ℝ} {N : ℕ}
    (hC : 0 ≤ C) (h : HasDiamPartition F K δ N)
    (hlip : ∀ x₁ ∈ K, ∀ x₂ ∈ K, dist (G x₁) (G x₂) ≤ C * dist (F x₁) (F x₂)) :
    HasDiamPartition G K (C * δ) N := by
  obtain ⟨κ, hκ⟩ := h
  exact ⟨κ, fun x₁ x₂ heq =>
    (hlip x₁.1 x₁.2 x₂.1 x₂.2).trans (mul_le_mul_of_nonneg_left (hκ x₁ x₂ heq) hC)⟩

/-- **Abstract Le Cam Two-Point Minimax Bound (Metric Space Version):**
For any forward map `F : E → Y`, any two parameters `x₁, x₂ : E`, and ANY reconstruction map
`ℛ : Y → E`, the worst-case error on `{x₁, x₂}` from `F x₁` is at least `dist x₁ x₂ / 2`. -/
theorem leCam_two_point_dist_lower_bound [PseudoMetricSpace E] (F : E → Y) (x₁ x₂ : E) (ℛ : Y → E) :
    dist x₁ x₂ / 2 ≤ max (dist (ℛ (F x₁)) x₁) (dist (ℛ (F x₁)) x₂) := by
  have htri : dist x₁ x₂ ≤ dist (ℛ (F x₁)) x₁ + dist (ℛ (F x₁)) x₂ := by
    rw [dist_comm (ℛ (F x₁)) x₁]
    exact dist_triangle x₁ (ℛ (F x₁)) x₂
  have hm1 : dist (ℛ (F x₁)) x₁ ≤ max (dist (ℛ (F x₁)) x₁) (dist (ℛ (F x₁)) x₂) := le_max_left _ _
  have hm2 : dist (ℛ (F x₁)) x₂ ≤ max (dist (ℛ (F x₁)) x₁) (dist (ℛ (F x₁)) x₂) := le_max_right _ _
  linarith

/-- **Pigeonhole Packing-vs-Partition Theorem:**
If `S ⊆ K` is finite with `N < S.card` and `K` has an `N`-piece `δ`-diameter partition under `F`,
there exist distinct `x₁, x₂ ∈ S` with `dist (F x₁) (F x₂) ≤ δ`. -/
theorem exists_ne_dist_le_of_partition_lt [PseudoMetricSpace Y] {F : E → Y} {K : Set E}
    {S : Finset E} {δ : ℝ} {N : ℕ} (hSK : (S : Set E) ⊆ K) (hpart : HasDiamPartition F K δ N)
    (hlt : N < S.card) :
    ∃ x₁ ∈ S, ∃ x₂ ∈ S, x₁ ≠ x₂ ∧ dist (F x₁) (F x₂) ≤ δ := by
  obtain ⟨κ, hκ⟩ := hpart
  have hcard : (Finset.univ : Finset (Fin N)).card < S.attach.card := by simpa using hlt
  obtain ⟨x₁, _, x₂, _, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (f := fun x : {x // x ∈ S} => κ ⟨x.1, hSK x.2⟩) (fun _ _ => Finset.mem_univ _)
  have hne' : x₁.1 ≠ x₂.1 := fun h => hne (Subtype.ext h)
  exact ⟨x₁.1, x₁.2, x₂.1, x₂.2, hne', hκ ⟨x₁.1, hSK x₁.2⟩ ⟨x₂.1, hSK x₂.2⟩ heq⟩

/-- **Pigeonhole Minimax Lower Bound:**
Under the hypotheses of `exists_ne_dist_le_of_partition_lt`, if `S` is `ε`-separated then there
exist `x₁, x₂ ∈ S` with `ε ≤ dist x₁ x₂`, `dist (F x₁) (F x₂) ≤ δ`, and for EVERY reconstruction
map `ℛ : Y → E`, `ε / 2 ≤ max (dist (ℛ (F x₁)) x₁) (dist (ℛ (F x₁)) x₂)`. -/
theorem minimax_lower_bound_of_partition_lt [PseudoMetricSpace E] [PseudoMetricSpace Y]
    {F : E → Y} {K : Set E} {S : Finset E}
    {ε δ : ℝ} {N : ℕ} (hSK : (S : Set E) ⊆ K)
    (hsep : ∀ x₁ ∈ S, ∀ x₂ ∈ S, x₁ ≠ x₂ → ε ≤ dist x₁ x₂)
    (hpart : HasDiamPartition F K δ N) (hlt : N < S.card) :
    ∃ x₁ ∈ S, ∃ x₂ ∈ S, x₁ ≠ x₂ ∧ ε ≤ dist x₁ x₂ ∧ dist (F x₁) (F x₂) ≤ δ ∧
      ∀ ℛ : Y → E, ε / 2 ≤ max (dist (ℛ (F x₁)) x₁) (dist (ℛ (F x₁)) x₂) := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hne, hF⟩ := exists_ne_dist_le_of_partition_lt hSK hpart hlt
  have hε : ε ≤ dist x₁ x₂ := hsep x₁ hx₁ x₂ hx₂ hne
  refine ⟨x₁, hx₁, x₂, hx₂, hne, hε, hF, fun ℛ => ?_⟩
  exact (div_le_div_of_nonneg_right hε (by norm_num : (0 : ℝ) ≤ 2)).trans
    (leCam_two_point_dist_lower_bound F x₁ x₂ ℛ)

end PigeonholeEngine

/-! ### Section 2: Constructive Varshamov–Gilbert binary hypercube packing -/

section VarshamovGilbert

/-- Hamming distance between two binary strings of length `K`. -/
def hammingDist {K : ℕ} (x y : Fin K → Bool) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ y i).card

theorem hammingDist_self {K : ℕ} (x : Fin K → Bool) : hammingDist x x = 0 := by
  simp [hammingDist]

theorem hammingDist_comm {K : ℕ} (x y : Fin K → Bool) : hammingDist x y = hammingDist y x := by
  unfold hammingDist
  congr 1; ext i; simp [ne_comm]

theorem hammingDist_eq_zero_iff {K : ℕ} {x y : Fin K → Bool} :
    hammingDist x y = 0 ↔ x = y := by
  simp [hammingDist, Finset.filter_eq_empty_iff, funext_iff]

/-- The closed Hamming ball of radius `t` centered at `x : Fin K → Bool`. -/
def hammingBall {K : ℕ} (x : Fin K → Bool) (t : ℕ) : Finset (Fin K → Bool) :=
  Finset.univ.filter fun y => hammingDist x y ≤ t

/-- Exact cardinality of the closed Hamming ball of radius `t` in `{0, 1}^K`. -/
theorem hammingBall_card {K : ℕ} (x : Fin K → Bool) (t : ℕ) :
    (hammingBall x t).card = ∑ r ∈ Finset.range (t + 1), K.choose r := by
  have hbij : (hammingBall x t).card =
      ((Finset.univ : Finset (Finset (Fin K))).filter fun s => s.card ≤ t).card := by
    refine Finset.card_bij (fun y _ => Finset.univ.filter fun i => x i ≠ y i) ?_ ?_ ?_
    · intro y hy
      simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact hy
    · intro y₁ _ y₂ _ h
      funext i
      have hi : (x i ≠ y₁ i) ↔ (x i ≠ y₂ i) := by
        have := Finset.ext_iff.mp h i
        simpa using this
      cases hxi : x i <;> cases hy1 : y₁ i <;> cases hy2 : y₂ i <;> simp_all
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine ⟨fun i => if i ∈ s then !(x i) else x i, ?_, ?_⟩
      · rw [hammingBall, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold hammingDist
        have heq : (Finset.univ.filter fun i => x i ≠ if i ∈ s then !x i else x i) = s := by
          ext i; by_cases hi : i ∈ s <;> simp [hi]
        rw [heq]; exact hs
      · ext i; by_cases hi : i ∈ s <;> simp [hi]
  rw [hbij]
  have hbiUnion : ((Finset.univ : Finset (Finset (Fin K))).filter fun s => s.card ≤ t) =
      (Finset.range (t + 1)).biUnion (fun r => Finset.powersetCard r (Finset.univ : Finset (Fin K)))
      := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, true_and, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨s.card, h, rfl⟩, fun ⟨r, hr, hsr⟩ => hsr ▸ hr⟩
  rw [hbiUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.card_powersetCard, Finset.card_fin]
  · intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun s hs₁ hs₂ => hne ?_
    rw [Finset.mem_powersetCard] at hs₁ hs₂
    exact hs₁.2.symm.trans hs₂.2

/-- Elementary Chernoff-type upper bound on the partial binomial sum at `x = 1/3`:
`3^K * ∑_{r=0}^t C(K, r) ≤ 3^t * 4^K`. -/
theorem binomial_partial_sum_le_pow (K t : ℕ) :
    3 ^ K * ∑ r ∈ Finset.range (t + 1), K.choose r ≤ 3 ^ t * 4 ^ K := by
  have hterm : ∀ r ∈ Finset.range (t + 1),
      3 ^ K * K.choose r ≤ 3 ^ t * (3 ^ (K - r) * K.choose r) := by
    intro r hr
    rw [Finset.mem_range, Nat.lt_succ_iff] at hr
    by_cases hrK : r ≤ K
    · have hpow : 3 ^ K ≤ 3 ^ t * 3 ^ (K - r) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      calc 3 ^ K * K.choose r ≤ (3 ^ t * 3 ^ (K - r)) * K.choose r :=
            Nat.mul_le_mul_right _ hpow
        _ = 3 ^ t * (3 ^ (K - r) * K.choose r) := by ring
    · have hzero : K.choose r = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hrK)
      simp [hzero]
  calc 3 ^ K * ∑ r ∈ Finset.range (t + 1), K.choose r
      = ∑ r ∈ Finset.range (t + 1), 3 ^ K * K.choose r := Finset.mul_sum _ _ _
    _ ≤ ∑ r ∈ Finset.range (t + 1), 3 ^ t * (3 ^ (K - r) * K.choose r) :=
        Finset.sum_le_sum hterm
    _ = 3 ^ t * ∑ r ∈ Finset.range (t + 1), 3 ^ (K - r) * K.choose r := by
        rw [← Finset.mul_sum]
    _ ≤ 3 ^ t * ∑ r ∈ Finset.range (K + 1), 3 ^ (K - r) * K.choose r := by
        refine Nat.mul_le_mul_left _ ?_
        by_cases htK : t ≤ K
        · exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ htK))
        · have hsub : Finset.range (K + 1) ⊆ Finset.range (t + 1) :=
            Finset.range_mono (by omega)
          have heq : ∑ r ∈ Finset.range (t + 1), 3 ^ (K - r) * K.choose r =
              ∑ r ∈ Finset.range (K + 1), 3 ^ (K - r) * K.choose r := by
            refine (Finset.sum_subset hsub ?_).symm
            intro r _ hr
            rw [Finset.mem_range, not_lt] at hr
            simp [Nat.choose_eq_zero_of_lt (by omega : K < r)]
          exact le_of_eq heq
    _ = 3 ^ t * 4 ^ K := by
        congr 1
        have hbin := add_pow (1 : ℕ) 3 K
        simpa [one_pow, one_mul, mul_comm, mul_left_comm, mul_assoc] using hbin.symm

/-- Key integer inequality `2^(K/4) * ∑_{r ≤ K/8} C(K, r) ≤ 2^K`
(from `2^10 = 1024 ≤ 2187 = 3^7`). -/
theorem two_pow_quarter_mul_ball_le (K : ℕ) :
    2 ^ (K / 4) * ∑ r ∈ Finset.range (K / 8 + 1), K.choose r ≤ 2 ^ K := by
  have h3pos : 0 < 3 ^ K := by positivity
  refine Nat.le_of_mul_le_mul_left ?_ h3pos
  have h1 : 3 ^ K * (2 ^ (K / 4) * ∑ r ∈ Finset.range (K / 8 + 1), K.choose r) ≤
      2 ^ (K / 4) * (3 ^ (K / 8) * 4 ^ K) := by
    calc 3 ^ K * (2 ^ (K / 4) * ∑ r ∈ Finset.range (K / 8 + 1), K.choose r)
        = 2 ^ (K / 4) * (3 ^ K * ∑ r ∈ Finset.range (K / 8 + 1), K.choose r) := by ring
      _ ≤ 2 ^ (K / 4) * (3 ^ (K / 8) * 4 ^ K) :=
          Nat.mul_le_mul_left _ (binomial_partial_sum_le_pow K (K / 8))
  have h2 : 2 ^ (K / 4) * (3 ^ (K / 8) * 4 ^ K) ≤ 3 ^ K * 2 ^ K := by
    refine (Nat.pow_le_pow_iff_left (by norm_num : 8 ≠ 0)).mp ?_
    have h4 : 4 ^ K = 2 ^ (2 * K) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    have hq4 : 8 * (K / 4) ≤ 2 * K := by omega
    have hq8 : 8 * (K / 8) ≤ K := by omega
    calc (2 ^ (K / 4) * (3 ^ (K / 8) * 4 ^ K)) ^ 8
        = 2 ^ (8 * (K / 4)) * 3 ^ (8 * (K / 8)) * 2 ^ (16 * K) := by
          rw [h4, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
          ring_nf
      _ ≤ 2 ^ (2 * K) * 3 ^ K * 2 ^ (16 * K) := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul ?_ ?_)
          · exact Nat.pow_le_pow_right (by norm_num) hq4
          · exact Nat.pow_le_pow_right (by norm_num) hq8
      _ = 2 ^ (8 * K) * (2 ^ 10) ^ K * 3 ^ K := by
          rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ (8 * K) * (3 ^ 7) ^ K * 3 ^ K := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)
          exact Nat.pow_le_pow_left (by norm_num : 2 ^ 10 ≤ 3 ^ 7) K
      _ = (3 ^ K * 2 ^ K) ^ 8 := by
          rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul]; ring_nf
  exact h1.trans h2

/-- **Constructive Varshamov–Gilbert Code Theorem:**
For every length `K : ℕ`, there exists a subset `C ⊆ (Fin K → Bool)` of size at least `2^(K / 4)`
such that every pair of distinct codewords has Hamming distance strictly greater than `K / 8`
(in particular, strictly greater than `(K : ℝ) / 8`). -/
theorem exists_varshamov_gilbert_code (K : ℕ) :
    ∃ C : Finset (Fin K → Bool), 2 ^ (K / 4) ≤ C.card ∧
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → K / 8 < hammingDist x y := by
  let codes : Finset (Finset (Fin K → Bool)) :=
    (Finset.univ : Finset (Fin K → Bool)).powerset.filter
      (fun C => ∀ x ∈ C, ∀ y ∈ C, x ≠ y → K / 8 < hammingDist x y)
  have hne : codes.Nonempty := ⟨∅, by simp [codes]⟩
  obtain ⟨C, hCmem, hCmax⟩ := Finset.exists_max_image codes Finset.card hne
  have hCsep : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → K / 8 < hammingDist x y :=
    (Finset.mem_filter.mp hCmem).2
  refine ⟨C, ?_, hCsep⟩
  have hcov :
      (Finset.univ : Finset (Fin K → Bool)) ⊆ C.biUnion (fun x => hammingBall x (K / 8)) := by
    intro z _
    by_contra hnot
    rw [Finset.mem_biUnion] at hnot
    push Not at hnot
    have hsep' : ∀ x ∈ insert z C, ∀ y ∈ insert z C, x ≠ y → K / 8 < hammingDist x y := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hxC <;>
        rcases Finset.mem_insert.mp hy with rfl | hyC
      · exact absurd rfl hxy
      · have hz := hnot y hyC
        simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hz
        rwa [hammingDist_comm]
      · have hz := hnot x hxC
        simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hz
        exact hz
      · exact hCsep x hxC y hyC hxy
    have hmem' : insert z C ∈ codes :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hsep'⟩
    have hznot : z ∉ C := by
      intro hzC
      have hz := hnot z hzC
      simp [hammingBall, hammingDist_self] at hz
    have hle := hCmax (insert z C) hmem'
    rw [Finset.card_insert_of_notMem hznot] at hle
    omega
  have hcard_le : 2 ^ K ≤ C.card * ∑ r ∈ Finset.range (K / 8 + 1), K.choose r := by
    calc 2 ^ K = (Finset.univ : Finset (Fin K → Bool)).card := by
          simp [Fintype.card_pi, Fintype.card_bool]
      _ ≤ (C.biUnion (fun x => hammingBall x (K / 8))).card := Finset.card_le_card hcov
      _ ≤ ∑ x ∈ C, (hammingBall x (K / 8)).card := Finset.card_biUnion_le
      _ = ∑ _x ∈ C, ∑ r ∈ Finset.range (K / 8 + 1), K.choose r :=
          Finset.sum_congr rfl fun x _ => hammingBall_card x (K / 8)
      _ = C.card * ∑ r ∈ Finset.range (K / 8 + 1), K.choose r := by
          rw [Finset.sum_const, smul_eq_mul]
  have hball_pos : 0 < ∑ r ∈ Finset.range (K / 8 + 1), K.choose r := by
    have h0 : 0 ∈ Finset.range (K / 8 + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    calc 0 < K.choose 0 := by simp
      _ ≤ ∑ r ∈ Finset.range (K / 8 + 1), K.choose r :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
  exact Nat.le_of_mul_le_mul_right ((two_pow_quarter_mul_ball_le K).trans hcard_le) hball_pos

/-- **Orthogonal / Disjoint-Packet Packing Lemma:**
Given `K` packets assembled by `pkt : (Fin K → Bool) → E` satisfying an `ℓ²` Hamming lower bound
`a² * hammingDist σ σ' ≤ dist (pkt σ) (pkt σ') ^ 2` with `a > 0`, there exists a finite set
`S ⊆ Set.range pkt` with `2^(K / 4) ≤ S.card` and pairwise distance at least `a * √(K / 8)`. -/
theorem exists_orthogonal_packet_packing {E : Type*} [MetricSpace E]
    (K : ℕ) (pkt : (Fin K → Bool) → E) {a : ℝ} (ha : 0 < a)
    (hdist : ∀ σ σ' : Fin K → Bool, a ^ 2 * (hammingDist σ σ' : ℝ) ≤ dist (pkt σ) (pkt σ') ^ 2) :
    ∃ S : Finset E, (S : Set E) ⊆ Set.range pkt ∧ 2 ^ (K / 4) ≤ S.card ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → a * Real.sqrt ((K : ℝ) / 8) ≤ dist x y := by
  classical
  obtain ⟨C, hCcard, hCsep⟩ := exists_varshamov_gilbert_code K
  have hinj : Set.InjOn pkt C := by
    intro σ hσ σ' hσ' heq
    by_contra hne
    have hgt := hCsep σ hσ σ' hσ' hne
    have hsq := hdist σ σ'
    rw [heq, dist_self, zero_pow (by norm_num : 2 ≠ 0)] at hsq
    have hpos : 0 < a ^ 2 * (hammingDist σ σ' : ℝ) := by
      refine mul_pos (sq_pos_of_pos ha) ?_
      exact_mod_cast (Nat.zero_le (K / 8)).trans_lt hgt
    linarith
  refine ⟨C.image pkt, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact ⟨σ, rfl⟩
  · rwa [Finset.card_image_of_injOn hinj]
  · intro x hx y hy hne
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨σ', hσ', rfl⟩ := Finset.mem_image.mp hy
    have hσne : σ ≠ σ' := fun h => hne (congrArg pkt h)
    have hgt : K / 8 < hammingDist σ σ' := hCsep σ hσ σ' hσ' hσne
    have hK8 : (K : ℝ) / 8 ≤ (hammingDist σ σ' : ℝ) := by
      have hnat : K < 8 * hammingDist σ σ' := by omega
      have hreal : (K : ℝ) < 8 * (hammingDist σ σ' : ℝ) := by exact_mod_cast hnat
      linarith
    have hsq : (a * Real.sqrt ((K : ℝ) / 8)) ^ 2 ≤ dist (pkt σ) (pkt σ') ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact (mul_le_mul_of_nonneg_left hK8 (sq_nonneg a)).trans (hdist σ σ')
    nlinarith [dist_nonneg (x := pkt σ) (y := pkt σ'),
      mul_nonneg ha.le (Real.sqrt_nonneg ((K : ℝ) / 8))]

end VarshamovGilbert

/-! ### Section 3: Explicit finite partitions for `ℝ`, `ℂ`, and weighted basis spaces -/

section ExplicitPartitions

/-- Explicit partition of `[-R, R] ⊆ ℝ` into `max 1 ⌈2 * R / δ⌉₊` pieces of diameter `≤ δ`. -/
theorem exists_real_interval_partition {R δ : ℝ} (_hR : 0 ≤ R) (hδ : 0 < δ) :
    HasDiamPartition (id : ℝ → ℝ) (Set.Icc (-R) R) δ (max 1 ⌈2 * R / δ⌉₊) := by
  set N := max 1 ⌈2 * R / δ⌉₊
  have hNpos : 0 < N := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hRle : 2 * R / δ ≤ (N : ℝ) :=
    (Nat.le_ceil (2 * R / δ)).trans (by exact_mod_cast le_max_right 1 ⌈2 * R / δ⌉₊)
  refine ⟨fun x => ⟨min (N - 1) ⌊(x.1 + R) / δ⌋₊, by omega⟩, ?_⟩
  intro x₁ x₂ heq
  have hx₁ := x₁.2
  have hx₂ := x₂.2
  have hval : min (N - 1) ⌊(x₁.1 + R) / δ⌋₊ = min (N - 1) ⌊(x₂.1 + R) / δ⌋₊ :=
    congrArg Fin.val heq
  have hu1_0 : 0 ≤ (x₁.1 + R) / δ := div_nonneg (by linarith [hx₁.1]) hδ.le
  have hu2_0 : 0 ≤ (x₂.1 + R) / δ := div_nonneg (by linarith [hx₂.1]) hδ.le
  have hu1_N : (x₁.1 + R) / δ ≤ (N : ℝ) :=
    (div_le_div_of_nonneg_right (by linarith [hx₁.2]) hδ.le).trans hRle
  have hu2_N : (x₂.1 + R) / δ ≤ (N : ℝ) :=
    (div_le_div_of_nonneg_right (by linarith [hx₂.2]) hδ.le).trans hRle
  have hdiff : |(x₁.1 + R) / δ - (x₂.1 + R) / δ| ≤ 1 := by
    by_cases h1 : ⌊(x₁.1 + R) / δ⌋₊ < N - 1
    · have hmin1 : min (N - 1) ⌊(x₁.1 + R) / δ⌋₊ = ⌊(x₁.1 + R) / δ⌋₊ := min_eq_right h1.le
      rw [hmin1] at hval
      have h2 : ⌊(x₂.1 + R) / δ⌋₊ < N - 1 := by omega
      have hmin2 : min (N - 1) ⌊(x₂.1 + R) / δ⌋₊ = ⌊(x₂.1 + R) / δ⌋₊ := min_eq_right h2.le
      rw [hmin2] at hval
      have hl1 := Nat.floor_le hu1_0
      have hr1 := Nat.lt_floor_add_one ((x₁.1 + R) / δ)
      have hl2 := Nat.floor_le hu2_0
      have hr2 := Nat.lt_floor_add_one ((x₂.1 + R) / δ)
      rw [← hval] at hl2 hr2
      rw [abs_le]; constructor <;> linarith
    · have hmin1 : min (N - 1) ⌊(x₁.1 + R) / δ⌋₊ = N - 1 := min_eq_left (Nat.le_of_not_lt h1)
      rw [hmin1] at hval
      have h2 : N - 1 ≤ ⌊(x₂.1 + R) / δ⌋₊ := by omega
      have hN1_eq : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub hNpos, Nat.cast_one]
      have hl1 : (N : ℝ) - 1 ≤ (x₁.1 + R) / δ := by
        rw [← hN1_eq]
        exact (Nat.cast_le.mpr (Nat.le_of_not_lt h1)).trans (Nat.floor_le hu1_0)
      have hl2 : (N : ℝ) - 1 ≤ (x₂.1 + R) / δ := by
        rw [← hN1_eq]
        exact (Nat.cast_le.mpr h2).trans (Nat.floor_le hu2_0)
      rw [abs_le]; constructor <;> linarith
  have hsub : (x₁.1 + R) / δ - (x₂.1 + R) / δ = (x₁.1 - x₂.1) / δ := by ring
  rw [hsub, abs_div, abs_of_pos hδ, div_le_one hδ] at hdiff
  simpa [Real.dist_eq] using hdiff

/-- Explicit partition of the closed complex disc `{z : ℂ | ‖z‖ ≤ R}` into
`(max 1 ⌈4 * R / δ⌉₊)^2` pieces of diameter `≤ δ`. -/
theorem exists_complex_ball_partition {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    HasDiamPartition (id : ℂ → ℂ) {z : ℂ | ‖z‖ ≤ R} δ ((max 1 ⌈4 * R / δ⌉₊) ^ 2) := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have h4 : 2 * R / (δ / 2) = 4 * R / δ := by ring
  set N := max 1 ⌈4 * R / δ⌉₊
  have hpart := exists_real_interval_partition hR hδ2
  rw [h4] at hpart
  obtain ⟨κr, hκr⟩ := hpart
  let e : Fin N × Fin N ≃ Fin (N ^ 2) :=
    (finProdFinEquiv (m := N) (n := N)).trans (finCongr (sq N).symm)
  refine ⟨fun z => e (κr ⟨z.1.re, abs_le.mp ((Complex.abs_re_le_norm z.1).trans z.2)⟩,
    κr ⟨z.1.im, abs_le.mp ((Complex.abs_im_le_norm z.1).trans z.2)⟩), ?_⟩
  intro z₁ z₂ heq
  have hp := e.injective heq
  have hre_eq := congrArg Prod.fst hp
  have him_eq := congrArg Prod.snd hp
  dsimp only at hre_eq him_eq
  have hre : |z₁.1.re - z₂.1.re| ≤ δ / 2 := by
    simpa [Real.dist_eq] using hκr _ _ hre_eq
  have him : |z₁.1.im - z₂.1.im| ≤ δ / 2 := by
    simpa [Real.dist_eq] using hκr _ _ him_eq
  rw [id, id, Complex.dist_eq]
  calc ‖z₁.1 - z₂.1‖
      ≤ |(z₁.1 - z₂.1).re| + |(z₁.1 - z₂.1).im| := Complex.norm_le_abs_re_add_abs_im (z₁.1 - z₂.1)
    _ = |z₁.1.re - z₂.1.re| + |z₁.1.im - z₂.1.im| := by simp
    _ ≤ δ / 2 + δ / 2 := add_le_add hre him
    _ = δ := add_halves δ

/-- **Weighted Basis-Coefficient Partition Theorem:**
If `dist (F x₁) (F x₂)` on `K` is controlled by a finite set `I` of complex basis coefficients
`Φ (F x) i` (`‖Φ (F x) i‖ ≤ R`) with weight `w > 0` and tail `τ ≥ 0`, then for every `δ > 0`,
`K` has a `(δ + τ)`-diameter partition under `F` into at most
`(max 1 ⌈4 * I.card * w * R / δ⌉₊) ^ (2 * I.card)` pieces. -/
theorem exists_weighted_coeff_partition {E Y ι : Type*} [PseudoMetricSpace Y]
    (F : E → Y) (K : Set E) (Φ : Y → ι → ℂ) (I : Finset ι)
    {R w τ δ : ℝ} (hR : 0 ≤ R) (hw : 0 < w) (hδ : 0 < δ)
    (hbound : ∀ x ∈ K, ∀ i ∈ I, ‖Φ (F x) i‖ ≤ R)
    (htrunc : ∀ x₁ ∈ K, ∀ x₂ ∈ K,
      dist (F x₁) (F x₂) ≤ w * ∑ i ∈ I, ‖Φ (F x₁) i - Φ (F x₂) i‖ + τ) :
    HasDiamPartition F K (δ + τ) ((max 1 ⌈4 * (I.card : ℝ) * w * R / δ⌉₊) ^ (2 * I.card)) := by
  classical
  by_cases hI : I.card = 0
  · have hIempty : I = ∅ := Finset.card_eq_zero.mp hI
    rw [hI, mul_zero, pow_zero]
    refine ⟨fun _ => ⟨0, Nat.one_pos⟩, fun x₁ x₂ _ => ?_⟩
    have h := htrunc x₁.1 x₁.2 x₂.1 x₂.2
    rw [hIempty, Finset.sum_empty, mul_zero, zero_add] at h
    linarith
  · have hIpos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hI)
    set δc := δ / ((I.card : ℝ) * w)
    have hδc : 0 < δc := div_pos hδ (mul_pos hIpos hw)
    have h4 : 4 * R / δc = 4 * (I.card : ℝ) * w * R / δ := by
      dsimp only [δc]; field_simp [hIpos.ne', hw.ne', hδ.ne']
    set M := max 1 ⌈4 * (I.card : ℝ) * w * R / δ⌉₊
    have hpartc := exists_complex_ball_partition hR hδc
    rw [h4] at hpartc
    obtain ⟨κc, hκc⟩ := hpartc
    have hcard_pi : Fintype.card (I → Fin (M ^ 2)) = M ^ (2 * I.card) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ← pow_mul]
    let e : (I → Fin (M ^ 2)) ≃ Fin (M ^ (2 * I.card)) :=
      (Fintype.equivFin (I → Fin (M ^ 2))).trans (finCongr hcard_pi)
    refine ⟨fun x => e (fun i => κc ⟨Φ (F x.1) i.1, hbound x.1 x.2 i.1 i.2⟩), ?_⟩
    intro x₁ x₂ heq
    have hfn := e.injective heq
    have hsum : ∑ i ∈ I, ‖Φ (F x₁.1) i - Φ (F x₂.1) i‖ ≤ (I.card : ℝ) * δc := by
      calc ∑ i ∈ I, ‖Φ (F x₁.1) i - Φ (F x₂.1) i‖
          ≤ ∑ _i ∈ I, δc := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_eq := congrFun hfn ⟨i, hi⟩
            dsimp only at hi_eq
            simpa [Complex.dist_eq] using hκc _ _ hi_eq
        _ = (I.card : ℝ) * δc := by rw [Finset.sum_const, nsmul_eq_mul]
    calc dist (F x₁.1) (F x₂.1)
        ≤ w * ∑ i ∈ I, ‖Φ (F x₁.1) i - Φ (F x₂.1) i‖ + τ := htrunc x₁.1 x₁.2 x₂.1 x₂.2
      _ ≤ w * ((I.card : ℝ) * δc) + τ := by
          gcongr
      _ = δ + τ := by
          dsimp only [δc]; field_simp [hIpos.ne', hw.ne']

end ExplicitPartitions

/-! ### Section 4: Exponential basis decay → polynomial-logarithmic covering entropy -/

section ExponentialDecayEntropy

/-- Elementary closed-form covering-entropy prefactor for exponential basis decay. -/
def expDecayCoverConst (A r : ℕ) (B w C₀ c₀ : ℝ) : ℝ :=
  let K₁ : ℝ := 8 * (A : ℝ) * (1 / c₀ + 2) ^ r * w * B + 1
  2 * (A : ℝ) * (1 / c₀ + 2) ^ r * (|Real.log ((K₁ + C₀) / (2 * C₀ * Real.exp 1))| + 1 + (r : ℝ))

theorem expDecayCoverConst_nonneg (A r : ℕ) (B w C₀ : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    0 ≤ expDecayCoverConst A r B w C₀ c₀ := by
  unfold expDecayCoverConst
  dsimp only
  positivity

/-- **Exponential Basis Decay → Polynomial-Logarithmic Partition Entropy:**
Suppose `F : E → Y` on `K` has basis truncations `I L` with polynomial mode growth
`|(I L)| ≤ A (L + 1)^r`, uniform coefficient bound `B ≥ 0`, weight `w > 0`, and exponential tail
`C₀ exp(-c₀ L)`. Then for every `0 < δ ≤ C₀`, `K` admits a `δ`-diameter partition under `F` into
`N` pieces with `N ≤ exp(expDecayCoverConst A r B w C₀ c₀ * (log (2 C₀ e / δ))^(r + 1))`. -/
theorem exists_exp_decay_partition {E Y ι : Type*} [PseudoMetricSpace Y]
    (F : E → Y) (K : Set E) (Φ : Y → ι → ℂ) (I : ℕ → Finset ι)
    {A r : ℕ} {B w C₀ c₀ : ℝ}
    (_hA : 1 ≤ A) (hB : 0 ≤ B) (hw : 0 < w) (hC₀ : 0 < C₀) (hc₀ : 0 < c₀)
    (hcard : ∀ L : ℕ, (I L).card ≤ A * (L + 1) ^ r)
    (hbound : ∀ x ∈ K, ∀ L : ℕ, ∀ i ∈ I L, ‖Φ (F x) i‖ ≤ B)
    (htrunc : ∀ L : ℕ, ∀ x₁ ∈ K, ∀ x₂ ∈ K,
      dist (F x₁) (F x₂) ≤ w * ∑ i ∈ I L, ‖Φ (F x₁) i - Φ (F x₂) i‖ + C₀ * Real.exp (-c₀ * L))
    {δ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ C₀) :
    ∃ N : ℕ, HasDiamPartition F K δ N ∧
      (N : ℝ) ≤ Real.exp (expDecayCoverConst A r B w C₀ c₀ *
        (Real.log (2 * C₀ * Real.exp 1 / δ)) ^ (r + 1)) := by
  set u : ℝ := Real.log (2 * C₀ * Real.exp 1 / δ)
  have he1 : Real.exp 1 ≤ 2 * C₀ * Real.exp 1 / δ := by
    rw [le_div_iff₀ hδ0]
    nlinarith [Real.exp_pos 1]
  have hu1 : 1 ≤ u := by
    have h := Real.log_le_log (Real.exp_pos 1) he1
    rwa [Real.log_exp] at h
  have hu0 : 0 < u := lt_of_lt_of_le one_pos hu1
  have hlog2 : Real.log (2 * C₀ / δ) ≤ u := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff_of_pos_right hδ0]
    have h1e : (1 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    nlinarith
  set L : ℕ := ⌈(1 / c₀) * Real.log (2 * C₀ / δ)⌉₊
  have hL_ge : (1 / c₀) * Real.log (2 * C₀ / δ) ≤ (L : ℝ) := Nat.le_ceil _
  have htail : C₀ * Real.exp (-c₀ * (L : ℝ)) ≤ δ / 2 := by
    have hexp_le : -c₀ * (L : ℝ) ≤ -Real.log (2 * C₀ / δ) := by
      have hmul := mul_le_mul_of_nonneg_left hL_ge hc₀.le
      have hsimp : c₀ * ((1 / c₀) * Real.log (2 * C₀ / δ)) = Real.log (2 * C₀ / δ) := by
        field_simp [hc₀.ne']
      linarith
    calc C₀ * Real.exp (-c₀ * (L : ℝ))
        ≤ C₀ * Real.exp (-Real.log (2 * C₀ / δ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hC₀.le
      _ = C₀ * (2 * C₀ / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = δ / 2 := by field_simp [hC₀.ne', hδ0.ne']
  have hpart_raw := exists_weighted_coeff_partition F K Φ (I L) hB hw (half_pos hδ0)
    (fun x hx i hi => hbound x hx L i hi) (htrunc L)
  have hpart : HasDiamPartition F K δ
      ((max 1 ⌈4 * ((I L).card : ℝ) * w * B / (δ / 2)⌉₊) ^ (2 * (I L).card)) :=
    hasDiamPartition_mono_diam hpart_raw (by linarith)
  refine ⟨(max 1 ⌈4 * ((I L).card : ℝ) * w * B / (δ / 2)⌉₊) ^ (2 * (I L).card), hpart, ?_⟩
  have hL_le : (L : ℝ) + 1 ≤ (1 / c₀ + 2) * u := by
    have hlog2_nn : 0 ≤ (1 / c₀) * Real.log (2 * C₀ / δ) := by
      refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
      rw [one_le_div hδ0]; linarith
    have hceil : (L : ℝ) < (1 / c₀) * Real.log (2 * C₀ / δ) + 1 := Nat.ceil_lt_add_one hlog2_nn
    have hmul : (1 / c₀) * Real.log (2 * C₀ / δ) ≤ (1 / c₀) * u :=
      mul_le_mul_of_nonneg_left hlog2 (by positivity)
    nlinarith
  have hIcard_real : ((I L).card : ℝ) ≤ (A : ℝ) * (1 / c₀ + 2) ^ r * u ^ r := by
    have hc1 : ((I L).card : ℝ) ≤ (A : ℝ) * ((L : ℝ) + 1) ^ r := by
      exact_mod_cast hcard L
    have hpow : ((L : ℝ) + 1) ^ r ≤ ((1 / c₀ + 2) * u) ^ r :=
      pow_le_pow_left₀ (by positivity) hL_le r
    calc ((I L).card : ℝ) ≤ (A : ℝ) * ((L : ℝ) + 1) ^ r := hc1
      _ ≤ (A : ℝ) * ((1 / c₀ + 2) * u) ^ r := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (A : ℝ) * (1 / c₀ + 2) ^ r * u ^ r := by rw [mul_pow]; ring
  set K₁ : ℝ := 8 * (A : ℝ) * (1 / c₀ + 2) ^ r * w * B + 1
  have hK₁_pos : 0 < K₁ := by dsimp only [K₁]; positivity
  set M : ℕ := max 1 ⌈4 * ((I L).card : ℝ) * w * B / (δ / 2)⌉₊
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : 1 ≤ M := le_max_left _ _
    exact_mod_cast Nat.lt_of_lt_of_le Nat.one_pos this
  have hM_le : (M : ℝ) ≤ (K₁ + C₀) * u ^ r / δ := by
    have hur : 1 ≤ u ^ r := one_le_pow₀ hu1
    have h8 : 4 * ((I L).card : ℝ) * w * B / (δ / 2) = 8 * ((I L).card : ℝ) * w * B / δ := by
      ring
    have hterm_le : 8 * ((I L).card : ℝ) * w * B / δ ≤ (K₁ - 1) * u ^ r / δ := by
      have hKsub : K₁ - 1 = 8 * (A : ℝ) * (1 / c₀ + 2) ^ r * w * B := by dsimp only [K₁]; ring
      rw [hKsub]
      rw [div_le_div_iff_of_pos_right hδ0]
      calc 8 * ((I L).card : ℝ) * w * B
          ≤ 8 * ((A : ℝ) * (1 / c₀ + 2) ^ r * u ^ r) * w * B := by gcongr
        _ = 8 * (A : ℝ) * (1 / c₀ + 2) ^ r * w * B * u ^ r := by ring
    have hceil_le : (⌈4 * ((I L).card : ℝ) * w * B / (δ / 2)⌉₊ : ℝ) ≤ (K₁ + C₀) * u ^ r / δ := by
      rw [h8]
      have hlt := Nat.ceil_lt_add_one (show 0 ≤ 8 * ((I L).card : ℝ) * w * B / δ by positivity)
      have h1le : (1 : ℝ) ≤ (1 + C₀) * u ^ r / δ := by
        rw [le_div_iff₀ hδ0]
        nlinarith [hur, hδle]
      linarith [show (K₁ - 1) * u ^ r / δ + (1 + C₀) * u ^ r / δ = (K₁ + C₀) * u ^ r / δ by ring]
    have h1le' : (1 : ℝ) ≤ (K₁ + C₀) * u ^ r / δ := by
      rw [le_div_iff₀ hδ0]; nlinarith [hur, hK₁_pos, hδle]
    dsimp only [M]
    push_cast
    exact max_le h1le' hceil_le
  have hlogM : Real.log (M : ℝ) ≤
      (|Real.log ((K₁ + C₀) / (2 * C₀ * Real.exp 1))| + 1 + (r : ℝ)) * u := by
    have hsplit : (K₁ + C₀) * u ^ r / δ =
        ((K₁ + C₀) / (2 * C₀ * Real.exp 1)) * (2 * C₀ * Real.exp 1 / δ) * u ^ r := by
      field_simp [hC₀.ne', (Real.exp_pos 1).ne', hδ0.ne']
    have h1 : Real.log (M : ℝ) ≤ Real.log ((K₁ + C₀) * u ^ r / δ) :=
      Real.log_le_log hM_pos hM_le
    rw [hsplit, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
    have hlogu : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu0).trans (by linarith)
    have habs : Real.log ((K₁ + C₀) / (2 * C₀ * Real.exp 1)) ≤
        |Real.log ((K₁ + C₀) / (2 * C₀ * Real.exp 1))| := le_abs_self _
    have habs_u : |Real.log ((K₁ + C₀) / (2 * C₀ * Real.exp 1))| ≤
        |Real.log ((K₁ + C₀) / (2 * C₀ * Real.exp 1))| * u :=
      le_mul_of_one_le_right (abs_nonneg _) hu1
    have hru : (r : ℝ) * Real.log u ≤ (r : ℝ) * u :=
      mul_le_mul_of_nonneg_left hlogu (Nat.cast_nonneg r)
    linarith
  have hMpow :
      ((M ^ (2 * (I L).card) : ℕ) : ℝ) = Real.exp ((2 * ((I L).card : ℝ)) * Real.log M) := by
    calc ((M ^ (2 * (I L).card) : ℕ) : ℝ)
        = (M : ℝ) ^ (2 * (I L).card) := by push_cast; rfl
      _ = (Real.exp (Real.log (M : ℝ))) ^ (2 * (I L).card) := by rw [Real.exp_log hM_pos]
      _ = Real.exp (((2 * (I L).card : ℕ) : ℝ) * Real.log (M : ℝ)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp ((2 * ((I L).card : ℝ)) * Real.log (M : ℝ)) := by congr 1; push_cast; ring
  rw [hMpow]
  refine Real.exp_le_exp.mpr ?_
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by
    have : 1 ≤ M := le_max_left _ _; exact_mod_cast this)
  calc (2 * ((I L).card : ℝ)) * Real.log (M : ℝ)
      ≤ (2 * ((A : ℝ) * (1 / c₀ + 2) ^ r * u ^ r)) *
          ((|Real.log ((K₁ + C₀) / (2 * C₀ * Real.exp 1))| + 1 + (r : ℝ)) * u) :=
        mul_le_mul (by linarith [hIcard_real]) hlogM hlogM_nn (by positivity)
    _ = expDecayCoverConst A r B w C₀ c₀ * u ^ (r + 1) := by
        unfold expDecayCoverConst
        dsimp only
        rw [pow_succ]; ring

end ExponentialDecayEntropy

/-! ### Section 5: Mandache metric-entropy logarithmic lower bound & no-Hölder impossibility -/

section MetricEntropyOptimality

/-- Explicit noise threshold `δ₀` for `mandache_entropy_log_minimax_lower_bound`. -/
def entropyNoiseThreshold (n₀ : ℕ) (c₁ C₃ C₄ p q δ_max : ℝ) : ℝ :=
  min δ_max (C₄ * Real.exp (-((c₁ / C₃) * (max (n₀ : ℝ) 1) ^ p) ^ (1 / q)))

/-- Explicit leading constant `c_out` for `mandache_entropy_log_minimax_lower_bound`. -/
def entropyLogConst (c₁ c₂ C₃ α p : ℝ) : ℝ :=
  c₂ * (3 * (C₃ / c₁) ^ (1 / p)) ^ (-α)

theorem entropyNoiseThreshold_pos (n₀ : ℕ) {c₁ C₃ C₄ p q δ_max : ℝ}
    (hC₄ : 0 < C₄) (hδmax : 0 < δ_max) :
    0 < entropyNoiseThreshold n₀ c₁ C₃ C₄ p q δ_max := by
  unfold entropyNoiseThreshold
  exact lt_min hδmax (mul_pos hC₄ (Real.exp_pos _))

theorem entropyLogConst_pos {c₁ c₂ C₃ α p : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hC₃ : 0 < C₃) :
    0 < entropyLogConst c₁ c₂ C₃ α p := by
  unfold entropyLogConst
  have hbase : 0 < 3 * (C₃ / c₁) ^ (1 / p) := by positivity
  exact mul_pos hc₂ (Real.rpow_pos_of_pos hbase _)

/-- **Mandache Metric-Entropy Logarithmic Minimax Lower Bound (Arbitrary Nonlinear `F : E → Y`):**
If `K ⊆ E` contains finite packings `S n ⊆ K` (`n ≥ n₀`) of size `≥ exp(c₁ n^p)` with pairwise
separation `≥ c₂ n^{-α}`, and `F` has `δ`-diameter partitions on `K` of cardinality
`≤ exp(C₃ (log (C₄ / δ))^q)` for `0 < δ ≤ δ_max`, then for EVERY
`0 < δ ≤ entropyNoiseThreshold n₀ c₁ C₃ C₄ p q δ_max`, there exist distinct `x₁, x₂ ∈ K` with:
- `dist (F x₁) (F x₂) ≤ δ`,
- `entropyLogConst c₁ c₂ C₃ α p * (log (C₄ / δ))^{-(α q / p)} ≤ dist x₁ x₂`, AND
- for EVERY reconstruction map `ℛ : Y → E` (linear or nonlinear),
  `(entropyLogConst c₁ c₂ C₃ α p / 2) * (log (C₄ / δ))^{-(α q / p)} ≤
    max (dist (ℛ (F x₁)) x₁) (dist (ℛ (F x₁)) x₂)`. -/
theorem mandache_entropy_log_minimax_lower_bound {E Y : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace Y]
    (F : E → Y) (K : Set E) (S : ℕ → Finset E)
    {n₀ : ℕ} {c₁ c₂ α p C₃ C₄ q δ_max : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hα : 0 < α) (hp : 0 < p)
    (hC₃ : 0 < C₃) (_hC₄ : 0 < C₄) (hq : 0 < q) (_hδmax : 0 < δ_max)
    (hSK : ∀ n : ℕ, n₀ ≤ n → (S n : Set E) ⊆ K)
    (hsep : ∀ n : ℕ, n₀ ≤ n → ∀ x₁ ∈ S n, ∀ x₂ ∈ S n, x₁ ≠ x₂ → c₂ * (n : ℝ) ^ (-α) ≤ dist x₁ x₂)
    (hcard : ∀ n : ℕ, n₀ ≤ n → Real.exp (c₁ * (n : ℝ) ^ p) ≤ ((S n).card : ℝ))
    (hcov : ∀ δ : ℝ, 0 < δ → δ ≤ δ_max →
      ∃ N : ℕ, HasDiamPartition F K δ N ∧ (N : ℝ) ≤ Real.exp (C₃ * (Real.log (C₄ / δ)) ^ q))
    {δ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ entropyNoiseThreshold n₀ c₁ C₃ C₄ p q δ_max) :
    ∃ x₁ ∈ K, ∃ x₂ ∈ K, x₁ ≠ x₂ ∧
      dist (F x₁) (F x₂) ≤ δ ∧
      entropyLogConst c₁ c₂ C₃ α p * (Real.log (C₄ / δ)) ^ (-(α * q / p)) ≤ dist x₁ x₂ ∧
      ∀ ℛ : Y → E,
        (entropyLogConst c₁ c₂ C₃ α p / 2) * (Real.log (C₄ / δ)) ^ (-(α * q / p)) ≤
          max (dist (ℛ (F x₁)) x₁) (dist (ℛ (F x₁)) x₂) := by
  have hδ_max : δ ≤ δ_max := hδle.trans (min_le_left _ _)
  have hδ_exp : δ ≤ C₄ * Real.exp (-((c₁ / C₃) * (max (n₀ : ℝ) 1) ^ p) ^ (1 / q)) :=
    hδle.trans (min_le_right _ _)
  set M := max (n₀ : ℝ) 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  set A₀ : ℝ := ((c₁ / C₃) * M ^ p) ^ (1 / q)
  have hA₀_pos : 0 < A₀ := Real.rpow_pos_of_pos (by positivity) _
  set u : ℝ := Real.log (C₄ / δ)
  have hu_ge : A₀ ≤ u := by
    have h1 : Real.exp A₀ ≤ C₄ / δ := by
      rw [le_div_iff₀ hδ0]
      have hmul := mul_le_mul_of_nonneg_right hδ_exp (Real.exp_pos A₀).le
      have hexp : Real.exp (-A₀) * Real.exp A₀ = 1 := by
        rw [← Real.exp_add]; simp
      linarith [show C₄ * Real.exp (-A₀) * Real.exp A₀ = C₄ by rw [mul_assoc, hexp, mul_one]]
    have h2 := Real.log_le_log (Real.exp_pos A₀) h1
    rwa [Real.log_exp] at h2
  have hu_pos : 0 < u := lt_of_lt_of_le hA₀_pos hu_ge
  set t : ℝ := ((C₃ / c₁) * u ^ q) ^ (1 / p)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have hM_le_t : M ≤ t := by
    have h1 : A₀ ^ q ≤ u ^ q := Real.rpow_le_rpow hA₀_pos.le hu_ge hq.le
    have hA₀q : A₀ ^ q = (c₁ / C₃) * M ^ p := by
      dsimp only [A₀]
      rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hq.ne', Real.rpow_one]
    rw [hA₀q] at h1
    have h2 : M ^ p ≤ (C₃ / c₁) * u ^ q := by
      have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C₃ / c₁ by positivity)
      have hsimp : (C₃ / c₁) * ((c₁ / C₃) * M ^ p) = M ^ p := by field_simp [hc₁.ne', hC₃.ne']
      linarith
    have h3 : (M ^ p) ^ (1 / p) ≤ t := Real.rpow_le_rpow (by positivity) h2 (by positivity)
    rwa [← Real.rpow_mul hM_pos.le, one_div, mul_inv_cancel₀ hp.ne', Real.rpow_one] at h3
  have ht_ge1 : 1 ≤ t := (le_max_right (n₀ : ℝ) 1).trans hM_le_t
  set n : ℕ := ⌈t⌉₊ + 1
  have hn_gt_t : t < (n : ℝ) := by
    dsimp only [n]; push_cast
    linarith [Nat.le_ceil t]
  have hn_ge_n0 : n₀ ≤ n := by
    have hreal : (n₀ : ℝ) ≤ (n : ℝ) := ((le_max_left (n₀ : ℝ) 1).trans hM_le_t).trans hn_gt_t.le
    exact_mod_cast hreal
  have hn_le_3t : (n : ℝ) ≤ 3 * t := by
    dsimp only [n]; push_cast
    have hlt := Nat.ceil_lt_add_one ht_pos.le
    linarith
  obtain ⟨N, hpart, hN_le⟩ := hcov δ hδ0 hδ_max
  have hlt_card : N < (S n).card := by
    have hpow_lt : C₃ * u ^ q < c₁ * (n : ℝ) ^ p := by
      have htp : t ^ p = (C₃ / c₁) * u ^ q := by
        dsimp only [t]
        rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one]
      have hltp : t ^ p < (n : ℝ) ^ p := Real.rpow_lt_rpow ht_pos.le hn_gt_t hp
      have hmul := mul_lt_mul_of_pos_left hltp hc₁
      rw [htp] at hmul
      have hsimp : c₁ * ((C₃ / c₁) * u ^ q) = C₃ * u ^ q := by field_simp [hc₁.ne']
      linarith
    have hreal_lt : (N : ℝ) < ((S n).card : ℝ) :=
      lt_of_le_of_lt hN_le (lt_of_lt_of_le (Real.exp_lt_exp.mpr hpow_lt) (hcard n hn_ge_n0))
    exact_mod_cast hreal_lt
  obtain ⟨x₁, hx₁S, x₂, hx₂S, hne, hsep_n, hF, hminimax⟩ :=
    minimax_lower_bound_of_partition_lt (hSK n hn_ge_n0) (hsep n hn_ge_n0) hpart hlt_card
  have hsep_log : entropyLogConst c₁ c₂ C₃ α p * u ^ (-(α * q / p)) ≤ c₂ * (n : ℝ) ^ (-α) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans ht_pos hn_gt_t
    have h3t_pos : 0 < 3 * t := by positivity
    have hrpow : (3 * t) ^ (-α) ≤ (n : ℝ) ^ (-α) := by
      rw [Real.rpow_neg h3t_pos.le, Real.rpow_neg hn_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos α)
        (Real.rpow_le_rpow hn_pos.le hn_le_3t hα.le)
    have h3t_eq : (3 * t) ^ (-α) = (3 * (C₃ / c₁) ^ (1 / p)) ^ (-α) * u ^ (-(α * q / p)) := by
      have ht_split : t = (C₃ / c₁) ^ (1 / p) * u ^ (q / p) := by
        dsimp only [t]
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hu_pos.le]
        congr 2; ring
      rw [ht_split, ← mul_assoc, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hu_pos.le]
      congr 2; ring
    rw [h3t_eq] at hrpow
    unfold entropyLogConst
    calc c₂ * (3 * (C₃ / c₁) ^ (1 / p)) ^ (-α) * u ^ (-(α * q / p))
        = c₂ * ((3 * (C₃ / c₁) ^ (1 / p)) ^ (-α) * u ^ (-(α * q / p))) := by ring
      _ ≤ c₂ * (n : ℝ) ^ (-α) := mul_le_mul_of_nonneg_left hrpow hc₂.le
  refine ⟨x₁, hSK n hn_ge_n0 hx₁S, x₂, hSK n hn_ge_n0 hx₂S, hne, hF, hsep_log.trans hsep_n,
    fun ℛ => ?_⟩
  have hhalf : (entropyLogConst c₁ c₂ C₃ α p / 2) * u ^ (-(α * q / p)) ≤
      (c₂ * (n : ℝ) ^ (-α)) / 2 := by linarith
  exact hhalf.trans (hminimax ℛ)

/-- Auxiliary asymptotic lemma: for any `c_out > 0, β > 0, C₄ > 0, C ≥ 0, γ > 0, δ₀ > 0`, there
exists `0 < δ ≤ δ₀` with `C * δ ^ γ < c_out * (log (C₄ / δ)) ^ (-β)`. -/
theorem exists_delta_holder_lt_log {c_out β C₄ C γ δ₀ : ℝ}
    (hc : 0 < c_out) (_hβ : 0 < β) (hC₄ : 0 < C₄) (hC : 0 ≤ C) (hγ : 0 < γ) (hδ₀ : 0 < δ₀) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ C * δ ^ γ < c_out * (Real.log (C₄ / δ)) ^ (-β) := by
  let m : ℕ := ⌈β⌉₊ + 1
  have hm_gt : β < (m : ℝ) := by dsimp only [m]; push_cast; linarith [Nat.le_ceil β]
  have hm_pos : 0 < m := by dsimp only [m]; omega
  set K : ℝ := (C * C₄ ^ γ * ((m.factorial : ℝ) / (γ / 2) ^ m) / c_out) + 1
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  set u : ℝ := max (max 1 (Real.log (C₄ / δ₀))) ((2 / γ) * Real.log (2 * K))
  have hu1 : 1 ≤ u := le_trans (le_max_left _ _) (le_max_left _ _)
  have hu_pos : 0 < u := lt_of_lt_of_le one_pos hu1
  have hu_d0 : Real.log (C₄ / δ₀) ≤ u := le_trans (le_max_right _ _) (le_max_left _ _)
  have hu_K : (2 / γ) * Real.log (2 * K) ≤ u := le_max_right _ _
  set δ : ℝ := C₄ * Real.exp (-u)
  have hδ_pos : 0 < δ := mul_pos hC₄ (Real.exp_pos _)
  have hδ_le : δ ≤ δ₀ := by
    have h1 : C₄ / δ₀ ≤ Real.exp u := by
      have h := Real.exp_le_exp.mpr hu_d0
      rwa [Real.exp_log (div_pos hC₄ hδ₀)] at h
    dsimp only [δ]
    rw [div_le_iff₀ hδ₀] at h1
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-u)).le
    have hexp : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
    linarith [show Real.exp u * δ₀ * Real.exp (-u) = δ₀ by
      calc Real.exp u * δ₀ * Real.exp (-u) = δ₀ * (Real.exp u * Real.exp (-u)) := by ring
        _ = δ₀ := by rw [hexp, mul_one]]
  have hlog_eq : Real.log (C₄ / δ) = u := by
    have hdiv : C₄ / δ = Real.exp u := by
      dsimp only [δ]; rw [Real.exp_neg]; field_simp [hC₄.ne', (Real.exp_pos u).ne']
    rw [hdiv, Real.log_exp]
  refine ⟨δ, hδ_pos, hδ_le, ?_⟩
  rw [hlog_eq]
  have hpow_exp : ((γ / 2) * u) ^ m / (m.factorial : ℝ) ≤ Real.exp ((γ / 2) * u) :=
    Real.pow_div_factorial_le_exp ((γ / 2) * u) (by positivity) m
  have hum_le : u ^ m ≤ ((m.factorial : ℝ) / (γ / 2) ^ m) * Real.exp ((γ / 2) * u) := by
    rw [mul_pow] at hpow_exp
    have hmul := mul_le_mul_of_nonneg_left hpow_exp
      (show 0 ≤ (m.factorial : ℝ) / (γ / 2) ^ m by positivity)
    have hsimp : ((m.factorial : ℝ) / (γ / 2) ^ m) * (((γ / 2) ^ m * u ^ m) / (m.factorial : ℝ)) =
        u ^ m := by
      have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hγ2 : (γ / 2) ^ m ≠ 0 := by positivity
      field_simp [hfac, hγ2]
    linarith
  have hub_le : u ^ β ≤ u ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 hm_gt.le
  rw [Real.rpow_natCast] at hub_le
  have hK_exp : 2 * K ≤ Real.exp ((γ / 2) * u) := by
    have h1 : Real.log (2 * K) ≤ (γ / 2) * u := by
      have hmul := mul_le_mul_of_nonneg_left hu_K (show 0 ≤ γ / 2 by positivity)
      have hsimp : (γ / 2) * ((2 / γ) * Real.log (2 * K)) = Real.log (2 * K) := by
        field_simp [hγ.ne']
      linarith
    have h2 := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log (by positivity)] at h2
  have hδγ : δ ^ γ = C₄ ^ γ * Real.exp (-(γ * u)) := by
    dsimp only [δ]
    rw [Real.mul_rpow hC₄.le (Real.exp_pos (-u)).le, ← Real.exp_mul]
    congr 2; ring
  have hprod : C * δ ^ γ * u ^ β < c_out := by
    rw [hδγ]
    have hsplit : Real.exp (-(γ * u)) * Real.exp ((γ / 2) * u) = Real.exp (-((γ / 2) * u)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hinv : Real.exp (-((γ / 2) * u)) ≤ (2 * K)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ (by positivity) hK_exp
    have hstep1 : C * (C₄ ^ γ * Real.exp (-(γ * u))) * u ^ β ≤
        (C * C₄ ^ γ * ((m.factorial : ℝ) / (γ / 2) ^ m)) * Real.exp (-((γ / 2) * u)) := by
      calc C * (C₄ ^ γ * Real.exp (-(γ * u))) * u ^ β
          ≤ C * (C₄ ^ γ * Real.exp (-(γ * u))) *
              (((m.factorial : ℝ) / (γ / 2) ^ m) * Real.exp ((γ / 2) * u)) :=
            mul_le_mul_of_nonneg_left (hub_le.trans hum_le) (by positivity)
        _ = (C * C₄ ^ γ * ((m.factorial : ℝ) / (γ / 2) ^ m)) *
              (Real.exp (-(γ * u)) * Real.exp ((γ / 2) * u)) := by ring
        _ = (C * C₄ ^ γ * ((m.factorial : ℝ) / (γ / 2) ^ m)) *
              Real.exp (-((γ / 2) * u)) := by rw [hsplit]
    have hstep2 : (C * C₄ ^ γ * ((m.factorial : ℝ) / (γ / 2) ^ m)) *
        Real.exp (-((γ / 2) * u)) ≤ (c_out * K) * (2 * K)⁻¹ := by
      have hK_ge : C * C₄ ^ γ * ((m.factorial : ℝ) / (γ / 2) ^ m) ≤ c_out * K := by
        dsimp only [K]
        rw [mul_add, mul_div_cancel₀ _ hc.ne']
        linarith
      exact mul_le_mul hK_ge hinv (Real.exp_pos _).le (by positivity)
    have hstep3 : (c_out * K) * (2 * K)⁻¹ = c_out / 2 := by
      field_simp [hK_pos.ne']
    linarith
  rw [Real.rpow_neg hu_pos.le, ← div_eq_mul_inv, lt_div_iff₀ (Real.rpow_pos_of_pos hu_pos β)]
  exact hprod

/-- **Impossibility of Conditional Hölder Stability (Arbitrary Nonlinear `F : E → Y`):**
Under the packing and covering-entropy hypotheses of `mandache_entropy_log_minimax_lower_bound`,
NO constant `C ≥ 0` and NO Hölder exponent `γ > 0` can satisfy
`∀ x₁ ∈ K, ∀ x₂ ∈ K, dist x₁ x₂ ≤ C * dist (F x₁) (F x₂) ^ γ`. -/
theorem mandache_entropy_rules_out_conditional_holder {E Y : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace Y]
    (F : E → Y) (K : Set E) (S : ℕ → Finset E)
    {n₀ : ℕ} {c₁ c₂ α p C₃ C₄ q δ_max : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hα : 0 < α) (hp : 0 < p)
    (hC₃ : 0 < C₃) (hC₄ : 0 < C₄) (hq : 0 < q) (hδmax : 0 < δ_max)
    (hSK : ∀ n : ℕ, n₀ ≤ n → (S n : Set E) ⊆ K)
    (hsep : ∀ n : ℕ, n₀ ≤ n → ∀ x₁ ∈ S n, ∀ x₂ ∈ S n, x₁ ≠ x₂ → c₂ * (n : ℝ) ^ (-α) ≤ dist x₁ x₂)
    (hcard : ∀ n : ℕ, n₀ ≤ n → Real.exp (c₁ * (n : ℝ) ^ p) ≤ ((S n).card : ℝ))
    (hcov : ∀ δ : ℝ, 0 < δ → δ ≤ δ_max →
      ∃ N : ℕ, HasDiamPartition F K δ N ∧ (N : ℝ) ≤ Real.exp (C₃ * (Real.log (C₄ / δ)) ^ q))
    {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ) :
    ¬ (∀ x₁ ∈ K, ∀ x₂ ∈ K, dist x₁ x₂ ≤ C * dist (F x₁) (F x₂) ^ γ) := by
  intro hholder
  obtain ⟨δ, hδ0, hδle, hlt⟩ := exists_delta_holder_lt_log
    (entropyLogConst_pos hc₁ hc₂ hC₃ (α := α) (p := p))
    (show 0 < α * q / p by positivity) hC₄ hC hγ
    (entropyNoiseThreshold_pos n₀ hC₄ hδmax (c₁ := c₁) (C₃ := C₃) (p := p) (q := q))
  obtain ⟨x₁, hx₁, x₂, hx₂, _, hF, hdist, _⟩ :=
    mandache_entropy_log_minimax_lower_bound F K S hc₁ hc₂ hα hp hC₃ hC₄ hq hδmax
      hSK hsep hcard hcov hδ0 hδle
  have h1 := hholder x₁ hx₁ x₂ hx₂
  have h2 : C * dist (F x₁) (F x₂) ^ γ ≤ C * δ ^ γ :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hF hγ.le) hC
  linarith

/-- **Algorithm-Independent Impossibility of Every Hölder Reconstruction Rate (`∀ ℛ, ∀ γ > 0`):**
Under the same packing and covering-entropy hypotheses, NO reconstruction map `ℛ : Y → E`, NO
constant `C ≥ 0`, and NO Hölder exponent `γ > 0` can satisfy
`∀ x₁ ∈ K, ∀ x₂ ∈ K, max (dist (ℛ (F x₁)) x₁) (dist (ℛ (F x₁)) x₂) ≤ C * dist (F x₁) (F x₂) ^ γ`. -/
theorem mandache_entropy_rules_out_every_holder_rate {E Y : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace Y]
    (F : E → Y) (K : Set E) (S : ℕ → Finset E)
    {n₀ : ℕ} {c₁ c₂ α p C₃ C₄ q δ_max : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hα : 0 < α) (hp : 0 < p)
    (hC₃ : 0 < C₃) (hC₄ : 0 < C₄) (hq : 0 < q) (hδmax : 0 < δ_max)
    (hSK : ∀ n : ℕ, n₀ ≤ n → (S n : Set E) ⊆ K)
    (hsep : ∀ n : ℕ, n₀ ≤ n → ∀ x₁ ∈ S n, ∀ x₂ ∈ S n, x₁ ≠ x₂ → c₂ * (n : ℝ) ^ (-α) ≤ dist x₁ x₂)
    (hcard : ∀ n : ℕ, n₀ ≤ n → Real.exp (c₁ * (n : ℝ) ^ p) ≤ ((S n).card : ℝ))
    (hcov : ∀ δ : ℝ, 0 < δ → δ ≤ δ_max →
      ∃ N : ℕ, HasDiamPartition F K δ N ∧ (N : ℝ) ≤ Real.exp (C₃ * (Real.log (C₄ / δ)) ^ q))
    (ℛ : Y → E) {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ) :
    ¬ (∀ x₁ ∈ K, ∀ x₂ ∈ K,
      max (dist (ℛ (F x₁)) x₁) (dist (ℛ (F x₁)) x₂) ≤ C * dist (F x₁) (F x₂) ^ γ) := by
  intro hholder
  obtain ⟨δ, hδ0, hδle, hlt⟩ := exists_delta_holder_lt_log
    (half_pos (entropyLogConst_pos hc₁ hc₂ hC₃ (α := α) (p := p)))
    (show 0 < α * q / p by positivity) hC₄ hC hγ
    (entropyNoiseThreshold_pos n₀ hC₄ hδmax (c₁ := c₁) (C₃ := C₃) (p := p) (q := q))
  obtain ⟨x₁, hx₁, x₂, hx₂, _, hF, _, hminimax⟩ :=
    mandache_entropy_log_minimax_lower_bound F K S hc₁ hc₂ hα hp hC₃ hC₄ hq hδmax
      hSK hsep hcard hcov hδ0 hδle
  have h1 := hholder x₁ hx₁ x₂ hx₂
  have h2 : C * dist (F x₁) (F x₂) ^ γ ≤ C * δ ^ γ :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hF hγ.le) hC
  linarith [hminimax ℛ]

end MetricEntropyOptimality

end MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality
