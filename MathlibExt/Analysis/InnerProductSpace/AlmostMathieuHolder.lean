/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuPerturbation
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuResolvent

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Avron–van Mouche–Simon 1/2-Hölder Spectral Continuity for the Almost Mathieu Operator

This module proves three foundational spectral-analysis results on `ℓ²(ℤ, ℂ)`:

1. **Self-adjoint Weyl approximate-eigenvector converse (`exists_approx_eigen_of_mem_spectrum`):**
   for any self-adjoint operator `H` on `ℓ²(ℤ, ℂ)` and any `z ∈ spectrum ℂ H` and `ε > 0`, there
   exists a nonzero `u : EllTwo` with `‖(H - z • 1) u‖ ≤ ε * ‖u‖`, proved directly via the
   continuous functional calculus (`cfc`) and `norm_cfc_le`.
2. **Self-adjoint spectral distance from an approximate eigenvector
   (`exists_mem_spectrum_dist_le_of_approx_eigen`):** if `B` is self-adjoint and `u ≠ 0` satisfies
   `‖(B - z • 1) u‖ ≤ r * ‖u‖`, then some `w ∈ spectrum ℂ B` satisfies `dist z w ≤ r`.
3. **Avron–van Mouche–Simon (1990) 1/2-Hölder continuity of the almost Mathieu spectrum
   (`exists_phase_mem_spectrum_dist_le_holder`):** for all real `α, α', coupling, θ` and every
   `z ∈ spectrum ℂ (almostMathieuCLM α coupling θ)`, there exist `θ' : ℝ` and
   `w ∈ spectrum ℂ (almostMathieuCLM α' coupling θ')` with
   `dist w z ≤ (10 + 8 * π * |coupling|) * √|α - α'|`.
   When `α'` is irrational, phase independence removes the `θ'` quantifier
   (`exists_mem_spectrum_dist_le_holder_of_irrational`).

## Proof method

Given a near-eigenvector `u` of `H_{α, λ, θ}` at energy `E`, we localize `u` using the family of
shifted discrete tent functions `χ_L(n - m) = max(0, 1 - |n - m| / L)` (`m ∈ ℤ`). Summing the
squared norms of the commutator `[H_{α, λ, θ}, χ_L(· - m)] u` over `m ∈ ℤ` and applying pigeonhole
yields a site `m₀` where `v := χ_L(· - m₀) u` is nonzero, supported in `[m₀ - L, m₀ + L]`, and
satisfies `‖(H_{α, λ, θ} - E) v‖ ≤ (2η + 10/L) ‖v‖`. Choosing `θ' = θ + m₀ (α - α')` matches the
potential at `m₀` so `‖(H_{α', λ, θ'} - H_{α, λ, θ}) v‖ ≤ 4π|λ| L |α - α'| ‖v‖`, and optimizing
`L = ⌈|α - α'|^{-1/2}⌉` produces the `1/2`-Hölder bound.
-/

@[expose] public section

open Filter Topology

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

private noncomputable local instance :
    IsometricContinuousFunctionalCalculus ℝ (EllTwo →L[ℂ] EllTwo) IsSelfAdjoint :=
  IsSelfAdjoint.instIsometricContinuousFunctionalCalculus

private local instance : Nontrivial (EllTwo →L[ℂ] EllTwo) :=
  ⟨⟨1, 0, fun h => by
    have h0 := congrArg (fun T : EllTwo →L[ℂ] EllTwo => T (lp.single 2 (0 : ℤ) (1 : ℂ)) 0) h
    simp at h0⟩⟩

section SelfAdjointWeyl

/-- **Converse Weyl criterion for self-adjoint operators on `ℓ²(ℤ, ℂ)`.** Every spectral point
`z ∈ spectrum ℂ H` of a self-adjoint operator admits an approximate eigenvector to arbitrary
precision `ε > 0`. -/
public theorem exists_approx_eigen_of_mem_spectrum {H : EllTwo →L[ℂ] EllTwo}
    (hH : IsSelfAdjoint H) {z : ℂ} (hz : z ∈ spectrum ℂ H) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : EllTwo, u ≠ 0 ∧ ‖(H - z • 1) u‖ ≤ ε * ‖u‖ := by
  have hzim : z.im = 0 := hH.im_eq_zero_of_mem_spectrum hz
  set E₀ : ℝ := z.re
  have hz_eq : z = (E₀ : ℂ) := Complex.ext rfl (by simpa using hzim)
  have hE₀ : E₀ ∈ spectrum ℝ H := by
    rw [← spectrum.algebraMap_mem_iff ℂ]
    simpa [← hz_eq] using hz
  let g₁ : ℝ → ℝ := fun t => max 0 (1 - 2 * |t - E₀| / ε)
  let g₂ : ℝ → ℝ := fun t => min 1 (max 0 (2 - 2 * |t - E₀| / ε))
  have hg₁_cont : Continuous g₁ := by dsimp only [g₁]; fun_prop
  have hg₂_cont : Continuous g₂ := by dsimp only [g₂]; fun_prop
  have hg₁_E₀ : g₁ E₀ = 1 := by simp [g₁]
  have hprod : ∀ t : ℝ, g₂ t * g₁ t = g₁ t := by
    intro t
    by_cases h : |t - E₀| ≤ ε / 2
    · have hle : 2 * |t - E₀| / ε ≤ 1 := by
        rw [div_le_iff₀ hε]; linarith
      have hg₂1 : g₂ t = 1 := by
        dsimp only [g₂]
        rw [max_eq_right (by linarith), min_eq_left (by linarith)]
      rw [hg₂1, one_mul]
    · push Not at h
      have hge : 1 ≤ 2 * |t - E₀| / ε := by
        rw [le_div_iff₀ hε]; linarith
      have hg₁0 : g₁ t = 0 := by
        dsimp only [g₁]
        exact max_eq_left (by linarith)
      rw [hg₁0, mul_zero]
  have hbd : ∀ t : ℝ, |(t - E₀) * g₂ t| ≤ ε := by
    intro t
    have hg₂_nn : 0 ≤ g₂ t := by dsimp only [g₂]; exact le_min (by norm_num) (le_max_left _ _)
    have hg₂_le1 : g₂ t ≤ 1 := min_le_left _ _
    by_cases h : |t - E₀| ≤ ε
    · rw [abs_mul, abs_of_nonneg hg₂_nn]
      calc |t - E₀| * g₂ t ≤ ε * 1 := mul_le_mul h hg₂_le1 hg₂_nn hε.le
        _ = ε := mul_one _
    · push Not at h
      have hge : 2 ≤ 2 * |t - E₀| / ε := by
        rw [le_div_iff₀ hε]; linarith
      have hg₂0 : g₂ t = 0 := by
        dsimp only [g₂]
        rw [max_eq_left (by linarith), min_eq_right (by norm_num)]
      simp [hg₂0, hε.le]
  set P₁ : EllTwo →L[ℂ] EllTwo := cfc g₁ H
  set P₂ : EllTwo →L[ℂ] EllTwo := cfc g₂ H
  have hP₁_ne : P₁ ≠ 0 := by
    intro h0
    have h1mem : (1 : ℝ) ∈ spectrum ℝ P₁ := by
      have hmap := cfc_map_spectrum (R := ℝ) (f := g₁) (a := H) hH hg₁_cont.continuousOn
      rw [← hg₁_E₀]
      have : g₁ E₀ ∈ g₁ '' spectrum ℝ H := ⟨E₀, hE₀, rfl⟩
      rwa [← hmap] at this
    rw [h0] at h1mem
    have h0spec : spectrum ℝ (0 : EllTwo →L[ℂ] EllTwo) = {0} := by
      ext r
      simp only [spectrum.mem_iff, sub_zero, Set.mem_singleton_iff]
      constructor
      · intro hr
        by_contra hr0
        exact hr (IsUnit.map (algebraMap ℝ (EllTwo →L[ℂ] EllTwo)) (isUnit_iff_ne_zero.mpr hr0))
      · rintro rfl
        rw [map_zero]
        intro hu
        obtain ⟨U, hU⟩ := hu
        have h10 : (1 : EllTwo →L[ℂ] EllTwo) = 0 := by
          have := U.mul_inv
          rw [hU, zero_mul] at this
          exact this.symm
        have := congrArg (fun T : EllTwo →L[ℂ] EllTwo => T (lp.single 2 (0 : ℤ) (1 : ℂ)) 0) h10
        simp at this
    rw [h0spec, Set.mem_singleton_iff] at h1mem
    norm_num at h1mem
  obtain ⟨w, hw⟩ : ∃ w : EllTwo, P₁ w ≠ 0 := by
    by_contra h
    push Not at h
    exact hP₁_ne (ContinuousLinearMap.ext h)
  refine ⟨P₁ w, hw, ?_⟩
  have hP₂P₁ : P₂ * P₁ = P₁ := by
    change cfc g₂ H * cfc g₁ H = cfc g₁ H
    rw [← cfc_mul g₂ g₁ H hg₂_cont.continuousOn hg₁_cont.continuousOn]
    exact cfc_congr fun t _ => hprod t
  have hdiff : H - z • 1 = cfc (fun t : ℝ => t - E₀) H := by
    have hzalg : z • (1 : EllTwo →L[ℂ] EllTwo) = algebraMap ℝ (EllTwo →L[ℂ] EllTwo) E₀ := by
      rw [hz_eq, Algebra.algebraMap_eq_smul_one]
      exact Complex.coe_smul E₀ (1 : EllTwo →L[ℂ] EllTwo)
    rw [hzalg, cfc_sub (fun t => t) (fun _ => E₀) H, cfc_id' ℝ H, cfc_const E₀ H]
  have hact : (H - z • 1) (P₁ w) = cfc (fun t : ℝ => (t - E₀) * g₂ t) H (P₁ w) := by
    have hP₂u : P₂ (P₁ w) = P₁ w := by
      have := congrArg (fun T : EllTwo →L[ℂ] EllTwo => T w) hP₂P₁
      simpa using this
    have hlin : Continuous (fun t : ℝ => t - E₀) := continuous_id.sub continuous_const
    conv_lhs => rw [← hP₂u, hdiff]
    change (cfc (fun t : ℝ => t - E₀) H * cfc g₂ H) (P₁ w) = _
    rw [← cfc_mul (fun t : ℝ => t - E₀) g₂ H hlin.continuousOn hg₂_cont.continuousOn]
  rw [hact]
  have hnorm : ‖cfc (fun t : ℝ => (t - E₀) * g₂ t) H‖ ≤ ε :=
    norm_cfc_le (𝕜 := ℝ) (f := fun t => (t - E₀) * g₂ t) (a := H) hε.le fun t _ => by
      simpa [Real.norm_eq_abs] using hbd t
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

/-- **Spectral distance from an approximate eigenvector of a self-adjoint operator.** If `B` is
self-adjoint and `u ≠ 0` satisfies `‖(B - z • 1) u‖ ≤ r * ‖u‖`, then some `w ∈ spectrum ℂ B`
satisfies `dist z w ≤ r`. -/
public theorem exists_mem_spectrum_dist_le_of_approx_eigen {B : EllTwo →L[ℂ] EllTwo}
    (hB : IsSelfAdjoint B) {z : ℂ} {r : ℝ} {u : EllTwo} (hu : u ≠ 0)
    (happrox : ‖(B - z • 1) u‖ ≤ r * ‖u‖) :
    ∃ w ∈ spectrum ℂ B, dist z w ≤ r := by
  have hcont : Continuous fun w : ℂ => dist z w := continuous_const.dist continuous_id
  obtain ⟨w₀, hw₀, hmin⟩ :=
    (spectrum.isCompact B).exists_isMinOn (spectrum.nonempty B) hcont.continuousOn
  refine ⟨w₀, hw₀, ?_⟩
  by_contra hlt
  push Not at hlt
  have hd_pos : 0 < dist z w₀ := lt_of_le_of_lt
    (by
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have : 0 ≤ r * ‖u‖ := (norm_nonneg _).trans happrox
      exact nonneg_of_mul_nonneg_left this hu_pos) hlt
  have hzB : z ∉ spectrum ℂ B := fun hzB => by
    have hle : dist z w₀ ≤ dist z z := isMinOn_iff.mp hmin z hzB
    rw [dist_self] at hle
    linarith
  have hz_res : z ∈ resolventSet ℂ B := spectrum.notMem_iff.mp hzB
  have hres : ‖resolvent B z‖ = (sInf (dist z '' spectrum ℂ B))⁻¹ :=
    norm_resolvent_eq_inv_sInf_dist hB hz_res
  have hsInf : sInf (dist z '' spectrum ℂ B) = dist z w₀ := by
    apply le_antisymm
    · exact csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact dist_nonneg⟩ ⟨w₀, hw₀, rfl⟩
    · refine le_csInf ⟨dist z w₀, w₀, hw₀, rfl⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      exact isMinOn_iff.mp hmin w hw
  rw [hsInf] at hres
  have hU : resolvent B z * (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - B) = 1 := by
    obtain ⟨U, hU⟩ := spectrum.notMem_iff.mp hzB
    rw [resolvent, ← hU, Ring.inverse_unit, U.inv_mul]
  have hu_eq : resolvent B z (-(B - z • 1) u) = u := by
    have h1 := congrArg (fun T : EllTwo →L[ℂ] EllTwo => T u) hU
    change resolvent B z ((algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - B) u) = u at h1
    have h2 : (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - B) u = -(B - z • 1) u := by
      simp [Algebra.algebraMap_eq_smul_one]
    rwa [h2] at h1
  have hnorm_u : ‖u‖ ≤ (dist z w₀)⁻¹ * (r * ‖u‖) := by
    calc ‖u‖ = ‖resolvent B z (-(B - z • 1) u)‖ := by rw [hu_eq]
      _ ≤ ‖resolvent B z‖ * ‖-(B - z • 1) u‖ := ContinuousLinearMap.le_opNorm _ _
      _ = (dist z w₀)⁻¹ * ‖(B - z • 1) u‖ := by rw [hres, norm_neg]
      _ ≤ (dist z w₀)⁻¹ * (r * ‖u‖) :=
          mul_le_mul_of_nonneg_left happrox (inv_nonneg.mpr hd_pos.le)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have h1 : 1 ≤ (dist z w₀)⁻¹ * r :=
    le_of_mul_le_mul_right (by linarith [hnorm_u] : 1 * ‖u‖ ≤ ((dist z w₀)⁻¹ * r) * ‖u‖) hu_pos
  have h2 : dist z w₀ ≤ r := by
    have := mul_le_mul_of_nonneg_left h1 hd_pos.le
    rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul] at this
    exact this
  linarith

end SelfAdjointWeyl

section TentLocalization

private noncomputable def tent (L : ℕ) (k : ℤ) : ℝ :=
  max 0 (1 - |(k : ℝ)| / (L : ℝ))

private theorem tent_nonneg (L : ℕ) (k : ℤ) : 0 ≤ tent L k :=
  le_max_left _ _

private theorem tent_le_one (L : ℕ) (k : ℤ) : tent L k ≤ 1 := by
  unfold tent
  refine max_le (by norm_num) ?_
  have : 0 ≤ |(k : ℝ)| / (L : ℝ) := by positivity
  linarith

private theorem tent_eq_zero_of_le {L : ℕ} (hL : 1 ≤ L) {k : ℤ} (hk : (L : ℤ) ≤ |k|) :
    tent L k = 0 := by
  unfold tent
  have hLp : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hkr : (L : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hk
  have hdiv : 1 ≤ |(k : ℝ)| / (L : ℝ) := (one_le_div hLp).mpr hkr
  exact max_eq_left (by linarith)

private theorem abs_tent_sub_succ_le {L : ℕ} (hL : 1 ≤ L) (k : ℤ) :
    |tent L (k + 1) - tent L k| ≤ 1 / (L : ℝ) := by
  have hLp : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha]
      exact (by linarith : a ≤ a - b).trans (le_abs_self _)
    · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb]
      exact (by linarith : b ≤ b - a).trans (by rw [abs_sub_comm]; exact le_abs_self _)
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
      exact abs_nonneg _
  calc |tent L (k + 1) - tent L k|
      ≤ |(1 - |((k + 1 : ℤ) : ℝ)| / (L : ℝ)) - (1 - |(k : ℝ)| / (L : ℝ))| := hmax _ _
    _ = |(|(k : ℝ)| - |((k + 1 : ℤ) : ℝ)|)| / (L : ℝ) := by
        have : (1 - |((k + 1 : ℤ) : ℝ)| / (L : ℝ)) - (1 - |(k : ℝ)| / (L : ℝ)) =
            (|(k : ℝ)| - |((k + 1 : ℤ) : ℝ)|) / (L : ℝ) := by ring
        rw [this, abs_div, abs_of_pos hLp]
    _ ≤ |(k : ℝ) - ((k + 1 : ℤ) : ℝ)| / (L : ℝ) :=
        div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub (k : ℝ) ((k + 1 : ℤ) : ℝ)) hLp.le
    _ = 1 / (L : ℝ) := by
        have : (k : ℝ) - ((k + 1 : ℤ) : ℝ) = -1 := by push_cast; ring
        rw [this, abs_neg, abs_one]

private theorem tent_sq_tsum_ge {L : ℕ} (hL : 1 ≤ L) :
    (L : ℝ) / 8 ≤ ∑' k : ℤ, (tent L k) ^ 2 := by
  have hLp : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hfin : (Function.support fun k : ℤ => (tent L k) ^ 2).Finite := by
    refine (Set.finite_Icc (-(L : ℤ)) (L : ℤ)).subset fun k hk => ?_
    simp only [Function.mem_support, ne_eq, sq_eq_zero_iff] at hk
    by_contra hnot
    simp only [Set.mem_Icc, not_and_or, not_le] at hnot
    apply hk
    refine tent_eq_zero_of_le hL ?_
    rcases hnot with h1 | h2
    · rw [abs_of_neg (by omega)]; omega
    · rw [abs_of_pos (by omega)]; omega
  have hsum_eq : ∑' k : ℤ, (tent L k) ^ 2 =
      ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (tent L k) ^ 2 := by
    refine tsum_eq_sum fun k hk => ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    have h0 : tent L k = 0 := tent_eq_zero_of_le hL (by
      rcases hk with h1 | h2
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega)
    simp [h0]
  rw [hsum_eq]
  let S : Finset ℤ := Finset.Icc 0 ((L / 2 : ℕ) : ℤ)
  have hSsub : S ⊆ Finset.Icc (-(L : ℤ)) (L : ℤ) := fun k hk => by
    simp only [S, Finset.mem_Icc] at hk ⊢
    omega
  have hterm : ∀ k ∈ S, (1 / 4 : ℝ) ≤ (tent L k) ^ 2 := fun k hk => by
    simp only [S, Finset.mem_Icc] at hk
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    have h2k : 2 * (k : ℝ) ≤ (L : ℝ) := by
      have : 2 * k ≤ (L : ℤ) := by omega
      exact_mod_cast this
    have ht_ge : (1 / 2 : ℝ) ≤ tent L k := by
      unfold tent
      refine le_max_of_le_right ?_
      rw [abs_of_nonneg hk_nn]
      have hdiv : (k : ℝ) / (L : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hLp (by norm_num)]; linarith
      linarith
    nlinarith
  have hcard : ((L : ℝ) / 2) ≤ (S.card : ℝ) := by
    have hc : S.card = L / 2 + 1 := by
      simp only [S, Int.card_Icc, sub_zero]
      omega
    rw [hc]
    have hnat : L ≤ 2 * (L / 2 + 1) := by omega
    have hreal : (L : ℝ) ≤ 2 * ((L / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  calc (L : ℝ) / 8 = ((L : ℝ) / 2) * (1 / 4) := by ring
    _ ≤ (S.card : ℝ) * (1 / 4) := by gcongr
    _ = ∑ _k ∈ S, (1 / 4 : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ S, (tent L k) ^ 2 := Finset.sum_le_sum hterm
    _ ≤ ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (tent L k) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hSsub fun k _ _ => sq_nonneg _

private theorem tent_diff_sq_tsum_le {L : ℕ} (hL : 1 ≤ L) :
    ∑' k : ℤ, (tent L (k + 1) - tent L k) ^ 2 ≤ 2 / (L : ℝ) := by
  have hLp : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  let S : Finset ℤ := Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1)
  have hsum_eq : ∑' k : ℤ, (tent L (k + 1) - tent L k) ^ 2 =
      ∑ k ∈ S, (tent L (k + 1) - tent L k) ^ 2 := by
    refine tsum_eq_sum fun k hk => ?_
    simp only [S, Finset.mem_Icc, not_and_or, not_le] at hk
    have h1 : tent L (k + 1) = 0 := tent_eq_zero_of_le hL (by
      rcases hk with hlt | hgt
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega)
    have h2 : tent L k = 0 := tent_eq_zero_of_le hL (by
      rcases hk with hlt | hgt
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega)
    simp [h1, h2]
  rw [hsum_eq]
  have hcard : (S.card : ℝ) = 2 * (L : ℝ) := by
    have hc : S.card = 2 * L := by
      simp only [S, Int.card_Icc]
      omega
    exact_mod_cast hc
  calc ∑ k ∈ S, (tent L (k + 1) - tent L k) ^ 2
      ≤ ∑ _k ∈ S, (1 / (L : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h := abs_tent_sub_succ_le hL k
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = (S.card : ℝ) * (1 / (L : ℝ)) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = (2 * (L : ℝ)) * (1 / (L : ℝ)) ^ 2 := by rw [hcard]
    _ = 2 / (L : ℝ) := by field_simp [hLp.ne']

private noncomputable def tentMul (L : ℕ) (m : ℤ) (u : EllTwo) : EllTwo :=
  diagMulCLM (fun n => tent L (n - m)) 1 zero_le_one (fun n => by
    rw [abs_of_nonneg (tent_nonneg L _)]
    exact tent_le_one L _) u

private theorem tentMul_apply (L : ℕ) (m : ℤ) (u : EllTwo) (n : ℤ) :
    tentMul L m u n = ((tent L (n - m) : ℝ) : ℂ) * u n :=
  rfl

private theorem norm_sq_ellTwo_eq (u : EllTwo) :
    ‖u‖ ^ 2 = ∑' n : ℤ, ‖u n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) u
  simpa using h

private theorem summable_norm_sq_ellTwo (u : EllTwo) :
    Summable fun n : ℤ => ‖u n‖ ^ 2 := by
  have h := (memℓp_gen_iff (p := 2) (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp u.2
  simpa using h

private theorem summable_prod_sub_mul_of_nonneg {f g : ℤ → ℝ}
    (hf : ∀ k, 0 ≤ f k) (hg : ∀ n, 0 ≤ g n) (hfs : Summable f) (hgs : Summable g) :
    Summable (fun m : ℤ => ∑' n : ℤ, f (n - m) * g n) ∧
      ∑' m : ℤ, (∑' n : ℤ, f (n - m) * g n) = (∑' k : ℤ, f k) * (∑' n : ℤ, g n) := by
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.2 - p.1, p.2)
      invFun := fun q => (q.2 - q.1, q.2)
      left_inv := fun ⟨m, n⟩ => Prod.ext (by dsimp; ring) rfl
      right_inv := fun ⟨k, n⟩ => Prod.ext (by dsimp; ring) rfl }
  have hfg : Summable fun q : ℤ × ℤ => f q.1 * g q.2 := hfs.mul_of_nonneg hgs hf hg
  have hprod : Summable fun p : ℤ × ℤ => f (p.2 - p.1) * g p.2 :=
    (e.summable_iff (f := fun q : ℤ × ℤ => f q.1 * g q.2)).mpr hfg
  have hrow : ∀ m : ℤ, Summable fun n : ℤ => f (n - m) * g n :=
    (summable_prod_of_nonneg (fun p => mul_nonneg (hf _) (hg _))).mp hprod |>.1
  have hcol : Summable fun m : ℤ => ∑' n : ℤ, f (n - m) * g n :=
    (summable_prod_of_nonneg (fun p => mul_nonneg (hf _) (hg _))).mp hprod |>.2
  refine ⟨hcol, ?_⟩
  rw [← hprod.tsum_prod' hrow]
  calc ∑' p : ℤ × ℤ, f (p.2 - p.1) * g p.2
      = ∑' q : ℤ × ℤ, f q.1 * g q.2 := e.tsum_eq (fun q : ℤ × ℤ => f q.1 * g q.2)
    _ = ∑' k : ℤ, ∑' n : ℤ, f k * g n :=
        hfg.tsum_prod' (fun k => hgs.mul_left (f k))
    _ = (∑' k : ℤ, f k) * (∑' n : ℤ, g n) := by
        simp_rw [tsum_mul_left, tsum_mul_right]

private theorem tsum_tentMul_norm_sq {L : ℕ} (hL : 1 ≤ L) (u : EllTwo) :
    Summable (fun m : ℤ => ‖tentMul L m u‖ ^ 2) ∧
      ∑' m : ℤ, ‖tentMul L m u‖ ^ 2 = (∑' k : ℤ, (tent L k) ^ 2) * ‖u‖ ^ 2 := by
  have htent_sum : Summable fun k : ℤ => (tent L k) ^ 2 := by
    refine summable_of_ne_finset_zero (s := Finset.Icc (-(L : ℤ)) (L : ℤ)) fun k hk => ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    have h0 : tent L k = 0 := tent_eq_zero_of_le hL (by
      rcases hk with h1 | h2
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega)
    simp [h0]
  have hconv := summable_prod_sub_mul_of_nonneg
    (f := fun k : ℤ => (tent L k) ^ 2) (g := fun n : ℤ => ‖u n‖ ^ 2)
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    htent_sum (summable_norm_sq_ellTwo u)
  have hterm : ∀ m : ℤ, ‖tentMul L m u‖ ^ 2 = ∑' n : ℤ, (tent L (n - m)) ^ 2 * ‖u n‖ ^ 2 := by
    intro m
    rw [norm_sq_ellTwo_eq]
    refine tsum_congr fun n => ?_
    simp [tentMul_apply, mul_pow, abs_of_nonneg (tent_nonneg L _)]
  simp_rw [hterm]
  exact ⟨hconv.1, hconv.2.trans (by rw [← norm_sq_ellTwo_eq])⟩

private theorem exists_tent_localized_approx_eigen {α coupling θ : ℝ} {z : ℂ} {η : ℝ}
    (hη : 0 ≤ η) {L : ℕ} (hL : 1 ≤ L) {u : EllTwo} (hu : u ≠ 0)
    (happrox : ‖(almostMathieuCLM α coupling θ - z • 1) u‖ ≤ η * ‖u‖) :
    ∃ m₀ : ℤ, tentMul L m₀ u ≠ 0 ∧
      ‖(almostMathieuCLM α coupling θ - z • 1) (tentMul L m₀ u)‖ ≤
        (2 * η + 10 / (L : ℝ)) * ‖tentMul L m₀ u‖ := by
  set H := almostMathieuCLM α coupling θ
  set C : ℝ := ∑' k : ℤ, (tent L k) ^ 2
  have hLp : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hCL : (L : ℝ) / 8 ≤ C := tent_sq_tsum_ge hL
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) hCL
  obtain ⟨hv_sum, hv_eq⟩ := tsum_tentMul_norm_sq hL u
  -- Pointwise commutator decomposition
  have hpt : ∀ m n : ℤ,
      ‖(H - z • 1) (tentMul L m u) n‖ ^ 2 ≤
        3 * ((tent L (n - m)) ^ 2 * ‖(H - z • 1) u n‖ ^ 2 +
          (tent L (n + 1 - m) - tent L (n - m)) ^ 2 * ‖u (n + 1)‖ ^ 2 +
          (tent L (n - 1 - m) - tent L (n - m)) ^ 2 * ‖u (n - 1)‖ ^ 2) := by
    intro m n
    have hsplit : (H - z • 1) (tentMul L m u) n =
        ((tent L (n - m) : ℝ) : ℂ) * ((H - z • 1) u n) +
        (((tent L (n + 1 - m) - tent L (n - m) : ℝ) : ℂ)) * u (n + 1) +
        (((tent L (n - 1 - m) - tent L (n - m) : ℝ) : ℂ)) * u (n - 1) := by
      have hLhs : (H - z • 1) (tentMul L m u) n =
          H (tentMul L m u) n - z * tentMul L m u n := rfl
      have hRhs : (H - z • 1) u n = H u n - z * u n := rfl
      rw [hLhs, hRhs]
      simp only [H, almostMathieuCLM_apply, tentMul_apply]
      push_cast
      ring
    rw [hsplit]
    have h3 : ∀ a b c : ℂ, ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := fun a b c => by
      have htri : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hsq : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]
    refine (h3 _ _ _).trans_eq ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  -- Bound the three double sums over m, n : ℤ
  obtain ⟨hHu_sum, hHu_eq⟩ := tsum_tentMul_norm_sq hL ((H - z • 1) u)
  have hdiff_sum_f : Summable fun k : ℤ => (tent L (k + 1) - tent L k) ^ 2 := by
    refine summable_of_ne_finset_zero (s := Finset.Icc (-(L : ℤ)) ((L : ℤ) - 1)) fun k hk => ?_
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    have h1 : tent L (k + 1) = 0 := tent_eq_zero_of_le hL (by
      rcases hk with hlt | hgt
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega)
    have h2 : tent L k = 0 := tent_eq_zero_of_le hL (by
      rcases hk with hlt | hgt
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega)
    simp [h1, h2]
  have hdiff_sum_p : Summable (fun m : ℤ => ∑' n : ℤ,
      (tent L (n + 1 - m) - tent L (n - m)) ^ 2 * ‖u (n + 1)‖ ^ 2) ∧
      ∑' m : ℤ, (∑' n : ℤ, (tent L (n + 1 - m) - tent L (n - m)) ^ 2 * ‖u (n + 1)‖ ^ 2) ≤
        (2 / (L : ℝ)) * ‖u‖ ^ 2 := by
    have hu_shift : Summable (fun n : ℤ => ‖u (n + 1)‖ ^ 2) ∧
        ∑' n : ℤ, ‖u (n + 1)‖ ^ 2 = ‖u‖ ^ 2 := by
      let e : ℤ ≃ ℤ := Equiv.addRight 1
      exact ⟨(e.summable_iff (f := fun n => ‖u n‖ ^ 2)).mpr (summable_norm_sq_ellTwo u),
        (e.tsum_eq (fun n => ‖u n‖ ^ 2)).trans (norm_sq_ellTwo_eq u).symm⟩
    have hconv := summable_prod_sub_mul_of_nonneg
      (f := fun k : ℤ => (tent L (k + 1) - tent L k) ^ 2)
      (g := fun n : ℤ => ‖u (n + 1)‖ ^ 2)
      (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
      hdiff_sum_f hu_shift.1
    have harg : ∀ m n : ℤ, n + 1 - m = (n - m) + 1 := fun m n => by ring
    simp_rw [harg]
    refine ⟨hconv.1, hconv.2.le.trans ?_⟩
    rw [hu_shift.2]
    exact mul_le_mul_of_nonneg_right (tent_diff_sq_tsum_le hL) (sq_nonneg _)
  have hdiff_sum_m : Summable (fun m : ℤ => ∑' n : ℤ,
      (tent L (n - 1 - m) - tent L (n - m)) ^ 2 * ‖u (n - 1)‖ ^ 2) ∧
      ∑' m : ℤ, (∑' n : ℤ, (tent L (n - 1 - m) - tent L (n - m)) ^ 2 * ‖u (n - 1)‖ ^ 2) ≤
        (2 / (L : ℝ)) * ‖u‖ ^ 2 := by
    have hu_shift : Summable (fun n : ℤ => ‖u (n - 1)‖ ^ 2) ∧
        ∑' n : ℤ, ‖u (n - 1)‖ ^ 2 = ‖u‖ ^ 2 := by
      let e : ℤ ≃ ℤ := Equiv.subRight 1
      exact ⟨(e.summable_iff (f := fun n => ‖u n‖ ^ 2)).mpr (summable_norm_sq_ellTwo u),
        (e.tsum_eq (fun n => ‖u n‖ ^ 2)).trans (norm_sq_ellTwo_eq u).symm⟩
    have hf_eq : ∀ k : ℤ, (tent L ((k + 1) - 1) - tent L (k + 1)) ^ 2 =
        (tent L (k + 1) - tent L k) ^ 2 := fun k => by
      have h1 : k + 1 - 1 = k := by ring
      rw [h1]; ring
    have hf_sum : Summable (fun k : ℤ => (tent L (k - 1) - tent L k) ^ 2) ∧
        ∑' k : ℤ, (tent L (k - 1) - tent L k) ^ 2 =
          ∑' k : ℤ, (tent L (k + 1) - tent L k) ^ 2 := by
      let e : ℤ ≃ ℤ := Equiv.addRight 1
      have hs : Summable fun k : ℤ => (tent L ((k + 1) - 1) - tent L (k + 1)) ^ 2 :=
        hdiff_sum_f.congr fun k => (hf_eq k).symm
      refine ⟨(e.summable_iff (f := fun k => (tent L (k - 1) - tent L k) ^ 2)).mp hs, ?_⟩
      rw [← e.tsum_eq (fun k => (tent L (k - 1) - tent L k) ^ 2)]
      exact tsum_congr fun k => by simpa [e] using hf_eq k
    have hconv := summable_prod_sub_mul_of_nonneg
      (f := fun k : ℤ => (tent L (k - 1) - tent L k) ^ 2)
      (g := fun n : ℤ => ‖u (n - 1)‖ ^ 2)
      (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
      hf_sum.1 hu_shift.1
    have harg : ∀ m n : ℤ, n - 1 - m = (n - m) - 1 := fun m n => by ring
    simp_rw [harg]
    refine ⟨hconv.1, hconv.2.le.trans ?_⟩
    rw [hf_sum.2, hu_shift.2]
    exact mul_le_mul_of_nonneg_right (tent_diff_sq_tsum_le hL) (sq_nonneg _)
  -- Pointwise sum in `n` for each `m`
  have hm_le : ∀ m : ℤ,
      ‖(H - z • 1) (tentMul L m u)‖ ^ 2 ≤
        3 * (‖tentMul L m ((H - z • 1) u)‖ ^ 2 +
          (∑' n : ℤ, (tent L (n + 1 - m) - tent L (n - m)) ^ 2 * ‖u (n + 1)‖ ^ 2) +
          (∑' n : ℤ, (tent L (n - 1 - m) - tent L (n - m)) ^ 2 * ‖u (n - 1)‖ ^ 2)) := by
    intro m
    rw [norm_sq_ellTwo_eq, norm_sq_ellTwo_eq]
    have h1 : Summable fun n : ℤ => (tent L (n - m)) ^ 2 * ‖(H - z • 1) u n‖ ^ 2 := by
      have := summable_norm_sq_ellTwo (tentMul L m ((H - z • 1) u))
      refine this.congr fun n => ?_
      simp [tentMul_apply, mul_pow, abs_of_nonneg (tent_nonneg L _)]
    have h2 : Summable fun n : ℤ =>
        (tent L (n + 1 - m) - tent L (n - m)) ^ 2 * ‖u (n + 1)‖ ^ 2 := by
      let e : ℤ ≃ ℤ := Equiv.addRight 1
      have hus : Summable fun n : ℤ => ‖u (n + 1)‖ ^ 2 :=
        (e.summable_iff (f := fun n => ‖u n‖ ^ 2)).mpr (summable_norm_sq_ellTwo u)
      refine (hus.mul_left ((1 / (L : ℝ)) ^ 2)).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
      have hbd := abs_tent_sub_succ_le hL (n - m)
      have harg : n + 1 - m = (n - m) + 1 := by ring
      rw [harg, ← sq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hbd 2) (sq_nonneg _)
    have h3 : Summable fun n : ℤ =>
        (tent L (n - 1 - m) - tent L (n - m)) ^ 2 * ‖u (n - 1)‖ ^ 2 := by
      let e : ℤ ≃ ℤ := Equiv.subRight 1
      have hus : Summable fun n : ℤ => ‖u (n - 1)‖ ^ 2 :=
        (e.summable_iff (f := fun n => ‖u n‖ ^ 2)).mpr (summable_norm_sq_ellTwo u)
      refine (hus.mul_left ((1 / (L : ℝ)) ^ 2)).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
      have hbd := abs_tent_sub_succ_le hL (n - 1 - m)
      have harg : (n - 1 - m) + 1 = n - m := by ring
      rw [harg] at hbd
      rw [← sq_abs, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hbd 2) (sq_nonneg _)
    have hsum_rhs : Summable fun n : ℤ =>
        3 * ((tent L (n - m)) ^ 2 * ‖(H - z • 1) u n‖ ^ 2 +
          (tent L (n + 1 - m) - tent L (n - m)) ^ 2 * ‖u (n + 1)‖ ^ 2 +
          (tent L (n - 1 - m) - tent L (n - m)) ^ 2 * ‖u (n - 1)‖ ^ 2) :=
      ((h1.add h2).add h3).mul_left 3
    have hle := Summable.tsum_le_tsum (hpt m) (summable_norm_sq_ellTwo _) hsum_rhs
    rw [tsum_mul_left, (h1.add h2).tsum_add h3, h1.tsum_add h2] at hle
    have htm : ∑' n : ℤ, (tent L (n - m)) ^ 2 * ‖(H - z • 1) u n‖ ^ 2 =
        ∑' n : ℤ, ‖tentMul L m ((H - z • 1) u) n‖ ^ 2 :=
      tsum_congr fun n => by
        simp [tentMul_apply, mul_pow, abs_of_nonneg (tent_nonneg L _)]
    rwa [htm] at hle
  -- Sum over `m : ℤ` and apply pigeonhole
  have hM_sum : Summable fun m : ℤ => ‖(H - z • 1) (tentMul L m u)‖ ^ 2 :=
    (((hHu_sum.add hdiff_sum_p.1).add hdiff_sum_m.1).mul_left 3).of_nonneg_of_le
      (fun _ => sq_nonneg _) hm_le
  have htot : ∑' m : ℤ, ‖(H - z • 1) (tentMul L m u)‖ ^ 2 ≤
      (2 * η + 10 / (L : ℝ)) ^ 2 * ∑' m : ℤ, ‖tentMul L m u‖ ^ 2 := by
    have h1 := Summable.tsum_le_tsum hm_le hM_sum
      (((hHu_sum.add hdiff_sum_p.1).add hdiff_sum_m.1).mul_left 3)
    rw [tsum_mul_left, (hHu_sum.add hdiff_sum_p.1).tsum_add hdiff_sum_m.1,
      hHu_sum.tsum_add hdiff_sum_p.1, hHu_eq] at h1
    have h2 : ‖(H - z • 1) u‖ ^ 2 ≤ η ^ 2 * ‖u‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) happrox 2
      simpa [mul_pow] using this
    have h3 : 3 * (C * ‖(H - z • 1) u‖ ^ 2 +
        (∑' m : ℤ, ∑' n : ℤ, (tent L (n + 1 - m) - tent L (n - m)) ^ 2 * ‖u (n + 1)‖ ^ 2) +
        (∑' m : ℤ, ∑' n : ℤ, (tent L (n - 1 - m) - tent L (n - m)) ^ 2 * ‖u (n - 1)‖ ^ 2)) ≤
        (3 * η ^ 2 + 96 / (L : ℝ) ^ 2) * (C * ‖u‖ ^ 2) := by
      have h12 : (12 / (L : ℝ)) ≤ (96 / (L : ℝ) ^ 2) * C := by
        have hsq : 12 / (L : ℝ) = (96 / (L : ℝ) ^ 2) * ((L : ℝ) / 8) := by
          field_simp [hLp.ne']; ring
        rw [hsq]
        exact mul_le_mul_of_nonneg_left hCL (by positivity)
      have h4 : 3 * (C * (η ^ 2 * ‖u‖ ^ 2) + (2 / (L : ℝ)) * ‖u‖ ^ 2 + (2 / (L : ℝ)) * ‖u‖ ^ 2) =
          3 * η ^ 2 * (C * ‖u‖ ^ 2) + (12 / (L : ℝ)) * ‖u‖ ^ 2 := by ring
      calc 3 * (C * ‖(H - z • 1) u‖ ^ 2 + _ + _)
          ≤ 3 * (C * (η ^ 2 * ‖u‖ ^ 2) + (2 / (L : ℝ)) * ‖u‖ ^ 2 + (2 / (L : ℝ)) * ‖u‖ ^ 2) := by
            have := hdiff_sum_p.2
            have := hdiff_sum_m.2
            nlinarith
        _ = 3 * η ^ 2 * (C * ‖u‖ ^ 2) + (12 / (L : ℝ)) * ‖u‖ ^ 2 := h4
        _ ≤ 3 * η ^ 2 * (C * ‖u‖ ^ 2) + ((96 / (L : ℝ) ^ 2) * C) * ‖u‖ ^ 2 := by
            gcongr
        _ = (3 * η ^ 2 + 96 / (L : ℝ) ^ 2) * (C * ‖u‖ ^ 2) := by ring
    have hcoeff : 3 * η ^ 2 + 96 / (L : ℝ) ^ 2 ≤ (2 * η + 10 / (L : ℝ)) ^ 2 := by
      have : (2 * η + 10 / (L : ℝ)) ^ 2 - (3 * η ^ 2 + 96 / (L : ℝ) ^ 2) =
          η ^ 2 + 40 * η / (L : ℝ) + 4 / (L : ℝ) ^ 2 := by ring
      nlinarith [sq_nonneg η, show (0 : ℝ) ≤ 40 * η / (L : ℝ) by positivity,
        show (0 : ℝ) ≤ 4 / (L : ℝ) ^ 2 by positivity]
    rw [hv_eq]
    exact h1.trans (h3.trans (mul_le_mul_of_nonneg_right hcoeff (by positivity)))
  -- Pigeonhole: if every nonzero `tentMul L m u` violated the bound, the total sum would be larger
  by_contra hno
  push Not at hno
  have hpos_rhs : 0 < ∑' m : ℤ, ‖tentMul L m u‖ ^ 2 := by
    rw [hv_eq]
    have : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    positivity
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℤ, tentMul L m₁ u ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑' m : ℤ, ‖tentMul L m u‖ ^ 2 = 0 := by
      simp [hall]
    linarith
  have hle_all : ∀ m : ℤ,
      (2 * η + 10 / (L : ℝ)) ^ 2 * ‖tentMul L m u‖ ^ 2 ≤ ‖(H - z • 1) (tentMul L m u)‖ ^ 2 := by
    intro m
    by_cases hm : tentMul L m u = 0
    · simp [hm]
    · have hgt := hno m hm
      have hsq := pow_le_pow_left₀ (by positivity) hgt.le 2
      simpa [mul_pow] using hsq
  have hlt_one : (2 * η + 10 / (L : ℝ)) ^ 2 * ‖tentMul L m₁ u‖ ^ 2 <
      ‖(H - z • 1) (tentMul L m₁ u)‖ ^ 2 := by
    have hgt := hno m₁ hm₁
    have hsq := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 2 ≠ 0)
    simpa [mul_pow] using hsq
  have hstrict : ∑' m : ℤ, (2 * η + 10 / (L : ℝ)) ^ 2 * ‖tentMul L m u‖ ^ 2 <
      ∑' m : ℤ, ‖(H - z • 1) (tentMul L m u)‖ ^ 2 :=
    Summable.tsum_lt_tsum (i := m₁) hle_all hlt_one (hv_sum.mul_left _) hM_sum
  rw [tsum_mul_left] at hstrict
  linarith

end TentLocalization

section HolderContinuity

/-- **Avron–van Mouche–Simon (1990) 1/2-Hölder spectral continuity.**
For all real `α, α', coupling, θ` and every `z ∈ spectrum ℂ (almostMathieuCLM α coupling θ)`,
there exist a phase `θ' : ℝ` and a spectral point `w ∈ spectrum ℂ (almostMathieuCLM α' coupling θ')`
satisfying `dist w z ≤ (10 + 8 * π * |coupling|) * √|α - α'|`. -/
public theorem exists_phase_mem_spectrum_dist_le_holder (α α' coupling θ : ℝ)
    {z : ℂ} (hz : z ∈ spectrum ℂ (almostMathieuCLM α coupling θ)) :
    ∃ (θ' : ℝ) (w : ℂ), w ∈ spectrum ℂ (almostMathieuCLM α' coupling θ') ∧
      dist w z ≤ (10 + 8 * Real.pi * |coupling|) * Real.sqrt |α - α'| := by
  by_cases heq : α = α'
  · subst heq
    exact ⟨θ, z, hz, by simp⟩
  have hdiff_pos : 0 < |α - α'| := abs_pos.mpr (sub_ne_zero.mpr heq)
  by_cases hbig : 1 ≤ |α - α'|
  · obtain ⟨w, hw⟩ := spectrum_almostMathieuCLM_nonempty α' coupling 0
    refine ⟨0, w, hw, ?_⟩
    have h1 : dist w z ≤ ‖w‖ + ‖z‖ := by
      rw [dist_eq_norm]; exact norm_sub_le w z
    have h2 : ‖w‖ ≤ 2 + 2 * |coupling| := norm_le_of_mem_spectrum_almostMathieuCLM hw
    have h3 : ‖z‖ ≤ 2 + 2 * |coupling| := norm_le_of_mem_spectrum_almostMathieuCLM hz
    have hsq : 1 ≤ Real.sqrt |α - α'| := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hbig
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hcoeff : 4 + 4 * |coupling| ≤ 10 + 8 * Real.pi * |coupling| := by
      nlinarith [abs_nonneg coupling]
    calc dist w z ≤ ‖w‖ + ‖z‖ := h1
      _ ≤ (2 + 2 * |coupling|) + (2 + 2 * |coupling|) := add_le_add h2 h3
      _ = 4 + 4 * |coupling| := by ring
      _ ≤ 10 + 8 * Real.pi * |coupling| := hcoeff
      _ = (10 + 8 * Real.pi * |coupling|) * 1 := (mul_one _).symm
      _ ≤ (10 + 8 * Real.pi * |coupling|) * Real.sqrt |α - α'| :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
  push Not at hbig
  set s : ℝ := Real.sqrt |α - α'|
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdiff_pos
  have hs_le1 : s ≤ 1 := by
    dsimp only [s]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hbig.le
  set L : ℕ := Nat.ceil s⁻¹
  have hs_inv_ge1 : 1 ≤ s⁻¹ := (one_le_inv₀ hs_pos).mpr hs_le1
  have hL_ge1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have := Nat.le_ceil s⁻¹
    rw [show Nat.ceil s⁻¹ = L from rfl, h0] at this
    simp at this
    linarith)
  have hL_ge : s⁻¹ ≤ (L : ℝ) := Nat.le_ceil s⁻¹
  have hL_le : (L : ℝ) ≤ 2 * s⁻¹ := by
    have hlt := Nat.ceil_lt_add_one (inv_nonneg.mpr hs_pos.le)
    change (L : ℝ) < s⁻¹ + 1 at hlt
    linarith
  have hL_inv : 10 / (L : ℝ) ≤ 10 * s := by
    have hLp : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    rw [div_le_iff₀ hLp]
    calc (10 : ℝ) = 10 * (s * s⁻¹) := by field_simp [hs_pos.ne']
      _ = (10 * s) * s⁻¹ := by ring
      _ ≤ (10 * s) * (L : ℝ) := mul_le_mul_of_nonneg_left hL_ge (by positivity)
  have hL_mul : 4 * Real.pi * |coupling| * (L : ℝ) * |α - α'| ≤ 8 * Real.pi * |coupling| * s := by
    have hsq : |α - α'| = s ^ 2 := (Real.sq_sqrt hdiff_pos.le).symm
    calc 4 * Real.pi * |coupling| * (L : ℝ) * |α - α'|
        ≤ 4 * Real.pi * |coupling| * (2 * s⁻¹) * s ^ 2 := by
          rw [hsq]; gcongr
      _ = 8 * Real.pi * |coupling| * s := by
          field_simp [hs_pos.ne']; ring
  -- For every `k : ℕ`, construct `θ_k ∈ [0, 1]` and `w_k ∈ σ(H_{α', λ, θ_k})` within
  -- `(2 / (k + 1) + (10 + 8 π |λ|) s)` of `z`
  have hseq : ∀ k : ℕ, ∃ (θk : ℝ) (wk : ℂ),
      θk ∈ Set.Icc (0 : ℝ) 1 ∧
      wk ∈ spectrum ℂ (almostMathieuCLM α' coupling θk) ∧
      dist wk z ≤ 2 / ((k : ℝ) + 1) + (10 + 8 * Real.pi * |coupling|) * s := by
    intro k
    set η : ℝ := 1 / ((k : ℝ) + 1)
    have hη_pos : 0 < η := by positivity
    obtain ⟨u, hu0, hu_approx⟩ :=
      exists_approx_eigen_of_mem_spectrum (isSelfAdjoint_almostMathieuCLM α coupling θ) hz hη_pos
    obtain ⟨m₀, hv0, hv_approx⟩ :=
      exists_tent_localized_approx_eigen hη_pos.le hL_ge1 hu0 hu_approx
    set v := tentMul L m₀ u
    set θ_raw : ℝ := θ + (m₀ : ℝ) * (α - α')
    set θk : ℝ := θ_raw - (⌊θ_raw⌋ : ℝ)
    have hθk_mem : θk ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg θ_raw, (Int.fract_lt_one θ_raw).le⟩
    have hHop_eq : almostMathieuCLM α' coupling θk = almostMathieuCLM α' coupling θ_raw := by
      have hraw : θ_raw = θk + ((⌊θ_raw⌋ : ℤ) : ℝ) := by dsimp only [θk]; ring
      rw [hraw, almostMathieuCLM_add_int]
    -- Bound `‖(H_{α', λ, θ_raw} - H_{α, λ, θ}) v‖ ≤ 4 π |λ| L |α - α'| ‖v‖`
    have hpot_diff : ‖(almostMathieuCLM α' coupling θ_raw - almostMathieuCLM α coupling θ) v‖ ≤
        4 * Real.pi * |coupling| * (L : ℝ) * |α - α'| * ‖v‖ := by
      have hpt : ∀ n : ℤ,
          ‖(almostMathieuCLM α' coupling θ_raw - almostMathieuCLM α coupling θ) v n‖ ^ 2 ≤
            (4 * Real.pi * |coupling| * (L : ℝ) * |α - α'|) ^ 2 * ‖v n‖ ^ 2 := by
        intro n
        have happly :
            (almostMathieuCLM α' coupling θ_raw - almostMathieuCLM α coupling θ) v n =
              ((almostMathieuPotential α' coupling θ_raw n -
                almostMathieuPotential α coupling θ n : ℝ) : ℂ) * v n := by
          change almostMathieuCLM α' coupling θ_raw v n - almostMathieuCLM α coupling θ v n = _
          simp only [almostMathieuCLM_apply, almostMathieuPotential]
          push_cast
          ring
        rw [happly, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        by_cases hvn : v n = 0
        · simp [hvn]
        have hnm_lt : |((n - m₀ : ℤ) : ℝ)| ≤ (L : ℝ) := by
          by_contra hgt
          push Not at hgt
          have hge : (L : ℤ) ≤ |n - m₀| := by
            have : (L : ℝ) < |((n - m₀ : ℤ) : ℝ)| := hgt
            have : (L : ℝ) ≤ |((n - m₀ : ℤ) : ℝ)| := this.le
            exact_mod_cast this
          have h0 : tent L (n - m₀) = 0 := tent_eq_zero_of_le hL_ge1 hge
          apply hvn
          simp [v, tentMul_apply, h0]
        have hcos : |almostMathieuPotential α' coupling θ_raw n -
            almostMathieuPotential α coupling θ n| ≤
            4 * Real.pi * |coupling| * (L : ℝ) * |α - α'| := by
          unfold almostMathieuPotential
          have hfac : 2 * coupling * Real.cos (2 * Real.pi * (θ_raw + (n : ℝ) * α')) -
              2 * coupling * Real.cos (2 * Real.pi * (θ + (n : ℝ) * α)) =
              2 * coupling * (Real.cos (2 * Real.pi * (θ_raw + (n : ℝ) * α')) -
                Real.cos (2 * Real.pi * (θ + (n : ℝ) * α))) := by ring
          rw [hfac, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hlip : |Real.cos (2 * Real.pi * (θ_raw + (n : ℝ) * α')) -
              Real.cos (2 * Real.pi * (θ + (n : ℝ) * α))| ≤
              |2 * Real.pi * (θ_raw + (n : ℝ) * α') - 2 * Real.pi * (θ + (n : ℝ) * α)| :=
            Real.abs_cos_sub_cos_le _ _
          have harg : 2 * Real.pi * (θ_raw + (n : ℝ) * α') - 2 * Real.pi * (θ + (n : ℝ) * α) =
              -(2 * Real.pi * ((n - m₀ : ℤ) : ℝ) * (α - α')) := by
            dsimp only [θ_raw]; push_cast; ring
          rw [harg, abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hlip
          calc 2 * |coupling| * |Real.cos _ - Real.cos _|
              ≤ 2 * |coupling| * (2 * Real.pi * |((n - m₀ : ℤ) : ℝ)| * |α - α'|) :=
                mul_le_mul_of_nonneg_left hlip (by positivity)
            _ ≤ 2 * |coupling| * (2 * Real.pi * (L : ℝ) * |α - α'|) := by gcongr
            _ = 4 * Real.pi * |coupling| * (L : ℝ) * |α - α'| := by ring
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) hcos 2) (sq_nonneg _)
      have hsq : ‖(almostMathieuCLM α' coupling θ_raw - almostMathieuCLM α coupling θ) v‖ ^ 2 ≤
          (4 * Real.pi * |coupling| * (L : ℝ) * |α - α'| * ‖v‖) ^ 2 := by
        rw [norm_sq_ellTwo_eq, mul_pow, norm_sq_ellTwo_eq, ← tsum_mul_left]
        exact Summable.tsum_le_tsum hpt (summable_norm_sq_ellTwo _)
          ((summable_norm_sq_ellTwo v).mul_left _)
      exact le_of_sq_le_sq hsq (by positivity)
    have htri : ‖(almostMathieuCLM α' coupling θk - z • 1) v‖ ≤
        (2 * η + (10 + 8 * Real.pi * |coupling|) * s) * ‖v‖ := by
      rw [hHop_eq]
      have hsplit : (almostMathieuCLM α' coupling θ_raw - z • 1) v =
          (almostMathieuCLM α' coupling θ_raw - almostMathieuCLM α coupling θ) v +
          (almostMathieuCLM α coupling θ - z • 1) v := by
        simp [sub_apply]
      rw [hsplit]
      calc ‖(almostMathieuCLM α' coupling θ_raw - almostMathieuCLM α coupling θ) v +
              (almostMathieuCLM α coupling θ - z • 1) v‖
          ≤ ‖(almostMathieuCLM α' coupling θ_raw - almostMathieuCLM α coupling θ) v‖ +
              ‖(almostMathieuCLM α coupling θ - z • 1) v‖ := norm_add_le _ _
        _ ≤ 4 * Real.pi * |coupling| * (L : ℝ) * |α - α'| * ‖v‖ +
              (2 * η + 10 / (L : ℝ)) * ‖v‖ := add_le_add hpot_diff hv_approx
        _ = (2 * η + 10 / (L : ℝ) + 4 * Real.pi * |coupling| * (L : ℝ) * |α - α'|) * ‖v‖ := by
            ring
        _ ≤ (2 * η + (10 + 8 * Real.pi * |coupling|) * s) * ‖v‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            linarith
    obtain ⟨wk, hwk, hdist⟩ := exists_mem_spectrum_dist_le_of_approx_eigen
      (isSelfAdjoint_almostMathieuCLM α' coupling θk) hv0 htri
    refine ⟨θk, wk, hθk_mem, hwk, ?_⟩
    rw [dist_comm]
    rw [show (2 : ℝ) * η = 2 / ((k : ℝ) + 1) by dsimp only [η]; ring] at hdist
    exact hdist
  choose θs ws hθs_mem hws_mem hws_dist using hseq
  -- Pass to a convergent subsequence of `(θs k, ws k)` in the compact set `[0, 1] × closedBall 0 M`
  set M : ℝ := 2 + 2 * |coupling|
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) M) :=
    isCompact_Icc.prod (isCompact_closedBall 0 M)
  have hmem_pair : ∀ k : ℕ, (θs k, ws k) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) M :=
    fun k => ⟨hθs_mem k, by
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact norm_le_of_mem_spectrum_almostMathieuCLM (hws_mem k)⟩
  obtain ⟨⟨θ_lim, w_lim⟩, -, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq hmem_pair
  have hθ_tend : Tendsto (θs ∘ φ) atTop (𝓝 θ_lim) := (continuous_fst.tendsto _).comp hφ_tend
  have hw_tend : Tendsto (ws ∘ φ) atTop (𝓝 w_lim) := (continuous_snd.tendsto _).comp hφ_tend
  -- Show `w_lim ∈ spectrum ℂ (almostMathieuCLM α' coupling θ_lim)`
  have hw_lim_mem : w_lim ∈ spectrum ℂ (almostMathieuCLM α' coupling θ_lim) := by
    by_contra hnot
    have hunit : IsUnit (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) w_lim -
        almostMathieuCLM α' coupling θ_lim) := by
      rwa [spectrum.mem_iff, not_not] at hnot
    have hopen : IsOpen {T : EllTwo →L[ℂ] EllTwo | IsUnit T} := Units.isOpen
    have htend_op : Tendsto (fun k : ℕ =>
        algebraMap ℂ (EllTwo →L[ℂ] EllTwo) (ws (φ k)) -
          almostMathieuCLM α' coupling (θs (φ k))) atTop
        (𝓝 (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) w_lim -
          almostMathieuCLM α' coupling θ_lim)) := by
      have h1 : Tendsto (fun k : ℕ => algebraMap ℂ (EllTwo →L[ℂ] EllTwo) (ws (φ k))) atTop
          (𝓝 (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) w_lim)) := by
        have hcont : Continuous (algebraMap ℂ (EllTwo →L[ℂ] EllTwo)) := by
          have : (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) : ℂ → (EllTwo →L[ℂ] EllTwo)) =
              fun c => c • (1 : EllTwo →L[ℂ] EllTwo) := funext fun c =>
            Algebra.algebraMap_eq_smul_one c
          rw [this]
          fun_prop
        exact (hcont.tendsto _).comp hw_tend
      have h2 : Tendsto (fun k : ℕ => almostMathieuCLM α' coupling (θs (φ k))) atTop
          (𝓝 (almostMathieuCLM α' coupling θ_lim)) :=
        ((continuous_almostMathieuCLM_phase α' coupling).tendsto _).comp hθ_tend
      exact h1.sub h2
    have hev := (hopen.mem_nhds hunit) |> htend_op.eventually
    obtain ⟨k, hk⟩ := hev.exists
    exact (spectrum.mem_iff.mp (hws_mem (φ k))) hk
  -- Pass the distance bound to the limit
  have hdist_lim : dist w_lim z ≤ (10 + 8 * Real.pi * |coupling|) * s := by
    have ht1 : Tendsto (fun k : ℕ => dist (ws (φ k)) z) atTop (𝓝 (dist w_lim z)) :=
      ((continuous_id.dist continuous_const).tendsto _).comp hw_tend
    have ht2 : Tendsto (fun k : ℕ => 2 / ((φ k : ℝ) + 1) + (10 + 8 * Real.pi * |coupling|) * s)
        atTop (𝓝 (0 + (10 + 8 * Real.pi * |coupling|) * s)) := by
      refine Filter.Tendsto.add ?_ tendsto_const_nhds
      have hφ_top : Tendsto (fun k : ℕ => (φ k : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hφ_top
    rw [zero_add] at ht2
    exact le_of_tendsto_of_tendsto ht1 ht2 (Filter.Eventually.of_forall fun k => hws_dist (φ k))
  exact ⟨θ_lim, w_lim, hw_lim_mem, hdist_lim⟩

/-- **Phase-free 1/2-Hölder continuity at irrational target frequency.** When `α'` is irrational,
phase independence removes the phase quantifier `θ'`. -/
public theorem exists_mem_spectrum_dist_le_holder_of_irrational (α : ℝ) {α' : ℝ}
    (hα' : Irrational α') (coupling θ θ' : ℝ)
    {z : ℂ} (hz : z ∈ spectrum ℂ (almostMathieuCLM α coupling θ)) :
    ∃ w ∈ spectrum ℂ (almostMathieuCLM α' coupling θ'),
      dist w z ≤ (10 + 8 * Real.pi * |coupling|) * Real.sqrt |α - α'| := by
  obtain ⟨θ₀, w, hw, hdist⟩ := exists_phase_mem_spectrum_dist_le_holder α α' coupling θ hz
  rw [spectrum_almostMathieuCLM_eq_of_irrational hα' coupling θ₀ θ'] at hw
  exact ⟨w, hw, hdist⟩

end HolderContinuity

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
