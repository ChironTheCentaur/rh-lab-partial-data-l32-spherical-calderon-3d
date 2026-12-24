/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuChambersBridge
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuChiralRational
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuSingularHolder

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full Critical (`|λ| = 1`) Ten Martini Theorem and Zero-Measure Spectrum

This module combines:
1. Chiral gauge equivalence (`spectrum_critical_eq_union_chiral_of_irrational` from
   `AlmostMathieuChiralGauge`),
2. Odd-`q` Chiral Chambers rational `4π/q` interval covering
   (`exists_chiral_rational_interval_cover_int` from `AlmostMathieuChiralRational`),
3. Elementary odd-denominator Dirichlet approximation + uniform Weyl ergodic weighted-tent
   `o(1/q)` spectral continuity (`exists_odd_rational_chiral_approx` from
   `AlmostMathieuSingularHolder`), and
4. Perfectness and topological bridge (`exists_ten_martini_nonempty_compact_perfect`,
   `isTotallyDisconnected_of_volume_real_eq_zero` from `AlmostMathieuChambersBridge`),

to prove that for **every** irrational frequency `α`, critical coupling `|λ| = 1`, and **every**
phase `θ : ℝ`:
* the real spectrum of `almostMathieuCLM α λ θ` has **Lebesgue measure zero**
  (`volume_real_spectrum_critical_abs_one_eq_zero`, proving the critical Aubry–André–Last–Avila–
  Krikorian measure-zero conjecture for ALL irrational `α`), and
* the spectrum of `almostMathieuCLM α λ θ` is a **Cantor set**: nonempty, compact, perfect, and
  totally disconnected (`critical_ten_martini`).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

open MeasureTheory

/-- Negating the coupling is equivalent to shifting the phase by `1 / 2`:
`almostMathieuCLM α (-coupling) θ = almostMathieuCLM α coupling (θ + 1 / 2)`. -/
public theorem almostMathieuCLM_neg_coupling (α coupling θ : ℝ) :
    almostMathieuCLM α (-coupling) θ = almostMathieuCLM α coupling (θ + 1 / 2) := by
  ext u n
  simp only [almostMathieuCLM_apply]
  congr 1
  congr 1
  have harg : 2 * Real.pi * (θ + 1 / 2 + (n : ℝ) * α) =
      2 * Real.pi * (θ + (n : ℝ) * α) + Real.pi := by ring
  rw [harg, Real.cos_add_pi]
  push_cast; ring

/-- **Zero Lebesgue measure of the critical almost Mathieu spectrum (`λ = 1`):**
For every irrational `α : ℝ` and every phase `θ : ℝ`, the real spectrum
`{E : ℝ | (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM α 1 θ)}` has Lebesgue measure `0`. -/
public theorem volume_real_spectrum_critical_eq_zero {α : ℝ} (hα : Irrational α) (θ : ℝ) :
    volume {E : ℝ | (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM α 1 θ)} = 0 := by
  set S : Set ℝ := {E : ℝ | (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM α 1 θ)}
  have hβ : Irrational (α / 2) := hα.div_natCast (by norm_num : (2 : ℕ) ≠ 0)
  suffices hle : ∀ ε : ℝ, 0 < ε → volume S ≤ ENNReal.ofReal ε by
    by_contra hne
    have hfin : volume S < ⊤ := (hle 1 zero_lt_one).trans_lt ENNReal.ofReal_lt_top
    set r : ℝ := (volume S).toReal
    have hr_pos : 0 < r := ENNReal.toReal_pos hne hfin.ne
    have h1 := hle (r / 2) (by positivity)
    have h2 : ENNReal.ofReal r = volume S := ENNReal.ofReal_toReal hfin.ne
    rw [← h2] at h1
    have h3 : r ≤ r / 2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
    linarith
  intro ε hε
  obtain ⟨p, q, δ, hq3, hodd, hcop, hδ_pos, htot_lt, happrox⟩ :=
    exists_odd_rational_chiral_approx hβ hε
  obtain ⟨a, b, hab, hlen, hcov⟩ := exists_chiral_rational_interval_cover_int hq3 hodd hcop
  have hsub : S ⊆ ⋃ j : Fin q, Set.Icc (a j - δ) (b j + δ) := by
    intro E hE
    have hE_chiral : (E : ℂ) ∈ ⋃ θ₁ : ℝ, spectrum ℂ (chiralMathieuCLM (α / 2) θ₁) := by
      rwa [← spectrum_critical_eq_union_chiral_of_irrational hα θ]
    obtain ⟨θ₁, hE₁⟩ := Set.mem_iUnion.mp hE_chiral
    obtain ⟨θ', w, hw_mem, hw_dist⟩ := happrox θ₁ (E : ℂ) hE₁
    have hw_im : w.im = 0 :=
      (isSelfAdjoint_chiralMathieuCLM ((p : ℝ) / (q : ℝ)) θ').im_eq_zero_of_mem_spectrum hw_mem
    have hw_eq : w = (w.re : ℂ) := Complex.ext rfl (by simpa using hw_im)
    have hw_mem' : (w.re : ℂ) ∈ spectrum ℂ (chiralMathieuCLM ((p : ℝ) / (q : ℝ)) θ') :=
      hw_eq ▸ hw_mem
    obtain ⟨j, hj⟩ := hcov θ' w.re hw_mem'
    have hEdist : |E - w.re| ≤ δ := by
      have h1 : |E - w.re| = dist (E : ℂ) (w.re : ℂ) := by
        rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [h1, ← hw_eq]
      exact hw_dist
    rw [abs_le] at hEdist
    exact Set.mem_iUnion.mpr ⟨j, by linarith [hj.1], by linarith [hj.2]⟩
  calc volume S
      ≤ volume (⋃ j : Fin q, Set.Icc (a j - δ) (b j + δ)) := measure_mono hsub
    _ ≤ ∑ j : Fin q, volume (Set.Icc (a j - δ) (b j + δ)) := measure_iUnion_fintype_le _ _
    _ = ∑ j : Fin q, ENNReal.ofReal ((b j + δ) - (a j - δ)) := by
        simp only [Real.volume_Icc]
    _ = ENNReal.ofReal (∑ j : Fin q, ((b j + δ) - (a j - δ))) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ => by linarith [hab j]]
    _ = ENNReal.ofReal ((∑ j : Fin q, (b j - a j)) + 2 * (q : ℝ) * δ) := by
        congr 1
        have hrew : ∀ j : Fin q, (b j + δ) - (a j - δ) = (b j - a j) + 2 * δ := fun j => by ring
        simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)

/-- **Zero Lebesgue measure of the critical almost Mathieu spectrum (`|λ| = 1`):**
Holds for BOTH `coupling = 1` and `coupling = -1`, every irrational `α`, and every phase `θ`. -/
public theorem volume_real_spectrum_critical_abs_one_eq_zero {α coupling : ℝ} (hα : Irrational α)
    (hc : |coupling| = 1) (θ : ℝ) :
    volume {E : ℝ | (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM α coupling θ)} = 0 := by
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hc with rfl | rfl
  · exact volume_real_spectrum_critical_eq_zero hα θ
  · rw [show (-1 : ℝ) = -(1 : ℝ) by rfl, almostMathieuCLM_neg_coupling]
    exact volume_real_spectrum_critical_eq_zero hα (θ + 1 / 2)

/-- **Total disconnectedness of the critical almost Mathieu spectrum (`|λ| = 1`):**
For every irrational `α`, every `|coupling| = 1`, and every phase `θ : ℝ`, the spectrum of
`almostMathieuCLM α coupling θ` is totally disconnected. -/
public theorem isTotallyDisconnected_spectrum_critical {α coupling : ℝ} (hα : Irrational α)
    (hc : |coupling| = 1) (θ : ℝ) :
    IsTotallyDisconnected (spectrum ℂ (almostMathieuCLM α coupling θ)) :=
  isTotallyDisconnected_of_volume_real_eq_zero
    (fun _ hz => (isSelfAdjoint_almostMathieuCLM α coupling θ).im_eq_zero_of_mem_spectrum hz)
    (volume_real_spectrum_critical_abs_one_eq_zero hα hc θ)

/-- **Full Critical Ten Martini Theorem (`|λ| = 1`, ALL irrational `α`, ALL `θ`):**
For every irrational `α`, critical coupling `|coupling| = 1`, and phase `θ : ℝ`, there exists an
almost Mathieu operator `H` whose spectrum is a zero-measure Cantor set (nonempty, compact,
perfect, totally disconnected, with zero real Lebesgue measure). -/
public theorem critical_ten_martini {α coupling : ℝ} (hα : Irrational α) (hc : |coupling| = 1)
    (θ : ℝ) :
    ∃ H : EllTwo →L[ℂ] EllTwo,
      MathlibExt.Analysis.AlmostMathieu.IsAlmostMathieuOperator α coupling θ H ∧
        (spectrum ℂ H).Nonempty ∧
        IsCompact (spectrum ℂ H) ∧
        Perfect (spectrum ℂ H) ∧
        IsTotallyDisconnected (spectrum ℂ H) ∧
        volume {E : ℝ | (E : ℂ) ∈ spectrum ℂ H} = 0 :=
  ⟨almostMathieuCLM α coupling θ,
   isAlmostMathieuOperator_almostMathieuCLM α coupling θ,
   spectrum_almostMathieuCLM_nonempty α coupling θ,
   isCompact_spectrum_almostMathieuCLM α coupling θ,
   perfect_spectrum_almostMathieuCLM_of_irrational hα coupling θ,
   isTotallyDisconnected_spectrum_critical hα hc θ,
   volume_real_spectrum_critical_abs_one_eq_zero hα hc θ⟩

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
