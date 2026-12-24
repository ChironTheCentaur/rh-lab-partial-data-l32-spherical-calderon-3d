/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import MathlibExt.Analysis.AlmostMathieu.Basic
public import MathlibExt.Analysis.AlmostMathieu.ChambersAubry
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuDifferenceEq
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuPerfect

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bridge Between Almost Mathieu Operators, Perfectness, and Chambers' Formula

This module connects the two Pillar #6 Almost Mathieu developments
(`MathlibExt.Analysis.AlmostMathieu` with `chambers_formula` and
`MathlibExt.Analysis.InnerProductSpace.AlmostMathieu` with spectral symmetry, Wronskian
simplicity, Aubry duality, Schnol's bounded-solution criterion, and perfectness) and establishes
the core topological, measure-theoretic, and rational Bloch–Chambers bridges toward the
Avila–Jitomirskaya Ten Martini theorem:

1. **Operator identification (`almostMathieuCLM_eq_almostMathieuOp`):** `almostMathieuCLM α λ θ`
   and `almostMathieuOp α λ θ` are identical bounded linear operators on `ℓ²(ℤ, ℂ)`.
2. **Four of five Ten Martini clauses (`exists_ten_martini_nonempty_compact_perfect`):** for every
   irrational `α` and all `λ, θ : ℝ`, there exists `H` satisfying `IsAlmostMathieuOperator α λ θ H`
   whose spectrum is nonempty, compact, and perfect.
3. **Total disconnectedness criteria (`isTotallyDisconnected_of_dense_real_compl`,
   `isTotallyDisconnected_of_volume_real_eq_zero`):** a real subset `S ⊆ ℂ` is totally disconnected
   whenever its real complement is dense in `ℝ`, and in particular whenever its real slice has
   Lebesgue measure zero.
4. **Floquet Hermiticity and Bloch–Chambers spectral inclusion (`isHermitian_floquetMatrix`,
   `mem_spectrum_almostMathieuCLM_of_floquet_eigen`,
   `mem_spectrum_almostMathieuCLM_of_chambersQ_le_two`):** every real eigenvalue of
   `floquetMatrix q p λ θ κ` lies in the infinite-volume spectrum `σ(H_{p/q, λ, θ})` via
   quasi-periodic Bloch waves and Schnol's criterion
   (`mem_spectrum_almostMathieuCLM_of_bounded_solution`), so every real energy `E` satisfying
   `|Q_{q,p,λ}(E) - 2λ^q cos(2πqθ)| ≤ 2` belongs to `σ(H_{p/q, λ, θ})`.
-/

@[expose] public section

open Complex MeasureTheory Matrix

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

section OperatorBridge

/-- `almostMathieuCLM` and `MathlibExt.Analysis.AlmostMathieu.almostMathieuOp` coincide as
bounded linear operators on `ℓ²(ℤ, ℂ)`. -/
public theorem almostMathieuCLM_eq_almostMathieuOp (α coupling θ : ℝ) :
    almostMathieuCLM α coupling θ =
      MathlibExt.Analysis.AlmostMathieu.almostMathieuOp α coupling θ := by
  ext u n
  rw [almostMathieuCLM_apply, MathlibExt.Analysis.AlmostMathieu.almostMathieuOp_apply]
  rfl

/-- `almostMathieuCLM α coupling θ` satisfies `IsAlmostMathieuOperator α coupling θ`. -/
public theorem isAlmostMathieuOperator_almostMathieuCLM (α coupling θ : ℝ) :
    MathlibExt.Analysis.AlmostMathieu.IsAlmostMathieuOperator α coupling θ
      (almostMathieuCLM α coupling θ) := by
  rw [almostMathieuCLM_eq_almostMathieuOp]
  exact MathlibExt.Analysis.AlmostMathieu.isAlmostMathieuOperator_almostMathieuOp α coupling θ

/-- **Four of five Ten Martini clauses:** for every irrational `α` and all `coupling, θ : ℝ`,
there exists an almost Mathieu operator `H` whose spectrum is nonempty, compact, and perfect. -/
public theorem exists_ten_martini_nonempty_compact_perfect {α : ℝ} (hα : Irrational α)
    (coupling θ : ℝ) :
    ∃ H : EllTwo →L[ℂ] EllTwo,
      MathlibExt.Analysis.AlmostMathieu.IsAlmostMathieuOperator α coupling θ H ∧
        (spectrum ℂ H).Nonempty ∧
        IsCompact (spectrum ℂ H) ∧
        Perfect (spectrum ℂ H) :=
  ⟨almostMathieuCLM α coupling θ,
   isAlmostMathieuOperator_almostMathieuCLM α coupling θ,
   spectrum_almostMathieuCLM_nonempty α coupling θ,
   isCompact_spectrum_almostMathieuCLM α coupling θ,
   perfect_spectrum_almostMathieuCLM_of_irrational hα coupling θ⟩

end OperatorBridge

section TotalDisconnectedness

/-- A subset `S ⊆ ℂ` contained in the real axis whose real complement `{E : ℝ | (E : ℂ) ∉ S}` is
dense in `ℝ` is totally disconnected. -/
public theorem isTotallyDisconnected_of_dense_real_compl {S : Set ℂ}
    (hreal : ∀ z ∈ S, z.im = 0)
    (hdense : Dense {E : ℝ | (E : ℂ) ∉ S}) :
    IsTotallyDisconnected S := by
  intro C hCS hCconn z₁ hz₁ z₂ hz₂
  by_contra hne
  have hz₁_im : z₁.im = 0 := hreal z₁ (hCS hz₁)
  have hz₂_im : z₂.im = 0 := hreal z₂ (hCS hz₂)
  have hre_ne : z₁.re ≠ z₂.re := by
    intro hre
    apply hne
    exact Complex.ext hre (hz₁_im.trans hz₂_im.symm)
  have hre_conn : IsPreconnected (Complex.re '' C) :=
    hCconn.image Complex.re Complex.continuous_re.continuousOn
  have hgap : ∀ a b : ℝ, a < b → a ∈ Complex.re '' C → b ∈ Complex.re '' C → False := by
    intro a b hab ha hb
    obtain ⟨E, hE_Ioo, hE_notS⟩ :=
      hdense.inter_open_nonempty (Set.Ioo a b) isOpen_Ioo ⟨(a + b) / 2, by linarith, by linarith⟩
    have hE_mem : E ∈ Complex.re '' C :=
      hre_conn.Icc_subset ha hb ⟨hE_Ioo.1.le, hE_Ioo.2.le⟩
    obtain ⟨w, hwC, hwre⟩ := hE_mem
    have hw_eq : w = (E : ℂ) := Complex.ext (by simp [hwre]) (by simp [hreal w (hCS hwC)])
    exact hE_notS (hw_eq ▸ hCS hwC)
  rcases lt_or_gt_of_ne hre_ne with hlt | hgt
  · exact hgap z₁.re z₂.re hlt ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
  · exact hgap z₂.re z₁.re hgt ⟨z₂, hz₂, rfl⟩ ⟨z₁, hz₁, rfl⟩

/-- A subset `S ⊆ ℂ` contained in the real axis whose real slice `{E : ℝ | (E : ℂ) ∈ S}` has
Lebesgue measure zero is totally disconnected. -/
public theorem isTotallyDisconnected_of_volume_real_eq_zero {S : Set ℂ}
    (hreal : ∀ z ∈ S, z.im = 0)
    (hvol : volume {E : ℝ | (E : ℂ) ∈ S} = 0) :
    IsTotallyDisconnected S := by
  refine isTotallyDisconnected_of_dense_real_compl hreal ?_
  rw [dense_iff_inter_open]
  intro U hU hUne
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  have hsub : U ⊆ {E : ℝ | (E : ℂ) ∈ S} := by
    intro E hEU
    by_contra hnotS
    have hmem : E ∈ U ∩ {E : ℝ | (E : ℂ) ∉ S} := ⟨hEU, hnotS⟩
    rw [hdisj] at hmem
    exact hmem
  have hpos : 0 < volume U := hU.measure_pos volume hUne
  have hle : volume U ≤ 0 := (measure_mono hsub).trans (le_of_eq hvol)
  exact not_lt_of_ge hle hpos

end TotalDisconnectedness

section FloquetChambersBridge

open MathlibExt.Analysis.AlmostMathieu

/-- The Floquet matrix `floquetMatrix q p coupling θ κ` is Hermitian for all real parameters. -/
public theorem isHermitian_floquetMatrix (q p : ℕ) [NeZero q] (coupling θ κ : ℝ) :
    (floquetMatrix q p coupling θ κ).IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply, floquetMatrix, Matrix.of_apply, star_add]
  have h1 : star (if k = j then
      ((2 * coupling * Real.cos (2 * Real.pi * (θ + ((k : ℕ) : ℝ) * p / q)) : ℝ) : ℂ)
      else 0) =
      if j = k then
        ((2 * coupling * Real.cos (2 * Real.pi * (θ + ((j : ℕ) : ℝ) * p / q)) : ℝ) : ℂ)
      else 0 := by
    by_cases h : j = k
    · subst h
      simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
    · have h' : k ≠ j := Ne.symm h
      simp [h, h']
  have h2 : star (if j = k + 1 then Complex.exp (2 * Real.pi * I * κ) else 0) =
      if k = j - 1 then Complex.exp (-(2 * Real.pi * I * κ)) else 0 := by
    have hiff : j = k + 1 ↔ k = j - 1 := by
      constructor <;> intro h <;> simp [h]
    by_cases h : j = k + 1
    · have h' : k = j - 1 := hiff.mp h
      rw [ite_eq_left h, ite_eq_left h', Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp [Complex.conj_ofReal, map_ofNat]
    · have h' : k ≠ j - 1 := fun hc => h (hiff.mpr hc)
      rw [ite_eq_right h, ite_eq_right h', star_zero]
  have h3 : star (if j = k - 1 then Complex.exp (-(2 * Real.pi * I * κ)) else 0) =
      if k = j + 1 then Complex.exp (2 * Real.pi * I * κ) else 0 := by
    have hiff : j = k - 1 ↔ k = j + 1 := by
      constructor <;> intro h <;> simp [h]
    by_cases h : j = k - 1
    · have h' : k = j + 1 := hiff.mp h
      rw [ite_eq_left h, ite_eq_left h', Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp [Complex.conj_ofReal, map_ofNat]
    · have h' : k ≠ j + 1 := fun hc => h (hiff.mpr hc)
      rw [ite_eq_right h, ite_eq_right h', star_zero]
  rw [h1, h2, h3]
  ring

private def modFin (q : ℕ) [NeZero q] (n : ℤ) : Fin q :=
  ⟨(n % (q : ℤ)).toNat, by
    have hq : 0 < (q : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hnn : 0 ≤ n % (q : ℤ) := Int.emod_nonneg n hq.ne'
    have hlt : n % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos n hq
    omega⟩

private theorem modFin_add_one (q : ℕ) [NeZero q] (n : ℤ) :
    modFin q (n + 1) = modFin q n + 1 := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  ext
  simp only [modFin, Fin.val_add, Fin.val_one']
  have h1 : 0 ≤ n % (q : ℤ) := Int.emod_nonneg n hqZ.ne'
  have h2 : 0 ≤ (n + 1) % (q : ℤ) := Int.emod_nonneg (n + 1) hqZ.ne'
  have hmod : ((n + 1) % (q : ℤ)) = ((n % (q : ℤ)) + 1 % (q : ℤ)) % (q : ℤ) := by
    rw [Int.add_emod]
  have hcast : (((n % (q : ℤ)).toNat + 1 % q) % q : ℤ) =
      ((n % (q : ℤ)) + 1 % (q : ℤ)) % (q : ℤ) := by
    rw [Int.toNat_of_nonneg h1]
  zify [h2]
  rw [Int.toNat_of_nonneg h2, hmod, ← hcast]

private theorem modFin_sub_one (q : ℕ) [NeZero q] (n : ℤ) :
    modFin q (n - 1) = modFin q n - 1 := by
  have h := modFin_add_one q (n - 1)
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

private theorem modFin_natCast (q : ℕ) [NeZero q] (j : Fin q) :
    modFin q (j : ℤ) = j := by
  ext
  simp only [modFin]
  have hlt : ((j : ℕ) : ℤ) < (q : ℤ) := by exact_mod_cast j.isLt
  have hnn : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := Nat.cast_nonneg _
  rw [Int.emod_eq_of_lt hnn hlt]
  exact Int.toNat_natCast j.val

private theorem cos_potential_modFin (q p : ℕ) [NeZero q] (θ : ℝ) (n : ℤ) :
    Real.cos (2 * Real.pi * (θ + (n : ℝ) * ((p : ℝ) / (q : ℝ)))) =
      Real.cos (2 * Real.pi * (θ + ((modFin q n : ℕ) : ℝ) * (p : ℝ) / (q : ℝ))) := by
  have hq : (0 : ℤ) < (q : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hnn : 0 ≤ n % (q : ℤ) := Int.emod_nonneg n hq.ne'
  have hdiv : n = (q : ℤ) * (n / (q : ℤ)) + (n % (q : ℤ)) := (Int.mul_ediv_add_emod n q).symm
  have hmod : ((modFin q n : ℕ) : ℤ) = n % (q : ℤ) := by
    simp only [modFin]
    exact Int.toNat_of_nonneg hnn
  have hdiff : (n : ℝ) = ((q : ℝ) * ((n / (q : ℤ) : ℤ) : ℝ)) + ((modFin q n : ℕ) : ℝ) := by
    exact_mod_cast (hmod ▸ hdiv)
  have harg : 2 * Real.pi * (θ + (n : ℝ) * ((p : ℝ) / (q : ℝ))) =
      2 * Real.pi * (θ + ((modFin q n : ℕ) : ℝ) * (p : ℝ) / (q : ℝ)) +
        (((n / (q : ℤ)) * (p : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hdiff]
    push_cast
    field_simp [hqR]
    ring
  rw [harg, Real.cos_add_int_mul_two_pi]

/-- **Bloch–Floquet spectral inclusion:** every real eigenvalue `E` of
`floquetMatrix q p coupling θ κ` lies in the spectrum of the infinite-volume operator
`almostMathieuCLM (p / q) coupling θ`. -/
public theorem mem_spectrum_almostMathieuCLM_of_floquet_eigen (q p : ℕ) [NeZero q]
    (coupling θ κ E : ℝ) {v : Fin q → ℂ} (hv0 : v ≠ 0)
    (heig : floquetMatrix q p coupling θ κ *ᵥ v = (E : ℂ) • v) :
    (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM ((p : ℝ) / (q : ℝ)) coupling θ) := by
  let u : ℤ → ℂ := fun n =>
    Complex.exp (2 * Real.pi * I * (n : ℂ) * (κ : ℂ)) * v (modFin q n)
  have hrec : ∀ n : ℤ,
      u (n + 1) + u (n - 1) +
        (almostMathieuPotential ((p : ℝ) / (q : ℝ)) coupling θ n : ℂ) * u n =
      (E : ℂ) * u n := by
    intro n
    set j := modFin q n
    have hj_row := congrFun heig j
    simp only [Matrix.mulVec, dotProduct, floquetMatrix, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, add_mul, Finset.sum_add_distrib] at hj_row
    have hs1 : ∑ k : Fin q,
        (if j = k then
          ((2 * coupling * Real.cos (2 * Real.pi * (θ + ((j : ℕ) : ℝ) * p / q)) : ℝ) : ℂ)
        else 0) * v k =
        ((2 * coupling * Real.cos (2 * Real.pi * (θ + ((j : ℕ) : ℝ) * p / q)) : ℝ) : ℂ) * v j := by
      simp [ite_mul, zero_mul]
    have hs2 : ∑ k : Fin q,
        (if k = j + 1 then Complex.exp (2 * Real.pi * I * κ) else 0) * v k =
        Complex.exp (2 * Real.pi * I * κ) * v (j + 1) := by
      simp [ite_mul, zero_mul]
    have hs3 : ∑ k : Fin q,
        (if k = j - 1 then Complex.exp (-(2 * Real.pi * I * κ)) else 0) * v k =
        Complex.exp (-(2 * Real.pi * I * κ)) * v (j - 1) := by
      simp [ite_mul, zero_mul]
    rw [hs1, hs2, hs3] at hj_row
    have hexp_p : Complex.exp (2 * Real.pi * I * ((n + 1 : ℤ) : ℂ) * (κ : ℂ)) =
        Complex.exp (2 * Real.pi * I * (n : ℂ) * (κ : ℂ)) * Complex.exp (2 * Real.pi * I * κ) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have hexp_m : Complex.exp (2 * Real.pi * I * ((n - 1 : ℤ) : ℂ) * (κ : ℂ)) =
        Complex.exp (2 * Real.pi * I * (n : ℂ) * (κ : ℂ)) *
          Complex.exp (-(2 * Real.pi * I * κ)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have hV : (almostMathieuPotential ((p : ℝ) / (q : ℝ)) coupling θ n : ℂ) =
        ((2 * coupling * Real.cos (2 * Real.pi * (θ + ((j : ℕ) : ℝ) * p / q)) : ℝ) : ℂ) := by
      simp only [almostMathieuPotential]
      congr 2
      exact cos_potential_modFin q p θ n
    simp only [u, modFin_add_one, modFin_sub_one, hexp_p, hexp_m, hV]
    linear_combination Complex.exp (2 * Real.pi * I * (n : ℂ) * (κ : ℂ)) * hj_row
  have hB : ∃ B : ℝ, ∀ n : ℤ, ‖u n‖ ≤ B := by
    refine ⟨∑ j : Fin q, ‖v j‖, fun n => ?_⟩
    have hexp_norm : ‖Complex.exp (2 * Real.pi * I * (n : ℂ) * (κ : ℂ))‖ = 1 := by
      have harg : 2 * Real.pi * I * (n : ℂ) * (κ : ℂ) =
          (((2 * Real.pi * (n : ℝ) * κ : ℝ) : ℂ) * I) := by push_cast; ring
      rw [harg]
      exact Complex.norm_exp_ofReal_mul_I _
    simp only [u, norm_mul, hexp_norm, one_mul]
    exact Finset.single_le_sum (fun j _ => norm_nonneg (v j)) (Finset.mem_univ (modFin q n))
  have hne : ∃ n₀ : ℤ, u n₀ ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin q, v j₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hv0 (funext h)
    refine ⟨(j₀ : ℤ), ?_⟩
    simp only [u, modFin_natCast]
    exact mul_ne_zero (Complex.exp_ne_zero _) hj₀
  exact mem_spectrum_almostMathieuCLM_of_bounded_solution hrec hB hne

/-- **Rational Chambers band inclusion:** for coprime `p, q` (`q ≥ 1`) and real `coupling, θ, E`,
if `chambersQ q p coupling E` is a real number `r` satisfying
`|r - 2 λ^q cos(2πqθ)| ≤ 2`, then `(E : ℂ)` lies in `spectrum ℂ (almostMathieuCLM (p/q) λ θ)`. -/
public theorem mem_spectrum_almostMathieuCLM_of_chambersQ_le_two (q p : ℕ) [NeZero q]
    (hpq : p.Coprime q) (coupling θ E r : ℝ)
    (hQ : chambersQ q p coupling (E : ℂ) = (r : ℂ))
    (hr : |r - 2 * coupling ^ q * Real.cos (2 * Real.pi * q * θ)| ≤ 2) :
    (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM ((p : ℝ) / (q : ℝ)) coupling θ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  set c : ℝ := (r - 2 * coupling ^ q * Real.cos (2 * Real.pi * q * θ)) / 2
  have hc_lo : -1 ≤ c := by
    have := (abs_le.mp hr).1
    dsimp only [c]; linarith
  have hc_hi : c ≤ 1 := by
    have := (abs_le.mp hr).2
    dsimp only [c]; linarith
  set κ : ℝ := Real.arccos c / (2 * Real.pi * q)
  have hcos : 2 * Real.cos (2 * Real.pi * q * κ) =
      r - 2 * coupling ^ q * Real.cos (2 * Real.pi * q * θ) := by
    have hpiq : (2 * Real.pi * (q : ℝ)) ≠ 0 := by positivity
    have hmul : 2 * Real.pi * (q : ℝ) * κ = Real.arccos c := by
      dsimp only [κ]
      field_simp [hpiq]
    rw [hmul, Real.cos_arccos hc_lo hc_hi]
    dsimp only [c]
    ring
  have hdet : ((E : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) -
      floquetMatrix q p coupling θ κ).det = 0 := by
    rw [chambers_formula q p hpq coupling θ κ (E : ℂ), hQ]
    have hcosC : (2 : ℂ) * (Real.cos (2 * Real.pi * q * κ) : ℂ) =
        (r : ℂ) - 2 * (coupling : ℂ) ^ q * (Real.cos (2 * Real.pi * q * θ) : ℂ) := by
      exact_mod_cast hcos
    rw [hcosC]
    ring
  obtain ⟨v, hv0, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have heig : floquetMatrix q p coupling θ κ *ᵥ v = (E : ℂ) • v := by
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hker
    exact hker.symm
  exact mem_spectrum_almostMathieuCLM_of_floquet_eigen q p coupling θ κ E hv0 heig

end FloquetChambersBridge

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
