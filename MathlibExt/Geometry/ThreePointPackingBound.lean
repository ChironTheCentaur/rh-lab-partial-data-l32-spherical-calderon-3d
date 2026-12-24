/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.NearTangencyShells
public import MathlibExt.Geometry.PeriodicApproximation

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncated three-point bounds for sphere packing (Cohn–de Laat–Salmon, Theorem 1.1)

Source: H. Cohn, D. de Laat and A. Salmon, *Three-point bounds for sphere packing*,
arXiv:2206.15373 (2022), Theorem 1.1.

The Cohn–Elkies linear programming bound uses a single two-point Schwartz function `f₂` that is
nonpositive at all distances `‖z‖ ≥ r`. Cohn, de Laat and Salmon allow `Re f₂` to be positive on
the annulus `r ≤ ‖z‖ ≤ R` by pairing it with an arbitrary positive-definite kernel
`f₃ : ℝⁿ × ℝⁿ → ℝ` (no continuity or decay hypotheses on `f₃` are needed):

1. `Re f₂(z) + f₃(z, 0) + f₃(0, z) + f₃(z, z) ≤ 0` for `r ≤ ‖z‖ ≤ R`,
2. `Re f₂(z) ≤ 0` for `‖z‖ > R`,
3. `f₃(u, v) ≤ 0` whenever `r ≤ ‖u‖, ‖v‖ ≤ R` and `‖u − v‖ ≥ r`.

Together with `Re 𝓕 f₂ ≥ 0`, every periodic packing with minimal distance `r` and `|κ|` translates
of a lattice `A(ℤⁿ)` satisfies `|κ| · Re 𝓕 f₂(0) ≤ |det A| · (Re f₂(0) + f₃(0, 0))`.

* `IsPositiveDefiniteKernel`: positive-definite real kernels and closure under addition,
  nonnegative scaling, pullback, and outer weighting.
* `threePoint_periodic_upperBound`: Cohn–de Laat–Salmon Theorem 1.1 in count form for periodic
  configurations in arbitrary dimension `ℝ^ι`.
* `upperDensity_le_of_threePoint`, `ThreePointCert4`, `spherePackingDensity4_le_of_threePointCert`:
  rescaled density form in `ℝ⁴`, joined to periodic approximation (`periodicApproximation_wanted`).
* `solidChebU`, `isPositiveDefiniteKernel_solidChebU`: homogenized Chebyshev-U kernels
  `‖x‖^k ‖y‖^k U_k(⟪x, y⟫ / (‖x‖ ‖y‖))` on `ℝ⁴`, proved positive definite for **all** `k : ℕ` via
  the `SU(2) ≅ S³` symmetric-power character `Tr(Sym^k(M(x) M(y)ᴴ))`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Real Complex Metric Polynomial
open scoped FourierTransform InnerProductSpace ComplexConjugate SchwartzMap Matrix

noncomputable section

namespace MathlibExt.Geometry.ThreePointPackingBound

open MathlibExt.Analysis.Fourier.CohnElkiesLP
open MathlibExt.Geometry.NearTangencyShells
open MathlibExt.Geometry.PeriodicPackingDensity
open MathlibExt.Geometry.PeriodicApproximation
open MathlibExt.Geometry.SpherePackingDensityFourWanted

/-! ### Positive-definite kernels -/

section PositiveDefinite

/-- A real kernel `K : α → α → ℝ` is positive definite if every finite weighted double sum
`∑_{x,y ∈ C} c x * c y * K x y` is nonnegative. -/
def IsPositiveDefiniteKernel {α : Type*} (K : α → α → ℝ) : Prop :=
  ∀ (C : Finset α) (c : α → ℝ), 0 ≤ ∑ x ∈ C, ∑ y ∈ C, c x * c y * K x y

theorem IsPositiveDefiniteKernel.sum_nonneg {α : Type*} {K : α → α → ℝ}
    (hK : IsPositiveDefiniteKernel K) (C : Finset α) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C, K x y := by
  simpa using hK C (fun _ => 1)

theorem IsPositiveDefiniteKernel.zero {α : Type*} :
    IsPositiveDefiniteKernel (fun _ _ : α => (0 : ℝ)) := by
  intro C c; simp

theorem IsPositiveDefiniteKernel.const_one {α : Type*} :
    IsPositiveDefiniteKernel (fun _ _ : α => (1 : ℝ)) := by
  intro C c
  have h : ∑ x ∈ C, ∑ y ∈ C, c x * c y * 1 = (∑ x ∈ C, c x) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [h]
  exact sq_nonneg _

theorem IsPositiveDefiniteKernel.add {α : Type*} {K₁ K₂ : α → α → ℝ}
    (h₁ : IsPositiveDefiniteKernel K₁) (h₂ : IsPositiveDefiniteKernel K₂) :
    IsPositiveDefiniteKernel (fun x y => K₁ x y + K₂ x y) := by
  intro C c
  have h : ∑ x ∈ C, ∑ y ∈ C, c x * c y * (K₁ x y + K₂ x y) =
      (∑ x ∈ C, ∑ y ∈ C, c x * c y * K₁ x y) +
      (∑ x ∈ C, ∑ y ∈ C, c x * c y * K₂ x y) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [h]
  exact add_nonneg (h₁ C c) (h₂ C c)

theorem IsPositiveDefiniteKernel.smul {α : Type*} {K : α → α → ℝ}
    (hK : IsPositiveDefiniteKernel K) {a : ℝ} (ha : 0 ≤ a) :
    IsPositiveDefiniteKernel (fun x y => a * K x y) := by
  intro C c
  have h : ∑ x ∈ C, ∑ y ∈ C, c x * c y * (a * K x y) =
      a * ∑ x ∈ C, ∑ y ∈ C, c x * c y * K x y := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [h]
  exact mul_nonneg ha (hK C c)

theorem IsPositiveDefiniteKernel.mul_outer {α : Type*} {K : α → α → ℝ}
    (hK : IsPositiveDefiniteKernel K) (w : α → ℝ) :
    IsPositiveDefiniteKernel (fun x y => w x * w y * K x y) := by
  intro C c
  have h : ∑ x ∈ C, ∑ y ∈ C, c x * c y * (w x * w y * K x y) =
      ∑ x ∈ C, ∑ y ∈ C, (c x * w x) * (c y * w y) * K x y := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [h]
  exact hK C (fun x => c x * w x)

/-- Pulling back a positive-definite kernel along any map preserves positive definiteness. -/
theorem IsPositiveDefiniteKernel.comp {α β : Type*} {K : β → β → ℝ}
    (hK : IsPositiveDefiniteKernel K) (g : α → β) :
    IsPositiveDefiniteKernel (fun x y => K (g x) (g y)) := by
  intro C c
  classical
  set U := C.image g
  set W : β → ℝ := fun u => ∑ x ∈ C.filter (fun x => g x = u), c x
  have hsum : ∑ x ∈ C, ∑ y ∈ C, c x * c y * K (g x) (g y) =
      ∑ u ∈ U, ∑ v ∈ U, W u * W v * K u v := by
    have h1 : ∀ y ∈ C, ∑ x ∈ C, c x * c y * K (g x) (g y) =
        ∑ u ∈ U, W u * c y * K u (g y) := by
      intro y _
      rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := U)
        (fun x hx => Finset.mem_image_of_mem g hx)]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [W, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.mp hx).2]
    calc ∑ x ∈ C, ∑ y ∈ C, c x * c y * K (g x) (g y)
        = ∑ y ∈ C, ∑ x ∈ C, c x * c y * K (g x) (g y) := Finset.sum_comm
      _ = ∑ y ∈ C, ∑ u ∈ U, W u * c y * K u (g y) := Finset.sum_congr rfl h1
      _ = ∑ u ∈ U, ∑ y ∈ C, W u * c y * K u (g y) := Finset.sum_comm
      _ = ∑ u ∈ U, ∑ v ∈ U, W u * W v * K u v := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := U)
            (fun y hy => Finset.mem_image_of_mem g hy)]
          refine Finset.sum_congr rfl fun v _ => ?_
          simp only [W, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y hy => ?_
          rw [(Finset.mem_filter.mp hy).2]
  rw [hsum]
  exact hK U W

theorem IsPositiveDefiniteKernel.finset_sum {α ι : Type*} (s : Finset ι) (K : ι → α → α → ℝ)
    (hK : ∀ i ∈ s, IsPositiveDefiniteKernel (K i)) :
    IsPositiveDefiniteKernel (fun x y => ∑ i ∈ s, K i x y) := by
  intro C c
  have h : ∑ x ∈ C, ∑ y ∈ C, c x * c y * ∑ i ∈ s, K i x y =
      ∑ i ∈ s, ∑ x ∈ C, ∑ y ∈ C, c x * c y * K i x y := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm (s := C) (t := s),
      Finset.sum_comm (s := C) (t := s)]
  rw [h]
  exact Finset.sum_nonneg fun i hi => hK i hi C c

/-- Real part of a complex Hermitian outer product `Re(f x * conj (f y))` is positive definite. -/
theorem IsPositiveDefiniteKernel.of_complex_outer {α : Type*} (f : α → ℂ) :
    IsPositiveDefiniteKernel (fun x y => (f x * conj (f y)).re) := by
  intro C c
  set S : ℂ := ∑ x ∈ C, (c x : ℂ) * f x
  have hS : S * conj S = ∑ x ∈ C, ∑ y ∈ C, ((c x * c y : ℝ) : ℂ) * (f x * conj (f y)) := by
    simp only [S, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    push_cast; ring
  have h0 : 0 ≤ (S * conj S).re := by
    rw [Complex.mul_conj]; simp [Complex.normSq_nonneg]
  rw [hS, Complex.re_sum] at h0
  simpa only [Complex.re_sum, Complex.re_ofReal_mul] using h0

end PositiveDefinite

/-! ### Cohn–de Laat–Salmon Theorem 1.1 for periodic configurations -/

section Periodic

variable {ι : Type*} [Fintype ι]

/-- Only finitely many offset-lattice pairs `(k, n)` land in a closed ball around `x j`. -/
theorem finite_lattice_ball {κ : Type*} [Finite κ]
    (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) (x : κ → EuclideanSpace ℝ ι)
    (j : κ) (R : ℝ) :
    {p : κ × (ι → ℤ) | ‖x j - x p.1 + A (intPt p.2)‖ ≤ R}.Finite := by
  let : Fintype κ := Fintype.ofFinite κ
  set M : ℝ := max 0 R + ∑ k : κ, ‖x j - x k‖
  set L : ℝ := ‖(A.symm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)‖ * M
  set B : ℤ := ⌈L⌉
  have hfin : (Set.univ ×ˢ Set.pi (Set.univ : Set ι) fun _ => Set.Icc (-B) B :
      Set (κ × (ι → ℤ))).Finite :=
    Set.finite_univ.prod (Set.Finite.pi fun _ => Set.finite_Icc (-B) B)
  refine hfin.subset ?_
  rintro ⟨k, n⟩ hkn
  simp only [Set.mem_ofPred_eq] at hkn
  refine ⟨trivial, fun i _ => ?_⟩
  have hxk : ‖x j - x k‖ ≤ ∑ k' : κ, ‖x j - x k'‖ :=
    Finset.single_le_sum (f := fun k' : κ => ‖x j - x k'‖)
      (fun k' _ => norm_nonneg _) (Finset.mem_univ k)
  have hAn : ‖A (intPt n)‖ ≤ M := by
    have htri := norm_sub_le (x j - x k + A (intPt n)) (x j - x k)
    rw [add_sub_cancel_left] at htri
    linarith [le_max_right (0 : ℝ) R]
  have hn : ‖intPt n‖ ≤ L := by
    have h1 : intPt n = A.symm (A (intPt n)) := (A.symm_apply_apply _).symm
    rw [h1]
    exact (A.symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hAn (norm_nonneg _))
  have hi : |(n i : ℝ)| ≤ (B : ℝ) := by
    have h1 : ‖(intPt n) i‖ ≤ ‖intPt n‖ := PiLp.norm_apply_le (intPt n) i
    simp only [intPt, Real.norm_eq_abs] at h1
    exact h1.trans (hn.trans (Int.le_ceil L))
  rw [abs_le] at hi
  exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩

/-- Splitting a double sum over `insert 0 U` (`0 ∉ U`) into origin, cross/diagonal, and
distinct off-diagonal terms. -/
theorem sum_insert_zero_split {E : Type*} [DecidableEq E] [Zero E]
    (U : Finset E) (h0 : (0 : E) ∉ U) (f : E → E → ℝ) :
    ∑ u ∈ insert 0 U, ∑ v ∈ insert 0 U, f u v =
      f 0 0 + ∑ u ∈ U, (f u 0 + f 0 u + f u u) +
        ∑ u ∈ U, ∑ v ∈ U.erase u, f u v := by
  rw [Finset.sum_insert h0, Finset.sum_insert h0]
  simp_rw [Finset.sum_insert h0]
  have hdiag : ∑ u ∈ U, ∑ v ∈ U, f u v =
      (∑ u ∈ U, f u u) + ∑ u ∈ U, ∑ v ∈ U.erase u, f u v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u hu => (Finset.add_sum_erase U (f u) hu).symm
  rw [Finset.sum_add_distrib, hdiag]
  simp_rw [Finset.sum_add_distrib]
  ring

/-- **Cohn–de Laat–Salmon Theorem 1.1, count form, for periodic configurations.** Let `A(ℤ^ι)` be
a lattice and `x : κ → ℝ^ι` offsets, pairwise distinct modulo the lattice, such that distinct
points of `⋃ⱼ (xⱼ + A(ℤ^ι))` are at distance at least `r > 0`. Given a truncation radius `R ≥ r`,
a Schwartz function `f₂` with `Re 𝓕 f₂ ≥ 0`, and a positive-definite kernel `f₃ : ℝ^ι → ℝ^ι → ℝ`
satisfying:
1. `Re f₂(z) + f₃(z, 0) + f₃(0, z) + f₃(z, z) ≤ 0` for `r ≤ ‖z‖ ≤ R`,
2. `Re f₂(z) ≤ 0` for `R < ‖z‖`,
3. `f₃(u, v) ≤ 0` whenever `r ≤ ‖u‖, ‖v‖ ≤ R` and `r ≤ ‖u − v‖`,
then `|κ| · Re 𝓕 f₂(0) ≤ |det A| · (Re f₂(0) + f₃(0, 0))`. -/
theorem threePoint_periodic_upperBound {κ : Type*} [Fintype κ] [Nonempty κ]
    (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) (x : κ → EuclideanSpace ℝ ι)
    {r R : ℝ} (f₂ : 𝓢(EuclideanSpace ℝ ι, ℂ))
    (f₃ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ)
    (hdist : ∀ j k (n : ι → ℤ), x j - x k + A (intPt n) = 0 → j = k)
    (hsep : ∀ j k (n : ι → ℤ), x j - x k + A (intPt n) ≠ 0 →
      r ≤ ‖x j - x k + A (intPt n)‖)
    (hf₃_pd : IsPositiveDefiniteKernel f₃)
    (h1 : ∀ z, r ≤ ‖z‖ → ‖z‖ ≤ R → (f₂ z).re + f₃ z 0 + f₃ 0 z + f₃ z z ≤ 0)
    (h2 : ∀ z, R < ‖z‖ → (f₂ z).re ≤ 0)
    (h3 : ∀ u v, r ≤ ‖u‖ → ‖u‖ ≤ R → r ≤ ‖v‖ → ‖v‖ ≤ R → r ≤ ‖u - v‖ → f₃ u v ≤ 0)
    (hFf₂ : ∀ ξ, 0 ≤ (𝓕 (⇑f₂) ξ).re) :
    (Fintype.card κ : ℝ) * (𝓕 (⇑f₂) 0).re ≤
      latticeDet A * ((f₂ 0).re + f₃ 0 0) := by
  classical
  set M : ℝ := (f₂ 0).re + f₃ 0 0 with hM
  set c : ℝ := (latticeDet A)⁻¹ with hc
  have hdetpos := latticeDet_pos A
  have hcpos : 0 < c := inv_pos.mpr hdetpos
  set D : (ι → ℤ) → EuclideanSpace ℝ ι := fun m => dualMap A (intPt m) with hD
  set F : (ι → ℤ) → ℂ := fun m => 𝓕 (⇑f₂) (D m) with hF
  set e : (ι → ℤ) → κ → ℂ := fun m j => (𝐞 ⟪D m, x j⟫_ℝ : ℂ) with he_def
  set S : (ι → ℤ) → ℂ := fun m => ∑ j, e m j with hS
  have hFsum : Summable fun m => ‖F m‖ := summable_norm_fourier_dualLattice A f₂
  have he : ∀ m j k, (𝐞 ⟪D m, x j - x k⟫_ℝ : ℂ) = e m j * conj (e m k) := by
    intro m j k
    rw [inner_sub_right, AddChar.map_sub_eq_div, Circle.coe_div, div_eq_mul_inv,
      ← Circle.coe_inv, Circle.coe_inv_eq_conj]
  have hsumjk : ∀ j k, Summable fun m => F m * (𝐞 ⟪D m, x j - x k⟫_ℝ : ℂ) := by
    intro j k
    refine Summable.of_norm_bounded hFsum fun m => ?_
    rw [norm_mul, Circle.norm_coe, mul_one]
  have hpair : ∀ m, ∑ j, ∑ k, F m * (𝐞 ⟪D m, x j - x k⟫_ℝ : ℂ) =
      F m * ((Complex.normSq (S m) : ℝ) : ℂ) := by
    intro m
    simp_rw [he, ← Finset.mul_sum]
    congr 1
    rw [← Complex.mul_conj, hS, map_sum, Finset.sum_mul_sum]
    simp_rw [Finset.mul_sum]
  have hT : ∀ j k, ∑' n : ι → ℤ, f₂ (x j - x k + A (intPt n)) =
      (c : ℂ) * ∑' m, F m * (𝐞 ⟪D m, x j - x k⟫_ℝ : ℂ) := fun j k => by
    rw [tsum_eq_tsum_fourier_lattice A f₂ (x j - x k), hc, ofReal_inv]
  have htotal : ∑ j, ∑ k, ∑' n : ι → ℤ, f₂ (x j - x k + A (intPt n)) =
      (c : ℂ) * ∑' m, F m * ((Complex.normSq (S m) : ℝ) : ℂ) := by
    simp_rw [hT, ← Finset.mul_sum]
    congr 1
    have hk : ∀ j, ∑ k, ∑' m, F m * (𝐞 ⟪D m, x j - x k⟫_ℝ : ℂ) =
        ∑' m, ∑ k, F m * (𝐞 ⟪D m, x j - x k⟫_ℝ : ℂ) := fun j =>
      (Summable.tsum_finsetSum fun k _ => hsumjk j k).symm
    simp_rw [hk]
    rw [← Summable.tsum_finsetSum fun j _ => summable_sum fun k _ => hsumjk j k]
    exact tsum_congr hpair
  -- Upper bound, one centre `j` at a time via the positive-definite kernel `f₃`.
  have hrow : ∀ j, (∑ k, ∑' n : ι → ℤ, f₂ (x j - x k + A (intPt n))).re ≤ M := by
    intro j
    let ψ : κ × (ι → ℤ) → EuclideanSpace ℝ ι := fun p => x j - x p.1 + A (intPt p.2)
    have hψ_inj : Function.Injective ψ := by
      rintro ⟨k₁, n₁⟩ ⟨k₂, n₂⟩ h
      simp only [ψ] at h
      have h0 : x k₂ - x k₁ + A (intPt (n₁ - n₂)) = 0 := by
        rw [intPt_sub, map_sub]
        have hsub : (x j - x k₁ + A (intPt n₁)) - (x j - x k₂ + A (intPt n₂)) = 0 :=
          sub_eq_zero.mpr h
        rw [← hsub]; abel
      have hk := (hdist k₂ k₁ (n₁ - n₂) h0).symm
      subst hk
      rw [sub_self, zero_add, map_eq_zero_iff A A.injective, intPt_eq_zero_iff,
        sub_eq_zero] at h0
      rw [h0]
    have hfin : {p : κ × (ι → ℤ) | ψ p ≠ 0 ∧ ‖ψ p‖ ≤ R}.Finite :=
      (finite_lattice_ball A x j R).subset fun _ hp => hp.2
    set T : Finset (κ × (ι → ℤ)) := hfin.toFinset with hTdef
    have hmemT : ∀ k n, (k, n) ∈ T ↔ ψ (k, n) ≠ 0 ∧ ‖ψ (k, n)‖ ≤ R := fun k n => by
      simp [hTdef]
    set U : Finset (EuclideanSpace ℝ ι) := T.image ψ with hUdef
    have h0U : (0 : EuclideanSpace ℝ ι) ∉ U := by
      intro hmem
      obtain ⟨p, hp, hp0⟩ := Finset.mem_image.mp hmem
      exact ((hmemT p.1 p.2).mp hp).1 hp0
    have hpd := hf₃_pd.sum_nonneg (insert 0 U)
    rw [sum_insert_zero_split U h0U f₃] at hpd
    have hoff_nonpos : ∑ u ∈ U, ∑ v ∈ U.erase u, f₃ u v ≤ 0 := by
      refine Finset.sum_nonpos fun u hu => Finset.sum_nonpos fun v hv => ?_
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
      have hvu : v ≠ ψ p := (Finset.mem_erase.mp hv).1
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hv).2
      obtain ⟨hp0, hpR⟩ := (hmemT p.1 p.2).mp hp
      obtain ⟨hq0, hqR⟩ := (hmemT q.1 q.2).mp hq
      have hdiff : ψ p - ψ q = x q.1 - x p.1 + A (intPt (p.2 - q.2)) := by
        simp only [ψ, intPt_sub, map_sub]; abel
      have hne : x q.1 - x p.1 + A (intPt (p.2 - q.2)) ≠ 0 := by
        rw [← hdiff]; exact sub_ne_zero.mpr hvu.symm
      exact h3 (ψ p) (ψ q) (hsep j p.1 p.2 hp0) hpR (hsep j q.1 q.2 hq0) hqR
        (by rw [hdiff]; exact hsep q.1 p.1 (p.2 - q.2) hne)
    have hU_bound : ∑ u ∈ U, -(f₃ u 0 + f₃ 0 u + f₃ u u) ≤ f₃ 0 0 := by
      rw [Finset.sum_neg_distrib]; linarith
    let w : EuclideanSpace ℝ ι → ℝ := fun z => -(f₃ z 0 + f₃ 0 z + f₃ z z)
    let d : κ → (ι → ℤ) → ℝ := fun k n => if n = 0 then (if k = j then (f₂ 0).re else 0) else 0
    let s : κ → (ι → ℤ) → ℝ := fun k n => if (k, n) ∈ T then w (ψ (k, n)) else 0
    let b : κ → (ι → ℤ) → ℝ := fun k n => d k n + s k n
    have hd_sum : ∀ k, Summable (d k) := fun k => (hasSum_ite_eq (0 : ι → ℤ) _).summable
    have hs_sum : ∀ k, Summable (s k) := fun k =>
      summable_of_ne_finset_zero (s := T.image Prod.snd) fun n hn => by
        simp only [s, ite_eq_right_iff]
        intro hmem
        exact absurd (Finset.mem_image.mpr ⟨(k, n), hmem, rfl⟩) hn
    have hb_sum : ∀ k, Summable (b k) := fun k => (hd_sum k).add (hs_sum k)
    have hpt : ∀ k n, (f₂ (ψ (k, n))).re ≤ b k n := by
      intro k n
      by_cases hz : ψ (k, n) = 0
      · have hjk := hdist j k n hz
        subst hjk
        have hn : n = 0 := by
          simp only [ψ] at hz
          rwa [sub_self, zero_add, map_eq_zero_iff A A.injective, intPt_eq_zero_iff] at hz
        subst hn
        have hnotT : (j, (0 : ι → ℤ)) ∉ T := fun hm => ((hmemT j 0).mp hm).1 hz
        simp [b, d, s, hz, hnotT]
      · have hd0 : d k n = 0 := by
          simp only [d]
          split_ifs with hn hk
          · subst hn; subst hk; exact absurd (by simp [ψ, intPt_zero]) hz
          · rfl
          · rfl
        by_cases hR : ‖ψ (k, n)‖ ≤ R
        · have hm : (k, n) ∈ T := (hmemT k n).mpr ⟨hz, hR⟩
          have h1' := h1 (ψ (k, n)) (hsep j k n hz) hR
          simp only [b, d, s, hd0, zero_add, hm, ite_true, w]
          linarith
        · have hnotT : (k, n) ∉ T := fun hm => hR ((hmemT k n).mp hm).2
          have h2' := h2 (ψ (k, n)) (lt_of_not_ge hR)
          simp only [b, d, s, hd0, zero_add, hnotT, ite_false]
          exact h2'
    have hcol : ∀ k, (∑' n : ι → ℤ, f₂ (ψ (k, n))).re ≤ ∑' n, b k n := by
      intro k
      have hs := summable_schwartz_add_lattice A f₂ (x j - x k)
      rw [Complex.re_tsum hs]
      exact Summable.tsum_le_tsum (f := fun n => (f₂ (ψ (k, n))).re)
        (fun n => hpt k n) (Complex.hasSum_re hs.hasSum).summable (hb_sum k)
    have hs_tsum : ∀ k, ∑' n : ι → ℤ, s k n =
        ∑ p ∈ T, if p.1 = k then w (ψ p) else 0 := by
      intro k
      rw [tsum_eq_sum (s := T.image Prod.snd) (fun n hn => by
        simp only [s, ite_eq_right_iff]
        intro hm; exact absurd (Finset.mem_image.mpr ⟨(k, n), hm, rfl⟩) hn)]
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij (fun n _ => (k, n)) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_filter] at hn ⊢
        exact ⟨hn.2, trivial⟩
      · intro n₁ _ n₂ _ h; exact (Prod.mk.inj h).2
      · intro p hp
        simp only [Finset.mem_filter] at hp
        refine ⟨p.2, ?_, by ext <;> [exact hp.2.symm; rfl]⟩
        simp only [Finset.mem_filter]
        refine ⟨Finset.mem_image.mpr ⟨p, hp.1, rfl⟩, ?_⟩
        rw [← hp.2]; exact hp.1
      · intro n _; rfl
    have hbk : ∀ k, ∑' n, b k n =
        (if k = j then (f₂ 0).re else 0) + ∑ p ∈ T, if p.1 = k then w (ψ p) else 0 := by
      intro k
      rw [Summable.tsum_add (hd_sum k) (hs_sum k), tsum_ite_eq (0 : ι → ℤ) _, hs_tsum k]
    calc (∑ k, ∑' n : ι → ℤ, f₂ (x j - x k + A (intPt n))).re
        = ∑ k, (∑' n : ι → ℤ, f₂ (ψ (k, n))).re := Complex.re_sum _ _
      _ ≤ ∑ k, ∑' n, b k n := Finset.sum_le_sum fun k _ => hcol k
      _ = (f₂ 0).re + ∑ p ∈ T, w (ψ p) := by
          simp_rw [hbk, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => by simp
      _ = (f₂ 0).re + ∑ u ∈ U, w u := by
          rw [hUdef, Finset.sum_image (fun p _ q _ h => hψ_inj h)]
      _ ≤ M := by rw [hM]; linarith
  have hsumUpper : (∑ j, ∑ k, ∑' n : ι → ℤ, f₂ (x j - x k + A (intPt n))).re ≤
      (Fintype.card κ : ℝ) * M := by
    rw [Complex.re_sum]
    calc ∑ j, (∑ k, ∑' n : ι → ℤ, f₂ (x j - x k + A (intPt n))).re ≤ ∑ _j : κ, M :=
          Finset.sum_le_sum fun j _ => hrow j
      _ = (Fintype.card κ : ℝ) * M := by simp [Finset.card_univ]
  have hsumm2 : Summable fun m => F m * ((Complex.normSq (S m) : ℝ) : ℂ) := by
    have := summable_sum (s := (Finset.univ : Finset κ)) fun j _ =>
      summable_sum (s := (Finset.univ : Finset κ)) fun k _ => hsumjk j k
    exact this.congr hpair
  have hre : ∀ m, (F m * ((Complex.normSq (S m) : ℝ) : ℂ)).re =
      (F m).re * Complex.normSq (S m) := fun m => Complex.re_mul_ofReal _ _
  have hS0 : S 0 = (Fintype.card κ : ℂ) := by
    simp [hS, he_def, hD, intPt_zero, Finset.card_univ]
  have hlower : c * ((F 0).re * (Fintype.card κ : ℝ) ^ 2) ≤
      (∑ j, ∑ k, ∑' n : ι → ℤ, f₂ (x j - x k + A (intPt n))).re := by
    rw [htotal, Complex.re_ofReal_mul, Complex.re_tsum hsumm2]
    refine mul_le_mul_of_nonneg_left ?_ hcpos.le
    simp_rw [hre]
    have hnn : ∀ m, 0 ≤ (F m).re * Complex.normSq (S m) := fun m =>
      mul_nonneg (hFf₂ _) (Complex.normSq_nonneg _)
    have := Summable.le_tsum ((Complex.hasSum_re hsumm2.hasSum).summable.congr hre) 0
      (fun m _ => hnn m)
    rw [hS0, Complex.normSq_natCast] at this
    simpa [sq] using this
  have hF0 : F 0 = 𝓕 (⇑f₂) 0 := by simp [hF, hD, intPt_zero]
  have hcard : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have key := hlower.trans hsumUpper
  rw [hF0] at key
  have h2' : c * ((Fintype.card κ : ℝ) * (𝓕 (⇑f₂) 0).re) ≤ M := by
    have : c * ((𝓕 (⇑f₂) 0).re * (Fintype.card κ : ℝ) ^ 2) =
        (Fintype.card κ : ℝ) * (c * ((Fintype.card κ : ℝ) * (𝓕 (⇑f₂) 0).re)) := by ring
    rw [this] at key
    exact le_of_mul_le_mul_left key hcard
  have h3' := mul_le_mul_of_nonneg_left h2' hdetpos.le
  rwa [hc, ← mul_assoc, mul_inv_cancel₀ hdetpos.ne', one_mul] at h3'

end Periodic

/-! ### Four-dimensional density bound and unit-distance certificates -/

section Packing4

/-- Scaling by a nonzero real as a continuous linear equivalence of `ℝ⁴`. -/
def scaleEquiv (t : ℝ) (ht : t ≠ 0) : Space ≃L[ℝ] Space :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 t ht)

theorem scaleEquiv_apply (t : ℝ) (ht : t ≠ 0) (x : Space) : scaleEquiv t ht x = t • x := rfl

/-- The covolume of `t • ℤ⁴` is `|t|⁴`. -/
theorem latticeDet_scaleEquiv (t : ℝ) (ht : t ≠ 0) : latticeDet (scaleEquiv t ht) = |t| ^ 4 := by
  have h : (scaleEquiv t ht).toLinearEquiv.toLinearMap = t • LinearMap.id := by
    ext x; simp [scaleEquiv_apply]
  rw [latticeDet, h, LinearMap.det_smul, LinearMap.det_id, mul_one, abs_pow,
    finrank_euclideanSpace, Fintype.card_fin]

/-- A packing with no centres covers nothing, so its upper density is `0`. -/
theorem upperDensity_eq_zero_of_centers_eq_empty {P : Packing} (h : P.centers = ∅) :
    upperDensity P = 0 := by
  have hreg : packingRegion P = ∅ := by simp [packingRegion, h]
  have hfin : ∀ R, centeredRadiusDensity P R = 0 := fun R => by
    simp [centeredRadiusDensity, finiteRadiusDensity, hreg]
  simp [upperDensity, funext hfin]

open scoped Classical in
/-- Count form of Cohn–de Laat–Salmon Theorem 1.1 for a periodic packing in `ℝ⁴`. -/
theorem threePoint_periodicPacking_bound (P : Packing) (b : Module.Basis (Fin 4) ℝ Space)
    (offsets : Finset Space)
    (hP : P.centers = ⋃ c ∈ offsets, (c + ·) '' (Submodule.span ℤ (Set.range b) : Set Space))
    (hne : offsets.Nonempty) {R : ℝ} (f₂ : 𝓢(Space, ℂ)) (f₃ : Space → Space → ℝ)
    (hf₃_pd : IsPositiveDefiniteKernel f₃)
    (h1 : ∀ z, 2 * P.radius ≤ ‖z‖ → ‖z‖ ≤ R → (f₂ z).re + f₃ z 0 + f₃ 0 z + f₃ z z ≤ 0)
    (h2 : ∀ z, R < ‖z‖ → (f₂ z).re ≤ 0)
    (h3 : ∀ u v, 2 * P.radius ≤ ‖u‖ → ‖u‖ ≤ R → 2 * P.radius ≤ ‖v‖ → ‖v‖ ≤ R →
      2 * P.radius ≤ ‖u - v‖ → f₃ u v ≤ 0)
    (hFf₂ : ∀ ξ, 0 ≤ (𝓕 (⇑f₂) ξ).re) :
    ((offsets.image (QuotientAddGroup.mk
        (s := (Submodule.span ℤ (Set.range b)).toAddSubgroup))).card : ℝ) * (𝓕 (⇑f₂) 0).re ≤
      latticeDet (basisEquiv b) * ((f₂ 0).re + f₃ 0 0) := by
  classical
  set L := Submodule.span ℤ (Set.range b)
  set Q := offsets.image (QuotientAddGroup.mk (s := L.toAddSubgroup))
  set A := basisEquiv b
  have : Nonempty Q := ⟨⟨_, Finset.mem_image_of_mem _ hne.choose_spec⟩⟩
  let x : Q → Space := fun q => Quotient.out (q.1 : Space ⧸ L.toAddSubgroup)
  have hmk : ∀ q : Q, (QuotientAddGroup.mk (x q) : Space ⧸ L.toAddSubgroup) = q.1 :=
    fun q => Quotient.out_eq' _
  have hAL : ∀ n : Fin 4 → ℤ, A (intPt n) ∈ L := fun n =>
    (mem_span_iff_basisEquiv b _).mpr ⟨n, rfl⟩
  have hcenter : ∀ (q : Q) (v : Space), v ∈ L → x q + v ∈ P.centers := by
    intro q v hv
    obtain ⟨c, hc, hcq⟩ := Finset.mem_image.mp q.2
    have h1' : (QuotientAddGroup.mk c : Space ⧸ L.toAddSubgroup) =
        QuotientAddGroup.mk (x q) := by rw [hmk, hcq]
    have hl : -c + x q ∈ L := QuotientAddGroup.eq.mp h1'
    rw [hP]
    refine Set.mem_biUnion hc ⟨-c + x q + v, L.add_mem hl hv, ?_⟩
    simp only
    abel
  have hdist : ∀ j k (n : Fin 4 → ℤ), x j - x k + A (intPt n) = 0 → j = k := by
    intro j k n h
    have hk : x k = x j + A (intPt n) :=
      (eq_of_sub_eq_zero (by rw [← h]; abel)).symm
    have : (QuotientAddGroup.mk (x j) : Space ⧸ L.toAddSubgroup) =
        QuotientAddGroup.mk (x k) := by
      refine QuotientAddGroup.eq.mpr ?_
      rw [hk, neg_add_cancel_left]
      exact hAL n
    rw [hmk, hmk] at this
    exact Subtype.ext this
  have hsep : ∀ j k (n : Fin 4 → ℤ), x j - x k + A (intPt n) ≠ 0 →
      2 * P.radius ≤ ‖x j - x k + A (intPt n)‖ := by
    intro j k n hz
    have hc1 := hcenter j (A (intPt n)) (hAL n)
    have hc2 : x k ∈ P.centers := by simpa using hcenter k 0 L.zero_mem
    have hne' : x j + A (intPt n) ≠ x k := by
      intro h; apply hz; rw [← h]; abel
    have := two_radius_le_dist P hc1 hc2 hne'
    rw [dist_eq_norm] at this
    have heq : x j + A (intPt n) - x k = x j - x k + A (intPt n) := by abel
    rwa [heq] at this
  have := threePoint_periodic_upperBound A x f₂ f₃ hdist hsep hf₃_pd h1 h2 h3 hFf₂
  simpa [Fintype.card_coe] using this

/-- **Cohn–de Laat–Salmon Theorem 1.1, density form, for periodic packings in `ℝ⁴`.** -/
theorem upperDensity_le_of_threePoint {P : Packing} (hP : P.IsPeriodic)
    (hne : P.centers.Nonempty) {R : ℝ} (f₂ : 𝓢(Space, ℂ)) (f₃ : Space → Space → ℝ)
    (hf₃_pd : IsPositiveDefiniteKernel f₃)
    (h1 : ∀ z, 2 * P.radius ≤ ‖z‖ → ‖z‖ ≤ R → (f₂ z).re + f₃ z 0 + f₃ 0 z + f₃ z z ≤ 0)
    (h2 : ∀ z, R < ‖z‖ → (f₂ z).re ≤ 0)
    (h3 : ∀ u v, 2 * P.radius ≤ ‖u‖ → ‖u‖ ≤ R → 2 * P.radius ≤ ‖v‖ → ‖v‖ ≤ R →
      2 * P.radius ≤ ‖u - v‖ → f₃ u v ≤ 0)
    (hFf₂ : ∀ ξ, 0 ≤ (𝓕 (⇑f₂) ξ).re) (hF0 : 0 < (𝓕 (⇑f₂) 0).re) :
    upperDensity P ≤ ENNReal.ofReal
      ((volume (ball (0 : Space) P.radius)).toReal * ((f₂ 0).re + f₃ 0 0) /
        (𝓕 (⇑f₂) 0).re) := by
  classical
  obtain ⟨b, offsets, hcent⟩ := hP
  have hoff : offsets.Nonempty := by
    obtain ⟨p, hp⟩ := hne
    rw [hcent] at hp
    obtain ⟨c, hc, -⟩ := Set.mem_iUnion₂.mp hp
    exact ⟨c, hc⟩
  have hbound := threePoint_periodicPacking_bound P b offsets hcent hoff f₂ f₃ hf₃_pd
    h1 h2 h3 hFf₂
  refine (periodicUpperDensityLe P b offsets hcent).trans (ENNReal.ofReal_le_ofReal ?_)
  set N : ℝ := ((offsets.image
    (QuotientAddGroup.mk (s := (Submodule.span ℤ (Set.range b)).toAddSubgroup))).card : ℝ)
  set V := (volume (ball (0 : Space) P.radius)).toReal
  set M := (f₂ 0).re + f₃ 0 0
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hdet := latticeDet_pos (basisEquiv b)
  rw [div_le_div_iff₀ hdet hF0]
  calc N * V * (𝓕 (⇑f₂) 0).re = V * (N * (𝓕 (⇑f₂) 0).re) := by ring
    _ ≤ V * (latticeDet (basisEquiv b) * M) := mul_le_mul_of_nonneg_left hbound hV
    _ = V * M * latticeDet (basisEquiv b) := by ring

/-- **Three-point sphere-packing certificate in dimension four at unit minimal distance.**
Witnesses a centre-density upper bound `δ₄ ≤ δ` via Cohn–de Laat–Salmon Theorem 1.1 with
truncation radius `R ≥ 1`. -/
def ThreePointCert4 (δ : ℝ) : Prop :=
  ∃ (R : ℝ) (f₂ : 𝓢(Space, ℂ)) (f₃ : Space → Space → ℝ),
    1 ≤ R ∧ IsPositiveDefiniteKernel f₃ ∧
    (∀ z : Space, 1 ≤ ‖z‖ → ‖z‖ ≤ R → (f₂ z).re + f₃ z 0 + f₃ 0 z + f₃ z z ≤ 0) ∧
    (∀ z : Space, R < ‖z‖ → (f₂ z).re ≤ 0) ∧
    (∀ u v : Space, 1 ≤ ‖u‖ → ‖u‖ ≤ R → 1 ≤ ‖v‖ → ‖v‖ ≤ R → 1 ≤ ‖u - v‖ → f₃ u v ≤ 0) ∧
    (∀ ξ : Space, 0 ≤ (𝓕 (⇑f₂) ξ).re) ∧ 0 < (𝓕 (⇑f₂) 0).re ∧
    (f₂ 0).re + f₃ 0 0 ≤ 16 * δ * (𝓕 (⇑f₂) 0).re

/-- **A unit-distance three-point certificate bounds every periodic packing in `ℝ⁴`.** -/
theorem upperDensity_le_of_threePointCert {δ : ℝ} (hcert : ThreePointCert4 δ)
    {P : Packing} (hP : P.IsPeriodic) :
    upperDensity P ≤ ENNReal.ofReal ((Real.pi ^ 2 / 2) * δ) := by
  rcases P.centers.eq_empty_or_nonempty with hemp | hne
  · rw [upperDensity_eq_zero_of_centers_eq_empty hemp]; exact zero_le
  obtain ⟨R, f₂, f₃, _, hf₃_pd, h1, h2, h3, hFf₂, hF0, hratio⟩ := hcert
  set ρ := P.radius
  have hρ : 0 < ρ := P.radius_pos
  have h2ρ : (0 : ℝ) < 2 * ρ := by positivity
  have hs : (2 * ρ)⁻¹ ≠ 0 := inv_ne_zero h2ρ.ne'
  set A := scaleEquiv (2 * ρ)⁻¹ hs
  set g₂ : 𝓢(Space, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A f₂
  set g₃ : Space → Space → ℝ := fun u v => f₃ ((2 * ρ)⁻¹ • u) ((2 * ρ)⁻¹ • v)
  have hg₂ : ∀ x, g₂ x = f₂ ((2 * ρ)⁻¹ • x) := fun _ => rfl
  have hg₃_pd : IsPositiveDefiniteKernel g₃ := hf₃_pd.comp (fun u => (2 * ρ)⁻¹ • u)
  have hdet : latticeDet A = ((2 * ρ) ^ 4)⁻¹ := by
    rw [latticeDet_scaleEquiv, abs_inv, abs_of_pos (by positivity), inv_pow]
  have hFg₂ : ∀ ξ, 𝓕 (⇑g₂) ξ = ((2 * ρ) ^ 4 : ℝ) • 𝓕 (⇑f₂) (dualMap A ξ) := fun ξ => by
    have h := fourier_comp_continuousLinearEquiv A (⇑f₂) ξ
    rw [hdet, inv_inv] at h
    exact h
  have hFg₂_re : ∀ ξ, (𝓕 (⇑g₂) ξ).re = (2 * ρ) ^ 4 * (𝓕 (⇑f₂) (dualMap A ξ)).re := fun ξ => by
    rw [hFg₂, Complex.real_smul, Complex.re_ofReal_mul]
  have hdual0 : dualMap A 0 = 0 := map_zero _
  have hnorm : ∀ z : Space, ‖(2 * ρ)⁻¹ • z‖ = ‖z‖ / (2 * ρ) := fun z => by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h2ρ, inv_mul_eq_div]
  have hg1 : ∀ z, 2 * P.radius ≤ ‖z‖ → ‖z‖ ≤ 2 * ρ * R →
      (g₂ z).re + g₃ z 0 + g₃ 0 z + g₃ z z ≤ 0 := by
    intro z hz1 hz2
    simp only [hg₂, g₃, smul_zero]
    refine h1 _ ?_ ?_
    · rw [hnorm, le_div_iff₀ h2ρ, one_mul]; exact hz1
    · rw [hnorm, div_le_iff₀ h2ρ, mul_comm]; exact hz2
  have hg2 : ∀ z, 2 * ρ * R < ‖z‖ → (g₂ z).re ≤ 0 := by
    intro z hz
    rw [hg₂]
    refine h2 _ ?_
    rw [hnorm, lt_div_iff₀ h2ρ, mul_comm]; exact hz
  have hg3 : ∀ u v, 2 * P.radius ≤ ‖u‖ → ‖u‖ ≤ 2 * ρ * R →
      2 * P.radius ≤ ‖v‖ → ‖v‖ ≤ 2 * ρ * R → 2 * P.radius ≤ ‖u - v‖ → g₃ u v ≤ 0 := by
    intro u v hu1 hu2 hv1 hv2 huv
    refine h3 _ _ ?_ ?_ ?_ ?_ ?_
    · rw [hnorm, le_div_iff₀ h2ρ, one_mul]; exact hu1
    · rw [hnorm, div_le_iff₀ h2ρ, mul_comm]; exact hu2
    · rw [hnorm, le_div_iff₀ h2ρ, one_mul]; exact hv1
    · rw [hnorm, div_le_iff₀ h2ρ, mul_comm]; exact hv2
    · rw [← smul_sub, hnorm, le_div_iff₀ h2ρ, one_mul]; exact huv
  have hg_F : ∀ ξ, 0 ≤ (𝓕 (⇑g₂) ξ).re := fun ξ => by
    rw [hFg₂_re]; exact mul_nonneg (by positivity) (hFf₂ _)
  have hg_F0 : 0 < (𝓕 (⇑g₂) 0).re := by
    rw [hFg₂_re, hdual0]; exact mul_pos (by positivity) hF0
  refine (upperDensity_le_of_threePoint hP hne g₂ g₃ hg₃_pd hg1 hg2 hg3 hg_F hg_F0).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hvol : (volume (ball (0 : Space) ρ)).toReal = ρ ^ 4 * (Real.pi ^ 2 / 2) := by
    rw [Measure.addHaar_ball _ _ hρ.le, finrank_euclideanSpace, Fintype.card_fin]
    have h1' := unitBallVolume4_eq
    rw [unitBallVolume4] at h1'
    rw [h1', ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
  simp only [hFg₂_re, hdual0, hg₂ 0, g₃, smul_zero]
  rw [show P.radius = ρ from rfl, hvol, div_le_iff₀ (mul_pos (by positivity) hF0)]
  have key : ρ ^ 4 * (Real.pi ^ 2 / 2) * ((f₂ 0).re + f₃ 0 0) ≤
      ρ ^ 4 * (Real.pi ^ 2 / 2) * (16 * δ * (𝓕 (⇑f₂) 0).re) :=
    mul_le_mul_of_nonneg_left hratio (by positivity)
  calc ρ ^ 4 * (Real.pi ^ 2 / 2) * ((f₂ 0).re + f₃ 0 0)
      ≤ ρ ^ 4 * (Real.pi ^ 2 / 2) * (16 * δ * (𝓕 (⇑f₂) 0).re) := key
    _ = Real.pi ^ 2 / 2 * δ * ((2 * ρ) ^ 4 * (𝓕 (⇑f₂) 0).re) := by ring

/-- **The four-dimensional sphere packing density bound from a three-point certificate.** -/
theorem spherePackingDensity4_le_of_threePointCert {δ : ℝ} (hcert : ThreePointCert4 δ) :
    spherePackingDensity4 ≤ ENNReal.ofReal ((Real.pi ^ 2 / 2) * δ) := by
  refine ENNReal.le_of_forall_pos_le_add fun e he _ => ?_
  obtain ⟨P, hP, hle⟩ := periodicApproximation_wanted e he
  calc spherePackingDensity4 ≤ upperDensity P + ENNReal.ofReal e := hle
    _ ≤ ENNReal.ofReal ((Real.pi ^ 2 / 2) * δ) + ENNReal.ofReal e := by
        gcongr; exact upperDensity_le_of_threePointCert hcert hP
    _ = ENNReal.ofReal ((Real.pi ^ 2 / 2) * δ) + e := by rw [ENNReal.ofReal_coe_nnreal]

end Packing4

/-! ### Positive-definite solid Chebyshev-U kernels on `ℝ⁴` for all degrees `k` -/

section SolidChebU

/-- Homogenized Chebyshev-U polynomials on `ℝ⁴`:
`solidChebU k x y = ‖x‖^k ‖y‖^k U_k(⟪x, y⟫ / (‖x‖ ‖y‖))`, defined polynomially without division
or square roots. -/
def solidChebU : ℕ → Space → Space → ℝ
  | 0, _, _ => 1
  | 1, x, y => 2 * ⟪x, y⟫_ℝ
  | k + 2, x, y =>
    2 * ⟪x, y⟫_ℝ * solidChebU (k + 1) x y - ‖x‖ ^ 2 * ‖y‖ ^ 2 * solidChebU k x y

@[simp] theorem solidChebU_zero (x y : Space) : solidChebU 0 x y = 1 := rfl
@[simp] theorem solidChebU_one (x y : Space) : solidChebU 1 x y = 2 * ⟪x, y⟫_ℝ := rfl

theorem solidChebU_add_two (k : ℕ) (x y : Space) :
    solidChebU (k + 2) x y =
      2 * ⟪x, y⟫_ℝ * solidChebU (k + 1) x y - ‖x‖ ^ 2 * ‖y‖ ^ 2 * solidChebU k x y := rfl

theorem solidChebU_zero_left : ∀ k : ℕ, 1 ≤ k → ∀ y : Space, solidChebU k 0 y = 0
  | 0, hk, _ => by omega
  | 1, _, y => by simp [solidChebU]
  | k + 2, _, y => by
    rw [solidChebU_add_two, inner_zero_left, norm_zero]
    simp

theorem solidChebU_zero_right : ∀ k : ℕ, 1 ≤ k → ∀ x : Space, solidChebU k x 0 = 0
  | 0, hk, _ => by omega
  | 1, _, x => by simp [solidChebU]
  | k + 2, _, x => by
    rw [solidChebU_add_two, inner_zero_right, norm_zero]
    simp

theorem solidChebU_self : ∀ (k : ℕ) (x : Space),
    solidChebU k x x = (k + 1 : ℝ) * (‖x‖ ^ 2) ^ k
  | 0, x => by simp [solidChebU]
  | 1, x => by
    rw [solidChebU_one, real_inner_self_eq_norm_sq]
    norm_num
  | k + 2, x => by
    rw [solidChebU_add_two, real_inner_self_eq_norm_sq, solidChebU_self (k + 1) x,
      solidChebU_self k x]
    push_cast
    ring

/-- Auxiliary two-parameter Chebyshev-U recurrence `U_k(s, p)` over `ℂ`. -/
private def chebU2 : ℕ → ℂ → ℂ → ℂ
  | 0, _, _ => 1
  | 1, s, _ => s
  | k + 2, s, p => s * chebU2 (k + 1) s p - p * chebU2 k s p

private lemma chebU2_eq_sum (l₁ l₂ : ℂ) : ∀ k : ℕ,
    ∑ n : Fin (k + 1), l₁ ^ n.val * l₂ ^ (k - n.val) = chebU2 k (l₁ + l₂) (l₁ * l₂)
  | 0 => by simp [chebU2]
  | 1 => by simp [chebU2, Fin.sum_univ_two]; ring
  | k + 2 => by
    rw [chebU2, ← chebU2_eq_sum l₁ l₂ (k + 1), ← chebU2_eq_sum l₁ l₂ k]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, pow_zero, mul_one]
    have h1 : (l₁ + l₂) * ∑ n : Fin (k + 2), l₁ ^ n.val * l₂ ^ (k + 1 - n.val) =
        (∑ n : Fin (k + 2), l₁ ^ (n.val + 1) * l₂ ^ (k + 1 - n.val)) +
        (∑ n : Fin (k + 2), l₁ ^ n.val * l₂ ^ (k + 2 - n.val)) := by
      rw [add_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun n _ => by rw [pow_succ]; ring
      · refine Finset.sum_congr rfl fun n _ => ?_
        have hle : n.val ≤ k + 1 := Nat.le_of_lt_succ n.isLt
        rw [show k + 2 - n.val = (k + 1 - n.val) + 1 by omega, pow_succ]
        ring
    have h2 : ∑ n : Fin (k + 2), l₁ ^ (n.val + 1) * l₂ ^ (k + 1 - n.val) =
        (l₁ * l₂) * (∑ n : Fin (k + 1), l₁ ^ n.val * l₂ ^ (k - n.val)) + l₁ ^ (k + 2) := by
      rw [Fin.sum_univ_castSucc, Finset.mul_sum]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, pow_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      have hle : n.val ≤ k := Nat.le_of_lt_succ n.isLt
      rw [show k + 1 - n.val = (k - n.val) + 1 by omega, pow_succ, pow_succ]
      ring
    rw [h1, h2]
    ring

/-- Polynomial generating the `n`-th column of `Sym^k(A)` for `A ∈ M₂(ℂ)`. -/
private def symPoly (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) : ℂ[X] :=
  (C (A 0 0) * X + C (A 1 0)) ^ n * (C (A 0 1) * X + C (A 1 1)) ^ (k - n)

/-- Matrix representation of the `k`-th symmetric power `Sym^k(A)` on `ℂ[u, v]_k`. -/
private def symMat (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  fun m n => (symPoly k A n.val).coeff m.val

private lemma natDegree_linear_le (a b : ℂ) : (C a * X + C b).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
  exact (Polynomial.natDegree_mul_le).trans (by simp)

private lemma natDegree_linear_pow_le (a b : ℂ) (m : ℕ) :
    ((C a * X + C b) ^ m).natDegree ≤ m := by
  calc ((C a * X + C b) ^ m).natDegree
      ≤ m * (C a * X + C b).natDegree := natDegree_pow_le
    _ ≤ m * 1 := Nat.mul_le_mul_left m (natDegree_linear_le a b)
    _ = m := Nat.mul_one m

private lemma symPoly_natDegree_le (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) {n : ℕ} (hn : n ≤ k) :
    (symPoly k A n).natDegree ≤ k := by
  rw [symPoly]
  calc ((C (A 0 0) * X + C (A 1 0)) ^ n * (C (A 0 1) * X + C (A 1 1)) ^ (k - n)).natDegree
      ≤ ((C (A 0 0) * X + C (A 1 0)) ^ n).natDegree +
          ((C (A 0 1) * X + C (A 1 1)) ^ (k - n)).natDegree := natDegree_mul_le
    _ ≤ n + (k - n) := Nat.add_le_add (natDegree_linear_pow_le _ _ n)
        (natDegree_linear_pow_le _ _ (k - n))
    _ = k := by omega

private lemma coeff_mul_of_natDegree_le {p q : ℂ[X]} {a b : ℕ}
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (a, b)]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    by_cases hi : a < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi), zero_mul]
    · have hj : b < j := by
        rcases lt_or_eq_of_le (not_lt.mp hi) with hlt | rfl
        · omega
        · have : j ≠ b := fun h => hne (by ext <;> simp [h])
          omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt hj), mul_zero]
  · intro h
    exact absurd (Finset.mem_antidiagonal.mpr (rfl : a + b = a + b)) h

private lemma coeff_linear_pow (a b : ℂ) : ∀ n : ℕ,
    ((C a * X + C b) ^ n).coeff n = a ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, coeff_mul_of_natDegree_le (natDegree_linear_pow_le a b n)
      (natDegree_linear_le a b), coeff_linear_pow a b n]
    simp [pow_succ]

private lemma coeff_symPoly_top (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) {m : ℕ} (hm : m ≤ k) :
    (symPoly k A m).coeff k = A 0 0 ^ m * A 0 1 ^ (k - m) := by
  have h := coeff_mul_of_natDegree_le
    (natDegree_linear_pow_le (A 0 0) (A 1 0) m)
    (natDegree_linear_pow_le (A 0 1) (A 1 1) (k - m))
  rw [coeff_linear_pow, coeff_linear_pow, show m + (k - m) = k by omega] at h
  exact h

private lemma eval_sum_C_X_pow {ι : Type*} (s : Finset ι) (f : ι → ℂ) (e : ι → ℕ) (u : ℂ) :
    (∑ j ∈ s, C (f j) * X ^ e j).eval u = ∑ j ∈ s, f j * u ^ e j := by
  change Polynomial.evalRingHom u (∑ j ∈ s, C (f j) * X ^ e j) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => by simp

private lemma coeff_sum_C_X_pow {k : ℕ} (f : Fin (k + 1) → ℂ) (m : Fin (k + 1)) :
    (∑ j : Fin (k + 1), C (f j) * X ^ j.val).coeff m.val = f m := by
  change Polynomial.lcoeff ℂ m.val (∑ j : Fin (k + 1), C (f j) * X ^ j.val) = f m
  rw [map_sum, Finset.sum_eq_single m]
  · simp [Polynomial.lcoeff_apply]
  · intro j _ hj
    have hval : m.val ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, hval]
  · intro h; exact absurd (Finset.mem_univ m) h

private lemma sum_symMat_mul_pow (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (n : Fin (k + 1))
    (u v : ℂ) :
    ∑ m : Fin (k + 1), symMat k A m n * u ^ m.val * v ^ (k - m.val) =
      (A 0 0 * u + A 1 0 * v) ^ n.val * (A 0 1 * u + A 1 1 * v) ^ (k - n.val) := by
  have hn : n.val ≤ k := Nat.le_of_lt_succ n.isLt
  by_cases hv : v = 0
  · subst hv
    rw [Finset.sum_eq_single (Fin.last k)]
    · simp only [Fin.val_last, Nat.sub_self, pow_zero, mul_one, mul_zero, add_zero, symMat]
      rw [coeff_symPoly_top k A hn, mul_pow, mul_pow]
      have hk_eq : u ^ k = u ^ n.val * u ^ (k - n.val) := by rw [← pow_add]; congr 1; omega
      rw [hk_eq]; ring
    · intro m _ hm
      have hlt : m.val < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ m.isLt)
        (fun h => hm (Fin.ext h))
      rw [zero_pow (by omega : k - m.val ≠ 0), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have heval := Polynomial.eval_eq_sum_range' (p := symPoly k A n.val) (n := k + 1)
      (Nat.lt_succ_of_le (symPoly_natDegree_le k A hn)) (u / v)
    have hmul : v ^ k * (symPoly k A n.val).eval (u / v) =
        (A 0 0 * u + A 1 0 * v) ^ n.val * (A 0 1 * u + A 1 1 * v) ^ (k - n.val) := by
      simp only [symPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X]
      have hk_eq : v ^ k = v ^ n.val * v ^ (k - n.val) := by rw [← pow_add]; congr 1; omega
      rw [hk_eq]
      calc v ^ n.val * v ^ (k - n.val) *
            ((A 0 0 * (u / v) + A 1 0) ^ n.val * (A 0 1 * (u / v) + A 1 1) ^ (k - n.val))
          = (v * (A 0 0 * (u / v) + A 1 0)) ^ n.val *
              (v * (A 0 1 * (u / v) + A 1 1)) ^ (k - n.val) := by rw [mul_pow, mul_pow]; ring
        _ = (A 0 0 * u + A 1 0 * v) ^ n.val * (A 0 1 * u + A 1 1 * v) ^ (k - n.val) := by
            congr 1 <;> [congr 1; congr 1] <;> field_simp
    rw [← hmul, heval, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hm : m.val ≤ k := Nat.le_of_lt_succ m.isLt
    have hvk : v ^ k = v ^ m.val * v ^ (k - m.val) := by rw [← pow_add]; congr 1; omega
    simp only [symMat, hvk]
    rw [div_pow]
    field_simp

private lemma symMat_mul (k : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    symMat k (A * B) = symMat k A * symMat k B := by
  ext m n
  let pL : ℂ[X] := symPoly k (A * B) n.val
  let pR : ℂ[X] := ∑ j : Fin (k + 1), C ((symMat k A * symMat k B) j n) * X ^ j.val
  have hpeq : pL = pR := by
    refine Polynomial.funext fun u => ?_
    have hL : pL.eval u =
        ((A * B) 0 0 * u + (A * B) 1 0) ^ n.val * ((A * B) 0 1 * u + (A * B) 1 1) ^ (k - n.val) :=
      by simp [pL, symPoly]
    have hR : pR.eval u = ∑ j : Fin (k + 1), (symMat k A * symMat k B) j n * u ^ j.val :=
      eval_sum_C_X_pow Finset.univ _ _ u
    rw [hL, hR]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ l : Fin (k + 1),
        ∑ j : Fin (k + 1), symMat k A j l * symMat k B l n * u ^ j.val =
          symMat k B l n * (A 0 0 * u + A 1 0) ^ l.val * (A 0 1 * u + A 1 1) ^ (k - l.val) := by
      intro l
      have h1 := sum_symMat_mul_pow k A l u 1
      simp only [one_pow, mul_one] at h1
      rw [mul_assoc, ← h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hinner]
    have h2 := sum_symMat_mul_pow k B n (A 0 0 * u + A 1 0) (A 0 1 * u + A 1 1)
    rw [h2]
    simp only [Fin.sum_univ_two]
    congr 1 <;> [congr 1; congr 1] <;> ring
  have hc := congrArg (fun p : ℂ[X] => p.coeff m.val) hpeq
  dsimp only [pL, pR] at hc
  rw [coeff_sum_C_X_pow] at hc
  exact hc

private lemma symMat_one (k : ℕ) : symMat k 1 = 1 := by
  ext m n
  simp only [symMat, symPoly, Matrix.one_apply, ↓reduceIte, zero_ne_one, one_ne_zero, map_one,
    map_zero, one_mul, add_zero, zero_mul, zero_add, one_pow, mul_one, Polynomial.coeff_X_pow]
  by_cases h : m = n
  · subst h; simp
  · have hval : m.val ≠ n.val := fun hv => h (Fin.ext hv)
    simp [h, hval]

private lemma symMat_transpose (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (m n : Fin (k + 1)) :
    (k.choose n.val : ℂ) * symMat k A m n = (k.choose m.val : ℂ) * symMat k Aᵀ n m := by
  let pL : ℂ[X] := ∑ j : Fin (k + 1), C ((k.choose n.val : ℂ) * symMat k A j n) * X ^ j.val
  let pR : ℂ[X] := ∑ j : Fin (k + 1), C ((k.choose j.val : ℂ) * symMat k Aᵀ n j) * X ^ j.val
  have hp : pL = pR := by
    refine Polynomial.funext fun u => ?_
    let qL : ℂ[X] :=
      ∑ l : Fin (k + 1),
        C (∑ j : Fin (k + 1), (k.choose l.val : ℂ) * symMat k A j l * u ^ j.val) * X ^ l.val
    let qR : ℂ[X] :=
      ∑ l : Fin (k + 1),
        C (∑ j : Fin (k + 1), (k.choose j.val : ℂ) * symMat k Aᵀ l j * u ^ j.val) * X ^ l.val
    have hq : qL = qR := by
      refine Polynomial.funext fun ξ => ?_
      have h1 : qL.eval ξ = ((A 0 0 * u + A 1 0) * ξ + (A 0 1 * u + A 1 1)) ^ k := by
        rw [add_pow, ← Fin.sum_univ_eq_sum_range, eval_sum_C_X_pow]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hs := sum_symMat_mul_pow k A l u 1
        simp only [one_pow, mul_one] at hs
        calc (∑ j : Fin (k + 1), (k.choose l.val : ℂ) * symMat k A j l * u ^ j.val) * ξ ^ l.val
            = (k.choose l.val : ℂ) * (∑ j : Fin (k + 1), symMat k A j l * u ^ j.val) *
                ξ ^ l.val := by rw [Finset.mul_sum]; simp_rw [mul_assoc]
          _ = (k.choose l.val : ℂ) *
                ((A 0 0 * u + A 1 0) ^ l.val * (A 0 1 * u + A 1 1) ^ (k - l.val)) *
                ξ ^ l.val := by rw [hs]
          _ = ((A 0 0 * u + A 1 0) * ξ) ^ l.val * (A 0 1 * u + A 1 1) ^ (k - l.val) *
                (k.choose l.val : ℂ) := by rw [mul_pow]; ring
      have h2 : qR.eval ξ = (u * (A 0 0 * ξ + A 0 1) + (A 1 0 * ξ + A 1 1)) ^ k := by
        rw [add_pow, ← Fin.sum_univ_eq_sum_range, eval_sum_C_X_pow]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hs := sum_symMat_mul_pow k Aᵀ j ξ 1
        simp only [one_pow, mul_one, Matrix.transpose_apply] at hs
        calc ∑ l : Fin (k + 1), (k.choose j.val : ℂ) * symMat k Aᵀ l j * u ^ j.val * ξ ^ l.val
            = (k.choose j.val : ℂ) * u ^ j.val *
                (∑ l : Fin (k + 1), symMat k Aᵀ l j * ξ ^ l.val) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by ring
          _ = (k.choose j.val : ℂ) * u ^ j.val *
                ((A 0 0 * ξ + A 0 1) ^ j.val * (A 1 0 * ξ + A 1 1) ^ (k - j.val)) := by rw [hs]
          _ = (u * (A 0 0 * ξ + A 0 1)) ^ j.val * (A 1 0 * ξ + A 1 1) ^ (k - j.val) *
                (k.choose j.val : ℂ) := by rw [mul_pow]; ring
      rw [h1, h2]
      congr 1
      ring
    have hqc := congrArg (fun p : ℂ[X] => p.coeff n.val) hq
    simp only [qL, qR, coeff_sum_C_X_pow] at hqc
    rw [eval_sum_C_X_pow, eval_sum_C_X_pow]
    exact hqc
  have hpc := congrArg (fun p : ℂ[X] => p.coeff m.val) hp
  simpa only [pL, pR, coeff_sum_C_X_pow] using hpc

private lemma symMat_map_conj (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (m n : Fin (k + 1)) :
    symMat k (A.map conj) m n = conj (symMat k A m n) := by
  have hpoly : symPoly k (A.map conj) n.val = (symPoly k A n.val).map (starRingEnd ℂ) := by
    simp [symPoly, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_C,
      Polynomial.map_X]
  simp only [symMat, hpoly, Polynomial.coeff_map]

private lemma symMat_conjTranspose (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (m n : Fin (k + 1)) :
    (k.choose m.val : ℂ) * symMat k Aᴴ n m = (k.choose n.val : ℂ) * conj (symMat k A m n) := by
  have hct : Aᴴ = Aᵀ.map conj := rfl
  rw [hct, symMat_map_conj]
  have ht := congrArg conj (symMat_transpose k A m n)
  simp only [map_mul, map_natCast] at ht
  exact ht.symm

private lemma trace_symMat_upper (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (h0 : A 1 0 = 0) :
    Matrix.trace (symMat k A) = ∑ n : Fin (k + 1), A 0 0 ^ n.val * A 1 1 ^ (k - n.val) := by
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [symMat, symPoly, h0, map_zero, add_zero, mul_pow, ← C_pow]
  rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
  simp [Polynomial.coeff_zero_eq_eval_zero]

private lemma trace_symMat_eq (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (symMat k A) =
      chebU2 k (A 0 0 + A 1 1) (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by
  by_cases hc : A 1 0 = 0
  · rw [trace_symMat_upper k A hc, chebU2_eq_sum, hc, mul_zero, sub_zero]
  · set Δ : ℂ := (A 0 0 - A 1 1) ^ 2 + 4 * A 0 1 * A 1 0
    have hdeg : (X ^ 2 - C Δ : ℂ[X]).degree ≠ 0 := by
      rw [Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 2)]; decide
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_root (X ^ 2 - C Δ) hdeg
    have hs2 : s ^ 2 = Δ := sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hs)
    set l₁ : ℂ := (A 0 0 + A 1 1 + s) / 2
    set l₂ : ℂ := A 0 0 + A 1 1 - l₁
    have hchar : l₁ ^ 2 - (A 0 0 + A 1 1) * l₁ + (A 0 0 * A 1 1 - A 0 1 * A 1 0) = 0 := by
      have : 4 * (l₁ ^ 2 - (A 0 0 + A 1 1) * l₁ + (A 0 0 * A 1 1 - A 0 1 * A 1 0)) = s ^ 2 - Δ := by
        simp only [l₁, Δ]; ring
      rw [hs2, sub_self] at this
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    set c : ℂ := A 1 0
    let P : Matrix (Fin 2) (Fin 2) ℂ := !![l₁ - A 1 1, 1; c, 0]
    let Q : Matrix (Fin 2) (Fin 2) ℂ := !![0, c⁻¹; 1, -(l₁ - A 1 1) * c⁻¹]
    let T : Matrix (Fin 2) (Fin 2) ℂ := !![l₁, 1; 0, l₂]
    have hQP : Q * P = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Q, P, Matrix.mul_apply, Fin.sum_univ_two, hc]
    have hPQ : P * Q = 1 := by
      ext i j; fin_cases i <;> fin_cases j
      all_goals simp [Q, P, Matrix.mul_apply, Fin.sum_univ_two, hc]
      ring
    have hQAP : Q * A * P = T := by
      have hc' : A 1 0 ≠ 0 := hc
      ext i j; fin_cases i <;> fin_cases j
      · simp [Q, P, T, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, c, l₂]
        field_simp [hc']; ring
      · simp [Q, P, T, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, c, l₂]
        field_simp [hc']
      · simp [Q, P, T, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, c, l₂]
        field_simp [hc']; simp only [c] at hchar; linear_combination -hchar
      · simp [Q, P, T, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, c, l₂]
        field_simp [hc']; ring
    have hAeq : A = P * T * Q := by
      calc A = 1 * A * 1 := by simp
        _ = (P * Q) * A * (P * Q) := by rw [hPQ]
        _ = P * (Q * A * P) * Q := by simp only [Matrix.mul_assoc]
        _ = P * T * Q := by rw [hQAP]
    have htr : Matrix.trace (symMat k A) = Matrix.trace (symMat k T) := by
      rw [hAeq, symMat_mul, symMat_mul, Matrix.trace_mul_comm (symMat k P * symMat k T),
        ← Matrix.mul_assoc, ← symMat_mul, hQP, symMat_one, one_mul]
    rw [htr, trace_symMat_upper k T (by simp [T]), chebU2_eq_sum]
    have hsum : T 0 0 + T 1 1 = A 0 0 + A 1 1 := by simp [T, l₂]
    have hprod : T 0 0 * T 1 1 = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
      simp only [T, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, l₂]
      linear_combination -hchar
    rw [hsum, hprod]

/-- Quaternion `2 × 2` complex matrix representation of `x ∈ ℝ⁴`. -/
private def quatMat (x : Space) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨x 0, x 1⟩, ⟨x 2, x 3⟩; ⟨-x 2, x 3⟩, ⟨x 0, -x 1⟩]

private lemma solidChebU_eq_chebU2 (x y : Space) : ∀ k : ℕ,
    ((solidChebU k x y : ℝ) : ℂ) =
      chebU2 k ((2 * ⟪x, y⟫_ℝ : ℝ) : ℂ) ((‖x‖ ^ 2 * ‖y‖ ^ 2 : ℝ) : ℂ)
  | 0 => by simp [solidChebU, chebU2]
  | 1 => by simp [solidChebU, chebU2]
  | k + 2 => by
    rw [solidChebU_add_two, chebU2, ← solidChebU_eq_chebU2 x y (k + 1),
      ← solidChebU_eq_chebU2 x y k]
    push_cast
    rfl

private lemma quatMat_mul_conjTranspose_trace_det (x y : Space) :
    let M := quatMat x * (quatMat y)ᴴ
    M 0 0 + M 1 1 = ((2 * ⟪x, y⟫_ℝ : ℝ) : ℂ) ∧
    M 0 0 * M 1 1 - M 0 1 * M 1 0 = ((‖x‖ ^ 2 * ‖y‖ ^ 2 : ℝ) : ℂ) := by
  have hinner : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
    simp; ring
  have hnx : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_four]
    simp [sq]
  have hny : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_four]
    simp [sq]
  constructor
  · apply Complex.ext <;>
      simp [quatMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hinner] <;>
      ring
  · rw [hnx, hny]
    apply Complex.ext <;>
      simp [quatMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        -Complex.ofReal_pow] <;> ring

/-- **Solid Chebyshev-U kernels on `ℝ⁴` are positive definite for all degrees `k : ℕ`.** -/
theorem isPositiveDefiniteKernel_solidChebU (k : ℕ) :
    IsPositiveDefiniteKernel (solidChebU k) := by
  have hchar : ∀ x y : Space,
      solidChebU k x y =
        ∑ m : Fin (k + 1), ∑ n : Fin (k + 1),
          ((k.choose n.val : ℝ) / (k.choose m.val : ℝ)) *
            (symMat k (quatMat x) m n * conj (symMat k (quatMat y) m n)).re := by
    intro x y
    have htd := quatMat_mul_conjTranspose_trace_det x y
    have htr : ((solidChebU k x y : ℝ) : ℂ) =
        Matrix.trace (symMat k (quatMat x * (quatMat y)ᴴ)) := by
      rw [trace_symMat_eq, htd.1, htd.2, solidChebU_eq_chebU2]
    have hmul : Matrix.trace (symMat k (quatMat x * (quatMat y)ᴴ)) =
        ∑ m : Fin (k + 1), ∑ n : Fin (k + 1),
          (((k.choose n.val : ℝ) / (k.choose m.val : ℝ) : ℝ) : ℂ) *
            (symMat k (quatMat x) m n * conj (symMat k (quatMat y) m n)) := by
      rw [symMat_mul]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      have hpos : (k.choose m.val : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ m.isLt)).ne'
      have hct := symMat_conjTranspose k (quatMat y) m n
      have hsol : symMat k (quatMat y)ᴴ n m =
          ((k.choose n.val : ℂ) / (k.choose m.val : ℂ)) * conj (symMat k (quatMat y) m n) := by
        rw [div_mul_eq_mul_div, eq_div_iff hpos, mul_comm]
        exact hct
      rw [hsol]
      push_cast
      ring
    have hre := congrArg Complex.re (htr.trans hmul)
    simpa only [Complex.ofReal_re, Complex.re_sum, Complex.re_ofReal_mul] using hre
  have hfun : solidChebU k = fun x y =>
      ∑ m : Fin (k + 1), ∑ n : Fin (k + 1),
        ((k.choose n.val : ℝ) / (k.choose m.val : ℝ)) *
          (symMat k (quatMat x) m n * conj (symMat k (quatMat y) m n)).re :=
    funext fun x => funext fun y => hchar x y
  rw [hfun]
  refine IsPositiveDefiniteKernel.finset_sum Finset.univ _ fun m _ =>
    IsPositiveDefiniteKernel.finset_sum Finset.univ _ fun n _ => ?_
  exact (IsPositiveDefiniteKernel.of_complex_outer
    (fun x => symMat k (quatMat x) m n)).smul (by positivity)

end SolidChebU

end MathlibExt.Geometry.ThreePointPackingBound
