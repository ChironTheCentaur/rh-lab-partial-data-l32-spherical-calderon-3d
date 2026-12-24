/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D

/-!
# AH80 rung 7c, part R1: partial weak DtN data with a zero-Dirichlet piece (ℝ³)

Isakov's partial-data problem: the Dirichlet data vanish on an inaccessible part `Γ₀` of `∂Ω`
(here a piece of a sphere), and the Neumann data are read on the rest. In the AH94 weak `H¹`
language the admissible Dirichlet data form a closed subspace `V ⊆ H¹(Ω)` containing
`H¹₀(Ω)`, for instance `H10DomOff hb Γ₀` (closure of `C²` functions whose support misses `Γ₀`).

* **`HasEqualWeakH1DtNDomOn hB₁ hB₂ V`**: `⟨Λ₁ g, h⟩ = ⟨Λ₂ g, h⟩` for all `g, h ∈ V`.
* **`weakDirichletLiftDom_mem`**: Dirichlet lifts of data in `V` stay in `V`.
* **`form_lift_sub_of_hasEqualWeakH1DtNDomOn`**: for a `B₂`-solution `v ∈ V`, the `H¹₀`
  function `w = u¹_v - v` satisfies `B₁(w, g) = B₂(v, g) - B₁(v, g)` for every `g ∈ V`
  (no layer on the accessible part; an unknown layer may sit on `Γ₀`).
* **`alessandrini_solutions_of_hasEqualWeakH1DtNDomOn`** and its Schrödinger form
  **`integral_sub_mul_mul_eq_zero_of_hasEqualWeakH1DtNDomOn`**: `∫_Ω (q₁ - q₂) u₁ u₂ = 0` for
  `H¹(Ω)` solutions `u₁, u₂ ∈ V`.
* **`embH1Dom_mem_H10DomOff_sphere`**: a `C²` function on `ℝ³` that vanishes on the sphere
  `‖x - c‖ = ρ` lies in `H10DomOff hb (sphere c ρ)` (radial cutoff `χ(n(‖x-c‖² - ρ²))`, dominated
  convergence). This is what lets odd Kelvin reflections of test functions (rung R2) serve as
  partial-data test functions.

Plan of the whole rung: `/mnt/project-files/board-1215-sidework/AH80-spherical-kelvin/r7c/PLAN.md`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.SphericalIsakovPartialData3D

open MeasureTheory Filter Topology Real
open scoped RealInnerProductSpace ENNReal
open MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D (schrodFormDom_sub)
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D (jet4)
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D (gradVec)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1 — Partial data on a subspace of Dirichlet data -/

section Partial

variable {Ω : Set E3} {hΩ : MeasurableSet Ω} {B₁ B₂ : H1Dom Ω →L[ℝ] H1Dom Ω →L[ℝ] ℝ}

/-- **Equal partial weak DtN data:** the two pairings agree on Dirichlet data `g, h ∈ V`. -/
def HasEqualWeakH1DtNDomOn (hB₁ : IsDomWellPosedForm hΩ B₁) (hB₂ : IsDomWellPosedForm hΩ B₂)
    (V : Submodule ℝ (H1Dom Ω)) : Prop :=
  ∀ g ∈ V, ∀ h ∈ V, weakDtNPairingDom hB₁ g h = weakDtNPairingDom hB₂ g h

/-- Full data is the case `V = ⊤`. -/
theorem hasEqualWeakH1DtNDomOn_top_iff (hB₁ : IsDomWellPosedForm hΩ B₁)
    (hB₂ : IsDomWellPosedForm hΩ B₂) :
    HasEqualWeakH1DtNDomOn hB₁ hB₂ ⊤ ↔ HasEqualWeakH1DtNDom hB₁ hB₂ :=
  ⟨fun h g k => h g trivial k trivial, fun h g _ k _ => h g k⟩

/-- Restricting the data subspace keeps the equality. -/
theorem HasEqualWeakH1DtNDomOn.mono {hB₁ : IsDomWellPosedForm hΩ B₁}
    {hB₂ : IsDomWellPosedForm hΩ B₂} {V W : Submodule ℝ (H1Dom Ω)}
    (h : HasEqualWeakH1DtNDomOn hB₁ hB₂ V) (hWV : W ≤ V) : HasEqualWeakH1DtNDomOn hB₁ hB₂ W :=
  fun g hg k hk => h g (hWV hg) k (hWV hk)

/-- Dirichlet lifts of data in `V ⊇ H¹₀(Ω)` stay in `V`. -/
theorem weakDirichletLiftDom_mem (hB : IsDomWellPosedForm hΩ B₁) {V : Submodule ℝ (H1Dom Ω)}
    (hV : H10Dom hΩ ≤ V) {g : H1Dom Ω} (hg : g ∈ V) : weakDirichletLiftDom hB g ∈ V := by
  have h := V.add_mem (hV (weakDirichletLiftDom_sub_mem hB g)) hg
  rwa [sub_add_cancel] at h

/-- **Step A with partial data.** For a `B₂`-solution `v ∈ V`, `w = u¹_v - v ∈ H¹₀(Ω)` satisfies
`B₁(w, g) = B₂(v, g) - B₁(v, g)` for every `g ∈ V`. -/
theorem form_lift_sub_of_hasEqualWeakH1DtNDomOn {hB₁ : IsDomWellPosedForm hΩ B₁}
    {hB₂ : IsDomWellPosedForm hΩ B₂} {V : Submodule ℝ (H1Dom Ω)}
    (hEq : HasEqualWeakH1DtNDomOn hB₁ hB₂ V) {v : H1Dom Ω} (hvV : v ∈ V)
    (hv : ∀ e ∈ H10Dom hΩ, B₂ v e = 0) {g : H1Dom Ω} (hg : g ∈ V) :
    B₁ (weakDirichletLiftDom hB₁ v - v) g = B₂ v g - B₁ v g := by
  rw [map_sub, sub_apply]
  congr 1
  rw [← weakDtNPairingDom_eq_left hB₁, hEq v hvV g hg, weakDtNPairingDom_eq_left hB₂,
    weakDirichletLiftDom_eq_self hB₂ hv]

/-- **Partial-data Alessandrini for solutions.** If `u₁ ∈ V` is a `B₁`-solution, `u₂ ∈ V` a
`B₂`-solution, and the pairings agree on `V`, then `B₁ u₁ u₂ = B₂ u₁ u₂`. -/
theorem alessandrini_solutions_of_hasEqualWeakH1DtNDomOn {hB₁ : IsDomWellPosedForm hΩ B₁}
    {hB₂ : IsDomWellPosedForm hΩ B₂} {V : Submodule ℝ (H1Dom Ω)}
    (hEq : HasEqualWeakH1DtNDomOn hB₁ hB₂ V) {u₁ u₂ : H1Dom Ω} (h₁ : u₁ ∈ V) (h₂ : u₂ ∈ V)
    (hu₁ : ∀ e ∈ H10Dom hΩ, B₁ u₁ e = 0) (hu₂ : ∀ e ∈ H10Dom hΩ, B₂ u₂ e = 0) :
    B₁ u₁ u₂ = B₂ u₁ u₂ := by
  have h := weakDtNPairingDom_alessandrini hB₁ hB₂ u₁ u₂
  rw [hEq u₁ h₁ u₂ h₂, sub_self, weakDirichletLiftDom_eq_self hB₁ hu₁,
    weakDirichletLiftDom_eq_self hB₂ hu₂] at h
  linarith

end Partial

/-- **Schrödinger form.** Equal partial data on `V` give `∫_Ω (q₁ - q₂) u₁ u₂ = 0` for `H¹(Ω)`
solutions `u₁, u₂ ∈ V` of `-Δ + q₁`, `-Δ + q₂`. -/
theorem integral_sub_mul_mul_eq_zero_of_hasEqualWeakH1DtNDomOn {Ω : Set E3}
    {hΩ : MeasurableSet Ω} {q₁ q₂ : E3 → ℝ} {q₁L q₂L : Lp ℝ ∞ (μDom Ω)}
    (hq₁L : q₁L =ᵐ[μDom Ω] q₁) (hq₂L : q₂L =ᵐ[μDom Ω] q₂) {M : ℝ}
    (hq₁m : AEStronglyMeasurable q₁ (μDom Ω)) (hq₂m : AEStronglyMeasurable q₂ (μDom Ω))
    (hq₁M : ∀ x ∈ Ω, |q₁ x| ≤ M) (hq₂M : ∀ x ∈ Ω, |q₂ x| ≤ M)
    {hB₁ : SchrodWellPosedDom hΩ q₁L} {hB₂ : SchrodWellPosedDom hΩ q₂L}
    {V : Submodule ℝ (H1Dom Ω)} (hEq : HasEqualWeakH1DtNDomOn hB₁ hB₂ V)
    {u₁ u₂ : H1Dom Ω} (h₁ : u₁ ∈ V) (h₂ : u₂ ∈ V)
    (hu₁ : ∀ e ∈ H10Dom hΩ, schrodFormDom Ω q₁L u₁ e = 0)
    (hu₂ : ∀ e ∈ H10Dom hΩ, schrodFormDom Ω q₂L u₂ e = 0) :
    ∫ x in Ω, ((q₁ x - q₂ x) * (u₁.1 x : EuclideanSpace ℝ (Fin 4)) 0) *
      (u₂.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
  have hA := alessandrini_solutions_of_hasEqualWeakH1DtNDomOn hEq h₁ h₂ hu₁ hu₂
  have hS := schrodFormDom_sub hq₂L hq₁L hΩ hq₂m hq₁m hq₂M hq₁M u₁ u₂
  rw [hA, sub_self] at hS
  rw [hS]

/-! ## Section 2 — `C²` functions vanishing on a sphere have zero trace there -/

/-- `embH1Dom` only sees the function. -/
theorem embH1Dom_congr {Ω : Set E3} {u v : E3 → ℝ} (h : u = v) (hu : ContDiff ℝ 1 u)
    (hv : ContDiff ℝ 1 v) (hmu : MemLp (jet4 u) 2 (μDom Ω)) (hmv : MemLp (jet4 v) 2 (μDom Ω)) :
    embH1Dom u hu hmu = embH1Dom v hv hmv := by
  subst h; rfl

/-- The radial cutoff profile: `1` on `[-1, 1]`, `0` off `(-2, 2)`. -/
def sphCutBump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, by norm_num⟩

/-- The radial cutoff `η_n(x) = χ((n+1)(‖x - c‖² - ρ²))`; it is `1` near the sphere. -/
def sphCut (c : E3) (ρ : ℝ) (n : ℕ) (x : E3) : ℝ :=
  sphCutBump (((n : ℝ) + 1) * (‖x - c‖ ^ 2 - ρ ^ 2))

lemma contDiff_sphCut (c : E3) (ρ : ℝ) (n : ℕ) : ContDiff ℝ 2 (sphCut c ρ n) := by
  unfold sphCut
  exact sphCutBump.contDiff.comp (contDiff_const.mul ((contDiff_norm_sq ℝ).comp
    (contDiff_id.sub contDiff_const) |>.sub contDiff_const))

lemma sphCut_nonneg (c : E3) (ρ : ℝ) (n : ℕ) (x : E3) : 0 ≤ sphCut c ρ n x :=
  sphCutBump.nonneg

lemma sphCut_le_one (c : E3) (ρ : ℝ) (n : ℕ) (x : E3) : sphCut c ρ n x ≤ 1 :=
  sphCutBump.le_one

/-- `η_n = 1` on the open shell `(n+1)|‖x-c‖² - ρ²| < 1`. -/
lemma sphCut_eq_one {c : E3} {ρ : ℝ} {n : ℕ} {x : E3}
    (hx : |((n : ℝ) + 1) * (‖x - c‖ ^ 2 - ρ ^ 2)| ≤ 1) : sphCut c ρ n x = 1 := by
  unfold sphCut
  exact sphCutBump.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hx)

/-- `η_n = 0` where `(n+1)|‖x-c‖² - ρ²| ≥ 2`. -/
lemma sphCut_eq_zero {c : E3} {ρ : ℝ} {n : ℕ} {x : E3}
    (hx : 2 ≤ |((n : ℝ) + 1) * (‖x - c‖ ^ 2 - ρ ^ 2)|) : sphCut c ρ n x = 0 := by
  unfold sphCut
  refine Function.notMem_support.1 fun h => ?_
  rw [sphCutBump.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at h
  exact absurd hx (not_le.2 h)

/-- Mean-value bound: a `C¹` function vanishing on the sphere is `O(|‖x-c‖² - ρ²|)` on a closed
ball around `c`. -/
lemma abs_le_of_vanish_on_sphere {ψ : E3 → ℝ} (hψ : ContDiff ℝ 1 ψ) {c : E3} {ρ R A : ℝ}
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hA : ∀ y ∈ Metric.closedBall c R, ‖fderiv ℝ ψ y‖ ≤ A)
    (hvan : ∀ y, ‖y - c‖ = ρ → ψ y = 0) {x : E3} (hx : x ∈ Metric.closedBall c R) :
    |ψ x| ≤ A / ρ * |‖x - c‖ ^ 2 - ρ ^ 2| := by
  have hconv : Convex ℝ (Metric.closedBall c R) := convex_closedBall c R
  have hdiff : ∀ y ∈ Metric.closedBall c R, DifferentiableAt ℝ ψ y :=
    fun y _ => (hψ.differentiable one_ne_zero) y
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA c (Metric.mem_closedBall_self (hρ.le.trans hρR)))
  -- a point `y` of the sphere with `‖x - y‖ = |‖x - c‖ - ρ|`
  obtain ⟨y, hy, hxy⟩ : ∃ y, ‖y - c‖ = ρ ∧ ‖x - y‖ ≤ |‖x - c‖ - ρ| := by
    by_cases hxc : x = c
    · subst hxc
      obtain ⟨e, he⟩ := exists_norm_eq E3 hρ.le
      refine ⟨x + e, by simpa using he, ?_⟩
      simp [he, abs_of_pos hρ]
    · have hn : 0 < ‖x - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hxc)
      refine ⟨c + (ρ / ‖x - c‖) • (x - c), ?_, le_of_eq ?_⟩
      · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hρ hn),
          div_mul_cancel₀ _ hn.ne']
      · have : x - (c + (ρ / ‖x - c‖) • (x - c)) = (1 - ρ / ‖x - c‖) • (x - c) := by
          rw [sub_smul, one_smul]; abel
        rw [this, norm_smul, Real.norm_eq_abs, ← abs_of_pos hn, ← abs_mul, abs_of_pos hn,
          sub_mul, one_mul, div_mul_cancel₀ _ hn.ne']
  have hyB : y ∈ Metric.closedBall c R := by
    rw [Metric.mem_closedBall, dist_eq_norm, hy]; exact hρR
  have hmv := hconv.norm_image_sub_le_of_norm_fderiv_le hdiff hA hyB hx
  rw [hvan y hy, sub_zero, Real.norm_eq_abs] at hmv
  have hd : |‖x - c‖ - ρ| ≤ |‖x - c‖ ^ 2 - ρ ^ 2| / ρ := by
    rw [le_div_iff₀ hρ, show ‖x - c‖ ^ 2 - ρ ^ 2 = (‖x - c‖ - ρ) * (‖x - c‖ + ρ) by ring,
      abs_mul, abs_of_pos (by positivity : 0 < ‖x - c‖ + ρ)]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (x - c)]) (abs_nonneg _)
  calc |ψ x| ≤ A * ‖x - y‖ := hmv
    _ ≤ A * (|‖x - c‖ ^ 2 - ρ ^ 2| / ρ) := mul_le_mul_of_nonneg_left (hxy.trans hd) hA0
    _ = A / ρ * |‖x - c‖ ^ 2 - ρ ^ 2| := by ring

/-- Derivative bound for the radial cutoff. -/
lemma norm_fderiv_sphCut_le {c : E3} {ρ : ℝ} (n : ℕ) (x : E3) :
    ‖fderiv ℝ (sphCut c ρ n) x‖ ≤
      ‖fderiv ℝ sphCutBump (((n : ℝ) + 1) * (‖x - c‖ ^ 2 - ρ ^ 2))‖ *
        (((n : ℝ) + 1) * (2 * ‖x - c‖)) := by
  set g : E3 → ℝ := fun y => ((n : ℝ) + 1) * (‖y - c‖ ^ 2 - ρ ^ 2) with hg
  set D : E3 →L[ℝ] ℝ := ((n : ℝ) + 1) • (2 • (innerSL ℝ (x - c)).comp
    (ContinuousLinearMap.id ℝ E3)) with hD
  have hgd : HasFDerivAt g D x := by
    have h1 := ((hasFDerivAt_id x).sub_const c).norm_sq
    exact (h1.sub_const (ρ ^ 2)).const_mul ((n : ℝ) + 1)
  have hχd := (sphCutBump.contDiff (n := 1)).differentiable one_ne_zero (g x)
  have hcomp : HasFDerivAt (sphCut c ρ n) ((fderiv ℝ sphCutBump (g x)).comp D) x :=
    hχd.hasFDerivAt.comp x hgd
  rw [hcomp.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [hD, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h3 : ‖(innerSL ℝ (x - c)).comp (ContinuousLinearMap.id ℝ E3)‖ ≤ ‖x - c‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      rw [innerSL_apply_norm]
      exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)
  refine norm_nsmul_le.trans ?_
  push_cast
  linarith

/-- **Zero trace on the sphere.** A `C²` function on `ℝ³` vanishing on `‖x - c‖ = ρ` lies in
`H10DomOff hb (sphere c ρ)` (on any bounded `Ω`). -/
theorem embH1Dom_mem_H10DomOff_sphere {Ω : Set E3} (hb : Bornology.IsBounded Ω) {c : E3}
    {ρ : ℝ} (hρ : 0 < ρ) {ψ : E3 → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hvan : ∀ y, ‖y - c‖ = ρ → ψ y = 0) :
    embH1Dom ψ (hψ.of_le (by norm_num)) (memLp_jet4_of_isBounded hb (hψ.of_le (by norm_num))) ∈
      H10DomOff hb (Metric.sphere c ρ) := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  -- the ball containing `Ω`
  obtain ⟨R₀, hR₀⟩ := hb.subset_closedBall c
  set R : ℝ := max R₀ ρ with hR_def
  have hρR : ρ ≤ R := le_max_right _ _
  have hΩR : Ω ⊆ Metric.closedBall c R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  -- bounds
  obtain ⟨A, hA⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn
    ((hψ.continuous_fderiv (by norm_num)).continuousOn)
  obtain ⟨A₀, hA₀⟩ :=
    (isCompact_closedBall c R).exists_bound_of_continuousOn hψ.continuous.continuousOn
  obtain ⟨Cχ, hCχ⟩ : ∃ C, ∀ t, ‖fderiv ℝ sphCutBump t‖ ≤ C :=
    ((sphCutBump.contDiff (n := 1)).continuous_fderiv one_ne_zero).bounded_above_of_compact_support
      (sphCutBump.hasCompactSupport.fderiv (𝕜 := ℝ))
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA c (Metric.mem_closedBall_self (hρ.le.trans hρR)))
  have hCχ0 : 0 ≤ Cχ := (norm_nonneg _).trans (hCχ 0)
  -- the approximants
  set ψn : ℕ → E3 → ℝ := fun n x => ψ x * (1 - sphCut c ρ n x) with hψn_def
  set dn : ℕ → E3 → ℝ := fun n x => ψ x * sphCut c ρ n x with hdn_def
  have hψnC : ∀ n, ContDiff ℝ 2 (ψn n) := fun n =>
    hψ.mul (contDiff_const.sub (contDiff_sphCut c ρ n))
  have hdnC : ∀ n, ContDiff ℝ 2 (dn n) := fun n => hψ.mul (contDiff_sphCut c ρ n)
  have hsplit : ∀ n, ψ = ψn n + dn n := fun n => funext fun x => by
    simp only [hψn_def, hdn_def, Pi.add_apply]; ring
  -- `ψn n` has support off the sphere
  have hsupp : ∀ n, Disjoint (tsupport (ψn n)) (Metric.sphere c ρ) := by
    intro n
    rw [Set.disjoint_right]
    intro y hy hyT
    set U : Set E3 := {z | |((n : ℝ) + 1) * (‖z - c‖ ^ 2 - ρ ^ 2)| < 1} with hU
    have hUo : IsOpen U := isOpen_lt (by fun_prop) continuous_const
    have hyU : y ∈ U := by
      rw [hU, Set.mem_ofPred_eq, mem_sphere_iff_norm.1 hy]; simp
    have hz : ∀ z ∈ U, ψn n z = 0 := fun z hz => by
      simp only [hψn_def, sphCut_eq_one (le_of_lt hz), sub_self, mul_zero]
    exact (notMem_tsupport_iff_eventuallyEq.2
      (Filter.eventually_of_mem (hUo.mem_nhds hyU) hz)) hyT
  -- `H¹` norm of the remainder tends to zero
  have hmd : ∀ n, MemLp (jet4 (dn n)) 2 (μDom Ω) := fun n =>
    memLp_jet4_of_isBounded hb ((hdnC n).of_le (by norm_num))
  have hfin : IsFiniteMeasure (μDom Ω) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  have hsph : (volume : Measure E3) (Metric.sphere c ρ) = 0 :=
    Measure.addHaar_sphere volume c ρ
  have hae : ∀ᵐ x ∂(μDom Ω), ‖x - c‖ ≠ ρ := by
    refine ae_restrict_of_ae ?_
    refine measure_mono_null (fun x hx => ?_) hsph
    have hx' : ‖x - c‖ = ρ := by simpa using hx
    exact mem_sphere_iff_norm.2 hx'
  -- eventually `dn n` vanishes near each point off the sphere
  have hev : ∀ x, ‖x - c‖ ≠ ρ → ∀ᶠ n in atTop, dn n =ᶠ[𝓝 x] 0 := by
    intro x hx
    have hs : 0 < |‖x - c‖ ^ 2 - ρ ^ 2| := abs_pos.2 (by
      intro h
      apply hx
      have h2 : ‖x - c‖ ^ 2 = ρ ^ 2 := by linarith
      exact (pow_left_inj₀ (norm_nonneg _) hρ.le two_ne_zero).1 h2)
    obtain ⟨N, hN⟩ := exists_nat_gt (3 / |‖x - c‖ ^ 2 - ρ ^ 2|)
    refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    set U : Set E3 := {z | 2 < |((n : ℝ) + 1) * (‖z - c‖ ^ 2 - ρ ^ 2)|} with hU
    have hUo : IsOpen U := isOpen_lt continuous_const (by fun_prop)
    have hxU : x ∈ U := by
      rw [hU, Set.mem_ofPred_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      have : 3 < ((n : ℝ) + 1) * |‖x - c‖ ^ 2 - ρ ^ 2| := by
        rw [div_lt_iff₀ hs] at hN; nlinarith
      linarith
    exact Filter.eventually_of_mem (hUo.mem_nhds hxU) fun z hz => by
      simp only [hdn_def, Pi.zero_apply, sphCut_eq_zero (le_of_lt hz), mul_zero]
  -- pointwise bounds on `Ω`
  set Bd : ℝ := A + A / ρ * 2 * (Cχ * (2 * R)) with hBd
  have hval : ∀ n, ∀ x ∈ Metric.closedBall c R, |dn n x| ≤ A₀ := fun n x hx => by
    simp only [hdn_def, abs_mul, abs_of_nonneg (sphCut_nonneg c ρ n x)]
    have h1 := hA₀ x hx
    rw [Real.norm_eq_abs] at h1
    nlinarith [sphCut_le_one c ρ n x, sphCut_nonneg c ρ n x, abs_nonneg (ψ x)]
  have hgrad : ∀ n, ∀ x ∈ Metric.closedBall c R, ‖fderiv ℝ (dn n) x‖ ≤ Bd := by
    intro n x hxR
    have hd : HasFDerivAt (dn n) (ψ x • fderiv ℝ (sphCut c ρ n) x +
        sphCut c ρ n x • fderiv ℝ ψ x) x :=
      ((hψ1.differentiable one_ne_zero) x).hasFDerivAt.mul
        (((contDiff_sphCut c ρ n).differentiable (by norm_num)) x).hasFDerivAt
    rw [hd.fderiv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sphCut_nonneg c ρ n x)]
    have h2 : sphCut c ρ n x * ‖fderiv ℝ ψ x‖ ≤ A := by
      have := hA x hxR
      nlinarith [sphCut_le_one c ρ n x, sphCut_nonneg c ρ n x, norm_nonneg (fderiv ℝ ψ x)]
    have h1 : |ψ x| * ‖fderiv ℝ (sphCut c ρ n) x‖ ≤ A / ρ * 2 * (Cχ * (2 * R)) := by
      set s := ((n : ℝ) + 1) * (‖x - c‖ ^ 2 - ρ ^ 2) with hs
      have hDη := norm_fderiv_sphCut_le (c := c) (ρ := ρ) n x
      have hxc : ‖x - c‖ ≤ R := by rwa [Metric.mem_closedBall, dist_eq_norm] at hxR
      by_cases hsmall : |s| < 2
      · have hψb := abs_le_of_vanish_on_sphere hψ1 hρ hρR hA hvan hxR
        have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hs' : |‖x - c‖ ^ 2 - ρ ^ 2| * ((n : ℝ) + 1) ≤ 2 := by
          rw [hs, abs_mul, abs_of_pos hnpos] at hsmall; linarith
        calc |ψ x| * ‖fderiv ℝ (sphCut c ρ n) x‖
            ≤ (A / ρ * |‖x - c‖ ^ 2 - ρ ^ 2|) * (Cχ * (((n : ℝ) + 1) * (2 * ‖x - c‖))) := by
              refine mul_le_mul hψb (hDη.trans (mul_le_mul_of_nonneg_right (hCχ _)
                (by positivity))) (norm_nonneg _) (by positivity)
          _ = A / ρ * (|‖x - c‖ ^ 2 - ρ ^ 2| * ((n : ℝ) + 1)) * (Cχ * (2 * ‖x - c‖)) := by ring
          _ ≤ A / ρ * 2 * (Cχ * (2 * R)) := by
              have hAρ : 0 ≤ A / ρ := div_nonneg hA0 hρ.le
              refine mul_le_mul (mul_le_mul_of_nonneg_left hs' hAρ)
                (mul_le_mul_of_nonneg_left (by linarith) hCχ0) (by positivity) (by positivity)
      · have hz : fderiv ℝ sphCutBump s = 0 := by
          have h0 : sphCutBump s = 0 := by
            refine Function.notMem_support.1 fun h => hsmall ?_
            rw [sphCutBump.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at h
            exact h
          have hmin : IsLocalMin (⇑sphCutBump) s :=
            Filter.Eventually.of_forall fun t => by rw [h0]; exact sphCutBump.nonneg
          exact hmin.fderiv_eq_zero
        rw [hz, norm_zero, zero_mul] at hDη
        have : ‖fderiv ℝ (sphCut c ρ n) x‖ = 0 := le_antisymm hDη (norm_nonneg _)
        rw [this, mul_zero]; positivity
    simp only [hBd]; nlinarith
  -- dominated convergence for both parts of the `H¹` norm
  have hBall : ∀ {P : E3 → Prop}, (∀ x ∈ Metric.closedBall c R, P x) → ∀ᵐ x ∂(μDom Ω), P x :=
    fun hP => ae_restrict_of_ae_restrict_of_subset hΩR
      (ae_restrict_of_forall_mem measurableSet_closedBall hP)
  have hgv : ∀ n x i, |gradVec (dn n) x i| ≤ ‖fderiv ℝ (dn n) x‖ := fun n x i => by
    have := (fderiv ℝ (dn n) x).le_opNorm (EuclideanSpace.single i 1)
    have h1 : ‖(EuclideanSpace.single i (1 : ℝ) : E3)‖ = 1 := by simp
    rw [h1, mul_one, Real.norm_eq_abs] at this
    exact this
  have hT1 : Tendsto (fun n => ∫ x, (dn n x) ^ 2 ∂(μDom Ω)) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μDom Ω)
      (F := fun n x => (dn n x) ^ 2) (f := fun _ => (0 : ℝ)) (fun _ => A₀ ^ 2)
      (fun n => ((hdnC n).continuous.pow 2).aestronglyMeasurable) (integrable_const _)
      (fun n => hBall fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (abs_le.1 (hval n x hx)).1 (abs_le.1 (hval n x hx)).2)
      (by
        filter_upwards [hae] with x hx
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev x hx] with n hn
        rw [hn.eq_of_nhds]; simp)
    simpa using h
  have hT2 : Tendsto (fun n => ∫ x, ∑ i : Fin 3, (gradVec (dn n) x i) ^ 2 ∂(μDom Ω)) atTop
      (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μDom Ω)
      (F := fun n x => ∑ i : Fin 3, (gradVec (dn n) x i) ^ 2) (f := fun _ => (0 : ℝ))
      (fun _ => 3 * Bd ^ 2)
      (fun n => (continuous_finsetSum _ fun i _ =>
        (MathlibExt.Analysis.Scattering.SphericalKelvinAlessandrini3D.continuous_gradVec
          ((hdnC n).of_le (by norm_num)) i).pow 2).aestronglyMeasurable) (integrable_const _)
      (fun n => hBall fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
        have hb' : ∀ i, (gradVec (dn n) x i) ^ 2 ≤ Bd ^ 2 := fun i => by
          have h1 := (hgv n x i).trans (hgrad n x hx)
          exact sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
        calc ∑ i : Fin 3, (gradVec (dn n) x i) ^ 2 ≤ ∑ _i : Fin 3, Bd ^ 2 :=
              Finset.sum_le_sum fun i _ => hb' i
          _ = 3 * Bd ^ 2 := by simp)
      (by
        filter_upwards [hae] with x hx
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev x hx] with n hn
        have hf : fderiv ℝ (dn n) x = 0 := by
          rw [hn.fderiv_eq]; exact fderiv_const_apply _
        simp [gradVec, hf])
    simpa using h
  have hnorm : ∀ n, ‖embH1Dom (dn n) ((hdnC n).of_le (by norm_num)) (hmd n)‖ ^ 2 =
      (∫ x, (dn n x) ^ 2 ∂(μDom Ω)) + ∫ x, ∑ i : Fin 3, (gradVec (dn n) x i) ^ 2 ∂(μDom Ω) :=
    fun n => by
    rw [h1Dom_norm_sq_eq, h1ValNormSqDom_embH1Dom, h1GradNormSqDom_embH1Dom]
  have hTn : Tendsto (fun n => ‖embH1Dom (dn n) ((hdnC n).of_le (by norm_num)) (hmd n)‖)
      atTop (𝓝 0) := by
    have hsq : Tendsto (fun n => ‖embH1Dom (dn n) ((hdnC n).of_le (by norm_num)) (hmd n)‖ ^ 2)
        atTop (𝓝 0) := by
      simp_rw [hnorm]; simpa using hT1.add hT2
    have := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this
  -- the approximants converge to `ψ` in `H¹(Ω)`
  have hmψn : ∀ n, MemLp (jet4 (ψn n)) 2 (μDom Ω) := fun n =>
    memLp_jet4_of_isBounded hb ((hψnC n).of_le (by norm_num))
  have hdecomp : ∀ n, embH1Dom ψ hψ1 (memLp_jet4_of_isBounded hb hψ1) =
      embH1Dom (ψn n) ((hψnC n).of_le (by norm_num)) (hmψn n) +
        embH1Dom (dn n) ((hdnC n).of_le (by norm_num)) (hmd n) := fun n => by
    rw [← embH1Dom_add _ _ _ _ (by rw [← hsplit n]; exact memLp_jet4_of_isBounded hb hψ1)]
    exact embH1Dom_congr (hsplit n) _ _ _ _
  have hconv : Tendsto (fun n => embH1Dom (ψn n) ((hψnC n).of_le (by norm_num)) (hmψn n))
      atTop (𝓝 (embH1Dom ψ hψ1 (memLp_jet4_of_isBounded hb hψ1))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine hTn.congr fun n => ?_
    rw [hdecomp n, sub_add_cancel_left, norm_neg]
  exact (isClosed_H10DomOff hb _).mem_of_tendsto hconv
    (Eventually.of_forall fun n => embH1Dom_mem_H10DomOff hb (hψnC n) (hsupp n) _)

end MathlibExt.Analysis.Scattering.SphericalIsakovPartialData3D
