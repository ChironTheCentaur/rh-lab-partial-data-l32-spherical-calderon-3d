/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Topology.Order.Compact

/-!
# Resolvent of the almost Mathieu operator

Resolvent identities, joint continuity in the parameters, and the exact resolvent norm of a
bounded self-adjoint operator on `ℓ²(ℤ, ℂ)`. The resolvent is Mathlib's
`resolvent T z = Ring.inverse (algebraMap ℂ _ z - T)`.

## Main results

* `resolvent_sub_resolvent` : first resolvent identity
  `R(z) - R(w) = (w - z) • (R(z) * R(w))`.
* `resolvent_sub_resolvent_op` : second resolvent identity
  `R_A(z) - R_B(z) = R_A(z) * (A - B) * R_B(z)`.
* `continuous_almostMathieuCLM_joint` : `(λ, θ) ↦ H_{α, λ, θ}` is continuous in operator norm.
* `isOpen_setOf_mem_resolventSet_almostMathieuCLM` : the parameters `(λ, θ)` with
  `z ∈ ρ(H_{α, λ, θ})` form an open set.
* `continuousOn_resolvent_almostMathieuCLM` : the resolvent is continuous in `(λ, θ)` on that set.
* `norm_resolvent_eq_inv_sInf_dist` : for self-adjoint `B` and `z ∈ ρ(B)`,
  `‖R_B(z)‖ = (dist(z, σ(B)))⁻¹`.
* `norm_resolvent_almostMathieuCLM` : the same identity for `H_{α, λ, θ}`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

open Set

open MathlibExt.Analysis.InnerProductSpace.BilateralShiftOperator

private instance instNontrivialEllTwoResolvent : Nontrivial EllTwo := by
  refine ⟨⟨lp.single 2 (0 : ℤ) (1 : ℂ), 0, ?_⟩⟩
  intro h
  have h0 := congrArg (fun u : EllTwo => u 0) h
  simp at h0

private instance instNontrivialEllTwoOpResolvent : Nontrivial (EllTwo →L[ℂ] EllTwo) := by
  refine ⟨⟨1, 0, ?_⟩⟩
  intro h
  have h0 := congrArg (fun T : EllTwo →L[ℂ] EllTwo => T (lp.single 2 (0 : ℤ) (1 : ℂ)) 0) h
  simp at h0

section ResolventIdentities

/-- **First resolvent identity.** For `z, w` in the resolvent set of `A`,
`R_A(z) - R_A(w) = (w - z) • (R_A(z) * R_A(w))`. -/
theorem resolvent_sub_resolvent {A : EllTwo →L[ℂ] EllTwo} {z w : ℂ}
    (hz : z ∈ resolventSet ℂ A) (hw : w ∈ resolventSet ℂ A) :
    resolvent A z - resolvent A w = (w - z) • (resolvent A z * resolvent A w) := by
  have hz' : IsUnit (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - A) := hz
  have hw' : IsUnit (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) w - A) := hw
  rw [spectrum.resolvent_eq hz', spectrum.resolvent_eq hw']
  have hdiff : (hw'.unit : EllTwo →L[ℂ] EllTwo) - hz'.unit =
      algebraMap ℂ (EllTwo →L[ℂ] EllTwo) (w - z) := by
    rw [hw'.unit_spec, hz'.unit_spec, sub_sub_sub_cancel_right, map_sub]
  calc (↑hz'.unit⁻¹ : EllTwo →L[ℂ] EllTwo) - ↑hw'.unit⁻¹
      = ↑hz'.unit⁻¹ * (↑hw'.unit - ↑hz'.unit) * ↑hw'.unit⁻¹ := by
        rw [mul_sub, sub_mul, Units.inv_mul, one_mul, mul_assoc, Units.mul_inv, mul_one]
    _ = (w - z) • ((↑hz'.unit⁻¹ : EllTwo →L[ℂ] EllTwo) * ↑hw'.unit⁻¹) := by
        rw [hdiff, ← Algebra.commutes, mul_assoc]
        exact (Algebra.smul_def (w - z) _).symm

/-- **Second resolvent identity.** For `z` in the resolvent sets of both `A` and `B`,
`R_A(z) - R_B(z) = R_A(z) * (A - B) * R_B(z)`. -/
theorem resolvent_sub_resolvent_op {A B : EllTwo →L[ℂ] EllTwo} {z : ℂ}
    (hA : z ∈ resolventSet ℂ A) (hB : z ∈ resolventSet ℂ B) :
    resolvent A z - resolvent B z = resolvent A z * (A - B) * resolvent B z :=
  spectrum.resolvent_sub_resolvent hA hB

end ResolventIdentities

section JointContinuity

/-- The potential is linear in the coupling: `V_{α, λ, θ} = λ • V_{α, 1, θ}`. -/
theorem almostMathieuPotentialCLM_eq_smul (α coupling θ : ℝ) :
    almostMathieuPotentialCLM α coupling θ =
      (coupling : ℂ) • almostMathieuPotentialCLM α 1 θ := by
  ext u n
  simp only [almostMathieuPotentialCLM, FunLike.coe_smul, Pi.smul_apply,
    lp.coeFn_smul, diagMulCLM_apply, almostMathieuPotential, smul_eq_mul]
  push_cast
  ring

/-- For fixed `α` and `λ`, the phase map `θ ↦ H_{α, λ, θ}` is continuous in operator norm. -/
theorem continuous_almostMathieuCLM_phase (α coupling : ℝ) :
    Continuous fun θ : ℝ => almostMathieuCLM α coupling θ := by
  have hL : LipschitzWith (Real.toNNReal (4 * Real.pi * |coupling|))
      fun θ : ℝ => almostMathieuCLM α coupling θ :=
    LipschitzWith.of_dist_le' fun θ₁ θ₂ => by
      simp only [dist_eq_norm, Real.norm_eq_abs]
      exact norm_almostMathieuCLM_sub_le α coupling θ₁ θ₂
  exact hL.continuous

/-- **Joint continuity.** The map `(λ, θ) ↦ H_{α, λ, θ}` is continuous in operator norm. -/
theorem continuous_almostMathieuCLM_joint (α : ℝ) :
    Continuous fun p : ℝ × ℝ => almostMathieuCLM α p.1 p.2 := by
  have hK : Continuous fun _ : ℝ =>
      (bilateralBackwardCLM + bilateralShiftCLM : EllTwo →L[ℂ] EllTwo) :=
    continuous_const
  have hK₂ : Continuous fun _ : ℝ × ℝ =>
      (bilateralBackwardCLM + bilateralShiftCLM : EllTwo →L[ℂ] EllTwo) :=
    continuous_const
  have hV : Continuous fun θ : ℝ => almostMathieuPotentialCLM α 1 θ := by
    have h := (continuous_almostMathieuCLM_phase α 1).sub hK
    refine h.congr fun θ => ?_
    change almostMathieuCLM α 1 θ - (bilateralBackwardCLM + bilateralShiftCLM) =
      almostMathieuPotentialCLM α 1 θ
    rw [almostMathieuCLM, add_sub_cancel_left]
  have h := hK₂.add
    ((Complex.continuous_ofReal.comp continuous_fst).smul (hV.comp continuous_snd))
  refine h.congr fun p => ?_
  change (bilateralBackwardCLM + bilateralShiftCLM : EllTwo →L[ℂ] EllTwo) +
      (p.1 : ℂ) • almostMathieuPotentialCLM α 1 p.2 = almostMathieuCLM α p.1 p.2
  rw [almostMathieuCLM, almostMathieuPotentialCLM_eq_smul α p.1 p.2]

/-- The parameters `(λ, θ)` for which `z` lies in the resolvent set of `H_{α, λ, θ}` form an
open set. -/
theorem isOpen_setOf_mem_resolventSet_almostMathieuCLM (α : ℝ) (z : ℂ) :
    IsOpen {p : ℝ × ℝ | z ∈ resolventSet ℂ (almostMathieuCLM α p.1 p.2)} := by
  have hg : Continuous fun p : ℝ × ℝ =>
      algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - almostMathieuCLM α p.1 p.2 :=
    continuous_const.sub (continuous_almostMathieuCLM_joint α)
  have h := Units.isOpen.preimage hg
  exact h

/-- **Continuity of the resolvent in the parameters.** On the open set of `(λ, θ)` with
`z ∈ ρ(H_{α, λ, θ})`, the resolvent `(λ, θ) ↦ R_{H_{α, λ, θ}}(z)` is continuous. -/
theorem continuousOn_resolvent_almostMathieuCLM (α : ℝ) (z : ℂ) :
    ContinuousOn (fun p : ℝ × ℝ => resolvent (almostMathieuCLM α p.1 p.2) z)
      {p : ℝ × ℝ | z ∈ resolventSet ℂ (almostMathieuCLM α p.1 p.2)} := by
  intro p hp
  have hg : Continuous fun q : ℝ × ℝ =>
      algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - almostMathieuCLM α q.1 q.2 :=
    continuous_const.sub (continuous_almostMathieuCLM_joint α)
  have hu : IsUnit (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - almostMathieuCLM α p.1 p.2) := hp
  have hinv : ContinuousAt Ring.inverse
      (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - almostMathieuCLM α p.1 p.2) := by
    rw [← hu.unit_spec]
    exact NormedRing.inverse_continuousAt hu.unit
  have h := (hinv.comp (x := p) hg.continuousAt).continuousWithinAt
    (s := {p : ℝ × ℝ | z ∈ resolventSet ℂ (almostMathieuCLM α p.1 p.2)})
  exact h

end JointContinuity

section ResolventNorm

/-- For self-adjoint `B`, the operator `z • 1 - B` is normal. -/
theorem isStarNormal_algebraMap_sub {B : EllTwo →L[ℂ] EllTwo} (hB : IsSelfAdjoint B) (z : ℂ) :
    IsStarNormal (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - B) := by
  refine ⟨?_⟩
  rw [star_sub (R := EllTwo →L[ℂ] EllTwo), ← algebraMap_star_comm, hB.star_eq]
  have h1 : Commute (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) (star z))
      (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - B) :=
    (Algebra.commute_algebraMap_left _ _).sub_right (Algebra.commute_algebraMap_left _ _)
  have h2 : Commute B (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - B) :=
    (Algebra.commute_algebraMap_right _ _).sub_right (Commute.refl B)
  exact h1.sub_left h2

/-- **Exact resolvent norm for self-adjoint operators.** For self-adjoint `B` on `ℓ²(ℤ, ℂ)` and
`z ∈ ρ(B)`, `‖R_B(z)‖ = (inf_{w ∈ σ(B)} |z - w|)⁻¹`. -/
theorem norm_resolvent_eq_inv_sInf_dist {B : EllTwo →L[ℂ] EllTwo} (hB : IsSelfAdjoint B)
    {z : ℂ} (hz : z ∈ resolventSet ℂ B) :
    ‖resolvent B z‖ = (sInf ((dist z ·) '' spectrum ℂ B))⁻¹ := by
  have hcpt : IsCompact ((dist z ·) '' spectrum ℂ B) :=
    (spectrum.isCompact B).image (continuous_const.dist continuous_id)
  have hne : ((dist z ·) '' spectrum ℂ B).Nonempty := (spectrum.nonempty B).image _
  have hdle : ∀ w ∈ spectrum ℂ B, sInf ((dist z ·) '' spectrum ℂ B) ≤ dist z w := fun w hw =>
    csInf_le ⟨0, by rintro _ ⟨v, -, rfl⟩; exact dist_nonneg⟩ ⟨w, hw, rfl⟩
  obtain ⟨w₀, hw₀, hdw₀⟩ := hcpt.sInf_mem hne
  have hdw₀' : dist z w₀ = sInf ((dist z ·) '' spectrum ℂ B) := hdw₀
  rw [← hdw₀'] at hdle ⊢
  have hzw₀ : z ≠ w₀ := by
    rintro rfl
    exact hw₀ hz
  have hdpos : 0 < dist z w₀ := dist_pos.mpr hzw₀
  have hu : (hz.unit : EllTwo →L[ℂ] EllTwo) = algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - B :=
    hz.unit_spec
  have hnormal : IsStarNormal (hz.unit : EllTwo →L[ℂ] EllTwo) := by
    rw [hu]
    exact isStarNormal_algebraMap_sub hB z
  rw [spectrum.resolvent_eq hz]
  apply le_antisymm
  · obtain ⟨μ, hμ, hμeq⟩ := spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty
      (spectrum.nonempty (↑hz.unit⁻¹ : EllTwo →L[ℂ] EllTwo))
    rw [IsStarNormal.spectralRadius_eq_nnNorm] at hμeq
    have hnorm : ‖(↑hz.unit⁻¹ : EllTwo →L[ℂ] EllTwo)‖ = ‖μ‖ :=
      (congrArg NNReal.toReal (ENNReal.coe_inj.mp hμeq)).symm
    rw [hnorm]
    rcases eq_or_ne μ 0 with hμ0 | hμ0
    · rw [hμ0, norm_zero]
      exact (inv_pos.mpr hdpos).le
    · have hmem := (spectrum.inv_mem_iff (r := Units.mk0 μ hμ0) (a := hz.unit⁻¹)).mp hμ
      rw [inv_inv, hu, ← spectrum.singleton_sub_eq, Set.singleton_sub] at hmem
      obtain ⟨w, hw, hzw⟩ := hmem
      have hzw' : z - w = μ⁻¹ := by
        rw [← Units.val_mk0 hμ0, ← Units.val_inv_eq_inv_val]
        exact hzw
      have h1 : dist z w₀ ≤ ‖μ‖⁻¹ := by
        calc dist z w₀ ≤ dist z w := hdle w hw
          _ = ‖μ‖⁻¹ := by rw [dist_eq_norm, hzw', norm_inv]
      calc ‖μ‖ = (‖μ‖⁻¹)⁻¹ := (inv_inv _).symm
        _ ≤ (dist z w₀)⁻¹ := inv_anti₀ hdpos h1
  · have hmem : z - w₀ ∈ spectrum ℂ (hz.unit : EllTwo →L[ℂ] EllTwo) := by
      rw [hu, ← spectrum.singleton_sub_eq]
      exact Set.sub_mem_sub (Set.mem_singleton z) hw₀
    have hne0 : z - w₀ ≠ 0 := sub_ne_zero.mpr hzw₀
    have hmem' := (spectrum.inv_mem_iff (r := Units.mk0 (z - w₀) hne0) (a := hz.unit)).mp hmem
    have hle := spectrum.norm_le_norm_of_mem hmem'
    rw [Units.val_inv_eq_inv_val (Units.mk0 (z - w₀) hne0), Units.val_mk0, norm_inv,
      ← dist_eq_norm] at hle
    exact hle

/-- **Exact resolvent norm of the almost Mathieu operator.** For `z ∈ ρ(H_{α, λ, θ})`,
`‖R_{H_{α, λ, θ}}(z)‖ = (inf_{w ∈ σ(H_{α, λ, θ})} |z - w|)⁻¹`. -/
theorem norm_resolvent_almostMathieuCLM {α coupling θ : ℝ} {z : ℂ}
    (hz : z ∈ resolventSet ℂ (almostMathieuCLM α coupling θ)) :
    ‖resolvent (almostMathieuCLM α coupling θ) z‖ =
      (sInf ((dist z ·) '' spectrum ℂ (almostMathieuCLM α coupling θ)))⁻¹ :=
  norm_resolvent_eq_inv_sInf_dist (isSelfAdjoint_almostMathieuCLM α coupling θ) hz

end ResolventNorm

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
