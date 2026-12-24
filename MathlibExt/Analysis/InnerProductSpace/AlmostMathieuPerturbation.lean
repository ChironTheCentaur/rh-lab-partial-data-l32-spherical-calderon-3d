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

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Spectral perturbation bounds for the almost Mathieu operator

Quantitative spectral stability of the almost Mathieu operator `H_{α, λ, θ}` on `ℓ²(ℤ, ℂ)`
under perturbation of the coupling `λ` and the phase `θ`.

## Main results

* `mem_spectrum_of_forall_exists_norm_lt` : Weyl approximate-eigenvector criterion; if
  `‖(T - z) u‖` can be made arbitrarily small on unit vectors `u`, then `z ∈ σ(T)`.
* `norm_almostMathieuCLM_sub_coupling_le` : `‖H_{α, λ₁, θ} - H_{α, λ₂, θ}‖ ≤ 2 |λ₁ - λ₂|`.
* `norm_almostMathieuCLM_sub_le_joint` : joint Lipschitz bound in `(λ, θ)`.
* `exists_mem_spectrum_dist_le_of_isSelfAdjoint` : if `B` is self-adjoint, every point of
  `σ(A)` lies within `‖A - B‖` of `σ(B)`.
* `exists_mem_spectrum_almostMathieuCLM_dist_le`,
  `exists_mem_spectrum_almostMathieuCLM_coupling_dist_le`,
  `exists_mem_spectrum_almostMathieuCLM_phase_dist_le` : spectral perturbation bounds for the
  almost Mathieu operator.

## Implementation notes

The self-adjoint perturbation bound uses that the resolvent `(z - B)⁻¹` of a self-adjoint
`B` is star-normal, so its norm equals its spectral radius
(`IsStarNormal.spectralRadius_eq_nnNorm`), which is `dist(z, σ(B))⁻¹` by the spectral mapping
`σ((z - B)⁻¹) = (z - σ(B))⁻¹`. A Neumann-series argument (`Units.ofNearby`) then shows that
`z - A` is invertible whenever `‖A - B‖ < dist(z, σ(B))`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

section WeylCriterion

/-- **Weyl approximate-eigenvector criterion.** If for every `ε > 0` there is a unit vector `u`
with `‖(T - z • 1) u‖ < ε`, then `z` lies in the spectrum of `T`. -/
theorem mem_spectrum_of_forall_exists_norm_lt (T : EllTwo →L[ℂ] EllTwo) (z : ℂ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ u : EllTwo, ‖u‖ = 1 ∧ ‖(T - z • 1) u‖ < ε) :
    z ∈ spectrum ℂ T := by
  by_contra hz
  obtain ⟨U, hU⟩ := spectrum.notMem_iff.mp hz
  set V : EllTwo →L[ℂ] EllTwo := ↑U⁻¹ with hV
  have hε : 0 < (‖V‖ + 1)⁻¹ := by positivity
  obtain ⟨u, hu1, hu⟩ := h _ hε
  have hUu : (U : EllTwo →L[ℂ] EllTwo) u = -((T - z • 1) u) := by
    rw [hU, Algebra.algebraMap_eq_smul_one, ← neg_sub, neg_apply]
  have hVU : V ((U : EllTwo →L[ℂ] EllTwo) u) = u := by
    change ((↑U⁻¹ * ↑U : EllTwo →L[ℂ] EllTwo)) u = u
    rw [Units.inv_mul]
    rfl
  have hle : 1 ≤ ‖V‖ * ‖(T - z • 1) u‖ :=
    calc (1 : ℝ) = ‖V ((U : EllTwo →L[ℂ] EllTwo) u)‖ := by rw [hVU, hu1]
      _ ≤ ‖V‖ * ‖(U : EllTwo →L[ℂ] EllTwo) u‖ := V.le_opNorm _
      _ = ‖V‖ * ‖(T - z • 1) u‖ := by rw [hUu, norm_neg]
  have hlt : ‖V‖ * ‖(T - z • 1) u‖ < 1 :=
    calc ‖V‖ * ‖(T - z • 1) u‖ ≤ ‖V‖ * (‖V‖ + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left hu.le (norm_nonneg _)
      _ < 1 := by
        rw [mul_inv_lt_iff₀ (by positivity)]
        linarith
  linarith

end WeylCriterion

section JointLipschitz

/-- Operator-norm Lipschitz continuity of `λ ↦ H_{α, λ, θ}`:
`‖H_{α, λ₁, θ} - H_{α, λ₂, θ}‖ ≤ 2 |λ₁ - λ₂|`. -/
theorem norm_almostMathieuCLM_sub_coupling_le (α coupling₁ coupling₂ θ : ℝ) :
    ‖almostMathieuCLM α coupling₁ θ - almostMathieuCLM α coupling₂ θ‖ ≤
      2 * |coupling₁ - coupling₂| := by
  let v : ℤ → ℝ := fun n =>
    almostMathieuPotential α coupling₁ θ n - almostMathieuPotential α coupling₂ θ n
  let M : ℝ := 2 * |coupling₁ - coupling₂|
  have hM : 0 ≤ M := by positivity
  have hv : ∀ n, |v n| ≤ M := fun n => by
    have hvn : v n = almostMathieuPotential α (coupling₁ - coupling₂) θ n := by
      dsimp only [v, almostMathieuPotential]
      ring
    rw [hvn]
    exact abs_almostMathieuPotential_le α (coupling₁ - coupling₂) θ n
  have heq : almostMathieuCLM α coupling₁ θ - almostMathieuCLM α coupling₂ θ =
      diagMulCLM v M hM hv := by
    ext u n
    simp only [sub_apply, lp.coeFn_sub, Pi.sub_apply,
      almostMathieuCLM_apply, diagMulCLM_apply, v, almostMathieuPotential]
    push_cast
    ring
  rw [heq]
  exact norm_diagMulCLM_le v M hM hv

/-- Joint operator-norm Lipschitz continuity of `(λ, θ) ↦ H_{α, λ, θ}`:
`‖H_{α, λ₁, θ₁} - H_{α, λ₂, θ₂}‖ ≤ 2 |λ₁ - λ₂| + 4 π min(|λ₁|, |λ₂|) |θ₁ - θ₂|`. -/
theorem norm_almostMathieuCLM_sub_le_joint (α coupling₁ coupling₂ θ₁ θ₂ : ℝ) :
    ‖almostMathieuCLM α coupling₁ θ₁ - almostMathieuCLM α coupling₂ θ₂‖ ≤
      2 * |coupling₁ - coupling₂| +
        4 * Real.pi * min |coupling₁| |coupling₂| * |θ₁ - θ₂| := by
  rcases le_total |coupling₁| |coupling₂| with h | h
  · rw [min_eq_left h]
    have h1 := norm_sub_le_norm_sub_add_norm_sub (almostMathieuCLM α coupling₁ θ₁)
      (almostMathieuCLM α coupling₁ θ₂) (almostMathieuCLM α coupling₂ θ₂)
    linarith [norm_almostMathieuCLM_sub_le α coupling₁ θ₁ θ₂,
      norm_almostMathieuCLM_sub_coupling_le α coupling₁ coupling₂ θ₂]
  · rw [min_eq_right h]
    have h1 := norm_sub_le_norm_sub_add_norm_sub (almostMathieuCLM α coupling₁ θ₁)
      (almostMathieuCLM α coupling₂ θ₁) (almostMathieuCLM α coupling₂ θ₂)
    linarith [norm_almostMathieuCLM_sub_coupling_le α coupling₁ coupling₂ θ₁,
      norm_almostMathieuCLM_sub_le α coupling₂ θ₁ θ₂]

end JointLipschitz

section SpectralPerturbation

private instance instNontrivialEllTwoOpPerturbation : Nontrivial (EllTwo →L[ℂ] EllTwo) := by
  refine ⟨⟨1, 0, ?_⟩⟩
  intro h
  have h0 := congrArg (fun T : EllTwo →L[ℂ] EllTwo => T (lp.single 2 (0 : ℤ) (1 : ℂ)) 0) h
  simp at h0

/-- **Spectral perturbation bound for a self-adjoint reference operator.** If `B` is
self-adjoint, then every `z ∈ σ(A)` lies within distance `‖A - B‖` of some `w ∈ σ(B)`. -/
theorem exists_mem_spectrum_dist_le_of_isSelfAdjoint {A B : EllTwo →L[ℂ] EllTwo}
    (hB : IsSelfAdjoint B) {z : ℂ} (hz : z ∈ spectrum ℂ A) :
    ∃ w ∈ spectrum ℂ B, dist z w ≤ ‖A - B‖ := by
  have hcont : Continuous fun w : ℂ => dist z w := continuous_const.dist continuous_id
  obtain ⟨w₀, hw₀, hmin⟩ :=
    (spectrum.isCompact B).exists_isMinOn (spectrum.nonempty B) hcont.continuousOn
  refine ⟨w₀, hw₀, ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hd : 0 < dist z w₀ := lt_of_le_of_lt (norm_nonneg _) hlt
  have hzB : z ∉ spectrum ℂ B := fun hzB => by
    have hle : dist z w₀ ≤ dist z z := isMinOn_iff.mp hmin z hzB
    rw [dist_self] at hle
    linarith
  obtain ⟨U, hU⟩ := spectrum.notMem_iff.mp hzB
  set V : EllTwo →L[ℂ] EllTwo := ↑U⁻¹ with hV
  have hcomm : Commute (star (U : EllTwo →L[ℂ] EllTwo)) U := by
    rw [hU, star_sub (R := EllTwo →L[ℂ] EllTwo), hB.star_eq,
      ← algebraMap_star_comm (R := ℂ) (A := EllTwo →L[ℂ] EllTwo)]
    exact (Algebra.commute_algebraMap_right _ _).sub_right
      ((Algebra.commute_algebraMap_left _ B).sub_left (Commute.refl B))
  have : IsStarNormal V := by
    have h1 : Commute (star (U : EllTwo →L[ℂ] EllTwo)) V := hcomm.units_inv_right
    have h2 : Commute (U : EllTwo →L[ℂ] EllTwo) (star V) := by
      simpa only [star_star] using h1.star_star
    exact ⟨h2.symm.units_inv_right⟩
  obtain ⟨μ, hμ, hμV⟩ := spectrum.exists_nnNorm_eq_spectralRadius V
  rw [IsStarNormal.spectralRadius_eq_nnNorm V] at hμV
  have hμV' : ‖μ‖ = ‖V‖ := by
    simpa using congrArg NNReal.toReal (ENNReal.coe_inj.mp hμV)
  have hμ0 : μ ≠ 0 := fun h0 =>
    (spectrum.zero_notMem_iff (R := ℂ)).mpr (U⁻¹).isUnit (h0 ▸ hμ)
  have hμinv : μ⁻¹ ∈ spectrum ℂ (U : EllTwo →L[ℂ] EllTwo) := spectrum.inv₀_mem_iff.mpr hμ
  rw [hU, ← spectrum.singleton_sub_eq, Set.mem_sub] at hμinv
  obtain ⟨z', hz', w, hw, hzw⟩ := hμinv
  rw [Set.mem_singleton_iff] at hz'
  subst hz'
  have hdist : dist z' w₀ ≤ dist z' w := isMinOn_iff.mp hmin w hw
  have hzw' : dist z' w = ‖μ‖⁻¹ := by rw [dist_eq_norm, hzw, norm_inv]
  have hnear :
      ‖(algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z' - A) - U‖ < ‖V‖⁻¹ := by
    have hsub : (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z' - A) - U = B - A := by
      rw [hU]
      abel
    rw [hsub, norm_sub_rev]
    calc ‖A - B‖ < dist z' w₀ := hlt
      _ ≤ dist z' w := hdist
      _ = ‖V‖⁻¹ := by rw [hzw', hμV']
  exact spectrum.mem_iff.mp hz (Units.ofNearby U _ hnear).isUnit

/-- **Spectral perturbation bound for the almost Mathieu operator.** Every point of
`σ(H_{α₁, λ₁, θ₁})` lies within `‖H_{α₁, λ₁, θ₁} - H_{α₂, λ₂, θ₂}‖` of `σ(H_{α₂, λ₂, θ₂})`. -/
theorem exists_mem_spectrum_almostMathieuCLM_dist_le
    (α₁ α₂ coupling₁ coupling₂ θ₁ θ₂ : ℝ) {z : ℂ}
    (hz : z ∈ spectrum ℂ (almostMathieuCLM α₁ coupling₁ θ₁)) :
    ∃ w ∈ spectrum ℂ (almostMathieuCLM α₂ coupling₂ θ₂),
      dist z w ≤ ‖almostMathieuCLM α₁ coupling₁ θ₁ - almostMathieuCLM α₂ coupling₂ θ₂‖ :=
  exists_mem_spectrum_dist_le_of_isSelfAdjoint
    (isSelfAdjoint_almostMathieuCLM α₂ coupling₂ θ₂) hz

/-- **Spectral stability in the coupling.** Every point of `σ(H_{α, λ₁, θ})` lies within
`2 |λ₁ - λ₂|` of `σ(H_{α, λ₂, θ})`. -/
theorem exists_mem_spectrum_almostMathieuCLM_coupling_dist_le
    (α coupling₁ coupling₂ θ : ℝ) {z : ℂ}
    (hz : z ∈ spectrum ℂ (almostMathieuCLM α coupling₁ θ)) :
    ∃ w ∈ spectrum ℂ (almostMathieuCLM α coupling₂ θ),
      dist z w ≤ 2 * |coupling₁ - coupling₂| := by
  obtain ⟨w, hw, hdist⟩ :=
    exists_mem_spectrum_almostMathieuCLM_dist_le α α coupling₁ coupling₂ θ θ hz
  exact ⟨w, hw, hdist.trans (norm_almostMathieuCLM_sub_coupling_le α coupling₁ coupling₂ θ)⟩

/-- **Spectral stability in the phase.** Every point of `σ(H_{α, λ, θ₁})` lies within
`4 π |λ| |θ₁ - θ₂|` of `σ(H_{α, λ, θ₂})`. -/
theorem exists_mem_spectrum_almostMathieuCLM_phase_dist_le
    (α coupling θ₁ θ₂ : ℝ) {z : ℂ}
    (hz : z ∈ spectrum ℂ (almostMathieuCLM α coupling θ₁)) :
    ∃ w ∈ spectrum ℂ (almostMathieuCLM α coupling θ₂),
      dist z w ≤ 4 * Real.pi * |coupling| * |θ₁ - θ₂| := by
  obtain ⟨w, hw, hdist⟩ :=
    exists_mem_spectrum_almostMathieuCLM_dist_le α α coupling coupling θ₁ θ₂ hz
  exact ⟨w, hw, hdist.trans (norm_almostMathieuCLM_sub_le α coupling θ₁ θ₂)⟩

end SpectralPerturbation

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
