/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Operator.Banach
public import MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography

/-!
# Born branch repaired for bounded apertures: restricted visibility on a model class

The Born branch of `closedForm_nonlinear_diffraction_tomography_master_theorem` assumes the
global contraction `‖P_X P_{jointMask Y}‖ ≤ α < 1`, where `jointMask Y = ⋂ j, Y j` is the set of
frequencies that no view observes. For a bounded observed band (every real aperture) that
norm equals `1`, so the hypothesis cannot hold and no bounded reconstruction of **every**
contrast supported in `X` exists.

This file replaces the global contraction by a hypothesis that bounded apertures can meet. Fix a
complete subspace `V ≤ SupportedL2 X hX` of contrasts (the model class: voxels, finite elements,
truncated prolate modes, ...) and assume the observed band sees `V` with a margin `c > 0`:

  `VisibleOn Y hY V c : ∀ η ∈ V, c * ‖η‖ ≤ ‖P_{(jointMask Y)ᶜ} η‖`.

Main results:

* `boundedBelowLeftInverse`: a continuous linear map between Hilbert spaces that is bounded below
  by `c > 0` has a left inverse of norm `≤ c⁻¹`.
* `LippmannSchwingerSystem.restrict`: restriction of a scattering system to a model class; its
  forward map is the forward map of the full system (`restrict_forwardMap`), so the data are the
  same physical data.
* `visibleLeftInverse`: the left inverse of the fused first-Born map on `V`, with
  `‖visibleLeftInverse‖ ≤ √|ι| * c⁻¹` (`norm_visibleLeftInverse_le`).
* `restrict_inverseBornSeries_recovers`, `restrict_noisy_optimal_rate`: abstract exact and noisy
  recovery through a restricted system.
* `multiAngle_helmholtz3D_closedForm_of_visibleOn`: exact inverse Born recovery of every small
  `η ∈ V` from the full nonlinear multi-view data.
* `multiAngle_helmholtz3D_noisy_optimal_rate_of_visibleOn`: `O(δ)` recovery from noisy data.
* `visibleOn_supportedL2_of_fup`: the old hypothesis `‖P_X P_{jointMask Y}‖ ≤ α < 1` is the
  special case `V = SupportedL2 X hX`, `c = 1 - α`.
* `norm_spectralFusion_forwardMap_sub_observed_le`: with no model class at all, fusing the raw
  data returns the observed part `P_{(jointMask Y)ᶜ} η` up to an explicit `O(‖η‖²)` error.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D

open MeasureTheory FourierTransform Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.BeltramiCGOInversion
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.SuperEwaldWitnesses
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography

/-! ### Section 1: Left inverse of a bounded-below operator between Hilbert spaces -/

section BoundedBelow

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

omit [CompleteSpace H₁] [CompleteSpace H₂] in
theorem injective_of_bounded_below (A : H₁ →L[ℂ] H₂) {c : ℝ} (hc : 0 < c)
    (hA : ∀ x, c * ‖x‖ ≤ ‖A x‖) : Function.Injective A := by
  refine (injective_iff_map_eq_zero A).mpr fun x hx => ?_
  have h := hA x
  rw [hx, norm_zero] at h
  have hx0 : ‖x‖ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    nlinarith
  exact norm_le_zero_iff.mp hx0

omit [CompleteSpace H₂] in
theorem isClosed_range_of_bounded_below (A : H₁ →L[ℂ] H₂) {c : ℝ} (hc : 0 < c)
    (hA : ∀ x, c * ‖x‖ ≤ ‖A x‖) : IsClosed (Set.range A) := by
  have hanti : AntilipschitzWith (Real.toNNReal c⁻¹) A :=
    AddMonoidHomClass.antilipschitz_of_bound A fun x => by
      rw [Real.coe_toNNReal _ (inv_nonneg.mpr hc.le), inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
      exact hA x
  exact hanti.isClosed_range A.uniformContinuous

theorem exists_leftInverse_of_bounded_below (A : H₁ →L[ℂ] H₂) {c : ℝ} (hc : 0 < c)
    (hA : ∀ x, c * ‖x‖ ≤ ‖A x‖) :
    ∃ K : H₂ →L[ℂ] H₁, (∀ x, K (A x) = x) ∧ ‖K‖ ≤ c⁻¹ := by
  have hinj := injective_of_bounded_below A hc hA
  have hclo := isClosed_range_of_bounded_below A hc hA
  have : CompleteSpace A.range := hclo.completeSpace_coe
  let e := A.equivRange hinj hclo
  let K : H₂ →L[ℂ] H₁ :=
    (e.symm : A.range →L[ℂ] H₁).comp A.range.orthogonalProjectionOnto
  have hKA : ∀ y, A (K y) = (A.range.orthogonalProjectionOnto y : H₂) := fun y => by
    have h := e.apply_symm_apply (A.range.orthogonalProjectionOnto y)
    exact congrArg Subtype.val h
  refine ⟨K, fun x => ?_, ?_⟩
  · apply hinj
    rw [hKA]
    have hx : (⟨A x, A.mem_range_self x⟩ : A.range) = _ :=
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨A x, A.mem_range_self x⟩).symm
    exact (congrArg Subtype.val hx).symm
  · refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun y => ?_
    have h1 := hA (K y)
    rw [hKA] at h1
    have h2 : ‖(A.range.orthogonalProjectionOnto y : H₂)‖ ≤ ‖y‖ := by
      have h3 := A.range.orthogonalProjectionOnto.le_opNorm y
      have h4 := Submodule.orthogonalProjectionOnto_norm_le A.range
      calc ‖(A.range.orthogonalProjectionOnto y : H₂)‖
          = ‖A.range.orthogonalProjectionOnto y‖ := rfl
        _ ≤ ‖A.range.orthogonalProjectionOnto‖ * ‖y‖ := h3
        _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg y)
        _ = ‖y‖ := one_mul _
    rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact h1.trans h2

/-- A left inverse, of norm `≤ c⁻¹`, of a continuous linear map between Hilbert spaces that is
bounded below by `c > 0`. -/
def boundedBelowLeftInverse (A : H₁ →L[ℂ] H₂) {c : ℝ} (hc : 0 < c)
    (hA : ∀ x, c * ‖x‖ ≤ ‖A x‖) : H₂ →L[ℂ] H₁ :=
  Classical.choose (exists_leftInverse_of_bounded_below A hc hA)

theorem boundedBelowLeftInverse_apply (A : H₁ →L[ℂ] H₂) {c : ℝ} (hc : 0 < c)
    (hA : ∀ x, c * ‖x‖ ≤ ‖A x‖) (x : H₁) : boundedBelowLeftInverse A hc hA (A x) = x :=
  (Classical.choose_spec (exists_leftInverse_of_bounded_below A hc hA)).1 x

theorem norm_boundedBelowLeftInverse_le (A : H₁ →L[ℂ] H₂) {c : ℝ} (hc : 0 < c)
    (hA : ∀ x, c * ‖x‖ ≤ ‖A x‖) : ‖boundedBelowLeftInverse A hc hA‖ ≤ c⁻¹ :=
  (Classical.choose_spec (exists_leftInverse_of_bounded_below A hc hA)).2

end BoundedBelow

/-! ### Section 2: Restriction of a Lippmann–Schwinger system to a model class -/

section Restrict

variable {𝕜 E E' U F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Restriction of a Lippmann–Schwinger system along a continuous linear map `i : E' →L[𝕜] E`
(typically the inclusion of a model class of contrasts). -/
def restrict (S : LippmannSchwingerSystem 𝕜 E U F) (i : E' →L[𝕜] E) :
    LippmannSchwingerSystem 𝕜 E' U F where
  G := S.G.comp i
  M := S.M.comp i
  u₀ := S.u₀

theorem restrict_firstBorn (S : LippmannSchwingerSystem 𝕜 E U F) (i : E' →L[𝕜] E) (η : E') :
    (restrict S i).firstBorn η = S.firstBorn (i η) := rfl

theorem restrict_bornFieldTerm (S : LippmannSchwingerSystem 𝕜 E U F) (i : E' →L[𝕜] E) (n : ℕ)
    (η : E') : (restrict S i).bornFieldTerm n η = S.bornFieldTerm n (i η) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bornFieldTerm_succ, bornFieldTerm_succ, ih]
    rfl

theorem restrict_totalField (S : LippmannSchwingerSystem 𝕜 E U F) (i : E' →L[𝕜] E) (η : E') :
    (restrict S i).totalField η = S.totalField (i η) := by
  unfold totalField
  exact tsum_congr fun n => restrict_bornFieldTerm S i n η

/-- The restricted system produces the same data as the full system. -/
theorem restrict_forwardMap (S : LippmannSchwingerSystem 𝕜 E U F) (i : E' →L[𝕜] E) (η : E') :
    (restrict S i).forwardMap η = S.forwardMap (i η) := by
  unfold forwardMap
  rw [restrict_totalField]
  rfl

theorem norm_restrict_G_le (S : LippmannSchwingerSystem 𝕜 E U F) {i : E' →L[𝕜] E}
    (hi : ‖i‖ ≤ 1) : ‖(restrict S i).G‖ ≤ ‖S.G‖ :=
  calc ‖S.G.comp i‖ ≤ ‖S.G‖ * ‖i‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖S.G‖ * 1 := mul_le_mul_of_nonneg_left hi (norm_nonneg S.G)
    _ = ‖S.G‖ := mul_one _

theorem norm_restrict_M_le (S : LippmannSchwingerSystem 𝕜 E U F) {i : E' →L[𝕜] E}
    (hi : ‖i‖ ≤ 1) : ‖(restrict S i).M‖ ≤ ‖S.M‖ :=
  calc ‖S.M.comp i‖ ≤ ‖S.M‖ * ‖i‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖S.M‖ * 1 := mul_le_mul_of_nonneg_left hi (norm_nonneg S.M)
    _ = ‖S.M‖ := mul_one _

/-- Inverse Born recovery through a restricted system: if `K` inverts the first-Born map on the
model class, every small `η` of the model class is recovered from the data of the full system. -/
theorem restrict_inverseBornSeries_recovers [CompleteSpace E'] [CompleteSpace U] [CompleteSpace F]
    (S : LippmannSchwingerSystem 𝕜 E U F) {i : E' →L[𝕜] E} (hi : ‖i‖ ≤ 1) (K : F →L[𝕜] E')
    (hleft : ∀ x : E', K (S.firstBorn (i x)) = x) {g κ : ℝ} (hG : ‖S.G‖ ≤ g) (hM : ‖S.M‖ ≤ 1)
    (hu : ‖S.u₀‖ ≤ 1) (hK : ‖K‖ ≤ κ) {η : E'} (hη : g * ‖η‖ < sharpDataRadius κ / 2) :
    HasSum ((restrict S i).invBornTerm K (S.forwardMap (i η))) η := by
  rw [← restrict_forwardMap]
  have hG' : ‖(restrict S i).G‖ ≤ g := (norm_restrict_G_le S hi).trans hG
  have hM' : ‖(restrict S i).M‖ ≤ 1 := (norm_restrict_M_le S hi).trans hM
  have hu' : ‖(restrict S i).u₀‖ ≤ 1 := hu
  have hleft' : ∀ x : E', K ((restrict S i).firstBorn x) = x := hleft
  generalize restrict S i = T at *
  have hMu : ‖T.M‖ * ‖T.u₀‖ ≤ 1 := by
    calc ‖T.M‖ * ‖T.u₀‖ ≤ 1 * 1 := mul_le_mul hM' hu' (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hr_le : ‖K‖ * ‖T.M‖ * ‖T.u₀‖ ≤ κ := by
    calc ‖K‖ * ‖T.M‖ * ‖T.u₀‖ = ‖K‖ * (‖T.M‖ * ‖T.u₀‖) := by ring
      _ ≤ ‖K‖ * 1 := mul_le_mul_of_nonneg_left hMu (norm_nonneg K)
      _ = ‖K‖ := mul_one _
      _ ≤ κ := hK
  have hrad_le : sharpDataRadius κ ≤ sharpDataRadius (‖K‖ * ‖T.M‖ * ‖T.u₀‖) :=
    sharpDataRadius_anti (by positivity) hr_le
  have hGη : ‖T.G‖ * ‖η‖ < sharpDataRadius (‖K‖ * ‖T.M‖ * ‖T.u₀‖) / 2 := by
    calc ‖T.G‖ * ‖η‖ ≤ g * ‖η‖ := mul_le_mul_of_nonneg_right hG' (norm_nonneg η)
      _ < sharpDataRadius κ / 2 := hη
      _ ≤ sharpDataRadius (‖K‖ * ‖T.M‖ * ‖T.u₀‖) / 2 :=
          div_le_div_of_nonneg_right hrad_le zero_le_two
  exact T.inverseBornSeries_recovers_of_contrast_bound K hleft' hGη

/-- `O(δ)` noisy inverse Born recovery through a restricted system with an exact left inverse `K`
of the first-Born map on the model class. -/
theorem restrict_noisy_optimal_rate [CompleteSpace E'] [CompleteSpace U] [CompleteSpace F]
    (S : LippmannSchwingerSystem 𝕜 E U F) {i : E' →L[𝕜] E} (hi : ‖i‖ ≤ 1) (K : F →L[𝕜] E')
    (hleft : ∀ x : E', K (S.firstBorn (i x)) = x) {g κ ρ : ℝ} (hG : ‖S.G‖ ≤ g) (hM : ‖S.M‖ ≤ 1)
    (hu : ‖S.u₀‖ ≤ 1) (hK : ‖K‖ ≤ κ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {η : E'}
    (hη : g * ‖η‖ < (ρ / 4) * sharpDataRadius κ) :
    ∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
      ∀ (δ : ℝ) (ϕ_δ : F), 0 < δ → δ < δ₀ → ‖ϕ_δ - S.forwardMap (i η)‖ ≤ δ →
        ‖invBornPartialSum (restrict S i) K ϕ_δ (max 1 (optimalTruncOrder ρ δ)) - η‖ ≤
          C_opt * δ := by
  rw [← restrict_forwardMap]
  have hG' : ‖(restrict S i).G‖ ≤ g := (norm_restrict_G_le S hi).trans hG
  have hM' : ‖(restrict S i).M‖ ≤ 1 := (norm_restrict_M_le S hi).trans hM
  have hu' : ‖(restrict S i).u₀‖ ≤ 1 := hu
  have hleft' : ∀ x : E', K ((restrict S i).firstBorn x) = x := hleft
  generalize restrict S i = T at *
  have hκ : 0 ≤ κ := (norm_nonneg K).trans hK
  have hMu : ‖T.M‖ * ‖T.u₀‖ ≤ 1 := by
    calc ‖T.M‖ * ‖T.u₀‖ ≤ 1 * 1 := mul_le_mul hM' hu' (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hr_le : κ * ‖T.M‖ * ‖T.u₀‖ ≤ κ := by
    calc κ * ‖T.M‖ * ‖T.u₀‖ = κ * (‖T.M‖ * ‖T.u₀‖) := by ring
      _ ≤ κ * 1 := mul_le_mul_of_nonneg_left hMu hκ
      _ = κ := mul_one _
  have hη_sys : ‖T.G‖ * ‖η‖ < (ρ / 4) * sharpDataRadius (κ * ‖T.M‖ * ‖T.u₀‖) := by
    calc ‖T.G‖ * ‖η‖ ≤ g * ‖η‖ := mul_le_mul_of_nonneg_right hG' (norm_nonneg η)
      _ < (ρ / 4) * sharpDataRadius κ := hη
      _ ≤ (ρ / 4) * sharpDataRadius (κ * ‖T.M‖ * ‖T.u₀‖) :=
          mul_le_mul_of_nonneg_left (sharpDataRadius_anti (by positivity) hr_le) (by positivity)
  have hKerr : ∀ M : ℕ, ‖K - K‖ ≤ 0 * (1 / 2 : ℝ) ^ M := fun M => by
    rw [sub_self, norm_zero, zero_mul]
  exact exists_optimal_linear_rate_doublyTruncated_schedule T hκ (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) le_rfl hρ0 hρ1 K (fun _ => K) hleft' hK (fun _ => hK) hKerr
    hη_sys

/-- A bounded map applied to the data differs from the same map applied to the first-Born data
by the explicit second-order term. -/
theorem norm_map_forwardMap_sub_firstBorn_le {F' : Type*} [NormedAddCommGroup F']
    [NormedSpace 𝕜 F'] [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F) (T : F →L[𝕜] F')
    {τ : ℝ} (hT : ‖T‖ ≤ τ) {η : E} (hη : ‖S.G‖ * ‖η‖ < 1) :
    ‖T (S.forwardMap η) - T (S.firstBorn η)‖ ≤
      τ * (‖S.M‖ * ‖S.u₀‖ * ‖S.G‖ * ‖η‖ ^ 2 / (1 - ‖S.G‖ * ‖η‖)) := by
  rw [← map_sub]
  exact (T.le_opNorm _).trans
    (mul_le_mul hT (S.norm_forwardMap_sub_firstBorn_le hη) (norm_nonneg _)
      ((norm_nonneg T).trans hT))

end Restrict

/-! ### Section 3: Restricted visibility and the left inverse of the fused first-Born map -/

section Visibility

variable {d : ℕ} {ι : Type*} [Fintype ι]

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

/-- The observed band `(jointMask Y)ᶜ` sees the model class `V` with margin `c`:
`c * ‖η‖ ≤ ‖P_{(jointMask Y)ᶜ} η‖` for every `η ∈ V`. -/
def VisibleOn (Y : ι → Set ℝᵈ) (hY : ∀ j, MeasurableSet (Y j)) (V : Submodule ℂ (L2R d))
    (c : ℝ) : Prop :=
  ∀ η : V, c * ‖η‖ ≤
    ‖spectralProj (jointMask Y)ᶜ (measurableSet_jointMask Y hY).compl (η : L2R d)‖

/-- The observation operator `η ↦ P_{(jointMask Y)ᶜ} η` on the model class `V`. -/
def observedOp (Y : ι → Set ℝᵈ) (hY : ∀ j, MeasurableSet (Y j)) (V : Submodule ℂ (L2R d)) :
    V →L[ℂ] L2R d :=
  (spectralProj (jointMask Y)ᶜ (measurableSet_jointMask Y hY).compl).comp V.subtypeL

theorem observedOp_apply (Y : ι → Set ℝᵈ) (hY : ∀ j, MeasurableSet (Y j))
    (V : Submodule ℂ (L2R d)) (η : V) :
    observedOp Y hY V η =
      spectralProj (jointMask Y)ᶜ (measurableSet_jointMask Y hY).compl (η : L2R d) := rfl

theorem VisibleOn.observedOp_bound {Y : ι → Set ℝᵈ} {hY : ∀ j, MeasurableSet (Y j)}
    {V : Submodule ℂ (L2R d)} {c : ℝ} (hvis : VisibleOn Y hY V c) (η : V) :
    c * ‖η‖ ≤ ‖observedOp Y hY V η‖ := hvis η

/-- The left inverse of the fused first-Born map on a visible model class:
`K_V = (P_{(jointMask Y)ᶜ}|_V)⁻¹ ∘ spectralFusionCLM Y`. -/
def visibleLeftInverse (Y : ι → Set ℝᵈ) (hY : ∀ j, MeasurableSet (Y j))
    (V : Submodule ℂ (L2R d)) [CompleteSpace V] {c : ℝ} (hc : 0 < c)
    (hvis : VisibleOn Y hY V c) : (ι → L2R d) →L[ℂ] V :=
  (boundedBelowLeftInverse (observedOp Y hY V) hc hvis.observedOp_bound).comp
    (spectralFusionCLM Y hY)

/-- `K_V` recovers every `η ∈ V` from its per-view masked spectra `P_{(Y j)ᶜ} η`. -/
theorem visibleLeftInverse_masked (Y : ι → Set ℝᵈ) (hY : ∀ j, MeasurableSet (Y j))
    (V : Submodule ℂ (L2R d)) [CompleteSpace V] {c : ℝ} (hc : 0 < c)
    (hvis : VisibleOn Y hY V c) (η : V) :
    visibleLeftInverse Y hY V hc hvis
      (fun j => spectralProj (Y j)ᶜ (hY j).compl (η : L2R d)) = η := by
  rw [visibleLeftInverse, ContinuousLinearMap.comp_apply, spectralFusionCLM_apply_masked,
    ← observedOp_apply Y hY V η]
  exact boundedBelowLeftInverse_apply (observedOp Y hY V) hc hvis.observedOp_bound η

theorem norm_visibleLeftInverse_le (Y : ι → Set ℝᵈ) (hY : ∀ j, MeasurableSet (Y j))
    (V : Submodule ℂ (L2R d)) [CompleteSpace V] {c : ℝ} (hc : 0 < c)
    (hvis : VisibleOn Y hY V c) :
    ‖visibleLeftInverse Y hY V hc hvis‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * c⁻¹ :=
  calc ‖visibleLeftInverse Y hY V hc hvis‖
      ≤ ‖boundedBelowLeftInverse (observedOp Y hY V) hc hvis.observedOp_bound‖ *
          ‖spectralFusionCLM Y hY‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ c⁻¹ * Real.sqrt (Fintype.card ι : ℝ) :=
        mul_le_mul (norm_boundedBelowLeftInverse_le _ hc hvis.observedOp_bound)
          (norm_spectralFusionCLM_le Y hY) (norm_nonneg _) (inv_nonneg.mpr hc.le)
    _ = Real.sqrt (Fintype.card ι : ℝ) * c⁻¹ := mul_comm _ _

/-- The old Born-branch hypothesis `‖P_X P_{jointMask Y}‖ ≤ α < 1` is restricted visibility of the
whole space `V = SupportedL2 X hX` with margin `c = 1 - α`. -/
theorem visibleOn_supportedL2_of_fup {X : Set ℝᵈ} (hX : MeasurableSet X) (Y : ι → Set ℝᵈ)
    (hY : ∀ j, MeasurableSet (Y j)) {α : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α)
    (hα : α < 1) : VisibleOn Y hY (SupportedL2 X hX) (1 - α) := fun η =>
  fup_superResolution_stability X (jointMask Y) hX (measurableSet_jointMask Y hY) hnorm hα η

/-- Visibility passes to smaller model classes. -/
theorem VisibleOn.mono {Y : ι → Set ℝᵈ} {hY : ∀ j, MeasurableSet (Y j)}
    {V W : Submodule ℂ (L2R d)} {c : ℝ} (hvis : VisibleOn Y hY W c) (hVW : V ≤ W) :
    VisibleOn Y hY V c := fun η => hvis ⟨(η : L2R d), hVW η.2⟩

/-- Visibility with margin `c` implies visibility with any smaller margin. -/
theorem VisibleOn.anti {Y : ι → Set ℝᵈ} {hY : ∀ j, MeasurableSet (Y j)}
    {V : Submodule ℂ (L2R d)} {c c' : ℝ} (hvis : VisibleOn Y hY V c) (hc : c' ≤ c) :
    VisibleOn Y hY V c' := fun η =>
  (mul_le_mul_of_nonneg_right hc (norm_nonneg η)).trans (hvis η)

/-- The margin of visibility never exceeds `1` on a nonzero model class. -/
theorem VisibleOn.le_one {Y : ι → Set ℝᵈ} {hY : ∀ j, MeasurableSet (Y j)}
    {V : Submodule ℂ (L2R d)} {c : ℝ} (hvis : VisibleOn Y hY V c) {η : V} (hη : η ≠ 0) :
    c ≤ 1 := by
  have h1 := hvis η
  have h2 := norm_spectralProj_apply_le (jointMask Y)ᶜ (measurableSet_jointMask Y hY).compl
    (η : L2R d)
  have hpos : 0 < ‖η‖ := (norm_pos_iff (a := η)).mpr hη
  have h3 : c * ‖η‖ ≤ 1 * ‖η‖ := by
    rw [one_mul]
    exact h1.trans h2
  exact le_of_mul_le_mul_right h3 hpos

end Visibility

/-! ### Section 4: Exact and noisy inverse Born recovery on a visible model class (3D) -/

section Recovery

variable {ι : Type*} [Fintype ι]

/-- The inclusion of a model class `V ≤ SupportedL2 X hX` into the contrasts supported in `X`. -/
def modelInclusion {X : Set R3} {hX : MeasurableSet X} {V : Submodule ℂ (L2R 3)}
    (hV : V ≤ SupportedL2 X hX) : V →L[ℂ] SupportedL2 X hX :=
  V.subtypeL.codRestrict (SupportedL2 X hX) fun η => hV η.2

theorem coe_modelInclusion {X : Set R3} {hX : MeasurableSet X} {V : Submodule ℂ (L2R 3)}
    (hV : V ≤ SupportedL2 X hX) (η : V) : ((modelInclusion hV η : SupportedL2 X hX) : L2R 3) = η :=
  rfl

theorem norm_modelInclusion_le {X : Set R3} {hX : MeasurableSet X} {V : Submodule ℂ (L2R 3)}
    (hV : V ≤ SupportedL2 X hX) : ‖modelInclusion hV‖ ≤ 1 :=
  (modelInclusion hV).opNorm_le_bound zero_le_one fun η => by
    rw [one_mul]
    exact le_of_eq rfl

/-- The multi-angle 3D Helmholtz Lippmann–Schwinger system restricted to the model class `V`. -/
def visibleHelmholtz3DSystem (k : ι → ℝ) (θ : ι → R3) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {V : Submodule ℂ (L2R 3)}
    (hV : V ≤ SupportedL2 X hX) :
    LippmannSchwingerSystem ℂ V (ι → LInfR3 X) (ι → L2R 3) :=
  restrict (multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub) (modelInclusion hV)

/-- The restricted system has the data of the full multi-angle system. -/
theorem visibleHelmholtz3DSystem_forwardMap (k : ι → ℝ) (θ : ι → R3) {X : Set R3}
    (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {V : Submodule ℂ (L2R 3)}
    (hV : V ≤ SupportedL2 X hX) (η : V) :
    (visibleHelmholtz3DSystem k θ hX Y hY hR hXsub hV).forwardMap η =
      (multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub).forwardMap (modelInclusion hV η) :=
  restrict_forwardMap _ _ η

theorem visibleLeftInverse_firstBorn (k : ι → ℝ) (θ : ι → R3) {X : Set R3}
    (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {V : Submodule ℂ (L2R 3)}
    (hV : V ≤ SupportedL2 X hX) [CompleteSpace V] {c : ℝ} (hc : 0 < c)
    (hvis : VisibleOn Y hY V c) (η : V) :
    visibleLeftInverse Y hY V hc hvis
      ((multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub).firstBorn (modelInclusion hV η)) =
        η := by
  have h : (multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub).firstBorn (modelInclusion hV η) =
      fun j => spectralProj (Y j)ᶜ (hY j).compl (η : L2R 3) :=
    multiAngleHelmholtz3DSystem_firstBorn k θ hX Y hY hR hXsub (modelInclusion hV η)
  exact (congrArg (visibleLeftInverse Y hY V hc hvis) h).trans
    (visibleLeftInverse_masked Y hY V hc hvis η)

/-- **Exact inverse Born recovery on a visible model class.**
If the observed band sees the model class `V ≤ SupportedL2 X hX` with margin `c > 0`, then every
contrast `η ∈ V` below the explicit threshold is recovered exactly by the inverse Born series,
preconditioned by `visibleLeftInverse`, from the nonlinear multi-view data of the full system.
No contraction `‖P_X P_{jointMask Y}‖ < 1` is assumed. -/
theorem multiAngle_helmholtz3D_closedForm_of_visibleOn (k : ι → ℝ) (θ : ι → R3) {X : Set R3}
    (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {V : Submodule ℂ (L2R 3)}
    (hV : V ≤ SupportedL2 X hX) [CompleteSpace V] {c : ℝ} (hc : 0 < c)
    (hvis : VisibleOn Y hY V c) {η : V}
    (hη : maxWavenumber k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ <
      sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * c⁻¹) / 2) :
    HasSum
      ((visibleHelmholtz3DSystem k θ hX Y hY hR hXsub hV).invBornTerm
        (visibleLeftInverse Y hY V hc hvis)
        ((multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub).forwardMap (modelInclusion hV η)))
      η :=
  restrict_inverseBornSeries_recovers (multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub)
    (norm_modelInclusion_le hV) (visibleLeftInverse Y hY V hc hvis)
    (visibleLeftInverse_firstBorn k θ hX Y hY hR hXsub hV hc hvis)
    (norm_multiAngleVolumeBilin_le k hX hR hXsub) (norm_multiAngleMeasBilin_le_one k θ hX Y hY)
    (norm_multiAngleIncidentWave_le_one k θ X) (norm_visibleLeftInverse_le Y hY V hc hvis) hη

/-- **`O(δ)` noisy inverse Born recovery on a visible model class.**
With margin `c > 0` on `V` and `η ∈ V` below the explicit threshold, the finite inverse Born sum
with `N(δ) = max 1 ⌈log δ / log ρ⌉` terms, preconditioned by `visibleLeftInverse`, recovers `η`
within `C_opt * δ` from any data within `δ` of the nonlinear data of the full system. -/
theorem multiAngle_helmholtz3D_noisy_optimal_rate_of_visibleOn (k : ι → ℝ) (θ : ι → R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {V : Submodule ℂ (L2R 3)}
    (hV : V ≤ SupportedL2 X hX) [CompleteSpace V] {c ρ : ℝ} (hc : 0 < c)
    (hvis : VisibleOn Y hY V c) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {η : V}
    (hη : maxWavenumber k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ <
      (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * c⁻¹)) :
    ∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
      ∀ (δ : ℝ) (ϕ_δ : ι → L2R 3), 0 < δ → δ < δ₀ →
        ‖ϕ_δ - (multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub).forwardMap
          (modelInclusion hV η)‖ ≤ δ →
        ‖invBornPartialSum (visibleHelmholtz3DSystem k θ hX Y hY hR hXsub hV)
            (visibleLeftInverse Y hY V hc hvis) ϕ_δ
            (max 1 (optimalTruncOrder ρ δ)) - η‖ ≤ C_opt * δ :=
  restrict_noisy_optimal_rate (multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub)
    (norm_modelInclusion_le hV) (visibleLeftInverse Y hY V hc hvis)
    (visibleLeftInverse_firstBorn k θ hX Y hY hR hXsub hV hc hvis)
    (norm_multiAngleVolumeBilin_le k hX hR hXsub) (norm_multiAngleMeasBilin_le_one k θ hX Y hY)
    (norm_multiAngleIncidentWave_le_one k θ X) (norm_visibleLeftInverse_le Y hY V hc hvis)
    hρ0 hρ1 hη

/-- **No model class: fusing the raw data returns the observed part up to `O(‖η‖²)`.**
For every contrast `η` supported in `X` with `‖G‖ ‖η‖ < 1`, the fused nonlinear data differ from
the observed part `P_{(jointMask Y)ᶜ} η` by at most
`√|ι| * ‖M‖ ‖u₀‖ ‖G‖ ‖η‖² / (1 - ‖G‖ ‖η‖)`. -/
theorem norm_spectralFusion_forwardMap_sub_observed_le (k : ι → ℝ) (θ : ι → R3) {X : Set R3}
    (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hη : ‖(multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub).G‖ * ‖η‖ < 1) :
    ‖spectralFusionCLM Y hY ((multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub).forwardMap η) -
        spectralProj (jointMask Y)ᶜ (measurableSet_jointMask Y hY).compl (η : L2R 3)‖ ≤
      Real.sqrt (Fintype.card ι : ℝ) *
        (‖(multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub).M‖ *
          ‖(multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub).u₀‖ *
          ‖(multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub).G‖ * ‖η‖ ^ 2 /
          (1 - ‖(multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub).G‖ * ‖η‖)) := by
  have hfirst : spectralFusionCLM Y hY
      ((multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub).firstBorn η) =
      spectralProj (jointMask Y)ᶜ (measurableSet_jointMask Y hY).compl (η : L2R 3) :=
    (congrArg (spectralFusionCLM Y hY)
      (multiAngleHelmholtz3DSystem_firstBorn k θ hX Y hY hR hXsub η)).trans
      (spectralFusionCLM_apply_masked Y hY (η : L2R 3))
  exact le_of_eq_of_le
    (congrArg (fun z => ‖spectralFusionCLM Y hY
      ((multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub).forwardMap η) - z‖) hfirst.symm)
    (norm_map_forwardMap_sub_firstBorn_le (multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub)
      (spectralFusionCLM Y hY) (norm_spectralFusionCLM_le Y hY) hη)

end Recovery

end MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D
