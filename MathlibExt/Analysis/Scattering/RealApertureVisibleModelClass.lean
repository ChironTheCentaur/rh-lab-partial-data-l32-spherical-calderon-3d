/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.RealApertureFUPObstruction
public import MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D

/-!
# A bounded (Ewald) aperture meets restricted visibility, where the FUP contraction fails

`RealApertureFUPObstruction` shows that the global Born-branch hypothesis
`‖P_X P_{jointMask Y}‖ ≤ α < 1` fails whenever every observed band `(Y j)ᶜ` is bounded.
`RestrictedVisibilityBornInversion3D` replaces it by `VisibleOn Y hY V c` on a model class `V`.
This file shows that the replacement is met by a bounded aperture, on the same data for which the
old hypothesis fails.

* `visibleOn_span_singleton`: the line spanned by `f` is visible with margin
  `‖P_{(jointMask Y)ᶜ} f‖ / ‖f‖`.
* `spectralProj_indicatorL2_ne_zero`: if the band `Ω` contains a ball around the origin and
  `0 < volume X < ∞`, then `P_Ω 1_X ≠ 0`.
* `exists_visible_modelClass_of_ewald`: for views with Ewald-bounded observed bands, one of
  which contains a ball around the origin, the old hypothesis fails for every `α < 1` **and**
  there is a nonzero complete model class `V ≤ SupportedL2 X hX` with `VisibleOn Y hY V c`,
  `c > 0`.
* `exists_nonzero_recovered_contrast_of_ewald`: on such an aperture a nonzero contrast is
  recovered exactly by the inverse Born series from the nonlinear multi-view data.
* `ewaldBallMask`, `exists_nonzero_recovered_contrast_ewaldBallMask`: the same with no
  hypothesis on the masks, for the aperture that observes exactly the Ewald balls
  `closedBall 0 (|k j| / π)`.

The model class of the witness is one-dimensional (the line through `1_X`). That every
finite-dimensional class is visible for such an aperture is not proved here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.RealApertureVisibleModelClass

open MeasureTheory FourierTransform Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.RealApertureFUPObstruction
open MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D

/-! ### Section 1: A line is visible as soon as its generator is seen -/

section Line

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- The line spanned by `f` is visible with margin `‖P_{(jointMask Y)ᶜ} f‖ / ‖f‖`. -/
theorem visibleOn_span_singleton (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (f : L2R d) :
    VisibleOn Y hY (Submodule.span ℂ {f})
      (‖spectralProj (jointMask Y)ᶜ (measurableSet_jointMask Y hY).compl f‖ / ‖f‖) := by
  intro η
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp η.2
  have hnorm : ‖η‖ = ‖a‖ * ‖f‖ := by
    calc ‖η‖ = ‖(η : L2R d)‖ := rfl
      _ = ‖a • f‖ := by rw [ha]
      _ = ‖a‖ * ‖f‖ := norm_smul a f
  rw [hnorm, ← ha, map_smul, norm_smul]
  by_cases hf : ‖f‖ = 0
  · rw [hf, div_zero, zero_mul]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · rw [div_mul_eq_mul_div, div_le_iff₀ (lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf))]
    exact le_of_eq (by ring)

end Line

/-! ### Section 2: The indicator of the support is seen by any band around the origin -/

section Indicator

variable {d : ℕ}

/-- The indicator `1_X` as an element of `L²`. -/
def indicatorL2 {X : Set (Rd d)} (hX : MeasurableSet X) (hXfin : volume X ≠ ⊤) : L2R d :=
  (memLp_modIndicator hX hXfin 0).toLp (modIndicator X 0)

theorem modIndicator_zero (X : Set (Rd d)) :
    modIndicator X 0 = X.indicator fun _ => (1 : ℂ) := by
  ext x
  unfold modIndicator
  by_cases hx : x ∈ X <;> simp [hx]

theorem indicatorL2_mem_supportedL2 {X : Set (Rd d)} (hX : MeasurableSet X)
    (hXfin : volume X ≠ ⊤) : indicatorL2 hX hXfin ∈ SupportedL2 X hX := by
  rw [mem_supportedL2_iff]
  have hgcoe : (indicatorL2 hX hXfin : Rd d → ℂ) =ᵐ[volume] modIndicator X 0 :=
    (memLp_modIndicator hX hXfin 0).coeFn_toLp
  apply Lp.ext
  filter_upwards [spatialProj_coeFn X hX (indicatorL2 hX hXfin), hgcoe] with x h1 h2
  rw [h1]
  by_cases hx : x ∈ X
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, h2]
    unfold modIndicator
    rw [Set.indicator_of_notMem hx]

/-- The Fourier transform of `1_X` at the origin is the volume of `X`. -/
theorem fourier_modIndicator_zero_apply_zero (X : Set (Rd d)) (hX : MeasurableSet X) :
    𝓕 (modIndicator X 0) 0 = ((volume.real X : ℝ) : ℂ) := by
  rw [Real.fourier_eq, modIndicator_zero]
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul]
  rw [integral_indicator hX, setIntegral_const]
  simp

/-- **A band around the origin sees the indicator of the support.** If `0 < volume X < ∞` and
the band `Ω` contains a ball around the origin, then `P_Ω 1_X ≠ 0`. -/
theorem spectralProj_indicatorL2_ne_zero {X Ω : Set (Rd d)} (hX : MeasurableSet X)
    (hΩ : MeasurableSet Ω) (hXpos : 0 < volume X) (hXfin : volume X ≠ ⊤) {ε : ℝ} (hε : 0 < ε)
    (hball : ball (0 : Rd d) ε ⊆ Ω) : spectralProj Ω hΩ (indicatorL2 hX hXfin) ≠ 0 := by
  intro hzero
  set g := indicatorL2 hX hXfin
  set φ : Rd d → ℂ := 𝓕 (modIndicator X 0)
  have hcont : Continuous φ :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) (integrable_modIndicator hX hXfin 0)
  have hφ0 : φ 0 ≠ 0 := by
    change 𝓕 (modIndicator X 0) 0 ≠ 0
    rw [fourier_modIndicator_zero_apply_zero X hX]
    have hpos : 0 < volume.real X := ENNReal.toReal_pos hXpos.ne' hXfin
    exact_mod_cast hpos.ne'
  have hF : φ =ᵐ[volume] ((𝓕 g : L2R d) : Rd d → ℂ) :=
    fourier_ae_eq_L2_Rd (integrable_modIndicator hX hXfin 0) (memLp_modIndicator hX hXfin 0)
  have hproj : spatialProj Ω hΩ (𝓕 g) = 0 := by
    rw [← fourier_spectralProj, hzero]
    exact map_zero _
  have hae : Ω.indicator ((𝓕 g : L2R d) : Rd d → ℂ) =ᵐ[volume] 0 := by
    have h1 := spatialProj_coeFn Ω hΩ (𝓕 g)
    rw [hproj] at h1
    exact h1.symm.trans (Lp.coeFn_zero _ _ _)
  set U : Set (Rd d) := ball (0 : Rd d) ε ∩ {ξ | φ ξ ≠ 0}
  have hUopen : IsOpen U := isOpen_ball.inter (isOpen_ne_fun hcont continuous_const)
  have hUne : U.Nonempty := ⟨0, mem_ball_self hε, hφ0⟩
  have hUpos : 0 < volume U := hUopen.measure_pos volume hUne
  have hUnull : volume U = 0 := by
    have hboth : ∀ᵐ ξ ∂volume, ξ ∉ U := by
      filter_upwards [hF, hae] with ξ h1 h2 hξU
      have hξΩ : ξ ∈ Ω := hball hξU.1
      have h3 : ((𝓕 g : L2R d) : Rd d → ℂ) ξ = 0 := by
        have := h2
        rwa [Set.indicator_of_mem hξΩ] at this
      exact hξU.2 (h1.trans h3)
    exact measure_eq_zero_iff_ae_notMem.mpr hboth
  exact hUpos.ne' hUnull

theorem indicatorL2_ne_zero {X : Set (Rd d)} (hX : MeasurableSet X) (hXpos : 0 < volume X)
    (hXfin : volume X ≠ ⊤) : indicatorL2 hX hXfin ≠ 0 := by
  intro h0
  refine spectralProj_indicatorL2_ne_zero hX MeasurableSet.univ hXpos hXfin zero_lt_one
    (subset_univ _) ?_
  rw [h0]
  exact map_zero _

end Indicator

/-! ### Section 3: Ewald apertures: the old hypothesis fails, the new one holds -/

section Ewald

/-- The aperture that observes exactly the Ewald balls: view `j` misses every frequency outside
`closedBall 0 (|k j| / π)`. -/
def ewaldBallMask {ι : Type*} (k : ι → ℝ) (j : ι) : Set R3 :=
  (closedBall (0 : R3) (|k j| / Real.pi))ᶜ

theorem measurableSet_ewaldBallMask {ι : Type*} (k : ι → ℝ) (j : ι) :
    MeasurableSet (ewaldBallMask k j) :=
  measurableSet_closedBall.compl

variable {ι : Type*} [Fintype ι]

/-- **Old hypothesis fails, new hypothesis holds.** For views whose observed bands lie in their
Ewald balls `closedBall 0 (|k j| / π)`, one of which contains a ball around the origin, and a
support `X` of positive volume inside a ball: no `α < 1` bounds `‖P_X P_{jointMask Y}‖`, and yet
there is a nonzero complete model class `V ≤ SupportedL2 X hX` that the aperture sees with a
margin `c > 0`. -/
theorem exists_visible_modelClass_of_ewald (k : ι → ℝ) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) (hXpos : 0 < volume X)
    (hEwald : ∀ j, (Y j)ᶜ ⊆ closedBall (0 : R3) (|k j| / Real.pi)) {j₀ : ι} {ε : ℝ}
    (hε : 0 < ε) (hcenter : ball (0 : R3) ε ⊆ (Y j₀)ᶜ) :
    (∀ α : ℝ, α < 1 →
      ¬ ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α) ∧
    ∃ (V : Submodule ℂ (L2R 3)) (_ : CompleteSpace V) (c : ℝ),
      V ≤ SupportedL2 X hX ∧ V ≠ ⊥ ∧ 0 < c ∧ VisibleOn Y hY V c := by
  have hXfin : volume X ≠ ⊤ := ((measure_mono hXsub).trans_lt measure_closedBall_lt_top).ne
  refine ⟨fun α hα1 hnorm =>
    born_branch_fup_hypothesis_false_of_ewald k hX Y hY hXsub hXpos hEwald hnorm hα1, ?_⟩
  set f : L2R 3 := indicatorL2 hX hXfin
  have hf0 : f ≠ 0 := indicatorL2_ne_zero hX hXpos hXfin
  have hobs : ball (0 : R3) ε ⊆ (jointMask Y)ᶜ := fun ξ hξ hmem =>
    hcenter hξ (Set.mem_iInter.mp hmem j₀)
  have hPf : spectralProj (jointMask Y)ᶜ (measurableSet_jointMask Y hY).compl f ≠ 0 :=
    spectralProj_indicatorL2_ne_zero hX (measurableSet_jointMask Y hY).compl hXpos hXfin hε hobs
  refine ⟨Submodule.span ℂ {f}, FiniteDimensional.completeSpace ℂ _,
    ‖spectralProj (jointMask Y)ᶜ (measurableSet_jointMask Y hY).compl f‖ / ‖f‖, ?_, ?_, ?_,
    visibleOn_span_singleton Y hY f⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact indicatorL2_mem_supportedL2 hX hXfin
  · intro hbot
    exact hf0 ((Submodule.span_singleton_eq_bot).mp hbot)
  · exact div_pos (norm_pos_iff.mpr hPf) (norm_pos_iff.mpr hf0)

/-- A nonzero normed space contains nonzero vectors below any positive threshold. -/
theorem exists_ne_zero_mul_norm_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hne : ∃ w : E, w ≠ 0) {g τ : ℝ} (hg : 0 ≤ g) (hτ : 0 < τ) :
    ∃ η : E, η ≠ 0 ∧ g * ‖η‖ < τ := by
  obtain ⟨w, hw0⟩ := hne
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  set t : ℝ := τ / (2 * (g + 1) * ‖w‖)
  have ht : 0 < t := by positivity
  have hnorm : ‖(t : ℂ) • w‖ = t * ‖w‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  refine ⟨(t : ℂ) • w, smul_ne_zero (by exact_mod_cast ht.ne') hw0, ?_⟩
  rw [hnorm]
  have h1 : t * ‖w‖ = τ / (2 * (g + 1)) := by
    simp only [t]
    field_simp
  rw [h1, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith

/-- **A nonzero contrast is recovered from a bounded aperture.** Under the hypotheses of
`exists_visible_modelClass_of_ewald` there are a model class `V ≤ SupportedL2 X hX`, a margin
`c > 0` and a nonzero `η ∈ V` that the inverse Born series, preconditioned by
`visibleLeftInverse`, recovers exactly from the nonlinear multi-view data. -/
theorem exists_nonzero_recovered_contrast_of_ewald (k : ι → ℝ) (θ : ι → R3) {X : Set R3}
    (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (hXpos : 0 < volume X)
    (hEwald : ∀ j, (Y j)ᶜ ⊆ closedBall (0 : R3) (|k j| / Real.pi)) {j₀ : ι} {ε : ℝ}
    (hε : 0 < ε) (hcenter : ball (0 : R3) ε ⊆ (Y j₀)ᶜ) :
    ∃ (V : Submodule ℂ (L2R 3)) (_ : CompleteSpace V) (hV : V ≤ SupportedL2 X hX) (c : ℝ)
      (hc : 0 < c) (hvis : VisibleOn Y hY V c) (η : V), η ≠ 0 ∧
      HasSum
        ((visibleHelmholtz3DSystem k θ hX Y hY hR hXsub hV).invBornTerm
          (visibleLeftInverse Y hY V hc hvis)
          ((multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub).forwardMap (modelInclusion hV η)))
        η := by
  obtain ⟨-, V, hVc, c, hV, hVne, hc, hvis⟩ :=
    exists_visible_modelClass_of_ewald k hX Y hY hXsub hXpos hEwald hε hcenter
  have hne : ∃ w : V, w ≠ 0 := by
    obtain ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVne
    exact ⟨⟨v, hvV⟩, fun h => hv0 (congrArg Subtype.val h)⟩
  obtain ⟨η, hη0, hsmall⟩ := exists_ne_zero_mul_norm_lt hne
    (g := maxWavenumber k ^ 2 * Real.sqrt (R / (2 * Real.pi))) (by positivity)
    (τ := sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * c⁻¹) / 2)
    (half_pos (sharpDataRadius_pos (by positivity)))
  exact ⟨V, hVc, hV, c, hc, hvis, η, hη0,
    multiAngle_helmholtz3D_closedForm_of_visibleOn k θ hX Y hY hR hXsub hV hc hvis hsmall⟩

/-- **Zero-hypothesis form on the Ewald-ball aperture.** If some view has `k j₀ ≠ 0` and `X` has
positive volume inside a ball of radius `R`, then for the aperture observing exactly the Ewald
balls the old hypothesis fails for every `α < 1`, and a nonzero contrast supported in `X` is
recovered exactly by the inverse Born series on a visible model class. -/
theorem exists_nonzero_recovered_contrast_ewaldBallMask (k : ι → ℝ) (θ : ι → R3) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (hXpos : 0 < volume X) {j₀ : ι} (hk : k j₀ ≠ 0) :
    (∀ α : ℝ, α < 1 →
      ¬ ‖spatialProj X hX * spectralProj (jointMask (ewaldBallMask k))
        (measurableSet_jointMask _ (measurableSet_ewaldBallMask k))‖ ≤ α) ∧
    ∃ (V : Submodule ℂ (L2R 3)) (_ : CompleteSpace V) (hV : V ≤ SupportedL2 X hX) (c : ℝ)
      (hc : 0 < c) (hvis : VisibleOn (ewaldBallMask k) (measurableSet_ewaldBallMask k) V c)
      (η : V), η ≠ 0 ∧
      HasSum
        ((visibleHelmholtz3DSystem k θ hX (ewaldBallMask k) (measurableSet_ewaldBallMask k) hR
            hXsub hV).invBornTerm
          (visibleLeftInverse (ewaldBallMask k) (measurableSet_ewaldBallMask k) V hc hvis)
          ((multiAngleHelmholtz3DSystem k θ hX (ewaldBallMask k) (measurableSet_ewaldBallMask k)
            hR hXsub).forwardMap (modelInclusion hV η)))
        η := by
  have hEwald : ∀ j, (ewaldBallMask k j)ᶜ ⊆ closedBall (0 : R3) (|k j| / Real.pi) := fun j => by
    rw [ewaldBallMask, compl_compl]
  have hε : 0 < |k j₀| / Real.pi := div_pos (abs_pos.mpr hk) Real.pi_pos
  have hcenter : ball (0 : R3) (|k j₀| / Real.pi) ⊆ (ewaldBallMask k j₀)ᶜ := by
    rw [ewaldBallMask, compl_compl]
    exact ball_subset_closedBall
  exact ⟨(exists_visible_modelClass_of_ewald k hX (ewaldBallMask k)
      (measurableSet_ewaldBallMask k) hXsub hXpos hEwald hε hcenter).1,
    exists_nonzero_recovered_contrast_of_ewald k θ hX (ewaldBallMask k)
      (measurableSet_ewaldBallMask k) hR hXsub hXpos hEwald hε hcenter⟩

end Ewald

end MathlibExt.Analysis.Scattering.RealApertureVisibleModelClass
