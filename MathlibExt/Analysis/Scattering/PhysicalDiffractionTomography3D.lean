/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
public import MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D
public import MathlibExt.Analysis.Scattering.ForwardFieldExistencePassiveL23DND

/-!
# Physical diffraction tomography in 3D: uniqueness, CGO limit formula, Born branch

`closedForm_nonlinear_diffraction_tomography_master_theorem` is stated for model data: CGO
incident waves, a Lippmann–Schwinger resolvent assumed invertible, `C²` fields, and a global
contraction `‖P_X P_{jointMask Y}‖ ≤ α < 1` that is false for every real aperture. This file
states the physical 3D problem: a passive medium `η` (`0 ≤ Im η` a.e.), probed by
plane waves `e^{i k ⟨x, θ⟩}` at one wavenumber `k > 0`, with data the far-field patterns
`A_η(ω; θ)` for all unit `θ, ω`. Everything the closure links now prove is discharged.

`physical_diffraction_tomography_3D` gives, with standing hypotheses only `k > 0` and
`X ⊆ closedBall 0 R` measurable:

1. **Forward problem** (link 1): for every passive `η ∈ L²(X)` (main's contrast class, no bound)
   and unit `θ` the Lippmann–Schwinger equation
   `u = e^{ik⟨·,θ⟩} + V_k(η) u` has exactly one solution in `L^∞(X)`, the total field `u^θ`, and
   `u^θ` solves `Δu + k²(1 + η)u = 0` in the sense of distributions.
2. **Uniqueness** (link 2): plane-wave far fields at one `k` determine a passive `η ∈ L^∞(X)`.
3. **Data → CGO data** (link 2): they determine the CGO scattering transform `t_η(ξ, k, s)`.
4. **CGO limit formula (given `t_η`)**: `𝓕(1_X η)(ξ / 2π) = lim_{s→∞} k⁻² t_η(ξ, k, s)`, with the
   explicit rate `L⁴ k² ‖η‖² / (2π s − L k² ‖η‖)` (no smallness on `η`).
5. **Stable Born branch** (link 3): on any model class `V` the aperture sees with margin `c`
   (`VisibleOn`), every passive `η ∈ V ⊆ L²(X)` below the explicit threshold is the sum of the
   inverse Born series of its multi-view data, the data are the masked spectra of the physical
   induced sources `η u^{θ_j}`, and noisy data give the `O(δ)` rate.

## What is still assumed (and not proved here)

* Clause 5 assumes `VisibleOn Y hY V c` and the smallness threshold. `VisibleOn` holds for every
  finite-dimensional `V` with some `c > 0` (`exists_visibleOn_of_finiteDimensional`), but `c` is
  not quantified, and its data model is the Ewald-masked spectrum of the induced source, not the
  pointwise far field on `S² × S²`.
* `t_η` is defined from `η` (the torus CGO remainder of `η`), and clause 3 follows from clause 2
  (once `η₁ = η₂` every function of `η` agrees). So clauses 3-4 are uniqueness plus a limit formula
  for an `η`-built quantity: nothing here is a closed-form reconstruction from measured data. The
  map from plane-wave far fields to `t_η` is proved to exist but is not given by a formula; no
  stability estimate from noisy plane-wave far fields is proved.
* Clauses 2-3 need `η ∈ L^∞(X)` (clauses 1 and 5 hold on all of `L²(X)`). `k ≤ 0`, non-passive
  media and 2D are not covered.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D

open MeasureTheory FourierTransform Filter Topology Metric Set Laplacian
open scoped SchwartzMap

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D

variable {X : Set R3}

/-! ### Section 1: The physical vocabulary -/

/-- A contrast is **passive** (absorbing or lossless) when `0 ≤ Im η` a.e. on `X`. -/
def IsPassive (η : LInfR3 X) : Prop :=
  ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im

/-- A square-integrable contrast (main's class `SupportedL2 X`) is **passive** when
`0 ≤ Im η` a.e. on `X`. No boundedness is assumed. -/
def IsPassiveL2 {hX : MeasurableSet X} (η : SupportedL2 X hX) : Prop :=
  ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im

/-- A passive bounded contrast is a passive square-integrable contrast. -/
theorem isPassiveL2_lInfToSupportedL2 (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {η : LInfR3 X} (hp : IsPassive η) :
    IsPassiveL2 (lInfToSupportedL2 hX hR hXsub η) := by
  filter_upwards [ae_lInfToSupportedL2_eq hX hR hXsub η, hp] with y h1 h2
  rw [h1]; exact h2

/-- Two contrasts have the **same plane-wave far-field data** at wavenumber `k`: the far-field
patterns `A(ω; θ)` of their physical total fields agree for all unit `θ, ω`. -/
def SamePlaneWaveData (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η₁ η₂ : LInfR3 X) : Prop :=
  ∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
    farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
        (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω =
      farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
        (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω

/-! ### Section 2: The physical total field -/

section Forward

/-- The physical total field solves the Lippmann–Schwinger equation whenever `1 - V_k(η)` is a
unit. -/
theorem totalField_eq_add_of_isUnit (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η)) (θ : R3) :
    totalField k hX hR hXsub η θ =
      incidentPlaneWave k θ X +
        helmholtzVolumeBilin k hX hR hXsub η (totalField k hX hR hXsub η θ) := by
  have hmul : (1 - helmholtzVolumeBilin k hX hR hXsub η) * lsResolvent k hX hR hXsub η = 1 :=
    Ring.mul_inverse_cancel _ hunit
  have h1 : (1 - helmholtzVolumeBilin k hX hR hXsub η) (totalField k hX hR hXsub η θ) =
      incidentPlaneWave k θ X := by
    change (1 - helmholtzVolumeBilin k hX hR hXsub η)
        (lsResolvent k hX hR hXsub η (incidentPlaneWave k θ X)) = _
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hmul]; rfl
  rw [sub_apply, one_apply_eq_self] at h1
  exact sub_eq_iff_eq_add.mp h1

/-- Any solution of the Lippmann–Schwinger equation is the physical total field, when
`1 - V_k(η)` is a unit. -/
theorem eq_totalField_of_isUnit (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η)) (θ : R3) {u : LInfR3 X}
    (hu : u = incidentPlaneWave k θ X + helmholtzVolumeBilin k hX hR hXsub η u) :
    u = totalField k hX hR hXsub η θ := by
  have hinv : lsResolvent k hX hR hXsub η * (1 - helmholtzVolumeBilin k hX hR hXsub η) = 1 :=
    Ring.inverse_mul_cancel _ hunit
  have h1 : (1 - helmholtzVolumeBilin k hX hR hXsub η) u = incidentPlaneWave k θ X := by
    rw [sub_apply, one_apply_eq_self]
    exact sub_eq_iff_eq_add.mpr hu
  change u = lsResolvent k hX hR hXsub η (incidentPlaneWave k θ X)
  rw [← h1, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hinv]; rfl

/-- **Distributional Helmholtz equation of the physical total field**, when `1 - V_k(η)` is a
unit: `Δu + k² (1 + η) u = 0` against every Schwartz test function. -/
theorem totalField_distributional_pde_of_isUnit (k : ℝ) {θ : R3} (hθ : ‖θ‖ = 1)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η))
    (φ : 𝓢(R3, ℂ)) :
    ∫ x : R3, totalWavefield3D k θ η (totalField k hX hR hXsub η θ) x *
        (Δ φ x + (k : ℂ) ^ 2 * (1 + X.indicator (η : L2R 3) x) * φ x) = 0 := by
  have hLS := totalField_eq_add_of_isUnit k hX hR hXsub η hunit θ
  rw [helmholtzVolumeBilin_apply] at hLS
  have hls : ∀ᵐ x ∂((volume : Measure R3).restrict X),
      totalField k hX hR hXsub η θ x =
        totalWavefield3D k θ η (totalField k hX hR hXsub η θ) x := by
    have hadd := Lp.coeFn_add (incidentPlaneWave k θ X)
      (helmholtzVolumeOp k hX hR hXsub η (totalField k hX hR hXsub η θ))
    rw [← hLS] at hadd
    filter_upwards [hadd, incidentPlaneWave_coeFn k θ X,
      helmholtzVolumeOp_coeFn k hX hR hXsub η (totalField k hX hR hXsub η θ)] with x hx1 hx2 hx3
    rw [hx1, Pi.add_apply, hx2, hx3]
    rfl
  exact helmholtz_lippmannSchwinger_distributional_pde k hθ hR hXsub hls φ

end Forward

/-! ### Section 3: The Born-branch data are physical -/

section BornData

variable {ι : Type*} [Fintype ι]

/-- **The Born system's total fields are the physical total fields.** For views at one wavenumber
`k`, whenever the Neumann series converges (`‖G‖ ‖η‖ < 1`) and `1 - V_k(η)` is a unit, view `j` of
the multi-view total field is the physical total field for incidence `θ j`. -/
theorem multiAngle_totalField_eq_totalField (k : ℝ) (θ : ι → R3) (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {η : SupportedL2 X hX}
    (hG : ‖(multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).G‖ * ‖η‖ < 1)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η)) (j : ι) :
    (multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).totalField η j =
      totalField k hX hR hXsub η (θ j) := by
  have hLS := (multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).lippmannSchwinger_eq hG
  refine eq_totalField_of_isUnit k hX hR hXsub η hunit (θ j) ?_
  exact congrFun hLS j

/-- **The Born-branch data are the masked spectra of the physical induced sources:** view `j` of
the multi-view data is `multiAngleMeasBilin` applied to the physical total fields. -/
theorem multiAngle_forwardMap_eq (k : ℝ) (θ : ι → R3) (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {η : SupportedL2 X hX}
    (hG : ‖(multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).G‖ * ‖η‖ < 1)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η)) :
    (multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).forwardMap η =
      multiAngleMeasBilin (fun _ => k) θ hX Y hY η
        (fun j => totalField k hX hR hXsub η (θ j)) := by
  have h : (multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).totalField η =
      fun j => totalField k hX hR hXsub η (θ j) :=
    funext (multiAngle_totalField_eq_totalField k θ hX Y hY hR hXsub hG hunit)
  rw [forwardMap, h]
  rfl

end BornData

/-! ### Section 4: The physical capstone -/

/-- **PHYSICAL DIFFRACTION TOMOGRAPHY IN 3D (uniqueness, CGO limit formula, Born branch).** Not a
closed-form reconstruction from measured data (clauses 3-4 use `t_η`, which is built from `η`).
Bounded passive media, plane-wave
far-field data at one wavenumber `k > 0`. The only standing hypotheses are `k > 0` and a bounded
measurable support `X`; clause 5 (the stable Born branch) carries its own visibility and
smallness premises. See the module docstring for what remains assumed. -/
theorem physical_diffraction_tomography_3D {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L) :
    -- 1. Forward problem: unique total field, which solves the Helmholtz equation
    (∀ η : SupportedL2 X hX, IsPassiveL2 η → ∀ θ : R3, ‖θ‖ = 1 →
      (∃! u : LInfR3 X, u = incidentPlaneWave k θ X + helmholtzVolumeBilin k hX hR hXsub η u) ∧
      totalField k hX hR hXsub η θ = incidentPlaneWave k θ X +
        helmholtzVolumeBilin k hX hR hXsub η (totalField k hX hR hXsub η θ) ∧
      ∀ φ : 𝓢(R3, ℂ),
        ∫ x : R3, totalWavefield3D k θ η (totalField k hX hR hXsub η θ) x *
          (Δ φ x + (k : ℂ) ^ 2 * (1 + X.indicator (η : L2R 3) x) * φ x) = 0) ∧
    -- 2. Uniqueness: plane-wave far fields at one k determine a passive contrast
    (∀ η₁ η₂ : LInfR3 X, IsPassive η₁ → IsPassive η₂ →
      SamePlaneWaveData k hX hR hXsub η₁ η₂ → η₁ = η₂) ∧
    -- 3. Plane-wave data determine the CGO scattering transform
    (∀ η₁ η₂ : LInfR3 X, IsPassive η₁ → IsPassive η₂ →
      SamePlaneWaveData k hX hR hXsub η₁ η₂ → ∀ (ξ : R3) (s : ℝ),
        cgoScatteringTransform hX hR hXsub k η₁ ξ s hRL =
          cgoScatteringTransform hX hR hXsub k η₂ ξ s hRL) ∧
    -- 4. Fourier limit of the (η-built) CGO transform, with explicit rate
    (∀ (η : LInfR3 X) (ξ : R3),
      Tendsto (fun s : ℝ => ((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransform hX hR hXsub k η ξ s hRL)
        atTop (𝓝 (𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ))) ∧
      ∀ s : ℝ, 0 < s → L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s →
        ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransform hX hR hXsub k η ξ s hRL -
            𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
          L ^ 4 * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖)) ∧
    -- 5. Stable Born branch on a visible model class
    (∀ {ι : Type} [Fintype ι] (θ : ι → R3) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
      {V : Submodule ℂ (L2R 3)} (hV : V ≤ SupportedL2 X hX) [CompleteSpace V] {c ρ : ℝ}
      (hc : 0 < c) (hvis : VisibleOn Y hY V c), 0 < ρ → ρ < 1 →
      ∀ (η : SupportedL2 X hX), IsPassiveL2 η → ∀ (hmem : (η : L2R 3) ∈ V),
        maxWavenumber (fun _ : ι => k) ^ 2 * Real.sqrt (R / (2 * Real.pi)) *
            ‖η‖ <
          (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * c⁻¹) →
        (multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).forwardMap
            η =
          multiAngleMeasBilin (fun _ => k) θ hX Y hY η
            (fun j => totalField k hX hR hXsub η (θ j)) ∧
        (visibleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub hV).invBornSum
            (visibleLeftInverse Y hY V hc hvis)
            ((multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).forwardMap
              η) = ⟨_, hmem⟩ ∧
        ∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
          ∀ (δ : ℝ) (ϕ_δ : ι → L2R 3), 0 < δ → δ < δ₀ →
            ‖ϕ_δ - (multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).forwardMap
              η‖ ≤ δ →
            ‖invBornPartialSum (visibleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub hV)
                (visibleLeftInverse Y hY V hc hvis) ϕ_δ
                (max 1 (optimalTruncOrder ρ δ)) - ⟨_, hmem⟩‖ ≤ C_opt * δ) := by
  have hunit : ∀ η : SupportedL2 X hX, IsPassiveL2 η →
      IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η) := fun η hp =>
    ForwardFieldExistencePassiveL23DND.isUnit_one_sub_helmholtzVolumeBilin_of_passive hX hk hR
      hXsub η hp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro η hp θ hθ
    refine ⟨?_, totalField_eq_add_of_isUnit k hX hR hXsub _ (hunit η hp) θ,
      totalField_distributional_pde_of_isUnit k hθ hX hR hXsub _ (hunit η hp)⟩
    refine ⟨totalField k hX hR hXsub η θ,
      totalField_eq_add_of_isUnit k hX hR hXsub _ (hunit η hp) θ, fun u hu => ?_⟩
    exact eq_totalField_of_isUnit k hX hR hXsub _ (hunit η hp) θ hu
  · intro η₁ η₂ hp₁ hp₂ hdata
    exact planeWave_farField_uniqueness_of_passive hk hX hR hXsub η₁ η₂ hp₁ hp₂ hdata
  · intro η₁ η₂ hp₁ hp₂ hdata ξ s
    exact (planeWave_farField_determines_cgo_data_of_passive hk hX hR hXsub η₁ η₂ hp₁ hp₂
      hdata).1 ξ s hRL
  · intro η ξ
    refine ⟨tendsto_cgoScatteringTransform_eq_fourier hX hR hXsub hk.ne' η ξ hRL,
      fun s hs hbig => norm_cgoScatteringTransform_sub_fourier_le hX hR hXsub hk.ne' η ξ hs hRL
        hbig⟩
  · intro ι _ θ Y hY V hV _ c ρ hc hvis hρ0 hρ1 η hp hmem hsmall
    set ηV : V := ⟨_, hmem⟩ with hηV
    have hincl : modelInclusion hV ηV = η := Subtype.ext rfl
    have hsmallV : maxWavenumber (fun _ : ι => k) ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖ηV‖ <
        (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * c⁻¹) := hsmall
    have hr : 0 ≤ Real.sqrt (Fintype.card ι : ℝ) * c⁻¹ := by positivity
    have hpos := sharpDataRadius_pos hr
    have hle := sharpDataRadius_le_one hr
    have hq1 : ρ / 4 * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * c⁻¹) ≤ ρ / 4 :=
      mul_le_of_le_one_right (by positivity) hle
    have hq2 : ρ / 4 * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * c⁻¹) ≤
        1 / 2 * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * c⁻¹) :=
      mul_le_mul_of_nonneg_right (by linarith) hpos.le
    have hhalf : maxWavenumber (fun _ : ι => k) ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖ηV‖ <
        sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * c⁻¹) / 2 := by linarith
    have hlt1 : maxWavenumber (fun _ : ι => k) ^ 2 * Real.sqrt (R / (2 * Real.pi)) *
        ‖η‖ < 1 := by linarith
    have hG : ‖(multiAngleHelmholtz3DSystem (fun _ => k) θ hX Y hY hR hXsub).G‖ * ‖η‖ < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (norm_multiAngleVolumeBilin_le (fun _ => k) hX hR hXsub) (norm_nonneg _)) hlt1
    have hrec := (multiAngle_helmholtz3D_closedForm_of_visibleOn (fun _ => k) θ hX Y hY hR hXsub
      hV hc hvis hhalf).tsum_eq
    have hrate := multiAngle_helmholtz3D_noisy_optimal_rate_of_visibleOn (fun _ => k) θ hX Y hY
      hR hXsub hV hc hvis hρ0 hρ1 hsmallV
    rw [hincl] at hrec hrate
    exact ⟨multiAngle_forwardMap_eq k θ hX Y hY hR hXsub hG (hunit η hp), hrec, hrate⟩

end MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
