/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ForwardFieldExistencePassiveL23DND
public import MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND
public import MathlibExt.Analysis.Scattering.AdaptiveMultiFreqDiscrepancyContinuationND
public import MathlibExt.Analysis.Scattering.DampedSommerfeldRadiation3DND
public import MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND
public import MathlibExt.Analysis.Scattering.FiniteDimGalerkinMultiFreqContinuationND
public import MathlibExt.Analysis.Scattering.HomotopyContinuationBeyondBornPathND
public import MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND
public import MathlibExt.Analysis.Scattering.MultiAngleDampedHelmholtzZeroHypND
public import MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND
public import MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND
public import MathlibExt.Analysis.Scattering.ScatteringMatrixUnitarity3DND
public import MathlibExt.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND
public import MathlibExt.Analysis.Scattering.SpatialArrayMultiFrequencyContinuationND

/-!
# Rewiring the Downstream Non-Resonance Hypotheses to Link 1

Link 1 of the diffraction-tomography closure map, in its `L²` form
(`ForwardFieldExistencePassiveL23DND.isUnit_one_sub_helmholtzVolumeBilin_of_passive`), proves
`IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η)` for every `k > 0` and every contrast
`η ∈ SupportedL2 X hX` with `0 ≤ Im η` a.e. on `X` (no boundedness).

The `Scattering` files on main carry this non-resonance as a hypothesis (`hunit`, `hunit0`,
`hunit_star`, or the `IsUnit` half of `hgood`). This file leaves every original theorem unchanged
and adds, for each one whose hypothesis is a real-wavenumber outgoing Helmholtz operator at a fixed
contrast, a corollary `<name>_of_passive` (or `<name>_of_link1`, when the hypothesis is discharged
  with
no new hypothesis at all) in which that hypothesis is replaced by passivity of the contrast.

## Bridges

* `isUnit_one_sub_helmholtzVolumeBilin_of_nonneg`: as link 1, but for every `k ≥ 0` (at `k = 0`
  the operator is zero).
* `isUnit_one_sub_multiAngleVolumeBilin_of_passive`: the multi-view operator
  (`multiAngleHelmholtz3DSystem`, `helmholtz3DFreqScaledSystem`) for wavenumbers `k_j ≥ 0`.
* `isUnit_one_sub_dampedAbsorptionHelmholtz3DSystem_zero_G_of_passive`: the undamped
  (`γ = 0`) member of the limiting-absorption family.
* `ae_eq_lInfToSupportedL2ND`, `ae_passive_lInfToSupportedL2ND`: an `L^∞(X)` contrast embedded
  into `SupportedL2` is passive iff it is passive on `X`;
  `ae_passive_I_smul` : `η = i σ` with `σ ≥ 0` real is passive. So the hypotheses that sit on
  `lInfToSupportedL2ND hX hR hXsub (Complex.I • σ)` are discharged with NO new hypothesis.

## Honest scope

Contrasts must be passive (any `L²` contrast, no bound), and wavenumbers positive (or `≥ 0`),
exactly as in link 1. Hypotheses on abstract `LippmannSchwingerSystem`s, on damped
  (complex-wavenumber)
systems, and the left-invertibility halves of `hgood` are untouched; see the PR body for the
per-file table.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Complex Filter Topology Set Metric
open scoped ENNReal

open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND
open MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND

namespace MathlibExt.Analysis.Scattering.PassiveNonResonanceRewiring3DND

section Bridges

/-- Link 1 extended to `k ≥ 0`: at `k = 0` the volume operator is zero. -/
theorem isUnit_one_sub_helmholtzVolumeBilin_of_nonneg {k : ℝ} (hk : 0 ≤ k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (η : SupportedL2 X hX)
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im) :
    IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η) := by
  rcases hk.lt_or_eq with hk | rfl
  · exact ForwardFieldExistencePassiveL23DND.isUnit_one_sub_helmholtzVolumeBilin_of_passive hX hk
      hR hXsub η hpas
  · have h0 : ∀ u : LInfR3 X, helmholtzVolumeBilin 0 hX hR hXsub η u = 0 := fun u => by
      apply Lp.ext
      rw [helmholtzVolumeBilin_apply]
      filter_upwards [helmholtzVolumeOp_coeFn 0 hX hR hXsub η u,
        Lp.coeFn_zero ℂ ∞ ((volume : Measure R3).restrict X)] with x h1 h2
      rw [h1, h2, helmholtzVolumeRaw, Pi.zero_apply]
      rw [zero_pow two_ne_zero, Complex.ofReal_zero, zero_mul]
    have hid : ∀ u : LInfR3 X, (1 - helmholtzVolumeBilin 0 hX hR hXsub η) u = u := fun u => by
      change u - helmholtzVolumeBilin 0 hX hR hXsub η u = u
      rw [h0 u, sub_zero]
    refine ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨fun u v huv => ?_, fun w => ⟨w, hid w⟩⟩
    rwa [hid, hid] at huv

/-- The multi-view volume operator `(u_j)_j ↦ (V_{k_j}(η) u_j)_j` is non-resonant for every
family of wavenumbers `k_j ≥ 0` and every passive contrast. -/
theorem isUnit_one_sub_multiAngleVolumeBilin_of_passive {ι : Type*} [Fintype ι]
    {k : ι → ℝ} (hk : ∀ j, 0 ≤ k j) {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im) :
    IsUnit (1 - multiAngleVolumeBilin k hX hR hXsub η) := by
  have hj : ∀ j, Function.Bijective
      ⇑(1 - helmholtzVolumeBilin (k j) hX hR hXsub η : LInfR3 X →L[ℂ] LInfR3 X) := fun j =>
    ContinuousLinearMap.isUnit_iff_bijective.mp
      (isUnit_one_sub_helmholtzVolumeBilin_of_nonneg (hk j) hX hR hXsub η hpas)
  have happ : ∀ (u : ι → LInfR3 X) (j : ι), (1 - multiAngleVolumeBilin k hX hR hXsub η) u j =
      (1 - helmholtzVolumeBilin (k j) hX hR hXsub η) (u j) := fun u j => by
    simp [multiAngleVolumeBilin_apply]
  refine ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨fun u v huv => ?_, fun w => ?_⟩
  · funext j
    exact (hj j).1 (by rw [← happ, ← happ, huv])
  · choose u hu using fun j => (hj j).2 (w j)
    exact ⟨u, funext fun j => by rw [happ, hu]⟩

/-- The multi-view outgoing Helmholtz system, `k_j ≥ 0`. -/
theorem isUnit_one_sub_multiAngleHelmholtz3DSystem_G_of_passive {ι : Type*}
    [Fintype ι] {k : ι → ℝ} (hk : ∀ j, 0 ≤ k j) (θ : ι → R3) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im) :
    IsUnit (1 - (multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub).G η) :=
  isUnit_one_sub_multiAngleVolumeBilin_of_passive hk hX hR hXsub η hpas

/-- The frequency-scaled multi-view system at every `ω ≥ 0`, `k_j ≥ 0`. -/
theorem isUnit_one_sub_helmholtz3DFreqScaledSystem_G_of_passive {ι : Type*}
    [Fintype ι] {k : ι → ℝ} (hk : ∀ j, 0 ≤ k j) (θ : ι → R3) {X : Set R3}
    (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {ω : ℝ} (hω : 0 ≤ ω) (η : SupportedL2 X hX)
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im) :
    IsUnit (1 - (helmholtz3DFreqScaledSystem k θ hX Y hY hR hXsub ω).G η) :=
  isUnit_one_sub_multiAngleVolumeBilin_of_passive
    (fun j => mul_nonneg hω (hk j)) hX hR hXsub η hpas

/-- The undamped (`γ = 0`) member of the limiting-absorption family, `k ≥ 0`. -/
theorem isUnit_one_sub_dampedAbsorptionHelmholtz3DSystem_zero_G_of_passive
    {ι : Type*} [Fintype ι] {k : ℝ} (hk : 0 ≤ k) (θ : R3) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im) :
    IsUnit (1 - (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0).G η) := by
  change IsUnit (1 - dampedAbsorptionVolumeBilin3D k hX hR hXsub 0 k η)
  rw [dampedAbsorptionVolumeBilin3D_zero_eq_helmholtz]
  exact isUnit_one_sub_helmholtzVolumeBilin_of_nonneg hk hX hR hXsub η hpas

/-- An `L^∞(X)` contrast embedded into `SupportedL2` agrees with itself a.e. on `X`. -/
theorem ae_eq_lInfToSupportedL2ND {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) :
    ((lInfToSupportedL2ND hX hR hXsub η : SupportedL2 X hX) : L2R 3) =ᵐ[(volume : Measure
      R3).restrict X]
      (η : R3 → ℂ) := by
  have h := ae_restrict_of_ae (s := X) (contrastExtL2ND_coeFn hX hR hXsub η)
  filter_upwards [h, ae_restrict_mem hX] with x hx hxX
  rw [lInfToSupportedL2ND_coe, hx, contrastExtND, Set.indicator_of_mem hxX]

/-- An embedded `L^∞(X)` contrast is passive iff it is passive on `X`. -/
theorem ae_passive_lInfToSupportedL2ND {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {η : LInfR3 X}
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : R3 → ℂ) y).im) :
    ∀ᵐ y ∂((volume : Measure R3).restrict X),
      0 ≤ (((lInfToSupportedL2ND hX hR hXsub η : SupportedL2 X hX) : L2R 3) y).im := by
  filter_upwards [ae_eq_lInfToSupportedL2ND hX hR hXsub η, hpas] with y h1 h2
  rw [h1]; exact h2

/-- `i σ` with `σ` real and nonnegative is passive. -/
theorem ae_passive_I_smul {X : Set R3} {σ : LInfR3 X}
    (hσ_nn : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ (σ x).re ∧ (σ x).im = 0) :
    ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (((Complex.I • σ : LInfR3 X) : R3 → ℂ) y).im := by
  filter_upwards [Lp.coeFn_smul Complex.I σ, hσ_nn] with y h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im]
  simpa using h2.1

/-- Link 1 on an embedded `L^∞(X)` contrast: only passivity is needed. -/
theorem isUnit_one_sub_helmholtzVolumeBilin_lInf_of_passive {k : ℝ} (hk : 0 ≤ k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    {η : LInfR3 X} (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : R3 → ℂ) y).im) :
    IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2ND hX hR hXsub η)) :=
  isUnit_one_sub_helmholtzVolumeBilin_of_nonneg hk hX hR hXsub _
    (ae_passive_lInfToSupportedL2ND hX hR hXsub hpas)

end Bridges

section OpticalTheoremAndReciprocity3DND

open MeasureTheory Complex Filter Topology Set FourierTransform Metric _root_.InnerProductSpace
open scoped ENNReal NNReal ComplexConjugate Pointwise RealInnerProductSpace
open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND
open MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND
open MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND
open MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND
open MathlibExt.Analysis.Scattering.DampedSommerfeldRadiation3DND
open MathlibExt.Analysis.Scattering.ZeroHypTwoPhaseUndampedWitness3D
open MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND

/-- `farFieldAmplitude3D_reciprocity` (from `OpticalTheoremAndReciprocity3DND`) with `hunit`
discharged by link 1 (passive contrast). -/
theorem farFieldAmplitude3D_reciprocity_of_passive
    (k : ℝ) (hk : 0 ≤ k) (θ ω : R3) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im) :
    let R_op := Ring.inverse (1 - helmholtzVolumeBilin k hX hR hXsub η)
    farFieldAmplitude3D k η (R_op (incidentPlaneWave k θ X)) ω =
      farFieldAmplitude3D k η (R_op (incidentPlaneWave k (-ω) X)) (-θ) :=
  OpticalTheoremAndReciprocity3DND.farFieldAmplitude3D_reciprocity (k := k) (θ := θ) (ω := ω)
    (X := X) (hX := hX) (R := R) (hR := hR) (hXsub := hXsub) (η := η) (hunit :=
    isUnit_one_sub_helmholtzVolumeBilin_of_nonneg hk hX hR hXsub η hpas)

/-- `generalized_optical_theorem_3D` (from `OpticalTheoremAndReciprocity3DND`) with `hunit`
discharged by link 1 (passive contrast). -/
theorem generalized_optical_theorem_3D_of_passive {k : ℝ} (hk : 0 < k) (θ : R3) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX} (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im)
    {u : LInfR3 X}
    (hu : u - helmholtzVolumeBilin k hX hR hXsub η u = incidentPlaneWave k θ X) :
    (farFieldAmplitude3D k η u θ).im =
      k ^ 2 / (4 * Real.pi) * (∫ y in X, ((η : L2R 3) y).im * ‖u y‖ ^ 2) +
        k / (4 * Real.pi) *
          (∫ ω : Metric.sphere (0 : R3) 1, ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2
            ∂((volume : Measure R3).toSphere)) :=
  OpticalTheoremAndReciprocity3DND.generalized_optical_theorem_3D (k := k) (hk := hk) (θ := θ)
    (X := X) (hX := hX) (R := R) (hR := hR) (hXsub := hXsub) (η := η) (u := u) (hu := hu) (hunit :=
    ForwardFieldExistencePassiveL23DND.isUnit_one_sub_helmholtzVolumeBilin_of_passive hX hk hR
    hXsub η hpas)

/-- `optical_theorem_lossless_3D` (from `OpticalTheoremAndReciprocity3DND`) with `hunit` discharged
by link 1 (passive contrast). -/
theorem optical_theorem_lossless_3D_of_passive {k : ℝ} (hk : 0 < k) (θ : R3) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX}
    (hreal : ∀ᵐ y ∂((volume : Measure R3).restrict X), ((η : L2R 3) y).im = 0)
    {u : LInfR3 X}
    (hu : u - helmholtzVolumeBilin k hX hR hXsub η u = incidentPlaneWave k θ X) :
    (farFieldAmplitude3D k η u θ).im =
      k / (4 * Real.pi) *
        (∫ ω : Metric.sphere (0 : R3) 1, ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2
          ∂((volume : Measure R3).toSphere)) :=
  OpticalTheoremAndReciprocity3DND.optical_theorem_lossless_3D (k := k) (hk := hk) (θ := θ)
    (X := X) (hX := hX) (R := R) (hR := hR) (hXsub := hXsub) (η := η) (hreal := hreal) (u := u)
    (hu := hu) (hunit :=
    ForwardFieldExistencePassiveL23DND.isUnit_one_sub_helmholtzVolumeBilin_of_passive hX hk hR
    hXsub η (hreal.mono fun _ h => h.ge))

/-- `forward_extinction_controls_total_scattering_3D` (from `OpticalTheoremAndReciprocity3DND`)
with `hunit` discharged by link 1 (passive contrast). -/
theorem forward_extinction_controls_total_scattering_3D_of_passive
    {k : ℝ} (hk : 0 < k) (θ : R3) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX}
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im)
    {u : LInfR3 X}
    (hu : u - helmholtzVolumeBilin k hX hR hXsub η u = incidentPlaneWave k θ X) :
    0 ≤ (farFieldAmplitude3D k η u θ).im ∧
      k / (4 * Real.pi) *
          (∫ ω : Metric.sphere (0 : R3) 1, ‖farFieldAmplitude3D k η u (ω : R3)‖ ^ 2
            ∂((volume : Measure R3).toSphere)) ≤
        (farFieldAmplitude3D k η u θ).im ∧
      ((farFieldAmplitude3D k η u θ).im = 0 →
        ∀ ω : R3, ‖ω‖ = 1 → farFieldAmplitude3D k η u ω = 0) :=
  OpticalTheoremAndReciprocity3DND.forward_extinction_controls_total_scattering_3D (k := k)
    (hk := hk) (θ := θ) (X := X) (hX := hX) (R := R) (hR := hR) (hXsub := hXsub) (η := η)
    (hpassive := hpassive) (u := u) (hu := hu) (hunit :=
    ForwardFieldExistencePassiveL23DND.isUnit_one_sub_helmholtzVolumeBilin_of_passive hX hk hR
    hXsub η hpassive)

/-- `no_invisible_absorbing_scatterer_3D` (from `OpticalTheoremAndReciprocity3DND`) with `hunit`
discharged by link 1 (passive contrast). -/
theorem no_invisible_absorbing_scatterer_3D_of_passive {k : ℝ} (hk : 0 < k) (θ : R3) {X : Set R3}
    (hX : MeasurableSet X) (hXpos : (volume : Measure R3) X ≠ 0) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η : SupportedL2 X hX}
    (habsorb : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 < ((η : L2R 3) y).im)
    {u : LInfR3 X}
    (hu : u - helmholtzVolumeBilin k hX hR hXsub η u = incidentPlaneWave k θ X) :
    0 < (farFieldAmplitude3D k η u θ).im ∧ farFieldAmplitude3D k η u θ ≠ 0 :=
  OpticalTheoremAndReciprocity3DND.no_invisible_absorbing_scatterer_3D (k := k) (hk := hk) (θ := θ)
    (X := X) (hX := hX) (hXpos := hXpos) (R := R) (hR := hR) (hXsub := hXsub) (η := η)
    (habsorb := habsorb) (u := u) (hu := hu) (hunit :=
    ForwardFieldExistencePassiveL23DND.isUnit_one_sub_helmholtzVolumeBilin_of_passive hX hk hR
    hXsub η (habsorb.mono fun _ h => h.le))

/-- `no_invisible_passive_absorbing_scatterer_of_ne_zero_3D` (from
`OpticalTheoremAndReciprocity3DND`) with `hunit` discharged by link 1 (passive contrast). -/
theorem no_invisible_passive_absorbing_scatterer_of_ne_zero_3D_of_passive
    {k : ℝ} (hk : 0 < k) (θ : R3)
    {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η : SupportedL2 X hX} (hη_ne : η ≠ 0)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im)
    (him_zero_imp : ∀ᵐ y ∂((volume : Measure R3).restrict X),
      ((η : L2R 3) y).im = 0 → (η : L2R 3) y = 0)
    {u : LInfR3 X}
    (hu : u - helmholtzVolumeBilin k hX hR hXsub η u = incidentPlaneWave k θ X) :
    0 < (farFieldAmplitude3D k η u θ).im ∧ farFieldAmplitude3D k η u θ ≠ 0 :=
  OpticalTheoremAndReciprocity3DND.no_invisible_passive_absorbing_scatterer_of_ne_zero_3D (k := k)
    (hk := hk) (θ := θ) (X := X) (hX := hX) (R := R) (hR := hR) (hXsub := hXsub) (η := η)
    (hη_ne := hη_ne) (hpassive := hpassive) (him_zero_imp := him_zero_imp) (u := u) (hu := hu)
    (hunit := ForwardFieldExistencePassiveL23DND.isUnit_one_sub_helmholtzVolumeBilin_of_passive hX
    hk hR hXsub η hpassive)

end OpticalTheoremAndReciprocity3DND

section ScatteringMatrixUnitarity3DND

open scoped RealInnerProductSpace FourierTransform ComplexConjugate ENNReal NNReal Topology
open MeasureTheory Filter Metric Set ContinuousLinearMap
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND
open MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND
open MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND
open MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND
open MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND
open MathlibExt.Analysis.Scattering.ScatteringMatrixUnitarity3DND

/-- `generalized_optical_relation_3D` (from `ScatteringMatrixUnitarity3DND`) with `hunit`
discharged by link 1 (passive contrast). -/
theorem generalized_optical_relation_3D_of_passive {k : ℝ} (hk : 0 < k) (θ₁ θ₂ : R3) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX} (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im)
    {u₁ u₂ : LInfR3 X}
    (hu₁ : u₁ - helmholtzVolumeBilin k hX hR hXsub η u₁ = incidentPlaneWave k θ₁ X)
    (hu₂ : u₂ - helmholtzVolumeBilin k hX hR hXsub η u₂ = incidentPlaneWave k θ₂ X) :
    farFieldAmplitude3D k η u₁ θ₂ - starRingEnd ℂ (farFieldAmplitude3D k η u₂ θ₁) =
      Complex.I * ((k ^ 2 / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ y in X, (((η : L2R 3) y).im : ℂ) * starRingEnd ℂ (u₂ y) * u₁ y) +
        Complex.I * ((k / (2 * Real.pi) : ℝ) : ℂ) *
          (∫ ω : Metric.sphere (0 : R3) 1,
            starRingEnd ℂ (farFieldAmplitude3D k η u₂ (ω : R3)) *
              farFieldAmplitude3D k η u₁ (ω : R3)
            ∂((volume : Measure R3).toSphere)) :=
  ScatteringMatrixUnitarity3DND.generalized_optical_relation_3D (k := k) (hk := hk) (θ₁ := θ₁)
    (θ₂ := θ₂) (X := X) (hX := hX) (R := R) (hR := hR) (hXsub := hXsub) (η := η) (u₁ := u₁)
    (u₂ := u₂) (hu₁ := hu₁) (hu₂ := hu₂) (hunit :=
    ForwardFieldExistencePassiveL23DND.isUnit_one_sub_helmholtzVolumeBilin_of_passive hX hk hR
    hXsub η hpas)

/-- `generalized_optical_relation_lossless_3D` (from `ScatteringMatrixUnitarity3DND`) with `hunit`
discharged by link 1 (passive contrast). -/
theorem generalized_optical_relation_lossless_3D_of_passive
    {k : ℝ} (hk : 0 < k) (θ₁ θ₂ : R3) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX}
    (hreal : ∀ᵐ y ∂((volume : Measure R3).restrict X), ((η : L2R 3) y).im = 0)
    {u₁ u₂ : LInfR3 X}
    (hu₁ : u₁ - helmholtzVolumeBilin k hX hR hXsub η u₁ = incidentPlaneWave k θ₁ X)
    (hu₂ : u₂ - helmholtzVolumeBilin k hX hR hXsub η u₂ = incidentPlaneWave k θ₂ X) :
    farFieldAmplitude3D k η u₁ θ₂ - starRingEnd ℂ (farFieldAmplitude3D k η u₂ θ₁) =
      Complex.I * ((k / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ ω : Metric.sphere (0 : R3) 1,
          starRingEnd ℂ (farFieldAmplitude3D k η u₂ (ω : R3)) *
            farFieldAmplitude3D k η u₁ (ω : R3)
          ∂((volume : Measure R3).toSphere)) :=
  ScatteringMatrixUnitarity3DND.generalized_optical_relation_lossless_3D (k := k) (hk := hk)
    (θ₁ := θ₁) (θ₂ := θ₂) (X := X) (hX := hX) (R := R) (hR := hR) (hXsub := hXsub) (η := η)
    (hreal := hreal) (u₁ := u₁) (u₂ := u₂) (hu₁ := hu₁) (hu₂ := hu₂) (hunit :=
    ForwardFieldExistencePassiveL23DND.isUnit_one_sub_helmholtzVolumeBilin_of_passive hX hk hR
    hXsub η (hreal.mono fun _ h => h.ge))

/-- `planeWaveTotalField3D_lippmannSchwinger` (from `ScatteringMatrixUnitarity3DND`) with `hunit`
discharged by link 1 (passive contrast). -/
theorem planeWaveTotalField3D_lippmannSchwinger_of_passive
    (k : ℝ) (hk : 0 ≤ k) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX} (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im)
    (θ : R3) :
    planeWaveTotalField3D k hX hR hXsub η θ -
      helmholtzVolumeBilin k hX hR hXsub η (planeWaveTotalField3D k hX hR hXsub η θ) =
      incidentPlaneWave k θ X :=
  ScatteringMatrixUnitarity3DND.planeWaveTotalField3D_lippmannSchwinger (k := k) (X := X)
    (hX := hX) (R := R) (hR := hR) (hXsub := hXsub) (η := η) (θ := θ) (hunit :=
    isUnit_one_sub_helmholtzVolumeBilin_of_nonneg hk hX hR hXsub η hpas)

/-- `herglotzWavefield3D_lippmannSchwinger` (from `ScatteringMatrixUnitarity3DND`) with `hunit`
discharged by link 1 (passive contrast). -/
theorem herglotzWavefield3D_lippmannSchwinger_of_passive
    (k : ℝ) (hk : 0 ≤ k) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX} (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im)
    (g : L2S2) :
    herglotzWavefield3D k hX hR hXsub η g -
        helmholtzVolumeBilin k hX hR hXsub η (herglotzWavefield3D k hX hR hXsub η g) =
      ∫ θ : S2, g θ • incidentPlaneWave k (θ : R3) X ∂σS2 :=
  ScatteringMatrixUnitarity3DND.herglotzWavefield3D_lippmannSchwinger (k := k) (X := X) (hX := hX)
    (R := R) (hR := hR) (hXsub := hXsub) (η := η) (g := g) (hunit :=
    isUnit_one_sub_helmholtzVolumeBilin_of_nonneg hk hX hR hXsub η hpas)

/-- `scatteringMatrix3D_herglotz_energy_identity` (from `ScatteringMatrixUnitarity3DND`) with
`hunit` discharged by link 1 (passive contrast). -/
theorem scatteringMatrix3D_herglotz_energy_identity_of_passive {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX} (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im)
    (g h : L2S2) :
    let S := scatteringMatrix3D k hX hR hXsub η
    let Hg := herglotzWavefield3D k hX hR hXsub η g
    let Hh := herglotzWavefield3D k hX hR hXsub η h
    inner ℂ (S g) (S h) =
      inner ℂ g h -
        ((k ^ 3 / (4 * Real.pi ^ 2) : ℝ) : ℂ) *
          (∫ y in X, (((η : L2R 3) y).im : ℂ) * starRingEnd ℂ (Hg y) * Hh y) :=
  ScatteringMatrixUnitarity3DND.scatteringMatrix3D_herglotz_energy_identity (k := k) (hk := hk)
    (X := X) (hX := hX) (R := R) (hR := hR) (hXsub := hXsub) (η := η) (g := g) (h := h) (hunit :=
    ForwardFieldExistencePassiveL23DND.isUnit_one_sub_helmholtzVolumeBilin_of_passive hX hk hR
    hXsub η hpas)

/-- `scatteringMatrix3D_norm_sq_eq` (from `ScatteringMatrixUnitarity3DND`) with `hunit` discharged
by link 1 (passive contrast). -/
theorem scatteringMatrix3D_norm_sq_eq_of_passive {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX} (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im)
    (g : L2S2) :
    let S := scatteringMatrix3D k hX hR hXsub η
    let Hg := herglotzWavefield3D k hX hR hXsub η g
    ‖S g‖ ^ 2 = ‖g‖ ^ 2 -
      k ^ 3 / (4 * Real.pi ^ 2) * (∫ y in X, ((η : L2R 3) y).im * ‖Hg y‖ ^ 2) :=
  ScatteringMatrixUnitarity3DND.scatteringMatrix3D_norm_sq_eq (k := k) (hk := hk) (X := X)
    (hX := hX) (R := R) (hR := hR) (hXsub := hXsub) (η := η) (g := g) (hunit :=
    ForwardFieldExistencePassiveL23DND.isUnit_one_sub_helmholtzVolumeBilin_of_passive hX hk hR
    hXsub η hpas)

/-- `farFieldOp3D_adjoint_eq_reciprocity` (from `ScatteringMatrixUnitarity3DND`) with `hunit`
discharged by link 1 (passive contrast). -/
theorem farFieldOp3D_adjoint_eq_reciprocity_of_passive
    (k : ℝ) (hk : 0 ≤ k) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX} (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im)
    (h : L2S2) :
    let F := farFieldOp3D k hX hR hXsub η
    (ContinuousLinearMap.adjoint F) h =
      reciprocityInvolutionS2 (F (reciprocityInvolutionS2 h)) :=
  ScatteringMatrixUnitarity3DND.farFieldOp3D_adjoint_eq_reciprocity (k := k) (X := X) (hX := hX)
    (R := R) (hR := hR) (hXsub := hXsub) (η := η) (h := h) (hunit :=
    isUnit_one_sub_helmholtzVolumeBilin_of_nonneg hk hX hR hXsub η hpas)

/-- `scatteringMatrix3D_adjoint_eq_reciprocity` (from `ScatteringMatrixUnitarity3DND`) with `hunit`
discharged by link 1 (passive contrast). -/
theorem scatteringMatrix3D_adjoint_eq_reciprocity_of_passive
    (k : ℝ) (hk : 0 ≤ k) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX} (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im)
    (h : L2S2) :
    let S := scatteringMatrix3D k hX hR hXsub η
    (ContinuousLinearMap.adjoint S) h =
      reciprocityInvolutionS2 (S (reciprocityInvolutionS2 h)) :=
  ScatteringMatrixUnitarity3DND.scatteringMatrix3D_adjoint_eq_reciprocity (k := k) (X := X)
    (hX := hX) (R := R) (hR := hR) (hXsub := hXsub) (η := η) (h := h) (hunit :=
    isUnit_one_sub_helmholtzVolumeBilin_of_nonneg hk hX hR hXsub η hpas)

/-- `scatteringMatrix3D_contractive_of_passive` (from `ScatteringMatrixUnitarity3DND`) with `hunit`
discharged by link 1 (passive contrast). -/
theorem scatteringMatrix3D_contractive_of_passive_of_passive {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX}
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im) :
    let S := scatteringMatrix3D k hX hR hXsub η
    (∀ g : L2S2, ‖S g‖ ≤ ‖g‖) ∧ ‖S‖ ≤ 1 ∧
      (∀ h : L2S2, ‖(ContinuousLinearMap.adjoint S) h‖ ≤ ‖h‖) ∧
      ‖ContinuousLinearMap.adjoint S‖ ≤ 1 :=
  ScatteringMatrixUnitarity3DND.scatteringMatrix3D_contractive_of_passive (k := k) (hk := hk)
    (X := X) (hX := hX) (R := R) (hR := hR) (hXsub := hXsub) (η := η) (hpassive := hpassive) (hunit
    := ForwardFieldExistencePassiveL23DND.isUnit_one_sub_helmholtzVolumeBilin_of_passive hX hk hR
    hXsub η hpassive)

/-- `scatteringMatrix3D_mem_unitary_of_lossless` (from `ScatteringMatrixUnitarity3DND`) with
`hunit` discharged by link 1 (passive contrast). -/
theorem scatteringMatrix3D_mem_unitary_of_lossless_of_passive {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX}
    (hreal : ∀ᵐ y ∂((volume : Measure R3).restrict X), ((η : L2R 3) y).im = 0) :
    let S := scatteringMatrix3D k hX hR hXsub η
    star S * S = 1 ∧ S * star S = 1 ∧ S ∈ unitary (L2S2 →L[ℂ] L2S2) :=
  ScatteringMatrixUnitarity3DND.scatteringMatrix3D_mem_unitary_of_lossless (k := k) (hk := hk)
    (X := X) (hX := hX) (R := R) (hR := hR) (hXsub := hXsub) (η := η) (hreal := hreal) (hunit :=
    ForwardFieldExistencePassiveL23DND.isUnit_one_sub_helmholtzVolumeBilin_of_passive hX hk hR
    hXsub η (hreal.mono fun _ h => h.ge))

/-- `farFieldOp3D_isStarNormal_of_lossless` (from `ScatteringMatrixUnitarity3DND`) with `hunit`
discharged by link 1 (passive contrast). -/
theorem farFieldOp3D_isStarNormal_of_lossless_of_passive {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX}
    (hreal : ∀ᵐ y ∂((volume : Measure R3).restrict X), ((η : L2R 3) y).im = 0) :
    IsStarNormal (farFieldOp3D k hX hR hXsub η) :=
  ScatteringMatrixUnitarity3DND.farFieldOp3D_isStarNormal_of_lossless (k := k) (hk := hk) (X := X)
    (hX := hX) (R := R) (hR := hR) (hXsub := hXsub) (η := η) (hreal := hreal) (hunit :=
    ForwardFieldExistencePassiveL23DND.isUnit_one_sub_helmholtzVolumeBilin_of_passive hX hk hR
    hXsub η (hreal.mono fun _ h => h.ge))

/-- `scatteringMatrix3D_and_farFieldOp3D_eigenvalue_circle_of_lossless` (from
`ScatteringMatrixUnitarity3DND`) with `hunit` discharged by link 1 (passive contrast). -/
theorem scatteringMatrix3D_and_farFieldOp3D_eigenvalue_circle_of_lossless_of_passive
    {k : ℝ} (hk : 0 < k)
    {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX}
    (hreal : ∀ᵐ y ∂((volume : Measure R3).restrict X), ((η : L2R 3) y).im = 0) :
    let S := scatteringMatrix3D k hX hR hXsub η
    let F := farFieldOp3D k hX hR hXsub η
    (∀ (lam : ℂ) (g : L2S2), g ≠ 0 → S g = lam • g → ‖lam‖ = 1) ∧
      (∀ (μ : ℂ) (g : L2S2), g ≠ 0 → F g = μ • g →
        ‖μ - (((2 * Real.pi / k : ℝ) : ℂ) * Complex.I)‖ = 2 * Real.pi / k ∧ 0 ≤ μ.im) :=
  ScatteringMatrixUnitarity3DND.scatteringMatrix3D_and_farFieldOp3D_eigenvalue_circle_of_lossless
    (k := k) (hk := hk) (X := X) (hX := hX) (R := R) (hR := hR) (hXsub := hXsub) (η := η)
    (hreal := hreal) (hunit :=
    ForwardFieldExistencePassiveL23DND.isUnit_one_sub_helmholtzVolumeBilin_of_passive hX hk hR
    hXsub η (hreal.mono fun _ h => h.ge))

end ScatteringMatrixUnitarity3DND

section DampedSommerfeldRadiation3DND

open MeasureTheory Complex Filter Topology Set FourierTransform Metric _root_.InnerProductSpace
open scoped ENNReal NNReal ComplexConjugate Pointwise RealInnerProductSpace SchwartzMap
open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.FullyDiscreteStage2SensorArrayND
open MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND
open MathlibExt.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND
open MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND
open MathlibExt.Analysis.Scattering.SpatialArrayDampedHelmholtzZeroHypND
open MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND
open MathlibExt.Analysis.Scattering.MultiAngleDampedHelmholtzZeroHypND
open MathlibExt.Analysis.Scattering.DampedSommerfeldRadiation3DND

/-- `tendsto_limiting_absorption_exterior_3D` (from `DampedSommerfeldRadiation3DND`) with `hunit`
discharged by link 1 (passive contrast). -/
theorem tendsto_limiting_absorption_exterior_3D_of_passive {ι : Type*} [Fintype ι]
    (k : ℝ) (hk : 0 ≤ k) (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η_star : SupportedL2 X hX}
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η_star : L2R 3) y).im) :
    let S := dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub
    (∀ {x : R3}, R < ‖x‖ →
      Tendsto (fun γ : ℝ => dampedHelmholtzVolumeRaw k γ k η_star
          (resolventTotalField (S γ) η_star) x)
        (𝓝[≥] 0) (𝓝 (helmholtzVolumeRaw k η_star (resolventTotalField (S 0) η_star) x))) ∧
    (∀ {ω_dir : R3}, ‖ω_dir‖ = 1 → ∀ {r : ℝ}, 2 * R < r →
      Tendsto (fun γ : ℝ =>
          deriv (fun t : ℝ => dampedHelmholtzVolumeRaw k γ k η_star
            (resolventTotalField (S γ) η_star) (t • ω_dir)) r)
        (𝓝[≥] 0)
        (𝓝 (deriv (fun t : ℝ => helmholtzVolumeRaw k η_star
          (resolventTotalField (S 0) η_star) (t • ω_dir)) r))) :=
  DampedSommerfeldRadiation3DND.tendsto_limiting_absorption_exterior_3D (ι := ι) (k := k) (θ := θ)
    (X := X) (hX := hX) (Y := Y) (hY := hY) (R := R) (hR := hR) (hXsub := hXsub) (η_star := η_star)
    (hunit := isUnit_one_sub_dampedAbsorptionHelmholtz3DSystem_zero_G_of_passive hk θ hX Y hY hR
    hXsub η_star hpas)

/-- `tendsto_multiAngle_limiting_absorption_exterior_3D` (from `DampedSommerfeldRadiation3DND`)
with `hunit` discharged by link 1 (passive contrast). -/
theorem tendsto_multiAngle_limiting_absorption_exterior_3D_of_passive {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (hk : ∀ j, 0 ≤ k_v j) (θ_v : ι → R3) (hθ : ∀ v, ‖θ_v v‖ = 1)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η_star : SupportedL2 X hX}
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η_star : L2R 3) y).im) :
    let S := fun γ : ι → ℝ => multiAngleDampedAbsorptionSystem3D k_v θ_v γ k_v hX Y hY hR hXsub
    let S₀ := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
    let P_pos : Set (ι → ℝ) := {γ | ∀ j, 0 ≤ γ j}
    ∀ v : ι,
      (∀ {x : R3}, R < ‖x‖ →
        Tendsto (fun γ : ι → ℝ =>
            dampedHelmholtzVolumeRaw (k_v v) (γ v) (k_v v) η_star
              (resolventTotalField (S γ) η_star v) x)
          (𝓝[P_pos] 0)
          (𝓝 (helmholtzVolumeRaw (k_v v) η_star (resolventTotalField S₀ η_star v) x))) ∧
      (∀ {ω_dir : R3}, ‖ω_dir‖ = 1 → ∀ {r : ℝ}, 2 * R < r →
        Tendsto (fun γ : ι → ℝ =>
            deriv (fun t : ℝ =>
              dampedHelmholtzVolumeRaw (k_v v) (γ v) (k_v v) η_star
                (resolventTotalField (S γ) η_star v) (t • ω_dir)) r)
          (𝓝[P_pos] 0)
          (𝓝 (deriv (fun t : ℝ =>
            helmholtzVolumeRaw (k_v v) η_star (resolventTotalField S₀ η_star v) (t • ω_dir)) r))) :=
  DampedSommerfeldRadiation3DND.tendsto_multiAngle_limiting_absorption_exterior_3D (ι := ι)
    (k_v := k_v) (θ_v := θ_v) (hθ := hθ) (X := X) (hX := hX) (Y := Y) (hY := hY) (R := R)
    (hR := hR) (hXsub := hXsub) (η_star := η_star) (hunit :=
    isUnit_one_sub_multiAngleHelmholtz3DSystem_G_of_passive hk θ_v hX Y hY hR hXsub η_star hpas)

/-- `multiAngle_absorbing_dampingAnnealing_fullPhysical` (from `DampedSommerfeldRadiation3DND`)
with `hunit0` discharged by link 1 (passive contrast). -/
theorem multiAngle_absorbing_dampingAnnealing_fullPhysical_of_link1 {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (hk : ∀ v, 0 < k_v v) (θ_v : ι → R3) (hθ : ∀ v, ‖θ_v v‖ = 1)
    (γ_max : ι → ℝ) (hγ_max : ∀ v, 0 < γ_max v) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R L : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L)
    (v₀ : ι) (hT₀ : ‖spatialProj X hX * spectralProj (Y v₀) (hY v₀)‖ < 1)
    (σ : LInfR3 X)
    (hσ_nn : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ (σ x).re ∧ (σ x).im = 0)
    (hnonvan :
      let η_star := lInfToSupportedL2ND hX hR hXsub (Complex.I • σ)
      let S_A := multiAngleDampingAnnealingSystem3D k_v θ_v hX Y hY hR hXsub γ_max
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ c₀ : ℝ, 0 < c₀ ∧
        ∀ᵐ x ∂((volume : Measure R3).restrict X),
          c₀ ≤ ‖resolventTotalField (S_A t) η_star v₀ x‖) :
    let η_abs := Complex.I • σ
    let η_star := lInfToSupportedL2ND hX hR hXsub η_abs
    let S_A := multiAngleDampingAnnealingSystem3D k_v θ_v hX Y hY hR hXsub γ_max
    let S := fun γ : ι → ℝ => multiAngleDampedAbsorptionSystem3D k_v θ_v γ k_v hX Y hY hR hXsub
    let S₀ := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
    let P_pos : Set (ι → ℝ) := {γ | ∀ j, 0 ≤ γ j}
    let hL : 0 < L := by linarith only [hR, hRL]
    (∀ t ∈ Set.Ico (0 : ℝ) 1,
      IsUnit (1 - (S_A t).G η_star) ∧
      MultiAngleDampedHelmholtz3DFullPhysicalCert k_v θ_v (fun v => (1 - t) * γ_max v) k_v
        hX Y hY hR hXsub η_star) ∧
    Helmholtz3DBeyondBornPhysicalWavefieldCert k_v θ_v hX Y hY hR hXsub η_star ∧
    (∀ v : ι,
      (∀ {x : R3}, R < ‖x‖ →
        Tendsto (fun γ : ι → ℝ =>
            dampedHelmholtzVolumeRaw (k_v v) (γ v) (k_v v) η_star
              (resolventTotalField (S γ) η_star v) x)
          (𝓝[P_pos] 0)
          (𝓝 (helmholtzVolumeRaw (k_v v) η_star (resolventTotalField S₀ η_star v) x))) ∧
      (∀ {ω_dir : R3}, ‖ω_dir‖ = 1 → ∀ {r : ℝ}, 2 * R < r →
        Tendsto (fun γ : ι → ℝ =>
            deriv (fun t : ℝ =>
              dampedHelmholtzVolumeRaw (k_v v) (γ v) (k_v v) η_star
                (resolventTotalField (S γ) η_star v) (t • ω_dir)) r)
          (𝓝[P_pos] 0)
          (𝓝 (deriv (fun t : ℝ =>
            helmholtzVolumeRaw (k_v v) η_star (resolventTotalField S₀ η_star v) (t • ω_dir)) r)))) ∧
    MultiAngleDampingAnnealingSpatialArrayCert3D k_v θ_v hX Y hY hR hXsub hL γ_max η_abs :=
  DampedSommerfeldRadiation3DND.multiAngle_absorbing_dampingAnnealing_fullPhysical (ι := ι)
    (k_v := k_v) (hk := hk) (θ_v := θ_v) (hθ := hθ) (γ_max := γ_max) (hγ_max := hγ_max) (X := X)
    (hX := hX) (Y := Y) (hY := hY) (R := R) (L := L) (hR := hR) (hXsub := hXsub) (hRL := hRL)
    (v₀ := v₀) (hT₀ := hT₀) (σ := σ) (hσ_nn := hσ_nn) (hnonvan := hnonvan) (hunit0 :=
    isUnit_one_sub_multiAngleHelmholtz3DSystem_G_of_passive (fun v => (hk v).le) θ_v hX Y hY hR
    hXsub _ (ae_passive_lInfToSupportedL2ND hX hR hXsub (ae_passive_I_smul hσ_nn)))

end DampedSommerfeldRadiation3DND

section SpatialArrayBeyondBornDBIMTomographyND

open MeasureTheory Set Filter Topology FourierTransform Metric _root_.InnerProductSpace Laplacian
open scoped ENNReal NNReal ComplexConjugate Pointwise RealInnerProductSpace SchwartzMap
open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND
open MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND
open MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND
open MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND
open MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND
open MathlibExt.Analysis.Scattering.ConstructiveLimitedApertureChebyshevDFTReconND
open MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND
open MathlibExt.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND
open MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND
open MathlibExt.Analysis.Scattering.FullyDiscreteLimitedApertureAdaptiveReconND
open MathlibExt.Analysis.Scattering.Helmholtz3DFullyDiscreteAdaptiveRecon
open MathlibExt.Analysis.Scattering.AdaptiveStage2DiscrepancyStoppingND
open MathlibExt.Analysis.Scattering.FullyDiscreteStage2SensorArrayND
open MathlibExt.Analysis.Scattering.SpatialSensorArrayDFTTomographyND
open MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND
open MathlibExt.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND

/-- `helmholtz3DBeyondBornPhysicalWavefieldCert_of_isUnit` (from
`SpatialArrayBeyondBornDBIMTomographyND`) with `hunit` discharged by link 1 (passive contrast). -/
theorem helmholtz3DBeyondBornPhysicalWavefieldCert_of_isUnit_of_passive {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (hk : ∀ j, 0 ≤ k_v j) (θ_v : ι → R3) (hθ : ∀ j, ‖θ_v j‖ = 1)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η_star : SupportedL2 X hX}
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η_star : L2R 3) y).im) :
    Helmholtz3DBeyondBornPhysicalWavefieldCert k_v θ_v hX Y hY hR hXsub η_star :=
  SpatialArrayBeyondBornDBIMTomographyND.helmholtz3DBeyondBornPhysicalWavefieldCert_of_isUnit
    (ι := ι) (k_v := k_v) (θ_v := θ_v) (hθ := hθ) (X := X) (hX := hX) (Y := Y) (hY := hY) (R := R)
    (hR := hR) (hXsub := hXsub) (η_star := η_star) (hunit :=
    isUnit_one_sub_multiAngleHelmholtz3DSystem_G_of_passive hk θ_v hX Y hY hR hXsub η_star hpas)

/-- `helmholtz3D_spatialArray_beyondBorn_tripleAdaptive_recon` (from
`SpatialArrayBeyondBornDBIMTomographyND`) with `hunit_star` discharged by link 1 (passive
contrast). -/
theorem helmholtz3D_spatialArray_beyondBorn_tripleAdaptive_recon_of_passive {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (hk : ∀ j, 0 ≤ k_v j) (θ_v : ι → R3) (hθ : ∀ j, ‖θ_v j‖ = 1)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {φ₁ φ₂ θ₁ θ₂ M_η : ℝ} (hφ : φ₁ < φ₂) (hθp : θ₁ < θ₂) (hM_η : 0 ≤ M_η)
    (η : LInfR3 X) (hη : ‖η‖ ≤ M_η)
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : R3 → ℂ) y).im)
    (K_star : (ι → L2R 3) →L[ℂ] SupportedL2 X hX)
    (hleft_star : ∀ x : SupportedL2 X hX,
      K_star (distortedBornDeriv (multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub)
        (lInfToSupportedL2ND hX hR hXsub η) x) = x)
    {κ_star : ℝ} (hK_le : ‖K_star‖ ≤ κ_star) (hκ_pos : 0 < κ_star) :
    Helmholtz3DBeyondBornPhysicalWavefieldCert k_v θ_v hX Y hY hR hXsub
        (lInfToSupportedL2ND hX hR hXsub η) ∧
      ∃ (r_lock R_db M_db : ℝ), 0 < r_lock ∧ 0 < R_db ∧ 0 ≤ M_db ∧ r_lock ≤ R_db / 2 ∧
        ∀ {α S_H : ℝ}, 0 < α → 0 ≤ S_H →
          0 < patchAdaptiveTwoStageWarmStartThresholdND 3 X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂
            (2 * r_lock) ∧
          Helmholtz3DSpatialArrayBeyondBornGuarantee k_v θ_v hX Y hY hR hXsub hk₀ hRL
            (by linarith only [hR, hRL]) hφ hθp hM_η η K_star κ_star r_lock R_db M_db α S_H :=
  SpatialArrayBeyondBornDBIMTomographyND.helmholtz3D_spatialArray_beyondBorn_tripleAdaptive_recon
    (ι := ι) (k_v := k_v) (θ_v := θ_v) (hθ := hθ) (X := X) (hX := hX) (Y := Y) (hY := hY) (R := R)
    (hR := hR) (hXsub := hXsub) (k₀ := k₀) (hk₀ := hk₀) (L := L) (hRL := hRL) (φ₁ := φ₁) (φ₂ := φ₂)
    (θ₁ := θ₁) (θ₂ := θ₂) (M_η := M_η) (hφ := hφ) (hθp := hθp) (hM_η := hM_η) (η := η) (hη := hη)
    (K_star := K_star) (hleft_star := hleft_star) (κ_star := κ_star) (hK_le := hK_le)
    (hκ_pos := hκ_pos) (hunit_star := isUnit_one_sub_multiAngleHelmholtz3DSystem_G_of_passive hk
    θ_v hX Y hY hR hXsub _ (ae_passive_lInfToSupportedL2ND hX hR hXsub hpas))

end SpatialArrayBeyondBornDBIMTomographyND

section LimitingAbsorptionHelmholtz3DND

open MeasureTheory Complex Filter Topology Set FourierTransform Metric Laplacian
open scoped ENNReal NNReal ComplexConjugate Pointwise RealInnerProductSpace SchwartzMap
open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND
open MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND
open MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND
open MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND
open MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND
open MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND
open MathlibExt.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND
open MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND
open MathlibExt.Analysis.Scattering.AdaptiveStage2DiscrepancyStoppingND
open MathlibExt.Analysis.Scattering.FullyDiscreteStage2SensorArrayND
open MathlibExt.Analysis.Scattering.SpatialSensorArrayDFTTomographyND
open MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND
open MathlibExt.Analysis.Scattering.HomotopyContinuationBeyondBornPathND
open MathlibExt.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND
open MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND
open MathlibExt.Analysis.Scattering.SpatialArrayMultiFrequencyContinuationND
open MathlibExt.Analysis.Scattering.FiniteDimGalerkinMultiFreqContinuationND
open MathlibExt.Analysis.Scattering.AdaptiveMultiFreqDiscrepancyContinuationND
open MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND
open MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND
open MathlibExt.Analysis.Scattering.SpatialArrayDampedHelmholtzZeroHypND
open MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND

/-- `helmholtz3DBeyondBornPhysicalWavefieldCert_of_dampedAbsorption_zero` (from
`LimitingAbsorptionHelmholtz3DND`) with `hunit` discharged by link 1 (passive contrast). -/
theorem helmholtz3DBeyondBornPhysicalWavefieldCert_of_dampedAbsorption_zero_of_passive {ι : Type*}
    [Fintype ι] (k : ℝ) (hk : 0 ≤ k) {θ : R3} (hθ : ‖θ‖ = 1) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η_star : SupportedL2 X hX}
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η_star : L2R 3) y).im) :
    let S_m := multiAngleHelmholtz3DSystem (fun _ : ι => k) (fun _ : ι => θ) hX Y hY hR hXsub
    IsUnit (1 - S_m.G η_star) ∧
      (∀ j : ι, resolventTotalField S_m η_star j =
        resolventTotalField (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0) η_star) ∧
      Helmholtz3DBeyondBornPhysicalWavefieldCert (fun _ : ι => k) (fun _ : ι => θ)
        hX Y hY hR hXsub η_star :=
  helmholtz3DBeyondBornPhysicalWavefieldCert_of_dampedAbsorption_zero (ι := ι) (k := k) (θ := θ)
    (hθ := hθ) (X := X) (hX := hX) (Y := Y) (hY := hY) (R := R) (hR := hR) (hXsub := hXsub)
    (η_star := η_star) (hunit := isUnit_one_sub_dampedAbsorptionHelmholtz3DSystem_zero_G_of_passive
    hk θ hX Y hY hR hXsub η_star hpas)

/-- `exists_distortedBorn_leftInv_undampedHelmholtz3D_of_nonvanishing` (from
`LimitingAbsorptionHelmholtz3DND`) with `hunit` discharged by link 1 (passive contrast). -/
theorem exists_distortedBorn_leftInv_undampedHelmholtz3D_of_nonvanishing_of_passive
    {ι : Type*} [Fintype ι]
    (k : ℝ) (hk : 0 ≤ k) (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    (η_star : SupportedL2 X hX)
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η_star : L2R 3) y).im)
    {c0 : ℝ} (hc0_pos : 0 < c0)
    (hu_pos : ∀ᵐ x ∂((volume : Measure R3).restrict X),
      c0 ≤ ‖resolventTotalField
        (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0) η_star x‖) :
    let S₀ := dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0
    ∃ K_multi : (ι → L2R 3) →L[ℂ] SupportedL2 X hX,
      ∀ x : SupportedL2 X hX, K_multi (distortedBornDeriv S₀ η_star x) = x :=
  LimitingAbsorptionHelmholtz3DND.exists_distortedBorn_leftInv_undampedHelmholtz3D_of_nonvanishing
    (ι := ι) (k := k) (θ := θ) (X := X) (hX := hX) (Y := Y) (hY := hY) (R := R) (hR := hR)
    (hXsub := hXsub) (hT := hT) (η_star := η_star) (c0 := c0) (hc0_pos := hc0_pos)
    (hu_pos := hu_pos) (hunit := isUnit_one_sub_dampedAbsorptionHelmholtz3DSystem_zero_G_of_passive
    hk θ hX Y hY hR hXsub η_star hpas)

/-- `limiting_absorption_beyondBorn_wavefield_and_forwardMap` (from
`LimitingAbsorptionHelmholtz3DND`) with `hunit` discharged by link 1 (passive contrast). -/
theorem limiting_absorption_beyondBorn_wavefield_and_forwardMap_of_passive {ι : Type*} [Fintype ι]
    (k : ℝ) (hk : 0 ≤ k) (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η_star : SupportedL2 X hX}
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η_star : L2R 3) y).im)
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hsmall :
      ‖lsResolvent (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0) η_star‖ *
        (k ^ 2 * Real.sqrt (R ^ 3 / (12 * Real.pi)) * γ * ‖η_star‖) ≤ 1 / 2) :
    let S := dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub
    let R₀ := lsResolvent (S 0) η_star
    let C_L := k ^ 2 * Real.sqrt (R ^ 3 / (12 * Real.pi))
    IsUnit (1 - (S γ).G η_star) ∧
      ‖lsResolvent (S γ) η_star‖ ≤ 2 * ‖R₀‖ ∧
      ‖lsResolvent (S γ) η_star - R₀‖ ≤ 2 * ‖R₀‖ ^ 2 * C_L * ‖η_star‖ * γ ∧
      ‖resolventTotalField (S γ) η_star - resolventTotalField (S 0) η_star‖ ≤
        2 * ‖R₀‖ ^ 2 * C_L * ‖η_star‖ * γ ∧
      ‖resolventForwardMap (S γ) η_star - resolventForwardMap (S 0) η_star‖ ≤
        2 * ‖R₀‖ ^ 2 * C_L * ‖η_star‖ ^ 2 * γ :=
  LimitingAbsorptionHelmholtz3DND.limiting_absorption_beyondBorn_wavefield_and_forwardMap (ι := ι)
    (k := k) (θ := θ) (X := X) (hX := hX) (Y := Y) (hY := hY) (R := R) (hR := hR) (hXsub := hXsub)
    (η_star := η_star) (γ := γ) (hγ := hγ) (hsmall := hsmall) (hunit :=
    isUnit_one_sub_dampedAbsorptionHelmholtz3DSystem_zero_G_of_passive hk θ hX Y hY hR hXsub η_star
    hpas)

/-- `tendsto_limiting_absorption_beyondBorn_3D` (from `LimitingAbsorptionHelmholtz3DND`) with
`hunit` discharged by link 1 (passive contrast). -/
theorem tendsto_limiting_absorption_beyondBorn_3D_of_passive {ι : Type*} [Fintype ι]
    (k : ℝ) (hk : 0 ≤ k) (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η_star : SupportedL2 X hX}
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η_star : L2R 3) y).im) :
    let S := dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub
    ∃ γ₀ : ℝ, 0 < γ₀ ∧
      (∀ γ ∈ Set.Icc (0 : ℝ) γ₀, IsUnit (1 - (S γ).G η_star)) ∧
      Tendsto (fun γ : ℝ => resolventTotalField (S γ) η_star) (𝓝[≥] 0)
        (𝓝 (resolventTotalField (S 0) η_star)) ∧
      Tendsto (fun γ : ℝ => resolventForwardMap (S γ) η_star) (𝓝[≥] 0)
        (𝓝 (resolventForwardMap (S 0) η_star)) :=
  LimitingAbsorptionHelmholtz3DND.tendsto_limiting_absorption_beyondBorn_3D (ι := ι) (k := k)
    (θ := θ) (X := X) (hX := hX) (Y := Y) (hY := hY) (R := R) (hR := hR) (hXsub := hXsub)
    (η_star := η_star) (hunit := isUnit_one_sub_dampedAbsorptionHelmholtz3DSystem_zero_G_of_passive
    hk θ hX Y hY hR hXsub η_star hpas)

/-- `limiting_absorption_beyondBorn_dbim_tube_transfer` (from `LimitingAbsorptionHelmholtz3DND`)
with `hunit` discharged by link 1 (passive contrast). -/
theorem limiting_absorption_beyondBorn_dbim_tube_transfer_of_passive {ι : Type*} [Fintype ι]
    (k : ℝ) (hk : 0 ≤ k) (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η_star : SupportedL2 X hX)
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η_star : L2R 3) y).im)
    (K_star : (ι → L2R 3) →L[ℂ] SupportedL2 X hX)
    (hleft : ∀ x : SupportedL2 X hX,
      K_star (distortedBornDeriv
        (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0) η_star x) = x)
    {κ_star : ℝ} (hK_le : ‖K_star‖ ≤ κ_star) :
    let S := dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub
    let C_Φ := 2 * ‖lsResolvent (S 0) η_star‖ ^ 2 *
      (k ^ 2 * Real.sqrt (R ^ 3 / (12 * Real.pi))) * ‖η_star‖ ^ 2
    ∃ (γ₀ r_t R_t : ℝ), 0 < γ₀ ∧ 0 < r_t ∧ 0 < R_t ∧ 4 * r_t ≤ R_t ∧
      ∀ (γ : ℝ) (η_bg : SupportedL2 X hX),
        γ ∈ Set.Icc (0 : ℝ) γ₀ → ‖η_bg - η_star‖ ≤ r_t →
        let K_bg := clmLeftInvPerturb K_star
          (distortedBornDeriv (S 0) η_star) (distortedBornDeriv (S γ) η_bg)
        IsUnit (1 - (S γ).G η_bg) ∧
          (∀ x : SupportedL2 X hX, K_bg (distortedBornDeriv (S γ) η_bg x) = x) ∧
          ‖K_bg‖ ≤ 2 * κ_star ∧
          (∀ η_target : SupportedL2 X hX, ‖η_target - η_bg‖ ≤ R_t / 2 →
            (∀ n : ℕ,
              ‖dbimIter (S γ) η_bg K_bg (resolventForwardMap (S γ) η_target) η_bg n - η_target‖ ≤
                ‖η_target - η_bg‖ * (1 / 2 : ℝ) ^ (2 ^ n - 1)) ∧
            Tendsto (dbimIter (S γ) η_bg K_bg (resolventForwardMap (S γ) η_target) η_bg)
              atTop (𝓝 η_target)) ∧
          (∀ (ϕ_δ : ι → L2R 3) (δ : ℝ),
            0 ≤ δ → 8 * κ_star * (δ + C_Φ * γ) ≤ R_t / 2 →
            ‖ϕ_δ - resolventForwardMap (S 0) η_star‖ ≤ δ →
            ∀ n : ℕ,
              ‖dbimIter (S γ) η_bg K_bg ϕ_δ η_bg n - η_star‖ ≤
                (1 / 2 : ℝ) ^ n * ‖η_star - η_bg‖ + 8 * κ_star * (δ + C_Φ * γ)) :=
  LimitingAbsorptionHelmholtz3DND.limiting_absorption_beyondBorn_dbim_tube_transfer (ι := ι)
    (k := k) (θ := θ) (X := X) (hX := hX) (Y := Y) (hY := hY) (R := R) (hR := hR) (hXsub := hXsub)
    (η_star := η_star) (K_star := K_star) (hleft := hleft) (κ_star := κ_star) (hK_le := hK_le)
    (hunit := isUnit_one_sub_dampedAbsorptionHelmholtz3DSystem_zero_G_of_passive hk θ hX Y hY hR
    hXsub η_star hpas)

/-- `tendsto_limiting_absorption_farFieldAmplitude3D` (from `LimitingAbsorptionHelmholtz3DND`) with
`hunit` discharged by link 1 (passive contrast). -/
theorem tendsto_limiting_absorption_farFieldAmplitude3D_of_passive {ι : Type*} [Fintype ι]
    (k : ℝ) (hk : 0 ≤ k) (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η_star : SupportedL2 X hX}
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η_star : L2R 3) y).im)
    {ω_dir : R3} (hω : ‖ω_dir‖ = 1) :
    let S := dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub
    Tendsto (fun γ : ℝ =>
        dampedFarFieldAmplitude3D k γ k η_star (resolventTotalField (S γ) η_star) ω_dir)
      (𝓝[≥] 0)
      (𝓝 (farFieldAmplitude3D k η_star (resolventTotalField (S 0) η_star) ω_dir)) :=
  LimitingAbsorptionHelmholtz3DND.tendsto_limiting_absorption_farFieldAmplitude3D (ι := ι) (k := k)
    (θ := θ) (X := X) (hX := hX) (Y := Y) (hY := hY) (R := R) (hR := hR) (hXsub := hXsub)
    (η_star := η_star) (ω_dir := ω_dir) (hω := hω) (hunit :=
    isUnit_one_sub_dampedAbsorptionHelmholtz3DSystem_zero_G_of_passive hk θ hX Y hY hR hXsub η_star
    hpas)

/-- `absorbing_dampingAnnealing_to_undamped_helmholtz3D` (from `LimitingAbsorptionHelmholtz3DND`)
with `hunit0` discharged by link 1 (passive contrast). -/
theorem absorbing_dampingAnnealing_to_undamped_helmholtz3D_of_link1 {ι : Type*} [Fintype ι]
    {k γ_max R L : ℝ} (hk : 0 < k) {θ : R3} (hθ : ‖θ‖ = 1) (hγ_max : 0 < γ_max)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    (σ : LInfR3 X)
    (hσ_nn : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ (σ x).re ∧ (σ x).im = 0)
    (hnonvan :
      let η_star := lInfToSupportedL2ND hX hR hXsub (Complex.I • σ)
      let S_A := dampingAnnealingSystem3D k θ hX Y hY hR hXsub γ_max
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ c₀ : ℝ, 0 < c₀ ∧
        ∀ᵐ x ∂((volume : Measure R3).restrict X),
          c₀ ≤ ‖resolventTotalField (S_A t) η_star x‖) :
    let η_abs := Complex.I • σ
    let η_star := lInfToSupportedL2ND hX hR hXsub η_abs
    let S := dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub
    let S_A := dampingAnnealingSystem3D k θ hX Y hY hR hXsub γ_max
    (∀ t ∈ Set.Ico (0 : ℝ) 1,
      let γ_t := (1 - t) * γ_max
      let u_t := resolventTotalField (S_A t) η_star
      IsUnit (1 - (S_A t).G η_star) ∧
      (∀ φ : 𝓢(R3, ℂ),
        ∫ x : R3, dampedHelmholtzVolumeRaw k γ_t k η_star u_t x *
            (Δ φ x + ((k : ℂ) + Complex.I * (γ_t : ℂ)) ^ 2 * φ x) =
          -((k ^ 2 : ℝ) : ℂ) * ∫ y in X, ((η_star : L2R 3) y * u_t y) * φ y) ∧
      (∀ {ω_dir : R3}, ‖ω_dir‖ = 1 →
        Tendsto (fun r : ℝ =>
            (r : ℂ) * Complex.exp (dampedHelmholtzAlpha k γ_t * (r : ℂ)) *
              dampedHelmholtzVolumeRaw k γ_t k η_star u_t (r • ω_dir))
          atTop (𝓝 (dampedFarFieldAmplitude3D k γ_t k η_star u_t ω_dir)))) ∧
    Helmholtz3DBeyondBornPhysicalWavefieldCert (fun _ : ι => k) (fun _ : ι => θ)
      hX Y hY hR hXsub η_star ∧
    Tendsto (fun γ : ℝ => resolventTotalField (S γ) η_star) (𝓝[≥] 0)
      (𝓝 (resolventTotalField (S 0) η_star)) ∧
    Tendsto (fun γ : ℝ => resolventForwardMap (S γ) η_star) (𝓝[≥] 0)
      (𝓝 (resolventForwardMap (S 0) η_star)) ∧
    (∀ {ω_dir : R3}, ‖ω_dir‖ = 1 →
      Tendsto (fun γ : ℝ =>
          dampedFarFieldAmplitude3D k γ k η_star (resolventTotalField (S γ) η_star) ω_dir)
        (𝓝[≥] 0)
        (𝓝 (farFieldAmplitude3D k η_star (resolventTotalField (S 0) η_star) ω_dir))) ∧
    DampingAnnealingSpatialArrayOracleFreeCert3D k θ hX Y hY hR hXsub
      (by linarith only [hR, hRL] : 0 < L) γ_max η_abs :=
  LimitingAbsorptionHelmholtz3DND.absorbing_dampingAnnealing_to_undamped_helmholtz3D (ι := ι)
    (k := k) (γ_max := γ_max) (R := R) (L := L) (hk := hk) (θ := θ) (hθ := hθ) (hγ_max := hγ_max)
    (X := X) (hX := hX) (Y := Y) (hY := hY) (hR := hR) (hXsub := hXsub) (hRL := hRL) (hT := hT)
    (σ := σ) (hσ_nn := hσ_nn) (hnonvan := hnonvan) (hunit0 :=
    isUnit_one_sub_dampedAbsorptionHelmholtz3DSystem_zero_G_of_passive hk.le θ hX Y hY hR hXsub _
    (ae_passive_lInfToSupportedL2ND hX hR hXsub (ae_passive_I_smul hσ_nn)))

end LimitingAbsorptionHelmholtz3DND

section MultiAngleDampedHelmholtzZeroHypND

open MeasureTheory Complex Filter Topology Set FourierTransform Metric Laplacian
open scoped ENNReal NNReal ComplexConjugate Pointwise RealInnerProductSpace SchwartzMap
open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND
open MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND
open MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND
open MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND
open MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND
open MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND
open MathlibExt.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND
open MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND
open MathlibExt.Analysis.Scattering.AdaptiveStage2DiscrepancyStoppingND
open MathlibExt.Analysis.Scattering.FullyDiscreteStage2SensorArrayND
open MathlibExt.Analysis.Scattering.SpatialSensorArrayDFTTomographyND
open MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND
open MathlibExt.Analysis.Scattering.HomotopyContinuationBeyondBornPathND
open MathlibExt.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND
open MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND
open MathlibExt.Analysis.Scattering.SpatialArrayMultiFrequencyContinuationND
open MathlibExt.Analysis.Scattering.FiniteDimGalerkinMultiFreqContinuationND
open MathlibExt.Analysis.Scattering.AdaptiveMultiFreqDiscrepancyContinuationND
open MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND
open MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND
open MathlibExt.Analysis.Scattering.SpatialArrayDampedHelmholtzZeroHypND
open MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND
open MathlibExt.Analysis.Scattering.MultiAngleDampedHelmholtzZeroHypND

/-- `multiAngle_limiting_absorption_beyondBorn_3D` (from `MultiAngleDampedHelmholtzZeroHypND`) with
`hunit` discharged by link 1 (passive contrast). -/
theorem multiAngle_limiting_absorption_beyondBorn_3D_of_passive {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (hk : ∀ j, 0 ≤ k_v j) (θ_v : ι → R3) (hθ : ∀ v, ‖θ_v v‖ = 1)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η_star : SupportedL2 X hX}
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η_star : L2R 3) y).im) :
    let S := fun γ : ι → ℝ => multiAngleDampedAbsorptionSystem3D k_v θ_v γ k_v hX Y hY hR hXsub
    let S₀ := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
    let R₀ := lsResolvent S₀ η_star
    let C_L := maxWavenumber k_v ^ 2 * Real.sqrt (R ^ 3 / (12 * Real.pi))
    let P_pos : Set (ι → ℝ) := {γ | ∀ v, 0 ≤ γ v}
    Helmholtz3DBeyondBornPhysicalWavefieldCert k_v θ_v hX Y hY hR hXsub η_star ∧
    ∃ γ₀ : ℝ, 0 < γ₀ ∧
      (∀ γ : ι → ℝ, ‖γ‖ ≤ γ₀ →
        IsUnit (1 - (S γ).G η_star) ∧
        ‖lsResolvent (S γ) η_star‖ ≤ 2 * ‖R₀‖ ∧
        ‖resolventTotalField (S γ) η_star - resolventTotalField S₀ η_star‖ ≤
          2 * ‖R₀‖ ^ 2 * C_L * ‖η_star‖ * ‖γ‖ ∧
        ‖resolventForwardMap (S γ) η_star - resolventForwardMap S₀ η_star‖ ≤
          2 * ‖R₀‖ ^ 2 * C_L * ‖η_star‖ ^ 2 * ‖γ‖) ∧
      Tendsto (fun γ : ι → ℝ => resolventTotalField (S γ) η_star) (𝓝[P_pos] 0)
        (𝓝 (resolventTotalField S₀ η_star)) ∧
      Tendsto (fun γ : ι → ℝ => resolventForwardMap (S γ) η_star) (𝓝[P_pos] 0)
        (𝓝 (resolventForwardMap S₀ η_star)) ∧
      (∀ (v : ι) {ω_dir : R3}, ‖ω_dir‖ = 1 →
        Tendsto (fun γ : ι → ℝ =>
            dampedFarFieldAmplitude3D (k_v v) (γ v) (k_v v) η_star
              (resolventTotalField (S γ) η_star v) ω_dir)
          (𝓝[P_pos] 0)
          (𝓝 (farFieldAmplitude3D (k_v v) η_star (resolventTotalField S₀ η_star v) ω_dir))) :=
  MultiAngleDampedHelmholtzZeroHypND.multiAngle_limiting_absorption_beyondBorn_3D (ι := ι)
    (k_v := k_v) (θ_v := θ_v) (hθ := hθ) (X := X) (hX := hX) (Y := Y) (hY := hY) (R := R)
    (hR := hR) (hXsub := hXsub) (η_star := η_star) (hunit :=
    isUnit_one_sub_multiAngleHelmholtz3DSystem_G_of_passive hk θ_v hX Y hY hR hXsub η_star hpas)

/-- `multiAngle_absorbing_dampingAnnealing_to_undamped_helmholtz3D` (from
`MultiAngleDampedHelmholtzZeroHypND`) with `hunit0` discharged by link 1 (passive contrast). -/
theorem multiAngle_absorbing_dampingAnnealing_to_undamped_helmholtz3D_of_link1
    {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (hk : ∀ v, 0 < k_v v) (θ_v : ι → R3) (hθ : ∀ v, ‖θ_v v‖ = 1)
    (γ_max : ι → ℝ) (hγ_max : ∀ v, 0 < γ_max v)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R L : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L)
    (v₀ : ι) (hT₀ : ‖spatialProj X hX * spectralProj (Y v₀) (hY v₀)‖ < 1)
    (σ : LInfR3 X)
    (hσ_nn : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ (σ x).re ∧ (σ x).im = 0)
    (hnonvan :
      let η_star := lInfToSupportedL2ND hX hR hXsub (Complex.I • σ)
      let S_A := multiAngleDampingAnnealingSystem3D k_v θ_v hX Y hY hR hXsub γ_max
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ c₀ : ℝ, 0 < c₀ ∧
        ∀ᵐ x ∂((volume : Measure R3).restrict X),
          c₀ ≤ ‖resolventTotalField (S_A t) η_star v₀ x‖) :
    let η_abs := Complex.I • σ
    let η_star := lInfToSupportedL2ND hX hR hXsub η_abs
    (∀ t ∈ Set.Ico (0 : ℝ) 1,
      IsUnit (1 - (multiAngleDampingAnnealingSystem3D k_v θ_v hX Y hY hR hXsub γ_max t).G η_star) ∧
      MultiAngleDampedHelmholtz3DPhysicalCert k_v θ_v (fun v => (1 - t) * γ_max v) k_v
        hX Y hY hR hXsub η_star) ∧
    Helmholtz3DBeyondBornPhysicalWavefieldCert k_v θ_v hX Y hY hR hXsub η_star ∧
    MultiAngleDampingAnnealingSpatialArrayCert3D k_v θ_v hX Y hY hR hXsub
      (by linarith only [hR, hRL] : 0 < L) γ_max η_abs :=
  MultiAngleDampedHelmholtzZeroHypND.multiAngle_absorbing_dampingAnnealing_to_undamped_helmholtz3D
    (ι := ι) (k_v := k_v) (hk := hk) (θ_v := θ_v) (hθ := hθ) (γ_max := γ_max) (hγ_max := hγ_max)
    (X := X) (hX := hX) (Y := Y) (hY := hY) (R := R) (L := L) (hR := hR) (hXsub := hXsub)
    (hRL := hRL) (v₀ := v₀) (hT₀ := hT₀) (σ := σ) (hσ_nn := hσ_nn) (hnonvan := hnonvan) (hunit0 :=
    isUnit_one_sub_multiAngleHelmholtz3DSystem_G_of_passive (fun v => (hk v).le) θ_v hX Y hY hR
    hXsub _ (ae_passive_lInfToSupportedL2ND hX hR hXsub (ae_passive_I_smul hσ_nn)))

/-- `twoPhase_vacuum_to_undamped_helmholtz3D_absorbing_solver` (from
`MultiAngleDampedHelmholtzZeroHypND`) with `hunit0` discharged by link 1 (passive contrast). -/
theorem twoPhase_vacuum_to_undamped_helmholtz3D_absorbing_solver_of_link1 {ι : Type*} [Fintype ι]
    {k γ_max R L : ℝ} (hk : 0 < k) {θ : R3} (hθ : ‖θ‖ = 1) (hγ_max : 0 < γ_max)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    (σ : LInfR3 X)
    (hσ_nn : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ (σ x).re ∧ (σ x).im = 0)
    (hnonvan1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ᵐ x ∂((volume : Measure R3).restrict X),
        c₀ ≤ ‖resolventTotalField
          (dampedPhysicalFreqScaledSystem3D (k := k) hγ_max θ hX Y hY hR hXsub s)
          (lInfToSupportedL2ND hX hR hXsub (Complex.I • σ)) x‖)
    (hnonvan2 :
      let η_star := lInfToSupportedL2ND hX hR hXsub (Complex.I • σ)
      let S_A := dampingAnnealingSystem3D k θ hX Y hY hR hXsub γ_max
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ c₀ : ℝ, 0 < c₀ ∧
        ∀ᵐ x ∂((volume : Measure R3).restrict X),
          c₀ ≤ ‖resolventTotalField (S_A t) η_star x‖) :
    let η_abs := Complex.I • σ
    let η_star := lInfToSupportedL2ND hX hR hXsub η_abs
    let S₁ := dampedPhysicalFreqScaledSystem3D (k := k) hγ_max θ hX Y hY hR hXsub
    let S₂ := dampingAnnealingSystem3D k θ hX Y hY hR hXsub γ_max
    let K_multi := multiAnglePapoulisGerchbergCLM hX Y hY hT
    let hL : 0 < L := by linarith only [hR, hRL]
    S₁ 1 = S₂ 0 ∧
    Helmholtz3DBeyondBornPhysicalWavefieldCert (fun _ : ι => k) (fun _ : ι => θ)
      hX Y hY hR hXsub η_star ∧
    TwoPhaseVacuumToUndampedCert3D (k := k) hγ_max θ hX Y hY hR hXsub hL K_multi η_abs :=
  MultiAngleDampedHelmholtzZeroHypND.twoPhase_vacuum_to_undamped_helmholtz3D_absorbing_solver
    (ι := ι) (k := k) (γ_max := γ_max) (R := R) (L := L) (hk := hk) (θ := θ) (hθ := hθ)
    (hγ_max := hγ_max) (X := X) (hX := hX) (Y := Y) (hY := hY) (hR := hR) (hXsub := hXsub)
    (hRL := hRL) (hT := hT) (σ := σ) (hσ_nn := hσ_nn) (hnonvan1 := hnonvan1) (hnonvan2 := hnonvan2)
    (hunit0 := isUnit_one_sub_dampedAbsorptionHelmholtz3DSystem_zero_G_of_passive hk.le θ hX Y hY
    hR hXsub _ (ae_passive_lInfToSupportedL2ND hX hR hXsub (ae_passive_I_smul hσ_nn)))

end MultiAngleDampedHelmholtzZeroHypND

section MultiFrequencyBeyondBornContinuationND

open Filter Topology Metric Set MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace
open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND
open MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND
open MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND
open MathlibExt.Analysis.Scattering.HomotopyContinuationBeyondBornPathND
open MathlibExt.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND
open MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND

/-- `helmholtz3D_vacuum_to_highFreq_beyondBorn_continuation` (from
`MultiFrequencyBeyondBornContinuationND`) with `hgood` discharged by link 1 (passive contrast). -/
theorem helmholtz3D_vacuum_to_highFreq_beyondBorn_continuation_of_passive {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (hk : ∀ j, 0 ≤ k_v j) (θ_v : ι → R3) (hθ : ∀ j, ‖θ_v j‖ = 1) {X : Set R3}
    (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    (η_star : SupportedL2 X hX)
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η_star : L2R 3) y).im)
    (hleft : ∀ ω ∈ Set.Icc (0 : ℝ) 1,
      let S_ω := helmholtz3DFreqScaledSystem k_v θ_v hX Y hY hR hXsub ω
      ∃ K_ω : (ι → L2R 3) →L[ℂ] SupportedL2 X hX,
        ∀ x : SupportedL2 X hX, K_ω (distortedBornDeriv S_ω η_star x) = x) :
    let S_H := helmholtz3DFreqScaledSystem k_v θ_v hX Y hY hR hXsub
    let K_multi := multiAnglePapoulisGerchbergCLM hX Y hY hT
    (∀ ω ∈ Set.Icc (0 : ℝ) 1,
      Helmholtz3DBeyondBornPhysicalWavefieldCert (fun j => ω * k_v j) θ_v hX Y hY hR hXsub
        η_star) ∧
      ∃ (ω_0 κ_path r_path : ℝ) (M : ℕ)
        (K_param : ℝ → SupportedL2 X hX → ((ι → L2R 3) →L[ℂ] SupportedL2 X hX)),
        0 < ω_0 ∧ ω_0 ≤ 1 ∧ 0 < κ_path ∧ 0 < r_path ∧ 1 ≤ M ∧
        ‖(S_H ω_0).G‖ * ‖η_star‖ < 1 / 2 ∧
        let t_seq : ℕ → ℝ := fun j => ω_0 + ((j : ℝ) / (M : ℝ)) * (1 - ω_0)
        let S_seq : ℕ → _ := fun j => S_H (t_seq j)
        let K_sel : ℕ → _ := fun j => K_param (t_seq j)
        (∀ m_stage : ℕ, 1 ≤ m_stage →
          let ϕ_clean : ℕ → (ι → L2R 3) := fun j => resolventForwardMap (S_seq j) η_star
          let η_init := K_multi (ϕ_clean 0)
          (∀ m_final : ℕ,
            ‖multiFreqHomotopyDbimFinalRefine S_seq K_sel ϕ_clean m_stage M m_final η_init -
                η_star‖ ≤
              r_path * (1 / 2 : ℝ) ^ (2 ^ m_final - 1)) ∧
          Tendsto (fun m_final =>
            multiFreqHomotopyDbimFinalRefine S_seq K_sel ϕ_clean m_stage M m_final η_init)
            atTop (𝓝 η_star)) ∧
        (∀ (m_stage : ℕ) (ϕ_seq : ℕ → (ι → L2R 3)) (δ : ℝ),
          2 ≤ m_stage → 0 < δ → 8 * κ_path * δ ≤ r_path / 4 →
          ‖K_multi‖ * δ ≤ r_path / 4 →
          (∀ j : ℕ, j ≤ M → ‖ϕ_seq j - resolventForwardMap (S_seq j) η_star‖ ≤ δ) →
          let η_init := K_multi (ϕ_seq 0)
          (∀ j : ℕ, j ≤ M →
            ‖multiFreqHomotopyDbimChain S_seq K_sel ϕ_seq m_stage η_init j - η_star‖ ≤
              r_path / 2 ∧
              IsUnit (1 - (S_seq j).G
                (multiFreqHomotopyDbimChain S_seq K_sel ϕ_seq m_stage η_init j))) ∧
          (∀ m_final : ℕ,
            Nat.ceil (Real.log (r_path / (2 * κ_path * δ)) / Real.log 2) ≤ m_final →
            ‖multiFreqHomotopyDbimFinalRefine S_seq K_sel ϕ_seq m_stage M m_final η_init -
                η_star‖ ≤
              10 * κ_path * δ)) :=
  MultiFrequencyBeyondBornContinuationND.helmholtz3D_vacuum_to_highFreq_beyondBorn_continuation
    (ι := ι) (k_v := k_v) (θ_v := θ_v) (hθ := hθ) (X := X) (hX := hX) (Y := Y) (hY := hY) (R := R)
    (hR := hR) (hXsub := hXsub) (hT := hT) (η_star := η_star) (hgood := fun ω hω =>
    ⟨isUnit_one_sub_helmholtz3DFreqScaledSystem_G_of_passive hk θ_v hX Y hY hR hXsub hω.1 η_star
    hpas, hleft ω hω⟩)

end MultiFrequencyBeyondBornContinuationND

section SpatialArrayMultiFrequencyContinuationND

open Filter Topology Metric Set MeasureTheory FourierTransform _root_.InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace
open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.SuperEwaldWitnesses
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND
open MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND
open MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND
open MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND
open MathlibExt.Analysis.Scattering.FullyDiscreteStage2SensorArrayND
open MathlibExt.Analysis.Scattering.SpatialSensorArrayDFTTomographyND
open MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND
open MathlibExt.Analysis.Scattering.HomotopyContinuationBeyondBornPathND
open MathlibExt.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND
open MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND
open MathlibExt.Analysis.Scattering.SpatialArrayMultiFrequencyContinuationND

/-- `helmholtz3D_spatialArray_multiFreq_beyondBorn_continuation` (from
`SpatialArrayMultiFrequencyContinuationND`) with `hgood` discharged by link 1 (passive contrast).
-/
theorem helmholtz3D_spatialArray_multiFreq_beyondBorn_continuation_of_passive
    {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (hk : ∀ j, 0 ≤ k_v j) (θ_v : ι → R3) (hθ : ∀ j, ‖θ_v j‖ = 1) {X : Set R3}
    (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    (η : LInfR3 X)
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : R3 → ℂ) y).im)
    (hleft : ∀ ω ∈ Set.Icc (0 : ℝ) 1,
      let S_ω := helmholtz3DFreqScaledSystem k_v θ_v hX Y hY hR hXsub ω
      let η_star := lInfToSupportedL2ND hX hR hXsub η
      ∃ K_ω : (ι → L2R 3) →L[ℂ] SupportedL2 X hX,
        ∀ x : SupportedL2 X hX, K_ω (distortedBornDeriv S_ω η_star x) = x) :
    let S_H := helmholtz3DFreqScaledSystem k_v θ_v hX Y hY hR hXsub
    let η_star := lInfToSupportedL2ND hX hR hXsub η
    let K_multi := multiAnglePapoulisGerchbergCLM hX Y hY hT
    let hL : 0 < L := by linarith only [hR, hRL]
    (∀ ω ∈ Set.Icc (0 : ℝ) 1,
      Helmholtz3DBeyondBornPhysicalWavefieldCert (fun j => ω * k_v j) θ_v hX Y hY hR hXsub
        η_star) ∧
      ∃ (ω_0 κ_path r_path : ℝ) (M : ℕ)
        (K_param : ℝ → SupportedL2 X hX → ((ι → L2R 3) →L[ℂ] SupportedL2 X hX)),
        0 < ω_0 ∧ ω_0 ≤ 1 ∧ 0 < κ_path ∧ 0 < r_path ∧ 1 ≤ M ∧
        ‖(S_H ω_0).G‖ * ‖η_star‖ < 1 / 2 ∧
        let t_seq : ℕ → ℝ := fun j => ω_0 + ((j : ℝ) / (M : ℝ)) * (1 - ω_0)
        let S_seq : ℕ → _ := fun j => S_H (t_seq j)
        let K_sel : ℕ → _ := fun j => K_param (t_seq j)
        ∀ {β S_meas ε_x ε_s δ_gn : ℝ} (m_stage N_s : ℕ),
          2 ≤ m_stage → (3 : ℝ) / 2 < β → 0 ≤ S_meas →
          0 < ε_s → ε_s ≤ stage2LepskiiThresholdND 3 L β S_meas →
          0 < δ_gn →
          2 * adaptiveLatticeOrder (stage2SensorHorizonND ε_s) + 1 ≤ N_s →
          spatialDFTAliasingConstND 3 β * L ^ (β + (3 : ℝ) / 2) * S_meas / (N_s : ℝ) ^ β +
              L ^ 3 * ε_x ≤ ε_s →
          stage2LepskiiConstND 3 L β S_meas * ε_s ^ (2 * β / (2 * β + (3 : ℝ))) ≤ δ_gn →
          8 * κ_path * δ_gn ≤ r_path / 4 →
          ‖K_multi‖ * δ_gn ≤ r_path / 4 →
          ∀ (g_seq : ℕ → ι → R3 → ℂ) (y_seq : ℕ → ι → (Fin 3 → Fin N_s) → ℂ),
            (∀ j : ℕ, j ≤ M →
              let u_j := resolventTotalField (S_seq j) η_star
              (∀ v : ι, Continuous (g_seq j v)) ∧
              (∀ v : ι, ∀ x : R3, R < ‖x‖ → g_seq j v x = 0) ∧
              (∀ v : ι, g_seq j v =ᵐ[volume]
                scatteredSourceFun (t_seq j * k_v v) (θ_v v) η_star (u_j v)) ∧
              (∀ v : ι, Summable (fun m : Fin 3 → ℤ =>
                ‖latticeFreqND L m‖ ^ (2 * β) *
                  ‖((L ^ 3 : ℝ) : ℂ)⁻¹ *
                    𝓕 (scatteredSourceFun (t_seq j * k_v v) (θ_v v) η_star (u_j v))
                      (latticeFreqND L m)‖ ^ 2)) ∧
              (∀ v : ι, L ^ 3 * ∑' m : Fin 3 → ℤ,
                ‖latticeFreqND L m‖ ^ (2 * β) *
                  ‖((L ^ 3 : ℝ) : ℂ)⁻¹ *
                    𝓕 (scatteredSourceFun (t_seq j * k_v v) (θ_v v) η_star (u_j v))
                      (latticeFreqND L m)‖ ^ 2 ≤ S_meas ^ 2) ∧
              (∀ v : ι, ∀ p : Fin 3 → Fin N_s,
                ‖y_seq j v p - g_seq j v (spatialGridPointND L N_s p)‖ ≤ ε_x)) →
            (∀ j : ℕ, j ≤ M →
              ‖spatialArrayMultiFreqChainND hL Y hY S_seq K_sel K_multi m_stage N_s ε_s y_seq j -
                  η_star‖ ≤ r_path / 2 ∧
                IsUnit (1 - (S_seq j).G
                  (spatialArrayMultiFreqChainND hL Y hY S_seq K_sel K_multi m_stage N_s ε_s
                    y_seq j))) ∧
            (∀ m_final : ℕ,
              Nat.ceil (Real.log (r_path / (2 * κ_path * δ_gn)) / Real.log 2) ≤ m_final →
              ‖spatialArrayMultiFreqFinalRefineND hL Y hY S_seq K_sel K_multi m_stage M m_final N_s
                  ε_s y_seq - η_star‖ ≤ 10 * κ_path * δ_gn) :=
  helmholtz3D_spatialArray_multiFreq_beyondBorn_continuation (ι := ι) (k_v := k_v) (θ_v := θ_v)
    (hθ := hθ) (X := X) (hX := hX) (Y := Y) (hY := hY) (R := R) (hR := hR) (hXsub := hXsub)
    (L := L) (hRL := hRL) (hT := hT) (η := η) (hgood := fun ω hω =>
    ⟨isUnit_one_sub_helmholtz3DFreqScaledSystem_G_of_passive hk θ_v hX Y hY hR hXsub hω.1 _
    (ae_passive_lInfToSupportedL2ND hX hR hXsub hpas), hleft ω hω⟩)

end SpatialArrayMultiFrequencyContinuationND

section FiniteDimGalerkinMultiFreqContinuationND

open MeasureTheory Complex Filter Topology Set FourierTransform
open scoped ComplexConjugate
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND
open MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND
open MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND
open MathlibExt.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND
open MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND
open MathlibExt.Analysis.Scattering.AdaptiveStage2DiscrepancyStoppingND
open MathlibExt.Analysis.Scattering.FullyDiscreteStage2SensorArrayND
open MathlibExt.Analysis.Scattering.SpatialSensorArrayDFTTomographyND
open MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND
open MathlibExt.Analysis.Scattering.HomotopyContinuationBeyondBornPathND
open MathlibExt.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND
open MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND
open MathlibExt.Analysis.Scattering.SpatialArrayMultiFrequencyContinuationND
open MathlibExt.Analysis.Scattering.FiniteDimGalerkinMultiFreqContinuationND

/-- `helmholtz3D_vacuum_to_highFreq_galerkin_continuation` (from
`FiniteDimGalerkinMultiFreqContinuationND`) with `hgood` discharged by link 1 (passive contrast).
-/
theorem helmholtz3D_vacuum_to_highFreq_galerkin_continuation_of_passive {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (hk : ∀ j, 0 ≤ k_v j) (θ_v : ι → R3) (hθ : ∀ j, ‖θ_v j‖ = 1) {X : Set R3}
    (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    (η_star : SupportedL2 X hX)
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η_star : L2R 3) y).im)
    (hleft : ∀ ω ∈ Set.Icc (0 : ℝ) 1,
      let S_ω := helmholtz3DFreqScaledSystem k_v θ_v hX Y hY hR hXsub ω
      ∃ K_ω : (ι → L2R 3) →L[ℂ] SupportedL2 X hX,
        ∀ x : SupportedL2 X hX, K_ω (distortedBornDeriv S_ω η_star x) = x) :
    let S_H := helmholtz3DFreqScaledSystem k_v θ_v hX Y hY hR hXsub
    let K_multi := multiAnglePapoulisGerchbergCLM hX Y hY hT
    (∀ ω ∈ Set.Icc (0 : ℝ) 1,
      Helmholtz3DBeyondBornPhysicalWavefieldCert (fun j => ω * k_v j) θ_v hX Y hY hR hXsub
        η_star) ∧
      ∃ (ω_0 κ_path M_path r_path : ℝ) (M : ℕ)
        (K_param : ℝ → SupportedL2 X hX → ((ι → L2R 3) →L[ℂ] SupportedL2 X hX)),
        0 < ω_0 ∧ ω_0 ≤ 1 ∧ 0 < κ_path ∧ 0 ≤ M_path ∧ 0 < r_path ∧ 1 ≤ M ∧
        ‖(S_H ω_0).G‖ * ‖η_star‖ < 1 / 2 ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ η_bg : SupportedL2 X hX, ‖η_bg - η_star‖ ≤ r_path →
          IsUniformGalerkinDbimTubePoint (S_H t) κ_path M_path r_path η_bg (K_param t η_bg)) ∧
        let t_seq : ℕ → ℝ := fun j => ω_0 + ((j : ℝ) / (M : ℝ)) * (1 - ω_0)
        let S_seq : ℕ → _ := fun j => S_H (t_seq j)
        let K_sel : ℕ → _ := fun j => K_param (t_seq j)
        ∀ (P : SupportedL2 X hX →L[ℂ] SupportedL2 X hX),
          (∀ x : SupportedL2 X hX, P (P x) = P x) → ‖P‖ ≤ 1 →
          ∀ (N m_stage : ℕ) (ϕ_seq : ℕ → (ι → L2R 3)) {ε_P δ : ℝ},
            1 ≤ N → 2 ≤ m_stage → 0 ≤ ε_P → 0 < δ →
            ‖η_star - P η_star‖ ≤ ε_P →
            2 * (1 + 4 * κ_path * M_path) * ε_P + 8 * κ_path * δ ≤ r_path / 4 →
            ‖K_multi‖ * δ ≤ r_path / 8 →
            (∀ j : ℕ, j ≤ M → ‖ϕ_seq j - resolventForwardMap (S_seq j) η_star‖ ≤ δ) →
            let η_init := K_multi (ϕ_seq 0)
            let chain := galerkinMultiFreqDbimChain S_seq K_sel P N ϕ_seq m_stage η_init
            let refine := galerkinMultiFreqDbimFinalRefine S_seq K_sel P N ϕ_seq m_stage M
            (∀ j : ℕ, j ≤ M →
              P (chain j) = chain j ∧
                ‖chain j - η_star‖ ≤ r_path / 2 ∧
                IsUnit (1 - (S_seq j).G (chain j))) ∧
            IsUniformGalerkinDbimTubePoint (S_seq M) κ_path M_path r_path (chain (M - 1))
              (K_sel M (chain (M - 1))) ∧
            (∀ m_final : ℕ,
              P (refine m_final η_init) = refine m_final η_init ∧
                ‖refine m_final η_init - η_star‖ ≤
                  (1 / 2 : ℝ) ^ m_final * r_path +
                    2 * (1 + 4 * κ_path * M_path) * ε_P + 8 * κ_path * δ) ∧
            (∀ m_final : ℕ,
              Nat.ceil (Real.log (r_path / ((1 + 4 * κ_path * M_path) * ε_P + 4 * κ_path * δ)) /
                Real.log 2) ≤ m_final →
              ‖refine m_final η_init - η_star‖ ≤
                3 * (1 + 4 * κ_path * M_path) * ε_P + 12 * κ_path * δ) :=
  FiniteDimGalerkinMultiFreqContinuationND.helmholtz3D_vacuum_to_highFreq_galerkin_continuation
    (ι := ι) (k_v := k_v) (θ_v := θ_v) (hθ := hθ) (X := X) (hX := hX) (Y := Y) (hY := hY) (R := R)
    (hR := hR) (hXsub := hXsub) (hT := hT) (η_star := η_star) (hgood := fun ω hω =>
    ⟨isUnit_one_sub_helmholtz3DFreqScaledSystem_G_of_passive hk θ_v hX Y hY hR hXsub hω.1 η_star
    hpas, hleft ω hω⟩)

/-- `helmholtz3D_spatialArray_galerkin_multiFreq_beyondBorn_continuation` (from
`FiniteDimGalerkinMultiFreqContinuationND`) with `hgood` discharged by link 1 (passive contrast).
-/
theorem helmholtz3D_spatialArray_galerkin_multiFreq_beyondBorn_continuation_of_passive
    {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (hk : ∀ j, 0 ≤ k_v j) (θ_v : ι → R3) (hθ : ∀ j, ‖θ_v j‖ = 1) {X : Set R3}
    (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    (η : LInfR3 X)
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : R3 → ℂ) y).im)
    (hleft : ∀ ω ∈ Set.Icc (0 : ℝ) 1,
      let S_ω := helmholtz3DFreqScaledSystem k_v θ_v hX Y hY hR hXsub ω
      let η_star := lInfToSupportedL2ND hX hR hXsub η
      ∃ K_ω : (ι → L2R 3) →L[ℂ] SupportedL2 X hX,
        ∀ x : SupportedL2 X hX, K_ω (distortedBornDeriv S_ω η_star x) = x) :
    let S_H := helmholtz3DFreqScaledSystem k_v θ_v hX Y hY hR hXsub
    let η_star := lInfToSupportedL2ND hX hR hXsub η
    let K_multi := multiAnglePapoulisGerchbergCLM hX Y hY hT
    let hL : 0 < L := by linarith only [hR, hRL]
    (∀ ω ∈ Set.Icc (0 : ℝ) 1,
      Helmholtz3DBeyondBornPhysicalWavefieldCert (fun j => ω * k_v j) θ_v hX Y hY hR hXsub
        η_star) ∧
      Helmholtz3DSpatialGalerkinMultiFreqCert k_v θ_v hX Y hY hR hXsub hL S_H K_multi η :=
  helmholtz3D_spatialArray_galerkin_multiFreq_beyondBorn_continuation (ι := ι) (k_v := k_v)
    (θ_v := θ_v) (hθ := hθ) (X := X) (hX := hX) (Y := Y) (hY := hY) (R := R) (hR := hR)
    (hXsub := hXsub) (L := L) (hRL := hRL) (hT := hT) (η := η) (hgood := fun ω hω =>
    ⟨isUnit_one_sub_helmholtz3DFreqScaledSystem_G_of_passive hk θ_v hX Y hY hR hXsub hω.1 _
    (ae_passive_lInfToSupportedL2ND hX hR hXsub hpas), hleft ω hω⟩)

end FiniteDimGalerkinMultiFreqContinuationND

section AdaptiveMultiFreqDiscrepancyContinuationND

open MeasureTheory Complex Filter Topology Set FourierTransform
open scoped ComplexConjugate
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND
open MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND
open MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND
open MathlibExt.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND
open MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND
open MathlibExt.Analysis.Scattering.AdaptiveStage2DiscrepancyStoppingND
open MathlibExt.Analysis.Scattering.FullyDiscreteStage2SensorArrayND
open MathlibExt.Analysis.Scattering.SpatialSensorArrayDFTTomographyND
open MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND
open MathlibExt.Analysis.Scattering.HomotopyContinuationBeyondBornPathND
open MathlibExt.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND
open MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND
open MathlibExt.Analysis.Scattering.SpatialArrayMultiFrequencyContinuationND
open MathlibExt.Analysis.Scattering.FiniteDimGalerkinMultiFreqContinuationND
open MathlibExt.Analysis.Scattering.AdaptiveMultiFreqDiscrepancyContinuationND

/-- `helmholtz3D_spatialArray_oracleFree_multiFreq_beyondBorn` (from
`AdaptiveMultiFreqDiscrepancyContinuationND`) with `hgood` discharged by link 1 (passive contrast).
-/
theorem helmholtz3D_spatialArray_oracleFree_multiFreq_beyondBorn_of_passive
    {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (hk : ∀ j, 0 ≤ k_v j) (θ_v : ι → R3) (hθ : ∀ j, ‖θ_v j‖ = 1) {X : Set R3}
    (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    (η : LInfR3 X)
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : R3 → ℂ) y).im)
    (hleft : ∀ ω ∈ Set.Icc (0 : ℝ) 1,
      let S_ω := helmholtz3DFreqScaledSystem k_v θ_v hX Y hY hR hXsub ω
      let η_star := lInfToSupportedL2ND hX hR hXsub η
      ∃ K_ω : (ι → L2R 3) →L[ℂ] SupportedL2 X hX,
        ∀ x : SupportedL2 X hX, K_ω (distortedBornDeriv S_ω η_star x) = x) :
    let S_H := helmholtz3DFreqScaledSystem k_v θ_v hX Y hY hR hXsub
    let η_star := lInfToSupportedL2ND hX hR hXsub η
    let K_multi := multiAnglePapoulisGerchbergCLM hX Y hY hT
    let hL : 0 < L := by linarith only [hR, hRL]
    (∀ ω ∈ Set.Icc (0 : ℝ) 1,
      Helmholtz3DBeyondBornPhysicalWavefieldCert (fun j => ω * k_v j) θ_v hX Y hY hR hXsub
        η_star) ∧
      Helmholtz3DSpatialOracleFreeMultiFreqCert k_v θ_v hX Y hY hR hXsub hL S_H K_multi η :=
  helmholtz3D_spatialArray_oracleFree_multiFreq_beyondBorn (ι := ι) (k_v := k_v) (θ_v := θ_v)
    (hθ := hθ) (X := X) (hX := hX) (Y := Y) (hY := hY) (R := R) (hR := hR) (hXsub := hXsub)
    (L := L) (hRL := hRL) (hT := hT) (η := η) (hgood := fun ω hω =>
    ⟨isUnit_one_sub_helmholtz3DFreqScaledSystem_G_of_passive hk θ_v hX Y hY hR hXsub hω.1 _
    (ae_passive_lInfToSupportedL2ND hX hR hXsub hpas), hleft ω hω⟩)

end AdaptiveMultiFreqDiscrepancyContinuationND

section DistortedBornBeyondRadiusTomographyND

open Filter Topology Metric Set MeasureTheory FourierTransform
open scoped ENNReal NNReal RealInnerProductSpace
open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND
open MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND
open MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND
open MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND
open MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND
open MathlibExt.Analysis.Scattering.ConstructiveLimitedApertureChebyshevDFTReconND
open MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND
open MathlibExt.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND
open MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND
open MathlibExt.Analysis.Scattering.FullyDiscreteLimitedApertureAdaptiveReconND
open MathlibExt.Analysis.Scattering.AdaptiveStage2DiscrepancyStoppingND
open MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND

/-- `resolventTotalField_lippmannSchwinger` (from `DistortedBornBeyondRadiusTomographyND`) for the
3D outgoing Helmholtz system `helmholtz3DSystem k θ`, with `hunit` discharged by link 1 (passive
contrast). -/
theorem helmholtz3D_resolventTotalField_lippmannSchwinger_of_passive {k : ℝ} (hk : 0 < k) (θ : R3)
    {X Y : Set R3} (hX : MeasurableSet X) (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η : (SupportedL2 X hX)}
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im) :
    let S := helmholtz3DSystem k θ hX hY hR hXsub
    resolventTotalField S η = S.u₀ + S.G η (resolventTotalField S η) :=
  DistortedBornBeyondRadiusTomographyND.resolventTotalField_lippmannSchwinger (S :=
    helmholtz3DSystem k θ hX hY hR hXsub) (η := η) (hunit :=
    ForwardFieldExistencePassiveL23DND.isUnit_one_sub_helmholtz3DSystem_G_of_passive hX hk θ hY hR
    hXsub η hpas)

/-- `resolventTotalField_unique` (from `DistortedBornBeyondRadiusTomographyND`) for the 3D outgoing
Helmholtz system `helmholtz3DSystem k θ`, with `hunit` discharged by link 1 (passive contrast). -/
theorem helmholtz3D_resolventTotalField_unique_of_passive {k : ℝ} (hk : 0 < k) (θ : R3)
    {X Y : Set R3} (hX : MeasurableSet X) (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η : (SupportedL2 X hX)} {u : (LInfR3 X)}
    (hu : u = (helmholtz3DSystem k θ hX hY hR hXsub).u₀ + (helmholtz3DSystem k θ hX hY hR hXsub).G
      η u)
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im) :
    let S := helmholtz3DSystem k θ hX hY hR hXsub
    u = resolventTotalField S η :=
  DistortedBornBeyondRadiusTomographyND.resolventTotalField_unique (S := helmholtz3DSystem k θ hX
    hY hR hXsub) (η := η) (u := u) (hu := hu) (hunit :=
    ForwardFieldExistencePassiveL23DND.isUnit_one_sub_helmholtz3DSystem_G_of_passive hX hk θ hY hR
    hXsub η hpas)

/-- `analyticAt_resolventForwardMap` (from `DistortedBornBeyondRadiusTomographyND`) for the 3D
outgoing Helmholtz system `helmholtz3DSystem k θ`, with `hunit` discharged by link 1 (passive
contrast). -/
theorem helmholtz3D_analyticAt_resolventForwardMap_of_passive {k : ℝ} (hk : 0 < k) (θ : R3)
    {X Y : Set R3} (hX : MeasurableSet X) (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η : (SupportedL2 X hX)}
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im) :
    let S := helmholtz3DSystem k θ hX hY hR hXsub
    AnalyticAt ℂ (resolventForwardMap S) η :=
  DistortedBornBeyondRadiusTomographyND.analyticAt_resolventForwardMap (S := helmholtz3DSystem k θ
    hX hY hR hXsub) (η := η) (hunit :=
    ForwardFieldExistencePassiveL23DND.isUnit_one_sub_helmholtz3DSystem_G_of_passive hX hk θ hY hR
    hXsub η hpas)

/-- `contDiffAt_resolventForwardMap` (from `DistortedBornBeyondRadiusTomographyND`) for the 3D
outgoing Helmholtz system `helmholtz3DSystem k θ`, with `hunit` discharged by link 1 (passive
contrast). -/
theorem helmholtz3D_contDiffAt_resolventForwardMap_of_passive {k : ℝ} (hk : 0 < k) (θ : R3)
    {X Y : Set R3} (hX : MeasurableSet X) (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η : (SupportedL2 X hX)} (n : WithTop ℕ∞)
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im) :
    let S := helmholtz3DSystem k θ hX hY hR hXsub
    ContDiffAt ℂ n (resolventForwardMap S) η :=
  DistortedBornBeyondRadiusTomographyND.contDiffAt_resolventForwardMap (S := helmholtz3DSystem k θ
    hX hY hR hXsub) (η := η) (n := n) (hunit :=
    ForwardFieldExistencePassiveL23DND.isUnit_one_sub_helmholtz3DSystem_G_of_passive hX hk θ hY hR
    hXsub η hpas)

/-- `hasFDerivAt_resolventForwardMap` (from `DistortedBornBeyondRadiusTomographyND`) for the 3D
outgoing Helmholtz system `helmholtz3DSystem k θ`, with `hunit` discharged by link 1 (passive
contrast). -/
theorem helmholtz3D_hasFDerivAt_resolventForwardMap_of_passive {k : ℝ} (hk : 0 < k) (θ : R3)
    {X Y : Set R3} (hX : MeasurableSet X) (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η_bg : (SupportedL2 X hX)}
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η_bg : L2R 3) y).im) :
    let S := helmholtz3DSystem k θ hX hY hR hXsub
    HasFDerivAt (resolventForwardMap S) (distortedBornDeriv S η_bg) η_bg :=
  DistortedBornBeyondRadiusTomographyND.hasFDerivAt_resolventForwardMap (S := helmholtz3DSystem k θ
    hX hY hR hXsub) (η_bg := η_bg) (hunit :=
    ForwardFieldExistencePassiveL23DND.isUnit_one_sub_helmholtz3DSystem_G_of_passive hX hk θ hY hR
    hXsub η_bg hpas)

end DistortedBornBeyondRadiusTomographyND

section HomotopyContinuationBeyondBornPathND

open Filter Topology Metric Set
open scoped NNReal
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND
open MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND
open MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND
open MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND
open MathlibExt.Analysis.Scattering.HomotopyContinuationBeyondBornPathND

/-- `exists_beyondBorn_dbim_tube_transfer` (from `HomotopyContinuationBeyondBornPathND`) for the 3D
outgoing Helmholtz system `helmholtz3DSystem k θ`, with `hunit` discharged by link 1 (passive
contrast). -/
theorem helmholtz3D_exists_beyondBorn_dbim_tube_transfer_of_passive {k : ℝ} (hk : 0 < k) (θ : R3)
    {X Y : Set R3} (hX : MeasurableSet X) (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η_star : (SupportedL2 X hX))
    (K_star : (L2R 3) →L[ℂ] (SupportedL2 X hX))
    (hleft : ∀ x : (SupportedL2 X hX), K_star (distortedBornDeriv (helmholtz3DSystem k θ hX hY hR
      hXsub) η_star x) = x)
    {κ_star : ℝ} (hK_le : ‖K_star‖ ≤ κ_star)
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η_star : L2R 3) y).im) :
    let S := helmholtz3DSystem k θ hX hY hR hXsub
    ∃ (r_t R_t : ℝ), 0 < r_t ∧ 0 < R_t ∧ 4 * r_t ≤ R_t ∧
      ∀ (η_bg : (SupportedL2 X hX)), ‖η_bg - η_star‖ ≤ r_t →
        let K_bg := forwardMapDerivLeftInv (distortedBornSystem S η_star) K_star (η_bg - η_star)
        IsUnit (1 - S.G η_bg) ∧
          (∀ x : (SupportedL2 X hX), K_bg (distortedBornDeriv S η_bg x) = x) ∧
          ‖K_bg‖ ≤ 2 * κ_star ∧
          (∀ η : (SupportedL2 X hX), ‖η - η_bg‖ ≤ R_t → IsUnit (1 - S.G η)) ∧
          (∀ η_target : (SupportedL2 X hX), ‖η_target - η_bg‖ ≤ R_t / 2 →
            (∀ n : ℕ,
              ‖dbimIter S η_bg K_bg (resolventForwardMap S η_target) η_bg n - η_target‖ ≤
                ‖η_target - η_bg‖ * (1 / 2 : ℝ) ^ (2 ^ n - 1)) ∧
            Tendsto (dbimIter S η_bg K_bg (resolventForwardMap S η_target) η_bg)
              atTop (𝓝 η_target)) ∧
          (∀ (η_target : (SupportedL2 X hX)) (ϕ_δ : (L2R 3)) (δ : ℝ),
            ‖η_target - η_bg‖ ≤ R_t / 2 → 0 ≤ δ → 8 * κ_star * δ ≤ R_t / 2 →
            ‖ϕ_δ - resolventForwardMap S η_target‖ ≤ δ →
            ∀ n : ℕ, ‖dbimIter S η_bg K_bg ϕ_δ η_bg n - η_target‖ ≤
              (1 / 2 : ℝ) ^ n * ‖η_target - η_bg‖ + 8 * κ_star * δ) :=
  HomotopyContinuationBeyondBornPathND.exists_beyondBorn_dbim_tube_transfer (S := helmholtz3DSystem
    k θ hX hY hR hXsub) (η_star := η_star) (K_star := K_star) (hleft := hleft) (κ_star := κ_star)
    (hK_le := hK_le) (hunit :=
    ForwardFieldExistencePassiveL23DND.isUnit_one_sub_helmholtz3DSystem_G_of_passive hX hk θ hY hR
    hXsub η_star hpas)

end HomotopyContinuationBeyondBornPathND

section AccretiveHilbertNonResonanceContinuationND

open MeasureTheory Complex Filter Topology Set FourierTransform Metric
open scoped ENNReal NNReal ComplexConjugate Pointwise RealInnerProductSpace Convolution
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.BeltramiCGOInversion
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND
open MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND
open MathlibExt.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND
open MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND
open MathlibExt.Analysis.Scattering.AdaptiveStage2DiscrepancyStoppingND
open MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND
open MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND
open MathlibExt.Analysis.Scattering.FiniteDimGalerkinMultiFreqContinuationND
open MathlibExt.Analysis.Scattering.AdaptiveMultiFreqDiscrepancyContinuationND
open MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND

/-- `one_sub_apply_lsResolvent` (from `AccretiveHilbertNonResonanceContinuationND`) for the 3D
outgoing Helmholtz system `helmholtz3DSystem k θ`, with `hunit` discharged by link 1 (passive
contrast). -/
theorem helmholtz3D_one_sub_apply_lsResolvent_of_passive {k : ℝ} (hk : 0 < k) (θ : R3)
    {X Y : Set R3} (hX : MeasurableSet X) (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : (SupportedL2 X hX)) (v : (LInfR3 X))
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im) :
    let S := helmholtz3DSystem k θ hX hY hR hXsub
    lsResolvent S η v - S.G η (lsResolvent S η v) = v :=
  AccretiveHilbertNonResonanceContinuationND.one_sub_apply_lsResolvent (S := helmholtz3DSystem k θ
    hX hY hR hXsub) (η := η) (v := v) (hunit :=
    ForwardFieldExistencePassiveL23DND.isUnit_one_sub_helmholtz3DSystem_G_of_passive hX hk θ hY hR
    hXsub η hpas)

end AccretiveHilbertNonResonanceContinuationND

end MathlibExt.Analysis.Scattering.PassiveNonResonanceRewiring3DND
