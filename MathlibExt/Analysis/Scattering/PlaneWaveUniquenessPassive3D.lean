/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
public import MathlibExt.Analysis.Scattering.ForwardFieldExistencePassive3DND

/-!
# Hypothesis-free plane-wave inverse scattering uniqueness for passive contrasts (3D)

`RungeDensityPropertyC3D` proves that plane-wave far-field data at one `k > 0` determine a bounded
contrast `η ∈ L^∞(X)`, under the non-resonance hypothesis `IsUnit (1 - G_k η)`.
`ForwardFieldExistencePassive3DND` proves that hypothesis for every passive contrast
(`0 ≤ Im η` a.e.). Combining the two:

* `isUnit_of_passive`: every passive `η ∈ L^∞(X)` is non-resonant at every `k > 0`;
* `rammPropertyC_of_passive`: Ramm's Property C for any two passive bounded contrasts;
* `planeWave_farField_uniqueness_of_passive`: two passive bounded contrasts with equal
  plane-wave far-field patterns `A(ω; θ)` on `S² × S²` at one `k > 0` are equal;
* `planeWave_farField_determines_cgo_data_of_passive`: their CGO data agree as well.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D

open MeasureTheory Filter Metric Set

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND
open MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D

variable {X : Set R3}

/-- The `L²` extension of a bounded contrast agrees with it a.e. on `X`. -/
theorem ae_lInfToSupportedL2_eq (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : LInfR3 X) :
    ∀ᵐ y ∂((volume : Measure R3).restrict X),
      ((lInfToSupportedL2 hX hR hXsub η : SupportedL2 X hX) : L2R 3) y = η y := by
  filter_upwards [ae_restrict_of_ae (contrastExtL2_coeFn hX hR hXsub η), ae_restrict_mem hX]
    with y h1 hyX
  rw [lInfToSupportedL2_coe, h1, contrastExt, Set.indicator_of_mem hyX]

/-- **Passive bounded contrasts are non-resonant at every `k > 0`.** -/
theorem isUnit_of_passive {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : LInfR3 X)
    (hpassive : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) :
    IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)) := by
  have heq := ae_lInfToSupportedL2_eq hX hR hXsub η
  refine ForwardFieldExistencePassive3DND.isUnit_one_sub_helmholtzVolumeBilin_of_passive_of_bounded
    hX hk hR hXsub _ ?_ (B := ‖η‖) ?_
  · filter_upwards [heq, hpassive] with y h1 h2
    rw [h1]; exact h2
  · filter_upwards [heq, RellichVolumePotential3DND.ae_norm_le_LInfR3_norm η] with y h1 h2
    rw [h1]; exact h2

/-- **Ramm's Property C for passive bounded contrasts**, with no further hypothesis. -/
theorem rammPropertyC_of_passive {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η₁ η₂ : LInfR3 X)
    (hp₁ : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η₁ y).im)
    (hp₂ : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η₂ y).im) :
    RammPropertyC k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)
      (lInfToSupportedL2 hX hR hXsub η₂) :=
  RungeDensityPropertyC3D.rammPropertyC_holds hk hX hR hXsub η₁ η₂
    (isUnit_of_passive hk hX hR hXsub η₁ hp₁) (isUnit_of_passive hk hX hR hXsub η₂ hp₂)

/-- **Hypothesis-free plane-wave inverse scattering uniqueness (3D, passive media):** two passive
bounded contrasts on `X` with equal plane-wave far-field patterns `A(ω; θ)` for all unit `θ, ω`
at one wavenumber `k > 0` are equal. -/
theorem planeWave_farField_uniqueness_of_passive {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η₁ η₂ : LInfR3 X)
    (hp₁ : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η₁ y).im)
    (hp₂ : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η₂ y).im)
    (hdata : ∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
      farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω =
        farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω) :
    η₁ = η₂ :=
  RungeDensityPropertyC3D.planeWave_farField_uniqueness hk hX hR hXsub η₁ η₂
    (isUnit_of_passive hk hX hR hXsub η₁ hp₁) (isUnit_of_passive hk hX hR hXsub η₂ hp₂) hdata

/-- **Plane-wave far fields determine the CGO data (3D, passive media), hypothesis-free.** -/
theorem planeWave_farField_determines_cgo_data_of_passive {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η₁ η₂ : LInfR3 X)
    (hp₁ : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η₁ y).im)
    (hp₂ : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η₂ y).im)
    (hdata : ∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
      farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω =
        farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω) :
    (∀ (ξ : R3) (s : ℝ) {L : ℝ} (hRL : 2 * R < L),
      cgoScatteringTransform hX hR hXsub k η₁ ξ s hRL =
        cgoScatteringTransform hX hR hXsub k η₂ ξ s hRL) ∧
    (∀ (ξ : R3) {s : ℝ} (hs : 0 < s) {L : ℝ} (hRL : 2 * R < L) (z : ComplexVec3),
      farFieldComplexL23D k η₁ (cgoWavefieldL2 hX hR hXsub ξ k η₁ hs hRL) z =
        farFieldComplexL23D k η₂ (cgoWavefieldL2 hX hR hXsub ξ k η₂ hs hRL) z) :=
  RungeDensityPropertyC3D.planeWave_farField_determines_cgo_data_uncond hk hX hR hXsub η₁ η₂
    (isUnit_of_passive hk hX hR hXsub η₁ hp₁) (isUnit_of_passive hk hX hR hXsub η₂ hp₂) hdata

end MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
