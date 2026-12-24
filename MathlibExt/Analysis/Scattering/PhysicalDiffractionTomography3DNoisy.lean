/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
public import MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D

/-!
# Physical 3D diffraction tomography with noisy plane-wave stability (capstone clause 6)

Rung R5 of the noisy plane-wave stability line. `physical_diffraction_tomography_3D` proves
forward solvability, uniqueness, the data → CGO map, the CGO limit formula and the stable Born
branch for passive media probed by plane waves at one `k > 0`, and lists among its open items that
"no stability estimate from noisy plane-wave far fields is proved". This file adds that estimate as
clause 6.

`NoisyPlaneWaveStability k hX hR hXsub hRL`: for every a priori class (bounds `‖ηⱼ‖ ≤ M`,
source-mass constants `≤ Cs`, `‖(1 - G η₂)⁻¹‖ ≤ Λ`, `‖η₁ - η₂‖_{L²(X)} ≤ F₂`, `H^α` Sobolev bound
`S_H` on the Fourier side) and every accuracy `t > 0` there is a data level `δ₀ > 0`, depending
only on the class and `t`, such that passive contrasts in the class whose plane-wave far fields
agree within `δ < δ₀` on `S² × S²` satisfy `‖1_X (η₁ - η₂)‖_{L²(ℝ³)} ≤ t`.

`physical_diffraction_tomography_3D_noisy` is clauses 1-5 of `physical_diffraction_tomography_3D`
verbatim, plus clause 6.

The quantitative form behind clause 6 is
`NoisyDualRungeRate3D.norm_sub_le_log_of_noisy_farField_fixedCuts`: the logarithmic rate
`(log 1/ω)^{-2α/(2α+3)}` for every level `ω` with `e^{3R'πρ} Ω(4πδ/k², K₁, K₂) ≤ ω`.

## What is still assumed (and not proved here)

* The cuts `K₁, K₂` and the level `ω` are chosen by a limit argument, so `δ₀(t)` is not given in
  closed form (the classical choice `K ~ log(1/δ)/loglog(1/δ)` would give it).
* The class bounds `Cs` and `Λ` (source-mass constants and the Lippmann–Schwinger resolvent norm)
  are part of the class, not derived from `M`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3DNoisy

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
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.NoisyDualRunge3D
open MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D

variable {X : Set R3}

/-- **Noisy plane-wave stability on an a priori class** (clause 6). -/
def NoisyPlaneWaveStability (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ} (_hRL : 2 * R < L) : Prop :=
  ∀ M Cs Λ F₂ α S_H : ℝ, 0 ≤ Cs → 0 ≤ Λ → 0 ≤ F₂ → 0 < α → 0 ≤ S_H → ∀ t : ℝ, 0 < t →
    ∃ δ₀ > 0, ∀ η₁ η₂ : LInfR3 X, IsPassive η₁ → IsPassive η₂ → ‖η₁‖ ≤ M → ‖η₂‖ ≤ M →
      sourceMassConst k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) ≤ Cs →
      sourceMassConst k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) ≤ Cs →
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ ≤ Λ →
      (eLpNorm ((η₁ - η₂ : LInfR3 X) : R3 → ℂ) 2
        ((volume : Measure R3).restrict X)).toReal ≤ F₂ →
      Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume →
      ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2 →
      ∀ δ : ℝ, 0 ≤ δ → δ < δ₀ →
      (∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
        ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
          farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) →
      ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤ t

/-- **Clause 6 holds** for every `k > 0`, `X ⊆ closedBall 0 R` and box `L > 2R`. -/
theorem noisyPlaneWaveStability {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L) :
    NoisyPlaneWaveStability k hX hR hXsub hRL := by
  intro M Cs Λ F₂ α S_H hCs hΛ hF₂ hα hSH t ht
  exact exists_noisy_farField_stability hk hX hR hXsub hRL hCs hΛ hF₂ hα hSH ht

/-- **Physical diffraction tomography in 3D with noisy-data stability.** Clauses 1-5
are those of `physical_diffraction_tomography_3D`; clause 6 is `NoisyPlaneWaveStability`. -/
theorem physical_diffraction_tomography_3D_noisy {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L) :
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
                (max 1 (optimalTruncOrder ρ δ)) - ⟨_, hmem⟩‖ ≤ C_opt * δ) ∧
    -- 6. Noisy plane-wave stability, uniform on an a priori class
    NoisyPlaneWaveStability k hX hR hXsub hRL := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := physical_diffraction_tomography_3D hk hX hR hXsub hRL
  exact ⟨h1, h2, h3, h4, h5, noisyPlaneWaveStability hk hX hR hXsub hRL⟩

end MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3DNoisy
