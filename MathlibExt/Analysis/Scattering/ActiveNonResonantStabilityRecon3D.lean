/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NoisyDataOnlyActiveBand3D
public import MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D
public import MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy3D

/-!
# Active (non-passive) media at a general non-resonant `k > 0` (rung AF6)

The noisy plane-wave stability of R6a (`NoisyStabilityExplicitRate3D`) and the data-only noisy
reconstruction of #849/AD3 (`NoisyReconstructionChoice3D`, `NoisyDataOnlyActiveBand3D`) were
proved for passive contrasts, or for active contrasts on a small band `k < k₁(R, M₂)`. This file
removes both restrictions: every statement holds at **every** `k > 0` for **every** contrast
`η ∈ L^∞(X)` with `1 - V_k η` invertible and `‖(1 - V_k η)⁻¹‖ ≤ Λ`, for an arbitrary `Λ`.

## Part (a): `Λ`-parameterized stability and data-only reconstruction

* In R6a passivity enters only through `isUnit_of_passive` (the dual Runge moduli and the Fourier
  transfer need `1 - V_k ηⱼ` invertible). `norm_sub_le_log_of_noisy_farField_active`,
  `norm_sub_le_log_of_noisy_farField_fixedCuts_active` and
  `norm_sub_le_rate_of_noisy_farField_active` are the upstream proofs with `0 ≤ Im ηⱼ` replaced
  by `IsUnit (1 - V_k ηⱼ)`: same `δ₀`, same `rateConst`, same exponent. In the last one the
  hypothesis is spelled `NonResonant k hX hR hXsub ηⱼ`, a plain `def` equal to that `IsUnit`
  (keeping the operator term out of the goal keeps the proof in the default heartbeat budget).
* The data-only chain needs `‖U₀‖ ≤ physTotalBound k R M X`, built on #808's passive constant
  `Λ(k, R, M)`. `resolventSlope_mul_le_explicitResolventBound`: `Λ(k, R, M) ≥ c₀(k, R) M` with
  `c₀ = 4√2 k² √(R/2π) √|B_R| > 0`. Hence for the a priori mass `M_Λ = max M (Λ/c₀)`
  (`massOf`), every `Λ` satisfies `Λ ≤ Λ(k, R, M_Λ)` (`le_explicitResolventBound_massOf`), and the
  chain of AD3 runs at `M_Λ ≥ M`. This defines `physTotalBoundOf`, `omegaOf` and the data-only
  map `dataReconOf` for every `Λ`.
* `norm_dataReconOf_sub_fourier_le_omegaOf` (**headline (a)**) and `noisy_dataOnly_active_3D`
  (**capstone (a)**): `|dataRecon_Λ(A) - 𝓕(1_X η)(ξ₀/2π)| ≤ ω_Λ(δ)` and `ω_Λ(δ) → 0`.

## Part (b): uniform resolvent ball around a non-resonant `(k, η₀)`

* `isUnit_sub_and_norm_inverse_le_two_mul`: `‖A⁻¹‖ ‖B‖ ≤ 1/2` gives `A - B` invertible with
  `‖(A - B)⁻¹‖ ≤ 2 ‖A⁻¹‖`.
* `norm_helmholtzVolumeBilin_sub_le`: `‖V_k η - V_k η₀‖ ≤ c(k, R) ‖η - η₀‖_∞`,
  `c = k² √(R/2π) √(4πR³/3)` (`contrastLip`).
* `isUnit_and_norm_lsResolvent_le_of_norm_sub_le`: on the explicit ball
  `‖η - η₀‖_∞ ≤ r = (2 c Λ₀ + 1)⁻¹`, `Λ₀ = ‖(1 - V_k η₀)⁻¹‖` (`ballRadius`), `1 - V_k η` is
  invertible with `‖(1 - V_k η)⁻¹‖ ≤ 2 Λ₀`.
* `eventually_isUnit_and_norm_lsResolvent_le`: the same in a neighbourhood of `(k₀, η₀)` in
  frequency and contrast (continuity of `k ↦ V_k`, #795).
* `noisy_stability_active_ball`, `noisy_dataOnly_active_ball`: for `k ∉ realResonanceSet`
  (`ForwardFieldGenericFrequencyL23DND`),
  stability and data-only reconstruction hold uniformly on the ball with `Λ = 2 Λ₀`.

## Part (c): closed-form resolvent bound for strictly damped media

* `one_le_dampedResolventBound_mul`: for `γ ≤ Im η` a.e. (`γ > 0`, any sign of `Re η`),
  `‖η‖_∞ ≤ M`, `‖u‖_∞ = 1` and `s = ‖u - V_k η u‖_∞`, at every `k > 0`: the optical theorem with a
  residual (`farField_energy_identity`) gives `γ ∫_X |u|² ≤ ∫_X (Im η)|u|² ≤ s M |B_R|`, the
  Green kernel bound gives `1 ≤ s + κ (∫_X |u|²)^{1/2}` (`κ = k² √(R/2π) M`), so
  `1 ≤ (2 + κ² M |B_R| / γ) s`.
* `isUnit_and_norm_lsResolvent_le_damped` (**headline (c)**):
  `‖(1 - V_k η)⁻¹‖ ≤ dampedResolventBound k R M γ = 2 + 2 k⁴ R⁴ M³ / (3γ)`
  (`dampedResolventBound_eq`).
  No compactness, no contradiction argument, no small-`k` condition.
* `norm_sub_le_rate_of_noisy_farField_damped`, `noisy_dataOnly_damped_3D`: Part (a) at
  `Λ = dampedResolventBound k R M γ`.

## Honest scope

* `ω_Λ` is the rate of #849 at the inflated mass `M_Λ ≥ M`: explicit and `→ 0`, but not
  optimal; a chain with `Λ` threaded through `noiseErr`/`trueResid` separately is NOT ATTACKED.
* In R6a the resolvent bound only enters the threshold `δ₀`, not `rateConst`.
* Strictly damped media are passive, so #808 already covers them; Part (c) adds a polynomial
  closed form. For `γ → 0⁺` it blows up; the undamped active case keeps `Λ` as a hypothesis.
* Explicit bounds for `Λ₀` at a general active non-resonant `(k, η₀)`: NOT ATTACKED (`Λ₀` is
  defined as the norm of the inverse; only its finiteness is used).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D

open MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace Laplacian FourierTransform
open scoped SchwartzMap

/-! ### Section 1 (a): noisy stability for active contrasts, any `k > 0` -/

section ActiveStability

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
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3DNoisy
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveLogRate3D
open MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND
open MathlibExt.Analysis.Scattering.RellichVolumePotential3DND
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D

/-- **Logarithmic `L²` stability, given the dual Runge shape, for active contrasts.** The
statement of `NoisyPlaneWaveLogRate3D.norm_sub_le_log_of_noisy_farField_passive` with passivity
replaced by non-resonance of `η₁, η₂` (same proof, through the non-passive Fourier transfer). -/
theorem norm_sub_le_log_of_noisy_farField_active {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η₁ η₂ : LInfR3 X)
    (hunit₁ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)))
    (hunit₂ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)))
    {M : ℝ}
    (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M) {δ : ℝ}
    (hdata : ∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
      ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
        farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ)
    {L : ℝ} (hRL : 2 * R < L) {Φ₁ Φ₂ : R3 → ℝ → ℝ → ℝ → ℝ}
    (hΦ₁ : NoisyDualRunge k hX hR hXsub η₁ (fun ξ s => cgoVec2 ξ k s)
      (fun ξ _ hs => admissible_cgoVec2 ξ k hs) (by linarith : 0 < L) Φ₁)
    (hΦ₂ : NoisyDualRunge k hX hR hXsub η₂ (fun ξ s => cgoVec1Neg ξ k s)
      (fun ξ _ hs => admissible_cgoVec1Neg ξ k hs) (by linarith : 0 < L) Φ₂)
    {A c ω α S_H : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hω0 : 0 < ω) (hω1 : ω < 1)
    (hωs : ω ≤ Real.exp (-(2 * c * (L * k ^ 2 * M / Real.pi))))
    (hmod : ∀ (ξ : R3) (s : ℝ) (hs : 0 < s), L * k ^ 2 * M / Real.pi ≤ s →
      ‖ξ‖ ≤ 2 * Real.pi * ((Real.log (1 / ω))⁻¹) ^ (-(2 / (2 * α + 3))) →
      Φ₂ ξ s (Φ₁ ξ s (4 * Real.pi * δ / k ^ 2)
          (‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ *
            (eLpNorm ((η₁ - η₂ : LInfR3 X) : R3 → ℂ) 2
              ((volume : Measure R3).restrict X)).toReal))
        (‖η₁ - η₂‖ * (eLpNorm (cgoWaveR (cgoVec2 ξ k s) (cgoFrame ξ) L
          (cgoRemainderG (cgoVec2 ξ k s) (cgoFrame ξ) k hX η₁ (admissible_cgoVec2 ξ k hs)
            (by linarith : 0 < L))) 2 ((volume : Measure R3).restrict X)).toReal) ≤
        A * Real.exp (c * s) * ω)
    (hsob_int : Integrable
      (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2) :
    ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
      (Real.sqrt (4 * Real.pi / 3) *
          (A + 2 * c * (6 * L ^ 3 * M * (L * k ^ 2 * M / Real.pi))) + S_H) *
        ((Real.log (1 / ω))⁻¹) ^ (2 * α / (2 * α + 3)) := by
  have hL : 0 < L := by linarith
  have hπ := Real.pi_pos
  have hM : 0 ≤ M := le_trans (norm_nonneg _) hM₁
  have hB : 0 ≤ 6 * L ^ 3 * M * (L * k ^ 2 * M / Real.pi) := by positivity
  refine norm_contrastL2_le_log_of_fourier_bound hX hR hXsub (η₁ - η₂) hA hB hc hα hSH hω0 hω1
    hωs ?_ hsob_int hsob_le
  intro ζ hζ s hs₀ hs
  have hthr : ∀ m : ℝ, m ≤ M → L * k ^ 2 * m / (2 * Real.pi) < s := by
    intro m hm
    have h1 : L * k ^ 2 * m / (2 * Real.pi) ≤ L * k ^ 2 * M / (2 * Real.pi) := by
      have : L * k ^ 2 * m ≤ L * k ^ 2 * M := mul_le_mul_of_nonneg_left hm (by positivity)
      exact div_le_div_of_nonneg_right this (by positivity)
    have h2 : L * k ^ 2 * M / (2 * Real.pi) = (L * k ^ 2 * M / Real.pi) / 2 := by
      field_simp
    linarith
  have hξ : (2 * Real.pi)⁻¹ • ((2 * Real.pi) • ζ) = ζ := by
    rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  have hR1 := norm_fourier_sub_le_of_noisy_farField hk hX hR hXsub η₁ η₂ hunit₁ hunit₂
    hdata (fun ω _ => norm_totalField_le k hX hR hXsub _ ω)
    hRL hΦ₁ hΦ₂ ((2 * Real.pi) • ζ) hs (hthr _ hM₁) (hthr _ hM₂)
  rw [hξ] at hR1
  have hnorm : ‖(2 * Real.pi) • ζ‖ ≤
      2 * Real.pi * ((Real.log (1 / ω))⁻¹) ^ (-(2 / (2 * α + 3))) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have : ‖ζ‖ ≤ ((Real.log (1 / ω))⁻¹) ^ (-(2 / (2 * α + 3))) := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hζ
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hm := hmod ((2 * Real.pi) • ζ) s hs hs₀ hnorm
  have herr := cgoError_le_inv (k := k) hL (norm_nonneg η₁) (norm_nonneg η₂) hM₁ hM₂
    (norm_nonneg (η₁ - η₂)) ((norm_sub_le η₁ η₂).trans (by linarith)) hs hs₀
  linarith

/-- **Rung R4b for active contrasts:** `NoisyDualRungeRate3D.norm_sub_le_log_of_noisy_farField_
fixedCuts` with passivity replaced by non-resonance of `η₁, η₂` (same proof). -/
theorem norm_sub_le_log_of_noisy_farField_fixedCuts_active {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η₁ η₂ : LInfR3 X)
    (hunit₁ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)))
    (hunit₂ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)))
    {M : ℝ}
    (hM₁ : ‖η₁‖ ≤ M) (hM₂ : ‖η₂‖ ≤ M) {δ : ℝ}
    (hdata : ∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
      ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
        farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ)
    {L : ℝ} (hRL : 2 * R < L) {Cs Λ F₂ : ℝ}
    (hCS₁ : sourceMassConst k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) ≤ Cs)
    (hCS₂ : sourceMassConst k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) ≤ Cs)
    (hΛ : ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ ≤ Λ)
    (hF₂ : (eLpNorm ((η₁ - η₂ : LInfR3 X) : R3 → ℂ) 2
      ((volume : Measure R3).restrict X)).toReal ≤ F₂)
    {K₁ K₂ : ℝ} (hK₁ : k / Real.pi ≤ K₁) (hK₂ : k / Real.pi ≤ K₂)
    {ω α S_H : ℝ} (hα : 0 < α) (hSH : 0 ≤ S_H) (hω0 : 0 < ω) (hω1 : ω < 1)
    (hωs : ω ≤ Real.exp (-(2 * (3 * (R + 2 * ((L - 2 * R) / 8))) *
      (L * k ^ 2 * M / Real.pi))))
    (hΩ : Real.exp (3 * (R + 2 * ((L - 2 * R) / 8)) *
        (Real.pi * ((Real.log (1 / ω))⁻¹) ^ (-(2 / (2 * α + 3))))) *
      composedModulus k R ((L - 2 * R) / 8) (shellM₁ hR (shellGap_pos hRL))
        (shellM₂ hR (shellGap_pos hRL)) (shellWaveConst R L) (Cs * (Λ * F₂))
        (Cs * (2 * M * boxWaveConst X L)) |4 * Real.pi * δ / k ^ 2| K₁ K₂ ≤ ω)
    (hsob_int : Integrable
      (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2) :
    ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
      (Real.sqrt (4 * Real.pi / 3) *
          (1 + 2 * (3 * (R + 2 * ((L - 2 * R) / 8))) *
            (6 * L ^ 3 * M * (L * k ^ 2 * M / Real.pi))) + S_H) *
        ((Real.log (1 / ω))⁻¹) ^ (2 * α / (2 * α + 3)) := by
  have hL : 0 < L := by linarith
  have hd := shellGap_pos hRL
  have hc : 0 < 3 * (R + 2 * ((L - 2 * R) / 8)) := by positivity
  have hΦ₁ := noisyDualRunge hk hR hXsub η₁
    hunit₁
    (fun ξ s => cgoVec2 ξ k s) (fun ξ s => cdot_cgoVec2_self ξ k s)
    (fun ξ _ hs => admissible_cgoVec2 ξ k hs) hL hRL
  have hΦ₂ := noisyDualRunge hk hR hXsub η₂
    hunit₂
    (fun ξ s => cgoVec1Neg ξ k s) (fun ξ s => cdot_cgoVec1Neg_self ξ k s)
    (fun ξ _ hs => admissible_cgoVec1Neg ξ k hs) hL hRL
  have hm₁ : 0 ≤ shellM₁ hR hd := (norm_nonneg _).trans (norm_fderiv_shellCutoff_le hR hd 0)
  have hm₂ : 0 ≤ shellM₂ hR hd := (norm_nonneg _).trans (norm_laplacian_shellCutoff_le hR hd 0)
  have hCS₁0 := sourceMassConst_nonneg k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)
  have hCS₂0 := sourceMassConst_nonneg k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)
  have hF0 : 0 ≤ (eLpNorm ((η₁ - η₂ : LInfR3 X) : R3 → ℂ) 2
      ((volume : Measure R3).restrict X)).toReal := ENNReal.toReal_nonneg
  have hVX := boxWaveConst_nonneg X L
  have hfM : ‖η₁ - η₂‖ ≤ 2 * M := (norm_sub_le η₁ η₂).trans (by linarith)
  have hc₁ : sourceMassConst k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) *
      |‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ *
        (eLpNorm ((η₁ - η₂ : LInfR3 X) : R3 → ℂ) 2
          ((volume : Measure R3).restrict X)).toReal| ≤ Cs * (Λ * F₂) := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul hCS₁ (mul_le_mul hΛ hF₂ hF0 ((norm_nonneg _).trans hΛ)) (by positivity)
      (hCS₁0.trans hCS₁)
  have hc₂ : sourceMassConst k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) *
      (‖η₁ - η₂‖ * boxWaveConst X L) ≤ Cs * (2 * M * boxWaveConst X L) :=
    mul_le_mul hCS₂ (mul_le_mul_of_nonneg_right hfM hVX) (by positivity) (hCS₂0.trans hCS₂)
  refine norm_sub_le_log_of_noisy_farField_active hk hX hR hXsub η₁ η₂ hunit₁ hunit₂ hM₁ hM₂
    hdata
    hRL hΦ₁ hΦ₂ zero_le_one hc hα hSH hω0 hω1 hωs ?_ hsob_int hsob_le
  intro ξ s hs hsM hξ
  refine (composed_noisyDualRungeModulus_le hk hR hXsub η₁ η₂ hM₁ hM₂ hL hRL _ _ ξ hs hsM
    hK₁ hK₂).trans ?_
  have hmono := composedModulus_mono hk hR.le ((L - 2 * R) / 8) hm₁ hm₂
    (shellWaveConst_nonneg R L) (c₁ := sourceMassConst k hX hR hXsub
      (lInfToSupportedL2 hX hR hXsub η₁) *
      |‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ *
        (eLpNorm ((η₁ - η₂ : LInfR3 X) : R3 → ℂ) 2 ((volume : Measure R3).restrict X)).toReal|)
    (c₂ := sourceMassConst k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) *
      (‖η₁ - η₂‖ * boxWaveConst X L)) (by positivity) hc₁ (by positivity) hc₂ (abs_nonneg _)
    (le_refl |4 * Real.pi * δ / k ^ 2|) hK₁ hK₂
  have hΩ0 := composedModulus_nonneg hk hR.le ((L - 2 * R) / 8) hm₁ hm₂
    (shellWaveConst_nonneg R L) (c₁ := sourceMassConst k hX hR hXsub
      (lInfToSupportedL2 hX hR hXsub η₁) *
      |‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ *
        (eLpNorm ((η₁ - η₂ : LInfR3 X) : R3 → ℂ) 2 ((volume : Measure R3).restrict X)).toReal|)
    (c₂ := sourceMassConst k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) *
      (‖η₁ - η₂‖ * boxWaveConst X L)) (by positivity) (by positivity)
    (abs_nonneg (4 * Real.pi * δ / k ^ 2)) K₁ K₂
  have hξ' : 3 * (R + 2 * ((L - 2 * R) / 8)) * (‖ξ‖ / 2) ≤ 3 * (R + 2 * ((L - 2 * R) / 8)) *
      (Real.pi * ((Real.log (1 / ω))⁻¹) ^ (-(2 / (2 * α + 3)))) :=
    mul_le_mul_of_nonneg_left (by linarith) hc.le
  rw [one_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  calc _ ≤ Real.exp (3 * (R + 2 * ((L - 2 * R) / 8)) *
        (Real.pi * ((Real.log (1 / ω))⁻¹) ^ (-(2 / (2 * α + 3))))) *
      composedModulus k R ((L - 2 * R) / 8) (shellM₁ hR (shellGap_pos hRL))
        (shellM₂ hR (shellGap_pos hRL)) (shellWaveConst R L) (Cs * (Λ * F₂))
        (Cs * (2 * M * boxWaveConst X L)) |4 * Real.pi * δ / k ^ 2| K₁ K₂ :=
        mul_le_mul (Real.exp_le_exp.2 hξ') hmono hΩ0 (Real.exp_pos _).le
    _ ≤ ω := hΩ

/-- Non-resonance of `η ∈ L^∞(X)` at `k`: `1 - V_k η` is invertible on `L^∞(X)`. -/
def NonResonant (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) : Prop :=
  IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η))

/-- **Noisy plane-wave stability with an explicit logarithmic rate for active contrasts (3D, every
`k > 0`).** On the class `‖ηⱼ‖_∞ ≤ M`, `1 - V_k ηⱼ` invertible, `‖(1 - V_k ηⱼ)⁻¹‖ ≤ Λ`, `H^α`
bound `S_H`, for every `γ > 0` there is `δ₀ > 0` (depending only on
`k, X, R, L, M, Λ, α, S_H, γ`)
such that plane-wave far fields within `0 < δ < δ₀` give
`‖1_X (η₁ - η₂)‖_{L²} ≤ rateConst · (log (k²/(4πδ)))^{-θ/(1+γ)²}`. No sign condition on `Im ηⱼ`.
The proof is that of `NoisyStabilityExplicitRate3D.norm_sub_le_rate_of_noisy_farField`. -/
theorem norm_sub_le_rate_of_noisy_farField_active {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {L : ℝ} (hRL : 2 * R < L) {M Λ α S_H γ : ℝ} (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) (hα : 0 < α)
    (hSH : 0 ≤ S_H) (hγ : 0 < γ) :
    ∃ δ₀ > 0, ∀ η₁ η₂ : LInfR3 X,
      NonResonant k hX hR hXsub η₁ →
      NonResonant k hX hR hXsub η₂ →
      ‖η₁‖ ≤ M → ‖η₂‖ ≤ M →
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)‖ ≤ Λ →
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ ≤ Λ →
      Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume →
      ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2 →
      ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      (∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
        ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
          farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) →
      ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
        rateConst k R L M S_H α γ *
          Real.log (k ^ 2 / (4 * Real.pi * δ)) ^ (-rateExponent α γ) := by
  have hd := shellGap_pos hRL
  obtain ⟨hμ, hμγ⟩ := cutScale_spec hk hR.le hd.le hγ
  have hb := cutDecay_pos hk hR.le hRL hγ
  have hm₁ : 0 ≤ shellM₁ hR hd := (norm_nonneg _).trans (norm_fderiv_shellCutoff_le hR hd 0)
  have hm₂ : 0 ≤ shellM₂ hR hd := (norm_nonneg _).trans (norm_laplacian_shellCutoff_le hR hd 0)
  have hCs := classSourceMass_nonneg k hX hR hXsub hM hΛ
  have hF : 0 ≤ (volume X).toReal ^ (1 / 2 : ℝ) * (2 * M) := by positivity
  have hVX := boxWaveConst_nonneg X L
  have hκ : 2 / (2 * α + 3) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨δ₀, hδ₀, hδ⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1
    ((tendsto_log_dataLevel hk).eventually (eventually_rate_conditions (μ := cutScale k R
      ((L - 2 * R) / 8) γ) (c := 3 * (R + 2 * ((L - 2 * R) / 8)))
      (D₁ := stepConst k ((L - 2 * R) / 8) (shellM₁ hR hd) (shellM₂ hR hd) (shellWaveConst R L)
        (classSourceMass k hX hR hXsub M Λ * (Λ * ((volume X).toReal ^ (1 / 2 : ℝ) * (2 * M)))))
      (D₂ := stepConst k ((L - 2 * R) / 8) (shellM₁ hR hd) (shellM₂ hR hd) (shellWaveConst R L)
        (classSourceMass k hX hR hXsub M Λ * (2 * M * boxWaveConst X L)))
      (s₀ := 2 * (3 * (R + 2 * ((L - 2 * R) / 8))) * (L * k ^ 2 * M / Real.pi)) hb hγ hμ hκ))
  refine ⟨δ₀, hδ₀, ?_⟩
  intro η₁ η₂ hunit₁ hunit₂ hM₁ hM₂ hΛ₁ hΛ₂ hsob_int hsob_le δ hδ0 hδδ hdata
  obtain ⟨hℓ0, ht₁0, hu₁, hD₁, ht₂0, hu₂, hT1, hTs, hT⟩ := hδ ⟨hδ0, hδδ⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log (k ^ 2 / (4 * Real.pi * δ)) := ⟨_, rfl⟩
  rw [← hℓ] at hℓ0 ht₁0 hu₁ hD₁ ht₂0 hu₂ hT1 hTs hT ⊢
  obtain ⟨T, hTd⟩ : ∃ T, T = levelT (cutDecay k R L γ) (1 / (1 + γ)) ℓ := ⟨_, rfl⟩
  rw [← hTd] at hT1 hTs hT
  have hT0 : 0 < T := by linarith
  have hβγ : 1 / (1 + γ) * (1 + γ) = 1 := one_div_mul_cancel (by linarith)
  -- the data level is exactly `exp(-t₁^{1+γ})`
  have hε : |4 * Real.pi * δ / k ^ 2| ≤ Real.exp (-(ℓ ^ (1 / (1 + γ))) ^ (1 + γ)) := by
    rw [← Real.rpow_mul hℓ0.le, hβγ, Real.rpow_one, hℓ, Real.exp_neg,
      Real.exp_log (by positivity), abs_of_nonneg (by positivity), inv_div]
  -- the inner level feeds the outer cut
  have hlink : stepConst k ((L - 2 * R) / 8) (shellM₁ hR hd) (shellM₂ hR hd) (shellWaveConst R L)
        (classSourceMass k hX hR hXsub M Λ * (Λ * ((volume X).toReal ^ (1 / 2 : ℝ) * (2 * M)))) *
        Real.exp (-((L - 2 * R) / 8 * k / (8 * cutScale k R ((L - 2 * R) / 8) γ) *
          ℓ ^ (1 / (1 + γ)))) ≤
      Real.exp (-((cutDecay k R L γ / 2 * ℓ ^ (1 / (1 + γ))) ^ (1 / (1 + γ))) ^ (1 + γ)) := by
    rw [← Real.rpow_mul (by positivity), hβγ, Real.rpow_one]
    calc _ ≤ Real.exp (cutDecay k R L γ / 2 * ℓ ^ (1 / (1 + γ))) *
          Real.exp (-(cutDecay k R L γ * ℓ ^ (1 / (1 + γ)))) :=
          mul_le_mul_of_nonneg_right hD₁ (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hΩ := composedModulus_le_exp hk hR.le hm₁ hm₂ (shellWaveConst_nonneg R L)
    (mul_nonneg hCs (mul_nonneg hΛ hF))
    (c₂ := classSourceMass k hX hR hXsub M Λ * (2 * M * boxWaveConst X L))
    (mul_nonneg hCs (by positivity)) hγ hμ hμγ ht₁0 hu₁
    (abs_nonneg _) hε ht₂0 hu₂ hlink
  have hlogω : Real.log (1 / Real.exp (-T)) = T := by
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have hb2T : cutDecay k R L γ * (cutDecay k R L γ / 2 * ℓ ^ (1 / (1 + γ))) ^ (1 / (1 + γ)) =
      2 * T := by rw [hTd, levelT]; ring
  have hmain := norm_sub_le_log_of_noisy_farField_fixedCuts_active hk hX hR hXsub η₁ η₂
    hunit₁ hunit₂ hM₁ hM₂
    hdata hRL (sourceMassConst_le_classSourceMass k hX hR hXsub η₁ hM₁ hΛ₁)
    (sourceMassConst_le_classSourceMass k hX hR hXsub η₂ hM₂ hΛ₂) hΛ₂
    (toReal_eLpNorm_sub_le hXsub η₁ η₂ hM₁ hM₂) (le_cutAt hk hu₁) (le_cutAt hk hu₂) hα hSH
    (Real.exp_pos (-T)) (Real.exp_lt_one_iff.2 (by linarith))
    (Real.exp_le_exp.2 (by linarith)) ?_ hsob_int hsob_le
  · refine hmain.trans_eq ?_
    rw [hlogω, Real.inv_rpow hT0.le, ← Real.rpow_neg hT0.le, hTd,
      levelT_rpow_neg hb hℓ0.le, rateConst, rateExponent]
    ring_nf
  · rw [hlogω, Real.inv_rpow hT0.le, Real.rpow_neg hT0.le, inv_inv]
    calc _ ≤ Real.exp (3 * (R + 2 * ((L - 2 * R) / 8)) * (Real.pi * T ^ (2 / (2 * α + 3)))) *
          (stepConst k ((L - 2 * R) / 8) (shellM₁ hR hd) (shellM₂ hR hd) (shellWaveConst R L)
            (classSourceMass k hX hR hXsub M Λ * (2 * M * boxWaveConst X L)) *
            Real.exp (-((L - 2 * R) / 8 * k / (8 * cutScale k R ((L - 2 * R) / 8) γ) *
              (cutDecay k R L γ / 2 * ℓ ^ (1 / (1 + γ))) ^ (1 / (1 + γ))))) :=
          mul_le_mul_of_nonneg_left hΩ (Real.exp_pos _).le
      _ = stepConst k ((L - 2 * R) / 8) (shellM₁ hR hd) (shellM₂ hR hd) (shellWaveConst R L)
            (classSourceMass k hX hR hXsub M Λ * (2 * M * boxWaveConst X L)) *
            Real.exp (3 * (R + 2 * ((L - 2 * R) / 8)) * (Real.pi * T ^ (2 / (2 * α + 3)))) *
          Real.exp (-(2 * T)) := by
          rw [← hb2T, cutDecay]; ring
      _ ≤ Real.exp T * Real.exp (-(2 * T)) :=
          mul_le_mul_of_nonneg_right hT (Real.exp_pos _).le
      _ = Real.exp (-T) := by rw [← Real.exp_add]; ring_nf

end ActiveStability

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D
open MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D
open MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D
open MathlibExt.Analysis.Scattering.NovikovFarFieldExplicitWeights3D
open MathlibExt.Analysis.Scattering.NovikovExplicitWeightsDecomposition3D
open MathlibExt.Analysis.Scattering.YukawaAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzVolumeNearFieldBound
open MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D
open MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D
open MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D
open MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D
open MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D
open MathlibExt.Analysis.Scattering.NovikovHEquation3D
open MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D
open MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D
open MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature
open MathlibExt.Analysis.Scattering.NoisyDataPair3D
open MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D
open MathlibExt.Analysis.Scattering.NoisyHEquationInverseBound3D
open MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D
open MathlibExt.Analysis.Scattering.ExplicitResolventBound3D
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
open MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D
open MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D
open MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D
open MathlibExt.Analysis.Scattering.NoisyFaceConstantsExplicit3D
open MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D
open MathlibExt.Analysis.Scattering.ForwardFieldUniformBandL23DND
open MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND
open MathlibExt.Analysis.Scattering.NoisyDataOnlyActiveBand3D
open MathlibExt.Analysis.Scattering.NoisyStabilityExplicitRate3D

/-! ### Section 2 (a): the data-only chain at an arbitrary resolvent level `Λ` -/

section DataOnly

/-- The slope `c₀(k, R) = 4 √2 k² √(R/2π) √|B_R|` of the linear lower bound
`c₀ M ≤ Λ(k, R, M)` for #808's explicit constant. -/
def resolventSlope (k R : ℝ) : ℝ :=
  4 * Real.sqrt 2 * (k ^ 2 * Real.sqrt (R / (2 * Real.pi))) * Real.sqrt (ballVol R)

theorem resolventSlope_pos {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) :
    0 < resolventSlope k R := by
  have := Real.pi_pos
  have h1 : 0 < Real.sqrt (R / (2 * Real.pi)) := Real.sqrt_pos.2 (by positivity)
  have h2 : 0 < Real.sqrt (ballVol R) := Real.sqrt_pos.2 (by unfold ballVol; positivity)
  have h3 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  unfold resolventSlope
  positivity

/-- **`Λ(k, R, M) ≥ c₀(k, R) M`:** #808's explicit constant grows at least linearly in `M`
(`Λ = c⁻¹ ≥ 4a + 1`, `a ≥ κ √2 √|B_R|`, `κ = k² √(R/2π) M`). -/
theorem resolventSlope_mul_le_explicitResolventBound {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R)
    {M : ℝ} (hM : 0 ≤ M) : resolventSlope k R * M ≤ explicitResolventBound k hR M := by
  have hc := lowerConst_pos hk hR hM
  have hle : lowerConst k hR M ≤ 1 / (4 * linA k R M + 1) := min_le_left _ _
  have ha := one_le_linA (k := k) (R := R) hM
  have hinv : 4 * linA k R M + 1 ≤ explicitResolventBound k hR M := by
    unfold explicitResolventBound
    rw [le_inv_comm₀ (by positivity) hc, ← one_div]
    exact hle
  have hZ : 0 ≤ couplingZ k R M * (k ^ 2 * M) :=
    mul_nonneg (couplingZ_nonneg k R hM) (by positivity)
  have heq : resolventSlope k R * M = 4 * (kappa k R M * Real.sqrt 2 * Real.sqrt (ballVol R)) := by
    unfold resolventSlope kappa; ring
  have hlin : 4 * linA k R M + 1 = 4 * (kappa k R M * Real.sqrt 2 * Real.sqrt (ballVol R)) +
      4 * (couplingZ k R M * (k ^ 2 * M)) + 5 := by
    unfold linA; ring
  linarith

/-- **The a priori mass of the resolvent level `Λ`:** `M_Λ = max M (Λ / c₀(k, R))`. -/
def massOf (k R M Λ : ℝ) : ℝ := max M (Λ / resolventSlope k R)

theorem le_massOf (k R M Λ : ℝ) : M ≤ massOf k R M Λ := le_max_left _ _

theorem massOf_nonneg (k R : ℝ) {M : ℝ} (hM : 0 ≤ M) (Λ : ℝ) : 0 ≤ massOf k R M Λ :=
  hM.trans (le_massOf k R M Λ)

/-- **Every `Λ` is below #808's constant at the mass `M_Λ`:** `Λ ≤ Λ(k, R, M_Λ)`. -/
theorem le_explicitResolventBound_massOf {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {M : ℝ}
    (hM : 0 ≤ M) (Λ : ℝ) : Λ ≤ explicitResolventBound k hR (massOf k R M Λ) := by
  have hc := resolventSlope_pos hk hR
  refine le_trans ?_ (resolventSlope_mul_le_explicitResolventBound hk hR (massOf_nonneg k R hM Λ))
  calc Λ = resolventSlope k R * (Λ / resolventSlope k R) := by field_simp
    _ ≤ resolventSlope k R * massOf k R M Λ :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hc.le

/-- The resolvent-factor bound at level `Λ`: `physTotalBound` at the mass `M_Λ`. -/
def physTotalBoundOf (k : ℝ) {R : ℝ} (hR : 0 < R) (M Λ : ℝ) (X : Set R3) : ℝ :=
  physTotalBound k hR (massOf k R M Λ) X

/-- The explicit rate at level `Λ`: #849's `ω` at the mass `M_Λ`. -/
def omegaOf (k a R : ℝ) (hR : 0 < R) (M Λ : ℝ) (X : Set R3) (L r Cχ : ℝ) (ξ₀ : R3) (δ : ℝ) :
    ℝ :=
  omega k a R hR (massOf k R M Λ) X L r Cχ ξ₀ δ

/-- **The data-only map at level `Λ`:** #849's map at the mass `M_Λ`. It is computed from
`k, a, R, M, Λ, X, L, χ, ξ₀, δ` and the data `A` only. -/
def dataReconOf (k a R : ℝ) (hR : 0 < R) (M Λ : ℝ) (X : Set R3) {L : ℝ} (hL : 0 < L)
    (χ : R3 → ℂ) (ξ₀ : R3) {δ : ℝ} (hs : 0 < choiceT δ) (A : R3 → R3 → ℂ) : ℂ :=
  dataRecon k a hL χ ξ₀ hs (choiceT δ ^ 2)
    (trueHBound R L (massOf k R M Λ) X (cgoVec2 ξ₀ k (choiceT δ)) (choiceT δ ^ 2))
    (trueResid k a R hR (massOf k R M Λ) X hL χ ξ₀ hs (choiceT δ ^ 2)
      (noiseErr k R hR (massOf k R M Λ) X (dirBound k (choiceT δ ^ 2) ξ₀ (choiceT δ)) δ))
    (uniformCut k (dirBound k (choiceT δ ^ 2) ξ₀ (choiceT δ)) δ) A

/-- `‖U₀‖ ≤ physTotalBoundOf Λ` for every non-resonant `η` with `‖η‖_∞ ≤ M` and
`‖(1 - V_k η)⁻¹‖ ≤ Λ`, at every `k > 0`, with no sign condition. -/
theorem norm_physTotalCLM_le_physTotalBoundOf {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M Λ : ℝ}
    (hM : 0 ≤ M) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (hΛ : ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ ≤ Λ) (hηM : ‖η‖ ≤ M) :
    ‖physTotalCLM k hX hR hXsub η hunit‖ ≤ physTotalBoundOf k hR M Λ X :=
  norm_physTotalCLM_le_of_lsResolvent hk hX hR hXsub (massOf_nonneg k R hM Λ) η
    (hηM.trans (le_massOf k R M Λ)) hunit (hΛ.trans (le_explicitResolventBound_massOf hk hR hM Λ))

/-- **HEADLINE (a), data-only.** For every `k > 0`, every `η ∈ L^∞(X)` (active, passive or mixed)
with `1 - V_k η` invertible, `‖(1 - V_k η)⁻¹‖ ≤ Λ` (any `Λ`) and `‖η‖_∞ ≤ M`, and measurable data
`A` within `δ` of its far field: `|dataRecon_Λ(A) - 𝓕(1_X η)(ξ₀/2π)| ≤ ω_Λ(δ)` once
`t(δ) ≥ t₀(k, L, M_Λ)`. -/
theorem norm_dataReconOf_sub_fourier_le_omegaOf {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M Λ : ℝ}
    (hM : 0 ≤ M) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (hΛ : ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ ≤ Λ)
    (hηM : ‖η‖ ≤ M) (ξ₀ : R3) {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r)
    (hrL : r < L / 2) {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    {Cχ : ℝ} (hΔ : ∀ y, ‖Δ χ y‖ ≤ Cχ) (hD : ∀ j y, ‖dirDeriv e3 j χ y‖ ≤ Cχ)
    {A : R3 → R3 → ℂ} (hAm : Measurable (Function.uncurry A)) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (ht : choiceT₀ k L (massOf k R M Λ) ≤ choiceT δ)
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ) :
    ∃ hs : 0 < choiceT δ,
      ‖dataReconOf k a R hR M Λ X hL χ ξ₀ hs A - 𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
        omegaOf k a R hR M Λ X L r Cχ ξ₀ δ :=
  norm_dataRecon_sub_fourier_le_omega_of_resolvent hk hX hR hXsub (massOf_nonneg k R hM Λ) η
    hunit (norm_physTotalCLM_le_physTotalBoundOf hk hX hR hXsub hM η hunit hΛ hηM)
    (hηM.trans (le_massOf k R M Λ)) ξ₀ hL hRL hr hrL hχ hχc hχs hχa hRa hΔ hD hAm hδ hδ1 ht hA

/-- **CAPSTONE (a).** Fix `R, M, Λ`, a cutoff `χ` (`|Δχ|, |∂χ| ≤ Cχ`, `χ = 1` on the cube of side
`a > 10R`) and ANY `k > 0`. Then `ω_Λ(δ) → 0` as `δ → 0⁺`, and for every non-resonant
`η ∈ L^∞(X)` with `‖(1 - V_k η)⁻¹‖ ≤ Λ`, `‖η‖_∞ ≤ M` (no sign condition) and every measurable `A`
within `δ` of its far field (`t(δ) ≥ t₀`), the data-only map is within `ω_Λ(δ)` of
`𝓕(1_X η)(ξ₀/2π)`. -/
theorem noisy_dataOnly_active_3D {X : Set R3} {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M Λ : ℝ} (hM : 0 ≤ M) (ξ₀ : R3)
    {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (h10 : 10 * R < a)
    {Cχ : ℝ} (hCχ : 0 ≤ Cχ) (hΔ : ∀ y, ‖Δ χ y‖ ≤ Cχ) (hD : ∀ j y, ‖dirDeriv e3 j χ y‖ ≤ Cχ) :
    Tendsto (omegaOf k a R hR M Λ X L r Cχ ξ₀) (𝓝[>] 0) (𝓝 0) ∧
      ∀ η : LInfR3 X,
        IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)) →
        ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ ≤ Λ → ‖η‖ ≤ M →
        ∀ A : R3 → R3 → ℂ, Measurable (Function.uncurry A) → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          choiceT₀ k L (massOf k R M Λ) ≤ choiceT δ →
          (∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
            ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ) →
          ∃ hs : 0 < choiceT δ,
            ‖dataReconOf k a R hR M Λ X hL χ ξ₀ hs A -
                𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
              omegaOf k a R hR M Λ X L r Cχ ξ₀ δ := by
  have hRa : 2 * R < a := by linarith
  refine ⟨tendsto_omega hk hR (massOf_nonneg k R hM Λ) X hL hr.le hCχ ξ₀ h10,
    fun η hunit hΛ hηM A hAm δ hδ hδ1 ht hA => ?_⟩
  exact norm_dataReconOf_sub_fourier_le_omegaOf hk hX hR hXsub hM η hunit hΛ hηM ξ₀ hL hRL hr
    hrL hχ hχc hχs hχa hRa hΔ hD hAm hδ hδ1 ht hA

end DataOnly

/-! ### Section 3 (b): the uniform resolvent ball around a non-resonant `(k, η₀)` -/

section Ball

/-- **Perturbation of an invertible operator.** If `A` is invertible and
`‖A⁻¹‖ ‖B‖ ≤ 1/2`, then `A - B` is invertible and `‖(A - B)⁻¹‖ ≤ 2 ‖A⁻¹‖`. -/
theorem isUnit_sub_and_norm_inverse_le_two_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {A B : E →L[ℂ] E} (hA : IsUnit A)
    (hB : ‖Ring.inverse A‖ * ‖B‖ ≤ 1 / 2) :
    IsUnit (A - B) ∧ ‖Ring.inverse (A - B)‖ ≤ 2 * ‖Ring.inverse A‖ := by
  set T := Ring.inverse A with hTdef
  have hAT : A * T = 1 := Ring.mul_inverse_cancel A hA
  have hTA : T * A = 1 := Ring.inverse_mul_cancel A hA
  have hTB : ‖T * B‖ < 1 := (norm_mul_le T B).trans_lt (by linarith)
  have hfac : A - B = A * (1 - T * B) := by
    rw [mul_sub, mul_one, ← mul_assoc, hAT, one_mul]
  have hunit : IsUnit (A - B) := by
    rw [hfac]; exact hA.mul (Units.oneSub (T * B) hTB).isUnit
  refine ⟨hunit, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_⟩
  set x := Ring.inverse (A - B) y
  have hx : (A - B) x = y := by
    have h := Ring.mul_inverse_cancel (A - B) hunit
    exact congrArg (fun S : E →L[ℂ] E => S y) h
  have hAx : A x = y + B x := by
    have h : (A - B) x = A x - B x := by simp
    rw [← hx, h]; abel
  have hTAx : T (A x) = x := by
    have h := congrArg (fun S : E →L[ℂ] E => S x) hTA
    simpa using h
  have h1 : ‖x‖ ≤ ‖T‖ * (‖y‖ + ‖B‖ * ‖x‖) := by
    calc ‖x‖ = ‖T (A x)‖ := by rw [hTAx]
      _ ≤ ‖T‖ * ‖A x‖ := T.le_opNorm _
      _ ≤ ‖T‖ * (‖y‖ + ‖B‖ * ‖x‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg T)
        rw [hAx]
        exact (norm_add_le _ _).trans (add_le_add le_rfl (B.le_opNorm x))
  have h3 := mul_le_mul_of_nonneg_right hB (norm_nonneg x)
  have h4 : ‖T‖ * (‖y‖ + ‖B‖ * ‖x‖) = ‖T‖ * ‖y‖ + ‖T‖ * ‖B‖ * ‖x‖ := by ring
  linarith

/-- The Lipschitz constant `c(k, R) = k² √(R/2π) √(4πR³/3)` of `η ↦ V_k η` on `L^∞(X)`. -/
def contrastLip (k R : ℝ) : ℝ :=
  k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3)

theorem contrastLip_nonneg (k R : ℝ) : 0 ≤ contrastLip k R := by
  unfold contrastLip; positivity

/-- `‖V_k η - V_k η₀‖ ≤ c(k, R) ‖η - η₀‖_∞`. -/
theorem norm_helmholtzVolumeBilin_sub_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η η₀ : LInfR3 X) :
    ‖helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) -
        helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀)‖ ≤
      contrastLip k R * ‖η - η₀‖ := by
  rw [← map_sub, ← map_sub]
  calc _ ≤ ‖helmholtzVolumeBilin k hX hR hXsub‖ * ‖lInfToSupportedL2 hX hR hXsub (η - η₀)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (k ^ 2 * Real.sqrt (R / (2 * Real.pi))) *
        (Real.sqrt (4 * Real.pi / 3 * R ^ 3) * ‖η - η₀‖) :=
        mul_le_mul (norm_helmholtzVolumeBilin_le k hX hR hXsub)
          (BornCGOHybridTomography3D.norm_lInfToSupportedL2_apply_le hX hR hXsub _)
          (norm_nonneg _) (by positivity)
    _ = contrastLip k R * ‖η - η₀‖ := by unfold contrastLip; ring

/-- `Λ₀(k, η₀) = ‖(1 - V_k η₀)⁻¹‖_{L^∞(X) → L^∞(X)}`. -/
def resolventNorm (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η₀ : LInfR3 X) : ℝ :=
  ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀)‖

theorem resolventNorm_nonneg (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η₀ : LInfR3 X) :
    0 ≤ resolventNorm k hX hR hXsub η₀ :=
  norm_nonneg _

/-- **The explicit contrast radius** `r(k, R, Λ₀) = (2 c(k, R) Λ₀ + 1)⁻¹`. -/
def contrastRadius (k R Λ₀ : ℝ) : ℝ := (2 * contrastLip k R * Λ₀ + 1)⁻¹

theorem contrastRadius_pos (k R : ℝ) {Λ₀ : ℝ} (hΛ₀ : 0 ≤ Λ₀) : 0 < contrastRadius k R Λ₀ := by
  have := contrastLip_nonneg k R
  unfold contrastRadius; positivity

/-- The radius of the uniform ball around `η₀`: `r(k, R, Λ₀(k, η₀))`. -/
def ballRadius (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η₀ : LInfR3 X) : ℝ :=
  contrastRadius k R (resolventNorm k hX hR hXsub η₀)

/-- The a priori `L^∞` bound on the ball around `η₀`: `‖η₀‖ + r`. -/
def ballMass (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η₀ : LInfR3 X) : ℝ :=
  ‖η₀‖ + ballRadius k hX hR hXsub η₀

theorem ballMass_nonneg (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η₀ : LInfR3 X) :
    0 ≤ ballMass k hX hR hXsub η₀ :=
  add_nonneg (norm_nonneg _)
    (contrastRadius_pos k R (resolventNorm_nonneg k hX hR hXsub η₀)).le

theorem norm_le_ballMass {k : ℝ} {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {η₀ η : LInfR3 X}
    (hη : ‖η - η₀‖ ≤ ballRadius k hX hR hXsub η₀) : ‖η‖ ≤ ballMass k hX hR hXsub η₀ := by
  have h : ‖η‖ ≤ ‖η₀‖ + ‖η - η₀‖ := by
    calc ‖η‖ = ‖η₀ + (η - η₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖η₀‖ + ‖η - η₀‖ := norm_add_le _ _
  unfold ballMass; linarith

/-- **HEADLINE (b), contrast ball.** If `1 - V_k η₀` is invertible (any `k`, any sign of
`Im η₀`), then for every `η` with `‖η - η₀‖_∞ ≤ r = (2 c Λ₀ + 1)⁻¹`, `1 - V_k η` is invertible
and `‖(1 - V_k η)⁻¹‖ ≤ 2 ‖(1 - V_k η₀)⁻¹‖`. -/
theorem isUnit_and_norm_lsResolvent_le_of_norm_sub_le {k : ℝ} {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (η₀ η : LInfR3 X)
    (hunit₀ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀)))
    (hη : ‖η - η₀‖ ≤ ballRadius k hX hR hXsub η₀) :
    IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)) ∧
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ ≤
        2 * resolventNorm k hX hR hXsub η₀ := by
  have hc := contrastLip_nonneg k R
  have hΛ0 := resolventNorm_nonneg k hX hR hXsub η₀
  have hpos : 0 < 2 * contrastLip k R * resolventNorm k hX hR hXsub η₀ + 1 := by positivity
  have hd := norm_nonneg (η - η₀)
  have h2 : ‖η - η₀‖ * (2 * contrastLip k R * resolventNorm k hX hR hXsub η₀ + 1) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hη hpos.le
    rwa [ballRadius, contrastRadius, inv_mul_cancel₀ hpos.ne'] at h
  have hB := norm_helmholtzVolumeBilin_sub_le k hX hR hXsub η η₀
  have h3 := mul_le_mul_of_nonneg_left hB hΛ0
  have hsmall : resolventNorm k hX hR hXsub η₀ *
      ‖helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) -
        helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀)‖ ≤ 1 / 2 := by
    have h4 : ‖η - η₀‖ * (2 * contrastLip k R * resolventNorm k hX hR hXsub η₀ + 1) =
        2 * (resolventNorm k hX hR hXsub η₀ * (contrastLip k R * ‖η - η₀‖)) + ‖η - η₀‖ := by
      ring
    linarith
  have h := isUnit_sub_and_norm_inverse_le_two_mul hunit₀ hsmall
  rwa [sub_sub_sub_cancel_right] at h

/-- **Neighbourhood in frequency and contrast.** If `1 - V_{k₀} η₀` is invertible, then for all
`(k, η)` near `(k₀, η₀)` in `ℝ × L^∞(X)`, `1 - V_k η` is invertible and
`‖(1 - V_k η)⁻¹‖ ≤ 2 ‖(1 - V_{k₀} η₀)⁻¹‖` (continuity of `k ↦ V_k`, #795). -/
theorem eventually_isUnit_and_norm_lsResolvent_le {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {k₀ : ℝ} (η₀ : LInfR3 X)
    (hunit₀ :
      IsUnit (1 - helmholtzVolumeBilin k₀ hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀))) :
    ∀ᶠ p : ℝ × LInfR3 X in 𝓝 (k₀, η₀),
      IsUnit (1 - helmholtzVolumeBilin p.1 hX hR hXsub (lInfToSupportedL2 hX hR hXsub p.2)) ∧
        ‖lsResolvent p.1 hX hR hXsub (lInfToSupportedL2 hX hR hXsub p.2)‖ ≤
          2 * resolventNorm k₀ hX hR hXsub η₀ := by
  have hc : Continuous fun p : ℝ × LInfR3 X =>
      helmholtzVolumeBilin p.1 hX hR hXsub (lInfToSupportedL2 hX hR hXsub p.2) :=
    ((continuous_helmholtzVolumeBilin hX hR hXsub).comp continuous_fst).clm_apply
      ((lInfToSupportedL2 hX hR hXsub).continuous.comp continuous_snd)
  have hlim : Tendsto (fun p : ℝ × LInfR3 X => resolventNorm k₀ hX hR hXsub η₀ *
      ‖helmholtzVolumeBilin p.1 hX hR hXsub (lInfToSupportedL2 hX hR hXsub p.2) -
        helmholtzVolumeBilin k₀ hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀)‖)
      (𝓝 (k₀, η₀)) (𝓝 0) := by
    have h := (tendsto_iff_norm_sub_tendsto_zero.1 (hc.tendsto (k₀, η₀))).const_mul
      (resolventNorm k₀ hX hR hXsub η₀)
    rwa [mul_zero] at h
  filter_upwards [hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with p hp
  have h := isUnit_sub_and_norm_inverse_le_two_mul hunit₀ hp
  rwa [sub_sub_sub_cancel_right] at h

/-- Off the real Fredholm resonance set of #782, `1 - V_k η₀` is invertible. -/
theorem isUnit_of_not_mem_realResonanceSet {k : ℝ} {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η₀ : LInfR3 X)
    (hres : k ∉ realResonanceSet hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀)) :
    IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀)) :=
  not_not.mp hres

/-- **Uniform noisy stability on the active ball (b).** For any `k > 0` off the real resonance
set of `η₀` (any sign of `Im η₀`), there is `δ₀ > 0` such that every pair `η₁, η₂` in the ball
`‖ηⱼ - η₀‖_∞ ≤ r(k, R, Λ₀)` satisfies the R6a rate with `M = ‖η₀‖ + r` and `Λ = 2 Λ₀`. -/
theorem noisy_stability_active_ball {X : Set R3} {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η₀ : LInfR3 X)
    (hres : k ∉ realResonanceSet hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀))
    {L : ℝ} (hRL : 2 * R < L) {α S_H γ : ℝ} (hα : 0 < α) (hSH : 0 ≤ S_H) (hγ : 0 < γ) :
    ∃ δ₀ > 0, ∀ η₁ η₂ : LInfR3 X,
      ‖η₁ - η₀‖ ≤ ballRadius k hX hR hXsub η₀ → ‖η₂ - η₀‖ ≤ ballRadius k hX hR hXsub η₀ →
      Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume →
      ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2 →
      ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      (∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
        ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
          farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) →
      ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
        rateConst k R L (ballMass k hX hR hXsub η₀) S_H α γ *
          Real.log (k ^ 2 / (4 * Real.pi * δ)) ^ (-rateExponent α γ) := by
  have hunit₀ := isUnit_of_not_mem_realResonanceSet hX hR hXsub η₀ hres
  obtain ⟨δ₀, hδ₀, hδ⟩ := norm_sub_le_rate_of_noisy_farField_active hk hX hR hXsub hRL
    (ballMass_nonneg k hX hR hXsub η₀)
    (mul_nonneg zero_le_two (resolventNorm_nonneg k hX hR hXsub η₀)) hα hSH hγ
  refine ⟨δ₀, hδ₀, fun η₁ η₂ h₁ h₂ hsi hsl δ hδ0 hδδ hdata => ?_⟩
  obtain ⟨hu₁, hΛ₁⟩ := isUnit_and_norm_lsResolvent_le_of_norm_sub_le hX hR hXsub η₀ η₁ hunit₀ h₁
  obtain ⟨hu₂, hΛ₂⟩ := isUnit_and_norm_lsResolvent_le_of_norm_sub_le hX hR hXsub η₀ η₂ hunit₀ h₂
  exact hδ η₁ η₂ hu₁ hu₂ (norm_le_ballMass hX hR hXsub h₁) (norm_le_ballMass hX hR hXsub h₂)
    hΛ₁ hΛ₂ hsi hsl δ hδ0 hδδ hdata

/-- **Uniform data-only reconstruction on the active ball (b).** For any `k > 0` off the real
resonance set of `η₀`, the data-only map at `M = ‖η₀‖ + r`, `Λ = 2 Λ₀` reconstructs
`𝓕(1_X η)(ξ₀/2π)` within `ω(δ) → 0`, uniformly over the ball `‖η - η₀‖_∞ ≤ r(k, R, Λ₀)`. -/
theorem noisy_dataOnly_active_ball {X : Set R3} {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η₀ : LInfR3 X)
    (hres : k ∉ realResonanceSet hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀)) (ξ₀ : R3)
    {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (h10 : 10 * R < a)
    {Cχ : ℝ} (hCχ : 0 ≤ Cχ) (hΔ : ∀ y, ‖Δ χ y‖ ≤ Cχ) (hD : ∀ j y, ‖dirDeriv e3 j χ y‖ ≤ Cχ) :
    Tendsto (omegaOf k a R hR (ballMass k hX hR hXsub η₀) (2 * resolventNorm k hX hR hXsub η₀)
        X L r Cχ ξ₀) (𝓝[>] 0) (𝓝 0) ∧
      ∀ η : LInfR3 X, ‖η - η₀‖ ≤ ballRadius k hX hR hXsub η₀ →
        ∀ A : R3 → R3 → ℂ, Measurable (Function.uncurry A) → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          choiceT₀ k L (massOf k R (ballMass k hX hR hXsub η₀)
            (2 * resolventNorm k hX hR hXsub η₀)) ≤ choiceT δ →
          (∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
            ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ) →
          ∃ hs : 0 < choiceT δ,
            ‖dataReconOf k a R hR (ballMass k hX hR hXsub η₀)
                (2 * resolventNorm k hX hR hXsub η₀) X hL χ ξ₀ hs A -
                𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
              omegaOf k a R hR (ballMass k hX hR hXsub η₀)
                (2 * resolventNorm k hX hR hXsub η₀) X L r Cχ ξ₀ δ := by
  have hunit₀ := isUnit_of_not_mem_realResonanceSet hX hR hXsub η₀ hres
  obtain ⟨hlim, hrec⟩ := noisy_dataOnly_active_3D hk hX hR hXsub
    (Λ := 2 * resolventNorm k hX hR hXsub η₀) (ballMass_nonneg k hX hR hXsub η₀) ξ₀ hL hRL hr
    hrL hχ hχc hχs hχa h10 hCχ hΔ hD
  refine ⟨hlim, fun η hη A hAm δ hδ hδ1 ht hA => ?_⟩
  obtain ⟨hu, hΛ⟩ := isUnit_and_norm_lsResolvent_le_of_norm_sub_le hX hR hXsub η₀ η hunit₀ hη
  exact hrec η hu hΛ (norm_le_ballMass hX hR hXsub hη) A hAm δ hδ hδ1 ht hA

end Ball

/-! ### Section 4 (c): the closed-form resolvent bound for strictly damped media -/

section Damped

open MathlibExt.Analysis.Scattering.RellichVolumePotential3DND
open MathlibExt.Analysis.Scattering.QuantitativeFarFieldEnergy3D
open MathlibExt.Analysis.Scattering.HomogeneousFarFieldVanishing3DND

/-- **The closed-form damped resolvent bound** `Λ(k, R, M, γ) = 2 + κ² m / γ` with
`κ = k² √(R/2π) M` and `m = M |B_R|`; equal to `2 + 2 k⁴ R⁴ M³ / (3γ)`. -/
def dampedResolventBound (k R M γ : ℝ) : ℝ := 2 + kappa k R M ^ 2 * massBound R M / γ

theorem dampedResolventBound_eq (k : ℝ) {R : ℝ} (hR : 0 ≤ R) (M γ : ℝ) :
    dampedResolventBound k R M γ = 2 + 2 * k ^ 4 * R ^ 4 * M ^ 3 / (3 * γ) := by
  have hπ := Real.pi_pos
  have h : kappa k R M ^ 2 * massBound R M = 2 * k ^ 4 * R ^ 4 * M ^ 3 / 3 := by
    unfold kappa massBound ballVol
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  unfold dampedResolventBound
  rw [h, div_div]

theorem two_le_dampedResolventBound (k : ℝ) {R M γ : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hγ : 0 ≤ γ) : 2 ≤ dampedResolventBound k R M γ := by
  have := massBound_nonneg hR hM
  unfold dampedResolventBound
  have : 0 ≤ kappa k R M ^ 2 * massBound R M / γ := by positivity
  linarith

/-- **The damped energy step, normalised.** For `γ ≤ Im η` a.e. on `X` (`γ > 0`, `Re η` of any
sign), `‖η‖_∞ ≤ M`, `‖u‖_∞ = 1` and every `k > 0`: `1 ≤ Λ(k, R, M, γ) ‖u - V_k(η) u‖_∞`. -/
theorem one_le_dampedResolventBound_mul {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M γ : ℝ}
    (hM : 0 ≤ M) (hγ : 0 < γ) (η : LInfR3 X) (hηM : ‖η‖ ≤ M)
    (hdamp : ∀ᵐ y ∂((volume : Measure R3).restrict X), γ ≤ (η y).im) (u : LInfR3 X)
    (hu : ‖u‖ = 1) :
    1 ≤ dampedResolventBound k R M γ *
      ‖u - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) u‖ := by
  set ηL := lInfToSupportedL2 hX hR hXsub η with hηL
  set g := u - helmholtzVolumeBilin k hX hR hXsub ηL u with hg
  set s := ‖g‖ with hs
  set I := ∫ y in X, ‖u y‖ ^ 2 with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => by positivity
  have hs0 : 0 ≤ s := norm_nonneg _
  have := ExplicitResolventBound3D.isFiniteMeasure_restrict_X hXsub
  -- the `L^∞` step: `‖u‖ ≤ s + κ (∫_X |u|²)^{1/2}`
  have hVu : ∀ᵐ x ∂((volume : Measure R3).restrict X),
      (helmholtzVolumeBilin k hX hR hXsub ηL u : R3 → ℂ) x = helmholtzVolumeRaw k ηL u x := by
    rw [helmholtzVolumeBilin_apply]; exact helmholtzVolumeOp_coeFn k hX hR hXsub ηL u
  have h1 : ‖u‖ ≤ s + kappa k R M * Real.sqrt I := by
    refine norm_le_of_ae_bound_top u (by have := kappa_nonneg k R hM; positivity) ?_
    filter_upwards [ae_norm_le_LInfR3_norm g,
      Lp.coeFn_sub u (helmholtzVolumeBilin k hX hR hXsub ηL u), hVu, ae_restrict_mem hX]
      with y h4 h5 h6 hy
    have hyR : ‖y‖ ≤ R := by
      have := hXsub hy; rwa [mem_closedBall, dist_zero_right] at this
    have hW := norm_helmholtzVolumeRaw_le_kappa hX hR hXsub k hM η hηM u hyR
    have hgy : (g : R3 → ℂ) y = u y - helmholtzVolumeRaw k ηL u y := by
      rw [hg, h5, Pi.sub_apply, h6]
    calc ‖u y‖ = ‖(u y - helmholtzVolumeRaw k ηL u y) + helmholtzVolumeRaw k ηL u y‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖u y - helmholtzVolumeRaw k ηL u y‖ + ‖helmholtzVolumeRaw k ηL u y‖ := norm_add_le _ _
      _ ≤ s + kappa k R M * Real.sqrt I := add_le_add (by rw [← hgy]; exact h4) hW
  -- the energy step: `γ ∫_X |u|² ≤ ∫_X (Im η) |u|² ≤ s M |B_R|`
  have h2 : γ * I ≤ s * massBound R M := by
    have hnn : 0 ≤ ∫ ω : Metric.sphere (0 : R3) 1, ‖farFieldAmplitude3D k ηL u (ω : R3)‖ ^ 2
        ∂((volume : Measure R3).toSphere) := integral_nonneg fun _ => by positivity
    rw [farField_energy_identity hX hk hR hXsub ηL u] at hnn
    have hnn' := (mul_nonneg_iff_of_pos_left hk).1 hnn
    have hzero : (∫ y in X, starRingEnd ℂ (((0 : LInfR3 X) : R3 → ℂ) y) *
        ((ηL : L2R 3) y * u y)) = 0 := by
      rw [← integral_zero R3 ℂ]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_zero ℂ ∞ ((volume : Measure R3).restrict X)] with y hy
      rw [hy]; simp
    have hb := norm_integral_conj_mul_eta_mul_sub_le hXsub ηL u g 0
    rw [hzero, sub_zero, sub_zero] at hb
    have hpair := (Complex.im_le_norm _).trans (hb.trans (mul_le_mul_of_nonneg_left
      (integral_norm_mul_le_massBound hX hR hXsub hM η hηM u hu.le) hs0))
    have hint : Integrable (fun y => ((ηL : L2R 3) y).im * ‖u y‖ ^ 2)
        ((volume : Measure R3).restrict X) := by
      refine ((integrable_norm_sq_lInf hXsub u).const_mul M).mono' ?_ ?_
      · exact (Complex.continuous_im.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable (ηL : L2R 3)).restrict).mul
          ((Lp.aestronglyMeasurable u).norm.pow 2)
      · filter_upwards [ae_lInfToSupportedL2_eq hX hR hXsub η, ae_norm_le_LInfR3_norm η]
          with y h1 h2
        rw [h1, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg ‖u y‖)]
        exact mul_le_mul_of_nonneg_right ((Complex.abs_im_le_norm _).trans (h2.trans hηM))
          (sq_nonneg _)
    have hγI : γ * I ≤ ∫ y in X, ((ηL : L2R 3) y).im * ‖u y‖ ^ 2 := by
      rw [hI, ← integral_const_mul]
      refine integral_mono_ae ((integrable_norm_sq_lInf hXsub u).const_mul γ) hint ?_
      filter_upwards [ae_lInfToSupportedL2_eq hX hR hXsub η, hdamp] with y h1 h2
      rw [h1]; exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    linarith
  -- the algebra: `(1 - s)² ≤ κ² I ≤ (κ² m / γ) s`
  rw [hu] at h1
  have hκ := kappa_nonneg k R hM
  have hm := massBound_nonneg hR.le hM
  have hqq : Real.sqrt I ^ 2 = I := Real.sq_sqrt hI0
  have hb0 : 0 ≤ kappa k R M ^ 2 * massBound R M / γ := by positivity
  have hIb : kappa k R M ^ 2 * I ≤ kappa k R M ^ 2 * massBound R M / γ * s := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
    have := mul_le_mul_of_nonneg_left h2 (sq_nonneg (kappa k R M))
    linarith
  unfold dampedResolventBound
  rcases le_or_gt 1 s with hs1 | hs1
  · exact hs1.trans (le_mul_of_one_le_left hs0 (by linarith))
  · have h3 : (1 - s) ^ 2 ≤ kappa k R M ^ 2 * I := by
      have h4 : 0 ≤ 1 - s := by linarith
      calc (1 - s) ^ 2 ≤ (kappa k R M * Real.sqrt I) ^ 2 := pow_le_pow_left₀ h4 (by linarith) 2
        _ = kappa k R M ^ 2 * I := by rw [mul_pow, hqq]
    linarith [sq_nonneg s]

/-- **The damped lower bound:** `Λ(k, R, M, γ)⁻¹ ‖u‖ ≤ ‖u - V_k(η) u‖` for every `u ∈ L^∞(X)`. -/
theorem inv_dampedResolventBound_mul_le {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M γ : ℝ}
    (hM : 0 ≤ M) (hγ : 0 < γ) (η : LInfR3 X) (hηM : ‖η‖ ≤ M)
    (hdamp : ∀ᵐ y ∂((volume : Measure R3).restrict X), γ ≤ (η y).im) (u : LInfR3 X) :
    (dampedResolventBound k R M γ)⁻¹ * ‖u‖ ≤
      ‖u - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) u‖ := by
  have hΛ : 0 < dampedResolventBound k R M γ :=
    two_pos.trans_le (two_le_dampedResolventBound k hR.le hM hγ.le)
  rcases eq_or_ne u 0 with rfl | hu0
  · simp
  set T := helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  set u' : LInfR3 X := ((‖u‖⁻¹ : ℝ) : ℂ) • u with hu'def
  have hu' : ‖u'‖ = 1 := by
    rw [hu'def, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  have h := one_le_dampedResolventBound_mul hk hX hR hXsub hM hγ η hηM hdamp u' hu'
  have hlin : u' - T u' = ((‖u‖⁻¹ : ℝ) : ℂ) • (u - T u) := by
    rw [hu'def, map_smul, smul_sub]
  rw [hlin, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn)] at h
  rw [inv_mul_le_iff₀ hΛ]
  calc ‖u‖ = ‖u‖ * 1 := (mul_one _).symm
    _ ≤ ‖u‖ * (dampedResolventBound k R M γ * (‖u‖⁻¹ * ‖u - T u‖)) :=
        mul_le_mul_of_nonneg_left h hn.le
    _ = dampedResolventBound k R M γ * ‖u - T u‖ := by field_simp

/-- **HEADLINE (c).** For every `k > 0` and every strictly damped `η ∈ L^∞(X)`
(`γ ≤ Im η` a.e., `γ > 0`, `Re η` of any sign) with `‖η‖_∞ ≤ M`: `1 - V_k η` is invertible and
`‖(1 - V_k η)⁻¹‖_{L^∞(X) → L^∞(X)} ≤ 2 + 2 k⁴ R⁴ M³ / (3γ)`. -/
theorem isUnit_and_norm_lsResolvent_le_damped {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M γ : ℝ}
    (hM : 0 ≤ M) (hγ : 0 < γ) (η : LInfR3 X) (hηM : ‖η‖ ≤ M)
    (hdamp : ∀ᵐ y ∂((volume : Measure R3).restrict X), γ ≤ (η y).im) :
    IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)) ∧
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ ≤
        dampedResolventBound k R M γ := by
  have hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im := by
    filter_upwards [hdamp] with y hy; linarith
  have hunit := isUnit_of_passive hk hX hR hXsub η hp
  refine ⟨hunit, ?_⟩
  have hΛ : 0 < dampedResolventBound k R M γ :=
    two_pos.trans_le (two_le_dampedResolventBound k hR.le hM hγ.le)
  have h := PassiveResolventBound3D.norm_inverse_le_of_lowerBound _ hunit (inv_pos.2 hΛ)
    fun u => (inv_dampedResolventBound_mul_le hk hX hR hXsub hM hγ η hηM hdamp u).trans_eq
      (by simp)
  rwa [inv_inv] at h

/-- **Noisy stability for strictly damped media at every `k > 0` (c).** Part (a) at
`Λ = dampedResolventBound k R M γ`: on `‖ηⱼ‖_∞ ≤ M`, `γ ≤ Im ηⱼ` and the `H^α` bound `S_H`,
for every `ε > 0` there is `δ₀ > 0` with the explicit R6a rate below `δ₀`. -/
theorem norm_sub_le_rate_of_noisy_farField_damped {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    {L : ℝ} (hRL : 2 * R < L) {M γ α S_H ε : ℝ} (hM : 0 ≤ M) (hγ : 0 < γ) (hα : 0 < α)
    (hSH : 0 ≤ S_H) (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ η₁ η₂ : LInfR3 X,
      (∀ᵐ y ∂((volume : Measure R3).restrict X), γ ≤ (η₁ y).im) →
      (∀ᵐ y ∂((volume : Measure R3).restrict X), γ ≤ (η₂ y).im) →
      ‖η₁‖ ≤ M → ‖η₂‖ ≤ M →
      Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2) volume →
      ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X (η₁ - η₂)) ζ‖ ^ 2 ≤ S_H ^ 2 →
      ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      (∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
        ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
          farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
            (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ) →
      ‖(memLp_two_contrastExt hX hR hXsub (η₁ - η₂)).toLp (contrastExt X (η₁ - η₂))‖ ≤
        rateConst k R L M S_H α ε *
          Real.log (k ^ 2 / (4 * Real.pi * δ)) ^ (-rateExponent α ε) := by
  obtain ⟨δ₀, hδ₀, hδ⟩ := norm_sub_le_rate_of_noisy_farField_active hk hX hR hXsub hRL hM
    (two_pos.le.trans (two_le_dampedResolventBound k hR.le hM hγ.le)) hα hSH hε
  refine ⟨δ₀, hδ₀, fun η₁ η₂ hd₁ hd₂ hM₁ hM₂ hsi hsl δ hδ0 hδδ hdata => ?_⟩
  obtain ⟨hu₁, hΛ₁⟩ := isUnit_and_norm_lsResolvent_le_damped hk hX hR hXsub hM hγ η₁ hM₁ hd₁
  obtain ⟨hu₂, hΛ₂⟩ := isUnit_and_norm_lsResolvent_le_damped hk hX hR hXsub hM hγ η₂ hM₂ hd₂
  exact hδ η₁ η₂ hu₁ hu₂ hM₁ hM₂ hΛ₁ hΛ₂ hsi hsl δ hδ0 hδδ hdata

/-- **Data-only reconstruction for strictly damped media at every `k > 0` (c).** Part (a) at
`Λ = dampedResolventBound k R M γ`: `ω(δ) → 0`, and every `η` with `γ ≤ Im η`, `‖η‖_∞ ≤ M` is
reconstructed within `ω(δ)` from data within `δ` of its far field. -/
theorem noisy_dataOnly_damped_3D {X : Set R3} {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M γ : ℝ} (hM : 0 ≤ M)
    (hγ : 0 < γ) (ξ₀ : R3) {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r)
    (hrL : r < L / 2) {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (h10 : 10 * R < a)
    {Cχ : ℝ} (hCχ : 0 ≤ Cχ) (hΔ : ∀ y, ‖Δ χ y‖ ≤ Cχ) (hD : ∀ j y, ‖dirDeriv e3 j χ y‖ ≤ Cχ) :
    Tendsto (omegaOf k a R hR M (dampedResolventBound k R M γ) X L r Cχ ξ₀) (𝓝[>] 0) (𝓝 0) ∧
      ∀ η : LInfR3 X, (∀ᵐ y ∂((volume : Measure R3).restrict X), γ ≤ (η y).im) → ‖η‖ ≤ M →
        ∀ A : R3 → R3 → ℂ, Measurable (Function.uncurry A) → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          choiceT₀ k L (massOf k R M (dampedResolventBound k R M γ)) ≤ choiceT δ →
          (∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
            ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ) →
          ∃ hs : 0 < choiceT δ,
            ‖dataReconOf k a R hR M (dampedResolventBound k R M γ) X hL χ ξ₀ hs A -
                𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
              omegaOf k a R hR M (dampedResolventBound k R M γ) X L r Cχ ξ₀ δ := by
  obtain ⟨hlim, hrec⟩ := noisy_dataOnly_active_3D hk hX hR hXsub
    (Λ := dampedResolventBound k R M γ) hM ξ₀ hL hRL hr hrL hχ hχc hχs hχa h10 hCχ hΔ hD
  refine ⟨hlim, fun η hd hηM A hAm δ hδ hδ1 ht hA => ?_⟩
  obtain ⟨hu, hΛ⟩ := isUnit_and_norm_lsResolvent_le_damped hk hX hR hXsub hM hγ η hηM hd
  exact hrec η hu hΛ hηM A hAm δ hδ hδ1 ht hA

end Damped

end MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D
