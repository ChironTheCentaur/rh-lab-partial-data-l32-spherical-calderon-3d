/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D
public import MathlibExt.Analysis.Scattering.ForwardFieldUniformBandL23DND

/-!
# Noisy data-only reconstruction for active contrasts on a uniform band (rung AD3)

`NoisyReconstructionChoice3D` (#849) proves, for **passive** `‖η‖_∞ ≤ M`, that the data-only
reconstruction from far-field data `A` within `δ` of the truth has error at most an explicit
`ω(δ)`, and `ω(δ) → 0` as `δ → 0⁺` (cutoff cubes `a > 10R`). Passivity enters that chain at
exactly two places: the invertibility of `1 - V_k η` (`isUnit_of_passive`) and the explicit
resolvent bound `‖(1 - V_k η)⁻¹‖ ≤ Λ(k, R, M) = lowerConst⁻¹`
(`norm_lsResolvent_le_explicit`, #808), used through `‖U₀‖ ≤ physTotalBound`.

On the low band of #795/#818 both hold for **every** sign of `Im η`: if
`k² √(R/2π) ‖η‖₂ ≤ 4/5`, the Neumann series gives `1 - V_k η` invertible with inverse of norm
`≤ 5`, and `lowerConst ≤ 1/5` always (its first entry is `1/(4a + 1)`, `a ≥ 1`), so
`‖(1 - V_k η)⁻¹‖ ≤ 5 ≤ Λ(k, R, M)`. The noisy chain then runs verbatim, with the **same** explicit
`ω(δ)` and the same data-only map (computed from `k, R, M, X, L, a, χ, ξ₀, δ` only).

## Main results

* `lowerConst_le_one_fifth`, `norm_lsResolvent_le_explicit_of_norm_le`: on `‖V_k η‖ ≤ 4/5`,
  `‖(1 - V_k η)⁻¹‖ ≤ explicitResolventBound k R M`, no sign condition.
* `norm_physTotalCLM_le_of_lsResolvent`: `‖U₀‖ ≤ physTotalBound` from any such resolvent bound.
* The NS-3a..NS-5c chain with passivity replaced by `hunit` + `hU` (`*_of_resolvent`; proofs are
  the originals of `NoisyReconstructionRate3D`, `NoisyReconstructionAdmissible3D`,
  `NoisyReconstructionChoice3D`).
* `activeNoisyBandRadius R M₂ = (2/√5) k₀(R, M₂)`, `k₀` the uniform band radius of #795;
  `sq_mul_lt_four_fifths_of_lt`: `0 < k < activeNoisyBandRadius` gives `k² √(R/2π) M₂ < 4/5`.
* `norm_dataRecon_sub_fourier_le_omega_activeBand` (**headline**): for every `η ∈ L^∞(X)` (active,
  passive or mixed) with `‖η‖₂ ≤ M₂`, `‖η‖_∞ ≤ M`, at every `0 < k < activeNoisyBandRadius R M₂`,
  and measurable data `A` within `δ` of its far field: `|dataRecon_δ(A) - 𝓕(1_X η)(ξ₀/2π)| ≤ ω(δ)`
  once `t(δ) ≥ t₀`.
* `noisy_dataOnly_activeBand_3D` (**capstone**): the same bound uniformly over the class, together
  with `ω(δ) → 0` as `δ → 0⁺` (`a > 10R`).

## Honest scope

* The band is `(2/√5) ≈ 0.894` times the band `k₀(R, M₂)` of #795 (contraction `≤ 4/5` instead
  of `< 1`), so that #808's passive constant `Λ` can be reused unchanged; the Neumann constant `5`
  is much smaller than `Λ`, so `ω` is far from optimal here. Above the band (or at a generic
  non-resonant `k` of #782) the chain needs a resolvent bound for active media, which is not
  available: NOT ATTACKED.
* Formalization of known log-type stability (Isaev–Novikov, Novikov, Hähner–Hohage) for the
  data-only map, not new mathematics. Rate ≈ `(log 1/δ)^{-1/3}`, as in #849.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NoisyDataOnlyActiveBand3D

open MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace Laplacian FourierTransform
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

variable {X : Set R3} {R : ℝ}

/-! ### Section 1: the resolvent bound on the contraction band, no sign condition -/

section Resolvent

/-- `lowerConst k R M ≤ 1/5` for every `M ≥ 0`: its first entry is `1/(4a + 1)` with `a ≥ 1`. -/
theorem lowerConst_le_one_fifth (k : ℝ) (hR : 0 < R) {M : ℝ} (hM : 0 ≤ M) :
    lowerConst k hR M ≤ 1 / 5 := by
  have ha := one_le_linA (k := k) (R := R) hM
  unfold lowerConst
  refine (min_le_left _ _).trans ?_
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- On the contraction band `‖V_k η‖ ≤ 4/5`, `1 - V_k η` is invertible (any sign of `Im η`). -/
theorem isUnit_of_norm_le_four_fifths {k : ℝ} (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hq : ‖helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ ≤ 4 / 5) :
    IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)) :=
  (Units.oneSub _ (by linarith)).isUnit

/-- **The explicit resolvent bound without passivity.** On `‖V_k η‖ ≤ 4/5`,
`‖(1 - V_k η)⁻¹‖ ≤ Λ(k, R, M) = lowerConst⁻¹`, because
`‖(1 - V_k η) u‖ ≥ ‖u‖/5 ≥ lowerConst ‖u‖`. -/
theorem norm_lsResolvent_le_explicit_of_norm_le {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X)
    (hq : ‖helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ ≤ 4 / 5) :
    ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ ≤
      explicitResolventBound k hR M := by
  change ‖Ring.inverse (1 - helmholtzVolumeBilin k hX hR hXsub _)‖ ≤ _
  refine PassiveResolventBound3D.norm_inverse_le_of_lowerBound _
    (isUnit_of_norm_le_four_fifths hX hR hXsub η hq) (lowerConst_pos hk hR hM) fun u => ?_
  rw [sub_apply, one_apply_eq_self]
  have h1 := lowerConst_le_one_fifth k hR hM
  have h2 : ‖helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) u‖ ≤
      4 / 5 * ‖u‖ :=
    ((helmholtzVolumeBilin k hX hR hXsub _).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hq (norm_nonneg u))
  have h3 := norm_sub_norm_le u (helmholtzVolumeBilin k hX hR hXsub
    (lInfToSupportedL2 hX hR hXsub η) u)
  nlinarith [norm_nonneg u]

/-- `‖U₀‖ ≤ physTotalBound` from the resolvent bound alone (the proof of
`norm_physTotalCLM_le_explicit` with `norm_lsResolvent_le_explicit` as a hypothesis). -/
theorem norm_physTotalCLM_le_of_lsResolvent {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X)
    (hηM : ‖η‖ ≤ M)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (hΛ : ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ ≤
      explicitResolventBound k hR M) :
    ‖physTotalCLM k hX hR hXsub η hunit‖ ≤ physTotalBound k hR M X := by
  have hG := norm_helmholtzVolumeBilin_le k hX hR hXsub
  have h1 : ‖oneX X‖ ≤ 1 := norm_incidentPlaneWave_le_one 0 0 X
  have hΛ0 : 0 ≤ explicitResolventBound k hR M := (inv_pos.mpr (lowerConst_pos hk hR hM)).le
  refine ContinuousLinearMap.opNorm_le_bound _ (physTotalBound_nonneg hk hR hM X) fun V => ?_
  refine (norm_physTotalL2_le k hX hR hXsub η V).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg V))
  change 1 + sqrtVol X * (‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ *
    (‖helmholtzVolumeBilin k hX hR hXsub‖ * ‖η‖ * ‖oneX X‖)) ≤ _
  unfold physTotalBound
  have := sqrtVol_nonneg X
  have hb : ‖helmholtzVolumeBilin k hX hR hXsub‖ * ‖η‖ * ‖oneX X‖ ≤
      k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * M := by
    calc ‖helmholtzVolumeBilin k hX hR hXsub‖ * ‖η‖ * ‖oneX X‖
        ≤ (k ^ 2 * Real.sqrt (R / (2 * Real.pi))) * M * 1 := by gcongr
      _ = _ := mul_one _
  gcongr

end Resolvent

/-! ### Section 2: the noisy chain with passivity replaced by `hunit` and `hU` -/

section Chain

/-- `NoisyReconstructionRate3D.norm_cgoTransform_sub_le_of_truncHEquation_explicit`:
the passive statement with passivity replaced by non-resonance `hunit` and the resolvent
factor bound `hU : ‖U₀‖ ≤ physTotalBound` (same proof). -/
theorem norm_cgoTransform_sub_le_of_truncHEquation_explicit_of_resolvent {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M)
    (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (hU : ‖physTotalCLM k hX hR hXsub η hunit‖ ≤ physTotalBound k hR M X)
    (hηM : ‖η‖ ≤ M) (ξ₀ : R3) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (hRL : 4 * R < L)
    (hsbig : L * k ^ 2 * M / (2 * Real.pi) < s) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    {Ξ : ℝ} (hΞ : k / Real.pi ≤ Ξ) {g : Fin 6 → R2 → ℂ}
    (hgm : ∀ i, AEStronglyMeasurable (g i) volume) {G : ℝ}
    (hgG : ∀ i, ∀ᵐ ξ : R2, ξ ∈ closedBall (0 : R2) Ξ → ‖g i ξ‖ ≤ G) (hG : 0 ≤ G)
    {A₀' ρ : Fin 6 → R2 → ℂ} {B' : Fin 6 → R2 → Fin 6 → R2 → ℂ}
    (hB' : ∀ j ξ' i, IntegrableOn (fun ξ => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ ξ *
      (B' j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) (closedBall (0 : R2) Ξ))
    (hg : TruncHEquation k Ξ (fun i => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ) A₀' ρ B' g)
    {εA εB εr : ℝ} (hεA : ∀ j, ∀ ξ' ∈ closedBall (0 : R2) Ξ,
      ‖pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s) j ξ' - A₀' j ξ'‖ ≤ εA)
    (hεB : ∀ j, ∀ ξ' ∈ closedBall (0 : R2) Ξ, ∀ i, ∀ ξ ∈ closedBall (0 : R2) Ξ,
      ‖pairB k hX hR hXsub η j ξ' i ξ - B' j ξ' i ξ‖ ≤ εB) (hεr0 : 0 ≤ εr)
    (hεr : ∀ j, ∀ᵐ ξ' : R2, ξ' ∈ closedBall (0 : R2) Ξ → ‖ρ j ξ'‖ ≤ εr) :
    ‖((k ^ 2 : ℝ) : ℂ) * (cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (cgoVec2 ξ₀ k s) +
        ∑ i : Fin 6, ∫ ξ in closedBall (0 : R2) Ξ,
          faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ ξ *
            (cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (faceVec k (faceIso i) ξ) *
              (((k ^ 2 : ℝ) : ℂ) * g i ξ))) -
        cgoScatteringTransform hX hR hXsub k η ξ₀ s (show 2 * R < L by linarith)‖ ≤
      k ^ 2 * (M * (sqrtVol X * Real.exp (‖(cgoVec1Neg ξ₀ k s).im‖ * R)) *
        (invConst R (cgoVec2 ξ₀ k s) (faddeevQM k L s M) *
          (k ^ 2 * sqrtVol X *
            ((εA + εB * k ^ 2 * G * faceMassBound k a R (admissible_cgoVec2 ξ₀ k hs) hL χ + εr) *
              faceMassBound k a R (admissible_cgoVec2 ξ₀ k hs) hL χ +
            M * sqrtVol X * (physTotalBound k hR M X * (sqrtVol X *
              (Real.exp (‖(cgoVec2 ξ₀ k s).im‖ * R) +
                k ^ 2 * G * faceMassBound k a R (admissible_cgoVec2 ξ₀ k hs) hL χ))) *
              faceTail k a R (admissible_cgoVec2 ξ₀ k hs) hL χ Ξ)))) := by
  have hadm := admissible_cgoVec2 ξ₀ k hs
  have hsbig' : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s :=
    lt_of_le_of_lt (by gcongr) hsbig
  have hΞ0 : 0 ≤ Ξ := le_trans (by positivity) hΞ
  have h0 : (0 : R2) ∈ closedBall (0 : R2) Ξ := mem_closedBall_self hΞ0
  have hεA0 : 0 ≤ εA := (norm_nonneg _).trans (hεA 0 0 h0)
  have hεB0 : 0 ≤ εB := (norm_nonneg _).trans (hεB 0 0 h0 0 0 h0)
  have key := norm_cgoTransform_sub_le_of_truncHEquation hk hX hR hXsub η hunit ξ₀ hs hL hRL
    hsbig' hr hrL hχ hχc hχs hχa hRa hΞ hgm hgG hG hB' hg hεA hεB hεr0 hεr
  refine key.trans ?_
  have hFM := faceMass_le_faceMassBound hk hadm hL hr hrL hχ hχc hχs hR.le hRa
  have hFM0 := faceMass_nonneg k a R hadm hL χ
  have hFT0 := faceTail_nonneg hk.le hRa hadm hL χ Ξ
  have hsv := sqrtVol_nonneg X
  have hP : ‖pairCLM η‖ ≤ M := (norm_pairCLM_le η).trans hηM
  have hV := norm_truncTransfer_le hk hadm hL hr hrL hχ hχc hχs hRa hX hR hXsub Ξ hgG hG
  have hUV : ‖physTotalCLM k hX hR hXsub η hunit (truncTransfer k a hadm hL χ hX hXsub Ξ g)‖ ≤
      physTotalBound k hR M X * (sqrtVol X * (Real.exp (‖(cgoVec2 ξ₀ k s).im‖ * R) +
        k ^ 2 * G * faceMassBound k a R hadm hL χ)) := by
    refine ((physTotalCLM k hX hR hXsub η hunit).le_opNorm _).trans ?_
    have : sqrtVol X * (Real.exp (‖(cgoVec2 ξ₀ k s).im‖ * R) + k ^ 2 * G * faceMass k a R hadm hL χ)
        ≤ sqrtVol X * (Real.exp (‖(cgoVec2 ξ₀ k s).im‖ * R) +
          k ^ 2 * G * faceMassBound k a R hadm hL χ) := by gcongr
    exact mul_le_mul hU (hV.trans this) (norm_nonneg _) (physTotalBound_nonneg hk hR hM X)
  have hinv : invConst R (cgoVec2 ξ₀ k s) (faddeevQ k L s η) ≤
      invConst R (cgoVec2 ξ₀ k s) (faddeevQM k L s M) :=
    invConst_mono R _ (faddeevQ_nonneg k η hL hs) (faddeevQ_le_faddeevQM k hL hs η hηM)
      (faddeevQM_lt_one hs hsbig)
  have hinv0 := le_trans zero_le_one (one_le_invConst R (cgoVec2 ξ₀ k s)
    (faddeevQ_nonneg k η hL hs) (faddeevQ_lt_one k η hs hsbig'))
  have hinvM0 := le_trans zero_le_one (one_le_invConst R (cgoVec2 ξ₀ k s)
    (faddeevQ_nonneg k η hL hs |>.trans (faddeevQ_le_faddeevQM k hL hs η hηM))
    (faddeevQM_lt_one hs hsbig))
  have hFMB0 := faceMassBound_nonneg hk hadm hL hr hrL hχ hχc hχs hR.le hRa
  have hεsum : 0 ≤ εA + εB * k ^ 2 * G * faceMassBound k a R hadm hL χ + εr := by positivity
  have := norm_nonneg η
  gcongr

/-- `NoisyReconstructionRate3D.norm_noisyPair_sub_le_noiseErr`:
the passive statement with passivity replaced by non-resonance `hunit` and the resolvent
factor bound `hU : ‖U₀‖ ≤ physTotalBound` (same proof). -/
theorem norm_noisyPair_sub_le_noiseErr_of_resolvent {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (_hM : 0 ≤ M) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (hU : ‖physTotalCLM k hX hR hXsub η hunit‖ ≤ physTotalBound k hR M X)
    (hηM : ‖η‖ ≤ M)
    {S : ℝ} {μ' μ : ComplexVec3} (hμ' : cdot μ' μ' = (k : ℂ) ^ 2)
    (hμ : cdot μ μ = (k : ℂ) ^ 2) (hS' : cgoSize μ' ≤ S) (hS : cgoSize μ ≤ S)
    {A : R3 → R3 → ℂ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ) :
    ‖noisyPair k A μ' μ (uniformCut k S δ) - cwPair k hX hR hXsub η μ' μ‖ ≤
      noiseErr k R hR M X S δ := by
  refine (norm_noisyPair_uniformCut_sub_cwPair_le hk hX hR hXsub η hunit hμ' hμ hS' hS hδ hδ1
    hA).trans ?_
  unfold noiseErr
  have hS0 : 0 ≤ S := (cgoSize_nonneg μ).trans hS
  gcongr
  exact pairErrBound_mono_const k hR.le X (norm_nonneg (pairCLM η)) (norm_nonneg _)
    ((norm_pairCLM_le η).trans hηM) hU
    hS0 _

/-- `NoisyReconstructionRate3D.norm_dataRecon_sub_fourier_le`:
the passive statement with passivity replaced by non-resonance `hunit` and the resolvent
factor bound `hU : ‖U₀‖ ≤ physTotalBound` (same proof). -/
theorem norm_dataRecon_sub_fourier_le_of_resolvent {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (hU : ‖physTotalCLM k hX hR hXsub η hunit‖ ≤ physTotalBound k hR M X)
    (hηM : ‖η‖ ≤ M) (ξ₀ : R3)
    {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (hRL : 4 * R < L)
    (hsbig : L * k ^ 2 * M / (2 * Real.pi) < s) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    {Ξ : ℝ} (hΞ : k / Real.pi ≤ Ξ) {G ε : ℝ} (hG : 0 ≤ G) (hε : 0 ≤ ε)
    {A : R3 → R3 → ℂ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ)
    (hex : ∃ g, NoisyAdmissible k Ξ G ε (fun i => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ)
      (noisyA₀ k A ξ₀ s (uniformCut k (dirBound k Ξ ξ₀ s) δ))
      (noisyB k Ξ A (uniformCut k (dirBound k Ξ ξ₀ s) δ))
      (noisyFaceP k A ξ₀ s (uniformCut k (dirBound k Ξ ξ₀ s) δ)) g) :
    ‖dataRecon k a hL χ ξ₀ hs Ξ G ε (uniformCut k (dirBound k Ξ ξ₀ s) δ) A -
        𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
      reconErrBound k L s M (sqrtVol X) (Real.exp (‖(cgoVec1Neg ξ₀ k s).im‖ * R))
        (Real.exp (‖(cgoVec2 ξ₀ k s).im‖ * R)) (invConst R (cgoVec2 ξ₀ k s) (faddeevQM k L s M))
        (faceMassBound k a R (admissible_cgoVec2 ξ₀ k hs) hL χ)
        (faceTail k a R (admissible_cgoVec2 ξ₀ k hs) hL χ Ξ) (physTotalBound k hR M X)
        (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ) ε G := by
  have hadm := admissible_cgoVec2 ξ₀ k hs
  have hΞ0 : 0 ≤ Ξ := le_trans (by positivity) hΞ
  have hS0 : 0 ≤ dirBound k Ξ ξ₀ s := by unfold dirBound; positivity
  have hεn0 := noiseErr_nonneg hk hR hM X hS0 hδ.le
  have hball : ∀ ξ ∈ closedBall (0 : R2) Ξ, ‖ξ‖ ≤ Ξ := fun ξ h => by
    simpa [mem_closedBall, dist_zero_right] using h
  have hrec : dataRecon k a hL χ ξ₀ hs Ξ G ε (uniformCut k (dirBound k Ξ ξ₀ s) δ) A =
      truncValue k Ξ (fun i => faceK k a i hadm hL χ)
        (noisyPair k A (cgoVec1Neg ξ₀ k s) (cgoVec2 ξ₀ k s) (uniformCut k (dirBound k Ξ ξ₀ s) δ))
        (noisyFaceP k A ξ₀ s (uniformCut k (dirBound k Ξ ξ₀ s) δ)) hex.choose := by
    unfold dataRecon noisyRecon
    split
    · rfl
    · contradiction
  obtain ⟨hgm, hgG, hB', hP', ρ, hg, hρ⟩ := hex.choose_spec
  set g := hex.choose with hgdef
  have hεA : ∀ j, ∀ ξ' ∈ closedBall (0 : R2) Ξ,
      ‖pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s) j ξ' -
        noisyA₀ k A ξ₀ s (uniformCut k (dirBound k Ξ ξ₀ s) δ) j ξ'‖ ≤
        noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ := fun j ξ' hξ' => by
    rw [norm_sub_rev]
    exact norm_noisyPair_sub_le_noiseErr_of_resolvent hk hX hR hXsub hM η hunit hU hηM
      (by rw [cdot_negVec_self]; exact cdot_faceVec_self k (faceIso j) ξ')
      (cdot_cgoVec2_self ξ₀ k s)
      (cgoSize_negVec_faceVec_le_dirBound hk.le _ (hball ξ' hξ') ξ₀ hs.le)
      (cgoSize_cgoVec2_le_dirBound hk.le hΞ0 ξ₀ hs.le) hδ hδ1 hA
  have hεB : ∀ j, ∀ ξ' ∈ closedBall (0 : R2) Ξ, ∀ i, ∀ ξ ∈ closedBall (0 : R2) Ξ,
      ‖pairB k hX hR hXsub η j ξ' i ξ -
        noisyB k Ξ A (uniformCut k (dirBound k Ξ ξ₀ s) δ) j ξ' i ξ‖ ≤
        noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ := fun j ξ' hξ' i ξ hξ => by
    simp only [noisyB, hξ', ↓reduceIte]
    rw [norm_sub_rev]
    exact norm_noisyPair_sub_le_noiseErr_of_resolvent hk hX hR hXsub hM η hunit hU hηM
      (by rw [cdot_negVec_self]; exact cdot_faceVec_self k (faceIso j) ξ') (cdot_faceVec_self k _ ξ)
      (cgoSize_negVec_faceVec_le_dirBound hk.le _ (hball ξ' hξ') ξ₀ hs.le)
      (cgoSize_faceVec_le_dirBound hk.le _ (hball ξ hξ) ξ₀ hs.le) hδ hδ1 hA
  have h₀ : ‖noisyPair k A (cgoVec1Neg ξ₀ k s) (cgoVec2 ξ₀ k s)
      (uniformCut k (dirBound k Ξ ξ₀ s) δ) -
      cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (cgoVec2 ξ₀ k s)‖ ≤
      noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ :=
    norm_noisyPair_sub_le_noiseErr_of_resolvent hk hX hR hXsub hM η hunit hU hηM
        (cdot_cgoVec1Neg_self ξ₀ k s)
      (cdot_cgoVec2_self ξ₀ k s) (cgoSize_cgoVec1Neg_le_dirBound hk.le hΞ0 ξ₀ hs.le)
      (cgoSize_cgoVec2_le_dirBound hk.le hΞ0 ξ₀ hs.le) hδ hδ1 hA
  have hPP : ∀ i, ∀ ξ ∈ closedBall (0 : R2) Ξ,
      ‖noisyFaceP k A ξ₀ s (uniformCut k (dirBound k Ξ ξ₀ s) δ) i ξ -
        cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (faceVec k (faceIso i) ξ)‖ ≤
        noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ := fun i ξ hξ =>
    norm_noisyPair_sub_le_noiseErr_of_resolvent hk hX hR hXsub hM η hunit hU hηM
        (cdot_cgoVec1Neg_self ξ₀ k s)
      (cdot_faceVec_self k _ ξ) (cgoSize_cgoVec1Neg_le_dirBound hk.le hΞ0 ξ₀ hs.le)
      (cgoSize_faceVec_le_dirBound hk.le _ (hball ξ hξ) ξ₀ hs.le) hδ hδ1 hA
  -- step 1: noisy pairings in the value
  have h1 := norm_truncValue_sub_le (R := R) (k := k) (Ξ := Ξ)
    (K := fun i => faceK k a i hadm hL χ)
    (P₀ := cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (cgoVec2 ξ₀ k s))
    (P := fun i ξ => cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (faceVec k (faceIso i) ξ))
    hεn0 hG (fun i => (faceK_integrable hk hadm hL hr hrL hχ hχc hχs hR.le hRa i).2)
    (fun i => integrableOn_faceK_cwPair hk hX hR hXsub η hunit hadm hL hr hrL hχ hχc hχs hRa
      (cgoVec1Neg ξ₀ k s) Ξ hgm hgG i) hP' hR.le h₀ hPP hgG
  -- step 2: the truncated value with true pairings (NS-3a, explicit)
  have h3 := norm_cgoTransform_sub_le_of_truncHEquation_explicit_of_resolvent hk hX hR hXsub hM η
      hunit hU hηM ξ₀
    hs hL hRL hsbig hr hrL hχ hχc hχs hχa hRa hΞ hgm hgG hG hB' hg hεA hεB hε hρ
  have h2 := norm_sub_inv_mul_le hk h3
  -- step 3: exact-data rate
  have hsbig' : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s := lt_of_le_of_lt (by gcongr) hsbig
  have hF := (norm_cgoScatteringTransform_sub_fourier_le hX hR hXsub hk.ne' η ξ₀ hs
    (show 2 * R < L by linarith) hsbig').trans (exactRate_mono hL (norm_nonneg η) hηM hsbig)
  rw [hrec]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (truncValue k Ξ (fun i => faceK k a i hadm hL χ)
    (cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (cgoVec2 ξ₀ k s))
    (fun i ξ => cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (faceVec k (faceIso i) ξ)) g) _).trans
    ?_
  refine (add_le_add h1 ((norm_sub_le_norm_sub_add_norm_sub _
    ((((k ^ 2 : ℝ) : ℂ))⁻¹ * cgoScatteringTransform hX hR hXsub k η ξ₀ s
      (show 2 * R < L by linarith)) _).trans (add_le_add h2 hF))).trans ?_
  have hFM := faceMass_le_faceMassBound hk hadm hL hr hrL hχ hχc hχs hR.le hRa
  have hfm : (∑ i : Fin 6, ∫ ξ : R2, ‖faceK k a i hadm hL χ ξ‖ *
      Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) =
      faceMass k a R hadm hL χ := rfl
  rw [hfm]
  unfold reconErrBound
  have : noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ * (1 + k ^ 2 * G * faceMass k a R hadm hL χ) ≤
      noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ *
        (1 + k ^ 2 * G * faceMassBound k a R hadm hL χ) := by gcongr
  linarith

/-- `NoisyReconstructionAdmissible3D.noisyAdmissible_hSol`:
the passive statement with passivity replaced by non-resonance `hunit` and the resolvent
factor bound `hU : ‖U₀‖ ≤ physTotalBound` (same proof). -/
theorem noisyAdmissible_hSol_of_resolvent {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (hU : ‖physTotalCLM k hX hR hXsub η hunit‖ ≤ physTotalBound k hR M X)
    (hηM : ‖η‖ ≤ M) (ξ₀ : R3)
    {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (hRL : 4 * R < L)
    (hsM : L * k ^ 2 * M / Real.pi ≤ s) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    {Ξ : ℝ} (hΞ : k / Real.pi ≤ Ξ) {A : R3 → R3 → ℂ} (hAm : Measurable (Function.uncurry A))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ)
    (V : L2X X)
    (hV : NovikovEq k hX hR hXsub η (cgoVec2 ξ₀ k s) (cgoFrame ξ₀) (admissible_cgoVec2 ξ₀ k hs) hL
      V) :
    NoisyAdmissible k Ξ (trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ)
      (trueResid k a R hR M X hL χ ξ₀ hs Ξ (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ))
      (fun i => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ)
      (noisyA₀ k A ξ₀ s (uniformCut k (dirBound k Ξ ξ₀ s) δ))
      (noisyB k Ξ A (uniformCut k (dirBound k Ξ ξ₀ s) δ))
      (noisyFaceP k A ξ₀ s (uniformCut k (dirBound k Ξ ξ₀ s) δ)) (hSol k hX hR hXsub η V) := by
  have hadm := admissible_cgoVec2 ξ₀ k hs
  have hΞ0 : 0 ≤ Ξ := le_trans (by positivity) hΞ
  have hS0 : 0 ≤ dirBound k Ξ ξ₀ s := by unfold dirBound; positivity
  set N := uniformCut k (dirBound k Ξ ξ₀ s) δ with hN
  set εn := noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ with hεndef
  have hεn0 : 0 ≤ εn := noiseErr_nonneg hk hR hM X hS0 hδ.le
  have hball : ∀ ξ ∈ closedBall (0 : R2) Ξ, ‖ξ‖ ≤ Ξ := fun ξ h => by
    simpa [mem_closedBall, dist_zero_right] using h
  set g := hSol k hX hR hXsub η V with hgdef
  have hgm : ∀ i, AEStronglyMeasurable (g i) volume := (growthClass_hSol hX hR hXsub η hunit V).1
  have hU0 := norm_physTotalCLM_novikovSol_le hX hR hXsub η hunit hadm hL (by linarith) hηM
    hsM V hV
  have hsv := sqrtVol_nonneg X
  have hP : ‖pairCLM η‖ ≤ M := (norm_pairCLM_le η).trans hηM
  have hCg0 := trueHConst_nonneg R L hM X (cgoVec2 ξ₀ k s)
  have hCg : ∀ i ξ, ‖g i ξ‖ ≤ trueHConst R L M X (cgoVec2 ξ₀ k s) *
      Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) := by
    intro i ξ
    refine (NoisyReconstructionAdmissible3D.norm_hSol_le hX hR hXsub η hunit V i ξ).trans ?_
    unfold trueHConst
    have := Real.exp_pos (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))
    have := norm_nonneg (physTotalCLM k hX hR hXsub η hunit V)
    gcongr
  have hgG : ∀ i, ∀ᵐ ξ : R2, ξ ∈ closedBall (0 : R2) Ξ →
      ‖g i ξ‖ ≤ trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ := fun i =>
    Eventually.of_forall fun ξ hξ => (hCg i ξ).trans
      (mul_le_mul_of_nonneg_left (exp_le_of_mem_ball hR.le (hball ξ hξ)) hCg0)
  have hG0 := trueHBound_nonneg R L hM X (cgoVec2 ξ₀ k s) Ξ
  have hBB : ∀ j, ∀ ξ' ∈ closedBall (0 : R2) Ξ, ∀ i, ∀ ξ ∈ closedBall (0 : R2) Ξ,
      ‖noisyB k Ξ A N j ξ' i ξ - pairB k hX hR hXsub η j ξ' i ξ‖ ≤ εn :=
    fun j ξ' hξ' i ξ hξ => by
    simp only [noisyB, hξ', ↓reduceIte]
    exact norm_noisyPair_sub_le_noiseErr_of_resolvent hk hX hR hXsub hM η hunit hU hηM
      (by rw [cdot_negVec_self]; exact cdot_faceVec_self k (faceIso j) ξ') (cdot_faceVec_self k _ ξ)
      (cgoSize_negVec_faceVec_le_dirBound hk.le _ (hball ξ' hξ') ξ₀ hs.le)
      (cgoSize_faceVec_le_dirBound hk.le _ (hball ξ hξ) ξ₀ hs.le) hδ hδ1 hA
  have hAA : ∀ j, ∀ ξ' ∈ closedBall (0 : R2) Ξ,
      ‖pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s) j ξ' - noisyA₀ k A ξ₀ s N j ξ'‖ ≤ εn :=
    fun j ξ' hξ' => by
    rw [norm_sub_rev]
    exact norm_noisyPair_sub_le_noiseErr_of_resolvent hk hX hR hXsub hM η hunit hU hηM
      (by rw [cdot_negVec_self]; exact cdot_faceVec_self k (faceIso j) ξ')
      (cdot_cgoVec2_self ξ₀ k s)
      (cgoSize_negVec_faceVec_le_dirBound hk.le _ (hball ξ' hξ') ξ₀ hs.le)
      (cgoSize_cgoVec2_le_dirBound hk.le hΞ0 ξ₀ hs.le) hδ hδ1 hA
  have hPP : ∀ i, ∀ ξ ∈ closedBall (0 : R2) Ξ,
      ‖noisyFaceP k A ξ₀ s N i ξ -
        cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (faceVec k (faceIso i) ξ)‖ ≤ εn :=
    fun i ξ hξ =>
    norm_noisyPair_sub_le_noiseErr_of_resolvent hk hX hR hXsub hM η hunit hU hηM
        (cdot_cgoVec1Neg_self ξ₀ k s)
      (cdot_faceVec_self k _ ξ) (cgoSize_cgoVec1Neg_le_dirBound hk.le hΞ0 ξ₀ hs.le)
      (cgoSize_faceVec_le_dirBound hk.le _ (hball ξ hξ) ξ₀ hs.le) hδ hδ1 hA
  -- integrability of the noisy rows on the ball
  have hBint : ∀ j ξ' i, IntegrableOn (fun ξ => faceK k a i hadm hL χ ξ *
      (noisyB k Ξ A N j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) (closedBall (0 : R2) Ξ) := by
    intro j ξ' i
    by_cases hξ' : ξ' ∈ closedBall (0 : R2) Ξ
    · have e : (fun ξ => noisyB k Ξ A N j ξ' i ξ) =
          fun ξ => noisyPair k A (negVec (faceVec k (faceIso j) ξ')) (faceVec k (faceIso i) ξ) N :=
        funext fun ξ => by simp only [noisyB, hξ', ↓reduceIte]
      have := integrableOn_faceK_noisy hk hX hR hXsub η hunit hadm hL hr hrL hχ hχc hχs hRa
        (negVec (faceVec k (faceIso j) ξ')) i (Pn := fun ξ => noisyB k Ξ A N j ξ' i ξ)
        (by rw [e]; exact measurable_noisyPair_faceVec k hAm _ _ N) (εn := εn)
        (fun ξ hξ => hBB j ξ' hξ' i ξ hξ) (hgm i) (hgG i)
      exact this
    · have e : (fun ξ => faceK k a i hadm hL χ ξ *
          (noisyB k Ξ A N j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) = fun _ => 0 :=
        funext fun ξ => by simp only [noisyB, hξ', ↓reduceIte]; ring
      rw [e]
      exact integrableOn_zero
  have hPint : ∀ i, IntegrableOn (fun ξ => faceK k a i hadm hL χ ξ *
      (noisyFaceP k A ξ₀ s N i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) (closedBall (0 : R2) Ξ) :=
    fun i => integrableOn_faceK_noisy hk hX hR hXsub η hunit hadm hL hr hrL hχ hχc hχs hRa
      (cgoVec1Neg ξ₀ k s) i (Pn := fun ξ => noisyFaceP k A ξ₀ s N i ξ)
      (measurable_noisyPair_faceVec k hAm _ _ N) (hPP i) (hgm i) (hgG i)
  refine ⟨hgm, hgG, hBint, hPint, fun j ξ' => g j ξ' - noisyA₀ k A ξ₀ s N j ξ' -
    ∑ i : Fin 6, ∫ ξ in closedBall (0 : R2) Ξ, faceK k a i hadm hL χ ξ *
      (noisyB k Ξ A N j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ)), ?_, ?_⟩
  · intro j
    exact Eventually.of_forall fun ξ' _ => by ring
  · intro j
    have hE := hEquation_hSol hk (cdot_cgoVec2_self ξ₀ k s) hadm hL hRL hr hrL hχ hχc hχs hχa hRa
      hX hR hXsub η hunit V hV j
    filter_upwards [hE] with ξ' hrow hξ'
    have hK := fun i => (faceK_integrable hk hadm hL hr hrL hχ hχc hχs hR.le hRa i).2
    have hBt : ∀ i, IntegrableOn (fun ξ => faceK k a i hadm hL χ ξ *
        (pairB k hX hR hXsub η j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ)))
        (closedBall (0 : R2) Ξ) := fun i =>
      integrableOn_faceK_cwPair hk hX hR hXsub η hunit hadm hL hr hrL hχ hχc hχs hRa
        (negVec (faceVec k (faceIso j) ξ')) Ξ hgm hgG i
    have hT := norm_trueTail_le hk hX hR hXsub hM η hηM hunit
      hU hadm hL hr hrL hχ hχc hχs
      hRa V hCg0 hCg j (hball ξ' hξ') hΞ
    have hrow' := norm_row_resid_le (R := R) (k := k) (Ξ := Ξ)
      (K := fun i => faceK k a i hadm hL χ) (B := fun i ξ => pairB k hX hR hXsub η j ξ' i ξ)
      (B' := fun i ξ => noisyB k Ξ A N j ξ' i ξ) (g := g) hεn0 hG0 hK hBt (hBint j ξ') hR.le
      hrow (hAA j ξ' hξ') (fun i ξ hξ => hBB j ξ' hξ' i ξ hξ) hgG hT
    refine hrow'.trans ?_
    have hFM := faceMass_le_faceMassBound hk hadm hL hr hrL hχ hχc hχs hR.le hRa
    have hfm : (∑ i : Fin 6, ∫ ξ : R2, ‖faceK k a i hadm hL χ ξ‖ *
        Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) =
        faceMass k a R hadm hL χ := rfl
    rw [hfm]
    unfold trueResid
    have : εn * (2 + k ^ 2 * trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ * faceMass k a R hadm hL χ) ≤
        εn * (2 + k ^ 2 * trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ *
          faceMassBound k a R hadm hL χ) := by gcongr
    linarith

/-- `NoisyReconstructionAdmissible3D.norm_dataRecon_sub_fourier_le_uncond`:
the passive statement with passivity replaced by non-resonance `hunit` and the resolvent
factor bound `hU : ‖U₀‖ ≤ physTotalBound` (same proof). -/
theorem norm_dataRecon_sub_fourier_le_uncond_of_resolvent {k : ℝ} (hk : 0 < k) (hX : MeasurableSet
    X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (hU : ‖physTotalCLM k hX hR hXsub η hunit‖ ≤ physTotalBound k hR M X)
    (hηM : ‖η‖ ≤ M) (ξ₀ : R3)
    {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (hRL : 4 * R < L)
    (hsM : L * k ^ 2 * M / Real.pi ≤ s) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    {Ξ : ℝ} (hΞ : k / Real.pi ≤ Ξ) {A : R3 → R3 → ℂ} (hAm : Measurable (Function.uncurry A))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ) :
    ‖dataRecon k a hL χ ξ₀ hs Ξ (trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ)
          (trueResid k a R hR M X hL χ ξ₀ hs Ξ (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ))
          (uniformCut k (dirBound k Ξ ξ₀ s) δ) A -
        𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
      reconErrBound k L s M (sqrtVol X) (Real.exp (‖(cgoVec1Neg ξ₀ k s).im‖ * R))
        (Real.exp (‖(cgoVec2 ξ₀ k s).im‖ * R)) (invConst R (cgoVec2 ξ₀ k s) (faddeevQM k L s M))
        (faceMassBound k a R (admissible_cgoVec2 ξ₀ k hs) hL χ)
        (faceTail k a R (admissible_cgoVec2 ξ₀ k hs) hL χ Ξ) (physTotalBound k hR M X)
        (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ)
        (trueResid k a R hR M X hL χ ξ₀ hs Ξ (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ))
        (trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ) := by
  have hadm := admissible_cgoVec2 ξ₀ k hs
  have hsbig : L * k ^ 2 * M / (2 * Real.pi) < s := lt_of_threshold hL hs le_rfl hsM
  have hc_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s :=
    lt_of_threshold hL hs hηM hsM
  obtain ⟨V, hV, -⟩ := (novikov_volume_equation hX hR hXsub η hunit hadm hL (by linarith)
    hc_big).1
  have hS0 : 0 ≤ dirBound k Ξ ξ₀ s := by
    have hΞ0 : 0 ≤ Ξ := le_trans (by positivity) hΞ
    unfold dirBound; positivity
  exact norm_dataRecon_sub_fourier_le_of_resolvent hk hX hR hXsub hM η hunit hU hηM ξ₀ hs hL hRL
      hsbig hr hrL hχ hχc
    hχs hχa hRa hΞ (trueHBound_nonneg R L hM X _ Ξ)
    (trueResid_nonneg hk hR hRa hM X hL hr hrL hχ hχc hχs ξ₀ hs Ξ
      (noiseErr_nonneg hk hR hM X hS0 hδ.le)) hδ hδ1 hA
    ⟨_, noisyAdmissible_hSol_of_resolvent hk hX hR hXsub hM η hunit hU hηM ξ₀ hs hL hRL hsM hr hrL
        hχ hχc hχs hχa
      hRa hΞ hAm hδ hδ1 hA V hV⟩

/-- `NoisyReconstructionChoice3D.norm_dataRecon_sub_fourier_le_omegaSX`:
the passive statement with passivity replaced by non-resonance `hunit` and the resolvent
factor bound `hU : ‖U₀‖ ≤ physTotalBound` (same proof). -/
theorem norm_dataRecon_sub_fourier_le_omegaSX_of_resolvent {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ}
    (hM : 0 ≤ M) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (hU : ‖physTotalCLM k hX hR hXsub η hunit‖ ≤ physTotalBound k hR M X)
    (hηM : ‖η‖ ≤ M) (ξ₀ : R3) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (hRL : 4 * R < L)
    (hsM : L * k ^ 2 * M / Real.pi ≤ s) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    {Cχ : ℝ} (hΔ : ∀ y, ‖Δ χ y‖ ≤ Cχ) (hD : ∀ j y, ‖dirDeriv e3 j χ y‖ ≤ Cχ)
    {Ξ : ℝ} (hΞ : k / Real.pi ≤ Ξ) {A : R3 → R3 → ℂ} (hAm : Measurable (Function.uncurry A))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ) :
    ‖dataRecon k a hL χ ξ₀ hs Ξ (trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ)
          (trueResid k a R hR M X hL χ ξ₀ hs Ξ (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ))
          (uniformCut k (dirBound k Ξ ξ₀ s) δ) A -
        𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
      omegaSX k a R hR M X L r Cχ ξ₀ s Ξ δ := by
  have hΞ0 : 0 ≤ Ξ := le_trans (by positivity) hΞ
  have hS0 : 0 ≤ dirBound k Ξ ξ₀ s := by unfold dirBound; positivity
  have hεn := noiseErr_nonneg hk hR hM X hS0 hδ.le
  have hsbig : L * k ^ 2 * M / (2 * Real.pi) < s := lt_of_threshold hL hs le_rfl hsM
  have hq0 : 0 ≤ faddeevQM k L s M := by unfold faddeevQM; positivity
  have hq1 := faddeevQM_lt_one hs hsbig
  have hFM := faceMassBound_le_faceMassS hk ξ₀ hs hL hr.le hrL.le hχs hΔ hD hR.le hRa
  have hFT := faceTail_le_faceTailS hk ξ₀ hs hL hr.le hrL.le hχs hΔ hD hR.le hRa Ξ
  have hF0 := faceMassBound_nonneg hk (admissible_cgoVec2 ξ₀ k hs) hL hr hrL hχ hχc hχs hR.le hRa
  have hT0 := faceTail_nonneg hk.le hRa (admissible_cgoVec2 ξ₀ k hs) hL χ Ξ
  have hG0 := trueHBound_nonneg R L hM X (cgoVec2 ξ₀ k s) Ξ
  have hCh := trueHConst_nonneg R L hM X (cgoVec2 ξ₀ k s)
  have hΛ := physTotalBound_nonneg hk hR hM X
  have hv := sqrtVol_nonneg X
  have hres0 := trueResid_nonneg hk hR hRa hM X hL hr hrL hχ hχc hχs ξ₀ hs Ξ hεn
  refine (norm_dataRecon_sub_fourier_le_uncond_of_resolvent hk hX hR hXsub hM η hunit hU hηM ξ₀ hs
      hL hRL hsM hr hrL
    hχ hχc hχs hχa hRa hΞ hAm hδ hδ1 hA).trans ?_
  unfold omegaSX
  refine reconErrBound_mono hM hv (Real.exp_pos _).le (Real.exp_pos _).le
    (invConst_nonneg_of_lt_one R _ hq0 hq1) hF0 hT0 hΛ hεn hres0 hG0 hFM hFT ?_
  unfold trueResid trueResidS
  have hE := (Real.exp_pos (2 * Real.pi * R * Ξ)).le
  gcongr

/-- `NoisyReconstructionChoice3D.norm_dataRecon_sub_fourier_le_omega`:
the passive statement with passivity replaced by non-resonance `hunit` and the resolvent
factor bound `hU : ‖U₀‖ ≤ physTotalBound` (same proof). -/
theorem norm_dataRecon_sub_fourier_le_omega_of_resolvent {X : Set R3} {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ}
    (hM : 0 ≤ M) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (hU : ‖physTotalCLM k hX hR hXsub η hunit‖ ≤ physTotalBound k hR M X)
    (hηM : ‖η‖ ≤ M) (ξ₀ : R3) {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r)
    (hrL : r < L / 2) {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    {Cχ : ℝ} (hΔ : ∀ y, ‖Δ χ y‖ ≤ Cχ) (hD : ∀ j y, ‖dirDeriv e3 j χ y‖ ≤ Cχ)
    {A : R3 → R3 → ℂ} (hAm : Measurable (Function.uncurry A)) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (ht : choiceT₀ k L M ≤ choiceT δ)
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ) :
    ∃ hs : 0 < choiceT δ,
      ‖dataRecon k a hL χ ξ₀ hs (choiceT δ ^ 2)
          (trueHBound R L M X (cgoVec2 ξ₀ k (choiceT δ)) (choiceT δ ^ 2))
          (trueResid k a R hR M X hL χ ξ₀ hs (choiceT δ ^ 2)
            (noiseErr k R hR M X (dirBound k (choiceT δ ^ 2) ξ₀ (choiceT δ)) δ))
          (uniformCut k (dirBound k (choiceT δ ^ 2) ξ₀ (choiceT δ)) δ) A -
        𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
      omega k a R hR M X L r Cχ ξ₀ δ := by
  have h1 : 1 ≤ choiceT δ := (one_le_choiceT₀ k L M).trans ht
  have hs : 0 < choiceT δ := by linarith
  refine ⟨hs, ?_⟩
  have hsM : L * k ^ 2 * M / Real.pi ≤ choiceT δ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have hkπ : k / Real.pi ≤ choiceT δ := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  have hΞ : k / Real.pi ≤ choiceT δ ^ 2 := hkπ.trans (by nlinarith)
  exact norm_dataRecon_sub_fourier_le_omegaSX_of_resolvent hk hX hR hXsub hM η hunit hU hηM ξ₀ hs
      hL hRL hsM hr hrL
    hχ hχc hχs hχa hRa hΔ hD hΞ hAm hδ hδ1 hA


end Chain

/-! ### Section 3: the active band -/

section Band

/-- **The active noisy band** `k₁(R, M₂) = (2/√5) k₀(R, M₂)`, with `k₀ = uniformBandRadius R M₂`
the resonance-free band of #795 (`M₂` bounds `‖η‖₂`). -/
def activeNoisyBandRadius (R M : ℝ) : ℝ := 2 / Real.sqrt 5 * uniformBandRadius R M

theorem activeNoisyBandRadius_pos {M : ℝ} (hM : 0 ≤ M) : 0 < activeNoisyBandRadius R M := by
  unfold activeNoisyBandRadius
  have := uniformBandRadius_pos (R := R) hM
  have : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  positivity

/-- On the active band, `k² √(R/2π) M₂ < 4/5`. -/
theorem sq_mul_lt_four_fifths_of_lt {M k : ℝ} (hM : 0 ≤ M) (hk : 0 < k)
    (hkb : k < activeNoisyBandRadius R M) :
    k ^ 2 * (Real.sqrt (R / (2 * Real.pi)) * M) < 4 / 5 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have ht : |Real.sqrt 5 / 2 * k| < uniformBandRadius R M := by
    rw [abs_of_pos (by positivity)]
    unfold activeNoisyBandRadius at hkb
    calc Real.sqrt 5 / 2 * k < Real.sqrt 5 / 2 * (2 / Real.sqrt 5 * uniformBandRadius R M) := by
          gcongr
      _ = uniformBandRadius R M := by field_simp
  have h := sq_mul_lt_one_of_abs_lt hM ht
  rw [mul_pow, div_pow, h5] at h
  have ha : 0 ≤ Real.sqrt (R / (2 * Real.pi)) * M := mul_nonneg (Real.sqrt_nonneg _) hM
  nlinarith

/-- On the active band, `‖V_k η‖ ≤ 4/5` for every `η` with `‖η‖₂ ≤ M₂` (any sign). -/
theorem norm_helmholtzVolumeBilin_le_of_activeBand {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hkb : k < activeNoisyBandRadius R M₂) (η : LInfR3 X)
    (hη2 : ‖lInfToSupportedL2 hX hR hXsub η‖ ≤ M₂) :
    ‖helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ ≤ 4 / 5 := by
  have h := sq_mul_lt_four_fifths_of_lt hM₂ hk hkb
  calc ‖helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖
      ≤ ‖helmholtzVolumeBilin k hX hR hXsub‖ * ‖lInfToSupportedL2 hX hR hXsub η‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * M₂ :=
        mul_le_mul (norm_helmholtzVolumeBilin_le k hX hR hXsub) hη2 (norm_nonneg _)
          (by positivity)
    _ = k ^ 2 * (Real.sqrt (R / (2 * Real.pi)) * M₂) := by ring
    _ ≤ 4 / 5 := h.le

/-- **HEADLINE (AD3), explicit bound.** For every contrast `η ∈ L^∞(X)`, `X ⊆ B̄(0, R)`, of
**any** sign with `‖η‖₂ ≤ M₂` and `‖η‖_∞ ≤ M`, at every frequency
`0 < k < activeNoisyBandRadius R M₂`,
and measurable data `A` within `δ ∈ (0, 1]` of its far field with `t(δ) ≥ choiceT₀`: the
data-only reconstruction of #849 (same parameters, built from the data only) satisfies
`|dataRecon(A) - 𝓕(1_X η)(ξ₀/2π)| ≤ ω(δ)`, `ω` the explicit rate of #849. -/
theorem norm_dataRecon_sub_fourier_le_omega_activeBand {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M M₂ : ℝ}
    (hM : 0 ≤ M) (hM₂ : 0 ≤ M₂) (hkb : k < activeNoisyBandRadius R M₂) (η : LInfR3 X)
    (hη2 : ‖lInfToSupportedL2 hX hR hXsub η‖ ≤ M₂) (hηM : ‖η‖ ≤ M) (ξ₀ : R3) {L : ℝ}
    (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r)
    (hrL : r < L / 2) {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    {Cχ : ℝ} (hΔ : ∀ y, ‖Δ χ y‖ ≤ Cχ) (hD : ∀ j y, ‖dirDeriv e3 j χ y‖ ≤ Cχ)
    {A : R3 → R3 → ℂ} (hAm : Measurable (Function.uncurry A)) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (ht : choiceT₀ k L M ≤ choiceT δ)
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ) :
    ∃ hs : 0 < choiceT δ,
      ‖dataRecon k a hL χ ξ₀ hs (choiceT δ ^ 2)
          (trueHBound R L M X (cgoVec2 ξ₀ k (choiceT δ)) (choiceT δ ^ 2))
          (trueResid k a R hR M X hL χ ξ₀ hs (choiceT δ ^ 2)
            (noiseErr k R hR M X (dirBound k (choiceT δ ^ 2) ξ₀ (choiceT δ)) δ))
          (uniformCut k (dirBound k (choiceT δ ^ 2) ξ₀ (choiceT δ)) δ) A -
        𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
      omega k a R hR M X L r Cχ ξ₀ δ := by
  have hq := norm_helmholtzVolumeBilin_le_of_activeBand hk hX hR hXsub hM₂ hkb η hη2
  have hunit := isUnit_of_norm_le_four_fifths hX hR hXsub η hq
  have hU := norm_physTotalCLM_le_of_lsResolvent hk hX hR hXsub hM η hηM hunit
    (norm_lsResolvent_le_explicit_of_norm_le hk hX hR hXsub hM η hq)
  exact norm_dataRecon_sub_fourier_le_omega_of_resolvent hk hX hR hXsub hM η hunit hU hηM ξ₀ hL
    hRL hr hrL hχ hχc hχs hχa hRa hΔ hD hAm hδ hδ1 ht hA

/-- **CAPSTONE (AD3).** Fix `R, M, M₂`, a cutoff `χ` (`|Δχ|, |∂χ| ≤ Cχ`, `χ = 1` on the cube of side
`a > 10R`) and a frequency `0 < k < activeNoisyBandRadius R M₂`. Then the explicit rate `ω(δ)` of
#849 tends to `0` as `δ → 0⁺`, and for **every** `η ∈ L^∞(X)` with `‖η‖₂ ≤ M₂`, `‖η‖_∞ ≤ M`
(active, passive or mixed) and every measurable `A` within `δ` of its far field (`t(δ) ≥ t₀`),
the data-only reconstruction is within `ω(δ)` of `𝓕(1_X η)(ξ₀/2π)`. -/
theorem noisy_dataOnly_activeBand_3D {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {M M₂ : ℝ} (hM : 0 ≤ M) (hM₂ : 0 ≤ M₂)
    (hkb : k < activeNoisyBandRadius R M₂) (ξ₀ : R3) {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L)
    {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ}
    (hχa : ∀ y ∈ openCube a, χ y = 1) (h10 : 10 * R < a) {Cχ : ℝ} (hCχ : 0 ≤ Cχ)
    (hΔ : ∀ y, ‖Δ χ y‖ ≤ Cχ) (hD : ∀ j y, ‖dirDeriv e3 j χ y‖ ≤ Cχ) :
    Tendsto (omega k a R hR M X L r Cχ ξ₀) (𝓝[>] 0) (𝓝 0) ∧
      ∀ η : LInfR3 X, ‖lInfToSupportedL2 hX hR hXsub η‖ ≤ M₂ → ‖η‖ ≤ M →
        ∀ A : R3 → R3 → ℂ, Measurable (Function.uncurry A) → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          choiceT₀ k L M ≤ choiceT δ →
          (∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
            ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ) →
          ∃ hs : 0 < choiceT δ,
            ‖dataRecon k a hL χ ξ₀ hs (choiceT δ ^ 2)
                (trueHBound R L M X (cgoVec2 ξ₀ k (choiceT δ)) (choiceT δ ^ 2))
                (trueResid k a R hR M X hL χ ξ₀ hs (choiceT δ ^ 2)
                  (noiseErr k R hR M X (dirBound k (choiceT δ ^ 2) ξ₀ (choiceT δ)) δ))
                (uniformCut k (dirBound k (choiceT δ ^ 2) ξ₀ (choiceT δ)) δ) A -
              𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
            omega k a R hR M X L r Cχ ξ₀ δ := by
  have hRa : 2 * R < a := by linarith
  refine ⟨tendsto_omega hk hR hM X hL hr.le hCχ ξ₀ h10, fun η hη2 hηM A hAm δ hδ hδ1 ht hA => ?_⟩
  exact norm_dataRecon_sub_fourier_le_omega_activeBand hk hX hR hXsub hM hM₂ hkb η hη2 hηM ξ₀ hL
    hRL hr hrL hχ hχc hχs hχa hRa hΔ hD hAm hδ hδ1 ht hA

end Band

end MathlibExt.Analysis.Scattering.NoisyDataOnlyActiveBand3D
