/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D
public import MathlibExt.Analysis.Scattering.ExplicitResolventBound3D

/-!
# The noisy data-only reconstruction and its rate (rung NS-4)

`NoisyHEquationResidual3D` (NS-3a) bounds the CGO datum `t_η` read off an approximate solution
`g` of the truncated `h`-equation, with two non-explicit constants left: the face mass
`faceMass = Σᵢ ∫ |K_i| e^{2Rt}` and the tail factor `‖U₀ W_Ξ g‖`. This file makes both explicit,
defines a **regularised reconstruction map that uses the data only**, and assembles its error
against `𝓕(1_X η)(ξ₀/2π)`.

## Main results

* `faceMass_le_faceMassBound`: `faceMass ≤ faceMassBound = Σᵢ (Aᵢ ∫ B_d + Bᵢ c_d ∫ B_{d/2})`,
  `d = a - 2R`, `c_d = (2/d + k)/(2π)`, with the NS-2 face-density constants `Aᵢ, Bᵢ` (the same
  constants as the face tail `faceTail`).
* `norm_physTotalCLM_le_explicit`: for passive `η` with `‖η‖_∞ ≤ M`,
  `‖U₀‖ ≤ physTotalBound = 1 + |X|^{1/2} Λ(k, R, M) k² √(R/2π) M`, `Λ` the explicit resolvent
  bound `explicitResolventBound` of `ExplicitResolventBound3D`.
* `norm_truncTransfer_le`: `‖W_Ξ g‖ ≤ |X|^{1/2} (e^{R‖Im ζ‖} + k² G faceMass)` when `|g| ≤ G` on
  the ball.
* `norm_cgoTransform_sub_le_of_truncHEquation_explicit`: the NS-3a headline for passive
  `‖η‖_∞ ≤ M` with every constant explicit except the face-density constants and `∫ B_d`
  (`faceMassBound`, `faceTail`) and `invConst` at `q = L k² M/(2πs)`.
* `noisyRecon` / `dataRecon`: the **regularised reconstruction**. From the data `A` alone (cut
  `N`, face ball `Ξ`, CGO size `s`, bound `G`, tolerance `ε`) build the noisy coefficients
  `Ã₀, B̃, P̃₀, P̃` (`noisyPair` at cut `N`), choose any `g` that is `NoisyAdmissible` (measurable,
  `|g| ≤ G` on the ball, solves the noisy truncated `h`-equation up to `|r| ≤ ε`), and return
  `P̃₀ + Σᵢ ∫_{|ξ|≤Ξ} K_i P̃ᵢ k² gᵢ`. It is defined for every `A` (it is `0` when no admissible `g`
  exists) and never looks at `η`.
* `norm_dataRecon_sub_fourier_le` (**headline**): for passive `η`, `‖η‖_∞ ≤ M`, data within
  `δ ≤ 1` of the far field of `η` on `S² × S²`, at the uniform cut `N = N_S(δ)` of NS-2
  (`S = dirBound k Ξ ξ₀ s`), above the threshold `s > L k² M/2π`, `Ξ ≥ k/π`, and whenever an
  admissible `g` exists:
  `|dataRecon(A) - 𝓕(1_X η)(ξ₀/2π)| ≤ reconErrBound`, an explicit expression in
  `δ, s, Ξ, G, ε` (`noiseErr δ` from NS-1/NS-2, the NS-3 inverse constant, the face constants,
  the explicit `Λ`, and the exact-data rate `L⁴ k² M²/(2πs - L k² M)` of `FaddeevCGOInversion3D`).
* `tendsto_reconErrBound`: as `δ → 0⁺` and `ε → 0` (all else fixed) the bound tends to
  `tailPart Ξ + L⁴ k² M²/(2πs - L k² M)`, the face tail (decaying like `e^{-π(a-2R)Ξ/4}`) plus the
  exact-data rate in `s`.

## Scope

The rate is conditional on the admissible set being non-empty. Showing that the true `h`
(restricted to the ball) is admissible needs an a-priori bound `G` on the true `h` and
measurability of the noisy coefficients in the face variable (data `A` measurable); and the
choice `s(δ), Ξ(δ), G(δ), ε(δ)` with `ω(δ) → 0` needs the face constants as explicit functions of
`s`. Both are left to the next rung. (`NoisyReconstructionAdmissible3D` discharges the first:
the noisy coefficients `B̃` are read only on the rows `|ξ'| ≤ Ξ`, where the noise bound holds.)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D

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
open MathlibExt.Analysis.Scattering.NoisyDataPair3D
open MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D
open MathlibExt.Analysis.Scattering.NoisyHEquationInverseBound3D
open MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D
open MathlibExt.Analysis.Scattering.ExplicitResolventBound3D
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D

variable {X : Set R3}

/-! ### Section 1: the face mass, explicitly -/

section FaceMass

variable {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}

/-- **Explicit face mass** `Σᵢ (Aᵢ ∫ B_d + Bᵢ c_d ∫ B_{d/2})`, `d = a - 2R`,
`c_d = (2/d + k)/(2π)`, `Aᵢ, Bᵢ` the NS-2 face-density constants. -/
def faceMassBound (k a R : ℝ) (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L)
    (χ : R3 → ℂ) : ℝ :=
  ∑ i : Fin 6, (faceDecayA k a i (novKer k h hL) χ *
      (∫ ξ : R2, helmholtzBoundRadial k (a - 2 * R) ‖ξ‖) +
    faceDecayB a i (novKer k h hL) χ * ((2 / (a - 2 * R) + k) / (2 * Real.pi)) *
      (∫ ξ : R2, helmholtzBoundRadial k ((a - 2 * R) / 2) ‖ξ‖))

/-- Pointwise: `|K_i| e^{2Rt} ≤ Aᵢ B_d + Bᵢ c_d B_{d/2}`. -/
theorem norm_faceK_mul_exp_le {k : ℝ} (hk : 0 < k) (h : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r)
    {a R : ℝ} (hR : 0 ≤ R) (hRa : 2 * R < a) (i : Fin 6) (ξ : R2) :
    ‖faceK k a i h hL χ ξ‖ * Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) ≤
      faceDecayA k a i (novKer k h hL) χ * helmholtzBoundRadial k (a - 2 * R) ‖ξ‖ +
        faceDecayB a i (novKer k h hL) χ * ((2 / (a - 2 * R) + k) / (2 * Real.pi)) *
          helmholtzBoundRadial k ((a - 2 * R) / 2) ‖ξ‖ := by
  have hd : 0 < a - 2 * R := by linarith
  have ha : 0 ≤ a := by linarith
  have hq := integrableOn_novikovKernel_ball (k := k) h hL hr hrL.le
  have hχ2 : ContDiff ℝ 2 χ := contDiff_two_of_top hχ
  have h0 : IntegrableOn (fun y => novKer k h hL y * Δ χ y) (facePiece a i) :=
    (integrable_mul_of_integrableOn_ball hq (continuous_laplacian hχ2)
      (hχc.mono' ((subset_tsupport _).trans (tsupport_laplacian_subset χ)))
      ((tsupport_laplacian_subset χ).trans hχs)).integrableOn
  have hj : ∀ j : Fin 3, IntegrableOn (fun y => novKer k h hL y * dirDeriv e3 j χ y)
      (facePiece a i) := fun j =>
    (integrable_mul_of_integrableOn_ball hq (continuous_dirDeriv e3 j hχ2)
      (hasCompactSupport_dirDeriv e3 j hχc) ((tsupport_dirDeriv_subset j χ).trans hχs)).integrableOn
  have hK := norm_faceDensity_le_decay (k := k) ha i h0 hj ξ
  have hA := faceDecayA_nonneg k a i (novKer k h hL) χ
  have hB := faceDecayB_nonneg a i (novKer k h hL) χ
  have hAB : 0 ≤ faceDecayA k a i (novKer k h hL) χ + faceDecayB a i (novKer k h hL) χ * ‖ξ‖ :=
    by positivity
  have hm := NovikovKernelWeylFaces3D.helmholtzBoundRadial_mul_exp_le (k := k) (x₃ := a)
    (by positivity : 0 ≤ 2 * R) hd (by linarith) ‖ξ‖
  have hr2 := mul_helmholtzBoundRadial_le (r := ‖ξ‖) hk hd (k := k)
  have hE := (Real.exp_pos (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))).le
  calc ‖faceK k a i h hL χ ξ‖ * Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))
      ≤ (faceDecayA k a i (novKer k h hL) χ + faceDecayB a i (novKer k h hL) χ * ‖ξ‖) *
          helmholtzBoundRadial k a ‖ξ‖ *
          Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) :=
        mul_le_mul_of_nonneg_right hK hE
    _ = (faceDecayA k a i (novKer k h hL) χ + faceDecayB a i (novKer k h hL) χ * ‖ξ‖) *
          (helmholtzBoundRadial k a ‖ξ‖ *
            Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) := by ring
    _ ≤ (faceDecayA k a i (novKer k h hL) χ + faceDecayB a i (novKer k h hL) χ * ‖ξ‖) *
          helmholtzBoundRadial k (a - 2 * R) ‖ξ‖ := mul_le_mul_of_nonneg_left hm hAB
    _ = faceDecayA k a i (novKer k h hL) χ * helmholtzBoundRadial k (a - 2 * R) ‖ξ‖ +
          faceDecayB a i (novKer k h hL) χ * (‖ξ‖ * helmholtzBoundRadial k (a - 2 * R) ‖ξ‖) := by
        ring
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hr2 hB
        nlinarith

/-- **The face mass is explicit:** `faceMass ≤ faceMassBound`. -/
theorem faceMass_le_faceMassBound {k : ℝ} (hk : 0 < k) (h : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r)
    {a R : ℝ} (hR : 0 ≤ R) (hRa : 2 * R < a) :
    faceMass k a R h hL χ ≤ faceMassBound k a R h hL χ := by
  unfold faceMass faceMassBound
  refine Finset.sum_le_sum fun i _ => ?_
  have hd : 0 < a - 2 * R := by linarith
  have hI1 := integrable_helmholtzBound hk hd.ne' (k := k)
  have hI2 := integrable_helmholtzBound hk (by positivity : (a - 2 * R) / 2 ≠ 0) (k := k)
  have hK := (faceK_integrable hk h hL hr hrL hχ hχc hχs hR hRa i).2
  have hsum : Integrable (fun ξ : R2 =>
      faceDecayA k a i (novKer k h hL) χ * helmholtzBoundRadial k (a - 2 * R) ‖ξ‖ +
        faceDecayB a i (novKer k h hL) χ * ((2 / (a - 2 * R) + k) / (2 * Real.pi)) *
          helmholtzBoundRadial k ((a - 2 * R) / 2) ‖ξ‖) :=
    (hI1.const_mul _).add (hI2.const_mul _)
  refine (integral_mono hK hsum fun ξ =>
    norm_faceK_mul_exp_le hk h hL hr hrL hχ hχc hχs hR hRa i ξ).trans (le_of_eq ?_)
  rw [integral_add (hI1.const_mul _) (hI2.const_mul _), integral_const_mul, integral_const_mul]

theorem faceMassBound_nonneg {k : ℝ} (hk : 0 < k) (h : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r)
    {a R : ℝ} (hR : 0 ≤ R) (hRa : 2 * R < a) : 0 ≤ faceMassBound k a R h hL χ :=
  (faceMass_nonneg k a R h hL χ).trans
    (faceMass_le_faceMassBound hk h hL hr hrL hχ hχc hχs hR hRa)

end FaceMass

/-! ### Section 2: the resolvent factor `‖U₀‖`, explicitly -/

section Resolvent

/-- **Explicit bound for `‖U₀‖`:** `1 + |X|^{1/2} Λ(k, R, M) k² √(R/2π) M`. -/
def physTotalBound (k : ℝ) {R : ℝ} (hR : 0 < R) (M : ℝ) (X : Set R3) : ℝ :=
  1 + sqrtVol X * (explicitResolventBound k hR M * (k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * M))

theorem physTotalBound_nonneg {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {M : ℝ} (hM : 0 ≤ M)
    (X : Set R3) : 0 ≤ physTotalBound k hR M X := by
  unfold physTotalBound explicitResolventBound
  have := (lowerConst_pos hk hR hM).le
  have := sqrtVol_nonneg X
  positivity

/-- **`‖U₀‖ ≤ physTotalBound`** for passive `η` with `‖η‖_∞ ≤ M`. -/
theorem norm_physTotalCLM_le_explicit {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X)
    (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η))) :
    ‖physTotalCLM k hX hR hXsub η hunit‖ ≤ physTotalBound k hR M X := by
  have hΛ := norm_lsResolvent_le_explicit hX hR hXsub hk hM η hp hηM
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

/-! ### Section 3: the size of the truncated transfer -/

section Transfer

variable {R : ℝ} {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}

/-- **`‖W_Ξ g‖ ≤ |X|^{1/2} (e^{R‖Im ζ‖} + k² G faceMass)`** when `|g| ≤ G` on the ball. -/
theorem norm_truncTransfer_le {k : ℝ} (hk : 0 < k) (h : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r)
    {a : ℝ} (hRa : 2 * R < a) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (Ξ : ℝ) {g : Fin 6 → R2 → ℂ} {G : ℝ}
    (hgG : ∀ i, ∀ᵐ ξ : R2, ξ ∈ closedBall (0 : R2) Ξ → ‖g i ξ‖ ≤ G) (hG : 0 ≤ G) :
    ‖truncTransfer k a h hL χ hX hXsub Ξ g‖ ≤
      sqrtVol X * (Real.exp (‖ζ.im‖ * R) + k ^ 2 * G * faceMass k a R h hL χ) := by
  have hsv := sqrtVol_nonneg X
  have hk2 : ‖(((k ^ 2 : ℝ) : ℂ))‖ = k ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hint : ∀ i : Fin 6, ‖∫ ξ : R2, truncIntegrand k a h hL χ hX hXsub Ξ g i ξ‖ ≤
      (∫ ξ : R2, ‖faceK k a i h hL χ ξ‖ *
        Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) *
        (k ^ 2 * G * sqrtVol X) := by
    intro i
    have hK := faceK_integrable hk h hL hr hrL hχ hχc hχs hR.le hRa i
    refine (norm_integral_le_of_norm_le (hK.2.mul_const (k ^ 2 * G * sqrtVol X)) ?_).trans
      (le_of_eq (integral_mul_const _ _))
    filter_upwards [hgG i] with ξ hξ
    have hE := (Real.exp_pos (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))).le
    by_cases hmem : ξ ∈ closedBall (0 : R2) Ξ
    · rw [truncIntegrand, indicator_of_mem hmem, norm_smul, norm_mul, norm_mul, hk2]
      have h1 := norm_cgoPlaneWaveL2_faceVec_le hX hXsub k (faceIso i) ξ
      have h2 := exp_le_exp_two hR.le k ξ
      calc ‖faceK k a i h hL χ ξ‖ * (k ^ 2 * ‖g i ξ‖) *
            ‖cgoPlaneWaveL2 (faceVec k (faceIso i) ξ) hX hXsub‖
          ≤ ‖faceK k a i h hL χ ξ‖ * (k ^ 2 * G) *
              (sqrtVol X * Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) := by
            gcongr
            · exact hξ hmem
            · exact h1.trans (mul_le_mul_of_nonneg_left h2.1 hsv)
        _ = ‖faceK k a i h hL χ ξ‖ *
              Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) *
              (k ^ 2 * G * sqrtVol X) := by ring
    · rw [truncIntegrand, indicator_of_notMem hmem, norm_zero]
      have := norm_nonneg (faceK k a i h hL χ ξ)
      positivity
  calc ‖truncTransfer k a h hL χ hX hXsub Ξ g‖
      ≤ ‖cgoPlaneWaveL2 ζ hX hXsub‖ +
          ∑ i : Fin 6, ‖∫ ξ : R2, truncIntegrand k a h hL χ hX hXsub Ξ g i ξ‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ sqrtVol X * Real.exp (‖ζ.im‖ * R) +
          ∑ i : Fin 6, (∫ ξ : R2, ‖faceK k a i h hL χ ξ‖ *
            Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) *
            (k ^ 2 * G * sqrtVol X) :=
        add_le_add (norm_cgoPlaneWaveL2_le hX hXsub ζ) (Finset.sum_le_sum fun i _ => hint i)
    _ = _ := by rw [← Finset.sum_mul, faceMass]; ring

end Transfer

/-! ### Section 4: the NS-3a headline with explicit constants -/

section Explicit

variable {R : ℝ}

/-- `invConst` is monotone in `q` on `[0, 1)`. -/
theorem invConst_mono (R : ℝ) (ζ : ComplexVec3) {q q' : ℝ} (hq : 0 ≤ q) (hqq : q ≤ q')
    (hq' : q' < 1) : invConst R ζ q ≤ invConst R ζ q' := by
  unfold invConst
  have : q / (1 - q) ≤ q' / (1 - q') :=
    div_le_div₀ (by linarith) hqq (by linarith) (by linarith)
  have := Real.exp_pos (2 * R * ‖ζ.im‖)
  gcongr

/-- The Faddeev contraction ratio at the a-priori bound `M`: `q_M = L k² M / (2πs)`. -/
def faddeevQM (k L s M : ℝ) : ℝ := L * k ^ 2 * M / (2 * Real.pi * s)

theorem faddeevQ_le_faddeevQM (k : ℝ) {L s M : ℝ} (hL : 0 < L) (hs : 0 < s) (η : LInfR3 X)
    (hηM : ‖η‖ ≤ M) : faddeevQ k L s η ≤ faddeevQM k L s M := by
  unfold faddeevQ faddeevQM
  gcongr

theorem faddeevQM_lt_one {k L s M : ℝ} (hs : 0 < s) (hsbig : L * k ^ 2 * M / (2 * Real.pi) < s) :
    faddeevQM k L s M < 1 := by
  unfold faddeevQM
  rw [div_lt_one (by positivity)]
  rw [div_lt_iff₀ (by positivity)] at hsbig
  linarith

/-- **HEADLINE NS-3a, explicit constants.** For passive `η` with `‖η‖_∞ ≤ M`, above the
threshold `s > L k² M/(2π)`: the NS-3a error bound with `faceMass ≤ faceMassBound`,
`‖P‖ ≤ M`, `‖U₀ W_Ξ g‖ ≤ physTotalBound · |X|^{1/2} (e^{R‖Im ζ₂‖} + k² G faceMassBound)`, and
`invConst` at `q_M = L k² M/(2πs)`. -/
theorem norm_cgoTransform_sub_le_of_truncHEquation_explicit {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M)
    (η : LInfR3 X) (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im)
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
  have hunit := isUnit_of_passive hk hX hR hXsub η hp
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
  have hU := norm_physTotalCLM_le_explicit hk hX hR hXsub hM η hp hηM hunit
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

end Explicit

/-! ### Section 5: the regularised data-only reconstruction -/

section Reconstruction

/-- The value read off `g` with pairing data `P₀', P'`:
`P₀' + Σᵢ ∫_{|ξ|≤Ξ} K_i P'_i k² g_i`. -/
def truncValue (k Ξ : ℝ) (K : Fin 6 → R2 → ℂ) (P₀' : ℂ) (P' g : Fin 6 → R2 → ℂ) : ℂ :=
  P₀' + ∑ i : Fin 6, ∫ ξ in closedBall (0 : R2) Ξ, K i ξ * (P' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))

/-- `g` is an **admissible** approximate solution of the truncated `h`-equation with coefficients
`A₀', B'` and value pairings `P'`: measurable, `|g| ≤ G` on the ball, the integrals of the
equation and of the value exist on the ball, and `g` solves the equation up to `|r| ≤ ε`. -/
def NoisyAdmissible (k Ξ G ε : ℝ) (K A₀' : Fin 6 → R2 → ℂ) (B' : Fin 6 → R2 → Fin 6 → R2 → ℂ)
    (P' g : Fin 6 → R2 → ℂ) : Prop :=
  (∀ i, AEStronglyMeasurable (g i) volume) ∧
  (∀ i, ∀ᵐ ξ : R2, ξ ∈ closedBall (0 : R2) Ξ → ‖g i ξ‖ ≤ G) ∧
  (∀ j ξ' i, IntegrableOn (fun ξ => K i ξ * (B' j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ)))
    (closedBall (0 : R2) Ξ)) ∧
  (∀ i, IntegrableOn (fun ξ => K i ξ * (P' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ)))
    (closedBall (0 : R2) Ξ)) ∧
  ∃ ρ : Fin 6 → R2 → ℂ, TruncHEquation k Ξ K A₀' ρ B' g ∧
    ∀ j, ∀ᵐ ξ' : R2, ξ' ∈ closedBall (0 : R2) Ξ → ‖ρ j ξ'‖ ≤ ε

open Classical in
/-- **The regularised reconstruction** from coefficients: the value at any admissible `g`, and `0`
if there is none. -/
def noisyRecon (k Ξ G ε : ℝ) (K A₀' : Fin 6 → R2 → ℂ) (B' : Fin 6 → R2 → Fin 6 → R2 → ℂ)
    (P₀' : ℂ) (P' : Fin 6 → R2 → ℂ) : ℂ :=
  if hex : ∃ g, NoisyAdmissible k Ξ G ε K A₀' B' P' g then truncValue k Ξ K P₀' P' hex.choose
  else 0

/-- Noisy free term `Ã₀ j ξ' = noisyPair(-μⱼ(ξ'), ζ₂)` at cut `N`. -/
def noisyA₀ (k : ℝ) (A : R3 → R3 → ℂ) (ξ₀ : R3) (s : ℝ) (N : ℕ) : Fin 6 → R2 → ℂ :=
  fun j ξ' => noisyPair k A (negVec (faceVec k (faceIso j) ξ')) (cgoVec2 ξ₀ k s) N

open Classical in
/-- Noisy coefficients `B̃ j ξ' i ξ = noisyPair(-μⱼ(ξ'), μᵢ(ξ))` at cut `N`, read only for rows
`|ξ'| ≤ Ξ` (the truncated equation never uses the other rows; outside the ball the row is `0`). -/
def noisyB (k Ξ : ℝ) (A : R3 → R3 → ℂ) (N : ℕ) : Fin 6 → R2 → Fin 6 → R2 → ℂ :=
  fun j ξ' i ξ => if ξ' ∈ closedBall (0 : R2) Ξ then
    noisyPair k A (negVec (faceVec k (faceIso j) ξ')) (faceVec k (faceIso i) ξ) N else 0

/-- Noisy face pairings `P̃ i ξ = noisyPair(-ζ₁, μᵢ(ξ))` at cut `N`. -/
def noisyFaceP (k : ℝ) (A : R3 → R3 → ℂ) (ξ₀ : R3) (s : ℝ) (N : ℕ) : Fin 6 → R2 → ℂ :=
  fun i ξ => noisyPair k A (cgoVec1Neg ξ₀ k s) (faceVec k (faceIso i) ξ) N

/-- **The data-only reconstruction** of `𝓕(1_X η)(ξ₀/2π)` from far-field data `A`: cut `N`,
face ball `Ξ`, CGO size `s`, bound `G`, tolerance `ε`; face densities `K_i` of `ζ₂(ξ₀, k, s)`.
It depends on the data and the parameters only. -/
def dataRecon (k a : ℝ) {L : ℝ} (hL : 0 < L) (χ : R3 → ℂ) (ξ₀ : R3) {s : ℝ} (hs : 0 < s)
    (Ξ G ε : ℝ) (N : ℕ) (A : R3 → R3 → ℂ) : ℂ :=
  noisyRecon k Ξ G ε (fun i => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ)
    (noisyA₀ k A ξ₀ s N) (noisyB k Ξ A N)
    (noisyPair k A (cgoVec1Neg ξ₀ k s) (cgoVec2 ξ₀ k s) N) (noisyFaceP k A ξ₀ s N)

/-- The NS-1/NS-2 noise level of every coefficient at the uniform cut `N_S(δ)`, with the
operator norms replaced by `M` and `physTotalBound`. -/
def noiseErr (k R : ℝ) (hR : 0 < R) (M : ℝ) (X : Set R3) (S δ : ℝ) : ℝ :=
  4 * Real.pi / k ^ 2 * (64 * δ ^ (1 / 4 : ℝ)) +
    pairErrBound k R X M (physTotalBound k hR M X) S S (uniformCut k S δ)

theorem pairErrBound_mono_const (k : ℝ) {R : ℝ} (hR : 0 ≤ R) (X : Set R3) {cP cU cP' cU' : ℝ}
    (hP : 0 ≤ cP) (hU : 0 ≤ cU) (hPP : cP ≤ cP') (hUU : cU ≤ cU') {S : ℝ} (hS : 0 ≤ S) (N : ℕ) :
    pairErrBound k R X cP cU S S N ≤ pairErrBound k R X cP' cU' S S N := by
  unfold pairErrBound
  have h1 := qErrBound_nonneg k hR hS N
  have := sqrtVol_nonneg X
  have := hP.trans hPP
  have := hU.trans hUU
  gcongr

theorem noiseErr_nonneg {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {M : ℝ} (hM : 0 ≤ M)
    (X : Set R3) {S δ : ℝ} (hS : 0 ≤ S) (hδ : 0 ≤ δ) : 0 ≤ noiseErr k R hR M X S δ := by
  unfold noiseErr pairErrBound
  have h1 := qErrBound_nonneg k hR.le hS (uniformCut k S δ)
  have := sqrtVol_nonneg X
  have := physTotalBound_nonneg hk hR hM X
  positivity

variable {R : ℝ}

/-- Each noisy coefficient on the ball is within `noiseErr` of the true one. -/
theorem norm_noisyPair_sub_le_noiseErr {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X)
    (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M)
    {S : ℝ} {μ' μ : ComplexVec3} (hμ' : cdot μ' μ' = (k : ℂ) ^ 2)
    (hμ : cdot μ μ = (k : ℂ) ^ 2) (hS' : cgoSize μ' ≤ S) (hS : cgoSize μ ≤ S)
    {A : R3 → R3 → ℂ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ) :
    ‖noisyPair k A μ' μ (uniformCut k S δ) - cwPair k hX hR hXsub η μ' μ‖ ≤
      noiseErr k R hR M X S δ := by
  have hunit := isUnit_of_passive hk hX hR hXsub η hp
  refine (norm_noisyPair_uniformCut_sub_cwPair_le hk hX hR hXsub η hunit hμ' hμ hS' hS hδ hδ1
    hA).trans ?_
  unfold noiseErr
  have hS0 : 0 ≤ S := (cgoSize_nonneg μ).trans hS
  gcongr
  exact pairErrBound_mono_const k hR.le X (norm_nonneg (pairCLM η)) (norm_nonneg _)
    ((norm_pairCLM_le η).trans hηM) (norm_physTotalCLM_le_explicit hk hX hR hXsub hM η hp hηM hunit)
    hS0 _

/-- The exact-data rate is monotone in the contrast bound. -/
theorem exactRate_mono {k L s m M : ℝ} (hL : 0 < L) (hm : 0 ≤ m) (hmM : m ≤ M)
    (hsbig : L * k ^ 2 * M / (2 * Real.pi) < s) :
    L ^ 4 * k ^ 2 * m ^ 2 / (2 * Real.pi * s - L * k ^ 2 * m) ≤
      L ^ 4 * k ^ 2 * M ^ 2 / (2 * Real.pi * s - L * k ^ 2 * M) := by
  have hpos : 0 < 2 * Real.pi * s - L * k ^ 2 * M := by
    rw [div_lt_iff₀ (by positivity)] at hsbig
    linarith
  have hk2 : 0 ≤ L * k ^ 2 := by positivity
  have hle : 2 * Real.pi * s - L * k ^ 2 * M ≤ 2 * Real.pi * s - L * k ^ 2 * m := by
    nlinarith
  apply div_le_div₀ (by positivity) (by gcongr) hpos hle

/-- **The explicit error bound** of the data-only reconstruction. `εn` is the coefficient noise
level, `e₁ = e^{R‖Im ζ₁‖}`, `e₂ = e^{R‖Im ζ₂‖}`, `κ` the NS-3 inverse constant, `F` the face
mass, `T` the face tail, `Λ` the bound on `‖U₀‖`, `v = |X|^{1/2}`. -/
def reconErrBound (k L s M v e₁ e₂ κ F T Λ εn ε G : ℝ) : ℝ :=
  εn * (1 + k ^ 2 * G * F) +
    M * (v * e₁) * (κ * (k ^ 2 * v * ((εn + εn * k ^ 2 * G * F + ε) * F +
      M * v * (Λ * (v * (e₂ + k ^ 2 * G * F))) * T))) +
    L ^ 4 * k ^ 2 * M ^ 2 / (2 * Real.pi * s - L * k ^ 2 * M)

/-- The value with noisy pairings is within `εn (1 + k² G faceMass)` of the value with the true
pairings (`|P̃ - P| ≤ εn` on the ball). -/
theorem norm_truncValue_sub_le {k Ξ : ℝ} {K : Fin 6 → R2 → ℂ} {P₀ P₀' : ℂ}
    {P P' g : Fin 6 → R2 → ℂ} {εn G : ℝ} (hεn : 0 ≤ εn) (hG : 0 ≤ G)
    (hKm : ∀ i, Integrable (fun ξ : R2 => ‖K i ξ‖ * Real.exp (2 * R *
      Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))))
    (hP : ∀ i, IntegrableOn (fun ξ => K i ξ * (P i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ)))
      (closedBall (0 : R2) Ξ))
    (hP' : ∀ i, IntegrableOn (fun ξ => K i ξ * (P' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ)))
      (closedBall (0 : R2) Ξ))
    (hR : 0 ≤ R) (h₀ : ‖P₀' - P₀‖ ≤ εn)
    (hPP : ∀ i, ∀ ξ ∈ closedBall (0 : R2) Ξ, ‖P' i ξ - P i ξ‖ ≤ εn)
    (hgG : ∀ i, ∀ᵐ ξ : R2, ξ ∈ closedBall (0 : R2) Ξ → ‖g i ξ‖ ≤ G) :
    ‖truncValue k Ξ K P₀' P' g - truncValue k Ξ K P₀ P g‖ ≤
      εn * (1 + k ^ 2 * G * ∑ i : Fin 6, ∫ ξ : R2, ‖K i ξ‖ *
        Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) := by
  have hk2 : ‖(((k ^ 2 : ℝ) : ℂ))‖ = k ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hint : ∀ i : Fin 6, ‖(∫ ξ in closedBall (0 : R2) Ξ,
      K i ξ * (P' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) -
      ∫ ξ in closedBall (0 : R2) Ξ, K i ξ * (P i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))‖ ≤
      (∫ ξ : R2, ‖K i ξ‖ * Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) *
        (εn * k ^ 2 * G) := by
    intro i
    rw [← integral_sub (hP' i) (hP i)]
    refine (norm_integral_le_of_norm_le (((hKm i).integrableOn
      (s := closedBall (0 : R2) Ξ)).mul_const (εn * k ^ 2 * G)) ?_).trans ?_
    · filter_upwards [ae_restrict_of_ae (hgG i), ae_restrict_mem measurableSet_closedBall]
        with ξ hξ hm
      have hE := Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two hR)
        (Real.sqrt_nonneg (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)))
      have e : K i ξ * (P' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ)) -
          K i ξ * (P i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ)) =
          K i ξ * ((P' i ξ - P i ξ) * (((k ^ 2 : ℝ) : ℂ) * g i ξ)) := by ring
      rw [e, norm_mul, norm_mul, norm_mul, hk2]
      have := norm_nonneg (K i ξ)
      calc ‖K i ξ‖ * (‖P' i ξ - P i ξ‖ * (k ^ 2 * ‖g i ξ‖))
          ≤ ‖K i ξ‖ * 1 * (εn * (k ^ 2 * G)) := by
            rw [mul_one]
            gcongr
            · exact hPP i ξ hm
            · exact hξ hm
        _ ≤ ‖K i ξ‖ * Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) *
              (εn * (k ^ 2 * G)) := by gcongr
        _ = _ := by ring
    · rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (setIntegral_le_integral (hKm i)
        (Eventually.of_forall fun ξ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le))
        (by positivity)
  unfold truncValue
  have e : P₀' + ∑ i : Fin 6, (∫ ξ in closedBall (0 : R2) Ξ,
        K i ξ * (P' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) -
      (P₀ + ∑ i : Fin 6, ∫ ξ in closedBall (0 : R2) Ξ,
        K i ξ * (P i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) =
      (P₀' - P₀) + ∑ i : Fin 6, ((∫ ξ in closedBall (0 : R2) Ξ,
        K i ξ * (P' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) -
        ∫ ξ in closedBall (0 : R2) Ξ, K i ξ * (P i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add h₀ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hint i))).trans
    (le_of_eq ?_)
  rw [← Finset.sum_mul]
  ring

/-- The value integrands with the true pairings `cwPair(-ζ₁, μᵢ(ξ))` are integrable on the ball. -/
theorem integrableOn_faceK_cwPair {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ} (h : FaddeevAdmissible ζ b c)
    {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r)
    {a : ℝ} (hRa : 2 * R < a) (μ' : ComplexVec3) (Ξ : ℝ) {g : Fin 6 → R2 → ℂ}
    (hgm : ∀ i, AEStronglyMeasurable (g i) volume) {G : ℝ}
    (hgG : ∀ i, ∀ᵐ ξ : R2, ξ ∈ closedBall (0 : R2) Ξ → ‖g i ξ‖ ≤ G) (i : Fin 6) :
    IntegrableOn (fun ξ => faceK k a i h hL χ ξ * (cwPair k hX hR hXsub η μ'
      (faceVec k (faceIso i) ξ) * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) (closedBall (0 : R2) Ξ) := by
  have hPc := continuous_cwPair_faceVec hX hR hXsub η hunit μ' (faceIso i)
  refine integrableOn_faceK_mul hk h hL hr hrL hχ hχc hχs hR.le hRa i
    ((hPc.aestronglyMeasurable.mul (aestronglyMeasurable_const.mul (hgm i))).restrict)
    (C := ‖pairCLM η‖ * ‖physTotalCLM k hX hR hXsub η hunit‖ *
      (sqrtVol X ^ 2 * Real.exp (‖μ'.im‖ * R)) * (k ^ 2 * |G|)) ?_
  filter_upwards [ae_restrict_of_ae (hgG i), ae_restrict_mem measurableSet_closedBall]
    with ξ hξ hmem
  have hP := norm_cwPair_faceVec_le hX hR hXsub η hunit μ' (faceIso i) ξ
  have h3 := exp_le_exp_two hR.le k ξ
  have hG : ‖g i ξ‖ ≤ |G| := (hξ hmem).trans (le_abs_self G)
  have hk2 : ‖(((k ^ 2 : ℝ) : ℂ))‖ = k ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [norm_mul, norm_mul, hk2]
  have h0 : 0 ≤ ‖pairCLM η‖ * ‖physTotalCLM k hX hR hXsub η hunit‖ *
      (sqrtVol X ^ 2 * Real.exp (‖μ'.im‖ * R)) := by
    have := sqrtVol_nonneg X
    positivity
  calc ‖cwPair k hX hR hXsub η μ' (faceVec k (faceIso i) ξ)‖ * (k ^ 2 * ‖g i ξ‖)
      ≤ (‖pairCLM η‖ * ‖physTotalCLM k hX hR hXsub η hunit‖ *
          (sqrtVol X ^ 2 * Real.exp (‖μ'.im‖ * R)) *
            Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) *
          (k ^ 2 * |G|) := by
        gcongr
        exact hP.trans (mul_le_mul_of_nonneg_left h3.1 h0)
    _ = _ := by ring

/-- `‖x - c⁻¹ t‖ ≤ Y` from `‖c x - t‖ ≤ k² Y`, `c = k²`. -/
theorem norm_sub_inv_mul_le {k : ℝ} (hk : 0 < k) {x t : ℂ} {Y : ℝ}
    (h : ‖((k ^ 2 : ℝ) : ℂ) * x - t‖ ≤ k ^ 2 * Y) :
    ‖x - (((k ^ 2 : ℝ) : ℂ))⁻¹ * t‖ ≤ Y := by
  have hc : (((k ^ 2 : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : k ^ 2 ≠ 0)
  have hk2 : 0 < k ^ 2 := by positivity
  have e : x - (((k ^ 2 : ℝ) : ℂ))⁻¹ * t =
      (((k ^ 2 : ℝ) : ℂ))⁻¹ * (((k ^ 2 : ℝ) : ℂ) * x - t) := by
    field_simp
  rw [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk2]
  rw [inv_mul_le_iff₀ hk2]
  exact h

/-- **HEADLINE (NS-4).** For a passive contrast `‖η‖_∞ ≤ M`, far-field data `A` within
`δ ∈ (0, 1]` of the far field of `η` on `S² × S²`, the uniform cut `N = N_S(δ)`
(`S = dirBound k Ξ ξ₀ s`), `s > L k² M/(2π)`, `Ξ ≥ k/π`, `G, ε ≥ 0`: if the noisy truncated
`h`-equation has an admissible solution, the data-only reconstruction satisfies
`|dataRecon(A) - 𝓕(1_X η)(ξ₀/2π)| ≤ reconErrBound(…)`, every constant explicit (up to the
NS-2 face constants inside `faceMassBound`, `faceTail`). -/
theorem norm_dataRecon_sub_fourier_le {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X)
    (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M) (ξ₀ : R3)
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
  have hunit := isUnit_of_passive hk hX hR hXsub η hp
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
    exact norm_noisyPair_sub_le_noiseErr hk hX hR hXsub hM η hp hηM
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
    exact norm_noisyPair_sub_le_noiseErr hk hX hR hXsub hM η hp hηM
      (by rw [cdot_negVec_self]; exact cdot_faceVec_self k (faceIso j) ξ') (cdot_faceVec_self k _ ξ)
      (cgoSize_negVec_faceVec_le_dirBound hk.le _ (hball ξ' hξ') ξ₀ hs.le)
      (cgoSize_faceVec_le_dirBound hk.le _ (hball ξ hξ) ξ₀ hs.le) hδ hδ1 hA
  have h₀ : ‖noisyPair k A (cgoVec1Neg ξ₀ k s) (cgoVec2 ξ₀ k s)
      (uniformCut k (dirBound k Ξ ξ₀ s) δ) -
      cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (cgoVec2 ξ₀ k s)‖ ≤
      noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ :=
    norm_noisyPair_sub_le_noiseErr hk hX hR hXsub hM η hp hηM (cdot_cgoVec1Neg_self ξ₀ k s)
      (cdot_cgoVec2_self ξ₀ k s) (cgoSize_cgoVec1Neg_le_dirBound hk.le hΞ0 ξ₀ hs.le)
      (cgoSize_cgoVec2_le_dirBound hk.le hΞ0 ξ₀ hs.le) hδ hδ1 hA
  have hPP : ∀ i, ∀ ξ ∈ closedBall (0 : R2) Ξ,
      ‖noisyFaceP k A ξ₀ s (uniformCut k (dirBound k Ξ ξ₀ s) δ) i ξ -
        cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (faceVec k (faceIso i) ξ)‖ ≤
        noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ := fun i ξ hξ =>
    norm_noisyPair_sub_le_noiseErr hk hX hR hXsub hM η hp hηM (cdot_cgoVec1Neg_self ξ₀ k s)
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
  have h3 := norm_cgoTransform_sub_le_of_truncHEquation_explicit hk hX hR hXsub hM η hp hηM ξ₀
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

end Reconstruction

/-! ### Section 6: the bound as the noise vanishes -/

section Limit

/-- The coefficient noise level tends to `0` as `δ → 0⁺` (uniform over the data). -/
theorem tendsto_noiseErr {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) (M : ℝ) (X : Set R3) {S : ℝ}
    (hkS : k ≤ S) : Tendsto (fun δ => noiseErr k R hR M X S δ) (𝓝[>] 0) (𝓝 0) := by
  simp only [noiseErr]
  exact tendsto_uniformPairBound hk R X M (physTotalBound k hR M X) hkS

theorem le_dirBound {k Ξ s : ℝ} (hΞ : 0 ≤ Ξ) (ξ₀ : R3) (hs : 0 ≤ s) : k ≤ dirBound k Ξ ξ₀ s := by
  unfold dirBound
  have := norm_nonneg ξ₀
  have := Real.pi_pos
  nlinarith

/-- At zero noise the bound is the face tail term plus the exact-data rate. -/
theorem reconErrBound_zero (k L s M v e₁ e₂ κ F T Λ G : ℝ) :
    reconErrBound k L s M v e₁ e₂ κ F T Λ 0 0 G =
      M * (v * e₁) * (κ * (k ^ 2 * v * (M * v * (Λ * (v * (e₂ + k ^ 2 * G * F))) * T))) +
        L ^ 4 * k ^ 2 * M ^ 2 / (2 * Real.pi * s - L * k ^ 2 * M) := by
  unfold reconErrBound
  ring

/-- **The bound is continuous in the noise:** as the coefficient noise `εn` and the tolerance
`ε` tend to `0`, `reconErrBound` tends to its zero-noise value (`reconErrBound_zero`). -/
theorem tendsto_reconErrBound (k L s M v e₁ e₂ κ F T Λ G : ℝ) {ι : Type*} {l : Filter ι}
    {εn ε : ι → ℝ} (hεn : Tendsto εn l (𝓝 0)) (hε : Tendsto ε l (𝓝 0)) :
    Tendsto (fun x => reconErrBound k L s M v e₁ e₂ κ F T Λ (εn x) (ε x) G) l
      (𝓝 (reconErrBound k L s M v e₁ e₂ κ F T Λ 0 0 G)) := by
  have hcont : Continuous (fun p : ℝ × ℝ => reconErrBound k L s M v e₁ e₂ κ F T Λ p.1 p.2 G) := by
    unfold reconErrBound
    fun_prop
  exact (hcont.tendsto (0, 0)).comp (hεn.prodMk_nhds hε)

/-- **The data-only bound as `δ → 0⁺`**, with the tolerance `ε(δ) → 0`: the δ-dependent part
of `reconErrBound` vanishes, leaving the face tail term and the exact-data rate. -/
theorem tendsto_dataReconBound {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) (M : ℝ) (X : Set R3)
    {Ξ s : ℝ} (hΞ : 0 ≤ Ξ) (ξ₀ : R3) (hs : 0 ≤ s) (L v e₁ e₂ κ F T G : ℝ) {ε : ℝ → ℝ}
    (hε : Tendsto ε (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun δ => reconErrBound k L s M v e₁ e₂ κ F T (physTotalBound k hR M X)
        (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ) (ε δ) G) (𝓝[>] 0)
      (𝓝 (M * (v * e₁) * (κ * (k ^ 2 * v * (M * v * (physTotalBound k hR M X *
        (v * (e₂ + k ^ 2 * G * F))) * T))) +
        L ^ 4 * k ^ 2 * M ^ 2 / (2 * Real.pi * s - L * k ^ 2 * M))) := by
  rw [← reconErrBound_zero]
  exact tendsto_reconErrBound k L s M v e₁ e₂ κ F T _ G
    (tendsto_noiseErr hk hR M X (le_dirBound hΞ ξ₀ hs)) hε

end Limit

end MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D
