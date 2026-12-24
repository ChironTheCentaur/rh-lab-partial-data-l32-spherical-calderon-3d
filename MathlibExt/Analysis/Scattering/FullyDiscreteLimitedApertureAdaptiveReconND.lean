/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConstructiveLimitedApertureChebyshevDFTReconND
public import MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND

/-!
# 100% Limited-Aperture, Integral-Free, Regularity-Blind, Finite-Dimensional Nonlinear
Diffraction Tomography (`∀ d ≥ 3`)

Track A Central Spine **Step 24**: unifies Steps 19, 20, 21, and 22 into a single end-to-end
nonlinear diffraction tomography solver achieving **ALL FOUR realism properties simultaneously**
in every spatial dimension `d ≥ 3`:
1. **100% Limited-Aperture Real Detector Patch `[φ₁, φ₂] × [θ₁, θ₂] ⊂ S^{d-1}`** (Step 19):
   reads far-field scattering data ONLY at discrete 2D Chebyshev nodes strictly inside any
   arbitrary nonempty patch `[φ₁, φ₂] × [θ₁, θ₂]` — **ZERO full-sphere coverage**!
2. **100% Integral-Free & Measurability-Free** (Step 20):
   replaces the continuous inverse Fourier integral on `ℝᵈ` with a pure finite `d`-dimensional
   lattice sum `fullyDiscreteSynthL2ND` acting on ANY raw lookup table `A_noisy : Rd d → ℝ → ℝ → ℂ`
   with **ZERO integrability and ZERO measurability hypotheses**!
3. **100% Regularity-Blind Stage 1** (Step 22):
   selects the dyadic spatial lattice resolution `K_{ĵ} = 2^{ĵ} - 1` (`0 ≤ ĵ ≤ J_patch(δ)`)
   purely from pairwise `L²` discrepancies via the Lepskii balancing principle — **ZERO knowledge
   of the unknown Sobolev smoothness `α > 0` or energy bound `S_H ≥ 0`**, achieving total sensor
   complexity `O((log(1 / δ))^{(8 + d) / 5})` and the simultaneous limited-aperture oracle rate
   `C_patch_adapt · (log(1 / δ))^{-(2 α / (5 (2 α + d)))}` for EVERY unknown `(α, S_H)`!
4. **100% Finite-Dimensional `Ring.inverse`-Free Stage 2** (Step 21):
   warm-starts `galerkinGaussNewtonIter` strictly inside the finite-dimensional lattice Fourier
   subspace `V_{K₂} ⊂ SupportedL2 X hX` (`finrank ℂ V_{K₂} ≤ (2 K₂ + 1)^d`) using ONLY the finite
   `N_mat`-term polynomial matrix solver (`ZERO Ring.inverse`), reaching the **pure optimal linear
   noise floor `≤ 10 κ δ_gn`** in `⌈log₂(ρ₀ / (2 κ δ_gn))⌉` iterations!

## Main Results

1. **Regularity-Blind Limited-Aperture Dyadic Lepskii Reconstructor (`Section 1`):**
   - `patchAdaptiveFourierErrorConstND`, `patchAdaptiveMaxLatticeOrderND`,
     `patchAdaptiveDyadicHorizonND`, `patchAdaptiveCandidateReconND`, `patchAdaptiveNoiseBoundND`,
     `patchAdaptiveLepskiiIndexND`, `patchAdaptiveLepskiiClosedFormReconND`.
   - `patchAdaptiveLepskii_total_samples_le`: total discrete sensor count strictly inside
     `[φ₁, φ₂] × [θ₁, θ₂]` is `≤ C_tot · (log(1 / δ))^{(8 + d) / 5}` (ZERO `α`, ZERO `S_H`).
   - `patchAdaptiveCandidateReconND_error_decomposition`: per-level bias–variance split across all
     `0 ≤ j ≤ J_patch(δ)`.
   - `patchAdaptiveLepskiiClosedFormReconND_oracle_rate` &
     `patchAdaptiveLepskiiClosedFormReconND_tendsto_zero`: simultaneous unknown-`(α, S_H)` oracle
     rate `O((log(1 / δ))^{-(2 α / (5 (2 α + d)))})` and automatic zero-noise `L²` convergence.
2. **End-to-End Limited-Aperture Regularity-Blind Stage 1 → Finite-Dim Galerkin (`Sec. 2`):**
   - `twoStagePatchAdaptiveGalerkinReconND`,
     `twoStage_patchAdaptiveLepskii_to_finiteDimGalerkin_ND`, and
     `twoStage_patchAdaptiveLepskii_optimal_linear_floor_ND` hitting `≤ 10 κ δ_gn`!
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.FullyDiscreteLimitedApertureAdaptiveReconND

open MeasureTheory Set Filter Topology FourierTransform Metric _root_.InnerProductSpace
open scoped ENNReal NNReal ComplexConjugate Pointwise RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND
open MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND
open MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND
open MathlibExt.Analysis.Scattering.ConstructiveLimitedApertureChebyshevDFTReconND
open MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND
open MathlibExt.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND
open MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND

/-!
## Section 1: Regularity-Blind Limited-Aperture Dyadic Lepskii Reconstructor (`∀ d ≥ 3`)
-/

section LimitedApertureAdaptiveLepskiiND

private theorem patchStripH1_nonneg_aux {φ₁ φ₂ : ℝ} (hφ : φ₁ < φ₂) :
    0 ≤ patchStripH1 φ₁ φ₂ := by
  unfold patchStripH1
  apply Real.log_nonneg
  have hden : 0 < φ₂ - φ₁ := sub_pos.mpr hφ
  have hnum : 0 ≤ 4 * (4 + |(φ₁ + φ₂) / 2|) := by positivity
  linarith [div_nonneg hnum hden.le]

private theorem patchExpGrowthConst_pos_aux {R k φ₁ φ₂ θ₁ θ₂ : ℝ} (hR : 0 < R) (hk : k ≠ 0) :
    0 < patchExpGrowthConst R k φ₁ φ₂ θ₁ θ₂ := by
  unfold patchExpGrowthConst
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  positivity

private theorem patchH2Slope_pos_aux {θ₁ θ₂ k : ℝ} (hθ : θ₁ < θ₂) (hk : k ≠ 0) :
    0 < patchH2Slope θ₁ θ₂ k := by
  unfold patchH2Slope
  have hden : 0 < θ₂ - θ₁ := sub_pos.mpr hθ
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  positivity

theorem patchReconRateConst_pos_ND {R k φ₁ φ₂ θ₁ θ₂ : ℝ} (hR : 0 < R) (hk : k ≠ 0)
    (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) :
    0 < patchReconRateConst R k φ₁ φ₂ θ₁ θ₂ := by
  unfold patchReconRateConst
  have h1 := patchExpGrowthConst_pos_aux (φ₁ := φ₁) (φ₂ := φ₂) (θ₁ := θ₁) (θ₂ := θ₂) hR hk
  have h2 := patchStripH1_nonneg_aux hφ
  have h3 := patchH2Slope_pos_aux hθ hk
  positivity

/-- Regularity-blind pointwise limited-aperture Chebyshev–DFT Fourier error prefactor
`C_F_patch(d, X, R, k, L, M_η, φ₁, φ₂, θ₁, θ₂) > 0` (ZERO dependence on `α`, `S_H`, or `δ`). -/
def patchAdaptiveFourierErrorConstND (d : ℕ) (X : Set (Rd d))
    (R k L M_η φ₁ φ₂ θ₁ θ₂ : ℝ) : ℝ :=
  let C_rate := patchReconRateConst R k φ₁ φ₂ θ₁ θ₂
  let C_amp := k ^ 2 * Real.sqrt (volume X).toReal * M_η *
    (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d))
  (k ^ 2)⁻¹ * (1 / C_rate + 18 * C_amp) + L ^ (d + 1) * k ^ 2 * M_η ^ 2 / Real.pi

theorem patchAdaptiveFourierErrorConstND_pos {d : ℕ} (X : Set (Rd d))
    {R k L M_η φ₁ φ₂ θ₁ θ₂ : ℝ} (hR : 0 < R) (hk : k ≠ 0) (hL : 0 < L)
    (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) (hM_η : 0 ≤ M_η) :
    0 < patchAdaptiveFourierErrorConstND d X R k L M_η φ₁ φ₂ θ₁ θ₂ := by
  unfold patchAdaptiveFourierErrorConstND
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hCrate : 0 < patchReconRateConst R k φ₁ φ₂ θ₁ θ₂ :=
    patchReconRateConst_pos_ND hR hk hφ hθ
  have hCamp : 0 ≤ k ^ 2 * Real.sqrt (volume X).toReal * M_η *
      (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d)) := by positivity
  have h1 : 0 < (k ^ 2)⁻¹ * (1 / patchReconRateConst R k φ₁ φ₂ θ₁ θ₂ +
      18 * (k ^ 2 * Real.sqrt (volume X).toReal * M_η *
        (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d)))) := by positivity
  have h2 : 0 ≤ L ^ (d + 1) * k ^ 2 * M_η ^ 2 / Real.pi := by positivity
  linarith

/-- Regularity-blind maximum limited-aperture lattice order
`K_max_patch(δ) := ⌊L · s_patch(δ) / (π √d)⌋` (ZERO dependence on `α` or `S_H`!). -/
def patchAdaptiveMaxLatticeOrderND (d : ℕ) (R k L φ₁ φ₂ θ₁ θ₂ δ : ℝ) : ℕ :=
  Nat.floor (L * patchReconScaleND R k φ₁ φ₂ θ₁ θ₂ δ / (Real.pi * Real.sqrt d))

/-- Regularity-blind dyadic Lepskii horizon `J_patch(δ) := ⌊log₂(K_max_patch(δ) + 1)⌋`
(ZERO dependence on `α` or `S_H`!). -/
def patchAdaptiveDyadicHorizonND (d : ℕ) (R k L φ₁ φ₂ θ₁ θ₂ δ : ℝ) : ℕ :=
  Nat.log 2 (patchAdaptiveMaxLatticeOrderND d R k L φ₁ φ₂ θ₁ θ₂ δ + 1)

theorem adaptiveLatticeOrder_le_patchMax_of_le_horizon {d : ℕ} {R k L φ₁ φ₂ θ₁ θ₂ δ : ℝ} {j : ℕ}
    (hj : j ≤ patchAdaptiveDyadicHorizonND d R k L φ₁ φ₂ θ₁ θ₂ δ) :
    adaptiveLatticeOrder j ≤ patchAdaptiveMaxLatticeOrderND d R k L φ₁ φ₂ θ₁ θ₂ δ := by
  have hpow : 2 ^ j ≤ 2 ^ patchAdaptiveDyadicHorizonND d R k L φ₁ φ₂ θ₁ θ₂ δ :=
    Nat.pow_le_pow_right (by norm_num) hj
  have hlog : 2 ^ patchAdaptiveDyadicHorizonND d R k L φ₁ φ₂ θ₁ θ₂ δ ≤
      patchAdaptiveMaxLatticeOrderND d R k L φ₁ φ₂ θ₁ θ₂ δ + 1 :=
    Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
  unfold adaptiveLatticeOrder
  omega

/-- **Regularity-Blind, Integral-Free, Measurability-Free Limited-Aperture Candidate Reconstructor
at Dyadic Level `j` (`∀ d ≥ 3`):**
reads `A_noisy` ONLY at discrete 2D Chebyshev nodes strictly inside `[φ₁, φ₂] × [θ₁, θ₂]` and
synthesizes a pure finite `d`-dimensional lattice Fourier sum on `latticeCubeND d (2^j - 1)`. -/
def patchAdaptiveCandidateReconND {d : ℕ} (hd : 3 ≤ d) {L : ℝ} (hL : 0 < L)
    (φ₁ φ₂ θ₁ θ₂ R k δ : ℝ) (A_noisy : Rd d → ℝ → ℝ → ℂ) (j : ℕ) : L2R d :=
  let s := patchReconScaleND R k φ₁ φ₂ θ₁ θ₂ δ
  let N₁ := patchReconOrder1ND R k φ₁ φ₂ θ₁ θ₂ δ
  let N₂ := patchReconOrder2ND R k φ₁ φ₂ θ₁ θ₂ δ
  fullyDiscreteSynthL2ND hL (latticeCubeND d (adaptiveLatticeOrder j))
    (patchChebDFTFourierEstND hd φ₁ φ₂ θ₁ θ₂ k s N₁ N₂ A_noisy)

/-- **Regularity-Blind Limited-Aperture Variance Envelope `σ_patch(j)` (ZERO `α`, ZERO `S_H`!):**
uses `|patchReconScaleND ...|` so nonnegativity and monotonicity hold unconditionally for ALL
`δ : ℝ` while agreeing identically with `patchReconScaleND` whenever `0 < δ ≤ δ_patch`. -/
def patchAdaptiveNoiseBoundND (d : ℕ) (X : Set (Rd d)) (R k L M_η φ₁ φ₂ θ₁ θ₂ δ : ℝ) (j : ℕ) :
    ℝ :=
  (2 / L) ^ ((d : ℝ) / 2) *
    (patchAdaptiveFourierErrorConstND d X R k L M_η φ₁ φ₂ θ₁ θ₂ /
      |patchReconScaleND R k φ₁ φ₂ θ₁ θ₂ δ|) *
    ((2 : ℝ) ^ j) ^ ((d : ℝ) / 2)

theorem patchAdaptiveNoiseBoundND_nonneg {d : ℕ} (X : Set (Rd d))
    {R k L M_η φ₁ φ₂ θ₁ θ₂ : ℝ} (hR : 0 < R) (hk : k ≠ 0) (hL : 0 < L)
    (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) (hM_η : 0 ≤ M_η) (δ : ℝ) (j : ℕ) :
    0 ≤ patchAdaptiveNoiseBoundND d X R k L M_η φ₁ φ₂ θ₁ θ₂ δ j := by
  unfold patchAdaptiveNoiseBoundND
  have hCF : 0 < patchAdaptiveFourierErrorConstND d X R k L M_η φ₁ φ₂ θ₁ θ₂ :=
    patchAdaptiveFourierErrorConstND_pos X hR hk hL hφ hθ hM_η
  positivity

theorem patchAdaptiveNoiseBoundND_mono {d : ℕ} (X : Set (Rd d))
    {R k L M_η φ₁ φ₂ θ₁ θ₂ : ℝ} (hR : 0 < R) (hk : k ≠ 0) (hL : 0 < L)
    (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) (hM_η : 0 ≤ M_η) (δ : ℝ) {j m : ℕ} (hjm : j ≤ m) :
    patchAdaptiveNoiseBoundND d X R k L M_η φ₁ φ₂ θ₁ θ₂ δ j ≤
      patchAdaptiveNoiseBoundND d X R k L M_η φ₁ φ₂ θ₁ θ₂ δ m := by
  unfold patchAdaptiveNoiseBoundND
  have hCF : 0 < patchAdaptiveFourierErrorConstND d X R k L M_η φ₁ φ₂ θ₁ θ₂ :=
    patchAdaptiveFourierErrorConstND_pos X hR hk hL hφ hθ hM_η
  have hpow : ((2 : ℝ) ^ j) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hjm
  have hrpow : ((2 : ℝ) ^ j) ^ ((d : ℝ) / 2) ≤ ((2 : ℝ) ^ m) ^ ((d : ℝ) / 2) :=
    Real.rpow_le_rpow (by positivity) hpow (by positivity)
  have hpre : 0 ≤ (2 / L) ^ ((d : ℝ) / 2) *
      (patchAdaptiveFourierErrorConstND d X R k L M_η φ₁ φ₂ θ₁ θ₂ /
        |patchReconScaleND R k φ₁ φ₂ θ₁ θ₂ δ|) := by positivity
  exact mul_le_mul_of_nonneg_left hrpow hpre

/-- **REGULARITY-BLIND LIMITED-APERTURE LEPSKII INDEX `ĵ_patch` (`ZERO α`, `ZERO S_H`,
`ZERO` Integrals, `ZERO` Full-Sphere Coverage):**
selects the data-driven dyadic resolution solely from noisy discrete Chebyshev samples strictly
inside `[φ₁, φ₂] × [θ₁, θ₂]`. -/
def patchAdaptiveLepskiiIndexND {d : ℕ} (hd : 3 ≤ d) (X : Set (Rd d))
    {R k L M_η φ₁ φ₂ θ₁ θ₂ : ℝ} (hR : 0 < R) (hk : k ≠ 0) (hL : 0 < L)
    (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) (hM_η : 0 ≤ M_η) (δ : ℝ)
    (A_noisy : Rd d → ℝ → ℝ → ℂ) : ℕ :=
  lepskiiSelectIndex
    (patchAdaptiveCandidateReconND hd hL φ₁ φ₂ θ₁ θ₂ R k δ A_noisy)
    (patchAdaptiveNoiseBoundND d X R k L M_η φ₁ φ₂ θ₁ θ₂ δ)
    (patchAdaptiveDyadicHorizonND d R k L φ₁ φ₂ θ₁ θ₂ δ)
    (patchAdaptiveNoiseBoundND_nonneg X hR hk hL hφ hθ hM_η δ _)

/-- **100% LIMITED-APERTURE, INTEGRAL-FREE, MEASURABILITY-FREE, REGULARITY-BLIND CLOSED-FORM
STAGE-1 RECONSTRUCTOR (`∀ d ≥ 3`):**
evaluates `patchAdaptiveCandidateReconND` at the data-driven Lepskii index `ĵ_patch`. -/
def patchAdaptiveLepskiiClosedFormReconND {d : ℕ} (hd : 3 ≤ d) (X : Set (Rd d))
    {R k L M_η φ₁ φ₂ θ₁ θ₂ : ℝ} (hR : 0 < R) (hk : k ≠ 0) (hL : 0 < L)
    (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) (hM_η : 0 ≤ M_η) (δ : ℝ)
    (A_noisy : Rd d → ℝ → ℝ → ℂ) : L2R d :=
  patchAdaptiveCandidateReconND hd hL φ₁ φ₂ θ₁ θ₂ R k δ A_noisy
    (patchAdaptiveLepskiiIndexND hd X hR hk hL hφ hθ hM_η δ A_noisy)

theorem patchAdaptiveLepskiiIndexND_le_horizon {d : ℕ} (hd : 3 ≤ d) (X : Set (Rd d))
    {R k L M_η φ₁ φ₂ θ₁ θ₂ : ℝ} (hR : 0 < R) (hk : k ≠ 0) (hL : 0 < L)
    (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) (hM_η : 0 ≤ M_η) (δ : ℝ)
    (A_noisy : Rd d → ℝ → ℝ → ℂ) :
    patchAdaptiveLepskiiIndexND hd X hR hk hL hφ hθ hM_η δ A_noisy ≤
      patchAdaptiveDyadicHorizonND d R k L φ₁ φ₂ θ₁ θ₂ δ :=
  lepskiiSelectIndex_le_horizon _ _ _ _

/-- Regularity-blind polylogarithmic total measurement-complexity constant across the ENTIRE
nested limited-aperture dyadic Lepskii family (`0 ≤ j ≤ J_patch(δ)`). -/
def patchAdaptiveTotalSamplesConstND (d : ℕ) (R k L φ₁ φ₂ θ₁ θ₂ : ℝ) : ℝ :=
  (2 * L + 1) ^ d *
    (Real.pi * (2 * patchReconRateConst R k φ₁ φ₂ θ₁ θ₂) ^ ((1 : ℝ) / 5)) ^ (-(d : ℝ)) *
    patchSampleComplexityConstND R k φ₁ φ₂ θ₁ θ₂

/-- **Polylogarithmic Total Limited-Aperture Measurement Complexity (`ZERO α`, `ZERO S_H`):**
all `J_patch(δ) + 1` nested resolutions share a single discrete measurement array strictly inside
`[φ₁, φ₂] × [θ₁, θ₂]`, requiring ONLY `O((log(1 / δ))^{(8 + d) / 5})` scalar readings! -/
theorem patchAdaptiveLepskii_total_samples_le {d : ℕ} (hd : 3 ≤ d)
    {R k L M_η φ₁ φ₂ θ₁ θ₂ δ : ℝ} (hR : 0 < R) (hk : k ≠ 0) (hL : 0 < L)
    (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ patchReconLogThresholdND R k L M_η φ₁ φ₂ θ₁ θ₂) :
    let J := patchAdaptiveDyadicHorizonND d R k L φ₁ φ₂ θ₁ θ₂ δ
    (((latticeCubeND d (adaptiveLatticeOrder J)).card *
        (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ * patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ) : ℕ) : ℝ) ≤
      patchAdaptiveTotalSamplesConstND d R k L φ₁ φ₂ θ₁ θ₂ *
        (Real.log (1 / δ)) ^ ((8 + (d : ℝ)) / 5) := by
  intro J
  set C_rate := patchReconRateConst R k φ₁ φ₂ θ₁ θ₂
  have hCrate_pos : 0 < C_rate := patchReconRateConst_pos_ND hR hk hφ hθ
  set s_min : ℝ := max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi
  have hs_min_ge_pi : Real.pi ≤ s_min := le_max_right _ _
  have hs_min_pos : 0 < s_min := lt_of_lt_of_le Real.pi_pos hs_min_ge_pi
  have hlog_ge : 2 * C_rate * s_min ^ 5 ≤ Real.log (1 / δ) := by
    have h1 := Real.log_le_log hδ_pos hδ_le
    dsimp only [patchReconLogThresholdND] at h1
    rw [Real.log_exp] at h1
    rw [one_div, Real.log_inv]
    linarith
  have hlog_pos : 0 < Real.log (1 / δ) := lt_of_lt_of_le (by positivity) hlog_ge
  set s := patchReconScaleND R k φ₁ φ₂ θ₁ θ₂ δ
  have hs_ge_smin : s_min ≤ s := by
    have hdiv : s_min ^ 5 ≤ Real.log (1 / δ) / (2 * C_rate) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ s_min ^ 5) hdiv
      (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast s_min 5, ← Real.rpow_mul (by positivity : 0 ≤ s_min)] at hpow
    have h5 : ((5 : ℕ) : ℝ) * ((1 : ℝ) / 5) = 1 := by norm_num
    rw [h5, Real.rpow_one] at hpow
    exact hpow
  have hpi_le_s : Real.pi ≤ s := hs_min_ge_pi.trans hs_ge_smin
  have hs_pos : 0 < s := lt_of_lt_of_le Real.pi_pos hpi_le_s
  have h1_le_spi : 1 ≤ s / Real.pi := (one_le_div Real.pi_pos).mpr hpi_le_s
  have hsqd_ge1 : 1 ≤ Real.sqrt d := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg d)]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    linarith
  have hKJ_le : (adaptiveLatticeOrder J : ℝ) ≤ L * (s / Real.pi) := by
    have h1 : (adaptiveLatticeOrder J : ℝ) ≤
        (patchAdaptiveMaxLatticeOrderND d R k L φ₁ φ₂ θ₁ θ₂ δ : ℝ) :=
      Nat.cast_le.mpr (adaptiveLatticeOrder_le_patchMax_of_le_horizon le_rfl)
    have h2 : (patchAdaptiveMaxLatticeOrderND d R k L φ₁ φ₂ θ₁ θ₂ δ : ℝ) ≤
        L * s / (Real.pi * Real.sqrt d) := Nat.floor_le (by positivity)
    have h3 : L * s / (Real.pi * Real.sqrt d) ≤ L * s / Real.pi := by
      have hden : Real.pi ≤ Real.pi * Real.sqrt d := by nlinarith [Real.pi_pos]
      exact div_le_div_of_nonneg_left (by positivity) Real.pi_pos hden
    calc (adaptiveLatticeOrder J : ℝ) ≤ L * s / Real.pi := (h1.trans h2).trans h3
      _ = L * (s / Real.pi) := by ring
  have h2K1_le : 2 * (adaptiveLatticeOrder J : ℝ) + 1 ≤ (2 * L + 1) * (s / Real.pi) := by
    nlinarith
  have hcard_le : ((latticeCubeND d (adaptiveLatticeOrder J)).card : ℝ) ≤
      (2 * L + 1) ^ d * (s / Real.pi) ^ d := by
    rw [card_latticeCubeND]
    push_cast
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h2K1_le d
  have hspi_pow : (s / Real.pi) ^ d =
      (Real.pi * (2 * C_rate) ^ ((1 : ℝ) / 5)) ^ (-(d : ℝ)) *
        (Real.log (1 / δ)) ^ ((d : ℝ) / 5) := by
    have h2C_pos : 0 < (2 * C_rate) ^ ((1 : ℝ) / 5) := Real.rpow_pos_of_pos (by positivity) _
    have hs_fact : s / Real.pi =
        (Real.log (1 / δ)) ^ ((1 : ℝ) / 5) * (Real.pi * (2 * C_rate) ^ ((1 : ℝ) / 5))⁻¹ := by
      dsimp only [s, patchReconScaleND]
      change (Real.log (1 / δ) / (2 * C_rate)) ^ ((1 : ℝ) / 5) / Real.pi = _
      rw [Real.div_rpow hlog_pos.le (by positivity)]
      field_simp [Real.pi_pos.ne', h2C_pos.ne']
    rw [← Real.rpow_natCast (s / Real.pi) d, hs_fact,
      Real.mul_rpow (Real.rpow_nonneg hlog_pos.le _) (by positivity),
      ← Real.rpow_mul hlog_pos.le, Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), mul_comm]
    congr 2
    ring
  have hang := patchChebDFT_angular_sample_complexity_le hR hk hφ hθ hδ_pos hδ_le
  have hlog_comb : (Real.log (1 / δ)) ^ ((d : ℝ) / 5) * (Real.log (1 / δ)) ^ ((8 : ℝ) / 5) =
      (Real.log (1 / δ)) ^ ((8 + (d : ℝ)) / 5) := by
    rw [← Real.rpow_add hlog_pos]
    congr 1
    ring
  rw [Nat.cast_mul]
  calc ((latticeCubeND d (adaptiveLatticeOrder J)).card : ℝ) *
          ((patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ * patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ : ℕ) : ℝ)
      ≤ ((2 * L + 1) ^ d * (s / Real.pi) ^ d) *
          (patchSampleComplexityConstND R k φ₁ φ₂ θ₁ θ₂ * (Real.log (1 / δ)) ^ ((8 : ℝ) / 5)) :=
        mul_le_mul hcard_le hang (Nat.cast_nonneg _) (by positivity)
    _ = patchAdaptiveTotalSamplesConstND d R k L φ₁ φ₂ θ₁ θ₂ *
          ((Real.log (1 / δ)) ^ ((d : ℝ) / 5) * (Real.log (1 / δ)) ^ ((8 : ℝ) / 5)) := by
        rw [hspi_pow]
        unfold patchAdaptiveTotalSamplesConstND
        dsimp only [C_rate]
        ring
    _ = patchAdaptiveTotalSamplesConstND d R k L φ₁ φ₂ θ₁ θ₂ *
          (Real.log (1 / δ)) ^ ((8 + (d : ℝ)) / 5) := by
        rw [hlog_comb]

/-- **Per-Level Bias–Variance Error Decomposition Across the Entire Limited-Aperture Dyadic Family
`0 ≤ j ≤ J_patch(δ)`:**
for EVERY unknown `α > 0`, EVERY unknown `S_H ≥ 0`, and EVERY resolution level `j ≤ J_patch(δ)`:
```
‖u_j - η_L2‖ ≤ L^α · S_H / (2^j)^α + σ_patch(j),
```
using ONLY discrete Chebyshev samples strictly inside `[φ₁, φ₂] × [θ₁, θ₂]`, with ZERO continuous
integrals and ZERO measurability hypotheses on `A_noisy`! -/
theorem patchAdaptiveCandidateReconND_error_decomposition {d : ℕ} (hd : 3 ≤ d)
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {φ₁ φ₂ θ₁ θ₂ : ℝ} (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂)
    (η : LInfRd d X) {M_η α S_H : ℝ} (hM_η : 0 ≤ M_η) (hη : ‖η‖ ≤ M_η)
    (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob_sum : Summable (fun m : Fin d → ℤ =>
      ‖latticeFreqND L m‖ ^ (2 * α) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2))
    (hsob_le : L ^ d * ∑' m : Fin d → ℤ,
      ‖latticeFreqND L m‖ ^ (2 * α) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤ S_H ^ 2)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ patchReconLogThresholdND R k L M_η φ₁ φ₂ θ₁ θ₂)
    (A_noisy : Rd d → ℝ → ℝ → ℂ)
    (hnoise : ∀ (hs : 0 < patchReconScaleND R k φ₁ φ₂ θ₁ θ₂ δ),
      ∀ m ∈ latticeCubeND d
        (adaptiveLatticeOrder (patchAdaptiveDyadicHorizonND d R k L φ₁ φ₂ θ₁ θ₂ δ)),
      ∀ j ∈ Finset.range (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ),
      ∀ ℓ ∈ Finset.range (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ),
        ‖A_noisy (latticeFreqND L m)
            (chebRealNode φ₁ φ₂ (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ) j)
            (chebRealNode θ₁ θ₂ (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ) ℓ) -
          scatteringAmpRealND k η
            (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • latticeFreqND L m) k η hs hRL)
            (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • latticeFreqND L m))
              (chebRealNode φ₁ φ₂ (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ) j)
              (chebRealNode θ₁ θ₂ (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ) ℓ))‖ ≤ δ)
    {j : ℕ} (hj : j ≤ patchAdaptiveDyadicHorizonND d R k L φ₁ φ₂ θ₁ θ₂ δ) :
    ‖patchAdaptiveCandidateReconND hd (by linarith : 0 < L) φ₁ φ₂ θ₁ θ₂ R k δ A_noisy j -
        contrastExtL2ND hX hR hXsub η‖ ≤
      L ^ α * S_H / ((2 : ℝ) ^ j) ^ α +
        patchAdaptiveNoiseBoundND d X R k L M_η φ₁ φ₂ θ₁ θ₂ δ j := by
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hL : 0 < L := by linarith
  set C_rate := patchReconRateConst R k φ₁ φ₂ θ₁ θ₂
  have hCrate_pos : 0 < C_rate := patchReconRateConst_pos_ND hR hk hφ hθ
  set s_min : ℝ := max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi
  have hs_min_ge_pi : Real.pi ≤ s_min := le_max_right _ _
  have hs_min_ge1 : 1 ≤ s_min := le_trans (by linarith [Real.pi_gt_three]) hs_min_ge_pi
  have hlog_ge : 2 * C_rate * s_min ^ 5 ≤ Real.log (1 / δ) := by
    have h1 := Real.log_le_log hδ_pos hδ_le
    dsimp only [patchReconLogThresholdND] at h1
    rw [Real.log_exp] at h1
    rw [one_div, Real.log_inv]
    linarith
  have hlog_pos : 0 < Real.log (1 / δ) := lt_of_lt_of_le (by positivity) hlog_ge
  set s := patchReconScaleND R k φ₁ φ₂ θ₁ θ₂ δ
  have hs_ge_smin : s_min ≤ s := by
    have hdiv : s_min ^ 5 ≤ Real.log (1 / δ) / (2 * C_rate) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ s_min ^ 5) hdiv
      (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast s_min 5, ← Real.rpow_mul (by positivity : 0 ≤ s_min)] at hpow
    have h5 : ((5 : ℕ) : ℝ) * ((1 : ℝ) / 5) = 1 := by norm_num
    rw [h5, Real.rpow_one] at hpow
    exact hpow
  have hks : |k| ≤ s := ((le_max_left _ _).trans (le_max_left _ _)).trans hs_ge_smin
  have hs_double : L * k ^ 2 * M_η / Real.pi ≤ s :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hs_ge_smin
  have hpi_le_s : Real.pi ≤ s := hs_min_ge_pi.trans hs_ge_smin
  have hs_pos : 0 < s := lt_of_lt_of_le Real.pi_pos hpi_le_s
  have hs_ge1 : 1 ≤ s := hs_min_ge1.trans hs_ge_smin
  have hs5 : s ^ 5 = Real.log (1 / δ) / (2 * C_rate) := by
    dsimp only [s, patchReconScaleND]
    rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (by positivity)]
    have h5 : (1 : ℝ) / 5 * ((5 : ℕ) : ℝ) = 1 := by norm_num
    rw [h5, Real.rpow_one]
  have hδ_exp_le : δ * Real.exp (C_rate * s ^ 5) ≤ 1 / (C_rate * s) := by
    have hδ_eq : δ = Real.exp (-(2 * C_rate * s ^ 5)) := by
      have h2 : 2 * C_rate * s ^ 5 = Real.log (1 / δ) := by
        rw [hs5]; field_simp [hCrate_pos.ne']
      rw [h2, one_div, Real.log_inv, neg_neg, Real.exp_log hδ_pos]
    have hprod : δ * Real.exp (C_rate * s ^ 5) = (Real.exp (C_rate * s ^ 5))⁻¹ := by
      rw [hδ_eq, ← Real.exp_add, ← Real.exp_neg]
      congr 1; ring
    rw [hprod, one_div]
    apply inv_anti₀ (by positivity)
    have hs5_ge : s ≤ s ^ 5 := by
      have h4 : 1 ≤ s ^ 4 := one_le_pow₀ hs_ge1
      nlinarith
    calc C_rate * s ≤ C_rate * s ^ 5 := mul_le_mul_of_nonneg_left hs5_ge hCrate_pos.le
      _ ≤ C_rate * s ^ 5 + 1 := by linarith
      _ ≤ Real.exp (C_rate * s ^ 5) := Real.add_one_le_exp _
  set C_amp : ℝ := k ^ 2 * Real.sqrt (volume X).toReal * M_η *
    (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d))
  set C_F : ℝ := patchAdaptiveFourierErrorConstND d X R k L M_η φ₁ φ₂ θ₁ θ₂
  have hCF_pos : 0 < C_F := patchAdaptiveFourierErrorConstND_pos X hR hk hL hφ hθ hM_η
  set N₁ := patchReconOrder1ND R k φ₁ φ₂ θ₁ θ₂ δ
  set N₂ := patchReconOrder2ND R k φ₁ φ₂ θ₁ θ₂ δ
  -- Pointwise limited-aperture Chebyshev-DFT Fourier error `≤ C_F / s` on `latticeCubeND d K_j`.
  have hF_err : ∀ m ∈ latticeCubeND d (adaptiveLatticeOrder j),
      ‖patchChebDFTFourierEstND hd φ₁ φ₂ θ₁ θ₂ k s N₁ N₂ A_noisy (latticeFreqND L m) -
        𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ≤ C_F / s := by
    intro m hm
    have hmJ : m ∈ latticeCubeND d
        (adaptiveLatticeOrder (patchAdaptiveDyadicHorizonND d R k L φ₁ φ₂ θ₁ θ₂ δ)) :=
      latticeCubeND_subset_of_le (adaptiveLatticeOrder_mono hj) hm
    have hK_max : (adaptiveLatticeOrder j : ℝ) ≤ L * s / (Real.pi * Real.sqrt d) :=
      (Nat.cast_le.mpr (adaptiveLatticeOrder_le_patchMax_of_le_horizon hj)).trans
        (Nat.floor_le (by positivity))
    have hsqd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
    have hm_ball : latticeFreqND L m ∈ Metric.closedBall (0 : Rd d) (s / Real.pi) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖latticeFreqND L m‖
          ≤ Real.sqrt d * (adaptiveLatticeOrder j : ℝ) / L :=
            norm_latticeFreqND_le_of_mem_latticeCubeND hL hm
        _ ≤ Real.sqrt d * (L * s / (Real.pi * Real.sqrt d)) / L := by gcongr
        _ = s / Real.pi := by field_simp [hL.ne', Real.pi_pos.ne', hsqd_pos.ne']
    have hρs : Real.pi * (s / Real.pi) ≤ s := by
      rw [mul_div_cancel₀ s Real.pi_pos.ne']
    have hpt := norm_patchChebDFTFourierEstND_sub_fourier_le hd hX hR hXsub hk hRL hφ hθ η hM_η hη
      hks hs_double hpi_le_s hρs hδ_pos.le A_noisy hm_ball
      (fun j' hj' ℓ' hℓ' => hnoise hs_pos m hmJ j' hj' ℓ' hℓ')
    calc ‖patchChebDFTFourierEstND hd φ₁ φ₂ θ₁ θ₂ k s N₁ N₂ A_noisy (latticeFreqND L m) -
            𝓕 (contrastExtND X η) (latticeFreqND L m)‖
        ≤ (k ^ 2)⁻¹ * (δ * Real.exp (C_rate * s ^ 5) + 18 * C_amp / s) +
            L ^ (d + 1) * k ^ 2 * M_η ^ 2 / (Real.pi * s) := hpt
      _ ≤ (k ^ 2)⁻¹ * (1 / (C_rate * s) + 18 * C_amp / s) +
            L ^ (d + 1) * k ^ 2 * M_η ^ 2 / (Real.pi * s) := by gcongr
      _ = C_F / s := by
          dsimp only [C_F, patchAdaptiveFourierErrorConstND, C_amp, C_rate]
          field_simp [hs_pos.ne', Real.pi_pos.ne', hCrate_pos.ne']
  have hgen := norm_fullyDiscreteSynthL2ND_cube_general_sub_le hX hR hXsub hRL η hα hSH
    (by positivity : 0 ≤ C_F / s) hsob_sum hsob_le (adaptiveLatticeOrder j)
    (patchChebDFTFourierEstND hd φ₁ φ₂ θ₁ θ₂ k s N₁ N₂ A_noisy) hF_err
  have hK1_eq : ((adaptiveLatticeOrder j + 1 : ℕ) : ℝ) = (2 : ℝ) ^ j := by
    rw [adaptiveLatticeOrder_add_one]
    push_cast
    rfl
  have hnoise_le :
      (((2 * adaptiveLatticeOrder j + 1 : ℕ) : ℝ) / L) ^ ((d : ℝ) / 2) * (C_F / s) ≤
        patchAdaptiveNoiseBoundND d X R k L M_η φ₁ φ₂ θ₁ θ₂ δ j := by
    have h2K_le : ((2 * adaptiveLatticeOrder j + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ j := by
      have hnat := two_mul_adaptiveLatticeOrder_add_one_le j
      exact_mod_cast hnat
    have hdiv_le : ((2 * adaptiveLatticeOrder j + 1 : ℕ) : ℝ) / L ≤ (2 / L) * (2 : ℝ) ^ j := by
      calc ((2 * adaptiveLatticeOrder j + 1 : ℕ) : ℝ) / L
          ≤ (2 * (2 : ℝ) ^ j) / L := div_le_div_of_nonneg_right h2K_le hL.le
        _ = (2 / L) * (2 : ℝ) ^ j := by ring
    have hrpow_le : (((2 * adaptiveLatticeOrder j + 1 : ℕ) : ℝ) / L) ^ ((d : ℝ) / 2) ≤
        (2 / L) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ j) ^ ((d : ℝ) / 2) := by
      calc (((2 * adaptiveLatticeOrder j + 1 : ℕ) : ℝ) / L) ^ ((d : ℝ) / 2)
          ≤ ((2 / L) * (2 : ℝ) ^ j) ^ ((d : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hdiv_le (by positivity)
        _ = (2 / L) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ j) ^ ((d : ℝ) / 2) :=
            Real.mul_rpow (by positivity) (by positivity)
    unfold patchAdaptiveNoiseBoundND
    dsimp only [C_F, s]
    rw [abs_of_pos hs_pos]
    calc (((2 * adaptiveLatticeOrder j + 1 : ℕ) : ℝ) / L) ^ ((d : ℝ) / 2) * (C_F / s)
        ≤ ((2 / L) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ j) ^ ((d : ℝ) / 2)) * (C_F / s) :=
          mul_le_mul_of_nonneg_right hrpow_le (by positivity)
      _ = (2 / L) ^ ((d : ℝ) / 2) * (C_F / s) * ((2 : ℝ) ^ j) ^ ((d : ℝ) / 2) := by ring
  unfold patchAdaptiveCandidateReconND
  rw [hK1_eq] at hgen
  linarith

/-- Unknown-`(α, S_H)` oracle balance ratio for limited-aperture Lepskii analysis
(appears ONLY in analysis theorems, NEVER in the algorithm!). -/
def patchAdaptiveBalanceRatioND (d : ℕ) (X : Set (Rd d))
    (R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ : ℝ) : ℝ :=
  let C_F := patchAdaptiveFourierErrorConstND d X R k L M_η φ₁ φ₂ θ₁ θ₂
  (L ^ (α + (d : ℝ) / 2) * (S_H + 1) / ((2 : ℝ) ^ ((d : ℝ) / 2) * C_F)) ^
    (2 / (2 * α + (d : ℝ)))

/-- Unknown-`(α, S_H)` minimum CGO scale ensuring the limited-aperture oracle index `j_*` lies
strictly inside the data-driven dyadic horizon `J_patch(δ)` (analysis ONLY). -/
def patchAdaptiveMinScaleND (d : ℕ) (X : Set (Rd d))
    (R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ : ℝ) : ℝ :=
  let s_min := max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi
  let A_bal := patchAdaptiveBalanceRatioND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂
  let p := 2 / (2 * α + (d : ℝ))
  max (max s_min (A_bal ^ (-(1 / p))))
    ((8 * Real.pi * Real.sqrt d * A_bal / L) ^ (1 / (1 - p)))

/-- Unknown-`(α, S_H)` asymptotic noise threshold `δ_patch_adapt > 0` for simultaneous limited-
aperture oracle optimality (analysis ONLY). -/
def patchAdaptiveLepskiiThresholdND (d : ℕ) (X : Set (Rd d))
    (R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ : ℝ) : ℝ :=
  Real.exp (-(2 * patchReconRateConst R k φ₁ φ₂ θ₁ θ₂ *
    (patchAdaptiveMinScaleND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂) ^ 5))

theorem patchAdaptiveLepskiiThresholdND_pos (d : ℕ) (X : Set (Rd d))
    (R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ : ℝ) :
    0 < patchAdaptiveLepskiiThresholdND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ :=
  Real.exp_pos _

theorem patchAdaptiveLepskiiThresholdND_le_patch (d : ℕ) (X : Set (Rd d))
    {R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ : ℝ} (hR : 0 < R) (hk : k ≠ 0)
    (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) :
    patchAdaptiveLepskiiThresholdND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ ≤
      patchReconLogThresholdND R k L M_η φ₁ φ₂ θ₁ θ₂ := by
  unfold patchAdaptiveLepskiiThresholdND patchReconLogThresholdND
  apply Real.exp_le_exp.mpr
  have hCrate : 0 < patchReconRateConst R k φ₁ φ₂ θ₁ θ₂ :=
    patchReconRateConst_pos_ND hR hk hφ hθ
  have hs_le : max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi ≤
      patchAdaptiveMinScaleND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hs_nn : 0 ≤ max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi :=
    le_trans Real.pi_pos.le (le_max_right _ _)
  have hpow5 := pow_le_pow_left₀ hs_nn hs_le 5
  nlinarith

/-- Explicit oracle limited-aperture reconstruction constant `C_patch_adapt` achieved
automatically by the regularity-blind limited-aperture Lepskii reconstructor. -/
def patchAdaptiveReconLogConstND (d : ℕ) (X : Set (Rd d))
    (R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ : ℝ) : ℝ :=
  let C_rate := patchReconRateConst R k φ₁ φ₂ θ₁ θ₂
  let C_F := patchAdaptiveFourierErrorConstND d X R k L M_η φ₁ φ₂ θ₁ θ₂
  let A_bal := patchAdaptiveBalanceRatioND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂
  6 * (8 / L) ^ ((d : ℝ) / 2) * C_F * A_bal ^ ((d : ℝ) / 2) *
    (2 * C_rate) ^ (2 * α / (5 * (2 * α + (d : ℝ))))

theorem patchAdaptiveReconLogConstND_nonneg {d : ℕ} (X : Set (Rd d))
    {R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ : ℝ} (hR : 0 < R) (hk : k ≠ 0) (hL : 0 < L)
    (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) (hM_η : 0 ≤ M_η) (hSH : 0 ≤ S_H) :
    0 ≤ patchAdaptiveReconLogConstND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ := by
  unfold patchAdaptiveReconLogConstND patchAdaptiveBalanceRatioND
  have hCrate : 0 < patchReconRateConst R k φ₁ φ₂ θ₁ θ₂ :=
    patchReconRateConst_pos_ND hR hk hφ hθ
  have hCF : 0 < patchAdaptiveFourierErrorConstND d X R k L M_η φ₁ φ₂ θ₁ θ₂ :=
    patchAdaptiveFourierErrorConstND_pos X hR hk hL hφ hθ hM_η
  positivity

/-- **FLAGSHIP 100% LIMITED-APERTURE, INTEGRAL-FREE, MEASURABILITY-FREE, REGULARITY-BLIND ORACLE
RECONSTRUCTION THEOREM (`∀ d ≥ 3`):**
ONE SINGLE data-driven closed-form reconstructor `patchAdaptiveLepskiiClosedFormReconND` — reading
data ONLY inside any arbitrary nonempty detector patch `[φ₁, φ₂] × [θ₁, θ₂] ⊂ S^{d-1}`, taking
**ZERO knowledge of `α` or `S_H`**, **ZERO continuous integrals**, and **ZERO measurability** on
`A_noisy` — simultaneously achieves for **EVERY unknown `α > 0`** and **EVERY unknown `S_H ≥ 0`**:
1. **Polylogarithmic Patch Sensor Complexity:**
   `(2 K_J + 1)^d · M₁ · M₂ ≤ C_tot · (log(1 / δ))^{(8 + d) / 5}` with EVERY sample node strictly
   inside `[φ₁, φ₂] × [θ₁, θ₂]`;
2. **Exact Limited-Aperture Oracle Rate:**
   ```
   ‖patchAdaptiveLepskiiClosedFormReconND ... δ A_noisy - contrastExtL2ND η‖
     ≤ C_patch_adapt · (log(1 / δ))^{-(2 α / (5 (2 α + d)))}!
   ```
-/
theorem patchAdaptiveLepskiiClosedFormReconND_oracle_rate {d : ℕ} (hd : 3 ≤ d)
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {φ₁ φ₂ θ₁ θ₂ : ℝ} (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂)
    (η : LInfRd d X) {M_η α S_H : ℝ} (hM_η : 0 ≤ M_η) (hη : ‖η‖ ≤ M_η)
    (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob_sum : Summable (fun m : Fin d → ℤ =>
      ‖latticeFreqND L m‖ ^ (2 * α) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2))
    (hsob_le : L ^ d * ∑' m : Fin d → ℤ,
      ‖latticeFreqND L m‖ ^ (2 * α) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤ S_H ^ 2)
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ patchAdaptiveLepskiiThresholdND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂)
    (A_noisy : Rd d → ℝ → ℝ → ℂ)
    (hnoise : ∀ (hs : 0 < patchReconScaleND R k φ₁ φ₂ θ₁ θ₂ δ),
      ∀ m ∈ latticeCubeND d
        (adaptiveLatticeOrder (patchAdaptiveDyadicHorizonND d R k L φ₁ φ₂ θ₁ θ₂ δ)),
      ∀ j ∈ Finset.range (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ),
      ∀ ℓ ∈ Finset.range (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ),
        ‖A_noisy (latticeFreqND L m)
            (chebRealNode φ₁ φ₂ (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ) j)
            (chebRealNode θ₁ θ₂ (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ) ℓ) -
          scatteringAmpRealND k η
            (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • latticeFreqND L m) k η hs hRL)
            (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • latticeFreqND L m))
              (chebRealNode φ₁ φ₂ (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ) j)
              (chebRealNode θ₁ θ₂ (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ) ℓ))‖ ≤ δ) :
    let J := patchAdaptiveDyadicHorizonND d R k L φ₁ φ₂ θ₁ θ₂ δ
    (((latticeCubeND d (adaptiveLatticeOrder J)).card *
        (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ * patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ) : ℕ) : ℝ) ≤
      patchAdaptiveTotalSamplesConstND d R k L φ₁ φ₂ θ₁ θ₂ *
        (Real.log (1 / δ)) ^ ((8 + (d : ℝ)) / 5) ∧
    (∀ j ℓ : ℕ,
      chebRealNode φ₁ φ₂ (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ) j ∈ Set.Icc φ₁ φ₂ ∧
      chebRealNode θ₁ θ₂ (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ) ℓ ∈ Set.Icc θ₁ θ₂) ∧
    ‖patchAdaptiveLepskiiClosedFormReconND hd X hR hk (by linarith : 0 < L) hφ hθ hM_η δ A_noisy -
        contrastExtL2ND hX hR hXsub η‖ ≤
      patchAdaptiveReconLogConstND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
        (Real.log (1 / δ)) ^ (-(2 * α / (5 * (2 * α + (d : ℝ))))) := by
  intro J
  have hL : 0 < L := by linarith
  have hδ_patch : δ ≤ patchReconLogThresholdND R k L M_η φ₁ φ₂ θ₁ θ₂ :=
    hδ_le.trans (patchAdaptiveLepskiiThresholdND_le_patch d X hR hk hφ hθ)
  refine ⟨patchAdaptiveLepskii_total_samples_le hd hR hk hL hφ hθ hδ_pos hδ_patch,
    fun j ℓ => ⟨chebRealNode_mem_Icc hφ _ j, chebRealNode_mem_Icc hθ _ ℓ⟩, ?_⟩
  set C_rate := patchReconRateConst R k φ₁ φ₂ θ₁ θ₂
  have hCrate_pos : 0 < C_rate := patchReconRateConst_pos_ND hR hk hφ hθ
  set C_F := patchAdaptiveFourierErrorConstND d X R k L M_η φ₁ φ₂ θ₁ θ₂
  have hCF_pos : 0 < C_F := patchAdaptiveFourierErrorConstND_pos X hR hk hL hφ hθ hM_η
  set A_bal := patchAdaptiveBalanceRatioND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂
  have hA_pos : 0 < A_bal := by
    dsimp only [A_bal, patchAdaptiveBalanceRatioND]
    exact Real.rpow_pos_of_pos (by positivity) _
  set den : ℝ := 2 * α + (d : ℝ)
  have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hden_pos : 0 < den := by dsimp only [den]; linarith
  set p : ℝ := 2 / den
  have hp_pos : 0 < p := div_pos (by norm_num) hden_pos
  have h1mp_pos : 0 < 1 - p := by
    dsimp only [p, den]
    rw [sub_pos, div_lt_one hden_pos]
    linarith
  set s_adapt := patchAdaptiveMinScaleND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂
  have hs_adapt_ge_pi : Real.pi ≤ s_adapt :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hs_adapt_pos : 0 < s_adapt := lt_of_lt_of_le Real.pi_pos hs_adapt_ge_pi
  have hlog_ge : 2 * C_rate * s_adapt ^ 5 ≤ Real.log (1 / δ) := by
    have h1 := Real.log_le_log hδ_pos hδ_le
    dsimp only [patchAdaptiveLepskiiThresholdND] at h1
    rw [Real.log_exp] at h1
    rw [one_div, Real.log_inv]
    linarith
  have hlog_pos : 0 < Real.log (1 / δ) := lt_of_lt_of_le (by positivity) hlog_ge
  set s := patchReconScaleND R k φ₁ φ₂ θ₁ θ₂ δ
  have hs_ge : s_adapt ≤ s := by
    have hdiv : s_adapt ^ 5 ≤ Real.log (1 / δ) / (2 * C_rate) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ s_adapt ^ 5) hdiv
      (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast s_adapt 5, ← Real.rpow_mul (by positivity : 0 ≤ s_adapt)] at hpow
    have h5 : ((5 : ℕ) : ℝ) * ((1 : ℝ) / 5) = 1 := by norm_num
    rw [h5, Real.rpow_one] at hpow
    exact hpow
  have hs_pos : 0 < s := lt_of_lt_of_le hs_adapt_pos hs_ge
  -- Construct the (unknown!) continuous oracle resolution `r_*` and dyadic index `j_*`.
  set r_star : ℝ := A_bal * s ^ p
  have hr_ge1 : 1 ≤ r_star := by
    have hs1 : A_bal ^ (-(1 / p)) ≤ s :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hs_ge
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hA_pos.le _) hs1 hp_pos.le
    rw [← Real.rpow_mul hA_pos.le] at hpow
    have hexp : -(1 / p) * p = -1 := by field_simp [hp_pos.ne']
    rw [hexp, Real.rpow_neg_one] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow hA_pos.le
    rwa [mul_inv_cancel₀ hA_pos.ne'] at hmul
  have hr_pos : 0 < r_star := lt_of_lt_of_le one_pos hr_ge1
  set j_star : ℕ := Nat.log 2 (Nat.ceil r_star) + 1
  have hceil_pos : 0 < Nat.ceil r_star := Nat.ceil_pos.mpr hr_pos
  have hr_lt_pow : r_star < (2 : ℝ) ^ j_star := by
    have h1 : r_star ≤ (Nat.ceil r_star : ℝ) := Nat.le_ceil r_star
    have h2 : Nat.ceil r_star < 2 ^ j_star :=
      Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Nat.ceil r_star)
    have h2' : (Nat.ceil r_star : ℝ) < (2 : ℝ) ^ j_star := by exact_mod_cast h2
    exact lt_of_le_of_lt h1 h2'
  have hpow_le_4r : (2 : ℝ) ^ j_star ≤ 4 * r_star := by
    have h1 : 2 ^ Nat.log 2 (Nat.ceil r_star) ≤ Nat.ceil r_star :=
      Nat.pow_log_le_self 2 hceil_pos.ne'
    have h1' : (2 : ℝ) ^ Nat.log 2 (Nat.ceil r_star) ≤ (Nat.ceil r_star : ℝ) := by
      exact_mod_cast h1
    have h2 : (Nat.ceil r_star : ℝ) < r_star + 1 := Nat.ceil_lt_add_one hr_pos.le
    have hpow_eq : (2 : ℝ) ^ j_star = 2 * (2 : ℝ) ^ Nat.log 2 (Nat.ceil r_star) := by
      dsimp only [j_star]; rw [pow_succ]; ring
    linarith
  -- Step 1: Verify `j_* ≤ J`.
  have hj_le_J : j_star ≤ J := by
    have hsqd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
    have hs2 : (8 * Real.pi * Real.sqrt d * A_bal / L) ^ (1 / (1 - p)) ≤ s :=
      (le_max_right _ _).trans hs_ge
    have hbase_nn : 0 ≤ 8 * Real.pi * Real.sqrt d * A_bal / L := by positivity
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hs2 h1mp_pos.le
    rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel h1mp_pos.ne', Real.rpow_one] at hpow
    have hs_split : s ^ (1 - p) * s ^ p = s := by
      rw [← Real.rpow_add hs_pos]; norm_num
    have h4r_le : 4 * r_star ≤ L * s / (Real.pi * Real.sqrt d) := by
      have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hs_pos.le p)
      rw [hs_split] at hmul
      have h1 : 8 * Real.pi * Real.sqrt d * r_star / L ≤ s := by
        convert hmul using 1
        dsimp only [r_star]
        ring
      have h2 := (div_le_iff₀ hL).mp h1
      rw [le_div_iff₀ (mul_pos Real.pi_pos hsqd_pos)]
      nlinarith [Real.pi_pos, hsqd_pos, hr_pos]
    have hKmax_lt : L * s / (Real.pi * Real.sqrt d) <
        ((patchAdaptiveMaxLatticeOrderND d R k L φ₁ φ₂ θ₁ θ₂ δ + 1 : ℕ) : ℝ) := by
      unfold patchAdaptiveMaxLatticeOrderND
      push_cast
      exact Nat.lt_floor_add_one _
    have hpow_nat : 2 ^ j_star ≤ patchAdaptiveMaxLatticeOrderND d R k L φ₁ φ₂ θ₁ θ₂ δ + 1 := by
      have hreal : ((2 ^ j_star : ℕ) : ℝ) ≤
          ((patchAdaptiveMaxLatticeOrderND d R k L φ₁ φ₂ θ₁ θ₂ δ + 1 : ℕ) : ℝ) := by
        push_cast at hKmax_lt ⊢
        linarith
      exact Nat.cast_le.mp hreal
    exact Nat.le_log_of_pow_le (by norm_num : 1 < 2) hpow_nat
  -- Step 2: Verify oracle balance `b(j_*) ≤ σ_patch(j_*)`.
  have hbal : L ^ α * S_H / ((2 : ℝ) ^ j_star) ^ α ≤
      patchAdaptiveNoiseBoundND d X R k L M_η φ₁ φ₂ θ₁ θ₂ δ j_star := by
    have hr_pow : r_star ^ (α + (d : ℝ) / 2) =
        L ^ (α + (d : ℝ) / 2) * (S_H + 1) / ((2 : ℝ) ^ ((d : ℝ) / 2) * C_F) * s := by
      dsimp only [r_star]
      rw [Real.mul_rpow hA_pos.le (Real.rpow_nonneg hs_pos.le p)]
      have hexp_A : p * (α + (d : ℝ) / 2) = 1 := by
        dsimp only [p, den]; field_simp [hden_pos.ne']
      have hA_eq : A_bal ^ (α + (d : ℝ) / 2) =
          L ^ (α + (d : ℝ) / 2) * (S_H + 1) / ((2 : ℝ) ^ ((d : ℝ) / 2) * C_F) := by
        dsimp only [A_bal, patchAdaptiveBalanceRatioND]
        rw [← Real.rpow_mul (by positivity), show 2 / (2 * α + (d : ℝ)) * (α + (d : ℝ) / 2) = 1
          by field_simp [hden_pos.ne'], Real.rpow_one]
      have hs_eq : (s ^ p) ^ (α + (d : ℝ) / 2) = s := by
        rw [← Real.rpow_mul hs_pos.le, hexp_A, Real.rpow_one]
      rw [hA_eq, hs_eq]
    have hpow_ge : r_star ^ (α + (d : ℝ) / 2) ≤ ((2 : ℝ) ^ j_star) ^ (α + (d : ℝ) / 2) :=
      Real.rpow_le_rpow hr_pos.le hr_lt_pow.le (by positivity)
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j_star := by positivity
    have h2j_split : ((2 : ℝ) ^ j_star) ^ (α + (d : ℝ) / 2) =
        ((2 : ℝ) ^ j_star) ^ α * ((2 : ℝ) ^ j_star) ^ ((d : ℝ) / 2) :=
      Real.rpow_add h2j_pos _ _
    have hL_split : L ^ (α + (d : ℝ) / 2) = L ^ α * L ^ ((d : ℝ) / 2) :=
      Real.rpow_add hL _ _
    have hdiv_2L : (2 / L) ^ ((d : ℝ) / 2) = (2 : ℝ) ^ ((d : ℝ) / 2) / L ^ ((d : ℝ) / 2) :=
      Real.div_rpow (by norm_num) hL.le _
    change L ^ α * S_H / ((2 : ℝ) ^ j_star) ^ α ≤
      (2 / L) ^ ((d : ℝ) / 2) * (C_F / |s|) * ((2 : ℝ) ^ j_star) ^ ((d : ℝ) / 2)
    rw [abs_of_pos hs_pos, hdiv_2L]
    have h2d2 : 0 < (2 : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have hLd2 : 0 < L ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hL _
    have hmul : L ^ α * S_H ≤
        ((2 : ℝ) ^ ((d : ℝ) / 2) * C_F) / (L ^ ((d : ℝ) / 2) * s) *
          (((2 : ℝ) ^ j_star) ^ α * ((2 : ℝ) ^ j_star) ^ ((d : ℝ) / 2)) := by
      have h1 : L ^ α * (S_H + 1) =
          ((2 : ℝ) ^ ((d : ℝ) / 2) * C_F) / (L ^ ((d : ℝ) / 2) * s) *
            r_star ^ (α + (d : ℝ) / 2) := by
        rw [hr_pow, hL_split]
        field_simp [hs_pos.ne', hCF_pos.ne', h2d2.ne', hLd2.ne']
      calc L ^ α * S_H
          ≤ L ^ α * (S_H + 1) := by gcongr; linarith
        _ = ((2 : ℝ) ^ ((d : ℝ) / 2) * C_F) / (L ^ ((d : ℝ) / 2) * s) *
              r_star ^ (α + (d : ℝ) / 2) := h1
        _ ≤ ((2 : ℝ) ^ ((d : ℝ) / 2) * C_F) / (L ^ ((d : ℝ) / 2) * s) *
              ((2 : ℝ) ^ j_star) ^ (α + (d : ℝ) / 2) := by gcongr
        _ = ((2 : ℝ) ^ ((d : ℝ) / 2) * C_F) / (L ^ ((d : ℝ) / 2) * s) *
              (((2 : ℝ) ^ j_star) ^ α * ((2 : ℝ) ^ j_star) ^ ((d : ℝ) / 2)) := by rw [h2j_split]
    have hden1 : 0 < ((2 : ℝ) ^ j_star) ^ α := Real.rpow_pos_of_pos h2j_pos _
    rw [div_le_iff₀ hden1]
    have hrewrite : (2 : ℝ) ^ ((d : ℝ) / 2) / L ^ ((d : ℝ) / 2) * (C_F / s) *
          ((2 : ℝ) ^ j_star) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ j_star) ^ α =
        ((2 : ℝ) ^ ((d : ℝ) / 2) * C_F) / (L ^ ((d : ℝ) / 2) * s) *
          (((2 : ℝ) ^ j_star) ^ α * ((2 : ℝ) ^ j_star) ^ ((d : ℝ) / 2)) := by
      field_simp [hs_pos.ne', hLd2.ne']
    rw [hrewrite]
    exact hmul
  -- Step 3: Apply abstract Lepskii oracle inequality (`‖u ĵ - η‖ ≤ 6 σ_patch(j_*)`).
  have horacle := (lepskii_oracle_bound
    (u := patchAdaptiveCandidateReconND hd hL φ₁ φ₂ θ₁ θ₂ R k δ A_noisy)
    (b := fun j => L ^ α * S_H / ((2 : ℝ) ^ j) ^ α)
    (σ := patchAdaptiveNoiseBoundND d X R k L M_η φ₁ φ₂ θ₁ θ₂ δ)
    (J := J) (j_star := j_star) (η := contrastExtL2ND hX hR hXsub η)
    (patchAdaptiveNoiseBoundND_nonneg X hR hk hL hφ hθ hM_η δ J)
    (fun j m hjm _ => patchAdaptiveNoiseBoundND_mono X hR hk hL hφ hθ hM_η δ hjm)
    (fun j m hjm _ => by
      have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hjm
      have hrpow : ((2 : ℝ) ^ j) ^ α ≤ ((2 : ℝ) ^ m) ^ α :=
        Real.rpow_le_rpow (by positivity) hpow hα.le
      exact div_le_div_of_nonneg_left (by positivity)
        (Real.rpow_pos_of_pos (by positivity) _) hrpow)
    (fun j hj => patchAdaptiveCandidateReconND_error_decomposition hd hX hR hXsub hk hRL
      hφ hθ η hM_η hη hα hSH hsob_sum hsob_le hδ_pos hδ_patch A_noisy hnoise hj)
    hj_le_J hbal).2
  -- Step 4: Evaluate `6 σ_patch(j_*) ≤ C_patch_adapt · (log(1 / δ))^{-(2 α / (5 (2 α + d)))}`.
  have hσ_le : 6 * patchAdaptiveNoiseBoundND d X R k L M_η φ₁ φ₂ θ₁ θ₂ δ j_star ≤
      patchAdaptiveReconLogConstND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
        (Real.log (1 / δ)) ^ (-(2 * α / (5 * (2 * α + (d : ℝ))))) := by
    have h4r_pow : ((2 : ℝ) ^ j_star) ^ ((d : ℝ) / 2) ≤
        (4 : ℝ) ^ ((d : ℝ) / 2) * A_bal ^ ((d : ℝ) / 2) * s ^ (p * ((d : ℝ) / 2)) := by
      calc ((2 : ℝ) ^ j_star) ^ ((d : ℝ) / 2)
          ≤ (4 * r_star) ^ ((d : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hpow_le_4r
            (by positivity)
        _ = (4 : ℝ) ^ ((d : ℝ) / 2) * r_star ^ ((d : ℝ) / 2) :=
            Real.mul_rpow (by norm_num) hr_pos.le
        _ = (4 : ℝ) ^ ((d : ℝ) / 2) * (A_bal ^ ((d : ℝ) / 2) * (s ^ p) ^ ((d : ℝ) / 2)) := by
            dsimp only [r_star]
            rw [Real.mul_rpow hA_pos.le (Real.rpow_nonneg hs_pos.le p)]
        _ = (4 : ℝ) ^ ((d : ℝ) / 2) * A_bal ^ ((d : ℝ) / 2) * s ^ (p * ((d : ℝ) / 2)) := by
            rw [← Real.rpow_mul hs_pos.le]; ring
    have h8L : (2 / L) ^ ((d : ℝ) / 2) * (4 : ℝ) ^ ((d : ℝ) / 2) = (8 / L) ^ ((d : ℝ) / 2) := by
      rw [← Real.mul_rpow (by positivity) (by norm_num)]
      congr 1; ring
    have hs_exp : s⁻¹ * s ^ (p * ((d : ℝ) / 2)) = s ^ (-(2 * α / (2 * α + (d : ℝ)))) := by
      rw [← Real.rpow_neg_one s, ← Real.rpow_add hs_pos]
      congr 1
      dsimp only [p, den]
      field_simp [hden_pos.ne']
      ring
    have hs_to_log : s ^ (-(2 * α / (2 * α + (d : ℝ)))) =
        (2 * C_rate) ^ (2 * α / (5 * (2 * α + (d : ℝ)))) *
          (Real.log (1 / δ)) ^ (-(2 * α / (5 * (2 * α + (d : ℝ))))) := by
      have hs_fact : s =
          (Real.log (1 / δ)) ^ ((1 : ℝ) / 5) * ((2 * C_rate) ^ ((1 : ℝ) / 5))⁻¹ := by
        dsimp only [s, patchReconScaleND]
        rw [Real.div_rpow hlog_pos.le (by positivity), div_eq_mul_inv]
      rw [hs_fact, Real.mul_rpow (Real.rpow_nonneg hlog_pos.le _) (by positivity),
        ← Real.rpow_mul hlog_pos.le, Real.inv_rpow (by positivity),
        ← Real.rpow_neg (by positivity), neg_neg, ← Real.rpow_mul (by positivity), mul_comm]
      congr 2 <;> field_simp [hden_pos.ne']
    change 6 * ((2 / L) ^ ((d : ℝ) / 2) * (C_F / |s|) * ((2 : ℝ) ^ j_star) ^ ((d : ℝ) / 2)) ≤
      6 * (8 / L) ^ ((d : ℝ) / 2) * C_F * A_bal ^ ((d : ℝ) / 2) *
        (2 * C_rate) ^ (2 * α / (5 * (2 * α + (d : ℝ)))) *
        (Real.log (1 / δ)) ^ (-(2 * α / (5 * (2 * α + (d : ℝ)))))
    rw [abs_of_pos hs_pos]
    calc 6 * ((2 / L) ^ ((d : ℝ) / 2) * (C_F / s) * ((2 : ℝ) ^ j_star) ^ ((d : ℝ) / 2))
        ≤ 6 * ((2 / L) ^ ((d : ℝ) / 2) * (C_F / s) *
            ((4 : ℝ) ^ ((d : ℝ) / 2) * A_bal ^ ((d : ℝ) / 2) * s ^ (p * ((d : ℝ) / 2)))) := by
          gcongr
      _ = 6 * ((2 / L) ^ ((d : ℝ) / 2) * (4 : ℝ) ^ ((d : ℝ) / 2)) * C_F * A_bal ^ ((d : ℝ) / 2) *
            (s⁻¹ * s ^ (p * ((d : ℝ) / 2))) := by ring
      _ = 6 * (8 / L) ^ ((d : ℝ) / 2) * C_F * A_bal ^ ((d : ℝ) / 2) *
            ((2 * C_rate) ^ (2 * α / (5 * (2 * α + (d : ℝ)))) *
              (Real.log (1 / δ)) ^ (-(2 * α / (5 * (2 * α + (d : ℝ)))))) := by
          rw [h8L, hs_exp, hs_to_log]
      _ = 6 * (8 / L) ^ ((d : ℝ) / 2) * C_F * A_bal ^ ((d : ℝ) / 2) *
            (2 * C_rate) ^ (2 * α / (5 * (2 * α + (d : ℝ)))) *
            (Real.log (1 / δ)) ^ (-(2 * α / (5 * (2 * α + (d : ℝ))))) := by ring
  exact horacle.trans hσ_le

/-- **Zero-Noise `L²` Convergence of the Limited-Aperture Regularity-Blind Lepskii Reconstructor:**
for EVERY unknown `α > 0`, `S_H ≥ 0`, and EVERY nonempty detector patch `[φ₁, φ₂] × [θ₁, θ₂]`,
`‖patchAdaptiveLepskiiClosedFormReconND ... δ (A_family δ) - contrastExtL2ND η‖ → 0` as
`δ → 0⁺`! -/
theorem patchAdaptiveLepskiiClosedFormReconND_tendsto_zero {d : ℕ} (hd : 3 ≤ d)
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {φ₁ φ₂ θ₁ θ₂ : ℝ} (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂)
    (η : LInfRd d X) {M_η α S_H : ℝ} (hM_η : 0 ≤ M_η) (hη : ‖η‖ ≤ M_η)
    (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob_sum : Summable (fun m : Fin d → ℤ =>
      ‖latticeFreqND L m‖ ^ (2 * α) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2))
    (hsob_le : L ^ d * ∑' m : Fin d → ℤ,
      ‖latticeFreqND L m‖ ^ (2 * α) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤ S_H ^ 2)
    (A_family : ℝ → Rd d → ℝ → ℝ → ℂ)
    (hnoise_all : ∀ {δ : ℝ}, 0 < δ →
      δ ≤ patchAdaptiveLepskiiThresholdND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ →
      ∀ (hs : 0 < patchReconScaleND R k φ₁ φ₂ θ₁ θ₂ δ),
      ∀ m ∈ latticeCubeND d
        (adaptiveLatticeOrder (patchAdaptiveDyadicHorizonND d R k L φ₁ φ₂ θ₁ θ₂ δ)),
      ∀ j ∈ Finset.range (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ),
      ∀ ℓ ∈ Finset.range (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ),
        ‖A_family δ (latticeFreqND L m)
            (chebRealNode φ₁ φ₂ (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ) j)
            (chebRealNode θ₁ θ₂ (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ) ℓ) -
          scatteringAmpRealND k η
            (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • latticeFreqND L m) k η hs hRL)
            (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • latticeFreqND L m))
              (chebRealNode φ₁ φ₂ (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ) j)
              (chebRealNode θ₁ θ₂ (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ) ℓ))‖ ≤ δ) :
    Tendsto
      (fun δ : ℝ =>
        ‖patchAdaptiveLepskiiClosedFormReconND hd X hR hk (by linarith : 0 < L) hφ hθ hM_η δ
            (A_family δ) - contrastExtL2ND hX hR hXsub η‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  set C := patchAdaptiveReconLogConstND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂
  set p := 2 * α / (5 * (2 * α + (d : ℝ)))
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have htend : Tendsto (fun δ : ℝ => C * (Real.log (1 / δ)) ^ (-p)) (𝓝[>] 0) (𝓝 0) := by
    have hinv : Tendsto (fun δ : ℝ => (1 : ℝ) / δ) (𝓝[>] 0) atTop := by
      simpa only [one_div] using tendsto_inv_nhdsGT_zero
    have hlog : Tendsto (fun δ : ℝ => Real.log (1 / δ)) (𝓝[>] 0) atTop :=
      Real.tendsto_log_atTop.comp hinv
    have hrpow : Tendsto (fun δ : ℝ => (Real.log (1 / δ)) ^ (-p)) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_rpow_neg_atTop hp_pos).comp hlog
    simpa only [mul_zero] using hrpow.const_mul C
  refine squeeze_zero_norm' ?_ htend
  filter_upwards [Ioo_mem_nhdsGT
    (patchAdaptiveLepskiiThresholdND_pos d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂)] with δ hδ
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (patchAdaptiveLepskiiClosedFormReconND_oracle_rate hd hX hR hXsub hk hRL hφ hθ η hM_η hη
    hα hSH hsob_sum hsob_le hδ.1 hδ.2.le (A_family δ) (hnoise_all hδ.1 hδ.2.le)).2.2

end LimitedApertureAdaptiveLepskiiND

/-!
## Section 2: 100% Limited-Aperture, Regularity-Blind Stage 1 → 100% Finite-Dim Galerkin Stage 2
-/

section LimitedApertureAdaptiveTwoStageGalerkinND

/-- Unknown-`(α, S_H)` warm-start threshold guaranteeing Stage 1's limited-aperture regularity-
blind Lepskii reconstructor lands automatically inside Stage 2's Galerkin basin `R_b / 2`. -/
def patchAdaptiveTwoStageWarmStartThresholdND (d : ℕ) (X : Set (Rd d))
    (R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b : ℝ) : ℝ :=
  min (patchAdaptiveLepskiiThresholdND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂)
    (Real.exp (-((max 1
        (2 * patchAdaptiveReconLogConstND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ / R_b)) ^
      (5 * (2 * α + (d : ℝ)) / (2 * α)))))

theorem patchAdaptiveTwoStageWarmStartThresholdND_pos (d : ℕ) (X : Set (Rd d))
    (R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b : ℝ) :
    0 < patchAdaptiveTwoStageWarmStartThresholdND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b :=
  lt_min (patchAdaptiveLepskiiThresholdND_pos d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂) (Real.exp_pos _)

theorem patchAdaptiveReconLogConstND_mul_rpow_le_half_Rb {d : ℕ} (X : Set (Rd d))
    {R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b δ : ℝ} (hR : 0 < R) (hk : k ≠ 0) (hL : 0 < L)
    (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) (hM_η : 0 ≤ M_η) (hα : 0 < α) (hSH : 0 ≤ S_H) (hRb : 0 < R_b)
    (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ patchAdaptiveTwoStageWarmStartThresholdND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b) :
    patchAdaptiveReconLogConstND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
      (Real.log (1 / δ)) ^ (-(2 * α / (5 * (2 * α + (d : ℝ))))) ≤ R_b / 2 := by
  set C := patchAdaptiveReconLogConstND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂
  have hC_nn : 0 ≤ C := patchAdaptiveReconLogConstND_nonneg X hR hk hL hφ hθ hM_η hSH
  set A := max 1 (2 * C / R_b)
  have hA_ge1 : 1 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := lt_of_lt_of_le one_pos hA_ge1
  have hA_ge_ratio : 2 * C / R_b ≤ A := le_max_right _ _
  set p := 2 * α / (5 * (2 * α + (d : ℝ)))
  have hden_pos : 0 < 5 * (2 * α + (d : ℝ)) := by positivity
  have hp_pos : 0 < p := div_pos (by positivity) hden_pos
  have hδ_exp : δ ≤ Real.exp (-(A ^ (5 * (2 * α + (d : ℝ)) / (2 * α)))) :=
    hδ_le.trans (min_le_right _ _)
  have hlog_ge : A ^ (5 * (2 * α + (d : ℝ)) / (2 * α)) ≤ Real.log (1 / δ) := by
    have h1 := Real.log_le_log hδ_pos hδ_exp
    rw [Real.log_exp] at h1
    rw [one_div, Real.log_inv]
    linarith
  have hlog_pos : 0 < Real.log (1 / δ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hA_pos _) hlog_ge
  have hpow_ge : A ≤ (Real.log (1 / δ)) ^ p := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hA_pos.le _) hlog_ge hp_pos.le
    rw [← Real.rpow_mul hA_pos.le] at h1
    have hmul : 5 * (2 * α + (d : ℝ)) / (2 * α) * p = 1 := by
      dsimp only [p]; field_simp [hα.ne', hden_pos.ne']
    rw [hmul, Real.rpow_one] at h1
    exact h1
  have hinv_le : (Real.log (1 / δ)) ^ (-p) ≤ A⁻¹ := by
    rw [Real.rpow_neg hlog_pos.le]
    exact inv_anti₀ hA_pos hpow_ge
  calc C * (Real.log (1 / δ)) ^ (-p)
      ≤ C * A⁻¹ := mul_le_mul_of_nonneg_left hinv_le hC_nn
    _ ≤ R_b / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hA_pos]
        have h1 := (div_le_iff₀ hRb).mp hA_ge_ratio
        linarith

/-- **EXPLICIT 100% LIMITED-APERTURE, INTEGRAL-FREE, REGULARITY-BLIND STAGE 1 → 100% FINITE-
DIMENSIONAL GALERKIN STAGE 2 SOLVER (`∀ d ≥ 3`):**
- **Stage 1:** `patchAdaptiveLepskiiClosedFormReconND` — ONLY samples strictly inside
  `[φ₁, φ₂] × [θ₁, θ₂]`, **ZERO `α`, ZERO `S_H`, ZERO continuous integrals, ZERO measurability**!
- **Stage 2:** `galerkinGaussNewtonIter` — **100% finite-dimensional** inside `V_{K₂}` using ONLY
  the finite `N_mat`-term polynomial matrix solver (**ZERO `Ring.inverse`**)! -/
def twoStagePatchAdaptiveGalerkinReconND {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    {k L M_η φ₁ φ₂ θ₁ θ₂ : ℝ} (hk : k ≠ 0) (hL : 0 < L)
    (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) (hM_η : 0 ≤ M_η) (δ : ℝ)
    (K₂ N_mat : ℕ) (A_noisy : Rd d → ℝ → ℝ → ℂ) (ϕ_data : ι → L2R d) (n : ℕ) :
    SupportedL2 X hX :=
  let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
  let K_pg := multiAnglePapoulisGerchbergCLMND hX Y hY hT
  let P_K2 := galerkinLatticeProjND hX hL K₂
  let η_coarse := projectToSupportedL2 hX
    (patchAdaptiveLepskiiClosedFormReconND hd X hR hk hL hφ hθ hM_η δ A_noisy)
  galerkinGaussNewtonIter S K_pg P_K2 N_mat ϕ_data η_coarse n

/-- **END-TO-END 100% LIMITED-APERTURE, INTEGRAL-FREE, REGULARITY-BLIND STAGE 1 → 100% FINITE-
DIMENSIONAL GALERKIN STAGE 2 THEOREM (`∀ d ≥ 3`):**
simultaneously achieves all four realism guarantees for EVERY unknown `α > 0` and `S_H ≥ 0`,
EVERY `K₂ ≥ patchAdaptiveMaxLatticeOrderND ...`, and EVERY `N_mat ≥ 1`! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem twoStage_patchAdaptiveLepskii_to_finiteDimGalerkin_ND {d : ℕ} {ι : Type*} [Fintype ι]
    [Nonempty ι] (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {φ₁ φ₂ θ₁ θ₂ M_η : ℝ} (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) (hM_η : 0 ≤ M_η) :
    let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
    let κ := Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹
    let M_D := 4 * ‖S.M‖ * ‖S.u₀‖
    let hL : 0 < L := by linarith
    ∃ R_b : ℝ, 0 < R_b ∧
      ∀ {α S_H : ℝ}, 0 < α → 0 ≤ S_H →
        0 < patchAdaptiveTwoStageWarmStartThresholdND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b ∧
        ∀ (η : LInfRd d X), ‖η‖ ≤ M_η →
          ‖lInfToSupportedL2ND hX hR hXsub η‖ ≤ R_b / 2 →
          Summable (fun m : Fin d → ℤ =>
            ‖latticeFreqND L m‖ ^ (2 * α) *
              ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) →
          (L ^ d * ∑' m : Fin d → ℤ,
            ‖latticeFreqND L m‖ ^ (2 * α) *
              ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤ S_H ^ 2) →
          ∀ {δ : ℝ}, 0 < δ →
            δ ≤ patchAdaptiveTwoStageWarmStartThresholdND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b →
          ∀ (A_noisy : Rd d → ℝ → ℝ → ℂ),
            (∀ (hs : 0 < patchReconScaleND R k φ₁ φ₂ θ₁ θ₂ δ),
              ∀ m ∈ latticeCubeND d
                (adaptiveLatticeOrder (patchAdaptiveDyadicHorizonND d R k L φ₁ φ₂ θ₁ θ₂ δ)),
              ∀ j ∈ Finset.range (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ),
              ∀ ℓ ∈ Finset.range (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ),
                ‖A_noisy (latticeFreqND L m)
                    (chebRealNode φ₁ φ₂ (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ) j)
                    (chebRealNode θ₁ θ₂ (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ) ℓ) -
                  scatteringAmpRealND k η
                    (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • latticeFreqND L m) k η hs
                      hRL)
                    (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • latticeFreqND L m))
                      (chebRealNode φ₁ φ₂ (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ) j)
                      (chebRealNode θ₁ θ₂ (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ) ℓ))‖ ≤ δ) →
          ∀ (K₂ N_mat : ℕ),
            patchAdaptiveMaxLatticeOrderND d R k L φ₁ φ₂ θ₁ θ₂ δ ≤ K₂ → 1 ≤ N_mat →
          ∀ (ϕ_δ : ι → L2R d) (δ_gn : ℝ),
            0 ≤ δ_gn →
            2 * (1 + 2 * κ * M_D) * (L ^ α * S_H / ((K₂ + 1 : ℕ) : ℝ) ^ α) +
              4 * κ * δ_gn ≤ R_b / 2 →
            ‖ϕ_δ - S.forwardMap (lInfToSupportedL2ND hX hR hXsub η)‖ ≤ δ_gn →
            let J := patchAdaptiveDyadicHorizonND d R k L φ₁ φ₂ θ₁ θ₂ δ
            let ρ₀ := patchAdaptiveReconLogConstND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
              (Real.log (1 / δ)) ^ (-(2 * α / (5 * (2 * α + (d : ℝ)))))
            let η_star := lInfToSupportedL2ND hX hR hXsub η
            let ε_K2 := L ^ α * S_H / ((K₂ + 1 : ℕ) : ℝ) ^ α
            let floor := (1 + 2 * κ * M_D) * ε_K2 + 2 * κ * δ_gn
            let recon := twoStagePatchAdaptiveGalerkinReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
              (hnorm.trans_lt hα1) hk hL hφ hθ hM_η δ K₂ N_mat A_noisy ϕ_δ
            (Module.finrank ℂ (galerkinLatticeSubspaceND hX hL K₂) ≤ (2 * K₂ + 1) ^ d ∧
              ∀ n : ℕ, recon n ∈ galerkinLatticeSubspaceND hX hL K₂) ∧
            ((((latticeCubeND d (adaptiveLatticeOrder J)).card *
                  (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ * patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ) : ℕ) : ℝ) ≤
                patchAdaptiveTotalSamplesConstND d R k L φ₁ φ₂ θ₁ θ₂ *
                  (Real.log (1 / δ)) ^ ((8 + (d : ℝ)) / 5) ∧
              (∀ j ℓ : ℕ,
                chebRealNode φ₁ φ₂ (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ) j ∈ Set.Icc φ₁ φ₂ ∧
                chebRealNode θ₁ θ₂ (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ) ℓ ∈ Set.Icc θ₁ θ₂) ∧
              ‖recon 0 - η_star‖ ≤ ρ₀ ∧ ρ₀ ≤ R_b / 2) ∧
            (∀ n : ℕ, ‖recon n - η_star‖ ≤
                (1 / 2 : ℝ) ^ n * ρ₀ + 2 * (1 + 2 * κ * M_D) * ε_K2 + 4 * κ * δ_gn) ∧
            (0 < floor → ∀ n : ℕ,
              Nat.ceil (Real.log (ρ₀ / floor) / Real.log 2) ≤ n →
              ‖recon n - η_star‖ ≤ 3 * (1 + 2 * κ * M_D) * ε_K2 + 6 * κ * δ_gn) := by
  intro S κ M_D hL
  have hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1 :=
    hnorm.trans_lt hα1
  let K_pg := multiAnglePapoulisGerchbergCLMND hX Y hY hT
  have hleft : ∀ x : SupportedL2 X hX, K_pg (S.firstBorn x) = x :=
    multiAnglePapoulisGerchbergCLMND_leftInverse (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY
      hXsub hT
  have hK_le : ‖K_pg‖ ≤ κ := norm_multiAnglePapoulisGerchbergCLMND_le hX Y hY hnorm hα1
  obtain ⟨R_b, hRb_pos, href⟩ := exists_galerkinGaussNewton_warmStart_refinement S K_pg hleft hK_le
  refine ⟨R_b, hRb_pos, fun {α S_H} hα hSH =>
    ⟨patchAdaptiveTwoStageWarmStartThresholdND_pos d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b, ?_⟩⟩
  intro η hη hη_half hsob_sum hsob_le δ hδ_pos hδ_le A_noisy hnoise K₂ N_mat hK_le' hN_mat
    ϕ_δ δ_gn hδ_gn hfl_half hgn_noise J ρ₀ η_star ε_K2 floor recon
  have hδ_ad : δ ≤ patchAdaptiveLepskiiThresholdND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ :=
    hδ_le.trans (min_le_left _ _)
  obtain ⟨hcomp, hnodes, hL2⟩ := patchAdaptiveLepskiiClosedFormReconND_oracle_rate hd hX hR hXsub
    hk hRL hφ hθ η hM_η hη hα hSH hsob_sum hsob_le hδ_pos hδ_ad A_noisy hnoise
  let η_coarse := projectToSupportedL2 hX
    (patchAdaptiveLepskiiClosedFormReconND hd X hR hk hL hφ hθ hM_η δ A_noisy)
  have hjhat_le :
      adaptiveLatticeOrder (patchAdaptiveLepskiiIndexND hd X hR hk hL hφ hθ hM_η δ A_noisy) ≤ K₂ :=
    (adaptiveLatticeOrder_le_patchMax_of_le_horizon
      (patchAdaptiveLepskiiIndexND_le_horizon hd X hR hk hL hφ hθ hM_η δ A_noisy)).trans hK_le'
  have hfix : galerkinLatticeProjND hX hL K₂ η_coarse = η_coarse := by
    refine galerkinLatticeProjND_apply_of_mem hX hL K₂ ?_
    dsimp only [η_coarse, patchAdaptiveLepskiiClosedFormReconND, patchAdaptiveCandidateReconND]
    exact projectToSupportedL2_fullyDiscreteSynthL2ND_mem hX hL
      (latticeCubeND_subset_of_le hjhat_le) _
  have hinit_raw : ‖η_coarse - η_star‖ ≤ ρ₀ :=
    (norm_projectToSupportedL2_sub_lInfToSupportedL2ND_le hX hR hXsub _ η).trans hL2
  have hinit : ‖galerkinLatticeProjND hX hL K₂ η_coarse - η_star‖ ≤ ρ₀ := by
    rwa [hfix]
  have hρ₀_le : ρ₀ ≤ R_b / 2 :=
    patchAdaptiveReconLogConstND_mul_rpow_le_half_Rb X hR hk hL hφ hθ hM_η hα hSH hRb_pos
      hδ_pos hδ_le
  have hproj_err : ‖η_star - galerkinLatticeProjND hX hL K₂ η_star‖ ≤ ε_K2 :=
    norm_sub_galerkinLatticeProjND_le hX hR hXsub hRL η hα hSH hsob_sum hsob_le K₂
  have hεK2_nn : 0 ≤ ε_K2 := by
    dsimp only [ε_K2]
    have hK21 : 0 < ((K₂ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K₂)
    positivity
  obtain ⟨hinv, hrate, hiter⟩ := href (galerkinLatticeProjND hX hL K₂)
    (galerkinLatticeProjND_idem hX hL K₂) (norm_galerkinLatticeProjND_le_one hX hL K₂)
    N_mat hN_mat η_star η_coarse ρ₀ ε_K2 δ_gn ϕ_δ hεK2_nn hδ_gn hη_half hinit hρ₀_le
    hproj_err hgn_noise hfl_half
  have hmem_all : ∀ n : ℕ, recon n ∈ galerkinLatticeSubspaceND hX hL K₂ := fun n =>
    (galerkinLatticeSubspaceND hX hL K₂).starProjection_eq_self_iff.mp (hinv n)
  exact ⟨⟨finrank_galerkinLatticeSubspaceND_le hX hL K₂, hmem_all⟩,
    ⟨hcomp, hnodes, hinit, hρ₀_le⟩, hrate, hiter⟩

/-- Noise-balanced Stage-2 Galerkin lattice order paired with limited-aperture regularity-blind
Stage 1. -/
def patchAdaptiveGalerkinNoiseBalancedOrderND (d : ℕ)
    (R k L α S_H φ₁ φ₂ θ₁ θ₂ κ M_D δ δ_gn : ℝ) : ℕ :=
  max (patchAdaptiveMaxLatticeOrderND d R k L φ₁ φ₂ θ₁ θ₂ δ)
    (Nat.ceil (L * ((1 + 2 * κ * M_D) * S_H / (2 * κ * δ_gn)) ^ (1 / α)))

theorem patchAdaptiveGalerkinNoiseBalancedOrderND_error_le {d : ℕ}
    {R k L α S_H φ₁ φ₂ θ₁ θ₂ κ M_D δ δ_gn : ℝ}
    (hL : 0 < L) (hα : 0 < α) (hSH : 0 ≤ S_H) (hκ : 0 < κ) (hMD : 0 ≤ M_D) (hδ_gn : 0 < δ_gn) :
    (1 + 2 * κ * M_D) *
      (L ^ α * S_H /
        ((patchAdaptiveGalerkinNoiseBalancedOrderND d R k L α S_H φ₁ φ₂ θ₁ θ₂ κ M_D δ δ_gn + 1
          : ℕ) : ℝ) ^ α) ≤ 2 * κ * δ_gn := by
  set K₂ := patchAdaptiveGalerkinNoiseBalancedOrderND d R k L α S_H φ₁ φ₂ θ₁ θ₂ κ M_D δ δ_gn
  have hK21_pos : 0 < ((K₂ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K₂)
  set C := 1 + 2 * κ * M_D
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  set D := 2 * κ * δ_gn
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hceil_le : L * (C * S_H / D) ^ (1 / α) ≤ ((K₂ + 1 : ℕ) : ℝ) := by
    have h1 : L * (C * S_H / D) ^ (1 / α) ≤
        (Nat.ceil (L * (C * S_H / D) ^ (1 / α)) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (L * (C * S_H / D) ^ (1 / α)) ≤ K₂ := le_max_right _ _
    have h3 : (K₂ : ℝ) ≤ ((K₂ + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact h1.trans ((Nat.cast_le.mpr h2).trans h3)
  have hpow_le : L ^ α * (C * S_H / D) ≤ ((K₂ + 1 : ℕ) : ℝ) ^ α := by
    have hbase_nn : 0 ≤ L * (C * S_H / D) ^ (1 / α) := by
      have hfrac_nn : 0 ≤ C * S_H / D := by positivity
      exact mul_nonneg hL.le (Real.rpow_nonneg hfrac_nn _)
    have h := Real.rpow_le_rpow hbase_nn hceil_le hα.le
    rw [Real.mul_rpow hL.le (Real.rpow_nonneg (by positivity : 0 ≤ C * S_H / D) _),
      ← Real.rpow_mul (by positivity : 0 ≤ C * S_H / D),
      one_div_mul_cancel hα.ne', Real.rpow_one] at h
    exact h
  have hKpow_pos : 0 < ((K₂ + 1 : ℕ) : ℝ) ^ α := Real.rpow_pos_of_pos hK21_pos α
  have hmul : C * (L ^ α * S_H) ≤ D * ((K₂ + 1 : ℕ) : ℝ) ^ α := by
    have h1 := mul_le_mul_of_nonneg_left hpow_le hD_pos.le
    have hlhs : D * (L ^ α * (C * S_H / D)) = C * (L ^ α * S_H) := by
      field_simp [hD_pos.ne']
    rwa [hlhs] at h1
  calc C * (L ^ α * S_H / ((K₂ + 1 : ℕ) : ℝ) ^ α)
      = C * (L ^ α * S_H) / ((K₂ + 1 : ℕ) : ℝ) ^ α := by ring
    _ ≤ D * ((K₂ + 1 : ℕ) : ℝ) ^ α / ((K₂ + 1 : ℕ) : ℝ) ^ α :=
        div_le_div_of_nonneg_right hmul hKpow_pos.le
    _ = D := mul_div_cancel_right₀ D hKpow_pos.ne'

/-- **COROLLARY — 100% LIMITED-APERTURE, INTEGRAL-FREE, REGULARITY-BLIND STAGE 1 + 100% FINITE-
DIMENSIONAL GALERKIN STAGE 2 HITTING THE OPTIMAL LINEAR NOISE FLOOR `≤ 10 κ δ_gn` (`∀ d ≥ 3`):**
simultaneously for EVERY unknown `α > 0` and `S_H ≥ 0`, reading Stage-1 data ONLY strictly inside
any arbitrary nonempty detector patch `[φ₁, φ₂] × [θ₁, θ₂] ⊂ S^{d-1}` (ZERO integrals, ZERO
measurability, ZERO `(α, S_H)`, ZERO `Ring.inverse`), achieves `‖recon n - η_*‖ ≤ 10 κ δ_gn` in
`⌈log₂(ρ₀ / (2 κ δ_gn))⌉` finite-dimensional Galerkin steps whenever `0 < δ_gn` and
`8 κ δ_gn ≤ R_b / 2`! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem twoStage_patchAdaptiveLepskii_optimal_linear_floor_ND {d : ℕ} {ι : Type*} [Fintype ι]
    [Nonempty ι] (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {φ₁ φ₂ θ₁ θ₂ M_η : ℝ} (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) (hM_η : 0 ≤ M_η) :
    let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
    let κ := Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹
    let M_D := 4 * ‖S.M‖ * ‖S.u₀‖
    let hL : 0 < L := by linarith
    ∃ R_b : ℝ, 0 < R_b ∧
      ∀ {α S_H : ℝ}, 0 < α → 0 ≤ S_H →
        0 < patchAdaptiveTwoStageWarmStartThresholdND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b ∧
        ∀ (η : LInfRd d X), ‖η‖ ≤ M_η →
          ‖lInfToSupportedL2ND hX hR hXsub η‖ ≤ R_b / 2 →
          Summable (fun m : Fin d → ℤ =>
            ‖latticeFreqND L m‖ ^ (2 * α) *
              ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) →
          (L ^ d * ∑' m : Fin d → ℤ,
            ‖latticeFreqND L m‖ ^ (2 * α) *
              ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤ S_H ^ 2) →
          ∀ {δ : ℝ}, 0 < δ →
            δ ≤ patchAdaptiveTwoStageWarmStartThresholdND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b →
          ∀ (A_noisy : Rd d → ℝ → ℝ → ℂ),
            (∀ (hs : 0 < patchReconScaleND R k φ₁ φ₂ θ₁ θ₂ δ),
              ∀ m ∈ latticeCubeND d
                (adaptiveLatticeOrder (patchAdaptiveDyadicHorizonND d R k L φ₁ φ₂ θ₁ θ₂ δ)),
              ∀ j ∈ Finset.range (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ),
              ∀ ℓ ∈ Finset.range (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ),
                ‖A_noisy (latticeFreqND L m)
                    (chebRealNode φ₁ φ₂ (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ) j)
                    (chebRealNode θ₁ θ₂ (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ) ℓ) -
                  scatteringAmpRealND k η
                    (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • latticeFreqND L m) k η hs
                      hRL)
                    (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • latticeFreqND L m))
                      (chebRealNode φ₁ φ₂ (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ) j)
                      (chebRealNode θ₁ θ₂ (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ) ℓ))‖ ≤ δ) →
          ∀ (N_mat : ℕ), 1 ≤ N_mat →
          ∀ (ϕ_δ : ι → L2R d) (δ_gn : ℝ),
            0 < δ_gn → 8 * κ * δ_gn ≤ R_b / 2 →
            ‖ϕ_δ - S.forwardMap (lInfToSupportedL2ND hX hR hXsub η)‖ ≤ δ_gn →
            let K₂ := patchAdaptiveGalerkinNoiseBalancedOrderND d R k L α S_H φ₁ φ₂ θ₁ θ₂ κ M_D
              δ δ_gn
            let ρ₀ := patchAdaptiveReconLogConstND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
              (Real.log (1 / δ)) ^ (-(2 * α / (5 * (2 * α + (d : ℝ)))))
            let η_star := lInfToSupportedL2ND hX hR hXsub η
            let recon := twoStagePatchAdaptiveGalerkinReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
              (hnorm.trans_lt hα1) hk hL hφ hθ hM_η δ K₂ N_mat A_noisy ϕ_δ
            (Module.finrank ℂ (galerkinLatticeSubspaceND hX hL K₂) ≤ (2 * K₂ + 1) ^ d ∧
              ∀ n : ℕ, recon n ∈ galerkinLatticeSubspaceND hX hL K₂) ∧
            (∀ j ℓ : ℕ,
              chebRealNode φ₁ φ₂ (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ) j ∈ Set.Icc φ₁ φ₂ ∧
              chebRealNode θ₁ θ₂ (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ) ℓ ∈ Set.Icc θ₁ θ₂) ∧
            (∀ n : ℕ, Nat.ceil (Real.log (ρ₀ / (2 * κ * δ_gn)) / Real.log 2) ≤ n →
              ‖recon n - η_star‖ ≤ 10 * κ * δ_gn) := by
  intro S κ M_D hL
  obtain ⟨R_b, hRb_pos, hmain⟩ :=
    twoStage_patchAdaptiveLepskii_to_finiteDimGalerkin_ND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
      hnorm hα1 hk hRL hφ hθ hM_η
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have h1α : 0 < 1 - α_fup := sub_pos.mpr hα1
    positivity
  have hMD_nn : 0 ≤ M_D := by dsimp only [M_D]; positivity
  refine ⟨R_b, hRb_pos, fun {α S_H} hα hSH => ?_⟩
  obtain ⟨hth_pos, hα_main⟩ := hmain hα hSH
  refine ⟨hth_pos, ?_⟩
  intro η hη hη_half hsob_sum hsob_le δ hδ_pos hδ_le A_noisy hnoise N_mat hN_mat ϕ_δ δ_gn
    hδ_gn_pos h8κ hgn_noise K₂ ρ₀ η_star recon
  have hK_le : patchAdaptiveMaxLatticeOrderND d R k L φ₁ φ₂ θ₁ θ₂ δ ≤ K₂ := le_max_left _ _
  have hbal := patchAdaptiveGalerkinNoiseBalancedOrderND_error_le (d := d) (R := R) (k := k)
    (φ₁ := φ₁) (φ₂ := φ₂) (θ₁ := θ₁) (θ₂ := θ₂) (δ := δ) hL hα hSH hκ_pos hMD_nn hδ_gn_pos
  have hfl_half : 2 * (1 + 2 * κ * M_D) * (L ^ α * S_H / ((K₂ + 1 : ℕ) : ℝ) ^ α) +
      4 * κ * δ_gn ≤ R_b / 2 := by
    have h1 : 2 * (1 + 2 * κ * M_D) * (L ^ α * S_H / ((K₂ + 1 : ℕ) : ℝ) ^ α) ≤ 4 * κ * δ_gn := by
      linarith
    linarith
  obtain ⟨hdim_mem, hcomp_init, hrate, _⟩ :=
    hα_main η hη hη_half hsob_sum hsob_le hδ_pos hδ_le A_noisy hnoise K₂ N_mat hK_le hN_mat
      ϕ_δ δ_gn hδ_gn_pos.le hfl_half hgn_noise
  refine ⟨hdim_mem, hcomp_init.2.1, fun n hn => ?_⟩
  have hρ₀_nn : 0 ≤ ρ₀ := (norm_nonneg (recon 0 - η_star)).trans hcomp_init.2.2.1
  have hhalf := half_pow_mul_le_of_ceil_log2 hρ₀_nn (by positivity : 0 < 2 * κ * δ_gn) hn
  have hr := hrate n
  linarith

end LimitedApertureAdaptiveTwoStageGalerkinND

end MathlibExt.Analysis.Scattering.FullyDiscreteLimitedApertureAdaptiveReconND
