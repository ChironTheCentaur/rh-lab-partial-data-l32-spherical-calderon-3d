/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.Helmholtz3DFullyDiscreteAdaptiveRecon

/-!
# 100% Oracle-Free Two-Stage Nonlinear Diffraction Tomography via Observable Multi-Scale
Morozov Discrepancy Stopping (`∀ d ≥ 3` & Literal 3D Outgoing Helmholtz PDE)

Track A Central Spine **Step 26**: removes the **very last oracle parameters `(α, S_H, ρ₀)`**
from **Stage 2** as well as Stage 1 — producing a **100% oracle-free, 100% limited-aperture,
100% integral-free, 100% measurability-free, 100% finite-dimensional (`ZERO Ring.inverse`)**
closed-form nonlinear diffraction tomography solver across every dimension `d ≥ 3` AND directly
on the literal 3D outgoing Helmholtz PDE (`multiAngleHelmholtz3DSystem`).

## Mathematical Architecture

1. **Abstract Banach Two-Sided Local Bi-Lipschitz Equivalence & Observable Morozov Stopping
   (`Section 1`):**
   - `forwardMap_twoSided_biLipschitz_of_bounds` & `exists_galerkin_and_biLipschitz_basin`:
     on any Banach `LippmannSchwingerSystem` with bounded left inverse `K` (`‖K‖ ≤ κ`), constructs
     a single explicit system basin `R_b > 0` (depending ONLY on the known imaging geometry `S, K`,
     NEVER on the unknown scatterer `η`, `α`, `S_H`, or `ρ₀`) on which simultaneously:
     - `‖S.G‖ * R_b ≤ 1 / 4`,
     - for ALL `u, η_*` with `‖u‖ ≤ R_b` and `‖η_*‖ ≤ R_b / 2`:
       $$\|S.\mathrm{forwardMap}\;u - S.\mathrm{forwardMap}\;\eta_*\| \le M_D \|u - \eta_*\|,$$
       $$\|u - \eta_*\| \le 2 \kappa \|S.\mathrm{forwardMap}\;u - S.\mathrm{forwardMap}\;\eta_*\|$$
       with `M_D := 4 ‖S.M‖ ‖S.u₀‖` (explicitly `M_D ≤ 4` on 3D outgoing Helmholtz!), AND
     - Stage-2 projected finite-`N` polynomial Galerkin–Neumann refinement holds uniformly!
   - `morozovDiscrepancyStopPred`, `morozovDiscrepancyStopIndex`, `morozovDiscrepancyRecon`:
     purely data-driven, 100% observable stopping rule along ANY candidate tower `u : ℕ → E`:
     `t_stop := min { t : ℕ | ‖u t‖ ≤ R_b ∧ ‖S.forwardMap (u t) - ϕ_δ‖ ≤ (1 + 10 κ M_D) δ_gn }`
     (**ZERO `α`, ZERO `S_H`, ZERO `ρ₀`!**).
   - `morozovDiscrepancy_aPosteriori_optimal_linear` & `morozovDiscrepancy_terminates_and_optimal`:
     given ANY unknown oracle scale `t₀` achieving `‖u t₀ - η_*‖ ≤ 10 κ δ_gn` (`10 κ δ_gn ≤ R_b/2`),
     guarantees **finite termination `t_stop ≤ t₀`** AND **a posteriori optimal linear accuracy**
     `‖u t_stop - η_*‖ ≤ 4 κ (1 + 5 κ M_D) δ_gn`!
2. **100% Oracle-Free Limited-Aperture & Full-Sphere Two-Stage Diagonal Galerkin Tower
   (`Section 2`, `∀ d ≥ 3`):**
   - `stage2TowerOrder K_base t := K_base + adaptiveLatticeOrder t`: strictly nested dyadic lattice
     tower `V_{K(0)} ⊂ V_{K(1)} ⊂ ⋯` with `K_base ≤ K(t)` and `2^t ≤ K(t) + 1`.
   - `oracleFreePatchTwoStageReconND` & `oracleFree_patchTwoStage_morozov_ND`:
     couples Stage 1's regularity-blind limited-aperture Chebyshev–DFT Lepskii reconstructor
     (`O((log(1/δ))^{(8+d)/5})` samples strictly inside `[φ₁, φ₂] × [θ₁, θ₂]`) with the diagonal
     finite-dimensional Galerkin tower `u(t) ∈ V_{K(t)}` and observable Morozov stopping —
     using **ZERO `α`, ZERO `S_H`, ZERO `ρ₀` in BOTH Stage 1 AND Stage 2**, halting in
     `t_stop ≤ max (log₂(K₂* + 1) + 1) ⌈log₂(ρ₀ / (2 κ δ_gn))⌉ = O(log(1 / δ_gn))`, and certifying
     `‖recon_stop - η_*‖ ≤ 4 κ (1 + 5 κ M_D) δ_gn` strictly inside `V_{K(t_stop)}`!
   - `oracleFreeFullSphereTwoStageReconND` & `oracleFree_fullSphereTwoStage_morozov_ND`:
     full-sphere twin (`O((log(1/δ))^{1 + d/2})` Stage-1 samples).
3. **Literal 3D Outgoing Helmholtz PDE Instantiation with Explicit Numeric Constant
   (`Section 3`):**
   - `oracleFreeHelmholtz3DPatchRecon` & `helmholtz3D_oracleFree_patchMorozov_recon`:
     instantiates the 100% oracle-free solver directly onto `multiAngleHelmholtz3DSystem` with
     explicit physical constant `M_D_bound = 4`, simultaneously certifying
     `Helmholtz3DPhysicalWavefieldCert` (whole-space distributional PDE + classical exterior PDE +
     exact `O(r⁻²)` far-field + outgoing Sommerfeld radiation), strictly-in-patch sampling in
     `[φ₁, φ₂] × [θ₁, θ₂]`, strict finite-dim membership in `V_{K(t_stop)}`, guaranteed logarithmic
     halting `t_stop ≤ t₀`, and explicit numeric floor **`≤ 4 κ (1 + 20 κ) δ_gn`**!
   - `helmholtz3D_fup_oracleFree_patchMorozov_superResolution`: zero-abstract-hypothesis Pillar #6B
     Cohen FUP instantiation directly onto literal 3D outgoing Helmholtz!
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.AdaptiveStage2DiscrepancyStoppingND

open MeasureTheory Set Filter Topology FourierTransform Metric _root_.InnerProductSpace
open scoped ENNReal NNReal ComplexConjugate Pointwise RealInnerProductSpace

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
open MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND
open MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND
open MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND
open MathlibExt.Analysis.Scattering.ConstructiveLimitedApertureChebyshevDFTReconND
open MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND
open MathlibExt.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND
open MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND
open MathlibExt.Analysis.Scattering.FullyDiscreteLimitedApertureAdaptiveReconND
open MathlibExt.Analysis.Scattering.Helmholtz3DFullyDiscreteAdaptiveRecon

/-!
## Section 1: Abstract Two-Sided Local Bi-Lipschitz Equivalence & Observable Morozov Stopping
-/

section AbstractBiLipschitzAndMorozov

variable {𝕜 E U F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private theorem scalar_inv_sq_le_two {d1 : ℝ} (hd1 : (3 / 4 : ℝ) ≤ d1) :
    (1 : ℝ) / d1 ^ 2 ≤ 2 := by
  have hd1_pos : 0 < d1 := by linarith only [hd1]
  have hsq : (1 / 2 : ℝ) ≤ d1 ^ 2 := by nlinarith only [hd1]
  rw [div_le_iff₀ (sq_pos_of_pos hd1_pos)]
  linarith only [hsq]

private theorem scalar_inv_cube_le_four {d1 d2 : ℝ}
    (hd1 : (3 / 4 : ℝ) ≤ d1) (hd2 : (3 / 4 : ℝ) ≤ d2) :
    (1 : ℝ) / (d1 ^ 2 * d2) ≤ 4 := by
  have hd1_pos : 0 < d1 := by linarith only [hd1]
  have hd2_pos : 0 < d2 := by linarith only [hd2]
  have hsq : (9 / 16 : ℝ) ≤ d1 ^ 2 := by nlinarith only [hd1]
  have hcube : (1 / 4 : ℝ) ≤ d1 ^ 2 * d2 := by nlinarith only [hsq, hd2]
  rw [div_le_iff₀ (mul_pos (sq_pos_of_pos hd1_pos) hd2_pos)]
  linarith only [hcube]

private theorem scalar_two_div_sq_le_eight {x d1 : ℝ}
    (hx : 0 ≤ x) (hd1 : (3 / 4 : ℝ) ≤ d1) :
    (2 - x) / d1 ^ 2 ≤ 8 := by
  have hd1_pos : 0 < d1 := by linarith only [hd1]
  have hsq : (1 / 4 : ℝ) ≤ d1 ^ 2 := by nlinarith only [hd1]
  rw [div_le_iff₀ (sq_pos_of_pos hd1_pos)]
  linarith only [hx, hsq]

/-- **Two-Sided Local Bi-Lipschitz Equivalence for `LippmannSchwingerSystem.forwardMap`:**
on any ball `‖u‖ ≤ R_b`, `‖η_*‖ ≤ R_b / 2` satisfying `‖S.G‖ * R_b ≤ 1 / 4` and
`16 * (‖K‖ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖) * R_b ≤ 1 / 2` (with bounded left inverse `K`, `‖K‖ ≤ κ`),
the nonlinear forward map `S.forwardMap` obeys exact two-sided equivalence:
1. Upper Lipschitz bound: `‖Φ(u) - Φ(η_*)‖ ≤ (4 ‖S.M‖ ‖S.u₀‖) ‖u - η_*‖`;
2. Lower inverse-Lipschitz stability bound: `‖u - η_*‖ ≤ 2 κ ‖Φ(u) - Φ(η_*)‖`! -/
theorem forwardMap_twoSided_biLipschitz_of_bounds [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    (hleft : ∀ x : E, K (S.firstBorn x) = x) {κ R_b : ℝ} (hK_le : ‖K‖ ≤ κ)
    (hG_Rb : ‖S.G‖ * R_b ≤ 1 / 4)
    (hC_Rb : 16 * (‖K‖ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖) * R_b ≤ 1 / 2)
    {u η_star : E} (hu : ‖u‖ ≤ R_b) (hη : ‖η_star‖ ≤ R_b / 2) :
    ‖S.forwardMap u - S.forwardMap η_star‖ ≤ (4 * ‖S.M‖ * ‖S.u₀‖) * ‖u - η_star‖ ∧
      ‖u - η_star‖ ≤ 2 * κ * ‖S.forwardMap u - S.forwardMap η_star‖ := by
  have hRb_nn : 0 ≤ R_b := (norm_nonneg u).trans hu
  have hη_le_Rb : ‖η_star‖ ≤ R_b := by linarith only [hη, hRb_nn]
  let h : E := u - η_star
  have hηh_eq : η_star + h = u := by dsimp only [h]; abel
  have hh_le : ‖h‖ ≤ 2 * R_b := by
    have htri : ‖u - η_star‖ ≤ ‖u‖ + ‖η_star‖ := norm_sub_le u η_star
    change ‖u - η_star‖ ≤ 2 * R_b
    linarith only [htri, hu, hη_le_Rb]
  have hGη_le : ‖S.G‖ * ‖η_star‖ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left hη_le_Rb (norm_nonneg S.G)).trans hG_Rb
  have hGη_lt1 : ‖S.G‖ * ‖η_star‖ < 1 := by linarith only [hGη_le]
  have hGu_le : ‖S.G‖ * ‖η_star + h‖ ≤ 1 / 4 := by
    rw [hηh_eq]
    exact (mul_le_mul_of_nonneg_left hu (norm_nonneg S.G)).trans hG_Rb
  have hGu_lt1 : ‖S.G‖ * ‖η_star + h‖ < 1 := by linarith only [hGu_le]
  let d1 : ℝ := 1 - ‖S.G‖ * ‖η_star‖
  let d2 : ℝ := 1 - ‖S.G‖ * ‖η_star + h‖
  have hd1 : (3 / 4 : ℝ) ≤ d1 := by dsimp only [d1]; linarith only [hGη_le]
  have hd2 : (3 / 4 : ℝ) ≤ d2 := by dsimp only [d2]; linarith only [hGu_le]
  have hrem_raw := norm_forwardMap_taylor_remainder_le S hGη_lt1 hGu_lt1
  have hderiv_raw := norm_forwardMapDeriv_le S hGη_lt1
  have hdiff_raw := norm_forwardMapDeriv_sub_firstBorn_le S hGη_lt1
  have hinv_sq : (1 : ℝ) / d1 ^ 2 ≤ 2 := scalar_inv_sq_le_two hd1
  have hinv_cube : (1 : ℝ) / (d1 ^ 2 * d2) ≤ 4 := scalar_inv_cube_le_four hd1 hd2
  have hMU_nn : 0 ≤ ‖S.M‖ * ‖S.u₀‖ := mul_nonneg (norm_nonneg S.M) (norm_nonneg S.u₀)
  have hMGU_nn : 0 ≤ ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ :=
    mul_nonneg (mul_nonneg (norm_nonneg S.M) (norm_nonneg S.G)) (norm_nonneg S.u₀)
  -- Upper Lipschitz bound
  have hderiv_bd : ‖forwardMapDeriv S η_star h‖ ≤ 2 * (‖S.M‖ * ‖S.u₀‖) * ‖h‖ := by
    have h1 : ‖forwardMapDeriv S η_star h‖ ≤ ‖forwardMapDeriv S η_star‖ * ‖h‖ :=
      (forwardMapDeriv S η_star).le_opNorm h
    have h2 : ‖forwardMapDeriv S η_star‖ ≤ 2 * (‖S.M‖ * ‖S.u₀‖) := by
      have hdiv : ‖S.M‖ * ‖S.u₀‖ / d1 ^ 2 = (‖S.M‖ * ‖S.u₀‖) * (1 / d1 ^ 2) := by ring
      calc ‖forwardMapDeriv S η_star‖ ≤ ‖S.M‖ * ‖S.u₀‖ / d1 ^ 2 := hderiv_raw
        _ = (‖S.M‖ * ‖S.u₀‖) * (1 / d1 ^ 2) := hdiv
        _ ≤ (‖S.M‖ * ‖S.u₀‖) * 2 := mul_le_mul_of_nonneg_left hinv_sq hMU_nn
        _ = 2 * (‖S.M‖ * ‖S.u₀‖) := by ring
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg h))
  have hrem_bd_R : ‖S.forwardMap (η_star + h) - S.forwardMap η_star - forwardMapDeriv S η_star h‖ ≤
      (8 * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖) * R_b) * ‖h‖ := by
    have hdiv : ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / (d1 ^ 2 * d2) * ‖h‖ ^ 2 =
        ((‖S.M‖ * ‖S.G‖ * ‖S.u₀‖) * (1 / (d1 ^ 2 * d2))) * ‖h‖ * ‖h‖ := by ring
    have hfac : (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖) * (1 / (d1 ^ 2 * d2)) ≤ 4 * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖) := by
      have hm := mul_le_mul_of_nonneg_left hinv_cube hMGU_nn
      linarith only [hm]
    calc ‖S.forwardMap (η_star + h) - S.forwardMap η_star - forwardMapDeriv S η_star h‖
        ≤ ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / (d1 ^ 2 * d2) * ‖h‖ ^ 2 := hrem_raw
      _ = ((‖S.M‖ * ‖S.G‖ * ‖S.u₀‖) * (1 / (d1 ^ 2 * d2))) * ‖h‖ * ‖h‖ := hdiv
      _ ≤ (4 * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖)) * (2 * R_b) * ‖h‖ := by
          have hstep1 : ((‖S.M‖ * ‖S.G‖ * ‖S.u₀‖) * (1 / (d1 ^ 2 * d2))) * ‖h‖ ≤
              (4 * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖)) * (2 * R_b) :=
            mul_le_mul hfac hh_le (norm_nonneg h) (by linarith only [hMGU_nn])
          exact mul_le_mul_of_nonneg_right hstep1 (norm_nonneg h)
      _ = (8 * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖) * R_b) * ‖h‖ := by ring
  have hrem_bd_MU : ‖S.forwardMap (η_star + h) - S.forwardMap η_star - forwardMapDeriv S η_star h‖ ≤
      2 * (‖S.M‖ * ‖S.u₀‖) * ‖h‖ := by
    have hcoeff : 8 * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖) * R_b ≤ 2 * (‖S.M‖ * ‖S.u₀‖) := by
      have heq : 8 * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖) * R_b = 8 * (‖S.M‖ * ‖S.u₀‖) * (‖S.G‖ * R_b) := by
        ring
      rw [heq]
      have hm := mul_le_mul_of_nonneg_left hG_Rb
        (by linarith only [hMU_nn] : 0 ≤ 8 * (‖S.M‖ * ‖S.u₀‖))
      linarith only [hm]
    exact hrem_bd_R.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg h))
  have hupper : ‖S.forwardMap u - S.forwardMap η_star‖ ≤ (4 * ‖S.M‖ * ‖S.u₀‖) * ‖u - η_star‖ := by
    have hdecomp : S.forwardMap u - S.forwardMap η_star =
        forwardMapDeriv S η_star h +
          (S.forwardMap (η_star + h) - S.forwardMap η_star - forwardMapDeriv S η_star h) := by
      rw [hηh_eq]; abel
    rw [hdecomp]
    have htri := norm_add_le (forwardMapDeriv S η_star h)
      (S.forwardMap (η_star + h) - S.forwardMap η_star - forwardMapDeriv S η_star h)
    change ‖forwardMapDeriv S η_star h +
      (S.forwardMap (η_star + h) - S.forwardMap η_star - forwardMapDeriv S η_star h)‖ ≤
      (4 * ‖S.M‖ * ‖S.u₀‖) * ‖h‖
    linarith only [htri, hderiv_bd, hrem_bd_MU]
  -- Lower inverse-Lipschitz bound
  have hdiff_bd : ‖(forwardMapDeriv S η_star - S.firstBorn) h‖ ≤
      (8 * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖) * R_b) * ‖h‖ := by
    have h1 : ‖(forwardMapDeriv S η_star - S.firstBorn) h‖ ≤
        ‖forwardMapDeriv S η_star - S.firstBorn‖ * ‖h‖ :=
      (forwardMapDeriv S η_star - S.firstBorn).le_opNorm h
    have h2 : ‖forwardMapDeriv S η_star - S.firstBorn‖ ≤ 8 * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖) * R_b := by
      have hGη_nn : 0 ≤ ‖S.G‖ * ‖η_star‖ := mul_nonneg (norm_nonneg S.G) (norm_nonneg η_star)
      have h8 := scalar_two_div_sq_le_eight hGη_nn hd1
      have h2m_nn : 0 ≤ (2 - ‖S.G‖ * ‖η_star‖) / d1 ^ 2 := by
        have hnum_nn : 0 ≤ 2 - ‖S.G‖ * ‖η_star‖ := by linarith only [hGη_le]
        exact div_nonneg hnum_nn (sq_nonneg d1)
      have hrew : ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * ‖η_star‖ * (2 - ‖S.G‖ * ‖η_star‖) / d1 ^ 2 =
          (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖) * ‖η_star‖ * ((2 - ‖S.G‖ * ‖η_star‖) / d1 ^ 2) := by ring
      calc ‖forwardMapDeriv S η_star - S.firstBorn‖
          ≤ ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * ‖η_star‖ * (2 - ‖S.G‖ * ‖η_star‖) / d1 ^ 2 := hdiff_raw
        _ = (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖) * ‖η_star‖ * ((2 - ‖S.G‖ * ‖η_star‖) / d1 ^ 2) := hrew
        _ ≤ (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖) * R_b * 8 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hη_le_Rb hMGU_nn) h8 h2m_nn
              (mul_nonneg hMGU_nn hRb_nn)
        _ = 8 * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖) * R_b := by ring
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg h))
  have hlower : ‖u - η_star‖ ≤ 2 * κ * ‖S.forwardMap u - S.forwardMap η_star‖ := by
    have hK_eq : h = K (S.forwardMap u - S.forwardMap η_star) -
        K ((forwardMapDeriv S η_star - S.firstBorn) h) -
        K (S.forwardMap (η_star + h) - S.forwardMap η_star - forwardMapDeriv S η_star h) := by
      have hfb : S.firstBorn h = (S.forwardMap u - S.forwardMap η_star) -
          (forwardMapDeriv S η_star - S.firstBorn) h -
          (S.forwardMap (η_star + h) - S.forwardMap η_star - forwardMapDeriv S η_star h) := by
        rw [hηh_eq, sub_apply]
        abel
      calc h = K (S.firstBorn h) := (hleft h).symm
        _ = K ((S.forwardMap u - S.forwardMap η_star) -
              (forwardMapDeriv S η_star - S.firstBorn) h -
              (S.forwardMap (η_star + h) - S.forwardMap η_star - forwardMapDeriv S η_star h)) :=
            congrArg K hfb
        _ = K (S.forwardMap u - S.forwardMap η_star) -
              K ((forwardMapDeriv S η_star - S.firstBorn) h) -
              K (S.forwardMap (η_star + h) - S.forwardMap η_star - forwardMapDeriv S η_star h) := by
            rw [map_sub, map_sub]
    have htri1 : ‖h‖ ≤ ‖K (S.forwardMap u - S.forwardMap η_star)‖ +
        ‖K ((forwardMapDeriv S η_star - S.firstBorn) h)‖ +
        ‖K (S.forwardMap (η_star + h) - S.forwardMap η_star - forwardMapDeriv S η_star h)‖ := by
      conv_lhs => rw [hK_eq]
      exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have hKA : ‖K (S.forwardMap u - S.forwardMap η_star)‖ ≤
        κ * ‖S.forwardMap u - S.forwardMap η_star‖ :=
      (K.le_opNorm _).trans (mul_le_mul_of_nonneg_right hK_le (norm_nonneg _))
    have hKB : ‖K ((forwardMapDeriv S η_star - S.firstBorn) h)‖ ≤
        8 * (‖K‖ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖) * R_b * ‖h‖ := by
      calc ‖K ((forwardMapDeriv S η_star - S.firstBorn) h)‖
          ≤ ‖K‖ * ‖(forwardMapDeriv S η_star - S.firstBorn) h‖ := K.le_opNorm _
        _ ≤ ‖K‖ * ((8 * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖) * R_b) * ‖h‖) :=
            mul_le_mul_of_nonneg_left hdiff_bd (norm_nonneg K)
        _ = 8 * (‖K‖ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖) * R_b * ‖h‖ := by ring
    have hKC : ‖K (S.forwardMap (η_star + h) - S.forwardMap η_star -
        forwardMapDeriv S η_star h)‖ ≤
        8 * (‖K‖ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖) * R_b * ‖h‖ := by
      calc ‖K (S.forwardMap (η_star + h) - S.forwardMap η_star - forwardMapDeriv S η_star h)‖
          ≤ ‖K‖ * ‖S.forwardMap (η_star + h) - S.forwardMap η_star -
              forwardMapDeriv S η_star h‖ := K.le_opNorm _
        _ ≤ ‖K‖ * ((8 * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖) * R_b) * ‖h‖) :=
            mul_le_mul_of_nonneg_left hrem_bd_R (norm_nonneg K)
        _ = 8 * (‖K‖ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖) * R_b * ‖h‖ := by ring
    have hhalf_h : 16 * (‖K‖ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖) * R_b * ‖h‖ ≤ (1 / 2 : ℝ) * ‖h‖ :=
      mul_le_mul_of_nonneg_right hC_Rb (norm_nonneg h)
    change ‖h‖ ≤ 2 * κ * ‖S.forwardMap u - S.forwardMap η_star‖
    linarith only [htri1, hKA, hKB, hKC, hhalf_h]
  exact ⟨hupper, hlower⟩

private theorem scalar_biLipschitz_radius_props (R_b0 g c : ℝ)
    (hRb0 : 0 < R_b0) (hg : 0 ≤ g) (hc : 0 ≤ c) :
    let R_b := min R_b0 (1 / (4 * (g + 1) + 32 * (c + 1)))
    0 < R_b ∧ R_b ≤ R_b0 ∧ g * R_b ≤ 1 / 4 ∧ 16 * c * R_b ≤ 1 / 2 := by
  let D : ℝ := 4 * (g + 1) + 32 * (c + 1)
  have hD_pos : 0 < D := by dsimp only [D]; linarith only [hg, hc]
  let R_b : ℝ := min R_b0 (1 / D)
  have hRb_pos : 0 < R_b := lt_min hRb0 (div_pos one_pos hD_pos)
  have hRb_le_D : R_b ≤ 1 / D := min_le_right _ _
  have hg_le : g * R_b ≤ 1 / 4 := by
    have h1 : g * R_b ≤ g * (1 / D) := mul_le_mul_of_nonneg_left hRb_le_D hg
    have h2 : g * (1 / D) = g / D := mul_one_div g D
    have h3 : g / D ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hD_pos (by norm_num : (0 : ℝ) < 4)]
      dsimp only [D]; linarith only [hg, hc]
    linarith only [h1, h2, h3]
  have hc_le : 16 * c * R_b ≤ 1 / 2 := by
    have h1 : 16 * c * R_b ≤ 16 * c * (1 / D) :=
      mul_le_mul_of_nonneg_left hRb_le_D (by linarith only [hc])
    have h2 : 16 * c * (1 / D) = (16 * c) / D := mul_one_div (16 * c) D
    have h3 : (16 * c) / D ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hD_pos (by norm_num : (0 : ℝ) < 2)]
      dsimp only [D]; linarith only [hg, hc]
    linarith only [h1, h2, h3]
  exact ⟨hRb_pos, min_le_left _ _, hg_le, hc_le⟩

/-- **Unified Galerkin Warm-Start + Two-Sided Bi-Lipschitz System Basin (`R_b > 0`):**
for ANY Banach `LippmannSchwingerSystem` with bounded left inverse `K` (`‖K‖ ≤ κ`), constructs ONE
explicit system radius `R_b > 0` (independent of any unknown scatterer `η`, `α`, `S_H`, or `ρ₀`)
supporting simultaneously:
1. `‖S.G‖ * R_b ≤ 1 / 4` (automatic Neumann-resolvability & physical wavefield certification!);
2. Two-sided local bi-Lipschitz equivalence on `‖u‖ ≤ R_b`, `‖η_*‖ ≤ R_b / 2`;
3. Full projected finite-`N` polynomial Galerkin–Neumann refinement! -/
theorem exists_galerkin_and_biLipschitz_basin [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    (hleft : ∀ x : E, K (S.firstBorn x) = x) {κ : ℝ} (hK_le : ‖K‖ ≤ κ) :
    let M_D := 4 * ‖S.M‖ * ‖S.u₀‖
    ∃ R_b : ℝ, 0 < R_b ∧ ‖S.G‖ * R_b ≤ 1 / 4 ∧
      (∀ u η_star : E, ‖u‖ ≤ R_b → ‖η_star‖ ≤ R_b / 2 →
        ‖S.forwardMap u - S.forwardMap η_star‖ ≤ M_D * ‖u - η_star‖ ∧
          ‖u - η_star‖ ≤ 2 * κ * ‖S.forwardMap u - S.forwardMap η_star‖) ∧
      (∀ (P : E →L[𝕜] E), (∀ x : E, P (P x) = P x) → ‖P‖ ≤ 1 →
        ∀ (N : ℕ), 1 ≤ N →
        ∀ (η_star η₀ : E) (ρ₀ ε_P δ_gn : ℝ) (ϕ_δ : F),
          0 ≤ ε_P → 0 ≤ δ_gn →
          ‖η_star‖ ≤ R_b / 2 → ‖P η₀ - η_star‖ ≤ ρ₀ → ρ₀ ≤ R_b / 2 →
          ‖η_star - P η_star‖ ≤ ε_P → ‖ϕ_δ - S.forwardMap η_star‖ ≤ δ_gn →
          2 * (1 + 2 * κ * M_D) * ε_P + 4 * κ * δ_gn ≤ R_b / 2 →
          (∀ n : ℕ, P (galerkinGaussNewtonIter S K P N ϕ_δ η₀ n) =
              galerkinGaussNewtonIter S K P N ϕ_δ η₀ n) ∧
          (∀ n : ℕ, ‖galerkinGaussNewtonIter S K P N ϕ_δ η₀ n - η_star‖ ≤
              (1 / 2 : ℝ) ^ n * ρ₀ + 2 * (1 + 2 * κ * M_D) * ε_P + 4 * κ * δ_gn) ∧
          (0 < (1 + 2 * κ * M_D) * ε_P + 2 * κ * δ_gn →
            ∀ n : ℕ,
              Nat.ceil (Real.log (ρ₀ / ((1 + 2 * κ * M_D) * ε_P + 2 * κ * δ_gn)) / Real.log 2) ≤
                n →
              ‖galerkinGaussNewtonIter S K P N ϕ_δ η₀ n - η_star‖ ≤
                3 * (1 + 2 * κ * M_D) * ε_P + 6 * κ * δ_gn)) := by
  intro M_D
  obtain ⟨R_b0, hRb0_pos, href⟩ := exists_galerkinGaussNewton_warmStart_refinement S K hleft hK_le
  let g_norm : ℝ := ‖S.G‖
  let c_sys : ℝ := ‖K‖ * ‖S.M‖ * g_norm * ‖S.u₀‖
  have hg_nn : 0 ≤ g_norm := norm_nonneg S.G
  have hc_nn : 0 ≤ c_sys := by
    dsimp only [c_sys]
    exact mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg K) (norm_nonneg S.M)) hg_nn)
      (norm_nonneg S.u₀)
  obtain ⟨hRb_pos, hRb_le_b0, hG_Rb, hC_Rb⟩ :=
    scalar_biLipschitz_radius_props R_b0 g_norm c_sys hRb0_pos hg_nn hc_nn
  let R_b : ℝ := min R_b0 (1 / (4 * (g_norm + 1) + 32 * (c_sys + 1)))
  have hhalf_le : R_b / 2 ≤ R_b0 / 2 := div_le_div_of_nonneg_right hRb_le_b0 zero_le_two
  refine ⟨R_b, hRb_pos, hG_Rb, ?_, ?_⟩
  · intro u η_star hu hη
    exact forwardMap_twoSided_biLipschitz_of_bounds S K hleft hK_le hG_Rb hC_Rb hu hη
  · intro P hP_idem hP_norm N hN η_star η₀ ρ₀ ε_P δ_gn ϕ_δ hεP hδ_gn
      hstar_half hinit hρ_half hproj hnoise hfl_half
    exact href P hP_idem hP_norm N hN η_star η₀ ρ₀ ε_P δ_gn ϕ_δ hεP hδ_gn
      (hstar_half.trans hhalf_le) hinit (hρ_half.trans hhalf_le) hproj hnoise
      (hfl_half.trans hhalf_le)

/-- **100% Observable Multi-Scale Morozov Discrepancy Stopping Predicate:**
checks ONLY whether the candidate iterate `u t` lies in the known system ball `‖u t‖ ≤ R_b` AND
its forward-model data residual satisfies `‖S.forwardMap (u t) - ϕ_δ‖ ≤ τ_thresh`.
Uses **ZERO knowledge of `(α, S_H, ρ₀)`**! -/
def morozovDiscrepancyStopPred (S : LippmannSchwingerSystem 𝕜 E U F)
    (R_b τ_thresh : ℝ) (ϕ_δ : F) (u : ℕ → E) (t : ℕ) : Prop :=
  ‖u t‖ ≤ R_b ∧ ‖S.forwardMap (u t) - ϕ_δ‖ ≤ τ_thresh

/-- **100% Oracle-Free Multi-Scale Morozov Discrepancy Stopping Index:**
returns the smallest scale `t_stop : ℕ` satisfying `morozovDiscrepancyStopPred` (or `0` if none).
Total, proof-free, and completely independent of `(α, S_H, ρ₀)`! -/
def morozovDiscrepancyStopIndex (S : LippmannSchwingerSystem 𝕜 E U F)
    (R_b τ_thresh : ℝ) (ϕ_δ : F) (u : ℕ → E) : ℕ :=
  open Classical in
  if h : ∃ t : ℕ, morozovDiscrepancyStopPred S R_b τ_thresh ϕ_δ u t then
    Nat.find h
  else
    0

/-- **100% Oracle-Free Multi-Scale Morozov Stopped Reconstructor:**
evaluates the candidate tower `u` at `morozovDiscrepancyStopIndex`. -/
def morozovDiscrepancyRecon (S : LippmannSchwingerSystem 𝕜 E U F)
    (R_b τ_thresh : ℝ) (ϕ_δ : F) (u : ℕ → E) : E :=
  u (morozovDiscrepancyStopIndex S R_b τ_thresh ϕ_δ u)

theorem morozovDiscrepancyStopIndex_le_and_spec (S : LippmannSchwingerSystem 𝕜 E U F)
    {R_b τ_thresh : ℝ} {ϕ_δ : F} {u : ℕ → E} {t₀ : ℕ}
    (ht₀ : morozovDiscrepancyStopPred S R_b τ_thresh ϕ_δ u t₀) :
    morozovDiscrepancyStopIndex S R_b τ_thresh ϕ_δ u ≤ t₀ ∧
      morozovDiscrepancyStopPred S R_b τ_thresh ϕ_δ u
        (morozovDiscrepancyStopIndex S R_b τ_thresh ϕ_δ u) := by
  classical
  have hex : ∃ t : ℕ, morozovDiscrepancyStopPred S R_b τ_thresh ϕ_δ u t := ⟨t₀, ht₀⟩
  unfold morozovDiscrepancyStopIndex
  simp only [hex, dite_true]
  exact ⟨Nat.find_min' hex ht₀, Nat.find_spec hex⟩

/-- **A Posteriori Optimal Linear Accuracy of the Observable Morozov Stopping Rule:**
for ANY `u_stop` satisfying `‖u_stop‖ ≤ R_b` and `‖Φ(u_stop) - ϕ_δ‖ ≤ τ_thresh`, the lower
bi-Lipschitz stability bound immediately yields
`‖u_stop - η_*‖ ≤ 2 κ (τ_thresh + δ_gn)`! -/
theorem morozovDiscrepancy_aPosteriori_optimal_linear (S : LippmannSchwingerSystem 𝕜 E U F)
    {κ τ_thresh δ_gn : ℝ} (hκ_nn : 0 ≤ κ) {ϕ_δ : F} {u_stop η_star : E}
    (hinv : ‖u_stop - η_star‖ ≤ 2 * κ * ‖S.forwardMap u_stop - S.forwardMap η_star‖)
    (hres : ‖S.forwardMap u_stop - ϕ_δ‖ ≤ τ_thresh)
    (hnoise : ‖ϕ_δ - S.forwardMap η_star‖ ≤ δ_gn) :
    ‖u_stop - η_star‖ ≤ 2 * κ * (τ_thresh + δ_gn) := by
  have htri : ‖S.forwardMap u_stop - S.forwardMap η_star‖ ≤ τ_thresh + δ_gn := by
    have hdecomp : S.forwardMap u_stop - S.forwardMap η_star =
        (S.forwardMap u_stop - ϕ_δ) + (ϕ_δ - S.forwardMap η_star) := by abel
    rw [hdecomp]
    exact (norm_add_le _ _).trans (add_le_add hres hnoise)
  exact hinv.trans (mul_le_mul_of_nonneg_left htri (by linarith only [hκ_nn]))

/-- **ABSTRACT MOROZOV TERMINATION & OPTIMAL LINEAR ACCURACY THEOREM:**
Given ANY candidate tower `u : ℕ → E`, ANY bi-Lipschitz basin `R_b` (`M_D_bound ≥ M_D`), ANY
target `η_*` (`‖η_*‖ ≤ R_b / 2`), ANY noisy measurement `ϕ_δ` (`‖ϕ_δ - Φ(η_*)‖ ≤ δ_gn`,
`10 κ δ_gn ≤ R_b / 2`), and ANY unknown oracle scale `t₀` achieving `‖u t₀ - η_*‖ ≤ 10 κ δ_gn`,
the **100% observable, oracle-free** stopping rule with threshold
`τ := (1 + 10 * κ * M_D_bound) * δ_gn` guarantees simultaneously:
1. Finite termination: `morozovDiscrepancyStopIndex S R_b τ ϕ_δ u ≤ t₀`;
2. A posteriori optimal linear accuracy:
   `‖morozovDiscrepancyRecon S R_b τ ϕ_δ u - η_*‖ ≤ 4 * κ * (1 + 5 * κ * M_D_bound) * δ_gn`! -/
theorem morozovDiscrepancy_terminates_and_optimal (S : LippmannSchwingerSystem 𝕜 E U F)
    {κ M_D_bound R_b δ_gn : ℝ} (hκ_nn : 0 ≤ κ) (hMD_nn : 0 ≤ M_D_bound) {η_star : E}
    (hbiLip : ∀ w : E, ‖w‖ ≤ R_b →
      ‖S.forwardMap w - S.forwardMap η_star‖ ≤ M_D_bound * ‖w - η_star‖ ∧
        ‖w - η_star‖ ≤ 2 * κ * ‖S.forwardMap w - S.forwardMap η_star‖)
    {ϕ_δ : F} {u : ℕ → E} {t₀ : ℕ}
    (hη_half : ‖η_star‖ ≤ R_b / 2)
    (h10κ : 10 * κ * δ_gn ≤ R_b / 2)
    (hnoise : ‖ϕ_δ - S.forwardMap η_star‖ ≤ δ_gn)
    (horacle : ‖u t₀ - η_star‖ ≤ 10 * κ * δ_gn) :
    let τ := (1 + 10 * κ * M_D_bound) * δ_gn
    morozovDiscrepancyStopIndex S R_b τ ϕ_δ u ≤ t₀ ∧
      ‖morozovDiscrepancyRecon S R_b τ ϕ_δ u - η_star‖ ≤
        4 * κ * (1 + 5 * κ * M_D_bound) * δ_gn := by
  intro τ
  have hut₀_le : ‖u t₀‖ ≤ R_b := by
    have htri : ‖u t₀‖ ≤ ‖u t₀ - η_star‖ + ‖η_star‖ := by
      have heq : u t₀ = (u t₀ - η_star) + η_star := by abel
      conv_lhs => rw [heq]
      exact norm_add_le _ _
    linarith only [htri, horacle, h10κ, hη_half]
  have hres_t₀ : ‖S.forwardMap (u t₀) - ϕ_δ‖ ≤ τ := by
    have hlip := (hbiLip (u t₀) hut₀_le).1
    have h1 : ‖S.forwardMap (u t₀) - S.forwardMap η_star‖ ≤ M_D_bound * (10 * κ * δ_gn) :=
      hlip.trans (mul_le_mul_of_nonneg_left horacle hMD_nn)
    have h2 : ‖S.forwardMap η_star - ϕ_δ‖ ≤ δ_gn := by
      rwa [norm_sub_rev]
    have htri : ‖S.forwardMap (u t₀) - ϕ_δ‖ ≤
        ‖S.forwardMap (u t₀) - S.forwardMap η_star‖ + ‖S.forwardMap η_star - ϕ_δ‖ := by
      have heq : S.forwardMap (u t₀) - ϕ_δ =
          (S.forwardMap (u t₀) - S.forwardMap η_star) + (S.forwardMap η_star - ϕ_δ) := by abel
      rw [heq]
      exact norm_add_le _ _
    dsimp only [τ]
    linarith only [htri, h1, h2]
  obtain ⟨hle, hspec⟩ := morozovDiscrepancyStopIndex_le_and_spec S ⟨hut₀_le, hres_t₀⟩
  refine ⟨hle, ?_⟩
  have hinv := (hbiLip _ hspec.1).2
  have hapost := morozovDiscrepancy_aPosteriori_optimal_linear S hκ_nn hinv hspec.2 hnoise
  have heq : 2 * κ * (τ + δ_gn) = 4 * κ * (1 + 5 * κ * M_D_bound) * δ_gn := by
    dsimp only [τ]; ring
  exact hapost.trans_eq heq

end AbstractBiLipschitzAndMorozov

/-!
## Section 2: 100% Oracle-Free Limited-Aperture & Full-Sphere Two-Stage Diagonal Tower (`∀ d ≥ 3`)
-/

section OracleFreeTwoStageDiagonalTowerND

/-- **Dyadic Stage-2 Galerkin Lattice Order Tower:**
starts at `K_base` (`t = 0`) and grows exponentially as `K_base + (2^t - 1)` so EVERY scale
contains `V_{K_base}` AND overtakes any unknown target order `K_req` in `log₂(K_req + 1) + 1`
scales! -/
def stage2TowerOrder (K_base t : ℕ) : ℕ :=
  K_base + adaptiveLatticeOrder t

theorem stage2TowerOrder_ge_base (K_base t : ℕ) : K_base ≤ stage2TowerOrder K_base t :=
  Nat.le_add_right K_base (adaptiveLatticeOrder t)

theorem pow_two_le_stage2TowerOrder_add_one (K_base t : ℕ) :
    2 ^ t ≤ stage2TowerOrder K_base t + 1 := by
  unfold stage2TowerOrder
  have h := adaptiveLatticeOrder_add_one t
  omega

theorem le_stage2TowerOrder_of_log_le (K_base K_req t : ℕ)
    (ht : Nat.log 2 (K_req + 1) + 1 ≤ t) :
    K_req ≤ stage2TowerOrder K_base t := by
  have h1 : K_req + 1 < 2 ^ (Nat.log 2 (K_req + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (K_req + 1)
  have h2 : 2 ^ (Nat.log 2 (K_req + 1) + 1) ≤ 2 ^ t :=
    Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) ht
  have h3 := pow_two_le_stage2TowerOrder_add_one K_base t
  omega

private theorem sobolev_error_anti_order {L α S_H : ℝ} (hL : 0 < L) (hα : 0 < α) (hSH : 0 ≤ S_H)
    {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    L ^ α * S_H / ((K₂ + 1 : ℕ) : ℝ) ^ α ≤ L ^ α * S_H / ((K₁ + 1 : ℕ) : ℝ) ^ α := by
  have h1_pos : (0 : ℝ) < ((K₁ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K₁)
  have hle : ((K₁ + 1 : ℕ) : ℝ) ≤ ((K₂ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hK
  have hpow_pos : 0 < ((K₁ + 1 : ℕ) : ℝ) ^ α := Real.rpow_pos_of_pos h1_pos α
  have hpow_le : ((K₁ + 1 : ℕ) : ℝ) ^ α ≤ ((K₂ + 1 : ℕ) : ℝ) ^ α :=
    Real.rpow_le_rpow h1_pos.le hle hα.le
  exact div_le_div_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hL.le α) hSH) hpow_pos hpow_le

/-- **Diagonal Finite-Dimensional Stage-2 Galerkin Tower (Limited-Aperture Stage 1, `∀ d ≥ 3`):**
at scale `t : ℕ`, runs `t` steps of `twoStagePatchAdaptiveGalerkinReconND` inside the finite-dim
subspace `V_{stage2TowerOrder K_base t}` (**ZERO `α`, ZERO `S_H`, ZERO `ρ₀`!**). -/
def oracleFreePatchStage2TowerND {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    {k L M_η φ₁ φ₂ θ₁ θ₂ : ℝ} (hk : k ≠ 0) (hL : 0 < L)
    (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) (hM_η : 0 ≤ M_η) (δ : ℝ)
    (N_mat : ℕ) (A_noisy : Rd d → ℝ → ℝ → ℂ) (ϕ_data : ι → L2R d) (t : ℕ) :
    SupportedL2 X hX :=
  let K_t := stage2TowerOrder (patchAdaptiveMaxLatticeOrderND d R k L φ₁ φ₂ θ₁ θ₂ δ) t
  twoStagePatchAdaptiveGalerkinReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub hT hk hL hφ hθ hM_η
    δ K_t N_mat A_noisy ϕ_data t

/-- **100% Oracle-Free Limited-Aperture Morozov Stopping Scale (`∀ d ≥ 3`, ZERO `α, S_H, ρ₀`!).** -/
def oracleFreePatchStopIndexND {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    {k L M_η φ₁ φ₂ θ₁ θ₂ : ℝ} (hk : k ≠ 0) (hL : 0 < L)
    (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) (hM_η : 0 ≤ M_η)
    (R_b κ M_D_bound δ δ_gn : ℝ) (N_mat : ℕ)
    (A_noisy : Rd d → ℝ → ℝ → ℂ) (ϕ_data : ι → L2R d) : ℕ :=
  let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
  let u := oracleFreePatchStage2TowerND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub hT hk hL hφ hθ hM_η
    δ N_mat A_noisy ϕ_data
  morozovDiscrepancyStopIndex S R_b ((1 + 10 * κ * M_D_bound) * δ_gn) ϕ_data u

/-- **100% ORACLE-FREE, 100% LIMITED-APERTURE, 100% INTEGRAL-FREE, 100% FINITE-DIMENSIONAL
TWO-STAGE RECONSTRUCTOR (`∀ d ≥ 3`):**
uses **ZERO `α`, ZERO `S_H`, ZERO `ρ₀` in BOTH Stage 1 AND Stage 2**, ZERO continuous integrals,
ZERO measurability hypotheses on `A_noisy`, and ZERO `Ring.inverse`! -/
def oracleFreePatchTwoStageReconND {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    {k L M_η φ₁ φ₂ θ₁ θ₂ : ℝ} (hk : k ≠ 0) (hL : 0 < L)
    (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) (hM_η : 0 ≤ M_η)
    (R_b κ M_D_bound δ δ_gn : ℝ) (N_mat : ℕ)
    (A_noisy : Rd d → ℝ → ℝ → ℂ) (ϕ_data : ι → L2R d) : SupportedL2 X hX :=
  let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
  let u := oracleFreePatchStage2TowerND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub hT hk hL hφ hθ hM_η
    δ N_mat A_noisy ϕ_data
  morozovDiscrepancyRecon S R_b ((1 + 10 * κ * M_D_bound) * δ_gn) ϕ_data u

/-- **MAIN THEOREM (ALL `d ≥ 3`) — 100% ORACLE-FREE LIMITED-APERTURE TWO-STAGE NONLINEAR
DIFFRACTION TOMOGRAPHY:**
for EVERY dimension `d ≥ 3`, constructs ONE system basin `R_b > 0` such that ONE SINGLE 100%
oracle-free reconstructor `oracleFreePatchTwoStageReconND` (ZERO `α`, ZERO `S_H`, ZERO `ρ₀` in
BOTH Stage 1 AND Stage 2!) simultaneously for EVERY unknown `α > 0` and `S_H ≥ 0` achieves:
1. Guaranteed finite logarithmic stopping scale
   `t_stop ≤ max (Nat.log 2 (K₂* + 1) + 1) (⌈log₂(ρ₀ / (2 κ δ_gn))⌉)`;
2. Strict finite-dimensional membership `recon_stop ∈ V_{K(t_stop)}` with
   `finrank ℂ V_{K(t_stop)} ≤ (2 K(t_stop) + 1)^d` (`ZERO Ring.inverse`!);
3. Strictly-in-patch discrete Stage-1 sampling inside `[φ₁, φ₂] × [θ₁, θ₂]` with polylogarithmic
   count `≤ C_tot · (log(1 / δ))^{(8 + d) / 5}` (`ZERO` continuous integrals/measurability!);
4. **A posteriori optimal linear accuracy `‖recon_stop - η_*‖ ≤ 4 κ (1 + 5 κ M_D) δ_gn`!** -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem oracleFree_patchTwoStage_morozov_ND {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {φ₁ φ₂ θ₁ θ₂ M_η : ℝ} (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) (hM_η : 0 ≤ M_η) :
    let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
    let κ := Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹
    let M_D := 4 * ‖S.M‖ * ‖S.u₀‖
    let hL : 0 < L := by linarith only [hR, hRL]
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
            0 < δ_gn → 10 * κ * δ_gn ≤ R_b / 2 →
            ‖ϕ_δ - S.forwardMap (lInfToSupportedL2ND hX hR hXsub η)‖ ≤ δ_gn →
            let J := patchAdaptiveDyadicHorizonND d R k L φ₁ φ₂ θ₁ θ₂ δ
            let K_base := patchAdaptiveMaxLatticeOrderND d R k L φ₁ φ₂ θ₁ θ₂ δ
            let K_bal := patchAdaptiveGalerkinNoiseBalancedOrderND d R k L α S_H φ₁ φ₂ θ₁ θ₂
              κ M_D δ δ_gn
            let ρ₀ := patchAdaptiveReconLogConstND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
              (Real.log (1 / δ)) ^ (-(2 * α / (5 * (2 * α + (d : ℝ)))))
            let η_star := lInfToSupportedL2ND hX hR hXsub η
            let t_stop := oracleFreePatchStopIndexND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
              (hnorm.trans_lt hα1) hk hL hφ hθ hM_η R_b κ M_D δ δ_gn N_mat A_noisy ϕ_δ
            let recon_stop := oracleFreePatchTwoStageReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
              (hnorm.trans_lt hα1) hk hL hφ hθ hM_η R_b κ M_D δ δ_gn N_mat A_noisy ϕ_δ
            t_stop ≤ max (Nat.log 2 (K_bal + 1) + 1)
                (Nat.ceil (Real.log (ρ₀ / (2 * κ * δ_gn)) / Real.log 2)) ∧
              (Module.finrank ℂ (galerkinLatticeSubspaceND hX hL (stage2TowerOrder K_base t_stop)) ≤
                  (2 * stage2TowerOrder K_base t_stop + 1) ^ d ∧
                recon_stop ∈ galerkinLatticeSubspaceND hX hL (stage2TowerOrder K_base t_stop)) ∧
              ((((latticeCubeND d (adaptiveLatticeOrder J)).card *
                    (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ * patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ) : ℕ) : ℝ) ≤
                  patchAdaptiveTotalSamplesConstND d R k L φ₁ φ₂ θ₁ θ₂ *
                    (Real.log (1 / δ)) ^ ((8 + (d : ℝ)) / 5) ∧
                (∀ j ℓ : ℕ,
                  chebRealNode φ₁ φ₂ (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ) j ∈ Set.Icc φ₁ φ₂ ∧
                  chebRealNode θ₁ θ₂ (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ) ℓ ∈ Set.Icc θ₁ θ₂)) ∧
              ‖recon_stop - η_star‖ ≤ 4 * κ * (1 + 5 * κ * M_D) * δ_gn := by
  intro S κ M_D hL
  have hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1 :=
    hnorm.trans_lt hα1
  let K_pg := multiAnglePapoulisGerchbergCLMND hX Y hY hT
  have hleft : ∀ x : SupportedL2 X hX, K_pg (S.firstBorn x) = x :=
    multiAnglePapoulisGerchbergCLMND_leftInverse (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY
      hXsub hT
  have hK_le : ‖K_pg‖ ≤ κ := norm_multiAnglePapoulisGerchbergCLMND_le hX Y hY hnorm hα1
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have h1α : 0 < 1 - α_fup := sub_pos.mpr hα1
    positivity
  have hMD_nn : 0 ≤ M_D := by
    dsimp only [M_D]
    exact mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg S.M)) (norm_nonneg S.u₀)
  obtain ⟨R_b, hRb_pos, _, hbiLip, href⟩ := exists_galerkin_and_biLipschitz_basin S K_pg hleft hK_le
  refine ⟨R_b, hRb_pos, fun {α S_H} hα hSH =>
    ⟨patchAdaptiveTwoStageWarmStartThresholdND_pos d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b, ?_⟩⟩
  intro η hη hη_half hsob_sum hsob_le δ hδ_pos hδ_le A_noisy hnoise N_mat hN_mat ϕ_δ δ_gn
    hδ_gn_pos h10κ hgn_noise J K_base K_bal ρ₀ η_star t_stop recon_stop
  have hδ_ad : δ ≤ patchAdaptiveLepskiiThresholdND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ :=
    hδ_le.trans (min_le_left _ _)
  obtain ⟨hcomp, hnodes, hL2⟩ := patchAdaptiveLepskiiClosedFormReconND_oracle_rate hd hX hR hXsub
    hk hRL hφ hθ η hM_η hη hα hSH hsob_sum hsob_le hδ_pos hδ_ad A_noisy hnoise
  let η_coarse := projectToSupportedL2 hX
    (patchAdaptiveLepskiiClosedFormReconND hd X hR hk hL hφ hθ hM_η δ A_noisy)
  have hinit_raw : ‖η_coarse - η_star‖ ≤ ρ₀ :=
    (norm_projectToSupportedL2_sub_lInfToSupportedL2ND_le hX hR hXsub _ η).trans hL2
  have hρ₀_le : ρ₀ ≤ R_b / 2 :=
    patchAdaptiveReconLogConstND_mul_rpow_le_half_Rb X hR hk hL hφ hθ hM_η hα hSH hRb_pos
      hδ_pos hδ_le
  let t₀ : ℕ := max (Nat.log 2 (K_bal + 1) + 1)
    (Nat.ceil (Real.log (ρ₀ / (2 * κ * δ_gn)) / Real.log 2))
  let K_t0 : ℕ := stage2TowerOrder K_base t₀
  have hKbal_le : K_bal ≤ K_t0 := le_stage2TowerOrder_of_log_le K_base K_bal t₀ (le_max_left _ _)
  have hKbase_le_t0 : K_base ≤ K_t0 := stage2TowerOrder_ge_base K_base t₀
  have hjhat_le_t0 : adaptiveLatticeOrder
      (patchAdaptiveLepskiiIndexND hd X hR hk hL hφ hθ hM_η δ A_noisy) ≤ K_t0 :=
    (adaptiveLatticeOrder_le_patchMax_of_le_horizon
      (patchAdaptiveLepskiiIndexND_le_horizon hd X hR hk hL hφ hθ hM_η δ A_noisy)).trans
      hKbase_le_t0
  have hfix_t0 : galerkinLatticeProjND hX hL K_t0 η_coarse = η_coarse := by
    refine galerkinLatticeProjND_apply_of_mem hX hL K_t0 ?_
    dsimp only [η_coarse, patchAdaptiveLepskiiClosedFormReconND, patchAdaptiveCandidateReconND]
    exact projectToSupportedL2_fullyDiscreteSynthL2ND_mem hX hL
      (latticeCubeND_subset_of_le hjhat_le_t0) _
  have hinit_t0 : ‖galerkinLatticeProjND hX hL K_t0 η_coarse - η_star‖ ≤ ρ₀ := by
    rwa [hfix_t0]
  let ε_t0 : ℝ := L ^ α * S_H / ((K_t0 + 1 : ℕ) : ℝ) ^ α
  have hεt0_nn : 0 ≤ ε_t0 := by
    dsimp only [ε_t0]
    have hKpos : (0 : ℝ) < ((K_t0 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K_t0)
    positivity
  have hproj_t0 : ‖η_star - galerkinLatticeProjND hX hL K_t0 η_star‖ ≤ ε_t0 :=
    norm_sub_galerkinLatticeProjND_le hX hR hXsub hRL η hα hSH hsob_sum hsob_le K_t0
  have hbal_t0 : (1 + 2 * κ * M_D) * ε_t0 ≤ 2 * κ * δ_gn := by
    have hanti := sobolev_error_anti_order hL hα hSH hKbal_le
    have hbal0 := patchAdaptiveGalerkinNoiseBalancedOrderND_error_le (d := d) (R := R) (k := k)
      (φ₁ := φ₁) (φ₂ := φ₂) (θ₁ := θ₁) (θ₂ := θ₂) (δ := δ) hL hα hSH hκ_pos hMD_nn hδ_gn_pos
    have hmul : (1 + 2 * κ * M_D) * ε_t0 ≤
        (1 + 2 * κ * M_D) * (L ^ α * S_H / ((K_bal + 1 : ℕ) : ℝ) ^ α) :=
      mul_le_mul_of_nonneg_left hanti (by nlinarith only [hκ_pos, hMD_nn])
    exact hmul.trans hbal0
  have hfl_half_t0 : 2 * (1 + 2 * κ * M_D) * ε_t0 + 4 * κ * δ_gn ≤ R_b / 2 := by
    have hκδ_nn : 0 ≤ κ * δ_gn := mul_nonneg hκ_pos.le hδ_gn_pos.le
    linarith only [hbal_t0, h10κ, hκδ_nn]
  obtain ⟨_, hrate_t0, _⟩ := href (galerkinLatticeProjND hX hL K_t0)
    (galerkinLatticeProjND_idem hX hL K_t0) (norm_galerkinLatticeProjND_le_one hX hL K_t0)
    N_mat hN_mat η_star η_coarse ρ₀ ε_t0 δ_gn ϕ_δ hεt0_nn hδ_gn_pos.le
    hη_half hinit_t0 hρ₀_le hproj_t0 hgn_noise hfl_half_t0
  have horacle_t0 : ‖oracleFreePatchStage2TowerND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub hT hk hL
      hφ hθ hM_η δ N_mat A_noisy ϕ_δ t₀ - η_star‖ ≤ 10 * κ * δ_gn := by
    have hρ₀_nn : 0 ≤ ρ₀ := (norm_nonneg _).trans hinit_raw
    have hhalf := half_pow_mul_le_of_ceil_log2 hρ₀_nn (by positivity : 0 < 2 * κ * δ_gn)
      (le_max_right _ _ : Nat.ceil (Real.log (ρ₀ / (2 * κ * δ_gn)) / Real.log 2) ≤ t₀)
    dsimp only [oracleFreePatchStage2TowerND, twoStagePatchAdaptiveGalerkinReconND]
    refine (hrate_t0 t₀).trans ?_
    linarith only [hhalf, hbal_t0]
  obtain ⟨ht_le, hacc⟩ := morozovDiscrepancy_terminates_and_optimal S hκ_pos.le hMD_nn
    (fun w hw => hbiLip w η_star hw hη_half) hη_half h10κ hgn_noise horacle_t0
  have hmem_stop :
      recon_stop ∈ galerkinLatticeSubspaceND hX hL (stage2TowerOrder K_base t_stop) := by
    dsimp only [recon_stop, morozovDiscrepancyRecon, oracleFreePatchStage2TowerND,
      twoStagePatchAdaptiveGalerkinReconND]
    exact (galerkinLatticeSubspaceND hX hL _).starProjection_eq_self_iff.mp
      (proj_galerkinGaussNewtonIter S K_pg (galerkinLatticeProjND_idem hX hL _) N_mat ϕ_δ _ _)
  exact ⟨ht_le, ⟨finrank_galerkinLatticeSubspaceND_le hX hL _, hmem_stop⟩,
    ⟨hcomp, hnodes⟩, hacc⟩

/-- **Diagonal Finite-Dimensional Stage-2 Galerkin Tower (Full-Sphere Stage 1, `∀ d ≥ 3`):**
uses **ZERO `α`, ZERO `S_H`, ZERO `ρ₀` in BOTH Stage 1 AND Stage 2**! -/
def oracleFreeFullSphereStage2TowerND {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    {k L M_η : ℝ} (hk : k ≠ 0) (hL : 0 < L) (hM_η : 0 ≤ M_η) (δ : ℝ)
    (N_mat : ℕ) (A_noisy : Rd d → ℝ → ℝ → ℂ) (ϕ_data : ι → L2R d) (t : ℕ) :
    SupportedL2 X hX :=
  let K_t := stage2TowerOrder (adaptiveMaxLatticeOrderND d R k L δ) t
  twoStageAdaptiveGalerkinReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub hT hk hL hM_η
    δ K_t N_mat A_noisy ϕ_data t

/-- **100% Oracle-Free Full-Sphere Morozov Stopping Scale (`∀ d ≥ 3`, ZERO `α, S_H, ρ₀`!).** -/
def oracleFreeFullSphereStopIndexND {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    {k L M_η : ℝ} (hk : k ≠ 0) (hL : 0 < L) (hM_η : 0 ≤ M_η)
    (R_b κ M_D_bound δ δ_gn : ℝ) (N_mat : ℕ)
    (A_noisy : Rd d → ℝ → ℝ → ℂ) (ϕ_data : ι → L2R d) : ℕ :=
  let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
  let u := oracleFreeFullSphereStage2TowerND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub hT hk hL hM_η
    δ N_mat A_noisy ϕ_data
  morozovDiscrepancyStopIndex S R_b ((1 + 10 * κ * M_D_bound) * δ_gn) ϕ_data u

/-- **100% Oracle-Free Full-Sphere Two-Stage Reconstructor (`∀ d ≥ 3`, ZERO `α, S_H, ρ₀`!).** -/
def oracleFreeFullSphereTwoStageReconND {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    {k L M_η : ℝ} (hk : k ≠ 0) (hL : 0 < L) (hM_η : 0 ≤ M_η)
    (R_b κ M_D_bound δ δ_gn : ℝ) (N_mat : ℕ)
    (A_noisy : Rd d → ℝ → ℝ → ℂ) (ϕ_data : ι → L2R d) : SupportedL2 X hX :=
  let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
  let u := oracleFreeFullSphereStage2TowerND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub hT hk hL hM_η
    δ N_mat A_noisy ϕ_data
  morozovDiscrepancyRecon S R_b ((1 + 10 * κ * M_D_bound) * δ_gn) ϕ_data u

/-- **FULL-SPHERE TWIN (`∀ d ≥ 3`) — 100% ORACLE-FREE TWO-STAGE MOROZOV DISCREPANCY SOLVER:**
ZERO `α`, ZERO `S_H`, ZERO `ρ₀` in BOTH Stage 1 AND Stage 2, polylogarithmic
`O((log(1 / δ))^{1 + d / 2})` Stage-1 samples, finite logarithmic halting `t_stop ≤ t₀`, and
a posteriori optimal linear accuracy `‖recon_stop - η_*‖ ≤ 4 κ (1 + 5 κ M_D) δ_gn`! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem oracleFree_fullSphereTwoStage_morozov_ND {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {M_η : ℝ} (hM_η : 0 ≤ M_η) :
    let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
    let κ := Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹
    let M_D := 4 * ‖S.M‖ * ‖S.u₀‖
    let hL : 0 < L := by linarith only [hR, hRL]
    ∃ R_b : ℝ, 0 < R_b ∧
      ∀ {α S_H : ℝ}, 0 < α → 0 ≤ S_H →
        0 < adaptiveTwoStageWarmStartThresholdND d X R k L M_η α S_H R_b ∧
        ∀ (η : LInfRd d X), ‖η‖ ≤ M_η →
          ‖lInfToSupportedL2ND hX hR hXsub η‖ ≤ R_b / 2 →
          Summable (fun m : Fin d → ℤ =>
            ‖latticeFreqND L m‖ ^ (2 * α) *
              ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) →
          (L ^ d * ∑' m : Fin d → ℤ,
            ‖latticeFreqND L m‖ ^ (2 * α) *
              ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤ S_H ^ 2) →
          ∀ {δ : ℝ}, 0 < δ →
            δ ≤ adaptiveTwoStageWarmStartThresholdND d X R k L M_η α S_H R_b →
          ∀ (A_noisy : Rd d → ℝ → ℝ → ℂ),
            (∀ (hs : 0 < realSphereReconScaleND R k δ),
              ∀ m ∈ latticeCubeND d (adaptiveLatticeOrder (adaptiveDyadicHorizonND d R k L δ)),
              ∀ j ∈ Finset.range (dftGrid1ND R k δ), ∀ ℓ ∈ Finset.range (dftGrid2ND R k δ),
                ‖A_noisy (latticeFreqND L m) (dftNode (dftGrid1ND R k δ) j)
                    (dftNode (dftGrid2ND R k δ) ℓ) -
                  scatteringAmpRealND k η
                    (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • latticeFreqND L m) k η hs
                      hRL)
                    (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • latticeFreqND L m))
                      (dftNode (dftGrid1ND R k δ) j) (dftNode (dftGrid2ND R k δ) ℓ))‖ ≤ δ) →
          ∀ (N_mat : ℕ), 1 ≤ N_mat →
          ∀ (ϕ_δ : ι → L2R d) (δ_gn : ℝ),
            0 < δ_gn → 10 * κ * δ_gn ≤ R_b / 2 →
            ‖ϕ_δ - S.forwardMap (lInfToSupportedL2ND hX hR hXsub η)‖ ≤ δ_gn →
            let J := adaptiveDyadicHorizonND d R k L δ
            let K_base := adaptiveMaxLatticeOrderND d R k L δ
            let K_bal := adaptiveGalerkinNoiseBalancedOrderND d R k L α S_H κ M_D δ δ_gn
            let ρ₀ := adaptiveReconLogConstND d X R k L M_η α S_H *
              (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ))))
            let η_star := lInfToSupportedL2ND hX hR hXsub η
            let t_stop := oracleFreeFullSphereStopIndexND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
              (hnorm.trans_lt hα1) hk hL hM_η R_b κ M_D δ δ_gn N_mat A_noisy ϕ_δ
            let recon_stop := oracleFreeFullSphereTwoStageReconND hd k_v θ_v hαr0 hαrd hR hX Y hY
              hXsub (hnorm.trans_lt hα1) hk hL hM_η R_b κ M_D δ δ_gn N_mat A_noisy ϕ_δ
            t_stop ≤ max (Nat.log 2 (K_bal + 1) + 1)
                (Nat.ceil (Real.log (ρ₀ / (2 * κ * δ_gn)) / Real.log 2)) ∧
              (Module.finrank ℂ (galerkinLatticeSubspaceND hX hL (stage2TowerOrder K_base t_stop)) ≤
                  (2 * stage2TowerOrder K_base t_stop + 1) ^ d ∧
                recon_stop ∈ galerkinLatticeSubspaceND hX hL (stage2TowerOrder K_base t_stop)) ∧
              (((latticeCubeND d (adaptiveLatticeOrder J)).card *
                    (dftGrid1ND R k δ * dftGrid2ND R k δ) : ℕ) : ℝ) ≤
                  adaptiveTotalSamplesConstND d R k L *
                    (Real.log (1 / δ)) ^ (1 + (d : ℝ) / 2) ∧
              ‖recon_stop - η_star‖ ≤ 4 * κ * (1 + 5 * κ * M_D) * δ_gn := by
  intro S κ M_D hL
  have hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1 :=
    hnorm.trans_lt hα1
  let K_pg := multiAnglePapoulisGerchbergCLMND hX Y hY hT
  have hleft : ∀ x : SupportedL2 X hX, K_pg (S.firstBorn x) = x :=
    multiAnglePapoulisGerchbergCLMND_leftInverse (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY
      hXsub hT
  have hK_le : ‖K_pg‖ ≤ κ := norm_multiAnglePapoulisGerchbergCLMND_le hX Y hY hnorm hα1
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have h1α : 0 < 1 - α_fup := sub_pos.mpr hα1
    positivity
  have hMD_nn : 0 ≤ M_D := by
    dsimp only [M_D]
    exact mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg S.M)) (norm_nonneg S.u₀)
  obtain ⟨R_b, hRb_pos, _, hbiLip, href⟩ := exists_galerkin_and_biLipschitz_basin S K_pg hleft hK_le
  refine ⟨R_b, hRb_pos, fun {α S_H} hα hSH =>
    ⟨adaptiveTwoStageWarmStartThresholdND_pos d X R k L M_η α S_H R_b, ?_⟩⟩
  intro η hη hη_half hsob_sum hsob_le δ hδ_pos hδ_le A_noisy hnoise N_mat hN_mat ϕ_δ δ_gn
    hδ_gn_pos h10κ hgn_noise J K_base K_bal ρ₀ η_star t_stop recon_stop
  have hδ_ad : δ ≤ adaptiveLepskiiThresholdND d X R k L M_η α S_H := hδ_le.trans (min_le_left _ _)
  obtain ⟨hcomp, hL2⟩ := adaptiveLepskiiClosedFormReconND_oracle_rate hd hX hR hXsub hk hRL η hM_η
    hη hα hSH hsob_sum hsob_le hδ_pos hδ_ad A_noisy hnoise
  let η_coarse := projectToSupportedL2 hX
    (adaptiveLepskiiClosedFormReconND hd X hR hk hL hM_η δ A_noisy)
  have hinit_raw : ‖η_coarse - η_star‖ ≤ ρ₀ :=
    (norm_projectToSupportedL2_sub_lInfToSupportedL2ND_le hX hR hXsub _ η).trans hL2
  have hρ₀_le : ρ₀ ≤ R_b / 2 :=
    adaptiveReconLogConstND_mul_rpow_le_half_Rb X hR hk hL hM_η hα hSH hRb_pos hδ_pos hδ_le
  let t₀ : ℕ := max (Nat.log 2 (K_bal + 1) + 1)
    (Nat.ceil (Real.log (ρ₀ / (2 * κ * δ_gn)) / Real.log 2))
  let K_t0 : ℕ := stage2TowerOrder K_base t₀
  have hKbal_le : K_bal ≤ K_t0 := le_stage2TowerOrder_of_log_le K_base K_bal t₀ (le_max_left _ _)
  have hKbase_le_t0 : K_base ≤ K_t0 := stage2TowerOrder_ge_base K_base t₀
  have hjhat_le_t0 :
      adaptiveLatticeOrder (adaptiveLepskiiIndexND hd X hR hk hL hM_η δ A_noisy) ≤ K_t0 :=
    (adaptiveLatticeOrder_le_max_of_le_horizon
      (adaptiveLepskiiIndexND_le_horizon hd X hR hk hL hM_η δ A_noisy)).trans hKbase_le_t0
  have hfix_t0 : galerkinLatticeProjND hX hL K_t0 η_coarse = η_coarse := by
    dsimp only [η_coarse, adaptiveLepskiiClosedFormReconND, adaptiveCandidateReconND]
    exact galerkinLatticeProjND_stage1_eq_self hd hX hL k _ hjhat_le_t0 _ _ A_noisy
  have hinit_t0 : ‖galerkinLatticeProjND hX hL K_t0 η_coarse - η_star‖ ≤ ρ₀ := by
    rwa [hfix_t0]
  let ε_t0 : ℝ := L ^ α * S_H / ((K_t0 + 1 : ℕ) : ℝ) ^ α
  have hεt0_nn : 0 ≤ ε_t0 := by
    dsimp only [ε_t0]
    have hKpos : (0 : ℝ) < ((K_t0 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K_t0)
    positivity
  have hproj_t0 : ‖η_star - galerkinLatticeProjND hX hL K_t0 η_star‖ ≤ ε_t0 :=
    norm_sub_galerkinLatticeProjND_le hX hR hXsub hRL η hα hSH hsob_sum hsob_le K_t0
  have hbal_t0 : (1 + 2 * κ * M_D) * ε_t0 ≤ 2 * κ * δ_gn := by
    have hanti := sobolev_error_anti_order hL hα hSH hKbal_le
    have hbal0 := adaptiveGalerkinNoiseBalancedOrderND_error_le (d := d) (R := R) (k := k) (δ := δ)
      hL hα hSH hκ_pos hMD_nn hδ_gn_pos
    have hmul : (1 + 2 * κ * M_D) * ε_t0 ≤
        (1 + 2 * κ * M_D) * (L ^ α * S_H / ((K_bal + 1 : ℕ) : ℝ) ^ α) :=
      mul_le_mul_of_nonneg_left hanti (by nlinarith only [hκ_pos, hMD_nn])
    exact hmul.trans hbal0
  have hfl_half_t0 : 2 * (1 + 2 * κ * M_D) * ε_t0 + 4 * κ * δ_gn ≤ R_b / 2 := by
    have hκδ_nn : 0 ≤ κ * δ_gn := mul_nonneg hκ_pos.le hδ_gn_pos.le
    linarith only [hbal_t0, h10κ, hκδ_nn]
  obtain ⟨_, hrate_t0, _⟩ := href (galerkinLatticeProjND hX hL K_t0)
    (galerkinLatticeProjND_idem hX hL K_t0) (norm_galerkinLatticeProjND_le_one hX hL K_t0)
    N_mat hN_mat η_star η_coarse ρ₀ ε_t0 δ_gn ϕ_δ hεt0_nn hδ_gn_pos.le
    hη_half hinit_t0 hρ₀_le hproj_t0 hgn_noise hfl_half_t0
  have horacle_t0 : ‖oracleFreeFullSphereStage2TowerND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub hT hk
      hL hM_η δ N_mat A_noisy ϕ_δ t₀ - η_star‖ ≤ 10 * κ * δ_gn := by
    have hρ₀_nn : 0 ≤ ρ₀ := (norm_nonneg _).trans hinit_raw
    have hhalf := half_pow_mul_le_of_ceil_log2 hρ₀_nn (by positivity : 0 < 2 * κ * δ_gn)
      (le_max_right _ _ : Nat.ceil (Real.log (ρ₀ / (2 * κ * δ_gn)) / Real.log 2) ≤ t₀)
    dsimp only [oracleFreeFullSphereStage2TowerND, twoStageAdaptiveGalerkinReconND]
    refine (hrate_t0 t₀).trans ?_
    linarith only [hhalf, hbal_t0]
  obtain ⟨ht_le, hacc⟩ := morozovDiscrepancy_terminates_and_optimal S hκ_pos.le hMD_nn
    (fun w hw => hbiLip w η_star hw hη_half) hη_half h10κ hgn_noise horacle_t0
  have hmem_stop :
      recon_stop ∈ galerkinLatticeSubspaceND hX hL (stage2TowerOrder K_base t_stop) := by
    dsimp only [recon_stop, morozovDiscrepancyRecon, oracleFreeFullSphereStage2TowerND,
      twoStageAdaptiveGalerkinReconND]
    exact (galerkinLatticeSubspaceND hX hL _).starProjection_eq_self_iff.mp
      (proj_galerkinGaussNewtonIter S K_pg (galerkinLatticeProjND_idem hX hL _) N_mat ϕ_δ _ _)
  exact ⟨ht_le, ⟨finrank_galerkinLatticeSubspaceND_le hX hL _, hmem_stop⟩, hcomp, hacc⟩

end OracleFreeTwoStageDiagonalTowerND

/-!
## Section 3: Literal 3D Outgoing Helmholtz PDE + 100% Oracle-Free Morozov Solver
-/

section Helmholtz3DOracleFreeMorozov

private theorem helmholtz3D_MD_le_four_aux {ι : Type*} [Fintype ι] (k_v : ι → ℝ) (θ_v : ι → R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    let S := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
    4 * ‖S.M‖ * ‖S.u₀‖ ≤ 4 := by
  intro S
  have hM : ‖S.M‖ ≤ 1 := norm_multiAngleMeasBilin_le_one k_v θ_v hX Y hY
  have hu : ‖S.u₀‖ ≤ 1 := norm_multiAngleIncidentWave_le_one k_v θ_v X
  have hMu : ‖S.M‖ * ‖S.u₀‖ ≤ 1 :=
    (mul_le_mul hM hu (norm_nonneg S.u₀) zero_le_one).trans_eq (one_mul 1)
  linarith only [hMu]

/-- **Diagonal Finite-Dim 3D Outgoing Helmholtz Stage-2 Tower (100% Limited-Aperture, ZERO `α, S_H,
ρ₀`!).** -/
def oracleFreeHelmholtz3DPatchTower {ι : Type*} [Fintype ι] (k_v : ι → ℝ) (θ_v : ι → R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    {k₀ L M_η φ₁ φ₂ θ₁ θ₂ : ℝ} (hk₀ : k₀ ≠ 0) (hL : 0 < L)
    (hφ : φ₁ < φ₂) (hθp : θ₁ < θ₂) (hM_η : 0 ≤ M_η) (δ : ℝ)
    (N_mat : ℕ) (A_noisy : R3 → ℝ → ℝ → ℂ) (ϕ_data : ι → L2R 3) (t : ℕ) :
    SupportedL2 X hX :=
  let K_t := stage2TowerOrder (patchAdaptiveMaxLatticeOrderND 3 R k₀ L φ₁ φ₂ θ₁ θ₂ δ) t
  helmholtz3DPatchAdaptiveGalerkinRecon k_v θ_v hX Y hY hR hXsub hT hk₀ hL hφ hθp hM_η
    δ K_t N_mat A_noisy ϕ_data t

/-- **100% Oracle-Free 3D Outgoing Helmholtz Limited-Aperture Morozov Stopping Index**
using explicit physical threshold `(1 + 40 κ) δ_gn` (**ZERO `α`, ZERO `S_H`, ZERO `ρ₀`!**). -/
def oracleFreeHelmholtz3DPatchStopIndex {ι : Type*} [Fintype ι] (k_v : ι → ℝ) (θ_v : ι → R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    {k₀ L M_η φ₁ φ₂ θ₁ θ₂ : ℝ} (hk₀ : k₀ ≠ 0) (hL : 0 < L)
    (hφ : φ₁ < φ₂) (hθp : θ₁ < θ₂) (hM_η : 0 ≤ M_η)
    (R_b κ δ δ_gn : ℝ) (N_mat : ℕ)
    (A_noisy : R3 → ℝ → ℝ → ℂ) (ϕ_data : ι → L2R 3) : ℕ :=
  let S := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
  let u := oracleFreeHelmholtz3DPatchTower k_v θ_v hX Y hY hR hXsub hT hk₀ hL hφ hθp hM_η
    δ N_mat A_noisy ϕ_data
  morozovDiscrepancyStopIndex S R_b ((1 + 40 * κ) * δ_gn) ϕ_data u

/-- **100% ORACLE-FREE LITERAL 3D OUTGOING HELMHOLTZ LIMITED-APERTURE RECONSTRUCTOR:**
uses **ZERO `α`, ZERO `S_H`, ZERO `ρ₀` in BOTH Stage 1 AND Stage 2**, ZERO continuous integrals,
ZERO measurability hypotheses on `A_noisy`, and ZERO `Ring.inverse`! -/
def oracleFreeHelmholtz3DPatchRecon {ι : Type*} [Fintype ι] (k_v : ι → ℝ) (θ_v : ι → R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    {k₀ L M_η φ₁ φ₂ θ₁ θ₂ : ℝ} (hk₀ : k₀ ≠ 0) (hL : 0 < L)
    (hφ : φ₁ < φ₂) (hθp : θ₁ < θ₂) (hM_η : 0 ≤ M_η)
    (R_b κ δ δ_gn : ℝ) (N_mat : ℕ)
    (A_noisy : R3 → ℝ → ℝ → ℂ) (ϕ_data : ι → L2R 3) : SupportedL2 X hX :=
  let S := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
  let u := oracleFreeHelmholtz3DPatchTower k_v θ_v hX Y hY hR hXsub hT hk₀ hL hφ hθp hM_η
    δ N_mat A_noisy ϕ_data
  morozovDiscrepancyRecon S R_b ((1 + 40 * κ) * δ_gn) ϕ_data u

/-- **100% Oracle-Free Literal 3D Outgoing Helmholtz Morozov Guarantee Predicate** (reusable
cleanly in downstream FUP and crown-jewel capstones). -/
def Helmholtz3DOracleFreePatchMorozovGuarantee {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k₀ L : ℝ} (hk₀ : k₀ ≠ 0) (hRL : 2 * R < L)
    {φ₁ φ₂ θ₁ θ₂ M_η α S_H R_b : ℝ} (hφ : φ₁ < φ₂) (hθp : θ₁ < θ₂) (hM_η : 0 ≤ M_η)
    (η : LInfRd 3 X) : Prop :=
  let S := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
  let κ := Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹
  let hL : 0 < L := by linarith only [hR, hRL]
  ∀ {δ : ℝ}, 0 < δ →
    δ ≤ patchAdaptiveTwoStageWarmStartThresholdND 3 X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b →
  ∀ (A_noisy : R3 → ℝ → ℝ → ℂ),
    (∀ (hs : 0 < patchReconScaleND R k₀ φ₁ φ₂ θ₁ θ₂ δ),
      ∀ m ∈ latticeCubeND 3
        (adaptiveLatticeOrder (patchAdaptiveDyadicHorizonND 3 R k₀ L φ₁ φ₂ θ₁ θ₂ δ)),
      ∀ j ∈ Finset.range (patchGrid1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ),
      ∀ ℓ ∈ Finset.range (patchGrid2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ),
        ‖A_noisy (latticeFreqND L m)
            (chebRealNode φ₁ φ₂ (patchGrid1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) j)
            (chebRealNode θ₁ θ₂ (patchGrid2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) ℓ) -
          scatteringAmpRealND k₀ η
            (cgoWavefieldL2ND (le_refl 3) hX hR hXsub ((2 * Real.pi) • latticeFreqND L m) k₀ η hs
              hRL)
            (sphereRealPointND (le_refl 3)
              (cgoFrameND (le_refl 3) ((2 * Real.pi) • latticeFreqND L m))
              (chebRealNode φ₁ φ₂ (patchGrid1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) j)
              (chebRealNode θ₁ θ₂ (patchGrid2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) ℓ))‖ ≤ δ) →
  ∀ (N_mat : ℕ), 1 ≤ N_mat →
  ∀ (ϕ_δ : ι → L2R 3) (δ_gn : ℝ),
    0 < δ_gn → 10 * κ * δ_gn ≤ R_b / 2 →
    ‖ϕ_δ - S.forwardMap (lInfToSupportedL2ND hX hR hXsub η)‖ ≤ δ_gn →
    let J := patchAdaptiveDyadicHorizonND 3 R k₀ L φ₁ φ₂ θ₁ θ₂ δ
    let K_base := patchAdaptiveMaxLatticeOrderND 3 R k₀ L φ₁ φ₂ θ₁ θ₂ δ
    let K_bal := patchAdaptiveGalerkinNoiseBalancedOrderND 3 R k₀ L α S_H φ₁ φ₂ θ₁ θ₂ κ 4 δ δ_gn
    let ρ₀ := patchAdaptiveReconLogConstND 3 X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
      (Real.log (1 / δ)) ^ (-(2 * α / (5 * (2 * α + (3 : ℝ)))))
    let η_star := lInfToSupportedL2ND hX hR hXsub η
    let t_stop := oracleFreeHelmholtz3DPatchStopIndex k_v θ_v hX Y hY hR hXsub
      (hnorm.trans_lt hα1) hk₀ hL hφ hθp hM_η R_b κ δ δ_gn N_mat A_noisy ϕ_δ
    let recon_stop := oracleFreeHelmholtz3DPatchRecon k_v θ_v hX Y hY hR hXsub
      (hnorm.trans_lt hα1) hk₀ hL hφ hθp hM_η R_b κ δ δ_gn N_mat A_noisy ϕ_δ
    t_stop ≤ max (Nat.log 2 (K_bal + 1) + 1)
        (Nat.ceil (Real.log (ρ₀ / (2 * κ * δ_gn)) / Real.log 2)) ∧
      (Module.finrank ℂ (galerkinLatticeSubspaceND hX hL (stage2TowerOrder K_base t_stop)) ≤
          (2 * stage2TowerOrder K_base t_stop + 1) ^ 3 ∧
        recon_stop ∈ galerkinLatticeSubspaceND hX hL (stage2TowerOrder K_base t_stop)) ∧
      ((((latticeCubeND 3 (adaptiveLatticeOrder J)).card *
            (patchGrid1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ * patchGrid2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) : ℕ) : ℝ) ≤
          patchAdaptiveTotalSamplesConstND 3 R k₀ L φ₁ φ₂ θ₁ θ₂ *
            (Real.log (1 / δ)) ^ (11 / 5 : ℝ) ∧
        (∀ j ℓ : ℕ,
          chebRealNode φ₁ φ₂ (patchGrid1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) j ∈ Set.Icc φ₁ φ₂ ∧
          chebRealNode θ₁ θ₂ (patchGrid2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) ℓ ∈ Set.Icc θ₁ θ₂)) ∧
      ‖recon_stop - η_star‖ ≤ 4 * κ * (1 + 20 * κ) * δ_gn

/-- **MAIN 3D PHYSICAL THEOREM — LITERAL 3D OUTGOING HELMHOLTZ PDE + 100% ORACLE-FREE
LIMITED-APERTURE MOROZOV DISCREPANCY SOLVER:**
for EVERY multi-view 3D outgoing Helmholtz system `multiAngleHelmholtz3DSystem`, constructs ONE
system basin `R_b > 0` such that ONE SINGLE 100% oracle-free solver
`oracleFreeHelmholtz3DPatchRecon` (ZERO `α`, ZERO `S_H`, ZERO `ρ₀` in BOTH Stage 1 AND Stage 2!)
simultaneously certifies:
1. `Helmholtz3DPhysicalWavefieldCert` (whole-space distributional PDE + classical exterior PDE +
   `O(r⁻²)` far-field + outgoing Sommerfeld radiation for EVERY view);
2. `Helmholtz3DOracleFreePatchMorozovGuarantee`: finite logarithmic halting `t_stop ≤ t₀`, strict
   finite-dimensional membership in `V_{K(t_stop)}`, strictly-in-patch `O((log(1/δ))^{11/5})`
   Stage-1 sampling, AND explicit numeric floor **`≤ 4 κ (1 + 20 κ) δ_gn`**! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem helmholtz3D_oracleFree_patchMorozov_recon {ι : Type*} [Fintype ι] [Nonempty ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) (hθ : ∀ j, ‖θ_v j‖ = 1)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {φ₁ φ₂ θ₁ θ₂ M_η : ℝ} (hφ : φ₁ < φ₂) (hθp : θ₁ < θ₂) (hM_η : 0 ≤ M_η) :
    ∃ R_b : ℝ, 0 < R_b ∧
      ∀ {α S_H : ℝ}, 0 < α → 0 ≤ S_H →
        0 < patchAdaptiveTwoStageWarmStartThresholdND 3 X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b ∧
        ∀ (η : LInfRd 3 X), ‖η‖ ≤ M_η →
          ‖lInfToSupportedL2ND hX hR hXsub η‖ ≤ R_b / 2 →
          Helmholtz3DPhysicalWavefieldCert k_v θ_v hX Y hY hR hXsub
              (lInfToSupportedL2ND hX hR hXsub η) ∧
          (Summable (fun m : Fin 3 → ℤ =>
              ‖latticeFreqND L m‖ ^ (2 * α) *
                ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) →
            (L ^ 3 * ∑' m : Fin 3 → ℤ,
              ‖latticeFreqND L m‖ ^ (2 * α) *
                ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤ S_H ^ 2) →
            Helmholtz3DOracleFreePatchMorozovGuarantee k_v θ_v hX Y hY hR hXsub hnorm hα1 hk₀ hRL
              hφ hθp hM_η (α := α) (S_H := S_H) (R_b := R_b) η) := by
  let S := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
  let κ := Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹
  have hL : 0 < L := by linarith only [hR, hRL]
  have hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1 :=
    hnorm.trans_lt hα1
  let K_pg := multiAnglePapoulisGerchbergCLM hX Y hY hT
  have hleft : ∀ x : SupportedL2 X hX, K_pg (S.firstBorn x) = x :=
    multiAnglePapoulisGerchbergCLM_leftInverse k_v θ_v hX Y hY hR hXsub hT
  have hK_le : ‖K_pg‖ ≤ κ := norm_multiAnglePapoulisGerchbergCLM_le hX Y hY hnorm hα1
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have h1α : 0 < 1 - α_fup := sub_pos.mpr hα1
    positivity
  let m_norm : ℝ := 4 * ‖S.M‖ * ‖S.u₀‖
  have hMD_le : m_norm ≤ 4 := helmholtz3D_MD_le_four_aux k_v θ_v hX Y hY hR hXsub
  obtain ⟨R_b, hRb_pos, hG_Rb, hbiLip, href⟩ :=
    exists_galerkin_and_biLipschitz_basin S K_pg hleft hK_le
  refine ⟨R_b, hRb_pos, fun {α S_H} hα hSH =>
    ⟨patchAdaptiveTwoStageWarmStartThresholdND_pos 3 X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b, ?_⟩⟩
  intro η hη hη_half
  have hGη_lt1 : ‖S.G‖ * ‖lInfToSupportedL2ND hX hR hXsub η‖ < 1 := by
    have hRb_nn : 0 ≤ R_b := hRb_pos.le
    have hle : ‖lInfToSupportedL2ND hX hR hXsub η‖ ≤ R_b := by linarith only [hη_half, hRb_nn]
    have h1 : ‖S.G‖ * ‖lInfToSupportedL2ND hX hR hXsub η‖ ≤ ‖S.G‖ * R_b :=
      mul_le_mul_of_nonneg_left hle (norm_nonneg S.G)
    linarith only [h1, hG_Rb]
  refine ⟨helmholtz3DPhysicalWavefieldCert_of_norm_lt_one k_v θ_v hθ hX Y hY hR hXsub hGη_lt1, ?_⟩
  intro hsob_sum hsob_le δ hδ_pos hδ_le A_noisy hnoise N_mat hN_mat ϕ_δ δ_gn hδ_gn_pos h10κ
    hgn_noise J K_base K_bal ρ₀ η_star t_stop recon_stop
  have hδ_ad : δ ≤ patchAdaptiveLepskiiThresholdND 3 X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂ :=
    hδ_le.trans (min_le_left _ _)
  obtain ⟨hcomp, hnodes, hL2⟩ := patchAdaptiveLepskiiClosedFormReconND_oracle_rate (le_refl 3) hX
    hR hXsub hk₀ hRL hφ hθp η hM_η hη hα hSH hsob_sum hsob_le hδ_pos hδ_ad A_noisy hnoise
  have hcomp' : (((latticeCubeND 3 (adaptiveLatticeOrder J)).card *
        (patchGrid1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ * patchGrid2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) : ℕ) : ℝ) ≤
      patchAdaptiveTotalSamplesConstND 3 R k₀ L φ₁ φ₂ θ₁ θ₂ *
        (Real.log (1 / δ)) ^ (11 / 5 : ℝ) := by
    convert hcomp using 2
    norm_num
  let η_coarse := projectToSupportedL2 hX
    (patchAdaptiveLepskiiClosedFormReconND (le_refl 3) X hR hk₀ hL hφ hθp hM_η δ A_noisy)
  have hinit_raw : ‖η_coarse - η_star‖ ≤ ρ₀ :=
    (norm_projectToSupportedL2_sub_lInfToSupportedL2ND_le hX hR hXsub _ η).trans hL2
  have hρ₀_le : ρ₀ ≤ R_b / 2 :=
    patchAdaptiveReconLogConstND_mul_rpow_le_half_Rb X hR hk₀ hL hφ hθp hM_η hα hSH hRb_pos
      hδ_pos hδ_le
  let t₀ : ℕ := max (Nat.log 2 (K_bal + 1) + 1)
    (Nat.ceil (Real.log (ρ₀ / (2 * κ * δ_gn)) / Real.log 2))
  let K_t0 : ℕ := stage2TowerOrder K_base t₀
  have hKbal_le : K_bal ≤ K_t0 := le_stage2TowerOrder_of_log_le K_base K_bal t₀ (le_max_left _ _)
  have hKbase_le_t0 : K_base ≤ K_t0 := stage2TowerOrder_ge_base K_base t₀
  have hjhat_le_t0 : adaptiveLatticeOrder
      (patchAdaptiveLepskiiIndexND (le_refl 3) X hR hk₀ hL hφ hθp hM_η δ A_noisy) ≤ K_t0 :=
    (adaptiveLatticeOrder_le_patchMax_of_le_horizon
      (patchAdaptiveLepskiiIndexND_le_horizon (le_refl 3) X hR hk₀ hL hφ hθp hM_η δ A_noisy)).trans
      hKbase_le_t0
  have hfix_t0 : galerkinLatticeProjND hX hL K_t0 η_coarse = η_coarse := by
    refine galerkinLatticeProjND_apply_of_mem hX hL K_t0 ?_
    dsimp only [η_coarse, patchAdaptiveLepskiiClosedFormReconND, patchAdaptiveCandidateReconND]
    exact projectToSupportedL2_fullyDiscreteSynthL2ND_mem hX hL
      (latticeCubeND_subset_of_le hjhat_le_t0) _
  have hinit_t0 : ‖galerkinLatticeProjND hX hL K_t0 η_coarse - η_star‖ ≤ ρ₀ := by
    rwa [hfix_t0]
  let ε_t0 : ℝ := L ^ α * S_H / ((K_t0 + 1 : ℕ) : ℝ) ^ α
  have hεt0_nn : 0 ≤ ε_t0 := by
    dsimp only [ε_t0]
    have hKpos : (0 : ℝ) < ((K_t0 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K_t0)
    positivity
  have hproj_t0 : ‖η_star - galerkinLatticeProjND hX hL K_t0 η_star‖ ≤ ε_t0 :=
    norm_sub_galerkinLatticeProjND_le hX hR hXsub hRL η hα hSH hsob_sum hsob_le K_t0
  have h1MD_le : 1 + 2 * κ * m_norm ≤ 1 + 8 * κ := by
    have hmul : 2 * κ * m_norm ≤ 2 * κ * 4 := mul_le_mul_of_nonneg_left hMD_le (by positivity)
    linarith only [hmul]
  have hbal_8 : (1 + 8 * κ) * ε_t0 ≤ 2 * κ * δ_gn := by
    have hanti := sobolev_error_anti_order hL hα hSH hKbal_le
    have hbal0 := patchAdaptiveGalerkinNoiseBalancedOrderND_error_le (d := 3) (R := R) (k := k₀)
      (φ₁ := φ₁) (φ₂ := φ₂) (θ₁ := θ₁) (θ₂ := θ₂) (M_D := 4) (δ := δ)
      hL hα hSH hκ_pos (by norm_num) hδ_gn_pos
    have hbal1 : (1 + 8 * κ) * (L ^ α * S_H / ((K_bal + 1 : ℕ) : ℝ) ^ α) ≤ 2 * κ * δ_gn := by
      convert hbal0 using 2; ring
    have hmul : (1 + 8 * κ) * ε_t0 ≤
        (1 + 8 * κ) * (L ^ α * S_H / ((K_bal + 1 : ℕ) : ℝ) ^ α) :=
      mul_le_mul_of_nonneg_left hanti (by linarith only [hκ_pos])
    exact hmul.trans hbal1
  have hbal_m : (1 + 2 * κ * m_norm) * ε_t0 ≤ 2 * κ * δ_gn :=
    (mul_le_mul_of_nonneg_right h1MD_le hεt0_nn).trans hbal_8
  have hfl_half_t0 : 2 * (1 + 2 * κ * m_norm) * ε_t0 + 4 * κ * δ_gn ≤ R_b / 2 := by
    have hκδ_nn : 0 ≤ κ * δ_gn := mul_nonneg hκ_pos.le hδ_gn_pos.le
    linarith only [hbal_m, h10κ, hκδ_nn]
  obtain ⟨_, hrate_t0, _⟩ := href (galerkinLatticeProjND hX hL K_t0)
    (galerkinLatticeProjND_idem hX hL K_t0) (norm_galerkinLatticeProjND_le_one hX hL K_t0)
    N_mat hN_mat η_star η_coarse ρ₀ ε_t0 δ_gn ϕ_δ hεt0_nn hδ_gn_pos.le
    hη_half hinit_t0 hρ₀_le hproj_t0 hgn_noise hfl_half_t0
  have horacle_t0 : ‖oracleFreeHelmholtz3DPatchTower k_v θ_v hX Y hY hR hXsub hT hk₀ hL hφ hθp
      hM_η δ N_mat A_noisy ϕ_δ t₀ - η_star‖ ≤ 10 * κ * δ_gn := by
    have hρ₀_nn : 0 ≤ ρ₀ := (norm_nonneg _).trans hinit_raw
    have hhalf := half_pow_mul_le_of_ceil_log2 hρ₀_nn (by positivity : 0 < 2 * κ * δ_gn)
      (le_max_right _ _ : Nat.ceil (Real.log (ρ₀ / (2 * κ * δ_gn)) / Real.log 2) ≤ t₀)
    dsimp only [oracleFreeHelmholtz3DPatchTower, helmholtz3DPatchAdaptiveGalerkinRecon]
    refine (hrate_t0 t₀).trans ?_
    linarith only [hhalf, hbal_m]
  have hbiLip4 : ∀ w : SupportedL2 X hX, ‖w‖ ≤ R_b →
      ‖S.forwardMap w - S.forwardMap η_star‖ ≤ 4 * ‖w - η_star‖ ∧
        ‖w - η_star‖ ≤ 2 * κ * ‖S.forwardMap w - S.forwardMap η_star‖ := fun w hw => by
    obtain ⟨hu, hl⟩ := hbiLip w η_star hw hη_half
    exact ⟨hu.trans (mul_le_mul_of_nonneg_right hMD_le (norm_nonneg _)), hl⟩
  obtain ⟨ht_le, hacc⟩ := morozovDiscrepancy_terminates_and_optimal S hκ_pos.le
    (by norm_num : (0 : ℝ) ≤ 4) hbiLip4 hη_half h10κ hgn_noise horacle_t0
  have hacc' : ‖recon_stop - η_star‖ ≤ 4 * κ * (1 + 20 * κ) * δ_gn := by
    have heq_τ : (1 + 10 * κ * (4 : ℝ)) * δ_gn = (1 + 40 * κ) * δ_gn := by ring
    have heq_rhs : 4 * κ * (1 + 5 * κ * (4 : ℝ)) * δ_gn = 4 * κ * (1 + 20 * κ) * δ_gn := by ring
    dsimp only [recon_stop, oracleFreeHelmholtz3DPatchRecon]
    rw [← heq_τ, ← heq_rhs]
    exact hacc
  have ht_le' : t_stop ≤ max (Nat.log 2 (K_bal + 1) + 1)
      (Nat.ceil (Real.log (ρ₀ / (2 * κ * δ_gn)) / Real.log 2)) := by
    have heq_τ : (1 + 10 * κ * (4 : ℝ)) * δ_gn = (1 + 40 * κ) * δ_gn := by ring
    dsimp only [t_stop, oracleFreeHelmholtz3DPatchStopIndex]
    rw [← heq_τ]
    exact ht_le
  have hmem_stop :
      recon_stop ∈ galerkinLatticeSubspaceND hX hL (stage2TowerOrder K_base t_stop) := by
    dsimp only [recon_stop, oracleFreeHelmholtz3DPatchRecon, morozovDiscrepancyRecon,
      oracleFreeHelmholtz3DPatchTower, helmholtz3DPatchAdaptiveGalerkinRecon]
    exact (galerkinLatticeSubspaceND hX hL _).starProjection_eq_self_iff.mp
      (proj_galerkinGaussNewtonIter S K_pg (galerkinLatticeProjND_idem hX hL _) N_mat ϕ_δ _ _)
  exact ⟨ht_le', ⟨finrank_galerkinLatticeSubspaceND_le hX hL _, hmem_stop⟩,
    ⟨hcomp', hnodes⟩, hacc'⟩

/-- **ZERO-ABSTRACT-HYPOTHESIS PILLAR #6B COHEN FUP → LITERAL 3D OUTGOING HELMHOLTZ 100%
ORACLE-FREE LIMITED-APERTURE MOROZOV SOLVER:**
derives the multi-view spatial–spectral contraction `‖P_X P_{⋂ Y_j}‖ ≤ C h^β < 1` directly from
Pillar #6B Cohen FUP (`ν`-porous `X` and `jointMask Y`) and certifies simultaneously
`Helmholtz3DPhysicalWavefieldCert` + `Helmholtz3DOracleFreePatchMorozovGuarantee` (`≤ 4 κ (1 + 20 κ)
δ_gn`, ZERO `α`, ZERO `S_H`, ZERO `ρ₀` in BOTH Stage 1 AND Stage 2)! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem helmholtz3D_fup_oracleFree_patchMorozov_superResolution (ν : ℝ) (hν : 0 < ν) :
    ∃ (β C h₀ : ℝ), 0 < β ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 / 100 ∧
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (h : ℝ) (X : Set R3) (Y : ι → Set R3)
        (hX : MeasurableSet X) (hY : ∀ j, MeasurableSet (Y j)),
        h ∈ Set.Ioo 0 h₀ →
        ∀ (hXcube : X ⊆ cube (-1) 1), PorousOnBalls ν h 1 X →
        jointMask Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines ν 1 h⁻¹ (jointMask Y) →
        ∃ (hnorm : ‖spatialProj X hX *
            spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ C * h ^ β)
          (hCh : C * h ^ β < 1),
        ∀ (k_v : ι → ℝ) (θ_v : ι → R3), (∀ j, ‖θ_v j‖ = 1) →
        ∀ {k₀ L φ₁ φ₂ θ₁ θ₂ M_η : ℝ} (hk₀ : k₀ ≠ 0) (hRL : 2 * Real.sqrt 3 < L)
          (hφ : φ₁ < φ₂) (hθp : θ₁ < θ₂) (hM_η : 0 ≤ M_η),
          ∃ R_b : ℝ, 0 < R_b ∧
            ∀ {α S_H : ℝ}, 0 < α → 0 ≤ S_H →
              0 < patchAdaptiveTwoStageWarmStartThresholdND 3 X (Real.sqrt 3) k₀ L M_η α S_H
                φ₁ φ₂ θ₁ θ₂ R_b ∧
              ∀ (η : LInfRd 3 X), ‖η‖ ≤ M_η →
                ‖lInfToSupportedL2ND hX (Real.sqrt_pos.mpr (by norm_num))
                    (cube_subset_closedBall_sqrt3 hXcube) η‖ ≤ R_b / 2 →
                Helmholtz3DPhysicalWavefieldCert k_v θ_v hX Y hY
                    (Real.sqrt_pos.mpr (by norm_num)) (cube_subset_closedBall_sqrt3 hXcube)
                    (lInfToSupportedL2ND hX (Real.sqrt_pos.mpr (by norm_num))
                      (cube_subset_closedBall_sqrt3 hXcube) η) ∧
                (Summable (fun m : Fin 3 → ℤ =>
                    ‖latticeFreqND L m‖ ^ (2 * α) *
                      ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) →
                  (L ^ 3 * ∑' m : Fin 3 → ℤ,
                    ‖latticeFreqND L m‖ ^ (2 * α) *
                      ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤
                    S_H ^ 2) →
                  Helmholtz3DOracleFreePatchMorozovGuarantee k_v θ_v hX Y hY
                    (Real.sqrt_pos.mpr (by norm_num)) (cube_subset_closedBall_sqrt3 hXcube)
                    hnorm hCh hk₀ hRL hφ hθp hM_η (α := α) (S_H := S_H) (R_b := R_b) η) := by
  obtain ⟨β, C, h₀, hβ, hC, hh₀_pos, hh₀_le, hFUP⟩ :=
    fup_spatial_spectral_contraction (d := 3) ν hν
  refine ⟨β, C, h₀, hβ, hC, hh₀_pos, hh₀_le,
    fun {ι} _ _ h X Y hX hY hh hXcube hXpor hYcube hYpor => ?_⟩
  obtain ⟨hnorm, hCh⟩ := hFUP h X (jointMask Y) hX (measurableSet_jointMask Y hY) hh
    hXcube hXpor hYcube hYpor
  refine ⟨hnorm, hCh, fun k_v θ_v hθ {k₀ L φ₁ φ₂ θ₁ θ₂ M_η} hk₀ hRL hφ hθp hM_η => ?_⟩
  exact helmholtz3D_oracleFree_patchMorozov_recon k_v θ_v hθ hX Y hY
    (Real.sqrt_pos.mpr (by norm_num)) (cube_subset_closedBall_sqrt3 hXcube) hnorm hCh hk₀ hRL
    hφ hθp hM_η

end Helmholtz3DOracleFreeMorozov

end MathlibExt.Analysis.Scattering.AdaptiveStage2DiscrepancyStoppingND
