/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SpatialArrayMultiFrequencyContinuationND

/-!
# 100% Projected Finite-Dimensional Galerkin–Neumann Multi-Frequency Beyond-Born Continuation

This module upgrades Track A Steps 34–35 (`MultiFrequencyBeyondBornContinuationND` and
`SpatialArrayMultiFrequencyContinuationND`) by eliminating BOTH **infinite-dimensional iterates**
AND **`Ring.inverse` in Jacobian updates** across **EVERY frequency stage `j = 0, …, M`** of
vacuum-initialized multi-frequency beyond-Born continuation!

## Main Results

1. **Joint `(S, η)` Beyond-Born Galerkin DBIM + Two-Sided Bi-Lipschitz Tube Transfer
   (`IsUniformGalerkinDbimTubePoint`, `exists_joint_beyondBorn_galerkin_tube_transfer`,
   `exists_compact_multiFreq_galerkin_tube`):**
   - Around ANY non-resonant left-invertible pair `(S_*, η_*)`, simultaneously certifies:
     (i) uniform non-resonance `IsUnit (1 - S.G u)` on `‖u - η_bg‖ ≤ 4 * r_path`,
     (ii) **two-sided beyond-Born bi-Lipschitz equivalence** `(M_path, 4 * κ_path)` on
          `‖u - η_bg‖ ≤ 4 * r_path` and `‖η_target - η_bg‖ ≤ 2 * r_path`, AND
     (iii) **100% projected finite-dim Galerkin–Neumann DBIM (`galerkinDbimIter`)** for ANY
           bounded idempotent projection `P` (`P² = P`, `‖P‖ ≤ 1`, `P η_bg = η_bg`) and ANY
           Neumann polynomial order `N ≥ 1` (**ZERO `Ring.inverse` in Jacobian updates!**).
   - Heine–Borel compactness over `[0, 1]` yields uniform `(κ_path, M_path, r_path, M, K_param)`.

2. **100% Projected Finite-Dimensional Multi-Frequency Continuation Chain with ZERO Error
   Accumulation (`galerkinMultiFreqDbimChain`, `galerkinMultiFreqDbimFinalRefine`,
   `galerkinMultiFreqDbimChain_noisy_zero_accumulation`,
   `abstract_vacuum_to_highFreq_galerkin_continuation`):**
   - Starting from `P η₀ ∈ ran(P)`, proves that at **EVERY frequency stage `0 ≤ j ≤ M`**:
     * `P (chain j) = chain j` (**strict finite-dim subspace invariance across the entire sweep!**),
     * `‖chain j - γ(t_j)‖ ≤ r_path / 2` (**ZERO error accumulation independent of `M`!**),
     * `IsUnit (1 - (S_seq j).G (chain j))` (certified non-resonance at every stage!),
     * `IsUniformGalerkinDbimTubePoint (S_seq M) ... (chain (M - 1))` (terminal two-sided
       bi-Lipschitz lock ready for observable Morozov discrepancy stopping!).
   - At target frequency `ω = 1`, `galerkinMultiFreqDbimFinalRefine` stays strictly inside `ran(P)`
     and achieves `≤ 3 * (1 + 4 * κ_path * M_path) * ε_P + 12 * κ_path * δ` in logarithmic steps.

3. **Concrete `∀ d ≥ 3` Riesz–Helmholtz & Literal 3D Outgoing Helmholtz PDE — 100% Spatial-Point-
   Sensor-Array-In → Finite-Dim `V_K`-Out Vacuum-Initialized Multi-Frequency Solvers
   (`spatialArray_galerkin_multiFreq_beyondBorn_continuation_ND`,
   `helmholtz3D_spatialArray_galerkin_multiFreq_beyondBorn_continuation`):**
   - **ZERO** Born smallness (`∀ B > 0`), **ZERO** prior guess, **ZERO** Stage-1 CGO,
     **ZERO** frequency-domain inputs, **ZERO** integrals, **ZERO** `(β, S_meas)` oracles,
     **ZERO** `Ring.inverse` in Jacobian updates, **ZERO** infinite-dimensional iterates
     (`chain j ∈ V_K`, `refine m_final ∈ V_K`, `finrank V_K ≤ (2K+1)^d` at EVERY stage!),
     **ZERO** error accumulation across all `M` frequencies, AND literal
     `Helmholtz3DBeyondBornPhysicalWavefieldCert` at **EVERY** `ω ∈ [0, 1]`!
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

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

namespace MathlibExt.Analysis.Scattering.FiniteDimGalerkinMultiFreqContinuationND

/-!
## Section 1: Joint `(S, η)` Beyond-Born Galerkin DBIM & Two-Sided Bi-Lipschitz Tube Transfer
-/

section JointGalerkinTubeTransfer

variable {𝕜 E U F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Helper: if `P (u - η_bg) = u - η_bg` and `P η_bg = η_bg`, then `P u = u`. -/
theorem proj_eq_self_of_sub_and_bg (P : E →L[𝕜] E) {η_bg u : E}
    (hPbg : P η_bg = η_bg) (hsub : P (u - η_bg) = u - η_bg) : P u = u := by
  calc P u = P ((u - η_bg) + η_bg) := by rw [sub_add_cancel]
    _ = P (u - η_bg) + P η_bg := map_add P _ _
    _ = (u - η_bg) + η_bg := by rw [hsub, hPbg]
    _ = u := sub_add_cancel u η_bg

/-- Helper: if `P η_bg = η_bg`, then
`(η_target - η_bg) - P (η_target - η_bg) = η_target - P η_target`. -/
theorem sub_proj_sub_eq_of_bg (P : E →L[𝕜] E) {η_bg η_target : E} (hPbg : P η_bg = η_bg) :
    (η_target - η_bg) - P (η_target - η_bg) = η_target - P η_target := by
  rw [map_sub, hPbg]
  abel

/-- Helper: `‖P (η_bg - η_bg) - (η_target - η_bg)‖ = ‖η_target - η_bg‖`. -/
theorem norm_proj_zero_sub_eq (P : E →L[𝕜] E) (η_bg η_target : E) :
    ‖P (η_bg - η_bg) - (η_target - η_bg)‖ = ‖η_target - η_bg‖ := by
  rw [sub_self, map_zero, zero_sub, norm_neg]

/-- **Uniform Beyond-Born Projected Galerkin–Neumann DBIM & Two-Sided Bi-Lipschitz Tube Point:**
bundles around `(S, η_bg, K_bg)` with uniform parameters `(κ_path, M_path, r_path)`:
1. Non-resonance `IsUnit (1 - S.G η_bg)`, exact left invertibility `K_bg ∘ DΦ_S(η_bg) = id`,
   and `‖K_bg‖ ≤ 2 * κ_path`;
2. Non-resonance `IsUnit (1 - S.G u)` on the full ball `‖u - η_bg‖ ≤ 4 * r_path`;
3. **Two-sided beyond-Born bi-Lipschitz equivalence** `(M_path, 4 * κ_path)` for all
   `‖u - η_bg‖ ≤ 4 * r_path`, `‖η_target - η_bg‖ ≤ 2 * r_path`;
4. **100% projected finite-dim Galerkin–Neumann DBIM (`galerkinDbimIter`, ZERO `Ring.inverse` in
   updates!)** invariance `P (iter n) = iter n` and geometric contraction for EVERY bounded
   idempotent `P` (`P² = P`, `‖P‖ ≤ 1`, `P η_bg = η_bg`) and EVERY polynomial order `N ≥ 1`! -/
def IsUniformGalerkinDbimTubePoint (S : LippmannSchwingerSystem 𝕜 E U F)
    (κ_path M_path r_path : ℝ) (η_bg : E) (K_bg : F →L[𝕜] E) : Prop :=
  IsUnit (1 - S.G η_bg) ∧
    (∀ x : E, K_bg (distortedBornDeriv S η_bg x) = x) ∧
    ‖K_bg‖ ≤ 2 * κ_path ∧
    (∀ u : E, ‖u - η_bg‖ ≤ 4 * r_path → IsUnit (1 - S.G u)) ∧
    (∀ u η_target : E, ‖u - η_bg‖ ≤ 4 * r_path → ‖η_target - η_bg‖ ≤ 2 * r_path →
      ‖resolventForwardMap S u - resolventForwardMap S η_target‖ ≤ M_path * ‖u - η_target‖ ∧
        ‖u - η_target‖ ≤ 4 * κ_path * ‖resolventForwardMap S u - resolventForwardMap S η_target‖) ∧
    (∀ (P : E →L[𝕜] E), (∀ x : E, P (P x) = P x) → ‖P‖ ≤ 1 →
      ∀ (N : ℕ), 1 ≤ N →
      ∀ (η_target : E) (ε_P δ : ℝ) (ϕ : F),
        P η_bg = η_bg → 0 ≤ ε_P → 0 ≤ δ →
        ‖η_target - η_bg‖ ≤ 2 * r_path →
        ‖η_target - P η_target‖ ≤ ε_P →
        ‖ϕ - resolventForwardMap S η_target‖ ≤ δ →
        2 * (1 + 4 * κ_path * M_path) * ε_P + 8 * κ_path * δ ≤ 2 * r_path →
        (∀ n : ℕ, P (galerkinDbimIter S η_bg K_bg P N ϕ η_bg n) =
            galerkinDbimIter S η_bg K_bg P N ϕ η_bg n) ∧
        (∀ n : ℕ, ‖galerkinDbimIter S η_bg K_bg P N ϕ η_bg n - η_target‖ ≤
            (1 / 2 : ℝ) ^ n * ‖η_target - η_bg‖ +
              2 * (1 + 4 * κ_path * M_path) * ε_P + 8 * κ_path * δ))

/-- **JOINT `(S, η)` BEYOND-BORN GALERKIN DBIM & TWO-SIDED BI-LIPSCHITZ TUBE TRANSFER:**
around ANY non-resonant left-invertible pair `(S_*, η_*)`, constructs explicit joint radii
`(ρ_S, r_t, R_t, M_t)` (`4 * r_t ≤ R_t`) such that for EVERY nearby system `S`
(`systemDist S S_* ≤ ρ_S`) and EVERY nearby background `η_bg` (`‖η_bg - η_*‖ ≤ r_t`), the
perturbed left inverse `K_bg` certifies uniform non-resonance on `R_t`, two-sided bi-Lipschitz
equivalence `(M_t, 4 * κ_*)`, AND projected finite-dim Galerkin–Neumann DBIM (`galerkinDbimIter`)
for EVERY bounded idempotent projection `P` and EVERY Neumann order `N ≥ 1`! -/
theorem exists_joint_beyondBorn_galerkin_tube_transfer [CompleteSpace E] [CompleteSpace U]
    (S_star : LippmannSchwingerSystem 𝕜 E U F) (η_star : E)
    (hunit : IsUnit (1 - S_star.G η_star))
    (K_star : F →L[𝕜] E) (hleft : ∀ x : E, K_star (distortedBornDeriv S_star η_star x) = x)
    {κ_star : ℝ} (hK_le : ‖K_star‖ ≤ κ_star) :
    ∃ (ρ_S r_t R_t M_t : ℝ), 0 < ρ_S ∧ 0 < r_t ∧ 0 < R_t ∧ 0 ≤ M_t ∧ 4 * r_t ≤ R_t ∧
      ∀ (S : LippmannSchwingerSystem 𝕜 E U F) (η_bg : E),
        systemDist S S_star ≤ ρ_S → ‖η_bg - η_star‖ ≤ r_t →
        let K_bg := clmLeftInvPerturb K_star
          (distortedBornDeriv S_star η_star) (distortedBornDeriv S η_bg)
        IsUnit (1 - S.G η_bg) ∧
          (∀ x : E, K_bg (distortedBornDeriv S η_bg x) = x) ∧
          ‖K_bg‖ ≤ 2 * κ_star ∧
          (∀ u : E, ‖u - η_bg‖ ≤ R_t → IsUnit (1 - S.G u)) ∧
          (∀ u η_target : E, ‖u - η_bg‖ ≤ R_t → ‖η_target - η_bg‖ ≤ R_t / 2 →
            ‖resolventForwardMap S u - resolventForwardMap S η_target‖ ≤ M_t * ‖u - η_target‖ ∧
              ‖u - η_target‖ ≤
                4 * κ_star * ‖resolventForwardMap S u - resolventForwardMap S η_target‖) ∧
          (∀ (P : E →L[𝕜] E), (∀ x : E, P (P x) = P x) → ‖P‖ ≤ 1 →
            ∀ (N : ℕ), 1 ≤ N →
            ∀ (η_target : E) (ε_P δ : ℝ) (ϕ : F),
              P η_bg = η_bg → 0 ≤ ε_P → 0 ≤ δ →
              ‖η_target - η_bg‖ ≤ R_t / 2 →
              ‖η_target - P η_target‖ ≤ ε_P →
              ‖ϕ - resolventForwardMap S η_target‖ ≤ δ →
              2 * (1 + 4 * κ_star * M_t) * ε_P + 8 * κ_star * δ ≤ R_t / 2 →
              (∀ n : ℕ, P (galerkinDbimIter S η_bg K_bg P N ϕ η_bg n) =
                  galerkinDbimIter S η_bg K_bg P N ϕ η_bg n) ∧
              (∀ n : ℕ, ‖galerkinDbimIter S η_bg K_bg P N ϕ η_bg n - η_target‖ ≤
                  (1 / 2 : ℝ) ^ n * ‖η_target - η_bg‖ +
                    2 * (1 + 4 * κ_star * M_t) * ε_P + 8 * κ_star * δ)) := by
  have hκ_nn : 0 ≤ κ_star := (norm_nonneg K_star).trans hK_le
  set R0 : ℝ := ‖lsResolvent S_star η_star‖
  set G0 : ℝ := ‖S_star.G‖
  set M0 : ℝ := ‖S_star.M‖
  set U0 : ℝ := ‖S_star.u₀‖
  set E0 : ℝ := ‖η_star‖
  set G_bnd : ℝ := 2 * R0 * (G0 + 1)
  set U_bnd : ℝ := 2 * R0 * (U0 + 1)
  set M_bnd : ℝ := (M0 + 1) + (M0 + 1) * (E0 + 1) * G_bnd
  have hR0_nn : 0 ≤ R0 := norm_nonneg (lsResolvent S_star η_star)
  have hG0_nn : 0 ≤ G0 := norm_nonneg S_star.G
  have hM0_nn : 0 ≤ M0 := norm_nonneg S_star.M
  have hU0_nn : 0 ≤ U0 := norm_nonneg S_star.u₀
  have hE0_nn : 0 ≤ E0 := norm_nonneg η_star
  have hG_nn : 0 ≤ G_bnd := by dsimp only [G_bnd, R0, G0]; positivity
  have hU_nn : 0 ≤ U_bnd := by dsimp only [U_bnd, R0, U0]; positivity
  have hM_nn : 0 ≤ M_bnd := by dsimp only [M_bnd, M0, E0]; positivity
  set R_t : ℝ := explicitUniformGalerkinRadius (2 * κ_star) M_bnd G_bnd U_bnd
  set M_t : ℝ := 4 * M_bnd * U_bnd
  have hRt_pos : 0 < R_t :=
    explicitUniformGalerkinRadius_pos (by linarith only [hκ_nn]) hM_nn hG_nn hU_nn
  have hMt_nn : 0 ≤ M_t := by dsimp only [M_t]; positivity
  set C_g : ℝ := (E0 + 1) + G0
  set C_u : ℝ := 2 * R0 + 2 * R0 ^ 2 * C_g * U0
  set C_D : ℝ := U_bnd + M0 * C_u + (E0 + 1) * G_bnd * U_bnd + M0 * G_bnd * U_bnd +
    M0 * E0 * (2 * R0 ^ 2 * C_g) * (G0 + 1) * U_bnd +
    M0 * E0 * R0 * U_bnd + M0 * E0 * R0 * G0 * C_u
  have hCg_nn : 0 ≤ C_g := by dsimp only [C_g, E0, G0]; positivity
  have hCu_nn : 0 ≤ C_u := by dsimp only [C_u, R0, U0]; positivity
  have hCD_nn : 0 ≤ C_D := by dsimp only [C_D, M0, E0, R0, G0]; positivity
  set ρ_0 : ℝ := min (min 1 (R_t / 4))
    (min ((2 * (R0 * C_g + 1))⁻¹) ((2 * (κ_star * C_D + 1))⁻¹))
  have hρ0_pos : 0 < ρ_0 := by
    dsimp only [ρ_0]
    refine lt_min (lt_min zero_lt_one (by linarith only [hRt_pos])) (lt_min ?_ ?_)
    · exact inv_pos.mpr (by positivity)
    · exact inv_pos.mpr (by positivity)
  have hρ0_le1 : ρ_0 ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ0_leQ : ρ_0 ≤ R_t / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ0_leR : ρ_0 ≤ (2 * (R0 * C_g + 1))⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have hρ0_leK : ρ_0 ≤ (2 * (κ_star * C_D + 1))⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ_0, ρ_0, R_t, M_t, hρ0_pos, hρ0_pos, hRt_pos, hMt_nn, by linarith only [hρ0_leQ],
    fun S η_bg hS hbg => ?_⟩
  have hηbg_le : ‖η_bg‖ ≤ E0 + 1 := by
    have h1 : ‖η_bg‖ ≤ ‖η_star‖ + ‖η_bg - η_star‖ := by
      have heq : η_bg = η_star + (η_bg - η_star) := by abel
      conv_lhs => rw [heq]
      exact norm_add_le η_star (η_bg - η_star)
    linarith only [h1, hbg, hρ0_le1]
  have hSG_le : ‖S.G‖ ≤ G0 + 1 := by
    have h1 : ‖S.G‖ ≤ ‖S_star.G‖ + ‖S.G - S_star.G‖ := by
      have heq : S.G = S_star.G + (S.G - S_star.G) := by abel
      conv_lhs => rw [heq]
      exact norm_add_le S_star.G (S.G - S_star.G)
    have h2 : ‖S.G - S_star.G‖ ≤ ρ_0 := (norm_G_sub_le_systemDist S S_star).trans hS
    linarith only [h1, h2, hρ0_le1]
  have hSM_le : ‖S.M‖ ≤ M0 + 1 := by
    have h1 : ‖S.M‖ ≤ ‖S_star.M‖ + ‖S.M - S_star.M‖ := by
      have heq : S.M = S_star.M + (S.M - S_star.M) := by abel
      conv_lhs => rw [heq]
      exact norm_add_le S_star.M (S.M - S_star.M)
    have h2 : ‖S.M - S_star.M‖ ≤ ρ_0 := (norm_M_sub_le_systemDist S S_star).trans hS
    linarith only [h1, h2, hρ0_le1]
  have hSu0_le : ‖S.u₀‖ ≤ U0 + 1 := by
    have h1 : ‖S.u₀‖ ≤ ‖S_star.u₀‖ + ‖S.u₀ - S_star.u₀‖ := by
      have heq : S.u₀ = S_star.u₀ + (S.u₀ - S_star.u₀) := by abel
      conv_lhs => rw [heq]
      exact norm_add_le S_star.u₀ (S.u₀ - S_star.u₀)
    have h2 : ‖S.u₀ - S_star.u₀‖ ≤ ρ_0 := (norm_u0_sub_le_systemDist S S_star).trans hS
    linarith only [h1, h2, hρ0_le1]
  have hΔG_le : ‖S.G η_bg - S_star.G η_star‖ ≤ C_g * ρ_0 := by
    have h1 := norm_G_apply_sub_le S S_star η_bg η_star
    have h2 : systemDist S S_star * ‖η_bg‖ ≤ ρ_0 * (E0 + 1) :=
      mul_le_mul hS hηbg_le (norm_nonneg η_bg) hρ0_pos.le
    have h3 : ‖S_star.G‖ * ‖η_bg - η_star‖ ≤ G0 * ρ_0 :=
      mul_le_mul_of_nonneg_left hbg hG0_nn
    have heq : C_g * ρ_0 = ρ_0 * (E0 + 1) + G0 * ρ_0 := by dsimp only [C_g]; ring
    linarith only [h1, h2, h3, heq]
  have hsmall : ‖lsResolvent S_star η_star‖ * ‖S.G η_bg - S_star.G η_star‖ ≤ 1 / 2 := by
    have hden_pos : 0 < R0 * C_g + 1 := by
      have : 0 ≤ R0 * C_g := mul_nonneg hR0_nn hCg_nn
      linarith only [this]
    have hmul : R0 * C_g * ρ_0 ≤ 1 / 2 := by
      calc R0 * C_g * ρ_0
          ≤ (R0 * C_g + 1) * (2 * (R0 * C_g + 1))⁻¹ :=
            mul_le_mul (le_add_of_nonneg_right zero_le_one) hρ0_leR hρ0_pos.le hden_pos.le
        _ = 1 / 2 := by field_simp [hden_pos.ne']
    calc ‖lsResolvent S_star η_star‖ * ‖S.G η_bg - S_star.G η_star‖
        ≤ R0 * (C_g * ρ_0) := mul_le_mul_of_nonneg_left hΔG_le hR0_nn
      _ = R0 * C_g * ρ_0 := by ring
      _ ≤ 1 / 2 := hmul
  obtain ⟨hunit_bg, hRbg_norm, _, hRdiff_norm⟩ :=
    joint_resolvent_stability S S_star hunit η_bg hsmall
  have hRdiff_le : ‖lsResolvent S η_bg - lsResolvent S_star η_star‖ ≤
      2 * R0 ^ 2 * C_g * ρ_0 := by
    calc ‖lsResolvent S η_bg - lsResolvent S_star η_star‖
        ≤ 2 * R0 ^ 2 * ‖S.G η_bg - S_star.G η_star‖ := hRdiff_norm
      _ ≤ 2 * R0 ^ 2 * (C_g * ρ_0) :=
          mul_le_mul_of_nonneg_left hΔG_le (mul_nonneg zero_le_two (sq_nonneg R0))
      _ = 2 * R0 ^ 2 * C_g * ρ_0 := by ring
  have hUbg_le : ‖resolventTotalField S η_bg‖ ≤ U_bnd := by
    unfold resolventTotalField
    calc ‖lsResolvent S η_bg S.u₀‖
        ≤ ‖lsResolvent S η_bg‖ * ‖S.u₀‖ := (lsResolvent S η_bg).le_opNorm S.u₀
      _ ≤ (2 * R0) * (U0 + 1) :=
          mul_le_mul hRbg_norm hSu0_le (norm_nonneg S.u₀) (mul_nonneg zero_le_two hR0_nn)
      _ = U_bnd := rfl
  have hUdiff_le : ‖resolventTotalField S η_bg - resolventTotalField S_star η_star‖ ≤
      C_u * ρ_0 := by
    have h1 := norm_resolventTotalField_sub_le S S_star hunit η_bg hsmall
    have h2 : 2 * R0 * systemDist S S_star ≤ 2 * R0 * ρ_0 :=
      mul_le_mul_of_nonneg_left hS (mul_nonneg zero_le_two hR0_nn)
    have h3 : 2 * R0 ^ 2 * ‖S.G η_bg - S_star.G η_star‖ * U0 ≤
        2 * R0 ^ 2 * (C_g * ρ_0) * U0 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hΔG_le (mul_nonneg zero_le_two (sq_nonneg R0))) hU0_nn
    have heq : C_u * ρ_0 = 2 * R0 * ρ_0 + 2 * R0 ^ 2 * (C_g * ρ_0) * U0 := by
      dsimp only [C_u]; ring
    linarith only [h1, h2, h3, heq]
  have hGbg_le : ‖(distortedBornSystem S η_bg).G‖ ≤ G_bnd := by
    refine ContinuousLinearMap.opNorm_le_bound _ hG_nn fun x => ?_
    calc ‖(distortedBornSystem S η_bg).G x‖
        = ‖(lsResolvent S η_bg).comp (S.G x)‖ := rfl
      _ ≤ ‖lsResolvent S η_bg‖ * ‖S.G x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (2 * R0) * ((G0 + 1) * ‖x‖) :=
          mul_le_mul hRbg_norm
            ((S.G.le_opNorm x).trans (mul_le_mul_of_nonneg_right hSG_le (norm_nonneg x)))
            (norm_nonneg (S.G x)) (mul_nonneg zero_le_two hR0_nn)
      _ = G_bnd * ‖x‖ := by dsimp only [G_bnd]; ring
  have hMbg_le : ‖(distortedBornSystem S η_bg).M‖ ≤ M_bnd := by
    refine ContinuousLinearMap.opNorm_le_bound _ hM_nn fun x => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM_nn (norm_nonneg x)) fun u => ?_
    change ‖S.M x u + S.M η_bg ((distortedBornSystem S η_bg).G x u)‖ ≤ M_bnd * ‖x‖ * ‖u‖
    have h1 : ‖S.M x u‖ ≤ (M0 + 1) * ‖x‖ * ‖u‖ :=
      ((S.M x).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right
          ((S.M.le_opNorm x).trans (mul_le_mul_of_nonneg_right hSM_le (norm_nonneg x)))
          (norm_nonneg u))
    have h2 : ‖S.M η_bg ((distortedBornSystem S η_bg).G x u)‖ ≤
        (M0 + 1) * (E0 + 1) * G_bnd * ‖x‖ * ‖u‖ := by
      have ha : ‖S.M η_bg‖ ≤ (M0 + 1) * (E0 + 1) :=
        (S.M.le_opNorm η_bg).trans
          (mul_le_mul hSM_le hηbg_le (norm_nonneg η_bg) (by linarith only [hM0_nn]))
      have hb : ‖(distortedBornSystem S η_bg).G x u‖ ≤ G_bnd * ‖x‖ * ‖u‖ :=
        (((distortedBornSystem S η_bg).G x).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right
            (((distortedBornSystem S η_bg).G.le_opNorm x).trans
              (mul_le_mul_of_nonneg_right hGbg_le (norm_nonneg x))) (norm_nonneg u))
      calc ‖S.M η_bg ((distortedBornSystem S η_bg).G x u)‖
          ≤ ‖S.M η_bg‖ * ‖(distortedBornSystem S η_bg).G x u‖ := (S.M η_bg).le_opNorm _
        _ ≤ ((M0 + 1) * (E0 + 1)) * (G_bnd * ‖x‖ * ‖u‖) :=
            mul_le_mul ha hb (norm_nonneg _)
              (mul_nonneg (by linarith only [hM0_nn]) (by linarith only [hE0_nn]))
        _ = (M0 + 1) * (E0 + 1) * G_bnd * ‖x‖ * ‖u‖ := by ring
    have htri := norm_add_le (S.M x u) (S.M η_bg ((distortedBornSystem S η_bg).G x u))
    have heq : M_bnd * ‖x‖ * ‖u‖ =
        (M0 + 1) * ‖x‖ * ‖u‖ + (M0 + 1) * (E0 + 1) * G_bnd * ‖x‖ * ‖u‖ := by
      dsimp only [M_bnd]; ring
    linarith only [htri, h1, h2, heq]
  have hDdiff_le : ‖distortedBornDeriv S η_bg - distortedBornDeriv S_star η_star‖ ≤ C_D * ρ_0 := by
    have hmain := norm_distortedBornDeriv_sub_le S S_star η_bg η_star
    dsimp only at hmain
    have hMsub : ‖S.M - S_star.M‖ ≤ ρ_0 := (norm_M_sub_le_systemDist S S_star).trans hS
    have hGsub : ‖S.G - S_star.G‖ ≤ ρ_0 := (norm_G_sub_le_systemDist S S_star).trans hS
    have hR_SG : ‖lsResolvent S η_bg‖ * ‖S.G‖ ≤ G_bnd := by
      calc ‖lsResolvent S η_bg‖ * ‖S.G‖ ≤ (2 * R0) * (G0 + 1) :=
            mul_le_mul hRbg_norm hSG_le (norm_nonneg S.G) (mul_nonneg zero_le_two hR0_nn)
        _ = G_bnd := rfl
    have hR_SG_nn : 0 ≤ ‖lsResolvent S η_bg‖ * ‖S.G‖ :=
      mul_nonneg (norm_nonneg (lsResolvent S η_bg)) (norm_nonneg S.G)
    have ht1 : ‖S.M - S_star.M‖ * ‖resolventTotalField S η_bg‖ ≤ U_bnd * ρ_0 := by
      calc ‖S.M - S_star.M‖ * ‖resolventTotalField S η_bg‖
          ≤ ρ_0 * U_bnd := mul_le_mul hMsub hUbg_le (norm_nonneg _) hρ0_pos.le
        _ = U_bnd * ρ_0 := by ring
    have ht2 : M0 * ‖resolventTotalField S η_bg - resolventTotalField S_star η_star‖ ≤
        M0 * C_u * ρ_0 := by
      calc M0 * ‖resolventTotalField S η_bg - resolventTotalField S_star η_star‖
          ≤ M0 * (C_u * ρ_0) := mul_le_mul_of_nonneg_left hUdiff_le hM0_nn
        _ = M0 * C_u * ρ_0 := by ring
    have ht3 : ‖S.M - S_star.M‖ * ‖η_bg‖ * ‖lsResolvent S η_bg‖ * ‖S.G‖ *
        ‖resolventTotalField S η_bg‖ ≤ (E0 + 1) * G_bnd * U_bnd * ρ_0 := by
      have ha : ‖S.M - S_star.M‖ * ‖η_bg‖ ≤ ρ_0 * (E0 + 1) :=
        mul_le_mul hMsub hηbg_le (norm_nonneg η_bg) hρ0_pos.le
      have hab : (‖S.M - S_star.M‖ * ‖η_bg‖) * (‖lsResolvent S η_bg‖ * ‖S.G‖) ≤
          (ρ_0 * (E0 + 1)) * G_bnd :=
        mul_le_mul ha hR_SG hR_SG_nn (mul_nonneg hρ0_pos.le (by linarith only [hE0_nn]))
      have habc := mul_le_mul hab hUbg_le (norm_nonneg (resolventTotalField S η_bg))
        (mul_nonneg (mul_nonneg hρ0_pos.le (by linarith only [hE0_nn])) hG_nn)
      calc ‖S.M - S_star.M‖ * ‖η_bg‖ * ‖lsResolvent S η_bg‖ * ‖S.G‖ *
            ‖resolventTotalField S η_bg‖
          = (‖S.M - S_star.M‖ * ‖η_bg‖) * (‖lsResolvent S η_bg‖ * ‖S.G‖) *
              ‖resolventTotalField S η_bg‖ := by ring
        _ ≤ (ρ_0 * (E0 + 1)) * G_bnd * U_bnd := habc
        _ = (E0 + 1) * G_bnd * U_bnd * ρ_0 := by ring
    have ht4 : M0 * ‖η_bg - η_star‖ * ‖lsResolvent S η_bg‖ * ‖S.G‖ *
        ‖resolventTotalField S η_bg‖ ≤ M0 * G_bnd * U_bnd * ρ_0 := by
      have ha : M0 * ‖η_bg - η_star‖ ≤ M0 * ρ_0 := mul_le_mul_of_nonneg_left hbg hM0_nn
      have hab : (M0 * ‖η_bg - η_star‖) * (‖lsResolvent S η_bg‖ * ‖S.G‖) ≤
          (M0 * ρ_0) * G_bnd :=
        mul_le_mul ha hR_SG hR_SG_nn (mul_nonneg hM0_nn hρ0_pos.le)
      have habc := mul_le_mul hab hUbg_le (norm_nonneg (resolventTotalField S η_bg))
        (mul_nonneg (mul_nonneg hM0_nn hρ0_pos.le) hG_nn)
      calc M0 * ‖η_bg - η_star‖ * ‖lsResolvent S η_bg‖ * ‖S.G‖ *
            ‖resolventTotalField S η_bg‖
          = (M0 * ‖η_bg - η_star‖) * (‖lsResolvent S η_bg‖ * ‖S.G‖) *
              ‖resolventTotalField S η_bg‖ := by ring
        _ ≤ (M0 * ρ_0) * G_bnd * U_bnd := habc
        _ = M0 * G_bnd * U_bnd * ρ_0 := by ring
    have ht5 : M0 * E0 * ‖lsResolvent S η_bg - lsResolvent S_star η_star‖ * ‖S.G‖ *
        ‖resolventTotalField S η_bg‖ ≤
        M0 * E0 * (2 * R0 ^ 2 * C_g) * (G0 + 1) * U_bnd * ρ_0 := by
      have hME_nn : 0 ≤ M0 * E0 := mul_nonneg hM0_nn hE0_nn
      have h1 : M0 * E0 * ‖lsResolvent S η_bg - lsResolvent S_star η_star‖ ≤
          M0 * E0 * (2 * R0 ^ 2 * C_g * ρ_0) :=
        mul_le_mul_of_nonneg_left hRdiff_le hME_nn
      have h1_nn : 0 ≤ M0 * E0 * (2 * R0 ^ 2 * C_g * ρ_0) :=
        mul_nonneg hME_nn (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg R0)) hCg_nn)
          hρ0_pos.le)
      have h2 := mul_le_mul h1 hSG_le (norm_nonneg S.G) h1_nn
      have h3 := mul_le_mul h2 hUbg_le (norm_nonneg (resolventTotalField S η_bg))
        (mul_nonneg h1_nn (by linarith only [hG0_nn]))
      calc M0 * E0 * ‖lsResolvent S η_bg - lsResolvent S_star η_star‖ * ‖S.G‖ *
            ‖resolventTotalField S η_bg‖
          ≤ M0 * E0 * (2 * R0 ^ 2 * C_g * ρ_0) * (G0 + 1) * U_bnd := h3
        _ = M0 * E0 * (2 * R0 ^ 2 * C_g) * (G0 + 1) * U_bnd * ρ_0 := by ring
    have ht6 : M0 * E0 * R0 * ‖S.G - S_star.G‖ * ‖resolventTotalField S η_bg‖ ≤
        M0 * E0 * R0 * U_bnd * ρ_0 := by
      have hMER_nn : 0 ≤ M0 * E0 * R0 := mul_nonneg (mul_nonneg hM0_nn hE0_nn) hR0_nn
      have h1 : M0 * E0 * R0 * ‖S.G - S_star.G‖ ≤ M0 * E0 * R0 * ρ_0 :=
        mul_le_mul_of_nonneg_left hGsub hMER_nn
      have h2 := mul_le_mul h1 hUbg_le (norm_nonneg (resolventTotalField S η_bg))
        (mul_nonneg hMER_nn hρ0_pos.le)
      calc M0 * E0 * R0 * ‖S.G - S_star.G‖ * ‖resolventTotalField S η_bg‖
          ≤ M0 * E0 * R0 * ρ_0 * U_bnd := h2
        _ = M0 * E0 * R0 * U_bnd * ρ_0 := by ring
    have ht7 : M0 * E0 * R0 * G0 *
        ‖resolventTotalField S η_bg - resolventTotalField S_star η_star‖ ≤
        M0 * E0 * R0 * G0 * C_u * ρ_0 := by
      have hMERG_nn : 0 ≤ M0 * E0 * R0 * G0 :=
        mul_nonneg (mul_nonneg (mul_nonneg hM0_nn hE0_nn) hR0_nn) hG0_nn
      calc M0 * E0 * R0 * G0 *
            ‖resolventTotalField S η_bg - resolventTotalField S_star η_star‖
          ≤ M0 * E0 * R0 * G0 * (C_u * ρ_0) := mul_le_mul_of_nonneg_left hUdiff_le hMERG_nn
        _ = M0 * E0 * R0 * G0 * C_u * ρ_0 := by ring
    have heq : C_D * ρ_0 = U_bnd * ρ_0 + M0 * C_u * ρ_0 + (E0 + 1) * G_bnd * U_bnd * ρ_0 +
        M0 * G_bnd * U_bnd * ρ_0 + M0 * E0 * (2 * R0 ^ 2 * C_g) * (G0 + 1) * U_bnd * ρ_0 +
        M0 * E0 * R0 * U_bnd * ρ_0 + M0 * E0 * R0 * G0 * C_u * ρ_0 := by
      dsimp only [C_D]; ring
    linarith only [hmain, ht1, ht2, ht3, ht4, ht5, ht6, ht7, heq]
  have hpert_le : ‖K_star‖ * ‖distortedBornDeriv S η_bg - distortedBornDeriv S_star η_star‖ ≤
      1 / 2 := by
    have hκCD_nn : 0 ≤ κ_star * C_D := mul_nonneg hκ_nn hCD_nn
    have hden_pos : 0 < κ_star * C_D + 1 := by linarith only [hκCD_nn]
    calc ‖K_star‖ * ‖distortedBornDeriv S η_bg - distortedBornDeriv S_star η_star‖
        ≤ κ_star * (C_D * ρ_0) := mul_le_mul hK_le hDdiff_le (norm_nonneg _) hκ_nn
      _ = (κ_star * C_D) * ρ_0 := by ring
      _ ≤ (κ_star * C_D + 1) * (2 * (κ_star * C_D + 1))⁻¹ :=
          mul_le_mul (le_add_of_nonneg_right zero_le_one) hρ0_leK hρ0_pos.le hden_pos.le
      _ = 1 / 2 := by field_simp [hden_pos.ne']
  have hpert_lt1 : ‖K_star‖ * ‖distortedBornDeriv S η_bg - distortedBornDeriv S_star η_star‖ < 1 :=
    by linarith only [hpert_le]
  let K_bg := clmLeftInvPerturb K_star
    (distortedBornDeriv S_star η_star) (distortedBornDeriv S η_bg)
  have hKbg_left : ∀ x : E, K_bg (distortedBornDeriv S η_bg x) = x := fun x =>
    clmLeftInvPerturb_apply K_star (distortedBornDeriv S_star η_star)
      (distortedBornDeriv S η_bg) hleft hpert_lt1 x
  have hKbg_norm : ‖K_bg‖ ≤ 2 * κ_star := by
    have h1 := norm_clmLeftInvPerturb_le K_star
      (distortedBornDeriv S_star η_star) (distortedBornDeriv S η_bg) hpert_lt1
    have h12 : (1 / 2 : ℝ) ≤
        1 - ‖K_star‖ * ‖distortedBornDeriv S η_bg - distortedBornDeriv S_star η_star‖ := by
      linarith only [hpert_le]
    have h2 : ‖K_star‖ /
        (1 - ‖K_star‖ * ‖distortedBornDeriv S η_bg - distortedBornDeriv S_star η_star‖) ≤
        2 * ‖K_star‖ := by
      rw [div_le_iff₀ (by linarith only [h12])]
      nlinarith only [h12, norm_nonneg K_star]
    linarith only [h1, h2, hK_le]
  obtain ⟨_, hnonres, hbiLip, hgal⟩ :=
    beyondBorn_galerkinDbim_and_biLipschitz_of_bounds S η_bg hunit_bg K_bg hKbg_left
      hKbg_norm hMbg_le hGbg_le hUbg_le
  refine ⟨hunit_bg, hKbg_left, hKbg_norm, hnonres, ?_, ?_⟩
  · intro u η_target hu hη
    obtain ⟨hup, hlo⟩ := hbiLip u η_target hu hη
    refine ⟨hup, ?_⟩
    linarith only [hlo]
  · intro P hP_idem hP_norm N hN η_target ε_P δ ϕ hPbg hεP hδ hη_le hproj hnoise hfl
    have hinit : ‖P (η_bg - η_bg) - (η_target - η_bg)‖ ≤ ‖η_target - η_bg‖ := by
      rw [norm_proj_zero_sub_eq]
    have hproj_sub : ‖(η_target - η_bg) - P (η_target - η_bg)‖ ≤ ε_P := by
      rwa [sub_proj_sub_eq_of_bg P hPbg]
    have hfl' : 2 * (1 + 2 * (2 * κ_star) * M_t) * ε_P + 4 * (2 * κ_star) * δ ≤ R_t / 2 := by
      linarith only [hfl]
    obtain ⟨hinv_sub, hrate, _⟩ := hgal P hP_idem hP_norm N hN η_target η_bg
      ‖η_target - η_bg‖ ε_P δ ϕ hεP hδ hη_le hinit hη_le hproj_sub hnoise hfl'
    refine ⟨fun n => proj_eq_self_of_sub_and_bg P hPbg (hinv_sub n), fun n => ?_⟩
    have hr := hrate n
    linarith only [hr]

/-- Monotonicity of `IsUniformGalerkinDbimTubePoint` in `(κ, M, -r)`. -/
theorem IsUniformGalerkinDbimTubePoint.mono {S : LippmannSchwingerSystem 𝕜 E U F}
    {κ₁ κ₂ M₁ M₂ r₁ r₂ : ℝ} {η_bg : E} {K_bg : F →L[𝕜] E}
    (h : IsUniformGalerkinDbimTubePoint S κ₁ M₁ r₁ η_bg K_bg)
    (hκ₁ : 0 ≤ κ₁) (hM₁ : 0 ≤ M₁)
    (hκ : κ₁ ≤ κ₂) (hM : M₁ ≤ M₂) (hr : r₂ ≤ r₁) :
    IsUniformGalerkinDbimTubePoint S κ₂ M₂ r₂ η_bg K_bg := by
  obtain ⟨hunit, hleft, hK, hnonres, hbiLip, hgal⟩ := h
  have h4r : 4 * r₂ ≤ 4 * r₁ := by linarith only [hr]
  have h2r : 2 * r₂ ≤ 2 * r₁ := by linarith only [hr]
  have hκ₂ : 0 ≤ κ₂ := hκ₁.trans hκ
  have hκM : κ₁ * M₁ ≤ κ₂ * M₂ := mul_le_mul hκ hM hM₁ hκ₂
  refine ⟨hunit, hleft, by linarith only [hK, hκ],
    fun u hu => hnonres u (hu.trans h4r), ?_, ?_⟩
  · intro u η_target hu hη
    obtain ⟨hup, hlo⟩ := hbiLip u η_target (hu.trans h4r) (hη.trans h2r)
    refine ⟨hup.trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _)),
      hlo.trans (mul_le_mul_of_nonneg_right (by linarith only [hκ]) (norm_nonneg _))⟩
  · intro P hP_idem hP_norm N hN η_target ε_P δ ϕ hPbg hεP hδ hη_le hproj hnoise hfl
    have hfl_mono : 2 * (1 + 4 * κ₁ * M₁) * ε_P + 8 * κ₁ * δ ≤
        2 * (1 + 4 * κ₂ * M₂) * ε_P + 8 * κ₂ * δ := by
      have h1 : 2 * (1 + 4 * κ₁ * M₁) * ε_P ≤ 2 * (1 + 4 * κ₂ * M₂) * ε_P :=
        mul_le_mul_of_nonneg_right (by linarith only [hκM]) hεP
      have h2 : 8 * κ₁ * δ ≤ 8 * κ₂ * δ :=
        mul_le_mul_of_nonneg_right (by linarith only [hκ]) hδ
      linarith only [h1, h2]
    obtain ⟨hinv, hrate⟩ := hgal P hP_idem hP_norm N hN η_target ε_P δ ϕ hPbg hεP hδ
      (hη_le.trans h2r) hproj hnoise ((hfl_mono.trans hfl).trans h2r)
    refine ⟨hinv, fun n => ?_⟩
    have hrn := hrate n
    linarith only [hrn, hfl_mono]

private structure LocalGalerkinTube (𝕜 E U F : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup U] [NormedSpace 𝕜 U]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (S_path : ℝ → LippmannSchwingerSystem 𝕜 E U F) (γ : ℝ → E) (t : Set.Icc (0 : ℝ) 1) where
  κ_t : ℝ
  ρ_t : ℝ
  r_t : ℝ
  M_t : ℝ
  δ_t : ℝ
  K_t : F →L[𝕜] E
  hκ_pos : 0 < κ_t
  hρ_pos : 0 < ρ_t
  hr_pos : 0 < r_t
  hM_nn : 0 ≤ M_t
  hδ_pos : 0 < δ_t
  hclose : ∀ s ∈ Set.Icc (0 : ℝ) 1, |s - t.1| < δ_t →
    systemDist (S_path s) (S_path t.1) ≤ ρ_t ∧ ‖γ s - γ t.1‖ ≤ r_t / 2
  htube : ∀ (S : LippmannSchwingerSystem 𝕜 E U F) (η_bg : E),
    systemDist S (S_path t.1) ≤ ρ_t → ‖η_bg - γ t.1‖ ≤ r_t →
    IsUniformGalerkinDbimTubePoint S κ_t M_t r_t η_bg
      (clmLeftInvPerturb K_t (distortedBornDeriv (S_path t.1) (γ t.1))
        (distortedBornDeriv S η_bg))

/-- **HEINE–BOREL COMPACT PARAMETER-VARYING MULTI-FREQUENCY GALERKIN DBIM TUBE THEOREM:**
for ANY continuous scattering-system sweep `S_path : [0, 1] → LippmannSchwingerSystem` and ANY
continuous contrast path `γ : [0, 1] → E` that is pointwise non-resonant and distorted-Born
left-invertible (`ZERO` Born smallness!), constructs uniform `(κ_path, M_path, r_path, M, K_param)`
certifying `IsUniformGalerkinDbimTubePoint (S_path t) κ_path M_path r_path η_bg (K_param t η_bg)`
at EVERY `t ∈ [0, 1]` and EVERY `‖η_bg - γ t‖ ≤ r_path`! -/
theorem exists_compact_multiFreq_galerkin_tube [CompleteSpace E] [CompleteSpace U]
    (S_path : ℝ → LippmannSchwingerSystem 𝕜 E U F) (γ : ℝ → E)
    (hS_cont : ContinuousOnSystem S_path (Set.Icc (0 : ℝ) 1))
    (hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1))
    (hgood : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsUnit (1 - (S_path t).G (γ t)) ∧
        ∃ K_t : F →L[𝕜] E, ∀ x : E, K_t (distortedBornDeriv (S_path t) (γ t) x) = x) :
    ∃ (κ_path M_path r_path : ℝ) (M : ℕ) (K_param : ℝ → E → (F →L[𝕜] E)),
      0 < κ_path ∧ 0 ≤ M_path ∧ 0 < r_path ∧ 1 ≤ M ∧
      (∀ j : ℕ, j < M →
        ‖γ (((j + 1 : ℕ) : ℝ) / (M : ℝ)) - γ ((j : ℝ) / (M : ℝ))‖ ≤ r_path / 2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ η_bg : E, ‖η_bg - γ t‖ ≤ r_path →
        IsUniformGalerkinDbimTubePoint (S_path t) κ_path M_path r_path η_bg (K_param t η_bg)) := by
  classical
  have hloc : ∀ t : Set.Icc (0 : ℝ) 1, Nonempty (LocalGalerkinTube 𝕜 E U F S_path γ t) := by
    intro t
    obtain ⟨hunit_t, K_t, hleft_t⟩ := hgood t.1 t.2
    let κ_t : ℝ := ‖K_t‖ + 1
    have hκ_pos : 0 < κ_t := by dsimp only [κ_t]; positivity
    have hK_le : ‖K_t‖ ≤ κ_t := by dsimp only [κ_t]; linarith
    obtain ⟨ρ_t, r_t, R_t, M_t, hρ_pos, hr_pos, _, hMt_nn, h4r, htr⟩ :=
      exists_joint_beyondBorn_galerkin_tube_transfer (S_path t.1) (γ t.1) hunit_t K_t hleft_t hK_le
    obtain ⟨δ_S, hδS_pos, hδS⟩ := continuousOnSystem_exists_delta hS_cont t.2 hρ_pos
    obtain ⟨δ_γ, hδγ_pos, hδγ⟩ :=
      Metric.continuousWithinAt_iff.mp (hγ_cont t.1 t.2) (r_t / 2) (half_pos hr_pos)
    refine ⟨⟨κ_t, ρ_t, r_t, M_t, min δ_S δ_γ, K_t, hκ_pos, hρ_pos, hr_pos, hMt_nn,
      lt_min hδS_pos hδγ_pos, ?_, ?_⟩⟩
    · intro s hs hst
      refine ⟨hδS s hs (hst.trans_le (min_le_left _ _)), ?_⟩
      have hdist : dist s t.1 < δ_γ := by
        rw [Real.dist_eq]; exact hst.trans_le (min_le_right _ _)
      have hres := (hδγ hs hdist).le
      rwa [dist_eq_norm] at hres
    · intro S η_bg hS hbg
      obtain ⟨hu, hl, hn, hnr, hbi, hgal⟩ := htr S η_bg hS hbg
      have h2r : 2 * r_t ≤ R_t / 2 := by linarith only [h4r]
      exact ⟨hu, hl, hn,
        fun u h => hnr u (h.trans h4r),
        fun u η_target h1 h2 => hbi u η_target (h1.trans h4r) (h2.trans h2r),
        fun P hPi hPn N hN η_target ε_P δ ϕ hPbg hεP hδ hη hpr hno hfl =>
          hgal P hPi hPn N hN η_target ε_P δ ϕ hPbg hεP hδ (hη.trans h2r) hpr hno (hfl.trans h2r)⟩
  let loc : ∀ t : Set.Icc (0 : ℝ) 1, LocalGalerkinTube 𝕜 E U F S_path γ t :=
    fun t => Classical.choice (hloc t)
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ t : Set.Icc (0 : ℝ) 1, Metric.ball t.1 (loc t).δ_t :=
    fun s hs => Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (loc ⟨s, hs⟩).hδ_pos⟩
  obtain ⟨s_fin, hs_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : Set.Icc (0 : ℝ) 1 => Metric.ball t.1 (loc t).δ_t)
    (fun _ => Metric.isOpen_ball) hcov
  have hs_ne : s_fin.Nonempty := by
    have hmem := hs_cov (⟨le_refl 0, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨t, ht, _⟩ := hmem
    exact ⟨t, ht⟩
  let κ_path : ℝ := (s_fin.image (fun t => (loc t).κ_t)).max' (hs_ne.image _)
  let M_path : ℝ := (s_fin.image (fun t => (loc t).M_t)).max' (hs_ne.image _)
  let r_path : ℝ := (s_fin.image (fun t => (loc t).r_t / 2)).min' (hs_ne.image _)
  have hκ_path_pos : 0 < κ_path := by
    obtain ⟨t₀, ht₀⟩ := hs_ne
    exact lt_of_lt_of_le (loc t₀).hκ_pos
      (Finset.le_max' (s_fin.image (fun t => (loc t).κ_t)) (loc t₀).κ_t
        (Finset.mem_image_of_mem _ ht₀))
  have hM_path_nn : 0 ≤ M_path := by
    obtain ⟨t₀, ht₀⟩ := hs_ne
    exact le_trans (loc t₀).hM_nn
      (Finset.le_max' (s_fin.image (fun t => (loc t).M_t)) (loc t₀).M_t
        (Finset.mem_image_of_mem _ ht₀))
  have hr_path_pos : 0 < r_path := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
    exact half_pos (loc t).hr_pos
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hγ_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ_u, hδu_pos, hδu⟩ := huc (r_path / 2) (half_pos hr_path_pos)
  let M : ℕ := Nat.floor (1 / δ_u) + 1
  have hM_ge1 : 1 ≤ M := Nat.le_add_left 1 _
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinvM_lt : 1 / (M : ℝ) < δ_u := by
    have hlt : 1 / δ_u < (M : ℝ) := by
      dsimp only [M]; push_cast; exact Nat.lt_floor_add_one (1 / δ_u)
    rw [div_lt_iff₀ hM_pos]
    have h1 := (div_lt_iff₀ hδu_pos).mp hlt
    linarith only [h1]
  have hgrid : ∀ j : ℕ, j < M →
      ‖γ (((j + 1 : ℕ) : ℝ) / (M : ℝ)) - γ ((j : ℝ) / (M : ℝ))‖ ≤ r_path / 2 := by
    intro j hj
    have hj1_le : ((j + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
    have hj_le : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj.le
    have ht1 : ((j + 1 : ℕ) : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hM_pos.le, (div_le_one hM_pos).mpr hj1_le⟩
    have ht0 : (j : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hM_pos.le, (div_le_one hM_pos).mpr hj_le⟩
    have hdist : dist (((j + 1 : ℕ) : ℝ) / (M : ℝ)) ((j : ℝ) / (M : ℝ)) < δ_u := by
      rw [Real.dist_eq]
      have hsub : ((j + 1 : ℕ) : ℝ) / (M : ℝ) - (j : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
        push_cast; field_simp [hM_pos.ne']; ring
      rw [hsub, abs_of_pos (div_pos one_pos hM_pos)]
      exact hinvM_lt
    have hres := hδu _ ht1 _ ht0 hdist
    rw [dist_eq_norm] at hres
    exact hres.le
  have hex_tube : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ η_bg : E, ‖η_bg - γ t‖ ≤ r_path →
      ∃ K_bg : F →L[𝕜] E,
        IsUniformGalerkinDbimTubePoint (S_path t) κ_path M_path r_path η_bg K_bg := by
    intro t ht η_bg hbg
    have hmem := hs_cov ht
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨i, hi_s, hi_ball⟩ := hmem
    rw [Metric.mem_ball, Real.dist_eq] at hi_ball
    obtain ⟨hS_i, hγ_i⟩ := (loc i).hclose t ht hi_ball
    have hr_le_i : r_path ≤ (loc i).r_t / 2 :=
      Finset.min'_le (s_fin.image (fun x => (loc x).r_t / 2)) ((loc i).r_t / 2)
        (Finset.mem_image_of_mem _ hi_s)
    have hκ_i_le : (loc i).κ_t ≤ κ_path :=
      Finset.le_max' (s_fin.image (fun x => (loc x).κ_t)) (loc i).κ_t
        (Finset.mem_image_of_mem _ hi_s)
    have hM_i_le : (loc i).M_t ≤ M_path :=
      Finset.le_max' (s_fin.image (fun x => (loc x).M_t)) (loc i).M_t
        (Finset.mem_image_of_mem _ hi_s)
    have hbg_i : ‖η_bg - γ i.1‖ ≤ (loc i).r_t := by
      have htri : ‖η_bg - γ i.1‖ ≤ ‖η_bg - γ t‖ + ‖γ t - γ i.1‖ := by
        have heq : η_bg - γ i.1 = (η_bg - γ t) + (γ t - γ i.1) := by abel
        rw [heq]; exact norm_add_le _ _
      linarith only [htri, hbg, hγ_i, hr_le_i]
    have hr_i : r_path ≤ (loc i).r_t := by linarith only [hr_le_i, (loc i).hr_pos]
    exact ⟨_, ((loc i).htube (S_path t) η_bg hS_i hbg_i).mono
      (loc i).hκ_pos.le (loc i).hM_nn hκ_i_le hM_i_le hr_i⟩
  let K_param : ℝ → E → (F →L[𝕜] E) := fun t η_bg =>
    if h : t ∈ Set.Icc (0 : ℝ) 1 ∧ ‖η_bg - γ t‖ ≤ r_path then
      (hex_tube t h.1 η_bg h.2).choose
    else
      0
  refine ⟨κ_path, M_path, r_path, M, K_param, hκ_path_pos, hM_path_nn, hr_path_pos, hM_ge1, hgrid,
    fun t ht η_bg hbg => ?_⟩
  have hcond : t ∈ Set.Icc (0 : ℝ) 1 ∧ ‖η_bg - γ t‖ ≤ r_path := ⟨ht, hbg⟩
  have hKeq : K_param t η_bg = (hex_tube t ht η_bg hbg).choose := by
    dsimp only [K_param]
    split_ifs
    rfl
  rw [hKeq]
  exact (hex_tube t ht η_bg hbg).choose_spec

end JointGalerkinTubeTransfer

/-!
## Section 2: 100% Projected Finite-Dimensional Multi-Frequency Continuation Chain
-/

section GalerkinMultiFreqChain

variable {𝕜 E U F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **100% PROJECTED FINITE-DIMENSIONAL MULTI-FREQUENCY BEYOND-BORN DBIM CHAIN:**
starts at `P η₀ ∈ ran(P)` and at EVERY frequency stage `j → j + 1` runs `m_stage` projected
Galerkin–Neumann DBIM steps `galerkinDbimIter` (ZERO `Ring.inverse` in updates!) keeping EVERY
iterate strictly inside `ran(P)`! -/
def galerkinMultiFreqDbimChain (S_seq : ℕ → LippmannSchwingerSystem 𝕜 E U F)
    (K_sel : ℕ → E → (F →L[𝕜] E)) (P : E →L[𝕜] E) (N : ℕ)
    (ϕ_seq : ℕ → F) (m_stage : ℕ) (η₀ : E) : ℕ → E
  | 0 => P η₀
  | j + 1 =>
    let η_prev := galerkinMultiFreqDbimChain S_seq K_sel P N ϕ_seq m_stage η₀ j
    galerkinDbimIter (S_seq (j + 1)) η_prev (K_sel (j + 1) η_prev) P N (ϕ_seq (j + 1))
      η_prev m_stage

@[simp] theorem galerkinMultiFreqDbimChain_zero (S_seq : ℕ → LippmannSchwingerSystem 𝕜 E U F)
    (K_sel : ℕ → E → (F →L[𝕜] E)) (P : E →L[𝕜] E) (N : ℕ)
    (ϕ_seq : ℕ → F) (m_stage : ℕ) (η₀ : E) :
    galerkinMultiFreqDbimChain S_seq K_sel P N ϕ_seq m_stage η₀ 0 = P η₀ := rfl

@[simp] theorem galerkinMultiFreqDbimChain_succ (S_seq : ℕ → LippmannSchwingerSystem 𝕜 E U F)
    (K_sel : ℕ → E → (F →L[𝕜] E)) (P : E →L[𝕜] E) (N : ℕ)
    (ϕ_seq : ℕ → F) (m_stage : ℕ) (η₀ : E) (j : ℕ) :
    galerkinMultiFreqDbimChain S_seq K_sel P N ϕ_seq m_stage η₀ (j + 1) =
      galerkinDbimIter (S_seq (j + 1))
        (galerkinMultiFreqDbimChain S_seq K_sel P N ϕ_seq m_stage η₀ j)
        (K_sel (j + 1) (galerkinMultiFreqDbimChain S_seq K_sel P N ϕ_seq m_stage η₀ j))
        P N (ϕ_seq (j + 1))
        (galerkinMultiFreqDbimChain S_seq K_sel P N ϕ_seq m_stage η₀ j) m_stage := rfl

/-- **Target-Frequency (`ω = 1`) Projected Finite-Dimensional Galerkin–Neumann Final Refinement:**
takes the `(M - 1)`-th projected continuation iterate and runs `m_final` projected Galerkin–Neumann
DBIM steps on `S_seq M` against `ϕ_seq M` (strictly inside `ran(P)`, ZERO `Ring.inverse` in
updates!). -/
def galerkinMultiFreqDbimFinalRefine (S_seq : ℕ → LippmannSchwingerSystem 𝕜 E U F)
    (K_sel : ℕ → E → (F →L[𝕜] E)) (P : E →L[𝕜] E) (N : ℕ)
    (ϕ_seq : ℕ → F) (m_stage M m_final : ℕ) (η₀ : E) : E :=
  let η_prev := galerkinMultiFreqDbimChain S_seq K_sel P N ϕ_seq m_stage η₀ (M - 1)
  galerkinDbimIter (S_seq M) η_prev (K_sel M η_prev) P N (ϕ_seq M) η_prev m_final

/-- Pure real helper: if `0 < r`, `0 < fl`, and `⌈log(r / fl) / log 2⌉ ≤ n`, then
`(1 / 2)^n * r ≤ fl`. -/
theorem half_pow_mul_le_of_ceil_log {r fl : ℝ} {n : ℕ} (hr : 0 < r) (hfl : 0 < fl)
    (hn : Nat.ceil (Real.log (r / fl) / Real.log 2) ≤ n) :
    (1 / 2 : ℝ) ^ n * r ≤ fl := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn_real : Real.log (r / fl) / Real.log 2 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hlog_le : Real.log (r / fl) ≤ (n : ℝ) * Real.log 2 := (div_le_iff₀ hlog2).mp hn_real
  have hpow : r / fl ≤ (2 : ℝ) ^ n := by
    calc r / fl = Real.exp (Real.log (r / fl)) := (Real.exp_log (div_pos hr hfl)).symm
      _ ≤ Real.exp ((n : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hlog_le
      _ = (2 : ℝ) ^ n := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hmul : r ≤ fl * (2 : ℝ) ^ n := ((div_le_iff₀ hfl).mp hpow).trans_eq (mul_comm _ _)
  calc (1 / 2 : ℝ) ^ n * r = r / (2 : ℝ) ^ n := by
        rw [one_div, inv_pow, div_eq_inv_mul]
    _ ≤ fl := (div_le_iff₀ h2n_pos).mpr hmul

/-- **NOISY ZERO-ERROR-ACCUMULATION THEOREM FOR 100% PROJECTED FINITE-DIM MULTI-FREQUENCY DBIM:**
for ANY uniform Galerkin tube `(κ_path, M_path, r_path, M, K_param)`, ANY bounded idempotent
projection `P` (`P² = P`, `‖P‖ ≤ 1`), ANY Neumann polynomial order `N ≥ 1`, and ANY stage count
`m_stage ≥ 2`:
1. **Strict Finite-Dim Invariance + Zero Error Accumulation + Certified Non-Resonance at EVERY
   stage `0 ≤ j ≤ M`:**
   `P (chain j) = chain j`, `‖chain j - γ (t_seq j)‖ ≤ r_path / 2`, and
   `IsUnit (1 - (S_seq j).G (chain j))`!
2. **Terminal Two-Sided Bi-Lipschitz Tube Lock at `η_{M-1}`:**
   `IsUniformGalerkinDbimTubePoint (S_seq M) κ_path M_path r_path (chain (M - 1))`!
3. **Strict Finite-Dim Final Refinement & Logarithmic Convergence Floor at `ω = 1`:**
   `P (refine m_final) = refine m_final` for ALL `m_final`, AND for
   `m_final ≥ ⌈log₂(r_path / ((1 + 4 κ_path M_path) ε_P + 4 κ_path δ))⌉`:
   `‖refine m_final - γ (t_seq M)‖ ≤ 3 * (1 + 4 * κ_path * M_path) * ε_P + 12 * κ_path * δ`! -/
theorem galerkinMultiFreqDbimChain_noisy_zero_accumulation
    (S_path : ℝ → LippmannSchwingerSystem 𝕜 E U F) (γ : ℝ → E)
    {κ_path M_path r_path : ℝ} {M m_stage N : ℕ}
    (hr_pos : 0 < r_path)
    (hM : 1 ≤ M) (hm : 2 ≤ m_stage) (hN : 1 ≤ N)
    (t_seq : ℕ → ℝ) (ht_mem : ∀ j : ℕ, j ≤ M → t_seq j ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ j : ℕ, j < M → ‖γ (t_seq (j + 1)) - γ (t_seq j)‖ ≤ r_path / 2)
    (K_param : ℝ → E → (F →L[𝕜] E))
    (htube : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ η_bg : E, ‖η_bg - γ t‖ ≤ r_path →
      IsUniformGalerkinDbimTubePoint (S_path t) κ_path M_path r_path η_bg (K_param t η_bg))
    (P : E →L[𝕜] E) (hP_idem : ∀ x : E, P (P x) = P x) (hP_norm : ‖P‖ ≤ 1)
    (η₀ : E) (hη₀ : ‖P η₀ - γ (t_seq 0)‖ ≤ r_path / 2)
    (ϕ_seq : ℕ → F) {ε_P δ : ℝ} (hεP : 0 ≤ ε_P) (hδ : 0 ≤ δ)
    (hproj : ∀ j : ℕ, 1 ≤ j → j ≤ M → ‖γ (t_seq j) - P (γ (t_seq j))‖ ≤ ε_P)
    (hfl_small : 2 * (1 + 4 * κ_path * M_path) * ε_P + 8 * κ_path * δ ≤ r_path / 4)
    (hnoise : ∀ j : ℕ, 1 ≤ j → j ≤ M →
      ‖ϕ_seq j - resolventForwardMap (S_path (t_seq j)) (γ (t_seq j))‖ ≤ δ) :
    let S_seq : ℕ → LippmannSchwingerSystem 𝕜 E U F := fun j => S_path (t_seq j)
    let K_sel : ℕ → E → (F →L[𝕜] E) := fun j => K_param (t_seq j)
    let chain := galerkinMultiFreqDbimChain S_seq K_sel P N ϕ_seq m_stage η₀
    let refine := galerkinMultiFreqDbimFinalRefine S_seq K_sel P N ϕ_seq m_stage M
    (∀ j : ℕ, j ≤ M →
      P (chain j) = chain j ∧
        ‖chain j - γ (t_seq j)‖ ≤ r_path / 2 ∧
        IsUnit (1 - (S_seq j).G (chain j))) ∧
    IsUniformGalerkinDbimTubePoint (S_seq M) κ_path M_path r_path (chain (M - 1))
      (K_sel M (chain (M - 1))) ∧
    (∀ m_final : ℕ,
      P (refine m_final η₀) = refine m_final η₀ ∧
        ‖refine m_final η₀ - γ (t_seq M)‖ ≤
          (1 / 2 : ℝ) ^ m_final * r_path +
            2 * (1 + 4 * κ_path * M_path) * ε_P + 8 * κ_path * δ) ∧
    (0 < (1 + 4 * κ_path * M_path) * ε_P + 4 * κ_path * δ →
      ∀ m_final : ℕ,
        Nat.ceil (Real.log (r_path / ((1 + 4 * κ_path * M_path) * ε_P + 4 * κ_path * δ)) /
          Real.log 2) ≤ m_final →
        ‖refine m_final η₀ - γ (t_seq M)‖ ≤
          3 * (1 + 4 * κ_path * M_path) * ε_P + 12 * κ_path * δ) := by
  intro S_seq K_sel chain refine
  have hfl_2r : 2 * (1 + 4 * κ_path * M_path) * ε_P + 8 * κ_path * δ ≤ 2 * r_path := by
    linarith only [hfl_small, hr_pos]
  have hinv : ∀ j : ℕ, j ≤ M →
      P (chain j) = chain j ∧
        ‖chain j - γ (t_seq j)‖ ≤ r_path / 2 ∧
        IsUnit (1 - (S_seq j).G (chain j)) := by
    intro j
    induction j with
    | zero =>
      intro h0
      have hP0 : P (chain 0) = chain 0 := hP_idem η₀
      have hle_r : ‖chain 0 - γ (t_seq 0)‖ ≤ r_path := by
        change ‖P η₀ - γ (t_seq 0)‖ ≤ r_path
        linarith only [hη₀, hr_pos]
      have hunit0 : IsUnit (1 - (S_seq 0).G (chain 0)) :=
        (htube (t_seq 0) (ht_mem 0 h0) (chain 0) hle_r).1
      exact ⟨hP0, hη₀, hunit0⟩
    | succ k ih =>
      intro hk1
      have hk_lt : k < M := Nat.lt_of_succ_le hk1
      obtain ⟨hPk, hk_half, _⟩ := ih hk_lt.le
      have hdist_bg : ‖chain k - γ (t_seq (k + 1))‖ ≤ r_path := by
        have htri : ‖chain k - γ (t_seq (k + 1))‖ ≤
            ‖chain k - γ (t_seq k)‖ + ‖γ (t_seq k) - γ (t_seq (k + 1))‖ := by
          have heq : chain k - γ (t_seq (k + 1)) =
              (chain k - γ (t_seq k)) + (γ (t_seq k) - γ (t_seq (k + 1))) := by abel
          rw [heq]; exact norm_add_le _ _
        have hst : ‖γ (t_seq k) - γ (t_seq (k + 1))‖ ≤ r_path / 2 := by
          rw [norm_sub_rev]; exact hstep k hk_lt
        linarith only [htri, hk_half, hst]
      have htarget_le : ‖γ (t_seq (k + 1)) - chain k‖ ≤ 2 * r_path := by
        rw [norm_sub_rev]; linarith only [hdist_bg, hr_pos]
      have htp := htube (t_seq (k + 1)) (ht_mem (k + 1) hk1) (chain k) hdist_bg
      obtain ⟨hP_step, hrate_step⟩ := htp.2.2.2.2.2 P hP_idem hP_norm N hN (γ (t_seq (k + 1)))
        ε_P δ (ϕ_seq (k + 1)) hPk hεP hδ htarget_le (hproj (k + 1) (Nat.succ_pos k) hk1)
        (hnoise (k + 1) (Nat.succ_pos k) hk1) hfl_2r
      have hPk1 : P (chain (k + 1)) = chain (k + 1) := hP_step m_stage
      have hpow_le : (1 / 2 : ℝ) ^ m_stage ≤ 1 / 4 := by
        have h1 : (1 / 2 : ℝ) ^ m_stage ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
        norm_num at h1
        exact h1
      have hterm1 : (1 / 2 : ℝ) ^ m_stage * ‖γ (t_seq (k + 1)) - chain k‖ ≤ r_path / 4 := by
        have hdn : ‖γ (t_seq (k + 1)) - chain k‖ ≤ r_path := by rwa [norm_sub_rev]
        have h1 := mul_le_mul hpow_le hdn (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 4)
        linarith only [h1]
      have hk1_half : ‖chain (k + 1) - γ (t_seq (k + 1))‖ ≤ r_path / 2 := by
        have hr := hrate_step m_stage
        change ‖galerkinDbimIter (S_seq (k + 1)) (chain k) (K_sel (k + 1) (chain k)) P N
            (ϕ_seq (k + 1)) (chain k) m_stage - γ (t_seq (k + 1))‖ ≤ r_path / 2
        linarith only [hr, hterm1, hfl_small]
      have hunit_k1 : IsUnit (1 - (S_seq (k + 1)).G (chain (k + 1))) :=
        (htube (t_seq (k + 1)) (ht_mem (k + 1) hk1) (chain (k + 1))
          (by linarith only [hk1_half, hr_pos])).1
      exact ⟨hPk1, hk1_half, hunit_k1⟩
  have hM1_lt : M - 1 < M := Nat.sub_lt (by omega) one_pos
  have hM1_succ : M - 1 + 1 = M := Nat.sub_add_cancel hM
  obtain ⟨hPM1, hM1_half, _⟩ := hinv (M - 1) hM1_lt.le
  have hdist_M1 : ‖chain (M - 1) - γ (t_seq M)‖ ≤ r_path := by
    have htri : ‖chain (M - 1) - γ (t_seq M)‖ ≤
        ‖chain (M - 1) - γ (t_seq (M - 1))‖ + ‖γ (t_seq (M - 1)) - γ (t_seq M)‖ := by
      have heq : chain (M - 1) - γ (t_seq M) =
          (chain (M - 1) - γ (t_seq (M - 1))) + (γ (t_seq (M - 1)) - γ (t_seq M)) := by abel
      rw [heq]; exact norm_add_le _ _
    have hst : ‖γ (t_seq (M - 1)) - γ (t_seq M)‖ ≤ r_path / 2 := by
      rw [norm_sub_rev]
      have hs := hstep (M - 1) hM1_lt
      rwa [hM1_succ] at hs
    linarith only [htri, hM1_half, hst]
  have htp_M : IsUniformGalerkinDbimTubePoint (S_seq M) κ_path M_path r_path
      (chain (M - 1)) (K_sel M (chain (M - 1))) :=
    htube (t_seq M) (ht_mem M le_rfl) (chain (M - 1)) hdist_M1
  have htarget_M : ‖γ (t_seq M) - chain (M - 1)‖ ≤ 2 * r_path := by
    rw [norm_sub_rev]; linarith only [hdist_M1, hr_pos]
  obtain ⟨hP_fin, hrate_fin⟩ := htp_M.2.2.2.2.2 P hP_idem hP_norm N hN (γ (t_seq M))
    ε_P δ (ϕ_seq M) hPM1 hεP hδ htarget_M (hproj M hM le_rfl) (hnoise M hM le_rfl) hfl_2r
  have href_all : ∀ m_final : ℕ,
      P (refine m_final η₀) = refine m_final η₀ ∧
        ‖refine m_final η₀ - γ (t_seq M)‖ ≤
          (1 / 2 : ℝ) ^ m_final * r_path +
            2 * (1 + 4 * κ_path * M_path) * ε_P + 8 * κ_path * δ := by
    intro m_final
    refine ⟨hP_fin m_final, ?_⟩
    have hr := hrate_fin m_final
    have hdn : ‖γ (t_seq M) - chain (M - 1)‖ ≤ r_path := by rwa [norm_sub_rev]
    have hm1 : (1 / 2 : ℝ) ^ m_final * ‖γ (t_seq M) - chain (M - 1)‖ ≤
        (1 / 2 : ℝ) ^ m_final * r_path :=
      mul_le_mul_of_nonneg_left hdn (by positivity)
    dsimp only [refine, galerkinMultiFreqDbimFinalRefine]
    linarith only [hr, hm1]
  refine ⟨hinv, htp_M, href_all, ?_⟩
  intro hfl_pos m_final hm_final
  have hterm := half_pow_mul_le_of_ceil_log hr_pos hfl_pos hm_final
  have hrf := (href_all m_final).2
  linarith only [hrf, hterm]

/-- **ABSTRACT VACUUM-INITIALIZED 100% PROJECTED FINITE-DIM MULTI-FREQUENCY CONTINUATION:**
along ANY `ContinuousOnSystem` path `S_H` with automatic low-frequency Born-ball entry `K_init`,
constructs `(ω_0, κ_path, M_path, r_path, M, K_param)` independent of `(P, N, m_stage, ϕ_seq, δ)`
certifying:
1. Low-frequency Born-ball entry `‖(S_H ω_0).G‖ * ‖η_*‖ < 1 / 2` AND full uniform Galerkin tube
   `IsUniformGalerkinDbimTubePoint (S_H t) κ_path M_path r_path η_bg (K_param t η_bg)` on `[0, 1]`;
2. For EVERY bounded idempotent projection `P` (`P² = P`, `‖P‖ ≤ 1`), EVERY Neumann order `N ≥ 1`,
   EVERY `m_stage ≥ 2`, and EVERY noisy sweep `ϕ_seq`:
   - Strict finite-dim invariance `P (chain j) = chain j`, ZERO error accumulation
     `‖chain j - η_*‖ ≤ r_path / 2`, AND non-resonance `IsUnit (1 - (S_seq j).G (chain j))`
     at EVERY stage `0 ≤ j ≤ M` starting from `P (K_init (ϕ_seq 0))`!
   - Terminal two-sided bi-Lipschitz tube lock at `chain (M - 1)`;
   - Strict finite-dim final refinement `P (refine m_final) = refine m_final` hitting
     `≤ 3 * (1 + 4 * κ_path * M_path) * ε_P + 12 * κ_path * δ` in logarithmic steps! -/
theorem abstract_vacuum_to_highFreq_galerkin_continuation [CompleteSpace E] [CompleteSpace U]
    (S_H : ℝ → LippmannSchwingerSystem 𝕜 E U F) (K_init : F →L[𝕜] E) (η_star : E)
    (hS_cont : ContinuousOnSystem S_H (Set.Icc (0 : ℝ) 1))
    (hgood : ∀ ω ∈ Set.Icc (0 : ℝ) 1,
      IsUnit (1 - (S_H ω).G η_star) ∧
        ∃ K_ω : F →L[𝕜] E, ∀ x : E, K_ω (distortedBornDeriv (S_H ω) η_star x) = x)
    (hlow : ∀ r_target : ℝ, 0 < r_target →
      ∃ ω_0 : ℝ, 0 < ω_0 ∧ ω_0 ≤ 1 ∧
        ‖(S_H ω_0).G‖ * ‖η_star‖ < 1 / 2 ∧
        ‖K_init (resolventForwardMap (S_H ω_0) η_star) - η_star‖ ≤ r_target / 4 ∧
        (∀ (ϕ_0 : F) (δ : ℝ),
          ‖ϕ_0 - resolventForwardMap (S_H ω_0) η_star‖ ≤ δ →
          ‖K_init‖ * δ ≤ r_target / 4 →
          ‖K_init ϕ_0 - η_star‖ ≤ r_target / 2)) :
    ∃ (ω_0 κ_path M_path r_path : ℝ) (M : ℕ) (K_param : ℝ → E → (F →L[𝕜] E)),
      0 < ω_0 ∧ ω_0 ≤ 1 ∧ 0 < κ_path ∧ 0 ≤ M_path ∧ 0 < r_path ∧ 1 ≤ M ∧
      ‖(S_H ω_0).G‖ * ‖η_star‖ < 1 / 2 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ η_bg : E, ‖η_bg - η_star‖ ≤ r_path →
        IsUniformGalerkinDbimTubePoint (S_H t) κ_path M_path r_path η_bg (K_param t η_bg)) ∧
      let t_seq : ℕ → ℝ := fun j => ω_0 + ((j : ℝ) / (M : ℝ)) * (1 - ω_0)
      let S_seq : ℕ → LippmannSchwingerSystem 𝕜 E U F := fun j => S_H (t_seq j)
      let K_sel : ℕ → E → (F →L[𝕜] E) := fun j => K_param (t_seq j)
      ∀ (P : E →L[𝕜] E), (∀ x : E, P (P x) = P x) → ‖P‖ ≤ 1 →
        ∀ (N m_stage : ℕ) (ϕ_seq : ℕ → F) {ε_P δ : ℝ},
          1 ≤ N → 2 ≤ m_stage → 0 ≤ ε_P → 0 < δ →
          ‖η_star - P η_star‖ ≤ ε_P →
          2 * (1 + 4 * κ_path * M_path) * ε_P + 8 * κ_path * δ ≤ r_path / 4 →
          ‖K_init‖ * δ ≤ r_path / 8 →
          (∀ j : ℕ, j ≤ M → ‖ϕ_seq j - resolventForwardMap (S_seq j) η_star‖ ≤ δ) →
          let η_init := K_init (ϕ_seq 0)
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
              3 * (1 + 4 * κ_path * M_path) * ε_P + 12 * κ_path * δ) := by
  obtain ⟨κ_path, M_path, r_path, M, K_param, hκ_pos, hM_nn, hr_pos, hM, _, htube⟩ :=
    exists_compact_multiFreq_galerkin_tube S_H (fun _ => η_star) hS_cont continuousOn_const hgood
  obtain ⟨ω_0, hω0_pos, hω0_le1, hborn, _, hnoisy_init⟩ := hlow (r_path / 2) (half_pos hr_pos)
  refine ⟨ω_0, κ_path, M_path, r_path, M, K_param, hω0_pos, hω0_le1, hκ_pos, hM_nn, hr_pos, hM,
    hborn, htube, ?_⟩
  intro t_seq S_seq K_sel P hP_idem hP_norm N m_stage ϕ_seq ε_P δ hN hm hεP hδ_pos
    hproj hfl_small hKδ hnoise
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_mem : ∀ j : ℕ, j ≤ M → t_seq j ∈ Set.Icc (0 : ℝ) 1 := fun j hj => by
    have hj_le : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj
    have hfrac_nn : 0 ≤ (j : ℝ) / (M : ℝ) := div_nonneg (Nat.cast_nonneg j) hM_pos.le
    have hfrac_le1 : (j : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr hj_le
    dsimp only [t_seq]
    constructor <;> nlinarith only [hω0_pos, hω0_le1, hfrac_nn, hfrac_le1]
  have hstep : ∀ j : ℕ, j < M → ‖η_star - η_star‖ ≤ r_path / 2 := fun _ _ => by
    rw [sub_self, norm_zero]; positivity
  have hinit_raw : ‖K_init (ϕ_seq 0) - η_star‖ ≤ r_path / 4 := by
    have hn0 : ‖ϕ_seq 0 - resolventForwardMap (S_H ω_0) η_star‖ ≤ δ := by
      simpa [S_seq, t_seq] using hnoise 0 (Nat.zero_le M)
    have h1 := hnoisy_init (ϕ_seq 0) δ hn0 (by linarith only [hKδ])
    linarith only [h1]
  have hεP_le : ε_P ≤ r_path / 4 := by
    have hκM_nn : 0 ≤ 4 * κ_path * M_path := by positivity
    have h1 : 2 * ε_P ≤ 2 * (1 + 4 * κ_path * M_path) * ε_P := by
      nlinarith only [hκM_nn, hεP]
    have h2 : 0 ≤ 8 * κ_path * δ := by positivity
    linarith only [h1, h2, hfl_small, hεP]
  have hinit_proj : ‖P (K_init (ϕ_seq 0)) - η_star‖ ≤ r_path / 2 := by
    have hdecomp : P (K_init (ϕ_seq 0)) - η_star =
        P (K_init (ϕ_seq 0) - η_star) - (η_star - P η_star) := by
      rw [map_sub]; abel
    have htri : ‖P (K_init (ϕ_seq 0)) - η_star‖ ≤
        ‖P (K_init (ϕ_seq 0) - η_star)‖ + ‖η_star - P η_star‖ := by
      rw [hdecomp]; exact norm_sub_le _ _
    have hPapp : ‖P (K_init (ϕ_seq 0) - η_star)‖ ≤ ‖K_init (ϕ_seq 0) - η_star‖ := by
      calc ‖P (K_init (ϕ_seq 0) - η_star)‖
          ≤ ‖P‖ * ‖K_init (ϕ_seq 0) - η_star‖ := P.le_opNorm _
        _ ≤ 1 * ‖K_init (ϕ_seq 0) - η_star‖ :=
            mul_le_mul_of_nonneg_right hP_norm (norm_nonneg _)
        _ = ‖K_init (ϕ_seq 0) - η_star‖ := one_mul _
    linarith only [htri, hPapp, hinit_raw, hproj, hεP_le]
  have hfl_pos : 0 < (1 + 4 * κ_path * M_path) * ε_P + 4 * κ_path * δ := by
    have h1 : 0 ≤ (1 + 4 * κ_path * M_path) * ε_P := by positivity
    have h2 : 0 < 4 * κ_path * δ := by positivity
    linarith only [h1, h2]
  obtain ⟨hinv, htp_M, href, hlog⟩ :=
    galerkinMultiFreqDbimChain_noisy_zero_accumulation S_H (fun _ => η_star)
      hr_pos hM hm hN t_seq ht_mem hstep K_param htube P hP_idem hP_norm
      (K_init (ϕ_seq 0)) hinit_proj ϕ_seq hεP hδ_pos.le (fun _ _ _ => hproj) hfl_small
      (fun j _ hj => hnoise j hj)
  exact ⟨hinv, htp_M, href, hlog hfl_pos⟩

end GalerkinMultiFreqChain

/-!
## Section 3: Concrete `∀ d ≥ 3` Riesz–Helmholtz & Literal 3D Outgoing Helmholtz PDE —
100% Spatial-Point-Sensor-Array-In → Finite-Dim `V_K`-Out Multi-Frequency Solvers
-/

section ConcreteSpatialGalerkinMultiFreq

/-- 100% spatial-point-sensor-array-in, vacuum-initialized, 100% projected finite-dimensional
`V_K`-valued multi-frequency beyond-Born DBIM continuation chain (ZERO `Ring.inverse` in updates,
ZERO infinite-dimensional iterates, ZERO prior guess, ZERO `(β, S_meas)` oracles!). -/
def spatialArrayGalerkinMultiFreqChainND {d : ℕ} {ι U : Type*} [Fintype ι]
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    {X : Set (Rd d)} (hX : MeasurableSet X) {L : ℝ} (hL : 0 < L)
    (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (S_seq : ℕ → LippmannSchwingerSystem ℂ (SupportedL2 X hX) U (ι → L2R d))
    (K_sel : ℕ → SupportedL2 X hX → ((ι → L2R d) →L[ℂ] SupportedL2 X hX))
    (K_init : (ι → L2R d) →L[ℂ] SupportedL2 X hX)
    (K N m_stage N_s : ℕ) (ε_s : ℝ) (y_seq : ℕ → ι → (Fin d → Fin N_s) → ℂ) :
    ℕ → SupportedL2 X hX :=
  galerkinMultiFreqDbimChain S_seq K_sel (galerkinLatticeProjND hX hL K) N
    (spatialArrayMultiFreqSynthSeqND hL Y hY N_s ε_s y_seq) m_stage
    (spatialArrayMultiFreqInitND hL Y hY N_s ε_s K_init y_seq)

/-- 100% spatial-point-sensor-array-in, vacuum-initialized, 100% projected finite-dimensional
`V_K`-valued target-frequency (`ω = 1`) final DBIM refinement (ZERO `Ring.inverse` in updates!). -/
def spatialArrayGalerkinMultiFreqFinalRefineND {d : ℕ} {ι U : Type*} [Fintype ι]
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    {X : Set (Rd d)} (hX : MeasurableSet X) {L : ℝ} (hL : 0 < L)
    (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (S_seq : ℕ → LippmannSchwingerSystem ℂ (SupportedL2 X hX) U (ι → L2R d))
    (K_sel : ℕ → SupportedL2 X hX → ((ι → L2R d) →L[ℂ] SupportedL2 X hX))
    (K_init : (ι → L2R d) →L[ℂ] SupportedL2 X hX)
    (K N m_stage M m_final N_s : ℕ) (ε_s : ℝ) (y_seq : ℕ → ι → (Fin d → Fin N_s) → ℂ) :
    SupportedL2 X hX :=
  galerkinMultiFreqDbimFinalRefine S_seq K_sel (galerkinLatticeProjND hX hL K) N
    (spatialArrayMultiFreqSynthSeqND hL Y hY N_s ε_s y_seq) m_stage M m_final
    (spatialArrayMultiFreqInitND hL Y hY N_s ε_s K_init y_seq)

/-- **VACUUM-INITIALIZED 100% PROJECTED FINITE-DIM GALERKIN MULTI-FREQUENCY CONTINUATION ON
`d`-DIM RIESZ–HELMHOLTZ (`∀ d ≥ 1`):** instantiates
`abstract_vacuum_to_highFreq_galerkin_continuation` on `rieszNDFreqScaledSystem`. -/
theorem rieszND_vacuum_to_highFreq_galerkin_continuation {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 1 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ} (hαr0 : 0 < α_r)
    (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R) {X : Set (Rd d)} (hX : MeasurableSet X)
    (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    (η_star : SupportedL2 X hX)
    (hgood : ∀ ω ∈ Set.Icc (0 : ℝ) 1,
      let S_ω := rieszNDFreqScaledSystem hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub ω
      IsUnit (1 - S_ω.G η_star) ∧
        ∃ K_ω : (ι → L2R d) →L[ℂ] SupportedL2 X hX,
          ∀ x : SupportedL2 X hX, K_ω (distortedBornDeriv S_ω η_star x) = x) :
    let S_d := rieszNDFreqScaledSystem hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
    let K_multi := multiAnglePapoulisGerchbergCLMND hX Y hY hT
    ∃ (ω_0 κ_path M_path r_path : ℝ) (M : ℕ)
      (K_param : ℝ → SupportedL2 X hX → ((ι → L2R d) →L[ℂ] SupportedL2 X hX)),
      0 < ω_0 ∧ ω_0 ≤ 1 ∧ 0 < κ_path ∧ 0 ≤ M_path ∧ 0 < r_path ∧ 1 ≤ M ∧
      ‖(S_d ω_0).G‖ * ‖η_star‖ < 1 / 2 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ η_bg : SupportedL2 X hX, ‖η_bg - η_star‖ ≤ r_path →
        IsUniformGalerkinDbimTubePoint (S_d t) κ_path M_path r_path η_bg (K_param t η_bg)) ∧
      let t_seq : ℕ → ℝ := fun j => ω_0 + ((j : ℝ) / (M : ℝ)) * (1 - ω_0)
      let S_seq : ℕ → _ := fun j => S_d (t_seq j)
      let K_sel : ℕ → _ := fun j => K_param (t_seq j)
      ∀ (P : SupportedL2 X hX →L[ℂ] SupportedL2 X hX),
        (∀ x : SupportedL2 X hX, P (P x) = P x) → ‖P‖ ≤ 1 →
        ∀ (N m_stage : ℕ) (ϕ_seq : ℕ → (ι → L2R d)) {ε_P δ : ℝ},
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
              3 * (1 + 4 * κ_path * M_path) * ε_P + 12 * κ_path * δ) := by
  intro S_d K_multi
  exact abstract_vacuum_to_highFreq_galerkin_continuation S_d K_multi η_star
    (continuousOnSystem_multiAngleRieszND_freqScale hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub id
      continuousOn_id)
    hgood (fun r hr => exists_lowFreq_bornBall_entry_rieszND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
      hT η_star hr)

/-- Abstract bridge turning `abstract_vacuum_to_highFreq_galerkin_continuation` output into
`spatialArrayGalerkinMultiFreqChainND` / `spatialArrayGalerkinMultiFreqFinalRefineND` membership in
`galerkinLatticeSubspaceND` without unfolding concrete `S_seq` or `K_init` CLMs. -/
private theorem spatialArray_galerkin_abstract_bridge {d : ℕ} {ι U : Type*} [Fintype ι]
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    {X : Set (Rd d)} (hX : MeasurableSet X) {L : ℝ} (hL : 0 < L)
    (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (S_seq : ℕ → LippmannSchwingerSystem ℂ (SupportedL2 X hX) U (ι → L2R d))
    (K_sel : ℕ → SupportedL2 X hX → ((ι → L2R d) →L[ℂ] SupportedL2 X hX))
    (K_init : (ι → L2R d) →L[ℂ] SupportedL2 X hX)
    (η_star : SupportedL2 X hX)
    {κ_path M_path r_path ε_P δ_gn ε_s : ℝ} {M K N m_stage N_s : ℕ}
    (y_seq : ℕ → ι → (Fin d → Fin N_s) → ℂ)
    (hres :
      let P := galerkinLatticeProjND hX hL K
      let ϕ_seq := spatialArrayMultiFreqSynthSeqND hL Y hY N_s ε_s y_seq
      let η_init := K_init (ϕ_seq 0)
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
              2 * (1 + 4 * κ_path * M_path) * ε_P + 8 * κ_path * δ_gn) ∧
      (∀ m_final : ℕ,
        Nat.ceil (Real.log (r_path / ((1 + 4 * κ_path * M_path) * ε_P + 4 * κ_path * δ_gn)) /
          Real.log 2) ≤ m_final →
        ‖refine m_final η_init - η_star‖ ≤
          3 * (1 + 4 * κ_path * M_path) * ε_P + 12 * κ_path * δ_gn)) :
    let chain := spatialArrayGalerkinMultiFreqChainND hX hL Y hY S_seq K_sel K_init
      K N m_stage N_s ε_s y_seq
    let refine := fun m_final =>
      spatialArrayGalerkinMultiFreqFinalRefineND hX hL Y hY S_seq K_sel K_init
        K N m_stage M m_final N_s ε_s y_seq
    Module.finrank ℂ (galerkinLatticeSubspaceND hX hL K) ≤ (2 * K + 1) ^ d ∧
    (∀ j : ℕ, j ≤ M →
      chain j ∈ galerkinLatticeSubspaceND hX hL K ∧
        ‖chain j - η_star‖ ≤ r_path / 2 ∧
        IsUnit (1 - (S_seq j).G (chain j))) ∧
    IsUniformGalerkinDbimTubePoint (S_seq M) κ_path M_path r_path (chain (M - 1))
      (K_sel M (chain (M - 1))) ∧
    (∀ m_final : ℕ, refine m_final ∈ galerkinLatticeSubspaceND hX hL K) ∧
    (∀ m_final : ℕ,
      Nat.ceil (Real.log (r_path / ((1 + 4 * κ_path * M_path) * ε_P + 4 * κ_path * δ_gn)) /
        Real.log 2) ≤ m_final →
      ‖refine m_final - η_star‖ ≤
        3 * (1 + 4 * κ_path * M_path) * ε_P + 12 * κ_path * δ_gn) := by
  obtain ⟨hinv, htp_M, href, hlog⟩ := hres
  refine ⟨finrank_galerkinLatticeSubspaceND_le hX hL K, fun j hj => ?_, htp_M, fun m_final => ?_,
    hlog⟩
  · obtain ⟨hPj, herr, hunit⟩ := hinv j hj
    exact ⟨(galerkinLatticeSubspaceND hX hL K).starProjection_eq_self_iff.mp hPj, herr, hunit⟩
  · exact (galerkinLatticeSubspaceND hX hL K).starProjection_eq_self_iff.mp (href m_final).1

/-- **FLAGSHIP ALL-DIMENSION (`∀ d ≥ 3`) 100% SPATIAL-POINT-SENSOR-ARRAY-IN → 100% FINITE-DIM
`V_K`-OUT, VACUUM-INITIALIZED, MULTI-FREQUENCY BEYOND-BORN SOLVER (`ZERO` Born Smallness, `ZERO`
Prior Guess, `ZERO` Stage-1 CGO, `ZERO` `Ring.inverse` in Updates, `ZERO` Infinite-Dim Iterates,
`ZERO` Integrals, `ZERO` `(β, S_meas)` Oracles, `ZERO` Error Accumulation!):**
at EVERY frequency stage `0 ≤ j ≤ M` and EVERY final refinement step `m_final`, every iterate
lives STRICTLY inside `V_K := galerkinLatticeSubspaceND hX hL K` (`finrank V_K ≤ (2K+1)^d`), stays
non-resonant with ZERO error accumulation across all `M` stages, locks onto the terminal two-sided
bi-Lipschitz basin, and hits
`≤ 3 * (1 + 4 * κ_path * M_path) * (L^α * S_H / (K + 1)^α) + 12 * κ_path * δ_gn`! -/
theorem spatialArray_galerkin_multiFreq_beyondBorn_continuation_ND {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {L : ℝ} (hRL : 2 * R < L)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    (η : LInfRd d X)
    (hgood : ∀ ω ∈ Set.Icc (0 : ℝ) 1,
      let S_ω := rieszNDFreqScaledSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub ω
      let η_star := lInfToSupportedL2ND hX hR hXsub η
      IsUnit (1 - S_ω.G η_star) ∧
        ∃ K_ω : (ι → L2R d) →L[ℂ] SupportedL2 X hX,
          ∀ x : SupportedL2 X hX, K_ω (distortedBornDeriv S_ω η_star x) = x) :
    let S_d := rieszNDFreqScaledSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
    let η_star := lInfToSupportedL2ND hX hR hXsub η
    let K_multi := multiAnglePapoulisGerchbergCLMND hX Y hY hT
    let hL : 0 < L := by linarith only [hR, hRL]
    ∃ (ω_0 κ_path M_path r_path : ℝ) (M : ℕ)
      (K_param : ℝ → SupportedL2 X hX → ((ι → L2R d) →L[ℂ] SupportedL2 X hX)),
      0 < ω_0 ∧ ω_0 ≤ 1 ∧ 0 < κ_path ∧ 0 ≤ M_path ∧ 0 < r_path ∧ 1 ≤ M ∧
      ‖(S_d ω_0).G‖ * ‖η_star‖ < 1 / 2 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ η_bg : SupportedL2 X hX, ‖η_bg - η_star‖ ≤ r_path →
        IsUniformGalerkinDbimTubePoint (S_d t) κ_path M_path r_path η_bg (K_param t η_bg)) ∧
      let t_seq : ℕ → ℝ := fun j => ω_0 + ((j : ℝ) / (M : ℝ)) * (1 - ω_0)
      let S_seq : ℕ → _ := fun j => S_d (t_seq j)
      let K_sel : ℕ → _ := fun j => K_param (t_seq j)
      ∀ {α S_H β S_meas ε_x ε_s δ_gn : ℝ} (K N m_stage N_s : ℕ),
        0 < α → 0 ≤ S_H →
        Summable (fun m : Fin d → ℤ =>
          ‖latticeFreqND L m‖ ^ (2 * α) *
            ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) →
        L ^ d * ∑' m : Fin d → ℤ,
          ‖latticeFreqND L m‖ ^ (2 * α) *
            ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤ S_H ^ 2 →
        1 ≤ N → 2 ≤ m_stage → (d : ℝ) / 2 < β → 0 ≤ S_meas →
        0 < ε_s → ε_s ≤ stage2LepskiiThresholdND d L β S_meas →
        0 < δ_gn →
        2 * adaptiveLatticeOrder (stage2SensorHorizonND ε_s) + 1 ≤ N_s →
        spatialDFTAliasingConstND d β * L ^ (β + (d : ℝ) / 2) * S_meas / (N_s : ℝ) ^ β +
            L ^ d * ε_x ≤ ε_s →
        stage2LepskiiConstND d L β S_meas * ε_s ^ (2 * β / (2 * β + (d : ℝ))) ≤ δ_gn →
        let ε_P : ℝ := L ^ α * S_H / ((K + 1 : ℕ) : ℝ) ^ α
        2 * (1 + 4 * κ_path * M_path) * ε_P + 8 * κ_path * δ_gn ≤ r_path / 4 →
        ‖K_multi‖ * δ_gn ≤ r_path / 8 →
        ∀ (g_seq : ℕ → ι → Rd d → ℂ) (y_seq : ℕ → ι → (Fin d → Fin N_s) → ℂ),
          (∀ j : ℕ, j ≤ M →
            let u_j := resolventTotalField (S_seq j) η_star
            (∀ v : ι, Continuous (g_seq j v)) ∧
            (∀ v : ι, ∀ x : Rd d, R < ‖x‖ → g_seq j v x = 0) ∧
            (∀ v : ι, g_seq j v =ᵐ[volume]
              scatteredSourceFunND (t_seq j * k_v v) (θ_v v) η_star (u_j v)) ∧
            (∀ v : ι, Summable (fun m : Fin d → ℤ =>
              ‖latticeFreqND L m‖ ^ (2 * β) *
                ‖((L ^ d : ℝ) : ℂ)⁻¹ *
                  𝓕 (scatteredSourceFunND (t_seq j * k_v v) (θ_v v) η_star (u_j v))
                    (latticeFreqND L m)‖ ^ 2)) ∧
            (∀ v : ι, L ^ d * ∑' m : Fin d → ℤ,
              ‖latticeFreqND L m‖ ^ (2 * β) *
                ‖((L ^ d : ℝ) : ℂ)⁻¹ *
                  𝓕 (scatteredSourceFunND (t_seq j * k_v v) (θ_v v) η_star (u_j v))
                    (latticeFreqND L m)‖ ^ 2 ≤ S_meas ^ 2) ∧
            (∀ v : ι, ∀ p : Fin d → Fin N_s,
              ‖y_seq j v p - g_seq j v (spatialGridPointND L N_s p)‖ ≤ ε_x)) →
          let chain := spatialArrayGalerkinMultiFreqChainND hX hL Y hY S_seq K_sel K_multi
            K N m_stage N_s ε_s y_seq
          let refine := fun m_final =>
            spatialArrayGalerkinMultiFreqFinalRefineND hX hL Y hY S_seq K_sel K_multi
              K N m_stage M m_final N_s ε_s y_seq
          Module.finrank ℂ (galerkinLatticeSubspaceND hX hL K) ≤ (2 * K + 1) ^ d ∧
          (∀ j : ℕ, j ≤ M →
            chain j ∈ galerkinLatticeSubspaceND hX hL K ∧
              ‖chain j - η_star‖ ≤ r_path / 2 ∧
              IsUnit (1 - (S_seq j).G (chain j))) ∧
          IsUniformGalerkinDbimTubePoint (S_seq M) κ_path M_path r_path (chain (M - 1))
            (K_sel M (chain (M - 1))) ∧
          (∀ m_final : ℕ, refine m_final ∈ galerkinLatticeSubspaceND hX hL K) ∧
          (∀ m_final : ℕ,
            Nat.ceil (Real.log (r_path / ((1 + 4 * κ_path * M_path) * ε_P + 4 * κ_path * δ_gn)) /
              Real.log 2) ≤ m_final →
            ‖refine m_final - η_star‖ ≤
              3 * (1 + 4 * κ_path * M_path) * ε_P + 12 * κ_path * δ_gn) := by
  intro S_d η_star K_multi hL
  obtain ⟨ω_0, κ_path, M_path, r_path, M, K_param, hω0_pos, hω0_le1, hκ_pos, hM_nn, hr_pos, hM,
    hborn, htube, hgal⟩ :=
    rieszND_vacuum_to_highFreq_galerkin_continuation (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX
      Y hY hXsub hT η_star hgood
  refine ⟨ω_0, κ_path, M_path, r_path, M, K_param, hω0_pos, hω0_le1, hκ_pos, hM_nn, hr_pos, hM,
    hborn, htube, ?_⟩
  intro t_seq S_seq K_sel α S_H β S_meas ε_x ε_s δ_gn K N m_stage N_s
    hα hSH hsob_sum hsob_le hN hm hβ hSm hεs_pos hεs_le hδ_gn hNs hεs_bd hδ_bd ε_P hfl hKδ
    g_seq y_seq hstage
  have hεP_nn : 0 ≤ ε_P := by dsimp only [ε_P]; positivity
  have hproj_K : ‖η_star - galerkinLatticeProjND hX hL K η_star‖ ≤ ε_P :=
    norm_sub_galerkinLatticeProjND_le hX hR hXsub hRL η hα hSH hsob_sum hsob_le K
  have hϕ_noise : ∀ j : ℕ, j ≤ M →
      ‖spatialArrayMultiFreqSynthSeqND hL Y hY N_s ε_s y_seq j -
        resolventForwardMap (S_seq j) η_star‖ ≤ δ_gn := by
    intro j hj
    obtain ⟨hg_cont, hg_supp, hg_ae, hs2_sum, hs2_le, hnoise_y⟩ := hstage j hj
    dsimp only [S_seq, S_d, rieszNDFreqScaledSystem] at hg_ae hs2_sum hs2_le
    exact (norm_spatialArrayLepskiiSensorSynthND_sub_resolventForwardMap_ND_le hd
      (fun v => t_seq j * k_v v) θ_v hαr0 hαrd hR hX Y hY hXsub
      hRL η hβ hSm hεs_pos hεs_le hNs hεs_bd (g_seq j) (y_seq j) hg_cont hg_supp hg_ae hs2_sum
      hs2_le hnoise_y).trans hδ_bd
  exact spatialArray_galerkin_abstract_bridge hX hL Y hY S_seq K_sel K_multi η_star y_seq
    (hgal (galerkinLatticeProjND hX hL K) (galerkinLatticeProjND_idem hX hL K)
      (norm_galerkinLatticeProjND_le_one hX hL K) N m_stage
      (spatialArrayMultiFreqSynthSeqND hL Y hY N_s ε_s y_seq) hN hm hεP_nn hδ_gn
      hproj_K hfl hKδ hϕ_noise)

/-- **VACUUM-INITIALIZED 100% PROJECTED FINITE-DIM GALERKIN MULTI-FREQUENCY CONTINUATION ON
LITERAL 3D OUTGOING HELMHOLTZ PDE:** instantiates
`abstract_vacuum_to_highFreq_galerkin_continuation` on `helmholtz3DFreqScaledSystem` together with
`Helmholtz3DBeyondBornPhysicalWavefieldCert` at EVERY frequency `ω ∈ [0, 1]`. -/
theorem helmholtz3D_vacuum_to_highFreq_galerkin_continuation {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) (hθ : ∀ j, ‖θ_v j‖ = 1) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    (η_star : SupportedL2 X hX)
    (hgood : ∀ ω ∈ Set.Icc (0 : ℝ) 1,
      let S_ω := helmholtz3DFreqScaledSystem k_v θ_v hX Y hY hR hXsub ω
      IsUnit (1 - S_ω.G η_star) ∧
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
                3 * (1 + 4 * κ_path * M_path) * ε_P + 12 * κ_path * δ) := by
  intro S_H K_multi
  exact ⟨fun ω hω => helmholtz3DBeyondBornPhysicalWavefieldCert_of_isUnit
      (fun j => ω * k_v j) θ_v hθ hX Y hY hR hXsub (hgood ω hω).1,
    abstract_vacuum_to_highFreq_galerkin_continuation S_H K_multi η_star
      (continuousOnSystem_multiAngleHelmholtz3D_freqScale k_v θ_v hX Y hY hR hXsub id
        continuousOn_id)
      hgood (fun r hr => exists_lowFreq_bornBall_entry_helmholtz3D k_v θ_v hX Y hY hR hXsub hT
        η_star hr)⟩

/-- **Certificate Predicate for 100% Spatial-Point-Sensor-Array-In → 100% Finite-Dim `V_K`-Out,
Vacuum-Initialized, Multi-Frequency Beyond-Born Continuation on 3D Helmholtz:**
packages the uniform tube `(ω_0, κ_path, M_path, r_path, M, K_param)`, automatic low-frequency
Born-ball entry (`‖(S_H ω_0).G‖ * ‖η_*‖ < 1 / 2`), strict `V_K` (`finrank ≤ (2K+1)^3`) membership
and non-resonance at EVERY frequency stage `0 ≤ j ≤ M` with ZERO error accumulation, terminal
two-sided bi-Lipschitz lock, and logarithmic target-frequency convergence floor! -/
def Helmholtz3DSpatialGalerkinMultiFreqCert {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R L : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hL : 0 < L)
    (S_H : ℝ → LippmannSchwingerSystem ℂ (SupportedL2 X hX) (ι → LInfR3 X) (ι → L2R 3))
    (K_multi : (ι → L2R 3) →L[ℂ] SupportedL2 X hX) (η : LInfR3 X) : Prop :=
  let η_star := lInfToSupportedL2ND hX hR hXsub η
  ∃ (ω_0 κ_path M_path r_path : ℝ) (M : ℕ)
    (K_param : ℝ → SupportedL2 X hX → ((ι → L2R 3) →L[ℂ] SupportedL2 X hX)),
    0 < ω_0 ∧ ω_0 ≤ 1 ∧ 0 < κ_path ∧ 0 ≤ M_path ∧ 0 < r_path ∧ 1 ≤ M ∧
    ‖(S_H ω_0).G‖ * ‖η_star‖ < 1 / 2 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ η_bg : SupportedL2 X hX, ‖η_bg - η_star‖ ≤ r_path →
      IsUniformGalerkinDbimTubePoint (S_H t) κ_path M_path r_path η_bg (K_param t η_bg)) ∧
    let t_seq : ℕ → ℝ := fun j => ω_0 + ((j : ℝ) / (M : ℝ)) * (1 - ω_0)
    let S_seq : ℕ → _ := fun j => S_H (t_seq j)
    let K_sel : ℕ → _ := fun j => K_param (t_seq j)
    ∀ {α S_H_norm β S_meas ε_x ε_s δ_gn : ℝ} (K N m_stage N_s : ℕ),
      0 < α → 0 ≤ S_H_norm →
      Summable (fun m : Fin 3 → ℤ =>
        ‖latticeFreqND L m‖ ^ (2 * α) *
          ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) →
      L ^ 3 * ∑' m : Fin 3 → ℤ,
        ‖latticeFreqND L m‖ ^ (2 * α) *
          ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤
            S_H_norm ^ 2 →
      1 ≤ N → 2 ≤ m_stage → (3 : ℝ) / 2 < β → 0 ≤ S_meas →
      0 < ε_s → ε_s ≤ stage2LepskiiThresholdND 3 L β S_meas →
      0 < δ_gn →
      2 * adaptiveLatticeOrder (stage2SensorHorizonND ε_s) + 1 ≤ N_s →
      spatialDFTAliasingConstND 3 β * L ^ (β + (3 : ℝ) / 2) * S_meas / (N_s : ℝ) ^ β +
          L ^ 3 * ε_x ≤ ε_s →
      stage2LepskiiConstND 3 L β S_meas * ε_s ^ (2 * β / (2 * β + (3 : ℝ))) ≤ δ_gn →
      let ε_P : ℝ := L ^ α * S_H_norm / ((K + 1 : ℕ) : ℝ) ^ α
      2 * (1 + 4 * κ_path * M_path) * ε_P + 8 * κ_path * δ_gn ≤ r_path / 4 →
      ‖K_multi‖ * δ_gn ≤ r_path / 8 →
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
        let chain := spatialArrayGalerkinMultiFreqChainND hX hL Y hY S_seq K_sel K_multi
          K N m_stage N_s ε_s y_seq
        let refine := fun m_final =>
          spatialArrayGalerkinMultiFreqFinalRefineND hX hL Y hY S_seq K_sel K_multi
            K N m_stage M m_final N_s ε_s y_seq
        Module.finrank ℂ (galerkinLatticeSubspaceND hX hL K) ≤ (2 * K + 1) ^ 3 ∧
        (∀ j : ℕ, j ≤ M →
          chain j ∈ galerkinLatticeSubspaceND hX hL K ∧
            ‖chain j - η_star‖ ≤ r_path / 2 ∧
            IsUnit (1 - (S_seq j).G (chain j))) ∧
        IsUniformGalerkinDbimTubePoint (S_seq M) κ_path M_path r_path (chain (M - 1))
          (K_sel M (chain (M - 1))) ∧
        (∀ m_final : ℕ, refine m_final ∈ galerkinLatticeSubspaceND hX hL K) ∧
        (∀ m_final : ℕ,
          Nat.ceil (Real.log (r_path / ((1 + 4 * κ_path * M_path) * ε_P + 4 * κ_path * δ_gn)) /
            Real.log 2) ≤ m_final →
          ‖refine m_final - η_star‖ ≤
            3 * (1 + 4 * κ_path * M_path) * ε_P + 12 * κ_path * δ_gn)

/-- Opaque-parameter 3D Helmholtz stage bridge discharging
`Helmholtz3DSpatialGalerkinMultiFreqCert` without unfolding concrete CLMs in the kernel. -/
private theorem helmholtz3D_spatialArray_galerkin_stage_bridge {ι : Type*} [Fintype ι]
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R L : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L)
    (hL : 0 < L)
    (S_H : ℝ → LippmannSchwingerSystem ℂ (SupportedL2 X hX) (ι → LInfR3 X) (ι → L2R 3))
    (K_multi : (ι → L2R 3) →L[ℂ] SupportedL2 X hX)
    (η : LInfR3 X)
    (hvac :
      let η_star := lInfToSupportedL2ND hX hR hXsub η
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
                3 * (1 + 4 * κ_path * M_path) * ε_P + 12 * κ_path * δ))
    (k_v : ι → ℝ) (θ_v : ι → R3)
    (hS_eq : ∀ ω : ℝ, S_H ω = helmholtz3DFreqScaledSystem k_v θ_v hX Y hY hR hXsub ω) :
    Helmholtz3DSpatialGalerkinMultiFreqCert k_v θ_v hX Y hY hR hXsub hL S_H K_multi η := by
  unfold Helmholtz3DSpatialGalerkinMultiFreqCert
  intro η_star
  obtain ⟨ω_0, κ_path, M_path, r_path, M, K_param, hω0_pos, hω0_le1, hκ_pos, hM_nn, hr_pos, hM,
    hborn, htube, hgal⟩ := hvac
  refine ⟨ω_0, κ_path, M_path, r_path, M, K_param, hω0_pos, hω0_le1, hκ_pos, hM_nn, hr_pos, hM,
    hborn, htube, ?_⟩
  intro t_seq S_seq K_sel α S_H_norm β S_meas ε_x ε_s δ_gn K N m_stage N_s
    hα hSH hsob_sum hsob_le hN hm hβ hSm hεs_pos hεs_le hδ_gn hNs hεs_bd hδ_bd ε_P hfl hKδ
    g_seq y_seq hstage
  have hεP_nn : 0 ≤ ε_P := by dsimp only [ε_P]; positivity
  have hproj_K : ‖η_star - galerkinLatticeProjND hX hL K η_star‖ ≤ ε_P :=
    norm_sub_galerkinLatticeProjND_le hX hR hXsub hRL η hα hSH hsob_sum hsob_le K
  have hϕ_noise : ∀ j : ℕ, j ≤ M →
      ‖spatialArrayMultiFreqSynthSeqND hL Y hY N_s ε_s y_seq j -
        resolventForwardMap (S_seq j) η_star‖ ≤ δ_gn := by
    intro j hj
    obtain ⟨hg_cont, hg_supp, hg_ae, hs2_sum, hs2_le, hnoise_y⟩ := hstage j hj
    have hSj : S_seq j = multiAngleHelmholtz3DSystem (fun v => t_seq j * k_v v) θ_v hX Y hY hR
        hXsub := hS_eq (t_seq j)
    rw [hSj] at hg_ae hs2_sum hs2_le ⊢
    exact (norm_spatialArrayLepskiiSensorSynthND_sub_resolventForwardMap_3D_le
      (fun v => t_seq j * k_v v) θ_v hX Y hY hR hXsub hRL η
      hβ hSm hεs_pos hεs_le hNs hεs_bd (g_seq j) (y_seq j) hg_cont hg_supp hg_ae hs2_sum hs2_le
      hnoise_y).trans hδ_bd
  exact spatialArray_galerkin_abstract_bridge hX hL Y hY S_seq K_sel K_multi η_star y_seq
    (hgal (galerkinLatticeProjND hX hL K) (galerkinLatticeProjND_idem hX hL K)
      (norm_galerkinLatticeProjND_le_one hX hL K) N m_stage
      (spatialArrayMultiFreqSynthSeqND hL Y hY N_s ε_s y_seq) hN hm hεP_nn hδ_gn
      hproj_K hfl hKδ hϕ_noise)

/-- **CROWN 3D PHYSICAL THEOREM — LITERAL 3D OUTGOING HELMHOLTZ PDE AT EVERY FREQUENCY `ω ∈ [0, 1]`
+ 100% SPATIAL-POINT-SENSOR-ARRAY-IN → 100% FINITE-DIM `V_K`-OUT, VACUUM-INITIALIZED,
MULTI-FREQUENCY BEYOND-BORN SOLVER:**
combines:
1. `Helmholtz3DBeyondBornPhysicalWavefieldCert` at EVERY `ω ∈ [0, 1]` (Lippmann–Schwinger +
   whole-space distributional 3D Helmholtz PDE + classical exterior 3D Helmholtz PDE + `O(r⁻²)`
   far-field + literal outgoing Sommerfeld radiation);
2. `Helmholtz3DSpatialGalerkinMultiFreqCert`: 100% finite-dimensional `V_K` (`finrank ≤ (2K+1)^3`)
   iterates at EVERY frequency stage `0 ≤ j ≤ M` AND EVERY final refinement step `m_final`, with
   ZERO `Ring.inverse` in Jacobian updates, ZERO Born smallness, ZERO prior guess, ZERO Stage-1
   CGO, ZERO `(β, S_meas)` oracles, and ZERO error accumulation across all `M` stages! -/
theorem helmholtz3D_spatialArray_galerkin_multiFreq_beyondBorn_continuation
    {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) (hθ : ∀ j, ‖θ_v j‖ = 1) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    (η : LInfR3 X)
    (hgood : ∀ ω ∈ Set.Icc (0 : ℝ) 1,
      let S_ω := helmholtz3DFreqScaledSystem k_v θ_v hX Y hY hR hXsub ω
      let η_star := lInfToSupportedL2ND hX hR hXsub η
      IsUnit (1 - S_ω.G η_star) ∧
        ∃ K_ω : (ι → L2R 3) →L[ℂ] SupportedL2 X hX,
          ∀ x : SupportedL2 X hX, K_ω (distortedBornDeriv S_ω η_star x) = x) :
    let S_H := helmholtz3DFreqScaledSystem k_v θ_v hX Y hY hR hXsub
    let η_star := lInfToSupportedL2ND hX hR hXsub η
    let K_multi := multiAnglePapoulisGerchbergCLM hX Y hY hT
    let hL : 0 < L := by linarith only [hR, hRL]
    (∀ ω ∈ Set.Icc (0 : ℝ) 1,
      Helmholtz3DBeyondBornPhysicalWavefieldCert (fun j => ω * k_v j) θ_v hX Y hY hR hXsub
        η_star) ∧
      Helmholtz3DSpatialGalerkinMultiFreqCert k_v θ_v hX Y hY hR hXsub hL S_H K_multi η := by
  intro S_H η_star K_multi hL
  obtain ⟨hpde, hvac⟩ :=
    helmholtz3D_vacuum_to_highFreq_galerkin_continuation k_v θ_v hθ hX Y hY hR hXsub hT η_star
      hgood
  exact ⟨hpde, helmholtz3D_spatialArray_galerkin_stage_bridge hX Y hY hR hXsub hRL hL S_H K_multi
    η hvac k_v θ_v (fun _ => rfl)⟩

end ConcreteSpatialGalerkinMultiFreq

end MathlibExt.Analysis.Scattering.FiniteDimGalerkinMultiFreqContinuationND
