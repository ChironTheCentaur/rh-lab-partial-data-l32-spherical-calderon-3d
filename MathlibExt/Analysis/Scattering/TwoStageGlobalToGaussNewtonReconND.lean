/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND

/-!
# End-to-End Two-Stage Global 2D DFT Real-Sphere → Banach Gauss–Newton Reconstruction (`∀ d ≥ 3`)

Track A Central Spine **Step 17**: closes the algorithmic bridge between:
- **Stage 1 (Global Arbitrary-Contrast Finite-Sample 2D DFT Real-Sphere CGO, Step 16):**
  from ONLY `M₁(δ) · M₂(δ) ≤ C_samp · log(1 / δ)` discrete sensor angles on the real unit sphere
  `S^{d-1}` (with ZERO integrability hypotheses on `A_noisy`, ZERO complex-angle data, and ZERO
  Born smallness assumptions), produces a coarse reconstruction
  `η_coarse := projectToSupportedL2 hX (dftRealSphereClosedFormReconND ...)` in `SupportedL2 X hX`
  satisfying the Mandache-optimal logarithmic accuracy bound
  `‖η_coarse - η_star‖ ≤ C_DFT · (log(1 / δ))^{-(α / (2α + d))}`.
- **Stage 2 (Closed-Form Banach Gauss–Newton Quadratic Refinement, Step 13):**
  whenever `0 < δ ≤ twoStageWarmStartThresholdND ... R_b`, Stage 1 lands **automatically** inside
  the Gauss–Newton contraction basin `‖η_coarse - η_star‖ ≤ R_b / 2`, where closed-form Banach
  Gauss–Newton iterations `lsGaussNewtonIter` crash the error:
  - **Doubly-exponentially** on clean multi-angle data:
    `‖η_n - η_star‖ ≤ ρ₀ · (1 / 2)^{2^n - 1} → 0`;
  - **To the optimal linear noise floor `≤ 5 κ δ_gn`** on noisy multi-angle data
    `‖ϕ_δ - S.forwardMap η_star‖ ≤ δ_gn` in ONLY
    `n = ⌈log₂(ρ₀ / (κ · δ_gn))⌉ = O(log(1 / δ_gn))` closed-form iterations!

## Architecture

1. **Contraction-Preserving Spatial Projection `L²(ℝᵈ) →L[ℂ] SupportedL2 X hX` (`Section 1`):**
   - `projectToSupportedL2`, `projectToSupportedL2_coe`, `norm_projectToSupportedL2_le_one`,
     `projectToSupportedL2_apply_of_mem_supportedL2`, `projectToSupportedL2_contrastExtL2ND`,
     `norm_projectToSupportedL2_sub_lInfToSupportedL2ND_le`.
2. **Abstract Banach Warm-Start Gauss–Newton Refinement & `O(log(1 / δ_gn))` Iteration Complexity
   (`Section 2`):**
   - `half_pow_mul_le_of_ceil_log2`: exact halving-iteration complexity bound.
   - `exists_gaussNewton_warmStart_refinement`: works for ANY initial warm-start `η₀` with
     `‖η₀ - η_star‖ ≤ ρ₀ ≤ R_b / 2` and decouples Stage-2 noise admissibility
     (`4 κ δ_gn ≤ R_b / 2`) completely from Stage-1 residual `ρ₀`.
3. **Explicit Closed-Form Warm-Start Threshold, End-to-End Two-Stage Algorithm & Capstone
   (`∀ d ≥ 3`, `Section 3`):**
   - `twoStageWarmStartThresholdND`, `twoStageWarmStartThresholdND_pos`,
     `dftReconLogConstND_nonneg`, `dftReconLogConstND_mul_rpow_le_half_Rb`.
   - `twoStageDFTGaussNewtonReconND`: explicit closed-form two-stage reconstructor
     `Stage 1 (2D DFT + P_X) ∘ Stage 2 (n-step Banach Gauss–Newton)`.
   - `twoStage_dft_to_gaussNewton_endToEnd_ND`: flagship end-to-end theorem proving sample
     complexity, automatic basin capture, clean doubly-exponential acceleration, and noisy
     `O(log(1 / δ_gn))`-iteration optimal-linear `5 κ δ_gn` recovery for every `d ≥ 3`.
   - `twoStage_global_nonlinear_diffraction_tomography_capstone_ND`: unifies the two-stage solver
     with limited-aperture stability (Step 14), Mandache no-Hölder optimality (Step 8), and
     unbounded physical far-field condition number (Step 11).
-/

@[expose] public section

namespace MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND

open MeasureTheory Filter Topology Set
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND
open MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND
open MathlibExt.Analysis.Scattering.QuantitativeUniqueContinuationND
open MathlibExt.Analysis.Scattering.LimitedApertureRealSphereContinuationND
open MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND
open MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND
open MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND
open scoped FourierTransform

/-!
## Section 1: Contraction-Preserving Projection `L²(ℝᵈ) →L[ℂ] SupportedL2 X hX`
-/

section SupportedL2Projection

/-- **Contraction-Preserving Orthogonal Projection `P_X : L²(ℝᵈ) →L[ℂ] SupportedL2 X hX`:**
maps any ambient `L²(ℝᵈ)` reconstruction (such as Stage 1's 2D DFT real-sphere CGO estimator) onto
the closed Banach subspace `SupportedL2 X hX` of `X`-supported contrasts without increasing `L²`
error. -/
noncomputable def projectToSupportedL2 {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X) :
    L2R d →L[ℂ] SupportedL2 X hX :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨spatialProj X hX f, (mem_supportedL2_iff X hX _).mpr <| by
          have hidem := congrArg (fun A : L2R d →L[ℂ] L2R d => A f) (spatialProj_mul_self X hX)
          simpa [mul_apply_eq_comp] using hidem⟩
      map_add' := fun f g => Subtype.ext ((spatialProj X hX).map_add f g)
      map_smul' := fun c f => Subtype.ext ((spatialProj X hX).map_smul c f) }
    1
    (fun f => by
      change ‖spatialProj X hX f‖ ≤ 1 * ‖f‖
      exact ((spatialProj X hX).le_opNorm f).trans
        (mul_le_mul_of_nonneg_right (norm_spatialProj_le_one X hX) (norm_nonneg f)))

@[simp]
theorem projectToSupportedL2_coe {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X) (f : L2R d) :
    ((projectToSupportedL2 hX f : SupportedL2 X hX) : L2R d) = spatialProj X hX f := rfl

theorem norm_projectToSupportedL2_le_one {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X) :
    ‖projectToSupportedL2 hX‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem projectToSupportedL2_apply_of_mem_supportedL2 {d : ℕ} {X : Set (Rd d)}
    (hX : MeasurableSet X) (η : SupportedL2 X hX) :
    projectToSupportedL2 hX (η : L2R d) = η :=
  Subtype.ext (spatialProj_apply_of_mem_supportedL2 X hX η)

theorem projectToSupportedL2_contrastExtL2ND {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (η : LInfRd d X) :
    projectToSupportedL2 hX (contrastExtL2ND hX hR hXsub η) =
      lInfToSupportedL2ND hX hR hXsub η :=
  Subtype.ext (spatialProj_contrastExtL2ND hX hR hXsub η)

/-- **Contraction-Preserving Stage-1 → Stage-2 Error Transfer:**
projecting any ambient `u ∈ L²(ℝᵈ)` onto `SupportedL2 X hX` never increases its `L²` distance to
the true `X`-supported contrast `lInfToSupportedL2ND η`. -/
theorem norm_projectToSupportedL2_sub_lInfToSupportedL2ND_le {d : ℕ} {X : Set (Rd d)}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (u : L2R d) (η : LInfRd d X) :
    ‖projectToSupportedL2 hX u - lInfToSupportedL2ND hX hR hXsub η‖ ≤
      ‖u - contrastExtL2ND hX hR hXsub η‖ := by
  rw [← projectToSupportedL2_contrastExtL2ND hX hR hXsub η, ← map_sub]
  calc ‖projectToSupportedL2 hX (u - contrastExtL2ND hX hR hXsub η)‖
      ≤ ‖projectToSupportedL2 hX‖ * ‖u - contrastExtL2ND hX hR hXsub η‖ :=
        (projectToSupportedL2 hX).le_opNorm _
    _ ≤ 1 * ‖u - contrastExtL2ND hX hR hXsub η‖ :=
        mul_le_mul_of_nonneg_right (norm_projectToSupportedL2_le_one hX) (norm_nonneg _)
    _ = ‖u - contrastExtL2ND hX hR hXsub η‖ := one_mul _

end SupportedL2Projection

/-!
## Section 2: Abstract Banach Warm-Start Gauss–Newton Refinement & `O(log(1/δ_gn))` Complexity
-/

section AbstractWarmStartRefinement

variable {𝕜 E U F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Exact Halving-Iteration Complexity Lemma:**
for any initial residual `ρ₀ ≥ 0` and target floor `c > 0`, after at least
`⌈log(ρ₀ / c) / log 2⌉` halving steps, `(1 / 2)^n · ρ₀ ≤ c`. -/
theorem half_pow_mul_le_of_ceil_log2 {ρ₀ c : ℝ} (hρ₀ : 0 ≤ ρ₀) (hc : 0 < c) {n : ℕ}
    (hn : Nat.ceil (Real.log (ρ₀ / c) / Real.log 2) ≤ n) :
    (1 / 2 : ℝ) ^ n * ρ₀ ≤ c := by
  rcases hρ₀.eq_or_lt with rfl | hρ_pos
  · simp [hc.le]
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv_pos : 0 < ρ₀ / c := div_pos hρ_pos hc
    have hceil_le : Real.log (ρ₀ / c) / Real.log 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
    have hlog_le : Real.log (ρ₀ / c) ≤ (n : ℝ) * Real.log 2 :=
      (div_le_iff₀ hlog2_pos).mp hceil_le
    have hexp : ρ₀ / c ≤ (2 : ℝ) ^ n := by
      calc ρ₀ / c = Real.exp (Real.log (ρ₀ / c)) := (Real.exp_log hdiv_pos).symm
        _ ≤ Real.exp ((n : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hlog_le
        _ = (2 : ℝ) ^ n := by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hρ_le : ρ₀ ≤ c * (2 : ℝ) ^ n := by
      have h1 := (div_le_iff₀ hc).mp hexp
      linarith
    calc (1 / 2 : ℝ) ^ n * ρ₀
        ≤ (1 / 2 : ℝ) ^ n * (c * (2 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left hρ_le (by positivity)
      _ = c * ((1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n) := by ring
      _ = c * ((1 / 2 : ℝ) * 2) ^ n := by rw [← mul_pow]
      _ = c := by norm_num

/-- **Abstract Warm-Start Banach Gauss–Newton Refinement & `O(log(1/δ_gn))` Optimal-Linear Floor:**
on ANY Banach `LippmannSchwingerSystem` with bounded left inverse `K` (`‖K‖ ≤ κ`, `0 < κ`), there
exists an explicit basin radius `R_b > 0` such that from ANY warm-start `η₀` satisfying
`‖η₀ - η_star‖ ≤ ρ₀ ≤ R_b / 2` (and `‖η_star‖ ≤ R_b / 2`):
1. **Clean Doubly-Exponential Refinement:**
   `‖η_n - η_star‖ ≤ ρ₀ · (1 / 2)^{2^n - 1}` for all `n : ℕ`, and `η_n → η_star`.
2. **Noisy Linear Contraction & Optimal Linear Floor `5 κ δ_gn`:**
   for EVERY `0 ≤ δ_gn` with `4 κ δ_gn ≤ R_b / 2` and `‖ϕ_δ - S.forwardMap η_star‖ ≤ δ_gn`,
   `‖η_n - η_star‖ ≤ (1 / 2)^n · ρ₀ + 4 κ δ_gn` for all `n`, AND when `0 < δ_gn`, for every
   `n ≥ ⌈log₂(ρ₀ / (κ δ_gn))⌉`, **`‖η_n - η_star‖ ≤ 5 κ δ_gn`**! -/
theorem exists_gaussNewton_warmStart_refinement [CompleteSpace E] [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    (hleft : ∀ x : E, K (S.firstBorn x) = x) {κ : ℝ} (hκ_pos : 0 < κ) (hK_le : ‖K‖ ≤ κ) :
    ∃ R_b : ℝ, 0 < R_b ∧
      ∀ (η_star η₀ : E) (ρ₀ : ℝ),
        ‖η_star‖ ≤ R_b / 2 → ‖η₀ - η_star‖ ≤ ρ₀ → ρ₀ ≤ R_b / 2 →
        ((∀ n : ℕ, ‖lsGaussNewtonIter S K (S.forwardMap η_star) η₀ n - η_star‖ ≤
            ρ₀ * (1 / 2 : ℝ) ^ (2 ^ n - 1)) ∧
          Tendsto (lsGaussNewtonIter S K (S.forwardMap η_star) η₀) atTop (𝓝 η_star)) ∧
        (∀ (ϕ_δ : F) (δ_gn : ℝ), 0 ≤ δ_gn → 4 * κ * δ_gn ≤ R_b / 2 →
          ‖ϕ_δ - S.forwardMap η_star‖ ≤ δ_gn →
          (∀ n : ℕ, ‖lsGaussNewtonIter S K ϕ_δ η₀ n - η_star‖ ≤
            (1 / 2 : ℝ) ^ n * ρ₀ + 4 * κ * δ_gn) ∧
          (0 < δ_gn → ∀ n : ℕ,
            Nat.ceil (Real.log (ρ₀ / (κ * δ_gn)) / Real.log 2) ≤ n →
            ‖lsGaussNewtonIter S K ϕ_δ η₀ n - η_star‖ ≤ 5 * κ * δ_gn)) := by
  obtain ⟨R_b, hRb_pos, hθ_le, hβ_le, hQR_le⟩ := exists_gaussNewton_basin_radius S K
  have hθ : ‖S.G‖ * R_b < 1 := by linarith
  have hβ : ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 / (1 - ‖S.G‖ * R_b) ^ 2) < 1 := by linarith
  set θ_b := ‖S.G‖ * R_b
  set β_b := ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 / (1 - θ_b) ^ 2)
  set L_inv := ‖K‖ / (1 - β_b)
  set Q := L_inv * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / (1 - θ_b) ^ 3)
  have hQ_nn : 0 ≤ Q := by dsimp only [Q, L_inv]; positivity
  have hL_le : 2 * L_inv ≤ 4 * κ := by
    have h1β : (1 / 2 : ℝ) ≤ 1 - β_b := by linarith
    have hinv : L_inv ≤ 2 * ‖K‖ := by
      dsimp only [L_inv]
      rw [div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg K]
    linarith
  refine ⟨R_b, hRb_pos, fun η_star η₀ ρ₀ hη hinit hρ_le => ⟨?_, ?_⟩⟩
  · have hρ_nn : 0 ≤ ρ₀ := (norm_nonneg (η₀ - η_star)).trans hinit
    have hball : ‖η_star‖ + ‖η₀ - η_star‖ ≤ R_b := by linarith
    have hq_le : Q * ‖η₀ - η_star‖ ≤ 1 / 2 := by
      calc Q * ‖η₀ - η_star‖ ≤ Q * R_b := mul_le_mul_of_nonneg_left (by linarith) hQ_nn
        _ ≤ 1 / 2 := hQR_le
    have hq : Q * ‖η₀ - η_star‖ < 1 := by linarith
    refine ⟨fun n => ?_, tendsto_lsGaussNewtonIter_clean S K hleft hθ hβ hball hq⟩
    have hclean := (norm_lsGaussNewtonIter_clean_quadratic_le S K hleft hθ hβ hball hq n).1
    have hpow : (Q * ‖η₀ - η_star‖) ^ (2 ^ n - 1) ≤ (1 / 2 : ℝ) ^ (2 ^ n - 1) :=
      pow_le_pow_left₀ (mul_nonneg hQ_nn (norm_nonneg _)) hq_le _
    exact hclean.trans (mul_le_mul hinit hpow (pow_nonneg (mul_nonneg hQ_nn (norm_nonneg _)) _)
      hρ_nn)
  · intro ϕ_δ δ_gn hδ_gn hδ_bas hnoise
    have hρ_nn : 0 ≤ ρ₀ := (norm_nonneg (η₀ - η_star)).trans hinit
    have hQρ : Q * (R_b / 2) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (by linarith : R_b / 2 ≤ R_b) hQ_nn).trans hQR_le
    have hnb : 2 * L_inv * δ_gn ≤ R_b / 2 :=
      (mul_le_mul_of_nonneg_right hL_le hδ_gn).trans hδ_bas
    have hrate : ∀ n : ℕ, ‖lsGaussNewtonIter S K ϕ_δ η₀ n - η_star‖ ≤
        (1 / 2 : ℝ) ^ n * ρ₀ + 4 * κ * δ_gn := fun n => by
      have hnoisy := (norm_lsGaussNewtonIter_noisy_le S K hleft hθ hβ hδ_gn
        (by linarith : ‖η_star‖ + R_b / 2 ≤ R_b) (hinit.trans hρ_le) hQρ hnb hnoise n).1
      have hterm1 : (1 / 2 : ℝ) ^ n * ‖η₀ - η_star‖ ≤ (1 / 2 : ℝ) ^ n * ρ₀ :=
        mul_le_mul_of_nonneg_left hinit (by positivity)
      have hterm2 : 2 * L_inv * δ_gn ≤ 4 * κ * δ_gn :=
        mul_le_mul_of_nonneg_right hL_le hδ_gn
      exact hnoisy.trans (add_le_add hterm1 hterm2)
    refine ⟨hrate, fun hδ_pos n hn => ?_⟩
    have hhalf := half_pow_mul_le_of_ceil_log2 hρ_nn (mul_pos hκ_pos hδ_pos) hn
    linarith [hrate n]

end AbstractWarmStartRefinement

/-!
## Section 3: Closed-Form Two-Stage 2D DFT → Gauss–Newton Algorithm & Flagship Theorem (`∀ d ≥ 3`)
-/

section TwoStageEndToEndND

/-- Nonnegativity of the finite-sample 2D DFT logarithmic reconstruction constant `C_DFT`. -/
theorem dftReconLogConstND_nonneg {d : ℕ} (X : Set (Rd d)) {R k L M_η α S_H : ℝ}
    (hR : 0 < R) (hk : k ≠ 0) (hRL : 2 * R < L) (hM_η : 0 ≤ M_η) (hSH : 0 ≤ S_H) :
    0 ≤ dftReconLogConstND d X R k L M_η α S_H := by
  unfold dftReconLogConstND
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  have hL : 0 < L := by linarith
  have hc_pos : 0 < realSphereReconRateConst R k := by
    unfold realSphereReconRateConst; positivity
  have hs_pos : 0 < max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi :=
    lt_of_lt_of_le Real.pi_pos (le_max_right _ _)
  have hCamp : 0 ≤ k ^ 2 * Real.sqrt (volume X).toReal * M_η *
      (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d)) := by positivity
  have hCF : 0 ≤ (k ^ 2)⁻¹ * (1 / (realSphereReconRateConst R k *
        max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi) + 18 *
        (k ^ 2 * Real.sqrt (volume X).toReal * M_η *
          (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d)))) +
      L ^ (d + 1) * k ^ 2 * M_η ^ 2 / Real.pi := by positivity
  exact mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)

/-- **Explicit Closed-Form Stage-1 → Stage-2 Warm-Start Noise Threshold `δ_warm > 0`:**
below this noise level, Stage 1's finite-sample 2D DFT real-sphere CGO reconstructor
automatically lands inside the Stage-2 Banach Gauss–Newton basin `‖η_coarse - η_star‖ ≤ R_b / 2`. -/
noncomputable def twoStageWarmStartThresholdND (d : ℕ) (X : Set (Rd d))
    (R k L M_η α S_H R_b : ℝ) : ℝ :=
  min (realSphereReconLogThresholdND R k L M_η)
    (Real.exp (-((max 1 (2 * dftReconLogConstND d X R k L M_η α S_H / R_b)) ^
      ((2 * α + (d : ℝ)) / α))))

theorem twoStageWarmStartThresholdND_pos (d : ℕ) (X : Set (Rd d))
    (R k L M_η α S_H R_b : ℝ) :
    0 < twoStageWarmStartThresholdND d X R k L M_η α S_H R_b :=
  lt_min realSphereReconLogThresholdND_pos (Real.exp_pos _)

/-- **Automatic Gauss–Newton Basin Capture Bound:**
for every `0 < δ ≤ twoStageWarmStartThresholdND d X R k L M_η α S_H R_b`, Stage 1's logarithmic
error bound satisfies `C_DFT · (log(1 / δ))^{-(α / (2α + d))} ≤ R_b / 2`! -/
theorem dftReconLogConstND_mul_rpow_le_half_Rb {d : ℕ} (X : Set (Rd d))
    {R k L M_η α S_H R_b δ : ℝ} (hR : 0 < R) (hk : k ≠ 0) (hRL : 2 * R < L)
    (hM_η : 0 ≤ M_η) (hα : 0 < α) (hSH : 0 ≤ S_H) (hRb : 0 < R_b) (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ twoStageWarmStartThresholdND d X R k L M_η α S_H R_b) :
    dftReconLogConstND d X R k L M_η α S_H *
      (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ)))) ≤ R_b / 2 := by
  set C := dftReconLogConstND d X R k L M_η α S_H
  have hC_nn : 0 ≤ C := dftReconLogConstND_nonneg X hR hk hRL hM_η hSH
  set A := max 1 (2 * C / R_b)
  have hA_ge1 : 1 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := lt_of_lt_of_le one_pos hA_ge1
  have hA_ge_ratio : 2 * C / R_b ≤ A := le_max_right _ _
  set p := α / (2 * α + (d : ℝ))
  have hden_pos : 0 < 2 * α + (d : ℝ) := by positivity
  have hp_pos : 0 < p := div_pos hα hden_pos
  have hδ_exp : δ ≤ Real.exp (-(A ^ ((2 * α + (d : ℝ)) / α))) :=
    hδ_le.trans (min_le_right _ _)
  have hlog_ge : A ^ ((2 * α + (d : ℝ)) / α) ≤ Real.log (1 / δ) := by
    have h1 := Real.log_le_log hδ_pos hδ_exp
    rw [Real.log_exp] at h1
    rw [one_div, Real.log_inv]
    linarith
  have hApow_ge1 : (1 : ℝ) ≤ A ^ ((2 * α + (d : ℝ)) / α) :=
    Real.one_le_rpow hA_ge1 (by positivity)
  have hlog_pos : 0 < Real.log (1 / δ) := lt_of_lt_of_le one_pos (hApow_ge1.trans hlog_ge)
  have hA_le_rpow : A ≤ (Real.log (1 / δ)) ^ p := by
    have hpow := Real.rpow_le_rpow (by positivity) hlog_ge hp_pos.le
    rw [← Real.rpow_mul hA_pos.le] at hpow
    have hexp_one : (2 * α + (d : ℝ)) / α * p = 1 := by
      dsimp only [p]
      field_simp [hα.ne', hden_pos.ne']
    rw [hexp_one, Real.rpow_one] at hpow
    exact hpow
  have hneg_rpow_le : (Real.log (1 / δ)) ^ (-p) ≤ A⁻¹ := by
    rw [Real.rpow_neg hlog_pos.le]
    exact inv_anti₀ hA_pos hA_le_rpow
  have hC_div_A : C * A⁻¹ ≤ R_b / 2 := by
    have h2C : 2 * C ≤ A * R_b := (div_le_iff₀ hRb).mp hA_ge_ratio
    have hmul : C ≤ (R_b / 2) * A := by linarith
    calc C * A⁻¹ ≤ ((R_b / 2) * A) * A⁻¹ :=
          mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hA_pos.le)
      _ = R_b / 2 := by field_simp [hA_pos.ne']
  calc C * (Real.log (1 / δ)) ^ (-p)
      ≤ C * A⁻¹ := mul_le_mul_of_nonneg_left hneg_rpow_le hC_nn
    _ ≤ R_b / 2 := hC_div_A

/-- **EXPLICIT CLOSED-FORM TWO-STAGE RECONSTRUCTION OPERATOR (`∀ d ≥ 3`):**
1. **Stage 1 (Global Discrete 2D DFT Real-Sphere CGO + Spatial Projection):**
   computes `η_coarse := projectToSupportedL2 hX (dftRealSphereClosedFormReconND ...)` from ONLY
   `O(log(1 / δ))` discrete sensor samples on `S^{d-1}`;
2. **Stage 2 (`n`-Step Closed-Form Banach Gauss–Newton Refinement):**
   runs `lsGaussNewtonIter` initialized at `η_coarse` on the multi-angle FUP-regularized
   Riesz–Helmholtz system `multiAngleRieszNDSystem` with Papoulis–Gerchberg left inverse
   `multiAnglePapoulisGerchbergCLMND`. -/
noncomputable def twoStageDFTGaussNewtonReconND {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    (k s ρ : ℝ) (N₁ N₂ : ℕ) (A_noisy : Rd d → ℝ → ℝ → ℂ)
    (hmem : MemLp ((Metric.closedBall (0 : Rd d) ρ).indicator
      (dftRealSphereFourierEstND hd k s N₁ N₂ A_noisy)) 2 (volume : Measure (Rd d)))
    (ϕ_data : ι → L2R d) (n : ℕ) : SupportedL2 X hX :=
  let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
  let K := multiAnglePapoulisGerchbergCLMND hX Y hY hT
  let η_coarse := projectToSupportedL2 hX (dftRealSphereClosedFormReconND hd k s ρ N₁ N₂ A_noisy
    hmem)
  lsGaussNewtonIter S K ϕ_data η_coarse n

/-- **FLAGSHIP END-TO-END TWO-STAGE GLOBAL 2D DFT → BANACH GAUSS–NEWTON THEOREM (`∀ d ≥ 3`):**
for EVERY dimension `d ≥ 3`, EVERY nonempty finite FUP-regularized multi-angle sensor array
`[Fintype ι] [Nonempty ι]`, and EVERY nonzero wavenumber `k ≠ 0`, there exists a strictly positive
Gauss–Newton basin radius `R_b > 0` with explicit warm-start noise threshold `δ_warm > 0` such that
for EVERY `H^α` scatterer `η ∈ L^∞(X) ∩ H^α(ℝᵈ)` with `‖η‖ ≤ M_η` and
`‖lInfToSupportedL2ND η‖ ≤ R_b / 2`, and EVERY Stage-1 noise `0 < δ ≤ δ_warm` with arbitrary
discrete real-sphere measurements `A_noisy` (ZERO integrability hypotheses!):
1. **Stage-1 `O(log(1 / δ))` Sample Complexity:** total discrete sensor count satisfies
   `M₁(δ) · M₂(δ) ≤ C_samp · log(1 / δ)`.
2. **Stage-1 Automatic Basin Capture:** `η_coarse := twoStageDFTGaussNewtonReconND ... 0` lands
   strictly inside the Stage-2 quadratic basin `‖η_coarse - η_star‖ ≤ ρ₀ ≤ R_b / 2`, where
   `ρ₀ := C_DFT · (log(1 / δ))^{-(α / (2α + d))}`.
3. **Stage-2 Clean Doubly-Exponential Acceleration:**
   `‖twoStageDFTGaussNewtonReconND ... (S.forwardMap η_star) n - η_star‖ ≤ ρ₀ · (1 / 2)^{2^n - 1}`
   for all `n : ℕ`, converging to `η_star` as `n → ∞`.
4. **Stage-2 Noisy Linear Contraction & Optimal `5 κ δ_gn` Floor in `O(log(1 / δ_gn))` Steps:**
   for EVERY noisy multi-angle measurement `ϕ_δ` with `‖ϕ_δ - S.forwardMap η_star‖ ≤ δ_gn` and
   `4 κ δ_gn ≤ R_b / 2` (`κ := √|ι| (1 - α_fup)⁻¹`):
   - `‖η_n - η_star‖ ≤ (1 / 2)^n · ρ₀ + 4 κ δ_gn` for all `n : ℕ`, AND
   - whenever `0 < δ_gn` and `n ≥ ⌈log₂(ρ₀ / (κ δ_gn))⌉`, **`‖η_n - η_star‖ ≤ 5 κ δ_gn`**! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem twoStage_dft_to_gaussNewton_endToEnd_ND {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {M_η α S_H : ℝ} (hM_η : 0 ≤ M_η) (hα : 0 < α) (hSH : 0 ≤ S_H) :
    let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
    let κ := Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹
    ∃ R_b : ℝ, 0 < R_b ∧
      0 < twoStageWarmStartThresholdND d X R k L M_η α S_H R_b ∧
      ∀ (η : LInfRd d X), ‖η‖ ≤ M_η →
        ‖lInfToSupportedL2ND hX hR hXsub η‖ ≤ R_b / 2 →
        Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2) volume →
        (∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2 ≤ S_H ^ 2) →
        ∀ {δ : ℝ}, 0 < δ → δ ≤ twoStageWarmStartThresholdND d X R k L M_η α S_H R_b →
        ∀ (A_noisy : Rd d → ℝ → ℝ → ℂ),
          AEStronglyMeasurable
            (dftRealSphereFourierEstND hd k (realSphereReconScaleND R k δ)
              (realSphereReconOrder1ND R k δ) (realSphereReconOrder2ND R k δ) A_noisy) volume →
          (∀ (hs : 0 < realSphereReconScaleND R k δ),
            ∀ ζ ∈ Metric.closedBall (0 : Rd d) (realSphereReconCutoffND d R k α δ),
            ∀ j ∈ Finset.range (dftGrid1ND R k δ), ∀ ℓ ∈ Finset.range (dftGrid2ND R k δ),
              ‖A_noisy ζ (dftNode (dftGrid1ND R k δ) j) (dftNode (dftGrid2ND R k δ) ℓ) -
                scatteringAmpRealND k η
                  (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k η hs hRL)
                  (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ))
                    (dftNode (dftGrid1ND R k δ) j) (dftNode (dftGrid2ND R k δ) ℓ))‖ ≤ δ) →
          let s := realSphereReconScaleND R k δ
          let N₁ := realSphereReconOrder1ND R k δ
          let N₂ := realSphereReconOrder2ND R k δ
          let ρ := realSphereReconCutoffND d R k α δ
          let ρ₀ := dftReconLogConstND d X R k L M_η α S_H *
            (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ))))
          let η_star := lInfToSupportedL2ND hX hR hXsub η
          ((dftGrid1ND R k δ * dftGrid2ND R k δ : ℕ) : ℝ) ≤
            dftSampleComplexityConstND R k * Real.log (1 / δ) ∧
          ∃ hmem : MemLp ((Metric.closedBall (0 : Rd d) ρ).indicator
              (dftRealSphereFourierEstND hd k s N₁ N₂ A_noisy)) 2 (volume : Measure (Rd d)),
            (‖twoStageDFTGaussNewtonReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
                (hnorm.trans_lt hα1) k s ρ N₁ N₂ A_noisy hmem (S.forwardMap η_star) 0 -
                η_star‖ ≤ ρ₀ ∧ ρ₀ ≤ R_b / 2) ∧
            ((∀ n : ℕ,
                ‖twoStageDFTGaussNewtonReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
                  (hnorm.trans_lt hα1) k s ρ N₁ N₂ A_noisy hmem (S.forwardMap η_star) n -
                  η_star‖ ≤ ρ₀ * (1 / 2 : ℝ) ^ (2 ^ n - 1)) ∧
              Tendsto (twoStageDFTGaussNewtonReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
                (hnorm.trans_lt hα1) k s ρ N₁ N₂ A_noisy hmem (S.forwardMap η_star))
                atTop (𝓝 η_star)) ∧
            (∀ (ϕ_δ : ι → L2R d) (δ_gn : ℝ),
              0 ≤ δ_gn → 4 * κ * δ_gn ≤ R_b / 2 →
              ‖ϕ_δ - S.forwardMap η_star‖ ≤ δ_gn →
              (∀ n : ℕ,
                ‖twoStageDFTGaussNewtonReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
                  (hnorm.trans_lt hα1) k s ρ N₁ N₂ A_noisy hmem ϕ_δ n - η_star‖ ≤
                  (1 / 2 : ℝ) ^ n * ρ₀ + 4 * κ * δ_gn) ∧
              (0 < δ_gn → ∀ n : ℕ,
                Nat.ceil (Real.log (ρ₀ / (κ * δ_gn)) / Real.log 2) ≤ n →
                ‖twoStageDFTGaussNewtonReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
                  (hnorm.trans_lt hα1) k s ρ N₁ N₂ A_noisy hmem ϕ_δ n - η_star‖ ≤
                  5 * κ * δ_gn)) := by
  intro S κ
  have hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1 :=
    hnorm.trans_lt hα1
  let K := multiAnglePapoulisGerchbergCLMND hX Y hY hT
  have hleft : ∀ x : SupportedL2 X hX, K (S.firstBorn x) = x :=
    multiAnglePapoulisGerchbergCLMND_leftInverse (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY
      hXsub hT
  have hK_le : ‖K‖ ≤ κ := norm_multiAnglePapoulisGerchbergCLMND_le hX Y hY hnorm hα1
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have h1m : 0 < 1 - α_fup := sub_pos.mpr hα1
    positivity
  obtain ⟨R_b, hRb_pos, hwarm⟩ := exists_gaussNewton_warmStart_refinement S K hleft hκ_pos hK_le
  refine ⟨R_b, hRb_pos, twoStageWarmStartThresholdND_pos d X R k L M_η α S_H R_b, ?_⟩
  intro η hη hη_bas hsob_int hsob_le δ hδ_pos hδ_warm A_noisy hF_meas hnoise s N₁ N₂ ρ ρ₀ η_star
  have hδ_stage1 : δ ≤ realSphereReconLogThresholdND R k L M_η := hδ_warm.trans (min_le_left _ _)
  obtain ⟨hsamp, hmem, hstage1_L2⟩ := dftRealSphereClosedFormReconND_log_rate hd hX hR hXsub hk hRL
    η hM_η hη hα hSH hsob_int hsob_le hδ_pos hδ_stage1 A_noisy hF_meas hnoise
  have hρ₀_le : ρ₀ ≤ R_b / 2 :=
    dftReconLogConstND_mul_rpow_le_half_Rb X hR hk hRL hM_η hα hSH hRb_pos hδ_pos hδ_warm
  set η_coarse : SupportedL2 X hX :=
    projectToSupportedL2 hX (dftRealSphereClosedFormReconND hd k s ρ N₁ N₂ A_noisy hmem)
  have hcoarse_err : ‖η_coarse - η_star‖ ≤ ρ₀ :=
    (norm_projectToSupportedL2_sub_lInfToSupportedL2ND_le hX hR hXsub _ η).trans hstage1_L2
  have hgn := hwarm η_star η_coarse ρ₀ hη_bas hcoarse_err hρ₀_le
  refine ⟨hsamp, hmem, ⟨?_, hρ₀_le⟩, hgn.1, hgn.2⟩
  simpa only [twoStageDFTGaussNewtonReconND, lsGaussNewtonIter_zero] using hcoarse_err

/-- **TRACK A STEP 17 CAPSTONE — COMPLETE TWO-STAGE FINITE-SAMPLE 2D DFT → BANACH GAUSS–NEWTON
ALGORITHM + LIMITED-APERTURE STABILITY + MANDACHE & CONDITION-NUMBER OPTIMALITY (`∀ d ≥ 3`):**
unifies in every spatial dimension `d ≥ 3`:
1. **End-to-End Two-Stage Algorithm (Step 17):** `O(log(1 / δ))` real-sphere DFT samples →
   automatic Gauss–Newton basin capture → doubly-exponential clean recovery `O((1/2)^{2^n - 1})` →
   optimal linear noisy floor `5 κ δ_gn` in `⌈log₂(ρ₀ / (κ δ_gn))⌉` iterations.
2. **Zero-Noise Convergence of Stage 1 (Step 16):** `C_DFT · (log(1 / δ))^{-(α / (2α + d))} → 0`.
3. **Arbitrary Limited-Aperture Real-Patch Stability (Step 14):** `O((log(1 / δ_p))^{-(α/(2α+d))})`
   stability from any nonempty rectangular patch `[φ₁, φ₂] × [θ₁, θ₂] ⊂ S^{d-1}`.
4. **Sharp Lower Bounds (Steps 8 & 11):** Mandache impossibility of any Hölder reconstruction AND
   unbounded physical `S^{d-1} × S^{d-1}` far-field condition number. -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem twoStage_global_nonlinear_diffraction_tomography_capstone_ND {d : ℕ} {ι : Type*}
    [Fintype ι] [Nonempty ι] (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {M_η α S_H : ℝ} (hM_η : 0 ≤ M_η) (hα : 0 < α) (hSH : 0 ≤ S_H)
    {φ₁ φ₂ θ₁ θ₂ : ℝ} (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) :
    let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
    let κ := Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹
    -- (I) End-to-End Two-Stage Finite-Sample 2D DFT -> Banach Gauss-Newton Algorithm
    (∃ R_b : ℝ, 0 < R_b ∧
      0 < twoStageWarmStartThresholdND d X R k L M_η α S_H R_b ∧
      ∀ (η : LInfRd d X), ‖η‖ ≤ M_η →
        ‖lInfToSupportedL2ND hX hR hXsub η‖ ≤ R_b / 2 →
        Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2) volume →
        (∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2 ≤ S_H ^ 2) →
        ∀ {δ : ℝ}, 0 < δ → δ ≤ twoStageWarmStartThresholdND d X R k L M_η α S_H R_b →
        ∀ (A_noisy : Rd d → ℝ → ℝ → ℂ),
          AEStronglyMeasurable
            (dftRealSphereFourierEstND hd k (realSphereReconScaleND R k δ)
              (realSphereReconOrder1ND R k δ) (realSphereReconOrder2ND R k δ) A_noisy) volume →
          (∀ (hs : 0 < realSphereReconScaleND R k δ),
            ∀ ζ ∈ Metric.closedBall (0 : Rd d) (realSphereReconCutoffND d R k α δ),
            ∀ j ∈ Finset.range (dftGrid1ND R k δ), ∀ ℓ ∈ Finset.range (dftGrid2ND R k δ),
              ‖A_noisy ζ (dftNode (dftGrid1ND R k δ) j) (dftNode (dftGrid2ND R k δ) ℓ) -
                scatteringAmpRealND k η
                  (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k η hs hRL)
                  (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ))
                    (dftNode (dftGrid1ND R k δ) j) (dftNode (dftGrid2ND R k δ) ℓ))‖ ≤ δ) →
          let s := realSphereReconScaleND R k δ
          let N₁ := realSphereReconOrder1ND R k δ
          let N₂ := realSphereReconOrder2ND R k δ
          let ρ := realSphereReconCutoffND d R k α δ
          let ρ₀ := dftReconLogConstND d X R k L M_η α S_H *
            (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ))))
          let η_star := lInfToSupportedL2ND hX hR hXsub η
          ((dftGrid1ND R k δ * dftGrid2ND R k δ : ℕ) : ℝ) ≤
            dftSampleComplexityConstND R k * Real.log (1 / δ) ∧
          ∃ hmem : MemLp ((Metric.closedBall (0 : Rd d) ρ).indicator
              (dftRealSphereFourierEstND hd k s N₁ N₂ A_noisy)) 2 (volume : Measure (Rd d)),
            (‖twoStageDFTGaussNewtonReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
                (hnorm.trans_lt hα1) k s ρ N₁ N₂ A_noisy hmem (S.forwardMap η_star) 0 -
                η_star‖ ≤ ρ₀ ∧ ρ₀ ≤ R_b / 2) ∧
            ((∀ n : ℕ,
                ‖twoStageDFTGaussNewtonReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
                  (hnorm.trans_lt hα1) k s ρ N₁ N₂ A_noisy hmem (S.forwardMap η_star) n -
                  η_star‖ ≤ ρ₀ * (1 / 2 : ℝ) ^ (2 ^ n - 1)) ∧
              Tendsto (twoStageDFTGaussNewtonReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
                (hnorm.trans_lt hα1) k s ρ N₁ N₂ A_noisy hmem (S.forwardMap η_star))
                atTop (𝓝 η_star)) ∧
            (∀ (ϕ_δ : ι → L2R d) (δ_gn : ℝ),
              0 ≤ δ_gn → 4 * κ * δ_gn ≤ R_b / 2 →
              ‖ϕ_δ - S.forwardMap η_star‖ ≤ δ_gn →
              (∀ n : ℕ,
                ‖twoStageDFTGaussNewtonReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
                  (hnorm.trans_lt hα1) k s ρ N₁ N₂ A_noisy hmem ϕ_δ n - η_star‖ ≤
                  (1 / 2 : ℝ) ^ n * ρ₀ + 4 * κ * δ_gn) ∧
              (0 < δ_gn → ∀ n : ℕ,
                Nat.ceil (Real.log (ρ₀ / (κ * δ_gn)) / Real.log 2) ≤ n →
                ‖twoStageDFTGaussNewtonReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
                  (hnorm.trans_lt hα1) k s ρ N₁ N₂ A_noisy hmem ϕ_δ n - η_star‖ ≤
                  5 * κ * δ_gn))) ∧
    -- (II) Zero-noise convergence of Stage 1
    Tendsto (fun δ' : ℝ => dftReconLogConstND d X R k L M_η α S_H *
      (Real.log (1 / δ')) ^ (-(α / (2 * α + (d : ℝ))))) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    -- (III) Arbitrary limited-aperture real-patch logarithmic stability
    (∀ (η₁ η₂ : LInfRd d X), ‖η₁‖ ≤ M_η → ‖η₂‖ ≤ M_η →
      Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₁) ζ‖ ^ 2) volume →
      (∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₁) ζ‖ ^ 2 ≤ S_H ^ 2) →
      Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₂) ζ‖ ^ 2) volume →
      (∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η₂) ζ‖ ^ 2 ≤ S_H ^ 2) →
      ∀ {δ_p : ℝ}, 0 < δ_p → δ_p ≤ limitedApertureLogThresholdND R k L M_η φ₁ φ₂ θ₁ θ₂ →
        (let c_pw := 164 * R / |k|
         let N := patchTotalOrder φ₁ φ₂ θ₁ θ₂
         let s_p := Real.sqrt (Real.log (1 / δ_p) / ((2 : ℝ) ^ (N + 1) * c_pw))
         let ρ_p := (s_p / Real.pi) ^ (2 / (2 * α + (d : ℝ)))
         ∀ (hs : 0 < s_p), ∀ ζ ∈ Metric.closedBall (0 : Rd d) ρ_p,
           ∀ φ ∈ Set.Icc φ₁ φ₂, ∀ θ ∈ Set.Icc θ₁ θ₂,
             ‖scatteringAmpRealND k η₁
                 (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k η₁ hs hRL)
                 (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ)) φ θ) -
               scatteringAmpRealND k η₂
                 (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k η₂ hs hRL)
                 (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ)) φ θ)‖ ≤ δ_p) →
        ‖contrastExtL2ND hX hR hXsub η₁ - contrastExtL2ND hX hR hXsub η₂‖ ≤
          limitedApertureLogStabilityConstND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
            (Real.log (1 / δ_p)) ^ (-(α / (2 * α + (d : ℝ))))) ∧
    -- (IV) Sharp Mandache no-Hölder optimality & unbounded physical condition number
    ((∀ (ℛ : (Rd d → Rd d → ℂ) → L2R d) {C γ : ℝ}, 0 ≤ C → 0 < γ →
        ¬ (∀ M : ℝ, max (2 * |k| / Real.pi + 1) 1 ≤ M →
          ∀ δ' : ℝ, (∀ ω θ : Rd d, ‖ω‖ = 1 → ‖θ‖ = 1 →
              ‖bornFarFieldND k
                (contrastExtND (Metric.closedBall (0 : Rd d) R)
                  (modulatedBumpLInfND (by omega : 1 ≤ d) hR α M)) ω θ‖ ≤ δ') →
            max ‖ℛ (bornFarFieldND k 0) - 0‖
                ‖ℛ (bornFarFieldND k 0) -
                  modulatedBumpL2ND (by omega : 1 ≤ d) hR α M‖ ≤ C * δ' ^ γ)) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ η : LInfRd d (Metric.closedBall (0 : Rd d) R),
          0 < ‖contrastExtL2ND Metric.isClosed_closedBall.measurableSet hR Subset.rfl η‖ ∧
          ∀ ω θ : Rd d, ‖ω‖ = 1 → ‖θ‖ = 1 →
            ‖bornFarFieldND k (contrastExtND (Metric.closedBall (0 : Rd d) R) η) ω θ‖ <
              ε * ‖contrastExtL2ND Metric.isClosed_closedBall.measurableSet hR Subset.rfl η‖)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact twoStage_dft_to_gaussNewton_endToEnd_ND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub hnorm hα1
      hk hRL hM_η hα hSH
  · exact dftRealSphereClosedFormReconND_tendsto_zero d X R k L M_η α S_H hα
  · intro η₁ η₂ hη₁ hη₂ hsob₁_int hsob₁_le hsob₂_int hsob₂_le δ_p hδp_pos hδp_le hpatch
    exact limited_aperture_patch_to_L2_log_rate_ND hd hX hR hXsub hk hRL η₁ η₂ hM_η hη₁ hη₂
      hα hSH hsob₁_int hsob₁_le hsob₂_int hsob₂_le hφ hθ hδp_pos hδp_le hpatch
  · exact ⟨
      (no_holder_stability_for_compact_farField_ND (by omega : 1 ≤ d) k hR hα).choose_spec.2.2.2,
      fun ε hε => physical_farField_unbounded_condition_number_ND (by omega : 1 ≤ d) k hR hε⟩

end TwoStageEndToEndND

end MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND
