/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND

/-!
# Constructive Finite-Sample 2D Chebyshev–DFT Limited-Aperture Patch Reconstruction (`∀ d ≥ 3`)

Track A Central Spine **Step 19**: upgrades Step 14's non-constructive limited-aperture stability
estimate AND Step 16's full-sphere 2D DFT reconstructor to a **100% EXPLICIT CLOSED-FORM
FINITE-SAMPLE 2D CHEBYSHEV–DFT RECONSTRUCTION OPERATOR** using measurements **STRICTLY INSIDE ANY
ARBITRARILY SMALL REAL DETECTOR PATCH `[φ₁, φ₂] × [θ₁, θ₂] ⊂ S^{d-1}`** (`φ₁ < φ₂`, `θ₁ < θ₂`):
- **ZERO full-sphere coverage required** — every single sensor angle lies strictly inside the
  arbitrary limited-aperture patch `[φ₁, φ₂] × [θ₁, θ₂]` at explicit discrete Chebyshev nodes
  `chebRealNode φ₁ φ₂ M₁ j ∈ [φ₁, φ₂]` and `chebRealNode θ₁ θ₂ M₂ ℓ ∈ [θ₁, θ₂]`!
- **ZERO `IntervalIntegrable` hypotheses on `A_noisy`** — pure finite double sum via the Chebyshev
  cosine pullback `w ↦ (a + b) / 2 + ((b - a) / 2) cos w` + Step 16's 2D DFT analytic continuation!
- **ZERO Born smallness assumptions in Stage 1** — reconstructs any arbitrarily strong `H^α`
  contrast `η ∈ L^∞(X) ∩ H^α(ℝᵈ)` across every dimension `d ≥ 3` with explicit angular sample
  complexity `M₁(δ) · M₂(δ) ≤ C_samp · (log(1 / δ))^{8/5}` and explicit logarithmic error rate
  `‖ℛ_patch(A_noisy) - η_L2‖ ≤ C_patch · (log(1 / δ))^{-(2 α / (5 (2 α + d)))} → 0`!
- **END-TO-END TWO-STAGE LIMITED-APERTURE PATCH → BANACH GAUSS–NEWTON REFINEMENT:**
  below an explicit threshold `δ_patch_warm > 0`, the limited-aperture Chebyshev–DFT reconstructor
  lands automatically inside Stage 2's Gauss–Newton basin `R_b / 2`, where closed-form Banach
  Gauss–Newton crashes the error doubly-exponentially on clean data and reaches the **optimal
  linear noise floor `≤ 5 κ δ_gn`** in `⌈log₂(ρ₀ / (κ δ_gn))⌉` iterations!

## Architecture

1. **Complex Square Root, Complex Arccos & 2D Chebyshev–DFT Patch Extrapolator (`Section 1`):**
   - `complexSqrt`, `complexSqrt_sq`, `norm_complexSqrt`.
   - `complexArccos`, `cos_complexArccos`, `abs_im_complexArccos_le`.
   - `chebMap`, `chebRealNode`, `chebRealNode_mem_Icc`, `chebInv`, `chebMap_chebInv`,
     `abs_im_chebMap_le`, `abs_im_chebInv_le`.
   - `chebDFTExtrap2D` & `norm_chebDFTExtrap2D_sub_le`: unconditional 2D Chebyshev–DFT analytic
     continuation error law from discrete nodes strictly inside `[φ₁, φ₂] × [θ₁, θ₂]`.
2. **Closed-Form Limited-Aperture Patch 2D Chebyshev–DFT `L²(ℝᵈ)` Reconstructor (`Section 2`):**
   - `patchChebDFTFourierEstND`, `patchChebDFTClosedFormReconND`, `patchGrid1ND`, `patchGrid2ND`,
     `patchSampleComplexityConstND`, `patchReconLogConstND`.
   - `patchChebDFT_angular_sample_complexity_le`: `M₁ · M₂ ≤ C_samp · (log(1 / δ))^{8/5}`.
   - `norm_patchChebDFTFourierEstND_sub_fourier_le`, `patchChebDFTClosedFormReconND_log_rate`,
     `patchChebDFTClosedFormReconND_tendsto_zero`.
3. **End-to-End Limited-Aperture Patch 2D Chebyshev–DFT → Banach Gauss–Newton (`Section 3`):**
   - `twoStagePatchWarmStartThresholdND`, `twoStagePatchChebDFTGaussNewtonReconND`,
     `twoStage_limitedAperture_patch_to_gaussNewton_endToEnd_ND`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Scattering.ConstructiveLimitedApertureChebyshevDFTReconND

open MeasureTheory Filter Topology Set
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND
open MathlibExt.Analysis.Scattering.QuantitativeUniqueContinuationND
open MathlibExt.Analysis.Scattering.LimitedApertureRealSphereContinuationND
open MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND
open MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND
open MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND
open scoped FourierTransform

/-!
## Section 1: Explicit Complex Arccos & 2D Chebyshev–DFT Patch Analytic Continuation
-/

section ComplexArccosAndChebDFT

/-- Explicit principal complex square root defined via `exp (log z / 2)` for `z ≠ 0` and `0` at
`z = 0`. -/
noncomputable def complexSqrt (z : ℂ) : ℂ :=
  if z = 0 then 0 else Complex.exp (Complex.log z / 2)

theorem complexSqrt_sq (z : ℂ) : (complexSqrt z) ^ 2 = z := by
  unfold complexSqrt
  split_ifs with hz
  · simp [hz]
  · rw [← Complex.exp_nat_mul]
    have h2 : ((2 : ℕ) : ℂ) * (Complex.log z / 2) = Complex.log z := by push_cast; ring
    rw [h2, Complex.exp_log hz]

theorem norm_complexSqrt (z : ℂ) : ‖complexSqrt z‖ = Real.sqrt ‖z‖ := by
  unfold complexSqrt
  split_ifs with hz
  · simp [hz]
  · rw [Complex.norm_exp]
    have hre : (Complex.log z / 2).re = Real.log ‖z‖ / 2 := by
      have hdiv : Complex.log z / 2 = Complex.log z * (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by
        push_cast; ring
      rw [hdiv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.log_re]
      ring
    rw [hre]
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hsq : (Real.exp (Real.log ‖z‖ / 2)) ^ 2 = ‖z‖ := by
      rw [sq, ← Real.exp_add, add_halves, Real.exp_log hpos]
    calc Real.exp (Real.log ‖z‖ / 2)
        = Real.sqrt ((Real.exp (Real.log ‖z‖ / 2)) ^ 2) :=
          (Real.sqrt_sq (Real.exp_pos _).le).symm
      _ = Real.sqrt ‖z‖ := congrArg Real.sqrt hsq

/-- Explicit closed-form complex inverse cosine `arccos(ζ) := -i log(ζ + √(ζ² - 1))` satisfying
`Complex.cos (complexArccos ζ) = ζ` identically for EVERY `ζ ∈ ℂ`. -/
noncomputable def complexArccos (ζ : ℂ) : ℂ :=
  -Complex.I * Complex.log (ζ + complexSqrt (ζ ^ 2 - 1))

theorem cos_complexArccos (ζ : ℂ) : Complex.cos (complexArccos ζ) = ζ := by
  set s := complexSqrt (ζ ^ 2 - 1)
  set u := ζ + s
  set v := ζ - s
  have huv : u * v = 1 := by
    dsimp only [u, v]
    calc (ζ + s) * (ζ - s) = ζ ^ 2 - s ^ 2 := by ring
      _ = ζ ^ 2 - (ζ ^ 2 - 1) := by rw [complexSqrt_sq]
      _ = 1 := by ring
  have hu_ne : u ≠ 0 := left_ne_zero_of_mul_eq_one huv
  have hinv : u⁻¹ = v := by
    calc u⁻¹ = u⁻¹ * (u * v) := by rw [huv, mul_one]
      _ = (u⁻¹ * u) * v := by ring
      _ = v := by rw [inv_mul_cancel₀ hu_ne, one_mul]
  have h1 : complexArccos ζ * Complex.I = Complex.log u := by
    unfold complexArccos
    have hmul : (-Complex.I * Complex.log u) * Complex.I =
        -(Complex.I * Complex.I) * Complex.log u := by ring
    rw [hmul, Complex.I_mul_I]
    ring
  have h2 : -complexArccos ζ * Complex.I = -Complex.log u := by
    rw [neg_mul, h1]
  rw [Complex.cos, h1, h2, Complex.exp_neg, Complex.exp_log hu_ne, hinv]
  dsimp only [u, v]; ring

theorem abs_im_complexArccos_le (ζ : ℂ) :
    |(complexArccos ζ).im| ≤ Real.log (2 * ‖ζ‖ + 1) := by
  set s := complexSqrt (ζ ^ 2 - 1)
  set u := ζ + s
  set v := ζ - s
  have huv : u * v = 1 := by
    dsimp only [u, v]
    calc (ζ + s) * (ζ - s) = ζ ^ 2 - s ^ 2 := by ring
      _ = ζ ^ 2 - (ζ ^ 2 - 1) := by rw [complexSqrt_sq]
      _ = 1 := by ring
  have hu_ne : u ≠ 0 := left_ne_zero_of_mul_eq_one huv
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hnorm_uv : ‖u‖ * ‖v‖ = 1 := by
    rw [← norm_mul, huv, norm_one]
  have hinv_norm : ‖u‖⁻¹ = ‖v‖ := by
    calc ‖u‖⁻¹ = ‖u‖⁻¹ * (‖u‖ * ‖v‖) := by rw [hnorm_uv, mul_one]
      _ = (‖u‖⁻¹ * ‖u‖) * ‖v‖ := by ring
      _ = ‖v‖ := by rw [inv_mul_cancel₀ hu_pos.ne', one_mul]
  have hs_le : ‖s‖ ≤ ‖ζ‖ + 1 := by
    rw [norm_complexSqrt]
    have hsq : ‖ζ ^ 2 - 1‖ ≤ (‖ζ‖ + 1) ^ 2 := by
      have h1 : ‖ζ ^ 2 - 1‖ ≤ ‖ζ ^ 2‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      rw [norm_pow, norm_one] at h1
      nlinarith [norm_nonneg ζ]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hu_le : ‖u‖ ≤ 2 * ‖ζ‖ + 1 := by
    calc ‖ζ + s‖ ≤ ‖ζ‖ + ‖s‖ := norm_add_le _ _
      _ ≤ ‖ζ‖ + (‖ζ‖ + 1) := by linarith
      _ = 2 * ‖ζ‖ + 1 := by ring
  have hv_le : ‖v‖ ≤ 2 * ‖ζ‖ + 1 := by
    calc ‖ζ - s‖ ≤ ‖ζ‖ + ‖s‖ := norm_sub_le _ _
      _ ≤ ‖ζ‖ + (‖ζ‖ + 1) := by linarith
      _ = 2 * ‖ζ‖ + 1 := by ring
  have him : (complexArccos ζ).im = -Real.log ‖u‖ := by
    unfold complexArccos
    simp only [neg_mul, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add, Complex.log_re]
    rfl
  rw [him, abs_neg]
  refine abs_le.mpr ⟨?_, Real.log_le_log hu_pos hu_le⟩
  have hv_pos : 0 < ‖v‖ := by rw [← hinv_norm]; exact inv_pos.mpr hu_pos
  have hneg : -Real.log ‖u‖ ≤ Real.log (2 * ‖ζ‖ + 1) := by
    rw [← Real.log_inv, hinv_norm]
    exact Real.log_le_log hv_pos hv_le
  linarith

/-- Affine Chebyshev cosine pullback `w ↦ (a + b) / 2 + ((b - a) / 2) cos w` mapping `ℝ` onto
the closed real interval `[a, b]` and extending to a `2π`-periodic entire function on `ℂ`. -/
noncomputable def chebMap (a b : ℝ) (w : ℂ) : ℂ :=
  (((a + b) / 2 : ℝ) : ℂ) + (((b - a) / 2 : ℝ) : ℂ) * Complex.cos w

/-- Real Chebyshev pullback `t ↦ (a + b) / 2 + ((b - a) / 2) cos t ∈ [a, b]`. -/
noncomputable def chebRealMap (a b t : ℝ) : ℝ :=
  (a + b) / 2 + (b - a) / 2 * Real.cos t

/-- Discrete Chebyshev sensor node `chebRealNode a b M j ∈ [a, b]` inside the limited-aperture
interval `[a, b]`. -/
noncomputable def chebRealNode (a b : ℝ) (M j : ℕ) : ℝ :=
  chebRealMap a b (dftNode M j)

theorem chebRealMap_mem_Icc {a b : ℝ} (hab : a < b) (t : ℝ) :
    chebRealMap a b t ∈ Set.Icc a b := by
  unfold chebRealMap
  have h1 := Real.neg_one_le_cos t
  have h2 := Real.cos_le_one t
  constructor <;> nlinarith

theorem chebRealNode_mem_Icc {a b : ℝ} (hab : a < b) (M j : ℕ) :
    chebRealNode a b M j ∈ Set.Icc a b :=
  chebRealMap_mem_Icc hab (dftNode M j)

theorem chebMap_ofReal (a b t : ℝ) :
    chebMap a b (t : ℂ) = ((chebRealMap a b t : ℝ) : ℂ) := by
  unfold chebMap chebRealMap
  rw [← Complex.ofReal_cos]
  push_cast
  ring

theorem chebMap_add_two_pi (a b : ℝ) (w : ℂ) :
    chebMap a b (w + ((2 * Real.pi : ℝ) : ℂ)) = chebMap a b w := by
  unfold chebMap
  have hcos : Complex.cos (w + ((2 * Real.pi : ℝ) : ℂ)) = Complex.cos w := by
    push_cast
    exact Complex.cos_add_two_pi w
  rw [hcos]

theorem differentiable_chebMap (a b : ℝ) : Differentiable ℂ (chebMap a b) := by
  unfold chebMap
  exact (differentiable_const _).add ((differentiable_const _).mul Complex.differentiable_cos)

theorem abs_im_chebMap_le {a b : ℝ} (hab : a < b) (w : ℂ) :
    |(chebMap a b w).im| ≤ ((b - a) / 2) * Real.exp |w.im| := by
  have him : (chebMap a b w).im = ((b - a) / 2) * (Complex.cos w).im := by
    unfold chebMap
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      zero_mul, add_zero, zero_add]
  rw [him, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (b - a) / 2)]
  exact mul_le_mul_of_nonneg_left
    ((Complex.abs_im_le_norm (Complex.cos w)).trans (norm_cos_le_exp_abs_im w))
    (by linarith)

/-- Explicit right inverse of `chebMap a b` on all of `ℂ`. -/
noncomputable def chebInv (a b : ℝ) (z : ℂ) : ℂ :=
  complexArccos ((z - (((a + b) / 2 : ℝ) : ℂ)) / (((b - a) / 2 : ℝ) : ℂ))

theorem chebMap_chebInv {a b : ℝ} (hab : a < b) (z : ℂ) :
    chebMap a b (chebInv a b z) = z := by
  unfold chebMap chebInv
  rw [cos_complexArccos]
  have hne : (((b - a) / 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith : (b - a) / 2 ≠ 0)
  field_simp [hne]
  ring

theorem abs_im_chebInv_le {a b : ℝ} (hab : a < b) (z : ℂ) :
    |(chebInv a b z).im| ≤ Real.log (4 * ‖z - (((a + b) / 2 : ℝ) : ℂ)‖ / (b - a) + 1) := by
  unfold chebInv
  refine (abs_im_complexArccos_le _).trans_eq ?_
  congr 1
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith : (0 : ℝ) < (b - a) / 2)]
  field_simp [(by linarith : b - a ≠ 0)]
  ring

/-- **Explicit Purely Finite-Sample 2D Chebyshev–DFT Patch Analytic-Continuation Operator:**
uses ONLY finite point evaluations of `g` at the discrete Chebyshev nodes
`(chebRealNode φ₁ φ₂ M₁ j, chebRealNode θ₁ θ₂ M₂ ℓ) ∈ [φ₁, φ₂] × [θ₁, θ₂]`! -/
noncomputable def chebDFTExtrap2D (φ₁ φ₂ θ₁ θ₂ : ℝ) (M₁ M₂ N₁ N₂ : ℕ)
    (g : ℝ → ℝ → ℂ) (φ θ : ℂ) : ℂ :=
  dftExtrap2D M₁ M₂ N₁ N₂ (fun t₁ t₂ => g (chebRealMap φ₁ φ₂ t₁) (chebRealMap θ₁ θ₂ t₂))
    (chebInv φ₁ φ₂ φ) (chebInv θ₁ θ₂ θ)

/-- **2D Finite-Sample Chebyshev–DFT Limited-Aperture Analytic-Continuation Error Law
(ZERO Integrability Hypotheses, ZERO Periodicity Needed on `F`, Samples Strictly Inside
`[φ₁, φ₂] × [θ₁, θ₂]`!):** -/
theorem norm_chebDFTExtrap2D_sub_le {F : ℂ → ℂ → ℂ}
    (hF₁ : ∀ θ : ℂ, Differentiable ℂ (fun φ => F φ θ))
    (hF₂ : ∀ φ : ℂ, Differentiable ℂ (fun θ => F φ θ))
    {φ₁ φ₂ θ₁ θ₂ : ℝ} (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂)
    {H₁ H₂ M δ : ℝ} (hH₁ : 0 ≤ H₁) (hH₂ : 0 ≤ H₂) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hstrip : ∀ w₁ w₂ : ℂ, |w₁.im| ≤ H₁ + Real.log 2 → |w₂.im| ≤ H₂ + Real.log 2 →
      ‖F (chebMap φ₁ φ₂ w₁) (chebMap θ₁ θ₂ w₂)‖ ≤ M)
    {g : ℝ → ℝ → ℂ} (N₁ N₂ : ℕ)
    (hnoise : ∀ j ∈ Finset.range (3 * N₁ + 1), ∀ ℓ ∈ Finset.range (3 * N₂ + 1),
      ‖g (chebRealNode φ₁ φ₂ (3 * N₁ + 1) j) (chebRealNode θ₁ θ₂ (3 * N₂ + 1) ℓ) -
        F ((chebRealNode φ₁ φ₂ (3 * N₁ + 1) j : ℝ) : ℂ)
          ((chebRealNode θ₁ θ₂ (3 * N₂ + 1) ℓ : ℝ) : ℂ)‖ ≤ δ)
    {φ₀ θ₀ : ℂ} (hφ₀ : |(chebInv φ₁ φ₂ φ₀).im| ≤ H₁) (hθ₀ : |(chebInv θ₁ θ₂ θ₀).im| ≤ H₂) :
    ‖chebDFTExtrap2D φ₁ φ₂ θ₁ θ₂ (3 * N₁ + 1) (3 * N₂ + 1) N₁ N₂ g φ₀ θ₀ - F φ₀ θ₀‖ ≤
      (2 * (N₁ : ℝ) + 1) *
        ((2 * (N₂ : ℝ) + 1) * δ * Real.exp ((N₂ : ℝ) * H₂) + 6 * M * (1 / 2 : ℝ) ^ N₂) *
          Real.exp ((N₁ : ℝ) * H₁) +
      6 * M * (1 / 2 : ℝ) ^ N₁ := by
  let H : ℂ → ℂ → ℂ := fun w₁ w₂ => F (chebMap φ₁ φ₂ w₁) (chebMap θ₁ θ₂ w₂)
  have hH_eq : H (chebInv φ₁ φ₂ φ₀) (chebInv θ₁ θ₂ θ₀) = F φ₀ θ₀ := by
    dsimp only [H]
    rw [chebMap_chebInv hφ φ₀, chebMap_chebInv hθ θ₀]
  rw [← hH_eq]
  refine norm_dftExtrap2D_sub_le (F := H)
    (fun w₂ => (hF₁ (chebMap θ₁ θ₂ w₂)).comp (differentiable_chebMap φ₁ φ₂))
    (fun w₁ => (hF₂ (chebMap φ₁ φ₂ w₁)).comp (differentiable_chebMap θ₁ θ₂))
    (fun w₁ w₂ => by dsimp only [H]; rw [chebMap_add_two_pi])
    (fun w₁ w₂ => by dsimp only [H]; rw [chebMap_add_two_pi])
    hH₁ hH₂ hM hδ hstrip N₁ N₂ (fun j hj ℓ hℓ => ?_) hφ₀ hθ₀
  dsimp only [H]
  rw [chebMap_ofReal, chebMap_ofReal]
  exact hnoise j hj ℓ hℓ

end ComplexArccosAndChebDFT

/-!
## Section 2: Constructive Limited-Aperture 2D Chebyshev–DFT `L²(ℝᵈ)` Reconstructor (`∀ d ≥ 3`)
-/

section LimitedAperturePatchReconND

/-- Azimuthal Chebyshev strip height `H₁(φ₁, φ₂) ≥ 0` (independent of `s`!). -/
noncomputable def patchStripH1 (φ₁ φ₂ : ℝ) : ℝ :=
  Real.log (4 * (4 + |(φ₁ + φ₂) / 2|) / (φ₂ - φ₁) + 1)

/-- Polar Chebyshev strip height `H₂(θ₁, θ₂, k, s) ≥ 0` (growing only like `log(log s)`). -/
noncomputable def patchStripH2 (θ₁ θ₂ k s : ℝ) : ℝ :=
  Real.log (4 * (4 + |(θ₁ + θ₂) / 2| + Real.log (3 * s / |k|)) / (θ₂ - θ₁) + 1)

/-- `s`-independent imaginary-part envelope `B_φ(φ₁, φ₂)` on the azimuthal strip
`|Im w₁| ≤ H₁ + log 2` (note `(φ₂ - φ₁)⁻¹` cancels completely!). -/
noncomputable def patchPhiImBound (φ₁ φ₂ : ℝ) : ℝ :=
  4 * (4 + |(φ₁ + φ₂) / 2|) + (φ₂ - φ₁)

/-- `s`-independent additive base `B_θ(θ₁, θ₂)` for the polar strip imaginary envelope. -/
noncomputable def patchThetaImBase (θ₁ θ₂ : ℝ) : ℝ :=
  4 * (4 + |(θ₁ + θ₂) / 2|) + (θ₂ - θ₁)

/-- Exponential strip growth coefficient `C_exp(R, k, φ₁, φ₂, θ₁, θ₂) > 0` satisfying
`‖H w₁ w₂‖ ≤ C_amp · exp(C_exp · s⁴)` on the 2D Chebyshev strip. -/
noncomputable def patchExpGrowthConst (R k φ₁ φ₂ θ₁ θ₂ : ℝ) : ℝ :=
  2 * R + 162 * R / |k| ^ 3 * Real.exp (patchPhiImBound φ₁ φ₂ + patchThetaImBase θ₁ θ₂)

/-- Constant integer order ratio `K_ratio(φ₁, φ₂) := ⌈H₁ / log 2⌉ + 3 ≥ 3`. -/
noncomputable def patchOrderRatio (φ₁ φ₂ : ℝ) : ℕ :=
  Nat.ceil (patchStripH1 φ₁ φ₂ / Real.log 2) + 3

/-- Linear upper slope `C_H2(θ₁, θ₂, k) > 0` satisfying `patchStripH2 θ₁ θ₂ k s ≤ C_H2 * s`. -/
noncomputable def patchH2Slope (θ₁ θ₂ k : ℝ) : ℝ :=
  4 * (4 + |(θ₁ + θ₂) / 2| + 3 / |k|) / (θ₂ - θ₁)

/-- Closed-form noise-amplification rate constant `C_rate(R, k, φ₁, φ₂, θ₁, θ₂) > 0` for the
limited-aperture 2D Chebyshev–DFT reconstructor (`δ · exp(C_rate · s⁵)`). -/
noncomputable def patchReconRateConst (R k φ₁ φ₂ θ₁ θ₂ : ℝ) : ℝ :=
  (2 * patchExpGrowthConst R k φ₁ φ₂ θ₁ θ₂ + 3) *
    (2 + patchStripH1 φ₁ φ₂ + (patchOrderRatio φ₁ φ₂ : ℝ) * (2 + patchH2Slope θ₁ θ₂ k))

/-- Closed-form CGO scale schedule `s(δ) := (log(1 / δ) / (2 C_rate))^{1/5}`. -/
noncomputable def patchReconScaleND (R k φ₁ φ₂ θ₁ θ₂ δ : ℝ) : ℝ :=
  (Real.log (1 / δ) / (2 * patchReconRateConst R k φ₁ φ₂ θ₁ θ₂)) ^ ((1 : ℝ) / 5)

/-- Closed-form azimuthal Chebyshev truncation order `N₁(δ) := ⌈2 (C_exp + 1) s(δ)⁴⌉`. -/
noncomputable def patchReconOrder1ND (R k φ₁ φ₂ θ₁ θ₂ δ : ℝ) : ℕ :=
  Nat.ceil (2 * (patchExpGrowthConst R k φ₁ φ₂ θ₁ θ₂ + 1) *
    patchReconScaleND R k φ₁ φ₂ θ₁ θ₂ δ ^ 4)

/-- Closed-form polar Chebyshev truncation order `N₂(δ) := K_ratio · N₁(δ)`. -/
noncomputable def patchReconOrder2ND (R k φ₁ φ₂ θ₁ θ₂ δ : ℝ) : ℕ :=
  patchOrderRatio φ₁ φ₂ * patchReconOrder1ND R k φ₁ φ₂ θ₁ θ₂ δ

/-- Discrete azimuthal Chebyshev grid size `M₁(δ) := 3 N₁(δ) + 1` inside `[φ₁, φ₂]`. -/
noncomputable def patchGrid1ND (R k φ₁ φ₂ θ₁ θ₂ δ : ℝ) : ℕ :=
  3 * patchReconOrder1ND R k φ₁ φ₂ θ₁ θ₂ δ + 1

/-- Discrete polar Chebyshev grid size `M₂(δ) := 3 N₂(δ) + 1` inside `[θ₁, θ₂]`. -/
noncomputable def patchGrid2ND (R k φ₁ φ₂ θ₁ θ₂ δ : ℝ) : ℕ :=
  3 * patchReconOrder2ND R k φ₁ φ₂ θ₁ θ₂ δ + 1

/-- Closed-form spectral cutoff radius `ρ(δ) := (s(δ) / π)^{2 / (2α + d)}`. -/
noncomputable def patchReconCutoffND (d : ℕ) (R k φ₁ φ₂ θ₁ θ₂ α δ : ℝ) : ℝ :=
  (patchReconScaleND R k φ₁ φ₂ θ₁ θ₂ δ / Real.pi) ^ (2 / (2 * α + (d : ℝ)))

/-- Explicit noise threshold `δ_patch > 0` below which the limited-aperture 2D Chebyshev–DFT
reconstructor achieves its closed-form logarithmic rate. -/
noncomputable def patchReconLogThresholdND (R k L M_η φ₁ φ₂ θ₁ θ₂ : ℝ) : ℝ :=
  let s_min := max (max |k| (L * k ^ 2 * M_η / Real.pi)) Real.pi
  Real.exp (-(2 * patchReconRateConst R k φ₁ φ₂ θ₁ θ₂ * s_min ^ 5))

theorem patchReconLogThresholdND_pos (R k L M_η φ₁ φ₂ θ₁ θ₂ : ℝ) :
    0 < patchReconLogThresholdND R k L M_η φ₁ φ₂ θ₁ θ₂ :=
  Real.exp_pos _

/-- Explicit closed-form sample-complexity constant `C_samp` such that
`M₁(δ) · M₂(δ) ≤ C_samp · (log(1 / δ))^{8/5}` inside `[φ₁, φ₂] × [θ₁, θ₂]`. -/
noncomputable def patchSampleComplexityConstND (R k φ₁ φ₂ θ₁ θ₂ : ℝ) : ℝ :=
  let C_ord := 2 * patchExpGrowthConst R k φ₁ φ₂ θ₁ θ₂ + 3
  let K := (patchOrderRatio φ₁ φ₂ : ℝ)
  let C_rate := patchReconRateConst R k φ₁ φ₂ θ₁ θ₂
  (3 * C_ord + 1) * (3 * K * C_ord + 1) * (2 * C_rate) ^ (-((8 : ℝ) / 5))

/-- Explicit closed-form limited-aperture logarithmic reconstruction constant `C_patch`
(independent of `δ`). -/
noncomputable def patchReconLogConstND (d : ℕ) (X : Set (Rd d))
    (R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ : ℝ) : ℝ :=
  let C_rate := patchReconRateConst R k φ₁ φ₂ θ₁ θ₂
  let C_amp := k ^ 2 * Real.sqrt (volume X).toReal * M_η *
    (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d))
  let C_F := (k ^ 2)⁻¹ * (1 / C_rate + 18 * C_amp) +
    L ^ (d + 1) * k ^ 2 * M_η ^ 2 / Real.pi
  (Real.sqrt (unitBallVol d) * (C_F / Real.pi) + S_H) *
    (Real.pi * (2 * C_rate) ^ ((1 : ℝ) / 5)) ^ (2 * α / (2 * α + (d : ℝ)))

/-- **Explicit Closed-Form Limited-Aperture 2D Chebyshev–DFT Fourier Estimator (`∀ d ≥ 3`):**
reads `A_noisy ζ` ONLY at the `(3 N₁ + 1) × (3 N₂ + 1)` discrete Chebyshev nodes strictly inside
the arbitrary detector patch `[φ₁, φ₂] × [θ₁, θ₂] ⊂ S^{d-1}`! -/
noncomputable def patchChebDFTFourierEstND {d : ℕ} (_hd : 3 ≤ d) (φ₁ φ₂ θ₁ θ₂ k s : ℝ)
    (N₁ N₂ : ℕ) (A_noisy : Rd d → ℝ → ℝ → ℂ) (ζ : Rd d) : ℂ :=
  ((k ^ 2 : ℝ) : ℂ)⁻¹ *
    chebDFTExtrap2D φ₁ φ₂ θ₁ θ₂ (3 * N₁ + 1) (3 * N₂ + 1) N₁ N₂ (A_noisy ζ)
      (cgoPhiND ((2 * Real.pi) • ζ) s) (cgoTheta k s)

/-- **Explicit Closed-Form Limited-Aperture Patch `S^{d-1}` → `L²(ℝᵈ)` Reconstructor (`∀ d ≥ 3`):**
zero integrability hypotheses on `A_noisy`, zero full-sphere coverage, zero Born smallness! -/
noncomputable def patchChebDFTClosedFormReconND {d : ℕ} (hd : 3 ≤ d) (φ₁ φ₂ θ₁ θ₂ k s ρ : ℝ)
    (N₁ N₂ : ℕ) (A_noisy : Rd d → ℝ → ℝ → ℂ)
    (hmem : MemLp ((Metric.closedBall (0 : Rd d) ρ).indicator
      (patchChebDFTFourierEstND hd φ₁ φ₂ θ₁ θ₂ k s N₁ N₂ A_noisy)) 2 (volume : Measure (Rd d))) :
    L2R d :=
  cgoBandlimitedReconND ρ (patchChebDFTFourierEstND hd φ₁ φ₂ θ₁ θ₂ k s N₁ N₂ A_noisy) hmem

private theorem patchStripH1_nonneg {φ₁ φ₂ : ℝ} (hφ : φ₁ < φ₂) :
    0 ≤ patchStripH1 φ₁ φ₂ := by
  unfold patchStripH1
  apply Real.log_nonneg
  have hden : 0 < φ₂ - φ₁ := sub_pos.mpr hφ
  have hnum : 0 ≤ 4 * (4 + |(φ₁ + φ₂) / 2|) := by positivity
  linarith [div_nonneg hnum hden.le]

private theorem patchExpGrowthConst_pos {R k φ₁ φ₂ θ₁ θ₂ : ℝ} (hR : 0 < R) (hk : k ≠ 0) :
    0 < patchExpGrowthConst R k φ₁ φ₂ θ₁ θ₂ := by
  unfold patchExpGrowthConst
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  positivity

private theorem patchH2Slope_pos {θ₁ θ₂ k : ℝ} (hθ : θ₁ < θ₂) (hk : k ≠ 0) :
    0 < patchH2Slope θ₁ θ₂ k := by
  unfold patchH2Slope
  have hden : 0 < θ₂ - θ₁ := sub_pos.mpr hθ
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  positivity

private theorem patchReconRateConst_pos {R k φ₁ φ₂ θ₁ θ₂ : ℝ} (hR : 0 < R) (hk : k ≠ 0)
    (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) :
    0 < patchReconRateConst R k φ₁ φ₂ θ₁ θ₂ := by
  unfold patchReconRateConst
  have h1 := patchExpGrowthConst_pos (φ₁ := φ₁) (φ₂ := φ₂) (θ₁ := θ₁) (θ₂ := θ₂) hR hk
  have h2 := patchStripH1_nonneg hφ
  have h3 := patchH2Slope_pos hθ hk
  positivity

private theorem norm_cgoPhiND_le_four {d : ℕ} {ξ : Rd d} {s : ℝ} (hs : 0 < s) (hξ : ‖ξ‖ ≤ 2 * s) :
    ‖cgoPhiND ξ s‖ ≤ 4 := by
  have hlog3 : Real.log 3 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith [Real.add_one_le_exp (2 : ℝ)]
  have him_nn : 0 ≤ (cgoPhiND ξ s).im := cgoPhiND_im_nonneg ξ hs
  have him_le : (cgoPhiND ξ s).im ≤ Real.log 3 := cgoPhiND_im_le_log_three hs hξ
  have hdecomp : cgoPhiND ξ s = ((Real.pi / 2 : ℝ) : ℂ) +
      Complex.I * (((cgoPhiND ξ s).im : ℝ) : ℂ) := by
    rw [cgoPhiND_im_eq]
    rfl
  rw [hdecomp]
  calc ‖((Real.pi / 2 : ℝ) : ℂ) + Complex.I * (((cgoPhiND ξ s).im : ℝ) : ℂ)‖
      ≤ ‖((Real.pi / 2 : ℝ) : ℂ)‖ + ‖Complex.I * (((cgoPhiND ξ s).im : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = Real.pi / 2 + (cgoPhiND ξ s).im := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_nonneg him_nn]
    _ ≤ 4 := by linarith [Real.pi_lt_four]

private theorem norm_cgoTheta_le {k s : ℝ} (hk : k ≠ 0) (hks : |k| ≤ s) :
    ‖cgoTheta k s‖ ≤ 4 + Real.log (3 * s / |k|) := by
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  have hs_pos : 0 < s := lt_of_lt_of_le hk_pos hks
  have him_nn : 0 ≤ (cgoTheta k s).im := cgoTheta_im_nonneg hk hs_pos
  have him_le : (cgoTheta k s).im ≤ Real.log (3 * s / |k|) := cgoTheta_im_le_log_three_mul hk hks
  have hdecomp : cgoTheta k s = (if 0 < k then (0 : ℂ) else (Real.pi : ℂ)) +
      Complex.I * (((cgoTheta k s).im : ℝ) : ℂ) := by
    rw [cgoTheta_im_eq]
    rfl
  rw [hdecomp]
  have hre_le : ‖if 0 < k then (0 : ℂ) else (Real.pi : ℂ)‖ ≤ 4 := by
    split_ifs
    · simp
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      linarith [Real.pi_lt_four]
  calc ‖(if 0 < k then (0 : ℂ) else (Real.pi : ℂ)) + Complex.I * (((cgoTheta k s).im : ℝ) : ℂ)‖
      ≤ ‖if 0 < k then (0 : ℂ) else (Real.pi : ℂ)‖ +
          ‖Complex.I * (((cgoTheta k s).im : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = ‖if 0 < k then (0 : ℂ) else (Real.pi : ℂ)‖ + (cgoTheta k s).im := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg him_nn]
    _ ≤ 4 + Real.log (3 * s / |k|) := by linarith

private theorem one_half_pow_le_exp_neg_half_patch (N : ℕ) :
    (1 / 2 : ℝ) ^ N ≤ Real.exp (-((N : ℝ) / 2)) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have heq : (1 / 2 : ℝ) ^ N = Real.exp (-((N : ℝ) * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      ← inv_pow, ← one_div]
  rw [heq]
  exact Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) N])

private theorem two_mul_add_one_le_two_pow_patch (N : ℕ) :
    2 * (N : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ N := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    push_cast [pow_succ]
    linarith

/-- **Explicit `O((log(1 / δ))^{8/5})` Limited-Aperture Angular Sample Complexity (`∀ d ≥ 3`):**
total discrete Chebyshev sensor count `M₁(δ) · M₂(δ)` strictly inside `[φ₁, φ₂] × [θ₁, θ₂]`
satisfies `M₁(δ) · M₂(δ) ≤ patchSampleComplexityConstND · (log(1 / δ))^{8/5}`! -/
theorem patchChebDFT_angular_sample_complexity_le {R k L M_η φ₁ φ₂ θ₁ θ₂ δ : ℝ}
    (hR : 0 < R) (hk : k ≠ 0) (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ patchReconLogThresholdND R k L M_η φ₁ φ₂ θ₁ θ₂) :
    ((patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ * patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ : ℕ) : ℝ) ≤
      patchSampleComplexityConstND R k φ₁ φ₂ θ₁ θ₂ * (Real.log (1 / δ)) ^ ((8 : ℝ) / 5) := by
  set C_rate := patchReconRateConst R k φ₁ φ₂ θ₁ θ₂
  have hCrate_pos : 0 < C_rate := patchReconRateConst_pos hR hk hφ hθ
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
  have hs_ge1 : 1 ≤ s := hs_min_ge1.trans hs_ge_smin
  have hs4_ge1 : 1 ≤ s ^ 4 := one_le_pow₀ hs_ge1
  set C_exp := patchExpGrowthConst R k φ₁ φ₂ θ₁ θ₂
  have hCexp_pos : 0 < C_exp := patchExpGrowthConst_pos hR hk
  set N₁ := patchReconOrder1ND R k φ₁ φ₂ θ₁ θ₂ δ
  have hN1_le : (N₁ : ℝ) ≤ (2 * C_exp + 3) * s ^ 4 := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (C_exp + 1) * s ^ 4)
    dsimp only [N₁, patchReconOrder1ND]
    nlinarith
  set K : ℝ := (patchOrderRatio φ₁ φ₂ : ℝ)
  have hM1_le : (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ : ℝ) ≤ (3 * (2 * C_exp + 3) + 1) * s ^ 4 := by
    dsimp only [patchGrid1ND]
    push_cast
    nlinarith
  have hM2_le : (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ : ℝ) ≤
      (3 * K * (2 * C_exp + 3) + 1) * s ^ 4 := by
    dsimp only [patchGrid2ND, patchReconOrder2ND]
    push_cast
    have hK_nn : 0 ≤ K := Nat.cast_nonneg _
    nlinarith
  have hs8_eq : s ^ 8 = (2 * C_rate) ^ (-((8 : ℝ) / 5)) * (Real.log (1 / δ)) ^ ((8 : ℝ) / 5) := by
    dsimp only [s, patchReconScaleND]
    rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by positivity)]
    have h8 : (1 : ℝ) / 5 * ((8 : ℕ) : ℝ) = (8 : ℝ) / 5 := by norm_num
    rw [h8, Real.div_rpow hlog_pos.le (by positivity), div_eq_mul_inv,
      ← Real.rpow_neg (by positivity), mul_comm]
  rw [Nat.cast_mul]
  calc (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ : ℝ) * (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ : ℝ)
      ≤ ((3 * (2 * C_exp + 3) + 1) * s ^ 4) * ((3 * K * (2 * C_exp + 3) + 1) * s ^ 4) :=
        mul_le_mul hM1_le hM2_le (Nat.cast_nonneg _) (by positivity)
    _ = (3 * (2 * C_exp + 3) + 1) * (3 * K * (2 * C_exp + 3) + 1) * s ^ 8 := by ring
    _ = patchSampleComplexityConstND R k φ₁ φ₂ θ₁ θ₂ * (Real.log (1 / δ)) ^ ((8 : ℝ) / 5) := by
        rw [hs8_eq]
        unfold patchSampleComplexityConstND
        dsimp only [C_exp, K, C_rate]
        ring

private theorem patch_cheb_tail_bound {N₁ N₂ q₁ : ℕ} {H₁ C_exp C_amp s : ℝ}
    (hs_pos : 0 < s) (hs4 : s ≤ s ^ 4) (hCamp_nn : 0 ≤ C_amp)
    (hH1_le : H₁ ≤ (q₁ : ℝ) * Real.log 2) (hN2_ge : (q₁ + 2) * N₁ ≤ N₂)
    (hN1_ge : 2 * (C_exp + 1) * s ^ 4 ≤ (N₁ : ℝ)) :
    (2 * (N₁ : ℝ) + 1) * (6 * (C_amp * Real.exp (C_exp * s ^ 4)) * (1 / 2 : ℝ) ^ N₂) *
        Real.exp ((N₁ : ℝ) * H₁) +
      6 * (C_amp * Real.exp (C_exp * s ^ 4)) * (1 / 2 : ℝ) ^ N₁ ≤ 18 * C_amp / s := by
  have hexp_H1 : Real.exp ((N₁ : ℝ) * H₁) ≤ (2 : ℝ) ^ (q₁ * N₁) := by
    have h1 : (N₁ : ℝ) * H₁ ≤ ((q₁ * N₁ : ℕ) : ℝ) * Real.log 2 := by
      rw [Nat.cast_mul]
      nlinarith [Nat.cast_nonneg (α := ℝ) N₁]
    calc Real.exp ((N₁ : ℝ) * H₁)
        ≤ Real.exp (((q₁ * N₁ : ℕ) : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h1
      _ = (2 : ℝ) ^ (q₁ * N₁) := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hcross : (2 * (N₁ : ℝ) + 1) * Real.exp ((N₁ : ℝ) * H₁) * (1 / 2 : ℝ) ^ N₂ ≤
      2 * (1 / 2 : ℝ) ^ N₁ := by
    have hpow_le : (1 / 2 : ℝ) ^ N₂ ≤ (1 / 2 : ℝ) ^ ((q₁ + 2) * N₁) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hN2_ge
    have hprod : (2 : ℝ) ^ (N₁ + q₁ * N₁) * (1 / 2 : ℝ) ^ ((q₁ + 2) * N₁) =
        (1 / 2 : ℝ) ^ N₁ := by
      have hsum : (q₁ + 2) * N₁ = (N₁ + q₁ * N₁) + N₁ := by ring
      rw [hsum, pow_add (1 / 2 : ℝ), ← mul_assoc, ← mul_pow]
      norm_num
    calc (2 * (N₁ : ℝ) + 1) * Real.exp ((N₁ : ℝ) * H₁) * (1 / 2 : ℝ) ^ N₂
        ≤ (2 * (2 : ℝ) ^ N₁) * (2 : ℝ) ^ (q₁ * N₁) * (1 / 2 : ℝ) ^ ((q₁ + 2) * N₁) := by
          gcongr
          exact two_mul_add_one_le_two_pow_patch N₁
      _ = 2 * ((2 : ℝ) ^ (N₁ + q₁ * N₁) * (1 / 2 : ℝ) ^ ((q₁ + 2) * N₁)) := by
          rw [pow_add]; ring
      _ = 2 * (1 / 2 : ℝ) ^ N₁ := by rw [hprod]
  have hhalf_s : Real.exp (C_exp * s ^ 4) * (1 / 2 : ℝ) ^ N₁ ≤ 1 / s := by
    have hdec := one_half_pow_le_exp_neg_half_patch N₁
    have hexp_le : C_exp * s ^ 4 + -((N₁ : ℝ) / 2) ≤ -s := by linarith
    have hinv_exp : Real.exp (-s) ≤ 1 / s := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ hs_pos (by linarith [Real.add_one_le_exp s])
    calc Real.exp (C_exp * s ^ 4) * (1 / 2 : ℝ) ^ N₁
        ≤ Real.exp (C_exp * s ^ 4) * Real.exp (-((N₁ : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hdec (Real.exp_pos _).le
      _ = Real.exp (C_exp * s ^ 4 + -((N₁ : ℝ) / 2)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-s) := Real.exp_le_exp.mpr hexp_le
      _ ≤ 1 / s := hinv_exp
  set M_strip := C_amp * Real.exp (C_exp * s ^ 4)
  have hM_nn : 0 ≤ M_strip := by positivity
  calc (2 * (N₁ : ℝ) + 1) * (6 * M_strip * (1 / 2 : ℝ) ^ N₂) * Real.exp ((N₁ : ℝ) * H₁) +
          6 * M_strip * (1 / 2 : ℝ) ^ N₁
      = 6 * M_strip * ((2 * (N₁ : ℝ) + 1) * Real.exp ((N₁ : ℝ) * H₁) * (1 / 2 : ℝ) ^ N₂) +
          6 * M_strip * (1 / 2 : ℝ) ^ N₁ := by ring
    _ ≤ 6 * M_strip * (2 * (1 / 2 : ℝ) ^ N₁) + 6 * M_strip * (1 / 2 : ℝ) ^ N₁ := by gcongr
    _ = 18 * C_amp * (Real.exp (C_exp * s ^ 4) * (1 / 2 : ℝ) ^ N₁) := by
        dsimp only [M_strip]; ring
    _ ≤ 18 * C_amp * (1 / s) := by gcongr
    _ = 18 * C_amp / s := by ring

private theorem patch_cheb_noise_bound {N₁ N₂ : ℕ} {H₁ H₂ C_exp H2_slope K s δ : ℝ}
    (hδ : 0 ≤ δ) (hs_ge1 : 1 ≤ s) (hH1_nn : 0 ≤ H₁) (hH2_nn : 0 ≤ H₂) (hK_nn : 0 ≤ K)
    (hCexp_nn : 0 ≤ C_exp) (hH2_le : H₂ ≤ H2_slope * s)
    (hN1_le : (N₁ : ℝ) ≤ (2 * C_exp + 3) * s ^ 4) (hN2_eq : (N₂ : ℝ) = K * (N₁ : ℝ)) :
    (2 * (N₁ : ℝ) + 1) * ((2 * (N₂ : ℝ) + 1) * δ * Real.exp ((N₂ : ℝ) * H₂)) *
        Real.exp ((N₁ : ℝ) * H₁) ≤
      δ * Real.exp (((2 * C_exp + 3) * (2 + H₁ + K * (2 + H2_slope))) * s ^ 5) := by
  have h1 : 2 * (N₁ : ℝ) + 1 ≤ Real.exp (2 * (N₁ : ℝ)) := by
    linarith [Real.add_one_le_exp (2 * (N₁ : ℝ))]
  have h2 : 2 * (N₂ : ℝ) + 1 ≤ Real.exp (2 * (N₂ : ℝ)) := by
    linarith [Real.add_one_le_exp (2 * (N₂ : ℝ))]
  have hexp_le : 2 * (N₁ : ℝ) + 2 * (N₂ : ℝ) + (N₂ : ℝ) * H₂ + (N₁ : ℝ) * H₁ ≤
      ((2 * C_exp + 3) * (2 + H₁ + K * (2 + H2_slope))) * s ^ 5 := by
    have h2H1 : 2 + H₁ ≤ (2 + H₁) * s := by nlinarith
    have h2H2 : 2 + H₂ ≤ (2 + H2_slope) * s := by
      have : 2 ≤ 2 * s := by linarith
      linarith
    have hfact : 2 * (N₁ : ℝ) + 2 * (N₂ : ℝ) + (N₂ : ℝ) * H₂ + (N₁ : ℝ) * H₁ =
        (N₁ : ℝ) * ((2 + H₁) + K * (2 + H₂)) := by rw [hN2_eq]; ring
    rw [hfact]
    calc (N₁ : ℝ) * ((2 + H₁) + K * (2 + H₂))
        ≤ ((2 * C_exp + 3) * s ^ 4) * ((2 + H₁) * s + K * ((2 + H2_slope) * s)) := by
          have hK2 : K * (2 + H₂) ≤ K * ((2 + H2_slope) * s) :=
            mul_le_mul_of_nonneg_left h2H2 hK_nn
          have hsum_nn : 0 ≤ (2 + H₁) + K * (2 + H₂) := by positivity
          exact mul_le_mul hN1_le (add_le_add h2H1 hK2) hsum_nn (by positivity)
      _ = ((2 * C_exp + 3) * (2 + H₁ + K * (2 + H2_slope))) * s ^ 5 := by ring
  calc (2 * (N₁ : ℝ) + 1) * ((2 * (N₂ : ℝ) + 1) * δ * Real.exp ((N₂ : ℝ) * H₂)) *
          Real.exp ((N₁ : ℝ) * H₁)
      = δ * ((2 * (N₁ : ℝ) + 1) * (2 * (N₂ : ℝ) + 1) *
          Real.exp ((N₂ : ℝ) * H₂) * Real.exp ((N₁ : ℝ) * H₁)) := by ring
    _ ≤ δ * (Real.exp (2 * (N₁ : ℝ)) * Real.exp (2 * (N₂ : ℝ)) *
          Real.exp ((N₂ : ℝ) * H₂) * Real.exp ((N₁ : ℝ) * H₁)) := by gcongr
    _ = δ * Real.exp (2 * (N₁ : ℝ) + 2 * (N₂ : ℝ) + (N₂ : ℝ) * H₂ + (N₁ : ℝ) * H₁) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    _ ≤ δ * Real.exp (((2 * C_exp + 3) * (2 + H₁ + K * (2 + H2_slope))) * s ^ 5) := by gcongr

private theorem patchStripH2_le {θ₁ θ₂ k s : ℝ} (hθ : θ₁ < θ₂) (hk : k ≠ 0)
    (hs_ge1 : 1 ≤ s) (hks : |k| ≤ s) :
    patchStripH2 θ₁ θ₂ k s ≤ patchH2Slope θ₁ θ₂ k * s := by
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  have hs_pos : 0 < s := lt_of_lt_of_le one_pos hs_ge1
  have hΔθ : 0 < θ₂ - θ₁ := sub_pos.mpr hθ
  have h3sk_ge1 : 1 ≤ 3 * s / |k| := by rw [one_le_div hk_pos]; linarith
  have hlog3sk_nn : 0 ≤ Real.log (3 * s / |k|) := Real.log_nonneg h3sk_ge1
  unfold patchStripH2 patchH2Slope
  have hlog1 : Real.log (4 * (4 + |(θ₁ + θ₂) / 2| + Real.log (3 * s / |k|)) / (θ₂ - θ₁) + 1) ≤
      4 * (4 + |(θ₁ + θ₂) / 2| + Real.log (3 * s / |k|)) / (θ₂ - θ₁) := by
    have h := Real.log_le_sub_one_of_pos
      (by positivity : 0 < 4 * (4 + |(θ₁ + θ₂) / 2| + Real.log (3 * s / |k|)) / (θ₂ - θ₁) + 1)
    linarith
  have hlog2 : Real.log (3 * s / |k|) ≤ 3 * s / |k| := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 3 * s / |k|)]
  have hnum : 4 + |(θ₁ + θ₂) / 2| + Real.log (3 * s / |k|) ≤
      (4 + |(θ₁ + θ₂) / 2| + 3 / |k|) * s := by
    have h4 : 4 + |(θ₁ + θ₂) / 2| ≤ (4 + |(θ₁ + θ₂) / 2|) * s := by
      nlinarith [abs_nonneg ((θ₁ + θ₂) / 2)]
    have h3 : 3 * s / |k| = (3 / |k|) * s := by ring
    linarith
  calc Real.log (4 * (4 + |(θ₁ + θ₂) / 2| + Real.log (3 * s / |k|)) / (θ₂ - θ₁) + 1)
      ≤ 4 * (4 + |(θ₁ + θ₂) / 2| + Real.log (3 * s / |k|)) / (θ₂ - θ₁) := hlog1
    _ ≤ 4 * ((4 + |(θ₁ + θ₂) / 2| + 3 / |k|) * s) / (θ₂ - θ₁) := by gcongr
    _ = 4 * (4 + |(θ₁ + θ₂) / 2| + 3 / |k|) / (θ₂ - θ₁) * s := by ring

private theorem patch_cheb_strip_exp_bound {d : ℕ} (hd : 3 ≤ d)
    (b : OrthonormalBasis (Fin d) ℝ (Rd d)) {R k φ₁ φ₂ θ₁ θ₂ s : ℝ}
    (hR : 0 < R) (hk : k ≠ 0) (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂)
    (hs_ge1 : 1 ≤ s) (hks : |k| ≤ s) {w₁ w₂ : ℂ}
    (hw₁ : |w₁.im| ≤ patchStripH1 φ₁ φ₂ + Real.log 2)
    (hw₂ : |w₂.im| ≤ patchStripH2 θ₁ θ₂ k s + Real.log 2) :
    Real.exp (2 * R * s) *
        Real.exp (|k| * R *
          ‖(sphereComplexMapND hd b (chebMap φ₁ φ₂ w₁) (chebMap θ₁ θ₂ w₂)).im‖) ≤
      Real.exp (patchExpGrowthConst R k φ₁ φ₂ θ₁ θ₂ * s ^ 4) := by
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  have hs_pos : 0 < s := lt_of_lt_of_le one_pos hs_ge1
  have hΔφ : 0 < φ₂ - φ₁ := sub_pos.mpr hφ
  have hΔθ : 0 < θ₂ - θ₁ := sub_pos.mpr hθ
  have h3sk_ge1 : 1 ≤ 3 * s / |k| := by rw [one_le_div hk_pos]; linarith
  have hlog3sk_nn : 0 ≤ Real.log (3 * s / |k|) := Real.log_nonneg h3sk_ge1
  have hs4_ge_s : s ≤ s ^ 4 := by
    have h3 : 1 ≤ s ^ 3 := one_le_pow₀ hs_ge1
    nlinarith
  have hφ_im : |(chebMap φ₁ φ₂ w₁).im| ≤ patchPhiImBound φ₁ φ₂ := by
    have hexp1 : Real.exp |w₁.im| ≤ 2 * (4 * (4 + |(φ₁ + φ₂) / 2|) / (φ₂ - φ₁) + 1) := by
      calc Real.exp |w₁.im| ≤ Real.exp (patchStripH1 φ₁ φ₂ + Real.log 2) := Real.exp_le_exp.mpr hw₁
        _ = Real.exp (patchStripH1 φ₁ φ₂) * Real.exp (Real.log 2) := Real.exp_add _ _
        _ = (4 * (4 + |(φ₁ + φ₂) / 2|) / (φ₂ - φ₁) + 1) * 2 := by
            unfold patchStripH1
            rw [Real.exp_log (by positivity), Real.exp_log (by norm_num)]
        _ = 2 * (4 * (4 + |(φ₁ + φ₂) / 2|) / (φ₂ - φ₁) + 1) := by ring
    calc |(chebMap φ₁ φ₂ w₁).im|
        ≤ ((φ₂ - φ₁) / 2) * Real.exp |w₁.im| := abs_im_chebMap_le hφ w₁
      _ ≤ ((φ₂ - φ₁) / 2) * (2 * (4 * (4 + |(φ₁ + φ₂) / 2|) / (φ₂ - φ₁) + 1)) := by gcongr
      _ = patchPhiImBound φ₁ φ₂ := by unfold patchPhiImBound; field_simp [hΔφ.ne']
  have hθ_im : |(chebMap θ₁ θ₂ w₂).im| ≤
      patchThetaImBase θ₁ θ₂ + 4 * Real.log (3 * s / |k|) := by
    have hexp2 : Real.exp |w₂.im| ≤
        2 * (4 * (4 + |(θ₁ + θ₂) / 2| + Real.log (3 * s / |k|)) / (θ₂ - θ₁) + 1) := by
      calc Real.exp |w₂.im| ≤ Real.exp (patchStripH2 θ₁ θ₂ k s + Real.log 2) :=
            Real.exp_le_exp.mpr hw₂
        _ = Real.exp (patchStripH2 θ₁ θ₂ k s) * Real.exp (Real.log 2) := Real.exp_add _ _
        _ = (4 * (4 + |(θ₁ + θ₂) / 2| + Real.log (3 * s / |k|)) / (θ₂ - θ₁) + 1) * 2 := by
            unfold patchStripH2
            rw [Real.exp_log (by positivity), Real.exp_log (by norm_num)]
        _ = 2 * (4 * (4 + |(θ₁ + θ₂) / 2| + Real.log (3 * s / |k|)) / (θ₂ - θ₁) + 1) := by ring
    calc |(chebMap θ₁ θ₂ w₂).im|
        ≤ ((θ₂ - θ₁) / 2) * Real.exp |w₂.im| := abs_im_chebMap_le hθ w₂
      _ ≤ ((θ₂ - θ₁) / 2) *
            (2 * (4 * (4 + |(θ₁ + θ₂) / 2| + Real.log (3 * s / |k|)) / (θ₂ - θ₁) + 1)) := by
          gcongr
      _ = patchThetaImBase θ₁ θ₂ + 4 * Real.log (3 * s / |k|) := by
          unfold patchThetaImBase; field_simp [hΔθ.ne']; ring
  have hexp_sum : Real.exp (|(chebMap φ₁ φ₂ w₁).im| + |(chebMap θ₁ θ₂ w₂).im|) ≤
      Real.exp (patchPhiImBound φ₁ φ₂ + patchThetaImBase θ₁ θ₂) * (3 * s / |k|) ^ 4 := by
    have hle : |(chebMap φ₁ φ₂ w₁).im| + |(chebMap θ₁ θ₂ w₂).im| ≤
        (patchPhiImBound φ₁ φ₂ + patchThetaImBase θ₁ θ₂) + 4 * Real.log (3 * s / |k|) := by
      linarith
    calc Real.exp (|(chebMap φ₁ φ₂ w₁).im| + |(chebMap θ₁ θ₂ w₂).im|)
        ≤ Real.exp ((patchPhiImBound φ₁ φ₂ + patchThetaImBase θ₁ θ₂) +
            4 * Real.log (3 * s / |k|)) := Real.exp_le_exp.mpr hle
      _ = Real.exp (patchPhiImBound φ₁ φ₂ + patchThetaImBase θ₁ θ₂) *
            Real.exp (((4 : ℕ) : ℝ) * Real.log (3 * s / |k|)) := by
          rw [Real.exp_add]; norm_num
      _ = Real.exp (patchPhiImBound φ₁ φ₂ + patchThetaImBase θ₁ θ₂) * (3 * s / |k|) ^ 4 := by
          rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
  have him_le : |k| * R * ‖(sphereComplexMapND hd b (chebMap φ₁ φ₂ w₁) (chebMap θ₁ θ₂ w₂)).im‖ ≤
      (162 * R / |k| ^ 3 * Real.exp (patchPhiImBound φ₁ φ₂ + patchThetaImBase θ₁ θ₂)) * s ^ 4 := by
    have hsp := norm_sphereComplexMapND_im_le hd b (chebMap φ₁ φ₂ w₁) (chebMap θ₁ θ₂ w₂)
    calc |k| * R * ‖(sphereComplexMapND hd b (chebMap φ₁ φ₂ w₁) (chebMap θ₁ θ₂ w₂)).im‖
        ≤ |k| * R * (2 * Real.exp (|(chebMap φ₁ φ₂ w₁).im| + |(chebMap θ₁ θ₂ w₂).im|)) := by
          gcongr
      _ ≤ |k| * R * (2 * (Real.exp (patchPhiImBound φ₁ φ₂ + patchThetaImBase θ₁ θ₂) *
            (3 * s / |k|) ^ 4)) := by gcongr
      _ = (162 * R / |k| ^ 3 * Real.exp (patchPhiImBound φ₁ φ₂ + patchThetaImBase θ₁ θ₂)) *
            s ^ 4 := by field_simp [hk_pos.ne']; ring
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h2Rs : 2 * R * s ≤ 2 * R * s ^ 4 := by nlinarith
  unfold patchExpGrowthConst
  linarith

/-- **Pointwise Uniform Fourier Ball Accuracy of the Limited-Aperture 2D Chebyshev–DFT Estimator
(`∀ d ≥ 3`, ZERO Integrability Hypotheses on `A_noisy`, Samples Strictly Inside
`[φ₁, φ₂] × [θ₁, θ₂]`!):** -/
theorem norm_patchChebDFTFourierEstND_sub_fourier_le {d : ℕ} (hd : 3 ≤ d)
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {φ₁ φ₂ θ₁ θ₂ : ℝ} (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂)
    (η : LInfRd d X) {M_η : ℝ} (hM_η : 0 ≤ M_η) (hη : ‖η‖ ≤ M_η)
    {s ρ δ : ℝ} (hks : |k| ≤ s) (hs_double : L * k ^ 2 * M_η / Real.pi ≤ s)
    (hpi_le_s : Real.pi ≤ s) (hρs : Real.pi * ρ ≤ s) (hδ : 0 ≤ δ)
    (A_noisy : Rd d → ℝ → ℝ → ℂ)
    {ζ : Rd d} (hζ : ζ ∈ Metric.closedBall (0 : Rd d) ρ)
    (hnoise :
      let N₁ := Nat.ceil (2 * (patchExpGrowthConst R k φ₁ φ₂ θ₁ θ₂ + 1) * s ^ 4)
      let N₂ := patchOrderRatio φ₁ φ₂ * N₁
      ∀ j ∈ Finset.range (3 * N₁ + 1), ∀ ℓ ∈ Finset.range (3 * N₂ + 1),
        ‖A_noisy ζ (chebRealNode φ₁ φ₂ (3 * N₁ + 1) j) (chebRealNode θ₁ θ₂ (3 * N₂ + 1) ℓ) -
          scatteringAmpRealND k η
            (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k η
              (lt_of_lt_of_le Real.pi_pos hpi_le_s) hRL)
            (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ))
              (chebRealNode φ₁ φ₂ (3 * N₁ + 1) j) (chebRealNode θ₁ θ₂ (3 * N₂ + 1) ℓ))‖ ≤ δ) :
    let N₁ := Nat.ceil (2 * (patchExpGrowthConst R k φ₁ φ₂ θ₁ θ₂ + 1) * s ^ 4)
    let N₂ := patchOrderRatio φ₁ φ₂ * N₁
    let C_amp := k ^ 2 * Real.sqrt (volume X).toReal * M_η *
      (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d))
    ‖patchChebDFTFourierEstND hd φ₁ φ₂ θ₁ θ₂ k s N₁ N₂ A_noisy ζ - 𝓕 (contrastExtND X η) ζ‖ ≤
      (k ^ 2)⁻¹ * (δ * Real.exp (patchReconRateConst R k φ₁ φ₂ θ₁ θ₂ * s ^ 5) + 18 * C_amp / s) +
        L ^ (d + 1) * k ^ 2 * M_η ^ 2 / (Real.pi * s) := by
  intro N₁ N₂ C_amp
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hs_pos : 0 < s := lt_of_lt_of_le Real.pi_pos hpi_le_s
  have hs_ge1 : 1 ≤ s := le_trans (by linarith [Real.pi_gt_three]) hpi_le_s
  have hs4_ge_s : s ≤ s ^ 4 := by
    have h3 : 1 ≤ s ^ 3 := one_le_pow₀ hs_ge1
    nlinarith
  have hL : 0 < L := by linarith
  have hΔφ : 0 < φ₂ - φ₁ := sub_pos.mpr hφ
  have hΔθ : 0 < θ₂ - θ₁ := sub_pos.mpr hθ
  set ξ : Rd d := (2 * Real.pi) • ζ
  set b := cgoFrameND hd ξ
  set u := cgoWavefieldL2ND hd hX hR hXsub ξ k η hs_pos hRL
  set φ₀ : ℂ := cgoPhiND ξ s
  set θ₀ : ℂ := cgoTheta k s
  have hξ_le : ‖ξ‖ ≤ 2 * s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have hζ_le : ‖ζ‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hζ
    calc 2 * Real.pi * ‖ζ‖ ≤ 2 * Real.pi * ρ := by gcongr
      _ = 2 * (Real.pi * ρ) := by ring
      _ ≤ 2 * s := by linarith
  have h3sk_ge1 : 1 ≤ 3 * s / |k| := by rw [one_le_div hk_pos]; linarith
  have hlog3sk_nn : 0 ≤ Real.log (3 * s / |k|) := Real.log_nonneg h3sk_ge1
  set H₁ := patchStripH1 φ₁ φ₂
  set H₂ := patchStripH2 θ₁ θ₂ k s
  have hH₁_nn : 0 ≤ H₁ := patchStripH1_nonneg hφ
  have hH₂_nn : 0 ≤ H₂ := by
    dsimp only [H₂, patchStripH2]
    apply Real.log_nonneg
    have hnum : 0 ≤ 4 * (4 + |(θ₁ + θ₂) / 2| + Real.log (3 * s / |k|)) := by positivity
    linarith [div_nonneg hnum hΔθ.le]
  have hφ₀_im : |(chebInv φ₁ φ₂ φ₀).im| ≤ H₁ := by
    refine (abs_im_chebInv_le hφ φ₀).trans ?_
    dsimp only [H₁, patchStripH1]
    apply Real.log_le_log (by positivity)
    have hsub : ‖φ₀ - (((φ₁ + φ₂) / 2 : ℝ) : ℂ)‖ ≤ 4 + |(φ₁ + φ₂) / 2| := by
      calc ‖φ₀ - (((φ₁ + φ₂) / 2 : ℝ) : ℂ)‖
          ≤ ‖φ₀‖ + ‖(((φ₁ + φ₂) / 2 : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ = ‖φ₀‖ + |(φ₁ + φ₂) / 2| := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 4 + |(φ₁ + φ₂) / 2| := by linarith [norm_cgoPhiND_le_four hs_pos hξ_le]
    gcongr
  have hθ₀_im : |(chebInv θ₁ θ₂ θ₀).im| ≤ H₂ := by
    refine (abs_im_chebInv_le hθ θ₀).trans ?_
    dsimp only [H₂, patchStripH2]
    apply Real.log_le_log (by positivity)
    have hsub : ‖θ₀ - (((θ₁ + θ₂) / 2 : ℝ) : ℂ)‖ ≤
        4 + |(θ₁ + θ₂) / 2| + Real.log (3 * s / |k|) := by
      calc ‖θ₀ - (((θ₁ + θ₂) / 2 : ℝ) : ℂ)‖
          ≤ ‖θ₀‖ + ‖(((θ₁ + θ₂) / 2 : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ = ‖θ₀‖ + |(θ₁ + θ₂) / 2| := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 4 + |(θ₁ + θ₂) / 2| + Real.log (3 * s / |k|) := by
            linarith [norm_cgoTheta_le hk hks]
    gcongr
  have hβ_le : cgoBetaND ξ s ≤ 2 * s := by
    unfold cgoBetaND; rw [Real.sqrt_le_left (by positivity)]; nlinarith [norm_nonneg ξ]
  have hs_double_η : L * k ^ 2 * ‖η‖ / Real.pi ≤ s := by
    calc L * k ^ 2 * ‖η‖ / Real.pi ≤ L * k ^ 2 * M_η / Real.pi := by gcongr
      _ ≤ s := hs_double
  have hu_le : ‖u‖ ≤ Real.exp (2 * R * s) *
      (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d)) := by
    have hu0 := norm_cgoWavefieldL2ND_le hd hX hR hXsub ξ k η hs_pos hRL hs_double_η
    have hexp : Real.exp (cgoBetaND ξ s * R) ≤ Real.exp (2 * R * s) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact hu0.trans (mul_le_mul_of_nonneg_right hexp (by positivity))
  let F : ℂ → ℂ → ℂ := fun φ θ => scatteringAmpComplexND k η u (sphereComplexMapND hd b φ θ)
  have hF₁ : ∀ θ : ℂ, Differentiable ℂ (fun φ => F φ θ) :=
    fun θ => differentiable_scatteringAmpComplexND_phi hd k hX hR hXsub η u b θ
  have hF₂ : ∀ φ : ℂ, Differentiable ℂ (fun θ => F φ θ) :=
    fun φ => differentiable_scatteringAmpComplexND_theta hd k hX hR hXsub η u b φ
  set C_exp := patchExpGrowthConst R k φ₁ φ₂ θ₁ θ₂
  have hCexp_pos : 0 < C_exp := patchExpGrowthConst_pos hR hk
  set M_strip : ℝ := C_amp * Real.exp (C_exp * s ^ 4)
  have hM_strip_nn : 0 ≤ M_strip := by dsimp only [M_strip, C_amp]; positivity
  have hstrip : ∀ w₁ w₂ : ℂ, |w₁.im| ≤ H₁ + Real.log 2 → |w₂.im| ≤ H₂ + Real.log 2 →
      ‖F (chebMap φ₁ φ₂ w₁) (chebMap θ₁ θ₂ w₂)‖ ≤ M_strip := fun w₁ w₂ hw₁ hw₂ => by
    have hamp := norm_scatteringAmpComplexND_le k hX hR hXsub η u
      (sphereComplexMapND hd b (chebMap φ₁ φ₂ w₁) (chebMap θ₁ θ₂ w₂))
    have hexp_tot := patch_cheb_strip_exp_bound hd b hR hk hφ hθ hs_ge1 hks hw₁ hw₂
    calc ‖F (chebMap φ₁ φ₂ w₁) (chebMap θ₁ θ₂ w₂)‖
        ≤ k ^ 2 * Real.sqrt (volume X).toReal * ‖η‖ * ‖u‖ *
            Real.exp (|k| * R *
              ‖(sphereComplexMapND hd b (chebMap φ₁ φ₂ w₁) (chebMap θ₁ θ₂ w₂)).im‖) := hamp
      _ ≤ k ^ 2 * Real.sqrt (volume X).toReal * M_η *
            (Real.exp (2 * R * s) * (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d))) *
            Real.exp (|k| * R *
              ‖(sphereComplexMapND hd b (chebMap φ₁ φ₂ w₁) (chebMap θ₁ θ₂ w₂)).im‖) := by gcongr
      _ = C_amp * (Real.exp (2 * R * s) *
            Real.exp (|k| * R *
              ‖(sphereComplexMapND hd b (chebMap φ₁ φ₂ w₁) (chebMap θ₁ θ₂ w₂)).im‖)) := by
          dsimp only [C_amp]; ring
      _ ≤ M_strip := by
          dsimp only [M_strip]
          exact mul_le_mul_of_nonneg_left hexp_tot (by dsimp only [C_amp]; positivity)
  have hnoise_F : ∀ j ∈ Finset.range (3 * N₁ + 1), ∀ ℓ ∈ Finset.range (3 * N₂ + 1),
      ‖A_noisy ζ (chebRealNode φ₁ φ₂ (3 * N₁ + 1) j) (chebRealNode θ₁ θ₂ (3 * N₂ + 1) ℓ) -
        F ((chebRealNode φ₁ φ₂ (3 * N₁ + 1) j : ℝ) : ℂ)
          ((chebRealNode θ₁ θ₂ (3 * N₂ + 1) ℓ : ℝ) : ℂ)‖ ≤ δ := fun j hj ℓ hℓ => by
    dsimp only [F]
    rw [sphereComplexMapND_ofReal hd b, scatteringAmpComplexND_real k hX]
    exact hnoise j hj ℓ hℓ
  have h2D := norm_chebDFTExtrap2D_sub_le hF₁ hF₂ hφ hθ hH₁_nn hH₂_nn hM_strip_nn hδ hstrip
    N₁ N₂ hnoise_F hφ₀_im hθ₀_im
  -- Bound the tail terms by `18 * C_amp / s`.
  have hN1_ge : 2 * (C_exp + 1) * s ^ 4 ≤ (N₁ : ℝ) := Nat.le_ceil _
  have hN1_le : (N₁ : ℝ) ≤ (2 * C_exp + 3) * s ^ 4 := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (C_exp + 1) * s ^ 4)
    have hs4_ge1 : 1 ≤ s ^ 4 := one_le_pow₀ hs_ge1
    dsimp only [N₁]; nlinarith
  have htail_comb : (2 * (N₁ : ℝ) + 1) * (6 * M_strip * (1 / 2 : ℝ) ^ N₂) *
      Real.exp ((N₁ : ℝ) * H₁) + 6 * M_strip * (1 / 2 : ℝ) ^ N₁ ≤ 18 * C_amp / s := by
    have hCamp_nn : 0 ≤ C_amp := by dsimp only [C_amp]; positivity
    have hH1_le_q : H₁ ≤ (Nat.ceil (H₁ / Real.log 2) : ℝ) * Real.log 2 :=
      (div_le_iff₀ (Real.log_pos (by norm_num))).mp (Nat.le_ceil _)
    have hN2_ge : (Nat.ceil (H₁ / Real.log 2) + 2) * N₁ ≤ N₂ := by
      dsimp only [N₂, patchOrderRatio, H₁]
      exact Nat.mul_le_mul_right N₁ (by omega)
    exact patch_cheb_tail_bound hs_pos hs4_ge_s hCamp_nn hH1_le_q hN2_ge hN1_ge
  -- Bound the noise amplification term by `δ * exp(patchReconRateConst * s ^ 5)`.
  have hH2_le : H₂ ≤ patchH2Slope θ₁ θ₂ k * s := patchStripH2_le hθ hk hs_ge1 hks
  have hnoise_comb : (2 * (N₁ : ℝ) + 1) * ((2 * (N₂ : ℝ) + 1) * δ *
      Real.exp ((N₂ : ℝ) * H₂)) * Real.exp ((N₁ : ℝ) * H₁) ≤
      δ * Real.exp (patchReconRateConst R k φ₁ φ₂ θ₁ θ₂ * s ^ 5) := by
    have hN2_eq : (N₂ : ℝ) = (patchOrderRatio φ₁ φ₂ : ℝ) * (N₁ : ℝ) := by
      dsimp only [N₂]; push_cast; ring
    exact patch_cheb_noise_bound hδ hs_ge1 hH₁_nn hH₂_nn (Nat.cast_nonneg _) hCexp_pos.le
      hH2_le hN1_le hN2_eq
  have hamp_err : ‖chebDFTExtrap2D φ₁ φ₂ θ₁ θ₂ (3 * N₁ + 1) (3 * N₂ + 1) N₁ N₂ (A_noisy ζ) φ₀ θ₀ -
      F φ₀ θ₀‖ ≤ δ * Real.exp (patchReconRateConst R k φ₁ φ₂ θ₁ θ₂ * s ^ 5) + 18 * C_amp / s := by
    have h1 : (2 * (N₁ : ℝ) + 1) * ((2 * (N₂ : ℝ) + 1) * δ * Real.exp ((N₂ : ℝ) * H₂) +
          6 * M_strip * (1 / 2 : ℝ) ^ N₂) * Real.exp ((N₁ : ℝ) * H₁) +
          6 * M_strip * (1 / 2 : ℝ) ^ N₁ =
        ((2 * (N₁ : ℝ) + 1) * ((2 * (N₂ : ℝ) + 1) * δ * Real.exp ((N₂ : ℝ) * H₂)) *
            Real.exp ((N₁ : ℝ) * H₁)) +
        ((2 * (N₁ : ℝ) + 1) * (6 * M_strip * (1 / 2 : ℝ) ^ N₂) * Real.exp ((N₁ : ℝ) * H₁) +
            6 * M_strip * (1 / 2 : ℝ) ^ N₁) := by ring
    rw [h1] at h2D
    exact h2D.trans (add_le_add hnoise_comb htail_comb)
  have hF_eq_cgo : F φ₀ θ₀ = cgoScatteringTransformND hd hX hR hXsub k η ξ s hRL :=
    scatteringAmpComplexND_cgoWavefield_eq_cgoScatteringTransformND hd hX hR hXsub hk η ξ hs_pos
      hRL
  have hs_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s := by
    have h1 : L * k ^ 2 * ‖η‖ / (2 * Real.pi) = (L * k ^ 2 * ‖η‖ / Real.pi) / 2 := by ring
    rw [h1]
    linarith only [hs_double_η, hs_pos]
  have hcgo_err : ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformND hd hX hR hXsub k η ξ s hRL -
      𝓕 (contrastExtND X η) ζ‖ ≤ L ^ (d + 1) * k ^ 2 * M_η ^ 2 / (Real.pi * s) := by
    have hζ_eq : (2 * Real.pi)⁻¹ • ξ = ζ := by
      dsimp only [ξ]
      rw [smul_smul, inv_mul_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), one_smul]
    have h0 := norm_cgoScatteringTransformND_sub_fourier_le hd hX hR hXsub hk η ξ hs_pos hRL hs_big
    rw [hζ_eq] at h0
    have hden_ge : Real.pi * s ≤ 2 * Real.pi * s - L * k ^ 2 * ‖η‖ := by
      have hLk := (div_le_iff₀ Real.pi_pos).mp hs_double_η
      linarith only [hLk]
    have hnum_le : L ^ (d + 1) * k ^ 2 * ‖η‖ ^ 2 ≤ L ^ (d + 1) * k ^ 2 * M_η ^ 2 := by gcongr
    exact h0.trans (div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge)
  have htri : patchChebDFTFourierEstND hd φ₁ φ₂ θ₁ θ₂ k s N₁ N₂ A_noisy ζ -
        𝓕 (contrastExtND X η) ζ =
      ((k ^ 2 : ℝ) : ℂ)⁻¹ *
          (chebDFTExtrap2D φ₁ φ₂ θ₁ θ₂ (3 * N₁ + 1) (3 * N₂ + 1) N₁ N₂ (A_noisy ζ) φ₀ θ₀ -
            F φ₀ θ₀) +
        (((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformND hd hX hR hXsub k η ξ s hRL -
          𝓕 (contrastExtND X η) ζ) := by
    unfold patchChebDFTFourierEstND
    rw [← hF_eq_cgo]
    ring
  rw [htri]
  calc ‖((k ^ 2 : ℝ) : ℂ)⁻¹ *
            (chebDFTExtrap2D φ₁ φ₂ θ₁ θ₂ (3 * N₁ + 1) (3 * N₂ + 1) N₁ N₂ (A_noisy ζ) φ₀ θ₀ -
              F φ₀ θ₀) +
          (((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformND hd hX hR hXsub k η ξ s hRL -
            𝓕 (contrastExtND X η) ζ)‖
      ≤ ‖((k ^ 2 : ℝ) : ℂ)⁻¹ *
            (chebDFTExtrap2D φ₁ φ₂ θ₁ θ₂ (3 * N₁ + 1) (3 * N₂ + 1) N₁ N₂ (A_noisy ζ) φ₀ θ₀ -
              F φ₀ θ₀)‖ +
          ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformND hd hX hR hXsub k η ξ s hRL -
            𝓕 (contrastExtND X η) ζ‖ := norm_add_le _ _
    _ = (k ^ 2)⁻¹ *
            ‖chebDFTExtrap2D φ₁ φ₂ θ₁ θ₂ (3 * N₁ + 1) (3 * N₂ + 1) N₁ N₂ (A_noisy ζ) φ₀ θ₀ -
              F φ₀ θ₀‖ +
          ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformND hd hX hR hXsub k η ξ s hRL -
            𝓕 (contrastExtND X η) ζ‖ := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk2_pos]
    _ ≤ (k ^ 2)⁻¹ *
            (δ * Real.exp (patchReconRateConst R k φ₁ φ₂ θ₁ θ₂ * s ^ 5) + 18 * C_amp / s) +
          L ^ (d + 1) * k ^ 2 * M_η ^ 2 / (Real.pi * s) :=
        add_le_add (mul_le_mul_of_nonneg_left hamp_err (by positivity)) hcgo_err

/-- **EXPLICIT CONSTRUCTIVE LIMITED-APERTURE PATCH `S^{d-1}` → `L²(ℝᵈ)` LOGARITHMIC
RECONSTRUCTION THEOREM (`∀ d ≥ 3`, ZERO Full-Sphere Coverage, ZERO Integrability Hypotheses!):**
using ONLY `M₁(δ) · M₂(δ) ≤ C_samp · (log(1 / δ))^{8/5}` discrete Chebyshev sensor angles
**strictly inside any arbitrary nonempty patch `[φ₁, φ₂] × [θ₁, θ₂] ⊂ S^{d-1}`**, reconstructs any
arbitrarily strong `H^α` contrast `η ∈ L^∞(X) ∩ H^α(ℝᵈ)` in closed form at rate
`‖ℛ_patch(A_noisy) - η_L2‖ ≤ C_patch · (log(1 / δ))^{-(2 α / (5 (2 α + d)))}`. -/
theorem patchChebDFTClosedFormReconND_log_rate {d : ℕ} (hd : 3 ≤ d)
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {φ₁ φ₂ θ₁ θ₂ : ℝ} (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂)
    (η : LInfRd d X) {M_η α S_H : ℝ} (hM_η : 0 ≤ M_η) (hη : ‖η‖ ≤ M_η)
    (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob_int : Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2 ≤ S_H ^ 2)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ patchReconLogThresholdND R k L M_η φ₁ φ₂ θ₁ θ₂)
    (A_noisy : Rd d → ℝ → ℝ → ℂ)
    (hF_meas : AEStronglyMeasurable
      (patchChebDFTFourierEstND hd φ₁ φ₂ θ₁ θ₂ k (patchReconScaleND R k φ₁ φ₂ θ₁ θ₂ δ)
        (patchReconOrder1ND R k φ₁ φ₂ θ₁ θ₂ δ) (patchReconOrder2ND R k φ₁ φ₂ θ₁ θ₂ δ) A_noisy)
      volume)
    (hnoise : ∀ (hs : 0 < patchReconScaleND R k φ₁ φ₂ θ₁ θ₂ δ),
      ∀ ζ ∈ Metric.closedBall (0 : Rd d) (patchReconCutoffND d R k φ₁ φ₂ θ₁ θ₂ α δ),
      ∀ j ∈ Finset.range (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ),
      ∀ ℓ ∈ Finset.range (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ),
        ‖A_noisy ζ (chebRealNode φ₁ φ₂ (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ) j)
            (chebRealNode θ₁ θ₂ (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ) ℓ) -
          scatteringAmpRealND k η
            (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k η hs hRL)
            (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ))
              (chebRealNode φ₁ φ₂ (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ) j)
              (chebRealNode θ₁ θ₂ (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ) ℓ))‖ ≤ δ) :
    let s := patchReconScaleND R k φ₁ φ₂ θ₁ θ₂ δ
    let N₁ := patchReconOrder1ND R k φ₁ φ₂ θ₁ θ₂ δ
    let N₂ := patchReconOrder2ND R k φ₁ φ₂ θ₁ θ₂ δ
    let ρ := patchReconCutoffND d R k φ₁ φ₂ θ₁ θ₂ α δ
    let η_L2 : L2R d := contrastExtL2ND hX hR hXsub η
    ((patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ * patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ : ℕ) : ℝ) ≤
      patchSampleComplexityConstND R k φ₁ φ₂ θ₁ θ₂ * (Real.log (1 / δ)) ^ ((8 : ℝ) / 5) ∧
    ∃ hmem : MemLp ((Metric.closedBall (0 : Rd d) ρ).indicator
        (patchChebDFTFourierEstND hd φ₁ φ₂ θ₁ θ₂ k s N₁ N₂ A_noisy)) 2 (volume : Measure (Rd d)),
      ‖patchChebDFTClosedFormReconND hd φ₁ φ₂ θ₁ θ₂ k s ρ N₁ N₂ A_noisy hmem - η_L2‖ ≤
        patchReconLogConstND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
          (Real.log (1 / δ)) ^ (-(2 * α / (5 * (2 * α + (d : ℝ))))) := by
  intro s N₁ N₂ ρ η_L2
  refine ⟨patchChebDFT_angular_sample_complexity_le hR hk hφ hθ hδ_pos hδ_le, ?_⟩
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hL : 0 < L := by linarith
  set C_rate := patchReconRateConst R k φ₁ φ₂ θ₁ θ₂
  have hCrate_pos : 0 < C_rate := patchReconRateConst_pos hR hk hφ hθ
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
  have hs_ge_smin : s_min ≤ s := by
    have hdiv : s_min ^ 5 ≤ Real.log (1 / δ) / (2 * C_rate) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hpow := Real.rpow_le_rpow (by positivity : 0 ≤ s_min ^ 5) hdiv
      (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast s_min 5, ← Real.rpow_mul (by positivity : 0 ≤ s_min)] at hpow
    have h5 : ((5 : ℕ) : ℝ) * ((1 : ℝ) / 5) = 1 := by norm_num
    rw [h5, Real.rpow_one] at hpow
    exact hpow
  have hks : |k| ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs_ge_smin
  have hs_double : L * k ^ 2 * M_η / Real.pi ≤ s :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs_ge_smin
  have hpi_le_s : Real.pi ≤ s := le_trans hs_min_ge_pi hs_ge_smin
  have hs_pos : 0 < s := lt_of_lt_of_le Real.pi_pos hpi_le_s
  have hs_ge1 : 1 ≤ s := hs_min_ge1.trans hs_ge_smin
  have hs_div_pi_ge1 : 1 ≤ s / Real.pi := (one_le_div Real.pi_pos).mpr hpi_le_s
  have hs_div_pi_pos : 0 < s / Real.pi := div_pos hs_pos Real.pi_pos
  have hden_pos : 0 < 2 * α + (d : ℝ) := by positivity
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hs_div_pi_pos _
  have hρs : Real.pi * ρ ≤ s := by
    have hexp_le1 : 2 / (2 * α + (d : ℝ)) ≤ 1 := by
      rw [div_le_one hden_pos]
      have hd_cast : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hρ_le : ρ ≤ s / Real.pi := by
      dsimp only [ρ, patchReconCutoffND]
      calc (s / Real.pi) ^ (2 / (2 * α + (d : ℝ)))
          ≤ (s / Real.pi) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs_div_pi_ge1 hexp_le1
        _ = s / Real.pi := Real.rpow_one _
    calc Real.pi * ρ ≤ Real.pi * (s / Real.pi) := mul_le_mul_of_nonneg_left hρ_le Real.pi_pos.le
      _ = s := mul_div_cancel₀ s Real.pi_pos.ne'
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
  set C_F : ℝ := (k ^ 2)⁻¹ * (1 / C_rate + 18 * C_amp) +
    L ^ (d + 1) * k ^ 2 * M_η ^ 2 / Real.pi
  have hF_err : ∀ ζ ∈ Metric.closedBall (0 : Rd d) ρ,
      ‖patchChebDFTFourierEstND hd φ₁ φ₂ θ₁ θ₂ k s N₁ N₂ A_noisy ζ -
        𝓕 (contrastExtND X η) ζ‖ ≤ C_F / s := fun ζ hζ => by
    have hpt := norm_patchChebDFTFourierEstND_sub_fourier_le hd hX hR hXsub hk hRL hφ hθ η hM_η hη
      hks hs_double hpi_le_s hρs hδ_pos.le A_noisy hζ (hnoise hs_pos ζ hζ)
    calc ‖patchChebDFTFourierEstND hd φ₁ φ₂ θ₁ θ₂ k s N₁ N₂ A_noisy ζ -
            𝓕 (contrastExtND X η) ζ‖
        ≤ (k ^ 2)⁻¹ * (δ * Real.exp (C_rate * s ^ 5) + 18 * C_amp / s) +
            L ^ (d + 1) * k ^ 2 * M_η ^ 2 / (Real.pi * s) := hpt
      _ ≤ (k ^ 2)⁻¹ * (1 / (C_rate * s) + 18 * C_amp / s) +
            L ^ (d + 1) * k ^ 2 * M_η ^ 2 / (Real.pi * s) := by gcongr
      _ = C_F / s := by dsimp only [C_F]; field_simp [hs_pos.ne', Real.pi_pos.ne', hCrate_pos.ne']
  let hmem := memLp_indicator_closedBall_of_sub_bound_ND hX hR hXsub η hρ_pos
    (by positivity : 0 ≤ C_F / s) hF_meas hF_err
  refine ⟨hmem, ?_⟩
  let B := Metric.closedBall (0 : Rd d) ρ
  have hball : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hband := norm_cgoBandlimitedReconND_sub_spectralProj_le hX hR hXsub η hρ_pos
    (by positivity : 0 ≤ C_F / s) hF_meas hF_err
  have htail := norm_sub_spectralProj_closedBall_le_of_sobolev_ND hX hR hXsub η hα hSH hρ_pos
    hsob_int hsob_le
  have hL2_tri : ‖patchChebDFTClosedFormReconND hd φ₁ φ₂ θ₁ θ₂ k s ρ N₁ N₂ A_noisy hmem - η_L2‖ ≤
      Real.sqrt (unitBallVol d) * (C_F / s) * ρ ^ ((d : ℝ) / 2) + S_H / ρ ^ α := by
    have hsplit : patchChebDFTClosedFormReconND hd φ₁ φ₂ θ₁ θ₂ k s ρ N₁ N₂ A_noisy hmem - η_L2 =
        (cgoBandlimitedReconND ρ (patchChebDFTFourierEstND hd φ₁ φ₂ θ₁ θ₂ k s N₁ N₂ A_noisy) hmem -
          spectralProj B hball η_L2) - (η_L2 - spectralProj B hball η_L2) := by
      unfold patchChebDFTClosedFormReconND; abel
    rw [hsplit]
    exact (norm_sub_le _ _).trans (add_le_add hband htail)
  have hρ_pow_d : (s / Real.pi)⁻¹ * ρ ^ ((d : ℝ) / 2) =
      (s / Real.pi) ^ (-(2 * α / (2 * α + (d : ℝ)))) := by
    dsimp only [ρ, patchReconCutoffND]
    rw [← Real.rpow_mul hs_div_pi_pos.le, ← Real.rpow_neg_one (s / Real.pi),
      ← Real.rpow_add hs_div_pi_pos]
    congr 1; field_simp [hden_pos.ne']; ring
  have hρ_pow_α : (ρ ^ α)⁻¹ = (s / Real.pi) ^ (-(2 * α / (2 * α + (d : ℝ)))) := by
    dsimp only [ρ, patchReconCutoffND]
    rw [← Real.rpow_mul hs_div_pi_pos.le, ← Real.rpow_neg hs_div_pi_pos.le]
    congr 1; field_simp [hden_pos.ne']
  have hpow_comb : Real.sqrt (unitBallVol d) * (C_F / s) * ρ ^ ((d : ℝ) / 2) + S_H / ρ ^ α =
      (Real.sqrt (unitBallVol d) * (C_F / Real.pi) + S_H) *
        (s / Real.pi) ^ (-(2 * α / (2 * α + (d : ℝ)))) := by
    have h1 : Real.sqrt (unitBallVol d) * (C_F / s) * ρ ^ ((d : ℝ) / 2) =
        Real.sqrt (unitBallVol d) * (C_F / Real.pi) *
          ((s / Real.pi)⁻¹ * ρ ^ ((d : ℝ) / 2)) := by
      field_simp [Real.pi_pos.ne', hs_pos.ne']
    have h2 : S_H / ρ ^ α = S_H * (ρ ^ α)⁻¹ := div_eq_mul_inv S_H (ρ ^ α)
    rw [h1, hρ_pow_d, h2, hρ_pow_α]; ring
  have hs_pow : (s / Real.pi) ^ (-(2 * α / (2 * α + (d : ℝ)))) =
      (Real.pi * (2 * C_rate) ^ ((1 : ℝ) / 5)) ^ (2 * α / (2 * α + (d : ℝ))) *
        (Real.log (1 / δ)) ^ (-(2 * α / (5 * (2 * α + (d : ℝ))))) := by
    have h2C_pos : 0 < (2 * C_rate) ^ ((1 : ℝ) / 5) := Real.rpow_pos_of_pos (by positivity) _
    have hs_fact : s / Real.pi =
        (Real.log (1 / δ)) ^ ((1 : ℝ) / 5) * (Real.pi * (2 * C_rate) ^ ((1 : ℝ) / 5))⁻¹ := by
      dsimp only [s, patchReconScaleND]
      change (Real.log (1 / δ) / (2 * C_rate)) ^ ((1 : ℝ) / 5) / Real.pi = _
      rw [Real.div_rpow hlog_pos.le (by positivity)]
      field_simp [Real.pi_pos.ne', h2C_pos.ne']
    rw [hs_fact, Real.mul_rpow (Real.rpow_nonneg hlog_pos.le _) (by positivity),
      ← Real.rpow_mul hlog_pos.le, Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), neg_neg, mul_comm]
    congr 2; field_simp [hden_pos.ne']
  calc ‖patchChebDFTClosedFormReconND hd φ₁ φ₂ θ₁ θ₂ k s ρ N₁ N₂ A_noisy hmem - η_L2‖
      ≤ Real.sqrt (unitBallVol d) * (C_F / s) * ρ ^ ((d : ℝ) / 2) + S_H / ρ ^ α := hL2_tri
    _ = (Real.sqrt (unitBallVol d) * (C_F / Real.pi) + S_H) *
          (s / Real.pi) ^ (-(2 * α / (2 * α + (d : ℝ)))) := hpow_comb
    _ = patchReconLogConstND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
          (Real.log (1 / δ)) ^ (-(2 * α / (5 * (2 * α + (d : ℝ))))) := by
        rw [hs_pow]
        dsimp only [patchReconLogConstND, C_rate, C_amp, C_F]
        ring

/-- **Zero-Noise Convergence of the Limited-Aperture 2D Chebyshev–DFT Error Bound:**
`C_patch · (log(1 / δ))^{-(2 α / (5 (2 α + d)))} → 0` as `δ → 0⁺`. -/
theorem patchChebDFTClosedFormReconND_tendsto_zero (d : ℕ) (X : Set (Rd d))
    (R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ : ℝ) (hα : 0 < α) :
    Tendsto
      (fun δ : ℝ => patchReconLogConstND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
        (Real.log (1 / δ)) ^ (-(2 * α / (5 * (2 * α + (d : ℝ))))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hexp_pos : 0 < 2 * α / (5 * (2 * α + (d : ℝ))) := by positivity
  have hinv_top : Tendsto (fun δ : ℝ => (1 : ℝ) / δ) (𝓝[>] (0 : ℝ)) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  have hlog_top : Tendsto (fun δ : ℝ => Real.log (1 / δ)) (𝓝[>] (0 : ℝ)) atTop :=
    Real.tendsto_log_atTop.comp hinv_top
  have hrpow_zero : Tendsto
      (fun δ : ℝ => (Real.log (1 / δ)) ^ (-(2 * α / (5 * (2 * α + (d : ℝ))))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (tendsto_rpow_neg_atTop hexp_pos).comp hlog_top
  simpa only [mul_zero] using
    hrpow_zero.const_mul (patchReconLogConstND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂)

end LimitedAperturePatchReconND

/-!
## Section 3: End-to-End Limited-Aperture Patch 2D Chebyshev–DFT → Banach Gauss–Newton (`∀ d ≥ 3`)
-/

section TwoStageLimitedApertureEndToEndND

theorem patchReconLogConstND_nonneg {d : ℕ} (X : Set (Rd d))
    {R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ : ℝ} (hR : 0 < R) (hk : k ≠ 0) (hRL : 2 * R < L)
    (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) (hM_η : 0 ≤ M_η) (hSH : 0 ≤ S_H) :
    0 ≤ patchReconLogConstND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ := by
  unfold patchReconLogConstND
  have hCrate_pos : 0 < patchReconRateConst R k φ₁ φ₂ θ₁ θ₂ :=
    patchReconRateConst_pos hR hk hφ hθ
  have hL : 0 < L := by linarith
  have hCamp : 0 ≤ k ^ 2 * Real.sqrt (volume X).toReal * M_η *
      (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d)) := by positivity
  have hCF : 0 ≤ (k ^ 2)⁻¹ * (1 / patchReconRateConst R k φ₁ φ₂ θ₁ θ₂ + 18 *
        (k ^ 2 * Real.sqrt (volume X).toReal * M_η *
          (Real.sqrt (volume X).toReal + Real.sqrt (L ^ d)))) +
      L ^ (d + 1) * k ^ 2 * M_η ^ 2 / Real.pi := by positivity
  exact mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)

/-- **Explicit Closed-Form Limited-Aperture Warm-Start Threshold `δ_patch_warm > 0`:**
below this noise level, Stage 1's limited-aperture 2D Chebyshev–DFT reconstructor automatically
lands inside Stage 2's Banach Gauss–Newton basin `‖η_coarse - η_star‖ ≤ R_b / 2`. -/
noncomputable def twoStagePatchWarmStartThresholdND (d : ℕ) (X : Set (Rd d))
    (R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b : ℝ) : ℝ :=
  min (patchReconLogThresholdND R k L M_η φ₁ φ₂ θ₁ θ₂)
    (Real.exp (-((max 1 (2 * patchReconLogConstND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ / R_b)) ^
      (5 * (2 * α + (d : ℝ)) / (2 * α)))))

theorem twoStagePatchWarmStartThresholdND_pos (d : ℕ) (X : Set (Rd d))
    (R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b : ℝ) :
    0 < twoStagePatchWarmStartThresholdND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b :=
  lt_min (patchReconLogThresholdND_pos R k L M_η φ₁ φ₂ θ₁ θ₂) (Real.exp_pos _)

theorem patchReconLogConstND_mul_rpow_le_half_Rb {d : ℕ} (X : Set (Rd d))
    {R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b δ : ℝ} (hR : 0 < R) (hk : k ≠ 0) (hRL : 2 * R < L)
    (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) (hM_η : 0 ≤ M_η) (hα : 0 < α) (hSH : 0 ≤ S_H) (hRb : 0 < R_b)
    (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ twoStagePatchWarmStartThresholdND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b) :
    patchReconLogConstND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
      (Real.log (1 / δ)) ^ (-(2 * α / (5 * (2 * α + (d : ℝ))))) ≤ R_b / 2 := by
  set C := patchReconLogConstND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂
  have hC_nn : 0 ≤ C := patchReconLogConstND_nonneg X hR hk hRL hφ hθ hM_η hSH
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
  have hApow_ge1 : (1 : ℝ) ≤ A ^ (5 * (2 * α + (d : ℝ)) / (2 * α)) :=
    Real.one_le_rpow hA_ge1 (by positivity)
  have hlog_pos : 0 < Real.log (1 / δ) := lt_of_lt_of_le one_pos (hApow_ge1.trans hlog_ge)
  have hA_le_rpow : A ≤ (Real.log (1 / δ)) ^ p := by
    have hpow := Real.rpow_le_rpow (by positivity) hlog_ge hp_pos.le
    rw [← Real.rpow_mul hA_pos.le] at hpow
    have hexp_one : 5 * (2 * α + (d : ℝ)) / (2 * α) * p = 1 := by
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

/-- **EXPLICIT CLOSED-FORM TWO-STAGE LIMITED-APERTURE PATCH → BANACH GAUSS–NEWTON OPERATOR
(`∀ d ≥ 3`):**
1. Stage 1 computes `η_coarse := projectToSupportedL2 hX (patchChebDFTClosedFormReconND ...)` from
   ONLY `O((log(1 / δ))^{8/5})` discrete Chebyshev samples strictly inside `[φ₁, φ₂] × [θ₁, θ₂]`;
2. Stage 2 runs `n` steps of closed-form Banach Gauss–Newton `lsGaussNewtonIter` initialized at
   `η_coarse`. -/
noncomputable def twoStagePatchChebDFTGaussNewtonReconND {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    (φ₁ φ₂ θ₁ θ₂ k s ρ : ℝ) (N₁ N₂ : ℕ) (A_noisy : Rd d → ℝ → ℝ → ℂ)
    (hmem : MemLp ((Metric.closedBall (0 : Rd d) ρ).indicator
      (patchChebDFTFourierEstND hd φ₁ φ₂ θ₁ θ₂ k s N₁ N₂ A_noisy)) 2 (volume : Measure (Rd d)))
    (ϕ_data : ι → L2R d) (n : ℕ) : SupportedL2 X hX :=
  let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
  let K := multiAnglePapoulisGerchbergCLMND hX Y hY hT
  let η_coarse := projectToSupportedL2 hX
    (patchChebDFTClosedFormReconND hd φ₁ φ₂ θ₁ θ₂ k s ρ N₁ N₂ A_noisy hmem)
  lsGaussNewtonIter S K ϕ_data η_coarse n

/-- **FLAGSHIP END-TO-END LIMITED-APERTURE PATCH 2D CHEBYSHEV–DFT → BANACH GAUSS–NEWTON THEOREM
(`∀ d ≥ 3`):**
even when Stage 1 observes the far-field scattering amplitude ONLY on an **arbitrarily small real
detector patch `[φ₁, φ₂] × [θ₁, θ₂] ⊂ S^{d-1}`** at `O((log(1 / δ))^{8/5})` discrete Chebyshev
nodes (ZERO full-sphere coverage, ZERO integrability hypotheses!), Stage 1 automatically lands
inside Stage 2's Gauss–Newton basin below explicit `δ_patch_warm > 0`, where Stage 2 achieves:
- **Clean doubly-exponential recovery** `≤ ρ₀ · (1 / 2)^{2^n - 1} → 0`, AND
- **Noisy optimal linear recovery `≤ 5 κ δ_gn`** in `⌈log₂(ρ₀ / (κ δ_gn))⌉` iterations! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem twoStage_limitedAperture_patch_to_gaussNewton_endToEnd_ND {d : ℕ} {ι : Type*}
    [Fintype ι] [Nonempty ι] (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {φ₁ φ₂ θ₁ θ₂ : ℝ} (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂)
    {M_η α S_H : ℝ} (hM_η : 0 ≤ M_η) (hα : 0 < α) (hSH : 0 ≤ S_H) :
    let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
    let κ := Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹
    ∃ R_b : ℝ, 0 < R_b ∧
      0 < twoStagePatchWarmStartThresholdND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b ∧
      ∀ (η : LInfRd d X), ‖η‖ ≤ M_η →
        ‖lInfToSupportedL2ND hX hR hXsub η‖ ≤ R_b / 2 →
        Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2) volume →
        (∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2 ≤ S_H ^ 2) →
        ∀ {δ : ℝ}, 0 < δ →
          δ ≤ twoStagePatchWarmStartThresholdND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b →
        ∀ (A_noisy : Rd d → ℝ → ℝ → ℂ),
          AEStronglyMeasurable
            (patchChebDFTFourierEstND hd φ₁ φ₂ θ₁ θ₂ k (patchReconScaleND R k φ₁ φ₂ θ₁ θ₂ δ)
              (patchReconOrder1ND R k φ₁ φ₂ θ₁ θ₂ δ) (patchReconOrder2ND R k φ₁ φ₂ θ₁ θ₂ δ)
              A_noisy) volume →
          (∀ (hs : 0 < patchReconScaleND R k φ₁ φ₂ θ₁ θ₂ δ),
            ∀ ζ ∈ Metric.closedBall (0 : Rd d) (patchReconCutoffND d R k φ₁ φ₂ θ₁ θ₂ α δ),
            ∀ j ∈ Finset.range (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ),
            ∀ ℓ ∈ Finset.range (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ),
              ‖A_noisy ζ (chebRealNode φ₁ φ₂ (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ) j)
                  (chebRealNode θ₁ θ₂ (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ) ℓ) -
                scatteringAmpRealND k η
                  (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • ζ) k η hs hRL)
                  (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • ζ))
                    (chebRealNode φ₁ φ₂ (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ) j)
                    (chebRealNode θ₁ θ₂ (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ) ℓ))‖ ≤ δ) →
          let s := patchReconScaleND R k φ₁ φ₂ θ₁ θ₂ δ
          let N₁ := patchReconOrder1ND R k φ₁ φ₂ θ₁ θ₂ δ
          let N₂ := patchReconOrder2ND R k φ₁ φ₂ θ₁ θ₂ δ
          let ρ := patchReconCutoffND d R k φ₁ φ₂ θ₁ θ₂ α δ
          let ρ₀ := patchReconLogConstND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
            (Real.log (1 / δ)) ^ (-(2 * α / (5 * (2 * α + (d : ℝ)))))
          let η_star := lInfToSupportedL2ND hX hR hXsub η
          ((patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ * patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ : ℕ) : ℝ) ≤
            patchSampleComplexityConstND R k φ₁ φ₂ θ₁ θ₂ * (Real.log (1 / δ)) ^ ((8 : ℝ) / 5) ∧
          (∀ j ℓ : ℕ,
            chebRealNode φ₁ φ₂ (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ) j ∈ Set.Icc φ₁ φ₂ ∧
            chebRealNode θ₁ θ₂ (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ) ℓ ∈ Set.Icc θ₁ θ₂) ∧
          ∃ hmem : MemLp ((Metric.closedBall (0 : Rd d) ρ).indicator
              (patchChebDFTFourierEstND hd φ₁ φ₂ θ₁ θ₂ k s N₁ N₂ A_noisy)) 2
              (volume : Measure (Rd d)),
            (‖twoStagePatchChebDFTGaussNewtonReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
                (hnorm.trans_lt hα1) φ₁ φ₂ θ₁ θ₂ k s ρ N₁ N₂ A_noisy hmem
                (S.forwardMap η_star) 0 - η_star‖ ≤ ρ₀ ∧ ρ₀ ≤ R_b / 2) ∧
            ((∀ n : ℕ,
                ‖twoStagePatchChebDFTGaussNewtonReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
                  (hnorm.trans_lt hα1) φ₁ φ₂ θ₁ θ₂ k s ρ N₁ N₂ A_noisy hmem
                  (S.forwardMap η_star) n - η_star‖ ≤ ρ₀ * (1 / 2 : ℝ) ^ (2 ^ n - 1)) ∧
              Tendsto (twoStagePatchChebDFTGaussNewtonReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
                (hnorm.trans_lt hα1) φ₁ φ₂ θ₁ θ₂ k s ρ N₁ N₂ A_noisy hmem (S.forwardMap η_star))
                atTop (𝓝 η_star)) ∧
            (∀ (ϕ_δ : ι → L2R d) (δ_gn : ℝ),
              0 ≤ δ_gn → 4 * κ * δ_gn ≤ R_b / 2 →
              ‖ϕ_δ - S.forwardMap η_star‖ ≤ δ_gn →
              (∀ n : ℕ,
                ‖twoStagePatchChebDFTGaussNewtonReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
                  (hnorm.trans_lt hα1) φ₁ φ₂ θ₁ θ₂ k s ρ N₁ N₂ A_noisy hmem ϕ_δ n - η_star‖ ≤
                  (1 / 2 : ℝ) ^ n * ρ₀ + 4 * κ * δ_gn) ∧
              (0 < δ_gn → ∀ n : ℕ,
                Nat.ceil (Real.log (ρ₀ / (κ * δ_gn)) / Real.log 2) ≤ n →
                ‖twoStagePatchChebDFTGaussNewtonReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
                  (hnorm.trans_lt hα1) φ₁ φ₂ θ₁ θ₂ k s ρ N₁ N₂ A_noisy hmem ϕ_δ n - η_star‖ ≤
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
  refine ⟨R_b, hRb_pos, twoStagePatchWarmStartThresholdND_pos d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b,
    ?_⟩
  intro η hη hη_bas hsob_int hsob_le δ hδ_pos hδ_warm A_noisy hF_meas hnoise s N₁ N₂ ρ ρ₀ η_star
  have hδ_stage1 : δ ≤ patchReconLogThresholdND R k L M_η φ₁ φ₂ θ₁ θ₂ :=
    hδ_warm.trans (min_le_left _ _)
  obtain ⟨hsamp, hmem, hstage1_L2⟩ := patchChebDFTClosedFormReconND_log_rate hd hX hR hXsub hk hRL
    hφ hθ η hM_η hη hα hSH hsob_int hsob_le hδ_pos hδ_stage1 A_noisy hF_meas hnoise
  have hρ₀_le : ρ₀ ≤ R_b / 2 :=
    patchReconLogConstND_mul_rpow_le_half_Rb X hR hk hRL hφ hθ hM_η hα hSH hRb_pos hδ_pos hδ_warm
  set η_coarse : SupportedL2 X hX :=
    projectToSupportedL2 hX
      (patchChebDFTClosedFormReconND hd φ₁ φ₂ θ₁ θ₂ k s ρ N₁ N₂ A_noisy hmem)
  have hcoarse_err : ‖η_coarse - η_star‖ ≤ ρ₀ :=
    (norm_projectToSupportedL2_sub_lInfToSupportedL2ND_le hX hR hXsub _ η).trans hstage1_L2
  have hgn := hwarm η_star η_coarse ρ₀ hη_bas hcoarse_err hρ₀_le
  refine ⟨hsamp, fun j ℓ => ⟨chebRealNode_mem_Icc hφ _ j, chebRealNode_mem_Icc hθ _ ℓ⟩,
    hmem, ⟨?_, hρ₀_le⟩, hgn.1, hgn.2⟩
  simpa only [twoStagePatchChebDFTGaussNewtonReconND, lsGaussNewtonIter_zero] using hcoarse_err

end TwoStageLimitedApertureEndToEndND

end MathlibExt.Analysis.Scattering.ConstructiveLimitedApertureChebyshevDFTReconND
