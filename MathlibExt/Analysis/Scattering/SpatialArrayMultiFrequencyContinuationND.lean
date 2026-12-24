/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND
public import MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND

/-!
# Spatial-Point-Sensor-Array Vacuum-Initialized Multi-Frequency Beyond-Born Continuation
(`∀ d ≥ 3` Riesz–Helmholtz & Literal 3D Outgoing Helmholtz PDE)

Track A Central Spine **Step 35**: fuses **Step 33** (`SpatialArrayBeyondBornDBIMTomographyND`)
directly with **Step 34** (`MultiFrequencyBeyondBornContinuationND`) across BOTH all-dimension
`d ≥ 3` Riesz–Helmholtz volume scattering AND the **literal 3D outgoing Helmholtz PDE**, yielding
a **100% spatial-point-sensor-array-in, vacuum-initialized, regularity-blind, beyond-Born
multi-frequency solver** requiring:
- **ZERO Born smallness bound** at target high frequency `ω = 1` (`‖S(1).G‖ * ‖η_*‖` unrestricted!);
- **ZERO prior guess `η₀` and ZERO Stage-1 CGO measurement** (initialized automatically at explicit
  low frequency `ω_0 ∈ (0, 1]` via 1-step linear Papoulis–Gerchberg Born inversion directly from
  raw low-frequency Cartesian spatial point-sensor readings `y_seq 0`!);
- **ZERO frequency-domain inputs, ZERO integrals, ZERO measurability on `y_seq`**, and **ZERO
  `(β, S_meas)` regularity oracles** (Lepskii selects the optimal dyadic Fourier truncation order
  automatically at EVERY frequency stage `j = 0, …, M`!);
- **ZERO error accumulation across all `M` frequency stages** (`≤ 10 * κ_path * δ_gn`, achieving
  the minimax-optimal spatial-array rate `O(ε_s^{2β / (2β + d)})` at target frequency `ω = 1`),
  paired with `Helmholtz3DBeyondBornPhysicalWavefieldCert` certified at **EVERY** `ω ∈ [0, 1]`!

## Main Results

1. **All-Dimension (`∀ d ≥ 1`, `0 < α_r < d / 2`) Riesz–Helmholtz Frequency-Swept Continuity,
   Automatic Low-Frequency Born-Ball Entry & Multi-Frequency Continuation (`Section 1`):**
   - `norm_rieszGreenND_zero`, `norm_rieszGreenND_sub_le`, `norm_rieszVolumeBilinND_sub_le`,
     `norm_planeWaveFunND_sub_le`, `norm_incidentPlaneWaveND_sub_le`,
     `norm_rieszMaskedMeasBilinND_sub_le`, `maxDirNormND`,
     `norm_multiAngleVolumeBilinND_freqScale_sub_le`,
     `norm_multiAngleMeasBilinND_freqScale_sub_le`,
     `norm_multiAngleIncidentWaveND_freqScale_sub_le`: explicit `d`-dim wavenumber Lipschitz bounds.
   - `rieszNDFreqScaledSystem` & `continuousOnSystem_multiAngleRieszND_freqScale`: full operator-
     norm continuity of frequency-swept `d`-dim Riesz–Helmholtz systems on `[0, 1]`.
   - `exists_lowFreq_bornBall_entry_rieszND` & `rieszND_vacuum_to_highFreq_beyondBorn_continuation`:
     automatic low-frequency Born-ball entry (`‖(S_d ω_0).G‖ * ‖η_*‖ < 1 / 2`) and full
     multi-frequency beyond-Born continuation in EVERY dimension `d ≥ 1`.
2. **100% Spatial-Point-Sensor-Array-In, Vacuum-Initialized, Multi-Frequency Beyond-Born Solvers
   (`∀ d ≥ 3` Riesz–Helmholtz & Literal 3D Outgoing Helmholtz PDE, `Section 2`):**
   - `spatialArrayMultiFreqSynthSeqND`, `spatialArrayMultiFreqInitND`,
     `spatialArrayMultiFreqChainND`, `spatialArrayMultiFreqFinalRefineND`: pure raw-spatial-grid
     multi-frequency DBIM algorithm driven exclusively by `y_seq : ℕ → ι → (Fin d → Fin N_s) → ℂ`.
   - `spatialArray_multiFreq_beyondBorn_continuation_ND` (`∀ d ≥ 3`): certified non-resonance at
     every stage `0 ≤ j ≤ M`, ZERO error accumulation across all `M` stages, and optimal final
     floor `≤ 10 * κ_path * δ_gn` (minimax `O(ε_s^{2β / (2β + d)})`) from raw spatial sensors!
   - `helmholtz3D_spatialArray_multiFreq_beyondBorn_continuation` (Literal 3D Outgoing Helmholtz):
     simultaneously certifies `Helmholtz3DBeyondBornPhysicalWavefieldCert` at EVERY `ω ∈ [0, 1]`
     (Lippmann–Schwinger + whole-space distributional PDE + classical exterior PDE + `O(r⁻²)`
     far-field + Sommerfeld radiation) AND full spatial-point-sensor vacuum-initialized
     multi-frequency beyond-Born continuation up to target frequency `ω = 1`!
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.SpatialArrayMultiFrequencyContinuationND

open Filter Topology Metric Set MeasureTheory FourierTransform _root_.InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.SuperEwaldWitnesses
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND
open MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND
open MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND
open MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND
open MathlibExt.Analysis.Scattering.FullyDiscreteStage2SensorArrayND
open MathlibExt.Analysis.Scattering.SpatialSensorArrayDFTTomographyND
open MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND
open MathlibExt.Analysis.Scattering.HomotopyContinuationBeyondBornPathND
open MathlibExt.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND
open MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND

/-!
## Section 1: All-Dimension (`∀ d ≥ 1`) Riesz–Helmholtz Frequency Continuity & Continuation
-/

section RieszNDFreqContinuity

private theorem norm_clm2_sub_apply_le_mul_nd {𝕜 E U F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup U] [NormedSpace 𝕜 U]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (A B : E →L[𝕜] U →L[𝕜] F) (η : E) (v : U) {C_AB B_v : ℝ}
    (hAB : ‖A - B‖ ≤ C_AB) (hv : ‖v‖ ≤ B_v) :
    ‖A η v - B η v‖ ≤ C_AB * ‖η‖ * B_v := by
  have h1 : A η v - B η v = ((A - B) η) v := rfl
  rw [h1]
  calc ‖((A - B) η) v‖
      ≤ ‖(A - B) η‖ * ‖v‖ := ((A - B) η).le_opNorm v
    _ ≤ (‖A - B‖ * ‖η‖) * B_v :=
        mul_le_mul ((A - B).le_opNorm η) hv (norm_nonneg v)
          (mul_nonneg (norm_nonneg (A - B)) (norm_nonneg η))
    _ ≤ (C_AB * ‖η‖) * B_v :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAB (norm_nonneg η))
          ((norm_nonneg v).trans hv)

private theorem lintegral_eNorm_sq_mul_le_ND_aux {d : ℕ} {X : Set (Rd d)} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfRd d X) :
    (∫⁻ y in X, ‖(η : L2R d) y * u y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u‖ := by
  let μX : Measure (Rd d) := (volume : Measure (Rd d)).restrict X
  have hmeas_mul : AEStronglyMeasurable (fun y : Rd d => u y * (η : L2R d) y) μX :=
    (Lp.aestronglyMeasurable u).mul (Lp.aestronglyMeasurable (η : L2R d)).restrict
  have heLp_eq : (∫⁻ y in X, ‖(η : L2R d) y * u y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
      eLpNorm (fun y : Rd d => u y * (η : L2R d) y) 2 μX := by
    have hcomm : (fun y : Rd d => ‖(η : L2R d) y * u y‖ₑ ^ (2 : ℝ)) =
        fun y : Rd d => ‖u y * (η : L2R d) y‖ₑ ^ (2 : ℝ) := by
      ext y; rw [mul_comm]
    rw [hcomm, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hmeas_mul,
      eLpNorm'_eq_lintegral_eNorm]
    simp [μX]
  rw [heLp_eq]
  have htop := eLpNorm_le_eLpNorm_top_mul_eLpNorm (g := ((η : L2R d) : Rd d → ℂ)) 2
    (fun a b : ℂ => a * b) 1 continuous_mul (Lp.aestronglyMeasurable u)
    (Eventually.of_forall fun _ => by simp)
  rw [ENNReal.coe_one, one_mul] at htop
  have hη_res : eLpNorm ((η : L2R d) : Rd d → ℂ) 2 μX ≤ eLpNorm ((η : L2R d) : Rd d → ℂ) 2 volume :=
    eLpNorm_mono_measure _ Measure.restrict_le_self
  have hu_eq : eLpNorm (u : Rd d → ℂ) ∞ μX = ENNReal.ofReal ‖u‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp u).eLpNorm_ne_top]
  have hη_eq : eLpNorm ((η : L2R d) : Rd d → ℂ) 2 volume = ENNReal.ofReal ‖η‖ := by
    change eLpNorm ((η : L2R d) : Rd d → ℂ) 2 volume = ENNReal.ofReal ‖(η : L2R d)‖
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp (η : L2R d)).eLpNorm_ne_top]
  calc eLpNorm (fun y : Rd d => u y * (η : L2R d) y) 2 μX
      ≤ eLpNorm (u : Rd d → ℂ) ∞ μX * eLpNorm ((η : L2R d) : Rd d → ℂ) 2 μX := htop
    _ ≤ eLpNorm (u : Rd d → ℂ) ∞ μX * eLpNorm ((η : L2R d) : Rd d → ℂ) 2 volume :=
        mul_le_mul_of_nonneg_left hη_res zero_le
    _ = ENNReal.ofReal ‖u‖ * ENNReal.ofReal ‖η‖ := by rw [hu_eq, hη_eq]
    _ = ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u‖ := mul_comm _ _

/-- Norm of the zero-frequency Riesz–Helmholtz kernel `G_{0, α}(z) = ‖z‖^{-α}` for `z ≠ 0`. -/
theorem norm_rieszGreenND_zero {d : ℕ} (α_r : ℝ) {z : Rd d} (hz : z ≠ 0) :
    ‖rieszGreenND 0 α_r z‖ = (‖z‖ ^ α_r)⁻¹ := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  unfold rieszGreenND
  simp only [hz, ↓reduceIte, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
    one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hz_pos.le α_r)]

/-- Pointwise wavenumber Lipschitz bound on the `d`-dimensional Riesz–Helmholtz kernel:
`‖G_{k₁, α}(z) - G_{k₂, α}(z)‖ ≤ |k₁ - k₂| * ‖z‖ * ‖G_{0, α}(z)‖` for ALL `z : ℝᵈ`. -/
theorem norm_rieszGreenND_sub_le {d : ℕ} (k₁ k₂ α_r : ℝ) (z : Rd d) :
    ‖rieszGreenND k₁ α_r z - rieszGreenND k₂ α_r z‖ ≤
      |k₁ - k₂| * ‖z‖ * ‖rieszGreenND 0 α_r z‖ := by
  by_cases hz : z = 0
  · subst hz; simp [rieszGreenND]
  · have hnz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hden_pos : 0 < ‖z‖ ^ α_r := Real.rpow_pos_of_pos hnz_pos α_r
    rw [norm_rieszGreenND_zero α_r hz]
    unfold rieszGreenND
    simp only [hz, ↓reduceIte]
    rw [← sub_div, norm_div]
    have harg1 : Complex.I * (k₁ : ℂ) * (‖z‖ : ℂ) = Complex.I * ((k₁ * ‖z‖ : ℝ) : ℂ) := by
      push_cast; ring
    have harg2 : Complex.I * (k₂ : ℂ) * (‖z‖ : ℂ) = Complex.I * ((k₂ * ‖z‖ : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg1, harg2]
    have hnum : ‖Complex.exp (Complex.I * ((k₁ * ‖z‖ : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((k₂ * ‖z‖ : ℝ) : ℂ))‖ ≤ |k₁ - k₂| * ‖z‖ := by
      have h1 := norm_exp_I_mul_sub_le (k₁ * ‖z‖) (k₂ * ‖z‖)
      have h2 : |k₁ * ‖z‖ - k₂ * ‖z‖| = |k₁ - k₂| * ‖z‖ := by
        rw [← sub_mul, abs_mul, abs_of_nonneg (norm_nonneg z)]
      rwa [h2] at h1
    have hden : ‖((‖z‖ ^ α_r : ℝ) : ℂ)‖ = ‖z‖ ^ α_r := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden_pos]
    rw [hden, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hden_pos.le)

/-- Explicit wavenumber local Lipschitz bound on the `d`-dim Riesz–Helmholtz volume propagator
`rieszVolumeBilinND`:
`‖V_{k₁} - V_{k₂}‖ ≤ (|k₁² - k₂²| + k₂² * (2 R) * |k₁ - k₂|) * rieszKernelConst d α_r R`. -/
theorem norm_rieszVolumeBilinND_sub_le {d : ℕ} (hd : 1 ≤ d) (k₁ k₂ : ℝ) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R) {X : Set (Rd d)}
    (hX : MeasurableSet X) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) :
    ‖rieszVolumeBilinND hd k₁ hαr0 hαrd hR hX hXsub -
        rieszVolumeBilinND hd k₂ hαr0 hαrd hR hX hXsub‖ ≤
      (|k₁ ^ 2 - k₂ ^ 2| + k₂ ^ 2 * (2 * R) * |k₁ - k₂|) * rieszKernelConst d α_r R := by
  let C_k : ℝ := |k₁ ^ 2 - k₂ ^ 2| + k₂ ^ 2 * (2 * R) * |k₁ - k₂|
  have hCk_nn : 0 ≤ C_k := by dsimp only [C_k]; positivity
  have hKC_nn : 0 ≤ rieszKernelConst d α_r R := rieszKernelConst_nonneg d α_r R
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  change ‖rieszVolumeOpND hd k₁ hαr0 hαrd hR hX hXsub η u -
      rieszVolumeOpND hd k₂ hαr0 hαrd hR hX hXsub η u‖ ≤ _
  let μX : Measure (Rd d) := (volume : Measure (Rd d)).restrict X
  have hcoe : ((rieszVolumeOpND hd k₁ hαr0 hαrd hR hX hXsub η u -
        rieszVolumeOpND hd k₂ hαr0 hαrd hR hX hXsub η u : LInfRd d X) : Rd d → ℂ) =ᵐ[μX]
      fun x => rieszVolumeRawND k₁ α_r η u x - rieszVolumeRawND k₂ α_r η u x := by
    filter_upwards [Lp.coeFn_sub (rieszVolumeOpND hd k₁ hαr0 hαrd hR hX hXsub η u)
      (rieszVolumeOpND hd k₂ hαr0 hαrd hR hX hXsub η u),
      rieszVolumeOpND_coeFn hd k₁ hαr0 hαrd hR hX hXsub η u,
      rieszVolumeOpND_coeFn hd k₂ hαr0 hαrd hR hX hXsub η u] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hpt : ∀ x ∈ X, ‖rieszVolumeRawND k₁ α_r η u x - rieszVolumeRawND k₂ α_r η u x‖ ≤
      C_k * rieszKernelConst d α_r R * ‖η‖ * ‖u‖ := fun x hx => by
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hx
    unfold rieszVolumeRawND
    have hint1 := (integrable_rieszGreenND_mul hd k₁ hαr0 hαrd hR hXsub η u hx).1
    have hint2 := (integrable_rieszGreenND_mul hd k₂ hαr0 hαrd hR hXsub η u hx).1
    have hsplit : ((k₁ ^ 2 : ℝ) : ℂ) *
          (∫ y in X, rieszGreenND k₁ α_r (x - y) * ((η : L2R d) y * u y)) -
        ((k₂ ^ 2 : ℝ) : ℂ) *
          (∫ y in X, rieszGreenND k₂ α_r (x - y) * ((η : L2R d) y * u y)) =
        (((k₁ ^ 2 - k₂ ^ 2 : ℝ) : ℂ) *
          ∫ y in X, rieszGreenND k₁ α_r (x - y) * ((η : L2R d) y * u y)) +
        ((k₂ ^ 2 : ℝ) : ℂ) *
          ∫ y in X, (rieszGreenND k₁ α_r (x - y) - rieszGreenND k₂ α_r (x - y)) *
            ((η : L2R d) y * u y) := by
      have hsub_int : (∫ y in X, rieszGreenND k₁ α_r (x - y) * ((η : L2R d) y * u y)) -
            (∫ y in X, rieszGreenND k₂ α_r (x - y) * ((η : L2R d) y * u y)) =
          ∫ y in X, (rieszGreenND k₁ α_r (x - y) - rieszGreenND k₂ α_r (x - y)) *
            ((η : L2R d) y * u y) := by
        rw [← integral_sub hint1 hint2]
        refine integral_congr_ae (Eventually.of_forall fun _ => by ring)
      rw [← hsub_int]
      push_cast; ring
    rw [hsplit]
    have hbd1 : ‖((k₁ ^ 2 - k₂ ^ 2 : ℝ) : ℂ) *
        ∫ y in X, rieszGreenND k₁ α_r (x - y) * ((η : L2R d) y * u y)‖ ≤
        |k₁ ^ 2 - k₂ ^ 2| * (rieszKernelConst d α_r R * ‖η‖ * ‖u‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (integrable_rieszGreenND_mul hd k₁ hαr0 hαrd hR hXsub η u hx).2 (abs_nonneg _)
    have hbd2_int : ‖∫ y in X, (rieszGreenND k₁ α_r (x - y) - rieszGreenND k₂ α_r (x - y)) *
        ((η : L2R d) y * u y)‖ ≤
        (2 * R * |k₁ - k₂|) * (rieszKernelConst d α_r R * ‖η‖ * ‖u‖) := by
      have hint0 := (integrable_rieszGreenND_mul hd 0 hαr0 hαrd hR hXsub η u hx).1
      have hdom : Integrable (fun y : Rd d =>
          (2 * R * |k₁ - k₂|) * ‖rieszGreenND 0 α_r (x - y) * ((η : L2R d) y * u y)‖) μX :=
        hint0.norm.const_mul (2 * R * |k₁ - k₂|)
      have hdiff_int : Integrable (fun y : Rd d =>
          (rieszGreenND k₁ α_r (x - y) - rieszGreenND k₂ α_r (x - y)) *
            ((η : L2R d) y * u y)) μX := by
        have heq : (fun y : Rd d =>
            (rieszGreenND k₁ α_r (x - y) - rieszGreenND k₂ α_r (x - y)) *
              ((η : L2R d) y * u y)) =
            fun y => rieszGreenND k₁ α_r (x - y) * ((η : L2R d) y * u y) -
              rieszGreenND k₂ α_r (x - y) * ((η : L2R d) y * u y) := by ext y; ring
        rw [heq]; exact hint1.sub hint2
      have hae_le : (fun y : Rd d =>
            ‖(rieszGreenND k₁ α_r (x - y) - rieszGreenND k₂ α_r (x - y)) *
              ((η : L2R d) y * u y)‖) ≤ᵐ[μX]
          fun y : Rd d =>
            (2 * R * |k₁ - k₂|) * ‖rieszGreenND 0 α_r (x - y) * ((η : L2R d) y * u y)‖ := by
        filter_upwards [ae_restrict_mem hX] with y hy
        have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
        have hxy : ‖x - y‖ ≤ 2 * R := by linarith [norm_sub_le x y, hxR, hyR]
        have hker := norm_rieszGreenND_sub_le k₁ k₂ α_r (x - y)
        have hker2 : ‖rieszGreenND k₁ α_r (x - y) - rieszGreenND k₂ α_r (x - y)‖ ≤
            (2 * R * |k₁ - k₂|) * ‖rieszGreenND 0 α_r (x - y)‖ := by
          calc ‖rieszGreenND k₁ α_r (x - y) - rieszGreenND k₂ α_r (x - y)‖
              ≤ |k₁ - k₂| * ‖x - y‖ * ‖rieszGreenND 0 α_r (x - y)‖ := hker
            _ ≤ |k₁ - k₂| * (2 * R) * ‖rieszGreenND 0 α_r (x - y)‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hxy (abs_nonneg _)) (norm_nonneg _)
            _ = (2 * R * |k₁ - k₂|) * ‖rieszGreenND 0 α_r (x - y)‖ := by ring
        rw [norm_mul (rieszGreenND k₁ α_r (x - y) - rieszGreenND k₂ α_r (x - y)),
          norm_mul (rieszGreenND 0 α_r (x - y)), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hker2 (norm_nonneg ((η : L2R d) y * u y))
      have h0_norm : ∫ y in X, ‖rieszGreenND 0 α_r (x - y) * ((η : L2R d) y * u y)‖ ≤
          rieszKernelConst d α_r R * ‖η‖ * ‖u‖ := by
        have hHolder : ∫⁻ y, ‖rieszGreenND 0 α_r (x - y) * ((η : L2R d) y * u y)‖ₑ ∂μX ≤
            ENNReal.ofReal (rieszKernelConst d α_r R * ‖η‖ * ‖u‖) := by
          have hG_mble : Measurable (fun y : Rd d => rieszGreenND 0 α_r (x - y)) :=
            (measurable_rieszGreenND 0 α_r).comp (measurable_const.sub measurable_id)
          have hηu_mble : AEStronglyMeasurable (fun y : Rd d => (η : L2R d) y * u y) μX :=
            (Lp.aestronglyMeasurable (η : L2R d)).restrict.mul (Lp.aestronglyMeasurable u)
          have hmul_eq : (fun y : Rd d => ‖rieszGreenND 0 α_r (x - y) * ((η : L2R d) y * u y)‖ₑ) =
              fun y : Rd d => ‖rieszGreenND 0 α_r (x - y)‖ₑ * ‖(η : L2R d) y * u y‖ₑ := by
            ext y; simp
          rw [hmul_eq]
          have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq μX Real.HolderConjugate.two_two
            hG_mble.eNorm.aemeasurable hηu_mble.eNorm
          have hconst_nn : 0 ≤ unitBallVolConst d * ((d : ℝ) / ((d : ℝ) - 2 * α_r)) *
              (2 * R) ^ ((d : ℝ) - 2 * α_r) := by
            have hω : 0 < unitBallVolConst d := by
              unfold unitBallVolConst
              exact div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d)
                (Real.Gamma_pos_of_pos (by positivity))
            have hd_sub : 0 < (d : ℝ) - 2 * α_r := sub_pos.mpr hαrd
            positivity
          have hG_sq : (∫⁻ y, ‖rieszGreenND 0 α_r (x - y)‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) ≤
              ENNReal.ofReal (rieszKernelConst d α_r R) := by
            have hr2 : (fun y : Rd d => ‖rieszGreenND 0 α_r (x - y)‖ₑ ^ (2 : ℝ)) =
                fun y : Rd d => ‖rieszGreenND 0 α_r (x - y)‖ₑ ^ (2 : ℕ) := by
              ext y; exact ENNReal.rpow_two _
            rw [hr2]
            calc (∫⁻ y, ‖rieszGreenND 0 α_r (x - y)‖ₑ ^ (2 : ℕ) ∂μX) ^ (1 / 2 : ℝ)
                ≤ (ENNReal.ofReal (unitBallVolConst d * ((d : ℝ) / ((d : ℝ) - 2 * α_r)) *
                    (2 * R) ^ ((d : ℝ) - 2 * α_r))) ^ (1 / 2 : ℝ) :=
                  ENNReal.rpow_le_rpow
                    (lintegral_eNorm_sq_rieszGreenND_sub_le hd 0 hαr0 hαrd hR hX hXsub hx)
                    (by norm_num)
              _ = ENNReal.ofReal ((unitBallVolConst d * ((d : ℝ) / ((d : ℝ) - 2 * α_r)) *
                    (2 * R) ^ ((d : ℝ) - 2 * α_r)) ^ (1 / 2 : ℝ)) :=
                  ENNReal.ofReal_rpow_of_nonneg hconst_nn (by norm_num)
              _ = ENNReal.ofReal (rieszKernelConst d α_r R) := by
                  rw [rieszKernelConst, Real.sqrt_eq_rpow]
          calc ∫⁻ y, ‖rieszGreenND 0 α_r (x - y)‖ₑ * ‖(η : L2R d) y * u y‖ₑ ∂μX
              ≤ (∫⁻ y, ‖rieszGreenND 0 α_r (x - y)‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) *
                  (∫⁻ y, ‖(η : L2R d) y * u y‖ₑ ^ (2 : ℝ) ∂μX) ^ (1 / 2 : ℝ) := h1
            _ ≤ ENNReal.ofReal (rieszKernelConst d α_r R) *
                  (ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u‖) :=
                mul_le_mul' hG_sq (lintegral_eNorm_sq_mul_le_ND_aux η u)
            _ = ENNReal.ofReal (rieszKernelConst d α_r R * ‖η‖ * ‖u‖) := by
                rw [← ENNReal.ofReal_mul (norm_nonneg η), ← ENNReal.ofReal_mul hKC_nn, mul_assoc]
        calc ∫ y in X, ‖rieszGreenND 0 α_r (x - y) * ((η : L2R d) y * u y)‖
            = (∫⁻ y, ‖rieszGreenND 0 α_r (x - y) * ((η : L2R d) y * u y)‖ₑ ∂μX).toReal :=
              integral_norm_eq_lintegral_eNorm hint0.1
          _ ≤ (ENNReal.ofReal (rieszKernelConst d α_r R * ‖η‖ * ‖u‖)).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top hHolder
          _ = rieszKernelConst d α_r R * ‖η‖ * ‖u‖ := ENNReal.toReal_ofReal (by positivity)
      calc ‖∫ y in X, (rieszGreenND k₁ α_r (x - y) - rieszGreenND k₂ α_r (x - y)) *
              ((η : L2R d) y * u y)‖
          ≤ ∫ y in X, ‖(rieszGreenND k₁ α_r (x - y) - rieszGreenND k₂ α_r (x - y)) *
              ((η : L2R d) y * u y)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y in X, (2 * R * |k₁ - k₂|) *
              ‖rieszGreenND 0 α_r (x - y) * ((η : L2R d) y * u y)‖ :=
            integral_mono_ae hdiff_int.norm hdom hae_le
        _ = (2 * R * |k₁ - k₂|) *
              ∫ y in X, ‖rieszGreenND 0 α_r (x - y) * ((η : L2R d) y * u y)‖ :=
            integral_const_mul _ _
        _ ≤ (2 * R * |k₁ - k₂|) * (rieszKernelConst d α_r R * ‖η‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left h0_norm (by positivity)
    have hbd2 : ‖((k₂ ^ 2 : ℝ) : ℂ) *
        ∫ y in X, (rieszGreenND k₁ α_r (x - y) - rieszGreenND k₂ α_r (x - y)) *
          ((η : L2R d) y * u y)‖ ≤
        k₂ ^ 2 * (2 * R) * |k₁ - k₂| * (rieszKernelConst d α_r R * ‖η‖ * ‖u‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k₂)]
      calc k₂ ^ 2 * ‖∫ y in X, (rieszGreenND k₁ α_r (x - y) - rieszGreenND k₂ α_r (x - y)) *
              ((η : L2R d) y * u y)‖
          ≤ k₂ ^ 2 * ((2 * R * |k₁ - k₂|) * (rieszKernelConst d α_r R * ‖η‖ * ‖u‖)) :=
            mul_le_mul_of_nonneg_left hbd2_int (sq_nonneg k₂)
        _ = k₂ ^ 2 * (2 * R) * |k₁ - k₂| * (rieszKernelConst d α_r R * ‖η‖ * ‖u‖) := by ring
    calc ‖(((k₁ ^ 2 - k₂ ^ 2 : ℝ) : ℂ) *
            ∫ y in X, rieszGreenND k₁ α_r (x - y) * ((η : L2R d) y * u y)) +
          ((k₂ ^ 2 : ℝ) : ℂ) *
            ∫ y in X, (rieszGreenND k₁ α_r (x - y) - rieszGreenND k₂ α_r (x - y)) *
              ((η : L2R d) y * u y)‖
        ≤ |k₁ ^ 2 - k₂ ^ 2| * (rieszKernelConst d α_r R * ‖η‖ * ‖u‖) +
            k₂ ^ 2 * (2 * R) * |k₁ - k₂| * (rieszKernelConst d α_r R * ‖η‖ * ‖u‖) :=
          (norm_add_le _ _).trans (add_le_add hbd1 hbd2)
      _ = C_k * rieszKernelConst d α_r R * ‖η‖ * ‖u‖ := by dsimp only [C_k]; ring
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  have hae : ∀ᵐ x ∂μX,
      ‖((rieszVolumeOpND hd k₁ hαr0 hαrd hR hX hXsub η u -
          rieszVolumeOpND hd k₂ hαr0 hαrd hR hX hXsub η u : LInfRd d X) : Rd d → ℂ) x‖ ≤
        C_k * rieszKernelConst d α_r R * ‖η‖ * ‖u‖ := by
    filter_upwards [hcoe, ae_restrict_mem hX] with x h1 hx
    rw [h1]
    exact hpt x hx
  have hle := eLpNormEssSup_le_of_ae_bound hae
  calc (eLpNormEssSup _ μX).toReal
      ≤ (ENNReal.ofReal (C_k * rieszKernelConst d α_r R * ‖η‖ * ‖u‖)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = C_k * rieszKernelConst d α_r R * ‖η‖ * ‖u‖ := ENNReal.toReal_ofReal (by positivity)

/-- Pointwise wavenumber Lipschitz bound on the `d`-dim incident plane wave on `closedBall 0 R`. -/
theorem norm_planeWaveFunND_sub_le {d : ℕ} (k₁ k₂ : ℝ) (θ : Rd d) {R : ℝ} {x : Rd d}
    (hx : ‖x‖ ≤ R) :
    ‖planeWaveFunND k₁ θ x - planeWaveFunND k₂ θ x‖ ≤ |k₁ - k₂| * R * ‖θ‖ := by
  unfold planeWaveFunND
  have harg1 : Complex.I * (k₁ : ℂ) * (⟪x, θ⟫ : ℂ) = Complex.I * ((k₁ * ⟪x, θ⟫ : ℝ) : ℂ) := by
    push_cast; ring
  have harg2 : Complex.I * (k₂ : ℂ) * (⟪x, θ⟫ : ℂ) = Complex.I * ((k₂ * ⟪x, θ⟫ : ℝ) : ℂ) := by
    push_cast; ring
  rw [harg1, harg2]
  have h1 := norm_exp_I_mul_sub_le (k₁ * ⟪x, θ⟫) (k₂ * ⟪x, θ⟫)
  have hcs : |⟪x, θ⟫| ≤ R * ‖θ‖ :=
    (abs_real_inner_le_norm x θ).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg θ))
  calc ‖Complex.exp (Complex.I * ((k₁ * ⟪x, θ⟫ : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((k₂ * ⟪x, θ⟫ : ℝ) : ℂ))‖
      ≤ |k₁ * ⟪x, θ⟫ - k₂ * ⟪x, θ⟫| := h1
    _ = |k₁ - k₂| * |⟪x, θ⟫| := by rw [← sub_mul, abs_mul]
    _ ≤ |k₁ - k₂| * (R * ‖θ‖) := mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
    _ = |k₁ - k₂| * R * ‖θ‖ := by ring

/-- Explicit wavenumber Lipschitz bound on `incidentPlaneWaveND` in `L^∞(X)`. -/
theorem norm_incidentPlaneWaveND_sub_le {d : ℕ} (k₁ k₂ : ℝ) (θ : Rd d) {X : Set (Rd d)}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) :
    ‖incidentPlaneWaveND k₁ θ X - incidentPlaneWaveND k₂ θ X‖ ≤ |k₁ - k₂| * R * ‖θ‖ := by
  let μX : Measure (Rd d) := (volume : Measure (Rd d)).restrict X
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
  have hae : ∀ᵐ x ∂μX,
      ‖((incidentPlaneWaveND k₁ θ X - incidentPlaneWaveND k₂ θ X : LInfRd d X) : Rd d → ℂ) x‖ ≤
        |k₁ - k₂| * R * ‖θ‖ := by
    filter_upwards [Lp.coeFn_sub (incidentPlaneWaveND k₁ θ X) (incidentPlaneWaveND k₂ θ X),
      (memLp_planeWaveFunND k₁ θ X).coeFn_toLp, (memLp_planeWaveFunND k₂ θ X).coeFn_toLp,
      ae_restrict_mem hX] with x h1 h2 h3 hx
    rw [h1, Pi.sub_apply]
    change ‖((memLp_planeWaveFunND k₁ θ X).toLp (planeWaveFunND k₁ θ)) x -
        ((memLp_planeWaveFunND k₂ θ X).toLp (planeWaveFunND k₂ θ)) x‖ ≤ _
    rw [h2, h3]
    have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hx
    exact norm_planeWaveFunND_sub_le k₁ k₂ θ hxR
  have hle := eLpNormEssSup_le_of_ae_bound hae
  calc (eLpNormEssSup _ μX).toReal
      ≤ (ENNReal.ofReal (|k₁ - k₂| * R * ‖θ‖)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = |k₁ - k₂| * R * ‖θ‖ := ENNReal.toReal_ofReal (by positivity)

/-- Explicit wavenumber Lipschitz bound on the `d`-dim masked measurement operator
`rieszMaskedMeasBilinND`. -/
theorem norm_rieszMaskedMeasBilinND_sub_le {d : ℕ} (k₁ k₂ : ℝ) (θ : Rd d) {X Y : Set (Rd d)}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) :
    ‖rieszMaskedMeasBilinND k₁ θ hX hY - rieszMaskedMeasBilinND k₂ θ hX hY‖ ≤
      |k₁ - k₂| * R * ‖θ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  change ‖spectralProj Yᶜ hY.compl (scatteredSourceOpND k₁ θ η u) -
      spectralProj Yᶜ hY.compl (scatteredSourceOpND k₂ θ η u)‖ ≤ _
  rw [← map_sub]
  have hproj : ‖spectralProj Yᶜ hY.compl
      (scatteredSourceOpND k₁ θ η u - scatteredSourceOpND k₂ θ η u)‖ ≤
      ‖scatteredSourceOpND k₁ θ η u - scatteredSourceOpND k₂ θ η u‖ :=
    norm_spectralProj_apply_le Yᶜ hY.compl _
  refine hproj.trans ?_
  let c : ℝ := |k₁ - k₂| * R * ‖θ‖
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  have heLp : eLpNorm ((scatteredSourceOpND k₁ θ η u -
        scatteredSourceOpND k₂ θ η u : L2R d) : Rd d → ℂ) 2 volume ≤
      ENNReal.ofReal c * (ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u‖) := by
    have hdiff_ae : ((scatteredSourceOpND k₁ θ η u -
          scatteredSourceOpND k₂ θ η u : L2R d) : Rd d → ℂ) =ᵐ[volume]
        fun x => scatteredSourceFunND k₁ θ η u x - scatteredSourceFunND k₂ θ η u x := by
      filter_upwards [Lp.coeFn_sub (scatteredSourceOpND k₁ θ η u) (scatteredSourceOpND k₂ θ η u),
        (memLp_scatteredSourceFunND k₁ θ η u).coeFn_toLp,
        (memLp_scatteredSourceFunND k₂ θ η u).coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.sub_apply]
      change ((memLp_scatteredSourceFunND k₁ θ η u).toLp (scatteredSourceFunND k₁ θ η u)) x -
          ((memLp_scatteredSourceFunND k₂ θ η u).toLp (scatteredSourceFunND k₂ θ η u)) x = _
      rw [h2, h3]
    rw [eLpNorm_congr_ae hdiff_ae]
    have hdom_eq : (fun x : Rd d =>
          scatteredSourceFunND k₁ θ η u x - scatteredSourceFunND k₂ θ η u x) =
        X.indicator fun x =>
          ((η : L2R d) x * u x) * (planeWaveFunND (-k₁) θ x - planeWaveFunND (-k₂) θ x) := by
      ext x
      by_cases hx : x ∈ X
      · simp only [scatteredSourceFunND, Set.indicator_of_mem hx]; ring
      · simp [scatteredSourceFunND, Set.indicator_of_notMem hx]
    rw [hdom_eq, eLpNorm_indicator_eq_eLpNorm_restrict hX.nullMeasurableSet]
    let μX : Measure (Rd d) := (volume : Measure (Rd d)).restrict X
    have hpt_le : ∀ᵐ x ∂μX,
        ‖((η : L2R d) x * u x) * (planeWaveFunND (-k₁) θ x - planeWaveFunND (-k₂) θ x)‖ ≤
          ‖((c : ℂ) * ((η : L2R d) x * u x))‖ := by
      filter_upwards [ae_restrict_mem hX] with x hx
      have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hx
      have hpw := norm_planeWaveFunND_sub_le (-k₁) (-k₂) θ hxR
      have habs : |-k₁ - -k₂| = |k₁ - k₂| := by
        rw [show -k₁ - -k₂ = -(k₁ - k₂) by ring, abs_neg]
      rw [habs] at hpw
      rw [norm_mul ((η : L2R d) x * u x), norm_mul (c : ℂ), Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hc_nn, mul_comm c]
      exact mul_le_mul_of_nonneg_left hpw (norm_nonneg ((η : L2R d) x * u x))
    have hf_meas : AEStronglyMeasurable
        (fun x : Rd d =>
          ((η : L2R d) x * u x) * (planeWaveFunND (-k₁) θ x - planeWaveFunND (-k₂) θ x)) μX := by
      have hpw_cont : Continuous (fun x : Rd d =>
          planeWaveFunND (-k₁) θ x - planeWaveFunND (-k₂) θ x) :=
        (continuous_planeWaveFunND (-k₁) θ).sub (continuous_planeWaveFunND (-k₂) θ)
      exact ((Lp.aestronglyMeasurable (η : L2R d)).restrict.mul (Lp.aestronglyMeasurable u)).mul
        hpw_cont.aestronglyMeasurable
    have hmono := eLpNorm_mono_ae (p := 2) hf_meas hpt_le
    have hconst : eLpNorm (fun x : Rd d => (c : ℂ) * ((η : L2R d) x * u x)) 2 μX =
        ENNReal.ofReal c * eLpNorm (fun x : Rd d => (η : L2R d) x * u x) 2 μX := by
      have hsm : (fun x : Rd d => (c : ℂ) * ((η : L2R d) x * u x)) =
          (c : ℂ) • (fun x : Rd d => (η : L2R d) x * u x) := rfl
      rw [hsm, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hc_nn]
    have hmul_le : eLpNorm (fun x : Rd d => (η : L2R d) x * u x) 2 μX ≤
        ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u‖ := by
      have hmeas : AEStronglyMeasurable (fun x : Rd d => (η : L2R d) x * u x) μX :=
        (Lp.aestronglyMeasurable (η : L2R d)).restrict.mul (Lp.aestronglyMeasurable u)
      rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hmeas, eLpNorm'_eq_lintegral_eNorm]
      simpa using lintegral_eNorm_sq_mul_le_ND_aux η u
    exact hmono.trans (hconst.le.trans (mul_le_mul_of_nonneg_left hmul_le (by positivity)))
  rw [Lp.norm_def]
  have hfin : ENNReal.ofReal c * (ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u‖) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  calc (eLpNorm _ 2 volume).toReal
      ≤ (ENNReal.ofReal c * (ENNReal.ofReal ‖η‖ * ENNReal.ofReal ‖u‖)).toReal :=
        ENNReal.toReal_mono hfin heLp
    _ = |k₁ - k₂| * R * ‖θ‖ * ‖η‖ * ‖u‖ := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nn,
          ENNReal.toReal_ofReal (norm_nonneg η), ENNReal.toReal_ofReal (norm_nonneg u)]
        dsimp only [c]; ring

/-- Maximum Euclidean norm among a finite family of `d`-dimensional incidence direction vectors. -/
def maxDirNormND {d : ℕ} {ι : Type*} [Fintype ι] (θ_v : ι → Rd d) : ℝ :=
  ((Finset.univ.sup fun j : ι => ‖θ_v j‖₊ : ℝ≥0) : ℝ)

theorem maxDirNormND_nonneg {d : ℕ} {ι : Type*} [Fintype ι] (θ_v : ι → Rd d) :
    0 ≤ maxDirNormND θ_v :=
  NNReal.coe_nonneg _

theorem norm_le_maxDirNormND {d : ℕ} {ι : Type*} [Fintype ι] (θ_v : ι → Rd d) (j : ι) :
    ‖θ_v j‖ ≤ maxDirNormND θ_v :=
  NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun i : ι => ‖θ_v i‖₊) (Finset.mem_univ j))

/-- Frequency-scale local Lipschitz bound on `multiAngleVolumeBilinND`. -/
theorem norm_multiAngleVolumeBilinND_freqScale_sub_le {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 1 ≤ d) (k_v : ι → ℝ) {α_r R : ℝ} (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ))
    (hR : 0 < R) {X : Set (Rd d)} (hX : MeasurableSet X)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (ω₁ ω₂ : ℝ) :
    ‖multiAngleVolumeBilinND hd (fun j => ω₁ * k_v j) hαr0 hαrd hR hX hXsub -
        multiAngleVolumeBilinND hd (fun j => ω₂ * k_v j) hαr0 hαrd hR hX hXsub‖ ≤
      (|ω₁ ^ 2 - ω₂ ^ 2| * maxWavenumber k_v ^ 2 +
        ω₂ ^ 2 * maxWavenumber k_v ^ 3 * (2 * R) * |ω₁ - ω₂|) *
        rieszKernelConst d α_r R := by
  let K_max : ℝ := maxWavenumber k_v
  have hK_nn : 0 ≤ K_max := NNReal.coe_nonneg _
  have hKC_nn : 0 ≤ rieszKernelConst d α_r R := rieszKernelConst_nonneg d α_r R
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  change ‖fun j : ι =>
      rieszVolumeBilinND hd (ω₁ * k_v j) hαr0 hαrd hR hX hXsub η (u j) -
      rieszVolumeBilinND hd (ω₂ * k_v j) hαr0 hαrd hR hX hXsub η (u j)‖ ≤ _
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  have hbd := norm_rieszVolumeBilinND_sub_le hd (ω₁ * k_v j) (ω₂ * k_v j) hαr0 hαrd hR hX hXsub
  have hkj : |k_v j| ≤ K_max := abs_le_maxWavenumber k_v j
  have hkj2 : k_v j ^ 2 ≤ K_max ^ 2 := sq_le_maxWavenumber_sq k_v j
  have hkj3 : k_v j ^ 2 * |k_v j| ≤ K_max ^ 3 := by
    calc k_v j ^ 2 * |k_v j| ≤ K_max ^ 2 * K_max :=
          mul_le_mul hkj2 hkj (abs_nonneg _) (sq_nonneg K_max)
      _ = K_max ^ 3 := by ring
  have hc1 : |(ω₁ * k_v j) ^ 2 - (ω₂ * k_v j) ^ 2| ≤ |ω₁ ^ 2 - ω₂ ^ 2| * K_max ^ 2 := by
    rw [show (ω₁ * k_v j) ^ 2 - (ω₂ * k_v j) ^ 2 = (ω₁ ^ 2 - ω₂ ^ 2) * k_v j ^ 2 by ring,
      abs_mul, abs_of_nonneg (sq_nonneg (k_v j))]
    exact mul_le_mul_of_nonneg_left hkj2 (abs_nonneg _)
  have hc2 : (ω₂ * k_v j) ^ 2 * (2 * R) * |ω₁ * k_v j - ω₂ * k_v j| ≤
      ω₂ ^ 2 * K_max ^ 3 * (2 * R) * |ω₁ - ω₂| := by
    rw [show ω₁ * k_v j - ω₂ * k_v j = (ω₁ - ω₂) * k_v j by ring, abs_mul]
    calc (ω₂ * k_v j) ^ 2 * (2 * R) * (|ω₁ - ω₂| * |k_v j|)
        = ω₂ ^ 2 * (k_v j ^ 2 * |k_v j|) * (2 * R) * |ω₁ - ω₂| := by ring
      _ ≤ ω₂ ^ 2 * K_max ^ 3 * (2 * R) * |ω₁ - ω₂| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hkj3 (sq_nonneg ω₂)) (by positivity))
            (abs_nonneg _)
  have hbd2 : ‖rieszVolumeBilinND hd (ω₁ * k_v j) hαr0 hαrd hR hX hXsub -
      rieszVolumeBilinND hd (ω₂ * k_v j) hαr0 hαrd hR hX hXsub‖ ≤
      (|ω₁ ^ 2 - ω₂ ^ 2| * K_max ^ 2 + ω₂ ^ 2 * K_max ^ 3 * (2 * R) * |ω₁ - ω₂|) *
        rieszKernelConst d α_r R :=
    hbd.trans (mul_le_mul_of_nonneg_right (add_le_add hc1 hc2) hKC_nn)
  exact norm_clm2_sub_apply_le_mul_nd _ _ η (u j) hbd2 (norm_le_pi_norm u j)

/-- Frequency-scale Lipschitz bound on `multiAngleMeasBilinND`. -/
theorem norm_multiAngleMeasBilinND_freqScale_sub_le {d : ℕ} {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → Rd d) {X : Set (Rd d)} (hX : MeasurableSet X)
    (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (ω₁ ω₂ : ℝ) :
    ‖multiAngleMeasBilinND (fun j => ω₁ * k_v j) θ_v hX Y hY -
        multiAngleMeasBilinND (fun j => ω₂ * k_v j) θ_v hX Y hY‖ ≤
      |ω₁ - ω₂| * maxWavenumber k_v * R * maxDirNormND θ_v := by
  let K_max : ℝ := maxWavenumber k_v
  let Θ_max : ℝ := maxDirNormND θ_v
  have hΘ_nn : 0 ≤ Θ_max := maxDirNormND_nonneg θ_v
  have hK_nn : 0 ≤ K_max := NNReal.coe_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  change ‖fun j : ι => rieszMaskedMeasBilinND (ω₁ * k_v j) (θ_v j) hX (hY j) η (u j) -
      rieszMaskedMeasBilinND (ω₂ * k_v j) (θ_v j) hX (hY j) η (u j)‖ ≤ _
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  have hbd := norm_rieszMaskedMeasBilinND_sub_le (ω₁ * k_v j) (ω₂ * k_v j) (θ_v j)
    hX (hY j) hR hXsub
  have hkj : |k_v j| ≤ K_max := abs_le_maxWavenumber k_v j
  have hθj : ‖θ_v j‖ ≤ Θ_max := norm_le_maxDirNormND θ_v j
  have hbd2 : ‖rieszMaskedMeasBilinND (ω₁ * k_v j) (θ_v j) hX (hY j) -
      rieszMaskedMeasBilinND (ω₂ * k_v j) (θ_v j) hX (hY j)‖ ≤
      |ω₁ - ω₂| * K_max * R * Θ_max := by
    refine hbd.trans ?_
    rw [show ω₁ * k_v j - ω₂ * k_v j = (ω₁ - ω₂) * k_v j by ring, abs_mul]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkj (abs_nonneg _)) hR.le)
      hθj (norm_nonneg _) (by positivity)
  exact norm_clm2_sub_apply_le_mul_nd _ _ η (u j) hbd2 (norm_le_pi_norm u j)

/-- Frequency-scale Lipschitz bound on `multiAngleIncidentWaveND`. -/
theorem norm_multiAngleIncidentWaveND_freqScale_sub_le {d : ℕ} {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → Rd d) {X : Set (Rd d)} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (ω₁ ω₂ : ℝ) :
    ‖multiAngleIncidentWaveND (fun j => ω₁ * k_v j) θ_v X -
        multiAngleIncidentWaveND (fun j => ω₂ * k_v j) θ_v X‖ ≤
      |ω₁ - ω₂| * maxWavenumber k_v * R * maxDirNormND θ_v := by
  let K_max : ℝ := maxWavenumber k_v
  let Θ_max : ℝ := maxDirNormND θ_v
  have hΘ_nn : 0 ≤ Θ_max := maxDirNormND_nonneg θ_v
  have hK_nn : 0 ≤ K_max := NNReal.coe_nonneg _
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  have hbd := norm_incidentPlaneWaveND_sub_le (ω₁ * k_v j) (ω₂ * k_v j) (θ_v j) hX hR hXsub
  have hkj : |k_v j| ≤ K_max := abs_le_maxWavenumber k_v j
  have hθj : ‖θ_v j‖ ≤ Θ_max := norm_le_maxDirNormND θ_v j
  refine hbd.trans ?_
  rw [show ω₁ * k_v j - ω₂ * k_v j = (ω₁ - ω₂) * k_v j by ring, abs_mul]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkj (abs_nonneg _)) hR.le)
    hθj (norm_nonneg _) (by positivity)

/-- Named frequency-scaled multi-angle `d`-dim Riesz–Helmholtz Lippmann–Schwinger system. -/
def rieszNDFreqScaledSystem {d : ℕ} {ι : Type*} [Fintype ι] (hd : 1 ≤ d)
    (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ} (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ))
    (hR : 0 < R) {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d))
    (hY : ∀ j, MeasurableSet (Y j)) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (ω : ℝ) :
    LippmannSchwingerSystem ℂ (SupportedL2 X hX) (ι → LInfRd d X) (ι → L2R d) :=
  multiAngleRieszNDSystem hd (fun j => ω * k_v j) θ_v hαr0 hαrd hR hX Y hY hXsub

/-- **CONTINUITY OF FREQUENCY-SWEPT MULTI-ANGLE `d`-DIM RIESZ–HELMHOLTZ SYSTEMS (`∀ d ≥ 1`):**
for EVERY continuous frequency sweep `ω_path : ℝ → ℝ` on `[0, 1]`, the frequency-scaled `d`-dim
Riesz–Helmholtz Lippmann–Schwinger family satisfies `ContinuousOnSystem` on `[0, 1]`! -/
theorem continuousOnSystem_multiAngleRieszND_freqScale {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 1 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ} (hαr0 : 0 < α_r)
    (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R) {X : Set (Rd d)} (hX : MeasurableSet X)
    (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (ω_path : ℝ → ℝ)
    (hω : ContinuousOn ω_path (Set.Icc (0 : ℝ) 1)) :
    ContinuousOnSystem
      (fun t => rieszNDFreqScaledSystem hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub (ω_path t))
      (Set.Icc (0 : ℝ) 1) := by
  let K_max : ℝ := maxWavenumber k_v
  let Θ_max : ℝ := maxDirNormND θ_v
  have hΘ_nn : 0 ≤ Θ_max := maxDirNormND_nonneg θ_v
  have hK_nn : 0 ≤ K_max := NNReal.coe_nonneg _
  have hKC_nn : 0 ≤ rieszKernelConst d α_r R := rieszKernelConst_nonneg d α_r R
  intro t ht ε hε
  let A_t : ℝ := ((2 * |ω_path t| + 1) * K_max ^ 2 +
      ω_path t ^ 2 * K_max ^ 3 * (2 * R)) * rieszKernelConst d α_r R
  let B_t : ℝ := K_max * R * Θ_max
  let L_t : ℝ := A_t + B_t + 1
  have hAt_nn : 0 ≤ A_t := by dsimp only [A_t]; positivity
  have hBt_nn : 0 ≤ B_t := by dsimp only [B_t]; positivity
  have hLt_pos : 0 < L_t := by dsimp only [L_t]; linarith only [hAt_nn, hBt_nn]
  have hAt_le : A_t ≤ L_t := by dsimp only [L_t]; linarith only [hBt_nn]
  have hBt_le : B_t ≤ L_t := by dsimp only [L_t]; linarith only [hAt_nn]
  obtain ⟨δ, hδ, hω_d⟩ := Metric.continuousWithinAt_iff.mp (hω t ht) (min 1 (ε / L_t))
    (lt_min zero_lt_one (div_pos hε hLt_pos))
  refine ⟨δ, hδ, fun s hs hst => ?_⟩
  have hst_dist : dist s t < δ := by rwa [Real.dist_eq]
  have hω_lt : |ω_path s - ω_path t| < min 1 (ε / L_t) := by
    simpa [Real.dist_eq] using hω_d hs hst_dist
  have hω_1 : |ω_path s - ω_path t| ≤ 1 := (hω_lt.trans_le (min_le_left _ _)).le
  have hω_ε : |ω_path s - ω_path t| < ε / L_t := hω_lt.trans_le (min_le_right _ _)
  have hL_lt : L_t * |ω_path s - ω_path t| < ε := by
    calc L_t * |ω_path s - ω_path t| < L_t * (ε / L_t) := mul_lt_mul_of_pos_left hω_ε hLt_pos
      _ = ε := mul_div_cancel₀ ε hLt_pos.ne'
  have hsum_le : |ω_path s + ω_path t| ≤ 2 * |ω_path t| + 1 := by
    have h1 : ω_path s + ω_path t = (ω_path s - ω_path t) + 2 * ω_path t := by ring
    rw [h1]
    calc |(ω_path s - ω_path t) + 2 * ω_path t|
        ≤ |ω_path s - ω_path t| + |2 * ω_path t| := abs_add_le _ _
      _ = |ω_path s - ω_path t| + 2 * |ω_path t| := by
          rw [abs_mul (2 : ℝ) (ω_path t), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * |ω_path t| + 1 := by linarith only [hω_1]
  have hsq_le : |ω_path s ^ 2 - ω_path t ^ 2| ≤ (2 * |ω_path t| + 1) * |ω_path s - ω_path t| := by
    rw [show ω_path s ^ 2 - ω_path t ^ 2 = (ω_path s + ω_path t) * (ω_path s - ω_path t) by ring,
      abs_mul]
    exact mul_le_mul_of_nonneg_right hsum_le (abs_nonneg _)
  have hB_lt : |ω_path s - ω_path t| * K_max * R * Θ_max < ε := by
    have h2 : |ω_path s - ω_path t| * K_max * R * Θ_max ≤ L_t * |ω_path s - ω_path t| := by
      calc |ω_path s - ω_path t| * K_max * R * Θ_max
          = B_t * |ω_path s - ω_path t| := by dsimp only [B_t]; ring
        _ ≤ L_t * |ω_path s - ω_path t| := mul_le_mul_of_nonneg_right hBt_le (abs_nonneg _)
    exact h2.trans_lt hL_lt
  have hG_lt : ‖(rieszNDFreqScaledSystem hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub (ω_path s)).G -
      (rieszNDFreqScaledSystem hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub (ω_path t)).G‖ < ε := by
    have h1 := norm_multiAngleVolumeBilinND_freqScale_sub_le hd k_v hαr0 hαrd hR hX hXsub
      (ω_path s) (ω_path t)
    have ha : |ω_path s ^ 2 - ω_path t ^ 2| * K_max ^ 2 ≤
        (2 * |ω_path t| + 1) * K_max ^ 2 * |ω_path s - ω_path t| := by
      calc |ω_path s ^ 2 - ω_path t ^ 2| * K_max ^ 2
          ≤ (2 * |ω_path t| + 1) * |ω_path s - ω_path t| * K_max ^ 2 :=
            mul_le_mul_of_nonneg_right hsq_le (sq_nonneg K_max)
        _ = (2 * |ω_path t| + 1) * K_max ^ 2 * |ω_path s - ω_path t| := by ring
    have h2 : (|ω_path s ^ 2 - ω_path t ^ 2| * K_max ^ 2 +
          ω_path t ^ 2 * K_max ^ 3 * (2 * R) * |ω_path s - ω_path t|) *
          rieszKernelConst d α_r R ≤ L_t * |ω_path s - ω_path t| := by
      calc (|ω_path s ^ 2 - ω_path t ^ 2| * K_max ^ 2 +
            ω_path t ^ 2 * K_max ^ 3 * (2 * R) * |ω_path s - ω_path t|) *
            rieszKernelConst d α_r R
          ≤ ((2 * |ω_path t| + 1) * K_max ^ 2 * |ω_path s - ω_path t| +
              ω_path t ^ 2 * K_max ^ 3 * (2 * R) * |ω_path s - ω_path t|) *
              rieszKernelConst d α_r R :=
            mul_le_mul_of_nonneg_right (add_le_add ha le_rfl) hKC_nn
        _ = A_t * |ω_path s - ω_path t| := by dsimp only [A_t]; ring
        _ ≤ L_t * |ω_path s - ω_path t| := mul_le_mul_of_nonneg_right hAt_le (abs_nonneg _)
    exact (h1.trans h2).trans_lt hL_lt
  have hM_lt : ‖(rieszNDFreqScaledSystem hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub (ω_path s)).M -
      (rieszNDFreqScaledSystem hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub (ω_path t)).M‖ < ε :=
    (norm_multiAngleMeasBilinND_freqScale_sub_le k_v θ_v hX Y hY hR hXsub
      (ω_path s) (ω_path t)).trans_lt hB_lt
  have hu_lt : ‖(rieszNDFreqScaledSystem hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub (ω_path s)).u₀ -
      (rieszNDFreqScaledSystem hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub (ω_path t)).u₀‖ < ε :=
    (norm_multiAngleIncidentWaveND_freqScale_sub_le k_v θ_v hX hR hXsub
      (ω_path s) (ω_path t)).trans_lt hB_lt
  unfold systemDist
  exact max_lt (max_lt hG_lt hM_lt) hu_lt

/-- **AUTOMATIC LOW-FREQUENCY BORN-BALL ENTRY ON `d`-DIM RIESZ–HELMHOLTZ (`∀ d ≥ 1`, `ZERO` Born
Smallness at Target Frequency, `ZERO` Prior Guess!):**
constructs an explicit low frequency scale `ω_0 ∈ (0, 1]` with `‖(S_d ω_0).G‖ * ‖η_*‖ < 1 / 2`
where the 1-step linear Papoulis–Gerchberg Born formula `K_multi ϕ_0` enters `r_target / 4` cleanly
and `r_target / 2` noisily! -/
theorem exists_lowFreq_bornBall_entry_rieszND {d : ℕ} {ι : Type*} [Fintype ι] (hd : 1 ≤ d)
    (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ} (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ))
    (hR : 0 < R) {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d))
    (hY : ∀ j, MeasurableSet (Y j)) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    (η_star : SupportedL2 X hX) {r_target : ℝ} (hr_pos : 0 < r_target) :
    let K_multi := multiAnglePapoulisGerchbergCLMND hX Y hY hT
    ∃ ω_0 : ℝ, 0 < ω_0 ∧ ω_0 ≤ 1 ∧
      let S_0 := rieszNDFreqScaledSystem hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub ω_0
      ‖S_0.G‖ * ‖η_star‖ < 1 / 2 ∧
        ‖K_multi (resolventForwardMap S_0 η_star) - η_star‖ ≤ r_target / 4 ∧
        (∀ (ϕ_0 : ι → L2R d) (δ : ℝ),
          ‖ϕ_0 - resolventForwardMap S_0 η_star‖ ≤ δ →
          ‖K_multi‖ * δ ≤ r_target / 4 →
          ‖K_multi ϕ_0 - η_star‖ ≤ r_target / 2) := by
  intro K_multi
  let C_0 : ℝ := maxWavenumber k_v ^ 2 * rieszKernelConst d α_r R
  have hKC_nn : 0 ≤ rieszKernelConst d α_r R := rieszKernelConst_nonneg d α_r R
  have hC0_nn : 0 ≤ C_0 := by dsimp only [C_0]; positivity
  obtain ⟨ω_0, hω0_pos, hω0_le1, hborn_alg, hquad_alg⟩ :=
    exists_lowFreq_scale_algebra hC0_nn (norm_nonneg K_multi) (norm_nonneg η_star) hr_pos
  refine ⟨ω_0, hω0_pos, hω0_le1, ?_⟩
  intro S_0
  have hmax_scale : maxWavenumber (fun j : ι => ω_0 * k_v j) ≤ ω_0 * maxWavenumber k_v := by
    unfold maxWavenumber
    have hsup : (Finset.univ.sup fun j : ι => ‖ω_0 * k_v j‖₊) ≤
        ‖ω_0‖₊ * (Finset.univ.sup fun j : ι => ‖k_v j‖₊) := by
      refine Finset.sup_le fun j _ => ?_
      rw [nnNorm_mul]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup (f := fun i : ι => ‖k_v i‖₊) (Finset.mem_univ j)) zero_le
    have hcoe := NNReal.coe_le_coe.mpr hsup
    push_cast at hcoe
    rw [Real.norm_eq_abs, abs_of_pos hω0_pos] at hcoe
    exact hcoe
  have hG0_le : ‖S_0.G‖ ≤ ω_0 ^ 2 * C_0 := by
    have h1 := norm_multiAngleVolumeBilinND_le hd (fun j => ω_0 * k_v j) hαr0 hαrd hR hX hXsub
    have hsq : maxWavenumber (fun j : ι => ω_0 * k_v j) ^ 2 ≤ ω_0 ^ 2 * maxWavenumber k_v ^ 2 := by
      calc maxWavenumber (fun j : ι => ω_0 * k_v j) ^ 2
          ≤ (ω_0 * maxWavenumber k_v) ^ 2 :=
            pow_le_pow_left₀ (NNReal.coe_nonneg _) hmax_scale 2
        _ = ω_0 ^ 2 * maxWavenumber k_v ^ 2 := mul_pow _ _ 2
    calc ‖S_0.G‖ ≤ maxWavenumber (fun j : ι => ω_0 * k_v j) ^ 2 * rieszKernelConst d α_r R := h1
      _ ≤ (ω_0 ^ 2 * maxWavenumber k_v ^ 2) * rieszKernelConst d α_r R :=
          mul_le_mul_of_nonneg_right hsq hKC_nn
      _ = ω_0 ^ 2 * C_0 := by dsimp only [C_0]; ring
  have hGη_lt : ‖S_0.G‖ * ‖η_star‖ < 1 / 2 := by
    have h1 : ‖S_0.G‖ * ‖η_star‖ ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_right hG0_le (norm_nonneg η_star)).trans hborn_alg
    linarith only [h1]
  have hclean : ‖K_multi (resolventForwardMap S_0 η_star) - η_star‖ ≤ r_target / 4 := by
    have hleft : K_multi (S_0.firstBorn η_star) = η_star :=
      multiAnglePapoulisGerchbergCLMND_leftInverse hd (fun j => ω_0 * k_v j) θ_v hαr0 hαrd hR hX
        Y hY hXsub hT η_star
    have hM_le1 : ‖S_0.M‖ ≤ 1 :=
      norm_multiAngleMeasBilinND_le_one (fun j => ω_0 * k_v j) θ_v hX Y hY
    have hu0_le1 : ‖S_0.u₀‖ ≤ 1 :=
      norm_multiAngleIncidentWaveND_le_one (fun j => ω_0 * k_v j) θ_v X
    have hborn := norm_K_resolventForwardMap_sub_le_of_born S_0 K_multi η_star hleft hGη_lt
      hM_le1 hu0_le1
    exact hborn.trans
      ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hG0_le (mul_nonneg zero_le_two (norm_nonneg K_multi)))
        (sq_nonneg ‖η_star‖)).trans hquad_alg)
  exact ⟨hGη_lt, hclean, fun ϕ_0 δ hnoise hKδ =>
    norm_K_apply_sub_le_of_clean K_multi ϕ_0 (resolventForwardMap S_0 η_star) η_star
      hclean hnoise hKδ⟩

/-- **VACUUM-INITIALIZED MULTI-FREQUENCY BEYOND-BORN CONTINUATION ON `d`-DIM RIESZ–HELMHOLTZ
(`∀ d ≥ 1`, `ZERO` Born Smallness at Target Frequency, `ZERO` Prior Guess!):**
marches automatically from explicit low frequency `ω_0 ∈ (0, 1]` (initialized via 1-step linear
Papoulis–Gerchberg Born inversion `K_multi ϕ_0`) straight past Born's wall to target high frequency
`ω = 1` with doubly-exponential clean convergence AND zero-error-accumulation noisy floor
`≤ 10 * κ_path * δ`! -/
theorem rieszND_vacuum_to_highFreq_beyondBorn_continuation {d : ℕ} {ι : Type*} [Fintype ι]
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
    ∃ (ω_0 κ_path r_path : ℝ) (M : ℕ)
      (K_param : ℝ → SupportedL2 X hX → ((ι → L2R d) →L[ℂ] SupportedL2 X hX)),
      0 < ω_0 ∧ ω_0 ≤ 1 ∧ 0 < κ_path ∧ 0 < r_path ∧ 1 ≤ M ∧
      ‖(S_d ω_0).G‖ * ‖η_star‖ < 1 / 2 ∧
      let t_seq : ℕ → ℝ := fun j => ω_0 + ((j : ℝ) / (M : ℝ)) * (1 - ω_0)
      let S_seq : ℕ → _ := fun j => S_d (t_seq j)
      let K_sel : ℕ → _ := fun j => K_param (t_seq j)
      (∀ m_stage : ℕ, 1 ≤ m_stage →
        let ϕ_clean : ℕ → (ι → L2R d) := fun j => resolventForwardMap (S_seq j) η_star
        let η_init := K_multi (ϕ_clean 0)
        (∀ m_final : ℕ,
          ‖multiFreqHomotopyDbimFinalRefine S_seq K_sel ϕ_clean m_stage M m_final η_init -
              η_star‖ ≤
            r_path * (1 / 2 : ℝ) ^ (2 ^ m_final - 1)) ∧
        Tendsto (fun m_final =>
          multiFreqHomotopyDbimFinalRefine S_seq K_sel ϕ_clean m_stage M m_final η_init)
          atTop (𝓝 η_star)) ∧
      (∀ (m_stage : ℕ) (ϕ_seq : ℕ → (ι → L2R d)) (δ : ℝ),
        2 ≤ m_stage → 0 < δ → 8 * κ_path * δ ≤ r_path / 4 →
        ‖K_multi‖ * δ ≤ r_path / 4 →
        (∀ j : ℕ, j ≤ M → ‖ϕ_seq j - resolventForwardMap (S_seq j) η_star‖ ≤ δ) →
        let η_init := K_multi (ϕ_seq 0)
        (∀ j : ℕ, j ≤ M →
          ‖multiFreqHomotopyDbimChain S_seq K_sel ϕ_seq m_stage η_init j - η_star‖ ≤
            r_path / 2 ∧
            IsUnit (1 - (S_seq j).G
              (multiFreqHomotopyDbimChain S_seq K_sel ϕ_seq m_stage η_init j))) ∧
        (∀ m_final : ℕ,
          Nat.ceil (Real.log (r_path / (2 * κ_path * δ)) / Real.log 2) ≤ m_final →
          ‖multiFreqHomotopyDbimFinalRefine S_seq K_sel ϕ_seq m_stage M m_final η_init -
              η_star‖ ≤
            10 * κ_path * δ)) := by
  intro S_d K_multi
  exact abstract_vacuum_to_highFreq_continuation S_d K_multi η_star
    (continuousOnSystem_multiAngleRieszND_freqScale hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub id
      continuousOn_id)
    hgood (fun r hr => exists_lowFreq_bornBall_entry_rieszND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
      hT η_star hr)

end RieszNDFreqContinuity

/-!
## Section 2: 100% Spatial-Point-Sensor-Array-In, Vacuum-Initialized, Multi-Frequency Solvers
(`∀ d ≥ 3` Riesz–Helmholtz & Literal 3D Outgoing Helmholtz PDE)
-/

section SpatialArrayMultiFreqSolvers

/-- Stage-wise regularity-blind spatial-DFT Lepskii synthesis sequence: at EVERY frequency stage
`j`, reads ONLY raw Cartesian spatial point-sensor readings `y_seq j : ι → (Fin d → Fin N_s) → ℂ`
(ZERO frequency-domain inputs, ZERO integrals, ZERO measurability, ZERO `(β, S_meas)` oracles!). -/
def spatialArrayMultiFreqSynthSeqND {d : ℕ} {ι : Type*} [Fintype ι]
    {L : ℝ} (hL : 0 < L) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (N_s : ℕ) (ε_s : ℝ) (y_seq : ℕ → ι → (Fin d → Fin N_s) → ℂ) (j : ℕ) : ι → L2R d :=
  spatialArrayLepskiiSensorSynthND hL Y hY N_s ε_s (y_seq j)

/-- Vacuum-initialized (ZERO prior guess!) low-frequency spatial-point-sensor initialization:
applies the 1-step linear Papoulis–Gerchberg Born formula `K_init` directly to the raw spatial
sensor readings `y_seq 0` at low frequency `ω_0`. -/
def spatialArrayMultiFreqInitND {d : ℕ} {ι : Type*} [Fintype ι]
    {X : Set (Rd d)} {hX : MeasurableSet X}
    {L : ℝ} (hL : 0 < L) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (N_s : ℕ) (ε_s : ℝ) (K_init : (ι → L2R d) →L[ℂ] SupportedL2 X hX)
    (y_seq : ℕ → ι → (Fin d → Fin N_s) → ℂ) : SupportedL2 X hX :=
  K_init (spatialArrayMultiFreqSynthSeqND hL Y hY N_s ε_s y_seq 0)

/-- 100% spatial-point-sensor-array-in, vacuum-initialized, multi-frequency beyond-Born DBIM
continuation chain: marches from `spatialArrayMultiFreqInitND` at `ω_0` across stages `j = 0, …, M`
reading ONLY raw spatial point-sensor arrays `y_seq j`! -/
def spatialArrayMultiFreqChainND {d : ℕ} {ι U : Type*} [Fintype ι]
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    {X : Set (Rd d)} {hX : MeasurableSet X}
    {L : ℝ} (hL : 0 < L) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (S_seq : ℕ → LippmannSchwingerSystem ℂ (SupportedL2 X hX) U (ι → L2R d))
    (K_sel : ℕ → SupportedL2 X hX → ((ι → L2R d) →L[ℂ] SupportedL2 X hX))
    (K_init : (ι → L2R d) →L[ℂ] SupportedL2 X hX)
    (m_stage N_s : ℕ) (ε_s : ℝ) (y_seq : ℕ → ι → (Fin d → Fin N_s) → ℂ) :
    ℕ → SupportedL2 X hX :=
  multiFreqHomotopyDbimChain S_seq K_sel (spatialArrayMultiFreqSynthSeqND hL Y hY N_s ε_s y_seq)
    m_stage (spatialArrayMultiFreqInitND hL Y hY N_s ε_s K_init y_seq)

/-- Target-frequency (`ω = 1`) final DBIM refinement driven exclusively by raw spatial point-sensor
arrays `y_seq` (ZERO prior guess, ZERO Stage-1 CGO, ZERO Born smallness, ZERO `(β, S_meas)`!). -/
def spatialArrayMultiFreqFinalRefineND {d : ℕ} {ι U : Type*} [Fintype ι]
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    {X : Set (Rd d)} {hX : MeasurableSet X}
    {L : ℝ} (hL : 0 < L) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (S_seq : ℕ → LippmannSchwingerSystem ℂ (SupportedL2 X hX) U (ι → L2R d))
    (K_sel : ℕ → SupportedL2 X hX → ((ι → L2R d) →L[ℂ] SupportedL2 X hX))
    (K_init : (ι → L2R d) →L[ℂ] SupportedL2 X hX)
    (m_stage M m_final N_s : ℕ) (ε_s : ℝ) (y_seq : ℕ → ι → (Fin d → Fin N_s) → ℂ) :
    SupportedL2 X hX :=
  multiFreqHomotopyDbimFinalRefine S_seq K_sel
    (spatialArrayMultiFreqSynthSeqND hL Y hY N_s ε_s y_seq) m_stage M m_final
    (spatialArrayMultiFreqInitND hL Y hY N_s ε_s K_init y_seq)

/-- **FLAGSHIP ALL-DIMENSION (`∀ d ≥ 3`) 100% SPATIAL-POINT-SENSOR-ARRAY-IN, VACUUM-INITIALIZED,
MULTI-FREQUENCY BEYOND-BORN CONTINUATION SOLVER (`ZERO` Born Smallness, `ZERO` Prior Guess,
`ZERO` Stage-1 CGO, `ZERO` Integrals, `ZERO` `(β, S_meas)` Oracles, `ZERO` Error Accumulation!):**
for ANY arbitrarily strong bounded contrast `η : LInfRd d X` (`η_* := lInfToSupportedL2ND ... η`),
assuming ONLY non-resonance + distorted-Born left-invertibility along `ω ∈ [0, 1]` and joint
spatial–spectral contraction `‖P_X P_{⋂ j, Y j}‖ < 1`, constructs `(ω_0, κ_path, r_path, M,
K_param)` independent of `(β, S_meas, ε_x, ε_s, δ_gn, N_s, y_seq)` such that for ANY raw spatial
point-sensor sequence `y_seq j` on `(-L/2, L/2]^d` (`j = 0, …, M`):
1. Low-frequency `ω_0 ∈ (0, 1]` sits strictly inside Born's ball `‖(S_d ω_0).G‖ * ‖η_*‖ < 1 / 2`,
   so 1-step linear Born inversion `spatialArrayMultiFreqInitND ... y_seq` enters the continuation
   tube directly from raw low-frequency spatial sensor readings;
2. At EVERY frequency stage `0 ≤ j ≤ M`: `‖spatialArrayMultiFreqChainND ... j - η_*‖ ≤ r_path / 2`
   AND `IsUnit (1 - (S_seq j).G (spatialArrayMultiFreqChainND ... j))` (certified non-resonance,
   ZERO error accumulation across all `M` stages!);
3. After `m_final ≥ ⌈log₂(r_path / (2 κ_path δ_gn))⌉` target-frequency (`ω = 1`) DBIM steps:
   **`‖spatialArrayMultiFreqFinalRefineND ... - η_*‖ ≤ 10 * κ_path * δ_gn`** (hitting minimax-
   optimal `10 * κ_path * stage2LepskiiConstND d L β S_meas * ε_s^{2β / (2β + d)}`!)! -/
theorem spatialArray_multiFreq_beyondBorn_continuation_ND {d : ℕ} {ι : Type*} [Fintype ι]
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
    ∃ (ω_0 κ_path r_path : ℝ) (M : ℕ)
      (K_param : ℝ → SupportedL2 X hX → ((ι → L2R d) →L[ℂ] SupportedL2 X hX)),
      0 < ω_0 ∧ ω_0 ≤ 1 ∧ 0 < κ_path ∧ 0 < r_path ∧ 1 ≤ M ∧
      ‖(S_d ω_0).G‖ * ‖η_star‖ < 1 / 2 ∧
      let t_seq : ℕ → ℝ := fun j => ω_0 + ((j : ℝ) / (M : ℝ)) * (1 - ω_0)
      let S_seq : ℕ → _ := fun j => S_d (t_seq j)
      let K_sel : ℕ → _ := fun j => K_param (t_seq j)
      ∀ {β S_meas ε_x ε_s δ_gn : ℝ} (m_stage N_s : ℕ),
        2 ≤ m_stage → (d : ℝ) / 2 < β → 0 ≤ S_meas →
        0 < ε_s → ε_s ≤ stage2LepskiiThresholdND d L β S_meas →
        0 < δ_gn →
        2 * adaptiveLatticeOrder (stage2SensorHorizonND ε_s) + 1 ≤ N_s →
        spatialDFTAliasingConstND d β * L ^ (β + (d : ℝ) / 2) * S_meas / (N_s : ℝ) ^ β +
            L ^ d * ε_x ≤ ε_s →
        stage2LepskiiConstND d L β S_meas * ε_s ^ (2 * β / (2 * β + (d : ℝ))) ≤ δ_gn →
        8 * κ_path * δ_gn ≤ r_path / 4 →
        ‖K_multi‖ * δ_gn ≤ r_path / 4 →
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
          (∀ j : ℕ, j ≤ M →
            ‖spatialArrayMultiFreqChainND hL Y hY S_seq K_sel K_multi m_stage N_s ε_s y_seq j -
                η_star‖ ≤ r_path / 2 ∧
              IsUnit (1 - (S_seq j).G
                (spatialArrayMultiFreqChainND hL Y hY S_seq K_sel K_multi m_stage N_s ε_s
                  y_seq j))) ∧
          (∀ m_final : ℕ,
            Nat.ceil (Real.log (r_path / (2 * κ_path * δ_gn)) / Real.log 2) ≤ m_final →
            ‖spatialArrayMultiFreqFinalRefineND hL Y hY S_seq K_sel K_multi m_stage M m_final N_s
                ε_s y_seq - η_star‖ ≤ 10 * κ_path * δ_gn) := by
  intro S_d η_star K_multi hL
  obtain ⟨ω_0, κ_path, r_path, M, K_param, hω0_pos, hω0_le1, hκ_pos, hr_pos, hM, hborn, _,
    hnoisy⟩ :=
    rieszND_vacuum_to_highFreq_beyondBorn_continuation (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX
      Y hY hXsub hT η_star hgood
  refine ⟨ω_0, κ_path, r_path, M, K_param, hω0_pos, hω0_le1, hκ_pos, hr_pos, hM, hborn, ?_⟩
  intro t_seq S_seq K_sel β S_meas ε_x ε_s δ_gn m_stage N_s hm hβ hSm hεs_pos hεs_le hδ_gn hNs
    hεs_bd hδ_bd h8κ hKδ g_seq y_seq hstage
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
  exact hnoisy m_stage (spatialArrayMultiFreqSynthSeqND hL Y hY N_s ε_s y_seq) δ_gn hm hδ_gn
    h8κ hKδ hϕ_noise

/-- **CROWN 3D PHYSICAL THEOREM — LITERAL 3D OUTGOING HELMHOLTZ PDE AT EVERY FREQUENCY `ω ∈ [0, 1]`
+ 100% SPATIAL-POINT-SENSOR-ARRAY-IN, VACUUM-INITIALIZED, MULTI-FREQUENCY BEYOND-BORN SOLVER:**
for ANY arbitrarily strong bounded 3D scatterer `η : LInfR3 X` (**ZERO Born smallness at target
high frequency `ω = 1`!**), assuming ONLY non-resonance + distorted-Born left-invertibility along
`ω ∈ [0, 1]` and joint spatial–spectral contraction `‖P_X P_{⋂ j, Y j}‖ < 1`, simultaneously
certifies:
1. **`Helmholtz3DBeyondBornPhysicalWavefieldCert` at EVERY frequency `ω ∈ [0, 1]`:** literal 3D
   Lippmann–Schwinger + whole-space distributional 3D Helmholtz PDE + classical exterior 3D
   Helmholtz PDE + `O(r⁻²)` far-field + literal outgoing Sommerfeld radiation at EVERY frequency
   from `ω = 0` straight through target high frequency `ω = 1`!
2. **100% Spatial-Point-Sensor-Array-In, Vacuum-Initialized, Multi-Frequency Beyond-Born Solver:**
   initialized directly by 1-step linear Born inversion `spatialArrayMultiFreqInitND ... y_seq` at
   explicit low frequency `ω_0 ∈ (0, 1]` (`‖(S_H ω_0).G‖ * ‖η_*‖ < 1 / 2`, **ZERO prior guess,
   ZERO Stage-1 CGO, ZERO frequency-domain inputs, ZERO integrals, ZERO `(β, S_meas)` oracles!**),
   maintaining certified non-resonance `IsUnit (1 - (S_seq j).G (chain j))` at EVERY stage
   `0 ≤ j ≤ M` with ZERO error accumulation and hitting **`≤ 10 * κ_path * δ_gn`** (minimax
   `O(ε_s^{2β / (2β + 3)})`) at target high frequency `ω = 1`! -/
theorem helmholtz3D_spatialArray_multiFreq_beyondBorn_continuation {ι : Type*} [Fintype ι]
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
      ∃ (ω_0 κ_path r_path : ℝ) (M : ℕ)
        (K_param : ℝ → SupportedL2 X hX → ((ι → L2R 3) →L[ℂ] SupportedL2 X hX)),
        0 < ω_0 ∧ ω_0 ≤ 1 ∧ 0 < κ_path ∧ 0 < r_path ∧ 1 ≤ M ∧
        ‖(S_H ω_0).G‖ * ‖η_star‖ < 1 / 2 ∧
        let t_seq : ℕ → ℝ := fun j => ω_0 + ((j : ℝ) / (M : ℝ)) * (1 - ω_0)
        let S_seq : ℕ → _ := fun j => S_H (t_seq j)
        let K_sel : ℕ → _ := fun j => K_param (t_seq j)
        ∀ {β S_meas ε_x ε_s δ_gn : ℝ} (m_stage N_s : ℕ),
          2 ≤ m_stage → (3 : ℝ) / 2 < β → 0 ≤ S_meas →
          0 < ε_s → ε_s ≤ stage2LepskiiThresholdND 3 L β S_meas →
          0 < δ_gn →
          2 * adaptiveLatticeOrder (stage2SensorHorizonND ε_s) + 1 ≤ N_s →
          spatialDFTAliasingConstND 3 β * L ^ (β + (3 : ℝ) / 2) * S_meas / (N_s : ℝ) ^ β +
              L ^ 3 * ε_x ≤ ε_s →
          stage2LepskiiConstND 3 L β S_meas * ε_s ^ (2 * β / (2 * β + (3 : ℝ))) ≤ δ_gn →
          8 * κ_path * δ_gn ≤ r_path / 4 →
          ‖K_multi‖ * δ_gn ≤ r_path / 4 →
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
            (∀ j : ℕ, j ≤ M →
              ‖spatialArrayMultiFreqChainND hL Y hY S_seq K_sel K_multi m_stage N_s ε_s y_seq j -
                  η_star‖ ≤ r_path / 2 ∧
                IsUnit (1 - (S_seq j).G
                  (spatialArrayMultiFreqChainND hL Y hY S_seq K_sel K_multi m_stage N_s ε_s
                    y_seq j))) ∧
            (∀ m_final : ℕ,
              Nat.ceil (Real.log (r_path / (2 * κ_path * δ_gn)) / Real.log 2) ≤ m_final →
              ‖spatialArrayMultiFreqFinalRefineND hL Y hY S_seq K_sel K_multi m_stage M m_final N_s
                  ε_s y_seq - η_star‖ ≤ 10 * κ_path * δ_gn) := by
  intro S_H η_star K_multi hL
  obtain ⟨hpde, ω_0, κ_path, r_path, M, K_param, hω0_pos, hω0_le1, hκ_pos, hr_pos, hM, hborn, _,
    hnoisy⟩ :=
    helmholtz3D_vacuum_to_highFreq_beyondBorn_continuation k_v θ_v hθ hX Y hY hR hXsub hT η_star
      hgood
  refine ⟨hpde, ω_0, κ_path, r_path, M, K_param, hω0_pos, hω0_le1, hκ_pos, hr_pos, hM, hborn, ?_⟩
  intro t_seq S_seq K_sel β S_meas ε_x ε_s δ_gn m_stage N_s hm hβ hSm hεs_pos hεs_le hδ_gn hNs
    hεs_bd hδ_bd h8κ hKδ g_seq y_seq hstage
  have hϕ_noise : ∀ j : ℕ, j ≤ M →
      ‖spatialArrayMultiFreqSynthSeqND hL Y hY N_s ε_s y_seq j -
        resolventForwardMap (S_seq j) η_star‖ ≤ δ_gn := by
    intro j hj
    obtain ⟨hg_cont, hg_supp, hg_ae, hs2_sum, hs2_le, hnoise_y⟩ := hstage j hj
    dsimp only [S_seq, S_H, helmholtz3DFreqScaledSystem] at hg_ae hs2_sum hs2_le
    exact (norm_spatialArrayLepskiiSensorSynthND_sub_resolventForwardMap_3D_le
      (fun v => t_seq j * k_v v) θ_v hX Y hY hR hXsub hRL η
      hβ hSm hεs_pos hεs_le hNs hεs_bd (g_seq j) (y_seq j) hg_cont hg_supp hg_ae hs2_sum hs2_le
      hnoise_y).trans hδ_bd
  exact hnoisy m_stage (spatialArrayMultiFreqSynthSeqND hL Y hY N_s ε_s y_seq) δ_gn hm hδ_gn
    h8κ hKδ hϕ_noise

end SpatialArrayMultiFreqSolvers

end MathlibExt.Analysis.Scattering.SpatialArrayMultiFrequencyContinuationND
