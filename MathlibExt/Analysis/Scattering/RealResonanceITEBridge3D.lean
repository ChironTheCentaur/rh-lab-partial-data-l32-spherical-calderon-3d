/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PartialDirectionBornWedge3D
public import MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND
public import MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND
public import MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND
public import MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND
public import MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D
public import MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND

/-!
# Real-resonance `L^∞`–`L²` bridge, spectral avoidance, and ITE recovery in 3D (AH12)

Bridges the `L^∞(X)` complex-wavenumber Lippmann–Schwinger operator
(`ComplexWavenumberAnalyticityAndDispersion3DND.lsOp`) and the `L²(X)` Hilbert–Schmidt operator
(`LippmannSchwingerFredholmResonances3DND.lsOp`) via the Banach push-through factorization
`isUnit_one_sub_comp_of_isUnit`, transferring analytic Fredholm discreteness and passive
non-resonance to `L^∞(X)`, and separates interior transmission eigenvalues (Herglotz far-field
kernel elements) from Lippmann–Schwinger resonances for passive media.

1. **`LInfToL2ResonanceEquiv`:**
   - `lInfToL2X`, `mulExtOp`, `potZ`, `hasDerivAt_potZ`, `differentiable_potZ`.
   - `potZ_comp_lInfToL2X`, `lInfToL2X_comp_potZ`.
   - `mem_nonResonantSet_iff_not_mem_lsResonanceSet`, `lsResolvent_LInf_eq_pushThrough`,
     `resonanceState_L2_regularity_LInf`.
   - `eventually_mem_nonResonantSet_punctured`, `exists_detuned_nonResonant_real_band`,
     `finite_real_resonances_in_Icc`, `no_positive_real_resonance_of_passive`.
2. **`InteriorTransmissionEigenvalues3D`:**
   - `IsHerglotzITE`, `isHerglotzITE_iff_scatteringMatrix_fixed`,
     `not_isHerglotzITE_of_absorbing`.
   - `ite_does_not_obstruct_passive_resolvent_3D`,
     `ite_does_not_obstruct_passive_noisy_recon_3D`,
     `detuned_real_band_uniform_resolvent_bound_3D`.
3. **`Capstone`:**
   - `real_resonance_ite_bridge_3D_capstone`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.RealResonanceITEBridge3D

open MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace FourierTransform Laplacian

open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D (contrastExt)
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.HighFrequencyIncreasingStability3D
open MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND
  (isUnit_one_sub_comp_of_isUnit)
open MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND
  (volX ae_norm_le_norm_LInfR3)
open MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND
  (extFun extFun_coeFn norm_extFun)
open MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND
  (memLp_contrast_mul not_mem_lsResonanceSet_of_passive)
open MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND
  (realResonanceSet)
open MathlibExt.Analysis.Scattering.ScatteringMatrixUnitarity3DND
  (L2S2 farFieldOp3D scatteringMatrix3D)
open MathlibExt.Analysis.Scattering.RellichExteriorUniquenessAndHerglotz3DND
  (farFieldOp3D_injective_of_absorbing)
open MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D
  (resolventNorm ballRadius ballMass isUnit_and_norm_lsResolvent_le_of_norm_sub_le
    noisy_dataOnly_active_ball massOf dataReconOf omegaOf)
open MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D (choiceT choiceT₀)
open MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D (openCube)
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN (dirDeriv)
open MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D (e3)
open MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D (farFieldData)

local notation "Z1_lsOp" =>
  ComplexWavenumberAnalyticityAndDispersion3DND.lsOp
local notation "Z1_lsResolvent" =>
  ComplexWavenumberAnalyticityAndDispersion3DND.lsResolvent
local notation "Z1_nonResonantSet" =>
  ComplexWavenumberAnalyticityAndDispersion3DND.nonResonantSet
local notation "Z1_K" =>
  ComplexWavenumberAnalyticityAndDispersion3DND.complexHelmholtzL2ToLInfOp
local notation "Z1_dK" =>
  ComplexWavenumberAnalyticityAndDispersion3DND.complexHelmholtzDerivOp
local notation "Z4_lsOp" =>
  LippmannSchwingerFredholmResonances3DND.lsOp
local notation "Z4_lsResonanceSet" =>
  LippmannSchwingerFredholmResonances3DND.lsResonanceSet

/-! ## Section 1: `L^∞(X)`–`L²(X)` push-through equivalence and resonance avoidance -/

section LInfToL2ResonanceEquiv

variable {R : ℝ} {X : Set R3} (hX : MeasurableSet X) (hR : 0 < R)
  (hXsub : X ⊆ closedBall (0 : R3) R)

/-- Bounded inclusion `L^∞(X) →L[ℂ] L²(X)` on a bounded measurable scatterer `X ⊆ B̄(0, R)`. -/
def lInfToL2X : LInfR3 X →L[ℂ] Lp ℂ 2 (volX X) :=
  let hfin : volX X Set.univ ≠ ⊤ := by
    change ((volume : Measure R3).restrict X) Set.univ ≠ ⊤
    rw [Measure.restrict_apply_univ]
    exact volume_ne_top_of_subset_closedBall hXsub
  have hmem : ∀ u : LInfR3 X, MemLp (u : R3 → ℂ) 2 (volX X) := fun u =>
    have : IsFiniteMeasure (volX X) := ⟨hfin.lt_top⟩
    (Lp.memLp u).mono_exponent (by norm_num)
  LinearMap.mkContinuous
    { toFun := fun u => (hmem u).toLp _
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [(hmem (u + v)).coeFn_toLp,
          Lp.coeFn_add ((hmem u).toLp _) ((hmem v).toLp _),
          (hmem u).coeFn_toLp, (hmem v).coeFn_toLp, Lp.coeFn_add u v] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply]
      map_smul' := fun c u => by
        apply Lp.ext
        filter_upwards [(hmem (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((hmem u).toLp _),
          (hmem u).coeFn_toLp, Lp.coeFn_smul c u] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply] }
    (Real.sqrt ((volX X).real Set.univ))
    (fun u => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hraw : eLpNorm (u : R3 → ℂ) 2 (volX X) ≤
          (volX X) Set.univ ^ (1 / 2 : ℝ) * ENNReal.ofReal ‖u‖ := by
        simpa only [ENNReal.toReal_ofNat, one_div] using
          eLpNorm_le_of_ae_bound (p := 2) (μ := volX X)
            (Lp.aestronglyMeasurable u) (ae_norm_le_norm_LInfR3 u)
      have hsq : ((volX X) Set.univ ^ (1 / 2 : ℝ)).toReal =
          Real.sqrt ((volX X).real Set.univ) := by
        rw [Measure.real_def, Real.sqrt_eq_rpow, ← ENNReal.toReal_rpow, one_div]
      rw [Lp.norm_toLp]
      calc (eLpNorm (u : R3 → ℂ) 2 (volX X)).toReal
          ≤ ((volX X) Set.univ ^ (1 / 2 : ℝ) * ENNReal.ofReal ‖u‖).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top
              (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin) ENNReal.ofReal_ne_top) hraw
        _ = Real.sqrt ((volX X).real Set.univ) * ‖u‖ := by
            rw [ENNReal.toReal_mul, hsq, ENNReal.toReal_ofReal (norm_nonneg _)])

theorem lInfToL2X_coeFn (u : LInfR3 X) :
    (lInfToL2X hXsub u : R3 → ℂ) =ᵐ[volX X] (u : R3 → ℂ) := by
  have hfin : volX X Set.univ ≠ ⊤ := by
    change ((volume : Measure R3).restrict X) Set.univ ≠ ⊤
    rw [Measure.restrict_apply_univ]
    exact volume_ne_top_of_subset_closedBall hXsub
  have : IsFiniteMeasure (volX X) := ⟨hfin.lt_top⟩
  exact ((Lp.memLp u).mono_exponent (by norm_num)).coeFn_toLp

/-- Multiplication by a bounded contrast `η ∈ L^∞(X)` followed by zero extension to `L²(ℝ³)`. -/
def mulExtOp (η : LInfR3 X) : Lp ℂ 2 (volX X) →L[ℂ] L2R 3 :=
  LinearMap.mkContinuous
    { toFun := fun f => extFun hX ((memLp_contrast_mul η f).toLp _)
      map_add' := fun f g => by
        have hsum : (memLp_contrast_mul η (f + g)).toLp _ =
            (memLp_contrast_mul η f).toLp _ + (memLp_contrast_mul η g).toLp _ := by
          apply Lp.ext
          filter_upwards [(memLp_contrast_mul η (f + g)).coeFn_toLp,
            Lp.coeFn_add ((memLp_contrast_mul η f).toLp _) ((memLp_contrast_mul η g).toLp _),
            (memLp_contrast_mul η f).coeFn_toLp, (memLp_contrast_mul η g).coeFn_toLp,
            Lp.coeFn_add f g] with y h1 h2 h3 h4 h5
          rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
        rw [hsum]
        apply Lp.ext
        filter_upwards [extFun_coeFn hX _,
          Lp.coeFn_add (extFun hX _) (extFun hX _),
          extFun_coeFn hX _, extFun_coeFn hX _,
          (ae_restrict_iff' hX).mp (Lp.coeFn_add ((memLp_contrast_mul η f).toLp _)
            ((memLp_contrast_mul η g).toLp _))] with y h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hy : y ∈ X
        · simp only [Set.indicator_of_mem hy, h5 hy, Pi.add_apply]
        · simp [Set.indicator_of_notMem hy]
      map_smul' := fun c f => by
        have hsm : (memLp_contrast_mul η (c • f)).toLp _ =
            c • (memLp_contrast_mul η f).toLp _ := by
          apply Lp.ext
          filter_upwards [(memLp_contrast_mul η (c • f)).coeFn_toLp,
            Lp.coeFn_smul c ((memLp_contrast_mul η f).toLp _),
            (memLp_contrast_mul η f).coeFn_toLp, Lp.coeFn_smul c f] with y h1 h2 h3 h4
          rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          ring
        rw [RingHom.id_apply, hsm]
        apply Lp.ext
        filter_upwards [extFun_coeFn hX _,
          Lp.coeFn_smul c (extFun hX _), extFun_coeFn hX _,
          (ae_restrict_iff' hX).mp (Lp.coeFn_smul c ((memLp_contrast_mul η f).toLp _))]
          with y h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3]
        by_cases hy : y ∈ X
        · simp only [Set.indicator_of_mem hy, h4 hy, Pi.smul_apply]
        · simp [Set.indicator_of_notMem hy] }
    ‖η‖
    (fun f => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_extFun, Lp.norm_toLp]
      have hle : eLpNorm (fun y => (η : R3 → ℂ) y * f y) 2 (volX X) ≤
          ENNReal.ofReal ‖η‖ * eLpNorm (f : R3 → ℂ) 2 (volX X) :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          ((Lp.aestronglyMeasurable η).mul (Lp.aestronglyMeasurable f))
          (by
            filter_upwards [ae_norm_le_norm_LInfR3 η] with y hy
            rw [Pi.mul_apply, norm_mul]
            exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)) 2
      calc (eLpNorm (fun y => (η : R3 → ℂ) y * f y) 2 (volX X)).toReal
          ≤ (ENNReal.ofReal ‖η‖ * eLpNorm (f : R3 → ℂ) 2 (volX X)).toReal :=
            ENNReal.toReal_mono
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) hle
        _ = ‖η‖ * ‖f‖ := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _), ← Lp.norm_def])

theorem mulExtOp_coeFn (η : LInfR3 X) (f : Lp ℂ 2 (volX X)) :
    (mulExtOp hX η f : R3 → ℂ) =ᵐ[volume]
      X.indicator (((memLp_contrast_mul η f).toLp _ : Lp ℂ 2 (volX X)) : R3 → ℂ) :=
  extFun_coeFn hX _

theorem mulExtOp_coeFn_restrict (η : LInfR3 X) (f : Lp ℂ 2 (volX X)) :
    (mulExtOp hX η f : R3 → ℂ) =ᵐ[volX X] fun y => (η : R3 → ℂ) y * f y := by
  filter_upwards [ae_restrict_of_ae (mulExtOp_coeFn hX η f),
    ae_restrict_mem hX, (memLp_contrast_mul η f).coeFn_toLp] with y h1 hy h2
  rw [h1, Set.indicator_of_mem hy, h2]

/-- Contrast-weighted complex-wavenumber potential `a_z : L²(X) →L[ℂ] L^∞(X)`,
`(a_z f)(x) = z² ∫_X G_z(x - y) η(y) f(y) dy`. -/
def potZ (z : ℂ) (η : LInfR3 X) : Lp ℂ 2 (volX X) →L[ℂ] LInfR3 X :=
  (z ^ 2) • (Z1_K hX hR hXsub z).comp (mulExtOp hX η)

/-- Explicit complex derivative of `z ↦ potZ z η`. -/
theorem hasDerivAt_potZ (η : LInfR3 X) (z : ℂ) :
    HasDerivAt (fun w => potZ hX hR hXsub w η)
      ((2 * z) • (Z1_K hX hR hXsub z).comp (mulExtOp hX η) +
        (z ^ 2) • (Z1_dK hX hR hXsub z).comp (mulExtOp hX η)) z := by
  have hK :=
    (ComplexWavenumberAnalyticityAndDispersion3DND.hasDerivAt_complexHelmholtzL2ToLInfOp
      hX hR hXsub z).clm_comp (hasDerivAt_const z (mulExtOp hX η))
  have hp : HasDerivAt (fun w : ℂ => w ^ 2) (2 * z) z := by
    simpa using hasDerivAt_pow 2 z
  refine (hp.smul hK).congr_deriv ?_
  simp only [ContinuousLinearMap.comp_zero, add_zero]
  rw [add_comm]

/-- `z ↦ potZ z η` is entire in operator norm. -/
theorem differentiable_potZ (η : LInfR3 X) :
    Differentiable ℂ (fun z => potZ hX hR hXsub z η) :=
  fun z => (hasDerivAt_potZ hX hR hXsub η z).differentiableAt

theorem ae_eq_lInfToSupportedL2 (η : LInfR3 X) :
    (((lInfToSupportedL2 hX hR hXsub η : SupportedL2 X hX) : L2R 3) : R3 → ℂ) =ᵐ[volX X]
      (η : R3 → ℂ) := by
  filter_upwards [ae_restrict_of_ae (contrastExtL2_coeFn hX hR hXsub η),
    ae_restrict_mem hX] with y h1 hy
  change (contrastExtL2 hX hR hXsub η : R3 → ℂ) y = (η : R3 → ℂ) y
  rw [h1, contrastExt, Set.indicator_of_mem hy]

/-- First factorization: `Z1.lsOp z (lInfToSupportedL2 η) = potZ z η ∘ lInfToL2X`. -/
theorem potZ_comp_lInfToL2X (z : ℂ) (η : LInfR3 X) :
    (potZ hX hR hXsub z η).comp (lInfToL2X hXsub) =
      Z1_lsOp hX hR hXsub z (lInfToSupportedL2 hX hR hXsub η) := by
  ext1 u
  change (z ^ 2) • (Z1_K hX hR hXsub z) (mulExtOp hX η (lInfToL2X hXsub u)) =
    (z ^ 2) • (Z1_K hX hR hXsub z) (scatteredSourceOp 0 0 hX (lInfToSupportedL2 hX hR hXsub η) u)
  congr 2
  apply Lp.ext
  filter_upwards [mulExtOp_coeFn hX η (lInfToL2X hXsub u),
    scatteredSourceOp_coeFn 0 0 hX (lInfToSupportedL2 hX hR hXsub η) u,
    (ae_restrict_iff' hX).mp (memLp_contrast_mul η (lInfToL2X hXsub u)).coeFn_toLp,
    (ae_restrict_iff' hX).mp (lInfToL2X_coeFn hXsub u),
    (ae_restrict_iff' hX).mp (ae_eq_lInfToSupportedL2 hX hR hXsub η)] with y h1 h2 h3 h4 h5
  rw [h1, h2, scatteredSourceFun]
  by_cases hy : y ∈ X
  · simp only [Set.indicator_of_mem hy, h3 hy, h4 hy, planeWaveFun,
      inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    exact congrArg (· * (u : R3 → ℂ) y) (h5 hy).symm
  · simp [Set.indicator_of_notMem hy]

/-- Second factorization: `lInfToL2X ∘ potZ z η = Z4.lsOp η z`. -/
theorem lInfToL2X_comp_potZ (z : ℂ) (η : LInfR3 X) :
    (lInfToL2X hXsub).comp (potZ hX hR hXsub z η) = Z4_lsOp hX hR hXsub η z := by
  ext1 f
  apply Lp.ext
  have hpot : (potZ hX hR hXsub z η f : R3 → ℂ) =ᵐ[volX X]
      fun x => z ^ 2 *
        ComplexWavenumberAnalyticityAndDispersion3DND.kernelL2ToLInfRaw
          (ComplexWavenumberAnalyticityAndDispersion3DND.complexGreenKernel z)
          X (mulExtOp hX η f) x := by
    filter_upwards [Lp.coeFn_smul (z ^ 2) ((Z1_K hX hR hXsub z) (mulExtOp hX η f)),
      ComplexWavenumberAnalyticityAndDispersion3DND.kernelL2ToLInfOp_coeFn
        hX hR hXsub
        (ComplexWavenumberAnalyticityAndDispersion3DND.kernelBound_complexGreenKernel
          hXsub z)
        (mulExtOp hX η f)] with x h1 h2
    change (((z ^ 2) • (Z1_K hX hR hXsub z) (mulExtOp hX η f) : LInfR3 X) : R3 → ℂ) x = _
    rw [h1, Pi.smul_apply, smul_eq_mul]
    congr 1
  filter_upwards [lInfToL2X_coeFn hXsub (potZ hX hR hXsub z η f), hpot,
    LippmannSchwingerFredholmResonances3DND.lsOp_ae_eq
      hX hR hXsub η z f] with x h1 h2 h3
  rw [ContinuousLinearMap.comp_apply, h1, h2, h3]
  unfold ComplexWavenumberAnalyticityAndDispersion3DND.kernelL2ToLInfRaw
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [mulExtOp_coeFn_restrict hX η f] with y hy
  rw [hy]
  unfold ComplexWavenumberAnalyticityAndDispersion3DND.complexGreenKernel dampedGreen3D
  rw [show -(-(Complex.I * z)) * (‖x - y‖ : ℂ) = -(-Complex.I * z) * (‖x - y‖ : ℂ) by ring]
  ring

/-- **Exact `L^∞`–`L²` non-resonance equivalence** via Banach push-through:
`z ∈ Z1.nonResonantSet (lInfToSupportedL2 η) ↔ z ∉ Z4.lsResonanceSet η`. -/
theorem mem_nonResonantSet_iff_not_mem_lsResonanceSet (z : ℂ) (η : LInfR3 X) :
    z ∈ Z1_nonResonantSet hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) ↔
      z ∉ Z4_lsResonanceSet hX hR hXsub η := by
  change IsUnit (1 - Z1_lsOp hX hR hXsub z (lInfToSupportedL2 hX hR hXsub η)) ↔
    ¬¬IsUnit (1 - Z4_lsOp hX hR hXsub η z)
  rw [not_not, ← potZ_comp_lInfToL2X hX hR hXsub z η, ← lInfToL2X_comp_potZ hX hR hXsub z η]
  exact ⟨fun h => (isUnit_one_sub_comp_of_isUnit (lInfToL2X hXsub) (potZ hX hR hXsub z η) h).1,
    fun h => (isUnit_one_sub_comp_of_isUnit (potZ hX hR hXsub z η) (lInfToL2X hXsub) h).1⟩

/-- **Push-through formula for the `L^∞(X)` resolvent** in terms of the `L²(X)` resolvent:
`(1 - V_z η)⁻¹ = 1 + a_z ∘ (1 - V_z^{L²} η)⁻¹ ∘ ι`. -/
theorem lsResolvent_LInf_eq_pushThrough (η : LInfR3 X) {z : ℂ}
    (hz : z ∉ Z4_lsResonanceSet hX hR hXsub η) :
    Z1_lsResolvent hX hR hXsub z (lInfToSupportedL2 hX hR hXsub η) =
      1 + (potZ hX hR hXsub z η).comp
        ((Ring.inverse (1 - Z4_lsOp hX hR hXsub η z)).comp (lInfToL2X hXsub)) := by
  have hba : IsUnit (1 - (lInfToL2X hXsub).comp (potZ hX hR hXsub z η)) := by
    rw [lInfToL2X_comp_potZ hX hR hXsub z η]
    exact not_not.mp hz
  have h := (isUnit_one_sub_comp_of_isUnit (potZ hX hR hXsub z η) (lInfToL2X hXsub) hba).2
  rwa [potZ_comp_lInfToL2X hX hR hXsub z η, lInfToL2X_comp_potZ hX hR hXsub z η] at h

/-- **Automatic `L² → L^∞` bootstrap for resonance states:** every `L²(X)` resonance state
`u = V_z^{L²} η u` lifts via `v = a_z u ∈ L^∞(X)` to a bounded `L^∞(X)` resonance state with
`ι v = u`. -/
theorem resonanceState_L2_regularity_LInf (η : LInfR3 X) (z : ℂ) {u : Lp ℂ 2 (volX X)}
    (hu : Z4_lsOp hX hR hXsub η z u = u) :
    ∃ v : LInfR3 X,
      v = potZ hX hR hXsub z η u ∧
      lInfToL2X hXsub v = u ∧
      Z1_lsOp hX hR hXsub z (lInfToSupportedL2 hX hR hXsub η) v = v ∧
      (u ≠ 0 → v ≠ 0) := by
  let v : LInfR3 X := potZ hX hR hXsub z η u
  have hiv : lInfToL2X hXsub v = u := by
    have h := congrArg (fun T : Lp ℂ 2 (volX X) →L[ℂ] Lp ℂ 2 (volX X) => T u)
      (lInfToL2X_comp_potZ hX hR hXsub z η)
    simpa [v, hu] using h
  refine ⟨v, rfl, hiv, ?_, fun hu0 hv0 => hu0 (by rw [← hiv, hv0, map_zero])⟩
  rw [← potZ_comp_lInfToL2X hX hR hXsub z η, ContinuousLinearMap.comp_apply, hiv]

/-- **Analytic Fredholm discreteness transferred to `L^∞(X)`:** every `z₀ ∈ ℂ` has a punctured
neighbourhood contained in `Z1.nonResonantSet`. -/
theorem eventually_mem_nonResonantSet_punctured (η : LInfR3 X) (z₀ : ℂ) :
    ∀ᶠ z in 𝓝[≠] z₀, z ∈ Z1_nonResonantSet hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) := by
  filter_upwards
    [LippmannSchwingerFredholmResonances3DND.eventually_not_mem_lsResonanceSet
      hX hR hXsub η z₀] with z hz
  exact (mem_nonResonantSet_iff_not_mem_lsResonanceSet hX hR hXsub z η).mpr hz

/-- **Real-axis equivalence:** for real `k`, `(k : ℂ) ∈ Z1.nonResonantSet` iff
`k ∉ realResonanceSet`. -/
theorem ofReal_mem_nonResonantSet_iff (η : LInfR3 X) (k : ℝ) :
    (k : ℂ) ∈ Z1_nonResonantSet hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) ↔
      k ∉ realResonanceSet hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) := by
  change IsUnit (1 - Z1_lsOp hX hR hXsub (k : ℂ) (lInfToSupportedL2 hX hR hXsub η)) ↔
    ¬¬IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η))
  rw [not_not,
    ComplexWavenumberAnalyticityAndDispersion3DND.lsOp_ofReal
      hX hR hXsub k (lInfToSupportedL2 hX hR hXsub η)]

/-- **Detuned non-resonant real frequency:** near any real `k₀` and within any `ε > 0`, there is
a real `k ∈ (k₀, k₀ + ε)` belonging to `Z1.nonResonantSet` and outside `realResonanceSet`. -/
theorem exists_detuned_nonResonant_real_band (η : LInfR3 X) (k₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℝ, k ∈ Ioo k₀ (k₀ + ε) ∧
      (k : ℂ) ∈ Z1_nonResonantSet hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) ∧
      k ∉ realResonanceSet hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) := by
  have hev := eventually_mem_nonResonantSet_punctured hX hR hXsub η (k₀ : ℂ)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hmem⟩ := hev
  let t : ℝ := min ε δ / 2
  have ht_pos : 0 < t := by positivity
  have ht_lt_ε : t < ε := by
    have : min ε δ ≤ ε := min_le_left _ _
    dsimp only [t]; linarith
  have ht_lt_δ : t < δ := by
    have : min ε δ ≤ δ := min_le_right _ _
    dsimp only [t]; linarith
  let k : ℝ := k₀ + t
  have hdist : dist (k : ℂ) (k₀ : ℂ) < δ := by
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show k - k₀ = t by dsimp only [k]; ring, abs_of_pos ht_pos]
    exact ht_lt_δ
  have hne : (k : ℂ) ≠ (k₀ : ℂ) := by
    intro heq
    have : k = k₀ := Complex.ofReal_injective heq
    dsimp only [k] at this; linarith
  have hnr : (k : ℂ) ∈ Z1_nonResonantSet hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) :=
    hmem hdist hne
  refine ⟨k, ⟨by dsimp only [k]; linarith, by dsimp only [k]; linarith⟩, hnr, ?_⟩
  exact (ofReal_mem_nonResonantSet_iff hX hR hXsub η k).mp hnr

/-- **Finitely many real resonances in every compact interval `[a, b]`.** -/
theorem finite_real_resonances_in_Icc (η : LInfR3 X) (a b : ℝ) :
    (Icc a b ∩ {k : ℝ |
      (k : ℂ) ∉ Z1_nonResonantSet hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)}).Finite := by
  let r : ℝ := max |a| |b|
  have hsub : Icc a b ∩ {k : ℝ |
      (k : ℂ) ∉ Z1_nonResonantSet hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)} ⊆
      (fun k : ℝ => (k : ℂ)) ⁻¹' (Z4_lsResonanceSet hX hR hXsub η ∩ closedBall (0 : ℂ) r) := by
    rintro k ⟨hk, hnot⟩
    refine ⟨?_, ?_⟩
    · by_contra hok
      exact hnot ((mem_nonResonantSet_iff_not_mem_lsResonanceSet hX hR hXsub (k : ℂ) η).mpr hok)
    · rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr
        ⟨by linarith [hk.1, neg_abs_le a, le_max_left |a| |b|],
         by linarith [hk.2, le_abs_self b, le_max_right |a| |b|]⟩
  exact ((LippmannSchwingerFredholmResonances3DND.finite_lsResonanceSet_inter_closedBall
      hX hR hXsub η r).preimage Complex.ofReal_injective.injOn).subset hsub

/-- **No positive real resonances for passive bounded contrasts** (transferred to `L^∞(X)`). -/
theorem no_positive_real_resonance_of_passive (η : LInfR3 X) {k : ℝ} (hk : 0 < k)
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : R3 → ℂ) y).im) :
    (k : ℂ) ∈ Z1_nonResonantSet hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) := by
  refine (mem_nonResonantSet_iff_not_mem_lsResonanceSet hX hR hXsub (k : ℂ) η).mpr ?_
  exact not_mem_lsResonanceSet_of_passive hX hR hXsub η (by simpa using hk) (by simp) hpas

end LInfToL2ResonanceEquiv

/-! ## Section 2: Interior transmission eigenvalues (ITEs) vs. Lippmann–Schwinger resonances -/

section InteriorTransmissionEigenvalues3D

variable {R : ℝ} {X : Set R3} (hX : MeasurableSet X) (hR : 0 < R)
  (hXsub : X ⊆ closedBall (0 : R3) R)

/-- A real frequency `k` is a **Herglotz interior transmission eigenvalue (ITE)** of `η` when the
far-field operator `F : L²(S²) → L²(S²)` has a nonzero kernel element `F g = 0`. -/
def IsHerglotzITE (k : ℝ) (η : SupportedL2 X hX) : Prop :=
  ∃ g : L2S2, g ≠ 0 ∧ farFieldOp3D k hX hR hXsub η g = 0

/-- For `k > 0`, `IsHerglotzITE` is equivalent to the scattering matrix `S = I + (i k / 2π) F`
having `1` as an eigenvalue. -/
theorem isHerglotzITE_iff_scatteringMatrix_fixed {k : ℝ} (hk : 0 < k) (η : SupportedL2 X hX) :
    IsHerglotzITE hX hR hXsub k η ↔
      ∃ g : L2S2, g ≠ 0 ∧ scatteringMatrix3D k hX hR hXsub η g = g := by
  have hc : (Complex.I * ((k / (2 * Real.pi) : ℝ) : ℂ)) ≠ 0 := by
    refine mul_ne_zero Complex.I_ne_zero ?_
    exact_mod_cast (show k / (2 * Real.pi) ≠ 0 by positivity)
  constructor <;> rintro ⟨g, hg0, hg⟩
  · exact ⟨g, hg0, by simp [scatteringMatrix3D, hg]⟩
  · refine ⟨g, hg0, ?_⟩
    have hsm : (Complex.I * ((k / (2 * Real.pi) : ℝ) : ℂ)) •
        farFieldOp3D k hX hR hXsub η g = 0 := by
      have h1 : g + (Complex.I * ((k / (2 * Real.pi) : ℝ) : ℂ)) •
          farFieldOp3D k hX hR hXsub η g = g := by
        simpa [scatteringMatrix3D] using hg
      exact add_left_cancel (a := g) (by simpa [add_zero] using h1)
    exact (smul_eq_zero_iff_right hc).mp hsm

/-- **No Herglotz ITEs for strictly absorbing media** (zero-smallness Rellich/energy theorem). -/
theorem not_isHerglotzITE_of_absorbing {k : ℝ} (hk : 0 < k) (η : SupportedL2 X hX)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η))
    {x₀ : R3} {ρ : ℝ} (hρ : 0 < ρ) (hball : ball x₀ ρ ⊆ X)
    (hpos : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 < ((η : L2R 3) y).im) :
    ¬IsHerglotzITE hX hR hXsub k η := by
  rintro ⟨g, hg0, hg⟩
  have hinj := farFieldOp3D_injective_of_absorbing hk hX hR hXsub hunit hρ hball hpos
  exact hg0 (hinj (by rw [hg, map_zero]))

/-- **ITEs do not obstruct the forward resolvent for passive media:** for any passive
`η ∈ L^∞(X)` and `k > 0` (even when `IsHerglotzITE` holds), `1 - V_k η` is invertible on `L^∞(X)`
and `(k : ℂ) ∈ Z1.nonResonantSet`. -/
theorem ite_does_not_obstruct_passive_resolvent_3D (η : LInfR3 X) {k : ℝ} (hk : 0 < k)
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : R3 → ℂ) y).im) :
    IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)) ∧
      (k : ℂ) ∈ Z1_nonResonantSet hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) := by
  have hnr := no_positive_real_resonance_of_passive hX hR hXsub η hk hpas
  refine ⟨?_, hnr⟩
  have h := (ofReal_mem_nonResonantSet_iff hX hR hXsub η k).mp hnr
  exact not_not.mp h

/-- **ITEs do not obstruct noisy data-only reconstruction for passive media:** given any passive
`η₀ ∈ L^∞(X)` and any `k > 0` (regardless of whether `k` is a Herglotz ITE of `η₀`),
`noisy_dataOnly_active_ball` applies uniformly on `‖η - η₀‖_∞ ≤ ballRadius k η₀`. -/
theorem ite_does_not_obstruct_passive_noisy_recon_3D {k : ℝ} (hk : 0 < k) (η₀ : LInfR3 X)
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η₀ : R3 → ℂ) y).im)
    (ξ₀ : R3) {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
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
  have hres : k ∉ realResonanceSet hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀) :=
    (ofReal_mem_nonResonantSet_iff hX hR hXsub η₀ k).mp
      (no_positive_real_resonance_of_passive hX hR hXsub η₀ hk hpas)
  exact noisy_dataOnly_active_ball hk hX hR hXsub η₀ hres ξ₀ hL hRL hr hrL hχ hχc hχs hχa h10
    hCχ hΔ hD

/-- **Detuned real-band uniform resolvent bound for arbitrary (possibly active/resonant) `η₀`:**
for any real `k₀` and any `ε > 0`, there exist `k ∈ (k₀, k₀ + ε)` and `Λ ≥ 0` such that
`1 - V_k η` is invertible with `‖(1 - V_k η)⁻¹‖ ≤ Λ` on the ball `‖η - η₀‖_∞ ≤ ballRadius k η₀`. -/
theorem detuned_real_band_uniform_resolvent_bound_3D (η₀ : LInfR3 X) (k₀ : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ k : ℝ, ∃ Λ : ℝ,
      k ∈ Ioo k₀ (k₀ + ε) ∧
      0 ≤ Λ ∧
      (k : ℂ) ∈ Z1_nonResonantSet hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀) ∧
      k ∉ realResonanceSet hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀) ∧
      ∀ η : LInfR3 X, ‖η - η₀‖ ≤ ballRadius k hX hR hXsub η₀ →
        IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)) ∧
        ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ ≤ Λ := by
  obtain ⟨k, hkI, hnr, hres⟩ := exists_detuned_nonResonant_real_band hX hR hXsub η₀ k₀ hε
  have hunit₀ :
      IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀)) :=
    not_not.mp hres
  refine ⟨k, 2 * resolventNorm k hX hR hXsub η₀, hkI, mul_nonneg zero_le_two (norm_nonneg _),
    hnr, hres, fun η hη => ?_⟩
  exact isUnit_and_norm_lsResolvent_le_of_norm_sub_le hX hR hXsub η₀ η hunit₀ hη

end InteriorTransmissionEigenvalues3D

/-! ## Section 3: Capstone -/

section Capstone

/-- **AH12 Capstone:** bundles (1) exact `L^∞`–`L²` non-resonance equivalence and push-through
resolvent identity, (2) finite real resonances on every compact interval `[a, b]`,
(3) detuned uniform resolvent stability around any real frequency `k₀` (including real resonances),
and (4) passive non-obstruction of resolvents even at Herglotz ITEs. -/
theorem real_resonance_ite_bridge_3D_capstone :
    (∀ {R : ℝ} {X : Set R3} (hX : MeasurableSet X) (hR : 0 < R)
      (hXsub : X ⊆ closedBall (0 : R3) R) (z : ℂ) (η : LInfR3 X),
      (z ∈ Z1_nonResonantSet hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) ↔
        z ∉ Z4_lsResonanceSet hX hR hXsub η) ∧
      (z ∉ Z4_lsResonanceSet hX hR hXsub η →
        Z1_lsResolvent hX hR hXsub z (lInfToSupportedL2 hX hR hXsub η) =
          1 + (potZ hX hR hXsub z η).comp
            ((Ring.inverse (1 - Z4_lsOp hX hR hXsub η z)).comp (lInfToL2X hXsub)))) ∧
    (∀ {R : ℝ} {X : Set R3} (hX : MeasurableSet X) (hR : 0 < R)
      (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (a b : ℝ),
      (Icc a b ∩ {k : ℝ |
        (k : ℂ) ∉ Z1_nonResonantSet hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)}).Finite) ∧
    (∀ {R : ℝ} {X : Set R3} (hX : MeasurableSet X) (hR : 0 < R)
      (hXsub : X ⊆ closedBall (0 : R3) R) (η₀ : LInfR3 X) (k₀ : ℝ) {ε : ℝ}, 0 < ε →
      ∃ k : ℝ, ∃ Λ : ℝ, k ∈ Ioo k₀ (k₀ + ε) ∧ 0 ≤ Λ ∧
        (k : ℂ) ∈ Z1_nonResonantSet hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀) ∧
        k ∉ realResonanceSet hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀) ∧
        ∀ η : LInfR3 X, ‖η - η₀‖ ≤ ballRadius k hX hR hXsub η₀ →
          IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)) ∧
          ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ ≤ Λ) ∧
    (∀ {R : ℝ} {X : Set R3} (hX : MeasurableSet X) (hR : 0 < R)
      (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {k : ℝ}, 0 < k →
      (∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : R3 → ℂ) y).im) →
      IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)) ∧
        (k : ℂ) ∈ Z1_nonResonantSet hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)) :=
  ⟨fun hX hR hXsub z η =>
     ⟨mem_nonResonantSet_iff_not_mem_lsResonanceSet hX hR hXsub z η,
      fun hz => lsResolvent_LInf_eq_pushThrough hX hR hXsub η hz⟩,
   fun hX hR hXsub η a b => finite_real_resonances_in_Icc hX hR hXsub η a b,
   fun hX hR hXsub η₀ k₀ _ hε => detuned_real_band_uniform_resolvent_bound_3D hX hR hXsub η₀ k₀ hε,
   fun hX hR hXsub η _ hk hpas => ite_does_not_obstruct_passive_resolvent_3D hX hR hXsub η hk hpas⟩

end Capstone

end MathlibExt.Analysis.Scattering.RealResonanceITEBridge3D
