/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatteringMatrixUnitarity3DND
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Compactness, Fredholm Spectrum, Hilbert–Schmidt Bound & Phase Shifts of the Nonlinear
3D Far-Field Operator (Track Z, rung Z2)

Builds on Track A Step 50 (`ScatteringMatrixUnitarity3DND`), which constructs the nonlinear
far-field operator `F = farFieldOp3D k hX hR hXsub η : L²(S²) →L[ℂ] L²(S²)` with continuous kernel
`A_∞(ω; θ)` and the scattering matrix `S = 1 + (i k / 2π) F`.

## Main results

1. **Continuous-kernel operators are compact (`Section 1`).** For a compact metric space `Ω` with a
   finite Borel measure `μ`, `kernelOp μ K` is the integral operator of `K ∈ C(Ω × Ω, ℂ)` on
   `L²(μ)`, with `‖kernelOp μ K‖ ≤ ‖K‖_∞ μ(Ω)`. Elementary tensors `f ⊗ h` give rank-one
   operators; their span is a point-separating star subalgebra of `C(Ω × Ω, ℂ)`, so by
   Stone–Weierstrass (`ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints`)
   and closedness of compact operators, `isCompactOperator_kernelOp`.
2. **Hilbert–Schmidt bound (`Section 2`).** `sum_norm_sq_kernelOp_le`: for every orthonormal family
   `e` and finite `s`, `∑_{i ∈ s} ‖T_K e_i‖² ≤ ∫∫ |K|²` (Bessel row by row).
3. **Fredholm theory (`Section 3`).** `finiteDimensional_eigenspace_of_isCompactOperator`: every
   nonzero eigenspace of a compact operator is finite-dimensional; isometry eigenvectors for
   distinct eigenvalues are orthogonal.
4. **Far-field instance (`Section 4`).** `farFieldOp3D_eq_kernelOp`,
   `isCompactOperator_farFieldOp3D`
   (every `k`, every `η`, no Born smallness), `S - 1` compact, Mathlib's Fredholm alternative
   (`IsCompactOperator.hasEigenvalue_iff_mem_spectrum`) for `F` (`μ ≠ 0`) and `S` (`lam ≠ 1`),
   finite multiplicities, the Hilbert–Schmidt bound `∑ |μ_i|² ≤ ∫∫ |A_∞|² ≤ M² σ(S²)²` for every
   orthonormal eigenfamily, and square-summability of the eigenvalues.
5. **Lossless phase shifts (`Section 5`).** For `Im η = 0` a.e.: orthogonal eigenvectors of `S` and
   `F`; every eigenvalue of `S` is `e^{2iδ}`, `δ ∈ (-π/2, π/2]`; every eigenvalue of `F` is
   `μ = -(2π i / k)(e^{2iδ} - 1) = (4π / k) e^{iδ} sin δ`. The dispatch's normalisation
   `μ = (2π / k)(e^{2iδ} - 1)` is incompatible with `S = 1 + (i k / 2π) F` whenever `e^{2iδ} ≠ 1`
   (`dispatch_phaseShift_normalisation_ne`).

## Not proved here

The spectrum of `F` is not shown to be infinite, `0 ∈ spectrum` is not proved, and no
completeness of the eigenvectors (spectral theorem for compact normal operators) is claimed.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND

open scoped ComplexConjugate ENNReal NNReal Topology
open MeasureTheory Filter Set
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND
open MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND
open MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND
open MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND
open MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND
open MathlibExt.Analysis.Scattering.ScatteringMatrixUnitarity3DND

noncomputable section

section KernelOperator

variable {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  (μ : Measure Ω) [IsFiniteMeasure μ]

omit [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω] in
/-- Cauchy–Schwarz `L¹ ≤ √(μ univ) · L²` on a finite measure space. -/
theorem integral_norm_le_sqrt_mul_norm (g : Lp ℂ 2 μ) :
    ∫ θ, ‖g θ‖ ∂μ ≤ Real.sqrt (μ.real Set.univ) * ‖g‖ := by
  have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (aemeasurable_const (b := (1 : ℝ≥0∞))) (Lp.aestronglyMeasurable g).eNorm
  have hfin : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
  have hconst : (∫⁻ _ : Ω, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt (μ.real Set.univ)) := by
    simp only [ENNReal.one_rpow, lintegral_const, one_mul, Measure.real_def, Real.sqrt_eq_rpow,
      one_div]
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹),
      ENNReal.ofReal_toReal hfin]
  have hLp2 : (∫⁻ θ, ‖g θ‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = ENNReal.ofReal ‖g‖ := by
    have h1 : (∫⁻ θ, ‖g θ‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = eLpNorm (g : Ω → ℂ) 2 μ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable g)]; simp
    rw [h1, Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp g).eLpNorm_ne_top]
  have hle : ∫⁻ θ, ‖g θ‖ₑ ∂μ ≤ ENNReal.ofReal (Real.sqrt (μ.real Set.univ) * ‖g‖) := by
    calc ∫⁻ θ, ‖g θ‖ₑ ∂μ
        = ∫⁻ θ, 1 * ‖g θ‖ₑ ∂μ := by simp
      _ ≤ (∫⁻ _ : Ω, (1 : ℝ≥0∞) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
            (∫⁻ θ, ‖g θ‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := hHolder
      _ = ENNReal.ofReal (Real.sqrt (μ.real Set.univ)) * ENNReal.ofReal ‖g‖ := by
          rw [hconst, hLp2]
      _ = ENNReal.ofReal (Real.sqrt (μ.real Set.univ) * ‖g‖) :=
          (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)
    (Lp.aestronglyMeasurable g).norm]
  simp_rw [ofReal_norm]
  calc (∫⁻ θ, ‖g θ‖ₑ ∂μ).toReal
      ≤ (ENNReal.ofReal (Real.sqrt (μ.real Set.univ) * ‖g‖)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = Real.sqrt (μ.real Set.univ) * ‖g‖ := ENNReal.toReal_ofReal (by positivity)

/-- Pointwise integral operator with a continuous kernel on the compact space `Ω × Ω`. -/
def kernelOpRaw (K : C(Ω × Ω, ℂ)) (g : Lp ℂ 2 μ) (ω : Ω) : ℂ :=
  ∫ θ, K (ω, θ) * g θ ∂μ

theorem integrable_kernel_mul (K : C(Ω × Ω, ℂ)) (g : Lp ℂ 2 μ) (ω : Ω) :
    Integrable (fun θ => K (ω, θ) * g θ) μ := by
  have hg1 : Integrable (g : Ω → ℂ) μ := (Lp.memLp g).integrable (by norm_num)
  have hK : Continuous (fun θ : Ω => K (ω, θ)) :=
    K.continuous.comp ((continuous_const (y := ω)).prodMk continuous_id)
  refine (hg1.norm.const_mul ‖K‖).mono'
    (hK.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
    (Eventually.of_forall fun θ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (K.norm_coe_le_norm _) (norm_nonneg _)

theorem continuous_kernelOpRaw (K : C(Ω × Ω, ℂ)) (g : Lp ℂ 2 μ) :
    Continuous (kernelOpRaw μ K g) := by
  have hg1 : Integrable (g : Ω → ℂ) μ := (Lp.memLp g).integrable (by norm_num)
  refine MeasureTheory.continuous_of_dominated
    (bound := fun θ : Ω => ‖K‖ * ‖g θ‖)
    (fun ω => (integrable_kernel_mul μ K g ω).aestronglyMeasurable)
    (fun ω => Eventually.of_forall fun θ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (K.norm_coe_le_norm _) (norm_nonneg _))
    (hg1.norm.const_mul ‖K‖)
    (Eventually.of_forall fun θ =>
      (K.continuous.comp (continuous_id.prodMk (continuous_const (y := θ)))).mul
        continuous_const)

theorem norm_kernelOpRaw_le (K : C(Ω × Ω, ℂ)) (g : Lp ℂ 2 μ) (ω : Ω) :
    ‖kernelOpRaw μ K g ω‖ ≤ ‖K‖ * Real.sqrt (μ.real Set.univ) * ‖g‖ := by
  have hg1 : Integrable (g : Ω → ℂ) μ := (Lp.memLp g).integrable (by norm_num)
  calc ‖kernelOpRaw μ K g ω‖
      ≤ ∫ θ, ‖K (ω, θ) * g θ‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ θ, ‖K‖ * ‖g θ‖ ∂μ :=
        integral_mono (integrable_kernel_mul μ K g ω).norm (hg1.norm.const_mul _) fun θ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (K.norm_coe_le_norm _) (norm_nonneg _)
    _ = ‖K‖ * ∫ θ, ‖g θ‖ ∂μ := integral_const_mul _ _
    _ ≤ ‖K‖ * (Real.sqrt (μ.real Set.univ) * ‖g‖) :=
        mul_le_mul_of_nonneg_left (integral_norm_le_sqrt_mul_norm μ g) (norm_nonneg _)
    _ = ‖K‖ * Real.sqrt (μ.real Set.univ) * ‖g‖ := by ring

theorem memLp_kernelOpRaw (K : C(Ω × Ω, ℂ)) (g : Lp ℂ 2 μ) :
    MemLp (kernelOpRaw μ K g) 2 μ :=
  MemLp.of_bound (continuous_kernelOpRaw μ K g).aestronglyMeasurable _
    (Eventually.of_forall fun ω => norm_kernelOpRaw_le μ K g ω)

theorem norm_toLp_kernelOpRaw_le (K : C(Ω × Ω, ℂ)) (g : Lp ℂ 2 μ) :
    ‖(memLp_kernelOpRaw μ K g).toLp _‖ ≤ ‖K‖ * μ.real Set.univ * ‖g‖ := by
  have h2 : eLpNorm (kernelOpRaw μ K g) 2 μ ≤
      μ Set.univ ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (‖K‖ * Real.sqrt (μ.real Set.univ) * ‖g‖) := by
    have hraw := eLpNorm_le_of_ae_bound (p := 2) (μ := μ)
      (continuous_kernelOpRaw μ K g).aestronglyMeasurable
      (Eventually.of_forall fun ω => norm_kernelOpRaw_le μ K g ω)
    simpa only [ENNReal.toReal_ofNat, one_div] using hraw
  have hvol_sqrt : (μ Set.univ ^ (1 / 2 : ℝ)).toReal = Real.sqrt (μ.real Set.univ) := by
    rw [Measure.real_def, Real.sqrt_eq_rpow, ← ENNReal.toReal_rpow, one_div]
  rw [Lp.norm_toLp]
  calc (eLpNorm (kernelOpRaw μ K g) 2 μ).toReal
      ≤ (μ Set.univ ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (‖K‖ * Real.sqrt (μ.real Set.univ) * ‖g‖)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _))
          ENNReal.ofReal_ne_top) h2
    _ = Real.sqrt (μ.real Set.univ) *
          (‖K‖ * Real.sqrt (μ.real Set.univ) * ‖g‖) := by
        rw [ENNReal.toReal_mul, hvol_sqrt, ENNReal.toReal_ofReal (by positivity)]
    _ = ‖K‖ * (Real.sqrt (μ.real Set.univ) * Real.sqrt (μ.real Set.univ)) * ‖g‖ := by ring
    _ = ‖K‖ * μ.real Set.univ * ‖g‖ := by
        rw [Real.mul_self_sqrt (by rw [Measure.real_def]; exact ENNReal.toReal_nonneg)]

/-- The bounded integral operator `(T_K g)(ω) = ∫ K(ω, θ) g(θ) dμ(θ)` on `L²(μ)`. -/
def kernelOp (K : C(Ω × Ω, ℂ)) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun g => (memLp_kernelOpRaw μ K g).toLp _
      map_add' := fun g₁ g₂ => by
        apply Lp.ext
        filter_upwards [(memLp_kernelOpRaw μ K (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_kernelOpRaw μ K g₁).toLp _) ((memLp_kernelOpRaw μ K g₂).toLp _),
          (memLp_kernelOpRaw μ K g₁).coeFn_toLp,
          (memLp_kernelOpRaw μ K g₂).coeFn_toLp] with ω h12 hadd h1 h2
        rw [h12, hadd, Pi.add_apply, h1, h2]
        unfold kernelOpRaw
        rw [← integral_add (integrable_kernel_mul μ K g₁ ω) (integrable_kernel_mul μ K g₂ ω)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add g₁ g₂] with θ hθ
        rw [hθ, Pi.add_apply, mul_add]
      map_smul' := fun c g => by
        apply Lp.ext
        filter_upwards [(memLp_kernelOpRaw μ K (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_kernelOpRaw μ K g).toLp _),
          (memLp_kernelOpRaw μ K g).coeFn_toLp] with ω hcg hsm hg
        rw [hcg, RingHom.id_apply, hsm, Pi.smul_apply, hg, smul_eq_mul]
        unfold kernelOpRaw
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c g] with θ hθ
        rw [hθ, Pi.smul_apply, smul_eq_mul]; ring }
    (‖K‖ * μ.real Set.univ)
    (fun g => norm_toLp_kernelOpRaw_le μ K g)

theorem kernelOp_coeFn (K : C(Ω × Ω, ℂ)) (g : Lp ℂ 2 μ) :
    (kernelOp μ K g : Ω → ℂ) =ᵐ[μ] kernelOpRaw μ K g :=
  (memLp_kernelOpRaw μ K g).coeFn_toLp

theorem norm_kernelOp_le (K : C(Ω × Ω, ℂ)) :
    ‖kernelOp μ K‖ ≤ ‖K‖ * μ.real Set.univ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg) _

theorem kernelOp_add (K₁ K₂ : C(Ω × Ω, ℂ)) :
    kernelOp μ (K₁ + K₂) = kernelOp μ K₁ + kernelOp μ K₂ := by
  ext1 g
  apply Lp.ext
  filter_upwards [kernelOp_coeFn μ (K₁ + K₂) g,
    Lp.coeFn_add (kernelOp μ K₁ g) (kernelOp μ K₂ g),
    kernelOp_coeFn μ K₁ g, kernelOp_coeFn μ K₂ g] with ω h12 hadd h1 h2
  rw [show (kernelOp μ K₁ + kernelOp μ K₂) g = kernelOp μ K₁ g + kernelOp μ K₂ g from rfl,
    h12, hadd, Pi.add_apply, h1, h2]
  unfold kernelOpRaw
  rw [← integral_add (integrable_kernel_mul μ K₁ g ω) (integrable_kernel_mul μ K₂ g ω)]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only [ContinuousMap.add_apply, add_mul]

theorem kernelOp_smul (c : ℂ) (K : C(Ω × Ω, ℂ)) :
    kernelOp μ (c • K) = c • kernelOp μ K := by
  ext1 g
  apply Lp.ext
  filter_upwards [kernelOp_coeFn μ (c • K) g,
    Lp.coeFn_smul c (kernelOp μ K g), kernelOp_coeFn μ K g] with ω h1 hsm h2
  rw [show (c • kernelOp μ K) g = c • kernelOp μ K g from rfl, h1, hsm, Pi.smul_apply, h2,
    smul_eq_mul]
  unfold kernelOpRaw
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only [ContinuousMap.smul_apply, smul_eq_mul]; ring

/-- The kernel-to-operator map `K ↦ T_K` as a bounded linear map
`C(Ω × Ω, ℂ) →L[ℂ] (L²(μ) →L[ℂ] L²(μ))`, of norm at most `μ univ`. -/
def kernelOpCLM : C(Ω × Ω, ℂ) →L[ℂ] (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
  LinearMap.mkContinuous
    { toFun := kernelOp μ
      map_add' := kernelOp_add μ
      map_smul' := kernelOp_smul μ }
    (μ.real Set.univ)
    (fun K => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [mul_comm]; exact norm_kernelOp_le μ K)

theorem kernelOpCLM_apply (K : C(Ω × Ω, ℂ)) : kernelOpCLM μ K = kernelOp μ K := rfl

/-- Elementary tensor kernel `(f ⊗ h)(ω, θ) = f ω * h θ`. -/
def tensorKernel (f h : C(Ω, ℂ)) : C(Ω × Ω, ℂ) :=
  f.comp ContinuousMap.fst * h.comp ContinuousMap.snd

omit [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
theorem tensorKernel_apply (f h : C(Ω, ℂ)) (p : Ω × Ω) :
    tensorKernel f h p = f p.1 * h p.2 := rfl

omit [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
theorem tensorKernel_mul (f h f' h' : C(Ω, ℂ)) :
    tensorKernel f h * tensorKernel f' h' = tensorKernel (f * f') (h * h') := by
  ext p; simp only [ContinuousMap.mul_apply, tensorKernel_apply]; ring

omit [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
theorem star_tensorKernel (f h : C(Ω, ℂ)) :
    star (tensorKernel f h) = tensorKernel (star f) (star h) := by
  ext p; simp only [ContinuousMap.star_apply, tensorKernel_apply, star_mul']

theorem memLp_continuousMap (f : C(Ω, ℂ)) : MemLp f 2 μ :=
  MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun ω => f.norm_coe_le_norm ω)

/-- A tensor kernel gives a rank-one operator `g ↦ (∫ h g) • f`. -/
theorem kernelOp_tensorKernel_apply (f h : C(Ω, ℂ)) (g : Lp ℂ 2 μ) :
    kernelOp μ (tensorKernel f h) g =
      (∫ θ, h θ * g θ ∂μ) • (memLp_continuousMap μ f).toLp f := by
  apply Lp.ext
  filter_upwards [kernelOp_coeFn μ (tensorKernel f h) g,
    Lp.coeFn_smul (∫ θ, h θ * g θ ∂μ) ((memLp_continuousMap μ f).toLp f),
    (memLp_continuousMap μ f).coeFn_toLp] with ω h1 hsm hf
  rw [h1, hsm, Pi.smul_apply, hf, smul_eq_mul]
  unfold kernelOpRaw
  simp only [tensorKernel_apply]
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only; ring

theorem isCompactOperator_kernelOp_tensorKernel (f h : C(Ω, ℂ)) :
    IsCompactOperator (kernelOp μ (tensorKernel f h)) := by
  rw [isCompactOperator_iff_exists_mem_nhds_image_subset_compact]
  set v := (memLp_continuousMap μ f).toLp f
  set C : ℝ := ‖h‖ * Real.sqrt (μ.real Set.univ)
  refine ⟨Metric.ball 0 1, Metric.ball_mem_nhds 0 one_pos,
    (fun c : ℂ => c • v) '' Metric.closedBall 0 C,
    (isCompact_closedBall 0 C).image (continuous_id.smul continuous_const), ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨∫ θ, h θ * g θ ∂μ, ?_, (kernelOp_tensorKernel_apply μ f h g).symm⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hg1 : Integrable (g : Ω → ℂ) μ := (Lp.memLp g).integrable (by norm_num)
  have hgn : ‖g‖ ≤ 1 := by
    rw [Metric.mem_ball, dist_zero_right] at hg; exact hg.le
  calc ‖∫ θ, h θ * g θ ∂μ‖
      ≤ ∫ θ, ‖h θ * g θ‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ θ, ‖h‖ * ‖g θ‖ ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (hg1.norm.const_mul _) (Eventually.of_forall fun θ => ?_)
        simp only [norm_mul]
        exact mul_le_mul_of_nonneg_right (h.norm_coe_le_norm θ) (norm_nonneg _)
    _ = ‖h‖ * ∫ θ, ‖g θ‖ ∂μ := integral_const_mul _ _
    _ ≤ ‖h‖ * (Real.sqrt (μ.real Set.univ) * ‖g‖) :=
        mul_le_mul_of_nonneg_left (integral_norm_le_sqrt_mul_norm μ g) (norm_nonneg _)
    _ ≤ ‖h‖ * (Real.sqrt (μ.real Set.univ) * 1) := by gcongr
    _ = C := by ring

/-- The linear span of the elementary tensor kernels. -/
def tensorSpan : Submodule ℂ C(Ω × Ω, ℂ) :=
  Submodule.span ℂ (Set.range fun p : C(Ω, ℂ) × C(Ω, ℂ) => tensorKernel p.1 p.2)

omit [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
theorem tensorKernel_mem_tensorSpan (f h : C(Ω, ℂ)) :
    tensorKernel f h ∈ (tensorSpan : Submodule ℂ C(Ω × Ω, ℂ)) :=
  Submodule.subset_span ⟨(f, h), rfl⟩

omit [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
theorem tensorKernel_mul_mem_tensorSpan (f h : C(Ω, ℂ)) {y : C(Ω × Ω, ℂ)}
    (hy : y ∈ (tensorSpan : Submodule ℂ C(Ω × Ω, ℂ))) :
    tensorKernel f h * y ∈ (tensorSpan : Submodule ℂ C(Ω × Ω, ℂ)) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨f', h'⟩, rfl⟩ := hx
    rw [tensorKernel_mul]; exact tensorKernel_mem_tensorSpan _ _
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

omit [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
theorem mul_mem_tensorSpan {x y : C(Ω × Ω, ℂ)}
    (hx : x ∈ (tensorSpan : Submodule ℂ C(Ω × Ω, ℂ)))
    (hy : y ∈ (tensorSpan : Submodule ℂ C(Ω × Ω, ℂ))) :
    x * y ∈ (tensorSpan : Submodule ℂ C(Ω × Ω, ℂ)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨f', h'⟩, rfl⟩ := hx
    exact tensorKernel_mul_mem_tensorSpan f' h' hy
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

omit [MeasurableSpace Ω] [BorelSpace Ω] in
theorem star_mem_tensorSpan {x : C(Ω × Ω, ℂ)}
    (hx : x ∈ (tensorSpan : Submodule ℂ C(Ω × Ω, ℂ))) :
    star x ∈ (tensorSpan : Submodule ℂ C(Ω × Ω, ℂ)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨f', h'⟩, rfl⟩ := hx
    rw [star_tensorKernel]; exact tensorKernel_mem_tensorSpan _ _
  | zero => rw [star_zero]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [star_add]; exact Submodule.add_mem _ hx hz
  | smul c x _ hx => rw [star_smul]; exact Submodule.smul_mem _ _ hx

/-- The star subalgebra of `C(Ω × Ω, ℂ)` of finite sums of elementary tensors. -/
def tensorStarSubalgebra : StarSubalgebra ℂ C(Ω × Ω, ℂ) where
  carrier := (tensorSpan : Submodule ℂ C(Ω × Ω, ℂ))
  mul_mem' := mul_mem_tensorSpan
  add_mem' := Submodule.add_mem _
  algebraMap_mem' r := by
    have h1 : (1 : C(Ω × Ω, ℂ)) = tensorKernel 1 1 := by ext p; simp [tensorKernel_apply]
    rw [Algebra.algebraMap_eq_smul_one, h1]
    exact Submodule.smul_mem _ r (tensorKernel_mem_tensorSpan 1 1)
  star_mem' := star_mem_tensorSpan

/-- `ω ↦ dist ω p` as a complex-valued continuous function. -/
def distFun (p : Ω) : C(Ω, ℂ) :=
  ⟨fun ω => ((dist ω p : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (continuous_id.dist continuous_const)⟩

omit [MeasurableSpace Ω] [BorelSpace Ω] in
theorem tensorStarSubalgebra_separatesPoints :
    (tensorStarSubalgebra : StarSubalgebra ℂ C(Ω × Ω, ℂ)).SeparatesPoints := by
  intro p q hpq
  by_cases h1 : p.1 = q.1
  · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
    refine ⟨_, ⟨tensorKernel 1 (distFun q.2), tensorKernel_mem_tensorSpan _ _, rfl⟩, ?_⟩
    simp only [tensorKernel_apply, ContinuousMap.one_apply, one_mul, distFun,
      ContinuousMap.coe_mk, dist_self, Complex.ofReal_zero, ne_eq, Complex.ofReal_eq_zero]
    exact dist_ne_zero.mpr h2
  · refine ⟨_, ⟨tensorKernel (distFun q.1) 1, tensorKernel_mem_tensorSpan _ _, rfl⟩, ?_⟩
    simp only [tensorKernel_apply, ContinuousMap.one_apply, mul_one, distFun,
      ContinuousMap.coe_mk, dist_self, Complex.ofReal_zero, ne_eq, Complex.ofReal_eq_zero]
    exact dist_ne_zero.mpr h1

/-- **Compactness of continuous-kernel integral operators** on `L²(μ)`, `Ω` compact metric,
`μ` finite: Stone–Weierstrass approximation of `K` by finite sums of elementary tensors (rank-one
operators) in sup norm, `‖T_K‖ ≤ ‖K‖_∞ μ(Ω)`, and closedness of the compact operators. -/
theorem isCompactOperator_kernelOp (K : C(Ω × Ω, ℂ)) : IsCompactOperator (kernelOp μ K) := by
  set P : Set C(Ω × Ω, ℂ) := {K | IsCompactOperator (kernelOp μ K)}
  have hP : IsClosed P :=
    isClosed_setOfPred_isCompactOperator.preimage (kernelOpCLM μ).continuous
  have hsub : ((tensorStarSubalgebra : StarSubalgebra ℂ C(Ω × Ω, ℂ)) : Set C(Ω × Ω, ℂ)) ⊆ P := by
    intro x hx
    change x ∈ (tensorSpan : Submodule ℂ C(Ω × Ω, ℂ)) at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨f', h'⟩, rfl⟩ := hx
      exact isCompactOperator_kernelOp_tensorKernel μ f' h'
    | zero =>
      change IsCompactOperator (kernelOp μ 0)
      rw [← kernelOpCLM_apply, map_zero]; exact isCompactOperator_zero
    | add x z _ _ hx hz =>
      change IsCompactOperator (kernelOp μ (x + z))
      rw [kernelOp_add]; exact hx.add hz
    | smul c x _ hx =>
      change IsCompactOperator (kernelOp μ (c • x))
      rw [kernelOp_smul]; exact hx.smul c
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    _ (tensorStarSubalgebra_separatesPoints (Ω := Ω))
  have hK : K ∈ (tensorStarSubalgebra : StarSubalgebra ℂ C(Ω × Ω, ℂ)).topologicalClosure := by
    rw [htop]; exact StarSubalgebra.mem_top
  exact closure_minimal hsub hP hK

end KernelOperator

section HilbertSchmidt

variable {Ω : Type*} [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  (μ : Measure Ω) [IsFiniteMeasure μ]

omit [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure μ] in
/-- `‖f‖²_{L²} = ∫ ‖f‖²`. -/
theorem norm_sq_Lp_eq_integral (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ a, ‖f a‖ ^ 2 ∂μ := by
  have h1 : ‖f‖ ^ 2 = RCLike.re (inner ℂ f f) := (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm
  rw [h1, MeasureTheory.L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (f a)

/-- The row `θ ↦ conj K(ω, θ)` of a continuous kernel as an element of `L²(μ)`. -/
def kernelRow (K : C(Ω × Ω, ℂ)) (ω : Ω) : Lp ℂ 2 μ :=
  (memLp_continuousMap μ (star (K.comp ⟨fun θ => (ω, θ),
    (continuous_const (y := ω)).prodMk continuous_id⟩))).toLp _

theorem kernelOpRaw_eq_inner (K : C(Ω × Ω, ℂ)) (g : Lp ℂ 2 μ) (ω : Ω) :
    kernelOpRaw μ K g ω = inner ℂ (kernelRow μ K ω) g := by
  rw [MeasureTheory.L2.inner_def]
  unfold kernelOpRaw kernelRow
  refine integral_congr_ae ?_
  filter_upwards [(memLp_continuousMap μ (star (K.comp ⟨fun θ => (ω, θ),
    (continuous_const (y := ω)).prodMk continuous_id⟩))).coeFn_toLp] with θ hθ
  rw [hθ, RCLike.inner_apply]
  simp [mul_comm]

theorem norm_sq_kernelRow (K : C(Ω × Ω, ℂ)) (ω : Ω) :
    ‖kernelRow μ K ω‖ ^ 2 = ∫ θ, ‖K (ω, θ)‖ ^ 2 ∂μ := by
  rw [norm_sq_Lp_eq_integral]
  unfold kernelRow
  refine integral_congr_ae ?_
  filter_upwards [(memLp_continuousMap μ (star (K.comp ⟨fun θ => (ω, θ),
    (continuous_const (y := ω)).prodMk continuous_id⟩))).coeFn_toLp] with θ hθ
  rw [hθ]
  simp

/-- The squared Hilbert–Schmidt norm `∫∫ |K(ω, θ)|² dμ(θ) dμ(ω)` of a continuous kernel. -/
def hsNormSq (K : C(Ω × Ω, ℂ)) : ℝ := ∫ ω, ∫ θ, ‖K (ω, θ)‖ ^ 2 ∂μ ∂μ

theorem continuous_rowNormSq (K : C(Ω × Ω, ℂ)) :
    Continuous (fun ω => ∫ θ, ‖K (ω, θ)‖ ^ 2 ∂μ) := by
  refine MeasureTheory.continuous_of_dominated (bound := fun _ => ‖K‖ ^ 2)
    (fun ω => ((K.continuous.comp ((continuous_const (y := ω)).prodMk continuous_id)).norm.pow
      2).aestronglyMeasurable)
    (fun ω => Eventually.of_forall fun θ => ?_) (integrable_const _)
    (Eventually.of_forall fun θ =>
      ((K.continuous.comp (continuous_id.prodMk (continuous_const (y := θ)))).norm.pow 2))
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (K.norm_coe_le_norm _) 2

omit [BorelSpace Ω] in
theorem hsNormSq_le (K : C(Ω × Ω, ℂ)) : hsNormSq μ K ≤ ‖K‖ ^ 2 * μ.real Set.univ ^ 2 := by
  unfold hsNormSq
  have hrow : ∀ ω, ∫ θ, ‖K (ω, θ)‖ ^ 2 ∂μ ≤ ‖K‖ ^ 2 * μ.real Set.univ := by
    intro ω
    calc ∫ θ, ‖K (ω, θ)‖ ^ 2 ∂μ ≤ ∫ _θ, ‖K‖ ^ 2 ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
            (integrable_const _) (Eventually.of_forall fun θ =>
              pow_le_pow_left₀ (norm_nonneg _) (K.norm_coe_le_norm _) 2)
      _ = ‖K‖ ^ 2 * μ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
  calc ∫ ω, ∫ θ, ‖K (ω, θ)‖ ^ 2 ∂μ ∂μ ≤ ∫ _ω, ‖K‖ ^ 2 * μ.real Set.univ ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => integral_nonneg fun _ => by
          positivity) (integrable_const _) (Eventually.of_forall hrow)
    _ = ‖K‖ ^ 2 * μ.real Set.univ ^ 2 := by rw [integral_const, smul_eq_mul]; ring

/-- **Hilbert–Schmidt (Bessel) bound:** for every orthonormal family `e` and finite `s`,
`∑_{i ∈ s} ‖T_K e_i‖² ≤ ∫∫ |K|²`. -/
theorem sum_norm_sq_kernelOp_le {ι : Type*} {e : ι → Lp ℂ 2 μ} (he : Orthonormal ℂ e)
    (K : C(Ω × Ω, ℂ)) (s : Finset ι) :
    ∑ i ∈ s, ‖kernelOp μ K (e i)‖ ^ 2 ≤ hsNormSq μ K := by
  have hterm : ∀ i, ‖kernelOp μ K (e i)‖ ^ 2 = ∫ ω, ‖kernelOpRaw μ K (e i) ω‖ ^ 2 ∂μ := by
    intro i
    rw [norm_sq_Lp_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [kernelOp_coeFn μ K (e i)] with ω hω
    rw [hω]
  have hint : ∀ i, Integrable (fun ω => ‖kernelOpRaw μ K (e i) ω‖ ^ 2) μ := fun i =>
    ((continuous_kernelOpRaw μ K (e i)).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [hterm]
  rw [← integral_finsetSum s fun i _ => hint i]
  unfold hsNormSq
  refine integral_mono_of_nonneg
    (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => by positivity)
    ((continuous_rowNormSq μ K).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (Eventually.of_forall fun ω => ?_)
  simp only
  rw [← norm_sq_kernelRow]
  calc ∑ i ∈ s, ‖kernelOpRaw μ K (e i) ω‖ ^ 2
      = ∑ i ∈ s, ‖inner ℂ (e i) (kernelRow μ K ω)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [kernelOpRaw_eq_inner, norm_inner_symm]
    _ ≤ ‖kernelRow μ K ω‖ ^ 2 := he.sum_inner_products_le _

end HilbertSchmidt

section Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Finite multiplicity:** every nonzero eigenspace of a compact operator is
finite-dimensional. -/
theorem finiteDimensional_eigenspace_of_isCompactOperator {T : E →L[ℂ] E}
    (hT : IsCompactOperator T) {μ : ℂ} (hμ : μ ≠ 0) :
    FiniteDimensional ℂ (Module.End.eigenspace (T : Module.End ℂ E) μ) := by
  set V := Module.End.eigenspace (T : Module.End ℂ E) μ
  have hV : ∀ v ∈ V, (T : E →ₗ[ℂ] E) v ∈ V := by
    intro v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    change T (T v) = μ • T v
    change T v = μ • v at hv
    rw [hv, map_smul, hv]
  have hclosed : IsClosed (V : Set E) := by
    have : (V : Set E) = {v | T v = μ • v} := by
      ext v; exact Module.End.mem_eigenspace_iff
    rw [this]
    exact isClosed_eq T.continuous (continuous_const_smul μ)
  have hc := (hT : IsCompactOperator ((T : E →ₗ[ℂ] E) : E → E)).restrict hV hclosed
  have hid : (μ⁻¹ • ⇑((T : E →ₗ[ℂ] E).restrict hV)) = (id : V → V) := by
    funext v
    apply Subtype.ext
    have hv := Module.End.mem_eigenspace_iff.mp v.2
    simp only [Pi.smul_apply, LinearMap.coe_restrict_apply, id_eq, Submodule.coe_smul]
    change μ⁻¹ • T v = v
    rw [show T v = μ • (v : E) from hv, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  have := hc.smul μ⁻¹
  rw [hid] at this
  exact FiniteDimensional.of_isCompactOperator_id this

/-- On an inner-product space, eigenvectors of an isometry (`⟪u x, u y⟫ = ⟪x, y⟫`) for
distinct eigenvalues are orthogonal. -/
theorem inner_eq_zero_of_isometry_eigen {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {u : F → F} (hu : ∀ x y, inner ℂ (u x) (u y) = inner ℂ x y)
    {a b : ℂ} {g h : F} (hg : u g = a • g) (hh : u h = b • h) (hab : a ≠ b) :
    inner ℂ g h = 0 := by
  by_cases hg0 : g = 0
  · rw [hg0, inner_zero_left]
  have hgg : inner ℂ g g ≠ 0 := inner_self_ne_zero.mpr hg0
  have haa : conj a * a = 1 := by
    have := hu g g
    rw [hg, inner_smul_left, inner_smul_right, ← mul_assoc] at this
    exact mul_right_cancel₀ hgg (this.trans (one_mul _).symm)
  have hab' := hu g h
  rw [hg, hh, inner_smul_left, inner_smul_right, ← mul_assoc] at hab'
  by_contra hne
  have h1 : conj a * b = 1 := mul_right_cancel₀ hne (hab'.trans (one_mul _).symm)
  apply hab
  have : a * (conj a * b) = a * (conj a * a) := by rw [h1, haa]
  have ha0 : a ≠ 0 := by rintro rfl; simp at haa
  have hca : conj a ≠ 0 := by simpa using ha0
  have := mul_left_cancel₀ ha0 this
  exact (mul_left_cancel₀ hca this).symm

end Spectral


/-!
## Section 4: The Step 50 Far-Field Operator Is a Continuous-Kernel Integral Operator
-/

section FarFieldInstance

theorem continuous_comp_S2 {K : R3 → R3 → ℂ}
    (hK : Continuous (fun p : R3 × R3 => K p.1 p.2)) :
    Continuous (fun p : S2 × S2 => K (p.1 : R3) (p.2 : R3)) :=
  hK.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))

/-- Step 50's far-field kernel `A_∞(ω; θ)` restricted to `S² × S²`, as a continuous function. -/
def farFieldKernelS2 (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) : C(S2 × S2, ℂ) :=
  ⟨fun p => farFieldKernel3D k hX hR hXsub η (p.1 : R3) (p.2 : R3),
    continuous_comp_S2 (continuous_farFieldKernel3D k hX hR hXsub η)⟩

/-- Step 50's `farFieldOp3D` is the integral operator of the continuous kernel
`farFieldKernelS2` on `L²(S², σ)`. -/
theorem farFieldOp3D_eq_kernelOp (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) :
    farFieldOp3D k hX hR hXsub η = kernelOp σS2 (farFieldKernelS2 k hX hR hXsub η) := by
  ext1 g
  apply Lp.ext
  filter_upwards [farFieldOp3D_apply_coeFn k hX hR hXsub η g,
    kernelOp_coeFn σS2 (farFieldKernelS2 k hX hR hXsub η) g] with ω h1 h2
  rw [h1, h2]
  rfl

/-- **COMPACTNESS OF THE NONLINEAR 3D FAR-FIELD OPERATOR** (every `k`, every non-resonant or
resonant contrast `η`; no Born smallness): `farFieldOp3D` is a compact operator on `L²(S²)`. -/
theorem isCompactOperator_farFieldOp3D (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) :
    IsCompactOperator (farFieldOp3D k hX hR hXsub η) := by
  rw [farFieldOp3D_eq_kernelOp]
  exact isCompactOperator_kernelOp σS2 _

/-- `S - 1 = (i k / 2π) F` is compact. -/
theorem isCompactOperator_scatteringMatrix3D_sub_one (k : ℝ) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) :
    IsCompactOperator (scatteringMatrix3D k hX hR hXsub η - 1 : L2S2 →L[ℂ] L2S2) := by
  have h : (scatteringMatrix3D k hX hR hXsub η - 1 : L2S2 →L[ℂ] L2S2) =
      (Complex.I * ((k / (2 * Real.pi) : ℝ) : ℂ)) • farFieldOp3D k hX hR hXsub η := by
    unfold scatteringMatrix3D; abel
  rw [h]
  exact (isCompactOperator_farFieldOp3D k hX hR hXsub η).smul
    (Complex.I * ((k / (2 * Real.pi) : ℝ) : ℂ))

/-- **Fredholm alternative for `F`:** every nonzero spectral value is an eigenvalue. -/
theorem farFieldOp3D_hasEigenvalue_iff_mem_spectrum (k : ℝ) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) {μ : ℂ} (hμ : μ ≠ 0) :
    Module.End.HasEigenvalue (farFieldOp3D k hX hR hXsub η : Module.End ℂ L2S2) μ ↔
      μ ∈ spectrum ℂ (farFieldOp3D k hX hR hXsub η) :=
  (isCompactOperator_farFieldOp3D k hX hR hXsub η).hasEigenvalue_iff_mem_spectrum hμ

/-- **Finite multiplicity for `F`:** every nonzero eigenspace of `F` is finite-dimensional. -/
theorem finiteDimensional_eigenspace_farFieldOp3D (k : ℝ) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) {μ : ℂ} (hμ : μ ≠ 0) :
    FiniteDimensional ℂ
      (Module.End.eigenspace (farFieldOp3D k hX hR hXsub η : Module.End ℂ L2S2) μ) :=
  finiteDimensional_eigenspace_of_isCompactOperator
    (isCompactOperator_farFieldOp3D k hX hR hXsub η) hμ

/-- The eigenspace of `S` at `lam` is the eigenspace of `S - 1` at `lam - 1`. -/
theorem eigenspace_scatteringMatrix3D_eq (k : ℝ) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (lam : ℂ) :
    Module.End.eigenspace (scatteringMatrix3D k hX hR hXsub η : Module.End ℂ L2S2) lam =
      Module.End.eigenspace
        ((scatteringMatrix3D k hX hR hXsub η - 1 : L2S2 →L[ℂ] L2S2) : Module.End ℂ L2S2)
        (lam - 1) := by
  ext v
  rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]
  change scatteringMatrix3D k hX hR hXsub η v = lam • v ↔
    scatteringMatrix3D k hX hR hXsub η v - v = (lam - 1) • v
  rw [sub_smul, one_smul, sub_left_inj]

/-- **Fredholm alternative for `S`:** every spectral value `lam ≠ 1` of `S` is an eigenvalue. -/
theorem scatteringMatrix3D_hasEigenvalue_iff_mem_spectrum (k : ℝ) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) {lam : ℂ} (hlam : lam ≠ 1) :
    Module.End.HasEigenvalue (scatteringMatrix3D k hX hR hXsub η : Module.End ℂ L2S2) lam ↔
      lam ∈ spectrum ℂ (scatteringMatrix3D k hX hR hXsub η) := by
  set S := scatteringMatrix3D k hX hR hXsub η
  have hT := isCompactOperator_scatteringMatrix3D_sub_one k hX hR hXsub η
  have h1 : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  rw [Module.End.hasEigenvalue_iff, eigenspace_scatteringMatrix3D_eq,
    ← Module.End.hasEigenvalue_iff, hT.hasEigenvalue_iff_mem_spectrum h1,
    spectrum.mem_iff, spectrum.mem_iff]
  have : algebraMap ℂ (L2S2 →L[ℂ] L2S2) (lam - 1) - (S - 1) =
      algebraMap ℂ (L2S2 →L[ℂ] L2S2) lam - S := by
    rw [map_sub, map_one]; abel
  rw [this]

/-- **Finite multiplicity for `S`:** every eigenspace of `S` at `lam ≠ 1` is
finite-dimensional. -/
theorem finiteDimensional_eigenspace_scatteringMatrix3D (k : ℝ) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) {lam : ℂ} (hlam : lam ≠ 1) :
    FiniteDimensional ℂ
      (Module.End.eigenspace (scatteringMatrix3D k hX hR hXsub η : Module.End ℂ L2S2) lam) := by
  rw [eigenspace_scatteringMatrix3D_eq]
  exact finiteDimensional_eigenspace_of_isCompactOperator
    (isCompactOperator_scatteringMatrix3D_sub_one k hX hR hXsub η) (sub_ne_zero.mpr hlam)

/-- **Hilbert–Schmidt (Bessel) bound for `F`:** for every orthonormal family `e` in `L²(S²)` and
finite `s`, `∑_{i ∈ s} ‖F e_i‖² ≤ ∫_{S²} ∫_{S²} |A_∞(ω; θ)|² dσ(θ) dσ(ω)`. -/
theorem sum_norm_sq_farFieldOp3D_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) {ι : Type*} {e : ι → L2S2} (he : Orthonormal ℂ e) (s : Finset ι) :
    ∑ i ∈ s, ‖farFieldOp3D k hX hR hXsub η (e i)‖ ^ 2 ≤
      ∫ ω : S2, ∫ θ : S2, ‖farFieldKernel3D k hX hR hXsub η (ω : R3) (θ : R3)‖ ^ 2 ∂σS2 ∂σS2 := by
  rw [farFieldOp3D_eq_kernelOp]
  exact sum_norm_sq_kernelOp_le σS2 he _ s

/-- Explicit bound on the squared Hilbert–Schmidt norm of `F`:
`∫∫ |A_∞|² ≤ (farFieldKernelBound3D)² · σ(S²)²`. -/
theorem hsNormSq_farFieldKernel_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) :
    ∫ ω : S2, ∫ θ : S2, ‖farFieldKernel3D k hX hR hXsub η (ω : R3) (θ : R3)‖ ^ 2 ∂σS2 ∂σS2 ≤
      farFieldKernelBound3D k hX hR hXsub η ^ 2 * σS2.real Set.univ ^ 2 := by
  have hb := farFieldKernelBound3D_nonneg k hX hR hXsub η
  have hrow : ∀ ω : S2, ∫ θ : S2, ‖farFieldKernel3D k hX hR hXsub η (ω : R3) (θ : R3)‖ ^ 2 ∂σS2
      ≤ farFieldKernelBound3D k hX hR hXsub η ^ 2 * σS2.real Set.univ := by
    intro ω
    calc ∫ θ : S2, ‖farFieldKernel3D k hX hR hXsub η (ω : R3) (θ : R3)‖ ^ 2 ∂σS2
        ≤ ∫ _θ : S2, farFieldKernelBound3D k hX hR hXsub η ^ 2 ∂σS2 :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
            (integrable_const _) (Eventually.of_forall fun θ =>
              pow_le_pow_left₀ (norm_nonneg _) (norm_farFieldKernel3D_le k hX hR hXsub η _ _) 2)
      _ = farFieldKernelBound3D k hX hR hXsub η ^ 2 * σS2.real Set.univ := by
          rw [integral_const, smul_eq_mul, mul_comm]
  calc ∫ ω : S2, ∫ θ : S2, ‖farFieldKernel3D k hX hR hXsub η (ω : R3) (θ : R3)‖ ^ 2 ∂σS2 ∂σS2
      ≤ ∫ _ω : S2, farFieldKernelBound3D k hX hR hXsub η ^ 2 * σS2.real Set.univ ∂σS2 :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => integral_nonneg fun _ => by
          positivity) (integrable_const _) (Eventually.of_forall hrow)
    _ = farFieldKernelBound3D k hX hR hXsub η ^ 2 * σS2.real Set.univ ^ 2 := by
        rw [integral_const, smul_eq_mul]; ring

/-- **Hilbert–Schmidt eigenvalue bound:** for every orthonormal family of eigenvectors
`F e_i = μ_i e_i` and finite `s`, `∑_{i ∈ s} |μ_i|² ≤ ∫∫ |A_∞|²`. -/
theorem sum_norm_sq_eigenvalues_farFieldOp3D_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) {ι : Type*} {e : ι → L2S2} (he : Orthonormal ℂ e) {μ : ι → ℂ}
    (heig : ∀ i, farFieldOp3D k hX hR hXsub η (e i) = μ i • e i) (s : Finset ι) :
    ∑ i ∈ s, ‖μ i‖ ^ 2 ≤
      ∫ ω : S2, ∫ θ : S2, ‖farFieldKernel3D k hX hR hXsub η (ω : R3) (θ : R3)‖ ^ 2 ∂σS2 ∂σS2 := by
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_)
    (sum_norm_sq_farFieldOp3D_le k hX hR hXsub η he s)
  rw [heig, norm_smul, he.1 i, mul_one]

/-- **Square-summability of the eigenvalues of `F`** along any orthonormal eigenfamily, with
`∑' |μ_i|² ≤ ∫∫ |A_∞|² ≤ (farFieldKernelBound3D)² σ(S²)²`. -/
theorem summable_eigenvalues_farFieldOp3D (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) {ι : Type*} {e : ι → L2S2} (he : Orthonormal ℂ e) {μ : ι → ℂ}
    (heig : ∀ i, farFieldOp3D k hX hR hXsub η (e i) = μ i • e i) :
    Summable (fun i => ‖μ i‖ ^ 2) ∧
      ∑' i, ‖μ i‖ ^ 2 ≤
        ∫ ω : S2, ∫ θ : S2, ‖farFieldKernel3D k hX hR hXsub η (ω : R3) (θ : R3)‖ ^ 2
          ∂σS2 ∂σS2 ∧
      ∑' i, ‖μ i‖ ^ 2 ≤ farFieldKernelBound3D k hX hR hXsub η ^ 2 * σS2.real Set.univ ^ 2 := by
  have hs := sum_norm_sq_eigenvalues_farFieldOp3D_le k hX hR hXsub η he heig
  have hsum : Summable (fun i => ‖μ i‖ ^ 2) :=
    summable_of_sum_le (fun _ => by positivity) hs
  have htsum := hsum.tsum_le_of_sum_le hs
  exact ⟨hsum, htsum, htsum.trans (hsNormSq_farFieldKernel_le k hX hR hXsub η)⟩

end FarFieldInstance

/-!
## Section 5: Lossless Media: Orthogonal Eigenspaces & Phase Shifts
-/

section LosslessPhaseShifts

/-- **Orthogonality of eigenvectors of `S`** (lossless, `Im η = 0` a.e., no Born smallness):
eigenvectors of the unitary `S` for distinct eigenvalues are orthogonal. -/
theorem scatteringMatrix3D_inner_eq_zero_of_lossless {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX} (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η))
    (hreal : ∀ᵐ y ∂((volume : Measure R3).restrict X), ((η : L2R 3) y).im = 0)
    {a b : ℂ} {g h : L2S2} (hg : scatteringMatrix3D k hX hR hXsub η g = a • g)
    (hh : scatteringMatrix3D k hX hR hXsub η h = b • h) (hab : a ≠ b) :
    inner ℂ g h = 0 := by
  obtain ⟨_, _, hmem⟩ := scatteringMatrix3D_mem_unitary_of_lossless hk hX hR hXsub hunit hreal
  exact inner_eq_zero_of_isometry_eigen
    (fun x y => ContinuousLinearMap.inner_map_map_of_mem_unitary hmem x y) hg hh hab

/-- **Orthogonality of eigenvectors of `F`** (lossless): eigenvectors of the normal far-field
operator for distinct eigenvalues are orthogonal. -/
theorem farFieldOp3D_inner_eq_zero_of_lossless {k : ℝ} (hk : 0 < k) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX} (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η))
    (hreal : ∀ᵐ y ∂((volume : Measure R3).restrict X), ((η : L2R 3) y).im = 0)
    {μ ν : ℂ} {g h : L2S2} (hg : farFieldOp3D k hX hR hXsub η g = μ • g)
    (hh : farFieldOp3D k hX hR hXsub η h = ν • h) (hμν : μ ≠ ν) :
    inner ℂ g h = 0 := by
  set c : ℂ := Complex.I * ((k / (2 * Real.pi) : ℝ) : ℂ)
  have hc : c ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hk (by positivity)).ne')
  have hS : ∀ (lam : ℂ) (v : L2S2), farFieldOp3D k hX hR hXsub η v = lam • v →
      scatteringMatrix3D k hX hR hXsub η v = (1 + c * lam) • v := by
    intro lam v hv
    change v + c • farFieldOp3D k hX hR hXsub η v = (1 + c * lam) • v
    rw [hv, smul_smul, add_smul, one_smul]
  refine scatteringMatrix3D_inner_eq_zero_of_lossless hk hX hR hXsub hunit hreal
    (hS μ g hg) (hS ν h hh) fun heq => hμν ?_
  exact mul_left_cancel₀ hc (add_left_cancel heq)

/-- `e^{2iδ} - 1 = 2 i e^{iδ} sin δ`. -/
theorem exp_two_mul_I_sub_one (δ : ℝ) :
    Complex.exp (2 * (δ : ℂ) * Complex.I) - 1 =
      2 * Complex.I * Complex.exp ((δ : ℂ) * Complex.I) * (Real.sin δ : ℂ) := by
  have hz : Complex.exp ((δ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have h2 : Complex.exp (2 * (δ : ℂ) * Complex.I) = Complex.exp ((δ : ℂ) * Complex.I) ^ 2 := by
    rw [← Complex.exp_nat_mul]; push_cast; ring_nf
  have hneg : Complex.exp (-(δ : ℂ) * Complex.I) = (Complex.exp ((δ : ℂ) * Complex.I))⁻¹ := by
    rw [← Complex.exp_neg]; ring_nf
  rw [Complex.ofReal_sin, Complex.sin, hneg, h2]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Phase shifts of `S`** (lossless): every eigenvalue of `S` is `e^{2iδ}` with
`δ ∈ (-π/2, π/2]`. -/
theorem scatteringMatrix3D_eigenvalue_eq_exp_phaseShift_of_lossless {k : ℝ} (hk : 0 < k)
    {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX} (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η))
    (hreal : ∀ᵐ y ∂((volume : Measure R3).restrict X), ((η : L2R 3) y).im = 0)
    {lam : ℂ} {g : L2S2} (hg : g ≠ 0) (hS : scatteringMatrix3D k hX hR hXsub η g = lam • g) :
    ∃ δ ∈ Set.Ioc (-(Real.pi / 2)) (Real.pi / 2),
      lam = Complex.exp (2 * (δ : ℂ) * Complex.I) := by
  have hnorm : ‖lam‖ = 1 :=
    (scatteringMatrix3D_and_farFieldOp3D_eigenvalue_circle_of_lossless hk hX hR hXsub hunit
      hreal).1 lam g hg hS
  refine ⟨Complex.arg lam / 2, ⟨?_, ?_⟩, ?_⟩
  · linarith [Complex.neg_pi_lt_arg lam]
  · linarith [Complex.arg_le_pi lam]
  · have h := Complex.norm_mul_exp_arg_mul_I lam
    rw [hnorm, Complex.ofReal_one, one_mul] at h
    calc lam = Complex.exp (↑(Complex.arg lam) * Complex.I) := h.symm
      _ = _ := by congr 1; push_cast; ring

/-- **Phase shifts of `F`** (lossless): every eigenvalue `μ` of `F` comes with a phase shift
`δ ∈ (-π/2, π/2]` such that `S g = e^{2iδ} g` and
`μ = -(2π i / k)(e^{2iδ} - 1) = (4π / k) e^{iδ} sin δ`. -/
theorem farFieldOp3D_eigenvalue_phaseShift_of_lossless {k : ℝ} (hk : 0 < k)
    {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : SupportedL2 X hX} (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η))
    (hreal : ∀ᵐ y ∂((volume : Measure R3).restrict X), ((η : L2R 3) y).im = 0)
    {μ : ℂ} {g : L2S2} (hg : g ≠ 0) (hF : farFieldOp3D k hX hR hXsub η g = μ • g) :
    ∃ δ ∈ Set.Ioc (-(Real.pi / 2)) (Real.pi / 2),
      scatteringMatrix3D k hX hR hXsub η g = Complex.exp (2 * (δ : ℂ) * Complex.I) • g ∧
      μ = -(((2 * Real.pi / k : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (2 * (δ : ℂ) * Complex.I) - 1) ∧
      μ = ((4 * Real.pi / k : ℝ) : ℂ) * Complex.exp ((δ : ℂ) * Complex.I) * (Real.sin δ : ℂ) := by
  set c : ℂ := Complex.I * ((k / (2 * Real.pi) : ℝ) : ℂ)
  have hSg : scatteringMatrix3D k hX hR hXsub η g = (1 + c * μ) • g := by
    change g + c • farFieldOp3D k hX hR hXsub η g = (1 + c * μ) • g
    rw [hF, smul_smul, add_smul, one_smul]
  obtain ⟨δ, hδ, hlam⟩ :=
    scatteringMatrix3D_eigenvalue_eq_exp_phaseShift_of_lossless hk hX hR hXsub hunit hreal hg hSg
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hμ1 : μ = -(((2 * Real.pi / k : ℝ) : ℂ) * Complex.I) *
      (Complex.exp (2 * (δ : ℂ) * Complex.I) - 1) := by
    rw [← hlam]
    dsimp only [c]
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  refine ⟨δ, hδ, hlam ▸ hSg, hμ1, ?_⟩
  rw [hμ1, exp_two_mul_I_sub_one]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **The dispatch normalisation `μ = (2π/k)(e^{2iδ} - 1)` is incompatible with
`S = 1 + (i k / 2π) F`:** whenever `e^{2iδ} ≠ 1`, the value `μ' = (2π/k)(e^{2iδ} - 1)` gives
`1 + (i k / 2π) μ' ≠ e^{2iδ}`. The correct relation (proved above) carries the factor `-i`. -/
theorem dispatch_phaseShift_normalisation_ne {k : ℝ} (hk : 0 < k) {δ : ℝ}
    (hδ : Complex.exp (2 * (δ : ℂ) * Complex.I) ≠ 1) :
    1 + Complex.I * ((k / (2 * Real.pi) : ℝ) : ℂ) *
        (((2 * Real.pi / k : ℝ) : ℂ) * (Complex.exp (2 * (δ : ℂ) * Complex.I) - 1)) ≠
      Complex.exp (2 * (δ : ℂ) * Complex.I) := by
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsimp : 1 + Complex.I * ((k / (2 * Real.pi) : ℝ) : ℂ) *
      (((2 * Real.pi / k : ℝ) : ℂ) * (Complex.exp (2 * (δ : ℂ) * Complex.I) - 1)) =
      1 + Complex.I * (Complex.exp (2 * (δ : ℂ) * Complex.I) - 1) := by
    push_cast; field_simp
  rw [hsimp]
  intro h
  have h2 : (Complex.I - 1) * (Complex.exp (2 * (δ : ℂ) * Complex.I) - 1) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · have := congrArg Complex.re h3
    simp at this
  · exact hδ (sub_eq_zero.mp h3)

end LosslessPhaseShifts

end

end MathlibExt.Analysis.Scattering.FarFieldOperatorCompactnessAndSpectral3DND
