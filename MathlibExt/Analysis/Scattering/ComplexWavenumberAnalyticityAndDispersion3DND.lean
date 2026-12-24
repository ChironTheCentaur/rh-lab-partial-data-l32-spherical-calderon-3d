/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ScatteringMatrixUnitarity3DND

/-!
# Complex-Wavenumber Analyticity of the 3D Lippmann–Schwinger Operator (Track Z1)

For a contrast `η ∈ L²(X)` supported in `X ⊆ closedBall 0 R`, and a COMPLEX wavenumber `z`, let
`K_z` be the volume potential with kernel `G_z(x, y) = e^{i z |x - y|} / (4π |x - y|)`
(`= dampedGreen3D (-(I z)) (x - y)`), viewed as a bounded operator `L²(ℝ³) → L^∞(X)`, and let
`V_z η = z² K_z (1_X η ·)` be the Lippmann–Schwinger operator on `L^∞(X)`. This file proves:

* **Entire holomorphy** (`hasDerivAt_complexHelmholtzL2ToLInfOp`, `differentiable_lsOp`): the
  maps `z ↦ K_z` and `z ↦ V_z η` are complex-differentiable on ALL of `ℂ`, with derivative
  kernel `i |x - y| G_z` (the factor `|x - y|` cancels the `1/r` singularity). The proof goes
  through a generic weakly-singular kernel operator dominated by the Yukawa kernel and the
  Taylor bound `Complex.norm_exp_sub_one_sub_id_le`.
* **Open non-resonant set and holomorphic resolvent** (`isOpen_nonResonantSet`,
  `analyticOnNhd_lsResolvent`, `lsResolvent_lippmannSchwinger`):
  `Ω(η) = {z | IsUnit (1 - V_z η)}` is open and `z ↦ (1 - V_z η)⁻¹` is analytic on `Ω(η)`.
* **Non-resonance with NO Born smallness** (`firstQuadrant_subset_nonResonantSet_I_smul`,
  `rightSector_subset_nonResonantSet`, `imagAxis_subset_nonResonantSet`,
  `sector_subset_nonResonantSet`): for real `σ ≥ 0`, the open first quadrant lies in
  `Ω(i σ)`, and the whole 90° sector `{|Re z| ≤ Im z, Im z > 0}` lies in `Ω(σ)` (right half via
  Step 40 accretivity, imaginary axis via Step 39 Yukawa coercivity, left half via Schwarz
  reflection).
* **Holomorphic far field** (`analyticOnNhd_complexFarField`): the complex-wavenumber far-field
  amplitude `A_∞(z; ω, θ) = z²/(4π) ∫_X e^{-i z ⟨y, ω⟩} η(y) u_z(y) dy`, with
  `u_z = (1 - V_z η)⁻¹ e^{i z ⟨·, θ⟩}`, is analytic on `Ω(η)` and agrees with Step 50's
  nonlinear far-field kernel at every real `k` (`complexFarField_ofReal`).
* **Cauchy formula on bounded contours** (`complexFarField_cauchy`) for every closed disc in
  `Ω(η)`.
* **Identity-principle non-invisibility** (`complexFarField_eqOn_zero_of_frequently`,
  `complexFarField_eqOn_zero_of_real_band`): if `A_∞(·; ω, θ)` vanishes on a real frequency
  band inside a connected `D ⊆ Ω(η)`, it vanishes on all of `D`.
* **Complex reciprocity** (`complexFarField_reciprocity`):
  `A_∞(z; ω, θ) = A_∞(z; -θ, -ω)` on `Ω(η)`, for every complex `η`.
* **Schwarz reflection** (`complexFarField_neg_conj`): for real `η`,
  `-conj z ∈ Ω(η)` and `A_∞(-conj z; ω, θ) = conj (A_∞(z; ω, θ))`.

## Honest scope / NOT ATTACKED

* Real-line dispersion relations (Kramers–Kronig / Hilbert-transform form on `ℝ`) need decay of
  `A_∞` on large arcs in the upper half plane; that decay is NOT proved here and no
  real-line dispersion integral is stated. Only the bounded-contour Cauchy formula is proved.
* The operator is set on `L^∞(X)` (the setting of Steps 39/40/50), not on `L²(X)`.
* Resonance location for general complex `η` (outside the sector / quadrant results) and
  meromorphic continuation across `Ω(η)ᶜ` are not attacked.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND

open scoped RealInnerProductSpace ComplexConjugate ENNReal NNReal Topology

open MeasureTheory Filter Metric Set ContinuousLinearMap Asymptotics
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND
open MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D

noncomputable section

/-! ## Section 1: Weakly singular kernel operators `L²(ℝ³) → L^∞(X)` -/

section KernelOperator

/-- `∫_X ‖G¹_Yuk(x - y) f(y)‖ dy ≤ √(R / 2π) ‖f‖` for `x ∈ X ⊆ B(0, R)`. -/
theorem integral_norm_yukawa_mul_L2_le {α R : ℝ} (hα : 0 < α) (hR : 0 < R)
    {X : Set R3} (hX : MeasurableSet X) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (f : L2R 3) {x : R3} (hx : x ∈ X) :
    ∫ y in X, ‖yukawaGreen3D α (x - y) * f y‖ ≤ Real.sqrt (R / (2 * Real.pi)) * ‖f‖ := by
  have hmeas_g : AEStronglyMeasurable
      (fun y : R3 => ((‖(f : R3 → ℂ) y‖ : ℝ) : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f).norm
  have heq_norm : eLpNorm (fun y : R3 => ((‖(f : R3 → ℂ) y‖ : ℝ) : ℂ)) 2 volume =
      eLpNorm (f : R3 → ℂ) 2 volume :=
    eLpNorm_congr_norm_ae hmeas_g (Lp.aestronglyMeasurable f) (Eventually.of_forall fun y =>
      by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)])
  have hmem : MemLp (fun y : R3 => ((‖(f : R3 → ℂ) y‖ : ℝ) : ℂ)) 2 volume := by
    rw [memLp_iff, heq_norm]
    exact (Lp.memLp f).eLpNorm_lt_top
  let g : L2R 3 := hmem.toLp _
  have hg_ae : (g : R3 → ℂ) =ᵐ[volume] fun y => ((‖(f : R3 → ℂ) y‖ : ℝ) : ℂ) :=
    hmem.coeFn_toLp
  have hg_norm : ‖g‖ = ‖f‖ := by
    dsimp only [g]
    rw [Lp.norm_toLp, Lp.norm_def, heq_norm]
  have hg_bd := (integrable_yukawaGreen3D_mul_L2 hα hR hX hXsub g hx).2
  rw [hg_norm] at hg_bd
  have heq_int : ∫ y in X, ‖yukawaGreen3D α (x - y) * f y‖ =
      (yukawaL2ToLInfRaw α X g x).re := by
    unfold yukawaL2ToLInfRaw
    have hg_int := (integrable_yukawaGreen3D_mul_L2 hα hR hX hXsub g hx).1
    rw [← Complex.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hg_int]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hg_ae] with y hy
    rw [Complex.reCLM_apply, hy, norm_mul, norm_yukawaGreen3D_eq_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [heq_int]
  exact (Complex.re_le_norm _).trans hg_bd

/-- Hypothesis bundle: a jointly measurable kernel dominated on `X × X` by `C · G¹_Yuk`. -/
def KernelBound (K : R3 → R3 → ℂ) (X : Set R3) (C : ℝ) : Prop :=
  Measurable (Function.uncurry K) ∧ 0 ≤ C ∧
    ∀ x ∈ X, ∀ y ∈ X, ‖K x y‖ ≤ C * ‖yukawaGreen3D 1 (x - y)‖

/-- Raw kernel integral `x ↦ ∫_X K(x, y) f(y) dy`. -/
def kernelL2ToLInfRaw (K : R3 → R3 → ℂ) (X : Set R3) (f : L2R 3) (x : R3) : ℂ :=
  ∫ y in X, K x y * f y

theorem integrable_kernel_mul_L2 {K : R3 → R3 → ℂ} {C R : ℝ} {X : Set R3}
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hK : KernelBound K X C) (f : L2R 3) {x : R3} (hx : x ∈ X) :
    IntegrableOn (fun y : R3 => K x y * f y) X volume ∧
      ‖kernelL2ToLInfRaw K X f x‖ ≤ C * Real.sqrt (R / (2 * Real.pi)) * ‖f‖ := by
  obtain ⟨hKm, hC, hKb⟩ := hK
  have hyuk := (integrable_yukawaGreen3D_mul_L2 one_pos hR hX hXsub f hx).1
  have hKx : Measurable (K x) := hKm.of_uncurry_left
  have hmeas : AEStronglyMeasurable (fun y : R3 => K x y * f y)
      ((volume : Measure R3).restrict X) :=
    hKx.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).restrict
  have hpt : ∀ᵐ y ∂((volume : Measure R3).restrict X),
      ‖K x y * f y‖ ≤ C * ‖yukawaGreen3D 1 (x - y) * f y‖ := by
    filter_upwards [ae_restrict_mem hX] with y hy
    rw [norm_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hKb x hx y hy) (norm_nonneg _)
  have hint : IntegrableOn (fun y : R3 => K x y * f y) X volume :=
    Integrable.mono' (hyuk.norm.const_mul C) hmeas hpt
  refine ⟨hint, ?_⟩
  unfold kernelL2ToLInfRaw
  calc ‖∫ y in X, K x y * f y‖ ≤ ∫ y in X, ‖K x y * f y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in X, C * ‖yukawaGreen3D 1 (x - y) * f y‖ :=
        integral_mono_ae hint.norm (hyuk.norm.const_mul C) hpt
    _ = C * ∫ y in X, ‖yukawaGreen3D 1 (x - y) * f y‖ := integral_const_mul _ _
    _ ≤ C * (Real.sqrt (R / (2 * Real.pi)) * ‖f‖) :=
        mul_le_mul_of_nonneg_left (integral_norm_yukawa_mul_L2_le one_pos hR hX hXsub f hx) hC
    _ = C * Real.sqrt (R / (2 * Real.pi)) * ‖f‖ := by ring

theorem memLp_kernelL2ToLInfRaw {K : R3 → R3 → ℂ} {C R : ℝ} {X : Set R3}
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hK : KernelBound K X C) (f : L2R 3) :
    MemLp (kernelL2ToLInfRaw K X f) ∞ ((volume : Measure R3).restrict X) := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hmeas : AEStronglyMeasurable (kernelL2ToLInfRaw K X f) μX := by
    have hK_prod : Measurable (fun p : R3 × R3 => K p.1 p.2) := hK.1
    have hf_prod : AEStronglyMeasurable (fun p : R3 × R3 => (f : R3 → ℂ) p.2) (μX.prod μX) :=
      (Lp.aestronglyMeasurable f).restrict.comp_snd
    exact (hK_prod.aestronglyMeasurable.mul hf_prod).integral_prod_right'
  have hae : ∀ᵐ x ∂μX,
      ‖kernelL2ToLInfRaw K X f x‖ ≤ C * Real.sqrt (R / (2 * Real.pi)) * ‖f‖ := by
    filter_upwards [ae_restrict_mem hX] with x hx
    exact (integrable_kernel_mul_L2 hX hR hXsub hK f hx).2
  rw [MemLp, eLpNorm_exponent_top hmeas]
  exact lt_of_le_of_lt (eLpNormEssSup_le_of_ae_bound hae) ENNReal.ofReal_lt_top

theorem integral_norm_kernel_mul_L2_le {K : R3 → R3 → ℂ} {C R : ℝ} {X : Set R3}
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hK : KernelBound K X C) (f : L2R 3) {x : R3} (hx : x ∈ X) :
    ∫ y in X, ‖K x y * f y‖ ≤ C * Real.sqrt (R / (2 * Real.pi)) * ‖f‖ := by
  obtain ⟨hKm, hC, hKb⟩ := hK
  have hyuk := (integrable_yukawaGreen3D_mul_L2 one_pos hR hX hXsub f hx).1
  have hint := (integrable_kernel_mul_L2 hX hR hXsub ⟨hKm, hC, hKb⟩ f hx).1
  have hpt : ∀ᵐ y ∂((volume : Measure R3).restrict X),
      ‖K x y * f y‖ ≤ C * ‖yukawaGreen3D 1 (x - y) * f y‖ := by
    filter_upwards [ae_restrict_mem hX] with y hy
    rw [norm_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hKb x hx y hy) (norm_nonneg _)
  calc ∫ y in X, ‖K x y * f y‖ ≤ ∫ y in X, C * ‖yukawaGreen3D 1 (x - y) * f y‖ :=
        integral_mono_ae hint.norm (hyuk.norm.const_mul C) hpt
    _ = C * ∫ y in X, ‖yukawaGreen3D 1 (x - y) * f y‖ := integral_const_mul _ _
    _ ≤ C * (Real.sqrt (R / (2 * Real.pi)) * ‖f‖) :=
        mul_le_mul_of_nonneg_left (integral_norm_yukawa_mul_L2_le one_pos hR hX hXsub f hx) hC
    _ = C * Real.sqrt (R / (2 * Real.pi)) * ‖f‖ := by ring

/-- **Bounded kernel operator `L²(ℝ³) →L[ℂ] L^∞(X)`** with `‖·‖ ≤ C √(R / 2π)`. -/
def kernelL2ToLInfOp {K : R3 → R3 → ℂ} {C R : ℝ} {X : Set R3}
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hK : KernelBound K X C) : L2R 3 →L[ℂ] LInfR3 X :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        (memLp_kernelL2ToLInfRaw hX hR hXsub hK f).toLp (kernelL2ToLInfRaw K X f)
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [
          (memLp_kernelL2ToLInfRaw hX hR hXsub hK (f + g)).coeFn_toLp,
          Lp.coeFn_add
            ((memLp_kernelL2ToLInfRaw hX hR hXsub hK f).toLp (kernelL2ToLInfRaw K X f))
            ((memLp_kernelL2ToLInfRaw hX hR hXsub hK g).toLp (kernelL2ToLInfRaw K X g)),
          (memLp_kernelL2ToLInfRaw hX hR hXsub hK f).coeFn_toLp,
          (memLp_kernelL2ToLInfRaw hX hR hXsub hK g).coeFn_toLp,
          ae_restrict_mem hX] with x h1 h2 h3 h4 hx
        rw [h1, h2, Pi.add_apply, h3, h4]
        unfold kernelL2ToLInfRaw
        have hcongr : (fun y : R3 => K x y * (f + g) y)
            =ᵐ[(volume : Measure R3).restrict X]
            fun y : R3 => K x y * f y + K x y * g y := by
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_add f g)] with y hy
          rw [hy, Pi.add_apply, mul_add]
        rw [integral_congr_ae hcongr,
          integral_add (integrable_kernel_mul_L2 hX hR hXsub hK f hx).1
            (integrable_kernel_mul_L2 hX hR hXsub hK g hx).1]
      map_smul' := fun c f => by
        apply Lp.ext
        simp only [RingHom.id_apply]
        filter_upwards [
          (memLp_kernelL2ToLInfRaw hX hR hXsub hK (c • f)).coeFn_toLp,
          Lp.coeFn_smul c
            ((memLp_kernelL2ToLInfRaw hX hR hXsub hK f).toLp (kernelL2ToLInfRaw K X f)),
          (memLp_kernelL2ToLInfRaw hX hR hXsub hK f).coeFn_toLp] with x h1 h2 h3
        rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
        unfold kernelL2ToLInfRaw
        have hcongr : (fun y : R3 => K x y * (c • f) y)
            =ᵐ[(volume : Measure R3).restrict X]
            fun y : R3 => c * (K x y * f y) := by
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c f)] with y hy
          rw [hy, Pi.smul_apply, smul_eq_mul]; ring
        rw [integral_congr_ae hcongr, integral_const_mul] }
    (C * Real.sqrt (R / (2 * Real.pi)))
    fun f => by
      change ‖(memLp_kernelL2ToLInfRaw hX hR hXsub hK f).toLp (kernelL2ToLInfRaw K X f)‖ ≤ _
      rw [Lp.norm_toLp, eLpNorm_exponent_top
        (memLp_kernelL2ToLInfRaw hX hR hXsub hK f).aestronglyMeasurable]
      have hae : ∀ᵐ x ∂((volume : Measure R3).restrict X),
          ‖kernelL2ToLInfRaw K X f x‖ ≤ C * Real.sqrt (R / (2 * Real.pi)) * ‖f‖ := by
        filter_upwards [ae_restrict_mem hX] with x hx
        exact (integrable_kernel_mul_L2 hX hR hXsub hK f hx).2
      have hC := hK.2.1
      calc (eLpNormEssSup (kernelL2ToLInfRaw K X f) ((volume : Measure R3).restrict X)).toReal
          ≤ (ENNReal.ofReal (C * Real.sqrt (R / (2 * Real.pi)) * ‖f‖)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hae)
        _ = C * Real.sqrt (R / (2 * Real.pi)) * ‖f‖ := ENNReal.toReal_ofReal (by positivity)

theorem kernelL2ToLInfOp_coeFn {K : R3 → R3 → ℂ} {C R : ℝ} {X : Set R3}
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hK : KernelBound K X C) (f : L2R 3) :
    (kernelL2ToLInfOp hX hR hXsub hK f : R3 → ℂ)
      =ᵐ[(volume : Measure R3).restrict X] kernelL2ToLInfRaw K X f := by
  simp only [kernelL2ToLInfOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact (memLp_kernelL2ToLInfRaw hX hR hXsub hK f).coeFn_toLp

theorem norm_kernelL2ToLInfOp_le {K : R3 → R3 → ℂ} {C R : ℝ} {X : Set R3}
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hK : KernelBound K X C) :
    ‖kernelL2ToLInfOp hX hR hXsub hK‖ ≤ C * Real.sqrt (R / (2 * Real.pi)) :=
  LinearMap.mkContinuous_norm_le _ (by have := hK.2.1; positivity) _

/-- The kernel operator only depends on the kernel, not on the bound used to build it. -/
theorem kernelL2ToLInfOp_congr {K₁ K₂ : R3 → R3 → ℂ} {C₁ C₂ R : ℝ} {X : Set R3}
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hK₁ : KernelBound K₁ X C₁) (hK₂ : KernelBound K₂ X C₂) (h : K₁ = K₂) :
    kernelL2ToLInfOp hX hR hXsub hK₁ = kernelL2ToLInfOp hX hR hXsub hK₂ := by
  subst h
  ext1 f
  apply Lp.ext
  filter_upwards [kernelL2ToLInfOp_coeFn hX hR hXsub hK₁ f,
    kernelL2ToLInfOp_coeFn hX hR hXsub hK₂ f] with x h1 h2
  rw [h1, h2]

/-- **Linearity in the kernel:** `T[K₁ - K₂ - c K₃] = T[K₁] - T[K₂] - c • T[K₃]`. -/
theorem kernelL2ToLInfOp_sub_sub_smul {K₁ K₂ K₃ : R3 → R3 → ℂ} {C₁ C₂ C₃ C : ℝ} {R : ℝ}
    {X : Set R3} (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (c : ℂ)
    (hK₁ : KernelBound K₁ X C₁) (hK₂ : KernelBound K₂ X C₂) (hK₃ : KernelBound K₃ X C₃)
    (hK : KernelBound (fun x y => K₁ x y - K₂ x y - c * K₃ x y) X C) :
    kernelL2ToLInfOp hX hR hXsub hK =
      kernelL2ToLInfOp hX hR hXsub hK₁ - kernelL2ToLInfOp hX hR hXsub hK₂ -
        c • kernelL2ToLInfOp hX hR hXsub hK₃ := by
  ext1 f
  apply Lp.ext
  filter_upwards [kernelL2ToLInfOp_coeFn hX hR hXsub hK f,
    Lp.coeFn_sub (kernelL2ToLInfOp hX hR hXsub hK₁ f - kernelL2ToLInfOp hX hR hXsub hK₂ f)
      (c • kernelL2ToLInfOp hX hR hXsub hK₃ f),
    Lp.coeFn_sub (kernelL2ToLInfOp hX hR hXsub hK₁ f) (kernelL2ToLInfOp hX hR hXsub hK₂ f),
    Lp.coeFn_smul c (kernelL2ToLInfOp hX hR hXsub hK₃ f),
    kernelL2ToLInfOp_coeFn hX hR hXsub hK₁ f, kernelL2ToLInfOp_coeFn hX hR hXsub hK₂ f,
    kernelL2ToLInfOp_coeFn hX hR hXsub hK₃ f, ae_restrict_mem hX] with x h h12 h1m2 hs h1 h2 h3 hx
  simp only [sub_apply, smul_apply]
  rw [h, h12, Pi.sub_apply, h1m2, hs, Pi.sub_apply, Pi.smul_apply, h1, h2, h3, smul_eq_mul]
  unfold kernelL2ToLInfRaw
  have i1 := (integrable_kernel_mul_L2 hX hR hXsub hK₁ f hx).1
  have i2 := (integrable_kernel_mul_L2 hX hR hXsub hK₂ f hx).1
  have i3 := (integrable_kernel_mul_L2 hX hR hXsub hK₃ f hx).1
  have i12 : IntegrableOn (fun y => K₁ x y * f y - K₂ x y * f y) X volume := i1.sub i2
  have i3c : IntegrableOn (fun y => c * (K₃ x y * f y)) X volume := i3.const_mul c
  have e : ∀ y, (K₁ x y - K₂ x y - c * K₃ x y) * f y =
      (K₁ x y * f y - K₂ x y * f y) - c * (K₃ x y * f y) := fun y => by ring
  simp only [e]
  rw [integral_sub i12 i3c, integral_sub i1 i2, integral_const_mul]

end KernelOperator

/-! ## Section 2: The complex-wavenumber outgoing Green kernel `e^{i z r} / (4 π r)` -/

section ComplexGreenKernel

/-- Outgoing 3D Helmholtz Green kernel at a COMPLEX wavenumber `z`:
`G_z(x, y) = e^{i z ‖x - y‖} / (4 π ‖x - y‖) = dampedGreen3D (-(i z)) (x - y)`. -/
def complexGreenKernel (z : ℂ) (x y : R3) : ℂ :=
  dampedGreen3D (-(Complex.I * z)) (x - y)

/-- `∂_z G_z(x, y) = i e^{i z r} / (4 π)` (`r = ‖x - y‖`): the derivative cancels the `1/r`
singularity. Written as `i r G_z(x, y)` so that it vanishes on the diagonal like `G_z`. -/
def complexGreenDerivKernel (z : ℂ) (x y : R3) : ℂ :=
  Complex.I * (‖x - y‖ : ℂ) * complexGreenKernel z x y

/-- Growth constant `e^{2R(|Im z| + 1)}` of `G_z` against `G¹_Yuk` on `B(0, R)`. -/
def greenConst (R : ℝ) (z : ℂ) : ℝ :=
  Real.exp (2 * R * (|z.im| + 1))

theorem greenConst_nonneg (R : ℝ) (z : ℂ) : 0 ≤ greenConst R z := (Real.exp_pos _).le

theorem neg_I_mul_re (z : ℂ) : (-(Complex.I * z)).re = z.im := by
  simp [Complex.mul_re]

theorem norm_sub_le_two_mul {R : ℝ} {X : Set R3} (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {x y : R3} (hx : x ∈ X) (hy : y ∈ X) : ‖x - y‖ ≤ 2 * R := by
  have h1 := mem_closedBall_zero_iff.mp (hXsub hx)
  have h2 := mem_closedBall_zero_iff.mp (hXsub hy)
  linarith [norm_sub_le x y]

/-- `‖e^{-α r} / (4 π r)‖ ≤ e^{2R(|Re α| + 1)} · e^{-r} / (4 π r)` for `r ≤ 2R`. -/
theorem norm_dampedGreen3D_le_yukawa_one (α : ℂ) {R : ℝ} {w : R3} (hw : ‖w‖ ≤ 2 * R) :
    ‖dampedGreen3D α w‖ ≤ Real.exp (2 * R * (|α.re| + 1)) * ‖yukawaGreen3D 1 w‖ := by
  rw [norm_dampedGreen3D, norm_yukawaGreen3D_eq_re]
  unfold yukawaGreen3D
  rw [Complex.ofReal_re]
  have hr0 : 0 ≤ ‖w‖ := norm_nonneg w
  have hexp : Real.exp (-α.re * ‖w‖) ≤
      Real.exp (2 * R * (|α.re| + 1)) * Real.exp (-1 * ‖w‖) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : -α.re * ‖w‖ ≤ |α.re| * ‖w‖ :=
      mul_le_mul_of_nonneg_right (neg_le_abs α.re) hr0
    have h2 : |α.re| * ‖w‖ ≤ |α.re| * (2 * R) := mul_le_mul_of_nonneg_left hw (abs_nonneg _)
    nlinarith
  calc Real.exp (-α.re * ‖w‖) / (4 * Real.pi * ‖w‖)
      ≤ (Real.exp (2 * R * (|α.re| + 1)) * Real.exp (-1 * ‖w‖)) / (4 * Real.pi * ‖w‖) :=
        div_le_div_of_nonneg_right hexp (by positivity)
    _ = Real.exp (2 * R * (|α.re| + 1)) * (Real.exp (-1 * ‖w‖) / (4 * Real.pi * ‖w‖)) := by
        rw [mul_div_assoc]

theorem measurable_complexGreenKernel (z : ℂ) :
    Measurable (Function.uncurry (complexGreenKernel z)) :=
  (measurable_dampedGreen3D _).comp (measurable_fst.sub measurable_snd)

theorem measurable_complexGreenDerivKernel (z : ℂ) :
    Measurable (Function.uncurry (complexGreenDerivKernel z)) := by
  have hn : Measurable fun p : R3 × R3 => ((‖p.1 - p.2‖ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.measurable.comp
      (continuous_norm.measurable.comp (measurable_fst.sub measurable_snd))
  exact (measurable_const.mul hn).mul (measurable_complexGreenKernel z)

theorem kernelBound_complexGreenKernel {R : ℝ} {X : Set R3}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (z : ℂ) :
    KernelBound (complexGreenKernel z) X (greenConst R z) := by
  refine ⟨measurable_complexGreenKernel z, greenConst_nonneg R z, fun x hx y hy => ?_⟩
  have h := norm_dampedGreen3D_le_yukawa_one (-(Complex.I * z)) (norm_sub_le_two_mul hXsub hx hy)
  rwa [neg_I_mul_re] at h

theorem kernelBound_complexGreenDerivKernel {R : ℝ} (hR : 0 < R) {X : Set R3}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (z : ℂ) :
    KernelBound (complexGreenDerivKernel z) X (2 * R * greenConst R z) := by
  refine ⟨measurable_complexGreenDerivKernel z, ?_, fun x hx y hy => ?_⟩
  · have := greenConst_nonneg R z; positivity
  · have hxy := norm_sub_le_two_mul hXsub hx hy
    have hG := (kernelBound_complexGreenKernel hXsub z).2.2 x hx y hy
    unfold complexGreenDerivKernel
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
    calc ‖x - y‖ * ‖complexGreenKernel z x y‖
        ≤ (2 * R) * (greenConst R z * ‖yukawaGreen3D 1 (x - y)‖) :=
          mul_le_mul hxy hG (norm_nonneg _) (le_trans (norm_nonneg _) hxy)
      _ = 2 * R * greenConst R z * ‖yukawaGreen3D 1 (x - y)‖ := by ring

end ComplexGreenKernel

/-! ## Section 3: Entire holomorphy of `z ↦ K_z` and `z ↦ V_z η` -/

section EntireHolomorphy

variable {R : ℝ} {X : Set R3} (hX : MeasurableSet X) (hR : 0 < R)
  (hXsub : X ⊆ Metric.closedBall (0 : R3) R)

/-- **Complex-wavenumber volume potential `K_z : L²(ℝ³) →L[ℂ] L^∞(X)`**,
`(K_z f)(x) = ∫_X e^{i z ‖x - y‖} / (4 π ‖x - y‖) f(y) dy`, defined for EVERY `z ∈ ℂ`. -/
def complexHelmholtzL2ToLInfOp (z : ℂ) : L2R 3 →L[ℂ] LInfR3 X :=
  kernelL2ToLInfOp hX hR hXsub (kernelBound_complexGreenKernel hXsub z)

/-- The `z`-derivative `∂_z K_z`, with bounded kernel `i e^{i z r} / (4 π)`. -/
def complexHelmholtzDerivOp (z : ℂ) : L2R 3 →L[ℂ] LInfR3 X :=
  kernelL2ToLInfOp hX hR hXsub (kernelBound_complexGreenDerivKernel hR hXsub z)

theorem norm_complexHelmholtzL2ToLInfOp_le (z : ℂ) :
    ‖complexHelmholtzL2ToLInfOp hX hR hXsub z‖ ≤
      greenConst R z * Real.sqrt (R / (2 * Real.pi)) :=
  norm_kernelL2ToLInfOp_le hX hR hXsub _

theorem complexGreenKernel_add_sub (z h : ℂ) (x y : R3) :
    complexGreenKernel (z + h) x y - complexGreenKernel z x y -
        h * complexGreenDerivKernel z x y =
      complexGreenKernel z x y *
        (Complex.exp (Complex.I * h * (‖x - y‖ : ℂ)) - 1 - Complex.I * h * (‖x - y‖ : ℂ)) := by
  simp only [complexGreenDerivKernel, complexGreenKernel, dampedGreen3D]
  rw [show -(-(Complex.I * (z + h))) * (‖x - y‖ : ℂ) =
      -(-(Complex.I * z)) * (‖x - y‖ : ℂ) + Complex.I * h * (‖x - y‖ : ℂ) by ring,
    Complex.exp_add]
  ring

include hXsub in
theorem kernelBound_complexGreen_remainder (z : ℂ) {h : ℂ} (hh : ‖h‖ * (2 * R) ≤ 1) :
    KernelBound (fun x y => complexGreenKernel (z + h) x y - complexGreenKernel z x y -
        h * complexGreenDerivKernel z x y) X (greenConst R z * (2 * R) ^ 2 * ‖h‖ ^ 2) := by
  refine ⟨?_, ?_, fun x hx y hy => ?_⟩
  · exact ((measurable_complexGreenKernel (z + h)).sub (measurable_complexGreenKernel z)).sub
      (measurable_const.mul (measurable_complexGreenDerivKernel z))
  · have := greenConst_nonneg R z; positivity
  · change ‖complexGreenKernel (z + h) x y - complexGreenKernel z x y -
        h * complexGreenDerivKernel z x y‖ ≤ _
    rw [complexGreenKernel_add_sub, norm_mul]
    have hxy := norm_sub_le_two_mul hXsub hx hy
    have hG := (kernelBound_complexGreenKernel hXsub z).2.2 x hx y hy
    have hu : ‖Complex.I * h * (‖x - y‖ : ℂ)‖ = ‖h‖ * ‖x - y‖ := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)]
    have hu1 : ‖Complex.I * h * (‖x - y‖ : ℂ)‖ ≤ 1 := by
      rw [hu]; exact (mul_le_mul_of_nonneg_left hxy (norm_nonneg h)).trans hh
    have hE := Complex.norm_exp_sub_one_sub_id_le hu1
    rw [hu] at hE
    have hsq : (‖h‖ * ‖x - y‖) ^ 2 ≤ (2 * R) ^ 2 * ‖h‖ ^ 2 := by
      rw [mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hxy 2) (by positivity)
    calc ‖complexGreenKernel z x y‖ *
          ‖Complex.exp (Complex.I * h * (‖x - y‖ : ℂ)) - 1 - Complex.I * h * (‖x - y‖ : ℂ)‖
        ≤ (greenConst R z * ‖yukawaGreen3D 1 (x - y)‖) * ((2 * R) ^ 2 * ‖h‖ ^ 2) :=
          mul_le_mul hG (hE.trans hsq) (norm_nonneg _)
            (by have := greenConst_nonneg R z; positivity)
      _ = greenConst R z * (2 * R) ^ 2 * ‖h‖ ^ 2 * ‖yukawaGreen3D 1 (x - y)‖ := by ring

/-- Quadratic Taylor remainder in operator norm:
`‖K_{z+h} - K_z - h ∂_z K_z‖ ≤ e^{2R(|Im z|+1)} (2R)² √(R/2π) |h|²` for `|h| ≤ 1/(2R)`. -/
theorem norm_complexHelmholtzL2ToLInfOp_taylor_le (z : ℂ) {h : ℂ} (hh : ‖h‖ * (2 * R) ≤ 1) :
    ‖complexHelmholtzL2ToLInfOp hX hR hXsub (z + h) - complexHelmholtzL2ToLInfOp hX hR hXsub z -
        h • complexHelmholtzDerivOp hX hR hXsub z‖ ≤
      greenConst R z * (2 * R) ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖h‖ ^ 2 := by
  unfold complexHelmholtzL2ToLInfOp complexHelmholtzDerivOp
  rw [← kernelL2ToLInfOp_sub_sub_smul hX hR hXsub h _ _ _
    (kernelBound_complexGreen_remainder hXsub z hh)]
  refine (norm_kernelL2ToLInfOp_le hX hR hXsub _).trans (le_of_eq ?_)
  ring

/-- **ENTIRE HOLOMORPHY of the complex-wavenumber volume potential:** for EVERY `z ∈ ℂ`,
`HasDerivAt (w ↦ K_w) (∂_z K_z) z` in the operator norm of `L²(ℝ³) →L[ℂ] L^∞(X)`. -/
theorem hasDerivAt_complexHelmholtzL2ToLInfOp (z : ℂ) :
    HasDerivAt (fun w => complexHelmholtzL2ToLInfOp hX hR hXsub w)
      (complexHelmholtzDerivOp hX hR hXsub z) z := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine IsBigO.trans_isLittleO (g := fun h : ℂ => h ^ 2) ?_ (isLittleO_pow_id one_lt_two)
  refine IsBigO.of_bound (greenConst R z * (2 * R) ^ 2 * Real.sqrt (R / (2 * Real.pi))) ?_
  have hδ : (0 : ℝ) < (2 * R)⁻¹ := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with h hh
  rw [mem_ball_zero_iff] at hh
  rw [norm_pow]
  refine norm_complexHelmholtzL2ToLInfOp_taylor_le hX hR hXsub z ?_
  rw [← le_div_iff₀ (by positivity), one_div]
  exact hh.le

theorem differentiable_complexHelmholtzL2ToLInfOp :
    Differentiable ℂ (fun z => complexHelmholtzL2ToLInfOp hX hR hXsub z) :=
  fun z => (hasDerivAt_complexHelmholtzL2ToLInfOp hX hR hXsub z).differentiableAt

/-- **Complex-wavenumber Lippmann–Schwinger operator** on `L^∞(X)`:
`V_z η u = z² K_z (1_X η u)` (the 3D Helmholtz equation `(Δ + z²) u = -z² η u`). -/
def lsOp (z : ℂ) (η : SupportedL2 X hX) : LInfR3 X →L[ℂ] LInfR3 X :=
  (z ^ 2) • (complexHelmholtzL2ToLInfOp hX hR hXsub z).comp (scatteredSourceOp 0 0 hX η)

/-- Explicit `z`-derivative of `V_z η`: `2 z K_z (1_X η ·) + z² ∂_z K_z (1_X η ·)`. -/
theorem hasDerivAt_lsOp (η : SupportedL2 X hX) (z : ℂ) :
    HasDerivAt (fun w => lsOp hX hR hXsub w η)
      ((2 * z) • (complexHelmholtzL2ToLInfOp hX hR hXsub z).comp (scatteredSourceOp 0 0 hX η) +
        (z ^ 2) • (complexHelmholtzDerivOp hX hR hXsub z).comp (scatteredSourceOp 0 0 hX η)) z := by
  have hK := (hasDerivAt_complexHelmholtzL2ToLInfOp hX hR hXsub z).clm_comp
    (hasDerivAt_const z (scatteredSourceOp 0 0 hX η))
  have hp : HasDerivAt (fun w : ℂ => w ^ 2) (2 * z) z := by
    simpa using hasDerivAt_pow 2 z
  refine (hp.smul hK).congr_deriv ?_
  simp only [ContinuousLinearMap.comp_zero, add_zero]
  rw [add_comm]

/-- **`z ↦ V_z η` is ENTIRE** (holomorphic on all of `ℂ`) for every contrast `η`. -/
theorem differentiable_lsOp (η : SupportedL2 X hX) :
    Differentiable ℂ (fun z => lsOp hX hR hXsub z η) :=
  fun z => (hasDerivAt_lsOp hX hR hXsub η z).differentiableAt

end EntireHolomorphy

/-! ## Section 4: The open non-resonant set `Ω(η)` and the holomorphic resolvent -/

section Resolvent

variable {R : ℝ} {X : Set R3} (hX : MeasurableSet X) (hR : 0 < R)
  (hXsub : X ⊆ Metric.closedBall (0 : R3) R)

/-- Banach-algebra resolvent rule: `d/dz (1 - f z)⁻¹ = (1 - f z)⁻¹ f' (1 - f z)⁻¹`. -/
theorem hasDerivAt_ringInverse_one_sub {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {f : ℂ → A} {f' : A} {z : ℂ} (hf : HasDerivAt f f' z)
    (hz : IsUnit (1 - f z)) :
    HasDerivAt (fun w => Ring.inverse (1 - f w))
      (Ring.inverse (1 - f z) * f' * Ring.inverse (1 - f z)) z := by
  obtain ⟨u, hu⟩ := hz
  have h1 : HasDerivAt (fun w => 1 - f w) (0 - f') z := (hasDerivAt_const z (1 : A)).sub hf
  have hinv : HasFDerivAt (𝕜 := ℂ) Ring.inverse (-mulLeftRight ℂ A ↑u⁻¹ ↑u⁻¹) (1 - f z) :=
    hu ▸ hasFDerivAt_ringInverse u
  have hres : Ring.inverse (1 - f z) = ↑u⁻¹ := by rw [← hu, Ring.inverse_unit]
  refine (hinv.comp_hasDerivAt z h1).congr_deriv ?_
  rw [hres, neg_apply, mulLeftRight_apply, zero_sub, mul_neg, neg_mul,
    neg_neg]

/-- Non-resonant set `Ω(η) := {z ∈ ℂ | 1 - V_z η is invertible on L^∞(X)}`. -/
def nonResonantSet (η : SupportedL2 X hX) : Set ℂ :=
  {z | IsUnit (1 - lsOp hX hR hXsub z η)}

/-- **`Ω(η)` is OPEN** in `ℂ`. -/
theorem isOpen_nonResonantSet (η : SupportedL2 X hX) :
    IsOpen (nonResonantSet hX hR hXsub η) :=
  Units.isOpen.preimage (continuous_const.sub (differentiable_lsOp hX hR hXsub η).continuous)

/-- Complex-wavenumber Lippmann–Schwinger resolvent `(1 - V_z η)⁻¹` (`Ring.inverse`). -/
def lsResolvent (z : ℂ) (η : SupportedL2 X hX) : LInfR3 X →L[ℂ] LInfR3 X :=
  Ring.inverse (1 - lsOp hX hR hXsub z η)

/-- **HOLOMORPHIC RESOLVENT:** `z ↦ (1 - V_z η)⁻¹` is complex differentiable at every
non-resonant `z`, with derivative `(1 - V_z η)⁻¹ (∂_z V_z η) (1 - V_z η)⁻¹`. -/
theorem hasDerivAt_lsResolvent (η : SupportedL2 X hX) {z : ℂ}
    (hz : z ∈ nonResonantSet hX hR hXsub η) {V' : LInfR3 X →L[ℂ] LInfR3 X}
    (hV : HasDerivAt (fun w => lsOp hX hR hXsub w η) V' z) :
    HasDerivAt (fun w => lsResolvent hX hR hXsub w η)
      (lsResolvent hX hR hXsub z η * V' * lsResolvent hX hR hXsub z η) z := by
  exact hasDerivAt_ringInverse_one_sub hV hz

theorem differentiableOn_lsResolvent (η : SupportedL2 X hX) :
    DifferentiableOn ℂ (fun z => lsResolvent hX hR hXsub z η) (nonResonantSet hX hR hXsub η) :=
  fun z hz => (hasDerivAt_lsResolvent hX hR hXsub η hz
    (hasDerivAt_lsOp hX hR hXsub η z)).differentiableAt.differentiableWithinAt

/-- **ANALYTIC RESOLVENT:** `z ↦ (1 - V_z η)⁻¹` is analytic on the open set `Ω(η)`. -/
theorem analyticOnNhd_lsResolvent (η : SupportedL2 X hX) :
    AnalyticOnNhd ℂ (fun z => lsResolvent hX hR hXsub z η) (nonResonantSet hX hR hXsub η) :=
  (differentiableOn_lsResolvent hX hR hXsub η).analyticOnNhd (isOpen_nonResonantSet hX hR hXsub η)

/-- On `Ω(η)` the resolvent solves the Lippmann–Schwinger equation `u = f + V_z η u`. -/
theorem lsResolvent_lippmannSchwinger (η : SupportedL2 X hX) {z : ℂ}
    (hz : z ∈ nonResonantSet hX hR hXsub η) (f : LInfR3 X) :
    lsResolvent hX hR hXsub z η f = f + lsOp hX hR hXsub z η (lsResolvent hX hR hXsub z η f) := by
  have h := congrArg (fun T : LInfR3 X →L[ℂ] LInfR3 X => T f) (Ring.mul_inverse_cancel _ hz)
  change (1 - lsOp hX hR hXsub z η) (lsResolvent hX hR hXsub z η f) = (1 : LInfR3 X →L[ℂ] _) f
    at h
  rw [sub_apply, one_apply_eq_self] at h
  exact sub_eq_iff_eq_add.mp h

end Resolvent

/-! ## Section 5: Zero-Born-smallness non-resonance regions -/

section NonResonanceRegions

variable {R : ℝ} {X : Set R3} (hX : MeasurableSet X) (hR : 0 < R)
  (hXsub : X ⊆ Metric.closedBall (0 : R3) R)

theorem neg_I_mul_eq_dampedHelmholtzAlpha (z : ℂ) :
    -(Complex.I * z) = dampedHelmholtzAlpha z.re z.im := by
  apply Complex.ext <;> simp [dampedHelmholtzAlpha, Complex.mul_re, Complex.mul_im]

/-- In the upper half plane `K_z` IS Step 40's damped outgoing operator at
    `(k, γ) = (Re z, Im z)`. -/
theorem complexHelmholtzL2ToLInfOp_eq_damped {z : ℂ} (hz : 0 < z.im) :
    complexHelmholtzL2ToLInfOp hX hR hXsub z =
      dampedHelmholtzL2ToLInfOp (k := z.re) hz hX hR hXsub := by
  ext1 f
  apply Lp.ext
  filter_upwards [kernelL2ToLInfOp_coeFn hX hR hXsub (kernelBound_complexGreenKernel hXsub z) f,
    dampedHelmholtzL2ToLInfOp_coeFn (k := z.re) hz hX hR hXsub f] with x h1 h2
  change (kernelL2ToLInfOp hX hR hXsub _ f : R3 → ℂ) x = _
  rw [h1, h2]
  simp only [kernelL2ToLInfRaw, dampedHelmholtzL2ToLInfRaw, complexGreenKernel,
    neg_I_mul_eq_dampedHelmholtzAlpha]

/-- On the positive imaginary axis `K_{i b}` IS Step 39's Yukawa operator `(-Δ + b²)⁻¹`. -/
theorem complexHelmholtzL2ToLInfOp_I_mul_eq_yukawa {b : ℝ} (hb : 0 < b) :
    complexHelmholtzL2ToLInfOp hX hR hXsub (Complex.I * b) = yukawaL2ToLInfOp hb hX hR hXsub := by
  ext1 f
  apply Lp.ext
  filter_upwards [kernelL2ToLInfOp_coeFn hX hR hXsub
      (kernelBound_complexGreenKernel hXsub (Complex.I * b)) f,
    yukawaL2ToLInfOp_coeFn hb hX hR hXsub f] with x h1 h2
  change (kernelL2ToLInfOp hX hR hXsub _ f : R3 → ℂ) x = _
  rw [h1, h2]
  simp only [kernelL2ToLInfRaw, yukawaL2ToLInfRaw, complexGreenKernel, dampedGreen3D,
    yukawaGreen3D]
  congr 1
  ext y
  congr 1
  rw [show -(-(Complex.I * (Complex.I * (b : ℂ)))) = -(b : ℂ) by
    rw [neg_neg, ← mul_assoc, Complex.I_mul_I]; ring]
  push_cast
  ring_nf

theorem scatteredSourceOp_smul {k : ℝ} {θ : R3} (c : ℂ) (η : SupportedL2 X hX) :
    scatteredSourceOp k θ hX (c • η) = c • scatteredSourceOp k θ hX η := by
  ext1 u
  apply Lp.ext
  filter_upwards [scatteredSourceOp_coeFn k θ hX (c • η) u,
    Lp.coeFn_smul c (scatteredSourceOp k θ hX η u), scatteredSourceOp_coeFn k θ hX η u,
    Lp.coeFn_smul c (η : L2R 3)] with x h1 h2 h3 hη
  simp only [smul_apply]
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
  by_cases hx : x ∈ X
  · simp only [scatteredSourceFun, Set.indicator_of_mem hx, Submodule.coe_smul, hη,
      Pi.smul_apply, smul_eq_mul]; ring
  · simp [scatteredSourceFun, Set.indicator_of_notMem hx]

/-- `Re (p d⁻¹) ≥ 0` as soon as `Re (p d̄) ≥ 0`. -/
theorem re_mul_inv_nonneg_of_re_mul_conj_nonneg {p d : ℂ} (h : 0 ≤ (p * conj d).re) :
    0 ≤ (p * d⁻¹).re := by
  rw [Complex.inv_def, ← mul_assoc, Complex.re_mul_ofReal]
  exact mul_nonneg h (inv_nonneg.mpr (Complex.normSq_nonneg d))

theorem dampedHelmholtzSymbol_eq_inv_sub_sq (z : ℂ) (ξ : R3) :
    dampedHelmholtzSymbol z.re z.im ξ =
      (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) - z ^ 2)⁻¹ := by
  unfold dampedHelmholtzSymbol
  have h := neg_dampedHelmholtzAlpha_sq z.re z.im
  have hz : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    rw [mul_comm]; exact Complex.re_add_im z
  rw [hz] at h
  rw [show (dampedHelmholtzAlpha z.re z.im) ^ 2 = -z ^ 2 by rw [← h]; ring, ← sub_eq_add_neg]

/-- First-quadrant accretivity: `Re (-(i z²) (s - z²)⁻¹) = 2 Re z Im z s / |s - z²|² ≥ 0`. -/
theorem firstQuadrant_symbol_re_nonneg {z : ℂ} (hre : 0 ≤ z.re) (him : 0 ≤ z.im) (ξ : R3) :
    0 ≤ ((-(z ^ 2 * Complex.I)) * dampedHelmholtzSymbol z.re z.im ξ).re := by
  rw [dampedHelmholtzSymbol_eq_inv_sub_sq]
  refine re_mul_inv_nonneg_of_re_mul_conj_nonneg ?_
  set s : ℝ := 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  have hcalc : ((-(z ^ 2 * Complex.I)) * conj ((s : ℂ) - z ^ 2)).re = 2 * z.re * z.im * s := by
    simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.conj_re,
      Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [hcalc]
  positivity

/-- 90° sector accretivity: for `|Re z| ≤ Im z`, `Re (-z² (s - z²)⁻¹) ≥ 0`. -/
theorem sector_symbol_re_nonneg {z : ℂ} (hsec : |z.re| ≤ z.im) (ξ : R3) :
    0 ≤ ((-(z ^ 2)) * dampedHelmholtzSymbol z.re z.im ξ).re := by
  rw [dampedHelmholtzSymbol_eq_inv_sub_sq]
  refine re_mul_inv_nonneg_of_re_mul_conj_nonneg ?_
  set s : ℝ := 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  have hcalc : ((-(z ^ 2)) * conj ((s : ℂ) - z ^ 2)).re =
      (z.im ^ 2 - z.re ^ 2) * s + (z.re ^ 2 - z.im ^ 2) ^ 2 + 4 * z.re ^ 2 * z.im ^ 2 := by
    simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.conj_re,
      Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hcalc]
  have h1 : z.re ^ 2 ≤ z.im ^ 2 := by
    rw [← sq_abs z.re]; exact pow_le_pow_left₀ (abs_nonneg _) hsec 2
  have h2 : 0 ≤ (z.im ^ 2 - z.re ^ 2) * s := mul_nonneg (by linarith) hs0
  positivity

/-- **ZERO-BORN-SMALLNESS NON-RESONANCE IN THE OPEN FIRST QUADRANT:** for EVERY bounded
nonnegative profile `σ` (arbitrarily large) the absorbing contrast `η = i σ` is non-resonant at
EVERY complex wavenumber `z ∈ Q₁ = {Re z > 0, Im z > 0}`: `Q₁ ⊆ Ω(i σ)`. -/
theorem firstQuadrant_subset_nonResonantSet_I_smul (σ : LInfR3 X)
    (hσ : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ (σ x).re ∧ (σ x).im = 0) :
    {z : ℂ | 0 < z.re ∧ 0 < z.im} ⊆
      nonResonantSet hX hR hXsub (Complex.I • lInfToSupportedL2ND hX hR hXsub σ) := by
  rintro z ⟨hre, him⟩
  have h := (isUnit_one_sub_G_dampedHelmholtz3D_of_z_accretive hre him (0 : R3) hX ∅
    MeasurableSet.empty hR hXsub 1 (z ^ 2 * Complex.I)
    (firstQuadrant_symbol_re_nonneg hre.le him.le) σ hσ).1
  change IsUnit (1 - lsOp hX hR hXsub z _)
  convert h using 2
  ext1 u
  change _ = dampedHelmholtzVolumeBilin3D (k := z.re) him hX hR hXsub 1 _ u
  rw [dampedHelmholtzVolumeBilin3D_apply, lsOp, scatteredSourceOp_smul, scatteredSourceOp_smul,
    complexHelmholtzL2ToLInfOp_eq_damped hX hR hXsub him]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, map_smul, smul_smul]
  norm_num

/-- **Right half of the 90° sector:** `{0 < Re z ≤ Im z} ⊆ Ω(σ)` for EVERY bounded nonnegative
(arbitrarily large) real contrast `σ`. -/
theorem rightSector_subset_nonResonantSet (σ : LInfR3 X)
    (hσ : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ (σ x).re ∧ (σ x).im = 0) :
    {z : ℂ | 0 < z.re ∧ z.re ≤ z.im} ⊆
      nonResonantSet hX hR hXsub (lInfToSupportedL2ND hX hR hXsub σ) := by
  rintro z ⟨hre, hle⟩
  have him : 0 < z.im := hre.trans_le hle
  have h := (isUnit_one_sub_G_dampedHelmholtz3D_of_z_accretive hre him (0 : R3) hX ∅
    MeasurableSet.empty hR hXsub 1 (z ^ 2)
    (sector_symbol_re_nonneg (by rwa [abs_of_pos hre])) σ hσ).1
  change IsUnit (1 - lsOp hX hR hXsub z _)
  convert h using 2
  ext1 u
  change _ = dampedHelmholtzVolumeBilin3D (k := z.re) him hX hR hXsub 1 _ u
  rw [dampedHelmholtzVolumeBilin3D_apply, lsOp, scatteredSourceOp_smul,
    complexHelmholtzL2ToLInfOp_eq_damped hX hR hXsub him]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, map_smul, smul_smul]
  norm_num

/-- **Positive imaginary axis:** `{i b | b > 0} ⊆ Ω(σ)` for EVERY bounded nonnegative real `σ`
(Step 39's Yukawa accretivity: `1 - V_{ib} σ = 1 + b² (-Δ + b²)⁻¹ σ`). -/
theorem imagAxis_subset_nonResonantSet (σ : LInfR3 X)
    (hσ : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ (σ x).re ∧ (σ x).im = 0) {b : ℝ}
    (hb : 0 < b) :
    Complex.I * b ∈ nonResonantSet hX hR hXsub (lInfToSupportedL2ND hX hR hXsub σ) := by
  have h := isUnit_one_sub_G_yukawa3D_of_nonneg hb hX ∅ MeasurableSet.empty hR hXsub b σ hσ
  change IsUnit (1 - lsOp hX hR hXsub _ _)
  convert h using 2
  ext1 u
  change _ = yukawaVolumeBilin3D hb hX hR hXsub b _ u
  rw [yukawaVolumeBilin3D_apply, lsOp, complexHelmholtzL2ToLInfOp_I_mul_eq_yukawa hX hR hXsub hb]
  simp only [smul_apply, ContinuousLinearMap.comp_apply]
  congr 1
  rw [mul_pow, Complex.I_sq]
  push_cast
  ring

end NonResonanceRegions

/-! ## Section 6: Complex plane waves and the holomorphic far-field amplitude `A_∞(z; ω, θ)` -/

section FarField

variable {R : ℝ} {X : Set R3} (hX : MeasurableSet X) (hR : 0 < R)
  (hXsub : X ⊆ Metric.closedBall (0 : R3) R)

theorem norm_LInfR3_le_of_ae_bound {f : LInfR3 X} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂((volume : Measure R3).restrict X), ‖(f : R3 → ℂ) x‖ ≤ C) : ‖f‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
  calc (eLpNormEssSup (f : R3 → ℂ) ((volume : Measure R3).restrict X)).toReal
      ≤ (ENNReal.ofReal C).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound h)
    _ = C := ENNReal.toReal_ofReal hC

include hXsub in
theorem abs_inner_le_of_mem {θ x : R3} (hx : x ∈ X) :
    |⟪x, θ⟫| ≤ R * ‖θ‖ := by
  refine (abs_real_inner_le_norm x θ).trans ?_
  exact mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp (hXsub hx)) (norm_nonneg θ)

/-- `‖e^{i z t}‖ ≤ e^{‖z‖ M}` for `|t| ≤ M`. -/
theorem norm_exp_I_mul_le {z : ℂ} {t M : ℝ} (ht : |t| ≤ M) :
    ‖Complex.exp (Complex.I * z * t)‖ ≤ Real.exp (‖z‖ * M) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hre : (Complex.I * z * (t : ℂ)).re = -(z.im * t) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]
  calc -(z.im * t) ≤ |z.im * t| := neg_le_abs _
    _ = |z.im| * |t| := abs_mul _ _
    _ ≤ ‖z‖ * M := mul_le_mul (Complex.abs_im_le_norm z) ht (abs_nonneg _) (norm_nonneg _)

include hX hXsub in
theorem memLp_exp_I_mul_inner (z : ℂ) (θ : R3) :
    MemLp (fun x : R3 => Complex.exp (Complex.I * z * (⟪x, θ⟫ : ℂ))) ∞
      ((volume : Measure R3).restrict X) := by
  refine memLp_top_of_bound ?_ (Real.exp (‖z‖ * (R * ‖θ‖))) ?_
  · exact (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hX] with x hx
    exact norm_exp_I_mul_le (abs_inner_le_of_mem hXsub hx)

include hX hXsub in
theorem memLp_I_inner_mul_exp (z : ℂ) (θ : R3) :
    MemLp (fun x : R3 => Complex.I * (⟪x, θ⟫ : ℂ) * Complex.exp (Complex.I * z * (⟪x, θ⟫ : ℂ))) ∞
      ((volume : Measure R3).restrict X) := by
  refine memLp_top_of_bound ?_ (R * ‖θ‖ * Real.exp (‖z‖ * (R * ‖θ‖))) ?_
  · exact ((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_id.inner continuous_const))).mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.inner continuous_const))))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hX] with x hx
    have ht := abs_inner_le_of_mem hXsub (θ := θ) hx
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul ht (norm_exp_I_mul_le ht) (norm_nonneg _) ((abs_nonneg _).trans ht)

/-- **Complex-wavenumber plane wave** `x ↦ e^{i z ⟨x, θ⟩}` restricted to `X`, in `L^∞(X)`. -/
def complexPlaneWave (z : ℂ) (θ : R3) : LInfR3 X :=
  (memLp_exp_I_mul_inner hX hXsub z θ).toLp _

/-- Its `z`-derivative `x ↦ i ⟨x, θ⟩ e^{i z ⟨x, θ⟩}`. -/
def complexPlaneWaveDeriv (z : ℂ) (θ : R3) : LInfR3 X :=
  (memLp_I_inner_mul_exp hX hXsub z θ).toLp _

/-- **`z ↦ e^{i z ⟨·, θ⟩}` is ENTIRE** as an `L^∞(X)`-valued map. -/
theorem hasDerivAt_complexPlaneWave (z : ℂ) (θ : R3) :
    HasDerivAt (fun w => complexPlaneWave hX hXsub w θ) (complexPlaneWaveDeriv hX hXsub z θ) z := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine IsBigO.trans_isLittleO (g := fun h : ℂ => h ^ 2) ?_ (isLittleO_pow_id one_lt_two)
  set M : ℝ := |R| * ‖θ‖ with hM
  have hM0 : 0 ≤ M := by positivity
  refine IsBigO.of_bound (Real.exp (‖z‖ * M) * M ^ 2) ?_
  have hδ : (0 : ℝ) < (M + 1)⁻¹ := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with h hh
  rw [mem_ball_zero_iff] at hh
  have hhM : ‖h‖ * M ≤ 1 := by
    have : ‖h‖ * (M + 1) ≤ 1 := by
      rw [← le_div_iff₀ (by positivity), one_div]; exact hh.le
    nlinarith [norm_nonneg h]
  rw [norm_pow]
  refine norm_LInfR3_le_of_ae_bound (by positivity) ?_
  filter_upwards [Lp.coeFn_sub (complexPlaneWave hX hXsub (z + h) θ - complexPlaneWave hX hXsub z θ)
      (h • complexPlaneWaveDeriv hX hXsub z θ),
    Lp.coeFn_sub (complexPlaneWave hX hXsub (z + h) θ) (complexPlaneWave hX hXsub z θ),
    Lp.coeFn_smul h (complexPlaneWaveDeriv hX hXsub z θ),
    (memLp_exp_I_mul_inner hX hXsub (z + h) θ).coeFn_toLp,
    (memLp_exp_I_mul_inner hX hXsub z θ).coeFn_toLp,
    (memLp_I_inner_mul_exp hX hXsub z θ).coeFn_toLp, ae_restrict_mem hX] with
    x h1 h2 h3 h4 h5 h6 hx
  rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, smul_eq_mul]
  change ‖(complexPlaneWave hX hXsub (z + h) θ : R3 → ℂ) x -
    (complexPlaneWave hX hXsub z θ : R3 → ℂ) x -
    h * (complexPlaneWaveDeriv hX hXsub z θ : R3 → ℂ) x‖ ≤ _
  unfold complexPlaneWave complexPlaneWaveDeriv
  rw [h4, h5, h6]
  have ht : |⟪x, θ⟫| ≤ M := (abs_inner_le_of_mem hXsub (θ := θ) hx).trans
    (mul_le_mul_of_nonneg_right (le_abs_self R) (norm_nonneg θ))
  have hfac : Complex.exp (Complex.I * (z + h) * (⟪x, θ⟫ : ℂ)) -
      Complex.exp (Complex.I * z * (⟪x, θ⟫ : ℂ)) -
      h * (Complex.I * (⟪x, θ⟫ : ℂ) * Complex.exp (Complex.I * z * (⟪x, θ⟫ : ℂ))) =
      Complex.exp (Complex.I * z * (⟪x, θ⟫ : ℂ)) *
        (Complex.exp (Complex.I * h * (⟪x, θ⟫ : ℂ)) - 1 - Complex.I * h * (⟪x, θ⟫ : ℂ)) := by
    rw [show Complex.I * (z + h) * (⟪x, θ⟫ : ℂ) =
      Complex.I * z * (⟪x, θ⟫ : ℂ) + Complex.I * h * (⟪x, θ⟫ : ℂ) by ring, Complex.exp_add]
    ring
  rw [hfac, norm_mul]
  have hu : ‖Complex.I * h * (⟪x, θ⟫ : ℂ)‖ = ‖h‖ * |⟪x, θ⟫| := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hu1 : ‖Complex.I * h * (⟪x, θ⟫ : ℂ)‖ ≤ 1 := by
    rw [hu]; exact (mul_le_mul_of_nonneg_left ht (norm_nonneg h)).trans hhM
  have hE := Complex.norm_exp_sub_one_sub_id_le hu1
  rw [hu] at hE
  have hsq : (‖h‖ * |⟪x, θ⟫|) ^ 2 ≤ M ^ 2 * ‖h‖ ^ 2 := by
    rw [mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht 2) (by positivity)
  calc ‖Complex.exp (Complex.I * z * (⟪x, θ⟫ : ℂ))‖ *
        ‖Complex.exp (Complex.I * h * (⟪x, θ⟫ : ℂ)) - 1 - Complex.I * h * (⟪x, θ⟫ : ℂ)‖
      ≤ Real.exp (‖z‖ * M) * (M ^ 2 * ‖h‖ ^ 2) :=
        mul_le_mul (norm_exp_I_mul_le ht) (hE.trans hsq) (norm_nonneg _) (by positivity)
    _ = Real.exp (‖z‖ * M) * M ^ 2 * ‖h‖ ^ 2 := by ring

theorem differentiable_complexPlaneWave (θ : R3) :
    Differentiable ℂ (fun z => complexPlaneWave hX hXsub z θ) :=
  fun z => (hasDerivAt_complexPlaneWave hX hXsub z θ).differentiableAt

include hXsub in
theorem volume_ne_top_of_subset_closedBall : (volume : Measure R3) X ≠ ⊤ :=
  ((measure_mono hXsub).trans_lt measure_closedBall_lt_top).ne

include hXsub in
theorem integrable_mul_eta_mul (η : SupportedL2 X hX) (g u : LInfR3 X) :
    Integrable (fun y : R3 => g y * ((η : L2R 3) y * u y)) ((volume : Measure R3).restrict X) ∧
      ‖∫ y in X, g y * ((η : L2R 3) y * u y)‖ ≤
        Real.sqrt ((volume X).toReal) * ‖η‖ * ‖g‖ * ‖u‖ := by
  obtain ⟨hint, hbd⟩ := integrable_eta_mul_u_X (volume_ne_top_of_subset_closedBall hXsub) η u
  have hg := ae_norm_lInfR3_le_self g
  have hpt : ∀ᵐ y ∂((volume : Measure R3).restrict X),
      ‖g y * ((η : L2R 3) y * u y)‖ ≤ ‖g‖ * ‖(η : L2R 3) y * u y‖ := by
    filter_upwards [hg] with y hy
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  have hint' : Integrable (fun y : R3 => g y * ((η : L2R 3) y * u y))
      ((volume : Measure R3).restrict X) :=
    Integrable.mono' (hint.norm.const_mul ‖g‖)
      ((Lp.aestronglyMeasurable g).mul hint.aestronglyMeasurable) hpt
  refine ⟨hint', ?_⟩
  calc ‖∫ y in X, g y * ((η : L2R 3) y * u y)‖
      ≤ ∫ y in X, ‖g y * ((η : L2R 3) y * u y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in X, ‖g‖ * ‖(η : L2R 3) y * u y‖ :=
        integral_mono_ae hint'.norm (hint.norm.const_mul _) hpt
    _ = ‖g‖ * ∫ y in X, ‖(η : L2R 3) y * u y‖ := integral_const_mul _ _
    _ ≤ ‖g‖ * (Real.sqrt ((volume X).toReal) * ‖η‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
    _ = Real.sqrt ((volume X).toReal) * ‖η‖ * ‖g‖ * ‖u‖ := by ring

/-- **Far-field pairing** `(g, u) ↦ ∫_X g η u` as a bounded bilinear map on `L^∞(X)`. -/
def farPairing (η : SupportedL2 X hX) : LInfR3 X →L[ℂ] LInfR3 X →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (fun g u => ∫ y in X, g y * ((η : L2R 3) y * u y))
      (fun g₁ g₂ u => by
        rw [← integral_add (integrable_mul_eta_mul hX hXsub η g₁ u).1
          (integrable_mul_eta_mul hX hXsub η g₂ u).1]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add g₁ g₂] with y hy
        rw [hy, Pi.add_apply, add_mul])
      (fun c g u => by
        rw [smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c g] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul, mul_assoc])
      (fun g u₁ u₂ => by
        rw [← integral_add (integrable_mul_eta_mul hX hXsub η g u₁).1
          (integrable_mul_eta_mul hX hXsub η g u₂).1]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add u₁ u₂] with y hy
        rw [hy, Pi.add_apply]; ring)
      (fun c g u => by
        rw [smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c u] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul]; ring))
    (Real.sqrt ((volume X).toReal) * ‖η‖)
    fun g u => (integrable_mul_eta_mul hX hXsub η g u).2

theorem farPairing_apply (η : SupportedL2 X hX) (g u : LInfR3 X) :
    farPairing hX hXsub η g u = ∫ y in X, g y * ((η : L2R 3) y * u y) := rfl

/-- **Complex-wavenumber far-field amplitude** (outgoing direction `ω`, incident direction `θ`):
`A_∞(z; ω, θ) = (z² / 4π) ∫_X e^{-i z ⟨y, ω⟩} η(y) u_z(y) dy`, with total field
`u_z = (1 - V_z η)⁻¹ e^{i z ⟨·, θ⟩}`. -/
def complexFarField (η : SupportedL2 X hX) (z : ℂ) (ω θ : R3) : ℂ :=
  (z ^ 2 / (4 * Real.pi)) *
    farPairing hX hXsub η (complexPlaneWave hX hXsub z (-ω))
      (lsResolvent hX hR hXsub z η (complexPlaneWave hX hXsub z θ))

/-- **HOLOMORPHIC FAR FIELD:** `z ↦ A_∞(z; ω, θ)` is complex differentiable on `Ω(η)`. -/
theorem differentiableOn_complexFarField (η : SupportedL2 X hX) (ω θ : R3) :
    DifferentiableOn ℂ (fun z => complexFarField hX hR hXsub η z ω θ)
      (nonResonantSet hX hR hXsub η) := by
  intro z hz
  have hres := (differentiableOn_lsResolvent hX hR hXsub η z hz).differentiableAt
    ((isOpen_nonResonantSet hX hR hXsub η).mem_nhds hz)
  have hu : DifferentiableAt ℂ (fun w => lsResolvent hX hR hXsub w η
      (complexPlaneWave hX hXsub w θ)) z :=
    hres.clm_apply (differentiable_complexPlaneWave hX hXsub θ z)
  have hpair : DifferentiableAt ℂ (fun w => farPairing hX hXsub η
      (complexPlaneWave hX hXsub w (-ω)) (lsResolvent hX hR hXsub w η
        (complexPlaneWave hX hXsub w θ))) z :=
    ((farPairing hX hXsub η).differentiableAt.comp z
      (differentiable_complexPlaneWave hX hXsub (-ω) z)).clm_apply hu
  exact (((differentiableAt_id.pow 2).div_const _).mul hpair).differentiableWithinAt

theorem analyticOnNhd_complexFarField (η : SupportedL2 X hX) (ω θ : R3) :
    AnalyticOnNhd ℂ (fun z => complexFarField hX hR hXsub η z ω θ)
      (nonResonantSet hX hR hXsub η) :=
  (differentiableOn_complexFarField hX hR hXsub η ω θ).analyticOnNhd
    (isOpen_nonResonantSet hX hR hXsub η)

/-- **Cauchy dispersion formula on bounded contours:** for every closed disc
`closedBall c r ⊆ Ω(η)` and every `w` inside it,
`∮_{|ζ - c| = r} A_∞(ζ) / (ζ - w) dζ = 2 π i A_∞(w)`. -/
theorem complexFarField_cauchy (η : SupportedL2 X hX) (ω θ : R3) {c w : ℂ} {r : ℝ}
    (hdisc : Metric.closedBall c r ⊆ nonResonantSet hX hR hXsub η) (hw : w ∈ Metric.ball c r) :
    (∮ ζ in C(c, r), (ζ - w)⁻¹ • complexFarField hX hR hXsub η ζ ω θ) =
      (2 * Real.pi * Complex.I : ℂ) • complexFarField hX hR hXsub η w ω θ :=
  ((differentiableOn_complexFarField hX hR hXsub η ω θ).mono hdisc).diffContOnCl_ball
    subset_rfl |>.circleIntegral_sub_inv_smul hw

/-- **IDENTITY-PRINCIPLE NON-INVISIBILITY:** on a connected open set `D ⊆ Ω(η)`, if `A_∞(·; ω, θ)`
is not identically zero on `D`, then it cannot vanish on any set accumulating at a point of
`D` — in particular it is NONZERO somewhere on every nondegenerate real frequency band in `D`. -/
theorem complexFarField_eqOn_zero_of_frequently (η : SupportedL2 X hX) (ω θ : R3) {D : Set ℂ}
    (hD : D ⊆ nonResonantSet hX hR hXsub η) (hDc : IsPreconnected D) {z₀ : ℂ} (hz₀ : z₀ ∈ D)
    (hfreq : ∃ᶠ z in 𝓝[≠] z₀, complexFarField hX hR hXsub η z ω θ = 0) :
    EqOn (fun z => complexFarField hX hR hXsub η z ω θ) 0 D :=
  ((analyticOnNhd_complexFarField hX hR hXsub η ω θ).mono
    hD).eqOn_zero_of_preconnected_of_frequently_eq_zero hDc hz₀ hfreq

/-- Real-band form: if `[a, b] ⊆ D` with `a < b` and `A_∞(k; ω, θ) = 0` for every real
`k ∈ (a, b)`, then `A_∞ ≡ 0` on all of `D`. -/
theorem complexFarField_eqOn_zero_of_real_band (η : SupportedL2 X hX) (ω θ : R3) {D : Set ℂ}
    (hD : D ⊆ nonResonantSet hX hR hXsub η) (hDc : IsPreconnected D) {a b : ℝ} (hab : a < b)
    (hmid : (((a + b) / 2 : ℝ) : ℂ) ∈ D)
    (hzero : ∀ k : ℝ, a < k → k < b → complexFarField hX hR hXsub η k ω θ = 0) :
    EqOn (fun z => complexFarField hX hR hXsub η z ω θ) 0 D := by
  refine complexFarField_eqOn_zero_of_frequently hX hR hXsub η ω θ hD hDc hmid ?_
  set m : ℝ := (a + b) / 2 with hm
  have ham : a < m := by rw [hm]; linarith
  have hmb : m < b := by rw [hm]; linarith
  have hev : ∀ᶠ k : ℝ in 𝓝[≠] m, k ∈ Set.Ioo a b :=
    eventually_nhdsWithin_of_eventually_nhds (Ioo_mem_nhds ham hmb)
  have hmap : Tendsto (fun k : ℝ => (k : ℂ)) (𝓝[≠] m) (𝓝[≠] (m : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto m).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun k hk => by simpa using hk)
  exact hmap.frequently (hev.frequently.mono fun k hk => hzero k hk.1 hk.2)

end FarField

/-! ## Section 7: Complex reciprocity `A_∞(z; ω, θ) = A_∞(z; -θ, -ω)` -/

section Reciprocity

variable {R : ℝ} {X : Set R3} (hX : MeasurableSet X) (hR : 0 < R)
  (hXsub : X ⊆ Metric.closedBall (0 : R3) R)

theorem complexGreenKernel_symm (z : ℂ) (x y : R3) :
    complexGreenKernel z x y = complexGreenKernel z y x := by
  unfold complexGreenKernel dampedGreen3D
  rw [norm_sub_rev]

theorem scatteredSourceOp_zero_ae (η : SupportedL2 X hX) (u : LInfR3 X) :
    ∀ᵐ y ∂((volume : Measure R3).restrict X),
      (scatteredSourceOp 0 0 hX η u : R3 → ℂ) y = (η : L2R 3) y * u y := by
  filter_upwards [ae_restrict_of_ae (scatteredSourceOp_coeFn 0 0 hX η u), ae_restrict_mem hX]
    with y hy hyX
  rw [hy, scatteredSourceFun, Set.indicator_of_mem hyX]
  simp [planeWaveFun]

/-- Pointwise form `(V_z η u)(x) = z² ∫_X G_z(x, y) (1_X η u)(y) dy` (a.e. on `X`). -/
theorem lsOp_coeFn (z : ℂ) (η : SupportedL2 X hX) (u : LInfR3 X) :
    (lsOp hX hR hXsub z η u : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X]
      fun x => z ^ 2 *
        kernelL2ToLInfRaw (complexGreenKernel z) X (scatteredSourceOp 0 0 hX η u) x := by
  filter_upwards [Lp.coeFn_smul (z ^ 2)
      ((complexHelmholtzL2ToLInfOp hX hR hXsub z) (scatteredSourceOp 0 0 hX η u)),
    kernelL2ToLInfOp_coeFn hX hR hXsub (kernelBound_complexGreenKernel hXsub z)
      (scatteredSourceOp 0 0 hX η u)] with x h1 h2
  have hV : lsOp hX hR hXsub z η u =
      (z ^ 2) • (complexHelmholtzL2ToLInfOp hX hR hXsub z) (scatteredSourceOp 0 0 hX η u) := by
    rw [lsOp, smul_apply, ContinuousLinearMap.comp_apply]
  rw [hV, h1, Pi.smul_apply, smul_eq_mul]
  congr 1

theorem farPairing_symm (η : SupportedL2 X hX) (g u : LInfR3 X) :
    farPairing hX hXsub η g u = farPairing hX hXsub η u g := by
  simp only [farPairing_apply]
  congr 1; ext y; ring

include hXsub in
theorem integrable_L2R3_restrict (f : L2R 3) :
    Integrable (f : R3 → ℂ) ((volume : Measure R3).restrict X) := by
  have : IsFiniteMeasure ((volume : Measure R3).restrict X) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_top_iff_ne_top.mpr (volume_ne_top_of_subset_closedBall hXsub)⟩
  exact ((Lp.memLp f).restrict X).integrable one_le_two

/-- **Bilinear (NOT sesquilinear) symmetry of `V_z η` for EVERY complex `z`:**
`∫_X g η (V_z η u) = ∫_X (V_z η g) η u` (Fubini + `G_z(x, y) = G_z(y, x)`). -/
theorem farPairing_lsOp_symm (z : ℂ) (η : SupportedL2 X hX) (g u : LInfR3 X) :
    farPairing hX hXsub η g (lsOp hX hR hXsub z η u) =
      farPairing hX hXsub η (lsOp hX hR hXsub z η g) u := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  set Fu : L2R 3 := scatteredSourceOp 0 0 hX η u
  set Fg : L2R 3 := scatteredSourceOp 0 0 hX η g
  have hKb := kernelBound_complexGreenKernel hXsub z
  let K : R3 × R3 → ℂ := fun p => complexGreenKernel z p.1 p.2 * ((Fu : R3 → ℂ) p.2 *
    (Fg : R3 → ℂ) p.1)
  have hK_meas : AEStronglyMeasurable K (μX.prod μX) :=
    (measurable_complexGreenKernel z).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable Fu).restrict.comp_snd.mul
        (Lp.aestronglyMeasurable Fg).restrict.comp_fst)
  have hK_int : Integrable K (μX.prod μX) := by
    rw [integrable_prod_iff hK_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem hX] with x hx
      refine ((integrable_kernel_mul_L2 hX hR hXsub hKb Fu hx).1.mul_const
        ((Fg : R3 → ℂ) x)).congr (Eventually.of_forall fun y => ?_)
      dsimp only [K]; ring
    · have hmeas_x : AEStronglyMeasurable (fun x : R3 => ∫ y, ‖K (x, y)‖ ∂μX) μX :=
        hK_meas.norm.integral_prod_right'
      refine ((integrable_L2R3_restrict hXsub Fg).norm.const_mul
        (greenConst R z * Real.sqrt (R / (2 * Real.pi)) * ‖Fu‖)).mono' hmeas_x ?_
      filter_upwards [ae_restrict_mem hX] with x hx
      have hpull : ∫ y, ‖K (x, y)‖ ∂μX =
          (∫ y in X, ‖complexGreenKernel z x y * (Fu : R3 → ℂ) y‖) * ‖(Fg : R3 → ℂ) x‖ := by
        rw [← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only [K]; simp only [norm_mul]; ring
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), hpull]
      exact mul_le_mul_of_nonneg_right
        (integral_norm_kernel_mul_L2_le hX hR hXsub hKb Fu hx) (norm_nonneg _)
  have hL : farPairing hX hXsub η g (lsOp hX hR hXsub z η u) =
      z ^ 2 * ∫ x, ∫ y, K (x, y) ∂μX ∂μX := by
    rw [farPairing_apply, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [lsOp_coeFn hX hR hXsub z η u, scatteredSourceOp_zero_ae hX η g] with x h1 h2
    rw [h1]
    unfold kernelL2ToLInfRaw
    have hI : ∫ y, K (x, y) ∂μX =
        (∫ y in X, complexGreenKernel z x y * (Fu : R3 → ℂ) y) * (Fg : R3 → ℂ) x := by
      rw [← integral_mul_const]
      congr 1; ext y; dsimp only [K]; ring
    rw [hI, h2]; ring
  have hR' : farPairing hX hXsub η (lsOp hX hR hXsub z η g) u =
      z ^ 2 * ∫ y, ∫ x, K (x, y) ∂μX ∂μX := by
    rw [farPairing_apply, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [lsOp_coeFn hX hR hXsub z η g, scatteredSourceOp_zero_ae hX η u] with y h1 h2
    rw [h1]
    unfold kernelL2ToLInfRaw
    have hI : ∫ x, K (x, y) ∂μX =
        (∫ x in X, complexGreenKernel z y x * (Fg : R3 → ℂ) x) * (Fu : R3 → ℂ) y := by
      rw [← integral_mul_const]
      congr 1; ext x; dsimp only [K]; rw [complexGreenKernel_symm z x y]; ring
    rw [hI, h2]; ring
  rw [hL, hR', integral_integral_swap hK_int]

/-- Resolvent transposition: `∫_X g η (1 - V_z η)⁻¹ f = ∫_X ((1 - V_z η)⁻¹ g) η f` on `Ω(η)`. -/
theorem farPairing_lsResolvent_symm (z : ℂ) (η : SupportedL2 X hX)
    (hz : z ∈ nonResonantSet hX hR hXsub η) (g f : LInfR3 X) :
    farPairing hX hXsub η g (lsResolvent hX hR hXsub z η f) =
      farPairing hX hXsub η (lsResolvent hX hR hXsub z η g) f := by
  set Rf := lsResolvent hX hR hXsub z η f
  set Rg := lsResolvent hX hR hXsub z η g
  have hf : f = Rf - lsOp hX hR hXsub z η Rf := by
    have := lsResolvent_lippmannSchwinger hX hR hXsub η hz f
    rw [eq_sub_iff_add_eq]; exact this.symm
  have hg : g = Rg - lsOp hX hR hXsub z η Rg := by
    have := lsResolvent_lippmannSchwinger hX hR hXsub η hz g
    rw [eq_sub_iff_add_eq]; exact this.symm
  conv_lhs => rw [hg]
  conv_rhs => rw [hf]
  simp only [map_sub, sub_apply]
  rw [farPairing_lsOp_symm hX hR hXsub z η Rg Rf]

/-- **COMPLEX RECIPROCITY** at EVERY non-resonant complex wavenumber:
`A_∞(z; ω, θ) = A_∞(z; -θ, -ω)`. -/
theorem complexFarField_reciprocity (η : SupportedL2 X hX) {z : ℂ}
    (hz : z ∈ nonResonantSet hX hR hXsub η) (ω θ : R3) :
    complexFarField hX hR hXsub η z ω θ = complexFarField hX hR hXsub η z (-θ) (-ω) := by
  unfold complexFarField
  rw [neg_neg, farPairing_lsResolvent_symm hX hR hXsub z η hz, farPairing_symm]

end Reciprocity

/-! ## Section 8: Schwarz reflection `z ↦ -z̄` and the full 90° sector -/

section SchwarzReflection

variable {R : ℝ} {X : Set R3} (hX : MeasurableSet X) (hR : 0 < R)
  (hXsub : X ⊆ Metric.closedBall (0 : R3) R)

theorem memLp_conj_LInfR3 (u : LInfR3 X) :
    MemLp (fun x => conj ((u : R3 → ℂ) x)) ∞ ((volume : Measure R3).restrict X) := by
  refine memLp_top_of_bound
    (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)) ‖u‖ ?_
  filter_upwards [ae_norm_lInfR3_le_self u] with x hx
  rwa [Complex.norm_conj]

/-- Pointwise complex conjugation `u ↦ ū` on `L^∞(X)` (a conjugate-linear isometry). -/
def conjLInf (u : LInfR3 X) : LInfR3 X :=
  (memLp_conj_LInfR3 u).toLp _

theorem conjLInf_coeFn (u : LInfR3 X) :
    (conjLInf u : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X] fun x => conj ((u : R3 → ℂ) x) :=
  (memLp_conj_LInfR3 u).coeFn_toLp

theorem conjLInf_conjLInf (u : LInfR3 X) : conjLInf (conjLInf u) = u := by
  apply Lp.ext
  filter_upwards [conjLInf_coeFn (conjLInf u), conjLInf_coeFn u] with x h1 h2
  rw [h1, h2, Complex.conj_conj]

theorem conjLInf_add (u v : LInfR3 X) : conjLInf (u + v) = conjLInf u + conjLInf v := by
  apply Lp.ext
  filter_upwards [conjLInf_coeFn (u + v), Lp.coeFn_add (conjLInf u) (conjLInf v),
    conjLInf_coeFn u, conjLInf_coeFn v, Lp.coeFn_add u v] with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, map_add]

theorem conjLInf_sub (u v : LInfR3 X) : conjLInf (u - v) = conjLInf u - conjLInf v := by
  apply Lp.ext
  filter_upwards [conjLInf_coeFn (u - v), Lp.coeFn_sub (conjLInf u) (conjLInf v),
    conjLInf_coeFn u, conjLInf_coeFn v, Lp.coeFn_sub u v] with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.sub_apply, h3, h4, h5, Pi.sub_apply, map_sub]

theorem conjLInf_smul (c : ℂ) (u : LInfR3 X) : conjLInf (c • u) = conj c • conjLInf u := by
  apply Lp.ext
  filter_upwards [conjLInf_coeFn (c • u), Lp.coeFn_smul (conj c) (conjLInf u),
    conjLInf_coeFn u, Lp.coeFn_smul c u] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]

theorem norm_conjLInf_le (u : LInfR3 X) : ‖conjLInf u‖ ≤ ‖u‖ := by
  refine norm_LInfR3_le_of_ae_bound (norm_nonneg u) ?_
  filter_upwards [conjLInf_coeFn u, ae_norm_lInfR3_le_self u] with x h1 h2
  rwa [h1, Complex.norm_conj]

/-- `conj G_z(x, y) = G_{-z̄}(x, y)`. -/
theorem conj_complexGreenKernel (z : ℂ) (x y : R3) :
    conj (complexGreenKernel z x y) = complexGreenKernel (-conj z) x y := by
  simp only [complexGreenKernel, dampedGreen3D, map_div₀, ← Complex.exp_conj, map_mul, map_neg,
    Complex.conj_I, Complex.conj_ofReal]
  ring_nf

/-- A contrast is real when `η(y) ∈ ℝ` for a.e. `y ∈ X`. -/
def IsRealContrast (η : SupportedL2 X hX) : Prop :=
  ∀ᵐ y ∂((volume : Measure R3).restrict X), ((η : L2R 3) y).im = 0

theorem isRealContrast_lInfToSupportedL2ND (σ : LInfR3 X)
    (hσ : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ (σ x).re ∧ (σ x).im = 0) :
    IsRealContrast hX (lInfToSupportedL2ND hX hR hXsub σ) := by
  have hco : ((lInfToSupportedL2ND hX hR hXsub σ : SupportedL2 X hX) : L2R 3) =
      contrastExtL2ND hX hR hXsub σ := rfl
  filter_upwards [ae_restrict_of_ae (contrastExtL2ND_coeFn hX hR hXsub σ), hσ,
    ae_restrict_mem hX] with y h1 h2 hy
  rw [hco, h1, MathlibExt.Analysis.Scattering.FaddeevCGOInversionND.contrastExtND,
    Set.indicator_of_mem hy]
  exact h2.2

/-- **Operator-level Schwarz reflection:** for a REAL contrast,
`V_{-z̄} η ū = conj (V_z η u)` for EVERY `z ∈ ℂ`. -/
theorem lsOp_neg_conj (z : ℂ) (η : SupportedL2 X hX) (hη : IsRealContrast hX η)
    (u : LInfR3 X) :
    lsOp hX hR hXsub (-conj z) η (conjLInf u) = conjLInf (lsOp hX hR hXsub z η u) := by
  apply Lp.ext
  filter_upwards [lsOp_coeFn hX hR hXsub (-conj z) η (conjLInf u),
    conjLInf_coeFn (lsOp hX hR hXsub z η u), lsOp_coeFn hX hR hXsub z η u] with x h1 h2 h3
  rw [h1, h2, h3, map_mul]
  unfold kernelL2ToLInfRaw
  rw [← integral_conj]
  congr 1
  · simp [map_pow]
  · refine integral_congr_ae ?_
    filter_upwards [scatteredSourceOp_zero_ae hX η (conjLInf u), scatteredSourceOp_zero_ae hX η u,
      conjLInf_coeFn u, hη] with y a b c d
    rw [a, b, c, map_mul, map_mul, conj_complexGreenKernel, Complex.conj_eq_iff_im.mpr d]

/-- The conjugated resolvent `f ↦ conj ((1 - V_z η)⁻¹ f̄)` as a bounded `ℂ`-linear operator. -/
def conjSandwich (T : LInfR3 X →L[ℂ] LInfR3 X) : LInfR3 X →L[ℂ] LInfR3 X :=
  LinearMap.mkContinuous
    { toFun := fun u => conjLInf (T (conjLInf u))
      map_add' := fun u v => by rw [conjLInf_add, map_add, conjLInf_add]
      map_smul' := fun c u => by
        rw [conjLInf_smul, map_smul, conjLInf_smul, Complex.conj_conj, RingHom.id_apply] }
    ‖T‖
    fun u => (norm_conjLInf_le _).trans ((T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_conjLInf_le u) (norm_nonneg T)))

theorem conjSandwich_apply (T : LInfR3 X →L[ℂ] LInfR3 X) (u : LInfR3 X) :
    conjSandwich T u = conjLInf (T (conjLInf u)) := rfl

/-- **`Ω(η)` is invariant under `z ↦ -z̄`** for every REAL contrast `η`. -/
theorem neg_conj_mem_nonResonantSet (η : SupportedL2 X hX) (hη : IsRealContrast hX η) {z : ℂ}
    (hz : z ∈ nonResonantSet hX hR hXsub η) : -conj z ∈ nonResonantSet hX hR hXsub η := by
  set T := lsResolvent hX hR hXsub z η
  have hTl : ∀ v, T (v - lsOp hX hR hXsub z η v) = v := fun v => by
    have h := congrArg (fun S : LInfR3 X →L[ℂ] LInfR3 X => S v) (Ring.inverse_mul_cancel _ hz)
    change T ((1 - lsOp hX hR hXsub z η) v) = (1 : LInfR3 X →L[ℂ] _) v at h
    rwa [sub_apply, one_apply_eq_self] at h
  have hTr : ∀ v, T v - lsOp hX hR hXsub z η (T v) = v := fun v => by
    have h := lsResolvent_lippmannSchwinger hX hR hXsub η hz v
    change T v = v + lsOp hX hR hXsub z η (T v) at h
    rw [h]; abel_nf; rw [← h]; abel
  have hcc : -conj (-conj z) = z := by simp
  refine ⟨⟨1 - lsOp hX hR hXsub (-conj z) η, conjSandwich T, ?_, ?_⟩, rfl⟩
  · ext1 u
    change (1 - lsOp hX hR hXsub (-conj z) η) (conjSandwich T u) = u
    rw [sub_apply, one_apply_eq_self, conjSandwich_apply, lsOp_neg_conj hX hR hXsub z η hη,
      ← conjLInf_sub, hTr, conjLInf_conjLInf]
  · ext1 u
    change conjSandwich T ((1 - lsOp hX hR hXsub (-conj z) η) u) = u
    rw [sub_apply, one_apply_eq_self, conjSandwich_apply, conjLInf_sub]
    have hV := lsOp_neg_conj hX hR hXsub (-conj z) η hη u
    rw [hcc] at hV
    rw [← hV, hTl, conjLInf_conjLInf]

/-- **Resolvent reflection:** `(1 - V_{-z̄} η)⁻¹ f̄ = conj ((1 - V_z η)⁻¹ f)` for real `η`. -/
theorem lsResolvent_neg_conj (η : SupportedL2 X hX) (hη : IsRealContrast hX η) {z : ℂ}
    (hz : z ∈ nonResonantSet hX hR hXsub η) (f : LInfR3 X) :
    lsResolvent hX hR hXsub (-conj z) η (conjLInf f) =
      conjLInf (lsResolvent hX hR hXsub z η f) := by
  have hz' := neg_conj_mem_nonResonantSet hX hR hXsub η hη hz
  set u := lsResolvent hX hR hXsub z η f
  have hLS : u - lsOp hX hR hXsub z η u = f := by
    have h := lsResolvent_lippmannSchwinger hX hR hXsub η hz f
    change u = f + lsOp hX hR hXsub z η u at h
    rw [sub_eq_iff_eq_add]; exact h
  have hcf : conjLInf f = conjLInf u - lsOp hX hR hXsub (-conj z) η (conjLInf u) := by
    rw [lsOp_neg_conj hX hR hXsub z η hη, ← conjLInf_sub, hLS]
  have h := congrArg (fun S : LInfR3 X →L[ℂ] LInfR3 X => S (conjLInf u))
    (Ring.inverse_mul_cancel _ hz')
  change lsResolvent hX hR hXsub (-conj z) η ((1 - lsOp hX hR hXsub (-conj z) η) (conjLInf u)) =
    (1 : LInfR3 X →L[ℂ] _) (conjLInf u) at h
  rw [sub_apply, one_apply_eq_self] at h
  rw [hcf, h]

theorem conjLInf_complexPlaneWave (z : ℂ) (θ : R3) :
    conjLInf (complexPlaneWave hX hXsub z θ) = complexPlaneWave hX hXsub (-conj z) θ := by
  apply Lp.ext
  filter_upwards [conjLInf_coeFn (complexPlaneWave hX hXsub z θ),
    (memLp_exp_I_mul_inner hX hXsub z θ).coeFn_toLp,
    (memLp_exp_I_mul_inner hX hXsub (-conj z) θ).coeFn_toLp] with x h1 h2 h3
  rw [h1]
  unfold complexPlaneWave
  rw [h2, h3, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring_nf

theorem conj_farPairing (η : SupportedL2 X hX) (hη : IsRealContrast hX η) (g u : LInfR3 X) :
    conj (farPairing hX hXsub η g u) = farPairing hX hXsub η (conjLInf g) (conjLInf u) := by
  rw [farPairing_apply, farPairing_apply, ← integral_conj]
  refine integral_congr_ae ?_
  filter_upwards [conjLInf_coeFn g, conjLInf_coeFn u, hη] with y h1 h2 h3
  rw [h1, h2, map_mul, map_mul, Complex.conj_eq_iff_im.mpr h3]

/-- **SCHWARZ REFLECTION of the far field:** for a REAL contrast and every `z ∈ Ω(η)`,
`A_∞(-z̄; ω, θ) = conj (A_∞(z; ω, θ))`. -/
theorem complexFarField_neg_conj (η : SupportedL2 X hX) (hη : IsRealContrast hX η) {z : ℂ}
    (hz : z ∈ nonResonantSet hX hR hXsub η) (ω θ : R3) :
    complexFarField hX hR hXsub η (-conj z) ω θ = conj (complexFarField hX hR hXsub η z ω θ) := by
  unfold complexFarField
  rw [map_mul, conj_farPairing hX hXsub η hη, conjLInf_complexPlaneWave,
    ← lsResolvent_neg_conj hX hR hXsub η hη hz, conjLInf_complexPlaneWave]
  congr 1
  simp [map_div₀, map_pow, Complex.conj_ofReal, map_ofNat]

/-- **FULL 90° SECTOR, ZERO BORN SMALLNESS:** `{z | |Re z| ≤ Im z, Im z > 0} ⊆ Ω(σ)` for EVERY
bounded nonnegative (arbitrarily large) real contrast `σ`. -/
theorem sector_subset_nonResonantSet (σ : LInfR3 X)
    (hσ : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ (σ x).re ∧ (σ x).im = 0) :
    {z : ℂ | |z.re| ≤ z.im ∧ 0 < z.im} ⊆
      nonResonantSet hX hR hXsub (lInfToSupportedL2ND hX hR hXsub σ) := by
  rintro z ⟨hsec, him⟩
  rcases lt_trichotomy z.re 0 with hneg | hzero | hpos
  · have hmem : -conj z ∈ nonResonantSet hX hR hXsub (lInfToSupportedL2ND hX hR hXsub σ) := by
      refine rightSector_subset_nonResonantSet hX hR hXsub σ hσ ⟨?_, ?_⟩
      · simp; linarith
      · simp; rw [abs_of_neg hneg] at hsec; linarith
    have := neg_conj_mem_nonResonantSet hX hR hXsub _
      (isRealContrast_lInfToSupportedL2ND hX hR hXsub σ hσ) hmem
    simpa using this
  · have hz : z = Complex.I * (z.im : ℂ) := by
      apply Complex.ext <;> simp [hzero]
    rw [hz]
    exact imagAxis_subset_nonResonantSet hX hR hXsub σ hσ him
  · exact rightSector_subset_nonResonantSet hX hR hXsub σ hσ
      ⟨hpos, by rwa [abs_of_pos hpos] at hsec⟩

end SchwarzReflection

/-! ## Section 9: Real-axis consistency with Step 50 -/

section RealAxis

variable {R : ℝ} {X : Set R3} (hX : MeasurableSet X) (hR : 0 < R)
  (hXsub : X ⊆ Metric.closedBall (0 : R3) R)

theorem complexGreenKernel_ofReal (k : ℝ) (x y : R3) :
    complexGreenKernel (k : ℂ) x y = helmholtzGreen3D k (x - y) := by
  simp only [complexGreenKernel, dampedGreen3D, helmholtzGreen3D, neg_neg]

/-- On the real axis `V_k η` IS the undamped 3D Helmholtz Lippmann–Schwinger operator of main. -/
theorem lsOp_ofReal (k : ℝ) (η : SupportedL2 X hX) :
    lsOp hX hR hXsub (k : ℂ) η = helmholtzVolumeBilin k hX hR hXsub η := by
  rw [helmholtzVolumeBilin_apply]
  ext1 u
  apply Lp.ext
  filter_upwards [lsOp_coeFn hX hR hXsub (k : ℂ) η u, helmholtzVolumeOp_coeFn k hX hR hXsub η u]
    with x h1 h2
  rw [h1, h2, helmholtzVolumeRaw, kernelL2ToLInfRaw]
  push_cast
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [scatteredSourceOp_zero_ae hX η u] with y hy
  rw [hy, complexGreenKernel_ofReal]

theorem complexPlaneWave_ofReal (k : ℝ) (θ : R3) :
    complexPlaneWave hX hXsub (k : ℂ) θ = incidentPlaneWave k θ X := by
  apply Lp.ext
  filter_upwards [(memLp_exp_I_mul_inner hX hXsub (k : ℂ) θ).coeFn_toLp,
    incidentPlaneWave_coeFn k θ X] with x h1 h2
  unfold complexPlaneWave
  rw [h1, h2, planeWaveFun]

/-- **Real-axis consistency:** at every real wavenumber `k`, `A_∞(k; ω, θ)` IS Step 50's nonlinear
far-field kernel `farFieldKernel3D k η ω θ`. -/
theorem complexFarField_ofReal (η : SupportedL2 X hX) (k : ℝ) (ω θ : R3) :
    complexFarField hX hR hXsub η (k : ℂ) ω θ =
      ScatteringMatrixUnitarity3DND.farFieldKernel3D k hX hR hXsub η ω θ := by
  unfold complexFarField lsResolvent ScatteringMatrixUnitarity3DND.farFieldKernel3D
    ScatteringMatrixUnitarity3DND.planeWaveTotalField3D farFieldAmplitude3D
  simp only [lsOp_ofReal, complexPlaneWave_ofReal, farPairing_apply]
  push_cast
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [incidentPlaneWave_coeFn k (-ω) X] with y hy
  rw [hy, planeWaveFun, inner_neg_right]
  push_cast
  ring_nf

end RealAxis

end

end MathlibExt.Analysis.Scattering.ComplexWavenumberAnalyticityAndDispersion3DND
