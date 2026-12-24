/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RoughContrastBoxDuality

/-!
# Boundary-Perturbation Stability of the Far Field for Rough (Discontinuous) Contrast

`norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D` bounds the difference of two
complex-angle far fields by the size `(δ_D, δ_N)` of the difference of their Dirichlet and
normal-Neumann traces on the six faces of `∂Q_L`. It asks for `ContDiff ℝ 2` total fields that
solve the Helmholtz equation pointwise on the box, which (by
`contDiff_two_solution_vanishes_on_interface`) excludes jump contrasts.

This file proves the same bound, with the same constant, for `C¹` total fields solving
`Δu + k² u + k² (1_X η) u = 0` only weakly (`IsWeakHelmholtzOn`) on a `δ`-neighbourhood of the
box, for any `η ∈ L^∞(X)`. The proof runs the rough duality
`farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_weak` in place of the `C²` one; the flux
difference only needs one derivative of the total fields.

## Main results

* `boxBoundaryFluxND_sub_right_of_contDiff_one`: the box flux is additive in a `C¹` second slot.
* `norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_weak`: the stability bound
  `‖A_∞^ℂ(η₁, u₁) - A_∞^ℂ(η₂, u₂)‖ ≤ (3 L² / (2π)) (δ_N + (‖ξ‖/2 + α + β) δ_D) exp((L/2) β)`
  for rough contrast.
* `continuousToLInfR3_eq_contDiffToLInfR3` and
  `norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_of_contDiff_two`: for `C²` fields
  solving the equation pointwise on a neighbourhood of the box, the weak bound gives back the
  `C²` statement verbatim, so the new theorem contains the old one.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.RoughContrastStability

open MeasureTheory FourierTransform Metric Set Filter Topology _root_.InnerProductSpace Laplacian
open scoped ComplexConjugate ENNReal Pointwise RealInnerProductSpace SchwartzMap

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.SuperEwaldWitnesses
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BeurlingAhlforsFUPTomography
open MathlibExt.Analysis.Scattering.FockBeurlingDichotomy
open MathlibExt.Analysis.BeurlingAhlfors
open MathlibExt.Analysis.BeurlingAhlforsSharpBound
open MathlibExt.Analysis.InnerProductSpace.FockBergerCoburn
open MathlibExt.Analysis.InnerProductSpace.BergerCoburnRefutation
open MathlibExt.Analysis.Scattering.BeltramiCGOInversion
open MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography
open scoped ENNReal
open MathlibExt.Analysis.Scattering.RoughContrastBoxDuality

/-- A directional derivative of a `C¹` field is continuous. -/
theorem continuous_dirDeriv_of_contDiff_one {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    (j : Fin d) {f : Rd d → ℂ} (hf : ContDiff ℝ 1 f) : Continuous (dirDeriv b j f) := by
  unfold dirDeriv
  exact (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp (hf.continuous_fderiv one_ne_zero)

/-- **Box flux is additive in a `C¹` second slot.** Only one derivative of `v₁, v₂` enters the
face Wronskians, so `C¹` suffices (the `C²` version is private upstream). -/
theorem boxBoundaryFluxND_sub_right_of_contDiff_one {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (L : ℝ)
    {u v₁ v₂ : Rd (m + 1) → ℂ} (hu : ContDiff ℝ 1 u) (hv₁ : ContDiff ℝ 1 v₁)
    (hv₂ : ContDiff ℝ 1 v₂) :
    boxBoundaryFluxND b L u v₁ - boxBoundaryFluxND b L u v₂ =
      boxBoundaryFluxND b L u (fun x => v₁ x - v₂ x) := by
  unfold boxBoundaryFluxND
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hint : ∀ {v : Rd (m + 1) → ℂ}, ContDiff ℝ 1 v →
      IntegrableOn (boxFaceWronskian b L u v j) (boxCube m L) volume := fun {v} hv => by
    have hsub : boxCube m L ⊆ Set.univ.pi fun _ : Fin m => Set.Icc (-L / 2) (L / 2) :=
      fun y hy i _ => Set.Ioc_subset_Icc_self (hy i (Set.mem_univ i))
    have hc : Continuous (boxFaceWronskian b L u v j) := by
      unfold boxFaceWronskian
      exact (((hu.continuous.comp (continuous_boxPoint b j (L / 2))).mul
          ((continuous_dirDeriv_of_contDiff_one b j hv).comp (continuous_boxPoint b j (L / 2)))).sub
        (((continuous_dirDeriv_of_contDiff_one b j hu).comp (continuous_boxPoint b j (L / 2))).mul
          (hv.continuous.comp (continuous_boxPoint b j (L / 2))))).sub
        (((hu.continuous.comp (continuous_boxPoint b j (-L / 2))).mul
          ((continuous_dirDeriv_of_contDiff_one b j hv).comp
            (continuous_boxPoint b j (-L / 2)))).sub
        (((continuous_dirDeriv_of_contDiff_one b j hu).comp
            (continuous_boxPoint b j (-L / 2))).mul
          (hv.continuous.comp (continuous_boxPoint b j (-L / 2)))))
    exact (hc.continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set hsub
  rw [← integral_sub (hint hv₁) (hint hv₂)]
  refine setIntegral_congr_fun (measurableSet_boxCube m L) fun y _ => ?_
  have hdd : ∀ x : Rd (m + 1),
      dirDeriv b j (fun z => v₁ z - v₂ z) x = dirDeriv b j v₁ x - dirDeriv b j v₂ x := fun x => by
    unfold dirDeriv
    rw [fderiv_fun_sub (hv₁.differentiable one_ne_zero x) (hv₂.differentiable one_ne_zero x)]
    rfl
  unfold boxFaceWronskian
  rw [hdd, hdd]
  ring

/-- The CGO test wave `e^{-i ζ₁ · x}` is bounded by `exp((L/2) β)` on the slab
`|⟪b 2, x⟫| ≤ L/2`. -/
theorem norm_negCgoTestWave3D_le_of_abs_inner (ξ : R3) (k s : ℝ) {L : ℝ} {x : R3}
    (hx : |⟪cgoFrame ξ 2, x⟫| ≤ L / 2) :
    ‖cgoPlaneWaveND (negCVecND (toComplexVec3ND (cgoVec1 ξ k s))) x‖ ≤
      Real.exp ((L / 2) * cgoBeta ξ s) := by
  rw [cgoPlaneWaveND_neg, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have hre : (-Complex.I * evalRND (toComplexVec3ND (cgoVec1 ξ k s)) x).re =
      ⟪(cgoVec1 ξ k s).im, x⟫ := by
    rw [evalRND_toComplexVec3ND]
    unfold evalR
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
      one_mul, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero,
      zero_add, zero_sub, neg_neg]
  rw [hre]
  unfold cgoVec1
  rw [real_inner_smul_left]
  have hβ_nn : 0 ≤ cgoBeta ξ s := Real.sqrt_nonneg _
  calc cgoBeta ξ s * ⟪cgoFrame ξ 2, x⟫
      ≤ cgoBeta ξ s * |⟪cgoFrame ξ 2, x⟫| := mul_le_mul_of_nonneg_left (le_abs_self _) hβ_nn
    _ ≤ cgoBeta ξ s * (L / 2) := mul_le_mul_of_nonneg_left hx hβ_nn
    _ = (L / 2) * cgoBeta ξ s := mul_comm _ _

/-- Each frame coordinate of `ζ₁(ξ, k, s)` is bounded by `‖ξ‖/2 + α + β`. -/
theorem norm_evalR_cgoVec1_frame_le (ξ : R3) (k s : ℝ) (j : Fin 3) :
    ‖evalR (cgoVec1 ξ k s) (cgoFrame ξ j)‖ ≤ ‖ξ‖ / 2 + cgoAlpha k s + cgoBeta ξ s := by
  unfold evalR cgoVec1
  have hre : ‖((⟪(1 / 2 : ℝ) • ξ + cgoAlpha k s • cgoFrame ξ 1, cgoFrame ξ j⟫ : ℝ) : ℂ)‖ ≤
      ‖ξ‖ / 2 + cgoAlpha k s := by
    rw [Complex.norm_real, Real.norm_eq_abs, inner_add_left, real_inner_smul_left,
      real_inner_smul_left]
    have h1 : |(1 / 2 : ℝ) * ⟪ξ, cgoFrame ξ j⟫| ≤ ‖ξ‖ / 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hcs : |⟪ξ, cgoFrame ξ j⟫| ≤ ‖ξ‖ := by
        calc |⟪ξ, cgoFrame ξ j⟫| ≤ ‖ξ‖ * ‖cgoFrame ξ j‖ := abs_real_inner_le_norm _ _
          _ = ‖ξ‖ := by rw [(cgoFrame ξ).orthonormal.1 j, mul_one]
      linarith
    have h2 : |cgoAlpha k s * ⟪cgoFrame ξ 1, cgoFrame ξ j⟫| ≤ cgoAlpha k s := by
      have ha : 0 ≤ cgoAlpha k s := Real.sqrt_nonneg _
      rw [abs_mul, abs_of_nonneg ha]
      have hcs : |⟪cgoFrame ξ 1, cgoFrame ξ j⟫| ≤ 1 := by
        calc |⟪cgoFrame ξ 1, cgoFrame ξ j⟫| ≤ ‖cgoFrame ξ 1‖ * ‖cgoFrame ξ j‖ :=
              abs_real_inner_le_norm _ _
          _ = 1 := by rw [(cgoFrame ξ).orthonormal.1 1, (cgoFrame ξ).orthonormal.1 j, mul_one]
      calc cgoAlpha k s * |⟪cgoFrame ξ 1, cgoFrame ξ j⟫| ≤ cgoAlpha k s * 1 :=
            mul_le_mul_of_nonneg_left hcs ha
        _ = cgoAlpha k s := mul_one _
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have him : ‖Complex.I * ((⟪cgoBeta ξ s • cgoFrame ξ 2, cgoFrame ξ j⟫ : ℝ) : ℂ)‖ ≤
      cgoBeta ξ s := by
    have hb : 0 ≤ cgoBeta ξ s := Real.sqrt_nonneg _
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      real_inner_smul_left, abs_mul, abs_of_nonneg hb]
    have hcs : |⟪cgoFrame ξ 2, cgoFrame ξ j⟫| ≤ 1 := by
      calc |⟪cgoFrame ξ 2, cgoFrame ξ j⟫| ≤ ‖cgoFrame ξ 2‖ * ‖cgoFrame ξ j‖ :=
            abs_real_inner_le_norm _ _
        _ = 1 := by rw [(cgoFrame ξ).orthonormal.1 2, (cgoFrame ξ).orthonormal.1 j, mul_one]
    calc cgoBeta ξ s * |⟪cgoFrame ξ 2, cgoFrame ξ j⟫| ≤ cgoBeta ξ s * 1 :=
          mul_le_mul_of_nonneg_left hcs hb
      _ = cgoBeta ξ s := mul_one _
  calc ‖((⟪(1 / 2 : ℝ) • ξ + cgoAlpha k s • cgoFrame ξ 1, cgoFrame ξ j⟫ : ℝ) : ℂ) +
          Complex.I * ((⟪cgoBeta ξ s • cgoFrame ξ 2, cgoFrame ξ j⟫ : ℝ) : ℂ)‖
      ≤ (‖ξ‖ / 2 + cgoAlpha k s) + cgoBeta ξ s := (norm_add_le _ _).trans (add_le_add hre him)
    _ = ‖ξ‖ / 2 + cgoAlpha k s + cgoBeta ξ s := by ring

/-- **ROUGH-CONTRAST BOUNDARY-PERTURBATION STABILITY.** For two `C¹` total fields solving
`Δu + k² u + k² (1_X η) u = 0` only WEAKLY on a `δ`-neighbourhood of `Q_L(cgoFrame ξ)`, with
`η₁, η₂ ∈ L^∞(X)` (jumps allowed), whose Dirichlet and normal-Neumann traces differ by at most
`(δ_D, δ_N)` on the six faces of `∂Q_L`, the complex-angle far fields satisfy
$$\bigl\|A_\infty^{\mathbb{C}}(\eta_1, u_1) - A_\infty^{\mathbb{C}}(\eta_2, u_2)\bigr\|
  \le \frac{3 L^2}{2 \pi}\,\bigl(\delta_N + (\|\xi\|/2 + \alpha + \beta)\,\delta_D\bigr)\,
    \exp\!\bigl(\tfrac{L}{2}\,\beta(\xi, s)\bigr),$$
the constant of the `C²` law `norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D`. -/
theorem norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_weak {X : Set R3}
    (hX : MeasurableSet X) {R L δ δD δN : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L) (hδ : 0 < δ) {k : ℝ}
    (hk : k ≠ 0) {η₁ η₂ : LInfR3 X} (ξ : R3) {s : ℝ} (hs : 0 < s) {u₁ u₂ : R3 → ℂ}
    (hu₁ : ContDiff ℝ 1 u₁) (hu₂ : ContDiff ℝ 1 u₂)
    (hweak₁ : IsWeakHelmholtzOn (Metric.thickening δ (boxSetND (cgoFrame ξ) L)) k
      (fun x => ((k ^ 2 : ℝ) : ℂ) * contrastExt X η₁ x) u₁)
    (hweak₂ : IsWeakHelmholtzOn (Metric.thickening δ (boxSetND (cgoFrame ξ) L)) k
      (fun x => ((k ^ 2 : ℝ) : ℂ) * contrastExt X η₂ x) u₂)
    (hD : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      ‖u₁ (boxPoint (cgoFrame ξ) j (L / 2) y) - u₂ (boxPoint (cgoFrame ξ) j (L / 2) y)‖ ≤ δD ∧
      ‖u₁ (boxPoint (cgoFrame ξ) j (-L / 2) y) - u₂ (boxPoint (cgoFrame ξ) j (-L / 2) y)‖ ≤ δD)
    (hN : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      ‖dirDeriv (cgoFrame ξ) j (fun x => u₁ x - u₂ x) (boxPoint (cgoFrame ξ) j (L / 2) y)‖ ≤ δN ∧
      ‖dirDeriv (cgoFrame ξ) j (fun x => u₁ x - u₂ x)
          (boxPoint (cgoFrame ξ) j (-L / 2) y)‖ ≤ δN) :
    ‖farFieldComplexExt3D k (lInfToSupportedL2 hX hR hXsub η₁)
        (continuousToLInfR3 hX hXsub hu₁.continuous)
        (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s)) -
      farFieldComplexExt3D k (lInfToSupportedL2 hX hR hXsub η₂)
        (continuousToLInfR3 hX hXsub hu₂.continuous)
        (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s))‖ ≤
      3 * L ^ 2 / (2 * Real.pi) *
        (δN + (‖ξ‖ / 2 + cgoAlpha k s + cgoBeta ξ s) * δD) *
        Real.exp ((L / 2) * cgoBeta ξ s) := by
  have hL : 0 < L := by linarith
  let b := cgoFrame ξ
  let v : R3 → ℂ := cgoPlaneWaveND (negCVecND (toComplexVec3ND (cgoVec1 ξ k s)))
  rw [farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_weak hX hR hXsub hRL hδ hk η₁ ξ hs hu₁
      hweak₁,
    farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_weak hX hR hXsub hRL hδ hk η₂ ξ hs hu₂
      hweak₂]
  have hsub : -((4 * Real.pi : ℝ) : ℂ)⁻¹ * boxBoundaryFluxND b L v u₁ -
      -((4 * Real.pi : ℝ) : ℂ)⁻¹ * boxBoundaryFluxND b L v u₂ =
      -((4 * Real.pi : ℝ) : ℂ)⁻¹ * boxBoundaryFluxND b L v (fun x => u₁ x - u₂ x) := by
    rw [← mul_sub, boxBoundaryFluxND_sub_right_of_contDiff_one b L
      ((contDiff_cgoPlaneWaveND _).of_le (by norm_num)) hu₁ hu₂]
  rw [hsub, norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 4 * Real.pi)]
  let U₀ : ℝ := Real.exp ((L / 2) * cgoBeta ξ s)
  let U₁ : ℝ := (‖ξ‖ / 2 + cgoAlpha k s + cgoBeta ξ s) * Real.exp ((L / 2) * cgoBeta ξ s)
  have hU₀ : 0 ≤ U₀ := (Real.exp_pos _).le
  have hU₁ : 0 ≤ U₁ := by
    have ha : 0 ≤ cgoAlpha k s := Real.sqrt_nonneg _
    have hb : 0 ≤ cgoBeta ξ s := Real.sqrt_nonneg _
    have he : 0 ≤ Real.exp ((L / 2) * cgoBeta ξ s) := (Real.exp_pos _).le
    dsimp only [U₁]
    positivity
  have hcoord : ∀ (j : Fin 3) (y : Fin 2 → ℝ) (t : ℝ), y ∈ boxCube 2 L → |t| ≤ L / 2 →
      |⟪b 2, boxPoint b j t y⟫| ≤ L / 2 := by
    intro j y t hy ht
    refine Fin.succAboveCases j ?_ ?_ (2 : Fin 3)
    · rw [boxPoint_inner_same]; exact ht
    · intro k'
      rw [boxPoint_inner_succAbove]
      have hk' := hy k' (Set.mem_univ k')
      exact abs_le.mpr ⟨by linarith [hk'.1], hk'.2⟩
  have hv₀ : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      ‖v (boxPoint b j (L / 2) y)‖ ≤ U₀ ∧ ‖v (boxPoint b j (-L / 2) y)‖ ≤ U₀ := fun j y hy =>
    ⟨norm_negCgoTestWave3D_le_of_abs_inner ξ k s
        (hcoord j y (L / 2) hy (by rw [abs_of_pos (by linarith : 0 < L / 2)])),
      norm_negCgoTestWave3D_le_of_abs_inner ξ k s
        (hcoord j y (-L / 2) hy (by rw [neg_div, abs_neg, abs_of_pos (by linarith : 0 < L / 2)]))⟩
  have hv₁ : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      ‖dirDeriv b j v (boxPoint b j (L / 2) y)‖ ≤ U₁ ∧
      ‖dirDeriv b j v (boxPoint b j (-L / 2) y)‖ ≤ U₁ := fun j y hy => by
    have hstep : ∀ t : ℝ, |t| ≤ L / 2 → ‖dirDeriv b j v (boxPoint b j t y)‖ ≤ U₁ := fun t ht => by
      dsimp only [v]
      rw [dirDeriv_cgoPlaneWaveND, norm_mul, norm_mul, Complex.norm_I, one_mul,
        evalRND_negCVecND, norm_neg, evalRND_toComplexVec3ND]
      exact mul_le_mul (norm_evalR_cgoVec1_frame_le ξ k s j)
        (norm_negCgoTestWave3D_le_of_abs_inner ξ k s (hcoord j y t hy ht)) (norm_nonneg _) (by
          have ha : 0 ≤ cgoAlpha k s := Real.sqrt_nonneg _
          have hb : 0 ≤ cgoBeta ξ s := Real.sqrt_nonneg _
          positivity)
    exact ⟨hstep (L / 2) (by rw [abs_of_pos (by linarith : 0 < L / 2)]),
      hstep (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (by linarith : 0 < L / 2)])⟩
  have hflux := norm_boxBoundaryFluxND_le b hL hU₀ hU₁ hv₀ hv₁ hD hN
  calc (4 * Real.pi)⁻¹ * ‖boxBoundaryFluxND b L v (fun x => u₁ x - u₂ x)‖
      ≤ (4 * Real.pi)⁻¹ * (2 * ((2 + 1 : ℕ) : ℝ) * L ^ 2 * (U₀ * δN + U₁ * δD)) :=
        mul_le_mul_of_nonneg_left hflux (by positivity)
    _ = 3 * L ^ 2 / (2 * Real.pi) *
          (δN + (‖ξ‖ / 2 + cgoAlpha k s + cgoBeta ξ s) * δD) *
          Real.exp ((L / 2) * cgoBeta ξ s) := by
        dsimp only [U₀, U₁]
        push_cast
        field_simp [Real.pi_pos.ne']
        ring

/-- For a `C²` field the rough `L^∞(X)` restriction is the old one. -/
theorem continuousToLInfR3_eq_contDiffToLInfR3 {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) :
    continuousToLInfR3 hX hXsub hu.continuous = contDiffToLInfR3 hX hXsub hu := by
  unfold continuousToLInfR3 contDiffToLInfR3
  rfl

/-- **The weak law contains the `C²` law.** For `C²` fields solving the equation pointwise on a
`δ`-neighbourhood of the box, `norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_weak`
yields the conclusion of `norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D` verbatim. -/
theorem norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_of_contDiff_two {X : Set R3}
    (hX : MeasurableSet X) {R L δ δD δN : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L) (hδ : 0 < δ) {k : ℝ}
    (hk : k ≠ 0) {η₁ η₂ : LInfR3 X} (ξ : R3) {s : ℝ} (hs : 0 < s) {u₁ u₂ : R3 → ℂ}
    (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂)
    (hpde₁ : ∀ x ∈ Metric.thickening δ (boxSetND (cgoFrame ξ) L),
      laplacian u₁ x + (k : ℂ) ^ 2 * u₁ x + (((k ^ 2 : ℝ) : ℂ) * contrastExt X η₁ x) * u₁ x = 0)
    (hpde₂ : ∀ x ∈ Metric.thickening δ (boxSetND (cgoFrame ξ) L),
      laplacian u₂ x + (k : ℂ) ^ 2 * u₂ x + (((k ^ 2 : ℝ) : ℂ) * contrastExt X η₂ x) * u₂ x = 0)
    (hD : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      ‖u₁ (boxPoint (cgoFrame ξ) j (L / 2) y) - u₂ (boxPoint (cgoFrame ξ) j (L / 2) y)‖ ≤ δD ∧
      ‖u₁ (boxPoint (cgoFrame ξ) j (-L / 2) y) - u₂ (boxPoint (cgoFrame ξ) j (-L / 2) y)‖ ≤ δD)
    (hN : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      ‖dirDeriv (cgoFrame ξ) j (fun x => u₁ x - u₂ x) (boxPoint (cgoFrame ξ) j (L / 2) y)‖ ≤ δN ∧
      ‖dirDeriv (cgoFrame ξ) j (fun x => u₁ x - u₂ x)
          (boxPoint (cgoFrame ξ) j (-L / 2) y)‖ ≤ δN) :
    ‖farFieldComplexExt3D k (lInfToSupportedL2 hX hR hXsub η₁) (contDiffToLInfR3 hX hXsub hu₁)
        (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s)) -
      farFieldComplexExt3D k (lInfToSupportedL2 hX hR hXsub η₂) (contDiffToLInfR3 hX hXsub hu₂)
        (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s))‖ ≤
      3 * L ^ 2 / (2 * Real.pi) *
        (δN + (‖ξ‖ / 2 + cgoAlpha k s + cgoBeta ξ s) * δD) *
        Real.exp ((L / 2) * cgoBeta ξ s) := by
  rw [← continuousToLInfR3_eq_contDiffToLInfR3 hX hXsub hu₁,
    ← continuousToLInfR3_eq_contDiffToLInfR3 hX hXsub hu₂]
  exact norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_weak hX hR hXsub hRL hδ hk ξ hs
    (hu₁.of_le (by norm_num)) (hu₂.of_le (by norm_num))
    (isWeakHelmholtzOn_of_contDiff_two hu₁ hpde₁) (isWeakHelmholtzOn_of_contDiff_two hu₂ hpde₂)
    hD hN

end MathlibExt.Analysis.Scattering.RoughContrastStability
