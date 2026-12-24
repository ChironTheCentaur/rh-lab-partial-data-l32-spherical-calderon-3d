/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D

/-!
# Weighted `L²(B_Ξ)` admissibility for the noisy 3D reconstruction (rung AF1a)

`NoisyReconstructionRate3D`, `NoisyReconstructionAdmissible3D` and `NoisyReconstructionChoice3D`
(NS-4, NS-5a, NS-5c) select the approximate solution `g` of the noisy truncated `h`-equation in
an `L^∞(B_Ξ)` class: `|g_i| ≤ G` and `|r_j| ≤ ε` pointwise on the face ball `B_Ξ = {|ξ| ≤ Ξ}`.
Hilbert-space regularisation (Tikhonov, CGNR; rung AF1b) gives `g` with `L²` bounds only. This
file runs the whole error chain for an `L²` class.

## Which `L²`: the face-weighted space `L²(B_Ξ, w_i dξ)`

The face densities `K_i` enter every estimate through `w_i(ξ) = |K_i(ξ)| e^{2R t(ξ)}`,
`t(ξ) = √(4π²|ξ|² - k²)`. Upstream proves `w_i ∈ L¹(ℝ²)` (`faceK_integrable`;
`faceMass = Σᵢ ∫ w_i`) and the majorant `w_i ≤ Aᵢ B_d(|ξ|) + Bᵢ c_d B_{d/2}(|ξ|)`
(`norm_faceK_mul_exp_le`), `B_d(ρ) = e^{-d t}/(2√|4π²ρ² - k²|)`. This majorant has an
inverse-square-root singularity on the Ewald circle `|ξ| = k/2π` (the `1/(2t)` factor of the
angular spectrum), so its square is not integrable there. Nothing upstream bounds
`‖K_i‖_{L^∞}` or `‖K_i‖_{L²(B_Ξ)}`, so the Lebesgue pairing `|∫ K_i f| ≤ ‖K_i‖_{L²} ‖f‖_{L²}` is
not available. The error functionals `f ↦ ∫_{B_Ξ} w_i |f|` are continuous on the weighted space
`L²(B_Ξ, w_i dξ)`, by weighted Cauchy–Schwarz
`∫_{B_Ξ} w_i |f| ≤ (∫_{B_Ξ} w_i)^{1/2} (∫_{B_Ξ} w_i |f|²)^{1/2}`; the weight mass
`∫_{B_Ξ} w_i ≤ m_i = ∫ w_i` plays the role of `|B_Ξ| = πΞ²`. The admissible class is stated in
that space.

## Main results

* `integral_mul_abs_le_of_sq`: weighted Cauchy–Schwarz, `∫ w|φ| ≤ c m` from `∫ w ≤ m` and
  `∫ w φ² ≤ c² m`.
* `NoisyAdmissibleL2`: measurable `g`, `∫_{B_Ξ} w_i |g_i|² ≤ G² m_i`, the equation and value
  integrals exist, and the residual is dominated by a measurable `ρb` with
  `∫_{B_Ξ} w_j ρb_j² ≤ ε² m_j`. `noisyReconL2`, `dataReconL2`: the reconstruction over this class.
* `noisyAdmissibleL2_of_noisyAdmissible` (`L^∞ ⊆ L²_w` with the same `G, ε`) and
  `noisyAdmissibleL2_hSol`: the true `h` is weighted-`L²` admissible.
* The NS-3a chain under weighted `L¹` bounds, with no pointwise bound on `g`:
  `integrable_truncIntegrand_of_weighted`, `wavePair_truncTransfer_of_weighted`,
  `norm_novikovDefect_truncTransfer_le_weighted`, `weighted_hSol_truncTransfer_sub_le`,
  `norm_truncTransfer_le_weighted`, `norm_truncValue_sub_le_weighted`.
* `norm_cgoTransform_sub_le_of_truncHEquation_L2`: the explicit NS-3a bound for weighted-`L²`
  solutions, with the same constants as the `L^∞` bound.
* `norm_dataReconL2_sub_fourier_le`, `norm_dataReconL2_sub_fourier_le_uncond`: the same
  `reconErrBound` as NS-4 and NS-5a. `norm_dataReconL2_sub_fourier_le_omega`: the error is at most
  `ω(δ)` at the NS-5c choice. `tendsto_dataReconL2_sub_fourier`: the error tends to `0` as
  `δ → 0⁺` (`a > 10R`).

## Scope

The rate is the NS-5c `ω(δ)` verbatim: the weighted-`L²` class contains the `L^∞` class and loses
nothing. The Lebesgue space `L²(B_Ξ, dξ)` is not used: with the upstream bounds on `K_i` it does
not control the reconstruction error. As in `NoisyAdmissible`, the class keeps the
integrability of the equation and value integrals as hypotheses.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D

open MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace Laplacian FourierTransform

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D
open MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D
open MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D
open MathlibExt.Analysis.Scattering.NovikovFarFieldExplicitWeights3D
open MathlibExt.Analysis.Scattering.NovikovExplicitWeightsDecomposition3D
open MathlibExt.Analysis.Scattering.YukawaAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzVolumeNearFieldBound
open MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D
open MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D
open MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D
open MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D
open MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D
open MathlibExt.Analysis.Scattering.NovikovHEquation3D
open MathlibExt.Analysis.Scattering.NoisyDataPair3D
open MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D
open MathlibExt.Analysis.Scattering.NoisyHEquationInverseBound3D
open MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D
open MathlibExt.Analysis.Scattering.ExplicitResolventBound3D
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
open MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D
open MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D
open MathlibExt.Analysis.Scattering.NoisyFaceConstantsExplicit3D
open MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D

variable {X : Set R3}

/-! ### Section 1: weighted Cauchy–Schwarz -/

section CauchySchwarz

/-- `x ≤ (c + t) m` for every `t > 0` gives `x ≤ c m` (`m ≥ 0`). -/
theorem le_mul_of_forall_add_mul {x c m : ℝ} (hm : 0 ≤ m) (h : ∀ t > 0, x ≤ (c + t) * m) :
    x ≤ c * m := by
  refine le_of_forall_pos_le_add fun e he => ?_
  have h1 := h (e / (m + 1)) (by positivity)
  have h2 : e / (m + 1) * m ≤ e := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have e1 : (c + e / (m + 1)) * m = c * m + e / (m + 1) * m := by ring
  linarith

/-- **Weighted Cauchy–Schwarz.** If `w ≥ 0` is integrable, `∫ w ≤ m` and `∫ w φ² ≤ c² m`
(`c ≥ 0`), then `w |φ|` is integrable and `∫ w |φ| ≤ c m`. -/
theorem integral_mul_abs_le_of_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w φ : α → ℝ} (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x) (hw : Integrable w μ)
    (hφ : AEStronglyMeasurable φ μ) (hwφ : Integrable (fun x => w x * φ x ^ 2) μ) {c m : ℝ}
    (hc : 0 ≤ c) (hwm : ∫ x, w x ∂μ ≤ m) (hφm : ∫ x, w x * φ x ^ 2 ∂μ ≤ c ^ 2 * m) :
    Integrable (fun x => w x * |φ x|) μ ∧ ∫ x, w x * |φ x| ∂μ ≤ c * m := by
  have hint : Integrable (fun x => w x * |φ x|) μ := by
    refine ((hw.add hwφ).div_const 2).mono'
      (hw.1.mul (continuous_abs.comp_aestronglyMeasurable hφ)) ?_
    filter_upwards [hw0] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hx]
    have h1 : |φ x| ≤ (1 + φ x ^ 2) / 2 := by
      nlinarith [sq_abs (φ x), sq_nonneg (|φ x| - 1)]
    calc w x * |φ x| ≤ w x * ((1 + φ x ^ 2) / 2) := mul_le_mul_of_nonneg_left h1 hx
      _ = (w x + w x * φ x ^ 2) / 2 := by ring
  refine ⟨hint, ?_⟩
  have hm : 0 ≤ m := (integral_nonneg_of_ae hw0).trans hwm
  refine le_mul_of_forall_add_mul hm fun t ht => ?_
  obtain ⟨u, hu⟩ : ∃ u, u = c + t := ⟨_, rfl⟩
  rw [← hu]
  have hu0 : 0 < u := by rw [hu]; positivity
  have hune : u ≠ 0 := hu0.ne'
  have hpt : ∀ᵐ x ∂μ, w x * |φ x| ≤ (u * w x + w x * φ x ^ 2 / u) / 2 := by
    filter_upwards [hw0] with x hx
    have h1 : 2 * u * |φ x| ≤ u ^ 2 + φ x ^ 2 := by
      nlinarith [sq_abs (φ x), sq_nonneg (u - |φ x|)]
    have h2 : w x * (2 * u * |φ x|) ≤ w x * (u ^ 2 + φ x ^ 2) :=
      mul_le_mul_of_nonneg_left h1 hx
    have e1 : (u * w x + w x * φ x ^ 2 / u) / 2 = w x * (u ^ 2 + φ x ^ 2) / (2 * u) := by
      field_simp
    have e2 : w x * |φ x| = w x * (2 * u * |φ x|) / (2 * u) := by
      field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right h2 (by positivity)
  have hmaj : Integrable (fun x => (u * w x + w x * φ x ^ 2 / u) / 2) μ :=
    ((hw.const_mul u).add (hwφ.div_const u)).div_const 2
  have hI := integral_mono_ae hint hmaj hpt
  rw [integral_div, integral_add (hw.const_mul u) (hwφ.div_const u), integral_const_mul,
    integral_div] at hI
  have hcu : c ^ 2 ≤ u ^ 2 := by rw [hu]; nlinarith
  have h3 : (∫ x, w x * φ x ^ 2 ∂μ) / u ≤ u ^ 2 * m / u :=
    div_le_div_of_nonneg_right (hφm.trans (mul_le_mul_of_nonneg_right hcu hm)) hu0.le
  have h4 : u * ∫ x, w x ∂μ ≤ u * m := mul_le_mul_of_nonneg_left hwm hu0.le
  have e3 : u ^ 2 * m / u = u * m := by field_simp
  linarith

/-- **Weighted `L² → L¹` on a set.** If `w ≥ 0` is integrable on `ℝ²`, and on `s`
`∫_s w φ² ≤ c² ∫ w`, then `∫_s w |φ| ≤ c ∫ w` (and the integrand is integrable on `s`). -/
theorem setIntegral_mul_abs_le_of_sq {w φ : R2 → ℝ} {s : Set R2} (hw0 : ∀ ξ, 0 ≤ w ξ)
    (hw : Integrable w) (hφ : AEStronglyMeasurable φ ((volume : Measure R2).restrict s))
    (hwφ : IntegrableOn (fun ξ => w ξ * φ ξ ^ 2) s) {c : ℝ} (hc : 0 ≤ c)
    (hφc : ∫ ξ in s, w ξ * φ ξ ^ 2 ≤ c ^ 2 * ∫ ξ, w ξ) :
    IntegrableOn (fun ξ => w ξ * |φ ξ|) s ∧ ∫ ξ in s, w ξ * |φ ξ| ≤ c * ∫ ξ, w ξ :=
  integral_mul_abs_le_of_sq (Eventually.of_forall hw0) hw.integrableOn hφ hwφ hc
    (setIntegral_le_integral hw (Eventually.of_forall hw0)) hφc

/-- The same for `φ = |f|`, `f` complex valued. -/
theorem setIntegral_mul_norm_le_of_sq {w : R2 → ℝ} {f : R2 → ℂ} {s : Set R2}
    (hw0 : ∀ ξ, 0 ≤ w ξ) (hw : Integrable w) (hf : AEStronglyMeasurable f volume)
    (hwf : IntegrableOn (fun ξ => w ξ * ‖f ξ‖ ^ 2) s) {c : ℝ} (hc : 0 ≤ c)
    (hfc : ∫ ξ in s, w ξ * ‖f ξ‖ ^ 2 ≤ c ^ 2 * ∫ ξ, w ξ) :
    IntegrableOn (fun ξ => w ξ * ‖f ξ‖) s ∧ ∫ ξ in s, w ξ * ‖f ξ‖ ≤ c * ∫ ξ, w ξ := by
  have := setIntegral_mul_abs_le_of_sq hw0 hw hf.norm.restrict hwf hc hfc
  simpa only [abs_norm] using this

end CauchySchwarz

/-! ### Section 2: the face weights and the weighted `L²` admissible class -/

section Weights

/-- **The face weight** `w_i(ξ) = |K_i(ξ)| e^{2R t(ξ)}`, `t(ξ) = √(4π²|ξ|² - k²)`. -/
def faceWeight (k R : ℝ) (K : Fin 6 → R2 → ℂ) (i : Fin 6) (ξ : R2) : ℝ :=
  ‖K i ξ‖ * Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))

/-- **The face weight mass** `m_i = ∫_{ℝ²} w_i`; for the face densities `Σᵢ m_i = faceMass`. -/
def faceWeightMass (k R : ℝ) (K : Fin 6 → R2 → ℂ) (i : Fin 6) : ℝ :=
  ∫ ξ : R2, faceWeight k R K i ξ

theorem faceWeight_nonneg (k R : ℝ) (K : Fin 6 → R2 → ℂ) (i : Fin 6) (ξ : R2) :
    0 ≤ faceWeight k R K i ξ :=
  mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

theorem faceWeightMass_nonneg (k R : ℝ) (K : Fin 6 → R2 → ℂ) (i : Fin 6) :
    0 ≤ faceWeightMass k R K i :=
  integral_nonneg fun ξ => faceWeight_nonneg k R K i ξ

theorem one_le_exp_two_mul {R : ℝ} (hR : 0 ≤ R) (k : ℝ) (ξ : R2) :
    1 ≤ Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) :=
  Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two hR) (Real.sqrt_nonneg _))

/-- `|K_i| ≤ w_i` (`R ≥ 0`). -/
theorem norm_le_faceWeight {R : ℝ} (hR : 0 ≤ R) (k : ℝ) (K : Fin 6 → R2 → ℂ) (i : Fin 6)
    (ξ : R2) : ‖K i ξ‖ ≤ faceWeight k R K i ξ :=
  le_mul_of_one_le_right (norm_nonneg _) (one_le_exp_two_mul hR k ξ)

theorem continuous_exp_two_mul (k R : ℝ) :
    Continuous fun ξ : R2 => Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) :=
  by fun_prop

theorem aestronglyMeasurable_faceWeight (k R : ℝ) {K : Fin 6 → R2 → ℂ} {i : Fin 6}
    (hK : AEStronglyMeasurable (K i) volume) :
    AEStronglyMeasurable (faceWeight k R K i) volume :=
  hK.norm.mul (continuous_exp_two_mul k R).aestronglyMeasurable

variable {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}

/-- For the face densities the weight masses add up to the face mass. -/
theorem sum_faceWeightMass_faceK (k a R : ℝ) (h : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) (χ : R3 → ℂ) :
    ∑ i : Fin 6, faceWeightMass k R (fun i => faceK k a i h hL χ) i = faceMass k a R h hL χ :=
  rfl

theorem integrable_faceWeight_faceK {k : ℝ} (hk : 0 < k) (h : FaddeevAdmissible ζ b c)
    {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r)
    {a R : ℝ} (hR : 0 ≤ R) (hRa : 2 * R < a) (i : Fin 6) :
    Integrable (faceWeight k R (fun i => faceK k a i h hL χ) i) :=
  (faceK_integrable hk h hL hr hrL hχ hχc hχs hR hRa i).2

end Weights


/-! ### Section 3: the truncated transfer under weighted `L¹` bounds -/

section Transfer

variable {R : ℝ} {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}

theorem norm_ofReal_kSq (k : ℝ) : ‖(((k ^ 2 : ℝ) : ℂ))‖ = k ^ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

/-- The truncated face integrands are Bochner integrable as soon as `w_i |g_i|` is integrable
on the ball (no pointwise bound on `g`). -/
theorem integrable_truncIntegrand_of_weighted {k : ℝ} (hk : 0 < k)
    (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hRa : 2 * R < a) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (Ξ : ℝ) {g : Fin 6 → R2 → ℂ}
    (hgm : ∀ i, AEStronglyMeasurable (g i) volume)
    (hgw : ∀ i, IntegrableOn (fun ξ => faceWeight k R (fun i => faceK k a i h hL χ) i ξ *
      ‖g i ξ‖) (closedBall (0 : R2) Ξ)) (i : Fin 6) :
    Integrable (truncIntegrand k a h hL χ hX hXsub Ξ g i) := by
  have hK := faceK_integrable hk h hL hr hrL hχ hχc hχs hR.le hRa i
  refine (integrable_indicator_iff measurableSet_closedBall).mpr ?_
  have hmeas : AEStronglyMeasurable (fun ξ => (faceK k a i h hL χ ξ * (((k ^ 2 : ℝ) : ℂ) *
      g i ξ)) • cgoPlaneWaveL2 (faceVec k (faceIso i) ξ) hX hXsub) volume :=
    (hK.1.mul (aestronglyMeasurable_const.mul (hgm i))).smul
      (continuous_cgoPlaneWaveL2_comp hX hXsub
        (continuous_faceVec_wave k (faceIso i))).aestronglyMeasurable
  refine ((hgw i).mul_const (k ^ 2 * sqrtVol X)).mono' hmeas.restrict ?_
  filter_upwards with ξ
  have h1 := norm_cgoPlaneWaveL2_faceVec_le hX hXsub k (faceIso i) ξ
  have h2 := exp_le_exp_two hR.le k ξ
  have hsv := sqrtVol_nonneg X
  rw [norm_smul, norm_mul, norm_mul, norm_ofReal_kSq]
  simp only [faceWeight]
  calc ‖faceK k a i h hL χ ξ‖ * (k ^ 2 * ‖g i ξ‖) *
        ‖cgoPlaneWaveL2 (faceVec k (faceIso i) ξ) hX hXsub‖
      ≤ ‖faceK k a i h hL χ ξ‖ * (k ^ 2 * ‖g i ξ‖) *
          (sqrtVol X * Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2.1 hsv))
          (by positivity)
    _ = _ := by ring

/-- **Pairings of the truncated transfer** for a weighted-`L¹` `g`. -/
theorem wavePair_truncTransfer_of_weighted {k : ℝ} (hk : 0 < k) (h : FaddeevAdmissible ζ b c)
    {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r)
    {a : ℝ} (hRa : 2 * R < a) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (Ξ : ℝ) {g : Fin 6 → R2 → ℂ} (hgm : ∀ i, AEStronglyMeasurable (g i) volume)
    (hgw : ∀ i, IntegrableOn (fun ξ => faceWeight k R (fun i => faceK k a i h hL χ) i ξ *
      ‖g i ξ‖) (closedBall (0 : R2) Ξ)) (μ' : ComplexVec3) :
    wavePair k hX hR hXsub η μ' (truncTransfer k a h hL χ hX hXsub Ξ g) =
      cwPair k hX hR hXsub η μ' ζ + ∑ i : Fin 6, ∫ ξ in closedBall (0 : R2) Ξ,
        faceK k a i h hL χ ξ * (cwPair k hX hR hXsub η μ' (faceVec k (faceIso i) ξ) *
          (((k ^ 2 : ℝ) : ℂ) * g i ξ)) := by
  rw [wavePair_eq_pairFun hX hR hXsub η hunit, truncTransfer, map_add, map_sum, cwPair,
    wavePair_eq_pairFun hX hR hXsub η hunit]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ContinuousLinearMap.integral_comp_comm _ (integrable_truncIntegrand_of_weighted hk h hL
    hr hrL hχ hχc hχs hRa hX hR hXsub Ξ hgm hgw i), ← integral_indicator measurableSet_closedBall]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  by_cases hξ : ξ ∈ closedBall (0 : R2) Ξ
  · simp only [truncIntegrand, indicator_of_mem hξ, map_smul, smul_eq_mul, cwPair,
      wavePair_eq_pairFun hX hR hXsub η hunit]
    ring
  · simp only [truncIntegrand, indicator_of_notMem hξ, map_zero]

/-- `|K_i| |⟨u, e^{iμᵢ}⟩| k² |f| ≤ ‖u‖ |X|^{1/2} k² w_i |f|`. -/
theorem norm_faceTerm_le_weight {k : ℝ} (hX : MeasurableSet X) (hR : 0 ≤ R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (a : ℝ) (h : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) (χ : R3 → ℂ) (u : L2X X) (f : Fin 6 → R2 → ℂ) (i : Fin 6) (ξ : R2) :
    ‖faceTerm k a h hL χ hX hXsub u f i ξ‖ ≤ ‖u‖ * sqrtVol X * k ^ 2 *
      (faceWeight k R (fun i => faceK k a i h hL χ) i ξ * ‖f i ξ‖) := by
  refine (norm_faceTerm_le hX hXsub a h hL χ u f i ξ).trans ?_
  have h2 := exp_le_exp_two hR k ξ
  have hK0 := norm_nonneg (faceK k a i h hL χ ξ)
  have hu := norm_nonneg u
  have hsv := sqrtVol_nonneg X
  have := norm_nonneg (f i ξ)
  have key : ‖u‖ * (sqrtVol X * Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) ≤
      ‖u‖ * (sqrtVol X * Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2.1 hsv) hu
  simp only [faceWeight]
  calc _ ≤ ‖faceK k a i h hL χ ξ‖ * ((‖u‖ * (sqrtVol X *
          Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)))) *
            (k ^ 2 * ‖f i ξ‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right key (by positivity)) hK0
    _ = _ := by ring

theorem integrableOn_faceTerm_of_weighted {k : ℝ} (hk : 0 < k) (h : FaddeevAdmissible ζ b c)
    {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r)
    {a : ℝ} (hRa : 2 * R < a) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (u : L2X X) {s : Set R2} {f : Fin 6 → R2 → ℂ}
    (i : Fin 6) (hfm : AEStronglyMeasurable (f i) volume)
    (hfw : IntegrableOn (fun ξ => faceWeight k R (fun i => faceK k a i h hL χ) i ξ * ‖f i ξ‖)
      s) :
    IntegrableOn (faceTerm k a h hL χ hX hXsub u f i) s :=
  (hfw.const_mul (‖u‖ * sqrtVol X * k ^ 2)).mono'
    (aestronglyMeasurable_faceTerm hk h hL hr hrL hχ hχc hχs hR.le hRa hX hXsub u i hfm).restrict
    (Eventually.of_forall fun ξ => norm_faceTerm_le_weight hX hR.le hXsub a h hL χ u f i ξ)

/-- **Ball term, weighted:** `|∫_s K_i ⟨u, e^{iμᵢ}⟩ k² f_i| ≤ ‖u‖ |X|^{1/2} k² ∫_s w_i |f_i|`. -/
theorem norm_setIntegral_faceTerm_le_weighted {k : ℝ} (hX : MeasurableSet X) (hR : 0 ≤ R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (a : ℝ) (h : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) (χ : R3 → ℂ) (u : L2X X) (s : Set R2) {f : Fin 6 → R2 → ℂ} (i : Fin 6)
    (hfw : IntegrableOn (fun ξ => faceWeight k R (fun i => faceK k a i h hL χ) i ξ * ‖f i ξ‖)
      s) :
    ‖∫ ξ in s, faceTerm k a h hL χ hX hXsub u f i ξ‖ ≤
      ‖u‖ * sqrtVol X * k ^ 2 *
        ∫ ξ in s, faceWeight k R (fun i => faceK k a i h hL χ) i ξ * ‖f i ξ‖ := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (hfw.const_mul _)
    (Eventually.of_forall fun ξ => norm_faceTerm_le_weight hX hR hXsub a h hL χ u f i ξ)

/-- **Residual identity** for a weighted-`L¹` `g`. -/
theorem inner_novikovDefect_truncTransfer_of_weighted {k : ℝ} (hk : 0 < k)
    (hζ : cdot ζ ζ = (k : ℂ) ^ 2) (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L)
    (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r)
    {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (Ξ : ℝ)
    {g : Fin 6 → R2 → ℂ} (hgm : ∀ i, AEStronglyMeasurable (g i) volume)
    (hgw : ∀ i, IntegrableOn (fun ξ => faceWeight k R (fun i => faceK k a i h hL χ) i ξ *
      ‖g i ξ‖) (closedBall (0 : R2) Ξ)) (u : L2X X) :
    inner ℂ u (novikovDefect k hX hR hXsub η h hL hRL (truncTransfer k a h hL χ hX hXsub Ξ g)) =
      ∑ i : Fin 6, (∫ ξ in closedBall (0 : R2) Ξ, faceTerm k a h hL χ hX hXsub u g i ξ) -
      ∑ i : Fin 6, ∫ ξ : R2, faceTerm k a h hL χ hX hXsub u
        (hSol k hX hR hXsub η (truncTransfer k a h hL χ hX hXsub Ξ g)) i ξ := by
  have hRL2 : 2 * R < L := by linarith
  set V := truncTransfer k a h hL χ hX hXsub Ξ g with hVdef
  set Q := novikovQL2 k hX hR hXsub η h hL hRL2 (memLp_physTotal k hX hR hXsub η V)
  have hVe : V - cgoPlaneWaveL2 ζ hX hXsub =
      ∑ i : Fin 6, ∫ ξ : R2, truncIntegrand k a h hL χ hX hXsub Ξ g i ξ := by
    rw [hVdef, truncTransfer]
    abel
  have hD : novikovDefect k hX hR hXsub η h hL hRL V =
      (∑ i : Fin 6, ∫ ξ : R2, truncIntegrand k a h hL χ hX hXsub Ξ g i ξ) - Q := by
    rw [novikovDefect, hVe]
  rw [hD, inner_sub_right, inner_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_inner (integrable_truncIntegrand_of_weighted hk h hL hr hrL hχ hχc hχs hRa hX
      hR hXsub Ξ hgm hgw i) u, ← integral_indicator measurableSet_closedBall]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    by_cases hξ : ξ ∈ closedBall (0 : R2) Ξ
    · simp only [truncIntegrand, indicator_of_mem hξ, inner_smul_right, faceTerm]
      ring
    · simp only [truncIntegrand, indicator_of_notMem hξ, inner_zero_right]
  · rw [inner_L2X_eq u Q,
      integral_congr_ae ((novikovQL2_ae k hX hR hXsub η h hL hRL2
        (memLp_physTotal k hX hR hXsub η V)).mono fun x hx =>
          congrArg (fun z => conj (u x) * z) hx),
      integral_conj_mul_novikovQ_eq hk hζ h hL hRL hr hrL hχ hχc hχs hχa hRa hX hR hXsub η
        (memLp_physTotal k hX hR hXsub η V) u]
    refine Finset.sum_congr rfl fun i _ =>
      integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [faceTerm]
    rw [integral_faceWave_neg_mul hX hR hXsub η, ← hSol,
      ← inner_cgoPlaneWaveL2_faceVec hX hXsub u]

/-- The residual identity, split into the ball term with `g - hSol V` and the tails. -/
theorem inner_novikovDefect_truncTransfer_split_of_weighted {k : ℝ} (hk : 0 < k)
    (hζ : cdot ζ ζ = (k : ℂ) ^ 2) (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L)
    (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r)
    {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (Ξ : ℝ) {g : Fin 6 → R2 → ℂ} (hgm : ∀ i, AEStronglyMeasurable (g i) volume)
    (hgw : ∀ i, IntegrableOn (fun ξ => faceWeight k R (fun i => faceK k a i h hL χ) i ξ *
      ‖g i ξ‖) (closedBall (0 : R2) Ξ)) (u : L2X X) :
    inner ℂ u (novikovDefect k hX hR hXsub η h hL hRL (truncTransfer k a h hL χ hX hXsub Ξ g)) =
      ∑ i : Fin 6, ((∫ ξ in closedBall (0 : R2) Ξ, faceTerm k a h hL χ hX hXsub u
          (g - hSol k hX hR hXsub η (truncTransfer k a h hL χ hX hXsub Ξ g)) i ξ) -
        ((∫ ξ : R2, faceTerm k a h hL χ hX hXsub u
            (hSol k hX hR hXsub η (truncTransfer k a h hL χ hX hXsub Ξ g)) i ξ) -
          ∫ ξ in closedBall (0 : R2) Ξ, faceTerm k a h hL χ hX hXsub u
            (hSol k hX hR hXsub η (truncTransfer k a h hL χ hX hXsub Ξ g)) i ξ)) := by
  rw [inner_novikovDefect_truncTransfer_of_weighted hk hζ h hL hRL hr hrL hχ hχc hχs hχa hRa hX
    hR hXsub η Ξ hgm hgw u, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (∫ ξ in closedBall (0 : R2) Ξ, faceTerm k a h hL χ hX hXsub u
      (g - hSol k hX hR hXsub η (truncTransfer k a h hL χ hX hXsub Ξ g)) i ξ) =
      (∫ ξ in closedBall (0 : R2) Ξ, faceTerm k a h hL χ hX hXsub u g i ξ) -
        ∫ ξ in closedBall (0 : R2) Ξ, faceTerm k a h hL χ hX hXsub u
          (hSol k hX hR hXsub η (truncTransfer k a h hL χ hX hXsub Ξ g)) i ξ := by
    rw [← integral_sub (integrableOn_faceTerm_of_weighted hk h hL hr hrL hχ hχc hχs hRa hX hR
      hXsub u i (hgm i) (hgw i)) (integrable_faceTerm_hSol hk h hL hr hrL hχ hχc hχs hRa hX hR
        hXsub η hunit u _ i).integrableOn]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [faceTerm, Pi.sub_apply]
    ring
  rw [e]
  ring

/-- **RESIDUAL BOUND, weighted.** If `∫_{|ξ|≤Ξ} w_i |g_i - hSol(W_Ξ g)_i| ≤ D m_i` for every
face (`m_i = ∫ w_i`), `Ξ ≥ k/π`, then the Novikov residual of `W_Ξ(g)` satisfies the NS-3a bound
`‖E‖ ≤ k² |X|^{1/2} (D · faceMass + ‖P‖ |X|^{1/2} ‖U₀ W_Ξ g‖ · faceTail Ξ)`. -/
theorem norm_novikovDefect_truncTransfer_le_weighted {k : ℝ} (hk : 0 < k)
    (hζ : cdot ζ ζ = (k : ℂ) ^ 2) (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L)
    (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r)
    {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    {Ξ : ℝ} (hΞ : k / Real.pi ≤ Ξ) {g : Fin 6 → R2 → ℂ}
    (hgm : ∀ i, AEStronglyMeasurable (g i) volume)
    (hgw : ∀ i, IntegrableOn (fun ξ => faceWeight k R (fun i => faceK k a i h hL χ) i ξ *
      ‖g i ξ‖) (closedBall (0 : R2) Ξ)) {D : ℝ} (hD0 : 0 ≤ D)
    (hDw : ∀ i, IntegrableOn (fun ξ => faceWeight k R (fun i => faceK k a i h hL χ) i ξ *
      ‖g i ξ - hSol k hX hR hXsub η (truncTransfer k a h hL χ hX hXsub Ξ g) i ξ‖)
        (closedBall (0 : R2) Ξ))
    (hD : ∀ i, ∫ ξ in closedBall (0 : R2) Ξ,
      faceWeight k R (fun i => faceK k a i h hL χ) i ξ *
        ‖g i ξ - hSol k hX hR hXsub η (truncTransfer k a h hL χ hX hXsub Ξ g) i ξ‖ ≤
          D * faceWeightMass k R (fun i => faceK k a i h hL χ) i) :
    ‖novikovDefect k hX hR hXsub η h hL hRL (truncTransfer k a h hL χ hX hXsub Ξ g)‖ ≤
      k ^ 2 * sqrtVol X * (D * faceMass k a R h hL χ + ‖pairCLM η‖ * sqrtVol X *
        ‖physTotalCLM k hX hR hXsub η hunit (truncTransfer k a h hL χ hX hXsub Ξ g)‖ *
          faceTail k a R h hL χ Ξ) := by
  obtain ⟨V, hV⟩ : ∃ V, V = truncTransfer k a h hL χ hX hXsub Ξ g := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = novikovDefect k hX hR hXsub η h hL hRL V := ⟨_, rfl⟩
  rw [← hV, ← hE]
  rw [← hV] at hD hDw
  have hid := inner_novikovDefect_truncTransfer_split_of_weighted hk hζ h hL hRL hr hrL hχ hχc
    hχs hχa hRa hX hR hXsub η hunit Ξ hgm hgw E
  rw [← hV, ← hE] at hid
  have hS := sqrtVol_nonneg X
  have hP := norm_nonneg (pairCLM η)
  have hU := norm_nonneg (physTotalCLM k hX hR hXsub η hunit V)
  have hEn := norm_nonneg E
  have hFM := faceMass_nonneg k a R h hL χ
  have hFT := faceTail_nonneg hk.le hRa h hL χ Ξ
  have hball : ∀ i, ‖∫ ξ in closedBall (0 : R2) Ξ, faceTerm k a h hL χ hX hXsub E
      (g - hSol k hX hR hXsub η V) i ξ‖ ≤
      ‖E‖ * sqrtVol X * k ^ 2 * (D * faceWeightMass k R (fun i => faceK k a i h hL χ) i) :=
    fun i => (norm_setIntegral_faceTerm_le_weighted hX hR.le hXsub a h hL χ E _
      (f := g - hSol k hX hR hXsub η V) i (hDw i)).trans
        (mul_le_mul_of_nonneg_left (hD i) (by positivity))
  have hsq : ‖E‖ ^ 2 ≤ ‖E‖ * (k ^ 2 * sqrtVol X * (D * faceMass k a R h hL χ +
      ‖pairCLM η‖ * sqrtVol X * ‖physTotalCLM k hX hR hXsub η hunit V‖ *
        faceTail k a R h hL χ Ξ)) := by
    have hEE : ‖E‖ ^ 2 = ‖inner ℂ E E‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg hEn]
    rw [hEE, hid]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => (norm_sub_le _ _).trans
      (add_le_add (hball i) (norm_faceTerm_tail_le hk h hL hr hrL hχ hχc hχs hRa hX hR hXsub η
        hunit E V i hΞ))).trans (le_of_eq ?_))
    rw [← sum_faceWeightMass_faceK k a R h hL χ, faceTail]
    simp only [Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hM : 0 ≤ k ^ 2 * sqrtVol X * (D * faceMass k a R h hL χ + ‖pairCLM η‖ * sqrtVol X *
      ‖physTotalCLM k hX hR hXsub η hunit V‖ * faceTail k a R h hL χ Ξ) := by positivity
  rcases hEn.eq_or_lt with h0 | hpos
  · rw [← h0]; exact hM
  · nlinarith

/-- The true value integrands `K_i cwPair(μ', μᵢ) k² g_i` are integrable on `s` for a
weighted-`L¹` `g`. -/
theorem integrableOn_faceK_cwPair_of_weighted {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hRa : 2 * R < a) (μ' : ComplexVec3) {s : Set R2}
    {g : Fin 6 → R2 → ℂ} (i : Fin 6) (hgm : AEStronglyMeasurable (g i) volume)
    (hgw : IntegrableOn (fun ξ => faceWeight k R (fun i => faceK k a i h hL χ) i ξ * ‖g i ξ‖)
      s) :
    IntegrableOn (fun ξ => faceK k a i h hL χ ξ * (cwPair k hX hR hXsub η μ'
      (faceVec k (faceIso i) ξ) * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) s := by
  have hK := faceK_integrable hk h hL hr hrL hχ hχc hχs hR.le hRa i
  have hPc := continuous_cwPair_faceVec hX hR hXsub η hunit μ' (faceIso i)
  obtain ⟨C, hC⟩ : ∃ C, C = ‖pairCLM η‖ * ‖physTotalCLM k hX hR hXsub η hunit‖ *
      (sqrtVol X ^ 2 * Real.exp (‖μ'.im‖ * R)) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; have := sqrtVol_nonneg X; positivity
  refine (hgw.const_mul (C * k ^ 2)).mono' (hK.1.restrict.mul
    ((hPc.aestronglyMeasurable.mul (aestronglyMeasurable_const.mul hgm)).restrict)) ?_
  filter_upwards with ξ
  have hP := norm_cwPair_faceVec_le hX hR hXsub η hunit μ' (faceIso i) ξ
  rw [← hC] at hP
  have h3 := exp_le_exp_two hR.le k ξ
  have hPb : ‖cwPair k hX hR hXsub η μ' (faceVec k (faceIso i) ξ)‖ ≤
      C * Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) :=
    hP.trans (mul_le_mul_of_nonneg_left h3.1 hC0)
  rw [norm_mul, norm_mul, norm_mul, norm_ofReal_kSq]
  simp only [faceWeight]
  calc ‖faceK k a i h hL χ ξ‖ * (‖cwPair k hX hR hXsub η μ' (faceVec k (faceIso i) ξ)‖ *
        (k ^ 2 * ‖g i ξ‖))
      ≤ ‖faceK k a i h hL χ ξ‖ * ((C * Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 -
          k ^ 2))) * (k ^ 2 * ‖g i ξ‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPb (by positivity))
          (norm_nonneg _)
    _ = _ := by ring

/-- **The true rows, truncated**, for a weighted-`L¹` `g`. -/
theorem hSol_truncTransfer_of_weighted {k : ℝ} (hk : 0 < k) (h : FaddeevAdmissible ζ b c)
    {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r)
    {a : ℝ} (hRa : 2 * R < a) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (Ξ : ℝ) {g : Fin 6 → R2 → ℂ} (hgm : ∀ i, AEStronglyMeasurable (g i) volume)
    (hgw : ∀ i, IntegrableOn (fun ξ => faceWeight k R (fun i => faceK k a i h hL χ) i ξ *
      ‖g i ξ‖) (closedBall (0 : R2) Ξ)) (j : Fin 6) (ξ' : R2) :
    hSol k hX hR hXsub η (truncTransfer k a h hL χ hX hXsub Ξ g) j ξ' =
      pairA₀ k hX hR hXsub η ζ j ξ' + ∑ i : Fin 6, ∫ ξ in closedBall (0 : R2) Ξ,
        faceK k a i h hL χ ξ * (pairB k hX hR hXsub η j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ)) := by
  rw [hSol, wavePair_truncTransfer_of_weighted hk h hL hr hrL hχ hχc hχs hRa hX hR hXsub η hunit
    Ξ hgm hgw]
  rfl

/-- **Row identity, weighted.** On the ball,
`hSol(W_Ξ g) - g = (A₀ - Ã₀) + Σᵢ ∫_{|ξ|≤Ξ} K_i (B - B̃) k² g - r`. -/
theorem hSol_truncTransfer_sub_of_truncHEquation_of_weighted {k : ℝ} (hk : 0 < k)
    (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hRa : 2 * R < a) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (Ξ : ℝ) {g : Fin 6 → R2 → ℂ} (hgm : ∀ i, AEStronglyMeasurable (g i) volume)
    (hgw : ∀ i, IntegrableOn (fun ξ => faceWeight k R (fun i => faceK k a i h hL χ) i ξ *
      ‖g i ξ‖) (closedBall (0 : R2) Ξ))
    {A₀' ρ : Fin 6 → R2 → ℂ} {B' : Fin 6 → R2 → Fin 6 → R2 → ℂ}
    (hB' : ∀ j ξ' i, IntegrableOn (fun ξ => faceK k a i h hL χ ξ *
      (B' j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) (closedBall (0 : R2) Ξ))
    (hg : TruncHEquation k Ξ (fun i => faceK k a i h hL χ) A₀' ρ B' g) (j : Fin 6) :
    ∀ᵐ ξ' : R2, ξ' ∈ closedBall (0 : R2) Ξ →
      hSol k hX hR hXsub η (truncTransfer k a h hL χ hX hXsub Ξ g) j ξ' - g j ξ' =
        (pairA₀ k hX hR hXsub η ζ j ξ' - A₀' j ξ') + ∑ i : Fin 6, (∫ ξ in closedBall (0 : R2) Ξ,
          faceK k a i h hL χ ξ * ((pairB k hX hR hXsub η j ξ' i ξ - B' j ξ' i ξ) *
            (((k ^ 2 : ℝ) : ℂ) * g i ξ))) - ρ j ξ' := by
  filter_upwards [hg j] with ξ' hξ' hmem
  rw [hSol_truncTransfer_of_weighted hk h hL hr hrL hχ hχc hχs hRa hX hR hXsub η hunit Ξ hgm hgw,
    hξ' hmem]
  have hB : ∀ i, IntegrableOn (fun ξ => faceK k a i h hL χ ξ *
      (pairB k hX hR hXsub η j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) (closedBall (0 : R2) Ξ) :=
    fun i => integrableOn_faceK_cwPair_of_weighted hk hX hR hXsub η hunit h hL hr hrL hχ hχc hχs
      hRa (negVec (faceVec k (faceIso j) ξ')) i (hgm i) (hgw i)
  have hsub : ∀ i, (∫ ξ in closedBall (0 : R2) Ξ, faceK k a i h hL χ ξ *
      ((pairB k hX hR hXsub η j ξ' i ξ - B' j ξ' i ξ) * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) =
      (∫ ξ in closedBall (0 : R2) Ξ, faceK k a i h hL χ ξ *
        (pairB k hX hR hXsub η j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) -
      ∫ ξ in closedBall (0 : R2) Ξ, faceK k a i h hL χ ξ *
        (B' j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ)) := by
    intro i
    rw [← integral_sub (hB i) (hB' j ξ' i)]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    ring
  simp_rw [hsub, Finset.sum_sub_distrib]
  ring

/-- **Row bound, weighted.** If `∫_{|ξ|≤Ξ} w_i |g_i| ≤ G m_i`, the coefficient errors are
`≤ εA, εB` on the ball and the residual is dominated by `ρb` with `∫ w_j |ρb_j| ≤ ε m_j`, then
`∫_{|ξ'|≤Ξ} w_j |g_j - hSol(W_Ξ g)_j| ≤ (εA + εB k² G faceMass + ε) m_j`. -/
theorem weighted_hSol_truncTransfer_sub_le {k : ℝ} (hk : 0 < k) (h : FaddeevAdmissible ζ b c)
    {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r)
    {a : ℝ} (hRa : 2 * R < a) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (Ξ : ℝ) {g : Fin 6 → R2 → ℂ} (hgm : ∀ i, AEStronglyMeasurable (g i) volume)
    (hgw : ∀ i, IntegrableOn (fun ξ => faceWeight k R (fun i => faceK k a i h hL χ) i ξ *
      ‖g i ξ‖) (closedBall (0 : R2) Ξ)) {G : ℝ} (hG : 0 ≤ G)
    (hgS : ∀ i, ∫ ξ in closedBall (0 : R2) Ξ,
      faceWeight k R (fun i => faceK k a i h hL χ) i ξ * ‖g i ξ‖ ≤
        G * faceWeightMass k R (fun i => faceK k a i h hL χ) i)
    {A₀' ρ : Fin 6 → R2 → ℂ} {B' : Fin 6 → R2 → Fin 6 → R2 → ℂ}
    (hB' : ∀ j ξ' i, IntegrableOn (fun ξ => faceK k a i h hL χ ξ *
      (B' j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) (closedBall (0 : R2) Ξ))
    (hg : TruncHEquation k Ξ (fun i => faceK k a i h hL χ) A₀' ρ B' g)
    {εA εB : ℝ} (hεA0 : 0 ≤ εA) (hεB0 : 0 ≤ εB) (hεA : ∀ j, ∀ ξ' ∈ closedBall (0 : R2) Ξ,
      ‖pairA₀ k hX hR hXsub η ζ j ξ' - A₀' j ξ'‖ ≤ εA)
    (hεB : ∀ j, ∀ ξ' ∈ closedBall (0 : R2) Ξ, ∀ i, ∀ ξ ∈ closedBall (0 : R2) Ξ,
      ‖pairB k hX hR hXsub η j ξ' i ξ - B' j ξ' i ξ‖ ≤ εB)
    {ρb : Fin 6 → R2 → ℝ} (hρb : ∀ j, ∀ᵐ ξ' : R2, ξ' ∈ closedBall (0 : R2) Ξ → ‖ρ j ξ'‖ ≤ ρb j ξ')
    (hρbw : ∀ j, IntegrableOn (fun ξ' => faceWeight k R (fun i => faceK k a i h hL χ) j ξ' *
      |ρb j ξ'|) (closedBall (0 : R2) Ξ)) {ε : ℝ}
    (hρbS : ∀ j, ∫ ξ' in closedBall (0 : R2) Ξ,
      faceWeight k R (fun i => faceK k a i h hL χ) j ξ' * |ρb j ξ'| ≤
        ε * faceWeightMass k R (fun i => faceK k a i h hL χ) j) (j : Fin 6) :
    IntegrableOn (fun ξ => faceWeight k R (fun i => faceK k a i h hL χ) j ξ *
      ‖g j ξ - hSol k hX hR hXsub η (truncTransfer k a h hL χ hX hXsub Ξ g) j ξ‖)
        (closedBall (0 : R2) Ξ) ∧
      ∫ ξ in closedBall (0 : R2) Ξ, faceWeight k R (fun i => faceK k a i h hL χ) j ξ *
        ‖g j ξ - hSol k hX hR hXsub η (truncTransfer k a h hL χ hX hXsub Ξ g) j ξ‖ ≤
          (εA + εB * k ^ 2 * G * faceMass k a R h hL χ + ε) *
            faceWeightMass k R (fun i => faceK k a i h hL χ) j := by
  have hrow := hSol_truncTransfer_sub_of_truncHEquation_of_weighted hk h hL hr hrL hχ hχc hχs hRa
    hX hR hXsub η hunit Ξ hgm hgw hB' hg j
  have hK := faceK_integrable hk h hL hr hrL hχ hχc hχs hR.le hRa j
  have hw := integrable_faceWeight_faceK hk h hL hr hrL hχ hχc hχs hR.le hRa j
  have hF0 := faceMass_nonneg k a R h hL χ
  have hint : ∀ ξ' ∈ closedBall (0 : R2) Ξ, ∀ i, ‖∫ ξ in closedBall (0 : R2) Ξ,
      faceK k a i h hL χ ξ * ((pairB k hX hR hXsub η j ξ' i ξ - B' j ξ' i ξ) *
        (((k ^ 2 : ℝ) : ℂ) * g i ξ))‖ ≤
      εB * k ^ 2 * (G * faceWeightMass k R (fun i => faceK k a i h hL χ) i) := by
    intro ξ' hξ' i
    refine (norm_integral_le_of_norm_le ((hgw i).const_mul (εB * k ^ 2)) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_closedBall] with ξ hξ
      rw [norm_mul, norm_mul, norm_mul, norm_ofReal_kSq]
      have h1 := hεB j ξ' hξ' i ξ hξ
      have h2 : ‖faceK k a i h hL χ ξ‖ ≤ faceWeight k R (fun i => faceK k a i h hL χ) i ξ :=
        norm_le_faceWeight hR.le k (fun i => faceK k a i h hL χ) i ξ
      calc ‖faceK k a i h hL χ ξ‖ * (‖pairB k hX hR hXsub η j ξ' i ξ - B' j ξ' i ξ‖ *
            (k ^ 2 * ‖g i ξ‖))
          ≤ faceWeight k R (fun i => faceK k a i h hL χ) i ξ * (εB * (k ^ 2 * ‖g i ξ‖)) :=
            mul_le_mul h2 (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
              (faceWeight_nonneg _ _ _ _ _)
        _ = εB * k ^ 2 * (faceWeight k R (fun i => faceK k a i h hL χ) i ξ * ‖g i ξ‖) := by
            ring
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hgS i) (by positivity)
  have hpt : ∀ᵐ ξ' ∂((volume : Measure R2).restrict (closedBall (0 : R2) Ξ)),
      ‖g j ξ' - hSol k hX hR hXsub η (truncTransfer k a h hL χ hX hXsub Ξ g) j ξ'‖ ≤
        (εA + εB * k ^ 2 * G * faceMass k a R h hL χ) + |ρb j ξ'| := by
    filter_upwards [ae_restrict_of_ae hrow, ae_restrict_of_ae (hρb j),
      ae_restrict_mem measurableSet_closedBall] with ξ' hid hρ hmem
    rw [norm_sub_rev, hid hmem]
    have hsum : ‖∑ i : Fin 6, ∫ ξ in closedBall (0 : R2) Ξ, faceK k a i h hL χ ξ *
        ((pairB k hX hR hXsub η j ξ' i ξ - B' j ξ' i ξ) * (((k ^ 2 : ℝ) : ℂ) * g i ξ))‖ ≤
        εB * k ^ 2 * G * faceMass k a R h hL χ := by
      refine (norm_sum_le _ _).trans ?_
      rw [← sum_faceWeightMass_faceK k a R h hL χ, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => (hint ξ' hmem i).trans (le_of_eq (by ring))
    calc ‖pairA₀ k hX hR hXsub η ζ j ξ' - A₀' j ξ' + ∑ i : Fin 6, (∫ ξ in closedBall (0 : R2) Ξ,
          faceK k a i h hL χ ξ * ((pairB k hX hR hXsub η j ξ' i ξ - B' j ξ' i ξ) *
            (((k ^ 2 : ℝ) : ℂ) * g i ξ))) - ρ j ξ'‖
        ≤ ‖pairA₀ k hX hR hXsub η ζ j ξ' - A₀' j ξ'‖ +
            ‖∑ i : Fin 6, (∫ ξ in closedBall (0 : R2) Ξ,
            faceK k a i h hL χ ξ * ((pairB k hX hR hXsub η j ξ' i ξ - B' j ξ' i ξ) *
              (((k ^ 2 : ℝ) : ℂ) * g i ξ)))‖ + ‖ρ j ξ'‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := add_le_add (add_le_add (hεA j ξ' hmem) hsum) ((hρ hmem).trans (le_abs_self _))
  have hmeas : AEStronglyMeasurable (fun ξ => faceWeight k R (fun i => faceK k a i h hL χ) j ξ *
      ‖g j ξ - hSol k hX hR hXsub η (truncTransfer k a h hL χ hX hXsub Ξ g) j ξ‖)
        ((volume : Measure R2).restrict (closedBall (0 : R2) Ξ)) :=
    ((aestronglyMeasurable_faceWeight k R (K := fun i => faceK k a i h hL χ) (i := j) hK.1).mul
      ((hgm j).sub ((growthClass_hSol hX hR hXsub η hunit
        (truncTransfer k a h hL χ hX hXsub Ξ g)).1 j)).norm).restrict
  have hmaj : IntegrableOn (fun ξ => (εA + εB * k ^ 2 * G * faceMass k a R h hL χ) *
      faceWeight k R (fun i => faceK k a i h hL χ) j ξ +
        faceWeight k R (fun i => faceK k a i h hL χ) j ξ * |ρb j ξ|) (closedBall (0 : R2) Ξ) :=
    (hw.integrableOn.const_mul _).add (hρbw j)
  have hle : ∀ᵐ ξ ∂((volume : Measure R2).restrict (closedBall (0 : R2) Ξ)),
      faceWeight k R (fun i => faceK k a i h hL χ) j ξ *
        ‖g j ξ - hSol k hX hR hXsub η (truncTransfer k a h hL χ hX hXsub Ξ g) j ξ‖ ≤
      (εA + εB * k ^ 2 * G * faceMass k a R h hL χ) *
        faceWeight k R (fun i => faceK k a i h hL χ) j ξ +
          faceWeight k R (fun i => faceK k a i h hL χ) j ξ * |ρb j ξ| := by
    filter_upwards [hpt] with ξ hξ
    have h0 := faceWeight_nonneg k R (fun i => faceK k a i h hL χ) j ξ
    calc _ ≤ faceWeight k R (fun i => faceK k a i h hL χ) j ξ *
          ((εA + εB * k ^ 2 * G * faceMass k a R h hL χ) + |ρb j ξ|) :=
          mul_le_mul_of_nonneg_left hξ h0
      _ = _ := by ring
  have hI : IntegrableOn (fun ξ => faceWeight k R (fun i => faceK k a i h hL χ) j ξ *
      ‖g j ξ - hSol k hX hR hXsub η (truncTransfer k a h hL χ hX hXsub Ξ g) j ξ‖)
        (closedBall (0 : R2) Ξ) := by
    refine hmaj.mono' hmeas ?_
    filter_upwards [hle] with ξ hξ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (faceWeight_nonneg _ _ _ _ _)
      (norm_nonneg _))]
    exact hξ
  refine ⟨hI, (integral_mono_ae hI hmaj hle).trans ?_⟩
  rw [integral_add (hw.integrableOn.const_mul _) (hρbw j), integral_const_mul]
  have h1 : ∫ ξ in closedBall (0 : R2) Ξ, faceWeight k R (fun i => faceK k a i h hL χ) j ξ ≤
      faceWeightMass k R (fun i => faceK k a i h hL χ) j :=
    setIntegral_le_integral hw (Eventually.of_forall fun ξ => faceWeight_nonneg _ _ _ _ _)
  have hc0 : 0 ≤ εA + εB * k ^ 2 * G * faceMass k a R h hL χ := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 hc0
  have h3 := hρbS j
  nlinarith

/-- **`‖W_Ξ g‖ ≤ |X|^{1/2} (e^{R‖Im ζ‖} + k² G faceMass)`** when `∫_{|ξ|≤Ξ} w_i |g_i| ≤ G m_i`. -/
theorem norm_truncTransfer_le_weighted {k : ℝ} (h : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) {χ : R3 → ℂ} {a : ℝ} (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (Ξ : ℝ) {g : Fin 6 → R2 → ℂ} {G : ℝ}
    (hgw : ∀ i, IntegrableOn (fun ξ => faceWeight k R (fun i => faceK k a i h hL χ) i ξ *
      ‖g i ξ‖) (closedBall (0 : R2) Ξ))
    (hgS : ∀ i, ∫ ξ in closedBall (0 : R2) Ξ,
      faceWeight k R (fun i => faceK k a i h hL χ) i ξ * ‖g i ξ‖ ≤
        G * faceWeightMass k R (fun i => faceK k a i h hL χ) i) :
    ‖truncTransfer k a h hL χ hX hXsub Ξ g‖ ≤
      sqrtVol X * (Real.exp (‖ζ.im‖ * R) + k ^ 2 * G * faceMass k a R h hL χ) := by
  have hsv := sqrtVol_nonneg X
  have hint : ∀ i : Fin 6, ‖∫ ξ : R2, truncIntegrand k a h hL χ hX hXsub Ξ g i ξ‖ ≤
      k ^ 2 * sqrtVol X * (G * faceWeightMass k R (fun i => faceK k a i h hL χ) i) := by
    intro i
    simp only [truncIntegrand]
    rw [integral_indicator measurableSet_closedBall]
    refine (norm_integral_le_of_norm_le ((hgw i).const_mul (k ^ 2 * sqrtVol X)) ?_).trans ?_
    · filter_upwards with ξ
      rw [norm_smul, norm_mul, norm_mul, norm_ofReal_kSq]
      have h1 := norm_cgoPlaneWaveL2_faceVec_le hX hXsub k (faceIso i) ξ
      have h2 := exp_le_exp_two hR.le k ξ
      simp only [faceWeight]
      calc ‖faceK k a i h hL χ ξ‖ * (k ^ 2 * ‖g i ξ‖) *
            ‖cgoPlaneWaveL2 (faceVec k (faceIso i) ξ) hX hXsub‖
          ≤ ‖faceK k a i h hL χ ξ‖ * (k ^ 2 * ‖g i ξ‖) *
              (sqrtVol X * Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2.1 hsv))
              (by positivity)
        _ = _ := by ring
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hgS i) (by positivity)
  calc ‖truncTransfer k a h hL χ hX hXsub Ξ g‖
      ≤ ‖cgoPlaneWaveL2 ζ hX hXsub‖ +
          ∑ i : Fin 6, ‖∫ ξ : R2, truncIntegrand k a h hL χ hX hXsub Ξ g i ξ‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ sqrtVol X * Real.exp (‖ζ.im‖ * R) + ∑ i : Fin 6,
          k ^ 2 * sqrtVol X * (G * faceWeightMass k R (fun i => faceK k a i h hL χ) i) :=
        add_le_add (norm_cgoPlaneWaveL2_le hX hXsub ζ) (Finset.sum_le_sum fun i _ => hint i)
    _ = _ := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, sum_faceWeightMass_faceK]
        ring

end Transfer

/-! ### Section 4: the NS-3a headline for weighted `L²` solutions -/

section Explicit

variable {R : ℝ}

/-- **HEADLINE (NS-3a, weighted `L²`, explicit constants).** If `g` solves the noisy truncated
`h`-equation on `|ξ| ≤ Ξ` with `∫_{|ξ|≤Ξ} w_i |g_i|² ≤ G² m_i` and residual dominated by `ρb`
with `∫_{|ξ|≤Ξ} w_j ρb_j² ≤ ε² m_j` (no pointwise bound on `g` or on the residual), the value
read off `g` satisfies the same explicit bound as for `|g| ≤ G`, `|r| ≤ ε`
(`norm_cgoTransform_sub_le_of_truncHEquation_explicit`). -/
theorem norm_cgoTransform_sub_le_of_truncHEquation_L2 {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M)
    (η : LInfR3 X) (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im)
    (hηM : ‖η‖ ≤ M) (ξ₀ : R3) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (hRL : 4 * R < L)
    (hsbig : L * k ^ 2 * M / (2 * Real.pi) < s) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    {Ξ : ℝ} (hΞ : k / Real.pi ≤ Ξ) {g : Fin 6 → R2 → ℂ}
    (hgm : ∀ i, AEStronglyMeasurable (g i) volume) {G : ℝ} (hG : 0 ≤ G)
    (hg2 : ∀ i, IntegrableOn (fun ξ => faceWeight k R
      (fun i => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ) i ξ * ‖g i ξ‖ ^ 2)
        (closedBall (0 : R2) Ξ))
    (hgG : ∀ i, ∫ ξ in closedBall (0 : R2) Ξ, faceWeight k R
      (fun i => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ) i ξ * ‖g i ξ‖ ^ 2 ≤
        G ^ 2 * faceWeightMass k R (fun i => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ) i)
    {A₀' ρ : Fin 6 → R2 → ℂ} {B' : Fin 6 → R2 → Fin 6 → R2 → ℂ}
    (hB' : ∀ j ξ' i, IntegrableOn (fun ξ => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ ξ *
      (B' j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) (closedBall (0 : R2) Ξ))
    (hg : TruncHEquation k Ξ (fun i => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ) A₀' ρ B' g)
    {εA εB : ℝ} (hεA : ∀ j, ∀ ξ' ∈ closedBall (0 : R2) Ξ,
      ‖pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s) j ξ' - A₀' j ξ'‖ ≤ εA)
    (hεB : ∀ j, ∀ ξ' ∈ closedBall (0 : R2) Ξ, ∀ i, ∀ ξ ∈ closedBall (0 : R2) Ξ,
      ‖pairB k hX hR hXsub η j ξ' i ξ - B' j ξ' i ξ‖ ≤ εB) {ε : ℝ} (hε : 0 ≤ ε)
    {ρb : Fin 6 → R2 → ℝ}
    (hρb : ∀ j, ∀ᵐ ξ' : R2, ξ' ∈ closedBall (0 : R2) Ξ → ‖ρ j ξ'‖ ≤ ρb j ξ')
    (hρbm : ∀ j, AEStronglyMeasurable (ρb j)
      ((volume : Measure R2).restrict (closedBall (0 : R2) Ξ)))
    (hρb2 : ∀ j, IntegrableOn (fun ξ' => faceWeight k R
      (fun i => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ) j ξ' * ρb j ξ' ^ 2)
        (closedBall (0 : R2) Ξ))
    (hρbε : ∀ j, ∫ ξ' in closedBall (0 : R2) Ξ, faceWeight k R
      (fun i => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ) j ξ' * ρb j ξ' ^ 2 ≤
        ε ^ 2 * faceWeightMass k R (fun i => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ) j) :
    ‖((k ^ 2 : ℝ) : ℂ) * (cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (cgoVec2 ξ₀ k s) +
        ∑ i : Fin 6, ∫ ξ in closedBall (0 : R2) Ξ,
          faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ ξ *
            (cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (faceVec k (faceIso i) ξ) *
              (((k ^ 2 : ℝ) : ℂ) * g i ξ))) -
        cgoScatteringTransform hX hR hXsub k η ξ₀ s (show 2 * R < L by linarith)‖ ≤
      k ^ 2 * (M * (sqrtVol X * Real.exp (‖(cgoVec1Neg ξ₀ k s).im‖ * R)) *
        (invConst R (cgoVec2 ξ₀ k s) (faddeevQM k L s M) *
          (k ^ 2 * sqrtVol X *
            ((εA + εB * k ^ 2 * G * faceMassBound k a R (admissible_cgoVec2 ξ₀ k hs) hL χ + ε) *
              faceMassBound k a R (admissible_cgoVec2 ξ₀ k hs) hL χ +
            M * sqrtVol X * (physTotalBound k hR M X * (sqrtVol X *
              (Real.exp (‖(cgoVec2 ξ₀ k s).im‖ * R) +
                k ^ 2 * G * faceMassBound k a R (admissible_cgoVec2 ξ₀ k hs) hL χ))) *
              faceTail k a R (admissible_cgoVec2 ξ₀ k hs) hL χ Ξ)))) := by
  have hadm := admissible_cgoVec2 ξ₀ k hs
  have hunit := isUnit_of_passive hk hX hR hXsub η hp
  have hζ := cdot_cgoVec2_self ξ₀ k s
  have hRL2 : 2 * R < L := by linarith
  have hsbig' : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s := lt_of_le_of_lt (by gcongr) hsbig
  have hΞ0 : 0 ≤ Ξ := le_trans (by positivity) hΞ
  have h0 : (0 : R2) ∈ closedBall (0 : R2) Ξ := mem_closedBall_self hΞ0
  have hεA0 : 0 ≤ εA := (norm_nonneg _).trans (hεA 0 0 h0)
  have hεB0 : 0 ≤ εB := (norm_nonneg _).trans (hεB 0 0 h0 0 0 h0)
  have hw := fun i => integrable_faceWeight_faceK hk hadm hL hr hrL hχ hχc hχs hR.le hRa i
  have hgL1 := fun i => setIntegral_mul_norm_le_of_sq
    (faceWeight_nonneg k R (fun i => faceK k a i hadm hL χ) i) (hw i) (hgm i) (hg2 i) hG (hgG i)
  have hρL1 := fun j => setIntegral_mul_abs_le_of_sq
    (faceWeight_nonneg k R (fun i => faceK k a i hadm hL χ) j) (hw j) (hρbm j) (hρb2 j) hε
      (hρbε j)
  have hrowL1 := fun j => weighted_hSol_truncTransfer_sub_le hk hadm hL hr hrL hχ hχc hχs hRa hX
    hR hXsub η hunit Ξ hgm (fun i => (hgL1 i).1) hG (fun i => (hgL1 i).2) hB' hg hεA0 hεB0 hεA
    hεB hρb (fun j => (hρL1 j).1) (fun j => (hρL1 j).2) j
  have hFM0 := faceMass_nonneg k a R hadm hL χ
  have hE := norm_novikovDefect_truncTransfer_le_weighted hk hζ hadm hL hRL hr hrL hχ hχc hχs hχa
    hRa hX hR hXsub η hunit hΞ hgm (fun i => (hgL1 i).1) (by positivity) (fun i => (hrowL1 i).1)
    (fun i => (hrowL1 i).2)
  have hres := novikovResidual_novikovDefect k hX hR hXsub η hadm hL hRL
    (truncTransfer k a hadm hL χ hX hXsub Ξ g)
  have hNS3 := norm_cgoTransform_sub_le_of_novikov_residual hX hR hXsub η hunit ξ₀ hs hL hRL2
    hsbig' hres
  have key : ‖((k ^ 2 : ℝ) : ℂ) * (cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (cgoVec2 ξ₀ k s) +
        ∑ i : Fin 6, ∫ ξ in closedBall (0 : R2) Ξ, faceK k a i hadm hL χ ξ *
            (cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (faceVec k (faceIso i) ξ) *
              (((k ^ 2 : ℝ) : ℂ) * g i ξ))) -
        cgoScatteringTransform hX hR hXsub k η ξ₀ s hRL2‖ ≤
      k ^ 2 * (‖η‖ * (sqrtVol X * Real.exp (‖(cgoVec1Neg ξ₀ k s).im‖ * R)) *
        (invConst R (cgoVec2 ξ₀ k s) (faddeevQ k L s η) *
          (k ^ 2 * sqrtVol X *
            ((εA + εB * k ^ 2 * G * faceMass k a R hadm hL χ + ε) * faceMass k a R hadm hL χ +
            ‖pairCLM η‖ * sqrtVol X * ‖physTotalCLM k hX hR hXsub η hunit
              (truncTransfer k a hadm hL χ hX hXsub Ξ g)‖ *
              faceTail k a R hadm hL χ Ξ)))) := by
    rw [← wavePair_truncTransfer_of_weighted hk hadm hL hr hrL hχ hχc hχs hRa hX hR hXsub η hunit
      Ξ hgm (fun i => (hgL1 i).1)]
    refine hNS3.trans ?_
    have hinv := le_trans zero_le_one (one_le_invConst R (cgoVec2 ξ₀ k s)
      (faddeevQ_nonneg k η hL hs) (faddeevQ_lt_one k η hs hsbig'))
    have := sqrtVol_nonneg X
    have := norm_nonneg η
    gcongr
  refine key.trans ?_
  have hFM := faceMass_le_faceMassBound hk hadm hL hr hrL hχ hχc hχs hR.le hRa
  have hFT0 := faceTail_nonneg hk.le hRa hadm hL χ Ξ
  have hsv := sqrtVol_nonneg X
  have hP : ‖pairCLM η‖ ≤ M := (norm_pairCLM_le η).trans hηM
  have hU := norm_physTotalCLM_le_explicit hk hX hR hXsub hM η hp hηM hunit
  have hV := norm_truncTransfer_le_weighted hadm hL hX hR hXsub Ξ (fun i => (hgL1 i).1)
    (fun i => (hgL1 i).2)
  have hUV : ‖physTotalCLM k hX hR hXsub η hunit (truncTransfer k a hadm hL χ hX hXsub Ξ g)‖ ≤
      physTotalBound k hR M X * (sqrtVol X * (Real.exp (‖(cgoVec2 ξ₀ k s).im‖ * R) +
        k ^ 2 * G * faceMassBound k a R hadm hL χ)) := by
    refine ((physTotalCLM k hX hR hXsub η hunit).le_opNorm _).trans ?_
    have : sqrtVol X * (Real.exp (‖(cgoVec2 ξ₀ k s).im‖ * R) +
        k ^ 2 * G * faceMass k a R hadm hL χ)
        ≤ sqrtVol X * (Real.exp (‖(cgoVec2 ξ₀ k s).im‖ * R) +
          k ^ 2 * G * faceMassBound k a R hadm hL χ) := by gcongr
    exact mul_le_mul hU (hV.trans this) (norm_nonneg _) (physTotalBound_nonneg hk hR hM X)
  have hinv : invConst R (cgoVec2 ξ₀ k s) (faddeevQ k L s η) ≤
      invConst R (cgoVec2 ξ₀ k s) (faddeevQM k L s M) :=
    invConst_mono R _ (faddeevQ_nonneg k η hL hs) (faddeevQ_le_faddeevQM k hL hs η hηM)
      (faddeevQM_lt_one hs hsbig)
  have hinv0 := le_trans zero_le_one (one_le_invConst R (cgoVec2 ξ₀ k s)
    (faddeevQ_nonneg k η hL hs) (faddeevQ_lt_one k η hs hsbig'))
  have hinvM0 := le_trans zero_le_one (one_le_invConst R (cgoVec2 ξ₀ k s)
    (faddeevQ_nonneg k η hL hs |>.trans (faddeevQ_le_faddeevQM k hL hs η hηM))
    (faddeevQM_lt_one hs hsbig))
  have hFMB0 := faceMassBound_nonneg hk hadm hL hr hrL hχ hχc hχs hR.le hRa
  have hεsum : 0 ≤ εA + εB * k ^ 2 * G * faceMassBound k a R hadm hL χ + ε := by positivity
  have := norm_nonneg η
  gcongr

end Explicit

/-! ### Section 5: the weighted `L²` admissible class and the reconstruction -/

section Reconstruction

variable {R : ℝ}

/-- `g` is a **weighted-`L²` admissible** approximate solution of the truncated `h`-equation
with coefficients `A₀', B'` and value pairings `P'`, on `L²(B_Ξ, w_i dξ)`,
`w_i = |K_i| e^{2Rt}`, `m_i = ∫ w_i`: measurable; `∫_{|ξ|≤Ξ} w_i |g_i|² ≤ G² m_i`; the integrals of
the equation and of the value exist on the ball; and `g` solves the equation with a residual
dominated by a measurable `ρb` with `∫_{|ξ'|≤Ξ} w_j ρb_j² ≤ ε² m_j`. -/
def NoisyAdmissibleL2 (k R Ξ G ε : ℝ) (K A₀' : Fin 6 → R2 → ℂ)
    (B' : Fin 6 → R2 → Fin 6 → R2 → ℂ) (P' g : Fin 6 → R2 → ℂ) : Prop :=
  (∀ i, AEStronglyMeasurable (g i) volume) ∧
  (∀ i, IntegrableOn (fun ξ => faceWeight k R K i ξ * ‖g i ξ‖ ^ 2) (closedBall (0 : R2) Ξ)) ∧
  (∀ i, ∫ ξ in closedBall (0 : R2) Ξ, faceWeight k R K i ξ * ‖g i ξ‖ ^ 2 ≤
    G ^ 2 * faceWeightMass k R K i) ∧
  (∀ j ξ' i, IntegrableOn (fun ξ => K i ξ * (B' j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ)))
    (closedBall (0 : R2) Ξ)) ∧
  (∀ i, IntegrableOn (fun ξ => K i ξ * (P' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ)))
    (closedBall (0 : R2) Ξ)) ∧
  ∃ ρ : Fin 6 → R2 → ℂ, TruncHEquation k Ξ K A₀' ρ B' g ∧
    ∃ ρb : Fin 6 → R2 → ℝ,
      (∀ j, ∀ᵐ ξ' : R2, ξ' ∈ closedBall (0 : R2) Ξ → ‖ρ j ξ'‖ ≤ ρb j ξ') ∧
      (∀ j, AEStronglyMeasurable (ρb j)
        ((volume : Measure R2).restrict (closedBall (0 : R2) Ξ))) ∧
      (∀ j, IntegrableOn (fun ξ' => faceWeight k R K j ξ' * ρb j ξ' ^ 2)
        (closedBall (0 : R2) Ξ)) ∧
      ∀ j, ∫ ξ' in closedBall (0 : R2) Ξ, faceWeight k R K j ξ' * ρb j ξ' ^ 2 ≤
        ε ^ 2 * faceWeightMass k R K j

open Classical in
/-- **The weighted-`L²` regularised reconstruction** from coefficients: the value at any
weighted-`L²` admissible `g`, and `0` if there is none. -/
def noisyReconL2 (k R Ξ G ε : ℝ) (K A₀' : Fin 6 → R2 → ℂ)
    (B' : Fin 6 → R2 → Fin 6 → R2 → ℂ) (P₀' : ℂ) (P' : Fin 6 → R2 → ℂ) : ℂ :=
  if hex : ∃ g, NoisyAdmissibleL2 k R Ξ G ε K A₀' B' P' g then
    truncValue k Ξ K P₀' P' hex.choose
  else 0

/-- **The weighted-`L²` data-only reconstruction** of `𝓕(1_X η)(ξ₀/2π)` from far-field data `A`
(same coefficients as `dataRecon`; the admissible set is the weighted-`L²` one). -/
def dataReconL2 (k a R : ℝ) {L : ℝ} (hL : 0 < L) (χ : R3 → ℂ) (ξ₀ : R3) {s : ℝ} (hs : 0 < s)
    (Ξ G ε : ℝ) (N : ℕ) (A : R3 → R3 → ℂ) : ℂ :=
  noisyReconL2 k R Ξ G ε (fun i => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ)
    (noisyA₀ k A ξ₀ s N) (noisyB k Ξ A N)
    (noisyPair k A (cgoVec1Neg ξ₀ k s) (cgoVec2 ξ₀ k s) N) (noisyFaceP k A ξ₀ s N)

/-- **`L^∞ ⊆ L²_w`.** Every `L^∞`-admissible `g` (`|g| ≤ G`, `|r| ≤ ε` on the ball) is
weighted-`L²` admissible with the same `G, ε` (the weight masses `∫_{|ξ|≤Ξ} w_i ≤ m_i` play the
role of `|B_Ξ|`). -/
theorem noisyAdmissibleL2_of_noisyAdmissible {k Ξ G ε : ℝ} {K A₀' : Fin 6 → R2 → ℂ}
    {B' : Fin 6 → R2 → Fin 6 → R2 → ℂ} {P' g : Fin 6 → R2 → ℂ}
    (hK : ∀ i, Integrable (faceWeight k R K i)) (hadm : NoisyAdmissible k Ξ G ε K A₀' B' P' g) :
    NoisyAdmissibleL2 k R Ξ G ε K A₀' B' P' g := by
  obtain ⟨hgm, hgG, hB', hP', ρ, hg, hρ⟩ := hadm
  have hle : ∀ i, ∫ ξ in closedBall (0 : R2) Ξ, faceWeight k R K i ξ ≤ faceWeightMass k R K i :=
    fun i => setIntegral_le_integral (hK i)
      (Eventually.of_forall fun ξ => faceWeight_nonneg k R K i ξ)
  have hg2 : ∀ i, IntegrableOn (fun ξ => faceWeight k R K i ξ * ‖g i ξ‖ ^ 2)
      (closedBall (0 : R2) Ξ) := by
    intro i
    refine ((hK i).integrableOn.mul_const (G ^ 2)).mono'
      (((hK i).1.mul ((hgm i).norm.pow 2)).restrict) ?_
    filter_upwards [ae_restrict_of_ae (hgG i), ae_restrict_mem measurableSet_closedBall]
      with ξ hξ hm
    have h0 := faceWeight_nonneg k R K i ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hξ hm) 2) h0
  refine ⟨hgm, hg2, fun i => ?_, hB', hP', ρ, hg, fun _ _ => ε, hρ,
    fun _ => aestronglyMeasurable_const, fun j => ?_, fun j => ?_⟩
  · refine (integral_mono_ae (hg2 i) ((hK i).integrableOn.mul_const (G ^ 2)) ?_).trans ?_
    · filter_upwards [ae_restrict_of_ae (hgG i), ae_restrict_mem measurableSet_closedBall]
        with ξ hξ hm
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hξ hm) 2)
        (faceWeight_nonneg k R K i ξ)
    · rw [integral_mul_const, mul_comm]
      exact mul_le_mul_of_nonneg_left (hle i) (sq_nonneg G)
  · exact (hK j).integrableOn.mul_const (ε ^ 2)
  · change ∫ ξ' in closedBall (0 : R2) Ξ, faceWeight k R K j ξ' * ε ^ 2 ≤
      ε ^ 2 * faceWeightMass k R K j
    rw [integral_mul_const, mul_comm]
    exact mul_le_mul_of_nonneg_left (hle j) (sq_nonneg ε)

/-- The value with noisy pairings is within `εn (1 + k² G Σᵢ m_i)` of the value with the true
pairings, for a weighted-`L¹` `g` (`∫_{|ξ|≤Ξ} w_i |g_i| ≤ G m_i`). -/
theorem norm_truncValue_sub_le_weighted {k Ξ : ℝ} {K : Fin 6 → R2 → ℂ} {P₀ P₀' : ℂ}
    {P P' g : Fin 6 → R2 → ℂ} {εn G : ℝ} (hεn : 0 ≤ εn) (hR : 0 ≤ R)
    (hgw : ∀ i, IntegrableOn (fun ξ => faceWeight k R K i ξ * ‖g i ξ‖) (closedBall (0 : R2) Ξ))
    (hgS : ∀ i, ∫ ξ in closedBall (0 : R2) Ξ, faceWeight k R K i ξ * ‖g i ξ‖ ≤
      G * faceWeightMass k R K i)
    (hP : ∀ i, IntegrableOn (fun ξ => K i ξ * (P i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ)))
      (closedBall (0 : R2) Ξ))
    (hP' : ∀ i, IntegrableOn (fun ξ => K i ξ * (P' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ)))
      (closedBall (0 : R2) Ξ))
    (h₀ : ‖P₀' - P₀‖ ≤ εn) (hPP : ∀ i, ∀ ξ ∈ closedBall (0 : R2) Ξ, ‖P' i ξ - P i ξ‖ ≤ εn) :
    ‖truncValue k Ξ K P₀' P' g - truncValue k Ξ K P₀ P g‖ ≤
      εn * (1 + k ^ 2 * G * ∑ i : Fin 6, faceWeightMass k R K i) := by
  have hint : ∀ i : Fin 6, ‖(∫ ξ in closedBall (0 : R2) Ξ,
      K i ξ * (P' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) -
      ∫ ξ in closedBall (0 : R2) Ξ, K i ξ * (P i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))‖ ≤
      εn * k ^ 2 * (G * faceWeightMass k R K i) := by
    intro i
    rw [← integral_sub (hP' i) (hP i)]
    refine (norm_integral_le_of_norm_le ((hgw i).const_mul (εn * k ^ 2)) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_closedBall] with ξ hm
      have e : K i ξ * (P' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ)) -
          K i ξ * (P i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ)) =
          K i ξ * ((P' i ξ - P i ξ) * (((k ^ 2 : ℝ) : ℂ) * g i ξ)) := by ring
      rw [e, norm_mul, norm_mul, norm_mul, norm_ofReal_kSq]
      have h1 := hPP i ξ hm
      have h2 : ‖K i ξ‖ ≤ faceWeight k R K i ξ := norm_le_faceWeight hR k K i ξ
      calc ‖K i ξ‖ * (‖P' i ξ - P i ξ‖ * (k ^ 2 * ‖g i ξ‖))
          ≤ faceWeight k R K i ξ * (εn * (k ^ 2 * ‖g i ξ‖)) :=
            mul_le_mul h2 (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
              (faceWeight_nonneg k R K i ξ)
        _ = εn * k ^ 2 * (faceWeight k R K i ξ * ‖g i ξ‖) := by ring
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hgS i) (by positivity)
  unfold truncValue
  have e : P₀' + ∑ i : Fin 6, (∫ ξ in closedBall (0 : R2) Ξ,
        K i ξ * (P' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) -
      (P₀ + ∑ i : Fin 6, ∫ ξ in closedBall (0 : R2) Ξ,
        K i ξ * (P i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) =
      (P₀' - P₀) + ∑ i : Fin 6, ((∫ ξ in closedBall (0 : R2) Ξ,
        K i ξ * (P' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) -
        ∫ ξ in closedBall (0 : R2) Ξ, K i ξ * (P i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add h₀ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hint i))).trans
    (le_of_eq ?_)
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- **HEADLINE (AF1a, conditional).** For a passive contrast `‖η‖_∞ ≤ M`, data `A` within
`δ ∈ (0, 1]` of the far field, the uniform cut, `s > L k² M/(2π)`, `Ξ ≥ k/π`: if the noisy
truncated equation has a weighted-`L²` admissible solution, the weighted-`L²` reconstruction
satisfies the **same** explicit bound `reconErrBound(…)` as the `L^∞` one
(`norm_dataRecon_sub_fourier_le`). -/
theorem norm_dataReconL2_sub_fourier_le {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X)
    (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M) (ξ₀ : R3)
    {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (hRL : 4 * R < L)
    (hsbig : L * k ^ 2 * M / (2 * Real.pi) < s) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    {Ξ : ℝ} (hΞ : k / Real.pi ≤ Ξ) {G ε : ℝ} (hG : 0 ≤ G) (hε : 0 ≤ ε)
    {A : R3 → R3 → ℂ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ)
    (hex : ∃ g, NoisyAdmissibleL2 k R Ξ G ε
      (fun i => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ)
      (noisyA₀ k A ξ₀ s (uniformCut k (dirBound k Ξ ξ₀ s) δ))
      (noisyB k Ξ A (uniformCut k (dirBound k Ξ ξ₀ s) δ))
      (noisyFaceP k A ξ₀ s (uniformCut k (dirBound k Ξ ξ₀ s) δ)) g) :
    ‖dataReconL2 k a R hL χ ξ₀ hs Ξ G ε (uniformCut k (dirBound k Ξ ξ₀ s) δ) A -
        𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
      reconErrBound k L s M (sqrtVol X) (Real.exp (‖(cgoVec1Neg ξ₀ k s).im‖ * R))
        (Real.exp (‖(cgoVec2 ξ₀ k s).im‖ * R)) (invConst R (cgoVec2 ξ₀ k s) (faddeevQM k L s M))
        (faceMassBound k a R (admissible_cgoVec2 ξ₀ k hs) hL χ)
        (faceTail k a R (admissible_cgoVec2 ξ₀ k hs) hL χ Ξ) (physTotalBound k hR M X)
        (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ) ε G := by
  have hadm := admissible_cgoVec2 ξ₀ k hs
  have hunit := isUnit_of_passive hk hX hR hXsub η hp
  have hΞ0 : 0 ≤ Ξ := le_trans (by positivity) hΞ
  have hS0 : 0 ≤ dirBound k Ξ ξ₀ s := by unfold dirBound; positivity
  have hεn0 := noiseErr_nonneg hk hR hM X hS0 hδ.le
  have hball : ∀ ξ ∈ closedBall (0 : R2) Ξ, ‖ξ‖ ≤ Ξ := fun ξ h => by
    simpa [mem_closedBall, dist_zero_right] using h
  have hrec : dataReconL2 k a R hL χ ξ₀ hs Ξ G ε (uniformCut k (dirBound k Ξ ξ₀ s) δ) A =
      truncValue k Ξ (fun i => faceK k a i hadm hL χ)
        (noisyPair k A (cgoVec1Neg ξ₀ k s) (cgoVec2 ξ₀ k s) (uniformCut k (dirBound k Ξ ξ₀ s) δ))
        (noisyFaceP k A ξ₀ s (uniformCut k (dirBound k Ξ ξ₀ s) δ)) hex.choose := by
    unfold dataReconL2 noisyReconL2
    split
    · rfl
    · contradiction
  obtain ⟨hgm, hg2, hgG, hB', hP', ρ, hg, ρb, hρb, hρbm, hρb2, hρbε⟩ := hex.choose_spec
  set g := hex.choose with hgdef
  have hεA : ∀ j, ∀ ξ' ∈ closedBall (0 : R2) Ξ,
      ‖pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s) j ξ' -
        noisyA₀ k A ξ₀ s (uniformCut k (dirBound k Ξ ξ₀ s) δ) j ξ'‖ ≤
        noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ := fun j ξ' hξ' => by
    rw [norm_sub_rev]
    exact norm_noisyPair_sub_le_noiseErr hk hX hR hXsub hM η hp hηM
      (by rw [cdot_negVec_self]; exact cdot_faceVec_self k (faceIso j) ξ')
      (cdot_cgoVec2_self ξ₀ k s)
      (cgoSize_negVec_faceVec_le_dirBound hk.le _ (hball ξ' hξ') ξ₀ hs.le)
      (cgoSize_cgoVec2_le_dirBound hk.le hΞ0 ξ₀ hs.le) hδ hδ1 hA
  have hεB : ∀ j, ∀ ξ' ∈ closedBall (0 : R2) Ξ, ∀ i, ∀ ξ ∈ closedBall (0 : R2) Ξ,
      ‖pairB k hX hR hXsub η j ξ' i ξ -
        noisyB k Ξ A (uniformCut k (dirBound k Ξ ξ₀ s) δ) j ξ' i ξ‖ ≤
        noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ := fun j ξ' hξ' i ξ hξ => by
    simp only [noisyB, hξ', ↓reduceIte]
    rw [norm_sub_rev]
    exact norm_noisyPair_sub_le_noiseErr hk hX hR hXsub hM η hp hηM
      (by rw [cdot_negVec_self]; exact cdot_faceVec_self k (faceIso j) ξ')
      (cdot_faceVec_self k _ ξ)
      (cgoSize_negVec_faceVec_le_dirBound hk.le _ (hball ξ' hξ') ξ₀ hs.le)
      (cgoSize_faceVec_le_dirBound hk.le _ (hball ξ hξ) ξ₀ hs.le) hδ hδ1 hA
  have h₀ : ‖noisyPair k A (cgoVec1Neg ξ₀ k s) (cgoVec2 ξ₀ k s)
      (uniformCut k (dirBound k Ξ ξ₀ s) δ) -
      cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (cgoVec2 ξ₀ k s)‖ ≤
      noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ :=
    norm_noisyPair_sub_le_noiseErr hk hX hR hXsub hM η hp hηM (cdot_cgoVec1Neg_self ξ₀ k s)
      (cdot_cgoVec2_self ξ₀ k s) (cgoSize_cgoVec1Neg_le_dirBound hk.le hΞ0 ξ₀ hs.le)
      (cgoSize_cgoVec2_le_dirBound hk.le hΞ0 ξ₀ hs.le) hδ hδ1 hA
  have hPP : ∀ i, ∀ ξ ∈ closedBall (0 : R2) Ξ,
      ‖noisyFaceP k A ξ₀ s (uniformCut k (dirBound k Ξ ξ₀ s) δ) i ξ -
        cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (faceVec k (faceIso i) ξ)‖ ≤
        noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ := fun i ξ hξ =>
    norm_noisyPair_sub_le_noiseErr hk hX hR hXsub hM η hp hηM (cdot_cgoVec1Neg_self ξ₀ k s)
      (cdot_faceVec_self k _ ξ) (cgoSize_cgoVec1Neg_le_dirBound hk.le hΞ0 ξ₀ hs.le)
      (cgoSize_faceVec_le_dirBound hk.le _ (hball ξ hξ) ξ₀ hs.le) hδ hδ1 hA
  have hw := fun i => integrable_faceWeight_faceK hk hadm hL hr hrL hχ hχc hχs hR.le hRa i
  have hgL1 := fun i => setIntegral_mul_norm_le_of_sq
    (faceWeight_nonneg k R (fun i => faceK k a i hadm hL χ) i) (hw i) (hgm i) (hg2 i) hG (hgG i)
  -- step 1: noisy pairings in the value
  have h1 := norm_truncValue_sub_le_weighted (R := R) (k := k) (Ξ := Ξ)
    (K := fun i => faceK k a i hadm hL χ)
    (P₀ := cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (cgoVec2 ξ₀ k s))
    (P := fun i ξ => cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (faceVec k (faceIso i) ξ))
    hεn0 hR.le (fun i => (hgL1 i).1) (fun i => (hgL1 i).2)
    (fun i => integrableOn_faceK_cwPair_of_weighted hk hX hR hXsub η hunit hadm hL hr hrL hχ hχc
      hχs hRa (cgoVec1Neg ξ₀ k s) i (hgm i) (hgL1 i).1) hP' h₀ hPP
  rw [sum_faceWeightMass_faceK] at h1
  -- step 2: the truncated value with true pairings (weighted NS-3a, explicit)
  have h3 := norm_cgoTransform_sub_le_of_truncHEquation_L2 hk hX hR hXsub hM η hp hηM ξ₀
    hs hL hRL hsbig hr hrL hχ hχc hχs hχa hRa hΞ hgm hG hg2 hgG hB' hg hεA hεB hε hρb hρbm hρb2
    hρbε
  have h2 := norm_sub_inv_mul_le hk h3
  -- step 3: exact-data rate
  have hsbig' : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s := lt_of_le_of_lt (by gcongr) hsbig
  have hF := (norm_cgoScatteringTransform_sub_fourier_le hX hR hXsub hk.ne' η ξ₀ hs
    (show 2 * R < L by linarith) hsbig').trans (exactRate_mono hL (norm_nonneg η) hηM hsbig)
  rw [hrec]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (truncValue k Ξ (fun i => faceK k a i hadm hL χ)
    (cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (cgoVec2 ξ₀ k s))
    (fun i ξ => cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (faceVec k (faceIso i) ξ)) g) _).trans
    ?_
  refine (add_le_add h1 ((norm_sub_le_norm_sub_add_norm_sub _
    ((((k ^ 2 : ℝ) : ℂ))⁻¹ * cgoScatteringTransform hX hR hXsub k η ξ₀ s
      (show 2 * R < L by linarith)) _).trans (add_le_add h2 hF))).trans ?_
  have hFM := faceMass_le_faceMassBound hk hadm hL hr hrL hχ hχc hχs hR.le hRa
  unfold reconErrBound
  have : noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ * (1 + k ^ 2 * G * faceMass k a R hadm hL χ) ≤
      noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ *
        (1 + k ^ 2 * G * faceMassBound k a R hadm hL χ) := by gcongr
  linarith

end Reconstruction

/-! ### Section 6: the true `h` is weighted-`L²` admissible; the unconditional bound -/

section Uncond

variable {R : ℝ}

/-- **The true `h` is weighted-`L²` admissible** for the noisy coefficients at the uniform cut,
with `G = trueHBound`, `ε = trueResid(noiseErr)` (hypotheses as `noisyAdmissible_hSol`). -/
theorem noisyAdmissibleL2_hSol {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X)
    (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M) (ξ₀ : R3)
    {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (hRL : 4 * R < L)
    (hsM : L * k ^ 2 * M / Real.pi ≤ s) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    {Ξ : ℝ} (hΞ : k / Real.pi ≤ Ξ) {A : R3 → R3 → ℂ} (hAm : Measurable (Function.uncurry A))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ)
    (V : L2X X)
    (hV : NovikovEq k hX hR hXsub η (cgoVec2 ξ₀ k s) (cgoFrame ξ₀) (admissible_cgoVec2 ξ₀ k hs) hL
      V) :
    NoisyAdmissibleL2 k R Ξ (trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ)
      (trueResid k a R hR M X hL χ ξ₀ hs Ξ (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ))
      (fun i => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ)
      (noisyA₀ k A ξ₀ s (uniformCut k (dirBound k Ξ ξ₀ s) δ))
      (noisyB k Ξ A (uniformCut k (dirBound k Ξ ξ₀ s) δ))
      (noisyFaceP k A ξ₀ s (uniformCut k (dirBound k Ξ ξ₀ s) δ)) (hSol k hX hR hXsub η V) :=
  noisyAdmissibleL2_of_noisyAdmissible
    (fun i => integrable_faceWeight_faceK hk (admissible_cgoVec2 ξ₀ k hs) hL hr hrL hχ hχc hχs
      hR.le hRa i)
    (noisyAdmissible_hSol hk hX hR hXsub hM η hp hηM ξ₀ hs hL hRL hsM hr hrL hχ hχc hχs hχa
      hRa hΞ hAm hδ hδ1 hA V hV)

/-- **HEADLINE (AF1a): the weighted-`L²` data-only reconstruction, unconditionally.** For every
passive `‖η‖_∞ ≤ M` and measurable data `A` within `δ ∈ (0, 1]` of its far field, with the
uniform cut, `s ≥ L k² M/π`, `Ξ ≥ k/π`, `G = trueHBound`, `ε = trueResid(noiseErr)`:
`|dataReconL2(A) - 𝓕(1_X η)(ξ₀/2π)| ≤ reconErrBound(…)`. -/
theorem norm_dataReconL2_sub_fourier_le_uncond {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X)
    (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M) (ξ₀ : R3)
    {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (hRL : 4 * R < L)
    (hsM : L * k ^ 2 * M / Real.pi ≤ s) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    {Ξ : ℝ} (hΞ : k / Real.pi ≤ Ξ) {A : R3 → R3 → ℂ} (hAm : Measurable (Function.uncurry A))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ) :
    ‖dataReconL2 k a R hL χ ξ₀ hs Ξ (trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ)
          (trueResid k a R hR M X hL χ ξ₀ hs Ξ (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ))
          (uniformCut k (dirBound k Ξ ξ₀ s) δ) A -
        𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
      reconErrBound k L s M (sqrtVol X) (Real.exp (‖(cgoVec1Neg ξ₀ k s).im‖ * R))
        (Real.exp (‖(cgoVec2 ξ₀ k s).im‖ * R)) (invConst R (cgoVec2 ξ₀ k s) (faddeevQM k L s M))
        (faceMassBound k a R (admissible_cgoVec2 ξ₀ k hs) hL χ)
        (faceTail k a R (admissible_cgoVec2 ξ₀ k hs) hL χ Ξ) (physTotalBound k hR M X)
        (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ)
        (trueResid k a R hR M X hL χ ξ₀ hs Ξ (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ))
        (trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ) := by
  have hadm := admissible_cgoVec2 ξ₀ k hs
  have hunit := isUnit_of_passive hk hX hR hXsub η hp
  have hsbig : L * k ^ 2 * M / (2 * Real.pi) < s := lt_of_threshold hL hs le_rfl hsM
  have hc_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s :=
    lt_of_threshold hL hs hηM hsM
  obtain ⟨V, hV, -⟩ := (novikov_volume_equation hX hR hXsub η hunit hadm hL (by linarith)
    hc_big).1
  have hS0 : 0 ≤ dirBound k Ξ ξ₀ s := by
    have hΞ0 : 0 ≤ Ξ := le_trans (by positivity) hΞ
    unfold dirBound; positivity
  exact norm_dataReconL2_sub_fourier_le hk hX hR hXsub hM η hp hηM ξ₀ hs hL hRL hsbig hr hrL hχ
    hχc hχs hχa hRa hΞ (trueHBound_nonneg R L hM X _ Ξ)
    (trueResid_nonneg hk hR hRa hM X hL hr hrL hχ hχc hχs ξ₀ hs Ξ
      (noiseErr_nonneg hk hR hM X hS0 hδ.le)) hδ hδ1 hA
    ⟨_, noisyAdmissibleL2_hSol hk hX hR hXsub hM η hp hηM ξ₀ hs hL hRL hsM hr hrL hχ hχc hχs
      hχa hRa hΞ hAm hδ hδ1 hA V hV⟩

end Uncond

/-! ### Section 7: the explicit rate `ω(δ)` and convergence -/

section Rate

/-- **The weighted-`L²` reconstruction error is at most the explicit `omegaSX`** (hypotheses as
in `norm_dataReconL2_sub_fourier_le_uncond`, plus a bound `Cχ` for `|Δχ|`, `|∂_j χ|`). -/
theorem norm_dataReconL2_sub_fourier_le_omegaSX {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ}
    (hM : 0 ≤ M) (η : LInfR3 X) (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im)
    (hηM : ‖η‖ ≤ M) (ξ₀ : R3) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (hRL : 4 * R < L)
    (hsM : L * k ^ 2 * M / Real.pi ≤ s) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    {Cχ : ℝ} (hΔ : ∀ y, ‖Δ χ y‖ ≤ Cχ) (hD : ∀ j y, ‖dirDeriv e3 j χ y‖ ≤ Cχ)
    {Ξ : ℝ} (hΞ : k / Real.pi ≤ Ξ) {A : R3 → R3 → ℂ} (hAm : Measurable (Function.uncurry A))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ) :
    ‖dataReconL2 k a R hL χ ξ₀ hs Ξ (trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ)
          (trueResid k a R hR M X hL χ ξ₀ hs Ξ (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ))
          (uniformCut k (dirBound k Ξ ξ₀ s) δ) A -
        𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
      omegaSX k a R hR M X L r Cχ ξ₀ s Ξ δ := by
  have hΞ0 : 0 ≤ Ξ := le_trans (by positivity) hΞ
  have hS0 : 0 ≤ dirBound k Ξ ξ₀ s := by unfold dirBound; positivity
  have hεn := noiseErr_nonneg hk hR hM X hS0 hδ.le
  have hsbig : L * k ^ 2 * M / (2 * Real.pi) < s := lt_of_threshold hL hs le_rfl hsM
  have hq0 : 0 ≤ faddeevQM k L s M := by unfold faddeevQM; positivity
  have hq1 := faddeevQM_lt_one hs hsbig
  have hFM := faceMassBound_le_faceMassS hk ξ₀ hs hL hr.le hrL.le hχs hΔ hD hR.le hRa
  have hFT := faceTail_le_faceTailS hk ξ₀ hs hL hr.le hrL.le hχs hΔ hD hR.le hRa Ξ
  have hF0 := faceMassBound_nonneg hk (admissible_cgoVec2 ξ₀ k hs) hL hr hrL hχ hχc hχs hR.le hRa
  have hT0 := faceTail_nonneg hk.le hRa (admissible_cgoVec2 ξ₀ k hs) hL χ Ξ
  have hG0 := trueHBound_nonneg R L hM X (cgoVec2 ξ₀ k s) Ξ
  have hCh := trueHConst_nonneg R L hM X (cgoVec2 ξ₀ k s)
  have hΛ := physTotalBound_nonneg hk hR hM X
  have hv := sqrtVol_nonneg X
  have hres0 := trueResid_nonneg hk hR hRa hM X hL hr hrL hχ hχc hχs ξ₀ hs Ξ hεn
  refine (norm_dataReconL2_sub_fourier_le_uncond hk hX hR hXsub hM η hp hηM ξ₀ hs hL hRL hsM hr
    hrL hχ hχc hχs hχa hRa hΞ hAm hδ hδ1 hA).trans ?_
  unfold omegaSX
  refine reconErrBound_mono hM hv (Real.exp_pos _).le (Real.exp_pos _).le
    (invConst_nonneg_of_lt_one R _ hq0 hq1) hF0 hT0 hΛ hεn hres0 hG0 hFM hFT ?_
  unfold trueResid trueResidS
  have hE := (Real.exp_pos (2 * Real.pi * R * Ξ)).le
  gcongr

/-- **HEADLINE (AF1a), explicit rate.** With the NS-5c parameter choice `s = t(δ)`,
`Ξ = t(δ)²` (`t(δ) = (log 1/δ)^{1/3} ≥ choiceT₀`), the weighted-`L²` reconstruction satisfies
`|dataReconL2(A) - 𝓕(1_X η)(ξ₀/2π)| ≤ ω(δ)`, the same closed form as `dataRecon`. -/
theorem norm_dataReconL2_sub_fourier_le_omega {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ}
    (hM : 0 ≤ M) (η : LInfR3 X) (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im)
    (hηM : ‖η‖ ≤ M) (ξ₀ : R3) {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r)
    (hrL : r < L / 2) {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    {Cχ : ℝ} (hΔ : ∀ y, ‖Δ χ y‖ ≤ Cχ) (hD : ∀ j y, ‖dirDeriv e3 j χ y‖ ≤ Cχ)
    {A : R3 → R3 → ℂ} (hAm : Measurable (Function.uncurry A)) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (ht : choiceT₀ k L M ≤ choiceT δ)
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ) :
    ∃ hs : 0 < choiceT δ,
      ‖dataReconL2 k a R hL χ ξ₀ hs (choiceT δ ^ 2)
          (trueHBound R L M X (cgoVec2 ξ₀ k (choiceT δ)) (choiceT δ ^ 2))
          (trueResid k a R hR M X hL χ ξ₀ hs (choiceT δ ^ 2)
            (noiseErr k R hR M X (dirBound k (choiceT δ ^ 2) ξ₀ (choiceT δ)) δ))
          (uniformCut k (dirBound k (choiceT δ ^ 2) ξ₀ (choiceT δ)) δ) A -
        𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
      omega k a R hR M X L r Cχ ξ₀ δ := by
  have h1 : 1 ≤ choiceT δ := (one_le_choiceT₀ k L M).trans ht
  have hs : 0 < choiceT δ := by linarith
  refine ⟨hs, ?_⟩
  have hsM : L * k ^ 2 * M / Real.pi ≤ choiceT δ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have hkπ : k / Real.pi ≤ choiceT δ := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  have hΞ : k / Real.pi ≤ choiceT δ ^ 2 := hkπ.trans (by nlinarith)
  exact norm_dataReconL2_sub_fourier_le_omegaSX hk hX hR hXsub hM η hp hηM ξ₀ hs hL hRL hsM hr
    hrL hχ hχc hχs hχa hRa hΔ hD hΞ hAm hδ hδ1 hA

/-- **HEADLINE (AF1a), convergence.** For cutoff cubes `a > 10R` and any family of measurable
data `A δ` within `δ` of the far field, the weighted-`L²` reconstruction with
`s = max(t(δ), 1)`, `Ξ = s²` converges: `|dataReconL2(A δ) - 𝓕(1_X η)(ξ₀/2π)| → 0` as `δ → 0⁺`
(squeezed by `ω(δ) → 0`, `tendsto_omega`). -/
theorem tendsto_dataReconL2_sub_fourier {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X)
    (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M) (ξ₀ : R3)
    {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (h10 : 10 * R < a)
    {Cχ : ℝ} (hΔ : ∀ y, ‖Δ χ y‖ ≤ Cχ) (hD : ∀ j y, ‖dirDeriv e3 j χ y‖ ≤ Cχ)
    {A : ℝ → R3 → R3 → ℂ} (hAm : ∀ δ, Measurable (Function.uncurry (A δ)))
    (hA : ∀ δ, 0 < δ → ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
      ‖A δ ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ) :
    Tendsto (fun δ => ‖dataReconL2 k a R hL χ ξ₀
        (lt_max_of_lt_right one_pos : (0 : ℝ) < max (choiceT δ) 1) (max (choiceT δ) 1 ^ 2)
        (trueHBound R L M X (cgoVec2 ξ₀ k (max (choiceT δ) 1)) (max (choiceT δ) 1 ^ 2))
        (trueResid k a R hR M X hL χ ξ₀
          (lt_max_of_lt_right one_pos : (0 : ℝ) < max (choiceT δ) 1) (max (choiceT δ) 1 ^ 2)
          (noiseErr k R hR M X (dirBound k (max (choiceT δ) 1 ^ 2) ξ₀ (max (choiceT δ) 1)) δ))
        (uniformCut k (dirBound k (max (choiceT δ) 1 ^ 2) ξ₀ (max (choiceT δ) 1)) δ) (A δ) -
      𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖) (𝓝[>] 0) (𝓝 0) := by
  have hRa : 2 * R < a := by linarith
  have hCχ : 0 ≤ Cχ := (norm_nonneg _).trans (hΔ 0)
  have e1 := tendsto_choiceT.eventually (eventually_ge_atTop (choiceT₀ k L M))
  have e4 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have e5 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ 1 :=
    nhdsWithin_le_nhds (eventually_le_nhds zero_lt_one)
  refine squeeze_zero' (Eventually.of_forall fun δ => norm_nonneg _) ?_
    (tendsto_omega hk hR hM X hL hr.le hCχ ξ₀ h10)
  filter_upwards [e1, e4, e5] with δ h1 hδ hδ1
  have hmax : max (choiceT δ) 1 = choiceT δ := max_eq_left ((one_le_choiceT₀ k L M).trans h1)
  have hsM : L * k ^ 2 * M / Real.pi ≤ max (choiceT δ) 1 := by
    rw [hmax]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans h1
  have hkπ : k / Real.pi ≤ max (choiceT δ) 1 := by
    rw [hmax]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans h1
  have h1' : 1 ≤ max (choiceT δ) 1 := le_max_right _ _
  have hΞ : k / Real.pi ≤ max (choiceT δ) 1 ^ 2 := hkπ.trans (by nlinarith)
  refine (norm_dataReconL2_sub_fourier_le_omegaSX hk hX hR hXsub hM η hp hηM ξ₀ _ hL hRL hsM hr
    hrL hχ hχc hχs hχa hRa hΔ hD hΞ (hAm δ) hδ hδ1 (hA δ hδ)).trans (le_of_eq ?_)
  unfold omega
  rw [hmax]

end Rate

end MathlibExt.Analysis.Scattering.NoisyReconstructionL2Admissible3D
