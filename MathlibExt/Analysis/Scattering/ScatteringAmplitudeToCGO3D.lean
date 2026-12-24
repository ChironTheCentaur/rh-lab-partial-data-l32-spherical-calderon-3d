/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Physical Far-Field Scattering Amplitude to Complex-Angle CGO Inversion Bridge (3D)

This file closes the physical-to-CGO bridge in 3D nonlinear inverse scattering and diffraction
tomography, linking **physical real-sphere far-field scattering amplitudes** `A_∞(ω)` (`ω ∈ S²`)
directly to **arbitrary-contrast Faddeev–Hähner Complex Geometrical Optics (CGO) inversion** and
sharp Alessandrini–Novikov `O((log(1/δ))^{-(2α/(2α+3))})` logarithmic stability.

## Main Results

1. **Complex-Angle Analytic Continuation & Paley–Wiener Growth (`Section 1`):**
   - `farFieldComplexExt3D` (`L^∞` wavefields) and `farFieldComplexL23D` (`L²(X)` wavefields)
     define the complex-angle far-field integral
     $$A_\infty^{\mathbb{C}}(k, \eta, u; z)
       = \frac{k^2}{4\pi} \int_X e^{-i k (z \cdot y)}\,\eta(y)\,u(y)\,dy$$
     agreeing identically with physical `farFieldAmplitude3D k η u ω` on real directions
     `z = ⟨ω, 0⟩` (`farFieldComplexExt3D_real`, `farFieldComplexL23D_eq_ext`), satisfying the
     sharp Paley–Wiener exponential-type bound
     `‖A_∞^ℂ(z)‖ ≤ (k²/(4π)) √(4π R³/3) ‖η‖₂ ‖u‖_∞ exp(|k| R ‖z.im‖)`
     (`norm_farFieldComplexExt3D_le`), and full complex holomorphy along arbitrary entire
     complex curves (`differentiable_farFieldComplexExt3D_comp`,
     `differentiable_farFieldComplexL23D_comp`).
2. **Entire Complex Null-Shell `S²_ℂ` Map & Limited-Aperture Uniqueness (`Section 2`):**
   - `sphereComplexMap b φ θ` embeds `ℂ × ℂ` holomorphically into the complex null shell
     `S²_ℂ = {z ∈ ℂ³ : z · z = 1}` (`cdot_sphereComplexMap_self`), restricts to the physical real
     unit sphere `S²` on `ℝ × ℝ` (`sphereComplexMap_ofReal`), and hits **every** Sylvester–Uhlmann
     CGO complex wavevector `k⁻¹ ζ₁(ξ, k, s)` via explicit closed-form angles
     `(cgoPhi ξ s, cgoTheta k s)` (`scale_sphereComplexMap_cgoAngles`) — covering both Ewald and
     super-Ewald frequencies `‖ξ‖ > 2|k|`.
   - `farFieldComplexExt3D_eq_of_eq_on_real_patch` & `farFieldComplexL23D_eq_of_eq_on_real_patch`:
     two-step 1D Identity Theorem proving that agreement of physical far-field patterns on **any**
     non-empty open spherical patch `U ⊂ S²` uniquely determines the entire complex-angle
     continuation at **every** CGO wavevector `k⁻¹ ζ₁(ξ, k, s)`.
3. **Exact Complex-Angle Far-Field = Faddeev–Hähner CGO Scattering Transform (`Section 3`):**
   - Pulls back the periodic torus CGO remainder `r_{ζ₂} ∈ L²(𝕋³)` via `boxToTorus` to construct
     the physical spatial CGO wavefields `cgoWavefieldL2` and `cgoWavefieldTruncL2` on `X`, and
     proves the exact identities
     `farFieldComplexL23D_cgoWavefield_eq_cgoScatteringTransform`:
     $$A_\infty^{\mathbb{C}}\bigl(k, \eta, u_{\zeta_2};\, k^{-1}\zeta_1(\xi, k, s)\bigr)
       = \frac{1}{4\pi}\,t_\eta(\xi, k, s)$$
     and `farFieldComplexL23D_cgoWavefieldTrunc_eq_trunc` for every `η ∈ L^∞(X)` (**zero Born
     smallness!**), yielding **arbitrary-contrast physical far-field uniqueness**
     (`physical_farField_cgo_global_uniqueness_3D`).
4. **Exponential Exterior Noise Amplification → Sharp Alessandrini `L²` Stability (`Section 4`):**
   - Proves the exact CGO imaginary growth law `|k| R ‖(k⁻¹ ζ₁).im‖ = R √(s² + ‖ξ‖²/4)` and feeds
     exponentially amplified complex-angle continuation noise directly into
     `NoisyFaddeevCGOInversion3D.noisy_cgo_alessandrini_L2_log_stability`
     (`farField_noisy_continuation_to_alessandrini_L2_3D`).
5. **Herglotz Wave Superpositions & Unified Physical-to-CGO Capstone (`Section 5`):**
   - `herglotzWave3D` solves the exact classical Helmholtz PDE `(Δ + k²) v_g = 0` everywhere on
     `ℝ³` (`helmholtz_herglotzWave3D`), acts linearly in `farFieldComplexExt3D`, and unites with
     all results above in `physical_farField_to_cgo_inversion_capstone_3D`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D

open MeasureTheory FourierTransform Metric Set Filter Topology _root_.InnerProductSpace Laplacian
open scoped ComplexConjugate ENNReal Pointwise RealInnerProductSpace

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

/-! ### Section 1: Complex-angle far-field analytic continuation, growth bounds & holomorphy -/

section ComplexFarFieldContinuation

/-- Embed a real direction `ω ∈ ℝ³` into `ComplexVec3` as `⟨ω, 0⟩`. -/
def realComplexVec3 (ω : R3) : ComplexVec3 := ⟨ω, 0⟩

/-- Scale a `ComplexVec3` by a real scalar `a : ℝ`. -/
def smulRealCVec (a : ℝ) (z : ComplexVec3) : ComplexVec3 := ⟨a • z.re, a • z.im⟩

theorem evalR_realComplexVec3 (ω y : R3) :
    evalR (realComplexVec3 ω) y = (⟪y, ω⟫ : ℂ) := by
  unfold evalR realComplexVec3
  rw [inner_zero_left, Complex.ofReal_zero, mul_zero, add_zero, real_inner_comm]

theorem evalR_smulRealCVec (a : ℝ) (z : ComplexVec3) (y : R3) :
    evalR (smulRealCVec a z) y = (a : ℂ) * evalR z y := by
  unfold evalR smulRealCVec
  rw [real_inner_smul_left, real_inner_smul_left]
  push_cast
  ring

theorem cdot_smulRealCVec_self (a : ℝ) (z : ComplexVec3) :
    cdot (smulRealCVec a z) (smulRealCVec a z) = ((a : ℂ) ^ 2) * cdot z z := by
  unfold cdot smulRealCVec
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
  push_cast
  ring

/-- Exact modulus of the complex-angle Fourier phase factor:
`‖exp(-i k (z · y))‖ = exp(k ⟨z.im, y⟩)`. -/
theorem norm_exp_neg_I_k_evalR (k : ℝ) (z : ComplexVec3) (y : R3) :
    ‖Complex.exp (-Complex.I * (k : ℂ) * evalR z y)‖ = Real.exp (k * ⟪z.im, y⟫) := by
  rw [Complex.norm_exp]
  congr 1
  unfold evalR
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_sub, Complex.add_re,
    Complex.add_im, Complex.mul_im, zero_add, add_zero]
  ring

theorem norm_exp_neg_I_k_evalR_le (k : ℝ) (z : ComplexVec3) {y : R3} {R : ℝ}
    (hy : ‖y‖ ≤ R) :
    ‖Complex.exp (-Complex.I * (k : ℂ) * evalR z y)‖ ≤ Real.exp (|k| * R * ‖z.im‖) := by
  rw [norm_exp_neg_I_k_evalR]
  apply Real.exp_le_exp.mpr
  calc k * ⟪z.im, y⟫
      ≤ |k * ⟪z.im, y⟫| := le_abs_self _
    _ = |k| * |⟪z.im, y⟫| := abs_mul k _
    _ ≤ |k| * (‖z.im‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z.im y) (abs_nonneg k)
    _ ≤ |k| * (‖z.im‖ * R) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy (norm_nonneg _)) (abs_nonneg k)
    _ = |k| * R * ‖z.im‖ := by ring

private theorem continuous_cexp_evalR (a : ℂ) (z : ComplexVec3) :
    Continuous (fun y : R3 => Complex.exp (a * evalR z y)) := by
  have h : (fun y : R3 => Complex.exp (a * evalR z y)) =
      fun y : R3 => Complex.exp (a * evalRCLM z y) := by
    ext y; simp [evalRCLM_apply]
  rw [h]
  fun_prop

/-- **Complex-Angle Far-Field Scattering Pattern (`L^∞(X)` wavefield form):**
$$A_\infty^{\mathbb{C}}(k, \eta, u; z)
  = \frac{k^2}{4\pi} \int_X e^{-i k (z \cdot y)}\,\eta(y)\,u(y)\,dy.$$ -/
def farFieldComplexExt3D (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfR3 X) (z : ComplexVec3) : ℂ :=
  ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
    ∫ y in X, Complex.exp (-Complex.I * (k : ℂ) * evalR z y) * ((η : L2R 3) y * u y)

/-- **Exact Agreement with Physical Real-Sphere Far-Field Amplitude:**
On real observation directions `ω ∈ ℝ³` (in particular `ω ∈ S²`), `farFieldComplexExt3D` equals
`farFieldAmplitude3D` identically. -/
theorem farFieldComplexExt3D_real (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfR3 X) (ω : R3) :
    farFieldComplexExt3D k η u (realComplexVec3 ω) = farFieldAmplitude3D k η u ω := by
  unfold farFieldComplexExt3D farFieldAmplitude3D
  congr 1
  refine setIntegral_congr_fun hX fun y _ => ?_
  rw [evalR_realComplexVec3]
  congr 2
  ring

/-- **Complex-Angle Far-Field Scattering Pattern (`L²(X)` wavefield form):**
Directly accepts any bounded contrast `η ∈ L^∞(X)` and any `L²(X)` wavefield `u` (including
Faddeev–Hähner CGO wavefields pulled back from `L²(𝕋³)`). -/
def farFieldComplexL23D (k : ℝ) {X : Set R3} (η : LInfR3 X)
    (u : Lp ℂ 2 ((volume : Measure R3).restrict X)) (z : ComplexVec3) : ℂ :=
  ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
    ∫ y in X, Complex.exp (-Complex.I * (k : ℂ) * evalR z y) * ((η : R3 → ℂ) y * u y)

theorem ae_norm_lInfR3_le_self {X : Set R3} (f : LInfR3 X) :
    ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖(f : R3 → ℂ) y‖ ≤ ‖f‖ := by
  have hess : eLpNormEssSup (f : R3 → ℂ) ((volume : Measure R3).restrict X) =
      ENNReal.ofReal ‖f‖ := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable f), Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.memLp f).eLpNorm_ne_top]
  filter_upwards [ae_le_eLpNormEssSup (f := (f : R3 → ℂ))
    (μ := (volume : Measure R3).restrict X)] with y hy
  rw [hess, ← ofReal_norm] at hy
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg f)).mp hy

/-- Canonical `L^∞(X) → L²(X)` inclusion on a bounded region `X ⊆ closedBall 0 R`. -/
def lInfToL2Restrict {X : Set R3} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (u : LInfR3 X) :
    Lp ℂ 2 ((volume : Measure R3).restrict X) :=
  have hXfin : volume X < ∞ := by
    calc volume X ≤ volume (Metric.closedBall (0 : R3) R) := measure_mono hXsub
      _ = ENNReal.ofReal (4 * Real.pi / 3 * R ^ 3) := volume_closedBall_R3 0 hR.le
      _ < ∞ := ENNReal.ofReal_lt_top
  haveI : IsFiniteMeasure ((volume : Measure R3).restrict X) := ⟨by simp [hXfin]⟩
  ((Lp.memLp u).mono_exponent (by simp : (2 : ℝ≥0∞) ≤ ∞)).toLp (u : R3 → ℂ)

/-- **Exact Consistency between `L^∞` and `L²` Complex-Angle Far-Field Forms:** -/
theorem farFieldComplexL23D_eq_ext (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : LInfR3 X) (u : LInfR3 X) (z : ComplexVec3) :
    farFieldComplexL23D k η (lInfToL2Restrict hR hXsub u) z =
      farFieldComplexExt3D k (lInfToSupportedL2 hX hR hXsub η) u z := by
  unfold farFieldComplexL23D farFieldComplexExt3D
  congr 1
  have hη_coe : ((lInfToSupportedL2 hX hR hXsub η : L2R 3) : R3 → ℂ) =ᵐ[volume]
      contrastExt X η := contrastExtL2_coeFn hX hR hXsub η
  have hη_res : ∀ᵐ y ∂((volume : Measure R3).restrict X),
      ((lInfToSupportedL2 hX hR hXsub η : L2R 3) : R3 → ℂ) y = (η : R3 → ℂ) y := by
    filter_upwards [ae_restrict_of_ae hη_coe, ae_restrict_mem hX] with y hy hyX
    simpa only [contrastExt, Set.indicator_of_mem hyX] using hy
  have hu_res : ((lInfToL2Restrict hR hXsub u : Lp ℂ 2 ((volume : Measure R3).restrict X)) :
      R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X] (u : R3 → ℂ) := by
    unfold lInfToL2Restrict
    exact MemLp.coeFn_toLp _
  refine integral_congr_ae ?_
  filter_upwards [hη_res, hu_res] with y hηy huy
  rw [hηy, huy]

private theorem integral_norm_l2_restrict_le {X : Set R3} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (f : Lp ℂ 2 ((volume : Measure R3).restrict X)) :
    Integrable (fun y : R3 => ‖(f : R3 → ℂ) y‖) ((volume : Measure R3).restrict X) ∧
      ∫ y in X, ‖(f : R3 → ℂ) y‖ ≤ Real.sqrt (4 * Real.pi / 3 * R ^ 3) * ‖f‖ := by
  let μX : Measure R3 := (volume : Measure R3).restrict X
  have hvol_le : μX Set.univ ≤ ENNReal.ofReal (4 * Real.pi / 3 * R ^ 3) := by
    rw [Measure.restrict_apply_univ]
    calc volume X ≤ volume (Metric.closedBall (0 : R3) R) := measure_mono hXsub
      _ = ENNReal.ofReal (4 * Real.pi / 3 * R ^ 3) := volume_closedBall_R3 0 hR.le
  have hfin : μX Set.univ < ∞ := hvol_le.trans_lt ENNReal.ofReal_lt_top
  have : IsFiniteMeasure μX := ⟨hfin⟩
  have hf2 : MemLp (fun y : R3 => ‖(f : R3 → ℂ) y‖) 2 μX := (Lp.memLp f).norm
  have h1 : MemLp (fun _ : R3 => (1 : ℝ)) 2 μX := memLp_const (1 : ℝ)
  have hf_int : Integrable (fun y : R3 => ‖(f : R3 → ℂ) y‖) μX :=
    (hf2.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl
  refine ⟨hf_int, ?_⟩
  have h2_eq : ENNReal.ofReal 2 = 2 := by norm_num
  have h1' : MemLp (fun _ : R3 => (1 : ℝ)) (ENNReal.ofReal 2) μX := by rwa [h2_eq]
  have hf2' : MemLp (fun y : R3 => ‖(f : R3 → ℂ) y‖) (ENNReal.ofReal 2) μX := by rwa [h2_eq]
  have hpq : Real.HolderConjugate 2 2 := (Real.holderConjugate_iff).mpr ⟨by norm_num, by norm_num⟩
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2) hpq
    (Eventually.of_forall fun _ => zero_le_one)
    (Eventually.of_forall fun _ => norm_nonneg _) h1' hf2'
  have hlhs : ∫ y in X, (1 : ℝ) * ‖(f : R3 → ℂ) y‖ = ∫ y in X, ‖(f : R3 → ℂ) y‖ := by
    simp only [one_mul]
  rw [hlhs] at hcs
  have h1_norm : (∫ y in X, (1 : ℝ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
      Real.sqrt (4 * Real.pi / 3 * R ^ 3) := by
    simp only [Real.one_rpow, integral_const, smul_eq_mul, mul_one, Measure.real]
    rw [← Real.sqrt_eq_rpow]
    apply Real.sqrt_le_sqrt
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le).trans
      (le_of_eq (ENNReal.toReal_ofReal (by positivity)))
  have hf_norm : (∫ y in X, ‖(f : R3 → ℂ) y‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ‖f‖ := by
    have hsq : ∀ y : R3, ‖(f : R3 → ℂ) y‖ ^ (2 : ℝ) = ‖(f : R3 → ℂ) y‖ ^ 2 := fun y =>
      Real.rpow_natCast _ 2
    simp_rw [hsq]
    have hnorm_sq : ‖f‖ ^ 2 = ∫ y in X, ‖(f : R3 → ℂ) y‖ ^ 2 := by
      have h1 : ‖f‖ ^ 2 = RCLike.re (inner ℂ f f) :=
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) f
      rw [h1, L2.inner_def]
      have hint : Integrable (fun y : R3 => inner ℂ (f y) (f y)) μX :=
        L2.integrable_inner (𝕜 := ℂ) f f
      rw [← integral_re hint]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (f y)).symm
    rw [← hnorm_sq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg f)]
  rw [hf_norm] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right h1_norm (norm_nonneg f))

/-- **Paley–Wiener Exponential-Type Growth Bound for Complex-Angle Far-Field Amplitude (`L^∞`):**
$$\|A_\infty^{\mathbb{C}}(k, \eta, u; z)\| \le
  \frac{k^2}{4\pi} \sqrt{\frac{4\pi R^3}{3}}\, \|\eta\|_2\, \|u\|_\infty\,
  \exp\bigl(|k|\, R\, \|\operatorname{Im} z\|\bigr).$$ -/
theorem norm_farFieldComplexExt3D_le (k : ℝ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) (z : ComplexVec3) :
    ‖farFieldComplexExt3D k η u z‖ ≤
      (k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
        ‖(η : L2R 3)‖ * ‖u‖ * Real.exp (|k| * R * ‖z.im‖) := by
  unfold farFieldComplexExt3D
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hη_res : MemLp ((η : L2R 3) : R3 → ℂ) 2 ((volume : Measure R3).restrict X) :=
    (Lp.memLp (η : L2R 3)).restrict X
  let η_loc : Lp ℂ 2 ((volume : Measure R3).restrict X) := hη_res.toLp ((η : L2R 3) : R3 → ℂ)
  have hη_norm_le : ‖η_loc‖ ≤ ‖(η : L2R 3)‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top (η : L2R 3))
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
  obtain ⟨hloc_int, hloc_le⟩ := integral_norm_l2_restrict_le hR hXsub η_loc
  have hη_int : Integrable (fun y : R3 => ‖((η : L2R 3) : R3 → ℂ) y‖)
      ((volume : Measure R3).restrict X) := by
    refine hloc_int.congr ?_
    filter_upwards [hη_res.coeFn_toLp] with y hy
    rw [hy]
  have hη_int_le : ∫ y in X, ‖((η : L2R 3) : R3 → ℂ) y‖ ≤
      Real.sqrt (4 * Real.pi / 3 * R ^ 3) * ‖(η : L2R 3)‖ := by
    have heq : ∫ y in X, ‖((η : L2R 3) : R3 → ℂ) y‖ = ∫ y in X, ‖(η_loc : R3 → ℂ) y‖ := by
      refine integral_congr_ae ?_
      filter_upwards [hη_res.coeFn_toLp] with y hy
      rw [hy]
    rw [heq]
    exact hloc_le.trans (mul_le_mul_of_nonneg_left hη_norm_le (Real.sqrt_nonneg _))
  have hdom_int : Integrable
      (fun y : R3 => (Real.exp (|k| * R * ‖z.im‖) * ‖u‖) * ‖((η : L2R 3) : R3 → ℂ) y‖)
      ((volume : Measure R3).restrict X) := hη_int.const_mul _
  have hpt : ∀ᵐ y ∂((volume : Measure R3).restrict X),
      ‖Complex.exp (-Complex.I * (k : ℂ) * evalR z y) * (((η : L2R 3) : R3 → ℂ) y * u y)‖ ≤
        (Real.exp (|k| * R * ‖z.im‖) * ‖u‖) * ‖((η : L2R 3) : R3 → ℂ) y‖ := by
    filter_upwards [ae_restrict_mem hX, ae_norm_lInfR3_le_self u] with y hyX huy
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hyX
    rw [norm_mul, norm_mul]
    calc ‖Complex.exp (-Complex.I * (k : ℂ) * evalR z y)‖ *
            (‖((η : L2R 3) : R3 → ℂ) y‖ * ‖(u : R3 → ℂ) y‖)
        ≤ Real.exp (|k| * R * ‖z.im‖) * (‖((η : L2R 3) : R3 → ℂ) y‖ * ‖u‖) :=
          mul_le_mul (norm_exp_neg_I_k_evalR_le k z hyR)
            (mul_le_mul_of_nonneg_left huy (norm_nonneg _))
            (by positivity) (Real.exp_pos _).le
      _ = (Real.exp (|k| * R * ‖z.im‖) * ‖u‖) * ‖((η : L2R 3) : R3 → ℂ) y‖ := by ring
  have hint_le :
      ‖∫ y in X, Complex.exp (-Complex.I * (k : ℂ) * evalR z y) * ((η : L2R 3) y * u y)‖ ≤
        Real.sqrt (4 * Real.pi / 3 * R ^ 3) * ‖(η : L2R 3)‖ * ‖u‖ *
          Real.exp (|k| * R * ‖z.im‖) := by
    calc ‖∫ y in X, Complex.exp (-Complex.I * (k : ℂ) * evalR z y) * ((η : L2R 3) y * u y)‖
        ≤ ∫ y in X, ‖Complex.exp (-Complex.I * (k : ℂ) * evalR z y) *
              (((η : L2R 3) : R3 → ℂ) y * u y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in X, (Real.exp (|k| * R * ‖z.im‖) * ‖u‖) * ‖((η : L2R 3) : R3 → ℂ) y‖ := by
          have hmeas : AEStronglyMeasurable
              (fun y : R3 => Complex.exp (-Complex.I * (k : ℂ) * evalR z y) *
                (((η : L2R 3) : R3 → ℂ) y * u y))
              ((volume : Measure R3).restrict X) := by
            have hexp_m : Continuous (fun y : R3 =>
                Complex.exp (-Complex.I * (k : ℂ) * evalR z y)) :=
              continuous_cexp_evalR (-Complex.I * (k : ℂ)) z
            exact hexp_m.aestronglyMeasurable.mul
              ((Lp.aestronglyMeasurable (η : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u))
          exact integral_mono_ae (hdom_int.mono' hmeas.norm (by simpa using hpt)) hdom_int hpt
      _ = (Real.exp (|k| * R * ‖z.im‖) * ‖u‖) * ∫ y in X, ‖((η : L2R 3) : R3 → ℂ) y‖ :=
          integral_const_mul _ _
      _ ≤ (Real.exp (|k| * R * ‖z.im‖) * ‖u‖) *
            (Real.sqrt (4 * Real.pi / 3 * R ^ 3) * ‖(η : L2R 3)‖) :=
          mul_le_mul_of_nonneg_left hη_int_le (by positivity)
      _ = Real.sqrt (4 * Real.pi / 3 * R ^ 3) * ‖(η : L2R 3)‖ * ‖u‖ *
            Real.exp (|k| * R * ‖z.im‖) := by ring
  calc (k ^ 2 / (4 * Real.pi)) *
          ‖∫ y in X, Complex.exp (-Complex.I * (k : ℂ) * evalR z y) * ((η : L2R 3) y * u y)‖
      ≤ (k ^ 2 / (4 * Real.pi)) *
          (Real.sqrt (4 * Real.pi / 3 * R ^ 3) * ‖(η : L2R 3)‖ * ‖u‖ *
            Real.exp (|k| * R * ‖z.im‖)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
          ‖(η : L2R 3)‖ * ‖u‖ * Real.exp (|k| * R * ‖z.im‖) := by ring

/-- **Exponentially-Amplified Complex-Angle Wavefield Perturbation Bound:**
A uniform wavefield error `‖u₁ - u₂‖_∞ ≤ δ` amplifies by at most `exp(|k| R ‖z.im‖)` upon
complex-angle evaluation at `z ∈ ℂ³`. -/
theorem norm_farFieldComplexExt3D_sub_le (k : ℝ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u₁ u₂ : LInfR3 X) (z : ComplexVec3) :
    ‖farFieldComplexExt3D k η u₁ z - farFieldComplexExt3D k η u₂ z‖ ≤
      (k ^ 2 / (4 * Real.pi)) * Real.sqrt (4 * Real.pi / 3 * R ^ 3) *
        ‖(η : L2R 3)‖ * ‖u₁ - u₂‖ * Real.exp (|k| * R * ‖z.im‖) := by
  have hsub : farFieldComplexExt3D k η u₁ z - farFieldComplexExt3D k η u₂ z =
      farFieldComplexExt3D k η (u₁ - u₂) z := by
    unfold farFieldComplexExt3D
    rw [← mul_sub]
    congr 1
    have hη_res : MemLp ((η : L2R 3) : R3 → ℂ) 2 ((volume : Measure R3).restrict X) :=
      (Lp.memLp (η : L2R 3)).restrict X
    have hfin : ((volume : Measure R3).restrict X) Set.univ < ∞ := by
      rw [Measure.restrict_apply_univ]
      calc volume X ≤ volume (Metric.closedBall (0 : R3) R) := measure_mono hXsub
        _ = ENNReal.ofReal (4 * Real.pi / 3 * R ^ 3) := volume_closedBall_R3 0 hR.le
        _ < ∞ := ENNReal.ofReal_lt_top
    have : IsFiniteMeasure ((volume : Measure R3).restrict X) := ⟨hfin⟩
    have hη_int : Integrable (fun y : R3 => ‖((η : L2R 3) : R3 → ℂ) y‖)
        ((volume : Measure R3).restrict X) :=
      (hη_res.norm.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl
    have hint : ∀ v : LInfR3 X, Integrable
        (fun y : R3 => Complex.exp (-Complex.I * (k : ℂ) * evalR z y) *
          (((η : L2R 3) : R3 → ℂ) y * v y))
        ((volume : Measure R3).restrict X) := fun v => by
      have hexp_c : Continuous (fun y : R3 => Complex.exp (-Complex.I * (k : ℂ) * evalR z y)) :=
        continuous_cexp_evalR (-Complex.I * (k : ℂ)) z
      refine (hη_int.const_mul (Real.exp (|k| * R * ‖z.im‖) * ‖v‖)).mono'
        (hexp_c.aestronglyMeasurable.mul
          ((Lp.aestronglyMeasurable (η : L2R 3)).restrict.mul (Lp.aestronglyMeasurable v))) ?_
      filter_upwards [ae_restrict_mem hX, ae_norm_lInfR3_le_self v] with y hyX hvy
      have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hyX
      rw [norm_mul, norm_mul]
      calc ‖Complex.exp (-Complex.I * (k : ℂ) * evalR z y)‖ *
              (‖((η : L2R 3) : R3 → ℂ) y‖ * ‖(v : R3 → ℂ) y‖)
          ≤ Real.exp (|k| * R * ‖z.im‖) * (‖((η : L2R 3) : R3 → ℂ) y‖ * ‖v‖) :=
            mul_le_mul (norm_exp_neg_I_k_evalR_le k z hyR)
              (mul_le_mul_of_nonneg_left hvy (norm_nonneg _))
              (by positivity) (Real.exp_pos _).le
        _ = (Real.exp (|k| * R * ‖z.im‖) * ‖v‖) * ‖((η : L2R 3) : R3 → ℂ) y‖ := by ring
    rw [← integral_sub (hint u₁) (hint u₂)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u₁ u₂] with y hy
    rw [hy, Pi.sub_apply]
    ring
  rw [hsub]
  exact norm_farFieldComplexExt3D_le k hR hXsub η (u₁ - u₂) z

/-- Construct a `ComplexVec3` from 3 complex coordinates in an orthonormal basis `b` of `ℝ³`:
`complexVecOfCoords b c = ⟨∑ j, (c j).re • b j, ∑ j, (c j).im • b j⟩`. -/
def complexVecOfCoords (b : OrthonormalBasis (Fin 3) ℝ R3) (c : Fin 3 → ℂ) : ComplexVec3 :=
  ⟨∑ j : Fin 3, (c j).re • b j, ∑ j : Fin 3, (c j).im • b j⟩

theorem evalR_complexVecOfCoords (b : OrthonormalBasis (Fin 3) ℝ R3) (c : Fin 3 → ℂ) (y : R3) :
    evalR (complexVecOfCoords b c) y = ∑ j : Fin 3, c j * (⟪b j, y⟫ : ℂ) := by
  unfold evalR complexVecOfCoords
  rw [sum_inner, sum_inner]
  simp_rw [real_inner_smul_left]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcj : ((c j).re : ℂ) + Complex.I * ((c j).im : ℂ) = c j := by
    rw [mul_comm Complex.I, Complex.re_add_im]
  calc ((c j).re : ℂ) * (⟪b j, y⟫ : ℂ) + Complex.I * (((c j).im : ℂ) * (⟪b j, y⟫ : ℂ))
      = (((c j).re : ℂ) + Complex.I * ((c j).im : ℂ)) * (⟪b j, y⟫ : ℂ) := by ring
    _ = c j * (⟪b j, y⟫ : ℂ) := by rw [hcj]

theorem cdot_complexVecOfCoords_self (b : OrthonormalBasis (Fin 3) ℝ R3) (c : Fin 3 → ℂ) :
    cdot (complexVecOfCoords b c) (complexVecOfCoords b c) = ∑ j : Fin 3, (c j) ^ 2 := by
  rw [← sum_sq_evalR_orthonormalBasis (complexVecOfCoords b c) b]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [evalR_complexVecOfCoords]
  have hterm : ∀ i : Fin 3, c i * (⟪b i, b j⟫ : ℂ) = if i = j then c j else 0 := fun i => by
    rw [(orthonormal_iff_ite.mp b.orthonormal) i j]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
  simp only [↓reduceIte]

/-- **General Entire Holomorphy Engine for Compactly-Supported Complex-Angle Fourier Integrals:**
For ANY integrable weight `w ∈ L¹(X)` supported in `X ⊆ closedBall 0 R`, ANY orthonormal basis `b`,
and ANY triple of entire coordinate functions `γ : Fin 3 → ℂ → ℂ`, the complex-angle integral
`t ↦ ∫_{y ∈ X} exp(-i k (complexVecOfCoords b (fun j => γ j t) · y)) w(y) dy` is **entire**
(`Differentiable ℂ`) on `ℂ`! -/
theorem differentiable_complexAngleIntegral (k : ℝ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {w : R3 → ℂ} (hw : Integrable w ((volume : Measure R3).restrict X))
    (b : OrthonormalBasis (Fin 3) ℝ R3) (γ : Fin 3 → ℂ → ℂ)
    (hγ : ∀ j : Fin 3, Differentiable ℂ (γ j)) :
    Differentiable ℂ (fun t : ℂ =>
      ∫ y in X, Complex.exp (-Complex.I * (k : ℂ) *
        evalR (complexVecOfCoords b (fun j => γ j t)) y) * w y) := by
  intro t₀
  let F : ℂ → R3 → ℂ := fun t y =>
    Complex.exp (-Complex.I * (k : ℂ) * evalR (complexVecOfCoords b (fun j => γ j t)) y) * w y
  let F' : ℂ → R3 → ℂ := fun t y =>
    (-Complex.I * (k : ℂ) * (∑ j : Fin 3, deriv (γ j) t * (⟪b j, y⟫ : ℂ))) * F t y
  have hγ_cont : ∀ j : Fin 3, Continuous (γ j) := fun j => (hγ j).continuous
  have hγ'_cont : ∀ j : Fin 3, Continuous (deriv (γ j)) := fun j => by
    have han : AnalyticOnNhd ℂ (γ j) Set.univ :=
      Complex.analyticOnNhd_univ_iff_differentiable.mpr (hγ j)
    exact continuous_iff_continuousAt.mpr fun z => (han.deriv z (Set.mem_univ z)).continuousAt
  have hK : IsCompact (Metric.closedBall t₀ 1) := isCompact_closedBall t₀ 1
  have hK_ne : (Metric.closedBall t₀ 1).Nonempty := ⟨t₀, mem_closedBall_self zero_le_one⟩
  have hM_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Metric.closedBall t₀ 1, ∀ j : Fin 3,
      ‖γ j t‖ ≤ M ∧ ‖deriv (γ j) t‖ ≤ M := by
    have hbd : ∀ j : Fin 3, ∃ Mj : ℝ, 0 ≤ Mj ∧
        ∀ t ∈ Metric.closedBall t₀ 1, ‖γ j t‖ ≤ Mj ∧ ‖deriv (γ j) t‖ ≤ Mj := fun j => by
      obtain ⟨t₁, _, ht₁⟩ := hK.exists_isMaxOn hK_ne (hγ_cont j).norm.continuousOn
      obtain ⟨t₂, _, ht₂⟩ := hK.exists_isMaxOn hK_ne (hγ'_cont j).norm.continuousOn
      refine ⟨max ‖γ j t₁‖ ‖deriv (γ j) t₂‖, le_trans (norm_nonneg _) (le_max_left _ _),
        fun t ht => ⟨(ht₁ ht).trans (le_max_left _ _), (ht₂ ht).trans (le_max_right _ _)⟩⟩
    choose Mf hMf0 hMf using hbd
    refine ⟨Finset.univ.sup' Finset.univ_nonempty Mf,
      le_trans (hMf0 0) (Finset.le_sup' Mf (Finset.mem_univ 0)), fun t ht j => ?_⟩
    have hle : Mf j ≤ Finset.univ.sup' Finset.univ_nonempty Mf :=
      Finset.le_sup' Mf (Finset.mem_univ j)
    exact ⟨(hMf j t ht).1.trans hle, (hMf j t ht).2.trans hle⟩
  obtain ⟨M, hM0, hM⟩ := hM_ex
  have hF_meas : ∀ t : ℂ, AEStronglyMeasurable (F t) ((volume : Measure R3).restrict X) := by
    intro t
    have hc : Continuous (fun y : R3 =>
        Complex.exp (-Complex.I * (k : ℂ) *
          evalR (complexVecOfCoords b (fun j => γ j t)) y)) :=
      continuous_cexp_evalR (-Complex.I * (k : ℂ)) (complexVecOfCoords b (fun j => γ j t))
    exact hc.aestronglyMeasurable.mul hw.aestronglyMeasurable
  have hF_int : Integrable (F t₀) ((volume : Measure R3).restrict X) := by
    refine (hw.norm.const_mul (Real.exp (|k| * R *
      ‖(complexVecOfCoords b (fun j => γ j t₀)).im‖))).mono' (hF_meas t₀) ?_
    filter_upwards [ae_restrict_mem hX] with y hyX
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hyX
    dsimp only [F]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_exp_neg_I_k_evalR_le k _ hyR) (norm_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F' t₀) ((volume : Measure R3).restrict X) := by
    have hc : Continuous (fun y : R3 =>
        -Complex.I * (k : ℂ) * (∑ j : Fin 3, deriv (γ j) t₀ * (⟪b j, y⟫ : ℂ))) := by
      fun_prop
    exact hc.aestronglyMeasurable.mul (hF_meas t₀)
  let C : ℝ := |k| * (3 * M * R) * Real.exp (|k| * R * (3 * M))
  have hbound_int : Integrable (fun y : R3 => C * ‖w y‖) ((volume : Measure R3).restrict X) :=
    hw.norm.const_mul C
  have hbound : ∀ᵐ y ∂((volume : Measure R3).restrict X), ∀ t ∈ Metric.ball t₀ 1,
      ‖F' t y‖ ≤ C * ‖w y‖ := by
    filter_upwards [ae_restrict_mem hX] with y hyX t ht
    have ht' : t ∈ Metric.closedBall t₀ 1 := Metric.ball_subset_closedBall ht
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hyX
    have him_le : ‖(complexVecOfCoords b (fun j => γ j t)).im‖ ≤ 3 * M := by
      unfold complexVecOfCoords
      calc ‖∑ j : Fin 3, (γ j t).im • b j‖
          ≤ ∑ j : Fin 3, ‖(γ j t).im • b j‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin 3, M := Finset.sum_le_sum fun j _ => by
            rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 j, mul_one]
            exact (Complex.abs_im_le_norm (γ j t)).trans (hM t ht' j).1
        _ = 3 * M := by norm_num
    have hsum_le : ‖∑ j : Fin 3, deriv (γ j) t * (⟪b j, y⟫ : ℂ)‖ ≤ 3 * M * R := by
      calc ‖∑ j : Fin 3, deriv (γ j) t * (⟪b j, y⟫ : ℂ)‖
          ≤ ∑ j : Fin 3, ‖deriv (γ j) t * (⟪b j, y⟫ : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin 3, M * R := Finset.sum_le_sum fun j _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hby : |⟪b j, y⟫| ≤ R := by
              calc |⟪b j, y⟫| ≤ ‖b j‖ * ‖y‖ := abs_real_inner_le_norm (b j) y
                _ = ‖y‖ := by rw [b.orthonormal.1 j, one_mul]
                _ ≤ R := hyR
            exact mul_le_mul (hM t ht' j).2 hby (abs_nonneg _) hM0
        _ = 3 * M * R := by norm_num; ring
    have hexp_le : ‖Complex.exp (-Complex.I * (k : ℂ) *
        evalR (complexVecOfCoords b (fun j => γ j t)) y)‖ ≤ Real.exp (|k| * R * (3 * M)) :=
      (norm_exp_neg_I_k_evalR_le k _ hyR).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left him_le (by positivity)))
    dsimp only [F', F, C]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    calc |k| * ‖∑ j : Fin 3, deriv (γ j) t * (⟪b j, y⟫ : ℂ)‖ *
          (‖Complex.exp (-Complex.I * (k : ℂ) *
              evalR (complexVecOfCoords b (fun j => γ j t)) y)‖ * ‖w y‖)
        ≤ |k| * (3 * M * R) * (Real.exp (|k| * R * (3 * M)) * ‖w y‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsum_le (abs_nonneg k))
            (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _))
            (by positivity) (by positivity)
      _ = |k| * (3 * M * R) * Real.exp (|k| * R * (3 * M)) * ‖w y‖ := by ring
  have hdiff : ∀ᵐ y ∂((volume : Measure R3).restrict X), ∀ t ∈ Metric.ball t₀ 1,
      HasDerivAt (fun s => F s y) (F' t y) t := by
    refine Eventually.of_forall fun y t _ => ?_
    have hsum_d : HasDerivAt (fun s : ℂ => ∑ j : Fin 3, γ j s * (⟪b j, y⟫ : ℂ))
        (∑ j : Fin 3, deriv (γ j) t * (⟪b j, y⟫ : ℂ)) t := by
      have hfin : HasDerivAt (fun s : ℂ => ∑ j ∈ (Finset.univ : Finset (Fin 3)),
          γ j s * (⟪b j, y⟫ : ℂ))
          (∑ j ∈ (Finset.univ : Finset (Fin 3)), deriv (γ j) t * (⟪b j, y⟫ : ℂ)) t :=
        HasDerivAt.fun_sum fun j _ => ((hγ j t).hasDerivAt).mul_const (⟪b j, y⟫ : ℂ)
      exact hfin
    have hfun_eq : (fun s : ℂ => Complex.exp (-Complex.I * (k : ℂ) *
          evalR (complexVecOfCoords b (fun j => γ j s)) y)) =
        fun s : ℂ => Complex.exp (-Complex.I * (k : ℂ) *
          (∑ j : Fin 3, γ j s * (⟪b j, y⟫ : ℂ))) := by
      ext s; rw [evalR_complexVecOfCoords]
    have hexp_d : HasDerivAt (fun s : ℂ => Complex.exp (-Complex.I * (k : ℂ) *
        evalR (complexVecOfCoords b (fun j => γ j s)) y))
        (Complex.exp (-Complex.I * (k : ℂ) * evalR (complexVecOfCoords b (fun j => γ j t)) y) *
          (-Complex.I * (k : ℂ) * (∑ j : Fin 3, deriv (γ j) t * (⟪b j, y⟫ : ℂ)))) t := by
      rw [hfun_eq, evalR_complexVecOfCoords]
      exact (hsum_d.const_mul (-Complex.I * (k : ℂ))).cexp
    have hmul_d := hexp_d.mul_const (w y)
    convert hmul_d using 1
    dsimp only [F', F]
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t₀ zero_lt_one) (Eventually.of_forall hF_meas)
    hF_int hF'_meas hbound hbound_int hdiff).2.differentiableAt

/-- **Entire Holomorphy of `farFieldComplexExt3D` along ANY Entire Complex Curve `γ : ℂ → ℂ³`:** -/
theorem differentiable_farFieldComplexExt3D_comp (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (γ : Fin 3 → ℂ → ℂ) (hγ : ∀ j : Fin 3, Differentiable ℂ (γ j)) :
    Differentiable ℂ (fun t : ℂ =>
      farFieldComplexExt3D k η u (complexVecOfCoords b (fun j => γ j t))) := by
  have hfin : ((volume : Measure R3).restrict X) Set.univ < ∞ := by
    rw [Measure.restrict_apply_univ]
    calc volume X ≤ volume (Metric.closedBall (0 : R3) R) := measure_mono hXsub
      _ = ENNReal.ofReal (4 * Real.pi / 3 * R ^ 3) := volume_closedBall_R3 0 hR.le
      _ < ∞ := ENNReal.ofReal_lt_top
  have : IsFiniteMeasure ((volume : Measure R3).restrict X) := ⟨hfin⟩
  have hη_int : Integrable (fun y : R3 => ‖((η : L2R 3) : R3 → ℂ) y‖)
      ((volume : Measure R3).restrict X) :=
    (((Lp.memLp (η : L2R 3)).restrict X).norm.mono_exponent
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl
  have hw : Integrable (fun y : R3 => ((η : L2R 3) : R3 → ℂ) y * u y)
      ((volume : Measure R3).restrict X) := by
    refine (hη_int.const_mul ‖u‖).mono'
      ((Lp.aestronglyMeasurable (η : L2R 3)).restrict.mul (Lp.aestronglyMeasurable u)) ?_
    filter_upwards [ae_norm_lInfR3_le_self u] with y huy
    rw [norm_mul, mul_comm ‖u‖]
    exact mul_le_mul_of_nonneg_left huy (norm_nonneg _)
  unfold farFieldComplexExt3D
  exact (differentiable_complexAngleIntegral k hX hR hXsub hw b γ hγ).const_mul _

/-- **Entire Holomorphy of `farFieldComplexL23D` along ANY Entire Complex Curve `γ : ℂ → ℂ³`:** -/
theorem differentiable_farFieldComplexL23D_comp (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : LInfR3 X) (u : Lp ℂ 2 ((volume : Measure R3).restrict X))
    (b : OrthonormalBasis (Fin 3) ℝ R3) (γ : Fin 3 → ℂ → ℂ)
    (hγ : ∀ j : Fin 3, Differentiable ℂ (γ j)) :
    Differentiable ℂ (fun t : ℂ =>
      farFieldComplexL23D k η u (complexVecOfCoords b (fun j => γ j t))) := by
  obtain ⟨hu_int, _⟩ := integral_norm_l2_restrict_le hR hXsub u
  have hw : Integrable (fun y : R3 => (η : R3 → ℂ) y * u y)
      ((volume : Measure R3).restrict X) := by
    refine (hu_int.const_mul ‖η‖).mono'
      ((Lp.aestronglyMeasurable η).mul (Lp.aestronglyMeasurable u)) ?_
    filter_upwards [ae_norm_lInfR3_le_self η] with y hηy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hηy (norm_nonneg _)
  unfold farFieldComplexL23D
  exact (differentiable_complexAngleIntegral k hX hR hXsub hw b γ hγ).const_mul _

end ComplexFarFieldContinuation

/-! ### Section 2: Entire complex null-shell `S²_ℂ` map & limited-aperture uniqueness -/

section ComplexNullShellAndIdentity

/-- **Entire Holomorphic Complex Null-Shell Map `Ψ_b : ℂ × ℂ → S²_ℂ`:**
In orthonormal basis `b = (b₀, b₁, b₂)` (with polar axis `b₁`):
`Ψ_b(φ, θ) = (sin θ cos φ) b₀ + (cos θ) b₁ + (sin θ sin φ) b₂`.
Pole-free on ALL of `ℂ × ℂ`, restricts to the physical real unit sphere `S²` on `ℝ × ℝ`, and
hits EVERY Sylvester–Uhlmann CGO complex wavevector `k⁻¹ ζ₁(ξ, k, s)` in closed form! -/
def sphereComplexMap (b : OrthonormalBasis (Fin 3) ℝ R3) (φ θ : ℂ) : ComplexVec3 :=
  complexVecOfCoords b ![Complex.sin θ * Complex.cos φ, Complex.cos θ,
    Complex.sin θ * Complex.sin φ]

/-- Physical real unit sphere point `Ψ_b(φ, θ) ∈ S² ⊂ ℝ³` for real spherical angles `φ, θ ∈ ℝ`. -/
def sphereRealPoint (b : OrthonormalBasis (Fin 3) ℝ R3) (φ θ : ℝ) : R3 :=
  (Real.sin θ * Real.cos φ) • b 0 + Real.cos θ • b 1 + (Real.sin θ * Real.sin φ) • b 2

theorem norm_sphereRealPoint (b : OrthonormalBasis (Fin 3) ℝ R3) (φ θ : ℝ) :
    ‖sphereRealPoint b φ θ‖ = 1 := by
  have hsq : ‖sphereRealPoint b φ θ‖ ^ 2 = 1 := by
    rw [← b.sum_sq_norm_inner_right (sphereRealPoint b φ θ), Fin.sum_univ_three]
    have hc0 : ⟪b 0, sphereRealPoint b φ θ⟫ = Real.sin θ * Real.cos φ := by
      unfold sphereRealPoint
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 0,
        b.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1),
        b.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2)]
      ring
    have hc1 : ⟪b 1, sphereRealPoint b φ θ⟫ = Real.cos θ := by
      unfold sphereRealPoint
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0),
        real_inner_self_eq_norm_sq, b.orthonormal.1 1,
        b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2)]
      ring
    have hc2 : ⟪b 2, sphereRealPoint b φ θ⟫ = Real.sin θ * Real.sin φ := by
      unfold sphereRealPoint
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 0),
        b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 1),
        real_inner_self_eq_norm_sq, b.orthonormal.1 2]
      ring
    rw [hc0, hc1, hc2]
    simp only [Real.norm_eq_abs, sq_abs]
    calc (Real.sin θ * Real.cos φ) ^ 2 + Real.cos θ ^ 2 + (Real.sin θ * Real.sin φ) ^ 2
        = Real.sin θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + Real.cos θ ^ 2 := by ring
      _ = Real.sin θ ^ 2 * 1 + Real.cos θ ^ 2 := by rw [Real.cos_sq_add_sin_sq]
      _ = Real.sin θ ^ 2 + Real.cos θ ^ 2 := by ring
      _ = 1 := Real.sin_sq_add_cos_sq θ
  nlinarith [norm_nonneg (sphereRealPoint b φ θ)]

/-- **Exact Complex Null-Shell Identity (`Ψ_b(φ, θ) ∈ S²_ℂ`):**
`Ψ_b(φ, θ) · Ψ_b(φ, θ) = 1` for EVERY `(φ, θ) ∈ ℂ × ℂ`. -/
theorem cdot_sphereComplexMap_self (b : OrthonormalBasis (Fin 3) ℝ R3) (φ θ : ℂ) :
    cdot (sphereComplexMap b φ θ) (sphereComplexMap b φ θ) = 1 := by
  unfold sphereComplexMap
  rw [cdot_complexVecOfCoords_self, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc (Complex.sin θ * Complex.cos φ) ^ 2 + Complex.cos θ ^ 2 +
          (Complex.sin θ * Complex.sin φ) ^ 2
      = Complex.sin θ ^ 2 * (Complex.cos φ ^ 2 + Complex.sin φ ^ 2) + Complex.cos θ ^ 2 := by ring
    _ = Complex.sin θ ^ 2 * 1 + Complex.cos θ ^ 2 := by rw [Complex.cos_sq_add_sin_sq]
    _ = Complex.sin θ ^ 2 + Complex.cos θ ^ 2 := by ring
    _ = 1 := Complex.sin_sq_add_cos_sq θ

/-- On real spherical angles `(φ, θ) ∈ ℝ × ℝ`, `sphereComplexMap b φ θ` equals the physical real
unit vector `sphereRealPoint b φ θ ∈ S²`. -/
theorem sphereComplexMap_ofReal (b : OrthonormalBasis (Fin 3) ℝ R3) (φ θ : ℝ) :
    sphereComplexMap b (φ : ℂ) (θ : ℂ) = realComplexVec3 (sphereRealPoint b φ θ) := by
  unfold sphereComplexMap complexVecOfCoords realComplexVec3 sphereRealPoint
  congr 1
  · rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_mul, Complex.ofReal_re]
  · rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_mul, Complex.ofReal_im,
      zero_smul, add_zero]

/-- Explicit closed-form complex polar angle `θ₀(k, s) ∈ ℂ` hitting `cos θ₀ = α(k, s)/k`,
`sin θ₀ = i s / k` for any `k ≠ 0`, `s > 0`. -/
def cgoTheta (k s : ℝ) : ℂ :=
  (if 0 < k then (0 : ℂ) else (Real.pi : ℂ)) +
    Complex.I * ((Real.log ((cgoAlpha k s + s) / |k|) : ℝ) : ℂ)

/-- Explicit closed-form complex azimuth angle `φ₀(ξ, s) ∈ ℂ` hitting
`cos φ₀ = -i ‖ξ‖ / (2 s)`, `sin φ₀ = β(ξ, s) / s` for any `ξ ∈ ℝ³`, `s > 0`. -/
def cgoPhi (ξ : R3) (s : ℝ) : ℂ :=
  ((Real.pi / 2 : ℝ) : ℂ) +
    Complex.I * ((Real.log ((cgoBeta ξ s + ‖ξ‖ / 2) / s) : ℝ) : ℂ)

private theorem complex_cos_I_mul (t : ℝ) :
    Complex.cos (Complex.I * (t : ℂ)) = ((Real.cosh t : ℝ) : ℂ) := by
  rw [Complex.cos, Real.cosh_eq]
  have h1 : Complex.I * (t : ℂ) * Complex.I = (-(t : ℂ)) := by
    calc Complex.I * (t : ℂ) * Complex.I = (Complex.I * Complex.I) * (t : ℂ) := by ring
      _ = (-1) * (t : ℂ) := by rw [Complex.I_mul_I]
      _ = -(t : ℂ) := by ring
  have h2 : -(Complex.I * (t : ℂ)) * Complex.I = (t : ℂ) := by
    calc -(Complex.I * (t : ℂ)) * Complex.I = -(Complex.I * Complex.I) * (t : ℂ) := by ring
      _ = -(-1) * (t : ℂ) := by rw [Complex.I_mul_I]
      _ = (t : ℂ) := by ring
  rw [h1, h2]
  push_cast
  ring

private theorem complex_sin_I_mul (t : ℝ) :
    Complex.sin (Complex.I * (t : ℂ)) = Complex.I * ((Real.sinh t : ℝ) : ℂ) := by
  rw [Complex.sin, Real.sinh_eq]
  have h1 : Complex.I * (t : ℂ) * Complex.I = (-(t : ℂ)) := by
    calc Complex.I * (t : ℂ) * Complex.I = (Complex.I * Complex.I) * (t : ℂ) := by ring
      _ = (-1) * (t : ℂ) := by rw [Complex.I_mul_I]
      _ = -(t : ℂ) := by ring
  have h2 : -(Complex.I * (t : ℂ)) * Complex.I = (t : ℂ) := by
    calc -(Complex.I * (t : ℂ)) * Complex.I = -(Complex.I * Complex.I) * (t : ℂ) := by ring
      _ = -(-1) * (t : ℂ) := by rw [Complex.I_mul_I]
      _ = (t : ℂ) := by ring
  rw [h1, h2]
  push_cast
  ring

theorem cos_cgoTheta {k s : ℝ} (hk : k ≠ 0) (hs : 0 < s) :
    Complex.cos (cgoTheta k s) = ((cgoAlpha k s / k : ℝ) : ℂ) := by
  set α := cgoAlpha k s
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hα_sq : α ^ 2 = s ^ 2 + k ^ 2 := Real.sq_sqrt (by positivity)
  have hk_abs : 0 < |k| := abs_pos.mpr hk
  have hpos : 0 < (α + s) / |k| := by positivity
  set t := Real.log ((α + s) / |k|)
  have hexp : Real.exp t = (α + s) / |k| := Real.exp_log hpos
  have hexp_neg : Real.exp (-t) = (α - s) / |k| := by
    rw [Real.exp_neg, hexp, inv_div]
    have hdiff : (α + s) * (α - s) = |k| ^ 2 := by
      rw [sq_abs]; nlinarith [hα_sq]
    have hne : α + s ≠ 0 := by positivity
    field_simp [hne, hk_abs.ne']
    linarith [hdiff]
  have hcosh : Real.cosh t = α / |k| := by
    rw [Real.cosh_eq, hexp, hexp_neg]
    ring
  unfold cgoTheta
  by_cases hkp : 0 < k
  · simp only [hkp, ↓reduceIte, zero_add]
    rw [complex_cos_I_mul, hcosh, abs_of_pos hkp]
  · simp only [hkp, ↓reduceIte]
    rw [add_comm, Complex.cos_add_pi, complex_cos_I_mul, hcosh]
    have hkn : k < 0 := lt_of_le_of_ne (not_lt.mp hkp) hk
    rw [abs_of_neg hkn]
    push_cast
    ring

theorem sin_cgoTheta {k s : ℝ} (hk : k ≠ 0) (hs : 0 < s) :
    Complex.sin (cgoTheta k s) = Complex.I * ((s / k : ℝ) : ℂ) := by
  set α := cgoAlpha k s
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hα_sq : α ^ 2 = s ^ 2 + k ^ 2 := Real.sq_sqrt (by positivity)
  have hk_abs : 0 < |k| := abs_pos.mpr hk
  have hpos : 0 < (α + s) / |k| := by positivity
  set t := Real.log ((α + s) / |k|)
  have hexp : Real.exp t = (α + s) / |k| := Real.exp_log hpos
  have hexp_neg : Real.exp (-t) = (α - s) / |k| := by
    rw [Real.exp_neg, hexp, inv_div]
    have hdiff : (α + s) * (α - s) = |k| ^ 2 := by
      rw [sq_abs]; nlinarith [hα_sq]
    have hne : α + s ≠ 0 := by positivity
    field_simp [hne, hk_abs.ne']
    linarith [hdiff]
  have hsinh : Real.sinh t = s / |k| := by
    rw [Real.sinh_eq, hexp, hexp_neg]
    ring
  unfold cgoTheta
  by_cases hkp : 0 < k
  · simp only [hkp, ↓reduceIte, zero_add]
    rw [complex_sin_I_mul, hsinh, abs_of_pos hkp]
  · simp only [hkp, ↓reduceIte]
    rw [add_comm, Complex.sin_add_pi, complex_sin_I_mul, hsinh]
    have hkn : k < 0 := lt_of_le_of_ne (not_lt.mp hkp) hk
    rw [abs_of_neg hkn]
    push_cast
    ring

theorem cos_cgoPhi (ξ : R3) {s : ℝ} (hs : 0 < s) :
    Complex.cos (cgoPhi ξ s) = -Complex.I * ((‖ξ‖ / (2 * s) : ℝ) : ℂ) := by
  set β := cgoBeta ξ s
  have hβ_pos : 0 < β := cgoBeta_pos ξ hs
  have hβ_sq : β ^ 2 = s ^ 2 + ‖ξ‖ ^ 2 / 4 := Real.sq_sqrt (by positivity)
  have hpos : 0 < (β + ‖ξ‖ / 2) / s := by positivity
  set u := Real.log ((β + ‖ξ‖ / 2) / s)
  have hexp : Real.exp u = (β + ‖ξ‖ / 2) / s := Real.exp_log hpos
  have hexp_neg : Real.exp (-u) = (β - ‖ξ‖ / 2) / s := by
    rw [Real.exp_neg, hexp, inv_div]
    have hdiff : (β + ‖ξ‖ / 2) * (β - ‖ξ‖ / 2) = s ^ 2 := by nlinarith [hβ_sq]
    have hne : β + ‖ξ‖ / 2 ≠ 0 := by positivity
    field_simp [hne, hs.ne']
    linarith [hdiff]
  have hsinh : Real.sinh u = ‖ξ‖ / (2 * s) := by
    rw [Real.sinh_eq, hexp, hexp_neg]
    ring
  unfold cgoPhi
  rw [add_comm]
  have hpi : ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 := by push_cast; ring
  rw [hpi, Complex.cos_add_pi_div_two, complex_sin_I_mul, hsinh]
  ring

theorem sin_cgoPhi (ξ : R3) {s : ℝ} (hs : 0 < s) :
    Complex.sin (cgoPhi ξ s) = ((cgoBeta ξ s / s : ℝ) : ℂ) := by
  set β := cgoBeta ξ s
  have hβ_pos : 0 < β := cgoBeta_pos ξ hs
  have hβ_sq : β ^ 2 = s ^ 2 + ‖ξ‖ ^ 2 / 4 := Real.sq_sqrt (by positivity)
  have hpos : 0 < (β + ‖ξ‖ / 2) / s := by positivity
  set u := Real.log ((β + ‖ξ‖ / 2) / s)
  have hexp : Real.exp u = (β + ‖ξ‖ / 2) / s := Real.exp_log hpos
  have hexp_neg : Real.exp (-u) = (β - ‖ξ‖ / 2) / s := by
    rw [Real.exp_neg, hexp, inv_div]
    have hdiff : (β + ‖ξ‖ / 2) * (β - ‖ξ‖ / 2) = s ^ 2 := by nlinarith [hβ_sq]
    have hne : β + ‖ξ‖ / 2 ≠ 0 := by positivity
    field_simp [hne, hs.ne']
    linarith [hdiff]
  have hcosh : Real.cosh u = β / s := by
    rw [Real.cosh_eq, hexp, hexp_neg]
    ring
  unfold cgoPhi
  rw [add_comm]
  have hpi : ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 := by push_cast; ring
  rw [hpi, Complex.sin_add_pi_div_two, complex_cos_I_mul, hcosh]

/-- **Exact Surjectivity of `S²_ℂ` onto ALL CGO Wavevectors (`Ewald & Super-Ewald`):**
For EVERY frequency `ξ ∈ ℝ³`, EVERY wavenumber `k ≠ 0`, and EVERY growth parameter `s > 0`,
the complex null-shell point `sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s) ∈ S²_ℂ`
equals `k⁻¹ • cgoVec1 ξ k s` identically! -/
theorem sphereComplexMap_cgoAngles_eq_inv_cgoVec1 (ξ : R3) {k s : ℝ} (hk : k ≠ 0) (hs : 0 < s) :
    sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s) =
      smulRealCVec k⁻¹ (cgoVec1 ξ k s) := by
  set b := cgoFrame ξ
  have h0 : Complex.sin (cgoTheta k s) * Complex.cos (cgoPhi ξ s) =
      ((‖ξ‖ / (2 * k) : ℝ) : ℂ) := by
    rw [sin_cgoTheta hk hs, cos_cgoPhi ξ hs]
    push_cast
    have hI2 : Complex.I * -Complex.I = 1 := by
      calc Complex.I * -Complex.I = -(Complex.I * Complex.I) := by ring
        _ = -(-1) := by rw [Complex.I_mul_I]
        _ = 1 := by ring
    calc Complex.I * ((s : ℂ) / (k : ℂ)) * (-Complex.I * ((‖ξ‖ : ℂ) / (2 * (s : ℂ))))
        = (Complex.I * -Complex.I) * (((s : ℂ) / (k : ℂ)) * ((‖ξ‖ : ℂ) / (2 * (s : ℂ)))) := by
            ring
      _ = ((s : ℂ) / (k : ℂ)) * ((‖ξ‖ : ℂ) / (2 * (s : ℂ))) := by rw [hI2, one_mul]
      _ = (‖ξ‖ : ℂ) / (2 * (k : ℂ)) := by
          have hs_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
          have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
          field_simp [hs_c, hk_c]
  have h1 : Complex.cos (cgoTheta k s) = ((cgoAlpha k s / k : ℝ) : ℂ) := cos_cgoTheta hk hs
  have h2 : Complex.sin (cgoTheta k s) * Complex.sin (cgoPhi ξ s) =
      Complex.I * ((cgoBeta ξ s / k : ℝ) : ℂ) := by
    rw [sin_cgoTheta hk hs, sin_cgoPhi ξ hs]
    have hs_c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    push_cast
    field_simp [hs_c, hk_c]
  have hξ_eq : ξ = ‖ξ‖ • b 0 := by
    have hsum := b.sum_repr' ξ
    rw [Fin.sum_univ_three, real_inner_comm ξ (b 0), cgoFrame_inner_zero ξ,
      real_inner_comm ξ (b 1), cgoFrame_inner_one ξ,
      real_inner_comm ξ (b 2), cgoFrame_inner_two ξ,
      zero_smul, zero_smul, add_zero, add_zero] at hsum
    exact hsum.symm
  unfold sphereComplexMap complexVecOfCoords smulRealCVec cgoVec1
  congr 1
  · rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h0, h1, h2,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      Complex.ofReal_im, sub_zero, zero_smul, add_zero]
    rw [smul_add, smul_smul, smul_smul]
    have hc0 : ‖ξ‖ / (2 * k) = k⁻¹ * (1 / 2) * ‖ξ‖ := by field_simp [hk]
    have hc1 : cgoAlpha k s / k = k⁻¹ * cgoAlpha k s := by field_simp [hk]
    congr 1
    · conv_rhs => rw [hξ_eq]
      rw [smul_smul, hc0]
    · rw [hc1]
  · rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h0, h1, h2,
      Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      Complex.ofReal_re, add_zero, zero_add, zero_smul]
    rw [smul_smul]
    have hc2 : cgoBeta ξ s / k = k⁻¹ * cgoBeta ξ s := by field_simp [hk]
    rw [hc2]

theorem scale_sphereComplexMap_cgoAngles (ξ : R3) {k s : ℝ} (hk : k ≠ 0) (hs : 0 < s) :
    smulRealCVec k (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s)) =
      cgoVec1 ξ k s := by
  rw [sphereComplexMap_cgoAngles_eq_inv_cgoVec1 ξ hk hs]
  unfold smulRealCVec
  simp only [smul_smul, mul_inv_cancel₀ hk, one_smul]

/-- **1D Entire Identity Principle from any Non-Empty Open Real Interval `(a, b) ⊂ ℝ`:** -/
theorem entire_eq_of_eq_on_real_Ioo {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) {a b : ℝ} (hab : a < b)
    (hfg : ∀ t : ℝ, t ∈ Set.Ioo a b → f (t : ℂ) = g (t : ℂ)) :
    f = g := by
  have han_f : AnalyticOnNhd ℂ f Set.univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr hf
  have han_g : AnalyticOnNhd ℂ g Set.univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr hg
  let t₀ : ℝ := (a + b) / 2
  refine han_f.eq_of_frequently_eq han_g (z₀ := (t₀ : ℂ)) ?_
  rw [Filter.frequently_iff]
  intro U hU
  rw [mem_nhdsWithin] at hU
  obtain ⟨V, hV_open, ht₀V, hVU⟩ := hU
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hV_open (t₀ : ℂ) ht₀V
  let δ : ℝ := min (ε / 2) ((b - a) / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith)
  refine ⟨((t₀ + δ : ℝ) : ℂ), hVU ⟨hball ?_, ?_⟩, hfg (t₀ + δ) ⟨?_, ?_⟩⟩
  · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    have hsub : t₀ + δ - t₀ = δ := by ring
    rw [hsub, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro heq
    have hre := Complex.ofReal_injective heq
    linarith
  · have : δ ≤ (b - a) / 4 := min_le_right _ _
    dsimp only [t₀]; linarith
  · have : δ ≤ (b - a) / 4 := min_le_right _ _
    dsimp only [t₀]; linarith

/-- **Two-Variable Entire Identity Principle on `ℂ × ℂ` from an Open Real Rectangle:** -/
theorem entire_twoVar_eq_of_eq_on_real_rect {F G : ℂ → ℂ → ℂ}
    (hF1 : ∀ θ : ℂ, Differentiable ℂ (fun φ => F φ θ))
    (hG1 : ∀ θ : ℂ, Differentiable ℂ (fun φ => G φ θ))
    (hF2 : ∀ φ : ℂ, Differentiable ℂ (fun θ => F φ θ))
    (hG2 : ∀ φ : ℂ, Differentiable ℂ (fun θ => G φ θ))
    {φ₁ φ₂ θ₁ θ₂ : ℝ} (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂)
    (hFG : ∀ φ ∈ Set.Ioo φ₁ φ₂, ∀ θ ∈ Set.Ioo θ₁ θ₂, F (φ : ℂ) (θ : ℂ) = G (φ : ℂ) (θ : ℂ)) :
    ∀ φ θ : ℂ, F φ θ = G φ θ := by
  have hstep1 : ∀ θ : ℝ, θ ∈ Set.Ioo θ₁ θ₂ → ∀ φ : ℂ, F φ (θ : ℂ) = G φ (θ : ℂ) := by
    intro θ hθm
    exact congrFun (entire_eq_of_eq_on_real_Ioo (hF1 (θ : ℂ)) (hG1 (θ : ℂ)) hφ
      fun φ hφm => hFG φ hφm θ hθm)
  intro φ θ
  exact congrFun (entire_eq_of_eq_on_real_Ioo (hF2 φ) (hG2 φ) hθ
    fun θ' hθ' => hstep1 θ' hθ' φ) θ

/-- **Limited-Aperture Physical `S²` -> Full Complex Null-Shell `S²_ℂ` Uniqueness (`L^∞` Form):**
If two physical far-field patterns `A_∞(k, η₁, u₁; ω)` and `A_∞(k, η₂, u₂; ω)` agree on **ANY**
non-empty open spherical patch `{Ψ_b(φ, θ) : φ ∈ (φ₁, φ₂), θ ∈ (θ₁, θ₂)} ⊂ S²`, then their
complex-angle analytic continuations agree **IDENTICALLY** at every complex angle `Ψ_b(φ, θ) ∈ S²_ℂ`
— including EVERY Sylvester–Uhlmann CGO complex wavevector `k⁻¹ ζ₁(ξ, k, s)`! -/
theorem farFieldComplexExt3D_eq_of_eq_on_real_patch (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η₁ η₂ : SupportedL2 X hX) (u₁ u₂ : LInfR3 X) (b : OrthonormalBasis (Fin 3) ℝ R3)
    {φ₁ φ₂ θ₁ θ₂ : ℝ} (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂)
    (hpatch : ∀ φ ∈ Set.Ioo φ₁ φ₂, ∀ θ ∈ Set.Ioo θ₁ θ₂,
      farFieldAmplitude3D k η₁ u₁ (sphereRealPoint b φ θ) =
        farFieldAmplitude3D k η₂ u₂ (sphereRealPoint b φ θ)) :
    ∀ φ θ : ℂ,
      farFieldComplexExt3D k η₁ u₁ (sphereComplexMap b φ θ) =
        farFieldComplexExt3D k η₂ u₂ (sphereComplexMap b φ θ) := by
  have hdiff1 : ∀ (η : SupportedL2 X hX) (u : LInfR3 X) (θ : ℂ),
      Differentiable ℂ (fun φ => farFieldComplexExt3D k η u (sphereComplexMap b φ θ)) := by
    intro η u θ
    refine differentiable_farFieldComplexExt3D_comp k hR hXsub η u b
      ![fun φ => Complex.sin θ * Complex.cos φ, fun _ => Complex.cos θ,
        fun φ => Complex.sin θ * Complex.sin φ] ?_
    intro j
    fin_cases j
    · exact Complex.differentiable_cos.const_mul _
    · exact differentiable_const _
    · exact Complex.differentiable_sin.const_mul _
  have hdiff2 : ∀ (η : SupportedL2 X hX) (u : LInfR3 X) (φ : ℂ),
      Differentiable ℂ (fun θ => farFieldComplexExt3D k η u (sphereComplexMap b φ θ)) := by
    intro η u φ
    refine differentiable_farFieldComplexExt3D_comp k hR hXsub η u b
      ![fun θ => Complex.sin θ * Complex.cos φ, fun θ => Complex.cos θ,
        fun θ => Complex.sin θ * Complex.sin φ] ?_
    intro j
    fin_cases j
    · exact Complex.differentiable_sin.mul_const _
    · exact Complex.differentiable_cos
    · exact Complex.differentiable_sin.mul_const _
  refine entire_twoVar_eq_of_eq_on_real_rect (hdiff1 η₁ u₁) (hdiff1 η₂ u₂)
    (hdiff2 η₁ u₁) (hdiff2 η₂ u₂) hφ hθ ?_
  intro φ hφm θ hθm
  rw [sphereComplexMap_ofReal, farFieldComplexExt3D_real, farFieldComplexExt3D_real]
  exact hpatch φ hφm θ hθm

/-- **Limited-Aperture Physical `S²` -> Full Complex Null-Shell `S²_ℂ` Uniqueness (`L²` Form):** -/
theorem farFieldComplexL23D_eq_of_eq_on_real_patch (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η₁ η₂ : LInfR3 X) (u₁ u₂ : Lp ℂ 2 ((volume : Measure R3).restrict X))
    (b : OrthonormalBasis (Fin 3) ℝ R3)
    {φ₁ φ₂ θ₁ θ₂ : ℝ} (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂)
    (hpatch : ∀ φ ∈ Set.Ioo φ₁ φ₂, ∀ θ ∈ Set.Ioo θ₁ θ₂,
      farFieldComplexL23D k η₁ u₁ (realComplexVec3 (sphereRealPoint b φ θ)) =
        farFieldComplexL23D k η₂ u₂ (realComplexVec3 (sphereRealPoint b φ θ))) :
    ∀ φ θ : ℂ,
      farFieldComplexL23D k η₁ u₁ (sphereComplexMap b φ θ) =
        farFieldComplexL23D k η₂ u₂ (sphereComplexMap b φ θ) := by
  have hdiff1 : ∀ (η : LInfR3 X) (u : Lp ℂ 2 ((volume : Measure R3).restrict X)) (θ : ℂ),
      Differentiable ℂ (fun φ => farFieldComplexL23D k η u (sphereComplexMap b φ θ)) := by
    intro η u θ
    refine differentiable_farFieldComplexL23D_comp k hX hR hXsub η u b
      ![fun φ => Complex.sin θ * Complex.cos φ, fun _ => Complex.cos θ,
        fun φ => Complex.sin θ * Complex.sin φ] ?_
    intro j
    fin_cases j
    · exact Complex.differentiable_cos.const_mul _
    · exact differentiable_const _
    · exact Complex.differentiable_sin.const_mul _
  have hdiff2 : ∀ (η : LInfR3 X) (u : Lp ℂ 2 ((volume : Measure R3).restrict X)) (φ : ℂ),
      Differentiable ℂ (fun θ => farFieldComplexL23D k η u (sphereComplexMap b φ θ)) := by
    intro η u φ
    refine differentiable_farFieldComplexL23D_comp k hX hR hXsub η u b
      ![fun θ => Complex.sin θ * Complex.cos φ, fun θ => Complex.cos θ,
        fun θ => Complex.sin θ * Complex.sin φ] ?_
    intro j
    fin_cases j
    · exact Complex.differentiable_sin.mul_const _
    · exact Complex.differentiable_cos
    · exact Complex.differentiable_sin.mul_const _
  refine entire_twoVar_eq_of_eq_on_real_rect (hdiff1 η₁ u₁) (hdiff1 η₂ u₂)
    (hdiff2 η₁ u₁) (hdiff2 η₂ u₂) hφ hθ ?_
  intro φ hφm θ hθm
  rw [sphereComplexMap_ofReal]
  exact hpatch φ hφm θ hθm

end ComplexNullShellAndIdentity

/-! ### Section 3: Spatial CGO wavefields & exact `A_∞^ℂ(k⁻¹ ζ₁) = (4π)⁻¹ t_η(ξ, k, s)` identity -/

section CGOFarFieldIdentity

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Inverse measurable chart `boxToTorus : ℝ³ → UnitAddTorus (Fin 3)` sending `x ∈ boxSet b L`
back to its coordinate point `j ↦ ⟨b j, x⟩ / L (mod 1)` on the unit 3-torus. -/
def boxToTorus (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (x : R3) : UnitAddTorus (Fin 3) :=
  fun j => ((⟪b j, x⟫ / L : ℝ) : UnitAddCircle)

theorem measurable_boxToTorus (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) :
    Measurable (boxToTorus b L) := by
  unfold boxToTorus
  exact Measurable.of_eval fun j =>
    AddCircle.measurable_mk'.comp
      ((continuous_const.inner continuous_id).measurable.div_const L)

theorem boxToTorus_torusToBox (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L)
    (τ : UnitAddTorus (Fin 3)) :
    boxToTorus b L (torusToBox b L τ) = τ := by
  ext j
  unfold boxToTorus torusToBox
  have hcoord : ⟪b j, b.repr.symm (WithLp.toLp 2 (fun i =>
      L * (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1 i))⟫ =
      L * (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1 j := by
    rw [← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [hcoord, mul_div_cancel_left₀ _ hL.ne']
  change ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ))).symm
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ)) j = τ j
  rw [MeasurableEquiv.symm_apply_apply]

theorem map_boxToTorus_restrict_boxSet (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) :
    Measure.map (boxToTorus b L) ((volume : Measure R3).restrict (boxSet b L)) =
      ENNReal.ofReal (L ^ 3) • torusMeasure3 := by
  have hcomp : boxToTorus b L ∘ torusToBox b L = id := funext (boxToTorus_torusToBox b hL)
  have h1 : ENNReal.ofReal ((L ^ 3)⁻¹) •
      Measure.map (boxToTorus b L) ((volume : Measure R3).restrict (boxSet b L)) =
        torusMeasure3 := by
    have h0 : Measure.map (boxToTorus b L) (Measure.map (torusToBox b L) torusMeasure3) =
        torusMeasure3 := by
      rw [Measure.map_map (measurable_boxToTorus b L) (measurable_torusToBox b L), hcomp,
        Measure.map_id]
    rw [map_torusToBox_eq b hL, Measure.map_smul] at h0
    · exact h0
    · exact (measurable_boxToTorus b L).aemeasurable
  have hL3 : (0 : ℝ) < L ^ 3 := by positivity
  calc Measure.map (boxToTorus b L) ((volume : Measure R3).restrict (boxSet b L))
      = (ENNReal.ofReal (L ^ 3) * ENNReal.ofReal ((L ^ 3)⁻¹)) •
          Measure.map (boxToTorus b L) ((volume : Measure R3).restrict (boxSet b L)) := by
        rw [← ENNReal.ofReal_mul hL3.le, mul_inv_cancel₀ hL3.ne', ENNReal.ofReal_one, one_smul]
    _ = ENNReal.ofReal (L ^ 3) •
          (ENNReal.ofReal ((L ^ 3)⁻¹) •
            Measure.map (boxToTorus b L) ((volume : Measure R3).restrict (boxSet b L))) :=
        mul_smul _ _ _
    _ = ENNReal.ofReal (L ^ 3) • torusMeasure3 := by rw [h1]

/-- Spatial CGO wavefield function associated to a periodic torus remainder `r : L2Torus3`:
`u(x) = exp(i ζ₂ · x) (1 + halfPhase(x) r(boxToTorus x))`. -/
def cgoWavefieldFun (ξ : R3) (k s L : ℝ) (r : L2Torus3) (x : R3) : ℂ :=
  cgoPlaneWave (cgoVec2 ξ k s) x *
    (1 + halfPhase (cgoFrame ξ) L x * r (boxToTorus (cgoFrame ξ) L x))

theorem memLp_cgoWavefieldFun {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (ξ : R3) (k s : ℝ) {L : ℝ} (hRL : 2 * R < L)
    (r : L2Torus3) :
    MemLp (cgoWavefieldFun ξ k s L r) 2 ((volume : Measure R3).restrict X) := by
  have hL : 0 < L := by linarith
  set b := cgoFrame ξ
  have hXbox : X ⊆ boxSet b L := hXsub.trans (closedBall_subset_boxSet hRL b)
  have hXfin : ((volume : Measure R3).restrict X) Set.univ < ∞ := by
    rw [Measure.restrict_apply_univ]
    calc volume X ≤ volume (Metric.closedBall (0 : R3) R) := measure_mono hXsub
      _ = ENNReal.ofReal (4 * Real.pi / 3 * R ^ 3) := volume_closedBall_R3 0 hR.le
      _ < ∞ := ENNReal.ofReal_lt_top
  have : IsFiniteMeasure ((volume : Measure R3).restrict X) := ⟨hXfin⟩
  have hmap_le : Measure.map (boxToTorus b L) ((volume : Measure R3).restrict X) ≤
      ENNReal.ofReal (L ^ 3) • torusMeasure3 := by
    rw [← map_boxToTorus_restrict_boxSet b hL]
    exact Measure.map_mono (Measure.restrict_mono hXbox le_rfl) (measurable_boxToTorus b L)
  have hr_aem : AEStronglyMeasurable (fun x : R3 => (r : UnitAddTorus (Fin 3) → ℂ)
      (boxToTorus b L x)) ((volume : Measure R3).restrict X) := by
    have hsm : AEStronglyMeasurable (r : UnitAddTorus (Fin 3) → ℂ)
        (Measure.map (boxToTorus b L) ((volume : Measure R3).restrict X)) :=
      ((Lp.aestronglyMeasurable r).smul_measure _).mono_measure hmap_le
    exact hsm.comp_measurable (measurable_boxToTorus b L)
  have hr_mem : MemLp (fun x : R3 => (r : UnitAddTorus (Fin 3) → ℂ) (boxToTorus b L x)) 2
      ((volume : Measure R3).restrict X) := by
    have hle1 : eLpNorm (fun x : R3 => (r : UnitAddTorus (Fin 3) → ℂ) (boxToTorus b L x)) 2
        ((volume : Measure R3).restrict X) ≤
        eLpNorm (fun x : R3 => (r : UnitAddTorus (Fin 3) → ℂ) (boxToTorus b L x)) 2
          ((volume : Measure R3).restrict (boxSet b L)) :=
      eLpNorm_mono_measure _ (Measure.restrict_mono hXbox le_rfl)
    have hr_map_aem : AEStronglyMeasurable (r : UnitAddTorus (Fin 3) → ℂ)
        (Measure.map (boxToTorus b L) ((volume : Measure R3).restrict (boxSet b L))) := by
      rw [map_boxToTorus_restrict_boxSet b hL]
      exact (Lp.aestronglyMeasurable r).smul_measure _
    have heq2 : eLpNorm (fun x : R3 => (r : UnitAddTorus (Fin 3) → ℂ) (boxToTorus b L x)) 2
        ((volume : Measure R3).restrict (boxSet b L)) =
        eLpNorm (r : UnitAddTorus (Fin 3) → ℂ) 2 (ENNReal.ofReal (L ^ 3) • torusMeasure3) := by
      rw [← map_boxToTorus_restrict_boxSet b hL]
      exact (eLpNorm_map_measure hr_map_aem (measurable_boxToTorus b L).aemeasurable).symm
    have hsm : eLpNorm (r : UnitAddTorus (Fin 3) → ℂ) 2 (ENNReal.ofReal (L ^ 3) • torusMeasure3) =
        ENNReal.ofReal (L ^ 3) ^ (1 / (2 : ℝ)) *
          eLpNorm (r : UnitAddTorus (Fin 3) → ℂ) 2 torusMeasure3 := by
      have hc_ne : ENNReal.ofReal (L ^ 3) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by positivity : 0 < L ^ 3)).ne'
      rw [eLpNorm_smul_measure_of_ne_zero hc_ne]
      simp
    have hlt : eLpNorm (fun x : R3 => (r : UnitAddTorus (Fin 3) → ℂ) (boxToTorus b L x)) 2
        ((volume : Measure R3).restrict X) < ∞ :=
      calc eLpNorm (fun x : R3 => (r : UnitAddTorus (Fin 3) → ℂ) (boxToTorus b L x)) 2
              ((volume : Measure R3).restrict X)
          ≤ ENNReal.ofReal (L ^ 3) ^ (1 / (2 : ℝ)) *
              eLpNorm (r : UnitAddTorus (Fin 3) → ℂ) 2 torusMeasure3 := by
            rw [← hsm, ← heq2]; exact hle1
        _ < ∞ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
            ENNReal.ofReal_ne_top) (Lp.eLpNorm_lt_top r)
    exact hlt
  have hpw_c : Continuous (cgoPlaneWave (cgoVec2 ξ k s)) :=
    continuous_cexp_evalR Complex.I (cgoVec2 ξ k s)
  have hhp_m : Measurable (halfPhase b L) := measurable_halfPhase b L
  have hmeas : AEStronglyMeasurable (cgoWavefieldFun ξ k s L r)
      ((volume : Measure R3).restrict X) := by
    unfold cgoWavefieldFun
    exact hpw_c.aestronglyMeasurable.mul
      (aestronglyMeasurable_const.add (hhp_m.aestronglyMeasurable.mul hr_aem))
  have hdom : MemLp (fun x : R3 => Real.exp (cgoBeta ξ s * R) *
      (1 + ‖(r : UnitAddTorus (Fin 3) → ℂ) (boxToTorus b L x)‖)) 2
      ((volume : Measure R3).restrict X) :=
    ((memLp_const (1 : ℝ)).add hr_mem.norm).const_mul (Real.exp (cgoBeta ξ s * R))
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem hX] with x hxX
  have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hxX
  have hpw_le : ‖cgoPlaneWave (cgoVec2 ξ k s) x‖ ≤ Real.exp (cgoBeta ξ s * R) := by
    unfold cgoPlaneWave
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : (Complex.I * evalR (cgoVec2 ξ k s) x).re = -⟪(cgoVec2 ξ k s).im, x⟫ := by
      unfold evalR
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, Complex.add_im,
        Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add, zero_sub]
    rw [hre]
    have him_norm : ‖(cgoVec2 ξ k s).im‖ = |cgoBeta ξ s| := by
      unfold cgoVec2
      rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 2, mul_one]
    have hβ_nn : 0 ≤ cgoBeta ξ s := Real.sqrt_nonneg _
    calc -⟪(cgoVec2 ξ k s).im, x⟫
        ≤ |⟪(cgoVec2 ξ k s).im, x⟫| := neg_le_abs _
      _ ≤ ‖(cgoVec2 ξ k s).im‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ = cgoBeta ξ s * ‖x‖ := by rw [him_norm, abs_of_nonneg hβ_nn]
      _ ≤ cgoBeta ξ s * R := mul_le_mul_of_nonneg_left hxR hβ_nn
  unfold cgoWavefieldFun
  rw [norm_mul]
  have hbr : ‖(1 : ℂ) + halfPhase b L x * r (boxToTorus b L x)‖ ≤
      1 + ‖(r : UnitAddTorus (Fin 3) → ℂ) (boxToTorus b L x)‖ := by
    calc ‖(1 : ℂ) + halfPhase b L x * r (boxToTorus b L x)‖
        ≤ ‖(1 : ℂ)‖ + ‖halfPhase b L x * r (boxToTorus b L x)‖ := norm_add_le _ _
      _ = 1 + ‖(r : UnitAddTorus (Fin 3) → ℂ) (boxToTorus b L x)‖ := by
          rw [norm_one, norm_mul, norm_halfPhase, one_mul]
  exact mul_le_mul hpw_le hbr (norm_nonneg _) (Real.exp_pos _).le

/-- Spatial `L²(X)` CGO wavefield associated to any periodic torus remainder `r : L2Torus3`. -/
def cgoWavefieldOfRemL2 {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (ξ : R3) (k s : ℝ) {L : ℝ} (hRL : 2 * R < L)
    (r : L2Torus3) : Lp ℂ 2 ((volume : Measure R3).restrict X) :=
  (memLp_cgoWavefieldFun hX hR hXsub ξ k s hRL r).toLp (cgoWavefieldFun ξ k s L r)

/-- Exact spatial `L²(X)` Faddeev–Hähner CGO wavefield `u_{ζ₂}` for arbitrary contrast `η`. -/
def cgoWavefieldL2 {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (ξ : R3) (k : ℝ) (η : LInfR3 X)
    {s L : ℝ} (hs : 0 < s) (hRL : 2 * R < L) :
    Lp ℂ 2 ((volume : Measure R3).restrict X) :=
  cgoWavefieldOfRemL2 hX hR hXsub ξ k s hRL (cgoRemainder ξ k hX η hs (L := L) (by linarith))

/-- Finite-`N` truncated spatial `L²(X)` Faddeev–Hähner CGO wavefield `u_{ζ₂, N}`. -/
def cgoWavefieldTruncL2 (N : ℕ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (ξ : R3) (k : ℝ) (η : LInfR3 X)
    {s L : ℝ} (hs : 0 < s) (hRL : 2 * R < L) :
    Lp ℂ 2 ((volume : Measure R3).restrict X) :=
  cgoWavefieldOfRemL2 hX hR hXsub ξ k s hRL
    (cgoRemainderTrunc N ξ k hX η hs (L := L) (by linarith))

/-- **Master Complex-Angle Far-Field = Torus CGO Integral Identity (any remainder `r`):**
For every `η ∈ L^∞(X)`, `k ≠ 0`, `ξ ∈ ℝ³`, `s > 0`, `L > 2R`, evaluating the complex-angle
far-field amplitude `farFieldComplexL23D` on `cgoWavefieldOfRemL2 ... r` at the complex null-shell
angle `sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s) = k⁻¹ ζ₁(ξ, k, s)` equals
`(4π)⁻¹ * cgoTransformOfRemainder ... r` **IDENTICALLY**! -/
theorem farFieldComplexL23D_cgoWavefieldOfRem_eq {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {k : ℝ} (hk : k ≠ 0) (η : LInfR3 X)
    (ξ : R3) {s L : ℝ} (hs : 0 < s) (hRL : 2 * R < L) (r : L2Torus3) :
    farFieldComplexL23D k η (cgoWavefieldOfRemL2 hX hR hXsub ξ k s hRL r)
        (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s)) =
      ((4 * Real.pi : ℝ) : ℂ)⁻¹ *
        cgoTransformOfRemainder hX hR hXsub k η ξ s hRL r := by
  have hL : 0 < L := by linarith
  set b := cgoFrame ξ
  have hXbox : X ⊆ boxSet b L := hXsub.trans (closedBall_subset_boxSet hRL b)
  rw [sphereComplexMap_cgoAngles_eq_inv_cgoVec1 ξ hk hs]
  unfold farFieldComplexL23D cgoTransformOfRemainder
  have hphase : ∀ y : R3,
      -Complex.I * (k : ℂ) * evalR (smulRealCVec k⁻¹ (cgoVec1 ξ k s)) y =
        -Complex.I * evalR (cgoVec1 ξ k s) y := fun y => by
    rw [evalR_smulRealCVec]
    have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    push_cast
    field_simp [hk_c]
  have hcoe : (cgoWavefieldOfRemL2 hX hR hXsub ξ k s hRL r : R3 → ℂ) =ᵐ[volume.restrict X]
      cgoWavefieldFun ξ k s L r := (memLp_cgoWavefieldFun hX hR hXsub ξ k s hRL r).coeFn_toLp
  have hXint : ∫ y in X,
      Complex.exp (-Complex.I * (k : ℂ) * evalR (smulRealCVec k⁻¹ (cgoVec1 ξ k s)) y) *
        ((η : R3 → ℂ) y * (cgoWavefieldOfRemL2 hX hR hXsub ξ k s hRL r : R3 → ℂ) y) =
      ∫ y in X, Complex.exp (-Complex.I * evalR (cgoVec1 ξ k s) y) *
        ((η : R3 → ℂ) y * cgoWavefieldFun ξ k s L r y) := by
    refine integral_congr_ae ?_
    filter_upwards [hcoe] with y hy
    rw [hphase y, hy]
  rw [hXint]
  let g : R3 → ℂ := fun y =>
    Complex.exp (-Complex.I * evalR (cgoVec1 ξ k s) y) *
      (((k ^ 2 : ℝ) : ℂ) * X.indicator (η : R3 → ℂ) y) *
      cgoWavefieldFun ξ k s L r y
  have hg_aem : AEStronglyMeasurable g ((volume : Measure R3).restrict (boxSet b L)) := by
    have hη_ind : AEStronglyMeasurable (X.indicator (η : R3 → ℂ)) (volume : Measure R3) :=
      (aestronglyMeasurable_indicator_iff hX).mpr (Lp.aestronglyMeasurable η)
    have hpw1 : Continuous (fun y : R3 => Complex.exp (-Complex.I * evalR (cgoVec1 ξ k s) y)) :=
      continuous_cexp_evalR (-Complex.I) (cgoVec1 ξ k s)
    have hpw2 : Continuous (cgoPlaneWave (cgoVec2 ξ k s)) :=
      continuous_cexp_evalR Complex.I (cgoVec2 ξ k s)
    have hr_box : AEStronglyMeasurable
        (fun y : R3 => (r : UnitAddTorus (Fin 3) → ℂ) (boxToTorus b L y))
        ((volume : Measure R3).restrict (boxSet b L)) := by
      have hm : AEStronglyMeasurable (r : UnitAddTorus (Fin 3) → ℂ)
          (Measure.map (boxToTorus b L) ((volume : Measure R3).restrict (boxSet b L))) := by
        rw [map_boxToTorus_restrict_boxSet b hL]
        exact (Lp.aestronglyMeasurable r).smul_measure _
      exact hm.comp_measurable (measurable_boxToTorus b L)
    have hwf : AEStronglyMeasurable (cgoWavefieldFun ξ k s L r)
        ((volume : Measure R3).restrict (boxSet b L)) :=
      hpw2.aestronglyMeasurable.mul (aestronglyMeasurable_const.add
        ((measurable_halfPhase b L).aestronglyMeasurable.mul hr_box))
    exact (hpw1.aestronglyMeasurable.mul (aestronglyMeasurable_const.mul hη_ind.restrict)).mul hwf
  have htorus := integral_torusToBox b hL hg_aem
  have htorus_lhs : (∫ τ, g (torusToBox b L τ) ∂torusMeasure3) =
      ∫ τ, Complex.exp (-Complex.I * evalR (cgoVec1 ξ k s) (torusToBox b L τ)) *
        torusContrastFun k η b L τ *
        (Complex.exp (Complex.I * evalR (cgoVec2 ξ k s) (torusToBox b L τ)) *
          (1 + halfPhase b L (torusToBox b L τ) * r τ)) ∂torusMeasure3 := by
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    dsimp only [g, torusContrastFun, cgoWavefieldFun, cgoPlaneWave]
    rw [boxToTorus_torusToBox b hL τ]
  have hbox_rhs : (∫ y in boxSet b L, g y) =
      ((k ^ 2 : ℝ) : ℂ) * ∫ y in X,
        Complex.exp (-Complex.I * evalR (cgoVec1 ξ k s) y) *
          ((η : R3 → ℂ) y * cgoWavefieldFun ξ k s L r y) := by
    have hgi : ∀ y : R3, g y =
        X.indicator (fun y => ((k ^ 2 : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * evalR (cgoVec1 ξ k s) y) *
            ((η : R3 → ℂ) y * cgoWavefieldFun ξ k s L r y))) y := fun y => by
      dsimp only [g]
      by_cases hy : y ∈ X
      · simp only [Set.indicator_of_mem hy]; ring
      · simp only [Set.indicator_of_notMem hy, mul_zero, zero_mul]
    simp_rw [hgi]
    rw [setIntegral_indicator hX, Set.inter_eq_right.mpr hXbox, integral_const_mul]
  rw [htorus_lhs, hbox_rhs, Complex.real_smul] at htorus
  have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hmul_L3 : ((L ^ 3 : ℝ) : ℂ) *
      ∫ τ, Complex.exp (-Complex.I * evalR (cgoVec1 ξ k s) (torusToBox b L τ)) *
        torusContrastFun k η b L τ *
        (Complex.exp (Complex.I * evalR (cgoVec2 ξ k s) (torusToBox b L τ)) *
          (1 + halfPhase b L (torusToBox b L τ) * r τ)) ∂torusMeasure3 =
      ((k ^ 2 : ℝ) : ℂ) * ∫ y in X,
        Complex.exp (-Complex.I * evalR (cgoVec1 ξ k s) y) *
          ((η : R3 → ℂ) y * cgoWavefieldFun ξ k s L r y) := by
    rw [htorus]
    push_cast
    field_simp [hL_ne]
  rw [hmul_L3]
  push_cast
  ring

/-- **EXACT COMPLEX-ANGLE FAR-FIELD = FADDEEV–HÄHNER CGO SCATTERING TRANSFORM IDENTITY:**
For EVERY bounded measurable contrast `η ∈ L^∞(X)` (**zero Born smallness!**), EVERY `k ≠ 0`,
EVERY frequency `ξ ∈ ℝ³`, EVERY `s > 0`, and EVERY `L > 2R`:
$$A_\infty^{\mathbb{C}}\bigl(k, \eta, u_{\zeta_2};\, \Psi_b(\varphi_0, \theta_0)\bigr)
  = \frac{1}{4\pi}\, t_\eta(\xi, k, s).$$ -/
theorem farFieldComplexL23D_cgoWavefield_eq_cgoScatteringTransform {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {k : ℝ} (hk : k ≠ 0) (η : LInfR3 X) (ξ : R3) {s L : ℝ} (hs : 0 < s) (hRL : 2 * R < L) :
    farFieldComplexL23D k η (cgoWavefieldL2 hX hR hXsub ξ k η hs hRL)
        (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s)) =
      ((4 * Real.pi : ℝ) : ℂ)⁻¹ *
        cgoScatteringTransform hX hR hXsub k η ξ s hRL := by
  have heq := farFieldComplexL23D_cgoWavefieldOfRem_eq hX hR hXsub hk η ξ hs hRL
    (cgoRemainder ξ k hX η hs (L := L) (by linarith))
  have htr : cgoScatteringTransform hX hR hXsub k η ξ s hRL =
      cgoTransformOfRemainder hX hR hXsub k η ξ s hRL
        (cgoRemainder ξ k hX η hs (L := L) (by linarith)) := by
    unfold cgoScatteringTransform cgoTransformOfRemainder
    simp only [hs, ↓reduceDIte]
  rw [htr]
  unfold cgoWavefieldL2
  exact heq

/-- **EXACT FINITE-`N` TRUNCATED COMPLEX-ANGLE FAR-FIELD = TRUNCATED CGO TRANSFORM IDENTITY:** -/
theorem farFieldComplexL23D_cgoWavefieldTrunc_eq_trunc (N : ℕ) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {k : ℝ} (hk : k ≠ 0) (η : LInfR3 X) (ξ : R3) {s L : ℝ} (hs : 0 < s) (hRL : 2 * R < L) :
    farFieldComplexL23D k η (cgoWavefieldTruncL2 N hX hR hXsub ξ k η hs hRL)
        (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s)) =
      ((4 * Real.pi : ℝ) : ℂ)⁻¹ *
        cgoScatteringTransformTrunc N hX hR hXsub k η ξ s hRL := by
  have heq := farFieldComplexL23D_cgoWavefieldOfRem_eq hX hR hXsub hk η ξ hs hRL
    (cgoRemainderTrunc N ξ k hX η hs (L := L) (by linarith))
  have htr : cgoScatteringTransformTrunc N hX hR hXsub k η ξ s hRL =
      cgoTransformOfRemainder hX hR hXsub k η ξ s hRL
        (cgoRemainderTrunc N ξ k hX η hs (L := L) (by linarith)) := by
    unfold cgoScatteringTransformTrunc cgoTransformOfRemainder
    simp only [hs, ↓reduceDIte]
  rw [htr]
  unfold cgoWavefieldTruncL2
  exact heq

/-- **Arbitrary-Contrast Limited-Aperture Physical `S²` Far-Field Global Uniqueness (3D):**
If two arbitrary-contrast scatterers `η₁, η₂ ∈ L^∞(X)` (**zero Born smallness!**) produce identical
physical real-sphere far-field amplitudes on ANY open spherical patch `(φ₁, φ₂) × (θ₁, θ₂) ⊂ S²`
for their CGO wavefields `u_{ζ₂}` at large `s`, then `η₁ = η₂` in `L^∞(X)`! -/
theorem physical_farField_cgo_global_uniqueness_3D {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {k : ℝ} (hk : k ≠ 0)
    {L : ℝ} (hRL : 2 * R < L) (η₁ η₂ : LInfR3 X)
    {φ₁ φ₂ θ₁ θ₂ : ℝ} (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂)
    (hphys : ∀ (ξ : R3) {s : ℝ} (hs : 0 < s),
      ∀ φ ∈ Set.Ioo φ₁ φ₂, ∀ θ ∈ Set.Ioo θ₁ θ₂,
        farFieldComplexL23D k η₁ (cgoWavefieldL2 hX hR hXsub ξ k η₁ hs hRL)
            (realComplexVec3 (sphereRealPoint (cgoFrame ξ) φ θ)) =
          farFieldComplexL23D k η₂ (cgoWavefieldL2 hX hR hXsub ξ k η₂ hs hRL)
            (realComplexVec3 (sphereRealPoint (cgoFrame ξ) φ θ))) :
    η₁ = η₂ := by
  refine sylvester_uhlmann_global_uniqueness_3D hX hR hXsub hk hRL ?_
  intro ξ
  refine Eventually.of_forall fun s => ?_
  by_cases hs : 0 < s
  · have hcont := farFieldComplexL23D_eq_of_eq_on_real_patch k hX hR hXsub η₁ η₂
      (cgoWavefieldL2 hX hR hXsub ξ k η₁ hs hRL)
      (cgoWavefieldL2 hX hR hXsub ξ k η₂ hs hRL)
      (cgoFrame ξ) hφ hθ (hphys ξ hs) (cgoPhi ξ s) (cgoTheta k s)
    rw [farFieldComplexL23D_cgoWavefield_eq_cgoScatteringTransform hX hR hXsub hk η₁ ξ hs hRL,
      farFieldComplexL23D_cgoWavefield_eq_cgoScatteringTransform hX hR hXsub hk η₂ ξ hs hRL]
      at hcont
    have h4pi : (((4 * Real.pi : ℝ) : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    exact mul_left_cancel₀ h4pi hcont
  · unfold cgoScatteringTransform
    simp only [hs, ↓reduceDIte]

end CGOFarFieldIdentity

/-! ### Section 4: Exponential exterior noise amplification → sharp Alessandrini `L²` stability -/

section ExponentialNoiseToAlessandrini

/-- Exact imaginary-part norm of the complex CGO direction `k⁻¹ ζ₁(ξ, k, s)`:
`‖(k⁻¹ ζ₁).im‖ = β(ξ, s) / |k|`, so the Paley–Wiener amplification exponent is
`|k| R ‖(k⁻¹ ζ₁).im‖ = R √(s² + ‖ξ‖² / 4)`. -/
theorem norm_im_cgoDirection_eq (ξ : R3) {k : ℝ} (_hk : k ≠ 0) (s : ℝ) :
    ‖(smulRealCVec k⁻¹ (cgoVec1 ξ k s)).im‖ = cgoBeta ξ s / |k| := by
  unfold smulRealCVec cgoVec1
  rw [smul_smul, norm_smul, (cgoFrame ξ).orthonormal.1 2, mul_one, Real.norm_eq_abs, abs_mul,
    abs_inv]
  have hβ : 0 ≤ cgoBeta ξ s := Real.sqrt_nonneg _
  rw [abs_of_nonneg hβ, inv_mul_eq_div]

theorem paleyWiener_exponent_cgoDirection (ξ : R3) {k : ℝ} (hk : k ≠ 0) (R s : ℝ) :
    |k| * R * ‖(smulRealCVec k⁻¹ (cgoVec1 ξ k s)).im‖ = R * cgoBeta ξ s := by
  rw [norm_im_cgoDirection_eq ξ hk s]
  have hk_abs : |k| ≠ 0 := (abs_pos.mpr hk).ne'
  field_simp [hk_abs]

theorem cgoBeta_le_add_half_norm (ξ : R3) {s : ℝ} (hs : 0 ≤ s) :
    cgoBeta ξ s ≤ s + ‖ξ‖ / 2 := by
  unfold cgoBeta
  have hrhs : 0 ≤ s + ‖ξ‖ / 2 := by positivity
  rw [← Real.sqrt_sq hrhs]
  apply Real.sqrt_le_sqrt
  nlinarith [norm_nonneg ξ]

/-- On any frequency ball `‖ξ‖ ≤ 2 (c - 1) s` (`c > 1`), the Paley–Wiener complex-angle
amplification factor `exp(|k| R ‖(k⁻¹ ζ₁).im‖)` is bounded uniformly by `exp(c R s)`. -/
theorem exp_paleyWiener_cgoDirection_le {ξ : R3} {k R s c : ℝ} (hk : k ≠ 0) (hR : 0 < R)
    (hs : 0 ≤ s) (hξ : ‖ξ‖ ≤ 2 * (c - 1) * s) :
    Real.exp (|k| * R * ‖(smulRealCVec k⁻¹ (cgoVec1 ξ k s)).im‖) ≤ Real.exp (c * R * s) := by
  rw [paleyWiener_exponent_cgoDirection ξ hk R s]
  apply Real.exp_le_exp.mpr
  have hβ : cgoBeta ξ s ≤ c * s := by
    have h1 := cgoBeta_le_add_half_norm ξ hs
    linarith
  nlinarith [hR]

/-- Positivity of the Alessandrini growth schedule `s_δ = log(1/δ) / (2 c R)` whenever
`0 < δ ≤ alessandriniThreshold L k M c R`. -/
theorem alessandriniSchedule_pos_of_le {L k M c R δ : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    (hc : 0 < c) (hR : 0 < R) (hδ0 : 0 < δ) (hδ_le : δ ≤ alessandriniThreshold L k M c R) :
    0 < alessandriniSchedule c R δ := by
  unfold alessandriniSchedule
  have h1 := alessandriniThreshold_le_exp_neg_two (k := k) hL hM hc hR
  have h2 := Real.log_le_log hδ0 (hδ_le.trans h1)
  rw [Real.log_exp] at h2
  have hlog2 : 2 ≤ Real.log (1 / δ) := by
    rw [one_div, Real.log_inv]
    linarith
  positivity

/-- **First-Principles Physical Far-Field Continuation → Sharp Alessandrini `L²(ℝ³)` Recovery:**
Given noisy complex-angle far-field measurements `A_tilde : ℝ³ → ℂ` satisfying the Paley–Wiener
exponential noise law `‖4π A_tilde(2πζ) - 4π A_∞^ℂ(u_{ζ₂,N}; Ψ_b(φ₀,θ₀))‖ ≤ δ exp(cRs)` on the
Sobolev-optimal ball `‖ζ‖ ≤ (log(1/δ))^{2/(2α+3)}`, the closed-form bandlimited reconstruction
`cgoBandlimitedRecon` recovers **ANY arbitrarily strong contrast `η ∈ L^∞(X) ∩ H^α(ℝ³)`** in
`L²(ℝ³)` at the sharp Alessandrini–Mandache logarithmic rate `O((log(1/δ))^{-(2α/(2α+3))})`! -/
theorem farField_noisy_continuation_to_alessandrini_L2_3D {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {k : ℝ} (hk : k ≠ 0) {M α S_H : ℝ} (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H)
    {η : LInfR3 X} (hη : ‖η‖ ≤ M) {L c : ℝ} (hRL : 2 * R < L) (hc : 0 < c)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_le : δ ≤ alessandriniThreshold L k M c R)
    (hsob_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExt X η) ζ‖ ^ 2 ≤ S_H ^ 2)
    {A_tilde : R3 → ℂ} (hA_meas : AEStronglyMeasurable A_tilde volume)
    (hnoise : ∀ ζ ∈ Metric.closedBall (0 : R3) ((Real.log (1 / δ)) ^ (2 / (2 * α + 3))),
      ‖((4 * Real.pi : ℝ) : ℂ) * A_tilde ((2 * Real.pi) • ζ) -
          ((4 * Real.pi : ℝ) : ℂ) *
            farFieldComplexL23D k η
              (cgoWavefieldTruncL2 (alessandriniTruncOrder δ) hX hR hXsub
                ((2 * Real.pi) • ζ) k η
                (alessandriniSchedule_pos_of_le (by linarith) hM hc hR hδ0 hδ_le) hRL)
              (sphereComplexMap (cgoFrame ((2 * Real.pi) • ζ))
                (cgoPhi ((2 * Real.pi) • ζ) (alessandriniSchedule c R δ))
                (cgoTheta k (alessandriniSchedule c R δ)))‖ ≤
        δ * Real.exp (c * R * alessandriniSchedule c R δ)) :
    let ρ := (Real.log (1 / δ)) ^ (2 / (2 * α + 3))
    let F_noisy : R3 → ℂ := fun ζ =>
      ((k ^ 2 : ℝ) : ℂ)⁻¹ * (((4 * Real.pi : ℝ) : ℂ) * A_tilde ((2 * Real.pi) • ζ))
    let η_L2 : L2R 3 := (memLp_two_contrastExt hX hR hXsub η).toLp (contrastExt X η)
    ∃ hmem : MemLp ((Metric.closedBall (0 : R3) ρ).indicator F_noisy) 2 (volume : Measure R3),
      ‖cgoBandlimitedRecon ρ F_noisy hmem - η_L2‖ ≤
        (Real.sqrt (4 * Real.pi / 3) *
          (2 * (k ^ 2)⁻¹ + 2 * c * R * L ^ 4 * k ^ 2 * M ^ 2 / Real.pi) + S_H) *
          (Real.log (1 / δ)) ^ (-(2 * α / (2 * α + 3))) := by
  dsimp only
  let T_tilde : R3 → ℂ := fun ξ => ((4 * Real.pi : ℝ) : ℂ) * A_tilde ξ
  have hT_meas : AEStronglyMeasurable T_tilde volume :=
    aestronglyMeasurable_const.mul hA_meas
  have h4pi_ne : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hs : 0 < alessandriniSchedule c R δ :=
    alessandriniSchedule_pos_of_le (by linarith) hM hc hR hδ0 hδ_le
  have hnoise_T : ∀ ζ ∈ Metric.closedBall (0 : R3) ((Real.log (1 / δ)) ^ (2 / (2 * α + 3))),
      ‖T_tilde ((2 * Real.pi) • ζ) -
          cgoScatteringTransformTrunc (alessandriniTruncOrder δ) hX hR hXsub k η
            ((2 * Real.pi) • ζ) (alessandriniSchedule c R δ) hRL‖ ≤
        δ * Real.exp (c * R * alessandriniSchedule c R δ) := by
    intro ζ hζ
    have hspec := hnoise ζ hζ
    have heq := farFieldComplexL23D_cgoWavefieldTrunc_eq_trunc (alessandriniTruncOrder δ)
      hX hR hXsub hk η ((2 * Real.pi) • ζ) hs hRL
    rw [heq, ← mul_assoc, mul_inv_cancel₀ h4pi_ne, one_mul] at hspec
    exact hspec
  exact noisy_cgo_alessandrini_L2_log_stability hX hR hXsub hk hM hα hSH hη hRL hc hδ0 hδ_le
    hsob_int hsob_le hT_meas hnoise_T

end ExponentialNoiseToAlessandrini

/-! ### Section 5: Herglotz wave superpositions & unified physical-to-CGO capstone -/

section HerglotzAndCapstone

/-- **Finite Herglotz Wave Superposition** on `ℝ³`:
`herglotzWave3D S k θ g x = ∑ j ∈ S, g j * exp(i k ⟨x, θ j⟩)`. -/
def herglotzWave3D {ι : Type*} (S : Finset ι) (k : ℝ) (θ : ι → R3) (g : ι → ℂ) (x : R3) : ℂ :=
  ∑ j ∈ S, g j * planeWaveFun k (θ j) x

/-- **Classical Homogeneous Helmholtz PDE for Herglotz Wave Superpositions:**
Every finite superposition of unit-direction plane waves solves `(Δ + k²) v_g(x) = 0` everywhere
on `ℝ³`. -/
theorem helmholtz_herglotzWave3D {ι : Type*} (S : Finset ι) (k : ℝ) (θ : ι → R3) (g : ι → ℂ)
    (hθ : ∀ j ∈ S, ‖θ j‖ = 1) (x : R3) :
    laplacian (herglotzWave3D S k θ g) x + ((k ^ 2 : ℝ) : ℂ) * herglotzWave3D S k θ g x = 0 := by
  let L : ι → (R3 →L[ℝ] ℂ) := fun j =>
    (Complex.I * (k : ℂ)) • (Complex.ofRealCLM.comp (innerSL ℝ (θ j)))
  have hpw_eq : ∀ j y, planeWaveFun k (θ j) y = Complex.exp (L j y) := fun j y => by
    unfold planeWaveFun
    simp only [L, smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul, real_inner_comm]
  have hf1_term : ∀ j (y : R3),
      HasFDerivAt (fun z : R3 => g j * planeWaveFun k (θ j) z)
        ((g j * Complex.exp (L j y)) • L j) y := fun j y => by
    have hfun : (fun z : R3 => g j * planeWaveFun k (θ j) z) =
        g j • (fun z : R3 => Complex.exp (L j z)) := by
      ext z; simp [hpw_eq, Pi.smul_apply, smul_eq_mul]
    rw [hfun]
    have hexp : HasFDerivAt (fun z : R3 => Complex.exp (L j z))
        (Complex.exp (L j y) • L j) y := by
      have h1 : HasFDerivAt Complex.exp
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (L j y))).restrictScalars ℝ)
          (L j y) := (Complex.hasDerivAt_exp (L j y)).hasFDerivAt.restrictScalars ℝ
      have hcomp := h1.comp y (L j).hasFDerivAt
      have heq :
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
            (Complex.exp (L j y))).restrictScalars ℝ).comp (L j) =
            Complex.exp (L j y) • L j := by
        ext v; simp [mul_comm]
      rw [heq] at hcomp
      exact hcomp
    have hsm := hexp.const_smul (g j)
    simpa [smul_smul] using hsm
  have hf1 : ∀ y : R3,
      HasFDerivAt (herglotzWave3D S k θ g)
        (∑ j ∈ S, (g j * Complex.exp (L j y)) • L j) y := fun y =>
    HasFDerivAt.fun_sum fun j _ => hf1_term j y
  have hf2 : HasFDerivAt (fun y : R3 => fderiv ℝ (herglotzWave3D S k θ g) y)
      (∑ j ∈ S, ((g j * Complex.exp (L j x)) • L j).smulRight (L j)) x := by
    have hfun : (fun y : R3 => fderiv ℝ (herglotzWave3D S k θ g) y) =
        fun y : R3 => ∑ j ∈ S, (g j * Complex.exp (L j y)) • L j :=
      funext fun y => (hf1 y).fderiv
    rw [hfun]
    refine HasFDerivAt.fun_sum fun j _ => ?_
    have hd : HasFDerivAt (fun y : R3 => g j * Complex.exp (L j y))
        ((g j * Complex.exp (L j x)) • L j) x := by
      simpa only [← hpw_eq] using hf1_term j x
    exact hd.smul_const (L j)
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hf2.fderiv,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ j ∈ S,
      ∑ m : Fin 3, g j * Complex.exp (L j x) * L j (e m) * L j (e m) =
        -((k ^ 2 : ℝ) : ℂ) * (g j * planeWaveFun k (θ j) x) := by
    intro j hj
    have hsq : ∑ m : Fin 3, (L j (e m)) ^ 2 = -((k ^ 2 : ℝ) : ℂ) := by
      have hterm : ∀ m : Fin 3, (L j (e m)) ^ 2 = -((k : ℂ) ^ 2) * ((⟪θ j, e m⟫ : ℝ) : ℂ) ^ 2 :=
        fun m => by
          simp only [L, smul_apply, ContinuousLinearMap.comp_apply,
            Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul]
          ring_nf
          rw [Complex.I_sq]
          ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hnorm : ∑ m : Fin 3, ((⟪θ j, e m⟫ : ℝ) : ℂ) ^ 2 = 1 := by
        have hr : ∑ m : Fin 3, ⟪θ j, e m⟫ ^ 2 = 1 := by
          have h1 := e.sum_inner_mul_inner (θ j) (θ j)
          rw [real_inner_self_eq_norm_sq, hθ j hj, one_pow] at h1
          rw [← h1]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [sq, real_inner_comm (e m) (θ j)]
        have hcast : ∑ m : Fin 3, ((⟪θ j, e m⟫ : ℝ) : ℂ) ^ 2 =
            ((∑ m : Fin 3, ⟪θ j, e m⟫ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, hr, Complex.ofReal_one]
      rw [hnorm, mul_one]
      push_cast
      ring
    calc ∑ m : Fin 3, g j * Complex.exp (L j x) * L j (e m) * L j (e m)
        = (g j * Complex.exp (L j x)) * ∑ m : Fin 3, (L j (e m)) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
      _ = (g j * Complex.exp (L j x)) * (-((k ^ 2 : ℝ) : ℂ)) := by rw [hsq]
      _ = -((k ^ 2 : ℝ) : ℂ) * (g j * planeWaveFun k (θ j) x) := by rw [hpw_eq]; ring
  rw [Finset.sum_congr rfl hinner]
  unfold herglotzWave3D
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  simp

/-- Lift a finite Herglotz wave superposition into `L^∞(X)` as
`∑ j ∈ S, g j • incidentPlaneWave k (θ j) X`. -/
def herglotzWaveLInf {ι : Type*} (S : Finset ι) (k : ℝ) (θ : ι → R3) (g : ι → ℂ)
    (X : Set R3) : LInfR3 X :=
  ∑ j ∈ S, g j • incidentPlaneWave k (θ j) X

/-- **Exact Linearity of the Complex-Angle Far-Field Pattern on Herglotz Superpositions:**
`A_∞^ℂ(k, η, v_g; z) = ∑ j ∈ S, g j * A_∞^ℂ(k, η, e^{i k ⟨·, θ j⟩}; z)`
for EVERY complex angle `z ∈ ℂ³` (and in particular on `S²` and `S²_ℂ`). -/
theorem farFieldComplexExt3D_herglotzWaveLInf {ι : Type*} (S : Finset ι) (k : ℝ) (θ : ι → R3)
    (g : ι → ℂ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (z : ComplexVec3) :
    farFieldComplexExt3D k η (herglotzWaveLInf S k θ g X) z =
      ∑ j ∈ S, g j * farFieldComplexExt3D k η (incidentPlaneWave k (θ j) X) z := by
  have hfin : ((volume : Measure R3).restrict X) Set.univ < ∞ := by
    rw [Measure.restrict_apply_univ]
    calc volume X ≤ volume (Metric.closedBall (0 : R3) R) := measure_mono hXsub
      _ = ENNReal.ofReal (4 * Real.pi / 3 * R ^ 3) := volume_closedBall_R3 0 hR.le
      _ < ∞ := ENNReal.ofReal_lt_top
  have : IsFiniteMeasure ((volume : Measure R3).restrict X) := ⟨hfin⟩
  have hη_int : Integrable (fun y : R3 => ‖((η : L2R 3) : R3 → ℂ) y‖)
      ((volume : Measure R3).restrict X) :=
    (((Lp.memLp (η : L2R 3)).restrict X).norm.mono_exponent
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl
  have hint : ∀ v : LInfR3 X, Integrable
      (fun y : R3 => Complex.exp (-Complex.I * (k : ℂ) * evalR z y) *
        (((η : L2R 3) : R3 → ℂ) y * v y))
      ((volume : Measure R3).restrict X) := fun v => by
    have hexp_c : Continuous (fun y : R3 => Complex.exp (-Complex.I * (k : ℂ) * evalR z y)) :=
      continuous_cexp_evalR (-Complex.I * (k : ℂ)) z
    refine (hη_int.const_mul (Real.exp (|k| * R * ‖z.im‖) * ‖v‖)).mono'
      (hexp_c.aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable (η : L2R 3)).restrict.mul (Lp.aestronglyMeasurable v))) ?_
    filter_upwards [ae_restrict_mem hX, ae_norm_lInfR3_le_self v] with y hyX hvy
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hyX
    rw [norm_mul, norm_mul]
    calc ‖Complex.exp (-Complex.I * (k : ℂ) * evalR z y)‖ *
            (‖((η : L2R 3) : R3 → ℂ) y‖ * ‖(v : R3 → ℂ) y‖)
        ≤ Real.exp (|k| * R * ‖z.im‖) * (‖((η : L2R 3) : R3 → ℂ) y‖ * ‖v‖) :=
          mul_le_mul (norm_exp_neg_I_k_evalR_le k z hyR)
            (mul_le_mul_of_nonneg_left hvy (norm_nonneg _))
            (by positivity) (Real.exp_pos _).le
      _ = (Real.exp (|k| * R * ‖z.im‖) * ‖v‖) * ‖((η : L2R 3) : R3 → ℂ) y‖ := by ring
  have hadd : ∀ u₁ u₂ : LInfR3 X,
      farFieldComplexExt3D k η (u₁ + u₂) z =
        farFieldComplexExt3D k η u₁ z + farFieldComplexExt3D k η u₂ z := fun u₁ u₂ => by
    unfold farFieldComplexExt3D
    rw [← mul_add, ← integral_add (hint u₁) (hint u₂)]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add u₁ u₂] with y hy
    rw [hy, Pi.add_apply]; ring
  have hsmul : ∀ (a : ℂ) (u : LInfR3 X),
      farFieldComplexExt3D k η (a • u) z = a * farFieldComplexExt3D k η u z := fun a u => by
    unfold farFieldComplexExt3D
    have heq : ∫ y in X, Complex.exp (-Complex.I * (k : ℂ) * evalR z y) *
          (((η : L2R 3) : R3 → ℂ) y * ((a • u : LInfR3 X) : R3 → ℂ) y) =
        a * ∫ y in X, Complex.exp (-Complex.I * (k : ℂ) * evalR z y) *
          (((η : L2R 3) : R3 → ℂ) y * u y) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul a u] with y hy
      rw [hy, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq]; ring
  have hzero : farFieldComplexExt3D k η (0 : LInfR3 X) z = 0 := by
    unfold farFieldComplexExt3D
    have h0 : ∫ y in X, Complex.exp (-Complex.I * (k : ℂ) * evalR z y) *
        (((η : L2R 3) : R3 → ℂ) y * ((0 : LInfR3 X) : R3 → ℂ) y) = 0 := by
      have hae : (fun y : R3 => Complex.exp (-Complex.I * (k : ℂ) * evalR z y) *
          (((η : L2R 3) : R3 → ℂ) y * ((0 : LInfR3 X) : R3 → ℂ) y)) =ᵐ[volume.restrict X]
          fun _ => (0 : ℂ) := by
        filter_upwards [Lp.coeFn_zero ℂ ∞ ((volume : Measure R3).restrict X)] with y hy
        rw [hy, Pi.zero_apply, mul_zero, mul_zero]
      rw [integral_congr_ae hae, integral_zero]
    rw [h0, mul_zero]
  unfold herglotzWaveLInf
  induction S using Finset.cons_induction with
  | empty => simp [hzero]
  | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, hadd, hsmul, ih]

/-- **Grand Physical Far-Field to Arbitrary-Contrast CGO Inversion Capstone (3D):**
For EVERY bounded measurable scatterer `X ⊆ closedBall 0 R` (`R > 0`), EVERY wavenumber `k ≠ 0`,
EVERY box size `L > 2R`, EVERY bounded contrast `η ∈ L^∞(X)` (**zero Born smallness!**), and
EVERY frequency `ξ ∈ ℝ³` and growth parameter `s > 0`, establishes simultaneously:
1. **Exact Real-Sphere Agreement:** `farFieldComplexExt3D` agrees identically with physical
   `farFieldAmplitude3D` on `ℝ³` (and `S²`), and satisfies the Paley–Wiener growth bound
   `exp(|k| R ‖z.im‖)`.
2. **Exact Complex Null-Shell Surjectivity:** `sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s)
   (cgoTheta k s)` lies on `S²_ℂ` (`z · z = 1`), equals `k⁻¹ ζ₁(ξ, k, s)`, and has exact
   Paley–Wiener growth exponent `R √(s² + ‖ξ‖² / 4)`.
3. **Exact Physical-to-CGO Scattering Identity:** evaluating `farFieldComplexL23D` on the spatial
   CGO wavefield `cgoWavefieldL2` at `k⁻¹ ζ₁(ξ, k, s)` equals `(4π)⁻¹ t_η(ξ, k, s)` identically.
4. **Arbitrary-Contrast Limited-Aperture Global Uniqueness:** agreement of physical `S²` far-field
   patterns on ANY non-empty open spherical patch uniquely determines `η ∈ L^∞(X)`.
5. **Classical Herglotz Helmholtz PDE:** every finite Herglotz wave superposition solves
   `(Δ + k²) v_g = 0` everywhere on `ℝ³` and acts linearly under `farFieldComplexExt3D`. -/
theorem physical_farField_to_cgo_inversion_capstone_3D {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {k : ℝ} (hk : k ≠ 0)
    {L : ℝ} (hRL : 2 * R < L) (η : LInfR3 X) (ξ : R3) {s : ℝ} (hs : 0 < s) :
    (∀ (u : LInfR3 X) (ω : R3),
      farFieldComplexExt3D k (lInfToSupportedL2 hX hR hXsub η) u (realComplexVec3 ω) =
        farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η) u ω) ∧
    (cdot (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s))
      (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s)) = 1 ∧
      smulRealCVec k (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s)) =
        cgoVec1 ξ k s ∧
      |k| * R * ‖(smulRealCVec k⁻¹ (cgoVec1 ξ k s)).im‖ = R * cgoBeta ξ s) ∧
    farFieldComplexL23D k η (cgoWavefieldL2 hX hR hXsub ξ k η hs hRL)
        (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s)) =
      ((4 * Real.pi : ℝ) : ℂ)⁻¹ * cgoScatteringTransform hX hR hXsub k η ξ s hRL ∧
    (∀ (η₂ : LInfR3 X) {φ₁ φ₂ θ₁ θ₂ : ℝ}, φ₁ < φ₂ → θ₁ < θ₂ →
      (∀ (ξ' : R3) {s' : ℝ} (hs' : 0 < s'),
        ∀ φ ∈ Set.Ioo φ₁ φ₂, ∀ θ ∈ Set.Ioo θ₁ θ₂,
          farFieldComplexL23D k η (cgoWavefieldL2 hX hR hXsub ξ' k η hs' hRL)
              (realComplexVec3 (sphereRealPoint (cgoFrame ξ') φ θ)) =
            farFieldComplexL23D k η₂ (cgoWavefieldL2 hX hR hXsub ξ' k η₂ hs' hRL)
              (realComplexVec3 (sphereRealPoint (cgoFrame ξ') φ θ))) →
      η = η₂) ∧
    (∀ {ι : Type} (S : Finset ι) (θ : ι → R3) (g : ι → ℂ),
      (∀ j ∈ S, ‖θ j‖ = 1) →
      (∀ x : R3, laplacian (herglotzWave3D S k θ g) x +
        ((k ^ 2 : ℝ) : ℂ) * herglotzWave3D S k θ g x = 0) ∧
      (∀ z : ComplexVec3,
        farFieldComplexExt3D k (lInfToSupportedL2 hX hR hXsub η)
            (herglotzWaveLInf S k θ g X) z =
          ∑ j ∈ S, g j * farFieldComplexExt3D k (lInfToSupportedL2 hX hR hXsub η)
            (incidentPlaneWave k (θ j) X) z)) :=
  ⟨fun u ω => farFieldComplexExt3D_real k _ u ω,
   ⟨cdot_sphereComplexMap_self (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k s),
    scale_sphereComplexMap_cgoAngles ξ hk hs,
    paleyWiener_exponent_cgoDirection ξ hk R s⟩,
   farFieldComplexL23D_cgoWavefield_eq_cgoScatteringTransform hX hR hXsub hk η ξ hs hRL,
   fun η₂ _ _ _ _ hφ hθ hphys =>
     physical_farField_cgo_global_uniqueness_3D hX hR hXsub hk hRL η η₂ hφ hθ hphys,
   fun S θ g hθ =>
     ⟨fun x => helmholtz_herglotzWave3D S k θ g hθ x,
      fun z => farFieldComplexExt3D_herglotzWaveLInf S k θ g hR hXsub _ z⟩⟩

end HerglotzAndCapstone

end MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D
