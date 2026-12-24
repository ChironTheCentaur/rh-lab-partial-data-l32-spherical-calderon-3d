/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D

/-!
# Classical & Distributional 3D Helmholtz PDE, Fundamental Solution, & Grand Tomography Capstone

Bridge 4, **Rung 9 (Grand Finale)** completing the closed-form solution to the nonlinear inverse
scattering problem of 3D diffraction tomography in full mathematical and physical generality:

1. **Literal Classical Exterior 3D Helmholtz PDE (`helmholtz_planeWaveFun`,
   `helmholtz_green3D_away_zero`, `helmholtz_volumeRaw_exterior`,
   `helmholtz_totalWavefield3D_exterior`):**
   - Computes explicit first and second Fréchet derivatives of `helmholtzGreen3D k` on `ℝ³ \ {0}`
     and proves the literal classical PDE `(Δ + k²) G_k(z) = 0` for all `z ≠ 0` and
     `(Δ + k²) (e^{i k ⟨x, θ⟩}) = 0` for all unit `θ ∈ S²`.
   - Differentiates twice under the integral sign (`hasFDerivAt_integral_of_dominated_of_fderiv_le`)
     to prove the **literal classical exterior 3D Helmholtz PDE**
     `Δ u_total(x₀) + k² u_total(x₀) = 0` at EVERY exterior point `‖x₀‖ > R` for every bounded
     measurable 3D scatterer `X ⊆ closedBall 0 R`, `η ∈ SupportedL2 X hX`, and `u ∈ L^∞(X)`.
2. **Gaussian Subordination & Exact 3D Yukawa Green's Function Fourier Transform
   (`integral_Ioi_exp_neg_sq_sub_div_sq`, `yukawaGreen3D_eq_gaussian_integral`,
   `fourier_yukawaGreen3D`):**
   - Proves the elementary real completing-the-square identity
     `∫_0^∞ exp(-u² - c²/u²) du = (√π / 2) exp(-2 c)` (`c > 0`) and deduces exact Gaussian
     subordination `e^{-α ‖z‖} / (4 π ‖z‖) = (4 π^{3/2})⁻¹ ∫_0^∞ t^{-1/2} e^{-t ‖z‖² - α²/(4t)} dt`.
   - Applies Fubini + `fourier_gaussian_innerProductSpace` to prove the exact 3D Fourier transform
     `𝓕 (yukawaGreen3D α) ξ = (4 π² ‖ξ‖² + α²)⁻¹` for every real `α > 0` and `ξ ∈ ℝ³`.
3. **Analytic Continuation, Literal Distributional 3D Helmholtz Fundamental Solution, & Whole-Space
   Distributional PDE (`dampedGreenPairing_eq_neg_eval_zero`,
   `helmholtzGreen3D_distributional_fundamental_solution`, `helmholtz_planeWaveFun_distributional`,
   `helmholtz_volumeRaw_distributional`, `helmholtz_lippmannSchwinger_distributional_pde`):**
   - Analytically continues `α ↦ ∫_{ℝ³} (e^{-α ‖z‖} / (4 π ‖z‖)) (Δ φ(z) - α² φ(z)) dz = -φ(0)`
     from `(0, ∞)` across the open right half-plane `{α : ℂ | 0 < α.re}` via
     `hasDerivAt_integral_of_dominated_loc_of_deriv_le` and
     `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`.
   - Passes to the limiting-absorption limit `α = ε - i k` (`ε → 0⁺`) via dominated convergence to
     prove the **literal distributional 3D Helmholtz fundamental solution**
     `∫_{ℝ³} G_k(z) (Δ φ(z) + k² φ(z)) dz = -φ(0)` for EVERY Schwartz test function `φ ∈ 𝓢(ℝ³, ℂ)`.
   - Deduces the **literal whole-space distributional 3D Helmholtz PDE** `(Δ + k²(1 + η)) u = 0` on
     ALL of `ℝ³`:
     `∫_{ℝ³} u_total(x) (Δ φ(x) + k² (1 + 1_X(x) η(x)) φ(x)) dx = 0` for every Lippmann–Schwinger
     solution `u` and every `φ ∈ 𝓢(ℝ³, ℂ)`.
4. **Grand Unified Closed-Form Nonlinear Diffraction Tomography Capstone
   (`closedForm_nonlinear_diffraction_tomography_3D_capstone`):**
   - Unites Bridge 4 Rungs 1–9 into a single verified theorem certifying classical exterior PDE,
     whole-space distributional PDE, exact `O(r⁻²)` far-field expansion, literal outgoing
     Sommerfeld radiation, multi-angle FUP super-resolved closed-form Inverse Born Series recovery,
     purely finite doubly-truncated noisy optimal `O(δ)` recovery, AND arbitrary-contrast global 3D
     Faddeev–Hähner CGO Fourier recovery & uniqueness strictly beyond the Born radius.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.HelmholtzPDERadiation

open MeasureTheory FourierTransform Metric Set Filter Topology _root_.InnerProductSpace Laplacian
open scoped ComplexConjugate ENNReal Pointwise RealInnerProductSpace SchwartzMap

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.BeltramiCGOInversion
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.SuperEwaldWitnesses
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D

/-! ### Section 1: Classical exterior 3D Helmholtz PDE `(Δ + k²) u = 0` for `‖x‖ > R` -/

section ClassicalExteriorPDE

/-- **Literal Classical 3D Helmholtz PDE for Incident Plane Waves:**
`Δ (planeWaveFun k θ) x + k² planeWaveFun k θ x = 0` everywhere on `ℝ³` whenever `‖θ‖ = 1`. -/
theorem helmholtz_planeWaveFun (k : ℝ) {θ : R3} (hθ : ‖θ‖ = 1) (x : R3) :
    Δ (planeWaveFun k θ) x + (k : ℂ) ^ 2 * planeWaveFun k θ x = 0 := by
  let ζ : ComplexVec3 := ⟨k • θ, 0⟩
  have hfun : planeWaveFun k θ = cgoPlaneWave ζ := by
    ext y
    unfold planeWaveFun cgoPlaneWave evalR
    simp only [ζ, inner_zero_left, Complex.ofReal_zero, mul_zero, add_zero, real_inner_smul_left,
      real_inner_comm y θ]
    congr 1
    push_cast
    ring
  have hcdot : cdot ζ ζ = (k : ℂ) ^ 2 := by
    rw [cdot_self]
    simp [ζ, norm_smul, Real.norm_eq_abs, hθ, sq_abs]
  rw [hfun]
  simpa only [hcdot] using laplacian_cgoPlaneWave ζ x

/-- Continuous `ℝ`-linear map `z ↦ (v ↦ (⟪z, v⟫ : ℂ))` from `R3` to `R3 →L[ℝ] ℂ`. -/
def innerCLM : R3 →L[ℝ] (R3 →L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun z => Complex.ofRealCLM.comp (innerSL ℝ z)
      map_add' := fun z₁ z₂ => by
        ext v; simp
      map_smul' := fun c z => by
        ext v; simp }
    1
    fun z => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z) fun v => ?_
      change ‖(⟪z, v⟫ : ℂ)‖ ≤ ‖z‖ * ‖v‖
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_real_inner_le_norm z v

@[simp]
theorem innerCLM_apply_apply (z v : R3) : innerCLM z v = (⟪z, v⟫ : ℂ) := rfl

theorem norm_innerCLM_apply_le (z : R3) : ‖innerCLM z‖ ≤ ‖z‖ := by
  have h := LinearMap.mkContinuous_norm_le
    ({ toFun := fun z : R3 => Complex.ofRealCLM.comp (innerSL ℝ z)
       map_add' := fun z₁ z₂ => by ext v; simp
       map_smul' := fun c z => by ext v; simp } :
      R3 →ₗ[ℝ] (R3 →L[ℝ] ℂ)) zero_le_one
    (fun z => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg z) fun v => ?_
      change ‖(⟪z, v⟫ : ℂ)‖ ≤ ‖z‖ * ‖v‖
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_real_inner_le_norm z v)
  simpa only [innerCLM, one_mul] using (innerCLM.le_opNorm z).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg z))

theorem norm_innerCLM_le_one : ‖innerCLM‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  rw [one_mul]
  exact norm_innerCLM_apply_le z

/-- Complex-scalar right multiplication map `v ↦ (c v) • y` as a continuous `ℝ`-linear map
`R3 →L[ℝ] (R3 →L[ℝ] ℂ)`. -/
def csmulRight (c y : R3 →L[ℝ] ℂ) : R3 →L[ℝ] (R3 →L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun v => c v • y
      map_add' := fun v₁ v₂ => by ext w; simp; ring
      map_smul' := fun r v => by
        ext w
        simp only [map_smul, smul_apply, RingHom.id_apply, Complex.real_smul, smul_eq_mul]
        ring }
    (‖c‖ * ‖y‖)
    fun v => by
      change ‖c v • y‖ ≤ (‖c‖ * ‖y‖) * ‖v‖
      rw [norm_smul]
      calc ‖c v‖ * ‖y‖ ≤ (‖c‖ * ‖v‖) * ‖y‖ :=
            mul_le_mul_of_nonneg_right (c.le_opNorm v) (norm_nonneg y)
        _ = (‖c‖ * ‖y‖) * ‖v‖ := by ring

@[simp]
theorem csmulRight_apply (c y : R3 →L[ℝ] ℂ) (v : R3) : csmulRight c y v = c v • y := rfl

theorem norm_csmulRight_le (c y : R3 →L[ℝ] ℂ) : ‖csmulRight c y‖ ≤ ‖c‖ * ‖y‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

private theorem isBoundedBilinearMap_csmul_clm :
    IsBoundedBilinearMap ℝ (fun p : ℂ × (R3 →L[ℝ] ℂ) => p.1 • p.2) :=
  { add_left := fun a₁ a₂ y => add_smul a₁ a₂ y
    smul_left := fun r a y => by
      ext v; simp [Complex.real_smul, mul_assoc]
    add_right := fun a y₁ y₂ => smul_add a y₁ y₂
    smul_right := fun r a y => by
      ext v; simp [Complex.real_smul, mul_left_comm]
    bound := ⟨1, zero_lt_one, fun a y => by rw [one_mul, norm_smul]⟩ }

private theorem hasFDerivAt_csmul_clm {f : R3 → ℂ} {f' : R3 →L[ℝ] ℂ}
    {g : R3 → (R3 →L[ℝ] ℂ)} {g' : R3 →L[ℝ] (R3 →L[ℝ] ℂ)} {x : R3}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y => f y • g y) (f x • g' + csmulRight f' (g x)) x := by
  have hcomp := (isBoundedBilinearMap_csmul_clm.hasFDerivAt (f x, g x)).comp x (hf.prodMk hg)
  have heq : (isBoundedBilinearMap_csmul_clm.deriv (f x, g x)).comp (f'.prod g') =
      f x • g' + csmulRight f' (g x) := by
    ext v w
    simp only [ContinuousLinearMap.comp_apply, IsBoundedBilinearMap.deriv_apply,
      ContinuousLinearMap.prod_apply, add_apply, smul_apply, csmulRight_apply]
  rw [heq] at hcomp
  exact hcomp

/-- Fréchet derivative of the Euclidean norm on `R3` away from the origin. -/
theorem hasFDerivAt_norm_R3 {z : R3} (hz : z ≠ 0) :
    HasFDerivAt (fun x : R3 => ‖x‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
  have hsq : HasFDerivAt (fun x : R3 => ‖x‖ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsqrt := Real.hasDerivAt_sqrt (sq_pos_of_pos hpos).ne'
  have hcomp := hsqrt.hasFDerivAt.comp z hsq
  have hfun : (Real.sqrt ∘ fun x : R3 => ‖x‖ ^ 2) = fun x : R3 => ‖x‖ := by
    ext x; exact Real.sqrt_sq (norm_nonneg x)
  rw [hfun] at hcomp
  convert hcomp using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.toSpanSingleton_apply,
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Real.sqrt_sq hpos.le]
  field_simp [hpos.ne']

/-- Radial profile `g_k(r) = exp (i k r) / (4 π r)` of the 3D Helmholtz Green's function. -/
def greenScalar (k r : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) / ((4 * Real.pi * r : ℝ) : ℂ)

/-- Divided first radial derivative `h_k(r) = g_k'(r) / r = (i k - r⁻¹) g_k(r) / r`. -/
def greenH1 (k r : ℝ) : ℂ :=
  (Complex.I * (k : ℂ) - ((r : ℝ) : ℂ)⁻¹) * greenScalar k r * ((r : ℝ) : ℂ)⁻¹

/-- Radial derivative `h_k'(r) = (-k² - 3 i k r⁻¹ + 3 r⁻²) g_k(r) / r`. -/
def greenH1Deriv (k r : ℝ) : ℂ :=
  (-((k ^ 2 : ℝ) : ℂ) - 3 * Complex.I * (k : ℂ) * ((r : ℝ) : ℂ)⁻¹ +
      3 * (((r ^ 2 : ℝ) : ℂ))⁻¹) *
    greenScalar k r * ((r : ℝ) : ℂ)⁻¹

theorem helmholtzGreen3D_eq_greenScalar (k : ℝ) (z : R3) :
    helmholtzGreen3D k z = greenScalar k ‖z‖ := rfl

/-- Exact 3D radial Helmholtz ODE identity: `r h_k'(r) + 3 h_k(r) + k² g_k(r) = 0`. -/
theorem radial_helmholtz_green_identity (k : ℝ) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * greenH1Deriv k r + 3 * greenH1 k r + (k : ℂ) ^ 2 * greenScalar k r = 0 := by
  unfold greenH1Deriv greenH1
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  push_cast
  field_simp [hrC]
  ring

theorem hasDerivAt_greenScalar (k : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (greenScalar k) (greenH1 k r * (r : ℂ)) r := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have h4pi : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hnum : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)))
      (Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) * (Complex.I * (k : ℂ))) r := by
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * (k : ℂ) * (t : ℂ))
        (Complex.I * (k : ℂ) * 1) r := (Complex.ofRealCLM.hasDerivAt).const_mul _
    simpa only [mul_one] using h1.cexp
  have hden : HasDerivAt (fun t : ℝ => ((4 * Real.pi : ℝ) : ℂ) * (t : ℂ))
      (((4 * Real.pi : ℝ) : ℂ) * 1) r := (Complex.ofRealCLM.hasDerivAt).const_mul _
  have hdiv := hnum.div hden (mul_ne_zero h4pi hrC)
  have hfun : ((fun t : ℝ => Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) /
      fun t : ℝ => ((4 * Real.pi : ℝ) : ℂ) * (t : ℂ)) = greenScalar k := by
    ext t; simp [greenScalar]
  rw [hfun] at hdiv
  have hval :
      (Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) * (Complex.I * (k : ℂ)) *
          (((4 * Real.pi : ℝ) : ℂ) * (r : ℂ)) -
        Complex.exp (Complex.I * (k : ℂ) * (r : ℂ)) * (((4 * Real.pi : ℝ) : ℂ) * 1)) /
        (((4 * Real.pi : ℝ) : ℂ) * (r : ℂ)) ^ 2 =
      greenH1 k r * (r : ℂ) := by
    unfold greenH1 greenScalar
    push_cast
    field_simp [h4pi, hrC]
  rwa [hval] at hdiv

theorem hasDerivAt_greenH1 (k : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (greenH1 k) (greenH1Deriv k r) r := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hinv : HasDerivAt (fun t : ℝ => ((t : ℂ))⁻¹) (-((r : ℂ) ^ 2)⁻¹) r := by
    have h1 := (Complex.ofRealCLM.hasDerivAt (x := r)).inv hrC
    change HasDerivAt (fun t : ℝ => ((t : ℂ))⁻¹) _ r at h1
    convert h1 using 1
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]
    ring
  have hfac : HasDerivAt (fun t : ℝ => Complex.I * (k : ℂ) - ((t : ℂ))⁻¹)
      ((r : ℂ) ^ 2)⁻¹ r := by
    have h1 := (hasDerivAt_const r (Complex.I * (k : ℂ))).sub hinv
    change HasDerivAt (fun t : ℝ => Complex.I * (k : ℂ) - ((t : ℂ))⁻¹) _ r at h1
    convert h1 using 1
    ring
  have hg := hasDerivAt_greenScalar k hr
  have hprod := (hfac.mul hg).mul hinv
  have hval :
      ((((r : ℂ) ^ 2)⁻¹ * greenScalar k r +
          (Complex.I * (k : ℂ) - (r : ℂ)⁻¹) * (greenH1 k r * (r : ℂ))) * (r : ℂ)⁻¹ +
        (Complex.I * (k : ℂ) - (r : ℂ)⁻¹) * greenScalar k r * -((r : ℂ) ^ 2)⁻¹) =
      greenH1Deriv k r := by
    unfold greenH1Deriv greenH1
    push_cast
    field_simp [hrC]
    ring_nf
    simp only [Complex.I_sq]
    ring
  change HasDerivAt (greenH1 k) _ r at hprod
  simp only [Pi.mul_apply] at hprod
  rwa [hval] at hprod

/-- Explicit first Fréchet derivative of `helmholtzGreen3D k` at `z ≠ 0`. -/
def greenFDeriv1 (k : ℝ) (z : R3) : R3 →L[ℝ] ℂ :=
  greenH1 k ‖z‖ • innerCLM z

/-- Explicit second Fréchet derivative of `helmholtzGreen3D k` at `z ≠ 0`. -/
def greenFDeriv2 (k : ℝ) (z : R3) : R3 →L[ℝ] (R3 →L[ℝ] ℂ) :=
  greenH1 k ‖z‖ • innerCLM +
    csmulRight ((greenH1Deriv k ‖z‖ * ((‖z‖ : ℝ) : ℂ)⁻¹) • innerCLM z) (innerCLM z)

theorem hasFDerivAt_helmholtzGreen3D (k : ℝ) {z : R3} (hz : z ≠ 0) :
    HasFDerivAt (helmholtzGreen3D k) (greenFDeriv1 k z) z := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h1 := (hasDerivAt_greenScalar k hpos).hasFDerivAt.comp z (hasFDerivAt_norm_R3 hz)
  change HasFDerivAt (helmholtzGreen3D k) _ z at h1
  convert h1 using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.toSpanSingleton_apply,
    innerSL_apply_apply, greenFDeriv1, innerCLM_apply_apply, Complex.real_smul, smul_eq_mul]
  have hzC : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  push_cast
  field_simp [hzC]

theorem hasFDerivAt_greenFDeriv1 (k : ℝ) {z : R3} (hz : z ≠ 0) :
    HasFDerivAt (greenFDeriv1 k) (greenFDeriv2 k z) z := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hc : HasFDerivAt (fun x : R3 => greenH1 k ‖x‖)
      ((greenH1Deriv k ‖z‖ * ((‖z‖ : ℝ) : ℂ)⁻¹) • innerCLM z) z := by
    have h1 := (hasDerivAt_greenH1 k hpos).hasFDerivAt.comp z (hasFDerivAt_norm_R3 hz)
    change HasFDerivAt (fun x : R3 => greenH1 k ‖x‖) _ z at h1
    convert h1 using 1
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, innerCLM_apply_apply,
      Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  exact hasFDerivAt_csmul_clm hc innerCLM.hasFDerivAt

/-- Symmetry of the Hessian `greenFDeriv2 k z v w = greenFDeriv2 k z w v`. -/
theorem greenFDeriv2_symm (k : ℝ) (z v w : R3) :
    greenFDeriv2 k z v w = greenFDeriv2 k z w v := by
  unfold greenFDeriv2
  simp only [add_apply, smul_apply, csmulRight_apply, innerCLM_apply_apply, smul_eq_mul,
    real_inner_comm v w]
  ring

/-- Trace of `greenFDeriv2 k z` over any orthonormal basis equals `-(k²) G_k(z)` for `z ≠ 0`. -/
theorem trace_greenFDeriv2 (k : ℝ) (b : OrthonormalBasis (Fin 3) ℝ R3) {z : R3} (hz : z ≠ 0) :
    ∑ j : Fin 3, greenFDeriv2 k z (b j) (b j) = -((k : ℂ) ^ 2) * helmholtzGreen3D k z := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hzC : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hnorm_sum : ∑ j : Fin 3, (⟪z, b j⟫ : ℂ) ^ 2 = (‖z‖ : ℂ) ^ 2 := by
    have hR : ∑ j : Fin 3, ⟪z, b j⟫ ^ 2 = ‖z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner z z]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sq, real_inner_comm (b j) z]
    rw [← Complex.ofReal_pow, ← hR, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => by push_cast; ring
  have hdiag : ∀ j : Fin 3, (⟪b j, b j⟫ : ℂ) = 1 := fun j => by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow, Complex.ofReal_one]
  have hterm : ∀ j : Fin 3,
      greenFDeriv2 k z (b j) (b j) =
        greenH1 k ‖z‖ + (greenH1Deriv k ‖z‖ * (‖z‖ : ℂ)⁻¹) * (⟪z, b j⟫ : ℂ) ^ 2 := by
    intro j
    unfold greenFDeriv2
    simp only [add_apply, smul_apply, csmulRight_apply, innerCLM_apply_apply, smul_eq_mul, hdiag j,
      mul_one]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum, hnorm_sum]
  have hode := radial_helmholtz_green_identity k hpos
  have hsimp : (3 : ℂ) * greenH1 k ‖z‖ + greenH1Deriv k ‖z‖ * (‖z‖ : ℂ)⁻¹ * (‖z‖ : ℂ) ^ 2 =
      (‖z‖ : ℂ) * greenH1Deriv k ‖z‖ + 3 * greenH1 k ‖z‖ := by
    field_simp [hzC]
    ring
  rw [hsimp, helmholtzGreen3D_eq_greenScalar]
  linear_combination hode

/-- **Literal Classical 3D Helmholtz PDE for the Outgoing Green's Function Away from `0`:**
`Δ (helmholtzGreen3D k) z + k² helmholtzGreen3D k z = 0` for EVERY `z ≠ 0`. -/
theorem helmholtz_green3D_away_zero (k : ℝ) {z : R3} (hz : z ≠ 0) :
    Δ (helmholtzGreen3D k) z + (k : ℂ) ^ 2 * helmholtzGreen3D k z = 0 := by
  have hnhds : {x : R3 | x ≠ 0} ∈ 𝓝 z := isOpen_ne.mem_nhds hz
  have hfderiv_ev : fderiv ℝ (helmholtzGreen3D k) =ᶠ[𝓝 z] greenFDeriv1 k := by
    filter_upwards [hnhds] with x hx
    exact (hasFDerivAt_helmholtzGreen3D k hx).fderiv
  have hf2 : fderiv ℝ (fderiv ℝ (helmholtzGreen3D k)) z = greenFDeriv2 k z := by
    rw [hfderiv_ev.fderiv_eq]
    exact (hasFDerivAt_greenFDeriv1 k hz).fderiv
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hf2]
  rw [trace_greenFDeriv2 k (EuclideanSpace.basisFun (Fin 3) ℝ) hz]
  ring

theorem norm_greenScalar_le (k : ℝ) {r δ : ℝ} (hδ : 0 < δ) (hr : δ ≤ r) :
    ‖greenScalar k r‖ ≤ (4 * Real.pi * δ)⁻¹ := by
  have hr_pos : 0 < r := lt_of_lt_of_le hδ hr
  unfold greenScalar
  rw [norm_div]
  have hexp : ‖Complex.exp (Complex.I * (k : ℂ) * (r : ℂ))‖ = 1 := by
    have harg : Complex.I * (k : ℂ) * (r : ℂ) = ((k * r : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), one_div]
  exact inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos])

theorem norm_greenFDeriv1_le (k : ℝ) {z : R3} {δ : ℝ} (hδ : 0 < δ) (hz : δ ≤ ‖z‖) :
    ‖greenFDeriv1 k z‖ ≤ (4 * Real.pi * δ)⁻¹ * (|k| + δ⁻¹) := by
  have hr_pos : 0 < ‖z‖ := lt_of_lt_of_le hδ hz
  unfold greenFDeriv1 greenH1
  rw [norm_smul]
  have h1 : ‖Complex.I * (k : ℂ) - ((‖z‖ : ℝ) : ℂ)⁻¹‖ ≤ |k| + δ⁻¹ := by
    have hinv : ‖z‖⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hz
    calc ‖Complex.I * (k : ℂ) - ((‖z‖ : ℝ) : ℂ)⁻¹‖
        ≤ ‖Complex.I * (k : ℂ)‖ + ‖((‖z‖ : ℝ) : ℂ)⁻¹‖ := norm_sub_le _ _
      _ = |k| + ‖z‖⁻¹ := by
          rw [norm_mul, Complex.norm_I, one_mul, norm_inv, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr_pos]
      _ ≤ |k| + δ⁻¹ := by gcongr
  have h2 : ‖greenScalar k ‖z‖‖ ≤ (4 * Real.pi * δ)⁻¹ := norm_greenScalar_le k hδ hz
  have h3 : ‖((‖z‖ : ℝ) : ℂ)⁻¹‖ * ‖innerCLM z‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
    calc ‖z‖⁻¹ * ‖innerCLM z‖ ≤ ‖z‖⁻¹ * ‖z‖ :=
          mul_le_mul_of_nonneg_left (norm_innerCLM_apply_le z) (inv_nonneg.mpr hr_pos.le)
      _ = 1 := inv_mul_cancel₀ hr_pos.ne'
  rw [norm_mul, norm_mul, mul_assoc]
  calc ‖Complex.I * (k : ℂ) - ((‖z‖ : ℝ) : ℂ)⁻¹‖ * ‖greenScalar k ‖z‖‖ *
          (‖((‖z‖ : ℝ) : ℂ)⁻¹‖ * ‖innerCLM z‖)
      ≤ (|k| + δ⁻¹) * (4 * Real.pi * δ)⁻¹ * 1 := by gcongr
    _ = (4 * Real.pi * δ)⁻¹ * (|k| + δ⁻¹) := by ring

theorem norm_greenFDeriv2_le (k : ℝ) {z : R3} {δ : ℝ} (hδ : 0 < δ) (hz : δ ≤ ‖z‖) :
    ‖greenFDeriv2 k z‖ ≤ (4 * Real.pi * δ)⁻¹ * (k ^ 2 + 4 * |k| * δ⁻¹ + 4 * δ⁻¹ ^ 2) := by
  have hr_pos : 0 < ‖z‖ := lt_of_lt_of_le hδ hz
  have hinv_le : ‖z‖⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hz
  have hgs : ‖greenScalar k ‖z‖‖ ≤ (4 * Real.pi * δ)⁻¹ := norm_greenScalar_le k hδ hz
  have hh1 : ‖greenH1 k ‖z‖‖ ≤ (4 * Real.pi * δ)⁻¹ * (|k| * δ⁻¹ + δ⁻¹ ^ 2) := by
    unfold greenH1
    have ha : ‖Complex.I * (k : ℂ) - ((‖z‖ : ℝ) : ℂ)⁻¹‖ ≤ |k| + δ⁻¹ := by
      calc ‖Complex.I * (k : ℂ) - ((‖z‖ : ℝ) : ℂ)⁻¹‖
          ≤ ‖Complex.I * (k : ℂ)‖ + ‖((‖z‖ : ℝ) : ℂ)⁻¹‖ := norm_sub_le _ _
        _ = |k| + ‖z‖⁻¹ := by
            rw [norm_mul, Complex.norm_I, one_mul, norm_inv, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr_pos]
        _ ≤ |k| + δ⁻¹ := by gcongr
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
    calc ‖Complex.I * (k : ℂ) - ((‖z‖ : ℝ) : ℂ)⁻¹‖ * ‖greenScalar k ‖z‖‖ * ‖z‖⁻¹
        ≤ (|k| + δ⁻¹) * (4 * Real.pi * δ)⁻¹ * δ⁻¹ := by gcongr
      _ = (4 * Real.pi * δ)⁻¹ * (|k| * δ⁻¹ + δ⁻¹ ^ 2) := by ring
  have hh1d : ‖greenH1Deriv k ‖z‖‖ * ‖z‖ ≤
      (4 * Real.pi * δ)⁻¹ * (k ^ 2 + 3 * |k| * δ⁻¹ + 3 * δ⁻¹ ^ 2) := by
    unfold greenH1Deriv
    have hb : ‖-((k ^ 2 : ℝ) : ℂ) - 3 * Complex.I * (k : ℂ) * ((‖z‖ : ℝ) : ℂ)⁻¹ +
        3 * (((‖z‖ ^ 2 : ℝ) : ℂ))⁻¹‖ ≤ k ^ 2 + 3 * |k| * δ⁻¹ + 3 * δ⁻¹ ^ 2 := by
      have hsub1 := norm_sub_le (-((k ^ 2 : ℝ) : ℂ))
        (3 * Complex.I * (k : ℂ) * ((‖z‖ : ℝ) : ℂ)⁻¹)
      calc ‖-((k ^ 2 : ℝ) : ℂ) - 3 * Complex.I * (k : ℂ) * ((‖z‖ : ℝ) : ℂ)⁻¹ +
              3 * (((‖z‖ ^ 2 : ℝ) : ℂ))⁻¹‖
          ≤ ‖-((k ^ 2 : ℝ) : ℂ) - 3 * Complex.I * (k : ℂ) * ((‖z‖ : ℝ) : ℂ)⁻¹‖ +
              ‖3 * (((‖z‖ ^ 2 : ℝ) : ℂ))⁻¹‖ := norm_add_le _ _
        _ ≤ (‖-((k ^ 2 : ℝ) : ℂ)‖ + ‖3 * Complex.I * (k : ℂ) * ((‖z‖ : ℝ) : ℂ)⁻¹‖) +
              ‖3 * (((‖z‖ ^ 2 : ℝ) : ℂ))⁻¹‖ := by gcongr
        _ = k ^ 2 + 3 * |k| * ‖z‖⁻¹ + 3 * (‖z‖⁻¹) ^ 2 := by
            rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k),
              norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
              Complex.norm_real, Real.norm_eq_abs, norm_inv, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos hr_pos, norm_inv, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (sq_pos_of_pos hr_pos), inv_pow, mul_one]
        _ ≤ k ^ 2 + 3 * |k| * δ⁻¹ + 3 * δ⁻¹ ^ 2 := by gcongr
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
      mul_assoc, mul_assoc, inv_mul_cancel₀ hr_pos.ne', mul_one]
    calc ‖-((k ^ 2 : ℝ) : ℂ) - 3 * Complex.I * (k : ℂ) * ((‖z‖ : ℝ) : ℂ)⁻¹ +
            3 * (((‖z‖ ^ 2 : ℝ) : ℂ))⁻¹‖ * ‖greenScalar k ‖z‖‖
        ≤ (k ^ 2 + 3 * |k| * δ⁻¹ + 3 * δ⁻¹ ^ 2) * (4 * Real.pi * δ)⁻¹ := by gcongr
      _ = (4 * Real.pi * δ)⁻¹ * (k ^ 2 + 3 * |k| * δ⁻¹ + 3 * δ⁻¹ ^ 2) := by ring
  unfold greenFDeriv2
  have hterm1 : ‖greenH1 k ‖z‖ • innerCLM‖ ≤
      (4 * Real.pi * δ)⁻¹ * (|k| * δ⁻¹ + δ⁻¹ ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [smul_apply, norm_smul]
    exact mul_le_mul hh1 (norm_innerCLM_apply_le v) (norm_nonneg _) (by positivity)
  have hterm2 :
      ‖csmulRight ((greenH1Deriv k ‖z‖ * ((‖z‖ : ℝ) : ℂ)⁻¹) • innerCLM z) (innerCLM z)‖ ≤
        (4 * Real.pi * δ)⁻¹ * (k ^ 2 + 3 * |k| * δ⁻¹ + 3 * δ⁻¹ ^ 2) := by
    refine (norm_csmulRight_le _ _).trans ?_
    rw [norm_smul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
    calc ‖greenH1Deriv k ‖z‖‖ * ‖z‖⁻¹ * ‖innerCLM z‖ * ‖innerCLM z‖
        ≤ ‖greenH1Deriv k ‖z‖‖ * ‖z‖⁻¹ * ‖z‖ * ‖z‖ := by
          gcongr
          · exact norm_innerCLM_apply_le z
          · exact norm_innerCLM_apply_le z
      _ = ‖greenH1Deriv k ‖z‖‖ * ‖z‖ := by
          rw [mul_assoc ‖greenH1Deriv k ‖z‖‖, inv_mul_cancel₀ hr_pos.ne', mul_one]
      _ ≤ (4 * Real.pi * δ)⁻¹ * (k ^ 2 + 3 * |k| * δ⁻¹ + 3 * δ⁻¹ ^ 2) := hh1d
  calc ‖greenH1 k ‖z‖ • innerCLM +
          csmulRight ((greenH1Deriv k ‖z‖ * ((‖z‖ : ℝ) : ℂ)⁻¹) • innerCLM z) (innerCLM z)‖
      ≤ ‖greenH1 k ‖z‖ • innerCLM‖ +
          ‖csmulRight ((greenH1Deriv k ‖z‖ * ((‖z‖ : ℝ) : ℂ)⁻¹) • innerCLM z) (innerCLM z)‖ :=
        ContinuousLinearMap.opNorm_add_le _ _
    _ ≤ (4 * Real.pi * δ)⁻¹ * (|k| * δ⁻¹ + δ⁻¹ ^ 2) +
          (4 * Real.pi * δ)⁻¹ * (k ^ 2 + 3 * |k| * δ⁻¹ + 3 * δ⁻¹ ^ 2) :=
        add_le_add hterm1 hterm2
    _ = (4 * Real.pi * δ)⁻¹ * (k ^ 2 + 4 * |k| * δ⁻¹ + 4 * δ⁻¹ ^ 2) := by ring

private theorem continuousOn_greenFDeriv1 (k : ℝ) :
    ContinuousOn (greenFDeriv1 k) {z : R3 | z ≠ 0} := fun _ hz =>
  (hasFDerivAt_greenFDeriv1 k hz).continuousAt.continuousWithinAt

private theorem continuousOn_greenFDeriv2_apply (k : ℝ) (v : R3) :
    ContinuousOn (fun z : R3 => greenFDeriv2 k z v) {z : R3 | z ≠ 0} := by
  intro z hz
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnorm_c : ContinuousAt (fun x : R3 => ‖x‖) z := continuous_norm.continuousAt
  have hgs_c : ContinuousAt (fun x : R3 => greenScalar k ‖x‖) z :=
    (hasFDerivAt_helmholtzGreen3D k hz).continuousAt
  have hh1_c : ContinuousAt (fun x : R3 => greenH1 k ‖x‖) z :=
    ((hasDerivAt_greenH1 k hpos).continuousAt).comp hnorm_c
  have hinv_c : ContinuousAt (fun x : R3 => ((‖x‖ : ℝ) : ℂ)⁻¹) z :=
    (Complex.continuous_ofReal.continuousAt.comp hnorm_c).inv₀
      (Complex.ofReal_ne_zero.mpr hpos.ne')
  have hinv2_c : ContinuousAt (fun x : R3 => (((‖x‖ ^ 2 : ℝ) : ℂ))⁻¹) z :=
    (Complex.continuous_ofReal.continuousAt.comp (hnorm_c.pow 2)).inv₀
      (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hpos).ne')
  have hh1d_c : ContinuousAt (fun x : R3 => greenH1Deriv k ‖x‖) z := by
    unfold greenH1Deriv
    exact (((continuousAt_const.sub (continuousAt_const.mul hinv_c)).add
      (continuousAt_const.mul hinv2_c)).mul hgs_c).mul hinv_c
  have hinner_c : ContinuousAt (fun x : R3 => (⟪x, v⟫ : ℂ)) z :=
    Complex.continuous_ofReal.continuousAt.comp
      (continuous_id.inner continuous_const).continuousAt
  have h1 : ContinuousAt (fun x : R3 => greenH1 k ‖x‖ • innerCLM v) z :=
    hh1_c.smul continuousAt_const
  have h2 : ContinuousAt (fun x : R3 =>
      (greenH1Deriv k ‖x‖ * ((‖x‖ : ℝ) : ℂ)⁻¹ * (⟪x, v⟫ : ℂ)) • innerCLM x) z :=
    ((hh1d_c.mul hinv_c).mul hinner_c).smul innerCLM.continuous.continuousAt
  have heq : (fun x : R3 => greenFDeriv2 k x v) =
      fun x : R3 => greenH1 k ‖x‖ • innerCLM v +
        (greenH1Deriv k ‖x‖ * ((‖x‖ : ℝ) : ℂ)⁻¹ * (⟪x, v⟫ : ℂ)) • innerCLM x := by
    ext x w
    unfold greenFDeriv2
    simp only [add_apply, smul_apply, csmulRight_apply, innerCLM_apply_apply, smul_eq_mul]
  rw [heq]
  exact (h1.add h2).continuousWithinAt

/-- Reconstruct a continuous `ℝ`-linear map `R3 →L[ℝ] ℂ` from its values on an orthonormal basis. -/
private def reconstructCLM (b : OrthonormalBasis (Fin 3) ℝ R3) :
    (Fin 3 → ℂ) →L[ℝ] (R3 →L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun c => ∑ j : Fin 3, c j • innerCLM (b j)
      map_add' := fun c₁ c₂ => by
        ext v
        simp only [Pi.add_apply, add_apply, FunLike.coe_sum, Finset.sum_apply,
          smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      map_smul' := fun r c => by
        ext v
        simp only [Pi.smul_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
          RingHom.id_apply, Complex.real_smul, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
    3
    fun c => by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      change ‖(∑ j : Fin 3, c j • innerCLM (b j)) v‖ ≤ 3 * ‖c‖ * ‖v‖
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, innerCLM_apply_apply,
        smul_eq_mul]
      calc ‖∑ j : Fin 3, c j * (⟪b j, v⟫ : ℂ)‖
          ≤ ∑ j : Fin 3, ‖c j * (⟪b j, v⟫ : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin 3, ‖c‖ * ‖v‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have h1 : ‖c j‖ ≤ ‖c‖ := norm_le_pi_norm c j
            have h2 : |⟪b j, v⟫| ≤ ‖v‖ := by
              simpa [b.orthonormal.1 j] using abs_real_inner_le_norm (b j) v
            exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg c)
        _ = 3 * ‖c‖ * ‖v‖ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

private theorem reconstructCLM_apply_basis (b : OrthonormalBasis (Fin 3) ℝ R3)
    (c : Fin 3 → ℂ) (i : Fin 3) : reconstructCLM b c (b i) = c i := by
  change (∑ j : Fin 3, c j • innerCLM (b j)) (b i) = c i
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, innerCLM_apply_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, Complex.ofReal_one, mul_one]
  · intro j _ hji
    rw [b.orthonormal.2 hji, Complex.ofReal_zero, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem reconstructCLM_eval (b : OrthonormalBasis (Fin 3) ℝ R3) (L : R3 →L[ℝ] ℂ) :
    reconstructCLM b (fun j => L (b j)) = L := by
  ext v
  change (∑ j : Fin 3, L (b j) • innerCLM (b j)) v = L v
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, innerCLM_apply_apply,
    smul_eq_mul]
  conv_rhs => rw [← b.sum_repr' v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Complex.real_smul, mul_comm]

/-- Total physical 3D wavefield `u_total(x) = e^{i k ⟨x, θ⟩} + k² ∫_X G_k(x - y) η(y) u(y) dy`
defined everywhere on `ℝ³`. -/
def totalWavefield3D (k : ℝ) (θ : R3) {X : Set R3} {hX : MeasurableSet X}
    (η : SupportedL2 X hX) (u : LInfR3 X) (x : R3) : ℂ :=
  planeWaveFun k θ x + helmholtzVolumeRaw k η u x

private theorem hasFDerivAt_helmholtzVolumeRaw_exterior (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (_hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) {x : R3} (hx : R < ‖x‖) :
    HasFDerivAt (helmholtzVolumeRaw k η u)
      (((k ^ 2 : ℝ) : ℂ) • ∫ y in X, ((η : L2R 3) y * u y) • greenFDeriv1 k (x - y)) x := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  set δ : ℝ := (‖x‖ - R) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hdist : ∀ x' ∈ Metric.ball x δ, ∀ y ∈ X, δ ≤ ‖x' - y‖ := by
    intro x' hx' y hy
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
    have hx'x : ‖x' - x‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hx'
    have htri : ‖x‖ ≤ ‖x' - y‖ + ‖x' - x‖ + ‖y‖ := by
      have heq : x = (x' - y) - (x' - x) + y := by abel
      have hsub := norm_sub_le (x' - y) (x' - x)
      calc ‖x‖ = ‖(x' - y) - (x' - x) + y‖ := congrArg norm heq
        _ ≤ ‖(x' - y) - (x' - x)‖ + ‖y‖ := norm_add_le _ _
        _ ≤ (‖x' - y‖ + ‖x' - x‖) + ‖y‖ := by gcongr
    dsimp only [δ] at htri hx'x ⊢
    linarith
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have hρ_int : Integrable (fun y : R3 => (η : L2R 3) y * u y) μX :=
    (integrable_eta_mul_u_X hXfin η u).1
  let F : R3 → R3 → ℂ := fun x' y => helmholtzGreen3D k (x' - y) * ((η : L2R 3) y * u y)
  let F' : R3 → R3 → (R3 →L[ℝ] ℂ) := fun x' y =>
    ((η : L2R 3) y * u y) • greenFDeriv1 k (x' - y)
  have hF_meas : ∀ᶠ x' in 𝓝 x, AEStronglyMeasurable (F x') μX :=
    Eventually.of_forall fun x' =>
      ((measurable_helmholtzGreen3D k).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hρ_int.aestronglyMeasurable
  have hF_int : Integrable (F x) μX := by
    refine (hρ_int.norm.const_mul (4 * Real.pi * δ)⁻¹).mono'
      (hF_meas.self_of_nhds) ?_
    filter_upwards [ae_restrict_mem hX] with y hy
    dsimp only [F]
    rw [norm_mul, helmholtzGreen3D_eq_greenScalar]
    exact mul_le_mul_of_nonneg_right
      (norm_greenScalar_le k hδ (hdist x (Metric.mem_ball_self hδ) y hy)) (norm_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F' x) μX := by
    have hg1 : AEStronglyMeasurable (fun y : R3 => greenFDeriv1 k (x - y)) μX := by
      have hsub : MapsTo (fun y : R3 => x - y) X {z : R3 | z ≠ 0} := fun y hy => by
        intro h0
        dsimp only at h0
        have hle := hdist x (Metric.mem_ball_self hδ) y hy
        rw [h0, norm_zero] at hle; linarith
      exact ((continuousOn_greenFDeriv1 k).comp (continuous_const.sub continuous_id).continuousOn
        hsub).aestronglyMeasurable hX
    exact hρ_int.aestronglyMeasurable.smul hg1
  have hbound : ∀ᵐ y ∂μX, ∀ x' ∈ Metric.ball x δ,
      ‖F' x' y‖ ≤ ((4 * Real.pi * δ)⁻¹ * (|k| + δ⁻¹)) * ‖(η : L2R 3) y * u y‖ := by
    filter_upwards [ae_restrict_mem hX] with y hy x' hx'
    dsimp only [F']
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_greenFDeriv1_le k hδ (hdist x' hx' y hy))
      (norm_nonneg _)
  have hdiff : ∀ᵐ y ∂μX, ∀ x' ∈ Metric.ball x δ, HasFDerivAt (F · y) (F' x' y) x' := by
    filter_upwards [ae_restrict_mem hX] with y hy x' hx'
    have hne : x' - y ≠ 0 := by
      intro h0
      have hle := hdist x' hx' y hy
      rw [h0, norm_zero] at hle; linarith
    have hG := (hasFDerivAt_helmholtzGreen3D k hne).comp x' ((hasFDerivAt_id x').sub_const y)
    have hmul := hG.mul_const ((η : L2R 3) y * u y)
    rw [ContinuousLinearMap.comp_id] at hmul
    exact hmul
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x hδ)
    hF_meas hF_int hF'_meas hbound (hρ_int.norm.const_mul _) hdiff
  exact hmain.const_smul ((k ^ 2 : ℝ) : ℂ)

private theorem hasFDerivAt_helmholtzVolumeRaw_fderiv_exterior (k : ℝ)
    (b : OrthonormalBasis (Fin 3) ℝ R3) {X : Set R3}
    {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) {x₀ : R3} (hx₀ : R < ‖x₀‖) :
    HasFDerivAt (fderiv ℝ (helmholtzVolumeRaw k η u))
      ((reconstructCLM b).comp (ContinuousLinearMap.pi fun j : Fin 3 =>
        ((k ^ 2 : ℝ) : ℂ) •
          ∫ y in X, ((η : L2R 3) y * u y) • greenFDeriv2 k (x₀ - y) (b j))) x₀ := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  set δ : ℝ := (‖x₀‖ - R) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hball_out : ∀ x ∈ Metric.ball x₀ δ, R < ‖x‖ := by
    intro x hx
    have hxx₀ : ‖x₀ - x‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hx
    have htri : ‖x₀‖ ≤ ‖x‖ + ‖x₀ - x‖ := by
      calc ‖x₀‖ = ‖x + (x₀ - x)‖ := by congr 1; abel
        _ ≤ ‖x‖ + ‖x₀ - x‖ := norm_add_le _ _
    dsimp only [δ] at htri hxx₀
    linarith
  have hdist : ∀ x ∈ Metric.ball x₀ δ, ∀ y ∈ X, δ ≤ ‖x - y‖ := by
    intro x hx y hy
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
    have hxx₀ : ‖x - x₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have htri : ‖x₀‖ ≤ ‖x - y‖ + ‖x - x₀‖ + ‖y‖ := by
      have heq : x₀ = (x - y) - (x - x₀) + y := by abel
      have hsub := norm_sub_le (x - y) (x - x₀)
      calc ‖x₀‖ = ‖(x - y) - (x - x₀) + y‖ := congrArg norm heq
        _ ≤ ‖(x - y) - (x - x₀)‖ + ‖y‖ := norm_add_le _ _
        _ ≤ (‖x - y‖ + ‖x - x₀‖) + ‖y‖ := by gcongr
    dsimp only [δ] at htri hxx₀ ⊢
    linarith
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have hρ_int : Integrable (fun y : R3 => (η : L2R 3) y * u y) μX :=
    (integrable_eta_mul_u_X hXfin η u).1
  set C2 : ℝ := (4 * Real.pi * δ)⁻¹ * (k ^ 2 + 4 * |k| * δ⁻¹ + 4 * δ⁻¹ ^ 2)
  have hcoord : ∀ j : Fin 3,
      HasFDerivAt (fun x : R3 => fderiv ℝ (helmholtzVolumeRaw k η u) x (b j))
        (((k ^ 2 : ℝ) : ℂ) •
          ∫ y in X, ((η : L2R 3) y * u y) • greenFDeriv2 k (x₀ - y) (b j)) x₀ := by
    intro j
    let G : R3 → R3 → ℂ := fun x y => ((η : L2R 3) y * u y) * greenFDeriv1 k (x - y) (b j)
    let G' : R3 → R3 → (R3 →L[ℝ] ℂ) := fun x y =>
      ((η : L2R 3) y * u y) • greenFDeriv2 k (x - y) (b j)
    have hG_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (G x) μX := by
      filter_upwards [Metric.ball_mem_nhds x₀ hδ] with x hx
      have hsub : MapsTo (fun y : R3 => x - y) X {z : R3 | z ≠ 0} := fun y hy h0 => by
        dsimp only at h0
        have hle := hdist x hx y hy; rw [h0, norm_zero] at hle; linarith
      have hg1_cont : ContinuousOn (fun y : R3 => greenFDeriv1 k (x - y) (b j)) X :=
        (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp_continuousOn
          ((continuousOn_greenFDeriv1 k).comp (continuous_const.sub continuous_id).continuousOn
            hsub)
      exact hρ_int.aestronglyMeasurable.mul (hg1_cont.aestronglyMeasurable hX)
    have hG_int : Integrable (G x₀) μX := by
      refine (hρ_int.norm.const_mul ((4 * Real.pi * δ)⁻¹ * (|k| + δ⁻¹))).mono'
        (hG_meas.self_of_nhds) ?_
      filter_upwards [ae_restrict_mem hX] with y hy
      dsimp only [G]
      rw [norm_mul, mul_comm]
      have h1 : ‖greenFDeriv1 k (x₀ - y) (b j)‖ ≤ (4 * Real.pi * δ)⁻¹ * (|k| + δ⁻¹) := by
        calc ‖greenFDeriv1 k (x₀ - y) (b j)‖
            ≤ ‖greenFDeriv1 k (x₀ - y)‖ * ‖b j‖ := (greenFDeriv1 k (x₀ - y)).le_opNorm (b j)
          _ = ‖greenFDeriv1 k (x₀ - y)‖ := by rw [b.orthonormal.1 j, mul_one]
          _ ≤ (4 * Real.pi * δ)⁻¹ * (|k| + δ⁻¹) :=
              norm_greenFDeriv1_le k hδ (hdist x₀ (Metric.mem_ball_self hδ) y hy)
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have hG'_meas : AEStronglyMeasurable (G' x₀) μX := by
      have hsub : MapsTo (fun y : R3 => x₀ - y) X {z : R3 | z ≠ 0} := fun y hy h0 => by
        dsimp only at h0
        have hle := hdist x₀ (Metric.mem_ball_self hδ) y hy; rw [h0, norm_zero] at hle; linarith
      exact hρ_int.aestronglyMeasurable.smul
        (((continuousOn_greenFDeriv2_apply k (b j)).comp
          (continuous_const.sub continuous_id).continuousOn hsub).aestronglyMeasurable hX)
    have hG'_bound : ∀ᵐ y ∂μX, ∀ x ∈ Metric.ball x₀ δ,
        ‖G' x y‖ ≤ C2 * ‖(η : L2R 3) y * u y‖ := by
      filter_upwards [ae_restrict_mem hX] with y hy x hx
      dsimp only [G', C2]
      rw [norm_smul, mul_comm]
      have h2 : ‖greenFDeriv2 k (x - y) (b j)‖ ≤
          (4 * Real.pi * δ)⁻¹ * (k ^ 2 + 4 * |k| * δ⁻¹ + 4 * δ⁻¹ ^ 2) := by
        calc ‖greenFDeriv2 k (x - y) (b j)‖
            ≤ ‖greenFDeriv2 k (x - y)‖ * ‖b j‖ := (greenFDeriv2 k (x - y)).le_opNorm (b j)
          _ = ‖greenFDeriv2 k (x - y)‖ := by rw [b.orthonormal.1 j, mul_one]
          _ ≤ (4 * Real.pi * δ)⁻¹ * (k ^ 2 + 4 * |k| * δ⁻¹ + 4 * δ⁻¹ ^ 2) :=
              norm_greenFDeriv2_le k hδ (hdist x hx y hy)
      exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    have hG_diff : ∀ᵐ y ∂μX, ∀ x ∈ Metric.ball x₀ δ, HasFDerivAt (G · y) (G' x y) x := by
      filter_upwards [ae_restrict_mem hX] with y hy x hx
      have hne : x - y ≠ 0 := fun h0 => by
        have hle := hdist x hx y hy; rw [h0, norm_zero] at hle; linarith
      have h1 := ((ContinuousLinearMap.apply ℝ ℂ (b j)).hasFDerivAt.comp x
        ((hasFDerivAt_greenFDeriv1 k hne).comp x ((hasFDerivAt_id x).sub_const y)))
      have heq_d : (ContinuousLinearMap.apply ℝ ℂ (b j)).comp
          ((greenFDeriv2 k (x - y)).comp (ContinuousLinearMap.id ℝ R3)) =
          greenFDeriv2 k (x - y) (b j) := by
        ext w
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
          ContinuousLinearMap.id_apply]
        exact greenFDeriv2_symm k (x - y) w (b j)
      rw [heq_d] at h1
      have h2 := h1.const_mul ((η : L2R 3) y * u y)
      exact h2
    have hmain := (hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ hδ)
      hG_meas hG_int hG'_meas hG'_bound (hρ_int.norm.const_mul C2) hG_diff).const_smul
      ((k ^ 2 : ℝ) : ℂ)
    refine hmain.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds x₀ hδ] with x hx
    rw [(hasFDerivAt_helmholtzVolumeRaw_exterior k hR hXsub η u (hball_out x hx)).fderiv]
    have hF1_int :
        Integrable (fun y : R3 => ((η : L2R 3) y * u y) • greenFDeriv1 k (x - y)) μX := by
      have hsub : MapsTo (fun y : R3 => x - y) X {z : R3 | z ≠ 0} := fun y hy h0 => by
        dsimp only at h0
        have hle := hdist x hx y hy; rw [h0, norm_zero] at hle; linarith
      refine (hρ_int.norm.const_mul ((4 * Real.pi * δ)⁻¹ * (|k| + δ⁻¹))).mono'
        (hρ_int.aestronglyMeasurable.smul
          (((continuousOn_greenFDeriv1 k).comp (continuous_const.sub continuous_id).continuousOn
            hsub).aestronglyMeasurable hX)) ?_
      filter_upwards [ae_restrict_mem hX] with y hy
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_greenFDeriv1_le k hδ (hdist x hx y hy)) (norm_nonneg _)
    change (((k ^ 2 : ℝ) : ℂ) • ∫ y in X, ((η : L2R 3) y * u y) • greenFDeriv1 k (x - y)) (b j) =
      ((k ^ 2 : ℝ) : ℂ) • ∫ y in X, G x y
    rw [smul_apply, ContinuousLinearMap.integral_apply hF1_int (b j)]
    rfl
  have hpi :
      HasFDerivAt (fun x : R3 => fun j : Fin 3 => fderiv ℝ (helmholtzVolumeRaw k η u) x (b j))
      (ContinuousLinearMap.pi fun j : Fin 3 =>
        ((k ^ 2 : ℝ) : ℂ) •
          ∫ y in X, ((η : L2R 3) y * u y) • greenFDeriv2 k (x₀ - y) (b j)) x₀ :=
    hasFDerivAt_pi.mpr hcoord
  have hrec := (reconstructCLM b).hasFDerivAt.comp x₀ hpi
  have hfun_eq : ((reconstructCLM b) ∘
      fun x : R3 => fun j : Fin 3 => fderiv ℝ (helmholtzVolumeRaw k η u) x (b j)) =
      fderiv ℝ (helmholtzVolumeRaw k η u) := by
    ext x v
    exact congrArg (fun L : R3 →L[ℝ] ℂ => L v) (reconstructCLM_eval b _)
  rwa [hfun_eq] at hrec

/-- **Literal Classical Exterior 3D Helmholtz PDE for the Outgoing Volume Potential:**
`Δ (helmholtzVolumeRaw k η u) x₀ + k² helmholtzVolumeRaw k η u x₀ = 0` at EVERY exterior point
`‖x₀‖ > R`. -/
theorem helmholtz_volumeRaw_exterior (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) {x₀ : R3} (hx₀ : R < ‖x₀‖) :
    Δ (helmholtzVolumeRaw k η u) x₀ + (k : ℂ) ^ 2 * helmholtzVolumeRaw k η u x₀ = 0 := by
  set b := EuclideanSpace.basisFun (Fin 3) ℝ
  set μX : Measure R3 := (volume : Measure R3).restrict X
  set δ : ℝ := (‖x₀‖ - R) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hdist : ∀ y ∈ X, δ ≤ ‖x₀ - y‖ := by
    intro y hy
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
    have htri : ‖x₀‖ ≤ ‖x₀ - y‖ + ‖y‖ := by
      calc ‖x₀‖ = ‖(x₀ - y) + y‖ := by congr 1; abel
        _ ≤ ‖x₀ - y‖ + ‖y‖ := norm_add_le _ _
    dsimp only [δ] at htri ⊢; linarith
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have hρ_int : Integrable (fun y : R3 => (η : L2R 3) y * u y) μX :=
    (integrable_eta_mul_u_X hXfin η u).1
  set C2 : ℝ := (4 * Real.pi * δ)⁻¹ * (k ^ 2 + 4 * |k| * δ⁻¹ + 4 * δ⁻¹ ^ 2)
  have hf2_eq := (hasFDerivAt_helmholtzVolumeRaw_fderiv_exterior k b hR hXsub η u hx₀).fderiv
  have hG'_int : ∀ j : Fin 3,
      Integrable (fun y : R3 => ((η : L2R 3) y * u y) • greenFDeriv2 k (x₀ - y) (b j)) μX := by
    intro j
    have hsub : MapsTo (fun y : R3 => x₀ - y) X {z : R3 | z ≠ 0} := fun y hy h0 => by
      dsimp only at h0
      have hle := hdist y hy; rw [h0, norm_zero] at hle; linarith
    refine (hρ_int.norm.const_mul C2).mono'
      (hρ_int.aestronglyMeasurable.smul
        (((continuousOn_greenFDeriv2_apply k (b j)).comp
          (continuous_const.sub continuous_id).continuousOn hsub).aestronglyMeasurable hX)) ?_
    filter_upwards [ae_restrict_mem hX] with y hy
    rw [norm_smul, mul_comm]
    have h2 : ‖greenFDeriv2 k (x₀ - y) (b j)‖ ≤ C2 := by
      calc ‖greenFDeriv2 k (x₀ - y) (b j)‖
          ≤ ‖greenFDeriv2 k (x₀ - y)‖ * ‖b j‖ := (greenFDeriv2 k (x₀ - y)).le_opNorm (b j)
        _ = ‖greenFDeriv2 k (x₀ - y)‖ := by rw [b.orthonormal.1 j, mul_one]
        _ ≤ C2 := norm_greenFDeriv2_le k hδ (hdist y hy)
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have hint_diag : ∀ j : Fin 3,
      Integrable (fun y : R3 => ((η : L2R 3) y * u y) * greenFDeriv2 k (x₀ - y) (b j) (b j)) μX :=
    fun j =>
      ((hG'_int j).apply_continuousLinearMap (b j)).congr
        (Eventually.of_forall fun _ => by dsimp only; rw [smul_apply, smul_eq_mul])
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hf2_eq,
    ContinuousLinearMap.comp_apply, reconstructCLM_apply_basis, ContinuousLinearMap.pi_apply,
    smul_apply, smul_eq_mul, ← Finset.mul_sum]
  have heval : ∀ j : Fin 3,
      (∫ y in X, ((η : L2R 3) y * u y) • greenFDeriv2 k (x₀ - y) (b j)) (b j) =
        ∫ y in X, ((η : L2R 3) y * u y) * greenFDeriv2 k (x₀ - y) (b j) (b j) := fun j =>
    ContinuousLinearMap.integral_apply (hG'_int j) (b j)
  simp_rw [heval]
  rw [← integral_finsetSum Finset.univ (fun j _ => hint_diag j)]
  have htrace :
      (∫ y in X, ∑ j : Fin 3, ((η : L2R 3) y * u y) * greenFDeriv2 k (x₀ - y) (b j) (b j)) =
        -((k : ℂ) ^ 2) * ∫ y in X, helmholtzGreen3D k (x₀ - y) * ((η : L2R 3) y * u y) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hX] with y hy
    have hne : x₀ - y ≠ 0 := fun h0 => by
      have hle := hdist y hy; rw [h0, norm_zero] at hle; linarith
    rw [← Finset.mul_sum, trace_greenFDeriv2 k b hne]
    ring
  rw [htrace]
  unfold helmholtzVolumeRaw
  push_cast
  ring

/-- **Literal Classical Exterior 3D Helmholtz PDE for the Total Scattered Wavefield:**
`Δ (totalWavefield3D k θ η u) x₀ + k² totalWavefield3D k θ η u x₀ = 0` at EVERY exterior point
`‖x₀‖ > R`. -/
theorem helmholtz_totalWavefield3D_exterior (k : ℝ) {θ : R3} (hθ : ‖θ‖ = 1) {X : Set R3}
    {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) {x₀ : R3} (hx₀ : R < ‖x₀‖) :
    Δ (totalWavefield3D k θ η u) x₀ + (k : ℂ) ^ 2 * totalWavefield3D k θ η u x₀ = 0 := by
  set b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hpw_diff : ∀ x : R3, HasFDerivAt (planeWaveFun k θ)
      (planeWaveFun k θ x • (Complex.I * (k : ℂ)) • innerCLM θ) x := by
    intro x
    let L : R3 →L[ℝ] ℂ := (Complex.I * (k : ℂ)) • innerCLM θ
    have hfun : planeWaveFun k θ = Complex.exp ∘ L := by
      ext y
      simp only [Function.comp_apply, planeWaveFun, L, smul_apply, innerCLM_apply_apply,
        smul_eq_mul, real_inner_comm]
    have hexp : HasFDerivAt Complex.exp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (L x))).restrictScalars ℝ)
        (L x) := (Complex.hasDerivAt_exp (L x)).hasFDerivAt.restrictScalars ℝ
    have hcomp := hexp.comp x L.hasFDerivAt
    have heq :
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
          (Complex.exp (L x))).restrictScalars ℝ).comp L =
          Complex.exp (L x) • L := by
      ext v; simp [mul_comm]
    rw [heq, ← hfun] at hcomp
    have hval : Complex.exp (L x) = planeWaveFun k θ x := congrFun hfun.symm x
    rwa [hval] at hcomp
  have hpw_fderiv : fderiv ℝ (planeWaveFun k θ) =
      fun x => planeWaveFun k θ x • (Complex.I * (k : ℂ)) • innerCLM θ :=
    funext fun x => (hpw_diff x).fderiv
  have hpw_diff2 : DifferentiableAt ℝ (fderiv ℝ (planeWaveFun k θ)) x₀ := by
    rw [hpw_fderiv]
    exact (hasFDerivAt_csmul_clm (hpw_diff x₀) (hasFDerivAt_const _ x₀)).differentiableAt
  set δ : ℝ := (‖x₀‖ - R) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hball_out : ∀ x ∈ Metric.ball x₀ δ, R < ‖x‖ := by
    intro x hx
    have hxx₀ : ‖x₀ - x‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hx
    have htri : ‖x₀‖ ≤ ‖x‖ + ‖x₀ - x‖ := by
      calc ‖x₀‖ = ‖x + (x₀ - x)‖ := by congr 1; abel
        _ ≤ ‖x‖ + ‖x₀ - x‖ := norm_add_le _ _
    dsimp only [δ] at htri hxx₀
    linarith
  have hvol_ev : fderiv ℝ (totalWavefield3D k θ η u) =ᶠ[𝓝 x₀]
      fun x => fderiv ℝ (planeWaveFun k θ) x + fderiv ℝ (helmholtzVolumeRaw k η u) x := by
    filter_upwards [Metric.ball_mem_nhds x₀ hδ] with x hx
    exact fderiv_add (hpw_diff x).differentiableAt
      (hasFDerivAt_helmholtzVolumeRaw_exterior k hR hXsub η u (hball_out x hx)).differentiableAt
  have hvol_diff2 : DifferentiableAt ℝ (fderiv ℝ (helmholtzVolumeRaw k η u)) x₀ :=
    (hasFDerivAt_helmholtzVolumeRaw_fderiv_exterior k (EuclideanSpace.basisFun (Fin 3) ℝ)
      hR hXsub η u hx₀).differentiableAt
  have hf2_add : fderiv ℝ (fderiv ℝ (totalWavefield3D k θ η u)) x₀ =
      fderiv ℝ (fderiv ℝ (planeWaveFun k θ)) x₀ +
        fderiv ℝ (fderiv ℝ (helmholtzVolumeRaw k η u)) x₀ := by
    rw [hvol_ev.fderiv_eq]
    exact fderiv_add hpw_diff2 hvol_diff2
  have hlap_add : Δ (totalWavefield3D k θ η u) x₀ =
      Δ (planeWaveFun k θ) x₀ + Δ (helmholtzVolumeRaw k η u) x₀ := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
      laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
      laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hf2_add,
      add_apply, Finset.sum_add_distrib]
  rw [hlap_add, totalWavefield3D, mul_add]
  have h1 := helmholtz_planeWaveFun k hθ x₀
  have h2 := helmholtz_volumeRaw_exterior k hR hXsub η u hx₀
  linear_combination h1 + h2

end ClassicalExteriorPDE

/-! ### Section 2: Gaussian subordination & exact 3D Yukawa Green's function Fourier transform -/

section YukawaFourierTransform

/-- **Elementary Completing-the-Square Laplace–Gaussian Integral (`c > 0`):**
`∫_{0}^{∞} exp(-u² - c²/u²) du = (√π / 2) exp(-2 c)`. -/
theorem integral_Ioi_exp_neg_sq_sub_div_sq {c : ℝ} (hc : 0 < c) :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ 2 - c ^ 2 / u ^ 2) =
      Real.sqrt Real.pi / 2 * Real.exp (-2 * c) := by
  have hI1_int : IntegrableOn (fun u : ℝ => Real.exp (-u ^ 2 - c ^ 2 / u ^ 2)) (Set.Ioi 0) := by
    have hdom : IntegrableOn (fun u : ℝ => Real.exp (-1 * u ^ 2)) (Set.Ioi 0) :=
      (integrable_exp_neg_mul_sq zero_lt_one).integrableOn
    have hmeas : AEStronglyMeasurable (fun u : ℝ => Real.exp (-u ^ 2 - c ^ 2 / u ^ 2))
        ((volume : Measure ℝ).restrict (Set.Ioi 0)) := by
      have hcont : ContinuousOn (fun u : ℝ => Real.exp (-u ^ 2 - c ^ 2 / u ^ 2)) (Set.Ioi 0) := by
        refine ContinuousOn.rexp ((continuousOn_id.pow 2).neg.sub ?_)
        exact continuousOn_const.div (continuousOn_id.pow 2) fun u hu => pow_ne_zero 2 hu.out.ne'
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (by linarith [div_nonneg (sq_nonneg c) (sq_nonneg u)])
  -- Step A: `u ↦ c / u` shows `∫ (c / u²) exp(-u² - c²/u²) = ∫ exp(-u² - c²/u²)`
  have hinv_img : (fun u : ℝ => c / u) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact div_pos hc hu
    · intro hy
      refine ⟨c / y, div_pos hc hy, ?_⟩
      field_simp [hy.ne']
  have hinv_inj : Set.InjOn (fun u : ℝ => c / u) (Set.Ioi (0 : ℝ)) := by
    intro u₁ hu₁ u₂ hu₂ h
    have h1 := (div_eq_div_iff hu₁.out.ne' hu₂.out.ne').mp h
    exact mul_left_cancel₀ hc.ne' h1.symm
  have hinv_deriv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ => c / x) (-(c / u ^ 2)) (Set.Ioi 0) u := fun u hu => by
    have h1 : HasDerivAt (fun x : ℝ => c * x⁻¹) (c * -(u ^ 2)⁻¹) u :=
      (hasDerivAt_inv hu.out.ne').const_mul c
    have heq : (fun x : ℝ => c * x⁻¹) = fun x : ℝ => c / x := by ext x; ring
    have hd : c * -(u ^ 2)⁻¹ = -(c / u ^ 2) := by ring
    rw [heq, hd] at h1
    exact h1.hasDerivWithinAt
  have hI2_eq :
      ∫ u in Set.Ioi (0 : ℝ), (c / u ^ 2) * Real.exp (-u ^ 2 - c ^ 2 / u ^ 2) =
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ 2 - c ^ 2 / u ^ 2) := by
    have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hinv_deriv hinv_inj
      (fun v : ℝ => Real.exp (-v ^ 2 - c ^ 2 / v ^ 2))
    rw [hinv_img] at h
    rw [h]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [abs_neg, abs_of_pos (div_pos hc (sq_pos_of_pos hu)), smul_eq_mul]
    congr 2
    field_simp [hc.ne', hu.out.ne']
    ring
  have hI2_int : IntegrableOn (fun u : ℝ => (c / u ^ 2) * Real.exp (-u ^ 2 - c ^ 2 / u ^ 2))
      (Set.Ioi 0) := by
    have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hinv_deriv hinv_inj (fun v : ℝ => Real.exp (-v ^ 2 - c ^ 2 / v ^ 2))
    rw [hinv_img] at hiff
    have h1 := hiff.mp hI1_int
    refine h1.congr_fun (fun u hu => ?_) measurableSet_Ioi
    dsimp only
    rw [abs_neg, abs_of_pos (div_pos hc (sq_pos_of_pos hu)), smul_eq_mul]
    congr 2
    field_simp [hc.ne', hu.out.ne']
    ring
  -- Step B: `u ↦ u - c / u` maps `Ioi 0` bijectively onto `univ` with derivative `1 + c / u²`
  have hsub_img : (fun u : ℝ => u - c / u) '' Set.Ioi (0 : ℝ) = Set.univ := by
    ext w
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_univ, iff_true]
    let u : ℝ := (w + Real.sqrt (w ^ 2 + 4 * c)) / 2
    have hdisc : w ^ 2 < w ^ 2 + 4 * c := by linarith
    have hw_lt : |w| < Real.sqrt (w ^ 2 + 4 * c) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg w) hdisc
    have hu_pos : 0 < u := by
      dsimp only [u]
      linarith [(abs_lt.mp hw_lt).1]
    refine ⟨u, hu_pos, ?_⟩
    have hsq : Real.sqrt (w ^ 2 + 4 * c) ^ 2 = w ^ 2 + 4 * c := Real.sq_sqrt (by positivity)
    have hmul : u * (u - w) = c := by
      dsimp only [u]
      nlinarith [hsq]
    have hdiv : c / u = u - w := (div_eq_iff hu_pos.ne').mpr (by linarith)
    linarith
  have hsub_inj : Set.InjOn (fun u : ℝ => u - c / u) (Set.Ioi (0 : ℝ)) := by
    intro u₁ hu₁ u₂ hu₂ h
    by_contra hne
    have hu₁' : 0 < u₁ := hu₁
    have hu₂' : 0 < u₂ := hu₂
    have h1 : (u₁ - u₂) * (1 + c / (u₁ * u₂)) = 0 := by
      have : (u₁ - c / u₁) - (u₂ - c / u₂) = 0 := sub_eq_zero.mpr h
      have hfactor : (u₁ - c / u₁) - (u₂ - c / u₂) = (u₁ - u₂) * (1 + c / (u₁ * u₂)) := by
        field_simp [hu₁'.ne', hu₂'.ne']; ring
      linarith
    have hpos : 0 < 1 + c / (u₁ * u₂) := by positivity
    have h0 := (mul_eq_zero.mp h1).resolve_right hpos.ne'
    exact hne (sub_eq_zero.mp h0)
  have hsub_deriv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ => x - c / x) (1 + c / u ^ 2) (Set.Ioi 0) u := fun u hu => by
    have h1 := (hasDerivWithinAt_id u (Set.Ioi 0)).sub (hinv_deriv u hu)
    change HasDerivWithinAt (fun x : ℝ => x - c / x) _ (Set.Ioi 0) u at h1
    convert h1 using 1
    ring
  have hGauss : ∫ u in Set.Ioi (0 : ℝ), (1 + c / u ^ 2) * Real.exp (-(u - c / u) ^ 2) =
      Real.sqrt Real.pi := by
    have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hsub_deriv hsub_inj
      (fun w : ℝ => Real.exp (-w ^ 2))
    rw [hsub_img, Measure.restrict_univ] at h
    have hg : ∫ w : ℝ, Real.exp (-w ^ 2) = Real.sqrt Real.pi := by
      simpa using integral_gaussian (1 : ℝ)
    rw [hg] at h
    rw [h]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu' : 0 < u := hu
    rw [abs_of_pos (by positivity), smul_eq_mul]
  -- Step C: Combine `2 J = exp (-2 c) * √π`
  have h2J : 2 * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ 2 - c ^ 2 / u ^ 2) =
      Real.exp (-2 * c) * Real.sqrt Real.pi := by
    calc 2 * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ 2 - c ^ 2 / u ^ 2)
        = (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ 2 - c ^ 2 / u ^ 2)) +
            ∫ u in Set.Ioi (0 : ℝ), (c / u ^ 2) * Real.exp (-u ^ 2 - c ^ 2 / u ^ 2) := by
          rw [hI2_eq]; ring
      _ = ∫ u in Set.Ioi (0 : ℝ),
            (Real.exp (-u ^ 2 - c ^ 2 / u ^ 2) +
              (c / u ^ 2) * Real.exp (-u ^ 2 - c ^ 2 / u ^ 2)) :=
          (integral_add hI1_int hI2_int).symm
      _ = ∫ u in Set.Ioi (0 : ℝ),
            Real.exp (-2 * c) * ((1 + c / u ^ 2) * Real.exp (-(u - c / u) ^ 2)) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
          have hexp : Real.exp (-u ^ 2 - c ^ 2 / u ^ 2) =
              Real.exp (-2 * c) * Real.exp (-(u - c / u) ^ 2) := by
            rw [← Real.exp_add]
            congr 1
            field_simp [hu.out.ne']
            ring
          rw [hexp]; ring
      _ = Real.exp (-2 * c) *
            ∫ u in Set.Ioi (0 : ℝ), (1 + c / u ^ 2) * Real.exp (-(u - c / u) ^ 2) :=
          integral_const_mul _ _
      _ = Real.exp (-2 * c) * Real.sqrt Real.pi := by rw [hGauss]
  linarith

/-- Real 3D Yukawa (screened Coulomb / modified Helmholtz) Green's function
`G_α(z) = exp(-α ‖z‖) / (4 π ‖z‖)` for real `α > 0`. -/
def yukawaGreen3D (α : ℝ) (z : R3) : ℂ :=
  ((Real.exp (-α * ‖z‖) / (4 * Real.pi * ‖z‖) : ℝ) : ℂ)

/-- **Exact Gaussian Subordination Formula for the 3D Yukawa Kernel (`α > 0`, `z ≠ 0`):**
`exp(-α ‖z‖) / (4 π ‖z‖) = (4 π^{3/2})⁻¹ ∫_0^∞ t^{-1/2} exp(-t ‖z‖² - α² / (4 t)) dt`. -/
theorem yukawaGreen3D_eq_gaussian_integral {α : ℝ} (hα : 0 < α) {z : R3} (hz : z ≠ 0) :
    Real.exp (-α * ‖z‖) / (4 * Real.pi * ‖z‖) =
      (4 * Real.pi ^ (3 / 2 : ℝ))⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-t * ‖z‖ ^ 2 - α ^ 2 / (4 * t)) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hf_img : (fun u : ℝ => u ^ 2 / ‖z‖ ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; positivity
    · intro ht
      refine ⟨‖z‖ * Real.sqrt t, by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt ht.le]
      field_simp [hr.ne']
  have hf_inj : Set.InjOn (fun u : ℝ => u ^ 2 / ‖z‖ ^ 2) (Set.Ioi (0 : ℝ)) := by
    intro u₁ hu₁ u₂ hu₂ h
    have h1 : u₁ ^ 2 = u₂ ^ 2 := by
      have := (div_eq_div_iff (sq_pos_of_pos hr).ne' (sq_pos_of_pos hr).ne').mp h
      exact mul_right_cancel₀ (sq_pos_of_pos hr).ne' this
    nlinarith [hu₁.out, hu₂.out]
  have hf_deriv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ => x ^ 2 / ‖z‖ ^ 2) (2 * u / ‖z‖ ^ 2) (Set.Ioi 0) u :=
    fun u _ => by
      have h1 := ((hasDerivAt_pow 2 u).div_const (‖z‖ ^ 2)).hasDerivWithinAt (s := Set.Ioi 0)
      simpa [pow_one] using h1
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf_deriv hf_inj
    (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * Real.exp (-t * ‖z‖ ^ 2 - α ^ 2 / (4 * t)))
  rw [hf_img] at hsub
  have hint_eq :
      ∫ t in Set.Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-t * ‖z‖ ^ 2 - α ^ 2 / (4 * t)) =
        (2 / ‖z‖) * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ 2 - (α * ‖z‖ / 2) ^ 2 / u ^ 2) := by
    rw [hsub, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu' : 0 < u := hu
    rw [abs_of_pos (by positivity), smul_eq_mul]
    have hrpow : (u ^ 2 / ‖z‖ ^ 2) ^ (-(1 / 2 : ℝ)) = ‖z‖ / u := by
      have hdiv : u ^ 2 / ‖z‖ ^ 2 = (u / ‖z‖) ^ 2 := by ring
      rw [hdiv, Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow,
        Real.sqrt_sq (div_pos hu' hr).le, inv_div]
    rw [hrpow]
    have hcoeff : 2 * u / ‖z‖ ^ 2 * (‖z‖ / u) = 2 / ‖z‖ := by field_simp [hu'.ne', hr.ne']
    have hexp : -(u ^ 2 / ‖z‖ ^ 2) * ‖z‖ ^ 2 - α ^ 2 / (4 * (u ^ 2 / ‖z‖ ^ 2)) =
        -u ^ 2 - (α * ‖z‖ / 2) ^ 2 / u ^ 2 := by
      field_simp [hu'.ne', hr.ne']; ring
    rw [← mul_assoc, hcoeff, hexp]
  rw [hint_eq, integral_Ioi_exp_neg_sq_sub_div_sq (by positivity : 0 < α * ‖z‖ / 2)]
  have hpi32 : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
    have h32 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [h32, Real.rpow_add Real.pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2c : -2 * (α * ‖z‖ / 2) = -α * ‖z‖ := by ring
  rw [hpi32, h2c]
  field_simp [hr.ne', Real.pi_pos.ne', hsqrt_ne]

private theorem integral_Ioi_inv_sq_mul_exp {M : ℝ} (hM : 0 < M) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (-2 : ℝ) * Real.exp (-M / t) = M⁻¹ := by
  have h1 := integral_comp_rpow_Ioi (fun s : ℝ => Real.exp (-M * s)) (p := -1) (by norm_num)
  have h2 : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-M * s) = M⁻¹ := by
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hM) 0]
    simp [div_eq_mul_inv]
  rw [h2] at h1
  rw [← h1]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have hpow1 : t ^ (-1 - 1 : ℝ) = t ^ (-2 : ℝ) := by norm_num
  have hpow2 : t ^ (-1 : ℝ) = t⁻¹ := by rw [Real.rpow_neg_one]
  rw [abs_neg, abs_one, one_mul, hpow1, smul_eq_mul, hpow2, div_eq_mul_inv]

private theorem integrableOn_Ioi_inv_sq_mul_exp {M : ℝ} (hM : 0 < M) :
    IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ) * Real.exp (-M / t)) (Set.Ioi 0) := by
  have hf_img : (fun t : ℝ => t⁻¹) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext s; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨t, ht, h⟩ => h ▸ inv_pos.mpr ht, fun hs => ⟨s⁻¹, inv_pos.mpr hs, inv_inv s⟩⟩
  have hf_inj : Set.InjOn (fun t : ℝ => t⁻¹) (Set.Ioi (0 : ℝ)) :=
    fun _ _ _ _ h => inv_injective h
  have hf_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ => x⁻¹) (-(t ^ 2)⁻¹) (Set.Ioi 0) t := fun t ht =>
    (hasDerivAt_inv ht.out.ne').hasDerivWithinAt
  have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    hf_deriv hf_inj (fun s : ℝ => Real.exp (-M * s))
  rw [hf_img] at hiff
  have h0 := hiff.mp (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hM) 0)
  refine h0.congr_fun (fun t ht => ?_) measurableSet_Ioi
  dsimp only
  rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos ht)), smul_eq_mul,
    show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht.out.le, Real.rpow_natCast,
    div_eq_mul_inv]

/-- **Exact 3D Fourier Transform and `L¹`-Integrability of the Yukawa Green's Function (`α > 0`):**
`yukawaGreen3D α ∈ L¹(ℝ³)` and `𝓕 (yukawaGreen3D α) ξ = (4 π² ‖ξ‖² + α²)⁻¹` for all `ξ ∈ ℝ³`. -/
theorem fourier_yukawaGreen3D {α : ℝ} (hα : 0 < α) (ξ : R3) :
    Integrable (yukawaGreen3D α) (volume : Measure R3) ∧
      𝓕 (yukawaGreen3D α) ξ = (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + α ^ 2 : ℝ) : ℂ))⁻¹ := by
  set μt : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
  let K : ℝ × R3 → ℂ := fun p =>
    Complex.exp (Complex.I * ((-2 * Real.pi * ⟪p.2, ξ⟫ : ℝ) : ℂ)) *
      ((((4 * Real.pi ^ (3 / 2 : ℝ))⁻¹ * p.1 ^ (-(1 / 2 : ℝ)) *
        Real.exp (-p.1 * ‖p.2‖ ^ 2 - α ^ 2 / (4 * p.1)) : ℝ) : ℂ))
  have hK_norm : ∀ t : ℝ, 0 < t → ∀ z : R3,
      ‖K (t, z)‖ = (4 * Real.pi ^ (3 / 2 : ℝ))⁻¹ * t ^ (-(1 / 2 : ℝ)) *
        Real.exp (-t * ‖z‖ ^ 2 - α ^ 2 / (4 * t)) := fun t ht z => by
    dsimp only [K]
    rw [norm_mul]
    have harg : Complex.I * ((-2 * Real.pi * ⟪z, ξ⟫ : ℝ) : ℂ) =
        ((-2 * Real.pi * ⟪z, ξ⟫ : ℝ) : ℂ) * Complex.I := mul_comm _ _
    rw [harg, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  have hK_meas : AEStronglyMeasurable K (μt.prod (volume : Measure R3)) := by
    have hcont : ContinuousOn K (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
      have hc1 : ContinuousOn
          (fun p : ℝ × R3 => Complex.exp (Complex.I * ((-2 * Real.pi * ⟪p.2, ξ⟫ : ℝ) : ℂ)))
          (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_snd.inner continuous_const))))).continuousOn
      have hc2 : ContinuousOn (fun p : ℝ × R3 => p.1 ^ (-(1 / 2 : ℝ)))
          (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
        ContinuousOn.rpow_const continuous_fst.continuousOn fun p hp =>
          Or.inl (show (0 : ℝ) < p.1 from hp.1).ne'
      have hc3 : ContinuousOn (fun p : ℝ × R3 =>
          Real.exp (-p.1 * ‖p.2‖ ^ 2 - α ^ 2 / (4 * p.1))) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
        refine ContinuousOn.rexp ?_
        have ha : ContinuousOn (fun p : ℝ × R3 => -p.1 * ‖p.2‖ ^ 2)
            (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
          (continuous_fst.neg.mul ((continuous_norm.comp continuous_snd).pow 2)).continuousOn
        have hb : ContinuousOn (fun p : ℝ × R3 => α ^ 2 / (4 * p.1))
            (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
          continuousOn_const.div (continuous_const.mul continuous_fst).continuousOn fun p hp => by
            have hp1 : 0 < p.1 := hp.1
            positivity
        exact ha.sub hb
      exact hc1.mul (Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_const.mul hc2).mul hc3))
    have hprod_res : μt.prod (volume : Measure R3) =
        ((volume : Measure ℝ).prod (volume : Measure R3)).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
      by rw [Measure.restrict_prod_eq_prod_univ]
    rw [hprod_res]
    exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
  have hinner_norm : ∀ t : ℝ, 0 < t →
      Integrable (fun z : R3 => K (t, z)) volume ∧
        ∫ z : R3, ‖K (t, z)‖ = (1 / 4 : ℝ) * t ^ (-2 : ℝ) * Real.exp (-(α ^ 2 / 4) / t) := by
    intro t ht
    have hgz_int : Integrable (fun z : R3 => Real.exp (-t * ‖z‖ ^ 2)) (volume : Measure R3) := by
      have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := R3) (b := (t : ℂ))
        (by simpa using ht) 0 (0 : R3)
      have hre : (fun z : R3 =>
            (Complex.exp (-(t : ℂ) * (‖z‖ : ℂ) ^ 2 + 0 * (⟪(0 : R3), z⟫ : ℂ))).re) =
          fun z : R3 => Real.exp (-t * ‖z‖ ^ 2) := by
        ext z
        simp only [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
          ← Complex.ofReal_mul, Complex.exp_ofReal_re]
      rw [← hre]
      exact hc.re
    have hnorm_eq : (fun z : R3 => ‖K (t, z)‖) =
        fun z : R3 => ((4 * Real.pi ^ (3 / 2 : ℝ))⁻¹ * t ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(α ^ 2 / (4 * t)))) * Real.exp (-t * ‖z‖ ^ 2) := by
      ext z
      rw [hK_norm t ht z, sub_eq_add_neg, Real.exp_add]
      ring
    have hint_norm : Integrable (fun z : R3 => ‖K (t, z)‖) volume := by
      rw [hnorm_eq]; exact hgz_int.const_mul _
    have hK_t_meas : AEStronglyMeasurable (fun z : R3 => K (t, z)) volume := by
      refine (Continuous.aestronglyMeasurable ?_)
      dsimp only [K]
      refine (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.inner continuous_const))))).mul ?_
      exact Complex.continuous_ofReal.comp (continuous_const.mul
        (Real.continuous_exp.comp ((continuous_const.mul (continuous_norm.pow 2)).sub
          continuous_const)))
    refine ⟨(integrable_norm_iff hK_t_meas).mp hint_norm, ?_⟩
    rw [hnorm_eq, integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm ht]
    have hdim : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
    rw [hdim]
    have hrpow : (Real.pi / t) ^ ((3 : ℕ) / 2 : ℝ) =
        Real.pi ^ (3 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) := by
      rw [Real.div_rpow Real.pi_pos.le ht.le, div_eq_mul_inv, ← Real.rpow_neg ht.le]
      norm_num
    rw [hrpow]
    have hpi32_ne : Real.pi ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have ht_pow : t ^ (-(1 / 2 : ℝ)) * t ^ (-(3 / 2 : ℝ)) = t ^ (-2 : ℝ) := by
      rw [← Real.rpow_add ht]; norm_num
    have harg : -(α ^ 2 / (4 * t)) = -(α ^ 2 / 4) / t := by ring
    rw [harg]
    calc (4 * Real.pi ^ (3 / 2 : ℝ))⁻¹ * t ^ (-(1 / 2 : ℝ)) * Real.exp (-(α ^ 2 / 4) / t) *
            (Real.pi ^ (3 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)))
        = (1 / 4 : ℝ) * (Real.pi ^ (3 / 2 : ℝ) / Real.pi ^ (3 / 2 : ℝ)) *
            (t ^ (-(1 / 2 : ℝ)) * t ^ (-(3 / 2 : ℝ))) * Real.exp (-(α ^ 2 / 4) / t) := by ring
      _ = (1 / 4 : ℝ) * t ^ (-2 : ℝ) * Real.exp (-(α ^ 2 / 4) / t) := by
          rw [div_self hpi32_ne, mul_one, ht_pow]
  have hK_prod_int : Integrable K (μt.prod (volume : Measure R3)) := by
    rw [integrable_prod_iff hK_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (hinner_norm t ht).1
    · have hbase := (integrableOn_Ioi_inv_sq_mul_exp (by positivity : 0 < α ^ 2 / 4)).const_mul
        (1 / 4 : ℝ)
      refine hbase.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [(hinner_norm t ht).2]; ring
  -- Part 1: `yukawaGreen3D α` is integrable on `R3`
  have hyuk_int : Integrable (yukawaGreen3D α) (volume : Measure R3) := by
    have hswap_int : Integrable (fun z : R3 => ∫ t, ‖K (t, z)‖ ∂μt) (volume : Measure R3) :=
      hK_prod_int.norm.integral_prod_right
    have hae_ne : ∀ᵐ z : R3 ∂volume, z ≠ 0 := by
      rw [ae_iff]; simp
    have hyuk_meas : AEStronglyMeasurable (yukawaGreen3D α) (volume : Measure R3) := by
      have hcont : ContinuousOn (yukawaGreen3D α) {z : R3 | z ≠ 0} := fun z hz => by
        unfold yukawaGreen3D
        have h1 : ContinuousAt (fun x : R3 => Real.exp (-α * ‖x‖)) z :=
          Real.continuous_exp.continuousAt.comp
            (continuousAt_const.mul continuous_norm.continuousAt)
        have h2 : ContinuousAt (fun x : R3 => 4 * Real.pi * ‖x‖) z :=
          continuousAt_const.mul continuous_norm.continuousAt
        exact (Complex.continuous_ofReal.continuousAt.comp
          (h1.div h2 (by positivity [norm_pos_iff.mpr hz]))).continuousWithinAt
      have hres : (volume : Measure R3).restrict {z : R3 | z ≠ 0} = volume :=
        Measure.restrict_eq_self_of_ae_mem hae_ne
      rw [← hres]
      exact hcont.aestronglyMeasurable isOpen_ne.measurableSet
    refine hswap_int.mono' hyuk_meas ?_
    filter_upwards [hae_ne] with z hz
    have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hyn : ‖yukawaGreen3D α z‖ = Real.exp (-α * ‖z‖) / (4 * Real.pi * ‖z‖) := by
      unfold yukawaGreen3D
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hyn, yukawaGreen3D_eq_gaussian_integral hα hz, ← integral_const_mul]
    refine le_of_eq (setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_)
    rw [hK_norm t ht z]; ring
  refine ⟨hyuk_int, ?_⟩
  -- Part 2: Fubini evaluates `𝓕 (yukawaGreen3D α) ξ = (4 π² ‖ξ‖² + α²)⁻¹`
  have hF_eq : 𝓕 (yukawaGreen3D α) ξ = ∫ z : R3, ∫ t, K (t, z) ∂μt := by
    rw [Real.fourier_eq']
    have hae_ne : ∀ᵐ z : R3 ∂volume, z ≠ 0 := by
      rw [ae_iff]; simp
    refine integral_congr_ae ?_
    filter_upwards [hae_ne] with z hz
    rw [smul_eq_mul, yukawaGreen3D, yukawaGreen3D_eq_gaussian_integral hα hz]
    have hpull : Complex.exp (((-2 * Real.pi * ⟪z, ξ⟫ : ℝ) : ℂ) * Complex.I) *
        (((4 * Real.pi ^ (3 / 2 : ℝ))⁻¹ *
          ∫ t in Set.Ioi (0 : ℝ),
            t ^ (-(1 / 2 : ℝ)) * Real.exp (-t * ‖z‖ ^ 2 - α ^ 2 / (4 * t)) : ℝ) : ℂ) =
        ∫ t, K (t, z) ∂μt := by
      have hmul_cast :
          (((4 * Real.pi ^ (3 / 2 : ℝ))⁻¹ *
            ∫ t in Set.Ioi (0 : ℝ),
              t ^ (-(1 / 2 : ℝ)) * Real.exp (-t * ‖z‖ ^ 2 - α ^ 2 / (4 * t)) : ℝ) : ℂ) =
          (((4 * Real.pi ^ (3 / 2 : ℝ))⁻¹ : ℝ) : ℂ) *
            ∫ t in Set.Ioi (0 : ℝ),
              ((t ^ (-(1 / 2 : ℝ)) * Real.exp (-t * ‖z‖ ^ 2 - α ^ 2 / (4 * t)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul]
        congr 1
        exact (integral_ofReal (𝕜 := ℂ)).symm
      rw [hmul_cast, ← mul_assoc, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      dsimp only [K]
      rw [mul_comm Complex.I]
      push_cast
      ring
    exact hpull
  rw [hF_eq, ← integral_integral_swap hK_prod_int]
  have hinner_val : ∀ t ∈ Set.Ioi (0 : ℝ),
      ∫ z : R3, K (t, z) =
        (((1 / 4 : ℝ) * t ^ (-2 : ℝ) *
          Real.exp (-((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + α ^ 2) / 4) / t) : ℝ) : ℂ) := by
    intro t ht
    have hfactor : (fun z : R3 => K (t, z)) =
        fun z : R3 =>
          (((4 * Real.pi ^ (3 / 2 : ℝ))⁻¹ * t ^ (-(1 / 2 : ℝ)) *
            Real.exp (-(α ^ 2 / (4 * t))) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((-2 * Real.pi * ⟪z, ξ⟫ : ℝ) : ℂ)) *
            Complex.exp (-(t : ℂ) * (‖z‖ : ℂ) ^ 2)) := by
      ext z
      dsimp only [K]
      rw [sub_eq_add_neg, Real.exp_add]
      push_cast
      ring
    rw [hfactor, integral_const_mul]
    have hgf := fourier_gaussian_innerProductSpace (V := R3) (b := (t : ℂ)) (by simpa using ht) ξ
    rw [Real.fourier_eq'] at hgf
    have hmatch : (∫ z : R3,
        Complex.exp (Complex.I * ((-2 * Real.pi * ⟪z, ξ⟫ : ℝ) : ℂ)) *
          Complex.exp (-(t : ℂ) * (‖z‖ : ℂ) ^ 2)) =
        (Real.pi / (t : ℂ)) ^ (Module.finrank ℝ R3 / 2 : ℂ) *
          Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (t : ℂ)) := by
      rw [← hgf]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [smul_eq_mul, mul_comm Complex.I]
    rw [hmatch]
    have hdim : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
    rw [hdim]
    have hcpow : ((Real.pi : ℂ) / (t : ℂ)) ^ ((3 : ℕ) / 2 : ℂ) =
        ((Real.pi ^ (3 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div,
        show ((3 : ℕ) / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (div_pos Real.pi_pos ht.out).le,
        Real.div_rpow Real.pi_pos.le ht.out.le, div_eq_mul_inv, ← Real.rpow_neg ht.out.le]
    rw [hcpow]
    have hcexp : Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (t : ℂ)) =
        ((Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2 / t) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; push_cast; ring_nf
    rw [hcexp, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have hpi32_ne : Real.pi ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have ht_pow : t ^ (-(1 / 2 : ℝ)) * t ^ (-(3 / 2 : ℝ)) = t ^ (-2 : ℝ) := by
      rw [← Real.rpow_add ht.out]; norm_num
    have hexp_mul : Real.exp (-(α ^ 2 / (4 * t))) * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2 / t) =
        Real.exp (-((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + α ^ 2) / 4) / t) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [ht.out.ne']
      ring
    calc (4 * Real.pi ^ (3 / 2 : ℝ))⁻¹ * t ^ (-(1 / 2 : ℝ)) * Real.exp (-(α ^ 2 / (4 * t))) *
            (Real.pi ^ (3 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2 / t))
        = (1 / 4 : ℝ) * (Real.pi ^ (3 / 2 : ℝ) / Real.pi ^ (3 / 2 : ℝ)) *
            (t ^ (-(1 / 2 : ℝ)) * t ^ (-(3 / 2 : ℝ))) *
            (Real.exp (-(α ^ 2 / (4 * t))) * Real.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2 / t)) := by ring
      _ = (1 / 4 : ℝ) * t ^ (-2 : ℝ) *
            Real.exp (-((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + α ^ 2) / 4) / t) := by
          rw [div_self hpi32_ne, mul_one, ht_pow, hexp_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner_val]
  rw [show (∫ t in Set.Ioi (0 : ℝ),
        (((1 / 4 : ℝ) * t ^ (-2 : ℝ) *
          Real.exp (-((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + α ^ 2) / 4) / t) : ℝ) : ℂ)) =
      ((∫ t in Set.Ioi (0 : ℝ), (1 / 4 : ℝ) * t ^ (-2 : ℝ) *
        Real.exp (-((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + α ^ 2) / 4) / t) : ℝ) : ℂ) from integral_ofReal]
  have hM : 0 < (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + α ^ 2) / 4 := by positivity
  have hpull_real :
      (∫ t in Set.Ioi (0 : ℝ), (1 / 4 : ℝ) * t ^ (-2 : ℝ) *
        Real.exp (-((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + α ^ 2) / 4) / t)) =
      (1 / 4 : ℝ) * ∫ t in Set.Ioi (0 : ℝ), t ^ (-2 : ℝ) *
        Real.exp (-((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + α ^ 2) / 4) / t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
  rw [hpull_real, integral_Ioi_inv_sq_mul_exp hM]
  have hden_pos : 0 < 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + α ^ 2 := by positivity
  rw [← Complex.ofReal_inv]
  congr 1
  field_simp [hden_pos.ne']

end YukawaFourierTransform

/-! ### Section 3: Distributional fundamental solution `(Δ + k²) G_k = -δ_0` & whole-space PDE -/

section DistributionalHelmholtzPDE

/-- Complex-parameter damped 3D Helmholtz Green's function
`G_α(z) = exp(-α ‖z‖) / (4 π ‖z‖)` for `α ∈ ℂ`. -/
def dampedGreen3D (α : ℂ) (z : R3) : ℂ :=
  Complex.exp (-α * (‖z‖ : ℂ)) / ((4 * Real.pi * ‖z‖ : ℝ) : ℂ)

/-- Distributional pairing `F_φ(α) = ∫_{ℝ³} G_α(z) (Δ φ(z) - α² φ(z)) dz` of the damped Green's
function against a Schwartz test function `φ ∈ 𝓢(ℝ³, ℂ)`. -/
def dampedGreenPairing (φ : 𝓢(R3, ℂ)) (α : ℂ) : ℂ :=
  ∫ z : R3, dampedGreen3D α z * (Δ φ z - α ^ 2 * φ z)

/-- Local `L¹`-integrability of the 3D Coulomb kernel `(4 π ‖z‖)⁻¹` on the unit ball `B(0, 1)`. -/
private theorem integrableOn_inv_norm_ball_R3 :
    IntegrableOn (fun z : R3 => (4 * Real.pi * ‖z‖)⁻¹) (Metric.ball (0 : R3) 1) volume := by
  have hL2 : ∫⁻ z in Metric.ball (0 : R3) 1, ‖(4 * Real.pi * ‖z‖)⁻¹‖ₑ ^ (2 : ℝ) < ∞ := by
    have hsq : ∀ z : R3, ‖(4 * Real.pi * ‖z‖)⁻¹‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal ((4 * Real.pi) ^ 2)⁻¹ * ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) := fun z => by
      rw [ENNReal.rpow_two, ← ofReal_norm, Real.norm_of_nonneg (by positivity),
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_inv, mul_pow, inv_pow, inv_pow]
    simp_rw [hsq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_inv_norm_sq_ball_R3 zero_lt_one]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hm : AEStronglyMeasurable (fun z : R3 => (4 * Real.pi * ‖z‖)⁻¹)
      ((volume : Measure R3).restrict (Metric.ball (0 : R3) 1)) :=
    (continuous_const.mul continuous_norm).measurable.inv.aestronglyMeasurable
  have hmem2 : MemLp (fun z : R3 => (4 * Real.pi * ‖z‖)⁻¹) 2
      ((volume : Measure R3).restrict (Metric.ball (0 : R3) 1)) := by
    rw [memLp_iff, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hm,
      eLpNorm'_eq_lintegral_eNorm]
    simp only [ENNReal.toReal_ofNat, one_div]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hL2.ne
  have hfin : IsFiniteMeasure ((volume : Measure R3).restrict (Metric.ball (0 : R3) 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, volume_ball_R3 0 zero_le_one]
    exact ENNReal.ofReal_lt_top
  exact hmem2.integrable one_le_two

/-- Every Schwartz function `φ ∈ 𝓢(ℝ³, ℂ)` multiplied by `(4 π ‖z‖)⁻¹` is integrable on `ℝ³`. -/
theorem integrable_inv_norm_mul_schwartz (φ : 𝓢(R3, ℂ)) :
    Integrable (fun z : R3 => (4 * Real.pi * ‖z‖)⁻¹ * ‖φ z‖) (volume : Measure R3) := by
  have hmeas : AEStronglyMeasurable (fun z : R3 => (4 * Real.pi * ‖z‖)⁻¹ * ‖φ z‖) volume :=
    ((continuous_const.mul continuous_norm).measurable.inv.aestronglyMeasurable).mul
      φ.continuous.norm.aestronglyMeasurable
  have hin : IntegrableOn (fun z : R3 => (4 * Real.pi * ‖z‖)⁻¹ * ‖φ z‖)
      (Metric.ball (0 : R3) 1) volume := by
    let C : ℝ := SchwartzMap.seminorm ℝ 0 0 φ
    refine (integrableOn_inv_norm_ball_R3.const_mul C).mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z _
    rw [Real.norm_of_nonneg (by positivity), mul_comm C]
    exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ φ z) (by positivity)
  have hout : IntegrableOn (fun z : R3 => (4 * Real.pi * ‖z‖)⁻¹ * ‖φ z‖)
      (Metric.ball (0 : R3) 1)ᶜ volume := by
    refine ((φ.integrable (μ := (volume : Measure R3))).norm.const_mul
      (4 * Real.pi)⁻¹).integrableOn.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hz
    rw [Real.norm_of_nonneg (by positivity)]
    have hinv : (4 * Real.pi * ‖z‖)⁻¹ ≤ (4 * Real.pi)⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos])
    exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : R3) 1)]
  exact hin.union hout

/-- Exact Fourier multiplier formula for `Δ φ` on Schwartz space `𝓢(ℝ³, ℂ)`:
`𝓕 (Δ φ) ξ = -(4 π² ‖ξ‖²) * 𝓕 φ ξ`. -/
theorem fourier_schwartz_laplacian (φ : 𝓢(R3, ℂ)) (ξ : R3) :
    𝓕 (Δ φ) ξ = -(((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)) * 𝓕 φ ξ := by
  have h := congrArg (fun f : 𝓢(R3, ℂ) => 𝓕 f ξ) (SchwartzMap.laplacian_eq_fourierMultiplierCLM φ)
  rw [FourierTransform.fourier_smul, SchwartzMap.fourierMultiplierCLM_apply,
    FourierTransform.fourier_fourierInv_eq] at h
  rw [h, smul_apply, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- For every real `α > 0` and every `φ ∈ 𝓢(ℝ³, ℂ)`, `dampedGreenPairing φ (α : ℂ) = -φ 0`. -/
theorem dampedGreenPairing_ofReal_pos (φ : 𝓢(R3, ℂ)) {α : ℝ} (hα : 0 < α) :
    dampedGreenPairing φ (α : ℂ) = -φ 0 := by
  let ψ : 𝓢(R3, ℂ) := Δ φ - ((α : ℂ) ^ 2) • φ
  have hψ_apply : ∀ z : R3, ψ z = Δ φ z - (α : ℂ) ^ 2 * φ z := fun z => by
    simp [ψ, smul_eq_mul]
  have hψ_fourier : ∀ ξ : R3,
      𝓕 ψ ξ = -(((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + α ^ 2 : ℝ) : ℂ)) * 𝓕 φ ξ := fun ξ => by
    have hlin : 𝓕 ψ = 𝓕 (Δ φ) - ((α : ℂ) ^ 2) • 𝓕 φ := by
      dsimp only [ψ]
      rw [sub_eq_add_neg, FourierTransform.fourier_add,
        show -(((α : ℂ) ^ 2) • φ) = (-((α : ℂ) ^ 2)) • φ by rw [neg_smul],
        FourierTransform.fourier_smul, neg_smul, ← sub_eq_add_neg]
    rw [hlin, sub_apply, smul_apply, smul_eq_mul, fourier_schwartz_laplacian φ ξ]
    push_cast
    ring
  have hG_eq : dampedGreen3D (α : ℂ) = yukawaGreen3D α := by
    ext z
    unfold dampedGreen3D yukawaGreen3D
    rw [Complex.ofReal_div, Complex.ofReal_exp]
    push_cast
    ring_nf
  have hG_int : Integrable (yukawaGreen3D α) (volume : Measure R3) :=
    (fourier_yukawaGreen3D hα 0).1
  have hneg_int : Integrable (fun ξ : R3 => 𝓕 ψ (-ξ)) (volume : Measure R3) :=
    (𝓕 ψ).integrable.comp_neg
  have hψ_inv : ∀ z : R3, ψ z = 𝓕 (fun ξ : R3 => 𝓕 ψ (-ξ)) z := fun z => by
    have h1_eq : 𝓕⁻ (𝓕 ψ) = ψ := FourierTransform.fourierInv_fourier_eq ψ
    have h1 := congrArg (fun f : 𝓢(R3, ℂ) => f z) h1_eq
    rw [← h1, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_comp_neg]
  have hflip : (innerₗ R3).flip = innerₗ R3 := by ext x y; exact real_inner_comm x y
  have hswap := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (μ := (volume : Measure R3)) (ν := (volume : Measure R3)) (L := innerₗ R3)
    (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar
    (continuous_inner (𝕜 := ℝ)) hG_int hneg_int
  rw [hflip] at hswap
  have hvf : ∀ (f : R3 → ℂ) (w : R3),
      VectorFourier.fourierIntegral 𝐞 volume (innerₗ R3) f w = 𝓕 f w := fun _ _ => rfl
  have hswap' : ∫ z : R3, yukawaGreen3D α z * 𝓕 (fun ξ : R3 => 𝓕 ψ (-ξ)) z =
      ∫ ξ : R3, 𝓕 (yukawaGreen3D α) ξ * 𝓕 ψ (-ξ) := by
    simpa only [ContinuousLinearMap.mul_apply', hvf] using hswap.symm
  calc dampedGreenPairing φ (α : ℂ)
      = ∫ z : R3, yukawaGreen3D α z * ψ z := by
        unfold dampedGreenPairing
        rw [hG_eq]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only; rw [hψ_apply]
    _ = ∫ z : R3, yukawaGreen3D α z * 𝓕 (fun ξ : R3 => 𝓕 ψ (-ξ)) z := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only; rw [hψ_inv]
    _ = ∫ ξ : R3, 𝓕 (yukawaGreen3D α) ξ * 𝓕 ψ (-ξ) := hswap'
    _ = ∫ ξ : R3, -(𝓕 φ (-ξ)) := by
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        dsimp only
        rw [(fourier_yukawaGreen3D hα ξ).2, hψ_fourier (-ξ), norm_neg]
        have hden : ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + α ^ 2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (by positivity)
        field_simp [hden]
    _ = -(∫ ξ : R3, 𝓕 φ (-ξ)) := integral_neg _
    _ = -(∫ ξ : R3, 𝓕 φ ξ) := by rw [integral_neg_eq_self (fun ξ : R3 => 𝓕 φ ξ)]
    _ = -φ 0 := by
        have h0_eq : 𝓕⁻ (𝓕 φ) = φ := FourierTransform.fourierInv_fourier_eq φ
        have h0 := congrArg (fun f : 𝓢(R3, ℂ) => f 0) h0_eq
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at h0
        simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
          one_smul] at h0
        rw [h0]

/-- Holomorphy of `dampedGreenPairing φ` on the open right half-plane `{α : ℂ | 0 < α.re}`. -/
theorem differentiableOn_dampedGreenPairing (φ : 𝓢(R3, ℂ)) :
    DifferentiableOn ℂ (dampedGreenPairing φ) {α : ℂ | 0 < α.re} := by
  intro α₀ hα₀
  have hα₀_pos : 0 < α₀.re := hα₀
  set ε : ℝ := α₀.re / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  set M : ℝ := ‖α₀‖ + ε
  have hM : 0 ≤ M := by positivity
  have hball_re : ∀ α ∈ Metric.ball α₀ ε, 0 < α.re := fun α hα => by
    have hlt : ‖α - α₀‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hα
    have habs : |α.re - α₀.re| < ε := lt_of_le_of_lt (Complex.abs_re_le_norm (α - α₀)) hlt
    dsimp only [ε] at habs
    linarith [(abs_lt.mp habs).1]
  have hball_norm : ∀ α ∈ Metric.ball α₀ ε, ‖α‖ ≤ M := fun α hα => by
    have hlt : ‖α - α₀‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hα
    calc ‖α‖ = ‖α₀ + (α - α₀)‖ := by congr 1; abel
      _ ≤ ‖α₀‖ + ‖α - α₀‖ := norm_add_le _ _
      _ ≤ ‖α₀‖ + ε := by linarith
  let F : ℂ → R3 → ℂ := fun α z => dampedGreen3D α z * (Δ φ z - α ^ 2 * φ z)
  let F' : ℂ → R3 → ℂ := fun α z =>
    dampedGreen3D α z * (-(‖z‖ : ℂ) * (Δ φ z - α ^ 2 * φ z) - 2 * α * φ z)
  have hF_meas : ∀ᶠ α in 𝓝 α₀, AEStronglyMeasurable (F α) volume :=
    Eventually.of_forall fun α => by
      have hG : Measurable (dampedGreen3D α) := by
        unfold dampedGreen3D
        exact (Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
            continuous_norm.measurable))).div
          (Complex.continuous_ofReal.measurable.comp
            (measurable_const.mul continuous_norm.measurable))
      exact hG.aestronglyMeasurable.mul
        ((Δ φ).continuous.aestronglyMeasurable.sub
          (aestronglyMeasurable_const.mul φ.continuous.aestronglyMeasurable))
  have hF_int : Integrable (F α₀) volume := by
    have hdom := (integrable_inv_norm_mul_schwartz (Δ φ)).add
      ((integrable_inv_norm_mul_schwartz φ).const_mul (‖α₀‖ ^ 2))
    refine hdom.mono' (hF_meas.self_of_nhds) ?_
    filter_upwards with z
    dsimp only [F, dampedGreen3D]
    rw [norm_mul, norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have hexp_le : Real.exp ((-α₀ * (‖z‖ : ℂ)).re) ≤ 1 := by
      rw [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hα₀_pos, norm_nonneg z])
    have hG_le : Real.exp ((-α₀ * (‖z‖ : ℂ)).re) / (4 * Real.pi * ‖z‖) ≤ (4 * Real.pi * ‖z‖)⁻¹ := by
      rw [div_eq_mul_inv]
      calc Real.exp ((-α₀ * (‖z‖ : ℂ)).re) * (4 * Real.pi * ‖z‖)⁻¹
          ≤ 1 * (4 * Real.pi * ‖z‖)⁻¹ :=
            mul_le_mul_of_nonneg_right hexp_le (by positivity)
        _ = (4 * Real.pi * ‖z‖)⁻¹ := one_mul _
    have hsub_le : ‖Δ φ z - α₀ ^ 2 * φ z‖ ≤ ‖Δ φ z‖ + ‖α₀‖ ^ 2 * ‖φ z‖ := by
      calc ‖Δ φ z - α₀ ^ 2 * φ z‖ ≤ ‖Δ φ z‖ + ‖α₀ ^ 2 * φ z‖ := norm_sub_le _ _
        _ = ‖Δ φ z‖ + ‖α₀‖ ^ 2 * ‖φ z‖ := by rw [norm_mul, norm_pow]
    calc Real.exp ((-α₀ * (‖z‖ : ℂ)).re) / (4 * Real.pi * ‖z‖) * ‖Δ φ z - α₀ ^ 2 * φ z‖
        ≤ (4 * Real.pi * ‖z‖)⁻¹ * (‖Δ φ z‖ + ‖α₀‖ ^ 2 * ‖φ z‖) :=
          mul_le_mul hG_le hsub_le (norm_nonneg _) (by positivity)
      _ = (4 * Real.pi * ‖z‖)⁻¹ * ‖Δ φ z‖ + ‖α₀‖ ^ 2 * ((4 * Real.pi * ‖z‖)⁻¹ * ‖φ z‖) := by ring
  have hF'_meas : AEStronglyMeasurable (F' α₀) volume := by
    have hG : Measurable (dampedGreen3D α₀) := by
      unfold dampedGreen3D
      exact (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          continuous_norm.measurable))).div
        (Complex.continuous_ofReal.measurable.comp
          (measurable_const.mul continuous_norm.measurable))
    have hnormC : Measurable (fun z : R3 => -(‖z‖ : ℂ)) :=
      (Complex.continuous_ofReal.measurable.comp continuous_norm.measurable).neg
    exact hG.aestronglyMeasurable.mul
      ((hnormC.aestronglyMeasurable.mul
          ((Δ φ).continuous.aestronglyMeasurable.sub
            (aestronglyMeasurable_const.mul φ.continuous.aestronglyMeasurable))).sub
        (aestronglyMeasurable_const.mul φ.continuous.aestronglyMeasurable))
  let bound : R3 → ℝ := fun z =>
    (4 * Real.pi)⁻¹ * (‖Δ φ z‖ + M ^ 2 * ‖φ z‖) + (2 * M) * ((4 * Real.pi * ‖z‖)⁻¹ * ‖φ z‖)
  have hbound_int : Integrable bound volume :=
    ((((Δ φ).integrable (μ := (volume : Measure R3))).norm.add
      ((φ.integrable (μ := (volume : Measure R3))).norm.const_mul (M ^ 2))).const_mul
        (4 * Real.pi)⁻¹).add ((integrable_inv_norm_mul_schwartz φ).const_mul (2 * M))
  have hbound : ∀ᵐ z ∂volume, ∀ α ∈ Metric.ball α₀ ε, ‖F' α z‖ ≤ bound z := by
    have hae_ne : ∀ᵐ z : R3 ∂volume, z ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [hae_ne] with z hz α hα
    have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hα_re : 0 < α.re := hball_re α hα
    have hα_n : ‖α‖ ≤ M := hball_norm α hα
    have hexp_le : Real.exp ((-α * (‖z‖ : ℂ)).re) ≤ 1 := by
      rw [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hα_re, norm_nonneg z])
    have hG_le : ‖dampedGreen3D α z‖ ≤ (4 * Real.pi * ‖z‖)⁻¹ := by
      unfold dampedGreen3D
      rw [norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity), div_eq_mul_inv]
      calc Real.exp ((-α * (‖z‖ : ℂ)).re) * (4 * Real.pi * ‖z‖)⁻¹
          ≤ 1 * (4 * Real.pi * ‖z‖)⁻¹ := mul_le_mul_of_nonneg_right hexp_le (by positivity)
        _ = (4 * Real.pi * ‖z‖)⁻¹ := one_mul _
    dsimp only [F', bound]
    rw [norm_mul]
    have hfac : ‖-(‖z‖ : ℂ) * (Δ φ z - α ^ 2 * φ z) - 2 * α * φ z‖ ≤
        ‖z‖ * (‖Δ φ z‖ + M ^ 2 * ‖φ z‖) + (2 * M) * ‖φ z‖ := by
      calc ‖-(‖z‖ : ℂ) * (Δ φ z - α ^ 2 * φ z) - 2 * α * φ z‖
          ≤ ‖-(‖z‖ : ℂ) * (Δ φ z - α ^ 2 * φ z)‖ + ‖2 * α * φ z‖ := norm_sub_le _ _
        _ = ‖z‖ * ‖Δ φ z - α ^ 2 * φ z‖ + 2 * ‖α‖ * ‖φ z‖ := by
            rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
              norm_mul, norm_mul, Complex.norm_ofNat]
        _ ≤ ‖z‖ * (‖Δ φ z‖ + M ^ 2 * ‖φ z‖) + (2 * M) * ‖φ z‖ := by
            have hsub : ‖Δ φ z - α ^ 2 * φ z‖ ≤ ‖Δ φ z‖ + M ^ 2 * ‖φ z‖ := by
              calc ‖Δ φ z - α ^ 2 * φ z‖ ≤ ‖Δ φ z‖ + ‖α ^ 2 * φ z‖ := norm_sub_le _ _
                _ = ‖Δ φ z‖ + ‖α‖ ^ 2 * ‖φ z‖ := by rw [norm_mul, norm_pow]
                _ ≤ ‖Δ φ z‖ + M ^ 2 * ‖φ z‖ := by gcongr
            gcongr
    calc ‖dampedGreen3D α z‖ * ‖-(‖z‖ : ℂ) * (Δ φ z - α ^ 2 * φ z) - 2 * α * φ z‖
        ≤ (4 * Real.pi * ‖z‖)⁻¹ * (‖z‖ * (‖Δ φ z‖ + M ^ 2 * ‖φ z‖) + (2 * M) * ‖φ z‖) :=
          mul_le_mul hG_le hfac (norm_nonneg _) (by positivity)
      _ = (4 * Real.pi)⁻¹ * (‖Δ φ z‖ + M ^ 2 * ‖φ z‖) +
            (2 * M) * ((4 * Real.pi * ‖z‖)⁻¹ * ‖φ z‖) := by
          field_simp [hr.ne', Real.pi_pos.ne']
  have hdiff : ∀ᵐ z ∂volume, ∀ α ∈ Metric.ball α₀ ε, HasDerivAt (F · z) (F' α z) α := by
    filter_upwards with z α _
    have hd1 : HasDerivAt (fun w : ℂ => dampedGreen3D w z) (-(‖z‖ : ℂ) * dampedGreen3D α z) α := by
      unfold dampedGreen3D
      have hexp : HasDerivAt (fun w : ℂ => Complex.exp (-w * (‖z‖ : ℂ)))
          (Complex.exp (-α * (‖z‖ : ℂ)) * -(‖z‖ : ℂ)) α := by
        have hlin : HasDerivAt (fun w : ℂ => -w * (‖z‖ : ℂ)) (-1 * (‖z‖ : ℂ)) α :=
          (hasDerivAt_id α).neg.mul_const (‖z‖ : ℂ)
        simpa only [neg_one_mul] using hlin.cexp
      have hdiv := hexp.div_const ((4 * Real.pi * ‖z‖ : ℝ) : ℂ)
      convert hdiv using 1
      ring
    have hd2 : HasDerivAt (fun w : ℂ => Δ φ z - w ^ 2 * φ z) (-(2 * α * φ z)) α := by
      have hsq : HasDerivAt (fun w : ℂ => w ^ 2 * φ z) ((2 * α ^ (2 - 1)) * φ z) α :=
        (hasDerivAt_pow 2 α).mul_const (φ z)
      convert (hasDerivAt_const α (Δ φ z)).sub hsq using 1
      ring
    have hprod := hd1.mul hd2
    convert hprod using 1
    dsimp only [F']
    ring
  have hda := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds α₀ hε)
    hF_meas hF_int hF'_meas hbound hbound_int hdiff).2
  exact hda.differentiableAt.differentiableWithinAt

/-- **Analytic Continuation of the Damped Green's Pairing Across the Entire Right Half-Plane:**
`dampedGreenPairing φ α = -φ 0` for EVERY `α ∈ ℂ` with `0 < α.re` and EVERY `φ ∈ 𝓢(ℝ³, ℂ)`. -/
theorem dampedGreenPairing_eq_neg_eval_zero (φ : 𝓢(R3, ℂ)) {α : ℂ} (hα : 0 < α.re) :
    dampedGreenPairing φ α = -φ 0 := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := convex_halfSpace_re_gt 0
  have hU_pre : IsPreconnected U := hU_conv.isPreconnected
  have han : AnalyticOnNhd ℂ (dampedGreenPairing φ) U :=
    (differentiableOn_dampedGreenPairing φ).analyticOnNhd hU_open
  have h1_mem : (1 : ℂ) ∈ U := by simp [U]
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), dampedGreenPairing φ w = -φ 0 := by
    rw [Filter.frequently_iff]
    intro s hs
    rw [mem_nhdsWithin] at hs
    obtain ⟨t, ht_open, h1t, ht_sub⟩ := hs
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp ht_open 1 h1t
    let r : ℝ := 1 + δ / 2
    have hr_pos : 0 < r := by dsimp only [r]; linarith
    have hr_ne : (r : ℂ) ≠ 1 := by
      intro h
      have hR : r = 1 := Complex.ofReal_inj.mp (by simpa using h)
      dsimp only [r] at hR; linarith
    have hr_mem : (r : ℂ) ∈ t := hball (by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : (r : ℂ) - 1 = ((δ / 2 : ℝ) : ℂ) := by dsimp only [r]; push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith)
    exact ⟨(r : ℂ), ht_sub ⟨hr_mem, hr_ne⟩, dampedGreenPairing_ofReal_pos φ hr_pos⟩
  exact han.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hU_pre h1_mem hfreq hα

/-- **Literal Distributional 3D Helmholtz Fundamental Solution (`(Δ + k²) G_k = -δ₀`):**
For EVERY wavenumber `k : ℝ` and EVERY Schwartz test function `φ : 𝓢(R3, ℂ)`:
`∫ z : R3, helmholtzGreen3D k z * (Δ φ z + k² φ z) = -φ 0`. -/
theorem helmholtzGreen3D_distributional_fundamental_solution (k : ℝ) (φ : 𝓢(R3, ℂ)) :
    ∫ z : R3, helmholtzGreen3D k z * (Δ φ z + (k : ℂ) ^ 2 * φ z) = -φ 0 := by
  let αseq : ℕ → ℂ := fun n => (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) - Complex.I * (k : ℂ)
  have hα_re : ∀ n : ℕ, 0 < (αseq n).re := fun n => by
    dsimp only [αseq]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, sub_zero]
    positivity
  have hα_norm : ∀ n : ℕ, ‖αseq n‖ ≤ |k| + 1 := fun n => by
    dsimp only [αseq]
    have h1le : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1le
    calc ‖(((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) - Complex.I * (k : ℂ)‖
        ≤ ‖(((n + 1 : ℝ)⁻¹ : ℝ) : ℂ)‖ + ‖Complex.I * (k : ℂ)‖ := norm_sub_le _ _
      _ = ((n : ℝ) + 1)⁻¹ + |k| := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
            norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 + |k| := by gcongr
      _ = |k| + 1 := add_comm _ _
  have hα_lim : Tendsto αseq atTop (𝓝 (-Complex.I * (k : ℂ))) := by
    have h0 : Tendsto (fun n : ℕ => (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [zero_sub, neg_mul] using h0.sub tendsto_const_nhds
  let fn : ℕ → R3 → ℂ := fun n z => dampedGreen3D (αseq n) z * (Δ φ z - (αseq n) ^ 2 * φ z)
  let bound : R3 → ℝ := fun z =>
    (4 * Real.pi * ‖z‖)⁻¹ * ‖Δ φ z‖ + (|k| + 1) ^ 2 * ((4 * Real.pi * ‖z‖)⁻¹ * ‖φ z‖)
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fn n) volume := fun n => by
    have hG : Measurable (dampedGreen3D (αseq n)) := by
      unfold dampedGreen3D
      exact (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          continuous_norm.measurable))).div
        (Complex.continuous_ofReal.measurable.comp
          (measurable_const.mul continuous_norm.measurable))
    exact hG.aestronglyMeasurable.mul
      ((Δ φ).continuous.aestronglyMeasurable.sub
        (aestronglyMeasurable_const.mul φ.continuous.aestronglyMeasurable))
  have hbound_int : Integrable bound volume :=
    (integrable_inv_norm_mul_schwartz (Δ φ)).add
      ((integrable_inv_norm_mul_schwartz φ).const_mul ((|k| + 1) ^ 2))
  have hbound : ∀ n : ℕ, ∀ᵐ z ∂volume, ‖fn n z‖ ≤ bound z := fun n => by
    filter_upwards with z
    dsimp only [fn, dampedGreen3D, bound]
    rw [norm_mul, norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have hexp_le : Real.exp ((-αseq n * (‖z‖ : ℂ)).re) ≤ 1 := by
      rw [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hα_re n, norm_nonneg z])
    have hG_le : Real.exp ((-αseq n * (‖z‖ : ℂ)).re) / (4 * Real.pi * ‖z‖) ≤
        (4 * Real.pi * ‖z‖)⁻¹ := by
      rw [div_eq_mul_inv]
      calc Real.exp ((-αseq n * (‖z‖ : ℂ)).re) * (4 * Real.pi * ‖z‖)⁻¹
          ≤ 1 * (4 * Real.pi * ‖z‖)⁻¹ := mul_le_mul_of_nonneg_right hexp_le (by positivity)
        _ = (4 * Real.pi * ‖z‖)⁻¹ := one_mul _
    have hsub : ‖Δ φ z - (αseq n) ^ 2 * φ z‖ ≤ ‖Δ φ z‖ + (|k| + 1) ^ 2 * ‖φ z‖ := by
      calc ‖Δ φ z - (αseq n) ^ 2 * φ z‖
          ≤ ‖Δ φ z‖ + ‖(αseq n) ^ 2 * φ z‖ := norm_sub_le _ _
        _ = ‖Δ φ z‖ + ‖αseq n‖ ^ 2 * ‖φ z‖ := by rw [norm_mul, norm_pow]
        _ ≤ ‖Δ φ z‖ + (|k| + 1) ^ 2 * ‖φ z‖ := by gcongr; exact hα_norm n
    calc Real.exp ((-αseq n * (‖z‖ : ℂ)).re) / (4 * Real.pi * ‖z‖) * ‖Δ φ z - (αseq n) ^ 2 * φ z‖
        ≤ (4 * Real.pi * ‖z‖)⁻¹ * (‖Δ φ z‖ + (|k| + 1) ^ 2 * ‖φ z‖) :=
          mul_le_mul hG_le hsub (norm_nonneg _) (by positivity)
      _ = (4 * Real.pi * ‖z‖)⁻¹ * ‖Δ φ z‖ + (|k| + 1) ^ 2 * ((4 * Real.pi * ‖z‖)⁻¹ * ‖φ z‖) := by
          ring
  have hlim_pt : ∀ᵐ z ∂volume,
      Tendsto (fun n => fn n z) atTop
        (𝓝 (helmholtzGreen3D k z * (Δ φ z + (k : ℂ) ^ 2 * φ z))) := by
    filter_upwards with z
    have hG_lim : Tendsto (fun n => dampedGreen3D (αseq n) z) atTop (𝓝 (helmholtzGreen3D k z)) := by
      unfold dampedGreen3D helmholtzGreen3D
      have harg : Tendsto (fun n => -αseq n * (‖z‖ : ℂ)) atTop
          (𝓝 (Complex.I * (k : ℂ) * (‖z‖ : ℂ))) := by
        simpa only [neg_mul, neg_neg] using (hα_lim.neg).mul_const (‖z‖ : ℂ)
      exact (Complex.continuous_exp.continuousAt.tendsto.comp harg).div_const _
    have hsq_lim : Tendsto (fun n => Δ φ z - (αseq n) ^ 2 * φ z) atTop
        (𝓝 (Δ φ z + (k : ℂ) ^ 2 * φ z)) := by
      have h1 : Tendsto (fun n => (αseq n) ^ 2) atTop (𝓝 (-(k : ℂ) ^ 2)) := by
        have h := hα_lim.pow 2
        have hval : (-Complex.I * (k : ℂ)) ^ 2 = -(k : ℂ) ^ 2 := by
          rw [mul_pow, neg_sq, Complex.I_sq]; ring
        rwa [hval] at h
      simpa only [neg_mul, sub_neg_eq_add] using tendsto_const_nhds.sub (h1.mul_const (φ z))
    exact hG_lim.mul hsq_lim
  have hlim_int := tendsto_integral_of_dominated_convergence bound hmeas hbound_int hbound hlim_pt
  have hconst : (fun n : ℕ => ∫ z : R3, fn n z) = fun _ => -φ 0 := by
    ext n
    exact dampedGreenPairing_eq_neg_eval_zero φ (hα_re n)
  rw [hconst] at hlim_int
  exact tendsto_nhds_unique hlim_int tendsto_const_nhds

/-- **Literal Distributional 3D Helmholtz PDE for Incident Plane Waves:**
`∫ x : R3, planeWaveFun k θ x * (Δ φ x + k² φ x) = 0` for `‖θ‖ = 1` and all `φ ∈ 𝓢(ℝ³, ℂ)`. -/
theorem helmholtz_planeWaveFun_distributional (k : ℝ) {θ : R3} (hθ : ‖θ‖ = 1) (φ : 𝓢(R3, ℂ)) :
    ∫ x : R3, planeWaveFun k θ x * (Δ φ x + (k : ℂ) ^ 2 * φ x) = 0 := by
  let ξ : R3 := -(k / (2 * Real.pi)) • θ
  let ψ : 𝓢(R3, ℂ) := Δ φ + ((k : ℂ) ^ 2) • φ
  have hEq : ∫ x : R3, planeWaveFun k θ x * (Δ φ x + (k : ℂ) ^ 2 * φ x) = 𝓕 ψ ξ := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [smul_eq_mul]
    refine congrArg₂ (· * ·) ?_ ?_
    · unfold planeWaveFun
      congr 1
      dsimp only [ξ]
      rw [real_inner_smul_right]
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [h2pi]
    · simp [ψ, smul_eq_mul]
  rw [hEq]
  have hF : 𝓕 ψ ξ = 𝓕 (Δ φ) ξ + (k : ℂ) ^ 2 * 𝓕 φ ξ := by
    dsimp only [ψ]
    rw [FourierTransform.fourier_add, FourierTransform.fourier_smul, add_apply, smul_apply,
      smul_eq_mul]
  rw [hF, fourier_schwartz_laplacian φ ξ]
  have hnorm_sq : 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 = k ^ 2 := by
    dsimp only [ξ]
    rw [norm_smul, Real.norm_eq_abs, hθ, mul_one, sq_abs, neg_sq]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [h2pi]
    ring
  rw [hnorm_sq]
  push_cast
  ring

/-- Translation of a Schwartz function `φ ∈ 𝓢(ℝ³, ℂ)` by `y ∈ ℝ³`: `z ↦ φ(y + z)`. -/
private def schwartzTranslate (y : R3) (φ : 𝓢(R3, ℂ)) : 𝓢(R3, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ
    (g := fun z : R3 => y + z)
    ((Function.HasTemperateGrowth.const y).add Function.HasTemperateGrowth.id)
    (isometry_add_left y).antilipschitzWith φ

private theorem schwartzTranslate_apply (y : R3) (φ : 𝓢(R3, ℂ)) (z : R3) :
    schwartzTranslate y φ z = φ (y + z) := rfl

private theorem schwartzTranslate_laplacian_apply (y : R3) (φ : 𝓢(R3, ℂ)) (z : R3) :
    Δ (schwartzTranslate y φ) z = Δ φ (y + z) := by
  rw [SchwartzMap.laplacian_apply, SchwartzMap.laplacian_apply,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfun : (schwartzTranslate y φ : R3 → ℂ) = fun w => φ (y + w) := rfl
  rw [hfun, iteratedFDeriv_comp_add_left 2 y z]

/-- Fubini product integrability for `(x, y) ↦ G_k(x - y) · (η(y) u(y)) · ψ(x)` against any
Schwartz function `ψ ∈ 𝓢(ℝ³, ℂ)`. -/
private theorem integrable_helmholtzVolumeRaw_kernel_prod (k : ℝ) {X : Set R3}
    {hX : MeasurableSet X} {R : ℝ} (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) (ψ : 𝓢(R3, ℂ)) :
    Integrable (fun p : R3 × R3 => helmholtzGreen3D k (p.1 - p.2) * ((η : L2R 3) p.2 * u p.2) *
      ψ p.1) ((volume : Measure R3).prod ((volume : Measure R3).restrict X)) := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have hρ_int : Integrable (fun y : R3 => (η : L2R 3) y * u y) μX :=
    (integrable_eta_mul_u_X hXfin η u).1
  let K : R3 × R3 → ℂ := fun p =>
    helmholtzGreen3D k (p.1 - p.2) * ((η : L2R 3) p.2 * u p.2) * ψ p.1
  have hK_meas : AEStronglyMeasurable K ((volume : Measure R3).prod μX) := by
    have h1 : AEStronglyMeasurable (fun p : R3 × R3 => helmholtzGreen3D k (p.1 - p.2))
        ((volume : Measure R3).prod μX) :=
      ((measurable_helmholtzGreen3D k).comp
        (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun p : R3 × R3 => (η : L2R 3) p.2 * u p.2)
        ((volume : Measure R3).prod μX) :=
      hρ_int.aestronglyMeasurable.comp_snd
    have h3 : AEStronglyMeasurable (fun p : R3 × R3 => ψ p.1) ((volume : Measure R3).prod μX) :=
      (ψ.continuous.comp continuous_fst).aestronglyMeasurable
    exact (h1.mul h2).mul h3
  let C_ψ : ℝ := SchwartzMap.seminorm ℝ 0 0 ψ
  set M_ψ : ℝ := C_ψ * (∫ z in Metric.ball (0 : R3) 1, (4 * Real.pi * ‖z‖)⁻¹) +
      (4 * Real.pi)⁻¹ * (∫ x : R3, ‖ψ x‖)
  have hinner_bound : ∀ y : R3,
      Integrable (fun x : R3 => ‖helmholtzGreen3D k (x - y)‖ * ‖ψ x‖) volume ∧
        ∫ x : R3, ‖helmholtzGreen3D k (x - y)‖ * ‖ψ x‖ ≤ M_ψ := fun y => by
    have htrans_int : Integrable (fun z : R3 => (4 * Real.pi * ‖z‖)⁻¹ * ‖ψ (y + z)‖) volume := by
      simpa only [schwartzTranslate_apply] using
        integrable_inv_norm_mul_schwartz (schwartzTranslate y ψ)
    have hshift : Integrable (fun x : R3 => ‖helmholtzGreen3D k (x - y)‖ * ‖ψ x‖) volume := by
      have h1 := htrans_int.comp_sub_right y
      refine h1.congr (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [norm_helmholtzGreen3D, add_sub_cancel]
    refine ⟨hshift, ?_⟩
    have heq_shift : ∫ x : R3, ‖helmholtzGreen3D k (x - y)‖ * ‖ψ x‖ =
        ∫ z : R3, (4 * Real.pi * ‖z‖)⁻¹ * ‖ψ (y + z)‖ := by
      rw [← integral_add_left_eq_self (fun z : R3 => (4 * Real.pi * ‖z‖)⁻¹ * ‖ψ (y + z)‖) (-y)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [norm_helmholtzGreen3D, show -y + x = x - y by abel, show y + (x - y) = x by abel]
    rw [heq_shift, ← integral_add_compl (s := Metric.ball (0 : R3) 1) measurableSet_ball htrans_int]
    have hpart1 : ∫ z in Metric.ball (0 : R3) 1, (4 * Real.pi * ‖z‖)⁻¹ * ‖ψ (y + z)‖ ≤
        C_ψ * ∫ z in Metric.ball (0 : R3) 1, (4 * Real.pi * ‖z‖)⁻¹ := by
      rw [← integral_const_mul]
      refine integral_mono_ae htrans_int.integrableOn
        (integrableOn_inv_norm_ball_R3.const_mul C_ψ) ?_
      filter_upwards with z
      rw [mul_comm C_ψ]
      exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ ψ (y + z)) (by positivity)
    have hpart2 : ∫ z in (Metric.ball (0 : R3) 1)ᶜ, (4 * Real.pi * ‖z‖)⁻¹ * ‖ψ (y + z)‖ ≤
        (4 * Real.pi)⁻¹ * ∫ x : R3, ‖ψ x‖ := by
      have hψ_tr : Integrable (fun z : R3 => ‖ψ (y + z)‖) volume :=
        ((ψ.integrable (μ := (volume : Measure R3))).norm).comp_add_left y
      calc ∫ z in (Metric.ball (0 : R3) 1)ᶜ, (4 * Real.pi * ‖z‖)⁻¹ * ‖ψ (y + z)‖
          ≤ ∫ z in (Metric.ball (0 : R3) 1)ᶜ, (4 * Real.pi)⁻¹ * ‖ψ (y + z)‖ := by
            refine integral_mono_ae htrans_int.integrableOn
              (hψ_tr.const_mul (4 * Real.pi)⁻¹).integrableOn ?_
            filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
            rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hz
            have hinv : (4 * Real.pi * ‖z‖)⁻¹ ≤ (4 * Real.pi)⁻¹ :=
              inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos])
            exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
        _ ≤ ∫ z : R3, (4 * Real.pi)⁻¹ * ‖ψ (y + z)‖ :=
            setIntegral_le_integral (hψ_tr.const_mul (4 * Real.pi)⁻¹)
              (Eventually.of_forall fun _ => by positivity)
        _ = (4 * Real.pi)⁻¹ * ∫ z : R3, ‖ψ (y + z)‖ := integral_const_mul _ _
        _ = (4 * Real.pi)⁻¹ * ∫ x : R3, ‖ψ x‖ := by
            rw [integral_add_left_eq_self (fun x : R3 => ‖ψ x‖) y]
    exact add_le_add hpart1 hpart2
  rw [integrable_prod_iff' hK_meas]
  refine ⟨?_, ?_⟩
  · filter_upwards with y
    have h1 := ((hinner_bound y).1.const_mul ‖(η : L2R 3) y * u y‖)
    have h1m : Measurable (fun x : R3 => helmholtzGreen3D k (x - y)) :=
      (measurable_helmholtzGreen3D k).comp (measurable_id.sub measurable_const)
    have hmeas_x : AEStronglyMeasurable (fun x : R3 => K (x, y)) volume := by
      dsimp only [K]
      exact (h1m.aestronglyMeasurable.mul
        (aestronglyMeasurable_const (b := (η : L2R 3) y * u y))).mul
        ψ.continuous.aestronglyMeasurable
    refine h1.mono' hmeas_x ?_
    filter_upwards with x
    dsimp only [K]
    rw [norm_mul, norm_mul]
    linarith [show ‖helmholtzGreen3D k (x - y)‖ * ‖(η : L2R 3) y * u y‖ * ‖ψ x‖ =
        ‖(η : L2R 3) y * u y‖ * (‖helmholtzGreen3D k (x - y)‖ * ‖ψ x‖) by ring]
  · have hmeas_y : AEStronglyMeasurable (fun y : R3 => ∫ x : R3, ‖K (x, y)‖) μX :=
      hK_meas.norm.prod_swap.integral_prod_right'
    refine (hρ_int.norm.const_mul M_ψ).mono' hmeas_y ?_
    filter_upwards with y
    have hnorm_pull : (∫ x : R3, ‖K (x, y)‖) =
        ‖(η : L2R 3) y * u y‖ * ∫ x : R3, ‖helmholtzGreen3D k (x - y)‖ * ‖ψ x‖ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [K]; rw [norm_mul, norm_mul]; ring
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), hnorm_pull, mul_comm M_ψ]
    exact mul_le_mul_of_nonneg_left (hinner_bound y).2 (norm_nonneg _)

/-- **Literal Distributional 3D Helmholtz Equation for the Volume Potential:**
`∫ x : R3, helmholtzVolumeRaw k η u x * (Δ φ x + k² φ x) = -k² ∫ y in X, η(y) u(y) φ(y)`
for every bounded measurable `X ⊆ closedBall 0 R`, `η ∈ SupportedL2 X hX`, `u ∈ L^∞(X)`,
and every Schwartz test function `φ ∈ 𝓢(ℝ³, ℂ)`. -/
theorem helmholtz_volumeRaw_distributional (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (_hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) (φ : 𝓢(R3, ℂ)) :
    ∫ x : R3, helmholtzVolumeRaw k η u x * (Δ φ x + (k : ℂ) ^ 2 * φ x) =
      -((k : ℂ) ^ 2) * ∫ y in X, ((η : L2R 3) y * u y) * φ y := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  let ψ : 𝓢(R3, ℂ) := Δ φ + ((k : ℂ) ^ 2) • φ
  have hψ_apply : ∀ x : R3, ψ x = Δ φ x + (k : ℂ) ^ 2 * φ x := fun x => by
    simp [ψ, smul_eq_mul]
  let K : R3 × R3 → ℂ := fun p =>
    helmholtzGreen3D k (p.1 - p.2) * ((η : L2R 3) p.2 * u p.2) * ψ p.1
  have hK_int : Integrable K ((volume : Measure R3).prod μX) :=
    integrable_helmholtzVolumeRaw_kernel_prod k hXsub η u ψ
  have hK_eq_lhs : ∫ x : R3, helmholtzVolumeRaw k η u x * (Δ φ x + (k : ℂ) ^ 2 * φ x) =
      ((k ^ 2 : ℝ) : ℂ) * ∫ x : R3, ∫ y, K (x, y) ∂μX := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [K]
    unfold helmholtzVolumeRaw
    rw [← hψ_apply x, mul_assoc, ← integral_mul_const]
  rw [hK_eq_lhs, integral_integral_swap hK_int]
  have hinner_eval : ∀ y : R3,
      ∫ x : R3, K (x, y) = -(((η : L2R 3) y * u y) * φ y) := fun y => by
    have hpull : ∫ x : R3, K (x, y) =
        ((η : L2R 3) y * u y) * ∫ x : R3, helmholtzGreen3D k (x - y) * ψ x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [K]; ring
    rw [hpull]
    have hshift : ∫ x : R3, helmholtzGreen3D k (x - y) * ψ x =
        ∫ z : R3, helmholtzGreen3D k z *
          (Δ (schwartzTranslate y φ) z + (k : ℂ) ^ 2 * schwartzTranslate y φ z) := by
      rw [← integral_add_left_eq_self (fun z : R3 => helmholtzGreen3D k z *
        (Δ (schwartzTranslate y φ) z + (k : ℂ) ^ 2 * schwartzTranslate y φ z)) (-y)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [schwartzTranslate_laplacian_apply, schwartzTranslate_apply,
        show -y + x = x - y by abel, show y + (x - y) = x by abel, hψ_apply x]
    rw [hshift, helmholtzGreen3D_distributional_fundamental_solution k (schwartzTranslate y φ),
      schwartzTranslate_apply, add_zero]
    ring
  simp_rw [hinner_eval, integral_neg]
  push_cast
  ring

/-- **Literal Whole-Space Distributional 3D Helmholtz PDE for Any Lippmann–Schwinger Solution:**
Whenever `u ∈ L^∞(X)` solves the 3D outgoing Lippmann–Schwinger integral equation
`u = u₀ + V_{k,X}(η, u)` a.e. on `X`, its whole-space extension
`u_total(x) = e^{i k ⟨x, θ⟩} + k² ∫_X G_k(x - y) η(y) u(y) dy` satisfies the **literal weak /
distributional 3D Helmholtz PDE `(Δ + k²(1 + 1_X η)) u_total = 0` on ALL of `ℝ³`**:
`∫ x : R3, u_total x * (Δ φ x + k² (1 + 1_X(x) η(x)) φ x) = 0` for EVERY `φ ∈ 𝓢(ℝ³, ℂ)`. -/
theorem helmholtz_lippmannSchwinger_distributional_pde (k : ℝ) {θ : R3} (hθ : ‖θ‖ = 1)
    {X : Set R3} {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η : SupportedL2 X hX} {u : LInfR3 X}
    (hls : ∀ᵐ x ∂((volume : Measure R3).restrict X), u x = totalWavefield3D k θ η u x)
    (φ : 𝓢(R3, ℂ)) :
    ∫ x : R3, totalWavefield3D k θ η u x *
        (Δ φ x + (k : ℂ) ^ 2 * (1 + X.indicator (η : L2R 3) x) * φ x) = 0 := by
  have hpw_int : Integrable (fun x : R3 =>
      planeWaveFun k θ x * (Δ φ x + (k : ℂ) ^ 2 * φ x)) volume := by
    have hdom := ((Δ φ).integrable (μ := (volume : Measure R3))).norm.add
      ((φ.integrable (μ := (volume : Measure R3))).norm.const_mul (k ^ 2))
    refine hdom.mono' ((continuous_planeWaveFun k θ).aestronglyMeasurable.mul
      ((Δ φ).continuous.aestronglyMeasurable.add
        (aestronglyMeasurable_const.mul φ.continuous.aestronglyMeasurable))) ?_
    filter_upwards with x
    rw [norm_mul, norm_planeWaveFun, one_mul]
    calc ‖Δ φ x + (k : ℂ) ^ 2 * φ x‖ ≤ ‖Δ φ x‖ + ‖(k : ℂ) ^ 2 * φ x‖ := norm_add_le _ _
      _ = ‖Δ φ x‖ + k ^ 2 * ‖φ x‖ := by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hvol_int : Integrable (fun x : R3 =>
      helmholtzVolumeRaw k η u x * (Δ φ x + (k : ℂ) ^ 2 * φ x)) volume := by
    let ψ : 𝓢(R3, ℂ) := Δ φ + ((k : ℂ) ^ 2) • φ
    have hψ_apply : ∀ x : R3, ψ x = Δ φ x + (k : ℂ) ^ 2 * φ x := fun x => by
      simp [ψ, smul_eq_mul]
    have hK_int := integrable_helmholtzVolumeRaw_kernel_prod k hXsub η u ψ
    have hint_outer := (hK_int.integral_prod_left).const_mul ((k ^ 2 : ℝ) : ℂ)
    refine hint_outer.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    unfold helmholtzVolumeRaw
    rw [← hψ_apply x, mul_assoc, ← integral_mul_const]
  have hpot_int : Integrable (fun x : R3 =>
      totalWavefield3D k θ η u x * ((k : ℂ) ^ 2 * X.indicator (η : L2R 3) x * φ x)) volume := by
    have hXfin : volume X ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
    have hρ_int := (integrable_eta_mul_u_X hXfin η u).1
    have hX_int : Integrable (fun x : R3 =>
        (k : ℂ) ^ 2 * (((η : L2R 3) x * u x) * φ x)) ((volume : Measure R3).restrict X) := by
      have h1 : Integrable (fun x : R3 => ((η : L2R 3) x * u x) * φ x)
          ((volume : Measure R3).restrict X) := by
        refine (hρ_int.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 φ)).mono'
          (hρ_int.aestronglyMeasurable.mul φ.continuous.aestronglyMeasurable) ?_
        filter_upwards with x
        rw [norm_mul, mul_comm (SchwartzMap.seminorm ℝ 0 0 φ)]
        exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ φ x) (norm_nonneg _)
      exact h1.const_mul ((k : ℂ) ^ 2)
    have hind_int : Integrable (X.indicator fun x : R3 =>
        (k : ℂ) ^ 2 * (((η : L2R 3) x * u x) * φ x)) volume :=
      (integrable_indicator_iff hX).mpr hX_int
    refine hind_int.congr ?_
    have hls_vol : ∀ᵐ x : R3 ∂volume, x ∈ X → u x = totalWavefield3D k θ η u x :=
      (ae_restrict_iff' hX).mp hls
    filter_upwards [hls_vol] with x hx
    by_cases hxX : x ∈ X
    · rw [Set.indicator_of_mem hxX, Set.indicator_of_mem hxX, hx hxX]
      ring
    · rw [Set.indicator_of_notMem hxX, Set.indicator_of_notMem hxX]
      ring
  have hadd1 : Integrable (fun x : R3 =>
      planeWaveFun k θ x * (Δ φ x + (k : ℂ) ^ 2 * φ x) +
        helmholtzVolumeRaw k η u x * (Δ φ x + (k : ℂ) ^ 2 * φ x)) volume :=
    hpw_int.add hvol_int
  have hsplit_fn : (fun x : R3 => totalWavefield3D k θ η u x *
        (Δ φ x + (k : ℂ) ^ 2 * (1 + X.indicator (η : L2R 3) x) * φ x)) =
      fun x : R3 =>
        (planeWaveFun k θ x * (Δ φ x + (k : ℂ) ^ 2 * φ x) +
          helmholtzVolumeRaw k η u x * (Δ φ x + (k : ℂ) ^ 2 * φ x)) +
        totalWavefield3D k θ η u x * ((k : ℂ) ^ 2 * X.indicator (η : L2R 3) x * φ x) := by
    ext x
    unfold totalWavefield3D
    ring
  rw [hsplit_fn, integral_add hadd1 hpot_int, integral_add hpw_int hvol_int,
    helmholtz_planeWaveFun_distributional k hθ φ,
    helmholtz_volumeRaw_distributional k hR hXsub η u φ, zero_add]
  have hpot_eq :
      (∫ x : R3, totalWavefield3D k θ η u x * ((k : ℂ) ^ 2 * X.indicator (η : L2R 3) x * φ x)) =
        (k : ℂ) ^ 2 * ∫ y in X, ((η : L2R 3) y * u y) * φ y := by
    rw [← integral_const_mul, ← integral_indicator hX]
    refine integral_congr_ae ?_
    have hls_vol : ∀ᵐ x : R3 ∂volume, x ∈ X → u x = totalWavefield3D k θ η u x :=
      (ae_restrict_iff' hX).mp hls
    filter_upwards [hls_vol] with x hx
    by_cases hxX : x ∈ X
    · rw [Set.indicator_of_mem hxX, Set.indicator_of_mem hxX, hx hxX]
      ring
    · rw [Set.indicator_of_notMem hxX, Set.indicator_of_notMem hxX]
      ring
  rw [hpot_eq]
  ring

end DistributionalHelmholtzPDE

/-! ### Section 4: Grand Unified Closed-Form Nonlinear Diffraction Tomography Capstone -/

section GrandCapstone

/-- **Grand Unified Closed-Form Nonlinear 3D Diffraction Tomography Capstone (Bridge 4):**
Unites Bridge 4 Rungs 1–9, simultaneously certifying BOTH the weak-contrast super-resolved
multi-angle noisy regime AND the
arbitrary-contrast beyond-Born global 3D CGO regime on bounded 3D scatterers `X ⊆ closedBall 0 R`:

- **Part I (Multi-Angle Weak-Contrast Super-Resolved Noisy 3D Helmholtz Tomography):**
  Given any finite multi-angle illumination array `(k j, θ j)` (`‖θ j‖ = 1`), any bounded
  measurable 3D scatterer `X ⊆ closedBall 0 R` (`R > 0`), any per-view frequency masks `Y j` whose
  joint unobserved mask `⋂ j, Y j` satisfies `‖P_X P_{⋂ j, Y j}‖ ≤ α < 1` (e.g., via Pillar #6B
  Cohen FUP strictly beyond the Ewald sphere), and any `L²` scatterer contrast
  `η ∈ SupportedL2 X hX` below the explicit physical threshold
  `maxWavenumber k ^ 2 * √(R / (2 π)) * ‖η‖ < (ρ / 4) * sharpDataRadius (√|ι| (1 - α)⁻¹)`:
  1. The unique Lippmann–Schwinger internal wavefield `u j` extends to `u_total j` satisfying the
     **literal whole-space distributional 3D Helmholtz PDE `(Δ + k_j²(1 + η)) u_j = 0`** on all
     of `ℝ³` against every Schwartz test function `φ ∈ 𝓢(ℝ³, ℂ)`,
  2. `u_total j` satisfies the **literal classical exterior 3D Helmholtz PDE `(Δ + k_j²) u_j = 0`**
     at every exterior point `‖x₀‖ > R`,
  3. The scattered field satisfies the **exact `O(r⁻²)` far-field expansion** and the **literal
     outgoing Sommerfeld radiation condition** in every direction `ω ∈ S²`,
  4. `η` is recovered **identically in closed form** by the `O(n²)` fused Inverse Born Series, AND
  5. Under arbitrary additive measurement noise `‖ϕ_δ - Φ(η)‖ ≤ δ`, the purely finite
     doubly-truncated estimator at logarithmic depth `M(δ) = ⌈log δ / log α⌉`,
     `N(δ) = max 1 ⌈log δ / log ρ⌉` achieves **optimal `O(δ)` linear convergence**.
- **Part II (Arbitrary-Contrast Beyond-Born Global 3D Faddeev–Hähner CGO Inversion):**
  For **EVERY** bounded contrast `η_arb ∈ L^∞(X)` (**zero Born smallness restriction** on
  `‖η_arb‖`, `k`, or `R`!), every nonzero wavenumber `k₀ ≠ 0`, and every box size `L > 2 R`:
  1. The closed-form Faddeev–Hähner CGO scattering transform recovers
     `𝓕 (contrastExt X η_arb) ((2 π)⁻¹ • ξ)` at exact `O(s⁻¹)` rate for every `ξ ∈ ℝ³`, AND
  2. `η_arb` is **globally uniquely determined** among all `L^∞(X)` contrasts by its high-`s`
     CGO scattering transform. -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem closedForm_nonlinear_diffraction_tomography_3D_capstone {ι : Type*} [Fintype ι]
    (k : ι → ℝ) (θ : ι → R3) (hθ : ∀ j, ‖θ j‖ = 1) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α ρ : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α)
    (hα0 : 0 < α) (hα1 : α < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {η : SupportedL2 X hX}
    (hη : maxWavenumber k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ <
      (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹))
    {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {L : ℝ} (hRL : 2 * R < L) (η_arb : LInfR3 X) :
    let S := multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub
    let hT := hnorm.trans_lt hα1
    let K := multiAnglePapoulisGerchbergCLM hX Y hY hT
    let u := S.totalField η
    -- Part I: Multi-angle weak-contrast PDE + radiation + exact & doubly-truncated noisy recovery
    (∀ (j : ι) (φ : 𝓢(R3, ℂ)),
      ∫ x : R3, totalWavefield3D (k j) (θ j) η (u j) x *
          (Δ φ x + (k j : ℂ) ^ 2 * (1 + X.indicator (η : L2R 3) x) * φ x) = 0) ∧
    (∀ (j : ι) {x₀ : R3}, R < ‖x₀‖ →
      Δ (totalWavefield3D (k j) (θ j) η (u j)) x₀ +
        (k j : ℂ) ^ 2 * totalWavefield3D (k j) (θ j) η (u j) x₀ = 0) ∧
    (∀ (j : ι) {ω : R3}, ‖ω‖ = 1 →
      Tendsto (fun r : ℝ =>
          (r : ℂ) * (helmholtzVolumeRaw (k j) η (u j) (r • ω) -
            (Complex.exp (Complex.I * (k j : ℂ) * (r : ℂ)) / (r : ℂ)) *
              farFieldAmplitude3D (k j) η (u j) ω))
        atTop (𝓝 0) ∧
      Tendsto (fun r : ℝ =>
          (r : ℂ) * (deriv (fun t : ℝ => helmholtzVolumeRaw (k j) η (u j) (t • ω)) r -
            Complex.I * (k j : ℂ) * helmholtzVolumeRaw (k j) η (u j) (r • ω)))
        atTop (𝓝 0)) ∧
    S.invBornSum K (S.forwardMap η) = η ∧
    (∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
      ∀ (δ : ℝ) (ϕ_δ : ι → L2R 3), 0 < δ → δ < δ₀ → ‖ϕ_δ - S.forwardMap η‖ ≤ δ →
        ‖invBornPartialSum S
            (multiAnglePapoulisGerchbergTruncCLM hX Y hY (optimalTruncOrder α δ)) ϕ_δ
            (max 1 (optimalTruncOrder ρ δ)) - η‖ ≤ C_opt * δ) ∧
    -- Part II: Arbitrary-contrast global 3D Faddeev-Hähner CGO inversion (beyond Born radius)
    (∀ ξ : R3, Tendsto (fun s : ℝ =>
        ((k₀ ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransform hX hR hXsub k₀ η_arb ξ s hRL)
      atTop (𝓝 (𝓕 (contrastExt X η_arb) ((2 * Real.pi)⁻¹ • ξ)))) ∧
    (∀ η₁ : LInfR3 X,
      (∀ ξ : R3, ∀ᶠ s in atTop,
        cgoScatteringTransform hX hR hXsub k₀ η₁ ξ s hRL =
          cgoScatteringTransform hX hR hXsub k₀ η_arb ξ s hRL) →
      η₁ = η_arb) := by
  dsimp only
  let S := multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub
  have hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1 :=
    hnorm.trans_lt hα1
  let K := multiAnglePapoulisGerchbergCLM hX Y hY hT
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hrad_pos : 0 < sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹) :=
    sharpDataRadius_pos (by positivity)
  have hη_exact : maxWavenumber k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ <
      sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹) / 2 := by
    have hρ4 : ρ / 4 < 1 / 2 := by linarith
    calc maxWavenumber k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖
        < (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹) := hη
      _ < (1 / 2) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹) :=
          mul_lt_mul_of_pos_right hρ4 hrad_pos
      _ = sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹) / 2 := by ring
  have hK_norm : ‖K‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹ :=
    norm_multiAnglePapoulisGerchbergCLM_le hX Y hY hnorm hα1
  have hK_left : ∀ η' : SupportedL2 X hX, K (S.firstBorn η') = η' :=
    multiAnglePapoulisGerchbergCLM_leftInverse k θ hX Y hY hR hXsub hT
  have hG_le : ‖S.G‖ ≤ maxWavenumber k ^ 2 * Real.sqrt (R / (2 * Real.pi)) :=
    norm_multiAngleVolumeBilin_le k hX hR hXsub
  have hM_le : ‖S.M‖ ≤ 1 := norm_multiAngleMeasBilin_le_one k θ hX Y hY
  have hu_le : ‖S.u₀‖ ≤ 1 := norm_multiAngleIncidentWave_le_one k θ X
  have hr_le : ‖K‖ * ‖S.M‖ * ‖S.u₀‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹ := by
    have hMu : ‖S.M‖ * ‖S.u₀‖ ≤ 1 := by
      calc ‖S.M‖ * ‖S.u₀‖ ≤ 1 * 1 := mul_le_mul hM_le hu_le (norm_nonneg S.u₀) zero_le_one
        _ = 1 := one_mul 1
    calc ‖K‖ * ‖S.M‖ * ‖S.u₀‖ = ‖K‖ * (‖S.M‖ * ‖S.u₀‖) := by ring
      _ ≤ ‖K‖ * 1 := mul_le_mul_of_nonneg_left hMu (norm_nonneg K)
      _ = ‖K‖ := mul_one _
      _ ≤ Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹ := hK_norm
  have hrad_le : sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹) ≤
      sharpDataRadius (‖K‖ * ‖S.M‖ * ‖S.u₀‖) :=
    sharpDataRadius_anti (by positivity) hr_le
  have hGη : ‖S.G‖ * ‖η‖ < sharpDataRadius (‖K‖ * ‖S.M‖ * ‖S.u₀‖) / 2 := by
    calc ‖S.G‖ * ‖η‖
        ≤ maxWavenumber k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ :=
          mul_le_mul_of_nonneg_right hG_le (norm_nonneg η)
      _ < sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹) / 2 := hη_exact
      _ ≤ sharpDataRadius (‖K‖ * ‖S.M‖ * ‖S.u₀‖) / 2 :=
          div_le_div_of_nonneg_right hrad_le zero_le_two
  have hGη_lt1 : ‖S.G‖ * ‖η‖ < 1 := by
    have hsr_le1 : sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * (1 - α)⁻¹) ≤ 1 :=
      sharpDataRadius_le_one (by positivity)
    have hlt := (mul_le_mul_of_nonneg_right hG_le (norm_nonneg η)).trans_lt hη_exact
    linarith
  have hls : ∀ j : ι,
      ∀ᵐ x ∂((volume : Measure R3).restrict X),
        S.totalField η j x = totalWavefield3D (k j) (θ j) η (S.totalField η j) x := fun j => by
    have hLS : S.totalField η = S.u₀ + S.G η (S.totalField η) := S.lippmannSchwinger_eq hGη_lt1
    have hLSj : S.totalField η j =
        incidentPlaneWave (k j) (θ j) X +
          helmholtzVolumeOp (k j) hX hR hXsub η (S.totalField η j) := by
      have h := congrFun hLS j
      simpa [S, multiAngleHelmholtz3DSystem, multiAngleIncidentWave, multiAngleVolumeBilin_apply,
        helmholtzVolumeBilin_apply] using h
    have hadd := Lp.coeFn_add (incidentPlaneWave (k j) (θ j) X)
      (helmholtzVolumeOp (k j) hX hR hXsub η (S.totalField η j))
    rw [← hLSj] at hadd
    filter_upwards [hadd, incidentPlaneWave_coeFn (k j) (θ j) X,
      helmholtzVolumeOp_coeFn (k j) hX hR hXsub η (S.totalField η j)] with x hx1 hx2 hx3
    rw [hx1, Pi.add_apply, hx2, hx3]
    rfl
  refine ⟨?_, ?_, ?_, (S.inverseBornSeries_recovers_of_contrast_bound K hK_left hGη).tsum_eq,
    ?_, ?_, ?_⟩
  · intro j φ
    exact helmholtz_lippmannSchwinger_distributional_pde (k j) (hθ j) hR hXsub (hls j) φ
  · intro j x₀ hx₀
    exact helmholtz_totalWavefield3D_exterior (k j) (hθ j) hR hXsub η _ hx₀
  · intro j ω hω
    refine ⟨?_, tendsto_sommerfeld_radiation_3D (k j) hR hXsub η (S.totalField η j) hω⟩
    let C : ℝ := (k j) ^ 2 * (2 * R + |k j| * R ^ 2) * Real.sqrt (volume X).toReal /
      (4 * Real.pi) * ‖η‖ * ‖S.totalField η j‖
    have hlim_zero : Tendsto (fun r : ℝ => C * r⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul C
    refine squeeze_zero_norm' ?_ hlim_zero
    filter_upwards [eventually_ge_atTop (2 * R)] with r hr
    have hr_pos : 0 < r := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
    have hbd := norm_helmholtzVolumeRaw_sub_farField_le (k j) hR hXsub η (S.totalField η j) hω hr
    calc r * ‖helmholtzVolumeRaw (k j) η (S.totalField η j) (r • ω) -
            Complex.exp (Complex.I * (k j : ℂ) * (r : ℂ)) / (r : ℂ) *
              farFieldAmplitude3D (k j) η (S.totalField η j) ω‖
        ≤ r * ((k j) ^ 2 * (2 * R + |k j| * R ^ 2) * Real.sqrt (volume X).toReal /
            (4 * Real.pi * r ^ 2) * ‖η‖ * ‖S.totalField η j‖) :=
          mul_le_mul_of_nonneg_left hbd hr_pos.le
      _ = C * r⁻¹ := by
          dsimp only [C]
          field_simp [hr_pos.ne', Real.pi_pos.ne']
  · exact multiAngle_helmholtz3D_doublyTruncated_noisy_optimal_rate k θ hX Y hY hR hXsub hnorm
      hα0 hα1 hρ0 hρ1 hη
  · intro ξ
    exact tendsto_cgoScatteringTransform_eq_fourier hX hR hXsub hk₀ η_arb ξ hRL
  · intro η₁ hdata
    exact sylvester_uhlmann_global_uniqueness_3D hX hR hXsub hk₀ hRL hdata

end GrandCapstone

end MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
