/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MultiAngleDampedHelmholtzZeroHypND

/-!
# Classical Exterior Damped 3D Helmholtz PDE, Damped Outgoing Sommerfeld Radiation Condition &
Exterior `O(γ)` Limiting Absorption (`Step 46`)

Track A Central Spine **Step 46**: upgrades Steps 40–44's damped outgoing 3D Helmholtz scattering
model `(Δ + (k + i γ)²) u^s = -ω² (1_X η u)` from distributional PDE + far-field asymptotics to
full **classical pointwise exterior PDE**, **quantitative `O(e^{-γ (r - R)} / r²)` damped outgoing
Sommerfeld radiation**, and **quantitative `O(γ)` Limiting Absorption of exterior wavefields and
exterior radial derivatives** arbitrarily far beyond Born's radius!

## Main Results

1. **Classical Exterior Damped 3D Helmholtz PDE (`Section 1`):**
   - `dampedGreenScalar`, `dampedGreenH1`, `dampedGreenH1Deriv`, `dampedGreenFDeriv1`,
     `dampedGreenFDeriv2`, and `dampedHelmholtz_green3D_away_zero`: proves the exact pointwise
     classical PDE `Δ (dampedGreen3D (dampedHelmholtzAlpha k γ)) z + (k + i γ)² G(z) = 0` for
     every `z ≠ 0` and every `k, γ : ℝ`.
   - `dampedHelmholtz_volumeRaw_exterior`: differentiates `dampedHelmholtzVolumeRaw k γ ω η u`
     twice under the integral sign in the exterior `{x₀ : ‖x₀‖ > R}`, proving
     `Δ u^s(x₀) + (k + i γ)² u^s(x₀) = 0` for EVERY `k : ℝ`, `γ ≥ 0`, `ω : ℝ`, bounded measurable
     `X ⊆ closedBall 0 R`, `η`, `u`, and EVERY exterior point `‖x₀‖ > R`!

2. **Exact Radial Derivative & Quantitative `O(e^{-γ (r - R)} / r²)` Damped Sommerfeld Radiation
   (`Section 2`):**
   - `dampedGreen3DRadialDeriv`, `hasDerivAt_dampedGreen3D_radial`,
     `norm_dampedSommerfeldKernel_le`, and `hasDerivAt_dampedHelmholtzVolumeRaw_radial`: exact
     radial differentiation under the integral sign for all `r₀ > 2 R`, `‖ω_dir‖ = 1`, `γ ≥ 0`.
   - `norm_dampedRadialDeriv_sub_alpha_le`: sharp quantitative cancellation bound
     `‖∂_r u^s(r ω) + (γ - i k) u^s(r ω)‖ ≤ ω² ((|k| + γ) R + 1) e^{-γ (r - R)} √(vol X) / (π r²) *
       ‖η‖ * ‖u‖` for all `r > 2 R`.
   - `tendsto_damped_sommerfeld_radiation_3D`: literal weighted damped outgoing Sommerfeld
     radiation limit
     `lim_{r → ∞} r · e^{γ r} · (∂_r u^s(r ω) + (γ - i k) u^s(r ω)) = 0` for every `γ ≥ 0`
     (reducing identically to `tendsto_sommerfeld_radiation_3D` at `γ = 0, ω = k`!).

3. **Exact `O(γ)` Limiting Absorption of Exterior Wavefields & Exterior Radial Derivatives
   (`Section 3`):**
   - `norm_dampedHelmholtzVolumeRaw_sub_undamped_exterior_le` &
     `norm_dampedRadialDeriv_sub_undamped_le`: explicit `O(γ + ‖u_γ - u_0‖)` bounds at every
     exterior point `‖x‖ > R` and every exterior ray `(r, ω)` (`r > 2 R`, `‖ω‖ = 1`).
   - `tendsto_limiting_absorption_exterior_3D` &
     `tendsto_multiAngle_limiting_absorption_exterior_3D`: for EVERY arbitrarily strong
     non-resonant undamped 3D contrast `η_*` (**ZERO Born smallness!**), proves BOTH exterior
     wavefield convergence `u^s_γ(x) → u^s_0(x)` (`∀ ‖x‖ > R`) AND exterior radial-derivative
     convergence `∂_r u^s_γ(r ω) → ∂_r u^s_0(r ω)` (`∀ r > 2 R, ‖ω‖ = 1`) as `γ → 0⁺`!

4. **Upgraded `MultiAngleDampedHelmholtz3DFullPhysicalCert` (`Section 4`):**
   - Simultaneously certifies whole-space distributional damped PDE + classical exterior damped
     PDE + exact complex-wavenumber far-field limit + literal weighted damped outgoing Sommerfeld
     radiation across EVERY view `v : ι`, integrated directly into heterogeneous multi-angle
     damping-annealing continuation (`multiAngle_absorbing_dampingAnnealing_fullPhysical`)!
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Complex Filter Topology Set FourierTransform Metric _root_.InnerProductSpace
  Laplacian
open scoped ENNReal NNReal ComplexConjugate Pointwise RealInnerProductSpace SchwartzMap

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.FullyDiscreteStage2SensorArrayND
open MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND
open MathlibExt.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND
open MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND
open MathlibExt.Analysis.Scattering.SpatialArrayDampedHelmholtzZeroHypND
open MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND
open MathlibExt.Analysis.Scattering.MultiAngleDampedHelmholtzZeroHypND

namespace MathlibExt.Analysis.Scattering.DampedSommerfeldRadiation3DND

/-!
## Section 1: Classical Exterior Damped 3D Helmholtz PDE (`Δ u^s + (k + i γ)² u^s = 0`, `‖x₀‖ > R`)
-/

section ClassicalExteriorDampedPDE

private theorem isBoundedBilinearMap_csmul_clm_dsr :
    IsBoundedBilinearMap ℝ (fun p : ℂ × (R3 →L[ℝ] ℂ) => p.1 • p.2) :=
  { add_left := fun a₁ a₂ y => add_smul a₁ a₂ y
    smul_left := fun r a y => by ext v; simp [Complex.real_smul, mul_assoc]
    add_right := fun a y₁ y₂ => smul_add a y₁ y₂
    smul_right := fun r a y => by ext v; simp [Complex.real_smul, mul_left_comm]
    bound := ⟨1, zero_lt_one, fun a y => by rw [one_mul, norm_smul]⟩ }

private theorem hasFDerivAt_csmul_clm_dsr {f : R3 → ℂ} {f' : R3 →L[ℝ] ℂ}
    {g : R3 → (R3 →L[ℝ] ℂ)} {g' : R3 →L[ℝ] (R3 →L[ℝ] ℂ)} {x : R3}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y => f y • g y) (f x • g' + csmulRight f' (g x)) x := by
  have hcomp := (isBoundedBilinearMap_csmul_clm_dsr.hasFDerivAt (f x, g x)).comp x (hf.prodMk hg)
  have heq : (isBoundedBilinearMap_csmul_clm_dsr.deriv (f x, g x)).comp (f'.prod g') =
      f x • g' + csmulRight f' (g x) := by
    ext v w
    simp only [ContinuousLinearMap.comp_apply, IsBoundedBilinearMap.deriv_apply,
      ContinuousLinearMap.prod_apply, add_apply, smul_apply, csmulRight_apply]
  rw [heq] at hcomp
  exact hcomp

private def reconstructCLM_dsr (b : OrthonormalBasis (Fin 3) ℝ R3) :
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

private theorem reconstructCLM_dsr_apply_basis (b : OrthonormalBasis (Fin 3) ℝ R3)
    (c : Fin 3 → ℂ) (i : Fin 3) : reconstructCLM_dsr b c (b i) = c i := by
  change (∑ j : Fin 3, c j • innerCLM (b j)) (b i) = c i
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, innerCLM_apply_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, Complex.ofReal_one, mul_one]
  · intro j _ hji
    rw [b.orthonormal.2 hji, Complex.ofReal_zero, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private theorem reconstructCLM_dsr_eval (b : OrthonormalBasis (Fin 3) ℝ R3) (L : R3 →L[ℝ] ℂ) :
    reconstructCLM_dsr b (fun j => L (b j)) = L := by
  ext v
  change (∑ j : Fin 3, L (b j) • innerCLM (b j)) v = L v
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, innerCLM_apply_apply,
    smul_eq_mul]
  conv_rhs => rw [← b.sum_repr' v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Complex.real_smul, mul_comm]

/-- Radial profile `g_α(r) = exp (-α r) / (4 π r)` of the complex-wavenumber 3D Green's kernel. -/
def dampedGreenScalar (α : ℂ) (r : ℝ) : ℂ :=
  Complex.exp (-α * (r : ℂ)) / ((4 * Real.pi * r : ℝ) : ℂ)

/-- Divided first radial derivative `h_α(r) = g_α'(r) / r = (-α - r⁻¹) g_α(r) / r`. -/
def dampedGreenH1 (α : ℂ) (r : ℝ) : ℂ :=
  (-α - ((r : ℝ) : ℂ)⁻¹) * dampedGreenScalar α r * ((r : ℝ) : ℂ)⁻¹

/-- Radial derivative `h_α'(r) = (α² + 3 α r⁻¹ + 3 r⁻²) g_α(r) / r`. -/
def dampedGreenH1Deriv (α : ℂ) (r : ℝ) : ℂ :=
  (α ^ 2 + 3 * α * ((r : ℝ) : ℂ)⁻¹ + 3 * (((r ^ 2 : ℝ) : ℂ))⁻¹) *
    dampedGreenScalar α r * ((r : ℝ) : ℂ)⁻¹

theorem dampedGreen3D_eq_dampedGreenScalar (α : ℂ) (z : R3) :
    dampedGreen3D α z = dampedGreenScalar α ‖z‖ := rfl

/-- Exact 3D radial complex-wavenumber ODE identity:
`r h_α'(r) + 3 h_α(r) - α² g_α(r) = 0` for every `α : ℂ` and `r > 0`. -/
theorem radial_dampedGreen_identity (α : ℂ) {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * dampedGreenH1Deriv α r + 3 * dampedGreenH1 α r -
      α ^ 2 * dampedGreenScalar α r = 0 := by
  unfold dampedGreenH1Deriv dampedGreenH1
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  push_cast
  field_simp [hrC]
  ring

theorem hasDerivAt_dampedGreenScalar (α : ℂ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (dampedGreenScalar α) (dampedGreenH1 α r * (r : ℂ)) r := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have h4pi : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hnum : HasDerivAt (fun t : ℝ => Complex.exp (-α * (t : ℂ)))
      (Complex.exp (-α * (r : ℂ)) * (-α)) r := by
    have h1 : HasDerivAt (fun t : ℝ => -α * (t : ℂ)) (-α * 1) r :=
      (Complex.ofRealCLM.hasDerivAt).const_mul (-α)
    simpa only [mul_one] using h1.cexp
  have hden : HasDerivAt (fun t : ℝ => ((4 * Real.pi : ℝ) : ℂ) * (t : ℂ))
      (((4 * Real.pi : ℝ) : ℂ) * 1) r := (Complex.ofRealCLM.hasDerivAt).const_mul _
  have hdiv := hnum.div hden (mul_ne_zero h4pi hrC)
  have hfun : ((fun t : ℝ => Complex.exp (-α * (t : ℂ))) /
      fun t : ℝ => ((4 * Real.pi : ℝ) : ℂ) * (t : ℂ)) = dampedGreenScalar α := by
    ext t; simp [dampedGreenScalar]
  rw [hfun] at hdiv
  have hval :
      (Complex.exp (-α * (r : ℂ)) * (-α) * (((4 * Real.pi : ℝ) : ℂ) * (r : ℂ)) -
        Complex.exp (-α * (r : ℂ)) * (((4 * Real.pi : ℝ) : ℂ) * 1)) /
        (((4 * Real.pi : ℝ) : ℂ) * (r : ℂ)) ^ 2 =
      dampedGreenH1 α r * (r : ℂ) := by
    unfold dampedGreenH1 dampedGreenScalar
    push_cast
    field_simp [h4pi, hrC]
  rwa [hval] at hdiv

theorem hasDerivAt_dampedGreenH1 (α : ℂ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (dampedGreenH1 α) (dampedGreenH1Deriv α r) r := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hinv : HasDerivAt (fun t : ℝ => ((t : ℂ))⁻¹) (-((r : ℂ) ^ 2)⁻¹) r := by
    have h1 := (Complex.ofRealCLM.hasDerivAt (x := r)).inv hrC
    change HasDerivAt (fun t : ℝ => ((t : ℂ))⁻¹) _ r at h1
    convert h1 using 1
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]
    ring
  have hfac : HasDerivAt (fun t : ℝ => -α - ((t : ℂ))⁻¹) ((r : ℂ) ^ 2)⁻¹ r := by
    have h1 := (hasDerivAt_const r (-α)).sub hinv
    change HasDerivAt (fun t : ℝ => -α - ((t : ℂ))⁻¹) _ r at h1
    convert h1 using 1
    ring
  have hg := hasDerivAt_dampedGreenScalar α hr
  have hprod := (hfac.mul hg).mul hinv
  have hval :
      ((((r : ℂ) ^ 2)⁻¹ * dampedGreenScalar α r +
          (-α - (r : ℂ)⁻¹) * (dampedGreenH1 α r * (r : ℂ))) * (r : ℂ)⁻¹ +
        (-α - (r : ℂ)⁻¹) * dampedGreenScalar α r * -((r : ℂ) ^ 2)⁻¹) =
      dampedGreenH1Deriv α r := by
    unfold dampedGreenH1Deriv dampedGreenH1
    push_cast
    field_simp [hrC]
    ring
  change HasDerivAt (dampedGreenH1 α) _ r at hprod
  simp only [Pi.mul_apply] at hprod
  rwa [hval] at hprod

/-- Explicit first Fréchet derivative of `dampedGreen3D α` at `z ≠ 0`. -/
def dampedGreenFDeriv1 (α : ℂ) (z : R3) : R3 →L[ℝ] ℂ :=
  dampedGreenH1 α ‖z‖ • innerCLM z

/-- Explicit second Fréchet derivative of `dampedGreen3D α` at `z ≠ 0`. -/
def dampedGreenFDeriv2 (α : ℂ) (z : R3) : R3 →L[ℝ] (R3 →L[ℝ] ℂ) :=
  dampedGreenH1 α ‖z‖ • innerCLM +
    csmulRight ((dampedGreenH1Deriv α ‖z‖ * ((‖z‖ : ℝ) : ℂ)⁻¹) • innerCLM z) (innerCLM z)

theorem hasFDerivAt_dampedGreen3D (α : ℂ) {z : R3} (hz : z ≠ 0) :
    HasFDerivAt (dampedGreen3D α) (dampedGreenFDeriv1 α z) z := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h1 := (hasDerivAt_dampedGreenScalar α hpos).hasFDerivAt.comp z (hasFDerivAt_norm_R3 hz)
  change HasFDerivAt (dampedGreen3D α) _ z at h1
  convert h1 using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.toSpanSingleton_apply,
    innerSL_apply_apply, dampedGreenFDeriv1, innerCLM_apply_apply, Complex.real_smul, smul_eq_mul]
  have hzC : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  push_cast
  field_simp [hzC]

theorem hasFDerivAt_dampedGreenFDeriv1 (α : ℂ) {z : R3} (hz : z ≠ 0) :
    HasFDerivAt (dampedGreenFDeriv1 α) (dampedGreenFDeriv2 α z) z := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hc : HasFDerivAt (fun x : R3 => dampedGreenH1 α ‖x‖)
      ((dampedGreenH1Deriv α ‖z‖ * ((‖z‖ : ℝ) : ℂ)⁻¹) • innerCLM z) z := by
    have h1 := (hasDerivAt_dampedGreenH1 α hpos).hasFDerivAt.comp z (hasFDerivAt_norm_R3 hz)
    change HasFDerivAt (fun x : R3 => dampedGreenH1 α ‖x‖) _ z at h1
    convert h1 using 1
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, innerCLM_apply_apply,
      Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  exact hasFDerivAt_csmul_clm_dsr hc innerCLM.hasFDerivAt

/-- Symmetry of the Hessian `dampedGreenFDeriv2 α z v w = dampedGreenFDeriv2 α z w v`. -/
theorem dampedGreenFDeriv2_symm (α : ℂ) (z v w : R3) :
    dampedGreenFDeriv2 α z v w = dampedGreenFDeriv2 α z w v := by
  unfold dampedGreenFDeriv2
  simp only [add_apply, smul_apply, csmulRight_apply, innerCLM_apply_apply, smul_eq_mul,
    real_inner_comm v w]
  ring

/-- Trace of `dampedGreenFDeriv2 α z` over any orthonormal basis equals `α² * dampedGreen3D α z`
for every `α : ℂ` and `z ≠ 0`. -/
theorem trace_dampedGreenFDeriv2 (α : ℂ) (b : OrthonormalBasis (Fin 3) ℝ R3) {z : R3}
    (hz : z ≠ 0) :
    ∑ j : Fin 3, dampedGreenFDeriv2 α z (b j) (b j) = α ^ 2 * dampedGreen3D α z := by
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
      dampedGreenFDeriv2 α z (b j) (b j) =
        dampedGreenH1 α ‖z‖ + (dampedGreenH1Deriv α ‖z‖ * (‖z‖ : ℂ)⁻¹) * (⟪z, b j⟫ : ℂ) ^ 2 := by
    intro j
    unfold dampedGreenFDeriv2
    simp only [add_apply, smul_apply, csmulRight_apply, innerCLM_apply_apply, smul_eq_mul, hdiag j,
      mul_one]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum, hnorm_sum]
  have hode := radial_dampedGreen_identity α hpos
  have hsimp : (3 : ℂ) * dampedGreenH1 α ‖z‖ +
      dampedGreenH1Deriv α ‖z‖ * (‖z‖ : ℂ)⁻¹ * (‖z‖ : ℂ) ^ 2 =
      (‖z‖ : ℂ) * dampedGreenH1Deriv α ‖z‖ + 3 * dampedGreenH1 α ‖z‖ := by
    field_simp [hzC]
    ring
  rw [hsimp, dampedGreen3D_eq_dampedGreenScalar]
  linear_combination hode

/-- **Literal Classical 3D Damped Helmholtz PDE for `dampedGreen3D` Away from `0`:**
`Δ (dampedGreen3D (dampedHelmholtzAlpha k γ)) z + (k + i γ)² G(z) = 0` for EVERY `z ≠ 0` and
EVERY `k, γ : ℝ`. -/
theorem dampedHelmholtz_green3D_away_zero (k γ : ℝ) {z : R3} (hz : z ≠ 0) :
    Δ (dampedGreen3D (dampedHelmholtzAlpha k γ)) z +
      ((k : ℂ) + Complex.I * (γ : ℂ)) ^ 2 * dampedGreen3D (dampedHelmholtzAlpha k γ) z = 0 := by
  set α : ℂ := dampedHelmholtzAlpha k γ
  have hnhds : {x : R3 | x ≠ 0} ∈ 𝓝 z := isOpen_ne.mem_nhds hz
  have hfderiv_ev : fderiv ℝ (dampedGreen3D α) =ᶠ[𝓝 z] dampedGreenFDeriv1 α := by
    filter_upwards [hnhds] with x hx
    exact (hasFDerivAt_dampedGreen3D α hx).fderiv
  have hf2 : fderiv ℝ (fderiv ℝ (dampedGreen3D α)) z = dampedGreenFDeriv2 α z := by
    rw [hfderiv_ev.fderiv_eq]
    exact (hasFDerivAt_dampedGreenFDeriv1 α hz).fderiv
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hf2]
  rw [trace_dampedGreenFDeriv2 α (EuclideanSpace.basisFun (Fin 3) ℝ) hz]
  have hsq : α ^ 2 + ((k : ℂ) + Complex.I * (γ : ℂ)) ^ 2 = 0 := by
    dsimp only [α, dampedHelmholtzAlpha]
    ring_nf
    simp only [Complex.I_sq]
    ring
  linear_combination hsq * dampedGreen3D α z

theorem norm_dampedGreenScalar_le {α : ℂ} (hα : 0 ≤ α.re) {r δ : ℝ} (hδ : 0 < δ) (hr : δ ≤ r) :
    ‖dampedGreenScalar α r‖ ≤ Real.exp (-α.re * δ) * (4 * Real.pi * δ)⁻¹ := by
  have hr_pos : 0 < r := lt_of_lt_of_le hδ hr
  unfold dampedGreenScalar
  rw [norm_div, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 4 * Real.pi * r), div_eq_mul_inv]
  have hre : (-α * (r : ℂ)).re = -α.re * r := by
    rw [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, neg_mul]
  rw [hre]
  have hexp : Real.exp (-α.re * r) ≤ Real.exp (-α.re * δ) :=
    Real.exp_le_exp.mpr (by nlinarith only [hα, hr])
  have hinv : (4 * Real.pi * r)⁻¹ ≤ (4 * Real.pi * δ)⁻¹ :=
    inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos])
  exact mul_le_mul hexp hinv (by positivity) (Real.exp_pos _).le

theorem norm_dampedGreenScalar_le_inv {α : ℂ} (hα : 0 ≤ α.re) {r δ : ℝ} (hδ : 0 < δ)
    (hr : δ ≤ r) :
    ‖dampedGreenScalar α r‖ ≤ (4 * Real.pi * δ)⁻¹ := by
  have hexp : Real.exp (-α.re * δ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith only [hα, hδ])
  calc ‖dampedGreenScalar α r‖
      ≤ Real.exp (-α.re * δ) * (4 * Real.pi * δ)⁻¹ := norm_dampedGreenScalar_le hα hδ hr
    _ ≤ 1 * (4 * Real.pi * δ)⁻¹ := mul_le_mul_of_nonneg_right hexp (by positivity)
    _ = (4 * Real.pi * δ)⁻¹ := one_mul _

theorem norm_dampedGreenFDeriv1_le {α : ℂ} (hα : 0 ≤ α.re) {z : R3} {δ : ℝ} (hδ : 0 < δ)
    (hz : δ ≤ ‖z‖) :
    ‖dampedGreenFDeriv1 α z‖ ≤ (4 * Real.pi * δ)⁻¹ * (‖α‖ + δ⁻¹) := by
  have hr_pos : 0 < ‖z‖ := lt_of_lt_of_le hδ hz
  unfold dampedGreenFDeriv1 dampedGreenH1
  rw [norm_smul]
  have h1 : ‖-α - ((‖z‖ : ℝ) : ℂ)⁻¹‖ ≤ ‖α‖ + δ⁻¹ := by
    have hinv : ‖z‖⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hz
    calc ‖-α - ((‖z‖ : ℝ) : ℂ)⁻¹‖
        ≤ ‖-α‖ + ‖((‖z‖ : ℝ) : ℂ)⁻¹‖ := norm_sub_le _ _
      _ = ‖α‖ + ‖z‖⁻¹ := by
          rw [norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
      _ ≤ ‖α‖ + δ⁻¹ := by gcongr
  have h2 : ‖dampedGreenScalar α ‖z‖‖ ≤ (4 * Real.pi * δ)⁻¹ :=
    norm_dampedGreenScalar_le_inv hα hδ hz
  have h3 : ‖((‖z‖ : ℝ) : ℂ)⁻¹‖ * ‖innerCLM z‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
    calc ‖z‖⁻¹ * ‖innerCLM z‖ ≤ ‖z‖⁻¹ * ‖z‖ :=
          mul_le_mul_of_nonneg_left (norm_innerCLM_apply_le z) (inv_nonneg.mpr hr_pos.le)
      _ = 1 := inv_mul_cancel₀ hr_pos.ne'
  rw [norm_mul, norm_mul, mul_assoc]
  calc ‖-α - ((‖z‖ : ℝ) : ℂ)⁻¹‖ * ‖dampedGreenScalar α ‖z‖‖ *
          (‖((‖z‖ : ℝ) : ℂ)⁻¹‖ * ‖innerCLM z‖)
      ≤ (‖α‖ + δ⁻¹) * (4 * Real.pi * δ)⁻¹ * 1 := by gcongr
    _ = (4 * Real.pi * δ)⁻¹ * (‖α‖ + δ⁻¹) := by ring

theorem norm_dampedGreenFDeriv2_le {α : ℂ} (hα : 0 ≤ α.re) {z : R3} {δ : ℝ} (hδ : 0 < δ)
    (hz : δ ≤ ‖z‖) :
    ‖dampedGreenFDeriv2 α z‖ ≤
      (4 * Real.pi * δ)⁻¹ * (‖α‖ ^ 2 + 4 * ‖α‖ * δ⁻¹ + 4 * δ⁻¹ ^ 2) := by
  have hr_pos : 0 < ‖z‖ := lt_of_lt_of_le hδ hz
  have hinv_le : ‖z‖⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hz
  have hgs : ‖dampedGreenScalar α ‖z‖‖ ≤ (4 * Real.pi * δ)⁻¹ :=
    norm_dampedGreenScalar_le_inv hα hδ hz
  have hh1 : ‖dampedGreenH1 α ‖z‖‖ ≤ (4 * Real.pi * δ)⁻¹ * (‖α‖ * δ⁻¹ + δ⁻¹ ^ 2) := by
    unfold dampedGreenH1
    have ha : ‖-α - ((‖z‖ : ℝ) : ℂ)⁻¹‖ ≤ ‖α‖ + δ⁻¹ := by
      calc ‖-α - ((‖z‖ : ℝ) : ℂ)⁻¹‖
          ≤ ‖-α‖ + ‖((‖z‖ : ℝ) : ℂ)⁻¹‖ := norm_sub_le _ _
        _ = ‖α‖ + ‖z‖⁻¹ := by
            rw [norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
        _ ≤ ‖α‖ + δ⁻¹ := by gcongr
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
    calc ‖-α - ((‖z‖ : ℝ) : ℂ)⁻¹‖ * ‖dampedGreenScalar α ‖z‖‖ * ‖z‖⁻¹
        ≤ (‖α‖ + δ⁻¹) * (4 * Real.pi * δ)⁻¹ * δ⁻¹ := by gcongr
      _ = (4 * Real.pi * δ)⁻¹ * (‖α‖ * δ⁻¹ + δ⁻¹ ^ 2) := by ring
  have hh1d : ‖dampedGreenH1Deriv α ‖z‖‖ * ‖z‖ ≤
      (4 * Real.pi * δ)⁻¹ * (‖α‖ ^ 2 + 3 * ‖α‖ * δ⁻¹ + 3 * δ⁻¹ ^ 2) := by
    unfold dampedGreenH1Deriv
    have hb : ‖α ^ 2 + 3 * α * ((‖z‖ : ℝ) : ℂ)⁻¹ + 3 * (((‖z‖ ^ 2 : ℝ) : ℂ))⁻¹‖ ≤
        ‖α‖ ^ 2 + 3 * ‖α‖ * δ⁻¹ + 3 * δ⁻¹ ^ 2 := by
      have hadd1 := norm_add_le (α ^ 2) (3 * α * ((‖z‖ : ℝ) : ℂ)⁻¹)
      calc ‖α ^ 2 + 3 * α * ((‖z‖ : ℝ) : ℂ)⁻¹ + 3 * (((‖z‖ ^ 2 : ℝ) : ℂ))⁻¹‖
          ≤ ‖α ^ 2 + 3 * α * ((‖z‖ : ℝ) : ℂ)⁻¹‖ + ‖3 * (((‖z‖ ^ 2 : ℝ) : ℂ))⁻¹‖ :=
            norm_add_le _ _
        _ ≤ (‖α ^ 2‖ + ‖3 * α * ((‖z‖ : ℝ) : ℂ)⁻¹‖) + ‖3 * (((‖z‖ ^ 2 : ℝ) : ℂ))⁻¹‖ := by
            gcongr
        _ = ‖α‖ ^ 2 + 3 * ‖α‖ * ‖z‖⁻¹ + 3 * (‖z‖⁻¹) ^ 2 := by
            rw [norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_inv,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos, norm_inv,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hr_pos), inv_pow]
        _ ≤ ‖α‖ ^ 2 + 3 * ‖α‖ * δ⁻¹ + 3 * δ⁻¹ ^ 2 := by gcongr
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
      mul_assoc, mul_assoc, inv_mul_cancel₀ hr_pos.ne', mul_one]
    calc ‖α ^ 2 + 3 * α * ((‖z‖ : ℝ) : ℂ)⁻¹ + 3 * (((‖z‖ ^ 2 : ℝ) : ℂ))⁻¹‖ *
            ‖dampedGreenScalar α ‖z‖‖
        ≤ (‖α‖ ^ 2 + 3 * ‖α‖ * δ⁻¹ + 3 * δ⁻¹ ^ 2) * (4 * Real.pi * δ)⁻¹ := by gcongr
      _ = (4 * Real.pi * δ)⁻¹ * (‖α‖ ^ 2 + 3 * ‖α‖ * δ⁻¹ + 3 * δ⁻¹ ^ 2) := by ring
  unfold dampedGreenFDeriv2
  have hterm1 : ‖dampedGreenH1 α ‖z‖ • innerCLM‖ ≤
      (4 * Real.pi * δ)⁻¹ * (‖α‖ * δ⁻¹ + δ⁻¹ ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [smul_apply, norm_smul]
    exact mul_le_mul hh1 (norm_innerCLM_apply_le v) (norm_nonneg _) (by positivity)
  have hterm2 :
      ‖csmulRight ((dampedGreenH1Deriv α ‖z‖ * ((‖z‖ : ℝ) : ℂ)⁻¹) • innerCLM z) (innerCLM z)‖ ≤
        (4 * Real.pi * δ)⁻¹ * (‖α‖ ^ 2 + 3 * ‖α‖ * δ⁻¹ + 3 * δ⁻¹ ^ 2) := by
    refine (norm_csmulRight_le _ _).trans ?_
    rw [norm_smul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
    calc ‖dampedGreenH1Deriv α ‖z‖‖ * ‖z‖⁻¹ * ‖innerCLM z‖ * ‖innerCLM z‖
        ≤ ‖dampedGreenH1Deriv α ‖z‖‖ * ‖z‖⁻¹ * ‖z‖ * ‖z‖ := by
          gcongr
          · exact norm_innerCLM_apply_le z
          · exact norm_innerCLM_apply_le z
      _ = ‖dampedGreenH1Deriv α ‖z‖‖ * ‖z‖ := by
          rw [mul_assoc ‖dampedGreenH1Deriv α ‖z‖‖, inv_mul_cancel₀ hr_pos.ne', mul_one]
      _ ≤ (4 * Real.pi * δ)⁻¹ * (‖α‖ ^ 2 + 3 * ‖α‖ * δ⁻¹ + 3 * δ⁻¹ ^ 2) := hh1d
  calc ‖dampedGreenH1 α ‖z‖ • innerCLM +
          csmulRight ((dampedGreenH1Deriv α ‖z‖ * ((‖z‖ : ℝ) : ℂ)⁻¹) • innerCLM z) (innerCLM z)‖
      ≤ ‖dampedGreenH1 α ‖z‖ • innerCLM‖ +
          ‖csmulRight ((dampedGreenH1Deriv α ‖z‖ * ((‖z‖ : ℝ) : ℂ)⁻¹) • innerCLM z) (innerCLM z)‖ :=
        ContinuousLinearMap.opNorm_add_le _ _
    _ ≤ (4 * Real.pi * δ)⁻¹ * (‖α‖ * δ⁻¹ + δ⁻¹ ^ 2) +
          (4 * Real.pi * δ)⁻¹ * (‖α‖ ^ 2 + 3 * ‖α‖ * δ⁻¹ + 3 * δ⁻¹ ^ 2) :=
        add_le_add hterm1 hterm2
    _ = (4 * Real.pi * δ)⁻¹ * (‖α‖ ^ 2 + 4 * ‖α‖ * δ⁻¹ + 4 * δ⁻¹ ^ 2) := by ring

private theorem continuousOn_dampedGreenFDeriv1 (α : ℂ) :
    ContinuousOn (dampedGreenFDeriv1 α) {z : R3 | z ≠ 0} := fun _ hz =>
  (hasFDerivAt_dampedGreenFDeriv1 α hz).continuousAt.continuousWithinAt

private theorem continuousOn_dampedGreenFDeriv2_apply (α : ℂ) (v : R3) :
    ContinuousOn (fun z : R3 => dampedGreenFDeriv2 α z v) {z : R3 | z ≠ 0} := by
  intro z hz
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnorm_c : ContinuousAt (fun x : R3 => ‖x‖) z := continuous_norm.continuousAt
  have hgs_c : ContinuousAt (fun x : R3 => dampedGreenScalar α ‖x‖) z :=
    (hasFDerivAt_dampedGreen3D α hz).continuousAt
  have hh1_c : ContinuousAt (fun x : R3 => dampedGreenH1 α ‖x‖) z :=
    ((hasDerivAt_dampedGreenH1 α hpos).continuousAt).comp hnorm_c
  have hinv_c : ContinuousAt (fun x : R3 => ((‖x‖ : ℝ) : ℂ)⁻¹) z :=
    (Complex.continuous_ofReal.continuousAt.comp hnorm_c).inv₀
      (Complex.ofReal_ne_zero.mpr hpos.ne')
  have hinv2_c : ContinuousAt (fun x : R3 => (((‖x‖ ^ 2 : ℝ) : ℂ))⁻¹) z :=
    (Complex.continuous_ofReal.continuousAt.comp (hnorm_c.pow 2)).inv₀
      (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hpos).ne')
  have hh1d_c : ContinuousAt (fun x : R3 => dampedGreenH1Deriv α ‖x‖) z := by
    unfold dampedGreenH1Deriv
    exact (((continuousAt_const.add (continuousAt_const.mul hinv_c)).add
      (continuousAt_const.mul hinv2_c)).mul hgs_c).mul hinv_c
  have hinner_c : ContinuousAt (fun x : R3 => (⟪x, v⟫ : ℂ)) z :=
    Complex.continuous_ofReal.continuousAt.comp
      (continuous_id.inner continuous_const).continuousAt
  have h1 : ContinuousAt (fun x : R3 => dampedGreenH1 α ‖x‖ • innerCLM v) z :=
    hh1_c.smul continuousAt_const
  have h2 : ContinuousAt (fun x : R3 =>
      (dampedGreenH1Deriv α ‖x‖ * ((‖x‖ : ℝ) : ℂ)⁻¹ * (⟪x, v⟫ : ℂ)) • innerCLM x) z :=
    ((hh1d_c.mul hinv_c).mul hinner_c).smul innerCLM.continuous.continuousAt
  have heq : (fun x : R3 => dampedGreenFDeriv2 α x v) =
      fun x : R3 => dampedGreenH1 α ‖x‖ • innerCLM v +
        (dampedGreenH1Deriv α ‖x‖ * ((‖x‖ : ℝ) : ℂ)⁻¹ * (⟪x, v⟫ : ℂ)) • innerCLM x := by
    ext x w
    unfold dampedGreenFDeriv2
    simp only [add_apply, smul_apply, csmulRight_apply, innerCLM_apply_apply, smul_eq_mul]
  rw [heq]
  exact (h1.add h2).continuousWithinAt

private theorem hasFDerivAt_dampedHelmholtzVolumeRaw_exterior (k : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (ω : ℝ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ} (_hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (u : LInfR3 X)
    {x : R3} (hx : R < ‖x‖) :
    HasFDerivAt (dampedHelmholtzVolumeRaw k γ ω η u)
      (((ω ^ 2 : ℝ) : ℂ) •
        ∫ y in X, ((η : L2R 3) y * u y) •
          dampedGreenFDeriv1 (dampedHelmholtzAlpha k γ) (x - y)) x := by
  set α : ℂ := dampedHelmholtzAlpha k γ
  have hα_re : 0 ≤ α.re := by dsimp only [α]; rw [dampedHelmholtzAlpha_re]; exact hγ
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
  let F : R3 → R3 → ℂ := fun x' y => dampedGreen3D α (x' - y) * ((η : L2R 3) y * u y)
  let F' : R3 → R3 → (R3 →L[ℝ] ℂ) := fun x' y =>
    ((η : L2R 3) y * u y) • dampedGreenFDeriv1 α (x' - y)
  have hF_meas : ∀ᶠ x' in 𝓝 x, AEStronglyMeasurable (F x') μX :=
    Eventually.of_forall fun x' =>
      ((measurable_dampedGreen3D α).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hρ_int.aestronglyMeasurable
  have hF_int : Integrable (F x) μX := by
    refine (hρ_int.norm.const_mul (4 * Real.pi * δ)⁻¹).mono' (hF_meas.self_of_nhds) ?_
    filter_upwards [ae_restrict_mem hX] with y hy
    dsimp only [F]
    rw [norm_mul, dampedGreen3D_eq_dampedGreenScalar]
    exact mul_le_mul_of_nonneg_right
      (norm_dampedGreenScalar_le_inv hα_re hδ (hdist x (Metric.mem_ball_self hδ) y hy))
      (norm_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F' x) μX := by
    have hg1 : AEStronglyMeasurable (fun y : R3 => dampedGreenFDeriv1 α (x - y)) μX := by
      have hsub : MapsTo (fun y : R3 => x - y) X {z : R3 | z ≠ 0} := fun y hy h0 => by
        dsimp only at h0
        have hle := hdist x (Metric.mem_ball_self hδ) y hy
        rw [h0, norm_zero] at hle; linarith
      exact ((continuousOn_dampedGreenFDeriv1 α).comp
        (continuous_const.sub continuous_id).continuousOn hsub).aestronglyMeasurable hX
    exact hρ_int.aestronglyMeasurable.smul hg1
  have hbound : ∀ᵐ y ∂μX, ∀ x' ∈ Metric.ball x δ,
      ‖F' x' y‖ ≤ ((4 * Real.pi * δ)⁻¹ * (‖α‖ + δ⁻¹)) * ‖(η : L2R 3) y * u y‖ := by
    filter_upwards [ae_restrict_mem hX] with y hy x' hx'
    dsimp only [F']
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (norm_dampedGreenFDeriv1_le hα_re hδ (hdist x' hx' y hy)) (norm_nonneg _)
  have hdiff : ∀ᵐ y ∂μX, ∀ x' ∈ Metric.ball x δ, HasFDerivAt (F · y) (F' x' y) x' := by
    filter_upwards [ae_restrict_mem hX] with y hy x' hx'
    have hne : x' - y ≠ 0 := fun h0 => by
      have hle := hdist x' hx' y hy
      rw [h0, norm_zero] at hle; linarith
    have hG := (hasFDerivAt_dampedGreen3D α hne).comp x' ((hasFDerivAt_id x').sub_const y)
    have hmul := hG.mul_const ((η : L2R 3) y * u y)
    rw [ContinuousLinearMap.comp_id] at hmul
    exact hmul
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x hδ)
    hF_meas hF_int hF'_meas hbound (hρ_int.norm.const_mul _) hdiff
  exact hmain.const_smul ((ω ^ 2 : ℝ) : ℂ)

private theorem hasFDerivAt_dampedHelmholtzVolumeRaw_fderiv_exterior (k : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (ω : ℝ) (b : OrthonormalBasis (Fin 3) ℝ R3) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) {x₀ : R3} (hx₀ : R < ‖x₀‖) :
    HasFDerivAt (fderiv ℝ (dampedHelmholtzVolumeRaw k γ ω η u))
      ((reconstructCLM_dsr b).comp (ContinuousLinearMap.pi fun j : Fin 3 =>
        ((ω ^ 2 : ℝ) : ℂ) •
          ∫ y in X, ((η : L2R 3) y * u y) •
            dampedGreenFDeriv2 (dampedHelmholtzAlpha k γ) (x₀ - y) (b j))) x₀ := by
  set α : ℂ := dampedHelmholtzAlpha k γ
  have hα_re : 0 ≤ α.re := by dsimp only [α]; rw [dampedHelmholtzAlpha_re]; exact hγ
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
  set C2 : ℝ := (4 * Real.pi * δ)⁻¹ * (‖α‖ ^ 2 + 4 * ‖α‖ * δ⁻¹ + 4 * δ⁻¹ ^ 2)
  have hcoord : ∀ j : Fin 3,
      HasFDerivAt (fun x : R3 => fderiv ℝ (dampedHelmholtzVolumeRaw k γ ω η u) x (b j))
        (((ω ^ 2 : ℝ) : ℂ) •
          ∫ y in X, ((η : L2R 3) y * u y) • dampedGreenFDeriv2 α (x₀ - y) (b j)) x₀ := by
    intro j
    let G : R3 → R3 → ℂ := fun x y => ((η : L2R 3) y * u y) * dampedGreenFDeriv1 α (x - y) (b j)
    let G' : R3 → R3 → (R3 →L[ℝ] ℂ) := fun x y =>
      ((η : L2R 3) y * u y) • dampedGreenFDeriv2 α (x - y) (b j)
    have hG_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (G x) μX := by
      filter_upwards [Metric.ball_mem_nhds x₀ hδ] with x hx
      have hsub : MapsTo (fun y : R3 => x - y) X {z : R3 | z ≠ 0} := fun y hy h0 => by
        dsimp only at h0
        have hle := hdist x hx y hy; rw [h0, norm_zero] at hle; linarith
      have hg1_cont : ContinuousOn (fun y : R3 => dampedGreenFDeriv1 α (x - y) (b j)) X :=
        (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp_continuousOn
          ((continuousOn_dampedGreenFDeriv1 α).comp
            (continuous_const.sub continuous_id).continuousOn hsub)
      exact hρ_int.aestronglyMeasurable.mul (hg1_cont.aestronglyMeasurable hX)
    have hG_int : Integrable (G x₀) μX := by
      refine (hρ_int.norm.const_mul ((4 * Real.pi * δ)⁻¹ * (‖α‖ + δ⁻¹))).mono'
        (hG_meas.self_of_nhds) ?_
      filter_upwards [ae_restrict_mem hX] with y hy
      dsimp only [G]
      rw [norm_mul, mul_comm]
      have h1 : ‖dampedGreenFDeriv1 α (x₀ - y) (b j)‖ ≤ (4 * Real.pi * δ)⁻¹ * (‖α‖ + δ⁻¹) := by
        calc ‖dampedGreenFDeriv1 α (x₀ - y) (b j)‖
            ≤ ‖dampedGreenFDeriv1 α (x₀ - y)‖ * ‖b j‖ :=
              (dampedGreenFDeriv1 α (x₀ - y)).le_opNorm (b j)
          _ = ‖dampedGreenFDeriv1 α (x₀ - y)‖ := by rw [b.orthonormal.1 j, mul_one]
          _ ≤ (4 * Real.pi * δ)⁻¹ * (‖α‖ + δ⁻¹) :=
              norm_dampedGreenFDeriv1_le hα_re hδ (hdist x₀ (Metric.mem_ball_self hδ) y hy)
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have hG'_meas : AEStronglyMeasurable (G' x₀) μX := by
      have hsub : MapsTo (fun y : R3 => x₀ - y) X {z : R3 | z ≠ 0} := fun y hy h0 => by
        dsimp only at h0
        have hle := hdist x₀ (Metric.mem_ball_self hδ) y hy; rw [h0, norm_zero] at hle; linarith
      exact hρ_int.aestronglyMeasurable.smul
        (((continuousOn_dampedGreenFDeriv2_apply α (b j)).comp
          (continuous_const.sub continuous_id).continuousOn hsub).aestronglyMeasurable hX)
    have hG'_bound : ∀ᵐ y ∂μX, ∀ x ∈ Metric.ball x₀ δ,
        ‖G' x y‖ ≤ C2 * ‖(η : L2R 3) y * u y‖ := by
      filter_upwards [ae_restrict_mem hX] with y hy x hx
      dsimp only [G', C2]
      rw [norm_smul, mul_comm]
      have h2 : ‖dampedGreenFDeriv2 α (x - y) (b j)‖ ≤
          (4 * Real.pi * δ)⁻¹ * (‖α‖ ^ 2 + 4 * ‖α‖ * δ⁻¹ + 4 * δ⁻¹ ^ 2) := by
        calc ‖dampedGreenFDeriv2 α (x - y) (b j)‖
            ≤ ‖dampedGreenFDeriv2 α (x - y)‖ * ‖b j‖ :=
              (dampedGreenFDeriv2 α (x - y)).le_opNorm (b j)
          _ = ‖dampedGreenFDeriv2 α (x - y)‖ := by rw [b.orthonormal.1 j, mul_one]
          _ ≤ (4 * Real.pi * δ)⁻¹ * (‖α‖ ^ 2 + 4 * ‖α‖ * δ⁻¹ + 4 * δ⁻¹ ^ 2) :=
              norm_dampedGreenFDeriv2_le hα_re hδ (hdist x hx y hy)
      exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    have hG_diff : ∀ᵐ y ∂μX, ∀ x ∈ Metric.ball x₀ δ, HasFDerivAt (G · y) (G' x y) x := by
      filter_upwards [ae_restrict_mem hX] with y hy x hx
      have hne : x - y ≠ 0 := fun h0 => by
        have hle := hdist x hx y hy; rw [h0, norm_zero] at hle; linarith
      have h1 := ((ContinuousLinearMap.apply ℝ ℂ (b j)).hasFDerivAt.comp x
        ((hasFDerivAt_dampedGreenFDeriv1 α hne).comp x ((hasFDerivAt_id x).sub_const y)))
      have heq_d : (ContinuousLinearMap.apply ℝ ℂ (b j)).comp
          ((dampedGreenFDeriv2 α (x - y)).comp (ContinuousLinearMap.id ℝ R3)) =
          dampedGreenFDeriv2 α (x - y) (b j) := by
        ext w
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
          ContinuousLinearMap.id_apply]
        exact dampedGreenFDeriv2_symm α (x - y) w (b j)
      rw [heq_d] at h1
      exact h1.const_mul ((η : L2R 3) y * u y)
    have hmain := (hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ hδ)
      hG_meas hG_int hG'_meas hG'_bound (hρ_int.norm.const_mul C2) hG_diff).const_smul
      ((ω ^ 2 : ℝ) : ℂ)
    refine hmain.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds x₀ hδ] with x hx
    rw [(hasFDerivAt_dampedHelmholtzVolumeRaw_exterior k hγ ω hR hXsub η u (hball_out x hx)).fderiv]
    have hF1_int :
        Integrable (fun y : R3 => ((η : L2R 3) y * u y) • dampedGreenFDeriv1 α (x - y)) μX := by
      have hsub : MapsTo (fun y : R3 => x - y) X {z : R3 | z ≠ 0} := fun y hy h0 => by
        dsimp only at h0
        have hle := hdist x hx y hy; rw [h0, norm_zero] at hle; linarith
      refine (hρ_int.norm.const_mul ((4 * Real.pi * δ)⁻¹ * (‖α‖ + δ⁻¹))).mono'
        (hρ_int.aestronglyMeasurable.smul
          (((continuousOn_dampedGreenFDeriv1 α).comp
            (continuous_const.sub continuous_id).continuousOn hsub).aestronglyMeasurable hX)) ?_
      filter_upwards [ae_restrict_mem hX] with y hy
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (norm_dampedGreenFDeriv1_le hα_re hδ (hdist x hx y hy)) (norm_nonneg _)
    change (((ω ^ 2 : ℝ) : ℂ) •
        ∫ y in X, ((η : L2R 3) y * u y) • dampedGreenFDeriv1 α (x - y)) (b j) =
      ((ω ^ 2 : ℝ) : ℂ) • ∫ y in X, G x y
    rw [smul_apply, ContinuousLinearMap.integral_apply hF1_int (b j)]
    rfl
  have hpi :
      HasFDerivAt
        (fun x : R3 => fun j : Fin 3 => fderiv ℝ (dampedHelmholtzVolumeRaw k γ ω η u) x (b j))
        (ContinuousLinearMap.pi fun j : Fin 3 =>
          ((ω ^ 2 : ℝ) : ℂ) •
            ∫ y in X, ((η : L2R 3) y * u y) • dampedGreenFDeriv2 α (x₀ - y) (b j)) x₀ :=
    hasFDerivAt_pi.mpr hcoord
  have hrec := (reconstructCLM_dsr b).hasFDerivAt.comp x₀ hpi
  have hfun_eq : ((reconstructCLM_dsr b) ∘
      fun x : R3 => fun j : Fin 3 => fderiv ℝ (dampedHelmholtzVolumeRaw k γ ω η u) x (b j)) =
      fderiv ℝ (dampedHelmholtzVolumeRaw k γ ω η u) := by
    ext x v
    exact congrArg (fun L : R3 →L[ℝ] ℂ => L v) (reconstructCLM_dsr_eval b _)
  rwa [hfun_eq] at hrec

/-- **THEOREM 1 — LITERAL CLASSICAL EXTERIOR DAMPED 3D HELMHOLTZ PDE (`∀ γ ≥ 0, ∀ k, ω : ℝ`):**
for EVERY bounded measurable 3D scatterer `X ⊆ closedBall 0 R` (`R > 0`), `η ∈ SupportedL2 X hX`,
`u ∈ L^∞(X)`, and EVERY exterior point `‖x₀‖ > R`:
`Δ (dampedHelmholtzVolumeRaw k γ ω η u) x₀ + (k + i γ)² dampedHelmholtzVolumeRaw k γ ω η u x₀ = 0`!
(Reduces identically to `helmholtz_volumeRaw_exterior` at `γ = 0, ω = k`.) -/
theorem dampedHelmholtz_volumeRaw_exterior (k : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (ω : ℝ)
    {X : Set R3} {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (u : LInfR3 X)
    {x₀ : R3} (hx₀ : R < ‖x₀‖) :
    Δ (dampedHelmholtzVolumeRaw k γ ω η u) x₀ +
      ((k : ℂ) + Complex.I * (γ : ℂ)) ^ 2 * dampedHelmholtzVolumeRaw k γ ω η u x₀ = 0 := by
  set α : ℂ := dampedHelmholtzAlpha k γ
  have hα_re : 0 ≤ α.re := by dsimp only [α]; rw [dampedHelmholtzAlpha_re]; exact hγ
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
  set C2 : ℝ := (4 * Real.pi * δ)⁻¹ * (‖α‖ ^ 2 + 4 * ‖α‖ * δ⁻¹ + 4 * δ⁻¹ ^ 2)
  have hf2_eq :=
    (hasFDerivAt_dampedHelmholtzVolumeRaw_fderiv_exterior k hγ ω b hR hXsub η u hx₀).fderiv
  have hG'_int : ∀ j : Fin 3,
      Integrable (fun y : R3 => ((η : L2R 3) y * u y) • dampedGreenFDeriv2 α (x₀ - y) (b j)) μX :=
    fun j => by
      have hsub : MapsTo (fun y : R3 => x₀ - y) X {z : R3 | z ≠ 0} := fun y hy h0 => by
        dsimp only at h0
        have hle := hdist y hy; rw [h0, norm_zero] at hle; linarith
      refine (hρ_int.norm.const_mul C2).mono'
        (hρ_int.aestronglyMeasurable.smul
          (((continuousOn_dampedGreenFDeriv2_apply α (b j)).comp
            (continuous_const.sub continuous_id).continuousOn hsub).aestronglyMeasurable hX)) ?_
      filter_upwards [ae_restrict_mem hX] with y hy
      rw [norm_smul, mul_comm]
      have h2 : ‖dampedGreenFDeriv2 α (x₀ - y) (b j)‖ ≤ C2 := by
        calc ‖dampedGreenFDeriv2 α (x₀ - y) (b j)‖
            ≤ ‖dampedGreenFDeriv2 α (x₀ - y)‖ * ‖b j‖ :=
              (dampedGreenFDeriv2 α (x₀ - y)).le_opNorm (b j)
          _ = ‖dampedGreenFDeriv2 α (x₀ - y)‖ := by rw [b.orthonormal.1 j, mul_one]
          _ ≤ C2 := norm_dampedGreenFDeriv2_le hα_re hδ (hdist y hy)
      exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have hint_diag : ∀ j : Fin 3,
      Integrable (fun y : R3 =>
        ((η : L2R 3) y * u y) * dampedGreenFDeriv2 α (x₀ - y) (b j) (b j)) μX := fun j =>
    ((hG'_int j).apply_continuousLinearMap (b j)).congr
      (Eventually.of_forall fun _ => by dsimp only; rw [smul_apply, smul_eq_mul])
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hf2_eq,
    ContinuousLinearMap.comp_apply, reconstructCLM_dsr_apply_basis, ContinuousLinearMap.pi_apply,
    smul_apply, smul_eq_mul, ← Finset.mul_sum]
  have heval : ∀ j : Fin 3,
      (∫ y in X, ((η : L2R 3) y * u y) •
          dampedGreenFDeriv2 (dampedHelmholtzAlpha k γ) (x₀ - y) (b j)) (b j) =
        ∫ y in X, ((η : L2R 3) y * u y) *
          dampedGreenFDeriv2 (dampedHelmholtzAlpha k γ) (x₀ - y) (b j) (b j) := fun j =>
    ContinuousLinearMap.integral_apply (hG'_int j) (b j)
  simp_rw [heval]
  rw [← integral_finsetSum Finset.univ (fun j _ => hint_diag j)]
  have htrace :
      (∫ y in X, ∑ j : Fin 3,
          ((η : L2R 3) y * u y) *
            dampedGreenFDeriv2 (dampedHelmholtzAlpha k γ) (x₀ - y) (b j) (b j)) =
        α ^ 2 * ∫ y in X, dampedGreen3D α (x₀ - y) * ((η : L2R 3) y * u y) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hX] with y hy
    have hne : x₀ - y ≠ 0 := fun h0 => by
      have hle := hdist y hy; rw [h0, norm_zero] at hle; linarith
    rw [← Finset.mul_sum, trace_dampedGreenFDeriv2 α b hne]
    ring
  rw [htrace]
  unfold dampedHelmholtzVolumeRaw
  have hsq : α ^ 2 + ((k : ℂ) + Complex.I * (γ : ℂ)) ^ 2 = 0 := by
    dsimp only [α, dampedHelmholtzAlpha]
    ring_nf
    simp only [Complex.I_sq]
    ring
  linear_combination hsq * (((ω ^ 2 : ℝ) : ℂ) *
    ∫ y in X, dampedGreen3D α (x₀ - y) * ((η : L2R 3) y * u y))

end ClassicalExteriorDampedPDE

/-!
## Section 2: Exact Radial Derivative & Quantitative `O(e^{-γ (r - R)} / r²)` Damped Sommerfeld
Radiation Condition (`γ ≥ 0`)
-/

section DampedSommerfeldRadiation

/-- Exact closed-form radial derivative of `r ↦ dampedGreen3D α (r • ω_dir - y)`:
`∂_r G_α(r ω - y) = G_α(r ω - y) * (-α - ‖r ω - y‖⁻¹) * ((r - ⟨y, ω⟩) / ‖r ω - y‖)`. -/
def dampedGreen3DRadialDeriv (α : ℂ) (ω_dir y : R3) (r : ℝ) : ℂ :=
  dampedGreen3D α (r • ω_dir - y) *
    (-α - ((‖r • ω_dir - y‖ : ℂ))⁻¹) *
    (((r - ⟪y, ω_dir⟫) / ‖r • ω_dir - y‖ : ℝ) : ℂ)

theorem dampedGreen3DRadialDeriv_zero (k : ℝ) (ω_dir y : R3) (r : ℝ) :
    dampedGreen3DRadialDeriv (dampedHelmholtzAlpha k 0) ω_dir y r =
      helmholtzGreen3DRadialDeriv k ω_dir y r := by
  unfold dampedGreen3DRadialDeriv helmholtzGreen3DRadialDeriv
  rw [dampedGreen3D_dampedHelmholtzAlpha_zero]
  congr 2
  unfold dampedHelmholtzAlpha
  simp

theorem measurable_dampedGreen3DRadialDeriv (α : ℂ) (ω_dir : R3) (r : ℝ) :
    Measurable (fun y : R3 => dampedGreen3DRadialDeriv α ω_dir y r) := by
  unfold dampedGreen3DRadialDeriv
  have hG : Measurable (fun y : R3 => dampedGreen3D α (r • ω_dir - y)) :=
    (measurable_dampedGreen3D α).comp (measurable_const.sub measurable_id)
  have hnormR : Measurable (fun y : R3 => ‖r • ω_dir - y‖) :=
    continuous_norm.measurable.comp (measurable_const.sub measurable_id)
  have hnormC : Measurable (fun y : R3 => (‖r • ω_dir - y‖ : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hnormR
  have hinner : Measurable (fun y : R3 => ⟪y, ω_dir⟫) :=
    (continuous_id.inner continuous_const).measurable
  have hcos : Measurable (fun y : R3 => (((r - ⟪y, ω_dir⟫) / ‖r • ω_dir - y‖ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((measurable_const.sub hinner).div hnormR)
  exact (hG.mul (measurable_const.sub hnormC.inv)).mul hcos

/-- Exact radial derivative of `r ↦ dampedGreen3D α (r • ω_dir - y)` away from `y`. -/
theorem hasDerivAt_dampedGreen3D_radial (α : ℂ) {ω_dir y : R3} (hω : ‖ω_dir‖ = 1) {r : ℝ}
    (hne : r • ω_dir - y ≠ 0) :
    HasDerivAt (fun t : ℝ => dampedGreen3D α (t • ω_dir - y))
      (dampedGreen3DRadialDeriv α ω_dir y r) r := by
  have hd_pos : 0 < ‖r • ω_dir - y‖ := norm_pos_iff.mpr hne
  have hdR := hasDerivAt_norm_smul_sub hω hne
  have hdC : HasDerivAt (fun t : ℝ => (‖t • ω_dir - y‖ : ℂ))
      (((r - ⟪y, ω_dir⟫) / ‖r • ω_dir - y‖ : ℝ) : ℂ) r :=
    (Complex.ofRealCLM.hasFDerivAt (x := ‖r • ω_dir - y‖)).comp_hasDerivAt r hdR
  set d : ℂ := (‖r • ω_dir - y‖ : ℂ)
  set d' : ℂ := (((r - ⟪y, ω_dir⟫) / ‖r • ω_dir - y‖ : ℝ) : ℂ)
  have hnum : HasDerivAt (fun t : ℝ => Complex.exp (-α * (‖t • ω_dir - y‖ : ℂ)))
      (Complex.exp (-α * d) * (-α * d')) r :=
    (hdC.const_mul (-α)).cexp
  have hden : HasDerivAt (fun t : ℝ => ((4 * Real.pi : ℝ) : ℂ) * (‖t • ω_dir - y‖ : ℂ))
      (((4 * Real.pi : ℝ) : ℂ) * d') r :=
    hdC.const_mul ((4 * Real.pi : ℝ) : ℂ)
  have hden_ne : ((4 * Real.pi : ℝ) : ℂ) * d ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
      (Complex.ofReal_ne_zero.mpr hd_pos.ne')
  have hdiv := hnum.div hden hden_ne
  have hfun : (fun t : ℝ => dampedGreen3D α (t • ω_dir - y)) =
      fun t : ℝ => Complex.exp (-α * (‖t • ω_dir - y‖ : ℂ)) /
        (((4 * Real.pi : ℝ) : ℂ) * (‖t • ω_dir - y‖ : ℂ)) := by
    ext t; simp [dampedGreen3D]
  rw [hfun]
  have hval :
      (Complex.exp (-α * d) * (-α * d') * (((4 * Real.pi : ℝ) : ℂ) * d) -
        Complex.exp (-α * d) * (((4 * Real.pi : ℝ) : ℂ) * d')) /
        (((4 * Real.pi : ℝ) : ℂ) * d) ^ 2 =
      dampedGreen3DRadialDeriv α ω_dir y r := by
    unfold dampedGreen3DRadialDeriv dampedGreen3D
    have h4pi : ((4 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hd_ne : d ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
    change _ = Complex.exp (-α * d) / ((4 * Real.pi * ‖r • ω_dir - y‖ : ℝ) : ℂ) *
      (-α - d⁻¹) * d'
    have hcast : ((4 * Real.pi * ‖r • ω_dir - y‖ : ℝ) : ℂ) = ((4 * Real.pi : ℝ) : ℂ) * d := by
      dsimp only [d]; push_cast; ring
    rw [hcast]
    field_simp [h4pi, hd_ne]
  rwa [hval] at hdiv

private theorem norm_dampedGreen3D_ray_le {α : ℂ} (hα : 0 ≤ α.re) {ω_dir y : R3} {R r : ℝ}
    (hω : ‖ω_dir‖ = 1) (hy : ‖y‖ ≤ R) (hR : 0 < R) (hr : 2 * R ≤ r) :
    ‖dampedGreen3D α (r • ω_dir - y)‖ ≤ Real.exp (-α.re * (r - R)) * (2 * Real.pi * r)⁻¹ := by
  have hr_pos : 0 < r := by linarith
  have hhalf : r / 2 ≤ ‖r • ω_dir - y‖ := norm_smul_sub_ge_half hω hy hR hr
  have hsubR : r - R ≤ ‖r • ω_dir - y‖ := by
    have h1 := norm_sub_norm_le (r • ω_dir) y
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, hω, mul_one] at h1
    linarith only [h1, hy]
  rw [norm_dampedGreen3D, div_eq_mul_inv]
  have hexp : Real.exp (-α.re * ‖r • ω_dir - y‖) ≤ Real.exp (-α.re * (r - R)) :=
    Real.exp_le_exp.mpr (by nlinarith only [hα, hsubR])
  have hinv : (4 * Real.pi * ‖r • ω_dir - y‖)⁻¹ ≤ (2 * Real.pi * r)⁻¹ :=
    inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos])
  exact mul_le_mul hexp hinv (by positivity) (Real.exp_pos _).le

/-- Exponentially decaying radial-derivative kernel bound for all `r ≥ 2 R`, `‖y‖ ≤ R`,
`0 ≤ α.re`. -/
theorem norm_dampedGreen3DRadialDeriv_le {α : ℂ} (hα : 0 ≤ α.re) {ω_dir y : R3} {R r : ℝ}
    (hω : ‖ω_dir‖ = 1) (hy : ‖y‖ ≤ R) (hR : 0 < R) (hr : 2 * R ≤ r) :
    ‖dampedGreen3DRadialDeriv α ω_dir y r‖ ≤
      Real.exp (-α.re * (r - R)) * (2 * Real.pi * r)⁻¹ * (‖α‖ + 2 / r) := by
  have hr_pos : 0 < r := by linarith
  have hhalf : r / 2 ≤ ‖r • ω_dir - y‖ := norm_smul_sub_ge_half hω hy hR hr
  have hd_pos : 0 < ‖r • ω_dir - y‖ := lt_of_lt_of_le (by linarith) hhalf
  have hG_le := norm_dampedGreen3D_ray_le hα hω hy hR hr
  have hmid : ‖-α - ((‖r • ω_dir - y‖ : ℂ))⁻¹‖ ≤ ‖α‖ + 2 / r := by
    have hinv : ‖((‖r • ω_dir - y‖ : ℂ))⁻¹‖ ≤ 2 / r := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd_pos]
      have h1 : ‖r • ω_dir - y‖⁻¹ ≤ (r / 2)⁻¹ := inv_anti₀ (by positivity) hhalf
      have h2 : (r / 2)⁻¹ = 2 / r := by field_simp [hr_pos.ne']
      linarith
    calc ‖-α - ((‖r • ω_dir - y‖ : ℂ))⁻¹‖
        ≤ ‖-α‖ + ‖((‖r • ω_dir - y‖ : ℂ))⁻¹‖ := norm_sub_le _ _
      _ = ‖α‖ + ‖((‖r • ω_dir - y‖ : ℂ))⁻¹‖ := by rw [norm_neg]
      _ ≤ ‖α‖ + 2 / r := by linarith
  have hcos : ‖(((r - ⟪y, ω_dir⟫) / ‖r • ω_dir - y‖ : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hd_pos, div_le_one hd_pos]
    have habs : |⟪y, ω_dir⟫| ≤ R := inner_le_R_of_unit hω hy
    have hlin_nn : 0 ≤ r - ⟪y, ω_dir⟫ := by linarith [(abs_le.mp habs).2]
    rw [abs_of_nonneg hlin_nn]
    linarith [(norm_smul_sub_sub_linear_bounds hω hy hR hr).1]
  unfold dampedGreen3DRadialDeriv
  rw [norm_mul, norm_mul]
  calc ‖dampedGreen3D α (r • ω_dir - y)‖ * ‖-α - ((‖r • ω_dir - y‖ : ℂ))⁻¹‖ *
        ‖(((r - ⟪y, ω_dir⟫) / ‖r • ω_dir - y‖ : ℝ) : ℂ)‖
      ≤ (Real.exp (-α.re * (r - R)) * (2 * Real.pi * r)⁻¹ * (‖α‖ + 2 / r)) * 1 := by gcongr
    _ = Real.exp (-α.re * (r - R)) * (2 * Real.pi * r)⁻¹ * (‖α‖ + 2 / r) := mul_one _

/-- **Sharp `O(e^{-Re(α)(r - R)} / r²)` Damped Outgoing Sommerfeld Kernel Cancellation Bound:**
`‖(∂_r + α) G_α(r ω - y)‖ ≤ (‖α‖ R + 1) e^{-Re(α)(r - R)} / (π r²)` for all `0 ≤ α.re`,
`‖ω‖ = 1`, `‖y‖ ≤ R`, `r ≥ 2 R`! -/
theorem norm_dampedSommerfeldKernel_le {α : ℂ} (hα : 0 ≤ α.re) {ω_dir y : R3} {R r : ℝ}
    (hω : ‖ω_dir‖ = 1) (hy : ‖y‖ ≤ R) (hR : 0 < R) (hr : 2 * R ≤ r) :
    ‖dampedGreen3DRadialDeriv α ω_dir y r + α * dampedGreen3D α (r • ω_dir - y)‖ ≤
      (‖α‖ * R + 1) * Real.exp (-α.re * (r - R)) / (Real.pi * r ^ 2) := by
  have hr_pos : 0 < r := by linarith
  have hhalf : r / 2 ≤ ‖r • ω_dir - y‖ := norm_smul_sub_ge_half hω hy hR hr
  have hd_pos : 0 < ‖r • ω_dir - y‖ := lt_of_lt_of_le (by linarith) hhalf
  set d := ‖r • ω_dir - y‖
  set c := (r - ⟪y, ω_dir⟫) / d
  have hsplit :
      dampedGreen3DRadialDeriv α ω_dir y r + α * dampedGreen3D α (r • ω_dir - y) =
      dampedGreen3D α (r • ω_dir - y) *
        (-α * (((c - 1 : ℝ) : ℂ)) - (((d⁻¹ * c : ℝ) : ℂ))) := by
    unfold dampedGreen3DRadialDeriv
    change dampedGreen3D α (r • ω_dir - y) * (-α - (d : ℂ)⁻¹) * (c : ℂ) +
        α * dampedGreen3D α (r • ω_dir - y) = _
    push_cast
    ring
  rw [hsplit, norm_mul]
  have hG_le := norm_dampedGreen3D_ray_le hα hω hy hR hr
  obtain ⟨hphase0, hphase_le⟩ := norm_smul_sub_sub_linear_bounds hω hy hR hr
  have hc_sub1 : |c - 1| ≤ 2 * R / r := by
    have hcm1 : c - 1 = -((d - (r - ⟪y, ω_dir⟫)) / d) := by
      dsimp only [c]; field_simp [hd_pos.ne']; ring
    rw [hcm1, abs_neg, abs_div, abs_of_nonneg hphase0, abs_of_pos hd_pos]
    have hstep1 : (d - (r - ⟪y, ω_dir⟫)) / d ≤ (R ^ 2 / r) / (r / 2) :=
      div_le_div₀ (by positivity) hphase_le (by positivity) hhalf
    have hstep2 : (R ^ 2 / r) / (r / 2) = (2 * R / r) * (R / r) := by
      field_simp [hr_pos.ne']
    have hRr : R / r ≤ 1 := (div_le_one hr_pos).mpr (by linarith)
    calc (d - (r - ⟪y, ω_dir⟫)) / d
        ≤ (2 * R / r) * (R / r) := by linarith
      _ ≤ (2 * R / r) * 1 := mul_le_mul_of_nonneg_left hRr (by positivity)
      _ = 2 * R / r := mul_one _
  have hc_abs : |c| ≤ 1 := by
    dsimp only [c]
    rw [abs_div, abs_of_pos hd_pos, div_le_one hd_pos]
    have habs : |⟪y, ω_dir⟫| ≤ R := inner_le_R_of_unit hω hy
    rw [abs_of_nonneg (by linarith [(abs_le.mp habs).2] : 0 ≤ r - ⟪y, ω_dir⟫)]
    linarith
  have hdinv_le : d⁻¹ ≤ 2 / r := by
    have h1 : d⁻¹ ≤ (r / 2)⁻¹ := inv_anti₀ (by positivity) hhalf
    have h2 : (r / 2)⁻¹ = 2 / r := by field_simp [hr_pos.ne']
    linarith
  have hbrack :
      ‖-α * (((c - 1 : ℝ) : ℂ)) - (((d⁻¹ * c : ℝ) : ℂ))‖ ≤ ‖α‖ * (2 * R / r) + 2 / r := by
    have h1 : ‖-α * (((c - 1 : ℝ) : ℂ))‖ ≤ ‖α‖ * (2 * R / r) := by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hc_sub1 (norm_nonneg α)
    have h2 : ‖(((d⁻¹ * c : ℝ) : ℂ))‖ ≤ 2 / r := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hd_pos)]
      calc d⁻¹ * |c| ≤ (2 / r) * 1 := mul_le_mul hdinv_le hc_abs (abs_nonneg c) (by positivity)
        _ = 2 / r := mul_one _
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  calc ‖dampedGreen3D α (r • ω_dir - y)‖ *
        ‖-α * (((c - 1 : ℝ) : ℂ)) - (((d⁻¹ * c : ℝ) : ℂ))‖
      ≤ (Real.exp (-α.re * (r - R)) * (2 * Real.pi * r)⁻¹) * (‖α‖ * (2 * R / r) + 2 / r) :=
        mul_le_mul hG_le hbrack (norm_nonneg _) (by positivity)
    _ = (‖α‖ * R + 1) * Real.exp (-α.re * (r - R)) / (Real.pi * r ^ 2) := by
        field_simp [Real.pi_ne_zero, hr_pos.ne']

private theorem integrable_dampedGreen_mul_exterior (k : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {X : Set R3} {hX : MeasurableSet X} {R r : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (u : LInfR3 X)
    {ω_dir : R3} (hω : ‖ω_dir‖ = 1) (hr : 2 * R ≤ r) :
    Integrable (fun y : R3 =>
        dampedGreen3D (dampedHelmholtzAlpha k γ) (r • ω_dir - y) * ((η : L2R 3) y * u y))
      ((volume : Measure R3).restrict X) := by
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  obtain ⟨hηu_int, _⟩ := integrable_eta_mul_u_X hXfin η u
  set α : ℂ := dampedHelmholtzAlpha k γ
  have hα_re : 0 ≤ α.re := by dsimp only [α]; rw [dampedHelmholtzAlpha_re]; exact hγ
  refine (hηu_int.norm.const_mul (Real.exp (-α.re * (r - R)) * (2 * Real.pi * r)⁻¹)).mono'
    (((measurable_dampedGreen3D α).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hηu_int.1) ?_
  filter_upwards [ae_restrict_mem hX] with y hy
  have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_dampedGreen3D_ray_le hα_re hω hyR hR hr) (norm_nonneg _)

/-- **Exact Radial Derivative Under the Integral Sign for `dampedHelmholtzVolumeRaw` (`γ ≥ 0`):**
for every `k : ℝ`, `γ ≥ 0`, `ω : ℝ`, `r₀ > 2 R`, and unit direction `ω_dir ∈ S²`,
`∂_r u^s(r₀ ω_dir) = ω² ∫_{y ∈ X} ∂_r G_{γ - i k}(r₀ ω_dir - y) η(y) u(y) dy`. -/
theorem hasDerivAt_dampedHelmholtzVolumeRaw_radial (k : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (ω : ℝ)
    {X : Set R3} {hX : MeasurableSet X} {R r₀ : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (u : LInfR3 X)
    {ω_dir : R3} (hω : ‖ω_dir‖ = 1) (hr₀ : 2 * R < r₀) :
    HasDerivAt (fun r : ℝ => dampedHelmholtzVolumeRaw k γ ω η u (r • ω_dir))
      (((ω ^ 2 : ℝ) : ℂ) *
        ∫ y in X,
          dampedGreen3DRadialDeriv (dampedHelmholtzAlpha k γ) ω_dir y r₀ *
            ((η : L2R 3) y * u y)) r₀ := by
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  obtain ⟨hηu_int, _⟩ := integrable_eta_mul_u_X hXfin η u
  set α : ℂ := dampedHelmholtzAlpha k γ
  have hα_re : 0 ≤ α.re := by dsimp only [α]; rw [dampedHelmholtzAlpha_re]; exact hγ
  set μX : Measure R3 := (volume : Measure R3).restrict X
  set ε : ℝ := (r₀ - 2 * R) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hball_ge : ∀ r ∈ Metric.ball r₀ ε, 2 * R ≤ r := by
    intro r hr
    rw [Metric.mem_ball, Real.dist_eq] at hr
    have h1 := (abs_lt.mp hr).1
    dsimp only [ε] at h1
    linarith
  set M_bd : ℝ := (4 * Real.pi * R)⁻¹ * (‖α‖ + 1 / R)
  have hdom : Integrable (fun y : R3 => M_bd * ‖(η : L2R 3) y * u y‖) μX :=
    hηu_int.norm.const_mul M_bd
  have hF_meas : ∀ᶠ r in 𝓝 r₀,
      AEStronglyMeasurable
        (fun y : R3 => dampedGreen3D α (r • ω_dir - y) * ((η : L2R 3) y * u y)) μX :=
    Eventually.of_forall fun r =>
      ((measurable_dampedGreen3D α).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hηu_int.1
  have hF_int : Integrable (fun y : R3 =>
      dampedGreen3D α (r₀ • ω_dir - y) * ((η : L2R 3) y * u y)) μX :=
    integrable_dampedGreen_mul_exterior k hγ hR hXsub η u hω hr₀.le
  have hF'_meas : AEStronglyMeasurable (fun y : R3 =>
      dampedGreen3DRadialDeriv α ω_dir y r₀ * ((η : L2R 3) y * u y)) μX :=
    (measurable_dampedGreen3DRadialDeriv α ω_dir r₀).aestronglyMeasurable.mul hηu_int.1
  have h_bound : ∀ᵐ y ∂μX, ∀ r ∈ Metric.ball r₀ ε,
      ‖dampedGreen3DRadialDeriv α ω_dir y r * ((η : L2R 3) y * u y)‖ ≤
        M_bd * ‖(η : L2R 3) y * u y‖ := by
    filter_upwards [ae_restrict_mem hX] with y hy r hr
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
    have hr2R : 2 * R ≤ r := hball_ge r hr
    have hr_pos : 0 < r := by linarith
    have h1 := norm_dampedGreen3DRadialDeriv_le hα_re hω hyR hR hr2R
    have hexp_le : Real.exp (-α.re * (r - R)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith only [hα_re, hr2R, hR])
    have h2 : Real.exp (-α.re * (r - R)) * (2 * Real.pi * r)⁻¹ ≤ (4 * Real.pi * R)⁻¹ := by
      have hinv : (2 * Real.pi * r)⁻¹ ≤ (4 * Real.pi * R)⁻¹ :=
        inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos])
      calc Real.exp (-α.re * (r - R)) * (2 * Real.pi * r)⁻¹
          ≤ 1 * (4 * Real.pi * R)⁻¹ := mul_le_mul hexp_le hinv (by positivity) zero_le_one
        _ = (4 * Real.pi * R)⁻¹ := one_mul _
    have h3 : ‖α‖ + 2 / r ≤ ‖α‖ + 1 / R := by
      have : 2 / r ≤ 1 / R := by rw [div_le_div_iff₀ hr_pos hR]; linarith
      linarith
    have hker : ‖dampedGreen3DRadialDeriv α ω_dir y r‖ ≤ M_bd :=
      h1.trans (mul_le_mul h2 h3 (by positivity) (by positivity))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hker (norm_nonneg _)
  have h_diff : ∀ᵐ y ∂μX, ∀ r ∈ Metric.ball r₀ ε,
      HasDerivAt (fun t : ℝ => dampedGreen3D α (t • ω_dir - y) * ((η : L2R 3) y * u y))
        (dampedGreen3DRadialDeriv α ω_dir y r * ((η : L2R 3) y * u y)) r := by
    filter_upwards [ae_restrict_mem hX] with y hy r hr
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
    have hr2R : 2 * R ≤ r := hball_ge r hr
    have hhalf : r / 2 ≤ ‖r • ω_dir - y‖ := norm_smul_sub_ge_half hω hyR hR hr2R
    have hne : r • ω_dir - y ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by linarith) hhalf)
    exact (hasDerivAt_dampedGreen3D_radial α hω hne).mul_const ((η : L2R 3) y * u y)
  have hIntDeriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds r₀ hε) hF_meas hF_int hF'_meas h_bound hdom h_diff).2
  exact hIntDeriv.const_mul ((ω ^ 2 : ℝ) : ℂ)

private theorem norm_dampedHelmholtzAlpha_le (k : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ‖dampedHelmholtzAlpha k γ‖ ≤ |k| + γ := by
  unfold dampedHelmholtzAlpha
  calc ‖(γ : ℂ) - Complex.I * (k : ℂ)‖
      ≤ ‖(γ : ℂ)‖ + ‖Complex.I * (k : ℂ)‖ := norm_sub_le _ _
    _ = γ + |k| := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hγ, norm_mul, Complex.norm_I,
          one_mul, Complex.norm_real, Real.norm_eq_abs]
    _ = |k| + γ := add_comm _ _

/-- **THEOREM 2A — QUANTITATIVE `O(e^{-γ (r - R)} / r²)` DAMPED OUTGOING SOMMERFELD RADIATION
BOUND (`∀ γ ≥ 0`):**
for EVERY `k : ℝ`, `γ ≥ 0`, `ω : ℝ`, bounded measurable `X ⊆ closedBall 0 R` (`R > 0`),
`η ∈ SupportedL2 X hX`, `u ∈ L^∞(X)`, unit direction `ω_dir ∈ S²`, and EVERY `r > 2 R`:
`‖∂_r u^s(r ω_dir) + (γ - i k) u^s(r ω_dir)‖ ≤
  ω² ((|k| + γ) R + 1) e^{-γ (r - R)} √(vol X) / (π r²) * ‖η‖₂ * ‖u‖_∞`! -/
theorem norm_dampedRadialDeriv_sub_alpha_le (k : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (ω : ℝ)
    {X : Set R3} {hX : MeasurableSet X} {R r : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (u : LInfR3 X)
    {ω_dir : R3} (hω : ‖ω_dir‖ = 1) (hr : 2 * R < r) :
    ‖deriv (fun t : ℝ => dampedHelmholtzVolumeRaw k γ ω η u (t • ω_dir)) r +
        dampedHelmholtzAlpha k γ * dampedHelmholtzVolumeRaw k γ ω η u (r • ω_dir)‖ ≤
      ω ^ 2 * ((|k| + γ) * R + 1) * Real.exp (-γ * (r - R)) * Real.sqrt (volume X).toReal /
        (Real.pi * r ^ 2) * ‖η‖ * ‖u‖ := by
  have hr_pos : 0 < r := by linarith
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  obtain ⟨hηu_int, hηu_bound⟩ := integrable_eta_mul_u_X hXfin η u
  set α : ℂ := dampedHelmholtzAlpha k γ
  have hα_re : α.re = γ := dampedHelmholtzAlpha_re k γ
  have hα_re_nn : 0 ≤ α.re := hα_re ▸ hγ
  set μX : Measure R3 := (volume : Measure R3).restrict X
  have hderiv := hasDerivAt_dampedHelmholtzVolumeRaw_radial k hγ ω hR hXsub η u hω hr
  rw [hderiv.deriv]
  have hG_int : Integrable (fun y : R3 =>
      dampedGreen3D α (r • ω_dir - y) * ((η : L2R 3) y * u y)) μX :=
    integrable_dampedGreen_mul_exterior k hγ hR hXsub η u hω hr.le
  have hG'_int : Integrable (fun y : R3 =>
      dampedGreen3DRadialDeriv α ω_dir y r * ((η : L2R 3) y * u y)) μX := by
    refine (hηu_int.norm.const_mul
        (Real.exp (-α.re * (r - R)) * (2 * Real.pi * r)⁻¹ * (‖α‖ + 2 / r))).mono'
      ((measurable_dampedGreen3DRadialDeriv α ω_dir r).aestronglyMeasurable.mul hηu_int.1) ?_
    filter_upwards [ae_restrict_mem hX] with y hy
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (norm_dampedGreen3DRadialDeriv_le hα_re_nn hω hyR hR hr.le) (norm_nonneg _)
  have hadd_eq :
      ((ω ^ 2 : ℝ) : ℂ) *
          (∫ y in X, dampedGreen3DRadialDeriv α ω_dir y r * ((η : L2R 3) y * u y)) +
        α * dampedHelmholtzVolumeRaw k γ ω η u (r • ω_dir) =
      ((ω ^ 2 : ℝ) : ℂ) *
        ∫ y in X,
          (dampedGreen3DRadialDeriv α ω_dir y r + α * dampedGreen3D α (r • ω_dir - y)) *
            ((η : L2R 3) y * u y) := by
    rw [dampedHelmholtzVolumeRaw]
    have hpull : α *
        (((ω ^ 2 : ℝ) : ℂ) * ∫ y in X, dampedGreen3D α (r • ω_dir - y) * ((η : L2R 3) y * u y)) =
        ((ω ^ 2 : ℝ) : ℂ) *
          ∫ y in X, (α * dampedGreen3D α (r • ω_dir - y)) * ((η : L2R 3) y * u y) := by
      rw [← mul_assoc, mul_comm α ((ω ^ 2 : ℝ) : ℂ), mul_assoc, ← integral_const_mul]
      congr 2; ext y; ring
    rw [hpull, ← mul_add, ← integral_add hG'_int (by
      have heq : (fun y : R3 => (α * dampedGreen3D α (r • ω_dir - y)) * ((η : L2R 3) y * u y)) =
          fun y => α * (dampedGreen3D α (r • ω_dir - y) * ((η : L2R 3) y * u y)) := by
        ext y; ring
      rw [heq]; exact hG_int.const_mul _)]
    congr 2; ext y; ring
  rw [hadd_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ω)]
  set C_s : ℝ := ((|k| + γ) * R + 1) * Real.exp (-γ * (r - R)) / (Real.pi * r ^ 2)
  have hCs_nn : 0 ≤ C_s := by dsimp only [C_s]; positivity
  have hsum_int : Integrable (fun y : R3 =>
      (dampedGreen3DRadialDeriv α ω_dir y r + α * dampedGreen3D α (r • ω_dir - y)) *
        ((η : L2R 3) y * u y)) μX := by
    have heq : (fun y : R3 =>
        (dampedGreen3DRadialDeriv α ω_dir y r + α * dampedGreen3D α (r • ω_dir - y)) *
          ((η : L2R 3) y * u y)) =
        fun y => dampedGreen3DRadialDeriv α ω_dir y r * ((η : L2R 3) y * u y) +
          α * (dampedGreen3D α (r • ω_dir - y) * ((η : L2R 3) y * u y)) := by
      ext y; ring
    rw [heq]
    exact hG'_int.add (hG_int.const_mul _)
  have hpoint : (fun y : R3 =>
        ‖(dampedGreen3DRadialDeriv α ω_dir y r + α * dampedGreen3D α (r • ω_dir - y)) *
          ((η : L2R 3) y * u y)‖) ≤ᵐ[μX]
      fun y : R3 => C_s * ‖(η : L2R 3) y * u y‖ := by
    filter_upwards [ae_restrict_mem hX] with y hy
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
    rw [norm_mul]
    have hker1 := norm_dampedSommerfeldKernel_le hα_re_nn hω hyR hR hr.le
    rw [hα_re] at hker1
    have hα_le : ‖α‖ ≤ |k| + γ := norm_dampedHelmholtzAlpha_le k hγ
    have hker2 : (‖α‖ * R + 1) * Real.exp (-γ * (r - R)) / (Real.pi * r ^ 2) ≤ C_s := by
      dsimp only [C_s]
      gcongr
    exact mul_le_mul_of_nonneg_right (hker1.trans hker2) (norm_nonneg _)
  have hint_le : ‖∫ y in X,
      (dampedGreen3DRadialDeriv α ω_dir y r + α * dampedGreen3D α (r • ω_dir - y)) *
        ((η : L2R 3) y * u y)‖ ≤ C_s * (Real.sqrt (volume X).toReal * ‖η‖ * ‖u‖) := by
    calc ‖∫ y in X,
            (dampedGreen3DRadialDeriv α ω_dir y r + α * dampedGreen3D α (r • ω_dir - y)) *
              ((η : L2R 3) y * u y)‖
        ≤ ∫ y in X, ‖(dampedGreen3DRadialDeriv α ω_dir y r +
            α * dampedGreen3D α (r • ω_dir - y)) * ((η : L2R 3) y * u y)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y in X, C_s * ‖(η : L2R 3) y * u y‖ :=
          integral_mono_ae hsum_int.norm (hηu_int.norm.const_mul C_s) hpoint
      _ = C_s * ∫ y in X, ‖(η : L2R 3) y * u y‖ := integral_const_mul C_s _
      _ ≤ C_s * (Real.sqrt (volume X).toReal * ‖η‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left hηu_bound hCs_nn
  calc ω ^ 2 * ‖∫ y in X,
          (dampedGreen3DRadialDeriv α ω_dir y r + α * dampedGreen3D α (r • ω_dir - y)) *
            ((η : L2R 3) y * u y)‖
      ≤ ω ^ 2 * (C_s * (Real.sqrt (volume X).toReal * ‖η‖ * ‖u‖)) :=
        mul_le_mul_of_nonneg_left hint_le (sq_nonneg ω)
    _ = ω ^ 2 * ((|k| + γ) * R + 1) * Real.exp (-γ * (r - R)) * Real.sqrt (volume X).toReal /
          (Real.pi * r ^ 2) * ‖η‖ * ‖u‖ := by
        dsimp only [C_s]; ring

/-- **THEOREM 2B — LITERAL WEIGHTED DAMPED OUTGOING 3D SOMMERFELD RADIATION CONDITION
(`∀ γ ≥ 0`):**
for EVERY `k : ℝ`, `γ ≥ 0`, `ω : ℝ`, bounded measurable `X ⊆ closedBall 0 R` (`R > 0`), `η`, `u`,
and EVERY unit direction `ω_dir ∈ S²`:
`lim_{r → ∞} r · e^{γ r} · (∂_r u^s(r ω_dir) + (γ - i k) u^s(r ω_dir)) = 0`!
Notice that the `e^{γ r}` factor cancels the `e^{-γ r}` exponential decay identically, isolating
the sharp `O(1 / r)` outgoing radiation cancellation (and reducing identically to
`tendsto_sommerfeld_radiation_3D` at `γ = 0, ω = k`)! -/
theorem tendsto_damped_sommerfeld_radiation_3D (k : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (ω : ℝ)
    {X : Set R3} {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (u : LInfR3 X)
    {ω_dir : R3} (hω : ‖ω_dir‖ = 1) :
    Tendsto (fun r : ℝ =>
        (r : ℂ) * Complex.exp ((γ : ℂ) * (r : ℂ)) *
          (deriv (fun t : ℝ => dampedHelmholtzVolumeRaw k γ ω η u (t • ω_dir)) r +
            dampedHelmholtzAlpha k γ * dampedHelmholtzVolumeRaw k γ ω η u (r • ω_dir)))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  set C : ℝ := ω ^ 2 * ((|k| + γ) * R + 1) * Real.exp (γ * R) *
    Real.sqrt (volume X).toReal / Real.pi * ‖η‖ * ‖u‖
  have hzero : Tendsto (fun r : ℝ => C / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero
  filter_upwards [Filter.eventually_gt_atTop (2 * R)] with r hr
  have hr_pos : 0 < r := by linarith
  have hexp_norm : ‖Complex.exp ((γ : ℂ) * (r : ℂ))‖ = Real.exp (γ * r) := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos, hexp_norm]
  have hbd := norm_dampedRadialDeriv_sub_alpha_le k hγ ω hR hXsub η u hω hr
  have hexp_cancel : Real.exp (γ * r) * Real.exp (-γ * (r - R)) = Real.exp (γ * R) := by
    rw [← Real.exp_add]
    congr 1; ring
  calc r * Real.exp (γ * r) *
        ‖deriv (fun t : ℝ => dampedHelmholtzVolumeRaw k γ ω η u (t • ω_dir)) r +
          dampedHelmholtzAlpha k γ * dampedHelmholtzVolumeRaw k γ ω η u (r • ω_dir)‖
      ≤ r * Real.exp (γ * r) *
          (ω ^ 2 * ((|k| + γ) * R + 1) * Real.exp (-γ * (r - R)) * Real.sqrt (volume X).toReal /
            (Real.pi * r ^ 2) * ‖η‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = ω ^ 2 * ((|k| + γ) * R + 1) * (Real.exp (γ * r) * Real.exp (-γ * (r - R))) *
          Real.sqrt (volume X).toReal / (Real.pi * r) * ‖η‖ * ‖u‖ := by
        field_simp [Real.pi_ne_zero, hr_pos.ne']
    _ = C / r := by
        rw [hexp_cancel]
        dsimp only [C]
        field_simp [Real.pi_ne_zero, hr_pos.ne']

end DampedSommerfeldRadiation

/-!
## Section 3: Quantitative `O(γ)` Limiting Absorption of Exterior Wavefields & Exterior Radial
Derivatives (`γ → 0⁺`, ZERO Born Smallness!)
-/

section ExteriorLimitingAbsorption

/-- **Exact Exterior Wavefield Perturbation Bound (`∀ ‖x‖ > R, ∀ γ ≥ 0`):**
for EVERY `k : ℝ`, `γ ≥ 0`, `X ⊆ closedBall 0 R`, `η`, `u_γ`, `u_0`, and EVERY exterior point
`‖x‖ > R`:
`‖dampedHelmholtzVolumeRaw k γ k η u_γ x - helmholtzVolumeRaw k η u_0 x‖ ≤
  k² √(vol X) / (4 π) * ‖η‖ * ((‖x‖ - R)⁻¹ * ‖u_γ - u_0‖ + γ * ‖u_0‖)`! -/
theorem norm_dampedHelmholtzVolumeRaw_sub_undamped_exterior_le (k : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {X : Set R3} {hX : MeasurableSet X} {R : ℝ} (_hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (u_γ u_0 : LInfR3 X)
    {x : R3} (hx : R < ‖x‖) :
    ‖dampedHelmholtzVolumeRaw k γ k η u_γ x - helmholtzVolumeRaw k η u_0 x‖ ≤
      k ^ 2 * Real.sqrt (volume X).toReal / (4 * Real.pi) * ‖η‖ *
        ((‖x‖ - R)⁻¹ * ‖u_γ - u_0‖ + γ * ‖u_0‖) := by
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  set μX : Measure R3 := (volume : Measure R3).restrict X
  set α : ℂ := dampedHelmholtzAlpha k γ
  have hα_re : 0 ≤ α.re := by dsimp only [α]; rw [dampedHelmholtzAlpha_re]; exact hγ
  have hxR_pos : 0 < ‖x‖ - R := sub_pos.mpr hx
  have hdist : ∀ y ∈ X, ‖x‖ - R ≤ ‖x - y‖ := fun y hy => by
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
    have htri := norm_sub_norm_le x y
    linarith only [htri, hyR]
  obtain ⟨hηuγ_int, _⟩ := integrable_eta_mul_u_X hXfin η u_γ
  obtain ⟨hηu0_int, hηu0_bd⟩ := integrable_eta_mul_u_X hXfin η u_0
  obtain ⟨hηud_int, hηud_bd⟩ := integrable_eta_mul_u_X hXfin η (u_γ - u_0)
  have hGγ_int : Integrable (fun y : R3 =>
      dampedGreen3D α (x - y) * ((η : L2R 3) y * u_γ y)) μX := by
    refine (hηuγ_int.norm.const_mul (4 * Real.pi * (‖x‖ - R))⁻¹).mono'
      (((measurable_dampedGreen3D α).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hηuγ_int.1) ?_
    filter_upwards [ae_restrict_mem hX] with y hy
    rw [norm_mul, dampedGreen3D_eq_dampedGreenScalar]
    exact mul_le_mul_of_nonneg_right
      (norm_dampedGreenScalar_le_inv hα_re hxR_pos (hdist y hy)) (norm_nonneg _)
  have hG0_int : Integrable (fun y : R3 =>
      helmholtzGreen3D k (x - y) * ((η : L2R 3) y * u_0 y)) μX := by
    refine (hηu0_int.norm.const_mul (4 * Real.pi * (‖x‖ - R))⁻¹).mono'
      (((measurable_helmholtzGreen3D k).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hηu0_int.1) ?_
    filter_upwards [ae_restrict_mem hX] with y hy
    rw [norm_mul, helmholtzGreen3D_eq_greenScalar]
    exact mul_le_mul_of_nonneg_right (norm_greenScalar_le k hxR_pos (hdist y hy)) (norm_nonneg _)
  have hterm1_int : Integrable (fun y : R3 =>
      dampedGreen3D α (x - y) * ((η : L2R 3) y * (u_γ - u_0 : LInfR3 X) y)) μX := by
    refine (hηud_int.norm.const_mul (4 * Real.pi * (‖x‖ - R))⁻¹).mono'
      (((measurable_dampedGreen3D α).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hηud_int.1) ?_
    filter_upwards [ae_restrict_mem hX] with y hy
    rw [norm_mul, dampedGreen3D_eq_dampedGreenScalar]
    exact mul_le_mul_of_nonneg_right
      (norm_dampedGreenScalar_le_inv hα_re hxR_pos (hdist y hy)) (norm_nonneg _)
  have hterm2_int : Integrable (fun y : R3 =>
      (dampedGreen3D α (x - y) - helmholtzGreen3D k (x - y)) * ((η : L2R 3) y * u_0 y)) μX := by
    refine (hηu0_int.norm.const_mul (γ / (4 * Real.pi))).mono'
      ((((measurable_dampedGreen3D α).sub (measurable_helmholtzGreen3D k)).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hηu0_int.1) ?_
    filter_upwards [ae_restrict_mem hX] with y _
    rw [norm_mul]
    have hdiff : ‖dampedGreen3D α (x - y) - helmholtzGreen3D k (x - y)‖ ≤ γ / (4 * Real.pi) := by
      rw [← dampedGreen3D_dampedHelmholtzAlpha_zero k (x - y)]
      simpa only [sub_zero, abs_of_nonneg hγ] using
        norm_dampedGreen3D_sub_dampedGreen3D_le k hγ le_rfl (x - y)
    exact mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)
  have hsplit :
      dampedHelmholtzVolumeRaw k γ k η u_γ x - helmholtzVolumeRaw k η u_0 x =
      ((k ^ 2 : ℝ) : ℂ) *
        ((∫ y in X, dampedGreen3D α (x - y) * ((η : L2R 3) y * (u_γ - u_0 : LInfR3 X) y)) +
         ∫ y in X, (dampedGreen3D α (x - y) - helmholtzGreen3D k (x - y)) *
           ((η : L2R 3) y * u_0 y)) := by
    rw [dampedHelmholtzVolumeRaw, helmholtzVolumeRaw, ← mul_sub, ← integral_sub hGγ_int hG0_int,
      ← integral_add hterm1_int hterm2_int]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u_γ u_0] with y hy
    rw [hy, Pi.sub_apply]
    ring
  rw [hsplit, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k)]
  have h1 : ‖∫ y in X, dampedGreen3D α (x - y) * ((η : L2R 3) y * (u_γ - u_0 : LInfR3 X) y)‖ ≤
      (4 * Real.pi * (‖x‖ - R))⁻¹ * (Real.sqrt (volume X).toReal * ‖η‖ * ‖u_γ - u_0‖) := by
    calc ‖∫ y in X, dampedGreen3D α (x - y) * ((η : L2R 3) y * (u_γ - u_0 : LInfR3 X) y)‖
        ≤ ∫ y in X, ‖dampedGreen3D α (x - y) * ((η : L2R 3) y * (u_γ - u_0 : LInfR3 X) y)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y in X, (4 * Real.pi * (‖x‖ - R))⁻¹ * ‖(η : L2R 3) y * (u_γ - u_0 : LInfR3 X) y‖ := by
          refine integral_mono_ae hterm1_int.norm (hηud_int.norm.const_mul _) ?_
          filter_upwards [ae_restrict_mem hX] with y hy
          rw [norm_mul, dampedGreen3D_eq_dampedGreenScalar]
          exact mul_le_mul_of_nonneg_right
            (norm_dampedGreenScalar_le_inv hα_re hxR_pos (hdist y hy)) (norm_nonneg _)
      _ = (4 * Real.pi * (‖x‖ - R))⁻¹ * ∫ y in X, ‖(η : L2R 3) y * (u_γ - u_0 : LInfR3 X) y‖ :=
          integral_const_mul _ _
      _ ≤ (4 * Real.pi * (‖x‖ - R))⁻¹ * (Real.sqrt (volume X).toReal * ‖η‖ * ‖u_γ - u_0‖) :=
          mul_le_mul_of_nonneg_left hηud_bd (by positivity)
  have h2 : ‖∫ y in X, (dampedGreen3D α (x - y) - helmholtzGreen3D k (x - y)) *
        ((η : L2R 3) y * u_0 y)‖ ≤
      (γ / (4 * Real.pi)) * (Real.sqrt (volume X).toReal * ‖η‖ * ‖u_0‖) := by
    calc ‖∫ y in X, (dampedGreen3D α (x - y) - helmholtzGreen3D k (x - y)) *
            ((η : L2R 3) y * u_0 y)‖
        ≤ ∫ y in X, ‖(dampedGreen3D α (x - y) - helmholtzGreen3D k (x - y)) *
            ((η : L2R 3) y * u_0 y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in X, (γ / (4 * Real.pi)) * ‖(η : L2R 3) y * u_0 y‖ := by
          refine integral_mono_ae hterm2_int.norm (hηu0_int.norm.const_mul _) ?_
          filter_upwards [ae_restrict_mem hX] with y _
          rw [norm_mul]
          have hdiff : ‖dampedGreen3D α (x - y) - helmholtzGreen3D k (x - y)‖ ≤
              γ / (4 * Real.pi) := by
            rw [← dampedGreen3D_dampedHelmholtzAlpha_zero k (x - y)]
            simpa only [sub_zero, abs_of_nonneg hγ] using
              norm_dampedGreen3D_sub_dampedGreen3D_le k hγ le_rfl (x - y)
          exact mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)
      _ = (γ / (4 * Real.pi)) * ∫ y in X, ‖(η : L2R 3) y * u_0 y‖ := integral_const_mul _ _
      _ ≤ (γ / (4 * Real.pi)) * (Real.sqrt (volume X).toReal * ‖η‖ * ‖u_0‖) :=
          mul_le_mul_of_nonneg_left hηu0_bd (by positivity)
  have htri := (norm_add_le _ _).trans (add_le_add h1 h2)
  calc k ^ 2 * ‖(∫ y in X, dampedGreen3D α (x - y) * ((η : L2R 3) y * (u_γ - u_0 : LInfR3 X) y)) +
          ∫ y in X, (dampedGreen3D α (x - y) - helmholtzGreen3D k (x - y)) *
            ((η : L2R 3) y * u_0 y)‖
      ≤ k ^ 2 * ((4 * Real.pi * (‖x‖ - R))⁻¹ * (Real.sqrt (volume X).toReal * ‖η‖ * ‖u_γ - u_0‖) +
          (γ / (4 * Real.pi)) * (Real.sqrt (volume X).toReal * ‖η‖ * ‖u_0‖)) :=
        mul_le_mul_of_nonneg_left htri (sq_nonneg k)
    _ = k ^ 2 * Real.sqrt (volume X).toReal / (4 * Real.pi) * ‖η‖ *
          ((‖x‖ - R)⁻¹ * ‖u_γ - u_0‖ + γ * ‖u_0‖) := by
        rw [mul_inv]
        ring

/-- **Exact `O(γ)` Radial-Derivative Kernel Difference Bound:**
`‖∂_r G_{γ - i k}(r ω - y) - ∂_r G_k(r ω - y)‖ ≤ γ / (4 π) * (|k| + 4 / r)` for all `γ ≥ 0`,
`‖ω‖ = 1`, `‖y‖ ≤ R`, `r ≥ 2 R`! -/
theorem norm_dampedGreen3DRadialDeriv_sub_undamped_le (k : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {ω_dir y : R3} {R r : ℝ} (hω : ‖ω_dir‖ = 1) (hy : ‖y‖ ≤ R) (hR : 0 < R) (hr : 2 * R ≤ r) :
    ‖dampedGreen3DRadialDeriv (dampedHelmholtzAlpha k γ) ω_dir y r -
        helmholtzGreen3DRadialDeriv k ω_dir y r‖ ≤
      γ / (4 * Real.pi) * (|k| + 4 / r) := by
  have hr_pos : 0 < r := by linarith
  have hhalf : r / 2 ≤ ‖r • ω_dir - y‖ := norm_smul_sub_ge_half hω hy hR hr
  have hd_pos : 0 < ‖r • ω_dir - y‖ := lt_of_lt_of_le (by linarith) hhalf
  set α : ℂ := dampedHelmholtzAlpha k γ
  have hα_re : 0 ≤ α.re := by dsimp only [α]; rw [dampedHelmholtzAlpha_re]; exact hγ
  set d := ‖r • ω_dir - y‖
  set c := (r - ⟪y, ω_dir⟫) / d
  have hsplit :
      dampedGreen3DRadialDeriv α ω_dir y r - helmholtzGreen3DRadialDeriv k ω_dir y r =
      ((dampedGreen3D α (r • ω_dir - y) - helmholtzGreen3D k (r • ω_dir - y)) *
          (Complex.I * (k : ℂ) - (d : ℂ)⁻¹) -
        (γ : ℂ) * dampedGreen3D α (r • ω_dir - y)) * (c : ℂ) := by
    unfold dampedGreen3DRadialDeriv helmholtzGreen3DRadialDeriv
    change dampedGreen3D α (r • ω_dir - y) * (-α - (d : ℂ)⁻¹) * (c : ℂ) -
        helmholtzGreen3D k (r • ω_dir - y) * (Complex.I * (k : ℂ) - (d : ℂ)⁻¹) * (c : ℂ) = _
    have hneg_α : -α = Complex.I * (k : ℂ) - (γ : ℂ) := by
      dsimp only [α, dampedHelmholtzAlpha]; ring
    rw [hneg_α]
    ring
  rw [hsplit, norm_mul]
  have hcos : ‖(c : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    dsimp only [c]
    rw [abs_div, abs_of_pos hd_pos, div_le_one hd_pos]
    have habs : |⟪y, ω_dir⟫| ≤ R := inner_le_R_of_unit hω hy
    rw [abs_of_nonneg (by linarith [(abs_le.mp habs).2] : 0 ≤ r - ⟪y, ω_dir⟫)]
    linarith [(norm_smul_sub_sub_linear_bounds hω hy hR hr).1]
  have hGdiff : ‖dampedGreen3D α (r • ω_dir - y) - helmholtzGreen3D k (r • ω_dir - y)‖ ≤
      γ / (4 * Real.pi) := by
    rw [← dampedGreen3D_dampedHelmholtzAlpha_zero k (r • ω_dir - y)]
    simpa only [sub_zero, abs_of_nonneg hγ] using
      norm_dampedGreen3D_sub_dampedGreen3D_le k hγ le_rfl (r • ω_dir - y)
  have hmid : ‖Complex.I * (k : ℂ) - (d : ℂ)⁻¹‖ ≤ |k| + 2 / r := by
    have hinv : ‖(d : ℂ)⁻¹‖ ≤ 2 / r := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd_pos]
      have h1 : d⁻¹ ≤ (r / 2)⁻¹ := inv_anti₀ (by positivity) hhalf
      have h2 : (r / 2)⁻¹ = 2 / r := by field_simp [hr_pos.ne']
      linarith
    calc ‖Complex.I * (k : ℂ) - (d : ℂ)⁻¹‖
        ≤ ‖Complex.I * (k : ℂ)‖ + ‖(d : ℂ)⁻¹‖ := norm_sub_le _ _
      _ = |k| + ‖(d : ℂ)⁻¹‖ := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |k| + 2 / r := by linarith
  have hGγ_le : ‖(γ : ℂ) * dampedGreen3D α (r • ω_dir - y)‖ ≤ γ / (2 * Real.pi * r) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hγ]
    have h1 := norm_dampedGreen3D_ray_le hα_re hω hy hR hr
    have hexp : Real.exp (-α.re * (r - R)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith only [hα_re, hr, hR])
    have h2 : ‖dampedGreen3D α (r • ω_dir - y)‖ ≤ (2 * Real.pi * r)⁻¹ :=
      h1.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp (by positivity))
    calc γ * ‖dampedGreen3D α (r • ω_dir - y)‖
        ≤ γ * (2 * Real.pi * r)⁻¹ := mul_le_mul_of_nonneg_left h2 hγ
      _ = γ / (2 * Real.pi * r) := by rw [div_eq_mul_inv]
  have hterm1 :
      ‖(dampedGreen3D α (r • ω_dir - y) - helmholtzGreen3D k (r • ω_dir - y)) *
          (Complex.I * (k : ℂ) - (d : ℂ)⁻¹)‖ ≤ γ / (4 * Real.pi) * (|k| + 2 / r) := by
    rw [norm_mul]
    exact mul_le_mul hGdiff hmid (norm_nonneg _) (by positivity)
  have hbrack :
      ‖(dampedGreen3D α (r • ω_dir - y) - helmholtzGreen3D k (r • ω_dir - y)) *
          (Complex.I * (k : ℂ) - (d : ℂ)⁻¹) -
        (γ : ℂ) * dampedGreen3D α (r • ω_dir - y)‖ ≤ γ / (4 * Real.pi) * (|k| + 4 / r) := by
    calc ‖_‖
        ≤ γ / (4 * Real.pi) * (|k| + 2 / r) + γ / (2 * Real.pi * r) :=
          (norm_sub_le _ _).trans (add_le_add hterm1 hGγ_le)
      _ = γ / (4 * Real.pi) * (|k| + 4 / r) := by
          field_simp [Real.pi_ne_zero, hr_pos.ne']
          ring
  calc ‖(dampedGreen3D α (r • ω_dir - y) - helmholtzGreen3D k (r • ω_dir - y)) *
          (Complex.I * (k : ℂ) - (d : ℂ)⁻¹) -
        (γ : ℂ) * dampedGreen3D α (r • ω_dir - y)‖ * ‖(c : ℂ)‖
      ≤ (γ / (4 * Real.pi) * (|k| + 4 / r)) * 1 :=
        mul_le_mul hbrack hcos (norm_nonneg _) (by positivity)
    _ = γ / (4 * Real.pi) * (|k| + 4 / r) := mul_one _

/-- **Exact Exterior Radial-Derivative Perturbation Bound (`∀ r > 2 R, ‖ω_dir‖ = 1, ∀ γ ≥ 0`):**
`‖∂_r u^s_γ(r ω) - ∂_r u^s_0(r ω)‖ ≤
  k² √(vol X) ‖η‖ * ((2 π r)⁻¹ (|k| + γ + 2 / r) ‖u_γ - u_0‖ + γ / (4 π) (|k| + 4 / r) ‖u_0‖)`! -/
theorem norm_dampedRadialDeriv_sub_undamped_le (k : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {X : Set R3} {hX : MeasurableSet X} {R r : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (u_γ u_0 : LInfR3 X)
    {ω_dir : R3} (hω : ‖ω_dir‖ = 1) (hr : 2 * R < r) :
    ‖deriv (fun t : ℝ => dampedHelmholtzVolumeRaw k γ k η u_γ (t • ω_dir)) r -
        deriv (fun t : ℝ => helmholtzVolumeRaw k η u_0 (t • ω_dir)) r‖ ≤
      k ^ 2 * Real.sqrt (volume X).toReal * ‖η‖ *
        ((2 * Real.pi * r)⁻¹ * (|k| + γ + 2 / r) * ‖u_γ - u_0‖ +
          γ / (4 * Real.pi) * (|k| + 4 / r) * ‖u_0‖) := by
  have hr_pos : 0 < r := by linarith
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  set μX : Measure R3 := (volume : Measure R3).restrict X
  set α : ℂ := dampedHelmholtzAlpha k γ
  have hα_re : 0 ≤ α.re := by dsimp only [α]; rw [dampedHelmholtzAlpha_re]; exact hγ
  have hα_le : ‖α‖ ≤ |k| + γ := norm_dampedHelmholtzAlpha_le k hγ
  obtain ⟨hηuγ_int, _⟩ := integrable_eta_mul_u_X hXfin η u_γ
  obtain ⟨hηu0_int, hηu0_bd⟩ := integrable_eta_mul_u_X hXfin η u_0
  obtain ⟨hηud_int, hηud_bd⟩ := integrable_eta_mul_u_X hXfin η (u_γ - u_0)
  rw [(hasDerivAt_dampedHelmholtzVolumeRaw_radial k hγ k hR hXsub η u_γ hω hr).deriv,
    (hasDerivAt_helmholtzVolumeRaw_radial k hR hXsub η u_0 hω hr).deriv]
  have hker_le : ∀ y ∈ X,
      ‖dampedGreen3DRadialDeriv α ω_dir y r‖ ≤ (2 * Real.pi * r)⁻¹ * (|k| + γ + 2 / r) := by
    intro y hy
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
    have h1 := norm_dampedGreen3DRadialDeriv_le hα_re hω hyR hR hr.le
    have hexp : Real.exp (-α.re * (r - R)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith only [hα_re, hr, hR])
    have h2 : Real.exp (-α.re * (r - R)) * (2 * Real.pi * r)⁻¹ ≤ (2 * Real.pi * r)⁻¹ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp (by positivity)
    exact h1.trans (mul_le_mul h2 (by linarith only [hα_le]) (by positivity) (by positivity))
  have hG'γ_int : Integrable (fun y : R3 =>
      dampedGreen3DRadialDeriv α ω_dir y r * ((η : L2R 3) y * u_γ y)) μX := by
    refine (hηuγ_int.norm.const_mul ((2 * Real.pi * r)⁻¹ * (|k| + γ + 2 / r))).mono'
      ((measurable_dampedGreen3DRadialDeriv α ω_dir r).aestronglyMeasurable.mul hηuγ_int.1) ?_
    filter_upwards [ae_restrict_mem hX] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hker_le y hy) (norm_nonneg _)
  have hG'0_int : Integrable (fun y : R3 =>
      helmholtzGreen3DRadialDeriv k ω_dir y r * ((η : L2R 3) y * u_0 y)) μX := by
    refine (hηu0_int.norm.const_mul ((2 * Real.pi * r)⁻¹ * (|k| + 2 / r))).mono'
      ((measurable_helmholtzGreen3DRadialDeriv k ω_dir r).aestronglyMeasurable.mul hηu0_int.1) ?_
    filter_upwards [ae_restrict_mem hX] with y hy
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (norm_helmholtzGreen3DRadialDeriv_le k hω hyR hR hr.le) (norm_nonneg _)
  have hterm1_int : Integrable (fun y : R3 =>
      dampedGreen3DRadialDeriv α ω_dir y r * ((η : L2R 3) y * (u_γ - u_0 : LInfR3 X) y)) μX := by
    refine (hηud_int.norm.const_mul ((2 * Real.pi * r)⁻¹ * (|k| + γ + 2 / r))).mono'
      ((measurable_dampedGreen3DRadialDeriv α ω_dir r).aestronglyMeasurable.mul hηud_int.1) ?_
    filter_upwards [ae_restrict_mem hX] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hker_le y hy) (norm_nonneg _)
  have hterm2_int : Integrable (fun y : R3 =>
      (dampedGreen3DRadialDeriv α ω_dir y r - helmholtzGreen3DRadialDeriv k ω_dir y r) *
        ((η : L2R 3) y * u_0 y)) μX := by
    refine (hηu0_int.norm.const_mul (γ / (4 * Real.pi) * (|k| + 4 / r))).mono'
      (((measurable_dampedGreen3DRadialDeriv α ω_dir r).sub
        (measurable_helmholtzGreen3DRadialDeriv k ω_dir r)).aestronglyMeasurable.mul hηu0_int.1) ?_
    filter_upwards [ae_restrict_mem hX] with y hy
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (norm_dampedGreen3DRadialDeriv_sub_undamped_le k hγ hω hyR hR hr.le) (norm_nonneg _)
  have hsplit :
      ((k ^ 2 : ℝ) : ℂ) *
          (∫ y in X, dampedGreen3DRadialDeriv α ω_dir y r * ((η : L2R 3) y * u_γ y)) -
        ((k ^ 2 : ℝ) : ℂ) *
          (∫ y in X, helmholtzGreen3DRadialDeriv k ω_dir y r * ((η : L2R 3) y * u_0 y)) =
      ((k ^ 2 : ℝ) : ℂ) *
        ((∫ y in X, dampedGreen3DRadialDeriv α ω_dir y r *
            ((η : L2R 3) y * (u_γ - u_0 : LInfR3 X) y)) +
         ∫ y in X,
            (dampedGreen3DRadialDeriv α ω_dir y r - helmholtzGreen3DRadialDeriv k ω_dir y r) *
              ((η : L2R 3) y * u_0 y)) := by
    rw [← mul_sub, ← integral_sub hG'γ_int hG'0_int, ← integral_add hterm1_int hterm2_int]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u_γ u_0] with y hy
    rw [hy, Pi.sub_apply]
    ring
  rw [hsplit, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k)]
  have h1 : ‖∫ y in X, dampedGreen3DRadialDeriv α ω_dir y r *
        ((η : L2R 3) y * (u_γ - u_0 : LInfR3 X) y)‖ ≤
      ((2 * Real.pi * r)⁻¹ * (|k| + γ + 2 / r)) *
        (Real.sqrt (volume X).toReal * ‖η‖ * ‖u_γ - u_0‖) := by
    calc ‖∫ y in X, dampedGreen3DRadialDeriv α ω_dir y r *
            ((η : L2R 3) y * (u_γ - u_0 : LInfR3 X) y)‖
        ≤ ∫ y in X, ‖dampedGreen3DRadialDeriv α ω_dir y r *
            ((η : L2R 3) y * (u_γ - u_0 : LInfR3 X) y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in X, ((2 * Real.pi * r)⁻¹ * (|k| + γ + 2 / r)) *
            ‖(η : L2R 3) y * (u_γ - u_0 : LInfR3 X) y‖ := by
          refine integral_mono_ae hterm1_int.norm (hηud_int.norm.const_mul _) ?_
          filter_upwards [ae_restrict_mem hX] with y hy
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hker_le y hy) (norm_nonneg _)
      _ = ((2 * Real.pi * r)⁻¹ * (|k| + γ + 2 / r)) *
            ∫ y in X, ‖(η : L2R 3) y * (u_γ - u_0 : LInfR3 X) y‖ := integral_const_mul _ _
      _ ≤ ((2 * Real.pi * r)⁻¹ * (|k| + γ + 2 / r)) *
            (Real.sqrt (volume X).toReal * ‖η‖ * ‖u_γ - u_0‖) :=
          mul_le_mul_of_nonneg_left hηud_bd (by positivity)
  have h2 : ‖∫ y in X,
        (dampedGreen3DRadialDeriv α ω_dir y r - helmholtzGreen3DRadialDeriv k ω_dir y r) *
          ((η : L2R 3) y * u_0 y)‖ ≤
      (γ / (4 * Real.pi) * (|k| + 4 / r)) * (Real.sqrt (volume X).toReal * ‖η‖ * ‖u_0‖) := by
    calc ‖∫ y in X,
            (dampedGreen3DRadialDeriv α ω_dir y r - helmholtzGreen3DRadialDeriv k ω_dir y r) *
              ((η : L2R 3) y * u_0 y)‖
        ≤ ∫ y in X,
            ‖(dampedGreen3DRadialDeriv α ω_dir y r - helmholtzGreen3DRadialDeriv k ω_dir y r) *
              ((η : L2R 3) y * u_0 y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in X, (γ / (4 * Real.pi) * (|k| + 4 / r)) * ‖(η : L2R 3) y * u_0 y‖ := by
          refine integral_mono_ae hterm2_int.norm (hηu0_int.norm.const_mul _) ?_
          filter_upwards [ae_restrict_mem hX] with y hy
          have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right
            (norm_dampedGreen3DRadialDeriv_sub_undamped_le k hγ hω hyR hR hr.le) (norm_nonneg _)
      _ = (γ / (4 * Real.pi) * (|k| + 4 / r)) * ∫ y in X, ‖(η : L2R 3) y * u_0 y‖ :=
          integral_const_mul _ _
      _ ≤ (γ / (4 * Real.pi) * (|k| + 4 / r)) * (Real.sqrt (volume X).toReal * ‖η‖ * ‖u_0‖) :=
          mul_le_mul_of_nonneg_left hηu0_bd (by positivity)
  have htri := (norm_add_le _ _).trans (add_le_add h1 h2)
  calc k ^ 2 * ‖(∫ y in X, dampedGreen3DRadialDeriv α ω_dir y r *
            ((η : L2R 3) y * (u_γ - u_0 : LInfR3 X) y)) +
          ∫ y in X,
            (dampedGreen3DRadialDeriv α ω_dir y r - helmholtzGreen3DRadialDeriv k ω_dir y r) *
              ((η : L2R 3) y * u_0 y)‖
      ≤ k ^ 2 * (((2 * Real.pi * r)⁻¹ * (|k| + γ + 2 / r)) *
            (Real.sqrt (volume X).toReal * ‖η‖ * ‖u_γ - u_0‖) +
          (γ / (4 * Real.pi) * (|k| + 4 / r)) * (Real.sqrt (volume X).toReal * ‖η‖ * ‖u_0‖)) :=
        mul_le_mul_of_nonneg_left htri (sq_nonneg k)
    _ = k ^ 2 * Real.sqrt (volume X).toReal * ‖η‖ *
          ((2 * Real.pi * r)⁻¹ * (|k| + γ + 2 / r) * ‖u_γ - u_0‖ +
            γ / (4 * Real.pi) * (|k| + 4 / r) * ‖u_0‖) := by ring

private theorem tendsto_exterior_of_wavefield_tendsto_scalar (k : ℝ)
    {X : Set R3} {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (u : ℝ → LInfR3 X) (u₀ : LInfR3 X)
    (hu : Tendsto u (𝓝[≥] 0) (𝓝 u₀)) :
    (∀ {x : R3}, R < ‖x‖ →
      Tendsto (fun γ : ℝ => dampedHelmholtzVolumeRaw k γ k η (u γ) x) (𝓝[≥] 0)
        (𝓝 (helmholtzVolumeRaw k η u₀ x))) ∧
    (∀ {ω_dir : R3}, ‖ω_dir‖ = 1 → ∀ {r : ℝ}, 2 * R < r →
      Tendsto (fun γ : ℝ =>
          deriv (fun t : ℝ => dampedHelmholtzVolumeRaw k γ k η (u γ) (t • ω_dir)) r)
        (𝓝[≥] 0)
        (𝓝 (deriv (fun t : ℝ => helmholtzVolumeRaw k η u₀ (t • ω_dir)) r))) := by
  have hnorm_u : Tendsto (fun γ : ℝ => ‖u γ - u₀‖) (𝓝[≥] 0) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hu
  have hγ_zero : Tendsto (fun γ : ℝ => γ) (𝓝[≥] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  refine ⟨fun {x} hx => ?_, fun {ω_dir} hω {r} hr => ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun γ : ℝ =>
        k ^ 2 * Real.sqrt (volume X).toReal / (4 * Real.pi) * ‖η‖ *
          ((‖x‖ - R)⁻¹ * ‖u γ - u₀‖ + γ * ‖u₀‖)) (𝓝[≥] 0) (𝓝 0) := by
      have h1 := hnorm_u.const_mul (‖x‖ - R)⁻¹
      have h2 := hγ_zero.mul_const ‖u₀‖
      simpa only [mul_zero, zero_mul, add_zero] using (h1.add h2).const_mul
        (k ^ 2 * Real.sqrt (volume X).toReal / (4 * Real.pi) * ‖η‖)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    exact norm_dampedHelmholtzVolumeRaw_sub_undamped_exterior_le k hγ hR hXsub η (u γ) u₀ hx
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun γ : ℝ =>
        k ^ 2 * Real.sqrt (volume X).toReal * ‖η‖ *
          ((2 * Real.pi * r)⁻¹ * (|k| + γ + 2 / r) * ‖u γ - u₀‖ +
            γ / (4 * Real.pi) * (|k| + 4 / r) * ‖u₀‖)) (𝓝[≥] 0) (𝓝 0) := by
      have ha : Tendsto (fun γ : ℝ => (2 * Real.pi * r)⁻¹ * (|k| + γ + 2 / r))
          (𝓝[≥] 0) (𝓝 ((2 * Real.pi * r)⁻¹ * (|k| + 0 + 2 / r))) :=
        ((tendsto_const_nhds.add hγ_zero).add tendsto_const_nhds).const_mul _
      have h1 := ha.mul hnorm_u
      have h2 := ((hγ_zero.div_const (4 * Real.pi)).mul_const (|k| + 4 / r)).mul_const ‖u₀‖
      simpa only [mul_zero, zero_mul, zero_div, add_zero] using (h1.add h2).const_mul
        (k ^ 2 * Real.sqrt (volume X).toReal * ‖η‖)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    exact norm_dampedRadialDeriv_sub_undamped_le k hγ hR hXsub η (u γ) u₀ hω hr

/-- **THEOREM 3A — LIMITING ABSORPTION OF EXTERIOR WAVEFIELDS & EXTERIOR RADIAL DERIVATIVES
BEYOND BORN'S RADIUS (`γ → 0⁺`, ZERO Born Smallness!):**
for EVERY wavenumber `k : ℝ`, incident direction `θ : R3`, bounded measurable `X ⊆ closedBall 0 R`,
multi-detector family `Y : ι → Set R3`, and EVERY arbitrarily strong non-resonant undamped 3D
contrast `η_*`:
1. At EVERY exterior point `‖x‖ > R`, `u^s_γ(x) → u^s_0(x)` as `γ → 0⁺`;
2. Along EVERY exterior ray `(r, ω_dir)` (`r > 2 R`, `‖ω_dir‖ = 1`),
   `∂_r u^s_γ(r ω_dir) → ∂_r u^s_0(r ω_dir)` as `γ → 0⁺`! -/
theorem tendsto_limiting_absorption_exterior_3D {ι : Type*} [Fintype ι]
    (k : ℝ) (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η_star : SupportedL2 X hX}
    (hunit : IsUnit (1 - (dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub 0).G η_star)) :
    let S := dampedAbsorptionHelmholtz3DSystem k θ hX Y hY hR hXsub
    (∀ {x : R3}, R < ‖x‖ →
      Tendsto (fun γ : ℝ => dampedHelmholtzVolumeRaw k γ k η_star
          (resolventTotalField (S γ) η_star) x)
        (𝓝[≥] 0) (𝓝 (helmholtzVolumeRaw k η_star (resolventTotalField (S 0) η_star) x))) ∧
    (∀ {ω_dir : R3}, ‖ω_dir‖ = 1 → ∀ {r : ℝ}, 2 * R < r →
      Tendsto (fun γ : ℝ =>
          deriv (fun t : ℝ => dampedHelmholtzVolumeRaw k γ k η_star
            (resolventTotalField (S γ) η_star) (t • ω_dir)) r)
        (𝓝[≥] 0)
        (𝓝 (deriv (fun t : ℝ => helmholtzVolumeRaw k η_star
          (resolventTotalField (S 0) η_star) (t • ω_dir)) r))) := by
  obtain ⟨_, _, _, hu_lim, _⟩ :=
    tendsto_limiting_absorption_beyondBorn_3D k θ hX Y hY hR hXsub hunit
  exact tendsto_exterior_of_wavefield_tendsto_scalar k hR hXsub η_star _ _ hu_lim

private theorem tendsto_exterior_of_wavefield_tendsto_pi {ι : Type*}
    (k_v : ι → ℝ) {X : Set R3} {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX)
    (u : (ι → ℝ) → (ι → LInfR3 X)) (u₀ : ι → LInfR3 X)
    (hu : Tendsto u (𝓝[{γ : ι → ℝ | ∀ v, 0 ≤ γ v}] 0) (𝓝 u₀)) (v : ι) :
    (∀ {x : R3}, R < ‖x‖ →
      Tendsto (fun γ : ι → ℝ => dampedHelmholtzVolumeRaw (k_v v) (γ v) (k_v v) η (u γ v) x)
        (𝓝[{γ : ι → ℝ | ∀ j, 0 ≤ γ j}] 0) (𝓝 (helmholtzVolumeRaw (k_v v) η (u₀ v) x))) ∧
    (∀ {ω_dir : R3}, ‖ω_dir‖ = 1 → ∀ {r : ℝ}, 2 * R < r →
      Tendsto (fun γ : ι → ℝ =>
          deriv (fun t : ℝ =>
            dampedHelmholtzVolumeRaw (k_v v) (γ v) (k_v v) η (u γ v) (t • ω_dir)) r)
        (𝓝[{γ : ι → ℝ | ∀ j, 0 ≤ γ j}] 0)
        (𝓝 (deriv (fun t : ℝ => helmholtzVolumeRaw (k_v v) η (u₀ v) (t • ω_dir)) r))) := by
  let P_pos : Set (ι → ℝ) := {γ | ∀ j, 0 ≤ γ j}
  have huv : Tendsto (fun γ : ι → ℝ => u γ v) (𝓝[P_pos] 0) (𝓝 (u₀ v)) :=
    (continuous_apply v).continuousAt.tendsto.comp hu
  have hnorm_u : Tendsto (fun γ : ι → ℝ => ‖u γ v - u₀ v‖) (𝓝[P_pos] 0) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp huv
  have hγv_zero : Tendsto (fun γ : ι → ℝ => γ v) (𝓝[P_pos] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (continuous_apply v).tendsto (0 : ι → ℝ))
  refine ⟨fun {x} hx => ?_, fun {ω_dir} hω {r} hr => ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun γ : ι → ℝ =>
        (k_v v) ^ 2 * Real.sqrt (volume X).toReal / (4 * Real.pi) * ‖η‖ *
          ((‖x‖ - R)⁻¹ * ‖u γ v - u₀ v‖ + γ v * ‖u₀ v‖)) (𝓝[P_pos] 0) (𝓝 0) := by
      have h1 := hnorm_u.const_mul (‖x‖ - R)⁻¹
      have h2 := hγv_zero.mul_const ‖u₀ v‖
      simpa only [mul_zero, zero_mul, add_zero] using (h1.add h2).const_mul
        ((k_v v) ^ 2 * Real.sqrt (volume X).toReal / (4 * Real.pi) * ‖η‖)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with γ hγP
    exact norm_dampedHelmholtzVolumeRaw_sub_undamped_exterior_le (k_v v) (hγP v) hR hXsub η
      (u γ v) (u₀ v) hx
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun γ : ι → ℝ =>
        (k_v v) ^ 2 * Real.sqrt (volume X).toReal * ‖η‖ *
          ((2 * Real.pi * r)⁻¹ * (|k_v v| + γ v + 2 / r) * ‖u γ v - u₀ v‖ +
            γ v / (4 * Real.pi) * (|k_v v| + 4 / r) * ‖u₀ v‖)) (𝓝[P_pos] 0) (𝓝 0) := by
      have ha : Tendsto (fun γ : ι → ℝ => (2 * Real.pi * r)⁻¹ * (|k_v v| + γ v + 2 / r))
          (𝓝[P_pos] 0) (𝓝 ((2 * Real.pi * r)⁻¹ * (|k_v v| + 0 + 2 / r))) :=
        ((tendsto_const_nhds.add hγv_zero).add tendsto_const_nhds).const_mul _
      have h1 := ha.mul hnorm_u
      have h2 := ((hγv_zero.div_const (4 * Real.pi)).mul_const (|k_v v| + 4 / r)).mul_const ‖u₀ v‖
      simpa only [mul_zero, zero_mul, zero_div, add_zero] using (h1.add h2).const_mul
        ((k_v v) ^ 2 * Real.sqrt (volume X).toReal * ‖η‖)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with γ hγP
    exact norm_dampedRadialDeriv_sub_undamped_le (k_v v) (hγP v) hR hXsub η (u γ v) (u₀ v) hω hr

/-- **THEOREM 3B — HETEROGENEOUS MULTI-ANGLE LIMITING ABSORPTION OF EXTERIOR WAVEFIELDS &
EXTERIOR RADIAL DERIVATIVES (`γ_v → 0⁺`, ZERO Born Smallness!):**
for EVERY heterogeneous multi-angle array `(k_v, θ_v)` (`‖θ_v‖ = 1`) and EVERY arbitrarily strong
non-resonant undamped 3D contrast `η_*`, BOTH `u^s_{γ_v}(x) → u^s_0(x)` (`∀ ‖x‖ > R`) AND
`∂_r u^s_{γ_v}(r ω_dir) → ∂_r u^s_0(r ω_dir)` (`∀ r > 2 R, ‖ω_dir‖ = 1`) hold simultaneously in
EVERY view `v : ι` as `γ → 0` in the positive orthant `{γ | ∀ j, 0 ≤ γ j}`! -/
theorem tendsto_multiAngle_limiting_absorption_exterior_3D {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) (hθ : ∀ v, ‖θ_v v‖ = 1)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η_star : SupportedL2 X hX}
    (hunit : IsUnit (1 - (multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub).G η_star)) :
    let S := fun γ : ι → ℝ => multiAngleDampedAbsorptionSystem3D k_v θ_v γ k_v hX Y hY hR hXsub
    let S₀ := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
    let P_pos : Set (ι → ℝ) := {γ | ∀ j, 0 ≤ γ j}
    ∀ v : ι,
      (∀ {x : R3}, R < ‖x‖ →
        Tendsto (fun γ : ι → ℝ =>
            dampedHelmholtzVolumeRaw (k_v v) (γ v) (k_v v) η_star
              (resolventTotalField (S γ) η_star v) x)
          (𝓝[P_pos] 0)
          (𝓝 (helmholtzVolumeRaw (k_v v) η_star (resolventTotalField S₀ η_star v) x))) ∧
      (∀ {ω_dir : R3}, ‖ω_dir‖ = 1 → ∀ {r : ℝ}, 2 * R < r →
        Tendsto (fun γ : ι → ℝ =>
            deriv (fun t : ℝ =>
              dampedHelmholtzVolumeRaw (k_v v) (γ v) (k_v v) η_star
                (resolventTotalField (S γ) η_star v) (t • ω_dir)) r)
          (𝓝[P_pos] 0)
          (𝓝 (deriv (fun t : ℝ =>
            helmholtzVolumeRaw (k_v v) η_star (resolventTotalField S₀ η_star v) (t • ω_dir)) r))) :=
  fun v =>
    let h := multiAngle_limiting_absorption_beyondBorn_3D k_v θ_v hθ hX Y hY hR hXsub hunit
    tendsto_exterior_of_wavefield_tendsto_pi k_v hR hXsub η_star _ _ h.2.choose_spec.2.2.1 v

end ExteriorLimitingAbsorption

/-!
## Section 4: Upgraded Full Multi-Angle Damped Physical Certificate
(`MultiAngleDampedHelmholtz3DFullPhysicalCert`)
-/

section FullMultiAnglePhysicalCert

/-- **UPGRADED FULL MULTI-VIEW DAMPED 3D HELMHOLTZ PHYSICAL WAVEFIELD CERTIFICATE:**
simultaneously certifies in EVERY view `v : ι` (`γ v > 0`):
1. **Whole-Space Distributional Damped 3D Helmholtz PDE** against every Schwartz test function;
2. **Classical Exterior Damped 3D Helmholtz PDE**
   `Δ u^s_v(x₀) + (k_v + i γ_v)² u^s_v(x₀) = 0` at EVERY exterior point `‖x₀‖ > R`;
3. **Exact Complex-Wavenumber Laplace–Fourier Far-Field Limit**
   `lim_{r → ∞} r e^{(γ_v - i k_v) r} u^s_v(r ω_dir) = dampedFarFieldAmplitude3D ...`;
4. **Literal Weighted Damped Outgoing Sommerfeld Radiation Condition**
   `lim_{r → ∞} r e^{γ_v r} (∂_r u^s_v(r ω_dir) + (γ_v - i k_v) u^s_v(r ω_dir)) = 0` in EVERY
   unit direction `ω_dir ∈ S²`! -/
def MultiAngleDampedHelmholtz3DFullPhysicalCert {ι : Type*} [Fintype ι]
    (k : ι → ℝ) (θ : ι → R3) (γ ω : ι → ℝ) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η_star : SupportedL2 X hX) : Prop :=
  let S := multiAngleDampedAbsorptionSystem3D k θ γ ω hX Y hY hR hXsub
  let u := resolventTotalField S η_star
  MultiAngleDampedHelmholtz3DPhysicalCert k θ γ ω hX Y hY hR hXsub η_star ∧
  (∀ (v : ι) {x₀ : R3}, R < ‖x₀‖ →
    Δ (dampedHelmholtzVolumeRaw (k v) (γ v) (ω v) η_star (u v)) x₀ +
      ((k v : ℂ) + Complex.I * (γ v : ℂ)) ^ 2 *
        dampedHelmholtzVolumeRaw (k v) (γ v) (ω v) η_star (u v) x₀ = 0) ∧
  (∀ (v : ι) {ω_dir : R3}, ‖ω_dir‖ = 1 →
    Tendsto (fun r : ℝ =>
        (r : ℂ) * Complex.exp ((γ v : ℂ) * (r : ℂ)) *
          (deriv (fun t : ℝ =>
              dampedHelmholtzVolumeRaw (k v) (γ v) (ω v) η_star (u v) (t • ω_dir)) r +
            dampedHelmholtzAlpha (k v) (γ v) *
              dampedHelmholtzVolumeRaw (k v) (γ v) (ω v) η_star (u v) (r • ω_dir)))
      atTop (𝓝 0))

theorem multiAngleDampedHelmholtz3DFullPhysicalCert_of_pos {ι : Type*} [Fintype ι]
    (k : ι → ℝ) (θ : ι → R3) (γ : ι → ℝ) (hγ : ∀ v, 0 < γ v) (ω : ι → ℝ)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η_star : SupportedL2 X hX) :
    MultiAngleDampedHelmholtz3DFullPhysicalCert k θ γ ω hX Y hY hR hXsub η_star :=
  ⟨multiAngleDampedHelmholtz3DPhysicalCert_of_pos k θ γ hγ ω hX Y hY hR hXsub η_star,
   fun v _ hx₀ =>
     dampedHelmholtz_volumeRaw_exterior (k v) (hγ v).le (ω v) hR hXsub η_star _ hx₀,
   fun v _ hω =>
     tendsto_damped_sommerfeld_radiation_3D (k v) (hγ v).le (ω v) hR hXsub η_star _ hω⟩

/-- **THEOREM 4 — FULL-PHYSICAL HETEROGENEOUS ABSORBING DAMPING ANNEALING (`γ_v → 0⁺`):**
upgrades Step 44's `multiAngle_absorbing_dampingAnnealing_to_undamped_helmholtz3D` with:
1. Full 4-part `MultiAngleDampedHelmholtz3DFullPhysicalCert` (distributional PDE + classical
   exterior PDE + complex-wavenumber far-field + weighted damped Sommerfeld radiation!) at EVERY
   intermediate damped point `t ∈ [0, 1)`;
2. Literal undamped `Helmholtz3DBeyondBornPhysicalWavefieldCert` at `t = 1` (`γ = 0`);
3. Simultaneous exterior wavefield (`u^s_γ(x) → u^s_0(x)`) AND exterior radial-derivative
   (`∂_r u^s_γ(r ω) → ∂_r u^s_0(r ω)`) Limiting Absorption as `γ_v → 0⁺` in EVERY view `v : ι`;
4. The complete raw spatial-point-sensor-array-in → finite-dim `V_{K(t_stop)}`-out oracle-free
   damping-annealing continuation (`MultiAngleDampingAnnealingSpatialArrayCert3D`)! -/
theorem multiAngle_absorbing_dampingAnnealing_fullPhysical {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (hk : ∀ v, 0 < k_v v) (θ_v : ι → R3) (hθ : ∀ v, ‖θ_v v‖ = 1)
    (γ_max : ι → ℝ) (hγ_max : ∀ v, 0 < γ_max v) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R L : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L)
    (v₀ : ι) (hT₀ : ‖spatialProj X hX * spectralProj (Y v₀) (hY v₀)‖ < 1)
    (σ : LInfR3 X)
    (hσ_nn : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ (σ x).re ∧ (σ x).im = 0)
    (hunit0 :
      IsUnit (1 - (multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub).G
        (lInfToSupportedL2ND hX hR hXsub (Complex.I • σ))))
    (hnonvan :
      let η_star := lInfToSupportedL2ND hX hR hXsub (Complex.I • σ)
      let S_A := multiAngleDampingAnnealingSystem3D k_v θ_v hX Y hY hR hXsub γ_max
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ c₀ : ℝ, 0 < c₀ ∧
        ∀ᵐ x ∂((volume : Measure R3).restrict X),
          c₀ ≤ ‖resolventTotalField (S_A t) η_star v₀ x‖) :
    let η_abs := Complex.I • σ
    let η_star := lInfToSupportedL2ND hX hR hXsub η_abs
    let S_A := multiAngleDampingAnnealingSystem3D k_v θ_v hX Y hY hR hXsub γ_max
    let S := fun γ : ι → ℝ => multiAngleDampedAbsorptionSystem3D k_v θ_v γ k_v hX Y hY hR hXsub
    let S₀ := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
    let P_pos : Set (ι → ℝ) := {γ | ∀ j, 0 ≤ γ j}
    let hL : 0 < L := by linarith only [hR, hRL]
    (∀ t ∈ Set.Ico (0 : ℝ) 1,
      IsUnit (1 - (S_A t).G η_star) ∧
      MultiAngleDampedHelmholtz3DFullPhysicalCert k_v θ_v (fun v => (1 - t) * γ_max v) k_v
        hX Y hY hR hXsub η_star) ∧
    Helmholtz3DBeyondBornPhysicalWavefieldCert k_v θ_v hX Y hY hR hXsub η_star ∧
    (∀ v : ι,
      (∀ {x : R3}, R < ‖x‖ →
        Tendsto (fun γ : ι → ℝ =>
            dampedHelmholtzVolumeRaw (k_v v) (γ v) (k_v v) η_star
              (resolventTotalField (S γ) η_star v) x)
          (𝓝[P_pos] 0)
          (𝓝 (helmholtzVolumeRaw (k_v v) η_star (resolventTotalField S₀ η_star v) x))) ∧
      (∀ {ω_dir : R3}, ‖ω_dir‖ = 1 → ∀ {r : ℝ}, 2 * R < r →
        Tendsto (fun γ : ι → ℝ =>
            deriv (fun t : ℝ =>
              dampedHelmholtzVolumeRaw (k_v v) (γ v) (k_v v) η_star
                (resolventTotalField (S γ) η_star v) (t • ω_dir)) r)
          (𝓝[P_pos] 0)
          (𝓝 (deriv (fun t : ℝ =>
            helmholtzVolumeRaw (k_v v) η_star (resolventTotalField S₀ η_star v) (t • ω_dir)) r)))) ∧
    MultiAngleDampingAnnealingSpatialArrayCert3D k_v θ_v hX Y hY hR hXsub hL γ_max η_abs := by
  have hbase := multiAngle_absorbing_dampingAnnealing_to_undamped_helmholtz3D k_v hk θ_v hθ γ_max
    hγ_max hX Y hY hR hXsub hRL v₀ hT₀ σ hσ_nn hunit0 hnonvan
  refine ⟨fun t ht => ?_, hbase.2.1,
    tendsto_multiAngle_limiting_absorption_exterior_3D k_v θ_v hθ hX Y hY hR hXsub hunit0,
    hbase.2.2⟩
  exact ⟨(hbase.1 t ht).1,
    multiAngleDampedHelmholtz3DFullPhysicalCert_of_pos k_v θ_v (fun v => (1 - t) * γ_max v)
      (fun v => mul_pos (sub_pos.mpr ht.2) (hγ_max v)) k_v hX Y hY hR hXsub _⟩

end FullMultiAnglePhysicalCert

end MathlibExt.Analysis.Scattering.DampedSommerfeldRadiation3DND
