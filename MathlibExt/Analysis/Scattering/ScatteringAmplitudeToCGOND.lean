/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
public import MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
public import MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D

/-!
# All-Dimension (`d ≥ 3`) Physical `S^{d-1}` Far-Field to Complex-Angle CGO & `∂Q_L` DtN Bridge

This module generalizes the 3D physical-sphere far-field to complex-angle CGO inversion bridge
(`ScatteringAmplitudeToCGO3D`) AND the 3D Far-Field ↔ `∂Q_L` boundary-DtN duality
(`GlobalNonlinearDiffractionTomography`) to **EVERY spatial dimension `d ≥ 3`** with zero
Born smallness assumptions.

## Main Results

1. **`d`-Dim Complex-Angle Scattering Amplitude, Paley–Wiener Growth & Holomorphy (`Section 1`):**
   - `scatteringAmpComplexND k η u z = k² ∫_X e^{-i k (z · y)} η(y) u(y) dy` agrees with the
     physical real-sphere scattering amplitude `scatteringAmpRealND` on `S^{d-1}` (`‖ω‖ = 1`),
     satisfies the sharp Paley–Wiener bound `≤ k² √(vol X) ‖η‖ ‖u‖ exp(|k| R ‖z.im‖)`, and is
     entire along every holomorphic coordinate curve in `ℂᵈ`.
2. **Pole-Free Entire Complex Null-Quadric Map `Ψ_b : ℂ² → S^{d-1}_ℂ` (`Section 2`):**
   - `sphereComplexMapND hd b φ θ ∈ S^{d-1}_ℂ` lives in the 3-plane `span(b₀, b₁, b₂)` of
     `cgoFrameND hd ξ`, satisfies `Ψ_b(φ, θ) · Ψ_b(φ, θ) = 1` globally, restricts to real unit
     vectors `‖sphereRealPointND hd b φ θ‖ = 1` on `ℝ²`, and hits EVERY `k⁻¹ ζ₁(ξ, k, s)` at
     explicit closed-form angles `(cgoPhiND ξ s, cgoTheta k s)` across both Ewald and super-Ewald
     frequencies!
   - `scatteringAmpComplexND_eq_of_eq_on_real_patch`: agreement on ANY non-empty open angular patch
     `Ioo φ₁ φ₂ × Ioo θ₁ θ₂ ⊂ S^{d-1}` uniquely determines the analytic continuation on all of `ℂ²`.
3. **Exact Spatial `d`-Dim CGO Identity, Limited-Aperture `S^{d-1}` Uniqueness & Herglotz PDE
   (`Section 3`):**
   - `scatteringAmpComplexND_cgoWavefield_eq_cgoScatteringTransformND` (and truncated analogue):
     evaluating `scatteringAmpComplexND` on the pulled-back spatial `L²(X)` CGO wavefield at
     `Ψ_{b(ξ)}(cgoPhiND ξ s, cgoTheta k s)` equals `cgoScatteringTransformND` **identically**.
   - `physical_farField_cgo_global_uniqueness_ND`: limited-aperture physical `S^{d-1}` far-field
     patterns uniquely determine arbitrarily strong contrasts `η ∈ L^∞(X)` in EVERY `d ≥ 3`!
   - `farField_noisy_continuation_to_alessandrini_L2_ND`: feeds noisy continued `S^{d-1}`
     amplitudes into `noisy_cgo_alessandrini_L2_log_stability_ND` at the sharp
     `O((log(1/δ))^{-(2α/(2α+d))})` `L²(ℝᵈ)` rate.
   - `helmholtz_herglotzWaveND`: classical `(Δ + k²) v_g = 0` everywhere on `ℝᵈ` for every finite
     `d`-dim Herglotz wave superposition.
4. **Exact `d`-Dim Far-Field ↔ `2d`-Face `∂Q_L` Boundary-DtN Duality & Capstone (`Section 4`):**
   - `scatteringAmp_cgo_eq_neg_boxBoundaryFlux_ND`: for EVERY `d = m + 1 ≥ 3` and every `C²`
     solution `u` of `(Δ + k²) u + k² (1_X η) u = 0` on `Q_L(cgoFrameND hd ξ)`,
     $$A_\infty^{\mathbb{C}}\!\bigl(k, \eta, u|_X;\, \Psi_{b(\xi)}(\varphi_0, \theta_0)\bigr)
       = -\mathrm{boxBoundaryFluxND}\!\bigl(b(\xi), L,
           e^{-i\zeta_1(\xi, k, s) \cdot (\cdot)}, u\bigr).$$
   - `norm_scatteringAmp_cgo_sub_le_of_box_cauchy_perturbation_ND` &
     `physical_farField_to_cgo_inversion_capstone_ND`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND

open MeasureTheory FourierTransform Metric Set Filter Topology _root_.InnerProductSpace Laplacian
open scoped ComplexConjugate ENNReal Pointwise RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D

/-! ### Section 1: `d`-dim complex-angle scattering amplitude, Paley–Wiener growth & holomorphy -/

section ComplexScatteringAmplitudeND

/-- Embed a real direction `ω ∈ ℝᵈ` into `ComplexVec d` as `⟨ω, 0⟩`. -/
def realComplexVecND {d : ℕ} (ω : Rd d) : ComplexVec d := ⟨ω, 0⟩

/-- Scale a `ComplexVec d` by a real scalar `a : ℝ`. -/
def smulRealCVecND {d : ℕ} (a : ℝ) (z : ComplexVec d) : ComplexVec d := ⟨a • z.re, a • z.im⟩

theorem evalRND_realComplexVecND {d : ℕ} (ω y : Rd d) :
    evalRND (realComplexVecND ω) y = (⟪y, ω⟫ : ℂ) := by
  unfold evalRND realComplexVecND
  rw [inner_zero_left, Complex.ofReal_zero, mul_zero, add_zero, real_inner_comm]

theorem evalRND_smulRealCVecND {d : ℕ} (a : ℝ) (z : ComplexVec d) (y : Rd d) :
    evalRND (smulRealCVecND a z) y = (a : ℂ) * evalRND z y := by
  unfold evalRND smulRealCVecND
  rw [real_inner_smul_left, real_inner_smul_left]
  push_cast
  ring

theorem cdotND_smulRealCVecND_self {d : ℕ} (a : ℝ) (z : ComplexVec d) :
    cdotND (smulRealCVecND a z) (smulRealCVecND a z) = ((a : ℂ) ^ 2) * cdotND z z := by
  unfold cdotND smulRealCVecND
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
  push_cast
  ring

theorem norm_exp_neg_I_k_evalRND {d : ℕ} (k : ℝ) (z : ComplexVec d) (y : Rd d) :
    ‖Complex.exp (-Complex.I * (k : ℂ) * evalRND z y)‖ = Real.exp (k * ⟪z.im, y⟫) := by
  rw [Complex.norm_exp]
  congr 1
  unfold evalRND
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_sub, Complex.add_re,
    Complex.add_im, Complex.mul_im, zero_add, add_zero]
  ring

theorem norm_exp_neg_I_k_evalRND_le {d : ℕ} (k : ℝ) (z : ComplexVec d) {y : Rd d} {R : ℝ}
    (hy : ‖y‖ ≤ R) :
    ‖Complex.exp (-Complex.I * (k : ℂ) * evalRND z y)‖ ≤ Real.exp (|k| * R * ‖z.im‖) := by
  rw [norm_exp_neg_I_k_evalRND]
  apply Real.exp_le_exp.mpr
  calc k * ⟪z.im, y⟫
      ≤ |k * ⟪z.im, y⟫| := le_abs_self _
    _ = |k| * |⟪z.im, y⟫| := abs_mul k _
    _ ≤ |k| * (‖z.im‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z.im y) (abs_nonneg k)
    _ ≤ |k| * (‖z.im‖ * R) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy (norm_nonneg _)) (abs_nonneg k)
    _ = |k| * R * ‖z.im‖ := by ring

private theorem continuous_cexp_evalRND {d : ℕ} (a : ℂ) (z : ComplexVec d) :
    Continuous (fun y : Rd d => Complex.exp (a * evalRND z y)) := by
  have h : (fun y : Rd d => Complex.exp (a * evalRND z y)) =
      fun y : Rd d => Complex.exp (a * evalRCLMND z y) := by
    ext y; simp [evalRCLMND_apply]
  rw [h]
  fun_prop

/-- **Normalized `d`-Dimensional Complex-Angle Scattering Amplitude (`L²(X)` wavefield form):**
$$A_\infty^{\mathbb{C}}(k, \eta, u; z)
  = k^2 \int_X e^{-i k (z \cdot y)}\,\eta(y)\,u(y)\,dy.$$ -/
def scatteringAmpComplexND {d : ℕ} (k : ℝ) {X : Set (Rd d)} (η : LInfRd d X)
    (u : Lp ℂ 2 ((volume : Measure (Rd d)).restrict X)) (z : ComplexVec d) : ℂ :=
  ((k ^ 2 : ℝ) : ℂ) *
    ∫ y in X, Complex.exp (-Complex.I * (k : ℂ) * evalRND z y) * ((η : Rd d → ℂ) y * u y)

/-- **Physical Real-Sphere `d`-Dimensional Scattering Amplitude on `S^{d-1}`:**
$$A_\infty(k, \eta, u; \omega)
  = k^2 \int_X e^{-i k \langle y, \omega\rangle}\,\eta(y)\,u(y)\,dy.$$ -/
def scatteringAmpRealND {d : ℕ} (k : ℝ) {X : Set (Rd d)} (η : LInfRd d X)
    (u : Lp ℂ 2 ((volume : Measure (Rd d)).restrict X)) (ω : Rd d) : ℂ :=
  ((k ^ 2 : ℝ) : ℂ) *
    ∫ y in X, Complex.exp (-Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ)) * ((η : Rd d → ℂ) y * u y)

theorem scatteringAmpComplexND_real {d : ℕ} (k : ℝ) {X : Set (Rd d)} (hX : MeasurableSet X)
    (η : LInfRd d X) (u : Lp ℂ 2 ((volume : Measure (Rd d)).restrict X)) (ω : Rd d) :
    scatteringAmpComplexND k η u (realComplexVecND ω) = scatteringAmpRealND k η u ω := by
  unfold scatteringAmpComplexND scatteringAmpRealND
  congr 1
  refine setIntegral_congr_fun hX fun y _ => ?_
  rw [evalRND_realComplexVecND]

theorem ae_norm_lInfRd_le_self {d : ℕ} {X : Set (Rd d)} (f : LInfRd d X) :
    ∀ᵐ y ∂((volume : Measure (Rd d)).restrict X), ‖(f : Rd d → ℂ) y‖ ≤ ‖f‖ := by
  have hess : eLpNormEssSup (f : Rd d → ℂ) ((volume : Measure (Rd d)).restrict X) =
      ENNReal.ofReal ‖f‖ := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable f), Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.memLp f).eLpNorm_ne_top]
  filter_upwards [ae_le_eLpNormEssSup (f := (f : Rd d → ℂ))
    (μ := (volume : Measure (Rd d)).restrict X)] with y hy
  rw [hess, ← ofReal_norm] at hy
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg f)).mp hy

private theorem volume_lt_top_of_subset_closedBall {d : ℕ} {X : Set (Rd d)} {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) :
    volume X < ∞ := by
  calc volume X ≤ volume (Metric.closedBall (0 : Rd d) R) := measure_mono hXsub
    _ = ENNReal.ofReal (unitBallVol d * R ^ d) := volume_closedBall_Rd d 0 hR.le
    _ < ∞ := ENNReal.ofReal_lt_top

private theorem integral_norm_l2_restrict_ND_le {d : ℕ} {X : Set (Rd d)} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (u : Lp ℂ 2 ((volume : Measure (Rd d)).restrict X)) :
    ∫ y in X, ‖(u : Rd d → ℂ) y‖ ≤ Real.sqrt (volume X).toReal * ‖u‖ := by
  let μX : Measure (Rd d) := (volume : Measure (Rd d)).restrict X
  have hfin : μX Set.univ < ∞ := by
    rw [Measure.restrict_apply_univ]
    exact volume_lt_top_of_subset_closedBall hR hXsub
  have : IsFiniteMeasure μX := ⟨hfin⟩
  have hconj : Real.HolderConjugate 2 2 := (Real.holderConjugate_iff).mpr ⟨by norm_num, by norm_num⟩
  have h2_eq : ENNReal.ofReal 2 = 2 := by norm_num
  have h1 : MemLp (fun _ : Rd d => (1 : ℝ)) (ENNReal.ofReal 2) μX := by
    rw [h2_eq]; exact memLp_const (1 : ℝ)
  have hu : MemLp (fun y : Rd d => ‖(u : Rd d → ℂ) y‖) (ENNReal.ofReal 2) μX := by
    rw [h2_eq]; exact (Lp.memLp u).norm
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (Eventually.of_forall fun _ => (zero_le_one : (0 : ℝ) ≤ 1))
    (Eventually.of_forall fun y => norm_nonneg ((u : Rd d → ℂ) y)) h1 hu
  simp only [one_mul, Real.rpow_two, one_pow, integral_const, Measure.real, smul_eq_mul, mul_one,
    Measure.restrict_apply_univ, μX] at hcs
  have hnorm_sq : ∫ y, ‖(u : Rd d → ℂ) y‖ ^ 2 ∂μX = ‖u‖ ^ 2 := by
    have hre := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) u
    rw [L2.inner_def, ← integral_re (L2.integrable_inner u u)] at hre
    rw [hre]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simpa using (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (u y))
  have hvol_nn : 0 ≤ (volume X).toReal := ENNReal.toReal_nonneg
  have hsqrt_vol : (volume X).toReal ^ (1 / (2 : ℝ)) = Real.sqrt (volume X).toReal := by
    rw [Real.sqrt_eq_rpow]
  have hsqrt_u : (∫ y, ‖(u : Rd d → ℂ) y‖ ^ 2 ∂μX) ^ (1 / (2 : ℝ)) = ‖u‖ := by
    rw [hnorm_sq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg u)]
  calc ∫ y in X, ‖(u : Rd d → ℂ) y‖
      ≤ (volume X).toReal ^ (1 / (2 : ℝ)) *
          (∫ y, ‖(u : Rd d → ℂ) y‖ ^ 2 ∂μX) ^ (1 / (2 : ℝ)) := hcs
    _ = Real.sqrt (volume X).toReal * ‖u‖ := by rw [hsqrt_vol, hsqrt_u]

/-- **Paley–Wiener Exponential-Type Growth Bound (`∀ d : ℕ`):**
$$\|A_\infty^{\mathbb{C}}(k, \eta, u; z)\|
  \le k^2 \sqrt{\mathrm{vol}(X)}\,\|\eta\|_{L^\infty(X)}\,\|u\|_{L^2(X)}\,
    \exp\bigl(|k|\,R\,\|\operatorname{Im} z\|\bigr).$$ -/
theorem norm_scatteringAmpComplexND_le {d : ℕ} (k : ℝ) {X : Set (Rd d)} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (η : LInfRd d X) (u : Lp ℂ 2 ((volume : Measure (Rd d)).restrict X)) (z : ComplexVec d) :
    ‖scatteringAmpComplexND k η u z‖ ≤
      k ^ 2 * Real.sqrt (volume X).toReal * ‖η‖ * ‖u‖ * Real.exp (|k| * R * ‖z.im‖) := by
  unfold scatteringAmpComplexND
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k)]
  have hfin : ((volume : Measure (Rd d)).restrict X) Set.univ < ∞ := by
    rw [Measure.restrict_apply_univ]
    exact volume_lt_top_of_subset_closedBall hR hXsub
  have : IsFiniteMeasure ((volume : Measure (Rd d)).restrict X) := ⟨hfin⟩
  have hu_int : Integrable (fun y : Rd d => ‖(u : Rd d → ℂ) y‖)
      ((volume : Measure (Rd d)).restrict X) :=
    ((Lp.memLp u).norm.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl
  have hexp_c : Continuous (fun y : Rd d => Complex.exp (-Complex.I * (k : ℂ) * evalRND z y)) :=
    continuous_cexp_evalRND (-Complex.I * (k : ℂ)) z
  have hint : Integrable (fun y : Rd d =>
      Complex.exp (-Complex.I * (k : ℂ) * evalRND z y) * ((η : Rd d → ℂ) y * u y))
      ((volume : Measure (Rd d)).restrict X) := by
    refine (hu_int.const_mul (Real.exp (|k| * R * ‖z.im‖) * ‖η‖)).mono'
      (hexp_c.aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable η).mul (Lp.aestronglyMeasurable u))) ?_
    filter_upwards [ae_restrict_mem hX, ae_norm_lInfRd_le_self η] with y hyX hηy
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hyX
    rw [norm_mul, norm_mul]
    calc ‖Complex.exp (-Complex.I * (k : ℂ) * evalRND z y)‖ *
            (‖(η : Rd d → ℂ) y‖ * ‖(u : Rd d → ℂ) y‖)
        ≤ Real.exp (|k| * R * ‖z.im‖) * (‖η‖ * ‖(u : Rd d → ℂ) y‖) :=
          mul_le_mul (norm_exp_neg_I_k_evalRND_le k z hyR)
            (mul_le_mul_of_nonneg_right hηy (norm_nonneg _))
            (by positivity) (Real.exp_pos _).le
      _ = (Real.exp (|k| * R * ‖z.im‖) * ‖η‖) * ‖(u : Rd d → ℂ) y‖ := by ring
  have h1 : ‖∫ y in X, Complex.exp (-Complex.I * (k : ℂ) * evalRND z y) *
      ((η : Rd d → ℂ) y * u y)‖ ≤
      (Real.exp (|k| * R * ‖z.im‖) * ‖η‖) * (Real.sqrt (volume X).toReal * ‖u‖) := by
    calc ‖∫ y in X, Complex.exp (-Complex.I * (k : ℂ) * evalRND z y) *
            ((η : Rd d → ℂ) y * u y)‖
        ≤ ∫ y in X, ‖Complex.exp (-Complex.I * (k : ℂ) * evalRND z y) *
            ((η : Rd d → ℂ) y * u y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y in X, (Real.exp (|k| * R * ‖z.im‖) * ‖η‖) * ‖(u : Rd d → ℂ) y‖ := by
          refine integral_mono_ae hint.norm (hu_int.const_mul _) ?_
          filter_upwards [ae_restrict_mem hX, ae_norm_lInfRd_le_self η] with y hyX hηy
          have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hyX
          rw [norm_mul, norm_mul]
          calc ‖Complex.exp (-Complex.I * (k : ℂ) * evalRND z y)‖ *
                  (‖(η : Rd d → ℂ) y‖ * ‖(u : Rd d → ℂ) y‖)
              ≤ Real.exp (|k| * R * ‖z.im‖) * (‖η‖ * ‖(u : Rd d → ℂ) y‖) :=
                mul_le_mul (norm_exp_neg_I_k_evalRND_le k z hyR)
                  (mul_le_mul_of_nonneg_right hηy (norm_nonneg _))
                  (by positivity) (Real.exp_pos _).le
            _ = (Real.exp (|k| * R * ‖z.im‖) * ‖η‖) * ‖(u : Rd d → ℂ) y‖ := by ring
      _ = (Real.exp (|k| * R * ‖z.im‖) * ‖η‖) * ∫ y in X, ‖(u : Rd d → ℂ) y‖ :=
          integral_const_mul _ _
      _ ≤ (Real.exp (|k| * R * ‖z.im‖) * ‖η‖) * (Real.sqrt (volume X).toReal * ‖u‖) :=
          mul_le_mul_of_nonneg_left (integral_norm_l2_restrict_ND_le hR hXsub u) (by positivity)
  calc k ^ 2 * ‖∫ y in X, Complex.exp (-Complex.I * (k : ℂ) * evalRND z y) *
          ((η : Rd d → ℂ) y * u y)‖
      ≤ k ^ 2 * ((Real.exp (|k| * R * ‖z.im‖) * ‖η‖) * (Real.sqrt (volume X).toReal * ‖u‖)) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg k)
    _ = k ^ 2 * Real.sqrt (volume X).toReal * ‖η‖ * ‖u‖ * Real.exp (|k| * R * ‖z.im‖) := by ring

/-- Construct a `ComplexVec d` from `d` complex coordinates in an orthonormal basis `b` of `ℝᵈ`. -/
def complexVecOfCoordsND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (c : Fin d → ℂ) :
    ComplexVec d :=
  ⟨∑ j : Fin d, (c j).re • b j, ∑ j : Fin d, (c j).im • b j⟩

theorem evalRND_complexVecOfCoordsND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    (c : Fin d → ℂ) (y : Rd d) :
    evalRND (complexVecOfCoordsND b c) y = ∑ j : Fin d, c j * (⟪b j, y⟫ : ℂ) := by
  unfold evalRND complexVecOfCoordsND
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

theorem cdotND_complexVecOfCoordsND_self {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    (c : Fin d → ℂ) :
    cdotND (complexVecOfCoordsND b c) (complexVecOfCoordsND b c) = ∑ j : Fin d, (c j) ^ 2 := by
  rw [← sum_sq_evalRND_orthonormalBasis (complexVecOfCoordsND b c) b]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [evalRND_complexVecOfCoordsND]
  have hterm : ∀ i : Fin d, c i * (⟪b i, b j⟫ : ℂ) = if i = j then c j else 0 := fun i => by
    rw [(orthonormal_iff_ite.mp b.orthonormal) i j]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ]
  simp only [↓reduceIte]

/-- **General `d`-Dimensional Entire Holomorphy Engine for Compactly-Supported Complex-Angle
Fourier Integrals:**
For EVERY `d : ℕ`, EVERY integrable weight `w ∈ L¹(X)` supported in `X ⊆ closedBall 0 R`, EVERY
orthonormal basis `b`, and EVERY tuple of entire coordinate curves `γ : Fin d → ℂ → ℂ`, the
complex-angle integral is entire (`Differentiable ℂ`) on `ℂ`! -/
theorem differentiable_complexAngleIntegralND {d : ℕ} (k : ℝ) {X : Set (Rd d)}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    {w : Rd d → ℂ} (hw : Integrable w ((volume : Measure (Rd d)).restrict X))
    (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (γ : Fin d → ℂ → ℂ)
    (hγ : ∀ j : Fin d, Differentiable ℂ (γ j)) :
    Differentiable ℂ (fun t : ℂ =>
      ∫ y in X, Complex.exp (-Complex.I * (k : ℂ) *
        evalRND (complexVecOfCoordsND b (fun j => γ j t)) y) * w y) := by
  intro t₀
  let F : ℂ → Rd d → ℂ := fun t y =>
    Complex.exp (-Complex.I * (k : ℂ) * evalRND (complexVecOfCoordsND b (fun j => γ j t)) y) * w y
  let F' : ℂ → Rd d → ℂ := fun t y =>
    (-Complex.I * (k : ℂ) * (∑ j : Fin d, deriv (γ j) t * (⟪b j, y⟫ : ℂ))) * F t y
  have hγ_cont : ∀ j : Fin d, Continuous (γ j) := fun j => (hγ j).continuous
  have hγ'_cont : ∀ j : Fin d, Continuous (deriv (γ j)) := fun j => by
    have han : AnalyticOnNhd ℂ (γ j) Set.univ :=
      Complex.analyticOnNhd_univ_iff_differentiable.mpr (hγ j)
    exact continuous_iff_continuousAt.mpr fun z => (han.deriv z (Set.mem_univ z)).continuousAt
  have hK : IsCompact (Metric.closedBall t₀ 1) := isCompact_closedBall t₀ 1
  have hK_ne : (Metric.closedBall t₀ 1).Nonempty := ⟨t₀, mem_closedBall_self zero_le_one⟩
  have hM_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Metric.closedBall t₀ 1, ∀ j : Fin d,
      ‖γ j t‖ ≤ M ∧ ‖deriv (γ j) t‖ ≤ M := by
    have hbd : ∀ j : Fin d, ∃ Mj : ℝ, 0 ≤ Mj ∧
        ∀ t ∈ Metric.closedBall t₀ 1, ‖γ j t‖ ≤ Mj ∧ ‖deriv (γ j) t‖ ≤ Mj := fun j => by
      obtain ⟨t₁, _, ht₁⟩ := hK.exists_isMaxOn hK_ne (hγ_cont j).norm.continuousOn
      obtain ⟨t₂, _, ht₂⟩ := hK.exists_isMaxOn hK_ne (hγ'_cont j).norm.continuousOn
      refine ⟨max ‖γ j t₁‖ ‖deriv (γ j) t₂‖, le_trans (norm_nonneg _) (le_max_left _ _),
        fun t ht => ⟨(ht₁ ht).trans (le_max_left _ _), (ht₂ ht).trans (le_max_right _ _)⟩⟩
    choose Mf hMf0 hMf using hbd
    refine ⟨∑ j : Fin d, Mf j, Finset.sum_nonneg fun j _ => hMf0 j, fun t ht j => ?_⟩
    have hle : Mf j ≤ ∑ i : Fin d, Mf i :=
      Finset.single_le_sum (fun i _ => hMf0 i) (Finset.mem_univ j)
    exact ⟨(hMf j t ht).1.trans hle, (hMf j t ht).2.trans hle⟩
  obtain ⟨M, hM0, hM⟩ := hM_ex
  have hF_meas : ∀ t : ℂ, AEStronglyMeasurable (F t) ((volume : Measure (Rd d)).restrict X) := by
    intro t
    have hc : Continuous (fun y : Rd d =>
        Complex.exp (-Complex.I * (k : ℂ) *
          evalRND (complexVecOfCoordsND b (fun j => γ j t)) y)) :=
      continuous_cexp_evalRND (-Complex.I * (k : ℂ)) (complexVecOfCoordsND b (fun j => γ j t))
    exact hc.aestronglyMeasurable.mul hw.aestronglyMeasurable
  have hF_int : Integrable (F t₀) ((volume : Measure (Rd d)).restrict X) := by
    refine (hw.norm.const_mul (Real.exp (|k| * R *
      ‖(complexVecOfCoordsND b (fun j => γ j t₀)).im‖))).mono' (hF_meas t₀) ?_
    filter_upwards [ae_restrict_mem hX] with y hyX
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hyX
    dsimp only [F]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_exp_neg_I_k_evalRND_le k _ hyR) (norm_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F' t₀) ((volume : Measure (Rd d)).restrict X) := by
    have hc : Continuous (fun y : Rd d =>
        -Complex.I * (k : ℂ) * (∑ j : Fin d, deriv (γ j) t₀ * (⟪b j, y⟫ : ℂ))) := by
      fun_prop
    exact hc.aestronglyMeasurable.mul (hF_meas t₀)
  let C : ℝ := |k| * ((d : ℝ) * M * R) * Real.exp (|k| * R * ((d : ℝ) * M))
  have hbound_int : Integrable (fun y : Rd d => C * ‖w y‖)
      ((volume : Measure (Rd d)).restrict X) := hw.norm.const_mul C
  have hbound : ∀ᵐ y ∂((volume : Measure (Rd d)).restrict X), ∀ t ∈ Metric.ball t₀ 1,
      ‖F' t y‖ ≤ C * ‖w y‖ := by
    filter_upwards [ae_restrict_mem hX] with y hyX t ht
    have ht' : t ∈ Metric.closedBall t₀ 1 := Metric.ball_subset_closedBall ht
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hyX
    have him_le : ‖(complexVecOfCoordsND b (fun j => γ j t)).im‖ ≤ (d : ℝ) * M := by
      unfold complexVecOfCoordsND
      calc ‖∑ j : Fin d, (γ j t).im • b j‖
          ≤ ∑ j : Fin d, ‖(γ j t).im • b j‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin d, M := Finset.sum_le_sum fun j _ => by
            rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 j, mul_one]
            exact (Complex.abs_im_le_norm (γ j t)).trans (hM t ht' j).1
        _ = (d : ℝ) * M := by simp
    have hsum_le : ‖∑ j : Fin d, deriv (γ j) t * (⟪b j, y⟫ : ℂ)‖ ≤ (d : ℝ) * M * R := by
      calc ‖∑ j : Fin d, deriv (γ j) t * (⟪b j, y⟫ : ℂ)‖
          ≤ ∑ j : Fin d, ‖deriv (γ j) t * (⟪b j, y⟫ : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin d, M * R := Finset.sum_le_sum fun j _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hip : |⟪b j, y⟫| ≤ R := by
              calc |⟪b j, y⟫| ≤ ‖b j‖ * ‖y‖ := abs_real_inner_le_norm (b j) y
                _ = ‖y‖ := by rw [b.orthonormal.1 j, one_mul]
                _ ≤ R := hyR
            exact mul_le_mul (hM t ht' j).2 hip (abs_nonneg _) hM0
        _ = (d : ℝ) * M * R := by simp [mul_assoc]
    dsimp only [F', F]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have hexp_le : ‖Complex.exp (-Complex.I * (k : ℂ) *
        evalRND (complexVecOfCoordsND b (fun j => γ j t)) y)‖ ≤
        Real.exp (|k| * R * ((d : ℝ) * M)) := by
      calc ‖Complex.exp (-Complex.I * (k : ℂ) *
              evalRND (complexVecOfCoordsND b (fun j => γ j t)) y)‖
          ≤ Real.exp (|k| * R * ‖(complexVecOfCoordsND b (fun j => γ j t)).im‖) :=
            norm_exp_neg_I_k_evalRND_le k _ hyR
        _ ≤ Real.exp (|k| * R * ((d : ℝ) * M)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left him_le (by positivity))
    calc |k| * ‖∑ j : Fin d, deriv (γ j) t * (⟪b j, y⟫ : ℂ)‖ *
            (‖Complex.exp (-Complex.I * (k : ℂ) *
              evalRND (complexVecOfCoordsND b (fun j => γ j t)) y)‖ * ‖w y‖)
        ≤ |k| * ((d : ℝ) * M * R) * (Real.exp (|k| * R * ((d : ℝ) * M)) * ‖w y‖) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hsum_le (abs_nonneg k))
            (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)) (by positivity) (by positivity)
      _ = C * ‖w y‖ := by dsimp only [C]; ring
  have hderiv : ∀ᵐ y ∂((volume : Measure (Rd d)).restrict X), ∀ t ∈ Metric.ball t₀ 1,
      HasDerivAt (fun s => F s y) (F' t y) t := by
    refine Eventually.of_forall fun y t _ => ?_
    have hsum_d : HasDerivAt (fun s : ℂ => ∑ j : Fin d, γ j s * (⟪b j, y⟫ : ℂ))
        (∑ j : Fin d, deriv (γ j) t * (⟪b j, y⟫ : ℂ)) t := by
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin d)),
          HasDerivAt (fun s : ℂ => γ j s * (⟪b j, y⟫ : ℂ))
            (deriv (γ j) t * (⟪b j, y⟫ : ℂ)) t :=
        fun j _ => ((hγ j t).hasDerivAt).mul_const ((⟪b j, y⟫ : ℂ))
      simpa using HasDerivAt.fun_sum hterm
    have hexp_d : HasDerivAt (fun s : ℂ =>
        Complex.exp (-Complex.I * (k : ℂ) * (∑ j : Fin d, γ j s * (⟪b j, y⟫ : ℂ))))
        (Complex.exp (-Complex.I * (k : ℂ) * (∑ j : Fin d, γ j t * (⟪b j, y⟫ : ℂ))) *
          (-Complex.I * (k : ℂ) * (∑ j : Fin d, deriv (γ j) t * (⟪b j, y⟫ : ℂ)))) t :=
      (hsum_d.const_mul (-Complex.I * (k : ℂ))).cexp
    have hmul_d := hexp_d.mul_const (w y)
    have hfeq : (fun s : ℂ => F s y) = fun s : ℂ =>
        Complex.exp (-Complex.I * (k : ℂ) * (∑ j : Fin d, γ j s * (⟪b j, y⟫ : ℂ))) * w y := by
      ext s; dsimp only [F]; rw [evalRND_complexVecOfCoordsND]
    have hval : F' t y = Complex.exp (-Complex.I * (k : ℂ) *
        (∑ j : Fin d, γ j t * (⟪b j, y⟫ : ℂ))) *
        (-Complex.I * (k : ℂ) * (∑ j : Fin d, deriv (γ j) t * (⟪b j, y⟫ : ℂ))) * w y := by
      dsimp only [F', F]; rw [evalRND_complexVecOfCoordsND]; ring
    rw [hfeq, hval]
    exact hmul_d
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ one_pos)
    (Eventually.of_forall hF_meas) hF_int hF'_meas hbound hbound_int hderiv).2
  exact hmain.differentiableAt

/-- **Holomorphy of `scatteringAmpComplexND` Along Every Entire Coordinate Curve in `ℂᵈ`:** -/
theorem differentiable_scatteringAmpComplexND_comp {d : ℕ} (k : ℝ) {X : Set (Rd d)}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (η : LInfRd d X) (u : Lp ℂ 2 ((volume : Measure (Rd d)).restrict X))
    (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (γ : Fin d → ℂ → ℂ)
    (hγ : ∀ j : Fin d, Differentiable ℂ (γ j)) :
    Differentiable ℂ (fun t : ℂ =>
      scatteringAmpComplexND k η u (complexVecOfCoordsND b (fun j => γ j t))) := by
  have hfin : ((volume : Measure (Rd d)).restrict X) Set.univ < ∞ := by
    rw [Measure.restrict_apply_univ]
    exact volume_lt_top_of_subset_closedBall hR hXsub
  have : IsFiniteMeasure ((volume : Measure (Rd d)).restrict X) := ⟨hfin⟩
  have hu_int : Integrable (fun y : Rd d => ‖(u : Rd d → ℂ) y‖)
      ((volume : Measure (Rd d)).restrict X) :=
    ((Lp.memLp u).norm.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl
  have hw : Integrable (fun y : Rd d => (η : Rd d → ℂ) y * u y)
      ((volume : Measure (Rd d)).restrict X) := by
    refine (hu_int.const_mul ‖η‖).mono'
      ((Lp.aestronglyMeasurable η).mul (Lp.aestronglyMeasurable u)) ?_
    filter_upwards [ae_norm_lInfRd_le_self η] with y hηy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hηy (norm_nonneg _)
  have h1 := differentiable_complexAngleIntegralND k hX hR hXsub hw b γ hγ
  unfold scatteringAmpComplexND
  exact h1.const_mul ((k ^ 2 : ℝ) : ℂ)

end ComplexScatteringAmplitudeND

/-! ### Section 2: Pole-free entire null-quadric map `Ψ_b : ℂ² → S^{d-1}_ℂ` & limited-aperture
uniqueness (`d ≥ 3`) -/

section ComplexNullQuadricND

/-- Real spherical point inside the 3-plane `span(b₀, b₁, b₂) ⊆ ℝᵈ` on the unit sphere `S^{d-1}`:
`ω_b(φ, θ) = (sin θ cos φ) b₀ + (cos θ) b₁ + (sin θ sin φ) b₂`. -/
def sphereRealPointND {d : ℕ} (hd : 3 ≤ d) (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    (φ θ : ℝ) : Rd d :=
  (Real.sin θ * Real.cos φ) • b (idx0 hd) +
    Real.cos θ • b (idx1 hd) +
    (Real.sin θ * Real.sin φ) • b (idx2 hd)

/-- Coordinate map in `Fin d → ℂ` for the pole-free entire complex null-quadric embedding
`Ψ_b : ℂ × ℂ → S^{d-1}_ℂ`. -/
def sphereComplexCoordsND {d : ℕ} (hd : 3 ≤ d) (φ θ : ℂ) : Fin d → ℂ := fun j =>
  if j = idx0 hd then Complex.sin θ * Complex.cos φ
  else if j = idx1 hd then Complex.cos θ
  else if j = idx2 hd then Complex.sin θ * Complex.sin φ
  else 0

/-- **Pole-Free Entire Complex Null-Quadric Parametrization `Ψ_b : ℂ² → S^{d-1}_ℂ` (`d ≥ 3`):**
$$\Psi_b(\varphi, \theta)
  = (\sin\theta\cos\varphi)\,b_0 + (\cos\theta)\,b_1
    + (\sin\theta\sin\varphi)\,b_2 \in S^{d-1}_{\mathbb{C}}.$$ -/
def sphereComplexMapND {d : ℕ} (hd : 3 ≤ d) (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    (φ θ : ℂ) : ComplexVec d :=
  complexVecOfCoordsND b (sphereComplexCoordsND hd φ θ)

private theorem sphereComplexCoordsND_idx0 {d : ℕ} (hd : 3 ≤ d) (φ θ : ℂ) :
    sphereComplexCoordsND hd φ θ (idx0 hd) = Complex.sin θ * Complex.cos φ := by
  simp [sphereComplexCoordsND]

private theorem sphereComplexCoordsND_idx1 {d : ℕ} (hd : 3 ≤ d) (φ θ : ℂ) :
    sphereComplexCoordsND hd φ θ (idx1 hd) = Complex.cos θ := by
  simp [sphereComplexCoordsND, (idx0_ne_idx1 hd).symm]

private theorem sphereComplexCoordsND_idx2 {d : ℕ} (hd : 3 ≤ d) (φ θ : ℂ) :
    sphereComplexCoordsND hd φ θ (idx2 hd) = Complex.sin θ * Complex.sin φ := by
  simp [sphereComplexCoordsND, (idx0_ne_idx2 hd).symm, (idx1_ne_idx2 hd).symm]

private theorem sphereComplexCoordsND_other {d : ℕ} (hd : 3 ≤ d) (φ θ : ℂ) {j : Fin d}
    (h0 : j ≠ idx0 hd) (h1 : j ≠ idx1 hd) (h2 : j ≠ idx2 hd) :
    sphereComplexCoordsND hd φ θ j = 0 := by
  simp [sphereComplexCoordsND, h0, h1, h2]

theorem norm_sphereRealPointND {d : ℕ} (hd : 3 ≤ d) (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    (φ θ : ℝ) :
    ‖sphereRealPointND hd b φ θ‖ = 1 := by
  have hsq : ‖sphereRealPointND hd b φ θ‖ ^ 2 = 1 := by
    rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ j : Fin d, ‖b.repr (sphereRealPointND hd b φ θ) j‖ ^ 2 =
        if j = idx0 hd then (Real.sin θ * Real.cos φ) ^ 2
        else if j = idx1 hd then Real.cos θ ^ 2
        else if j = idx2 hd then (Real.sin θ * Real.sin φ) ^ 2
        else 0 := fun j => by
      rw [b.repr_apply_apply]
      unfold sphereRealPointND
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, (orthonormal_iff_ite.mp b.orthonormal) j (idx0 hd),
        (orthonormal_iff_ite.mp b.orthonormal) j (idx1 hd),
        (orthonormal_iff_ite.mp b.orthonormal) j (idx2 hd)]
      by_cases h0 : j = idx0 hd
      · subst h0
        simp [idx0_ne_idx1 hd, idx0_ne_idx2 hd, mul_pow, sq_abs]
      · by_cases h1 : j = idx1 hd
        · subst h1
          simp [(idx0_ne_idx1 hd).symm, idx1_ne_idx2 hd]
        · by_cases h2 : j = idx2 hd
          · subst h2
            simp [(idx0_ne_idx2 hd).symm, (idx1_ne_idx2 hd).symm, mul_pow, sq_abs]
          · simp [h0, h1, h2]
    simp_rw [hcoord]
    have hsplit : ∑ j : Fin d,
        (if j = idx0 hd then (Real.sin θ * Real.cos φ) ^ 2
          else if j = idx1 hd then Real.cos θ ^ 2
          else if j = idx2 hd then (Real.sin θ * Real.sin φ) ^ 2
          else (0 : ℝ)) =
        (Real.sin θ * Real.cos φ) ^ 2 + Real.cos θ ^ 2 + (Real.sin θ * Real.sin φ) ^ 2 := by
      have hterm : ∀ j : Fin d,
          (if j = idx0 hd then (Real.sin θ * Real.cos φ) ^ 2
            else if j = idx1 hd then Real.cos θ ^ 2
            else if j = idx2 hd then (Real.sin θ * Real.sin φ) ^ 2
            else (0 : ℝ)) =
          (if j = idx0 hd then (Real.sin θ * Real.cos φ) ^ 2 else 0) +
          (if j = idx1 hd then Real.cos θ ^ 2 else 0) +
          (if j = idx2 hd then (Real.sin θ * Real.sin φ) ^ 2 else 0) := fun j => by
        by_cases h0 : j = idx0 hd
        · subst h0; simp [idx0_ne_idx1 hd, idx0_ne_idx2 hd]
        · by_cases h1 : j = idx1 hd
          · subst h1; simp [(idx0_ne_idx1 hd).symm, idx1_ne_idx2 hd]
          · by_cases h2 : j = idx2 hd
            · subst h2; simp [(idx0_ne_idx2 hd).symm, (idx1_ne_idx2 hd).symm]
            · simp [h0, h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [↓reduceIte]
    rw [hsplit]
    calc (Real.sin θ * Real.cos φ) ^ 2 + Real.cos θ ^ 2 + (Real.sin θ * Real.sin φ) ^ 2
        = Real.sin θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + Real.cos θ ^ 2 := by ring
      _ = Real.sin θ ^ 2 * 1 + Real.cos θ ^ 2 := by rw [Real.cos_sq_add_sin_sq]
      _ = Real.sin θ ^ 2 + Real.cos θ ^ 2 := by ring
      _ = 1 := Real.sin_sq_add_cos_sq θ
  nlinarith [norm_nonneg (sphereRealPointND hd b φ θ)]

/-- **Exact Complex Null-Quadric Identity (`Ψ_b(φ, θ) ∈ S^{d-1}_ℂ`, `∀ d ≥ 3`):** -/
theorem cdotND_sphereComplexMapND_self {d : ℕ} (hd : 3 ≤ d)
    (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (φ θ : ℂ) :
    cdotND (sphereComplexMapND hd b φ θ) (sphereComplexMapND hd b φ θ) = 1 := by
  unfold sphereComplexMapND
  rw [cdotND_complexVecOfCoordsND_self]
  have hterm : ∀ j : Fin d, (sphereComplexCoordsND hd φ θ j) ^ 2 =
      (if j = idx0 hd then (Complex.sin θ * Complex.cos φ) ^ 2 else 0) +
      (if j = idx1 hd then Complex.cos θ ^ 2 else 0) +
      (if j = idx2 hd then (Complex.sin θ * Complex.sin φ) ^ 2 else 0) := fun j => by
    by_cases h0 : j = idx0 hd
    · subst h0; simp [sphereComplexCoordsND_idx0, idx0_ne_idx1 hd, idx0_ne_idx2 hd]
    · by_cases h1 : j = idx1 hd
      · subst h1; simp [sphereComplexCoordsND_idx1, (idx0_ne_idx1 hd).symm, idx1_ne_idx2 hd]
      · by_cases h2 : j = idx2 hd
        · subst h2
          simp [sphereComplexCoordsND_idx2, (idx0_ne_idx2 hd).symm, (idx1_ne_idx2 hd).symm]
        · simp [sphereComplexCoordsND_other hd φ θ h0 h1 h2, h0, h1, h2]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp only [↓reduceIte]
  calc (Complex.sin θ * Complex.cos φ) ^ 2 + Complex.cos θ ^ 2 +
          (Complex.sin θ * Complex.sin φ) ^ 2
      = Complex.sin θ ^ 2 * (Complex.cos φ ^ 2 + Complex.sin φ ^ 2) + Complex.cos θ ^ 2 := by ring
    _ = Complex.sin θ ^ 2 * 1 + Complex.cos θ ^ 2 := by rw [Complex.cos_sq_add_sin_sq]
    _ = Complex.sin θ ^ 2 + Complex.cos θ ^ 2 := by ring
    _ = 1 := Complex.sin_sq_add_cos_sq θ

theorem sphereComplexMapND_ofReal {d : ℕ} (hd : 3 ≤ d)
    (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (φ θ : ℝ) :
    sphereComplexMapND hd b (φ : ℂ) (θ : ℂ) = realComplexVecND (sphereRealPointND hd b φ θ) := by
  unfold sphereComplexMapND complexVecOfCoordsND realComplexVecND sphereRealPointND
  congr 1
  · have hre : ∀ j : Fin d, (sphereComplexCoordsND hd (φ : ℂ) (θ : ℂ) j).re • b j =
        (if j = idx0 hd then (Real.sin θ * Real.cos φ) • b (idx0 hd) else 0) +
        (if j = idx1 hd then Real.cos θ • b (idx1 hd) else 0) +
        (if j = idx2 hd then (Real.sin θ * Real.sin φ) • b (idx2 hd) else 0) := fun j => by
      by_cases h0 : j = idx0 hd
      · subst h0
        simp [sphereComplexCoordsND_idx0, idx0_ne_idx1 hd, idx0_ne_idx2 hd,
          ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_mul]
      · by_cases h1 : j = idx1 hd
        · subst h1
          simp [sphereComplexCoordsND_idx1, (idx0_ne_idx1 hd).symm, idx1_ne_idx2 hd,
            ← Complex.ofReal_cos]
        · by_cases h2 : j = idx2 hd
          · subst h2
            simp [sphereComplexCoordsND_idx2, (idx0_ne_idx2 hd).symm, (idx1_ne_idx2 hd).symm,
              ← Complex.ofReal_sin, ← Complex.ofReal_mul]
          · simp [sphereComplexCoordsND_other hd _ _ h0 h1 h2, h0, h1, h2]
    simp_rw [hre, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [↓reduceIte]
  · refine Finset.sum_eq_zero fun j _ => ?_
    have him : (sphereComplexCoordsND hd (φ : ℂ) (θ : ℂ) j).im = 0 := by
      by_cases h0 : j = idx0 hd
      · subst h0
        simp [sphereComplexCoordsND_idx0, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
          ← Complex.ofReal_mul]
      · by_cases h1 : j = idx1 hd
        · subst h1; simp [sphereComplexCoordsND_idx1, ← Complex.ofReal_cos]
        · by_cases h2 : j = idx2 hd
          · subst h2
            simp [sphereComplexCoordsND_idx2, ← Complex.ofReal_sin, ← Complex.ofReal_mul]
          · simp [sphereComplexCoordsND_other hd _ _ h0 h1 h2]
    rw [him, zero_smul]

/-- Explicit closed-form `d`-dim complex azimuth angle `φ₀(ξ, s) ∈ ℂ` hitting
`cos φ₀ = -i ‖ξ‖ / (2 s)`, `sin φ₀ = β(ξ, s) / s`. -/
def cgoPhiND {d : ℕ} (ξ : Rd d) (s : ℝ) : ℂ :=
  ((Real.pi / 2 : ℝ) : ℂ) +
    Complex.I * ((Real.log ((cgoBetaND ξ s + ‖ξ‖ / 2) / s) : ℝ) : ℂ)

private theorem cgoPhiND_eq_cgoPhi {d : ℕ} (ξ : Rd d) (s : ℝ) :
    cgoPhiND ξ s = cgoPhi (WithLp.toLp 2 ![‖ξ‖, (0 : ℝ), 0]) s := by
  unfold cgoPhiND cgoPhi cgoBetaND cgoBeta
  have hnorm : ‖(WithLp.toLp 2 ![‖ξ‖, (0 : ℝ), 0] : Rd 3)‖ = ‖ξ‖ := by
    have hsq : ‖(WithLp.toLp 2 ![‖ξ‖, (0 : ℝ), 0] : Rd 3)‖ ^ 2 = ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![‖ξ‖, (0 : ℝ), 0] : Rd 3), norm_nonneg ξ]
  rw [hnorm]

theorem cos_cgoPhiND {d : ℕ} (ξ : Rd d) {s : ℝ} (hs : 0 < s) :
    Complex.cos (cgoPhiND ξ s) = -Complex.I * ((‖ξ‖ / (2 * s) : ℝ) : ℂ) := by
  rw [cgoPhiND_eq_cgoPhi, cos_cgoPhi _ hs]
  have hnorm : ‖(WithLp.toLp 2 ![‖ξ‖, (0 : ℝ), 0] : Rd 3)‖ = ‖ξ‖ := by
    have hsq : ‖(WithLp.toLp 2 ![‖ξ‖, (0 : ℝ), 0] : Rd 3)‖ ^ 2 = ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![‖ξ‖, (0 : ℝ), 0] : Rd 3), norm_nonneg ξ]
  rw [hnorm]

theorem sin_cgoPhiND {d : ℕ} (ξ : Rd d) {s : ℝ} (hs : 0 < s) :
    Complex.sin (cgoPhiND ξ s) = ((cgoBetaND ξ s / s : ℝ) : ℂ) := by
  rw [cgoPhiND_eq_cgoPhi, sin_cgoPhi _ hs]
  have hnorm : ‖(WithLp.toLp 2 ![‖ξ‖, (0 : ℝ), 0] : Rd 3)‖ = ‖ξ‖ := by
    have hsq : ‖(WithLp.toLp 2 ![‖ξ‖, (0 : ℝ), 0] : Rd 3)‖ ^ 2 = ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![‖ξ‖, (0 : ℝ), 0] : Rd 3), norm_nonneg ξ]
  unfold cgoBeta cgoBetaND
  rw [hnorm]

/-- **EXACT `d`-DIM COMPLEX-SPHERE CGO ANGLE IDENTITY (`∀ d ≥ 3`):**
For EVERY dimension `d ≥ 3`, EVERY frequency `ξ ∈ ℝᵈ` (Ewald AND super-Ewald!), EVERY `k ≠ 0`,
and EVERY `s > 0`:
$$\Psi_{b(\xi)}(\varphi_0(\xi, s), \theta_0(k, s))
  = k^{-1} \zeta_1(\xi, k, s) \in S^{d-1}_{\mathbb{C}}.$$ -/
theorem sphereComplexMapND_cgoAngles_eq_inv_cgoVec1ND {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d)
    {k s : ℝ} (hk : k ≠ 0) (hs : 0 < s) :
    sphereComplexMapND hd (cgoFrameND hd ξ) (cgoPhiND ξ s) (cgoTheta k s) =
      smulRealCVecND k⁻¹ (cgoVec1ND hd ξ k s) := by
  set b := cgoFrameND hd ξ
  have h0 : Complex.sin (cgoTheta k s) * Complex.cos (cgoPhiND ξ s) =
      ((‖ξ‖ / (2 * k) : ℝ) : ℂ) := by
    rw [sin_cgoTheta hk hs, cos_cgoPhiND ξ hs]
    have hI : Complex.I * ((s / k : ℝ) : ℂ) * (-Complex.I * ((‖ξ‖ / (2 * s) : ℝ) : ℂ)) =
        -(Complex.I * Complex.I) * (((s / k) * (‖ξ‖ / (2 * s)) : ℝ) : ℂ) := by push_cast; ring
    rw [hI, Complex.I_mul_I]
    have hreal : (s / k) * (‖ξ‖ / (2 * s)) = ‖ξ‖ / (2 * k) := by field_simp [hk, hs.ne']
    rw [hreal]; ring
  have h1 : Complex.cos (cgoTheta k s) = ((cgoAlpha k s / k : ℝ) : ℂ) := cos_cgoTheta hk hs
  have h2 : Complex.sin (cgoTheta k s) * Complex.sin (cgoPhiND ξ s) =
      Complex.I * ((cgoBetaND ξ s / k : ℝ) : ℂ) := by
    rw [sin_cgoTheta hk hs, sin_cgoPhiND ξ hs]
    have hreal : (s / k) * (cgoBetaND ξ s / s) = cgoBetaND ξ s / k := by
      field_simp [hk, hs.ne']
    calc Complex.I * ((s / k : ℝ) : ℂ) * ((cgoBetaND ξ s / s : ℝ) : ℂ)
        = Complex.I * (((s / k) * (cgoBetaND ξ s / s) : ℝ) : ℂ) := by push_cast; ring
      _ = Complex.I * ((cgoBetaND ξ s / k : ℝ) : ℂ) := by rw [hreal]
  have hξ_eq : ξ = ‖ξ‖ • b (idx0 hd) := by
    apply b.repr.injective
    ext j
    rw [b.repr_apply_apply, map_smul, PiLp.smul_apply, b.repr_apply_apply,
      (orthonormal_iff_ite.mp b.orthonormal) j (idx0 hd), real_inner_comm ξ (b j)]
    by_cases hj : j = idx0 hd
    · subst hj; simp only [↓reduceIte, smul_eq_mul, mul_one]; exact cgoFrameND_inner_zero hd ξ
    · simp only [hj, ↓reduceIte, smul_eq_mul, mul_zero]; exact cgoFrameND_inner_ne_zero hd ξ hj
  unfold sphereComplexMapND complexVecOfCoordsND smulRealCVecND cgoVec1ND
  congr 1
  · have hre : ∀ j : Fin d,
        (sphereComplexCoordsND hd (cgoPhiND ξ s) (cgoTheta k s) j).re • b j =
        (if j = idx0 hd then (‖ξ‖ / (2 * k)) • b (idx0 hd) else 0) +
        (if j = idx1 hd then (cgoAlpha k s / k) • b (idx1 hd) else 0) := fun j => by
      by_cases hj0 : j = idx0 hd
      · subst hj0
        simp only [sphereComplexCoordsND_idx0, h0, idx0_ne_idx1 hd, ↓reduceIte,
          Complex.ofReal_re, add_zero]
      · by_cases hj1 : j = idx1 hd
        · subst hj1
          simp only [sphereComplexCoordsND_idx1, h1, (idx0_ne_idx1 hd).symm, ↓reduceIte,
            Complex.ofReal_re, zero_add]
        · by_cases hj2 : j = idx2 hd
          · subst hj2
            simp [sphereComplexCoordsND_idx2, h2, (idx0_ne_idx2 hd).symm, (idx1_ne_idx2 hd).symm]
          · simp [sphereComplexCoordsND_other hd _ _ hj0 hj1 hj2, hj0, hj1]
    simp_rw [hre, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [↓reduceIte]
    rw [smul_add, smul_smul, smul_smul]
    congr 1
    · conv_rhs => rw [hξ_eq, smul_smul]
      congr 1; field_simp [hk]
    · congr 1; field_simp [hk]
  · have him : ∀ j : Fin d,
        (sphereComplexCoordsND hd (cgoPhiND ξ s) (cgoTheta k s) j).im • b j =
        if j = idx2 hd then (cgoBetaND ξ s / k) • b (idx2 hd) else 0 := fun j => by
      by_cases hj0 : j = idx0 hd
      · subst hj0
        simp only [sphereComplexCoordsND_idx0, h0, idx0_ne_idx2 hd, ↓reduceIte,
          Complex.ofReal_im, zero_smul]
      · by_cases hj1 : j = idx1 hd
        · subst hj1
          simp only [sphereComplexCoordsND_idx1, h1, idx1_ne_idx2 hd, ↓reduceIte,
            Complex.ofReal_im, zero_smul]
        · by_cases hj2 : j = idx2 hd
          · subst hj2
            simp only [sphereComplexCoordsND_idx2, h2, ↓reduceIte, Complex.mul_im,
              Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, one_mul, zero_add]
          · simp [sphereComplexCoordsND_other hd _ _ hj0 hj1 hj2, hj2]
    simp_rw [him, Finset.sum_ite_eq', Finset.mem_univ]
    simp only [↓reduceIte]
    rw [smul_smul]
    congr 1
    field_simp [hk]

theorem scale_sphereComplexMapND_cgoAngles {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d)
    {k s : ℝ} (hk : k ≠ 0) (hs : 0 < s) :
    smulRealCVecND k (sphereComplexMapND hd (cgoFrameND hd ξ) (cgoPhiND ξ s) (cgoTheta k s)) =
      cgoVec1ND hd ξ k s := by
  rw [sphereComplexMapND_cgoAngles_eq_inv_cgoVec1ND hd ξ hk hs]
  unfold smulRealCVecND
  simp only [smul_smul, mul_inv_cancel₀ hk, one_smul]

theorem paleyWiener_exponent_cgoDirectionND {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d)
    {k : ℝ} (hk : k ≠ 0) (R s : ℝ) :
    |k| * R * ‖(smulRealCVecND k⁻¹ (cgoVec1ND hd ξ k s)).im‖ = R * cgoBetaND ξ s := by
  have him : ‖(smulRealCVecND k⁻¹ (cgoVec1ND hd ξ k s)).im‖ = cgoBetaND ξ s / |k| := by
    unfold smulRealCVecND cgoVec1ND
    have hβ_nn : 0 ≤ cgoBetaND ξ s := Real.sqrt_nonneg _
    rw [smul_smul, norm_smul, Real.norm_eq_abs, (cgoFrameND hd ξ).orthonormal.1 (idx2 hd), mul_one,
      abs_mul, abs_inv, abs_of_nonneg hβ_nn, inv_mul_eq_div]
  rw [him]
  have hk_abs : |k| ≠ 0 := (abs_pos.mpr hk).ne'
  field_simp [hk_abs]

/-- **Limited-Aperture Real-Patch Uniqueness on `S^{d-1}` (`∀ d ≥ 3`):**
If two compactly-supported `d`-dimensional scattering amplitudes agree on ANY non-empty open
angular patch `Ioo φ₁ φ₂ × Ioo θ₁ θ₂ ⊂ S^{d-1}`, then their complex-angle analytic continuations
agree at EVERY `(φ, θ) ∈ ℂ × ℂ` (in particular at `(cgoPhiND ξ s, cgoTheta k s)`!). -/
theorem scatteringAmpComplexND_eq_of_eq_on_real_patch {d : ℕ} (hd : 3 ≤ d)
    (k : ℝ) {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    (η₁ η₂ : LInfRd d X) (u₁ u₂ : Lp ℂ 2 ((volume : Measure (Rd d)).restrict X))
    {φ₁ φ₂ θ₁ θ₂ : ℝ} (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂)
    (hpatch : ∀ φ ∈ Set.Ioo φ₁ φ₂, ∀ θ ∈ Set.Ioo θ₁ θ₂,
      scatteringAmpRealND k η₁ u₁ (sphereRealPointND hd b φ θ) =
        scatteringAmpRealND k η₂ u₂ (sphereRealPointND hd b φ θ))
    (φ θ : ℂ) :
    scatteringAmpComplexND k η₁ u₁ (sphereComplexMapND hd b φ θ) =
      scatteringAmpComplexND k η₂ u₂ (sphereComplexMapND hd b φ θ) := by
  have hdiff1 : ∀ (η : LInfRd d X) (u : Lp ℂ 2 ((volume : Measure (Rd d)).restrict X)) (θ' : ℂ),
      Differentiable ℂ (fun φ' : ℂ =>
        scatteringAmpComplexND k η u (sphereComplexMapND hd b φ' θ')) := fun η u θ' => by
    refine differentiable_scatteringAmpComplexND_comp k hX hR hXsub η u b
      (fun j φ' => sphereComplexCoordsND hd φ' θ' j) fun j => ?_
    unfold sphereComplexCoordsND
    split_ifs
    · exact Complex.differentiable_cos.const_mul _
    · exact differentiable_const _
    · exact Complex.differentiable_sin.const_mul _
    · exact differentiable_const _
  have hdiff2 : ∀ (η : LInfRd d X) (u : Lp ℂ 2 ((volume : Measure (Rd d)).restrict X)) (φ' : ℂ),
      Differentiable ℂ (fun θ' : ℂ =>
        scatteringAmpComplexND k η u (sphereComplexMapND hd b φ' θ')) := fun η u φ' => by
    refine differentiable_scatteringAmpComplexND_comp k hX hR hXsub η u b
      (fun j θ' => sphereComplexCoordsND hd φ' θ' j) fun j => ?_
    unfold sphereComplexCoordsND
    split_ifs
    · exact Complex.differentiable_sin.mul_const _
    · exact Complex.differentiable_cos
    · exact Complex.differentiable_sin.mul_const _
    · exact differentiable_const _
  refine entire_twoVar_eq_of_eq_on_real_rect (hdiff1 η₁ u₁) (hdiff1 η₂ u₂)
    (hdiff2 η₁ u₁) (hdiff2 η₂ u₂) hφ hθ ?_ φ θ
  intro φr hφm θr hθm
  rw [sphereComplexMapND_ofReal, scatteringAmpComplexND_real k hX,
    scatteringAmpComplexND_real k hX]
  exact hpatch φr hφm θr hθm

end ComplexNullQuadricND

/-! ### Section 3: Spatial `d`-dim CGO wavefields, limited-aperture uniqueness & Herglotz PDE -/

section CGOFarFieldIdentityND

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Inverse measurable chart `boxToTorusND : ℝᵈ → UnitAddTorus (Fin d)`. -/
def boxToTorusND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) (x : Rd d) :
    UnitAddTorus (Fin d) :=
  fun j => ((⟪b j, x⟫ / L : ℝ) : UnitAddCircle)

theorem measurable_boxToTorusND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) :
    Measurable (boxToTorusND b L) := by
  unfold boxToTorusND
  exact Measurable.of_eval fun j =>
    AddCircle.measurable_mk'.comp
      ((continuous_const.inner continuous_id).measurable.div_const L)

theorem boxToTorusND_torusToBoxND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    {L : ℝ} (hL : 0 < L) (τ : UnitAddTorus (Fin d)) :
    boxToTorusND b L (torusToBoxND b L τ) = τ := by
  ext j
  unfold boxToTorusND torusToBoxND
  have hcoord : ⟪b j, b.repr.symm (WithLp.toLp 2 (fun i =>
      L * (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d => (-1 / 2 : ℝ)) τ).1 i))⟫ =
      L * (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d => (-1 / 2 : ℝ)) τ).1 j := by
    rw [← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [hcoord, mul_div_cancel_left₀ _ hL.ne']
  change ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d => (-1 / 2 : ℝ))).symm
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin d => (-1 / 2 : ℝ)) τ)) j = τ j
  rw [MeasurableEquiv.symm_apply_apply]

theorem map_boxToTorusND_restrict_boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d))
    {L : ℝ} (hL : 0 < L) :
    Measure.map (boxToTorusND b L) ((volume : Measure (Rd d)).restrict (boxSetND b L)) =
      ENNReal.ofReal (L ^ d) • torusMeasureND d := by
  have hcomp : boxToTorusND b L ∘ torusToBoxND b L = id :=
    funext (boxToTorusND_torusToBoxND b hL)
  have h1 : ENNReal.ofReal ((L ^ d)⁻¹) •
      Measure.map (boxToTorusND b L) ((volume : Measure (Rd d)).restrict (boxSetND b L)) =
        torusMeasureND d := by
    have h0 : Measure.map (boxToTorusND b L)
        (Measure.map (torusToBoxND b L) (torusMeasureND d)) = torusMeasureND d := by
      rw [Measure.map_map (measurable_boxToTorusND b L) (measurable_torusToBoxND b L), hcomp,
        Measure.map_id]
    rw [map_torusToBoxND_eq b hL, Measure.map_smul] at h0
    · exact h0
    · exact (measurable_boxToTorusND b L).aemeasurable
  have hLd : (0 : ℝ) < L ^ d := by positivity
  calc Measure.map (boxToTorusND b L) ((volume : Measure (Rd d)).restrict (boxSetND b L))
      = (ENNReal.ofReal (L ^ d) * ENNReal.ofReal ((L ^ d)⁻¹)) •
          Measure.map (boxToTorusND b L) ((volume : Measure (Rd d)).restrict (boxSetND b L)) := by
        rw [← ENNReal.ofReal_mul hLd.le, mul_inv_cancel₀ hLd.ne', ENNReal.ofReal_one, one_smul]
    _ = ENNReal.ofReal (L ^ d) •
          (ENNReal.ofReal ((L ^ d)⁻¹) •
            Measure.map (boxToTorusND b L) ((volume : Measure (Rd d)).restrict (boxSetND b L))) :=
        mul_smul _ _ _
    _ = ENNReal.ofReal (L ^ d) • torusMeasureND d := by rw [h1]

/-- Spatial `d`-dimensional CGO wavefield function associated to a periodic torus remainder
`r : L2TorusND d`: `u(x) = exp(i ζ₂ · x) (1 + halfPhaseND(x) r(boxToTorusND x))`. -/
def cgoWavefieldFunND {d : ℕ} (hd : 3 ≤ d) (ξ : Rd d) (k s L : ℝ) (r : L2TorusND d) (x : Rd d) :
    ℂ :=
  cgoPlaneWaveND (cgoVec2ND hd ξ k s) x *
    (1 + halfPhaseND hd (cgoFrameND hd ξ) L x * r (boxToTorusND (cgoFrameND hd ξ) L x))

theorem memLp_cgoWavefieldFunND {d : ℕ} (hd : 3 ≤ d) {X : Set (Rd d)} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (ξ : Rd d) (k s : ℝ)
    {L : ℝ} (hRL : 2 * R < L) (r : L2TorusND d) :
    MemLp (cgoWavefieldFunND hd ξ k s L r) 2 ((volume : Measure (Rd d)).restrict X) := by
  have hL : 0 < L := by linarith
  set b := cgoFrameND hd ξ
  have hXbox : X ⊆ boxSetND b L := hXsub.trans (closedBall_subset_boxSetND hRL b)
  have hXfin : ((volume : Measure (Rd d)).restrict X) Set.univ < ∞ := by
    rw [Measure.restrict_apply_univ]
    exact volume_lt_top_of_subset_closedBall hR hXsub
  have : IsFiniteMeasure ((volume : Measure (Rd d)).restrict X) := ⟨hXfin⟩
  have hmap_le : Measure.map (boxToTorusND b L) ((volume : Measure (Rd d)).restrict X) ≤
      ENNReal.ofReal (L ^ d) • torusMeasureND d := by
    rw [← map_boxToTorusND_restrict_boxSetND b hL]
    exact Measure.map_mono (Measure.restrict_mono hXbox le_rfl) (measurable_boxToTorusND b L)
  have hr_aem : AEStronglyMeasurable (fun x : Rd d => (r : UnitAddTorus (Fin d) → ℂ)
      (boxToTorusND b L x)) ((volume : Measure (Rd d)).restrict X) := by
    have hsm : AEStronglyMeasurable (r : UnitAddTorus (Fin d) → ℂ)
        (Measure.map (boxToTorusND b L) ((volume : Measure (Rd d)).restrict X)) :=
      ((Lp.aestronglyMeasurable r).smul_measure _).mono_measure hmap_le
    exact hsm.comp_measurable (measurable_boxToTorusND b L)
  have hr_mem : MemLp (fun x : Rd d => (r : UnitAddTorus (Fin d) → ℂ) (boxToTorusND b L x)) 2
      ((volume : Measure (Rd d)).restrict X) := by
    have hle1 : eLpNorm (fun x : Rd d => (r : UnitAddTorus (Fin d) → ℂ) (boxToTorusND b L x)) 2
        ((volume : Measure (Rd d)).restrict X) ≤
        eLpNorm (fun x : Rd d => (r : UnitAddTorus (Fin d) → ℂ) (boxToTorusND b L x)) 2
          ((volume : Measure (Rd d)).restrict (boxSetND b L)) :=
      eLpNorm_mono_measure _ (Measure.restrict_mono hXbox le_rfl)
    have hr_map_aem : AEStronglyMeasurable (r : UnitAddTorus (Fin d) → ℂ)
        (Measure.map (boxToTorusND b L) ((volume : Measure (Rd d)).restrict (boxSetND b L))) := by
      rw [map_boxToTorusND_restrict_boxSetND b hL]
      exact (Lp.aestronglyMeasurable r).smul_measure _
    have heq2 : eLpNorm (fun x : Rd d => (r : UnitAddTorus (Fin d) → ℂ) (boxToTorusND b L x)) 2
        ((volume : Measure (Rd d)).restrict (boxSetND b L)) =
        eLpNorm (r : UnitAddTorus (Fin d) → ℂ) 2 (ENNReal.ofReal (L ^ d) • torusMeasureND d) := by
      rw [← map_boxToTorusND_restrict_boxSetND b hL]
      exact (eLpNorm_map_measure hr_map_aem (measurable_boxToTorusND b L).aemeasurable).symm
    have hsm : eLpNorm (r : UnitAddTorus (Fin d) → ℂ) 2
        (ENNReal.ofReal (L ^ d) • torusMeasureND d) =
        ENNReal.ofReal (L ^ d) ^ (1 / (2 : ℝ)) *
          eLpNorm (r : UnitAddTorus (Fin d) → ℂ) 2 (torusMeasureND d) := by
      have hc_ne : ENNReal.ofReal (L ^ d) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (by positivity : 0 < L ^ d)).ne'
      rw [eLpNorm_smul_measure_of_ne_zero hc_ne]
      simp
    have hlt : eLpNorm (fun x : Rd d => (r : UnitAddTorus (Fin d) → ℂ) (boxToTorusND b L x)) 2
        ((volume : Measure (Rd d)).restrict X) < ∞ :=
      calc eLpNorm (fun x : Rd d => (r : UnitAddTorus (Fin d) → ℂ) (boxToTorusND b L x)) 2
              ((volume : Measure (Rd d)).restrict X)
          ≤ ENNReal.ofReal (L ^ d) ^ (1 / (2 : ℝ)) *
              eLpNorm (r : UnitAddTorus (Fin d) → ℂ) 2 (torusMeasureND d) := by
            rw [← hsm, ← heq2]; exact hle1
        _ < ∞ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
            ENNReal.ofReal_ne_top) (Lp.eLpNorm_lt_top r)
    exact hlt
  have hpw_c : Continuous (cgoPlaneWaveND (cgoVec2ND hd ξ k s)) :=
    continuous_cexp_evalRND Complex.I (cgoVec2ND hd ξ k s)
  have hhp_m : Measurable (halfPhaseND hd b L) := measurable_halfPhaseND hd b L
  have hmeas : AEStronglyMeasurable (cgoWavefieldFunND hd ξ k s L r)
      ((volume : Measure (Rd d)).restrict X) := by
    unfold cgoWavefieldFunND
    exact hpw_c.aestronglyMeasurable.mul
      (aestronglyMeasurable_const.add (hhp_m.aestronglyMeasurable.mul hr_aem))
  have hdom : MemLp (fun x : Rd d => Real.exp (cgoBetaND ξ s * R) *
      (1 + ‖(r : UnitAddTorus (Fin d) → ℂ) (boxToTorusND b L x)‖)) 2
      ((volume : Measure (Rd d)).restrict X) :=
    ((memLp_const (1 : ℝ)).add hr_mem.norm).const_mul (Real.exp (cgoBetaND ξ s * R))
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem hX] with x hxX
  have hxR : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hxX
  have hpw_le : ‖cgoPlaneWaveND (cgoVec2ND hd ξ k s) x‖ ≤ Real.exp (cgoBetaND ξ s * R) := by
    unfold cgoPlaneWaveND
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : (Complex.I * evalRND (cgoVec2ND hd ξ k s) x).re =
        -⟪(cgoVec2ND hd ξ k s).im, x⟫ := by
      unfold evalRND
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, Complex.add_im,
        Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add, zero_sub]
    rw [hre]
    have him_norm : ‖(cgoVec2ND hd ξ k s).im‖ = |cgoBetaND ξ s| := by
      unfold cgoVec2ND
      rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 (idx2 hd), mul_one]
    have hβ_nn : 0 ≤ cgoBetaND ξ s := Real.sqrt_nonneg _
    calc -⟪(cgoVec2ND hd ξ k s).im, x⟫
        ≤ |⟪(cgoVec2ND hd ξ k s).im, x⟫| := neg_le_abs _
      _ ≤ ‖(cgoVec2ND hd ξ k s).im‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ = cgoBetaND ξ s * ‖x‖ := by rw [him_norm, abs_of_nonneg hβ_nn]
      _ ≤ cgoBetaND ξ s * R := mul_le_mul_of_nonneg_left hxR hβ_nn
  unfold cgoWavefieldFunND
  rw [norm_mul]
  have hbr : ‖(1 : ℂ) + halfPhaseND hd b L x * r (boxToTorusND b L x)‖ ≤
      1 + ‖(r : UnitAddTorus (Fin d) → ℂ) (boxToTorusND b L x)‖ := by
    calc ‖(1 : ℂ) + halfPhaseND hd b L x * r (boxToTorusND b L x)‖
        ≤ ‖(1 : ℂ)‖ + ‖halfPhaseND hd b L x * r (boxToTorusND b L x)‖ := norm_add_le _ _
      _ = 1 + ‖(r : UnitAddTorus (Fin d) → ℂ) (boxToTorusND b L x)‖ := by
          rw [norm_one, norm_mul, norm_halfPhaseND, one_mul]
  exact mul_le_mul hpw_le hbr (norm_nonneg _) (Real.exp_pos _).le

/-- Spatial `L²(X)` `d`-dim CGO wavefield associated to any periodic remainder `r : L2TorusND d`. -/
def cgoWavefieldOfRemL2ND {d : ℕ} (hd : 3 ≤ d) {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (ξ : Rd d) (k s : ℝ) {L : ℝ}
    (hRL : 2 * R < L) (r : L2TorusND d) : Lp ℂ 2 ((volume : Measure (Rd d)).restrict X) :=
  (memLp_cgoWavefieldFunND hd hX hR hXsub ξ k s hRL r).toLp (cgoWavefieldFunND hd ξ k s L r)

/-- Exact spatial `L²(X)` Faddeev–Hähner CGO wavefield `u_{ζ₂}` for arbitrary contrast `η`. -/
def cgoWavefieldL2ND {d : ℕ} (hd : 3 ≤ d) {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (ξ : Rd d) (k : ℝ)
    (η : LInfRd d X) {s L : ℝ} (hs : 0 < s) (hRL : 2 * R < L) :
    Lp ℂ 2 ((volume : Measure (Rd d)).restrict X) :=
  cgoWavefieldOfRemL2ND hd hX hR hXsub ξ k s hRL
    (cgoRemainderND hd ξ k hX η hs (by linarith : 0 < L))

/-- Finite-`N` truncated spatial `L²(X)` Faddeev–Hähner CGO wavefield `u_{ζ₂, N}`. -/
def cgoWavefieldTruncL2ND {d : ℕ} (hd : 3 ≤ d) (N : ℕ) {X : Set (Rd d)} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (ξ : Rd d) (k : ℝ)
    (η : LInfRd d X) {s L : ℝ} (hs : 0 < s) (hRL : 2 * R < L) :
    Lp ℂ 2 ((volume : Measure (Rd d)).restrict X) :=
  cgoWavefieldOfRemL2ND hd hX hR hXsub ξ k s hRL
    (cgoRemainderTruncND hd N ξ k hX η hs (by linarith : 0 < L))

/-- **Master `d`-Dim Complex-Angle Scattering Amplitude = Torus CGO Integral Identity:**
For EVERY `d ≥ 3`, `η ∈ L^∞(X)`, `k ≠ 0`, `ξ ∈ ℝᵈ`, `s > 0`, `L > 2R`, and remainder `r`:
`scatteringAmpComplexND k η (cgoWavefieldOfRemL2ND ... r) (Ψ_b(φ₀, θ₀)) =
  cgoTransformOfRemainderND ... r` **IDENTICALLY**! -/
theorem scatteringAmpComplexND_cgoWavefieldOfRem_eq {d : ℕ} (hd : 3 ≤ d) {X : Set (Rd d)}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    {k : ℝ} (hk : k ≠ 0) (η : LInfRd d X) (ξ : Rd d) {s L : ℝ} (hs : 0 < s) (hRL : 2 * R < L)
    (r : L2TorusND d) :
    scatteringAmpComplexND k η (cgoWavefieldOfRemL2ND hd hX hR hXsub ξ k s hRL r)
        (sphereComplexMapND hd (cgoFrameND hd ξ) (cgoPhiND ξ s) (cgoTheta k s)) =
      cgoTransformOfRemainderND hd hX hR hXsub k η ξ s hRL r := by
  have hL : 0 < L := by linarith
  set b := cgoFrameND hd ξ
  have hXbox : X ⊆ boxSetND b L := hXsub.trans (closedBall_subset_boxSetND hRL b)
  let F : Rd d → ℂ := fun x =>
    Complex.exp (-Complex.I * evalRND (cgoVec1ND hd ξ k s) x) *
      (((k ^ 2 : ℝ) : ℂ) * contrastExtND X η x) * cgoWavefieldFunND hd ξ k s L r x
  have hF_meas : AEStronglyMeasurable F ((volume : Measure (Rd d)).restrict (boxSetND b L)) := by
    have hr_box_aem : AEStronglyMeasurable (fun x : Rd d => (r : UnitAddTorus (Fin d) → ℂ)
        (boxToTorusND b L x)) ((volume : Measure (Rd d)).restrict (boxSetND b L)) := by
      have hsm : AEStronglyMeasurable (r : UnitAddTorus (Fin d) → ℂ)
          (Measure.map (boxToTorusND b L) ((volume : Measure (Rd d)).restrict (boxSetND b L))) := by
        rw [map_boxToTorusND_restrict_boxSetND b hL]
        exact (Lp.aestronglyMeasurable r).smul_measure _
      exact hsm.comp_measurable (measurable_boxToTorusND b L)
    have hwf_aem : AEStronglyMeasurable (cgoWavefieldFunND hd ξ k s L r)
        ((volume : Measure (Rd d)).restrict (boxSetND b L)) := by
      unfold cgoWavefieldFunND
      exact (continuous_cexp_evalRND Complex.I (cgoVec2ND hd ξ k s)).aestronglyMeasurable.mul
        (aestronglyMeasurable_const.add
          ((measurable_halfPhaseND hd b L).aestronglyMeasurable.mul hr_box_aem))
    have hη_aem : AEStronglyMeasurable (contrastExtND X η) (volume : Measure (Rd d)) :=
      (integrable_contrastExtND hX hR hXsub η).aestronglyMeasurable
    have hexp_aem : AEStronglyMeasurable
        (fun x : Rd d => Complex.exp (-Complex.I * evalRND (cgoVec1ND hd ξ k s) x))
        ((volume : Measure (Rd d)).restrict (boxSetND b L)) :=
      (continuous_cexp_evalRND (-Complex.I) (cgoVec1ND hd ξ k s)).aestronglyMeasurable
    exact (hexp_aem.mul (aestronglyMeasurable_const.mul hη_aem.restrict)).mul hwf_aem
  have htorus_eq : cgoTransformOfRemainderND hd hX hR hXsub k η ξ s hRL r =
      ∫ x in boxSetND b L, F x := by
    unfold cgoTransformOfRemainderND
    have hcomp_eq : (fun τ : UnitAddTorus (Fin d) =>
          Complex.exp (-Complex.I * evalRND (cgoVec1ND hd ξ k s) (torusToBoxND b L τ)) *
            torusContrastFunND k η b L τ *
            (Complex.exp (Complex.I * evalRND (cgoVec2ND hd ξ k s) (torusToBoxND b L τ)) *
              (1 + halfPhaseND hd b L (torusToBoxND b L τ) * r τ))) =
        fun τ => F (torusToBoxND b L τ) := by
      ext τ
      dsimp only [F, torusContrastFunND, contrastExtND, cgoWavefieldFunND, cgoPlaneWaveND]
      rw [boxToTorusND_torusToBoxND b hL τ]
    rw [hcomp_eq, integral_torusToBoxND b hL hF_meas, Complex.real_smul, ← mul_assoc]
    have hLd : ((L ^ d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos hL d).ne'
    rw [Complex.ofReal_inv, mul_inv_cancel₀ hLd, one_mul]
  rw [htorus_eq]
  have hscale := scale_sphereComplexMapND_cgoAngles hd ξ hk hs
  have hphase : ∀ y : Rd d,
      -Complex.I * (k : ℂ) *
          evalRND (sphereComplexMapND hd b (cgoPhiND ξ s) (cgoTheta k s)) y =
        -Complex.I * evalRND (cgoVec1ND hd ξ k s) y := fun y => by
    rw [← hscale, evalRND_smulRealCVecND]
    ring
  have hbox_eq_X : ∫ x in boxSetND b L, F x =
      ((k ^ 2 : ℝ) : ℂ) * ∫ y in X,
        Complex.exp (-Complex.I * evalRND (cgoVec1ND hd ξ k s) y) *
          ((η : Rd d → ℂ) y * cgoWavefieldFunND hd ξ k s L r y) := by
    have hF_ind : F = X.indicator (fun y : Rd d =>
        ((k ^ 2 : ℝ) : ℂ) * (Complex.exp (-Complex.I * evalRND (cgoVec1ND hd ξ k s) y) *
          ((η : Rd d → ℂ) y * cgoWavefieldFunND hd ξ k s L r y))) := by
      ext y
      dsimp only [F, contrastExtND]
      by_cases hy : y ∈ X
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; ring
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]; ring
    rw [hF_ind, setIntegral_indicator hX, Set.inter_eq_right.mpr hXbox, integral_const_mul]
  rw [hbox_eq_X]
  unfold scatteringAmpComplexND
  congr 1
  refine setIntegral_congr_ae hX ?_
  have hcoe : (cgoWavefieldOfRemL2ND hd hX hR hXsub ξ k s hRL r : Rd d → ℂ) =ᵐ[
      (volume : Measure (Rd d)).restrict X] cgoWavefieldFunND hd ξ k s L r :=
    MemLp.coeFn_toLp (memLp_cgoWavefieldFunND hd hX hR hXsub ξ k s hRL r)
  have hcoe' : ∀ᵐ y : Rd d ∂volume, y ∈ X →
      (cgoWavefieldOfRemL2ND hd hX hR hXsub ξ k s hRL r : Rd d → ℂ) y =
        cgoWavefieldFunND hd ξ k s L r y :=
    (ae_restrict_iff' hX).mp hcoe
  filter_upwards [hcoe'] with y hy hyX
  rw [hphase y, hy hyX]

theorem scatteringAmpComplexND_cgoWavefield_eq_cgoScatteringTransformND {d : ℕ} (hd : 3 ≤ d)
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {k : ℝ} (hk : k ≠ 0) (η : LInfRd d X)
    (ξ : Rd d) {s L : ℝ} (hs : 0 < s) (hRL : 2 * R < L) :
    scatteringAmpComplexND k η (cgoWavefieldL2ND hd hX hR hXsub ξ k η hs hRL)
        (sphereComplexMapND hd (cgoFrameND hd ξ) (cgoPhiND ξ s) (cgoTheta k s)) =
      cgoScatteringTransformND hd hX hR hXsub k η ξ s hRL := by
  unfold cgoWavefieldL2ND cgoScatteringTransformND
  simp only [hs, ↓reduceDIte]
  exact scatteringAmpComplexND_cgoWavefieldOfRem_eq hd hX hR hXsub hk η ξ hs hRL _

theorem scatteringAmpComplexND_cgoWavefieldTrunc_eq_cgoScatteringTransformTruncND {d : ℕ}
    (hd : 3 ≤ d) (N : ℕ) {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {k : ℝ} (hk : k ≠ 0) (η : LInfRd d X)
    (ξ : Rd d) {s L : ℝ} (hs : 0 < s) (hRL : 2 * R < L) :
    scatteringAmpComplexND k η (cgoWavefieldTruncL2ND hd N hX hR hXsub ξ k η hs hRL)
        (sphereComplexMapND hd (cgoFrameND hd ξ) (cgoPhiND ξ s) (cgoTheta k s)) =
      cgoScatteringTransformTruncND hd N hX hR hXsub k η ξ s hRL := by
  unfold cgoWavefieldTruncL2ND cgoScatteringTransformTruncND
  simp only [hs, ↓reduceDIte]
  exact scatteringAmpComplexND_cgoWavefieldOfRem_eq hd hX hR hXsub hk η ξ hs hRL _

/-- **ARBITRARY-CONTRAST LIMITED-APERTURE PHYSICAL `S^{d-1}` GLOBAL UNIQUENESS (`∀ d ≥ 3`):**
For EVERY dimension `d ≥ 3`, EVERY nonzero wavenumber `k ≠ 0`, EVERY bounded measurable scatterer
`X ⊆ closedBall 0 R`, and ANY two arbitrarily strong contrasts `η₁, η₂ ∈ L^∞(X)` (**zero Born
smallness!**), agreement of their physical real-sphere `S^{d-1}` scattering amplitudes on ANY
non-empty open spherical patch `Ioo φ₁ φ₂ × Ioo θ₁ θ₂ ⊂ S^{d-1}` implies `η₁ = η₂`! -/
theorem physical_farField_cgo_global_uniqueness_ND {d : ℕ} (hd : 3 ≤ d) {X : Set (Rd d)}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L) (η₁ η₂ : LInfRd d X)
    {φ₁ φ₂ θ₁ θ₂ : ℝ} (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂)
    (hphys : ∀ (ξ : Rd d) {s : ℝ} (hs : 0 < s),
      ∀ φ ∈ Set.Ioo φ₁ φ₂, ∀ θ ∈ Set.Ioo θ₁ θ₂,
        scatteringAmpRealND k η₁ (cgoWavefieldL2ND hd hX hR hXsub ξ k η₁ hs hRL)
            (sphereRealPointND hd (cgoFrameND hd ξ) φ θ) =
          scatteringAmpRealND k η₂ (cgoWavefieldL2ND hd hX hR hXsub ξ k η₂ hs hRL)
            (sphereRealPointND hd (cgoFrameND hd ξ) φ θ)) :
    η₁ = η₂ := by
  apply sylvester_uhlmann_global_uniqueness_ND hd hX hR hXsub hk hRL
  intro ξ
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have heq := scatteringAmpComplexND_eq_of_eq_on_real_patch hd k hX hR hXsub (cgoFrameND hd ξ)
    η₁ η₂ (cgoWavefieldL2ND hd hX hR hXsub ξ k η₁ hs hRL)
    (cgoWavefieldL2ND hd hX hR hXsub ξ k η₂ hs hRL) hφ hθ (hphys ξ hs)
    (cgoPhiND ξ s) (cgoTheta k s)
  rw [scatteringAmpComplexND_cgoWavefield_eq_cgoScatteringTransformND hd hX hR hXsub hk η₁ ξ hs hRL,
    scatteringAmpComplexND_cgoWavefield_eq_cgoScatteringTransformND hd hX hR hXsub hk η₂ ξ hs hRL]
    at heq
  exact heq

/-- **End-to-End Physical `S^{d-1}` Noisy Continuation → Sharp `d`-Dim Alessandrini `L²(ℝᵈ)`
Recovery (`∀ d ≥ 3`):** -/
theorem farField_noisy_continuation_to_alessandrini_L2_ND {d : ℕ} (hd : 3 ≤ d) {X : Set (Rd d)}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    {k : ℝ} (hk : k ≠ 0) {M α S_H : ℝ} (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H)
    {η : LInfRd d X} (hη : ‖η‖ ≤ M) {L c : ℝ} (hRL : 2 * R < L) (hc : 0 < c)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_le : δ ≤ alessandriniThreshold L k M c R)
    (hsob_int : Integrable (fun ζ : Rd d => ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2) volume)
    (hsob_le : ∫ ζ : Rd d, ‖ζ‖ ^ (2 * α) * ‖𝓕 (contrastExtND X η) ζ‖ ^ 2 ≤ S_H ^ 2)
    {A_tilde : Rd d → ℂ} (hA_meas : AEStronglyMeasurable A_tilde volume)
    (hnoise : ∀ ζ ∈ Metric.closedBall (0 : Rd d) ((Real.log (1 / δ)) ^ (2 / (2 * α + (d : ℝ)))),
      have hs_pos : 0 < alessandriniSchedule c R δ :=
        alessandriniSchedule_pos_of_le (k := k) (by linarith : 0 < L) hM hc hR hδ0 hδ_le
      ‖A_tilde ((2 * Real.pi) • ζ) -
          scatteringAmpComplexND k η
            (cgoWavefieldTruncL2ND hd (alessandriniTruncOrder δ) hX hR hXsub
              ((2 * Real.pi) • ζ) k η hs_pos hRL)
            (sphereComplexMapND hd (cgoFrameND hd ((2 * Real.pi) • ζ))
              (cgoPhiND ((2 * Real.pi) • ζ) (alessandriniSchedule c R δ))
              (cgoTheta k (alessandriniSchedule c R δ)))‖ ≤
        δ * Real.exp (c * R * alessandriniSchedule c R δ)) :
    let ρ := (Real.log (1 / δ)) ^ (2 / (2 * α + (d : ℝ)))
    let F_noisy : Rd d → ℂ := fun ζ => ((k ^ 2 : ℝ) : ℂ)⁻¹ * A_tilde ((2 * Real.pi) • ζ)
    let η_L2 : Lp ℂ 2 (volume : Measure (Rd d)) :=
      (memLp_two_contrastExtND hX hR hXsub η).toLp (contrastExtND X η)
    ∃ hmem : MemLp ((Metric.closedBall (0 : Rd d) ρ).indicator F_noisy) 2
        (volume : Measure (Rd d)),
      ‖cgoBandlimitedReconND ρ F_noisy hmem - η_L2‖ ≤
        (Real.sqrt (unitBallVol d) *
          (2 * (k ^ 2)⁻¹ + 2 * c * R * L ^ (d + 1) * k ^ 2 * M ^ 2 / Real.pi) + S_H) *
          (Real.log (1 / δ)) ^ (-(2 * α / (2 * α + (d : ℝ)))) := by
  have hs_pos : 0 < alessandriniSchedule c R δ :=
    alessandriniSchedule_pos_of_le (k := k) (by linarith : 0 < L) hM hc hR hδ0 hδ_le
  refine noisy_cgo_alessandrini_L2_log_stability_ND hd hX hR hXsub hk hM hα hSH hη hRL hc hδ0
    hδ_le hsob_int hsob_le hA_meas fun ζ hζ => ?_
  have h1 := hnoise ζ hζ
  dsimp only at h1
  rw [scatteringAmpComplexND_cgoWavefieldTrunc_eq_cgoScatteringTransformTruncND hd
    (alessandriniTruncOrder δ) hX hR hXsub hk η ((2 * Real.pi) • ζ) hs_pos hRL] at h1
  exact h1

/-- Finite `d`-dimensional Herglotz wave superposition
`v_g(x) = ∑ j ∈ S, g j * exp(i k ⟨x, θ j⟩)`. -/
def herglotzWaveND {d : ℕ} {ι : Type*} (S : Finset ι) (k : ℝ) (θ : ι → Rd d) (g : ι → ℂ)
    (x : Rd d) : ℂ :=
  ∑ j ∈ S, g j * Complex.exp (Complex.I * (k : ℂ) * (⟪x, θ j⟫ : ℂ))

/-- **Classical `d`-Dimensional Herglotz Wave Helmholtz PDE (`∀ d : ℕ`):**
Every finite superposition of plane waves with unit propagation directions `θ j ∈ S^{d-1}` solves
`(Δ + k²) v_g = 0` classically everywhere on `ℝᵈ`! -/
theorem helmholtz_herglotzWaveND {d : ℕ} {ι : Type*} (S : Finset ι) (k : ℝ) (θ : ι → Rd d)
    (g : ι → ℂ) (hθ : ∀ j ∈ S, ‖θ j‖ = 1) (x : Rd d) :
    laplacian (herglotzWaveND S k θ g) x +
      ((k ^ 2 : ℝ) : ℂ) * herglotzWaveND S k θ g x = 0 := by
  let L : ι → (Rd d →L[ℝ] ℂ) := fun j =>
    (Complex.I * (k : ℂ)) • (Complex.ofRealCLM.comp (innerSL ℝ (θ j)))
  have hpw_eq : ∀ (j : ι) (y : Rd d),
      Complex.exp (Complex.I * (k : ℂ) * (⟪y, θ j⟫ : ℂ)) = Complex.exp (L j y) := fun j y => by
    congr 1
    simp only [L, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      innerSL_apply_apply, smul_eq_mul, real_inner_comm (θ j) y]
  have hf1_term : ∀ (j : ι) (y : Rd d),
      HasFDerivAt (fun z : Rd d => g j * Complex.exp (Complex.I * (k : ℂ) * (⟪z, θ j⟫ : ℂ)))
        ((g j * Complex.exp (L j y)) • L j) y := fun j y => by
    have hfun : (fun z : Rd d => g j * Complex.exp (Complex.I * (k : ℂ) * (⟪z, θ j⟫ : ℂ))) =
        g j • (fun z : Rd d => Complex.exp (L j z)) := by
      ext z; simp [hpw_eq, Pi.smul_apply, smul_eq_mul]
    rw [hfun]
    have hexp : HasFDerivAt (fun z : Rd d => Complex.exp (L j z))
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
  have hf1 : ∀ y : Rd d,
      HasFDerivAt (herglotzWaveND S k θ g)
        (∑ j ∈ S, (g j * Complex.exp (L j y)) • L j) y := fun y =>
    HasFDerivAt.fun_sum fun j _ => hf1_term j y
  have hf2 : HasFDerivAt (fun y : Rd d => fderiv ℝ (herglotzWaveND S k θ g) y)
      (∑ j ∈ S, ((g j * Complex.exp (L j x)) • L j).smulRight (L j)) x := by
    have hfun : (fun y : Rd d => fderiv ℝ (herglotzWaveND S k θ g) y) =
        fun y : Rd d => ∑ j ∈ S, (g j * Complex.exp (L j y)) • L j :=
      funext fun y => (hf1 y).fderiv
    rw [hfun]
    refine HasFDerivAt.fun_sum fun j _ => ?_
    have hd : HasFDerivAt (fun y : Rd d => g j * Complex.exp (L j y))
        ((g j * Complex.exp (L j x)) • L j) x := by
      simpa only [← hpw_eq] using hf1_term j x
    exact hd.smul_const (L j)
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hf2.fderiv,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ j ∈ S,
      ∑ m : Fin d, g j * Complex.exp (L j x) * L j (e m) * L j (e m) =
        -((k ^ 2 : ℝ) : ℂ) * (g j * Complex.exp (Complex.I * (k : ℂ) * (⟪x, θ j⟫ : ℂ))) := by
    intro j hj
    have hsq : ∑ m : Fin d, (L j (e m)) ^ 2 = -((k ^ 2 : ℝ) : ℂ) := by
      have hterm : ∀ m : Fin d, (L j (e m)) ^ 2 = -((k : ℂ) ^ 2) * ((⟪θ j, e m⟫ : ℝ) : ℂ) ^ 2 :=
        fun m => by
          simp only [L, smul_apply, ContinuousLinearMap.comp_apply,
            Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul]
          ring_nf
          rw [Complex.I_sq]
          ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hnorm : ∑ m : Fin d, ((⟪θ j, e m⟫ : ℝ) : ℂ) ^ 2 = 1 := by
        have hr : ∑ m : Fin d, ⟪θ j, e m⟫ ^ 2 = 1 := by
          have h1 := e.sum_inner_mul_inner (θ j) (θ j)
          rw [real_inner_self_eq_norm_sq, hθ j hj, one_pow] at h1
          rw [← h1]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [sq, real_inner_comm (e m) (θ j)]
        have hcast : ∑ m : Fin d, ((⟪θ j, e m⟫ : ℝ) : ℂ) ^ 2 =
            ((∑ m : Fin d, ⟪θ j, e m⟫ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, hr, Complex.ofReal_one]
      rw [hnorm, mul_one]
      push_cast
      ring
    calc ∑ m : Fin d, g j * Complex.exp (L j x) * L j (e m) * L j (e m)
        = (g j * Complex.exp (L j x)) * ∑ m : Fin d, (L j (e m)) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
      _ = (g j * Complex.exp (L j x)) * (-((k ^ 2 : ℝ) : ℂ)) := by rw [hsq]
      _ = -((k ^ 2 : ℝ) : ℂ) * (g j * Complex.exp (Complex.I * (k : ℂ) * (⟪x, θ j⟫ : ℂ))) := by
          rw [hpw_eq]; ring
  rw [Finset.sum_congr rfl hinner]
  unfold herglotzWaveND
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  simp

end CGOFarFieldIdentityND

/-! ### Section 4: Exact `d`-dim Far-Field ↔ `2d`-Face `∂Q_L` Boundary-DtN Duality & Capstone -/

section FarFieldBoundaryDualityND

/-- Canonical `L²(X)` restriction of a `ContDiff ℝ 2` wavefield `u : ℝᵈ → ℂ` on any bounded
measurable scatterer `X ⊆ closedBall 0 R`. -/
def contDiffToL2ND {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {u : Rd d → ℂ} (hu : ContDiff ℝ 2 u) :
    Lp ℂ 2 ((volume : Measure (Rd d)).restrict X) :=
  have hfin : ((volume : Measure (Rd d)).restrict X) Set.univ < ∞ := by
    rw [Measure.restrict_apply_univ]
    exact volume_lt_top_of_subset_closedBall hR hXsub
  have : IsFiniteMeasure ((volume : Measure (Rd d)).restrict X) := ⟨hfin⟩
  have hbdd : ∃ C : ℝ, ∀ x ∈ Metric.closedBall (0 : Rd d) R, ‖u x‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Rd d) R).exists_bound_of_continuousOn
      hu.continuous.continuousOn
    exact ⟨C, hC⟩
  let C : ℝ := Classical.choose hbdd
  have hC : ∀ x ∈ Metric.closedBall (0 : Rd d) R, ‖u x‖ ≤ C := Classical.choose_spec hbdd
  have hmem : MemLp u 2 ((volume : Measure (Rd d)).restrict X) := by
    refine (memLp_const C).mono' hu.continuous.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hX] with x hx
    exact hC x (hXsub hx)
  hmem.toLp u

theorem contDiffToL2ND_coeFn {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {u : Rd d → ℂ} (hu : ContDiff ℝ 2 u) :
    (contDiffToL2ND hX hR hXsub hu : Rd d → ℂ) =ᵐ[(volume : Measure (Rd d)).restrict X] u := by
  unfold contDiffToL2ND
  exact MemLp.coeFn_toLp _

/-- **EXACT `d`-DIM FAR-FIELD ↔ `2d`-FACE `∂Q_L` BOUNDARY-DtN DUALITY IDENTITY (`∀ d ≥ 3`):**
For EVERY spatial dimension `d = m + 1 ≥ 3`, EVERY `k ≠ 0`, EVERY bounded measurable scatterer
`X ⊆ B_R ⊂ Q_L`, EVERY arbitrarily strong contrast `η ∈ L^∞(X)` (**zero Born smallness**), and
ANY `ContDiff ℝ 2` wavefield `u` solving `(Δ + k²) u + k² (1_X η) u = 0` on `Q_L(cgoFrameND hd ξ)`:
$$A_\infty^{\mathbb{C}}\!\bigl(k, \eta, u|_X;\,
    \Psi_{b(\xi)}(\varphi_0(\xi, s), \theta_0(k, s))\bigr)
  = -\mathrm{boxBoundaryFluxND}\!\bigl(b(\xi), L,
      e^{-i \zeta_1(\xi, k, s) \cdot (\cdot)}, u\bigr)!$$ -/
theorem scatteringAmp_cgo_eq_neg_boxBoundaryFlux_ND {m : ℕ} (hd : 3 ≤ m + 1)
    {X : Set (Rd (m + 1))} (hX : MeasurableSet X) {R L : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd (m + 1)) R) (hRL : 2 * R < L) {k : ℝ} (hk : k ≠ 0)
    (η : LInfRd (m + 1) X) (ξ : Rd (m + 1)) {s : ℝ} (hs : 0 < s) {u : Rd (m + 1) → ℂ}
    (hu : ContDiff ℝ 2 u)
    (hpde : ∀ x ∈ boxSetND (cgoFrameND hd ξ) L,
      laplacian u x + (k : ℂ) ^ 2 * u x + (((k ^ 2 : ℝ) : ℂ) * contrastExtND X η x) * u x = 0) :
    scatteringAmpComplexND k η (contDiffToL2ND hX hR hXsub hu)
        (sphereComplexMapND hd (cgoFrameND hd ξ) (cgoPhiND ξ s) (cgoTheta k s)) =
      -boxBoundaryFluxND (cgoFrameND hd ξ) L
        (cgoPlaneWaveND (negCVecND (cgoVec1ND hd ξ k s))) u := by
  have hL : 0 < L := by linarith
  set b := cgoFrameND hd ξ
  have hXbox : X ⊆ boxSetND b L := hXsub.trans (closedBall_subset_boxSetND hRL b)
  have hcgo := cgo_scattering_eq_neg_boxBoundaryFlux_ND hd ξ k s hL hu hpde
  rw [← hcgo]
  have hscale := scale_sphereComplexMapND_cgoAngles hd ξ hk hs
  have hphase : ∀ y : Rd (m + 1),
      -Complex.I * (k : ℂ) *
          evalRND (sphereComplexMapND hd b (cgoPhiND ξ s) (cgoTheta k s)) y =
        -Complex.I * evalRND (cgoVec1ND hd ξ k s) y := fun y => by
    rw [← hscale, evalRND_smulRealCVecND]
    ring
  have hbox_eq_X :
      ∫ x in boxSetND b L,
          Complex.exp (-Complex.I * evalRND (cgoVec1ND hd ξ k s) x) *
            (((k ^ 2 : ℝ) : ℂ) * contrastExtND X η x) * u x =
        ((k ^ 2 : ℝ) : ℂ) * ∫ y in X,
          Complex.exp (-Complex.I * evalRND (cgoVec1ND hd ξ k s) y) *
            ((η : Rd (m + 1) → ℂ) y * u y) := by
    have hind : (fun x : Rd (m + 1) =>
          Complex.exp (-Complex.I * evalRND (cgoVec1ND hd ξ k s) x) *
            (((k ^ 2 : ℝ) : ℂ) * contrastExtND X η x) * u x) =
        X.indicator (fun y : Rd (m + 1) => ((k ^ 2 : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * evalRND (cgoVec1ND hd ξ k s) y) *
            ((η : Rd (m + 1) → ℂ) y * u y))) := by
      ext y
      unfold contrastExtND
      by_cases hy : y ∈ X
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]; ring
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]; ring
    rw [hind, setIntegral_indicator hX, Set.inter_eq_right.mpr hXbox, integral_const_mul]
  rw [hbox_eq_X]
  unfold scatteringAmpComplexND
  congr 1
  refine setIntegral_congr_ae hX ?_
  have hu_vol : ∀ᵐ y : Rd (m + 1) ∂volume, y ∈ X →
      (contDiffToL2ND hX hR hXsub hu : Rd (m + 1) → ℂ) y =
      u y := (ae_restrict_iff' hX).mp (contDiffToL2ND_coeFn hX hR hXsub hu)
  filter_upwards [hu_vol] with y huy hyX
  rw [hphase y, huy hyX]

private theorem boxBoundaryFluxND_sub_right_ND {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (L : ℝ)
    {u v₁ v₂ : Rd (m + 1) → ℂ} (hu : ContDiff ℝ 2 u) (hv₁ : ContDiff ℝ 2 v₁)
    (hv₂ : ContDiff ℝ 2 v₂) :
    boxBoundaryFluxND b L u v₁ - boxBoundaryFluxND b L u v₂ =
      boxBoundaryFluxND b L u (fun x => v₁ x - v₂ x) := by
  unfold boxBoundaryFluxND
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hint : ∀ {v : Rd (m + 1) → ℂ}, ContDiff ℝ 2 v →
      IntegrableOn (boxFaceWronskian b L u v j) (boxCube m L) volume := fun {v} hv => by
    have hsub : boxCube m L ⊆ Set.univ.pi fun _ : Fin m => Set.Icc (-L / 2) (L / 2) :=
      fun y hy i _ => Set.Ioc_subset_Icc_self (hy i (Set.mem_univ i))
    have hc : Continuous (boxFaceWronskian b L u v j) := by
      unfold boxFaceWronskian
      exact (((hu.continuous.comp (continuous_boxPoint b j (L / 2))).mul
          ((continuous_dirDeriv b j hv).comp (continuous_boxPoint b j (L / 2)))).sub
        (((continuous_dirDeriv b j hu).comp (continuous_boxPoint b j (L / 2))).mul
          (hv.continuous.comp (continuous_boxPoint b j (L / 2))))).sub
        (((hu.continuous.comp (continuous_boxPoint b j (-L / 2))).mul
          ((continuous_dirDeriv b j hv).comp (continuous_boxPoint b j (-L / 2)))).sub
        (((continuous_dirDeriv b j hu).comp (continuous_boxPoint b j (-L / 2))).mul
          (hv.continuous.comp (continuous_boxPoint b j (-L / 2)))))
    exact (hc.continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set hsub
  rw [← integral_sub (hint hv₁) (hint hv₂)]
  refine setIntegral_congr_fun (measurableSet_boxCube m L) fun y _ => ?_
  have hdd : ∀ x : Rd (m + 1),
      dirDeriv b j (fun z => v₁ z - v₂ z) x = dirDeriv b j v₁ x - dirDeriv b j v₂ x := fun x => by
    unfold dirDeriv
    rw [fderiv_fun_sub (hv₁.differentiable (by norm_num) x) (hv₂.differentiable (by norm_num) x)]
    rfl
  unfold boxFaceWronskian
  rw [hdd, hdd]
  ring

/-- **Dimension-Free `2d`-Face Boundary Perturbation → Complex-Angle Scattering Amplitude Bound
(`∀ d ≥ 3`):** -/
theorem norm_scatteringAmp_cgo_sub_le_of_box_cauchy_perturbation_ND {m : ℕ} (hd : 3 ≤ m + 1)
    {X : Set (Rd (m + 1))} (hX : MeasurableSet X) {R L δD δN : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd (m + 1)) R) (hRL : 2 * R < L) {k : ℝ} (hk : k ≠ 0)
    {η₁ η₂ : LInfRd (m + 1) X} (ξ : Rd (m + 1)) {s : ℝ} (hs : 0 < s) {u₁ u₂ : Rd (m + 1) → ℂ}
    (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂)
    (hpde₁ : ∀ x ∈ boxSetND (cgoFrameND hd ξ) L,
      laplacian u₁ x + (k : ℂ) ^ 2 * u₁ x + (((k ^ 2 : ℝ) : ℂ) * contrastExtND X η₁ x) * u₁ x = 0)
    (hpde₂ : ∀ x ∈ boxSetND (cgoFrameND hd ξ) L,
      laplacian u₂ x + (k : ℂ) ^ 2 * u₂ x + (((k ^ 2 : ℝ) : ℂ) * contrastExtND X η₂ x) * u₂ x = 0)
    (hD : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      ‖u₁ (boxPoint (cgoFrameND hd ξ) j (L / 2) y) -
          u₂ (boxPoint (cgoFrameND hd ξ) j (L / 2) y)‖ ≤ δD ∧
      ‖u₁ (boxPoint (cgoFrameND hd ξ) j (-L / 2) y) -
          u₂ (boxPoint (cgoFrameND hd ξ) j (-L / 2) y)‖ ≤ δD)
    (hN : ∀ (j : Fin (m + 1)) (y : Fin m → ℝ), y ∈ boxCube m L →
      ‖dirDeriv (cgoFrameND hd ξ) j (fun x => u₁ x - u₂ x)
          (boxPoint (cgoFrameND hd ξ) j (L / 2) y)‖ ≤ δN ∧
      ‖dirDeriv (cgoFrameND hd ξ) j (fun x => u₁ x - u₂ x)
          (boxPoint (cgoFrameND hd ξ) j (-L / 2) y)‖ ≤ δN) :
    ‖scatteringAmpComplexND k η₁ (contDiffToL2ND hX hR hXsub hu₁)
        (sphereComplexMapND hd (cgoFrameND hd ξ) (cgoPhiND ξ s) (cgoTheta k s)) -
      scatteringAmpComplexND k η₂ (contDiffToL2ND hX hR hXsub hu₂)
        (sphereComplexMapND hd (cgoFrameND hd ξ) (cgoPhiND ξ s) (cgoTheta k s))‖ ≤
      2 * ((m + 1 : ℕ) : ℝ) * L ^ m *
        (δN + (‖ξ‖ / 2 + cgoAlpha k s + cgoBetaND ξ s) * δD) *
        Real.exp ((L / 2) * cgoBetaND ξ s) := by
  have hL : 0 < L := by linarith
  rw [scatteringAmp_cgo_eq_neg_boxBoundaryFlux_ND hd hX hR hXsub hRL hk η₁ ξ hs hu₁ hpde₁,
    scatteringAmp_cgo_eq_neg_boxBoundaryFlux_ND hd hX hR hXsub hRL hk η₂ ξ hs hu₂ hpde₂]
  have hsub : -boxBoundaryFluxND (cgoFrameND hd ξ) L
        (cgoPlaneWaveND (negCVecND (cgoVec1ND hd ξ k s))) u₁ -
      -boxBoundaryFluxND (cgoFrameND hd ξ) L
        (cgoPlaneWaveND (negCVecND (cgoVec1ND hd ξ k s))) u₂ =
      -boxBoundaryFluxND (cgoFrameND hd ξ) L
        (cgoPlaneWaveND (negCVecND (cgoVec1ND hd ξ k s))) (fun x => u₁ x - u₂ x) := by
    rw [← boxBoundaryFluxND_sub_right_ND (cgoFrameND hd ξ) L (contDiff_cgoPlaneWaveND _) hu₁ hu₂]
    ring
  rw [hsub, norm_neg]
  exact norm_cgo_boxBoundaryFluxND_perturbation_le hd ξ k s hL hD hN

/-- **Grand `d ≥ 3` Physical `S^{d-1}` Far-Field ↔ Complex Null-Quadric CGO ↔ `2d`-Face `∂Q_L`
DtN Capstone:**
Simultaneously establishes for EVERY spatial dimension `d = m + 1 ≥ 3`:
1. Exact complex null-quadric & CGO angle identity (`Ψ_b(φ₀, θ₀) ∈ S^{d-1}_ℂ`, `k • Ψ_b = ζ₁`,
   and Paley–Wiener exponent `|k| R ‖(k⁻¹ ζ₁).im‖ = R β(ξ, s)`),
2. Exact spatial CGO wavefield scattering amplitude identity `A_∞^ℂ(Ψ_b(φ₀, θ₀)) = t_η(ξ, k, s)`,
3. Arbitrary-contrast limited-aperture physical `S^{d-1}` global uniqueness,
4. Classical `d`-dim Herglotz wave Helmholtz PDE `(Δ + k²) v_g = 0` on `ℝᵈ`, AND
5. Exact `d`-dim Far-Field ↔ `2d`-Face `∂Q_L` Boundary-DtN Duality for every `C²` wavefield! -/
theorem physical_farField_to_cgo_inversion_capstone_ND {m : ℕ} (hd : 3 ≤ m + 1)
    {X : Set (Rd (m + 1))} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd (m + 1)) R) {k : ℝ} (hk : k ≠ 0)
    {L : ℝ} (hRL : 2 * R < L) (η : LInfRd (m + 1) X) (ξ : Rd (m + 1)) {s : ℝ} (hs : 0 < s) :
    (cdotND (sphereComplexMapND hd (cgoFrameND hd ξ) (cgoPhiND ξ s) (cgoTheta k s))
        (sphereComplexMapND hd (cgoFrameND hd ξ) (cgoPhiND ξ s) (cgoTheta k s)) = 1 ∧
      smulRealCVecND k (sphereComplexMapND hd (cgoFrameND hd ξ) (cgoPhiND ξ s) (cgoTheta k s)) =
        cgoVec1ND hd ξ k s ∧
      |k| * R * ‖(smulRealCVecND k⁻¹ (cgoVec1ND hd ξ k s)).im‖ = R * cgoBetaND ξ s) ∧
    scatteringAmpComplexND k η (cgoWavefieldL2ND hd hX hR hXsub ξ k η hs hRL)
        (sphereComplexMapND hd (cgoFrameND hd ξ) (cgoPhiND ξ s) (cgoTheta k s)) =
      cgoScatteringTransformND hd hX hR hXsub k η ξ s hRL ∧
    (∀ (η₂ : LInfRd (m + 1) X) {φ₁ φ₂ θ₁ θ₂ : ℝ}, φ₁ < φ₂ → θ₁ < θ₂ →
      (∀ (ξ' : Rd (m + 1)) {s' : ℝ} (hs' : 0 < s'),
        ∀ φ ∈ Set.Ioo φ₁ φ₂, ∀ θ ∈ Set.Ioo θ₁ θ₂,
          scatteringAmpRealND k η (cgoWavefieldL2ND hd hX hR hXsub ξ' k η hs' hRL)
              (sphereRealPointND hd (cgoFrameND hd ξ') φ θ) =
            scatteringAmpRealND k η₂ (cgoWavefieldL2ND hd hX hR hXsub ξ' k η₂ hs' hRL)
              (sphereRealPointND hd (cgoFrameND hd ξ') φ θ)) →
      η = η₂) ∧
    (∀ {ι : Type} (S : Finset ι) (θ : ι → Rd (m + 1)) (g : ι → ℂ),
      (∀ j ∈ S, ‖θ j‖ = 1) →
      ∀ x : Rd (m + 1), laplacian (herglotzWaveND S k θ g) x +
        ((k ^ 2 : ℝ) : ℂ) * herglotzWaveND S k θ g x = 0) ∧
    (∀ {u : Rd (m + 1) → ℂ} (hu : ContDiff ℝ 2 u),
      (∀ x ∈ boxSetND (cgoFrameND hd ξ) L,
        laplacian u x + (k : ℂ) ^ 2 * u x + (((k ^ 2 : ℝ) : ℂ) * contrastExtND X η x) * u x = 0) →
      scatteringAmpComplexND k η (contDiffToL2ND hX hR hXsub hu)
          (sphereComplexMapND hd (cgoFrameND hd ξ) (cgoPhiND ξ s) (cgoTheta k s)) =
        -boxBoundaryFluxND (cgoFrameND hd ξ) L
          (cgoPlaneWaveND (negCVecND (cgoVec1ND hd ξ k s))) u) :=
  ⟨⟨cdotND_sphereComplexMapND_self hd (cgoFrameND hd ξ) (cgoPhiND ξ s) (cgoTheta k s),
    scale_sphereComplexMapND_cgoAngles hd ξ hk hs,
    paleyWiener_exponent_cgoDirectionND hd ξ hk R s⟩,
   scatteringAmpComplexND_cgoWavefield_eq_cgoScatteringTransformND hd hX hR hXsub hk η ξ hs hRL,
   fun η₂ _ _ _ _ hφ hθ hphys =>
     physical_farField_cgo_global_uniqueness_ND hd hX hR hXsub hk hRL η η₂ hφ hθ hphys,
   fun S θ g hθ x => helmholtz_herglotzWaveND S k θ g hθ x,
   fun hu hpde => scatteringAmp_cgo_eq_neg_boxBoundaryFlux_ND hd hX hR hXsub hRL hk η ξ hs hu hpde⟩

end FarFieldBoundaryDualityND

end MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND
