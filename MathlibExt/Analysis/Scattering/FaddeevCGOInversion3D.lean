/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography

/-!
# Arbitrary-Contrast 3D Faddeev–Hähner Complex Geometrical Optics (CGO) Inversion

Bridge 4, Rung 8 toward the closed-form solution to the nonlinear inverse scattering problem of
diffraction tomography. **Breaks the fixed-wavenumber Born convergence radius completely** by
implementing Hähner's (1996) periodic 3D Faddeev Green's operator construction for Sylvester–Uhlmann
Complex Geometrical Optics (CGO) solutions of `(Δ + k²(1 + η)) u = 0` on bounded measurable
3D scatterers `X ⊆ closedBall 0 R ⊂ ℝ³`:

1. **3D CGO Orthonormal Frame, Null-Shell Complex Wavevectors, & Exact Classical 3D Helmholtz PDE
   (`ComplexVec3`, `cgoFrame`, `cgoVec1`, `cgoVec2`, `cgoPlaneWave`, `laplacian_cgoPlaneWave`,
   `helmholtz_cgoPlaneWave_cgoVec1`, `helmholtz_cgoPlaneWave_cgoVec2`, `faddeevDiffOp_shiftedMode`,
   `helmholtz_cgoPlaneWave_mul_shiftedMode`):**
   - For any frequency `ξ ∈ ℝ³`, wavenumber `k ∈ ℝ`, and exponential growth parameter `s ∈ ℝ`,
     constructs an explicit, choice-free orthonormal frame `b = cgoFrame ξ` (normalized `ξ`, a
     projected coordinate axis, and their cross product) with `b 1 ⊥ ξ`, `b 2 ⊥ ξ`, and complex
     wavevectors
     `ζ₁ = (1/2) ξ + √(s² + k²) e₁ + i √(s² + ‖ξ‖² / 4) e₂`,
     `ζ₂ = -(1/2) ξ + √(s² + k²) e₁ + i √(s² + ‖ξ‖² / 4) e₂`.
   - Proves exact complex null-shell identities `ζ₁ · ζ₁ = k²`, `ζ₂ · ζ₂ = k²`, exact real
     frequency difference `ζ₁ - ζ₂ = ξ`, exact exponential cancellation
     `e^{-i ζ₁ · x} e^{i ζ₂ · x} = e^{-i ⟨ξ, x⟩}`, and the **literal classical 3D Helmholtz PDE**
     `Δ (e^{i ζⱼ · x}) + k² e^{i ζⱼ · x} = 0` everywhere on `ℝ³`.
   - Proves the exact half-integer-shifted periodic mode PDE
     `(-Δ - 2 i ζ₂ · ∇) φ_n = λ_n φ_n` and
     `(-Δ - k²) (e^{i ζ₂ · x} φ_n(x)) = λ_n e^{i ζ₂ · x} φ_n(x)` for every lattice index `n ∈ ℤ³`.
2. **Uniform Half-Integer Faddeev Eigenvalue Lower Bound & Hähner's Periodic 3D Faddeev Resolvent
   (`faddeevEig_im`, `norm_faddeevEig_ge`, `l2Z3DiagCLM`, `faddeevTorusOp`,
   `norm_faddeevTorusOp_le`, `faddeevTorusOp_mFourierLp`):**
   - Proves `(λ_n).im = (4 π √(s² + ‖ξ‖² / 4) / L) (n₂ + 1/2)` and therefore the uniform lower
     bound `‖λ_n‖ ≥ 2 π √(s² + ‖ξ‖² / 4) / L ≥ 2 π s / L > 0` for EVERY `n ∈ ℤ³` (`s, L > 0`).
   - Constructs Hähner's periodic 3D Faddeev resolvent `faddeevTorusOp ξ k hs hL` on
     `L²(UnitAddTorus (Fin 3))` via `UnitAddTorus.mFourierBasis`, proving the exact sharp operator
     norm bound `‖faddeevTorusOp ξ k hs hL‖ ≤ L / (2 π s)` and exact spectral diagonalization.
3. **Box-to-Torus Pushforward Measure & Arbitrary-Contrast Closed-Form Faddeev CGO Solution
   (`boxSet`, `torusToBox`, `map_torusToBox_eq`, `torusContrastMulCLM`, `cgoIterOp`,
   `cgoRemainder`, `cgoRemainder_solves`, `norm_cgoRemainder_le`):**
   - Proves the exact pushforward identity
     `Measure.map (torusToBox b L) torusMeasure3 = L⁻³ • volume.restrict (boxSet b L)`.
   - For **ANY** arbitrarily large scatterer contrast `η ∈ L^∞(X)` (**zero Born smallness
     restriction** on `‖η‖`, `k`, or `R`!), whenever `s > L k² ‖η‖ / (2 π)`, proves
     `‖G_{ζ₂} M_{k²η}‖ < 1` and constructs the **exact closed-form Neumann Faddeev CGO remainder**
     `r_{ζ₂} = ∑' n, (G_{ζ₂} M_{k²η})^n (G_{ζ₂} (e^{-i π ⟨e₂, ·⟩ / L} k² η))` with explicit bound
     `‖r_{ζ₂}‖₂ ≤ L k² ‖η‖ / (2 π s - L k² ‖η‖) = O(s⁻¹)`.
4. **Saito–Novikov–Sylvester–Uhlmann Closed-Form Fourier Recovery, Global 3D Uniqueness, &
   Beyond-Born-Radius Witness (`cgoScatteringTransform`,
   `norm_cgoScatteringTransform_sub_fourier_le`, `tendsto_cgoScatteringTransform_eq_fourier`,
   `sylvester_uhlmann_global_uniqueness_3D`, `exists_beyond_born_radius_cgo_recovery_witness`):**
   - Proves the quantitative `O(s⁻¹)` closed-form nonlinear Fourier recovery bound
     `‖(k²)⁻¹ t_η(ξ, k, s) - 𝓕(1_X η)((2π)⁻¹ • ξ)‖ ≤ L⁴ k² ‖η‖² / (2 π s - L k² ‖η‖)` and exact
     limit `lim_{s → ∞} (k²)⁻¹ t_η(ξ, k, s) = 𝓕(1_X η)((2π)⁻¹ • ξ)` for **every** `η ∈ L^∞(X)`.
   - Deduces **global arbitrary-contrast 3D inverse scattering uniqueness**
     (`sylvester_uhlmann_global_uniqueness_3D`) via `L²` Fourier injectivity
     (`Lp.fourierTransformₗᵢ`).
   - Constructs an explicit positive-volume 3D scatterer contrast strictly exceeding ANY prescribed
     Born threshold `B > 0` (`k² √(1 / (2π)) ‖η₀‖₂ > B`, strictly outside the Born convergence
     radius) that is recovered in closed form and uniquely determined by its CGO scattering
     transform.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D

open MeasureTheory FourierTransform Metric Set Filter Topology _root_.InnerProductSpace Laplacian
open scoped ComplexConjugate ENNReal Pointwise RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.BeltramiCGOInversion
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.SuperEwaldWitnesses

/-! ### Section 1: 3D CGO orthonormal frame, null-shell wavevectors, and classical Helmholtz PDE -/

section ComplexWavevectors

/-- A complex wavevector `ζ = ζ.re + i ζ.im ∈ ℂ³` represented coordinate-freely via its real and
imaginary parts in `R3 = EuclideanSpace ℝ (Fin 3)`. -/
structure ComplexVec3 where
  /-- Real part of the complex wavevector in `ℝ³`. -/
  re : R3
  /-- Imaginary part of the complex wavevector in `ℝ³`. -/
  im : R3

/-- Bilinear (non-Hermitian) complex dot product `ζ · w = ∑ j, ζ_j w_j` on `ComplexVec3`. -/
def cdot (ζ w : ComplexVec3) : ℂ :=
  ((⟪ζ.re, w.re⟫ - ⟪ζ.im, w.im⟫ : ℝ) : ℂ) +
    Complex.I * ((⟪ζ.re, w.im⟫ + ⟪ζ.im, w.re⟫ : ℝ) : ℂ)

/-- Complex pairing `ζ · x = ⟨ζ.re, x⟩ + i ⟨ζ.im, x⟩` of `ζ ∈ ℂ³` with `x ∈ ℝ³`. -/
def evalR (ζ : ComplexVec3) (x : R3) : ℂ :=
  (⟪ζ.re, x⟫ : ℂ) + Complex.I * (⟪ζ.im, x⟫ : ℂ)

/-- Continuous `ℝ`-linear map `x ↦ ζ · x` associated to `ζ : ComplexVec3`. -/
def evalRCLM (ζ : ComplexVec3) : R3 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (innerSL ℝ ζ.re) +
    Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ ζ.im))

@[simp]
theorem evalRCLM_apply (ζ : ComplexVec3) (x : R3) : evalRCLM ζ x = evalR ζ x := by
  simp [evalRCLM, evalR, Complex.ofRealCLM_apply]

theorem cdot_self (ζ : ComplexVec3) :
    cdot ζ ζ = ((‖ζ.re‖ ^ 2 - ‖ζ.im‖ ^ 2 : ℝ) : ℂ) +
      Complex.I * ((2 * ⟪ζ.re, ζ.im⟫ : ℝ) : ℂ) := by
  unfold cdot
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm ζ.im ζ.re]
  congr 2
  push_cast
  ring

theorem sum_sq_evalR_orthonormalBasis (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) :
    ∑ j : Fin 3, (evalR ζ (b j)) ^ 2 = cdot ζ ζ := by
  have hre : ∑ j : Fin 3, ⟪ζ.re, b j⟫ ^ 2 = ⟪ζ.re, ζ.re⟫ := by
    rw [← b.sum_inner_mul_inner ζ.re ζ.re]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sq, real_inner_comm (b j) ζ.re]
  have him : ∑ j : Fin 3, ⟪ζ.im, b j⟫ ^ 2 = ⟪ζ.im, ζ.im⟫ := by
    rw [← b.sum_inner_mul_inner ζ.im ζ.im]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sq, real_inner_comm (b j) ζ.im]
  have hmix : ∑ j : Fin 3, ⟪ζ.re, b j⟫ * ⟪ζ.im, b j⟫ = ⟪ζ.re, ζ.im⟫ := by
    rw [← b.sum_inner_mul_inner ζ.re ζ.im]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm (b j) ζ.im]
  have hexp : ∀ j : Fin 3,
      (evalR ζ (b j)) ^ 2 =
        (((⟪ζ.re, b j⟫ ^ 2 - ⟪ζ.im, b j⟫ ^ 2 : ℝ) : ℂ) +
          Complex.I * ((2 * (⟪ζ.re, b j⟫ * ⟪ζ.im, b j⟫) : ℝ) : ℂ)) := by
    intro j
    unfold evalR
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hre, him, hmix]
  unfold cdot
  rw [real_inner_comm ζ.im ζ.re]
  push_cast
  ring

/-! #### Explicit choice-free orthonormal frame in `ℝ³`

The CGO frame below is built by explicit algebra: normalize `ξ`, project a fixed coordinate axis
onto `ξ^⊥` and normalize, then complete with the cross product. No definition in this block
selects a witness from an existence proof; the frame is packaged through an explicit linear
isometry `R3 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)` and `OrthonormalBasis.ofRepr`. -/

/-- Explicit cross product `a × b` on `R3 = EuclideanSpace ℝ (Fin 3)`. -/
def cross3 (a b : R3) : R3 :=
  WithLp.toLp 2 ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

theorem inner_eq_coords3 (a b : R3) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

theorem inner_cross3_left (a b : R3) : ⟪a, cross3 a b⟫ = 0 := by
  rw [inner_eq_coords3]
  simp [cross3]
  ring

theorem inner_cross3_right (a b : R3) : ⟪b, cross3 a b⟫ = 0 := by
  rw [inner_eq_coords3]
  simp [cross3]
  ring

/-- Lagrange's identity `‖a × b‖² = ‖a‖² ‖b‖² - ⟪a, b⟫²`, in inner-product form. -/
theorem inner_cross3_self (a b : R3) :
    ⟪cross3 a b, cross3 a b⟫ = ⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2 := by
  simp only [inner_eq_coords3]
  simp [cross3]
  ring

/-- Cramer-type expansion of any `x : R3` against the triple `(a, b, a × b)`, scaled by the
Gram determinant `⟪a, a⟫ ⟪b, b⟫ - ⟪a, b⟫²`. -/
theorem cross3_gram_smul (a b x : R3) :
    (⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2) • x =
      (⟪b, b⟫ * ⟪a, x⟫ - ⟪a, b⟫ * ⟪b, x⟫) • a + (⟪a, a⟫ * ⟪b, x⟫ - ⟪a, b⟫ * ⟪a, x⟫) • b +
        ⟪cross3 a b, x⟫ • cross3 a b := by
  simp only [inner_eq_coords3]
  ext i
  fin_cases i <;> simp [cross3] <;> ring

/-- Completeness of the explicit frame `(a, b, a × b)` for an orthonormal pair `a, b`. -/
theorem pairFrame_expansion (a b : R3) (ha : ⟪a, a⟫ = 1) (hb : ⟪b, b⟫ = 1)
    (hab : ⟪a, b⟫ = 0) (x : R3) :
    x = ⟪a, x⟫ • a + ⟪b, x⟫ • b + ⟪cross3 a b, x⟫ • cross3 a b := by
  have h := cross3_gram_smul a b x
  rw [ha, hb, hab] at h
  simpa using h

/-- Parseval identity for the explicit frame `(a, b, a × b)`. -/
theorem inner_self_eq_pairFrame_sq (a b : R3) (ha : ⟪a, a⟫ = 1) (hb : ⟪b, b⟫ = 1)
    (hab : ⟪a, b⟫ = 0) (x : R3) :
    ⟪x, x⟫ = ⟪a, x⟫ ^ 2 + ⟪b, x⟫ ^ 2 + ⟪cross3 a b, x⟫ ^ 2 := by
  have h : ⟪x, x⟫ = ⟪x, ⟪a, x⟫ • a + ⟪b, x⟫ • b + ⟪cross3 a b, x⟫ • cross3 a b⟫ :=
    congrArg (fun y => ⟪x, y⟫) (pairFrame_expansion a b ha hb hab x)
  rw [h, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_comm x a, real_inner_comm x b, real_inner_comm x]
  ring

/-- Explicit coordinate isometry of the frame `(a, b, a × b)` for an orthonormal pair `a, b`:
`x ↦ (⟪a, x⟫, ⟪b, x⟫, ⟪a × b, x⟫)` with inverse `c ↦ c₀ a + c₁ b + c₂ (a × b)`. -/
def pairFrameRepr (a b : R3) (ha : ⟪a, a⟫ = 1) (hb : ⟪b, b⟫ = 1) (hab : ⟪a, b⟫ = 0) :
    R3 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 ![⟪a, x⟫, ⟪b, x⟫, ⟪cross3 a b, x⟫]
  invFun c := c 0 • a + c 1 • b + c 2 • cross3 a b
  map_add' x y := by
    ext i
    fin_cases i <;> simp [inner_add_right]
  map_smul' t x := by
    ext i
    fin_cases i <;> simp [real_inner_smul_right]
  left_inv x := (pairFrame_expansion a b ha hb hab x).symm
  right_inv c := by
    have hc1 := inner_cross3_left a b
    have hc2 := inner_cross3_right a b
    have hcc := inner_cross3_self a b
    rw [ha, hb, hab] at hcc
    rw [real_inner_self_eq_norm_sq] at ha hb hcc
    ext i
    fin_cases i <;>
      simp [inner_add_right, real_inner_smul_right, ha, hb, hab, hc1, hc2, hcc,
        real_inner_comm a b, real_inner_comm a (cross3 a b), real_inner_comm b (cross3 a b)]
  norm_map' x := by
    change ‖WithLp.toLp 2 ![⟪a, x⟫, ⟪b, x⟫, ⟪cross3 a b, x⟫]‖ = ‖x‖
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
      inner_self_eq_pairFrame_sq a b ha hb hab x, inner_eq_coords3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring_nf

theorem pairFrameRepr_symm_apply (a b : R3) (ha : ⟪a, a⟫ = 1) (hb : ⟪b, b⟫ = 1)
    (hab : ⟪a, b⟫ = 0) (c : EuclideanSpace ℝ (Fin 3)) :
    (pairFrameRepr a b ha hb hab).symm c = c 0 • a + c 1 • b + c 2 • cross3 a b := rfl

/-- Explicit orthonormal basis `(a, b, a × b)` of `R3` for an orthonormal pair `a, b`. -/
def pairFrame (a b : R3) (ha : ⟪a, a⟫ = 1) (hb : ⟪b, b⟫ = 1) (hab : ⟪a, b⟫ = 0) :
    OrthonormalBasis (Fin 3) ℝ R3 :=
  OrthonormalBasis.ofRepr (pairFrameRepr a b ha hb hab)

theorem pairFrame_apply_zero (a b : R3) (ha : ⟪a, a⟫ = 1) (hb : ⟪b, b⟫ = 1)
    (hab : ⟪a, b⟫ = 0) : pairFrame a b ha hb hab 0 = a := by
  simp [pairFrame, pairFrameRepr_symm_apply]

theorem pairFrame_apply_one (a b : R3) (ha : ⟪a, a⟫ = 1) (hb : ⟪b, b⟫ = 1)
    (hab : ⟪a, b⟫ = 0) : pairFrame a b ha hb hab 1 = b := by
  simp [pairFrame, pairFrameRepr_symm_apply]

theorem pairFrame_apply_two (a b : R3) (ha : ⟪a, a⟫ = 1) (hb : ⟪b, b⟫ = 1)
    (hab : ⟪a, b⟫ = 0) : pairFrame a b ha hb hab 2 = cross3 a b := by
  simp [pairFrame, pairFrameRepr_symm_apply]

/-- Unit vector `u₀ = ‖ξ‖⁻¹ • ξ` along `ξ` (equal to `0` when `ξ = 0`). -/
def cgoUnit (ξ : R3) : R3 := ‖ξ‖⁻¹ • ξ

/-- Deterministic reference axis: `e₀` if `|u₀ 0| ≤ 1 / 2`, else `e₁`. Either way the axis is
not parallel to `u₀`. -/
def cgoRefAxis (ξ : R3) : R3 :=
  if |cgoUnit ξ 0| ≤ 1 / 2 then EuclideanSpace.single 0 1 else EuclideanSpace.single 1 1

/-- Projection `v₁ = e - ⟪e, u₀⟫ • u₀` of the reference axis `e` onto `u₀^⊥`. -/
def cgoPerpRaw (ξ : R3) : R3 := cgoRefAxis ξ - ⟪cgoRefAxis ξ, cgoUnit ξ⟫ • cgoUnit ξ

/-- Unit vector `u₁ = ‖v₁‖⁻¹ • v₁` orthogonal to `u₀`. -/
def cgoPerp (ξ : R3) : R3 := ‖cgoPerpRaw ξ‖⁻¹ • cgoPerpRaw ξ

theorem inner_cgoUnit_self {ξ : R3} (hξ : ξ ≠ 0) : ⟪cgoUnit ξ, cgoUnit ξ⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, cgoUnit, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ), one_pow]

theorem inner_cgoRefAxis_self (ξ : R3) : ⟪cgoRefAxis ξ, cgoRefAxis ξ⟫ = 1 := by
  unfold cgoRefAxis
  split_ifs <;> simp

theorem inner_cgoRefAxis_cgoUnit_sq_lt_one {ξ : R3} (hξ : ξ ≠ 0) :
    ⟪cgoRefAxis ξ, cgoUnit ξ⟫ ^ 2 < 1 := by
  have hu := inner_cgoUnit_self hξ
  rw [inner_eq_coords3] at hu
  unfold cgoRefAxis
  split_ifs with h
  · rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    obtain ⟨h1, h2⟩ := abs_le.mp h
    nlinarith
  · rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    have h' : (1 / 2 : ℝ) ^ 2 < cgoUnit ξ 0 ^ 2 := by
      rw [← sq_abs (cgoUnit ξ 0)]
      exact pow_lt_pow_left₀ (not_le.mp h) (by norm_num) two_ne_zero
    nlinarith [sq_nonneg (cgoUnit ξ 2)]

theorem inner_cgoPerpRaw_self {ξ : R3} (hξ : ξ ≠ 0) :
    ⟪cgoPerpRaw ξ, cgoPerpRaw ξ⟫ = 1 - ⟪cgoRefAxis ξ, cgoUnit ξ⟫ ^ 2 := by
  unfold cgoPerpRaw
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, inner_cgoRefAxis_self,
    inner_cgoUnit_self hξ, real_inner_comm (cgoUnit ξ) (cgoRefAxis ξ)]
  ring

theorem norm_cgoPerpRaw_pos {ξ : R3} (hξ : ξ ≠ 0) : 0 < ‖cgoPerpRaw ξ‖ := by
  have h := inner_cgoPerpRaw_self hξ
  have hlt := inner_cgoRefAxis_cgoUnit_sq_lt_one hξ
  rw [real_inner_self_eq_norm_sq] at h
  have hsq : 0 < ‖cgoPerpRaw ξ‖ ^ 2 := by linarith
  exact lt_of_le_of_ne (norm_nonneg _) (fun h0 => by rw [← h0] at hsq; simp at hsq)

theorem inner_cgoPerp_self {ξ : R3} (hξ : ξ ≠ 0) : ⟪cgoPerp ξ, cgoPerp ξ⟫ = 1 := by
  have hpos := norm_cgoPerpRaw_pos hξ
  rw [real_inner_self_eq_norm_sq, cgoPerp, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ hpos.ne', one_pow]

theorem inner_cgoUnit_cgoPerp {ξ : R3} (hξ : ξ ≠ 0) : ⟪cgoUnit ξ, cgoPerp ξ⟫ = 0 := by
  rw [cgoPerp, real_inner_smul_right, cgoPerpRaw, inner_sub_right, real_inner_smul_right,
    inner_cgoUnit_self hξ, real_inner_comm (cgoUnit ξ) (cgoRefAxis ξ)]
  ring

theorem inner_eq_norm_mul_inner_cgoUnit (ξ w : R3) : ⟪ξ, w⟫ = ‖ξ‖ * ⟪cgoUnit ξ, w⟫ := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  · rw [cgoUnit, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hξ),
      one_mul]

/-- **3D CGO Orthonormal Frame** adapted to a target frequency `ξ : R3`:
`b 0` aligns with `ξ` (`⟪ξ, b 0⟫ = ‖ξ‖`) and `b 1, b 2` span the orthogonal plane `ξ^⊥`.

The frame is explicit and choice-free: for `ξ = 0` it is the standard basis, and for `ξ ≠ 0` it
is `(u₀, u₁, u₀ × u₁)` with `u₀ = cgoUnit ξ` and `u₁ = cgoPerp ξ` (see `pairFrame`). -/
def cgoFrame (ξ : R3) : OrthonormalBasis (Fin 3) ℝ R3 :=
  if hξ : ξ = 0 then EuclideanSpace.basisFun (Fin 3) ℝ
  else pairFrame (cgoUnit ξ) (cgoPerp ξ) (inner_cgoUnit_self hξ) (inner_cgoPerp_self hξ)
    (inner_cgoUnit_cgoPerp hξ)

theorem cgoFrame_zero : cgoFrame 0 = EuclideanSpace.basisFun (Fin 3) ℝ := dite_eq_left rfl

theorem cgoFrame_of_ne_zero {ξ : R3} (hξ : ξ ≠ 0) :
    cgoFrame ξ = pairFrame (cgoUnit ξ) (cgoPerp ξ) (inner_cgoUnit_self hξ)
      (inner_cgoPerp_self hξ) (inner_cgoUnit_cgoPerp hξ) := dite_eq_right hξ

theorem cgoFrame_inner_zero (ξ : R3) : ⟪ξ, cgoFrame ξ 0⟫ = ‖ξ‖ := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp
  · rw [cgoFrame_of_ne_zero hξ, pairFrame_apply_zero, inner_eq_norm_mul_inner_cgoUnit,
      inner_cgoUnit_self hξ, mul_one]

theorem cgoFrame_inner_one (ξ : R3) : ⟪ξ, cgoFrame ξ 1⟫ = 0 := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp
  · rw [cgoFrame_of_ne_zero hξ, pairFrame_apply_one, inner_eq_norm_mul_inner_cgoUnit,
      inner_cgoUnit_cgoPerp hξ, mul_zero]

theorem cgoFrame_inner_two (ξ : R3) : ⟪ξ, cgoFrame ξ 2⟫ = 0 := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp
  · rw [cgoFrame_of_ne_zero hξ, pairFrame_apply_two, inner_eq_norm_mul_inner_cgoUnit,
      inner_cross3_left, mul_zero]

theorem exists_cgoFrame (ξ : R3) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ R3,
      ⟪ξ, b 0⟫ = ‖ξ‖ ∧ ⟪ξ, b 1⟫ = 0 ∧ ⟪ξ, b 2⟫ = 0 :=
  ⟨cgoFrame ξ, cgoFrame_inner_zero ξ, cgoFrame_inner_one ξ, cgoFrame_inner_two ξ⟩

/-- Real CGO propagation amplitude `α(k, s) = √(s² + k²)`. -/
def cgoAlpha (k s : ℝ) : ℝ := Real.sqrt (s ^ 2 + k ^ 2)

/-- Imaginary CGO exponential growth parameter `β(ξ, s) = √(s² + ‖ξ‖² / 4) ≥ |s|`. -/
def cgoBeta (ξ : R3) (s : ℝ) : ℝ := Real.sqrt (s ^ 2 + ‖ξ‖ ^ 2 / 4)

theorem cgoBeta_ge_self (ξ : R3) {s : ℝ} (hs : 0 ≤ s) : s ≤ cgoBeta ξ s := by
  unfold cgoBeta
  calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs).symm
    _ ≤ Real.sqrt (s ^ 2 + ‖ξ‖ ^ 2 / 4) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖ξ‖])

theorem cgoBeta_pos (ξ : R3) {s : ℝ} (hs : 0 < s) : 0 < cgoBeta ξ s :=
  lt_of_lt_of_le hs (cgoBeta_ge_self ξ hs.le)

/-- First Sylvester–Uhlmann CGO complex wavevector
`ζ₁ = (1/2) ξ + √(s² + k²) e₁ + i √(s² + ‖ξ‖²/4) e₂`. -/
def cgoVec1 (ξ : R3) (k s : ℝ) : ComplexVec3 :=
  ⟨(1 / 2 : ℝ) • ξ + cgoAlpha k s • cgoFrame ξ 1, cgoBeta ξ s • cgoFrame ξ 2⟩

/-- Second Sylvester–Uhlmann CGO complex wavevector
`ζ₂ = -(1/2) ξ + √(s² + k²) e₁ + i √(s² + ‖ξ‖²/4) e₂`. -/
def cgoVec2 (ξ : R3) (k s : ℝ) : ComplexVec3 :=
  ⟨(-(1 / 2 : ℝ)) • ξ + cgoAlpha k s • cgoFrame ξ 1, cgoBeta ξ s • cgoFrame ξ 2⟩

theorem cdot_cgoVec1_self (ξ : R3) (k s : ℝ) :
    cdot (cgoVec1 ξ k s) (cgoVec1 ξ k s) = (k : ℂ) ^ 2 := by
  rw [cdot_self]
  set e1 := cgoFrame ξ 1
  set e2 := cgoFrame ξ 2
  have he1 : ‖e1‖ = 1 := (cgoFrame ξ).orthonormal.1 1
  have he2 : ‖e2‖ = 1 := (cgoFrame ξ).orthonormal.1 2
  have h12 : ⟪e1, e2⟫ = 0 := (cgoFrame ξ).orthonormal.2 (by decide : (1 : Fin 3) ≠ 2)
  have hξ1 : ⟪ξ, e1⟫ = 0 := cgoFrame_inner_one ξ
  have hξ2 : ⟪ξ, e2⟫ = 0 := cgoFrame_inner_two ξ
  have hre_sq : ‖(cgoVec1 ξ k s).re‖ ^ 2 = ‖ξ‖ ^ 2 / 4 + (s ^ 2 + k ^ 2) := by
    change ‖(1 / 2 : ℝ) • ξ + cgoAlpha k s • e1‖ ^ 2 = _
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he1, mul_one,
      real_inner_smul_left, real_inner_smul_right, hξ1, mul_zero, mul_zero, mul_zero, add_zero,
      mul_pow, sq_abs, sq_abs]
    have hα : cgoAlpha k s ^ 2 = s ^ 2 + k ^ 2 := Real.sq_sqrt (by positivity)
    rw [hα]
    ring
  have him_sq : ‖(cgoVec1 ξ k s).im‖ ^ 2 = s ^ 2 + ‖ξ‖ ^ 2 / 4 := by
    change ‖cgoBeta ξ s • e2‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, he2, mul_one, sq_abs]
    exact Real.sq_sqrt (by positivity)
  have horth : ⟪(cgoVec1 ξ k s).re, (cgoVec1 ξ k s).im⟫ = 0 := by
    change ⟪(1 / 2 : ℝ) • ξ + cgoAlpha k s • e1, cgoBeta ξ s • e2⟫ = 0
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_right, hξ2,
      real_inner_smul_left, real_inner_smul_right, h12]
    ring
  rw [hre_sq, him_sq, horth]
  have hdiff : ‖ξ‖ ^ 2 / 4 + (s ^ 2 + k ^ 2) - (s ^ 2 + ‖ξ‖ ^ 2 / 4) = k ^ 2 := by ring
  rw [hdiff]
  simp

theorem cdot_cgoVec2_self (ξ : R3) (k s : ℝ) :
    cdot (cgoVec2 ξ k s) (cgoVec2 ξ k s) = (k : ℂ) ^ 2 := by
  rw [cdot_self]
  set e1 := cgoFrame ξ 1
  set e2 := cgoFrame ξ 2
  have he1 : ‖e1‖ = 1 := (cgoFrame ξ).orthonormal.1 1
  have he2 : ‖e2‖ = 1 := (cgoFrame ξ).orthonormal.1 2
  have h12 : ⟪e1, e2⟫ = 0 := (cgoFrame ξ).orthonormal.2 (by decide : (1 : Fin 3) ≠ 2)
  have hξ1 : ⟪ξ, e1⟫ = 0 := cgoFrame_inner_one ξ
  have hξ2 : ⟪ξ, e2⟫ = 0 := cgoFrame_inner_two ξ
  have hre_sq : ‖(cgoVec2 ξ k s).re‖ ^ 2 = ‖ξ‖ ^ 2 / 4 + (s ^ 2 + k ^ 2) := by
    change ‖(-(1 / 2 : ℝ)) • ξ + cgoAlpha k s • e1‖ ^ 2 = _
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he1, mul_one,
      real_inner_smul_left, real_inner_smul_right, hξ1, mul_zero, mul_zero, mul_zero, add_zero,
      mul_pow, sq_abs, sq_abs]
    have hα : cgoAlpha k s ^ 2 = s ^ 2 + k ^ 2 := Real.sq_sqrt (by positivity)
    rw [hα]
    ring
  have him_sq : ‖(cgoVec2 ξ k s).im‖ ^ 2 = s ^ 2 + ‖ξ‖ ^ 2 / 4 := by
    change ‖cgoBeta ξ s • e2‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, he2, mul_one, sq_abs]
    exact Real.sq_sqrt (by positivity)
  have horth : ⟪(cgoVec2 ξ k s).re, (cgoVec2 ξ k s).im⟫ = 0 := by
    change ⟪(-(1 / 2 : ℝ)) • ξ + cgoAlpha k s • e1, cgoBeta ξ s • e2⟫ = 0
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_right, hξ2,
      real_inner_smul_left, real_inner_smul_right, h12]
    ring
  rw [hre_sq, him_sq, horth]
  have hdiff : ‖ξ‖ ^ 2 / 4 + (s ^ 2 + k ^ 2) - (s ^ 2 + ‖ξ‖ ^ 2 / 4) = k ^ 2 := by ring
  rw [hdiff]
  simp

theorem evalR_cgoVec1_sub_cgoVec2 (ξ : R3) (k s : ℝ) (x : R3) :
    evalR (cgoVec1 ξ k s) x - evalR (cgoVec2 ξ k s) x = (⟪ξ, x⟫ : ℂ) := by
  unfold evalR cgoVec1 cgoVec2
  simp only [inner_add_left, real_inner_smul_left]
  push_cast
  ring

/-- **Exact CGO Exponential Growth Cancellation Identity:**
`exp (-i ζ₁ · x) * exp (i ζ₂ · x) = exp (-i ⟨ξ, x⟩)` identically on `ℝ³`. -/
theorem cgoPlaneWave_cancel (ξ : R3) (k s : ℝ) (x : R3) :
    Complex.exp (-Complex.I * evalR (cgoVec1 ξ k s) x) *
        Complex.exp (Complex.I * evalR (cgoVec2 ξ k s) x) =
      Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  have hsub := evalR_cgoVec1_sub_cgoVec2 ξ k s x
  calc -Complex.I * evalR (cgoVec1 ξ k s) x + Complex.I * evalR (cgoVec2 ξ k s) x
      = -Complex.I * (evalR (cgoVec1 ξ k s) x - evalR (cgoVec2 ξ k s) x) := by ring
    _ = -Complex.I * (⟪ξ, x⟫ : ℂ) := by rw [hsub]

theorem evalR_cgoVec2_frame_zero (ξ : R3) (k s : ℝ) :
    evalR (cgoVec2 ξ k s) (cgoFrame ξ 0) = ((-(1 / 2 : ℝ) * ‖ξ‖ : ℝ) : ℂ) := by
  unfold evalR cgoVec2
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    cgoFrame_inner_zero, (cgoFrame ξ).orthonormal.2 (by decide : (1 : Fin 3) ≠ 0),
    (cgoFrame ξ).orthonormal.2 (by decide : (2 : Fin 3) ≠ 0)]
  simp

theorem evalR_cgoVec2_frame_one (ξ : R3) (k s : ℝ) :
    evalR (cgoVec2 ξ k s) (cgoFrame ξ 1) = (cgoAlpha k s : ℂ) := by
  unfold evalR cgoVec2
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    cgoFrame_inner_one, real_inner_self_eq_norm_sq, (cgoFrame ξ).orthonormal.1 1,
    (cgoFrame ξ).orthonormal.2 (by decide : (2 : Fin 3) ≠ 1)]
  simp

theorem evalR_cgoVec2_frame_two (ξ : R3) (k s : ℝ) :
    evalR (cgoVec2 ξ k s) (cgoFrame ξ 2) = Complex.I * (cgoBeta ξ s : ℂ) := by
  unfold evalR cgoVec2
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    cgoFrame_inner_two, (cgoFrame ξ).orthonormal.2 (by decide : (1 : Fin 3) ≠ 2),
    real_inner_self_eq_norm_sq, (cgoFrame ξ).orthonormal.1 2]
  simp

/-- Complex plane wave `cgoPlaneWave ζ x = exp (i ζ · x)` on `ℝ³`. -/
def cgoPlaneWave (ζ : ComplexVec3) (x : R3) : ℂ :=
  Complex.exp (Complex.I * evalR ζ x)

private theorem hasFDerivAt_cexp_clm (L : R3 →L[ℝ] ℂ) (x : R3) :
    HasFDerivAt (fun y : R3 => Complex.exp (L y)) (Complex.exp (L x) • L) x := by
  have hexp : HasFDerivAt Complex.exp
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (L x))).restrictScalars ℝ)
      (L x) := (Complex.hasDerivAt_exp (L x)).hasFDerivAt.restrictScalars ℝ
  have hcomp := hexp.comp x L.hasFDerivAt
  have heq :
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        (Complex.exp (L x))).restrictScalars ℝ).comp L =
        Complex.exp (L x) • L := by
    ext v
    simp [mul_comm]
  rw [heq] at hcomp
  exact hcomp

private theorem fderiv_cexp_clm (L : R3 →L[ℝ] ℂ) (x : R3) :
    fderiv ℝ (fun y : R3 => Complex.exp (L y)) x = Complex.exp (L x) • L :=
  (hasFDerivAt_cexp_clm L x).fderiv

private theorem hasFDerivAt_fderiv_cexp_clm (L : R3 →L[ℝ] ℂ) (x : R3) :
    HasFDerivAt (fun y : R3 => fderiv ℝ (fun z : R3 => Complex.exp (L z)) y)
      ((Complex.exp (L x) • L).smulRight L) x := by
  have hfun : (fun y : R3 => fderiv ℝ (fun z : R3 => Complex.exp (L z)) y) =
      fun y : R3 => Complex.exp (L y) • L := funext (fderiv_cexp_clm L)
  rw [hfun]
  exact (hasFDerivAt_cexp_clm L x).smul_const L

/-- **Exact Laplacian Formula for Any Exponential of a Continuous `ℝ`-Linear Map `R3 →L[ℝ] ℂ`:**
`Δ (y ↦ exp (L y)) x = (∑ j, (L (b j))²) * exp (L x)` for any orthonormal basis `b`. -/
theorem laplacian_cexp_clm (L : R3 →L[ℝ] ℂ) (b : OrthonormalBasis (Fin 3) ℝ R3) (x : R3) :
    Δ (fun y : R3 => Complex.exp (L y)) x = (∑ j : Fin 3, (L (b j)) ^ 2) * Complex.exp (L x) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    (hasFDerivAt_fderiv_cexp_clm L x).fderiv, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Exact Classical 3D Helmholtz Identity for Any Complex Plane Wave:**
`Δ (cgoPlaneWave ζ) x + (ζ · ζ) * cgoPlaneWave ζ x = 0` everywhere on `ℝ³`. -/
theorem laplacian_cgoPlaneWave (ζ : ComplexVec3) (x : R3) :
    Δ (cgoPlaneWave ζ) x + cdot ζ ζ * cgoPlaneWave ζ x = 0 := by
  let L : R3 →L[ℝ] ℂ := Complex.I • evalRCLM ζ
  have hfun : cgoPlaneWave ζ = fun y : R3 => Complex.exp (L y) := by
    ext y; simp [cgoPlaneWave, L]
  rw [hfun, laplacian_cexp_clm L (EuclideanSpace.basisFun (Fin 3) ℝ) x]
  have hsum : ∑ j : Fin 3, (L (EuclideanSpace.basisFun (Fin 3) ℝ j)) ^ 2 = -cdot ζ ζ := by
    have hterm : ∀ j : Fin 3,
        (L (EuclideanSpace.basisFun (Fin 3) ℝ j)) ^ 2 =
          -(evalR ζ (EuclideanSpace.basisFun (Fin 3) ℝ j)) ^ 2 := by
      intro j
      simp [L, mul_pow, Complex.I_sq]
    simp_rw [hterm, Finset.sum_neg_distrib,
      sum_sq_evalR_orthonormalBasis ζ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  rw [hsum]
  ring

/-- **Literal Classical 3D Helmholtz PDE for `cgoPlaneWave (cgoVec1 ξ k s)`:**
`(Δ + k²) (e^{i ζ₁ · x}) = 0` everywhere on `ℝ³`. -/
theorem helmholtz_cgoPlaneWave_cgoVec1 (ξ : R3) (k s : ℝ) (x : R3) :
    Δ (cgoPlaneWave (cgoVec1 ξ k s)) x + (k : ℂ) ^ 2 * cgoPlaneWave (cgoVec1 ξ k s) x = 0 := by
  simpa [cdot_cgoVec1_self] using laplacian_cgoPlaneWave (cgoVec1 ξ k s) x

/-- **Literal Classical 3D Helmholtz PDE for `cgoPlaneWave (cgoVec2 ξ k s)`:**
`(Δ + k²) (e^{i ζ₂ · x}) = 0` everywhere on `ℝ³`. -/
theorem helmholtz_cgoPlaneWave_cgoVec2 (ξ : R3) (k s : ℝ) (x : R3) :
    Δ (cgoPlaneWave (cgoVec2 ξ k s)) x + (k : ℂ) ^ 2 * cgoPlaneWave (cgoVec2 ξ k s) x = 0 := by
  simpa [cdot_cgoVec2_self] using laplacian_cgoPlaneWave (cgoVec2 ξ k s) x

/-- Half-integer-shifted Hähner lattice frequency on the `L`-box:
`ν_L(n)_j = (2 π / L) (n_j + (1/2) δ_{j,2})`. -/
def shiftedFreq (L : ℝ) (n : Fin 3 → ℤ) (j : Fin 3) : ℝ :=
  (2 * Real.pi / L) * ((n j : ℝ) + if j = 2 then (1 / 2 : ℝ) else 0)

/-- Smooth half-integer-shifted periodic plane-wave mode on `ℝ³` aligned with basis `b`:
`φ_n(x) = exp (i ∑_j ν_L(n)_j ⟨b j, x⟩)`. -/
def shiftedMode (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (n : Fin 3 → ℤ) (x : R3) : ℂ :=
  Complex.exp (Complex.I * ∑ j : Fin 3, ((shiftedFreq L n j * ⟪b j, x⟫ : ℝ) : ℂ))

/-- Classical Faddeev conjugate-Helmholtz differential operator
`(-Δ - 2 i ζ · ∇) f (x)` computed in any orthonormal basis `b`. -/
def faddeevDiffOp (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (f : R3 → ℂ) (x : R3) : ℂ :=
  -(Δ f x) - 2 * Complex.I * ∑ j : Fin 3, evalR ζ (b j) * fderiv ℝ f x (b j)

/-- Exact Hähner–Faddeev symbol / eigenvalue
`λ_n = ∑_j (ν_L(n)_j² + 2 (ζ₂ · b_j) ν_L(n)_j)` for mode `n ∈ ℤ³`. -/
def faddeevEig (ξ : R3) (k s L : ℝ) (n : Fin 3 → ℤ) : ℂ :=
  ∑ j : Fin 3,
    (((shiftedFreq L n j : ℝ) : ℂ) ^ 2 +
      2 * evalR (cgoVec2 ξ k s) (cgoFrame ξ j) * ((shiftedFreq L n j : ℝ) : ℂ))

private def shiftedModeCLM (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (n : Fin 3 → ℤ) :
    R3 →L[ℝ] ℂ :=
  ∑ j : Fin 3, (Complex.I * (shiftedFreq L n j : ℂ)) • (Complex.ofRealCLM.comp (innerSL ℝ (b j)))

private theorem shiftedModeCLM_apply (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ)
    (n : Fin 3 → ℤ) (x : R3) :
    shiftedModeCLM b L n x =
      Complex.I * ∑ j : Fin 3, ((shiftedFreq L n j * ⟪b j, x⟫ : ℝ) : ℂ) := by
  simp only [shiftedModeCLM, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    innerSL_apply_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

private theorem shiftedModeCLM_basis (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ)
    (n : Fin 3 → ℤ) (j : Fin 3) :
    shiftedModeCLM b L n (b j) = Complex.I * (shiftedFreq L n j : ℂ) := by
  rw [shiftedModeCLM_apply]
  have hinner : ∀ m : Fin 3, ⟪b m, b j⟫ = if m = j then 1 else 0 := fun m =>
    (orthonormal_iff_ite.mp b.orthonormal) m j
  simp_rw [hinner, mul_ite, mul_one, mul_zero, apply_ite Complex.ofReal, Complex.ofReal_zero,
    Finset.sum_ite_eq', Finset.mem_univ]
  simp only [ite_true]

/-- **Exact Classical Eigenfunction PDE for Hähner's Shifted Periodic Modes:**
`(-Δ - 2 i ζ₂ · ∇) φ_n = λ_n φ_n` everywhere on `ℝ³`. -/
theorem faddeevDiffOp_shiftedMode (ξ : R3) (k s L : ℝ) (n : Fin 3 → ℤ) (x : R3) :
    faddeevDiffOp (cgoVec2 ξ k s) (cgoFrame ξ) (shiftedMode (cgoFrame ξ) L n) x =
      faddeevEig ξ k s L n * shiftedMode (cgoFrame ξ) L n x := by
  let b := cgoFrame ξ
  let M : R3 →L[ℝ] ℂ := shiftedModeCLM b L n
  have hfun : shiftedMode b L n = fun y : R3 => Complex.exp (M y) := by
    ext y; simp [shiftedMode, shiftedModeCLM_apply, M]
  unfold faddeevDiffOp faddeevEig
  rw [hfun, laplacian_cexp_clm M b x]
  simp_rw [fderiv_cexp_clm M x, smul_apply, smul_eq_mul]
  have hMb : ∀ j : Fin 3, M (cgoFrame ξ j) = Complex.I * (shiftedFreq L n j : ℂ) :=
    shiftedModeCLM_basis (cgoFrame ξ) L n
  dsimp only [b]
  simp_rw [hMb]
  have hsum1 : -(∑ j : Fin 3, (Complex.I * (shiftedFreq L n j : ℂ)) ^ 2) * Complex.exp (M x) =
      (∑ j : Fin 3, ((shiftedFreq L n j : ℝ) : ℂ) ^ 2) * Complex.exp (M x) := by
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, Complex.I_sq]
    ring
  have hsum2 :
      -2 * Complex.I * ∑ j : Fin 3,
          evalR (cgoVec2 ξ k s) (b j) *
            (Complex.exp (M x) * (Complex.I * (shiftedFreq L n j : ℂ))) =
        (∑ j : Fin 3, 2 * evalR (cgoVec2 ξ k s) (b j) * (shiftedFreq L n j : ℂ)) *
          Complex.exp (M x) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring_nf
    simp only [Complex.I_sq]
    ring
  calc -((∑ j : Fin 3, (Complex.I * (shiftedFreq L n j : ℂ)) ^ 2) * Complex.exp (M x)) -
        2 * Complex.I *
          ∑ j : Fin 3,
            evalR (cgoVec2 ξ k s) (b j) *
              (Complex.exp (M x) * (Complex.I * (shiftedFreq L n j : ℂ)))
      = -(∑ j : Fin 3, (Complex.I * (shiftedFreq L n j : ℂ)) ^ 2) * Complex.exp (M x) +
        (-2 * Complex.I *
          ∑ j : Fin 3,
            evalR (cgoVec2 ξ k s) (b j) *
              (Complex.exp (M x) * (Complex.I * (shiftedFreq L n j : ℂ)))) := by ring
    _ = (∑ j : Fin 3, ((shiftedFreq L n j : ℝ) : ℂ) ^ 2) * Complex.exp (M x) +
        (∑ j : Fin 3, 2 * evalR (cgoVec2 ξ k s) (b j) * (shiftedFreq L n j : ℂ)) *
          Complex.exp (M x) := by rw [hsum1, hsum2]
    _ = (∑ j : Fin 3,
          (((shiftedFreq L n j : ℝ) : ℂ) ^ 2 +
            2 * evalR (cgoVec2 ξ k s) (b j) * (shiftedFreq L n j : ℂ))) *
          Complex.exp (M x) := by rw [← add_mul, ← Finset.sum_add_distrib]

/-- **Literal Classical 3D Helmholtz Eigenfunction Identity for CGO-Modulated Modes:**
`(Δ + k²) (e^{i ζ₂ · x} φ_n(x)) = -λ_n (e^{i ζ₂ · x} φ_n(x))` everywhere on `ℝ³`. -/
theorem helmholtz_cgoPlaneWave_mul_shiftedMode (ξ : R3) (k s L : ℝ) (n : Fin 3 → ℤ) (x : R3) :
    Δ (fun y : R3 => cgoPlaneWave (cgoVec2 ξ k s) y * shiftedMode (cgoFrame ξ) L n y) x +
        (k : ℂ) ^ 2 * (cgoPlaneWave (cgoVec2 ξ k s) x * shiftedMode (cgoFrame ξ) L n x) =
      -(faddeevEig ξ k s L n) *
        (cgoPlaneWave (cgoVec2 ξ k s) x * shiftedMode (cgoFrame ξ) L n x) := by
  let b := cgoFrame ξ
  let Ltot : R3 →L[ℝ] ℂ := Complex.I • evalRCLM (cgoVec2 ξ k s) + shiftedModeCLM b L n
  have hfun : (fun y : R3 => cgoPlaneWave (cgoVec2 ξ k s) y * shiftedMode b L n y) =
      fun y : R3 => Complex.exp (Ltot y) := by
    ext y
    simp only [cgoPlaneWave, shiftedMode, ← Complex.exp_add, Ltot, add_apply, smul_apply,
      evalRCLM_apply, smul_eq_mul, shiftedModeCLM_apply]
  have hpt : cgoPlaneWave (cgoVec2 ξ k s) x * shiftedMode b L n x = Complex.exp (Ltot x) :=
    congrFun hfun x
  rw [hfun, hpt, laplacian_cexp_clm Ltot b x]
  have hsum : ∑ j : Fin 3, (Ltot (b j)) ^ 2 + (k : ℂ) ^ 2 = -(faddeevEig ξ k s L n) := by
    have hsq : ∀ j : Fin 3, (Ltot (b j)) ^ 2 =
        -(evalR (cgoVec2 ξ k s) (b j)) ^ 2 -
          (((shiftedFreq L n j : ℝ) : ℂ) ^ 2 +
            2 * evalR (cgoVec2 ξ k s) (b j) * (shiftedFreq L n j : ℂ)) := by
      intro j
      simp only [Ltot, add_apply, smul_apply, evalRCLM_apply, smul_eq_mul, shiftedModeCLM_basis]
      ring_nf
      simp only [Complex.I_sq]
      ring
    simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      sum_sq_evalR_orthonormalBasis (cgoVec2 ξ k s) b, cdot_cgoVec2_self]
    unfold faddeevEig
    ring
  calc (∑ j : Fin 3, (Ltot (b j)) ^ 2) * Complex.exp (Ltot x) + (k : ℂ) ^ 2 * Complex.exp (Ltot x)
      = (∑ j : Fin 3, (Ltot (b j)) ^ 2 + (k : ℂ) ^ 2) * Complex.exp (Ltot x) := by ring
    _ = -(faddeevEig ξ k s L n) * Complex.exp (Ltot x) := by rw [hsum]

end ComplexWavevectors

/-! ### Section 2: Sharp uniform Faddeev eigenvalue bound & Hähner periodic resolvent on `𝕋³` -/

section PeriodicFaddeevResolvent

/-- Exact imaginary part of the Hähner–Faddeev eigenvalue:
`Im(λ_n) = (4 π √(s² + ‖ξ‖²/4) / L) (n₂ + 1/2)`. -/
theorem faddeevEig_im (ξ : R3) (k s L : ℝ) (n : Fin 3 → ℤ) :
    (faddeevEig ξ k s L n).im = (4 * Real.pi * cgoBeta ξ s / L) * ((n 2 : ℝ) + 1 / 2) := by
  unfold faddeevEig
  rw [Fin.sum_univ_three, Complex.add_im, Complex.add_im]
  rw [evalR_cgoVec2_frame_zero, evalR_cgoVec2_frame_one, evalR_cgoVec2_frame_two]
  have h0 : ((((shiftedFreq L n 0 : ℝ) : ℂ) ^ 2 +
      2 * ((-(1 / 2 : ℝ) * ‖ξ‖ : ℝ) : ℂ) * ((shiftedFreq L n 0 : ℝ) : ℂ))).im = 0 := by
    norm_cast
  have h1 : ((((shiftedFreq L n 1 : ℝ) : ℂ) ^ 2 +
      2 * (cgoAlpha k s : ℂ) * ((shiftedFreq L n 1 : ℝ) : ℂ))).im = 0 := by
    norm_cast
  have h2 : ((((shiftedFreq L n 2 : ℝ) : ℂ) ^ 2 +
      2 * (Complex.I * (cgoBeta ξ s : ℂ)) * ((shiftedFreq L n 2 : ℝ) : ℂ))).im =
      2 * cgoBeta ξ s * shiftedFreq L n 2 := by
    have heq : (((shiftedFreq L n 2 : ℝ) : ℂ) ^ 2 +
        2 * (Complex.I * (cgoBeta ξ s : ℂ)) * ((shiftedFreq L n 2 : ℝ) : ℂ)) =
        (((shiftedFreq L n 2 ^ 2 : ℝ) : ℂ) +
          ((2 * cgoBeta ξ s * shiftedFreq L n 2 : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [heq, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_I_im, Complex.ofReal_re]
  rw [h0, h1, h2, zero_add, zero_add]
  unfold shiftedFreq
  simp only [↓reduceIte]
  ring

/-- Every half-integer `m + 1/2` (`m ∈ ℤ`) has absolute value at least `1/2`. -/
theorem half_le_abs_int_add_half (m : ℤ) : (1 / 2 : ℝ) ≤ |(m : ℝ) + 1 / 2| := by
  by_cases hm : 0 ≤ m
  · have hm' : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hm1 : m ≤ -1 := by omega
    have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast hm1
    rw [abs_of_neg (by linarith)]
    linarith

/-- **Sharp Uniform Hähner–Faddeev Eigenvalue Lower Bound:**
`‖λ_n‖ ≥ 2 π √(s² + ‖ξ‖² / 4) / L` for EVERY `n ∈ ℤ³` and `s, L > 0`. -/
theorem norm_faddeevEig_ge_beta (ξ : R3) (k : ℝ) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (n : Fin 3 → ℤ) :
    2 * Real.pi * cgoBeta ξ s / L ≤ ‖faddeevEig ξ k s L n‖ := by
  have hβ : 0 < cgoBeta ξ s := cgoBeta_pos ξ hs
  have hcoeff : 0 < 4 * Real.pi * cgoBeta ξ s / L := by positivity
  calc 2 * Real.pi * cgoBeta ξ s / L
      = (4 * Real.pi * cgoBeta ξ s / L) * (1 / 2) := by ring
    _ ≤ (4 * Real.pi * cgoBeta ξ s / L) * |(n 2 : ℝ) + 1 / 2| :=
        mul_le_mul_of_nonneg_left (half_le_abs_int_add_half (n 2)) hcoeff.le
    _ = |(4 * Real.pi * cgoBeta ξ s / L) * ((n 2 : ℝ) + 1 / 2)| := by
        rw [abs_mul, abs_of_pos hcoeff]
    _ = |(faddeevEig ξ k s L n).im| := by rw [faddeevEig_im]
    _ ≤ ‖faddeevEig ξ k s L n‖ := Complex.abs_im_le_norm _

/-- **Uniform `s`-Linear Hähner–Faddeev Eigenvalue Lower Bound:**
`‖λ_n‖ ≥ 2 π s / L > 0` for EVERY `n ∈ ℤ³` and `s, L > 0`. -/
theorem norm_faddeevEig_ge (ξ : R3) (k : ℝ) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (n : Fin 3 → ℤ) :
    2 * Real.pi * s / L ≤ ‖faddeevEig ξ k s L n‖ := by
  calc 2 * Real.pi * s / L
      ≤ 2 * Real.pi * cgoBeta ξ s / L := by
        gcongr
        exact cgoBeta_ge_self ξ hs.le
    _ ≤ ‖faddeevEig ξ k s L n‖ := norm_faddeevEig_ge_beta ξ k hs hL n

theorem faddeevEig_ne_zero (ξ : R3) (k : ℝ) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (n : Fin 3 → ℤ) :
    faddeevEig ξ k s L n ≠ 0 := by
  intro h0
  have hle := norm_faddeevEig_ge ξ k hs hL n
  rw [h0, norm_zero] at hle
  have hpos : 0 < 2 * Real.pi * s / L := by positivity
  linarith

theorem norm_inv_faddeevEig_le (ξ : R3) (k : ℝ) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (n : Fin 3 → ℤ) :
    ‖(faddeevEig ξ k s L n)⁻¹‖ ≤ L / (2 * Real.pi * s) := by
  rw [norm_inv]
  have hpos : 0 < 2 * Real.pi * s / L := by positivity
  calc ‖faddeevEig ξ k s L n‖⁻¹
      ≤ (2 * Real.pi * s / L)⁻¹ := inv_anti₀ hpos (norm_faddeevEig_ge ξ k hs hL n)
    _ = L / (2 * Real.pi * s) := by field_simp [hL.ne', hs.ne', Real.pi_pos.ne']

/-- Square-summable sequence space `ℓ²(ℤ³, ℂ)`. -/
abbrev l2Z3 := lp (fun _ : Fin 3 → ℤ => ℂ) 2

/-- Bounded diagonal multiplier operator `v ↦ (n ↦ m n * v n)` on `ℓ²(ℤ³, ℂ)` with operator norm
at most `C` whenever `∀ n, ‖m n‖ ≤ C`. -/
def l2Z3DiagCLM (m : (Fin 3 → ℤ) → ℂ) {C : ℝ} (hC : 0 ≤ C) (hm : ∀ n, ‖m n‖ ≤ C) :
    l2Z3 →L[ℂ] l2Z3 :=
  LinearMap.mkContinuous
    { toFun := fun v =>
        ⟨fun n => m n * v n, by
          have hg : Memℓp (fun n : Fin 3 → ℤ => C * ‖v n‖) 2 :=
            ((lp.memℓp v).norm).const_mul C
          exact hg.mono fun n => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hm n) (norm_nonneg _)⟩
      map_add' := fun u v => by
        ext n
        change m n * (u n + v n) = m n * u n + m n * v n
        ring
      map_smul' := fun c v => by
        ext n
        change m n * (c * v n) = c * (m n * v n)
        ring }
    C
    fun v => by
      have hC_eq : ‖(C : ℂ) • v‖ = C * ‖v‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]
      rw [← hC_eq]
      refine lp.norm_mono (OfNat.ofNat_ne_zero 2) fun n => ?_
      change ‖m n * v n‖ ≤ ‖((C : ℂ) • v) n‖
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (hm n) (norm_nonneg _)

@[simp]
theorem l2Z3DiagCLM_apply (m : (Fin 3 → ℤ) → ℂ) {C : ℝ} (hC : 0 ≤ C) (hm : ∀ n, ‖m n‖ ≤ C)
    (v : l2Z3) (n : Fin 3 → ℤ) :
    l2Z3DiagCLM m hC hm v n = m n * v n := rfl

theorem norm_l2Z3DiagCLM_le (m : (Fin 3 → ℤ) → ℂ) {C : ℝ} (hC : 0 ≤ C) (hm : ∀ n, ‖m n‖ ≤ C) :
    ‖l2Z3DiagCLM m hC hm‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

/-- Normalized product Haar probability measure on the 3-torus `UnitAddTorus (Fin 3)`. -/
abbrev torusMeasure3 : Measure (UnitAddTorus (Fin 3)) :=
  Measure.pi (fun _ : Fin 3 => AddCircle.haarAddCircle)

/-- Complex Hilbert space `L²(UnitAddTorus (Fin 3))` with respect to normalized Haar measure. -/
abbrev L2Torus3 := Lp ℂ 2 torusMeasure3

/-- **Hähner's (1996) Periodic 3D Faddeev Green's Operator** on `L²(UnitAddTorus (Fin 3))`,
diagonalized in the multivariate Fourier basis with symbol `(faddeevEig ξ k s L n)⁻¹`. -/
def faddeevTorusOp (ξ : R3) (k : ℝ) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) :
    L2Torus3 →L[ℂ] L2Torus3 :=
  ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap
    ).comp
    ((l2Z3DiagCLM (fun n => (faddeevEig ξ k s L n)⁻¹) (by positivity)
        (norm_inv_faddeevEig_le ξ k hs hL)).comp
      (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.toContinuousLinearEquiv.toContinuousLinearMap)

/-- **Exact Sharp Operator-Norm Decay of Hähner's Periodic 3D Faddeev Resolvent:**
`‖faddeevTorusOp ξ k hs hL‖ ≤ L / (2 π s)` for all `ξ ∈ ℝ³`, `k ∈ ℝ`, `s > 0`, `L > 0`. -/
theorem norm_faddeevTorusOp_le (ξ : R3) (k : ℝ) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) :
    ‖faddeevTorusOp ξ k hs hL‖ ≤ L / (2 * Real.pi * s) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  unfold faddeevTorusOp
  change ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm
      (l2Z3DiagCLM (fun n => (faddeevEig ξ k s L n)⁻¹) (by positivity)
        (norm_inv_faddeevEig_le ξ k hs hL)
        ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr f))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  calc ‖l2Z3DiagCLM (fun n => (faddeevEig ξ k s L n)⁻¹) (by positivity)
          (norm_inv_faddeevEig_le ξ k hs hL)
          ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr f)‖
      ≤ L / (2 * Real.pi * s) * ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr f‖ :=
        ((l2Z3DiagCLM _ _ _).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (norm_l2Z3DiagCLM_le _ _ _) (norm_nonneg _))
    _ = L / (2 * Real.pi * s) * ‖f‖ := by rw [LinearIsometryEquiv.norm_map]

/-- Exact Fourier-coefficient diagonalization of `faddeevTorusOp`. -/
theorem faddeevTorusOp_repr (ξ : R3) (k : ℝ) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (f : L2Torus3) (n : Fin 3 → ℤ) :
    (UnitAddTorus.mFourierBasis (d := Fin 3)).repr (faddeevTorusOp ξ k hs hL f) n =
      (faddeevEig ξ k s L n)⁻¹ * (UnitAddTorus.mFourierBasis (d := Fin 3)).repr f n := by
  unfold faddeevTorusOp
  change (UnitAddTorus.mFourierBasis (d := Fin 3)).repr
      ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm
        (l2Z3DiagCLM (fun n => (faddeevEig ξ k s L n)⁻¹) (by positivity)
          (norm_inv_faddeevEig_le ξ k hs hL)
          ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr f))) n = _
  rw [LinearIsometryEquiv.apply_symm_apply, l2Z3DiagCLM_apply]

/-- Exact eigenfunction action of `faddeevTorusOp` on Fourier monomials `mFourierLp 2 n`. -/
theorem faddeevTorusOp_mFourierLp (ξ : R3) (k : ℝ) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (n : Fin 3 → ℤ) :
    faddeevTorusOp ξ k hs hL (UnitAddTorus.mFourierLp (d := Fin 3) 2 n) =
      (faddeevEig ξ k s L n)⁻¹ • UnitAddTorus.mFourierLp (d := Fin 3) 2 n := by
  apply (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.injective
  ext m
  rw [faddeevTorusOp_repr, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    ← UnitAddTorus.coe_mFourierBasis (d := Fin 3), HilbertBasis.repr_self]
  by_cases hmn : m = n
  · subst hmn; rfl
  · simp [lp.single_apply, hmn]

end PeriodicFaddeevResolvent

/-! ### Section 3: Box-to-torus change of variables & arbitrary-contrast closed-form CGO solution -/

section BoxEmbeddingAndCGOSolution

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Centered coordinate box `Q_L(b) = {x ∈ ℝ³ | ∀ j, ⟨b j, x⟩ ∈ (-L/2, L/2]}` of side length `L`
aligned with orthonormal basis `b`. -/
def boxSet (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) : Set R3 :=
  {x : R3 | ∀ j : Fin 3, ⟪b j, x⟫ ∈ Set.Ioc (-L / 2) (L / 2)}

theorem measurableSet_boxSet (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) :
    MeasurableSet (boxSet b L) := by
  have heq : boxSet b L =
      ⋂ j : Fin 3, (fun x : R3 => ⟪b j, x⟫) ⁻¹' Set.Ioc (-L / 2) (L / 2) := by
    ext x; simp [boxSet]
  rw [heq]
  exact MeasurableSet.iInter fun j =>
    measurableSet_Ioc.preimage (continuous_const.inner continuous_id).measurable

/-- Any ball `closedBall 0 R` fits strictly inside the centered `L`-box whenever `2 R < L`. -/
theorem closedBall_subset_boxSet {R L : ℝ} (hRL : 2 * R < L)
    (b : OrthonormalBasis (Fin 3) ℝ R3) :
    Metric.closedBall (0 : R3) R ⊆ boxSet b L := by
  intro x hx j
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have habs : |⟪b j, x⟫| ≤ R := by
    calc |⟪b j, x⟫| ≤ ‖b j‖ * ‖x‖ := abs_real_inner_le_norm (b j) x
      _ = 1 * ‖x‖ := by rw [b.orthonormal.1 j]
      _ = ‖x‖ := one_mul _
      _ ≤ R := hx
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  exact ⟨by linarith, by linarith⟩

/-- Centered unit cube `(-1/2, 1/2]³ ⊆ (Fin 3 → ℝ)`. -/
def unitCube3 : Set (Fin 3 → ℝ) :=
  {t : Fin 3 → ℝ | ∀ j : Fin 3, t j ∈ Set.Ioc (-1 / 2 : ℝ) ((-1 / 2 : ℝ) + 1)}

/-- Measurable chart `UnitAddTorus (Fin 3) → R3` mapping the unit 3-torus bijectively onto the
centered `L`-box `boxSet b L`. -/
def torusToBox (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (τ : UnitAddTorus (Fin 3)) : R3 :=
  b.repr.symm (WithLp.toLp 2 (fun j =>
    L * (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1 j))

theorem measurable_torusToBox (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) :
    Measurable (torusToBox b L) := by
  unfold torusToBox
  have h1 : Measurable (fun τ : UnitAddTorus (Fin 3) =>
      (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1) :=
    measurable_subtype_coe.comp (UnitAddTorus.measurableEquivPiIoc _).measurable
  have h2 : Measurable (fun t : Fin 3 → ℝ => L • t) := measurable_const_smul L
  have h3 : Measurable (WithLp.toLp 2 : (Fin 3 → ℝ) → R3) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable
  exact b.repr.symm.continuous.measurable.comp (h3.comp (h2.comp h1))

theorem torusToBox_mem_boxSet (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L)
    (τ : UnitAddTorus (Fin 3)) :
    torusToBox b L τ ∈ boxSet b L := by
  intro j
  have hj := (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).2 j
  have hcoord : ⟪b j, torusToBox b L τ⟫ =
      L * (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1 j := by
    unfold torusToBox
    rw [← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [hcoord]
  exact ⟨by nlinarith [hj.1], by nlinarith [hj.2]⟩

/-- **Exact Box-to-Torus Pushforward Measure Identity:**
`Measure.map (torusToBox b L) torusMeasure3 = L⁻³ • volume.restrict (boxSet b L)`. -/
theorem map_torusToBox_eq (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) :
    Measure.map (torusToBox b L) torusMeasure3 =
      ENNReal.ofReal ((L ^ 3)⁻¹) • ((volume : Measure R3).restrict (boxSet b L)) := by
  let e1 := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ))
  let f2 : {t : Fin 3 → ℝ // ∀ j, t j ∈ Set.Ioc (-1 / 2 : ℝ) ((-1 / 2 : ℝ) + 1)} → (Fin 3 → ℝ) :=
    Subtype.val
  let f3 : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun t => L • t
  let f4 : (Fin 3 → ℝ) → R3 := WithLp.toLp 2
  let f5 : R3 → R3 := b.repr.symm
  have hcomp : torusToBox b L = (f5 ∘ f4) ∘ f3 ∘ f2 ∘ e1 := rfl
  have hvol_torus : (volume : Measure (UnitAddTorus (Fin 3))) = torusMeasure3 := rfl
  have hm1 : Measure.map e1 torusMeasure3 = (volume : Measure (Fin 3 → ℝ)).comap f2 := by
    rw [← hvol_torus]
    exact (UnitAddTorus.measurePreserving_equivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ))).map_eq
  have huc : MeasurableSet unitCube3 :=
    MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  have hm2 : Measure.map f2 ((volume : Measure (Fin 3 → ℝ)).comap f2) =
      (volume : Measure (Fin 3 → ℝ)).restrict unitCube3 := by
    exact map_comap_subtype_coe huc volume
  let boxPi : Set (Fin 3 → ℝ) := {t : Fin 3 → ℝ | ∀ j : Fin 3, t j ∈ Set.Ioc (-L / 2) (L / 2)}
  have hm3 : Measure.map f3 ((volume : Measure (Fin 3 → ℝ)).restrict unitCube3) =
      ENNReal.ofReal ((L ^ 3)⁻¹) • ((volume : Measure (Fin 3 → ℝ)).restrict boxPi) := by
    ext s hs
    rw [Measure.map_apply (measurable_const_smul L) hs, Measure.restrict_apply
      (hs.preimage (measurable_const_smul L)), smul_apply, Measure.restrict_apply hs,
      smul_eq_mul]
    have hpre : f3 ⁻¹' s ∩ unitCube3 = f3 ⁻¹' (s ∩ boxPi) := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, unitCube3, boxPi,
        Set.mem_Ioc, f3, Pi.smul_apply, smul_eq_mul]
      refine and_congr_right fun _ => forall_congr' fun j => ⟨fun h => ?_, fun h => ?_⟩
      · exact ⟨by nlinarith [h.1], by nlinarith [h.2]⟩
      · exact ⟨by nlinarith [h.1], by nlinarith [h.2]⟩
    rw [hpre]
    have hsmul := Measure.addHaar_preimage_smul (volume : Measure (Fin 3 → ℝ)) hL.ne' (s ∩ boxPi)
    have hfin : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
    rw [hfin, abs_of_pos (inv_pos.mpr (pow_pos hL 3))] at hsmul
    exact hsmul
  have h45 : MeasurePreserving (f5 ∘ f4) (volume : Measure (Fin 3 → ℝ)) (volume : Measure R3) :=
    b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp (Fin 3))
  have hm45 : Measure.map (f5 ∘ f4) ((volume : Measure (Fin 3 → ℝ)).restrict boxPi) =
      (volume : Measure R3).restrict (boxSet b L) := by
    let e45 : (Fin 3 → ℝ) ≃ᵐ R3 :=
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).trans b.repr.symm.toMeasurableEquiv
    have he45_coe : (e45 : (Fin 3 → ℝ) → R3) = f5 ∘ f4 := rfl
    ext s hs
    rw [← he45_coe, Measure.map_apply e45.measurable hs,
      Measure.restrict_apply (hs.preimage e45.measurable), Measure.restrict_apply hs]
    have hpre_eq : e45 ⁻¹' s ∩ boxPi = e45 ⁻¹' (s ∩ boxSet b L) := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, boxPi, boxSet, e45,
        MeasurableEquiv.trans_apply, LinearIsometryEquiv.coe_toMeasurableEquiv]
      refine and_congr_right fun _ => forall_congr' fun j => ?_
      have hcoord : ⟪b j, b.repr.symm (WithLp.toLp 2 t)⟫ = t j := by
        rw [← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
      change t j ∈ Set.Ioc (-L / 2) (L / 2) ↔
        ⟪b j, b.repr.symm (WithLp.toLp 2 t)⟫ ∈ Set.Ioc (-L / 2) (L / 2)
      rw [hcoord]
    rw [hpre_eq]
    have hmap := h45.measure_preimage (hs.inter (measurableSet_boxSet b L)).nullMeasurableSet
    simpa only [he45_coe] using hmap
  have hmeas_45 : Measurable (f5 ∘ f4) :=
    b.repr.symm.continuous.measurable.comp (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable
  have hmeas_3 : Measurable f3 := measurable_const_smul L
  have hmeas_2 : Measurable f2 := measurable_subtype_coe
  have hmeas_1 : Measurable e1 := e1.measurable
  rw [hcomp, ← Measure.map_map hmeas_45 (hmeas_3.comp (hmeas_2.comp hmeas_1)),
    ← Measure.map_map hmeas_3 (hmeas_2.comp hmeas_1),
    ← Measure.map_map hmeas_2 hmeas_1, hm1, hm2, hm3, Measure.map_smul, hm45]
  exact hmeas_45.aemeasurable

/-- Exact change-of-variables formula between `UnitAddTorus (Fin 3)` and `boxSet b L`. -/
theorem integral_torusToBox (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : R3 → E} (hf : AEStronglyMeasurable f ((volume : Measure R3).restrict (boxSet b L))) :
    ∫ τ, f (torusToBox b L τ) ∂torusMeasure3 = (L ^ 3)⁻¹ • ∫ x in boxSet b L, f x := by
  have hf_map : AEStronglyMeasurable f (Measure.map (torusToBox b L) torusMeasure3) := by
    rw [map_torusToBox_eq b hL]
    exact hf.smul_measure _
  rw [← integral_map (measurable_torusToBox b L).aemeasurable hf_map,
    map_torusToBox_eq b hL, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]

/-- Pullback of the scaled scatterer potential `q(x) = 1_X(x) k² η(x)` to `UnitAddTorus (Fin 3)`. -/
def torusContrastFun (k : ℝ) {X : Set R3} (η : LInfR3 X)
    (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (τ : UnitAddTorus (Fin 3)) : ℂ :=
  ((k ^ 2 : ℝ) : ℂ) * X.indicator (η : R3 → ℂ) (torusToBox b L τ)

theorem aestronglyMeasurable_torusContrastFun (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    (η : LInfR3 X) (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) :
    AEStronglyMeasurable (torusContrastFun k η b L) torusMeasure3 := by
  have h1 : AEStronglyMeasurable (η : R3 → ℂ) ((volume : Measure R3).restrict X) :=
    Lp.aestronglyMeasurable η
  have h2 : AEStronglyMeasurable (X.indicator (η : R3 → ℂ)) (volume : Measure R3) :=
    (aestronglyMeasurable_indicator_iff hX).mpr h1
  have hq_m : AEStronglyMeasurable (fun x : R3 => ((k ^ 2 : ℝ) : ℂ) * X.indicator (η : R3 → ℂ) x)
      (Measure.map (torusToBox b L) torusMeasure3) := by
    rw [map_torusToBox_eq b hL]
    exact (aestronglyMeasurable_const.mul h2.restrict).smul_measure _
  exact hq_m.comp_measurable (measurable_torusToBox b L)

theorem ae_norm_torusContrastFun_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X) (η : LInfR3 X)
    (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) :
    ∀ᵐ τ ∂torusMeasure3, ‖torusContrastFun k η b L τ‖ ≤ k ^ 2 * ‖η‖ := by
  have hη_ae : ∀ᵐ x ∂((volume : Measure R3).restrict X), ‖(η : R3 → ℂ) x‖ ≤ ‖η‖ := by
    have hess : eLpNormEssSup (η : R3 → ℂ) ((volume : Measure R3).restrict X) =
        ENNReal.ofReal ‖η‖ := by
      rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable η), Lp.norm_def,
        ENNReal.ofReal_toReal (Lp.memLp η).eLpNorm_ne_top]
    filter_upwards [ae_le_eLpNormEssSup (f := (η : R3 → ℂ))
      (μ := (volume : Measure R3).restrict X)] with x hx
    rw [hess, ← ofReal_norm] at hx
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg η)).mp hx
  let N : Set R3 := {x : R3 | x ∈ X ∧ ¬‖(η : R3 → ℂ) x‖ ≤ ‖η‖}
  have hN_zero : volume N = 0 := by
    have hsub : N ⊆ {x : R3 | x ∈ X → ‖(η : R3 → ℂ) x‖ ≤ ‖η‖}ᶜ := by
      intro x hx h
      exact hx.2 (h hx.1)
    have hcompl_zero : volume {x : R3 | x ∈ X → ‖(η : R3 → ℂ) x‖ ≤ ‖η‖}ᶜ = 0 := by
      rw [ae_restrict_iff' hX] at hη_ae
      exact hη_ae
    exact measure_mono_null hsub hcompl_zero
  let N' : Set R3 := toMeasurable volume N
  have hN'_meas : MeasurableSet N' := measurableSet_toMeasurable volume N
  have hN'_zero : volume N' = 0 := by rw [measure_toMeasurable]; exact hN_zero
  have hN'_pull : torusMeasure3 (torusToBox b L ⁻¹' N') = 0 := by
    have hmap : Measure.map (torusToBox b L) torusMeasure3 N' =
        torusMeasure3 (torusToBox b L ⁻¹' N') :=
      Measure.map_apply (measurable_torusToBox b L) hN'_meas
    rw [← hmap, map_torusToBox_eq b hL, smul_apply, smul_eq_mul,
      Measure.restrict_apply hN'_meas]
    have h0 : volume (N' ∩ boxSet b L) = 0 := measure_mono_null Set.inter_subset_left hN'_zero
    rw [h0, mul_zero]
  have hnotN' : ∀ᵐ τ ∂torusMeasure3, torusToBox b L τ ∉ N' := by
    rw [ae_iff]
    simpa [Set.preimage] using hN'_pull
  filter_upwards [hnotN'] with τ hτ
  unfold torusContrastFun
  by_cases hmem : torusToBox b L τ ∈ X
  · rw [Set.indicator_of_mem hmem]
    have hle : ‖(η : R3 → ℂ) (torusToBox b L τ)‖ ≤ ‖η‖ := by
      by_contra hlt
      exact hτ (subset_toMeasurable volume N ⟨hmem, hlt⟩)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k)]
    exact mul_le_mul_of_nonneg_left hle (sq_nonneg k)
  · rw [Set.indicator_of_notMem hmem, mul_zero, norm_zero]
    positivity

theorem memLp_torusContrastFun_mul (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    (η : LInfR3 X) (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) (f : L2Torus3) :
    MemLp (fun τ => torusContrastFun k η b L τ * f τ) 2 torusMeasure3 := by
  have hmeas : AEStronglyMeasurable (fun τ => torusContrastFun k η b L τ * f τ) torusMeasure3 :=
    (aestronglyMeasurable_torusContrastFun k hX η b hL).mul (Lp.aestronglyMeasurable f)
  have hdom : MemLp (fun τ => (k ^ 2 * ‖η‖) * ‖f τ‖) 2 torusMeasure3 :=
    (Lp.memLp f).norm.const_mul (k ^ 2 * ‖η‖)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_norm_torusContrastFun_le k hX η b hL] with τ hτ
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hτ (norm_nonneg _)

/-- Bounded multiplication operator `M_{k² η} : L²(𝕋³) →L[ℂ] L²(𝕋³)` by the pulled-back contrast
potential `q(τ) = 1_X(torusToBox b L τ) k² η(torusToBox b L τ)`. -/
def torusContrastMulCLM (k : ℝ) {X : Set R3} (hX : MeasurableSet X) (η : LInfR3 X)
    (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) :
    L2Torus3 →L[ℂ] L2Torus3 :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        (memLp_torusContrastFun_mul k hX η b hL f).toLp
          (fun τ => torusContrastFun k η b L τ * f τ)
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(memLp_torusContrastFun_mul k hX η b hL (f + g)).coeFn_toLp,
          (memLp_torusContrastFun_mul k hX η b hL f).coeFn_toLp,
          (memLp_torusContrastFun_mul k hX η b hL g).coeFn_toLp,
          Lp.coeFn_add f g,
          Lp.coeFn_add
            ((memLp_torusContrastFun_mul k hX η b hL f).toLp
              (fun τ => torusContrastFun k η b L τ * f τ))
            ((memLp_torusContrastFun_mul k hX η b hL g).toLp
              (fun τ => torusContrastFun k η b L τ * g τ))] with τ h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, mul_add, h5, Pi.add_apply, h2, h3]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(memLp_torusContrastFun_mul k hX η b hL (c • f)).coeFn_toLp,
          (memLp_torusContrastFun_mul k hX η b hL f).coeFn_toLp,
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c
            ((memLp_torusContrastFun_mul k hX η b hL f).toLp
              (fun τ => torusContrastFun k η b L τ * f τ))] with τ h1 h2 h3 h4
        simp only [RingHom.id_apply] at h4 ⊢
        rw [h1, h3, Pi.smul_apply, smul_eq_mul, h4, Pi.smul_apply, smul_eq_mul, h2]
        ring }
    (k ^ 2 * ‖η‖)
    fun f => by
      change ‖(memLp_torusContrastFun_mul k hX η b hL f).toLp _‖ ≤ (k ^ 2 * ‖η‖) * ‖f‖
      rw [Lp.norm_toLp, Lp.norm_def]
      have hmeas_mul : AEStronglyMeasurable (fun τ => torusContrastFun k η b L τ * f τ)
          torusMeasure3 :=
        (aestronglyMeasurable_torusContrastFun k hX η b hL).mul (Lp.aestronglyMeasurable f)
      have hpt : ∀ᵐ τ ∂torusMeasure3,
          ‖torusContrastFun k η b L τ * f τ‖ ≤
            ‖(((k ^ 2 * ‖η‖ : ℝ) : ℂ) • (f : UnitAddTorus (Fin 3) → ℂ)) τ‖ := by
        filter_upwards [ae_norm_torusContrastFun_le k hX η b hL] with τ hτ
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right hτ (norm_nonneg _)
      have hmul : eLpNorm (fun τ => torusContrastFun k η b L τ * f τ) 2 torusMeasure3 ≤
          ENNReal.ofReal (k ^ 2 * ‖η‖) * eLpNorm f 2 torusMeasure3 := by
        calc eLpNorm (fun τ => torusContrastFun k η b L τ * f τ) 2 torusMeasure3
            ≤ eLpNorm (((k ^ 2 * ‖η‖ : ℝ) : ℂ) • (f : UnitAddTorus (Fin 3) → ℂ)) 2
                torusMeasure3 :=
              eLpNorm_mono_ae hmeas_mul hpt
          _ = ‖((k ^ 2 * ‖η‖ : ℝ) : ℂ)‖ₑ * eLpNorm f 2 torusMeasure3 :=
              eLpNorm_const_smul ((k ^ 2 * ‖η‖ : ℝ) : ℂ) (f : UnitAddTorus (Fin 3) → ℂ)
                2 torusMeasure3
          _ = ENNReal.ofReal (k ^ 2 * ‖η‖) * eLpNorm f 2 torusMeasure3 := by
              rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (by positivity)]
      calc (eLpNorm (fun τ => torusContrastFun k η b L τ * f τ) 2 torusMeasure3).toReal
          ≤ (ENNReal.ofReal (k ^ 2 * ‖η‖) * eLpNorm f 2 torusMeasure3).toReal :=
            ENNReal.toReal_mono
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) hmul
        _ = (k ^ 2 * ‖η‖) * (eLpNorm f 2 torusMeasure3).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

theorem torusContrastMulCLM_coeFn (k : ℝ) {X : Set R3} (hX : MeasurableSet X) (η : LInfR3 X)
    (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) (f : L2Torus3) :
    (torusContrastMulCLM k hX η b hL f : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3]
      fun τ => torusContrastFun k η b L τ * f τ :=
  (memLp_torusContrastFun_mul k hX η b hL f).coeFn_toLp

theorem norm_torusContrastMulCLM_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X) (η : LInfR3 X)
    (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) :
    ‖torusContrastMulCLM k hX η b hL‖ ≤ k ^ 2 * ‖η‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Half-period phase factor `e^{i (π / L) ⟨b 2, x⟩}` linking `L`-periodic functions on
`UnitAddTorus (Fin 3)` to half-integer-shifted Hähner modes on `boxSet b L`. -/
def halfPhase (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (x : R3) : ℂ :=
  Complex.exp (Complex.I * (((Real.pi / L) * ⟪b 2, x⟫ : ℝ) : ℂ))

theorem norm_halfPhase (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (x : R3) :
    ‖halfPhase b L x‖ = 1 := by
  unfold halfPhase
  have harg : Complex.I * (((Real.pi / L) * ⟪b 2, x⟫ : ℝ) : ℂ) =
      (((Real.pi / L) * ⟪b 2, x⟫ : ℝ) : ℂ) * Complex.I := mul_comm _ _
  rw [harg, Complex.norm_exp_ofReal_mul_I]

theorem measurable_halfPhase (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) :
    Measurable (halfPhase b L) := by
  unfold halfPhase
  have h1 : Measurable (fun x : R3 => (((Real.pi / L) * ⟪b 2, x⟫ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul (continuous_const.inner continuous_id).measurable)
  exact Complex.continuous_exp.measurable.comp (measurable_const.mul h1)

/-- Shifted periodic source term `τ ↦ conj(halfPhase(torusToBox τ)) * q(τ) ∈ L²(𝕋³)` driving
Hähner's periodic Faddeev CGO equation `v - G_{ζ₂}(M_q v) = G_{ζ₂}(source)`. -/
def torusSource (k : ℝ) {X : Set R3} (hX : MeasurableSet X) (η : LInfR3 X)
    (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) :
    L2Torus3 :=
  have hmeas : AEStronglyMeasurable
      (fun τ => conj (halfPhase b L (torusToBox b L τ)) * torusContrastFun k η b L τ)
      torusMeasure3 :=
    (Complex.continuous_conj.measurable.comp
      ((measurable_halfPhase b L).comp (measurable_torusToBox b L))).aestronglyMeasurable.mul
      (aestronglyMeasurable_torusContrastFun k hX η b hL)
  have hmem : MemLp
      (fun τ => conj (halfPhase b L (torusToBox b L τ)) * torusContrastFun k η b L τ)
      2 torusMeasure3 := by
    refine MemLp.of_bound hmeas (k ^ 2 * ‖η‖) ?_
    filter_upwards [ae_norm_torusContrastFun_le k hX η b hL] with τ hτ
    rw [norm_mul, RCLike.norm_conj, norm_halfPhase, one_mul]
    exact hτ
  hmem.toLp _

theorem norm_torusSource_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X) (η : LInfR3 X)
    (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) :
    ‖torusSource k hX η b hL‖ ≤ k ^ 2 * ‖η‖ := by
  unfold torusSource
  rw [Lp.norm_toLp]
  have hmeas : AEStronglyMeasurable
      (fun τ => conj (halfPhase b L (torusToBox b L τ)) * torusContrastFun k η b L τ)
      torusMeasure3 :=
    (Complex.continuous_conj.measurable.comp
      ((measurable_halfPhase b L).comp (measurable_torusToBox b L))).aestronglyMeasurable.mul
      (aestronglyMeasurable_torusContrastFun k hX η b hL)
  have hbound : ∀ᵐ τ ∂torusMeasure3,
      ‖conj (halfPhase b L (torusToBox b L τ)) * torusContrastFun k η b L τ‖ ≤ k ^ 2 * ‖η‖ := by
    filter_upwards [ae_norm_torusContrastFun_le k hX η b hL] with τ hτ
    rw [norm_mul, RCLike.norm_conj, norm_halfPhase, one_mul]
    exact hτ
  have hle := eLpNorm_le_of_ae_bound (p := 2) hmeas hbound
  have huniv : torusMeasure3 Set.univ = 1 := measure_univ
  simp only [huniv, ENNReal.one_rpow, one_mul] at hle
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans
    (le_of_eq (ENNReal.toReal_ofReal (by positivity)))

/-- **Faddeev CGO Iteration Operator** `T(ξ, k, s) = G_{ζ₂} ∘ M_{k²η} : L²(𝕋³) →L[ℂ] L²(𝕋³)`. -/
def cgoIterOp (ξ : R3) (k : ℝ) {X : Set R3} (hX : MeasurableSet X) (η : LInfR3 X)
    {s L : ℝ} (hs : 0 < s) (hL : 0 < L) :
    L2Torus3 →L[ℂ] L2Torus3 :=
  faddeevTorusOp ξ k hs hL * torusContrastMulCLM k hX η (cgoFrame ξ) hL

/-- **Sharp `O(s⁻¹)` Contraction Bound for the 3D Faddeev CGO Iteration Operator:**
`‖G_{ζ₂} M_{k²η}‖ ≤ L k² ‖η‖ / (2 π s)` for **any** `η ∈ L^∞(X)` — breaks the Born radius! -/
theorem norm_cgoIterOp_le (ξ : R3) (k : ℝ) {X : Set R3} (hX : MeasurableSet X) (η : LInfR3 X)
    {s L : ℝ} (hs : 0 < s) (hL : 0 < L) :
    ‖cgoIterOp ξ k hX η hs hL‖ ≤ L * k ^ 2 * ‖η‖ / (2 * Real.pi * s) := by
  unfold cgoIterOp
  calc ‖faddeevTorusOp ξ k hs hL * torusContrastMulCLM k hX η (cgoFrame ξ) hL‖
      ≤ ‖faddeevTorusOp ξ k hs hL‖ * ‖torusContrastMulCLM k hX η (cgoFrame ξ) hL‖ :=
        norm_mul_le _ _
    _ ≤ (L / (2 * Real.pi * s)) * (k ^ 2 * ‖η‖) :=
        mul_le_mul (norm_faddeevTorusOp_le ξ k hs hL)
          (norm_torusContrastMulCLM_le k hX η (cgoFrame ξ) hL) (norm_nonneg _)
          (by positivity)
    _ = L * k ^ 2 * ‖η‖ / (2 * Real.pi * s) := by ring

theorem norm_cgoIterOp_lt_one (ξ : R3) (k : ℝ) {X : Set R3} (hX : MeasurableSet X) (η : LInfR3 X)
    {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hs_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s) :
    ‖cgoIterOp ξ k hX η hs hL‖ < 1 := by
  refine (norm_cgoIterOp_le ξ k hX η hs hL).trans_lt ?_
  rw [div_lt_one (by positivity)]
  have hpi : 0 < 2 * Real.pi := by positivity
  have h1 := (div_lt_iff₀ hpi).mp hs_big
  linarith

/-- **Closed-Form Arbitrary-Contrast 3D Faddeev CGO Remainder**
`r_{ζ₂} = ∑' n, (G_{ζ₂} M_{k²η})^n (G_{ζ₂} source) ∈ L²(𝕋³)`, defined via Rung 2's Banach Neumann
series for EVERY `η ∈ L^∞(X)` without any Born smallness assumption. -/
def cgoRemainder (ξ : R3) (k : ℝ) {X : Set R3} (hX : MeasurableSet X) (η : LInfR3 X)
    {s L : ℝ} (hs : 0 < s) (hL : 0 < L) :
    L2Torus3 :=
  neumannInverse (cgoIterOp ξ k hX η hs hL)
    (faddeevTorusOp ξ k hs hL (torusSource k hX η (cgoFrame ξ) hL))

/-- **Exact Fixed-Point Equation Solved by the Closed-Form Arbitrary-Contrast Faddeev CGO
Remainder:** `r - G_{ζ₂}(M_{k²η} r) = G_{ζ₂}(source)` whenever `s > L k² ‖η‖ / (2 π)`. -/
theorem cgoRemainder_solves (ξ : R3) (k : ℝ) {X : Set R3} (hX : MeasurableSet X) (η : LInfR3 X)
    {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hs_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s) :
    cgoRemainder ξ k hX η hs hL -
        faddeevTorusOp ξ k hs hL
          (torusContrastMulCLM k hX η (cgoFrame ξ) hL (cgoRemainder ξ k hX η hs hL)) =
      faddeevTorusOp ξ k hs hL (torusSource k hX η (cgoFrame ξ) hL) := by
  exact neumannInverse_solves (norm_cgoIterOp_lt_one ξ k hX η hs hL hs_big) _

/-- **Quantitative `O(s⁻¹)` Decay of the Arbitrary-Contrast 3D Faddeev CGO Remainder:**
`‖r_{ζ₂}‖₂ ≤ L k² ‖η‖ / (2 π s - L k² ‖η‖)` for all `s > L k² ‖η‖ / (2 π)`. -/
theorem norm_cgoRemainder_le (ξ : R3) (k : ℝ) {X : Set R3} (hX : MeasurableSet X) (η : LInfR3 X)
    {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hs_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s) :
    ‖cgoRemainder ξ k hX η hs hL‖ ≤
      L * k ^ 2 * ‖η‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) := by
  set T := cgoIterOp ξ k hX η hs hL
  set q := L * k ^ 2 * ‖η‖ / (2 * Real.pi * s)
  have hT_le : ‖T‖ ≤ q := norm_cgoIterOp_le ξ k hX η hs hL
  have hq_lt : q < 1 := by
    rw [div_lt_one (by positivity)]
    have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hs_big
    linarith
  have hT_lt : ‖T‖ < 1 := hT_le.trans_lt hq_lt
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
  have hinv_le : (1 - ‖T‖)⁻¹ ≤ (1 - q)⁻¹ := inv_anti₀ h1q (by linarith)
  have hg_le : ‖faddeevTorusOp ξ k hs hL (torusSource k hX η (cgoFrame ξ) hL)‖ ≤ q := by
    calc ‖faddeevTorusOp ξ k hs hL (torusSource k hX η (cgoFrame ξ) hL)‖
        ≤ ‖faddeevTorusOp ξ k hs hL‖ * ‖torusSource k hX η (cgoFrame ξ) hL‖ :=
          (faddeevTorusOp ξ k hs hL).le_opNorm _
      _ ≤ (L / (2 * Real.pi * s)) * (k ^ 2 * ‖η‖) :=
          mul_le_mul (norm_faddeevTorusOp_le ξ k hs hL)
            (norm_torusSource_le k hX η (cgoFrame ξ) hL) (norm_nonneg _) (by positivity)
      _ = q := by dsimp only [q]; ring
  have h2pis : (2 * Real.pi * s) ≠ 0 := by positivity
  have hden_pos : 0 < 2 * Real.pi * s - L * k ^ 2 * ‖η‖ := by
    have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hs_big
    linarith
  calc ‖cgoRemainder ξ k hX η hs hL‖
      ≤ ‖neumannInverse T‖ * ‖faddeevTorusOp ξ k hs hL (torusSource k hX η (cgoFrame ξ) hL)‖ :=
        (neumannInverse T).le_opNorm _
    _ ≤ (1 - ‖T‖)⁻¹ * q :=
        mul_le_mul (norm_neumannInverse_le hT_lt) hg_le (norm_nonneg _) (by positivity)
    _ ≤ (1 - q)⁻¹ * q := mul_le_mul_of_nonneg_right hinv_le (by dsimp only [q]; positivity)
    _ = L * k ^ 2 * ‖η‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) := by
        dsimp only [q]
        field_simp [h2pis, hden_pos.ne']

end BoxEmbeddingAndCGOSolution

/-! ### Section 4: Sylvester–Uhlmann recovery, global uniqueness, & beyond-Born witness -/

section GlobalCGOInversion

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Zero-extension `contrastExt X η = 1_X · η : ℝ³ → ℂ` of a bounded contrast `η ∈ L^∞(X)`. -/
def contrastExt (X : Set R3) (η : LInfR3 X) (x : R3) : ℂ :=
  X.indicator (η : R3 → ℂ) x

theorem integrable_contrastExt {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : LInfR3 X) :
    Integrable (contrastExt X η) (volume : Measure R3) := by
  have hXfin : volume X < ∞ := by
    calc volume X ≤ volume (Metric.closedBall (0 : R3) R) := measure_mono hXsub
      _ = ENNReal.ofReal (4 * Real.pi / 3 * R ^ 3) := volume_closedBall_R3 0 hR.le
      _ < ∞ := ENNReal.ofReal_lt_top
  have hmem : MemLp (η : R3 → ℂ) ∞ ((volume : Measure R3).restrict X) := Lp.memLp η
  have h1 : Integrable (η : R3 → ℂ) ((volume : Measure R3).restrict X) := by
    have : IsFiniteMeasure ((volume : Measure R3).restrict X) := ⟨by simp [hXfin]⟩
    exact (hmem.mono_exponent (by simp : (1 : ℝ≥0∞) ≤ ∞)).integrable le_rfl
  exact (integrable_indicator_iff hX).mpr h1

theorem memLp_two_contrastExt {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : LInfR3 X) :
    MemLp (contrastExt X η) 2 (volume : Measure R3) := by
  have hXfin : volume X < ∞ := by
    calc volume X ≤ volume (Metric.closedBall (0 : R3) R) := measure_mono hXsub
      _ = ENNReal.ofReal (4 * Real.pi / 3 * R ^ 3) := volume_closedBall_R3 0 hR.le
      _ < ∞ := ENNReal.ofReal_lt_top
  have hmem : MemLp (η : R3 → ℂ) ∞ ((volume : Measure R3).restrict X) := Lp.memLp η
  have h2 : MemLp (η : R3 → ℂ) 2 ((volume : Measure R3).restrict X) := by
    have : IsFiniteMeasure ((volume : Measure R3).restrict X) := ⟨by simp [hXfin]⟩
    exact hmem.mono_exponent (by simp : (2 : ℝ≥0∞) ≤ ∞)
  exact (memLp_indicator_iff_restrict hX.nullMeasurableSet).mpr h2

/-- **Exact Nonlinear 3D Faddeev–CGO Scattering Transform:**
$$t_\eta(\xi, k, s) = \int_X e^{-i \zeta_1 \cdot x}\, k^2 \eta(x)\,
  e^{i \zeta_2 \cdot x}\bigl(1 + e^{i \frac{\pi}{L} \langle e_2, x \rangle}
    r_{\zeta_2}(x)\bigr)\,dx$$
evaluated on the `L`-torus chart (`L > 2 R`, totalized to `0` for `s ≤ 0`). -/
def cgoScatteringTransform {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (_hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k : ℝ) (η : LInfR3 X) (ξ : R3)
    (s : ℝ) {L : ℝ} (hRL : 2 * R < L) : ℂ :=
  if hs : 0 < s then
    let hL : 0 < L := by linarith
    let r := cgoRemainder ξ k hX η hs hL
    ((L ^ 3 : ℝ) : ℂ) * ∫ τ,
      Complex.exp (-Complex.I * evalR (cgoVec1 ξ k s) (torusToBox (cgoFrame ξ) L τ)) *
        torusContrastFun k η (cgoFrame ξ) L τ *
        (Complex.exp (Complex.I * evalR (cgoVec2 ξ k s) (torusToBox (cgoFrame ξ) L τ)) *
          (1 + halfPhase (cgoFrame ξ) L (torusToBox (cgoFrame ξ) L τ) * r τ)) ∂torusMeasure3
  else 0

/-- **Quantitative `O(s⁻¹)` Closed-Form Arbitrary-Contrast 3D Fourier Recovery Bound:**
For **ANY** bounded measurable contrast `η ∈ L^∞(X)` (zero Born smallness assumption!), any
wavenumber `k ≠ 0`, any frequency `ξ ∈ ℝ³`, and any `s > L k² ‖η‖ / (2 π)`:
`‖(k²)⁻¹ t_η(ξ, k, s) - 𝓕(1_X η)((2π)⁻¹ • ξ)‖ ≤ L⁴ k² ‖η‖² / (2 π s - L k² ‖η‖)`. -/
theorem norm_cgoScatteringTransform_sub_fourier_le {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {k : ℝ} (hk : k ≠ 0) (η : LInfR3 X)
    (ξ : R3) {s L : ℝ} (hs : 0 < s) (hRL : 2 * R < L)
    (hs_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s) :
    ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransform hX hR hXsub k η ξ s hRL -
        𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
      L ^ 4 * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) := by
  have hL : 0 < L := by linarith
  set b := cgoFrame ξ
  have hXbox : X ⊆ boxSet b L := hXsub.trans (closedBall_subset_boxSet hRL b)
  set r := cgoRemainder ξ k hX η hs hL
  have hT_def : cgoScatteringTransform hX hR hXsub k η ξ s hRL =
      ((L ^ 3 : ℝ) : ℂ) * ∫ τ,
        Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
          torusContrastFun k η b L τ *
          (1 + halfPhase b L (torusToBox b L τ) * r τ) ∂torusMeasure3 := by
    unfold cgoScatteringTransform
    simp only [hs, ↓reduceDIte]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    have hcancel := cgoPlaneWave_cancel ξ k s (torusToBox b L τ)
    calc Complex.exp (-Complex.I * evalR (cgoVec1 ξ k s) (torusToBox b L τ)) *
            torusContrastFun k η b L τ *
            (Complex.exp (Complex.I * evalR (cgoVec2 ξ k s) (torusToBox b L τ)) *
              (1 + halfPhase b L (torusToBox b L τ) * r τ))
        = (Complex.exp (-Complex.I * evalR (cgoVec1 ξ k s) (torusToBox b L τ)) *
            Complex.exp (Complex.I * evalR (cgoVec2 ξ k s) (torusToBox b L τ))) *
            torusContrastFun k η b L τ *
            (1 + halfPhase b L (torusToBox b L τ) * r τ) := by ring
      _ = Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
            torusContrastFun k η b L τ *
            (1 + halfPhase b L (torusToBox b L τ) * r τ) := by rw [hcancel]
  let g1 : UnitAddTorus (Fin 3) → ℂ := fun τ =>
    Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) * torusContrastFun k η b L τ
  let g2 : UnitAddTorus (Fin 3) → ℂ := fun τ =>
    Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) * torusContrastFun k η b L τ *
      (halfPhase b L (torusToBox b L τ) * r τ)
  have hexp_meas : Measurable (fun τ : UnitAddTorus (Fin 3) =>
      Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ))) :=
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp
          ((continuous_const.inner continuous_id).measurable.comp (measurable_torusToBox b L))))
  have hexp_norm : ∀ x : R3, ‖Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))‖ = 1 := fun x => by
    have harg : -Complex.I * (⟪ξ, x⟫ : ℂ) = ((-⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hg1_int : Integrable g1 torusMeasure3 := by
    refine Integrable.of_bound
      (hexp_meas.aestronglyMeasurable.mul
        (aestronglyMeasurable_torusContrastFun k hX η b hL))
      (k ^ 2 * ‖η‖) ?_
    filter_upwards [ae_norm_torusContrastFun_le k hX η b hL] with τ hτ
    dsimp only [g1]
    rw [norm_mul, hexp_norm, one_mul]
    exact hτ
  have hg2_int : Integrable g2 torusMeasure3 := by
    have hr_int : Integrable (fun τ => ‖r τ‖) torusMeasure3 :=
      ((Lp.memLp r).integrable one_le_two).norm
    have hg2_meas : AEStronglyMeasurable g2 torusMeasure3 :=
      (hexp_meas.aestronglyMeasurable.mul
        (aestronglyMeasurable_torusContrastFun k hX η b hL)).mul
        (((measurable_halfPhase b L).comp (measurable_torusToBox b L)).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable r))
    refine (hr_int.const_mul (k ^ 2 * ‖η‖)).mono' hg2_meas ?_
    filter_upwards [ae_norm_torusContrastFun_le k hX η b hL] with τ hτ
    dsimp only [g2]
    rw [norm_mul, norm_mul, norm_mul, hexp_norm, one_mul, norm_halfPhase, one_mul]
    exact mul_le_mul_of_nonneg_right hτ (norm_nonneg _)
  have hlead : ((L ^ 3 : ℝ) : ℂ) * ∫ τ, g1 τ ∂torusMeasure3 =
      ((k ^ 2 : ℝ) : ℂ) * 𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ) := by
    let F : R3 → ℂ := fun x =>
      Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * (((k ^ 2 : ℝ) : ℂ) * contrastExt X η x)
    have hFg1 : ∀ τ, g1 τ = F (torusToBox b L τ) := fun τ => by
      dsimp only [g1, F, torusContrastFun, contrastExt]
    have hF_meas : AEStronglyMeasurable F ((volume : Measure R3).restrict (boxSet b L)) := by
      have h1 : AEStronglyMeasurable (contrastExt X η) (volume : Measure R3) :=
        (integrable_contrastExt hX hR hXsub η).aestronglyMeasurable
      have h2 : Measurable (fun x : R3 => Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))) :=
        Complex.continuous_exp.measurable.comp
          (measurable_const.mul
            (Complex.continuous_ofReal.measurable.comp
              (continuous_const.inner continuous_id).measurable))
      exact (h2.aestronglyMeasurable.mul (aestronglyMeasurable_const.mul h1)).restrict
    simp_rw [hFg1]
    rw [integral_torusToBox b hL hF_meas]
    have hscale : ((L ^ 3 : ℝ) : ℂ) * ((L ^ 3)⁻¹ • ∫ x in boxSet b L, F x) =
        ∫ x in boxSet b L, F x := by
      rw [Complex.real_smul, ← mul_assoc]
      have hL3 : ((L ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos hL 3).ne'
      rw [Complex.ofReal_inv, mul_inv_cancel₀ hL3, one_mul]
    rw [hscale]
    have hbox_univ : ∫ x in boxSet b L, F x = ∫ x, F x := by
      rw [← integral_indicator (measurableSet_boxSet b L)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hbx : x ∈ boxSet b L
      · simp [hbx]
      · have hxX : x ∉ X := fun h => hbx (hXbox h)
        simp [hbx, F, contrastExt, hxX]
    rw [hbox_univ]
    have hpull : (∫ x, F x) = ((k ^ 2 : ℝ) : ℂ) *
        ∫ x, Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * contrastExt X η x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [F]; ring
    rw [hpull]
    congr 1
    rw [Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [smul_eq_mul]
    congr 2
    rw [real_inner_smul_right, real_inner_comm]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [h2pi]
  have hsplit : cgoScatteringTransform hX hR hXsub k η ξ s hRL =
      ((k ^ 2 : ℝ) : ℂ) * 𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ) +
        ((L ^ 3 : ℝ) : ℂ) * ∫ τ, g2 τ ∂torusMeasure3 := by
    rw [hT_def, ← hlead, ← mul_add, ← integral_add hg1_int hg2_int]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    dsimp only [g1, g2]
    ring
  have hk2 : ((k ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hk)
  have hsub_eq :
      ((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransform hX hR hXsub k η ξ s hRL -
        𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ) =
      ((k ^ 2 : ℝ) : ℂ)⁻¹ * (((L ^ 3 : ℝ) : ℂ) * ∫ τ, g2 τ ∂torusMeasure3) := by
    rw [hsplit, mul_add, ← mul_assoc, inv_mul_cancel₀ hk2, one_mul, add_sub_cancel_left]
  rw [hsub_eq, norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k),
    abs_of_pos (pow_pos hL 3)]
  have hL1_le_L2 : ∫ τ, ‖r τ‖ ∂torusMeasure3 ≤ ‖r‖ := by
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (μ := torusMeasure3)
      (f := (r : UnitAddTorus (Fin 3) → ℂ)) one_le_two (Lp.aestronglyMeasurable r)
    have huniv : torusMeasure3 Set.univ = 1 := measure_univ
    rw [huniv, ENNReal.one_rpow, mul_one] at h1
    have he1 : (eLpNorm (r : UnitAddTorus (Fin 3) → ℂ) 1 torusMeasure3).toReal =
        ∫ τ, ‖r τ‖ ∂torusMeasure3 := by
      rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable r),
        ← ofReal_integral_norm_eq_lintegral_eNorm ((Lp.memLp r).integrable one_le_two),
        ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
    rw [← he1, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top r) h1
  have hg2_norm : ‖∫ τ, g2 τ ∂torusMeasure3‖ ≤ (k ^ 2 * ‖η‖) * ‖r‖ := by
    calc ‖∫ τ, g2 τ ∂torusMeasure3‖
        ≤ ∫ τ, ‖g2 τ‖ ∂torusMeasure3 := norm_integral_le_integral_norm _
      _ ≤ ∫ τ, (k ^ 2 * ‖η‖) * ‖r τ‖ ∂torusMeasure3 := by
          refine integral_mono_ae hg2_int.norm
            (((Lp.memLp r).integrable one_le_two).norm.const_mul (k ^ 2 * ‖η‖)) ?_
          filter_upwards [ae_norm_torusContrastFun_le k hX η b hL] with τ hτ
          dsimp only [g2]
          rw [norm_mul, norm_mul, norm_mul, hexp_norm, one_mul, norm_halfPhase, one_mul]
          exact mul_le_mul_of_nonneg_right hτ (norm_nonneg _)
      _ = (k ^ 2 * ‖η‖) * ∫ τ, ‖r τ‖ ∂torusMeasure3 := integral_const_mul _ _
      _ ≤ (k ^ 2 * ‖η‖) * ‖r‖ := mul_le_mul_of_nonneg_left hL1_le_L2 (by positivity)
  have hr_le := norm_cgoRemainder_le ξ k hX η hs hL hs_big
  have hk2_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  calc (k ^ 2)⁻¹ * (L ^ 3 * ‖∫ τ, g2 τ ∂torusMeasure3‖)
      ≤ (k ^ 2)⁻¹ * (L ^ 3 * ((k ^ 2 * ‖η‖) * ‖r‖)) := by gcongr
    _ ≤ (k ^ 2)⁻¹ * (L ^ 3 * ((k ^ 2 * ‖η‖) *
          (L * k ^ 2 * ‖η‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η‖)))) := by gcongr
    _ = L ^ 4 * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) := by
        field_simp [hk2_pos.ne']

/-- **Exact Saito–Novikov–Sylvester–Uhlmann Closed-Form Fourier Recovery Limit:**
For EVERY `η ∈ L^∞(X)` (arbitrarily large contrast, no Born smallness restriction!), EVERY `k ≠ 0`,
and EVERY 3D Fourier frequency `ξ ∈ ℝ³`:
`lim_{s → ∞} (k²)⁻¹ t_η(ξ, k, s) = 𝓕(1_X η)((2π)⁻¹ • ξ)`. -/
theorem tendsto_cgoScatteringTransform_eq_fourier {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {k : ℝ} (hk : k ≠ 0) (η : LInfR3 X)
    (ξ : R3) {L : ℝ} (hRL : 2 * R < L) :
    Tendsto (fun s : ℝ => ((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransform hX hR hXsub k η ξ s hRL)
      atTop (𝓝 (𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ))) := by
  have hL : 0 < L := by linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  set A := L * k ^ 2 * ‖η‖
  set B := L ^ 4 * k ^ 2 * ‖η‖ ^ 2
  set S₀ := max 1 ((A + B / ε + 1) / (2 * Real.pi))
  refine ⟨S₀, fun s hs_ge => ?_⟩
  have hs : 0 < s := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hs_ge)
  have h2pi_s : A + B / ε + 1 ≤ 2 * Real.pi * s := by
    have hge2 : (A + B / ε + 1) / (2 * Real.pi) ≤ s := le_trans (le_max_right _ _) hs_ge
    have h1 := (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hge2
    linarith
  have hs_big : A / (2 * Real.pi) < s := by
    rw [div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)]
    have hB : 0 ≤ B / ε := by positivity
    linarith
  have hden_gt : B / ε < 2 * Real.pi * s - A := by linarith
  have hden_pos : 0 < 2 * Real.pi * s - A := lt_of_le_of_lt (by positivity) hden_gt
  rw [dist_eq_norm]
  calc ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransform hX hR hXsub k η ξ s hRL -
          𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ)‖
      ≤ B / (2 * Real.pi * s - A) :=
        norm_cgoScatteringTransform_sub_fourier_le hX hR hXsub hk η ξ hs hRL hs_big
    _ < ε := by
        rw [div_lt_iff₀ hden_pos]
        have h1 := (div_lt_iff₀ hε).mp hden_gt
        linarith

private theorem fourier_ae_eq_L2_R3 {f : R3 → ℂ} (h₁ : Integrable f volume)
    (h₂ : MemLp f 2 volume) :
    𝓕 f =ᵐ[volume] (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure R3)) := by
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) h₁
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp _).locallyIntegrable (by norm_num))
  intro g hg hgc
  let φ := (hgc.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  have hflip : (innerₗ R3).flip = innerₗ R3 := by
    ext x y; exact real_inner_comm x y
  have hswap : ∫ x, 𝓕 f x * φ x = ∫ x, f x * (𝓕 φ) x := by
    have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (μ := (volume : Measure R3)) (ν := (volume : Measure R3)) (L := innerₗ R3)
      (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) h₁ φ.integrable
    rw [hflip] at h
    simp_rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    simpa only [ContinuousLinearMap.mul_apply', VectorFourier.fourierIntegral,
      innerₗ_apply_apply] using h
  have hd := congrArg (fun d : TemperedDistribution R3 ℂ => d φ)
    (Lp.fourier_toTemperedDistribution_eq (h₂.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply, smul_eq_mul]
    at hd
  calc (∫ x, g x • 𝓕 f x)
      = ∫ x, 𝓕 f x * φ x := by
        congr with x; rw [Complex.real_smul, mul_comm]; rfl
    _ = ∫ x, f x * 𝓕 φ x := hswap
    _ = ∫ x, 𝓕 φ x * h₂.toLp f x := by
        apply integral_congr_ae
        filter_upwards [h₂.coeFn_toLp] with x hx
        rw [hx, mul_comm]
    _ = ∫ x, g x • (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure R3)) x := by
        rw [hd]; simp only [Complex.real_smul]; rfl

/-- **Global Arbitrary-Contrast 3D Sylvester–Uhlmann Inverse Scattering Uniqueness:**
For **ANY** bounded measurable scatterer `X ⊆ closedBall 0 R`, **ANY** nonzero wavenumber `k ≠ 0`,
and **ANY** two bounded contrasts `η₁, η₂ ∈ L^∞(X)` (**zero Born smallness restriction** on
`‖η₁‖`, `‖η₂‖`, `k`, or `R`!): if their high-`s` 3D Faddeev–CGO scattering transforms eventually
agree at every frequency `ξ ∈ ℝ³`, then `η₁ = η₂` in `L^∞(X)`. -/
theorem sylvester_uhlmann_global_uniqueness_3D {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {k : ℝ} (hk : k ≠ 0) {L : ℝ}
    (hRL : 2 * R < L) {η₁ η₂ : LInfR3 X}
    (hdata : ∀ ξ : R3, ∀ᶠ s in atTop,
      cgoScatteringTransform hX hR hXsub k η₁ ξ s hRL =
        cgoScatteringTransform hX hR hXsub k η₂ ξ s hRL) :
    η₁ = η₂ := by
  have hF_eq : ∀ ζ : R3, 𝓕 (contrastExt X η₁) ζ = 𝓕 (contrastExt X η₂) ζ := by
    intro ζ
    let ξ : R3 := (2 * Real.pi) • ζ
    have hζ : (2 * Real.pi)⁻¹ • ξ = ζ := by
      dsimp only [ξ]
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    have ht1 := tendsto_cgoScatteringTransform_eq_fourier hX hR hXsub hk η₁ ξ hRL
    have ht2 := tendsto_cgoScatteringTransform_eq_fourier hX hR hXsub hk η₂ ξ hRL
    have hev : (fun s : ℝ => ((k ^ 2 : ℝ) : ℂ)⁻¹ *
        cgoScatteringTransform hX hR hXsub k η₁ ξ s hRL) =ᶠ[atTop]
      fun s : ℝ => ((k ^ 2 : ℝ) : ℂ)⁻¹ *
        cgoScatteringTransform hX hR hXsub k η₂ ξ s hRL := by
      filter_upwards [hdata ξ] with s hs
      rw [hs]
    have heq := tendsto_nhds_unique (ht1.congr' hev) ht2
    simpa only [hζ] using heq
  have h1_int := integrable_contrastExt hX hR hXsub η₁
  have h2_int := integrable_contrastExt hX hR hXsub η₂
  have h1_L2 := memLp_two_contrastExt hX hR hXsub η₁
  have h2_L2 := memLp_two_contrastExt hX hR hXsub η₂
  have hLp_fourier_eq :
      (𝓕 (h1_L2.toLp (contrastExt X η₁)) : Lp ℂ 2 (volume : Measure R3)) =
        𝓕 (h2_L2.toLp (contrastExt X η₂)) := by
    apply Lp.ext
    filter_upwards [fourier_ae_eq_L2_R3 h1_int h1_L2, fourier_ae_eq_L2_R3 h2_int h2_L2] with ζ h1 h2
    rw [← h1, ← h2, hF_eq ζ]
  have hLp_eq : h1_L2.toLp (contrastExt X η₁) = h2_L2.toLp (contrastExt X η₂) :=
    (Lp.fourierTransformₗᵢ R3 ℂ).injective hLp_fourier_eq
  have hae_vol : contrastExt X η₁ =ᵐ[volume] contrastExt X η₂ := by
    filter_upwards [h1_L2.coeFn_toLp, h2_L2.coeFn_toLp,
      (Lp.ext_iff.mp hLp_eq)] with x hx1 hx2 hxeq
    rw [← hx1, ← hx2, hxeq]
  apply Lp.ext
  have hae_res : contrastExt X η₁ =ᵐ[(volume : Measure R3).restrict X] contrastExt X η₂ :=
    ae_restrict_of_ae hae_vol
  filter_upwards [hae_res, ae_restrict_mem hX] with x hx hxX
  simpa only [contrastExt, Set.indicator_of_mem hxX] using hx

/-- **Constructive Non-Vacuous Beyond-Born-Radius 3D CGO Recovery Witness:**
For **EVERY** nonzero wavenumber `k ≠ 0` and **EVERY** arbitrarily large Born-violation threshold
`B > 0` (no matter how far outside the Lippmann–Schwinger Born convergence radius!), there exists
an explicit positive-volume 3D scatterer `X = closedBall 0 1` and an explicit nonzero contrast
`η₀ ∈ L^∞(X)` with `L²` realization `η₀_L2 ∈ SupportedL2 X hX` such that:
1. `B < k² √(1 / (2 π)) ‖η₀_L2‖` (strictly exceeding any prescribed Born threshold `B`),
2. For every frequency `ξ ∈ ℝ³`, the closed-form Faddeev–Hähner CGO transform recovers
   `𝓕 (contrastExt X η₀) ((2 π)⁻¹ • ξ)` at exact `O(s⁻¹)` rate, and
3. Every `η₁ ∈ L^∞(X)` with matching high-`s` CGO transform equals `η₀`. -/
theorem exists_beyond_born_radius_cgo_recovery_witness {k : ℝ} (hk : k ≠ 0) {B : ℝ} (hB : 0 < B) :
    let X : Set R3 := Metric.closedBall (0 : R3) 1
    let hX : MeasurableSet X := isClosed_closedBall.measurableSet
    ∃ (η₀ : LInfR3 X) (η₀_L2 : SupportedL2 X hX),
      (∀ᵐ x ∂((volume : Measure R3).restrict X), (η₀ : R3 → ℂ) x = (η₀_L2 : L2R 3) x) ∧
      B < k ^ 2 * Real.sqrt (1 / (2 * Real.pi)) * ‖η₀_L2‖ ∧
      (∀ ξ : R3, Tendsto (fun s : ℝ =>
          ((k ^ 2 : ℝ) : ℂ)⁻¹ *
            cgoScatteringTransform hX zero_lt_one Subset.rfl k η₀ ξ s
              (by norm_num : 2 * (1 : ℝ) < 3))
        atTop (𝓝 (𝓕 (contrastExt X η₀) ((2 * Real.pi)⁻¹ • ξ)))) ∧
      (∀ η₁ : LInfR3 X,
        (∀ ξ : R3, ∀ᶠ s in atTop,
          cgoScatteringTransform hX zero_lt_one Subset.rfl k η₁ ξ s
              (by norm_num : 2 * (1 : ℝ) < 3) =
            cgoScatteringTransform hX zero_lt_one Subset.rfl k η₀ ξ s
              (by norm_num : 2 * (1 : ℝ) < 3)) →
        η₁ = η₀) := by
  dsimp only
  set X : Set R3 := Metric.closedBall (0 : R3) 1
  have hX : MeasurableSet X := isClosed_closedBall.measurableSet
  have hvol_eq : volume X = ENNReal.ofReal (4 * Real.pi / 3) := by
    have h := volume_closedBall_R3 (0 : R3) zero_le_one
    rw [one_pow, mul_one] at h
    exact h
  have hvol_pos : 0 < (volume X).toReal := by
    rw [hvol_eq, ENNReal.toReal_ofReal (by positivity)]
    positivity
  have hXfin : volume X ≠ ∞ := by
    rw [hvol_eq]
    exact ENNReal.ofReal_ne_top
  let indL2 : SupportedL2 X hX := supportedIndicator X hX hXfin
  have hind_norm : ‖indL2‖ = Real.sqrt (volume X).toReal := norm_supportedIndicator X hX hXfin
  have hfactor_pos : 0 < k ^ 2 * Real.sqrt (1 / (2 * Real.pi)) * ‖indL2‖ := by
    rw [hind_norm]
    have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
    positivity
  let c : ℝ := (B + 1) / (k ^ 2 * Real.sqrt (1 / (2 * Real.pi)) * ‖indL2‖)
  have hc_pos : 0 < c := by positivity
  let η₀_L2 : SupportedL2 X hX := (c : ℂ) • indL2
  have hfin : IsFiniteMeasure ((volume : Measure R3).restrict X) := ⟨by simp [hXfin.lt_top]⟩
  have hη₀_memInf : MemLp (fun _ : R3 => (c : ℂ)) ∞ ((volume : Measure R3).restrict X) :=
    memLp_const (c : ℂ)
  let η₀ : LInfR3 X := hη₀_memInf.toLp (fun _ : R3 => (c : ℂ))
  refine ⟨η₀, η₀_L2, ?_, ?_, ?_, ?_⟩
  · have hcoe_inf : (η₀ : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X] fun _ => (c : ℂ) :=
      hη₀_memInf.coeFn_toLp
    have hcoe_ind : (indL2 : L2R 3) =ᵐ[volume] X.indicator (fun _ : R3 => (1 : ℂ)) :=
      (memLp_indicator_const 2 hX.nullMeasurableSet (1 : ℂ) (Or.inr hXfin)).coeFn_toLp
    have hcoe_smul : ((η₀_L2 : L2R 3) : R3 → ℂ) =ᵐ[volume]
        fun x => (c : ℂ) * (indL2 : L2R 3) x := by
      filter_upwards [Lp.coeFn_smul (c : ℂ) (indL2 : L2R 3)] with x hx
      change (((c : ℂ) • (indL2 : L2R 3) : L2R 3) : R3 → ℂ) x = (c : ℂ) * (indL2 : L2R 3) x
      simpa only [Pi.smul_apply, smul_eq_mul] using hx
    filter_upwards [hcoe_inf, ae_restrict_of_ae hcoe_smul, ae_restrict_of_ae hcoe_ind,
      ae_restrict_mem hX] with x hx1 hx2 hx3 hxX
    rw [hx1, hx2, hx3, Set.indicator_of_mem hxX, mul_one]
  · have hnorm_L2 : ‖η₀_L2‖ = c * ‖indL2‖ := by
      change ‖(c : ℂ) • indL2‖ = c * ‖indL2‖
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos]
    rw [hnorm_L2]
    have hind_ne : ‖indL2‖ ≠ 0 := by rw [hind_norm]; positivity
    have hprod : k ^ 2 * Real.sqrt (1 / (2 * Real.pi)) * (c * ‖indL2‖) = B + 1 := by
      dsimp only [c]
      field_simp [hfactor_pos.ne', hind_ne]
    linarith
  · intro ξ
    exact tendsto_cgoScatteringTransform_eq_fourier hX zero_lt_one Subset.rfl hk η₀ ξ
      (by norm_num : 2 * (1 : ℝ) < 3)
  · intro η₁ hdata
    exact sylvester_uhlmann_global_uniqueness_3D hX zero_lt_one Subset.rfl hk
      (by norm_num : 2 * (1 : ℝ) < 3) hdata

end GlobalCGOInversion

end MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
