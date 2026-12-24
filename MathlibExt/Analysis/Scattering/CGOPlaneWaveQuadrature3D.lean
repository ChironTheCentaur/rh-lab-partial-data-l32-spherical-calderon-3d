/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
public import MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature

/-!
# Explicit plane-wave weights for complex geometrical optics waves (3D)

Let `k > 0` and `ζ ∈ ℂ³` with `ζ · ζ = k²` and `Im ζ ≠ 0`. Then `Re ζ ⊥ Im ζ` and
`‖Re ζ‖² - ‖Im ζ‖² = k²`. With `u = Re ζ/‖Re ζ‖`, `v = Im ζ/‖Im ζ‖` and
`e^τ = (‖Re ζ‖ + ‖Im ζ‖)/k` the CGO wave is a planar wave at the complex angle `iτ`:
`ζ · x = k r cos (ψ - iτ)`, where `(r, ψ)` are polar coordinates of `(⟨u,x⟩, ⟨v,x⟩)`.
The planar quadrature `PlanarJacobiAngerQuadrature` then gives **explicit** real unit directions
and weights:

`θ_j = cos φ_j u + sin φ_j v`, `φ_j = 2πj/M`,
`g_j = M⁻¹ ∑_{|m| ≤ N} exp (i m φ_j) exp (m τ)`,

with, for every `x` in the closed ball of radius `R` and every `M ≥ 2N + 1`,

`|e^{iζ·x} - ∑_{j < M} g_j e^{ik⟨x, θ_j⟩}| ≤ 4ρ exp ((kR)²/4) exp ρ · ρ^N / N!`,
`ρ = R (‖Re ζ‖ + ‖Im ζ‖) / 2`,

which tends to `0` as `N → ∞`.

## Main results

1. `cgoTau`, `quadDir`: the angle parameter `τ` and the explicit directions `θ_j`.
2. `inner_re_im_eq_zero`, `norm_re_sq_sub_norm_im_sq`, `exp_cgoTau`: the geometry of `ζ`.
3. `norm_quadDir`: every `θ_j` is a unit vector.
4. `I_mul_evalR_eq`, `I_mul_inner_quadDir_eq`: `iζ·x = i k r cos (ψ - iτ)` and
   `i k ⟨x, θ_j⟩ = i k r cos (ψ - φ_j)`.
5. `norm_cgoPlaneWave_sub_quad_le`: the uniform error bound above on `closedBall 0 R`.
6. `cgoQuadError_eq`, `tendsto_cgoQuadError`: the bound in closed form and its limit `0`.

## Scope

Only the incident CGO field is treated here. The data form (the complex-direction amplitude as
an explicit double sum of plane-wave far fields) is the next rung.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex Finset Filter Topology Metric
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D

namespace MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D

/-- Unit vector along `Re ζ`. -/
def cgoU (ζ : ComplexVec3) : R3 := ‖ζ.re‖⁻¹ • ζ.re

/-- Unit vector along `Im ζ`. -/
def cgoV (ζ : ComplexVec3) : R3 := ‖ζ.im‖⁻¹ • ζ.im

/-- The complex angle parameter `τ = log ((‖Re ζ‖ + ‖Im ζ‖)/k)`. -/
def cgoTau (ζ : ComplexVec3) (k : ℝ) : ℝ := Real.log ((‖ζ.re‖ + ‖ζ.im‖) / k)

/-- The explicit direction `θ_j = cos φ_j u + sin φ_j v`. -/
def quadDir (ζ : ComplexVec3) (M j : ℕ) : R3 :=
  Real.cos (nodeAngle M j) • cgoU ζ + Real.sin (nodeAngle M j) • cgoV ζ

/-- The explicit error bound `quadError (kR) τ N` for CGO waves on `closedBall 0 R`. -/
def cgoQuadError (ζ : ComplexVec3) (k R : ℝ) (N : ℕ) : ℝ :=
  quadError ((k * R : ℝ) : ℂ) (cgoTau ζ k) N

section Geometry

variable {k : ℝ} {ζ : ComplexVec3}

theorem inner_re_im_eq_zero (hζ : cdot ζ ζ = (k : ℂ) ^ 2) : ⟪ζ.re, ζ.im⟫ = 0 := by
  have h := congrArg Complex.im hζ
  rw [cdot_self] at h
  have hk : ((k : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow]; exact Complex.ofReal_im _
  rw [hk] at h
  have h1 : ((‖ζ.re‖ : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow]; exact Complex.ofReal_im _
  have h2 : ((‖ζ.im‖ : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow]; exact Complex.ofReal_im _
  simp [h1, h2] at h
  linarith

theorem norm_re_sq_sub_norm_im_sq (hζ : cdot ζ ζ = (k : ℂ) ^ 2) :
    ‖ζ.re‖ ^ 2 - ‖ζ.im‖ ^ 2 = k ^ 2 := by
  have h := congrArg Complex.re hζ
  rw [cdot_self] at h
  have hk : ((k : ℂ) ^ 2).re = k ^ 2 := by rw [← Complex.ofReal_pow]; exact Complex.ofReal_re _
  rw [hk] at h
  have h1 : ((‖ζ.re‖ : ℂ) ^ 2).re = ‖ζ.re‖ ^ 2 := by
    rw [← Complex.ofReal_pow]; exact Complex.ofReal_re _
  have h2 : ((‖ζ.im‖ : ℂ) ^ 2).re = ‖ζ.im‖ ^ 2 := by
    rw [← Complex.ofReal_pow]; exact Complex.ofReal_re _
  simp [h1, h2] at h
  linarith

theorem norm_re_pos (hk : 0 < k) (hζ : cdot ζ ζ = (k : ℂ) ^ 2) : 0 < ‖ζ.re‖ := by
  have h := norm_re_sq_sub_norm_im_sq hζ
  have : 0 < ‖ζ.re‖ ^ 2 := by nlinarith [sq_nonneg ‖ζ.im‖]
  by_contra hneg
  have h0 : ‖ζ.re‖ = 0 := le_antisymm (not_lt.mp hneg) (norm_nonneg _)
  rw [h0] at this
  simp at this

theorem k_le_norm_re (hk : 0 < k) (hζ : cdot ζ ζ = (k : ℂ) ^ 2) : k ≤ ‖ζ.re‖ := by
  have h := norm_re_sq_sub_norm_im_sq hζ
  nlinarith [sq_nonneg ‖ζ.im‖, norm_nonneg ζ.re]

theorem exp_cgoTau (hk : 0 < k) (hζ : cdot ζ ζ = (k : ℂ) ^ 2) :
    Real.exp (cgoTau ζ k) = (‖ζ.re‖ + ‖ζ.im‖) / k := by
  have := norm_re_pos hk hζ
  exact Real.exp_log (by positivity)

theorem exp_neg_cgoTau (hk : 0 < k) (hζ : cdot ζ ζ = (k : ℂ) ^ 2) :
    Real.exp (-cgoTau ζ k) = (‖ζ.re‖ - ‖ζ.im‖) / k := by
  have hA := norm_re_pos hk hζ
  have h := norm_re_sq_sub_norm_im_sq hζ
  rw [Real.exp_neg, exp_cgoTau hk hζ]
  have hsum : 0 < ‖ζ.re‖ + ‖ζ.im‖ := by positivity
  field_simp
  nlinarith

theorem cgoTau_nonneg (hk : 0 < k) (hζ : cdot ζ ζ = (k : ℂ) ^ 2) : 0 ≤ cgoTau ζ k := by
  refine Real.log_nonneg ?_
  rw [le_div_iff₀ hk, one_mul]
  linarith [k_le_norm_re hk hζ, norm_nonneg ζ.im]

theorem cosh_cgoTau (hk : 0 < k) (hζ : cdot ζ ζ = (k : ℂ) ^ 2) :
    Real.cosh (cgoTau ζ k) = ‖ζ.re‖ / k := by
  rw [Real.cosh_eq, exp_cgoTau hk hζ, exp_neg_cgoTau hk hζ]
  field_simp
  ring

theorem sinh_cgoTau (hk : 0 < k) (hζ : cdot ζ ζ = (k : ℂ) ^ 2) :
    Real.sinh (cgoTau ζ k) = ‖ζ.im‖ / k := by
  rw [Real.sinh_eq, exp_cgoTau hk hζ, exp_neg_cgoTau hk hζ]
  field_simp
  ring

theorem norm_cgoU (hk : 0 < k) (hζ : cdot ζ ζ = (k : ℂ) ^ 2) : ‖cgoU ζ‖ = 1 := by
  have := norm_re_pos hk hζ
  rw [cgoU, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this.ne']

theorem norm_cgoV (him : ζ.im ≠ 0) : ‖cgoV ζ‖ = 1 := by
  have := norm_pos_iff.mpr him
  rw [cgoV, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this.ne']

theorem inner_cgoU_cgoV (hζ : cdot ζ ζ = (k : ℂ) ^ 2) : ⟪cgoU ζ, cgoV ζ⟫ = 0 := by
  rw [cgoU, cgoV, real_inner_smul_left, real_inner_smul_right, inner_re_im_eq_zero hζ]
  ring

/-- **The directions are unit vectors.** -/
theorem norm_quadDir (hk : 0 < k) (hζ : cdot ζ ζ = (k : ℂ) ^ 2) (him : ζ.im ≠ 0) (M j : ℕ) :
    ‖quadDir ζ M j‖ = 1 := by
  have hsq : ‖quadDir ζ M j‖ ^ 2 = 1 := by
    rw [quadDir, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      real_inner_smul_right, inner_cgoU_cgoV hζ, norm_cgoU hk hζ, norm_cgoV him,
      Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [mul_one, mul_zero, add_zero, sq_abs]
    exact Real.cos_sq_add_sin_sq _
  have h0 := norm_nonneg (quadDir ζ M j)
  nlinarith [sq_nonneg (‖quadDir ζ M j‖ - 1)]

/-- Bessel's inequality for the orthonormal pair `u, v`. -/
theorem inner_sq_add_inner_sq_le (hk : 0 < k) (hζ : cdot ζ ζ = (k : ℂ) ^ 2) (him : ζ.im ≠ 0)
    (x : R3) : ⟪cgoU ζ, x⟫ ^ 2 + ⟪cgoV ζ, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
  have ho : Orthonormal ℝ ![cgoU ζ, cgoV ζ] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [norm_cgoU hk hζ, norm_cgoV him, inner_cgoU_cgoV hζ,
        real_inner_comm (cgoU ζ) (cgoV ζ)]
  have h := ho.sum_inner_products_le (s := Finset.univ) x
  simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h

end Geometry

section Identities

variable {k : ℝ} {ζ : ComplexVec3}

/-- Polar data of `x` in the `(u, v)`-plane, as the complex number `⟨u,x⟩ + i ⟨v,x⟩`. -/
def planeCoord (ζ : ComplexVec3) (x : R3) : ℂ := (⟪cgoU ζ, x⟫ : ℂ) + (⟪cgoV ζ, x⟫ : ℂ) * I

theorem planeCoord_re (ζ : ComplexVec3) (x : R3) : (planeCoord ζ x).re = ⟪cgoU ζ, x⟫ := by
  simp [planeCoord]

theorem planeCoord_im (ζ : ComplexVec3) (x : R3) : (planeCoord ζ x).im = ⟪cgoV ζ, x⟫ := by
  simp [planeCoord]

theorem norm_planeCoord_le (hk : 0 < k) (hζ : cdot ζ ζ = (k : ℂ) ^ 2) (him : ζ.im ≠ 0)
    (x : R3) : ‖planeCoord ζ x‖ ≤ ‖x‖ := by
  have h := inner_sq_add_inner_sq_le hk hζ him x
  have hsq : ‖planeCoord ζ x‖ ^ 2 = ⟪cgoU ζ, x⟫ ^ 2 + ⟪cgoV ζ, x⟫ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, planeCoord_re, planeCoord_im]
    ring
  nlinarith [norm_nonneg (planeCoord ζ x), norm_nonneg x]

theorem re_eq_smul (hk : 0 < k) (hζ : cdot ζ ζ = (k : ℂ) ^ 2) : ζ.re = ‖ζ.re‖ • cgoU ζ := by
  have := norm_re_pos hk hζ
  rw [cgoU, smul_smul, mul_inv_cancel₀ this.ne', one_smul]

theorem im_eq_smul (him : ζ.im ≠ 0) : ζ.im = ‖ζ.im‖ • cgoV ζ := by
  have := norm_pos_iff.mpr him
  rw [cgoV, smul_smul, mul_inv_cancel₀ this.ne', one_smul]

/-- **The CGO phase is a planar phase at the complex angle `iτ`:**
`i ζ · x = i (k r) cos (ψ - iτ)` with `r = ‖p‖`, `ψ = arg p`, `p = ⟨u,x⟩ + i⟨v,x⟩`. -/
theorem I_mul_evalR_eq (hk : 0 < k) (hζ : cdot ζ ζ = (k : ℂ) ^ 2) (him : ζ.im ≠ 0) (x : R3) :
    I * evalR ζ x = I * ((k * ‖planeCoord ζ x‖ : ℝ) : ℂ) *
      Complex.cos ((arg (planeCoord ζ x) : ℂ) - (cgoTau ζ k : ℂ) * I) := by
  set p := planeCoord ζ x with hp
  have ha : ‖p‖ * Real.cos (arg p) = ⟪cgoU ζ, x⟫ := by rw [Complex.norm_mul_cos_arg, planeCoord_re]
  have hb : ‖p‖ * Real.sin (arg p) = ⟪cgoV ζ, x⟫ := by rw [Complex.norm_mul_sin_arg, planeCoord_im]
  have hre : ⟪ζ.re, x⟫ = ‖ζ.re‖ * ⟪cgoU ζ, x⟫ := by
    conv_lhs => rw [re_eq_smul hk hζ]
    rw [real_inner_smul_left]
  have him' : ⟪ζ.im, x⟫ = ‖ζ.im‖ * ⟪cgoV ζ, x⟫ := by
    conv_lhs => rw [im_eq_smul him]
    rw [real_inner_smul_left]
  have hc := cosh_cgoTau hk hζ
  have hs := sinh_cgoTau hk hζ
  have hcos : Complex.cos ((arg p : ℂ) - (cgoTau ζ k : ℂ) * I) =
      (Real.cos (arg p) * Real.cosh (cgoTau ζ k) : ℝ) +
        (Real.sin (arg p) * Real.sinh (cgoTau ζ k) : ℝ) * I := by
    rw [Complex.cos_sub, Complex.cos_mul_I, Complex.sin_mul_I]
    push_cast
    ring
  rw [hcos, evalR, hre, him', ← ha, ← hb, hc, hs]
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  push_cast
  field_simp

/-- The real plane waves: `i k ⟨x, θ_j⟩ = i (k r) cos (ψ - φ_j)`. -/
theorem I_mul_inner_quadDir_eq (ζ : ComplexVec3) (k : ℝ) (M j : ℕ) (x : R3) :
    I * (k : ℂ) * (⟪x, quadDir ζ M j⟫ : ℂ) = I * ((k * ‖planeCoord ζ x‖ : ℝ) : ℂ) *
      Complex.cos ((arg (planeCoord ζ x) : ℂ) - (nodeAngle M j : ℂ)) := by
  set p := planeCoord ζ x with hp
  have ha : ‖p‖ * Real.cos (arg p) = ⟪cgoU ζ, x⟫ := by rw [Complex.norm_mul_cos_arg, planeCoord_re]
  have hb : ‖p‖ * Real.sin (arg p) = ⟪cgoV ζ, x⟫ := by rw [Complex.norm_mul_sin_arg, planeCoord_im]
  have hinner : ⟪x, quadDir ζ M j⟫ =
      Real.cos (nodeAngle M j) * ⟪cgoU ζ, x⟫ + Real.sin (nodeAngle M j) * ⟪cgoV ζ, x⟫ := by
    rw [quadDir, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm x (cgoU ζ), real_inner_comm x (cgoV ζ)]
  rw [hinner, ← ha, ← hb, ← Complex.ofReal_sub, ← Complex.ofReal_cos, Real.cos_sub]
  push_cast
  ring

end Identities

/-- **Explicit plane-wave approximation of a CGO wave on a ball.** For `k > 0`, `ζ · ζ = k²`,
`Im ζ ≠ 0`, `M ≥ 2N + 1` and `‖x‖ ≤ R`,
`|e^{iζ·x} - ∑_{j < M} g_j e^{ik⟨x, θ_j⟩}| ≤ cgoQuadError ζ k R N` with the explicit weights
`g_j = quadWeight M N τ j` and unit directions `θ_j = quadDir ζ M j`. -/
theorem norm_cgoPlaneWave_sub_quad_le {k : ℝ} (hk : 0 < k) {ζ : ComplexVec3}
    (hζ : cdot ζ ζ = (k : ℂ) ^ 2) (him : ζ.im ≠ 0) {N M : ℕ} (hM : 2 * N + 1 ≤ M) {R : ℝ}
    {x : R3} (hx : ‖x‖ ≤ R) :
    ‖cgoPlaneWave ζ x - ∑ j ∈ range M,
        quadWeight M N (cgoTau ζ k) j * planeWaveFun k (quadDir ζ M j) x‖ ≤
      cgoQuadError ζ k R N := by
  set z : ℂ := ((k * ‖planeCoord ζ x‖ : ℝ) : ℂ) with hz
  have h := norm_planarWave_sub_quad_le z (arg (planeCoord ζ x)) (cgoTau_nonneg hk hζ) hM
  have e1 : cgoPlaneWave ζ x =
      cexp (I * z * Complex.cos ((arg (planeCoord ζ x) : ℂ) - (cgoTau ζ k : ℂ) * I)) := by
    rw [cgoPlaneWave, I_mul_evalR_eq hk hζ him x]
  have e2 : ∀ j, planeWaveFun k (quadDir ζ M j) x =
      cexp (I * z * Complex.cos ((arg (planeCoord ζ x) : ℂ) - (nodeAngle M j : ℂ))) := by
    intro j
    rw [planeWaveFun, I_mul_inner_quadDir_eq ζ k M j x]
  rw [e1, Finset.sum_congr rfl fun j _ => by rw [e2 j]]
  refine h.trans (quadError_mono ?_ _ _)
  have hR : 0 ≤ R := (norm_nonneg x).trans hx
  rw [hz, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left ((norm_planeCoord_le hk hζ him x).trans hx) hk.le

/-- The bound in closed form: with `ρ = R (‖Re ζ‖ + ‖Im ζ‖)/2`,
`cgoQuadError ζ k R N = 4 ρ exp ((kR)²/4) exp ρ · ρ^N / N!`. -/
theorem cgoQuadError_eq {k : ℝ} (hk : 0 < k) {ζ : ComplexVec3} (hζ : cdot ζ ζ = (k : ℂ) ^ 2)
    {R : ℝ} (hR : 0 ≤ R) (N : ℕ) :
    cgoQuadError ζ k R N =
      4 * (R * (‖ζ.re‖ + ‖ζ.im‖) / 2) * Real.exp ((k * R) ^ 2 / 4) *
        Real.exp (R * (‖ζ.re‖ + ‖ζ.im‖) / 2) *
          ((R * (‖ζ.re‖ + ‖ζ.im‖) / 2) ^ N / N.factorial) := by
  have hρ : ‖((k * R : ℝ) : ℂ)‖ * Real.exp (cgoTau ζ k) / 2 = R * (‖ζ.re‖ + ‖ζ.im‖) / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), exp_cgoTau hk hζ]
    field_simp
  have hn : ‖((k * R : ℝ) : ℂ)‖ = k * R := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [cgoQuadError, quadError, hρ, hn]

/-- The bound tends to `0` as the cutoff `N → ∞`. -/
theorem tendsto_cgoQuadError (ζ : ComplexVec3) (k R : ℝ) :
    Tendsto (cgoQuadError ζ k R) atTop (𝓝 0) :=
  tendsto_quadError _ _

end MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D
