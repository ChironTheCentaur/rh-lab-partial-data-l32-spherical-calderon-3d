/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuCombesThomas
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuResolvent
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuSpectrumLyapunov
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuWronskian
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Poisson

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kotani Theory and Holomorphic Extension of the Weyl–Titchmarsh `m`-Function

This module implements Sections 2 of Avila–Jitomirskaya (*Annals of Math.* 170 (2009), 303–342)
via a completely elementary, spectral-measure-free route:

1. **Resolvent, Green's function, and Weyl–Titchmarsh `m_±(z, x)`:**
   For `z ∈ ℍ` (`0 < z.im`) and `x ∈ ℝ`, we define
   `u(z, x) := R_{H_x}(z) δ_0`, `G_{0,0}(z, x) := -u(z, x)(0)`,
   `m_+(z, x) := -u(z, x)(1) / u(z, x)(0)`, and `m_-(z, x) := -u(z, x)(-1) / u(z, x)(0)`.
   Spatial reflection gives `m_-(z, x) = m_+(z, -x)`. Finite-sum telescoping gives
   `Im G_{0,0}(z, x) = z.im * ‖u(z, x)‖² > 0` and `Im m_±(z, x) > 0`, and Wronskian constancy
   on `n ≥ 1` gives the exact Riccati equations
   `m_+(z, x + α) + m_+(z, x)⁻¹ = V(x + α) - z` and
   `G_{0,0}(z, x + α)⁻¹ = m_+(z, x)⁻¹ - m_-(z, x + α)`.
2. **Complex Lyapunov formula, Kotani miracle formula, and Floquet derivative:**
   Explicit diagonalization of the complex cocycle `A_z^{(N)}` on `ℍ` yields
   `L_ℂ(z) = -∫₀¹ log |m_+(z, x)| dx = (1 / 2) ∫₀¹ log(1 + z.im / Im m_±(z, x)) dx`.
   Defining `w(z) := -∫₀¹ log(m_+(z, x)) dx`, an exact coboundary identity gives
   `w'(z) = -∫₀¹ G_{0,0}(z, x) dx`, so `∂L_ℂ/∂y = ∫₀¹ Im G_{0,0}(E + i y, x) dx`.
   Upper semicontinuity of `L_ℂ ≥ 0` implies `L_ℂ(z) → 0` as `z → E ∈ J` whenever `L(E) = 0` on
   an open interval `J`.
3. **Schwarz reflection, quantitative reflectionlessness, and Avila–Jitomirskaya Theorem 2.2:**
   When `L(E) = 0` on an open interval `J`, odd Schwarz reflection via `herglotzRieszKernel`
   extends `w` holomorphically across `J`, whence `L_ℂ(E + iy)/y - ∂L_ℂ/∂y(E + iy) = O(y)`
   uniformly on compact subintervals `[a', b'] ⊂ J`. An exact pointwise algebraic inequality for
   the Cayley transform `g` yields `∫₀¹ |g(E + iy, x) - g(E - iy, x)| dx = O(√y) → 0` uniformly
   on `[a', b']`. Applying the Cauchy rectangle integral formula and `x`-continuity extends
   `m_+(z, x)` holomorphically across `J` for **every** `x ∈ ℝ` simultaneously, with
   `Im m_+(E, x) > 0` everywhere on `J × ℝ` and strictly decreasing mean phase
   `θ'(E) = -∫₀¹ |m_+(E, x)|² / (2 Im m_+(E, x)) dx < 0`.
-/

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieuKotaniM

open Complex Filter MeasureTheory Matrix Topology
open scoped _root_.lp _root_.InnerProduct _root_.InnerProductSpace ENNReal Matrix.Norms.Frobenius
open MathlibExt.Analysis.InnerProductSpace.BilateralShiftOperator
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuSpectrumLyapunov

/-! ## Section 1: Spatial Reflection, Resolvent `u(z, x)`, `G_{0,0}`, and `m_±(z, x)` -/

section ResolventWeylM

/-- Spatial reflection `n ↦ u(-n)` on `ℓ²(ℤ, ℂ)`. -/
def reflectFun (u : ℤ → ℂ) (n : ℤ) : ℂ := u (-n)

theorem memℓp_reflectFun (u : EllTwo) : Memℓp (reflectFun (u : ℤ → ℂ)) 2 := by
  apply memℓp_gen
  have h := (lp.memℓp u).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have heq : (fun n : ℤ => ‖reflectFun (u : ℤ → ℂ) n‖ ^ (2 : ℝ≥0∞).toReal) =
      (fun n : ℤ => ‖(u : ℤ → ℂ) n‖ ^ (2 : ℝ≥0∞).toReal) ∘ ⇑(Equiv.neg ℤ) := by
    funext n; rfl
  rw [heq]
  exact (Equiv.summable_iff (Equiv.neg ℤ)).mpr h

theorem norm_reflectFun (u : EllTwo) :
    ‖(⟨reflectFun (u : ℤ → ℂ), memℓp_reflectFun u⟩ : EllTwo)‖ = ‖u‖ := by
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  let v : EllTwo := ⟨reflectFun (u : ℤ → ℂ), memℓp_reflectFun u⟩
  have hsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 := by
    have h1 := lp.norm_rpow_eq_tsum hpos v
    have h2' := lp.norm_rpow_eq_tsum hpos u
    simp only [h2, Real.rpow_two] at h1 h2'
    rw [h1, h2']
    exact (Equiv.neg ℤ).tsum_eq fun n => ‖u n‖ ^ 2
  nlinarith [norm_nonneg v, norm_nonneg u]

/-- Spatial reflection unitary `(R u)(n) = u(-n)` on `ℓ²(ℤ, ℂ)`. -/
public noncomputable def reflectCLM : EllTwo →L[ℂ] EllTwo :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨reflectFun (u : ℤ → ℂ), memℓp_reflectFun u⟩
      map_add' := fun u v => by
        apply lp.ext; funext n
        rfl
      map_smul' := fun c u => by
        apply lp.ext; funext n
        rfl }
    1 fun u => by rw [one_mul]; exact (norm_reflectFun u).le

@[simp] public theorem reflectCLM_apply (u : EllTwo) (n : ℤ) : reflectCLM u n = u (-n) := rfl

public theorem reflectCLM_mul_self : reflectCLM * reflectCLM = 1 := by
  ext u n
  change reflectCLM (reflectCLM u) n = u n
  simp [reflectCLM_apply]

public theorem reflectCLM_unitSiteVec_zero : reflectCLM (unitSiteVec 0) = unitSiteVec 0 := by
  ext n
  simp only [reflectCLM_apply, unitSiteVec_apply, neg_eq_zero]

/-- Spatial reflection conjugates `H_{α, λ, x}` to `H_{α, λ, -x}`. -/
public theorem reflectCLM_conj_almostMathieuCLM (α coupling x : ℝ) :
    reflectCLM * almostMathieuCLM α coupling x * reflectCLM =
      almostMathieuCLM α coupling (-x) := by
  ext u n
  change reflectCLM (almostMathieuCLM α coupling x (reflectCLM u)) n =
    almostMathieuCLM α coupling (-x) u n
  rw [reflectCLM_apply, almostMathieuCLM_apply, almostMathieuCLM_apply,
    reflectCLM_apply, reflectCLM_apply, reflectCLM_apply]
  have h1 : -(-n + 1) = n - 1 := by omega
  have h2 : -(-n - 1) = n + 1 := by omega
  have h3 : -(-n) = n := neg_neg n
  have hcos : Real.cos (2 * Real.pi * (x + ((-n : ℤ) : ℝ) * α)) =
      Real.cos (2 * Real.pi * (-x + (n : ℝ) * α)) := by
    rw [show 2 * Real.pi * (x + ((-n : ℤ) : ℝ) * α) =
      -(2 * Real.pi * (-x + (n : ℝ) * α)) by push_cast; ring, Real.cos_neg]
  rw [h1, h2, h3, hcos]
  ring

/-- Every `z ∈ ℂ` with `z.im ≠ 0` lies in the resolvent set of `H_{α, λ, x}`. -/
public theorem mem_resolventSet_of_im_ne_zero (α coupling x : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    z ∈ resolventSet ℂ (almostMathieuCLM α coupling x) := by
  by_contra hspec
  exact hz ((isSelfAdjoint_almostMathieuCLM α coupling x).im_eq_zero_of_mem_spectrum hspec)

/-- Resolvent vector `u(z, x) := (z • 1 - H_{α, λ, x})⁻¹ δ_0 ∈ ℓ²(ℤ, ℂ)`. -/
public noncomputable def resolventVec (α coupling x : ℝ) (z : ℂ) : EllTwo :=
  resolvent (almostMathieuCLM α coupling x) z (unitSiteVec 0)

/-- Diagonal Green's function `G_{0,0}(z, x) := -u(z, x)(0) = ⟪δ_0, (H_x - z)⁻¹ δ_0⟫`. -/
public noncomputable def greenDiag (α coupling x : ℝ) (z : ℂ) : ℂ :=
  -(resolventVec α coupling x z 0)

/-- Right Weyl–Titchmarsh function `m_+(z, x) := -u(z, x)(1) / u(z, x)(0)`. -/
public noncomputable def weylMPlus (α coupling x : ℝ) (z : ℂ) : ℂ :=
  -(resolventVec α coupling x z 1) / resolventVec α coupling x z 0

/-- Left Weyl–Titchmarsh function `m_-(z, x) := -u(z, x)(-1) / u(z, x)(0)`. -/
public noncomputable def weylMMinus (α coupling x : ℝ) (z : ℂ) : ℂ :=
  -(resolventVec α coupling x z (-1)) / resolventVec α coupling x z 0

/-- Reflection symmetry of the resolvent vector: `u(z, x)(-n) = u(z, -x)(n)`. -/
public theorem resolventVec_neg_phase (α coupling x : ℝ) {z : ℂ} (hz : z.im ≠ 0) (n : ℤ) :
    resolventVec α coupling (-x) z n = resolventVec α coupling x z (-n) := by
  have hx := mem_resolventSet_of_im_ne_zero α coupling x hz
  have hnx := mem_resolventSet_of_im_ne_zero α coupling (-x) hz
  have hconj : reflectCLM * (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - almostMathieuCLM α coupling x) *
      reflectCLM = algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - almostMathieuCLM α coupling (-x) := by
    rw [mul_sub, sub_mul, ← Algebra.commutes, mul_assoc, reflectCLM_mul_self, mul_one,
      reflectCLM_conj_almostMathieuCLM]
  have hx_inv : (↑hx.unit⁻¹ : EllTwo →L[ℂ] EllTwo) *
      (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - almostMathieuCLM α coupling x) = 1 := by
    simp [hx.unit_spec]
  have hnx_inv : (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - almostMathieuCLM α coupling (-x)) *
      (↑hnx.unit⁻¹ : EllTwo →L[ℂ] EllTwo) = 1 := by
    simp [hnx.unit_spec]
  have hres : reflectCLM * resolvent (almostMathieuCLM α coupling x) z * reflectCLM =
      resolvent (almostMathieuCLM α coupling (-x)) z := by
    rw [spectrum.resolvent_eq hx, spectrum.resolvent_eq hnx]
    have hmul : (reflectCLM * ↑hx.unit⁻¹ * reflectCLM) *
        (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - almostMathieuCLM α coupling (-x)) = 1 := by
      rw [← hconj]
      calc (reflectCLM * ↑hx.unit⁻¹ * reflectCLM) *
            (reflectCLM * (algebraMap ℂ _ z - almostMathieuCLM α coupling x) * reflectCLM)
          = reflectCLM * ↑hx.unit⁻¹ * (reflectCLM * reflectCLM) *
              (algebraMap ℂ _ z - almostMathieuCLM α coupling x) * reflectCLM := by
            simp only [mul_assoc]
        _ = reflectCLM * (↑hx.unit⁻¹ * (algebraMap ℂ _ z - almostMathieuCLM α coupling x)) *
              reflectCLM := by rw [reflectCLM_mul_self, mul_one]; simp only [mul_assoc]
        _ = reflectCLM * 1 * reflectCLM := by rw [hx_inv]
        _ = 1 := by rw [mul_one, reflectCLM_mul_self]
    have hunit := congrArg (· * (↑hnx.unit⁻¹ : EllTwo →L[ℂ] EllTwo)) hmul
    rw [mul_assoc, hnx_inv, mul_one, one_mul] at hunit
    exact hunit
  have happ := congrArg (fun T : EllTwo →L[ℂ] EllTwo => T (unitSiteVec 0) n) hres
  change (reflectCLM (resolvent (almostMathieuCLM α coupling x) z (reflectCLM (unitSiteVec 0)))) n =
    resolventVec α coupling (-x) z n at happ
  rw [reflectCLM_unitSiteVec_zero, reflectCLM_apply] at happ
  exact happ.symm

/-- Reflection symmetry: `m_-(z, x) = m_+(z, -x)`. -/
public theorem weylMMinus_eq_weylMPlus_neg (α coupling x : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    weylMMinus α coupling x z = weylMPlus α coupling (-x) z := by
  unfold weylMMinus weylMPlus
  rw [resolventVec_neg_phase α coupling x hz 1, resolventVec_neg_phase α coupling x hz 0, neg_zero]

/-- Reflection symmetry: `G_{0,0}(z, -x) = G_{0,0}(z, x)`. -/
public theorem greenDiag_neg_phase (α coupling x : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    greenDiag α coupling (-x) z = greenDiag α coupling x z := by
  unfold greenDiag
  rw [resolventVec_neg_phase α coupling x hz 0, neg_zero]

/-- Phase `1`-periodicity of `resolventVec`, `greenDiag`, `weylMPlus`, and `weylMMinus`. -/
public theorem almostMathieuCLM_phase_add_one (α coupling x : ℝ) :
    almostMathieuCLM α coupling (x + 1) = almostMathieuCLM α coupling x := by
  ext u n
  simp only [almostMathieuCLM_apply]
  have hcos : Real.cos (2 * Real.pi * (x + 1 + (n : ℝ) * α)) =
      Real.cos (2 * Real.pi * (x + (n : ℝ) * α)) := by
    rw [show 2 * Real.pi * (x + 1 + (n : ℝ) * α) =
      2 * Real.pi * (x + (n : ℝ) * α) + 2 * Real.pi by ring, Real.cos_add_two_pi]
  rw [hcos]

public theorem resolventVec_phase_add_one (α coupling x : ℝ) (z : ℂ) :
    resolventVec α coupling (x + 1) z = resolventVec α coupling x z := by
  simp only [resolventVec, almostMathieuCLM_phase_add_one]

public theorem greenDiag_phase_add_one (α coupling x : ℝ) (z : ℂ) :
    greenDiag α coupling (x + 1) z = greenDiag α coupling x z := by
  simp only [greenDiag, resolventVec_phase_add_one]

public theorem weylMPlus_phase_add_one (α coupling x : ℝ) (z : ℂ) :
    weylMPlus α coupling (x + 1) z = weylMPlus α coupling x z := by
  simp only [weylMPlus, resolventVec_phase_add_one]

public theorem weylMMinus_phase_add_one (α coupling x : ℝ) (z : ℂ) :
    weylMMinus α coupling (x + 1) z = weylMMinus α coupling x z := by
  simp only [weylMMinus, resolventVec_phase_add_one]

/-- Coordinate difference equation for `u = resolventVec α coupling x z`:
`z u(n) - (u(n+1) + u(n-1) + V(n) u(n)) = δ_{n, 0}`. -/
public theorem resolventVec_eq_coord (α coupling x : ℝ) {z : ℂ} (hz : z.im ≠ 0) (n : ℤ) :
    z * resolventVec α coupling x z n -
      (resolventVec α coupling x z (n + 1) + resolventVec α coupling x z (n - 1) +
        (almostMathieuPotential α coupling x n : ℂ) * resolventVec α coupling x z n) =
      if n = 0 then 1 else 0 := by
  have hres := mem_resolventSet_of_im_ne_zero α coupling x hz
  have hmul_id : (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - almostMathieuCLM α coupling x) *
      (↑hres.unit⁻¹ : EllTwo →L[ℂ] EllTwo) = 1 := by
    simp [hres.unit_spec]
  have hmul : (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - almostMathieuCLM α coupling x)
      (resolventVec α coupling x z) = unitSiteVec 0 := by
    unfold resolventVec
    rw [spectrum.resolvent_eq hres]
    change ((algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - almostMathieuCLM α coupling x) *
      ↑hres.unit⁻¹) (unitSiteVec 0) = unitSiteVec 0
    rw [hmul_id]
    rfl
  have hn := congrArg (fun v : EllTwo => v n) hmul
  simp only [FunLike.coe_sub, Pi.sub_apply, lp.coeFn_sub,
    Algebra.algebraMap_eq_smul_one, FunLike.coe_smul, Pi.smul_apply,
    one_apply_eq_self, lp.coeFn_smul, smul_eq_mul, almostMathieuCLM_apply,
    unitSiteVec_apply] at hn
  simpa [almostMathieuPotential] using hn

/-- Exact imaginary part of `G_{0,0}(z, x)`: `Im G_{0,0}(z, x) = z.im * ‖u(z, x)‖²`. -/
public theorem greenDiag_im_eq (α coupling x : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    (greenDiag α coupling x z).im = z.im * ‖resolventVec α coupling x z‖ ^ 2 := by
  set H := almostMathieuCLM α coupling x
  set u := resolventVec α coupling x z
  have hres := mem_resolventSet_of_im_ne_zero α coupling x hz
  have hmul_id : (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - H) *
      (↑hres.unit⁻¹ : EllTwo →L[ℂ] EllTwo) = 1 := by
    simpa [H] using (by simp [hres.unit_spec] :
      (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - almostMathieuCLM α coupling x) *
        (↑hres.unit⁻¹ : EllTwo →L[ℂ] EllTwo) = 1)
  have hmul : (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - H) u = unitSiteVec 0 := by
    unfold u resolventVec
    rw [spectrum.resolvent_eq hres]
    change ((algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - H) * ↑hres.unit⁻¹) (unitSiteVec 0) = _
    rw [hmul_id]
    rfl
  have hinner := congrArg (inner ℂ u) hmul
  rw [FunLike.coe_sub, Pi.sub_apply, inner_sub_right, Algebra.algebraMap_eq_smul_one,
    FunLike.coe_smul, Pi.smul_apply, one_apply_eq_self, inner_smul_right,
    inner_self_eq_norm_sq_to_K] at hinner
  have hsym : (inner ℂ u (H u)).im = 0 := by
    have hsa := isSelfAdjoint_almostMathieuCLM α coupling x
    have hconj : starRingEnd ℂ (inner ℂ u (H u)) = inner ℂ u (H u) := by
      rw [inner_conj_symm]
      have hadj : ContinuousLinearMap.adjoint H = H := hsa
      simpa [hadj] using ContinuousLinearMap.adjoint_inner_left H u u
    exact Complex.conj_eq_iff_im.mp hconj
  have hrhs : inner ℂ u (unitSiteVec 0) = starRingEnd ℂ (u 0) := by
    rw [← inner_conj_symm, inner_unitSiteVec_eq]
  rw [hrhs] at hinner
  have hinner' : z * ((‖u‖ ^ 2 : ℝ) : ℂ) - inner ℂ u (H u) = starRingEnd ℂ (u 0) := by
    simpa [Complex.ofReal_pow] using hinner
  have him := congrArg Complex.im hinner'
  rw [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
    hsym, sub_zero, Complex.conj_im] at him
  unfold greenDiag
  simp only [Complex.neg_im]
  linarith only [him]

/-- `u(z, x) ≠ 0`, `Im G_{0,0}(z, x) > 0`, and `u(z, x)(0) ≠ 0` on `ℍ`. -/
public theorem resolventVec_ne_zero (α coupling x : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    resolventVec α coupling x z ≠ 0 := by
  intro h0
  have h := resolventVec_eq_coord α coupling x hz 0
  simp [h0] at h

public theorem greenDiag_im_pos (α coupling x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    0 < (greenDiag α coupling x z).im := by
  rw [greenDiag_im_eq α coupling x hz.ne']
  have hne : resolventVec α coupling x z ≠ 0 := resolventVec_ne_zero α coupling x hz.ne'
  exact mul_pos hz (sq_pos_of_pos (norm_pos_iff.mpr hne))

public theorem resolventVec_zero_ne_zero (α coupling x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    resolventVec α coupling x z 0 ≠ 0 := by
  intro h0
  have him := greenDiag_im_pos α coupling x hz
  unfold greenDiag at him
  rw [h0, neg_zero, Complex.zero_im] at him
  exact lt_irrefl 0 him

/-- Exact half-line imaginary part identity via finite telescoping:
`Im(u(0) * conj(u(1))) = z.im * ∑' k : ℕ, ‖u(k + 1)‖²`. -/
public theorem im_resolventVec_zero_mul_conj_one (α coupling x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    (resolventVec α coupling x z 0 * starRingEnd ℂ (resolventVec α coupling x z 1)).im =
      z.im * ∑' k : ℕ, ‖resolventVec α coupling x z ((k + 1 : ℕ) : ℤ)‖ ^ 2 := by
  set u := resolventVec α coupling x z
  have hsum_u : Summable fun k : ℕ => ‖u ((k + 1 : ℕ) : ℤ)‖ ^ 2 := by
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
    have hs := (lp.memℓp u).summable hpos
    simp only [h2, Real.rpow_two] at hs
    exact hs.comp_injective (fun a b (h : ((a + 1 : ℕ) : ℤ) = ((b + 1 : ℕ) : ℤ)) => by omega)
  have hfin : ∀ N : ℕ, 1 ≤ N →
      (u 0 * starRingEnd ℂ (u 1)).im +
        (u ((N + 1 : ℕ) : ℤ) * starRingEnd ℂ (u (N : ℤ))).im =
        z.im * ∑ k ∈ Finset.range N, ‖u ((k + 1 : ℕ) : ℤ)‖ ^ 2 := by
    intro N hN
    -- Identity for each `k`: `(z - V(k+1)) |u(k+1)|² = (u(k+2) + u(k)) * conj(u(k+1))`.
    have hstep : ∀ k : ℕ,
        (u ((k + 2 : ℕ) : ℤ) * starRingEnd ℂ (u ((k + 1 : ℕ) : ℤ))).im +
        (u (k : ℤ) * starRingEnd ℂ (u ((k + 1 : ℕ) : ℤ))).im =
          z.im * ‖u ((k + 1 : ℕ) : ℤ)‖ ^ 2 := by
      intro k
      have heq := resolventVec_eq_coord α coupling x hz.ne' ((k + 1 : ℕ) : ℤ)
      have hne0 : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
      simp only [hne0, ↓reduceIte] at heq
      have h1 : u ((k + 2 : ℕ) : ℤ) + u (k : ℤ) =
          (z - (almostMathieuPotential α coupling x ((k + 1 : ℕ) : ℤ) : ℂ)) *
            u ((k + 1 : ℕ) : ℤ) := by
        have ha : ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) := by omega
        have hb : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
        rw [ha, hb] at heq
        linear_combination -heq
      have hmul := congrArg (· * starRingEnd ℂ (u ((k + 1 : ℕ) : ℤ))) h1
      rw [add_mul, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow] at hmul
      have him := congrArg Complex.im hmul
      rw [Complex.add_im] at him
      have hrhs : ((z - (almostMathieuPotential α coupling x ((k + 1 : ℕ) : ℤ) : ℂ)) *
          ((‖u ((k + 1 : ℕ) : ℤ)‖ ^ 2 : ℝ) : ℂ)).im = z.im * ‖u ((k + 1 : ℕ) : ℤ)‖ ^ 2 := by
        rw [Complex.mul_im, Complex.sub_im, Complex.ofReal_im, Complex.ofReal_im, Complex.ofReal_re,
          sub_zero, mul_zero, zero_add]
      rw [hrhs] at him
      exact him
    -- Sum `hstep k` for `k = 0..N-1`; interior pairs telescope since `Im(a conj b + b conj a) = 0`.
    have htele : ∀ m : ℕ, 1 ≤ m →
        (∑ k ∈ Finset.range m,
          ((u ((k + 2 : ℕ) : ℤ) * starRingEnd ℂ (u ((k + 1 : ℕ) : ℤ))).im +
           (u (k : ℤ) * starRingEnd ℂ (u ((k + 1 : ℕ) : ℤ))).im)) =
        (u 0 * starRingEnd ℂ (u 1)).im +
          (u ((m + 1 : ℕ) : ℤ) * starRingEnd ℂ (u (m : ℤ))).im := by
      intro m hm
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
      clear hm
      induction j with
      | zero => simp [add_comm]
      | succ j ih =>
        rw [Finset.sum_range_succ, ih]
        have hpair : (u ((j + 1 + 1 : ℕ) : ℤ) * starRingEnd ℂ (u ((j + 1 : ℕ) : ℤ))).im +
            (u ((j + 1 : ℕ) : ℤ) * starRingEnd ℂ (u ((j + 1 + 1 : ℕ) : ℤ))).im = 0 := by
          have hc : starRingEnd ℂ (u ((j + 1 + 1 : ℕ) : ℤ) * starRingEnd ℂ (u ((j + 1 : ℕ) : ℤ))) =
              u ((j + 1 : ℕ) : ℤ) * starRingEnd ℂ (u ((j + 1 + 1 : ℕ) : ℤ)) := by
            simp [mul_comm]
          rw [← hc, Complex.conj_im]
          ring
        linarith only [hpair]
    rw [← htele N hN, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => hstep k
  have hRHS : Tendsto (fun N : ℕ => z.im * ∑ k ∈ Finset.range N, ‖u ((k + 1 : ℕ) : ℤ)‖ ^ 2)
      atTop (𝓝 (z.im * ∑' k : ℕ, ‖u ((k + 1 : ℕ) : ℤ)‖ ^ 2)) :=
    hsum_u.hasSum.tendsto_sum_nat.const_mul z.im
  have htail : Tendsto (fun N : ℕ => (u ((N + 1 : ℕ) : ℤ) * starRingEnd ℂ (u (N : ℤ))).im)
      atTop (𝓝 0) := by
    have hu0 : Tendsto (fun N : ℕ => u (N : ℤ)) atTop (𝓝 0) := tendsto_zero_of_ellTwo u
    have hu1 : Tendsto (fun N : ℕ => u ((N + 1 : ℕ) : ℤ)) atTop (𝓝 0) :=
      hu0.comp (tendsto_add_atTop_nat 1)
    have hmul : Tendsto (fun N : ℕ => u ((N + 1 : ℕ) : ℤ) * starRingEnd ℂ (u (N : ℤ)))
        atTop (𝓝 0) := by
      simpa using hu1.mul ((Complex.continuous_conj.tendsto 0).comp hu0)
    have hcomp := (Complex.continuous_im.tendsto 0).comp hmul
    simpa [Function.comp_def] using hcomp
  have hLHS : Tendsto (fun N : ℕ => (u 0 * starRingEnd ℂ (u 1)).im +
      (u ((N + 1 : ℕ) : ℤ) * starRingEnd ℂ (u (N : ℤ))).im)
      atTop (𝓝 ((u 0 * starRingEnd ℂ (u 1)).im)) := by
    simpa using tendsto_const_nhds.add htail
  exact tendsto_nhds_unique (hLHS.congr' (Filter.eventually_atTop.mpr ⟨1, hfin⟩)) hRHS

/-- `Im m_+(z, x) > 0` and `m_+(z, x) ≠ 0` on `ℍ`. -/
public theorem weylMPlus_im_pos (α coupling x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    0 < (weylMPlus α coupling x z).im := by
  set u := resolventVec α coupling x z
  have hu0 : u 0 ≠ 0 := resolventVec_zero_ne_zero α coupling x hz
  have hsum_u : Summable fun k : ℕ => ‖u ((k + 1 : ℕ) : ℤ)‖ ^ 2 := by
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
    have hs := (lp.memℓp u).summable hpos
    simp only [h2, Real.rpow_two] at hs
    exact hs.comp_injective (fun a b (h : ((a + 1 : ℕ) : ℤ) = ((b + 1 : ℕ) : ℤ)) => by omega)
  have hpos_sum : 0 < ∑' k : ℕ, ‖u ((k + 1 : ℕ) : ℤ)‖ ^ 2 := by
    by_contra hle
    push Not at hle
    have hall : ∀ k : ℕ, u ((k + 1 : ℕ) : ℤ) = 0 := by
      intro k
      have hk := le_trans (hsum_u.le_tsum k fun j _ => sq_nonneg _) hle
      have hsq0 : ‖u ((k + 1 : ℕ) : ℤ)‖ ^ 2 = 0 := le_antisymm hk (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have h1 := hall 0
    have h2 := hall 1
    have hrec := resolventVec_eq_coord α coupling x hz.ne' 1
    simp only [one_ne_zero, ↓reduceIte, sub_self] at hrec
    have hrec' :
        z * u 1 - (u (1 + 1) + u 0 + (almostMathieuPotential α coupling x 1 : ℂ) * u 1) = 0 := hrec
    have hu1 : u 1 = 0 := by simpa using h1
    have hu2 : u 2 = 0 := by simpa using h2
    rw [show (1 : ℤ) + 1 = 2 by omega, hu1, hu2] at hrec'
    simp only [mul_zero, zero_add, add_zero, zero_sub, neg_eq_zero] at hrec'
    exact hu0 hrec'
  have him_prod : 0 < (u 0 * starRingEnd ℂ (u 1)).im := by
    rw [im_resolventVec_zero_mul_conj_one α coupling x hz]
    exact mul_pos hz hpos_sum
  have hdiv : (weylMPlus α coupling x z).im = (u 0 * starRingEnd ℂ (u 1)).im / ‖u 0‖ ^ 2 := by
    unfold weylMPlus
    change (-(u 1) / u 0).im = _
    rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.normSq_eq_norm_sq,
      show -(u 1) * starRingEnd ℂ (u 0) = -(starRingEnd ℂ (u 0 * starRingEnd ℂ (u 1))) by
        simp [mul_comm]]
    rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add,
      Complex.neg_im, Complex.conj_im, neg_neg, div_eq_mul_inv]
  rw [hdiv]
  exact div_pos him_prod (sq_pos_of_pos (norm_pos_iff.mpr hu0))

public theorem weylMPlus_ne_zero (α coupling x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    weylMPlus α coupling x z ≠ 0 := by
  intro h0
  have him := weylMPlus_im_pos α coupling x hz
  rw [h0, Complex.zero_im] at him
  exact lt_irrefl 0 him

public theorem weylMMinus_im_pos (α coupling x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    0 < (weylMMinus α coupling x z).im := by
  rw [weylMMinus_eq_weylMPlus_neg α coupling x hz.ne']
  exact weylMPlus_im_pos α coupling (-x) hz

public theorem weylMMinus_ne_zero (α coupling x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    weylMMinus α coupling x z ≠ 0 := by
  rw [weylMMinus_eq_weylMPlus_neg α coupling x hz.ne']
  exact weylMPlus_ne_zero α coupling (-x) hz

/-- **Right Riccati equation:** `m_+(z, x + α) + m_+(z, x)⁻¹ = V(x + α) - z` for `z ∈ ℍ`. -/
public theorem weylMPlus_riccati (α coupling x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    weylMPlus α coupling (x + α) z + (weylMPlus α coupling x z)⁻¹ =
      (almostMathieuPotential α coupling x 1 : ℂ) - z := by
  set u := resolventVec α coupling x z
  set v := resolventVec α coupling (x + α) z
  have hu0 : u 0 ≠ 0 := resolventVec_zero_ne_zero α coupling x hz
  have hv0 : v 0 ≠ 0 := resolventVec_zero_ne_zero α coupling (x + α) hz
  have hu1 : u 1 ≠ 0 := by
    intro h0
    have hm := weylMPlus_ne_zero α coupling x hz
    unfold weylMPlus at hm
    simp [u, h0] at hm
  -- Wronskian of `u(n)` and `v(n - 1)` is constant on `n ≥ 1` and vanishes at `+∞`.
  have hW_const : ∀ m : ℕ,
      u ((m + 2 : ℕ) : ℤ) * v (m : ℤ) - u ((m + 1 : ℕ) : ℤ) * v ((m + 1 : ℕ) : ℤ) =
        u 2 * v 0 - u 1 * v 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hu_rec := resolventVec_eq_coord α coupling x hz.ne' ((m + 2 : ℕ) : ℤ)
      have hv_rec := resolventVec_eq_coord α coupling (x + α) hz.ne' ((m + 1 : ℕ) : ℤ)
      have hne1 : ((m + 2 : ℕ) : ℤ) ≠ 0 := by omega
      have hne2 : ((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
      simp only [hne1, hne2, ↓reduceIte] at hu_rec hv_rec
      have hV : almostMathieuPotential α coupling (x + α) ((m + 1 : ℕ) : ℤ) =
          almostMathieuPotential α coupling x ((m + 2 : ℕ) : ℤ) := by
        simp only [almostMathieuPotential]; congr 2; push_cast; ring
      rw [hV] at hv_rec
      have ha1 : ((m + 2 : ℕ) : ℤ) + 1 = ((m + 1 + 2 : ℕ) : ℤ) := by omega
      have hb1 : ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) := by omega
      have ha2 : ((m + 1 : ℕ) : ℤ) + 1 = ((m + 1 + 1 : ℕ) : ℤ) := by omega
      have hb2 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      rw [ha1, hb1] at hu_rec
      rw [ha2, hb2] at hv_rec
      have hstep : u ((m + 1 + 2 : ℕ) : ℤ) * v ((m + 1 : ℕ) : ℤ) -
          u ((m + 1 + 1 : ℕ) : ℤ) * v ((m + 1 + 1 : ℕ) : ℤ) =
          u ((m + 2 : ℕ) : ℤ) * v (m : ℤ) - u ((m + 1 : ℕ) : ℤ) * v ((m + 1 : ℕ) : ℤ) := by
        have hcast : ((m + 1 + 1 : ℕ) : ℤ) = ((m + 2 : ℕ) : ℤ) := by omega
        rw [hcast] at hv_rec ⊢
        linear_combination u ((m + 2 : ℕ) : ℤ) * hv_rec - v ((m + 1 : ℕ) : ℤ) * hu_rec
      exact hstep.trans ih
  have hW_zero : u 2 * v 0 - u 1 * v 1 = 0 := by
    have ht0 : Tendsto (fun m : ℕ =>
        u ((m + 2 : ℕ) : ℤ) * v (m : ℤ) - u ((m + 1 : ℕ) : ℤ) * v ((m + 1 : ℕ) : ℤ))
        atTop (𝓝 0) := by
      have hu0' := tendsto_zero_of_ellTwo u
      have hv0' := tendsto_zero_of_ellTwo v
      have h1 := (hu0'.comp (tendsto_add_atTop_nat 2)).mul hv0'
      have h2 := (hu0'.comp (tendsto_add_atTop_nat 1)).mul (hv0'.comp (tendsto_add_atTop_nat 1))
      simpa using h1.sub h2
    have hconst : Tendsto (fun m : ℕ =>
        u ((m + 2 : ℕ) : ℤ) * v (m : ℤ) - u ((m + 1 : ℕ) : ℤ) * v ((m + 1 : ℕ) : ℤ))
        atTop (𝓝 (u 2 * v 0 - u 1 * v 1)) := by
      simp_rw [hW_const]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hconst ht0
  have hrec1 := resolventVec_eq_coord α coupling x hz.ne' 1
  simp only [one_ne_zero, ↓reduceIte, sub_self] at hrec1
  have hrec1' :
      z * u 1 - (u (1 + 1) + u 0 + (almostMathieuPotential α coupling x 1 : ℂ) * u 1) = 0 := hrec1
  rw [show (1 : ℤ) + 1 = 2 by omega] at hrec1'
  unfold weylMPlus
  change -(v 1) / v 0 + (-(u 1) / u 0)⁻¹ = (almostMathieuPotential α coupling x 1 : ℂ) - z
  field_simp [hv0, hu1, hu0]
  linear_combination hW_zero + v 0 * hrec1'

/-- **Left Riccati equation:** `m_-(z, x + α) + m_-(z, x + 2α)⁻¹ = V(x + α) - z` for `z ∈ ℍ`. -/
public theorem weylMMinus_riccati (α coupling x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    weylMMinus α coupling (x + α) z + (weylMMinus α coupling (x + 2 * α) z)⁻¹ =
      (almostMathieuPotential α coupling x 1 : ℂ) - z := by
  rw [weylMMinus_eq_weylMPlus_neg α coupling (x + α) hz.ne',
    weylMMinus_eq_weylMPlus_neg α coupling (x + 2 * α) hz.ne']
  have h := weylMPlus_riccati α coupling (-(x + 2 * α)) hz
  have h1 : -(x + 2 * α) + α = -(x + α) := by ring
  have hV : almostMathieuPotential α coupling (-(x + 2 * α)) 1 =
      almostMathieuPotential α coupling x 1 := by
    simp only [almostMathieuPotential]
    congr 1
    rw [show 2 * Real.pi * (-(x + 2 * α) + (1 : ℤ) * α) =
      -(2 * Real.pi * (x + (1 : ℤ) * α)) by push_cast; ring, Real.cos_neg]
  rw [h1, hV] at h
  exact h

/-- **Green's function algebraic identities:**
`G_{0,0}(z, x)⁻¹ = -m_+(z, x) - m_-(z, x) + V(x) - z`,
`G_{0,0}(z, x + α)⁻¹ = m_+(z, x)⁻¹ - m_-(z, x + α) = m_-(z, x + 2α)⁻¹ - m_+(z, x + α)`. -/
public theorem greenDiag_inv_eq (α coupling x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    (greenDiag α coupling x z)⁻¹ =
      -weylMPlus α coupling x z - weylMMinus α coupling x z +
        (almostMathieuPotential α coupling x 0 : ℂ) - z := by
  set u := resolventVec α coupling x z
  have hu0 : u 0 ≠ 0 := resolventVec_zero_ne_zero α coupling x hz
  have h0 := resolventVec_eq_coord α coupling x hz.ne' 0
  simp only [↓reduceIte, zero_add, zero_sub] at h0
  change z * u 0 - (u 1 + u (-1) + (almostMathieuPotential α coupling x 0 : ℂ) * u 0) = 1 at h0
  unfold greenDiag weylMPlus weylMMinus
  change (-(u 0))⁻¹ = -(-(u 1) / u 0) - -(u (-1)) / u 0 +
    (almostMathieuPotential α coupling x 0 : ℂ) - z
  field_simp [hu0]
  linear_combination h0

public theorem greenDiag_inv_shift_eq_plus (α coupling x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    (greenDiag α coupling (x + α) z)⁻¹ =
      (weylMPlus α coupling x z)⁻¹ - weylMMinus α coupling (x + α) z := by
  rw [greenDiag_inv_eq α coupling (x + α) hz]
  have hric := weylMPlus_riccati α coupling x hz
  have hV : almostMathieuPotential α coupling (x + α) 0 =
      almostMathieuPotential α coupling x 1 := by
    simp only [almostMathieuPotential]; congr 2; push_cast; ring
  rw [hV]
  linear_combination -hric

public theorem greenDiag_inv_shift_eq_minus (α coupling x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    (greenDiag α coupling (x + α) z)⁻¹ =
      (weylMMinus α coupling (x + 2 * α) z)⁻¹ - weylMPlus α coupling (x + α) z := by
  rw [greenDiag_inv_eq α coupling (x + α) hz]
  have hric := weylMMinus_riccati α coupling x hz
  have hV : almostMathieuPotential α coupling (x + α) 0 =
      almostMathieuPotential α coupling x 1 := by
    simp only [almostMathieuPotential]; congr 2; push_cast; ring
  rw [hV]
  linear_combination -hric

end ResolventWeylM

/-! ## Section 2: Complex Lyapunov Exponent, Kotani Miracle Formula, and Floquet Derivative -/

section ComplexLyapunovAndFloquet

/-- Continuity and complex differentiability of the resolvent `z ↦ R_H(z)` on `{z | z.im ≠ 0}`. -/
public theorem hasDerivAt_resolvent_almostMathieuCLM (α coupling x : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    HasDerivAt (fun w : ℂ => resolvent (almostMathieuCLM α coupling x) w)
      (-(resolvent (almostMathieuCLM α coupling x) z ^ 2)) z := by
  set H := almostMathieuCLM α coupling x
  have hz_res : z ∈ resolventSet ℂ H := mem_resolventSet_of_im_ne_zero α coupling x hz
  have hcont_sub : Continuous fun w : ℂ => algebraMap ℂ (EllTwo →L[ℂ] EllTwo) w - H := by
    simp_rw [Algebra.algebraMap_eq_smul_one]
    exact (continuous_id.smul continuous_const).sub continuous_const
  have hopen : IsOpen {w : ℂ | w ∈ resolventSet ℂ H} := Units.isOpen.preimage hcont_sub
  have hcont_at : ContinuousAt (fun w : ℂ => resolvent H w) z := by
    have hu : IsUnit (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - H) := hz_res
    have hinv : ContinuousAt Ring.inverse (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - H) := by
      rw [← hu.unit_spec]
      exact NormedRing.inverse_continuousAt hu.unit
    exact hinv.comp (x := z) hcont_sub.continuousAt
  rw [hasDerivAt_iff_tendsto_slope]
  have hslope : (fun w : ℂ => slope (fun t => resolvent H t) z w) =ᶠ[𝓝[≠] z]
      fun w : ℂ => -(resolvent H w * resolvent H z) := by
    have hmem : {w : ℂ | w ∈ resolventSet ℂ H} ∈ 𝓝[≠] z :=
      nhdsWithin_le_nhds (hopen.mem_nhds hz_res)
    filter_upwards [hmem, self_mem_nhdsWithin] with w hw hne
    rw [slope_def_module, resolvent_sub_resolvent hw hz_res]
    have hsub : z - w = -(w - z) := by ring
    rw [hsub, smul_smul, mul_neg, inv_mul_cancel₀ (sub_ne_zero.mpr hne)]
    exact neg_one_smul ℂ (resolvent H w * resolvent H z)
  refine Tendsto.congr' hslope.symm ?_
  have hmul : Tendsto (fun w : ℂ => -(resolvent H w * resolvent H z)) (𝓝[≠] z)
      (𝓝 (-(resolvent H z * resolvent H z))) :=
    ((hcont_at.tendsto.mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds).neg
  simpa [sq] using hmul

/-- Joint continuity of `(z, x) ↦ R_{H_x}(z)` on `{z | z.im ≠ 0} × ℝ`. -/
public theorem continuousOn_resolvent_joint (α coupling : ℝ) :
    ContinuousOn (fun p : ℂ × ℝ => resolvent (almostMathieuCLM α coupling p.2) p.1)
      ({z : ℂ | z.im ≠ 0} ×ˢ Set.univ) := by
  intro p hp
  have hz : p.1.im ≠ 0 := hp.1
  have hu : IsUnit (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) p.1 - almostMathieuCLM α coupling p.2) :=
    mem_resolventSet_of_im_ne_zero α coupling p.2 hz
  have hinv : ContinuousAt Ring.inverse
      (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) p.1 - almostMathieuCLM α coupling p.2) := by
    rw [← hu.unit_spec]
    exact NormedRing.inverse_continuousAt hu.unit
  have hg : Continuous fun q : ℂ × ℝ =>
      algebraMap ℂ (EllTwo →L[ℂ] EllTwo) q.1 - almostMathieuCLM α coupling q.2 := by
    simp_rw [Algebra.algebraMap_eq_smul_one]
    have h1 : Continuous fun q : ℂ × ℝ => q.1 • (1 : EllTwo →L[ℂ] EllTwo) :=
      (continuous_fst (X := ℂ) (Y := ℝ)).smul continuous_const
    have h2 : Continuous fun q : ℂ × ℝ => almostMathieuCLM α coupling q.2 :=
      (continuous_almostMathieuCLM_phase α coupling).comp (continuous_snd (X := ℂ) (Y := ℝ))
    exact h1.sub h2
  exact (hinv.comp (x := p) hg.continuousAt).continuousWithinAt

/-- Evaluation of an `ℓ²` vector at site `n` is a continuous linear map. -/
private noncomputable def evalSiteCLM (n : ℤ) : EllTwo →L[ℂ] ℂ :=
  innerSL ℂ (unitSiteVec n)

private theorem evalSiteCLM_apply (n : ℤ) (u : EllTwo) : evalSiteCLM n u = u n := by
  simpa [evalSiteCLM] using inner_unitSiteVec_eq n u

/-- Joint continuity of `(z, x) ↦ u(z, x)(n)` on `{z | z.im ≠ 0} × ℝ`. -/
public theorem continuousOn_resolventVec_apply (α coupling : ℝ) (n : ℤ) :
    ContinuousOn (fun p : ℂ × ℝ => resolventVec α coupling p.2 p.1 n)
      ({z : ℂ | z.im ≠ 0} ×ˢ Set.univ) := by
  have h1 : ContinuousOn (fun p : ℂ × ℝ => resolventVec α coupling p.2 p.1)
      ({z : ℂ | z.im ≠ 0} ×ˢ Set.univ) :=
    (ContinuousLinearMap.apply ℂ EllTwo (unitSiteVec 0)).continuous.comp_continuousOn
      (continuousOn_resolvent_joint α coupling)
  have h2 := (evalSiteCLM n).continuous.comp_continuousOn h1
  simpa [Function.comp_def, evalSiteCLM_apply] using h2

/-- Joint continuity of `(z, x) ↦ G_{0,0}(z, x)` on `{z | z.im ≠ 0} × ℝ` and `m_±` on `ℍ × ℝ`. -/
public theorem continuousOn_greenDiag_joint (α coupling : ℝ) :
    ContinuousOn (fun p : ℂ × ℝ => greenDiag α coupling p.2 p.1)
      ({z : ℂ | z.im ≠ 0} ×ˢ Set.univ) :=
  (continuousOn_resolventVec_apply α coupling 0).neg

public theorem continuousOn_weylMPlus_joint (α coupling : ℝ) :
    ContinuousOn (fun p : ℂ × ℝ => weylMPlus α coupling p.2 p.1)
      ({z : ℂ | 0 < z.im} ×ˢ Set.univ) := by
  have hsub : {z : ℂ | 0 < z.im} ×ˢ (Set.univ : Set ℝ) ⊆ {z : ℂ | z.im ≠ 0} ×ˢ Set.univ :=
    Set.prod_mono (fun _ hz => ne_of_gt hz) subset_rfl
  exact ((continuousOn_resolventVec_apply α coupling 1).mono hsub).neg.div
    ((continuousOn_resolventVec_apply α coupling 0).mono hsub) fun p hp =>
      resolventVec_zero_ne_zero α coupling p.2 hp.1

public theorem continuousOn_weylMMinus_joint (α coupling : ℝ) :
    ContinuousOn (fun p : ℂ × ℝ => weylMMinus α coupling p.2 p.1)
      ({z : ℂ | 0 < z.im} ×ˢ Set.univ) := by
  have hsub : {z : ℂ | 0 < z.im} ×ˢ (Set.univ : Set ℝ) ⊆ {z : ℂ | z.im ≠ 0} ×ˢ Set.univ :=
    Set.prod_mono (fun _ hz => ne_of_gt hz) subset_rfl
  exact ((continuousOn_resolventVec_apply α coupling (-1)).mono hsub).neg.div
    ((continuousOn_resolventVec_apply α coupling 0).mono hsub) fun p hp =>
      resolventVec_zero_ne_zero α coupling p.2 hp.1

/-- Holomorphicity of `z ↦ u(z, x)(n)` on `{z | z.im ≠ 0}` and `z ↦ m_±(z, x)` on `ℍ`. -/
public theorem hasDerivAt_resolventVec_apply (α coupling x : ℝ) {z : ℂ} (hz : z.im ≠ 0) (n : ℤ) :
    HasDerivAt (fun w : ℂ => resolventVec α coupling x w n)
      (-((resolvent (almostMathieuCLM α coupling x) z ^ 2) (unitSiteVec 0) n)) z := by
  have h1 := hasDerivAt_resolvent_almostMathieuCLM α coupling x hz
  have h2 := ((ContinuousLinearMap.apply ℂ EllTwo (unitSiteVec 0)).hasFDerivAt.comp_hasDerivAt z h1)
  have h3 := (evalSiteCLM n).hasFDerivAt.comp_hasDerivAt z h2
  simpa [Function.comp_def, resolventVec, evalSiteCLM_apply] using h3

public theorem differentiableOn_weylMPlus (α coupling x : ℝ) :
    DifferentiableOn ℂ (weylMPlus α coupling x) {z : ℂ | 0 < z.im} := by
  intro z hz
  have h1 := (hasDerivAt_resolventVec_apply α coupling x hz.ne' 1).neg
  have h0 := hasDerivAt_resolventVec_apply α coupling x hz.ne' 0
  have hd := h1.div h0 (resolventVec_zero_ne_zero α coupling x hz)
  exact hd.differentiableAt.differentiableWithinAt

public theorem differentiableOn_weylMMinus (α coupling x : ℝ) :
    DifferentiableOn ℂ (weylMMinus α coupling x) {z : ℂ | 0 < z.im} := by
  intro z hz
  have h1 := (hasDerivAt_resolventVec_apply α coupling x hz.ne' (-1)).neg
  have h0 := hasDerivAt_resolventVec_apply α coupling x hz.ne' 0
  have hd := h1.div h0 (resolventVec_zero_ne_zero α coupling x hz)
  exact hd.differentiableAt.differentiableWithinAt

/-- Joint continuity of `(z, x) ↦ deriv (weylMPlus α coupling x) z` on `ℍ × ℝ`. -/
public theorem continuousOn_deriv_weylMPlus_joint (α coupling : ℝ) :
    ContinuousOn (fun p : ℂ × ℝ => deriv (weylMPlus α coupling p.2) p.1)
      ({z : ℂ | 0 < z.im} ×ˢ Set.univ) := by
  set U : Set (ℂ × ℝ) := {z : ℂ | 0 < z.im} ×ˢ Set.univ
  have hsub : U ⊆ {z : ℂ | z.im ≠ 0} ×ˢ Set.univ :=
    Set.prod_mono (fun _ hz => ne_of_gt hz) subset_rfl
  have hR2 : ContinuousOn
      (fun p : ℂ × ℝ => (resolvent (almostMathieuCLM α coupling p.2) p.1 ^ 2) (unitSiteVec 0))
      U := by
    have hR := (continuousOn_resolvent_joint α coupling).mono hsub
    exact (ContinuousLinearMap.apply ℂ EllTwo (unitSiteVec 0)).continuous.comp_continuousOn
      (hR.pow 2)
  have hu0 : ContinuousOn (fun p : ℂ × ℝ => resolventVec α coupling p.2 p.1 0) U :=
    (continuousOn_resolventVec_apply α coupling 0).mono hsub
  have hu1 : ContinuousOn (fun p : ℂ × ℝ => resolventVec α coupling p.2 p.1 1) U :=
    (continuousOn_resolventVec_apply α coupling 1).mono hsub
  have hdu0 : ContinuousOn
      (fun p : ℂ × ℝ => -((resolvent (almostMathieuCLM α coupling p.2) p.1 ^ 2) (unitSiteVec 0) 0))
      U := by
    simpa [Function.comp_def, evalSiteCLM_apply] using
      ((evalSiteCLM 0).continuous.comp_continuousOn hR2).neg
  have hdu1 : ContinuousOn
      (fun p : ℂ × ℝ => -((resolvent (almostMathieuCLM α coupling p.2) p.1 ^ 2) (unitSiteVec 0) 1))
      U := by
    simpa [Function.comp_def, evalSiteCLM_apply] using
      ((evalSiteCLM 1).continuous.comp_continuousOn hR2).neg
  have hformula : ContinuousOn (fun p : ℂ × ℝ =>
      ((-((-(resolvent (almostMathieuCLM α coupling p.2) p.1 ^ 2) (unitSiteVec 0) 1)) *
        resolventVec α coupling p.2 p.1 0 -
        (-(resolventVec α coupling p.2 p.1 1)) *
          (-((resolvent (almostMathieuCLM α coupling p.2) p.1 ^ 2) (unitSiteVec 0) 0))) /
        resolventVec α coupling p.2 p.1 0 ^ 2)) U := by
    refine (((hdu1.neg.mul hu0).sub (hu1.neg.mul hdu0)).div (hu0.pow 2)) fun p hp =>
      pow_ne_zero 2 (resolventVec_zero_ne_zero α coupling p.2 hp.1)
  refine hformula.congr fun p hp => ?_
  have hd1 := (hasDerivAt_resolventVec_apply α coupling p.2 hp.1.ne' 1).neg
  have hd0 := hasDerivAt_resolventVec_apply α coupling p.2 hp.1.ne' 0
  have hd := hd1.div hd0 (resolventVec_zero_ne_zero α coupling p.2 hp.1)
  exact hd.deriv

private theorem continuous_slice_right {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {s : Set α} {f : β → α → γ}
    (hf : ContinuousOn (fun p : α × β => f p.2 p.1) (s ×ˢ Set.univ))
    {a : α} (ha : a ∈ s) : Continuous fun b : β => f b a :=
  hf.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨ha, trivial⟩

private theorem continuous_slice_right_univ {α β γ : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [TopologicalSpace γ] {f : β → α → γ}
    (hf : Continuous fun p : α × β => f p.2 p.1) (a : α) :
    Continuous fun b : β => f b a :=
  hf.comp (continuous_const.prodMk continuous_id)

private theorem continuous_slice_left_univ {α β γ : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [TopologicalSpace γ] {f : α → β → γ}
    (hf : Continuous fun p : α × β => f p.1 p.2) (b : β) :
    Continuous fun a : α => f a b :=
  hf.comp (continuous_id.prodMk continuous_const)

private theorem continuousOn_slice_right {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {s : Set α} {t : Set β} {f : β → α → γ}
    (hf : ContinuousOn (fun p : α × β => f p.2 p.1) (s ×ˢ t))
    {a : α} (ha : a ∈ s) : ContinuousOn (fun b : β => f b a) t :=
  hf.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hb => ⟨ha, hb⟩

private theorem continuousOn_slice_left {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {s : Set α} {t : Set β} {f : α → β → γ}
    (hf : ContinuousOn (fun p : α × β => f p.1 p.2) (s ×ˢ t))
    {b : β} (hb : b ∈ t) : ContinuousOn (fun a : α => f a b) s :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ ha => ⟨ha, hb⟩

private theorem continuousOn_comp_prod_right {α β γ δ : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [TopologicalSpace γ] [TopologicalSpace δ]
    {s : Set α} {t : Set δ} {f : β → α → γ} {g : δ → α} {h : δ → β}
    (hf : ContinuousOn (fun p : α × β => f p.2 p.1) (s ×ˢ Set.univ))
    (hg : ContinuousOn g t) (hh : ContinuousOn h t)
    (hm : ∀ x ∈ t, g x ∈ s) :
    ContinuousOn (fun x : δ => f (h x) (g x)) t :=
  hf.comp (hg.prodMk hh) fun x hx => ⟨hm x hx, trivial⟩

private theorem continuous_comp_prod_right {α β γ δ : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [TopologicalSpace γ] [TopologicalSpace δ]
    {s : Set α} {f : β → α → γ} {g : δ → α} {h : δ → β}
    (hf : ContinuousOn (fun p : α × β => f p.2 p.1) (s ×ˢ Set.univ))
    (hg : Continuous g) (hh : Continuous h)
    (hm : ∀ x : δ, g x ∈ s) :
    Continuous fun x : δ => f (h x) (g x) :=
  hf.comp_continuous (hg.prodMk hh) fun x => ⟨hm x, trivial⟩

public theorem continuous_weylMPlus_phase (α coupling : ℝ) {z : ℂ} (hz : 0 < z.im) :
    Continuous fun x : ℝ => weylMPlus α coupling x z :=
  continuous_slice_right (f := weylMPlus α coupling) (continuousOn_weylMPlus_joint α coupling) hz

public theorem continuous_weylMMinus_phase (α coupling : ℝ) {z : ℂ} (hz : 0 < z.im) :
    Continuous fun x : ℝ => weylMMinus α coupling x z :=
  continuous_slice_right (f := weylMMinus α coupling) (continuousOn_weylMMinus_joint α coupling) hz

public theorem continuous_greenDiag_phase (α coupling : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    Continuous fun x : ℝ => greenDiag α coupling x z :=
  continuous_slice_right (f := greenDiag α coupling) (continuousOn_greenDiag_joint α coupling) hz

public theorem continuous_deriv_weylMPlus_phase (α coupling : ℝ) {z : ℂ} (hz : 0 < z.im) :
    Continuous fun x : ℝ => deriv (weylMPlus α coupling x) z :=
  continuous_slice_right (f := fun x w => deriv (weylMPlus α coupling x) w)
    (continuousOn_deriv_weylMPlus_joint α coupling) hz

/-- **Pointwise Kotani identity:**
`‖m_+(z, x)‖² = Im m_+(z, x) / (Im m_+(z, x + α) + z.im)` for `z ∈ ℍ`. -/
public theorem norm_sq_weylMPlus_eq (α coupling x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    ‖weylMPlus α coupling x z‖ ^ 2 =
      (weylMPlus α coupling x z).im / ((weylMPlus α coupling (x + α) z).im + z.im) := by
  have hric := congrArg Complex.im (weylMPlus_riccati α coupling x hz)
  simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.inv_im,
    Complex.normSq_eq_norm_sq, neg_div] at hric
  have hpos1 : 0 < (weylMPlus α coupling (x + α) z).im + z.im :=
    add_pos (weylMPlus_im_pos α coupling (x + α) hz) hz
  have hpos2 : 0 < ‖weylMPlus α coupling x z‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (weylMPlus_ne_zero α coupling x hz))
  rw [eq_div_iff hpos1.ne']
  have h2 : (weylMPlus α coupling x z).im / ‖weylMPlus α coupling x z‖ ^ 2 =
      (weylMPlus α coupling (x + α) z).im + z.im := by linarith only [hric]
  have h3 := congrArg (· * ‖weylMPlus α coupling x z‖ ^ 2) h2
  rw [div_mul_cancel₀ _ hpos2.ne'] at h3
  linarith only [h3]

/-- **5-line Kotani miracle formula:** for every `z ∈ ℍ`,
`-2 ∫₀¹ log ‖m_+(z, x)‖ dx = ∫₀¹ log (1 + z.im / Im m_+(z, x)) dx`. -/
public theorem neg_two_mul_integral_log_norm_weylMPlus (α coupling : ℝ) {z : ℂ} (hz : 0 < z.im) :
    -2 * (∫ x in (0 : ℝ)..1, Real.log ‖weylMPlus α coupling x z‖) =
      ∫ x in (0 : ℝ)..1, Real.log (1 + z.im / (weylMPlus α coupling x z).im) := by
  have hcont_m := continuous_weylMPlus_phase α coupling hz
  have hcont_im : Continuous fun x : ℝ => (weylMPlus α coupling x z).im :=
    Complex.continuous_im.comp hcont_m
  have hcont_log_im : Continuous fun x : ℝ => Real.log (weylMPlus α coupling x z).im :=
    hcont_im.log fun x => (weylMPlus_im_pos α coupling x hz).ne'
  have hcont_log_im_y : Continuous fun x : ℝ =>
      Real.log ((weylMPlus α coupling x z).im + z.im) :=
    (hcont_im.add continuous_const).log fun x =>
      (add_pos (weylMPlus_im_pos α coupling x hz) hz).ne'
  have hper_log_im : Function.Periodic
      (fun x : ℝ => Real.log ((weylMPlus α coupling x z).im + z.im)) 1 := fun x => by
    simp [weylMPlus_phase_add_one]
  have hshift : (∫ x in (0 : ℝ)..1, Real.log ((weylMPlus α coupling (x + α) z).im + z.im)) =
      ∫ x in (0 : ℝ)..1, Real.log ((weylMPlus α coupling x z).im + z.im) := by
    rw [intervalIntegral.integral_comp_add_right
      (fun x : ℝ => Real.log ((weylMPlus α coupling x z).im + z.im)) α, zero_add, add_comm 1 α]
    simpa using hper_log_im.intervalIntegral_add_eq α 0
  have hpt : ∀ x : ℝ, 2 * Real.log ‖weylMPlus α coupling x z‖ =
      Real.log (weylMPlus α coupling x z).im -
        Real.log ((weylMPlus α coupling (x + α) z).im + z.im) := by
    intro x
    have h1 := congrArg Real.log (norm_sq_weylMPlus_eq α coupling x hz)
    rw [Real.log_pow, Real.log_div (weylMPlus_im_pos α coupling x hz).ne'
      (add_pos (weylMPlus_im_pos α coupling (x + α) hz) hz).ne'] at h1
    simpa using h1
  have hpt2 : ∀ x : ℝ, Real.log (1 + z.im / (weylMPlus α coupling x z).im) =
      Real.log ((weylMPlus α coupling x z).im + z.im) -
        Real.log (weylMPlus α coupling x z).im := by
    intro x
    have hv := weylMPlus_im_pos α coupling x hz
    have hrew : 1 + z.im / (weylMPlus α coupling x z).im =
        ((weylMPlus α coupling x z).im + z.im) / (weylMPlus α coupling x z).im := by
      field_simp [hv.ne']
    rw [hrew, Real.log_div (add_pos hv hz).ne' hv.ne']
  have hint_shift : IntervalIntegrable
      (fun x : ℝ => Real.log ((weylMPlus α coupling (x + α) z).im + z.im)) volume 0 1 :=
    (hcont_log_im_y.comp (continuous_id.add continuous_const)).intervalIntegrable 0 1
  calc -2 * (∫ x in (0 : ℝ)..1, Real.log ‖weylMPlus α coupling x z‖)
      = -(∫ x in (0 : ℝ)..1, 2 * Real.log ‖weylMPlus α coupling x z‖) := by
        rw [intervalIntegral.integral_const_mul]; ring
    _ = -(∫ x in (0 : ℝ)..1,
          (Real.log (weylMPlus α coupling x z).im -
            Real.log ((weylMPlus α coupling (x + α) z).im + z.im))) := by
        congr 1; exact intervalIntegral.integral_congr fun x _ => hpt x
    _ = (∫ x in (0 : ℝ)..1, Real.log ((weylMPlus α coupling (x + α) z).im + z.im)) -
        (∫ x in (0 : ℝ)..1, Real.log (weylMPlus α coupling x z).im) := by
        rw [intervalIntegral.integral_sub (hcont_log_im.intervalIntegrable 0 1) hint_shift]; ring
    _ = (∫ x in (0 : ℝ)..1, Real.log ((weylMPlus α coupling x z).im + z.im)) -
        (∫ x in (0 : ℝ)..1, Real.log (weylMPlus α coupling x z).im) := by rw [hshift]
    _ = ∫ x in (0 : ℝ)..1,
          (Real.log ((weylMPlus α coupling x z).im + z.im) -
            Real.log (weylMPlus α coupling x z).im) :=
        (intervalIntegral.integral_sub (hcont_log_im_y.intervalIntegrable 0 1)
          (hcont_log_im.intervalIntegrable 0 1)).symm
    _ = ∫ x in (0 : ℝ)..1, Real.log (1 + z.im / (weylMPlus α coupling x z).im) :=
        intervalIntegral.integral_congr fun x _ => (hpt2 x).symm

/-- **Floquet exponent** `w(z) := -∫₀¹ log(m_+(z, x)) dx` on `ℍ`. -/
public noncomputable def floquetExponent (α coupling : ℝ) (z : ℂ) : ℂ :=
  -(∫ x in (0 : ℝ)..1, Complex.log (weylMPlus α coupling x z))

/-- Real part of `w(z)`: `Re w(z) = -∫₀¹ log ‖m_+(z, x)‖ dx = (1/2) ∫₀¹ log(1 + y / Im m_+) dx`. -/
public theorem floquetExponent_re (α coupling : ℝ) {z : ℂ} (hz : 0 < z.im) :
    (floquetExponent α coupling z).re =
      -(∫ x in (0 : ℝ)..1, Real.log ‖weylMPlus α coupling x z‖) := by
  unfold floquetExponent
  have hcont : Continuous fun x : ℝ => Complex.log (weylMPlus α coupling x z) :=
    Continuous.clog (continuous_weylMPlus_phase α coupling hz) fun x =>
      Or.inr (weylMPlus_im_pos α coupling x hz).ne'
  rw [Complex.neg_re, ← Complex.reCLM_apply,
    ← Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 1)]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp [Complex.log_re]

public theorem floquetExponent_re_eq_half_integral (α coupling : ℝ) {z : ℂ} (hz : 0 < z.im) :
    (floquetExponent α coupling z).re =
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, Real.log (1 + z.im / (weylMPlus α coupling x z).im) := by
  rw [floquetExponent_re α coupling hz]
  linarith only [neg_two_mul_integral_log_norm_weylMPlus α coupling hz]

private theorem hasDerivAt_integral_log_weylMPlus (α coupling : ℝ) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun w : ℂ => ∫ x in (0 : ℝ)..1, Complex.log (weylMPlus α coupling x w))
      (∫ x in (0 : ℝ)..1, deriv (weylMPlus α coupling x) z / weylMPlus α coupling x z) z := by
  set r : ℝ := z.im / 4
  have hr : 0 < r := by positivity
  have hball_sub : Metric.closedBall z r ⊆ {w : ℂ | 0 < w.im} := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have him : |w.im - z.im| ≤ r := (Complex.abs_im_le_norm (w - z)).trans hw
    have hlo : -r ≤ w.im - z.im := (abs_le.mp him).1
    have hrdef : r = z.im / 4 := rfl
    change 0 < w.im
    linarith only [hlo, hrdef, hz]
  have hcont_df : ContinuousOn (fun p : ℂ × ℝ =>
      deriv (weylMPlus α coupling p.2) p.1 / weylMPlus α coupling p.2 p.1)
      (Metric.closedBall z r ×ˢ Set.Icc 0 1) := by
    have hsub : Metric.closedBall z r ×ˢ Set.Icc (0 : ℝ) 1 ⊆ {w : ℂ | 0 < w.im} ×ˢ Set.univ :=
      Set.prod_mono hball_sub (Set.subset_univ _)
    exact ((continuousOn_deriv_weylMPlus_joint α coupling).mono hsub).div
      ((continuousOn_weylMPlus_joint α coupling).mono hsub) fun p hp =>
        weylMPlus_ne_zero α coupling p.2 (hball_sub hp.1)
  have hcpt : IsCompact (Metric.closedBall z r ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_closedBall z r).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hcont_df
  have hlog_int : ∀ w : ℂ, 0 < w.im →
      IntervalIntegrable (fun x : ℝ => Complex.log (weylMPlus α coupling x w)) volume 0 1 := by
    intro w hw
    exact (Continuous.clog (continuous_weylMPlus_phase α coupling hw) fun x =>
      Or.inr (weylMPlus_im_pos α coupling x hw).ne').intervalIntegrable 0 1
  have hq_int : IntervalIntegrable
      (fun x : ℝ => deriv (weylMPlus α coupling x) z / weylMPlus α coupling x z) volume 0 1 :=
    ((continuous_deriv_weylMPlus_phase α coupling hz).div
      (continuous_weylMPlus_phase α coupling hz) fun x =>
        weylMPlus_ne_zero α coupling x hz).intervalIntegrable 0 1
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w x => Complex.log (weylMPlus α coupling x w))
    (F' := fun w x => deriv (weylMPlus α coupling x) w / weylMPlus α coupling x w)
    (bound := fun _ => C) (Metric.ball_mem_nhds z hr) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [Metric.ball_mem_nhds z hr] with w hw
    rw [Set.uIoc_of_le zero_le_one]
    exact (hlog_int w (hball_sub (Metric.ball_subset_closedBall hw))).aestronglyMeasurable
  · exact hlog_int z hz
  · rw [Set.uIoc_of_le zero_le_one]
    exact hq_int.aestronglyMeasurable
  · filter_upwards with x hx w hw
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le zero_le_one] at hx; exact Set.Ioc_subset_Icc_self hx
    exact hC (w, x) ⟨Metric.ball_subset_closedBall hw, hxIcc⟩
  · exact intervalIntegrable_const
  · filter_upwards with x _ w hw
    have hw_im : 0 < w.im := hball_sub (Metric.ball_subset_closedBall hw)
    have hm_d : HasDerivAt (weylMPlus α coupling x) (deriv (weylMPlus α coupling x) w) w :=
      ((differentiableOn_weylMPlus α coupling x).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw_im)).hasDerivAt
    have hlog_d := hm_d.clog (Or.inr (weylMPlus_im_pos α coupling x hw_im).ne')
    exact hlog_d

/-- **8-line exact Floquet derivative identity:**
for every `z ∈ ℍ`, `HasDerivAt (floquetExponent α coupling) (-∫₀¹ G_{0,0}(z, x) dx) z`. -/
public theorem hasDerivAt_floquetExponent (α coupling : ℝ) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (floquetExponent α coupling)
      (-(∫ x in (0 : ℝ)..1, greenDiag α coupling x z)) z := by
  have hdiff_int := hasDerivAt_integral_log_weylMPlus α coupling hz
  set F : ℝ → ℂ := fun x =>
    deriv (weylMPlus α coupling x) z * weylMMinus α coupling (x + α) z /
      (1 - weylMPlus α coupling x z * weylMMinus α coupling (x + α) z)
  have hden_ne : ∀ x : ℝ, 1 - weylMPlus α coupling x z * weylMMinus α coupling (x + α) z ≠ 0 := by
    intro x h0
    have hG := greenDiag_inv_shift_eq_plus α coupling x hz
    have hm_ne := weylMPlus_ne_zero α coupling x hz
    have hG0 : (greenDiag α coupling (x + α) z)⁻¹ = 0 := by
      rw [hG]; field_simp [hm_ne]; linear_combination h0
    have hG_ne : greenDiag α coupling (x + α) z ≠ 0 := by
      intro h; have hi := greenDiag_im_pos α coupling (x + α) hz; rw [h, Complex.zero_im] at hi
      exact lt_irrefl 0 hi
    exact inv_ne_zero hG_ne hG0
  have hcob : ∀ x : ℝ,
      F (x + α) - F x - deriv (weylMPlus α coupling x) z / weylMPlus α coupling x z =
        -greenDiag α coupling (x + α) z := by
    intro x
    have hric_deriv :
        deriv (weylMPlus α coupling (x + α)) z -
          deriv (weylMPlus α coupling x) z / weylMPlus α coupling x z ^ 2 = -1 := by
      have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
      have heq :
          (fun w : ℂ => weylMPlus α coupling (x + α) w + (weylMPlus α coupling x w)⁻¹) =ᶠ[𝓝 z]
          fun w : ℂ => (almostMathieuPotential α coupling x 1 : ℂ) - w := by
        filter_upwards [hopen.mem_nhds hz] with w hw
        exact weylMPlus_riccati α coupling x hw
      have h1 := ((differentiableOn_weylMPlus α coupling (x + α)).differentiableAt
        (hopen.mem_nhds hz)).hasDerivAt
      have h2 := ((differentiableOn_weylMPlus α coupling x).differentiableAt
        (hopen.mem_nhds hz)).hasDerivAt.inv (weylMPlus_ne_zero α coupling x hz)
      have hd_lhs := h1.fun_add h2
      have hd_rhs := (hasDerivAt_const z (almostMathieuPotential α coupling x 1 : ℂ)).fun_sub
        (hasDerivAt_id z)
      have h := (hd_lhs.congr_of_eventuallyEq heq.symm).unique hd_rhs
      rw [neg_div] at h
      linear_combination h
    have hG1 : greenDiag α coupling (x + α) z =
        weylMPlus α coupling x z /
          (1 - weylMPlus α coupling x z * weylMMinus α coupling (x + α) z) := by
      have h := greenDiag_inv_shift_eq_plus α coupling x hz
      have hm_ne := weylMPlus_ne_zero α coupling x hz
      have hinv : (greenDiag α coupling (x + α) z)⁻¹ =
          (1 - weylMPlus α coupling x z * weylMMinus α coupling (x + α) z) /
            weylMPlus α coupling x z := by
        rw [h]; field_simp [hm_ne]
      rw [← inv_inv (greenDiag α coupling (x + α) z), hinv, inv_div]
    have hG2 : greenDiag α coupling (x + α) z =
        weylMMinus α coupling (x + 2 * α) z /
          (1 - weylMPlus α coupling (x + α) z * weylMMinus α coupling (x + 2 * α) z) := by
      have h := greenDiag_inv_shift_eq_minus α coupling x hz
      have hm_ne := weylMMinus_ne_zero α coupling (x + 2 * α) hz
      have hinv : (greenDiag α coupling (x + α) z)⁻¹ =
          (1 - weylMPlus α coupling (x + α) z * weylMMinus α coupling (x + 2 * α) z) /
            weylMMinus α coupling (x + 2 * α) z := by
        rw [h]; field_simp [hm_ne]
      rw [← inv_inv (greenDiag α coupling (x + α) z), hinv, inv_div]
    have hmul := congrArg (· * greenDiag α coupling (x + α) z) hric_deriv
    rw [sub_mul, neg_one_mul] at hmul
    have h2a : x + α + α = x + 2 * α := by ring
    dsimp only [F]
    rw [h2a]
    have hterm1 : deriv (weylMPlus α coupling (x + α)) z * greenDiag α coupling (x + α) z =
        deriv (weylMPlus α coupling (x + α)) z * weylMMinus α coupling (x + 2 * α) z /
          (1 - weylMPlus α coupling (x + α) z * weylMMinus α coupling (x + 2 * α) z) := by
      rw [hG2]; ring
    have hterm2 : deriv (weylMPlus α coupling x) z / weylMPlus α coupling x z ^ 2 *
          greenDiag α coupling (x + α) z =
        deriv (weylMPlus α coupling x) z * weylMMinus α coupling (x + α) z /
          (1 - weylMPlus α coupling x z * weylMMinus α coupling (x + α) z) +
        deriv (weylMPlus α coupling x) z / weylMPlus α coupling x z := by
      rw [hG1]
      have hm_ne := weylMPlus_ne_zero α coupling x hz
      have hd_ne := hden_ne x
      field_simp [hm_ne, hd_ne]
      ring
    rw [hterm1, hterm2] at hmul
    linear_combination hmul
  have hcont_F : Continuous F := by
    have hd := continuous_deriv_weylMPlus_phase α coupling hz
    have hmp := continuous_weylMPlus_phase α coupling hz
    have hmm : Continuous fun x : ℝ => weylMMinus α coupling (x + α) z :=
      (continuous_weylMMinus_phase α coupling hz).comp
        (continuous_id.add (continuous_const (y := α)))
    exact (hd.mul hmm).div (continuous_const.sub (hmp.mul hmm)) hden_ne
  have hper_F : Function.Periodic F 1 := fun x => by
    dsimp only [F]
    have h1 : x + 1 + α = (x + α) + 1 := by ring
    have h2 : deriv (weylMPlus α coupling (x + 1)) z = deriv (weylMPlus α coupling x) z := by
      congr 1; funext w; exact weylMPlus_phase_add_one α coupling x w
    rw [h1, h2, weylMPlus_phase_add_one, weylMMinus_phase_add_one]
  have hF_shift : (∫ x in (0 : ℝ)..1, F (x + α)) = ∫ x in (0 : ℝ)..1, F x := by
    rw [intervalIntegral.integral_comp_add_right F α, zero_add, add_comm 1 α]
    simpa using hper_F.intervalIntegral_add_eq α 0
  have hper_G : Function.Periodic (fun x : ℝ => greenDiag α coupling x z) 1 := fun x =>
    greenDiag_phase_add_one α coupling x z
  have hG_shift : (∫ x in (0 : ℝ)..1, greenDiag α coupling (x + α) z) =
      ∫ x in (0 : ℝ)..1, greenDiag α coupling x z := by
    rw [intervalIntegral.integral_comp_add_right (fun x : ℝ => greenDiag α coupling x z) α,
      zero_add, add_comm 1 α]
    simpa using hper_G.intervalIntegral_add_eq α 0
  have hcont_q : Continuous fun x : ℝ =>
      deriv (weylMPlus α coupling x) z / weylMPlus α coupling x z :=
    (continuous_deriv_weylMPlus_phase α coupling hz).div
      (continuous_weylMPlus_phase α coupling hz) fun x => weylMPlus_ne_zero α coupling x hz
  have hcont_F_shift : Continuous fun x : ℝ => F (x + α) :=
    hcont_F.comp (continuous_id.add continuous_const)
  have hcont_F_diff : Continuous fun x : ℝ => F (x + α) - F x :=
    hcont_F_shift.sub hcont_F
  have hint_eq : -(∫ x in (0 : ℝ)..1, deriv (weylMPlus α coupling x) z / weylMPlus α coupling x z) =
      -(∫ x in (0 : ℝ)..1, greenDiag α coupling x z) := by
    have h1 := intervalIntegral.integral_congr (a := (0 : ℝ)) (b := 1) (μ := volume) fun x _ =>
      hcob x
    rw [intervalIntegral.integral_sub (hcont_F_diff.intervalIntegrable 0 1)
        (hcont_q.intervalIntegrable 0 1),
      intervalIntegral.integral_sub (hcont_F_shift.intervalIntegrable 0 1)
        (hcont_F.intervalIntegrable 0 1),
      hF_shift, sub_self, zero_sub, intervalIntegral.integral_neg, hG_shift] at h1
    exact h1
  rw [← hint_eq]
  exact hdiff_int.neg

end ComplexLyapunovAndFloquet


/-! ## Section 2b: Complex Cocycle Diagonalization and `L_ℂ(z) = Re w(z)` -/

section ComplexCocycleAndLyapunov

/-- Complex almost Mathieu one-step transfer matrix `A_n(z) = [[z - V_n(x), -1], [1, 0]]`. -/
public noncomputable def complexTransferMatrix (α coupling x : ℝ) (z : ℂ) (n : ℤ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![z - (almostMathieuPotential α coupling x n : ℂ), -1], ![1, 0]]

/-- `N`-step complex transfer cocycle `A_z^{(N)}(x) = A_{N-1}(x, z) ⋯ A_0(x, z)`. -/
public noncomputable def complexCocycle (α coupling x : ℝ) (z : ℂ) :
    ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | n + 1 => complexTransferMatrix α coupling x z n * complexCocycle α coupling x z n

@[simp] public theorem complexCocycle_zero (α coupling x : ℝ) (z : ℂ) :
    complexCocycle α coupling x z 0 = 1 := rfl

public theorem complexCocycle_succ (α coupling x : ℝ) (z : ℂ) (n : ℕ) :
    complexCocycle α coupling x z (n + 1) =
      complexTransferMatrix α coupling x z n * complexCocycle α coupling x z n := rfl

public theorem det_complexTransferMatrix (α coupling x : ℝ) (z : ℂ) (n : ℤ) :
    (complexTransferMatrix α coupling x z n).det = 1 := by
  simp [complexTransferMatrix, Matrix.det_fin_two]

public theorem det_complexCocycle (α coupling x : ℝ) (z : ℂ) (n : ℕ) :
    (complexCocycle α coupling x z n).det = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [complexCocycle_succ, Matrix.det_mul, det_complexTransferMatrix, ih, one_mul]

public theorem complexTransferMatrix_add_int (α coupling x : ℝ) (z : ℂ) (n k : ℤ) :
    complexTransferMatrix α coupling x z (n + k) =
      complexTransferMatrix α coupling (x + k * α) z n := by
  have h : x + ((n + k : ℤ) : ℝ) * α = x + k * α + (n : ℝ) * α := by push_cast; ring
  simp only [complexTransferMatrix, almostMathieuPotential, h]

public theorem complexTransferMatrix_add_one (α coupling x : ℝ) (z : ℂ) (n : ℤ) :
    complexTransferMatrix α coupling (x + 1) z n =
      complexTransferMatrix α coupling x z n := by
  have h : Real.cos (2 * Real.pi * (x + 1 + (n : ℝ) * α)) =
      Real.cos (2 * Real.pi * (x + (n : ℝ) * α)) := by
    rw [show 2 * Real.pi * (x + 1 + (n : ℝ) * α) = 2 * Real.pi * (x + (n : ℝ) * α) + 2 * Real.pi
      by ring, Real.cos_add_two_pi]
  simp only [complexTransferMatrix, almostMathieuPotential, h]

public theorem complexCocycle_add (α coupling x : ℝ) (z : ℂ) (m n : ℕ) :
    complexCocycle α coupling x z (m + n) =
      complexCocycle α coupling (x + m * α) z n * complexCocycle α coupling x z m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, complexCocycle_succ, ih, complexCocycle_succ, ← mul_assoc]
    congr 2
    have h := complexTransferMatrix_add_int α coupling x z (n : ℤ) (m : ℤ)
    push_cast at h ⊢
    rw [add_comm (m : ℤ) (n : ℤ)]
    exact h

public theorem complexCocycle_add_one (α coupling x : ℝ) (z : ℂ) (n : ℕ) :
    complexCocycle α coupling (x + 1) z n = complexCocycle α coupling x z n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [complexCocycle_succ, complexCocycle_succ, ih, complexTransferMatrix_add_one]

public theorem complexCocycle_ofReal (α coupling x E : ℝ) (n : ℕ) :
    complexCocycle α coupling x (E : ℂ) n =
      Complex.ofRealHom.mapMatrix (almostMathieuCocycle α coupling x E n) := by
  induction n with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp [almostMathieuCocycle, complexCocycle]
  | succ n ih =>
    rw [complexCocycle_succ, almostMathieuCocycle_succ, map_mul, ← ih]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [complexTransferMatrix, almostMathieuTransferMatrix]

public theorem norm_mapMatrix_ofReal (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖Complex.ofRealHom.mapMatrix A‖ = ‖A‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.norm_real]

/-- Every complex `2 × 2` matrix with determinant `1` has Frobenius norm at least `1`. -/
public theorem one_le_norm_of_det_eq_one_complex {A : Matrix (Fin 2) (Fin 2) ℂ} (h : A.det = 1) :
    1 ≤ ‖A‖ := by
  rw [Matrix.frobenius_norm_def]
  apply Real.one_le_rpow _ (by norm_num)
  have h1 : (1 : ℝ) ≤ ‖A 0 0 * A 1 1 - A 0 1 * A 1 0‖ := by
    rw [← Matrix.det_fin_two, h, norm_one]
  have h2 : ‖A 0 0 * A 1 1 - A 0 1 * A 1 0‖ ≤ ‖A 0 0‖ * ‖A 1 1‖ + ‖A 0 1‖ * ‖A 1 0‖ := by
    calc ‖A 0 0 * A 1 1 - A 0 1 * A 1 0‖
        ≤ ‖A 0 0 * A 1 1‖ + ‖A 0 1 * A 1 0‖ := norm_sub_le _ _
      _ = ‖A 0 0‖ * ‖A 1 1‖ + ‖A 0 1‖ * ‖A 1 0‖ := by rw [norm_mul, norm_mul]
  simp only [Fin.sum_univ_two, Real.rpow_two]
  nlinarith [sq_nonneg (‖A 0 0‖ - ‖A 1 1‖), sq_nonneg (‖A 0 1‖ - ‖A 1 0‖)]

public theorem one_le_norm_complexCocycle (α coupling x : ℝ) (z : ℂ) (n : ℕ) :
    1 ≤ ‖complexCocycle α coupling x z n‖ :=
  one_le_norm_of_det_eq_one_complex (det_complexCocycle α coupling x z n)

public theorem continuous_complexCocycle_joint (α coupling : ℝ) (n : ℕ) :
    Continuous fun p : ℂ × ℝ => complexCocycle α coupling p.2 p.1 n := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hstep : Continuous fun p : ℂ × ℝ => complexTransferMatrix α coupling p.2 p.1 n := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      fin_cases i <;> fin_cases j <;>
        simp only [complexTransferMatrix, almostMathieuPotential, Fin.zero_eta, Fin.isValue,
          Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] <;>
        fun_prop
    exact hstep.mul ih

public theorem continuous_log_norm_complexCocycle_joint (α coupling : ℝ) (n : ℕ) :
    Continuous fun p : ℂ × ℝ => Real.log ‖complexCocycle α coupling p.2 p.1 n‖ :=
  ((continuous_complexCocycle_joint α coupling n).norm).log fun p =>
    (zero_lt_one.trans_le (one_le_norm_complexCocycle α coupling p.2 p.1 n)).ne'

/-- Complex finite-volume Lyapunov sum `∫₀¹ log ‖A_z^{(N)}(x)‖ dx`. -/
public noncomputable def complexLyapunovSum (α coupling : ℝ) (z : ℂ) (N : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, Real.log ‖complexCocycle α coupling x z N‖

/-- Complex Lyapunov exponent `L_ℂ(z) = inf_{N ≥ 1} (1/N) ∫₀¹ log ‖A_z^{(N)}(x)‖ dx`. -/
public noncomputable def complexLyapunovExponent (α coupling : ℝ) (z : ℂ) : ℝ :=
  sInf ((fun N : ℕ => complexLyapunovSum α coupling z N / N) '' Set.Ici 1)

public theorem complexLyapunovSum_nonneg (α coupling : ℝ) (z : ℂ) (N : ℕ) :
    0 ≤ complexLyapunovSum α coupling z N :=
  intervalIntegral.integral_nonneg zero_le_one fun x _ =>
    Real.log_nonneg (one_le_norm_complexCocycle α coupling x z N)

public theorem complexLyapunovSum_ofReal (α coupling E : ℝ) (N : ℕ) :
    complexLyapunovSum α coupling (E : ℂ) N = lyapunovSum α coupling E N := by
  unfold complexLyapunovSum lyapunovSum
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [complexCocycle_ofReal, norm_mapMatrix_ofReal]

public theorem complexLyapunovExponent_ofReal (α coupling E : ℝ) :
    complexLyapunovExponent α coupling (E : ℂ) = lyapunovExponent α coupling E := by
  unfold complexLyapunovExponent lyapunovExponent
  simp_rw [complexLyapunovSum_ofReal]

public theorem continuous_complexLyapunovSum (α coupling : ℝ) (N : ℕ) :
    Continuous fun z : ℂ => complexLyapunovSum α coupling z N := by
  rw [continuous_iff_continuousAt]
  intro z
  have hcont := continuous_log_norm_complexCocycle_joint α coupling N
  have hcpt : IsCompact (Metric.closedBall z 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_closedBall z 1).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn hcont.continuousOn
  refine intervalIntegral.continuousAt_of_dominated_interval
    (F := fun w x => Real.log ‖complexCocycle α coupling x w N‖) (bound := fun _ => C) ?_ ?_ ?_ ?_
  · filter_upwards [Metric.ball_mem_nhds z zero_lt_one] with w _
    exact (continuous_slice_right_univ
      (f := fun x u => Real.log ‖complexCocycle α coupling x u N‖) hcont w).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds z zero_lt_one] with w hw
    filter_upwards with x hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    exact hC (w, x) ⟨Metric.ball_subset_closedBall hw, Set.Ioc_subset_Icc_self hx⟩
  · exact intervalIntegrable_const
  · filter_upwards with x _
    have hp : Continuous fun w : ℂ => (w, x) := continuous_id.prodMk continuous_const
    exact (hcont.comp hp).continuousAt

public theorem subadditive_complexLyapunovSum (α coupling : ℝ) (z : ℂ) :
    Subadditive (complexLyapunovSum α coupling z) := by
  intro m n
  have hcont : ∀ k : ℕ, Continuous fun x : ℝ => Real.log ‖complexCocycle α coupling x z k‖ :=
    fun k => continuous_slice_right_univ
      (f := fun x u => Real.log ‖complexCocycle α coupling x u k‖)
      (continuous_log_norm_complexCocycle_joint α coupling k) z
  have hper : Function.Periodic (fun x : ℝ => Real.log ‖complexCocycle α coupling x z n‖) 1 :=
    fun x => by simp [complexCocycle_add_one]
  have hshift : (∫ x in (0 : ℝ)..1, Real.log ‖complexCocycle α coupling (x + m * α) z n‖) =
      complexLyapunovSum α coupling z n := by
    rw [intervalIntegral.integral_comp_add_right
      (fun x : ℝ => Real.log ‖complexCocycle α coupling x z n‖) (m * α), zero_add,
      add_comm 1 (m * α)]
    simpa [complexLyapunovSum] using hper.intervalIntegral_add_eq (m * α) 0
  have hle : ∀ x : ℝ, Real.log ‖complexCocycle α coupling x z (m + n)‖ ≤
      Real.log ‖complexCocycle α coupling (x + m * α) z n‖ +
        Real.log ‖complexCocycle α coupling x z m‖ := by
    intro x
    have h1 := one_le_norm_complexCocycle α coupling (x + m * α) z n
    have h2 := one_le_norm_complexCocycle α coupling x z m
    rw [complexCocycle_add, ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (zero_lt_one.trans_le (one_le_norm_of_det_eq_one_complex (by
      rw [Matrix.det_mul, det_complexCocycle, det_complexCocycle, one_mul]))) (norm_mul_le _ _)
  have hI1 : IntervalIntegrable
      (fun x : ℝ => Real.log ‖complexCocycle α coupling (x + m * α) z n‖) volume 0 1 :=
    ((hcont n).comp (continuous_id.add (continuous_const (y := (m : ℝ) * α)))).intervalIntegrable
      0 1
  have hI2 : IntervalIntegrable
      (fun x : ℝ => Real.log ‖complexCocycle α coupling x z m‖) volume 0 1 :=
    (hcont m).intervalIntegrable 0 1
  have hint := intervalIntegral.integral_mono_on zero_le_one
    ((hcont (m + n)).intervalIntegrable 0 1) (hI1.add hI2) fun x _ => hle x
  rw [intervalIntegral.integral_add hI1 hI2, hshift] at hint
  simpa [complexLyapunovSum, add_comm] using hint

public theorem bddBelow_complexLyapunovSum_div (α coupling : ℝ) (z : ℂ) :
    BddBelow (Set.range fun N : ℕ => complexLyapunovSum α coupling z N / N) :=
  ⟨0, by
    rintro _ ⟨N, rfl⟩
    exact div_nonneg (complexLyapunovSum_nonneg α coupling z N) (Nat.cast_nonneg N)⟩

public theorem tendsto_complexLyapunovSum_div (α coupling : ℝ) (z : ℂ) :
    Tendsto (fun N : ℕ => complexLyapunovSum α coupling z N / N) atTop
      (𝓝 (complexLyapunovExponent α coupling z)) := by
  have h := (subadditive_complexLyapunovSum α coupling z).tendsto_lim
    (bddBelow_complexLyapunovSum_div α coupling z)
  rwa [Subadditive.lim] at h

public theorem complexLyapunovExponent_nonneg (α coupling : ℝ) (z : ℂ) :
    0 ≤ complexLyapunovExponent α coupling z := by
  apply le_csInf
  · exact ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩
  · rintro _ ⟨N, _, rfl⟩
    exact div_nonneg (complexLyapunovSum_nonneg α coupling z N) (Nat.cast_nonneg N)

public theorem complexLyapunovExponent_le_div (α coupling : ℝ) (z : ℂ) {N : ℕ} (hN : N ≠ 0) :
    complexLyapunovExponent α coupling z ≤ complexLyapunovSum α coupling z N / N := by
  have h := (subadditive_complexLyapunovSum α coupling z).lim_le_div
    (bddBelow_complexLyapunovSum_div α coupling z) hN
  rwa [Subadditive.lim] at h

/-- **10-line upper semicontinuity at zero:** if `L(E) = 0`, then `L_ℂ(z) → 0` as `z → E`. -/
public theorem tendsto_complexLyapunovExponent_zero_of_eq_zero (α coupling E : ℝ)
    (hL : lyapunovExponent α coupling E = 0) :
    Tendsto (complexLyapunovExponent α coupling) (𝓝 (E : ℂ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht := tendsto_complexLyapunovSum_div α coupling (E : ℂ)
  rw [complexLyapunovExponent_ofReal, hL] at ht
  have hev := (Metric.tendsto_atTop.mp ht (ε / 2) (half_pos hε))
  obtain ⟨N0, hN0⟩ := hev
  set N : ℕ := max N0 1
  have hN_ne : N ≠ 0 := by omega
  have hNE : complexLyapunovSum α coupling (E : ℂ) N / N < ε / 2 := by
    have h := hN0 N (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (complexLyapunovSum_nonneg _ _ _ _)
      (Nat.cast_nonneg _))] at h
    exact h
  have hcont : ContinuousAt (fun z : ℂ => complexLyapunovSum α coupling z N / N) (E : ℂ) :=
    ((continuous_complexLyapunovSum α coupling N).div_const (N : ℝ)).continuousAt
  filter_upwards [hcont.eventually (gt_mem_nhds (by linarith :
    complexLyapunovSum α coupling (E : ℂ) N / N < ε))] with z hz
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (complexLyapunovExponent_nonneg α coupling z)]
  exact lt_of_le_of_lt (complexLyapunovExponent_le_div α coupling z hN_ne) hz

/-- Complex diagonalizing matrix `P_z(x) = [[-m_+(z, x), -m_-(z, x + α)⁻¹], [1, 1]]` on `ℍ`. -/
private noncomputable def diagConjMat (α coupling x : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![-weylMPlus α coupling x z, -(weylMMinus α coupling (x + α) z)⁻¹], ![1, 1]]

private theorem det_diagConjMat (α coupling x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    (diagConjMat α coupling x z).det = (greenDiag α coupling x z)⁻¹ := by
  have h := greenDiag_inv_shift_eq_minus α coupling (x - α) hz
  have h1 : x - α + α = x := by ring
  have h2 : x - α + 2 * α = x + α := by ring
  rw [h1, h2] at h
  rw [h]
  simp only [diagConjMat, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private theorem complexTransferMatrix_mul_diagConjMat (α coupling x : ℝ) {z : ℂ} (hz : 0 < z.im) :
    complexTransferMatrix α coupling (x + α) z 0 * diagConjMat α coupling x z =
      diagConjMat α coupling (x + α) z *
        Matrix.diagonal ![-weylMPlus α coupling x z, -(weylMMinus α coupling (x + α) z)⁻¹] := by
  have hp := weylMPlus_riccati α coupling x hz
  have hm := weylMMinus_riccati α coupling x hz
  have hV : almostMathieuPotential α coupling (x + α) 0 =
      almostMathieuPotential α coupling x 1 := by
    simp only [almostMathieuPotential]; congr 2; push_cast; ring
  have h2a : x + α + α = x + 2 * α := by ring
  have hmp_ne := weylMPlus_ne_zero α coupling x hz
  have hmm_ne := weylMMinus_ne_zero α coupling (x + α) hz
  have h10 : ((1 : Fin 2) ≠ (0 : Fin 2)) := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [complexTransferMatrix, diagConjMat, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.diagonal_apply, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ↓reduceIte, Fin.zero_ne_one, h10, mul_zero, zero_add, add_zero, hV, h2a]
  · have h1 := congrArg (· * weylMPlus α coupling x z) hp
    rw [add_mul, inv_mul_cancel₀ hmp_ne] at h1
    linear_combination -h1
  · have h1 := congrArg (· * (weylMMinus α coupling (x + α) z)⁻¹) hm
    rw [add_mul, mul_inv_cancel₀ hmm_ne] at h1
    linear_combination -h1
  · ring
  · ring

private theorem complexCocycle_mul_diagConjMat (α coupling x : ℝ) {z : ℂ} (hz : 0 < z.im) (N : ℕ) :
    complexCocycle α coupling (x + α) z N * diagConjMat α coupling x z =
      diagConjMat α coupling (x + (N : ℝ) * α) z *
        Matrix.diagonal
          ![∏ k ∈ Finset.range N, (-weylMPlus α coupling (x + (k : ℝ) * α) z),
            ∏ k ∈ Finset.range N, (-(weylMMinus α coupling (x + ((k + 1 : ℕ) : ℝ) * α) z)⁻¹)] := by
  induction N with
  | zero =>
    have hdiag : Matrix.diagonal (![(1 : ℂ), 1]) = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
    simp [complexCocycle, hdiag]
  | succ N ih =>
    rw [complexCocycle_succ, mul_assoc, ih, ← mul_assoc]
    have hshift : complexTransferMatrix α coupling (x + α) z (N : ℤ) =
        complexTransferMatrix α coupling ((x + (N : ℝ) * α) + α) z 0 := by
      have h := complexTransferMatrix_add_int α coupling (x + α) z 0 (N : ℤ)
      rw [zero_add] at h
      rw [h]
      congr 1; push_cast; ring
    rw [hshift, complexTransferMatrix_mul_diagConjMat α coupling (x + (N : ℝ) * α) hz, mul_assoc]
    have hN1 : x + (N : ℝ) * α + α = x + ((N + 1 : ℕ) : ℝ) * α := by push_cast; ring
    rw [hN1]
    congr 1
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Finset.prod_range_succ, mul_comm]

/-- **Complex Lyapunov = Real Part of Floquet Exponent:**
for every `z ∈ ℍ`, `L_ℂ(z) = Re w(z) = (1/2) ∫₀¹ log(1 + z.im / Im m_+(z, x)) dx`. -/
public theorem complexLyapunovExponent_eq_re_floquetExponent (α coupling : ℝ) {z : ℂ}
    (hz : 0 < z.im) :
    complexLyapunovExponent α coupling z = (floquetExponent α coupling z).re := by
  -- Step 1: positive bounds `0 < m_z ≤ Im m_+(z, t) ≤ M_z` and `‖P_z(t)‖, ‖P_z(t)⁻¹‖ ≤ B_z` on `ℝ`.
  have hcont_im : Continuous fun t : ℝ => (weylMPlus α coupling t z).im :=
    Complex.continuous_im.comp (continuous_weylMPlus_phase α coupling hz)
  have hper_im : Function.Periodic (fun t : ℝ => (weylMPlus α coupling t z).im) 1 := fun t => by
    simp [weylMPlus_phase_add_one]
  obtain ⟨t_min, _, ht_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one)
    hcont_im.continuousOn
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    hcont_im.continuousOn
  set mz : ℝ := (weylMPlus α coupling t_min z).im
  set Mz : ℝ := (weylMPlus α coupling t_max z).im
  have hmz_pos : 0 < mz := weylMPlus_im_pos α coupling t_min hz
  have him_bounds : ∀ t : ℝ, mz ≤ (weylMPlus α coupling t z).im ∧
      (weylMPlus α coupling t z).im ≤ Mz := by
    intro t
    have hf : Int.fract t ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have heq : (weylMPlus α coupling t z).im = (weylMPlus α coupling (Int.fract t) z).im := by
      have hsub : t = Int.fract t + (⌊t⌋ : ℝ) * 1 := by rw [Int.fract]; ring
      conv_lhs => rw [hsub]
      exact hper_im.int_mul ⌊t⌋ (Int.fract t)
    rw [heq]
    exact ⟨ht_min hf, ht_max hf⟩
  have hmz_le_Mz : mz ≤ Mz := (him_bounds t_min).2
  have hMz_pos : 0 < Mz := hmz_pos.trans_le hmz_le_Mz
  have hratio_pos : 0 < Mz / mz := div_pos hMz_pos hmz_pos
  -- Step 2: uniform Frobenius bounds `‖P_z(t)‖ ≤ Bz`, `‖P_z(t)⁻¹‖ ≤ Bz` for all `t ∈ ℝ`.
  have hP_cont : Continuous fun t : ℝ => diagConjMat α coupling t z := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simp only [diagConjMat, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · exact (continuous_weylMPlus_phase α coupling hz).neg
    · exact ((continuous_weylMMinus_phase α coupling hz).comp
        (continuous_id.add (continuous_const (y := α)))).inv₀ (fun t =>
          weylMMinus_ne_zero α coupling (t + α) hz) |>.neg
    · exact continuous_const
    · exact continuous_const
  have hG_ne : ∀ t : ℝ, greenDiag α coupling t z ≠ 0 := fun t h0 => by
    have h := greenDiag_im_pos α coupling t hz; rw [h0, Complex.zero_im] at h; exact lt_irrefl 0 h
  have hP_inv_cont : Continuous fun t : ℝ => (diagConjMat α coupling t z)⁻¹ := by
    have hdet : ∀ t : ℝ, (diagConjMat α coupling t z).det = (greenDiag α coupling t z)⁻¹ :=
      fun t => det_diagConjMat α coupling t hz
    have hinv_eq : (fun t : ℝ => (diagConjMat α coupling t z)⁻¹) =
        fun t => greenDiag α coupling t z • (diagConjMat α coupling t z).adjugate := by
      funext t
      rw [Matrix.inv_def, hdet t, Ring.inverse_eq_inv', inv_inv]
    rw [hinv_eq]
    refine (continuous_greenDiag_phase α coupling hz.ne').smul ?_
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.adjugate_fin_two, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · exact (continuous_apply 1 |>.comp (continuous_apply 1 |>.comp hP_cont))
    · exact (continuous_apply 1 |>.comp (continuous_apply 0 |>.comp hP_cont)).neg
    · exact (continuous_apply 0 |>.comp (continuous_apply 1 |>.comp hP_cont)).neg
    · exact (continuous_apply 0 |>.comp (continuous_apply 0 |>.comp hP_cont))
  obtain ⟨B1, hB1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hP_cont.continuousOn
  obtain ⟨B2, hB2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hP_inv_cont.continuousOn
  set Bz : ℝ := max (max B1 B2) 1
  have hBz_ge : 1 ≤ Bz := le_max_right _ _
  have hBz_pos : 0 < Bz := zero_lt_one.trans_le hBz_ge
  have hP_per : Function.Periodic (fun t : ℝ => diagConjMat α coupling t z) 1 := fun t => by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [diagConjMat, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        weylMPlus_phase_add_one, show t + 1 + α = (t + α) + 1 by ring, weylMMinus_phase_add_one]
  have hP_bd : ∀ t : ℝ, ‖diagConjMat α coupling t z‖ ≤ Bz := by
    intro t
    have hf : Int.fract t ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have heq : diagConjMat α coupling t z = diagConjMat α coupling (Int.fract t) z := by
      have hsub : t = Int.fract t + (⌊t⌋ : ℝ) * 1 := by rw [Int.fract]; ring
      conv_lhs => rw [hsub]
      exact hP_per.int_mul ⌊t⌋ (Int.fract t)
    rw [heq]
    exact (hB1 _ hf).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hP_inv_bd : ∀ t : ℝ, ‖(diagConjMat α coupling t z)⁻¹‖ ≤ Bz := by
    intro t
    have hf : Int.fract t ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have heq : diagConjMat α coupling t z = diagConjMat α coupling (Int.fract t) z := by
      have hsub : t = Int.fract t + (⌊t⌋ : ℝ) * 1 := by rw [Int.fract]; ring
      conv_lhs => rw [hsub]
      exact hP_per.int_mul ⌊t⌋ (Int.fract t)
    rw [heq]
    exact (hB2 _ hf).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hP_unit : ∀ t : ℝ, IsUnit (diagConjMat α coupling t z).det := fun t => by
    rw [det_diagConjMat α coupling t hz]
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero (hG_ne t))
  -- Step 3: telescoping product bound `∏_{k=0}^{N-1} ‖m_+(z, t + k α)‖² ≤ Mz / mz` for ALL `t, N`.
  have hprod_le : ∀ (t : ℝ) (N : ℕ),
      (∏ k ∈ Finset.range N, ‖weylMPlus α coupling (t + (k : ℝ) * α) z‖) ^ 2 ≤ Mz / mz := by
    intro t N
    have htele : ∀ n : ℕ,
        (∏ k ∈ Finset.range n, ‖weylMPlus α coupling (t + (k : ℝ) * α) z‖) ^ 2 ≤
          (weylMPlus α coupling t z).im / (weylMPlus α coupling (t + (n : ℝ) * α) z).im := by
      intro n
      induction n with
      | zero => simp [div_self (weylMPlus_im_pos α coupling t hz).ne']
      | succ n ih =>
        rw [Finset.prod_range_succ, mul_pow]
        have hstep : ‖weylMPlus α coupling (t + (n : ℝ) * α) z‖ ^ 2 ≤
            (weylMPlus α coupling (t + (n : ℝ) * α) z).im /
              (weylMPlus α coupling (t + ((n + 1 : ℕ) : ℝ) * α) z).im := by
          rw [norm_sq_weylMPlus_eq α coupling (t + (n : ℝ) * α) hz]
          have h1 : t + (n : ℝ) * α + α = t + ((n + 1 : ℕ) : ℝ) * α := by push_cast; ring
          rw [h1]
          exact div_le_div_of_nonneg_left (weylMPlus_im_pos α coupling _ hz).le
            (weylMPlus_im_pos α coupling _ hz) (by linarith)
        have hmul := mul_le_mul ih hstep (sq_nonneg _)
          (div_nonneg (weylMPlus_im_pos α coupling t hz).le
            (weylMPlus_im_pos α coupling _ hz).le)
        refine hmul.trans_eq ?_
        have hne := (weylMPlus_im_pos α coupling (t + (n : ℝ) * α) hz).ne'
        field_simp [hne]
    exact (htele N).trans (div_le_div₀ hMz_pos.le (him_bounds t).2 hmz_pos (him_bounds _).1)
  -- Step 4: compare `(1/N) complexLyapunovSum α coupling z N` with `Re w(z)` up to `O(1/N)`.
  set Rz : ℝ := Real.sqrt (1 + (Mz / mz) ^ 2)
  have hRz_ge : 1 ≤ Rz := by
    rw [Real.one_le_sqrt]; nlinarith [sq_nonneg (Mz / mz)]
  set Cz : ℝ := 2 * Real.log Bz + Real.log Rz
  have hCz_nn : 0 ≤ Cz := by
    have h1 := Real.log_nonneg hBz_ge
    have h2 := Real.log_nonneg hRz_ge
    linarith
  have havg_bound : ∀ N : ℕ, 1 ≤ N →
      |complexLyapunovSum α coupling z N / N - (floquetExponent α coupling z).re| ≤ Cz / N := by
    intro N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hpt : ∀ x : ℝ,
        Real.log (Bz ^ 2)⁻¹ - ∑ k ∈ Finset.range N,
          Real.log ‖weylMMinus α coupling (x + ((k + 1 : ℕ) : ℝ) * α) z‖ ≤
          Real.log ‖complexCocycle α coupling (x + α) z N‖ ∧
        Real.log ‖complexCocycle α coupling (x + α) z N‖ ≤
          Real.log (Bz ^ 2 * Rz) - ∑ k ∈ Finset.range N,
            Real.log ‖weylMMinus α coupling (x + ((k + 1 : ℕ) : ℝ) * α) z‖ := by
      intro x
      set d1 : ℂ := ∏ k ∈ Finset.range N, (-weylMPlus α coupling (x + (k : ℝ) * α) z)
      set d2 : ℂ := ∏ k ∈ Finset.range N,
        (-(weylMMinus α coupling (x + ((k + 1 : ℕ) : ℝ) * α) z)⁻¹)
      set D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![d1, d2]
      have hd1_norm : ‖d1‖ = ∏ k ∈ Finset.range N, ‖weylMPlus α coupling (x + (k : ℝ) * α) z‖ := by
        simp [d1, norm_prod]
      have hd2_norm : ‖d2‖ =
          (∏ k ∈ Finset.range N, ‖weylMMinus α coupling (x + ((k + 1 : ℕ) : ℝ) * α) z‖)⁻¹ := by
        simp [d2, norm_prod, Finset.prod_inv_distrib]
      have hd2_pos : 0 < ‖d2‖ := by
        rw [hd2_norm, inv_pos]
        exact Finset.prod_pos fun k _ =>
          norm_pos_iff.mpr (weylMMinus_ne_zero α coupling _ hz)
      have hd1_sq : ‖d1‖ ^ 2 ≤ Mz / mz := by rw [hd1_norm]; exact hprod_le x N
      have hd2_inv_sq : ‖d2‖⁻¹ ^ 2 ≤ Mz / mz := by
        rw [hd2_norm, inv_inv]
        have heq : (∏ k ∈ Finset.range N,
            ‖weylMMinus α coupling (x + ((k + 1 : ℕ) : ℝ) * α) z‖) =
            ∏ j ∈ Finset.range N,
              ‖weylMPlus α coupling ((-(x + (N : ℝ) * α)) + (j : ℝ) * α) z‖ := by
          rw [← Finset.prod_range_reflect]
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          rw [weylMMinus_eq_weylMPlus_neg α coupling _ hz.ne']
          congr 2
          have hsub : ((N - 1 - j + 1 : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) := by
            have : N - 1 - j + 1 = N - j := by omega
            rw [this, Nat.cast_sub hj.le]
          rw [hsub]; ring
        rw [heq]
        exact hprod_le (-(x + (N : ℝ) * α)) N
      have hd1_le : ‖d1‖ ≤ (Mz / mz) * ‖d2‖ := by
        have h1 : ‖d1‖ ^ 2 ≤ ((Mz / mz) * ‖d2‖) ^ 2 := by
          have h2 : 1 ≤ (Mz / mz) * ‖d2‖ ^ 2 := by
            have := mul_le_mul_of_nonneg_right hd2_inv_sq (sq_nonneg ‖d2‖)
            rw [inv_pow, inv_mul_cancel₀ (sq_pos_of_pos hd2_pos).ne'] at this
            exact this
          have h3 : ‖d1‖ ^ 2 ≤ (Mz / mz) ^ 2 * ‖d2‖ ^ 2 := by nlinarith
          linarith [show ((Mz / mz) * ‖d2‖) ^ 2 = (Mz / mz) ^ 2 * ‖d2‖ ^ 2 by ring]
        have hpos_r : 0 ≤ (Mz / mz) * ‖d2‖ := mul_nonneg hratio_pos.le (norm_nonneg d2)
        nlinarith [norm_nonneg d1, hpos_r]
      have hD_norm : ‖D‖ = Real.sqrt (‖d1‖ ^ 2 + ‖d2‖ ^ 2) := by
        rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
        congr 1
        simp [D, Matrix.diagonal, Fin.sum_univ_two]
      have hD_ge : ‖d2‖ ≤ ‖D‖ := by
        rw [hD_norm]
        calc ‖d2‖ = Real.sqrt (‖d2‖ ^ 2) := (Real.sqrt_sq (norm_nonneg d2)).symm
          _ ≤ Real.sqrt (‖d1‖ ^ 2 + ‖d2‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖d1‖])
      have hD_le : ‖D‖ ≤ Rz * ‖d2‖ := by
        rw [hD_norm]
        calc Real.sqrt (‖d1‖ ^ 2 + ‖d2‖ ^ 2)
            ≤ Real.sqrt ((1 + (Mz / mz) ^ 2) * ‖d2‖ ^ 2) := by
              apply Real.sqrt_le_sqrt
              have hpos_r : 0 ≤ (Mz / mz) * ‖d2‖ := mul_nonneg hratio_pos.le (norm_nonneg d2)
              have : ‖d1‖ ^ 2 ≤ (Mz / mz) ^ 2 * ‖d2‖ ^ 2 := by
                have := mul_le_mul hd1_le hd1_le (norm_nonneg d1) hpos_r
                linarith
              nlinarith
          _ = Rz * ‖d2‖ := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg d2)]
      have hconj := complexCocycle_mul_diagConjMat α coupling x hz N
      have hA_eq : complexCocycle α coupling (x + α) z N =
          diagConjMat α coupling (x + (N : ℝ) * α) z * D * (diagConjMat α coupling x z)⁻¹ := by
        calc complexCocycle α coupling (x + α) z N
            = (complexCocycle α coupling (x + α) z N * diagConjMat α coupling x z) *
                (diagConjMat α coupling x z)⁻¹ := by
              rw [mul_assoc, Matrix.mul_nonsing_inv _ (hP_unit x), mul_one]
          _ = diagConjMat α coupling (x + (N : ℝ) * α) z * D * (diagConjMat α coupling x z)⁻¹ := by
              rw [hconj]
      have hD_eq : D = (diagConjMat α coupling (x + (N : ℝ) * α) z)⁻¹ *
          complexCocycle α coupling (x + α) z N * diagConjMat α coupling x z := by
        rw [hA_eq, ← mul_assoc, ← mul_assoc, Matrix.nonsing_inv_mul _ (hP_unit _), one_mul,
          mul_assoc, Matrix.nonsing_inv_mul _ (hP_unit x), mul_one]
      have hA_le : ‖complexCocycle α coupling (x + α) z N‖ ≤ Bz ^ 2 * Rz * ‖d2‖ := by
        rw [hA_eq]
        calc ‖diagConjMat α coupling (x + (N : ℝ) * α) z * D * (diagConjMat α coupling x z)⁻¹‖
            ≤ ‖diagConjMat α coupling (x + (N : ℝ) * α) z‖ * ‖D‖ *
                ‖(diagConjMat α coupling x z)⁻¹‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ Bz * (Rz * ‖d2‖) * Bz := by
              have h1 := mul_le_mul (hP_bd (x + (N : ℝ) * α)) hD_le (norm_nonneg D) hBz_pos.le
              have h2 : 0 ≤ Bz * (Rz * ‖d2‖) := mul_nonneg hBz_pos.le
                (mul_nonneg (zero_le_one.trans hRz_ge) (norm_nonneg d2))
              exact mul_le_mul h1 (hP_inv_bd x) (norm_nonneg _) h2
          _ = Bz ^ 2 * Rz * ‖d2‖ := by ring
      have hA_ge : (Bz ^ 2)⁻¹ * ‖d2‖ ≤ ‖complexCocycle α coupling (x + α) z N‖ := by
        have h1 : ‖D‖ ≤ Bz ^ 2 * ‖complexCocycle α coupling (x + α) z N‖ := by
          rw [hD_eq]
          calc ‖(diagConjMat α coupling (x + (N : ℝ) * α) z)⁻¹ *
                  complexCocycle α coupling (x + α) z N * diagConjMat α coupling x z‖
              ≤ ‖(diagConjMat α coupling (x + (N : ℝ) * α) z)⁻¹‖ *
                  ‖complexCocycle α coupling (x + α) z N‖ * ‖diagConjMat α coupling x z‖ :=
                (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
                  (norm_nonneg _))
            _ ≤ Bz * ‖complexCocycle α coupling (x + α) z N‖ * Bz := by
                have ha := mul_le_mul_of_nonneg_right (hP_inv_bd (x + (N : ℝ) * α))
                  (norm_nonneg (complexCocycle α coupling (x + α) z N))
                exact mul_le_mul ha (hP_bd x) (norm_nonneg _)
                  (mul_nonneg hBz_pos.le (norm_nonneg _))
            _ = Bz ^ 2 * ‖complexCocycle α coupling (x + α) z N‖ := by ring
        have h2 : ‖d2‖ ≤ Bz ^ 2 * ‖complexCocycle α coupling (x + α) z N‖ := hD_ge.trans h1
        have hBz2 : 0 < Bz ^ 2 := sq_pos_of_pos hBz_pos
        calc (Bz ^ 2)⁻¹ * ‖d2‖ ≤ (Bz ^ 2)⁻¹ * (Bz ^ 2 * ‖complexCocycle α coupling (x + α) z N‖) :=
              mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hBz2.le)
          _ = ‖complexCocycle α coupling (x + α) z N‖ := by field_simp [hBz2.ne']
      have hlog_d2 : Real.log ‖d2‖ = -∑ k ∈ Finset.range N,
          Real.log ‖weylMMinus α coupling (x + ((k + 1 : ℕ) : ℝ) * α) z‖ := by
        rw [hd2_norm, Real.log_inv, Real.log_prod fun k _ =>
          (norm_pos_iff.mpr (weylMMinus_ne_zero α coupling _ hz)).ne']
      constructor
      · have h := Real.log_le_log (mul_pos (inv_pos.mpr (sq_pos_of_pos hBz_pos)) hd2_pos) hA_ge
        rw [Real.log_mul (inv_ne_zero (sq_pos_of_pos hBz_pos).ne') hd2_pos.ne', hlog_d2] at h
        linarith
      · have h := Real.log_le_log
          (zero_lt_one.trans_le (one_le_norm_complexCocycle _ _ _ _ _)) hA_le
        have hBR : 0 < Bz ^ 2 * Rz := mul_pos (sq_pos_of_pos hBz_pos) (zero_lt_one.trans_le hRz_ge)
        rw [Real.log_mul hBR.ne' hd2_pos.ne', hlog_d2] at h
        linarith
    -- Integrate both sides over `x ∈ [0, 1]`.
    have hcont_A : Continuous fun x : ℝ => Real.log ‖complexCocycle α coupling (x + α) z N‖ :=
      (continuous_slice_right_univ
        (f := fun u w => Real.log ‖complexCocycle α coupling u w N‖)
        (continuous_log_norm_complexCocycle_joint α coupling N) z).comp
        (continuous_id.add continuous_const)
    have hcont_m_k : ∀ k : ℕ, Continuous fun x : ℝ =>
        Real.log ‖weylMMinus α coupling (x + ((k + 1 : ℕ) : ℝ) * α) z‖ := fun k =>
      ((continuous_weylMMinus_phase α coupling hz).comp
        (continuous_id.add (continuous_const (y := ((k + 1 : ℕ) : ℝ) * α)))).norm.log fun x =>
          (norm_pos_iff.mpr (weylMMinus_ne_zero α coupling _ hz)).ne'
    have hcont_sum_n : ∀ M : ℕ, Continuous fun x : ℝ =>
        ∑ k ∈ Finset.range M, Real.log ‖weylMMinus α coupling (x + ((k + 1 : ℕ) : ℝ) * α) z‖ := by
      intro M
      induction M with
      | zero => simpa using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
      | succ M ih =>
        have hrew : (fun x : ℝ => ∑ k ∈ Finset.range (M + 1),
              Real.log ‖weylMMinus α coupling (x + ((k + 1 : ℕ) : ℝ) * α) z‖) =
            fun x => (∑ k ∈ Finset.range M,
              Real.log ‖weylMMinus α coupling (x + ((k + 1 : ℕ) : ℝ) * α) z‖) +
              Real.log ‖weylMMinus α coupling (x + ((M + 1 : ℕ) : ℝ) * α) z‖ := by
          funext x; exact Finset.sum_range_succ _ M
        rw [hrew]; exact ih.add (hcont_m_k M)
    have hcont_sum := hcont_sum_n N
    have hA_int : (∫ x in (0 : ℝ)..1, Real.log ‖complexCocycle α coupling (x + α) z N‖) =
        complexLyapunovSum α coupling z N := by
      have hper : Function.Periodic (fun x : ℝ => Real.log ‖complexCocycle α coupling x z N‖) 1 :=
        fun x => by simp [complexCocycle_add_one]
      rw [intervalIntegral.integral_comp_add_right
        (fun x : ℝ => Real.log ‖complexCocycle α coupling x z N‖) α, zero_add, add_comm 1 α]
      simpa [complexLyapunovSum] using hper.intervalIntegral_add_eq α 0
    have hm_int_k : ∀ k : ℕ,
        (∫ x in (0 : ℝ)..1, Real.log ‖weylMMinus α coupling (x + ((k + 1 : ℕ) : ℝ) * α) z‖) =
          ∫ x in (0 : ℝ)..1, Real.log ‖weylMPlus α coupling x z‖ := by
      intro k
      have hper : Function.Periodic (fun x : ℝ => Real.log ‖weylMMinus α coupling x z‖) 1 :=
        fun x => by simp [weylMMinus_phase_add_one]
      rw [intervalIntegral.integral_comp_add_right
        (fun x : ℝ => Real.log ‖weylMMinus α coupling x z‖) (((k + 1 : ℕ) : ℝ) * α)]
      have h1 : (∫ x in (0 + ((k + 1 : ℕ) : ℝ) * α)..(1 + ((k + 1 : ℕ) : ℝ) * α),
          Real.log ‖weylMMinus α coupling x z‖) =
          ∫ x in (0 : ℝ)..1, Real.log ‖weylMMinus α coupling x z‖ := by
        rw [zero_add, add_comm 1 _]
        simpa using hper.intervalIntegral_add_eq (((k + 1 : ℕ) : ℝ) * α) 0
      rw [h1]
      have h2 : (∫ x in (0 : ℝ)..1, Real.log ‖weylMMinus α coupling x z‖) =
          ∫ x in (0 : ℝ)..1, Real.log ‖weylMPlus α coupling (-x) z‖ :=
        intervalIntegral.integral_congr fun x _ => by rw [weylMMinus_eq_weylMPlus_neg _ _ _ hz.ne']
      rw [h2, intervalIntegral.integral_comp_neg (fun x => Real.log ‖weylMPlus α coupling x z‖)]
      have hperP : Function.Periodic (fun x : ℝ => Real.log ‖weylMPlus α coupling x z‖) 1 :=
        fun x => by simp [weylMPlus_phase_add_one]
      have h0 : (-1 : ℝ) + 1 = 0 := by ring
      simpa [h0] using hperP.intervalIntegral_add_eq (-1) 0
    have hsum_int : (∫ x in (0 : ℝ)..1, ∑ k ∈ Finset.range N,
          Real.log ‖weylMMinus α coupling (x + ((k + 1 : ℕ) : ℝ) * α) z‖) =
        -(N : ℝ) * (floquetExponent α coupling z).re := by
      have hint_sum_n : ∀ M : ℕ, (∫ x in (0 : ℝ)..1,
            ∑ k ∈ Finset.range M, Real.log ‖weylMMinus α coupling (x + ((k + 1 : ℕ) : ℝ) * α) z‖) =
          ∑ k ∈ Finset.range M,
            ∫ x in (0 : ℝ)..1, Real.log ‖weylMMinus α coupling (x + ((k + 1 : ℕ) : ℝ) * α) z‖ := by
        intro M
        induction M with
        | zero => simp
        | succ M ih =>
          have hrew : (fun x : ℝ => ∑ k ∈ Finset.range (M + 1),
                Real.log ‖weylMMinus α coupling (x + ((k + 1 : ℕ) : ℝ) * α) z‖) =
              fun x => (∑ k ∈ Finset.range M,
                Real.log ‖weylMMinus α coupling (x + ((k + 1 : ℕ) : ℝ) * α) z‖) +
                Real.log ‖weylMMinus α coupling (x + ((M + 1 : ℕ) : ℝ) * α) z‖ := by
            funext x; exact Finset.sum_range_succ _ M
          rw [hrew, intervalIntegral.integral_add ((hcont_sum_n M).intervalIntegrable 0 1)
            ((hcont_m_k M).intervalIntegrable 0 1), ih, Finset.sum_range_succ]
      rw [hint_sum_n N]
      simp_rw [hm_int_k, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [floquetExponent_re α coupling hz]
      ring
    have hlo := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((continuous_const.sub hcont_sum).intervalIntegrable 0 1)
      (hcont_A.intervalIntegrable 0 1) fun x _ => (hpt x).1
    have hhi := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (hcont_A.intervalIntegrable 0 1)
      ((continuous_const.sub hcont_sum).intervalIntegrable 0 1) fun x _ => (hpt x).2
    simp only [Pi.sub_apply] at hlo hhi
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont_sum.intervalIntegrable 0 1),
      intervalIntegral.integral_const, sub_zero, one_smul, hsum_int, hA_int,
      Real.log_inv, Real.log_pow] at hlo
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont_sum.intervalIntegrable 0 1),
      intervalIntegral.integral_const, sub_zero, one_smul, hsum_int, hA_int,
      Real.log_mul (by positivity) (by positivity), Real.log_pow] at hhi
    push_cast at hlo hhi
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hNpos]
      have h1 : -Cz + (floquetExponent α coupling z).re * (N : ℝ) ≤
          complexLyapunovSum α coupling z N := by
        dsimp only [Cz]; linarith [Real.log_nonneg hRz_ge]
      have h2 : (-(Cz / (N : ℝ)) + (floquetExponent α coupling z).re) * (N : ℝ) =
          -Cz + (floquetExponent α coupling z).re * (N : ℝ) := by
        field_simp [hNpos.ne']
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hNpos]
      dsimp only [Cz] at *
      have : complexLyapunovSum α coupling z N ≤
          (2 * Real.log Bz + Real.log Rz) + (floquetExponent α coupling z).re * N := by linarith
      nlinarith [div_mul_cancel₀ (2 * Real.log Bz + Real.log Rz) hNpos.ne']
  -- Step 5: let `N → ∞`.
  have ht_re : Tendsto (fun N : ℕ => complexLyapunovSum α coupling z N / N) atTop
      (𝓝 (floquetExponent α coupling z).re) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N0, hN0⟩ := exists_nat_gt (Cz / ε)
    refine ⟨max N0 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hN0' : (N0 : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_left _ _) hN
    rw [Real.dist_eq]
    refine lt_of_le_of_lt (havg_bound N hN1) ?_
    rw [div_lt_iff₀ (by exact_mod_cast hN1 : (0 : ℝ) < N)]
    have h1 := (div_lt_iff₀ hε).mp hN0
    nlinarith
  exact tendsto_nhds_unique (tendsto_complexLyapunovSum_div α coupling z) ht_re

/-- Boundary limit `Re w(z) → 0` as `z → E` within `ℍ` whenever `L(E) = 0`. -/
public theorem tendsto_floquetExponent_re_zero_of_eq_zero (α coupling E : ℝ)
    (hL : lyapunovExponent α coupling E = 0) :
    Tendsto (fun z : ℂ => (floquetExponent α coupling z).re)
      (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ)) (𝓝 0) := by
  have ht := (tendsto_complexLyapunovExponent_zero_of_eq_zero α coupling E hL).mono_left
    (nhdsWithin_le_nhds (s := {z : ℂ | 0 < z.im}))
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact complexLyapunovExponent_eq_re_floquetExponent α coupling hz

end ComplexCocycleAndLyapunov


/-! ## Section 3: Schwarz Reflection, Quantitative Reflectionlessness, and AJ09 Theorem 2.2 -/

section SchwarzAndReflectionlessness

/-- The Poisson kernel integrates to `1` on the circle `sphere 0 R` for `w ∈ ball 0 R`. -/
private theorem circleAverage_poissonKernel_eq_one {R : ℝ} (hR : 0 < R) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) R) :
    Real.circleAverage (poissonKernel 0 w) 0 R = 1 := by
  have hdiff : DiffContOnCl ℂ (fun _ : ℂ => (1 : ℂ)) (Metric.ball 0 R) :=
    (differentiable_const (1 : ℂ)).diffContOnCl
  have h1 := hdiff.circleAverage_poissonKernel_smul hw
  have hre := congrArg Complex.re h1
  have hci : CircleIntegrable (poissonKernel 0 w • fun _ : ℂ => (1 : ℂ)) 0 R := by
    have hcont : ContinuousOn (poissonKernel 0 w • fun _ : ℂ => (1 : ℂ)) (Metric.sphere 0 |R|) := by
      rw [poissonKernel_eq_re_herglotzRieszKernel]
      have hw_ne : w ∉ Metric.sphere (0 : ℂ) |R| := by
        rw [abs_of_pos hR, Metric.mem_sphere, dist_zero_right]
        rw [Metric.mem_ball, dist_zero_right] at hw
        exact ne_of_lt hw
      exact (Complex.continuous_re.comp_continuousOn
        (continuousOn_herglotzRieszKernel_sphere hw_ne)).smul continuousOn_const
    exact hcont.circleIntegrable'
  rw [← Complex.reCLM_apply, ← Complex.reCLM.circleAverage_comp_comm hci] at hre
  simpa [Function.comp_def] using hre

/-- Poisson kernel is nonnegative on `sphere 0 R` when `w ∈ ball 0 R`. -/
private theorem poissonKernel_nonneg_of_mem_ball {R : ℝ} (hR : 0 < R) {w ζ : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) R) (hζ : ζ ∈ Metric.sphere (0 : ℂ) R) :
    0 ≤ poissonKernel 0 w ζ := by
  rw [poissonKernel_def, sub_zero, sub_zero]
  rw [Metric.mem_ball, dist_zero_right] at hw
  rw [Metric.mem_sphere, dist_zero_right] at hζ
  rw [hζ]
  have hnum : 0 ≤ R ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  exact div_nonneg hnum (sq_nonneg _)

/-- Poisson kernel radial boundary limit for continuous boundary data on `sphere 0 R`. -/
private theorem tendsto_re_herglotzRiesz_circleAverage {R : ℝ} (hR : 0 < R) {u : ℂ → ℝ}
    (hu : ContinuousOn u (Metric.sphere (0 : ℂ) R)) {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ Metric.sphere (0 : ℂ) R) :
    Tendsto
      (fun w : ℂ => (Real.circleAverage
        (fun ζ => herglotzRieszKernel 0 w ζ • (u ζ : ℂ)) 0 R).re)
      (𝓝[Metric.ball (0 : ℂ) R] ζ₀) (𝓝 (u ζ₀)) := by
  have hci_u : CircleIntegrable u 0 R := by
    rw [← abs_of_pos hR] at hu
    exact hu.circleIntegrable'
  have hM_ex : ∃ M : ℝ, 0 < M ∧ ∀ ζ ∈ Metric.sphere (0 : ℂ) R, |u ζ - u ζ₀| ≤ M := by
    obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn
      (hu.sub continuousOn_const)
    refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun ζ hζ => ?_⟩
    simpa [Real.norm_eq_abs] using (hB ζ hζ).trans (le_max_left _ _)
  obtain ⟨M, hM_pos, hM⟩ := hM_ex
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hcont_at : ContinuousWithinAt u (Metric.sphere (0 : ℂ) R) ζ₀ := hu ζ₀ hζ₀
  rw [Metric.continuousWithinAt_iff] at hcont_at
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont_at (ε / 2) (half_pos hε)
  set η : ℝ := min (δ / 2) (ε * δ ^ 2 / (32 * R * M))
  have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (by positivity)
  refine ⟨η, hη_pos, fun w hw_ball hw_dist => ?_⟩
  have hw_not_sph : w ∉ Metric.sphere (0 : ℂ) |R| := by
    rw [abs_of_pos hR, Metric.mem_sphere, dist_zero_right]
    rw [Metric.mem_ball, dist_zero_right] at hw_ball
    exact ne_of_lt hw_ball
  rw [re_circleAverage_herglotzRieszKernel_smul hci_u hw_not_sph]
  have hpk_cont : ContinuousOn (poissonKernel 0 w) (Metric.sphere (0 : ℂ) |R|) := by
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    exact Complex.continuous_re.comp_continuousOn
      (continuousOn_herglotzRieszKernel_sphere hw_not_sph)
  have hci_pk : CircleIntegrable (poissonKernel 0 w) 0 R := hpk_cont.circleIntegrable'
  have hci_pku : CircleIntegrable (fun ζ => poissonKernel 0 w ζ * u ζ) 0 R := by
    have hu' : ContinuousOn u (Metric.sphere (0 : ℂ) |R|) := by rwa [abs_of_pos hR]
    exact (hpk_cont.mul hu').circleIntegrable'
  have hci_pk0 : CircleIntegrable (fun ζ => poissonKernel 0 w ζ * u ζ₀) 0 R :=
    (hpk_cont.mul continuousOn_const).circleIntegrable'
  have hci_abs : CircleIntegrable (fun ζ => poissonKernel 0 w ζ * |u ζ - u ζ₀|) 0 R := by
    have hu' : ContinuousOn u (Metric.sphere (0 : ℂ) |R|) := by rwa [abs_of_pos hR]
    exact (hpk_cont.mul ((hu'.sub continuousOn_const).abs)).circleIntegrable'
  have hsub_eq : Real.circleAverage ((Complex.re ∘ herglotzRieszKernel 0 w) • u) 0 R - u ζ₀ =
      Real.circleAverage (fun ζ => poissonKernel 0 w ζ * (u ζ - u ζ₀)) 0 R := by
    have h1 : u ζ₀ = Real.circleAverage (fun ζ => poissonKernel 0 w ζ * u ζ₀) 0 R := by
      have hmul : (fun ζ => poissonKernel 0 w ζ * u ζ₀) = u ζ₀ • poissonKernel 0 w := by
        funext ζ; simp [mul_comm]
      rw [hmul, Real.circleAverage_smul, circleAverage_poissonKernel_eq_one hR hw_ball,
        smul_eq_mul, mul_one]
    have h2 : ((Complex.re ∘ herglotzRieszKernel 0 w) • u) =
        fun ζ => poissonKernel 0 w ζ * u ζ := by
      funext ζ; simp [poissonKernel_eq_re_herglotzRieszKernel]
    conv_lhs => rw [h2, h1]
    rw [← Real.circleAverage_sub hci_pku hci_pk0]
    congr 1; funext ζ; dsimp only [Pi.sub_apply]; ring
  rw [Real.dist_eq, hsub_eq]
  have hnorm_le : |Real.circleAverage (fun ζ => poissonKernel 0 w ζ * (u ζ - u ζ₀)) 0 R| ≤
      Real.circleAverage (fun ζ => poissonKernel 0 w ζ * |u ζ - u ζ₀|) 0 R := by
    have h1 := Real.norm_circleAverage_le_circleAverage_norm
      (f := fun ζ => poissonKernel 0 w ζ * (u ζ - u ζ₀)) (c := (0 : ℂ)) (R := R)
    rw [Real.norm_eq_abs] at h1
    refine h1.trans_eq ?_
    refine Real.circleAverage_congr_sphere fun ζ hζ => ?_
    rw [abs_of_pos hR] at hζ
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (poissonKernel_nonneg_of_mem_ball hR hw_ball hζ)]
  have hpt : ∀ ζ ∈ Metric.sphere (0 : ℂ) |R|,
      poissonKernel 0 w ζ * |u ζ - u ζ₀| ≤
        (ε / 2) * poissonKernel 0 w ζ + ε / 4 := by
    intro ζ hζ
    rw [abs_of_pos hR] at hζ
    have hpk_nn := poissonKernel_nonneg_of_mem_ball hR hw_ball hζ
    by_cases hnear : dist ζ ζ₀ < δ
    · have hu_lt := hδ hζ hnear
      rw [Real.dist_eq] at hu_lt
      nlinarith
    · push Not at hnear
      have hw_d1 : dist w ζ₀ < δ / 2 := lt_of_lt_of_le hw_dist (min_le_left _ _)
      have hw_d2 : dist w ζ₀ < ε * δ ^ 2 / (32 * R * M) :=
        lt_of_lt_of_le hw_dist (min_le_right _ _)
      have hsep : δ / 2 ≤ ‖ζ - w‖ := by
        have htri := dist_triangle ζ w ζ₀
        rw [← dist_eq_norm]
        linarith
      have hζ_norm : ‖ζ‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ
      have hζ₀_norm : ‖ζ₀‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ₀
      have hw_norm : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw_ball
      have hdiff_R : R - ‖w‖ ≤ dist w ζ₀ := by
        rw [← hζ₀_norm, dist_eq_norm, norm_sub_rev]
        exact norm_sub_norm_le ζ₀ w
      have hpk_le : poissonKernel 0 w ζ ≤ ε / (4 * M) := by
        rw [poissonKernel_def, sub_zero, sub_zero, hζ_norm]
        have hnum : R ^ 2 - ‖w‖ ^ 2 ≤ 2 * R * dist w ζ₀ := by
          have : R ^ 2 - ‖w‖ ^ 2 = (R + ‖w‖) * (R - ‖w‖) := by ring
          rw [this]
          nlinarith [norm_nonneg w]
        have hden : (δ / 2) ^ 2 ≤ ‖ζ - w‖ ^ 2 := by nlinarith
        have h1 : (R ^ 2 - ‖w‖ ^ 2) / ‖ζ - w‖ ^ 2 ≤ (2 * R * dist w ζ₀) / (δ / 2) ^ 2 :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
        refine h1.trans ?_
        have h2 : 2 * R * dist w ζ₀ ≤ 2 * R * (ε * δ ^ 2 / (32 * R * M)) :=
          mul_le_mul_of_nonneg_left hw_d2.le (by positivity)
        have h3 : 2 * R * (ε * δ ^ 2 / (32 * R * M)) / (δ / 2) ^ 2 = ε / (4 * M) := by
          field_simp [hR.ne', hδ_pos.ne', hM_pos.ne']
          ring
        exact (div_le_div_of_nonneg_right h2 (by positivity)).trans_eq h3
      have hprod : poissonKernel 0 w ζ * |u ζ - u ζ₀| ≤ ε / 4 := by
        calc poissonKernel 0 w ζ * |u ζ - u ζ₀|
            ≤ (ε / (4 * M)) * M :=
              mul_le_mul hpk_le (hM ζ hζ) (abs_nonneg _) (by positivity)
          _ = ε / 4 := by field_simp [hM_pos.ne']
      nlinarith
  have hci_rhs : CircleIntegrable (fun ζ => (ε / 2) * poissonKernel 0 w ζ + ε / 4) 0 R :=
    ((continuousOn_const.mul hpk_cont).add continuousOn_const).circleIntegrable'
  have hmono := Real.circleAverage_mono hci_abs hci_rhs hpt
  have hrhs_eq : Real.circleAverage (fun ζ => (ε / 2) * poissonKernel 0 w ζ + ε / 4) 0 R =
      3 * ε / 4 := by
    have hrew : (fun ζ => (ε / 2) * poissonKernel 0 w ζ + ε / 4) =
        ((ε / 2) • poissonKernel 0 w) + (fun _ => ε / 4) := by
      funext ζ; simp
    have hci_sm : CircleIntegrable ((ε / 2) • poissonKernel 0 w) 0 R :=
      (hpk_cont.const_smul (ε / 2)).circleIntegrable'
    rw [hrew, Real.circleAverage_add hci_sm (continuousOn_const.circleIntegrable'),
      Real.circleAverage_smul, Real.circleAverage_const,
      circleAverage_poissonKernel_eq_one hR hw_ball, smul_eq_mul, mul_one]
    ring
  linarith [hnorm_le, hmono, hrhs_eq]

/-- **Odd Schwarz reflection for real part vanishing on a real interval:**
if `f` is holomorphic on `ball E₀ R ∩ ℍ` and `Re f(z) → 0` as `z → E ∈ (E₀ - R, E₀ + R)` within `ℍ`,
then for every `0 < ρ < R`, `f` extends holomorphically to `ball E₀ ρ` with `Re W(E) = 0` on
`(E₀ - ρ, E₀ + ρ)`. -/
public theorem schwarz_reflection_re_zero {E₀ R ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < R)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (E₀ : ℂ) R ∩ {z : ℂ | 0 < z.im}))
    (hlim : ∀ E ∈ Set.Ioo (E₀ - R) (E₀ + R),
      Tendsto (fun z : ℂ => (f z).re) (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ)) (𝓝 0)) :
    ∃ W : ℂ → ℂ,
      DifferentiableOn ℂ W (Metric.ball (E₀ : ℂ) ρ) ∧
      (∀ z ∈ Metric.ball (E₀ : ℂ) ρ, 0 < z.im → W z = f z) ∧
      (∀ E ∈ Set.Ioo (E₀ - ρ) (E₀ + ρ), (W (E : ℂ)).re = 0) := by
  classical
  -- Step 1: odd reflection `U` of `Re f` across `ℝ`, continuous on `ball E₀ R`.
  set U : ℂ → ℝ := fun z =>
    if 0 < z.im then (f z).re else if z.im < 0 then -(f (starRingEnd ℂ z)).re else 0
  have hU_odd : ∀ z : ℂ, U (starRingEnd ℂ z) = -U z := by
    intro z
    dsimp only [U]
    simp only [Complex.conj_im, Complex.conj_conj]
    rcases lt_trichotomy 0 z.im with h | h | h
    · have h1 : ¬ (0 < -z.im) := by linarith
      have h2 : -z.im < 0 := by linarith
      simp [h, h1, h2]
    · have h0 : z.im = 0 := h.symm
      simp [h0]
    · have h1 : 0 < -z.im := by linarith
      have h2 : ¬ (0 < z.im) := by linarith
      simp [h, h1, h2]
  have hU_cont : ContinuousOn U (Metric.ball (E₀ : ℂ) R) := by
    intro z hz
    have hball_open : IsOpen (Metric.ball (E₀ : ℂ) R) := Metric.isOpen_ball
    rcases lt_trichotomy 0 z.im with him | him | him
    · have hopen : IsOpen (Metric.ball (E₀ : ℂ) R ∩ {w : ℂ | 0 < w.im}) :=
        hball_open.inter (isOpen_lt continuous_const Complex.continuous_im)
      have heq : U =ᶠ[𝓝 z] fun w => (f w).re := by
        filter_upwards [hopen.mem_nhds ⟨hz, him⟩] with w hw
        have hw2 : 0 < w.im := hw.2
        simp [U, hw2]
      have hc : ContinuousAt (fun w => (f w).re) z :=
        Complex.continuous_re.continuousAt.comp
          (hf.continuousOn.continuousAt (hopen.mem_nhds ⟨hz, him⟩))
      exact (hc.congr heq.symm).continuousWithinAt
    · -- `z.im = 0`, so `z = (z.re : ℂ)` with `z.re ∈ (E₀ - R, E₀ + R)`.
      have hz_eq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him.symm]
      have hz_Ioo : z.re ∈ Set.Ioo (E₀ - R) (E₀ + R) := by
        rw [Metric.mem_ball, dist_eq_norm, hz_eq, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_sub_lt_iff] at hz
        exact ⟨by linarith, by linarith⟩
      have hUz : U z = 0 := by simp [U, him.symm]
      refine ContinuousAt.continuousWithinAt ?_
      rw [ContinuousAt, hUz, Metric.tendsto_nhds_nhds]
      intro ε hε
      have hl := hlim z.re hz_Ioo
      rw [← hz_eq, Metric.tendsto_nhdsWithin_nhds] at hl
      obtain ⟨δ, hδ_pos, hδ⟩ := hl ε hε
      refine ⟨δ, hδ_pos, fun w hw => ?_⟩
      rw [Real.dist_eq, sub_zero]
      dsimp only [U]
      rcases lt_trichotomy 0 w.im with hw1 | hw1 | hw1
      · simp only [hw1, ↓reduceIte]
        have h := hδ hw1 hw
        rwa [Real.dist_eq, sub_zero] at h
      · simp [hw1.symm, hε]
      · have hw_not : ¬ (0 < w.im) := by linarith
        simp only [hw_not, hw1, ↓reduceIte, abs_neg]
        have hcw_im : 0 < (starRingEnd ℂ w).im := by simp; linarith
        have hcw_dist : dist (starRingEnd ℂ w) z < δ := by
          have hz_conj : starRingEnd ℂ z = z := by rw [hz_eq, Complex.conj_ofReal]
          rw [dist_eq_norm, ← hz_conj, ← map_sub, Complex.norm_conj, ← dist_eq_norm]
          exact hw
        have h := hδ hcw_im hcw_dist
        rwa [Real.dist_eq, sub_zero] at h
    · have hopen : IsOpen (Metric.ball (E₀ : ℂ) R ∩ {w : ℂ | w.im < 0}) :=
        hball_open.inter (isOpen_lt Complex.continuous_im continuous_const)
      have heq : U =ᶠ[𝓝 z] fun w => -(f (starRingEnd ℂ w)).re := by
        filter_upwards [hopen.mem_nhds ⟨hz, him⟩] with w hw
        have hw2 : w.im < 0 := hw.2
        have h1 : ¬ (0 < w.im) := by linarith
        simp [U, h1, hw2]
      have hcz_mem : starRingEnd ℂ z ∈ Metric.ball (E₀ : ℂ) R ∩ {w : ℂ | 0 < w.im} := by
        refine ⟨?_, by simp; linarith⟩
        rw [Metric.mem_ball, dist_eq_norm, ← Complex.conj_ofReal E₀, ← map_sub,
          Complex.norm_conj, ← dist_eq_norm]
        exact hz
      have hopen_pos : IsOpen (Metric.ball (E₀ : ℂ) R ∩ {w : ℂ | 0 < w.im}) :=
        hball_open.inter (isOpen_lt continuous_const Complex.continuous_im)
      have hc_f : ContinuousAt f (starRingEnd ℂ z) :=
        hf.continuousOn.continuousAt (hopen_pos.mem_nhds hcz_mem)
      have hc : ContinuousAt (fun w => -(f (starRingEnd ℂ w)).re) z :=
        (Complex.continuous_re.continuousAt.comp
          (hc_f.comp Complex.continuous_conj.continuousAt)).neg
      exact (hc.congr heq.symm).continuousWithinAt
  -- Step 2: Herglotz-Riesz integral `H` on `ball E₀ ρ`.
  set u0 : ℂ → ℝ := fun ζ => U ((E₀ : ℂ) + ζ)
  have hu0_cont : ContinuousOn u0 (Metric.sphere (0 : ℂ) ρ) := by
    refine hU_cont.comp (continuous_const.add continuous_id).continuousOn fun ζ hζ => ?_
    rw [Metric.mem_sphere, dist_zero_right] at hζ
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hζ]
    exact hρ_lt
  have hci_u0 : CircleIntegrable (fun ζ : ℂ => (u0 ζ : ℂ)) 0 ρ := by
    have h1 : ContinuousOn (fun ζ : ℂ => (u0 ζ : ℂ)) (Metric.sphere (0 : ℂ) |ρ|) := by
      rw [abs_of_pos hρ_pos]
      exact Complex.continuous_ofReal.comp_continuousOn hu0_cont
    exact h1.circleIntegrable'
  set H : ℂ → ℂ := fun z =>
    Real.circleAverage (fun ζ => herglotzRieszKernel 0 (z - (E₀ : ℂ)) ζ • (u0 ζ : ℂ)) 0 ρ
  have hH_diff : DifferentiableOn ℂ H (Metric.ball (E₀ : ℂ) ρ) := by
    have h1 := differentiableOn_circleAverage_herglotzRieszKernel_smul hci_u0
    refine h1.comp (differentiable_id.sub (differentiable_const (E₀ : ℂ))).differentiableOn
      fun z hz => ?_
    rw [Set.mem_compl_iff, Metric.mem_sphere, abs_of_pos hρ_pos, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hz
    exact ne_of_lt hz
  have hH_re_odd : ∀ z ∈ Metric.ball (E₀ : ℂ) ρ, (H (starRingEnd ℂ z)).re = -(H z).re := by
    intro z hz
    have hci_r : CircleIntegrable u0 0 ρ := by
      have h1 : ContinuousOn u0 (Metric.sphere (0 : ℂ) |ρ|) := by rwa [abs_of_pos hρ_pos]
      exact h1.circleIntegrable'
    have hnot1 : z - (E₀ : ℂ) ∉ Metric.sphere (0 : ℂ) |ρ| := by
      rw [abs_of_pos hρ_pos, Metric.mem_sphere, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm] at hz
      exact ne_of_lt hz
    have hnot2 : starRingEnd ℂ z - (E₀ : ℂ) ∉ Metric.sphere (0 : ℂ) |ρ| := by
      rw [abs_of_pos hρ_pos, Metric.mem_sphere, dist_zero_right, ← Complex.conj_ofReal E₀,
        ← map_sub, Complex.norm_conj]
      rw [Metric.mem_ball, dist_eq_norm] at hz
      exact ne_of_lt hz
    dsimp only [H]
    rw [re_circleAverage_herglotzRieszKernel_smul hci_r hnot1,
      re_circleAverage_herglotzRieszKernel_smul hci_r hnot2]
    simp only [Real.circleAverage_def, smul_eq_mul, Pi.mul_apply,
      ← poissonKernel_eq_re_herglotzRieszKernel]
    rw [← mul_neg, ← intervalIntegral.integral_neg]
    congr 1
    have hcomp := intervalIntegral.integral_comp_sub_left
      (f := fun θ : ℝ => poissonKernel 0 (starRingEnd ℂ z - (E₀ : ℂ)) (circleMap 0 ρ θ) *
        u0 (circleMap 0 ρ θ)) (a := (0 : ℝ)) (b := 2 * Real.pi) (2 * Real.pi)
    rw [sub_self, sub_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hcm : circleMap 0 ρ (2 * Real.pi - θ) = starRingEnd ℂ (circleMap 0 ρ θ) := by
      simp only [circleMap, zero_add, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
        map_mul, Complex.conj_I, mul_neg]
      congr 1
      have harg : ((2 * Real.pi - θ : ℝ) : ℂ) * I = -(↑θ * I) + 2 * Real.pi * I := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hpk : poissonKernel 0 (starRingEnd ℂ z - (E₀ : ℂ)) (starRingEnd ℂ (circleMap 0 ρ θ)) =
        poissonKernel 0 (z - (E₀ : ℂ)) (circleMap 0 ρ θ) := by
      rw [poissonKernel_def, poissonKernel_def, sub_zero, sub_zero, sub_zero, sub_zero,
        ← Complex.conj_ofReal E₀, ← map_sub, ← map_sub, Complex.norm_conj, Complex.norm_conj,
        Complex.norm_conj, Complex.conj_ofReal]
    have hu_neg : u0 (starRingEnd ℂ (circleMap 0 ρ θ)) = -u0 (circleMap 0 ρ θ) := by
      dsimp only [u0]
      rw [← Complex.conj_ofReal E₀, ← map_add, hU_odd, Complex.conj_ofReal]
    rw [hcm, hpk, hu_neg]
    ring
  -- Step 3: show `Re f = Re H` on `B_+ := ball E₀ ρ ∩ ℍ` via 10-line `AbsMax` on `exp (±(f - H))`.
  set Bpos : Set ℂ := Metric.ball (E₀ : ℂ) ρ ∩ {z : ℂ | 0 < z.im}
  have hBpos_open : IsOpen Bpos :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hBpos_conv : Convex ℝ Bpos := by
    refine (convex_ball (E₀ : ℂ) ρ).inter ?_
    intro x hx y hy a b ha hb hab
    change 0 < (a • x + b • y).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith [hy.out]
    · nlinarith [hx.out, hy.out]
  set D : ℂ → ℝ := fun z =>
    if z ∈ Metric.ball (E₀ : ℂ) ρ then U z - (H z).re else 0
  have hD_cont : ContinuousOn D (closure Bpos) := by
    intro z hz
    have hcl_sub : closure Bpos ⊆ Metric.closedBall (E₀ : ℂ) ρ :=
      closure_minimal (Set.inter_subset_left.trans Metric.ball_subset_closedBall)
        Metric.isClosed_closedBall
    have hz_cb := hcl_sub hz
    by_cases hz_ball : z ∈ Metric.ball (E₀ : ℂ) ρ
    · have heq : D =ᶠ[𝓝 z] fun w => U w - (H w).re := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz_ball] with w hw
        simp only [D, hw, ↓reduceIte]
      have hU_at : ContinuousAt U z :=
        hU_cont.continuousAt
          (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball hρ_lt.le hz_ball))
      have hH_at : ContinuousAt (fun w => (H w).re) z :=
        Complex.continuous_re.continuousAt.comp
          (hH_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hz_ball))
      exact ((hU_at.sub hH_at).congr heq.symm).continuousWithinAt
    · have hz_sph : z ∈ Metric.sphere (E₀ : ℂ) ρ := by
        rw [Metric.mem_closedBall] at hz_cb
        rw [Metric.mem_ball] at hz_ball
        rw [Metric.mem_sphere]
        linarith
      have hDz : D z = 0 := by simp only [D, hz_ball, ↓reduceIte]
      rw [ContinuousWithinAt, hDz]
      have hU_at : ContinuousAt U z := by
        have hzR : z ∈ Metric.ball (E₀ : ℂ) R := by
          rw [Metric.mem_sphere] at hz_sph; rw [Metric.mem_ball]; linarith
        exact hU_cont.continuousAt (Metric.isOpen_ball.mem_nhds hzR)
      have hlim_H : Tendsto (fun w => (H w).re) (𝓝[Metric.ball (E₀ : ℂ) ρ] z) (𝓝 (U z)) := by
        have hζ₀ : z - (E₀ : ℂ) ∈ Metric.sphere (0 : ℂ) ρ := by
          simpa [Metric.mem_sphere, dist_eq_norm] using hz_sph
        have ht := tendsto_re_herglotzRiesz_circleAverage hρ_pos hu0_cont hζ₀
        have hsub_t : Tendsto (fun w : ℂ => w - (E₀ : ℂ)) (𝓝[Metric.ball (E₀ : ℂ) ρ] z)
            (𝓝[Metric.ball (0 : ℂ) ρ] (z - (E₀ : ℂ))) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (((continuous_id.sub continuous_const).continuousAt.tendsto).mono_left
              nhdsWithin_le_nhds) ?_
          filter_upwards [self_mem_nhdsWithin] with w hw
          simpa [Metric.mem_ball, dist_eq_norm] using hw
        simpa [H, u0, Function.comp_def] using ht.comp hsub_t
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hU_t := Metric.tendsto_nhds_nhds.mp hU_at.tendsto (ε / 2) (half_pos hε)
      have hH_t := Metric.tendsto_nhdsWithin_nhds.mp hlim_H (ε / 2) (half_pos hε)
      obtain ⟨δ1, hδ1, h1⟩ := hU_t
      obtain ⟨δ2, hδ2, h2⟩ := hH_t
      refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun w _ hw_d => ?_⟩
      rw [Real.dist_eq, sub_zero]
      dsimp only [D]
      by_cases hwb : w ∈ Metric.ball (E₀ : ℂ) ρ
      · simp only [hwb, ↓reduceIte]
        have a1 := h1 (lt_of_lt_of_le hw_d (min_le_left _ _))
        have a2 := h2 hwb (lt_of_lt_of_le hw_d (min_le_right _ _))
        rw [Real.dist_eq] at a1 a2
        have htri : |U w - (H w).re| ≤ |U w - U z| + |(H w).re - U z| := by
          have : U w - (H w).re = (U w - U z) - ((H w).re - U z) := by ring
          rw [this]; exact abs_sub _ _
        linarith
      · simp [hwb, hε]
  have hD_frontier : ∀ z ∈ frontier Bpos, D z = 0 := by
    intro z hz
    have hcl_sub : closure Bpos ⊆ Metric.closedBall (E₀ : ℂ) ρ ∩ {w : ℂ | 0 ≤ w.im} := by
      refine closure_minimal ?_ (Metric.isClosed_closedBall.inter
        (isClosed_le continuous_const Complex.continuous_im))
      exact fun w hw => ⟨Metric.ball_subset_closedBall hw.1, show 0 ≤ w.im from le_of_lt hw.2⟩
    have hz_cl := hcl_sub hz.1
    have hz_not : z ∉ Bpos := by
      have hz2 := hz.2
      rw [hBpos_open.interior_eq] at hz2
      exact hz2
    by_cases hzb : z ∈ Metric.ball (E₀ : ℂ) ρ
    · have hz_im0 : z.im = 0 := by
        by_contra hne
        have hpos : 0 < z.im := lt_of_le_of_ne hz_cl.2 (Ne.symm hne)
        exact hz_not ⟨hzb, hpos⟩
      have hUz : U z = 0 := by simp [U, hz_im0]
      have hconj : starRingEnd ℂ z = z := by apply Complex.ext <;> simp [hz_im0]
      have hHz : (H z).re = 0 := by
        have h := hH_re_odd z hzb; rw [hconj] at h; linarith
      simp only [D, hzb, ↓reduceIte, hUz, hHz, sub_self]
    · simp only [D, hzb, ↓reduceIte]
  have hE0_cl : (E₀ : ℂ) ∈ closure Bpos := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨(E₀ : ℂ) + (min (ρ / 2) (ε / 2) : ℝ) * I, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Complex.norm_I, mul_one, Real.norm_eq_abs,
          abs_of_pos (lt_min (half_pos hρ_pos) (half_pos hε))]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ_pos)
      · change 0 < ((E₀ : ℂ) + (min (ρ / 2) (ε / 2) : ℝ) * I).im
        simp [lt_min (half_pos hρ_pos) (half_pos hε)]
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_real,
        Complex.norm_I, mul_one, Real.norm_eq_abs,
        abs_of_pos (lt_min (half_pos hρ_pos) (half_pos hε))]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
  have hE0_D : D (E₀ : ℂ) = 0 :=
    hD_frontier (E₀ : ℂ) ⟨hE0_cl, by
      rw [hBpos_open.interior_eq]
      intro h
      exact lt_irrefl (0 : ℝ) (by simpa using h.2)⟩
  have hD_le_zero : ∀ z ∈ closure Bpos, D z ≤ 0 := by
    have hcpt : IsCompact (closure Bpos) :=
      (isCompact_closedBall (E₀ : ℂ) ρ).of_isClosed_subset isClosed_closure
        (closure_minimal (Set.inter_subset_left.trans Metric.ball_subset_closedBall)
          Metric.isClosed_closedBall)
    obtain ⟨z₀, hz₀_cl, hz₀_max⟩ := hcpt.exists_isMaxOn ⟨(E₀ : ℂ), hE0_cl⟩ hD_cont
    by_cases hpos : 0 < D z₀
    · exfalso
      have hz₀_mem : z₀ ∈ Bpos := by
        by_contra hnot
        have hfr : z₀ ∈ frontier Bpos := ⟨hz₀_cl, by rwa [hBpos_open.interior_eq]⟩
        linarith [hD_frontier z₀ hfr]
      set g : ℂ → ℂ := fun w => Complex.exp (f w - H w)
      have hg_diff : DifferentiableOn ℂ g Bpos :=
        ((hf.mono (Set.inter_subset_inter_left _ (Metric.ball_subset_ball hρ_lt.le))).sub
          (hH_diff.mono Set.inter_subset_left)).cexp
      have hg_max : IsMaxOn (norm ∘ g) Bpos z₀ := by
        intro w hw
        change ‖Complex.exp (f w - H w)‖ ≤ ‖Complex.exp (f z₀ - H z₀)‖
        rw [Complex.norm_exp, Complex.norm_exp, Real.exp_le_exp]
        have hw2 : 0 < w.im := hw.2
        have hz2 : 0 < z₀.im := hz₀_mem.2
        have h1 : (f w - H w).re = D w := by simp only [D, U, hw.1, hw2, ↓reduceIte, Complex.sub_re]
        have h2 : (f z₀ - H z₀).re = D z₀ := by
          simp only [D, U, hz₀_mem.1, hz2, ↓reduceIte, Complex.sub_re]
        rw [h1, h2]
        exact hz₀_max (subset_closure hw)
      have hconst := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn hBpos_conv.isPreconnected
        hBpos_open hg_diff hz₀_mem hg_max
      have hD_const : ∀ w ∈ Bpos, D w = D z₀ := by
        intro w hw
        have h : ‖Complex.exp (f w - H w)‖ = ‖Complex.exp (f z₀ - H z₀)‖ := hconst hw
        rw [Complex.norm_exp, Complex.norm_exp, Real.exp_eq_exp] at h
        have hw2 : 0 < w.im := hw.2
        have hz2 : 0 < z₀.im := hz₀_mem.2
        have h1 : (f w - H w).re = D w := by simp only [D, U, hw.1, hw2, ↓reduceIte, Complex.sub_re]
        have h2 : (f z₀ - H z₀).re = D z₀ := by
          simp only [D, U, hz₀_mem.1, hz2, ↓reduceIte, Complex.sub_re]
        linarith
      have hlim0 : Tendsto D (𝓝[Bpos] (E₀ : ℂ)) (𝓝 (D (E₀ : ℂ))) :=
        (hD_cont (E₀ : ℂ) hE0_cl).mono_left (nhdsWithin_mono _ subset_closure)
      have hlimM : Tendsto D (𝓝[Bpos] (E₀ : ℂ)) (𝓝 (D z₀)) :=
        tendsto_const_nhds.congr'
          (by filter_upwards [self_mem_nhdsWithin] with w hw; exact (hD_const w hw).symm)
      have hne : (𝓝[Bpos] (E₀ : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hE0_cl
      have heq := tendsto_nhds_unique hlim0 hlimM
      linarith
    · intro z hz; exact (hz₀_max hz).trans (not_lt.mp hpos)
  have hD_ge_zero : ∀ z ∈ closure Bpos, 0 ≤ D z := by
    have hcpt : IsCompact (closure Bpos) :=
      (isCompact_closedBall (E₀ : ℂ) ρ).of_isClosed_subset isClosed_closure
        (closure_minimal (Set.inter_subset_left.trans Metric.ball_subset_closedBall)
          Metric.isClosed_closedBall)
    obtain ⟨z₀, hz₀_cl, hz₀_min⟩ := hcpt.exists_isMinOn ⟨(E₀ : ℂ), hE0_cl⟩ hD_cont
    by_cases hneg : D z₀ < 0
    · exfalso
      have hz₀_mem : z₀ ∈ Bpos := by
        by_contra hnot
        have hfr : z₀ ∈ frontier Bpos := ⟨hz₀_cl, by rwa [hBpos_open.interior_eq]⟩
        linarith [hD_frontier z₀ hfr]
      set g : ℂ → ℂ := fun w => Complex.exp (H w - f w)
      have hg_diff : DifferentiableOn ℂ g Bpos :=
        ((hH_diff.mono Set.inter_subset_left).sub
          (hf.mono (Set.inter_subset_inter_left _ (Metric.ball_subset_ball hρ_lt.le)))).cexp
      have hg_max : IsMaxOn (norm ∘ g) Bpos z₀ := by
        intro w hw
        change ‖Complex.exp (H w - f w)‖ ≤ ‖Complex.exp (H z₀ - f z₀)‖
        rw [Complex.norm_exp, Complex.norm_exp, Real.exp_le_exp]
        have hw2 : 0 < w.im := hw.2
        have hz2 : 0 < z₀.im := hz₀_mem.2
        have h1 : (H w - f w).re = -D w := by
          simp only [D, U, hw.1, hw2, ↓reduceIte, Complex.sub_re]; ring
        have h2 : (H z₀ - f z₀).re = -D z₀ := by
          simp only [D, U, hz₀_mem.1, hz2, ↓reduceIte, Complex.sub_re]; ring
        rw [h1, h2]
        have hmin : D z₀ ≤ D w := hz₀_min (subset_closure hw)
        linarith
      have hconst := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn hBpos_conv.isPreconnected
        hBpos_open hg_diff hz₀_mem hg_max
      have hD_const : ∀ w ∈ Bpos, D w = D z₀ := by
        intro w hw
        have h : ‖Complex.exp (H w - f w)‖ = ‖Complex.exp (H z₀ - f z₀)‖ := hconst hw
        rw [Complex.norm_exp, Complex.norm_exp, Real.exp_eq_exp] at h
        have hw2 : 0 < w.im := hw.2
        have hz2 : 0 < z₀.im := hz₀_mem.2
        have h1 : (H w - f w).re = -D w := by
          simp only [D, U, hw.1, hw2, ↓reduceIte, Complex.sub_re]; ring
        have h2 : (H z₀ - f z₀).re = -D z₀ := by
          simp only [D, U, hz₀_mem.1, hz2, ↓reduceIte, Complex.sub_re]; ring
        linarith
      have hlim0 : Tendsto D (𝓝[Bpos] (E₀ : ℂ)) (𝓝 (D (E₀ : ℂ))) :=
        (hD_cont (E₀ : ℂ) hE0_cl).mono_left (nhdsWithin_mono _ subset_closure)
      have hlimM : Tendsto D (𝓝[Bpos] (E₀ : ℂ)) (𝓝 (D z₀)) :=
        tendsto_const_nhds.congr'
          (by filter_upwards [self_mem_nhdsWithin] with w hw; exact (hD_const w hw).symm)
      have hne : (𝓝[Bpos] (E₀ : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hE0_cl
      have heq := tendsto_nhds_unique hlim0 hlimM
      linarith
    · intro z hz; exact (not_lt.mp hneg).trans (hz₀_min hz)
  have hre_eq : ∀ z ∈ Bpos, (f z - H z).re = 0 := by
    intro z hz
    have hD0 : D z = 0 := le_antisymm (hD_le_zero z (subset_closure hz))
      (hD_ge_zero z (subset_closure hz))
    have hz2 : 0 < z.im := hz.2
    have : (f z - H z).re = D z := by simp only [D, U, hz.1, hz2, ↓reduceIte, Complex.sub_re]
    linarith
  -- Step 4: `f - H` is holomorphic on convex open `Bpos` with `Re = 0`, hence constant.
  have hdiff_sub : DifferentiableOn ℂ (fun z => f z - H z) Bpos :=
    (hf.mono (Set.inter_subset_inter_left _ (Metric.ball_subset_ball hρ_lt.le))).sub
      (hH_diff.mono Set.inter_subset_left)
  have hderiv_zero : ∀ z ∈ Bpos, deriv (fun w => f w - H w) z = 0 := by
    intro z hz
    have hd : HasDerivAt (fun w => f w - H w) (deriv (fun w => f w - H w) z) z :=
      (hdiff_sub.differentiableAt (hBpos_open.mem_nhds hz)).hasDerivAt
    have h1 : HasDerivAt (fun t : ℝ => (f (z + (t : ℂ)) - H (z + (t : ℂ))).re)
        (deriv (fun w => f w - H w) z).re 0 := by
      have ha : HasDerivAt (fun t : ℝ => z + (t : ℂ)) (1 : ℂ) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) z).fun_add Complex.ofRealCLM.hasDerivAt
      have hb := (hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ) ha (by simp)
      simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hb
    have h1_zero : HasDerivAt (fun t : ℝ => (f (z + (t : ℂ)) - H (z + (t : ℂ))).re) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
      have hc : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 :=
        continuous_const.add Complex.continuous_ofReal |>.continuousAt
      filter_upwards [hc.eventually (hBpos_open.mem_nhds (by simpa using hz))] with t ht
      exact hre_eq _ ht
    have h2 : HasDerivAt (fun t : ℝ => (f (z + (t : ℂ) * I) - H (z + (t : ℂ) * I)).re)
        (-(deriv (fun w => f w - H w) z).im) 0 := by
      have ha : HasDerivAt (fun t : ℝ => z + (t : ℂ) * I) I 0 := by
        have hmul := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const I
        simpa using (hasDerivAt_const (0 : ℝ) z).fun_add hmul
      have hb := (hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ) ha (by simp)
      have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hb
      simpa [Function.comp_def, Complex.mul_re] using hc
    have h2_zero :
        HasDerivAt (fun t : ℝ => (f (z + (t : ℂ) * I) - H (z + (t : ℂ) * I)).re) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
      have hc : ContinuousAt (fun t : ℝ => z + (t : ℂ) * I) 0 :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      filter_upwards [hc.eventually (hBpos_open.mem_nhds (by simpa using hz))] with t ht
      exact hre_eq _ ht
    apply Complex.ext
    · exact h1.unique h1_zero
    · simp only [Complex.zero_im]; linarith [h2.unique h2_zero]
  set z_ref : ℂ := (E₀ : ℂ) + (ρ / 2 : ℝ) * I
  have hz_ref : z_ref ∈ Bpos := by
    refine ⟨?_, by simp [z_ref, half_pos hρ_pos]⟩
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [z_ref, add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs]
    rw [abs_of_pos (half_pos hρ_pos)]
    exact half_lt_self hρ_pos
  set c : ℂ := f z_ref - H z_ref
  have hc_re : c.re = 0 := hre_eq z_ref hz_ref
  have hconst_sub : ∀ z ∈ Bpos, f z - H z = c := by
    intro z hz
    have hreal : ∀ w ∈ Bpos, fderivWithin ℝ (fun u => f u - H u) Bpos w = 0 := by
      intro w hw
      rw [fderivWithin_of_isOpen hBpos_open hw]
      have hd := ((hdiff_sub.differentiableAt
        (hBpos_open.mem_nhds hw)).hasDerivAt.hasFDerivAt.restrictScalars ℝ)
      rw [hd.fderiv, hderiv_zero w hw]
      ext; simp
    exact hBpos_conv.is_const_of_fderivWithin_eq_zero (hdiff_sub.restrictScalars ℝ) hreal hz hz_ref
  refine ⟨fun z => H z + c, hH_diff.add_const c, ?_, ?_⟩
  · intro z hz him
    have h := hconst_sub z ⟨hz, him⟩
    linear_combination -h
  · intro E hE
    have hEb : (E : ℂ) ∈ Metric.ball (E₀ : ℂ) ρ := by
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_sub_lt_iff]
      exact ⟨by linarith [hE.2], by linarith [hE.1]⟩
    have hH0 : (H (E : ℂ)).re = 0 := by
      have h := hH_re_odd (E : ℂ) hEb
      rw [Complex.conj_ofReal] at h
      linarith
    simp [hH0, hc_re]


/-! ### Part 3.2: Floquet Taylor Bound & Quantitative `O(√y)` Reflectionlessness -/

/-- `log(1 + t) ≥ 2 t / (2 + t)` for all `t ≥ 0`. -/
private theorem log_one_add_ge_two_mul_div {t : ℝ} (ht : 0 ≤ t) :
    2 * t / (2 + t) ≤ Real.log (1 + t) := by
  let g : ℝ → ℝ := fun s => Real.log (1 + s) - 2 * s / (2 + s)
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · refine ((continuousOn_const.add continuousOn_id).log fun s hs => by
        simp only [Pi.add_apply, id_eq]; linarith [Set.mem_Ici.mp hs]).sub ?_
      exact (continuousOn_const.mul continuousOn_id).div
        (continuousOn_const.add continuousOn_id) fun s hs => by linarith [Set.mem_Ici.mp hs]
    · intro s hs
      have hs' : 0 < s := by simpa [interior_Ici] using hs
      have h1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + s)) s := by
        have ha := (hasDerivAt_const s (1 : ℝ)).fun_add (hasDerivAt_id s)
        simpa using ha.log (by simp only [id_eq]; linarith)
      have h2 : HasDerivAt (fun u : ℝ => 2 * u / (2 + u)) (4 / (2 + s) ^ 2) s := by
        have hn : HasDerivAt (fun u : ℝ => 2 * u) 2 s := by
          simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
        have hd : HasDerivAt (fun u : ℝ => 2 + u) 1 s := by
          simpa using (hasDerivAt_const s (2 : ℝ)).fun_add (hasDerivAt_id s)
        have hq := hn.fun_div hd (by linarith : 2 + s ≠ 0)
        convert hq using 1; ring
      exact (h1.fun_sub h2).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : 0 < s := by simpa [interior_Ici] using hs
      have h1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + s)) s := by
        have ha := (hasDerivAt_const s (1 : ℝ)).fun_add (hasDerivAt_id s)
        simpa using ha.log (by simp only [id_eq]; linarith)
      have h2 : HasDerivAt (fun u : ℝ => 2 * u / (2 + u)) (4 / (2 + s) ^ 2) s := by
        have hn : HasDerivAt (fun u : ℝ => 2 * u) 2 s := by
          simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
        have hd : HasDerivAt (fun u : ℝ => 2 + u) 1 s := by
          simpa using (hasDerivAt_const s (2 : ℝ)).fun_add (hasDerivAt_id s)
        have hq := hn.fun_div hd (by linarith : 2 + s ≠ 0)
        convert hq using 1; ring
      rw [(h1.fun_sub h2).deriv]
      have hpos : 0 < (1 + s) * (2 + s) ^ 2 := by positivity
      have hrew : 1 / (1 + s) - 4 / (2 + s) ^ 2 = s ^ 2 / ((1 + s) * (2 + s) ^ 2) := by
        field_simp [show (1 + s) ≠ 0 by linarith, show (2 + s) ≠ 0 by linarith]; ring
      rw [hrew]
      exact div_nonneg (sq_nonneg s) hpos.le
  have h0 := hg_mono ((Set.mem_Ici.mpr le_rfl)) ht ht
  dsimp only [g] at h0
  simp only [add_zero, Real.log_one, mul_zero, zero_div, sub_self] at h0
  linarith

/-- Cayley transform `w ↦ (w - i) / (w + i)` mapping `ℍ` into the open unit disk `𝔻`. -/
public noncomputable def cayley (w : ℂ) : ℂ := (w - I) / (w + I)

public theorem cayley_add_I_ne_zero {w : ℂ} (hw : 0 < w.im) : w + I ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at him
  linarith

public theorem norm_cayley_lt_one {w : ℂ} (hw : 0 < w.im) : ‖cayley w‖ < 1 := by
  have hne := cayley_add_I_ne_zero hw
  unfold cayley
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hne)]
  have hsq : ‖w - I‖ ^ 2 < ‖w + I‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.I_re, Complex.I_im, sub_zero, add_zero]
    nlinarith
  nlinarith [norm_nonneg (w - I), norm_nonneg (w + I)]

public theorem one_sub_cayley_ne_zero {w : ℂ} (hw : 0 < w.im) : 1 - cayley w ≠ 0 := by
  intro h0
  have h1 : cayley w = 1 := by linear_combination -h0
  have hlt := norm_cayley_lt_one hw
  rw [h1, norm_one] at hlt
  exact lt_irrefl 1 hlt

public theorem cayley_inv {w : ℂ} (hw : 0 < w.im) :
    I * (1 + cayley w) / (1 - cayley w) = w := by
  have hne := cayley_add_I_ne_zero hw
  have h1 := one_sub_cayley_ne_zero hw
  unfold cayley at h1 ⊢
  field_simp [hne, h1]
  ring_nf

/-- Piecewise Weyl function `M(z, x)` on `ℂ \ ℝ`: `m_+(z, x)` for `Im z > 0`, and
`V(x) - z - conj(m_-(conj z, x))` for `Im z < 0`. Both branches map into `ℍ`. -/
public noncomputable def weylExt (α coupling x : ℝ) (z : ℂ) : ℂ :=
  if 0 < z.im then weylMPlus α coupling x z
  else (almostMathieuPotential α coupling x 0 : ℂ) - z -
    starRingEnd ℂ (weylMMinus α coupling x (starRingEnd ℂ z))

/-- Cayley transform `g(z, x) := cayley (weylExt α coupling x z)` on `ℂ \ ℝ`. -/
public noncomputable def cayleyM (α coupling x : ℝ) (z : ℂ) : ℂ :=
  cayley (weylExt α coupling x z)

public theorem weylExt_im_pos (α coupling x : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    0 < (weylExt α coupling x z).im := by
  unfold weylExt
  by_cases hpos : 0 < z.im
  · simp only [hpos, ↓reduceIte]; exact weylMPlus_im_pos α coupling x hpos
  · simp only [hpos, ↓reduceIte]
    have hneg : z.im < 0 := lt_of_le_of_ne (not_lt.mp hpos) hz
    have hcpos : 0 < (starRingEnd ℂ z).im := by simp; linarith
    have hm := weylMMinus_im_pos α coupling x hcpos
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.conj_im]
    linarith

public theorem norm_cayleyM_lt_one (α coupling x : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖cayleyM α coupling x z‖ < 1 :=
  norm_cayley_lt_one (weylExt_im_pos α coupling x hz)

public theorem cayleyM_phase_add_one (α coupling x : ℝ) (z : ℂ) :
    cayleyM α coupling (x + 1) z = cayleyM α coupling x z := by
  unfold cayleyM weylExt
  have hV : almostMathieuPotential α coupling (x + 1) 0 =
      almostMathieuPotential α coupling x 0 := by
    simp only [almostMathieuPotential, Int.cast_zero, zero_mul, add_zero]
    rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.cos_add_two_pi]
  simp only [weylMPlus_phase_add_one, weylMMinus_phase_add_one, hV]

/-- Complex reflection `z ↦ conj (f (conj z))` preserves holomorphicity. -/
private theorem hasDerivAt_conj_comp_conj {f : ℂ → ℂ} {f' z : ℂ}
    (hf : HasDerivAt f f' (starRingEnd ℂ z)) :
    HasDerivAt (fun w : ℂ => starRingEnd ℂ (f (starRingEnd ℂ w))) (starRingEnd ℂ f') z := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  have hslope : (fun w : ℂ => slope (fun t => starRingEnd ℂ (f (starRingEnd ℂ t))) z w) =
      fun w => starRingEnd ℂ (slope f (starRingEnd ℂ z) (starRingEnd ℂ w)) := by
    funext w
    simp only [slope_def_field, map_div₀, map_sub, Complex.conj_conj]
  change Tendsto (fun w => slope (fun t => starRingEnd ℂ (f (starRingEnd ℂ t))) z w) (𝓝[≠] z)
    (𝓝 (starRingEnd ℂ f'))
  rw [hslope]
  have hconj_t : Tendsto (starRingEnd ℂ) (𝓝[≠] z) (𝓝[≠] (starRingEnd ℂ z)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    intro heq
    exact hw (by simpa using congrArg (starRingEnd ℂ) heq)
  exact (Complex.continuous_conj.tendsto f').comp (hf.comp hconj_t)

public theorem differentiableOn_cayleyM_pos (α coupling x : ℝ) :
    DifferentiableOn ℂ (cayleyM α coupling x) {z : ℂ | 0 < z.im} := by
  intro z hz
  have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have heq : cayleyM α coupling x =ᶠ[𝓝 z] fun w => cayley (weylMPlus α coupling x w) := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    simp [cayleyM, weylExt, hw]
  have hm := (differentiableOn_weylMPlus α coupling x).differentiableAt (hopen.mem_nhds hz)
  have hc : DifferentiableAt ℂ (fun w => cayley (weylMPlus α coupling x w)) z :=
    (hm.sub (differentiableAt_const I)).div (hm.add (differentiableAt_const I))
      (cayley_add_I_ne_zero (weylMPlus_im_pos α coupling x hz))
  exact (hc.congr_of_eventuallyEq heq).differentiableWithinAt

public theorem differentiableOn_cayleyM_neg (α coupling x : ℝ) :
    DifferentiableOn ℂ (cayleyM α coupling x) {z : ℂ | z.im < 0} := by
  intro z hz
  have hz' : z.im < 0 := hz
  have hopen : IsOpen {w : ℂ | w.im < 0} := isOpen_lt Complex.continuous_im continuous_const
  have heq : cayleyM α coupling x =ᶠ[𝓝 z] fun w =>
      cayley ((almostMathieuPotential α coupling x 0 : ℂ) - w -
        starRingEnd ℂ (weylMMinus α coupling x (starRingEnd ℂ w))) := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    have hw' : w.im < 0 := hw
    have hnot : ¬ (0 < w.im) := by linarith
    simp [cayleyM, weylExt, hnot]
  have hcz : 0 < (starRingEnd ℂ z).im := by simp; linarith
  have hopen_pos : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hmd : DifferentiableAt ℂ (weylMMinus α coupling x) (starRingEnd ℂ z) :=
    (differentiableOn_weylMMinus α coupling x).differentiableAt (hopen_pos.mem_nhds hcz)
  have hrefl : DifferentiableAt ℂ
      (fun w : ℂ => starRingEnd ℂ (weylMMinus α coupling x (starRingEnd ℂ w))) z :=
    (hasDerivAt_conj_comp_conj hmd.hasDerivAt).differentiableAt
  have hwe : DifferentiableAt ℂ
      (fun w => (almostMathieuPotential α coupling x 0 : ℂ) - w -
        starRingEnd ℂ (weylMMinus α coupling x (starRingEnd ℂ w))) z :=
    ((differentiableAt_const _).sub differentiableAt_id).sub hrefl
  have hne : ((almostMathieuPotential α coupling x 0 : ℂ) - z -
      starRingEnd ℂ (weylMMinus α coupling x (starRingEnd ℂ z))) + I ≠ 0 := by
    have h1 := weylExt_im_pos α coupling x hz.ne
    have hnot : ¬ (0 < z.im) := by linarith
    simp only [weylExt, hnot, ↓reduceIte] at h1
    exact cayley_add_I_ne_zero h1
  have hc := (hwe.sub (differentiableAt_const I)).div (hwe.add (differentiableAt_const I)) hne
  exact (hc.congr_of_eventuallyEq heq).differentiableWithinAt

public theorem continuousOn_cayleyM_joint (α coupling : ℝ) :
    ContinuousOn (fun p : ℂ × ℝ => cayleyM α coupling p.2 p.1)
      ({z : ℂ | z.im ≠ 0} ×ˢ Set.univ) := by
  intro p hp
  rcases lt_or_gt_of_ne hp.1 with hneg | hpos
  · have hopen : IsOpen ({z : ℂ | z.im < 0} ×ˢ (Set.univ : Set ℝ)) :=
      (isOpen_lt Complex.continuous_im continuous_const).prod isOpen_univ
    have heq : (fun q : ℂ × ℝ => cayleyM α coupling q.2 q.1) =ᶠ[𝓝 p] fun q =>
        cayley ((almostMathieuPotential α coupling q.2 0 : ℂ) - q.1 -
          starRingEnd ℂ (weylMMinus α coupling q.2 (starRingEnd ℂ q.1))) := by
      filter_upwards [hopen.mem_nhds ⟨hneg, trivial⟩] with q hq
      have hq1 : q.1.im < 0 := hq.1
      have hnot : ¬ (0 < q.1.im) := by linarith
      simp [cayleyM, weylExt, hnot]
    have hV : Continuous fun q : ℂ × ℝ => (almostMathieuPotential α coupling q.2 0 : ℂ) := by
      simp only [almostMathieuPotential, Int.cast_zero, zero_mul, add_zero]
      fun_prop
    have hm_c : ContinuousOn
        (fun q : ℂ × ℝ => starRingEnd ℂ (weylMMinus α coupling q.2 (starRingEnd ℂ q.1)))
        ({z : ℂ | z.im < 0} ×ˢ Set.univ) := by
      refine Complex.continuous_conj.comp_continuousOn ?_
      refine continuousOn_comp_prod_right (f := weylMMinus α coupling)
        (continuousOn_weylMMinus_joint α coupling)
        (Complex.continuous_conj.comp continuous_fst).continuousOn
        continuous_snd.continuousOn fun q hq => ?_
      have hq1 : q.1.im < 0 := hq.1
      change 0 < (starRingEnd ℂ q.1).im
      simp; linarith
    have hwe : ContinuousOn
        (fun q : ℂ × ℝ => (almostMathieuPotential α coupling q.2 0 : ℂ) - q.1 -
          starRingEnd ℂ (weylMMinus α coupling q.2 (starRingEnd ℂ q.1)))
        ({z : ℂ | z.im < 0} ×ˢ Set.univ) :=
      ((hV.continuousOn.sub (continuous_fst (X := ℂ) (Y := ℝ)).continuousOn).sub hm_c)
    have hc : ContinuousAt (fun q : ℂ × ℝ =>
        cayley ((almostMathieuPotential α coupling q.2 0 : ℂ) - q.1 -
          starRingEnd ℂ (weylMMinus α coupling q.2 (starRingEnd ℂ q.1)))) p := by
      have hcont := (hwe.sub (continuousOn_const (c := I))).div
        (hwe.add (continuousOn_const (c := I))) fun q hq => by
        have hq1 : q.1.im < 0 := hq.1
        have h1 := weylExt_im_pos α coupling q.2 hq1.ne
        have hnot : ¬ (0 < q.1.im) := by linarith
        simp only [weylExt, hnot, ↓reduceIte] at h1
        exact cayley_add_I_ne_zero h1
      exact hcont.continuousAt (hopen.mem_nhds ⟨hneg, trivial⟩)
    exact (hc.congr heq.symm).continuousWithinAt
  · have hopen : IsOpen ({z : ℂ | 0 < z.im} ×ˢ (Set.univ : Set ℝ)) :=
      (isOpen_lt continuous_const Complex.continuous_im).prod isOpen_univ
    have heq : (fun q : ℂ × ℝ => cayleyM α coupling q.2 q.1) =ᶠ[𝓝 p] fun q =>
        cayley (weylMPlus α coupling q.2 q.1) := by
      filter_upwards [hopen.mem_nhds ⟨hpos, trivial⟩] with q hq
      have hq1 : 0 < q.1.im := hq.1
      simp [cayleyM, weylExt, hq1]
    have hm := continuousOn_weylMPlus_joint α coupling
    have hc : ContinuousAt (fun q : ℂ × ℝ => cayley (weylMPlus α coupling q.2 q.1)) p :=
      ((hm.sub continuousOn_const).div (hm.add continuousOn_const) fun q hq =>
        cayley_add_I_ne_zero (weylMPlus_im_pos α coupling q.2 hq.1)).continuousAt
        (hopen.mem_nhds ⟨hpos, trivial⟩)
    exact (hc.congr heq.symm).continuousWithinAt

/-- **Pointwise Cayley difference inequality:** for `0 < y ≤ 1`, `v₁, v₂ > 0`, `u₁, u₂, Δu ∈ ℝ`,
with `M₊ = u₁ + i v₁`, `M₋ = (u₁ + Δu) + i (v₂ + y)`, `S = v₁ + v₂ + y`,
`D₁ = (v₁ - v₂)² / ((2 v₁ + y)(2 v₂ + y) S)`, `D₂ = Δu² / (S (Δu² + S²))`:
`‖cayley M₋ - cayley M₊‖ ≤ 108 D₁ + 32 D₂ + 4 √D₁ + 18 √D₂ + 2 y`. -/
private theorem norm_cayley_sub_le_of_D1_D2 {u₁ Δu v₁ v₂ y : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hy : 0 < y) (hy1 : y ≤ 1) :
    let M₁ : ℂ := (u₁ : ℂ) + (v₁ : ℂ) * I
    let M₂ : ℂ := ((u₁ + Δu : ℝ) : ℂ) + ((v₂ + y : ℝ) : ℂ) * I
    let S : ℝ := v₁ + v₂ + y
    let D₁ : ℝ := (v₁ - v₂) ^ 2 / ((2 * v₁ + y) * (2 * v₂ + y) * S)
    let D₂ : ℝ := Δu ^ 2 / (S * (Δu ^ 2 + S ^ 2))
    ‖cayley M₂ - cayley M₁‖ ≤
      108 * D₁ + 32 * D₂ + 4 * Real.sqrt D₁ + 18 * Real.sqrt D₂ + 2 * y := by
  intro M₁ M₂ S D₁ D₂
  have hS_pos : 0 < S := by positivity
  have hD₁_nn : 0 ≤ D₁ := by positivity
  have hD₂_nn : 0 ≤ D₂ := by positivity
  have hM₁_im : (M₁ + I).im = v₁ + 1 := by simp [M₁]
  have hM₂_im : (M₂ + I).im = v₂ + y + 1 := by simp [M₂]
  have hA_ge : v₁ + 1 ≤ ‖M₁ + I‖ := by
    have := Complex.abs_im_le_norm (M₁ + I)
    rw [hM₁_im, abs_of_pos (by linarith)] at this; exact this
  have hB_ge : v₂ + 1 ≤ ‖M₂ + I‖ := by
    have := Complex.abs_im_le_norm (M₂ + I)
    rw [hM₂_im, abs_of_pos (by linarith)] at this; linarith
  have hA_pos : 0 < ‖M₁ + I‖ := by linarith
  have hB_pos : 0 < ‖M₂ + I‖ := by linarith
  have hAB_ge_prod : (v₁ + 1) * (v₂ + 1) ≤ ‖M₁ + I‖ * ‖M₂ + I‖ :=
    mul_le_mul hA_ge hB_ge (by linarith) hA_pos.le
  have hAB_ge_one : 1 ≤ ‖M₁ + I‖ * ‖M₂ + I‖ := by nlinarith
  have hΔ_le_AB : |Δu| ≤ ‖M₁ + I‖ + ‖M₂ + I‖ := by
    have hre : ((M₂ + I) - (M₁ + I)).re = Δu := by simp [M₁, M₂]
    calc |Δu| = |((M₂ + I) - (M₁ + I)).re| := by rw [hre]
      _ ≤ ‖(M₂ + I) - (M₁ + I)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖M₂ + I‖ + ‖M₁ + I‖ := norm_sub_le _ _
      _ = ‖M₁ + I‖ + ‖M₂ + I‖ := add_comm _ _
  -- Step 1: exact identity `cayley M₂ - cayley M₁ = 2 I (M₂ - M₁) / ((M₂ + I)(M₁ + I))`.
  have hcay_eq : cayley M₂ - cayley M₁ = 2 * I * (M₂ - M₁) / ((M₂ + I) * (M₁ + I)) := by
    have hne1 : M₁ + I ≠ 0 := norm_pos_iff.mp hA_pos
    have hne2 : M₂ + I ≠ 0 := norm_pos_iff.mp hB_pos
    unfold cayley
    field_simp [hne1, hne2]
    ring
  have hnorm_diff : ‖M₂ - M₁‖ ≤ |Δu| + |v₁ - v₂| + y := by
    have hre : (M₂ - M₁).re = Δu := by simp [M₁, M₂]
    have him : (M₂ - M₁).im = v₂ - v₁ + y := by simp [M₁, M₂]; ring
    have h1 := Complex.norm_le_abs_re_add_abs_im (M₂ - M₁)
    rw [hre, him] at h1
    have h2 : |v₂ - v₁ + y| ≤ |v₁ - v₂| + y := by
      calc |v₂ - v₁ + y| ≤ |v₂ - v₁| + |y| := abs_add_le _ _
        _ = |v₁ - v₂| + y := by rw [abs_sub_comm, abs_of_pos hy]
    linarith
  have hcay_le : ‖cayley M₂ - cayley M₁‖ ≤
      2 * |Δu| / (‖M₁ + I‖ * ‖M₂ + I‖) + 2 * |v₁ - v₂| / (‖M₁ + I‖ * ‖M₂ + I‖) + 2 * y := by
    rw [hcay_eq, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      norm_mul, mul_comm ‖M₂ + I‖ ‖M₁ + I‖]
    have h1 : 2 * ‖M₂ - M₁‖ / (‖M₁ + I‖ * ‖M₂ + I‖) ≤
        2 * (|Δu| + |v₁ - v₂| + y) / (‖M₁ + I‖ * ‖M₂ + I‖) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : 2 * (|Δu| + |v₁ - v₂| + y) / (‖M₁ + I‖ * ‖M₂ + I‖) =
        2 * |Δu| / (‖M₁ + I‖ * ‖M₂ + I‖) + 2 * |v₁ - v₂| / (‖M₁ + I‖ * ‖M₂ + I‖) +
          2 * y / (‖M₁ + I‖ * ‖M₂ + I‖) := by ring
    have h3 : 2 * y / (‖M₁ + I‖ * ‖M₂ + I‖) ≤ 2 * y :=
      div_le_self (by positivity) hAB_ge_one
    linarith
  -- Step 2: `2 |v₁ - v₂| / (‖M₁ + I‖ * ‖M₂ + I‖) ≤ 4 √D₁`.
  have hterm2 : 2 * |v₁ - v₂| / (‖M₁ + I‖ * ‖M₂ + I‖) ≤ 4 * Real.sqrt D₁ := by
    have hden_le : (2 * v₁ + y) * (2 * v₂ + y) * S ≤ 4 * ((v₁ + 1) * (v₂ + 1)) ^ 2 := by
      have ha : 2 * v₁ + y ≤ 2 * (v₁ + 1) := by linarith
      have hb : 2 * v₂ + y ≤ 2 * (v₂ + 1) := by linarith
      have hc : S ≤ (v₁ + 1) * (v₂ + 1) := by dsimp only [S]; nlinarith
      have hab : (2 * v₁ + y) * (2 * v₂ + y) ≤ 4 * (v₁ + 1) * (v₂ + 1) := by nlinarith
      nlinarith
    have hsq : (|v₁ - v₂| / ((v₁ + 1) * (v₂ + 1))) ^ 2 ≤ 4 * D₁ := by
      rw [div_pow, sq_abs]
      dsimp only [D₁]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (v₁ - v₂)]
    have hsqrt : |v₁ - v₂| / ((v₁ + 1) * (v₂ + 1)) ≤ 2 * Real.sqrt D₁ := by
      have h1 := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at h1
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hmono : 2 * |v₁ - v₂| / (‖M₁ + I‖ * ‖M₂ + I‖) ≤
        2 * (|v₁ - v₂| / ((v₁ + 1) * (v₂ + 1))) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hAB_ge_prod) (by norm_num)
    linarith
  -- Step 3: `2 |Δu| / (‖M₁ + I‖ * ‖M₂ + I‖) ≤ 108 D₁ + 32 D₂ + 18 √D₂`.
  have hterm1 : 2 * |Δu| / (‖M₁ + I‖ * ‖M₂ + I‖) ≤ 108 * D₁ + 32 * D₂ + 18 * Real.sqrt D₂ := by
    set m : ℝ := min v₁ v₂
    set M : ℝ := max v₁ v₂
    have hm_pos : 0 < m := lt_min hv₁ hv₂
    have hM_ge : m ≤ M := min_le_max
    have hA_m : m + 1 ≤ ‖M₁ + I‖ := by linarith [min_le_left v₁ v₂, hA_ge]
    have hB_m : m + 1 ≤ ‖M₂ + I‖ := by linarith [min_le_right v₁ v₂, hB_ge]
    have hAB_Δ : |Δu| / 2 * (m + 1) ≤ ‖M₁ + I‖ * ‖M₂ + I‖ := by
      have hmax : |Δu| / 2 ≤ max ‖M₁ + I‖ ‖M₂ + I‖ := by
        rcases le_total ‖M₁ + I‖ ‖M₂ + I‖ with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith
      rcases le_total ‖M₁ + I‖ ‖M₂ + I‖ with h | h
      · rw [max_eq_right h] at hmax; nlinarith
      · rw [max_eq_left h] at hmax; nlinarith
    have hΔ_bound_m : 2 * |Δu| / (‖M₁ + I‖ * ‖M₂ + I‖) ≤ 4 / (m + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hmM_sum : m + M = v₁ + v₂ := min_add_max v₁ v₂
    have hmM_prod : (2 * v₁ + y) * (2 * v₂ + y) = (2 * m + y) * (2 * M + y) := by
      rcases le_total v₁ v₂ with h | h
      · simp [m, M, min_eq_left h, max_eq_right h]
      · simp [m, M, min_eq_right h, max_eq_left h]; ring
    have hmM_diff : (v₁ - v₂) ^ 2 = (M - m) ^ 2 := by
      rcases le_total v₁ v₂ with h | h
      · simp [m, M, min_eq_left h, max_eq_right h]; ring
      · simp [m, M, min_eq_right h, max_eq_left h]
    by_cases hgap : 3 * m + 2 < M
    · -- Subcase 3a: `M > 3 m + 2` gives `D₁ ≥ 1 / (27 (m + 1))`.
      have hD₁_ge : 1 / (27 * (m + 1)) ≤ D₁ := by
        dsimp only [D₁]
        rw [hmM_diff, hmM_prod, div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : 2 * M ≤ 3 * (M - m) := by linarith
        have h2 : 2 * M + y ≤ 3 * M := by linarith
        have h3 : 2 * m + y ≤ 2 * (m + 1) := by linarith
        have h4 : S ≤ 2 * M := by dsimp only [S]; linarith
        have hden : (2 * m + y) * (2 * M + y) * S ≤ 12 * (m + 1) * M ^ 2 := by
          have ha : (2 * m + y) * (2 * M + y) ≤ 6 * (m + 1) * M := by
            nlinarith only [hm_pos, hy, h2, h3]
          calc (2 * m + y) * (2 * M + y) * S
              ≤ (6 * (m + 1) * M) * (2 * M) :=
                mul_le_mul ha h4 hS_pos.le (by positivity)
            _ = 12 * (m + 1) * M ^ 2 := by ring
        have hnum : 4 * M ^ 2 ≤ 9 * (M - m) ^ 2 := by nlinarith only [hm_pos, hM_ge, h1]
        nlinarith only [hm_pos, hden, hnum]
      have h108 : 4 / (m + 1) ≤ 108 * D₁ := by
        have hmul := mul_le_mul_of_nonneg_left hD₁_ge (by norm_num : (0 : ℝ) ≤ 108)
        have hrew : 108 * (1 / (27 * (m + 1))) = 4 / (m + 1) := by
          field_simp [show m + 1 ≠ 0 by linarith]; ring
        linarith
      have := Real.sqrt_nonneg D₂
      linarith
    · push Not at hgap
      -- `M ≤ 3 m + 2`, so `S ≤ 4 (m + 1)` and `S ≤ 2 (M + 1)`.
      have hS_m : S ≤ 4 * (m + 1) := by dsimp only [S]; linarith
      have hS_M : S ≤ 2 * (M + 1) := by dsimp only [S]; linarith
      by_cases hΔS : S < |Δu|
      · -- Subcase 3b: `|Δu| > S` gives `D₂ ≥ 1 / (2 S)` and `4 / (m + 1) ≤ 32 D₂`.
        have hD₂_ge : 1 / (2 * S) ≤ D₂ := by
          dsimp only [D₂]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hsq : S ^ 2 ≤ Δu ^ 2 := by
            rw [← sq_abs Δu]; nlinarith only [hS_pos, hΔS]
          nlinarith only [hS_pos, hsq]
        have h32 : 4 / (m + 1) ≤ 32 * D₂ := by
          have h1 : 4 / (m + 1) ≤ 16 / S := by
            rw [div_le_div_iff₀ (by positivity) hS_pos]; linarith
          have h2 : 16 / S = 32 * (1 / (2 * S)) := by field_simp [hS_pos.ne']; ring
          linarith
        have := Real.sqrt_nonneg D₂
        linarith
      · push Not at hΔS
        -- Subcase 3c: `|Δu| ≤ S` gives `2 |Δu| / (‖M₁+I‖ ‖M₂+I‖) ≤ 18 √D₂`.
        have hD₂_ge : Δu ^ 2 / (2 * S ^ 3) ≤ D₂ := by
          dsimp only [D₂]
          apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          have hsq : Δu ^ 2 ≤ S ^ 2 := by
            rw [← sq_abs Δu]; nlinarith only [hS_pos, abs_nonneg Δu, hΔS]
          nlinarith only [hS_pos, hsq]
        have hprod_mM : (v₁ + 1) * (v₂ + 1) = (m + 1) * (M + 1) := by
          rcases le_total v₁ v₂ with h | h
          · simp [m, M, min_eq_left h, max_eq_right h]
          · simp [m, M, min_eq_right h, max_eq_left h]; ring
        have hS3_le : 2 * S ^ 3 ≤ 81 * ((v₁ + 1) * (v₂ + 1)) ^ 2 := by
          rw [hprod_mM]
          have h1 : S ^ 2 ≤ 16 * (m + 1) ^ 2 := by nlinarith only [hS_pos, hm_pos, hS_m]
          have h2 : S ≤ 2 * (M + 1) ^ 2 := by
            nlinarith only [hS_M, hm_pos, hM_ge, sq_nonneg (M + 1 - 1)]
          calc 2 * S ^ 3 = 2 * (S ^ 2 * S) := by ring
            _ ≤ 2 * (16 * (m + 1) ^ 2 * (2 * (M + 1) ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul h1 h2 hS_pos.le (by positivity)) (by norm_num)
            _ = 64 * ((m + 1) * (M + 1)) ^ 2 := by ring
            _ ≤ 81 * ((m + 1) * (M + 1)) ^ 2 := by
              nlinarith only [sq_nonneg ((m + 1) * (M + 1))]
        have hsq : (|Δu| / ((v₁ + 1) * (v₂ + 1))) ^ 2 ≤ 81 * D₂ := by
          rw [div_pow, sq_abs]
          have hstep : Δu ^ 2 / ((v₁ + 1) * (v₂ + 1)) ^ 2 ≤ 81 * (Δu ^ 2 / (2 * S ^ 3)) := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            calc Δu ^ 2 * (2 * S ^ 3)
                ≤ Δu ^ 2 * (81 * ((v₁ + 1) * (v₂ + 1)) ^ 2) :=
                  mul_le_mul_of_nonneg_left hS3_le (sq_nonneg Δu)
              _ = 81 * Δu ^ 2 * ((v₁ + 1) * (v₂ + 1)) ^ 2 := by ring
          linarith
        have hsqrt : |Δu| / ((v₁ + 1) * (v₂ + 1)) ≤ 9 * Real.sqrt D₂ := by
          have h1 := Real.sqrt_le_sqrt hsq
          rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 81)] at h1
          have h81 : Real.sqrt 81 = 9 := by
            rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          linarith
        have hmono : 2 * |Δu| / (‖M₁ + I‖ * ‖M₂ + I‖) ≤
            2 * (|Δu| / ((v₁ + 1) * (v₂ + 1))) := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hAB_ge_prod) (by norm_num)
        linarith
  linarith

/-- Uniform `O(y)` Floquet Taylor bound on compact `[a', b'] ⊂ (a, b)` where `L = 0`. -/
private theorem exists_floquet_taylor_bound_of_lyapunov_zero (α coupling : ℝ) {a b a' b' : ℝ}
    (ha : a < a') (hab' : a' ≤ b') (hb : b' < b)
    (hL0 : ∀ E ∈ Set.Ioo a b, lyapunovExponent α coupling E = 0) :
    ∃ ρ C_tay : ℝ, 0 < ρ ∧ 0 ≤ C_tay ∧ ∀ E ∈ Set.Icc a' b', ∀ y : ℝ, 0 < y → y ≤ ρ →
      (floquetExponent α coupling ((E : ℂ) + (y : ℂ) * I)).re / y -
        (∫ x in (0 : ℝ)..1, (greenDiag α coupling x ((E : ℂ) + (y : ℂ) * I)).im) ≤
          C_tay * y := by
  -- For each `E₀ ∈ [a', b']`, Schwarz reflection gives a holomorphic extension `W` on `ball E₀ r₀`
  -- with a uniform `O(y)` bound on `ball E₀ (r₀ / 2) ∩ ℝ`. Cover `[a', b']` by finitely many balls.
  have hloc : ∀ E₀ ∈ Set.Icc a' b', ∃ r > 0, ∃ C ≥ 0,
      ∀ E ∈ Metric.ball E₀ r, ∀ y : ℝ, 0 < y → y ≤ r →
        (floquetExponent α coupling ((E : ℂ) + (y : ℂ) * I)).re / y -
          (∫ x in (0 : ℝ)..1, (greenDiag α coupling x ((E : ℂ) + (y : ℂ) * I)).im) ≤ C * y := by
    intro E₀ hE₀
    set R : ℝ := min (E₀ - a) (b - E₀)
    have hR_pos : 0 < R := lt_min (by linarith [hE₀.1]) (by linarith [hE₀.2])
    set ρ₀ : ℝ := R / 2
    have hρ₀_pos : 0 < ρ₀ := half_pos hR_pos
    have hf_diff : DifferentiableOn ℂ (floquetExponent α coupling)
        (Metric.ball (E₀ : ℂ) R ∩ {z : ℂ | 0 < z.im}) := fun z hz =>
      (hasDerivAt_floquetExponent α coupling hz.2).differentiableAt.differentiableWithinAt
    have hf_lim : ∀ E ∈ Set.Ioo (E₀ - R) (E₀ + R),
        Tendsto (fun z : ℂ => (floquetExponent α coupling z).re)
          (𝓝[{z : ℂ | 0 < z.im}] (E : ℂ)) (𝓝 0) := by
      intro E hE
      have hEI : E ∈ Set.Ioo a b :=
        ⟨by linarith [min_le_left (E₀ - a) (b - E₀), hE.1],
         by linarith [min_le_right (E₀ - a) (b - E₀), hE.2]⟩
      exact tendsto_floquetExponent_re_zero_of_eq_zero α coupling E (hL0 E hEI)
    obtain ⟨W, hW_diff, hW_eq, hW_re0⟩ :=
      schwarz_reflection_re_zero hρ₀_pos (half_lt_self hR_pos) hf_diff hf_lim
    -- `W` is `AnalyticOnNhd` on `ball E₀ ρ₀`, so `deriv (deriv W)` is continuous on half-ball.
    have hW_an : AnalyticOnNhd ℂ W (Metric.ball (E₀ : ℂ) ρ₀) :=
      hW_diff.analyticOnNhd Metric.isOpen_ball
    have hW2_cont : ContinuousOn (deriv (deriv W)) (Metric.closedBall (E₀ : ℂ) (ρ₀ / 2)) :=
      (hW_an.deriv.deriv.continuousOn).mono
        (Metric.closedBall_subset_ball (half_lt_self hρ₀_pos))
    obtain ⟨M₂, hM₂⟩ :=
      (isCompact_closedBall (E₀ : ℂ) (ρ₀ / 2)).exists_bound_of_continuousOn hW2_cont
    set C : ℝ := max M₂ 0
    refine ⟨ρ₀ / 4, by positivity, C, le_max_right _ _, fun E hE y hy hy_le => ?_⟩
    -- For `t ∈ [0, y]`, `z(t) := E + i t ∈ closedBall E₀ (ρ₀ / 2)`.
    have hz_mem : ∀ t ∈ Set.Icc (0 : ℝ) y,
        ((E : ℂ) + (t : ℂ) * I) ∈ Metric.closedBall (E₀ : ℂ) (ρ₀ / 2) := by
      intro t ht
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hE_dist : |E - E₀| < ρ₀ / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using hE
      calc ‖((E : ℂ) + (t : ℂ) * I) - (E₀ : ℂ)‖
          = ‖((E - E₀ : ℝ) : ℂ) + (t : ℂ) * I‖ := by push_cast; ring_nf
        _ ≤ ‖((E - E₀ : ℝ) : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
        _ = |E - E₀| + |t| := by
          rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ ρ₀ / 4 + ρ₀ / 4 := by
            rw [abs_of_nonneg ht.1]; linarith [ht.2]
        _ = ρ₀ / 2 := by ring
    set u : ℝ → ℝ := fun t => (W ((E : ℂ) + (t : ℂ) * I)).re
    set u' : ℝ → ℝ := fun t => -(deriv W ((E : ℂ) + (t : ℂ) * I)).im
    have hu_deriv : ∀ t ∈ Set.Icc (0 : ℝ) y, HasDerivAt u (u' t) t := by
      intro t ht
      have hball : ((E : ℂ) + (t : ℂ) * I) ∈ Metric.ball (E₀ : ℂ) ρ₀ :=
        Metric.closedBall_subset_ball (half_lt_self hρ₀_pos) (hz_mem t ht)
      have hWd : HasDerivAt W (deriv W ((E : ℂ) + (t : ℂ) * I)) ((E : ℂ) + (t : ℂ) * I) :=
        (hW_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hball)).hasDerivAt
      have hpath : HasDerivAt (fun s : ℝ => (E : ℂ) + (s : ℂ) * I) I t := by
        have hm := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I
        simpa using (hasDerivAt_const t (E : ℂ)).fun_add hm
      have hcomp := (hWd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hpath
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp
      simpa [u, u', Function.comp_def, Complex.mul_re] using hre
    have hu'_lip : ∀ t ∈ Set.Icc (0 : ℝ) y, |u' t - u' y| ≤ C * y := by
      intro t ht
      have hd_W' : ∀ s ∈ Set.Icc t y,
          HasDerivAt (fun r : ℝ => deriv W ((E : ℂ) + (r : ℂ) * I))
            (deriv (deriv W) ((E : ℂ) + (s : ℂ) * I) * I) s := by
        intro s hs
        have hball : ((E : ℂ) + (s : ℂ) * I) ∈ Metric.ball (E₀ : ℂ) ρ₀ :=
          Metric.closedBall_subset_ball (half_lt_self hρ₀_pos) (hz_mem s ⟨ht.1.trans hs.1, hs.2⟩)
        have hW2d : HasDerivAt (deriv W) (deriv (deriv W) ((E : ℂ) + (s : ℂ) * I))
            ((E : ℂ) + (s : ℂ) * I) :=
          (hW_an.deriv.differentiableOn.differentiableAt
            (Metric.isOpen_ball.mem_nhds hball)).hasDerivAt
        have hpath : HasDerivAt (fun r : ℝ => (E : ℂ) + (r : ℂ) * I) I s := by
          have hm := (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const I
          simpa using (hasDerivAt_const s (E : ℂ)).fun_add hm
        simpa [Function.comp_def, mul_comm] using
          (hW2d.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hpath
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun r : ℝ => deriv W ((E : ℂ) + (r : ℂ) * I))
        (f' := fun r : ℝ => deriv (deriv W) ((E : ℂ) + (r : ℂ) * I) * I)
        (s := Set.Icc t y) (C := C)
        (fun s hs => (hd_W' s hs).hasDerivWithinAt)
        (fun s hs => by
          rw [norm_mul, Complex.norm_I, mul_one]
          exact (hM₂ _ (hz_mem s ⟨ht.1.trans hs.1, hs.2⟩)).trans (le_max_left _ _))
        (convex_Icc t y) (Set.right_mem_Icc.mpr ht.2) (Set.left_mem_Icc.mpr ht.2)
      have him_le : |u' t - u' y| ≤
          ‖deriv W ((E : ℂ) + (t : ℂ) * I) - deriv W ((E : ℂ) + (y : ℂ) * I)‖ := by
        have : u' t - u' y = -((deriv W ((E : ℂ) + (t : ℂ) * I) -
            deriv W ((E : ℂ) + (y : ℂ) * I)).im) := by simp [u']; ring
        rw [this, abs_neg]
        exact Complex.abs_im_le_norm _
      refine him_le.trans (hmvt.trans ?_)
      rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      exact mul_le_mul_of_nonneg_left (by linarith [ht.1]) (le_max_right _ _)
    have hu'_cont : ContinuousOn u' (Set.Icc 0 y) := by
      have h1 : ContinuousOn (fun t : ℝ => deriv W ((E : ℂ) + (t : ℂ) * I)) (Set.Icc 0 y) :=
        hW_an.deriv.continuousOn.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
          fun t ht => Metric.closedBall_subset_ball (half_lt_self hρ₀_pos) (hz_mem t ht)
      exact (Complex.continuous_im.comp_continuousOn h1).neg
    have hftc : (∫ t in (0 : ℝ)..y, u' t) = u y - u 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hu_deriv t (by rwa [Set.uIcc_of_le hy.le] at ht))
        (hu'_cont.intervalIntegrable_of_Icc hy.le)
    have hu0 : u 0 = 0 := by
      have hE_Ioo : E ∈ Set.Ioo (E₀ - ρ₀) (E₀ + ρ₀) := by
        have hE_dist : |E - E₀| < ρ₀ / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using hE
        rw [abs_sub_lt_iff] at hE_dist
        exact ⟨by linarith, by linarith⟩
      simpa [u] using hW_re0 E hE_Ioo
    have hdiff_int : u y - y * u' y = ∫ t in (0 : ℝ)..y, (u' t - u' y) := by
      rw [intervalIntegral.integral_sub (hu'_cont.intervalIntegrable_of_Icc hy.le)
        intervalIntegrable_const, hftc, hu0, sub_zero, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul]
    have hle_int : u y - y * u' y ≤ C * y ^ 2 := by
      rw [hdiff_int]
      have h1 := intervalIntegral.integral_mono_on (μ := volume) hy.le
        ((hu'_cont.sub continuousOn_const).intervalIntegrable_of_Icc hy.le)
        intervalIntegrable_const fun t ht => (le_abs_self _).trans (hu'_lip t ht)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
      simp only [Pi.sub_apply] at h1
      change (∫ t in (0 : ℝ)..y, (u' t - u' y)) ≤ y * (C * y) at h1
      nlinarith only [h1]
    have hzy_ball : ((E : ℂ) + (y : ℂ) * I) ∈ Metric.ball (E₀ : ℂ) ρ₀ :=
      Metric.closedBall_subset_ball (half_lt_self hρ₀_pos) (hz_mem y (Set.right_mem_Icc.mpr hy.le))
    have hzy_im : 0 < ((E : ℂ) + (y : ℂ) * I).im := by simp [hy]
    have huy : u y = (floquetExponent α coupling ((E : ℂ) + (y : ℂ) * I)).re := by
      simp [u, hW_eq _ hzy_ball hzy_im]
    have huy' : u' y = ∫ x in (0 : ℝ)..1, (greenDiag α coupling x ((E : ℂ) + (y : ℂ) * I)).im := by
      have hopen : IsOpen (Metric.ball (E₀ : ℂ) ρ₀ ∩ {z : ℂ | 0 < z.im}) :=
        Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
      have heq_f : W =ᶠ[𝓝 ((E : ℂ) + (y : ℂ) * I)] floquetExponent α coupling := by
        filter_upwards [hopen.mem_nhds ⟨hzy_ball, hzy_im⟩] with w hw
        exact hW_eq w hw.1 hw.2
      have hdw : deriv W ((E : ℂ) + (y : ℂ) * I) =
          -(∫ x in (0 : ℝ)..1, greenDiag α coupling x ((E : ℂ) + (y : ℂ) * I)) := by
        rw [heq_f.deriv_eq]
        exact (hasDerivAt_floquetExponent α coupling hzy_im).deriv
      rw [show u' y = -(deriv W ((E : ℂ) + (y : ℂ) * I)).im from rfl, hdw, Complex.neg_im, neg_neg]
      have hcg := continuous_greenDiag_phase α coupling hzy_im.ne'
      rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm
        (hcg.intervalIntegrable 0 1)]
      rfl
    rw [huy, huy'] at hle_int
    have hdiv := div_le_div_of_nonneg_right hle_int hy.le
    have hlhs : ((floquetExponent α coupling ((E : ℂ) + (y : ℂ) * I)).re -
        y * ∫ x in (0 : ℝ)..1, (greenDiag α coupling x ((E : ℂ) + (y : ℂ) * I)).im) / y =
        (floquetExponent α coupling ((E : ℂ) + (y : ℂ) * I)).re / y -
          ∫ x in (0 : ℝ)..1, (greenDiag α coupling x ((E : ℂ) + (y : ℂ) * I)).im := by
      field_simp [hy.ne']
    have hrhs : C * y ^ 2 / y = C * y := by field_simp [hy.ne']
    linarith
  -- Compactness of `[a', b']`: extract finite subcover!
  classical
  choose r hr_pos C hC_nn hloc_bd using hloc
  -- Use `Subtype` to avoid dependent `hr_pos` in `elim_finite_subcover_image`.
  let U : {E₀ : ℝ // E₀ ∈ Set.Icc a' b'} → Set ℝ := fun p => Metric.ball p.1 (r p.1 p.2)
  have hcov : Set.Icc a' b' ⊆ ⋃ p : {E₀ : ℝ // E₀ ∈ Set.Icc a' b'}, U p := fun E hE =>
    Set.mem_iUnion.mpr ⟨⟨E, hE⟩, Metric.mem_ball_self (hr_pos E hE)⟩
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => Metric.isOpen_ball) hcov
  have hs_ne : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have ha' := hs (Set.left_mem_Icc.mpr hab')
    simp [h] at ha'
  set ρ : ℝ := s.inf' hs_ne fun p => r p.1 p.2
  set C_tay : ℝ := s.sup' hs_ne fun p => C p.1 p.2
  have hρ_pos : 0 < ρ := (Finset.lt_inf'_iff hs_ne).mpr fun p _ => hr_pos p.1 p.2
  have hC_tay_nn : 0 ≤ C_tay := by
    obtain ⟨p, hp⟩ := hs_ne
    exact (hC_nn p.1 p.2).trans
      (Finset.le_sup' (fun q : {E₀ : ℝ // E₀ ∈ Set.Icc a' b'} => C q.1 q.2) hp)
  refine ⟨ρ, C_tay, hρ_pos, hC_tay_nn, fun E hE y hy hy_le => ?_⟩
  obtain ⟨p, hp, hEp⟩ := Set.mem_iUnion₂.mp (hs hE)
  have hy_p : y ≤ r p.1 p.2 := hy_le.trans (Finset.inf'_le
    (fun q : {E₀ : ℝ // E₀ ∈ Set.Icc a' b'} =>
    r q.1 q.2) hp)
  have hCp : C p.1 p.2 ≤ C_tay := Finset.le_sup' (fun q : {E₀ : ℝ // E₀ ∈ Set.Icc a' b'} =>
    C q.1 q.2) hp
  exact (hloc_bd p.1 p.2 E hEp y hy hy_p).trans (mul_le_mul_of_nonneg_right hCp hy.le)

/-- **Uniform `O(√y)` integral reflectionlessness:** if `L = 0` on `(a, b)` and `[a', b'] ⊂ (a, b)`,
there exist `ρ > 0` and `K ≥ 0` such that for all `E ∈ [a', b']` and `0 < y ≤ ρ`,
`∫₀¹ ‖cayleyM(E + iy, x) - cayleyM(E - iy, x)‖ dx ≤ K * √y`. -/
public theorem exists_integral_cayleyM_sub_bound (α coupling : ℝ) {a b a' b' : ℝ}
    (ha : a < a') (hab' : a' ≤ b') (hb : b' < b)
    (hL0 : ∀ E ∈ Set.Ioo a b, lyapunovExponent α coupling E = 0) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧ ∀ E ∈ Set.Icc a' b', ∀ y : ℝ, 0 < y → y ≤ ρ →
      (∫ x in (0 : ℝ)..1,
        ‖cayleyM α coupling x ((E : ℂ) + (y : ℂ) * I) -
          cayleyM α coupling x ((E : ℂ) - (y : ℂ) * I)‖) ≤ K * Real.sqrt y := by
  obtain ⟨ρ₀, C_tay, hρ₀, hC_nn, htay⟩ :=
    exists_floquet_taylor_bound_of_lyapunov_zero α coupling ha hab' hb hL0
  set ρ : ℝ := min ρ₀ 1
  have hρ_pos : 0 < ρ := lt_min hρ₀ zero_lt_one
  set M_c : ℝ := C_tay + 1
  have hMc_pos : 0 < M_c := by linarith
  set K : ℝ := 108 * C_tay + 44 * Real.sqrt M_c + 2
  refine ⟨ρ, K, hρ_pos, by positivity, fun E hE y hy hy_le => ?_⟩
  have hy_ρ₀ : y ≤ ρ₀ := hy_le.trans (min_le_left _ _)
  have hy1 : y ≤ 1 := hy_le.trans (min_le_right _ _)
  set z : ℂ := (E : ℂ) + (y : ℂ) * I
  have hz_im : z.im = y := by simp [z]
  have hz_pos : 0 < z.im := by rwa [hz_im]
  have hcz : starRingEnd ℂ ((E : ℂ) - (y : ℂ) * I) = z := by
    simp [z]
  -- Define `D₁(x)` and `D₂(x)` and show `D₁(x) + D₂(x) ≤ Kotani_sym(x) - Im G_{0,0}(z, x)`.
  let v₁ : ℝ → ℝ := fun x => (weylMPlus α coupling x z).im
  let v₂ : ℝ → ℝ := fun x => (weylMMinus α coupling x z).im
  let u₁ : ℝ → ℝ := fun x => (weylMPlus α coupling x z).re
  let u₂ : ℝ → ℝ := fun x => (weylMMinus α coupling x z).re
  let Δu : ℝ → ℝ := fun x => almostMathieuPotential α coupling x 0 - E - u₁ x - u₂ x
  let S : ℝ → ℝ := fun x => v₁ x + v₂ x + y
  let D₁ : ℝ → ℝ := fun x => (v₁ x - v₂ x) ^ 2 / ((2 * v₁ x + y) * (2 * v₂ x + y) * S x)
  let D₂ : ℝ → ℝ := fun x => Δu x ^ 2 / (S x * (Δu x ^ 2 + S x ^ 2))
  have hv₁_pos : ∀ x, 0 < v₁ x := fun x => weylMPlus_im_pos α coupling x hz_pos
  have hv₂_pos : ∀ x, 0 < v₂ x := fun x => weylMMinus_im_pos α coupling x hz_pos
  have hS_pos : ∀ x, 0 < S x := fun x => by dsimp only [S]; linarith [hv₁_pos x, hv₂_pos x]
  have hD_le_kotani : ∀ x : ℝ,
      D₁ x + D₂ x ≤
        (1 / (4 * y)) * (Real.log (1 + y / v₁ x) + Real.log (1 + y / v₂ x)) -
          (greenDiag α coupling x z).im := by
    intro x
    have hv1 := hv₁_pos x
    have hv2 := hv₂_pos x
    have hSx := hS_pos x
    have hlog1 : 2 * y / (2 * v₁ x + y) ≤ Real.log (1 + y / v₁ x) := by
      have h := log_one_add_ge_two_mul_div (div_nonneg hy.le hv1.le)
      have heq : 2 * (y / v₁ x) / (2 + y / v₁ x) = 2 * y / (2 * v₁ x + y) := by
        field_simp [hv1.ne', show 2 * v₁ x + y ≠ 0 by linarith]
      rwa [heq] at h
    have hlog2 : 2 * y / (2 * v₂ x + y) ≤ Real.log (1 + y / v₂ x) := by
      have h := log_one_add_ge_two_mul_div (div_nonneg hy.le hv2.le)
      have heq : 2 * (y / v₂ x) / (2 + y / v₂ x) = 2 * y / (2 * v₂ x + y) := by
        field_simp [hv2.ne', show 2 * v₂ x + y ≠ 0 by linarith]
      rwa [heq] at h
    have hG_im : (greenDiag α coupling x z).im = S x / (Δu x ^ 2 + S x ^ 2) := by
      have hinv := greenDiag_inv_eq α coupling x hz_pos
      have hinv_eq : (greenDiag α coupling x z)⁻¹ = (Δu x : ℂ) - (S x : ℂ) * I := by
        rw [hinv]
        apply Complex.ext
        · simp [Δu, u₁, u₂, z]; ring
        · simp [S, v₁, v₂, z]; ring
      have hG := congrArg Inv.inv hinv_eq
      rw [inv_inv] at hG
      rw [hG, Complex.inv_im, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, zero_sub, neg_neg]
      ring
    have halg : D₁ x + D₂ x =
        (1 / 2) * (1 / (2 * v₁ x + y) + 1 / (2 * v₂ x + y)) - S x / (Δu x ^ 2 + S x ^ 2) := by
      dsimp only [D₁, D₂, S]
      have ha : 2 * v₁ x + y ≠ 0 := by linarith
      have hb : 2 * v₂ x + y ≠ 0 := by linarith
      have hc : v₁ x + v₂ x + y ≠ 0 := by linarith
      have hd : Δu x ^ 2 + (v₁ x + v₂ x + y) ^ 2 ≠ 0 := by positivity
      field_simp [ha, hb, hc, hd]
      ring
    rw [hG_im, halg]
    have h1 : (1 / 2) * (1 / (2 * v₁ x + y) + 1 / (2 * v₂ x + y)) =
        (1 / (4 * y)) * (2 * y / (2 * v₁ x + y) + 2 * y / (2 * v₂ x + y)) := by
      field_simp [hy.ne', show 2 * v₁ x + y ≠ 0 by linarith, show 2 * v₂ x + y ≠ 0 by linarith]
      ring
    rw [h1]
    have h2 : (1 / (4 * y)) * (2 * y / (2 * v₁ x + y) + 2 * y / (2 * v₂ x + y)) ≤
        (1 / (4 * y)) * (Real.log (1 + y / v₁ x) + Real.log (1 + y / v₂ x)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  -- Step 2: integrate `D₁ + D₂` over `[0, 1]`, bounded by `C_tay * y`.
  have hcont_v1 : Continuous v₁ :=
    Complex.continuous_im.comp (continuous_weylMPlus_phase α coupling hz_pos)
  have hcont_v2 : Continuous v₂ :=
    Complex.continuous_im.comp (continuous_weylMMinus_phase α coupling hz_pos)
  have hcont_u1 : Continuous u₁ :=
    Complex.continuous_re.comp (continuous_weylMPlus_phase α coupling hz_pos)
  have hcont_u2 : Continuous u₂ :=
    Complex.continuous_re.comp (continuous_weylMMinus_phase α coupling hz_pos)
  have hcont_Δ : Continuous Δu := by
    have hV : Continuous fun x : ℝ => almostMathieuPotential α coupling x 0 := by
      simp only [almostMathieuPotential, Int.cast_zero, zero_mul, add_zero]; fun_prop
    exact ((hV.sub continuous_const).sub hcont_u1).sub hcont_u2
  have hcont_S : Continuous S := (hcont_v1.add hcont_v2).add continuous_const
  have hcont_D1 : Continuous D₁ :=
    ((hcont_v1.sub hcont_v2).pow 2).div
      (((continuous_const.mul hcont_v1 |>.add continuous_const).mul
        (continuous_const.mul hcont_v2 |>.add continuous_const)).mul hcont_S)
      fun x => by have := hv₁_pos x; have := hv₂_pos x; have := hS_pos x; positivity
  have hcont_D2 : Continuous D₂ :=
    (hcont_Δ.pow 2).div (hcont_S.mul ((hcont_Δ.pow 2).add (hcont_S.pow 2)))
      fun x => by have := hS_pos x; positivity
  have hcont_log1 : Continuous fun x => Real.log (1 + y / v₁ x) :=
    (continuous_const.add (continuous_const.div hcont_v1 fun x => (hv₁_pos x).ne')).log
      fun x => (show 0 < 1 + y / v₁ x by have := hv₁_pos x; positivity).ne'
  have hcont_log2 : Continuous fun x => Real.log (1 + y / v₂ x) :=
    (continuous_const.add (continuous_const.div hcont_v2 fun x => (hv₂_pos x).ne')).log
      fun x => (show 0 < 1 + y / v₂ x by have := hv₂_pos x; positivity).ne'
  have hcont_G : Continuous fun x => (greenDiag α coupling x z).im :=
    Complex.continuous_im.comp (continuous_greenDiag_phase α coupling hz_pos.ne')
  have hlog2_eq : (∫ x in (0 : ℝ)..1, Real.log (1 + y / v₂ x)) =
      ∫ x in (0 : ℝ)..1, Real.log (1 + y / v₁ x) := by
    have h1 : (∫ x in (0 : ℝ)..1, Real.log (1 + y / v₂ x)) =
        ∫ x in (0 : ℝ)..1, Real.log (1 + y / v₁ (-x)) :=
      intervalIntegral.integral_congr fun x _ => by
        simp only [v₂, v₁, weylMMinus_eq_weylMPlus_neg α coupling x hz_pos.ne']
    rw [h1, intervalIntegral.integral_comp_neg (fun x => Real.log (1 + y / v₁ x))]
    have hper : Function.Periodic (fun x => Real.log (1 + y / v₁ x)) 1 := fun x => by
      simp [v₁, weylMPlus_phase_add_one]
    have h0 : (-1 : ℝ) + 1 = 0 := by ring
    simpa [h0] using hper.intervalIntegral_add_eq (-1) 0
  have hI_D : (∫ x in (0 : ℝ)..1, (D₁ x + D₂ x)) ≤ C_tay * y := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      ((hcont_D1.add hcont_D2).intervalIntegrable 0 1)
      (((continuous_const.mul (hcont_log1.add hcont_log2)).sub hcont_G).intervalIntegrable 0 1)
      fun x _ => hD_le_kotani x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] at hmono
    have hint_logs : IntervalIntegrable
        (fun x : ℝ => (1 / (4 * y)) * (Real.log (1 + y / v₁ x) + Real.log (1 + y / v₂ x)))
        volume 0 1 :=
      ((hcont_log1.intervalIntegrable 0 1).add (hcont_log2.intervalIntegrable 0 1)).const_mul _
    rw [intervalIntegral.integral_sub hint_logs (hcont_G.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hcont_log1.intervalIntegrable 0 1)
        (hcont_log2.intervalIntegrable 0 1),
      hlog2_eq] at hmono
    have hfl := floquetExponent_re_eq_half_integral α coupling hz_pos
    rw [hz_im] at hfl
    have hrew : (1 / (4 * y)) * ((∫ x in (0 : ℝ)..1, Real.log (1 + y / v₁ x)) +
        ∫ x in (0 : ℝ)..1, Real.log (1 + y / v₁ x)) =
        (floquetExponent α coupling z).re / y := by
      rw [hfl]; field_simp [hy.ne']; ring
    rw [hrew] at hmono
    exact hmono.trans (htay E hE y hy hy_ρ₀)
  -- Step 3: pointwise bound + 2-line AM-GM `√t ≤ s + t / (4 s)` with `s := √(M_c * y)`.
  set s : ℝ := Real.sqrt (M_c * y)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hMc_pos hy)
  have hamgm : ∀ t : ℝ, 0 ≤ t → Real.sqrt t ≤ s + t / (4 * s) := by
    intro t ht
    have h1 := sq_nonneg (Real.sqrt t - 2 * s)
    rw [sub_sq, Real.sq_sqrt ht] at h1
    have h2 : 4 * s * Real.sqrt t ≤ t + 4 * s ^ 2 := by linarith
    have h3 := div_le_div_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 4 * s)
    have hl : 4 * s * Real.sqrt t / (4 * s) = Real.sqrt t := by field_simp [hs_pos.ne']
    have hr : (t + 4 * s ^ 2) / (4 * s) = s + t / (4 * s) := by field_simp [hs_pos.ne']; ring
    linarith
  have hpt_cay : ∀ x : ℝ,
      ‖cayleyM α coupling x z - cayleyM α coupling x ((E : ℂ) - (y : ℂ) * I)‖ ≤
        108 * (D₁ x + D₂ x) + 22 * (s + (D₁ x + D₂ x) / (4 * s)) + 2 * y := by
    intro x
    have hM1 : weylExt α coupling x z = (u₁ x : ℂ) + (v₁ x : ℂ) * I := by
      simp only [weylExt, hz_pos, ↓reduceIte, u₁, v₁]
      exact (Complex.re_add_im _).symm
    have hM2 : weylExt α coupling x ((E : ℂ) - (y : ℂ) * I) =
        ((u₁ x + Δu x : ℝ) : ℂ) + ((v₂ x + y : ℝ) : ℂ) * I := by
      have hnot : ¬ (0 < ((E : ℂ) - (y : ℂ) * I).im) := by simp; linarith
      simp only [weylExt, hnot, ↓reduceIte, hcz]
      apply Complex.ext
      · simp [u₁, u₂, Δu]; ring
      · simp [v₂]; ring
    have hbd := norm_cayley_sub_le_of_D1_D2 (u₁ := u₁ x) (Δu := Δu x) (hv₁ := hv₁_pos x)
      (hv₂ := hv₂_pos x) hy hy1
    rw [norm_sub_rev]
    unfold cayleyM
    rw [hM1, hM2]
    have hD1_nn : 0 ≤ D₁ x := by
      dsimp only [D₁]; have := hv₁_pos x; have := hv₂_pos x; have := hS_pos x; positivity
    have hD2_nn : 0 ≤ D₂ x := by dsimp only [D₂]; have := hS_pos x; positivity
    have hs1 : Real.sqrt (D₁ x) ≤ Real.sqrt (D₁ x + D₂ x) := Real.sqrt_le_sqrt (by linarith)
    have hs2 : Real.sqrt (D₂ x) ≤ Real.sqrt (D₁ x + D₂ x) := Real.sqrt_le_sqrt (by linarith)
    have ha := hamgm (D₁ x + D₂ x) (by linarith)
    linarith
  have hcont_lhs : Continuous fun x : ℝ =>
      ‖cayleyM α coupling x z - cayleyM α coupling x ((E : ℂ) - (y : ℂ) * I)‖ := by
    have h1 : Continuous fun x : ℝ => cayleyM α coupling x z :=
      continuous_slice_right (f := cayleyM α coupling) (continuousOn_cayleyM_joint α coupling)
        hz_pos.ne'
    have h2 : Continuous fun x : ℝ => cayleyM α coupling x ((E : ℂ) - (y : ℂ) * I) :=
      continuous_slice_right (f := cayleyM α coupling) (continuousOn_cayleyM_joint α coupling)
        (by simp [hy.ne'])
    exact (h1.sub h2).norm
  have hcont_rhs : Continuous fun x : ℝ =>
      108 * (D₁ x + D₂ x) + 22 * (s + (D₁ x + D₂ x) / (4 * s)) + 2 * y :=
    ((continuous_const.mul (hcont_D1.add hcont_D2)).add
      (continuous_const.mul (continuous_const.add
        ((hcont_D1.add hcont_D2).div_const (4 * s))))).add continuous_const
  have hint_mono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (hcont_lhs.intervalIntegrable 0 1) (hcont_rhs.intervalIntegrable 0 1) fun x _ => hpt_cay x
  have hrhs_int : (∫ x in (0 : ℝ)..1,
      (108 * (D₁ x + D₂ x) + 22 * (s + (D₁ x + D₂ x) / (4 * s)) + 2 * y)) =
      (108 + 22 / (4 * s)) * (∫ x in (0 : ℝ)..1, (D₁ x + D₂ x)) + 22 * s + 2 * y := by
    have hrew : (fun x : ℝ => 108 * (D₁ x + D₂ x) + 22 * (s + (D₁ x + D₂ x) / (4 * s)) + 2 * y) =
        fun x => (108 + 22 / (4 * s)) * (D₁ x + D₂ x) + (22 * s + 2 * y) := by
      funext x; ring
    have hint_D : IntervalIntegrable (fun x : ℝ => (108 + 22 / (4 * s)) * (D₁ x + D₂ x))
        volume 0 1 :=
      ((hcont_D1.intervalIntegrable 0 1).add (hcont_D2.intervalIntegrable 0 1)).const_mul _
    rw [hrew, intervalIntegral.integral_add hint_D intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, one_mul]
    ring
  rw [hrhs_int] at hint_mono
  have h1 : (108 + 22 / (4 * s)) * (∫ x in (0 : ℝ)..1, (D₁ x + D₂ x)) ≤
      (108 + 22 / (4 * s)) * (C_tay * y) :=
    mul_le_mul_of_nonneg_left hI_D (by positivity)
  have hsq_s : s ^ 2 = M_c * y := Real.sq_sqrt (by positivity)
  have h2 : 22 / (4 * s) * (C_tay * y) ≤ 22 * s := by
    have hC_le : C_tay * y ≤ M_c * y := by dsimp only [M_c]; nlinarith only [hy]
    have hstep : 22 / (4 * s) * (C_tay * y) ≤ 22 / (4 * s) * s ^ 2 := by
      rw [hsq_s]; exact mul_le_mul_of_nonneg_left hC_le (by positivity)
    have hsimp : 22 / (4 * s) * s ^ 2 = (22 / 4) * s := by field_simp [hs_pos.ne']
    linarith
  have hs_eq : s = Real.sqrt M_c * Real.sqrt y := Real.sqrt_mul hMc_pos.le y
  have hy_le_sqrt : y ≤ Real.sqrt y := by
    calc y = Real.sqrt y * Real.sqrt y := (Real.mul_self_sqrt hy.le).symm
      _ ≤ 1 * Real.sqrt y := mul_le_mul_of_nonneg_right
          (Real.sqrt_le_one.mpr hy1) (Real.sqrt_nonneg y)
      _ = Real.sqrt y := one_mul _
  have h108 : 108 * (C_tay * y) ≤ 108 * C_tay * Real.sqrt y := by
    nlinarith only [hC_nn, hy_le_sqrt]
  refine hint_mono.trans ?_
  dsimp only [K]
  have h3 : (108 + 22 / (4 * s)) * (C_tay * y) =
      108 * (C_tay * y) + 22 / (4 * s) * (C_tay * y) := by ring
  linarith [hs_eq, hy_le_sqrt, h1, h2, h3, h108]


/-! ### Part 3.3: Cauchy Rectangle Continuation & AJ09 Theorem 2.2 -/

/-- Horizontal edge integral of `((t - u₀) + q I)⁻¹` via explicit `log`/`arctan` antiderivative. -/
private theorem integral_horiz_inv_sub (u₀ q a₁ b₁ : ℝ) (hq : q ≠ 0) :
    (∫ t in a₁..b₁, (((t - u₀ : ℝ) : ℂ) + (q : ℂ) * I)⁻¹) =
      (((1 / 2 : ℝ) * (Real.log ((b₁ - u₀) ^ 2 + q ^ 2) -
          Real.log ((a₁ - u₀) ^ 2 + q ^ 2)) : ℝ) : ℂ) -
        ((Real.arctan ((b₁ - u₀) / q) - Real.arctan ((a₁ - u₀) / q) : ℝ) : ℂ) * I := by
  let F : ℝ → ℂ := fun t =>
    (((1 / 2 : ℝ) * Real.log ((t - u₀) ^ 2 + q ^ 2) : ℝ) : ℂ) -
      ((Real.arctan ((t - u₀) / q) : ℝ) : ℂ) * I
  have hden_pos : ∀ t : ℝ, 0 < (t - u₀) ^ 2 + q ^ 2 := fun t => by positivity
  have hderiv : ∀ t : ℝ, HasDerivAt F ((((t - u₀ : ℝ) : ℂ) + (q : ℂ) * I)⁻¹) t := by
    intro t
    have hd1 : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * Real.log ((s - u₀) ^ 2 + q ^ 2))
        ((t - u₀) / ((t - u₀) ^ 2 + q ^ 2)) t := by
      have hsq : HasDerivAt (fun s : ℝ => (s - u₀) ^ 2 + q ^ 2) (2 * (t - u₀)) t := by
        have hsub := (hasDerivAt_id t).sub_const u₀
        have hp := hsub.pow 2
        simpa [pow_one] using hp.add_const (q ^ 2)
      have hlog := (hsq.log (hden_pos t).ne').const_mul (1 / 2 : ℝ)
      convert hlog using 1
      field_simp [(hden_pos t).ne']
    have hd2 : HasDerivAt (fun s : ℝ => Real.arctan ((s - u₀) / q))
        (q / ((t - u₀) ^ 2 + q ^ 2)) t := by
      have hlin : HasDerivAt (fun s : ℝ => (s - u₀) / q) (1 / q) t := by
        simpa using ((hasDerivAt_id t).sub_const u₀).div_const q
      have hat : HasDerivAt (fun s : ℝ => Real.arctan ((s - u₀) / q))
          ((1 + ((t - u₀) / q) ^ 2)⁻¹ * (1 / q)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_arctan ((t - u₀) / q)).comp t hlin
      convert hat using 1
      have h1 : 1 + ((t - u₀) / q) ^ 2 = ((t - u₀) ^ 2 + q ^ 2) / q ^ 2 := by
        field_simp [hq]; ring
      rw [h1]
      field_simp [hq, (hden_pos t).ne']
    have hc1 : HasDerivAt (fun s : ℝ => (((1 / 2 : ℝ) * Real.log ((s - u₀) ^ 2 + q ^ 2) : ℝ) : ℂ))
        ((((t - u₀) / ((t - u₀) ^ 2 + q ^ 2) : ℝ) : ℂ)) t := by
      simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd1
    have hc2 : HasDerivAt (fun s : ℝ => ((Real.arctan ((s - u₀) / q) : ℝ) : ℂ) * I)
        (((q / ((t - u₀) ^ 2 + q ^ 2) : ℝ) : ℂ) * I) t := by
      have h := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd2).mul_const I
      simpa [Function.comp_def] using h
    have hsub := hc1.fun_sub hc2
    convert hsub using 1
    have hne : ((t - u₀ : ℝ) : ℂ) + (q : ℂ) * I ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, mul_zero, mul_one, zero_add, add_zero, Complex.zero_im] at him
      exact hq him
    symm
    apply eq_inv_of_mul_eq_one_left
    have hden_ne : (((t - u₀) ^ 2 + q ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hden_pos t).ne'
    push_cast at hden_ne ⊢
    field_simp [hden_ne]
    linear_combination -((q : ℂ) ^ 2) * Complex.I_sq
  have hcont : Continuous fun t : ℝ => (((t - u₀ : ℝ) : ℂ) + (q : ℂ) * I)⁻¹ := by
    refine Continuous.inv₀ ?_ fun t => ?_
    · exact (Complex.continuous_ofReal.comp
        (continuous_id.sub continuous_const)).add continuous_const
    · intro h0
      have him := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, mul_zero, mul_one, zero_add, add_zero, Complex.zero_im] at him
      exact hq him
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcont.intervalIntegrable a₁ b₁)]
  dsimp only [F]
  push_cast
  ring

/-- Vertical edge integral of `I * (r + (s - v₀) I)⁻¹` via `log`/`arctan` antiderivative. -/
private theorem integral_vert_inv_sub (v₀ r c₁ d₁ : ℝ) (hr : r ≠ 0) :
    I * (∫ s in c₁..d₁, ((r : ℂ) + ((s - v₀ : ℝ) : ℂ) * I)⁻¹) =
      (((1 / 2 : ℝ) * (Real.log (r ^ 2 + (d₁ - v₀) ^ 2) -
          Real.log (r ^ 2 + (c₁ - v₀) ^ 2)) : ℝ) : ℂ) +
        ((Real.arctan ((d₁ - v₀) / r) - Real.arctan ((c₁ - v₀) / r) : ℝ) : ℂ) * I := by
  rw [← intervalIntegral.integral_const_mul]
  let G : ℝ → ℂ := fun s =>
    (((1 / 2 : ℝ) * Real.log (r ^ 2 + (s - v₀) ^ 2) : ℝ) : ℂ) +
      ((Real.arctan ((s - v₀) / r) : ℝ) : ℂ) * I
  have hden_pos : ∀ s : ℝ, 0 < r ^ 2 + (s - v₀) ^ 2 := fun s => by positivity
  have hderiv : ∀ s : ℝ, HasDerivAt G (I * ((r : ℂ) + ((s - v₀ : ℝ) : ℂ) * I)⁻¹) s := by
    intro s
    have hd1 : HasDerivAt (fun u : ℝ => (1 / 2 : ℝ) * Real.log (r ^ 2 + (u - v₀) ^ 2))
        ((s - v₀) / (r ^ 2 + (s - v₀) ^ 2)) s := by
      have hsq : HasDerivAt (fun u : ℝ => r ^ 2 + (u - v₀) ^ 2) (2 * (s - v₀)) s := by
        have hp := ((hasDerivAt_id s).sub_const v₀).pow 2
        simpa [pow_one] using (hasDerivAt_const s (r ^ 2)).fun_add hp
      have hlog := (hsq.log (hden_pos s).ne').const_mul (1 / 2 : ℝ)
      convert hlog using 1
      field_simp [(hden_pos s).ne']
    have hd2 : HasDerivAt (fun u : ℝ => Real.arctan ((u - v₀) / r))
        (r / (r ^ 2 + (s - v₀) ^ 2)) s := by
      have hlin : HasDerivAt (fun u : ℝ => (u - v₀) / r) (1 / r) s := by
        simpa using ((hasDerivAt_id s).sub_const v₀).div_const r
      have hat : HasDerivAt (fun u : ℝ => Real.arctan ((u - v₀) / r))
          ((1 + ((s - v₀) / r) ^ 2)⁻¹ * (1 / r)) s := by
        simpa [Function.comp_def] using (Real.hasDerivAt_arctan ((s - v₀) / r)).comp s hlin
      convert hat using 1
      have h1 : 1 + ((s - v₀) / r) ^ 2 = (r ^ 2 + (s - v₀) ^ 2) / r ^ 2 := by
        field_simp [hr]
      rw [h1]
      field_simp [hr, (hden_pos s).ne']
    have hc1 : HasDerivAt (fun u : ℝ => (((1 / 2 : ℝ) * Real.log (r ^ 2 + (u - v₀) ^ 2) : ℝ) : ℂ))
        ((((s - v₀) / (r ^ 2 + (s - v₀) ^ 2) : ℝ) : ℂ)) s := by
      simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hd1
    have hc2 : HasDerivAt (fun u : ℝ => ((Real.arctan ((u - v₀) / r) : ℝ) : ℂ) * I)
        (((r / (r ^ 2 + (s - v₀) ^ 2) : ℝ) : ℂ) * I) s := by
      have h := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hd2).mul_const I
      simpa [Function.comp_def] using h
    have hadd := hc1.fun_add hc2
    convert hadd using 1
    have hne : (r : ℂ) + ((s - v₀ : ℝ) : ℂ) * I ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero, Complex.zero_re] at hre
      exact hr hre
    have hden_ne : ((r ^ 2 + (s - v₀) ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hden_pos s).ne'
    apply mul_right_cancel₀ hne
    rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
    push_cast at hden_ne ⊢
    field_simp [hden_ne]
    linear_combination -((r : ℂ) * ((s : ℂ) - (v₀ : ℂ))) * Complex.I_sq
  have hcont : Continuous fun s : ℝ => I * ((r : ℂ) + ((s - v₀ : ℝ) : ℂ) * I)⁻¹ := by
    refine continuous_const.mul (Continuous.inv₀ ?_ fun s => ?_)
    · exact continuous_const.add
        ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).mul continuous_const)
    · intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero, Complex.zero_re] at hre
      exact hr hre
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
    (hcont.intervalIntegrable c₁ d₁)]
  dsimp only [G]
  push_cast
  ring

/-- Winding number of a rectangle boundary around an interior point `z₀` equals `2 π I`. -/
private theorem integral_boundary_rect_inv_sub {a₁ b₁ c₁ d₁ : ℝ} {z₀ : ℂ}
    (ha : a₁ < z₀.re) (hb : z₀.re < b₁) (hc : c₁ < z₀.im) (hd : z₀.im < d₁) :
    (∫ t in a₁..b₁, ((t : ℂ) + (c₁ : ℂ) * I - z₀)⁻¹) -
      (∫ t in a₁..b₁, ((t : ℂ) + (d₁ : ℂ) * I - z₀)⁻¹) +
      I * (∫ s in c₁..d₁, ((b₁ : ℂ) + (s : ℂ) * I - z₀)⁻¹) -
      I * (∫ s in c₁..d₁, ((a₁ : ℂ) + (s : ℂ) * I - z₀)⁻¹) = 2 * Real.pi * I := by
  set u₀ : ℝ := z₀.re
  set v₀ : ℝ := z₀.im
  have hz₀_eq : z₀ = (u₀ : ℂ) + (v₀ : ℂ) * I := (Complex.re_add_im z₀).symm
  have hrew_h : ∀ (q : ℝ), (fun t : ℝ => ((t : ℂ) + (q : ℂ) * I - z₀)⁻¹) =
      fun t => (((t - u₀ : ℝ) : ℂ) + ((q - v₀ : ℝ) : ℂ) * I)⁻¹ := by
    intro q; funext t; rw [hz₀_eq]; push_cast; ring_nf
  have hrew_v : ∀ (p : ℝ), (fun s : ℝ => ((p : ℂ) + (s : ℂ) * I - z₀)⁻¹) =
      fun s => (((p - u₀ : ℝ) : ℂ) + ((s - v₀ : ℝ) : ℂ) * I)⁻¹ := by
    intro p; funext s; rw [hz₀_eq]; push_cast; ring_nf
  rw [hrew_h c₁, hrew_h d₁, hrew_v b₁, hrew_v a₁,
    integral_horiz_inv_sub u₀ (c₁ - v₀) a₁ b₁ (by linarith),
    integral_horiz_inv_sub u₀ (d₁ - v₀) a₁ b₁ (by linarith),
    integral_vert_inv_sub v₀ (b₁ - u₀) c₁ d₁ (by linarith),
    integral_vert_inv_sub v₀ (a₁ - u₀) c₁ d₁ (by linarith)]
  set Δa : ℝ := u₀ - a₁
  set Δb : ℝ := b₁ - u₀
  set Δc : ℝ := v₀ - c₁
  set Δd : ℝ := d₁ - v₀
  have hΔa : 0 < Δa := by linarith
  have hΔb : 0 < Δb := by linarith
  have hΔc : 0 < Δc := by linarith
  have hΔd : 0 < Δd := by linarith
  have h1 : Real.arctan (Δb / Δc) + Real.arctan (Δc / Δb) = Real.pi / 2 := by
    have hinv : Δc / Δb = (Δb / Δc)⁻¹ := by field_simp [hΔb.ne', hΔc.ne']
    rw [hinv, Real.arctan_inv_of_pos (div_pos hΔb hΔc)]; ring
  have h2 : Real.arctan (Δa / Δc) + Real.arctan (Δc / Δa) = Real.pi / 2 := by
    have hinv : Δc / Δa = (Δa / Δc)⁻¹ := by field_simp [hΔa.ne', hΔc.ne']
    rw [hinv, Real.arctan_inv_of_pos (div_pos hΔa hΔc)]; ring
  have h3 : Real.arctan (Δb / Δd) + Real.arctan (Δd / Δb) = Real.pi / 2 := by
    have hinv : Δd / Δb = (Δb / Δd)⁻¹ := by field_simp [hΔb.ne', hΔd.ne']
    rw [hinv, Real.arctan_inv_of_pos (div_pos hΔb hΔd)]; ring
  have h4 : Real.arctan (Δa / Δd) + Real.arctan (Δd / Δa) = Real.pi / 2 := by
    have hinv : Δd / Δa = (Δa / Δd)⁻¹ := by field_simp [hΔa.ne', hΔd.ne']
    rw [hinv, Real.arctan_inv_of_pos (div_pos hΔa hΔd)]; ring
  have hsq1 : (b₁ - u₀) ^ 2 + (c₁ - v₀) ^ 2 = (b₁ - u₀) ^ 2 + (c₁ - v₀) ^ 2 := rfl
  have hsq2 : (a₁ - u₀) ^ 2 + (c₁ - v₀) ^ 2 = (a₁ - u₀) ^ 2 + (c₁ - v₀) ^ 2 := rfl
  have heq_ac : (a₁ - u₀) / (c₁ - v₀) = Δa / Δc := by
    dsimp only [Δa, Δc]; field_simp [show c₁ - v₀ ≠ 0 by linarith, hΔc.ne']; ring
  have heq_bc : (b₁ - u₀) / (c₁ - v₀) = -(Δb / Δc) := by
    dsimp only [Δb, Δc]; field_simp [show c₁ - v₀ ≠ 0 by linarith, hΔc.ne']; ring
  have heq_ad : (a₁ - u₀) / (d₁ - v₀) = -(Δa / Δd) := by
    dsimp only [Δa, Δd]; field_simp [show d₁ - v₀ ≠ 0 by linarith, hΔd.ne']; ring
  have heq_bd : (b₁ - u₀) / (d₁ - v₀) = Δb / Δd := by rfl
  have heq_cb : (c₁ - v₀) / (b₁ - u₀) = -(Δc / Δb) := by
    dsimp only [Δb, Δc]; field_simp [hΔb.ne']; ring
  have heq_db : (d₁ - v₀) / (b₁ - u₀) = Δd / Δb := by rfl
  have heq_ca : (c₁ - v₀) / (a₁ - u₀) = Δc / Δa := by
    dsimp only [Δa, Δc]; field_simp [show a₁ - u₀ ≠ 0 by linarith, hΔa.ne']; ring
  have heq_da : (d₁ - v₀) / (a₁ - u₀) = -(Δd / Δa) := by
    dsimp only [Δa, Δd]; field_simp [show a₁ - u₀ ≠ 0 by linarith, hΔa.ne']; ring
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
      mul_zero, mul_one, sub_zero, add_zero]
    ring
  · simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.re_ofNat, Complex.im_ofNat,
      mul_zero, mul_one, add_zero, zero_add, sub_zero]
    rw [heq_ac, heq_bc, heq_ad, heq_bd, heq_cb, heq_db, heq_ca, heq_da,
      Real.arctan_neg, Real.arctan_neg, Real.arctan_neg, Real.arctan_neg]
    linarith [h1, h2, h3, h4]

/-- **Cauchy integral formula on a rectangle** via `dslope` and
`Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable`. -/
private theorem cauchy_rect_formula {a₁ b₁ c₁ d₁ : ℝ} {z₀ : ℂ}
    (ha : a₁ < z₀.re) (hb : z₀.re < b₁) (hc : c₁ < z₀.im) (hd : z₀.im < d₁)
    {f : ℂ → ℂ} (hfc : ContinuousOn f (Set.uIcc a₁ b₁ ×ℂ Set.uIcc c₁ d₁))
    (hfd : DifferentiableOn ℂ f (Set.Ioo a₁ b₁ ×ℂ Set.Ioo c₁ d₁)) :
    (∫ t in a₁..b₁, f ((t : ℂ) + (c₁ : ℂ) * I) / ((t : ℂ) + (c₁ : ℂ) * I - z₀)) -
      (∫ t in a₁..b₁, f ((t : ℂ) + (d₁ : ℂ) * I) / ((t : ℂ) + (d₁ : ℂ) * I - z₀)) +
      I * (∫ s in c₁..d₁, f ((b₁ : ℂ) + (s : ℂ) * I) / ((b₁ : ℂ) + (s : ℂ) * I - z₀)) -
      I * (∫ s in c₁..d₁, f ((a₁ : ℂ) + (s : ℂ) * I) / ((a₁ : ℂ) + (s : ℂ) * I - z₀)) =
      2 * Real.pi * I * f z₀ := by
  have hab : a₁ ≤ b₁ := (ha.trans hb).le
  have hcd : c₁ ≤ d₁ := (hc.trans hd).le
  have hz₀_open : z₀ ∈ Set.Ioo a₁ b₁ ×ℂ Set.Ioo c₁ d₁ := ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
  have hopen_rect : IsOpen (Set.Ioo a₁ b₁ ×ℂ Set.Ioo c₁ d₁) := isOpen_Ioo.reProdIm isOpen_Ioo
  have hfd_z₀ : DifferentiableAt ℂ f z₀ := hfd.differentiableAt (hopen_rect.mem_nhds hz₀_open)
  set w₁ : ℂ := (a₁ : ℂ) + (c₁ : ℂ) * I
  set w₂ : ℂ := (b₁ : ℂ) + (d₁ : ℂ) * I
  have hw₁_re : w₁.re = a₁ := by simp [w₁]
  have hw₁_im : w₁.im = c₁ := by simp [w₁]
  have hw₂_re : w₂.re = b₁ := by simp [w₂]
  have hw₂_im : w₂.im = d₁ := by simp [w₂]
  have hdslope_cont :
      ContinuousOn (dslope f z₀) (Set.uIcc w₁.re w₂.re ×ℂ Set.uIcc w₁.im w₂.im) := by
    rw [hw₁_re, hw₂_re, hw₁_im, hw₂_im]
    intro ζ hζ
    by_cases hne : ζ = z₀
    · subst hne
      exact (continuousAt_dslope_same.mpr hfd_z₀).continuousWithinAt
    · have heq : dslope f z₀ =ᶠ[𝓝 ζ] fun u => (u - z₀)⁻¹ * (f u - f z₀) := by
        filter_upwards [isOpen_ne.mem_nhds hne] with u hu
        simp [dslope_of_ne, hu, slope_def_field, div_eq_inv_mul]
      have hc1 : ContinuousWithinAt (fun u => (u - z₀)⁻¹ * (f u - f z₀))
          (Set.uIcc a₁ b₁ ×ℂ Set.uIcc c₁ d₁) ζ :=
        ((continuousWithinAt_id.sub continuousWithinAt_const).inv₀ (sub_ne_zero.mpr hne)).mul
          ((hfc ζ hζ).sub continuousWithinAt_const)
      exact hc1.congr_of_eventuallyEq (heq.filter_mono nhdsWithin_le_nhds)
        (by simp [dslope_of_ne, hne, slope_def_field, div_eq_inv_mul])
  have hdslope_diff : ∀ ζ ∈ (Set.Ioo (min w₁.re w₂.re) (max w₁.re w₂.re) ×ℂ
      Set.Ioo (min w₁.im w₂.im) (max w₁.im w₂.im)) \ ({z₀} : Set ℂ),
      DifferentiableAt ℂ (dslope f z₀) ζ := by
    intro ζ hζ
    rw [hw₁_re, hw₂_re, hw₁_im, hw₂_im, min_eq_left hab, max_eq_right hab,
      min_eq_left hcd, max_eq_right hcd] at hζ
    have hne : ζ ≠ z₀ := hζ.2
    have hfd_ζ : DifferentiableAt ℂ f ζ := hfd.differentiableAt (hopen_rect.mem_nhds hζ.1)
    have heq : dslope f z₀ =ᶠ[𝓝 ζ] fun u => (u - z₀)⁻¹ * (f u - f z₀) := by
      filter_upwards [isOpen_ne.mem_nhds hne] with u hu
      simp [dslope_of_ne, hu, slope_def_field, div_eq_inv_mul]
    have hd1 : DifferentiableAt ℂ (fun u => (u - z₀)⁻¹ * (f u - f z₀)) ζ :=
      ((differentiableAt_id.sub (differentiableAt_const z₀)).inv (sub_ne_zero.mpr hne)).mul
        (hfd_ζ.sub (differentiableAt_const (f z₀)))
    exact hd1.congr_of_eventuallyEq heq
  have hzero := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    (dslope f z₀) w₁ w₂ {z₀} (Set.countable_singleton z₀) hdslope_cont hdslope_diff
  rw [hw₁_re, hw₂_re, hw₁_im, hw₂_im] at hzero
  have hne_c : ∀ t : ℝ, (t : ℂ) + (c₁ : ℂ) * I ≠ z₀ := fun t h => by
    have := congrArg Complex.im h; simp at this; linarith
  have hne_d : ∀ t : ℝ, (t : ℂ) + (d₁ : ℂ) * I ≠ z₀ := fun t h => by
    have := congrArg Complex.im h; simp at this; linarith
  have hne_b : ∀ s : ℝ, (b₁ : ℂ) + (s : ℂ) * I ≠ z₀ := fun s h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hne_a : ∀ s : ℝ, (a₁ : ℂ) + (s : ℂ) * I ≠ z₀ := fun s h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hsplit_h : ∀ q : ℝ, q ∈ Set.uIcc c₁ d₁ → (∀ t : ℝ, (t : ℂ) + (q : ℂ) * I ≠ z₀) →
      (∫ t in a₁..b₁, dslope f z₀ ((t : ℂ) + (q : ℂ) * I)) =
        (∫ t in a₁..b₁, f ((t : ℂ) + (q : ℂ) * I) / ((t : ℂ) + (q : ℂ) * I - z₀)) -
          (∫ t in a₁..b₁, ((t : ℂ) + (q : ℂ) * I - z₀)⁻¹) * f z₀ := by
    intro q hq hne
    have hrew : (fun t : ℝ => dslope f z₀ ((t : ℂ) + (q : ℂ) * I)) = fun t : ℝ =>
        f ((t : ℂ) + (q : ℂ) * I) / ((t : ℂ) + (q : ℂ) * I - z₀) -
          ((t : ℂ) + (q : ℂ) * I - z₀)⁻¹ * f z₀ := by
      funext t
      rw [dslope_of_ne _ (hne t), slope_def_field]
      ring
    have hcont_f : ContinuousOn (fun t : ℝ => f ((t : ℂ) + (q : ℂ) * I)) (Set.uIcc a₁ b₁) :=
      hfc.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
        fun t ht => ⟨by simpa using ht, by simpa using hq⟩
    have hcont_inv : ContinuousOn (fun t : ℝ => ((t : ℂ) + (q : ℂ) * I - z₀)⁻¹) (Set.uIcc a₁ b₁) :=
      ((Complex.continuous_ofReal.add continuous_const).sub continuous_const).continuousOn.inv₀
        fun t _ => sub_ne_zero.mpr (hne t)
    have hcont_q : ContinuousOn (fun t : ℝ => f ((t : ℂ) + (q : ℂ) * I) /
        ((t : ℂ) + (q : ℂ) * I - z₀)) (Set.uIcc a₁ b₁) :=
      hcont_f.div
        ((Complex.continuous_ofReal.add continuous_const).sub continuous_const).continuousOn
        fun t _ => sub_ne_zero.mpr (hne t)
    rw [hrew, intervalIntegral.integral_sub hcont_q.intervalIntegrable
      (hcont_inv.intervalIntegrable.mul_const (f z₀)), intervalIntegral.integral_mul_const]
  have hsplit_v : ∀ p : ℝ, p ∈ Set.uIcc a₁ b₁ → (∀ s : ℝ, (p : ℂ) + (s : ℂ) * I ≠ z₀) →
      (∫ s in c₁..d₁, dslope f z₀ ((p : ℂ) + (s : ℂ) * I)) =
        (∫ s in c₁..d₁, f ((p : ℂ) + (s : ℂ) * I) / ((p : ℂ) + (s : ℂ) * I - z₀)) -
          (∫ s in c₁..d₁, ((p : ℂ) + (s : ℂ) * I - z₀)⁻¹) * f z₀ := by
    intro p hp hne
    have hrew : (fun s : ℝ => dslope f z₀ ((p : ℂ) + (s : ℂ) * I)) = fun s : ℝ =>
        f ((p : ℂ) + (s : ℂ) * I) / ((p : ℂ) + (s : ℂ) * I - z₀) -
          ((p : ℂ) + (s : ℂ) * I - z₀)⁻¹ * f z₀ := by
      funext s
      rw [dslope_of_ne _ (hne s), slope_def_field]
      ring
    have hcont_f : ContinuousOn (fun s : ℝ => f ((p : ℂ) + (s : ℂ) * I)) (Set.uIcc c₁ d₁) :=
      hfc.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        fun s hs => ⟨by simpa using hp, by simpa using hs⟩
    have hcont_inv : ContinuousOn (fun s : ℝ => ((p : ℂ) + (s : ℂ) * I - z₀)⁻¹) (Set.uIcc c₁ d₁) :=
      ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
        continuous_const).continuousOn.inv₀ fun s _ => sub_ne_zero.mpr (hne s)
    have hcont_q : ContinuousOn (fun s : ℝ => f ((p : ℂ) + (s : ℂ) * I) /
        ((p : ℂ) + (s : ℂ) * I - z₀)) (Set.uIcc c₁ d₁) :=
      hcont_f.div ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
        continuous_const).continuousOn fun s _ => sub_ne_zero.mpr (hne s)
    rw [hrew, intervalIntegral.integral_sub hcont_q.intervalIntegrable
      (hcont_inv.intervalIntegrable.mul_const (f z₀)), intervalIntegral.integral_mul_const]
  rw [hsplit_h c₁ Set.left_mem_uIcc hne_c, hsplit_h d₁ Set.right_mem_uIcc hne_d,
    hsplit_v b₁ Set.right_mem_uIcc hne_b, hsplit_v a₁ Set.left_mem_uIcc hne_a,
    smul_eq_mul, smul_eq_mul] at hzero
  have hwind := integral_boundary_rect_inv_sub ha hb hc hd
  linear_combination hzero + hwind * f z₀

/-- Bounded edge value of `cayleyM`, set to `0` on the measure-zero real line `Im ζ = 0`. -/
private noncomputable def cayleyEdge (α coupling x : ℝ) (ζ : ℂ) : ℂ :=
  if ζ.im = 0 then 0 else cayleyM α coupling x ζ

private theorem norm_cayleyEdge_le_one (α coupling x : ℝ) (ζ : ℂ) :
    ‖cayleyEdge α coupling x ζ‖ ≤ 1 := by
  unfold cayleyEdge
  split_ifs with h0
  · simp
  · exact (norm_cayleyM_lt_one α coupling x h0).le

private theorem cayleyEdge_eq_cayleyM (α coupling x : ℝ) {ζ : ℂ} (hζ : ζ.im ≠ 0) :
    cayleyEdge α coupling x ζ = cayleyM α coupling x ζ := by
  simp [cayleyEdge, hζ]

private theorem cayleyEdge_phase_add_one (α coupling x : ℝ) (ζ : ℂ) :
    cayleyEdge α coupling (x + 1) ζ = cayleyEdge α coupling x ζ := by
  simp [cayleyEdge, cayleyM_phase_add_one]

/-- Integrability of a bounded function on `[a, b]` that is continuous away from `0`. -/
private theorem intervalIntegrable_of_continuousOn_diff_zero {a b C : ℝ} (hab : a ≤ b)
    {f : ℝ → ℂ} (hcont : ContinuousOn f (Set.Icc a b \ {0}))
    (hbd : ∀ s ∈ Set.Icc a b, ‖f s‖ ≤ C) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hmeas_S : MeasurableSet (Set.Icc a b \ ({0} : Set ℝ)) :=
    isClosed_Icc.measurableSet.diff (measurableSet_singleton 0)
  have haesm_S : AEStronglyMeasurable f (volume.restrict (Set.Icc a b \ {0})) :=
    hcont.aestronglyMeasurable hmeas_S
  have hae_eq : (Set.Ioc a b : Set ℝ) =ᵐ[volume] (Set.Icc a b \ {0} : Set ℝ) := by
    have h1 : (Set.Ioc a b : Set ℝ) =ᵐ[volume] Set.Icc a b := MeasureTheory.Ioc_ae_eq_Icc
    have h2 : (Set.Icc a b \ ({0} : Set ℝ) : Set ℝ) =ᵐ[volume] Set.Icc a b :=
      MeasureTheory.sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (by simp))
    exact h1.trans h2.symm
  have haesm : AEStronglyMeasurable f (volume.restrict (Set.Ioc a b)) := by
    rw [MeasureTheory.Measure.restrict_congr_set hae_eq]; exact haesm_S
  have hconst : IntegrableOn (fun _ : ℝ => C) (Set.Ioc a b) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  refine hconst.mono' haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact hbd s (Set.Ioc_subset_Icc_self hs)

/-- Cauchy rectangle boundary integral of `cayleyEdge` on `[a₁, b₁] × [-r, r]`. -/
private noncomputable def rectCauchyInt (α coupling a₁ b₁ r x : ℝ) (z : ℂ) : ℂ :=
  (∫ t in a₁..b₁, cayleyEdge α coupling x ((t : ℂ) - (r : ℂ) * I) /
      ((t : ℂ) - (r : ℂ) * I - z)) -
    (∫ t in a₁..b₁, cayleyEdge α coupling x ((t : ℂ) + (r : ℂ) * I) /
      ((t : ℂ) + (r : ℂ) * I - z)) +
    I * (∫ s in (-r)..r, cayleyEdge α coupling x ((b₁ : ℂ) + (s : ℂ) * I) /
      ((b₁ : ℂ) + (s : ℂ) * I - z)) -
    I * (∫ s in (-r)..r, cayleyEdge α coupling x ((a₁ : ℂ) + (s : ℂ) * I) /
      ((a₁ : ℂ) + (s : ℂ) * I - z))

/-- Formal `z`-derivative of `rectCauchyInt` (replacing `(ζ - z)⁻¹` with `(ζ - z)⁻²`). -/
private noncomputable def rectCauchyIntDeriv (α coupling a₁ b₁ r x : ℝ) (z : ℂ) : ℂ :=
  (∫ t in a₁..b₁, cayleyEdge α coupling x ((t : ℂ) - (r : ℂ) * I) /
      ((t : ℂ) - (r : ℂ) * I - z) ^ 2) -
    (∫ t in a₁..b₁, cayleyEdge α coupling x ((t : ℂ) + (r : ℂ) * I) /
      ((t : ℂ) + (r : ℂ) * I - z) ^ 2) +
    I * (∫ s in (-r)..r, cayleyEdge α coupling x ((b₁ : ℂ) + (s : ℂ) * I) /
      ((b₁ : ℂ) + (s : ℂ) * I - z) ^ 2) -
    I * (∫ s in (-r)..r, cayleyEdge α coupling x ((a₁ : ℂ) + (s : ℂ) * I) /
      ((a₁ : ℂ) + (s : ℂ) * I - z) ^ 2)

/-- Holomorphic Cayley extension on the rectangle `R := (a₁, b₁) ×ℂ (-r, r)`. -/
private noncomputable def cayleyExt (α coupling a₁ b₁ r x : ℝ) (z : ℂ) : ℂ :=
  (2 * Real.pi * I)⁻¹ * rectCauchyInt α coupling a₁ b₁ r x z

/-- Explicit `z`-derivative of `cayleyExt` on `R`. -/
private noncomputable def cayleyExtDeriv (α coupling a₁ b₁ r x : ℝ) (z : ℂ) : ℂ :=
  (2 * Real.pi * I)⁻¹ * rectCauchyIntDeriv α coupling a₁ b₁ r x z

private theorem cayleyExt_phase_add_one (α coupling a₁ b₁ r x : ℝ) (z : ℂ) :
    cayleyExt α coupling a₁ b₁ r (x + 1) z = cayleyExt α coupling a₁ b₁ r x z := by
  simp [cayleyExt, rectCauchyInt, cayleyEdge_phase_add_one]

/-- Reusable dominated-convergence joint continuity for edge integrals with a possible point
discontinuity at `s = 0`. -/
private theorem continuousOn_edge_integral {a b : ℝ} (hab : a ≤ b) {U : Set ℂ} (_hU : IsOpen U)
    {γ : ℝ → ℂ} (hγ_cont : Continuous γ)
    (hγ_im : ∀ s ∈ Set.Icc a b, s ≠ 0 → (γ s).im ≠ 0)
    (hγ_sep : ∀ z₀ ∈ U, ∃ δ > 0, ∀ w ∈ Metric.ball z₀ δ, ∀ s ∈ Set.Icc a b, δ ≤ ‖γ s - w‖)
    (α coupling : ℝ) (k : ℕ) (_hk : 1 ≤ k) :
    ContinuousOn
      (fun p : ℂ × ℝ => ∫ s in a..b, cayleyEdge α coupling p.2 (γ s) / (γ s - p.1) ^ k)
      (U ×ˢ Set.univ) := by
  intro p₀ hp₀
  obtain ⟨δ, hδ_pos, hδ⟩ := hγ_sep p₀.1 hp₀.1
  have hopen_nb : IsOpen (Metric.ball p₀.1 δ ×ˢ (Set.univ : Set ℝ)) :=
    Metric.isOpen_ball.prod isOpen_univ
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt]
  simp_rw [intervalIntegral.integral_of_le hab]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (F := fun (p : ℂ × ℝ) (s : ℝ) => cayleyEdge α coupling p.2 (γ s) / (γ s - p.1) ^ k)
    (l := 𝓝 p₀) (bound := fun _ : ℝ => (1 / δ ^ k)) ?_ ?_ ?_ ?_
  · filter_upwards [hopen_nb.mem_nhds ⟨Metric.mem_ball_self hδ_pos, trivial⟩] with p hp
    have hcont_s : ContinuousOn (fun s : ℝ => cayleyEdge α coupling p.2 (γ s) / (γ s - p.1) ^ k)
        (Set.Icc a b \ {0}) := by
      have hc1 : ContinuousOn (fun s : ℝ => cayleyEdge α coupling p.2 (γ s))
          (Set.Icc a b \ {0}) := by
        have hcm : ContinuousOn (fun s : ℝ => cayleyM α coupling p.2 (γ s))
            (Set.Icc a b \ {0}) := by
          exact continuousOn_comp_prod_right (f := cayleyM α coupling)
            (continuousOn_cayleyM_joint α coupling) hγ_cont.continuousOn continuousOn_const
            fun s hs => hγ_im s hs.1 hs.2
        exact hcm.congr fun s hs => cayleyEdge_eq_cayleyM α coupling p.2 (hγ_im s hs.1 hs.2)
      refine hc1.div ((hγ_cont.sub continuous_const).pow k).continuousOn fun s hs => ?_
      exact pow_ne_zero k (norm_pos_iff.mp (lt_of_lt_of_le hδ_pos (hδ p.1 hp.1 s hs.1)))
    have hint := intervalIntegrable_of_continuousOn_diff_zero hab hcont_s fun s hs => by
      rw [norm_div, norm_pow]
      have h1 := norm_cayleyEdge_le_one α coupling p.2 (γ s)
      have h2 : δ ^ k ≤ ‖γ s - p.1‖ ^ k := pow_le_pow_left₀ hδ_pos.le (hδ p.1 hp.1 s hs) k
      exact (div_le_div_of_nonneg_right h1 (by positivity)).trans
        (div_le_div_of_nonneg_left zero_le_one (by positivity) h2)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hint
    exact hint.aestronglyMeasurable
  · filter_upwards [hopen_nb.mem_nhds ⟨Metric.mem_ball_self hδ_pos, trivial⟩] with p hp
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [norm_div, norm_pow]
    have h1 := norm_cayleyEdge_le_one α coupling p.2 (γ s)
    have h2 : δ ^ k ≤ ‖γ s - p.1‖ ^ k :=
      pow_le_pow_left₀ hδ_pos.le (hδ p.1 hp.1 s (Set.Ioc_subset_Icc_self hs)) k
    exact (div_le_div_of_nonneg_right h1 (by positivity)).trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity) h2)
  · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
  · have hae_ne : ∀ᵐ s ∂volume.restrict (Set.Ioc a b), s ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_ne] with s hs hs0
    have him : (γ s).im ≠ 0 := hγ_im s (Set.Ioc_subset_Icc_self hs) hs0
    have hcont_c : ContinuousAt (fun p : ℂ × ℝ => cayleyEdge α coupling p.2 (γ s)) p₀ := by
      have heq : (fun p : ℂ × ℝ => cayleyEdge α coupling p.2 (γ s)) =
          fun p : ℂ × ℝ => cayleyM α coupling p.2 (γ s) := by
        funext p; exact cayleyEdge_eq_cayleyM α coupling p.2 him
      rw [heq]
      have hopen_im : IsOpen ({z : ℂ | z.im ≠ 0} ×ˢ (Set.univ : Set ℝ)) :=
        (isOpen_ne_fun Complex.continuous_im continuous_const).prod isOpen_univ
      have hcm := (continuousOn_cayleyM_joint α coupling).continuousAt
        (hopen_im.mem_nhds (x := (γ s, p₀.2)) ⟨him, trivial⟩)
      exact ContinuousAt.comp (f := fun p : ℂ × ℝ => (γ s, p.2)) hcm
        (continuous_const.prodMk continuous_snd).continuousAt
    have hne : (γ s - p₀.1) ^ k ≠ 0 :=
      pow_ne_zero k (norm_pos_iff.mp (lt_of_lt_of_le hδ_pos
        (hδ p₀.1 (Metric.mem_ball_self hδ_pos) s (Set.Ioc_subset_Icc_self hs))))
    have hcont_d : ContinuousAt (fun p : ℂ × ℝ => (γ s - p.1) ^ k) p₀ :=
      ((continuous_const.sub continuous_fst).pow k).continuousAt
    exact (hcont_c.div hcont_d hne).tendsto

/-- Reusable differentiation under the integral sign for an edge Cauchy integral. -/
private theorem hasDerivAt_edge_integral {a b : ℝ} (hab : a ≤ b) {z₀ : ℂ}
    {γ : ℝ → ℂ} (hγ_cont : Continuous γ)
    (hγ_im : ∀ s ∈ Set.Icc a b, s ≠ 0 → (γ s).im ≠ 0)
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ : ∀ w ∈ Metric.ball z₀ δ, ∀ s ∈ Set.Icc a b, δ ≤ ‖γ s - w‖)
    (α coupling x : ℝ) :
    HasDerivAt
      (fun w : ℂ => ∫ s in a..b, cayleyEdge α coupling x (γ s) / (γ s - w))
      (∫ s in a..b, cayleyEdge α coupling x (γ s) / (γ s - z₀) ^ 2) z₀ := by
  have hint_k : ∀ (w : ℂ) (k : ℕ), w ∈ Metric.ball z₀ δ →
      IntervalIntegrable
        (fun s : ℝ => cayleyEdge α coupling x (γ s) / (γ s - w) ^ k) volume a b := by
    intro w k hw
    have hcont_s : ContinuousOn (fun s : ℝ => cayleyEdge α coupling x (γ s) / (γ s - w) ^ k)
        (Set.Icc a b \ {0}) := by
      have hc1 : ContinuousOn (fun s : ℝ => cayleyEdge α coupling x (γ s))
          (Set.Icc a b \ {0}) := by
        have hcm : ContinuousOn (fun s : ℝ => cayleyM α coupling x (γ s)) (Set.Icc a b \ {0}) :=
          continuousOn_comp_prod_right (f := cayleyM α coupling)
            (continuousOn_cayleyM_joint α coupling) hγ_cont.continuousOn continuousOn_const
            fun s hs => hγ_im s hs.1 hs.2
        exact hcm.congr fun s hs => cayleyEdge_eq_cayleyM α coupling x (hγ_im s hs.1 hs.2)
      refine hc1.div ((hγ_cont.sub continuous_const).pow k).continuousOn fun s hs =>
        pow_ne_zero k (norm_pos_iff.mp (lt_of_lt_of_le hδ_pos (hδ w hw s hs.1)))
    exact intervalIntegrable_of_continuousOn_diff_zero hab hcont_s fun s hs => by
      rw [norm_div, norm_pow]
      exact (div_le_div_of_nonneg_right (norm_cayleyEdge_le_one α coupling x (γ s))
        (by positivity)).trans
        (div_le_div_of_nonneg_left zero_le_one (by positivity)
          (pow_le_pow_left₀ hδ_pos.le (hδ w hw s hs) k))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w s => cayleyEdge α coupling x (γ s) / (γ s - w))
    (F' := fun w s => cayleyEdge α coupling x (γ s) / (γ s - w) ^ 2)
    (bound := fun _ => 1 / δ ^ 2) (Metric.ball_mem_nhds z₀ hδ_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [Metric.ball_mem_nhds z₀ hδ_pos] with w hw
    rw [Set.uIoc_of_le hab]
    have h1 := hint_k w 1 hw
    simp only [pow_one] at h1
    exact h1.aestronglyMeasurable
  · have h1 := hint_k z₀ 1 (Metric.mem_ball_self hδ_pos)
    simpa only [pow_one] using h1
  · rw [Set.uIoc_of_le hab]
    exact (hint_k z₀ 2 (Metric.mem_ball_self hδ_pos)).aestronglyMeasurable
  · filter_upwards with s hs w hw
    rw [Set.uIoc_of_le hab] at hs
    rw [norm_div, norm_pow]
    exact (div_le_div_of_nonneg_right (norm_cayleyEdge_le_one α coupling x (γ s))
      (by positivity)).trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_left₀ hδ_pos.le (hδ w hw s (Set.Ioc_subset_Icc_self hs)) 2))
  · exact intervalIntegrable_const
  · filter_upwards with s hs w hw
    rw [Set.uIoc_of_le hab] at hs
    have hne : γ s - w ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le hδ_pos (hδ w hw s (Set.Ioc_subset_Icc_self hs)))
    have hd_sub : HasDerivAt (fun u : ℂ => γ s - u) (-1) w := by
      simpa using (hasDerivAt_const w (γ s)).fun_sub (hasDerivAt_id w)
    have hd_inv := hd_sub.inv hne
    have hmul : HasDerivAt (fun u : ℂ => cayleyEdge α coupling x (γ s) / (γ s - u))
        (cayleyEdge α coupling x (γ s) * (- -1 / (γ s - w) ^ 2)) w := by
      simpa [div_eq_mul_inv, Pi.inv_apply] using hd_inv.const_mul (cayleyEdge α coupling x (γ s))
    convert hmul using 1
    ring

/-- Joint continuity of `cayleyExt` and `cayleyExtDeriv` on `R × ℝ`. -/
private theorem continuousOn_cayleyExt_and_deriv (α coupling a₁ b₁ r : ℝ)
    (hab : a₁ < b₁) (hr : 0 < r) :
    let R : Set ℂ := Set.Ioo a₁ b₁ ×ℂ Set.Ioo (-r) r
    ContinuousOn (fun p : ℂ × ℝ => cayleyExt α coupling a₁ b₁ r p.2 p.1) (R ×ˢ Set.univ) ∧
    ContinuousOn (fun p : ℂ × ℝ => cayleyExtDeriv α coupling a₁ b₁ r p.2 p.1) (R ×ˢ Set.univ) := by
  intro R
  have hR_open : IsOpen R := isOpen_Ioo.reProdIm isOpen_Ioo
  have hsep_bot : ∀ z₀ ∈ R, ∃ δ > 0, ∀ w ∈ Metric.ball z₀ δ, ∀ t ∈ Set.Icc a₁ b₁,
      δ ≤ ‖(t : ℂ) - (r : ℂ) * I - w‖ := by
    intro z₀ hz₀
    refine ⟨(z₀.im + r) / 2, by linarith [hz₀.2.1], fun w hw t _ => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have him : |w.im - z₀.im| < (z₀.im + r) / 2 := (Complex.abs_im_le_norm _).trans_lt hw
    have h1 : (z₀.im + r) / 2 ≤ w.im + r := by linarith [(abs_lt.mp him).1]
    have h2 : (((t : ℂ) - (r : ℂ) * I - w).im) = -(w.im + r) := by simp; ring
    have h3 := Complex.abs_im_le_norm ((t : ℂ) - (r : ℂ) * I - w)
    rw [h2, abs_neg, abs_of_pos (by linarith [hz₀.2.1])] at h3
    linarith
  have hsep_top : ∀ z₀ ∈ R, ∃ δ > 0, ∀ w ∈ Metric.ball z₀ δ, ∀ t ∈ Set.Icc a₁ b₁,
      δ ≤ ‖(t : ℂ) + (r : ℂ) * I - w‖ := by
    intro z₀ hz₀
    refine ⟨(r - z₀.im) / 2, by linarith [hz₀.2.2], fun w hw t _ => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have him : |w.im - z₀.im| < (r - z₀.im) / 2 := (Complex.abs_im_le_norm _).trans_lt hw
    have h1 : (r - z₀.im) / 2 ≤ r - w.im := by linarith [(abs_lt.mp him).2]
    have h2 : (((t : ℂ) + (r : ℂ) * I - w).im) = r - w.im := by simp
    have h3 := Complex.abs_im_le_norm ((t : ℂ) + (r : ℂ) * I - w)
    rw [h2, abs_of_pos (by linarith [hz₀.2.2])] at h3
    linarith
  have hsep_right : ∀ z₀ ∈ R, ∃ δ > 0, ∀ w ∈ Metric.ball z₀ δ, ∀ s ∈ Set.Icc (-r) r,
      δ ≤ ‖(b₁ : ℂ) + (s : ℂ) * I - w‖ := by
    intro z₀ hz₀
    refine ⟨(b₁ - z₀.re) / 2, by linarith [hz₀.1.2], fun w hw s _ => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hre : |w.re - z₀.re| < (b₁ - z₀.re) / 2 := (Complex.abs_re_le_norm _).trans_lt hw
    have h1 : (b₁ - z₀.re) / 2 ≤ b₁ - w.re := by linarith [(abs_lt.mp hre).2]
    have h2 : (((b₁ : ℂ) + (s : ℂ) * I - w).re) = b₁ - w.re := by simp
    have h3 := Complex.abs_re_le_norm ((b₁ : ℂ) + (s : ℂ) * I - w)
    rw [h2, abs_of_pos (by linarith [hz₀.1.2])] at h3
    linarith
  have hsep_left : ∀ z₀ ∈ R, ∃ δ > 0, ∀ w ∈ Metric.ball z₀ δ, ∀ s ∈ Set.Icc (-r) r,
      δ ≤ ‖(a₁ : ℂ) + (s : ℂ) * I - w‖ := by
    intro z₀ hz₀
    refine ⟨(z₀.re - a₁) / 2, by linarith [hz₀.1.1], fun w hw s _ => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hre : |w.re - z₀.re| < (z₀.re - a₁) / 2 := (Complex.abs_re_le_norm _).trans_lt hw
    have h1 : (z₀.re - a₁) / 2 ≤ w.re - a₁ := by linarith [(abs_lt.mp hre).1]
    have h2 : (((a₁ : ℂ) + (s : ℂ) * I - w).re) = -(w.re - a₁) := by simp
    have h3 := Complex.abs_re_le_norm ((a₁ : ℂ) + (s : ℂ) * I - w)
    rw [h2, abs_neg, abs_of_pos (by linarith [hz₀.1.1])] at h3
    linarith
  have hmk : ∀ k : ℕ, 1 ≤ k →
      ContinuousOn (fun p : ℂ × ℝ =>
        (2 * Real.pi * I)⁻¹ *
          ((∫ t in a₁..b₁, cayleyEdge α coupling p.2 ((t : ℂ) - (r : ℂ) * I) /
              ((t : ℂ) - (r : ℂ) * I - p.1) ^ k) -
           (∫ t in a₁..b₁, cayleyEdge α coupling p.2 ((t : ℂ) + (r : ℂ) * I) /
              ((t : ℂ) + (r : ℂ) * I - p.1) ^ k) +
           I * (∫ s in (-r)..r, cayleyEdge α coupling p.2 ((b₁ : ℂ) + (s : ℂ) * I) /
              ((b₁ : ℂ) + (s : ℂ) * I - p.1) ^ k) -
           I * (∫ s in (-r)..r, cayleyEdge α coupling p.2 ((a₁ : ℂ) + (s : ℂ) * I) /
              ((a₁ : ℂ) + (s : ℂ) * I - p.1) ^ k))) (R ×ˢ Set.univ) := by
    intro k hk
    have h1 := continuousOn_edge_integral hab.le hR_open
      (γ := fun t : ℝ => (t : ℂ) - (r : ℂ) * I) (Complex.continuous_ofReal.sub continuous_const)
      (fun _ _ _ => by simp [hr.ne']) hsep_bot α coupling k hk
    have h2 := continuousOn_edge_integral hab.le hR_open
      (γ := fun t : ℝ => (t : ℂ) + (r : ℂ) * I) (Complex.continuous_ofReal.add continuous_const)
      (fun _ _ _ => by simp [hr.ne']) hsep_top α coupling k hk
    have h3 := continuousOn_edge_integral (by linarith : -r ≤ r) hR_open
      (γ := fun s : ℝ => (b₁ : ℂ) + (s : ℂ) * I)
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      (fun s _ hs => by simpa using hs) hsep_right α coupling k hk
    have h4 := continuousOn_edge_integral (by linarith : -r ≤ r) hR_open
      (γ := fun s : ℝ => (a₁ : ℂ) + (s : ℂ) * I)
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      (fun s _ hs => by simpa using hs) hsep_left α coupling k hk
    exact continuousOn_const.mul (((h1.sub h2).add (continuousOn_const.mul h3)).sub
      (continuousOn_const.mul h4))
  exact ⟨by simpa [cayleyExt, rectCauchyInt] using hmk 1 le_rfl,
    by simpa [cayleyExtDeriv, rectCauchyIntDeriv] using hmk 2 (by norm_num)⟩

/-- Holomorphicity of `cayleyExt` on `R` with explicit derivative `cayleyExtDeriv`. -/
private theorem hasDerivAt_cayleyExt (α coupling a₁ b₁ r x : ℝ)
    (hab : a₁ < b₁) (hr : 0 < r) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Set.Ioo a₁ b₁ ×ℂ Set.Ioo (-r) r) :
    HasDerivAt (cayleyExt α coupling a₁ b₁ r x)
      (cayleyExtDeriv α coupling a₁ b₁ r x z₀) z₀ := by
  have hd_bot : HasDerivAt
      (fun w => ∫ t in a₁..b₁, cayleyEdge α coupling x ((t : ℂ) - (r : ℂ) * I) /
        ((t : ℂ) - (r : ℂ) * I - w))
      (∫ t in a₁..b₁, cayleyEdge α coupling x ((t : ℂ) - (r : ℂ) * I) /
        ((t : ℂ) - (r : ℂ) * I - z₀) ^ 2) z₀ :=
    hasDerivAt_edge_integral hab.le (Complex.continuous_ofReal.sub continuous_const)
      (fun _ _ _ => by simp [hr.ne']) (δ := (z₀.im + r) / 2) (by linarith [hz₀.2.1])
      (fun w hw t _ => by
        rw [Metric.mem_ball, dist_eq_norm] at hw
        have him : |w.im - z₀.im| < (z₀.im + r) / 2 := (Complex.abs_im_le_norm _).trans_lt hw
        have h1 : (z₀.im + r) / 2 ≤ w.im + r := by linarith [(abs_lt.mp him).1]
        have h2 := Complex.abs_im_le_norm ((t : ℂ) - (r : ℂ) * I - w)
        have h3 : ((t : ℂ) - (r : ℂ) * I - w).im = -(w.im + r) := by simp; ring
        rw [h3, abs_neg, abs_of_pos (by linarith [hz₀.2.1])] at h2
        change (z₀.im + r) / 2 ≤ ‖(t : ℂ) - (r : ℂ) * I - w‖; linarith) α coupling x
  have hd_top : HasDerivAt
      (fun w => ∫ t in a₁..b₁, cayleyEdge α coupling x ((t : ℂ) + (r : ℂ) * I) /
        ((t : ℂ) + (r : ℂ) * I - w))
      (∫ t in a₁..b₁, cayleyEdge α coupling x ((t : ℂ) + (r : ℂ) * I) /
        ((t : ℂ) + (r : ℂ) * I - z₀) ^ 2) z₀ :=
    hasDerivAt_edge_integral hab.le (Complex.continuous_ofReal.add continuous_const)
      (fun _ _ _ => by simp [hr.ne']) (δ := (r - z₀.im) / 2) (by linarith [hz₀.2.2])
      (fun w hw t _ => by
        rw [Metric.mem_ball, dist_eq_norm] at hw
        have him : |w.im - z₀.im| < (r - z₀.im) / 2 := (Complex.abs_im_le_norm _).trans_lt hw
        have h1 : (r - z₀.im) / 2 ≤ r - w.im := by linarith [(abs_lt.mp him).2]
        have h2 := Complex.abs_im_le_norm ((t : ℂ) + (r : ℂ) * I - w)
        have h3 : ((t : ℂ) + (r : ℂ) * I - w).im = r - w.im := by simp
        rw [h3, abs_of_pos (by linarith [hz₀.2.2])] at h2
        change (r - z₀.im) / 2 ≤ ‖(t : ℂ) + (r : ℂ) * I - w‖; linarith) α coupling x
  have hd_right : HasDerivAt
      (fun w => ∫ s in (-r)..r, cayleyEdge α coupling x ((b₁ : ℂ) + (s : ℂ) * I) /
        ((b₁ : ℂ) + (s : ℂ) * I - w))
      (∫ s in (-r)..r, cayleyEdge α coupling x ((b₁ : ℂ) + (s : ℂ) * I) /
        ((b₁ : ℂ) + (s : ℂ) * I - z₀) ^ 2) z₀ :=
    hasDerivAt_edge_integral (by linarith : -r ≤ r)
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      (fun s _ hs => by simpa using hs) (δ := (b₁ - z₀.re) / 2) (by linarith [hz₀.1.2])
      (fun w hw s _ => by
        rw [Metric.mem_ball, dist_eq_norm] at hw
        have hre : |w.re - z₀.re| < (b₁ - z₀.re) / 2 := (Complex.abs_re_le_norm _).trans_lt hw
        have h1 : (b₁ - z₀.re) / 2 ≤ b₁ - w.re := by linarith [(abs_lt.mp hre).2]
        have h2 := Complex.abs_re_le_norm ((b₁ : ℂ) + (s : ℂ) * I - w)
        have h3 : ((b₁ : ℂ) + (s : ℂ) * I - w).re = b₁ - w.re := by simp
        rw [h3, abs_of_pos (by linarith [hz₀.1.2])] at h2
        change (b₁ - z₀.re) / 2 ≤ ‖(b₁ : ℂ) + (s : ℂ) * I - w‖; linarith) α coupling x
  have hd_left : HasDerivAt
      (fun w => ∫ s in (-r)..r, cayleyEdge α coupling x ((a₁ : ℂ) + (s : ℂ) * I) /
        ((a₁ : ℂ) + (s : ℂ) * I - w))
      (∫ s in (-r)..r, cayleyEdge α coupling x ((a₁ : ℂ) + (s : ℂ) * I) /
        ((a₁ : ℂ) + (s : ℂ) * I - z₀) ^ 2) z₀ :=
    hasDerivAt_edge_integral (by linarith : -r ≤ r)
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      (fun s _ hs => by simpa using hs) (δ := (z₀.re - a₁) / 2) (by linarith [hz₀.1.1])
      (fun w hw s _ => by
        rw [Metric.mem_ball, dist_eq_norm] at hw
        have hre : |w.re - z₀.re| < (z₀.re - a₁) / 2 := (Complex.abs_re_le_norm _).trans_lt hw
        have h1 : (z₀.re - a₁) / 2 ≤ w.re - a₁ := by linarith [(abs_lt.mp hre).1]
        have h2 := Complex.abs_re_le_norm ((a₁ : ℂ) + (s : ℂ) * I - w)
        have h3 : ((a₁ : ℂ) + (s : ℂ) * I - w).re = -(w.re - a₁) := by simp
        rw [h3, abs_neg, abs_of_pos (by linarith [hz₀.1.1])] at h2
        change (z₀.re - a₁) / 2 ≤ ‖(a₁ : ℂ) + (s : ℂ) * I - w‖; linarith) α coupling x
  unfold cayleyExt cayleyExtDeriv rectCauchyInt rectCauchyIntDeriv
  exact (((hd_bot.fun_sub hd_top).fun_add (hd_right.const_mul I)).fun_sub
    (hd_left.const_mul I)).const_mul (2 * Real.pi * I)⁻¹

/-- **Exact matching on `R \ ℝ`:** when `L = 0` on `(a, b)` and `[a₁, b₁] ⊂ (a, b)`,
`cayleyExt` coincides with `cayleyM` at every `z₀ ∈ R \ ℝ` and every `x ∈ ℝ`! -/
private theorem cayleyExt_eq_cayleyM_of_im_ne_zero (α coupling : ℝ) {a b a₁ b₁ r : ℝ}
    (ha : a < a₁) (hab : a₁ < b₁) (hb : b₁ < b) (hr : 0 < r)
    (hL0 : ∀ E ∈ Set.Ioo a b, lyapunovExponent α coupling E = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Set.Ioo a₁ b₁ ×ℂ Set.Ioo (-r) r) (him : z₀.im ≠ 0) (x : ℝ) :
    cayleyExt α coupling a₁ b₁ r x z₀ = cayleyM α coupling x z₀ := by
  obtain ⟨ρ, K, hρ_pos, hK_nn, hK⟩ :=
    exists_integral_cayleyM_sub_bound α coupling ha hab.le hb hL0
  set d₀ : ℝ := min (min (z₀.re - a₁) (b₁ - z₀.re)) (min (r - |z₀.im|) (|z₀.im| / 2))
  have hd₀_pos : 0 < d₀ := by
    have h1 : |z₀.im| < r := abs_lt.mpr hz₀.2
    have h2 : 0 < |z₀.im| := abs_pos.mpr him
    exact lt_min (lt_min (by linarith [hz₀.1.1]) (by linarith [hz₀.1.2]))
      (lt_min (by linarith) (by linarith))
  -- Step 1: for every `0 < ε < min ρ d₀`, show `∫₀¹ ‖2πi cayleyM - rectCauchyInt‖ ≤ C₁ √ε + C₂ ε`.
  have hε_bound : ∀ ε : ℝ, 0 < ε → ε < min ρ d₀ →
      (∫ u in (0 : ℝ)..1,
        ‖2 * Real.pi * I * cayleyM α coupling u z₀ -
          rectCauchyInt α coupling a₁ b₁ r u z₀‖) ≤
        ((b₁ - a₁) * K / d₀) * Real.sqrt ε +
          (4 / d₀ + 2 * (b₁ - a₁) / d₀ ^ 2) * ε := by
    intro ε hε hε_lt
    have hε_ρ : ε ≤ ρ := (hε_lt.trans_le (min_le_left _ _)).le
    have hε_d₀ : ε < d₀ := hε_lt.trans_le (min_le_right _ _)
    have hε_r : ε < r := by
      have h1 : d₀ ≤ r - |z₀.im| := (min_le_right _ _).trans (min_le_left _ _)
      linarith [abs_nonneg z₀.im]
    have hε_im : ε < |z₀.im| / 2 := hε_d₀.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hsep_v : ∀ s : ℝ, d₀ ≤ ‖(b₁ : ℂ) + (s : ℂ) * I - z₀‖ ∧
        d₀ ≤ ‖(a₁ : ℂ) + (s : ℂ) * I - z₀‖ := fun s => by
      constructor
      · have h1 := Complex.abs_re_le_norm ((b₁ : ℂ) + (s : ℂ) * I - z₀)
        have h2 : ((b₁ : ℂ) + (s : ℂ) * I - z₀).re = b₁ - z₀.re := by simp
        rw [h2, abs_of_pos (by linarith [hz₀.1.2])] at h1
        exact ((min_le_left _ _).trans (min_le_right _ _)).trans h1
      · have h1 := Complex.abs_re_le_norm ((a₁ : ℂ) + (s : ℂ) * I - z₀)
        have h2 : ((a₁ : ℂ) + (s : ℂ) * I - z₀).re = -(z₀.re - a₁) := by simp
        rw [h2, abs_neg, abs_of_pos (by linarith [hz₀.1.1])] at h1
        exact ((min_le_left _ _).trans (min_le_left _ _)).trans h1
    have hsep_h : ∀ t : ℝ, d₀ ≤ ‖(t : ℂ) + (ε : ℂ) * I - z₀‖ ∧
        d₀ ≤ ‖(t : ℂ) - (ε : ℂ) * I - z₀‖ := fun t => by
      have h1 : |z₀.im| / 2 ≤ |ε - z₀.im| := by
        rcases lt_or_gt_of_ne him with hneg | hpos
        · rw [abs_of_neg hneg] at hε_im ⊢
          rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_pos hpos] at hε_im ⊢
          rw [abs_of_neg (by linarith)]; linarith
      have h2 : |z₀.im| / 2 ≤ |-ε - z₀.im| := by
        rcases lt_or_gt_of_ne him with hneg | hpos
        · rw [abs_of_neg hneg] at hε_im ⊢
          rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_pos hpos] at hε_im ⊢
          rw [abs_of_neg (by linarith)]; linarith
      have hd_half : d₀ ≤ |z₀.im| / 2 := (min_le_right _ _).trans (min_le_right _ _)
      constructor
      · have h3 := Complex.abs_im_le_norm ((t : ℂ) + (ε : ℂ) * I - z₀)
        have h4 : ((t : ℂ) + (ε : ℂ) * I - z₀).im = ε - z₀.im := by simp
        rw [h4] at h3; linarith
      · have h3 := Complex.abs_im_le_norm ((t : ℂ) - (ε : ℂ) * I - z₀)
        have h4 : ((t : ℂ) - (ε : ℂ) * I - z₀).im = -ε - z₀.im := by simp
        rw [h4] at h3; linarith
    -- Pointwise identity for each `u ∈ ℝ` by splitting `[-r, r]` at `±ε` and Cauchy's formula.
    have hpt_id : ∀ u : ℝ,
        2 * Real.pi * I * cayleyM α coupling u z₀ - rectCauchyInt α coupling a₁ b₁ r u z₀ =
          (∫ t in a₁..b₁,
              (cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) / ((t : ℂ) + (ε : ℂ) * I - z₀) -
                cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I) / ((t : ℂ) - (ε : ℂ) * I - z₀))) -
            I * (∫ s in (-ε)..ε, cayleyEdge α coupling u ((b₁ : ℂ) + (s : ℂ) * I) /
              ((b₁ : ℂ) + (s : ℂ) * I - z₀)) +
            I * (∫ s in (-ε)..ε, cayleyEdge α coupling u ((a₁ : ℂ) + (s : ℂ) * I) /
              ((a₁ : ℂ) + (s : ℂ) * I - z₀)) := by
      intro u
      have hpos_sub : Set.uIcc a₁ b₁ ×ℂ Set.uIcc ε r ⊆ {z : ℂ | 0 < z.im} := by
        intro z hz; rw [Set.uIcc_of_le hε_r.le] at hz; change 0 < z.im; linarith [hz.2.1]
      have hneg_sub : Set.uIcc a₁ b₁ ×ℂ Set.uIcc (-r) (-ε) ⊆ {z : ℂ | z.im < 0} := by
        intro z hz; rw [Set.uIcc_of_le (by linarith : -r ≤ -ε)] at hz
        change z.im < 0; linarith [hz.2.2]
      have hdiff_pos : DifferentiableOn ℂ (cayleyM α coupling u) (Set.uIcc a₁ b₁ ×ℂ Set.uIcc ε r) :=
        (differentiableOn_cayleyM_pos α coupling u).mono hpos_sub
      have hdiff_neg :
          DifferentiableOn ℂ (cayleyM α coupling u) (Set.uIcc a₁ b₁ ×ℂ Set.uIcc (-r) (-ε)) :=
        (differentiableOn_cayleyM_neg α coupling u).mono hneg_sub
      have hsum_rects :
          ((∫ t in a₁..b₁, cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) /
              ((t : ℂ) + (ε : ℂ) * I - z₀)) -
           (∫ t in a₁..b₁, cayleyM α coupling u ((t : ℂ) + (r : ℂ) * I) /
              ((t : ℂ) + (r : ℂ) * I - z₀)) +
           I * (∫ s in ε..r, cayleyM α coupling u ((b₁ : ℂ) + (s : ℂ) * I) /
              ((b₁ : ℂ) + (s : ℂ) * I - z₀)) -
           I * (∫ s in ε..r, cayleyM α coupling u ((a₁ : ℂ) + (s : ℂ) * I) /
              ((a₁ : ℂ) + (s : ℂ) * I - z₀))) +
          ((∫ t in a₁..b₁, cayleyM α coupling u ((t : ℂ) + ((-r : ℝ) : ℂ) * I) /
              ((t : ℂ) + ((-r : ℝ) : ℂ) * I - z₀)) -
           (∫ t in a₁..b₁, cayleyM α coupling u ((t : ℂ) + ((-ε : ℝ) : ℂ) * I) /
              ((t : ℂ) + ((-ε : ℝ) : ℂ) * I - z₀)) +
           I * (∫ s in (-r)..(-ε), cayleyM α coupling u ((b₁ : ℂ) + (s : ℂ) * I) /
              ((b₁ : ℂ) + (s : ℂ) * I - z₀)) -
           I * (∫ s in (-r)..(-ε), cayleyM α coupling u ((a₁ : ℂ) + (s : ℂ) * I) /
              ((a₁ : ℂ) + (s : ℂ) * I - z₀))) =
          2 * Real.pi * I * cayleyM α coupling u z₀ := by
        rcases lt_or_gt_of_ne him with hneg | hpos
        · have hz_neg : -r < z₀.im ∧ z₀.im < -ε := by
            rw [abs_of_neg hneg] at hε_im; exact ⟨hz₀.2.1, by linarith⟩
          have htop0 : (∫ t in a₁..b₁, cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) /
                ((t : ℂ) + (ε : ℂ) * I - z₀)) -
              (∫ t in a₁..b₁, cayleyM α coupling u ((t : ℂ) + (r : ℂ) * I) /
                ((t : ℂ) + (r : ℂ) * I - z₀)) +
              I * (∫ s in ε..r, cayleyM α coupling u ((b₁ : ℂ) + (s : ℂ) * I) /
                ((b₁ : ℂ) + (s : ℂ) * I - z₀)) -
              I * (∫ s in ε..r, cayleyM α coupling u ((a₁ : ℂ) + (s : ℂ) * I) /
                ((a₁ : ℂ) + (s : ℂ) * I - z₀)) = 0 := by
            have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
              (fun ζ => cayleyM α coupling u ζ / (ζ - z₀))
              ((a₁ : ℂ) + (ε : ℂ) * I) ((b₁ : ℂ) + (r : ℂ) * I)
              (by
                have hre1 : ((a₁ : ℂ) + (ε : ℂ) * I).re = a₁ := by simp
                have him1 : ((a₁ : ℂ) + (ε : ℂ) * I).im = ε := by simp
                have hre2 : ((b₁ : ℂ) + (r : ℂ) * I).re = b₁ := by simp
                have him2 : ((b₁ : ℂ) + (r : ℂ) * I).im = r := by simp
                rw [hre1, him1, hre2, him2]
                refine hdiff_pos.div (differentiableOn_id.sub (differentiableOn_const z₀))
                  fun ζ hζ => ?_
                have himζ : 0 < ζ.im := hpos_sub hζ
                intro hsub
                have := congrArg Complex.im (sub_eq_zero.mp hsub); linarith)
            simpa [smul_eq_mul] using h0
          have hbot := cauchy_rect_formula hz₀.1.1 hz₀.1.2 hz_neg.1 hz_neg.2
            hdiff_neg.continuousOn (hdiff_neg.mono fun ζ hζ =>
              ⟨by rw [Set.uIcc_of_le hab.le]; exact Set.Ioo_subset_Icc_self hζ.1,
               by rw [Set.uIcc_of_le (by linarith : -r ≤ -ε)]; exact Set.Ioo_subset_Icc_self hζ.2⟩)
          rw [htop0, zero_add, hbot]
        · have hz_pos : ε < z₀.im ∧ z₀.im < r := by
            rw [abs_of_pos hpos] at hε_im; exact ⟨by linarith, hz₀.2.2⟩
          have hbot0 : (∫ t in a₁..b₁, cayleyM α coupling u ((t : ℂ) + ((-r : ℝ) : ℂ) * I) /
                ((t : ℂ) + ((-r : ℝ) : ℂ) * I - z₀)) -
              (∫ t in a₁..b₁, cayleyM α coupling u ((t : ℂ) + ((-ε : ℝ) : ℂ) * I) /
                ((t : ℂ) + ((-ε : ℝ) : ℂ) * I - z₀)) +
              I * (∫ s in (-r)..(-ε), cayleyM α coupling u ((b₁ : ℂ) + (s : ℂ) * I) /
                ((b₁ : ℂ) + (s : ℂ) * I - z₀)) -
              I * (∫ s in (-r)..(-ε), cayleyM α coupling u ((a₁ : ℂ) + (s : ℂ) * I) /
                ((a₁ : ℂ) + (s : ℂ) * I - z₀)) = 0 := by
            have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
              (fun ζ => cayleyM α coupling u ζ / (ζ - z₀))
              ((a₁ : ℂ) + ((-r : ℝ) : ℂ) * I) ((b₁ : ℂ) + ((-ε : ℝ) : ℂ) * I)
              (by
                have hre1 : ((a₁ : ℂ) + ((-r : ℝ) : ℂ) * I).re = a₁ := by simp
                have him1 : ((a₁ : ℂ) + ((-r : ℝ) : ℂ) * I).im = -r := by simp
                have hre2 : ((b₁ : ℂ) + ((-ε : ℝ) : ℂ) * I).re = b₁ := by simp
                have him2 : ((b₁ : ℂ) + ((-ε : ℝ) : ℂ) * I).im = -ε := by simp
                rw [hre1, him1, hre2, him2]
                refine hdiff_neg.div (differentiableOn_id.sub (differentiableOn_const z₀))
                  fun ζ hζ => ?_
                have himζ : ζ.im < 0 := hneg_sub hζ
                intro hsub
                have := congrArg Complex.im (sub_eq_zero.mp hsub); linarith)
            simpa [smul_eq_mul] using h0
          have htop := cauchy_rect_formula hz₀.1.1 hz₀.1.2 hz_pos.1 hz_pos.2
            hdiff_pos.continuousOn (hdiff_pos.mono fun ζ hζ =>
              ⟨by rw [Set.uIcc_of_le hab.le]; exact Set.Ioo_subset_Icc_self hζ.1,
               by rw [Set.uIcc_of_le hε_r.le]; exact Set.Ioo_subset_Icc_self hζ.2⟩)
          rw [hbot0, add_zero, htop]
      -- Rewrite `cayleyM` to `cayleyEdge` on the outer segments and split `[-r, r]`.
      have hv_split : ∀ (p : ℝ), (∀ s : ℝ, d₀ ≤ ‖(p : ℂ) + (s : ℂ) * I - z₀‖) →
          (∫ s in (-r)..r, cayleyEdge α coupling u ((p : ℂ) + (s : ℂ) * I) /
              ((p : ℂ) + (s : ℂ) * I - z₀)) =
          (∫ s in (-r)..(-ε), cayleyM α coupling u ((p : ℂ) + (s : ℂ) * I) /
              ((p : ℂ) + (s : ℂ) * I - z₀)) +
          (∫ s in (-ε)..ε, cayleyEdge α coupling u ((p : ℂ) + (s : ℂ) * I) /
              ((p : ℂ) + (s : ℂ) * I - z₀)) +
          (∫ s in ε..r, cayleyM α coupling u ((p : ℂ) + (s : ℂ) * I) /
              ((p : ℂ) + (s : ℂ) * I - z₀)) := by
        intro p hp
        have hint : ∀ c d : ℝ, c ≤ d →
            IntervalIntegrable (fun s : ℝ => cayleyEdge α coupling u ((p : ℂ) + (s : ℂ) * I) /
              ((p : ℂ) + (s : ℂ) * I - z₀)) volume c d := by
          intro c d hcd
          have hcs : ContinuousOn (fun s : ℝ => cayleyEdge α coupling u ((p : ℂ) + (s : ℂ) * I) /
              ((p : ℂ) + (s : ℂ) * I - z₀)) (Set.Icc c d \ {0}) := by
            have hc1 : ContinuousOn (fun s : ℝ => cayleyEdge α coupling u ((p : ℂ) + (s : ℂ) * I))
                (Set.Icc c d \ {0}) := by
              have hcm : ContinuousOn (fun s : ℝ => cayleyM α coupling u ((p : ℂ) + (s : ℂ) * I))
                  (Set.Icc c d \ {0}) :=
                continuousOn_comp_prod_right (f := cayleyM α coupling)
                  (continuousOn_cayleyM_joint α coupling)
                  (continuous_const.add
                    (Complex.continuous_ofReal.mul continuous_const)).continuousOn
                  continuousOn_const fun s hs => by simpa using hs.2
              exact hcm.congr fun s hs => cayleyEdge_eq_cayleyM α coupling u (by simpa using hs.2)
            exact hc1.div ((continuous_const.add
              (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const).continuousOn
              fun s _ => norm_pos_iff.mp (lt_of_lt_of_le hd₀_pos (hp s))
          exact intervalIntegrable_of_continuousOn_diff_zero hcd hcs fun s _ => by
            rw [norm_div]
            exact (div_le_div_of_nonneg_right (norm_cayleyEdge_le_one α coupling u _)
              (norm_nonneg _)).trans (div_le_div_of_nonneg_left zero_le_one hd₀_pos (hp s))
        have hs1 := (intervalIntegral.integral_add_adjacent_intervals
          (hint (-r) (-ε) (by linarith)) (hint (-ε) ε (by linarith))).symm
        have hs2 := (intervalIntegral.integral_add_adjacent_intervals
          (hint (-r) ε (by linarith)) (hint ε r hε_r.le)).symm
        rw [hs2, hs1]
        have hcong1 : (∫ s in (-r)..(-ε), cayleyEdge α coupling u ((p : ℂ) + (s : ℂ) * I) /
              ((p : ℂ) + (s : ℂ) * I - z₀)) =
            ∫ s in (-r)..(-ε), cayleyM α coupling u ((p : ℂ) + (s : ℂ) * I) /
              ((p : ℂ) + (s : ℂ) * I - z₀) :=
          intervalIntegral.integral_congr fun s hs => by
            rw [Set.uIcc_of_le (by linarith : -r ≤ -ε)] at hs
            rw [cayleyEdge_eq_cayleyM α coupling u (by simp; linarith [hs.2])]
        have hcong2 : (∫ s in ε..r, cayleyEdge α coupling u ((p : ℂ) + (s : ℂ) * I) /
              ((p : ℂ) + (s : ℂ) * I - z₀)) =
            ∫ s in ε..r, cayleyM α coupling u ((p : ℂ) + (s : ℂ) * I) /
              ((p : ℂ) + (s : ℂ) * I - z₀) :=
          intervalIntegral.integral_congr fun s hs => by
            rw [Set.uIcc_of_le hε_r.le] at hs
            rw [cayleyEdge_eq_cayleyM α coupling u (by simp; linarith [hs.1])]
        rw [hcong1, hcong2]
      have hh_bot : (∫ t in a₁..b₁, cayleyEdge α coupling u ((t : ℂ) - (r : ℂ) * I) /
            ((t : ℂ) - (r : ℂ) * I - z₀)) =
          ∫ t in a₁..b₁, cayleyM α coupling u ((t : ℂ) + ((-r : ℝ) : ℂ) * I) /
            ((t : ℂ) + ((-r : ℝ) : ℂ) * I - z₀) :=
        intervalIntegral.integral_congr fun t _ => by
          have heq : (t : ℂ) - (r : ℂ) * I = (t : ℂ) + ((-r : ℝ) : ℂ) * I := by push_cast; ring
          rw [heq, cayleyEdge_eq_cayleyM α coupling u (by simp [hr.ne'])]
      have hh_top : (∫ t in a₁..b₁, cayleyEdge α coupling u ((t : ℂ) + (r : ℂ) * I) /
            ((t : ℂ) + (r : ℂ) * I - z₀)) =
          ∫ t in a₁..b₁, cayleyM α coupling u ((t : ℂ) + (r : ℂ) * I) /
            ((t : ℂ) + (r : ℂ) * I - z₀) :=
        intervalIntegral.integral_congr fun t _ => by
          rw [cayleyEdge_eq_cayleyM α coupling u (by simp [hr.ne'])]
      have hh_sub : (∫ t in a₁..b₁, cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) /
              ((t : ℂ) + (ε : ℂ) * I - z₀)) -
            (∫ t in a₁..b₁, cayleyM α coupling u ((t : ℂ) + ((-ε : ℝ) : ℂ) * I) /
              ((t : ℂ) + ((-ε : ℝ) : ℂ) * I - z₀)) =
          ∫ t in a₁..b₁,
            (cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) / ((t : ℂ) + (ε : ℂ) * I - z₀) -
              cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I) / ((t : ℂ) - (ε : ℂ) * I - z₀)) := by
        have hrew : (fun t : ℝ => cayleyM α coupling u ((t : ℂ) + ((-ε : ℝ) : ℂ) * I) /
            ((t : ℂ) + ((-ε : ℝ) : ℂ) * I - z₀)) =
          fun t : ℝ => cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I) /
            ((t : ℂ) - (ε : ℂ) * I - z₀) := by funext t; push_cast; ring_nf
        rw [hrew]
        have hc1 : ContinuousOn (fun t : ℝ => cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) /
            ((t : ℂ) + (ε : ℂ) * I - z₀)) (Set.uIcc a₁ b₁) := by
          have hcm : ContinuousOn (fun t : ℝ => cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I))
              (Set.uIcc a₁ b₁) :=
            hdiff_pos.continuousOn.comp
              (Complex.continuous_ofReal.add continuous_const).continuousOn
              fun t ht => ⟨by simpa using ht, by
                rw [Set.uIcc_of_le hε_r.le]
                simp only [Set.mem_preimage, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
                  Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero,
                  zero_add, Set.mem_Icc, le_rfl, true_and]
                exact hε_r.le⟩
          exact hcm.div
            ((Complex.continuous_ofReal.add continuous_const).sub continuous_const).continuousOn
            fun t _ => norm_pos_iff.mp (lt_of_lt_of_le hd₀_pos (hsep_h t).1)
        have hc2 : ContinuousOn (fun t : ℝ => cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I) /
            ((t : ℂ) - (ε : ℂ) * I - z₀)) (Set.uIcc a₁ b₁) := by
          have hcm : ContinuousOn (fun t : ℝ => cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I))
              (Set.uIcc a₁ b₁) :=
            hdiff_neg.continuousOn.comp
              (Complex.continuous_ofReal.sub continuous_const).continuousOn
              fun t ht => ⟨by simpa using ht, by
                rw [Set.uIcc_of_le (by linarith : -r ≤ -ε)]; simp; linarith⟩
          exact hcm.div ((Complex.continuous_ofReal.sub continuous_const).sub
            continuous_const).continuousOn fun t _ =>
              norm_pos_iff.mp (lt_of_lt_of_le hd₀_pos (hsep_h t).2)
        exact (intervalIntegral.integral_sub hc1.intervalIntegrable hc2.intervalIntegrable).symm
      rw [← hsum_rects]
      unfold rectCauchyInt
      rw [hh_bot, hh_top, hv_split b₁ (fun s => (hsep_v s).1), hv_split a₁ (fun s => (hsep_v s).2),
        ← hh_sub]
      ring
    -- Step 1b: bound `‖LHS u‖` pointwise by `(1/d₀) ∫ ‖Δcayley‖ + (4/d₀ + 2(b₁-a₁)/d₀²) ε`.
    have hpt_bd : ∀ u : ℝ,
        ‖2 * Real.pi * I * cayleyM α coupling u z₀ - rectCauchyInt α coupling a₁ b₁ r u z₀‖ ≤
          (1 / d₀) * (∫ t in a₁..b₁,
            ‖cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) -
              cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I)‖) +
          (4 / d₀ + 2 * (b₁ - a₁) / d₀ ^ 2) * ε := by
      intro u
      rw [hpt_id u]
      have hv_bd : ∀ (p : ℝ), (∀ s : ℝ, d₀ ≤ ‖(p : ℂ) + (s : ℂ) * I - z₀‖) →
          ‖I * (∫ s in (-ε)..ε, cayleyEdge α coupling u ((p : ℂ) + (s : ℂ) * I) /
            ((p : ℂ) + (s : ℂ) * I - z₀))‖ ≤ 2 * ε / d₀ := by
        intro p hp
        rw [norm_mul, Complex.norm_I, one_mul]
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun s : ℝ => cayleyEdge α coupling u ((p : ℂ) + (s : ℂ) * I) /
            ((p : ℂ) + (s : ℂ) * I - z₀)) (a := -ε) (b := ε) (C := 1 / d₀) fun s _ => by
            rw [norm_div]
            exact (div_le_div_of_nonneg_right (norm_cayleyEdge_le_one α coupling u _)
              (norm_nonneg _)).trans (div_le_div_of_nonneg_left zero_le_one hd₀_pos (hp s))
        rw [show |ε - -ε| = 2 * ε by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring] at hle
        linarith [show (1 / d₀) * (2 * ε) = 2 * ε / d₀ by ring]
      have hh_bd : ‖∫ t in a₁..b₁,
            (cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) / ((t : ℂ) + (ε : ℂ) * I - z₀) -
              cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I) / ((t : ℂ) - (ε : ℂ) * I - z₀))‖ ≤
          (1 / d₀) * (∫ t in a₁..b₁,
            ‖cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) -
              cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I)‖) +
          (2 * (b₁ - a₁) / d₀ ^ 2) * ε := by
        have htri : ∀ t : ℝ,
            ‖cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) / ((t : ℂ) + (ε : ℂ) * I - z₀) -
              cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I) / ((t : ℂ) - (ε : ℂ) * I - z₀)‖ ≤
            (1 / d₀) * ‖cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) -
                cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I)‖ +
              2 * ε / d₀ ^ 2 := by
          intro t
          set A : ℂ := (t : ℂ) + (ε : ℂ) * I - z₀
          set B : ℂ := (t : ℂ) - (ε : ℂ) * I - z₀
          have hA : d₀ ≤ ‖A‖ := (hsep_h t).1
          have hB : d₀ ≤ ‖B‖ := (hsep_h t).2
          have hAne : A ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hd₀_pos hA)
          have hBne : B ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hd₀_pos hB)
          have hsplit : cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) / A -
              cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I) / B =
            (cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) -
              cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I)) / A +
            cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I) * (B - A) / (A * B) := by
            field_simp [hAne, hBne]; ring
          rw [hsplit]
          have h1 := norm_add_le
            ((cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) -
              cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I)) / A)
            (cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I) * (B - A) / (A * B))
          have h2 : ‖(cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) -
              cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I)) / A‖ ≤
              (1 / d₀) * ‖cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) -
                cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I)‖ := by
            rw [norm_div, one_div, inv_mul_eq_div]
            exact div_le_div_of_nonneg_left (norm_nonneg _) hd₀_pos hA
          have hBA : ‖B - A‖ = 2 * ε := by
            have heq : B - A = -((2 * ε : ℝ) : ℂ) * I := by
              dsimp only [A, B]; push_cast; ring
            rw [heq, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one,
              Real.norm_eq_abs, abs_of_pos (by linarith)]
          have h3 : ‖cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I) * (B - A) / (A * B)‖ ≤
              2 * ε / d₀ ^ 2 := by
            rw [norm_div, norm_mul, norm_mul, hBA]
            have hc := (norm_cayleyM_lt_one α coupling u (z := (t : ℂ) - (ε : ℂ) * I)
              (by simp [hε.ne'])).le
            have hnum : ‖cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I)‖ * (2 * ε) ≤ 2 * ε := by
              nlinarith
            have hden : d₀ ^ 2 ≤ ‖A‖ * ‖B‖ := by nlinarith
            exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
          linarith
        have hcm1 : Continuous fun t : ℝ => cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) :=
          continuous_comp_prod_right (f := cayleyM α coupling)
            (continuousOn_cayleyM_joint α coupling)
            (Complex.continuous_ofReal.add continuous_const) continuous_const
            fun _ => by simp [hε.ne']
        have hcm2 : Continuous fun t : ℝ => cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I) :=
          continuous_comp_prod_right (f := cayleyM α coupling)
            (continuousOn_cayleyM_joint α coupling)
            (Complex.continuous_ofReal.sub continuous_const) continuous_const
            fun _ => by simp [hε.ne']
        have hcn : Continuous fun t : ℝ =>
            ‖cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) -
              cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I)‖ := (hcm1.sub hcm2).norm
        have hint_lhs : IntervalIntegrable (fun t : ℝ =>
            ‖cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) / ((t : ℂ) + (ε : ℂ) * I - z₀) -
              cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I) / ((t : ℂ) - (ε : ℂ) * I - z₀)‖)
            volume a₁ b₁ :=
          (((hcm1.div ((Complex.continuous_ofReal.add continuous_const).sub continuous_const)
              fun t => norm_pos_iff.mp (lt_of_lt_of_le hd₀_pos (hsep_h t).1)).sub
            (hcm2.div ((Complex.continuous_ofReal.sub continuous_const).sub continuous_const)
              fun t => norm_pos_iff.mp
                (lt_of_lt_of_le hd₀_pos (hsep_h t).2))).norm).intervalIntegrable a₁ b₁
        have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hab.le
          (f := fun t : ℝ =>
            cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) / ((t : ℂ) + (ε : ℂ) * I - z₀) -
              cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I) / ((t : ℂ) - (ε : ℂ) * I - z₀))
        have h2 := intervalIntegral.integral_mono_on (μ := volume) hab.le hint_lhs
          (((continuous_const.mul hcn).add continuous_const).intervalIntegrable a₁ b₁)
          fun t _ => htri t
        simp only [Pi.add_apply, Pi.mul_apply] at h2
        rw [intervalIntegral.integral_add ((hcn.intervalIntegrable a₁ b₁).const_mul (1 / d₀))
          intervalIntegrable_const, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul] at h2
        linarith [show (b₁ - a₁) * (2 * ε / d₀ ^ 2) = 2 * (b₁ - a₁) / d₀ ^ 2 * ε by ring]
      have htri_all := norm_add_le
        ((∫ t in a₁..b₁,
            (cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) / ((t : ℂ) + (ε : ℂ) * I - z₀) -
              cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I) / ((t : ℂ) - (ε : ℂ) * I - z₀))) -
          I * (∫ s in (-ε)..ε, cayleyEdge α coupling u ((b₁ : ℂ) + (s : ℂ) * I) /
            ((b₁ : ℂ) + (s : ℂ) * I - z₀)))
        (I * (∫ s in (-ε)..ε, cayleyEdge α coupling u ((a₁ : ℂ) + (s : ℂ) * I) /
          ((a₁ : ℂ) + (s : ℂ) * I - z₀)))
      have htri_sub := norm_sub_le
        (∫ t in a₁..b₁,
          (cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) / ((t : ℂ) + (ε : ℂ) * I - z₀) -
            cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I) / ((t : ℂ) - (ε : ℂ) * I - z₀)))
        (I * (∫ s in (-ε)..ε, cayleyEdge α coupling u ((b₁ : ℂ) + (s : ℂ) * I) /
          ((b₁ : ℂ) + (s : ℂ) * I - z₀)))
      have hv1 := hv_bd b₁ (fun s => (hsep_v s).1)
      have hv2 := hv_bd a₁ (fun s => (hsep_v s).2)
      have hrew : 2 * ε / d₀ + 2 * ε / d₀ + 2 * (b₁ - a₁) / d₀ ^ 2 * ε =
          (4 / d₀ + 2 * (b₁ - a₁) / d₀ ^ 2) * ε := by ring
      linarith
    -- Step 1c: integrate over `u ∈ [0, 1]` and swap integrals by Fubini!
    have hcont_diff_2d : Continuous fun q : ℝ × ℝ =>
        ‖cayleyM α coupling q.1 ((q.2 : ℂ) + (ε : ℂ) * I) -
          cayleyM α coupling q.1 ((q.2 : ℂ) - (ε : ℂ) * I)‖ := by
      have h1 : Continuous fun q : ℝ × ℝ => cayleyM α coupling q.1 ((q.2 : ℂ) + (ε : ℂ) * I) :=
        continuous_comp_prod_right (f := cayleyM α coupling)
          (continuousOn_cayleyM_joint α coupling)
          ((Complex.continuous_ofReal.comp continuous_snd).add continuous_const)
          continuous_fst fun _ => by simp [hε.ne']
      have h2 : Continuous fun q : ℝ × ℝ => cayleyM α coupling q.1 ((q.2 : ℂ) - (ε : ℂ) * I) :=
        continuous_comp_prod_right (f := cayleyM α coupling)
          (continuousOn_cayleyM_joint α coupling)
          ((Complex.continuous_ofReal.comp continuous_snd).sub continuous_const)
          continuous_fst fun _ => by simp [hε.ne']
      exact (h1.sub h2).norm
    have hint_prod : MeasureTheory.Integrable
        (Function.uncurry fun u t : ℝ =>
          ‖cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) -
            cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I)‖)
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (volume.restrict (Set.Ioc a₁ b₁))) := by
      rw [MeasureTheory.Measure.prod_restrict]
      exact (hcont_diff_2d.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have hfub : (∫ u in (0 : ℝ)..1, ∫ t in a₁..b₁,
          ‖cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) -
            cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I)‖) =
        ∫ t in a₁..b₁, ∫ u in (0 : ℝ)..1,
          ‖cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) -
            cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I)‖ := by
      simp_rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hab.le]
      exact MeasureTheory.integral_integral_swap hint_prod
    have hcont_lhs_u : Continuous fun u : ℝ =>
        ‖2 * Real.pi * I * cayleyM α coupling u z₀ - rectCauchyInt α coupling a₁ b₁ r u z₀‖ := by
      have h1 : Continuous fun u : ℝ => cayleyM α coupling u z₀ :=
        continuous_slice_right (f := cayleyM α coupling) (continuousOn_cayleyM_joint α coupling) him
      have h2 : Continuous fun u : ℝ => cayleyExt α coupling a₁ b₁ r u z₀ :=
        continuous_slice_right (f := cayleyExt α coupling a₁ b₁ r)
          (continuousOn_cayleyExt_and_deriv α coupling a₁ b₁ r hab hr).1 hz₀
      have h3 : Continuous fun u : ℝ => rectCauchyInt α coupling a₁ b₁ r u z₀ := by
        have hrew : (fun u : ℝ => rectCauchyInt α coupling a₁ b₁ r u z₀) =
            fun u => (2 * Real.pi * I) * cayleyExt α coupling a₁ b₁ r u z₀ := by
          funext u
          unfold cayleyExt
          have hne : (2 * Real.pi * I : ℂ) ≠ 0 := by
            simp [Real.pi_ne_zero, Complex.I_ne_zero]
          rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
        rw [hrew]
        exact continuous_const.mul h2
      exact ((continuous_const.mul h1).sub h3).norm
    have hint_cont : Continuous fun u : ℝ =>
        ∫ t in a₁..b₁,
          ‖cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) -
            cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I)‖ := by
      rw [show (fun u : ℝ => ∫ t in a₁..b₁,
            ‖cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) -
              cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I)‖) =
          fun u => ∫ t in Set.Ioc a₁ b₁,
            ‖cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) -
              cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I)‖ by
        funext u; exact intervalIntegral.integral_of_le hab.le]
      refine MeasureTheory.continuous_of_dominated (bound := fun _ : ℝ => (2 : ℝ)) ?_ ?_
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
      · intro u
        have hcu : Continuous fun t : ℝ =>
            ‖cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) -
              cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I)‖ :=
          continuous_slice_right_univ
            (f := fun (t : ℝ) (u : ℝ) => ‖cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) -
              cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I)‖)
            hcont_diff_2d u
        exact hcu.aestronglyMeasurable
      · intro u
        filter_upwards with t
        have h1 := (norm_cayleyM_lt_one α coupling u (z := (t : ℂ) + (ε : ℂ) * I)
          (by simp [hε.ne'])).le
        have h2 := (norm_cayleyM_lt_one α coupling u (z := (t : ℂ) - (ε : ℂ) * I)
          (by simp [hε.ne'])).le
        rw [norm_norm]
        exact (norm_sub_le (cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I))
          (cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I))).trans (by linarith)
      · filter_upwards with t
        exact continuous_slice_left_univ
          (f := fun (u : ℝ) (t : ℝ) => ‖cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) -
            cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I)‖) hcont_diff_2d t
    have hcont_rhs_u : Continuous fun u : ℝ =>
        (1 / d₀) * (∫ t in a₁..b₁,
          ‖cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) -
            cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I)‖) +
          (4 / d₀ + 2 * (b₁ - a₁) / d₀ ^ 2) * ε :=
      (continuous_const.mul hint_cont).add continuous_const
    have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (hcont_lhs_u.intervalIntegrable 0 1) (hcont_rhs_u.intervalIntegrable 0 1)
      fun u _ => hpt_bd u
    rw [intervalIntegral.integral_add
        ((hint_cont.intervalIntegrable 0 1).const_mul (1 / d₀))
        intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, one_mul, hfub] at hmono
    have hinner_int : (∫ t in a₁..b₁, ∫ u in (0 : ℝ)..1,
          ‖cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) -
            cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I)‖) ≤ (b₁ - a₁) * (K * Real.sqrt ε) := by
      have hint_t : IntervalIntegrable (fun t : ℝ => ∫ u in (0 : ℝ)..1,
            ‖cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) -
              cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I)‖) volume a₁ b₁ := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
        simp_rw [intervalIntegral.integral_of_le zero_le_one]
        exact hint_prod.swap.integral_prod_left
      have hm := intervalIntegral.integral_mono_on (μ := volume) hab.le hint_t
        intervalIntegrable_const fun t ht => hK t ht ε hε hε_ρ
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      exact hm
    have hmul_le : (1 / d₀) * (∫ t in a₁..b₁, ∫ u in (0 : ℝ)..1,
          ‖cayleyM α coupling u ((t : ℂ) + (ε : ℂ) * I) -
            cayleyM α coupling u ((t : ℂ) - (ε : ℂ) * I)‖) ≤
        ((b₁ - a₁) * K / d₀) * Real.sqrt ε := by
      have h1 := mul_le_mul_of_nonneg_left hinner_int (by positivity : (0 : ℝ) ≤ 1 / d₀)
      linarith [show (1 / d₀) * ((b₁ - a₁) * (K * Real.sqrt ε)) =
        ((b₁ - a₁) * K / d₀) * Real.sqrt ε by ring]
    linarith
  -- Step 2: let `ε → 0+` to conclude `∫₀¹ ‖2πi cayleyM - rectCauchyInt‖ = 0`.
  set I0 : ℝ := ∫ u in (0 : ℝ)..1,
    ‖2 * Real.pi * I * cayleyM α coupling u z₀ - rectCauchyInt α coupling a₁ b₁ r u z₀‖
  have hI0_nonneg : 0 ≤ I0 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _
  have hI0_zero : I0 = 0 := by
    by_contra hne
    have hpos : 0 < I0 := lt_of_le_of_ne hI0_nonneg (Ne.symm hne)
    set A : ℝ := (b₁ - a₁) * K / d₀ + 1
    set B : ℝ := 4 / d₀ + 2 * (b₁ - a₁) / d₀ ^ 2 + 1
    have hA_pos : 0 < A := by positivity
    have hB_pos : 0 < B := by positivity
    set ε : ℝ := min (min ρ d₀ / 2) (min ((I0 / (4 * A)) ^ 2) (I0 / (4 * B)))
    have hε_pos : 0 < ε :=
      lt_min (half_pos (lt_min hρ_pos hd₀_pos)) (lt_min (by positivity) (by positivity))
    have hε_lt : ε < min ρ d₀ :=
      (min_le_left _ _).trans_lt (half_lt_self (lt_min hρ_pos hd₀_pos))
    have hbd := hε_bound ε hε_pos hε_lt
    have hsqrt : Real.sqrt ε ≤ I0 / (4 * A) := by
      have h1 : ε ≤ (I0 / (4 * A)) ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity)] at h2
    have hlin : ε ≤ I0 / (4 * B) := (min_le_right _ _).trans (min_le_right _ _)
    have ht1 : ((b₁ - a₁) * K / d₀) * Real.sqrt ε ≤ I0 / 4 := by
      have h1 : ((b₁ - a₁) * K / d₀) * Real.sqrt ε ≤ A * (I0 / (4 * A)) := by
        have hle : (b₁ - a₁) * K / d₀ ≤ A := by dsimp only [A]; linarith
        exact mul_le_mul hle hsqrt (Real.sqrt_nonneg _) hA_pos.le
      have h2 : A * (I0 / (4 * A)) = I0 / 4 := by field_simp [hA_pos.ne']
      linarith
    have ht2 : (4 / d₀ + 2 * (b₁ - a₁) / d₀ ^ 2) * ε ≤ I0 / 4 := by
      have h1 : (4 / d₀ + 2 * (b₁ - a₁) / d₀ ^ 2) * ε ≤ B * (I0 / (4 * B)) := by
        have hle : 4 / d₀ + 2 * (b₁ - a₁) / d₀ ^ 2 ≤ B := by dsimp only [B]; linarith
        exact mul_le_mul hle hlin hε_pos.le hB_pos.le
      have h2 : B * (I0 / (4 * B)) = I0 / 4 := by field_simp [hB_pos.ne']
      linarith
    linarith
  -- Step 3: continuity + nonnegativity on `[0, 1]` + 1-periodicity gives equality for ALL `x ∈ ℝ`!
  have hcont_g : Continuous fun u : ℝ =>
      ‖2 * Real.pi * I * cayleyM α coupling u z₀ - rectCauchyInt α coupling a₁ b₁ r u z₀‖ := by
    have h1 : Continuous fun u : ℝ => cayleyM α coupling u z₀ :=
      continuous_slice_right (f := cayleyM α coupling) (continuousOn_cayleyM_joint α coupling) him
    have h2 : Continuous fun u : ℝ => cayleyExt α coupling a₁ b₁ r u z₀ :=
      continuous_slice_right (f := cayleyExt α coupling a₁ b₁ r)
        (continuousOn_cayleyExt_and_deriv α coupling a₁ b₁ r hab hr).1 hz₀
    have h3 : Continuous fun u : ℝ => rectCauchyInt α coupling a₁ b₁ r u z₀ := by
      have hrew : (fun u : ℝ => rectCauchyInt α coupling a₁ b₁ r u z₀) =
          fun u => (2 * Real.pi * I) * cayleyExt α coupling a₁ b₁ r u z₀ := by
        funext u; unfold cayleyExt
        have hne : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      rw [hrew]; exact continuous_const.mul h2
    exact ((continuous_const.mul h1).sub h3).norm
  have hzero_Icc : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      2 * Real.pi * I * cayleyM α coupling u z₀ = rectCauchyInt α coupling a₁ b₁ r u z₀ := by
    intro u hu
    have h0 : ‖2 * Real.pi * I * cayleyM α coupling u z₀ -
        rectCauchyInt α coupling a₁ b₁ r u z₀‖ = 0 := by
      dsimp only [I0] at hI0_zero
      rw [intervalIntegral.integral_of_le zero_le_one] at hI0_zero
      have hIcc_eq := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (hcont_g.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)).mp hI0_zero
      by_contra hne_u
      have hpos_u : 0 < ‖2 * Real.pi * I * cayleyM α coupling u z₀ -
          rectCauchyInt α coupling a₁ b₁ r u z₀‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne_u)
      have hopen_u := hcont_g.isOpen_preimage (Set.Ioi (0 : ℝ)) isOpen_Ioi
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hopen_u u hpos_u
      have hmeas_pos : 0 < volume (Set.Ioc (0 : ℝ) 1 ∩ Metric.ball u δ) := by
        set l : ℝ := max 0 (u - δ / 2)
        set hi : ℝ := min 1 (u + δ / 2)
        have hlt : l < hi := lt_min (max_lt zero_lt_one (by linarith [hu.2]))
          (max_lt (by linarith [hu.1]) (by linarith))
        have hsub : Set.Ioo l hi ⊆ Set.Ioc (0 : ℝ) 1 ∩ Metric.ball u δ := fun t ht => by
          refine ⟨⟨(le_max_left _ _).trans_lt ht.1, ht.2.le.trans (min_le_left _ _)⟩, ?_⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [le_max_right (0 : ℝ) (u - δ / 2), ht.1],
            by linarith [min_le_right (1 : ℝ) (u + δ / 2), ht.2]⟩
        calc (0 : ENNReal) < volume (Set.Ioo l hi) := by
              rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt)
          _ ≤ volume (Set.Ioc (0 : ℝ) 1 ∩ Metric.ball u δ) := MeasureTheory.measure_mono hsub
      have hzero_set : volume (Set.Ioc (0 : ℝ) 1 ∩ Metric.ball u δ) = 0 := by
        have h1 : Set.Ioc (0 : ℝ) 1 ∩ Metric.ball u δ ⊆
            {t ∈ Set.Ioc (0 : ℝ) 1 | ‖2 * Real.pi * I * cayleyM α coupling t z₀ -
              rectCauchyInt α coupling a₁ b₁ r t z₀‖ ≠ 0} := fun t ht =>
          ⟨ht.1, (hδ ht.2).ne'⟩
        have h2 : volume {t ∈ Set.Ioc (0 : ℝ) 1 | ‖2 * Real.pi * I * cayleyM α coupling t z₀ -
            rectCauchyInt α coupling a₁ b₁ r t z₀‖ ≠ 0} = 0 := by
          have := hIcc_eq
          rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc] at this
          rw [MeasureTheory.ae_iff] at this
          convert this using 2
          ext t; simp [and_assoc]
        exact le_antisymm ((MeasureTheory.measure_mono h1).trans h2.le) bot_le
      exact hmeas_pos.ne' hzero_set
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  -- Reduce general `x` to `Int.fract x ∈ [0, 1]` by `1`-periodicity!
  have hper_shift : ∀ (n : ℤ) (y : ℝ),
      cayleyExt α coupling a₁ b₁ r (y + (n : ℝ)) z₀ = cayleyExt α coupling a₁ b₁ r y z₀ ∧
      cayleyM α coupling (y + (n : ℝ)) z₀ = cayleyM α coupling y z₀ := by
    intro n y
    induction n with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [show y + ((k : ℝ) + 1) = (y + (k : ℝ)) + 1 by ring, cayleyExt_phase_add_one,
        cayleyM_phase_add_one]
      exact ih
    | pred k ih =>
      push_cast at ih ⊢
      have harg : y + (-(k : ℝ) - 1) + 1 = y + -(k : ℝ) := by ring
      have h1 : cayleyExt α coupling a₁ b₁ r (y + (-(k : ℝ) - 1)) z₀ =
          cayleyExt α coupling a₁ b₁ r (y + -(k : ℝ)) z₀ := by
        rw [← harg]; exact (cayleyExt_phase_add_one α coupling a₁ b₁ r _ z₀).symm
      have h2 : cayleyM α coupling (y + (-(k : ℝ) - 1)) z₀ =
          cayleyM α coupling (y + -(k : ℝ)) z₀ := by
        rw [← harg]; exact (cayleyM_phase_add_one α coupling _ z₀).symm
      exact ⟨h1.trans ih.1, h2.trans ih.2⟩
  have hfract_eq : Int.fract x + (⌊x⌋ : ℝ) = x := by rw [Int.fract]; ring
  rw [← hfract_eq, (hper_shift ⌊x⌋ (Int.fract x)).1, (hper_shift ⌊x⌋ (Int.fract x)).2]
  have hmem : Int.fract x ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  unfold cayleyExt
  rw [← hzero_Icc (Int.fract x) hmem]
  have hne : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Strict unit-disk bound `‖cayleyExt z‖ < 1` everywhere on `R` by maximum modulus (`AbsMax`). -/
private theorem norm_cayleyExt_lt_one (α coupling : ℝ) {a b a₁ b₁ r : ℝ}
    (ha : a < a₁) (hab : a₁ < b₁) (hb : b₁ < b) (hr : 0 < r)
    (hL0 : ∀ E ∈ Set.Ioo a b, lyapunovExponent α coupling E = 0)
    (x : ℝ) {z : ℂ} (hz : z ∈ Set.Ioo a₁ b₁ ×ℂ Set.Ioo (-r) r) :
    ‖cayleyExt α coupling a₁ b₁ r x z‖ < 1 := by
  set R : Set ℂ := Set.Ioo a₁ b₁ ×ℂ Set.Ioo (-r) r
  have hR_open : IsOpen R := isOpen_Ioo.reProdIm isOpen_Ioo
  have hR_conv : Convex ℝ R := by
    intro u hu v hv a b ha hb hab
    exact ⟨by simpa [Complex.smul_re, smul_eq_mul] using convex_Ioo a₁ b₁ hu.1 hv.1 ha hb hab,
      by simpa [Complex.smul_im, smul_eq_mul] using convex_Ioo (-r) r hu.2 hv.2 ha hb hab⟩
  have hdiff : DifferentiableOn ℂ (cayleyExt α coupling a₁ b₁ r x) R := fun w hw =>
    (hasDerivAt_cayleyExt α coupling a₁ b₁ r x hab hr hw).differentiableAt.differentiableWithinAt
  -- First show `‖cayleyExt x w‖ ≤ 1` on `R` by continuity from `R \ ℝ`.
  have hle_one : ∀ w ∈ R, ‖cayleyExt α coupling a₁ b₁ r x w‖ ≤ 1 := by
    intro w hw
    by_cases him : w.im ≠ 0
    · rw [cayleyExt_eq_cayleyM_of_im_ne_zero α coupling ha hab hb hr hL0 hw him x]
      exact (norm_cayleyM_lt_one α coupling x him).le
    · push Not at him
      have htend : Tendsto (fun t : ℝ => ‖cayleyExt α coupling a₁ b₁ r x (w + (t : ℂ) * I)‖)
          (𝓝[>] (0 : ℝ)) (𝓝 ‖cayleyExt α coupling a₁ b₁ r x w‖) := by
        have hc : ContinuousAt
            (fun t : ℝ => ‖cayleyExt α coupling a₁ b₁ r x (w + (t : ℂ) * I)‖) 0 := by
          have hp : ContinuousAt (fun t : ℝ => w + (t : ℂ) * I) 0 :=
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
          have hcw : ContinuousAt (fun u : ℂ => ‖cayleyExt α coupling a₁ b₁ r x u‖)
              ((fun t : ℝ => w + (t : ℂ) * I) 0) := by
            simpa using (hdiff.continuousOn.continuousAt (hR_open.mem_nhds hw)).norm
          exact ContinuousAt.comp (f := fun t : ℝ => w + (t : ℂ) * I) hcw hp
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT (show 0 < r - w.im by linarith [hw.2.2])] with t ht
      have hwt : w + (t : ℂ) * I ∈ R := by
        refine ⟨by simpa using hw.1, ?_⟩
        change (w + (t : ℂ) * I).im ∈ Set.Ioo (-r) r
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero]
        exact ⟨by linarith [hw.2.1, ht.1], by linarith [ht.2]⟩
      have him_t : (w + (t : ℂ) * I).im ≠ 0 := by
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
          Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, him, zero_add]
        exact ht.1.ne'
      rw [cayleyExt_eq_cayleyM_of_im_ne_zero α coupling ha hab hb hr hL0 hwt him_t x]
      exact (norm_cayleyM_lt_one α coupling x him_t).le
  by_contra hnot
  push Not at hnot
  have heq1 : ‖cayleyExt α coupling a₁ b₁ r x z‖ = 1 := le_antisymm (hle_one z hz) hnot
  have hmax : IsMaxOn (norm ∘ cayleyExt α coupling a₁ b₁ r x) R z := fun w hw => by
    change ‖cayleyExt α coupling a₁ b₁ r x w‖ ≤ ‖cayleyExt α coupling a₁ b₁ r x z‖
    rw [heq1]; exact hle_one w hw
  have hconst := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn hR_conv.isPreconnected hR_open
    hdiff hz hmax
  set z_up : ℂ := ((a₁ + b₁) / 2 : ℝ) + ((r / 2 : ℝ) : ℂ) * I
  have hz_up : z_up ∈ R :=
    ⟨by change z_up.re ∈ Set.Ioo a₁ b₁
        simp only [z_up, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Set.mem_Ioo]
        exact ⟨by linarith, by linarith⟩,
      by change z_up.im ∈ Set.Ioo (-r) r
         simp only [z_up, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
           Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add, Set.mem_Ioo]
         exact ⟨by linarith, by linarith⟩⟩
  have hup_im : z_up.im ≠ 0 := by simp [z_up, hr.ne']
  have hup_eq : ‖cayleyExt α coupling a₁ b₁ r x z_up‖ = 1 := by
    have h := hconst hz_up
    change ‖cayleyExt α coupling a₁ b₁ r x z_up‖ = ‖cayleyExt α coupling a₁ b₁ r x z‖ at h
    rw [heq1] at h; exact h
  rw [cayleyExt_eq_cayleyM_of_im_ne_zero α coupling ha hab hb hr hL0 hz_up hup_im x] at hup_eq
  exact (norm_cayleyM_lt_one α coupling x hup_im).ne hup_eq

/-- Holomorphic Weyl `m`-function extension `M(z, x) := I (1 + g) / (1 - g)` on `R`. -/
private noncomputable def weylMExt (α coupling a₁ b₁ r x : ℝ) (z : ℂ) : ℂ :=
  I * (1 + cayleyExt α coupling a₁ b₁ r x z) / (1 - cayleyExt α coupling a₁ b₁ r x z)

private theorem im_cayley_inv_pos {g : ℂ} (hg : ‖g‖ < 1) :
    0 < (I * (1 + g) / (1 - g)).im := by
  have hne : 1 - g ≠ 0 := by
    intro h0
    have : g = 1 := by linear_combination -h0
    rw [this, norm_one] at hg
    exact lt_irrefl 1 hg
  have hnorm_lt : Complex.normSq g < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg g]
  rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im, Complex.sub_re, Complex.sub_im,
    zero_mul, one_mul, zero_sub, zero_add, neg_neg]
  have hpos : 0 < Complex.normSq (1 - g) := Complex.normSq_pos.mpr hne
  have hnum : (-g.im) * (g.im / Complex.normSq (1 - g)) +
      (1 + g.re) * ((1 - g.re) / Complex.normSq (1 - g)) =
      (1 - (g.re * g.re + g.im * g.im)) / Complex.normSq (1 - g) := by
    field_simp [hpos.ne']; ring
  rw [hnum]
  rw [Complex.normSq_apply] at hnorm_lt
  exact div_pos (by linarith) hpos

/-- **Avila–Jitomirskaya (2009) Theorem 2.2:** on any compact subinterval `[a', b'] ⊂ (a, b)`
where the Lyapunov exponent vanishes identically (`L(E) = 0`), the right Weyl `m`-function
`m_+(z, x)` extends holomorphically across `(a', b')` to an open rectangle `R = (a₁, b₁) × (-r, r)`
containing `[a', b']`, jointly continuously on `R × ℝ`, `1`-periodic in `x`, with `Im M(z, x) > 0`
everywhere on `R × ℝ`, satisfying the real Riccati equation, exact reflectionlessness
`M(E, x) = V(x) - E - conj(M(E, -x))`, and strictly increasing mean argument
`d/dE (∫₀¹ arg M(E, x) dx) = ∫₀¹ (2 Im M(E, x))⁻¹ dx > 0`. -/
public theorem aj09_theorem_2_2 (α coupling : ℝ) {a b a' b' : ℝ}
    (ha : a < a') (hab' : a' ≤ b') (hb : b' < b)
    (hL0 : ∀ E ∈ Set.Ioo a b, lyapunovExponent α coupling E = 0) :
    ∃ (a₁ b₁ r : ℝ) (M : ℝ → ℂ → ℂ),
      a < a₁ ∧ a₁ < a' ∧ b' < b₁ ∧ b₁ < b ∧ 0 < r ∧
      (∀ x : ℝ, DifferentiableOn ℂ (M x) (Set.Ioo a₁ b₁ ×ℂ Set.Ioo (-r) r)) ∧
      ContinuousOn (fun p : ℂ × ℝ => M p.2 p.1)
        ((Set.Ioo a₁ b₁ ×ℂ Set.Ioo (-r) r) ×ˢ Set.univ) ∧
      (∀ x : ℝ, ∀ z : ℂ, M (x + 1) z = M x z) ∧
      (∀ x : ℝ, ∀ z ∈ Set.Ioo a₁ b₁ ×ℂ Set.Ioo (-r) r, 0 < z.im →
        M x z = weylMPlus α coupling x z) ∧
      (∀ x : ℝ, ∀ z ∈ Set.Ioo a₁ b₁ ×ℂ Set.Ioo (-r) r, 0 < (M x z).im) ∧
      (∀ x : ℝ, ∀ E ∈ Set.Ioo a₁ b₁,
        M (x + α) (E : ℂ) + (M x (E : ℂ))⁻¹ =
          (almostMathieuPotential α coupling x 1 : ℂ) - (E : ℂ)) ∧
      (∀ x : ℝ, ∀ E ∈ Set.Ioo a₁ b₁,
        M x (E : ℂ) = (almostMathieuPotential α coupling x 0 : ℂ) - (E : ℂ) -
          starRingEnd ℂ (M (-x) (E : ℂ))) ∧
      (∀ E ∈ Set.Ioo a₁ b₁,
        HasDerivAt (fun t : ℝ => ∫ x in (0 : ℝ)..1, (M x (t : ℂ)).arg)
          (∫ x in (0 : ℝ)..1, (2 * (M x (E : ℂ)).im)⁻¹) E ∧
        0 < ∫ x in (0 : ℝ)..1, (2 * (M x (E : ℂ)).im)⁻¹) := by
  set a₁ : ℝ := (a + a') / 2
  set b₁ : ℝ := (b' + b) / 2
  set r : ℝ := 1
  have ha₁ : a < a₁ := by dsimp only [a₁]; linarith
  have ha₁' : a₁ < a' := by dsimp only [a₁]; linarith
  have hb₁' : b' < b₁ := by dsimp only [b₁]; linarith
  have hb₁ : b₁ < b := by dsimp only [b₁]; linarith
  have hab : a₁ < b₁ := by linarith
  have hr : (0 : ℝ) < r := zero_lt_one
  set R : Set ℂ := Set.Ioo a₁ b₁ ×ℂ Set.Ioo (-r) r
  have hR_open : IsOpen R := isOpen_Ioo.reProdIm isOpen_Ioo
  set M : ℝ → ℂ → ℂ := weylMExt α coupling a₁ b₁ r
  have hnorm_lt : ∀ x : ℝ, ∀ z ∈ R, ‖cayleyExt α coupling a₁ b₁ r x z‖ < 1 :=
    fun x z hz => norm_cayleyExt_lt_one α coupling ha₁ hab hb₁ hr hL0 x hz
  have h1_sub_ne : ∀ x : ℝ, ∀ z ∈ R, 1 - cayleyExt α coupling a₁ b₁ r x z ≠ 0 := by
    intro x z hz h0
    have h1 : cayleyExt α coupling a₁ b₁ r x z = 1 := by linear_combination -h0
    have hlt := hnorm_lt x z hz
    rw [h1, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hM_diff : ∀ x : ℝ, DifferentiableOn ℂ (M x) R := by
    intro x z hz
    have hc := (hasDerivAt_cayleyExt α coupling a₁ b₁ r x hab hr hz).differentiableAt
    have hd : DifferentiableAt ℂ (M x) z :=
      ((differentiableAt_const I).mul ((differentiableAt_const 1).add hc)).div
        ((differentiableAt_const 1).sub hc) (h1_sub_ne x z hz)
    exact hd.differentiableWithinAt
  have hM_cont : ContinuousOn (fun p : ℂ × ℝ => M p.2 p.1) (R ×ˢ Set.univ) := by
    have hc := (continuousOn_cayleyExt_and_deriv α coupling a₁ b₁ r hab hr).1
    exact (continuousOn_const.mul (continuousOn_const.add hc)).div
      (continuousOn_const.sub hc) fun p hp => h1_sub_ne p.2 p.1 hp.1
  have hM_per : ∀ x z, M (x + 1) z = M x z := fun x z => by
    simp [M, weylMExt, cayleyExt_phase_add_one]
  have hM_eq_pos : ∀ x : ℝ, ∀ z ∈ R, 0 < z.im → M x z = weylMPlus α coupling x z := by
    intro x z hz him
    unfold M weylMExt
    rw [cayleyExt_eq_cayleyM_of_im_ne_zero α coupling ha₁ hab hb₁ hr hL0 hz him.ne' x]
    simp only [cayleyM, weylExt, him, ↓reduceIte]
    exact cayley_inv (weylMPlus_im_pos α coupling x him)
  have hM_eq_neg : ∀ x : ℝ, ∀ z ∈ R, z.im < 0 →
      M x z = (almostMathieuPotential α coupling x 0 : ℂ) - z -
        starRingEnd ℂ (weylMMinus α coupling x (starRingEnd ℂ z)) := by
    intro x z hz him
    unfold M weylMExt
    rw [cayleyExt_eq_cayleyM_of_im_ne_zero α coupling ha₁ hab hb₁ hr hL0 hz him.ne x]
    have hnot : ¬ (0 < z.im) := by linarith
    have hwe_pos : 0 < (weylExt α coupling x z).im := weylExt_im_pos α coupling x him.ne
    have hinv := cayley_inv hwe_pos
    simpa [cayleyM, weylExt, hnot] using hinv
  have hM_im_pos : ∀ x : ℝ, ∀ z ∈ R, 0 < (M x z).im := fun x z hz =>
    im_cayley_inv_pos (hnorm_lt x z hz)
  have hE_mem : ∀ E ∈ Set.Ioo a₁ b₁, (E : ℂ) ∈ R := fun E hE =>
    ⟨by simpa using hE, by simp [r]⟩
  have hM_riccati : ∀ x : ℝ, ∀ E ∈ Set.Ioo a₁ b₁,
      M (x + α) (E : ℂ) + (M x (E : ℂ))⁻¹ =
        (almostMathieuPotential α coupling x 1 : ℂ) - (E : ℂ) := by
    intro x E hE
    have hE_R := hE_mem E hE
    have hne : M x (E : ℂ) ≠ 0 := by
      intro h0; have hi := hM_im_pos x (E : ℂ) hE_R; rw [h0, Complex.zero_im] at hi
      exact lt_irrefl 0 hi
    have h1 : Tendsto (fun t : ℝ => M (x + α) ((E : ℂ) + (t : ℂ) * I) +
          (M x ((E : ℂ) + (t : ℂ) * I))⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 (M (x + α) (E : ℂ) + (M x (E : ℂ))⁻¹)) := by
      have hp : ContinuousAt (fun t : ℝ => (E : ℂ) + (t : ℂ) * I) 0 :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      have hM1 : ContinuousAt (M (x + α)) ((fun t : ℝ => (E : ℂ) + (t : ℂ) * I) 0) := by
        simpa using (hM_diff (x + α)).continuousOn.continuousAt (hR_open.mem_nhds hE_R)
      have hM2 : ContinuousAt (M x) ((fun t : ℝ => (E : ℂ) + (t : ℂ) * I) 0) := by
        simpa using (hM_diff x).continuousOn.continuousAt (hR_open.mem_nhds hE_R)
      have hc1 : ContinuousAt (fun t : ℝ => M (x + α) ((E : ℂ) + (t : ℂ) * I)) 0 :=
        ContinuousAt.comp (f := fun t : ℝ => (E : ℂ) + (t : ℂ) * I) hM1 hp
      have hc2 : ContinuousAt (fun t : ℝ => (M x ((E : ℂ) + (t : ℂ) * I))⁻¹) 0 :=
        (ContinuousAt.comp (f := fun t : ℝ => (E : ℂ) + (t : ℂ) * I) hM2 hp).inv₀
          (by simpa using hne)
      have hsum : ContinuousAt
          (fun t : ℝ => M (x + α) ((E : ℂ) + (t : ℂ) * I) +
            (M x ((E : ℂ) + (t : ℂ) * I))⁻¹) 0 := hc1.add hc2
      simpa using hsum.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ => M (x + α) ((E : ℂ) + (t : ℂ) * I) +
          (M x ((E : ℂ) + (t : ℂ) * I))⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 ((almostMathieuPotential α coupling x 1 : ℂ) - (E : ℂ))) := by
      have hlim : Tendsto (fun t : ℝ => (almostMathieuPotential α coupling x 1 : ℂ) -
            ((E : ℂ) + (t : ℂ) * I))
          (𝓝[>] (0 : ℝ)) (𝓝 ((almostMathieuPotential α coupling x 1 : ℂ) - (E : ℂ))) := by
        have hc : ContinuousAt (fun t : ℝ => (almostMathieuPotential α coupling x 1 : ℂ) -
            ((E : ℂ) + (t : ℂ) * I)) 0 :=
          (continuous_const.sub (continuous_const.add
            (Complex.continuous_ofReal.mul continuous_const))).continuousAt
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      refine hlim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hr] with t ht
      have hzt : (E : ℂ) + (t : ℂ) * I ∈ R :=
        ⟨by simpa using hE, by
          change ((E : ℂ) + (t : ℂ) * I).im ∈ Set.Ioo (-r) r
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
          exact ⟨by linarith [ht.1], ht.2⟩⟩
      have him : 0 < ((E : ℂ) + (t : ℂ) * I).im := by simp [ht.1]
      rw [hM_eq_pos (x + α) _ hzt him, hM_eq_pos x _ hzt him, weylMPlus_riccati α coupling x him]
    exact tendsto_nhds_unique h1 h2
  have hM_refl : ∀ x : ℝ, ∀ E ∈ Set.Ioo a₁ b₁,
      M x (E : ℂ) = (almostMathieuPotential α coupling x 0 : ℂ) - (E : ℂ) -
        starRingEnd ℂ (M (-x) (E : ℂ)) := by
    intro x E hE
    have hE_R := hE_mem E hE
    have h1 : Tendsto (fun t : ℝ => M x ((E : ℂ) - (t : ℂ) * I))
        (𝓝[>] (0 : ℝ)) (𝓝 (M x (E : ℂ))) := by
      have hp : ContinuousAt (fun t : ℝ => (E : ℂ) - (t : ℂ) * I) 0 :=
        (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      have hMx : ContinuousAt (M x) ((fun t : ℝ => (E : ℂ) - (t : ℂ) * I) 0) := by
        simpa using (hM_diff x).continuousOn.continuousAt (hR_open.mem_nhds hE_R)
      simpa [Function.comp_def] using
        (ContinuousAt.comp (f := fun t : ℝ => (E : ℂ) - (t : ℂ) * I) hMx hp).tendsto.mono_left
          nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ => M x ((E : ℂ) - (t : ℂ) * I))
        (𝓝[>] (0 : ℝ)) (𝓝 ((almostMathieuPotential α coupling x 0 : ℂ) - (E : ℂ) -
          starRingEnd ℂ (M (-x) (E : ℂ)))) := by
      have hlim : Tendsto (fun t : ℝ =>
            (almostMathieuPotential α coupling x 0 : ℂ) - ((E : ℂ) - (t : ℂ) * I) -
              starRingEnd ℂ (M (-x) ((E : ℂ) + (t : ℂ) * I)))
          (𝓝[>] (0 : ℝ)) (𝓝 ((almostMathieuPotential α coupling x 0 : ℂ) - (E : ℂ) -
            starRingEnd ℂ (M (-x) (E : ℂ)))) := by
        have hp1 : ContinuousAt (fun t : ℝ => (E : ℂ) - (t : ℂ) * I) 0 :=
          (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).continuousAt
        have hp2 : ContinuousAt (fun t : ℝ => (E : ℂ) + (t : ℂ) * I) 0 :=
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
        have hMneg : ContinuousAt (M (-x)) ((fun t : ℝ => (E : ℂ) + (t : ℂ) * I) 0) := by
          simpa using (hM_diff (-x)).continuousOn.continuousAt (hR_open.mem_nhds hE_R)
        have hcM : ContinuousAt (fun t : ℝ => M (-x) ((E : ℂ) + (t : ℂ) * I)) 0 :=
          ContinuousAt.comp (f := fun t : ℝ => (E : ℂ) + (t : ℂ) * I) hMneg hp2
        have hc : ContinuousAt (fun t : ℝ =>
            (almostMathieuPotential α coupling x 0 : ℂ) - ((E : ℂ) - (t : ℂ) * I) -
              starRingEnd ℂ (M (-x) ((E : ℂ) + (t : ℂ) * I))) 0 :=
          (continuousAt_const.sub hp1).sub (Complex.continuous_conj.continuousAt.comp hcM)
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      refine hlim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hr] with t ht
      have hzm : (E : ℂ) - (t : ℂ) * I ∈ R :=
        ⟨by simpa using hE, by
          change ((E : ℂ) - (t : ℂ) * I).im ∈ Set.Ioo (-r) r
          simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_sub]
          exact ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
      have hzp : (E : ℂ) + (t : ℂ) * I ∈ R :=
        ⟨by simpa using hE, by
          change ((E : ℂ) + (t : ℂ) * I).im ∈ Set.Ioo (-r) r
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
            Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
          exact ⟨by linarith [ht.1], ht.2⟩⟩
      have him_m : ((E : ℂ) - (t : ℂ) * I).im < 0 := by simp [ht.1]
      have him_p : 0 < ((E : ℂ) + (t : ℂ) * I).im := by simp [ht.1]
      have hconj : starRingEnd ℂ ((E : ℂ) - (t : ℂ) * I) = (E : ℂ) + (t : ℂ) * I := by simp
      rw [hM_eq_neg x _ hzm him_m, hconj, weylMMinus_eq_weylMPlus_neg α coupling x him_p.ne',
        hM_eq_pos (-x) _ hzp him_p]
    exact tendsto_nhds_unique h1 h2
  -- Step 4: analytic continuation of `floquetExponent` on `R` gives derivative of `∫₀¹ arg M`.
  set W : ℂ → ℂ := fun z => -(∫ x in (0 : ℝ)..1, Complex.log (M x z))
  have hM_deriv_val : ∀ x : ℝ, ∀ z ∈ R,
      HasDerivAt (M x)
        (2 * I * cayleyExtDeriv α coupling a₁ b₁ r x z /
          (1 - cayleyExt α coupling a₁ b₁ r x z) ^ 2) z := by
    intro x z hz
    have hc := hasDerivAt_cayleyExt α coupling a₁ b₁ r x hab hr hz
    have hnum := ((hasDerivAt_const z (1 : ℂ)).fun_add hc).const_mul I
    have hden := (hasDerivAt_const z (1 : ℂ)).fun_sub hc
    have hq := hnum.fun_div hden (h1_sub_ne x z hz)
    unfold M weylMExt
    convert hq using 1
    ring
  have hW_diff : DifferentiableOn ℂ W R := by
    intro z₀ hz₀
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hR_open z₀ hz₀
    set δ' : ℝ := δ / 2
    have hδ'_pos : 0 < δ' := half_pos hδ_pos
    have hcb : Metric.closedBall z₀ δ' ⊆ R :=
      (Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans hball
    have hc_ext := (continuousOn_cayleyExt_and_deriv α coupling a₁ b₁ r hab hr).1
    have hc_der := (continuousOn_cayleyExt_and_deriv α coupling a₁ b₁ r hab hr).2
    have hM_deriv_cont : ContinuousOn (fun p : ℂ × ℝ =>
        (2 * I * cayleyExtDeriv α coupling a₁ b₁ r p.2 p.1 /
          (1 - cayleyExt α coupling a₁ b₁ r p.2 p.1) ^ 2) / M p.2 p.1)
        (Metric.closedBall z₀ δ' ×ˢ Set.Icc (0 : ℝ) 1) := by
      have hsub : Metric.closedBall z₀ δ' ×ˢ Set.Icc (0 : ℝ) 1 ⊆ R ×ˢ Set.univ :=
        Set.prod_mono hcb (Set.subset_univ _)
      refine (((continuousOn_const.mul (hc_der.mono hsub)).div
        ((continuousOn_const.sub (hc_ext.mono hsub)).pow 2) fun p hp =>
          pow_ne_zero 2 (h1_sub_ne p.2 p.1 (hcb hp.1))).div (hM_cont.mono hsub)) fun p hp => ?_
      intro h0
      have hi := hM_im_pos p.2 p.1 (hcb hp.1)
      rw [h0, Complex.zero_im] at hi; exact lt_irrefl 0 hi
    obtain ⟨C, hC⟩ := ((isCompact_closedBall z₀ δ').prod isCompact_Icc).exists_bound_of_continuousOn
      hM_deriv_cont
    have hlog_int : ∀ w ∈ R, IntervalIntegrable (fun x : ℝ => Complex.log (M x w)) volume 0 1 := by
      intro w hw
      have hcw : Continuous fun x : ℝ => M x w := continuous_slice_right (f := M) hM_cont hw
      exact (Continuous.clog hcw fun x => Or.inr (hM_im_pos x w hw).ne').intervalIntegrable 0 1
    have hhd := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w x => Complex.log (M x w))
      (F' := fun w x => (2 * I * cayleyExtDeriv α coupling a₁ b₁ r x w /
          (1 - cayleyExt α coupling a₁ b₁ r x w) ^ 2) / M x w)
      (bound := fun _ => C) (Metric.ball_mem_nhds z₀ hδ'_pos)
      (by
        filter_upwards [Metric.ball_mem_nhds z₀ hδ'_pos] with w hw
        rw [Set.uIoc_of_le zero_le_one]
        exact (hlog_int w (hcb (Metric.ball_subset_closedBall hw))).aestronglyMeasurable)
      (hlog_int z₀ hz₀)
      (by
        rw [Set.uIoc_of_le zero_le_one]
        have hcont_z₀ : ContinuousOn (fun x : ℝ =>
            (2 * I * cayleyExtDeriv α coupling a₁ b₁ r x z₀ /
              (1 - cayleyExt α coupling a₁ b₁ r x z₀) ^ 2) / M x z₀) (Set.Icc 0 1) :=
          continuousOn_slice_right
            (f := fun x w => (2 * I * cayleyExtDeriv α coupling a₁ b₁ r x w /
              (1 - cayleyExt α coupling a₁ b₁ r x w) ^ 2) / M x w)
            hM_deriv_cont (Metric.mem_closedBall_self hδ'_pos.le)
        exact (hcont_z₀.intervalIntegrable_of_Icc zero_le_one).aestronglyMeasurable)
      (by
        filter_upwards with x hx w hw
        rw [Set.uIoc_of_le zero_le_one] at hx
        exact hC (w, x) ⟨Metric.ball_subset_closedBall hw, Set.Ioc_subset_Icc_self hx⟩)
      intervalIntegrable_const
      (by
        filter_upwards with x _ w hw
        have hwR := hcb (Metric.ball_subset_closedBall hw)
        exact (hM_deriv_val x w hwR).clog (Or.inr (hM_im_pos x w hwR).ne'))).2
    exact hhd.neg.differentiableAt.differentiableWithinAt
  have harg_deriv : ∀ E ∈ Set.Ioo a₁ b₁,
      HasDerivAt (fun t : ℝ => ∫ x in (0 : ℝ)..1, (M x (t : ℂ)).arg)
        (∫ x in (0 : ℝ)..1, (2 * (M x (E : ℂ)).im)⁻¹) E ∧
      0 < ∫ x in (0 : ℝ)..1, (2 * (M x (E : ℂ)).im)⁻¹ := by
    intro E hE
    have hE_R := hE_mem E hE
    -- Compute `deriv W (E : ℂ)` as limit of `deriv W (E + i y) = -∫₀¹ G_{0,0}(E + i y, x)`.
    have hW_an : AnalyticOnNhd ℂ W R := hW_diff.analyticOnNhd hR_open
    have hdW_t1 : Tendsto (fun y : ℝ => deriv W ((E : ℂ) + (y : ℂ) * I))
        (𝓝[>] (0 : ℝ)) (𝓝 (deriv W (E : ℂ))) := by
      have hp : ContinuousAt (fun y : ℝ => (E : ℂ) + (y : ℂ) * I) 0 :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      have hdw : ContinuousAt (deriv W) ((fun y : ℝ => (E : ℂ) + (y : ℂ) * I) 0) := by
        simpa using hW_an.deriv.continuousOn.continuousAt (hR_open.mem_nhds hE_R)
      simpa [Function.comp_def] using
        (ContinuousAt.comp (f := fun y : ℝ => (E : ℂ) + (y : ℂ) * I) hdw hp).tendsto.mono_left
          nhdsWithin_le_nhds
    -- On `R ∩ ℍ`, `W = floquetExponent`, so `deriv W z = -∫₀¹ (V(x) - z - M x z - M (-x) z)⁻¹`.
    have hden_E : ∀ x : ℝ, (almostMathieuPotential α coupling x 0 : ℂ) - (E : ℂ) -
        M x (E : ℂ) - M (-x) (E : ℂ) = -2 * I * ((M (-x) (E : ℂ)).im : ℂ) := by
      intro x
      rw [hM_refl x E hE]
      have hsub : starRingEnd ℂ (M (-x) (E : ℂ)) - M (-x) (E : ℂ) =
          -2 * I * ((M (-x) (E : ℂ)).im : ℂ) := by
        apply Complex.ext
        · simp
        · simp; ring
      linear_combination hsub
    have hdW_t2 : Tendsto (fun y : ℝ => deriv W ((E : ℂ) + (y : ℂ) * I))
        (𝓝[>] (0 : ℝ))
        (𝓝 (-(∫ x in (0 : ℝ)..1, (-2 * I * ((M (-x) (E : ℂ)).im : ℂ))⁻¹))) := by
      -- Joint continuity of `Q(y, x) := V(x) - (E + iy) - M x (E + iy) - M (-x) (E + iy)`.
      set Q : ℝ → ℝ → ℂ := fun y x =>
        (almostMathieuPotential α coupling x 0 : ℂ) - ((E : ℂ) + (y : ℂ) * I) -
          M x ((E : ℂ) + (y : ℂ) * I) - M (-x) ((E : ℂ) + (y : ℂ) * I)
      have hQ_cont : ContinuousOn (fun p : ℝ × ℝ => Q p.1 p.2)
          (Set.Icc (0 : ℝ) (r / 2) ×ˢ Set.Icc (0 : ℝ) 1) := by
        have hV : Continuous fun p : ℝ × ℝ => (almostMathieuPotential α coupling p.2 0 : ℂ) := by
          simp only [almostMathieuPotential, Int.cast_zero, zero_mul, add_zero]
          exact Complex.continuous_ofReal.comp
            (continuous_const.mul (Real.continuous_cos.comp
              (continuous_const.mul continuous_snd)))
        have hz_c : Continuous fun p : ℝ × ℝ => (E : ℂ) + (p.1 : ℂ) * I :=
          continuous_const.add
            ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
        have hmaps : ∀ p ∈ Set.Icc (0 : ℝ) (r / 2) ×ˢ Set.Icc (0 : ℝ) 1,
            ((E : ℂ) + (p.1 : ℂ) * I) ∈ R := fun p hp =>
          ⟨by simpa using hE, by
            simp only [Set.mem_preimage, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
              Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero,
              zero_add, Set.mem_Ioo]
            exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩⟩
        have hM1 : ContinuousOn (fun p : ℝ × ℝ => M p.2 ((E : ℂ) + (p.1 : ℂ) * I))
            (Set.Icc (0 : ℝ) (r / 2) ×ˢ Set.Icc (0 : ℝ) 1) :=
          continuousOn_comp_prod_right (f := M) hM_cont hz_c.continuousOn
            continuous_snd.continuousOn hmaps
        have hM2 : ContinuousOn (fun p : ℝ × ℝ => M (-p.2) ((E : ℂ) + (p.1 : ℂ) * I))
            (Set.Icc (0 : ℝ) (r / 2) ×ˢ Set.Icc (0 : ℝ) 1) :=
          continuousOn_comp_prod_right (f := M) hM_cont hz_c.continuousOn
            continuous_snd.neg.continuousOn hmaps
        exact ((hV.continuousOn.sub hz_c.continuousOn).sub hM1).sub hM2
      have hQ_ne : ∀ p ∈ Set.Icc (0 : ℝ) (r / 2) ×ˢ Set.Icc (0 : ℝ) 1, Q p.1 p.2 ≠ 0 := by
        intro p hp
        rcases eq_or_lt_of_le hp.1.1 with h0 | hpos
        · rw [← h0]; simp only [Q, Complex.ofReal_zero, zero_mul, add_zero]
          rw [hden_E p.2]
          have hi := (hM_im_pos (-p.2) (E : ℂ) hE_R).ne'
          simp [Complex.I_ne_zero, hi]
        · have hz_R : (E : ℂ) + (p.1 : ℂ) * I ∈ R :=
            ⟨by simpa using hE, by
              simp only [Set.mem_preimage, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
                Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero,
                zero_add, Set.mem_Ioo]
              exact ⟨by linarith, by linarith [hp.1.2]⟩⟩
          have him : 0 < ((E : ℂ) + (p.1 : ℂ) * I).im := by simp [hpos]
          have hG := greenDiag_inv_eq α coupling p.2 him
          have hQeq : Q p.1 p.2 = (greenDiag α coupling p.2 ((E : ℂ) + (p.1 : ℂ) * I))⁻¹ := by
            dsimp only [Q]
            rw [hM_eq_pos p.2 _ hz_R him, hM_eq_pos (-p.2) _ hz_R him,
              ← weylMMinus_eq_weylMPlus_neg α coupling p.2 him.ne', hG]
            ring
          rw [hQeq]
          have hi := greenDiag_im_pos α coupling p.2 him
          intro hinv0
          have hG0 := inv_eq_zero.mp hinv0
          rw [hG0, Complex.zero_im] at hi; exact lt_irrefl 0 hi
      have hQinv_cont : ContinuousOn (fun p : ℝ × ℝ => (Q p.1 p.2)⁻¹)
          (Set.Icc (0 : ℝ) (r / 2) ×ˢ Set.Icc (0 : ℝ) 1) := hQ_cont.inv₀ hQ_ne
      obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hQinv_cont
      have hlim_Q : Tendsto (fun y : ℝ => -(∫ x in (0 : ℝ)..1, (Q y x)⁻¹))
          (𝓝[>] (0 : ℝ)) (𝓝 (-(∫ x in (0 : ℝ)..1, (Q 0 x)⁻¹))) := by
        refine Tendsto.neg ?_
        simp_rw [intervalIntegral.integral_of_le zero_le_one]
        refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
          (bound := fun _ : ℝ => B) ?_ ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
        · filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with y hy
          have hc : ContinuousOn (fun x : ℝ => (Q y x)⁻¹) (Set.Icc 0 1) :=
            continuousOn_slice_right (f := fun x y => (Q y x)⁻¹) hQinv_cont ⟨hy.1.le, hy.2.le⟩
          exact (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).aestronglyMeasurable
        · filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with y hy
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact hB (y, x) ⟨⟨hy.1.le, hy.2.le⟩, Set.Ioc_subset_Icc_self hx⟩
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          have hc : ContinuousWithinAt (fun y : ℝ => (Q y x)⁻¹) (Set.Icc 0 (r / 2)) 0 :=
            (continuousOn_slice_left (f := fun y x => (Q y x)⁻¹) hQinv_cont
              (Set.Ioc_subset_Icc_self hx)) 0 ⟨le_rfl, (half_pos hr).le⟩
          refine hc.tendsto.mono_left (nhdsWithin_le_iff.mpr ?_)
          exact Filter.mem_of_superset (Ioo_mem_nhdsGT (half_pos hr)) fun y hy =>
            ⟨hy.1.le, hy.2.le⟩
      have hQ0 : (∫ x in (0 : ℝ)..1, (Q 0 x)⁻¹) =
          ∫ x in (0 : ℝ)..1, (-2 * I * ((M (-x) (E : ℂ)).im : ℂ))⁻¹ :=
        intervalIntegral.integral_congr fun x _ => by
          dsimp only [Q]; simp only [Complex.ofReal_zero, zero_mul, add_zero, hden_E]
      rw [hQ0] at hlim_Q
      refine hlim_Q.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with y hy
      have hzy_R : (E : ℂ) + (y : ℂ) * I ∈ R :=
        ⟨by simpa using hE, by
          simp only [Set.mem_preimage, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
            Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero,
            zero_add, Set.mem_Ioo]
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
      have him : 0 < ((E : ℂ) + (y : ℂ) * I).im := by simp [hy.1]
      have hopen_pos : IsOpen (R ∩ {z : ℂ | 0 < z.im}) :=
        hR_open.inter (isOpen_lt continuous_const Complex.continuous_im)
      have heq_W : W =ᶠ[𝓝 ((E : ℂ) + (y : ℂ) * I)] floquetExponent α coupling := by
        filter_upwards [hopen_pos.mem_nhds ⟨hzy_R, him⟩] with w hw
        dsimp only [W, floquetExponent]
        congr 1
        exact intervalIntegral.integral_congr fun x _ =>
          congrArg Complex.log (hM_eq_pos x w hw.1 hw.2)
      rw [heq_W.deriv_eq, (hasDerivAt_floquetExponent α coupling him).deriv]
      congr 1
      refine intervalIntegral.integral_congr fun x _ => ?_
      have hQeq : Q y x = (greenDiag α coupling x ((E : ℂ) + (y : ℂ) * I))⁻¹ := by
        dsimp only [Q]
        rw [hM_eq_pos x _ hzy_R him, hM_eq_pos (-x) _ hzy_R him,
          ← weylMMinus_eq_weylMPlus_neg α coupling x him.ne', greenDiag_inv_eq α coupling x him]
        ring
      rw [hQeq, inv_inv]
    have hdW_eq : deriv W (E : ℂ) =
        -(∫ x in (0 : ℝ)..1, (-2 * I * ((M (-x) (E : ℂ)).im : ℂ))⁻¹) :=
      tendsto_nhds_unique hdW_t1 hdW_t2
    -- Simplify `-(∫₀¹ (-2 I v(-x))⁻¹) = -I * (∫₀¹ (2 v(x))⁻¹)` and extract imaginary part!
    have hW_im_eq : ∀ t ∈ Set.Ioo a₁ b₁,
        (W (t : ℂ)).im = -(∫ x in (0 : ℝ)..1, (M x (t : ℂ)).arg) := by
      intro t ht
      have hcw : Continuous fun x : ℝ => M x (t : ℂ) :=
        continuous_slice_right (f := M) hM_cont (hE_mem t ht)
      have hcl : Continuous fun x : ℝ => Complex.log (M x (t : ℂ)) :=
        Continuous.clog hcw fun x => Or.inr (hM_im_pos x (t : ℂ) (hE_mem t ht)).ne'
      dsimp only [W]
      rw [Complex.neg_im, ← Complex.imCLM_apply,
        ← Complex.imCLM.intervalIntegral_comp_comm (hcl.intervalIntegrable 0 1)]
      congr 1
      exact intervalIntegral.integral_congr fun x _ => by simp [Complex.log_im]
    have hdW_im : HasDerivAt (fun t : ℝ => (W (t : ℂ)).im) ((deriv W (E : ℂ)).im) E := by
      have hd1 := (hW_diff.differentiableAt (hR_open.mem_nhds hE_R)).hasDerivAt
      simpa [Function.comp_def] using
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt E hd1.comp_ofReal
    have hneg_im_val : -((deriv W (E : ℂ)).im) =
        ∫ x in (0 : ℝ)..1, (2 * (M x (E : ℂ)).im)⁻¹ := by
      rw [hdW_eq, Complex.neg_im, neg_neg]
      have hcw : Continuous fun x : ℝ => (M (-x) (E : ℂ)).im :=
        Complex.continuous_im.comp
          ((continuous_slice_right (f := M) hM_cont hE_R).comp continuous_neg)
      have hci : Continuous fun x : ℝ => (-2 * I * ((M (-x) (E : ℂ)).im : ℂ))⁻¹ :=
        (continuous_const.mul (Complex.continuous_ofReal.comp hcw)).inv₀ fun x => by
          have hi := (hM_im_pos (-x) (E : ℂ) hE_R).ne'
          simp [Complex.I_ne_zero, hi]
      rw [← Complex.imCLM_apply,
        ← Complex.imCLM.intervalIntegral_comp_comm (hci.intervalIntegrable 0 1)]
      have hrew : (∫ x in (0 : ℝ)..1, Complex.imCLM ((-2 * I * ((M (-x) (E : ℂ)).im : ℂ))⁻¹)) =
          ∫ x in (0 : ℝ)..1, (2 * (M (-x) (E : ℂ)).im)⁻¹ := by
        refine intervalIntegral.integral_congr fun x _ => ?_
        have hi := (hM_im_pos (-x) (E : ℂ) hE_R).ne'
        have heq : (-2 * I * ((M (-x) (E : ℂ)).im : ℂ))⁻¹ =
            (((2 * (M (-x) (E : ℂ)).im)⁻¹ : ℝ) : ℂ) * I := by
          symm
          apply eq_inv_of_mul_eq_one_left
          push_cast
          have hne : ((M (-x) (E : ℂ)).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi
          field_simp [hne]
          ring_nf
          simp [Complex.I_sq]
        rw [heq]; simp
      rw [hrew, intervalIntegral.integral_comp_neg (fun x => (2 * (M x (E : ℂ)).im)⁻¹)]
      have hper : Function.Periodic (fun x => (2 * (M x (E : ℂ)).im)⁻¹) 1 := fun x => by
        simp [hM_per]
      have h0 : (-1 : ℝ) + 1 = 0 := by ring
      simpa [h0] using hper.intervalIntegral_add_eq (-1) 0
    have hderiv_arg : HasDerivAt (fun t : ℝ => ∫ x in (0 : ℝ)..1, (M x (t : ℂ)).arg)
        (∫ x in (0 : ℝ)..1, (2 * (M x (E : ℂ)).im)⁻¹) E := by
      have heq : (fun t : ℝ => ∫ x in (0 : ℝ)..1, (M x (t : ℂ)).arg) =ᶠ[𝓝 E]
          fun t => -(W (t : ℂ)).im := by
        filter_upwards [isOpen_Ioo.mem_nhds hE] with t ht
        rw [hW_im_eq t ht, neg_neg]
      have hd := hdW_im.neg
      rw [hneg_im_val] at hd
      exact hd.congr_of_eventuallyEq heq
    have hpos_int : 0 < ∫ x in (0 : ℝ)..1, (2 * (M x (E : ℂ)).im)⁻¹ := by
      have hcw : Continuous fun x : ℝ => (2 * (M x (E : ℂ)).im)⁻¹ :=
        (continuous_const.mul (Complex.continuous_im.comp
          (continuous_slice_right (f := M) hM_cont hE_R))).inv₀ fun x => by
            change 2 * (M x (E : ℂ)).im ≠ 0
            linarith [hM_im_pos x (E : ℂ) hE_R]
      obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), le_rfl, zero_le_one⟩
        hcw.continuousOn
      have hmin_pos : 0 < (2 * (M x₀ (E : ℂ)).im)⁻¹ := by
        have := hM_im_pos x₀ (E : ℂ) hE_R; positivity
      have hm := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
        intervalIntegrable_const (hcw.intervalIntegrable 0 1) fun x hx => hmin hx
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hm
      linarith
    exact ⟨hderiv_arg, hpos_int⟩
  exact ⟨a₁, b₁, r, M, ha₁, ha₁', hb₁', hb₁, hr, hM_diff, hM_cont, hM_per, hM_eq_pos,
    hM_im_pos, hM_riccati, hM_refl, harg_deriv⟩

end SchwarzAndReflectionlessness

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieuKotaniM
