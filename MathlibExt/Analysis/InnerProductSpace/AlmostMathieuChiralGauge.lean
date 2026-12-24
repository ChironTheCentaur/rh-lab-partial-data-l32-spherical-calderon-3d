/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuHolder

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chiral Gauge Unitary Equivalence for the Critical Almost Mathieu Operator

This module formalizes the discrete chiral gauge transform of Becker–Jitomirskaya–Krasovsky
(arXiv:1909.04429v2, Theorem 3.1) directly on `ℓ²(ℤ × ℤ, ℂ)` without direct-integral machinery:

1. **Chiral singular Jacobi operator (`chiralMathieuCLM`):**
   `(H̃_{α, θ} u)(n) = 2 sin(2π(θ + nα)) u(n+1) + 2 sin(2π(θ + (n-1)α)) u(n-1)` on `ℓ²(ℤ, ℂ)`.
2. **Magnetic operators on `ℓ²(ℤ × ℤ, ℂ)` (`magneticAMOCLM`, `magneticChiralCLM`):**
   constructed from unitary phase-weighted lattice permutations (`unitaryPerm2D`).
3. **Exact chiral gauge unitary equivalence (`chiralGauge_intertwines`):**
   the explicit unitary map `(Q h)(u+k, u-k) = e^{iπ(u² - 2uk - k²)α} h(k, u)` from
   `ℓ²(ℤ × ℤ, ℂ)` onto the even-parity subspace `{n + m even}` conjugates `magneticAMOCLM (2 * α)`
   to `magneticChiralCLM α`, while `m ↦ m + 1` commutes with `magneticChiralCLM α` and swaps
   even/odd parity. Hence `spectrum ℂ (magneticAMOCLM (2 * α)) = spectrum ℂ (magneticChiralCLM α)`.
4. **Finite-support Fourier-slice spectral union (`union_spectrum_critical_eq_union_chiral`):**
   for every `α : ℝ`,
   `⋃ θ : ℝ, spectrum ℂ (almostMathieuCLM (2 * α) 1 θ)` equals
   `⋃ θ : ℝ, spectrum ℂ (chiralMathieuCLM α θ)`,
   and for every irrational `α` and every `θ : ℝ`,
   `spectrum ℂ (almostMathieuCLM α 1 θ) = ⋃ θ' : ℝ, spectrum ℂ (chiralMathieuCLM (α / 2) θ')`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

open Complex Filter Set Topology
open scoped _root_.lp _root_.InnerProduct _root_.InnerProductSpace ENNReal

open MathlibExt.Analysis.InnerProductSpace.BilateralShiftOperator

/-- The complex sequence Hilbert space `ℓ²(ℤ × ℤ, ℂ)`. -/
abbrev EllTwo2D : Type := ℓ²(ℤ × ℤ, ℂ)

section ChiralOperator1D

/-- The singular chiral hopping coefficient `2 sin(2π(θ + nα))`. -/
noncomputable def chiralHopping (α θ : ℝ) (n : ℤ) : ℝ :=
  2 * Real.sin (2 * Real.pi * (θ + (n : ℝ) * α))

theorem abs_chiralHopping_le (α θ : ℝ) (n : ℤ) : |chiralHopping α θ n| ≤ 2 := by
  unfold chiralHopping
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [Real.abs_sin_le_one (2 * Real.pi * (θ + (n : ℝ) * α))]

/-- Diagonal multiplication by `chiralHopping α θ`. -/
noncomputable def chiralHoppingCLM (α θ : ℝ) : EllTwo →L[ℂ] EllTwo :=
  diagMulCLM (chiralHopping α θ) 2 (by norm_num) (abs_chiralHopping_le α θ)

/-- **Chiral singular Jacobi operator** on `ℓ²(ℤ, ℂ)`:
`(chiralMathieuCLM α θ u)(n) = 2 sin(2π(θ + nα)) u(n+1) + 2 sin(2π(θ + (n-1)α)) u(n-1)`. -/
noncomputable def chiralMathieuCLM (α θ : ℝ) : EllTwo →L[ℂ] EllTwo :=
  chiralHoppingCLM α θ * (bilateralBackwardCLM (𝕜 := ℂ)) +
    (bilateralShiftCLM (𝕜 := ℂ)) * chiralHoppingCLM α θ

theorem chiralMathieuCLM_apply (α θ : ℝ) (u : EllTwo) (n : ℤ) :
    chiralMathieuCLM α θ u n =
      (chiralHopping α θ n : ℂ) * u (n + 1) +
        (chiralHopping α θ (n - 1) : ℂ) * u (n - 1) := by
  simp only [chiralMathieuCLM, add_apply, mul_apply_eq_comp,
    lp.coeFn_add, Pi.add_apply, chiralHoppingCLM,
    diagMulCLM_apply, bilateralBackwardCLM_apply, bilateralBackwardFun_apply,
    bilateralShiftCLM_apply, bilateralShiftFun_apply]

theorem isSelfAdjoint_chiralMathieuCLM (α θ : ℝ) :
    IsSelfAdjoint (chiralMathieuCLM α θ) := by
  have hB : IsSelfAdjoint (chiralHoppingCLM α θ) :=
    isSelfAdjoint_diagMulCLM (chiralHopping α θ) 2 (by norm_num) (abs_chiralHopping_le α θ)
  have hS : ContinuousLinearMap.adjoint (bilateralShiftCLM (𝕜 := ℂ)) = bilateralBackwardCLM :=
    adjoint_bilateralShiftCLM
  have hS' : ContinuousLinearMap.adjoint (bilateralBackwardCLM (𝕜 := ℂ)) = bilateralShiftCLM := by
    rw [← hS, ContinuousLinearMap.adjoint_adjoint]
  have hBadj : ContinuousLinearMap.adjoint (chiralHoppingCLM α θ) = chiralHoppingCLM α θ := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact hB.star_eq
  rw [IsSelfAdjoint, chiralMathieuCLM, ContinuousLinearMap.star_eq_adjoint, map_add]
  change ContinuousLinearMap.adjoint ((chiralHoppingCLM α θ).comp bilateralBackwardCLM) +
      ContinuousLinearMap.adjoint (bilateralShiftCLM.comp (chiralHoppingCLM α θ)) = _
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, hBadj, hS, hS',
    add_comm]
  rfl

theorem norm_chiralMathieuCLM_le (α θ : ℝ) : ‖chiralMathieuCLM α θ‖ ≤ 4 := by
  have hB : ‖chiralHoppingCLM α θ‖ ≤ 2 :=
    norm_diagMulCLM_le (chiralHopping α θ) 2 (by norm_num) (abs_chiralHopping_le α θ)
  have h1 : ‖bilateralBackwardCLM (𝕜 := ℂ)‖ = 1 := norm_bilateralBackwardCLM
  have h2 : ‖bilateralShiftCLM (𝕜 := ℂ)‖ = 1 := norm_bilateralShiftCLM
  calc ‖chiralMathieuCLM α θ‖
      ≤ ‖chiralHoppingCLM α θ * (bilateralBackwardCLM (𝕜 := ℂ))‖ +
          ‖(bilateralShiftCLM (𝕜 := ℂ)) * chiralHoppingCLM α θ‖ := norm_add_le _ _
    _ ≤ ‖chiralHoppingCLM α θ‖ * ‖bilateralBackwardCLM (𝕜 := ℂ)‖ +
          ‖bilateralShiftCLM (𝕜 := ℂ)‖ * ‖chiralHoppingCLM α θ‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
          (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ 2 * 1 + 1 * 2 := by rw [h1, h2]; linarith
    _ = 4 := by norm_num

theorem chiralMathieuCLM_add_one (α θ : ℝ) :
    chiralMathieuCLM α (θ + 1) = chiralMathieuCLM α θ := by
  ext u n
  simp only [chiralMathieuCLM_apply, chiralHopping]
  have h : ∀ k : ℤ,
      Real.sin (2 * Real.pi * (θ + 1 + (k : ℝ) * α)) =
        Real.sin (2 * Real.pi * (θ + (k : ℝ) * α)) := fun k => by
    rw [show 2 * Real.pi * (θ + 1 + (k : ℝ) * α) =
      2 * Real.pi * (θ + (k : ℝ) * α) + 2 * Real.pi by ring, Real.sin_add_two_pi]
  rw [h n, h (n - 1)]

theorem norm_chiralMathieuCLM_sub_le (α θ₁ θ₂ : ℝ) :
    ‖chiralMathieuCLM α θ₁ - chiralMathieuCLM α θ₂‖ ≤ 8 * Real.pi * |θ₁ - θ₂| := by
  have hdiff : chiralMathieuCLM α θ₁ - chiralMathieuCLM α θ₂ =
      (chiralHoppingCLM α θ₁ - chiralHoppingCLM α θ₂) * (bilateralBackwardCLM (𝕜 := ℂ)) +
        (bilateralShiftCLM (𝕜 := ℂ)) * (chiralHoppingCLM α θ₁ - chiralHoppingCLM α θ₂) := by
    simp only [chiralMathieuCLM, sub_mul, mul_sub]
    abel
  have hbd : ∀ n : ℤ, |chiralHopping α θ₁ n - chiralHopping α θ₂ n| ≤ 4 * Real.pi * |θ₁ - θ₂| := by
    intro n
    unfold chiralHopping
    have hfac : 2 * Real.sin (2 * Real.pi * (θ₁ + (n : ℝ) * α)) -
        2 * Real.sin (2 * Real.pi * (θ₂ + (n : ℝ) * α)) =
        2 * (Real.sin (2 * Real.pi * (θ₁ + (n : ℝ) * α)) -
          Real.sin (2 * Real.pi * (θ₂ + (n : ℝ) * α))) := by ring
    rw [hfac, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlip := Real.abs_sin_sub_sin_le
      (2 * Real.pi * (θ₁ + (n : ℝ) * α)) (2 * Real.pi * (θ₂ + (n : ℝ) * α))
    have harg : 2 * Real.pi * (θ₁ + (n : ℝ) * α) - 2 * Real.pi * (θ₂ + (n : ℝ) * α) =
        2 * Real.pi * (θ₁ - θ₂) := by ring
    rw [harg, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hlip
    linarith
  have hBdiff : ‖chiralHoppingCLM α θ₁ - chiralHoppingCLM α θ₂‖ ≤ 4 * Real.pi * |θ₁ - θ₂| := by
    have heq : chiralHoppingCLM α θ₁ - chiralHoppingCLM α θ₂ =
        diagMulCLM (fun n => chiralHopping α θ₁ n - chiralHopping α θ₂ n)
          (4 * Real.pi * |θ₁ - θ₂|) (by positivity) hbd := by
      ext u n
      simp only [sub_apply, lp.coeFn_sub, Pi.sub_apply,
        chiralHoppingCLM, diagMulCLM_apply]
      push_cast; ring
    rw [heq]
    exact norm_diagMulCLM_le _ _ _ _
  have h1 : ‖bilateralBackwardCLM (𝕜 := ℂ)‖ = 1 := norm_bilateralBackwardCLM
  have h2 : ‖bilateralShiftCLM (𝕜 := ℂ)‖ = 1 := norm_bilateralShiftCLM
  rw [hdiff]
  calc ‖(chiralHoppingCLM α θ₁ - chiralHoppingCLM α θ₂) * (bilateralBackwardCLM (𝕜 := ℂ)) +
          (bilateralShiftCLM (𝕜 := ℂ)) * (chiralHoppingCLM α θ₁ - chiralHoppingCLM α θ₂)‖
      ≤ ‖(chiralHoppingCLM α θ₁ - chiralHoppingCLM α θ₂) * (bilateralBackwardCLM (𝕜 := ℂ))‖ +
          ‖(bilateralShiftCLM (𝕜 := ℂ)) * (chiralHoppingCLM α θ₁ - chiralHoppingCLM α θ₂)‖ :=
        norm_add_le _ _
    _ ≤ ‖chiralHoppingCLM α θ₁ - chiralHoppingCLM α θ₂‖ * ‖bilateralBackwardCLM (𝕜 := ℂ)‖ +
          ‖bilateralShiftCLM (𝕜 := ℂ)‖ * ‖chiralHoppingCLM α θ₁ - chiralHoppingCLM α θ₂‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
          (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ (4 * Real.pi * |θ₁ - θ₂|) * 1 + 1 * (4 * Real.pi * |θ₁ - θ₂|) := by
        rw [h1, h2]; linarith
    _ = 8 * Real.pi * |θ₁ - θ₂| := by ring

theorem continuous_chiralMathieuCLM_phase (α : ℝ) :
    Continuous fun θ : ℝ => chiralMathieuCLM α θ := by
  have hL : LipschitzWith (Real.toNNReal (8 * Real.pi)) fun θ : ℝ => chiralMathieuCLM α θ :=
    LipschitzWith.of_dist_le' fun θ₁ θ₂ => by
      simp only [dist_eq_norm, Real.norm_eq_abs]
      exact norm_chiralMathieuCLM_sub_le α θ₁ θ₂
  exact hL.continuous

end ChiralOperator1D

section UnitaryPerm2D

/-- Helper phase `e(x) = exp(2π i x)`. -/
noncomputable def e2pi (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * I)

theorem norm_e2pi (x : ℝ) : ‖e2pi x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem e2pi_add (x y : ℝ) : e2pi (x + y) = e2pi x * e2pi y := by
  unfold e2pi
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

theorem e2pi_neg (x : ℝ) : e2pi (-x) = star (e2pi x) := by
  unfold e2pi
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]

/-- A phase-weighted lattice permutation `(U f)(p) = e2pi (φ p) * f (e p)` is a unitary
(linear isometry equivalence) on `ℓ²(ℤ × ℤ, ℂ)`. -/
noncomputable def unitaryPerm2D (e : ℤ × ℤ ≃ ℤ × ℤ) (φ : ℤ × ℤ → ℝ) :
    EllTwo2D ≃ₗᵢ[ℂ] EllTwo2D :=
  let toF (f : EllTwo2D) : EllTwo2D := ⟨fun p => e2pi (φ p) * f (e p), by
    apply memℓp_gen
    have hf := (lp.memℓp f).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
    rw [h2] at hf ⊢
    have hcomp := (e.summable_iff (f := fun q => ‖f q‖ ^ (2 : ℝ))).mpr hf
    refine hcomp.congr fun p => ?_
    simp [norm_e2pi]⟩
  let invF (g : EllTwo2D) : EllTwo2D := ⟨fun q => e2pi (-φ (e.symm q)) * g (e.symm q), by
    apply memℓp_gen
    have hg := (lp.memℓp g).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
    rw [h2] at hg ⊢
    have hcomp := (e.symm.summable_iff (f := fun p => ‖g p‖ ^ (2 : ℝ))).mpr hg
    refine hcomp.congr fun q => ?_
    simp [norm_e2pi]⟩
  { toFun := toF
    invFun := invF
    map_add' := fun f g => by
      apply lp.ext; funext p
      change e2pi (φ p) * (f (e p) + g (e p)) = e2pi (φ p) * f (e p) + e2pi (φ p) * g (e p)
      ring
    map_smul' := fun c f => by
      apply lp.ext; funext p
      change e2pi (φ p) * (c * f (e p)) = c * (e2pi (φ p) * f (e p))
      ring
    left_inv := fun f => by
      apply lp.ext; funext q
      change e2pi (-φ (e.symm q)) * (e2pi (φ (e.symm q)) * f (e (e.symm q))) = f q
      rw [← mul_assoc, ← e2pi_add, neg_add_cancel, e2pi, mul_zero, Complex.ofReal_zero,
        zero_mul, Complex.exp_zero, one_mul, e.apply_symm_apply]
    right_inv := fun g => by
      apply lp.ext; funext p
      change e2pi (φ p) * (e2pi (-φ (e.symm (e p))) * g (e.symm (e p))) = g p
      rw [e.symm_apply_apply, ← mul_assoc, ← e2pi_add, add_neg_cancel, e2pi, mul_zero,
        Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    norm_map' := fun f => by
      change ‖toF f‖ = ‖f‖
      have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
      have hsq : ‖toF f‖ ^ 2 = ‖f‖ ^ 2 := by
        have h1 := lp.norm_rpow_eq_tsum hpos (toF f)
        have h2' := lp.norm_rpow_eq_tsum hpos f
        simp only [h2, Real.rpow_two] at h1 h2'
        rw [h1, h2']
        have hcong : (∑' p : ℤ × ℤ, ‖toF f p‖ ^ 2) = ∑' p : ℤ × ℤ, ‖f (e p)‖ ^ 2 :=
          tsum_congr fun p => by
            change ‖e2pi (φ p) * f (e p)‖ ^ 2 = _
            simp [norm_e2pi]
        rw [hcong]
        exact e.tsum_eq (fun q => ‖f q‖ ^ 2)
      have hnn1 : 0 ≤ ‖toF f‖ := norm_nonneg _
      have hnn2 : 0 ≤ ‖f‖ := norm_nonneg f
      nlinarith [sq_nonneg (‖toF f‖ - ‖f‖)] }

theorem star_unitaryPerm2D (e : ℤ × ℤ ≃ ℤ × ℤ) (φ : ℤ × ℤ → ℝ) :
    star (unitaryPerm2D e φ).toContinuousLinearEquiv.toContinuousLinearMap =
      (unitaryPerm2D e φ).symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have h := (unitaryPerm2D e φ).inner_map_map ((unitaryPerm2D e φ).symm x) y
  simpa using h

theorem unitaryPerm2D_apply (e : ℤ × ℤ ≃ ℤ × ℤ) (φ : ℤ × ℤ → ℝ) (f : EllTwo2D) (p : ℤ × ℤ) :
    unitaryPerm2D e φ f p = e2pi (φ p) * f (e p) := rfl

end UnitaryPerm2D

section MagneticOperators2D

def shift2D (dn dm : ℤ) : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1 + dn, p.2 + dm)
  invFun p := (p.1 - dn, p.2 - dm)
  left_inv p := Prod.ext (by dsimp; omega) (by dsimp; omega)
  right_inv p := Prod.ext (by dsimp; omega) (by dsimp; omega)

noncomputable def permCLM (e : ℤ × ℤ ≃ ℤ × ℤ) (φ : ℤ × ℤ → ℝ) : EllTwo2D →L[ℂ] EllTwo2D :=
  (unitaryPerm2D e φ).toContinuousLinearEquiv.toContinuousLinearMap

private theorem permCLM_apply (e : ℤ × ℤ ≃ ℤ × ℤ) (φ : ℤ × ℤ → ℝ) (f : EllTwo2D) (p : ℤ × ℤ) :
    permCLM e φ f p = e2pi (φ p) * f (e p) := rfl

/-- The 2D magnetic critical almost Mathieu operator `T + T⁻¹ + S + S⁻¹` on `ℓ²(ℤ × ℤ, ℂ)`:
`(magneticAMOCLM α f)(k, u) = f(k+1, u) + f(k-1, u) + e(kα) f(k, u-1) + e(-kα) f(k, u+1)`. -/
noncomputable def magneticAMOCLM (α : ℝ) : EllTwo2D →L[ℂ] EllTwo2D :=
  permCLM (shift2D 1 0) (fun _ => 0) +
  permCLM (shift2D (-1) 0) (fun _ => 0) +
  permCLM (shift2D 0 (-1)) (fun p => (p.1 : ℝ) * α) +
  permCLM (shift2D 0 1) (fun p => -((p.1 : ℝ) * α))

/-- Doubled magnetic almost Mathieu operator acting identically on even and odd first coordinates:
`(doubleMagneticAMOCLM α f)(j, u) = f(j+2, u) + f(j-2, u) + e(2⌊j/2⌋α) f(j, u-1)
  + e(-2⌊j/2⌋α) f(j, u+1)`. -/
noncomputable def doubleMagneticAMOCLM (α : ℝ) : EllTwo2D →L[ℂ] EllTwo2D :=
  permCLM (shift2D 2 0) (fun _ => 0) +
  permCLM (shift2D (-2) 0) (fun _ => 0) +
  permCLM (shift2D 0 (-1)) (fun p => 2 * ((p.1 / 2 : ℤ) : ℝ) * α) +
  permCLM (shift2D 0 1) (fun p => -(2 * ((p.1 / 2 : ℤ) : ℝ) * α))

/-- The 2D magnetic chiral singular Jacobi operator on `ℓ²(ℤ × ℤ, ℂ)`:
`(magneticChiralCLM α g)(n, m) = e(α/2 + nα) g(n+1, m-1) + e(α/2 - nα) g(n-1, m+1)
  + e(-α/2 + nα) g(n-1, m-1) + e(-α/2 - nα) g(n+1, m+1)`. -/
noncomputable def magneticChiralCLM (α : ℝ) : EllTwo2D →L[ℂ] EllTwo2D :=
  permCLM (shift2D 1 (-1)) (fun p => α / 2 + (p.1 : ℝ) * α) +
  permCLM (shift2D (-1) 1) (fun p => α / 2 - (p.1 : ℝ) * α) +
  permCLM (shift2D (-1) (-1)) (fun p => -(α / 2) + (p.1 : ℝ) * α) +
  permCLM (shift2D 1 1) (fun p => -(α / 2) - (p.1 : ℝ) * α)

/-- The exact chiral-gauge lattice bijection `(n, m) ↔ (j, u)` sending `(n, m)` with
`r = (n + m) % 2`, `u = (n + m - r) / 2`, `k = (n - m + r) / 2` to `(2k + r, u)`. -/
def chiralBij : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p :=
    let r := (p.1 + p.2) % 2
    let u := (p.1 + p.2 - r) / 2
    let k := (p.1 - p.2 + r) / 2
    (2 * k + r, u)
  invFun q :=
    let r := q.1 % 2
    let k := (q.1 - r) / 2
    (q.2 + k, q.2 - k + r)
  left_inv p := by
    rcases p with ⟨n, m⟩
    dsimp only
    ext <;> omega
  right_inv q := by
    rcases q with ⟨j, u⟩
    dsimp only
    ext <;> omega

noncomputable def chiralPhase (α : ℝ) (p : ℤ × ℤ) : ℝ :=
  let r := (p.1 + p.2) % 2
  let u : ℝ := (((p.1 + p.2 - r) / 2 : ℤ) : ℝ)
  let k : ℝ := (((p.1 - p.2 + r) / 2 : ℤ) : ℝ)
  (u ^ 2 - 2 * u * k - k ^ 2) * α / 2

/-- The chiral gauge unitary `Q : ℓ²(ℤ × ℤ, ℂ) ≃ₗᵢ[ℂ] ℓ²(ℤ × ℤ, ℂ)`. -/
noncomputable def chiralGauge2D (α : ℝ) : EllTwo2D ≃ₗᵢ[ℂ] EllTwo2D :=
  unitaryPerm2D chiralBij (chiralPhase α)

/-- **Exact chiral gauge intertwining on `ℓ²(ℤ × ℤ, ℂ)`:**
`Q (doubleMagneticAMOCLM α f) = magneticChiralCLM α (Q f)`. -/
theorem chiralGauge2D_intertwines (α : ℝ) (f : EllTwo2D) :
    chiralGauge2D α (doubleMagneticAMOCLM α f) = magneticChiralCLM α (chiralGauge2D α f) := by
  apply lp.ext
  funext ⟨n, m⟩
  set r : ℤ := (n + m) % 2
  set u : ℤ := (n + m - r) / 2
  set k : ℤ := (n - m + r) / 2
  have hr : r = 0 ∨ r = 1 := by omega
  have hn : n = u + k := by omega
  have hm : m = u - k + r := by omega
  have hbij : chiralBij (n, m) = (2 * k + r, u) := rfl
  have hdiv : (2 * k + r) / 2 = k := by omega
  -- Evaluate the 4 shifted chiralBij images:
  have h1 : chiralBij (n + 1, m - 1) = (2 * (k + 1) + r, u) := by
    simp only [chiralBij, Equiv.coe_fn_mk]; ext <;> omega
  have h2 : chiralBij (n - 1, m + 1) = (2 * (k - 1) + r, u) := by
    simp only [chiralBij, Equiv.coe_fn_mk]; ext <;> omega
  have h3 : chiralBij (n - 1, m - 1) = (2 * k + r, u - 1) := by
    simp only [chiralBij, Equiv.coe_fn_mk]; ext <;> omega
  have h4 : chiralBij (n + 1, m + 1) = (2 * k + r, u + 1) := by
    simp only [chiralBij, Equiv.coe_fn_mk]; ext <;> omega
  -- Evaluate the 4 phase identities:
  have hu0 : (n + m - (n + m) % 2) / 2 = u := rfl
  have hk0 : (n - m + (n + m) % 2) / 2 = k := rfl
  have hp1 : chiralPhase α (n, m) = (α / 2 + (n : ℝ) * α) + chiralPhase α (n + 1, m - 1) := by
    simp only [chiralPhase]
    have hu1 : (n + 1 + (m - 1) - (n + 1 + (m - 1)) % 2) / 2 = u := by omega
    have hk1 : (n + 1 - (m - 1) + (n + 1 + (m - 1)) % 2) / 2 = k + 1 := by omega
    rw [hu0, hk0, hu1, hk1, hn]; push_cast; ring
  have hp2 : chiralPhase α (n, m) = (α / 2 - (n : ℝ) * α) + chiralPhase α (n - 1, m + 1) := by
    simp only [chiralPhase]
    have hu2 : (n - 1 + (m + 1) - (n - 1 + (m + 1)) % 2) / 2 = u := by omega
    have hk2 : (n - 1 - (m + 1) + (n - 1 + (m + 1)) % 2) / 2 = k - 1 := by omega
    rw [hu0, hk0, hu2, hk2, hn]; push_cast; ring
  have hp3 : chiralPhase α (n, m) + 2 * (k : ℝ) * α =
      (-(α / 2) + (n : ℝ) * α) + chiralPhase α (n - 1, m - 1) := by
    simp only [chiralPhase]
    have hu3 : (n - 1 + (m - 1) - (n - 1 + (m - 1)) % 2) / 2 = u - 1 := by omega
    have hk3 : (n - 1 - (m - 1) + (n - 1 + (m - 1)) % 2) / 2 = k := by omega
    rw [hu0, hk0, hu3, hk3, hn]; push_cast; ring
  have hp4 : chiralPhase α (n, m) + -(2 * (k : ℝ) * α) =
      (-(α / 2) - (n : ℝ) * α) + chiralPhase α (n + 1, m + 1) := by
    simp only [chiralPhase]
    have hu4 : (n + 1 + (m + 1) - (n + 1 + (m + 1)) % 2) / 2 = u + 1 := by omega
    have hk4 : (n + 1 - (m + 1) + (n + 1 + (m + 1)) % 2) / 2 = k := by omega
    rw [hu0, hk0, hu4, hk4, hn]; push_cast; ring
  -- Expand both sides at `(n, m)`
  simp only [chiralGauge2D, unitaryPerm2D_apply, doubleMagneticAMOCLM, magneticChiralCLM,
    add_apply, lp.coeFn_add, Pi.add_apply, permCLM_apply, shift2D,
    Equiv.coe_fn_mk, hbij, hdiv, add_zero]
  have he0 : e2pi 0 = 1 := by simp [e2pi]
  rw [he0, one_mul, one_mul, mul_add, mul_add, mul_add]
  rw [show (2 * k + r + 2, u) = (2 * (k + 1) + r, u) by ext <;> omega,
    show (2 * k + r + -2, u) = (2 * (k - 1) + r, u) by ext <;> omega,
    show (2 * k + r, u + -1) = (2 * k + r, u - 1) by ext <;> omega,
    show (n + 1, m + -1) = (n + 1, m - 1) by ext <;> omega,
    show (n + -1, m + 1) = (n - 1, m + 1) by ext <;> omega,
    show (n + -1, m + -1) = (n - 1, m - 1) by ext <;> omega,
    h1, h2, h3, h4]
  simp only [← mul_assoc, ← e2pi_add]
  rw [← hp1, ← hp2, ← hp3, ← hp4]

theorem spectrum_doubleMagneticAMOCLM_eq_chiral (α : ℝ) :
    spectrum ℂ (doubleMagneticAMOCLM α) = spectrum ℂ (magneticChiralCLM α) := by
  let U : EllTwo2D ≃L[ℂ] EllTwo2D := (chiralGauge2D α).toContinuousLinearEquiv
  have hconj : magneticChiralCLM α =
      U.toContinuousLinearMap * doubleMagneticAMOCLM α * U.symm.toContinuousLinearMap := by
    ext g p
    have h := congrArg (fun x : EllTwo2D => x p) (chiralGauge2D_intertwines α (U.symm g))
    simpa [U] using h.symm
  let uUnit : (EllTwo2D →L[ℂ] EllTwo2D)ˣ :=
    { val := U.toContinuousLinearMap
      inv := U.symm.toContinuousLinearMap
      val_inv := by ext x; simp [U]
      inv_val := by ext x; simp [U] }
  have hconj' : magneticChiralCLM α = uUnit * doubleMagneticAMOCLM α * ↑uUnit⁻¹ := hconj
  rw [hconj']
  ext z
  simp only [spectrum.mem_iff]
  have halg : algebraMap ℂ (EllTwo2D →L[ℂ] EllTwo2D) z -
      (uUnit : EllTwo2D →L[ℂ] EllTwo2D) * doubleMagneticAMOCLM α * ↑uUnit⁻¹ =
      (uUnit : EllTwo2D →L[ℂ] EllTwo2D) *
        (algebraMap ℂ (EllTwo2D →L[ℂ] EllTwo2D) z - doubleMagneticAMOCLM α) * ↑uUnit⁻¹ := by
    rw [mul_sub, sub_mul, ← Algebra.commutes,
      mul_assoc (algebraMap ℂ (EllTwo2D →L[ℂ] EllTwo2D) z), Units.mul_inv, mul_one]
  rw [halg]
  constructor <;> intro h hu
  · apply h
    have h1 : IsUnit ((↑uUnit⁻¹ : EllTwo2D →L[ℂ] EllTwo2D) *
        ((uUnit : EllTwo2D →L[ℂ] EllTwo2D) *
          (algebraMap ℂ (EllTwo2D →L[ℂ] EllTwo2D) z - doubleMagneticAMOCLM α) * ↑uUnit⁻¹) *
        (uUnit : EllTwo2D →L[ℂ] EllTwo2D)) :=
      (uUnit⁻¹.isUnit.mul hu).mul uUnit.isUnit
    simpa [mul_assoc] using h1
  · exact h ((uUnit.isUnit.mul hu).mul uUnit⁻¹.isUnit)

private theorem isSelfAdjoint_add_2D {A B : EllTwo2D →L[ℂ] EllTwo2D}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) : IsSelfAdjoint (A + B) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, map_add,
    ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
    hA.star_eq, hB.star_eq]

private theorem isSelfAdjoint_permCLM_add_inv (e : ℤ × ℤ ≃ ℤ × ℤ) (φ : ℤ × ℤ → ℝ) :
    IsSelfAdjoint (permCLM e φ + permCLM e.symm (fun q => -φ (e.symm q))) := by
  have hstar : ContinuousLinearMap.adjoint (permCLM e φ) =
      permCLM e.symm (fun q => -φ (e.symm q)) := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    have hs := star_unitaryPerm2D e φ
    refine hs.trans ?_
    ext g q
    rfl
  have hstar' : ContinuousLinearMap.adjoint (permCLM e.symm (fun q => -φ (e.symm q))) =
      permCLM e φ := by
    rw [← hstar, ContinuousLinearMap.adjoint_adjoint]
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, map_add, hstar, hstar', add_comm]

theorem isSelfAdjoint_magneticAMOCLM (α : ℝ) : IsSelfAdjoint (magneticAMOCLM α) := by
  have h1 : IsSelfAdjoint (permCLM (shift2D 1 0) (fun _ => 0) +
      permCLM (shift2D (-1) 0) (fun _ => 0)) := by
    have h := isSelfAdjoint_permCLM_add_inv (shift2D 1 0) (fun _ => 0)
    convert h using 2
    ext f p
    simp only [permCLM_apply, shift2D, Equiv.symm_mk, Equiv.coe_fn_mk, neg_zero]
    exact congrArg (fun q => e2pi 0 * f q) (Prod.ext (by omega) (by omega))
  have h2 : IsSelfAdjoint (permCLM (shift2D 0 (-1)) (fun p => (p.1 : ℝ) * α) +
      permCLM (shift2D 0 1) (fun p => -((p.1 : ℝ) * α))) := by
    have h := isSelfAdjoint_permCLM_add_inv (shift2D 0 (-1)) (fun p => (p.1 : ℝ) * α)
    convert h using 2
    ext f p
    simp only [permCLM_apply, shift2D, Equiv.symm_mk, Equiv.coe_fn_mk, sub_zero]
    exact congrArg (fun q => e2pi (-((p.1 : ℝ) * α)) * f q) (Prod.ext (by omega) (by omega))
  have hsplit : magneticAMOCLM α =
      (permCLM (shift2D 1 0) (fun _ => 0) + permCLM (shift2D (-1) 0) (fun _ => 0)) +
      (permCLM (shift2D 0 (-1)) (fun p => (p.1 : ℝ) * α) +
        permCLM (shift2D 0 1) (fun p => -((p.1 : ℝ) * α))) := by
    unfold magneticAMOCLM; abel
  rw [hsplit]
  exact isSelfAdjoint_add_2D h1 h2

theorem isSelfAdjoint_magneticChiralCLM (α : ℝ) : IsSelfAdjoint (magneticChiralCLM α) := by
  have h1 : IsSelfAdjoint (permCLM (shift2D 1 (-1)) (fun p => α / 2 + (p.1 : ℝ) * α) +
      permCLM (shift2D (-1) 1) (fun p => -(α / 2) - (((p.1 - 1 : ℤ) : ℝ) * α))) := by
    have h := isSelfAdjoint_permCLM_add_inv (shift2D 1 (-1)) (fun p => α / 2 + (p.1 : ℝ) * α)
    convert h using 2
    ext f p
    simp only [permCLM_apply, shift2D, Equiv.symm_mk, Equiv.coe_fn_mk]
    exact congrArg₂ (· * ·)
      (congrArg e2pi (by push_cast; ring))
      (congrArg f (Prod.ext (by omega) (by omega)))
  have h1' : permCLM (shift2D (-1) 1) (fun p => -(α / 2) - (((p.1 - 1 : ℤ) : ℝ) * α)) =
      permCLM (shift2D (-1) 1) (fun p => α / 2 - (p.1 : ℝ) * α) := by
    ext f p; simp only [permCLM_apply]; congr 2; push_cast; ring
  rw [h1'] at h1
  have h2 : IsSelfAdjoint (permCLM (shift2D (-1) (-1)) (fun p => -(α / 2) + (p.1 : ℝ) * α) +
      permCLM (shift2D 1 1) (fun p => α / 2 - (((p.1 + 1 : ℤ) : ℝ) * α))) := by
    have h := isSelfAdjoint_permCLM_add_inv (shift2D (-1) (-1)) (fun p => -(α / 2) + (p.1 : ℝ) * α)
    convert h using 2
    ext f p
    simp only [permCLM_apply, shift2D, Equiv.symm_mk, Equiv.coe_fn_mk]
    exact congrArg₂ (· * ·)
      (congrArg e2pi (by push_cast; ring))
      (congrArg f (Prod.ext (by omega) (by omega)))
  have h2' : permCLM (shift2D 1 1) (fun p => α / 2 - (((p.1 + 1 : ℤ) : ℝ) * α)) =
      permCLM (shift2D 1 1) (fun p => -(α / 2) - (p.1 : ℝ) * α) := by
    ext f p; simp only [permCLM_apply]; congr 2; push_cast; ring
  rw [h2'] at h2
  have hsplit : magneticChiralCLM α =
      (permCLM (shift2D 1 (-1)) (fun p => α / 2 + (p.1 : ℝ) * α) +
        permCLM (shift2D (-1) 1) (fun p => α / 2 - (p.1 : ℝ) * α)) +
      (permCLM (shift2D (-1) (-1)) (fun p => -(α / 2) + (p.1 : ℝ) * α) +
        permCLM (shift2D 1 1) (fun p => -(α / 2) - (p.1 : ℝ) * α)) := by
    unfold magneticChiralCLM; abel
  rw [hsplit]
  exact isSelfAdjoint_add_2D h1 h2

/-- `spectrum ℂ (doubleMagneticAMOCLM α) = spectrum ℂ (magneticAMOCLM (2 * α))`, since
`doubleMagneticAMOCLM α` acts as two decoupled identical copies of `magneticAMOCLM (2 * α)` on
even and odd first coordinates. -/
theorem spectrum_doubleMagneticAMOCLM_eq_magneticAMOCLM (α : ℝ) :
    spectrum ℂ (doubleMagneticAMOCLM α) = spectrum ℂ (magneticAMOCLM (2 * α)) := by
  let e2 : (ℤ × ℤ) × Bool ≃ ℤ × ℤ :=
    { toFun := fun ⟨⟨k, u⟩, b⟩ => (2 * k + if b then 1 else 0, u)
      invFun := fun ⟨j, u⟩ => ((j / 2, u), decide (j % 2 = 1))
      left_inv := fun ⟨⟨k, u⟩, b⟩ => by
        cases b
        · simp
        · refine Prod.ext (Prod.ext (by dsimp; omega) rfl) (by simp)
      right_inv := fun ⟨j, u⟩ => by
        dsimp only
        by_cases hj : j % 2 = 1
        · simp [hj]; omega
        · have hj0 : j % 2 = 0 := by omega
          simp [hj]; omega }
  let projFun (r : ℤ) (f : EllTwo2D) : EllTwo2D :=
    ⟨fun p => f (2 * p.1 + r, p.2), by
      apply memℓp_gen
      have hf := (lp.memℓp f).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
      rw [h2] at hf ⊢
      have hinj : Function.Injective (fun p : ℤ × ℤ => (2 * p.1 + r, p.2)) := by
        intro ⟨k₁, u₁⟩ ⟨k₂, u₂⟩ h
        simp only [Prod.mk.injEq] at h
        ext <;> omega
      exact hf.comp_injective hinj⟩
  let proj (r : ℤ) (hr : r = 0 ∨ r = 1) : EllTwo2D →L[ℂ] EllTwo2D :=
    LinearMap.mkContinuous
      { toFun := projFun r
        map_add' := fun f g => by apply lp.ext; funext p; rfl
        map_smul' := fun c f => by apply lp.ext; funext p; rfl }
      1 (fun f => by
        rw [one_mul]
        change ‖projFun r f‖ ≤ ‖f‖
        have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
        have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
        have hsq : ‖projFun r f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
          have h1 := lp.norm_rpow_eq_tsum hpos (projFun r f)
          have h2' := lp.norm_rpow_eq_tsum hpos f
          have hs : Summable fun q : ℤ × ℤ => ‖f q‖ ^ 2 := by
            simpa only [h2, Real.rpow_two] using (lp.memℓp f).summable hpos
          simp only [h2, Real.rpow_two] at h1 h2'
          rw [h1, h2', ← e2.tsum_eq (fun q => ‖f q‖ ^ 2)]
          have hcomp : Summable fun pb : (ℤ × ℤ) × Bool => ‖f (e2 pb)‖ ^ 2 :=
            (e2.summable_iff (f := fun q => ‖f q‖ ^ 2)).mpr hs
          rw [hcomp.tsum_prod' (fun _ => Summable.of_finite)]
          have hcol : Summable fun p : ℤ × ℤ => ∑' b : Bool, ‖f (e2 (p, b))‖ ^ 2 :=
            (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp hcomp |>.2
          have hps : Summable fun p : ℤ × ℤ => ‖projFun r f p‖ ^ 2 := by
            simpa only [h2, Real.rpow_two] using (lp.memℓp (projFun r f)).summable hpos
          refine Summable.tsum_le_tsum (fun p => ?_) hps hcol
          rw [tsum_bool]
          rcases hr with rfl | rfl
          · have : ‖projFun 0 f p‖ ^ 2 = ‖f (e2 (p, false))‖ ^ 2 := by
              change ‖f (2 * p.1 + 0, p.2)‖ ^ 2 = ‖f (2 * p.1 + 0, p.2)‖ ^ 2; rfl
            rw [this]; linarith [sq_nonneg ‖f (e2 (p, true))‖]
          · have : ‖projFun 1 f p‖ ^ 2 = ‖f (e2 (p, true))‖ ^ 2 := by
              change ‖f (2 * p.1 + 1, p.2)‖ ^ 2 = ‖f (2 * p.1 + 1, p.2)‖ ^ 2; rfl
            rw [this]; linarith [sq_nonneg ‖f (e2 (p, false))‖]
        exact le_of_sq_le_sq hsq (norm_nonneg _))
  let embFun (r : ℤ) (hr : r = 0 ∨ r = 1) (g : EllTwo2D) : EllTwo2D :=
    ⟨fun q => if q.1 % 2 = r then g (q.1 / 2, q.2) else 0, by
      apply memℓp_gen
      have hg : Summable fun p : ℤ × ℤ => ‖g p‖ ^ 2 := by
        have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
        have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
        simpa only [h2, Real.rpow_two] using (lp.memℓp g).summable hpos
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
      rw [h2]
      simp_rw [Real.rpow_two]
      rw [← e2.summable_iff]
      refine (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr ⟨fun _ => Summable.of_finite, ?_⟩
      refine hg.congr fun p => ?_
      rw [tsum_bool]
      rcases hr with rfl | rfl
      · simp [e2]
      · have h1' : (2 * p.1 + 1) % 2 = 1 := by omega
        have hd1 : (2 * p.1 + 1) / 2 = p.1 := by omega
        simp [e2, h1', hd1]⟩
  let emb (r : ℤ) (hr : r = 0 ∨ r = 1) : EllTwo2D →L[ℂ] EllTwo2D :=
    LinearMap.mkContinuous
      { toFun := embFun r hr
        map_add' := fun g₁ g₂ => by
          apply lp.ext; funext q
          change (if q.1 % 2 = r then g₁ (q.1 / 2, q.2) + g₂ (q.1 / 2, q.2) else 0) =
            (if q.1 % 2 = r then g₁ (q.1 / 2, q.2) else 0) +
              (if q.1 % 2 = r then g₂ (q.1 / 2, q.2) else 0)
          split_ifs <;> simp
        map_smul' := fun c g => by
          apply lp.ext; funext q
          change (if q.1 % 2 = r then c * g (q.1 / 2, q.2) else 0) =
            c * (if q.1 % 2 = r then g (q.1 / 2, q.2) else 0)
          split_ifs <;> simp }
      1 (fun g => by
        rw [one_mul]
        change ‖embFun r hr g‖ ≤ ‖g‖
        have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
        have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
        have hsq : ‖embFun r hr g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
          have h1 := lp.norm_rpow_eq_tsum hpos (embFun r hr g)
          have h2' := lp.norm_rpow_eq_tsum hpos g
          have hs : Summable fun q : ℤ × ℤ => ‖embFun r hr g q‖ ^ 2 := by
            simpa only [h2, Real.rpow_two] using (lp.memℓp (embFun r hr g)).summable hpos
          simp only [h2, Real.rpow_two] at h1 h2'
          rw [h1, h2', ← e2.tsum_eq (fun q => ‖embFun r hr g q‖ ^ 2)]
          have hcomp : Summable fun pb : (ℤ × ℤ) × Bool => ‖embFun r hr g (e2 pb)‖ ^ 2 :=
            (e2.summable_iff (f := fun q => ‖embFun r hr g q‖ ^ 2)).mpr hs
          rw [hcomp.tsum_prod' (fun _ => Summable.of_finite)]
          refine le_of_eq (tsum_congr fun p => ?_)
          rw [tsum_bool]
          rcases hr with rfl | rfl
          · change ‖if (2 * p.1 + 0) % 2 = 0 then g ((2 * p.1 + 0) / 2, p.2) else 0‖ ^ 2 +
              ‖if (2 * p.1 + 1) % 2 = 0 then g ((2 * p.1 + 1) / 2, p.2) else 0‖ ^ 2 = ‖g p‖ ^ 2
            simp
          · have h1' : (2 * p.1 + 1) % 2 = 1 := by omega
            have hd1 : (2 * p.1 + 1) / 2 = p.1 := by omega
            change ‖if (2 * p.1 + 0) % 2 = 1 then g ((2 * p.1 + 0) / 2, p.2) else 0‖ ^ 2 +
              ‖if (2 * p.1 + 1) % 2 = 1 then g ((2 * p.1 + 1) / 2, p.2) else 0‖ ^ 2 = ‖g p‖ ^ 2
            simp [h1', hd1]
        exact le_of_sq_le_sq hsq (norm_nonneg _))
  have hproj_apply : ∀ r hr (f : EllTwo2D) (p : ℤ × ℤ), proj r hr f p = f (2 * p.1 + r, p.2) :=
    fun _ _ _ _ => rfl
  have hemb_apply : ∀ r hr (g : EllTwo2D) (q : ℤ × ℤ),
      emb r hr g q = if q.1 % 2 = r then g (q.1 / 2, q.2) else 0 := fun _ _ _ _ => rfl
  have hpe : ∀ r hr, proj r hr * emb r hr = 1 := fun r hr => by
    ext g p
    change (if (2 * p.1 + r) % 2 = r then g ((2 * p.1 + r) / 2, p.2) else 0) = g p
    have hmod : (2 * p.1 + r) % 2 = r := by omega
    have hdiv : (2 * p.1 + r) / 2 = p.1 := by omega
    simp [hmod, hdiv]
  have hep_sum : emb 0 (Or.inl rfl) * proj 0 (Or.inl rfl) +
      emb 1 (Or.inr rfl) * proj 1 (Or.inr rfl) = 1 := by
    ext f q
    change (if q.1 % 2 = 0 then f (2 * (q.1 / 2) + 0, q.2) else 0) +
      (if q.1 % 2 = 1 then f (2 * (q.1 / 2) + 1, q.2) else 0) = f q
    rcases (by omega : q.1 % 2 = 0 ∨ q.1 % 2 = 1) with h0 | h1
    · have hq : (2 * (q.1 / 2), q.2) = q := Prod.ext (by omega) rfl
      simp [h0, hq]
    · have hq : (2 * (q.1 / 2) + 1, q.2) = q := Prod.ext (by omega) rfl
      simp [h1, hq]
  have hcomm_p : ∀ r hr, proj r hr * doubleMagneticAMOCLM α =
      magneticAMOCLM (2 * α) * proj r hr := fun r hr => by
    ext f ⟨k, u⟩
    change proj r hr (doubleMagneticAMOCLM α f) (k, u) =
      magneticAMOCLM (2 * α) (proj r hr f) (k, u)
    simp only [hproj_apply, doubleMagneticAMOCLM, magneticAMOCLM, add_apply,
      lp.coeFn_add, Pi.add_apply, permCLM_apply, shift2D, Equiv.coe_fn_mk, add_zero]
    have hdiv : (2 * k + r) / 2 = k := by omega
    have h1 : 2 * k + r + 2 = 2 * (k + 1) + r := by omega
    have h2 : 2 * k + r + -2 = 2 * (k + -1) + r := by omega
    have harg : 2 * (k : ℝ) * α = (k : ℝ) * (2 * α) := by ring
    rw [hdiv, h1, h2, harg]
  have hcomm_e : ∀ r hr, doubleMagneticAMOCLM α * emb r hr =
      emb r hr * magneticAMOCLM (2 * α) := fun r hr => by
    ext g ⟨j, u⟩
    change doubleMagneticAMOCLM α (emb r hr g) (j, u) =
      emb r hr (magneticAMOCLM (2 * α) g) (j, u)
    simp only [hemb_apply, doubleMagneticAMOCLM, magneticAMOCLM, add_apply,
      lp.coeFn_add, Pi.add_apply, permCLM_apply, shift2D, Equiv.coe_fn_mk, add_zero]
    have hm1 : (j + 2) % 2 = j % 2 := by omega
    have hm2 : (j + -2) % 2 = j % 2 := by omega
    have hd1 : (j + 2) / 2 = j / 2 + 1 := by omega
    have hd2 : (j + -2) / 2 = j / 2 + -1 := by omega
    rw [hm1, hm2, hd1, hd2]
    by_cases hj : j % 2 = r
    · simp only [hj, ↓reduceIte]
      have harg : 2 * ((j / 2 : ℤ) : ℝ) * α = ((j / 2 : ℤ) : ℝ) * (2 * α) := by ring
      rw [harg]
    · simp [hj]
  ext z
  simp only [spectrum.mem_iff]
  set A : EllTwo2D →L[ℂ] EllTwo2D := algebraMap ℂ _ z - doubleMagneticAMOCLM α
  set B : EllTwo2D →L[ℂ] EllTwo2D := algebraMap ℂ _ z - magneticAMOCLM (2 * α)
  have hcp : ∀ r hr, proj r hr * A = B * proj r hr := fun r hr => by
    simp only [A, B, mul_sub, sub_mul, hcomm_p r hr, ← Algebra.commutes]
  have hce : ∀ r hr, A * emb r hr = emb r hr * B := fun r hr => by
    simp only [A, B, sub_mul, mul_sub, hcomm_e r hr, Algebra.commutes]
  constructor <;> intro h hu
  · apply h
    obtain ⟨V, hV⟩ := hu
    let S : EllTwo2D →L[ℂ] EllTwo2D :=
      emb 0 (Or.inl rfl) * ↑V⁻¹ * proj 0 (Or.inl rfl) +
      emb 1 (Or.inr rfl) * ↑V⁻¹ * proj 1 (Or.inr rfl)
    have hAS_term : ∀ r hr,
        A * (emb r hr * (↑V⁻¹ : EllTwo2D →L[ℂ] EllTwo2D) * proj r hr) = emb r hr * proj r hr :=
      fun r hr => by
        calc A * (emb r hr * ↑V⁻¹ * proj r hr)
            = (A * emb r hr) * ↑V⁻¹ * proj r hr := by simp only [mul_assoc]
          _ = (emb r hr * B) * ↑V⁻¹ * proj r hr := by rw [hce r hr]
          _ = emb r hr * ((V : EllTwo2D →L[ℂ] EllTwo2D) * ↑V⁻¹) * proj r hr := by
              rw [← hV]; simp only [mul_assoc]
          _ = emb r hr * proj r hr := by rw [Units.mul_inv, mul_one]
    have hSA_term : ∀ r hr,
        (emb r hr * (↑V⁻¹ : EllTwo2D →L[ℂ] EllTwo2D) * proj r hr) * A = emb r hr * proj r hr :=
      fun r hr => by
        calc emb r hr * ↑V⁻¹ * proj r hr * A
            = emb r hr * ↑V⁻¹ * (proj r hr * A) := by simp only [mul_assoc]
          _ = emb r hr * ↑V⁻¹ * (B * proj r hr) := by rw [hcp r hr]
          _ = emb r hr * ((↑V⁻¹ : EllTwo2D →L[ℂ] EllTwo2D) * (V : EllTwo2D →L[ℂ] EllTwo2D)) *
                proj r hr := by
              rw [← hV]; simp only [mul_assoc]
          _ = emb r hr * proj r hr := by rw [Units.inv_mul, mul_one]
    have hAS : A * S = 1 := by
      dsimp only [S]
      rw [mul_add, hAS_term 0 (Or.inl rfl), hAS_term 1 (Or.inr rfl), hep_sum]
    have hSA : S * A = 1 := by
      dsimp only [S]
      rw [add_mul, hSA_term 0 (Or.inl rfl), hSA_term 1 (Or.inr rfl), hep_sum]
    exact ⟨⟨A, S, hAS, hSA⟩, rfl⟩
  · apply h
    obtain ⟨W, hW⟩ := hu
    let T : EllTwo2D →L[ℂ] EllTwo2D := proj 0 (Or.inl rfl) * ↑W⁻¹ * emb 0 (Or.inl rfl)
    have hBT : B * T = 1 := by
      calc B * (proj 0 (Or.inl rfl) * ↑W⁻¹ * emb 0 (Or.inl rfl))
          = (B * proj 0 (Or.inl rfl)) * ↑W⁻¹ * emb 0 (Or.inl rfl) := by simp only [mul_assoc]
        _ = (proj 0 (Or.inl rfl) * A) * ↑W⁻¹ * emb 0 (Or.inl rfl) := by rw [← hcp 0 (Or.inl rfl)]
        _ = proj 0 (Or.inl rfl) * ((W : EllTwo2D →L[ℂ] EllTwo2D) * ↑W⁻¹) * emb 0 (Or.inl rfl) := by
            rw [← hW]; simp only [mul_assoc]
        _ = proj 0 (Or.inl rfl) * emb 0 (Or.inl rfl) := by rw [Units.mul_inv, mul_one]
        _ = 1 := hpe 0 (Or.inl rfl)
    have hTB : T * B = 1 := by
      calc proj 0 (Or.inl rfl) * ↑W⁻¹ * emb 0 (Or.inl rfl) * B
          = proj 0 (Or.inl rfl) * ↑W⁻¹ * (emb 0 (Or.inl rfl) * B) := by simp only [mul_assoc]
        _ = proj 0 (Or.inl rfl) * ↑W⁻¹ * (A * emb 0 (Or.inl rfl)) := by rw [← hce 0 (Or.inl rfl)]
        _ = proj 0 (Or.inl rfl) *
              ((↑W⁻¹ : EllTwo2D →L[ℂ] EllTwo2D) * (W : EllTwo2D →L[ℂ] EllTwo2D)) *
              emb 0 (Or.inl rfl) := by
            rw [← hW]; simp only [mul_assoc]
        _ = proj 0 (Or.inl rfl) * emb 0 (Or.inl rfl) := by rw [Units.inv_mul, mul_one]
        _ = 1 := hpe 0 (Or.inl rfl)
    exact ⟨⟨B, T, hBT, hTB⟩, rfl⟩

theorem spectrum_magneticAMOCLM_eq_magneticChiralCLM (α : ℝ) :
    spectrum ℂ (magneticAMOCLM (2 * α)) = spectrum ℂ (magneticChiralCLM α) :=
  (spectrum_doubleMagneticAMOCLM_eq_magneticAMOCLM α).symm.trans
    (spectrum_doubleMagneticAMOCLM_eq_chiral α)

end MagneticOperators2D

section FourierSliceSpectrum

private noncomputable local instance :
    IsometricContinuousFunctionalCalculus ℝ (EllTwo2D →L[ℂ] EllTwo2D) IsSelfAdjoint :=
  IsSelfAdjoint.instIsometricContinuousFunctionalCalculus

private instance instNontrivialEllTwo : Nontrivial EllTwo := by
  refine ⟨⟨lp.single 2 (0 : ℤ) (1 : ℂ), 0, ?_⟩⟩
  intro h
  have h0 := congrArg (fun u : EllTwo => u 0) h
  simp at h0

private instance instNontrivialEllTwo2D : Nontrivial EllTwo2D := by
  refine ⟨⟨lp.single 2 ((0 : ℤ), (0 : ℤ)) (1 : ℂ), 0, ?_⟩⟩
  intro h
  have h0 := congrArg (fun f : EllTwo2D => f (0, 0)) h
  simp at h0

private instance instNontrivialEllTwo2DOp : Nontrivial (EllTwo2D →L[ℂ] EllTwo2D) := by
  refine ⟨⟨1, 0, ?_⟩⟩
  intro h
  have h0 := congrArg (fun T : EllTwo2D →L[ℂ] EllTwo2D =>
    T (lp.single 2 ((0 : ℤ), (0 : ℤ)) (1 : ℂ)) (0, 0)) h
  simp at h0

/-- Discrete root-of-unity orthogonality: for `M ≥ 1` and `d : ℤ` with `|d| < M`,
`∑ j : Fin M, e2pi (d * j / M) = if d = 0 then M else 0`. -/
private theorem sum_e2pi_div_eq {M : ℕ} (hM : 1 ≤ M) {d : ℤ} (hd : |d| < (M : ℤ)) :
    (∑ j : Fin M, e2pi ((d : ℝ) * (j : ℝ) / (M : ℝ))) = if d = 0 then (M : ℂ) else 0 := by
  by_cases hd0 : d = 0
  · subst hd0
    simp [e2pi]
  · simp only [hd0, ↓reduceIte]
    set ζ : ℂ := e2pi ((d : ℝ) / (M : ℝ))
    have hpow : ∀ j : Fin M, e2pi ((d : ℝ) * (j : ℝ) / (M : ℝ)) = ζ ^ (j : ℕ) := fun j => by
      simp only [ζ, e2pi, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    simp_rw [hpow]
    rw [Fin.sum_univ_eq_sum_range (fun j => ζ ^ j)]
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1
      dsimp only [ζ, e2pi] at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
      have hre : (d : ℝ) / (M : ℝ) = (k : ℝ) := by
        have hI : ((2 * Real.pi * ((d : ℝ) / (M : ℝ)) : ℝ) : ℂ) * I =
            ((k : ℝ) * (2 * Real.pi) : ℝ) * I := by
          push_cast at hk ⊢; linear_combination hk
        have hmul := mul_right_cancel₀ Complex.I_ne_zero hI
        have hreal : 2 * Real.pi * ((d : ℝ) / (M : ℝ)) = (k : ℝ) * (2 * Real.pi) := by
          exact_mod_cast hmul
        have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
        nlinarith
      have hdk : d = k * (M : ℤ) := by
        have : (d : ℝ) = (k : ℝ) * (M : ℝ) := (div_eq_iff hM0).mp hre
        exact_mod_cast this
      have hk0 : k ≠ 0 := fun h => hd0 (by rw [hdk, h, zero_mul])
      have habs : (M : ℤ) ≤ |d| := by
        rw [hdk, abs_mul, abs_of_pos (by omega : (0 : ℤ) < M)]
        have : 1 ≤ |k| := Int.one_le_abs hk0
        nlinarith
      omega
    rw [geom_sum_eq hζ_ne1]
    have hζM : ζ ^ M = 1 := by
      simp only [ζ, e2pi, ← Complex.exp_nat_mul]
      have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
      have harg : (M : ℂ) * (((2 * Real.pi * ((d : ℝ) / (M : ℝ)) : ℝ) : ℂ) * I) =
          (d : ℂ) * (2 * Real.pi * I) := by
        push_cast; field_simp [hM0]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I d
    rw [hζM, sub_self, zero_div]

/-- Discrete Parseval identity for any finite trigonometric sum over `m ∈ Finset.Icc (-N) N`
averaged at `M = 2 * N + 3` roots of unity `j / M`. -/
private theorem discrete_parseval (N : ℕ) (c : ℤ → ℂ) :
    (∑ j : Fin (2 * N + 3),
        ‖∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          c m * e2pi ((m : ℝ) * (j : ℝ) / (2 * N + 3 : ℝ))‖ ^ 2) =
      ((2 * N + 3 : ℕ) : ℝ) * ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖c m‖ ^ 2 := by
  set M : ℕ := 2 * N + 3
  set S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hM1 : 1 ≤ M := by omega
  -- Lift to `ℂ` via `‖z‖ ^ 2 = (z * star z).re`
  have hC : ((∑ j : Fin M,
      ‖∑ m ∈ S, c m * e2pi ((m : ℝ) * (j : ℝ) / (M : ℝ))‖ ^ 2 : ℝ) : ℂ) =
      ((M : ℂ) * ∑ m ∈ S, ((‖c m‖ ^ 2 : ℝ) : ℂ)) := by
    push_cast
    have hnorm : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = z * star z := fun z => by
      symm
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; rfl
    simp_rw [hnorm]
    calc ∑ j : Fin M,
          (∑ m ∈ S, c m * e2pi ((m : ℝ) * (j : ℝ) / (M : ℝ))) *
            star (∑ k ∈ S, c k * e2pi ((k : ℝ) * (j : ℝ) / (M : ℝ)))
        = ∑ j : Fin M, ∑ m ∈ S, ∑ k ∈ S,
            c m * star (c k) * e2pi (((m - k : ℤ) : ℝ) * (j : ℝ) / (M : ℝ)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [star_mul', ← e2pi_neg]
          have harg : e2pi ((m : ℝ) * (j : ℝ) / (M : ℝ)) *
              e2pi (-((k : ℝ) * (j : ℝ) / (M : ℝ))) =
              e2pi (((m - k : ℤ) : ℝ) * (j : ℝ) / (M : ℝ)) := by
            rw [← e2pi_add]; congr 1; push_cast; ring
          calc c m * e2pi ((m : ℝ) * (j : ℝ) / (M : ℝ)) *
                (star (c k) * e2pi (-((k : ℝ) * (j : ℝ) / (M : ℝ))))
              = c m * star (c k) * (e2pi ((m : ℝ) * (j : ℝ) / (M : ℝ)) *
                  e2pi (-((k : ℝ) * (j : ℝ) / (M : ℝ)))) := by ring
            _ = c m * star (c k) * e2pi (((m - k : ℤ) : ℝ) * (j : ℝ) / (M : ℝ)) := by
                rw [harg]
      _ = ∑ m ∈ S, ∑ k ∈ S, c m * star (c k) *
            (∑ j : Fin M, e2pi (((m - k : ℤ) : ℝ) * (j : ℝ) / (M : ℝ))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.mul_sum]
      _ = ∑ m ∈ S, ∑ k ∈ S, c m * star (c k) * (if m - k = 0 then (M : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun k hk => ?_
          have hm' := Finset.mem_Icc.mp hm
          have hk' := Finset.mem_Icc.mp hk
          have hlt : |m - k| < (M : ℤ) := by
            rw [abs_lt]; constructor <;> omega
          rw [sum_e2pi_div_eq hM1 hlt]
      _ = (M : ℂ) * ∑ m ∈ S, (c m * star (c m)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hsub : ∀ k : ℤ, (m - k = 0) ↔ k = m := fun k => by omega
          simp only [hsub, mul_ite, mul_zero, Finset.sum_ite_eq', hm, ↓reduceIte]
          ring
  exact_mod_cast hC

/-- Horizontal truncation of `ψ : EllTwo2D` to `|m| ≤ N`. -/
private noncomputable def truncM (N : ℕ) (ψ : EllTwo2D) : EllTwo2D :=
  ⟨fun p => if |p.2| ≤ (N : ℤ) then ψ p else 0, by
    apply memℓp_gen
    have hψ := (lp.memℓp ψ).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
    rw [h2] at hψ ⊢
    refine hψ.of_nonneg_of_le (fun _ => by positivity) fun p => ?_
    split_ifs <;> simp⟩

private theorem truncM_apply (N : ℕ) (ψ : EllTwo2D) (p : ℤ × ℤ) :
    truncM N ψ p = if |p.2| ≤ (N : ℤ) then ψ p else 0 := rfl

/-- Finite Fourier slice `φ_{N, θ}(n) = ∑_{m ∈ [-N, N]} ψ(n, m) e2pi (m θ)` in `EllTwo`. -/
private noncomputable def fourierSlice (N : ℕ) (θ : ℝ) (ψ : EllTwo2D) : EllTwo :=
  ⟨fun n => ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ψ (n, m) * e2pi ((m : ℝ) * θ), by
    apply memℓp_gen
    have hψ := (lp.memℓp ψ).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
    rw [h2] at hψ ⊢
    have hrow : ∀ m : ℤ, Summable fun n : ℤ => ‖ψ (n, m)‖ ^ 2 := fun m => by
      have hinj : Function.Injective (fun n : ℤ => (n, m)) := fun _ _ h => (Prod.mk.inj h).1
      exact (hψ.comp_injective hinj).congr fun n => by simp
    have hsum_fin : Summable fun n : ℤ =>
        (((Finset.Icc (-(N : ℤ)) (N : ℤ)).card : ℝ) *
          ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖ψ (n, m)‖ ^ 2) :=
      (summable_sum fun m _ => hrow m).mul_left _
    refine hsum_fin.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    simp only [Real.rpow_two]
    set S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    have htri : ‖∑ m ∈ S, ψ (n, m) * e2pi ((m : ℝ) * θ)‖ ≤ ∑ m ∈ S, ‖ψ (n, m)‖ := by
      calc ‖∑ m ∈ S, ψ (n, m) * e2pi ((m : ℝ) * θ)‖
          ≤ ∑ m ∈ S, ‖ψ (n, m) * e2pi ((m : ℝ) * θ)‖ := norm_sum_le _ _
        _ = ∑ m ∈ S, ‖ψ (n, m)‖ := Finset.sum_congr rfl fun m _ => by
            rw [norm_mul, norm_e2pi, mul_one]
    have hcs : (∑ m ∈ S, ‖ψ (n, m)‖) ^ 2 ≤ (S.card : ℝ) * ∑ m ∈ S, ‖ψ (n, m)‖ ^ 2 := by
      have h0 : (0 : ℝ) ≤ ∑ a ∈ S, ∑ b ∈ S, (‖ψ (n, a)‖ - ‖ψ (n, b)‖) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ a ∈ S, ∑ b ∈ S, (‖ψ (n, a)‖ - ‖ψ (n, b)‖) ^ 2 =
          2 * ((S.card : ℝ) * ∑ a ∈ S, ‖ψ (n, a)‖ ^ 2 - (∑ a ∈ S, ‖ψ (n, a)‖) ^ 2) := by
        have h1 : ∀ a ∈ S, ∑ b ∈ S, (‖ψ (n, a)‖ - ‖ψ (n, b)‖) ^ 2 =
            (S.card : ℝ) * ‖ψ (n, a)‖ ^ 2 - 2 * ‖ψ (n, a)‖ * (∑ b ∈ S, ‖ψ (n, b)‖) +
              ∑ b ∈ S, ‖ψ (n, b)‖ ^ 2 := fun a _ => by
          simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            nsmul_eq_mul, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
        ring
      linarith
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs⟩

private theorem fourierSlice_apply (N : ℕ) (θ : ℝ) (ψ : EllTwo2D) (n : ℤ) :
    fourierSlice N θ ψ n =
      ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ψ (n, m) * e2pi ((m : ℝ) * θ) := rfl

/-- Discrete Parseval lifted to `EllTwo` norms: if `ψ` vanishes for `|m| > N`, then
`∑ j : Fin (2*N+3), ‖fourierSlice N (j / (2*N+3)) ψ‖ ^ 2 = (2*N+3) * ‖ψ‖ ^ 2`. -/
private theorem sum_norm_sq_fourierSlice (N : ℕ) (ψ : EllTwo2D)
    (hsupp : ∀ n m : ℤ, (N : ℤ) < |m| → ψ (n, m) = 0) :
    (∑ j : Fin (2 * N + 3),
        ‖fourierSlice N ((j : ℝ) / (2 * N + 3 : ℝ)) ψ‖ ^ 2) =
      ((2 * N + 3 : ℕ) : ℝ) * ‖ψ‖ ^ 2 := by
  set M : ℕ := 2 * N + 3
  set S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hM_cast : (M : ℝ) = (2 * (N : ℝ) + 3) := by dsimp [M]; push_cast; ring
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  have hslice : ∀ j : Fin M, ‖fourierSlice N ((j : ℝ) / (M : ℝ)) ψ‖ ^ 2 =
      ∑' n : ℤ, ‖fourierSlice N ((j : ℝ) / (M : ℝ)) ψ n‖ ^ 2 := fun j => by
    have h := lp.norm_rpow_eq_tsum hpos (fourierSlice N ((j : ℝ) / (M : ℝ)) ψ)
    simpa only [h2, Real.rpow_two] using h
  simp_rw [← hM_cast, hslice]
  rw [← Summable.tsum_finsetSum fun j _ => by
    simpa only [h2, Real.rpow_two] using
      (lp.memℓp (fourierSlice N ((j : ℝ) / (M : ℝ)) ψ)).summable hpos]
  have hpt : ∀ n : ℤ,
      (∑ j : Fin M, ‖fourierSlice N ((j : ℝ) / (M : ℝ)) ψ n‖ ^ 2) =
        (M : ℝ) * ∑ m ∈ S, ‖ψ (n, m)‖ ^ 2 := fun n => by
    have h := discrete_parseval N (fun m => ψ (n, m))
    simpa only [fourierSlice_apply, ← hM_cast, mul_div_assoc] using h
  simp_rw [hpt, tsum_mul_left]
  congr 1
  have hψ_norm : ‖ψ‖ ^ 2 = ∑' p : ℤ × ℤ, ‖ψ p‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum hpos ψ
    simpa only [h2, Real.rpow_two] using h
  have hψ_sum : Summable fun p : ℤ × ℤ => ‖ψ p‖ ^ 2 := by
    simpa only [h2, Real.rpow_two] using (lp.memℓp ψ).summable hpos
  rw [hψ_norm, hψ_sum.tsum_prod' (fun n => by
    have hinj : Function.Injective (fun m : ℤ => (n, m)) := fun _ _ h => (Prod.mk.inj h).2
    exact hψ_sum.comp_injective hinj)]
  refine tsum_congr fun n => (tsum_eq_sum fun m hm => ?_).symm
  have hgt : (N : ℤ) < |m| := by
    simp only [S, Finset.mem_Icc, not_and_or, not_le] at hm
    rcases hm with h1 | h2
    · rw [abs_of_neg (by omega)]; omega
    · rw [abs_of_pos (by omega)]; omega
  simp [hsupp n m hgt]

/-- Self-adjoint approximate-eigenvector converse on `EllTwo2D`. -/
private theorem exists_approx_eigen_2D {M : EllTwo2D →L[ℂ] EllTwo2D} (hM : IsSelfAdjoint M)
    {z : ℂ} (hz : z ∈ spectrum ℂ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : EllTwo2D, ψ ≠ 0 ∧ ‖(M - z • 1) ψ‖ ≤ ε * ‖ψ‖ := by
  have hzim : z.im = 0 := hM.im_eq_zero_of_mem_spectrum hz
  set E₀ : ℝ := z.re
  have hz_eq : z = (E₀ : ℂ) := Complex.ext rfl (by simpa using hzim)
  have hE₀ : E₀ ∈ spectrum ℝ M := by
    rw [← spectrum.algebraMap_mem_iff ℂ]
    simpa [← hz_eq] using hz
  let g₁ : ℝ → ℝ := fun t => max 0 (1 - 2 * |t - E₀| / ε)
  let g₂ : ℝ → ℝ := fun t => min 1 (max 0 (2 - 2 * |t - E₀| / ε))
  have hg₁_cont : Continuous g₁ := by dsimp only [g₁]; fun_prop
  have hg₂_cont : Continuous g₂ := by dsimp only [g₂]; fun_prop
  have hg₁_E₀ : g₁ E₀ = 1 := by simp [g₁]
  have hprod : ∀ t : ℝ, g₂ t * g₁ t = g₁ t := by
    intro t
    by_cases h : |t - E₀| ≤ ε / 2
    · have hle : 2 * |t - E₀| / ε ≤ 1 := by
        rw [div_le_iff₀ hε]; linarith
      have hg₂1 : g₂ t = 1 := by
        dsimp only [g₂]
        rw [max_eq_right (by linarith), min_eq_left (by linarith)]
      rw [hg₂1, one_mul]
    · push Not at h
      have hge : 1 ≤ 2 * |t - E₀| / ε := by
        rw [le_div_iff₀ hε]; linarith
      have hg₁0 : g₁ t = 0 := by
        dsimp only [g₁]
        exact max_eq_left (by linarith)
      rw [hg₁0, mul_zero]
  have hbd : ∀ t : ℝ, |(t - E₀) * g₂ t| ≤ ε := by
    intro t
    have hg₂_nn : 0 ≤ g₂ t := by dsimp only [g₂]; exact le_min (by norm_num) (le_max_left _ _)
    have hg₂_le1 : g₂ t ≤ 1 := min_le_left _ _
    by_cases h : |t - E₀| ≤ ε
    · rw [abs_mul, abs_of_nonneg hg₂_nn]
      calc |t - E₀| * g₂ t ≤ ε * 1 := mul_le_mul h hg₂_le1 hg₂_nn hε.le
        _ = ε := mul_one _
    · push Not at h
      have hge : 2 ≤ 2 * |t - E₀| / ε := by
        rw [le_div_iff₀ hε]; linarith
      have hg₂0 : g₂ t = 0 := by
        dsimp only [g₂]
        rw [max_eq_left (by linarith), min_eq_right (by norm_num)]
      simp [hg₂0, hε.le]
  set P₁ : EllTwo2D →L[ℂ] EllTwo2D := cfc g₁ M
  set P₂ : EllTwo2D →L[ℂ] EllTwo2D := cfc g₂ M
  have hP₁_ne : P₁ ≠ 0 := by
    intro h0
    have h1mem : (1 : ℝ) ∈ spectrum ℝ P₁ := by
      have hmap := cfc_map_spectrum (R := ℝ) (f := g₁) (a := M) hM hg₁_cont.continuousOn
      rw [← hg₁_E₀]
      have : g₁ E₀ ∈ g₁ '' spectrum ℝ M := ⟨E₀, hE₀, rfl⟩
      rwa [← hmap] at this
    rw [h0] at h1mem
    have h0spec : spectrum ℝ (0 : EllTwo2D →L[ℂ] EllTwo2D) = {0} := by
      ext r
      simp only [spectrum.mem_iff, sub_zero, Set.mem_singleton_iff]
      constructor
      · intro hr
        by_contra hr0
        exact hr (IsUnit.map (algebraMap ℝ (EllTwo2D →L[ℂ] EllTwo2D)) (isUnit_iff_ne_zero.mpr hr0))
      · rintro rfl
        rw [map_zero]
        intro hu
        obtain ⟨U, hU⟩ := hu
        have h10 : (1 : EllTwo2D →L[ℂ] EllTwo2D) = 0 := by
          have := U.mul_inv
          rw [hU, zero_mul] at this
          exact this.symm
        have := congrArg
          (fun T : EllTwo2D →L[ℂ] EllTwo2D => T (lp.single 2 ((0 : ℤ), (0 : ℤ)) (1 : ℂ)) (0, 0)) h10
        simp at this
    rw [h0spec, Set.mem_singleton_iff] at h1mem
    norm_num at h1mem
  obtain ⟨w, hw⟩ : ∃ w : EllTwo2D, P₁ w ≠ 0 := by
    by_contra h
    push Not at h
    exact hP₁_ne (ContinuousLinearMap.ext h)
  refine ⟨P₁ w, hw, ?_⟩
  have hP₂P₁ : P₂ * P₁ = P₁ := by
    change cfc g₂ M * cfc g₁ M = cfc g₁ M
    rw [← cfc_mul g₂ g₁ M hg₂_cont.continuousOn hg₁_cont.continuousOn]
    exact cfc_congr fun t _ => hprod t
  have hdiff : M - z • 1 = cfc (fun t : ℝ => t - E₀) M := by
    have hzalg : z • (1 : EllTwo2D →L[ℂ] EllTwo2D) = algebraMap ℝ (EllTwo2D →L[ℂ] EllTwo2D) E₀ := by
      rw [hz_eq, Algebra.algebraMap_eq_smul_one]
      exact Complex.coe_smul E₀ (1 : EllTwo2D →L[ℂ] EllTwo2D)
    rw [hzalg, cfc_sub (fun t => t) (fun _ => E₀) M, cfc_id' ℝ M, cfc_const E₀ M]
  have hact : (M - z • 1) (P₁ w) = cfc (fun t : ℝ => (t - E₀) * g₂ t) M (P₁ w) := by
    have hP₂u : P₂ (P₁ w) = P₁ w := by
      have := congrArg (fun T : EllTwo2D →L[ℂ] EllTwo2D => T w) hP₂P₁
      simpa using this
    have hlin : Continuous (fun t : ℝ => t - E₀) := continuous_id.sub continuous_const
    conv_lhs => rw [← hP₂u, hdiff]
    change (cfc (fun t : ℝ => t - E₀) M * cfc g₂ M) (P₁ w) = _
    rw [← cfc_mul (fun t : ℝ => t - E₀) g₂ M hlin.continuousOn hg₂_cont.continuousOn]
  rw [hact]
  have hnorm : ‖cfc (fun t : ℝ => (t - E₀) * g₂ t) M‖ ≤ ε :=
    norm_cfc_le (𝕜 := ℝ) (f := fun t => (t - E₀) * g₂ t) (a := M) hε.le fun t _ => by
      simpa [Real.norm_eq_abs] using hbd t
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

/-- Self-adjoint spectral distance from an approximate eigenvector on `EllTwo2D`. -/
private theorem mem_spectrum_2D_of_approx_eigen_seq {M : EllTwo2D →L[ℂ] EllTwo2D}
    (_hM : IsSelfAdjoint M) {z : ℂ}
    (hseq : ∀ ε > 0, ∃ ψ : EllTwo2D, ψ ≠ 0 ∧ ‖(M - z • 1) ψ‖ ≤ ε * ‖ψ‖) :
    z ∈ spectrum ℂ M := by
  by_contra hz
  have hz_res : z ∈ resolventSet ℂ M := spectrum.notMem_iff.mp hz
  set R : EllTwo2D →L[ℂ] EllTwo2D := resolvent M z
  have hR_mul : R * (algebraMap ℂ (EllTwo2D →L[ℂ] EllTwo2D) z - M) = 1 := by
    dsimp only [R]
    rw [spectrum.resolvent_eq hz_res]
    exact hz_res.unit.inv_mul
  have hpos : 0 < ‖R‖ + 1 := by positivity
  obtain ⟨ψ, hψ0, happrox⟩ := hseq (1 / (2 * (‖R‖ + 1))) (by positivity)
  have h1 : ‖ψ‖ = ‖R ((algebraMap ℂ (EllTwo2D →L[ℂ] EllTwo2D) z - M) ψ)‖ := by
    have h := congrArg (fun T : EllTwo2D →L[ℂ] EllTwo2D => ‖T ψ‖) hR_mul
    simpa using h.symm
  have h2 : (algebraMap ℂ (EllTwo2D →L[ℂ] EllTwo2D) z - M) ψ = -((M - z • 1) ψ) := by
    ext p; simp [Algebra.algebraMap_eq_smul_one]
  have h3 : ‖ψ‖ ≤ ‖R‖ * ‖(M - z • 1) ψ‖ := by
    rw [h1, h2, map_neg, norm_neg]
    exact R.le_opNorm _
  have h4 : ‖R‖ * ‖(M - z • 1) ψ‖ ≤ ‖R‖ * (1 / (2 * (‖R‖ + 1)) * ‖ψ‖) :=
    mul_le_mul_of_nonneg_left happrox (norm_nonneg _)
  have h5 : ‖R‖ * (1 / (2 * (‖R‖ + 1))) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith [norm_nonneg R]
  have hψ_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ0
  nlinarith

/-- Flat box plane wave `boxWave L θ u (n, m) = if 0 ≤ m < L then e2pi (-m θ) * u n else 0`. -/
private noncomputable def boxWave (L : ℕ) (θ : ℝ) (u : EllTwo) : EllTwo2D :=
  ⟨fun p => if 0 ≤ p.2 ∧ p.2 < (L : ℤ) then e2pi (-((p.2 : ℝ) * θ)) * u p.1 else 0, by
    apply memℓp_gen
    have hu := (lp.memℓp u).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
    rw [h2] at hu ⊢
    have hfin : Summable fun m : ℤ => if 0 ≤ m ∧ m < (L : ℤ) then (1 : ℝ) else 0 := by
      refine summable_of_ne_finset_zero (s := Finset.Ico 0 (L : ℤ)) fun m hm => ?_
      simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hm
      split_ifs with h
      · omega
      · rfl
    have hprod := hu.mul_of_nonneg hfin (fun _ => by positivity)
      (fun _ => by split_ifs <;> norm_num)
    refine hprod.congr fun p => ?_
    simp only [Real.rpow_two]
    split_ifs <;> simp [norm_e2pi]⟩

private theorem boxWave_apply (L : ℕ) (θ : ℝ) (u : EllTwo) (p : ℤ × ℤ) :
    boxWave L θ u p =
      if 0 ≤ p.2 ∧ p.2 < (L : ℤ) then e2pi (-((p.2 : ℝ) * θ)) * u p.1 else 0 := rfl

/-- Exact `ℓ²` norm squared of `boxWave L θ u`: `‖boxWave L θ u‖² = L * ‖u‖²`. -/
private theorem norm_sq_boxWave (L : ℕ) (θ : ℝ) (u : EllTwo) :
    ‖boxWave L θ u‖ ^ 2 = (L : ℝ) * ‖u‖ ^ 2 := by
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  have h1 := lp.norm_rpow_eq_tsum hpos (boxWave L θ u)
  have h2' := lp.norm_rpow_eq_tsum hpos u
  have hs := (lp.memℓp (boxWave L θ u)).summable hpos
  simp only [h2, Real.rpow_two] at h1 h2' hs
  rw [h1, h2', hs.tsum_prod' (fun n => by
    have hinj : Function.Injective (fun m : ℤ => (n, m)) := fun _ _ h => (Prod.mk.inj h).2
    exact hs.comp_injective hinj)]
  have hinner : ∀ n : ℤ, (∑' m : ℤ, ‖boxWave L θ u (n, m)‖ ^ 2) = (L : ℝ) * ‖u n‖ ^ 2 := fun n => by
    rw [tsum_eq_sum (s := Finset.Ico 0 (L : ℤ)) fun m hm => by
      simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hm
      simp only [boxWave_apply]
      split_ifs with h
      · omega
      · simp]
    have hterm : ∀ m ∈ Finset.Ico 0 (L : ℤ), ‖boxWave L θ u (n, m)‖ ^ 2 = ‖u n‖ ^ 2 :=
      fun m hm => by
        have hm' := Finset.mem_Ico.mp hm
        simp [boxWave_apply, hm'.1, hm'.2, norm_e2pi]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Int.card_Ico, sub_zero, Int.toNat_natCast,
      nsmul_eq_mul]
  simp_rw [hinner, tsum_mul_left]

/-- Truncations `truncM N ψ` converge in norm to `ψ` as `N → ∞`. -/
private theorem tendsto_truncM (ψ : EllTwo2D) :
    Tendsto (fun N : ℕ => truncM N ψ) atTop (𝓝 ψ) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  have hψ : Summable fun p : ℤ × ℤ => ‖ψ p‖ ^ 2 := by
    simpa only [h2, Real.rpow_two] using (lp.memℓp ψ).summable hpos
  have hev := Metric.tendsto_nhds.mp hψ.hasSum (ε ^ 2) (sq_pos_of_pos hε)
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp hev
  set N₀ : ℕ := (S.sup fun p : ℤ × ℤ => p.2.natAbs)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖truncM N ψ - ψ‖ ^ 2 < ε ^ 2 := by
    have hnorm := lp.norm_rpow_eq_tsum hpos (truncM N ψ - ψ)
    simp only [h2, Real.rpow_two] at hnorm
    rw [hnorm]
    have hpt : ∀ p : ℤ × ℤ, ‖(truncM N ψ - ψ) p‖ ^ 2 =
        if |p.2| ≤ (N : ℤ) then 0 else ‖ψ p‖ ^ 2 := fun p => by
      change ‖(if |p.2| ≤ (N : ℤ) then ψ p else 0) - ψ p‖ ^ 2 = _
      split_ifs <;> simp
    simp_rw [hpt]
    have hsub : ∀ p ∈ S, |p.2| ≤ (N : ℤ) := fun p hp => by
      have hle : p.2.natAbs ≤ N₀ := Finset.le_sup (f := fun q : ℤ × ℤ => q.2.natAbs) hp
      have hna : p.2.natAbs ≤ N := hle.trans hN
      have habs : |p.2| = (p.2.natAbs : ℤ) := Int.natCast_natAbs p.2 |>.symm
      omega
    have hsum_tail : ∑' p : ℤ × ℤ, (if |p.2| ≤ (N : ℤ) then (0 : ℝ) else ‖ψ p‖ ^ 2) ≤
        (∑' p : ℤ × ℤ, ‖ψ p‖ ^ 2) - ∑ p ∈ S, ‖ψ p‖ ^ 2 := by
      have hle : ∑' p : ℤ × ℤ, (if |p.2| ≤ (N : ℤ) then (0 : ℝ) else ‖ψ p‖ ^ 2) ≤
          ∑' p : ℤ × ℤ, (if p ∈ S then (0 : ℝ) else ‖ψ p‖ ^ 2) := by
        refine Summable.tsum_le_tsum (fun p => ?_)
          (hψ.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
            (fun _ => by split_ifs <;> simp))
          (hψ.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
            (fun _ => by split_ifs <;> simp))
        by_cases hp : p ∈ S
        · simp [hp, hsub p hp]
        · simp only [hp, ↓reduceIte]
          split_ifs
          · positivity
          · exact le_rfl
      have hcompl : (∑' p : ℤ × ℤ, (if p ∈ S then (0 : ℝ) else ‖ψ p‖ ^ 2)) =
          (∑' p : ℤ × ℤ, ‖ψ p‖ ^ 2) - ∑ p ∈ S, ‖ψ p‖ ^ 2 := by
        have h1 : (∑' p : ℤ × ℤ, (if p ∈ S then ‖ψ p‖ ^ 2 else (0 : ℝ))) +
            (∑' p : ℤ × ℤ, (if p ∈ S then (0 : ℝ) else ‖ψ p‖ ^ 2)) =
            ∑' p : ℤ × ℤ, ‖ψ p‖ ^ 2 := by
          rw [← Summable.tsum_add
            (hψ.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
              (fun _ => by split_ifs <;> simp))
            (hψ.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
              (fun _ => by split_ifs <;> simp))]
          exact tsum_congr fun p => by split_ifs <;> simp
        have h2' : (∑' p : ℤ × ℤ, (if p ∈ S then ‖ψ p‖ ^ 2 else (0 : ℝ))) =
            ∑ p ∈ S, ‖ψ p‖ ^ 2 := by
          rw [tsum_eq_sum (s := S) (fun p hp => by simp [hp])]
          exact Finset.sum_congr rfl fun p hp => by simp [hp]
        linarith
      linarith
    have hdistS := hS S le_rfl
    rw [Real.dist_eq, abs_lt] at hdistS
    linarith
  nlinarith [norm_nonneg (truncM N ψ - ψ), sq_nonneg (‖truncM N ψ - ψ‖ - ε)]

/-- **Generic discrete-Fourier-slice spectral union theorem:**
If `M` on `ℓ²(ℤ × ℤ, ℂ)` is self-adjoint and `H : ℝ → (ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ))` is a continuous,
uniformly bounded (`≤ C_op`), `1`-periodic family of self-adjoint operators such that:
1. `M` has `m`-range at most `1`,
2. `fourierSlice (N + 1) θ (M ψ) = H θ (fourierSlice (N + 1) θ ψ)` whenever `ψ` is supported on
   `|m| ≤ N`, and
3. `‖(M - z • 1) (boxWave L θ u)‖ ^ 2 ≤ L * ‖(H θ - z • 1) u‖ ^ 2 + C_bd * ‖u‖ ^ 2` for `L ≥ 2`,
then `spectrum ℂ M = ⋃ θ : ℝ, spectrum ℂ (H θ)`. -/
private theorem spectrum_eq_iUnion_fiber
    {M : EllTwo2D →L[ℂ] EllTwo2D} (hM : IsSelfAdjoint M)
    {H : ℝ → (EllTwo →L[ℂ] EllTwo)}
    (hH_sa : ∀ θ, IsSelfAdjoint (H θ))
    (hH_cont : Continuous H)
    {C_op : ℝ} (hH_norm : ∀ θ, ‖H θ‖ ≤ C_op)
    (hM_range : ∀ (N : ℕ) (ψ : EllTwo2D), (∀ n m : ℤ, (N : ℤ) < |m| → ψ (n, m) = 0) →
      ∀ n m : ℤ, ((N + 1 : ℕ) : ℤ) < |m| → M ψ (n, m) = 0)
    (hM_slice : ∀ (N : ℕ) (θ : ℝ) (ψ : EllTwo2D),
      (∀ n m : ℤ, (N : ℤ) < |m| → ψ (n, m) = 0) →
      fourierSlice (N + 1) θ (M ψ) = H θ (fourierSlice (N + 1) θ ψ))
    {C_bd : ℝ} (_hC_bd : 0 ≤ C_bd)
    (hM_wave : ∀ (L : ℕ) (_hL : 2 ≤ L) (θ : ℝ) (z : ℂ) (u : EllTwo),
      ‖(M - z • 1) (boxWave L θ u)‖ ^ 2 ≤
        (L : ℝ) * ‖(H θ - z • 1) u‖ ^ 2 + C_bd * (1 + ‖z‖ ^ 2) * ‖u‖ ^ 2) :
    spectrum ℂ M = ⋃ θ : ℝ, spectrum ℂ (H θ) := by
  ext z
  simp only [Set.mem_iUnion]
  constructor
  · -- `z ∈ σ(M) → ∃ θ, z ∈ σ(H θ)` via finite truncation + discrete Parseval + compactness
    intro hz
    have hseq : ∀ k : ℕ, ∃ (θk : ℝ) (wk : ℂ),
        θk ∈ Set.Icc (0 : ℝ) 1 ∧ wk ∈ spectrum ℂ (H θk) ∧
          dist wk z ≤ 2 / ((k : ℝ) + 1) := by
      intro k
      set η : ℝ := 1 / ((k : ℝ) + 1)
      have hη : 0 < η := by positivity
      obtain ⟨ψ, hψ0, hψ_app⟩ := exists_approx_eigen_2D hM hz (show 0 < η / 2 by positivity)
      have hψ_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ0
      have htend := tendsto_truncM ψ
      have htend_norm : Tendsto (fun N => ‖truncM N ψ‖) atTop (𝓝 ‖ψ‖) :=
        continuous_norm.continuousAt.tendsto.comp htend
      have htend_res : Tendsto (fun N => ‖(M - z • 1) (truncM N ψ)‖) atTop
          (𝓝 ‖(M - z • 1) ψ‖) :=
        (continuous_norm.comp (M - z • 1).continuous).continuousAt.tendsto.comp htend
      have htend_diff : Tendsto (fun N => η * ‖truncM N ψ‖ - ‖(M - z • 1) (truncM N ψ)‖) atTop
          (𝓝 (η * ‖ψ‖ - ‖(M - z • 1) ψ‖)) :=
        (htend_norm.const_mul η).sub htend_res
      have hlim_pos : 0 < η * ‖ψ‖ - ‖(M - z • 1) ψ‖ := by nlinarith
      have hev1 : ∀ᶠ N in atTop, 0 < ‖truncM N ψ‖ :=
        htend_norm.eventually (Ioi_mem_nhds hψ_pos)
      have hev2 : ∀ᶠ N in atTop, 0 < η * ‖truncM N ψ‖ - ‖(M - z • 1) (truncM N ψ)‖ :=
        htend_diff.eventually (Ioi_mem_nhds hlim_pos)
      obtain ⟨N, hN_pos, hN_app⟩ := (hev1.and hev2).exists
      set ψN := truncM N ψ
      have hsupp : ∀ n m : ℤ, (N : ℤ) < |m| → ψN (n, m) = 0 := fun n m hgt => by
        simp only [ψN, truncM_apply]
        split_ifs with h
        · omega
        · rfl
      have hsupp1 : ∀ n m : ℤ, ((N + 1 : ℕ) : ℤ) < |m| → ψN (n, m) = 0 := fun n m hgt =>
        hsupp n m (by omega)
      have hsuppM : ∀ n m : ℤ, ((N + 1 : ℕ) : ℤ) < |m| → (M - z • 1) ψN (n, m) = 0 := by
        intro n m hgt
        change M ψN (n, m) - z * ψN (n, m) = 0
        rw [hM_range N ψN hsupp n m hgt, hsupp1 n m hgt, mul_zero, sub_zero]
      set K : ℕ := 2 * (N + 1) + 3
      have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
      have hK_cast : (K : ℝ) = 2 * ((N + 1 : ℕ) : ℝ) + 3 := by dsimp [K]; push_cast; ring
      have hP1 := sum_norm_sq_fourierSlice (N + 1) ψN hsupp1
      have hP2 := sum_norm_sq_fourierSlice (N + 1) ((M - z • 1) ψN) hsuppM
      simp_rw [← hK_cast] at hP1 hP2
      have hslice_sub : ∀ θ : ℝ,
          fourierSlice (N + 1) θ ((M - z • 1) ψN) =
            (H θ - z • 1) (fourierSlice (N + 1) θ ψN) := fun θ => by
        ext n
        have h1 := congrArg (fun u : EllTwo => u n) (hM_slice N θ ψN hsupp)
        change ∑ m ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
            (M ψN (n, m) - z * ψN (n, m)) * e2pi ((m : ℝ) * θ) =
          H θ (fourierSlice (N + 1) θ ψN) n - z * fourierSlice (N + 1) θ ψN n
        rw [← h1]
        simp only [fourierSlice_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
      have hsum_gt : 0 < ∑ j : Fin K,
          ((2 * η) ^ 2 * ‖fourierSlice (N + 1) ((j : ℝ) / (K : ℝ)) ψN‖ ^ 2 -
            ‖(H ((j : ℝ) / (K : ℝ)) - z • 1)
              (fourierSlice (N + 1) ((j : ℝ) / (K : ℝ)) ψN)‖ ^ 2) := by
        simp_rw [← hslice_sub]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hP1, hP2]
        have hsq_app : ‖(M - z • 1) ψN‖ ^ 2 ≤ η ^ 2 * ‖ψN‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖(M - z • 1) ψN‖ ≤ η * ‖ψN‖) 2
          simpa [mul_pow] using this
        have hψN_sq : 0 < ‖ψN‖ ^ 2 := sq_pos_of_pos hN_pos
        have hK_pos' : (0 : ℝ) < ((2 * (N + 1) + 3 : ℕ) : ℝ) := by positivity
        have hη_sq : 0 < η ^ 2 := sq_pos_of_pos (by positivity : 0 < η)
        nlinarith
      obtain ⟨j₀, -, hj₀⟩ : ∃ j₀ ∈ (Finset.univ : Finset (Fin K)),
          0 < (2 * η) ^ 2 * ‖fourierSlice (N + 1) ((j₀ : ℝ) / (K : ℝ)) ψN‖ ^ 2 -
            ‖(H ((j₀ : ℝ) / (K : ℝ)) - z • 1)
              (fourierSlice (N + 1) ((j₀ : ℝ) / (K : ℝ)) ψN)‖ ^ 2 := by
        by_contra hall
        push Not at hall
        have hle0 : ∑ j : Fin K,
            ((2 * η) ^ 2 * ‖fourierSlice (N + 1) ((j : ℝ) / (K : ℝ)) ψN‖ ^ 2 -
              ‖(H ((j : ℝ) / (K : ℝ)) - z • 1)
                (fourierSlice (N + 1) ((j : ℝ) / (K : ℝ)) ψN)‖ ^ 2) ≤ 0 :=
          Finset.sum_nonpos fun j hj => hall j hj
        linarith
      set θk : ℝ := (j₀ : ℝ) / (K : ℝ)
      set vk : EllTwo := fourierSlice (N + 1) θk ψN
      have hvk0 : vk ≠ 0 := by
        intro h0
        rw [h0] at hj₀
        simp at hj₀
      have hvk_app : ‖(H θk - z • 1) vk‖ ≤ (2 * η) * ‖vk‖ := by
        have hsq : ‖(H θk - z • 1) vk‖ ^ 2 ≤ ((2 * η) * ‖vk‖) ^ 2 := by
          rw [mul_pow]; linarith
        exact le_of_sq_le_sq hsq (by positivity)
      obtain ⟨wk, hwk, hdist⟩ :=
        exists_mem_spectrum_dist_le_of_approx_eigen (hH_sa θk) hvk0 hvk_app
      refine ⟨θk, wk, ⟨by positivity, (div_le_one hK_pos).mpr (by exact_mod_cast j₀.isLt.le)⟩,
        hwk, ?_⟩
      rw [dist_comm]
      have h2η : 2 * η = 2 / ((k : ℝ) + 1) := by dsimp only [η]; ring
      rwa [h2η] at hdist
    choose θs ws hθs_mem hws_mem hws_dist using hseq
    have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) (max 0 C_op)) :=
      isCompact_Icc.prod (isCompact_closedBall 0 _)
    have hmem_pair : ∀ k : ℕ, (θs k, ws k) ∈
        Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) (max 0 C_op) := fun k => ⟨hθs_mem k, by
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact (spectrum.norm_le_norm_of_mem (hws_mem k)).trans
        ((hH_norm (θs k)).trans (le_max_right _ _))⟩
    obtain ⟨⟨θ_lim, w_lim⟩, -, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq hmem_pair
    have hθ_tend : Tendsto (θs ∘ φ) atTop (𝓝 θ_lim) := (continuous_fst.tendsto _).comp hφ_tend
    have hw_tend : Tendsto (ws ∘ φ) atTop (𝓝 w_lim) := (continuous_snd.tendsto _).comp hφ_tend
    have hw_eq_z : w_lim = z := by
      have h0 : Tendsto (fun k => dist (ws (φ k)) z) atTop (𝓝 (dist w_lim z)) :=
        (continuous_id.dist continuous_const).continuousAt.tendsto.comp hw_tend
      have hle0 : dist w_lim z ≤ 0 := by
        have hdom : Tendsto (fun k : ℕ => 2 / ((φ k : ℝ) + 1)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ => (2 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
            simpa using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          exact h1.comp hφ_mono.tendsto_atTop
        exact le_of_tendsto_of_tendsto h0 hdom (Eventually.of_forall fun k => hws_dist (φ k))
      exact dist_le_zero.mp hle0
    refine ⟨θ_lim, ?_⟩
    rw [← hw_eq_z]
    by_contra hnot
    have hunit : IsUnit (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) w_lim - H θ_lim) := by
      rwa [spectrum.mem_iff, not_not] at hnot
    have htend_op : Tendsto (fun k : ℕ =>
        algebraMap ℂ (EllTwo →L[ℂ] EllTwo) (ws (φ k)) - H (θs (φ k))) atTop
        (𝓝 (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) w_lim - H θ_lim)) := by
      have h1 : Tendsto (fun k => algebraMap ℂ (EllTwo →L[ℂ] EllTwo) (ws (φ k))) atTop
          (𝓝 (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) w_lim)) := by
        have hcont : Continuous (algebraMap ℂ (EllTwo →L[ℂ] EllTwo)) := by
          have : (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) : ℂ → (EllTwo →L[ℂ] EllTwo)) =
              fun c => c • (1 : EllTwo →L[ℂ] EllTwo) := funext fun c =>
            Algebra.algebraMap_eq_smul_one c
          rw [this]
          exact continuous_id.smul continuous_const
        exact hcont.continuousAt.tendsto.comp hw_tend
      exact h1.sub (hH_cont.continuousAt.tendsto.comp hθ_tend)
    have hev := htend_op.eventually (Units.isOpen.mem_nhds hunit)
    obtain ⟨k, hk⟩ := hev.exists
    exact (spectrum.mem_iff.mp (hws_mem (φ k))) hk
  · -- `∃ θ, z ∈ σ(H θ) → z ∈ σ(M)` via `boxWave L θ u`
    rintro ⟨θ, hz⟩
    refine mem_spectrum_2D_of_approx_eigen_seq hM fun ε hε => ?_
    obtain ⟨u, hu0, hu_app⟩ := exists_approx_eigen_of_mem_spectrum (hH_sa θ) hz
      (show 0 < ε / 2 by positivity)
    set L : ℕ := max 2 (Nat.ceil (4 * C_bd * (1 + ‖z‖ ^ 2) / ε ^ 2) + 1)
    have hL2 : 2 ≤ L := le_max_left _ _
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hL_big : C_bd * (1 + ‖z‖ ^ 2) ≤ (ε ^ 2 / 4) * (L : ℝ) := by
      have h1 : 4 * C_bd * (1 + ‖z‖ ^ 2) / ε ^ 2 ≤ (L : ℝ) := by
        have hceil := Nat.le_ceil (4 * C_bd * (1 + ‖z‖ ^ 2) / ε ^ 2)
        have hle : Nat.ceil (4 * C_bd * (1 + ‖z‖ ^ 2) / ε ^ 2) ≤ L :=
          (Nat.le_succ _).trans (le_max_right _ _)
        exact hceil.trans (by exact_mod_cast hle)
      have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
      have h2 := (div_le_iff₀ hε2).mp h1
      linarith
    have hwave_ne : boxWave L θ u ≠ 0 := by
      intro h0
      have hsq := norm_sq_boxWave L θ u
      rw [h0, norm_zero, sq, mul_zero] at hsq
      have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
      nlinarith
    refine ⟨boxWave L θ u, hwave_ne, ?_⟩
    have hsq : ‖(M - z • 1) (boxWave L θ u)‖ ^ 2 ≤ (ε * ‖boxWave L θ u‖) ^ 2 := by
      rw [mul_pow, norm_sq_boxWave]
      have h1 := hM_wave L hL2 θ z u
      have hu_sq : ‖(H θ - z • 1) u‖ ^ 2 ≤ (ε / 2) ^ 2 * ‖u‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hu_app 2
        simpa [mul_pow] using this
      nlinarith [sq_nonneg ‖u‖]
    exact le_of_sq_le_sq hsq (by positivity)

/-- Helper: shifting a finite sum over `Icc (-N-1) (N+1)` by `±1` when `f` vanishes for `|m| > N`.
-/
private theorem sum_Icc_shift_of_supp {N : ℕ} {f : ℤ → ℂ} (hsupp : ∀ m : ℤ, (N : ℤ) < |m| → f m = 0)
    (d : ℤ) (hd : |d| ≤ 1) :
    ∑ m ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ), f (m + d) =
      ∑ m ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ), f m := by
  have h1 : ∑ m ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ), f (m + d) =
      ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f m := by
    rw [← Finset.sum_subset (s₁ := Finset.Icc (-(N : ℤ) - d) ((N : ℤ) - d))
      (s₂ := Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ))]
    · refine Finset.sum_bij (fun m _ => m + d) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
      · intro m₁ _ m₂ _ h; omega
      · intro k hk; refine ⟨k - d, ?_, by ring⟩; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro m _; rfl
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢
      have := abs_le.mp hd; omega
    · intro m _ hm
      simp only [Finset.mem_Icc, not_and_or, not_le] at hm
      exact hsupp (m + d) (by
        rcases hm with h | h <;>
          [rw [abs_of_neg (by omega)]; rw [abs_of_pos (by omega)]] <;> omega)
  have h2 : ∑ m ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ), f m =
      ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f m := by
    rw [← Finset.sum_subset (s₁ := Finset.Icc (-(N : ℤ)) (N : ℤ))
      (s₂ := Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ))]
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    · intro m _ hm
      simp only [Finset.mem_Icc, not_and_or, not_le] at hm
      exact hsupp m (by
        rcases hm with h | h <;>
          [rw [abs_of_neg (by omega)]; rw [abs_of_pos (by omega)]] <;> omega)
  exact h1.trans h2.symm

private theorem e2pi_add_e2pi_neg_eq_two_cos (x : ℝ) :
    e2pi x + e2pi (-x) = ((2 * Real.cos (2 * Real.pi * x) : ℝ) : ℂ) := by
  unfold e2pi
  have h := Complex.two_cos ((2 * Real.pi * x : ℝ) : ℂ)
  rw [← Complex.ofReal_cos] at h
  push_cast at h ⊢
  have harg : (2 * (Real.pi : ℂ) * -(x : ℂ)) * I = -(2 * (Real.pi : ℂ) * (x : ℂ)) * I := by
    ring
  rw [harg]
  linear_combination h.symm

/-- Helper: norm-squared bound for any `F : EllTwo2D` supported on `m ∈ [-1, L]` that agrees in norm
with `v : EllTwo` on the interior `1 ≤ m < L - 1` and satisfies a 3-neighbor bound on the four
boundary lines `m ∈ {-1, 0, L - 1, L}`. -/
private theorem ellTwo2D_box_norm_sq_le (L : ℕ) (hL : 2 ≤ L) (F : EllTwo2D) (v u : EllTwo)
    {B : ℝ} (hB : 0 ≤ B)
    (hsupp : ∀ n m : ℤ, m < -1 ∨ (L : ℤ) < m → F (n, m) = 0)
    (hint : ∀ n m : ℤ, 1 ≤ m → m < (L : ℤ) - 1 → ‖F (n, m)‖ = ‖v n‖)
    (hbdr : ∀ n m : ℤ, ‖F (n, m)‖ ^ 2 ≤ B * (‖u (n + 1)‖ ^ 2 + ‖u (n - 1)‖ ^ 2 + ‖u n‖ ^ 2)) :
    ‖F‖ ^ 2 ≤ (L : ℝ) * ‖v‖ ^ 2 + 12 * B * ‖u‖ ^ 2 := by
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  have hF_norm : ‖F‖ ^ 2 = ∑' p : ℤ × ℤ, ‖F p‖ ^ 2 := by
    simpa only [h2, Real.rpow_two] using lp.norm_rpow_eq_tsum hpos F
  have hF_sum : Summable fun p : ℤ × ℤ => ‖F p‖ ^ 2 := by
    simpa only [h2, Real.rpow_two] using (lp.memℓp F).summable hpos
  have hv_norm : ‖v‖ ^ 2 = ∑' n : ℤ, ‖v n‖ ^ 2 := by
    simpa only [h2, Real.rpow_two] using lp.norm_rpow_eq_tsum hpos v
  have hv_sum : Summable fun n : ℤ => ‖v n‖ ^ 2 := by
    simpa only [h2, Real.rpow_two] using (lp.memℓp v).summable hpos
  have hu_norm : ‖u‖ ^ 2 = ∑' n : ℤ, ‖u n‖ ^ 2 := by
    simpa only [h2, Real.rpow_two] using lp.norm_rpow_eq_tsum hpos u
  have hu_sum : Summable fun n : ℤ => ‖u n‖ ^ 2 := by
    simpa only [h2, Real.rpow_two] using (lp.memℓp u).summable hpos
  have hu_p1 : Summable (fun n : ℤ => ‖u (n + 1)‖ ^ 2) ∧ ∑' n : ℤ, ‖u (n + 1)‖ ^ 2 = ‖u‖ ^ 2 := by
    let e : ℤ ≃ ℤ := Equiv.addRight 1
    exact ⟨(e.summable_iff (f := fun n => ‖u n‖ ^ 2)).mpr hu_sum,
      (e.tsum_eq (fun n => ‖u n‖ ^ 2)).trans hu_norm.symm⟩
  have hu_m1 : Summable (fun n : ℤ => ‖u (n - 1)‖ ^ 2) ∧ ∑' n : ℤ, ‖u (n - 1)‖ ^ 2 = ‖u‖ ^ 2 := by
    let e : ℤ ≃ ℤ := Equiv.subRight 1
    exact ⟨(e.summable_iff (f := fun n => ‖u n‖ ^ 2)).mpr hu_sum,
      (e.tsum_eq (fun n => ‖u n‖ ^ 2)).trans hu_norm.symm⟩
  have hrow_le : ∀ n : ℤ,
      (∑' m : ℤ, ‖F (n, m)‖ ^ 2) ≤
        (L : ℝ) * ‖v n‖ ^ 2 + 4 * B * (‖u (n + 1)‖ ^ 2 + ‖u (n - 1)‖ ^ 2 + ‖u n‖ ^ 2) := by
    intro n
    rw [tsum_eq_sum (s := Finset.Icc (-1 : ℤ) (L : ℤ)) fun m hm => by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hm
      simp [hsupp n m hm]]
    set Sint : Finset ℤ := Finset.Ico 1 ((L : ℤ) - 1)
    set Sbdr : Finset ℤ := {-1, 0, (L : ℤ) - 1, (L : ℤ)}
    have hcov : Finset.Icc (-1 : ℤ) (L : ℤ) ⊆ Sint ∪ Sbdr := by
      intro m hm
      simp only [Finset.mem_Icc] at hm
      simp only [Finset.mem_union, Sint, Finset.mem_Ico, Sbdr, Finset.mem_insert,
        Finset.mem_singleton]
      omega
    have hle1 : ∑ m ∈ Finset.Icc (-1 : ℤ) (L : ℤ), ‖F (n, m)‖ ^ 2 ≤
        (∑ m ∈ Sint, ‖F (n, m)‖ ^ 2) + ∑ m ∈ Sbdr, ‖F (n, m)‖ ^ 2 := by
      have hunion : ∑ m ∈ Sint ∪ Sbdr, ‖F (n, m)‖ ^ 2 ≤
          (∑ m ∈ Sint, ‖F (n, m)‖ ^ 2) + ∑ m ∈ Sbdr, ‖F (n, m)‖ ^ 2 := by
        have h := Finset.sum_union_inter (s₁ := Sint) (s₂ := Sbdr) (f := fun m => ‖F (n, m)‖ ^ 2)
        have hnn : 0 ≤ ∑ m ∈ Sint ∩ Sbdr, ‖F (n, m)‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
      exact (Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => sq_nonneg _).trans hunion
    have hint_sum : ∑ m ∈ Sint, ‖F (n, m)‖ ^ 2 ≤ (L : ℝ) * ‖v n‖ ^ 2 := by
      have hcongr : ∑ m ∈ Sint, ‖F (n, m)‖ ^ 2 = (Sint.card : ℝ) * ‖v n‖ ^ 2 := by
        rw [Finset.sum_congr rfl fun m hm => by
          have hm' := Finset.mem_Ico.mp hm
          rw [hint n m hm'.1 hm'.2]]
        simp [nsmul_eq_mul]
      rw [hcongr]
      have hcard : (Sint.card : ℝ) ≤ (L : ℝ) := by
        simp only [Sint, Int.card_Ico]
        have : ((L : ℤ) - 1 - 1).toNat ≤ L := by omega
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    have hbdr_sum : ∑ m ∈ Sbdr, ‖F (n, m)‖ ^ 2 ≤
        4 * B * (‖u (n + 1)‖ ^ 2 + ‖u (n - 1)‖ ^ 2 + ‖u n‖ ^ 2) := by
      have h1 : ∑ m ∈ Sbdr, ‖F (n, m)‖ ^ 2 ≤
          ∑ _m ∈ Sbdr, B * (‖u (n + 1)‖ ^ 2 + ‖u (n - 1)‖ ^ 2 + ‖u n‖ ^ 2) :=
        Finset.sum_le_sum fun m _ => hbdr n m
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hcard : (Sbdr.card : ℝ) ≤ 4 := by
        have h4 : Sbdr.card ≤ 4 := by
          dsimp only [Sbdr]
          calc ({-1, 0, (L : ℤ) - 1, (L : ℤ)} : Finset ℤ).card
              ≤ ({0, (L : ℤ) - 1, (L : ℤ)} : Finset ℤ).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({(L : ℤ) - 1, (L : ℤ)} : Finset ℤ).card + 1 + 1 := by
                gcongr; exact Finset.card_insert_le _ _
            _ ≤ ({(L : ℤ)} : Finset ℤ).card + 1 + 1 + 1 := by
                gcongr; exact Finset.card_insert_le _ _
            _ = 4 := by simp
        exact_mod_cast h4
      have hnn : 0 ≤ B * (‖u (n + 1)‖ ^ 2 + ‖u (n - 1)‖ ^ 2 + ‖u n‖ ^ 2) := by positivity
      nlinarith
    linarith
  have hcol_sum : Summable fun n : ℤ => ∑' m : ℤ, ‖F (n, m)‖ ^ 2 :=
    (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp hF_sum |>.2
  have hrhs_sum : Summable fun n : ℤ =>
      (L : ℝ) * ‖v n‖ ^ 2 + 4 * B * (‖u (n + 1)‖ ^ 2 + ‖u (n - 1)‖ ^ 2 + ‖u n‖ ^ 2) :=
    (hv_sum.mul_left _).add (((hu_p1.1.add hu_m1.1).add hu_sum).mul_left _)
  rw [hF_norm, hF_sum.tsum_prod' (fun n => by
    have hinj : Function.Injective (fun m : ℤ => (n, m)) := fun _ _ h => (Prod.mk.inj h).2
    exact hF_sum.comp_injective hinj)]
  refine (Summable.tsum_le_tsum hrow_le hcol_sum hrhs_sum).trans_eq ?_
  rw [Summable.tsum_add (hv_sum.mul_left _) (((hu_p1.1.add hu_m1.1).add hu_sum).mul_left _),
    tsum_mul_left, tsum_mul_left, (hu_p1.1.add hu_m1.1).tsum_add hu_sum,
    hu_p1.1.tsum_add hu_m1.1, ← hv_norm, hu_p1.2, hu_m1.2, ← hu_norm]
  ring

/-- **Spectral union of the critical almost Mathieu operator equals the 2D magnetic spectrum.** -/
public theorem spectrum_magneticAMOCLM_eq_iUnion (α : ℝ) :
    spectrum ℂ (magneticAMOCLM α) = ⋃ θ : ℝ, spectrum ℂ (almostMathieuCLM α 1 θ) := by
  refine spectrum_eq_iUnion_fiber (isSelfAdjoint_magneticAMOCLM α)
    (fun θ => isSelfAdjoint_almostMathieuCLM α 1 θ)
    (continuous_almostMathieuCLM_phase α 1)
    (C_op := 4)
    (fun θ => by
      have h := norm_almostMathieuCLM_le α 1 θ
      norm_num at h
      exact h)
    (fun N ψ hsupp n m hgt => by
      simp only [magneticAMOCLM, add_apply, lp.coeFn_add, Pi.add_apply,
        permCLM_apply, shift2D, Equiv.coe_fn_mk, add_zero]
      have habs : ∀ d : ℤ, |d| ≤ 1 → (N : ℤ) < |m + d| := fun d hd => by
        have := abs_le.mp hd
        rcases abs_cases m with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          rcases abs_cases (m + d) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega
      rw [hsupp (n + 1) m (by omega), hsupp (n + -1) m (by omega),
        hsupp n (m + -1) (habs (-1) (by norm_num)), hsupp n (m + 1) (habs 1 (by norm_num))]
      simp)
    (fun N θ ψ hsupp => by
      ext n
      simp only [fourierSlice_apply, almostMathieuCLM_apply,
        magneticAMOCLM, add_apply, lp.coeFn_add, Pi.add_apply,
        permCLM_apply, shift2D, Equiv.coe_fn_mk, add_zero]
      have he0 : e2pi 0 = 1 := by simp [e2pi]
      simp only [he0, one_mul, add_mul, Finset.sum_add_distrib]
      have hshift_m1 :
          ∑ m ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
            e2pi ((n : ℝ) * α) * ψ (n, m + -1) * e2pi ((m : ℝ) * θ) =
          e2pi (θ + (n : ℝ) * α) *
            ∑ m ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
              ψ (n, m) * e2pi ((m : ℝ) * θ) := by
        rw [Finset.mul_sum]
        have hrew : ∀ m : ℤ,
            e2pi ((n : ℝ) * α) * ψ (n, m + -1) * e2pi ((m : ℝ) * θ) =
              e2pi (θ + (n : ℝ) * α) *
                (ψ (n, m + -1) * e2pi (((m + -1 : ℤ) : ℝ) * θ)) := fun m => by
          rw [show e2pi ((n : ℝ) * α) * ψ (n, m + -1) * e2pi ((m : ℝ) * θ) =
            ψ (n, m + -1) * (e2pi ((n : ℝ) * α) * e2pi ((m : ℝ) * θ)) by ring,
            show e2pi (θ + (n : ℝ) * α) * (ψ (n, m + -1) * e2pi (((m + -1 : ℤ) : ℝ) * θ)) =
            ψ (n, m + -1) * (e2pi (θ + (n : ℝ) * α) * e2pi (((m + -1 : ℤ) : ℝ) * θ)) by ring,
            ← e2pi_add, ← e2pi_add]
          congr 2; push_cast; ring
        simp_rw [hrew, ← Finset.mul_sum]
        congr 1
        exact sum_Icc_shift_of_supp (f := fun m => ψ (n, m) * e2pi ((m : ℝ) * θ))
          (fun m hm => by simp [hsupp n m hm]) (-1) (by norm_num)
      have hshift_p1 :
          ∑ m ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
            e2pi (-((n : ℝ) * α)) * ψ (n, m + 1) * e2pi ((m : ℝ) * θ) =
          e2pi (-(θ + (n : ℝ) * α)) *
            ∑ m ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
              ψ (n, m) * e2pi ((m : ℝ) * θ) := by
        rw [Finset.mul_sum]
        have hrew : ∀ m : ℤ,
            e2pi (-((n : ℝ) * α)) * ψ (n, m + 1) * e2pi ((m : ℝ) * θ) =
              e2pi (-(θ + (n : ℝ) * α)) *
                (ψ (n, m + 1) * e2pi (((m + 1 : ℤ) : ℝ) * θ)) := fun m => by
          rw [show e2pi (-((n : ℝ) * α)) * ψ (n, m + 1) * e2pi ((m : ℝ) * θ) =
            ψ (n, m + 1) * (e2pi (-((n : ℝ) * α)) * e2pi ((m : ℝ) * θ)) by ring,
            show e2pi (-(θ + (n : ℝ) * α)) * (ψ (n, m + 1) * e2pi (((m + 1 : ℤ) : ℝ) * θ)) =
            ψ (n, m + 1) * (e2pi (-(θ + (n : ℝ) * α)) * e2pi (((m + 1 : ℤ) : ℝ) * θ)) by ring,
            ← e2pi_add, ← e2pi_add]
          congr 2; push_cast; ring
        simp_rw [hrew, ← Finset.mul_sum]
        congr 1
        exact sum_Icc_shift_of_supp (f := fun m => ψ (n, m) * e2pi ((m : ℝ) * θ))
          (fun m hm => by simp [hsupp n m hm]) 1 (by norm_num)
      rw [hshift_m1, hshift_p1, add_assoc, ← add_mul, e2pi_add_e2pi_neg_eq_two_cos]
      have hnm1 : n + -1 = n - 1 := by ring
      rw [hnm1, mul_one])
    (C_bd := 240) (by norm_num)
    (fun L hL θ z u => by
      have hle := ellTwo2D_box_norm_sq_le L hL ((magneticAMOCLM α - z • 1) (boxWave L θ u))
        ((almostMathieuCLM α 1 θ - z • 1) u) u (B := 20 * (1 + ‖z‖ ^ 2)) (by positivity)
        (fun n m hm => by
          change magneticAMOCLM α (boxWave L θ u) (n, m) - z * boxWave L θ u (n, m) = 0
          simp only [magneticAMOCLM, add_apply, lp.coeFn_add, Pi.add_apply,
            permCLM_apply, shift2D, Equiv.coe_fn_mk, boxWave_apply, add_zero]
          have h1 : ¬(0 ≤ m ∧ m < (L : ℤ)) := by omega
          have h2 : ¬(0 ≤ m + -1 ∧ m + -1 < (L : ℤ)) := by omega
          have h3 : ¬(0 ≤ m + 1 ∧ m + 1 < (L : ℤ)) := by omega
          simp only [h1, h2, h3, ↓reduceIte]
          ring)
        (fun n m hm1 hm2 => by
          have heq : (magneticAMOCLM α - z • 1) (boxWave L θ u) (n, m) =
              e2pi (-((m : ℝ) * θ)) * ((almostMathieuCLM α 1 θ - z • 1) u n) := by
            change magneticAMOCLM α (boxWave L θ u) (n, m) - z * boxWave L θ u (n, m) =
              e2pi (-((m : ℝ) * θ)) * (almostMathieuCLM α 1 θ u n - z * u n)
            simp only [magneticAMOCLM, almostMathieuCLM_apply,
              add_apply, lp.coeFn_add, Pi.add_apply, permCLM_apply,
              shift2D, Equiv.coe_fn_mk, boxWave_apply, add_zero]
            have h0 : 0 ≤ m ∧ m < (L : ℤ) := ⟨by omega, by omega⟩
            have hm_m1 : 0 ≤ m + -1 ∧ m + -1 < (L : ℤ) := ⟨by omega, by omega⟩
            have hm_p1 : 0 ≤ m + 1 ∧ m + 1 < (L : ℤ) := ⟨by omega, by omega⟩
            have he0 : e2pi 0 = 1 := by simp [e2pi]
            simp only [h0, hm_m1, hm_p1, and_self, ↓reduceIte, he0, one_mul, mul_one]
            have hp1 : e2pi ((n : ℝ) * α) * e2pi (-(((m + -1 : ℤ) : ℝ) * θ)) =
                e2pi (-((m : ℝ) * θ)) * e2pi (θ + (n : ℝ) * α) := by
              rw [← e2pi_add, ← e2pi_add]; congr 1; push_cast; ring
            have hp2 : e2pi (-((n : ℝ) * α)) * e2pi (-(((m + 1 : ℤ) : ℝ) * θ)) =
                e2pi (-((m : ℝ) * θ)) * e2pi (-(θ + (n : ℝ) * α)) := by
              rw [← e2pi_add, ← e2pi_add]; congr 1; push_cast; ring
            rw [← mul_assoc (e2pi ((n : ℝ) * α)), hp1, ← mul_assoc (e2pi (-((n : ℝ) * α))), hp2,
              show n + -1 = n - 1 by ring, ← e2pi_add_e2pi_neg_eq_two_cos]
            ring
          rw [heq, norm_mul, norm_e2pi, one_mul])
        (fun n m => by
          have hnorm : ‖(magneticAMOCLM α - z • 1) (boxWave L θ u) (n, m)‖ ≤
              ‖u (n + 1)‖ + ‖u (n - 1)‖ + (2 + ‖z‖) * ‖u n‖ := by
            change ‖magneticAMOCLM α (boxWave L θ u) (n, m) - z * boxWave L θ u (n, m)‖ ≤ _
            simp only [magneticAMOCLM, add_apply, lp.coeFn_add, Pi.add_apply,
              permCLM_apply, shift2D, Equiv.coe_fn_mk, boxWave_apply, add_zero]
            have hbw : ∀ (k r : ℤ),
                ‖if 0 ≤ r ∧ r < (L : ℤ) then e2pi (-((r : ℝ) * θ)) * u k else 0‖ ≤
                  ‖u k‖ := fun k r => by
              split_ifs
              · rw [norm_mul, norm_e2pi, one_mul]
              · simp
            have htri : ∀ a b c d : ℂ, ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
              fun a b c d =>
                (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
                  (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
            refine (norm_sub_le _ _).trans ((add_le_add (htri _ _ _ _) le_rfl).trans ?_)
            simp only [norm_mul, norm_e2pi, one_mul]
            have ha := hbw (n + 1) m
            have hb := hbw (n - 1) m
            have hc := hbw n (m + -1)
            have hd := hbw n (m + 1)
            have he := mul_le_mul_of_nonneg_left (hbw n m) (norm_nonneg z)
            have hnm1 : n + -1 = n - 1 := by ring
            rw [hnm1, add_mul]
            linarith
          have hsq : ‖(magneticAMOCLM α - z • 1) (boxWave L θ u) (n, m)‖ ^ 2 ≤
              (‖u (n + 1)‖ + ‖u (n - 1)‖ + (2 + ‖z‖) * ‖u n‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
          have h3 : (‖u (n + 1)‖ + ‖u (n - 1)‖ + (2 + ‖z‖) * ‖u n‖) ^ 2 ≤
              3 * (‖u (n + 1)‖ ^ 2 + ‖u (n - 1)‖ ^ 2 + (2 + ‖z‖) ^ 2 * ‖u n‖ ^ 2) := by
            nlinarith [sq_nonneg (‖u (n + 1)‖ - ‖u (n - 1)‖),
              sq_nonneg (‖u (n - 1)‖ - (2 + ‖z‖) * ‖u n‖),
              sq_nonneg ((2 + ‖z‖) * ‖u n‖ - ‖u (n + 1)‖)]
          have hz2 : (2 + ‖z‖) ^ 2 ≤ 6 * (1 + ‖z‖ ^ 2) := by
            nlinarith [sq_nonneg (‖z‖ - 1), norm_nonneg z]
          nlinarith [sq_nonneg ‖u (n + 1)‖, sq_nonneg ‖u (n - 1)‖, sq_nonneg ‖u n‖])
      linarith)

/-- **Spectral union of the chiral singular Jacobi operator equals the 2D chiral spectrum.** -/
public theorem spectrum_magneticChiralCLM_eq_iUnion (α : ℝ) :
    spectrum ℂ (magneticChiralCLM α) = ⋃ θ : ℝ, spectrum ℂ (chiralMathieuCLM α θ) := by
  have hshift : (⋃ θ : ℝ, spectrum ℂ (chiralMathieuCLM α (θ + 1 / 4 + α / 2))) =
      ⋃ θ : ℝ, spectrum ℂ (chiralMathieuCLM α θ) := by
    ext z; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨θ, h⟩ => ⟨θ + 1 / 4 + α / 2, h⟩,
      fun ⟨θ, h⟩ => ⟨θ - 1 / 4 - α / 2, by
        have hθ : θ - 1 / 4 - α / 2 + 1 / 4 + α / 2 = θ := by ring
        rw [hθ]; exact h⟩⟩
  rw [← hshift]
  refine spectrum_eq_iUnion_fiber (isSelfAdjoint_magneticChiralCLM α)
    (fun θ => isSelfAdjoint_chiralMathieuCLM α (θ + 1 / 4 + α / 2))
    ((continuous_chiralMathieuCLM_phase α).comp
      ((continuous_id.add continuous_const).add continuous_const))
    (C_op := 4)
    (fun θ => norm_chiralMathieuCLM_le α (θ + 1 / 4 + α / 2))
    (fun N ψ hsupp n m hgt => by
      simp only [magneticChiralCLM, add_apply, lp.coeFn_add, Pi.add_apply,
        permCLM_apply, shift2D, Equiv.coe_fn_mk]
      have habs : ∀ d : ℤ, |d| ≤ 1 → (N : ℤ) < |m + d| := fun d hd => by
        have := abs_le.mp hd
        rcases abs_cases m with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          rcases abs_cases (m + d) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega
      rw [hsupp (n + 1) (m + -1) (habs (-1) (by norm_num)),
        hsupp (n + -1) (m + 1) (habs 1 (by norm_num)),
        hsupp (n + -1) (m + -1) (habs (-1) (by norm_num)),
        hsupp (n + 1) (m + 1) (habs 1 (by norm_num))]
      simp)
    (fun N θ ψ hsupp => by
      ext n
      simp only [fourierSlice_apply, chiralMathieuCLM_apply, chiralHopping,
        magneticChiralCLM, add_apply, lp.coeFn_add, Pi.add_apply,
        permCLM_apply, shift2D, Equiv.coe_fn_mk, add_mul, Finset.sum_add_distrib]
      have hcos_sin : ∀ x : ℝ,
          ((2 * Real.cos (2 * Real.pi * x) : ℝ) : ℂ) =
            ((2 * Real.sin (2 * Real.pi * (x + 1 / 4)) : ℝ) : ℂ) := fun x => by
        congr 1
        have h : 2 * Real.pi * (x + 1 / 4) = 2 * Real.pi * x + Real.pi / 2 := by ring
        rw [h, Real.sin_add_pi_div_two]
      have hterm : ∀ (dn dm : ℤ) (hdm : |dm| ≤ 1) (φ0 : ℝ),
          ∑ m ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
            e2pi φ0 * ψ (n + dn, m + dm) * e2pi ((m : ℝ) * θ) =
          e2pi (φ0 - (dm : ℝ) * θ) *
            ∑ m ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
              ψ (n + dn, m) * e2pi ((m : ℝ) * θ) := fun dn dm hdm φ0 => by
        have hrew : ∀ m : ℤ,
            e2pi φ0 * ψ (n + dn, m + dm) * e2pi ((m : ℝ) * θ) =
              e2pi (φ0 - (dm : ℝ) * θ) *
                (ψ (n + dn, m + dm) * e2pi (((m + dm : ℤ) : ℝ) * θ)) := fun m => by
          rw [show e2pi φ0 * ψ (n + dn, m + dm) * e2pi ((m : ℝ) * θ) =
            ψ (n + dn, m + dm) * (e2pi φ0 * e2pi ((m : ℝ) * θ)) by ring,
            show e2pi (φ0 - (dm : ℝ) * θ) *
                (ψ (n + dn, m + dm) * e2pi (((m + dm : ℤ) : ℝ) * θ)) =
              ψ (n + dn, m + dm) *
                (e2pi (φ0 - (dm : ℝ) * θ) * e2pi (((m + dm : ℤ) : ℝ) * θ)) by ring,
            ← e2pi_add, ← e2pi_add]
          congr 2; push_cast; ring
        simp_rw [hrew, ← Finset.mul_sum]
        congr 1
        exact sum_Icc_shift_of_supp (f := fun m => ψ (n + dn, m) * e2pi ((m : ℝ) * θ))
          (fun m hm => by simp [hsupp (n + dn) m hm]) dm hdm
      rw [hterm 1 (-1) (by norm_num), hterm (-1) 1 (by norm_num),
        hterm (-1) (-1) (by norm_num), hterm 1 1 (by norm_num)]
      have hc1 : e2pi (α / 2 + (n : ℝ) * α - ((-1 : ℤ) : ℝ) * θ) +
          e2pi (-(α / 2) - (n : ℝ) * α - ((1 : ℤ) : ℝ) * θ) =
          ((2 * Real.sin (2 * Real.pi * (θ + 1 / 4 + α / 2 + (n : ℝ) * α)) : ℝ) : ℂ) := by
        have h1 : α / 2 + (n : ℝ) * α - ((-1 : ℤ) : ℝ) * θ = θ + α / 2 + (n : ℝ) * α := by
          push_cast; ring
        have h2 : -(α / 2) - (n : ℝ) * α - ((1 : ℤ) : ℝ) * θ = -(θ + α / 2 + (n : ℝ) * α) := by
          push_cast; ring
        rw [h1, h2, e2pi_add_e2pi_neg_eq_two_cos, hcos_sin]
        congr 3; ring
      have hc2 : e2pi (α / 2 - (n : ℝ) * α - ((1 : ℤ) : ℝ) * θ) +
          e2pi (-(α / 2) + (n : ℝ) * α - ((-1 : ℤ) : ℝ) * θ) =
          ((2 * Real.sin
            (2 * Real.pi * (θ + 1 / 4 + α / 2 + ((n - 1 : ℤ) : ℝ) * α)) : ℝ) : ℂ) := by
        have h1 : α / 2 - (n : ℝ) * α - ((1 : ℤ) : ℝ) * θ = -(θ - α / 2 + (n : ℝ) * α) := by
          push_cast; ring
        have h2 : -(α / 2) + (n : ℝ) * α - ((-1 : ℤ) : ℝ) * θ = θ - α / 2 + (n : ℝ) * α := by
          push_cast; ring
        rw [h1, h2, add_comm, e2pi_add_e2pi_neg_eq_two_cos, hcos_sin]
        congr 3; push_cast; ring
      rw [show n + -1 = n - 1 by ring]
      linear_combination hc1 * (∑ m ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
          ψ (n + 1, m) * e2pi ((m : ℝ) * θ)) +
        hc2 * (∑ m ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
          ψ (n - 1, m) * e2pi ((m : ℝ) * θ)))
    (C_bd := 240) (by norm_num)
    (fun L hL θ z u => by
      have hle := ellTwo2D_box_norm_sq_le L hL ((magneticChiralCLM α - z • 1) (boxWave L θ u))
        ((chiralMathieuCLM α (θ + 1 / 4 + α / 2) - z • 1) u) u
        (B := 20 * (1 + ‖z‖ ^ 2)) (by positivity)
        (fun n m hm => by
          change magneticChiralCLM α (boxWave L θ u) (n, m) - z * boxWave L θ u (n, m) = 0
          simp only [magneticChiralCLM, add_apply, lp.coeFn_add, Pi.add_apply,
            permCLM_apply, shift2D, Equiv.coe_fn_mk, boxWave_apply]
          have h1 : ¬(0 ≤ m ∧ m < (L : ℤ)) := by omega
          have h2 : ¬(0 ≤ m + -1 ∧ m + -1 < (L : ℤ)) := by omega
          have h3 : ¬(0 ≤ m + 1 ∧ m + 1 < (L : ℤ)) := by omega
          simp only [h1, h2, h3, ↓reduceIte]
          ring)
        (fun n m hm1 hm2 => by
          have heq : (magneticChiralCLM α - z • 1) (boxWave L θ u) (n, m) =
              e2pi (-((m : ℝ) * θ)) *
                ((chiralMathieuCLM α (θ + 1 / 4 + α / 2) - z • 1) u n) := by
            change magneticChiralCLM α (boxWave L θ u) (n, m) - z * boxWave L θ u (n, m) =
              e2pi (-((m : ℝ) * θ)) * (chiralMathieuCLM α (θ + 1 / 4 + α / 2) u n - z * u n)
            simp only [magneticChiralCLM, chiralMathieuCLM_apply, chiralHopping,
              add_apply, lp.coeFn_add, Pi.add_apply, permCLM_apply,
              shift2D, Equiv.coe_fn_mk, boxWave_apply]
            have h0 : 0 ≤ m ∧ m < (L : ℤ) := ⟨by omega, by omega⟩
            have hm_m1 : 0 ≤ m + -1 ∧ m + -1 < (L : ℤ) := ⟨by omega, by omega⟩
            have hm_p1 : 0 ≤ m + 1 ∧ m + 1 < (L : ℤ) := ⟨by omega, by omega⟩
            simp only [h0, hm_m1, hm_p1, and_self, ↓reduceIte]
            have hcos_sin : ∀ x : ℝ,
                ((2 * Real.cos (2 * Real.pi * x) : ℝ) : ℂ) =
                  ((2 * Real.sin (2 * Real.pi * (x + 1 / 4)) : ℝ) : ℂ) := fun x => by
              congr 1
              have h : 2 * Real.pi * (x + 1 / 4) = 2 * Real.pi * x + Real.pi / 2 := by ring
              rw [h, Real.sin_add_pi_div_two]
            have hp1 : e2pi (α / 2 + (n : ℝ) * α) * e2pi (-(((m + -1 : ℤ) : ℝ) * θ)) =
                e2pi (-((m : ℝ) * θ)) * e2pi (θ + α / 2 + (n : ℝ) * α) := by
              rw [← e2pi_add, ← e2pi_add]; congr 1; push_cast; ring
            have hp2 : e2pi (-(α / 2) - (n : ℝ) * α) * e2pi (-(((m + 1 : ℤ) : ℝ) * θ)) =
                e2pi (-((m : ℝ) * θ)) * e2pi (-(θ + α / 2 + (n : ℝ) * α)) := by
              rw [← e2pi_add, ← e2pi_add]; congr 1; push_cast; ring
            have hp3 : e2pi (α / 2 - (n : ℝ) * α) * e2pi (-(((m + 1 : ℤ) : ℝ) * θ)) =
                e2pi (-((m : ℝ) * θ)) * e2pi (-(θ - α / 2 + (n : ℝ) * α)) := by
              rw [← e2pi_add, ← e2pi_add]; congr 1; push_cast; ring
            have hp4 : e2pi (-(α / 2) + (n : ℝ) * α) * e2pi (-(((m + -1 : ℤ) : ℝ) * θ)) =
                e2pi (-((m : ℝ) * θ)) * e2pi (θ - α / 2 + (n : ℝ) * α) := by
              rw [← e2pi_add, ← e2pi_add]; congr 1; push_cast; ring
            rw [← mul_assoc (e2pi (α / 2 + (n : ℝ) * α)), hp1,
              ← mul_assoc (e2pi (-(α / 2) - (n : ℝ) * α)), hp2,
              ← mul_assoc (e2pi (α / 2 - (n : ℝ) * α)), hp3,
              ← mul_assoc (e2pi (-(α / 2) + (n : ℝ) * α)), hp4,
              show n + -1 = n - 1 by ring]
            have hc1 : e2pi (θ + α / 2 + (n : ℝ) * α) + e2pi (-(θ + α / 2 + (n : ℝ) * α)) =
                ((2 * Real.sin (2 * Real.pi * (θ + 1 / 4 + α / 2 + (n : ℝ) * α)) : ℝ) : ℂ) := by
              rw [e2pi_add_e2pi_neg_eq_two_cos, hcos_sin]; congr 3; ring
            have hc2 : e2pi (θ - α / 2 + (n : ℝ) * α) + e2pi (-(θ - α / 2 + (n : ℝ) * α)) =
                ((2 * Real.sin
                  (2 * Real.pi * (θ + 1 / 4 + α / 2 + ((n - 1 : ℤ) : ℝ) * α)) : ℝ) : ℂ) := by
              rw [e2pi_add_e2pi_neg_eq_two_cos, hcos_sin]; congr 3; push_cast; ring
            linear_combination e2pi (-((m : ℝ) * θ)) * u (n + 1) * hc1 +
              e2pi (-((m : ℝ) * θ)) * u (n - 1) * hc2
          rw [heq, norm_mul, norm_e2pi, one_mul])
        (fun n m => by
          have hnorm : ‖(magneticChiralCLM α - z • 1) (boxWave L θ u) (n, m)‖ ≤
              2 * ‖u (n + 1)‖ + 2 * ‖u (n - 1)‖ + ‖z‖ * ‖u n‖ := by
            change ‖magneticChiralCLM α (boxWave L θ u) (n, m) - z * boxWave L θ u (n, m)‖ ≤ _
            simp only [magneticChiralCLM, add_apply, lp.coeFn_add, Pi.add_apply,
              permCLM_apply, shift2D, Equiv.coe_fn_mk, boxWave_apply]
            have hbw : ∀ (k r : ℤ),
                ‖if 0 ≤ r ∧ r < (L : ℤ) then e2pi (-((r : ℝ) * θ)) * u k else 0‖ ≤
                  ‖u k‖ := fun k r => by
              split_ifs
              · rw [norm_mul, norm_e2pi, one_mul]
              · simp
            have htri : ∀ a b c d : ℂ, ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ :=
              fun a b c d =>
                (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
                  (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
            refine (norm_sub_le _ _).trans ((add_le_add (htri _ _ _ _) le_rfl).trans ?_)
            simp only [norm_mul, norm_e2pi, one_mul]
            have ha := hbw (n + 1) (m + -1)
            have hb := hbw (n - 1) (m + 1)
            have hc := hbw (n - 1) (m + -1)
            have hd := hbw (n + 1) (m + 1)
            have he := mul_le_mul_of_nonneg_left (hbw n m) (norm_nonneg z)
            have hnm1 : n + -1 = n - 1 := by ring
            rw [hnm1]
            linarith
          have hsq : ‖(magneticChiralCLM α - z • 1) (boxWave L θ u) (n, m)‖ ^ 2 ≤
              (2 * ‖u (n + 1)‖ + 2 * ‖u (n - 1)‖ + ‖z‖ * ‖u n‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
          have h3 : (2 * ‖u (n + 1)‖ + 2 * ‖u (n - 1)‖ + ‖z‖ * ‖u n‖) ^ 2 ≤
              3 * (4 * ‖u (n + 1)‖ ^ 2 + 4 * ‖u (n - 1)‖ ^ 2 + ‖z‖ ^ 2 * ‖u n‖ ^ 2) := by
            nlinarith [sq_nonneg (2 * ‖u (n + 1)‖ - 2 * ‖u (n - 1)‖),
              sq_nonneg (2 * ‖u (n - 1)‖ - ‖z‖ * ‖u n‖),
              sq_nonneg (‖z‖ * ‖u n‖ - 2 * ‖u (n + 1)‖)]
          nlinarith [sq_nonneg ‖u (n + 1)‖, sq_nonneg ‖u (n - 1)‖, sq_nonneg ‖u n‖, sq_nonneg ‖z‖])
      linarith)

/-- **Chiral gauge spectral equality (Becker–Jitomirskaya–Krasovsky, Theorem 3.1):**
For every `α : ℝ`, the union of spectra over all phases of the critical almost Mathieu operator
at frequency `2 * α` equals the union of spectra over all phases of the chiral singular Jacobi
operator at frequency `α`. -/
public theorem union_spectrum_critical_eq_union_chiral (α : ℝ) :
    (⋃ θ : ℝ, spectrum ℂ (almostMathieuCLM (2 * α) 1 θ)) =
      ⋃ θ : ℝ, spectrum ℂ (chiralMathieuCLM α θ) :=
  (spectrum_magneticAMOCLM_eq_iUnion (2 * α)).symm.trans
    ((spectrum_magneticAMOCLM_eq_magneticChiralCLM α).trans
      (spectrum_magneticChiralCLM_eq_iUnion α))

/-- **Irrational critical almost Mathieu spectrum via chiral gauge:**
For every irrational `α` and every phase `θ : ℝ`,
`spectrum ℂ (almostMathieuCLM α 1 θ) = ⋃ θ' : ℝ, spectrum ℂ (chiralMathieuCLM (α / 2) θ')`. -/
public theorem spectrum_critical_eq_union_chiral_of_irrational {α : ℝ} (hα : Irrational α)
    (θ : ℝ) :
    spectrum ℂ (almostMathieuCLM α 1 θ) =
      ⋃ θ' : ℝ, spectrum ℂ (chiralMathieuCLM (α / 2) θ') := by
  have h1 : (⋃ θ' : ℝ, spectrum ℂ (almostMathieuCLM α 1 θ')) =
      spectrum ℂ (almostMathieuCLM α 1 θ) := by
    ext z; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨θ', h⟩ => (spectrum_almostMathieuCLM_eq_of_irrational hα 1 θ' θ) ▸ h,
      fun h => ⟨θ, h⟩⟩
  rw [← h1]
  have hα2 : α = 2 * (α / 2) := by ring
  conv_lhs => rw [hα2]
  exact union_spectrum_critical_eq_union_chiral (α / 2)

end FourierSliceSpectrum

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
