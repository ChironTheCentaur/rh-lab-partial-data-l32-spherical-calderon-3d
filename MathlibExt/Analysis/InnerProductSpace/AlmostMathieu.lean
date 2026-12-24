/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.BilateralShiftOperator
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The almost Mathieu operator on `ℓ²(ℤ, ℂ)`

Constructs the bounded self-adjoint almost Mathieu operator

`(H_{α, λ, θ} u)(n) = u(n + 1) + u(n - 1) + 2 λ cos(2 π (θ + n α)) u(n)`

on `ℓ²(ℤ, ℂ)` as `B + S + V_{α, λ, θ}`, where `S` and `B` are the bilateral forward and backward
shifts from `MathlibExt.Analysis.InnerProductSpace.BilateralShiftOperator` and `V_{α, λ, θ}` is
the bounded real diagonal multiplication operator.

## Main results

* `diagMulCLM` : bounded real diagonal multiplication operator on `ℓ²(ℤ, ℂ)`, with operator-norm
  bound and self-adjointness.
* `almostMathieuCLM` : the almost Mathieu operator `H_{α, λ, θ}` on `ℓ²(ℤ, ℂ)`.
* `almostMathieuCLM_apply` : pointwise coordinate formula.
* `isSelfAdjoint_almostMathieuCLM` : `H_{α, λ, θ}` is self-adjoint.
* `norm_almostMathieuCLM_le` : `‖H_{α, λ, θ}‖ ≤ 2 + 2 |λ|`.
* `spectrum_almostMathieuCLM_nonempty`, `isCompact_spectrum_almostMathieuCLM`,
  `im_eq_zero_of_mem_spectrum_almostMathieuCLM` : basic spectral properties.
* `spectrum_almostMathieuCLM_eq_of_irrational` : phase independence of the spectrum for
  irrational frequency `α` (via unitary shift covariance, operator-norm Lipschitz continuity in
  `θ`, and minimality of irrational rotation).
* `almostMathieuTransferMatrix` : the `SL(2, ℝ)` Schrödinger transfer matrix at site `n`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

open Filter Topology Set
open scoped _root_.lp _root_.InnerProduct _root_.InnerProductSpace ENNReal

open MathlibExt.Analysis.InnerProductSpace.BilateralShiftOperator

/-- The complex sequence Hilbert space `ℓ²(ℤ, ℂ)`. -/
abbrev EllTwo : Type := ℓ²(ℤ, ℂ)

section DiagonalMultiplication

/-- A bounded real diagonal multiplier preserves membership in `ℓ²(ℤ, ℂ)`. -/
theorem memℓp_diagMul {v : ℤ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hv : ∀ n, |v n| ≤ M)
    (u : EllTwo) : Memℓp (fun n => (v n : ℂ) * u n) 2 := by
  apply memℓp_gen
  have hu := (lp.memℓp u).summable (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  rw [h2] at hu ⊢
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hu.mul_left (M ^ 2))
  simp only [Real.rpow_two, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [abs_nonneg (v n), hv n]) (hv n))
    (sq_nonneg _)

/-- Bounded real diagonal multiplication as a linear map on `ℓ²(ℤ, ℂ)`. -/
noncomputable def diagMulLinMap (v : ℤ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hv : ∀ n, |v n| ≤ M) :
    EllTwo →ₗ[ℂ] EllTwo where
  toFun u := ⟨fun n => (v n : ℂ) * u n, memℓp_diagMul hM hv u⟩
  map_add' u w := by
    apply lp.ext
    funext n
    simp only [lp.coeFn_add, Pi.add_apply, mul_add]
  map_smul' c u := by
    apply lp.ext
    funext n
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Pointwise `ℓ²` norm bound for `diagMulLinMap`. -/
theorem norm_diagMulLinMap_le (v : ℤ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hv : ∀ n, |v n| ≤ M)
    (u : EllTwo) : ‖diagMulLinMap v M hM hv u‖ ≤ M * ‖u‖ := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have hsq : ‖diagMulLinMap v M hM hv u‖ ^ 2 ≤ (M * ‖u‖) ^ 2 := by
    have h1 := lp.norm_rpow_eq_tsum hpos (diagMulLinMap v M hM hv u)
    have h2' := lp.norm_rpow_eq_tsum hpos u
    have hsu := (lp.memℓp u).summable hpos
    have hsd := (lp.memℓp (diagMulLinMap v M hM hv u)).summable hpos
    simp only [h2, Real.rpow_two] at h1 h2' hsu hsd
    rw [h1, mul_pow, h2', ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n => ?_) hsd (hsu.mul_left (M ^ 2))
    change ‖(v n : ℂ) * u n‖ ^ 2 ≤ M ^ 2 * ‖u n‖ ^ 2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [abs_nonneg (v n), hv n]) (hv n))
      (sq_nonneg _)
  nlinarith [norm_nonneg (diagMulLinMap v M hM hv u), mul_nonneg hM (norm_nonneg u)]

/-- **Bounded real diagonal multiplication operator.** Given a real sequence `v : ℤ → ℝ` bounded in
absolute value by `M ≥ 0`, `diagMulCLM v M hM hv` is the bounded linear operator on `ℓ²(ℤ, ℂ)`
multiplying the `n`-th coordinate by `v n`. -/
noncomputable def diagMulCLM (v : ℤ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hv : ∀ n, |v n| ≤ M) :
    EllTwo →L[ℂ] EllTwo :=
  (diagMulLinMap v M hM hv).mkContinuous M (norm_diagMulLinMap_le v M hM hv)

@[simp] theorem diagMulCLM_apply (v : ℤ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hv : ∀ n, |v n| ≤ M)
    (u : EllTwo) (n : ℤ) : diagMulCLM v M hM hv u n = (v n : ℂ) * u n := rfl

theorem norm_diagMulCLM_le (v : ℤ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hv : ∀ n, |v n| ≤ M) :
    ‖diagMulCLM v M hM hv‖ ≤ M :=
  LinearMap.mkContinuous_norm_le _ hM (norm_diagMulLinMap_le v M hM hv)

theorem isSelfAdjoint_diagMulCLM (v : ℤ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hv : ∀ n, |v n| ≤ M) :
    IsSelfAdjoint (diagMulCLM v M hM hv) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪diagMulCLM v M hM hv x, y⟫_ℂ = ⟪x, diagMulCLM v M hM hv y⟫_ℂ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  simp only [diagMulCLM_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

end DiagonalMultiplication

section AlmostMathieuOperator

/-- **Almost Mathieu potential.** The quasiperiodic cosine potential
`V_{α, λ, θ}(n) = 2 λ cos(2 π (θ + n α))` at site `n ∈ ℤ`. -/
noncomputable def almostMathieuPotential (α coupling θ : ℝ) (n : ℤ) : ℝ :=
  2 * coupling * Real.cos (2 * Real.pi * (θ + (n : ℝ) * α))

theorem abs_almostMathieuPotential_le (α coupling θ : ℝ) (n : ℤ) :
    |almostMathieuPotential α coupling θ n| ≤ 2 * |coupling| := by
  rw [almostMathieuPotential, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    2 * |coupling| * |Real.cos (2 * Real.pi * (θ + (n : ℝ) * α))|
        ≤ 2 * |coupling| * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
    _ = 2 * |coupling| := mul_one _

/-- **Almost Mathieu potential operator.** Diagonal multiplication by
`n ↦ 2 λ cos(2 π (θ + n α))` on `ℓ²(ℤ, ℂ)`. -/
noncomputable def almostMathieuPotentialCLM (α coupling θ : ℝ) : EllTwo →L[ℂ] EllTwo :=
  diagMulCLM (almostMathieuPotential α coupling θ) (2 * |coupling|) (by positivity)
    (abs_almostMathieuPotential_le α coupling θ)

/-- **Almost Mathieu operator.** The bounded self-adjoint operator on `ℓ²(ℤ, ℂ)` defined by
`(H_{α, λ, θ} u)(n) = u(n + 1) + u(n - 1) + 2 λ cos(2 π (θ + n α)) u(n)`. -/
noncomputable def almostMathieuCLM (α coupling θ : ℝ) : EllTwo →L[ℂ] EllTwo :=
  bilateralBackwardCLM + bilateralShiftCLM + almostMathieuPotentialCLM α coupling θ

/-- Pointwise coordinate formula for `almostMathieuCLM`, matching the standard Schrödinger form. -/
theorem almostMathieuCLM_apply (α coupling θ : ℝ) (u : EllTwo) (n : ℤ) :
    almostMathieuCLM α coupling θ u n =
      u (n + 1) + u (n - 1) +
        ((2 * coupling * Real.cos (2 * Real.pi * (θ + (n : ℝ) * α)) : ℝ) : ℂ) * u n := by
  simp only [almostMathieuCLM, add_apply, lp.coeFn_add, Pi.add_apply,
    bilateralBackwardCLM_apply, bilateralBackwardFun_apply, bilateralShiftCLM_apply,
    bilateralShiftFun_apply, almostMathieuPotentialCLM, diagMulCLM_apply, almostMathieuPotential]

/-- The almost Mathieu operator is self-adjoint for all real parameters `α`, `coupling`, `θ`. -/
theorem isSelfAdjoint_almostMathieuCLM (α coupling θ : ℝ) :
    IsSelfAdjoint (almostMathieuCLM α coupling θ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪almostMathieuCLM α coupling θ x, y⟫_ℂ = ⟪x, almostMathieuCLM α coupling θ y⟫_ℂ
  simp only [almostMathieuCLM, add_apply, inner_add_left, inner_add_right]
  have hS : ⟪bilateralShiftCLM x, y⟫_ℂ = ⟪x, bilateralBackwardCLM y⟫_ℂ := by
    rw [← adjoint_bilateralShiftCLM, ContinuousLinearMap.adjoint_inner_right]
  have hB : ⟪bilateralBackwardCLM x, y⟫_ℂ = ⟪x, bilateralShiftCLM y⟫_ℂ := by
    rw [← adjoint_bilateralShiftCLM, ContinuousLinearMap.adjoint_inner_left]
  have hV : ⟪almostMathieuPotentialCLM α coupling θ x, y⟫_ℂ =
      ⟪x, almostMathieuPotentialCLM α coupling θ y⟫_ℂ :=
    (isSelfAdjoint_diagMulCLM _ _ _ _).isSymmetric x y
  rw [hB, hS, hV]
  ring

/-- Operator norm bound `‖H_{α, λ, θ}‖ ≤ 2 + 2 |λ|`. -/
theorem norm_almostMathieuCLM_le (α coupling θ : ℝ) :
    ‖almostMathieuCLM α coupling θ‖ ≤ 2 + 2 * |coupling| := by
  have h1 : ‖almostMathieuCLM α coupling θ‖ ≤
      ‖bilateralBackwardCLM (𝕜 := ℂ) + bilateralShiftCLM (𝕜 := ℂ)‖ +
        ‖almostMathieuPotentialCLM α coupling θ‖ := norm_add_le _ _
  have h2 : ‖bilateralBackwardCLM (𝕜 := ℂ) + bilateralShiftCLM (𝕜 := ℂ)‖ ≤
      ‖bilateralBackwardCLM (𝕜 := ℂ)‖ + ‖bilateralShiftCLM (𝕜 := ℂ)‖ := norm_add_le _ _
  have h3 : ‖almostMathieuPotentialCLM α coupling θ‖ ≤ 2 * |coupling| :=
    norm_diagMulCLM_le (almostMathieuPotential α coupling θ) (2 * |coupling|)
      (by positivity) (abs_almostMathieuPotential_le α coupling θ)
  rw [norm_bilateralBackwardCLM, norm_bilateralShiftCLM] at h2
  linarith

private instance instNontrivialEllTwo : Nontrivial EllTwo := by
  refine ⟨⟨lp.single 2 (0 : ℤ) (1 : ℂ), 0, ?_⟩⟩
  intro h
  have h0 := congrArg (fun u : EllTwo => u 0) h
  simp at h0

private instance instNontrivialEllTwoOp : Nontrivial (EllTwo →L[ℂ] EllTwo) := by
  refine ⟨⟨1, 0, ?_⟩⟩
  intro h
  have h0 := congrArg (fun T : EllTwo →L[ℂ] EllTwo => T (lp.single 2 (0 : ℤ) (1 : ℂ)) 0) h
  simp at h0

/-- The spectrum of the almost Mathieu operator is nonempty. -/
theorem spectrum_almostMathieuCLM_nonempty (α coupling θ : ℝ) :
    (spectrum ℂ (almostMathieuCLM α coupling θ)).Nonempty :=
  spectrum.nonempty (almostMathieuCLM α coupling θ)

/-- The spectrum of the almost Mathieu operator is compact. -/
theorem isCompact_spectrum_almostMathieuCLM (α coupling θ : ℝ) :
    IsCompact (spectrum ℂ (almostMathieuCLM α coupling θ)) :=
  spectrum.isCompact (almostMathieuCLM α coupling θ)

/-- Every point in the spectrum of the almost Mathieu operator is real. -/
theorem im_eq_zero_of_mem_spectrum_almostMathieuCLM {α coupling θ : ℝ} {z : ℂ}
    (hz : z ∈ spectrum ℂ (almostMathieuCLM α coupling θ)) : z.im = 0 :=
  (isSelfAdjoint_almostMathieuCLM α coupling θ).im_eq_zero_of_mem_spectrum hz

/-- Every point `z` in the spectrum satisfies `‖z‖ ≤ 2 + 2 |λ|`. -/
theorem norm_le_of_mem_spectrum_almostMathieuCLM {α coupling θ : ℝ} {z : ℂ}
    (hz : z ∈ spectrum ℂ (almostMathieuCLM α coupling θ)) : ‖z‖ ≤ 2 + 2 * |coupling| :=
  (spectrum.norm_le_norm_of_mem hz).trans (norm_almostMathieuCLM_le α coupling θ)

/-- Periodicity in the phase `θ`: shifting `θ` by an integer leaves `H_{α, λ, θ}` unchanged. -/
theorem almostMathieuCLM_add_int (α coupling θ : ℝ) (m : ℤ) :
    almostMathieuCLM α coupling (θ + (m : ℝ)) = almostMathieuCLM α coupling θ := by
  ext u n
  simp only [almostMathieuCLM_apply]
  congr 2
  have harg : 2 * Real.pi * (θ + (m : ℝ) + (n : ℝ) * α) =
      2 * Real.pi * (θ + (n : ℝ) * α) + (m : ℤ) * (2 * Real.pi) := by ring
  rw [harg, Real.cos_add_int_mul_two_pi]

/-- Shift covariance: conjugating `H_{α, λ, θ}` by the backward shift `B` advances the phase by
`α`, i.e. `B H_{α, λ, θ} S = H_{α, λ, θ + α}`. -/
theorem shift_conj_almostMathieuCLM (α coupling θ : ℝ) :
    (bilateralBackwardCLM : EllTwo →L[ℂ] EllTwo) * almostMathieuCLM α coupling θ *
        (bilateralShiftCLM : EllTwo →L[ℂ] EllTwo) =
      almostMathieuCLM α coupling (θ + α) := by
  ext u n
  change bilateralBackwardCLM (almostMathieuCLM α coupling θ (bilateralShiftCLM u)) n =
    almostMathieuCLM α coupling (θ + α) u n
  simp only [bilateralBackwardCLM_apply, bilateralBackwardFun_apply, almostMathieuCLM_apply,
    bilateralShiftCLM_apply, bilateralShiftFun_apply]
  have h1 : n + 1 + 1 - 1 = n + 1 := by ring
  have h2 : n + 1 - 1 - 1 = n - 1 := by ring
  have h3 : n + 1 - 1 = n := by ring
  have harg : 2 * Real.pi * (θ + ((n + 1 : ℤ) : ℝ) * α) =
      2 * Real.pi * (θ + α + (n : ℝ) * α) := by push_cast; ring
  rw [h1, h2, h3, harg]

/-- Unitary invariance along integer shifts of the phase: for every `k : ℤ`,
`σ(H_{α, λ, θ + k α}) = σ(H_{α, λ, θ})`. -/
theorem spectrum_almostMathieuCLM_shift_int (α coupling θ : ℝ) (k : ℤ) :
    spectrum ℂ (almostMathieuCLM α coupling (θ + (k : ℝ) * α)) =
      spectrum ℂ (almostMathieuCLM α coupling θ) := by
  let u : (EllTwo →L[ℂ] EllTwo)ˣ :=
    ⟨bilateralBackwardCLM, bilateralShiftCLM,
      bilateralBackward_comp_bilateralShift, bilateralShift_comp_bilateralBackward⟩
  have hstep : ∀ ψ : ℝ, spectrum ℂ (almostMathieuCLM α coupling (ψ + α)) =
      spectrum ℂ (almostMathieuCLM α coupling ψ) := fun ψ => by
    have hconj : (u : EllTwo →L[ℂ] EllTwo) * almostMathieuCLM α coupling ψ *
        (↑u⁻¹ : EllTwo →L[ℂ] EllTwo) = almostMathieuCLM α coupling (ψ + α) :=
      shift_conj_almostMathieuCLM α coupling ψ
    rw [← hconj]
    exact spectrum.units_conjugate
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hcast : θ + (((k : ℤ) + 1 : ℤ) : ℝ) * α = θ + ((k : ℤ) : ℝ) * α + α := by push_cast; ring
    rw [hcast, hstep, ih]
  | pred k ih =>
    have hcast : θ + ((-(k : ℤ) - 1 : ℤ) : ℝ) * α + α = θ + ((-(k : ℤ) : ℤ) : ℝ) * α := by
      push_cast; ring
    rw [← hstep (θ + ((-(k : ℤ) - 1 : ℤ) : ℝ) * α), hcast, ih]

private theorem abs_cos_sub_cos_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul x y

/-- Operator-norm Lipschitz continuity of `θ ↦ H_{α, λ, θ}`:
`‖H_{α, λ, θ₁} - H_{α, λ, θ₂}‖ ≤ 4 π |λ| |θ₁ - θ₂|`. -/
theorem norm_almostMathieuCLM_sub_le (α coupling θ₁ θ₂ : ℝ) :
    ‖almostMathieuCLM α coupling θ₁ - almostMathieuCLM α coupling θ₂‖ ≤
      4 * Real.pi * |coupling| * |θ₁ - θ₂| := by
  let v : ℤ → ℝ := fun n =>
    almostMathieuPotential α coupling θ₁ n - almostMathieuPotential α coupling θ₂ n
  let M : ℝ := 4 * Real.pi * |coupling| * |θ₁ - θ₂|
  have hM : 0 ≤ M := by positivity
  have hv : ∀ n, |v n| ≤ M := fun n => by
    dsimp only [v, M, almostMathieuPotential]
    rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      2 * |coupling| * |Real.cos (2 * Real.pi * (θ₁ + (n : ℝ) * α)) -
          Real.cos (2 * Real.pi * (θ₂ + (n : ℝ) * α))|
          ≤ 2 * |coupling| * |2 * Real.pi * (θ₁ + (n : ℝ) * α) -
              2 * Real.pi * (θ₂ + (n : ℝ) * α)| :=
        mul_le_mul_of_nonneg_left (abs_cos_sub_cos_le _ _) (by positivity)
      _ = 4 * Real.pi * |coupling| * |θ₁ - θ₂| := by
        have hdiff : 2 * Real.pi * (θ₁ + (n : ℝ) * α) - 2 * Real.pi * (θ₂ + (n : ℝ) * α) =
            2 * Real.pi * (θ₁ - θ₂) := by ring
        rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        ring
  have heq : almostMathieuCLM α coupling θ₁ - almostMathieuCLM α coupling θ₂ =
      diagMulCLM v M hM hv := by
    ext u n
    simp only [sub_apply, lp.coeFn_sub, Pi.sub_apply, almostMathieuCLM_apply,
      diagMulCLM_apply, v, almostMathieuPotential]
    push_cast
    ring
  rw [heq]
  exact norm_diagMulCLM_le v M hM hv

private theorem exists_int_approx_of_irrational {α : ℝ} (hα : Irrational α) (t : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ k m : ℤ, |(k : ℝ) * α + (m : ℝ) - t| < ε := by
  have hdense : Dense (AddSubgroup.closure ({α, 1} : Set ℝ) : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using hα)
  have hopen : IsOpen (Metric.ball t ε) := Metric.isOpen_ball
  have hne : (Metric.ball t ε).Nonempty := ⟨t, Metric.mem_ball_self hε⟩
  obtain ⟨x, hx_ball, hx_mem⟩ := hdense.inter_open_nonempty _ hopen hne
  have hform : ∀ y ∈ AddSubgroup.closure ({α, 1} : Set ℝ),
      ∃ k m : ℤ, y = (k : ℝ) * α + (m : ℝ) := by
    intro y hy
    refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hy
    · intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
    · exact ⟨0, 0, by simp⟩
    · rintro a b _ _ ⟨k₁, m₁, rfl⟩ ⟨k₂, m₂, rfl⟩
      exact ⟨k₁ + k₂, m₁ + m₂, by push_cast; ring⟩
    · rintro a _ ⟨k, m, rfl⟩
      exact ⟨-k, -m, by push_cast; ring⟩
  obtain ⟨k, m, rfl⟩ := hform x hx_mem
  refine ⟨k, m, ?_⟩
  simpa [Real.dist_eq] using hx_ball

/-- **Phase independence of the almost Mathieu spectrum.** When the frequency `α` is irrational,
the spectrum of the almost Mathieu operator `H_{α, λ, θ}` is independent of the phase `θ`. -/
theorem spectrum_almostMathieuCLM_eq_of_irrational {α : ℝ} (hα : Irrational α)
    (coupling θ₁ θ₂ : ℝ) :
    spectrum ℂ (almostMathieuCLM α coupling θ₁) =
      spectrum ℂ (almostMathieuCLM α coupling θ₂) := by
  have hsub : ∀ ψ₁ ψ₂ : ℝ,
      spectrum ℂ (almostMathieuCLM α coupling ψ₂) ⊆
        spectrum ℂ (almostMathieuCLM α coupling ψ₁) := by
    intro ψ₁ ψ₂ z hz
    by_contra hnot
    have hunit : IsUnit (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z -
        almostMathieuCLM α coupling ψ₁) := by
      rw [spectrum.mem_iff, not_not] at hnot
      exact hnot
    have hnhds : {T : EllTwo →L[ℂ] EllTwo | IsUnit T} ∈
        𝓝 (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - almostMathieuCLM α coupling ψ₁) :=
      Units.isOpen.mem_nhds hunit
    obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    let C : ℝ := 4 * Real.pi * |coupling| + 1
    have hCpos : 0 < C := by positivity
    obtain ⟨k, m, hkm⟩ := exists_int_approx_of_irrational hα (ψ₁ - ψ₂) (div_pos hδpos hCpos)
    have hdist : dist (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z -
          almostMathieuCLM α coupling (ψ₂ + (k : ℝ) * α + (m : ℝ)))
        (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - almostMathieuCLM α coupling ψ₁) < δ := by
      rw [dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
      calc
        ‖almostMathieuCLM α coupling (ψ₂ + (k : ℝ) * α + (m : ℝ)) -
            almostMathieuCLM α coupling ψ₁‖
            ≤ 4 * Real.pi * |coupling| * |(ψ₂ + (k : ℝ) * α + (m : ℝ)) - ψ₁| :=
          norm_almostMathieuCLM_sub_le α coupling _ _
        _ ≤ C * |(k : ℝ) * α + (m : ℝ) - (ψ₁ - ψ₂)| := by
          have heq : (ψ₂ + (k : ℝ) * α + (m : ℝ)) - ψ₁ = (k : ℝ) * α + (m : ℝ) - (ψ₁ - ψ₂) := by
            ring
          rw [heq]
          exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (abs_nonneg _)
        _ < C * (δ / C) := mul_lt_mul_of_pos_left hkm hCpos
        _ = δ := mul_div_cancel₀ δ (ne_of_gt hCpos)
    have hunit' : IsUnit (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z -
        almostMathieuCLM α coupling (ψ₂ + (k : ℝ) * α + (m : ℝ))) := hball hdist
    have hnot' : z ∉ spectrum ℂ (almostMathieuCLM α coupling (ψ₂ + (k : ℝ) * α + (m : ℝ))) := by
      rw [spectrum.mem_iff, not_not]
      exact hunit'
    rw [almostMathieuCLM_add_int, spectrum_almostMathieuCLM_shift_int] at hnot'
    exact hnot' hz
  exact Set.Subset.antisymm (hsub θ₂ θ₁) (hsub θ₁ θ₂)

end AlmostMathieuOperator

section TransferMatrix

/-- **Almost Mathieu Schrödinger transfer matrix.** The `2 × 2` real matrix
`A_n(E) = [[E - 2 λ cos(2 π (θ + n α)), -1], [1, 0]]` propagating solutions of the difference
equation `u(n + 1) + u(n - 1) + 2 λ cos(2 π (θ + n α)) u(n) = E u(n)` via
`(u(n + 1), u(n))ᵀ = A_n(E) (u(n), u(n - 1))ᵀ`. -/
noncomputable def almostMathieuTransferMatrix (α coupling θ E : ℝ) (n : ℤ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![E - almostMathieuPotential α coupling θ n, -1], ![1, 0]]

/-- Every almost Mathieu transfer matrix lies in `SL(2, ℝ)`. -/
theorem det_almostMathieuTransferMatrix (α coupling θ E : ℝ) (n : ℤ) :
    (almostMathieuTransferMatrix α coupling θ E n).det = 1 := by
  simp [almostMathieuTransferMatrix, Matrix.det_fin_two]

end TransferMatrix

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
