/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coupling symmetries and the free spectrum of the almost Mathieu operator

For the almost Mathieu operator `H_{α, λ, θ}` on `ℓ²(ℤ, ℂ)` this file proves:

* `norm_almostMathieuCLM_sub_coupling_le` : `‖H_{α, λ₁, θ} - H_{α, λ₂, θ}‖ ≤ 2 |λ₁ - λ₂|`.
* `almostMathieuCLM_neg_coupling` : `H_{α, -λ, θ} = H_{α, λ, θ + 1/2}`, hence
  `spectrum_almostMathieuCLM_neg_coupling_of_irrational` : `σ(H_{α, -λ, θ}) = σ(H_{α, λ, θ})`
  for irrational `α`.
* `parityCLM` : the parity involution `(P u)(n) = u(-n)`, with
  `parityCLM_conj_almostMathieuCLM` : `P H_{α, λ, θ} P = H_{α, λ, -θ}` and
  `spectrum_almostMathieuCLM_neg_phase` : `σ(H_{α, λ, -θ}) = σ(H_{α, λ, θ})`.
* `almostMathieuCLM_zero_coupling` : `H_{α, 0, θ} = B + S` is the free discrete Laplacian.
* `two_cos_mem_spectrum_almostMathieuCLM_zero` : `2 cos φ ∈ σ(H_{α, 0, θ})`, via Bloch
  finite-window quasimodes `n ↦ 1_{[-N, N]}(n) e^{i n φ}`.
* `spectrum_almostMathieuCLM_zero` : `σ(H_{α, 0, θ}) = [-2, 2]`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

open Filter Topology Set
open scoped _root_.lp _root_.InnerProduct _root_.InnerProductSpace ENNReal

open MathlibExt.Analysis.InnerProductSpace.BilateralShiftOperator

section Coupling

/-- Operator-norm Lipschitz continuity in the coupling:
`‖H_{α, λ₁, θ} - H_{α, λ₂, θ}‖ ≤ 2 |λ₁ - λ₂|`. -/
theorem norm_almostMathieuCLM_sub_coupling_le (α coupling₁ coupling₂ θ : ℝ) :
    ‖almostMathieuCLM α coupling₁ θ - almostMathieuCLM α coupling₂ θ‖ ≤
      2 * |coupling₁ - coupling₂| := by
  let v : ℤ → ℝ := fun n =>
    almostMathieuPotential α coupling₁ θ n - almostMathieuPotential α coupling₂ θ n
  have hv : ∀ n, |v n| ≤ 2 * |coupling₁ - coupling₂| := fun n => by
    have h : v n = almostMathieuPotential α (coupling₁ - coupling₂) θ n := by
      simp only [v, almostMathieuPotential]
      ring
    rw [h]
    exact abs_almostMathieuPotential_le α _ θ n
  have heq : almostMathieuCLM α coupling₁ θ - almostMathieuCLM α coupling₂ θ =
      diagMulCLM v (2 * |coupling₁ - coupling₂|) (by positivity) hv := by
    ext u n
    simp only [sub_apply, lp.coeFn_sub, Pi.sub_apply,
      almostMathieuCLM_apply, diagMulCLM_apply, v, almostMathieuPotential]
    push_cast
    ring
  rw [heq]
  exact norm_diagMulCLM_le _ _ _ _

/-- Flipping the sign of the coupling is a half-period phase shift:
`H_{α, -λ, θ} = H_{α, λ, θ + 1/2}`. -/
theorem almostMathieuCLM_neg_coupling (α coupling θ : ℝ) :
    almostMathieuCLM α (-coupling) θ = almostMathieuCLM α coupling (θ + 1 / 2) := by
  ext u n
  rw [almostMathieuCLM_apply, almostMathieuCLM_apply]
  have hcos : Real.cos (2 * Real.pi * (θ + 1 / 2 + (n : ℝ) * α)) =
      -Real.cos (2 * Real.pi * (θ + (n : ℝ) * α)) := by
    rw [← Real.cos_add_pi]
    congr 1
    ring
  rw [hcos]
  push_cast
  ring

/-- For irrational frequency the spectrum is invariant under `λ ↦ -λ`. -/
theorem spectrum_almostMathieuCLM_neg_coupling_of_irrational {α : ℝ} (hα : Irrational α)
    (coupling θ : ℝ) :
    spectrum ℂ (almostMathieuCLM α (-coupling) θ) =
      spectrum ℂ (almostMathieuCLM α coupling θ) := by
  rw [almostMathieuCLM_neg_coupling]
  exact spectrum_almostMathieuCLM_eq_of_irrational hα coupling _ _

end Coupling

section Parity

/-- The parity reflection `n ↦ -n` preserves membership in `ℓ²(ℤ, ℂ)`. -/
theorem memℓp_parityFun (u : EllTwo) : Memℓp (fun n : ℤ => u (-n)) 2 := by
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  apply memℓp_gen
  have h := (Equiv.neg ℤ).summable_iff.mpr ((lp.memℓp u).summable hpos)
  exact h

/-- The parity reflection `(P u)(n) = u(-n)` on `ℓ²(ℤ, ℂ)`. -/
noncomputable def parityFun (u : EllTwo) : EllTwo :=
  ⟨fun n => u (-n), memℓp_parityFun u⟩

@[simp] theorem parityFun_apply (u : EllTwo) (n : ℤ) : parityFun u n = u (-n) := rfl

theorem norm_parityFun (u : EllTwo) : ‖parityFun u‖ = ‖u‖ := by
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  rw [lp.norm_eq_tsum_rpow hpos, lp.norm_eq_tsum_rpow hpos]
  congr 1
  exact (Equiv.neg ℤ).tsum_eq (fun n => ‖u n‖ ^ (2 : ℝ≥0∞).toReal)

/-- The parity reflection as a linear map. -/
noncomputable def parityLinMap : EllTwo →ₗ[ℂ] EllTwo :=
  ⟨⟨parityFun, fun u w => lp.ext (funext fun n => by
      simp only [parityFun_apply, lp.coeFn_add, Pi.add_apply])⟩,
    fun c u => show parityFun (c • u) = c • parityFun u from lp.ext (funext fun n => by
      simp only [parityFun_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul])⟩

/-- **Parity involution** `(P u)(n) = u(-n)` on `ℓ²(ℤ, ℂ)`. -/
noncomputable def parityCLM : EllTwo →L[ℂ] EllTwo :=
  parityLinMap.mkContinuous 1 (fun u => by rw [one_mul]; exact le_of_eq (norm_parityFun u))

@[simp] theorem parityCLM_apply (u : EllTwo) (n : ℤ) : parityCLM u n = u (-n) := rfl

theorem parityCLM_mul_self : parityCLM * parityCLM = 1 := by
  ext u n
  simp only [mul_apply_eq_comp, parityCLM_apply, neg_neg,
    one_apply_eq_self]

theorem isUnit_parityCLM : IsUnit parityCLM :=
  ⟨⟨parityCLM, parityCLM, parityCLM_mul_self, parityCLM_mul_self⟩, rfl⟩

/-- Parity conjugation reverses the phase: `P H_{α, λ, θ} P = H_{α, λ, -θ}`. -/
theorem parityCLM_conj_almostMathieuCLM (α coupling θ : ℝ) :
    parityCLM * almostMathieuCLM α coupling θ * parityCLM =
      almostMathieuCLM α coupling (-θ) := by
  ext u n
  simp only [mul_apply_eq_comp, parityCLM_apply, almostMathieuCLM_apply]
  have h1 : -(-n + 1) = n - 1 := by ring
  have h2 : -(-n - 1) = n + 1 := by ring
  have hcos : Real.cos (2 * Real.pi * (θ + ((-n : ℤ) : ℝ) * α)) =
      Real.cos (2 * Real.pi * (-θ + (n : ℝ) * α)) := by
    rw [← Real.cos_neg]
    congr 1
    push_cast
    ring
  rw [h1, h2, neg_neg, hcos]
  ring

/-- The spectrum is invariant under phase reversal `θ ↦ -θ`. -/
theorem spectrum_almostMathieuCLM_neg_phase (α coupling θ : ℝ) :
    spectrum ℂ (almostMathieuCLM α coupling (-θ)) =
      spectrum ℂ (almostMathieuCLM α coupling θ) := by
  let P : (EllTwo →L[ℂ] EllTwo)ˣ :=
    ⟨parityCLM, parityCLM, parityCLM_mul_self, parityCLM_mul_self⟩
  have hconj : (P : EllTwo →L[ℂ] EllTwo) * almostMathieuCLM α coupling θ *
      (↑P⁻¹ : EllTwo →L[ℂ] EllTwo) = almostMathieuCLM α coupling (-θ) :=
    parityCLM_conj_almostMathieuCLM α coupling θ
  rw [← hconj]
  exact spectrum.units_conjugate

end Parity

section FreeLaplacian

/-- At zero coupling the almost Mathieu operator is the free discrete Laplacian `B + S`. -/
theorem almostMathieuCLM_zero_coupling (α θ : ℝ) :
    almostMathieuCLM α 0 θ = bilateralBackwardCLM + bilateralShiftCLM := by
  ext u n
  rw [almostMathieuCLM_apply]
  simp [bilateralBackwardCLM_apply, bilateralShiftCLM_apply]

/-- The Bloch plane wave `n ↦ e^{i n φ}`. -/
noncomputable def blochPhase (φ : ℝ) (n : ℤ) : ℂ :=
  Complex.exp ((((n : ℝ) * φ : ℝ) : ℂ) * Complex.I)

theorem norm_blochPhase (φ : ℝ) (n : ℤ) : ‖blochPhase φ n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- The Bloch plane wave is a generalized eigenfunction of the free Laplacian. -/
theorem blochPhase_add_one_add_sub_one (φ : ℝ) (n : ℤ) :
    blochPhase φ (n + 1) + blochPhase φ (n - 1) =
      ((2 * Real.cos φ : ℝ) : ℂ) * blochPhase φ n := by
  simp only [blochPhase]
  push_cast
  have h1 : ((n : ℂ) + 1) * (φ : ℂ) * Complex.I =
      (n : ℂ) * (φ : ℂ) * Complex.I + (φ : ℂ) * Complex.I := by ring
  have h2 : ((n : ℂ) - 1) * (φ : ℂ) * Complex.I =
      (n : ℂ) * (φ : ℂ) * Complex.I + -(φ : ℂ) * Complex.I := by ring
  rw [h1, h2, Complex.exp_add, Complex.exp_add, Complex.two_cos]
  ring

/-- The Bloch finite-window quasimode `n ↦ 1_{[-N, N]}(n) e^{i n φ}`. -/
noncomputable def blochWindowFun (φ : ℝ) (N : ℕ) (n : ℤ) : ℂ :=
  if n ∈ Finset.Icc (-(N : ℤ)) N then blochPhase φ n else 0

theorem norm_blochWindowFun_le (φ : ℝ) (N : ℕ) (n : ℤ) : ‖blochWindowFun φ N n‖ ≤ 1 := by
  rw [blochWindowFun]
  split_ifs
  · exact le_of_eq (norm_blochPhase φ n)
  · simp

theorem memℓp_blochWindowFun (φ : ℝ) (N : ℕ) : Memℓp (blochWindowFun φ N) 2 := by
  apply memℓp_gen
  refine summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) N) fun n hn => ?_
  rw [blochWindowFun]
  split_ifs
  rw [norm_zero]
  exact Real.zero_rpow (by simp)

/-- The Bloch finite-window quasimode as an element of `ℓ²(ℤ, ℂ)`. -/
noncomputable def blochWindow (φ : ℝ) (N : ℕ) : EllTwo :=
  ⟨blochWindowFun φ N, memℓp_blochWindowFun φ N⟩

theorem blochWindow_apply (φ : ℝ) (N : ℕ) (n : ℤ) :
    blochWindow φ N n = blochWindowFun φ N n := rfl

theorem sq_norm_blochWindow (φ : ℝ) (N : ℕ) : ‖blochWindow φ N‖ ^ 2 = 2 * N + 1 := by
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  have h := lp.norm_rpow_eq_tsum hpos (blochWindow φ N)
  simp only [h2, Real.rpow_two] at h
  rw [h, tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) N) fun n hn => by
    simp [blochWindow_apply, blochWindowFun, hn]]
  have hsum : ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖blochWindow φ N n‖ ^ 2 =
      ∑ _n ∈ Finset.Icc (-(N : ℤ)) N, (1 : ℝ) := Finset.sum_congr rfl fun n hn => by
    simp [blochWindow_apply, blochWindowFun, Finset.mem_Icc.mp hn, norm_blochPhase]
  rw [hsum, Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
  have hcard : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
  rw [hcard]
  norm_num

/-- Coordinates of `(z - H_{α, 0, θ}) u`. -/
theorem resolventArg_apply (α θ : ℝ) (z : ℂ) (u : EllTwo) (n : ℤ) :
    (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - almostMathieuCLM α 0 θ) u n =
      z * u n - (u (n + 1) + u (n - 1)) := by
  rw [Algebra.algebraMap_eq_smul_one]
  change z * u n - almostMathieuCLM α 0 θ u n = _
  rw [almostMathieuCLM_apply]
  simp

/-- The Bloch quasimode residual is uniformly bounded: `‖(2 cos φ - H₀) u_N‖² ≤ 64`. -/
theorem sq_norm_resolventArg_blochWindow_le (α θ φ : ℝ) (N : ℕ) :
    ‖(algebraMap ℂ (EllTwo →L[ℂ] EllTwo) ((2 * Real.cos φ : ℝ) : ℂ) -
        almostMathieuCLM α 0 θ) (blochWindow φ N)‖ ^ 2 ≤ 64 := by
  set z : ℂ := ((2 * Real.cos φ : ℝ) : ℂ) with hz
  set r : EllTwo := (algebraMap ℂ (EllTwo →L[ℂ] EllTwo) z - almostMathieuCLM α 0 θ)
    (blochWindow φ N) with hr
  let S : Finset ℤ := {-(N : ℤ) - 1, -(N : ℤ), (N : ℤ), (N : ℤ) + 1}
  have hznorm : ‖z‖ ≤ 2 := by
    rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
    nlinarith [Real.abs_cos_le_one φ]
  have hbound : ∀ n, ‖r n‖ ≤ 4 := fun n => by
    rw [hr, resolventArg_apply]
    have ha := norm_sub_le (z * blochWindow φ N n)
      (blochWindow φ N (n + 1) + blochWindow φ N (n - 1))
    have hb := norm_add_le (blochWindow φ N (n + 1)) (blochWindow φ N (n - 1))
    have hc : ‖z‖ * ‖blochWindow φ N n‖ ≤ 2 * 1 :=
      mul_le_mul hznorm (norm_blochWindowFun_le φ N n) (norm_nonneg _) (by norm_num)
    rw [norm_mul] at ha
    have h1 := norm_blochWindowFun_le φ N (n + 1)
    have h2 := norm_blochWindowFun_le φ N (n - 1)
    rw [← blochWindow_apply] at h1 h2
    linarith
  have hzero : ∀ n ∉ S, r n = 0 := fun n hn => by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hn
    rw [hr, resolventArg_apply, blochWindow_apply, blochWindow_apply, blochWindow_apply]
    simp only [blochWindowFun, Finset.mem_Icc]
    split_ifs
    all_goals try (exfalso; omega)
    all_goals try simp only [mul_zero, add_zero, sub_self]
    rw [blochPhase_add_one_add_sub_one, hz]
    ring
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  have h := lp.norm_rpow_eq_tsum hpos r
  simp only [h2, Real.rpow_two] at h
  rw [h, tsum_eq_sum (s := S) fun n hn => by simp [hzero n hn]]
  calc
    ∑ n ∈ S, ‖r n‖ ^ 2 ≤ ∑ _n ∈ S, (4 : ℝ) ^ 2 :=
      Finset.sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (hbound n) 2
    _ = (S.card : ℝ) * 16 := by rw [Finset.sum_const, nsmul_eq_mul]; norm_num
    _ ≤ 4 * 16 := by
      gcongr
      exact_mod_cast Finset.card_le_four
    _ = 64 := by norm_num

/-- **Bloch quasimodes.** Every `2 cos φ` lies in the spectrum of the free Laplacian
`H_{α, 0, θ}`. -/
theorem two_cos_mem_spectrum_almostMathieuCLM_zero (α θ φ : ℝ) :
    ((2 * Real.cos φ : ℝ) : ℂ) ∈ spectrum ℂ (almostMathieuCLM α 0 θ) := by
  by_contra hnot
  rw [spectrum.mem_iff, not_not] at hnot
  obtain ⟨U, hU⟩ := hnot
  have key : ∀ N : ℕ, (2 * N + 1 : ℝ) ≤ ‖(↑U⁻¹ : EllTwo →L[ℂ] EllTwo)‖ ^ 2 * 64 := by
    intro N
    have hinv : (↑U⁻¹ : EllTwo →L[ℂ] EllTwo) ((U : EllTwo →L[ℂ] EllTwo) (blochWindow φ N)) =
        blochWindow φ N := by
      rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
    have hle : ‖blochWindow φ N‖ ≤
        ‖(↑U⁻¹ : EllTwo →L[ℂ] EllTwo)‖ * ‖(U : EllTwo →L[ℂ] EllTwo) (blochWindow φ N)‖ := by
      calc
        ‖blochWindow φ N‖ =
            ‖(↑U⁻¹ : EllTwo →L[ℂ] EllTwo) ((U : EllTwo →L[ℂ] EllTwo) (blochWindow φ N))‖ := by
          rw [hinv]
        _ ≤ _ := ContinuousLinearMap.le_opNorm _ _
    have hres := sq_norm_resolventArg_blochWindow_le α θ φ N
    rw [← hU] at hres
    rw [← sq_norm_blochWindow φ N]
    calc
      ‖blochWindow φ N‖ ^ 2 ≤
          (‖(↑U⁻¹ : EllTwo →L[ℂ] EllTwo)‖ *
            ‖(U : EllTwo →L[ℂ] EllTwo) (blochWindow φ N)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = ‖(↑U⁻¹ : EllTwo →L[ℂ] EllTwo)‖ ^ 2 *
            ‖(U : EllTwo →L[ℂ] EllTwo) (blochWindow φ N)‖ ^ 2 := mul_pow _ _ _
      _ ≤ ‖(↑U⁻¹ : EllTwo →L[ℂ] EllTwo)‖ ^ 2 * 64 :=
        mul_le_mul_of_nonneg_left hres (sq_nonneg _)
  obtain ⟨N, hN⟩ := exists_nat_gt (‖(↑U⁻¹ : EllTwo →L[ℂ] EllTwo)‖ ^ 2 * 64)
  linarith [key N, hN]

/-- **Spectrum of the free discrete Laplacian.** `σ(H_{α, 0, θ}) = [-2, 2]`. -/
theorem spectrum_almostMathieuCLM_zero (α θ : ℝ) :
    spectrum ℂ (almostMathieuCLM α 0 θ) = (fun x : ℝ => (x : ℂ)) '' Set.Icc (-2 : ℝ) 2 := by
  ext z
  constructor
  · intro hz
    have him := im_eq_zero_of_mem_spectrum_almostMathieuCLM hz
    have hnorm := norm_le_of_mem_spectrum_almostMathieuCLM hz
    simp only [abs_zero, mul_zero, add_zero] at hnorm
    have hzre : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [him])
    rw [hzre, Complex.norm_real, Real.norm_eq_abs] at hnorm
    exact ⟨z.re, abs_le.mp hnorm, hzre.symm⟩
  · rintro ⟨x, hx, rfl⟩
    have hcos : 2 * Real.cos (Real.arccos (x / 2)) = x := by
      rw [Real.cos_arccos (x := x / 2) (by linarith [hx.1]) (by linarith [hx.2])]
      ring
    have hmem := two_cos_mem_spectrum_almostMathieuCLM_zero α θ (Real.arccos (x / 2))
    rw [hcos] at hmem
    exact hmem

end FreeLaplacian

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
