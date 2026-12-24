/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Difference-equation cutoffs for the almost Mathieu operator

For a solution `u : ℤ → ℂ` of the almost Mathieu difference equation
`u(n + 1) + u(n - 1) + V_{α, λ, θ}(n) u(n) = E u(n)`, the finite-box cutoff
`boxTrunc N u = 𝟙_{[-N, N]} u ∈ ℓ²(ℤ, ℂ)` is an approximate eigenvector of `H_{α, λ, θ}` whose
residual `(H - E) (boxTrunc N u)` lives on the four boundary sites `±N`, `±(N + 1)`.

## Main results

* `boxTrunc`, `boxTrunc_apply`, `norm_sq_boxTrunc_eq` : the finite-box cutoff and its norm.
* `almostMathieuCLM_sub_smul_apply` : pointwise formula for `(H - E • 1) v`.
* `almostMathieuCLM_sub_smul_boxTrunc_eq_zero` : the residual vanishes off the boundary.
* `norm_sq_almostMathieuCLM_sub_smul_boxTrunc_le` : boundary-only residual bound.
* `mem_spectrum_almostMathieuCLM_of_small_boundary_ratio` : Weyl-type criterion.
* `mem_spectrum_almostMathieuCLM_of_summable` : `ℓ²` solutions give eigenvalues.
* `mem_spectrum_almostMathieuCLM_of_bounded_solution` : bounded nonzero solutions give spectrum.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

open scoped ENNReal

/-- **Finite-box cutoff.** The restriction of `u : ℤ → ℂ` to `[-N, N]`, as an element of
`ℓ²(ℤ, ℂ)`. -/
noncomputable def boxTrunc (N : ℕ) (u : ℤ → ℂ) : EllTwo :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) N, lp.single 2 n (u n)

theorem boxTrunc_apply (N : ℕ) (u : ℤ → ℂ) (n : ℤ) :
    boxTrunc N u n = if -(N : ℤ) ≤ n ∧ n ≤ N then u n else 0 := by
  simp only [boxTrunc, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_single, Finset.sum_pi_single,
    Finset.mem_Icc]

theorem norm_sq_boxTrunc_eq (N : ℕ) (u : ℤ → ℂ) :
    ‖boxTrunc N u‖ ^ 2 = ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖u n‖ ^ 2 := by
  have h := lp.norm_sum_single (p := 2) (by simp) u (Finset.Icc (-(N : ℤ)) N)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  exact h

/-- Pointwise formula for `(H_{α, λ, θ} - E • 1) v`. -/
theorem almostMathieuCLM_sub_smul_apply (α coupling θ E : ℝ) (v : EllTwo) (n : ℤ) :
    ((almostMathieuCLM α coupling θ - (E : ℂ) • 1) v) n =
      v (n + 1) + v (n - 1) +
        ((almostMathieuPotential α coupling θ n : ℂ) - (E : ℂ)) * v n := by
  simp only [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, almostMathieuCLM_apply, almostMathieuPotential]
  ring

/-- Indicator of the box `[-N, N]`. -/
private noncomputable def boxInd (N : ℕ) (m : ℤ) : ℂ :=
  if -(N : ℤ) ≤ m ∧ m ≤ N then 1 else 0

private theorem boxInd_add_one {N : ℕ} {n : ℤ} (h₁ : n ≠ -(N : ℤ) - 1) (h₂ : n ≠ N) :
    boxInd N (n + 1) = boxInd N n := by
  simp only [boxInd]
  split_ifs <;> first | rfl | omega

private theorem boxInd_sub_one {N : ℕ} {n : ℤ} (h₁ : n ≠ -(N : ℤ)) (h₂ : n ≠ N + 1) :
    boxInd N (n - 1) = boxInd N n := by
  simp only [boxInd]
  split_ifs <;> first | rfl | omega

/-- Under the difference equation, the residual of the cutoff is a jump term of the indicator. -/
private theorem almostMathieuCLM_sub_smul_boxTrunc_apply {α coupling θ E : ℝ} {u : ℤ → ℂ}
    (hrec : ∀ n : ℤ, u (n + 1) + u (n - 1) + (almostMathieuPotential α coupling θ n : ℂ) * u n =
      (E : ℂ) * u n) (N : ℕ) (n : ℤ) :
    ((almostMathieuCLM α coupling θ - (E : ℂ) • 1) (boxTrunc N u)) n =
      (boxInd N (n + 1) - boxInd N n) * u (n + 1) +
        (boxInd N (n - 1) - boxInd N n) * u (n - 1) := by
  have hv : ∀ m, boxTrunc N u m = boxInd N m * u m := fun m => by
    rw [boxTrunc_apply, boxInd]
    split_ifs <;> simp
  rw [almostMathieuCLM_sub_smul_apply, hv, hv, hv]
  linear_combination boxInd N n * hrec n

/-- **Boundary-only residual.** The residual `(H - E • 1) (boxTrunc N u)` of a solution of the
difference equation vanishes off the four sites `-N - 1`, `-N`, `N`, `N + 1`. -/
theorem almostMathieuCLM_sub_smul_boxTrunc_eq_zero {α coupling θ E : ℝ} {u : ℤ → ℂ}
    (hrec : ∀ n : ℤ, u (n + 1) + u (n - 1) + (almostMathieuPotential α coupling θ n : ℂ) * u n =
      (E : ℂ) * u n) (N : ℕ) (n : ℤ)
    (hn : n ∉ ({-(N : ℤ) - 1, -(N : ℤ), (N : ℤ), (N : ℤ) + 1} : Finset ℤ)) :
    ((almostMathieuCLM α coupling θ - (E : ℂ) • 1) (boxTrunc N u)) n = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  rw [almostMathieuCLM_sub_smul_boxTrunc_apply hrec, boxInd_add_one hn.1 hn.2.2.1,
    boxInd_sub_one hn.2.1 hn.2.2.2]
  ring

/-- **Boundary residual bound.** For a solution `u` of the difference equation, the cutoff
residual is controlled by the four boundary values of `u`. -/
theorem norm_sq_almostMathieuCLM_sub_smul_boxTrunc_le {α coupling θ E : ℝ} {u : ℤ → ℂ}
    (hrec : ∀ n : ℤ, u (n + 1) + u (n - 1) + (almostMathieuPotential α coupling θ n : ℂ) * u n =
      (E : ℂ) * u n) (N : ℕ) :
    ‖(almostMathieuCLM α coupling θ - (E : ℂ) • 1) (boxTrunc N u)‖ ^ 2 ≤
      2 * (‖u (N + 1)‖ ^ 2 + ‖u N‖ ^ 2 + ‖u (-N)‖ ^ 2 + ‖u (-N - 1)‖ ^ 2) := by
  set W := (almostMathieuCLM α coupling θ - (E : ℂ) • 1) (boxTrunc N u) with hW
  set S : Finset ℤ := {-(N : ℤ) - 1, -(N : ℤ), (N : ℤ), (N : ℤ) + 1}
  have hnorm : ‖W‖ ^ 2 = ∑ n ∈ S, ‖W n‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by simp) W
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    rw [h, tsum_eq_sum fun n hn => ?_]
    rw [hW, almostMathieuCLM_sub_smul_boxTrunc_eq_zero hrec N n hn, norm_zero]
    norm_num
  have h1 : ∀ m, -(N : ℤ) ≤ m → m ≤ N → boxInd N m = 1 := fun m h h' => by
    rw [boxInd]; split_ifs <;> first | rfl | omega
  have h0 : ∀ m, (m < -(N : ℤ) ∨ (N : ℤ) < m) → boxInd N m = 0 := fun m h => by
    rw [boxInd]; split_ifs <;> first | rfl | omega
  have ha : ∑ n ∈ S, ‖(boxInd N (n + 1) - boxInd N n) * u (n + 1)‖ ^ 2 =
      ‖u (-N)‖ ^ 2 + ‖u (N + 1)‖ ^ 2 := by
    rw [Finset.sum_eq_add (-(N : ℤ) - 1) N (by omega)
      (fun c _ hc => by rw [boxInd_add_one hc.1 hc.2, sub_self, zero_mul, norm_zero]; norm_num)
      (fun h => absurd (by simp [S]) h) (fun h => absurd (by simp [S]) h),
      sub_add_cancel, h1 _ le_rfl (by omega), h0 (-N - 1) (by omega), h1 N (by omega) le_rfl,
      h0 (N + 1) (by omega)]
    simp
  have hb : ∑ n ∈ S, ‖(boxInd N (n - 1) - boxInd N n) * u (n - 1)‖ ^ 2 =
      ‖u (-N - 1)‖ ^ 2 + ‖u N‖ ^ 2 := by
    rw [Finset.sum_eq_add (-(N : ℤ)) (N + 1) (by omega)
      (fun c _ hc => by rw [boxInd_sub_one hc.1 hc.2, sub_self, zero_mul, norm_zero]; norm_num)
      (fun h => absurd (by simp [S]) h) (fun h => absurd (by simp [S]) h),
      add_sub_cancel_right, h1 _ le_rfl (by omega), h0 (-N - 1) (by omega),
      h1 N (by omega) le_rfl, h0 (N + 1) (by omega)]
    simp
  have hpt : ∀ n, ‖W n‖ ^ 2 ≤ 2 * ‖(boxInd N (n + 1) - boxInd N n) * u (n + 1)‖ ^ 2 +
      2 * ‖(boxInd N (n - 1) - boxInd N n) * u (n - 1)‖ ^ 2 := fun n => by
    rw [hW, almostMathieuCLM_sub_smul_boxTrunc_apply hrec]
    nlinarith [norm_add_le ((boxInd N (n + 1) - boxInd N n) * u (n + 1))
      ((boxInd N (n - 1) - boxInd N n) * u (n - 1)), norm_nonneg ((boxInd N (n + 1) -
        boxInd N n) * u (n + 1) + (boxInd N (n - 1) - boxInd N n) * u (n - 1)),
      sq_nonneg (‖(boxInd N (n + 1) - boxInd N n) * u (n + 1)‖ -
        ‖(boxInd N (n - 1) - boxInd N n) * u (n - 1)‖)]
  rw [hnorm]
  refine (Finset.sum_le_sum fun n _ => hpt n).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ha, hb]
  linarith

/-- If `z ∉ σ(T)`, then `T - z • 1` is bounded below. -/
private theorem exists_norm_le_of_notMem_spectrum {z : ℂ} {T : EllTwo →L[ℂ] EllTwo}
    (h : z ∉ spectrum ℂ T) : ∃ C : ℝ, ∀ v : EllTwo, ‖v‖ ≤ C * ‖(T - z • 1) v‖ := by
  rw [spectrum.mem_iff, not_not] at h
  refine ⟨‖(↑h.unit⁻¹ : EllTwo →L[ℂ] EllTwo)‖, fun v => ?_⟩
  have hU : (h.unit : EllTwo →L[ℂ] EllTwo) = -(T - z • 1) := by
    rw [IsUnit.unit_spec, Algebra.algebraMap_eq_smul_one, neg_sub]
  calc ‖v‖ = ‖(↑h.unit⁻¹ : EllTwo →L[ℂ] EllTwo) ((h.unit : EllTwo →L[ℂ] EllTwo) v)‖ := by
        rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
    _ ≤ ‖(↑h.unit⁻¹ : EllTwo →L[ℂ] EllTwo)‖ * ‖(h.unit : EllTwo →L[ℂ] EllTwo) v‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = _ := by rw [hU, neg_apply, norm_neg]

/-- **Weyl-type criterion.** If the cutoffs of `u` have arbitrarily small relative residual, then
`E` lies in the spectrum of `H_{α, λ, θ}`. -/
theorem mem_spectrum_almostMathieuCLM_of_small_boundary_ratio {α coupling θ E : ℝ} {u : ℤ → ℂ}
    (h : ∀ ε > 0, ∃ N : ℕ, 0 < ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖u n‖ ^ 2 ∧
      ‖(almostMathieuCLM α coupling θ - (E : ℂ) • 1) (boxTrunc N u)‖ ^ 2 ≤
        ε * ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖u n‖ ^ 2) :
    (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM α coupling θ) := by
  by_contra hE
  obtain ⟨C, hC⟩ := exists_norm_le_of_notMem_spectrum hE
  obtain ⟨N, hpos, hle⟩ := h (1 / (C ^ 2 + 1)) (by positivity)
  rw [← norm_sq_boxTrunc_eq] at hpos hle
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hC (boxTrunc N u)) 2
  rw [mul_pow] at h1
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hle
  nlinarith [mul_le_mul_of_nonneg_left hle (sq_nonneg C),
    mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ C ^ 2 + 1)]

/-- **`ℓ²` solutions are eigenvectors.** A nonzero square-summable solution of the difference
equation at energy `E` forces `E ∈ σ(H_{α, λ, θ})`. -/
theorem mem_spectrum_almostMathieuCLM_of_summable {α coupling θ E : ℝ} {u : ℤ → ℂ}
    (hrec : ∀ n : ℤ, u (n + 1) + u (n - 1) + (almostMathieuPotential α coupling θ n : ℂ) * u n =
      (E : ℂ) * u n) (hsum : Summable (fun n : ℤ => ‖u n‖ ^ 2)) (hne : ∃ n₀, u n₀ ≠ 0) :
    (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM α coupling θ) := by
  by_contra hE
  obtain ⟨C, hC⟩ := exists_norm_le_of_notMem_spectrum hE
  obtain ⟨n₀, hn₀⟩ := hne
  let v : EllTwo := ⟨u, memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two])⟩
  have hv : (almostMathieuCLM α coupling θ - (E : ℂ) • 1) v = 0 := by
    apply lp.ext
    funext n
    rw [almostMathieuCLM_sub_smul_apply, lp.coeFn_zero, Pi.zero_apply]
    change u (n + 1) + u (n - 1) + _ * u n = 0
    linear_combination hrec n
  have hv0 := hC v
  rw [hv, norm_zero, mul_zero, norm_le_zero_iff] at hv0
  exact hn₀ (congrArg (fun w : EllTwo => w n₀) hv0)

/-- **Bounded solutions lie in the spectrum.** A nonzero bounded solution of the difference
equation at energy `E` forces `E ∈ σ(H_{α, λ, θ})`. -/
theorem mem_spectrum_almostMathieuCLM_of_bounded_solution {α coupling θ E : ℝ} {u : ℤ → ℂ}
    (hrec : ∀ n : ℤ, u (n + 1) + u (n - 1) + (almostMathieuPotential α coupling θ n : ℂ) * u n =
      (E : ℂ) * u n) (hB : ∃ B : ℝ, ∀ n : ℤ, ‖u n‖ ≤ B) (hne : ∃ n₀ : ℤ, u n₀ ≠ 0) :
    (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM α coupling θ) := by
  by_cases hsum : Summable (fun n : ℤ => ‖u n‖ ^ 2)
  · exact mem_spectrum_almostMathieuCLM_of_summable hrec hsum hne
  obtain ⟨B, hB⟩ := hB
  have hB2 : ∀ n, ‖u n‖ ^ 2 ≤ B ^ 2 := fun n => pow_le_pow_left₀ (norm_nonneg _) (hB n) 2
  refine mem_spectrum_almostMathieuCLM_of_small_boundary_ratio (u := u) fun ε hε => ?_
  obtain ⟨s, hs⟩ : ∃ s : Finset ℤ, 8 * B ^ 2 / ε < ∑ n ∈ s, ‖u n‖ ^ 2 := by
    by_contra hcon
    simp only [not_exists, not_lt] at hcon
    exact hsum (summable_of_sum_le (fun n => sq_nonneg _) hcon)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = s.sup Int.natAbs := ⟨_, rfl⟩
  have hsub : s ⊆ Finset.Icc (-(N : ℤ)) N := fun n hn => by
    have := Finset.le_sup (f := Int.natAbs) hn
    rw [Finset.mem_Icc]
    omega
  have hlt := hs.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _)
  refine ⟨N, (div_nonneg (by positivity) hε.le).trans_lt hlt, ?_⟩
  rw [div_lt_iff₀ hε] at hlt
  have := norm_sq_almostMathieuCLM_sub_smul_boxTrunc_le hrec N
  linarith [hB2 (N + 1), hB2 N, hB2 (-N), hB2 (-N - 1)]

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
