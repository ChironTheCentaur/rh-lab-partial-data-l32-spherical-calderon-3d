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
import Mathlib.Tactic.Ring

/-!
# Wronskian and simplicity of eigenvalues for the almost Mathieu operator

For a second-order difference equation `u(n + 1) + u(n - 1) + V(n) u(n) = z u(n)` on `ℤ`, the
discrete Wronskian `W(u, v)(n) = u(n + 1) v(n) - u(n) v(n + 1)` of two solutions is constant in
`n`. For `ℓ²` eigenvectors of the almost Mathieu operator `H_{α, λ, θ}` the Wronskian tends to
`0` at `+∞`, so it vanishes identically. Together with unique continuation of the difference
equation this shows that every eigenvalue of `H_{α, λ, θ}` is simple. Complex conjugation then
gives a real-valued eigenvector for every real eigenvalue.

## Main results

* `wronskian` : the discrete Wronskian of two sequences on `ℤ`.
* `almostMathieu_eigen_iff` : the eigenvalue equation `H u = z u` in coordinates.
* `wronskian_const` : the Wronskian of two solutions of a difference equation is constant.
* `tendsto_zero_of_ellTwo` : every `u ∈ ℓ²(ℤ, ℂ)` tends to `0` at `+∞`.
* `wronskian_eq_zero_of_eigen` : the Wronskian of two `ℓ²` eigenvectors vanishes.
* `eq_zero_of_differenceEq_eq_zero` : unique continuation for the difference equation.
* `eigen_eq_smul_of_eigen` : every eigenvalue of `H_{α, λ, θ}` is simple.
* `exists_real_eigen_of_eigen` : every real eigenvalue has a real-valued eigenvector.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

open Filter Topology
open scoped _root_.lp ENNReal

section Wronskian

/-- The discrete Wronskian `W(u, v)(n) = u(n + 1) v(n) - u(n) v(n + 1)` of two sequences. -/
def wronskian (u v : ℤ → ℂ) (n : ℤ) : ℂ := u (n + 1) * v n - u n * v (n + 1)

/-- The eigenvalue equation `H_{α, λ, θ} u = z u` written in coordinates. -/
theorem almostMathieu_eigen_iff (α coupling θ : ℝ) (z : ℂ) (u : EllTwo) :
    almostMathieuCLM α coupling θ u = z • u ↔
      ∀ n : ℤ, u (n + 1) + u (n - 1) + (almostMathieuPotential α coupling θ n : ℂ) * u n =
        z * u n := by
  constructor
  · intro h n
    have hn : almostMathieuCLM α coupling θ u n = (z • u) n := by rw [h]
    rw [almostMathieuCLM_apply] at hn
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hn
    exact hn
  · intro h
    ext n
    rw [almostMathieuCLM_apply]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    exact h n

/-- One step of Wronskian constancy for two solutions of the same difference equation. -/
theorem wronskian_step {V : ℤ → ℂ} {z : ℂ} {u v : ℤ → ℂ}
    (hu : ∀ n, u (n + 1) + u (n - 1) + V n * u n = z * u n)
    (hv : ∀ n, v (n + 1) + v (n - 1) + V n * v n = z * v n) (n : ℤ) :
    wronskian u v (n + 1) = wronskian u v n := by
  have hu' := hu (n + 1)
  have hv' := hv (n + 1)
  rw [add_sub_cancel_right] at hu' hv'
  unfold wronskian
  linear_combination v (n + 1) * hu' - u (n + 1) * hv'

/-- **Wronskian constancy.** The Wronskian of two solutions of the same second-order difference
equation `w(n + 1) + w(n - 1) + V(n) w(n) = z w(n)` is independent of `n`. -/
theorem wronskian_const {V : ℤ → ℂ} {z : ℂ} {u v : ℤ → ℂ}
    (hu : ∀ n, u (n + 1) + u (n - 1) + V n * u n = z * u n)
    (hv : ∀ n, v (n + 1) + v (n - 1) + V n * v n = z * v n) :
    ∀ n : ℤ, wronskian u v n = wronskian u v 0 := by
  intro n
  induction n using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [wronskian_step hu hv, ih]
  | pred k ih => rw [← wronskian_step hu hv (-(k : ℤ) - 1), sub_add_cancel, ih]

end Wronskian

section Decay

/-- Every `u ∈ ℓ²(ℤ, ℂ)` tends to `0` along the nonnegative integers. -/
theorem tendsto_zero_of_ellTwo (u : EllTwo) :
    Tendsto (fun n : ℕ => u n) atTop (𝓝 0) := by
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  have hs := (lp.memℓp u).summable hpos
  simp only [h2, Real.rpow_two] at hs
  have hs' : Summable (fun n : ℕ => ‖u n‖ ^ 2) := hs.comp_injective Nat.cast_injective
  have hsq : Tendsto (fun n : ℕ => ‖u n‖ ^ 2) atTop (𝓝 0) := hs'.tendsto_atTop_zero
  have hsqrt := hsq.sqrt
  rw [Real.sqrt_zero] at hsqrt
  have hnorm : Tendsto (fun n : ℕ => ‖u n‖) atTop (𝓝 0) :=
    hsqrt.congr fun n => Real.sqrt_sq (norm_nonneg _)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- The Wronskian of two `ℓ²` eigenvectors of `H_{α, λ, θ}` with the same eigenvalue vanishes
identically. -/
theorem wronskian_eq_zero_of_eigen {α coupling θ : ℝ} {z : ℂ} {u v : EllTwo}
    (hu : almostMathieuCLM α coupling θ u = z • u)
    (hv : almostMathieuCLM α coupling θ v = z • v) :
    ∀ n : ℤ, wronskian u v n = 0 := by
  have hu' := (almostMathieu_eigen_iff α coupling θ z u).mp hu
  have hv' := (almostMathieu_eigen_iff α coupling θ z v).mp hv
  have hconst := wronskian_const hu' hv'
  have hu1 := tendsto_zero_of_ellTwo u
  have hv1 := tendsto_zero_of_ellTwo v
  have hshift : ∀ w : EllTwo, Tendsto (fun m : ℕ => w ((m : ℤ) + 1)) atTop (𝓝 0) := by
    intro w
    refine ((tendsto_zero_of_ellTwo w).comp (tendsto_add_atTop_nat 1)).congr fun m => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  have ht : Tendsto (fun m : ℕ => wronskian u v m) atTop (𝓝 0) := by
    have h := ((hshift u).mul hv1).sub (hu1.mul (hshift v))
    rw [mul_zero, sub_zero] at h
    exact h
  have hc : Tendsto (fun m : ℕ => wronskian u v m) atTop (𝓝 (wronskian u v 0)) := by
    have hfun : (fun m : ℕ => wronskian u v m) = fun _ => wronskian u v 0 :=
      funext fun m => hconst m
    rw [hfun]
    exact tendsto_const_nhds
  have h0 : wronskian u v 0 = 0 := tendsto_nhds_unique hc ht
  intro n
  rw [hconst n, h0]

end Decay

section Simplicity

/-- **Unique continuation.** A solution of `w(n + 1) + w(n - 1) + V(n) w(n) = z w(n)` that
vanishes at two consecutive sites vanishes identically. -/
theorem eq_zero_of_differenceEq_eq_zero {V : ℤ → ℂ} {z : ℂ} {w : ℤ → ℂ}
    (hw : ∀ n, w (n + 1) + w (n - 1) + V n * w n = z * w n) {k : ℤ}
    (hk : w k = 0 ∧ w (k + 1) = 0) : ∀ n : ℤ, w n = 0 := by
  obtain ⟨hk0, hk1⟩ := hk
  have hfwd : ∀ m : ℕ, w (k + m) = 0 ∧ w (k + m + 1) = 0 := by
    intro m
    induction m with
    | zero => simpa only [Nat.cast_zero, add_zero] using And.intro hk0 hk1
    | succ m ih =>
      have h := hw (k + m + 1)
      rw [add_sub_cancel_right, ih.1, ih.2] at h
      have hcast : k + ((m + 1 : ℕ) : ℤ) = k + m + 1 := by push_cast; ring
      rw [hcast]
      exact ⟨ih.2, by linear_combination h⟩
  have hbwd : ∀ m : ℕ, w (k - m) = 0 ∧ w (k - m + 1) = 0 := by
    intro m
    induction m with
    | zero => simpa only [Nat.cast_zero, sub_zero] using And.intro hk0 hk1
    | succ m ih =>
      have h := hw (k - m)
      rw [ih.1, ih.2] at h
      have hcast : k - ((m + 1 : ℕ) : ℤ) = k - m - 1 := by push_cast; ring
      rw [hcast, sub_add_cancel]
      exact ⟨by linear_combination h, ih.1⟩
  intro n
  rcases (show k ≤ n ∨ n < k by omega) with h | h
  · have hn : k + ((n - k).toNat : ℤ) = n := by
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have h' := (hfwd (n - k).toNat).1
    rwa [hn] at h'
  · have hn : k - ((k - n).toNat : ℤ) = n := by
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    have h' := (hbwd (k - n).toNat).1
    rwa [hn] at h'

/-- **Simplicity of eigenvalues.** Every eigenvalue of the almost Mathieu operator
`H_{α, λ, θ}` on `ℓ²(ℤ, ℂ)` is simple: two eigenvectors with the same eigenvalue are
proportional. -/
theorem eigen_eq_smul_of_eigen {α coupling θ : ℝ} {z : ℂ} {u v : EllTwo}
    (hu : almostMathieuCLM α coupling θ u = z • u)
    (hv : almostMathieuCLM α coupling θ v = z • v) (hv0 : v ≠ 0) :
    ∃ c : ℂ, u = c • v := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, v k ≠ 0 := by
    by_contra hcon
    apply hv0
    ext n
    by_contra hn
    exact hcon ⟨n, by simpa using hn⟩
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = u k / v k := ⟨_, rfl⟩
  have hHw : almostMathieuCLM α coupling θ (u - c • v) = z • (u - c • v) := by
    rw [map_sub, map_smul, hu, hv, smul_sub, smul_comm z c v]
  have hrec := (almostMathieu_eigen_iff α coupling θ z (u - c • v)).mp hHw
  have hW := wronskian_eq_zero_of_eigen hHw hv k
  have hpt : ∀ n, (u - c • v) n = u n - c * v n := fun n => by
    simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hinv : v k * (v k)⁻¹ = 1 := mul_inv_cancel₀ hk
  have hwk : (u - c • v) k = 0 := by
    rw [hpt, hc]
    linear_combination -(u k) * hinv
  have hwk1 : (u - c • v) (k + 1) = 0 := by
    unfold wronskian at hW
    rw [hwk, zero_mul, sub_zero] at hW
    exact (mul_eq_zero.mp hW).resolve_right hk
  have hzero := eq_zero_of_differenceEq_eq_zero hrec ⟨hwk, hwk1⟩
  refine ⟨c, ?_⟩
  rw [← sub_eq_zero]
  ext n
  simpa using hzero n

end Simplicity

section RealEigenvectors

/-- Pointwise complex conjugate of an element of `ℓ²(ℤ, ℂ)`. -/
noncomputable def conjEllTwo (u : EllTwo) : EllTwo :=
  ⟨fun n => star (u n), (lp.memℓp u).star_mem⟩

@[simp] theorem conjEllTwo_apply (u : EllTwo) (n : ℤ) : conjEllTwo u n = star (u n) := rfl

private theorem star_ofReal_eq (r : ℝ) : star (r : ℂ) = r := Complex.conj_ofReal r

private theorem star_re_eq (z : ℂ) : (star z).re = z.re := Complex.conj_re z

private theorem star_im_eq (z : ℂ) : (star z).im = -z.im := Complex.conj_im z

/-- For a real eigenvalue `E`, the complex conjugate of an eigenvector of `H_{α, λ, θ}` is again
an eigenvector with eigenvalue `E`. -/
theorem almostMathieuCLM_conjEllTwo_eigen {α coupling θ E : ℝ} {u : EllTwo}
    (hu : almostMathieuCLM α coupling θ u = (E : ℂ) • u) :
    almostMathieuCLM α coupling θ (conjEllTwo u) = (E : ℂ) • conjEllTwo u := by
  rw [almostMathieu_eigen_iff] at hu ⊢
  intro n
  have h := congrArg star (hu n)
  simp only [star_add, star_mul', star_ofReal_eq] at h
  simpa only [conjEllTwo_apply] using h

/-- **Real eigenvectors.** Every real eigenvalue `E` of the almost Mathieu operator has a
real-valued eigenvector. -/
theorem exists_real_eigen_of_eigen {α coupling θ E : ℝ} {u : EllTwo} (hu0 : u ≠ 0)
    (hu : almostMathieuCLM α coupling θ u = (E : ℂ) • u) :
    ∃ w : EllTwo, w ≠ 0 ∧ (∀ n : ℤ, (w n).im = 0) ∧
      almostMathieuCLM α coupling θ w = (E : ℂ) • w := by
  have hc := almostMathieuCLM_conjEllTwo_eigen hu
  by_cases hre : u + conjEllTwo u = 0
  · refine ⟨Complex.I • u, smul_ne_zero Complex.I_ne_zero hu0, fun n => ?_, ?_⟩
    · have h := congrArg (fun x : EllTwo => (x n).re) hre
      simp only [lp.coeFn_add, Pi.add_apply, conjEllTwo_apply, Complex.add_re, star_re_eq,
        lp.coeFn_zero, Pi.zero_apply, Complex.zero_re] at h
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Complex.mul_im, Complex.I_re,
        Complex.I_im, zero_mul, one_mul, zero_add]
      linarith
    · rw [map_smul, hu]
      exact smul_comm _ _ _
  · refine ⟨u + conjEllTwo u, hre, fun n => ?_, ?_⟩
    · simp only [lp.coeFn_add, Pi.add_apply, conjEllTwo_apply, Complex.add_im, star_im_eq]
      ring
    · rw [map_add, hu, hc, smul_add]

end RealEigenvectors

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
