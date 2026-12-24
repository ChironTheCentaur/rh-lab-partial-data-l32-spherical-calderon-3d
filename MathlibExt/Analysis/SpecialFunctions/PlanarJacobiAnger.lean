/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# The planar Jacobi–Anger expansion at complex angles

For all complex `z` and `w`,
`exp (i z cos w) = ∑_{n ∈ ℤ} c_n(z) exp (i n w)`,
with the explicit coefficients
`c_n(z) = ∑_{b ≥ 0} (iz/2)^{2b + |n|} / ((b + n⁺)! (b + n⁻)!)`
(`= iⁿ Jₙ(z)`, Bessel's series; the identification with `Complex.besselJ` is not needed here)
and the elementary decay bound `‖c_n(z)‖ ≤ (‖z‖/2)^{|n|} / |n|! · exp (‖z‖² / 4)`.

The angle `w` may be complex. This is the case used for complex geometrical optics waves: an
admissible `ζ ∈ ℂ³` with `ζ · ζ = k²` has `Re ζ ⊥ Im ζ`, so `exp (i ζ · x)` is a planar wave
`exp (i k r cos (ψ - iτ))` at the complex angle `iτ` in the real plane spanned by `Re ζ` and
`Im ζ`. No spherical harmonics, Legendre polynomials or Bessel function theory are used.

## Main results

1. `jaCoeff z n`: the coefficient `c_n(z)`, as an explicit power series in `iz/2`.
2. `hasSum_jacobiAnger`: `HasSum (fun n : ℤ ↦ c_n(z) exp (n w i)) (exp (i z cos w))` for every
   `z w : ℂ`; the double series is absolutely convergent.
3. `norm_jaCoeff_le`: `‖c_n(z)‖ ≤ (‖z‖/2)^{|n|} / |n|! · exp (‖z‖²/4)`.
4. `summable_norm_jaCoeff_mul_exp`: `∑_n ‖c_n(z)‖ exp (|n| τ) < ∞` for every real `τ`, so the
   expansion converges absolutely at every complex angle, uniformly in `|Im w| ≤ τ`.
5. `jacobiAnger_eq_tsum`: the expansion as a `tsum` identity.

## Route

`i z cos w = u e^{iw} + u e^{-iw}` with `u = iz/2`. Multiply the two exponential series
(`tsum_mul_tsum_of_summable_norm`), reindex `ℕ × ℕ ≃ ℤ × ℕ` by `(a, b) ↦ (a - b, min a b)`,
and sum fibrewise over `b`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex Nat

namespace MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAnger

/-- The exponential-series term `u ^ m / m!`. -/
def expTerm (u : ℂ) (m : ℕ) : ℂ := u ^ m / (m ! : ℂ)

/-- The planar Jacobi–Anger coefficient
`c_n(z) = ∑_{b ≥ 0} (iz/2)^{b + n⁺} / (b + n⁺)! · (iz/2)^{b + n⁻} / (b + n⁻)!`. -/
def jaCoeff (z : ℂ) (n : ℤ) : ℂ :=
  ∑' b : ℕ, expTerm (I * z / 2) (b + n.toNat) * expTerm (I * z / 2) (b + (-n).toNat)

/-- The reindexing `ℤ × ℕ ≃ ℕ × ℕ`, `(n, b) ↦ (b + n⁺, b + n⁻)`, with inverse
`(a, b) ↦ (a - b, min a b)`. -/
def diagEquiv : ℤ × ℕ ≃ ℕ × ℕ where
  toFun p := (p.2 + p.1.toNat, p.2 + (-p.1).toNat)
  invFun q := ((q.1 : ℤ) - q.2, min q.1 q.2)
  left_inv p := by
    obtain ⟨n, b⟩ := p
    simp only [Prod.mk.injEq]
    constructor <;> omega
  right_inv q := by
    obtain ⟨a, b⟩ := q
    simp only [Prod.mk.injEq]
    constructor <;> omega

theorem norm_expTerm (u : ℂ) (m : ℕ) : ‖expTerm u m‖ = ‖u‖ ^ m / m ! := by
  simp [expTerm, norm_pow]

theorem summable_norm_expTerm (u : ℂ) : Summable fun m : ℕ => ‖expTerm u m‖ := by
  simpa [norm_expTerm] using Real.summable_pow_div_factorial ‖u‖

theorem hasSum_expTerm (u : ℂ) : HasSum (expTerm u) (cexp u) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) u
  rw [← Complex.exp_eq_exp_ℂ] at h
  exact h

theorem expTerm_mul_exp (u w : ℂ) (m : ℕ) :
    expTerm (u * cexp w) m = expTerm u m * cexp (m * w) := by
  simp only [expTerm, mul_pow, Complex.exp_nat_mul]
  ring

/-- `i z cos w = u e^{iw} + u e^{-iw}` with `u = iz/2`. -/
theorem I_mul_cos (z w : ℂ) :
    I * z * Complex.cos w = I * z / 2 * cexp (w * I) + I * z / 2 * cexp (-w * I) := by
  rw [Complex.cos]
  ring

/-- The summand of the double series before reindexing. -/
def jaTerm (z w : ℂ) (q : ℕ × ℕ) : ℂ :=
  expTerm (I * z / 2) q.1 * cexp (q.1 * (w * I)) *
    (expTerm (I * z / 2) q.2 * cexp (q.2 * (-w * I)))

theorem hasSum_jaTerm (z w : ℂ) : HasSum (jaTerm z w) (cexp (I * z * Complex.cos w)) := by
  set u : ℂ := I * z / 2 with hu
  have h1 : Summable fun m : ℕ => ‖expTerm (u * cexp (w * I)) m‖ :=
    summable_norm_expTerm _
  have h2 : Summable fun m : ℕ => ‖expTerm (u * cexp (-w * I)) m‖ :=
    summable_norm_expTerm _
  have hs := summable_mul_of_summable_norm h1 h2
  have ht := tsum_mul_tsum_of_summable_norm h1 h2
  rw [(hasSum_expTerm _).tsum_eq, (hasSum_expTerm _).tsum_eq, ← Complex.exp_add,
    ← I_mul_cos] at ht
  have hfun : (fun q : ℕ × ℕ => expTerm (u * cexp (w * I)) q.1 * expTerm (u * cexp (-w * I)) q.2)
      = jaTerm z w := by
    funext q
    simp only [jaTerm, expTerm_mul_exp, hu]
  rw [hfun] at hs ht
  rw [ht]
  exact hs.hasSum

theorem jaTerm_diagEquiv (z w : ℂ) (n : ℤ) (b : ℕ) :
    jaTerm z w (diagEquiv (n, b)) =
      expTerm (I * z / 2) (b + n.toNat) * expTerm (I * z / 2) (b + (-n).toNat) *
        cexp (n * w * I) := by
  simp only [jaTerm, diagEquiv, Equiv.coe_fn_mk]
  have hn : ((b + n.toNat : ℕ) : ℂ) * (w * I) + ((b + (-n).toNat : ℕ) : ℂ) * (-w * I)
      = n * w * I := by
    have : ((b + n.toNat : ℕ) : ℤ) - ((b + (-n).toNat : ℕ) : ℤ) = n := by omega
    have hc : ((b + n.toNat : ℕ) : ℂ) - ((b + (-n).toNat : ℕ) : ℂ) = (n : ℂ) := by
      exact_mod_cast this
    linear_combination (w * I) * hc
  have := congrArg cexp hn
  rw [Complex.exp_add] at this
  linear_combination (expTerm (I * z / 2) (b + n.toNat) * expTerm (I * z / 2) (b + (-n).toNat))
    * this

/-- **Planar Jacobi–Anger expansion** at every complex angle:
`exp (i z cos w) = ∑_{n ∈ ℤ} c_n(z) exp (i n w)`. -/
theorem hasSum_jacobiAnger (z w : ℂ) :
    HasSum (fun n : ℤ => jaCoeff z n * cexp (n * w * I)) (cexp (I * z * Complex.cos w)) := by
  have h := (diagEquiv.hasSum_iff (f := jaTerm z w)).2 (hasSum_jaTerm z w)
  have hsum : Summable (jaTerm z w ∘ diagEquiv) := h.summable
  refine h.prod_fiberwise fun n => ?_
  have hf : Summable fun b : ℕ => (jaTerm z w ∘ diagEquiv) (n, b) := hsum.prod_factor n
  have heq : (fun b : ℕ => (jaTerm z w ∘ diagEquiv) (n, b)) = fun b : ℕ =>
      expTerm (I * z / 2) (b + n.toNat) * expTerm (I * z / 2) (b + (-n).toNat) *
        cexp (n * w * I) := by
    funext b
    exact jaTerm_diagEquiv z w n b
  rw [heq] at hf ⊢
  have hf' : Summable fun b : ℕ =>
      expTerm (I * z / 2) (b + n.toNat) * expTerm (I * z / 2) (b + (-n).toNat) := by
    have hne : cexp (n * w * I) ≠ 0 := Complex.exp_ne_zero _
    simpa [hne] using hf.mul_right (cexp (n * w * I))⁻¹
  simpa [jaCoeff] using hf'.hasSum.mul_right (cexp (n * w * I))

/-- The expansion as a `tsum` identity. -/
theorem jacobiAnger_eq_tsum (z w : ℂ) :
    cexp (I * z * Complex.cos w) = ∑' n : ℤ, jaCoeff z n * cexp (n * w * I) :=
  (hasSum_jacobiAnger z w).tsum_eq.symm

/-- Factorial comparison behind the decay bound. -/
theorem factorial_mul_factorial_le (n : ℤ) (b : ℕ) :
    n.natAbs ! * b ! ≤ (b + n.toNat) ! * (b + (-n).toNat) ! := by
  rcases le_total 0 n with h | h
  · have h1 : n.toNat = n.natAbs := by omega
    have h2 : (-n).toNat = 0 := by omega
    rw [h1, h2, add_zero]
    exact Nat.mul_le_mul (Nat.factorial_le (by omega)) le_rfl
  · have h1 : n.toNat = 0 := by omega
    have h2 : (-n).toNat = n.natAbs := by omega
    rw [h1, h2, add_zero, mul_comm (n.natAbs !)]
    exact Nat.mul_le_mul le_rfl (Nat.factorial_le (by omega))

theorem norm_jaCoeff_term_le (z : ℂ) (n : ℤ) (b : ℕ) :
    ‖expTerm (I * z / 2) (b + n.toNat) * expTerm (I * z / 2) (b + (-n).toNat)‖ ≤
      (‖z‖ / 2) ^ n.natAbs / n.natAbs ! * ((‖z‖ ^ 2 / 4) ^ b / b !) := by
  have hu : ‖I * z / 2‖ = ‖z‖ / 2 := by simp
  rw [norm_mul, norm_expTerm, norm_expTerm, hu]
  set r : ℝ := ‖z‖ / 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have hexp : (b + n.toNat) + (b + (-n).toNat) = n.natAbs + 2 * b := by omega
  have hpow : r ^ (b + n.toNat) * r ^ (b + (-n).toNat) = r ^ n.natAbs * (r ^ 2) ^ b := by
    rw [← pow_add, hexp, pow_add, pow_mul]
  have hz2 : ‖z‖ ^ 2 / 4 = r ^ 2 := by rw [hr]; ring
  rw [hz2]
  have hfac : ((n.natAbs ! * b ! : ℕ) : ℝ) ≤ ((b + n.toNat) ! * (b + (-n).toNat) ! : ℕ) := by
    exact_mod_cast factorial_mul_factorial_le n b
  push_cast at hfac
  calc r ^ (b + n.toNat) / ((b + n.toNat) ! : ℝ) * (r ^ (b + (-n).toNat) / ((b + (-n).toNat) ! : ℝ))
      = r ^ n.natAbs * (r ^ 2) ^ b / (((b + n.toNat) ! : ℝ) * ((b + (-n).toNat) ! : ℝ)) := by
        rw [← hpow]; ring
    _ ≤ r ^ n.natAbs * (r ^ 2) ^ b / ((n.natAbs ! : ℝ) * (b ! : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
    _ = r ^ n.natAbs / n.natAbs ! * ((r ^ 2) ^ b / b !) := by ring

theorem summable_norm_jaCoeff_terms (z : ℂ) (n : ℤ) :
    Summable fun b : ℕ =>
      ‖expTerm (I * z / 2) (b + n.toNat) * expTerm (I * z / 2) (b + (-n).toNat)‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_jaCoeff_term_le z n)
    ((Real.summable_pow_div_factorial _).mul_left _)

/-- **Decay of the Jacobi–Anger coefficients**:
`‖c_n(z)‖ ≤ (‖z‖/2)^{|n|} / |n|! · exp (‖z‖²/4)`. -/
theorem norm_jaCoeff_le (z : ℂ) (n : ℤ) :
    ‖jaCoeff z n‖ ≤ (‖z‖ / 2) ^ n.natAbs / n.natAbs ! * Real.exp (‖z‖ ^ 2 / 4) := by
  have hs := summable_norm_jaCoeff_terms z n
  have hexp : HasSum (fun b : ℕ => (‖z‖ ^ 2 / 4) ^ b / b !) (Real.exp (‖z‖ ^ 2 / 4)) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (‖z‖ ^ 2 / 4)
    rwa [← Real.exp_eq_exp_ℝ] at h
  calc ‖jaCoeff z n‖ ≤ ∑' b : ℕ,
        ‖expTerm (I * z / 2) (b + n.toNat) * expTerm (I * z / 2) (b + (-n).toNat)‖ :=
        norm_tsum_le_tsum_norm hs
    _ ≤ ∑' b : ℕ, (‖z‖ / 2) ^ n.natAbs / n.natAbs ! * ((‖z‖ ^ 2 / 4) ^ b / b !) :=
        hs.tsum_le_tsum (norm_jaCoeff_term_le z n) (hexp.summable.mul_left _)
    _ = (‖z‖ / 2) ^ n.natAbs / n.natAbs ! * Real.exp (‖z‖ ^ 2 / 4) := by
        rw [tsum_mul_left, hexp.tsum_eq]

/-- The weighted coefficients `‖c_n(z)‖ exp (|n| τ)` are summable over `ℤ` for every real `τ`:
the expansion converges absolutely, uniformly on `|Im w| ≤ τ`. -/
theorem summable_norm_jaCoeff_mul_exp (z : ℂ) (τ : ℝ) :
    Summable fun n : ℤ => ‖jaCoeff z n‖ * Real.exp (n.natAbs * τ) := by
  set r : ℝ := ‖z‖ / 2 * Real.exp τ
  have hbound : ∀ n : ℤ, ‖jaCoeff z n‖ * Real.exp (n.natAbs * τ) ≤
      Real.exp (‖z‖ ^ 2 / 4) * (r ^ n.natAbs / n.natAbs !) := by
    intro n
    have hE : Real.exp (n.natAbs * τ) = Real.exp τ ^ n.natAbs := by
      rw [← Real.exp_nat_mul]
    calc ‖jaCoeff z n‖ * Real.exp (n.natAbs * τ)
        ≤ (‖z‖ / 2) ^ n.natAbs / n.natAbs ! * Real.exp (‖z‖ ^ 2 / 4) *
            Real.exp (n.natAbs * τ) :=
          mul_le_mul_of_nonneg_right (norm_jaCoeff_le z n) (Real.exp_pos _).le
      _ = Real.exp (‖z‖ ^ 2 / 4) * (r ^ n.natAbs / n.natAbs !) := by
          rw [hE, mul_pow]; ring
  have hnat : Summable fun m : ℕ => r ^ m / m ! := Real.summable_pow_div_factorial r
  have hint : Summable fun n : ℤ => r ^ n.natAbs / n.natAbs ! :=
    Summable.of_nat_of_neg (by simpa using hnat) (by simpa using hnat)
  exact Summable.of_nonneg_of_le (fun n => by positivity) hbound (hint.mul_left _)

end MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAnger
