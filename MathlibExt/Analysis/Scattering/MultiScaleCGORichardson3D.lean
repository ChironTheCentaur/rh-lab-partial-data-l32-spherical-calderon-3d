/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import MathlibExt.Analysis.Scattering.VectorMaxwellInhomogeneous3D
public import MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D
public import MathlibExt.Analysis.Scattering.ExplicitL2CGOInversion3D
public import MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D

/-!
# Multi-scale CGO Richardson extrapolation and `O(s^{-m})` Fourier recovery (3D)

Implements **AH18 / NOVEL-1A-R1**: given a fixed order `m ≥ 1` and smooth compactly supported
contrasts `η₁, η₂ ∈ smoothClass X (2 * m + 4) M`, taking the dyadic Lagrange–Richardson
combination of `m` Sylvester–Uhlmann CGO product pairings at parameters `s_r = 2^r * s`
(`0 ≤ r < m`) cancels all inverse-power remainders `s^{-1}, …, s^{-(m-1)}` and accelerates
Fourier recovery from the classical `O(s^{-1})` rate to `O((1 + ‖ξ‖)^{m-1} / s^m)`.

## Main sections & results

1. `DyadicRichardsonExtrapolation`: dyadic nodes `dyadicNode r = 2^{-r}`, Lagrange weights
   `richardsonWeight m r`, exact moment cancellation (`sum_richardsonWeight_eq_one`,
   `sum_richardsonWeight_mul_dyadicNode_pow`), `abs_richardsonWeight_le`,
   `sum_abs_richardsonWeight_le`, and `norm_richardson_cancel_le`.
2. `CatalanSqrtAndFaddeevExpansion`: Catalan binomial truncation `sqrtPoly` for `√(1 + t)`
   (`abs_sqrt_one_add_sub_sqrtPoly_le` via `catalan_succ` and
   `succ_mul_catalan_eq_centralBinom`), exact finite geometric inverse identity
   `inv_add_eq_geom_sum_add_rem`, `faddeevSignVec`, `faddeevInvCoeff`,
   `norm_faddeevInvCoeff_le`, and `norm_inv_faddeevEigG_sub_expansion_le`.
3. `WeightedTorusWienerAndCGORemainderExpansion`: submultiplicative weight `latWeight3`,
   Banach algebra `InWeightedWiener` / `wienerNorm` under `l1Conv`, `repr_mul_synthL1`,
   `smoothClass_mem_weightedWiener`, recursive `cgoExpCoeff`, and telescoping
   `cgoRemainderG_expansion_3D`.
4. `RichardsonFourierRecoveryAndCapstone`: `richardsonCgoPairing`,
   `norm_richardsonCgoPairing_sub_fourier_le`, and 4-clause
   `multiscale_cgo_richardson_3D_capstone`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.MultiScaleCGORichardson3D

open MeasureTheory Filter Topology UnitAddTorus
open scoped BigOperators RealInnerProductSpace FourierTransform ComplexConjugate ENNReal

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND
open MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D
open MathlibExt.Analysis.Scattering.ExplicitL2CGOInversion3D
open MathlibExt.Analysis.Scattering.NonlinearMandacheOptimality3D
open MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D

private theorem eval_finsetSum {ι R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    Polynomial.eval x (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.eval x (f i) :=
  map_sum (Polynomial.evalRingHom x) f s

/-! ### Section 1: dyadic Lagrange–Richardson extrapolation -/

section DyadicRichardsonExtrapolation

/-- Dyadic Richardson node `2^{-r}`. -/
def dyadicNode (r : ℕ) : ℝ := ((2 : ℝ) ^ r)⁻¹

theorem dyadicNode_pos (r : ℕ) : 0 < dyadicNode r := by
  unfold dyadicNode; positivity

theorem dyadicNode_le_one (r : ℕ) : dyadicNode r ≤ 1 := by
  unfold dyadicNode
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))

theorem dyadicNode_injective : Function.Injective dyadicNode := by
  intro i j hij
  unfold dyadicNode at hij
  have hpow : (2 : ℝ) ^ i = (2 : ℝ) ^ j := inv_injective hij
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have : (2 : ℝ) ^ i < (2 : ℝ) ^ j := pow_lt_pow_right₀ (by norm_num) h
    linarith
  · have : (2 : ℝ) ^ j < (2 : ℝ) ^ i := pow_lt_pow_right₀ (by norm_num) h
    linarith

theorem dyadicNode_injOn (m : ℕ) :
    Set.InjOn (fun j : Fin m => dyadicNode j) (Finset.univ : Finset (Fin m)) := by
  intro i _ j _ hij
  exact Fin.ext (dyadicNode_injective hij)

/-- Lagrange–Richardson weight at `0` for the `m` dyadic nodes `1, 1/2, …, 2^{-(m-1)}`. -/
def richardsonWeight (m : ℕ) (r : Fin m) : ℝ :=
  (Lagrange.basis (Finset.univ : Finset (Fin m)) (fun j : Fin m => dyadicNode j) r).eval 0

/-- Exact sum of Richardson weights: `∑ r, w_r = 1` for `m ≥ 1`. -/
theorem sum_richardsonWeight_eq_one {m : ℕ} (hm : 0 < m) :
    ∑ r : Fin m, richardsonWeight m r = 1 := by
  have hdeg : (1 : Polynomial ℝ).degree < (Finset.univ : Finset (Fin m)).card := by
    rw [Finset.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_one_le (by exact_mod_cast hm)
  have heq := Lagrange.eq_interpolate (dyadicNode_injOn m) hdeg
  have heval := congrArg (Polynomial.eval 0) heq
  simp only [Polynomial.eval_one, Lagrange.interpolate_apply, eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, one_mul] at heval
  exact heval.symm

/-- Exact moment cancellation: `∑ r, w_r (2^{-r})^p = 0` for `1 ≤ p < m`. -/
theorem sum_richardsonWeight_mul_dyadicNode_pow {m p : ℕ} (hp1 : 1 ≤ p) (hpm : p < m) :
    ∑ r : Fin m, richardsonWeight m r * dyadicNode r ^ p = 0 := by
  have hdeg : (Polynomial.X ^ p : Polynomial ℝ).degree < (Finset.univ : Finset (Fin m)).card := by
    rw [Finset.card_fin, Polynomial.degree_X_pow]
    exact_mod_cast hpm
  have heq := Lagrange.eq_interpolate (dyadicNode_injOn m) hdeg
  have heval := congrArg (Polynomial.eval 0) heq
  simp only [Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega : p ≠ 0),
    Lagrange.interpolate_apply, eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C] at heval
  have hcomm : ∑ r : Fin m, richardsonWeight m r * dyadicNode r ^ p =
      ∑ r : Fin m, dyadicNode r ^ p * richardsonWeight m r :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hcomm]
  exact heval.symm

private lemma abs_dyadic_factor_le {r j : ℕ} (hjr : j ≠ r) :
    |(-dyadicNode j) / (dyadicNode r - dyadicNode j)| ≤ if j < r then 2 else 1 := by
  have hrp : 0 < (2 : ℝ) ^ r := by positivity
  have hjp : 0 < (2 : ℝ) ^ j := by positivity
  have hsimp : (-dyadicNode j) / (dyadicNode r - dyadicNode j) =
      (2 : ℝ) ^ r / ((2 : ℝ) ^ r - (2 : ℝ) ^ j) := by
    unfold dyadicNode
    have hne : (2 : ℝ) ^ r - (2 : ℝ) ^ j ≠ 0 := by
      intro h0
      have : (2 : ℝ) ^ r = (2 : ℝ) ^ j := sub_eq_zero.mp h0
      exact hjr (dyadicNode_injective (by unfold dyadicNode; rw [this]))
    have hne' : (2 : ℝ) ^ j - (2 : ℝ) ^ r ≠ 0 := fun h0 => hne (by linarith)
    field_simp [hrp.ne', hjp.ne', hne, hne']
    ring
  rw [hsimp, abs_div, abs_of_pos hrp]
  split_ifs with hlt
  · have hle : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hlt
    have h2 : 2 * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ r := by
      simpa [pow_succ, mul_comm] using hle
    have hpos : 0 < (2 : ℝ) ^ r - (2 : ℝ) ^ j := by linarith
    rw [abs_of_pos hpos, div_le_iff₀ hpos]
    linarith
  · have hgt : r < j := lt_of_le_of_ne (Nat.le_of_not_lt hlt) hjr.symm
    have hle : (2 : ℝ) ^ (r + 1) ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hgt
    have h2 : 2 * (2 : ℝ) ^ r ≤ (2 : ℝ) ^ j := by
      simpa [pow_succ, mul_comm] using hle
    have hneg : (2 : ℝ) ^ r - (2 : ℝ) ^ j < 0 := by linarith
    rw [abs_of_neg hneg, div_le_iff₀ (by linarith : 0 < -((2 : ℝ) ^ r - (2 : ℝ) ^ j))]
    linarith

/-- Pointwise bound on each Richardson weight: `|w_r| ≤ 2^r`. -/
theorem abs_richardsonWeight_le (m : ℕ) (r : Fin m) :
    |richardsonWeight m r| ≤ (2 : ℝ) ^ (r : ℕ) := by
  unfold richardsonWeight Lagrange.basis
  rw [Polynomial.eval_prod, Finset.abs_prod]
  have hprod : ∏ j ∈ Finset.univ.erase r,
        |(Lagrange.basisDivisor (dyadicNode r) (dyadicNode j)).eval 0| ≤
      ∏ j ∈ Finset.univ.erase r, (if (j : ℕ) < (r : ℕ) then (2 : ℝ) else 1) := by
    gcongr with j hj
    have hjr : j ≠ r := (Finset.mem_erase.mp hj).1
    have hjrN : (j : ℕ) ≠ (r : ℕ) := fun h => hjr (Fin.ext h)
    have hev : (Lagrange.basisDivisor (dyadicNode r) (dyadicNode j)).eval 0 =
        (-dyadicNode j) / (dyadicNode r - dyadicNode j) := by
      simp [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_sub, Polynomial.eval_X, div_eq_inv_mul]
    rw [hev]
    exact abs_dyadic_factor_le hjrN
  refine hprod.trans ?_
  have hfilt : ∏ j ∈ Finset.univ.erase r, (if (j : ℕ) < (r : ℕ) then (2 : ℝ) else 1) =
      (2 : ℝ) ^ ((Finset.univ.erase r).filter (fun j : Fin m => (j : ℕ) < (r : ℕ))).card := by
    rw [← Finset.prod_filter]
    simp [Finset.prod_const]
  rw [hfilt]
  refine pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ?_
  have hsub : ((Finset.univ.erase r).filter (fun j : Fin m => (j : ℕ) < (r : ℕ))).image Fin.val ⊆
      Finset.range (r : ℕ) := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  calc ((Finset.univ.erase r).filter (fun j : Fin m => (j : ℕ) < (r : ℕ))).card
      = (((Finset.univ.erase r).filter (fun j : Fin m => (j : ℕ) < (r : ℕ))).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (Finset.range (r : ℕ)).card := Finset.card_le_card hsub
    _ = (r : ℕ) := Finset.card_range _

/-- Total `ℓ¹` bound on the Richardson weight vector: `∑ r, |w_r| ≤ 2^m - 1`. -/
theorem sum_abs_richardsonWeight_le (m : ℕ) :
    ∑ r : Fin m, |richardsonWeight m r| ≤ (2 : ℝ) ^ m - 1 := by
  have h1 : ∑ r : Fin m, |richardsonWeight m r| ≤ ∑ r : Fin m, (2 : ℝ) ^ (r : ℕ) :=
    Finset.sum_le_sum fun r _ => abs_richardsonWeight_le m r
  have h2 : ∑ r : Fin m, (2 : ℝ) ^ (r : ℕ) = ∑ r ∈ Finset.range m, (2 : ℝ) ^ r := by
    rw [Fin.sum_univ_eq_sum_range]
  have hgeom : ∀ n : ℕ, ∑ r ∈ Finset.range n, (2 : ℝ) ^ r = (2 : ℝ) ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  linarith [hgeom m]

/-- **Generic Richardson error-cancellation theorem:** if `F(t)` matches
`A₀ + ∑_{1 ≤ p < m} A_p t^{-p}` up to `C / t^m` for every `t ≥ s₀`, then the dyadic
Richardson combination cancels all `s^{-1}, …, s^{-(m-1)}` terms with bound
`(2^m - 1) C / s^m`. -/
theorem norm_richardson_cancel_le {m : ℕ} (hm : 0 < m) (F : ℝ → ℂ) (A₀ : ℂ)
    (A : ℕ → ℂ) {C s₀ s : ℝ} (hs₀ : 0 < s₀) (hs : s₀ ≤ s) (hC : 0 ≤ C)
    (hF : ∀ t : ℝ, s₀ ≤ t →
      ‖F t - (A₀ + ∑ p ∈ Finset.Ico 1 m, A p * ((t : ℂ)⁻¹) ^ p)‖ ≤ C / t ^ m) :
    ‖(∑ r : Fin m, (richardsonWeight m r : ℂ) * F ((2 : ℝ) ^ (r : ℕ) * s)) - A₀‖ ≤
      ((2 : ℝ) ^ m - 1) * C / s ^ m := by
  have hs_pos : 0 < s := lt_of_lt_of_le hs₀ hs
  let R : Fin m → ℂ := fun r =>
    F ((2 : ℝ) ^ (r : ℕ) * s) -
      (A₀ + ∑ p ∈ Finset.Ico 1 m, A p * ((((2 : ℝ) ^ (r : ℕ) * s : ℝ) : ℂ)⁻¹) ^ p)
  have hsplit : (∑ r : Fin m, (richardsonWeight m r : ℂ) * F ((2 : ℝ) ^ (r : ℕ) * s)) - A₀ =
      ∑ r : Fin m, (richardsonWeight m r : ℂ) * R r := by
    have hF_eq : ∀ r : Fin m, F ((2 : ℝ) ^ (r : ℕ) * s) =
        R r + A₀ + ∑ p ∈ Finset.Ico 1 m, A p * ((dyadicNode r : ℂ) ^ p * ((s : ℂ)⁻¹) ^ p) := by
      intro r
      simp only [R]
      have hsum : ∑ p ∈ Finset.Ico 1 m,
          A p * ((((2 : ℝ) ^ (r : ℕ) * s : ℝ) : ℂ)⁻¹) ^ p =
          ∑ p ∈ Finset.Ico 1 m, A p * ((dyadicNode r : ℂ) ^ p * ((s : ℂ)⁻¹) ^ p) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        unfold dyadicNode; push_cast; rw [mul_inv, mul_pow]
      rw [hsum]; ring
    have hsum1 : ∑ r : Fin m, (richardsonWeight m r : ℂ) * A₀ = A₀ := by
      rw [← Finset.sum_mul]
      have h1 : ∑ r : Fin m, (richardsonWeight m r : ℂ) = 1 := by
        exact_mod_cast sum_richardsonWeight_eq_one hm
      rw [h1, one_mul]
    have hsum2 : ∑ r : Fin m, (richardsonWeight m r : ℂ) *
        ∑ p ∈ Finset.Ico 1 m, A p * ((dyadicNode r : ℂ) ^ p * ((s : ℂ)⁻¹) ^ p) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp1 : 1 ≤ p := (Finset.mem_Ico.mp hp).1
      have hpm : p < m := (Finset.mem_Ico.mp hp).2
      have hfac : ∑ r : Fin m, (richardsonWeight m r : ℂ) *
            (A p * ((dyadicNode r : ℂ) ^ p * ((s : ℂ)⁻¹) ^ p)) =
          (A p * ((s : ℂ)⁻¹) ^ p) *
            ∑ r : Fin m, ((richardsonWeight m r * dyadicNode r ^ p : ℝ) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by push_cast; ring
      rw [hfac]
      have h0 : ∑ r : Fin m, ((richardsonWeight m r * dyadicNode r ^ p : ℝ) : ℂ) = 0 := by
        exact_mod_cast sum_richardsonWeight_mul_dyadicNode_pow hp1 hpm
      rw [h0, mul_zero]
    calc (∑ r : Fin m, (richardsonWeight m r : ℂ) * F ((2 : ℝ) ^ (r : ℕ) * s)) - A₀
        = (∑ r : Fin m, (richardsonWeight m r : ℂ) *
            (R r + A₀ + ∑ p ∈ Finset.Ico 1 m, A p * ((dyadicNode r : ℂ) ^ p * ((s : ℂ)⁻¹) ^ p)))
            - A₀ := by simp_rw [← hF_eq]
      _ = (∑ r : Fin m, (richardsonWeight m r : ℂ) * R r) +
          (∑ r : Fin m, (richardsonWeight m r : ℂ) * A₀) +
          (∑ r : Fin m, (richardsonWeight m r : ℂ) *
            ∑ p ∈ Finset.Ico 1 m, A p * ((dyadicNode r : ℂ) ^ p * ((s : ℂ)⁻¹) ^ p)) - A₀ := by
          simp_rw [mul_add, Finset.sum_add_distrib]
      _ = ∑ r : Fin m, (richardsonWeight m r : ℂ) * R r := by
          rw [hsum1, hsum2]; ring
  rw [hsplit]
  calc ‖∑ r : Fin m, (richardsonWeight m r : ℂ) * R r‖
      ≤ ∑ r : Fin m, ‖(richardsonWeight m r : ℂ) * R r‖ := norm_sum_le _ _
    _ = ∑ r : Fin m, |richardsonWeight m r| * ‖R r‖ := by
        refine Finset.sum_congr rfl fun r _ => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ r : Fin m, |richardsonWeight m r| * (C / s ^ m) := by
        refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (r : ℕ) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        have ht : s ≤ (2 : ℝ) ^ (r : ℕ) * s := le_mul_of_one_le_left hs_pos.le h1
        have hRb := hF ((2 : ℝ) ^ (r : ℕ) * s) (hs.trans ht)
        refine hRb.trans ?_
        exact div_le_div_of_nonneg_left hC (pow_pos hs_pos m) (pow_le_pow_left₀ hs_pos.le ht m)
    _ = (∑ r : Fin m, |richardsonWeight m r|) * (C / s ^ m) := (Finset.sum_mul _ _ _).symm
    _ ≤ ((2 : ℝ) ^ m - 1) * (C / s ^ m) :=
        mul_le_mul_of_nonneg_right (sum_abs_richardsonWeight_le m) (by positivity)
    _ = ((2 : ℝ) ^ m - 1) * C / s ^ m := by ring

end DyadicRichardsonExtrapolation

/-! ### Section 2: Catalan square-root expansion and Faddeev symbol inverse expansion -/

section CatalanSqrtAndFaddeevExpansion

/-- Taylor coefficient of `√(1 + t)` at `0`, written via Catalan numbers:
`c_0 = 1`, `c_{j+1} = (-1)^j C_j / 2^{2j+1}`. -/
def sqrtCoeff : ℕ → ℝ
  | 0 => 1
  | j + 1 => (-1 : ℝ) ^ j * (catalan j : ℝ) / (2 : ℝ) ^ (2 * j + 1)

theorem sqrtCoeff_zero : sqrtCoeff 0 = 1 := rfl
theorem sqrtCoeff_one : sqrtCoeff 1 = 1 / 2 := by simp [sqrtCoeff]

theorem abs_sqrtCoeff_le_half {j : ℕ} (hj : 1 ≤ j) : |sqrtCoeff j| ≤ 1 / 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  unfold sqrtCoeff
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    Nat.abs_cast, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * k + 1))]
  have hcat : catalan k ≤ 2 ^ (2 * k) := by
    have h1 : catalan k ≤ (k + 1) * catalan k := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
    rw [succ_mul_catalan_eq_centralBinom] at h1
    exact h1.trans (by rw [Nat.centralBinom]; exact Nat.choose_le_two_pow (2 * k) k)
  have hcatR : (catalan k : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by exact_mod_cast hcat
  calc (catalan k : ℝ) / (2 : ℝ) ^ (2 * k + 1)
      ≤ (2 : ℝ) ^ (2 * k) / (2 : ℝ) ^ (2 * k + 1) :=
        div_le_div_of_nonneg_right hcatR (by positivity)
    _ = 1 / 2 := by rw [pow_succ]; field_simp

theorem abs_sqrtCoeff_le_one (j : ℕ) : |sqrtCoeff j| ≤ 1 := by
  cases j with
  | zero => simp [sqrtCoeff]
  | succ k => linarith [abs_sqrtCoeff_le_half (Nat.succ_pos k)]

private theorem sqrtCoeff_cauchy_eq (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), sqrtCoeff i * sqrtCoeff (n - i) =
      if n = 0 then 1 else if n = 1 then 1 else 0 := by
  cases n with
  | zero => simp [sqrtCoeff]
  | succ n =>
    cases n with
    | zero =>
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.sub_zero, Nat.sub_self, sqrtCoeff_zero, sqrtCoeff_one]
      norm_num
    | succ k =>
      have hne0 : k + 2 ≠ 0 := by omega
      have hne1 : k + 2 ≠ 1 := by omega
      simp only [hne0, hne1, ↓reduceIte]
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [Nat.sub_zero, Nat.sub_self, sqrtCoeff_zero]
      have hmid : ∑ i ∈ Finset.range (k + 1),
            sqrtCoeff (i + 1) * sqrtCoeff (k + 2 - (i + 1)) =
          ((-1 : ℝ) ^ k / (2 : ℝ) ^ (2 * k + 2)) *
            ∑ i ∈ Finset.range (k + 1), (catalan i : ℝ) * (catalan (k - i) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show k + 2 - (i + 1) = (k - i) + 1 by omega]
        unfold sqrtCoeff
        have hpow_neg : (-1 : ℝ) ^ i * (-1 : ℝ) ^ (k - i) = (-1 : ℝ) ^ k := by
          rw [← pow_add, Nat.add_sub_cancel' hik]
        have hpow_two : (2 : ℝ) ^ (2 * i + 1) * (2 : ℝ) ^ (2 * (k - i) + 1) =
            (2 : ℝ) ^ (2 * k + 2) := by rw [← pow_add]; congr 1; omega
        calc (-1 : ℝ) ^ i * (catalan i : ℝ) / (2 : ℝ) ^ (2 * i + 1) *
              ((-1 : ℝ) ^ (k - i) * (catalan (k - i) : ℝ) / (2 : ℝ) ^ (2 * (k - i) + 1))
            = ((-1 : ℝ) ^ i * (-1 : ℝ) ^ (k - i)) /
                ((2 : ℝ) ^ (2 * i + 1) * (2 : ℝ) ^ (2 * (k - i) + 1)) *
                ((catalan i : ℝ) * (catalan (k - i) : ℝ)) := by ring
          _ = (-1 : ℝ) ^ k / (2 : ℝ) ^ (2 * k + 2) *
                ((catalan i : ℝ) * (catalan (k - i) : ℝ)) := by rw [hpow_neg, hpow_two]
      have hcat_sum : ∑ i ∈ Finset.range (k + 1),
            (catalan i : ℝ) * (catalan (k - i) : ℝ) = (catalan (k + 1) : ℝ) := by
        have hnat : ∑ i ∈ Finset.range (k + 1), catalan i * catalan (k - i) =
            catalan (k + 1) := by
          rw [catalan_succ]
          exact (Fin.sum_univ_eq_sum_range (fun i => catalan i * catalan (k - i)) (k + 1)).symm
        exact_mod_cast hnat
      rw [hmid, hcat_sum]
      have hsc : sqrtCoeff (k + 2) =
          (-1 : ℝ) ^ (k + 1) * (catalan (k + 1) : ℝ) / (2 : ℝ) ^ (2 * (k + 1) + 1) := rfl
      rw [hsc]
      have h2 : (2 : ℝ) ^ (2 * (k + 1) + 1) = 2 * (2 : ℝ) ^ (2 * k + 2) := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, pow_succ]; ring
      rw [h2, pow_succ (-1 : ℝ) k]
      ring

/-- Degree-`m` Catalan truncation polynomial for `√(1 + t)`. -/
def sqrtPoly (m : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), sqrtCoeff j * t ^ j

theorem sqrtPoly_sub_one (m : ℕ) (t : ℝ) :
    sqrtPoly m t - 1 = ∑ j ∈ Finset.Ico 1 (m + 1), sqrtCoeff j * t ^ j := by
  unfold sqrtPoly
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_pos m)]
  simp [sqrtCoeff]

private theorem sqrtPoly_sq_eq (m : ℕ) (t : ℝ) :
    sqrtPoly m t ^ 2 =
      ∑ n ∈ Finset.range (2 * m + 1),
        (∑ i ∈ Finset.range (n + 1),
          if i ≤ m ∧ n - i ≤ m then sqrtCoeff i * sqrtCoeff (n - i) else 0) * t ^ n := by
  unfold sqrtPoly
  rw [sq, Finset.sum_mul_sum]
  calc ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        sqrtCoeff i * t ^ i * (sqrtCoeff j * t ^ j)
      = ∑ p ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1),
          (sqrtCoeff p.1 * sqrtCoeff p.2) * t ^ (p.1 + p.2) := by
        rw [← Finset.sum_product']
        refine Finset.sum_congr rfl fun p _ => by rw [pow_add]; ring
    _ = ∑ n ∈ Finset.range (2 * m + 1),
          ∑ p ∈ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun p => p.1 + p.2 = n),
            (sqrtCoeff p.1 * sqrtCoeff p.2) * t ^ (p.1 + p.2) := by
        symm
        refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
        have h1 := Finset.mem_range.mp (Finset.mem_product.mp hp).1
        have h2 := Finset.mem_range.mp (Finset.mem_product.mp hp).2
        exact Finset.mem_range.mpr (by omega)
    _ = ∑ n ∈ Finset.range (2 * m + 1),
          (∑ i ∈ Finset.range (n + 1),
            if i ≤ m ∧ n - i ≤ m then sqrtCoeff i * sqrtCoeff (n - i) else 0) * t ^ n := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_mul]
        have hbij : ∑ p ∈ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
              (fun p => p.1 + p.2 = n),
              (sqrtCoeff p.1 * sqrtCoeff p.2) * t ^ (p.1 + p.2) =
            ∑ i ∈ (Finset.range (n + 1)).filter (fun i => i ≤ m ∧ n - i ≤ m),
              (sqrtCoeff i * sqrtCoeff (n - i)) * t ^ n := by
          refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
          · intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hprod, hsum⟩
            rcases Finset.mem_product.mp hprod with ⟨hp1, hp2⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, ?_⟩
            · exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hp1)
            · have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp2); omega
          · intro p₁ hp₁ p₂ hp₂ heq
            have h1 := (Finset.mem_filter.mp hp₁).2
            have h2 := (Finset.mem_filter.mp hp₂).2
            exact Prod.ext heq (by omega)
          · intro i hi
            rcases Finset.mem_filter.mp hi with ⟨hir, him, hnim⟩
            have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hir)
            refine ⟨(i, n - i), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
                Finset.mem_range.mpr (by omega)⟩, by omega⟩, rfl⟩
          · intro p hp
            have hsum := (Finset.mem_filter.mp hp).2
            rw [hsum, show p.2 = n - p.1 by omega]
        rw [hbij, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring

private theorem sqrtPoly_sq_sub_le {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    |sqrtPoly m t ^ 2 - (1 + t)| ≤ (m * (2 * m + 1) : ℝ) * t ^ (m + 1) := by
  let cf : ℕ → ℝ := fun n =>
    ∑ i ∈ Finset.range (n + 1), if i ≤ m ∧ n - i ≤ m then sqrtCoeff i * sqrtCoeff (n - i) else 0
  have hlow : ∑ n ∈ Finset.range (m + 1), cf n * t ^ n = 1 + t := by
    have heq : ∑ n ∈ Finset.range (m + 1), cf n * t ^ n =
        ∑ n ∈ Finset.range (m + 1),
          (if n = 0 then (1 : ℝ) else if n = 1 then 1 else 0) * t ^ n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      congr 1
      have hcond : cf n = ∑ i ∈ Finset.range (n + 1), sqrtCoeff i * sqrtCoeff (n - i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [ite_eq_left ⟨by omega, by omega⟩]
      rw [hcond, sqrtCoeff_cauchy_eq]
    rw [heq, ← Finset.sum_range_add_sum_Ico _ (by omega : 2 ≤ m + 1)]
    have h01 : ∑ n ∈ Finset.range 2,
        (if n = 0 then (1 : ℝ) else if n = 1 then 1 else 0) * t ^ n = 1 + t := by
      simp [Finset.sum_range_succ]
    have hrest : ∑ n ∈ Finset.Ico 2 (m + 1),
        (if n = 0 then (1 : ℝ) else if n = 1 then 1 else 0) * t ^ n = 0 :=
      Finset.sum_eq_zero fun n hn => by
        have h2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
        simp [show n ≠ 0 by omega, show n ≠ 1 by omega]
    rw [h01, hrest, add_zero]
  have hsub : sqrtPoly m t ^ 2 - (1 + t) =
      ∑ n ∈ Finset.Ico (m + 1) (2 * m + 1), cf n * t ^ n := by
    rw [sqrtPoly_sq_eq, ← Finset.sum_range_add_sum_Ico _ (by omega : m + 1 ≤ 2 * m + 1)]
    change (∑ n ∈ Finset.range (m + 1), cf n * t ^ n) +
      (∑ n ∈ Finset.Ico (m + 1) (2 * m + 1), cf n * t ^ n) - (1 + t) = _
    rw [hlow]; ring
  rw [hsub]
  calc |∑ n ∈ Finset.Ico (m + 1) (2 * m + 1), cf n * t ^ n|
      ≤ ∑ n ∈ Finset.Ico (m + 1) (2 * m + 1), |cf n * t ^ n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.Ico (m + 1) (2 * m + 1), (2 * m + 1 : ℝ) * t ^ (m + 1) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : m + 1 ≤ n := (Finset.mem_Ico.mp hn).1
        have hn2 : n < 2 * m + 1 := (Finset.mem_Ico.mp hn).2
        rw [abs_mul, abs_of_nonneg (pow_nonneg ht0 n)]
        have hcf : |cf n| ≤ (2 * m + 1 : ℝ) := by
          calc |cf n|
              ≤ ∑ i ∈ Finset.range (n + 1),
                  |if i ≤ m ∧ n - i ≤ m then sqrtCoeff i * sqrtCoeff (n - i) else 0| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i ∈ Finset.range (n + 1), (1 : ℝ) := by
                refine Finset.sum_le_sum fun i _ => ?_
                split_ifs
                · rw [abs_mul]
                  calc |sqrtCoeff i| * |sqrtCoeff (n - i)|
                      ≤ 1 * 1 := mul_le_mul (abs_sqrtCoeff_le_one i)
                        (abs_sqrtCoeff_le_one (n - i)) (abs_nonneg _) zero_le_one
                    _ = 1 := one_mul 1
                · simp
            _ = (n + 1 : ℝ) := by simp
            _ ≤ (2 * m + 1 : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ 2 * m + 1)
        have htp : t ^ n ≤ t ^ (m + 1) := pow_le_pow_of_le_one ht0 (by linarith) hn1
        exact mul_le_mul hcf htp (pow_nonneg ht0 n) (by positivity)
    _ = (m * (2 * m + 1) : ℝ) * t ^ (m + 1) := by
        rw [Finset.sum_const, Nat.card_Ico, show 2 * m + 1 - (m + 1) = m by omega, nsmul_eq_mul]
        ring

/-- **Explicit Catalan square-root error bound:** for `m ≥ 1` and `0 ≤ t ≤ 1/2`,
`|√(1 + t) - sqrtPoly m t| ≤ m (2 m + 1) t^{m+1}`. -/
theorem abs_sqrt_one_add_sub_sqrtPoly_le {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    |Real.sqrt (1 + t) - sqrtPoly m t| ≤ (m * (2 * m + 1) : ℝ) * t ^ (m + 1) := by
  have hsq_diff := sqrtPoly_sq_sub_le hm ht0 ht1
  have hpoly_nn : 0 ≤ sqrtPoly m t := by
    rw [show sqrtPoly m t = 1 + ∑ j ∈ Finset.Ico 1 (m + 1), sqrtCoeff j * t ^ j by
      linarith [sqrtPoly_sub_one m t]]
    have htail : ∑ j ∈ Finset.Ico 1 (m + 1), |sqrtCoeff j| * t ^ j ≤ 1 / 2 := by
      have h1 : ∑ j ∈ Finset.Ico 1 (m + 1), |sqrtCoeff j| * t ^ j ≤
          ∑ j ∈ Finset.Ico 1 (m + 1), (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := by
        refine Finset.sum_le_sum fun j hj => mul_le_mul
          (abs_sqrtCoeff_le_half (Finset.mem_Ico.mp hj).1)
          (pow_le_pow_left₀ ht0 ht1 j) (pow_nonneg ht0 j) (by norm_num)
      have hgeom : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ n := by
        intro n; induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
      have hsub : ∑ j ∈ Finset.Ico 1 (m + 1), (1 / 2 : ℝ) ^ j ≤ 1 := by
        have htot := hgeom (m + 1)
        rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_pos m)] at htot
        have : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
        simp only [Finset.sum_range_one, pow_zero] at htot; linarith
      calc ∑ j ∈ Finset.Ico 1 (m + 1), |sqrtCoeff j| * t ^ j
          ≤ (1 / 2 : ℝ) * ∑ j ∈ Finset.Ico 1 (m + 1), (1 / 2 : ℝ) ^ j := by
            simpa [Finset.mul_sum] using h1
        _ ≤ (1 / 2 : ℝ) * 1 := by linarith
        _ = 1 / 2 := by norm_num
    have hlow : -(∑ j ∈ Finset.Ico 1 (m + 1), |sqrtCoeff j| * t ^ j) ≤
        ∑ j ∈ Finset.Ico 1 (m + 1), sqrtCoeff j * t ^ j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have h := neg_abs_le (sqrtCoeff j * t ^ j)
      rw [abs_mul, abs_of_nonneg (pow_nonneg ht0 j)] at h
      exact h
    linarith
  have hsqrt_ge : 1 ≤ Real.sqrt (1 + t) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hsum_ge : 1 ≤ Real.sqrt (1 + t) + sqrtPoly m t := by linarith
  have hprod : (Real.sqrt (1 + t) - sqrtPoly m t) * (Real.sqrt (1 + t) + sqrtPoly m t) =
      (1 + t) - sqrtPoly m t ^ 2 := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 + t)]
  have habs_prod : |Real.sqrt (1 + t) - sqrtPoly m t| * (Real.sqrt (1 + t) + sqrtPoly m t) =
      |sqrtPoly m t ^ 2 - (1 + t)| := by
    rw [← abs_of_nonneg (by linarith : 0 ≤ Real.sqrt (1 + t) + sqrtPoly m t),
      ← abs_mul, hprod, abs_sub_comm]
  calc |Real.sqrt (1 + t) - sqrtPoly m t|
      ≤ |Real.sqrt (1 + t) - sqrtPoly m t| * (Real.sqrt (1 + t) + sqrtPoly m t) :=
        le_mul_of_one_le_right (abs_nonneg _) hsum_ge
    _ = |sqrtPoly m t ^ 2 - (1 + t)| := habs_prod
    _ ≤ (m * (2 * m + 1) : ℝ) * t ^ (m + 1) := hsq_diff

/-- Exact finite geometric inverse identity holding without smallness assumptions on `b / a`. -/
theorem inv_add_eq_geom_sum_add_rem {a b : ℂ} (ha : a ≠ 0) (hab : a + b ≠ 0) (K : ℕ) :
    (a + b)⁻¹ =
      (∑ j ∈ Finset.range K, (-1 : ℂ) ^ j * b ^ j / a ^ (j + 1)) +
        (-1 : ℂ) ^ K * b ^ K / (a ^ K * (a + b)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, add_assoc]
    congr 1
    have hpow : a ^ K ≠ 0 := pow_ne_zero K ha
    have hpow1 : a ^ (K + 1) ≠ 0 := pow_ne_zero (K + 1) ha
    field_simp [ha, hab, hpow, hpow1]
    rw [pow_succ (-1 : ℂ) K, pow_succ b K, pow_succ a K]
    ring

/-- The 3D `ℓ¹` lattice weight `1 + |n₀| + |n₁| + |n₂| ≥ 1`. -/
def latWeight3 (n : Fin 3 → ℤ) : ℝ :=
  1 + |(n 0 : ℝ)| + |(n 1 : ℝ)| + |(n 2 : ℝ)|

theorem one_le_latWeight3 (n : Fin 3 → ℤ) : 1 ≤ latWeight3 n := by
  unfold latWeight3
  linarith [abs_nonneg (n 0 : ℝ), abs_nonneg (n 1 : ℝ), abs_nonneg (n 2 : ℝ)]

theorem latWeight3_pos (n : Fin 3 → ℤ) : 0 < latWeight3 n :=
  lt_of_lt_of_le zero_lt_one (one_le_latWeight3 n)

theorem latWeight3_neg (n : Fin 3 → ℤ) : latWeight3 (-n) = latWeight3 n := by
  simp [latWeight3]

theorem latWeight3_add_le (n m : Fin 3 → ℤ) :
    latWeight3 (n + m) ≤ latWeight3 n * latWeight3 m := by
  unfold latWeight3
  have h0 : |((n 0 + m 0 : ℤ) : ℝ)| ≤ |(n 0 : ℝ)| + |(m 0 : ℝ)| := by
    push_cast; exact abs_add_le _ _
  have h1 : |((n 1 + m 1 : ℤ) : ℝ)| ≤ |(n 1 : ℝ)| + |(m 1 : ℝ)| := by
    push_cast; exact abs_add_le _ _
  have h2 : |((n 2 + m 2 : ℤ) : ℝ)| ≤ |(n 2 : ℝ)| + |(m 2 : ℝ)| := by
    push_cast; exact abs_add_le _ _
  have ha : 0 ≤ |(n 0 : ℝ)| + |(n 1 : ℝ)| + |(n 2 : ℝ)| := by positivity
  have hb : 0 ≤ |(m 0 : ℝ)| + |(m 1 : ℝ)| + |(m 2 : ℝ)| := by positivity
  simp only [Pi.add_apply]
  nlinarith

theorem abs_coord_le_latWeight3 (n : Fin 3 → ℤ) (j : Fin 3) :
    |(n j : ℝ)| ≤ latWeight3 n := by
  unfold latWeight3
  fin_cases j <;> dsimp <;>
    linarith [abs_nonneg (n 0 : ℝ), abs_nonneg (n 1 : ℝ), abs_nonneg (n 2 : ℝ)]

theorem abs_shiftedFreq_le_latWeight3 {L : ℝ} (hL : 0 < L) (n : Fin 3 → ℤ) (j : Fin 3) :
    |shiftedFreq L n j| ≤ (2 * Real.pi / L) * latWeight3 n := by
  unfold shiftedFreq
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / L)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hhalf : |(if j = 2 then (1 / 2 : ℝ) else 0)| ≤ 1 := by
    split_ifs <;> norm_num
  have hsum : |(n j : ℝ) + if j = 2 then (1 / 2 : ℝ) else 0| ≤ |(n j : ℝ)| + 1 :=
    (abs_add_le _ _).trans (by linarith [hhalf])
  have hc : |(n j : ℝ)| + 1 ≤ latWeight3 n := by
    unfold latWeight3
    fin_cases j <;> dsimp <;>
    linarith [abs_nonneg (n 0 : ℝ), abs_nonneg (n 1 : ℝ), abs_nonneg (n 2 : ℝ)]
  exact hsum.trans hc

theorem abs_shiftedFreq_two_ge {L : ℝ} (hL : 0 < L) (n : Fin 3 → ℤ) :
    Real.pi / L ≤ |shiftedFreq L n 2| := by
  unfold shiftedFreq
  simp only [ite_true]
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / L)]
  have hhalf : (1 / 2 : ℝ) ≤ |(n 2 : ℝ) + 1 / 2| := by
    have hcases : n 2 ≤ -1 ∨ 0 ≤ n 2 := by omega
    rcases hcases with h | h
    · have h' : (n 2 : ℝ) ≤ -1 := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]; linarith
    · have h' : (0 : ℝ) ≤ (n 2 : ℝ) := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]; linarith
  calc Real.pi / L = (2 * Real.pi / L) * (1 / 2) := by ring
    _ ≤ (2 * Real.pi / L) * |(n 2 : ℝ) + 1 / 2| :=
        mul_le_mul_of_nonneg_left hhalf (by positivity)

/-- Unified signed CGO wavevector: `σ = 1` gives `cgoVec2`, `σ = -1` gives `cgoVec1Neg`. -/
def faddeevSignVec (σ : ℝ) (ξ : R3) (k s : ℝ) : ComplexVec3 :=
  ⟨(-(1 / 2 : ℝ)) • ξ + (σ * cgoAlpha k s) • cgoFrame ξ 1, (σ * cgoBeta ξ s) • cgoFrame ξ 2⟩

theorem faddeevSignVec_one (ξ : R3) (k s : ℝ) :
    faddeevSignVec 1 ξ k s = cgoVec2 ξ k s := by
  simp [faddeevSignVec, cgoVec2]

theorem faddeevSignVec_neg_one (ξ : R3) (k s : ℝ) :
    faddeevSignVec (-1) ξ k s = cgoVec1Neg ξ k s := by
  simp [faddeevSignVec, cgoVec1Neg, negVec, cgoVec1, neg_smul]
  module

theorem admissible_faddeevSignVec {σ : ℝ} (hσ : |σ| = 1) (ξ : R3) (k : ℝ) {s : ℝ} (hs : 0 < s) :
    FaddeevAdmissible (faddeevSignVec σ ξ k s) (cgoFrame ξ) s :=
  ⟨hs, σ * cgoBeta ξ s, rfl, by
    rw [abs_mul, hσ, one_mul, abs_of_pos (cgoBeta_pos ξ hs)]
    exact cgoBeta_ge_self ξ hs.le⟩

private theorem evalR_faddeevSignVec_zero (σ : ℝ) (ξ : R3) (k s : ℝ) :
    evalR (faddeevSignVec σ ξ k s) (cgoFrame ξ 0) = (-(1 / 2 : ℝ) * ‖ξ‖ : ℂ) := by
  unfold evalR faddeevSignVec
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    cgoFrame_inner_zero, (cgoFrame ξ).orthonormal.2 (by decide : (1 : Fin 3) ≠ 0),
    (cgoFrame ξ).orthonormal.2 (by decide : (2 : Fin 3) ≠ 0)]
  simp

private theorem evalR_faddeevSignVec_one (σ : ℝ) (ξ : R3) (k s : ℝ) :
    evalR (faddeevSignVec σ ξ k s) (cgoFrame ξ 1) = (σ * cgoAlpha k s : ℂ) := by
  unfold evalR faddeevSignVec
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    cgoFrame_inner_one, real_inner_self_eq_norm_sq, (cgoFrame ξ).orthonormal.1 1,
    (cgoFrame ξ).orthonormal.2 (by decide : (2 : Fin 3) ≠ 1)]
  simp

private theorem evalR_faddeevSignVec_two (σ : ℝ) (ξ : R3) (k s : ℝ) :
    evalR (faddeevSignVec σ ξ k s) (cgoFrame ξ 2) = Complex.I * (σ * cgoBeta ξ s : ℂ) := by
  unfold evalR faddeevSignVec
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    cgoFrame_inner_two, (cgoFrame ξ).orthonormal.2 (by decide : (1 : Fin 3) ≠ 2),
    real_inner_self_eq_norm_sq, (cgoFrame ξ).orthonormal.1 2]
  simp

/-- Leading `O(s)` coefficient of `faddeevEigG (faddeevSignVec σ ξ k s)`. -/
def leadSym (σ L : ℝ) (n : Fin 3 → ℤ) : ℂ :=
  2 * (σ : ℂ) * ((shiftedFreq L n 1 : ℂ) + Complex.I * (shiftedFreq L n 2 : ℂ))

theorem norm_leadSym_ge {σ L : ℝ} (hσ : |σ| = 1) (hL : 0 < L) (n : Fin 3 → ℤ) :
    2 * Real.pi / L ≤ ‖leadSym σ L n‖ := by
  unfold leadSym
  rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real,
    Real.norm_eq_abs, hσ, mul_one]
  have him : ((shiftedFreq L n 1 : ℂ) + Complex.I * (shiftedFreq L n 2 : ℂ)).im =
      shiftedFreq L n 2 := by simp
  have hge : |shiftedFreq L n 2| ≤
      ‖(shiftedFreq L n 1 : ℂ) + Complex.I * (shiftedFreq L n 2 : ℂ)‖ := by
    have h0 := Complex.abs_im_le_norm
      ((shiftedFreq L n 1 : ℂ) + Complex.I * (shiftedFreq L n 2 : ℂ))
    rwa [him] at h0
  calc 2 * Real.pi / L = 2 * (Real.pi / L) := by ring
    _ ≤ 2 * |shiftedFreq L n 2| :=
      mul_le_mul_of_nonneg_left (abs_shiftedFreq_two_ge hL n) (by norm_num)
    _ ≤ 2 * ‖(shiftedFreq L n 1 : ℂ) + Complex.I * (shiftedFreq L n 2 : ℂ)‖ :=
        mul_le_mul_of_nonneg_left hge (by norm_num)

theorem leadSym_ne_zero {σ L : ℝ} (hσ : |σ| = 1) (hL : 0 < L) (n : Fin 3 → ℤ) :
    leadSym σ L n ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (norm_leadSym_ge hσ hL n))

theorem norm_inv_leadSym_le {σ L : ℝ} (hσ : |σ| = 1) (hL : 0 < L) (n : Fin 3 → ℤ) :
    ‖(leadSym σ L n)⁻¹‖ ≤ L / (2 * Real.pi) := by
  rw [norm_inv]
  calc ‖leadSym σ L n‖⁻¹ ≤ (2 * Real.pi / L)⁻¹ :=
        inv_anti₀ (by positivity) (norm_leadSym_ge hσ hL n)
    _ = L / (2 * Real.pi) := by field_simp [hL.ne', Real.pi_pos.ne']

/-- Scaled perturbation term `faddeevEigG / s - leadSym` in `z = s⁻¹`. -/
def pertSym (σ : ℝ) (ξ : R3) (k s L : ℝ) (n : Fin 3 → ℤ) : ℂ :=
  faddeevEigG (faddeevSignVec σ ξ k s) (cgoFrame ξ) L n * (s : ℂ)⁻¹ - leadSym σ L n

/-- Constant (`s^0`) part of `faddeevEigG`, multiplying `z = s⁻¹` inside `pertSym`. -/
def pertB0 (ξ : R3) (L : ℝ) (n : Fin 3 → ℤ) : ℝ :=
  (∑ j : Fin 3, shiftedFreq L n j ^ 2) - ‖ξ‖ * shiftedFreq L n 0

/-- Coefficient of `z^{2j}` inside `pertPoly` coming from the Catalan square-root series. -/
def pertBj (σ : ℝ) (ξ : R3) (k L : ℝ) (n : Fin 3 → ℤ) (j : ℕ) : ℂ :=
  2 * (σ : ℂ) * (sqrtCoeff j : ℂ) *
    ((((k ^ 2) ^ j * shiftedFreq L n 1 : ℝ) : ℂ) +
      Complex.I * ((((‖ξ‖ ^ 2 / 4) ^ j * shiftedFreq L n 2 : ℝ) : ℂ)))

private theorem pertSym_eq (σ : ℝ) (ξ : R3) (k : ℝ) {s : ℝ} (hs : 0 < s) (L : ℝ)
    (n : Fin 3 → ℤ) :
    pertSym σ ξ k s L n =
      (pertB0 ξ L n : ℂ) * ((s : ℂ)⁻¹) +
        2 * (σ : ℂ) *
          (((Real.sqrt (1 + k ^ 2 * (s⁻¹) ^ 2) - 1 : ℝ) : ℂ) * (shiftedFreq L n 1 : ℂ) +
            Complex.I *
              ((Real.sqrt (1 + (‖ξ‖ ^ 2 / 4) * (s⁻¹) ^ 2) - 1 : ℝ) : ℂ) *
                (shiftedFreq L n 2 : ℂ)) := by
  have hα : cgoAlpha k s = s * Real.sqrt (1 + k ^ 2 * (s⁻¹) ^ 2) := by
    unfold cgoAlpha
    rw [show s ^ 2 + k ^ 2 = s ^ 2 * (1 + k ^ 2 * (s⁻¹) ^ 2) by field_simp [hs.ne'],
      Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  have hβ : cgoBeta ξ s = s * Real.sqrt (1 + (‖ξ‖ ^ 2 / 4) * (s⁻¹) ^ 2) := by
    unfold cgoBeta
    rw [show s ^ 2 + ‖ξ‖ ^ 2 / 4 = s ^ 2 * (1 + (‖ξ‖ ^ 2 / 4) * (s⁻¹) ^ 2) by
      field_simp [hs.ne'], Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  unfold pertSym faddeevEigG leadSym pertB0
  rw [Fin.sum_univ_three, Fin.sum_univ_three,
    evalR_faddeevSignVec_zero, evalR_faddeevSignVec_one, evalR_faddeevSignVec_two, hα, hβ]
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  push_cast
  field_simp [hsc]
  ring

/-- Polynomial truncation of `pertSym` in `z = s⁻¹`, keeping degrees `1` and `2j` (`1 ≤ j < d`). -/
def pertPoly (d : ℕ) (σ : ℝ) (ξ : R3) (k L : ℝ) (n : Fin 3 → ℤ) : Polynomial ℂ :=
  Polynomial.C (pertB0 ξ L n : ℂ) * Polynomial.X +
    ∑ j ∈ Finset.Ico 1 d, Polynomial.C (pertBj σ ξ k L n j) * Polynomial.X ^ (2 * j)

private theorem pertPoly_coeff_zero (d : ℕ) (σ : ℝ) (ξ : R3) (k L : ℝ) (n : Fin 3 → ℤ) :
    (pertPoly d σ ξ k L n).coeff 0 = 0 := by
  unfold pertPoly
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero,
    Polynomial.finsetSum_coeff, zero_add]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  rw [Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]

private theorem X_dvd_pertPoly (d : ℕ) (σ : ℝ) (ξ : R3) (k L : ℝ) (n : Fin 3 → ℤ) :
    Polynomial.X ∣ pertPoly d σ ξ k L n :=
  Polynomial.X_dvd_iff.mpr (pertPoly_coeff_zero d σ ξ k L n)

private theorem pertPoly_coeff_congr {d₁ d₂ r : ℕ} (h1 : r < d₁) (h2 : r < d₂)
    (σ : ℝ) (ξ : R3) (k L : ℝ) (n : Fin 3 → ℤ) :
    (pertPoly d₁ σ ξ k L n).coeff r = (pertPoly d₂ σ ξ k L n).coeff r := by
  unfold pertPoly
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff,
    Polynomial.coeff_X_pow]
  congr 1
  have hsum : ∀ d : ℕ, r < d →
      ∑ j ∈ Finset.Ico 1 d, pertBj σ ξ k L n j * (if r = 2 * j then (1 : ℂ) else 0) =
      if 1 ≤ r / 2 ∧ r = 2 * (r / 2) then pertBj σ ξ k L n (r / 2) else 0 := by
    intro d hd
    split_ifs with h
    · rw [Finset.sum_eq_single (r / 2)]
      · simp only [← h.2, ↓reduceIte, mul_one]
      · intro j _ hne; rw [ite_eq_right (by omega), mul_zero]
      · intro hnot
        exfalso; apply hnot
        exact Finset.mem_Ico.mpr ⟨h.1, by omega⟩
    · refine Finset.sum_eq_zero fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hne : r ≠ 2 * j := fun heq => h ⟨by omega, by omega⟩
      rw [ite_eq_right hne, mul_zero]
  rw [hsum d₁ h1, hsum d₂ h2]

private theorem coeff_pow_congr {P Q : Polynomial ℂ} {N : ℕ}
    (hPQ : ∀ r ≤ N, P.coeff r = Q.coeff r) (j : ℕ) :
    ∀ r ≤ N, (P ^ j).coeff r = (Q ^ j).coeff r := by
  induction j with
  | zero => intro r _; simp
  | succ j ih =>
    intro r hr
    rw [pow_succ, pow_succ, Polynomial.coeff_mul, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsum : p.1 + p.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [ih p.1 (by omega), hPQ p.2 (by omega)]

/-- Explicit constant bounding coefficients of `pertPoly` and `pertSym`. -/
def cPert (L : ℝ) : ℝ := 3 * (2 * Real.pi / L) + 3 * (2 * Real.pi / L) ^ 2

theorem cPert_pos {L : ℝ} (hL : 0 < L) : 0 < cPert L := by
  unfold cPert; positivity

private theorem norm_pertPoly_coeff_le {d : ℕ} {σ : ℝ} (hσ : |σ| = 1) (ξ : R3) (k : ℝ)
    {L : ℝ} (hL : 0 < L) (n : Fin 3 → ℤ) (r : ℕ) :
    ‖(pertPoly d σ ξ k L n).coeff r‖ ≤
      cPert L * latWeight3 n ^ 2 * (1 + |k| + ‖ξ‖) ^ r := by
  set B := 1 + |k| + ‖ξ‖
  set W := latWeight3 n
  have hB1 : 1 ≤ B := by dsimp [B]; linarith [abs_nonneg k, norm_nonneg ξ]
  have hW1 : 1 ≤ W := one_le_latWeight3 n
  have h2π : 0 < 2 * Real.pi / L := by positivity
  unfold pertPoly
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
    Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  by_cases hr1 : r = 1
  · subst hr1
    have hsum0 : ∑ j ∈ Finset.Ico 1 d,
        pertBj σ ξ k L n j * (if 1 = 2 * j then (1 : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have := (Finset.mem_Ico.mp hj).1
        rw [ite_eq_right (by omega), mul_zero]
    rw [hsum0, ite_eq_left rfl, mul_one, add_zero, Complex.norm_real, Real.norm_eq_abs, pow_one]
    unfold pertB0
    have hs3 : |∑ j : Fin 3, shiftedFreq L n j ^ 2| ≤ 3 * (2 * Real.pi / L) ^ 2 * W ^ 2 := by
      calc |∑ j : Fin 3, shiftedFreq L n j ^ 2|
          ≤ ∑ j : Fin 3, |shiftedFreq L n j ^ 2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin 3, (2 * Real.pi / L * W) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_shiftedFreq_le_latWeight3 hL n j) 2
        _ = 3 * (2 * Real.pi / L) ^ 2 * W ^ 2 := by simp; ring
    have h0 : |‖ξ‖ * shiftedFreq L n 0| ≤ ‖ξ‖ * ((2 * Real.pi / L) * W) := by
      rw [abs_mul, abs_of_nonneg (norm_nonneg ξ)]
      exact mul_le_mul_of_nonneg_left (abs_shiftedFreq_le_latWeight3 hL n 0) (norm_nonneg ξ)
    have h1 : |∑ j : Fin 3, shiftedFreq L n j ^ 2 - ‖ξ‖ * shiftedFreq L n 0| ≤
        3 * (2 * Real.pi / L) ^ 2 * W ^ 2 + (2 * Real.pi / L) * W * ‖ξ‖ := by
      calc _ ≤ |∑ j : Fin 3, shiftedFreq L n j ^ 2| + |‖ξ‖ * shiftedFreq L n 0| := abs_sub _ _
        _ ≤ _ := by linarith
    have hWle : W ≤ W ^ 2 := by nlinarith
    have hξB : ‖ξ‖ ≤ B := by dsimp [B]; linarith [abs_nonneg k]
    unfold cPert
    have hc1 : 3 * (2 * Real.pi / L) ^ 2 * W ^ 2 ≤
        3 * (2 * Real.pi / L) ^ 2 * W ^ 2 * B := le_mul_of_one_le_right (by positivity) hB1
    have hc2 : (2 * Real.pi / L) * W * ‖ξ‖ ≤
        3 * (2 * Real.pi / L) * W ^ 2 * B := by
      have h1 : (2 * Real.pi / L) * W * ‖ξ‖ ≤ (2 * Real.pi / L) * W ^ 2 * B :=
        mul_le_mul (mul_le_mul_of_nonneg_left hWle (by positivity)) hξB
          (norm_nonneg ξ) (by positivity)
      linarith [mul_nonneg (show 0 ≤ 2 * (2 * Real.pi / L) * W ^ 2 * B by positivity) zero_le_one]
    linarith [h1, hc1, hc2]
  · rw [ite_eq_right (Ne.symm hr1), mul_zero, zero_add]
    by_cases hmatch : ∃ j ∈ Finset.Ico 1 d, r = 2 * j
    · obtain ⟨j, hj, rfl⟩ := hmatch
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      rw [Finset.sum_eq_single j]
      · simp only [ite_true, mul_one]
        unfold pertBj
        rw [norm_mul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
          Complex.norm_real, Real.norm_eq_abs, hσ, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
        have hk2 : k ^ 2 ≤ B ^ 2 := by
          have : |k| ≤ B := by linarith [norm_nonneg ξ]
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg k) this 2
        have hξ2 : ‖ξ‖ ^ 2 / 4 ≤ B ^ 2 := by
          have : ‖ξ‖ ≤ B := by linarith [abs_nonneg k]
          nlinarith [norm_nonneg ξ]
        have hterm : ‖(((k ^ 2) ^ j * shiftedFreq L n 1 : ℝ) : ℂ) +
              Complex.I * (((‖ξ‖ ^ 2 / 4) ^ j * shiftedFreq L n 2 : ℝ) : ℂ)‖ ≤
            B ^ (2 * j) * (2 * (2 * Real.pi / L) * W) := by
          calc _ ≤ ‖(((k ^ 2) ^ j * shiftedFreq L n 1 : ℝ) : ℂ)‖ +
                ‖Complex.I * (((‖ξ‖ ^ 2 / 4) ^ j * shiftedFreq L n 2 : ℝ) : ℂ)‖ :=
                norm_add_le _ _
            _ = (k ^ 2) ^ j * |shiftedFreq L n 1| +
                (‖ξ‖ ^ 2 / 4) ^ j * |shiftedFreq L n 2| := by
                simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (pow_nonneg (sq_nonneg k) j),
                  abs_of_nonneg (pow_nonneg (by positivity : 0 ≤ ‖ξ‖ ^ 2 / 4) j)]
            _ ≤ (B ^ 2) ^ j * ((2 * Real.pi / L) * W) +
                (B ^ 2) ^ j * ((2 * Real.pi / L) * W) :=
                add_le_add
                  (mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) hk2 j)
                    (abs_shiftedFreq_le_latWeight3 hL n 1) (abs_nonneg _) (by positivity))
                  (mul_le_mul (pow_le_pow_left₀ (by positivity) hξ2 j)
                    (abs_shiftedFreq_le_latWeight3 hL n 2) (abs_nonneg _) (by positivity))
            _ = B ^ (2 * j) * (2 * (2 * Real.pi / L) * W) := by rw [← pow_mul]; ring
        have hWle : W ≤ W ^ 2 := by nlinarith
        calc 2 * |sqrtCoeff j| * _
            ≤ 2 * (1 / 2) * (B ^ (2 * j) * (2 * (2 * Real.pi / L) * W)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (abs_sqrtCoeff_le_half hj1) (by norm_num))
                hterm (norm_nonneg _) (by norm_num)
          _ = 2 * (2 * Real.pi / L) * W * B ^ (2 * j) := by ring
          _ ≤ cPert L * W ^ 2 * B ^ (2 * j) := by
              have hc : 2 * (2 * Real.pi / L) * W ≤ cPert L * W ^ 2 := by
                unfold cPert; nlinarith
              exact mul_le_mul_of_nonneg_right hc (by positivity)
      · intro i _ hne; rw [ite_eq_right (by omega), mul_zero]
      · intro hnot; exact absurd hj hnot
    · push Not at hmatch
      rw [Finset.sum_eq_zero fun j hj => by rw [ite_eq_right (hmatch j hj), mul_zero], norm_zero]
      have := cPert_pos hL; positivity

private theorem norm_coeff_pow_le {P : Polynomial ℂ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hP : ∀ r : ℕ, ‖P.coeff r‖ ≤ A * B ^ r) (j : ℕ) :
    ∀ r : ℕ, ‖(P ^ j).coeff r‖ ≤ ((r + 1 : ℝ) ^ j) * A ^ j * B ^ r := by
  induction j with
  | zero =>
    intro r
    simp only [pow_zero, one_mul, Polynomial.coeff_one]
    split_ifs with hr
    · subst hr; simp
    · rw [norm_zero]; positivity
  | succ j ih =>
    intro r
    rw [pow_succ, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => (P ^ j).coeff a * P.coeff b) r]
    calc ‖∑ i ∈ Finset.range (r + 1), (P ^ j).coeff i * P.coeff (r - i)‖
        ≤ ∑ i ∈ Finset.range (r + 1), ‖(P ^ j).coeff i‖ * ‖P.coeff (r - i)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => by rw [norm_mul])
      _ ≤ ∑ _i ∈ Finset.range (r + 1), ((r + 1 : ℝ) ^ j) * A ^ (j + 1) * B ^ r := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have h1 := ih i
          have h2 := hP (r - i)
          have hpowB : B ^ i * B ^ (r - i) = B ^ r := by rw [← pow_add, Nat.add_sub_cancel' hir]
          have hri : ((i + 1 : ℝ) ^ j) ≤ (r + 1 : ℝ) ^ j :=
            pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : i + 1 ≤ r + 1)) j
          calc ‖(P ^ j).coeff i‖ * ‖P.coeff (r - i)‖
              ≤ ((i + 1 : ℝ) ^ j * A ^ j * B ^ i) * (A * B ^ (r - i)) :=
                mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
            _ = (i + 1 : ℝ) ^ j * A ^ (j + 1) * (B ^ i * B ^ (r - i)) := by rw [pow_succ]; ring
            _ = (i + 1 : ℝ) ^ j * A ^ (j + 1) * B ^ r := by rw [hpowB]
            _ ≤ (r + 1 : ℝ) ^ j * A ^ (j + 1) * B ^ r := by
                have : 0 ≤ A ^ (j + 1) * B ^ r := by positivity
                nlinarith
      _ = ((r + 1 : ℝ) ^ (j + 1)) * A ^ (j + 1) * B ^ r := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ]
          push_cast; ring

/-- Inverse-symbol truncation polynomial `∑_{j < d} (-1)^j a^{-(j+1)} X (pertPoly d)^j`. -/
def faddeevInvPoly (d : ℕ) (σ : ℝ) (ξ : R3) (k L : ℝ) (n : Fin 3 → ℤ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range d,
    Polynomial.C ((-1 : ℂ) ^ j / leadSym σ L n ^ (j + 1)) *
      Polynomial.X * (pertPoly d σ ξ k L n) ^ j

/-- Canonical `s^{-p}` coefficient in the asymptotic expansion of `(faddeevEigG)⁻¹`,
independent of the truncation order `m > p`. -/
def faddeevInvCoeff (σ : ℝ) (ξ : R3) (k L : ℝ) (n : Fin 3 → ℤ) (p : ℕ) : ℂ :=
  (faddeevInvPoly p σ ξ k L n).coeff p

theorem faddeevInvPoly_coeff_eq {d p : ℕ} (hpd : p ≤ d) (σ : ℝ) (ξ : R3) (k L : ℝ)
    (n : Fin 3 → ℤ) :
    (faddeevInvPoly d σ ξ k L n).coeff p = faddeevInvCoeff σ ξ k L n p := by
  unfold faddeevInvCoeff faddeevInvPoly
  cases p with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Polynomial.coeff_zero,
      Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero, mul_zero]
  | succ p =>
    simp only [Polynomial.finsetSum_coeff]
    rw [← Finset.sum_range_add_sum_Ico _ hpd]
    have htail : ∑ j ∈ Finset.Ico (p + 1) d,
        (Polynomial.C ((-1 : ℂ) ^ j / leadSym σ L n ^ (j + 1)) *
          Polynomial.X * (pertPoly d σ ξ k L n) ^ j).coeff (p + 1) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj1 : p + 1 ≤ j := (Finset.mem_Ico.mp hj).1
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      have hdvd : Polynomial.X ^ j ∣ (pertPoly d σ ξ k L n) ^ j :=
        pow_dvd_pow_of_dvd (X_dvd_pertPoly d σ ξ k L n) j
      rw [Polynomial.X_pow_dvd_iff.mp hdvd p (by omega), mul_zero]
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjp : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
    congr 1
    exact coeff_pow_congr
      (fun r hr => pertPoly_coeff_congr (by omega) (by omega) σ ξ k L n) j p le_rfl

/-- Explicit constant bounding `faddeevInvCoeff` at order `p`. -/
def faddeevCoeffConst (p : ℕ) (L : ℝ) : ℝ :=
  ∑ j ∈ Finset.range p, (L / (2 * Real.pi)) ^ (j + 1) * (p : ℝ) ^ j * (cPert L) ^ j

theorem faddeevCoeffConst_nonneg (p : ℕ) {L : ℝ} (hL : 0 < L) :
    0 ≤ faddeevCoeffConst p L := by
  unfold faddeevCoeffConst
  have := cPert_pos hL
  positivity

/-- **Explicit weighted bound on each Faddeev inverse-symbol expansion coefficient.** -/
theorem norm_faddeevInvCoeff_le {σ : ℝ} (hσ : |σ| = 1) (ξ : R3) (k : ℝ) {L : ℝ} (hL : 0 < L)
    (n : Fin 3 → ℤ) {p : ℕ} (hp : 1 ≤ p) :
    ‖faddeevInvCoeff σ ξ k L n p‖ ≤
      faddeevCoeffConst p L * (1 + |k| + ‖ξ‖) ^ (p - 1) * latWeight3 n ^ (2 * (p - 1)) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  unfold faddeevInvCoeff faddeevInvPoly faddeevCoeffConst
  simp only [Polynomial.finsetSum_coeff, add_tsub_cancel_right]
  set B := 1 + |k| + ‖ξ‖
  set W := latWeight3 n
  have hB1 : 1 ≤ B := by dsimp [B]; linarith [abs_nonneg k, norm_nonneg ξ]
  have hW1 : 1 ≤ W := one_le_latWeight3 n
  have hcP := cPert_pos hL
  calc ‖∑ j ∈ Finset.range (q + 1),
          (Polynomial.C ((-1 : ℂ) ^ j / leadSym σ L n ^ (j + 1)) *
            Polynomial.X * (pertPoly (q + 1) σ ξ k L n) ^ j).coeff (q + 1)‖
      ≤ ∑ j ∈ Finset.range (q + 1),
          ‖((-1 : ℂ) ^ j / leadSym σ L n ^ (j + 1))‖ *
            ‖((pertPoly (q + 1) σ ξ k L n) ^ j).coeff q‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, norm_mul]
    _ ≤ ∑ j ∈ Finset.range (q + 1),
          (L / (2 * Real.pi)) ^ (j + 1) * ((q + 1 : ℝ) ^ j) * (cPert L) ^ j *
            B ^ q * W ^ (2 * q) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjq : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hlead : ‖(-1 : ℂ) ^ j / leadSym σ L n ^ (j + 1)‖ ≤
            (L / (2 * Real.pi)) ^ (j + 1) := by
          rw [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
            ← inv_pow, norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_inv_leadSym_le hσ hL n) (j + 1)
        have hpc := norm_coeff_pow_le (by positivity) (by positivity)
          (norm_pertPoly_coeff_le (d := q + 1) hσ ξ k hL n) j q
        have hWpow : (W ^ 2) ^ j ≤ W ^ (2 * q) := by
          rw [← pow_mul]; exact pow_le_pow_right₀ hW1 (by omega)
        calc _ ≤ (L / (2 * Real.pi)) ^ (j + 1) *
              (((q + 1 : ℝ) ^ j) * (cPert L * W ^ 2) ^ j * B ^ q) :=
              mul_le_mul hlead hpc (norm_nonneg _) (by positivity)
          _ = (L / (2 * Real.pi)) ^ (j + 1) * ((q + 1 : ℝ) ^ j) * (cPert L) ^ j *
              B ^ q * (W ^ 2) ^ j := by rw [mul_pow]; ring
          _ ≤ (L / (2 * Real.pi)) ^ (j + 1) * ((q + 1 : ℝ) ^ j) * (cPert L) ^ j *
              B ^ q * W ^ (2 * q) :=
              mul_le_mul_of_nonneg_left hWpow (by positivity)
    _ = _ := by
        rw [Finset.sum_mul, Finset.sum_mul]
        push_cast; rfl

private theorem norm_pertSym_le {σ : ℝ} (hσ : |σ| = 1) (ξ : R3) (k : ℝ) {s L : ℝ}
    (hL : 0 < L) (hs : 2 * (1 + |k| + ‖ξ‖) ≤ s) (n : Fin 3 → ℤ) :
    ‖pertSym σ ξ k s L n‖ ≤
      cPert L * latWeight3 n ^ 2 * (1 + |k| + ‖ξ‖) * s⁻¹ := by
  set B := 1 + |k| + ‖ξ‖
  set W := latWeight3 n
  have hB1 : 1 ≤ B := by dsimp [B]; linarith [abs_nonneg k, norm_nonneg ξ]
  have hs_pos : 0 < s := by linarith [hB1]
  have hBz : B * s⁻¹ ≤ 1 / 2 := by rw [mul_inv_le_iff₀ hs_pos]; linarith
  have hsqrt_le : ∀ t : ℝ, 0 ≤ t → Real.sqrt (1 + t) - 1 ≤ t := fun t ht => by
    have : Real.sqrt (1 + t) ≤ 1 + t :=
      (Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩
    linarith
  have hk_half : 0 ≤ k ^ 2 * (s⁻¹) ^ 2 ∧ k ^ 2 * (s⁻¹) ^ 2 ≤ (1 / 2) * (B * s⁻¹) := by
    refine ⟨by positivity, ?_⟩
    have : k ^ 2 * (s⁻¹) ^ 2 ≤ (B * s⁻¹) ^ 2 := by
      have hkB : |k| ≤ B := by dsimp [B]; linarith [norm_nonneg ξ]
      rw [mul_pow, ← sq_abs k]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg k) hkB 2) (by positivity)
    nlinarith [show 0 ≤ B * s⁻¹ by positivity]
  have hξ_half :
      0 ≤ (‖ξ‖ ^ 2 / 4) * (s⁻¹) ^ 2 ∧ (‖ξ‖ ^ 2 / 4) * (s⁻¹) ^ 2 ≤ (1 / 2) * (B * s⁻¹) := by
    refine ⟨by positivity, ?_⟩
    have : (‖ξ‖ ^ 2 / 4) * (s⁻¹) ^ 2 ≤ (B * s⁻¹) ^ 2 := by
      have hξB : ‖ξ‖ ≤ B := by dsimp [B]; linarith [abs_nonneg k]
      rw [mul_pow]
      have hsq : ‖ξ‖ ^ 2 / 4 ≤ B ^ 2 := by
        nlinarith [pow_le_pow_left₀ (norm_nonneg ξ) hξB 2, sq_nonneg ‖ξ‖]
      exact mul_le_mul_of_nonneg_right hsq (by positivity)
    nlinarith [show 0 ≤ B * s⁻¹ by positivity]
  rw [pertSym_eq σ ξ k hs_pos L n]
  have hW1 : 1 ≤ W := one_le_latWeight3 n
  have hWle : W ≤ W ^ 2 := by nlinarith
  have h2π : 0 < 2 * Real.pi / L := by positivity
  have hb0 : ‖(pertB0 ξ L n : ℂ) * ((s : ℂ)⁻¹)‖ ≤
      (3 * (2 * Real.pi / L) ^ 2 * W ^ 2 + 2 * Real.pi / L * W * ‖ξ‖) * s⁻¹ := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    unfold pertB0
    have hs3 : |∑ j : Fin 3, shiftedFreq L n j ^ 2| ≤ 3 * (2 * Real.pi / L) ^ 2 * W ^ 2 := by
      calc |∑ j : Fin 3, shiftedFreq L n j ^ 2|
          ≤ ∑ j : Fin 3, |shiftedFreq L n j ^ 2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin 3, (2 * Real.pi / L * W) ^ 2 := Finset.sum_le_sum fun j _ => by
            rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_shiftedFreq_le_latWeight3 hL n j) 2
        _ = 3 * (2 * Real.pi / L) ^ 2 * W ^ 2 := by simp; ring
    have h0 : |‖ξ‖ * shiftedFreq L n 0| ≤ ‖ξ‖ * (2 * Real.pi / L * W) := by
      rw [abs_mul, abs_of_nonneg (norm_nonneg ξ)]
      exact mul_le_mul_of_nonneg_left (abs_shiftedFreq_le_latWeight3 hL n 0) (norm_nonneg ξ)
    linarith [abs_sub (∑ j : Fin 3, shiftedFreq L n j ^ 2) (‖ξ‖ * shiftedFreq L n 0)]
  have hsq : ‖2 * (σ : ℂ) *
      (((Real.sqrt (1 + k ^ 2 * (s⁻¹) ^ 2) - 1 : ℝ) : ℂ) * (shiftedFreq L n 1 : ℂ) +
        Complex.I * ((Real.sqrt (1 + (‖ξ‖ ^ 2 / 4) * (s⁻¹) ^ 2) - 1 : ℝ) : ℂ) *
          (shiftedFreq L n 2 : ℂ))‖ ≤
      2 * (2 * Real.pi / L) * W * B * s⁻¹ := by
    rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real,
      Real.norm_eq_abs, hσ, mul_one]
    have h1 := norm_add_le
      (((Real.sqrt (1 + k ^ 2 * (s⁻¹) ^ 2) - 1 : ℝ) : ℂ) * (shiftedFreq L n 1 : ℂ))
      (Complex.I * ((Real.sqrt (1 + (‖ξ‖ ^ 2 / 4) * (s⁻¹) ^ 2) - 1 : ℝ) : ℂ) *
        (shiftedFreq L n 2 : ℂ))
    have ht1 : ‖((Real.sqrt (1 + k ^ 2 * (s⁻¹) ^ 2) - 1 : ℝ) : ℂ) * (shiftedFreq L n 1 : ℂ)‖ ≤
        (1 / 2 * (B * s⁻¹)) * ((2 * Real.pi / L) * W) := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have hnn : 0 ≤ Real.sqrt (1 + k ^ 2 * (s⁻¹) ^ 2) - 1 := by
        have h1 : (1 : ℝ) ≤ Real.sqrt (1 + k ^ 2 * (s⁻¹) ^ 2) :=
          Real.one_le_sqrt.mpr (by linarith [hk_half.1])
        linarith
      rw [abs_of_nonneg hnn]
      exact mul_le_mul ((hsqrt_le _ hk_half.1).trans hk_half.2)
        (abs_shiftedFreq_le_latWeight3 hL n 1) (abs_nonneg _) (by positivity)
    have ht2 : ‖Complex.I * ((Real.sqrt (1 + (‖ξ‖ ^ 2 / 4) * (s⁻¹) ^ 2) - 1 : ℝ) : ℂ) *
        (shiftedFreq L n 2 : ℂ)‖ ≤ (1 / 2 * (B * s⁻¹)) * ((2 * Real.pi / L) * W) := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      have hnn : 0 ≤ Real.sqrt (1 + (‖ξ‖ ^ 2 / 4) * (s⁻¹) ^ 2) - 1 := by
        have h1 : (1 : ℝ) ≤ Real.sqrt (1 + (‖ξ‖ ^ 2 / 4) * (s⁻¹) ^ 2) :=
          Real.one_le_sqrt.mpr (by linarith [hξ_half.1])
        linarith
      rw [abs_of_nonneg hnn]
      exact mul_le_mul ((hsqrt_le _ hξ_half.1).trans hξ_half.2)
        (abs_shiftedFreq_le_latWeight3 hL n 2) (abs_nonneg _) (by positivity)
    linarith
  have hξB : ‖ξ‖ ≤ B := by dsimp [B]; linarith [abs_nonneg k]
  calc _ ≤ (3 * (2 * Real.pi / L) ^ 2 * W ^ 2 + 2 * Real.pi / L * W * ‖ξ‖) * s⁻¹ +
          2 * (2 * Real.pi / L) * W * B * s⁻¹ := (norm_add_le _ _).trans (add_le_add hb0 hsq)
    _ ≤ cPert L * W ^ 2 * B * s⁻¹ := by
        unfold cPert
        have h1 : 3 * (2 * Real.pi / L) ^ 2 * W ^ 2 ≤
            3 * (2 * Real.pi / L) ^ 2 * W ^ 2 * B := le_mul_of_one_le_right (by positivity) hB1
        have h2 : 2 * Real.pi / L * W * ‖ξ‖ + 2 * (2 * Real.pi / L) * W * B ≤
            3 * (2 * Real.pi / L) * W ^ 2 * B := by
          have hξ' : 2 * Real.pi / L * W * ‖ξ‖ ≤ 2 * Real.pi / L * W * B :=
            mul_le_mul_of_nonneg_left hξB (by positivity)
          have hB' : 3 * (2 * Real.pi / L) * W * B ≤ 3 * (2 * Real.pi / L) * W ^ 2 * B :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWle (by positivity))
              (by linarith [hB1])
          linarith
        have hs_nn : 0 ≤ s⁻¹ := by positivity
        nlinarith

private theorem norm_pertPoly_eval_le {d : ℕ} {σ : ℝ} (hσ : |σ| = 1) (ξ : R3) (k : ℝ)
    {s L : ℝ} (hL : 0 < L) (hs : 2 * (1 + |k| + ‖ξ‖) ≤ s) (n : Fin 3 → ℤ) :
    ‖(pertPoly d σ ξ k L n).eval ((s : ℂ)⁻¹)‖ ≤
      2 * cPert L * latWeight3 n ^ 2 * (1 + |k| + ‖ξ‖) * s⁻¹ := by
  set B := 1 + |k| + ‖ξ‖
  set W := latWeight3 n
  have hB1 : 1 ≤ B := by dsimp [B]; linarith [abs_nonneg k, norm_nonneg ξ]
  have hs_pos : 0 < s := by linarith [hB1]
  have hBz : B * s⁻¹ ≤ 1 / 2 := by rw [mul_inv_le_iff₀ hs_pos]; linarith
  have hcP := cPert_pos hL
  rw [Polynomial.eval_eq_sum_range]
  have hgeom2 : ∀ N : ℕ,
      ∑ r ∈ Finset.range (N + 1),
        (if r = 0 then (0 : ℝ) else (1 / 2 : ℝ) ^ (r - 1)) ≤ 2 := by
    intro N
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, add_tsub_cancel_right]
    have hg : ∀ k : ℕ, ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    have : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
    linarith [hg N]
  have hsum2 : ‖∑ r ∈ Finset.range ((pertPoly d σ ξ k L n).natDegree + 1),
      (pertPoly d σ ξ k L n).coeff r * ((s : ℂ)⁻¹) ^ r‖ ≤
      (cPert L * W ^ 2 * B * s⁻¹) *
        ∑ r ∈ Finset.range ((pertPoly d σ ξ k L n).natDegree + 1),
          (if r = 0 then (0 : ℝ) else (1 / 2 : ℝ) ^ (r - 1)) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    cases r with
    | zero => simp [pertPoly_coeff_zero]
    | succ r =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, add_tsub_cancel_right]
      rw [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
      have hc := norm_pertPoly_coeff_le (d := d) hσ ξ k hL n (r + 1)
      calc _ ≤ (cPert L * W ^ 2 * B ^ (r + 1)) * (s⁻¹) ^ (r + 1) :=
            mul_le_mul_of_nonneg_right hc (by positivity)
        _ = (cPert L * W ^ 2 * B * s⁻¹) * (B * s⁻¹) ^ r := by
            rw [pow_succ, pow_succ, mul_pow]; ring
        _ ≤ (cPert L * W ^ 2 * B * s⁻¹) * (1 / 2 : ℝ) ^ r :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hBz r) (by positivity)
  refine hsum2.trans ?_
  have hfin := hgeom2 (pertPoly d σ ξ k L n).natDegree
  have hposA : 0 ≤ cPert L * W ^ 2 * B * s⁻¹ := by positivity
  exact (mul_le_mul_of_nonneg_left hfin hposA).trans_eq (by ring)

private theorem norm_pertSym_sub_eval_le {m : ℕ} (hm : 2 ≤ m) {σ : ℝ} (hσ : |σ| = 1)
    (ξ : R3) (k : ℝ) {s L : ℝ} (hL : 0 < L) (hs : 2 * (1 + |k| + ‖ξ‖) ≤ s) (n : Fin 3 → ℤ) :
    ‖pertSym σ ξ k s L n - (pertPoly m σ ξ k L n).eval ((s : ℂ)⁻¹)‖ ≤
      (4 * (m : ℝ) * (2 * m + 1) * (2 * Real.pi / L)) * latWeight3 n *
        ((1 + |k| + ‖ξ‖) * s⁻¹) ^ (m - 1) := by
  set B := 1 + |k| + ‖ξ‖
  set W := latWeight3 n
  have hB1 : 1 ≤ B := by dsimp [B]; linarith [abs_nonneg k, norm_nonneg ξ]
  have hs_pos : 0 < s := by linarith [hB1]
  have hBz0 : 0 ≤ B * s⁻¹ := by positivity
  have hBz : B * s⁻¹ ≤ 1 / 2 := by rw [mul_inv_le_iff₀ hs_pos]; linarith
  have hk_t0 : 0 ≤ k ^ 2 * (s⁻¹) ^ 2 := by positivity
  have hk_t1 : k ^ 2 * (s⁻¹) ^ 2 ≤ 1 / 2 := by
    have hkB : |k| ≤ B := by linarith [norm_nonneg ξ]
    have : k ^ 2 * (s⁻¹) ^ 2 ≤ (B * s⁻¹) ^ 2 := by
      rw [mul_pow, ← sq_abs k]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg k) hkB 2) (by positivity)
    nlinarith
  have hξ_t0 : 0 ≤ (‖ξ‖ ^ 2 / 4) * (s⁻¹) ^ 2 := by positivity
  have hξ_t1 : (‖ξ‖ ^ 2 / 4) * (s⁻¹) ^ 2 ≤ 1 / 2 := by
    have hξB : ‖ξ‖ ≤ B := by dsimp [B]; linarith [abs_nonneg k]
    have : (‖ξ‖ ^ 2 / 4) * (s⁻¹) ^ 2 ≤ (B * s⁻¹) ^ 2 := by
      rw [mul_pow]
      have hsq : ‖ξ‖ ^ 2 / 4 ≤ B ^ 2 := by
        nlinarith [pow_le_pow_left₀ (norm_nonneg ξ) hξB 2, sq_nonneg ‖ξ‖]
      exact mul_le_mul_of_nonneg_right hsq (by positivity)
    nlinarith
  have heval_eq : (pertPoly m σ ξ k L n).eval ((s : ℂ)⁻¹) =
      (pertB0 ξ L n : ℂ) * ((s : ℂ)⁻¹) +
        2 * (σ : ℂ) *
          (((sqrtPoly (m - 1) (k ^ 2 * (s⁻¹) ^ 2) - 1 : ℝ) : ℂ) * (shiftedFreq L n 1 : ℂ) +
            Complex.I *
              ((sqrtPoly (m - 1) ((‖ξ‖ ^ 2 / 4) * (s⁻¹) ^ 2) - 1 : ℝ) : ℂ) *
                (shiftedFreq L n 2 : ℂ)) := by
    unfold pertPoly
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      eval_finsetSum]
    congr 1
    rw [show m = (m - 1) + 1 by omega, sqrtPoly_sub_one, sqrtPoly_sub_one]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      pertBj, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Finset.sum_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rw [show ((s : ℂ)⁻¹) ^ (2 * j) = (((s : ℂ)⁻¹) ^ 2) ^ j by rw [pow_mul]]
    simp only [mul_pow]
    ring
  rw [pertSym_eq σ ξ k hs_pos L n, heval_eq]
  have hdiff :
      ((pertB0 ξ L n : ℂ) * ((s : ℂ)⁻¹) +
        2 * (σ : ℂ) *
          (((Real.sqrt (1 + k ^ 2 * (s⁻¹) ^ 2) - 1 : ℝ) : ℂ) * (shiftedFreq L n 1 : ℂ) +
            Complex.I * ((Real.sqrt (1 + (‖ξ‖ ^ 2 / 4) * (s⁻¹) ^ 2) - 1 : ℝ) : ℂ) *
              (shiftedFreq L n 2 : ℂ))) -
      ((pertB0 ξ L n : ℂ) * ((s : ℂ)⁻¹) +
        2 * (σ : ℂ) *
          (((sqrtPoly (m - 1) (k ^ 2 * (s⁻¹) ^ 2) - 1 : ℝ) : ℂ) * (shiftedFreq L n 1 : ℂ) +
            Complex.I * ((sqrtPoly (m - 1) ((‖ξ‖ ^ 2 / 4) * (s⁻¹) ^ 2) - 1 : ℝ) : ℂ) *
              (shiftedFreq L n 2 : ℂ))) =
      2 * (σ : ℂ) *
        (((Real.sqrt (1 + k ^ 2 * (s⁻¹) ^ 2) - sqrtPoly (m - 1) (k ^ 2 * (s⁻¹) ^ 2) : ℝ) : ℂ) *
            (shiftedFreq L n 1 : ℂ) +
          Complex.I *
            ((Real.sqrt (1 + (‖ξ‖ ^ 2 / 4) * (s⁻¹) ^ 2) -
              sqrtPoly (m - 1) ((‖ξ‖ ^ 2 / 4) * (s⁻¹) ^ 2) : ℝ) : ℂ) *
            (shiftedFreq L n 2 : ℂ)) := by push_cast; ring
  rw [hdiff, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real,
    Real.norm_eq_abs, hσ, mul_one]
  have h1 := abs_sqrt_one_add_sub_sqrtPoly_le (m := m - 1) (by omega) hk_t0 hk_t1
  have h2 := abs_sqrt_one_add_sub_sqrtPoly_le (m := m - 1) (by omega) hξ_t0 hξ_t1
  have hc_le : ((m - 1 : ℕ) * (2 * (m - 1 : ℕ) + 1) : ℝ) ≤ (m : ℝ) * (2 * m + 1) := by
    have : (m - 1 : ℕ) ≤ m := by omega
    have h1' : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
    nlinarith
  have hk_pow : (k ^ 2 * (s⁻¹) ^ 2) ^ ((m - 1) + 1) ≤ (B * s⁻¹) ^ (m - 1) := by
    have hle1 : k ^ 2 * (s⁻¹) ^ 2 ≤ (B * s⁻¹) ^ 2 := by
      have hkB : |k| ≤ B := by dsimp [B]; linarith [norm_nonneg ξ]
      rw [mul_pow, ← sq_abs k]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg k) hkB 2) (by positivity)
    calc (k ^ 2 * (s⁻¹) ^ 2) ^ ((m - 1) + 1)
        ≤ ((B * s⁻¹) ^ 2) ^ m := by
          rw [show (m - 1) + 1 = m by omega]; exact pow_le_pow_left₀ hk_t0 hle1 m
      _ = (B * s⁻¹) ^ (2 * m) := by rw [← pow_mul]
      _ ≤ (B * s⁻¹) ^ (m - 1) := pow_le_pow_of_le_one hBz0 (by linarith) (by omega)
  have hξ_pow : ((‖ξ‖ ^ 2 / 4) * (s⁻¹) ^ 2) ^ ((m - 1) + 1) ≤ (B * s⁻¹) ^ (m - 1) := by
    have hle1 : (‖ξ‖ ^ 2 / 4) * (s⁻¹) ^ 2 ≤ (B * s⁻¹) ^ 2 := by
      have hξB : ‖ξ‖ ≤ B := by dsimp [B]; linarith [abs_nonneg k]
      rw [mul_pow]
      have hsq : ‖ξ‖ ^ 2 / 4 ≤ B ^ 2 := by
        nlinarith [pow_le_pow_left₀ (norm_nonneg ξ) hξB 2, sq_nonneg ‖ξ‖]
      exact mul_le_mul_of_nonneg_right hsq (by positivity)
    calc ((‖ξ‖ ^ 2 / 4) * (s⁻¹) ^ 2) ^ ((m - 1) + 1)
        ≤ ((B * s⁻¹) ^ 2) ^ m := by
          rw [show (m - 1) + 1 = m by omega]; exact pow_le_pow_left₀ hξ_t0 hle1 m
      _ = (B * s⁻¹) ^ (2 * m) := by rw [← pow_mul]
      _ ≤ (B * s⁻¹) ^ (m - 1) := pow_le_pow_of_le_one hBz0 (by linarith) (by omega)
  have htri := norm_add_le
    (((Real.sqrt (1 + k ^ 2 * (s⁻¹) ^ 2) - sqrtPoly (m - 1) (k ^ 2 * (s⁻¹) ^ 2) : ℝ) : ℂ) *
      (shiftedFreq L n 1 : ℂ))
    (Complex.I * ((Real.sqrt (1 + (‖ξ‖ ^ 2 / 4) * (s⁻¹) ^ 2) -
      sqrtPoly (m - 1) ((‖ξ‖ ^ 2 / 4) * (s⁻¹) ^ 2) : ℝ) : ℂ) * (shiftedFreq L n 2 : ℂ))
  have ht1 : ‖((Real.sqrt (1 + k ^ 2 * (s⁻¹) ^ 2) -
        sqrtPoly (m - 1) (k ^ 2 * (s⁻¹) ^ 2) : ℝ) : ℂ) * (shiftedFreq L n 1 : ℂ)‖ ≤
      ((m : ℝ) * (2 * m + 1)) * (B * s⁻¹) ^ (m - 1) * ((2 * Real.pi / L) * W) := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul (h1.trans ?_) (abs_shiftedFreq_le_latWeight3 hL n 1) (abs_nonneg _)
      (by positivity)
    exact mul_le_mul hc_le hk_pow (by positivity) (by positivity)
  have ht2 : ‖Complex.I * ((Real.sqrt (1 + (‖ξ‖ ^ 2 / 4) * (s⁻¹) ^ 2) -
        sqrtPoly (m - 1) ((‖ξ‖ ^ 2 / 4) * (s⁻¹) ^ 2) : ℝ) : ℂ) * (shiftedFreq L n 2 : ℂ)‖ ≤
      ((m : ℝ) * (2 * m + 1)) * (B * s⁻¹) ^ (m - 1) * ((2 * Real.pi / L) * W) := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul (h2.trans ?_) (abs_shiftedFreq_le_latWeight3 hL n 2) (abs_nonneg _)
      (by positivity)
    exact mul_le_mul hc_le hξ_pow (by positivity) (by positivity)
  linarith

private lemma norm_pow_sub_pow_le (x y : ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (j : ℕ) :
    ‖x ^ j - y ^ j‖ ≤ (j : ℝ) * M ^ (j - 1) * ‖x - y‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hsplit : x ^ (j + 1) - y ^ (j + 1) = x * (x ^ j - y ^ j) + (x - y) * y ^ j := by
      rw [pow_succ', pow_succ']; ring
    rw [hsplit]
    have h1 : ‖x * (x ^ j - y ^ j)‖ ≤ M * ((j : ℝ) * M ^ (j - 1) * ‖x - y‖) := by
      rw [norm_mul]; exact mul_le_mul hx ih (norm_nonneg _) hM
    have h2 : ‖(x - y) * y ^ j‖ ≤ ‖x - y‖ * M ^ j := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy j) (norm_nonneg _)
    cases j with
    | zero => simp
    | succ k =>
      have hMpow : M * M ^ k = M ^ (k + 1) := by rw [pow_succ']
      calc ‖x * (x ^ (k + 1) - y ^ (k + 1)) + (x - y) * y ^ (k + 1)‖
          ≤ M * (((k + 1 : ℕ) : ℝ) * M ^ k * ‖x - y‖) + ‖x - y‖ * M ^ (k + 1) :=
            (norm_add_le _ _).trans (add_le_add h1 h2)
        _ = ((k + 1 + 1 : ℕ) : ℝ) * M ^ (k + 1) * ‖x - y‖ := by
            push_cast; rw [← hMpow]; ring

/-- Explicit constant for the remainder of the order-`m` Faddeev inverse-symbol expansion. -/
def faddeevRemConst (m : ℕ) (L : ℝ) : ℝ :=
  if m ≤ 1 then L / (2 * Real.pi)
  else
    (L / (2 * Real.pi)) ^ m * (cPert L) ^ (m - 1) +
    (∑ j ∈ Finset.range (m - 1),
      (L / (2 * Real.pi)) ^ (j + 1) * (j : ℝ) * (2 * cPert L) ^ (j - 1) *
        (4 * (m : ℝ) * (2 * m + 1) * (2 * Real.pi / L))) +
    (∑ j ∈ Finset.range (m - 1),
      (L / (2 * Real.pi)) ^ (j + 1) * (2 * (m : ℝ) * m + 1) *
        ((2 * (m : ℝ) * m + 1) ^ j * (cPert L) ^ j))

theorem faddeevRemConst_nonneg (m : ℕ) {L : ℝ} (hL : 0 < L) :
    0 ≤ faddeevRemConst m L := by
  unfold faddeevRemConst
  have := cPert_pos hL
  split_ifs <;> positivity

/-- **Uniform weighted `O(s^{-m})` expansion of `(faddeevEigG)⁻¹`:** holds for all `n ∈ ℤ³`,
`m ≥ 1`, `|σ| = 1`, and `s ≥ 2 (1 + |k| + ‖ξ‖)`. -/
theorem norm_inv_faddeevEigG_sub_expansion_le {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : |σ| = 1)
    (ξ : R3) (k : ℝ) {s L : ℝ} (hL : 0 < L) (hs : 2 * (1 + |k| + ‖ξ‖) ≤ s) (n : Fin 3 → ℤ) :
    ‖(faddeevEigG (faddeevSignVec σ ξ k s) (cgoFrame ξ) L n)⁻¹ -
        ∑ p ∈ Finset.Ico 1 m, faddeevInvCoeff σ ξ k L n p * ((s : ℂ)⁻¹) ^ p‖ ≤
      faddeevRemConst m L * (1 + |k| + ‖ξ‖) ^ (m - 1) * latWeight3 n ^ (2 * (m - 1)) / s ^ m := by
  set B := 1 + |k| + ‖ξ‖
  set W := latWeight3 n
  have hB1 : 1 ≤ B := by dsimp [B]; linarith [abs_nonneg k, norm_nonneg ξ]
  have hW1 : 1 ≤ W := one_le_latWeight3 n
  have hs_pos : 0 < s := by linarith [hB1]
  have hBz : B * s⁻¹ ≤ 1 / 2 := by rw [mul_inv_le_iff₀ hs_pos]; linarith
  have hcP := cPert_pos hL
  by_cases hm1 : m = 1
  · subst hm1
    simp only [Finset.Ico_self, Finset.sum_empty, sub_zero, tsub_self, pow_zero, mul_one, pow_one,
      faddeevRemConst, le_refl, ↓reduceIte]
    exact (norm_inv_faddeevEigG_le
      (admissible_faddeevSignVec hσ ξ k hs_pos) hL n).trans_eq (by ring)
  have hm2 : 2 ≤ m := by omega
  set K := m - 1
  set a := leadSym σ L n
  set b := pertSym σ ξ k s L n
  set z : ℂ := (s : ℂ)⁻¹
  set P := pertPoly m σ ξ k L n
  have ha_ne : a ≠ 0 := leadSym_ne_zero hσ hL n
  have hlam_eq : faddeevEigG (faddeevSignVec σ ξ k s) (cgoFrame ξ) L n = (s : ℂ) * (a + b) := by
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    unfold a b pertSym; field_simp [hsc]; ring
  have hlam_ge : 2 * Real.pi * s / L ≤ ‖faddeevEigG (faddeevSignVec σ ξ k s) (cgoFrame ξ) L n‖ :=
    norm_faddeevEigG_ge (admissible_faddeevSignVec hσ ξ k hs_pos) hL n
  have hab_ge : 2 * Real.pi / L ≤ ‖a + b‖ := by
    rw [hlam_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos] at hlam_ge
    have : (2 * Real.pi / L) * s ≤ ‖a + b‖ * s := by
      linarith [hlam_ge, show (2 * Real.pi / L) * s = 2 * Real.pi * s / L by ring]
    exact le_of_mul_le_mul_right this hs_pos
  have hab_ne : a + b ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hab_ge)
  have hinv_ab : ‖(a + b)⁻¹‖ ≤ L / (2 * Real.pi) := by
    rw [norm_inv]
    calc ‖a + b‖⁻¹ ≤ (2 * Real.pi / L)⁻¹ := inv_anti₀ (by positivity) hab_ge
      _ = L / (2 * Real.pi) := by field_simp [hL.ne', Real.pi_pos.ne']
  have hinv_a : ‖a⁻¹‖ ≤ L / (2 * Real.pi) := norm_inv_leadSym_le hσ hL n
  have hgeom := inv_add_eq_geom_sum_add_rem ha_ne hab_ne K
  have hdecomp' :
      (faddeevEigG (faddeevSignVec σ ξ k s) (cgoFrame ξ) L n)⁻¹ -
          ∑ p ∈ Finset.Ico 1 m, faddeevInvCoeff σ ξ k L n p * z ^ p =
        ((-1 : ℂ) ^ K * z * b ^ K / (a ^ K * (a + b))) +
        (∑ j ∈ Finset.range K, (-1 : ℂ) ^ j / a ^ (j + 1) * z * (b ^ j - (P.eval z) ^ j)) +
        ((∑ j ∈ Finset.range K, (-1 : ℂ) ^ j / a ^ (j + 1) * z * (P.eval z) ^ j) -
          ∑ p ∈ Finset.Ico 1 m, faddeevInvCoeff σ ξ k L n p * z ^ p) := by
    rw [hlam_eq, mul_inv, mul_comm ((s : ℂ)⁻¹), hgeom, add_mul]
    have hsum_eq : (∑ j ∈ Finset.range K, (-1 : ℂ) ^ j * b ^ j / a ^ (j + 1)) * ((s : ℂ)⁻¹) =
        ∑ j ∈ Finset.range K, (-1 : ℂ) ^ j / a ^ (j + 1) * z * b ^ j := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by dsimp [z]; ring
    rw [hsum_eq]
    have hsplit : ∑ j ∈ Finset.range K, (-1 : ℂ) ^ j / a ^ (j + 1) * z * b ^ j =
        (∑ j ∈ Finset.range K, (-1 : ℂ) ^ j / a ^ (j + 1) * z * (b ^ j - (P.eval z) ^ j)) +
        (∑ j ∈ Finset.range K, (-1 : ℂ) ^ j / a ^ (j + 1) * z * (P.eval z) ^ j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    have : (-1 : ℂ) ^ K * b ^ K / (a ^ K * (a + b)) * z =
        (-1 : ℂ) ^ K * z * b ^ K / (a ^ K * (a + b)) := by ring
    rw [this]; ring
  rw [hdecomp']
  have hb_bd : ‖b‖ ≤ cPert L * W ^ 2 * B * s⁻¹ := norm_pertSym_le hσ ξ k hL hs n
  have hP_bd : ‖P.eval z‖ ≤ 2 * cPert L * W ^ 2 * B * s⁻¹ :=
    norm_pertPoly_eval_le hσ ξ k hL hs n
  have hz_norm : ‖z‖ = s⁻¹ := by
    simp [z, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
  -- Term 1: geometric remainder
  have hT1 : ‖(-1 : ℂ) ^ K * z * b ^ K / (a ^ K * (a + b))‖ ≤
      (L / (2 * Real.pi)) ^ m * (cPert L) ^ K * B ^ K * W ^ (2 * K) / s ^ m := by
    have h1 : (-1 : ℂ) ^ K * z * b ^ K / (a ^ K * (a + b)) =
        (-1 : ℂ) ^ K * z * b ^ K * (a⁻¹) ^ K * (a + b)⁻¹ := by
      rw [div_eq_mul_inv, mul_inv, ← inv_pow]; ring
    rw [h1, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, hz_norm, norm_pow, norm_pow]
    calc s⁻¹ * ‖b‖ ^ K * ‖a⁻¹‖ ^ K * ‖(a + b)⁻¹‖
        ≤ s⁻¹ * (cPert L * W ^ 2 * B * s⁻¹) ^ K * (L / (2 * Real.pi)) ^ K *
            (L / (2 * Real.pi)) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hb_bd K) (by positivity))
            (pow_le_pow_left₀ (norm_nonneg _) hinv_a K) (by positivity) (by positivity))
            hinv_ab (norm_nonneg _) (by positivity)
      _ = (L / (2 * Real.pi)) ^ (K + 1) * (cPert L) ^ K * B ^ K * (W ^ 2) ^ K *
            (s⁻¹) ^ (K + 1) := by simp only [mul_pow, pow_succ]; ring
      _ = (L / (2 * Real.pi)) ^ m * (cPert L) ^ K * B ^ K * W ^ (2 * K) / s ^ m := by
          rw [show K + 1 = m by omega, ← pow_mul, inv_pow, div_eq_mul_inv]
          ring
  -- Term 2: Catalan sqrt approximation error
  have hT2 : ‖∑ j ∈ Finset.range K, (-1 : ℂ) ^ j / a ^ (j + 1) * z * (b ^ j - (P.eval z) ^ j)‖ ≤
      (∑ j ∈ Finset.range K,
        (L / (2 * Real.pi)) ^ (j + 1) * (j : ℝ) * (2 * cPert L) ^ (j - 1) *
          (4 * (m : ℝ) * (2 * m + 1) * (2 * Real.pi / L))) *
      B ^ K * W ^ (2 * K) / s ^ m := by
    have herr := norm_pertSym_sub_eval_le hm2 hσ ξ k hL hs n
    have hb_bd2 : ‖b‖ ≤ 2 * cPert L * W ^ 2 * B * s⁻¹ := by
      have : 0 ≤ cPert L * W ^ 2 * B * s⁻¹ := by positivity
      linarith
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hjK : j < K := Finset.mem_range.mp hj
    rw [norm_mul, norm_mul, hz_norm]
    have hlead : ‖(-1 : ℂ) ^ j / a ^ (j + 1)‖ ≤ (L / (2 * Real.pi)) ^ (j + 1) := by
      rw [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        ← inv_pow, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hinv_a (j + 1)
    have hpowd := norm_pow_sub_pow_le b (P.eval z) (by positivity) hb_bd2 hP_bd j
    cases j with
    | zero => simp
    | succ r =>
      have hWpow : (W ^ 2) ^ r * W ≤ W ^ (2 * K) := by
        rw [← pow_mul, ← pow_succ]; exact pow_le_pow_right₀ hW1 (by omega)
      have hBzpow : (B * s⁻¹) ^ r * (B * s⁻¹) ^ K ≤ (B * s⁻¹) ^ K := by
        have : (B * s⁻¹) ^ r ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
        nlinarith [show 0 ≤ (B * s⁻¹) ^ K by positivity]
      calc ‖(-1 : ℂ) ^ (r + 1) / a ^ (r + 2)‖ * s⁻¹ * ‖b ^ (r + 1) - P.eval z ^ (r + 1)‖
          ≤ (L / (2 * Real.pi)) ^ (r + 2) * s⁻¹ *
              (((r + 1 : ℕ) : ℝ) * (2 * cPert L * W ^ 2 * B * s⁻¹) ^ r *
                ((4 * (m : ℝ) * (2 * m + 1) * (2 * Real.pi / L)) * W * (B * s⁻¹) ^ K)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hlead (by positivity))
              (hpowd.trans (mul_le_mul_of_nonneg_left herr (by positivity)))
              (norm_nonneg _) (by positivity)
        _ = ((L / (2 * Real.pi)) ^ (r + 2) * ((r + 1 : ℕ) : ℝ) * (2 * cPert L) ^ r *
              (4 * (m : ℝ) * (2 * m + 1) * (2 * Real.pi / L))) *
              ((W ^ 2) ^ r * W) * ((B * s⁻¹) ^ r * (B * s⁻¹) ^ K) * s⁻¹ := by
            simp only [mul_pow]; ring
        _ ≤ ((L / (2 * Real.pi)) ^ (r + 2) * ((r + 1 : ℕ) : ℝ) * (2 * cPert L) ^ r *
              (4 * (m : ℝ) * (2 * m + 1) * (2 * Real.pi / L))) *
              W ^ (2 * K) * (B * s⁻¹) ^ K * s⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hWpow (by positivity))
              hBzpow (by positivity) (by positivity)
        _ = _ := by
            rw [show r + 1 - 1 = r by omega, show r + 1 + 1 = r + 2 by omega,
              mul_pow B s⁻¹ K, show s ^ m = s ^ K * s by
                rw [show m = K + 1 by omega, pow_succ]]
            rw [mul_pow 2 (cPert L) r, inv_pow, div_eq_mul_inv, mul_inv]
            ring
  -- Term 3: degree ≥ m tail of ∑_{j < K} (-1)^j a^{-(j+1)} X P^j
  have hT3 : ‖(∑ j ∈ Finset.range K, (-1 : ℂ) ^ j / a ^ (j + 1) * z * (P.eval z) ^ j) -
        ∑ p ∈ Finset.Ico 1 m, faddeevInvCoeff σ ξ k L n p * z ^ p‖ ≤
      (∑ j ∈ Finset.range K,
        (L / (2 * Real.pi)) ^ (j + 1) * (2 * (m : ℝ) * m + 1) *
          ((2 * (m : ℝ) * m + 1) ^ j * (cPert L) ^ j)) *
      B ^ K * W ^ (2 * K) / s ^ m := by
    let Q : Polynomial ℂ :=
      ∑ j ∈ Finset.range K,
        Polynomial.C ((-1 : ℂ) ^ j / a ^ (j + 1)) * Polynomial.X * P ^ j
    have hQeval : Q.eval z =
        ∑ j ∈ Finset.range K, (-1 : ℂ) ^ j / a ^ (j + 1) * z * (P.eval z) ^ j := by
      simp [Q, eval_finsetSum]
    have hQcoeff : ∀ p ∈ Finset.Ico 1 m, Q.coeff p = faddeevInvCoeff σ ξ k L n p := by
      intro p hp
      have hpm : p < m := (Finset.mem_Ico.mp hp).2
      have hmatch : Q.coeff p = (faddeevInvPoly m σ ξ k L n).coeff p := by
        simp only [Q, faddeevInvPoly, Polynomial.finsetSum_coeff, P]
        rw [show m = K + 1 by omega, Finset.sum_range_succ]
        have hlast : (Polynomial.C ((-1 : ℂ) ^ K / leadSym σ L n ^ (K + 1)) *
            Polynomial.X * (pertPoly (K + 1) σ ξ k L n) ^ K).coeff p = 0 := by
          rw [mul_assoc, Polynomial.coeff_C_mul]
          cases p with
          | zero => rw [Polynomial.coeff_X_mul_zero, mul_zero]
          | succ p' =>
            rw [Polynomial.coeff_X_mul]
            have hdvd : Polynomial.X ^ K ∣ (pertPoly (K + 1) σ ξ k L n) ^ K :=
              pow_dvd_pow_of_dvd (X_dvd_pertPoly (K + 1) σ ξ k L n) K
            rw [Polynomial.X_pow_dvd_iff.mp hdvd p' (by omega), mul_zero]
        rw [hlast, add_zero]
      rw [hmatch]
      exact faddeevInvPoly_coeff_eq hpm.le σ ξ k L n
    have hQ0 : Q.coeff 0 = 0 := by
      simp only [Q, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero, mul_zero]
    have hdegP : P.natDegree ≤ 2 * m := by
      unfold P pertPoly
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        rw [Polynomial.natDegree_X]; omega
      · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
        have hjm : j < m := (Finset.mem_Ico.mp hj).2
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        rw [Polynomial.natDegree_X_pow]; omega
    have hdeg_j : ∀ j ∈ Finset.range K, (P ^ j).natDegree ≤ 2 * m * m := fun j hj => by
      have hjK : j < K := Finset.mem_range.mp hj
      calc (P ^ j).natDegree ≤ j * P.natDegree := Polynomial.natDegree_pow_le
        _ ≤ m * (2 * m) := Nat.mul_le_mul (by omega) hdegP
        _ = 2 * m * m := by ring
    have hsub_eq : Q.eval z - ∑ p ∈ Finset.Ico 1 m, faddeevInvCoeff σ ξ k L n p * z ^ p =
        ∑ j ∈ Finset.range K,
          ((-1 : ℂ) ^ j / a ^ (j + 1)) *
            ∑ r ∈ Finset.Ico K (2 * m * m + 1), (P ^ j).coeff r * z ^ (r + 1) := by
      have hsumQ : Q.eval z =
          ∑ j ∈ Finset.range K, ((-1 : ℂ) ^ j / a ^ (j + 1)) *
            ∑ r ∈ Finset.range (2 * m * m + 1), (P ^ j).coeff r * z ^ (r + 1) := by
        simp only [Q, eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, mul_assoc]
        refine Finset.sum_congr rfl fun j hj => ?_
        congr 1
        have hev : (P ^ j).eval z =
            ∑ r ∈ Finset.range (2 * m * m + 1), (P ^ j).coeff r * z ^ r :=
          Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg_j j hj)) z
        rw [hev, Finset.mul_sum, show 2 * (m * m) = 2 * m * m by ring]
        refine Finset.sum_congr rfl fun r _ => by rw [pow_succ']; ring
      have hsumLow : ∑ p ∈ Finset.Ico 1 m, faddeevInvCoeff σ ξ k L n p * z ^ p =
          ∑ j ∈ Finset.range K, ((-1 : ℂ) ^ j / a ^ (j + 1)) *
            ∑ r ∈ Finset.range K, (P ^ j).coeff r * z ^ (r + 1) := by
        calc ∑ p ∈ Finset.Ico 1 m, faddeevInvCoeff σ ξ k L n p * z ^ p
            = ∑ p ∈ Finset.Ico 1 m, Q.coeff p * z ^ p :=
              Finset.sum_congr rfl fun p hp => by rw [hQcoeff p hp]
          _ = ∑ r ∈ Finset.range K, Q.coeff (r + 1) * z ^ (r + 1) := by
              refine Finset.sum_bij (fun p _ => p - 1) ?_ ?_ ?_ ?_
              · intro p hp
                exact Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hp; omega)
              · intro p₁ hp₁ p₂ hp₂ heq
                have := Finset.mem_Ico.mp hp₁; have := Finset.mem_Ico.mp hp₂; omega
              · intro r hr
                exact ⟨r + 1,
                  Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩,
                  by omega⟩
              · intro p hp
                have hp1 : 1 ≤ p := (Finset.mem_Ico.mp hp).1
                rw [Nat.sub_add_cancel hp1]
          _ = ∑ r ∈ Finset.range K,
                (∑ j ∈ Finset.range K,
                  ((-1 : ℂ) ^ j / a ^ (j + 1)) * (P ^ j).coeff r) * z ^ (r + 1) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              congr 1
              simp only [Q, Polynomial.finsetSum_coeff, mul_assoc, Polynomial.coeff_C_mul,
                Polynomial.coeff_X_mul]
          _ = ∑ j ∈ Finset.range K, ((-1 : ℂ) ^ j / a ^ (j + 1)) *
                ∑ r ∈ Finset.range K, (P ^ j).coeff r * z ^ (r + 1) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
              rw [Finset.sum_comm]
      rw [hsumQ, hsumLow, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_sub]
      congr 1
      have hcut := Finset.sum_range_add_sum_Ico (f := fun r => (P ^ j).coeff r * z ^ (r + 1))
        (by dsimp [K]; have h1 : m ≤ 2 * m * m := by nlinarith [Nat.le_mul_self m]
            omega : K ≤ 2 * m * m + 1)
      rw [← hcut, add_sub_cancel_left]
    rw [← hQeval, hsub_eq, Finset.sum_mul, Finset.sum_mul, Finset.sum_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hjK : j < K := Finset.mem_range.mp hj
    rw [norm_mul]
    have hlead : ‖(-1 : ℂ) ^ j / a ^ (j + 1)‖ ≤ (L / (2 * Real.pi)) ^ (j + 1) := by
      rw [div_eq_mul_inv, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        ← inv_pow, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hinv_a (j + 1)
    have hinner : ‖∑ r ∈ Finset.Ico K (2 * m * m + 1), (P ^ j).coeff r * z ^ (r + 1)‖ ≤
        (2 * (m : ℝ) * m + 1) * ((2 * (m : ℝ) * m + 1) ^ j * (cPert L) ^ j) *
          B ^ K * W ^ (2 * K) / s ^ m := by
      calc _ ≤ ∑ r ∈ Finset.Ico K (2 * m * m + 1), ‖(P ^ j).coeff r‖ * (s⁻¹) ^ (r + 1) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
            rw [norm_mul, norm_pow, hz_norm]
        _ ≤ ∑ _r ∈ Finset.Ico K (2 * m * m + 1),
              ((2 * (m : ℝ) * m + 1) ^ j * (cPert L) ^ j) * B ^ K * W ^ (2 * K) / s ^ m := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hrK : K ≤ r := (Finset.mem_Ico.mp hr).1
            have hrm : r < 2 * m * m + 1 := (Finset.mem_Ico.mp hr).2
            have hpc := norm_coeff_pow_le (by positivity) (by positivity)
              (norm_pertPoly_coeff_le (d := m) hσ ξ k hL n) j r
            have hr1 : (r + 1 : ℝ) ^ j ≤ (2 * (m : ℝ) * m + 1) ^ j :=
              pow_le_pow_left₀ (by positivity) (by exact_mod_cast hrm) j
            have hWpow : (W ^ 2) ^ j ≤ W ^ (2 * K) := by
              rw [← pow_mul]; exact pow_le_pow_right₀ hW1 (by omega)
            have hBz_tail : (B * s⁻¹) ^ (r - K) ≤ 1 :=
              pow_le_one₀ (by positivity) (by linarith)
            have hsplit_pow : B ^ r * (s⁻¹) ^ (r + 1) =
                (B * s⁻¹) ^ (r - K) * (B ^ K / s ^ m) := by
              rw [mul_pow, show B ^ r = B ^ (r - K) * B ^ K by
                rw [← pow_add, Nat.sub_add_cancel hrK],
                show (s⁻¹) ^ (r + 1) = (s⁻¹) ^ (r - K) * (s⁻¹) ^ m by
                  rw [← pow_add]; congr 1; omega,
                inv_pow, div_eq_mul_inv]
              ring
            calc ‖(P ^ j).coeff r‖ * (s⁻¹) ^ (r + 1)
                ≤ ((r + 1 : ℝ) ^ j * (cPert L * W ^ 2) ^ j * B ^ r) * (s⁻¹) ^ (r + 1) :=
                  mul_le_mul_of_nonneg_right hpc (by positivity)
              _ = ((r + 1 : ℝ) ^ j * (cPert L) ^ j) * (W ^ 2) ^ j *
                    ((B * s⁻¹) ^ (r - K) * (B ^ K / s ^ m)) := by
                  rw [mul_pow, ← hsplit_pow]; ring
              _ ≤ ((2 * (m : ℝ) * m + 1) ^ j * (cPert L) ^ j) * W ^ (2 * K) *
                    (1 * (B ^ K / s ^ m)) := by
                  refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hr1 (by positivity))
                    hWpow (by positivity) (by positivity))
                    (mul_le_mul_of_nonneg_right hBz_tail (by positivity))
                    (by positivity) (by positivity)
              _ = _ := by ring
        _ ≤ (2 * (m : ℝ) * m + 1) *
              (((2 * (m : ℝ) * m + 1) ^ j * (cPert L) ^ j) * B ^ K * W ^ (2 * K) / s ^ m) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (show 2 * m * m + 1 - K ≤ 2 * m * m + 1 by omega)
        _ = _ := by ring
    calc _ ≤ (L / (2 * Real.pi)) ^ (j + 1) *
          ((2 * (m : ℝ) * m + 1) * ((2 * (m : ℝ) * m + 1) ^ j * (cPert L) ^ j) *
            B ^ K * W ^ (2 * K) / s ^ m) :=
          mul_le_mul hlead hinner (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hsum_all := (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hT1 hT2)) hT3)
  refine hsum_all.trans_eq ?_
  unfold faddeevRemConst
  rw [ite_eq_right (by omega : ¬ m ≤ 1)]
  ring

end CatalanSqrtAndFaddeevExpansion

/-! ### Section 3: weighted torus Wiener algebra and `O(s^{-m})` CGO remainder expansion -/

section WeightedTorusWienerAndCGORemainderExpansion

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem inv_succ_four_thirds_le {n : ℕ} (hn : 1 ≤ n) :
    (((n : ℝ) + 1) ^ (4 / 3 : ℝ))⁻¹ ≤
      3 * (((n : ℝ) ^ (1 / 3 : ℝ))⁻¹ - (((n : ℝ) + 1) ^ (1 / 3 : ℝ))⁻¹) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  set u : ℝ := (n : ℝ) ^ (1 / 3 : ℝ)
  set v : ℝ := ((n : ℝ) + 1) ^ (1 / 3 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hn_pos _
  have hv_pos : 0 < v := Real.rpow_pos_of_pos hn1_pos _
  have huv : u ≤ v := Real.rpow_le_rpow hn_pos.le (by linarith) (by norm_num)
  have hu3 : u ^ 3 = (n : ℝ) := by
    rw [show u ^ 3 = ((n : ℝ) ^ (1 / 3 : ℝ)) ^ ((3 : ℕ) : ℝ) by norm_cast,
      ← Real.rpow_mul hn_pos.le]
    norm_num
  have hv3 : v ^ 3 = (n : ℝ) + 1 := by
    rw [← Real.rpow_natCast v 3]; dsimp only [v]
    rw [← Real.rpow_mul hn1_pos.le]; norm_num
  have hv4 : v ^ 4 = ((n : ℝ) + 1) ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_natCast v 4]; dsimp only [v]
    rw [← Real.rpow_mul hn1_pos.le]; norm_num
  have hdiff : 1 = (v - u) * (v ^ 2 + u * v + u ^ 2) := by nlinarith [hu3, hv3]
  have hsub : 0 ≤ v - u := by linarith
  have h1le : 1 ≤ 3 * v ^ 2 * (v - u) := by
    have hq : v ^ 2 + u * v + u ^ 2 ≤ 3 * v ^ 2 := by nlinarith
    nlinarith [hdiff, hsub, hq]
  have h2 : (v ^ 4)⁻¹ ≤ 3 * (v - u) / v ^ 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [h1le]
  have h3 : 3 * (v - u) / v ^ 2 ≤ 3 * (v - u) / (u * v) := by
    refine div_le_div_of_nonneg_left (by nlinarith) (by positivity) ?_
    nlinarith
  have h4 : 3 * (v - u) / (u * v) = 3 * (u⁻¹ - v⁻¹) := by
    field_simp [hu_pos.ne', hv_pos.ne']
  rw [← hv4]
  exact h2.trans (h3.trans_eq h4)

private theorem sum_range_inv_one_add_succ_four_thirds_le (N : ℕ) :
    ∑ n ∈ Finset.range N, ((1 + ((n + 1 : ℕ) : ℝ)) ^ (4 / 3 : ℝ))⁻¹ ≤ 3 := by
  have h1 : ∑ n ∈ Finset.range N, ((1 + ((n + 1 : ℕ) : ℝ)) ^ (4 / 3 : ℝ))⁻¹ ≤
      ∑ n ∈ Finset.range N,
        (3 * (((n + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ))⁻¹ -
          3 * (((n + 2 : ℕ) : ℝ) ^ (1 / 3 : ℝ))⁻¹) := by
    refine Finset.sum_le_sum fun n _ => ?_
    have h := inv_succ_four_thirds_le (n := n + 1) (by omega)
    rw [show (1 : ℝ) + ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 by ring,
      show ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
    linarith
  have htel : ∑ n ∈ Finset.range N,
      (3 * (((n + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ))⁻¹ -
        3 * (((n + 2 : ℕ) : ℝ) ^ (1 / 3 : ℝ))⁻¹) =
      3 * ((1 : ℝ) ^ (1 / 3 : ℝ))⁻¹ - 3 * (((N + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by
    let g : ℕ → ℝ := fun k => 3 * (((k + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ))⁻¹
    have h := Finset.sum_range_sub' g N
    have h' : ∑ n ∈ Finset.range N, (g n - g (n + 1)) = g 0 - g N := h
    simpa only [g, Nat.zero_add, Nat.cast_one, Nat.add_assoc] using h'
  have hnn : 0 ≤ 3 * (((N + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ))⁻¹ := by positivity
  rw [htel] at h1
  rw [show (1 : ℝ) ^ (1 / 3 : ℝ) = 1 by norm_num] at h1
  linarith

private theorem summable_inv_one_add_abs_four_thirds :
    Summable fun k : ℤ => ((1 + |(k : ℝ)|) ^ (4 / 3 : ℝ))⁻¹ := by
  have hnat : Summable fun n : ℕ => ((1 + ((n + 1 : ℕ) : ℝ)) ^ (4 / 3 : ℝ))⁻¹ :=
    summable_of_sum_range_le (fun _ => by positivity)
      sum_range_inv_one_add_succ_four_thirds_le
  have hnonneg : Summable fun n : ℕ => ((1 + (n : ℝ)) ^ (4 / 3 : ℝ))⁻¹ := by
    rw [← summable_nat_add_iff 1]
    exact hnat
  refine Summable.of_nat_of_neg ?_ ?_
  · refine hnonneg.congr fun n => ?_
    simp [abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
  · refine hnonneg.congr fun n => ?_
    simp [abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]

private theorem tsum_inv_one_add_abs_four_thirds_le :
    ∑' k : ℤ, ((1 + |(k : ℝ)|) ^ (4 / 3 : ℝ))⁻¹ ≤ 7 := by
  have hnat : Summable fun n : ℕ => ((1 + ((n + 1 : ℕ) : ℝ)) ^ (4 / 3 : ℝ))⁻¹ :=
    summable_of_sum_range_le (fun _ => by positivity)
      sum_range_inv_one_add_succ_four_thirds_le
  have hnat_le : ∑' n : ℕ, ((1 + ((n + 1 : ℕ) : ℝ)) ^ (4 / 3 : ℝ))⁻¹ ≤ 3 :=
    hnat.tsum_le_of_sum_range_le sum_range_inv_one_add_succ_four_thirds_le
  have hnonneg : Summable fun n : ℕ => ((1 + (n : ℝ)) ^ (4 / 3 : ℝ))⁻¹ :=
    (summable_nat_add_iff 1).mp hnat
  have hpos_le : ∑' n : ℕ, ((1 + (n : ℝ)) ^ (4 / 3 : ℝ))⁻¹ ≤ 4 := by
    rw [hnonneg.tsum_eq_zero_add]
    have h0 : ((1 + ((0 : ℕ) : ℝ)) ^ (4 / 3 : ℝ))⁻¹ = 1 := by norm_num
    linarith [h0, hnat_le]
  let g : ℤ → ℝ := fun k => ((1 + |(k : ℝ)|) ^ (4 / 3 : ℝ))⁻¹
  have hg_pos : ∀ n : ℕ, g n = ((1 + (n : ℝ)) ^ (4 / 3 : ℝ))⁻¹ := fun n => by
    dsimp [g]; rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
  have hg_neg : ∀ n : ℕ, g (-(n + 1 : ℕ)) = ((1 + ((n + 1 : ℕ) : ℝ)) ^ (4 / 3 : ℝ))⁻¹ := fun n => by
    dsimp [g]; push_cast; rw [abs_neg, abs_of_nonneg (by positivity)]
  have hs1 : Summable fun n : ℕ => g n := hnonneg.congr fun n => (hg_pos n).symm
  have hs2 : Summable fun n : ℕ => g (-(n + 1 : ℕ)) := hnat.congr fun n => (hg_neg n).symm
  have hsum : (∑' k : ℤ, g k) = (∑' n : ℕ, g n) + ∑' n : ℕ, g (-(n + 1 : ℕ)) :=
    tsum_of_nat_of_neg_add_one hs1 hs2
  have heq1 : (∑' n : ℕ, g n) = ∑' n : ℕ, ((1 + (n : ℝ)) ^ (4 / 3 : ℝ))⁻¹ := tsum_congr hg_pos
  have heq2 : (∑' n : ℕ, g (-(n + 1 : ℕ))) = ∑' n : ℕ, ((1 + ((n + 1 : ℕ) : ℝ)) ^ (4 / 3 : ℝ))⁻¹ :=
    tsum_congr hg_neg
  calc ∑' k : ℤ, g k
      = (∑' n : ℕ, g n) + ∑' n : ℕ, g (-(n + 1 : ℕ)) := hsum
    _ = (∑' n : ℕ, ((1 + (n : ℝ)) ^ (4 / 3 : ℝ))⁻¹) +
          ∑' n : ℕ, ((1 + ((n + 1 : ℕ) : ℝ)) ^ (4 / 3 : ℝ))⁻¹ := by rw [heq1, heq2]
    _ ≤ 7 := by linarith

private theorem inv_latWeight3_pow_four_le_prod (n : Fin 3 → ℤ) :
    (latWeight3 n ^ 4)⁻¹ ≤ ∏ j : Fin 3, ((1 + |(n j : ℝ)|) ^ (4 / 3 : ℝ))⁻¹ := by
  have hprod_le : ∏ j : Fin 3, (1 + |(n j : ℝ)|) ≤ latWeight3 n ^ 3 := by
    have hfac : ∀ j : Fin 3, 1 + |(n j : ℝ)| ≤ latWeight3 n := fun j => by
      unfold latWeight3
      fin_cases j <;> dsimp <;>
        linarith [abs_nonneg (n 0 : ℝ), abs_nonneg (n 1 : ℝ), abs_nonneg (n 2 : ℝ)]
    calc ∏ j : Fin 3, (1 + |(n j : ℝ)|)
        ≤ ∏ _j : Fin 3, latWeight3 n := by gcongr with j; exact hfac j
      _ = latWeight3 n ^ 3 := by simp
  have hpow : ∏ j : Fin 3, (1 + |(n j : ℝ)|) ^ (4 / 3 : ℝ) ≤ latWeight3 n ^ 4 := by
    calc ∏ j : Fin 3, (1 + |(n j : ℝ)|) ^ (4 / 3 : ℝ)
        = (∏ j : Fin 3, (1 + |(n j : ℝ)|)) ^ (4 / 3 : ℝ) := by
          rw [Fin.prod_univ_three, Fin.prod_univ_three,
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ (latWeight3 n ^ 3) ^ (4 / 3 : ℝ) :=
          Real.rpow_le_rpow (Finset.prod_nonneg fun j _ => by positivity) hprod_le (by norm_num)
      _ = latWeight3 n ^ 4 := by
          rw [show (latWeight3 n ^ 3) ^ (4 / 3 : ℝ) =
              (latWeight3 n ^ ((3 : ℕ) : ℝ)) ^ (4 / 3 : ℝ) by norm_cast,
            ← Real.rpow_mul (latWeight3_pos n).le]
          norm_num
  rw [Finset.prod_inv_distrib]
  exact inv_anti₀ (Finset.prod_pos fun j _ => by positivity) hpow

private theorem sum_inv_latWeight3_pow_four_le (s : Finset (Fin 3 → ℤ)) :
    ∑ n ∈ s, (latWeight3 n ^ 4)⁻¹ ≤ 343 := by
  let f : ℤ → ℝ := fun k => ((1 + |(k : ℝ)|) ^ (4 / 3 : ℝ))⁻¹
  let S : Finset ℤ := s.biUnion fun n => Finset.univ.image n
  have hsub : s ⊆ Fintype.piFinset fun _ : Fin 3 => S := by
    intro n hn
    rw [Fintype.mem_piFinset]
    intro j
    exact Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_image_of_mem n (Finset.mem_univ j)⟩
  have hS_le : ∑ k ∈ S, f k ≤ 7 :=
    (summable_inv_one_add_abs_four_thirds.sum_le_tsum S (fun _ _ => by positivity)).trans
      tsum_inv_one_add_abs_four_thirds_le
  have hS_nn : 0 ≤ ∑ k ∈ S, f k := Finset.sum_nonneg fun _ _ => by positivity
  calc ∑ n ∈ s, (latWeight3 n ^ 4)⁻¹
      ≤ ∑ n ∈ s, ∏ j : Fin 3, f (n j) :=
        Finset.sum_le_sum fun n _ => inv_latWeight3_pow_four_le_prod n
    _ ≤ ∑ n ∈ Fintype.piFinset (fun _ : Fin 3 => S), ∏ j : Fin 3, f (n j) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          Finset.prod_nonneg fun _ _ => by positivity
    _ = (∑ k ∈ S, f k) ^ 3 := by
        have hbij : ∑ n ∈ Fintype.piFinset (fun _ : Fin 3 => S), ∏ j : Fin 3, f (n j) =
            ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, f a * f b * f c := by
          let T := (S ×ˢ S) ×ˢ S
          have hT : ∑ x ∈ T, f x.1.1 * f x.1.2 * f x.2 =
              ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, f a * f b * f c := by
            simp only [T, Finset.sum_product]
          rw [← hT]
          refine Finset.sum_bij (fun n _ => ((n 0, n 1), n 2))
            (fun n hn => by
              rw [Fintype.mem_piFinset] at hn
              simp [T, hn 0, hn 1, hn 2])
            (fun n₁ _ n₂ _ h => by
              funext j
              have h1 := congr_arg (fun x => x.1.1) h
              have h2 := congr_arg (fun x => x.1.2) h
              have h3 := congr_arg Prod.snd h
              fin_cases j
              · exact h1
              · exact h2
              · exact h3)
            (fun x hx => by
              simp only [T, Finset.mem_product] at hx
              refine ⟨![x.1.1, x.1.2, x.2], ?_, by simp⟩
              rw [Fintype.mem_piFinset]; intro j; fin_cases j <;> simp [hx])
            (fun n _ => by rw [Fin.prod_univ_three])
        rw [hbij]
        have h2 : ∑ a ∈ S, ∑ b ∈ S, f a * f b = (∑ a ∈ S, f a) * (∑ b ∈ S, f b) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        rw [h2]
        ring
    _ ≤ 7 ^ 3 := pow_le_pow_left₀ hS_nn hS_le 3
    _ = 343 := by norm_num

/-- Explicit summability of `latWeight3 n ^ (-4)` on `ℤ³`. -/
theorem summable_inv_latWeight3_pow_four :
    Summable fun n : Fin 3 → ℤ => (latWeight3 n ^ 4)⁻¹ :=
  summable_of_sum_le (fun _ => by positivity) sum_inv_latWeight3_pow_four_le

/-- Explicit bound `∑' n ∈ ℤ³, latWeight3 n ^ (-4) ≤ 343`. -/
theorem tsum_inv_latWeight3_pow_four_le :
    ∑' n : Fin 3 → ℤ, (latWeight3 n ^ 4)⁻¹ ≤ 343 :=
  summable_inv_latWeight3_pow_four.tsum_le_of_sum_le sum_inv_latWeight3_pow_four_le

/-- Membership in the order-`α` weighted torus Wiener algebra `A^α(𝕋³)`. -/
def InWeightedWiener (α : ℕ) (a : (Fin 3 → ℤ) → ℂ) : Prop :=
  Summable fun n => latWeight3 n ^ α * ‖a n‖

/-- Norm `∑' n, latWeight3 n ^ α * ‖a n‖` on the weighted torus Wiener algebra `A^α(𝕋³)`. -/
def wienerNorm (α : ℕ) (a : (Fin 3 → ℤ) → ℂ) : ℝ :=
  ∑' n, latWeight3 n ^ α * ‖a n‖

theorem wienerNorm_nonneg (α : ℕ) (a : (Fin 3 → ℤ) → ℂ) : 0 ≤ wienerNorm α a :=
  tsum_nonneg fun n => mul_nonneg (pow_nonneg (latWeight3_pos n).le α) (norm_nonneg _)

theorem InWeightedWiener.mono {α β : ℕ} (hβα : β ≤ α) {a : (Fin 3 → ℤ) → ℂ}
    (ha : InWeightedWiener α a) : InWeightedWiener β a :=
  Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg (latWeight3_pos n).le _) (norm_nonneg _))
    (fun n => mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (one_le_latWeight3 n) hβα) (norm_nonneg _))
    ha

theorem wienerNorm_mono {α β : ℕ} (hβα : β ≤ α) {a : (Fin 3 → ℤ) → ℂ}
    (ha : InWeightedWiener α a) : wienerNorm β a ≤ wienerNorm α a :=
  Summable.tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (one_le_latWeight3 n) hβα) (norm_nonneg _))
    (ha.mono hβα) ha

theorem inWeightedWiener_zero (α : ℕ) : InWeightedWiener α (fun _ => 0) := by
  simp [InWeightedWiener]

theorem InWeightedWiener.add {α : ℕ} {a b : (Fin 3 → ℤ) → ℂ}
    (ha : InWeightedWiener α a) (hb : InWeightedWiener α b) :
    InWeightedWiener α (fun n => a n + b n) :=
  Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg (latWeight3_pos n).le _) (norm_nonneg _))
    (fun n => by
      have hw : 0 ≤ latWeight3 n ^ α := pow_nonneg (latWeight3_pos n).le _
      calc latWeight3 n ^ α * ‖a n + b n‖
          ≤ latWeight3 n ^ α * (‖a n‖ + ‖b n‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) hw
        _ = latWeight3 n ^ α * ‖a n‖ + latWeight3 n ^ α * ‖b n‖ := mul_add _ _ _)
    (Summable.add ha hb)

theorem wienerNorm_add_le {α : ℕ} {a b : (Fin 3 → ℤ) → ℂ}
    (ha : InWeightedWiener α a) (hb : InWeightedWiener α b) :
    wienerNorm α (fun n => a n + b n) ≤ wienerNorm α a + wienerNorm α b := by
  unfold wienerNorm
  rw [← Summable.tsum_add ha hb]
  exact Summable.tsum_le_tsum
    (fun n => by
      have hw : 0 ≤ latWeight3 n ^ α := pow_nonneg (latWeight3_pos n).le _
      calc latWeight3 n ^ α * ‖a n + b n‖
          ≤ latWeight3 n ^ α * (‖a n‖ + ‖b n‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) hw
        _ = latWeight3 n ^ α * ‖a n‖ + latWeight3 n ^ α * ‖b n‖ := mul_add _ _ _)
    (InWeightedWiener.add ha hb) (Summable.add ha hb)

theorem InWeightedWiener.smul {α : ℕ} (c : ℂ) {a : (Fin 3 → ℤ) → ℂ}
    (ha : InWeightedWiener α a) : InWeightedWiener α (fun n => c * a n) := by
  have heq : (fun n => latWeight3 n ^ α * ‖c * a n‖) =
      fun n => ‖c‖ * (latWeight3 n ^ α * ‖a n‖) := by
    funext n; rw [norm_mul]; ring
  unfold InWeightedWiener
  rw [heq]
  exact ha.mul_left ‖c‖

theorem wienerNorm_smul {α : ℕ} (c : ℂ) (a : (Fin 3 → ℤ) → ℂ) :
    wienerNorm α (fun n => c * a n) = ‖c‖ * wienerNorm α a := by
  unfold wienerNorm
  have heq : (fun n => latWeight3 n ^ α * ‖c * a n‖) =
      fun n => ‖c‖ * (latWeight3 n ^ α * ‖a n‖) := by
    funext n; rw [norm_mul]; ring
  rw [heq, tsum_mul_left]

theorem inWeightedWiener_sum {α : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → (Fin 3 → ℤ) → ℂ} (hf : ∀ i ∈ s, InWeightedWiener α (f i)) :
    InWeightedWiener α (fun n => ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inWeightedWiener_zero α
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem wienerNorm_sum_le {α : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → (Fin 3 → ℤ) → ℂ} (hf : ∀ i ∈ s, InWeightedWiener α (f i)) :
    wienerNorm α (fun n => ∑ i ∈ s, f i n) ≤ ∑ i ∈ s, wienerNorm α (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wienerNorm]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (wienerNorm_add_le (hf i (Finset.mem_insert_self i s))
      (inWeightedWiener_sum s fun j hj => hf j (Finset.mem_insert_of_mem hj))).trans
      (by linarith [ih fun j hj => hf j (Finset.mem_insert_of_mem hj)])

/-- Embed a sequence in `A^0(𝕋³)` into `ℓ¹(ℤ³)`. -/
def toL1Z3 (a : (Fin 3 → ℤ) → ℂ) (ha : InWeightedWiener 0 a) : l1Z3 :=
  ⟨a, memℓp_gen (by simpa [InWeightedWiener] using ha)⟩

@[simp]
theorem toL1Z3_apply (a : (Fin 3 → ℤ) → ℂ) (ha : InWeightedWiener 0 a) (n : Fin 3 → ℤ) :
    toL1Z3 a ha n = a n := rfl

theorem norm_toL1Z3 (a : (Fin 3 → ℤ) → ℂ) (ha : InWeightedWiener 0 a) :
    ‖toL1Z3 a ha‖ = wienerNorm 0 a := by
  rw [norm_l1_eq]
  simp [wienerNorm, toL1Z3]

theorem norm_synthL1_toL1Z3_le (a : (Fin 3 → ℤ) → ℂ) (ha : InWeightedWiener 0 a) :
    ‖synthL1 (toL1Z3 a ha)‖ ≤ wienerNorm 0 a := by
  rw [norm_synthL1]
  exact (norm_l1ToL2_le _).trans_eq (norm_toL1Z3 a ha)

/-- Discrete convolution on `ℤ³` representing pointwise multiplication of Fourier series. -/
def l1Conv (a b : (Fin 3 → ℤ) → ℂ) (n : Fin 3 → ℤ) : ℂ :=
  ∑' m : Fin 3 → ℤ, a m * b (n - m)

private theorem summable_weighted_conv_pair {α : ℕ} {a b : (Fin 3 → ℤ) → ℂ}
    (ha : InWeightedWiener α a) (hb : InWeightedWiener α b) :
    Summable fun p : (Fin 3 → ℤ) × (Fin 3 → ℤ) =>
      latWeight3 p.1 ^ α * ‖a p.2 * b (p.1 - p.2)‖ := by
  let e : (Fin 3 → ℤ) × (Fin 3 → ℤ) ≃ (Fin 3 → ℤ) × (Fin 3 → ℤ) :=
    { toFun := fun p => (p.2, p.1 - p.2)
      invFun := fun q => (q.1 + q.2, q.1)
      left_inv := fun p => by ext <;> simp
      right_inv := fun q => by ext <;> simp }
  have hwnn : ∀ x : Fin 3 → ℤ, 0 ≤ latWeight3 x ^ α :=
    fun x => pow_nonneg (latWeight3_pos x).le α
  have hprod : Summable fun q : (Fin 3 → ℤ) × (Fin 3 → ℤ) =>
      (latWeight3 q.1 ^ α * ‖a q.1‖) * (latWeight3 q.2 ^ α * ‖b q.2‖) :=
    Summable.mul_of_nonneg ha hb (fun x => mul_nonneg (hwnn x) (norm_nonneg _))
      (fun x => mul_nonneg (hwnn x) (norm_nonneg _))
  have hdom : Summable fun p : (Fin 3 → ℤ) × (Fin 3 → ℤ) =>
      (latWeight3 p.2 ^ α * ‖a p.2‖) * (latWeight3 (p.1 - p.2) ^ α * ‖b (p.1 - p.2)‖) :=
    (e.summable_iff).mpr hprod
  refine Summable.of_nonneg_of_le
    (fun p => mul_nonneg (hwnn p.1) (norm_nonneg _)) (fun p => ?_) hdom
  have hw : latWeight3 p.1 ^ α ≤ latWeight3 p.2 ^ α * latWeight3 (p.1 - p.2) ^ α := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (latWeight3_pos p.1).le
      (by simpa [add_sub_cancel] using latWeight3_add_le p.2 (p.1 - p.2)) α
  rw [norm_mul]
  calc latWeight3 p.1 ^ α * (‖a p.2‖ * ‖b (p.1 - p.2)‖)
      ≤ (latWeight3 p.2 ^ α * latWeight3 (p.1 - p.2) ^ α) * (‖a p.2‖ * ‖b (p.1 - p.2)‖) :=
        mul_le_mul_of_nonneg_right hw (by positivity)
    _ = _ := by ring

theorem summable_l1Conv_term {α : ℕ} {a b : (Fin 3 → ℤ) → ℂ}
    (ha : InWeightedWiener α a) (hb : InWeightedWiener α b) (n : Fin 3 → ℤ) :
    Summable fun m : Fin 3 → ℤ => a m * b (n - m) := by
  have hp := summable_weighted_conv_pair ha hb
  have hrow : Summable fun m : Fin 3 → ℤ => latWeight3 n ^ α * ‖a m * b (n - m)‖ :=
    hp.comp_injective (i := fun m => (n, m)) (fun _ _ h => (Prod.mk.inj h).2)
  have hnorm : Summable fun m : Fin 3 → ℤ => ‖a m * b (n - m)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun m => le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (one_le_latWeight3 n)))
      hrow
  exact hnorm.of_norm

/-- **Banach algebra property of `A^α(𝕋³)` under convolution:**
`‖a * b‖_{A^α} ≤ ‖a‖_{A^α} * ‖b‖_{A^α}` with no loss factor. -/
theorem inWeightedWiener_l1Conv_and_le {α : ℕ} {a b : (Fin 3 → ℤ) → ℂ}
    (ha : InWeightedWiener α a) (hb : InWeightedWiener α b) :
    InWeightedWiener α (l1Conv a b) ∧
      wienerNorm α (l1Conv a b) ≤ wienerNorm α a * wienerNorm α b := by
  have hwnn : ∀ x : Fin 3 → ℤ, 0 ≤ latWeight3 x ^ α :=
    fun x => pow_nonneg (latWeight3_pos x).le α
  have hp := summable_weighted_conv_pair ha hb
  have htsum_row : Summable fun n : Fin 3 → ℤ =>
      ∑' m : Fin 3 → ℤ, latWeight3 n ^ α * ‖a m * b (n - m)‖ :=
    ((summable_prod_of_nonneg
      (fun p : (Fin 3 → ℤ) × (Fin 3 → ℤ) => mul_nonneg (hwnn p.1) (norm_nonneg _))).mp hp).2
  have hpt : ∀ n : Fin 3 → ℤ,
      latWeight3 n ^ α * ‖l1Conv a b n‖ ≤
        ∑' m : Fin 3 → ℤ, latWeight3 n ^ α * ‖a m * b (n - m)‖ := by
    intro n
    have hsn := (summable_l1Conv_term ha hb n).norm
    calc latWeight3 n ^ α * ‖l1Conv a b n‖
        ≤ latWeight3 n ^ α * ∑' m : Fin 3 → ℤ, ‖a m * b (n - m)‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsn) (hwnn n)
      _ = ∑' m : Fin 3 → ℤ, latWeight3 n ^ α * ‖a m * b (n - m)‖ := tsum_mul_left.symm
  have hconv : InWeightedWiener α (l1Conv a b) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (hwnn n) (norm_nonneg _)) hpt htsum_row
  refine ⟨hconv, ?_⟩
  let e : (Fin 3 → ℤ) × (Fin 3 → ℤ) ≃ (Fin 3 → ℤ) × (Fin 3 → ℤ) :=
    { toFun := fun p => (p.2, p.1 - p.2)
      invFun := fun q => (q.1 + q.2, q.1)
      left_inv := fun p => by ext <;> simp
      right_inv := fun q => by ext <;> simp }
  have hprod : Summable fun q : (Fin 3 → ℤ) × (Fin 3 → ℤ) =>
      (latWeight3 q.1 ^ α * ‖a q.1‖) * (latWeight3 q.2 ^ α * ‖b q.2‖) :=
    Summable.mul_of_nonneg ha hb (fun x => mul_nonneg (hwnn x) (norm_nonneg _))
      (fun x => mul_nonneg (hwnn x) (norm_nonneg _))
  have hdom : Summable fun p : (Fin 3 → ℤ) × (Fin 3 → ℤ) =>
      (latWeight3 p.2 ^ α * ‖a p.2‖) * (latWeight3 (p.1 - p.2) ^ α * ‖b (p.1 - p.2)‖) :=
    (e.summable_iff).mpr hprod
  calc wienerNorm α (l1Conv a b)
      ≤ ∑' n : Fin 3 → ℤ, ∑' m : Fin 3 → ℤ, latWeight3 n ^ α * ‖a m * b (n - m)‖ :=
        Summable.tsum_le_tsum hpt hconv htsum_row
    _ = ∑' p : (Fin 3 → ℤ) × (Fin 3 → ℤ), latWeight3 p.1 ^ α * ‖a p.2 * b (p.1 - p.2)‖ :=
        Eq.symm (hp.tsum_prod' fun n =>
          hp.comp_injective (i := fun m => (n, m)) fun _ _ h => (Prod.mk.inj h).2)
    _ ≤ ∑' p : (Fin 3 → ℤ) × (Fin 3 → ℤ),
          (latWeight3 p.2 ^ α * ‖a p.2‖) * (latWeight3 (p.1 - p.2) ^ α * ‖b (p.1 - p.2)‖) := by
        refine Summable.tsum_le_tsum (fun p => ?_) hp hdom
        have hw : latWeight3 p.1 ^ α ≤ latWeight3 p.2 ^ α * latWeight3 (p.1 - p.2) ^ α := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (latWeight3_pos p.1).le
            (by simpa [add_sub_cancel] using latWeight3_add_le p.2 (p.1 - p.2)) α
        rw [norm_mul]
        calc latWeight3 p.1 ^ α * (‖a p.2‖ * ‖b (p.1 - p.2)‖)
            ≤ (latWeight3 p.2 ^ α * latWeight3 (p.1 - p.2) ^ α) *
                (‖a p.2‖ * ‖b (p.1 - p.2)‖) :=
              mul_le_mul_of_nonneg_right hw (by positivity)
          _ = _ := by ring
    _ = ∑' q : (Fin 3 → ℤ) × (Fin 3 → ℤ),
          (latWeight3 q.1 ^ α * ‖a q.1‖) * (latWeight3 q.2 ^ α * ‖b q.2‖) :=
        e.tsum_eq (fun q => (latWeight3 q.1 ^ α * ‖a q.1‖) * (latWeight3 q.2 ^ α * ‖b q.2‖))
    _ = wienerNorm α a * wienerNorm α b := by
        rw [hprod.tsum_prod' fun x => hb.mul_left (latWeight3 x ^ α * ‖a x‖)]
        simp_rw [tsum_mul_left, tsum_mul_right]
        rfl

theorem InWeightedWiener.l1Conv {α : ℕ} {a b : (Fin 3 → ℤ) → ℂ}
    (ha : InWeightedWiener α a) (hb : InWeightedWiener α b) :
    InWeightedWiener α (l1Conv a b) :=
  (inWeightedWiener_l1Conv_and_le ha hb).1

theorem wienerNorm_l1Conv_le {α : ℕ} {a b : (Fin 3 → ℤ) → ℂ}
    (ha : InWeightedWiener α a) (hb : InWeightedWiener α b) :
    wienerNorm α (l1Conv a b) ≤ wienerNorm α a * wienerNorm α b :=
  (inWeightedWiener_l1Conv_and_le ha hb).2

private theorem mFourier_norm_apply (n : Fin 3 → ℤ) (τ : UnitAddTorus (Fin 3)) :
    ‖mFourier n τ‖ = 1 := by
  simp only [mFourier, fourier_apply, ContinuousMap.coe_mk, norm_prod, Circle.norm_coe,
    Finset.prod_const_one]

private theorem ae_synthL1_eq_tsum (a : l1Z3) :
    (synthL1 a : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3]
      fun τ => ∑' m : Fin 3 → ℤ, a m * mFourier m τ := by
  have hs : Summable fun m : Fin 3 → ℤ => a m • mFourier m :=
    Summable.of_norm_bounded (summable_norm_l1 a) fun m => by
      rw [norm_smul, mFourier_norm, mul_one]
  let g : C(UnitAddTorus (Fin 3), ℂ) := ∑' m : Fin 3 → ℤ, a m • mFourier m
  have hg_apply : ∀ τ : UnitAddTorus (Fin 3), g τ = ∑' m : Fin 3 → ℤ, a m * mFourier m τ := by
    intro τ
    have h := (ContinuousMap.evalCLM ℂ τ).hasSum hs.hasSum
    simpa [g, ContinuousMap.evalCLM_apply, smul_eq_mul] using h.tsum_eq.symm
  have hg_eq : g.toLp 2 volume ℂ = synthL1 a := by
    apply (mFourierBasis (d := Fin 3)).repr.injective
    ext n
    rw [mFourierBasis_repr, repr_synthL1, mFourierCoeff_toLp]
    unfold mFourierCoeff
    have hsum : HasSum (fun m : Fin 3 → ℤ =>
        ∫ τ, mFourier (-n) τ • (a m * mFourier m τ) ∂torusMeasure3)
        (∫ τ, mFourier (-n) τ • g τ ∂torusMeasure3) := by
      refine hasSum_integral_of_dominated_convergence (fun m _ => ‖a m‖)
        (fun m => by
          have hc : Continuous (fun τ : UnitAddTorus (Fin 3) =>
              mFourier (-n) τ • (a m * mFourier m τ)) := by fun_prop
          exact hc.aestronglyMeasurable)
        (fun m => Eventually.of_forall fun τ => by
          rw [smul_eq_mul, norm_mul, norm_mul, mFourier_norm_apply, mFourier_norm_apply,
            one_mul, mul_one])
        (Eventually.of_forall fun _ => summable_norm_l1 a)
        (integrable_const _)
        (Eventually.of_forall fun τ => by
          have h1 : HasSum (fun m : Fin 3 → ℤ => a m * mFourier m τ) (g τ) := by
            simpa [g, ContinuousMap.evalCLM_apply, smul_eq_mul] using
              (ContinuousMap.evalCLM ℂ τ).hasSum hs.hasSum
          simpa [smul_eq_mul] using h1.mul_left (mFourier (-n) τ))
    have hsingle : ∀ m : Fin 3 → ℤ,
        ∫ τ, mFourier (-n) τ • (a m * mFourier m τ) ∂torusMeasure3 =
          if m = n then a n else 0 := by
      intro m
      have horth := orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin 3)) n m
      have hint : ∫ τ, mFourier (-n) τ • (a m * mFourier m τ) ∂torusMeasure3 =
          a m * inner ℂ (mFourierLp 2 n) (mFourierLp 2 m) := by
        rw [MeasureTheory.L2.inner_def, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_mFourierLp 2 n, coeFn_mFourierLp 2 m] with τ hn hm
        change mFourier (-n) τ • (a m * mFourier m τ) =
          a m * inner ℂ (mFourierLp 2 n τ) (mFourierLp 2 m τ)
        rw [hn, hm, RCLike.inner_apply, ← mFourier_neg, smul_eq_mul]
        ring
      rw [hint, horth]
      by_cases h : m = n
      · subst h; simp
      · simp [h, Ne.symm h]
    simp_rw [hsingle] at hsum
    have h0 : HasSum (fun m : Fin 3 → ℤ => if m = n then a n else 0) (a n) :=
      hasSum_ite_eq n (a n)
    exact hsum.unique h0
  have h1 : (synthL1 a : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3]
      (g.toLp 2 volume ℂ : UnitAddTorus (Fin 3) → ℂ) :=
    EventuallyEq.of_eq (congr_arg (fun x : L2Torus3 => (x : UnitAddTorus (Fin 3) → ℂ)) hg_eq.symm)
  filter_upwards [h1, g.coeFn_toAEEqFun (μ := volume)] with τ hτ1 hτ2
  rw [hτ1, ← hg_apply τ]
  exact hτ2

/-- Exact Fourier coefficients of a product of two `A⁰(𝕋³)` functions. -/
theorem repr_mul_synthL1_eq_l1Conv (q : L2Torus3) {a b : (Fin 3 → ℤ) → ℂ}
    (ha : InWeightedWiener 0 a) (hb : InWeightedWiener 0 b)
    (hq : (q : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3] synthL1 (toL1Z3 a ha))
    (n : Fin 3 → ℤ) :
    mFourierCoeff (fun τ => q τ * synthL1 (toL1Z3 b hb) τ) n = l1Conv a b n := by
  have hga : (q : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3]
      fun τ => ∑' m : Fin 3 → ℤ, a m * mFourier m τ :=
    hq.trans (ae_synthL1_eq_tsum (toL1Z3 a ha))
  unfold mFourierCoeff l1Conv
  have hsum : HasSum (fun m : Fin 3 → ℤ =>
      ∫ τ, a m * (mFourier (-(n - m)) τ • synthL1 (toL1Z3 b hb) τ) ∂torusMeasure3)
      (∫ τ, mFourier (-n) τ • (q τ * synthL1 (toL1Z3 b hb) τ) ∂torusMeasure3) := by
    refine hasSum_integral_of_dominated_convergence
      (fun m τ => ‖a m‖ * ‖synthL1 (toL1Z3 b hb) τ‖)
      (fun m => by
        have hc : Continuous (fun τ : UnitAddTorus (Fin 3) => mFourier (-(n - m)) τ) := by
          fun_prop
        exact aestronglyMeasurable_const.mul
          (hc.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)))
      (fun m => Eventually.of_forall fun τ => by
        rw [smul_eq_mul, norm_mul, norm_mul, mFourier_norm_apply, one_mul])
      (Eventually.of_forall fun τ =>
        (summable_norm_l1 (toL1Z3 a ha)).mul_right ‖synthL1 (toL1Z3 b hb) τ‖)
      (by
        simp_rw [tsum_mul_right]
        exact ((Lp.memLp (synthL1 (toL1Z3 b hb))).integrable one_le_two).norm.const_mul _)
      (by
        filter_upwards [hga] with τ hτ
        rw [hτ]
        have hs : Summable fun m : Fin 3 → ℤ => a m * mFourier m τ :=
          Summable.of_norm_bounded (summable_norm_l1 (toL1Z3 a ha)) fun m => by
            rw [norm_mul, mFourier_norm_apply, mul_one]; rfl
        have h1 := (hs.hasSum.mul_left (mFourier (-n) τ)).mul_right (synthL1 (toL1Z3 b hb) τ)
        have h2 : HasSum (fun m : Fin 3 → ℤ =>
            a m * (mFourier (-(n - m)) τ • synthL1 (toL1Z3 b hb) τ))
            (mFourier (-n) τ * (∑' m : Fin 3 → ℤ, a m * mFourier m τ) *
              synthL1 (toL1Z3 b hb) τ) :=
          h1.congr_fun fun m => by
            rw [smul_eq_mul]
            have hadd : mFourier (-(n - m)) τ = mFourier (-n) τ * mFourier m τ := by
              rw [show -(n - m) = -n + m by abel, mFourier_add]
            rw [hadd]; ring
        simpa [smul_eq_mul, mul_assoc] using h2)
  have hterm : ∀ m : Fin 3 → ℤ,
      ∫ τ, a m * (mFourier (-(n - m)) τ • synthL1 (toL1Z3 b hb) τ) ∂torusMeasure3 =
        a m * b (n - m) := by
    intro m
    rw [integral_const_mul]
    congr 1
    change mFourierCoeff (synthL1 (toL1Z3 b hb) : UnitAddTorus (Fin 3) → ℂ) (n - m) = b (n - m)
    rw [← mFourierBasis_repr, repr_synthL1, toL1Z3_apply]
  simp_rw [hterm] at hsum
  exact hsum.tsum_eq.symm

/-- If `q ∈ L²(𝕋³)` has `A⁰` Fourier coefficients, then `q =ᵐ synthL1 (toL1Z3 _ hq)`. -/
theorem ae_eq_synthL1_of_inWeightedWiener (q : L2Torus3)
    (hq : InWeightedWiener 0 (fun n => mFourierCoeff (q : UnitAddTorus (Fin 3) → ℂ) n)) :
    (q : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3] synthL1 (toL1Z3 _ hq) := by
  have heq : q = synthL1 (toL1Z3 _ hq) := by
    apply (mFourierBasis (d := Fin 3)).repr.injective
    ext n
    rw [mFourierBasis_repr, repr_synthL1, toL1Z3_apply]
  exact EventuallyEq.of_eq (congr_arg (fun x : L2Torus3 => (x : UnitAddTorus (Fin 3) → ℂ)) heq)

/-- Unshifted dual frequency vector `(2π)⁻¹ ∑ (2π/L * n_j) b_j` on `ℝ³`. -/
def freqUnshift (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (n : Fin 3 → ℤ) : R3 :=
  (L⁻¹) • ∑ j : Fin 3, (n j : ℝ) • b j

/-- Half-integer shifted dual frequency vector `(2π)⁻¹ ∑ shiftedFreq L n j • b_j` on `ℝ³`. -/
def freqShift (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (n : Fin 3 → ℤ) : R3 :=
  (2 * Real.pi)⁻¹ • ∑ j : Fin 3, shiftedFreq L n j • b j

private theorem inner_freqUnshift (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ)
    (n : Fin 3 → ℤ) (j : Fin 3) :
    ⟪freqUnshift b L n, b j⟫ = L⁻¹ * (n j : ℝ) := by
  unfold freqUnshift
  rw [real_inner_smul_left, sum_inner]
  have h : ∑ i : Fin 3, ⟪(n i : ℝ) • b i, b j⟫ = (n j : ℝ) := by
    rw [Finset.sum_eq_single j]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 j]; ring
    · intro i _ hij
      rw [real_inner_smul_left, b.orthonormal.2 hij, mul_zero]
    · simp
  rw [h]

private theorem inner_freqShift (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ)
    (n : Fin 3 → ℤ) (j : Fin 3) :
    ⟪freqShift b L n, b j⟫ = (2 * Real.pi)⁻¹ * shiftedFreq L n j := by
  unfold freqShift
  rw [real_inner_smul_left, sum_inner]
  have h : ∑ i : Fin 3, ⟪shiftedFreq L n i • b i, b j⟫ = shiftedFreq L n j := by
    rw [Finset.sum_eq_single j]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 j]; ring
    · intro i _ hij
      rw [real_inner_smul_left, b.orthonormal.2 hij, mul_zero]
    · simp
  rw [h]

private theorem fourierChar_eq_cexp (t : ℝ) :
    (Real.fourierChar t : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) := by
  rw [Real.fourierChar_apply]
  congr 1
  push_cast
  ring

private theorem mFourier_neg_eq_cexp (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L)
    (n : Fin 3 → ℤ) (τ : UnitAddTorus (Fin 3)) :
    mFourier (-n) τ =
      Complex.exp (-2 * Real.pi * Complex.I * (⟪torusToBox b L τ, freqUnshift b L n⟫ : ℂ)) := by
  let t : Fin 3 → ℝ := (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1
  have hcoe : ∀ j : Fin 3, ((t j : ℝ) : UnitAddCircle) = τ j := fun j => by
    change ((AddCircle.equivIoc (1 : ℝ) (-1 / 2) (τ j)).1 : UnitAddCircle) = τ j
    exact AddCircle.coe_equivIoc
  have hcoord : ∀ j : Fin 3, ⟪torusToBox b L τ, b j⟫ = L * t j := fun j => by
    rw [real_inner_comm]
    unfold torusToBox
    rw [← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  have hinner : ⟪torusToBox b L τ, freqUnshift b L n⟫ = ∑ j : Fin 3, (n j : ℝ) * t j := by
    unfold freqUnshift
    rw [real_inner_smul_right, inner_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right, hcoord j]
    field_simp [hL.ne']
  unfold mFourier
  simp only [ContinuousMap.coe_mk, Pi.neg_apply]
  have hprod : ∏ j : Fin 3, fourier (-n j) (τ j) =
      ∏ j : Fin 3, Complex.exp (2 * Real.pi * Complex.I * (-(n j : ℝ) * t j : ℂ)) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← hcoe j, fourier_coe_apply]
    congr 1; push_cast; ring
  rw [hprod, ← Complex.exp_sum, hinner]
  congr 1
  push_cast
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private theorem ae_torusContrastFun_eq_of_smooth (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {η : LInfR3 X} {f : R3 → ℝ}
    (hsupp : Function.support f ⊆ X)
    (hη : (η : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X] fun x => ((f x : ℝ) : ℂ))
    (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) :
    torusContrastFun k η b L =ᵐ[torusMeasure3]
      fun τ => ((k ^ 2 * f (torusToBox b L τ) : ℝ) : ℂ) := by
  let N : Set R3 := {x : R3 | x ∈ X ∧ (η : R3 → ℂ) x ≠ ((f x : ℝ) : ℂ)}
  have hN_zero : volume N = 0 := by
    have hη' : ∀ᵐ x ∂((volume : Measure R3).restrict X), (η : R3 → ℂ) x = ((f x : ℝ) : ℂ) := hη
    rw [ae_restrict_iff' hX] at hη'
    exact measure_mono_null (t := {x : R3 | x ∈ X → (η : R3 → ℂ) x = ((f x : ℝ) : ℂ)}ᶜ)
      (fun x hx h => hx.2 (h hx.1)) hη'
  let N' : Set R3 := toMeasurable volume N
  have hN'_pull : torusMeasure3 (torusToBox b L ⁻¹' N') = 0 := by
    rw [← Measure.map_apply (measurable_torusToBox b L) (measurableSet_toMeasurable volume N),
      map_torusToBox_eq b hL, smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_toMeasurable volume N),
      measure_mono_null Set.inter_subset_left (by rw [measure_toMeasurable]; exact hN_zero),
      mul_zero]
  have hnotN' : ∀ᵐ τ ∂torusMeasure3, torusToBox b L τ ∉ N' := by
    rw [ae_iff]; simpa [Set.preimage] using hN'_pull
  filter_upwards [hnotN'] with τ hτ
  unfold torusContrastFun
  by_cases hmem : torusToBox b L τ ∈ X
  · rw [Set.indicator_of_mem hmem]
    have heq : (η : R3 → ℂ) (torusToBox b L τ) = ((f (torusToBox b L τ) : ℝ) : ℂ) := by
      by_contra hne
      exact hτ (subset_toMeasurable volume N ⟨hmem, hne⟩)
    rw [heq]; push_cast; ring
  · rw [Set.indicator_of_notMem hmem, mul_zero]
    have hf0 : f (torusToBox b L τ) = 0 :=
      Function.notMem_support.mp fun h => hmem (hsupp h)
    simp [hf0]

private theorem mFourierCoeff_torusContrastFun_eq_fourier (k : ℝ) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : LInfR3 X} {f : R3 → ℝ} (hf_cont : Continuous f) (hsupp : Function.support f ⊆ X)
    (hη : (η : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X] fun x => ((f x : ℝ) : ℂ))
    (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hRL : 2 * R < L) (n : Fin 3 → ℤ) :
    mFourierCoeff (torusContrastFun k η b L) n =
      ((L ^ 3)⁻¹ * k ^ 2 : ℝ) • 𝓕 (fun x => ((f x : ℝ) : ℂ)) (freqUnshift b L n) := by
  have hL : 0 < L := by linarith
  have hXbox : X ⊆ boxSet b L := hXsub.trans (closedBall_subset_boxSet hRL b)
  have hae := ae_torusContrastFun_eq_of_smooth k hX hsupp hη b hL
  unfold mFourierCoeff
  calc ∫ τ, mFourier (-n) τ • torusContrastFun k η b L τ ∂torusMeasure3
      = ∫ τ, (fun x => ((k ^ 2 : ℝ) : ℂ) *
            (Real.fourierChar (-⟪x, freqUnshift b L n⟫) • ((f x : ℝ) : ℂ)))
          (torusToBox b L τ) ∂torusMeasure3 := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with τ hτ
        rw [hτ, mFourier_neg_eq_cexp b hL n τ, Circle.smul_def, fourierChar_eq_cexp]
        simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
        rw [show (-2 * (Real.pi : ℂ) * Complex.I *
              (⟪torusToBox b L τ, freqUnshift b L n⟫ : ℂ)) =
            2 * (Real.pi : ℂ) * Complex.I *
              -(⟪torusToBox b L τ, freqUnshift b L n⟫ : ℂ) by ring]
        ring
    _ = (L ^ 3)⁻¹ • ∫ x in boxSet b L,
          ((k ^ 2 : ℝ) : ℂ) *
            (Real.fourierChar (-⟪x, freqUnshift b L n⟫) • ((f x : ℝ) : ℂ)) := by
        have hc : Continuous fun x : R3 =>
            ((k ^ 2 : ℝ) : ℂ) *
              (Real.fourierChar (-⟪x, freqUnshift b L n⟫) • ((f x : ℝ) : ℂ)) := by
          simp_rw [Circle.smul_def]
          refine continuous_const.mul (Continuous.mul ?_ (Complex.continuous_ofReal.comp hf_cont))
          exact continuous_subtype_val.comp
            (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg)
        exact integral_torusToBox b hL hc.aestronglyMeasurable
    _ = ((L ^ 3)⁻¹ * k ^ 2 : ℝ) • 𝓕 (fun x => ((f x : ℝ) : ℂ)) (freqUnshift b L n) := by
        rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero]
        · rw [Real.fourier_eq, Complex.real_smul, Complex.real_smul, Complex.ofReal_mul]
          ring
        · intro x hx
          have h0 : f x = 0 := Function.notMem_support.mp fun h => hx (hXbox (hsupp h))
          simp [h0]

private theorem mFourierCoeff_torusSource_eq_fourier (k : ℝ) {X : Set R3}
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η : LInfR3 X} {f : R3 → ℝ} (hf_cont : Continuous f) (hsupp : Function.support f ⊆ X)
    (hη : (η : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X] fun x => ((f x : ℝ) : ℂ))
    (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hRL : 2 * R < L) (n : Fin 3 → ℤ) :
    mFourierCoeff (torusSource k hX η b (by linarith : 0 < L) : UnitAddTorus (Fin 3) → ℂ) n =
      ((L ^ 3)⁻¹ * k ^ 2 : ℝ) • 𝓕 (fun x => ((f x : ℝ) : ℂ)) (freqShift b L n) := by
  have hL : 0 < L := by linarith
  have hXbox : X ⊆ boxSet b L := hXsub.trans (closedBall_subset_boxSet hRL b)
  have hae := ae_torusContrastFun_eq_of_smooth k hX hsupp hη b hL
  have hsrc : (torusSource k hX η b hL : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3]
      fun τ => conj (halfPhase b L (torusToBox b L τ)) * torusContrastFun k η b L τ := by
    unfold torusSource
    exact MemLp.coeFn_toLp _
  have hshift_eq : ∀ x : R3,
      Complex.exp (-2 * Real.pi * Complex.I * (⟪x, freqUnshift b L n⟫ : ℂ)) *
          conj (halfPhase b L x) =
        (Real.fourierChar (-⟪x, freqShift b L n⟫) : ℂ) := by
    intro x
    unfold halfPhase
    rw [← Complex.exp_conj, ← Complex.exp_add, fourierChar_eq_cexp]
    congr 1
    have hconj : conj (Complex.I * (((Real.pi / L) * ⟪b 2, x⟫ : ℝ) : ℂ)) =
        -Complex.I * (((Real.pi / L) * ⟪b 2, x⟫ : ℝ) : ℂ) := by
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hdiff : ⟪x, freqShift b L n⟫ =
        ⟪x, freqUnshift b L n⟫ + (2 * L)⁻¹ * ⟪b 2, x⟫ := by
      unfold freqShift freqUnshift shiftedFreq
      rw [real_inner_smul_right, real_inner_smul_right, inner_sum, inner_sum,
        Finset.mul_sum, Finset.mul_sum]
      have hterm : ∀ j : Fin 3,
          (2 * Real.pi)⁻¹ * ((2 * Real.pi / L * ((n j : ℝ) + if j = 2 then 1 / 2 else 0)) *
            ⟪x, b j⟫) =
          L⁻¹ * ((n j : ℝ) * ⟪x, b j⟫) + (if j = 2 then (2 * L)⁻¹ * ⟪b 2, x⟫ else 0) := by
        intro j
        split_ifs with hj
        · subst hj; rw [real_inner_comm x (b 2)]; field_simp [hL.ne', Real.pi_pos.ne']
        · field_simp [hL.ne', Real.pi_pos.ne']; ring
      simp_rw [real_inner_smul_right, hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (2 : Fin 3)]
      simp
    rw [hconj, hdiff]
    push_cast
    field_simp [hL.ne']
    ring
  unfold mFourierCoeff
  calc ∫ τ, mFourier (-n) τ •
          (torusSource k hX η b hL : UnitAddTorus (Fin 3) → ℂ) τ ∂torusMeasure3
      = ∫ τ, (fun x => ((k ^ 2 : ℝ) : ℂ) *
            (Real.fourierChar (-⟪x, freqShift b L n⟫) • ((f x : ℝ) : ℂ)))
          (torusToBox b L τ) ∂torusMeasure3 := by
        refine integral_congr_ae ?_
        filter_upwards [hsrc, hae] with τ hs hτ
        rw [hs, hτ, mFourier_neg_eq_cexp b hL n τ]
        simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow]
        calc Complex.exp (-2 * Real.pi * Complex.I *
                (⟪torusToBox b L τ, freqUnshift b L n⟫ : ℂ)) *
              (conj (halfPhase b L (torusToBox b L τ)) *
                ((k ^ 2 : ℂ) * ((f (torusToBox b L τ) : ℝ) : ℂ)))
            = (k ^ 2 : ℂ) *
                ((Complex.exp (-2 * Real.pi * Complex.I *
                    (⟪torusToBox b L τ, freqUnshift b L n⟫ : ℂ)) *
                  conj (halfPhase b L (torusToBox b L τ))) *
                  ((f (torusToBox b L τ) : ℝ) : ℂ)) := by ring
          _ = _ := by rw [Circle.smul_def, smul_eq_mul, ← hshift_eq]
    _ = (L ^ 3)⁻¹ • ∫ x in boxSet b L,
          ((k ^ 2 : ℝ) : ℂ) *
            (Real.fourierChar (-⟪x, freqShift b L n⟫) • ((f x : ℝ) : ℂ)) := by
        have hc : Continuous fun x : R3 =>
            ((k ^ 2 : ℝ) : ℂ) *
              (Real.fourierChar (-⟪x, freqShift b L n⟫) • ((f x : ℝ) : ℂ)) := by
          simp_rw [Circle.smul_def]
          refine continuous_const.mul (Continuous.mul ?_ (Complex.continuous_ofReal.comp hf_cont))
          exact continuous_subtype_val.comp
            (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg)
        exact integral_torusToBox b hL hc.aestronglyMeasurable
    _ = ((L ^ 3)⁻¹ * k ^ 2 : ℝ) • 𝓕 (fun x => ((f x : ℝ) : ℂ)) (freqShift b L n) := by
        rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero]
        · rw [Real.fourier_eq, Complex.real_smul, Complex.real_smul, Complex.ofReal_mul]
          ring
        · intro x hx
          have h0 : f x = 0 := Function.notMem_support.mp fun h => hx (hXbox (hsupp h))
          simp [h0]

private theorem norm_fourier_iterDirDerivR_le {f : R3 → ℝ} {d : ℕ} (hf : ContDiff ℝ d f)
    {R L M : ℝ} (hR : 0 < R) (hRL : 2 * R < L)
    (hsupp : Function.support f ⊆ Metric.closedBall (0 : R3) R)
    (hb : ∀ j ≤ d, ∀ x : R3, ‖iteratedFDeriv ℝ j f x‖ ≤ M)
    (b : OrthonormalBasis (Fin 3) ℝ R3) {j : Fin 3} {r : ℕ} (hr : r ≤ d) (ξ : R3) :
    (2 * Real.pi * |⟪ξ, b j⟫|) ^ r * ‖𝓕 (fun x => ((f x : ℝ) : ℂ)) ξ‖ ≤ L ^ 3 * M := by
  have hL : 0 < L := by linarith
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0 (Nat.zero_le _) 0)
  have hf_eq := fourier_iterDirDerivR hf hsupp (b j) hr ξ
  have hnorm_eq : (2 * Real.pi * |⟪ξ, b j⟫|) ^ r * ‖𝓕 (fun x => ((f x : ℝ) : ℂ)) ξ‖ =
      ‖𝓕 (fun x => ((iterDirDerivR (b j) r f x : ℝ) : ℂ)) ξ‖ := by
    rw [hf_eq, norm_mul, norm_pow, norm_mul, norm_mul, norm_mul,
      show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
  rw [hnorm_eq, Real.fourier_eq]
  have hbox : Metric.closedBall (0 : R3) R ⊆ boxSet b L := closedBall_subset_boxSet hRL b
  have hsupp_d : Function.support (iterDirDerivR (b j) r f) ⊆ boxSet b L :=
    (support_iterDirDerivR_subset Metric.isClosed_closedBall hsupp (b j) r).trans hbox
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    have h0 : iterDirDerivR (b j) r f x = 0 :=
      Function.notMem_support.mp fun h => hx (hsupp_d h)
    simp [h0]]
  have hpt : ∀ x : R3, ‖Real.fourierChar (-⟪x, ξ⟫) • ((iterDirDerivR (b j) r f x : ℝ) : ℂ)‖ ≤
      M := fun x => by
    rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact abs_iterDirDerivR_le hf hb (b.orthonormal.1 j) hr x
  have hvol : (volume : Measure R3) (boxSet b L) = ENNReal.ofReal (L ^ 3) := by
    have hmap := map_torusToBox_eq b hL
    have huniv : Measure.map (torusToBox b L) torusMeasure3 Set.univ = 1 := by
      rw [Measure.map_apply (measurable_torusToBox b L) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]
    rw [hmap, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter] at huniv
    have hne : ENNReal.ofReal ((L ^ 3)⁻¹) ≠ 0 := by positivity
    have hnt : ENNReal.ofReal ((L ^ 3)⁻¹) ≠ ⊤ := ENNReal.ofReal_ne_top
    calc (volume : Measure R3) (boxSet b L)
        = (ENNReal.ofReal ((L ^ 3)⁻¹))⁻¹ *
            (ENNReal.ofReal ((L ^ 3)⁻¹) * (volume : Measure R3) (boxSet b L)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hne hnt, one_mul]
      _ = (ENNReal.ofReal ((L ^ 3)⁻¹))⁻¹ * 1 := by rw [huniv]
      _ = ENNReal.ofReal (L ^ 3) := by
          rw [mul_one, ← ENNReal.ofReal_inv_of_pos (by positivity), inv_inv]
  have hfin : (volume : Measure R3).restrict (boxSet b L) Set.univ < ⊤ := by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hvol]
    exact ENNReal.ofReal_lt_top
  have : IsFiniteMeasure ((volume : Measure R3).restrict (boxSet b L)) := ⟨hfin⟩
  calc ‖∫ x in boxSet b L, Real.fourierChar (-⟪x, ξ⟫) • ((iterDirDerivR (b j) r f x : ℝ) : ℂ)‖
      ≤ ∫ x in boxSet b L,
          ‖Real.fourierChar (-⟪x, ξ⟫) • ((iterDirDerivR (b j) r f x : ℝ) : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _x in boxSet b L, M := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (integrable_const M) (Eventually.of_forall hpt)
    _ = M * ((volume : Measure R3) (boxSet b L)).toReal := by
        simp [integral_const, Measure.real, smul_eq_mul, mul_comm]
    _ = L ^ 3 * M := by rw [hvol, ENNReal.toReal_ofReal (by positivity), mul_comm]

/-- Explicit constant converting `smoothClass X (2 * m + 4) M` norms to `A^{2m}(𝕋³)` norms. -/
def smoothWienerConst (m : ℕ) (L : ℝ) : ℝ :=
  343 * (8 : ℝ) ^ (2 * m + 4) * (1 + 3 * (1 + L / (2 * Real.pi)) ^ (2 * m + 4))

theorem smoothWienerConst_pos (m : ℕ) {L : ℝ} (hL : 0 < L) :
    0 < smoothWienerConst m L := by
  unfold smoothWienerConst; positivity

private theorem latWeight3_pow_le_shift (d : ℕ) (n : Fin 3 → ℤ) :
    latWeight3 n ^ d ≤
      (8 : ℝ) ^ d * (1 + ∑ j : Fin 3,
        |(n j : ℝ) + if j = 2 then (1 / 2 : ℝ) else 0| ^ d) := by
  set a : Fin 3 → ℝ := fun j => |(n j : ℝ) + if j = 2 then (1 / 2 : ℝ) else 0|
  have hle_a : latWeight3 n ≤ 2 * (1 + a 0 + a 1 + a 2) := by
    have h0 : |(n 0 : ℝ)| = a 0 := by simp [a]
    have h1 : |(n 1 : ℝ)| = a 1 := by simp [a]
    have h2 : |(n 2 : ℝ)| ≤ a 2 + 1 / 2 := by
      have ht := abs_add_le ((n 2 : ℝ) + 1 / 2) (-1 / 2)
      rw [show (n 2 : ℝ) + 1 / 2 + -1 / 2 = (n 2 : ℝ) by ring] at ht
      have heq : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
      have h2' : a 2 = |(n 2 : ℝ) + 1 / 2| := by simp [a]
      linarith
    unfold latWeight3
    linarith [show 0 ≤ a 0 by positivity, show 0 ≤ a 1 by positivity, show 0 ≤ a 2 by positivity]
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) a
    ⟨0, Finset.mem_univ 0⟩
  have hmax : 1 + a 0 + a 1 + a 2 ≤ 4 * max 1 (a j₀) := by
    have h1 : 1 ≤ max 1 (a j₀) := le_max_left _ _
    have ha0 : a 0 ≤ max 1 (a j₀) := (hj₀ 0 (Finset.mem_univ _)).trans (le_max_right _ _)
    have ha1 : a 1 ≤ max 1 (a j₀) := (hj₀ 1 (Finset.mem_univ _)).trans (le_max_right _ _)
    have ha2 : a 2 ≤ max 1 (a j₀) := (hj₀ 2 (Finset.mem_univ _)).trans (le_max_right _ _)
    linarith
  have hpow : max 1 (a j₀) ^ d ≤ 1 + ∑ j : Fin 3, a j ^ d := by
    rcases le_max_iff.mp (le_refl (max 1 (a j₀))) with h | h
    · have hle1 : max 1 (a j₀) ≤ 1 := h
      have h1 : max 1 (a j₀) ^ d ≤ 1 := pow_le_one₀ (by positivity) hle1
      have hnn : 0 ≤ ∑ j : Fin 3, a j ^ d := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    · have hle_a0 : max 1 (a j₀) ≤ a j₀ := h
      have h1 : max 1 (a j₀) ^ d ≤ a j₀ ^ d :=
        pow_le_pow_left₀ (by positivity) hle_a0 d
      have hmem : a j₀ ^ d ≤ ∑ j : Fin 3, a j ^ d :=
        Finset.single_le_sum (f := fun j => a j ^ d) (fun _ _ => by positivity) (Finset.mem_univ j₀)
      linarith
  calc latWeight3 n ^ d
      ≤ (8 * max 1 (a j₀)) ^ d :=
        pow_le_pow_left₀ (latWeight3_pos n).le (by linarith) d
    _ = (8 : ℝ) ^ d * max 1 (a j₀) ^ d := mul_pow _ _ _
    _ ≤ (8 : ℝ) ^ d * (1 + ∑ j : Fin 3, a j ^ d) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

private theorem latWeight3_pow_le_unshift (d : ℕ) (n : Fin 3 → ℤ) :
    latWeight3 n ^ d ≤ (8 : ℝ) ^ d * (1 + ∑ j : Fin 3, |(n j : ℝ)| ^ d) := by
  set a : Fin 3 → ℝ := fun j => |(n j : ℝ)|
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) a
    ⟨0, Finset.mem_univ 0⟩
  have hmax : latWeight3 n ≤ 8 * max 1 (a j₀) := by
    have h1 : 1 ≤ max 1 (a j₀) := le_max_left _ _
    have ha0 : a 0 ≤ max 1 (a j₀) := (hj₀ 0 (Finset.mem_univ _)).trans (le_max_right _ _)
    have ha1 : a 1 ≤ max 1 (a j₀) := (hj₀ 1 (Finset.mem_univ _)).trans (le_max_right _ _)
    have ha2 : a 2 ≤ max 1 (a j₀) := (hj₀ 2 (Finset.mem_univ _)).trans (le_max_right _ _)
    unfold latWeight3
    linarith
  have hpow : max 1 (a j₀) ^ d ≤ 1 + ∑ j : Fin 3, a j ^ d := by
    rcases le_max_iff.mp (le_refl (max 1 (a j₀))) with h | h
    · have h1 : max 1 (a j₀) ^ d ≤ 1 := pow_le_one₀ (by positivity) h
      have hnn : 0 ≤ ∑ j : Fin 3, a j ^ d := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    · have h1 : max 1 (a j₀) ^ d ≤ a j₀ ^ d :=
        pow_le_pow_left₀ (by positivity) h d
      have hmem : a j₀ ^ d ≤ ∑ j : Fin 3, a j ^ d :=
        Finset.single_le_sum (f := fun j => a j ^ d) (fun _ _ => by positivity) (Finset.mem_univ j₀)
      linarith
  calc latWeight3 n ^ d
      ≤ (8 * max 1 (a j₀)) ^ d := pow_le_pow_left₀ (latWeight3_pos n).le hmax d
    _ = (8 : ℝ) ^ d * max 1 (a j₀) ^ d := mul_pow _ _ _
    _ ≤ (8 : ℝ) ^ d * (1 + ∑ j : Fin 3, a j ^ d) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

/-- **Smoothness implies weighted Wiener membership:** every `η ∈ smoothClass X (2 * m + 4) M`
has both `torusContrastFun` and `torusSource` in `A^{2m}(𝕋³)` with explicit `O(k² M)` bound. -/
theorem smoothClass_mem_weightedWiener (m : ℕ) (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    {R L M : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L)
    {η : LInfR3 X} (hη : η ∈ smoothClass X (2 * m + 4) M)
    (b : OrthonormalBasis (Fin 3) ℝ R3) :
    InWeightedWiener (2 * m) (fun n => mFourierCoeff (torusContrastFun k η b L) n) ∧
      wienerNorm (2 * m) (fun n => mFourierCoeff (torusContrastFun k η b L) n) ≤
        smoothWienerConst m L * k ^ 2 * M ∧
    InWeightedWiener (2 * m)
        (fun n => mFourierCoeff (torusSource k hX η b (by linarith : 0 < L) :
          UnitAddTorus (Fin 3) → ℂ) n) ∧
      wienerNorm (2 * m)
        (fun n => mFourierCoeff (torusSource k hX η b (by linarith : 0 < L) :
          UnitAddTorus (Fin 3) → ℂ) n) ≤
        smoothWienerConst m L * k ^ 2 * M := by
  have hL : 0 < L := by linarith
  obtain ⟨f, hf, hsupp, hb, hη_ae⟩ := hη
  have hsuppR : Function.support f ⊆ Metric.closedBall (0 : R3) R := hsupp.trans hXsub
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0 (Nat.zero_le _) 0)
  have hS_pos : 0 < 1 + L / (2 * Real.pi) := by positivity
  set d := 2 * m + 4
  set C₀ := (8 : ℝ) ^ d * (1 + 3 * (1 + L / (2 * Real.pi)) ^ d) * k ^ 2 * M
  have hpt_q : ∀ n : Fin 3 → ℤ,
      latWeight3 n ^ d * ‖mFourierCoeff (torusContrastFun k η b L) n‖ ≤ C₀ := by
    intro n
    rw [mFourierCoeff_torusContrastFun_eq_fourier k hX hR hXsub hf.continuous hsupp hη_ae b hRL n,
      norm_smul, Real.norm_of_nonneg (by positivity)]
    have h0 : ‖𝓕 (fun x => ((f x : ℝ) : ℂ)) (freqUnshift b L n)‖ ≤ L ^ 3 * M := by
      simpa using norm_fourier_iterDirDerivR_le hf hR hRL hsuppR hb b (j := 0) (r := 0)
        (Nat.zero_le _) (freqUnshift b L n)
    have hj : ∀ j : Fin 3,
        |(n j : ℝ)| ^ d * ‖𝓕 (fun x => ((f x : ℝ) : ℂ)) (freqUnshift b L n)‖ ≤
          (L / (2 * Real.pi)) ^ d * (L ^ 3 * M) := fun j => by
      have h1 := norm_fourier_iterDirDerivR_le hf hR hRL hsuppR hb b (j := j) (r := d)
        le_rfl (freqUnshift b L n)
      have hinner : 2 * Real.pi * |⟪freqUnshift b L n, b j⟫| =
          (2 * Real.pi / L) * |(n j : ℝ)| := by
        rw [inner_freqUnshift, abs_mul, abs_of_pos (inv_pos.mpr hL)]; ring
      rw [hinner, mul_pow] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (L / (2 * Real.pi)) ^ d)
      have hcancel : (L / (2 * Real.pi)) ^ d * (2 * Real.pi / L) ^ d = 1 := by
        rw [← mul_pow]; field_simp [hL.ne', Real.pi_pos.ne']; exact one_pow d
      linarith [show (L / (2 * Real.pi)) ^ d *
          ((2 * Real.pi / L) ^ d * |(n j : ℝ)| ^ d *
            ‖𝓕 (fun x => ((f x : ℝ) : ℂ)) (freqUnshift b L n)‖) =
          |(n j : ℝ)| ^ d * ‖𝓕 (fun x => ((f x : ℝ) : ℂ)) (freqUnshift b L n)‖ by
        rw [← mul_assoc, ← mul_assoc, hcancel, one_mul]]
    have hsum : (1 + ∑ j : Fin 3, |(n j : ℝ)| ^ d) *
        ‖𝓕 (fun x => ((f x : ℝ) : ℂ)) (freqUnshift b L n)‖ ≤
        (1 + 3 * (1 + L / (2 * Real.pi)) ^ d) * (L ^ 3 * M) := by
      rw [add_mul, one_mul, Finset.sum_mul, add_mul, one_mul]
      refine add_le_add h0 ?_
      calc ∑ j : Fin 3, |(n j : ℝ)| ^ d * ‖𝓕 (fun x => ((f x : ℝ) : ℂ)) (freqUnshift b L n)‖
          ≤ ∑ _j : Fin 3, (L / (2 * Real.pi)) ^ d * (L ^ 3 * M) :=
            Finset.sum_le_sum fun j _ => hj j
        _ = 3 * (L / (2 * Real.pi)) ^ d * (L ^ 3 * M) := by simp; ring
        _ ≤ 3 * (1 + L / (2 * Real.pi)) ^ d * (L ^ 3 * M) := by
            gcongr; linarith
    calc latWeight3 n ^ d *
            ((L ^ 3)⁻¹ * k ^ 2 * ‖𝓕 (fun x => ((f x : ℝ) : ℂ)) (freqUnshift b L n)‖)
        ≤ (8 : ℝ) ^ d * (1 + ∑ j : Fin 3, |(n j : ℝ)| ^ d) *
            ((L ^ 3)⁻¹ * k ^ 2 * ‖𝓕 (fun x => ((f x : ℝ) : ℂ)) (freqUnshift b L n)‖) :=
          mul_le_mul_of_nonneg_right (latWeight3_pow_le_unshift d n) (by positivity)
      _ = (8 : ℝ) ^ d * ((L ^ 3)⁻¹ * k ^ 2) *
            ((1 + ∑ j : Fin 3, |(n j : ℝ)| ^ d) *
              ‖𝓕 (fun x => ((f x : ℝ) : ℂ)) (freqUnshift b L n)‖) := by ring
      _ ≤ (8 : ℝ) ^ d * ((L ^ 3)⁻¹ * k ^ 2) *
            ((1 + 3 * (1 + L / (2 * Real.pi)) ^ d) * (L ^ 3 * M)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = C₀ := by dsimp [C₀]; field_simp [hL.ne']
  have hpt_s : ∀ n : Fin 3 → ℤ,
      latWeight3 n ^ d *
        ‖mFourierCoeff (torusSource k hX η b hL : UnitAddTorus (Fin 3) → ℂ) n‖ ≤ C₀ := by
    intro n
    rw [mFourierCoeff_torusSource_eq_fourier k hX hR hXsub hf.continuous hsupp hη_ae b hRL n,
      norm_smul, Real.norm_of_nonneg (by positivity)]
    have h0 : ‖𝓕 (fun x => ((f x : ℝ) : ℂ)) (freqShift b L n)‖ ≤ L ^ 3 * M := by
      simpa using norm_fourier_iterDirDerivR_le hf hR hRL hsuppR hb b (j := 0) (r := 0)
        (Nat.zero_le _) (freqShift b L n)
    have hj : ∀ j : Fin 3,
        |(n j : ℝ) + if j = 2 then (1 / 2 : ℝ) else 0| ^ d *
            ‖𝓕 (fun x => ((f x : ℝ) : ℂ)) (freqShift b L n)‖ ≤
          (L / (2 * Real.pi)) ^ d * (L ^ 3 * M) := fun j => by
      have h1 := norm_fourier_iterDirDerivR_le hf hR hRL hsuppR hb b (j := j) (r := d)
        le_rfl (freqShift b L n)
      have hinner : 2 * Real.pi * |⟪freqShift b L n, b j⟫| =
          (2 * Real.pi / L) * |(n j : ℝ) + if j = 2 then (1 / 2 : ℝ) else 0| := by
        rw [inner_freqShift, abs_mul, abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * Real.pi))]
        unfold shiftedFreq
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / L)]
        field_simp [Real.pi_pos.ne']
      rw [hinner, mul_pow] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (L / (2 * Real.pi)) ^ d)
      have hcancel : (L / (2 * Real.pi)) ^ d * (2 * Real.pi / L) ^ d = 1 := by
        rw [← mul_pow]; field_simp [hL.ne', Real.pi_pos.ne']; exact one_pow d
      linarith [show (L / (2 * Real.pi)) ^ d *
          ((2 * Real.pi / L) ^ d *
            |(n j : ℝ) + if j = 2 then (1 / 2 : ℝ) else 0| ^ d *
            ‖𝓕 (fun x => ((f x : ℝ) : ℂ)) (freqShift b L n)‖) =
          |(n j : ℝ) + if j = 2 then (1 / 2 : ℝ) else 0| ^ d *
            ‖𝓕 (fun x => ((f x : ℝ) : ℂ)) (freqShift b L n)‖ by
        rw [← mul_assoc, ← mul_assoc, hcancel, one_mul]]
    have hsum : (1 + ∑ j : Fin 3, |(n j : ℝ) + if j = 2 then (1 / 2 : ℝ) else 0| ^ d) *
        ‖𝓕 (fun x => ((f x : ℝ) : ℂ)) (freqShift b L n)‖ ≤
        (1 + 3 * (1 + L / (2 * Real.pi)) ^ d) * (L ^ 3 * M) := by
      rw [add_mul, one_mul, Finset.sum_mul, add_mul, one_mul]
      refine add_le_add h0 ?_
      calc ∑ j : Fin 3, |(n j : ℝ) + if j = 2 then (1 / 2 : ℝ) else 0| ^ d *
              ‖𝓕 (fun x => ((f x : ℝ) : ℂ)) (freqShift b L n)‖
          ≤ ∑ _j : Fin 3, (L / (2 * Real.pi)) ^ d * (L ^ 3 * M) :=
            Finset.sum_le_sum fun j _ => hj j
        _ = 3 * (L / (2 * Real.pi)) ^ d * (L ^ 3 * M) := by simp; ring
        _ ≤ 3 * (1 + L / (2 * Real.pi)) ^ d * (L ^ 3 * M) := by gcongr; linarith
    calc latWeight3 n ^ d *
            ((L ^ 3)⁻¹ * k ^ 2 * ‖𝓕 (fun x => ((f x : ℝ) : ℂ)) (freqShift b L n)‖)
        ≤ (8 : ℝ) ^ d * (1 + ∑ j : Fin 3, |(n j : ℝ) + if j = 2 then (1 / 2 : ℝ) else 0| ^ d) *
            ((L ^ 3)⁻¹ * k ^ 2 * ‖𝓕 (fun x => ((f x : ℝ) : ℂ)) (freqShift b L n)‖) :=
          mul_le_mul_of_nonneg_right (latWeight3_pow_le_shift d n) (by positivity)
      _ = (8 : ℝ) ^ d * ((L ^ 3)⁻¹ * k ^ 2) *
            ((1 + ∑ j : Fin 3, |(n j : ℝ) + if j = 2 then (1 / 2 : ℝ) else 0| ^ d) *
              ‖𝓕 (fun x => ((f x : ℝ) : ℂ)) (freqShift b L n)‖) := by ring
      _ ≤ (8 : ℝ) ^ d * ((L ^ 3)⁻¹ * k ^ 2) *
            ((1 + 3 * (1 + L / (2 * Real.pi)) ^ d) * (L ^ 3 * M)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = C₀ := by dsimp [C₀]; field_simp [hL.ne']
  have hwrap : ∀ c : (Fin 3 → ℤ) → ℂ, (∀ n, latWeight3 n ^ d * ‖c n‖ ≤ C₀) →
      InWeightedWiener (2 * m) c ∧ wienerNorm (2 * m) c ≤ smoothWienerConst m L * k ^ 2 * M := by
    intro c hc
    have hpt : ∀ n : Fin 3 → ℤ, latWeight3 n ^ (2 * m) * ‖c n‖ ≤ C₀ * (latWeight3 n ^ 4)⁻¹ := by
      intro n
      have hpos4 : 0 < latWeight3 n ^ 4 := pow_pos (latWeight3_pos n) 4
      have hsplit : latWeight3 n ^ d = latWeight3 n ^ (2 * m) * latWeight3 n ^ 4 := by
        dsimp [d]; rw [← pow_add]
      calc latWeight3 n ^ (2 * m) * ‖c n‖
          = (latWeight3 n ^ (2 * m) * ‖c n‖) * (latWeight3 n ^ 4 * (latWeight3 n ^ 4)⁻¹) := by
            rw [mul_inv_cancel₀ hpos4.ne', mul_one]
        _ = (latWeight3 n ^ d * ‖c n‖) * (latWeight3 n ^ 4)⁻¹ := by
            rw [hsplit]; ring
        _ ≤ C₀ * (latWeight3 n ^ 4)⁻¹ := mul_le_mul_of_nonneg_right (hc n) (by positivity)
    have hC₀_nn : 0 ≤ C₀ := by dsimp [C₀]; positivity
    have hs : InWeightedWiener (2 * m) c :=
      Summable.of_nonneg_of_le
        (fun n => mul_nonneg (pow_nonneg (latWeight3_pos n).le _) (norm_nonneg _)) hpt
        (summable_inv_latWeight3_pow_four.mul_left C₀)
    refine ⟨hs, ?_⟩
    calc wienerNorm (2 * m) c
        ≤ ∑' n : Fin 3 → ℤ, C₀ * (latWeight3 n ^ 4)⁻¹ :=
          Summable.tsum_le_tsum hpt hs (summable_inv_latWeight3_pow_four.mul_left C₀)
      _ = C₀ * ∑' n : Fin 3 → ℤ, (latWeight3 n ^ 4)⁻¹ := tsum_mul_left
      _ ≤ C₀ * 343 := mul_le_mul_of_nonneg_left tsum_inv_latWeight3_pow_four_le hC₀_nn
      _ = smoothWienerConst m L * k ^ 2 * M := by
          unfold smoothWienerConst; dsimp [C₀, d]; ring
  exact ⟨(hwrap _ hpt_q).1, (hwrap _ hpt_q).2, (hwrap _ hpt_s).1, (hwrap _ hpt_s).2⟩

/-- Diagonal multiplication by `faddeevInvCoeff` shifts `A^{α + 2(p-1)}` into `A^α`. -/
theorem inWeightedWiener_faddeevInvCoeff_mul {α p : ℕ} (hp : 1 ≤ p) {σ : ℝ} (hσ : |σ| = 1)
    (ξ : R3) (k : ℝ) {L : ℝ} (hL : 0 < L) {a : (Fin 3 → ℤ) → ℂ}
    (ha : InWeightedWiener (α + 2 * (p - 1)) a) :
    InWeightedWiener α (fun n => faddeevInvCoeff σ ξ k L n p * a n) ∧
      wienerNorm α (fun n => faddeevInvCoeff σ ξ k L n p * a n) ≤
        faddeevCoeffConst p L * (1 + |k| + ‖ξ‖) ^ (p - 1) *
          wienerNorm (α + 2 * (p - 1)) a := by
  have hpt : ∀ n : Fin 3 → ℤ,
      latWeight3 n ^ α * ‖faddeevInvCoeff σ ξ k L n p * a n‖ ≤
        (faddeevCoeffConst p L * (1 + |k| + ‖ξ‖) ^ (p - 1)) *
          (latWeight3 n ^ (α + 2 * (p - 1)) * ‖a n‖) := by
    intro n
    rw [norm_mul, pow_add]
    have hb := norm_faddeevInvCoeff_le hσ ξ k hL n hp
    have hwnn : 0 ≤ latWeight3 n ^ α := pow_nonneg (latWeight3_pos n).le α
    calc latWeight3 n ^ α * (‖faddeevInvCoeff σ ξ k L n p‖ * ‖a n‖)
        ≤ latWeight3 n ^ α *
            ((faddeevCoeffConst p L * (1 + |k| + ‖ξ‖) ^ (p - 1) *
              latWeight3 n ^ (2 * (p - 1))) * ‖a n‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) hwnn
      _ = _ := by ring
  have hs := Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg (latWeight3_pos n).le _) (norm_nonneg _)) hpt (ha.mul_left _)
  refine ⟨hs, ?_⟩
  calc wienerNorm α (fun n => faddeevInvCoeff σ ξ k L n p * a n)
      ≤ ∑' n : Fin 3 → ℤ,
          (faddeevCoeffConst p L * (1 + |k| + ‖ξ‖) ^ (p - 1)) *
            (latWeight3 n ^ (α + 2 * (p - 1)) * ‖a n‖) :=
        Summable.tsum_le_tsum hpt hs (ha.mul_left _)
    _ = _ := tsum_mul_left

/-- Remainder symbol `(faddeevEigG)⁻¹ - ∑_{1 ≤ p < m} faddeevInvCoeff p * s^{-p}`. -/
def faddeevRemMult (σ : ℝ) (ξ : R3) (k s L : ℝ) (m : ℕ) (n : Fin 3 → ℤ) : ℂ :=
  (faddeevEigG (faddeevSignVec σ ξ k s) (cgoFrame ξ) L n)⁻¹ -
    ∑ p ∈ Finset.Ico 1 m, faddeevInvCoeff σ ξ k L n p * ((s : ℂ)⁻¹) ^ p

/-- Weighted `A^{2(m-1)} → A^0` bound for the remainder multiplier `faddeevRemMult`. -/
theorem inWeightedWiener_faddeevRemMult_mul {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : |σ| = 1)
    (ξ : R3) (k : ℝ) {s L : ℝ} (hL : 0 < L) (hs : 2 * (1 + |k| + ‖ξ‖) ≤ s)
    {a : (Fin 3 → ℤ) → ℂ} (ha : InWeightedWiener (2 * (m - 1)) a) :
    InWeightedWiener 0 (fun n => faddeevRemMult σ ξ k s L m n * a n) ∧
      wienerNorm 0 (fun n => faddeevRemMult σ ξ k s L m n * a n) ≤
        (faddeevRemConst m L * (1 + |k| + ‖ξ‖) ^ (m - 1) / s ^ m) *
          wienerNorm (2 * (m - 1)) a := by
  have hs_pos : 0 < s := by linarith [abs_nonneg k, norm_nonneg ξ]
  have hpt : ∀ n : Fin 3 → ℤ,
      latWeight3 n ^ 0 * ‖faddeevRemMult σ ξ k s L m n * a n‖ ≤
        (faddeevRemConst m L * (1 + |k| + ‖ξ‖) ^ (m - 1) / s ^ m) *
          (latWeight3 n ^ (2 * (m - 1)) * ‖a n‖) := by
    intro n
    simp only [pow_zero, one_mul, norm_mul]
    have hb := norm_inv_faddeevEigG_sub_expansion_le hm hσ ξ k hL hs n
    calc ‖faddeevRemMult σ ξ k s L m n‖ * ‖a n‖
        ≤ (faddeevRemConst m L * (1 + |k| + ‖ξ‖) ^ (m - 1) *
            latWeight3 n ^ (2 * (m - 1)) / s ^ m) * ‖a n‖ :=
          mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ = _ := by ring
  have hs' := Summable.of_nonneg_of_le (fun _ => by positivity) hpt (ha.mul_left _)
  refine ⟨hs', ?_⟩
  calc wienerNorm 0 (fun n => faddeevRemMult σ ξ k s L m n * a n)
      ≤ ∑' n : Fin 3 → ℤ,
          (faddeevRemConst m L * (1 + |k| + ‖ξ‖) ^ (m - 1) / s ^ m) *
            (latWeight3 n ^ (2 * (m - 1)) * ‖a n‖) :=
        Summable.tsum_le_tsum hpt hs' (ha.mul_left _)
    _ = _ := tsum_mul_left

/-- Recursive Fourier-coefficient sequence `r_p` of the `s^{-p}` expansion of the
arbitrary-contrast 3D Faddeev CGO remainder (`r_0 = 0`, independent of `s`). -/
def cgoExpCoeff (σ : ℝ) (ξ : R3) (k L : ℝ) (qCoeff srcCoeff : (Fin 3 → ℤ) → ℂ) :
    ℕ → (Fin 3 → ℤ) → ℂ
  | 0 => fun _ => 0
  | p + 1 => fun n =>
      faddeevInvCoeff σ ξ k L n (p + 1) * srcCoeff n +
        ∑ j : Fin p,
          faddeevInvCoeff σ ξ k L n (j.val + 1) *
            l1Conv qCoeff (cgoExpCoeff σ ξ k L qCoeff srcCoeff (p - j.val)) n

/-- Explicit recursive constant bounding `wienerNorm (2 * (m - p)) (cgoExpCoeff ... p)`. -/
def cgoExpConst (m : ℕ) (L k M : ℝ) : ℕ → ℝ
  | 0 => 0
  | p + 1 =>
      faddeevCoeffConst (p + 1) L * (smoothWienerConst m L * k ^ 2 * M) +
        ∑ j : Fin p,
          faddeevCoeffConst (j.val + 1) L * (smoothWienerConst m L * k ^ 2 * M) *
            cgoExpConst m L k M (p - j.val)

theorem cgoExpConst_nonneg (m : ℕ) {L : ℝ} (hL : 0 < L) (k : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∀ p : ℕ, 0 ≤ cgoExpConst m L k M p := by
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    cases p with
    | zero => simp [cgoExpConst]
    | succ p =>
      unfold cgoExpConst
      have h1 := faddeevCoeffConst_nonneg (p + 1) hL
      have h2 := smoothWienerConst_pos m hL
      refine add_nonneg (by positivity) (Finset.sum_nonneg fun j _ => ?_)
      have h3 := faddeevCoeffConst_nonneg (j.val + 1) hL
      have h4 := ih (p - j.val) (by omega)
      positivity

/-- Inductive weighted-Wiener regularity and explicit `O((1 + |k| + ‖ξ‖)^{p-1})` bound for every
term `cgoExpCoeff ... p` (`1 ≤ p ≤ m`). -/
theorem inWeightedWiener_cgoExpCoeff_and_le {m : ℕ} {σ : ℝ} (hσ : |σ| = 1) (ξ : R3) (k : ℝ)
    {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M) {qCoeff srcCoeff : (Fin 3 → ℤ) → ℂ}
    (hq : InWeightedWiener (2 * m) qCoeff)
    (hq_le : wienerNorm (2 * m) qCoeff ≤ smoothWienerConst m L * k ^ 2 * M)
    (hsrc : InWeightedWiener (2 * m) srcCoeff)
    (hsrc_le : wienerNorm (2 * m) srcCoeff ≤ smoothWienerConst m L * k ^ 2 * M) :
    ∀ p : ℕ, 1 ≤ p → p ≤ m →
      InWeightedWiener (2 * (m - p)) (cgoExpCoeff σ ξ k L qCoeff srcCoeff p) ∧
        wienerNorm (2 * (m - p)) (cgoExpCoeff σ ξ k L qCoeff srcCoeff p) ≤
          cgoExpConst m L k M p * (1 + |k| + ‖ξ‖) ^ (p - 1) := by
  set B := 1 + |k| + ‖ξ‖
  have hB1 : 1 ≤ B := by dsimp [B]; linarith [abs_nonneg k, norm_nonneg ξ]
  have hSW := smoothWienerConst_pos m hL
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro hp1 hpm
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hp1
    simp only [cgoExpCoeff, cgoExpConst, add_tsub_cancel_right]
    have hsrc_w : InWeightedWiener (2 * (m - (t + 1)) + 2 * t) srcCoeff :=
      hsrc.mono (by omega)
    have hlead := inWeightedWiener_faddeevInvCoeff_mul (α := 2 * (m - (t + 1))) (p := t + 1)
      (by omega) hσ ξ k hL hsrc_w
    have hlead_le : wienerNorm (2 * (m - (t + 1)))
        (fun n => faddeevInvCoeff σ ξ k L n (t + 1) * srcCoeff n) ≤
        faddeevCoeffConst (t + 1) L * (smoothWienerConst m L * k ^ 2 * M) * B ^ t := by
      have hm_le := (wienerNorm_mono (by omega : 2 * (m - (t + 1)) + 2 * t ≤ 2 * m) hsrc).trans
        hsrc_le
      calc _ ≤ faddeevCoeffConst (t + 1) L * B ^ t *
              wienerNorm (2 * (m - (t + 1)) + 2 * t) srcCoeff := by simpa using hlead.2
        _ ≤ faddeevCoeffConst (t + 1) L * B ^ t * (smoothWienerConst m L * k ^ 2 * M) :=
            mul_le_mul_of_nonneg_left hm_le
              (mul_nonneg (faddeevCoeffConst_nonneg _ hL) (by positivity))
        _ = _ := by ring
    have hterm : ∀ j : Fin t,
        InWeightedWiener (2 * (m - (t + 1)))
          (fun n => faddeevInvCoeff σ ξ k L n (j.val + 1) *
            l1Conv qCoeff (cgoExpCoeff σ ξ k L qCoeff srcCoeff (t - j.val)) n) ∧
        wienerNorm (2 * (m - (t + 1)))
          (fun n => faddeevInvCoeff σ ξ k L n (j.val + 1) *
            l1Conv qCoeff (cgoExpCoeff σ ξ k L qCoeff srcCoeff (t - j.val)) n) ≤
          faddeevCoeffConst (j.val + 1) L * (smoothWienerConst m L * k ^ 2 * M) *
            cgoExpConst m L k M (t - j.val) * B ^ t := by
      intro j
      have hsub_ih := ih (t - j.val) (by omega) (by omega) (by omega)
      have hq_sub : InWeightedWiener (2 * (m - (t - j.val))) qCoeff := hq.mono (by omega)
      have hq_sub_le : wienerNorm (2 * (m - (t - j.val))) qCoeff ≤
          smoothWienerConst m L * k ^ 2 * M :=
        (wienerNorm_mono (by omega : 2 * (m - (t - j.val)) ≤ 2 * m) hq).trans hq_le
      have hconv := inWeightedWiener_l1Conv_and_le hq_sub hsub_ih.1
      have hconv_w : InWeightedWiener (2 * (m - (t + 1)) + 2 * j.val)
          (l1Conv qCoeff (cgoExpCoeff σ ξ k L qCoeff srcCoeff (t - j.val))) :=
        hconv.1.mono (by omega)
      have hmul := inWeightedWiener_faddeevInvCoeff_mul (α := 2 * (m - (t + 1))) (p := j.val + 1)
        (by omega) hσ ξ k hL hconv_w
      refine ⟨hmul.1, ?_⟩
      have hconv_le : wienerNorm (2 * (m - (t + 1)) + 2 * j.val)
          (l1Conv qCoeff (cgoExpCoeff σ ξ k L qCoeff srcCoeff (t - j.val))) ≤
          (smoothWienerConst m L * k ^ 2 * M) *
            (cgoExpConst m L k M (t - j.val) * B ^ (t - j.val - 1)) :=
        (wienerNorm_mono (by omega) hconv.1).trans
          (hconv.2.trans (mul_le_mul hq_sub_le hsub_ih.2 (wienerNorm_nonneg _ _) (by positivity)))
      have hBpow : B ^ j.val * B ^ (t - j.val - 1) ≤ B ^ t := by
        rw [← pow_add]
        exact pow_le_pow_right₀ hB1 (by omega)
      have hc1 := faddeevCoeffConst_nonneg (j.val + 1) hL
      have hc2 := cgoExpConst_nonneg m hL k hM (t - j.val)
      calc _ ≤ faddeevCoeffConst (j.val + 1) L * B ^ j.val *
              wienerNorm (2 * (m - (t + 1)) + 2 * j.val)
                (l1Conv qCoeff (cgoExpCoeff σ ξ k L qCoeff srcCoeff (t - j.val))) := by
            simpa using hmul.2
        _ ≤ faddeevCoeffConst (j.val + 1) L * B ^ j.val *
              ((smoothWienerConst m L * k ^ 2 * M) *
                (cgoExpConst m L k M (t - j.val) * B ^ (t - j.val - 1))) :=
            mul_le_mul_of_nonneg_left hconv_le (by positivity)
        _ = faddeevCoeffConst (j.val + 1) L * (smoothWienerConst m L * k ^ 2 * M) *
              cgoExpConst m L k M (t - j.val) * (B ^ j.val * B ^ (t - j.val - 1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hBpow (by positivity)
    have hsum_w := inWeightedWiener_sum Finset.univ (fun j _ => (hterm j).1)
    refine ⟨hlead.1.add hsum_w, ?_⟩
    calc wienerNorm (2 * (m - (t + 1))) _
        ≤ wienerNorm (2 * (m - (t + 1)))
            (fun n => faddeevInvCoeff σ ξ k L n (t + 1) * srcCoeff n) +
          wienerNorm (2 * (m - (t + 1)))
            (fun n => ∑ j : Fin t,
              faddeevInvCoeff σ ξ k L n (j.val + 1) *
                l1Conv qCoeff (cgoExpCoeff σ ξ k L qCoeff srcCoeff (t - j.val)) n) :=
          wienerNorm_add_le hlead.1 hsum_w
      _ ≤ faddeevCoeffConst (t + 1) L * (smoothWienerConst m L * k ^ 2 * M) * B ^ t +
          ∑ j : Fin t,
            faddeevCoeffConst (j.val + 1) L * (smoothWienerConst m L * k ^ 2 * M) *
              cgoExpConst m L k M (t - j.val) * B ^ t :=
          add_le_add hlead_le
            ((wienerNorm_sum_le Finset.univ (fun j _ => (hterm j).1)).trans
              (Finset.sum_le_sum fun j _ => (hterm j).2))
      _ = _ := by rw [add_mul, Finset.sum_mul]

/-- Totalized `L²(𝕋³)` synthesis of the `p`-th CGO remainder expansion coefficient (independent
of `s`). -/
def cgoExpL2 (σ : ℝ) (ξ : R3) (k : ℝ) {X : Set R3} (hX : MeasurableSet X) (η : LInfR3 X)
    {L : ℝ} (hL : 0 < L) (p : ℕ) : L2Torus3 :=
  let qC := fun n => mFourierCoeff (torusContrastFun k η (cgoFrame ξ) L) n
  let sC := fun n =>
    mFourierCoeff (torusSource k hX η (cgoFrame ξ) hL : UnitAddTorus (Fin 3) → ℂ) n
  let a := cgoExpCoeff σ ξ k L qC sC p
  open Classical in
  if h : InWeightedWiener 0 a then synthL1 (toL1Z3 a h) else 0

theorem norm_cgoExpL2_le {m : ℕ} {σ : ℝ} (hσ : |σ| = 1) (ξ : R3) (k : ℝ) {X : Set R3}
    (hX : MeasurableSet X) {R L M : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hRL : 2 * R < L) {η : LInfR3 X} (hη : η ∈ smoothClass X (2 * m + 4) M)
    {p : ℕ} (hp1 : 1 ≤ p) (hpm : p ≤ m) :
    ‖cgoExpL2 σ ξ k hX η (by linarith : 0 < L) p‖ ≤
      cgoExpConst m L k M p * (1 + |k| + ‖ξ‖) ^ (p - 1) := by
  have hL : 0 < L := by linarith
  have hM : 0 ≤ M := by
    obtain ⟨f, _, _, hb, _⟩ := hη
    exact (norm_nonneg _).trans (hb 0 (Nat.zero_le _) 0)
  obtain ⟨hq, hq_le, hs, hs_le⟩ := smoothClass_mem_weightedWiener m k hX hR hXsub hRL hη
    (cgoFrame ξ)
  have hcoef := inWeightedWiener_cgoExpCoeff_and_le hσ ξ k hL hM hq hq_le hs hs_le p hp1 hpm
  have h0 : InWeightedWiener 0 (cgoExpCoeff σ ξ k L
      (fun n => mFourierCoeff (torusContrastFun k η (cgoFrame ξ) L) n)
      (fun n => mFourierCoeff (torusSource k hX η (cgoFrame ξ) hL :
        UnitAddTorus (Fin 3) → ℂ) n) p) := hcoef.1.mono (Nat.zero_le _)
  unfold cgoExpL2
  dsimp only
  rw [dite_eq_left h0]
  exact (norm_synthL1_toL1Z3_le _ h0).trans
    ((wienerNorm_mono (Nat.zero_le _) hcoef.1).trans hcoef.2)

/-- Explicit constant for the `O((1 + |k| + ‖ξ‖)^{m-1} / s^m)` CGO remainder expansion error. -/
def cgoRemExpConst (m : ℕ) (L k M : ℝ) : ℝ :=
  2 * (faddeevRemConst m L * (smoothWienerConst m L * k ^ 2 * M) +
    ∑ p ∈ Finset.Ico 1 m,
      faddeevRemConst (m - p) L * (smoothWienerConst m L * k ^ 2 * M) * cgoExpConst m L k M p)

theorem cgoRemExpConst_nonneg (m : ℕ) {L : ℝ} (hL : 0 < L) (k : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ cgoRemExpConst m L k M := by
  unfold cgoRemExpConst
  have h1 := faddeevRemConst_nonneg m hL
  have h2 := smoothWienerConst_pos m hL
  refine mul_nonneg (by norm_num) (add_nonneg (by positivity) (Finset.sum_nonneg fun p _ => ?_))
  have h3 := faddeevRemConst_nonneg (m - p) hL
  have h4 := cgoExpConst_nonneg m hL k hM p
  positivity

/-- **Order-`m` asymptotic expansion of the arbitrary-contrast 3D Faddeev CGO remainder:**
for `η ∈ smoothClass X (2 * m + 4) M` and `s ≥ max (2 * (1 + |k| + ‖ξ‖)) (L * k² * M / π + 1)`,
`‖r_{σ,s} - ∑_{1 ≤ p < m} s^{-p} r_p‖₂ ≤ cgoRemExpConst m L k M * (1 + |k| + ‖ξ‖)^{m-1} / s^m`. -/
theorem cgoRemainderG_expansion_3D {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : |σ| = 1) (ξ : R3) (k : ℝ)
    {X : Set R3} (hX : MeasurableSet X) {R L M : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L) {η : LInfR3 X}
    (hη : η ∈ smoothClass X (2 * m + 4) M) {s : ℝ}
    (hs : max (2 * (1 + |k| + ‖ξ‖)) (L * k ^ 2 * M / Real.pi + 1) ≤ s) :
    ‖cgoRemainderG (faddeevSignVec σ ξ k s) (cgoFrame ξ) k hX η
        (admissible_faddeevSignVec hσ ξ k (lt_of_lt_of_le (by
            have : 0 ≤ |k| := abs_nonneg k
            have : 0 ≤ ‖ξ‖ := norm_nonneg ξ
            linarith) ((le_max_left _ _).trans hs))) (by linarith : 0 < L) -
      ∑ p ∈ Finset.Ico 1 m, ((s : ℂ)⁻¹) ^ p • cgoExpL2 σ ξ k hX η (by linarith : 0 < L) p‖ ≤
      cgoRemExpConst m L k M * (1 + |k| + ‖ξ‖) ^ (m - 1) / s ^ m := by
  have hL : 0 < L := by linarith
  have hM : 0 ≤ M := by
    obtain ⟨f, _, _, hb, _⟩ := hη
    exact (norm_nonneg _).trans (hb 0 (Nat.zero_le _) 0)
  set B := 1 + |k| + ‖ξ‖
  have hB1 : 1 ≤ B := by dsimp [B]; linarith [abs_nonneg k, norm_nonneg ξ]
  have hsB : 2 * B ≤ s := (le_max_left _ _).trans hs
  have hsM : L * k ^ 2 * M / Real.pi + 1 ≤ s := (le_max_right _ _).trans hs
  have hs_pos : 0 < s := by linarith
  have hη_le : ‖η‖ ≤ M := by
    have hmem := smoothClass_subset_passiveBall hXsub (2 * m + 4) hM hη
    exact hmem.2
  have hs_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s := by
    have h1 : L * k ^ 2 * ‖η‖ / (2 * Real.pi) ≤ L * k ^ 2 * M / Real.pi := by
      have hnum : L * k ^ 2 * ‖η‖ ≤ L * k ^ 2 * M :=
        mul_le_mul_of_nonneg_left hη_le (by positivity)
      calc L * k ^ 2 * ‖η‖ / (2 * Real.pi)
          ≤ L * k ^ 2 * M / (2 * Real.pi) := div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ L * k ^ 2 * M / Real.pi := by
            refine div_le_div_of_nonneg_left (by positivity) Real.pi_pos (by linarith [Real.pi_pos])
    linarith
  set b := cgoFrame ξ
  set ζ := faddeevSignVec σ ξ k s
  set hadm := admissible_faddeevSignVec hσ ξ k hs_pos
  set G := faddeevTorusOpG ζ b hadm hL
  set Mq := torusContrastMulCLM k hX η b hL
  set src := torusSource k hX η b hL
  set r := cgoRemainderG ζ b k hX η hadm hL
  set rPoly := ∑ p ∈ Finset.Ico 1 m, ((s : ℂ)⁻¹) ^ p • cgoExpL2 σ ξ k hX η hL p
  set qC := fun n => mFourierCoeff (torusContrastFun k η b L) n
  set sC := fun n => mFourierCoeff (src : UnitAddTorus (Fin 3) → ℂ) n
  set rC := cgoExpCoeff σ ξ k L qC sC
  obtain ⟨hqW, hq_le, hsW, hs_le⟩ := smoothClass_mem_weightedWiener m k hX hR hXsub hRL hη b
  have hrW : ∀ p ∈ Finset.Ico 1 m, InWeightedWiener (2 * (m - p)) (rC p) ∧
      wienerNorm (2 * (m - p)) (rC p) ≤ cgoExpConst m L k M p * B ^ (p - 1) :=
    fun p hp => inWeightedWiener_cgoExpCoeff_and_le hσ ξ k hL hM hqW hq_le hsW hs_le p
      (Finset.mem_Ico.mp hp).1 (Finset.mem_Ico.mp hp).2.le
  have hrPoly_eq : ∀ p (hp : p ∈ Finset.Ico 1 m),
      cgoExpL2 σ ξ k hX η hL p = synthL1 (toL1Z3 (rC p) ((hrW p hp).1.mono (Nat.zero_le _))) := by
    intro p hp
    unfold cgoExpL2; dsimp only
    rw [dite_eq_left ((hrW p hp).1.mono (Nat.zero_le _))]
  have hqL2_ae : (torusContrastFun k η b L) =ᵐ[torusMeasure3]
      synthL1 (toL1Z3 qC (hqW.mono (Nat.zero_le _))) := by
    have hqM : MemLp (torusContrastFun k η b L) 2 torusMeasure3 :=
      MemLp.of_bound (aestronglyMeasurable_torusContrastFun k hX η b hL) (k ^ 2 * ‖η‖)
        (ae_norm_torusContrastFun_le k hX η b hL)
    let qL2 : L2Torus3 := hqM.toLp (torusContrastFun k η b L)
    have hq_coe : (qL2 : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3] torusContrastFun k η b L :=
      hqM.coeFn_toLp
    have hcoef_eq : (fun n => mFourierCoeff (qL2 : UnitAddTorus (Fin 3) → ℂ) n) = qC := by
      funext n; unfold mFourierCoeff
      exact integral_congr_ae (hq_coe.mono fun τ hτ => by dsimp only; rw [hτ])
    have hq0 : InWeightedWiener 0 (fun n => mFourierCoeff (qL2 : UnitAddTorus (Fin 3) → ℂ) n) := by
      rw [hcoef_eq]; exact hqW.mono (Nat.zero_le _)
    have hsyn := ae_eq_synthL1_of_inWeightedWiener qL2 hq0
    have hto : toL1Z3 _ hq0 = toL1Z3 qC (hqW.mono (Nat.zero_le _)) := by
      ext n; simp [hcoef_eq]
    rw [hto] at hsyn
    exact hq_coe.symm.trans hsyn
  have hMq_repr : ∀ p ∈ Finset.Ico 1 m, ∀ n : Fin 3 → ℤ,
      (UnitAddTorus.mFourierBasis (d := Fin 3)).repr (Mq (cgoExpL2 σ ξ k hX η hL p)) n =
        l1Conv qC (rC p) n := by
    intro p hp n
    rw [mFourierBasis_repr, hrPoly_eq p hp]
    have hcoe : (Mq (synthL1 (toL1Z3 (rC p) ((hrW p hp).1.mono (Nat.zero_le _)))) :
        UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3]
        fun τ => torusContrastFun k η b L τ *
          synthL1 (toL1Z3 (rC p) ((hrW p hp).1.mono (Nat.zero_le _))) τ :=
      torusContrastMulCLM_coeFn k hX η b hL _
    have h1 : mFourierCoeff (Mq (synthL1 (toL1Z3 (rC p) ((hrW p hp).1.mono (Nat.zero_le _)))) :
        UnitAddTorus (Fin 3) → ℂ) n =
        mFourierCoeff (fun τ => torusContrastFun k η b L τ *
          synthL1 (toL1Z3 (rC p) ((hrW p hp).1.mono (Nat.zero_le _))) τ) n :=
      integral_congr_ae (hcoe.mono fun τ hτ => by dsimp only; rw [hτ])
    rw [h1]
    have hqM : MemLp (torusContrastFun k η b L) 2 torusMeasure3 :=
      MemLp.of_bound (aestronglyMeasurable_torusContrastFun k hX η b hL) (k ^ 2 * ‖η‖)
        (ae_norm_torusContrastFun_le k hX η b hL)
    let qL2 : L2Torus3 := hqM.toLp (torusContrastFun k η b L)
    have hq_coe : (qL2 : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3] torusContrastFun k η b L :=
      hqM.coeFn_toLp
    have h2 : mFourierCoeff (fun τ => torusContrastFun k η b L τ *
          synthL1 (toL1Z3 (rC p) ((hrW p hp).1.mono (Nat.zero_le _))) τ) n =
        mFourierCoeff (fun τ => qL2 τ *
          synthL1 (toL1Z3 (rC p) ((hrW p hp).1.mono (Nat.zero_le _))) τ) n :=
      integral_congr_ae (hq_coe.mono fun τ hτ => by dsimp only; rw [hτ])
    rw [h2]
    exact repr_mul_synthL1_eq_l1Conv qL2 (hqW.mono (Nat.zero_le _))
      ((hrW p hp).1.mono (Nat.zero_le _)) (hq_coe.trans hqL2_ae) n
  let rhs : L2Torus3 := G src + G (Mq rPoly) - rPoly
  have hE_eq : r - rPoly = rhs + G (Mq (r - rPoly)) := by
    have hsol := cgoRemainderG_solves ζ b k hX η hadm hL hs_big
    have hmap : G (Mq (r - rPoly)) = G (Mq r) - G (Mq rPoly) := by
      rw [map_sub, map_sub]
    dsimp [rhs]
    rw [hmap, ← hsol]
    abel
  have hT_le : ‖cgoIterOpG ζ b k hX η hadm hL‖ ≤ 1 / 2 := by
    refine (norm_cgoIterOpG_le ζ b k hX η hadm hL).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    have h1 : L * k ^ 2 * ‖η‖ ≤ L * k ^ 2 * M :=
      mul_le_mul_of_nonneg_left hη_le (by positivity)
    have h2 : L * k ^ 2 * M ≤ Real.pi * s := by
      have := (div_le_iff₀ Real.pi_pos).mp (show L * k ^ 2 * M / Real.pi ≤ s by linarith)
      linarith
    linarith
  have hE_le : ‖r - rPoly‖ ≤ 2 * ‖rhs‖ := by
    have h1 : ‖r - rPoly‖ ≤ ‖rhs‖ + (1 / 2) * ‖r - rPoly‖ := by
      calc ‖r - rPoly‖ = ‖rhs + G (Mq (r - rPoly))‖ := by rw [← hE_eq]
        _ ≤ ‖rhs‖ + ‖cgoIterOpG ζ b k hX η hadm hL (r - rPoly)‖ := norm_add_le _ _
        _ ≤ ‖rhs‖ + ‖cgoIterOpG ζ b k hX η hadm hL‖ * ‖r - rPoly‖ := by
            linarith [(cgoIterOpG ζ b k hX η hadm hL).le_opNorm (r - rPoly)]
        _ ≤ ‖rhs‖ + (1 / 2) * ‖r - rPoly‖ := by
            linarith [mul_le_mul_of_nonneg_right hT_le (norm_nonneg (r - rPoly))]
    linarith
  -- Compute exact Fourier representation of `rhs`
  let remSeq : (Fin 3 → ℤ) → ℂ := fun n =>
    faddeevRemMult σ ξ k s L m n * sC n +
      ∑ p ∈ Finset.Ico 1 m,
        ((s : ℂ)⁻¹) ^ p * (faddeevRemMult σ ξ k s L (m - p) n * l1Conv qC (rC p) n)
  have hrhs_repr : ∀ n : Fin 3 → ℤ,
      (UnitAddTorus.mFourierBasis (d := Fin 3)).repr rhs n = remSeq n := by
    intro n
    dsimp [rhs, remSeq, G]
    rw [map_sub, map_add, lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply,
      faddeevTorusOpG_repr, faddeevTorusOpG_repr, mFourierBasis_repr]
    simp only [rPoly, map_sum, map_smul, lp.coeFn_sum, lp.coeFn_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    have hGsrc : (faddeevEigG ζ b L n)⁻¹ * sC n =
        (∑ p ∈ Finset.Ico 1 m, faddeevInvCoeff σ ξ k L n p * ((s : ℂ)⁻¹) ^ p) * sC n +
          faddeevRemMult σ ξ k s L m n * sC n := by
      unfold faddeevRemMult; ring
    have hGmq : ∑ p ∈ Finset.Ico 1 m,
        (faddeevEigG ζ b L n)⁻¹ * (((s : ℂ)⁻¹) ^ p *
          (UnitAddTorus.mFourierBasis (d := Fin 3)).repr (Mq (cgoExpL2 σ ξ k hX η hL p)) n) =
        (∑ p ∈ Finset.Ico 1 m,
          ∑ j ∈ Finset.Ico 1 (m - p),
            ((s : ℂ)⁻¹) ^ (p + j) *
              (faddeevInvCoeff σ ξ k L n j * l1Conv qC (rC p) n)) +
        ∑ p ∈ Finset.Ico 1 m,
          ((s : ℂ)⁻¹) ^ p * (faddeevRemMult σ ξ k s L (m - p) n * l1Conv qC (rC p) n) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [hMq_repr p hp n]
      have hsp : (faddeevEigG ζ b L n)⁻¹ =
          (∑ j ∈ Finset.Ico 1 (m - p), faddeevInvCoeff σ ξ k L n j * ((s : ℂ)⁻¹) ^ j) +
            faddeevRemMult σ ξ k s L (m - p) n := by
        unfold faddeevRemMult; ring
      rw [hsp, add_mul, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [pow_add]; ring
      · ring
    have hreindex :
        ∑ p ∈ Finset.Ico 1 m, ∑ j ∈ Finset.Ico 1 (m - p),
          ((s : ℂ)⁻¹) ^ (p + j) * (faddeevInvCoeff σ ξ k L n j * l1Conv qC (rC p) n) =
        ∑ t ∈ Finset.Ico 1 m, ((s : ℂ)⁻¹) ^ t *
          ∑ j : Fin (t - 1),
            faddeevInvCoeff σ ξ k L n (j.val + 1) * l1Conv qC (rC (t - 1 - j.val)) n := by
      let S₁ : Finset (ℕ × ℕ) :=
        (Finset.Ico 1 m).biUnion fun p => (Finset.Ico 1 (m - p)).image fun j => (p, j)
      let S₂ : Finset (ℕ × ℕ) :=
        (Finset.Ico 1 m).biUnion fun t => (Finset.range (t - 1)).image fun j => (t - 1 - j, j + 1)
      have hS_eq : S₁ = S₂ := by
        ext ⟨p, j⟩
        simp only [S₁, S₂, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image,
          Finset.mem_range, Prod.mk.injEq]
        constructor
        · rintro ⟨p', ⟨hp1, hpm⟩, j', ⟨hj1, hjm⟩, rfl, rfl⟩
          exact ⟨p' + j', ⟨by omega, by omega⟩, j' - 1, by omega, by omega, by omega⟩
        · rintro ⟨t, ⟨ht1, htm⟩, j', hj', hp, hj⟩
          exact ⟨p, ⟨by omega, by omega⟩, j, ⟨by omega, by omega⟩, rfl, rfl⟩
      have hlhs : ∑ p ∈ Finset.Ico 1 m, ∑ j ∈ Finset.Ico 1 (m - p),
          ((s : ℂ)⁻¹) ^ (p + j) * (faddeevInvCoeff σ ξ k L n j * l1Conv qC (rC p) n) =
          ∑ x ∈ S₁, ((s : ℂ)⁻¹) ^ (x.1 + x.2) *
            (faddeevInvCoeff σ ξ k L n x.2 * l1Conv qC (rC x.1) n) := by
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
        · intro p₁ _ p₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx₁
          obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hx₂
          exact hne (Prod.mk.inj heq).1.symm
      have hrhs : ∑ t ∈ Finset.Ico 1 m, ((s : ℂ)⁻¹) ^ t *
          ∑ j : Fin (t - 1),
            faddeevInvCoeff σ ξ k L n (j.val + 1) * l1Conv qC (rC (t - 1 - j.val)) n =
          ∑ x ∈ S₂, ((s : ℂ)⁻¹) ^ (x.1 + x.2) *
            (faddeevInvCoeff σ ξ k L n x.2 * l1Conv qC (rC x.1) n) := by
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun t ht => ?_
          rw [Finset.sum_image (fun j₁ _ j₂ _ h => by
            have := (Prod.mk.inj h).2; omega)]
          rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range
            (fun j => ((s : ℂ)⁻¹) ^ t *
              (faddeevInvCoeff σ ξ k L n (j + 1) * l1Conv qC (rC (t - 1 - j)) n))]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjt : j < t - 1 := Finset.mem_range.mp hj
          have ht1 : 1 ≤ t := (Finset.mem_Ico.mp ht).1
          rw [show t - 1 - j + (j + 1) = t by omega]
        · intro t₁ ht₁ t₂ ht₂ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hx₁
          obtain ⟨j₂, hj₂, heq⟩ := Finset.mem_image.mp hx₂
          have ht₁1 : 1 ≤ t₁ := (Finset.mem_Ico.mp ht₁).1
          have ht₂1 : 1 ≤ t₂ := (Finset.mem_Ico.mp ht₂).1
          have hj₁t : j₁ < t₁ - 1 := Finset.mem_range.mp hj₁
          have hj₂t : j₂ < t₂ - 1 := Finset.mem_range.mp hj₂
          have h1 := (Prod.mk.inj heq).1
          have h2 := (Prod.mk.inj heq).2
          exact hne (by omega)
      rw [hlhs, hrhs, hS_eq]
    have hrepr_r : ∀ p ∈ Finset.Ico 1 m,
        (UnitAddTorus.mFourierBasis (d := Fin 3)).repr (cgoExpL2 σ ξ k hX η hL p) n = rC p n := by
      intro p hp
      rw [hrPoly_eq p hp, repr_synthL1, toL1Z3_apply]
    have hsum_r : ∑ p ∈ Finset.Ico 1 m,
        ((s : ℂ)⁻¹) ^ p *
          (UnitAddTorus.mFourierBasis (d := Fin 3)).repr (cgoExpL2 σ ξ k hX η hL p) n =
        ∑ p ∈ Finset.Ico 1 m,
          ((s : ℂ)⁻¹) ^ p * (faddeevInvCoeff σ ξ k L n p * sC n) +
        ∑ p ∈ Finset.Ico 1 m, ((s : ℂ)⁻¹) ^ p *
          ∑ j : Fin (p - 1),
            faddeevInvCoeff σ ξ k L n (j.val + 1) * l1Conv qC (rC (p - 1 - j.val)) n := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [hrepr_r p hp]
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Ico.mp hp).1
      have hrec : rC (t + 1) n =
          faddeevInvCoeff σ ξ k L n (t + 1) * sC n +
            ∑ j : Fin t, faddeevInvCoeff σ ξ k L n (j.val + 1) *
              l1Conv qC (rC (t - j.val)) n := by
        change cgoExpCoeff σ ξ k L qC sC (t + 1) n = _
        rw [cgoExpCoeff]
      rw [hrec, mul_add]
      simp only [add_tsub_cancel_right]
      congr 2
    rw [hGsrc, hGmq, hreindex]
    rw [Finset.sum_mul, hsum_r]
    have heq_lead : ∑ p ∈ Finset.Ico 1 m,
        faddeevInvCoeff σ ξ k L n p * ((s : ℂ)⁻¹) ^ p * sC n =
        ∑ p ∈ Finset.Ico 1 m, ((s : ℂ)⁻¹) ^ p * (faddeevInvCoeff σ ξ k L n p * sC n) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [heq_lead]
    ring
  -- Bound `‖rhs‖₂ ≤ wienerNorm 0 remSeq`
  have hrem0 := inWeightedWiener_faddeevRemMult_mul hm hσ ξ k hL hsB (hsW.mono (by omega))
  have hremp : ∀ p ∈ Finset.Ico 1 m,
      InWeightedWiener 0 (fun n => ((s : ℂ)⁻¹) ^ p *
        (faddeevRemMult σ ξ k s L (m - p) n * l1Conv qC (rC p) n)) ∧
      wienerNorm 0 (fun n => ((s : ℂ)⁻¹) ^ p *
        (faddeevRemMult σ ξ k s L (m - p) n * l1Conv qC (rC p) n)) ≤
        faddeevRemConst (m - p) L * (smoothWienerConst m L * k ^ 2 * M) *
          cgoExpConst m L k M p * B ^ (m - 1) / s ^ m := by
    intro p hp
    have hp1 : 1 ≤ p := (Finset.mem_Ico.mp hp).1
    have hpm : p < m := (Finset.mem_Ico.mp hp).2
    have hq_sub : InWeightedWiener (2 * (m - p)) qC := hqW.mono (by omega)
    have hq_sub_le : wienerNorm (2 * (m - p)) qC ≤ smoothWienerConst m L * k ^ 2 * M :=
      (wienerNorm_mono (by omega : 2 * (m - p) ≤ 2 * m) hqW).trans hq_le
    have hconv := inWeightedWiener_l1Conv_and_le hq_sub (hrW p hp).1
    have hconv_w : InWeightedWiener (2 * (m - p - 1)) (l1Conv qC (rC p)) :=
      hconv.1.mono (by omega)
    have hrm := inWeightedWiener_faddeevRemMult_mul (m := m - p) (by omega) hσ ξ k hL hsB hconv_w
    refine ⟨hrm.1.smul _, ?_⟩
    rw [wienerNorm_smul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
    have hsw_pos := smoothWienerConst_pos m hL
    have hconv_le : wienerNorm (2 * (m - p - 1)) (l1Conv qC (rC p)) ≤
        (smoothWienerConst m L * k ^ 2 * M) * (cgoExpConst m L k M p * B ^ (p - 1)) :=
      (wienerNorm_mono (by omega) hconv.1).trans
        (hconv.2.trans (mul_le_mul hq_sub_le (hrW p hp).2 (wienerNorm_nonneg _ _) (by positivity)))
    have hBpow : B ^ (m - p - 1) * B ^ (p - 1) ≤ B ^ (m - 1) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hB1 (by omega)
    have hspow : (s⁻¹) ^ p / s ^ (m - p) = (s ^ m)⁻¹ := by
      rw [inv_pow, div_eq_mul_inv, ← mul_inv, ← pow_add, Nat.add_sub_cancel' hpm.le]
    have hrc := faddeevRemConst_nonneg (m - p) hL
    have hsw := smoothWienerConst_pos m hL
    have hec := cgoExpConst_nonneg m hL k hM p
    calc (s⁻¹) ^ p * wienerNorm 0 (fun n => faddeevRemMult σ ξ k s L (m - p) n *
            l1Conv qC (rC p) n)
        ≤ (s⁻¹) ^ p * ((faddeevRemConst (m - p) L * B ^ (m - p - 1) / s ^ (m - p)) *
            wienerNorm (2 * (m - p - 1)) (l1Conv qC (rC p))) :=
          mul_le_mul_of_nonneg_left hrm.2 (by positivity)
      _ ≤ (s⁻¹) ^ p * ((faddeevRemConst (m - p) L * B ^ (m - p - 1) / s ^ (m - p)) *
            ((smoothWienerConst m L * k ^ 2 * M) * (cgoExpConst m L k M p * B ^ (p - 1)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hconv_le (by positivity)) (by positivity)
      _ = faddeevRemConst (m - p) L * (smoothWienerConst m L * k ^ 2 * M) *
            cgoExpConst m L k M p * (B ^ (m - p - 1) * B ^ (p - 1)) *
            ((s⁻¹) ^ p / s ^ (m - p)) := by ring
      _ = faddeevRemConst (m - p) L * (smoothWienerConst m L * k ^ 2 * M) *
            cgoExpConst m L k M p * (B ^ (m - p - 1) * B ^ (p - 1)) / s ^ m := by
          rw [hspow, div_eq_mul_inv]
      _ ≤ faddeevRemConst (m - p) L * (smoothWienerConst m L * k ^ 2 * M) *
            cgoExpConst m L k M p * B ^ (m - 1) / s ^ m :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hBpow (by positivity)) (by positivity)
  have hremSeq_w : InWeightedWiener 0 remSeq :=
    hrem0.1.add (inWeightedWiener_sum (Finset.Ico 1 m) fun p hp => (hremp p hp).1)
  have hrhs_norm : ‖rhs‖ ≤ wienerNorm 0 remSeq := by
    have heq_l2 : (UnitAddTorus.mFourierBasis (d := Fin 3)).repr rhs =
        l1ToL2 (toL1Z3 remSeq hremSeq_w) := by
      ext n; rw [hrhs_repr n, l1ToL2_apply, toL1Z3_apply]
    calc ‖rhs‖ = ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr rhs‖ :=
          ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr.norm_map rhs).symm
      _ = ‖l1ToL2 (toL1Z3 remSeq hremSeq_w)‖ := by rw [heq_l2]
      _ ≤ wienerNorm 0 remSeq := (norm_l1ToL2_le _).trans_eq (norm_toL1Z3 _ _)
  have hrem0_le : wienerNorm 0 (fun n => faddeevRemMult σ ξ k s L m n * sC n) ≤
      faddeevRemConst m L * (smoothWienerConst m L * k ^ 2 * M) * B ^ (m - 1) / s ^ m := by
    have hsm := (wienerNorm_mono (by omega : 2 * (m - 1) ≤ 2 * m) hsW).trans hs_le
    have hrc := faddeevRemConst_nonneg m hL
    calc _ ≤ (faddeevRemConst m L * B ^ (m - 1) / s ^ m) * wienerNorm (2 * (m - 1)) sC := hrem0.2
      _ ≤ (faddeevRemConst m L * B ^ (m - 1) / s ^ m) * (smoothWienerConst m L * k ^ 2 * M) :=
          mul_le_mul_of_nonneg_left hsm (by positivity)
      _ = _ := by ring
  have hremSeq_le : wienerNorm 0 remSeq ≤
      (faddeevRemConst m L * (smoothWienerConst m L * k ^ 2 * M) +
        ∑ p ∈ Finset.Ico 1 m,
          faddeevRemConst (m - p) L * (smoothWienerConst m L * k ^ 2 * M) *
            cgoExpConst m L k M p) * B ^ (m - 1) / s ^ m := by
    calc wienerNorm 0 remSeq
        ≤ wienerNorm 0 (fun n => faddeevRemMult σ ξ k s L m n * sC n) +
          wienerNorm 0 (fun n => ∑ p ∈ Finset.Ico 1 m,
            ((s : ℂ)⁻¹) ^ p * (faddeevRemMult σ ξ k s L (m - p) n * l1Conv qC (rC p) n)) :=
          wienerNorm_add_le hrem0.1
            (inWeightedWiener_sum (Finset.Ico 1 m) fun p hp => (hremp p hp).1)
      _ ≤ faddeevRemConst m L * (smoothWienerConst m L * k ^ 2 * M) * B ^ (m - 1) / s ^ m +
          ∑ p ∈ Finset.Ico 1 m,
            faddeevRemConst (m - p) L * (smoothWienerConst m L * k ^ 2 * M) *
              cgoExpConst m L k M p * B ^ (m - 1) / s ^ m :=
          add_le_add hrem0_le
            ((wienerNorm_sum_le (Finset.Ico 1 m) fun p hp => (hremp p hp).1).trans
              (Finset.sum_le_sum fun p hp => (hremp p hp).2))
      _ = _ := by rw [add_mul, add_div, Finset.sum_mul, Finset.sum_div]
  calc ‖r - rPoly‖ ≤ 2 * ‖rhs‖ := hE_le
    _ ≤ 2 * wienerNorm 0 remSeq := mul_le_mul_of_nonneg_left hrhs_norm (by norm_num)
    _ ≤ cgoRemExpConst m L k M * B ^ (m - 1) / s ^ m := by
        calc 2 * wienerNorm 0 remSeq
            ≤ 2 * ((faddeevRemConst m L * (smoothWienerConst m L * k ^ 2 * M) +
                ∑ p ∈ Finset.Ico 1 m,
                  faddeevRemConst (m - p) L * (smoothWienerConst m L * k ^ 2 * M) *
                    cgoExpConst m L k M p) * B ^ (m - 1) / s ^ m) :=
              mul_le_mul_of_nonneg_left hremSeq_le (by norm_num)
          _ = cgoRemExpConst m L k M * B ^ (m - 1) / s ^ m := by
              unfold cgoRemExpConst; ring

end WeightedTorusWienerAndCGORemainderExpansion

/-! ### Section 4: Richardson-extrapolated CGO Fourier recovery and capstone -/

section RichardsonFourierRecoveryAndCapstone

/-- **Order-`m` dyadic Richardson-extrapolated Sylvester–Uhlmann CGO product pairing:**
linearly combines `cgoProductPairing` at parameters `s_r = 2^r * s` (`0 ≤ r < m`) with the
exact Lagrange–Richardson weights `richardsonWeight m r` to cancel `s^{-1}, …, s^{-(m-1)}`. -/
def richardsonCgoPairing (m : ℕ) {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (k : ℝ) (η₁ η₂ f : LInfR3 X) (ξ : R3) (s : ℝ) {L : ℝ} (hRL : 2 * R < L) : ℂ :=
  ∑ r : Fin m,
    (richardsonWeight m r : ℂ) * cgoProductPairing hX hR k η₁ η₂ f ξ ((2 : ℝ) ^ (r : ℕ) * s) hRL

/-- Explicit constant bounding the unextrapolated order-`m` CGO product remainder before
Richardson cancellation. -/
def richardsonProdConst (m : ℕ) (L k M : ℝ) : ℝ :=
  2 * cgoRemExpConst m L k M +
    (∑ p ∈ Finset.Ico 1 m, ∑ q ∈ Finset.Ico 1 m,
      if m ≤ p + q then cgoExpConst m L k M p * cgoExpConst m L k M q else 0) +
    2 * (∑ p ∈ Finset.Ico 1 m, cgoExpConst m L k M p) * cgoRemExpConst m L k M +
    cgoRemExpConst m L k M ^ 2

theorem richardsonProdConst_nonneg (m : ℕ) {L : ℝ} (hL : 0 < L) (k : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ richardsonProdConst m L k M := by
  unfold richardsonProdConst
  have h1 := cgoRemExpConst_nonneg m hL k hM
  have h2 : ∀ p, 0 ≤ cgoExpConst m L k M p := cgoExpConst_nonneg m hL k hM
  refine add_nonneg (add_nonneg (add_nonneg (by positivity) ?_) ?_) (by positivity)
  · refine Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => ?_
    split_ifs
    · exact mul_nonneg (h2 p) (h2 q)
    · exact le_rfl
  · exact mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ => h2 p)) h1

private theorem cgoRemainderG_congr_vec {ζ₁ ζ₂ : ComplexVec3} (hζ : ζ₁ = ζ₂)
    (b : OrthonormalBasis (Fin 3) ℝ R3) (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    (η : LInfR3 X) {c : ℝ} (h₁ : FaddeevAdmissible ζ₁ b c) (h₂ : FaddeevAdmissible ζ₂ b c)
    {L : ℝ} (hL : 0 < L) :
    cgoRemainderG ζ₁ b k hX η h₁ hL = cgoRemainderG ζ₂ b k hX η h₂ hL := by
  subst hζ; rfl

private theorem norm_integral_e_q_hp_le {X : Set R3} (hX : MeasurableSet X) (f : LInfR3 X)
    (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) (ξ : R3) (u : L2Torus3) :
    Integrable (fun τ =>
      Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
        torusContrastFun 1 f b L τ * (halfPhase b L (torusToBox b L τ) * u τ)) torusMeasure3 ∧
      ‖∫ τ, Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
        torusContrastFun 1 f b L τ * (halfPhase b L (torusToBox b L τ) * u τ) ∂torusMeasure3‖ ≤
        ‖f‖ * ‖u‖ := by
  let e : UnitAddTorus (Fin 3) → ℂ := fun τ =>
    Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ))
  let hp : UnitAddTorus (Fin 3) → ℂ := fun τ => halfPhase b L (torusToBox b L τ)
  have hmeas : AEStronglyMeasurable
      (fun τ => e τ * torusContrastFun 1 f b L τ * (hp τ * u τ)) torusMeasure3 :=
    (((Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp
          ((continuous_const.inner continuous_id).measurable.comp
            (measurable_torusToBox b L))))).aestronglyMeasurable.mul
      (aestronglyMeasurable_torusContrastFun 1 hX f b hL)).mul
      (((measurable_halfPhase b L).comp (measurable_torusToBox b L)).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable u)))
  have hbd : ∀ᵐ τ ∂torusMeasure3,
      ‖e τ * torusContrastFun 1 f b L τ * (hp τ * u τ)‖ ≤ ‖f‖ * ‖u τ‖ := by
    filter_upwards [ae_norm_torusContrastFun_le 1 hX f b hL] with τ hτ
    have he : ‖e τ‖ = 1 := by
      dsimp [e]; rw [show -Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ) =
        ((-⟪ξ, torusToBox b L τ⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    simp only [norm_mul, he, one_mul, hp, norm_halfPhase] at hτ ⊢
    exact mul_le_mul_of_nonneg_right (by simpa using hτ) (norm_nonneg _)
  obtain ⟨hi, hle⟩ := integrable_and_norm_integral_le ‖f‖
    ((Lp.memLp u).integrable one_le_two).norm hmeas hbd
  exact ⟨hi, hle.trans (mul_le_mul_of_nonneg_left (integral_norm_le_norm u) (norm_nonneg _))⟩

private theorem norm_integral_e_q_hp2_mul_le {X : Set R3} (hX : MeasurableSet X) (f : LInfR3 X)
    (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) (ξ : R3) (u v : L2Torus3) :
    Integrable (fun τ =>
      Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
        torusContrastFun 1 f b L τ * (halfPhase b L (torusToBox b L τ) *
          halfPhase b L (torusToBox b L τ) * (u τ * v τ))) torusMeasure3 ∧
      ‖∫ τ, Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
        torusContrastFun 1 f b L τ * (halfPhase b L (torusToBox b L τ) *
          halfPhase b L (torusToBox b L τ) * (u τ * v τ)) ∂torusMeasure3‖ ≤
        ‖f‖ * (‖u‖ * ‖v‖) := by
  let e : UnitAddTorus (Fin 3) → ℂ := fun τ =>
    Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ))
  let hp : UnitAddTorus (Fin 3) → ℂ := fun τ => halfPhase b L (torusToBox b L τ)
  have hmeas : AEStronglyMeasurable
      (fun τ => e τ * torusContrastFun 1 f b L τ * (hp τ * hp τ * (u τ * v τ))) torusMeasure3 :=
    (((Complex.continuous_exp.measurable.comp (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp
          ((continuous_const.inner continuous_id).measurable.comp
            (measurable_torusToBox b L))))).aestronglyMeasurable.mul
      (aestronglyMeasurable_torusContrastFun 1 hX f b hL)).mul
      ((((measurable_halfPhase b L).comp (measurable_torusToBox b L)).aestronglyMeasurable.mul
        ((measurable_halfPhase b L).comp (measurable_torusToBox b L)).aestronglyMeasurable).mul
        ((Lp.aestronglyMeasurable u).mul (Lp.aestronglyMeasurable v))))
  have hbd : ∀ᵐ τ ∂torusMeasure3,
      ‖e τ * torusContrastFun 1 f b L τ * (hp τ * hp τ * (u τ * v τ))‖ ≤ ‖f‖ * (‖u τ‖ * ‖v τ‖) := by
    filter_upwards [ae_norm_torusContrastFun_le 1 hX f b hL] with τ hτ
    have he : ‖e τ‖ = 1 := by
      dsimp [e]; rw [show -Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ) =
        ((-⟪ξ, torusToBox b L τ⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    simp only [norm_mul, he, one_mul, hp, norm_halfPhase] at hτ ⊢
    exact mul_le_mul_of_nonneg_right (by simpa using hτ) (by positivity)
  have hw : Integrable (fun τ => ‖u τ‖ * ‖v τ‖) torusMeasure3 :=
    (Lp.memLp u).norm.integrable_mul (Lp.memLp v).norm
  obtain ⟨hi, hle⟩ := integrable_and_norm_integral_le ‖f‖ hw hmeas hbd
  exact ⟨hi, hle.trans (mul_le_mul_of_nonneg_left (integral_norm_mul_norm_le u v) (norm_nonneg _))⟩

/-- **Main AH18 Theorem — `O((1 + |k| + ‖ξ‖)^{m-1} / s^m)` Richardson Fourier Recovery (3D):**
for smooth contrasts `η₁, η₂ ∈ smoothClass X (2 * m + 4) M`, ANY `f ∈ L^∞(X)`, and
`s ≥ max (2 * (1 + |k| + ‖ξ‖)) (L * k² * M / π + 1)`, the dyadic order-`m` Richardson
combination recovers `𝓕(1_X f)(ξ / 2π)` at rate `O((1 + |k| + ‖ξ‖)^{m-1} / s^m)`. -/
theorem norm_richardsonCgoPairing_sub_fourier_le {m : ℕ} (hm : 1 ≤ m) {X : Set R3}
    (hX : MeasurableSet X) {R L M : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L) (k : ℝ) {η₁ η₂ : LInfR3 X}
    (hη₁ : η₁ ∈ smoothClass X (2 * m + 4) M) (hη₂ : η₂ ∈ smoothClass X (2 * m + 4) M)
    (f : LInfR3 X) (ξ : R3) {s : ℝ}
    (hs : max (2 * (1 + |k| + ‖ξ‖)) (L * k ^ 2 * M / Real.pi + 1) ≤ s) :
    ‖richardsonCgoPairing m hX hR k η₁ η₂ f ξ s hRL -
        𝓕 (contrastExt X f) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
      ((2 : ℝ) ^ m - 1) * L ^ 3 * ‖f‖ * richardsonProdConst m L k M *
        (1 + |k| + ‖ξ‖) ^ (m - 1) / s ^ m := by
  have hL : 0 < L := by linarith
  have hM : 0 ≤ M := by
    obtain ⟨g, _, _, hb, _⟩ := hη₁
    exact (norm_nonneg _).trans (hb 0 (Nat.zero_le _) 0)
  set B := 1 + |k| + ‖ξ‖
  have hB1 : 1 ≤ B := by dsimp [B]; linarith [abs_nonneg k, norm_nonneg ξ]
  set s₀ := max (2 * B) (L * k ^ 2 * M / Real.pi + 1)
  have hs₀_pos : 0 < s₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  set b := cgoFrame ξ
  set r1p : ℕ → L2Torus3 := fun p => cgoExpL2 1 ξ k hX η₁ hL p
  set r2p : ℕ → L2Torus3 := fun p => cgoExpL2 (-1) ξ k hX η₂ hL p
  let I₁ : L2Torus3 → ℂ := fun u =>
    ((L ^ 3 : ℝ) : ℂ) * ∫ τ,
      Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
        torusContrastFun 1 f b L τ * (halfPhase b L (torusToBox b L τ) * u τ) ∂torusMeasure3
  let I₂ : L2Torus3 → L2Torus3 → ℂ := fun u v =>
    ((L ^ 3 : ℝ) : ℂ) * ∫ τ,
      Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
        torusContrastFun 1 f b L τ * (halfPhase b L (torusToBox b L τ) *
          halfPhase b L (torusToBox b L τ) * (u τ * v τ)) ∂torusMeasure3
  have hI₁_add : ∀ u v : L2Torus3, I₁ (u + v) = I₁ u + I₁ v := by
    intro u v
    dsimp [I₁]
    rw [← mul_add, ← integral_add (norm_integral_e_q_hp_le hX f b hL ξ u).1
      (norm_integral_e_q_hp_le hX f b hL ξ v).1]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add u v] with τ hτ
    change Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
        torusContrastFun 1 f b L τ *
        (halfPhase b L (torusToBox b L τ) * ((u + v : L2Torus3) τ)) = _
    rw [hτ, Pi.add_apply]; ring
  have hI₁_smul : ∀ (c : ℂ) (u : L2Torus3), I₁ (c • u) = c * I₁ u := by
    intro c u
    dsimp [I₁]
    have h := integral_const_mul (μ := torusMeasure3) c (fun τ =>
      Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
        torusContrastFun 1 f b L τ * (halfPhase b L (torusToBox b L τ) * u τ))
    calc ((L ^ 3 : ℝ) : ℂ) * ∫ τ,
            Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
              torusContrastFun 1 f b L τ *
              (halfPhase b L (torusToBox b L τ) * (c • u) τ) ∂torusMeasure3
        = ((L ^ 3 : ℝ) : ℂ) * (c * ∫ τ,
            Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
              torusContrastFun 1 f b L τ *
              (halfPhase b L (torusToBox b L τ) * u τ) ∂torusMeasure3) := by
          congr 1; rw [← h]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul c u] with τ hτ
          rw [hτ, Pi.smul_apply, smul_eq_mul]; ring
      _ = _ := by ring
  have hI₁_sum : ∀ (S : Finset ℕ) (u : ℕ → L2Torus3),
      I₁ (∑ p ∈ S, u p) = ∑ p ∈ S, I₁ (u p) := by
    intro S u
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, I₁]
      have h0 : ∫ τ, Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
          torusContrastFun 1 f b L τ *
          (halfPhase b L (torusToBox b L τ) * (0 : L2Torus3) τ) ∂torusMeasure3 = 0 := by
        refine (integral_congr_ae ?_).trans (integral_zero _ _)
        filter_upwards [Lp.coeFn_zero ℂ 2 torusMeasure3] with τ hτ
        rw [hτ, Pi.zero_apply, mul_zero, mul_zero]
      rw [h0, mul_zero]
    | insert a S ha ih => rw [Finset.sum_insert ha, hI₁_add, ih, Finset.sum_insert ha]
  have hI₁_norm : ∀ u : L2Torus3, ‖I₁ u‖ ≤ L ^ 3 * ‖f‖ * ‖u‖ := fun u => by
    dsimp [I₁]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (norm_integral_e_q_hp_le hX f b hL ξ u).2
      (by positivity)).trans_eq (by ring)
  have hI₂_norm : ∀ u v : L2Torus3, ‖I₂ u v‖ ≤ L ^ 3 * ‖f‖ * (‖u‖ * ‖v‖) := fun u v => by
    dsimp [I₂]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (norm_integral_e_q_hp2_mul_le hX f b hL ξ u v).2
      (by positivity)).trans_eq (by ring)
  have hI₂_split : ∀ (u₁ u₂ v₁ v₂ : L2Torus3),
      I₂ (u₁ + u₂) (v₁ + v₂) = I₂ u₁ v₁ + I₂ u₁ v₂ + I₂ u₂ v₁ + I₂ u₂ v₂ := by
    intro u₁ u₂ v₁ v₂
    dsimp [I₂]
    have h1 := (norm_integral_e_q_hp2_mul_le hX f b hL ξ u₁ v₁).1
    have h2 := (norm_integral_e_q_hp2_mul_le hX f b hL ξ u₁ v₂).1
    have h3 := (norm_integral_e_q_hp2_mul_le hX f b hL ξ u₂ v₁).1
    have h4 := (norm_integral_e_q_hp2_mul_le hX f b hL ξ u₂ v₂).1
    have hmul_sum : ((L ^ 3 : ℝ) : ℂ) * (∫ τ,
          Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
            torusContrastFun 1 f b L τ * (halfPhase b L (torusToBox b L τ) *
              halfPhase b L (torusToBox b L τ) *
              ((u₁ + u₂ : L2Torus3) τ * (v₁ + v₂ : L2Torus3) τ)) ∂torusMeasure3) =
        ((L ^ 3 : ℝ) : ℂ) *
          ((∫ τ, Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
              torusContrastFun 1 f b L τ * (halfPhase b L (torusToBox b L τ) *
                halfPhase b L (torusToBox b L τ) * (u₁ τ * v₁ τ)) ∂torusMeasure3) +
           (∫ τ, Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
              torusContrastFun 1 f b L τ * (halfPhase b L (torusToBox b L τ) *
                halfPhase b L (torusToBox b L τ) * (u₁ τ * v₂ τ)) ∂torusMeasure3) +
           (∫ τ, Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
              torusContrastFun 1 f b L τ * (halfPhase b L (torusToBox b L τ) *
                halfPhase b L (torusToBox b L τ) * (u₂ τ * v₁ τ)) ∂torusMeasure3) +
           (∫ τ, Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
              torusContrastFun 1 f b L τ * (halfPhase b L (torusToBox b L τ) *
                halfPhase b L (torusToBox b L τ) * (u₂ τ * v₂ τ)) ∂torusMeasure3)) := by
      congr 1
      have hrhs_eq :
          (∫ τ, Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
              torusContrastFun 1 f b L τ * (halfPhase b L (torusToBox b L τ) *
                halfPhase b L (torusToBox b L τ) * (u₁ τ * v₁ τ)) ∂torusMeasure3) +
           (∫ τ, Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
              torusContrastFun 1 f b L τ * (halfPhase b L (torusToBox b L τ) *
                halfPhase b L (torusToBox b L τ) * (u₁ τ * v₂ τ)) ∂torusMeasure3) +
           (∫ τ, Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
              torusContrastFun 1 f b L τ * (halfPhase b L (torusToBox b L τ) *
                halfPhase b L (torusToBox b L τ) * (u₂ τ * v₁ τ)) ∂torusMeasure3) +
           (∫ τ, Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
              torusContrastFun 1 f b L τ * (halfPhase b L (torusToBox b L τ) *
                halfPhase b L (torusToBox b L τ) * (u₂ τ * v₂ τ)) ∂torusMeasure3) =
          ∫ τ, ((Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
              torusContrastFun 1 f b L τ * (halfPhase b L (torusToBox b L τ) *
                halfPhase b L (torusToBox b L τ) * (u₁ τ * v₁ τ)) +
            Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
              torusContrastFun 1 f b L τ * (halfPhase b L (torusToBox b L τ) *
                halfPhase b L (torusToBox b L τ) * (u₁ τ * v₂ τ))) +
            Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
              torusContrastFun 1 f b L τ * (halfPhase b L (torusToBox b L τ) *
                halfPhase b L (torusToBox b L τ) * (u₂ τ * v₁ τ))) +
            Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
              torusContrastFun 1 f b L τ * (halfPhase b L (torusToBox b L τ) *
                halfPhase b L (torusToBox b L τ) * (u₂ τ * v₂ τ)) ∂torusMeasure3 := by
        have ha12 := integral_add h1 h2
        have ha123 := integral_add (h1.add h2) h3
        have ha1234 := integral_add ((h1.add h2).add h3) h4
        simp only [Pi.add_apply] at ha12 ha123 ha1234
        rw [← ha12, ← ha123, ← ha1234]
      rw [hrhs_eq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_add u₁ u₂, Lp.coeFn_add v₁ v₂] with τ hu hv
      rw [hu, hv, Pi.add_apply, Pi.add_apply]; ring
    linear_combination hmul_sum
  let A : ℕ → ℂ := fun t =>
    I₁ (r1p t) + I₁ (r2p t) +
      ∑ p ∈ Finset.Ico 1 t, I₂ (r1p p) (r2p (t - p))
  let F : ℝ → ℂ := fun t => cgoProductPairing hX hR k η₁ η₂ f ξ t hRL
  let A₀ : ℂ := 𝓕 (contrastExt X f) ((2 * Real.pi)⁻¹ • ξ)
  let Ctot : ℝ := L ^ 3 * ‖f‖ * richardsonProdConst m L k M * B ^ (m - 1)
  have hCtot_nn : 0 ≤ Ctot := by
    have := richardsonProdConst_nonneg m hL k hM
    positivity
  have hF_bound : ∀ t : ℝ, s₀ ≤ t →
      ‖F t - (A₀ + ∑ p ∈ Finset.Ico 1 m, A p * ((t : ℂ)⁻¹) ^ p)‖ ≤ Ctot / t ^ m := by
    intro t ht
    have htB : 2 * B ≤ t := (le_max_left _ _).trans ht
    have ht_pos : 0 < t := by linarith
    have ht_ge1 : 1 ≤ t := by linarith
    have hσ1 : |(1 : ℝ)| = 1 := by norm_num
    have hσ2 : |(-1 : ℝ)| = 1 := by norm_num
    set r₁ := cgoRemainderG (cgoVec2 ξ k t) b k hX η₁ (admissible_cgoVec2 ξ k ht_pos) hL
    set r₂ := cgoRemainderG (cgoVec1Neg ξ k t) b k hX η₂ (admissible_cgoVec1Neg ξ k ht_pos) hL
    have hr₁_eq : r₁ = cgoRemainderG (faddeevSignVec 1 ξ k t) b k hX η₁
        (admissible_faddeevSignVec hσ1 ξ k ht_pos) hL :=
      cgoRemainderG_congr_vec (faddeevSignVec_one ξ k t).symm b k hX η₁ _ _ hL
    have hr₂_eq : r₂ = cgoRemainderG (faddeevSignVec (-1) ξ k t) b k hX η₂
        (admissible_faddeevSignVec hσ2 ξ k ht_pos) hL :=
      cgoRemainderG_congr_vec (faddeevSignVec_neg_one ξ k t).symm b k hX η₂ _ _ hL
    set p1 := ∑ p ∈ Finset.Ico 1 m, ((t : ℂ)⁻¹) ^ p • r1p p
    set p2 := ∑ q ∈ Finset.Ico 1 m, ((t : ℂ)⁻¹) ^ q • r2p q
    set E₁ := r₁ - p1
    set E₂ := r₂ - p2
    have hE₁ : ‖E₁‖ ≤ cgoRemExpConst m L k M * B ^ (m - 1) / t ^ m := by
      dsimp [E₁, p1, r1p]; rw [hr₁_eq]
      exact cgoRemainderG_expansion_3D hm hσ1 ξ k hX hR hXsub hRL hη₁ ht
    have hE₂ : ‖E₂‖ ≤ cgoRemExpConst m L k M * B ^ (m - 1) / t ^ m := by
      dsimp [E₂, p2, r2p]; rw [hr₂_eq]
      exact cgoRemainderG_expansion_3D hm hσ2 ξ k hX hR hXsub hRL hη₂ ht
    -- Decompose `F t = A₀ + I₁ r₁ + I₁ r₂ + I₂ r₁ r₂`
    have hXbox : X ⊆ boxSet b L := hXsub.trans (closedBall_subset_boxSet hRL b)
    have hFt_eq : F t = A₀ + I₁ r₁ + I₁ r₂ + I₂ r₁ r₂ := by
      dsimp [F, cgoProductPairing, A₀, I₁, I₂]
      rw [dite_eq_left ht_pos]
      have h0 : ((L ^ 3 : ℝ) : ℂ) * ∫ τ,
          Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
            torusContrastFun 1 f b L τ ∂torusMeasure3 =
          𝓕 (contrastExt X f) ((2 * Real.pi)⁻¹ • ξ) := by
        rw [Real.fourier_eq]
        have hch : ∀ τ : UnitAddTorus (Fin 3),
            Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) =
              (Real.fourierChar (-⟪torusToBox b L τ, (2 * Real.pi)⁻¹ • ξ⟫) : ℂ) := by
          intro τ; rw [fourierChar_eq_cexp, real_inner_smul_right, real_inner_comm]
          congr 1; push_cast; field_simp [Real.pi_pos.ne']
        simp_rw [hch]
        have hcongr : ∫ τ,
            (Real.fourierChar (-⟪torusToBox b L τ, (2 * Real.pi)⁻¹ • ξ⟫) : ℂ) *
              torusContrastFun 1 f b L τ ∂torusMeasure3 =
            ∫ τ, (fun x => Real.fourierChar (-⟪x, (2 * Real.pi)⁻¹ • ξ⟫) • contrastExt X f x)
              (torusToBox b L τ) ∂torusMeasure3 := by
          refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
          simp only [torusContrastFun, contrastExt, Circle.smul_def, smul_eq_mul, one_pow,
            Complex.ofReal_one, one_mul]
        have hmeas_ext : AEStronglyMeasurable
            (fun x : R3 => Real.fourierChar (-⟪x, (2 * Real.pi)⁻¹ • ξ⟫) • contrastExt X f x)
            ((volume : Measure R3).restrict (boxSet b L)) := by
          have h1 : AEStronglyMeasurable (contrastExt X f) (volume : Measure R3) :=
            (aestronglyMeasurable_indicator_iff hX).mpr (Lp.aestronglyMeasurable f)
          have hc : Continuous fun x : R3 =>
              (Real.fourierChar (-⟪x, (2 * Real.pi)⁻¹ • ξ⟫) : ℂ) :=
            continuous_subtype_val.comp
              (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg)
          have hmul : AEStronglyMeasurable
              (fun x : R3 => (Real.fourierChar (-⟪x, (2 * Real.pi)⁻¹ • ξ⟫) : ℂ) *
                contrastExt X f x)
              ((volume : Measure R3).restrict (boxSet b L)) :=
            (hc.aestronglyMeasurable.mul h1).restrict
          simpa only [Circle.smul_def, smul_eq_mul] using hmul
        rw [hcongr, integral_torusToBox b hL hmeas_ext, Complex.real_smul, ← mul_assoc,
          show ((L ^ 3 : ℝ) : ℂ) * (((L ^ 3)⁻¹ : ℝ) : ℂ) = 1 by
            push_cast; field_simp [hL.ne'], one_mul]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          have h0 : x ∉ X := fun h => hx (hXbox h)
          simp [contrastExt, Set.indicator_of_notMem h0]
      have h0_int : Integrable (fun τ =>
          Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
            torusContrastFun 1 f b L τ) torusMeasure3 := by
        refine (integrable_const ‖f‖).mono' ?_ ?_
        · exact ((Complex.continuous_exp.measurable.comp (measurable_const.mul
            (Complex.continuous_ofReal.measurable.comp
              ((continuous_const.inner continuous_id).measurable.comp
                (measurable_torusToBox b L))))).aestronglyMeasurable.mul
            (aestronglyMeasurable_torusContrastFun 1 hX f b hL))
        · filter_upwards [ae_norm_torusContrastFun_le 1 hX f b hL] with τ hτ
          have he : ‖Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ))‖ = 1 := by
            rw [show -Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ) =
              ((-⟪ξ, torusToBox b L τ⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I]
          rw [norm_mul, he, one_mul]; simpa using hτ
      have h1_int := (norm_integral_e_q_hp_le hX f b hL ξ r₁).1
      have h2_int := (norm_integral_e_q_hp_le hX f b hL ξ r₂).1
      have h12_int := (norm_integral_e_q_hp2_mul_le hX f b hL ξ r₁ r₂).1
      rw [← h0]
      change ((L ^ 3 : ℝ) : ℂ) * _ =
        ((L ^ 3 : ℝ) : ℂ) * _ + ((L ^ 3 : ℝ) : ℂ) * _ +
          ((L ^ 3 : ℝ) : ℂ) * _ + ((L ^ 3 : ℝ) : ℂ) * _
      rw [← mul_add, ← mul_add, ← mul_add]
      congr 1
      have ha01 := integral_add h0_int h1_int
      have ha012 := integral_add (h0_int.add h1_int) h2_int
      have ha0123 := integral_add ((h0_int.add h1_int).add h2_int) h12_int
      simp only [Pi.add_apply] at ha01 ha012 ha0123
      rw [← ha01, ← ha012, ← ha0123]
      refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
      have hc := cgoPlaneWave_cgoVec1Neg_mul_cgoVec2 ξ k t (torusToBox b L τ)
      simp only [cgoWave]
      linear_combination (torusContrastFun 1 f b L τ *
        (1 + halfPhase b L (torusToBox b L τ) * r₂ τ) *
        (1 + halfPhase b L (torusToBox b L τ) * r₁ τ)) * hc
    have hsplit_r1 : I₁ r₁ = (∑ p ∈ Finset.Ico 1 m, I₁ (r1p p) * ((t : ℂ)⁻¹) ^ p) + I₁ E₁ := by
      have hr : r₁ = p1 + E₁ := by dsimp [E₁]; abel
      rw [hr, hI₁_add, hI₁_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ => by rw [hI₁_smul, mul_comm]
    have hsplit_r2 : I₁ r₂ = (∑ p ∈ Finset.Ico 1 m, I₁ (r2p p) * ((t : ℂ)⁻¹) ^ p) + I₁ E₂ := by
      have hr : r₂ = p2 + E₂ := by dsimp [E₂]; abel
      rw [hr, hI₁_add, hI₁_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ => by rw [hI₁_smul, mul_comm]
    have hI₂_pp : I₂ p1 p2 =
        (∑ p ∈ Finset.Ico 1 m, ∑ q ∈ Finset.Ico 1 m,
          I₂ (r1p p) (r2p q) * ((t : ℂ)⁻¹) ^ (p + q)) := by
      dsimp [p1, p2, I₂]
      have hint_pq : ∀ p ∈ Finset.Ico 1 m, ∀ q ∈ Finset.Ico 1 m,
          Integrable (fun τ =>
            Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
              torusContrastFun 1 f b L τ * (halfPhase b L (torusToBox b L τ) *
                halfPhase b L (torusToBox b L τ) *
                ((((t : ℂ)⁻¹) ^ p • r1p p) τ * (((t : ℂ)⁻¹) ^ q • r2p q) τ))) torusMeasure3 :=
        fun p _ q _ => (norm_integral_e_q_hp2_mul_le hX f b hL ξ _ _).1
      have hcongr_sum : (fun τ =>
          Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
            torusContrastFun 1 f b L τ * (halfPhase b L (torusToBox b L τ) *
              halfPhase b L (torusToBox b L τ) *
              ((∑ p ∈ Finset.Ico 1 m, ((t : ℂ)⁻¹) ^ p • r1p p) τ *
                (∑ q ∈ Finset.Ico 1 m, ((t : ℂ)⁻¹) ^ q • r2p q) τ))) =ᵐ[torusMeasure3]
          fun τ => ∑ p ∈ Finset.Ico 1 m, ∑ q ∈ Finset.Ico 1 m,
            ((t : ℂ)⁻¹) ^ (p + q) *
              (Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ)) *
                torusContrastFun 1 f b L τ * (halfPhase b L (torusToBox b L τ) *
                  halfPhase b L (torusToBox b L τ) * (r1p p τ * r2p q τ))) := by
        have hlp_sum : ∀ (S : Finset ℕ) (u : ℕ → L2Torus3),
            ∀ᵐ τ ∂torusMeasure3, (∑ p ∈ S, u p : L2Torus3) τ = ∑ p ∈ S, (u p) τ := by
          intro S u
          classical
          induction S using Finset.induction_on with
          | empty =>
            filter_upwards [Lp.coeFn_zero ℂ 2 torusMeasure3] with τ hτ
            rw [Finset.sum_empty, Finset.sum_empty, hτ, Pi.zero_apply]
          | insert a S ha ih =>
            filter_upwards [Lp.coeFn_add (u a) (∑ p ∈ S, u p), ih] with τ hadd hih
            rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, Pi.add_apply, hih]
        have h1 : ∀ᵐ τ ∂torusMeasure3,
            (∑ p ∈ Finset.Ico 1 m, ((t : ℂ)⁻¹) ^ p • r1p p) τ =
              ∑ p ∈ Finset.Ico 1 m, (((t : ℂ)⁻¹) ^ p * r1p p τ) := by
          filter_upwards [hlp_sum (Finset.Ico 1 m) (fun p => ((t : ℂ)⁻¹) ^ p • r1p p),
            (ae_all_iff.mpr fun p => Lp.coeFn_smul (((t : ℂ)⁻¹) ^ p) (r1p p))] with τ hτ hs
          rw [hτ]
          exact Finset.sum_congr rfl fun p _ => by rw [hs p, Pi.smul_apply, smul_eq_mul]
        have h2 : ∀ᵐ τ ∂torusMeasure3,
            (∑ q ∈ Finset.Ico 1 m, ((t : ℂ)⁻¹) ^ q • r2p q) τ =
              ∑ q ∈ Finset.Ico 1 m, (((t : ℂ)⁻¹) ^ q * r2p q τ) := by
          filter_upwards [hlp_sum (Finset.Ico 1 m) (fun q => ((t : ℂ)⁻¹) ^ q • r2p q),
            (ae_all_iff.mpr fun q => Lp.coeFn_smul (((t : ℂ)⁻¹) ^ q) (r2p q))] with τ hτ hs
          rw [hτ]
          exact Finset.sum_congr rfl fun q _ => by rw [hs q, Pi.smul_apply, smul_eq_mul]
        filter_upwards [h1, h2] with τ hτ1 hτ2
        rw [hτ1, hτ2, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [pow_add]; ring
      rw [integral_congr_ae hcongr_sum, integral_finsetSum, Finset.mul_sum]
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [integral_finsetSum, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun q _ => ?_
          rw [integral_const_mul]; ring
        · intro q _; exact (norm_integral_e_q_hp2_mul_le hX f b hL ξ (r1p p) (r2p q)).1.const_mul _
      · intro p _
        exact integrable_finsetSum _ fun q _ =>
          (norm_integral_e_q_hp2_mul_le hX f b hL ξ (r1p p) (r2p q)).1.const_mul _
    have hsplit_pp :
        (∑ p ∈ Finset.Ico 1 m, ∑ q ∈ Finset.Ico 1 m,
          I₂ (r1p p) (r2p q) * ((t : ℂ)⁻¹) ^ (p + q)) =
        (∑ j ∈ Finset.Ico 1 m,
          (∑ p ∈ Finset.Ico 1 j, I₂ (r1p p) (r2p (j - p))) * ((t : ℂ)⁻¹) ^ j) +
        (∑ p ∈ Finset.Ico 1 m, ∑ q ∈ Finset.Ico 1 m,
          if m ≤ p + q then I₂ (r1p p) (r2p q) * ((t : ℂ)⁻¹) ^ (p + q) else 0) := by
      have hlow : ∑ j ∈ Finset.Ico 1 m,
          (∑ p ∈ Finset.Ico 1 j, I₂ (r1p p) (r2p (j - p))) * ((t : ℂ)⁻¹) ^ j =
          ∑ p ∈ Finset.Ico 1 m, ∑ q ∈ Finset.Ico 1 m,
            if p + q < m then I₂ (r1p p) (r2p q) * ((t : ℂ)⁻¹) ^ (p + q) else 0 := by
        let S₁ : Finset (ℕ × ℕ) :=
          (Finset.Ico 1 m).biUnion fun j => (Finset.Ico 1 j).image fun p => (p, j - p)
        let S₂ : Finset (ℕ × ℕ) :=
          ((Finset.Ico 1 m) ×ˢ (Finset.Ico 1 m)).filter fun x => x.1 + x.2 < m
        have hS_eq : S₁ = S₂ := by
          ext ⟨p, q⟩
          simp only [S₁, S₂, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image,
            Finset.mem_filter, Finset.mem_product, Prod.mk.injEq]
          constructor
          · rintro ⟨j, ⟨hj1, hjm⟩, p', ⟨hp1, hpj⟩, hp_eq, hq_eq⟩
            exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
          · rintro ⟨⟨⟨hp1, hpm⟩, ⟨hq1, hqm⟩⟩, hlt⟩
            exact ⟨p + q, ⟨by omega, by omega⟩, p, ⟨hp1, by omega⟩, rfl, by omega⟩
        have h1 : ∑ j ∈ Finset.Ico 1 m,
            (∑ p ∈ Finset.Ico 1 j, I₂ (r1p p) (r2p (j - p))) * ((t : ℂ)⁻¹) ^ j =
            ∑ x ∈ S₁, I₂ (r1p x.1) (r2p x.2) * ((t : ℂ)⁻¹) ^ (x.1 + x.2) := by
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
            refine Finset.sum_congr rfl fun p hp => ?_
            have hpj : p < j := (Finset.mem_Ico.mp hp).2
            rw [Nat.add_sub_cancel' hpj.le]
          · intro j₁ _ j₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro x hx₁ hx₂
            obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hx₁
            obtain ⟨p₂, hp₂, heq⟩ := Finset.mem_image.mp hx₂
            have h1 := (Prod.mk.inj heq).1
            have h2 := (Prod.mk.inj heq).2
            have hp₁j : p₁ < j₁ := (Finset.mem_Ico.mp hp₁).2
            have hp₂j : p₂ < j₂ := (Finset.mem_Ico.mp hp₂).2
            exact hne (by omega)
        have h2 : ∑ p ∈ Finset.Ico 1 m, ∑ q ∈ Finset.Ico 1 m,
            (if p + q < m then I₂ (r1p p) (r2p q) * ((t : ℂ)⁻¹) ^ (p + q) else 0) =
            ∑ x ∈ S₂, I₂ (r1p x.1) (r2p x.2) * ((t : ℂ)⁻¹) ^ (x.1 + x.2) := by
          rw [Finset.sum_filter, ← Finset.sum_product']
        rw [h1, h2, hS_eq]
      rw [hlow, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hlt : p + q < m
      · simp only [hlt, ↓reduceIte, show ¬ m ≤ p + q by omega, add_zero]
      · simp only [hlt, ↓reduceIte, show m ≤ p + q by omega, zero_add]
    have hdiff_eq : F t - (A₀ + ∑ j ∈ Finset.Ico 1 m, A j * ((t : ℂ)⁻¹) ^ j) =
        I₁ E₁ + I₁ E₂ +
          (∑ p ∈ Finset.Ico 1 m, ∑ q ∈ Finset.Ico 1 m,
            if m ≤ p + q then I₂ (r1p p) (r2p q) * ((t : ℂ)⁻¹) ^ (p + q) else 0) +
          I₂ p1 E₂ + I₂ E₁ p2 + I₂ E₁ E₂ := by
      rw [hFt_eq, hsplit_r1, hsplit_r2,
        show r₁ = p1 + E₁ by dsimp [E₁]; abel,
        show r₂ = p2 + E₂ by dsimp [E₂]; abel,
        hI₂_split, hI₂_pp, hsplit_pp]
      have hAsum : ∑ j ∈ Finset.Ico 1 m, A j * ((t : ℂ)⁻¹) ^ j =
          (∑ j ∈ Finset.Ico 1 m, I₁ (r1p j) * ((t : ℂ)⁻¹) ^ j) +
          (∑ j ∈ Finset.Ico 1 m, I₁ (r2p j) * ((t : ℂ)⁻¹) ^ j) +
          (∑ j ∈ Finset.Ico 1 m,
            (∑ p ∈ Finset.Ico 1 j, I₂ (r1p p) (r2p (j - p))) * ((t : ℂ)⁻¹) ^ j) := by
        simp only [A, add_mul, Finset.sum_add_distrib]
      rw [hAsum]
      ring
    have hr1p_le : ∀ p ∈ Finset.Ico 1 m, ‖r1p p‖ ≤ cgoExpConst m L k M p * B ^ (p - 1) :=
      fun p hp => norm_cgoExpL2_le hσ1 ξ k hX hR hXsub hRL hη₁
        (Finset.mem_Ico.mp hp).1 (Finset.mem_Ico.mp hp).2.le
    have hr2p_le : ∀ q ∈ Finset.Ico 1 m, ‖r2p q‖ ≤ cgoExpConst m L k M q * B ^ (q - 1) :=
      fun q hq => norm_cgoExpL2_le hσ2 ξ k hX hR hXsub hRL hη₂
        (Finset.mem_Ico.mp hq).1 (Finset.mem_Ico.mp hq).2.le
    have hBt_le1 : B / t ≤ 1 := (div_le_one ht_pos).mpr (by linarith)
    have hpow_absorb : ∀ d : ℕ, m ≤ d → B ^ (d - 2) / t ^ d ≤ B ^ (m - 1) / t ^ m := by
      intro d hd
      by_cases hm1 : m = 1
      · subst hm1
        have hsub : B ^ (d - 2) ≤ B ^ (d - 1) := pow_le_pow_right₀ hB1 (by omega)
        calc B ^ (d - 2) / t ^ d
            ≤ B ^ (d - 1) / t ^ d := div_le_div_of_nonneg_right hsub (by positivity)
          _ = (B / t) ^ (d - 1) * (1 / t) := by
              rw [div_pow, mul_one_div, div_div, ← pow_succ, Nat.sub_add_cancel hd]
          _ ≤ 1 * (1 / t) := mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) hBt_le1)
              (by positivity)
          _ = B ^ (1 - 1) / t ^ 1 := by simp
      · have h1 : B ^ (d - 2) / t ^ d = (B / t) ^ (d - m) * (B ^ (m - 2) / t ^ m) := by
          rw [div_pow, div_mul_div_comm, ← pow_add, ← pow_add,
            Nat.sub_add_cancel hd, show d - m + (m - 2) = d - 2 by omega]
        rw [h1]
        have h2 : (B / t) ^ (d - m) ≤ 1 := pow_le_one₀ (by positivity) hBt_le1
        have h3 : B ^ (m - 2) ≤ B ^ (m - 1) := pow_le_pow_right₀ hB1 (by omega)
        calc (B / t) ^ (d - m) * (B ^ (m - 2) / t ^ m)
            ≤ 1 * (B ^ (m - 1) / t ^ m) :=
              mul_le_mul h2 (div_le_div_of_nonneg_right h3 (by positivity))
                (by positivity) (by norm_num)
          _ = _ := one_mul _
    have hT_I1E1 : ‖I₁ E₁‖ ≤ L ^ 3 * ‖f‖ * cgoRemExpConst m L k M * B ^ (m - 1) / t ^ m :=
      (hI₁_norm E₁).trans ((mul_le_mul_of_nonneg_left hE₁ (by positivity)).trans_eq (by ring))
    have hT_I1E2 : ‖I₁ E₂‖ ≤ L ^ 3 * ‖f‖ * cgoRemExpConst m L k M * B ^ (m - 1) / t ^ m :=
      (hI₁_norm E₂).trans ((mul_le_mul_of_nonneg_left hE₂ (by positivity)).trans_eq (by ring))
    have hT_hi :
        ‖∑ p ∈ Finset.Ico 1 m, ∑ q ∈ Finset.Ico 1 m,
          if m ≤ p + q then I₂ (r1p p) (r2p q) * ((t : ℂ)⁻¹) ^ (p + q) else 0‖ ≤
        L ^ 3 * ‖f‖ *
          (∑ p ∈ Finset.Ico 1 m, ∑ q ∈ Finset.Ico 1 m,
            if m ≤ p + q then cgoExpConst m L k M p * cgoExpConst m L k M q else 0) *
          B ^ (m - 1) / t ^ m := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
      split_ifs with hmpq
      · rw [norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos,
          inv_pow]
        have hp1 : 1 ≤ p := (Finset.mem_Ico.mp hp).1
        have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
        have hBadd : B ^ (p - 1) * B ^ (q - 1) = B ^ (p + q - 2) := by
          rw [← pow_add]; congr 1; omega
        have hc1 := cgoExpConst_nonneg m hL k hM p
        have hc2 := cgoExpConst_nonneg m hL k hM q
        calc ‖I₂ (r1p p) (r2p q)‖ * (t ^ (p + q))⁻¹
            ≤ (L ^ 3 * ‖f‖ * (‖r1p p‖ * ‖r2p q‖)) * (t ^ (p + q))⁻¹ :=
              mul_le_mul_of_nonneg_right (hI₂_norm _ _) (by positivity)
          _ ≤ (L ^ 3 * ‖f‖ *
                ((cgoExpConst m L k M p * B ^ (p - 1)) *
                  (cgoExpConst m L k M q * B ^ (q - 1)))) * (t ^ (p + q))⁻¹ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (mul_le_mul (hr1p_le p hp) (hr2p_le q hq) (norm_nonneg _) (by positivity))
                  (by positivity))
                (by positivity)
          _ = L ^ 3 * ‖f‖ * (cgoExpConst m L k M p * cgoExpConst m L k M q) *
                (B ^ (p + q - 2) / t ^ (p + q)) := by rw [← hBadd]; ring
          _ ≤ L ^ 3 * ‖f‖ * (cgoExpConst m L k M p * cgoExpConst m L k M q) *
                (B ^ (m - 1) / t ^ m) :=
              mul_le_mul_of_nonneg_left (hpow_absorb (p + q) hmpq) (by positivity)
          _ = _ := by ring
      · simp
    have hp1_le1 : ‖p1‖ ≤ ∑ p ∈ Finset.Ico 1 m, cgoExpConst m L k M p := by
      calc ‖p1‖ ≤ ∑ p ∈ Finset.Ico 1 m, ‖((t : ℂ)⁻¹) ^ p • r1p p‖ := norm_sum_le _ _
        _ ≤ ∑ p ∈ Finset.Ico 1 m, cgoExpConst m L k M p :=
            Finset.sum_le_sum fun p hp => by
              rw [norm_smul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos ht_pos]
              have hbt : (t⁻¹) ^ p * B ^ (p - 1) ≤ 1 := by
                have heq : (t⁻¹) ^ p * B ^ (p - 1) = (B / t) ^ (p - 1) * t⁻¹ := by
                  rw [div_pow, inv_pow, div_eq_mul_inv, mul_assoc, ← mul_inv,
                    ← pow_succ, Nat.sub_add_cancel (Finset.mem_Ico.mp hp).1, mul_comm]
                rw [heq]
                exact (mul_le_mul (pow_le_one₀ (by positivity) hBt_le1)
                  (inv_le_one_of_one_le₀ ht_ge1) (by positivity) (by norm_num)).trans_eq (mul_one 1)
              calc (t⁻¹) ^ p * ‖r1p p‖
                  ≤ (t⁻¹) ^ p * (cgoExpConst m L k M p * B ^ (p - 1)) :=
                    mul_le_mul_of_nonneg_left (hr1p_le p hp) (by positivity)
                _ = cgoExpConst m L k M p * ((t⁻¹) ^ p * B ^ (p - 1)) := by ring
                _ ≤ cgoExpConst m L k M p * 1 :=
                    mul_le_mul_of_nonneg_left hbt (cgoExpConst_nonneg m hL k hM p)
                _ = _ := mul_one _
    have hp2_le1 : ‖p2‖ ≤ ∑ q ∈ Finset.Ico 1 m, cgoExpConst m L k M q := by
      calc ‖p2‖ ≤ ∑ q ∈ Finset.Ico 1 m, ‖((t : ℂ)⁻¹) ^ q • r2p q‖ := norm_sum_le _ _
        _ ≤ ∑ q ∈ Finset.Ico 1 m, cgoExpConst m L k M q :=
            Finset.sum_le_sum fun q hq => by
              rw [norm_smul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos ht_pos]
              have hbt : (t⁻¹) ^ q * B ^ (q - 1) ≤ 1 := by
                have heq : (t⁻¹) ^ q * B ^ (q - 1) = (B / t) ^ (q - 1) * t⁻¹ := by
                  rw [div_pow, inv_pow, div_eq_mul_inv, mul_assoc, ← mul_inv,
                    ← pow_succ, Nat.sub_add_cancel (Finset.mem_Ico.mp hq).1, mul_comm]
                rw [heq]
                exact (mul_le_mul (pow_le_one₀ (by positivity) hBt_le1)
                  (inv_le_one_of_one_le₀ ht_ge1) (by positivity) (by norm_num)).trans_eq (mul_one 1)
              calc (t⁻¹) ^ q * ‖r2p q‖
                  ≤ (t⁻¹) ^ q * (cgoExpConst m L k M q * B ^ (q - 1)) :=
                    mul_le_mul_of_nonneg_left (hr2p_le q hq) (by positivity)
                _ = cgoExpConst m L k M q * ((t⁻¹) ^ q * B ^ (q - 1)) := by ring
                _ ≤ cgoExpConst m L k M q * 1 :=
                    mul_le_mul_of_nonneg_left hbt (cgoExpConst_nonneg m hL k hM q)
                _ = _ := mul_one _
    have hE1_le1 : B ^ (m - 1) / t ^ m ≤ 1 := by
      have heq : B ^ (m - 1) / t ^ m = (B / t) ^ (m - 1) * t⁻¹ := by
        rw [div_pow, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_inv,
          ← pow_succ, Nat.sub_add_cancel hm]
      rw [heq]
      exact (mul_le_mul (pow_le_one₀ (by positivity) hBt_le1)
        (inv_le_one_of_one_le₀ ht_ge1) (by positivity) (by norm_num)).trans_eq (mul_one 1)
    have hT_p1E2 : ‖I₂ p1 E₂‖ ≤
        L ^ 3 * ‖f‖ * ((∑ p ∈ Finset.Ico 1 m, cgoExpConst m L k M p) *
          cgoRemExpConst m L k M) * B ^ (m - 1) / t ^ m :=
      (hI₂_norm p1 E₂).trans
        ((mul_le_mul_of_nonneg_left
          (mul_le_mul hp1_le1 hE₂ (norm_nonneg _)
            (Finset.sum_nonneg fun p _ => cgoExpConst_nonneg m hL k hM p))
          (by positivity)).trans_eq (by ring))
    have hT_E1p2 : ‖I₂ E₁ p2‖ ≤
        L ^ 3 * ‖f‖ * ((∑ p ∈ Finset.Ico 1 m, cgoExpConst m L k M p) *
          cgoRemExpConst m L k M) * B ^ (m - 1) / t ^ m :=
      (hI₂_norm E₁ p2).trans
        ((mul_le_mul_of_nonneg_left
          (mul_le_mul hE₁ hp2_le1 (norm_nonneg _) (by
            have := cgoRemExpConst_nonneg m hL k hM; positivity))
          (by positivity)).trans_eq (by ring))
    have hT_E1E2 : ‖I₂ E₁ E₂‖ ≤
        L ^ 3 * ‖f‖ * cgoRemExpConst m L k M ^ 2 * B ^ (m - 1) / t ^ m := by
      have hrc := cgoRemExpConst_nonneg m hL k hM
      calc ‖I₂ E₁ E₂‖ ≤ L ^ 3 * ‖f‖ * (‖E₁‖ * ‖E₂‖) := hI₂_norm E₁ E₂
        _ ≤ L ^ 3 * ‖f‖ * ((cgoRemExpConst m L k M * B ^ (m - 1) / t ^ m) *
              (cgoRemExpConst m L k M * B ^ (m - 1) / t ^ m)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hE₁ hE₂ (norm_nonneg _) (by positivity))
              (by positivity)
        _ = L ^ 3 * ‖f‖ * cgoRemExpConst m L k M ^ 2 * (B ^ (m - 1) / t ^ m) *
              (B ^ (m - 1) / t ^ m) := by ring
        _ ≤ L ^ 3 * ‖f‖ * cgoRemExpConst m L k M ^ 2 * (B ^ (m - 1) / t ^ m) * 1 :=
            mul_le_mul_of_nonneg_left hE1_le1 (by positivity)
        _ = _ := by ring
    rw [hdiff_eq]
    have hsum6 : ‖I₁ E₁ + I₁ E₂ +
        (∑ p ∈ Finset.Ico 1 m, ∑ q ∈ Finset.Ico 1 m,
          if m ≤ p + q then I₂ (r1p p) (r2p q) * ((t : ℂ)⁻¹) ^ (p + q) else 0) +
        I₂ p1 E₂ + I₂ E₁ p2 + I₂ E₁ E₂‖ ≤
        ‖I₁ E₁‖ + ‖I₁ E₂‖ +
        ‖∑ p ∈ Finset.Ico 1 m, ∑ q ∈ Finset.Ico 1 m,
          if m ≤ p + q then I₂ (r1p p) (r2p q) * ((t : ℂ)⁻¹) ^ (p + q) else 0‖ +
        ‖I₂ p1 E₂‖ + ‖I₂ E₁ p2‖ + ‖I₂ E₁ E₂‖ := by
      set s3 := ∑ p ∈ Finset.Ico 1 m, ∑ q ∈ Finset.Ico 1 m,
        if m ≤ p + q then I₂ (r1p p) (r2p q) * ((t : ℂ)⁻¹) ^ (p + q) else 0
      linarith [norm_add_le (I₁ E₁ + I₁ E₂ + s3 + I₂ p1 E₂ + I₂ E₁ p2) (I₂ E₁ E₂),
        norm_add_le (I₁ E₁ + I₁ E₂ + s3 + I₂ p1 E₂) (I₂ E₁ p2),
        norm_add_le (I₁ E₁ + I₁ E₂ + s3) (I₂ p1 E₂),
        norm_add_le (I₁ E₁ + I₁ E₂) s3,
        norm_add_le (I₁ E₁) (I₁ E₂)]
    refine hsum6.trans ?_
    have hadd := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hT_I1E1 hT_I1E2)
      hT_hi) hT_p1E2) hT_E1p2) hT_E1E2
    refine hadd.trans_eq ?_
    dsimp [Ctot, richardsonProdConst]
    ring
  exact norm_richardson_cancel_le hm F A₀ A hs₀_pos hs hCtot_nn hF_bound |>.trans_eq (by
    dsimp [Ctot]; ring)

/-- **AH18 Capstone — Multi-scale CGO Richardson Extrapolation and `O(s^{-m})` Recovery (3D):**
1. Exact dyadic Richardson cancellation for `p ∈ [1, m)` with `∑ |w_r| ≤ 2^m - 1`.
2. Weighted order-`m` Faddeev inverse-symbol expansion on `ℤ³`.
3. Order-`m` arbitrary-contrast smooth CGO remainder expansion in `L²(𝕋³)`.
4. `O((1 + |k| + ‖ξ‖)^{m-1} / s^m)` Fourier recovery via `richardsonCgoPairing`. -/
theorem multiscale_cgo_richardson_3D_capstone {m : ℕ} (hm : 1 ≤ m) {X : Set R3}
    (hX : MeasurableSet X) {R L M : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L) (k : ℝ) {η₁ η₂ : LInfR3 X}
    (hη₁ : η₁ ∈ smoothClass X (2 * m + 4) M) (hη₂ : η₂ ∈ smoothClass X (2 * m + 4) M)
    (f : LInfR3 X) (ξ : R3) {s : ℝ}
    (hs : max (2 * (1 + |k| + ‖ξ‖)) (L * k ^ 2 * M / Real.pi + 1) ≤ s) :
    (∑ r : Fin m, richardsonWeight m r = 1 ∧
      (∀ p : ℕ, 1 ≤ p → p < m → ∑ r : Fin m, richardsonWeight m r * dyadicNode r ^ p = 0) ∧
      ∑ r : Fin m, |richardsonWeight m r| ≤ (2 : ℝ) ^ m - 1) ∧
    (∀ {σ : ℝ}, |σ| = 1 → ∀ n : Fin 3 → ℤ,
      ‖(faddeevEigG (faddeevSignVec σ ξ k s) (cgoFrame ξ) L n)⁻¹ -
          ∑ p ∈ Finset.Ico 1 m, faddeevInvCoeff σ ξ k L n p * ((s : ℂ)⁻¹) ^ p‖ ≤
        faddeevRemConst m L * (1 + |k| + ‖ξ‖) ^ (m - 1) * latWeight3 n ^ (2 * (m - 1)) / s ^ m) ∧
    (‖cgoRemainderG (faddeevSignVec 1 ξ k s) (cgoFrame ξ) k hX η₁
        (admissible_faddeevSignVec (by norm_num) ξ k (lt_of_lt_of_le (by
            have : 0 ≤ |k| := abs_nonneg k
            have : 0 ≤ ‖ξ‖ := norm_nonneg ξ
            linarith) ((le_max_left _ _).trans hs)))
        (by linarith : 0 < L) -
      ∑ p ∈ Finset.Ico 1 m, ((s : ℂ)⁻¹) ^ p • cgoExpL2 1 ξ k hX η₁ (by linarith : 0 < L) p‖ ≤
        cgoRemExpConst m L k M * (1 + |k| + ‖ξ‖) ^ (m - 1) / s ^ m) ∧
    (‖richardsonCgoPairing m hX hR k η₁ η₂ f ξ s hRL -
        𝓕 (contrastExt X f) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
      ((2 : ℝ) ^ m - 1) * L ^ 3 * ‖f‖ * richardsonProdConst m L k M *
        (1 + |k| + ‖ξ‖) ^ (m - 1) / s ^ m) :=
  ⟨⟨sum_richardsonWeight_eq_one hm,
    fun _ hp1 hpm => sum_richardsonWeight_mul_dyadicNode_pow hp1 hpm,
    sum_abs_richardsonWeight_le m⟩,
   fun hσ n => norm_inv_faddeevEigG_sub_expansion_le hm hσ ξ k (by linarith)
     ((le_max_left _ _).trans hs) n,
   cgoRemainderG_expansion_3D hm (by norm_num) ξ k hX hR hXsub hRL hη₁ hs,
   norm_richardsonCgoPairing_sub_fourier_le hm hX hR hXsub hRL k hη₁ hη₂ f ξ hs⟩

end RichardsonFourierRecoveryAndCapstone

end MathlibExt.Analysis.Scattering.MultiScaleCGORichardson3D
