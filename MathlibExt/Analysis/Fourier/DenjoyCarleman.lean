/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Fourier.Inversion
public import MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Denjoy–Carleman quasianalyticity and cube-to-ball quantitative unique continuation

This module establishes:
1. **1D Denjoy–Carleman quasianalyticity** (`denjoyCarleman_zero_of_iteratedDeriv_zero`) for the
   explicit quasianalytic weight sequence
   `qaWeight α A B k = A * B ^ k * ((k + 1) * (log (e + k)) ^ α) ^ k` (`α ∈ (0, 1)`), proved via
   the quadratic boundary-flattening pullback `h(t) = f(t (1 - t))`, `k`-fold integration by parts
   on the Laplace transform `H(z) = ∫_0^1 h(t) e^{-z t} dt`, Jensen's formula on the Cayley-mapped
   right half-plane, the identity theorem, and Fourier inversion.
2. **Higher-dimensional compactness + Denjoy–Carleman** (`quasianalytic_cube_ball_lower_bound`):
   for every `d ≥ 1`, `α ∈ (0, 1)`, `w ∈ (0, 1/2]`, `A > 0`, `B ≥ 1`, there exists `δ > 0` such
   that every smooth function `u : ℝᵈ → ℂ` on `[0, 1]^d` satisfying
   `‖iteratedPartial σ u x‖ ≤ qaWeight α A B k` and `∫_{[0,1]^d} ‖u‖² ≥ 1` has
   `∫_{closedBall x₀ w} ‖u‖² ≥ δ` for every ball `closedBall x₀ w ⊆ [0, 1]^d`.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Fourier.DenjoyCarleman

open MeasureTheory Metric Real Set Topology Filter FourierTransform
open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open scoped ENNReal

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

private lemma continuousOn_sum_finset {α β : Type*} [TopologicalSpace α]
    (s : Finset β) {f : β → α → ℂ} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_finset {α β : Type*} {l : Filter α}
    (s : Finset β) {f : β → α → ℂ} {c : β → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hfun, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Quasianalytic weight sequence `qaWeight` -/

/-- Explicit Denjoy–Carleman quasianalytic weight sequence for `α ∈ (0, 1)`:
`qaWeight α A B k = A * B ^ k * ((k + 1) * (log (e + k)) ^ α) ^ k`. -/
noncomputable def qaWeight (α A B : ℝ) (k : ℕ) : ℝ :=
  A * B ^ k * (((k : ℝ) + 1) * (Real.log (Real.exp 1 + (k : ℝ))) ^ α) ^ k

lemma one_le_log_exp_add (x : ℝ) (hx : 0 ≤ x) : 1 ≤ Real.log (Real.exp 1 + x) := by
  have h1 : Real.exp 1 ≤ Real.exp 1 + x := by linarith
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1

lemma one_le_log_exp_add_rpow {α : ℝ} (hα : 0 ≤ α) {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ (Real.log (Real.exp 1 + x)) ^ α :=
  Real.one_le_rpow (one_le_log_exp_add x hx) hα

lemma qaWeight_zero (α A B : ℝ) : qaWeight α A B 0 = A := by
  simp [qaWeight]

lemma qaWeight_pos {α A B : ℝ} (hα : 0 ≤ α) (hA : 0 < A) (hB : 0 < B) (k : ℕ) :
    0 < qaWeight α A B k := by
  unfold qaWeight
  have hlog : 0 < (Real.log (Real.exp 1 + (k : ℝ))) ^ α :=
    lt_of_lt_of_le zero_lt_one (one_le_log_exp_add_rpow hα (Nat.cast_nonneg k))
  positivity

/-! ### 2. Quadratic pullback `h(t) = f(t * (1 - t))` and derivative bounds -/

/-- Integer coefficients appearing in the `k`-th derivative of `t ↦ f (t * (1 - t))`. -/
private def quadCoeff : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, 0 => quadCoeff k 0
  | k + 1, m + 1 => quadCoeff k (m + 1) + 2 * (k - 2 * m) * quadCoeff k m

private lemma quadCoeff_zero_right (k : ℕ) : quadCoeff k 0 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih

private lemma quadCoeff_eq_zero_of_gt : ∀ {k m : ℕ}, k < 2 * m → quadCoeff k m = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | k + 1, 0, h => by omega
  | k + 1, m + 1, h => by
    simp only [quadCoeff]
    have h1 : quadCoeff k (m + 1) = 0 := quadCoeff_eq_zero_of_gt (by omega)
    by_cases hm : k < 2 * m
    · rw [h1, quadCoeff_eq_zero_of_gt hm]; simp
    · have hsub : k - 2 * m = 0 := by omega
      rw [h1, hsub]; simp

private lemma quadCoeff_le (k m : ℕ) :
    (quadCoeff k m : ℝ) ≤ (3 : ℝ) ^ k * (k : ℝ) ^ m := by
  induction k generalizing m with
  | zero =>
    cases m with
    | zero => simp [quadCoeff]
    | succ m => simp [quadCoeff]
  | succ k ih =>
    cases m with
    | zero =>
      rw [quadCoeff_zero_right]
      simp only [Nat.cast_one, pow_zero, mul_one]
      exact one_le_pow₀ (by norm_num)
    | succ m =>
      simp only [quadCoeff, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      have h1 := ih (m + 1)
      have h2 := ih m
      have hsub : ((k - 2 * m : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k (2 * m)
      have hkm : (k : ℝ) ^ (m + 1) ≤ ((k : ℝ) + 1) ^ (m + 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg k) (by linarith) (m + 1)
      calc (quadCoeff k (m + 1) : ℝ) + 2 * ((k - 2 * m : ℕ) : ℝ) * (quadCoeff k m : ℝ)
          ≤ (3 : ℝ) ^ k * (k : ℝ) ^ (m + 1) + 2 * (k : ℝ) * ((3 : ℝ) ^ k * (k : ℝ) ^ m) := by
            have h2' : 2 * ((k - 2 * m : ℕ) : ℝ) * (quadCoeff k m : ℝ) ≤
                2 * (k : ℝ) * ((3 : ℝ) ^ k * (k : ℝ) ^ m) := by gcongr
            linarith
        _ = (3 : ℝ) ^ (k + 1) * (k : ℝ) ^ (m + 1) := by
            rw [pow_succ, pow_succ]; ring
        _ ≤ (3 : ℝ) ^ (k + 1) * ((k : ℝ) + (1 : ℝ)) ^ (m + 1) := by gcongr
        _ = (3 : ℝ) ^ (k + 1) * ((k : ℝ) + ((1 : ℕ) : ℝ)) ^ (m + 1) := by simp

/-- The `k`-th jet entry of the quadratic pullback `t ↦ g 0 (t * (1 - t))` built from a 1D jet
`g : ℕ → ℝ → ℂ`. -/
private noncomputable def quadJet (g : ℕ → ℝ → ℂ) (k : ℕ) (t : ℝ) : ℂ :=
  ∑ m ∈ Finset.range (k + 1),
    (-1 : ℂ) ^ m * (quadCoeff k m : ℂ) * ((1 - 2 * t : ℝ) : ℂ) ^ (k - 2 * m) *
      g (k - m) (t * (1 - t))

private lemma quadJet_zero (g : ℕ → ℝ → ℂ) (t : ℝ) :
    quadJet g 0 t = g 0 (t * (1 - t)) := by
  simp [quadJet, quadCoeff]

private lemma quadJet_eq_zero_at_zero {g : ℕ → ℝ → ℂ} (h0 : ∀ j : ℕ, g j 0 = 0) (k : ℕ) :
    quadJet g k 0 = 0 := by
  simp [quadJet, h0]

private lemma quadJet_eq_zero_at_one {g : ℕ → ℝ → ℂ} (h0 : ∀ j : ℕ, g j 0 = 0) (k : ℕ) :
    quadJet g k 1 = 0 := by
  simp [quadJet, h0]

private lemma continuousOn_quadJet {g : ℕ → ℝ → ℂ}
    (hg : ∀ j : ℕ, ContinuousOn (g j) (Icc (0 : ℝ) 1)) (k : ℕ) :
    ContinuousOn (quadJet g k) (Icc (0 : ℝ) 1) := by
  refine continuousOn_sum_finset (Finset.range (k + 1)) fun m _ ↦ ?_
  have hpoly : Continuous (fun t : ℝ ↦ t * (1 - t)) :=
    continuous_id.mul (continuous_const.sub continuous_id)
  have hmaps : MapsTo (fun t : ℝ ↦ t * (1 - t)) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := fun t ht ↦
    ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  have h1 : Continuous (fun t : ℝ ↦ (-1 : ℂ) ^ m * (quadCoeff k m : ℂ) *
      ((1 - 2 * t : ℝ) : ℂ) ^ (k - 2 * m)) :=
    continuous_const.mul
      ((Complex.continuous_ofReal.comp
        (continuous_const.sub (continuous_const.mul continuous_id))).pow _)
  exact h1.continuousOn.mul ((hg (k - m)).comp hpoly.continuousOn hmaps)

/-- Derivative recurrence for `quadJet g` on `(0, 1)`. -/
private lemma hasDerivAt_quadJet {g : ℕ → ℝ → ℂ}
    (hg : ∀ j : ℕ, ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (g j) (g (j + 1) s) s) (k : ℕ)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (quadJet g k) (quadJet g (k + 1) t) t := by
  have hp_mem : t * (1 - t) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  have hp_deriv : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 - 2 * t) t := by
    have h1 := (hasDerivAt_id' t).fun_mul ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t))
    convert h1 using 1; ring
  have hq_deriv : HasDerivAt (fun x : ℝ ↦ ((1 - 2 * x : ℝ) : ℂ)) (-2 : ℂ) t := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) - 2 * x) (-2 : ℝ) t := by
      have := (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).const_mul (2 : ℝ))
      convert this using 1; ring
    simpa using h1.ofReal_comp
  have hterm_deriv : ∀ m ∈ Finset.range (k + 1),
      HasDerivAt
        (fun s : ℝ ↦ (-1 : ℂ) ^ m * (quadCoeff k m : ℂ) *
          ((1 - 2 * s : ℝ) : ℂ) ^ (k - 2 * m) * g (k - m) (s * (1 - s)))
        ((-1 : ℂ) ^ m * (quadCoeff k m : ℂ) * ((1 - 2 * t : ℝ) : ℂ) ^ (k + 1 - 2 * m) *
            g (k + 1 - m) (t * (1 - t)) +
          (-1 : ℂ) ^ (m + 1) * ((2 * (k - 2 * m) * quadCoeff k m : ℕ) : ℂ) *
            ((1 - 2 * t : ℝ) : ℂ) ^ (k - 2 * m - 1) * g (k - m) (t * (1 - t))) t := by
    intro m _
    by_cases h2m : k < 2 * m
    · have hq0 : quadCoeff k m = 0 := quadCoeff_eq_zero_of_gt h2m
      have hsub0 : k - 2 * m = 0 := by omega
      simp only [hq0, hsub0, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      exact hasDerivAt_const t (0 : ℂ)
    · push Not at h2m
      have hf_comp : HasDerivAt (fun s : ℝ ↦ g (k - m) (s * (1 - s)))
          ((1 - 2 * t) • g (k - m + 1) (t * (1 - t))) t :=
        (hg (k - m) (t * (1 - t)) hp_mem).scomp t hp_deriv
      have hpow_d : HasDerivAt (fun s : ℝ ↦ ((1 - 2 * s : ℝ) : ℂ) ^ (k - 2 * m))
          (((k - 2 * m : ℕ) : ℂ) * ((1 - 2 * t : ℝ) : ℂ) ^ (k - 2 * m - 1) * (-2 : ℂ)) t :=
        hq_deriv.pow (k - 2 * m)
      have hscaled := (hpow_d.fun_mul hf_comp).const_mul ((-1 : ℂ) ^ m * (quadCoeff k m : ℂ))
      have hrew_fn : (fun s : ℝ ↦ (-1 : ℂ) ^ m * (quadCoeff k m : ℂ) *
            (((1 - 2 * s : ℝ) : ℂ) ^ (k - 2 * m) * g (k - m) (s * (1 - s)))) =
          (fun s : ℝ ↦ (-1 : ℂ) ^ m * (quadCoeff k m : ℂ) *
            ((1 - 2 * s : ℝ) : ℂ) ^ (k - 2 * m) * g (k - m) (s * (1 - s))) := by
        ext s; ring
      rw [hrew_fn] at hscaled
      convert hscaled using 1
      have h1 : k + 1 - 2 * m = (k - 2 * m) + 1 := by omega
      have h2 : k + 1 - m = k - m + 1 := by omega
      rw [h1, h2, pow_succ, Complex.real_smul, pow_succ]
      push_cast
      ring
  have hsum_d := HasDerivAt.fun_sum hterm_deriv
  have hval : (∑ m ∈ Finset.range (k + 1),
        ((-1 : ℂ) ^ m * (quadCoeff k m : ℂ) * ((1 - 2 * t : ℝ) : ℂ) ^ (k + 1 - 2 * m) *
            g (k + 1 - m) (t * (1 - t)) +
          (-1 : ℂ) ^ (m + 1) * ((2 * (k - 2 * m) * quadCoeff k m : ℕ) : ℂ) *
            ((1 - 2 * t : ℝ) : ℂ) ^ (k - 2 * m - 1) * g (k - m) (t * (1 - t)))) =
      quadJet g (k + 1) t := by
    rw [Finset.sum_add_distrib]
    have hsum1 : (∑ m ∈ Finset.range (k + 1),
          (-1 : ℂ) ^ m * (quadCoeff k m : ℂ) * ((1 - 2 * t : ℝ) : ℂ) ^ (k + 1 - 2 * m) *
            g (k + 1 - m) (t * (1 - t))) =
        ∑ m ∈ Finset.range (k + 2),
          (-1 : ℂ) ^ m * (quadCoeff k m : ℂ) * ((1 - 2 * t : ℝ) : ℂ) ^ (k + 1 - 2 * m) *
            g (k + 1 - m) (t * (1 - t)) := by
      conv_rhs => rw [Finset.sum_range_succ]
      have hq0 : quadCoeff k (k + 1) = 0 := quadCoeff_eq_zero_of_gt (by omega)
      simp [hq0]
    have hsum2 : (∑ m ∈ Finset.range (k + 1),
          (-1 : ℂ) ^ (m + 1) * ((2 * (k - 2 * m) * quadCoeff k m : ℕ) : ℂ) *
            ((1 - 2 * t : ℝ) : ℂ) ^ (k - 2 * m - 1) * g (k - m) (t * (1 - t))) =
        ∑ m ∈ Finset.range (k + 2),
          match m with
          | 0 => (0 : ℂ)
          | m' + 1 =>
            (-1 : ℂ) ^ (m' + 1) * ((2 * (k - 2 * m') * quadCoeff k m' : ℕ) : ℂ) *
              ((1 - 2 * t : ℝ) : ℂ) ^ (k + 1 - 2 * (m' + 1)) *
              g (k + 1 - (m' + 1)) (t * (1 - t)) := by
      conv_rhs => rw [Finset.sum_range_succ']
      rw [add_zero]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have he1 : k + 1 - 2 * (m + 1) = k - 2 * m - 1 := by omega
      have he2 : k + 1 - (m + 1) = k - m := by omega
      dsimp only
      rw [he1, he2]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    dsimp only [quadJet]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    cases m with
    | zero => simp [quadCoeff]
    | succ m' =>
      simp only [quadCoeff, Nat.cast_add]
      ring
  rw [hval] at hsum_d
  exact hsum_d

/-- Derivative bound for `quadJet g` on `[0, 1]`. -/
private lemma norm_quadJet_le {g : ℕ → ℝ → ℂ} {α A B : ℝ} (hα : 0 ≤ α) (hA : 0 < A) (hB : 1 ≤ B)
    (hbd : ∀ j : ℕ, ∀ s ∈ Icc (0 : ℝ) 1, ‖g j s‖ ≤ qaWeight α A B j)
    (k : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖quadJet g k t‖ ≤ qaWeight α A (6 * B) k := by
  have hp_mem : t * (1 - t) ∈ Icc (0 : ℝ) 1 := by
    constructor <;> nlinarith [ht.1, ht.2]
  have h12t : ‖((1 - 2 * t : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [ht.1, ht.2]
  cases k with
  | zero =>
    rw [quadJet_zero, qaWeight_zero]
    simpa [qaWeight_zero] using hbd 0 (t * (1 - t)) hp_mem
  | succ k' =>
    dsimp only [quadJet]
    let k := k' + 1
    have hlog_ge1 : 1 ≤ (Real.log (Real.exp 1 + (k : ℝ))) ^ α :=
      one_le_log_exp_add_rpow hα (Nat.cast_nonneg k)
    have hterm : ∀ m ∈ Finset.range (k + 1),
        ‖(-1 : ℂ) ^ m * (quadCoeff k m : ℂ) * ((1 - 2 * t : ℝ) : ℂ) ^ (k - 2 * m) *
            g (k - m) (t * (1 - t))‖ ≤
          (3 : ℝ) ^ k * A * B ^ k *
            (((k : ℝ) + 1) * (Real.log (Real.exp 1 + (k : ℝ))) ^ α) ^ k := by
      intro m hm
      have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_natCast, norm_pow]
      have hq_le : (quadCoeff k m : ℝ) ≤ (3 : ℝ) ^ k * (k : ℝ) ^ m := quadCoeff_le k m
      have hpow12 : ‖((1 - 2 * t : ℝ) : ℂ)‖ ^ (k - 2 * m) ≤ 1 :=
        pow_le_one₀ (norm_nonneg _) h12t
      have hfm : ‖g (k - m) (t * (1 - t))‖ ≤ qaWeight α A B (k - m) :=
        hbd (k - m) (t * (1 - t)) hp_mem
      have hB_le : B ^ (k - m) ≤ B ^ k := pow_le_pow_right₀ hB (Nat.sub_le k m)
      have hbase_nn :
          0 ≤ (((k - m : ℕ) : ℝ) + 1) * (Real.log (Real.exp 1 + ((k - m : ℕ) : ℝ))) ^ α :=
        mul_nonneg (by positivity)
          (Real.rpow_nonneg (le_trans zero_le_one (one_le_log_exp_add _ (Nat.cast_nonneg _))) _)
      have hbase_le : (((k - m : ℕ) : ℝ) + 1) * (Real.log (Real.exp 1 + ((k - m : ℕ) : ℝ))) ^ α ≤
          ((k : ℝ) + 1) * (Real.log (Real.exp 1 + (k : ℝ))) ^ α := by
        have hkm : ((k - m : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k m
        have hkm_nn : (0 : ℝ) ≤ ((k - m : ℕ) : ℝ) := Nat.cast_nonneg _
        have hlog_nn : 0 ≤ Real.log (Real.exp 1 + ((k - m : ℕ) : ℝ)) :=
          le_trans zero_le_one (one_le_log_exp_add _ hkm_nn)
        have hlog_le : (Real.log (Real.exp 1 + ((k - m : ℕ) : ℝ))) ^ α ≤
            (Real.log (Real.exp 1 + (k : ℝ))) ^ α :=
          Real.rpow_le_rpow hlog_nn (Real.log_le_log (by positivity) (by linarith)) hα
        gcongr
      have hkm_pow : (k : ℝ) ^ m ≤
          (((k : ℝ) + 1) * (Real.log (Real.exp 1 + (k : ℝ))) ^ α) ^ m := by
        refine pow_le_pow_left₀ (Nat.cast_nonneg k) ?_ m
        have h1 : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
        nlinarith [hlog_ge1, Nat.cast_nonneg (α := ℝ) k]
      have hqa_le : qaWeight α A B (k - m) ≤
          A * B ^ k * (((k : ℝ) + 1) * (Real.log (Real.exp 1 + (k : ℝ))) ^ α) ^ (k - m) := by
        unfold qaWeight
        have hpow_le := pow_le_pow_left₀ hbase_nn hbase_le (k - m)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hB_le hA.le) hpow_le
          (pow_nonneg hbase_nn _) (by positivity)
      calc (quadCoeff k m : ℝ) * ‖((1 - 2 * t : ℝ) : ℂ)‖ ^ (k - 2 * m) *
              ‖g (k - m) (t * (1 - t))‖
          ≤ ((3 : ℝ) ^ k * (k : ℝ) ^ m) * 1 *
              (A * B ^ k * (((k : ℝ) + 1) * (Real.log (Real.exp 1 + (k : ℝ))) ^ α) ^ (k - m)) := by
            have h1 := mul_le_mul hq_le hpow12 (by positivity) (by positivity)
            exact mul_le_mul h1 (hfm.trans hqa_le) (norm_nonneg _) (by positivity)
        _ = (3 : ℝ) ^ k * A * B ^ k *
              ((k : ℝ) ^ m *
                (((k : ℝ) + 1) * (Real.log (Real.exp 1 + (k : ℝ))) ^ α) ^ (k - m)) := by
            ring
        _ ≤ (3 : ℝ) ^ k * A * B ^ k *
              ((((k : ℝ) + 1) * (Real.log (Real.exp 1 + (k : ℝ))) ^ α) ^ m *
                (((k : ℝ) + 1) * (Real.log (Real.exp 1 + (k : ℝ))) ^ α) ^ (k - m)) := by gcongr
        _ = (3 : ℝ) ^ k * A * B ^ k *
              (((k : ℝ) + 1) * (Real.log (Real.exp 1 + (k : ℝ))) ^ α) ^ k := by
            rw [← pow_add, Nat.add_sub_of_le hm_le]
    have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    refine hsum.trans ?_
    have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
      have hnat : k + 1 ≤ 2 ^ k := by
        dsimp only [k]
        clear * -
        induction k' with
        | zero => norm_num
        | succ n ih =>
          have h1 : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by ring
          omega
      exact_mod_cast hnat
    have h6 : (2 : ℝ) ^ k * (3 : ℝ) ^ k * B ^ k = (6 * B) ^ k := by
      rw [← mul_pow, ← mul_pow]; norm_num
    unfold qaWeight
    calc ((k + 1 : ℕ) : ℝ) *
            ((3 : ℝ) ^ k * A * B ^ k *
              (((k : ℝ) + 1) * (Real.log (Real.exp 1 + (k : ℝ))) ^ α) ^ k)
        ≤ (2 : ℝ) ^ k *
            ((3 : ℝ) ^ k * A * B ^ k *
              (((k : ℝ) + 1) * (Real.log (Real.exp 1 + (k : ℝ))) ^ α) ^ k) := by gcongr
      _ = A * ((2 : ℝ) ^ k * (3 : ℝ) ^ k * B ^ k) *
            (((k : ℝ) + 1) * (Real.log (Real.exp 1 + (k : ℝ))) ^ α) ^ k := by ring
      _ = A * (6 * B) ^ k *
            (((k : ℝ) + 1) * (Real.log (Real.exp 1 + (k : ℝ))) ^ α) ^ k := by rw [h6]

/-! ### 3. Laplace transform decay and Jensen-formula vanishing on `[0, 1]` -/

/-- Laplace transform of `h : ℝ → ℂ` over `[0, 1]`. -/
private noncomputable def laplaceUnit (h : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, h t * Complex.exp (-z * (t : ℂ))

private lemma differentiable_laplaceUnit {h : ℝ → ℂ} (hh : ContinuousOn h (Icc (0 : ℝ) 1)) :
    Differentiable ℂ (laplaceUnit h) := by
  intro z₀
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  let M' : ℝ := max 0 M
  have hM'_nn : 0 ≤ M' := le_max_left _ _
  have hh_aem : AEStronglyMeasurable h (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
    rw [Set.uIoc_of_le zero_le_one]
    exact (hh.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z (t : ℝ) ↦ h t * Complex.exp (-z * (t : ℂ)))
    (F' := fun z (t : ℝ) ↦ h t * (-(t : ℂ) * Complex.exp (-z * (t : ℂ))))
    (a := (0 : ℝ)) (b := 1) (x₀ := z₀) (s := ball z₀ 1)
    (bound := fun _ ↦ M' * Real.exp (‖z₀‖ + 1))
    (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    (Eventually.of_forall fun z ↦
      hh_aem.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
    ((hh.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).continuousOn).intervalIntegrable_of_Icc
        zero_le_one)
    (hh_aem.mul ((Complex.continuous_ofReal.neg).mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable)
    (Eventually.of_forall fun t ht z hz ↦ by
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have h1 : ‖z - z₀‖ < 1 := mem_ball_iff_norm.mp hz
        have h2 := norm_sub_norm_le z z₀
        linarith
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ht_mem.1, Complex.norm_exp]
      have hre : (-z * (t : ℂ)).re ≤ ‖z₀‖ + 1 := by
        simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
          Complex.ofReal_im, mul_zero, sub_zero]
        have h1 : -z.re ≤ ‖z‖ := (neg_le_abs z.re).trans (Complex.abs_re_le_norm z)
        have h2 : -z.re * t ≤ ‖z‖ * t := mul_le_mul_of_nonneg_right h1 ht_mem.1
        have h3 : ‖z‖ * t ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left ht_mem.2 (norm_nonneg z)
        linarith
      have hht : ‖h t‖ ≤ M' := (hM t ht_mem).trans (le_max_right _ _)
      have hexp : Real.exp (-z * (t : ℂ)).re ≤ Real.exp (‖z₀‖ + 1) := Real.exp_le_exp.mpr hre
      have hprod_le : t * Real.exp (-z * (t : ℂ)).re ≤ 1 * Real.exp (‖z₀‖ + 1) :=
        mul_le_mul ht_mem.2 hexp (Real.exp_pos _).le zero_le_one
      calc ‖h t‖ * (t * Real.exp (-z * (t : ℂ)).re)
          ≤ M' * (1 * Real.exp (‖z₀‖ + 1)) :=
            mul_le_mul hht hprod_le (mul_nonneg ht_mem.1 (Real.exp_pos _).le) hM'_nn
        _ = M' * Real.exp (‖z₀‖ + 1) := by ring)
    intervalIntegrable_const
    (Eventually.of_forall fun t _ z _ ↦ by
      have h1 : HasDerivAt (fun w : ℂ ↦ -w * (t : ℂ)) (-(t : ℂ)) z := by
        simpa using ((hasDerivAt_id z).neg).mul_const (t : ℂ)
      have h2 := h1.cexp.const_mul (h t)
      convert h2 using 1; ring)
  exact hderiv.2.differentiableAt

/-- `k`-fold integration by parts for `laplaceUnit (h 0)` for a jet `h : ℕ → ℝ → ℂ` on `[0, 1]`
vanishing at both endpoints `0` and `1`. -/
private lemma pow_mul_laplaceUnit_jet {h : ℕ → ℝ → ℂ}
    (hcont : ∀ j : ℕ, ContinuousOn (h j) (Icc (0 : ℝ) 1))
    (hderiv : ∀ j : ℕ, ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (h j) (h (j + 1) t) t)
    (h0 : ∀ j : ℕ, h j 0 = 0) (h1 : ∀ j : ℕ, h j 1 = 0)
    (z : ℂ) (k : ℕ) :
    z ^ k * laplaceUnit (h 0) z =
      ∫ t in (0 : ℝ)..1, h k t * Complex.exp (-z * (t : ℂ)) := by
  induction k with
  | zero => simp [laplaceUnit]
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih, ← intervalIntegral.integral_const_mul]
    have hexp_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (-z * (s : ℂ)))
        (-z * Complex.exp (-z * (t : ℂ))) t := fun t ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ -z * (s : ℂ)) (-z) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-z)
      have := hlin.cexp
      convert this using 1; ring
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := h k) (v := fun s : ℝ ↦ Complex.exp (-z * (s : ℂ)))
      (u' := h (k + 1)) (v' := fun s : ℝ ↦ -z * Complex.exp (-z * (s : ℂ)))
      (a := (0 : ℝ)) (b := 1)
      (by simpa [Set.uIcc_of_le zero_le_one] using hcont k)
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).continuousOn)
      (fun t ht ↦ hderiv k t
        (by simpa [min_eq_left zero_le_one, max_eq_right zero_le_one] using ht))
      (fun t _ ↦ hexp_d t)
      ((hcont (k + 1)).intervalIntegrable_of_Icc zero_le_one)
      ((continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 1)
    rw [h0 k, h1 k, zero_mul, zero_mul, sub_self, zero_sub] at hibp
    have hrew : (∫ t in (0 : ℝ)..1, h k t * (-z * Complex.exp (-z * (t : ℂ)))) =
        -(∫ t in (0 : ℝ)..1, z * (h k t * Complex.exp (-z * (t : ℂ)))) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      ring
    rw [hrew] at hibp
    exact neg_inj.mp hibp

/-- Right-half-plane super-polynomial decay of `laplaceUnit (h 0)` from `qaWeight` jet bounds. -/
private lemma norm_laplaceUnit_jet_le_exp {h : ℕ → ℝ → ℂ}
    (hcont : ∀ j : ℕ, ContinuousOn (h j) (Icc (0 : ℝ) 1))
    (hderiv : ∀ j : ℕ, ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (h j) (h (j + 1) t) t)
    {α A B : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hA : 0 < A) (hB : 1 ≤ B)
    (h0 : ∀ j : ℕ, h j 0 = 0) (h1 : ∀ j : ℕ, h j 1 = 0)
    (hbd : ∀ j : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, ‖h j t‖ ≤ qaWeight α A B j)
    {z : ℂ} (hz : 0 ≤ z.re) :
    ‖laplaceUnit (h 0) z‖ ≤
      (2 * A) * Real.exp (-(Real.log 2 / (4 * B)) * ‖z‖ /
        (Real.log (Real.exp 1 + ‖z‖)) ^ α) := by
  have hpow_bd : ∀ k : ℕ, ‖z‖ ^ k * ‖laplaceUnit (h 0) z‖ ≤ qaWeight α A B k := by
    intro k
    have heq := pow_mul_laplaceUnit_jet hcont hderiv h0 h1 z k
    have hnm : ‖z‖ ^ k * ‖laplaceUnit (h 0) z‖ = ‖z ^ k * laplaceUnit (h 0) z‖ := by
      rw [norm_mul, norm_pow]
    rw [hnm, heq]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t : ℝ ↦ h k t * Complex.exp (-z * (t : ℂ))) (a := (0 : ℝ)) (b := 1)
      (C := qaWeight α A B k) fun t ht ↦ by
        rw [Set.uIoc_of_le zero_le_one] at ht
        have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
        rw [norm_mul, Complex.norm_exp]
        have hre : (-z * (t : ℂ)).re ≤ 0 := by
          simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
            Complex.ofReal_im, mul_zero, sub_zero]
          nlinarith [ht_mem.1]
        have hexp : Real.exp (-z * (t : ℂ)).re ≤ 1 := Real.exp_le_one_iff.mpr hre
        calc ‖h k t‖ * Real.exp (-z * (t : ℂ)).re
            ≤ qaWeight α A B k * 1 :=
              mul_le_mul (hbd k t ht_mem) hexp (Real.exp_pos _).le
                (qaWeight_pos hα.1.le hA (by linarith) k).le
          _ = qaWeight α A B k := mul_one _
    simpa using hle
  let Lz : ℝ := (Real.log (Real.exp 1 + ‖z‖)) ^ α
  have hLz_ge1 : 1 ≤ Lz := one_le_log_exp_add_rpow hα.1.le (norm_nonneg z)
  have hLz_pos : 0 < Lz := lt_of_lt_of_le zero_lt_one hLz_ge1
  let X : ℝ := ‖z‖ / (4 * B * Lz)
  have hX_nn : 0 ≤ X := by dsimp [X]; positivity
  let k : ℕ := Nat.floor X
  have hk_le_X : (k : ℝ) ≤ X := Nat.floor_le hX_nn
  have hX_lt_k1 : X < (k : ℝ) + 1 := Nat.lt_floor_add_one X
  have hhalf_k : ‖laplaceUnit (h 0) z‖ ≤ A * (1 / 2 : ℝ) ^ k := by
    cases hk : k with
    | zero =>
      have h0bd := hpow_bd 0
      simpa [qaWeight_zero] using h0bd
    | succ k' =>
      set m : ℕ := k' + 1
      have hm_le_X : (m : ℝ) ≤ X := by rw [← hk]; exact hk_le_X
      have hm_pos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_pos k'
      have hz_pos : 0 < ‖z‖ := by
        by_contra hle
        push Not at hle
        have hz0 : ‖z‖ = 0 := le_antisymm hle (norm_nonneg z)
        have hX0 : X = 0 := by simp [X, hz0]
        linarith
      have hm_le_z : (m : ℝ) ≤ ‖z‖ := by
        have h1 : (m : ℝ) * (4 * B * Lz) ≤ ‖z‖ := (le_div_iff₀ (by positivity)).mp hm_le_X
        have h4 : (1 : ℝ) ≤ 4 * B * Lz := by nlinarith
        nlinarith
      have hlogm_nn : 0 ≤ (Real.log (Real.exp 1 + (m : ℝ))) ^ α :=
        Real.rpow_nonneg (le_trans zero_le_one (one_le_log_exp_add _ (Nat.cast_nonneg m))) _
      have hlog_m : (Real.log (Real.exp 1 + (m : ℝ))) ^ α ≤ Lz := by
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        exact Real.rpow_le_rpow (le_trans zero_le_one (one_le_log_exp_add _ hm_nn))
          (Real.log_le_log (by positivity) (by linarith)) hα.1.le
      have hratio : B * (((m : ℝ) + 1) * (Real.log (Real.exp 1 + (m : ℝ))) ^ α) ≤ ‖z‖ / 2 := by
        have hm1 : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith
        have h1 : (m : ℝ) * (4 * B * Lz) ≤ ‖z‖ := (le_div_iff₀ (by positivity)).mp hm_le_X
        calc B * (((m : ℝ) + 1) * (Real.log (Real.exp 1 + (m : ℝ))) ^ α)
            ≤ B * ((2 * (m : ℝ)) * Lz) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul hm1 hlog_m hlogm_nn (by positivity))
                (by linarith)
          _ = ((m : ℝ) * (4 * B * Lz)) / 2 := by ring
          _ ≤ ‖z‖ / 2 := by linarith
      have hqa_le : qaWeight α A B m ≤ A * (‖z‖ / 2) ^ m := by
        unfold qaWeight
        rw [mul_assoc, ← mul_pow]
        have hbase_nn : 0 ≤ B * (((m : ℝ) + 1) * (Real.log (Real.exp 1 + (m : ℝ))) ^ α) :=
          mul_nonneg (by linarith) (mul_nonneg (by positivity) hlogm_nn)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase_nn hratio m) hA.le
      have hmul : ‖z‖ ^ m * ‖laplaceUnit (h 0) z‖ ≤ A * (1 / 2 : ℝ) ^ m * ‖z‖ ^ m := by
        calc ‖z‖ ^ m * ‖laplaceUnit (h 0) z‖
            ≤ qaWeight α A B m := hpow_bd m
          _ ≤ A * (‖z‖ / 2) ^ m := hqa_le
          _ = A * (1 / 2 : ℝ) ^ m * ‖z‖ ^ m := by rw [div_eq_mul_inv, mul_pow]; ring
      have hzpow_pos : 0 < ‖z‖ ^ m := pow_pos hz_pos m
      nlinarith
  refine hhalf_k.trans ?_
  have h2e : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num : (0 : ℝ) < 2)).symm
  have hpow_exp : (1 / 2 : ℝ) ^ k = Real.exp (-(k : ℝ) * Real.log 2) := by
    rw [one_div, inv_pow]
    conv_lhs => rw [h2e]
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1; ring
  have h2_exp : (2 : ℝ) * Real.exp (-(Real.log 2 / (4 * B)) * ‖z‖ / Lz) =
      Real.exp (Real.log 2 - X * Real.log 2) := by
    conv_lhs => arg 1; rw [h2e]
    rw [← Real.exp_add]
    congr 1; dsimp only [X]; ring
  have hrhs_rew : (2 * A) * Real.exp (-(Real.log 2 / (4 * B)) * ‖z‖ / Lz) =
      A * Real.exp (Real.log 2 - X * Real.log 2) := by
    rw [mul_comm 2 A, mul_assoc, h2_exp]
  change A * (1 / 2 : ℝ) ^ k ≤ (2 * A) * Real.exp (-(Real.log 2 / (4 * B)) * ‖z‖ / Lz)
  rw [hpow_exp, hrhs_rew]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA.le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  nlinarith

/-- Monotonicity of `t ↦ t / (log (e + t)) ^ α` on `[0, ∞)` for `α ∈ (0, 1)`. -/
private lemma div_log_rpow_mono {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    s / (Real.log (Real.exp 1 + s)) ^ α ≤ t / (Real.log (Real.exp 1 + t)) ^ α := by
  let g : ℝ → ℝ := fun x ↦ x / (Real.log (Real.exp 1 + x)) ^ α
  have hg_deriv : ∀ x ∈ Icc s t, HasDerivAt g
      (((Real.log (Real.exp 1 + x)) ^ α -
          x * (α * (Real.log (Real.exp 1 + x)) ^ (α - 1) * (Real.exp 1 + x)⁻¹)) /
        ((Real.log (Real.exp 1 + x)) ^ α) ^ 2) x := by
    intro x hx
    have hx_nn : 0 ≤ x := hs.trans hx.1
    have hlog_pos : 0 < Real.log (Real.exp 1 + x) :=
      lt_of_lt_of_le zero_lt_one (one_le_log_exp_add x hx_nn)
    have hden_ne : (Real.log (Real.exp 1 + x)) ^ α ≠ 0 :=
      (Real.rpow_pos_of_pos hlog_pos α).ne'
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp 1 + y) 1 x := by
      simpa using (hasDerivAt_const x (Real.exp 1)).fun_add (hasDerivAt_id x)
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.log (Real.exp 1 + y)) ((Real.exp 1 + x)⁻¹) x := by
      simpa using h1.log (by positivity)
    have h3 : HasDerivAt (fun y : ℝ ↦ (Real.log (Real.exp 1 + y)) ^ α)
        (α * (Real.log (Real.exp 1 + x)) ^ (α - 1) * (Real.exp 1 + x)⁻¹) x := by
      have := h2.rpow_const (p := α) (Or.inl hlog_pos.ne')
      convert this using 1; ring
    have h4 := (hasDerivAt_id x).fun_div h3 hden_ne
    simpa [g] using h4
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc s t)
    (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      have hx' := interior_subset hx
      rw [(hg_deriv x hx').deriv]
      refine div_nonneg ?_ (sq_nonneg _)
      have hx_nn : 0 ≤ x := hs.trans hx'.1
      have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 + x) := one_le_log_exp_add x hx_nn
      have hlog_pos : 0 < Real.log (Real.exp 1 + x) := lt_of_lt_of_le zero_lt_one hlog_ge1
      have hmul_eq : (Real.log (Real.exp 1 + x)) ^ α =
          Real.log (Real.exp 1 + x) * (Real.log (Real.exp 1 + x)) ^ (α - 1) := by
        rw [← Real.rpow_one_add' hlog_pos.le (by linarith [hα.1])]
        congr 1; ring
      have hfrac_le : x * (Real.exp 1 + x)⁻¹ ≤ 1 := by
        rw [mul_inv_le_iff₀ (by positivity), one_mul]
        linarith [Real.exp_pos 1]
      have hrpow_pos : 0 < (Real.log (Real.exp 1 + x)) ^ (α - 1) :=
        Real.rpow_pos_of_pos hlog_pos (α - 1)
      have hαrpow_pos : 0 < α * (Real.log (Real.exp 1 + x)) ^ (α - 1) := mul_pos hα.1 hrpow_pos
      have h1 : x * (α * (Real.log (Real.exp 1 + x)) ^ (α - 1) * (Real.exp 1 + x)⁻¹) ≤
          α * (Real.log (Real.exp 1 + x)) ^ (α - 1) := by
        have hrew : x * (α * (Real.log (Real.exp 1 + x)) ^ (α - 1) * (Real.exp 1 + x)⁻¹) =
            (x * (Real.exp 1 + x)⁻¹) * (α * (Real.log (Real.exp 1 + x)) ^ (α - 1)) := by ring
        rw [hrew]
        nlinarith [hfrac_le, hαrpow_pos]
      rw [hmul_eq]
      nlinarith [hα.2, hlog_ge1, hrpow_pos])
  exact hmono (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst

/-- Jensen's formula lower bound for an analytic function on `closedBall 0 r`:
if `G` is analytic on `closedBall 0 r` (`r > 0`) and `G 0 ≠ 0`, then
`log ‖G 0‖ ≤ circleAverage (fun w ↦ log ‖G w‖) 0 r`. -/
private lemma log_norm_le_circleAverage_of_analyticOnNhd {G : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hG : AnalyticOnNhd ℂ G (closedBall (0 : ℂ) r)) (hG0 : G 0 ≠ 0) :
    Real.log ‖G 0‖ ≤ Real.circleAverage (fun w : ℂ ↦ Real.log ‖G w‖) 0 r := by
  have hG_mer : MeromorphicOn G (closedBall (0 : ℂ) |r|) := by
    rw [abs_of_pos hr]; exact hG.meromorphicOn
  have hj := hG_mer.circleAverage_log_norm hr.ne'
  rw [abs_of_pos hr] at hj
  have h0_mem : (0 : ℂ) ∈ closedBall (0 : ℂ) r := mem_closedBall_self hr.le
  have hord0 : meromorphicOrderAt G 0 = 0 :=
    (hG 0 h0_mem).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hG0
  have hdiv0 : MeromorphicOn.divisor G (closedBall (0 : ℂ) r) 0 = 0 := by
    rw [hG.meromorphicOn.divisor_apply h0_mem, hord0]; rfl
  have htrail : meromorphicTrailingCoeffAt G 0 = G 0 :=
    (hG 0 h0_mem).meromorphicTrailingCoeffAt_of_ne_zero hG0
  rw [hdiv0, Int.cast_zero, zero_mul, add_zero, htrail] at hj
  rw [hj]
  have hsum_nn : 0 ≤ ∑ᶠ u : ℂ, (MeromorphicOn.divisor G (closedBall (0 : ℂ) r) u : ℝ) *
      Real.log (r * ‖(0 : ℂ) - u‖⁻¹) := by
    refine finsum_nonneg fun u ↦ ?_
    by_cases hu : u ∈ closedBall (0 : ℂ) r
    · by_cases hu0 : u = 0
      · subst hu0; simp
      · have hdiv_nn : (0 : ℝ) ≤ (MeromorphicOn.divisor G (closedBall (0 : ℂ) r) u : ℝ) := by
          exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hG u
        have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        have hnorm_le : ‖u‖ ≤ r := mem_closedBall_zero_iff.mp hu
        have hge1 : 1 ≤ r * ‖(0 : ℂ) - u‖⁻¹ := by
          rw [zero_sub, norm_neg, le_mul_inv_iff₀ hnorm_pos, one_mul]; exact hnorm_le
        exact mul_nonneg hdiv_nn (Real.log_nonneg hge1)
    · have h0 : MeromorphicOn.divisor G (closedBall (0 : ℂ) r) u = 0 :=
        Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu
      simp [h0]
  linarith

/-- If an analytic function `G` on `closedBall 0 r` (`r > 0`) satisfies `G 0 ≠ 0`, then
`G (circleMap 0 r θ) ≠ 0` for a.e. `θ ∈ Ioc 0 (2 * π)`. -/
private lemma ae_circleMap_ne_zero_of_analyticOnNhd {G : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hG : AnalyticOnNhd ℂ G (closedBall (0 : ℂ) r)) (hG0 : G 0 ≠ 0) :
    ∀ᵐ θ ∂(volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))), G (circleMap 0 r θ) ≠ 0 := by
  have h0_mem : (0 : ℂ) ∈ closedBall (0 : ℂ) r := mem_closedBall_self hr.le
  have hord0 : meromorphicOrderAt G 0 ≠ ⊤ := by
    rw [(hG 0 h0_mem).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hG0]
    exact WithTop.zero_ne_top
  have hall_ne_top : ∀ u ∈ closedBall (0 : ℂ) r, meromorphicOrderAt G u ≠ ⊤ := by
    have hiff := hG.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall
      ⟨⟨0, h0_mem⟩, (convex_closedBall 0 r).isPreconnected⟩
    intro u hu
    exact hiff.mp ⟨⟨0, h0_mem⟩, hord0⟩ ⟨u, hu⟩
  let S : Set ℂ := Function.support (MeromorphicOn.divisor G (closedBall (0 : ℂ) r))
  have hS_fin : S.Finite :=
    (MeromorphicOn.divisor G (closedBall (0 : ℂ) r)).finiteSupport (isCompact_closedBall 0 r)
  have hzeros_sub : {θ ∈ Ioc (0 : ℝ) (2 * Real.pi) | G (circleMap 0 r θ) = 0} ⊆
      (Ioc (0 : ℝ) (2 * Real.pi)) ∩ (circleMap 0 r) ⁻¹' S := by
    intro θ ⟨hθ_mem, hθ_zero⟩
    refine ⟨hθ_mem, ?_⟩
    have hw_mem : circleMap 0 r θ ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_pos hr]
    change MeromorphicOn.divisor G (closedBall (0 : ℂ) r) (circleMap 0 r θ) ≠ 0
    rw [hG.meromorphicOn.divisor_apply hw_mem]
    have hne0 : meromorphicOrderAt G (circleMap 0 r θ) ≠ 0 := by
      intro h0
      exact ((hG _ hw_mem).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp h0) hθ_zero
    have hne_top : meromorphicOrderAt G (circleMap 0 r θ) ≠ ⊤ := hall_ne_top _ hw_mem
    cases hord : meromorphicOrderAt G (circleMap 0 r θ) with
    | top => exact absurd hord hne_top
    | coe n =>
      simp only [WithTop.untop₀_coe]
      intro hn0; subst hn0; exact hne0 hord
  have hinj : Set.InjOn (circleMap 0 r) (Ioc (0 : ℝ) (2 * Real.pi)) := by
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    simp only [circleMap, zero_add] at heq
    have hexp : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') heq
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    obtain ⟨m, hm⟩ := hexp
    have him : θ₁ = θ₂ + (m : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hm
      simp at this
      linarith
    have hm0 : m = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [hθ₁.1, hθ₂.2, Real.pi_pos]
      · have hge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgt
        nlinarith [hθ₁.2, hθ₂.1, Real.pi_pos]
    subst hm0
    simp only [Int.cast_zero, zero_mul, add_zero] at him
    exact him
  have hpre_fin : ((Ioc (0 : ℝ) (2 * Real.pi)) ∩ (circleMap 0 r) ⁻¹' S).Finite := by
    let gSub : Ioc (0 : ℝ) (2 * Real.pi) → ℂ := fun θ ↦ circleMap 0 r θ.1
    have hgSub_inj : Function.Injective gSub := fun θ₁ θ₂ h ↦ Subtype.ext (hinj θ₁.2 θ₂.2 h)
    have hsub_fin : (gSub ⁻¹' S).Finite := hS_fin.preimage hgSub_inj.injOn
    have heq : (Ioc (0 : ℝ) (2 * Real.pi)) ∩ (circleMap 0 r) ⁻¹' S =
        Subtype.val '' (gSub ⁻¹' S) := by
      ext θ
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Subtype.exists, gSub]
      constructor
      · rintro ⟨hθ, hS⟩; exact ⟨θ, hθ, hS, rfl⟩
      · rintro ⟨_, hθ, hS, rfl⟩; exact ⟨hθ, hS⟩
    rw [heq]
    exact hsub_fin.image Subtype.val
  have hfin : {θ ∈ Ioc (0 : ℝ) (2 * Real.pi) | G (circleMap 0 r θ) = 0}.Finite :=
    hpre_fin.subset hzeros_sub
  have hmeas0 : volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
      {θ | G (circleMap 0 r θ) = 0} = 0 := by
    rw [Measure.restrict_apply']
    · have heq : {θ | G (circleMap 0 r θ) = 0} ∩ Ioc (0 : ℝ) (2 * Real.pi) =
          {θ ∈ Ioc (0 : ℝ) (2 * Real.pi) | G (circleMap 0 r θ) = 0} := by
        ext θ; simp [and_comm]
      rw [heq]
      exact hfin.measure_zero volume
    · exact measurableSet_Ioc
  rw [ae_iff]
  simpa using hmeas0

/-- An entire function `H` satisfying `‖H z‖ ≤ M * exp (-c * ‖z‖ / (log (e + ‖z‖)) ^ α)` on the
closed right half-plane `{Re z ≥ 0}` with `α ∈ (0, 1)` and `c > 0` must vanish identically. -/
private lemma eq_zero_of_entire_rightHalfPlane_decay {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    {α M c : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hM : 0 < M) (hc : 0 < c)
    (hbd : ∀ z : ℂ, 0 ≤ z.re →
      ‖H z‖ ≤ M * Real.exp (-c * ‖z‖ / (Real.log (Real.exp 1 + ‖z‖)) ^ α)) :
    ∀ z : ℂ, H z = 0 := by
  have hH_pos_real : ∀ a : ℝ, 0 < a → H ((a + 1 : ℝ) : ℂ) = 0 := by
    intro a ha
    by_contra hne
    -- Apply Jensen's formula to `G(w) = H (a + (1 + w) / (1 - w))` on `closedBall 0 r` as `r → 1⁻`
    let G : ℂ → ℂ := fun w ↦ H ((a : ℂ) + (1 + w) / (1 - w))
    have hG0 : G 0 ≠ 0 := by
      simpa [G] using hne
    have hG_an : ∀ r : ℝ, 0 < r → r < 1 → AnalyticOnNhd ℂ G (closedBall (0 : ℂ) r) := by
      intro r _ hr1 w hw
      have hw_lt1 : ‖w‖ < 1 := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hw) hr1
      have h1w : (1 : ℂ) - w ≠ 0 := by
        intro h0
        have : w = 1 := (sub_eq_zero.mp h0).symm
        subst this; simp at hw_lt1
      have hdiff_on : DifferentiableOn ℂ G (ball (0 : ℂ) 1) := by
        intro u hu
        have hu_ne : (1 : ℂ) - u ≠ 0 := by
          intro h0
          have : u = 1 := (sub_eq_zero.mp h0).symm
          subst this; simp at hu
        have hrat : DifferentiableAt ℂ (fun v : ℂ ↦ (a : ℂ) + (1 + v) / (1 - v)) u :=
          (differentiableAt_const _).add
            (((differentiableAt_const _).add differentiableAt_id).div
              ((differentiableAt_const _).sub differentiableAt_id) hu_ne)
        exact ((hH _).comp u hrat).differentiableWithinAt
      exact hdiff_on.analyticAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hw_lt1))
    have hRe_pos : ∀ w : ℂ, ‖w‖ < 1 → 0 ≤ ((a : ℂ) + (1 + w) / (1 - w)).re := by
      intro w hw
      have h1w : (1 : ℂ) - w ≠ 0 := by
        intro h0
        have : w = 1 := (sub_eq_zero.mp h0).symm
        subst this; simp at hw
      have hdiv_re : ((1 + w) / (1 - w)).re = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
        rw [Complex.div_re, ← add_div, Complex.sq_norm, Complex.sq_norm]
        congr 1
        rw [Complex.normSq_apply]; simp; ring
      rw [Complex.add_re, Complex.ofReal_re, hdiv_re]
      have hsq : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
      have hpos2 : 0 ≤ (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
      linarith
    -- Explicit upper bound on `log ‖G 0‖` for every `r ∈ (3/4, 1)`
    let c' : ℝ := c / (4 * Real.pi * (2 : ℝ) ^ α)
    have hc'_pos : 0 < c' := by dsimp [c']; positivity
    have hbound_r : ∀ r : ℝ, 3 / 4 < r → r < 1 →
        Real.log ‖G 0‖ ≤ Real.log M -
          c' * ((1 - α)⁻¹ * ((Real.log (Real.exp 1 / (1 - r))) ^ (1 - α) - 1)) := by
      intro r hr34 hr1
      have hr_pos : 0 < r := by linarith
      have han := hG_an r hr_pos hr1
      have hj := log_norm_le_circleAverage_of_analyticOnNhd hr_pos han hG0
      have hint_G : IntervalIntegrable (fun θ : ℝ ↦ Real.log ‖G (circleMap 0 r θ)‖)
          volume 0 (2 * Real.pi) :=
        ((han.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm_of_nonneg
          hr_pos.le)
      -- Pointwise upper bound on `[0, 2π]` via an explicit integrable function `Φ`
      let Φ : ℝ → ℝ := fun θ ↦ Real.log M -
        if θ ∈ Ioc (1 - r) 1 then
          (c / (2 * (2 : ℝ) ^ α)) * (θ * (Real.log (Real.exp 1 / θ)) ^ α)⁻¹
        else 0
      have hIoc_sub : Ioc (1 - r) 1 ⊆ Ioc (0 : ℝ) (2 * Real.pi) := fun θ hθ ↦
        ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_gt_three]⟩
      have hΦ_ae : ∀ᵐ θ ∂(volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))),
          Real.log ‖G (circleMap 0 r θ)‖ ≤ Φ θ := by
        filter_upwards [ae_circleMap_ne_zero_of_analyticOnNhd hr_pos han hG0,
          ae_restrict_mem measurableSet_Ioc] with θ hne0 hθ
        have hw_lt1 : ‖circleMap 0 r θ‖ < 1 := by
          rw [norm_circleMap_zero, abs_of_pos hr_pos]; exact hr1
        let z := (a : ℂ) + (1 + circleMap 0 r θ) / (1 - circleMap 0 r θ)
        have hz_re : 0 ≤ z.re := hRe_pos _ hw_lt1
        have hHz := hbd z hz_re
        have hlog_le : Real.log ‖G (circleMap 0 r θ)‖ ≤
            Real.log M - c * ‖z‖ / (Real.log (Real.exp 1 + ‖z‖)) ^ α := by
          have hpos : 0 < ‖G (circleMap 0 r θ)‖ := norm_pos_iff.mpr hne0
          have h1 := Real.log_le_log hpos hHz
          rw [Real.log_mul hM.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
          have hneg : -c * ‖z‖ / (Real.log (Real.exp 1 + ‖z‖)) ^ α =
              -(c * ‖z‖ / (Real.log (Real.exp 1 + ‖z‖)) ^ α) := by ring
          linarith
        dsimp only [Φ]
        split_ifs with hθ_sub
        · -- `θ ∈ Ioc (1 - r) 1`: prove `‖z‖ ≥ 1 / (2 * θ)`
          have hθ_pos : 0 < θ := by linarith [hθ_sub.1]
          have hθ_le1 : θ ≤ 1 := hθ_sub.2
          have hden_le : ‖(1 : ℂ) - circleMap 0 r θ‖ ≤ 2 * θ := by
            have hdecomp : (1 : ℂ) - circleMap 0 r θ =
                ((1 - r : ℝ) : ℂ) + (r : ℂ) * (1 - Complex.exp ((θ : ℂ) * Complex.I)) := by
              simp [circleMap]; ring
            rw [hdecomp]
            have h1 := norm_add_le ((1 - r : ℝ) : ℂ)
              ((r : ℂ) * (1 - Complex.exp ((θ : ℂ) * Complex.I)))
            have h2 : ‖((1 - r : ℝ) : ℂ)‖ = 1 - r := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
            have h3 : ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ θ := by
              have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
                (f := fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I))
                (s := Icc (0 : ℝ) θ) (C := 1)
                (fun s _ ↦
                  ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I)
                    |>.cexp.differentiableAt)
                (fun s _ ↦ by
                  have hd : HasDerivAt (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I))
                      (Complex.exp ((s : ℂ) * Complex.I) * Complex.I) s := by
                    simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I).cexp
                  rw [hd.deriv, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one])
                (convex_Icc 0 θ) (left_mem_Icc.mpr hθ_pos.le) (right_mem_Icc.mpr hθ_pos.le)
              simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_zero,
                Real.norm_eq_abs, abs_of_pos hθ_pos, one_mul] at hmv
              rwa [norm_sub_rev] at hmv
            have h4 : ‖(r : ℂ) * (1 - Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ θ := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
              nlinarith
            linarith [hθ_sub.1]
          have hnum_ge : 1 ≤ ‖(1 : ℂ) + circleMap 0 r θ‖ := by
            have hcos : 0 ≤ Real.cos θ :=
              Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],
                by linarith [Real.pi_gt_three]⟩
            have hre : 1 ≤ ((1 : ℂ) + circleMap 0 r θ).re := by
              simp only [circleMap, zero_add, Complex.add_re, Complex.one_re, Complex.mul_re,
                Complex.ofReal_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_im,
                Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
              nlinarith
            exact hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
          have hrat_ge : (2 * θ)⁻¹ ≤ ‖(1 + circleMap 0 r θ) / (1 - circleMap 0 r θ)‖ := by
            rw [norm_div]
            have hden_pos : 0 < ‖(1 : ℂ) - circleMap 0 r θ‖ := by
              refine norm_pos_iff.mpr fun h0 ↦ ?_
              have : circleMap 0 r θ = 1 := (sub_eq_zero.mp h0).symm
              rw [this, norm_one] at hw_lt1; exact lt_irrefl _ hw_lt1
            calc (2 * θ)⁻¹ = 1 / (2 * θ) := (one_div _).symm
              _ ≤ ‖(1 : ℂ) + circleMap 0 r θ‖ / ‖(1 : ℂ) - circleMap 0 r θ‖ :=
                div_le_div₀ (by positivity) hnum_ge hden_pos hden_le
          have hz_ge : (2 * θ)⁻¹ ≤ ‖z‖ := by
            have hre_rat : 0 ≤ ((1 + circleMap 0 r θ) / (1 - circleMap 0 r θ)).re := by
              have hdiv_re : ((1 + circleMap 0 r θ) / (1 - circleMap 0 r θ)).re =
                  (1 - ‖circleMap 0 r θ‖ ^ 2) / ‖1 - circleMap 0 r θ‖ ^ 2 := by
                rw [Complex.div_re, ← add_div, Complex.sq_norm, Complex.sq_norm]
                congr 1
                rw [Complex.normSq_apply]; simp; ring
              rw [hdiv_re]
              exact div_nonneg (by nlinarith [norm_nonneg (circleMap 0 r θ)]) (sq_nonneg _)
            have hsq : ‖(1 + circleMap 0 r θ) / (1 - circleMap 0 r θ)‖ ^ 2 ≤ ‖z‖ ^ 2 := by
              dsimp only [z]
              rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
              simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
                zero_add]
              nlinarith
            have hle_z : ‖(1 + circleMap 0 r θ) / (1 - circleMap 0 r θ)‖ ≤ ‖z‖ := by
              nlinarith [norm_nonneg z,
                norm_nonneg ((1 + circleMap 0 r θ) / (1 - circleMap 0 r θ))]
            exact hrat_ge.trans hle_z
          have hmono := div_log_rpow_mono hα (by positivity) hz_ge
          have hlog_comp : Real.log (Real.exp 1 + (2 * θ)⁻¹) ≤
              2 * Real.log (Real.exp 1 / θ) := by
            have he2 : Real.exp 1 + (2 * θ)⁻¹ ≤ (Real.exp 1 / θ) ^ 2 := by
              have hge_e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
              have h1 : Real.exp 1 + (2 * θ)⁻¹ ≤ (Real.exp 1 + 1) / θ := by
                rw [le_div_iff₀ hθ_pos, add_mul]
                have h2 : (2 * θ)⁻¹ * θ = 1 / 2 := by field_simp [hθ_pos.ne']
                rw [h2]; nlinarith [Real.exp_pos 1, hθ_le1]
              have h2 : (Real.exp 1 + 1) / θ ≤ (Real.exp 1 / θ) ^ 2 := by
                rw [div_pow, div_le_div_iff₀ hθ_pos (sq_pos_of_pos hθ_pos)]
                have he_sq : Real.exp 1 + 1 ≤ Real.exp 1 ^ 2 := by nlinarith
                have hθ_sq : θ ^ 2 ≤ θ := by nlinarith
                have hmul1 : (Real.exp 1 + 1) * θ ^ 2 ≤ Real.exp 1 ^ 2 * θ ^ 2 :=
                  mul_le_mul_of_nonneg_right he_sq (sq_nonneg θ)
                have hmul2 : Real.exp 1 ^ 2 * θ ^ 2 ≤ Real.exp 1 ^ 2 * θ :=
                  mul_le_mul_of_nonneg_left hθ_sq (sq_nonneg _)
                exact hmul1.trans hmul2
              exact h1.trans h2
            calc Real.log (Real.exp 1 + (2 * θ)⁻¹)
                ≤ Real.log ((Real.exp 1 / θ) ^ 2) := Real.log_le_log (by positivity) he2
              _ = 2 * Real.log (Real.exp 1 / θ) := by rw [Real.log_pow]; norm_num
          have hlog_eθ : 1 ≤ Real.log (Real.exp 1 / θ) := by
            have h1 : Real.exp 1 ≤ Real.exp 1 / θ := by
              rw [le_div_iff₀ hθ_pos]; nlinarith [Real.exp_pos 1]
            simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
          have hrpow_comp : (Real.log (Real.exp 1 + (2 * θ)⁻¹)) ^ α ≤
              (2 : ℝ) ^ α * (Real.log (Real.exp 1 / θ)) ^ α := by
            rw [← Real.mul_rpow (by norm_num) (by linarith)]
            have hlog_nn : 0 ≤ Real.log (Real.exp 1 + (2 * θ)⁻¹) :=
              le_trans zero_le_one (one_le_log_exp_add _ (by positivity))
            exact Real.rpow_le_rpow hlog_nn hlog_comp hα.1.le
          have hdiv_ge : (2 * (2 : ℝ) ^ α)⁻¹ * (θ * (Real.log (Real.exp 1 / θ)) ^ α)⁻¹ ≤
              (2 * θ)⁻¹ / (Real.log (Real.exp 1 + (2 * θ)⁻¹)) ^ α := by
            have h1 : (2 * θ)⁻¹ / ((2 : ℝ) ^ α * (Real.log (Real.exp 1 / θ)) ^ α) ≤
                (2 * θ)⁻¹ / (Real.log (Real.exp 1 + (2 * θ)⁻¹)) ^ α :=
              div_le_div_of_nonneg_left (by positivity)
                (Real.rpow_pos_of_pos
                  (lt_of_lt_of_le zero_lt_one (one_le_log_exp_add _ (by positivity))) α)
                hrpow_comp
            refine le_trans ?_ h1
            have hne1 : (2 : ℝ) ≠ 0 := by norm_num
            have hne2 : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two α).ne'
            have hne3 : θ ≠ 0 := hθ_pos.ne'
            have hne4 : (Real.log (Real.exp 1 / θ)) ^ α ≠ 0 :=
              (Real.rpow_pos_of_pos (by linarith) α).ne'
            field_simp [hne1, hne2, hne3, hne4]
            exact le_rfl
          have hfinal : (c / (2 * (2 : ℝ) ^ α)) * (θ * (Real.log (Real.exp 1 / θ)) ^ α)⁻¹ ≤
              c * ‖z‖ / (Real.log (Real.exp 1 + ‖z‖)) ^ α := by
            calc (c / (2 * (2 : ℝ) ^ α)) * (θ * (Real.log (Real.exp 1 / θ)) ^ α)⁻¹
                = c * ((2 * (2 : ℝ) ^ α)⁻¹ * (θ * (Real.log (Real.exp 1 / θ)) ^ α)⁻¹) := by ring
              _ ≤ c * ((2 * θ)⁻¹ / (Real.log (Real.exp 1 + (2 * θ)⁻¹)) ^ α) :=
                  mul_le_mul_of_nonneg_left hdiv_ge hc.le
              _ ≤ c * (‖z‖ / (Real.log (Real.exp 1 + ‖z‖)) ^ α) :=
                  mul_le_mul_of_nonneg_left hmono hc.le
              _ = c * ‖z‖ / (Real.log (Real.exp 1 + ‖z‖)) ^ α := by ring
          linarith
        · have hnn : 0 ≤ c * ‖z‖ / (Real.log (Real.exp 1 + ‖z‖)) ^ α := by
            have := one_le_log_exp_add_rpow hα.1.le (norm_nonneg z)
            positivity
          linarith
      -- Compute the integral of `Φ` over `(0, 2π)` via exact FTC antiderivative on `[1 - r, 1]`
      have hcont_inv : ContinuousOn (fun θ : ℝ ↦ (θ * (Real.log (Real.exp 1 / θ)) ^ α)⁻¹)
          (Icc (1 - r) 1) := by
        intro θ hθ
        have hθ_pos : 0 < θ := by linarith [hθ.1]
        have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 / θ) := by
          have h1 : Real.exp 1 ≤ Real.exp 1 / θ := by
            rw [le_div_iff₀ hθ_pos]; nlinarith [hθ.2, Real.exp_pos 1]
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
        have hden_ne : θ * (Real.log (Real.exp 1 / θ)) ^ α ≠ 0 :=
          mul_ne_zero hθ_pos.ne' (Real.rpow_pos_of_pos (by linarith) α).ne'
        have hdiv_ne : Real.exp 1 / θ ≠ 0 := div_ne_zero (Real.exp_pos 1).ne' hθ_pos.ne'
        have hlog_ne : Real.log (Real.exp 1 / θ) ≠ 0 := by linarith
        refine ContinuousAt.continuousWithinAt ?_
        have hdiv_c : ContinuousAt (fun x : ℝ ↦ Real.exp 1 / x) θ :=
          continuousAt_const.div continuousAt_id hθ_pos.ne'
        exact (continuousAt_id.mul
          ((hdiv_c.log hdiv_ne).rpow_const (Or.inl hlog_ne))).inv₀ hden_ne
      have hint_ind : Integrable (fun θ : ℝ ↦
          if θ ∈ Ioc (1 - r) 1 then
            (c / (2 * (2 : ℝ) ^ α)) * (θ * (Real.log (Real.exp 1 / θ)) ^ α)⁻¹
          else 0) (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) := by
        have h1 : IntegrableOn (fun θ : ℝ ↦
            (c / (2 * (2 : ℝ) ^ α)) * (θ * (Real.log (Real.exp 1 / θ)) ^ α)⁻¹)
            (Ioc (1 - r) 1) volume :=
          ((hcont_inv.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self).const_mul _
        have h2 : Integrable (Set.indicator (Ioc (1 - r) 1) (fun θ : ℝ ↦
            (c / (2 * (2 : ℝ) ^ α)) * (θ * (Real.log (Real.exp 1 / θ)) ^ α)⁻¹))
            (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
          ((integrable_indicator_iff measurableSet_Ioc).mpr h1).integrableOn
        exact h2.congr (Eventually.of_forall fun θ ↦ by simp [Set.indicator])
      have hint_Φ : Integrable Φ (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)).sub hint_ind
      have hG_int_res : Integrable (fun θ : ℝ ↦ Real.log ‖G (circleMap 0 r θ)‖)
          (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mp hint_G
      have hmono_int := MeasureTheory.integral_mono_ae hG_int_res hint_Φ hΦ_ae
      have hca_eq : Real.circleAverage (fun w : ℂ ↦ Real.log ‖G w‖) 0 r =
          (2 * Real.pi)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), Real.log ‖G (circleMap 0 r θ)‖ := by
        rw [Real.circleAverage_def, smul_eq_mul,
          intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      have hΦ_eval : (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), Φ θ) =
          (2 * Real.pi) * Real.log M -
            (c / (2 * (2 : ℝ) ^ α)) *
              ∫ θ in (1 - r)..1, (θ * (Real.log (Real.exp 1 / θ)) ^ α)⁻¹ := by
        dsimp only [Φ]
        rw [MeasureTheory.integral_sub (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hint_ind,
          setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by positivity), sub_zero]
        congr 1
        have hind_eq : (fun θ : ℝ ↦
            if θ ∈ Ioc (1 - r) 1 then
              (c / (2 * (2 : ℝ) ^ α)) * (θ * (Real.log (Real.exp 1 / θ)) ^ α)⁻¹
            else 0) = Set.indicator (Ioc (1 - r) 1) (fun θ : ℝ ↦
              (c / (2 * (2 : ℝ) ^ α)) * (θ * (Real.log (Real.exp 1 / θ)) ^ α)⁻¹) := by
          ext θ; simp [Set.indicator]
        rw [hind_eq, MeasureTheory.integral_indicator measurableSet_Ioc,
          Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hIoc_sub,
          MeasureTheory.integral_const_mul,
          ← intervalIntegral.integral_of_le (by linarith : 1 - r ≤ 1)]
      have hftc : (∫ θ in (1 - r)..1, (θ * (Real.log (Real.exp 1 / θ)) ^ α)⁻¹) =
          (1 - α)⁻¹ * ((Real.log (Real.exp 1 / (1 - r))) ^ (1 - α) - 1) := by
        let F : ℝ → ℝ := fun θ ↦ -(1 - α)⁻¹ * (Real.log (Real.exp 1 / θ)) ^ (1 - α)
        have hF_deriv : ∀ θ ∈ Set.uIcc (1 - r) 1,
            HasDerivAt F ((θ * (Real.log (Real.exp 1 / θ)) ^ α)⁻¹) θ := by
          intro θ hθ
          rw [Set.uIcc_of_le (by linarith)] at hθ
          have hθ_pos : 0 < θ := by linarith [hθ.1]
          have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 / θ) := by
            have h1 : Real.exp 1 ≤ Real.exp 1 / θ := by
              rw [le_div_iff₀ hθ_pos]; nlinarith [hθ.2, Real.exp_pos 1]
            simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
          have hlog_pos : 0 < Real.log (Real.exp 1 / θ) := by linarith
          have hdiv_d : HasDerivAt (fun x : ℝ ↦ Real.exp 1 / x) (-(Real.exp 1) / θ ^ 2) θ := by
            have := (hasDerivAt_const θ (Real.exp 1)).fun_div (hasDerivAt_id θ) hθ_pos.ne'
            simpa using this
          have hlog_d : HasDerivAt (fun x : ℝ ↦ Real.log (Real.exp 1 / x)) (-θ⁻¹) θ := by
            have := hdiv_d.log (by positivity)
            convert this using 1
            have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
            field_simp [hθ_pos.ne', he_ne]
          have hrpow_d : HasDerivAt (fun x : ℝ ↦ (Real.log (Real.exp 1 / x)) ^ (1 - α))
              ((1 - α) * (Real.log (Real.exp 1 / θ)) ^ (-α) * (-θ⁻¹)) θ := by
            have := hlog_d.rpow_const (p := 1 - α) (Or.inl hlog_pos.ne')
            have hexp : 1 - α - 1 = -α := by ring
            rw [hexp] at this
            exact this.congr_deriv (by ring)
          have hFd := hrpow_d.const_mul (-(1 - α)⁻¹)
          convert hFd using 1
          rw [Real.rpow_neg hlog_pos.le, mul_inv]
          have h1α : 1 - α ≠ 0 := by linarith [hα.2]
          field_simp [h1α]
        have hint_1 := hcont_inv.intervalIntegrable_of_Icc (μ := volume) (by linarith : 1 - r ≤ 1)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_1]
        dsimp only [F]
        rw [div_one, Real.log_exp, Real.one_rpow]
        ring
      rw [hca_eq] at hj
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      have hstep := hj.trans (mul_le_mul_of_nonneg_left hmono_int (inv_nonneg.mpr h2pi_pos.le))
      rw [hΦ_eval, hftc] at hstep
      refine hstep.trans_eq ?_
      dsimp only [c']
      have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := h2pi_pos.ne'
      have h2α_ne : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two α).ne'
      field_simp [h2pi_ne, h2α_ne]
      ring
    -- Send `r → 1⁻` to contradict `log ‖G 0‖ ≤ log M - c' * (1 - α)⁻¹ * ((log(e/(1-r)))^(1-α) - 1)`
    let T : ℝ := max 2 (1 + (1 - α) * ((Real.log M - Real.log ‖G 0‖ + 1) / c'))
    have hT_ge2 : 2 ≤ T := le_max_left _ _
    have hT_ge_req : 1 + (1 - α) * ((Real.log M - Real.log ‖G 0‖ + 1) / c') ≤ T := le_max_right _ _
    have h1α_pos : 0 < 1 - α := by linarith [hα.2]
    let u : ℝ := max (4 * Real.exp 1 + 1) (Real.exp (T ^ (1 - α)⁻¹))
    have hu_gt4e : 4 * Real.exp 1 < u := by
      have : 4 * Real.exp 1 < 4 * Real.exp 1 + 1 := by linarith
      exact this.trans_le (le_max_left _ _)
    have hu_pos : 0 < u := lt_trans (by positivity) hu_gt4e
    have hu_ge_exp : Real.exp (T ^ (1 - α)⁻¹) ≤ u := le_max_right _ _
    let r : ℝ := 1 - Real.exp 1 / u
    have hr34 : 3 / 4 < r := by
      dsimp only [r]
      have h1 : Real.exp 1 / u < 1 / 4 := by
        rw [div_lt_div_iff₀ hu_pos (by norm_num)]
        linarith
      linarith
    have hr1 : r < 1 := by
      dsimp only [r]
      have : 0 < Real.exp 1 / u := div_pos (Real.exp_pos 1) hu_pos
      linarith
    have h1mr : 1 - r = Real.exp 1 / u := by dsimp only [r]; ring
    have he_div : Real.exp 1 / (1 - r) = u := by
      rw [h1mr, div_div_eq_mul_div, mul_div_cancel_left₀ _ (Real.exp_pos 1).ne']
    have hlog_ge : T ^ (1 - α)⁻¹ ≤ Real.log (Real.exp 1 / (1 - r)) := by
      rw [he_div]
      calc T ^ (1 - α)⁻¹ = Real.log (Real.exp (T ^ (1 - α)⁻¹)) := (Real.log_exp _).symm
        _ ≤ Real.log u := Real.log_le_log (Real.exp_pos _) hu_ge_exp
    have hrpow_ge : T ≤ (Real.log (Real.exp 1 / (1 - r))) ^ (1 - α) := by
      have hT_pos : 0 < T := by linarith
      have hpow_inv : (T ^ (1 - α)⁻¹) ^ (1 - α) = T := by
        rw [← Real.rpow_mul hT_pos.le, inv_mul_cancel₀ h1α_pos.ne', Real.rpow_one]
      calc T = (T ^ (1 - α)⁻¹) ^ (1 - α) := hpow_inv.symm
        _ ≤ (Real.log (Real.exp 1 / (1 - r))) ^ (1 - α) :=
          Real.rpow_le_rpow (by positivity) hlog_ge h1α_pos.le
    have hcontra := hbound_r r hr34 hr1
    have hterm_ge : Real.log M - Real.log ‖G 0‖ + 1 ≤
        c' * ((1 - α)⁻¹ * ((Real.log (Real.exp 1 / (1 - r))) ^ (1 - α) - 1)) := by
      have h1 : (1 - α) * ((Real.log M - Real.log ‖G 0‖ + 1) / c') ≤
          (Real.log (Real.exp 1 / (1 - r))) ^ (1 - α) - 1 := by linarith
      have h2 : (Real.log M - Real.log ‖G 0‖ + 1) / c' ≤
          (1 - α)⁻¹ * ((Real.log (Real.exp 1 / (1 - r))) ^ (1 - α) - 1) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr h1α_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ h1α_pos.ne', one_mul] at hmul
      have h3 := mul_le_mul_of_nonneg_left h2 hc'_pos.le
      rwa [mul_div_cancel₀ _ hc'_pos.ne'] at h3
    linarith
  -- Identity theorem: `H` vanishes on `(1, ∞) ⊂ ℂ`, hence identically on `ℂ`
  have hfreq : ∃ᶠ w in 𝓝[≠] (2 : ℂ), H w = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let w : ℂ := ((1 + δ + 1 : ℝ) : ℂ)
    have hw_ne : w ≠ (2 : ℂ) := by
      intro heq
      have hre := congrArg Complex.re heq
      simp only [w, Complex.ofReal_re, Complex.re_ofNat] at hre
      linarith
    have hw_mem : w ∈ ball (2 : ℂ) ε := by
      rw [mem_ball_iff_norm]
      have hsub : w - (2 : ℂ) = (δ : ℂ) := by
        dsimp only [w]; push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
      exact hδ_lt
    exact ⟨w, hball ⟨hw_mem, hw_ne⟩, hH_pos_real (1 + δ) (by linarith)⟩
  have hH_an : AnalyticOnNhd ℂ H Set.univ := fun z _ ↦
    hH.differentiableOn.analyticAt (isOpen_univ.mem_nhds (mem_univ z))
  intro z
  exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
    hH_an isPreconnected_univ (mem_univ (2 : ℂ)) hfreq (mem_univ z)

/-! ### 4. 1D Denjoy–Carleman quasianalyticity on `[0, 1]` -/

/-- If `h : ℝ → ℂ` is continuous on `[0, 1]`, vanishes at `0` and `1`, and has vanishing Laplace
transform on `ℂ`, then `h` vanishes identically on `[0, 1]`. -/
private lemma eq_zero_on_Icc_of_laplaceUnit_eq_zero {h : ℝ → ℂ}
    (hh : ContinuousOn h (Icc (0 : ℝ) 1)) (h0 : h 0 = 0) (h1 : h 1 = 0)
    (hlap : ∀ z : ℂ, laplaceUnit h z = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, h t = 0 := by
  let hExt : ℝ → ℂ := fun t ↦ h (max 0 (min 1 t))
  have hhExt_eq : ∀ t : ℝ, hExt t = Set.indicator (Icc (0 : ℝ) 1) h t := by
    intro t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht]
      dsimp only [hExt]
      rw [min_eq_right ht.2, max_eq_right ht.1]
    · rw [Set.indicator_of_notMem ht]
      dsimp only [hExt]
      simp only [mem_Icc, not_and_or, not_le] at ht
      rcases ht with hlt | hgt
      · rw [min_eq_right (by linarith), max_eq_left hlt.le, h0]
      · rw [min_eq_left hgt.le, max_eq_right zero_le_one, h1]
  have hhExt_cont : Continuous hExt :=
    hh.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      (fun t ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
  have hhExt_cs : HasCompactSupport hExt := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      fun t ht ↦ ?_
    by_contra hnot
    have hzero : hExt t = 0 := by
      rw [hhExt_eq, Set.indicator_of_notMem hnot]
    exact ht hzero
  have hhExt_int : Integrable hExt := hhExt_cont.integrable_of_hasCompactSupport hhExt_cs
  have hF_zero : 𝓕 hExt = 0 := by
    ext ξ
    rw [Real.fourier_real_eq_integral_exp_smul, Pi.zero_apply]
    have hfun : (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * v * ξ) * Complex.I) • hExt v) =
        Set.indicator (Icc (0 : ℝ) 1)
          (fun v : ℝ ↦ h v *
            Complex.exp (-(((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) * (v : ℂ))) := by
      ext v
      rw [hhExt_eq]
      by_cases hv : v ∈ Icc (0 : ℝ) 1
      · simp only [Set.indicator_of_mem hv, smul_eq_mul]
        rw [mul_comm]
        congr 2
        push_cast; ring
      · simp [Set.indicator_of_notMem hv]
    rw [hfun, MeasureTheory.integral_indicator measurableSet_Icc,
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact hlap (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)
  have hF_int : Integrable (𝓕 hExt) := by rw [hF_zero]; exact integrable_zero _ _ _
  have hinv := hhExt_cont.fourierInv_fourier_eq hhExt_int hF_int
  have hinv0 : 𝓕⁻ (0 : ℝ → ℂ) = 0 := by
    ext v
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq]
    simp
  rw [hF_zero, hinv0] at hinv
  intro t ht
  have hval := congrFun hinv t
  rw [hhExt_eq, Set.indicator_of_mem ht] at hval
  exact hval.symm

/-- Quarter-interval 1D Denjoy–Carleman vanishing for a jet `g : ℕ → ℝ → ℂ` on `[0, 1]`. -/
private lemma denjoyCarleman_jet_zero_on_quarter {g : ℕ → ℝ → ℂ} {α A B : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hA : 0 < A) (hB : 1 ≤ B)
    (hcont : ∀ k : ℕ, ContinuousOn (g k) (Icc (0 : ℝ) 1))
    (hderiv : ∀ k : ℕ, ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (g k) (g (k + 1) t) t)
    (h0 : ∀ k : ℕ, g k 0 = 0)
    (hbd : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, ‖g k t‖ ≤ qaWeight α A B k) :
    ∀ s ∈ Icc (0 : ℝ) (1 / 4), g 0 s = 0 := by
  let h := quadJet g
  have hh_cont : ∀ k : ℕ, ContinuousOn (h k) (Icc (0 : ℝ) 1) := continuousOn_quadJet hcont
  have hh_deriv : ∀ k : ℕ, ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (h k) (h (k + 1) t) t :=
    fun k _ ht ↦ hasDerivAt_quadJet hderiv k ht
  have hh_0 : ∀ k : ℕ, h k 0 = 0 := quadJet_eq_zero_at_zero h0
  have hh_1 : ∀ k : ℕ, h k 1 = 0 := quadJet_eq_zero_at_one h0
  have hh_bd : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, ‖h k t‖ ≤ qaWeight α A (6 * B) k :=
    fun k _ ht ↦ norm_quadJet_le hα.1.le hA hB hbd k ht
  have hlap_zero : ∀ z : ℂ, laplaceUnit (h 0) z = 0 :=
    eq_zero_of_entire_rightHalfPlane_decay (differentiable_laplaceUnit (hh_cont 0))
      hα (by positivity) (by have := Real.log_pos one_lt_two; positivity)
      (fun z hz ↦ norm_laplaceUnit_jet_le_exp hh_cont hh_deriv hα hA (by linarith) hh_0 hh_1
        hh_bd hz)
  have hh0_zero : ∀ t ∈ Icc (0 : ℝ) 1, h 0 t = 0 :=
    eq_zero_on_Icc_of_laplaceUnit_eq_zero (hh_cont 0) (hh_0 0) (hh_1 0) hlap_zero
  intro s hs
  let t : ℝ := (1 - Real.sqrt (1 - 4 * s)) / 2
  have h14s_nn : 0 ≤ 1 - 4 * s := by linarith [hs.2]
  have hsqrt_le1 : Real.sqrt (1 - 4 * s) ≤ 1 := by
    rw [Real.sqrt_le_one]; linarith [hs.1]
  have ht_mem : t ∈ Icc (0 : ℝ) 1 := by
    dsimp only [t]
    exact ⟨by linarith, by linarith [Real.sqrt_nonneg (1 - 4 * s)]⟩
  have ht_eq : t * (1 - t) = s := by
    have hsq : Real.sqrt (1 - 4 * s) ^ 2 = 1 - 4 * s := Real.sq_sqrt h14s_nn
    dsimp only [t]
    nlinarith
  have := hh0_zero t ht_mem
  rwa [show h 0 t = g 0 (t * (1 - t)) from quadJet_zero g t, ht_eq] at this

/-- Full-interval 1D Denjoy–Carleman vanishing for a jet `g : ℕ → ℝ → ℂ` on `[0, 1]`. -/
private lemma denjoyCarleman_jet_zero {g : ℕ → ℝ → ℂ} {α A B : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hA : 0 < A) (hB : 1 ≤ B)
    (hcont : ∀ k : ℕ, ContinuousOn (g k) (Icc (0 : ℝ) 1))
    (hderiv : ∀ k : ℕ, ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (g k) (g (k + 1) t) t)
    (h0 : ∀ k : ℕ, g k 0 = 0)
    (hbd : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, ‖g k t‖ ≤ qaWeight α A B k) :
    ∀ t ∈ Icc (0 : ℝ) 1, g 0 t = 0 := by
  have hstep : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (1 - (3 / 4 : ℝ) ^ n), g 0 t = 0 := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
      subst ht0; exact h0 0
    | succ n ih =>
      let a : ℝ := 1 - (3 / 4 : ℝ) ^ n
      let L : ℝ := (3 / 4 : ℝ) ^ n
      have hL_pos : 0 < L := by dsimp [L]; positivity
      have hL_le1 : L ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have ha_nn : 0 ≤ a := by dsimp [a]; linarith
      have ha_lt1 : a < 1 := by dsimp [a]; linarith
      have haL : a + L = 1 := by dsimp [a, L]; ring
      -- All jet entries vanish at `a`
      have hga : ∀ k : ℕ, g k a = 0 := by
        cases n with
        | zero =>
          intro k
          have ha0 : a = 0 := by simp [a]
          rw [ha0]; exact h0 k
        | succ m =>
          have ha_pos : 0 < a := by
            dsimp only [a]
            have hpow : (3 / 4 : ℝ) ^ (m + 1) < 1 :=
              pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero m)
            linarith
          have hIoo_zero : ∀ k : ℕ, ∀ s ∈ Ioo (0 : ℝ) a, g k s = 0 := by
            intro k
            induction k with
            | zero => exact fun s hs ↦ ih s ⟨hs.1.le, hs.2.le⟩
            | succ k ihk =>
              intro s hs
              have hnhds : Ioo (0 : ℝ) a ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
              have hev : g k =ᶠ[𝓝 s] fun _ ↦ (0 : ℂ) :=
                Filter.eventually_of_mem hnhds fun x hx ↦ ihk x hx
              have hd0 : HasDerivAt (g k) 0 s :=
                (hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq hev
              exact (hderiv k s ⟨hs.1, hs.2.trans ha_lt1⟩).unique hd0
          intro k
          have hcont_at : ContinuousWithinAt (g k) (Icc (0 : ℝ) 1) a :=
            hcont k a ⟨ha_nn, ha_lt1.le⟩
          have ha_cl : a ∈ closure (Ioo (0 : ℝ) a) := by
            rw [closure_Ioo ha_pos.ne]; exact right_mem_Icc.mpr ha_pos.le
          have hsub : Ioo (0 : ℝ) a ⊆ Icc (0 : ℝ) 1 :=
            fun x hx ↦ ⟨hx.1.le, (hx.2.trans ha_lt1).le⟩
          have htend : Tendsto (g k) (𝓝[Ioo (0 : ℝ) a] a) (𝓝 (g k a)) :=
            hcont_at.mono hsub
          have htend0 : Tendsto (g k) (𝓝[Ioo (0 : ℝ) a] a) (𝓝 0) :=
            tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦
              (hIoo_zero k x hx).symm)
          have : (𝓝[Ioo (0 : ℝ) a] a).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ha_cl
          exact tendsto_nhds_unique htend htend0
      -- Rescale jet onto `[a, 1]` via `gScaled k t = L ^ k * g k (a + L * t)`
      let gScaled : ℕ → ℝ → ℂ := fun k t ↦ (L : ℂ) ^ k * g k (a + L * t)
      have haff_maps : MapsTo (fun t : ℝ ↦ a + L * t) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
        fun t ht ↦ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      have haff_maps_Ioo : MapsTo (fun t : ℝ ↦ a + L * t) (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1) :=
        fun t ht ↦ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      have hgScaled_cont : ∀ k : ℕ, ContinuousOn (gScaled k) (Icc (0 : ℝ) 1) := fun k ↦
        continuousOn_const.mul
          ((hcont k).comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
            haff_maps)
      have hgScaled_deriv :
          ∀ k : ℕ, ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (gScaled k) (gScaled (k + 1) t) t := by
        intro k t ht
        have hlin : HasDerivAt (fun s : ℝ ↦ a + L * s) L t := by
          simpa using (hasDerivAt_const t a).fun_add ((hasDerivAt_id t).const_mul L)
        have hcomp := (hderiv k (a + L * t) (haff_maps_Ioo ht)).scomp t hlin
        have hmul := hcomp.const_mul ((L : ℂ) ^ k)
        exact (hmul.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by
          dsimp only [gScaled]
          rw [pow_succ, Complex.real_smul]
          ring)
      have hgScaled_0 : ∀ k : ℕ, gScaled k 0 = 0 := fun k ↦ by
        simp [gScaled, hga k]
      have hgScaled_bd : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, ‖gScaled k t‖ ≤ qaWeight α A B k := by
        intro k t ht
        dsimp only [gScaled]
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL_pos]
        have hpow_le : L ^ k ≤ 1 := pow_le_one₀ hL_pos.le hL_le1
        have hg_le := hbd k (a + L * t) (haff_maps ht)
        calc L ^ k * ‖g k (a + L * t)‖
            ≤ 1 * qaWeight α A B k :=
              mul_le_mul hpow_le hg_le (norm_nonneg _) zero_le_one
          _ = qaWeight α A B k := one_mul _
      have hq := denjoyCarleman_jet_zero_on_quarter hα hA hB hgScaled_cont hgScaled_deriv
        hgScaled_0 hgScaled_bd
      intro t ht
      by_cases hta : t ≤ a
      · exact ih t ⟨ht.1, hta⟩
      · push Not at hta
        let s : ℝ := (t - a) / L
        have hs_mem : s ∈ Icc (0 : ℝ) (1 / 4) := by
          refine ⟨div_nonneg (by linarith) hL_pos.le, ?_⟩
          rw [div_le_iff₀ hL_pos]
          have hpow_succ : (3 / 4 : ℝ) ^ (n + 1) = (3 / 4 : ℝ) * L := by
            dsimp only [L]; rw [pow_succ']
          have ht2 := ht.2
          dsimp only [a] at hta ⊢
          linarith
        have hts : a + L * s = t := by
          dsimp only [s]; field_simp [hL_pos.ne']; ring
        have := hq s hs_mem
        simpa [gScaled, hts] using this
  -- Pass from `[0, 1 - (3/4)^n]` for all `n` to `[0, 1]`
  have hIco : ∀ t ∈ Ico (0 : ℝ) 1, g 0 t = 0 := by
    intro t ht
    have htend : Tendsto (fun n : ℕ ↦ (3 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlt : ∀ᶠ n in atTop, (3 / 4 : ℝ) ^ n < 1 - t :=
      htend.eventually (gt_mem_nhds (by linarith [ht.2]))
    obtain ⟨n, hn⟩ := hlt.exists
    exact hstep n t ⟨ht.1, by linarith⟩
  intro t ht
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have h1_cl : (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) := by
      rw [closure_Ico zero_ne_one]; exact right_mem_Icc.mpr zero_le_one
    have htend : Tendsto (g 0) (𝓝[Ico (0 : ℝ) 1] 1) (𝓝 (g 0 1)) :=
      (hcont 0 1 ⟨zero_le_one, le_rfl⟩).mono Ico_subset_Icc_self
    have htend0 : Tendsto (g 0) (𝓝[Ico (0 : ℝ) 1] 1) (𝓝 0) :=
      tendsto_const_nhds.congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ (hIco x hx).symm)
    have : (𝓝[Ico (0 : ℝ) 1] (1 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h1_cl
    exact tendsto_nhds_unique htend htend0
  · exact hIco t ⟨ht.1, hlt⟩

/-- **1D Denjoy–Carleman quasianalyticity** for `qaWeight α A B k` (`α ∈ (0, 1)`):
a smooth function `f : ℝ → ℂ` whose derivatives all vanish at `0` and obey
`‖iteratedDeriv k f t‖ ≤ qaWeight α A B k` on `[0, 1]` must vanish identically on `[0, 1]`. -/
theorem denjoyCarleman_zero_of_iteratedDeriv_zero {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {α A B : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hA : 0 < A) (hB : 1 ≤ B)
    (h0 : ∀ k : ℕ, iteratedDeriv k f 0 = 0)
    (hbd : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv k f t‖ ≤ qaWeight α A B k) :
    ∀ t ∈ Icc (0 : ℝ) 1, f t = 0 := by
  have h := denjoyCarleman_jet_zero (g := fun k ↦ iteratedDeriv k f) hα hA hB
    (fun k ↦ (hf.continuous_iteratedDeriv k (by simp)).continuousOn)
    (fun k t _ ↦ by
      rw [iteratedDeriv_succ]
      exact (hf.differentiable_iteratedDeriv k
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) t).hasDerivAt)
    h0 hbd
  simpa using h

/-- Corollary of `denjoyCarleman_zero_of_iteratedDeriv_zero` when `f` vanishes on `[0, δ]`
for some `δ > 0`. -/
theorem denjoyCarleman_zero_of_eq_zero_on_Icc {f : ℝ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {α A B δ : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hA : 0 < A) (hB : 1 ≤ B) (hδ : 0 < δ)
    (hvan : ∀ t ∈ Icc (0 : ℝ) δ, f t = 0)
    (hbd : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedDeriv k f t‖ ≤ qaWeight α A B k) :
    ∀ t ∈ Icc (0 : ℝ) 1, f t = 0 := by
  have h0 : ∀ k : ℕ, iteratedDeriv k f 0 = 0 := by
    have hIoo : ∀ k : ℕ, ∀ t ∈ Ioo (0 : ℝ) δ, iteratedDeriv k f t = 0 := by
      intro k
      induction k with
      | zero => exact fun t ht ↦ hvan t ⟨ht.1.le, ht.2.le⟩
      | succ k ih =>
        intro t ht
        rw [iteratedDeriv_succ]
        have hev : iteratedDeriv k f =ᶠ[𝓝 t] fun _ ↦ (0 : ℂ) :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun x hx ↦ ih x hx
        exact ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hev).deriv
    intro k
    have h0_cl : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) δ) := by
      rw [closure_Ioo hδ.ne]; exact left_mem_Icc.mpr hδ.le
    have htend : Tendsto (iteratedDeriv k f) (𝓝[Ioo (0 : ℝ) δ] 0) (𝓝 (iteratedDeriv k f 0)) :=
      (hf.continuous_iteratedDeriv k (by simp)).continuousAt.continuousWithinAt
    have htend0 : Tendsto (iteratedDeriv k f) (𝓝[Ioo (0 : ℝ) δ] 0) (𝓝 0) :=
      tendsto_const_nhds.congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ (hIoo k x hx).symm)
    have : (𝓝[Ioo (0 : ℝ) δ] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h0_cl
    exact tendsto_nhds_unique htend htend0
  exact denjoyCarleman_zero_of_iteratedDeriv_zero hf hα hA hB h0 hbd

/-! ### 5. Higher-dimensional partial derivatives and cube-to-ball unique continuation -/

/-- The coordinate partial derivative `∂_{σ 0} ⋯ ∂_{σ (k-1)} u x` evaluated via `iteratedFDeriv`. -/
noncomputable def iteratedPartial {k : ℕ} (σ : Fin k → Fin d) (u : ℝᵈ → ℂ) (x : ℝᵈ) : ℂ :=
  iteratedFDeriv ℝ k u x (fun j ↦ EuclideanSpace.single (σ j) (1 : ℝ))

lemma iteratedPartial_zero (σ : Fin 0 → Fin d) (u : ℝᵈ → ℂ) (x : ℝᵈ) :
    iteratedPartial σ u x = u x := by
  simp [iteratedPartial]

lemma continuous_iteratedPartial {k : ℕ} (σ : Fin k → Fin d) {u : ℝᵈ → ℂ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    Continuous (iteratedPartial σ u) := by
  unfold iteratedPartial
  have h1 : Continuous (iteratedFDeriv ℝ k u) :=
    hu.continuous_iteratedFDeriv (by simp)
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝᵈ) ℂ
    (fun j ↦ EuclideanSpace.single (σ j) (1 : ℝ))).continuous.comp h1

/-- Directional derivative along an affine ray `s ↦ x₀ + s • v` equals the diagonal of
`iteratedFDeriv`. -/
private lemma iteratedDeriv_ray_eq_iteratedFDeriv {u : ℝᵈ → ℂ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (x₀ v : ℝᵈ) (k : ℕ) :
    ∀ t : ℝ, iteratedDeriv k (fun s : ℝ ↦ u (x₀ + s • v)) t =
      iteratedFDeriv ℝ k u (x₀ + t • v) (fun _ ↦ v) := by
  induction k with
  | zero =>
    intro t
    simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | succ k ih =>
    intro t
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun s : ℝ ↦ u (x₀ + s • v)) =
        fun s ↦ iteratedFDeriv ℝ k u (x₀ + s • v) (fun _ ↦ v) := funext ih
    rw [hfun]
    have hlin : HasDerivAt (fun s : ℝ ↦ x₀ + s • v) v t := by
      simpa using (hasDerivAt_const t x₀).fun_add ((hasDerivAt_id t).smul_const v)
    have hfd : HasFDerivAt (iteratedFDeriv ℝ k u)
        (fderiv ℝ (iteratedFDeriv ℝ k u) (x₀ + t • v)) (x₀ + t • v) :=
      ((hu.iteratedFDeriv_right (m := 1) (by simp)).differentiable (by norm_num) _).hasFDerivAt
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ℝᵈ) ℂ →L[ℝ] ℂ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝᵈ) ℂ (fun _ ↦ v)
    have hfd1 : HasDerivAt (fun s : ℝ ↦ iteratedFDeriv ℝ k u (x₀ + s • v))
        (fderiv ℝ (iteratedFDeriv ℝ k u) (x₀ + t • v) v) t :=
      hfd.comp_hasDerivAt t hlin
    have hcomp : HasDerivAt (fun s : ℝ ↦ ev (iteratedFDeriv ℝ k u (x₀ + s • v)))
        (ev (fderiv ℝ (iteratedFDeriv ℝ k u) (x₀ + t • v) v)) t :=
      ev.hasFDerivAt.comp_hasDerivAt t hfd1
    change deriv (fun s : ℝ ↦ ev (iteratedFDeriv ℝ k u (x₀ + s • v))) t = _
    rw [hcomp.deriv]
    dsimp only [ev, ContinuousMultilinearMap.apply_apply]
    have hsucc := iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := u) (n := k) (x := x₀ + t • v)
      (m := fun _ : Fin (k + 1) ↦ v)
    have htail : Fin.tail (fun _ : Fin (k + 1) ↦ v) = fun _ : Fin k ↦ v := rfl
    rw [htail] at hsucc
    exact hsucc.symm

/-- Basis expansion of `iteratedDeriv k` along a ray in terms of `iteratedPartial`. -/
lemma iteratedDeriv_ray_eq_sum_iteratedPartial {u : ℝᵈ → ℂ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (x₀ v : ℝᵈ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ u (x₀ + s • v)) t =
      ∑ σ : Fin k → Fin d, (∏ j : Fin k, (v.ofLp (σ j) : ℂ)) *
        iteratedPartial σ u (x₀ + t • v) := by
  rw [iteratedDeriv_ray_eq_iteratedFDeriv hu x₀ v k t]
  have hv_eq : v = ∑ i : Fin d, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [WithLp.ofLp_sum, EuclideanSpace.single, Pi.single_apply]
  have hfun_eq : (fun _ : Fin k ↦ v) =
      (fun _ : Fin k ↦ ∑ i : Fin d, v.ofLp i • EuclideanSpace.single i (1 : ℝ)) :=
    funext fun _ ↦ hv_eq
  rw [hfun_eq]
  change (iteratedFDeriv ℝ k u (x₀ + t • v)).toMultilinearMap
      (fun _ : Fin k ↦ ∑ i : Fin d, v.ofLp i • EuclideanSpace.single i (1 : ℝ)) = _
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [MultilinearMap.map_smul_univ, Complex.real_smul]
  simp [iteratedPartial]

/-- Lipschitz bound on `cube 0 1` for `iteratedPartial σ u` from order-`(k + 1)` bounds. -/
private lemma norm_iteratedPartial_sub_le {u : ℝᵈ → ℂ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    {k : ℕ} (σ : Fin k → Fin d) {M : ℝ} (_hM : 0 ≤ M)
    (hbd : ∀ τ : Fin (k + 1) → Fin d, ∀ z ∈ (cube (0 : ℝ) 1 : Set ℝᵈ),
      ‖iteratedPartial τ u z‖ ≤ M)
    {x y : ℝᵈ} (hx : x ∈ (cube (0 : ℝ) 1 : Set ℝᵈ)) (hy : y ∈ (cube (0 : ℝ) 1 : Set ℝᵈ)) :
    ‖iteratedPartial σ u y - iteratedPartial σ u x‖ ≤ (d : ℝ) * M * ‖y - x‖ := by
  let v : ℝᵈ := y - x
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ℝᵈ) ℂ →L[ℝ] ℂ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝᵈ) ℂ
      (fun j ↦ EuclideanSpace.single (σ j) (1 : ℝ))
  let g : ℝ → ℂ := fun s ↦ iteratedPartial σ u (x + s • v)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g
      (∑ i : Fin d, (v.ofLp i : ℂ) * iteratedPartial (Fin.cons i σ) u (x + s • v)) s := by
    intro s
    have hlin : HasDerivAt (fun r : ℝ ↦ x + r • v) v s := by
      simpa using (hasDerivAt_const s x).fun_add ((hasDerivAt_id s).smul_const v)
    have hfd : HasFDerivAt (iteratedFDeriv ℝ k u)
        (fderiv ℝ (iteratedFDeriv ℝ k u) (x + s • v)) (x + s • v) :=
      ((hu.iteratedFDeriv_right (m := 1) (by simp)).differentiable (by norm_num) _).hasFDerivAt
    have hfd1 : HasDerivAt (fun r : ℝ ↦ iteratedFDeriv ℝ k u (x + r • v))
        (fderiv ℝ (iteratedFDeriv ℝ k u) (x + s • v) v) s :=
      hfd.comp_hasDerivAt s hlin
    have hcomp : HasDerivAt g
        (ev (fderiv ℝ (iteratedFDeriv ℝ k u) (x + s • v) v)) s :=
      ev.hasFDerivAt.comp_hasDerivAt s hfd1
    convert hcomp using 1
    dsimp only [ev, ContinuousMultilinearMap.apply_apply]
    have hsucc := iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := u) (n := k) (x := x + s • v)
      (m := Fin.cons v (fun j ↦ EuclideanSpace.single (σ j) (1 : ℝ)))
    simp only [Fin.cons_zero, Fin.tail_cons] at hsucc
    rw [← hsucc]
    have hv_eq : v = ∑ i : Fin d, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [WithLp.ofLp_sum, EuclideanSpace.single, Pi.single_apply]
    let m0 : Fin (k + 1) → ℝᵈ :=
      Fin.cons v (fun j ↦ EuclideanSpace.single (σ j) (1 : ℝ))
    have hupd : m0 = Function.update m0 0
        (∑ i : Fin d, v.ofLp i • EuclideanSpace.single i (1 : ℝ)) := by
      funext j
      refine Fin.cases ?_ ?_ j
      · dsimp only [m0]
        rw [Function.update_self, Fin.cons_zero]
        exact hv_eq
      · intro j'
        dsimp only [m0]
        rw [Function.update_of_ne (Fin.succ_ne_zero j')]
    change _ = (iteratedFDeriv ℝ (k + 1) u (x + s • v)).toMultilinearMap m0
    rw [hupd, MultilinearMap.map_update_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MultilinearMap.map_update_smul, Complex.real_smul]
    congr 1
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (s := Icc (0 : ℝ) 1)
    (C := (d : ℝ) * M * ‖v‖)
    (fun s _ ↦ (hg_deriv s).differentiableAt)
    (fun s hs ↦ by
      rw [(hg_deriv s).deriv]
      have hz_mem : x + s • v ∈ (cube (0 : ℝ) 1 : Set ℝᵈ) := by
        intro i _
        have hxi : (0 : ℝ) ≤ x.ofLp i ∧ x.ofLp i ≤ 1 := hx i (mem_univ i)
        have hyi : (0 : ℝ) ≤ y.ofLp i ∧ y.ofLp i ≤ 1 := hy i (mem_univ i)
        change (0 : ℝ) ≤ (x + s • v).ofLp i ∧ (x + s • v).ofLp i ≤ 1
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hv_i : v.ofLp i = y.ofLp i - x.ofLp i := rfl
        rw [hv_i]
        constructor <;> nlinarith [hs.1, hs.2, hxi.1, hxi.2, hyi.1, hyi.2]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)),
          ‖(v.ofLp i : ℂ) * iteratedPartial (Fin.cons i σ) u (x + s • v)‖ ≤ M * ‖v‖ := by
        intro i _
        rw [norm_mul, Complex.norm_real]
        have hvi : ‖v.ofLp i‖ ≤ ‖v‖ := PiLp.norm_apply_le v i
        have hpi : ‖iteratedPartial (Fin.cons i σ) u (x + s • v)‖ ≤ M :=
          hbd (Fin.cons i σ) (x + s • v) hz_mem
        calc ‖v.ofLp i‖ * ‖iteratedPartial (Fin.cons i σ) u (x + s • v)‖
            ≤ ‖v‖ * M := mul_le_mul hvi hpi (norm_nonneg _) (norm_nonneg _)
          _ = M * ‖v‖ := mul_comm _ _
      calc ∑ i : Fin d, ‖(v.ofLp i : ℂ) * iteratedPartial (Fin.cons i σ) u (x + s • v)‖
          ≤ ∑ _i : Fin d, M * ‖v‖ := Finset.sum_le_sum hterm
        _ = (d : ℝ) * M * ‖v‖ := by simp [mul_assoc])
    (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hg1 : g 1 = iteratedPartial σ u y := by simp [g, v]
  have hg0 : g 0 = iteratedPartial σ u x := by simp [g]
  simpa [hg1, hg0, v] using hmv

/-- **Higher-dimensional quasianalytic cube-to-ball quantitative unique continuation:**
for every `d : ℕ`, `α ∈ (0, 1)`, `w > 0`, `A > 0`, and `B ≥ 1`, there exists `δ > 0` such that
every smooth `u : ℝᵈ → ℂ` with `‖iteratedPartial σ u x‖ ≤ qaWeight α A B k` on `[0, 1]^d` and
`∫_{[0, 1]^d} ‖u‖² ≥ 1` satisfies `∫_{closedBall x₀ w} ‖u‖² ≥ δ` for every ball
`closedBall x₀ w ⊆ [0, 1]^d`. -/
theorem quasianalytic_cube_ball_lower_bound {α w A B : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hw : 0 < w) (hA : 0 < A) (hB : 1 ≤ B) :
    ∃ δ > 0, ∀ (u : ℝᵈ → ℂ) (x₀ : ℝᵈ),
      ContDiff ℝ (⊤ : ℕ∞) u →
      (∀ (k : ℕ) (σ : Fin k → Fin d) (x : ℝᵈ), x ∈ (cube (0 : ℝ) 1 : Set ℝᵈ) →
        ‖iteratedPartial σ u x‖ ≤ qaWeight α A B k) →
      1 ≤ ∫ x in (cube (0 : ℝ) 1 : Set ℝᵈ), ‖u x‖ ^ 2 →
      closedBall x₀ w ⊆ (cube (0 : ℝ) 1 : Set ℝᵈ) →
      δ ≤ ∫ x in closedBall x₀ w, ‖u x‖ ^ 2 := by
  classical
  -- Degenerate `d = 0` case: `closedBall x₀ w = cube 0 1 = univ`
  rcases eq_or_ne d 0 with rfl | hd
  · refine ⟨1, zero_lt_one, fun u x₀ _ _ hL2 _ ↦ ?_⟩
    have heq : closedBall x₀ w = (cube (0 : ℝ) 1 : Set (EuclideanSpace ℝ (Fin 0))) := by
      ext z
      have hz0 : z = x₀ := Subsingleton.elim z x₀
      subst hz0
      simp only [mem_closedBall_self hw.le, true_iff]
      intro i _; exact Fin.elim0 i
    rwa [heq]
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  -- Proof by contradiction via compactness + 1D Denjoy–Carleman along rays
  by_contra hno
  push Not at hno
  choose u x hu hbd hL2 hball hsmall using fun n : ℕ ↦
    hno ((n + 1 : ℝ)⁻¹) (by positivity)
  let K : Set ℝᵈ := cube (0 : ℝ) 1
  have hK_cpt : IsCompact K := by
    have heq : K =
        (EuclideanSpace.equiv (Fin d) ℝ).symm '' Set.univ.pi fun _ : Fin d ↦ Icc (0 : ℝ) 1 := by
      ext z
      simp only [K, cube, Set.mem_preimage, Set.mem_image]
      constructor
      · intro hz
        exact ⟨EuclideanSpace.equiv (Fin d) ℝ z, hz, by simp⟩
      · rintro ⟨w', hw', rfl⟩
        rw [(EuclideanSpace.equiv (Fin d) ℝ).apply_symm_apply]
        exact hw'
    rw [heq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous
  have hK_meas : MeasurableSet K := hK_cpt.measurableSet
  have hK_fin : volume K ≠ ⊤ := hK_cpt.measure_lt_top.ne
  -- Countable dense subset `D ⊆ K`
  obtain ⟨D, hD_ct, hD_dense⟩ := TopologicalSpace.exists_countable_dense K
  have : Countable D := hD_ct.to_subtype
  let Idx := (Σ k : ℕ, (Fin k → Fin d)) × D
  -- Subsequence along which `x_n → x_*` and every `iteratedPartial σ u_n` converges on `D`
  let S : Set (ℝᵈ × (Idx → ℂ)) :=
    K ×ˢ Set.univ.pi fun p : Idx ↦ closedBall (0 : ℂ) (qaWeight α A B p.1.1)
  have hS_cpt : IsCompact S :=
    hK_cpt.prod (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _)
  let seq : ℕ → ℝᵈ × (Idx → ℂ) :=
    fun n ↦ (x n, fun p ↦ iteratedPartial p.1.2 (u n) p.2.1.1)
  have hseq_mem : ∀ n : ℕ, seq n ∈ S := by
    intro n
    refine ⟨hball n (mem_closedBall_self hw.le), fun p _ ↦ ?_⟩
    rw [mem_closedBall_zero_iff]
    exact hbd n p.1.1 p.1.2 p.2.1.1 p.2.1.2
  obtain ⟨⟨xStar, valStar⟩, ⟨hxStar_K, _⟩, φ, hφ_mono, hφ_lim⟩ :=
    hS_cpt.tendsto_subseq hseq_mem
  have hx_lim : Tendsto (fun m ↦ x (φ m)) atTop (𝓝 xStar) :=
    (continuous_fst.tendsto _).comp hφ_lim
  have hD_lim : ∀ (k : ℕ) (σ : Fin k → Fin d) (q : D),
      Tendsto (fun m ↦ iteratedPartial σ (u (φ m)) q.1.1) atTop (𝓝 (valStar (⟨k, σ⟩, q))) := by
    intro k σ q
    exact ((continuous_apply (⟨k, σ⟩, q)).comp continuous_snd |>.tendsto _).comp hφ_lim
  -- Uniform Cauchy on `K` for every `(k, σ)` via uniform Lipschitz + finite cover from dense `D`
  have hUnifCauchy : ∀ (k : ℕ) (σ : Fin k → Fin d) (ε : ℝ), 0 < ε →
      ∃ N : ℕ, ∀ m₁ ≥ N, ∀ m₂ ≥ N, ∀ z ∈ K,
        ‖iteratedPartial σ (u (φ m₁)) z - iteratedPartial σ (u (φ m₂)) z‖ < ε := by
    intro k σ ε hε
    let L : ℝ := (d : ℝ) * qaWeight α A B (k + 1)
    have hL_nn : 0 ≤ L :=
      mul_nonneg (Nat.cast_nonneg d) (qaWeight_pos hα.1.le hA (by linarith) (k + 1)).le
    let r : ℝ := ε / (4 * (L + 1))
    have hr_pos : 0 < r := by positivity
    have hcov : K ⊆ ⋃ q : D, ball q.1.1 r := by
      intro z hz
      have hopen : IsOpen {y : K | dist y ⟨z, hz⟩ < r} :=
        isOpen_lt (continuous_id.dist continuous_const) continuous_const
      have hne : ({y : K | dist y ⟨z, hz⟩ < r}).Nonempty := ⟨⟨z, hz⟩, by simpa using hr_pos⟩
      obtain ⟨y, hy_dist, hy_D⟩ := hD_dense.inter_open_nonempty _ hopen hne
      refine mem_iUnion.mpr ⟨⟨y, hy_D⟩, ?_⟩
      rw [mem_ball, dist_comm]
      exact hy_dist
    obtain ⟨F, hF⟩ := hK_cpt.elim_finite_subcover (fun q : D ↦ ball q.1.1 r)
      (fun _ ↦ isOpen_ball) hcov
    have hq_cauchy : ∀ q ∈ F, ∃ Nq : ℕ, ∀ m₁ ≥ Nq, ∀ m₂ ≥ Nq,
        ‖iteratedPartial σ (u (φ m₁)) q.1.1 - iteratedPartial σ (u (φ m₂)) q.1.1‖ < ε / 2 := by
      intro q _
      have hc := (hD_lim k σ q).cauchySeq
      rw [Metric.cauchySeq_iff] at hc
      obtain ⟨Nq, hNq⟩ := hc (ε / 2) (by positivity)
      exact ⟨Nq, fun m₁ hm₁ m₂ hm₂ ↦ by simpa [dist_eq_norm] using hNq m₁ hm₁ m₂ hm₂⟩
    choose Nq hNq using hq_cauchy
    let N : ℕ := F.sup (fun q ↦ if hq : q ∈ F then Nq q hq else 0)
    refine ⟨N, fun m₁ hm₁ m₂ hm₂ z hz ↦ ?_⟩
    obtain ⟨q, hqF, hzq⟩ := mem_iUnion₂.mp (hF hz)
    have hNq_le : Nq q hqF ≤ N := by
      have := Finset.le_sup (f := fun q' ↦ if hq' : q' ∈ F then Nq q' hq' else 0) hqF
      simpa [hqF] using this
    have hq_dist : ‖iteratedPartial σ (u (φ m₁)) q.1.1 - iteratedPartial σ (u (φ m₂)) q.1.1‖ <
        ε / 2 := hNq q hqF m₁ (hNq_le.trans hm₁) m₂ (hNq_le.trans hm₂)
    have hzq_norm : ‖z - q.1.1‖ < r := mem_ball_iff_norm.mp hzq
    have hlip1 : ‖iteratedPartial σ (u (φ m₁)) z - iteratedPartial σ (u (φ m₁)) q.1.1‖ ≤
        L * ‖z - q.1.1‖ :=
      norm_iteratedPartial_sub_le (hu (φ m₁)) σ
        (qaWeight_pos hα.1.le hA (by linarith) (k + 1)).le
        (fun τ z' hz' ↦ hbd (φ m₁) (k + 1) τ z' hz') q.1.2 hz
    have hlip2 : ‖iteratedPartial σ (u (φ m₂)) z - iteratedPartial σ (u (φ m₂)) q.1.1‖ ≤
        L * ‖z - q.1.1‖ :=
      norm_iteratedPartial_sub_le (hu (φ m₂)) σ
        (qaWeight_pos hα.1.le hA (by linarith) (k + 1)).le
        (fun τ z' hz' ↦ hbd (φ m₂) (k + 1) τ z' hz') q.1.2 hz
    have hLr : L * ‖z - q.1.1‖ < ε / 4 := by
      have h1 : L * ‖z - q.1.1‖ ≤ (L + 1) * ‖z - q.1.1‖ := by nlinarith [norm_nonneg (z - q.1.1)]
      have h2 : (L + 1) * ‖z - q.1.1‖ < (L + 1) * r :=
        mul_lt_mul_of_pos_left hzq_norm (by linarith)
      have h3 : (L + 1) * r = ε / 4 := by dsimp only [r]; field_simp [show L + 1 ≠ 0 by linarith]
      linarith
    have htri : iteratedPartial σ (u (φ m₁)) z - iteratedPartial σ (u (φ m₂)) z =
        (iteratedPartial σ (u (φ m₁)) z - iteratedPartial σ (u (φ m₁)) q.1.1) +
        (iteratedPartial σ (u (φ m₁)) q.1.1 - iteratedPartial σ (u (φ m₂)) q.1.1) -
        (iteratedPartial σ (u (φ m₂)) z - iteratedPartial σ (u (φ m₂)) q.1.1) := by ring
    rw [htri]
    have h1 := norm_sub_le
      ((iteratedPartial σ (u (φ m₁)) z - iteratedPartial σ (u (φ m₁)) q.1.1) +
        (iteratedPartial σ (u (φ m₁)) q.1.1 - iteratedPartial σ (u (φ m₂)) q.1.1))
      (iteratedPartial σ (u (φ m₂)) z - iteratedPartial σ (u (φ m₂)) q.1.1)
    have h2 := norm_add_le
      (iteratedPartial σ (u (φ m₁)) z - iteratedPartial σ (u (φ m₁)) q.1.1)
      (iteratedPartial σ (u (φ m₁)) q.1.1 - iteratedPartial σ (u (φ m₂)) q.1.1)
    linarith
  -- Construct uniform limits `V k σ` on `K`
  have hex_lim : ∀ (k : ℕ) (σ : Fin k → Fin d) (z : ℝᵈ), z ∈ K →
      ∃ c : ℂ, Tendsto (fun m ↦ iteratedPartial σ (u (φ m)) z) atTop (𝓝 c) := by
    intro k σ z hz
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := hUnifCauchy k σ ε hε
    exact ⟨N, fun m₁ hm₁ m₂ hm₂ ↦ by simpa [dist_eq_norm] using hN m₁ hm₁ m₂ hm₂ z hz⟩
  let V : ∀ (k : ℕ), (Fin k → Fin d) → ℝᵈ → ℂ := fun k σ z ↦
    if hz : z ∈ K then Classical.choose (hex_lim k σ z hz) else 0
  have hV_lim : ∀ (k : ℕ) (σ : Fin k → Fin d) (z : ℝᵈ), z ∈ K →
      Tendsto (fun m ↦ iteratedPartial σ (u (φ m)) z) atTop (𝓝 (V k σ z)) := by
    intro k σ z hz
    simpa [V, hz] using Classical.choose_spec (hex_lim k σ z hz)
  have hV_unif : ∀ (k : ℕ) (σ : Fin k → Fin d) (ε : ℝ), 0 < ε →
      ∃ N : ℕ, ∀ m ≥ N, ∀ z ∈ K, ‖iteratedPartial σ (u (φ m)) z - V k σ z‖ ≤ ε := by
    intro k σ ε hε
    obtain ⟨N, hN⟩ := hUnifCauchy k σ ε hε
    refine ⟨N, fun m hm z hz ↦ ?_⟩
    have htend : Tendsto (fun m₂ ↦ ‖iteratedPartial σ (u (φ m)) z - iteratedPartial σ (u (φ m₂)) z‖)
        atTop (𝓝 ‖iteratedPartial σ (u (φ m)) z - V k σ z‖) :=
      ((tendsto_const_nhds.sub (hV_lim k σ z hz)).norm)
    exact le_of_tendsto htend
      (Filter.eventually_atTop.mpr ⟨N, fun m₂ hm₂ ↦ (hN m hm m₂ hm₂ z hz).le⟩)
  have hV_cont : ∀ (k : ℕ) (σ : Fin k → Fin d), ContinuousOn (V k σ) K := by
    intro k σ z₀ hz₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hV_unif k σ (ε / 3) (by positivity)
    have hcontN := (continuous_iteratedPartial σ (hu (φ N))).continuousAt (x := z₀)
    rw [Metric.continuousAt_iff] at hcontN
    obtain ⟨δ, hδ, hδ_bd⟩ := hcontN (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun z hz hdist ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 := hN N le_rfl z hz
    have h2 := hN N le_rfl z₀ hz₀
    have h3 : ‖iteratedPartial σ (u (φ N)) z - iteratedPartial σ (u (φ N)) z₀‖ < ε / 3 := by
      simpa [dist_eq_norm] using hδ_bd hdist
    have htri : V k σ z - V k σ z₀ =
        (V k σ z - iteratedPartial σ (u (φ N)) z) +
        (iteratedPartial σ (u (φ N)) z - iteratedPartial σ (u (φ N)) z₀) +
        (iteratedPartial σ (u (φ N)) z₀ - V k σ z₀) := by ring
    rw [htri]
    have hnorm1 := norm_add_le
      ((V k σ z - iteratedPartial σ (u (φ N)) z) +
        (iteratedPartial σ (u (φ N)) z - iteratedPartial σ (u (φ N)) z₀))
      (iteratedPartial σ (u (φ N)) z₀ - V k σ z₀)
    have hnorm2 := norm_add_le
      (V k σ z - iteratedPartial σ (u (φ N)) z)
      (iteratedPartial σ (u (φ N)) z - iteratedPartial σ (u (φ N)) z₀)
    rw [norm_sub_rev (V k σ z)] at hnorm2
    linarith
  have hV_bd : ∀ (k : ℕ) (σ : Fin k → Fin d) (z : ℝᵈ), z ∈ K →
      ‖V k σ z‖ ≤ qaWeight α A B k := by
    intro k σ z hz
    exact le_of_tendsto (hV_lim k σ z hz).norm
      (Eventually.of_forall fun m ↦ hbd (φ m) k σ z hz)
  -- `U := V 0 Fin.elim0` satisfies `1 ≤ ∫_K ‖U‖²` and vanishes on `ball xStar (w / 2)`
  let U : ℝᵈ → ℂ := V 0 Fin.elim0
  have hU_lim : ∀ z ∈ K, Tendsto (fun m ↦ u (φ m) z) atTop (𝓝 (U z)) := by
    intro z hz
    simpa [U, iteratedPartial_zero] using hV_lim 0 Fin.elim0 z hz
  have hU_L2 : 1 ≤ ∫ z in K, ‖U z‖ ^ 2 := by
    have htend_int : Tendsto (fun m ↦ ∫ z in K, ‖u (φ m) z‖ ^ 2) atTop
        (𝓝 (∫ z in K, ‖U z‖ ^ 2)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ A ^ 2)
        (fun m ↦ (((hu (φ m)).continuous.norm.pow 2).aestronglyMeasurable))
        (integrableOn_const (hs := hK_fin))
        (fun m ↦ (ae_restrict_mem hK_meas).mono fun z hz ↦ by
          have h1 : ‖u (φ m) z‖ ≤ A := by
            simpa [iteratedPartial_zero, qaWeight_zero] using hbd (φ m) 0 Fin.elim0 z hz
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [norm_nonneg (u (φ m) z)])
        ((ae_restrict_mem hK_meas).mono fun z hz ↦ ((hU_lim z hz).norm).pow 2)
    exact ge_of_tendsto htend_int (Eventually.of_forall fun m ↦ hL2 (φ m))
  have hball_star : closedBall xStar (w / 2) ⊆ K := by
    intro z hz
    have hsub_ev : ∀ᶠ m in atTop, z ∈ closedBall (x (φ m)) w := by
      filter_upwards [hx_lim.eventually (Metric.ball_mem_nhds xStar (by positivity : 0 < w / 2))]
        with m hm
      rw [mem_closedBall] at hz ⊢
      linarith [dist_triangle z xStar (x (φ m)), dist_comm (x (φ m)) xStar]
    obtain ⟨m, hm⟩ := hsub_ev.exists
    exact hball (φ m) hm
  have hU_ball_int : ∫ z in closedBall xStar (w / 2), ‖U z‖ ^ 2 = 0 := by
    have hB_meas : MeasurableSet (closedBall xStar (w / 2)) := isClosed_closedBall.measurableSet
    have hB_fin : volume (closedBall xStar (w / 2)) ≠ ⊤ :=
      (isCompact_closedBall xStar (w / 2)).measure_lt_top.ne
    have htend_int : Tendsto (fun m ↦ ∫ z in closedBall xStar (w / 2), ‖u (φ m) z‖ ^ 2) atTop
        (𝓝 (∫ z in closedBall xStar (w / 2), ‖U z‖ ^ 2)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ A ^ 2)
        (fun m ↦ (((hu (φ m)).continuous.norm.pow 2).aestronglyMeasurable))
        (integrableOn_const (hs := hB_fin))
        (fun m ↦ (ae_restrict_mem hB_meas).mono fun z hz ↦ by
          have h1 : ‖u (φ m) z‖ ≤ A := by
            simpa [iteratedPartial_zero, qaWeight_zero] using
              hbd (φ m) 0 Fin.elim0 z (hball_star hz)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [norm_nonneg (u (φ m) z)])
        ((ae_restrict_mem hB_meas).mono fun z hz ↦ ((hU_lim z (hball_star hz)).norm).pow 2)
    have hle_ev : ∀ᶠ m in atTop,
        ∫ z in closedBall xStar (w / 2), ‖u (φ m) z‖ ^ 2 ≤ ((φ m : ℝ) + 1)⁻¹ := by
      filter_upwards [hx_lim.eventually (Metric.ball_mem_nhds xStar (by positivity : 0 < w / 2))]
        with m hm
      have hsub : closedBall xStar (w / 2) ⊆ closedBall (x (φ m)) w := by
        intro z hz
        rw [mem_closedBall] at hz ⊢
        linarith [dist_triangle z xStar (x (φ m)), dist_comm (x (φ m)) xStar]
      have hint_big : IntegrableOn (fun z ↦ ‖u (φ m) z‖ ^ 2) (closedBall (x (φ m)) w) volume :=
        ((hu (φ m)).continuous.norm.pow 2).continuousOn.integrableOn_compact
          (isCompact_closedBall _ _)
      have hmono := MeasureTheory.setIntegral_mono_set hint_big
        (Eventually.of_forall fun z ↦ sq_nonneg ‖u (φ m) z‖)
        (Eventually.of_forall hsub)
      exact hmono.trans (hsmall (φ m)).le
    have hinv_zero : Tendsto (fun m ↦ ((φ m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      have hφ_inf : Tendsto (fun m ↦ (φ m : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
      exact tendsto_inv_atTop_zero.comp hφ_inf
    have hle0 : ∫ z in closedBall xStar (w / 2), ‖U z‖ ^ 2 ≤ 0 :=
      le_of_tendsto_of_tendsto htend_int hinv_zero hle_ev
    have hnn : 0 ≤ ∫ z in closedBall xStar (w / 2), ‖U z‖ ^ 2 :=
      setIntegral_nonneg hB_meas fun _ _ ↦ sq_nonneg _
    exact le_antisymm hle0 hnn
  have hU_van_ball : ∀ z ∈ ball xStar (w / 2), U z = 0 := by
    intro z hz
    by_contra hne
    have hpos : 0 < ‖U z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hU_cont : ContinuousOn (fun y ↦ ‖U y‖ ^ 2) K :=
      ((hV_cont 0 Fin.elim0).norm).pow 2
    have hdist_lt : dist z xStar < w / 2 := mem_ball.mp hz
    have hcz := (hU_cont z (hball_star (ball_subset_closedBall hz)))
    rw [Metric.continuousWithinAt_iff] at hcz
    obtain ⟨ρ₁, hρ₁, hρ₁_bd⟩ := hcz (‖U z‖ ^ 2 / 2) (by positivity)
    let ρ : ℝ := min ρ₁ (w / 2 - dist z xStar)
    have hρ_pos : 0 < ρ := lt_min hρ₁ (by linarith)
    have hball_sub : ball z ρ ⊆ closedBall xStar (w / 2) := by
      intro y hy
      rw [mem_closedBall]
      have h1 : dist y z < w / 2 - dist z xStar :=
        lt_of_lt_of_le (mem_ball.mp hy) (min_le_right _ _)
      linarith [dist_triangle y z xStar]
    have hge : ∀ y ∈ ball z ρ, ‖U z‖ ^ 2 / 2 ≤ ‖U y‖ ^ 2 := by
      intro y hy
      have hyK : y ∈ K := hball_star (hball_sub hy)
      have hdist_y : dist y z < ρ₁ := lt_of_lt_of_le (mem_ball.mp hy) (min_le_left _ _)
      have hclose := hρ₁_bd hyK hdist_y
      rw [Real.dist_eq, abs_lt] at hclose
      linarith
    have hint_B : IntegrableOn (fun y ↦ ‖U y‖ ^ 2) (closedBall xStar (w / 2)) volume :=
      (hU_cont.mono hball_star).integrableOn_compact (isCompact_closedBall _ _)
    have hmono1 := MeasureTheory.setIntegral_mono_set hint_B
      (Eventually.of_forall fun y ↦ sq_nonneg ‖U y‖)
      (Eventually.of_forall hball_sub)
    have hint_b : IntegrableOn (fun y ↦ ‖U y‖ ^ 2) (ball z ρ) volume :=
      hint_B.mono_set hball_sub
    have hvol_pos : 0 < volume.real (ball z ρ) := by
      rw [Measure.real]
      exact ENNReal.toReal_pos (isOpen_ball.measure_pos volume (nonempty_ball.mpr hρ_pos)).ne'
        measure_ball_lt_top.ne
    have hmono2 : (‖U z‖ ^ 2 / 2) * volume.real (ball z ρ) ≤ ∫ y in ball z ρ, ‖U y‖ ^ 2 := by
      have hc : (‖U z‖ ^ 2 / 2) * volume.real (ball z ρ) =
          ∫ _y in ball z ρ, (‖U z‖ ^ 2 / 2) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [hc]
      exact MeasureTheory.setIntegral_mono_on
        (integrableOn_const (hs := measure_ball_lt_top.ne)) hint_b measurableSet_ball hge
    have hpos_int : 0 < (‖U z‖ ^ 2 / 2) * volume.real (ball z ρ) := by positivity
    linarith [hU_ball_int]
  -- Apply 1D Denjoy–Carleman along the ray from `xStar` to every `y ∈ K`
  have hU_zero_K : ∀ y ∈ K, U y = 0 := by
    intro y hy
    let v : ℝᵈ := y - xStar
    let ray : ℝ → ℝᵈ := fun t ↦ xStar + t • v
    have hray_maps : MapsTo ray (Icc (0 : ℝ) 1) K := by
      intro t ht i _
      have hx : (0 : ℝ) ≤ xStar.ofLp i ∧ xStar.ofLp i ≤ 1 := hxStar_K i (mem_univ i)
      have hy' : (0 : ℝ) ≤ y.ofLp i ∧ y.ofLp i ≤ 1 := hy i (mem_univ i)
      change (0 : ℝ) ≤ (xStar + t • v).ofLp i ∧ (xStar + t • v).ofLp i ≤ 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hv_i : v.ofLp i = y.ofLp i - xStar.ofLp i := rfl
      rw [hv_i]
      constructor <;> nlinarith [ht.1, ht.2, hx.1, hx.2, hy'.1, hy'.2]
    have hray_cont : Continuous ray :=
      continuous_const.add (continuous_id.smul continuous_const)
    let g : ℕ → ℝ → ℂ := fun k t ↦
      ∑ σ : Fin k → Fin d, (∏ j : Fin k, (v.ofLp (σ j) : ℂ)) * V k σ (ray t)
    have hg0 : ∀ t : ℝ, g 0 t = U (ray t) := by
      intro t
      dsimp only [g, U]
      rw [Fintype.sum_unique]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
      exact congrArg (fun σ ↦ V 0 σ (ray t)) (Subsingleton.elim _ _)
    have hg_cont : ∀ k : ℕ, ContinuousOn (g k) (Icc (0 : ℝ) 1) := by
      intro k
      refine continuousOn_sum_finset Finset.univ fun σ _ ↦ continuousOn_const.mul ?_
      exact (hV_cont k σ).comp hray_cont.continuousOn hray_maps
    have hg_lim : ∀ (k : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
        Tendsto (fun m ↦ iteratedDeriv k (fun s ↦ u (φ m) (ray s)) t) atTop (𝓝 (g k t)) := by
      intro k t ht
      have heq : ∀ m : ℕ, iteratedDeriv k (fun s ↦ u (φ m) (ray s)) t =
          ∑ σ : Fin k → Fin d, (∏ j : Fin k, (v.ofLp (σ j) : ℂ)) *
            iteratedPartial σ (u (φ m)) (ray t) :=
        fun m ↦ iteratedDeriv_ray_eq_sum_iteratedPartial (hu (φ m)) xStar v k t
      simp_rw [heq]
      refine tendsto_sum_finset Finset.univ fun σ _ ↦ tendsto_const_nhds.mul ?_
      exact hV_lim k σ (ray t) (hray_maps ht)
    have hv_coord : ∀ i : Fin d, ‖(v.ofLp i : ℂ)‖ ≤ 1 := by
      intro i
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      have hx : (0 : ℝ) ≤ xStar.ofLp i ∧ xStar.ofLp i ≤ 1 := hxStar_K i (mem_univ i)
      have hy' : (0 : ℝ) ≤ y.ofLp i ∧ y.ofLp i ≤ 1 := hy i (mem_univ i)
      have hv_i : v.ofLp i = y.ofLp i - xStar.ofLp i := rfl
      rw [hv_i]
      constructor <;> linarith [hx.1, hx.2, hy'.1, hy'.2]
    have hg_bd : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, ‖g k t‖ ≤ qaWeight α A ((d : ℝ) * B) k := by
      intro k t ht
      dsimp only [g]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ σ ∈ (Finset.univ : Finset (Fin k → Fin d)),
          ‖(∏ j : Fin k, (v.ofLp (σ j) : ℂ)) * V k σ (ray t)‖ ≤ qaWeight α A B k := by
        intro σ _
        rw [norm_mul, norm_prod]
        have hprod : ∏ j : Fin k, ‖(v.ofLp (σ j) : ℂ)‖ ≤ 1 := by
          induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha]
            exact (mul_le_mul (hv_coord (σ a)) ih
              (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
        have hVle := hV_bd k σ (ray t) (hray_maps ht)
        calc (∏ j : Fin k, ‖(v.ofLp (σ j) : ℂ)‖) * ‖V k σ (ray t)‖
            ≤ 1 * qaWeight α A B k := mul_le_mul hprod hVle (norm_nonneg _) zero_le_one
          _ = qaWeight α A B k := one_mul _
      calc ∑ σ : Fin k → Fin d, ‖(∏ j : Fin k, (v.ofLp (σ j) : ℂ)) * V k σ (ray t)‖
          ≤ ∑ _σ : Fin k → Fin d, qaWeight α A B k := Finset.sum_le_sum hterm
        _ = (d : ℝ) ^ k * qaWeight α A B k := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        _ = qaWeight α A ((d : ℝ) * B) k := by
            unfold qaWeight; rw [mul_pow]; ring
    -- Pass FTC `g k t - g k 0 = ∫_0^t g (k + 1) s ds` to the limit to get `HasDerivAt` on `(0, 1)`
    have hg_int_eq : ∀ (k : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
        g k t - g k 0 = ∫ s in (0 : ℝ)..t, g (k + 1) s := by
      intro k t ht
      have hftc_m : ∀ m : ℕ,
          iteratedDeriv k (fun s ↦ u (φ m) (ray s)) t -
            iteratedDeriv k (fun s ↦ u (φ m) (ray s)) 0 =
          ∫ s in (0 : ℝ)..t, iteratedDeriv (k + 1) (fun s ↦ u (φ m) (ray s)) s := by
        intro m
        have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ u (φ m) (ray s)) :=
          (hu (φ m)).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t)
          (f := iteratedDeriv k (fun s ↦ u (φ m) (ray s)))
          (f' := iteratedDeriv (k + 1) (fun s ↦ u (φ m) (ray s)))
          (fun s _ ↦ by
            rw [iteratedDeriv_succ]
            exact (hsm.differentiable_iteratedDeriv k
              (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) s).hasDerivAt)
          ((hsm.continuous_iteratedDeriv (k + 1) (by simp)).intervalIntegrable 0 t)
        exact hftc.symm
      have hlhs : Tendsto (fun m ↦
            iteratedDeriv k (fun s ↦ u (φ m) (ray s)) t -
              iteratedDeriv k (fun s ↦ u (φ m) (ray s)) 0)
          atTop (𝓝 (g k t - g k 0)) :=
        (hg_lim k t ht).sub (hg_lim k 0 ⟨le_rfl, zero_le_one⟩)
      have hrhs : Tendsto (fun m ↦
            ∫ s in (0 : ℝ)..t, iteratedDeriv (k + 1) (fun s ↦ u (φ m) (ray s)) s)
          atTop (𝓝 (∫ s in (0 : ℝ)..t, g (k + 1) s)) := by
        rw [intervalIntegral.integral_of_le ht.1]
        simp_rw [intervalIntegral.integral_of_le ht.1]
        refine MeasureTheory.tendsto_integral_of_dominated_convergence
          (fun _ ↦ qaWeight α A ((d : ℝ) * B) (k + 1))
          (fun m ↦ by
            have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ u (φ m) (ray s)) :=
              (hu (φ m)).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
            exact (hsm.continuous_iteratedDeriv (k + 1) (by simp)).aestronglyMeasurable)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (fun m ↦ (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
            have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans ht.2⟩
            rw [iteratedDeriv_ray_eq_sum_iteratedPartial (hu (φ m)) xStar v (k + 1) s]
            refine (norm_sum_le _ _).trans ?_
            have hterm : ∀ σ ∈ (Finset.univ : Finset (Fin (k + 1) → Fin d)),
                ‖(∏ j : Fin (k + 1), (v.ofLp (σ j) : ℂ)) *
                  iteratedPartial σ (u (φ m)) (ray s)‖ ≤ qaWeight α A B (k + 1) := by
              intro σ _
              rw [norm_mul, norm_prod]
              have hprod : ∏ j : Fin (k + 1), ‖(v.ofLp (σ j) : ℂ)‖ ≤ 1 := by
                induction (Finset.univ : Finset (Fin (k + 1))) using Finset.induction_on with
                | empty => simp
                | insert a s ha ih =>
                  rw [Finset.prod_insert ha]
                  exact (mul_le_mul (hv_coord (σ a)) ih
                    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
              have hbdm := hbd (φ m) (k + 1) σ (ray s) (hray_maps hs_mem)
              calc (∏ j : Fin (k + 1), ‖(v.ofLp (σ j) : ℂ)‖) *
                      ‖iteratedPartial σ (u (φ m)) (ray s)‖
                  ≤ 1 * qaWeight α A B (k + 1) :=
                    mul_le_mul hprod hbdm (norm_nonneg _) zero_le_one
                _ = qaWeight α A B (k + 1) := one_mul _
            calc ∑ σ : Fin (k + 1) → Fin d,
                    ‖(∏ j : Fin (k + 1), (v.ofLp (σ j) : ℂ)) *
                      iteratedPartial σ (u (φ m)) (ray s)‖
                ≤ ∑ _σ : Fin (k + 1) → Fin d, qaWeight α A B (k + 1) := Finset.sum_le_sum hterm
              _ = (d : ℝ) ^ (k + 1) * qaWeight α A B (k + 1) := by
                  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
              _ = qaWeight α A ((d : ℝ) * B) (k + 1) := by
                  unfold qaWeight; rw [mul_pow]; ring)
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
            hg_lim (k + 1) s ⟨hs.1.le, hs.2.trans ht.2⟩)
      exact tendsto_nhds_unique hlhs (by simpa [← hftc_m] using hrhs)
    have hg_deriv : ∀ k : ℕ, ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (g k) (g (k + 1) t) t := by
      intro k t ht
      have hnhds : Ioo (0 : ℝ) 1 ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
      have hev : g k =ᶠ[𝓝 t] fun x ↦ g k 0 + ∫ s in (0 : ℝ)..x, g (k + 1) s :=
        Filter.eventually_of_mem hnhds fun x hx ↦ by
          have := hg_int_eq k x ⟨hx.1.le, hx.2.le⟩
          exact eq_add_of_sub_eq' this
      have hint_t : IntervalIntegrable (g (k + 1)) volume 0 t :=
        ((hg_cont (k + 1)).mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
      have hmeas_t : StronglyMeasurableAtFilter (g (k + 1)) (𝓝 t) volume :=
        ⟨Ioo (0 : ℝ) 1, hnhds,
          ((hg_cont (k + 1)).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
      have hcont_t : ContinuousAt (g (k + 1)) t :=
        (hg_cont (k + 1)).continuousAt (Icc_mem_nhds ht.1 ht.2)
      have hd_int := intervalIntegral.integral_hasDerivAt_right hint_t hmeas_t hcont_t
      have hd_add : HasDerivAt (fun x ↦ g k 0 + ∫ s in (0 : ℝ)..x, g (k + 1) s)
          (g (k + 1) t) t := by
        simpa using (hasDerivAt_const t (g k 0)).fun_add hd_int
      exact hd_add.congr_of_eventuallyEq hev
    -- `g 0` vanishes near `0` (on `[0, δ]`), so `g k 0 = 0` for all `k`
    let δ : ℝ := min 1 (w / (4 * (‖v‖ + 1)))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hg0_van : ∀ t ∈ Ioo (0 : ℝ) δ, g 0 t = 0 := by
      intro t ht
      rw [hg0]
      refine hU_van_ball (ray t) ?_
      rw [mem_ball_iff_norm]
      have hsub : ray t - xStar = t • v := by simp [ray]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
      have ht_lt : t < w / (4 * (‖v‖ + 1)) := lt_of_lt_of_le ht.2 (min_le_right _ _)
      have h1 : t * ‖v‖ ≤ t * (‖v‖ + 1) := by nlinarith [ht.1]
      have h2 : t * (‖v‖ + 1) < w / 4 := by
        have hmul := mul_lt_mul_of_pos_right ht_lt (by positivity : 0 < ‖v‖ + 1)
        have hcancel : w / (4 * (‖v‖ + 1)) * (‖v‖ + 1) = w / 4 := by
          field_simp [show ‖v‖ + 1 ≠ 0 by positivity]
        linarith
      linarith
    have hg_0 : ∀ k : ℕ, g k 0 = 0 := by
      have hIoo : ∀ k : ℕ, ∀ t ∈ Ioo (0 : ℝ) δ, g k t = 0 := by
        intro k
        induction k with
        | zero => exact hg0_van
        | succ k ih =>
          intro t ht
          have hev : g k =ᶠ[𝓝 t] fun _ ↦ (0 : ℂ) :=
            Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun x hx ↦ ih x hx
          have hd0 : HasDerivAt (g k) 0 t :=
            (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hev
          exact (hg_deriv k t ⟨ht.1, ht.2.trans_le hδ_le1⟩).unique hd0
      intro k
      have h0_cl : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) δ) := by
        rw [closure_Ioo hδ_pos.ne]; exact left_mem_Icc.mpr hδ_pos.le
      have htend : Tendsto (g k) (𝓝[Ioo (0 : ℝ) δ] 0) (𝓝 (g k 0)) :=
        (hg_cont k 0 ⟨le_rfl, zero_le_one⟩).mono fun x hx ↦ ⟨hx.1.le, hx.2.le.trans hδ_le1⟩
      have htend0 : Tendsto (g k) (𝓝[Ioo (0 : ℝ) δ] 0) (𝓝 0) :=
        tendsto_const_nhds.congr'
          (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ (hIoo k x hx).symm)
      have : (𝓝[Ioo (0 : ℝ) δ] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h0_cl
      exact tendsto_nhds_unique htend htend0
    have hvan1 := denjoyCarleman_jet_zero hα hA (by nlinarith) hg_cont hg_deriv hg_0 hg_bd
      1 ⟨zero_le_one, le_rfl⟩
    have hray1 : ray 1 = y := by simp [ray, v]
    rwa [hg0, hray1] at hvan1
  -- Contradict `1 ≤ ∫_K ‖U‖²`
  have hint_zero : ∫ z in K, ‖U z‖ ^ 2 = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by simp [hU_zero_K z hz]
  linarith

end MathlibExt.Analysis.Fourier.DenjoyCarleman
