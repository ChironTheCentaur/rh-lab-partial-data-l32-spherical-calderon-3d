/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.ThreePointPackingBound
public import MathlibExt.Analysis.Fourier.RadialLaguerreGaussian

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kernel-checkable verifier for four-dimensional three-point sphere-packing certificates

This module provides sound, kernel-evaluable (`decide +kernel`) certificate checks that turn
explicit rational and integer polynomial/matrix data into a proof of `ThreePointCert4 δ`
(`MathlibExt.Geometry.ThreePointPackingBound`), and hence an unconditional upper bound
`spherePackingDensity4 ≤ ENNReal.ofReal ((Real.pi ^ 2 / 2) * δ)`.

Every matrix positive-semidefiniteness check uses integer rounded-`LDLᵀ` verification with a
diagonally dominant remainder (`psdZ`), and the trivariate off-diagonal inequality (Condition 3 of
Cohn–de Laat–Salmon Theorem 1.1) is checked in exact integer sparse-polynomial arithmetic (`P3Z`).
The univariate inequalities (Fourier nonnegativity, tail nonpositivity, radial sign of `f₃(x, 0)`,
and the annulus inequality with Taylor lower bound `E_lo ≤ exp`) use exact rational coefficient
lists paired with `psdZ`-verified Gram matrices (`uniGramQ`).
-/

@[expose] public section

set_option autoImplicit false

open Polynomial
open MathlibExt.Analysis.Fourier.CohnElkiesLP
open MathlibExt.Analysis.Fourier.RadialLaguerreGaussian
open MathlibExt.Geometry.SpherePackingDensityFourWanted
open MathlibExt.Geometry.ThreePointPackingBound
open scoped FourierTransform InnerProductSpace SchwartzMap

noncomputable section

namespace MathlibExt.Geometry.ThreePointCertCheck

/-! ### Symmetric upper-triangular bilinear forms and integer rounded-`LDLᵀ` checks -/

section PsdCheck

/-- `∑ c_i x_i` (stops at the shorter list). -/
def dotR : List ℚ → List ℝ → ℝ
  | c :: r, x :: xs => (c : ℝ) * x + dotR r xs
  | _, _ => 0

@[simp] lemma dotR_nil_left (x : List ℝ) : dotR [] x = 0 := by cases x <;> rfl
@[simp] lemma dotR_nil_right (r : List ℚ) : dotR r [] = 0 := by cases r <;> rfl
@[simp] lemma dotR_cons_cons (c : ℚ) (r : List ℚ) (x : ℝ) (xs : List ℝ) :
    dotR (c :: r) (x :: xs) = (c : ℝ) * x + dotR r xs := rfl

lemma dotR_headD_tail : ∀ (r : List ℚ) (x : List ℝ),
    dotR r x = (r.headD 0 : ℝ) * x.headD 0 + dotR r.tail x.tail
  | [], _ => by simp
  | _ :: _, [] => by simp
  | _ :: _, _ :: _ => by simp

lemma dotR_map_mul (k : ℚ) : ∀ (r : List ℚ) (x : List ℝ),
    dotR (r.map (k * ·)) x = (k : ℝ) * dotR r x
  | [], _ => by simp
  | _ :: _, [] => by simp
  | c :: r, x :: xs => by
    simp only [List.map_cons, dotR_cons_cons, dotR_map_mul k r xs]; push_cast; ring

lemma dotR_map_mul_right (k : ℝ) : ∀ (r : List ℚ) (x : List ℝ),
    dotR r (x.map (k * ·)) = k * dotR r x
  | [], _ => by simp
  | _ :: _, [] => by simp
  | c :: r, x :: xs => by
    simp only [List.map_cons, dotR_cons_cons, dotR_map_mul_right k r xs]; ring

/-- Bilinear form `∑_{i,j} Q_{ij} x_i y_j` of a symmetric matrix stored as upper rows
(row `i` is `[Q_{ii}, Q_{i,i+1}, …]`). -/
def bf : List (List ℚ) → List ℝ → List ℝ → ℝ
  | row :: rows, x :: xs, y :: ys =>
    (row.headD 0 : ℝ) * x * y + x * dotR row.tail ys + y * dotR row.tail xs + bf rows xs ys
  | _, _, _ => 0

@[simp] lemma bf_nil_left (x y : List ℝ) : bf [] x y = 0 := by cases x <;> cases y <;> rfl
@[simp] lemma bf_nil_x (Q : List (List ℚ)) (y : List ℝ) : bf Q [] y = 0 := by
  cases Q <;> cases y <;> rfl
@[simp] lemma bf_nil_y (Q : List (List ℚ)) (x : List ℝ) : bf Q x [] = 0 := by
  cases Q <;> cases x <;> rfl

lemma bf_headD_tail (row : List ℚ) (R : List (List ℚ)) (x y : List ℝ) :
    bf (row :: R) x y = (row.headD 0 : ℝ) * x.headD 0 * y.headD 0 +
      x.headD 0 * dotR row.tail y.tail + y.headD 0 * dotR row.tail x.tail + bf R x.tail y.tail := by
  rcases x with _ | ⟨x, xs⟩
  · simp
  rcases y with _ | ⟨y, ys⟩
  · simp
  rfl

lemma bf_map_mul (k : ℚ) : ∀ (Q : List (List ℚ)) (x y : List ℝ),
    bf (Q.map (·.map (k * ·))) x y = (k : ℝ) * bf Q x y
  | [], _, _ => by simp
  | row :: Q, x, y => by
    rw [List.map_cons, bf_headD_tail, bf_headD_tail, bf_map_mul k Q, ← List.map_tail,
      dotR_map_mul, dotR_map_mul]
    rcases row with _ | ⟨a, row⟩ <;> simp; ring

lemma bf_map_mul_left_right (a b : ℝ) : ∀ (Q : List (List ℚ)) (x y : List ℝ),
    bf Q (x.map (a * ·)) (y.map (b * ·)) = a * b * bf Q x y
  | [], _, _ => by simp
  | row :: Q, x, y => by
    rcases x with _ | ⟨x₀, xs⟩
    · simp
    rcases y with _ | ⟨y₀, ys⟩
    · simp
    simp only [List.map_cons, bf, dotR_map_mul_right, bf_map_mul_left_right a b Q xs ys]
    ring

/-- The bilinear form of `Q` is a nonnegative combination of products of linear forms. -/
def PSDForm (Q : List (List ℚ)) : Prop :=
  ∃ D : List (ℚ × List ℚ), (∀ p ∈ D, 0 ≤ p.1) ∧ ∀ x y : List ℝ,
    bf Q x y = (D.map fun p => (p.1 : ℝ) * dotR p.2 x * dotR p.2 y).sum

lemma PSDForm.self_nonneg {Q : List (List ℚ)} (h : PSDForm Q) (x : List ℝ) : 0 ≤ bf Q x x := by
  obtain ⟨D, hD, hbf⟩ := h
  rw [hbf]
  refine List.sum_nonneg fun z hz => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
  rw [mul_assoc]
  exact mul_nonneg (by exact_mod_cast hD p hp) (mul_self_nonneg _)

lemma PSDForm.map_mul {Q : List (List ℚ)} (h : PSDForm Q) {k : ℚ} (hk : 0 ≤ k) :
    PSDForm (Q.map (·.map (k * ·))) := by
  obtain ⟨D, hD, hbf⟩ := h
  refine ⟨D.map fun p => (k * p.1, p.2), fun p hp => ?_, fun x y => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact mul_nonneg hk (hD q hq)
  · rw [bf_map_mul, hbf, List.map_map, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply]; push_cast; ring

/-- Tensoring a `PSDForm` bilinear form with a positive-definite kernel yields a positive-definite
kernel. -/
theorem isPositiveDefiniteKernel_of_psdForm_mul {α : Type*} {Q : List (List ℚ)}
    (hQ : PSDForm Q) (φ : List (α → ℝ)) {K : α → α → ℝ} (hK : IsPositiveDefiniteKernel K) :
    IsPositiveDefiniteKernel (fun x y => bf Q (φ.map (· x)) (φ.map (· y)) * K x y) := by
  obtain ⟨D, hD, hbf⟩ := hQ
  intro C c
  have hsum : ∀ x y, c x * c y * (bf Q (φ.map (· x)) (φ.map (· y)) * K x y) =
      (D.map fun p => (p.1 : ℝ) *
        ((c x * dotR p.2 (φ.map (· x))) * (c y * dotR p.2 (φ.map (· y))) * K x y)).sum := by
    intro x y
    rw [hbf]
    clear hD hbf
    induction D with
    | nil => simp
    | cons p D ih =>
      simp only [List.map_cons, List.sum_cons]
      linear_combination ih
  simp_rw [hsum]
  clear hbf hsum
  induction D with
  | nil => simp
  | cons p D ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    refine add_nonneg ?_ (ih fun q hq => hD q (List.mem_cons_of_mem p hq))
    have hp : (0 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hD p List.mem_cons_self
    have hK' := hK C (fun x => c x * dotR p.2 (φ.map (· x)))
    simp_rw [← Finset.mul_sum]
    exact mul_nonneg hp hK'

theorem isPositiveDefiniteKernel_of_psdForm {α : Type*} {Q : List (List ℚ)}
    (hQ : PSDForm Q) (φ : List (α → ℝ)) :
    IsPositiveDefiniteKernel (fun x y => bf Q (φ.map (· x)) (φ.map (· y))) := by
  simpa using isPositiveDefiniteKernel_of_psdForm_mul hQ φ IsPositiveDefiniteKernel.const_one

/-- Entrywise difference of rational lists, padding the shorter list by zeros. -/
def subL : List ℚ → List ℚ → List ℚ
  | a :: as, b :: bs => (a - b) :: subL as bs
  | as, [] => as
  | [], bs => bs.map (- ·)

private lemma subL_nil_right (a : List ℚ) : subL a [] = a := by cases a <;> rfl

private lemma headD_subL (a b : List ℚ) : (subL a b).headD 0 = a.headD 0 - b.headD 0 := by
  cases a <;> cases b <;> simp [subL]

private lemma tail_subL (a b : List ℚ) : (subL a b).tail = subL a.tail b.tail := by
  cases a with
  | nil => cases b with
    | nil => rfl
    | cons b bs => cases bs <;> simp [subL]
  | cons a as => cases b with
    | nil => simp [subL, subL_nil_right]
    | cons b bs => simp [subL]

private lemma dotR_subL : ∀ (a b : List ℚ) (x : List ℝ), dotR (subL a b) x = dotR a x - dotR b x
  | a :: as, b :: bs, [] => by simp [subL]
  | a :: as, b :: bs, x :: xs => by
    simp only [subL, dotR_cons_cons, dotR_subL as bs xs]; push_cast; ring
  | as, [], x => by rw [subL_nil_right]; simp
  | [], b :: bs, x => by
    simp only [subL, dotR_nil_left, zero_sub]
    induction (b :: bs) generalizing x with
    | nil => simp
    | cons c cs ih => cases x with
      | nil => simp
      | cons x xs => simp only [List.map_cons, dotR_cons_cons, ih]; push_cast; ring

/-- Row-wise difference of upper-triangular matrices. -/
def subRows : List (List ℚ) → List (List ℚ) → List (List ℚ)
  | a :: A, b :: B => subL a b :: subRows A B
  | A, [] => A
  | [], B => B.map fun b => subL [] b

private lemma bf_subRows : ∀ (A B : List (List ℚ)) (x y : List ℝ),
    bf (subRows A B) x y = bf A x y - bf B x y
  | a :: A, b :: B, x :: xs, y :: ys => by
    simp only [subRows, bf, headD_subL, tail_subL, dotR_subL, bf_subRows A B xs ys]
    push_cast; ring
  | _ :: _, _ :: _, [], _ => by simp [subRows]
  | _ :: _, _ :: _, _ :: _, [] => by simp [subRows]
  | A, [], _, _ => by cases A <;> simp [subRows]
  | [], b :: B, x, y => by
    have hneg : ∀ (B : List (List ℚ)) (x y : List ℝ),
        bf (B.map fun b => subL [] b) x y = -bf B x y := by
      intro B
      induction B with
      | nil => intro x y; simp
      | cons b B ih =>
        intro x y
        cases x with
        | nil => simp
        | cons x xs => cases y with
          | nil => simp
          | cons y ys =>
            simp only [List.map_cons, bf, headD_subL, tail_subL, dotR_subL, ih]
            simp; ring
    simp only [subRows]; rw [hneg]; simp

/-- Upper rows of `c · r rᵀ`. -/
def outer (c : ℚ) : List ℚ → List (List ℚ)
  | [] => []
  | a :: r => (c * a * a :: r.map (c * a * ·)) :: outer c r

private lemma bf_outer (c : ℚ) : ∀ (r : List ℚ) (x y : List ℝ),
    bf (outer c r) x y = (c : ℝ) * dotR r x * dotR r y
  | [], _, _ => by simp [outer]
  | _ :: _, [], _ => by simp
  | _ :: _, _ :: _, [] => by simp
  | a :: r, x :: xs, y :: ys => by
    simp only [outer, bf, List.headD_cons, List.tail_cons, dotR_map_mul, bf_outer c r xs ys,
      dotR_cons_cons]
    push_cast; ring

/-- Diagonal matrix `diag |e|` as upper rows. -/
def absDiag (e : List ℚ) : List (List ℚ) := e.map fun a => [|a|]

/-- `v ↦ v₀ :: 0 :: v.tail`. -/
def shift1 (v : List ℚ) : List ℚ := v.headD 0 :: 0 :: v.tail

private lemma dotR_shift1 (v : List ℚ) (x : List ℝ) :
    dotR (shift1 v) x = dotR v (x.headD 0 :: x.tail.tail) := by
  rw [dotR_headD_tail (shift1 v), dotR_headD_tail v]
  simp only [shift1, List.headD_cons, List.tail_cons]
  rw [dotR_headD_tail (0 :: v.tail)]; simp

/-- Off-diagonal absorption `|a| (x₀ + sgn a · xⱼ)(y₀ + sgn a · yⱼ)`. -/
def absorbL : List ℚ → List (ℚ × List ℚ)
  | [] => []
  | a :: e => (|a|, [1, if a < 0 then -1 else 1]) :: (absorbL e).map fun p => (p.1, shift1 p.2)

private lemma absorbL_nonneg : ∀ (e : List ℚ), ∀ p ∈ absorbL e, 0 ≤ p.1
  | [], _, hp => by simp [absorbL] at hp
  | a :: e, p, hp => by
    simp only [absorbL, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨q, hq, rfl⟩
    · exact abs_nonneg a
    · exact absorbL_nonneg e q hq

private lemma absorbL_sum : ∀ (e : List ℚ) (x y : List ℝ),
    ((absorbL e).map fun p => (p.1 : ℝ) * dotR p.2 x * dotR p.2 y).sum =
      (((e.map abs).sum : ℚ) : ℝ) * x.headD 0 * y.headD 0 + x.headD 0 * dotR e y.tail +
        y.headD 0 * dotR e x.tail + bf (absDiag e) x.tail y.tail
  | [], _, _ => by simp [absorbL, absDiag]
  | a :: e, x, y => by
    have ih := absorbL_sum e (x.headD 0 :: x.tail.tail) (y.headD 0 :: y.tail.tail)
    simp only [List.headD_cons, List.tail_cons] at ih
    simp only [absorbL, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, dotR_shift1]
    rw [ih]
    simp only [absDiag, List.map_cons] at *
    rw [bf_headD_tail, dotR_headD_tail [1, _] x, dotR_headD_tail [1, _] y,
      dotR_headD_tail (a :: e) x.tail, dotR_headD_tail (a :: e) y.tail]
    simp only [List.headD_cons, List.tail_cons, dotR_headD_tail [_] x.tail,
      dotR_headD_tail [_] y.tail, dotR_nil_left]
    have hs : ((|a| : ℚ) : ℝ) * ((if a < 0 then -1 else 1 : ℚ) : ℝ) = (a : ℝ) ∧
        ((|a| : ℚ) : ℝ) * ((if a < 0 then -1 else 1 : ℚ) : ℝ) ^ 2 = ((|a| : ℚ) : ℝ) := by
      split_ifs with h
      · rw [abs_of_neg h]; push_cast; constructor <;> ring
      · rw [abs_of_nonneg (not_lt.mp h)]; push_cast; constructor <;> ring
    push_cast at hs ⊢
    linear_combination (x.headD 0 * y.tail.headD 0 + x.tail.headD 0 * y.headD 0) * hs.1 +
      x.tail.headD 0 * y.tail.headD 0 * hs.2

/-- Rounded-`LDLᵀ` check in `ℚ`. -/
def ldlCheck : List (List ℚ) → List (ℚ × List ℚ) → Bool
  | Q, [] => Q.isEmpty
  | Q, (d, l) :: W =>
    match subRows Q (outer d l) with
    | [] => decide (0 ≤ d)
    | e :: R => decide (0 ≤ d) && decide ((e.tail.map abs).sum ≤ e.headD 0) &&
        ldlCheck (subRows R (absDiag e.tail)) W

theorem ldlCheck_sound : ∀ (Q : List (List ℚ)) (W : List (ℚ × List ℚ)),
    ldlCheck Q W = true → PSDForm Q
  | Q, [], h => by
    simp only [ldlCheck, List.isEmpty_iff] at h
    subst h
    exact ⟨[], by simp, fun _ _ => by simp⟩
  | Q, (d, l) :: W, h => by
    have hO : ∀ x y, bf Q x y = (d : ℝ) * dotR l x * dotR l y + bf (subRows Q (outer d l)) x y :=
      fun x y => by rw [bf_subRows, bf_outer]; ring
    simp only [ldlCheck] at h
    split at h
    · rename_i hM
      refine ⟨[(d, l)], fun p hp => ?_, fun x y => ?_⟩
      · simp only [List.mem_singleton] at hp; subst hp; simpa using h
      · rw [hO, hM]; simp
    · rename_i e R hM
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hd, hdd⟩, hW⟩ := h
      obtain ⟨D, hD, hbf⟩ := ldlCheck_sound _ W hW
      refine ⟨(d, l) :: (e.headD 0 - (e.tail.map abs).sum, [1]) :: absorbL e.tail ++
        D.map (fun p => (p.1, 0 :: p.2)), ?_, fun x y => ?_⟩
      · intro p hp
        simp only [List.mem_cons, List.mem_append, List.mem_map] at hp
        rcases hp with (rfl | rfl | hp) | ⟨q, hq, rfl⟩
        · exact hd
        · exact sub_nonneg.mpr hdd
        · exact absorbL_nonneg _ p hp
        · exact hD q hq
      · rw [hO, hM, bf_headD_tail]
        have hR : bf R x.tail y.tail =
            bf (subRows R (absDiag e.tail)) x.tail y.tail + bf (absDiag e.tail) x.tail y.tail := by
          rw [bf_subRows]; ring
        have hmap : ((D.map fun p => (p.1, 0 :: p.2)).map
              fun p => (p.1 : ℝ) * dotR p.2 x * dotR p.2 y).sum =
            (D.map fun p => (p.1 : ℝ) * dotR p.2 x.tail * dotR p.2 y.tail).sum := by
          simp only [List.map_map, Function.comp_def]
          congr 1
          refine List.map_congr_left fun p _ => ?_
          rw [dotR_headD_tail (0 :: p.2) x, dotR_headD_tail (0 :: p.2) y]; simp
        rw [hR, hbf, List.map_append, List.sum_append, hmap, List.map_cons, List.map_cons,
          List.sum_cons, List.sum_cons, absorbL_sum, dotR_headD_tail [1] x, dotR_headD_tail [1] y]
        simp only [List.headD_cons, List.tail_cons, dotR_nil_left]
        push_cast; ring

def subLZ : List ℤ → List ℤ → List ℤ
  | a :: as, b :: bs => (a - b) :: subLZ as bs
  | as, [] => as
  | [], bs => bs.map (- ·)

def subRowsZ : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | a :: A, b :: B => subLZ a b :: subRowsZ A B
  | A, [] => A
  | [], B => B.map fun b => subLZ [] b

def outerZ (c : ℤ) : List ℤ → List (List ℤ)
  | [] => []
  | a :: r => (c * a * a :: r.map (c * a * ·)) :: outerZ c r

def absDiagZ (e : List ℤ) : List (List ℤ) := e.map fun a => [|a|]

/-- Integer rounded-`LDLᵀ` check (fast in the Lean kernel). -/
def ldlCheckZ : List (List ℤ) → List (ℤ × List ℤ) → Bool
  | Q, [] => Q.isEmpty
  | Q, (d, l) :: W =>
    match subRowsZ Q (outerZ d l) with
    | [] => decide (0 ≤ d)
    | e :: R => decide (0 ≤ d) && decide ((e.tail.map abs).sum ≤ e.headD 0) &&
        ldlCheckZ (subRowsZ R (absDiagZ e.tail)) W

/-- Cast an integer matrix into `ℚ`. -/
def castQ (Q : List (List ℤ)) : List (List ℚ) := Q.map (·.map Int.cast)

/-- Scale an integer upper-triangular matrix by `1 / den` into `ℚ`. -/
def divMat (Q : List (List ℤ)) (den : ℚ) : List (List ℚ) :=
  Q.map (·.map fun z : ℤ => (z : ℚ) / den)

private lemma subLZ_cast : ∀ a b : List ℤ,
    subL (a.map Int.cast) (b.map Int.cast) = (subLZ a b).map (Int.cast : ℤ → ℚ)
  | a :: as, b :: bs => by simp [subL, subLZ, subLZ_cast as bs]
  | as, [] => by cases as <;> simp [subL, subLZ]
  | [], b :: bs => by simp [subL, subLZ, Function.comp_def]

private lemma subRowsZ_cast : ∀ A B : List (List ℤ),
    subRows (castQ A) (castQ B) = castQ (subRowsZ A B)
  | a :: A, b :: B => by
    simp only [castQ, List.map_cons, subRows, subRowsZ] at *
    rw [subLZ_cast, ← castQ, ← castQ, subRowsZ_cast A B, castQ]
  | A, [] => by cases A <;> simp [castQ, subRows, subRowsZ]
  | [], b :: B => by
    simp only [castQ, List.map_cons, List.map_nil, subRows, subRowsZ, List.map_map]
    congr 1
    · exact subLZ_cast [] b
    · exact List.map_congr_left fun x _ => subLZ_cast [] x

private lemma outerZ_cast (c : ℤ) : ∀ l : List ℤ,
    outer (c : ℚ) (l.map Int.cast) = castQ (outerZ c l)
  | [] => by simp [outer, outerZ, castQ]
  | a :: r => by
    simp only [List.map_cons, outer, outerZ, castQ] at *
    rw [outerZ_cast c r, castQ]
    simp [List.map_map, Function.comp_def]

private lemma absDiagZ_cast (e : List ℤ) : absDiag (e.map Int.cast) = castQ (absDiagZ e) := by
  simp [absDiag, absDiagZ, castQ, Function.comp_def]

lemma ldlCheckZ_eq : ∀ (Q : List (List ℤ)) (W : List (ℤ × List ℤ)),
    ldlCheckZ Q W = ldlCheck (castQ Q) (W.map fun p => ((p.1 : ℚ), p.2.map Int.cast))
  | Q, [] => by cases Q <;> simp [ldlCheckZ, ldlCheck, castQ]
  | Q, (d, l) :: W => by
    simp only [ldlCheckZ, ldlCheck, List.map_cons]
    rw [outerZ_cast, subRowsZ_cast]
    rcases h : subRowsZ Q (outerZ d l) with _ | ⟨e, R⟩
    · simp [castQ]
    · simp only [castQ, List.map_cons]
      rw [← castQ]
      have hR : subRows (castQ R) (absDiag ((e.map Int.cast).tail)) =
          castQ (subRowsZ R (absDiagZ e.tail)) := by
        rw [← List.map_tail, absDiagZ_cast, subRowsZ_cast]
      rw [hR, ← ldlCheckZ_eq]
      have e1 : ((e.map (Int.cast : ℤ → ℚ)).tail.map abs).sum = ((e.tail.map abs).sum : ℤ) := by
        rw [← List.map_tail, List.map_map, Int.cast_list_sum, List.map_map]
        congr 1; exact List.map_congr_left fun x _ => by simp
      have e2 : (e.map (Int.cast : ℤ → ℚ)).headD 0 = ((e.headD 0 : ℤ) : ℚ) := by cases e <;> simp
      have e3 : decide (0 ≤ (d : ℚ)) = decide (0 ≤ d) := by simp
      rw [e1, e2, e3]; simp only [Int.cast_le]

/-- Integer positive-semidefiniteness check of `Q / den`: runs `ldlCheckZ` on `m · Q` in `ℤ`. -/
def psdZ (Q : List (List ℤ)) (den : ℚ) (m : ℤ) (W : List (ℤ × List ℤ)) : Bool :=
  decide (0 < den) && decide (0 < m) && ldlCheckZ (Q.map (·.map (· * m))) W

theorem psdZ_sound {Q : List (List ℤ)} {den : ℚ} {m : ℤ} {W : List (ℤ × List ℤ)}
    (h : psdZ Q den m W = true) : PSDForm (divMat Q den) := by
  simp only [psdZ, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hden, hm⟩, hW⟩ := h
  rw [ldlCheckZ_eq] at hW
  have h1 := (ldlCheck_sound _ _ hW).map_mul (k := 1 / (den * m)) (by positivity)
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  convert h1 using 1
  unfold divMat castQ
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp_apply, List.map_map]
  refine List.map_congr_left fun z _ => ?_
  simp only [Function.comp_apply]; push_cast; field_simp

theorem psdZ_castQ_sound {Q : List (List ℤ)} {m : ℤ} {W : List (ℤ × List ℤ)}
    (h : psdZ Q 1 m W = true) : PSDForm (castQ Q) := by
  have h1 := psdZ_sound h
  convert h1 using 1
  simp [castQ, divMat]

/-- `x^0, …, x^{n-1}`. -/
def powsR (n : ℕ) (x : ℝ) : List ℝ := (List.range n).map (x ^ ·)

end PsdCheck

/-! ### Univariate rational polynomial lists and Gram forms -/

namespace UniList

/-- Sum of coefficient lists (low degree first). -/
def add : List ℚ → List ℚ → List ℚ
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a + b) :: add l m

/-- Scalar multiple of a coefficient list. -/
def smul (c : ℚ) (l : List ℚ) : List ℚ := l.map (c * ·)

/-- Product of coefficient lists. -/
def mul : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: l, m => add (smul a m) (0 :: mul l m)

/-- `p(t + x)` from `p(x)`, by Horner's rule. -/
def shift (t : ℚ) : List ℚ → List ℚ
  | [] => []
  | c :: l => add [c] (mul [t, 1] (shift t l))

/-- `p(h * x)` from `p(x)`. -/
def scaleL (h : ℚ) : List ℚ → List ℚ
  | [] => []
  | c :: l => c :: smul h (scaleL h l)

/-- Every coefficient is zero. -/
def isZero (l : List ℚ) : Bool := l.all (· == 0)

/-- Evaluation of a coefficient list at a real point. -/
noncomputable def eval (l : List ℚ) (x : ℝ) : ℝ :=
  l.foldr (fun c acc => (c : ℝ) + x * acc) 0

@[simp] lemma eval_nil (x : ℝ) : eval [] x = 0 := rfl

@[simp] lemma eval_cons (c : ℚ) (l : List ℚ) (x : ℝ) :
    eval (c :: l) x = (c : ℝ) + x * eval l x := rfl

lemma eval_add (l m : List ℚ) (x : ℝ) : eval (add l m) x = eval l x + eval m x := by
  fun_induction add l m <;> simp_all; ring

lemma eval_smul (c : ℚ) (l : List ℚ) (x : ℝ) : eval (smul c l) x = c * eval l x := by
  induction l with
  | nil => simp [smul]
  | cons a l ih => simp only [smul, List.map_cons] at ih ⊢; simp [ih]; ring

lemma eval_mul (l m : List ℚ) (x : ℝ) : eval (mul l m) x = eval l x * eval m x := by
  induction l with
  | nil => simp [mul]
  | cons a l ih => simp [mul, eval_add, eval_smul, ih]; ring

lemma eval_shift (t : ℚ) (l : List ℚ) (x : ℝ) : eval (shift t l) x = eval l (t + x) := by
  induction l with
  | nil => simp [shift]
  | cons c l ih => simp [shift, eval_add, eval_mul, ih]

lemma eval_scaleL (h : ℚ) (l : List ℚ) (x : ℝ) : eval (scaleL h l) x = eval l (h * x) := by
  induction l with
  | nil => simp [scaleL]
  | cons c l ih => simp [scaleL, eval_smul, ih]; ring

lemma eval_zero (l : List ℚ) : eval l 0 = (l.headD 0 : ℚ) := by
  cases l <;> simp

lemma eval_eq_zero_of_isZero {l : List ℚ} (h : isZero l = true) (x : ℝ) : eval l x = 0 := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    simp only [isZero, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, ih h.2]

lemma eval_append_single (l : List ℚ) (c : ℚ) (x : ℝ) :
    eval (l ++ [c]) x = eval l x + c * x ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, pow_succ]; ring

lemma eval_map_range (f : ℕ → ℚ) (n : ℕ) (x : ℝ) :
    eval ((List.range n).map f) x = ∑ j ∈ Finset.range n, (f j : ℝ) * x ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, eval_append_single, ih,
      Finset.sum_range_succ, List.length_map, List.length_range]

/-- Coefficients of the Taylor polynomial `∑_{j ≤ n} u^j / j!` of `exp`. -/
def expList (n : ℕ) : List ℚ := (List.range (n + 1)).map fun j => 1 / (j.factorial : ℚ)

lemma eval_expList_le (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : eval (expList n) u ≤ Real.exp u := by
  rw [expList, eval_map_range]
  refine le_trans (le_of_eq ?_) (Real.sum_le_exp_of_nonneg hu (n + 1))
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring

/-- Minimal vector length covering all entries of an upper-triangular matrix `Q`. -/
def maxDim : List (List ℚ) → ℕ
  | [] => 0
  | row :: rows => max row.length (maxDim rows + 1)

/-- The univariate polynomial `∑_{i,j} Q_{ij} x^{i+j}` of an upper-triangular symmetric matrix. -/
def uniGramQ : List (List ℚ) → List ℚ
  | [] => []
  | row :: rows => add (row.headD 0 :: smul 2 row.tail) (0 :: 0 :: uniGramQ rows)

/-- Prepend `k` zeros (`x^k * l`). -/
def mulXPow : ℕ → List ℚ → List ℚ
  | 0, l => l
  | k + 1, l => 0 :: mulXPow k l

lemma eval_mulXPow (k : ℕ) (l : List ℚ) (x : ℝ) :
    eval (mulXPow k l) x = x ^ k * eval l x := by
  induction k with
  | zero => simp [mulXPow]
  | succ k ih => simp [mulXPow, ih, pow_succ]; ring

lemma powsR_succ (n : ℕ) (x : ℝ) :
    powsR (n + 1) x = 1 :: (powsR n x).map (x * ·) := by
  simp only [powsR, List.range_succ_eq_map, List.map_cons, pow_zero, List.map_map,
    Function.comp_def]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  rw [pow_succ']

lemma dotR_powsR_eq_eval : ∀ (r : List ℚ) (n : ℕ) (x : ℝ), r.length ≤ n →
    dotR r (powsR n x) = eval r x
  | [], _, _, _ => by simp
  | _ :: _, 0, _, h => by simp at h
  | c :: r, n + 1, x, h => by
    rw [powsR_succ, dotR_cons_cons, mul_one, dotR_map_mul_right,
      dotR_powsR_eq_eval r n x (by simp at h; omega), eval_cons]

lemma eval_uniGramQ : ∀ (Q : List (List ℚ)) (n : ℕ) (x : ℝ), maxDim Q ≤ n →
    eval (uniGramQ Q) x = bf Q (powsR n x) (powsR n x)
  | [], _, _, _ => by simp [uniGramQ]
  | _ :: _, 0, _, h => by simp [maxDim] at h
  | row :: rows, n + 1, x, h => by
    simp only [maxDim, max_le_iff] at h
    have htail : row.tail.length ≤ n := by simp only [List.length_tail]; omega
    have hrows : maxDim rows ≤ n := by omega
    rw [powsR_succ, uniGramQ, eval_add, eval_cons, eval_smul, eval_cons, eval_cons,
      eval_uniGramQ rows n x hrows, bf, dotR_map_mul_right, bf_map_mul_left_right,
      dotR_powsR_eq_eval row.tail n x htail]
    push_cast
    ring

lemma eval_uniGramQ_nonneg {Q : List (List ℚ)} (hQ : PSDForm Q) (x : ℝ) :
    0 ≤ eval (uniGramQ Q) x := by
  rw [eval_uniGramQ Q (maxDim Q) x le_rfl]
  exact hQ.self_nonneg (powsR (maxDim Q) x)

/-- Check `lhs(x) = uniGramQ Q₀ + x * uniGramQ Q₁` identically as coefficient lists. -/
def checkRayEq (lhs : List ℚ) (Q₀ Q₁ : List (List ℚ)) : Bool :=
  isZero (add lhs (smul (-1) (add (uniGramQ Q₀) (0 :: uniGramQ Q₁))))

lemma eval_nonneg_of_checkRayEq {lhs : List ℚ} {Q₀ Q₁ : List (List ℚ)}
    (heq : checkRayEq lhs Q₀ Q₁ = true) (h₀ : PSDForm Q₀) (h₁ : PSDForm Q₁)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ eval lhs x := by
  have hz := eval_eq_zero_of_isZero heq x
  simp only [eval_add, eval_smul, eval_cons] at hz
  have h0 := eval_uniGramQ_nonneg h₀ x
  have h1 := eval_uniGramQ_nonneg h₁ x
  push_cast at hz
  nlinarith

/-- Check `lhs(w) = (1 - w) * uniGramQ Q₀ + w * uniGramQ Q₁` identically as coefficient lists. -/
def checkIntervalEq (lhs : List ℚ) (Q₀ Q₁ : List (List ℚ)) : Bool :=
  isZero (add lhs (smul (-1) (add (mul [1, -1] (uniGramQ Q₀)) (0 :: uniGramQ Q₁))))

lemma eval_nonneg_of_checkIntervalEq {lhs : List ℚ} {Q₀ Q₁ : List (List ℚ)}
    (heq : checkIntervalEq lhs Q₀ Q₁ = true) (h₀ : PSDForm Q₀) (h₁ : PSDForm Q₁)
    {w : ℝ} (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) : 0 ≤ eval lhs w := by
  have hz := eval_eq_zero_of_isZero heq w
  simp only [eval_add, eval_smul, eval_cons, eval_mul, eval_nil] at hz
  have h0 := eval_uniGramQ_nonneg h₀ w
  have h1 := eval_uniGramQ_nonneg h₁ w
  push_cast at hz
  nlinarith

/-- Linear combination `∑ r_i b_i` of univariate polynomials. -/
def combL : List ℚ → List (List ℚ) → List ℚ
  | c :: r, p :: ps => add (smul c p) (combL r ps)
  | _, _ => []

lemma eval_combL : ∀ (r : List ℚ) (b : List (List ℚ)) (x : ℝ),
    eval (combL r b) x = dotR r (b.map (eval · x))
  | [], _, _ => by simp [combL]
  | _ :: _, [], _ => by simp [combL]
  | c :: r, p :: ps, x => by
    simp only [combL, eval_add, eval_smul, eval_combL r ps x, List.map_cons, dotR_cons_cons]

/-- Gram polynomial `∑_{i,j} Q_{ij} b_i(x) b_j(x)` in an arbitrary polynomial basis `b`. -/
def gramL : List (List ℚ) → List (List ℚ) → List ℚ
  | row :: rows, p :: ps =>
    add (mul p (add (smul (row.headD 0) p) (smul 2 (combL row.tail ps)))) (gramL rows ps)
  | _, _ => []

lemma eval_gramL : ∀ (Q : List (List ℚ)) (b : List (List ℚ)) (x : ℝ),
    eval (gramL Q b) x = bf Q (b.map (eval · x)) (b.map (eval · x))
  | [], _, _ => by simp [gramL]
  | _ :: _, [], _ => by simp [gramL]
  | row :: rows, p :: ps, x => by
    simp only [gramL, eval_add, eval_mul, eval_smul, eval_combL, eval_gramL rows ps x,
      List.map_cons, bf]
    push_cast; ring

lemma eval_gramL_nonneg {Q : List (List ℚ)} (hQ : PSDForm Q) (b : List (List ℚ)) (x : ℝ) :
    0 ≤ eval (gramL Q b) x := by
  rw [eval_gramL]
  exact hQ.self_nonneg _

/-- Check `lhs(x) = gramL Q₀ b + x * gramL Q₁ b` identically as coefficient lists. -/
def checkRayBasisEq (lhs : List ℚ) (b : List (List ℚ)) (Q₀ Q₁ : List (List ℚ)) : Bool :=
  isZero (add lhs (smul (-1) (add (gramL Q₀ b) (0 :: gramL Q₁ b))))

lemma eval_nonneg_of_checkRayBasisEq {lhs : List ℚ} {b : List (List ℚ)}
    {Q₀ Q₁ : List (List ℚ)} (heq : checkRayBasisEq lhs b Q₀ Q₁ = true)
    (h₀ : PSDForm Q₀) (h₁ : PSDForm Q₁) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ eval lhs x := by
  have hz := eval_eq_zero_of_isZero heq x
  simp only [eval_add, eval_smul, eval_cons] at hz
  have h0 := eval_gramL_nonneg h₀ b x
  have h1 := eval_gramL_nonneg h₁ b x
  push_cast at hz
  nlinarith

/-- Check `lhs(w) = (1 - w) * gramL Q₀ b + w * gramL Q₁ b` identically as coefficient lists. -/
def checkIntervalBasisEq (lhs : List ℚ) (b : List (List ℚ)) (Q₀ Q₁ : List (List ℚ)) : Bool :=
  isZero (add lhs (smul (-1) (add (mul [1, -1] (gramL Q₀ b)) (0 :: gramL Q₁ b))))

lemma eval_nonneg_of_checkIntervalBasisEq {lhs : List ℚ} {b : List (List ℚ)}
    {Q₀ Q₁ : List (List ℚ)} (heq : checkIntervalBasisEq lhs b Q₀ Q₁ = true)
    (h₀ : PSDForm Q₀) (h₁ : PSDForm Q₁) {w : ℝ} (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) :
    0 ≤ eval lhs w := by
  have hz := eval_eq_zero_of_isZero heq w
  simp only [eval_add, eval_smul, eval_cons, eval_mul, eval_nil] at hz
  have h0 := eval_gramL_nonneg h₀ b w
  have h1 := eval_gramL_nonneg h₁ b w
  push_cast at hz
  nlinarith

/-- The complex polynomial with coefficient list `l`. -/
noncomputable def toPolyC : List ℚ → ℂ[X]
  | [] => 0
  | c :: l => C (c : ℂ) + X * toPolyC l

lemma toPolyC_add (l m : List ℚ) : toPolyC (add l m) = toPolyC l + toPolyC m := by
  fun_induction add l m <;> simp_all [toPolyC]
  ring

lemma toPolyC_smul (c : ℚ) (l : List ℚ) : toPolyC (smul c l) = C (c : ℂ) * toPolyC l := by
  induction l with
  | nil => simp [smul, toPolyC]
  | cons a l ih =>
    simp only [smul, List.map_cons] at ih ⊢
    simp only [toPolyC, ih, Rat.cast_mul, C_mul]; ring

lemma toPolyC_append_single (l : List ℚ) (c : ℚ) :
    toPolyC (l ++ [c]) = toPolyC l + C (c : ℂ) * X ^ l.length := by
  induction l with
  | nil => simp [toPolyC]
  | cons a l ih => simp [toPolyC, ih, pow_succ]; ring

lemma toPolyC_map_range (f : ℕ → ℚ) (n : ℕ) :
    toPolyC ((List.range n).map f) = ∑ j ∈ Finset.range n, C (f j : ℂ) * X ^ j := by
  induction n with
  | zero => simp [toPolyC]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, toPolyC_append_single, ih,
      Finset.sum_range_succ, List.length_map, List.length_range]

lemma eval_toPolyC (l : List ℚ) (x : ℝ) : (toPolyC l).eval (x : ℂ) = (eval l x : ℂ) := by
  induction l with
  | nil => simp [toPolyC]
  | cons c l ih => simp [toPolyC, ih]

/-- Coefficient of `u^j` in `L_k^{(1)}(2u)`, the radial Laguerre profile for `d = 4`. -/
def lagCoeffQ (k j : ℕ) : ℚ :=
  (-2) ^ j / ((j.factorial : ℚ) * ((k - j).factorial : ℚ)) *
    ∏ i ∈ Finset.range (k - j), ((2 : ℚ) + j + i)

/-- Coefficient list of `L_k^{(1)}(2u)`. -/
def lagList (k : ℕ) : List ℚ := (List.range (k + 1)).map (lagCoeffQ k)

/-- Coefficient list of `∑_{k < n} a_k L_k^{(1)}(2u)`. -/
def lagSum (a : ℕ → ℚ) : ℕ → List ℚ
  | 0 => []
  | n + 1 => add (lagSum a n) (smul (a n) (lagList n))

lemma halfDim_space : halfDim Space = 2 := by
  rw [halfDim, finrank_euclideanSpace, Fintype.card_fin]; norm_num

lemma toPolyC_lagList (k : ℕ) : toPolyC (lagList k) = laguerreProfile (halfDim Space) k := by
  rw [lagList, toPolyC_map_range, laguerreProfile, halfDim_space]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [lagCoeffQ, lagCoeff]

lemma toPolyC_lagSum (a : ℕ → ℚ) (n : ℕ) :
    toPolyC (lagSum a n) =
      ∑ k ∈ Finset.range n, ((a k : ℚ) : ℂ) • laguerreProfile (halfDim Space) k := by
  induction n with
  | zero => simp [lagSum, toPolyC]
  | succ n ih =>
    rw [lagSum, toPolyC_add, toPolyC_smul, ih, Finset.sum_range_succ, toPolyC_lagList,
      smul_eq_C_mul]

/-- Half-scale Laguerre basis `[L_0^{(1)}(x), …, L_{m-1}^{(1)}(x)]`. -/
def halfLagBasis (m : ℕ) : List (List ℚ) :=
  (List.range m).map fun k => scaleL (1 / 2) (lagList k)

/-- Linear-time recurrence helper for shifted Chebyshev polynomials `T_k(2t - 1)`. -/
def chebIntervalAux : ℕ → List ℚ → List ℚ → List (List ℚ)
  | 0, _, _ => []
  | n + 1, p0, p1 => p0 :: chebIntervalAux n p1 (add (mul [-2, 4] p1) (smul (-1) p0))

/-- Shifted Chebyshev basis `[T_0(2t - 1), …, T_{m-1}(2t - 1)]` on `[0, 1]`. -/
def chebIntervalBasis (m : ℕ) : List (List ℚ) := chebIntervalAux m [1] [-1, 2]

end UniList

/-! ### Sparse integer trivariate polynomials `P3Z` for Condition (3) -/

section TrivariateZ

/-- Exponents of `u^a v^b t^c`. -/
abbrev Mon := ℕ × ℕ × ℕ

/-- Sparse integer polynomial in `(u, v, t)`. -/
abbrev P3Z := List (Mon × ℤ)

/-- Monomial value `u^a v^b t^c`. -/
def mono (m : Mon) (u v t : ℝ) : ℝ := u ^ m.1 * v ^ m.2.1 * t ^ m.2.2

/-- Real value of an integer polynomial `P3Z` at `(u, v, t)`. -/
def evalZ : P3Z → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | x :: p, u, v, t => (x.2 : ℝ) * mono x.1 u v t + evalZ p u v t

@[simp] lemma evalZ_nil (u v t : ℝ) : evalZ [] u v t = 0 := rfl

@[simp] lemma evalZ_cons (x : Mon × ℤ) (p : P3Z) (u v t : ℝ) :
    evalZ (x :: p) u v t = (x.2 : ℝ) * mono x.1 u v t + evalZ p u v t := rfl

lemma evalZ_append (p q : P3Z) (u v t : ℝ) :
    evalZ (p ++ q) u v t = evalZ p u v t + evalZ q u v t := by
  induction p with
  | nil => simp
  | cons x p ih => simp [ih]; ring

/-- Lexicographic order on exponent triples. -/
def monLt (m m' : Mon) : Bool :=
  m.1 < m'.1 || (m.1 = m'.1 && (m.2.1 < m'.2.1 || (m.2.1 = m'.2.1 && m.2.2 < m'.2.2)))

def mergeFZ : ℕ → P3Z → P3Z → P3Z
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, x :: p, [] => x :: p
  | n + 1, x :: p, y :: q =>
    if x.1 = y.1 then
      (if x.2 + y.2 = 0 then mergeFZ n p q else (x.1, x.2 + y.2) :: mergeFZ n p q)
    else if monLt x.1 y.1 then x :: mergeFZ n p (y :: q)
    else y :: mergeFZ n (x :: p) q

lemma evalZ_mergeFZ : ∀ (n : ℕ) (p q : P3Z) (u v t : ℝ),
    evalZ (mergeFZ n p q) u v t = evalZ p u v t + evalZ q u v t
  | 0, p, q, u, v, t => by simp [mergeFZ, evalZ_append]
  | _ + 1, [], _, _, _, _ => by simp [mergeFZ]
  | _ + 1, _ :: _, [], _, _, _ => by simp [mergeFZ]
  | n + 1, x :: p, y :: q, u, v, t => by
    simp only [mergeFZ]
    split_ifs with h1 h2 h3
    · have h2' : (x.2 : ℝ) + (y.2 : ℝ) = 0 := by exact_mod_cast h2
      rw [evalZ_mergeFZ n p q, evalZ_cons, evalZ_cons, h1]
      have : (x.2 : ℝ) * mono y.1 u v t + (y.2 : ℝ) * mono y.1 u v t = 0 := by
        rw [← add_mul, h2', zero_mul]
      linarith
    · rw [evalZ_cons, evalZ_mergeFZ n p q, evalZ_cons, evalZ_cons, h1]; push_cast; ring
    · rw [evalZ_cons, evalZ_mergeFZ n p (y :: q), evalZ_cons, evalZ_cons]; ring
    · rw [evalZ_cons, evalZ_mergeFZ n (x :: p) q, evalZ_cons, evalZ_cons]; ring

def mergeZ (p q : P3Z) : P3Z := mergeFZ (p.length + q.length) p q

@[simp] lemma evalZ_mergeZ (p q : P3Z) (u v t : ℝ) :
    evalZ (mergeZ p q) u v t = evalZ p u v t + evalZ q u v t := evalZ_mergeFZ _ _ _ _ _ _

def scaleZ (c : ℤ) (p : P3Z) : P3Z := p.map fun x => (x.1, c * x.2)

@[simp] lemma evalZ_scaleZ (c : ℤ) (p : P3Z) (u v t : ℝ) :
    evalZ (scaleZ c p) u v t = (c : ℝ) * evalZ p u v t := by
  induction p with
  | nil => simp [scaleZ]
  | cons x p ih =>
    simp only [scaleZ, List.map_cons, evalZ_cons] at ih ⊢
    rw [ih]; push_cast; ring

def sumPairsZ : List P3Z → List P3Z
  | p :: q :: r => mergeZ p q :: sumPairsZ r
  | l => l

private lemma sum_sumPairsZ (u v t : ℝ) : ∀ l : List P3Z,
    ((sumPairsZ l).map (evalZ · u v t)).sum = (l.map (evalZ · u v t)).sum
  | p :: q :: r => by
    simp only [sumPairsZ, List.map_cons, List.sum_cons, evalZ_mergeZ, sum_sumPairsZ u v t r]; ring
  | [_] => by simp [sumPairsZ]
  | [] => by simp [sumPairsZ]

def sumAllFZ : ℕ → List P3Z → P3Z
  | 0, l => l.foldr mergeZ []
  | _ + 1, [] => []
  | _ + 1, [p] => p
  | n + 1, p :: q :: r => sumAllFZ n (sumPairsZ (p :: q :: r))

private lemma evalZ_sumAllFZ (u v t : ℝ) : ∀ (n : ℕ) (l : List P3Z),
    evalZ (sumAllFZ n l) u v t = (l.map (evalZ · u v t)).sum
  | 0, l => by
    induction l with
    | nil => simp [sumAllFZ]
    | cons p l ih =>
      simp only [sumAllFZ, List.foldr_cons, evalZ_mergeZ, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
  | _ + 1, [] => by simp [sumAllFZ]
  | _ + 1, [_] => by simp [sumAllFZ]
  | n + 1, p :: q :: r => by rw [sumAllFZ, evalZ_sumAllFZ u v t n, sum_sumPairsZ]

def sumAllZ (l : List P3Z) : P3Z := sumAllFZ l.length l

@[simp] lemma evalZ_sumAllZ (l : List P3Z) (u v t : ℝ) :
    evalZ (sumAllZ l) u v t = (l.map (evalZ · u v t)).sum := evalZ_sumAllFZ _ _ _ _ _

def smulMZ (c : ℤ) (m : Mon) (q : P3Z) : P3Z :=
  q.map fun y => ((m.1 + y.1.1, m.2.1 + y.1.2.1, m.2.2 + y.1.2.2), c * y.2)

private lemma mono_add (m m' : Mon) (u v t : ℝ) :
    mono (m.1 + m'.1, m.2.1 + m'.2.1, m.2.2 + m'.2.2) u v t = mono m u v t * mono m' u v t := by
  simp only [mono, pow_add]; ring

private lemma evalZ_smulMZ (c : ℤ) (m : Mon) (q : P3Z) (u v t : ℝ) :
    evalZ (smulMZ c m q) u v t = (c : ℝ) * mono m u v t * evalZ q u v t := by
  induction q with
  | nil => simp [smulMZ]
  | cons y q ih =>
    simp only [smulMZ, List.map_cons, evalZ_cons] at ih ⊢
    rw [ih, mono_add]; push_cast; ring

def mulPZ (p q : P3Z) : P3Z := sumAllZ (p.map fun x => smulMZ x.2 x.1 q)

@[simp] lemma evalZ_mulPZ (p q : P3Z) (u v t : ℝ) :
    evalZ (mulPZ p q) u v t = evalZ p u v t * evalZ q u v t := by
  rw [mulPZ, evalZ_sumAllZ]
  induction p with
  | nil => simp
  | cons x p ih =>
    simp only [List.map_cons, List.sum_cons, evalZ_smulMZ, evalZ_cons] at ih ⊢
    rw [ih]; ring

def isZeroZ (p : P3Z) : Bool := p.all fun x => decide (x.2 = 0)

lemma evalZ_eq_zero_of_isZeroZ {p : P3Z} (h : isZeroZ p = true) (u v t : ℝ) :
    evalZ p u v t = 0 := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    simp only [isZeroZ, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h ih
    rw [evalZ_cons, h.1, ih h.2]; simp

def combPZ (r : List ℤ) (b : List P3Z) : P3Z := sumAllZ (List.zipWith scaleZ r b)

lemma evalZ_combPZ (r : List ℤ) (b : List P3Z) (u v t : ℝ) :
    evalZ (combPZ r b) u v t = dotR (r.map Int.cast) (b.map (evalZ · u v t)) := by
  rw [combPZ, evalZ_sumAllZ]
  induction r generalizing b with
  | nil => simp
  | cons c r ih => cases b with
    | nil => simp
    | cons p b =>
      simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, evalZ_scaleZ, ih,
        dotR_cons_cons]
      push_cast; ring

def gramRowsZ : List (List ℤ) → List P3Z → List P3Z
  | row :: rows, b :: bs =>
    mulPZ b (mergeZ (scaleZ (row.headD 0) b) (scaleZ 2 (combPZ row.tail bs))) :: gramRowsZ rows bs
  | _, _ => []

/-- The Gram polynomial `∑_{i,j} Q_{ij} b_i b_j` in integer arithmetic. -/
def gramPZ (Q : List (List ℤ)) (b : List P3Z) : P3Z := sumAllZ (gramRowsZ Q b)

lemma evalZ_gramPZ (Q : List (List ℤ)) (b : List P3Z) (u v t : ℝ) :
    evalZ (gramPZ Q b) u v t = bf (castQ Q) (b.map (evalZ · u v t)) (b.map (evalZ · u v t)) := by
  rw [gramPZ, evalZ_sumAllZ]
  induction Q generalizing b with
  | nil => cases b <;> simp [gramRowsZ, castQ]
  | cons row rows ih => cases b with
    | nil => simp [gramRowsZ, castQ]
    | cons p b =>
      simp only [gramRowsZ, List.map_cons, List.sum_cons, evalZ_mulPZ, evalZ_mergeZ, evalZ_scaleZ,
        evalZ_combPZ, ih, castQ, bf]
      rw [← castQ]
      have hhead : ((row.map (Int.cast : ℤ → ℚ)).headD 0 : ℝ) = ((row.headD 0 : ℤ) : ℝ) := by
        cases row <;> simp
      rw [hhead, ← List.map_tail]
      push_cast; ring

/-- Swap the first two variables `(u, v, t) ↦ (v, u, t)` in `P3Z`, sorted via balanced merge. -/
def swapZ (p : P3Z) : P3Z :=
  sumAllZ (p.map fun x => [((x.1.2.1, x.1.1, x.1.2.2), x.2)])

lemma evalZ_swapZ (p : P3Z) (u v t : ℝ) : evalZ (swapZ p) u v t = evalZ p v u t := by
  rw [swapZ, evalZ_sumAllZ]
  induction p with
  | nil => simp
  | cons x p ih =>
    simp only [List.map_cons, List.sum_cons, evalZ_cons, evalZ_nil, add_zero, ih, mono]; ring

/-- Monomial powers `u^0, …, u^{n-1}` (`slot = false`) or `v^0, …, v^{n-1}` (`slot = true`). -/
def powsPZ (n : ℕ) (slot : Bool) : List P3Z :=
  (List.range n).map fun i => [(if slot then (0, i, 0) else (i, 0, 0), 1)]

lemma map_evalZ_powsPZ_false (n : ℕ) (u v t : ℝ) :
    (powsPZ n false).map (evalZ · u v t) = powsR n u := by
  simp [powsPZ, powsR, mono, Function.comp_def]

lemma map_evalZ_powsPZ_true (n : ℕ) (u v t : ℝ) :
    (powsPZ n true).map (evalZ · u v t) = powsR n v := by
  simp [powsPZ, powsR, mono, Function.comp_def]

/-- Bilinear form `∑_{i,j} Q_{ij} b_i c_j` in integer `P3Z` arithmetic. -/
def bfPZ : List (List ℤ) → List P3Z → List P3Z → P3Z
  | row :: rows, b :: bs, c :: cs =>
    sumAllZ [scaleZ (row.headD 0) (mulPZ b c), mulPZ b (combPZ row.tail cs),
      mulPZ c (combPZ row.tail bs), bfPZ rows bs cs]
  | _, _, _ => []

lemma evalZ_bfPZ (u v t : ℝ) : ∀ (Q : List (List ℤ)) (b c : List P3Z),
    evalZ (bfPZ Q b c) u v t =
      bf (castQ Q) (b.map (evalZ · u v t)) (c.map (evalZ · u v t))
  | [], _, _ => by simp [bfPZ, castQ]
  | _ :: _, [], _ => by simp [bfPZ, castQ]
  | _ :: _, _ :: _, [] => by simp [bfPZ, castQ]
  | row :: rows, b :: bs, c :: cs => by
    simp only [bfPZ, evalZ_sumAllZ, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      evalZ_scaleZ, evalZ_mulPZ, evalZ_combPZ, evalZ_bfPZ u v t rows bs cs, castQ, bf]
    rw [← castQ]
    have hhead : ((row.map (Int.cast : ℤ → ℚ)).headD 0 : ℝ) = ((row.headD 0 : ℤ) : ℝ) := by
      cases row <;> simp
    rw [hhead, ← List.map_tail]
    ring

/-- Scaled `P3Z` representation of `aX^k * solidChebU k` in centered coordinates
`(uX, uY, uW) = (aX * ‖x‖² + bX, aX * ‖y‖² + bX, ‖x - y‖² + bW)`. -/
def solidChebUZ (aX bX bW : ℤ) : ℕ → P3Z
  | 0 => [((0, 0, 0), 1)]
  | 1 => [((0, 0, 0), aX * bW - 2 * bX), ((0, 0, 1), -aX), ((0, 1, 0), 1), ((1, 0, 0), 1)]
  | k + 2 =>
    let xy : P3Z :=
      [((0, 0, 0), bX * bX), ((0, 1, 0), -bX), ((1, 0, 0), -bX), ((1, 1, 0), 1)]
    mergeZ (mulPZ (solidChebUZ aX bX bW 1) (solidChebUZ aX bX bW (k + 1)))
      (scaleZ (-1) (mulPZ xy (solidChebUZ aX bX bW k)))

lemma evalZ_solidChebUZ (aX bX bW : ℤ) : ∀ (k : ℕ) (x y : Space),
    evalZ (solidChebUZ aX bX bW k)
        ((aX : ℝ) * ‖x‖ ^ 2 + bX) ((aX : ℝ) * ‖y‖ ^ 2 + bX) (‖x - y‖ ^ 2 + bW) =
      (aX : ℝ) ^ k * solidChebU k x y
  | 0, _, _ => by simp [solidChebUZ, solidChebU, mono]
  | 1, x, y => by
    simp only [solidChebUZ, solidChebU, evalZ_cons, evalZ_nil, mono, norm_sub_sq_real]
    push_cast; ring
  | k + 2, x, y => by
    rw [solidChebUZ, evalZ_mergeZ, evalZ_mulPZ, evalZ_scaleZ, evalZ_mulPZ,
      evalZ_solidChebUZ aX bX bW 1 x y, evalZ_solidChebUZ aX bX bW (k + 1) x y,
      evalZ_solidChebUZ aX bX bW k x y, solidChebU_add_two]
    simp only [evalZ_cons, evalZ_nil, mono, solidChebU_one]
    push_cast; ring

/-- Minimal vector length covering all entries of an integer upper-triangular matrix `Q`. -/
def maxDimZ : List (List ℤ) → ℕ
  | [] => 0
  | row :: rows => max row.length (maxDimZ rows + 1)

lemma maxDim_divMat (Q : List (List ℤ)) (den : ℚ) : UniList.maxDim (divMat Q den) = maxDimZ Q := by
  induction Q with
  | nil => rfl
  | cons row rows ih =>
    rw [divMat, List.map_cons, UniList.maxDim, maxDimZ, List.length_map, ← divMat, ih]

/-- The 11 integer domain multipliers in centered coordinates
`(uX, uY, uW) = (aX * X + bX, aX * Y + bX, w + bW)` on
`{1 ≤ X, Y ≤ pR / qR, 1 ≤ w, 4 X Y - (X + Y - w)² ≥ 0}`. -/
def multUZ (pR qR aX bX bW : ℤ) (idx : ℕ) : P3Z :=
  let gX1 : P3Z := [((0, 0, 0), -bX - aX), ((1, 0, 0), 1)]
  let gY1 : P3Z := [((0, 0, 0), -bX - aX), ((0, 1, 0), 1)]
  let gRX : P3Z := [((0, 0, 0), aX * pR + qR * bX), ((1, 0, 0), -qR)]
  let gRY : P3Z := [((0, 0, 0), aX * pR + qR * bX), ((0, 1, 0), -qR)]
  let gW1 : P3Z := [((0, 0, 0), -bW - 1), ((0, 0, 1), 1)]
  let xy4 : P3Z :=
    [((0, 0, 0), 4 * bX * bX), ((0, 1, 0), -4 * bX), ((1, 0, 0), -4 * bX), ((1, 1, 0), 4)]
  let u1 := solidChebUZ aX bX bW 1
  let gG : P3Z := mergeZ xy4 (scaleZ (-1) (mulPZ u1 u1))
  match idx with
  | 0 => [((0, 0, 0), 1)]
  | 1 => gX1
  | 2 => gRX
  | 3 => gW1
  | 4 => gG
  | 5 => mulPZ gX1 gRX
  | 6 => mulPZ gX1 gY1
  | 7 => mulPZ gRX gRY
  | 8 => mulPZ gX1 gW1
  | 9 => mulPZ gRX gW1
  | _ => mulPZ gW1 gG

/-- Whether multiplier `idx` is already symmetric in `(X, Y)`. -/
def multIsSym (idx : ℕ) : Bool :=
  match idx with
  | 0 | 3 | 4 | 6 | 7 => true
  | 1 | 2 | 5 | 8 | 9 => false
  | _ => true

lemma evalZ_multUZ_nonneg (pR qR aX bX bW : ℤ) (hq : (0 : ℝ) < qR) (haX : (0 : ℝ) < aX)
    {u v : Space} (hu1 : 1 ≤ ‖u‖) (huR : ‖u‖ ^ 2 ≤ (pR : ℝ) / qR)
    (hv1 : 1 ≤ ‖v‖) (hvR : ‖v‖ ^ 2 ≤ (pR : ℝ) / qR) (huv : 1 ≤ ‖u - v‖) (idx : ℕ) :
    0 ≤ evalZ (multUZ pR qR aX bX bW idx)
      ((aX : ℝ) * ‖u‖ ^ 2 + bX) ((aX : ℝ) * ‖v‖ ^ 2 + bX) (‖u - v‖ ^ 2 + bW) := by
  have hX1 : 0 ≤ (aX : ℝ) * (‖u‖ ^ 2 - 1) :=
    mul_nonneg haX.le (by nlinarith [one_le_pow₀ hu1 (n := 2)])
  have hY1 : 0 ≤ (aX : ℝ) * (‖v‖ ^ 2 - 1) :=
    mul_nonneg haX.le (by nlinarith [one_le_pow₀ hv1 (n := 2)])
  have hW1 : 0 ≤ ‖u - v‖ ^ 2 - 1 := by nlinarith [one_le_pow₀ huv (n := 2)]
  have hRX : 0 ≤ (aX : ℝ) * ((pR : ℝ) - (qR : ℝ) * ‖u‖ ^ 2) :=
    mul_nonneg haX.le (by have := (le_div_iff₀ hq).mp huR; linarith)
  have hRY : 0 ≤ (aX : ℝ) * ((pR : ℝ) - (qR : ℝ) * ‖v‖ ^ 2) :=
    mul_nonneg haX.le (by have := (le_div_iff₀ hq).mp hvR; linarith)
  have hG : 0 ≤ (aX : ℝ) ^ 2 * (4 * (‖u‖ ^ 2 * ‖v‖ ^ 2) - (2 * ⟪u, v⟫_ℝ) ^ 2) := by
    have hcs := abs_real_inner_le_norm u v
    have hsq : ⟪u, v⟫_ℝ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
      rw [← sq_abs ⟪u, v⟫_ℝ]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    exact mul_nonneg (sq_nonneg _) (by nlinarith)
  have eX1 : evalZ [((0, 0, 0), -bX - aX), ((1, 0, 0), 1)]
      ((aX : ℝ) * ‖u‖ ^ 2 + bX) ((aX : ℝ) * ‖v‖ ^ 2 + bX) (‖u - v‖ ^ 2 + bW) =
      (aX : ℝ) * (‖u‖ ^ 2 - 1) := by simp [mono]; ring
  have eY1 : evalZ [((0, 0, 0), -bX - aX), ((0, 1, 0), 1)]
      ((aX : ℝ) * ‖u‖ ^ 2 + bX) ((aX : ℝ) * ‖v‖ ^ 2 + bX) (‖u - v‖ ^ 2 + bW) =
      (aX : ℝ) * (‖v‖ ^ 2 - 1) := by simp [mono]; ring
  have eRX : evalZ [((0, 0, 0), aX * pR + qR * bX), ((1, 0, 0), -qR)]
      ((aX : ℝ) * ‖u‖ ^ 2 + bX) ((aX : ℝ) * ‖v‖ ^ 2 + bX) (‖u - v‖ ^ 2 + bW) =
      (aX : ℝ) * ((pR : ℝ) - (qR : ℝ) * ‖u‖ ^ 2) := by simp [mono]; ring
  have eRY : evalZ [((0, 0, 0), aX * pR + qR * bX), ((0, 1, 0), -qR)]
      ((aX : ℝ) * ‖u‖ ^ 2 + bX) ((aX : ℝ) * ‖v‖ ^ 2 + bX) (‖u - v‖ ^ 2 + bW) =
      (aX : ℝ) * ((pR : ℝ) - (qR : ℝ) * ‖v‖ ^ 2) := by simp [mono]; ring
  have eW1 : evalZ [((0, 0, 0), -bW - 1), ((0, 0, 1), 1)]
      ((aX : ℝ) * ‖u‖ ^ 2 + bX) ((aX : ℝ) * ‖v‖ ^ 2 + bX) (‖u - v‖ ^ 2 + bW) =
      ‖u - v‖ ^ 2 - 1 := by simp [mono]; ring
  have eG : evalZ
      (mergeZ [((0, 0, 0), 4 * bX * bX), ((0, 1, 0), -4 * bX),
          ((1, 0, 0), -4 * bX), ((1, 1, 0), 4)]
        (scaleZ (-1) (mulPZ (solidChebUZ aX bX bW 1) (solidChebUZ aX bX bW 1))))
      ((aX : ℝ) * ‖u‖ ^ 2 + bX) ((aX : ℝ) * ‖v‖ ^ 2 + bX) (‖u - v‖ ^ 2 + bW) =
      (aX : ℝ) ^ 2 * (4 * (‖u‖ ^ 2 * ‖v‖ ^ 2) - (2 * ⟪u, v⟫_ℝ) ^ 2) := by
    rw [evalZ_mergeZ, evalZ_scaleZ, evalZ_mulPZ, evalZ_solidChebUZ aX bX bW 1 u v, solidChebU_one]
    simp only [evalZ_cons, evalZ_nil, mono]
    push_cast; ring
  match idx with
  | 0 => simp [multUZ, mono]
  | 1 => simp only [multUZ]; rw [eX1]; exact hX1
  | 2 => simp only [multUZ]; rw [eRX]; exact hRX
  | 3 => simp only [multUZ]; rw [eW1]; exact hW1
  | 4 => simp only [multUZ]; rw [eG]; exact hG
  | 5 => simp only [multUZ, evalZ_mulPZ, eX1, eRX]; exact mul_nonneg hX1 hRX
  | 6 => simp only [multUZ, evalZ_mulPZ, eX1, eY1]; exact mul_nonneg hX1 hY1
  | 7 => simp only [multUZ, evalZ_mulPZ, eRX, eRY]; exact mul_nonneg hRX hRY
  | 8 => simp only [multUZ, evalZ_mulPZ, eX1, eW1]; exact mul_nonneg hX1 hW1
  | 9 => simp only [multUZ, evalZ_mulPZ, eRX, eW1]; exact mul_nonneg hRX hW1
  | _ + 10 => simp only [multUZ, evalZ_mulPZ, eW1, eG]; exact mul_nonneg hW1 hG

/-- One symmetrized integer SOS block `(idx, QZ, bZ)` in centered `(uX, uY, uW)` coordinates. -/
def sosBlockUZ (pR qR aX bX bW : ℤ) (idx : ℕ) (QZ : List (List ℤ)) (bZ : List P3Z) : P3Z :=
  let term := mulPZ (multUZ pR qR aX bX bW idx) (gramPZ QZ bZ)
  if multIsSym idx then term else mergeZ term (swapZ term)

lemma evalZ_sosBlockUZ_nonneg (pR qR aX bX bW : ℤ) (hq : (0 : ℝ) < qR) (haX : (0 : ℝ) < aX)
    {u v : Space} (hu1 : 1 ≤ ‖u‖) (huR : ‖u‖ ^ 2 ≤ (pR : ℝ) / qR)
    (hv1 : 1 ≤ ‖v‖) (hvR : ‖v‖ ^ 2 ≤ (pR : ℝ) / qR) (huv : 1 ≤ ‖u - v‖)
    (idx : ℕ) (QZ : List (List ℤ)) (bZ : List P3Z) (hQ : PSDForm (castQ QZ)) :
    0 ≤ evalZ (sosBlockUZ pR qR aX bX bW idx QZ bZ)
      ((aX : ℝ) * ‖u‖ ^ 2 + bX) ((aX : ℝ) * ‖v‖ ^ 2 + bX) (‖u - v‖ ^ 2 + bW) := by
  have h1 : 0 ≤ evalZ (mulPZ (multUZ pR qR aX bX bW idx) (gramPZ QZ bZ))
      ((aX : ℝ) * ‖u‖ ^ 2 + bX) ((aX : ℝ) * ‖v‖ ^ 2 + bX) (‖u - v‖ ^ 2 + bW) := by
    rw [evalZ_mulPZ, evalZ_gramPZ]
    exact mul_nonneg (evalZ_multUZ_nonneg pR qR aX bX bW hq haX hu1 huR hv1 hvR huv idx)
      (hQ.self_nonneg _)
  have huv_rev : 1 ≤ ‖v - u‖ := by rwa [norm_sub_rev]
  have h2 : 0 ≤ evalZ (mulPZ (multUZ pR qR aX bX bW idx) (gramPZ QZ bZ))
      ((aX : ℝ) * ‖v‖ ^ 2 + bX) ((aX : ℝ) * ‖u‖ ^ 2 + bX) (‖u - v‖ ^ 2 + bW) := by
    rw [← norm_sub_rev v u, evalZ_mulPZ, evalZ_gramPZ]
    exact mul_nonneg (evalZ_multUZ_nonneg pR qR aX bX bW hq haX hv1 hvR hu1 huR huv_rev idx)
      (hQ.self_nonneg _)
  unfold sosBlockUZ
  split_ifs
  · exact h1
  · rw [evalZ_mergeZ, evalZ_swapZ]
    exact add_nonneg h1 h2

end TrivariateZ

/-! ### Complete three-point certificate verification -/

/-- Data of a four-dimensional Cohn–de Laat–Salmon three-point certificate. -/
structure ThreePointData where
  T : ℚ
  pR : ℤ
  qR : ℤ
  aX : ℤ
  bX : ℤ
  bW : ℤ
  a : List ℚ
  Mexp : ℕ
  denA : ℚ
  A0_Z : List (List ℤ)
  Ak_Z : List (List (List ℤ))
  denQ : ℚ
  SQ0_Z : List (List ℤ)
  SQ1_Z : List (List ℤ)
  denP : ℚ
  SP0_Z : List (List ℤ)
  SP1_Z : List (List ℤ)
  denN : ℚ
  SN0_Z : List (List ℤ)
  SN1_Z : List (List ℤ)
  denC1 : ℚ
  SC0_Z : List (List ℤ)
  SC1_Z : List (List ℤ)
  sScale : ℤ
  aScale : ℤ
  S3 : List (ℕ × List (List ℤ) × List P3Z)

namespace ThreePointData

variable (D : ThreePointData)

def R2 : ℚ := (D.pR : ℚ) / (D.qR : ℚ)
def polyP : List ℚ := UniList.lagSum (fun k => D.a.getD k 0) D.a.length
def polyQ : List ℚ := UniList.lagSum (fun k => (-1) ^ k * D.a.getD k 0) D.a.length
def A0Q : List (List ℚ) := divMat D.A0_Z D.denA
def A0SubZ : List (List ℤ) := D.A0_Z.tail
def A0SubQ : List (List ℚ) := divMat D.A0SubZ D.denA
def AkQ : List (List (List ℚ)) := D.Ak_Z.map fun M => divMat M D.denA
def a00 : ℚ := ((D.A0_Z.headD []).headD 0 : ℚ) / D.denA
def polyF30U : List ℚ := ((D.A0_Z.headD []).tail).map fun z : ℤ => (z : ℚ) / D.denA
def polyF30 : List ℚ := UniList.scaleL (D.aX : ℚ) (UniList.shift (D.bX : ℚ) D.polyF30U)

def diagRest : ℕ → List (List (List ℚ)) → List ℚ
  | _, [] => []
  | k, M :: rest =>
    let gX := UniList.scaleL (D.aX : ℚ) (UniList.shift (D.bX : ℚ) (UniList.uniGramQ M))
    UniList.add (UniList.smul (k + 1 : ℚ) (UniList.mulXPow k gX)) (diagRest (k + 1) rest)

def polyF3Diag : List ℚ :=
  UniList.add (UniList.scaleL (D.aX : ℚ) (UniList.shift (D.bX : ℚ) (UniList.uniGramQ D.A0SubQ)))
    (D.diagRest 1 D.AkQ)

def polyCond1 : List ℚ :=
  UniList.add
    (UniList.add (UniList.scaleL D.T D.polyP)
      (UniList.smul 2 (UniList.mul D.polyF30 (UniList.scaleL (D.T / 2) (UniList.expList D.Mexp)))))
    D.polyF3Diag

def f3TermZ (k : ℕ) (M : List (List ℤ)) : P3Z :=
  scaleZ (D.aX ^ (D.Ak_Z.length - k))
    (mulPZ (bfPZ M (powsPZ (maxDimZ M) false) (powsPZ (maxDimZ M) true))
      (solidChebUZ D.aX D.bX D.bW k))

def f3TermsZ : ℕ → List (List (List ℤ)) → List P3Z
  | _, [] => []
  | k, M :: rest => D.f3TermZ k M :: f3TermsZ (k + 1) rest

def f3PolyZ : P3Z := sumAllZ (D.f3TermZ 0 D.A0SubZ :: D.f3TermsZ 1 D.Ak_Z)

def sosSumZ : P3Z :=
  sumAllZ (D.S3.map fun b => sosBlockUZ D.pR D.qR D.aX D.bX D.bW b.1 b.2.1 b.2.2)

noncomputable def radCoord (z : Space) : ℝ := (D.aX : ℝ) * ‖z‖ ^ 2 + (D.bX : ℝ)

noncomputable def f3Rest : ℕ → List (List (List ℚ)) → Space → Space → ℝ
  | _, [], _, _ => 0
  | k, M :: rest, x, y =>
    let w : Space → ℝ := fun z => if z = 0 then 0 else Real.exp (-(D.T / 2 : ℝ) * ‖z‖ ^ 2)
    let φ : List (Space → ℝ) :=
      (List.range (UniList.maxDim M)).map fun i z => w z * (D.radCoord z) ^ i
    bf M (φ.map (· x)) (φ.map (· y)) * solidChebU k x y + f3Rest (k + 1) rest x y

noncomputable def f3Kernel (x y : Space) : ℝ :=
  let w : Space → ℝ := fun z => if z = 0 then 0 else Real.exp (-(D.T / 2 : ℝ) * ‖z‖ ^ 2)
  let φ0 : List (Space → ℝ) :=
    (fun z => if z = 0 then (1 : ℝ) else 0) ::
      (List.range (UniList.maxDim D.A0SubQ)).map fun i z => w z * (D.radCoord z) ^ i
  bf D.A0Q (φ0.map (· x)) (φ0.map (· y)) + D.f3Rest 1 D.AkQ x y

lemma isPositiveDefiniteKernel_f3Rest :
    ∀ (k : ℕ) (L : List (List (List ℚ))), (∀ M ∈ L, PSDForm M) →
      IsPositiveDefiniteKernel (D.f3Rest k L)
  | _, [], _ => by simpa [f3Rest] using (IsPositiveDefiniteKernel.zero (α := Space))
  | k, M :: rest, hpsd => by
    have hM : PSDForm M := hpsd M List.mem_cons_self
    have hrest := isPositiveDefiniteKernel_f3Rest (k + 1) rest
      (fun N hN => hpsd N (List.mem_cons_of_mem M hN))
    have hhead : IsPositiveDefiniteKernel (fun x y : Space =>
        let w : Space → ℝ := fun z => if z = 0 then 0 else Real.exp (-(D.T / 2 : ℝ) * ‖z‖ ^ 2)
        let φ : List (Space → ℝ) :=
          (List.range (UniList.maxDim M)).map fun i z => w z * (D.radCoord z) ^ i
        bf M (φ.map (· x)) (φ.map (· y)) * solidChebU k x y) :=
      isPositiveDefiniteKernel_of_psdForm_mul hM _ (isPositiveDefiniteKernel_solidChebU k)
    simpa [f3Rest] using hhead.add hrest

lemma isPositiveDefiniteKernel_f3Kernel (hA0 : PSDForm D.A0Q) (hAk : ∀ M ∈ D.AkQ, PSDForm M) :
    IsPositiveDefiniteKernel D.f3Kernel := by
  have h0 : IsPositiveDefiniteKernel (fun x y : Space =>
      let w : Space → ℝ := fun z => if z = 0 then 0 else Real.exp (-(D.T / 2 : ℝ) * ‖z‖ ^ 2)
      let φ0 : List (Space → ℝ) :=
        (fun z => if z = 0 then (1 : ℝ) else 0) ::
          (List.range (UniList.maxDim D.A0SubQ)).map fun i z => w z * (D.radCoord z) ^ i
      bf D.A0Q (φ0.map (· x)) (φ0.map (· y))) :=
    isPositiveDefiniteKernel_of_psdForm hA0 _
  exact h0.add (D.isPositiveDefiniteKernel_f3Rest 1 D.AkQ hAk)

lemma f3Rest_zero_left : ∀ (k : ℕ) (L : List (List (List ℚ))) (y : Space),
    1 ≤ k → D.f3Rest k L 0 y = 0
  | _, [], _, _ => rfl
  | k, _ :: rest, y, hk => by
    simp [f3Rest, solidChebU_zero_left k hk y, f3Rest_zero_left (k + 1) rest y (by omega)]

lemma f3Rest_zero_right : ∀ (k : ℕ) (L : List (List (List ℚ))) (x : Space),
    1 ≤ k → D.f3Rest k L x 0 = 0
  | _, [], _, _ => rfl
  | k, _ :: rest, x, hk => by
    simp [f3Rest, solidChebU_zero_right k hk x, f3Rest_zero_right (k + 1) rest x (by omega)]

lemma map_eval_radial (n : ℕ) (x : Space) (hx : x ≠ 0) :
    ((List.range n).map fun i (z : Space) =>
        (if z = 0 then (0 : ℝ) else Real.exp (-(D.T / 2 : ℝ) * ‖z‖ ^ 2)) *
          (D.radCoord z) ^ i).map
      (· x) = (powsR n (D.radCoord x)).map (Real.exp (-(D.T / 2 : ℝ) * ‖x‖ ^ 2) * ·) := by
  simp [powsR, hx, Function.comp_def]

lemma map_eval_radial_zero (n : ℕ) :
    ((List.range n).map fun i (z : Space) =>
        (if z = 0 then (0 : ℝ) else Real.exp (-(D.T / 2 : ℝ) * ‖z‖ ^ 2)) *
          (D.radCoord z) ^ i).map
      (· (0 : Space)) = (powsR n (D.radCoord 0)).map ((0 : ℝ) * ·) := by
  simp [powsR, Function.comp_def]

lemma f3Kernel_zero_zero : D.f3Kernel 0 0 = (D.a00 : ℝ) := by
  rw [f3Kernel, D.f3Rest_zero_left 1 D.AkQ 0 le_rfl, add_zero]
  simp only [List.map_cons, ↓reduceIte, D.map_eval_radial_zero]
  cases hA : D.A0_Z with
  | nil => simp [A0Q, divMat, hA, a00]
  | cons row rows =>
    simp only [A0Q, divMat, hA, List.map_cons, bf, dotR_map_mul_right, bf_map_mul_left_right]
    cases row with
    | nil => simp [a00, hA]
    | cons a r => simp [a00, hA]

lemma eval_polyF30 (x : Space) :
    UniList.eval D.polyF30 (‖x‖ ^ 2) = UniList.eval D.polyF30U (D.radCoord x) := by
  rw [polyF30, UniList.eval_scaleL, UniList.eval_shift, radCoord]
  congr 1; push_cast; ring

lemma f3Kernel_nonzero_zero (hrow0 : ((D.A0_Z.headD []).tail).length ≤ maxDimZ D.A0SubZ)
    {x : Space} (hx : x ≠ 0) :
    D.f3Kernel x 0 = Real.exp (-(D.T / 2 : ℝ) * ‖x‖ ^ 2) * UniList.eval D.polyF30 (‖x‖ ^ 2) := by
  rw [f3Kernel, D.f3Rest_zero_right 1 D.AkQ x le_rfl, add_zero, D.eval_polyF30]
  simp only [List.map_cons, hx, ↓reduceIte, D.map_eval_radial _ _ hx, D.map_eval_radial_zero]
  cases hA : D.A0_Z with
  | nil => simp [A0Q, divMat, hA, polyF30U]
  | cons row rows =>
    have hlen : (row.tail.map fun z : ℤ => (z : ℚ) / D.denA).length ≤ UniList.maxDim D.A0SubQ := by
      rw [A0SubQ, maxDim_divMat, List.length_map]; simpa [hA] using hrow0
    simp only [A0Q, divMat, hA, List.map_cons, bf, dotR_map_mul_right, bf_map_mul_left_right,
      ← List.map_tail, polyF30U, List.headD_cons]
    simp_rw [UniList.dotR_powsR_eq_eval _ _ _ hlen]
    ring

lemma f3Kernel_zero_nonzero (hrow0 : ((D.A0_Z.headD []).tail).length ≤ maxDimZ D.A0SubZ)
    {x : Space} (hx : x ≠ 0) :
    D.f3Kernel 0 x = Real.exp (-(D.T / 2 : ℝ) * ‖x‖ ^ 2) * UniList.eval D.polyF30 (‖x‖ ^ 2) := by
  rw [f3Kernel, D.f3Rest_zero_left 1 D.AkQ x le_rfl, add_zero, D.eval_polyF30]
  simp only [List.map_cons, hx, ↓reduceIte, D.map_eval_radial _ _ hx, D.map_eval_radial_zero]
  cases hA : D.A0_Z with
  | nil => simp [A0Q, divMat, hA, polyF30U]
  | cons row rows =>
    have hlen : (row.tail.map fun z : ℤ => (z : ℚ) / D.denA).length ≤ UniList.maxDim D.A0SubQ := by
      rw [A0SubQ, maxDim_divMat, List.length_map]; simpa [hA] using hrow0
    simp only [A0Q, divMat, hA, List.map_cons, bf, dotR_map_mul_right, bf_map_mul_left_right,
      ← List.map_tail, polyF30U, List.headD_cons]
    simp_rw [UniList.dotR_powsR_eq_eval _ _ _ hlen]
    ring

lemma f3Rest_self : ∀ (k : ℕ) (L : List (List (List ℚ))) {x : Space}, x ≠ 0 →
    D.f3Rest k L x x =
      Real.exp (-(D.T : ℝ) * ‖x‖ ^ 2) * UniList.eval (D.diagRest k L) (‖x‖ ^ 2)
  | _, [], _, _ => by simp [f3Rest, diagRest]
  | k, M :: rest, x, hx => by
    rw [f3Rest, diagRest, UniList.eval_add, UniList.eval_smul, UniList.eval_mulXPow,
      UniList.eval_scaleL, UniList.eval_shift, f3Rest_self (k + 1) rest hx,
      D.map_eval_radial _ _ hx, bf_map_mul_left_right, solidChebU_self]
    have hcoord : ((D.bX : ℚ) : ℝ) + ((D.aX : ℚ) : ℝ) * ‖x‖ ^ 2 = D.radCoord x := by
      rw [radCoord]; push_cast; ring
    rw [hcoord, UniList.eval_uniGramQ M (UniList.maxDim M) (D.radCoord x) le_rfl]
    have hexp : Real.exp (-(D.T / 2 : ℝ) * ‖x‖ ^ 2) * Real.exp (-(D.T / 2 : ℝ) * ‖x‖ ^ 2) =
        Real.exp (-(D.T : ℝ) * ‖x‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; push_cast; ring

lemma f3Kernel_self {x : Space} (hx : x ≠ 0) :
    D.f3Kernel x x =
      Real.exp (-(D.T : ℝ) * ‖x‖ ^ 2) * UniList.eval D.polyF3Diag (‖x‖ ^ 2) := by
  rw [f3Kernel, D.f3Rest_self 1 D.AkQ hx, polyF3Diag, UniList.eval_add,
    UniList.eval_scaleL, UniList.eval_shift]
  have hcoord : ((D.bX : ℚ) : ℝ) + ((D.aX : ℚ) : ℝ) * ‖x‖ ^ 2 = D.radCoord x := by
    rw [radCoord]; push_cast; ring
  rw [hcoord]
  simp only [List.map_cons, hx, ↓reduceIte, D.map_eval_radial _ _ hx]
  have hexp : Real.exp (-(D.T / 2 : ℝ) * ‖x‖ ^ 2) * Real.exp (-(D.T / 2 : ℝ) * ‖x‖ ^ 2) =
      Real.exp (-(D.T : ℝ) * ‖x‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  cases hA : D.A0_Z with
  | nil => simp [A0Q, A0SubQ, A0SubZ, divMat, hA, UniList.uniGramQ]
  | cons row rows =>
    simp only [A0Q, divMat, hA, List.map_cons, bf, zero_mul, mul_zero, zero_add]
    have hsub : rows.map (List.map fun z : ℤ => (z : ℚ) / D.denA) = D.A0SubQ := by
      simp [A0SubQ, A0SubZ, divMat, hA]
    rw [hsub, bf_map_mul_left_right, hexp,
      ← UniList.eval_uniGramQ D.A0SubQ (UniList.maxDim D.A0SubQ) (D.radCoord x) le_rfl]
    ring

lemma bf_divMat_eq (M : List (List ℤ)) (den : ℚ) (x y : List ℝ) :
    bf (divMat M den) x y = (1 / (den : ℝ)) * bf (castQ M) x y := by
  have h : divMat M den = (castQ M).map (·.map ((1 / den : ℚ) * ·)) := by
    simp only [divMat, castQ, List.map_map]
    refine List.map_congr_left fun r _ => ?_
    simp only [Function.comp_apply, List.map_map]
    refine List.map_congr_left fun z _ => ?_
    simp only [Function.comp_apply]; ring
  rw [h, bf_map_mul]; push_cast; rfl

lemma f3Rest_eq_eval : ∀ (k : ℕ) (L : List (List (List ℤ))) {x y : Space},
    x ≠ 0 → y ≠ 0 → k + L.length ≤ D.Ak_Z.length + 1 →
    (D.aX : ℝ) ^ D.Ak_Z.length * D.f3Rest k (L.map fun M => divMat M D.denA) x y =
      Real.exp (-(D.T / 2 : ℝ) * (‖x‖ ^ 2 + ‖y‖ ^ 2)) * (1 / (D.denA : ℝ)) *
        ((D.f3TermsZ k L).map fun p =>
          evalZ p (D.radCoord x) (D.radCoord y) (‖x - y‖ ^ 2 + (D.bW : ℝ))).sum
  | _, [], _, _, _, _, _ => by simp [f3Rest, f3TermsZ]
  | k, M :: rest, x, y, hx, hy, hkL => by
    simp only [List.length_cons] at hkL
    have hk : k ≤ D.Ak_Z.length := by omega
    have hrec : k + 1 + rest.length ≤ D.Ak_Z.length + 1 := by omega
    simp only [List.map_cons, f3Rest, f3TermsZ, List.sum_cons]
    rw [mul_add, f3Rest_eq_eval (k + 1) rest hx hy hrec, D.map_eval_radial _ _ hx,
      D.map_eval_radial _ _ hy, bf_map_mul_left_right, ← Real.exp_add, bf_divMat_eq,
      maxDim_divMat, f3TermZ, evalZ_scaleZ, evalZ_mulPZ, evalZ_bfPZ,
      map_evalZ_powsPZ_false, map_evalZ_powsPZ_true]
    have hcheb : evalZ (solidChebUZ D.aX D.bX D.bW k)
        (D.radCoord x) (D.radCoord y) (‖x - y‖ ^ 2 + (D.bW : ℝ)) =
        (D.aX : ℝ) ^ k * solidChebU k x y :=
      evalZ_solidChebUZ D.aX D.bX D.bW k x y
    rw [hcheb]
    have hpow : ((D.aX ^ (D.Ak_Z.length - k) : ℤ) : ℝ) * (D.aX : ℝ) ^ k =
        (D.aX : ℝ) ^ D.Ak_Z.length := by
      rw [Int.cast_pow, ← pow_add, Nat.sub_add_cancel hk]
    have hexp : -(D.T / 2 : ℝ) * ‖x‖ ^ 2 + -(D.T / 2 : ℝ) * ‖y‖ ^ 2 =
        -(D.T / 2 : ℝ) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by ring
    rw [hexp]
    linear_combination
      -(Real.exp (-(D.T / 2 : ℝ) * (‖x‖ ^ 2 + ‖y‖ ^ 2)) * (1 / (D.denA : ℝ)) *
        bf (castQ M) (powsR (maxDimZ M) (D.radCoord x)) (powsR (maxDimZ M) (D.radCoord y)) *
        solidChebU k x y) * hpow

lemma f3Kernel_eq_eval {x y : Space} (hx : x ≠ 0) (hy : y ≠ 0) :
    (D.aX : ℝ) ^ D.Ak_Z.length * D.f3Kernel x y =
      Real.exp (-(D.T / 2 : ℝ) * (‖x‖ ^ 2 + ‖y‖ ^ 2)) * (1 / (D.denA : ℝ)) *
        evalZ D.f3PolyZ (D.radCoord x) (D.radCoord y) (‖x - y‖ ^ 2 + (D.bW : ℝ)) := by
  rw [f3Kernel, mul_add, AkQ, D.f3Rest_eq_eval 1 D.Ak_Z hx hy (by omega), f3PolyZ, evalZ_sumAllZ]
  simp only [List.map_cons, List.sum_cons, hx, hy, ↓reduceIte,
    D.map_eval_radial _ _ hx, D.map_eval_radial _ _ hy]
  have h0 : (D.aX : ℝ) ^ D.Ak_Z.length *
      bf D.A0Q ((0 : ℝ) :: (powsR (UniList.maxDim D.A0SubQ) (D.radCoord x)).map
        (Real.exp (-(D.T / 2 : ℝ) * ‖x‖ ^ 2) * ·))
      ((0 : ℝ) :: (powsR (UniList.maxDim D.A0SubQ) (D.radCoord y)).map
        (Real.exp (-(D.T / 2 : ℝ) * ‖y‖ ^ 2) * ·)) =
      Real.exp (-(D.T / 2 : ℝ) * (‖x‖ ^ 2 + ‖y‖ ^ 2)) * (1 / (D.denA : ℝ)) *
        evalZ (D.f3TermZ 0 D.A0SubZ) (D.radCoord x) (D.radCoord y) (‖x - y‖ ^ 2 + (D.bW : ℝ)) := by
    cases hA : D.A0_Z with
    | nil => simp [A0Q, A0SubZ, divMat, f3TermZ, bfPZ, hA]
    | cons row rows =>
      simp only [A0Q, divMat, hA, List.map_cons, bf, zero_mul, mul_zero, zero_add]
      have hsub : rows.map (List.map fun z : ℤ => (z : ℚ) / D.denA) = D.A0SubQ := by
        simp [A0SubQ, A0SubZ, divMat, hA]
      rw [hsub, bf_map_mul_left_right, ← Real.exp_add, A0SubQ, bf_divMat_eq, maxDim_divMat,
        f3TermZ, evalZ_scaleZ, evalZ_mulPZ, evalZ_bfPZ, map_evalZ_powsPZ_false,
        map_evalZ_powsPZ_true]
      have hcheb0 : evalZ (solidChebUZ D.aX D.bX D.bW 0)
          (D.radCoord x) (D.radCoord y) (‖x - y‖ ^ 2 + (D.bW : ℝ)) = 1 := by
        simp [solidChebUZ, mono]
      rw [hcheb0, Nat.sub_zero, Int.cast_pow, mul_one]
      have hexp : -(D.T / 2 : ℝ) * ‖x‖ ^ 2 + -(D.T / 2 : ℝ) * ‖y‖ ^ 2 =
          -(D.T / 2 : ℝ) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by ring
      rw [hexp]; ring
  rw [h0]; ring

/-- **Main sound verifier theorem**: if all matrix PSD checks, polynomial identities, and the
rational density ratio check pass for `D` and `δ ≥ 0`, then `ThreePointCert4 (δ : ℝ)` holds. -/
theorem threePointCert4_of_checks {δ : ℚ} (hδ : 0 ≤ δ)
    (hT : 0 < D.T) (hqR : 0 < D.qR) (hpR : D.qR < D.pR) (haX : 0 < D.aX) (hdenA : 0 < D.denA)
    (hsScale : 0 < D.sScale) (haScale : 0 < D.aScale)
    (hrow0 : ((D.A0_Z.headD []).tail).length ≤ maxDimZ D.A0SubZ)
    (hA0_psd : PSDForm D.A0Q) (hAk_psd : ∀ M ∈ D.AkQ, PSDForm M)
    (hSQ0 : PSDForm (divMat D.SQ0_Z D.denQ))
    (hSQ1 : PSDForm (divMat D.SQ1_Z D.denQ))
    (hQ_eq : UniList.checkRayBasisEq D.polyQ
      (UniList.halfLagBasis (max D.SQ0_Z.length D.SQ1_Z.length))
      (divMat D.SQ0_Z D.denQ) (divMat D.SQ1_Z D.denQ) = true)
    (hSP0 : PSDForm (divMat D.SP0_Z D.denP))
    (hSP1 : PSDForm (divMat D.SP1_Z D.denP))
    (hP_eq : UniList.checkRayBasisEq (UniList.smul (-1) (UniList.shift (D.T * D.R2) D.polyP))
      (UniList.halfLagBasis (max D.SP0_Z.length D.SP1_Z.length))
      (divMat D.SP0_Z D.denP) (divMat D.SP1_Z D.denP) = true)
    (hSN0 : PSDForm (divMat D.SN0_Z D.denN))
    (hSN1 : PSDForm (divMat D.SN1_Z D.denN))
    (hN_eq : UniList.checkIntervalBasisEq
      (UniList.smul (-1) (UniList.scaleL (D.R2 - 1) (UniList.shift 1 D.polyF30)))
      (UniList.chebIntervalBasis (max D.SN0_Z.length D.SN1_Z.length))
      (divMat D.SN0_Z D.denN) (divMat D.SN1_Z D.denN) = true)
    (hSC0 : PSDForm (divMat D.SC0_Z D.denC1))
    (hSC1 : PSDForm (divMat D.SC1_Z D.denC1))
    (hC1_eq : UniList.checkIntervalBasisEq
      (UniList.smul (-1) (UniList.scaleL (D.R2 - 1) (UniList.shift 1 D.polyCond1)))
      (UniList.chebIntervalBasis (max D.SC0_Z.length D.SC1_Z.length))
      (divMat D.SC0_Z D.denC1) (divMat D.SC1_Z D.denC1) = true)
    (hS3_psd : ∀ b ∈ D.S3, PSDForm (castQ b.2.1))
    (hC3_eq : isZeroZ (mergeZ (scaleZ D.sScale D.f3PolyZ) (scaleZ D.aScale D.sosSumZ)) = true)
    (hQ0 : 0 < D.polyQ.headD 0)
    (hratio : (D.polyP.headD 0 + D.a00) * D.T ^ 2 ≤
      16 * δ * D.polyQ.headD 0 * (3141592 / 1000000) ^ 2) :
    ThreePointCert4 (δ : ℝ) := by
  have hTpos : (0 : ℝ) < D.T := by exact_mod_cast hT
  have hqRpos : (0 : ℝ) < D.qR := by exact_mod_cast hqR
  have hR2gt1 : (1 : ℝ) < D.R2 := by
    rw [R2]; push_cast; exact (one_lt_div hqRpos).mpr (by exact_mod_cast hpR)
  have hhpos : (0 : ℝ) < (D.R2 - 1 : ℚ) := by push_cast; linarith
  set R : ℝ := Real.sqrt (D.R2 : ℝ) with hRdef
  have hRge1 : 1 ≤ R := by
    rw [hRdef, Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hRsq : R ^ 2 = (D.R2 : ℝ) := Real.sq_sqrt (by linarith)
  set aFn : ℕ → ℚ := fun k => D.a.getD k 0
  set pC : ℂ[X] :=
    ∑ k ∈ Finset.range D.a.length, ((aFn k : ℚ) : ℂ) • laguerreProfile (halfDim Space) k
  set qC : ℂ[X] :=
    ∑ k ∈ Finset.range D.a.length,
      ((-1 : ℂ) ^ k * ((aFn k : ℚ) : ℂ)) • laguerreProfile (halfDim Space) k
  have hpC : pC = UniList.toPolyC D.polyP := by rw [polyP, UniList.toPolyC_lagSum]
  have hqC : qC = UniList.toPolyC D.polyQ := by rw [polyQ, UniList.toPolyC_lagSum]; push_cast; rfl
  set g : 𝓢(Space, ℂ) := polyGaussC pC
  have hFg : 𝓕 (⇑g) = ⇑(polyGaussC qC : 𝓢(Space, ℂ)) := by
    rw [← SchwartzMap.fourier_coe]
    exact congrArg (⇑) (fourier_laguerreSum (V := Space) (Finset.range D.a.length)
      fun k => ((aFn k : ℚ) : ℂ))
  set r : ℝ := Real.sqrt ((D.T : ℝ) / Real.pi)
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos hTpos Real.pi_pos)
  have hr2 : r ^ 2 = (D.T : ℝ) / Real.pi := Real.sq_sqrt (div_pos hTpos Real.pi_pos).le
  set A := scaleEquiv r hr.ne'
  set f₂ : 𝓢(Space, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A g
  have hf₂ : ∀ x, f₂ x = g (r • x) := fun _ => rfl
  have hgx : ∀ x : Space,
      g x = ((UniList.eval D.polyP (radVar x) * Real.exp (-radVar x) : ℝ) : ℂ) :=
    fun x => by rw [polyGaussC_apply, hpC, UniList.eval_toPolyC]; push_cast; rfl
  have hqx : ∀ x : Space, (polyGaussC qC : 𝓢(Space, ℂ)) x =
      ((UniList.eval D.polyQ (radVar x) * Real.exp (-radVar x) : ℝ) : ℂ) :=
    fun x => by rw [polyGaussC_apply, hqC, UniList.eval_toPolyC]; push_cast; rfl
  have hrad_scale : ∀ x : Space, radVar (r • x) = (D.T : ℝ) * ‖x‖ ^ 2 := fun x => by
    rw [radVar, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow, hr2]
    field_simp
  have hf₂_re : ∀ x : Space,
      (f₂ x).re = UniList.eval D.polyP ((D.T : ℝ) * ‖x‖ ^ 2) *
        Real.exp (-((D.T : ℝ) * ‖x‖ ^ 2)) := fun x => by
    rw [hf₂, hgx, Complex.ofReal_re, hrad_scale]
  have hdet : latticeDet A = r ^ 4 := by rw [latticeDet_scaleEquiv, abs_of_pos hr]
  have hFf₂_re : ∀ ξ, (𝓕 (⇑f₂) ξ).re =
      (r ^ 4)⁻¹ * (UniList.eval D.polyQ (radVar (dualMap A ξ)) *
        Real.exp (-radVar (dualMap A ξ))) := by
    intro ξ
    have h := fourier_comp_continuousLinearEquiv A (⇑g) ξ
    rw [hdet] at h
    change 𝓕 (⇑g ∘ ⇑A) ξ = _ at h
    rw [show (⇑f₂ : Space → ℂ) = ⇑g ∘ ⇑A from rfl, h, hFg, hqx, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.ofReal_re]
  have hrad0 : radVar (0 : Space) = 0 := by simp [radVar]
  have hd0 : dualMap A 0 = 0 := map_zero _
  refine ⟨R, f₂, D.f3Kernel, hRge1, D.isPositiveDefiniteKernel_f3Kernel hA0_psd hAk_psd,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz1 hzR
    have hzne : z ≠ 0 := fun h => by subst h; simp at hz1; linarith
    have hX1 : 1 ≤ ‖z‖ ^ 2 := one_le_pow₀ hz1
    have hXR : ‖z‖ ^ 2 ≤ (D.R2 : ℝ) := by
      have := pow_le_pow_left₀ (by linarith) hzR 2
      rwa [hRsq] at this
    set t : ℝ := (‖z‖ ^ 2 - 1) / ((D.R2 - 1 : ℚ) : ℝ)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hhpos.le
    have ht1 : t ≤ 1 := by rw [div_le_one hhpos]; push_cast; linarith
    have hXt : (1 : ℝ) + ((D.R2 - 1 : ℚ) : ℝ) * t = ‖z‖ ^ 2 := by
      simp only [t]; field_simp; ring
    have hf30_nonpos : UniList.eval D.polyF30 (‖z‖ ^ 2) ≤ 0 := by
      have h := UniList.eval_nonneg_of_checkIntervalBasisEq hN_eq hSN0 hSN1 ht0 ht1
      rw [UniList.eval_smul, UniList.eval_scaleL, UniList.eval_shift] at h
      push_cast at h ⊢
      rw [show (1 : ℝ) + ((D.R2 : ℝ) - 1) * t = ‖z‖ ^ 2 by simpa using hXt] at h
      linarith
    have hC1_nonpos : UniList.eval D.polyCond1 (‖z‖ ^ 2) ≤ 0 := by
      have h := UniList.eval_nonneg_of_checkIntervalBasisEq hC1_eq hSC0 hSC1 ht0 ht1
      rw [UniList.eval_smul, UniList.eval_scaleL, UniList.eval_shift] at h
      push_cast at h ⊢
      rw [show (1 : ℝ) + ((D.R2 : ℝ) - 1) * t = ‖z‖ ^ 2 by simpa using hXt] at h
      linarith
    have hexp_le : UniList.eval (UniList.expList D.Mexp) ((D.T / 2 : ℝ) * ‖z‖ ^ 2) ≤
        Real.exp ((D.T / 2 : ℝ) * ‖z‖ ^ 2) :=
      UniList.eval_expList_le D.Mexp (by positivity)
    rw [hf₂_re, D.f3Kernel_nonzero_zero hrow0 hzne, D.f3Kernel_zero_nonzero hrow0 hzne,
      D.f3Kernel_self hzne]
    have hfactor : UniList.eval D.polyP ((D.T : ℝ) * ‖z‖ ^ 2) * Real.exp (-((D.T : ℝ) * ‖z‖ ^ 2)) +
        Real.exp (-(D.T / 2 : ℝ) * ‖z‖ ^ 2) * UniList.eval D.polyF30 (‖z‖ ^ 2) +
        Real.exp (-(D.T / 2 : ℝ) * ‖z‖ ^ 2) * UniList.eval D.polyF30 (‖z‖ ^ 2) +
        Real.exp (-(D.T : ℝ) * ‖z‖ ^ 2) * UniList.eval D.polyF3Diag (‖z‖ ^ 2) =
        Real.exp (-((D.T : ℝ) * ‖z‖ ^ 2)) *
          (UniList.eval D.polyP ((D.T : ℝ) * ‖z‖ ^ 2) +
            2 * UniList.eval D.polyF30 (‖z‖ ^ 2) * Real.exp ((D.T / 2 : ℝ) * ‖z‖ ^ 2) +
            UniList.eval D.polyF3Diag (‖z‖ ^ 2)) := by
      have hE : Real.exp (-((D.T : ℝ) * ‖z‖ ^ 2)) * Real.exp ((D.T / 2 : ℝ) * ‖z‖ ^ 2) =
          Real.exp (-(D.T / 2 : ℝ) * ‖z‖ ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hE2 : -(D.T : ℝ) * ‖z‖ ^ 2 = -((D.T : ℝ) * ‖z‖ ^ 2) := by ring
      rw [hE2]
      linear_combination -2 * UniList.eval D.polyF30 (‖z‖ ^ 2) * hE
    rw [hfactor]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have hpoly : UniList.eval D.polyCond1 (‖z‖ ^ 2) =
        UniList.eval D.polyP ((D.T : ℝ) * ‖z‖ ^ 2) +
        2 * UniList.eval D.polyF30 (‖z‖ ^ 2) *
          UniList.eval (UniList.expList D.Mexp) ((D.T / 2 : ℝ) * ‖z‖ ^ 2) +
        UniList.eval D.polyF3Diag (‖z‖ ^ 2) := by
      simp only [polyCond1, UniList.eval_add, UniList.eval_scaleL, UniList.eval_smul,
        UniList.eval_mul]
      push_cast; ring
    have hmul : 2 * UniList.eval D.polyF30 (‖z‖ ^ 2) * Real.exp ((D.T / 2 : ℝ) * ‖z‖ ^ 2) ≤
        2 * UniList.eval D.polyF30 (‖z‖ ^ 2) *
          UniList.eval (UniList.expList D.Mexp) ((D.T / 2 : ℝ) * ‖z‖ ^ 2) :=
      mul_le_mul_of_nonpos_left hexp_le (by linarith)
    linarith
  · intro z hzR
    rw [hf₂_re]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
    have hXge : (D.R2 : ℝ) ≤ ‖z‖ ^ 2 := by
      have := pow_le_pow_left₀ (by linarith) hzR.le 2
      rwa [hRsq] at this
    have hv : 0 ≤ (D.T : ℝ) * ‖z‖ ^ 2 - (D.T * D.R2 : ℚ) := by push_cast; nlinarith
    have h := UniList.eval_nonneg_of_checkRayBasisEq hP_eq hSP0 hSP1 hv
    rw [UniList.eval_smul, UniList.eval_shift] at h
    push_cast at h ⊢
    rw [show (D.T : ℝ) * (D.R2 : ℝ) + ((D.T : ℝ) * ‖z‖ ^ 2 - (D.T : ℝ) * (D.R2 : ℝ)) =
      (D.T : ℝ) * ‖z‖ ^ 2 by ring] at h
    linarith
  · intro u v hu1 huR hv1 hvR huv
    have hune : u ≠ 0 := fun h => by subst h; simp at hu1; linarith
    have hvne : v ≠ 0 := fun h => by subst h; simp at hv1; linarith
    have huR2 : ‖u‖ ^ 2 ≤ (D.pR : ℝ) / D.qR := by
      have := pow_le_pow_left₀ (by linarith) huR 2
      rw [hRsq, R2] at this; exact_mod_cast this
    have hvR2 : ‖v‖ ^ 2 ≤ (D.pR : ℝ) / D.qR := by
      have := pow_le_pow_left₀ (by linarith) hvR 2
      rw [hRsq, R2] at this; exact_mod_cast this
    have haXpos : (0 : ℝ) < D.aX := by exact_mod_cast haX
    have haXpow : (0 : ℝ) < (D.aX : ℝ) ^ D.Ak_Z.length := by positivity
    have hscaled : (D.aX : ℝ) ^ D.Ak_Z.length * D.f3Kernel u v ≤ 0 := by
      rw [D.f3Kernel_eq_eval hune hvne]
      have hdenApos : (0 : ℝ) < D.denA := by exact_mod_cast hdenA
      refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
      have hz := evalZ_eq_zero_of_isZeroZ hC3_eq
        (D.radCoord u) (D.radCoord v) (‖u - v‖ ^ 2 + (D.bW : ℝ))
      rw [evalZ_mergeZ, evalZ_scaleZ, evalZ_scaleZ] at hz
      have hsos : 0 ≤ evalZ D.sosSumZ
          (D.radCoord u) (D.radCoord v) (‖u - v‖ ^ 2 + (D.bW : ℝ)) := by
        rw [sosSumZ, evalZ_sumAllZ, List.map_map]
        refine List.sum_nonneg fun z hzmem => ?_
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hzmem
        exact evalZ_sosBlockUZ_nonneg D.pR D.qR D.aX D.bX D.bW hqRpos haXpos
          hu1 huR2 hv1 hvR2 huv b.1 b.2.1 b.2.2 (hS3_psd b hb)
      have hsS : (0 : ℝ) < D.sScale := by exact_mod_cast hsScale
      have haS : (0 : ℝ) < D.aScale := by exact_mod_cast haScale
      nlinarith
    by_contra hpos
    push Not at hpos
    linarith [mul_pos haXpow hpos]
  · intro ξ
    rw [hFf₂_re]
    have hQnn := UniList.eval_nonneg_of_checkRayBasisEq hQ_eq hSQ0 hSQ1
      (by unfold radVar; positivity : 0 ≤ radVar (dualMap A ξ))
    exact mul_nonneg (by positivity) (mul_nonneg hQnn (Real.exp_pos _).le)
  · rw [hFf₂_re, hd0, hrad0, UniList.eval_zero, neg_zero, Real.exp_zero, mul_one]
    exact mul_pos (by positivity) (by exact_mod_cast hQ0)
  · rw [hFf₂_re, hd0, hrad0, UniList.eval_zero, neg_zero, Real.exp_zero, mul_one,
      hf₂_re 0, norm_zero, sq, mul_zero, mul_zero, neg_zero, Real.exp_zero, mul_one,
      UniList.eval_zero, D.f3Kernel_zero_zero]
    have hr4 : r ^ 4 = ((D.T : ℝ) / Real.pi) ^ 2 := by rw [← hr2]; ring
    rw [hr4]
    have hpi : (3141592 / 1000000 : ℝ) < Real.pi := by
      have := Real.pi_gt_d6; norm_num at this ⊢; linarith
    have hratioR := (Rat.cast_le (K := ℝ)).mpr hratio
    push_cast at hratioR
    have hQ0R : (0 : ℝ) < (D.polyQ.headD 0 : ℚ) := by exact_mod_cast hQ0
    have hpi2 : (3141592 / 1000000 : ℝ) ^ 2 ≤ Real.pi ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hpi.le 2
    have hδnn : (0 : ℝ) ≤ δ := by exact_mod_cast hδ
    have key : (((D.polyP.headD 0 : ℚ) : ℝ) + (D.a00 : ℝ)) * (D.T : ℝ) ^ 2 ≤
        16 * (δ : ℝ) * ((D.polyQ.headD 0 : ℚ) : ℝ) * Real.pi ^ 2 :=
      hratioR.trans (by gcongr)
    rw [div_pow, inv_div, ← sub_nonneg]
    have hT2 : (0 : ℝ) < (D.T : ℝ) ^ 2 := by positivity
    rw [show 16 * (δ : ℝ) * (Real.pi ^ 2 / (D.T : ℝ) ^ 2 * ((D.polyQ.headD 0 : ℚ) : ℝ)) -
        (((D.polyP.headD 0 : ℚ) : ℝ) + (D.a00 : ℝ)) =
        (16 * (δ : ℝ) * ((D.polyQ.headD 0 : ℚ) : ℝ) * Real.pi ^ 2 -
          (((D.polyP.headD 0 : ℚ) : ℝ) + (D.a00 : ℝ)) * (D.T : ℝ) ^ 2) / (D.T : ℝ) ^ 2 by
      field_simp]
    exact div_nonneg (by linarith) hT2.le

end ThreePointData

end MathlibExt.Geometry.ThreePointCertCheck
