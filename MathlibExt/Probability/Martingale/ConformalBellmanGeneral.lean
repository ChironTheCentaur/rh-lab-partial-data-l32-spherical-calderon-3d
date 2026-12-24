/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.BeurlingAhlforsInterpolation
public import MathlibExt.Probability.Martingale.BurkholderConformalFourier
public import MathlibExt.Probability.Martingale.BurkholderConformalNearFar

/-!
# Generic conformal Bellman function framework for the Beurling–Ahlfors transform

Any smooth radial Bellman function `Φ : ℝ → ℝ → ℝ` on `(0, ∞) × (0, ∞)` (continuous on `ℝ × ℝ`)
that satisfies:
1. the smoothed conformal Hessian inequality under `‖κ‖ ≤ 1` (`2 s ≤ X + Y`),
2. the majorization `b^p - K^p a^p ≤ lam * Φ a b` on `a, b ≥ 0` with `lam > 0`, `K > 0`, and
3. the start condition `Φ a 0 ≤ 0` for `a ≥ 0`

yields the admissible `L^p` bound `IsBound p (2 * K)` for the Beurling–Ahlfors transform `B` on `ℂ`.

The discrete walk, tail, near/far split, Fourier limit, complex `L^p`–`L^q` duality, and density
transfer from `BurkholderConformal*` and `BeurlingAhlforsConformalBound` are reused directly.
The main entry points are:

* `ConformalBellman`: bundled radial Bellman function with its partial derivatives and inequalities.
* `smoothForm_nonpos_of_dual`: exact Lagrangian dual criterion reducing `smoothForm ≤ 0` to four
  one-variable inequalities with no square roots or case splits on `m` or `σ`.
* `ConformalBellman.isBound_two_mul`: `IsBound p (2 * K)` for the Beurling–Ahlfors transform.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Probability.Martingale.ConformalBellmanGeneral

open Complex ComplexConjugate Filter MeasureTheory Set Topology
open scoped FourierTransform ENNReal

open MathlibExt.Analysis.BeurlingAhlfors MathlibExt.Analysis.BeurlingAhlforsMartingaleBound
open MathlibExt.Analysis.BeurlingAhlforsConformalBound
open MathlibExt.Analysis.BeurlingAhlforsInterpolation
open MathlibExt.Probability.Martingale.BurkholderConformal

/-! ### Exact Lagrangian dual criterion for `smoothForm ≤ 0` -/

/-- **Exact Lagrangian dual criterion for the smoothed conformal Hessian form.**
If `lam ≥ 0` and `mu > 0` satisfy the four algebraic inequalities
`A + mu + lam ≤ 0`, `B + lam ≤ 0`, `E - lam ≤ 0`, and `(D + E - 2 * lam) * mu + C ^ 2 ≤ 0`,
then the smoothed conformal form is nonpositive for all `X, Y, s ≥ 0`, `σ ∈ [0, 1]`,
`m² ≤ (1 - σ) X s`, and `2 s ≤ X + Y`. -/
theorem smoothForm_nonpos_of_dual {A B C D E X Y m s σ lam mu : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hs : 0 ≤ s) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hm : m ^ 2 ≤ (1 - σ) * X * s) (hsub : 2 * s ≤ X + Y)
    (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (h1 : A + mu + lam ≤ 0) (h2 : B + lam ≤ 0) (h3 : E - lam ≤ 0)
    (h4 : (D + E - 2 * lam) * mu + C ^ 2 ≤ 0) :
    A * X + B * Y + 2 * C * m + ((1 - σ) * D + (1 + σ) * E) * s ≤ 0 := by
  set w := 1 - σ with hw
  have hw0 : 0 ≤ w := by linarith
  have hw1 : w ≤ 1 := by linarith
  have h1w : 0 ≤ 1 - w := by linarith
  have hcs_rhs_nn : 0 ≤ mu ^ 2 * X + C ^ 2 * (w * s) := by positivity
  have hcs_sq : (2 * C * m * mu) ^ 2 ≤ (mu ^ 2 * X + C ^ 2 * (w * s)) ^ 2 := by
    have hdiff : (mu ^ 2 * X + C ^ 2 * (w * s)) ^ 2 - (2 * C * m * mu) ^ 2 =
        (mu ^ 2 * X - C ^ 2 * (w * s)) ^ 2 + 4 * mu ^ 2 * C ^ 2 * (w * X * s - m ^ 2) := by
      ring
    have hnn : 0 ≤ 4 * mu ^ 2 * C ^ 2 * (w * X * s - m ^ 2) :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith [sq_nonneg (mu ^ 2 * X - C ^ 2 * (w * s))]
  have hcs : 2 * C * m * mu ≤ mu ^ 2 * X + C ^ 2 * (w * s) := by
    have habs : |2 * C * m * mu| ≤ |mu ^ 2 * X + C ^ 2 * (w * s)| := sq_le_sq.mp hcs_sq
    rw [abs_of_nonneg hcs_rhs_nn] at habs
    exact (le_abs_self _).trans habs
  have hsub_term : 0 ≤ mu * lam * (X + Y - 2 * s) :=
    mul_nonneg (mul_nonneg hmu.le hlam) (by linarith)
  have ht1 : mu * (A + mu + lam) * X ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hmu.le h1) hX
  have ht2 : mu * (B + lam) * Y ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hmu.le h2) hY
  have ht3 : 2 * (1 - w) * mu * (E - lam) * s ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) h3) hs
  have ht4 : w * ((D + E - 2 * lam) * mu + C ^ 2) * s ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hw0 h4) hs
  have hid :
      mu * (A * X + B * Y + 2 * C * m + (w * D + (1 + σ) * E) * s)
        + (mu ^ 2 * X + C ^ 2 * (w * s) - 2 * C * m * mu)
        + mu * lam * (X + Y - 2 * s)
      = mu * (A + mu + lam) * X + mu * (B + lam) * Y
        + 2 * (1 - w) * mu * (E - lam) * s
        + w * ((D + E - 2 * lam) * mu + C ^ 2) * s := by
    rw [hw]
    ring
  have hmul : mu * (A * X + B * Y + 2 * C * m + (w * D + (1 + σ) * E) * s) ≤ 0 := by
    linarith
  exact nonpos_of_mul_nonpos_right hmul hmu

/-! ### Bundled radial Bellman function -/

/-- A radial conformal Bellman function `Φ(a, b)` certifying `‖B‖_p ≤ 2 K` via left-side
conformal subordination (`‖κ‖ ≤ 1`, i.e., `2 s ≤ X + Y`). -/
structure ConformalBellman (p K : ℝ) where
  /-- The radial Bellman function `Φ(a, b)`. -/
  Φ : ℝ → ℝ → ℝ
  /-- The divided radial derivative `Φ_a(a, b) / a`. -/
  Φa1 : ℝ → ℝ → ℝ
  /-- The second radial `a`-derivative `Φ_aa(a, b)`. -/
  Φaa : ℝ → ℝ → ℝ
  /-- The mixed partial derivative `Φ_ab(a, b)`. -/
  Φab : ℝ → ℝ → ℝ
  /-- The radial `b`-derivative `Φ_b(a, b)`. -/
  Φb : ℝ → ℝ → ℝ
  /-- The second radial `b`-derivative `Φ_bb(a, b)`. -/
  Φbb : ℝ → ℝ → ℝ
  /-- Positive majorization scale factor. -/
  lam : ℝ
  hlam : 0 < lam
  hK : 0 < K
  hp : 2 ≤ p
  cont_Φ : Continuous fun q : ℝ × ℝ => Φ q.1 q.2
  cont_Φa1 : ∀ a b, 0 < a → 0 < b → ContinuousAt (fun q : ℝ × ℝ => Φa1 q.1 q.2) (a, b)
  cont_Φaa : ∀ a b, 0 < a → 0 < b → ContinuousAt (fun q : ℝ × ℝ => Φaa q.1 q.2) (a, b)
  cont_Φab : ∀ a b, 0 < a → 0 < b → ContinuousAt (fun q : ℝ × ℝ => Φab q.1 q.2) (a, b)
  cont_Φb : ∀ a b, 0 < a → 0 < b → ContinuousAt (fun q : ℝ × ℝ => Φb q.1 q.2) (a, b)
  cont_Φbb : ∀ a b, 0 < a → 0 < b → ContinuousAt (fun q : ℝ × ℝ => Φbb q.1 q.2) (a, b)
  deriv_Φ : ∀ {f g : ℝ → ℝ} {f' g' t : ℝ}, HasDerivAt f f' t → HasDerivAt g g' t →
    0 < f t → 0 < g t →
    HasDerivAt (fun s => Φ (f s) (g s))
      (f' * (f t * Φa1 (f t) (g t)) + g' * Φb (f t) (g t)) t
  deriv_Φa : ∀ {f g : ℝ → ℝ} {f' g' t : ℝ}, HasDerivAt f f' t → HasDerivAt g g' t →
    0 < f t → 0 < g t →
    HasDerivAt (fun s => f s * Φa1 (f s) (g s))
      (f' * Φaa (f t) (g t) + g' * Φab (f t) (g t)) t
  deriv_Φb : ∀ {f g : ℝ → ℝ} {f' g' t : ℝ}, HasDerivAt f f' t → HasDerivAt g g' t →
    0 < f t → 0 < g t →
    HasDerivAt (fun s => Φb (f s) (g s))
      (f' * Φab (f t) (g t) + g' * Φbb (f t) (g t)) t
  smoothForm_nonpos : ∀ {a b X Y m s σ : ℝ}, 0 < a → 0 < b → 0 ≤ X → 0 ≤ Y → 0 ≤ s →
    0 ≤ σ → σ ≤ 1 → m ^ 2 ≤ (1 - σ) * X * s → 2 * s ≤ X + Y →
    Φaa a b * X + Φa1 a b * Y + 2 * Φab a b * m +
      ((1 - σ) * Φbb a b + (1 + σ) * (Φb a b / b)) * s ≤ 0
  majorizes : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → b ^ p - K ^ p * a ^ p ≤ lam * Φ a b
  zero_right_nonpos : ∀ a : ℝ, 0 ≤ a → Φ a 0 ≤ 0

namespace ConformalBellman

variable {p K : ℝ} (B : ConformalBellman p K)
include B

/-- The radial function `U(x, y) = Φ(|x|, |y|)`. -/
def radU (x y : ℂ) : ℝ := B.Φ ‖x‖ ‖y‖

/-- The smoothed function `U_η(x, y) = Φ(√(|x|² + η²), √(|y|² + η²))`. -/
def smoothU (η : ℝ) (x y : ℂ) : ℝ := B.Φ (smoothNorm η x) (smoothNorm η y)

/-- The Hessian of `U_η` along `(H, K)`. -/
def hessFormη (η : ℝ) (x y H K' : ℂ) : ℝ :=
  let a := smoothNorm η x
  let b := smoothNorm η y
  B.Φaa a b * radη η x H ^ 2 + B.Φa1 a b * (‖H‖ ^ 2 - radη η x H ^ 2)
    + 2 * B.Φab a b * (radη η x H * radη η y K') + B.Φbb a b * radη η y K' ^ 2
    + B.Φb a b / b * (‖K'‖ ^ 2 - radη η y K' ^ 2)

/-- The first derivative of `t ↦ U_η(x + tH, y + tK')`. -/
def lineUη1 (η : ℝ) (x y H K' : ℂ) (t : ℝ) : ℝ :=
  radη η (x + t * H) H * (smoothNorm η (x + t * H) *
      B.Φa1 (smoothNorm η (x + t * H)) (smoothNorm η (y + t * K')))
    + radη η (y + t * K') K' * B.Φb (smoothNorm η (x + t * H)) (smoothNorm η (y + t * K'))

lemma sum_hessFormη_nonpos {ι : Type*} (s : Finset ι) (w : ι → ℝ) (H K' : ι → ℂ)
    {η : ℝ} (hη : η ≠ 0) (x y : ℂ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hK : ∑ i ∈ s, (w i : ℂ) * K' i ^ 2 = 0)
    (hsub : ∑ i ∈ s, w i * ‖K' i‖ ^ 2 ≤ ∑ i ∈ s, w i * ‖H i‖ ^ 2) :
    ∑ i ∈ s, w i * B.hessFormη η x y (H i) (K' i) ≤ 0 := by
  set a := smoothNorm η x
  set b := smoothNorm η y
  have ha : 0 < a := smoothNorm_pos hη x
  have hb : 0 < b := smoothNorm_pos hη y
  have hv := sum_radη_sq_eq s w K' hη y hK
  have heq : ∑ i ∈ s, w i * B.hessFormη η x y (H i) (K' i) =
      B.Φaa a b * (∑ i ∈ s, w i * radη η x (H i) ^ 2)
      + B.Φa1 a b * (∑ i ∈ s, w i * (‖H i‖ ^ 2 - radη η x (H i) ^ 2))
      + 2 * B.Φab a b * (∑ i ∈ s, w i * (radη η x (H i) * radη η y (K' i)))
      + ((1 - η ^ 2 / b ^ 2) * B.Φbb a b + (1 + η ^ 2 / b ^ 2) * (B.Φb a b / b))
        * ((∑ i ∈ s, w i * ‖K' i‖ ^ 2) / 2) := by
    calc ∑ i ∈ s, w i * B.hessFormη η x y (H i) (K' i)
        = B.Φaa a b * ∑ i ∈ s, w i * radη η x (H i) ^ 2
          + B.Φa1 a b * ∑ i ∈ s, w i * (‖H i‖ ^ 2 - radη η x (H i) ^ 2)
          + 2 * B.Φab a b * ∑ i ∈ s, w i * (radη η x (H i) * radη η y (K' i))
          + (B.Φbb a b - B.Φb a b / b) * ∑ i ∈ s, w i * radη η y (K' i) ^ 2
          + B.Φb a b / b * ∑ i ∈ s, w i * ‖K' i‖ ^ 2 := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by unfold hessFormη; ring
      _ = _ := by rw [hv]; ring
  rw [heq]
  have hb2 : 0 < b ^ 2 := by positivity
  have hσ1 : η ^ 2 / b ^ 2 ≤ 1 := by
    rw [div_le_one hb2, show b ^ 2 = ‖y‖ ^ 2 + η ^ 2 from smoothNorm_sq y]
    nlinarith [sq_nonneg ‖y‖]
  apply B.smoothForm_nonpos ha hb
  · exact Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  · exact Finset.sum_nonneg fun i hi =>
      mul_nonneg (hw i hi) (sub_nonneg.mpr (radη_sq_le η x (H i)))
  · exact div_nonneg (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
      zero_le_two
  · positivity
  · exact hσ1
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => √(w i) * radη η x (H i))
      (fun i => √(w i) * radη η y (K' i))
    have e : ∀ i ∈ s, √(w i) * radη η x (H i) * (√(w i) * radη η y (K' i)) =
        w i * (radη η x (H i) * radη η y (K' i)) := fun i hi => by
      have := Real.mul_self_sqrt (hw i hi)
      linear_combination (radη η x (H i) * radη η y (K' i)) * this
    have e2 : ∀ (z : ℂ) (G : ι → ℂ), ∀ i ∈ s,
        (√(w i) * radη η z (G i)) ^ 2 = w i * radη η z (G i) ^ 2 := fun z G i hi => by
      rw [mul_pow, Real.sq_sqrt (hw i hi)]
    rw [Finset.sum_congr rfl e, Finset.sum_congr rfl (e2 x H),
      Finset.sum_congr rfl (e2 y K'), hv] at hcs
    linarith
  · have hH : ∑ i ∈ s, w i * radη η x (H i) ^ 2 + ∑ i ∈ s, w i * (‖H i‖ ^ 2 - radη η x (H i) ^ 2)
        = ∑ i ∈ s, w i * ‖H i‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hH]
    linarith

lemma sum_hessFormη_step_nonpos {η : ℝ} (hη : η ≠ 0) (x y α β γ κ : ℂ) (hκ : ‖κ‖ ≤ 1) :
    ∑ j, B.hessFormη η x y (stepH α β γ j) (stepK κ α j) ≤ 0 := by
  have hκ2 : ‖κ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg κ]
  have h := B.sum_hessFormη_nonpos Finset.univ (fun _ => (1 : ℝ)) (stepH α β γ) (stepK κ α) hη
    x y (fun _ _ => zero_le_one) (sum_stepK_sq κ α) (by
      rw [sum_norm_stepK_sq, sum_norm_stepH_sq]
      nlinarith [sq_nonneg ‖α‖, sq_nonneg ‖β‖, sq_nonneg ‖γ‖])
  simpa using h

lemma hasDerivAt_smoothU_line {η : ℝ} (hη : η ≠ 0) (x y H K' : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => B.smoothU η (x + t * H) (y + t * K')) (B.lineUη1 η x y H K' t) t :=
  B.deriv_Φ (hasDerivAt_smoothNorm_line hη x H t) (hasDerivAt_smoothNorm_line hη y K' t)
    (smoothNorm_pos hη _) (smoothNorm_pos hη _)

lemma hasDerivAt_lineUη1 {η : ℝ} (hη : η ≠ 0) (x y H K' : ℂ) (t : ℝ) :
    HasDerivAt (B.lineUη1 η x y H K') (B.hessFormη η (x + t * H) (y + t * K') H K') t := by
  have hA := hasDerivAt_smoothNorm_line hη x H t
  have hB := hasDerivAt_smoothNorm_line hη y K' t
  have ha := smoothNorm_pos hη (x + t * H)
  have hb := smoothNorm_pos hη (y + t * K')
  have h := ((hasDerivAt_radη_line hη x H t).mul (B.deriv_Φa hA hB ha hb)).add
    ((hasDerivAt_radη_line hη y K' t).mul (B.deriv_Φb hA hB ha hb))
  convert h using 1
  · ext s; rfl
  unfold hessFormη
  simp only
  field_simp
  ring

lemma continuous_hessFormη {η : ℝ} (hη : η ≠ 0) :
    Continuous fun q : ℂ × ℂ × ℂ × ℂ => B.hessFormη η q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  rw [continuous_iff_continuousAt]
  intro q
  have ha := smoothNorm_pos hη q.1
  have hb := smoothNorm_pos hη q.2.1
  let pair : ℂ × ℂ × ℂ × ℂ → ℝ × ℝ := fun r => (smoothNorm η r.1, smoothNorm η r.2.1)
  have hpair : Continuous pair :=
    ((continuous_smoothNorm η).comp continuous_fst).prodMk
      ((continuous_smoothNorm η).comp (continuous_fst.comp continuous_snd))
  have hΦaa : ContinuousAt (fun r : ℂ × ℂ × ℂ × ℂ => B.Φaa (smoothNorm η r.1) (smoothNorm η r.2.1))
      q := ContinuousAt.comp (g := fun p : ℝ × ℝ => B.Φaa p.1 p.2) (f := pair)
        (B.cont_Φaa _ _ ha hb) hpair.continuousAt
  have hΦa1 : ContinuousAt (fun r : ℂ × ℂ × ℂ × ℂ => B.Φa1 (smoothNorm η r.1) (smoothNorm η r.2.1))
      q := ContinuousAt.comp (g := fun p : ℝ × ℝ => B.Φa1 p.1 p.2) (f := pair)
        (B.cont_Φa1 _ _ ha hb) hpair.continuousAt
  have hΦab : ContinuousAt (fun r : ℂ × ℂ × ℂ × ℂ => B.Φab (smoothNorm η r.1) (smoothNorm η r.2.1))
      q := ContinuousAt.comp (g := fun p : ℝ × ℝ => B.Φab p.1 p.2) (f := pair)
        (B.cont_Φab _ _ ha hb) hpair.continuousAt
  have hΦbb : ContinuousAt (fun r : ℂ × ℂ × ℂ × ℂ => B.Φbb (smoothNorm η r.1) (smoothNorm η r.2.1))
      q := ContinuousAt.comp (g := fun p : ℝ × ℝ => B.Φbb p.1 p.2) (f := pair)
        (B.cont_Φbb _ _ ha hb) hpair.continuousAt
  have hΦb : ContinuousAt (fun r : ℂ × ℂ × ℂ × ℂ => B.Φb (smoothNorm η r.1) (smoothNorm η r.2.1))
      q := ContinuousAt.comp (g := fun p : ℝ × ℝ => B.Φb p.1 p.2) (f := pair)
        (B.cont_Φb _ _ ha hb) hpair.continuousAt
  have hradH : ContinuousAt (fun r : ℂ × ℂ × ℂ × ℂ => radη η r.1 r.2.2.1) q := by
    unfold radη
    have c1 := continuous_smoothNorm η
    have c2 := Complex.continuous_re
    have c3 := Complex.continuous_conj
    fun_prop (disch := exact ha.ne')
  have hradK : ContinuousAt (fun r : ℂ × ℂ × ℂ × ℂ => radη η r.2.1 r.2.2.2) q := by
    unfold radη
    have c1 := continuous_smoothNorm η
    have c2 := Complex.continuous_re
    have c3 := Complex.continuous_conj
    fun_prop (disch := exact hb.ne')
  have hnormH : ContinuousAt (fun r : ℂ × ℂ × ℂ × ℂ => ‖r.2.2.1‖ ^ 2) q := by fun_prop
  have hnormK : ContinuousAt (fun r : ℂ × ℂ × ℂ × ℂ => ‖r.2.2.2‖ ^ 2) q := by fun_prop
  have hsmB : ContinuousAt (fun r : ℂ × ℂ × ℂ × ℂ => smoothNorm η r.2.1) q :=
    (continuous_smoothNorm η).continuousAt.comp (continuous_fst.comp continuous_snd).continuousAt
  unfold hessFormη
  exact ((((hΦaa.mul (hradH.pow 2)).add (hΦa1.mul (hnormH.sub (hradH.pow 2)))).add
    ((continuousAt_const.mul hΦab).mul (hradH.mul hradK))).add
    (hΦbb.mul (hradK.pow 2))).add ((hΦb.div hsmB hb.ne').mul (hnormK.sub (hradK.pow 2)))

lemma hessFormη_smul (η : ℝ) (x y H K' : ℂ) (h : ℝ) :
    B.hessFormη η x y (h * H) (h * K') = h ^ 2 * B.hessFormη η x y H K' := by
  unfold hessFormη
  simp only [radη_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

lemma hessFormη_unif {η : ℝ} (hη : η ≠ 0) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y H K' : ℂ, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖H‖ ≤ R → ‖K'‖ ≤ R → ∀ t : ℝ, |t| ≤ δ →
      B.hessFormη η (x + t * H) (y + t * K') H K' ≤ B.hessFormη η x y H K' + ε := by
  set S : Set (ℂ × ℂ × ℂ × ℂ) := Metric.closedBall 0 (R + R)
  have hU := (isCompact_closedBall (0 : ℂ × ℂ × ℂ × ℂ) (R + R)).uniformContinuousOn_of_continuous
    (B.continuous_hessFormη hη).continuousOn
  obtain ⟨d, hd, hdU⟩ := Metric.uniformContinuousOn_iff.mp hU ε hε
  have hR : ∀ q : ℂ × ℂ × ℂ × ℂ, ‖q.1‖ ≤ R + R → ‖q.2.1‖ ≤ R + R → ‖q.2.2.1‖ ≤ R + R →
      ‖q.2.2.2‖ ≤ R + R → q ∈ S := fun q h1 h2 h3 h4 => by
    simp only [S, Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le h1 (max_le h2 (max_le h3 h4))
  have hR1 : 0 < |R| + 1 := by positivity
  refine ⟨min 1 (d / (|R| + 1) / 2), by positivity, ?_⟩
  intro x y H K' hx hy hH hK t ht
  have hR0 : 0 ≤ R := (norm_nonneg x).trans hx
  have ht1 : |t| ≤ 1 := ht.trans (min_le_left _ _)
  have htd : |t| * R < d := by
    have h2 : |t| ≤ d / (|R| + 1) / 2 := ht.trans (min_le_right _ _)
    rw [abs_of_nonneg hR0] at hR1 h2
    calc |t| * R ≤ d / (R + 1) / 2 * R := mul_le_mul_of_nonneg_right h2 hR0
      _ = d / 2 * (R / (R + 1)) := by ring
      _ < d := by
        have : R / (R + 1) < 1 := (div_lt_one hR1).mpr (by linarith)
        nlinarith
  have hline : ∀ (u V : ℂ), ‖u‖ ≤ R → ‖V‖ ≤ R → ‖u + t * V‖ ≤ R + R := fun u V hu hV => by
    calc ‖u + t * V‖ ≤ ‖u‖ + |t| * ‖V‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ R + 1 * R := by gcongr
      _ = R + R := by ring
  have hq' := hR (x + t * H, y + t * K', H, K') (hline x H hx hH) (hline y K' hy hK)
    (by simp only; linarith) (by simp only; linarith)
  have hq := hR (x, y, H, K') (by simp only; linarith) (by simp only; linarith)
    (by simp only; linarith) (by simp only; linarith)
  have hdist : dist (x + t * H, y + t * K', H, K') (x, y, H, K') < d := by
    rw [dist_eq_norm]
    simp only [Prod.mk_sub_mk, add_sub_cancel_left, sub_self, Prod.norm_def, norm_zero,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine lt_of_le_of_lt ?_ htd
    have hH' : |t| * ‖H‖ ≤ |t| * R := by gcongr
    have hK' : |t| * ‖K'‖ ≤ |t| * R := by gcongr
    have : 0 ≤ |t| * R := by positivity
    simpa using max_le hH' (max_le hK' this)
  have := hdU _ hq' _ hq hdist
  rw [Real.dist_eq] at this
  simp only at this
  linarith [le_abs_self (B.hessFormη η (x + t * H) (y + t * K') H K' - B.hessFormη η x y H K')]

lemma sum_lineUη1_zero {ι : Type*} (s : Finset ι) (η : ℝ) (x y : ℂ) (H K' : ι → ℂ)
    (hH : ∑ j ∈ s, H j = 0) (hK : ∑ j ∈ s, K' j = 0) :
    ∑ j ∈ s, B.lineUη1 η x y (H j) (K' j) 0 = 0 := by
  unfold lineUη1
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, sum_radη, sum_radη, hH, hK]
  simp [radη]

lemma sum_smoothU_step_le {η : ℝ} (hη : η ≠ 0) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (x y α β γ κ : ℂ), ‖x‖ ≤ R → ‖y‖ ≤ R → ‖α‖ + ‖β‖ + ‖γ‖ ≤ R → ‖κ‖ * ‖α‖ ≤ R →
      ‖κ‖ ≤ 1 → ∀ h : ℝ, |h| ≤ δ →
        (∑ j, B.smoothU η (x + h * stepH α β γ j) (y + h * stepK κ α j)) / 4 ≤
          B.smoothU η x y + ε * h ^ 2 / 2 := by
  obtain ⟨δ, hδ, hU⟩ := B.hessFormη_unif hη R hε
  refine ⟨δ, hδ, fun x y α β γ κ hx hy hH hK hκ h hh => ?_⟩
  have step : ∀ j : Fin 4,
      B.smoothU η (x + h * stepH α β γ j) (y + h * stepK κ α j) ≤
        B.smoothU η x y + B.lineUη1 η x y (h * stepH α β γ j) (h * stepK κ α j) 0
          + h ^ 2 * (B.hessFormη η x y (stepH α β γ j) (stepK κ α j) + ε) / 2 := by
    intro j
    have := taylor_two_le
      (g := fun t : ℝ =>
        B.smoothU η (x + t * (h * stepH α β γ j)) (y + t * (h * stepK κ α j)))
      (B.hasDerivAt_smoothU_line hη x y _ _) (B.hasDerivAt_lineUη1 hη x y _ _)
      (c := h ^ 2 * (B.hessFormη η x y (stepH α β γ j) (stepK κ α j) + ε)) (by
        intro t ht
        have e1 : x + t * (h * stepH α β γ j) = x + ((t * h : ℝ) : ℂ) * stepH α β γ j := by
          push_cast; ring
        have e2 : y + t * (h * stepK κ α j) = y + ((t * h : ℝ) : ℂ) * stepK κ α j := by
          push_cast; ring
        rw [e1, e2, B.hessFormη_smul]
        have hth : |t * h| ≤ δ := by
          rw [abs_mul, abs_of_nonneg ht.1]
          calc t * |h| ≤ 1 * |h| := by gcongr; exact ht.2
            _ ≤ δ := by linarith
        exact mul_le_mul_of_nonneg_left
          (hU x y _ _ hx hy ((norm_stepH_le α β γ j).trans hH)
            ((norm_stepK κ α j).le.trans hK) _ hth)
          (sq_nonneg h))
    simpa using this
  have hsum : ∑ j : Fin 4, B.smoothU η (x + h * stepH α β γ j) (y + h * stepK κ α j) ≤
      4 * B.smoothU η x y + 4 * (ε * h ^ 2 / 2) := by
    calc ∑ j : Fin 4, B.smoothU η (x + h * stepH α β γ j) (y + h * stepK κ α j)
        ≤ ∑ j : Fin 4, (B.smoothU η x y
            + B.lineUη1 η x y (h * stepH α β γ j) (h * stepK κ α j) 0
            + h ^ 2 * (B.hessFormη η x y (stepH α β γ j) (stepK κ α j) + ε) / 2) :=
          Finset.sum_le_sum fun j _ => step j
      _ = ∑ _j : Fin 4, B.smoothU η x y
          + ∑ j : Fin 4, B.lineUη1 η x y (h * stepH α β γ j) (h * stepK κ α j) 0
          + (∑ j : Fin 4, h ^ 2 / 2 * B.hessFormη η x y (stepH α β γ j) (stepK κ α j)
            + ∑ _j : Fin 4, ε * h ^ 2 / 2) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 4 * B.smoothU η x y + 4 * (ε * h ^ 2 / 2) := by
          rw [B.sum_lineUη1_zero Finset.univ η x y _ _
              (by rw [← Finset.mul_sum, sum_stepH, mul_zero])
              (by rw [← Finset.mul_sum, sum_stepK, mul_zero]), ← Finset.mul_sum]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat]
          have hF := B.sum_hessFormη_step_nonpos hη x y α β γ κ hκ
          have : h ^ 2 / 2 * ∑ j, B.hessFormη η x y (stepH α β γ j) (stepK κ α j) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) hF
          linarith
  linarith

lemma pathAvg_stopped_le_time {η : ℝ} (hη : η ≠ 0) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (S : ConfScheme) (z₀ : ℂ × ℂ) (h : ℝ), |h| ≤ δ →
      (∀ σ, (S.stopped h R z₀ σ).2 = true →
        ‖S.α σ‖ + ‖S.β σ‖ + ‖S.γ σ‖ ≤ R ∧ ‖S.κ σ‖ * ‖S.α σ‖ ≤ R ∧ ‖S.κ σ‖ ≤ 1) →
      ∀ (N : ℕ) (T : ℝ), N * h ^ 2 = T →
        pathAvg N (fun σ => B.smoothU η (S.stopped h R z₀ σ).1.1 (S.stopped h R z₀ σ).1.2) ≤
          B.smoothU η z₀.1 z₀.2 + ε * T / 2 := by
  obtain ⟨δ, hδ, hstep⟩ := B.sum_smoothU_step_le hη R hε
  refine ⟨δ, hδ, fun S z₀ h hh hA N T hT => ?_⟩
  set F : List (Fin 4) → ℝ :=
    fun σ => B.smoothU η (S.stopped h R z₀ σ).1.1 (S.stopped h R z₀ σ).1.2 with hF
  have one : ∀ σ : List (Fin 4), (∑ j, F (j :: σ)) / 4 ≤ F σ + ε * h ^ 2 / 2 := by
    intro σ
    by_cases hσ : (S.stopped h R z₀ σ).2 = true
    · have hb := ConfScheme.stopped_inBall σ hσ
      obtain ⟨h1, h2, h3⟩ := hA σ hσ
      have := hstep (S.stopped h R z₀ σ).1.1 (S.stopped h R z₀ σ).1.2 (S.α σ) (S.β σ) (S.γ σ)
        (S.κ σ) hb.1 hb.2 h1 h2 h3 h hh
      simpa only [hF, ConfScheme.stopped, hσ, ↓reduceIte, ConfScheme.step] using this
    · have : ∀ j, F (j :: σ) = F σ := fun j => by simp only [hF, ConfScheme.stopped, hσ]; simp
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : 0 ≤ ε * h ^ 2 / 2 := by positivity
      push_cast
      linarith
  have hN : ∀ M : ℕ, pathAvg M F ≤ B.smoothU η z₀.1 z₀.2 + M * (ε * h ^ 2 / 2) := by
    intro M
    induction M with
    | zero => simp [hF, pathAvg, ConfScheme.stopped]
    | succ M ih =>
      calc pathAvg (M + 1) F = pathAvg M fun σ => (∑ j, F (j :: σ)) / 4 := rfl
        _ ≤ pathAvg M fun σ => F σ + ε * h ^ 2 / 2 := pathAvg_mono M fun σ _ => one σ
        _ = pathAvg M F + ε * h ^ 2 / 2 := pathAvg_add_const M F _
        _ ≤ B.smoothU η z₀.1 z₀.2 + (M + 1 : ℕ) * (ε * h ^ 2 / 2) := by push_cast; linarith
  have hN' := hN N
  rw [← hT]
  linarith

lemma smoothU_close (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η ≠ 0, ∀ x y : ℂ, ‖x‖ ≤ M → ‖y‖ ≤ M → |B.smoothU η x y - B.radU x y| ≤ ε := by
  have hU := (isCompact_closedBall (0 : ℝ × ℝ) (M + 1)).uniformContinuousOn_of_continuous
    B.cont_Φ.continuousOn
  obtain ⟨d, hd, hdU⟩ := Metric.uniformContinuousOn_iff.mp hU ε hε
  set η := min (d / 2) 1
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := min_le_right _ _
  have hηd : |η| < d := by
    rw [abs_of_pos hη0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨η, hη0.ne', fun x y hx hy => ?_⟩
  have ax := smoothNorm_le η x
  have ay := smoothNorm_le η y
  have px := norm_le_smoothNorm η x
  have py := norm_le_smoothNorm η y
  have habs : |η| ≤ 1 := by rw [abs_of_pos hη0]; exact hη1
  have mem : ∀ u v : ℝ, |u| ≤ M + 1 → |v| ≤ M + 1 →
      (u, v) ∈ Metric.closedBall (0 : ℝ × ℝ) (M + 1) := fun u v hu hv => by
    simp only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
    exact max_le hu hv
  have hdist := hdU (smoothNorm η x, smoothNorm η y)
    (mem _ _ (by rw [abs_of_nonneg ((norm_nonneg _).trans px)]; linarith)
      (by rw [abs_of_nonneg ((norm_nonneg _).trans py)]; linarith))
    (‖x‖, ‖y‖)
    (mem _ _ (by rw [abs_of_nonneg (norm_nonneg _)]; linarith)
      (by rw [abs_of_nonneg (norm_nonneg _)]; linarith))
    (by
      simp only [Prod.dist_eq, Real.dist_eq]
      exact max_lt ((abs_smoothNorm_sub η x).trans_lt hηd) ((abs_smoothNorm_sub η y).trans_lt hηd))
  simpa [smoothU, radU, Real.dist_eq] using hdist.le

lemma pathAvg_rpow_stopped_le {R : ℝ} (hR : 0 ≤ R) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (S : ConfScheme) (x₀ : ℂ) (h : ℝ), |h| ≤ δ → ‖x₀‖ ≤ R →
      (∀ σ, (S.stopped h R (x₀, 0) σ).2 = true →
        ‖S.α σ‖ + ‖S.β σ‖ + ‖S.γ σ‖ ≤ R ∧ ‖S.κ σ‖ * ‖S.α σ‖ ≤ R ∧ ‖S.κ σ‖ ≤ 1) →
      ∀ N : ℕ, N * h ^ 2 = T →
        pathAvg N (fun σ => ‖(S.stopped h R (x₀, 0) σ).1.2‖ ^ p) ≤
          K ^ p * pathAvg N (fun σ => ‖(S.stopped h R (x₀, 0) σ).1.1‖ ^ p) + ε := by
  have hc0 : 0 < B.lam := B.hlam
  have hT2 : 0 < |T| + 2 := by positivity
  set ε' := ε / (B.lam * (|T| + 2))
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨η, hη, hclose⟩ := B.smoothU_close (R + R) hε'0
  obtain ⟨δ, hδ, H⟩ := B.pathAvg_stopped_le_time hη R hε'0
  refine ⟨min δ 1, by positivity, fun S x₀ h hh hx₀ hA N hT => ?_⟩
  have hz₀ : ConfScheme.InBall R (x₀, 0) := ⟨hx₀, by simpa using hR⟩
  have hh1 : |h| ≤ 1 := hh.trans (min_le_right _ _)
  have hhR : |h| * R ≤ R := mul_le_of_le_one_left hR hh1
  have hM : ∀ σ, ConfScheme.InBall (R + R) (S.stopped h R (x₀, 0) σ).1 := fun σ => by
    have := stopped_inBall_le hz₀ (fun σ hσ => ⟨(hA σ hσ).1, (hA σ hσ).2.1⟩) σ
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hstep := H S (x₀, 0) h (hh.trans (min_le_left _ _)) hA N T hT
  have h0 := hclose x₀ 0 (by linarith [hz₀.1]) (by linarith [hz₀.2])
  rw [abs_le] at h0
  have hT0 : 0 ≤ T := by rw [← hT]; positivity
  have hrad : pathAvg N (fun σ =>
      B.radU (S.stopped h R (x₀, 0) σ).1.1 (S.stopped h R (x₀, 0) σ).1.2) ≤
      B.radU x₀ 0 + ε' * (T + 2) := by
    have hεT : ε' * T / 2 ≤ ε' * T := by nlinarith [mul_nonneg hε'0.le hT0]
    calc pathAvg N (fun σ =>
            B.radU (S.stopped h R (x₀, 0) σ).1.1 (S.stopped h R (x₀, 0) σ).1.2)
        ≤ pathAvg N (fun σ =>
            B.smoothU η (S.stopped h R (x₀, 0) σ).1.1 (S.stopped h R (x₀, 0) σ).1.2 + ε') :=
          pathAvg_mono N fun σ _ => by
            have := hclose _ _ (hM σ).1 (hM σ).2
            rw [abs_le] at this
            linarith
      _ = pathAvg N (fun σ =>
            B.smoothU η (S.stopped h R (x₀, 0) σ).1.1 (S.stopped h R (x₀, 0) σ).1.2) + ε' :=
          pathAvg_add_const N _ ε'
      _ ≤ B.radU x₀ 0 + ε' * (T + 2) := by linarith
  have hstart : B.radU x₀ 0 ≤ 0 := by
    simpa [radU] using B.zero_right_nonpos ‖x₀‖ (norm_nonneg x₀)
  set F : List (Fin 4) → ℝ := fun σ => ‖(S.stopped h R (x₀, 0) σ).1.2‖ ^ p
  set G : List (Fin 4) → ℝ := fun σ => ‖(S.stopped h R (x₀, 0) σ).1.1‖ ^ p
  set V : List (Fin 4) → ℝ :=
    fun σ => B.radU (S.stopped h R (x₀, 0) σ).1.1 (S.stopped h R (x₀, 0) σ).1.2
  have maj : pathAvg N (fun σ => F σ + (-(K ^ p)) * G σ) ≤ pathAvg N (fun σ => B.lam * V σ) :=
    pathAvg_mono N fun σ _ => by
      have := B.majorizes ‖(S.stopped h R (x₀, 0) σ).1.1‖ ‖(S.stopped h R (x₀, 0) σ).1.2‖
        (norm_nonneg _) (norm_nonneg _)
      simp only [F, G, V, radU]
      linarith
  rw [pathAvg_add N F (fun σ => (-(K ^ p)) * G σ), pathAvg_mul_const N G,
    pathAvg_mul_const N V] at maj
  have hbound : B.lam * pathAvg N V ≤ ε := by
    have hV' : pathAvg N V ≤ ε' * (T + 2) := by linarith
    have heq : B.lam * (ε' * (T + 2)) = ε := by
      simp only [ε', abs_of_nonneg hT0]
      field_simp
    calc B.lam * pathAvg N V ≤ B.lam * (ε' * (T + 2)) := mul_le_mul_of_nonneg_left hV' hc0.le
      _ = ε := heq
  linarith

lemma abs_pathAvg_pairing_le {q L M A K' T : ℝ} (hpq : p.HolderConjugate q)
    (hM0 : 0 ≤ M) (hA0 : 0 ≤ A) (hK' : 0 ≤ K') (hT0 : 0 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (S : ConfScheme) (x₀ : ℂ) (h : ℝ), |h| ≤ δ → ‖x₀‖ ≤ M →
      (∀ σ, ‖S.α σ‖ + ‖S.β σ‖ + ‖S.γ σ‖ ≤ L ∧ ‖S.κ σ‖ * ‖S.α σ‖ ≤ L ∧ ‖S.κ σ‖ ≤ 1) →
      (∀ σ, S.ampSq σ ≤ A) → (∀ σ, ‖(S.pos h (x₀, 0) σ).1‖ ≤ M) →
      ∀ G : List (Fin 4) → ℂ, (∀ σ, ‖G σ‖ ≤ K') → ∀ N : ℕ, N * h ^ 2 = T →
        |pathAvg N (fun σ => ((S.pos h (x₀, 0) σ).2 * conj (G σ)).re)| ≤
          (K ^ p * pathAvg N (fun σ => ‖(S.pos h (x₀, 0) σ).1‖ ^ p) + ε) ^ (1 / p) *
            pathAvg N (fun σ => ‖G σ‖ ^ q) ^ (1 / q) + ε := by
  have hp1 : (1 : ℝ) ≤ p := by linarith [B.hp]
  have hp0 : 0 < p := by linarith [B.hp]
  set c1 := K ^ p * (p * M ^ (p - 1)) with hc1_def
  have hc1 : 0 ≤ c1 := mul_nonneg (Real.rpow_nonneg B.hK.le _)
    (mul_nonneg (by linarith [B.hp]) (Real.rpow_nonneg hM0 _))
  set ε₀ := min (ε / (K' + 1)) ((ε / 2) / (c1 + 1))
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (by positivity)
  set C := T * A * (M ^ 2 + T * A) with hC
  have hC0 : 0 ≤ C := by positivity
  set R := max (max L M) (max 1 (C / ε₀ ^ 2))
  have hR1 : 1 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR0 : 0 < R := by linarith
  have hLR : L ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hMR : M ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hCR : C / ε₀ ^ 2 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨δ, hδ, H⟩ := B.pathAvg_rpow_stopped_le hR0.le T (ε := ε / 2) (by positivity)
  refine ⟨δ, hδ, fun S x₀ h hh hx₀ hamp hA hX G hG N hT => ?_⟩
  have hsq : sqNorm (x₀, 0) ≤ M ^ 2 := by
    simp only [sqNorm, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    exact pow_le_pow_left₀ (norm_nonneg _) hx₀ 2
  have he : √(T * A * (sqNorm (x₀, 0) + T * A) / R ^ 2) ≤ ε₀ := by
    have h1 : T * A * (sqNorm (x₀, 0) + T * A) ≤ C := by
      have := mul_nonneg hT0 hA0
      rw [hC]; nlinarith
    have h2 : C ≤ ε₀ ^ 2 * R ^ 2 := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < ε₀ ^ 2)).mp hCR
      nlinarith
    have h3 : T * A * (sqNorm (x₀, 0) + T * A) / R ^ 2 ≤ ε₀ ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    calc √(T * A * (sqNorm (x₀, 0) + T * A) / R ^ 2) ≤ √(ε₀ ^ 2) := Real.sqrt_le_sqrt h3
      _ = ε₀ := Real.sqrt_sq hε₀.le
  set e := √(T * A * (sqNorm (x₀, 0) + T * A) / R ^ 2) with he_def
  have hKe : K' * e ≤ ε := mul_le_of_le_div_add_one hK' hε (he.trans (min_le_left _ _))
  have hce : c1 * e ≤ ε / 2 :=
    mul_le_of_le_div_add_one hc1 (by positivity) (he.trans (min_le_right _ _))
  have hY := H S x₀ h hh (hx₀.trans hMR) (fun σ _ => by
    obtain ⟨h1, h2, h3⟩ := hamp σ
    exact ⟨h1.trans hLR, h2.trans hLR, h3⟩) N hT
  have hXs := pathAvg_rpow_stopped_fst_le S h hR0 (x₀, 0) hA hp1 hX N T hT
  rw [← he_def] at hXs
  have hYp : pathAvg N (fun σ => ‖(S.stopped h R (x₀, 0) σ).1.2‖ ^ p) ≤
      K ^ p * pathAvg N (fun σ => ‖(S.pos h (x₀, 0) σ).1‖ ^ p) + ε := by
    have hpp : 0 ≤ K ^ p := Real.rpow_nonneg B.hK.le _
    have := mul_le_mul_of_nonneg_left hXs hpp
    have e1 : K ^ p * (p * M ^ (p - 1) * e) = c1 * e := by rw [hc1_def]; ring
    nlinarith
  have hHo := abs_pathAvg_re_mul_conj_le hpq N (fun σ => (S.stopped h R (x₀, 0) σ).1.2) G
  have hmono := Real.rpow_le_rpow (pathAvg_nonneg N fun σ => Real.rpow_nonneg (norm_nonneg _) p)
    hYp (by positivity : (0 : ℝ) ≤ 1 / p)
  have hGq : 0 ≤ pathAvg N (fun σ => ‖G σ‖ ^ q) ^ (1 / q) :=
    Real.rpow_nonneg (pathAvg_nonneg N fun σ => Real.rpow_nonneg (norm_nonneg _) q) _
  have hcl := abs_pathAvg_pairing_sub_le S h hR0 (x₀, 0) hA G hK' hG N T hT
  rw [← he_def] at hcl
  have htri := abs_sub_abs_le_abs_sub
    (pathAvg N fun σ => ((S.pos h (x₀, 0) σ).2 * conj (G σ)).re)
    (pathAvg N fun σ => ((S.stopped h R (x₀, 0) σ).1.2 * conj (G σ)).re)
  have := mul_le_mul_of_nonneg_right hmono hGq
  linarith

lemma beurScheme_pairing_le {q L M K' T : ℝ} (hpq : p.HolderConjugate q)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hK' : 0 ≤ K') (hT : 0 ≤ T) {κ : ℂ} (hκ : ‖κ‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ f g : ℂ → ℂ, (∀ w, ‖f w‖ ≤ M) → (∀ w w', ‖f w - f w'‖ ≤ L * ‖w - w'‖) →
      (∀ w, ‖g w‖ ≤ K') → ∀ h : ℝ, h ≠ 0 → |h| ≤ δ → ∀ N : ℕ, N * h ^ 2 = T → ∀ z : ℂ,
        |pathAvg N (fun σ => (((beurScheme h N f κ z).pos h (heatIt h f N z, 0) σ).2 *
            conj (g (walkPt h z σ))).re)| ≤
          (K ^ p * pathAvg N (fun σ => ‖f (walkPt h z σ)‖ ^ p) + ε) ^ (1 / p) *
            pathAvg N (fun σ => ‖g (walkPt h z σ)‖ ^ q) ^ (1 / q) + ε := by
  obtain ⟨δ, hδ, H⟩ := B.abs_pathAvg_pairing_le (L := 3 * L + ‖κ‖ * L) (M := M)
    (A := (3 + ‖κ‖ ^ 2) * L ^ 2) (K' := K') hpq hM (by positivity) hK' hT hε
  refine ⟨δ, hδ, fun f g hfM hfL hgK h hh hhδ N hN z => ?_⟩
  have hX := H (beurScheme h N f κ z) (heatIt h f N z) h hhδ (norm_heatIt_le hfM h N z)
    (fun σ => by
      obtain ⟨ha, hb, hc⟩ := beurScheme_amp (h := h) hL hfL N κ z σ
      have hκσ : (beurScheme h N f κ z).κ σ = κ := rfl
      refine ⟨by linarith [mul_nonneg (norm_nonneg κ) hL], ?_, by rw [hκσ]; exact hκ⟩
      rw [hκσ]
      nlinarith [norm_nonneg κ, norm_nonneg ((beurScheme h N f κ z).α σ)])
    (beurScheme_ampSq_le hL hfL N κ z) (norm_pos_fst_beurScheme_le hh hfM N κ z)
    (fun σ => g (walkPt h z σ)) (fun σ => hgK _) N hN
  rwa [pathAvg_congr N
    (f := fun σ => ‖((beurScheme h N f κ z).pos h (heatIt h f N z, 0) σ).1‖ ^ p)
    (g := fun σ => ‖f (walkPt h z σ)‖ ^ p)
    (fun σ hσ => by rw [pos_fst_beurScheme_length hh N f κ z σ hσ])] at hX

lemma beurScheme_integral_pairing_le {q L M K' S T F₂ : ℝ} (hpq : p.HolderConjugate q)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hK' : 0 ≤ K') (hT : 0 ≤ T) (hF₂ : 0 ≤ F₂)
    {κ : ℂ} (hκ : ‖κ‖ ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ f g : ℂ → ℂ, (∀ w, ‖f w‖ ≤ M) → (∀ w w', ‖f w - f w'‖ ≤ L * ‖w - w'‖) →
      Integrable (fun w => ‖f w‖ ^ p) → Integrable (fun w => ‖f w‖ ^ 2) →
      ∫ w, ‖f w‖ ^ 2 ≤ F₂ → Continuous g → (∀ w, ‖g w‖ ≤ K') → (∀ w, S < ‖w‖ → g w = 0) →
      ∀ h : ℝ, h ≠ 0 → |h| ≤ δ → ∀ N : ℕ, N * h ^ 2 = T →
        |∫ z, pathAvg N (fun σ => (((beurScheme h N f κ z).pos h (heatIt h f N z, 0) σ).2 *
            conj (g (walkPt h z σ))).re)| ≤
          (K ^ p * (∫ w, ‖f w‖ ^ p) + η) ^ (1 / p) * (∫ w, ‖g w‖ ^ q) ^ (1 / q) + η := by
  have hp0 : 0 < p := by linarith [B.hp]
  have hq0 : 0 < q := hpq.symm.pos
  have hc0 : 0 ≤ K ^ p := Real.rpow_nonneg B.hK.le _
  have hVS : 0 ≤ volume.real (Metric.closedBall (0 : ℂ) S) := measureReal_nonneg
  set A0 := ‖κ‖ ^ 2 * F₂ * (K' ^ 2 * volume.real (Metric.closedBall (0 : ℂ) S) * T) with hA0def
  have hA0 : 0 ≤ A0 := by positivity
  set R := S + 2 * Real.sqrt A0 / η + 1 with hRdef
  have hRS0 : 0 ≤ 2 * Real.sqrt A0 / η := by positivity
  have hRS : S < R := by linarith
  set Ball := Metric.closedBall (0 : ℂ) R with hBdef
  have hBm : MeasurableSet Ball := Metric.isClosed_closedBall.measurableSet
  have hVB : 0 ≤ volume.real Ball := measureReal_nonneg
  set ε := η / (2 * (volume.real Ball + 1)) with hεdef
  have hε : 0 < ε := by positivity
  have hεVB : volume.real Ball * ε ≤ η / 2 := by
    rw [hεdef, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨δ, hδ, H⟩ := B.beurScheme_pairing_le hpq hL hM hK' hT hκ hε
  refine ⟨δ, hδ, fun f g hfM hfL hfp hf2 hF2 hgc hgK hgS h hh hhδ N hN => ?_⟩
  have hfc : Continuous f := (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun x y => by
    rw [dist_eq_norm, dist_eq_norm]; exact hfL x y).continuous
  have hgcs : HasCompactSupport g := HasCompactSupport.intro (isCompact_closedBall 0 S)
    fun w hw => hgS w (by simpa using hw)
  have hgq : Integrable (fun w => ‖g w‖ ^ q) := by
    have hcq : Continuous ((fun x : ℝ => x ^ q) ∘ fun w => ‖g w‖) :=
      (Real.continuous_rpow_const hq0.le).comp hgc.norm
    exact hcq.integrable_of_hasCompactSupport
      (hgcs.norm.comp_left (g := fun x : ℝ => x ^ q) (Real.zero_rpow hq0.ne'))
  have hg2 : Integrable (fun w => ‖g w‖ ^ 2) := by
    have hc2 : Continuous ((fun x : ℝ => x ^ 2) ∘ fun w => ‖g w‖) :=
      (continuous_pow 2).comp hgc.norm
    exact hc2.integrable_of_hasCompactSupport
      (hgcs.norm.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num))
  set a : ℂ → ℝ := fun z => pathAvg N (fun σ => ‖f (walkPt h z σ)‖ ^ p)
  set b : ℂ → ℝ := fun z => pathAvg N (fun σ => ‖g (walkPt h z σ)‖ ^ q)
  set a₂ : ℂ → ℝ := fun z => pathAvg N (fun σ => ‖f (walkPt h z σ)‖ ^ 2)
  set v : ℂ → ℝ := fun z => pathAvg N (fun σ => ‖g (walkPt h z σ)‖ ^ 2)
  set P : ℂ → ℝ := fun z => pathAvg N (fun σ =>
    (((beurScheme h N f κ z).pos h (heatIt h f N z, 0) σ).2 * conj (g (walkPt h z σ))).re)
  have ha0 : ∀ z, 0 ≤ a z := fun z => pathAvg_nonneg N fun σ => by positivity
  have hb0 : ∀ z, 0 ≤ b z := fun z => pathAvg_nonneg N fun σ => by positivity
  have ha₂0 : ∀ z, 0 ≤ a₂ z := fun z => pathAvg_nonneg N fun σ => by positivity
  have hv0 : ∀ z, 0 ≤ v z := fun z => pathAvg_nonneg N fun σ => by positivity
  have hac : Continuous a :=
    continuous_pathAvg_walkPt h N (hfc.norm.rpow_const fun _ => Or.inr hp0.le)
  have hai : Integrable a := integrable_pathAvg_walkPt h N hfp
  have hbi : Integrable b := integrable_pathAvg_walkPt h N hgq
  have ha₂i : Integrable a₂ := integrable_pathAvg_walkPt h N hf2
  have hvi : Integrable v := integrable_pathAvg_walkPt h N hg2
  have hIa : ∫ z, a z = ∫ w, ‖f w‖ ^ p := integral_pathAvg_walkPt h N hfp
  have hIb : ∫ z, b z = ∫ w, ‖g w‖ ^ q := integral_pathAvg_walkPt h N hgq
  have hIa₂ : ∫ z, a₂ z = ∫ w, ‖f w‖ ^ 2 := integral_pathAvg_walkPt h N hf2
  set near : ℂ → ℝ := fun z => (K ^ p * a z + ε) ^ (1 / p) * b z ^ (1 / q)
  set far : ℂ → ℝ := fun z => (‖κ‖ ^ 2 * a₂ z) ^ (1 / 2 : ℝ) * v z ^ (1 / 2 : ℝ)
  have hPnear : ∀ z, |P z| ≤ near z + ε := fun z => H f g hfM hfL hgK h hh hhδ N hN z
  have hPfar : ∀ z, |P z| ≤ far z := fun z => by
    have h1 := abs_pathAvg_re_mul_conj_le Real.HolderConjugate.two_two N
      (fun σ => ((beurScheme h N f κ z).pos h (heatIt h f N z, 0) σ).2)
      (fun σ => g (walkPt h z σ))
    simp only [Real.rpow_two] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hv0 z) _))
    exact Real.rpow_le_rpow (pathAvg_nonneg N fun σ => by positivity)
      (pathAvg_sq_snd_beurScheme_le hh N f κ z) (by norm_num)
  set D : ℂ → ℝ := fun z => Ball.indicator (fun z => near z + ε) z + Ballᶜ.indicator far z with hD
  have hPD : ∀ z, |P z| ≤ D z := fun z => by
    by_cases hz : z ∈ Ball
    · simp only [hD, Set.indicator_of_mem hz, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hz),
        add_zero]
      exact hPnear z
    · simp only [hD, Set.indicator_of_notMem hz, Set.indicator_of_mem (Set.mem_compl hz),
        zero_add]
      exact hPfar z
  have hAc : Continuous fun z => K ^ p * a z + ε := (continuous_const.mul hac).add continuous_const
  have hAi : IntegrableOn (fun z => K ^ p * a z + ε) Ball :=
    hAc.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)
  obtain ⟨hNi, hNle⟩ := integral_rpow_mul_rpow_le (μ := volume.restrict Ball) hpq
    (A := fun z => K ^ p * a z + ε) (B := b) (fun z => by have := ha0 z; positivity) hb0
    hAi hbi.integrableOn
  have hnearε : IntegrableOn (fun z => near z + ε) Ball :=
    hNi.add (integrableOn_const measure_closedBall_lt_top.ne)
  have hIA : ∫ z in Ball, (K ^ p * a z + ε) ≤ K ^ p * (∫ w, ‖f w‖ ^ p) + η := by
    rw [integral_add (hai.integrableOn.const_mul _) (integrableOn_const
      measure_closedBall_lt_top.ne), integral_const_mul, setIntegral_const, smul_eq_mul]
    have hle := setIntegral_le_integral (s := Ball) hai (ae_of_all _ ha0)
    rw [hIa] at hle
    have := mul_le_mul_of_nonneg_left hle hc0
    simp only [← hBdef]
    linarith
  have hIB : ∫ z in Ball, b z ≤ ∫ w, ‖g w‖ ^ q :=
    hIb ▸ setIntegral_le_integral hbi (ae_of_all _ hb0)
  have hnearI : ∫ z in Ball, (near z + ε) ≤
      (K ^ p * (∫ w, ‖f w‖ ^ p) + η) ^ (1 / p) * (∫ w, ‖g w‖ ^ q) ^ (1 / q) + η / 2 := by
    rw [integral_add hNi (integrableOn_const measure_closedBall_lt_top.ne), setIntegral_const,
      smul_eq_mul]
    have hA0' : 0 ≤ ∫ z in Ball, (K ^ p * a z + ε) :=
      setIntegral_nonneg hBm fun z _ => by have := ha0 z; positivity
    have hB0' : 0 ≤ ∫ z in Ball, b z := setIntegral_nonneg hBm fun z _ => hb0 z
    have h1 : (∫ z in Ball, (K ^ p * a z + ε)) ^ (1 / p) * (∫ z in Ball, b z) ^ (1 / q) ≤
        (K ^ p * (∫ w, ‖f w‖ ^ p) + η) ^ (1 / p) * (∫ w, ‖g w‖ ^ q) ^ (1 / q) :=
      mul_le_mul (Real.rpow_le_rpow hA0' hIA (by positivity))
        (Real.rpow_le_rpow hB0' hIB (by positivity)) (Real.rpow_nonneg hB0' _)
        (Real.rpow_nonneg (hA0'.trans hIA) _)
    linarith
  have hBc : MeasurableSet Ballᶜ := hBm.compl
  obtain ⟨hFi, hFle⟩ := integral_rpow_mul_rpow_le (μ := volume.restrict Ballᶜ)
    Real.HolderConjugate.two_two (A := fun z => ‖κ‖ ^ 2 * a₂ z) (B := v)
    (fun z => by have := ha₂0 z; positivity) hv0 (ha₂i.const_mul _).integrableOn hvi.integrableOn
  have hfarI : ∫ z in Ballᶜ, far z ≤ η / 2 := by
    have hT1 : ∫ z in Ballᶜ, ‖κ‖ ^ 2 * a₂ z ≤ ‖κ‖ ^ 2 * F₂ := by
      rw [integral_const_mul]
      gcongr
      exact (setIntegral_le_integral ha₂i (ae_of_all _ ha₂0)).trans (hIa₂ ▸ hF2)
    have hT2 : ∫ z in Ballᶜ, v z ≤
        K' ^ 2 * volume.real (Metric.closedBall (0 : ℂ) S) * (N * h ^ 2 / (R - S) ^ 2) :=
      setIntegral_pathAvg_far_le h N (G := fun w => ‖g w‖ ^ 2) (fun w => by positivity)
        (fun w => pow_le_pow_left₀ (norm_nonneg _) (hgK w) 2) hRS
        (fun w hw => by simp [hgS w hw])
    rw [hN] at hT2
    have hX0 : 0 ≤ ∫ z in Ballᶜ, ‖κ‖ ^ 2 * a₂ z :=
      setIntegral_nonneg hBc fun z _ => by have := ha₂0 z; positivity
    have hY0 : 0 ≤ ∫ z in Ballᶜ, v z := setIntegral_nonneg hBc fun z _ => hv0 z
    have hRS' : 0 < R - S := sub_pos.2 hRS
    have hprod : (∫ z in Ballᶜ, ‖κ‖ ^ 2 * a₂ z) * (∫ z in Ballᶜ, v z) ≤ (η / 2) ^ 2 := by
      have hsq := Real.sq_sqrt hA0
      have hs0 := Real.sqrt_nonneg A0
      have hR1 : Real.sqrt A0 ≤ (R - S) * (η / 2) := by
        rw [hRdef]
        have : (S + 2 * Real.sqrt A0 / η + 1 - S) * (η / 2) = Real.sqrt A0 + η / 2 := by
          field_simp
          ring
        rw [this]
        linarith
      have hR2 : A0 ≤ (R - S) ^ 2 * (η / 2) ^ 2 := by
        calc A0 = Real.sqrt A0 ^ 2 := hsq.symm
          _ ≤ ((R - S) * (η / 2)) ^ 2 := pow_le_pow_left₀ hs0 hR1 2
          _ = (R - S) ^ 2 * (η / 2) ^ 2 := mul_pow _ _ _
      calc (∫ z in Ballᶜ, ‖κ‖ ^ 2 * a₂ z) * (∫ z in Ballᶜ, v z)
          ≤ (‖κ‖ ^ 2 * F₂) * (K' ^ 2 * volume.real (Metric.closedBall (0 : ℂ) S) *
              (T / (R - S) ^ 2)) := mul_le_mul hT1 hT2 hY0 (by positivity)
        _ = A0 / (R - S) ^ 2 := by rw [hA0def]; ring
        _ ≤ (η / 2) ^ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    calc ∫ z in Ballᶜ, far z ≤ _ := hFle
      _ = ((∫ z in Ballᶜ, ‖κ‖ ^ 2 * a₂ z) * (∫ z in Ballᶜ, v z)) ^ (1 / 2 : ℝ) :=
          (Real.mul_rpow hX0 hY0).symm
      _ ≤ ((η / 2) ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (mul_nonneg hX0 hY0) hprod (by norm_num)
      _ = η / 2 := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  have hDi : Integrable D := ((integrable_indicator_iff hBm).2 hnearε).add
    ((integrable_indicator_iff hBc).2 hFi)
  have hDI : ∫ z, D z = (∫ z in Ball, (near z + ε)) + ∫ z in Ballᶜ, far z := by
    rw [hD, integral_add ((integrable_indicator_iff hBm).2 hnearε)
      ((integrable_indicator_iff hBc).2 hFi), integral_indicator hBm, integral_indicator hBc]
  calc |∫ z, P z| ≤ ∫ z, |P z| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm P
    _ ≤ ∫ z, D z := integral_mono_of_nonneg (ae_of_all _ fun z => abs_nonneg _) hDi
        (ae_of_all _ hPD)
    _ ≤ _ := by rw [hDI]; linarith

lemma re_kappa_half_pairing_le {q : ℝ} (hpq : p.HolderConjugate q) {κ : ℂ} (hκ : ‖κ‖ ≤ 1)
    {f g : ℂ → ℂ} (hf_supp : HasCompactSupport f) (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg_supp : HasCompactSupport g) (hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g) :
    (κ / 2 * ∫ ξ, conj ξ / ξ * 𝓕 f ξ * conj (𝓕 g ξ)).re ≤
      K * (∫ w, ‖f w‖ ^ p) ^ (1 / p) * (∫ w, ‖g w‖ ^ q) ^ (1 / q) := by
  have hp0 : 0 < p := by linarith [B.hp]
  have hfc : Continuous f := hf_smooth.continuous
  have hgc : Continuous g := hg_smooth.continuous
  have hfi : Integrable f := hfc.integrable_of_hasCompactSupport hf_supp
  have hgi : Integrable g := hgc.integrable_of_hasCompactSupport hg_supp
  have hff : Integrable (𝓕 f) := integrable_fourier_of_smooth hf_supp hf_smooth
  have hfg : Integrable (𝓕 g) := integrable_fourier_of_smooth hg_supp hg_smooth
  obtain ⟨M₀, hM₀⟩ := hfc.norm.bddAbove_range_of_hasCompactSupport hf_supp.norm
  obtain ⟨K₀, hK₀⟩ := hgc.norm.bddAbove_range_of_hasCompactSupport hg_supp.norm
  set M := max M₀ 0
  set K' := max K₀ 0
  have hfM : ∀ w, ‖f w‖ ≤ M := fun w => (hM₀ ⟨w, rfl⟩).trans (le_max_left _ _)
  have hgK : ∀ w, ‖g w‖ ≤ K' := fun w => (hK₀ ⟨w, rfl⟩).trans (le_max_left _ _)
  obtain ⟨L, hLip⟩ := hf_smooth.lipschitzWith_of_hasCompactSupport hf_supp (by simp)
  have hfL : ∀ w w', ‖f w - f w'‖ ≤ (L : ℝ) * ‖w - w'‖ := fun w w' => by
    simpa [dist_eq_norm] using hLip.dist_le_mul w w'
  obtain ⟨S, hgS⟩ := exists_radius_of_hasCompactSupport hg_supp
  have hfp : Integrable (fun w => ‖f w‖ ^ p) := integrable_norm_rpow_of_smooth hf_supp hfc hp0
  have hf2 : Integrable (fun w => ‖f w‖ ^ 2) := integrable_norm_sq_of_smooth hf_supp hfc
  set F₂ := ∫ w, ‖f w‖ ^ 2
  have hF₂ : 0 ≤ F₂ := integral_nonneg fun _ => by positivity
  set X := (κ / 2 * ∫ ξ, conj ξ / ξ * 𝓕 f ξ * conj (𝓕 g ξ)).re
  set a := ∫ w, ‖f w‖ ^ p
  set b := (∫ w, ‖g w‖ ^ q) ^ (1 / q)
  have ha : 0 ≤ a := integral_nonneg fun _ => by positivity
  have hb : 0 ≤ b := Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  have hc : 0 ≤ K ^ p := Real.rpow_nonneg B.hK.le _
  have key : ∀ η : ℝ, 0 < η → X ≤ (K ^ p * a + η) ^ (1 / p) * b + 2 * η := by
    intro η hη
    obtain ⟨T₀, hT₀, δ₁, hδ₁, H1⟩ :=
      integral_pathAvg_pair_beurScheme_close hfc hfi hff hgc hgi hfg hgK κ hη
    set T := T₀ + 1
    have hT : 0 < T := by positivity
    obtain ⟨δ₂, hδ₂, H2⟩ := B.beurScheme_integral_pairing_le hpq (L := L) (M := M) (K' := K')
      (S := S) (T := T) (F₂ := F₂) L.2 (le_max_right _ _) (le_max_right _ _) hT.le hF₂ hκ hη
    set m := min δ₁ δ₂
    have hm : 0 < m := lt_min hδ₁ hδ₂
    set N : ℕ := ⌈T / m ^ 2⌉₊ + 1
    have hN : (0 : ℝ) < N := by positivity
    have hNge : T / m ^ 2 ≤ N := by
      have := Nat.le_ceil (T / m ^ 2)
      simp only [N, Nat.cast_add, Nat.cast_one]; linarith
    set h := Real.sqrt (T / N)
    have hh0 : 0 < h := Real.sqrt_pos.mpr (div_pos hT hN)
    have hh2 : h ^ 2 = T / N := Real.sq_sqrt (div_pos hT hN).le
    have hNh : (N : ℝ) * h ^ 2 = T := by rw [hh2]; field_simp
    have hhm : h ≤ m := by
      have h1 : T / N ≤ m ^ 2 := by
        rw [div_le_iff₀ hN]
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < m ^ 2)).mp hNge
        linarith
      calc h ≤ Real.sqrt (m ^ 2) := Real.sqrt_le_sqrt h1
        _ = m := Real.sqrt_sq hm.le
    have habs : |h| = h := abs_of_pos hh0
    have h1 := H1 h hh0.ne' (by rw [habs]; exact hhm.trans (min_le_left _ _)) N
      (by rw [hNh]; linarith)
    have h2 := H2 f g hfM hfL hfp hf2 le_rfl hgc hgK hgS h hh0.ne'
      (by rw [habs]; exact hhm.trans (min_le_right _ _)) N hNh
    have e1 := (abs_sub_comm _ _).trans_le h1
    have e2 := abs_le.mp e1
    have e3 := abs_le.mp h2
    change X ≤ _
    linarith [e2.2, e3.2]
  have hlim : Tendsto (fun η : ℝ => (K ^ p * a + η) ^ (1 / p) * b + 2 * η)
      (𝓝[>] 0) (𝓝 ((K ^ p * a + 0) ^ (1 / p) * b + 2 * 0)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    refine (((continuous_const.add continuous_id).rpow_const fun _ => Or.inr ?_).mul
      continuous_const |>.add (continuous_const.mul continuous_id)).tendsto 0
    positivity
  have hX := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun η hη => key η hη)
  have hroot : (K ^ p) ^ (1 / p) = K := by
    rw [one_div, Real.rpow_rpow_inv B.hK.le hp0.ne']
  calc X ≤ (K ^ p * a + 0) ^ (1 / p) * b + 2 * 0 := hX
    _ = K * a ^ (1 / p) * b := by
      rw [add_zero, mul_zero, add_zero, Real.mul_rpow hc ha, hroot]

/-- **Beurling–Ahlfors `L^p` bound from a conformal Bellman function.**
Any `ConformalBellman p K` certifies `IsBound p (2 * K)`. -/
theorem isBound_two_mul : IsBound p (2 * K) := by
  have hp1 : 1 < p := by linarith [B.hp]
  have h2K : 0 < 2 * K := by linarith [B.hK]
  set q := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
  refine isBound_of_smooth_bound hp1 h2K fun f hf_supp hf_smooth =>
    eLpNorm_beurlingTransform_le_of_pairing B.hp hpq h2K.le hf_supp hf_smooth
      fun g hg_supp hg_smooth => ?_
  rw [integral_beurlingTransform_mul_conj hf_smooth.continuous
    (hf_smooth.continuous.integrable_of_hasCompactSupport hf_supp)
    (integrable_fourier_of_smooth hf_supp hf_smooth)
    (hg_smooth.continuous.integrable_of_hasCompactSupport hg_supp)]
  set I := ∫ ξ, conj ξ / ξ * 𝓕 f ξ * conj (𝓕 g ξ)
  set a := (∫ w, ‖f w‖ ^ p) ^ (1 / p)
  set b := (∫ w, ‖g w‖ ^ q) ^ (1 / q)
  have ha : 0 ≤ a := Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  have hb : 0 ≤ b := Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  by_cases hI : I = 0
  · rw [hI, norm_zero]; positivity
  have hIn : 0 < ‖I‖ := norm_pos_iff.mpr hI
  set κ : ℂ := conj I / (‖I‖ : ℂ)
  have hκn : ‖κ‖ = 1 := by
    simp only [κ, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hIn]
    exact div_self hIn.ne'
  have H := B.re_kappa_half_pairing_le hpq hκn.le hf_supp hf_smooth hg_supp hg_smooth
  have hre : (κ / 2 * I).re = ‖I‖ / 2 := by
    have hIc : (‖I‖ : ℂ) ≠ 0 := by exact_mod_cast hIn.ne'
    have hcI : conj I * I = ((‖I‖ : ℝ) : ℂ) ^ 2 := Complex.conj_mul' I
    have : κ / 2 * I = ((‖I‖ / 2 : ℝ) : ℂ) := by
      calc κ / 2 * I = (conj I * I) / ((‖I‖ : ℂ) * 2) := by simp only [κ]; ring
        _ = ((‖I‖ / 2 : ℝ) : ℂ) := by rw [hcI]; push_cast; field_simp
    rw [this, Complex.ofReal_re]
  rw [hre] at H
  linarith

end ConformalBellman

end MathlibExt.Probability.Martingale.ConformalBellmanGeneral
