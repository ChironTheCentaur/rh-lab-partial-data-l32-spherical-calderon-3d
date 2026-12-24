/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

/-!
# The almost Mathieu operator on `ℓ²(ℤ)`

For real `α` (frequency), `λ` (coupling) and `θ` (phase) the almost Mathieu operator acts on
`ℓ²(ℤ)` by `(Hu)(n) = u(n+1) + u(n-1) + 2λ cos(2π(θ + nα)) u(n)`.

## Main results

* `almostMathieuOp`: the operator, built as `T₁ + T₋₁ + M_v` from the translations `shift k`
  and the multiplication operator `mulOp`; `isAlmostMathieuOperator_almostMathieuOp` checks the
  coordinate formula, and `IsAlmostMathieuOperator.eq` shows the formula determines it.
* `exists_isAlmostMathieuOperator_spectrum_nonempty_isCompact`: existence, nonempty spectrum and
  compact spectrum, i.e. three of the five clauses of
  `TenMartiniWanted.Analysis.TenMartini.ten_martini_problem` (the predicate
  `IsAlmostMathieuOperator` here is the same coordinate formula, restated because `MathlibExt`
  may not import `WantedExt`). Perfectness and total disconnectedness are not addressed.
* `isSelfAdjoint_almostMathieuOp`, `norm_almostMathieuOp_le` (`‖H‖ ≤ 2 + 2|λ|`).
* `shiftUnit_conj_almostMathieuOp`: `T₁ H_θ T₁⁻¹ = H_{θ+α}`, hence
  `spectrum_almostMathieuOp_add_zsmul`; `almostMathieuOp_add_int` (period `1` in `θ`).
* `infDist_spectrum_le_norm_sub`: in a unital C⋆-algebra every spectral value of `a` lies within
  `‖a - b‖` of the spectrum of a self-adjoint `b`.
* `norm_almostMathieuOp_sub_le`: `‖H_θ - H_θ'‖ ≤ 4π|λ||θ - θ'|`.
* `spectrum_almostMathieuOp_eq_of_irrational`: for irrational `α` the spectrum does not depend on
  `θ` (density of `ℤα + ℤ` plus the two previous estimates).
-/

@[expose] public section

open scoped ENNReal NNReal ComplexConjugate

namespace MathlibExt.Analysis.AlmostMathieu

/-- The Hilbert space `ℓ²(ℤ)` of square-summable complex sequences. -/
abbrev EllTwo : Type := lp (fun _ : ℤ => ℂ) 2

private theorem two_toReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num

private theorem two_toReal_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

/-- Square-summability of an `ℓ²(ℤ)` vector, with a natural-number exponent. -/
theorem summable_sq_norm (u : EllTwo) : Summable fun n : ℤ => ‖(u : ℤ → ℂ) n‖ ^ 2 := by
  have h := (memℓp_gen_iff (p := 2) two_toReal_pos).1 u.2
  simpa [two_toReal] using h

/-- The squared `ℓ²(ℤ)` norm is the sum of the squared moduli of the coordinates. -/
theorem norm_sq_eq_tsum (u : EllTwo) : ‖u‖ ^ 2 = ∑' n : ℤ, ‖(u : ℤ → ℂ) n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum two_toReal_pos u
  simpa [two_toReal] using h

private theorem memℓp_of_summable_sq {f : ℤ → ℂ} (hf : Summable fun n => ‖f n‖ ^ 2) :
    Memℓp f 2 := by
  rw [memℓp_gen_iff two_toReal_pos]
  simpa [two_toReal] using hf

private theorem norm_le_of_tsum_sq_le {u : EllTwo} {C : ℝ} (hC : 0 ≤ C)
    (h : ∑' n : ℤ, ‖(u : ℤ → ℂ) n‖ ^ 2 ≤ C ^ 2) : ‖u‖ ≤ C := by
  refine lp.norm_le_of_tsum_le two_toReal_pos hC ?_
  simpa [two_toReal] using h

/-! ## Translations -/

/-- Translating an `ℓ²(ℤ)` sequence by `k` keeps it square-summable. -/
theorem memℓp_comp_add (u : EllTwo) (k : ℤ) :
    Memℓp (fun n : ℤ => (u : ℤ → ℂ) (n + k)) 2 :=
  memℓp_of_summable_sq <|
    (Equiv.addRight k).summable_iff.2 (summable_sq_norm u)

/-- The translation `(T_k u)(n) = u(n+k)` as a linear map on `ℓ²(ℤ)`. -/
noncomputable def shiftLinear (k : ℤ) : EllTwo →ₗ[ℂ] EllTwo where
  toFun u := ⟨fun n => (u : ℤ → ℂ) (n + k), memℓp_comp_add u k⟩
  map_add' u v := by
    ext n
    simp only [lp.coeFn_add]
    rfl
  map_smul' c u := by
    ext n
    simp

theorem shiftLinear_apply (k : ℤ) (u : EllTwo) (n : ℤ) :
    (shiftLinear k u : ℤ → ℂ) n = (u : ℤ → ℂ) (n + k) := rfl

theorem norm_shiftLinear (k : ℤ) (u : EllTwo) : ‖shiftLinear k u‖ = ‖u‖ := by
  have h1 := norm_sq_eq_tsum (shiftLinear k u)
  have h2 := norm_sq_eq_tsum u
  simp only [shiftLinear_apply] at h1
  have h3 : ∑' n : ℤ, ‖(u : ℤ → ℂ) (n + k)‖ ^ 2 = ∑' n : ℤ, ‖(u : ℤ → ℂ) n‖ ^ 2 :=
    (Equiv.addRight k).tsum_eq (fun n => ‖(u : ℤ → ℂ) n‖ ^ 2)
  have h4 : ‖shiftLinear k u‖ ^ 2 = ‖u‖ ^ 2 := by rw [h1, h3, h2]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h4

/-- The translation `(T_k u)(n) = u(n+k)` as a bounded operator on `ℓ²(ℤ)`. -/
noncomputable def shift (k : ℤ) : EllTwo →L[ℂ] EllTwo :=
  (shiftLinear k).mkContinuous 1 fun u => by rw [one_mul, norm_shiftLinear]

@[simp]
theorem shift_apply (k : ℤ) (u : EllTwo) (n : ℤ) :
    (shift k u : ℤ → ℂ) n = (u : ℤ → ℂ) (n + k) := rfl

theorem norm_shift_apply (k : ℤ) (u : EllTwo) : ‖shift k u‖ = ‖u‖ :=
  norm_shiftLinear k u

theorem norm_shift_le (k : ℤ) : ‖shift k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul, norm_shift_apply]

theorem shift_mul_shift (j k : ℤ) : shift j * shift k = shift (j + k) := by
  ext u n
  simp [add_assoc]

theorem shift_zero : shift 0 = 1 := by
  ext u n
  simp

/-- The translation by `k` as a unit of the operator algebra, with inverse the translation
by `-k`. -/
noncomputable def shiftUnit (k : ℤ) : (EllTwo →L[ℂ] EllTwo)ˣ where
  val := shift k
  inv := shift (-k)
  val_inv := by rw [shift_mul_shift, add_neg_cancel, shift_zero]
  inv_val := by rw [shift_mul_shift, neg_add_cancel, shift_zero]

/-! ## Multiplication operators -/

/-- Multiplication by a bounded sequence keeps a sequence square-summable. -/
theorem memℓp_mul_of_bounded {g : ℤ → ℂ} {C : ℝ} (hg : ∀ n, ‖g n‖ ≤ C) (u : EllTwo) :
    Memℓp (fun n : ℤ => g n * (u : ℤ → ℂ) n) 2 := by
  refine memℓp_of_summable_sq <|
    Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((summable_sq_norm u).mul_left (C ^ 2))
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hg n) 2) (by positivity)

/-- The multiplication map `(M_g u)(n) = g(n) u(n)` for a sequence `g` bounded by `C`. -/
noncomputable def mulLinear (g : ℤ → ℂ) {C : ℝ} (hg : ∀ n, ‖g n‖ ≤ C) :
    EllTwo →ₗ[ℂ] EllTwo where
  toFun u := ⟨fun n => g n * (u : ℤ → ℂ) n, memℓp_mul_of_bounded hg u⟩
  map_add' u v := by
    ext n
    simp only [lp.coeFn_add, Pi.add_apply, mul_add]
  map_smul' c u := by
    ext n
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    change g n * (c * (u : ℤ → ℂ) n) = c * (g n * (u : ℤ → ℂ) n)
    ring

theorem mulLinear_apply (g : ℤ → ℂ) {C : ℝ} (hg : ∀ n, ‖g n‖ ≤ C) (u : EllTwo) (n : ℤ) :
    (mulLinear g hg u : ℤ → ℂ) n = g n * (u : ℤ → ℂ) n := rfl

theorem norm_mulLinear_le (g : ℤ → ℂ) {C : ℝ} (hg : ∀ n, ‖g n‖ ≤ C) (u : EllTwo) :
    ‖mulLinear g hg u‖ ≤ C * ‖u‖ := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hg 0)
  have hle : ∀ n : ℤ, ‖g n * (u : ℤ → ℂ) n‖ ^ 2 ≤ C ^ 2 * ‖(u : ℤ → ℂ) n‖ ^ 2 := fun n => by
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hg n) 2) (by positivity)
  refine norm_le_of_tsum_sq_le (by positivity) ?_
  simp only [mulLinear_apply]
  rw [mul_pow, norm_sq_eq_tsum, ← tsum_mul_left]
  exact Summable.tsum_le_tsum hle
    (Summable.of_nonneg_of_le (fun n => by positivity) hle
      ((summable_sq_norm u).mul_left (C ^ 2)))
    ((summable_sq_norm u).mul_left _)

/-- The multiplication operator `(M_g u)(n) = g(n) u(n)` for a sequence `g` bounded by `C`. -/
noncomputable def mulOp (g : ℤ → ℂ) {C : ℝ} (hg : ∀ n, ‖g n‖ ≤ C) : EllTwo →L[ℂ] EllTwo :=
  (mulLinear g hg).mkContinuous C (norm_mulLinear_le g hg)

@[simp]
theorem mulOp_apply (g : ℤ → ℂ) {C : ℝ} (hg : ∀ n, ‖g n‖ ≤ C) (u : EllTwo) (n : ℤ) :
    (mulOp g hg u : ℤ → ℂ) n = g n * (u : ℤ → ℂ) n := rfl

theorem norm_mulOp_le (g : ℤ → ℂ) {C : ℝ} (hg : ∀ n, ‖g n‖ ≤ C) : ‖mulOp g hg‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ ((norm_nonneg _).trans (hg 0)) _

/-! ## The almost Mathieu operator -/

/-- **Almost Mathieu potential.** `v(n) = 2λ cos(2π(θ+nα))`, as a complex number. -/
noncomputable def potential (α coupling θ : ℝ) (n : ℤ) : ℂ :=
  ((2 * coupling * Real.cos (2 * Real.pi * (θ + (n : ℝ) * α)) : ℝ) : ℂ)

theorem norm_potential_le (α coupling θ : ℝ) (n : ℤ) :
    ‖potential α coupling θ n‖ ≤ 2 * |coupling| := by
  rw [potential, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
  have h := Real.abs_cos_le_one (2 * Real.pi * (θ + (n : ℝ) * α))
  have hc := abs_nonneg coupling
  nlinarith

theorem conj_potential (α coupling θ : ℝ) (n : ℤ) :
    conj (potential α coupling θ n) = potential α coupling θ n :=
  Complex.conj_ofReal _

/-- **Almost Mathieu operator (predicate).** A bounded operator `H` on `ℓ²(ℤ)` is an almost
Mathieu operator with frequency `α`, coupling `λ` and phase `θ` when
`(Hu)(n) = u(n+1) + u(n-1) + 2λ cos(2π(θ+nα)) u(n)` for every `u` and `n`. This is the same
coordinate formula as `TenMartiniWanted.IsAlmostMathieuOperator`. -/
def IsAlmostMathieuOperator (α coupling θ : ℝ) (H : EllTwo →L[ℂ] EllTwo) : Prop :=
  ∀ (u : EllTwo) (n : ℤ),
    H u n =
      u (n + 1) + u (n - 1) +
        ((2 * coupling * Real.cos (2 * Real.pi * (θ + (n : ℝ) * α)) : ℝ) : ℂ) * u n

/-- **Almost Mathieu operator.** `H = T₁ + T₋₁ + M_v` with `v(n) = 2λ cos(2π(θ+nα))`. -/
noncomputable def almostMathieuOp (α coupling θ : ℝ) : EllTwo →L[ℂ] EllTwo :=
  shift 1 + shift (-1) + mulOp (potential α coupling θ) (norm_potential_le α coupling θ)

theorem almostMathieuOp_apply (α coupling θ : ℝ) (u : EllTwo) (n : ℤ) :
    (almostMathieuOp α coupling θ u : ℤ → ℂ) n =
      (u : ℤ → ℂ) (n + 1) + (u : ℤ → ℂ) (n - 1) + potential α coupling θ n * (u : ℤ → ℂ) n := by
  simp [almostMathieuOp, sub_eq_add_neg]

/-- The constructed operator satisfies the almost Mathieu coordinate formula. -/
theorem isAlmostMathieuOperator_almostMathieuOp (α coupling θ : ℝ) :
    IsAlmostMathieuOperator α coupling θ (almostMathieuOp α coupling θ) := fun u n => by
  rw [almostMathieuOp_apply]
  rfl

/-- The coordinate formula determines the operator. -/
theorem IsAlmostMathieuOperator.eq {α coupling θ : ℝ} {H : EllTwo →L[ℂ] EllTwo}
    (hH : IsAlmostMathieuOperator α coupling θ H) : H = almostMathieuOp α coupling θ := by
  ext u n
  rw [hH u n, isAlmostMathieuOperator_almostMathieuOp α coupling θ u n]

theorem isAlmostMathieuOperator_iff {α coupling θ : ℝ} {H : EllTwo →L[ℂ] EllTwo} :
    IsAlmostMathieuOperator α coupling θ H ↔ H = almostMathieuOp α coupling θ :=
  ⟨IsAlmostMathieuOperator.eq, fun h => h ▸ isAlmostMathieuOperator_almostMathieuOp α coupling θ⟩

/-- `‖H‖ ≤ 2 + 2|λ|`. -/
theorem norm_almostMathieuOp_le (α coupling θ : ℝ) :
    ‖almostMathieuOp α coupling θ‖ ≤ 2 + 2 * |coupling| := by
  unfold almostMathieuOp
  calc _ ≤ ‖shift 1 + shift (-1)‖ + ‖mulOp (potential α coupling θ) _‖ := norm_add_le _ _
    _ ≤ (‖shift 1‖ + ‖shift (-1)‖) + 2 * |coupling| :=
        add_le_add (norm_add_le _ _) (norm_mulOp_le _ _)
    _ ≤ (1 + 1) + 2 * |coupling| := by
        gcongr
        · exact norm_shift_le 1
        · exact norm_shift_le (-1)
    _ = 2 + 2 * |coupling| := by norm_num

instance : Nontrivial EllTwo := by
  classical
  refine ⟨⟨lp.single 2 (0 : ℤ) (1 : ℂ), 0, fun h => ?_⟩⟩
  have := congrArg (fun u : EllTwo => (u : ℤ → ℂ) 0) h
  simp at this

/-- **Three of the five Ten Martini clauses.** For all real `α, λ, θ` there is a bounded
almost Mathieu operator on `ℓ²(ℤ)`, and its spectrum is nonempty and compact. -/
theorem exists_isAlmostMathieuOperator_spectrum_nonempty_isCompact (α coupling θ : ℝ) :
    ∃ H : EllTwo →L[ℂ] EllTwo,
      IsAlmostMathieuOperator α coupling θ H ∧
        (spectrum ℂ H).Nonempty ∧ IsCompact (spectrum ℂ H) :=
  ⟨almostMathieuOp α coupling θ, isAlmostMathieuOperator_almostMathieuOp α coupling θ,
    spectrum.nonempty _, spectrum.isCompact _⟩

/-! ## Self-adjointness -/

theorem inner_shift_left (k : ℤ) (u w : EllTwo) :
    inner ℂ (shift k u) w = inner ℂ u (shift (-k) w) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  simp only [shift_apply]
  rw [← (Equiv.addRight k).tsum_eq
    (fun n => inner ℂ ((u : ℤ → ℂ) n) ((w : ℤ → ℂ) (n + -k)))]
  simp

theorem inner_mulOp_left (g : ℤ → ℂ) {C : ℝ} (hg : ∀ n, ‖g n‖ ≤ C)
    (hreal : ∀ n, conj (g n) = g n) (u w : EllTwo) :
    inner ℂ (mulOp g hg u) w = inner ℂ u (mulOp g hg w) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  funext n
  simp only [mulOp_apply, RCLike.inner_apply, map_mul, hreal]
  ring

/-- The almost Mathieu operator is self-adjoint. -/
theorem isSelfAdjoint_almostMathieuOp (α coupling θ : ℝ) :
    IsSelfAdjoint (almostMathieuOp α coupling θ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u w
  simp only [ContinuousLinearMap.coe_coe, almostMathieuOp, add_apply,
    inner_add_left, inner_add_right, inner_shift_left,
    inner_mulOp_left _ _ (conj_potential α coupling θ), neg_neg]
  ring

/-! ## Phase covariance -/

theorem potential_add_one (α coupling θ : ℝ) (n : ℤ) :
    potential α coupling θ (n + 1) = potential α coupling (θ + α) n := by
  simp only [potential]
  congr 4
  push_cast
  ring

theorem potential_add_int (α coupling θ : ℝ) (m : ℤ) :
    potential α coupling (θ + m) = potential α coupling θ := by
  funext n
  simp only [potential]
  rw [show 2 * Real.pi * (θ + m + n * α) = 2 * Real.pi * (θ + n * α) + m * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi]

theorem almostMathieuOp_add_int (α coupling θ : ℝ) (m : ℤ) :
    almostMathieuOp α coupling (θ + m) = almostMathieuOp α coupling θ := by
  ext u n
  rw [almostMathieuOp_apply, almostMathieuOp_apply, potential_add_int]

/-- **Phase covariance.** Conjugating by the unit translation advances the phase by `α`:
`T₁ H_θ T₁⁻¹ = H_{θ+α}`. -/
theorem shiftUnit_conj_almostMathieuOp (α coupling θ : ℝ) :
    (shiftUnit 1 : EllTwo →L[ℂ] EllTwo) * almostMathieuOp α coupling θ *
        ((shiftUnit 1)⁻¹ : (EllTwo →L[ℂ] EllTwo)ˣ) =
      almostMathieuOp α coupling (θ + α) := by
  ext u n
  change (almostMathieuOp α coupling θ (shift (-1) u) : ℤ → ℂ) (n + 1) = _
  rw [almostMathieuOp_apply, almostMathieuOp_apply, shift_apply, shift_apply, shift_apply,
    potential_add_one]
  rw [show n + 1 + 1 + -1 = n + 1 by ring, show n + 1 - 1 + -1 = n - 1 by ring,
    show n + 1 + -1 = n by ring]

theorem spectrum_almostMathieuOp_add (α coupling θ : ℝ) :
    spectrum ℂ (almostMathieuOp α coupling (θ + α)) =
      spectrum ℂ (almostMathieuOp α coupling θ) := by
  rw [← shiftUnit_conj_almostMathieuOp, spectrum.units_conjugate]

theorem spectrum_almostMathieuOp_add_nsmul (α coupling θ : ℝ) (k : ℕ) :
    spectrum ℂ (almostMathieuOp α coupling (θ + k * α)) =
      spectrum ℂ (almostMathieuOp α coupling θ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [show θ + ((k + 1 : ℕ) : ℝ) * α = (θ + k * α) + α by push_cast; ring,
        spectrum_almostMathieuOp_add, ih]

/-- The spectrum is unchanged by the phase shifts `θ ↦ θ + nα`, `n ∈ ℤ`. -/
theorem spectrum_almostMathieuOp_add_zsmul (α coupling θ : ℝ) (n : ℤ) :
    spectrum ℂ (almostMathieuOp α coupling (θ + n * α)) =
      spectrum ℂ (almostMathieuOp α coupling θ) := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · exact_mod_cast spectrum_almostMathieuOp_add_nsmul α coupling θ k
  · have h := spectrum_almostMathieuOp_add_nsmul α coupling (θ + ((-(k : ℤ) : ℤ) : ℝ) * α) k
    rw [show θ + ((-(k : ℤ) : ℤ) : ℝ) * α + (k : ℝ) * α = θ by push_cast; ring] at h
    exact h.symm

/-! ## Spectral stability and phase independence -/

/-- **Spectral stability for a self-adjoint comparison element.** In a unital C⋆-algebra, if
`b` is self-adjoint then every spectral value of any `a` lies within `‖a - b‖` of the spectrum
of `b`. -/
theorem infDist_spectrum_le_norm_sub {A : Type*} [CStarAlgebra A] {a b : A}
    (hb : IsSelfAdjoint b) {z : ℂ} (hz : z ∈ spectrum ℂ a) :
    Metric.infDist z (spectrum ℂ b) ≤ ‖a - b‖ := by
  by_contra hlt'
  have hlt := not_le.1 hlt'
  set D := Metric.infDist z (spectrum ℂ b) with hDdef
  have hD : 0 < D := (norm_nonneg _).trans_lt hlt
  have hzb : z ∉ spectrum ℂ b := fun h => by
    have := Metric.infDist_zero_of_mem h
    linarith
  obtain ⟨c, hc⟩ := spectrum.notMem_iff.1 hzb
  have hnormal : IsStarNormal (c : A) := by
    rw [hc]
    refine ⟨?_⟩
    rw [star_sub, hb.star_eq, ← algebraMap_star_comm]
    refine Commute.sub_left (Commute.sub_right ?_ ?_) (Commute.sub_right ?_ (Commute.refl b))
    · exact Algebra.commute_algebraMap_left _ _
    · exact Algebra.commute_algebraMap_left _ _
    · exact Algebra.commute_algebraMap_right _ _
  have hinv : ‖((c⁻¹ : Aˣ) : A)‖ ≤ D⁻¹ := by
    set r : ℝ≥0 := ⟨D⁻¹, inv_nonneg.2 hD.le⟩
    have hsr : spectralRadius ℂ ((c⁻¹ : Aˣ) : A) ≤ (r : ℝ≥0∞) := by
      refine iSup₂_le fun k hk₀ => ?_
      rw [quasispectrum_eq_spectrum_union_zero] at hk₀
      rcases hk₀ with hk | hk
      swap
      · rw [Set.mem_singleton_iff] at hk
        simp [hk]
      rw [← spectrum.map_inv c] at hk
      have hk' : k⁻¹ ∈ spectrum ℂ (c : A) := hk
      rw [hc, ← spectrum.singleton_sub_eq] at hk'
      obtain ⟨w, hw, μ, hμ, hwμ⟩ := hk'
      rw [Set.mem_singleton_iff] at hw
      subst hw
      have hdist : D ≤ ‖w - μ‖ := by
        rw [← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem hμ
      have hpos : 0 < ‖w - μ‖ := hD.trans_le hdist
      have hk_eq : k = (w - μ)⁻¹ := by
        have hwμ' : w - μ = k⁻¹ := hwμ
        rw [hwμ', inv_inv]
      rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm, hk_eq, norm_inv]
      exact inv_anti₀ hD hdist
    have := hnormal
    rw [IsStarNormal.spectralRadius_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
      coe_nnNorm] at hsr
    exact hsr
  set t : A := ((c⁻¹ : Aˣ) : A) * (a - b)
  have ht : ‖t‖ < 1 := by
    calc ‖t‖ ≤ ‖((c⁻¹ : Aˣ) : A)‖ * ‖a - b‖ := norm_mul_le _ _
      _ ≤ D⁻¹ * ‖a - b‖ := mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
      _ < D⁻¹ * D := mul_lt_mul_of_pos_left hlt (inv_pos.2 hD)
      _ = 1 := inv_mul_cancel₀ hD.ne'
  have hunit : IsUnit (algebraMap ℂ A z - a) := by
    refine ⟨c * Units.oneSub t ht, ?_⟩
    rw [Units.val_mul, Units.val_oneSub, mul_sub, mul_one, ← mul_assoc, Units.mul_inv, one_mul,
      hc]
    abel
  exact (spectrum.mem_iff.1 hz) hunit

/-- **Lipschitz dependence on the phase.** `‖H_θ - H_θ'‖ ≤ 4π|λ||θ - θ'|`. -/
theorem norm_almostMathieuOp_sub_le (α coupling θ θ' : ℝ) :
    ‖almostMathieuOp α coupling θ - almostMathieuOp α coupling θ'‖ ≤
      4 * Real.pi * |coupling| * |θ - θ'| := by
  have hdiff : ∀ n : ℤ, ‖potential α coupling θ n - potential α coupling θ' n‖ ≤
      4 * Real.pi * |coupling| * |θ - θ'| := fun n => by
    set a := 2 * Real.pi * (θ + (n : ℝ) * α)
    set b := 2 * Real.pi * (θ' + (n : ℝ) * α)
    have h : potential α coupling θ n - potential α coupling θ' n =
        ((2 * coupling * (Real.cos a - Real.cos b) : ℝ) : ℂ) := by
      simp only [potential, a, b]
      push_cast
      ring
    have hab : |a - b| = 2 * Real.pi * |θ - θ'| := by
      rw [show a - b = 2 * Real.pi * (θ - θ') by simp only [a, b]; ring, abs_mul,
        abs_of_pos Real.two_pi_pos]
    rw [h, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
    calc 2 * |coupling| * |Real.cos a - Real.cos b| ≤ 2 * |coupling| * |a - b| := by
          exact mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le a b) (by positivity)
      _ = 4 * Real.pi * |coupling| * |θ - θ'| := by rw [hab]; ring
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have heq : (almostMathieuOp α coupling θ - almostMathieuOp α coupling θ') u =
      mulLinear (fun n => potential α coupling θ n - potential α coupling θ' n) hdiff u := by
    ext n
    rw [mulLinear_apply]
    change (almostMathieuOp α coupling θ u - almostMathieuOp α coupling θ' u : EllTwo) n = _
    rw [lp.coeFn_sub, Pi.sub_apply, almostMathieuOp_apply, almostMathieuOp_apply]
    ring
  rw [heq]
  exact norm_mulLinear_le _ hdiff u

/-- **Phase independence of the spectrum (irrational frequency).** For irrational `α` the
spectrum of the almost Mathieu operator does not depend on the phase `θ`. -/
theorem spectrum_almostMathieuOp_eq_of_irrational {α : ℝ} (hα : Irrational α) (coupling : ℝ)
    (θ θ' : ℝ) :
    spectrum ℂ (almostMathieuOp α coupling θ) = spectrum ℂ (almostMathieuOp α coupling θ') := by
  have hdense : Dense (AddSubgroup.closure {α, (1 : ℝ)} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.2 (by simpa using hα)
  suffices key : ∀ θ θ' : ℝ,
      spectrum ℂ (almostMathieuOp α coupling θ') ⊆ spectrum ℂ (almostMathieuOp α coupling θ) from
    (key θ' θ).antisymm (key θ θ')
  intro θ θ' z hz
  have hne : (spectrum ℂ (almostMathieuOp α coupling θ)).Nonempty := spectrum.nonempty _
  rw [← (spectrum.isCompact (almostMathieuOp α coupling θ)).isClosed.closure_eq,
    Metric.mem_closure_iff_infDist_zero hne]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) Metric.infDist_nonneg
  set K := 4 * Real.pi * |coupling| + 1
  have hK : 0 < K := by positivity
  obtain ⟨y, hyball, hy⟩ := Metric.dense_iff.1 hdense (θ' - θ) (ε / K) (div_pos hε hK)
  obtain ⟨n, m, rfl⟩ := AddSubgroup.mem_closure_pair.1 hy
  set φ := θ + (n : ℝ) * α + (m : ℝ)
  have hφ : spectrum ℂ (almostMathieuOp α coupling φ) =
      spectrum ℂ (almostMathieuOp α coupling θ) := by
    simp only [φ]
    rw [almostMathieuOp_add_int, spectrum_almostMathieuOp_add_zsmul]
  have hclose : |θ' - φ| < ε / K := by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hyball
    convert hyball using 2
    simp only [φ, zsmul_eq_mul, mul_one]
    ring
  rw [← hφ, zero_add]
  calc Metric.infDist z (spectrum ℂ (almostMathieuOp α coupling φ))
      ≤ ‖almostMathieuOp α coupling θ' - almostMathieuOp α coupling φ‖ :=
        infDist_spectrum_le_norm_sub (isSelfAdjoint_almostMathieuOp α coupling φ) hz
    _ ≤ 4 * Real.pi * |coupling| * |θ' - φ| := norm_almostMathieuOp_sub_le α coupling θ' φ
    _ ≤ K * |θ' - φ| := by gcongr; linarith
    _ ≤ K * (ε / K) := by gcongr
    _ = ε := by field_simp

end MathlibExt.Analysis.AlmostMathieu
