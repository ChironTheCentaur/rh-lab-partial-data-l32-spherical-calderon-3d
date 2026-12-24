/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.Analysis.Fourier.DFTMatrix

/-!
# Chambers' formula and periodic Aubry duality for the almost Mathieu operator

Let `α = p/q` with `p` and `q ≥ 1` coprime. Bloch reduction of the almost Mathieu operator
`(Hu)(n) = u(n+1) + u(n-1) + 2λ cos(2π(θ + nα)) u(n)` to `u(n+q) = e^{2πiqκ} u(n)`, in the gauge
`u(n) = e^{2πinκ} φ(n)`, gives the `q × q` Floquet matrix `floquetMatrix q p λ θ κ` with diagonal
`2λ cos(2π(θ + jp/q))`, `e^{2πiκ}` at `(j, j+1)` and `e^{-2πiκ}` at `(j, j-1)`, indices mod `q`.

## Main results

* `chambers_formula`: `det(E - M(θ, κ)) = Q(E) - 2λ^q cos(2πqθ) - 2 cos(2πqκ)` with
  `Q = chambersQ q p λ` independent of `θ` and `κ` (Chambers 1965).
* `dftMatrix_mul_floquetMatrix`: for `λ ≠ 0`, the Fourier matrix `Matrix.dftMatrix q p`
  intertwines `M_λ(θ, κ)` with `λ M_{λ⁻¹}(-κ, θ)` (periodic Aubry duality).
* `det_floquet_aubry` and `chambersQ_aubry`: `Q_λ(E) = λ^q Q_{λ⁻¹}(E/λ)`.

## Method

`det(E - M)` is evaluated from a symbolic determinant in the Laurent ring
`ℂ[z^{±1}, w^{±1}] = AddMonoidAlgebra ℂ (ℤ × ℤ)`, with `z = e^{2πiθ}` and `w = e^{2πiκ}`.
Every entry has exponents in the `ℓ¹` unit ball, so the determinant has exponents in the ball of
radius `q` (`degLE_det_linForm`). Cyclically relabelling the sites multiplies `z` by `e^{2πip/q}`,
and a diagonal gauge multiplies `w` by `e^{-2πi/q}`; both leave the determinant unchanged
(`twist_zChar_det`, `twist_wChar_det`), so every exponent is divisible by `q`. Only
`1, z^{±q}, w^{±q}` survive (`coeff_det_eq_zero_of_notMem`), and their coefficients come from a
leading-term computation of the Leibniz expansion (`coeff_det_eq`): `-λ^q` for `z^{±q}` (this
uses `gcd(p, q) = 1` through the parity of `q + p(q-1)`) and `-1` for `w^{±q}`.
-/

@[expose] public section

open Complex Matrix

namespace MathlibExt.Analysis.AlmostMathieu

/-! ## Two-variable Laurent polynomials -/

/-- The ring `ℂ[z^{±1}, w^{±1}]` of complex Laurent polynomials in two variables. -/
abbrev Laurent2 : Type := AddMonoidAlgebra ℂ (ℤ × ℤ)

/-- The character `(a, b) ↦ exp(2π i (a s + b t))` of `ℤ × ℤ`. -/
noncomputable def expChar (s t : ℂ) : Multiplicative (ℤ × ℤ) →* ℂ where
  toFun x := Complex.exp (2 * Real.pi * I * (((x.toAdd).1 : ℂ) * s + ((x.toAdd).2 : ℂ) * t))
  map_one' := by simp
  map_mul' x y := by
    rw [← Complex.exp_add]
    congr 1
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, Int.cast_add]
    ring

theorem expChar_apply (s t : ℂ) (a b : ℤ) :
    expChar s t (Multiplicative.ofAdd (a, b)) =
      Complex.exp (2 * Real.pi * I * ((a : ℂ) * s + (b : ℂ) * t)) := rfl

/-- Evaluation `z ↦ exp(2π i s)`, `w ↦ exp(2π i t)`. -/
noncomputable def evalAt (s t : ℂ) : Laurent2 →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (ℤ × ℤ) (expChar s t)

theorem evalAt_single (s t : ℂ) (x : ℤ × ℤ) (c : ℂ) :
    evalAt s t (AddMonoidAlgebra.single x c) = c * expChar s t (Multiplicative.ofAdd x) := by
  simp [evalAt, smul_eq_mul]

/-- The monoid hom `x ↦ χ(x) X^x` used to twist coefficients by a character. -/
noncomputable def twistHom (χ : Multiplicative (ℤ × ℤ) →* ℂ) :
    Multiplicative (ℤ × ℤ) →* Laurent2 where
  toFun x := AddMonoidAlgebra.single x.toAdd (χ x)
  map_one' := by simp [AddMonoidAlgebra.one_def]
  map_mul' x y := by simp [AddMonoidAlgebra.single_mul_single]

/-- Twisting by a character: `X^x ↦ χ(x) X^x`. -/
noncomputable def twist (χ : Multiplicative (ℤ × ℤ) →* ℂ) : Laurent2 →ₐ[ℂ] Laurent2 :=
  AddMonoidAlgebra.lift ℂ Laurent2 (ℤ × ℤ) (twistHom χ)

theorem twist_single (χ : Multiplicative (ℤ × ℤ) →* ℂ) (x : ℤ × ℤ) (c : ℂ) :
    twist χ (AddMonoidAlgebra.single x c) =
      AddMonoidAlgebra.single x (χ (Multiplicative.ofAdd x) * c) := by
  simp [twist, twistHom, mul_comm]

theorem coeff_twist (χ : Multiplicative (ℤ × ℤ) →* ℂ) (f : Laurent2) (x : ℤ × ℤ) :
    (twist χ f).coeff x = χ (Multiplicative.ofAdd x) * f.coeff x := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [AddMonoidAlgebra.coeff_add, hf, hg, mul_add]
  | single y c =>
      rw [twist_single]
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · subst h; rfl
      · simp

/-! ## Linear degree bounds -/

/-- `f` has all its exponents `x` with `ℓ x ≤ r`. -/
def DegLE (ℓ : ℤ × ℤ →+ ℤ) (r : ℤ) (f : Laurent2) : Prop :=
  ∀ x ∈ f.coeff.support, ℓ x ≤ r

theorem DegLE.coeff_eq_zero {ℓ : ℤ × ℤ →+ ℤ} {r : ℤ} {f : Laurent2} (hf : DegLE ℓ r f)
    {x : ℤ × ℤ} (hx : r < ℓ x) : f.coeff x = 0 := by
  by_contra h
  exact absurd (hf x (Finsupp.mem_support_iff.2 h)) (not_le.2 hx)

theorem DegLE.mono {ℓ : ℤ × ℤ →+ ℤ} {r s : ℤ} {f : Laurent2} (hf : DegLE ℓ r f) (h : r ≤ s) :
    DegLE ℓ s f := fun x hx => (hf x hx).trans h

theorem degLE_zero (ℓ : ℤ × ℤ →+ ℤ) (r : ℤ) : DegLE ℓ r 0 := by
  intro x hx
  simp at hx

theorem degLE_single {ℓ : ℤ × ℤ →+ ℤ} {r : ℤ} {x : ℤ × ℤ} (c : ℂ) (h : ℓ x ≤ r) :
    DegLE ℓ r (AddMonoidAlgebra.single x c) := by
  intro y hy
  rw [AddMonoidAlgebra.coeff_single] at hy
  have := Finsupp.support_single_subset hy
  rw [Finset.mem_singleton] at this
  exact this ▸ h

theorem DegLE.add {ℓ : ℤ × ℤ →+ ℤ} {r : ℤ} {f g : Laurent2} (hf : DegLE ℓ r f)
    (hg : DegLE ℓ r g) : DegLE ℓ r (f + g) := by
  intro x hx
  rw [AddMonoidAlgebra.coeff_add] at hx
  rcases Finset.mem_union.1 (Finsupp.support_add hx) with h | h
  · exact hf x h
  · exact hg x h

theorem DegLE.neg {ℓ : ℤ × ℤ →+ ℤ} {r : ℤ} {f : Laurent2} (hf : DegLE ℓ r f) :
    DegLE ℓ r (-f) := by
  intro x hx
  apply hf x
  simpa [AddMonoidAlgebra.coeff_neg] using hx

theorem DegLE.sub {ℓ : ℤ × ℤ →+ ℤ} {r : ℤ} {f g : Laurent2} (hf : DegLE ℓ r f)
    (hg : DegLE ℓ r g) : DegLE ℓ r (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem DegLE.zsmul {ℓ : ℤ × ℤ →+ ℤ} {r : ℤ} {f : Laurent2} (hf : DegLE ℓ r f) (n : ℤ) :
    DegLE ℓ r (n • f) := by
  intro x hx
  apply hf x
  rw [Finsupp.mem_support_iff] at hx ⊢
  intro h0
  apply hx
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, h0, smul_zero]

theorem DegLE.mul {ℓ : ℤ × ℤ →+ ℤ} {r s : ℤ} {f g : Laurent2} (hf : DegLE ℓ r f)
    (hg : DegLE ℓ s g) : DegLE ℓ (r + s) (f * g) := by
  classical
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset f g hx)
  rw [map_add]
  exact add_le_add (hf y hy) (hg z hz)

theorem degLE_sum {ι : Type*} (s : Finset ι) {ℓ : ℤ × ℤ →+ ℤ} {r : ℤ} {f : ι → Laurent2}
    (hf : ∀ i ∈ s, DegLE ℓ r (f i)) : DegLE ℓ r (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using degLE_zero ℓ r
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem degLE_prod {ι : Type*} (s : Finset ι) {ℓ : ℤ × ℤ →+ ℤ} {r : ι → ℤ}
    {f : ι → Laurent2} (hf : ∀ i ∈ s, DegLE ℓ (r i) (f i)) :
    DegLE ℓ (∑ i ∈ s, r i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, AddMonoidAlgebra.one_def]
      exact degLE_single 1 (by simp)
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem degLE_det {n : ℕ} {ℓ : ℤ × ℤ →+ ℤ} {r : ℤ} (A : Matrix (Fin n) (Fin n) Laurent2)
    (hA : ∀ j k, DegLE ℓ r (A j k)) : DegLE ℓ (n * r) A.det := by
  rw [Matrix.det_apply]
  refine degLE_sum _ fun σ _ => ?_
  rw [Units.smul_def]
  refine DegLE.zsmul ?_ _
  have h := degLE_prod Finset.univ (r := fun _ => r) (fun i _ => hA (σ i) i)
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using h

/-- **Top-degree term of a product.** If each `f i` is `c i X^{x i}` plus terms of `ℓ`-degree
`≤ 0`, with `ℓ (x i) = 1`, then `∏ f i` is `(∏ c i) X^{∑ x i}` plus terms of `ℓ`-degree
`≤ |s| - 1`. -/
theorem prod_eq_single_add {ι : Type*} (s : Finset ι) {ℓ : ℤ × ℤ →+ ℤ} (f : ι → Laurent2)
    (x : ι → ℤ × ℤ) (c : ι → ℂ) (hx : ∀ i ∈ s, ℓ (x i) = 1)
    (hf : ∀ i ∈ s, DegLE ℓ 0 (f i - AddMonoidAlgebra.single (x i) (c i))) :
    ∃ h : Laurent2, DegLE ℓ ((s.card : ℤ) - 1) h ∧
      ∏ i ∈ s, f i = AddMonoidAlgebra.single (∑ i ∈ s, x i) (∏ i ∈ s, c i) + h := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨0, degLE_zero _ _, ?_⟩
      simp [AddMonoidAlgebra.one_def]
  | insert a s ha ih =>
      obtain ⟨h, hh, hprod⟩ := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
        (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      set g := f a - AddMonoidAlgebra.single (x a) (c a)
      have hg : DegLE ℓ 0 g := hf a (Finset.mem_insert_self a s)
      have hxa : ℓ (x a) = 1 := hx a (Finset.mem_insert_self a s)
      have hX : ℓ (∑ i ∈ s, x i) = s.card := by
        rw [map_sum, Finset.sum_congr rfl (fun i hi => hx i (Finset.mem_insert_of_mem hi))]
        simp
      have hS : DegLE ℓ (s.card) (AddMonoidAlgebra.single (∑ i ∈ s, x i) (∏ i ∈ s, c i)) :=
        degLE_single _ hX.le
      have hfa : f a = g + AddMonoidAlgebra.single (x a) (c a) := by simp [g]
      refine ⟨g * AddMonoidAlgebra.single (∑ i ∈ s, x i) (∏ i ∈ s, c i) + g * h +
        AddMonoidAlgebra.single (x a) (c a) * h, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem ha]
        push_cast
        refine ((hg.mul hS).mono ?_).add ((hg.mul hh).mono ?_) |>.add
          (((degLE_single (c a) hxa.le).mul hh).mono ?_) <;> omega
      · rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, hprod, hfa,
          ← AddMonoidAlgebra.single_mul_single]
        ring

/-- **Leading coefficient of a determinant.** Suppose every entry has `ℓ`-degree `≤ 1`, the
entries off the permutation `σ₀` have `ℓ`-degree `≤ 0`, and the entry `A (σ₀ i) i` is
`c i X^{x i}` plus terms of `ℓ`-degree `≤ 0`, where `ℓ (x i) = 1`. Then the coefficient of
`X^{∑ x i}` in `det A` is `sign σ₀ · ∏ c i`. -/
theorem coeff_det_eq {n : ℕ} {ℓ : ℤ × ℤ →+ ℤ} (A : Matrix (Fin n) (Fin n) Laurent2)
    (σ₀ : Equiv.Perm (Fin n)) (x : Fin n → ℤ × ℤ) (c : Fin n → ℂ)
    (hx : ∀ i, ℓ (x i) = 1) (hA : ∀ j k, DegLE ℓ 1 (A j k))
    (hoff : ∀ i j, j ≠ σ₀ i → DegLE ℓ 0 (A j i))
    (htop : ∀ i, DegLE ℓ 0 (A (σ₀ i) i - AddMonoidAlgebra.single (x i) (c i))) :
    A.det.coeff (∑ i, x i) = ((Equiv.Perm.sign σ₀ : ℤ) : ℂ) * ∏ i, c i := by
  classical
  have hX : ℓ (∑ i, x i) = n := by
    rw [map_sum, Finset.sum_congr rfl (fun i _ => hx i)]
    simp
  rw [Matrix.det_apply, AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
    Finset.sum_eq_single σ₀]
  · obtain ⟨h, hh, hprod⟩ := prod_eq_single_add Finset.univ (fun i => A (σ₀ i) i) x c
      (fun i _ => hx i) (fun i _ => htop i)
    rw [Units.smul_def, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hprod,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same, hh.coeff_eq_zero (by simp [hX]), add_zero, zsmul_eq_mul]
  · intro σ _ hσ
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ σ₀ i := by
      by_contra h
      push Not at h
      exact hσ (Equiv.ext h)
    have hP : DegLE ℓ ((n : ℤ) - 1) (∏ j, A (σ j) j) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have h1 := hoff i (σ i) hi
      have h2 := degLE_prod (Finset.univ.erase i) (r := fun _ => (1 : ℤ))
        (fun j _ => hA (σ j) j)
      refine (h1.mul h2).mono ?_
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, zero_add]
      have hn : 1 ≤ n := Fin.pos i
      push_cast [hn]
      rfl
    rw [Units.smul_def, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      hP.coeff_eq_zero (by simp [hX]), smul_zero]
  · intro h
    exact absurd (Finset.mem_univ σ₀) h

/-! ## Roots of unity -/

/-- `rootPow p q n = exp(2π i p n / q)`. -/
noncomputable def rootPow (p q n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * I * ((p : ℂ) * n / q))

theorem rootPow_add (p q m n : ℕ) : rootPow p q (m + n) = rootPow p q m * rootPow p q n := by
  rw [rootPow, rootPow, rootPow, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem rootPow_mul_q (p q t : ℕ) (hq : q ≠ 0) : rootPow p q (q * t) = 1 := by
  rw [rootPow, Complex.exp_eq_one_iff]
  refine ⟨(p * t : ℕ), ?_⟩
  have : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  push_cast
  field_simp

theorem rootPow_mod (p q n : ℕ) (hq : q ≠ 0) : rootPow p q (n % q) = rootPow p q n := by
  conv_rhs => rw [← Nat.div_add_mod n q, rootPow_add, rootPow_mul_q p q _ hq, one_mul]

theorem rootPow_ne_zero (p q n : ℕ) : rootPow p q n ≠ 0 := Complex.exp_ne_zero _

theorem rootPow_fin_add_one {q : ℕ} [NeZero q] (p : ℕ) (j : Fin q) :
    rootPow p q (j + 1 : Fin q) = rootPow p q j * rootPow p q 1 := by
  have hq : q ≠ 0 := NeZero.ne q
  rw [Fin.val_add, rootPow_mod p q _ hq, rootPow_add, Fin.val_one', rootPow_mod p q _ hq]

/-! ## The Floquet matrix -/

variable (q p : ℕ) [NeZero q]

/-- **Floquet matrix of the periodic almost Mathieu operator.** For `α = p/q`, coupling `λ`,
phase `θ` and quasi-momentum `κ`, the `q × q` matrix with diagonal `2λ cos(2π(θ + jp/q))`,
`e^{2πiκ}` at `(j, j+1)` and `e^{-2πiκ}` at `(j, j-1)` (indices mod `q`). It is the Bloch
reduction of the almost Mathieu operator to `u(n+q) = e^{2πiqκ} u(n)`, written in the
gauge `u(n) = e^{2πinκ} φ(n)` in which every bond carries the same phase. -/
noncomputable def floquetMatrix (coupling θ κ : ℝ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun j k =>
    (if j = k then
        ((2 * coupling * Real.cos (2 * Real.pi * (θ + ((j : ℕ) : ℝ) * p / q)) : ℝ) : ℂ)
      else 0) +
      (if k = j + 1 then Complex.exp (2 * Real.pi * I * κ) else 0) +
      (if k = j - 1 then Complex.exp (-(2 * Real.pi * I * κ)) else 0)

/-- The Floquet matrix with `z = e^{2πiθ}` and `w = e^{2πiκ}` kept as Laurent variables. -/
noncomputable def floquetSym (coupling : ℝ) : Matrix (Fin q) (Fin q) Laurent2 :=
  Matrix.of fun j k =>
    (if j = k then
        AddMonoidAlgebra.single (1, 0) ((coupling : ℂ) * rootPow p q j) +
          AddMonoidAlgebra.single (-1, 0) ((coupling : ℂ) * (rootPow p q j)⁻¹)
      else 0) +
      (if k = j + 1 then AddMonoidAlgebra.single (0, 1) 1 else 0) +
      (if k = j - 1 then AddMonoidAlgebra.single (0, -1) 1 else 0)

/-- The symbolic characteristic matrix `E - M(z, w)`. -/
noncomputable def charSym (coupling : ℝ) (E : ℂ) : Matrix (Fin q) (Fin q) Laurent2 :=
  Matrix.diagonal (fun _ => AddMonoidAlgebra.single 0 E) - floquetSym q p coupling

theorem evalAt_floquetSym_apply (coupling θ κ : ℝ) (j k : Fin q) :
    evalAt θ κ (floquetSym q p coupling j k) = floquetMatrix q p coupling θ κ j k := by
  simp only [floquetSym, floquetMatrix, Matrix.of_apply, map_add, apply_ite (evalAt θ κ),
    map_zero, evalAt_single, expChar_apply]
  congr 2
  · congr 1
    set φ : ℝ := 2 * Real.pi * (θ + ((j : ℕ) : ℝ) * p / q)
    have h1 : rootPow p q j * Complex.exp (2 * Real.pi * I * (((1 : ℤ) : ℂ) * θ +
        ((0 : ℤ) : ℂ) * κ)) = Complex.exp ((φ : ℂ) * I) := by
      rw [rootPow, ← Complex.exp_add]
      congr 1
      simp only [φ]
      push_cast
      ring
    have h2 : (rootPow p q j)⁻¹ * Complex.exp (2 * Real.pi * I * (((-1 : ℤ) : ℂ) * θ +
        ((0 : ℤ) : ℂ) * κ)) = Complex.exp (-(φ : ℂ) * I) := by
      rw [rootPow, ← Complex.exp_neg, ← Complex.exp_add]
      congr 1
      simp only [φ]
      push_cast
      ring
    rw [mul_assoc (coupling : ℂ) (rootPow p q j), h1,
      mul_assoc (coupling : ℂ) (rootPow p q j)⁻¹, h2, ← mul_add, ← Complex.two_cos]
    push_cast
    ring
  · simp
  · push_cast
    ring_nf

/-- Evaluating the symbolic characteristic matrix gives `E - M(θ, κ)`. -/
theorem mapMatrix_evalAt_charSym (coupling θ κ : ℝ) (E : ℂ) :
    (evalAt θ κ).mapMatrix (charSym q p coupling E) =
      E • (1 : Matrix (Fin q) (Fin q) ℂ) - floquetMatrix q p coupling θ κ := by
  ext j k
  simp only [charSym, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, map_sub,
    evalAt_floquetSym_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
    apply_ite (evalAt θ κ), map_zero, evalAt_single]
  split_ifs <;> simp

theorem det_floquet_eq_evalAt (coupling θ κ : ℝ) (E : ℂ) :
    (E • (1 : Matrix (Fin q) (Fin q) ℂ) - floquetMatrix q p coupling θ κ).det =
      evalAt θ κ (charSym q p coupling E).det := by
  rw [← mapMatrix_evalAt_charSym, AlgHom.map_det]

/-! ## The two symmetries -/

/-- The character shifting `z` by `e^{2πip/q}`. -/
noncomputable def zChar : Multiplicative (ℤ × ℤ) →* ℂ := expChar ((p : ℂ) / q) 0

omit [NeZero q] in
theorem zChar_values :
    zChar q p (Multiplicative.ofAdd 0) = 1 ∧
      zChar q p (Multiplicative.ofAdd (1, 0)) = rootPow p q 1 ∧
      zChar q p (Multiplicative.ofAdd (-1, 0)) = (rootPow p q 1)⁻¹ ∧
      zChar q p (Multiplicative.ofAdd (0, 1)) = 1 ∧
      zChar q p (Multiplicative.ofAdd (0, -1)) = 1 := by
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · rw [zChar, expChar_apply, rootPow]
    congr 1
    push_cast
    ring
  · rw [zChar, expChar_apply, rootPow, ← Complex.exp_neg]
    congr 1
    push_cast
    ring
  · rw [zChar, expChar_apply]
    simp
  · rw [zChar, expChar_apply]
    simp

private theorem cond_sub_iff (j k : Fin q) : (k + 1 = j + 1 - 1) ↔ (k = j - 1) := by
  rw [add_sub_cancel_right, eq_sub_iff_add_eq]

theorem twist_zChar_charSym (coupling : ℝ) (E : ℂ) :
    (twist (zChar q p)).mapMatrix (charSym q p coupling E) =
      (charSym q p coupling E).submatrix (Equiv.addRight 1) (Equiv.addRight 1) := by
  obtain ⟨e0, e1, em1, ew1, ewm1⟩ := zChar_values q p
  refine Matrix.ext fun j k => ?_
  simp only [charSym, floquetSym, Matrix.submatrix_apply, Equiv.coe_addRight,
    AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.of_apply,
    Matrix.diagonal_apply, map_sub, map_add, apply_ite (twist _), map_zero, twist_single,
    add_left_inj, rootPow_fin_add_one, cond_sub_iff, e0, e1, em1, ew1, ewm1, one_mul, mul_inv]
  rw [mul_comm (rootPow p q 1), mul_comm ((rootPow p q 1)⁻¹), mul_assoc, mul_assoc]

theorem twist_zChar_det (coupling : ℝ) (E : ℂ) :
    twist (zChar q p) (charSym q p coupling E).det = (charSym q p coupling E).det := by
  rw [AlgHom.map_det, twist_zChar_charSym, Matrix.det_submatrix_equiv_self]

theorem single_zero_mul (r : ℂ) (f : Laurent2) : AddMonoidAlgebra.single 0 r * f = r • f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [mul_add, hf, hg, smul_add]
  | single x c => rw [AddMonoidAlgebra.single_mul_single, zero_add, AddMonoidAlgebra.smul_single']

/-- The character shifting `w` by `e^{-2πi/q}`. -/
noncomputable def wChar : Multiplicative (ℤ × ℤ) →* ℂ := expChar 0 (-1 / (q : ℂ))

omit [NeZero q] in
theorem wChar_values :
    wChar q (Multiplicative.ofAdd 0) = 1 ∧
      wChar q (Multiplicative.ofAdd (1, 0)) = 1 ∧
      wChar q (Multiplicative.ofAdd (-1, 0)) = 1 ∧
      wChar q (Multiplicative.ofAdd (0, 1)) = (rootPow 1 q 1)⁻¹ ∧
      wChar q (Multiplicative.ofAdd (0, -1)) = rootPow 1 q 1 := by
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · rw [wChar, expChar_apply]
    simp
  · rw [wChar, expChar_apply]
    simp
  · rw [wChar, expChar_apply, rootPow, ← Complex.exp_neg]
    congr 1
    push_cast
    ring
  · rw [wChar, expChar_apply, rootPow]
    congr 1
    push_cast
    ring

private theorem gauge_up {j k : Fin q} (h : k = j + 1) :
    rootPow 1 q j * (rootPow 1 q k)⁻¹ = (rootPow 1 q 1)⁻¹ := by
  subst h
  rw [rootPow_fin_add_one, mul_inv, ← mul_assoc, mul_inv_cancel₀ (rootPow_ne_zero _ _ _),
    one_mul]

private theorem gauge_down {j k : Fin q} (h : k = j - 1) :
    rootPow 1 q j * (rootPow 1 q k)⁻¹ = rootPow 1 q 1 := by
  rw [eq_sub_iff_add_eq] at h
  subst h
  rw [rootPow_fin_add_one, mul_comm (rootPow 1 q k), mul_assoc,
    mul_inv_cancel₀ (rootPow_ne_zero _ _ _), mul_one]

theorem twist_wChar_charSym_apply (coupling : ℝ) (E : ℂ) (j k : Fin q) :
    (twist (wChar q)) (charSym q p coupling E j k) =
      (rootPow 1 q j * (rootPow 1 q k)⁻¹) • charSym q p coupling E j k := by
  obtain ⟨e0, e1, em1, ew1, ewm1⟩ := wChar_values q
  simp only [charSym, floquetSym, Matrix.sub_apply, Matrix.of_apply, Matrix.diagonal_apply,
    map_sub, map_add, smul_sub, smul_add]
  congr 1
  · split_ifs with h
    · subst h
      simp [twist_single, mul_inv_cancel₀ (rootPow_ne_zero _ _ _)]
    · simp
  · congr 1
    · congr 1
      · split_ifs with h
        · subst h
          simp [twist_single, e1, em1, mul_inv_cancel₀ (rootPow_ne_zero _ _ _)]
        · simp
      · split_ifs with h
        · rw [twist_single, ew1, gauge_up q h, AddMonoidAlgebra.smul_single']
        · simp
    · split_ifs with h
      · rw [twist_single, ewm1, gauge_down q h, AddMonoidAlgebra.smul_single']
      · simp

theorem twist_wChar_det (coupling : ℝ) (E : ℂ) :
    twist (wChar q) (charSym q p coupling E).det = (charSym q p coupling E).det := by
  set d : Fin q → Laurent2 := fun j => AddMonoidAlgebra.single 0 (rootPow 1 q j)
  set d' : Fin q → Laurent2 := fun j => AddMonoidAlgebra.single 0 (rootPow 1 q j)⁻¹
  have hM : (twist (wChar q)).mapMatrix (charSym q p coupling E) =
      Matrix.diagonal d * charSym q p coupling E * Matrix.diagonal d' := by
    refine Matrix.ext fun j k => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, AlgHom.mapMatrix_apply, Matrix.map_apply,
      twist_wChar_charSym_apply, mul_comm _ (d' k), single_zero_mul, single_zero_mul, smul_smul,
      mul_comm]
  have hdd : (∏ j, d j) * ∏ j, d' j = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ => ?_
    simp only [d, d', AddMonoidAlgebra.single_mul_single, add_zero,
      mul_inv_cancel₀ (rootPow_ne_zero _ _ _)]
    rfl
  rw [AlgHom.map_det, hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_diagonal, mul_comm (∏ j, d j), mul_assoc, hdd, mul_one]

/-! ## Which monomials survive -/

theorem dvd_of_coeff_det_ne_zero (hpq : p.Coprime q) (coupling : ℝ) (E : ℂ) {a b : ℤ}
    (hx : (charSym q p coupling E).det.coeff (a, b) ≠ 0) : (q : ℤ) ∣ a ∧ (q : ℤ) ∣ b := by
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have h2πI : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  constructor
  · have h := congrArg (fun f : Laurent2 => f.coeff (a, b)) (twist_zChar_det q p coupling E)
    simp only [coeff_twist] at h
    have h1 : zChar q p (Multiplicative.ofAdd (a, b)) = 1 :=
      mul_right_cancel₀ hx (h.trans (one_mul _).symm)
    rw [zChar, expChar_apply, Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    rw [mul_zero, add_zero, mul_comm (n : ℂ)] at hn
    have h4 := mul_left_cancel₀ h2πI hn
    field_simp at h4
    have h5 : a * (p : ℤ) = q * n := by exact_mod_cast h4
    exact (Nat.isCoprime_iff_coprime.2 hpq.symm).dvd_of_dvd_mul_right ⟨n, h5⟩
  · have h := congrArg (fun f : Laurent2 => f.coeff (a, b)) (twist_wChar_det q p coupling E)
    simp only [coeff_twist] at h
    have h1 : wChar q (Multiplicative.ofAdd (a, b)) = 1 :=
      mul_right_cancel₀ hx (h.trans (one_mul _).symm)
    rw [wChar, expChar_apply, Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    rw [mul_zero, zero_add, mul_comm (n : ℂ)] at hn
    have h4 := mul_left_cancel₀ h2πI hn
    field_simp at h4
    have h5 : -b = (q : ℤ) * n := by exact_mod_cast h4
    exact ⟨-n, by linarith⟩

/-- Entries of the symbolic characteristic matrix have `ℓ`-degree `≤ r` as soon as each of the
monomials that can occur in that entry does. -/
theorem degLE_charSym_apply {ℓ : ℤ × ℤ →+ ℤ} {r : ℤ} (coupling : ℝ) (E : ℂ) (j k : Fin q)
    (hdiag : j = k → ℓ 0 ≤ r ∧ ℓ (1, 0) ≤ r ∧ ℓ (-1, 0) ≤ r)
    (hup : k = j + 1 → ℓ (0, 1) ≤ r) (hdown : k = j - 1 → ℓ (0, -1) ≤ r) :
    DegLE ℓ r (charSym q p coupling E j k) := by
  simp only [charSym, floquetSym, Matrix.sub_apply, Matrix.of_apply, Matrix.diagonal_apply]
  refine DegLE.sub ?_ (DegLE.add (DegLE.add ?_ ?_) ?_)
  · split_ifs with h
    · exact degLE_single _ (hdiag h).1
    · exact degLE_zero _ _
  · split_ifs with h
    · exact (degLE_single _ (hdiag h).2.1).add (degLE_single _ (hdiag h).2.2)
    · exact degLE_zero _ _
  · split_ifs with h
    · exact degLE_single _ (hup h)
    · exact degLE_zero _ _
  · split_ifs with h
    · exact degLE_single _ (hdown h)
    · exact degLE_zero _ _

/-- The linear form `(a, b) ↦ s a + t b`. -/
def linForm (s t : ℤ) : ℤ × ℤ →+ ℤ :=
  s • AddMonoidHom.fst ℤ ℤ + t • AddMonoidHom.snd ℤ ℤ

@[simp]
theorem linForm_apply (s t : ℤ) (x : ℤ × ℤ) : linForm s t x = s * x.1 + t * x.2 := by
  simp [linForm]

theorem degLE_det_linForm (coupling : ℝ) (E : ℂ) {s t : ℤ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    DegLE (linForm s t) q (charSym q p coupling E).det := by
  have h := degLE_det (ℓ := linForm s t) (r := 1) (charSym q p coupling E) fun j k =>
    degLE_charSym_apply q p coupling E j k
      (fun _ => ⟨by simp,
        by simp only [linForm_apply, mul_one, mul_zero, add_zero]; exact (le_abs_self s).trans hs,
        by simp only [linForm_apply, mul_neg, mul_one, mul_zero, add_zero]
           exact (neg_le_abs s).trans hs⟩)
      (fun _ => by
        simp only [linForm_apply, mul_zero, mul_one, zero_add]; exact (le_abs_self t).trans ht)
      (fun _ => by
        simp only [linForm_apply, mul_zero, mul_neg, mul_one, zero_add]
        exact (neg_le_abs t).trans ht)
  simpa using h

/-- **Only five monomials survive.** Every monomial of `det(E - M(z, w))` is one of
`1, z^{±q}, w^{±q}`. -/
theorem coeff_det_eq_zero_of_notMem (hpq : p.Coprime q) (coupling : ℝ) (E : ℂ) (x : ℤ × ℤ)
    (hx : x ∉ ({(0, 0), ((q : ℤ), 0), (-(q : ℤ), 0), (0, (q : ℤ)), (0, -(q : ℤ))} :
      Finset (ℤ × ℤ))) :
    (charSym q p coupling E).det.coeff x = 0 := by
  obtain ⟨a, b⟩ := x
  by_contra hne
  obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := dvd_of_coeff_det_ne_zero q p hpq coupling E hne
  have hmem : ((q : ℤ) * a', (q : ℤ) * b') ∈ (charSym q p coupling E).det.coeff.support :=
    Finsupp.mem_support_iff.2 hne
  have h1 := degLE_det_linForm q p coupling E (s := 1) (t := 1) (by simp) (by simp) _ hmem
  have h2 := degLE_det_linForm q p coupling E (s := 1) (t := -1) (by simp) (by simp) _ hmem
  have h3 := degLE_det_linForm q p coupling E (s := -1) (t := 1) (by simp) (by simp) _ hmem
  have h4 := degLE_det_linForm q p coupling E (s := -1) (t := -1) (by simp) (by simp) _ hmem
  simp only [linForm_apply] at h1 h2 h3 h4
  have hq : (0 : ℤ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hab : |a'| + |b'| ≤ 1 := by
    rcases abs_cases a' with ⟨ha, -⟩ | ⟨ha, -⟩ <;> rcases abs_cases b' with ⟨hb, -⟩ | ⟨hb, -⟩ <;>
      rw [ha, hb] <;> nlinarith
  have hcases : (a' = 0 ∧ b' = 0) ∨ (a' = 1 ∧ b' = 0) ∨ (a' = -1 ∧ b' = 0) ∨
      (a' = 0 ∧ b' = 1) ∨ (a' = 0 ∧ b' = -1) := by
    clear h1 h2 h3 h4
    rcases abs_cases a' with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
      rcases abs_cases b' with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;> omega
  apply hx
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-! ## The four extreme coefficients -/

theorem prod_rootPow : ∏ i : Fin q, rootPow p q i = (-1) ^ (p * (q - 1)) := by
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hsum : ∑ i : Fin q, ((i : ℕ) : ℂ) = (q : ℂ) * ((q - 1 : ℕ) : ℂ) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℂ)) q]
    have h := Finset.sum_range_id_mul_two q
    have h' : ((∑ i ∈ Finset.range q, i : ℕ) : ℂ) * 2 = (q : ℂ) * ((q - 1 : ℕ) : ℂ) := by
      exact_mod_cast h
    push_cast at h' ⊢
    linear_combination h' / 2
  simp only [rootPow]
  rw [← Complex.exp_sum, ← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul]
  congr 1
  have : ∑ i : Fin q, 2 * (Real.pi : ℂ) * I * ((p : ℂ) * ((i : ℕ) : ℂ) / q) =
      2 * Real.pi * I * p / q * ∑ i : Fin q, ((i : ℕ) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [this, hsum]
  push_cast
  field_simp

theorem odd_q_add (hpq : p.Coprime q) : Odd (q + p * (q - 1)) := by
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  rcases Nat.even_or_odd q with hq | hq
  · have hp : Odd p := by
      rcases Nat.even_or_odd p with hp | hp
      · have h2 := Nat.dvd_gcd (even_iff_two_dvd.1 hp) (even_iff_two_dvd.1 hq)
        rw [Nat.Coprime.gcd_eq_one hpq] at h2
        omega
      · exact hp
    have hq' : Odd (q - 1) := by
      obtain ⟨m, hm⟩ := hq
      exact ⟨m - 1, by omega⟩
    exact hq.add_odd (hp.mul hq')
  · have hq' : Even (q - 1) := by
      obtain ⟨m, hm⟩ := hq
      exact ⟨m, by omega⟩
    exact hq.add_even (hq'.mul_left p)

theorem coeff_det_z_top (hpq : p.Coprime q) (coupling : ℝ) (E : ℂ) :
    (charSym q p coupling E).det.coeff ((q : ℤ), 0) = -(coupling : ℂ) ^ q := by
  have h := coeff_det_eq (ℓ := linForm 1 0) (charSym q p coupling E) 1 (fun _ => (1, 0))
    (fun i => -((coupling : ℂ) * rootPow p q i)) (fun _ => by simp)
    (fun j k => degLE_charSym_apply q p coupling E j k (fun _ => by simp) (fun _ => by simp)
      (fun _ => by simp))
    (fun i j hj => degLE_charSym_apply q p coupling E j i (fun h => absurd h hj)
      (fun _ => by simp) (fun _ => by simp))
    (fun i => by
      have he : charSym q p coupling E ((1 : Equiv.Perm (Fin q)) i) i -
          AddMonoidAlgebra.single (1, 0) (-((coupling : ℂ) * rootPow p q i)) =
          AddMonoidAlgebra.single 0 E -
            (AddMonoidAlgebra.single (-1, 0) ((coupling : ℂ) * (rootPow p q i)⁻¹) +
              (if i = i + 1 then AddMonoidAlgebra.single (0, 1) 1 else 0) +
              (if i = i - 1 then AddMonoidAlgebra.single (0, -1) 1 else 0)) := by
        simp only [charSym, floquetSym, Equiv.Perm.coe_one, id, Matrix.sub_apply,
          Matrix.of_apply, Matrix.diagonal_apply, ite_true, AddMonoidAlgebra.single_neg]
        abel
      rw [he]
      refine (degLE_single _ (by simp)).sub ((((degLE_single _ (by simp))).add ?_).add ?_)
      · split_ifs
        · exact degLE_single _ (by simp)
        · exact degLE_zero _ _
      · split_ifs
        · exact degLE_single _ (by simp)
        · exact degLE_zero _ _)
  have hsum : ∑ _i : Fin q, ((1 : ℤ), (0 : ℤ)) = ((q : ℤ), 0) := by
    simp [Finset.sum_const, Finset.card_univ]
  rw [hsum] at h
  rw [h, Equiv.Perm.sign_one, Finset.prod_neg, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, prod_rootPow]
  push_cast
  rw [mul_comm ((-1 : ℂ) ^ q), mul_assoc, ← pow_add, add_comm,
    (odd_q_add q p hpq).neg_one_pow]
  ring

theorem degLE_ite {ℓ : ℤ × ℤ →+ ℤ} {r : ℤ} (c : Prop) [Decidable c] {f : Laurent2}
    (hf : DegLE ℓ r f) : DegLE ℓ r (if c then f else 0) := by
  split_ifs
  · exact hf
  · exact degLE_zero _ _

theorem coeff_det_z_bot (hpq : p.Coprime q) (coupling : ℝ) (E : ℂ) :
    (charSym q p coupling E).det.coeff (-(q : ℤ), 0) = -(coupling : ℂ) ^ q := by
  have h := coeff_det_eq (ℓ := linForm (-1) 0) (charSym q p coupling E) 1 (fun _ => (-1, 0))
    (fun i => -((coupling : ℂ) * (rootPow p q i)⁻¹)) (fun _ => by simp)
    (fun j k => degLE_charSym_apply q p coupling E j k (fun _ => by simp) (fun _ => by simp)
      (fun _ => by simp))
    (fun i j hj => degLE_charSym_apply q p coupling E j i (fun h => absurd h hj)
      (fun _ => by simp) (fun _ => by simp))
    (fun i => by
      have he : charSym q p coupling E ((1 : Equiv.Perm (Fin q)) i) i -
          AddMonoidAlgebra.single (-1, 0) (-((coupling : ℂ) * (rootPow p q i)⁻¹)) =
          AddMonoidAlgebra.single 0 E -
            (AddMonoidAlgebra.single (1, 0) ((coupling : ℂ) * rootPow p q i) +
              (if i = i + 1 then AddMonoidAlgebra.single (0, 1) 1 else 0) +
              (if i = i - 1 then AddMonoidAlgebra.single (0, -1) 1 else 0)) := by
        simp only [charSym, floquetSym, Equiv.Perm.coe_one, id, Matrix.sub_apply,
          Matrix.of_apply, Matrix.diagonal_apply, ite_true, AddMonoidAlgebra.single_neg]
        abel
      rw [he]
      exact (degLE_single _ (by simp)).sub (((degLE_single _ (by simp)).add
        (degLE_ite _ (degLE_single _ (by simp)))).add (degLE_ite _ (degLE_single _ (by simp)))))
  have hsum : ∑ _i : Fin q, ((-1 : ℤ), (0 : ℤ)) = (-(q : ℤ), 0) := by
    simp [Finset.sum_const, Finset.card_univ]
  rw [hsum] at h
  rw [h, Equiv.Perm.sign_one, Finset.prod_neg, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.prod_inv_distrib, prod_rootPow, ← inv_pow,
    inv_neg_one]
  push_cast
  rw [mul_comm ((-1 : ℂ) ^ q), mul_assoc, ← pow_add, add_comm,
    (odd_q_add q p hpq).neg_one_pow]
  ring

theorem subRight_one_eq_finRotate_symm :
    Equiv.subRight (1 : Fin q) = (finRotate q).symm := by
  refine Equiv.ext fun i => ?_
  rw [Equiv.subRight_apply, eq_comm, Equiv.symm_apply_eq, finRotate_apply, sub_add_cancel]

theorem addRight_one_eq_finRotate : Equiv.addRight (1 : Fin q) = finRotate q := by
  ext i
  rw [Equiv.coe_addRight, finRotate_apply]

theorem neg_one_pow_pred_add : ((-1 : ℂ)) ^ (q - 1) * (-1) ^ q = -1 := by
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  rw [← pow_add]
  exact Odd.neg_one_pow ⟨q - 1, by omega⟩

theorem coeff_det_w_top (coupling : ℝ) (E : ℂ) :
    (charSym q p coupling E).det.coeff (0, (q : ℤ)) = -1 := by
  have h := coeff_det_eq (ℓ := linForm 0 1) (charSym q p coupling E) (Equiv.subRight 1)
    (fun _ => (0, 1)) (fun _ => -1) (fun _ => by simp)
    (fun j k => degLE_charSym_apply q p coupling E j k (fun _ => by simp) (fun _ => by simp)
      (fun _ => by simp))
    (fun i j hj => degLE_charSym_apply q p coupling E j i (fun _ => by simp)
      (fun h => absurd (eq_sub_of_add_eq h.symm) hj) (fun _ => by simp))
    (fun i => by
      have he : charSym q p coupling E (Equiv.subRight 1 i) i -
          AddMonoidAlgebra.single (0, 1) (-1) =
          (if i - 1 = i then AddMonoidAlgebra.single 0 E else 0) -
            ((if i - 1 = i then
                AddMonoidAlgebra.single (1, 0) ((coupling : ℂ) * rootPow p q (i - 1 : Fin q)) +
                  AddMonoidAlgebra.single (-1, 0) ((coupling : ℂ) * (rootPow p q (i - 1 : Fin q))⁻¹)
              else 0) +
              (if i = i - 1 - 1 then AddMonoidAlgebra.single (0, -1) 1 else 0)) := by
        simp only [charSym, floquetSym, Equiv.subRight_apply, Matrix.sub_apply,
          Matrix.of_apply, Matrix.diagonal_apply, sub_add_cancel, ite_true,
          AddMonoidAlgebra.single_neg]
        abel
      rw [he]
      exact (degLE_ite _ (degLE_single _ (by simp))).sub ((degLE_ite _
        ((degLE_single _ (by simp)).add (degLE_single _ (by simp)))).add
          (degLE_ite _ (degLE_single _ (by simp)))))
  have hsum : ∑ _i : Fin q, ((0 : ℤ), (1 : ℤ)) = (0, (q : ℤ)) := by
    simp [Finset.sum_const, Finset.card_univ]
  rw [hsum] at h
  rw [h, subRight_one_eq_finRotate_symm, Equiv.Perm.sign_symm, sign_finRotate,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  exact neg_one_pow_pred_add q

theorem coeff_det_w_bot (coupling : ℝ) (E : ℂ) :
    (charSym q p coupling E).det.coeff (0, -(q : ℤ)) = -1 := by
  have h := coeff_det_eq (ℓ := linForm 0 (-1)) (charSym q p coupling E) (Equiv.addRight 1)
    (fun _ => (0, -1)) (fun _ => -1) (fun _ => by simp)
    (fun j k => degLE_charSym_apply q p coupling E j k (fun _ => by simp) (fun _ => by simp)
      (fun _ => by simp))
    (fun i j hj => degLE_charSym_apply q p coupling E j i (fun _ => by simp) (fun _ => by simp)
      (fun h => absurd (by rw [h]; exact (sub_add_cancel j 1).symm) hj))
    (fun i => by
      have he : charSym q p coupling E (Equiv.addRight 1 i) i -
          AddMonoidAlgebra.single (0, -1) (-1) =
          (if i + 1 = i then AddMonoidAlgebra.single 0 E else 0) -
            ((if i + 1 = i then
                AddMonoidAlgebra.single (1, 0) ((coupling : ℂ) * rootPow p q (i + 1 : Fin q)) +
                  AddMonoidAlgebra.single (-1, 0) ((coupling : ℂ) * (rootPow p q (i + 1 : Fin q))⁻¹)
              else 0) +
              (if i = i + 1 + 1 then AddMonoidAlgebra.single (0, 1) 1 else 0)) := by
        simp only [charSym, floquetSym, Equiv.coe_addRight, Matrix.sub_apply,
          Matrix.of_apply, Matrix.diagonal_apply, add_sub_cancel_right, ite_true,
          AddMonoidAlgebra.single_neg]
        abel
      rw [he]
      exact (degLE_ite _ (degLE_single _ (by simp))).sub ((degLE_ite _
        ((degLE_single _ (by simp)).add (degLE_single _ (by simp)))).add
          (degLE_ite _ (degLE_single _ (by simp)))))
  have hsum : ∑ _i : Fin q, ((0 : ℤ), (-1 : ℤ)) = (0, -(q : ℤ)) := by
    simp [Finset.sum_const, Finset.card_univ]
  rw [hsum] at h
  rw [h, addRight_one_eq_finRotate, sign_finRotate, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  push_cast
  exact neg_one_pow_pred_add q

/-! ## Chambers' formula -/

theorem eq_sum_single_of_coeff_eq_zero (f : Laurent2) (s : Finset (ℤ × ℤ))
    (hf : ∀ x ∉ s, f.coeff x = 0) :
    f = ∑ x ∈ s, AddMonoidAlgebra.single x (f.coeff x) := by
  classical
  apply AddMonoidAlgebra.coeff_injective
  ext y
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq']
  by_cases hy : y ∈ s
  · simp [hy]
  · simp [hy, hf y hy]

/-- **Chambers' energy function.** The `θ`- and `κ`-independent part of
`det(E - M(θ, κ))`: the constant coefficient of the symbolic determinant. -/
noncomputable def chambersQ (coupling : ℝ) (E : ℂ) : ℂ :=
  (charSym q p coupling E).det.coeff 0

/-- **Chambers' formula.** Let `α = p/q` with `p` and `q ≥ 1` coprime. For every coupling `λ`,
phase `θ`, quasi-momentum `κ` and energy `E`,
`det(E - M(θ, κ)) = Q(E) - 2λ^q cos(2πqθ) - 2 cos(2πqκ)`,
where `Q(E) = chambersQ q p λ E` does not depend on `θ` or `κ`. -/
theorem chambers_formula (hpq : p.Coprime q) (coupling θ κ : ℝ) (E : ℂ) :
    (E • (1 : Matrix (Fin q) (Fin q) ℂ) - floquetMatrix q p coupling θ κ).det =
      chambersQ q p coupling E -
        2 * (coupling : ℂ) ^ q * (Real.cos (2 * Real.pi * q * θ) : ℂ) -
        2 * (Real.cos (2 * Real.pi * q * κ) : ℂ) := by
  have hq : (0 : ℤ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [det_floquet_eq_evalAt, eq_sum_single_of_coeff_eq_zero _ _
    (coeff_det_eq_zero_of_notMem q p hpq coupling E)]
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_singleton]
  simp only [map_add, evalAt_single, expChar_apply, coeff_det_z_top q p hpq,
    coeff_det_z_bot q p hpq, coeff_det_w_top, coeff_det_w_bot, chambersQ]
  have hcos : ∀ x : ℝ, ((Real.cos x : ℝ) : ℂ) * 2 =
      Complex.exp ((x : ℂ) * I) + Complex.exp (-(x : ℂ) * I) := fun x => by
    rw [Complex.ofReal_cos, mul_comm, Complex.two_cos]
  have h1 := hcos (2 * Real.pi * q * θ)
  have h2 := hcos (2 * Real.pi * q * κ)
  push_cast at h1 h2 ⊢
  rw [show (0 : ℤ × ℤ) = (0, 0) from rfl]
  simp only [zero_mul, add_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [show 2 * (Real.pi : ℂ) * I * (q * θ) = 2 * Real.pi * q * θ * I by ring,
    show 2 * (Real.pi : ℂ) * I * (-q * θ) = -(2 * Real.pi * q * θ) * I by ring,
    show 2 * (Real.pi : ℂ) * I * (0 + q * κ) = 2 * Real.pi * q * κ * I by ring,
    show 2 * (Real.pi : ℂ) * I * (0 + -q * κ) = -(2 * Real.pi * q * κ) * I by ring]
  linear_combination (coupling : ℂ) ^ q * h1 + h2

/-! ## Periodic Aubry duality -/

omit [NeZero q] in
theorem rootPow_congr {m n : ℕ} (hq : q ≠ 0) (h : m % q = n % q) :
    rootPow p q m = rootPow p q n := by
  rw [← rootPow_mod p q m hq, h, rootPow_mod p q n hq]

theorem rootPow_succ_mul (j l : Fin q) :
    rootPow p q ((j + 1 : Fin q).val * l.val) =
      rootPow p q (j.val * l.val) * rootPow p q l.val := by
  have hq : q ≠ 0 := NeZero.ne q
  rw [← rootPow_add]
  refine rootPow_congr q p hq ?_
  rw [Fin.val_add, Fin.val_one', Nat.mod_mul_mod, Nat.add_mul]
  rcases Nat.lt_or_ge 1 q with h | h
  · rw [Nat.mod_eq_of_lt h, one_mul]
  · have : q = 1 := by omega
    subst this
    simp

theorem rootPow_pred_mul (j l : Fin q) :
    rootPow p q ((j - 1 : Fin q).val * l.val) * rootPow p q l.val =
      rootPow p q (j.val * l.val) := by
  rw [← rootPow_succ_mul, sub_add_cancel]

omit [NeZero q] in
/-- `2 cos(2π(x + n p / q)) = e^{2πix} ω_n + e^{-2πix} ω_n⁻¹`. -/
theorem two_cos_eq_rootPow (x : ℝ) (n : ℕ) :
    ((2 * Real.cos (2 * Real.pi * (x + (n : ℝ) * p / q)) : ℝ) : ℂ) =
      Complex.exp (2 * Real.pi * I * x) * rootPow p q n +
        Complex.exp (-(2 * Real.pi * I * x)) * (rootPow p q n)⁻¹ := by
  set φ : ℝ := 2 * Real.pi * (x + (n : ℝ) * p / q)
  have h1 : Complex.exp (2 * Real.pi * I * x) * rootPow p q n = Complex.exp ((φ : ℂ) * I) := by
    rw [rootPow, ← Complex.exp_add]
    congr 1
    simp only [φ]
    push_cast
    ring
  have h2 : Complex.exp (-(2 * Real.pi * I * x)) * (rootPow p q n)⁻¹ =
      Complex.exp (-(φ : ℂ) * I) := by
    rw [rootPow, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    simp only [φ]
    push_cast
    ring
  rw [h1, h2, ← Complex.two_cos]
  push_cast
  ring

omit [NeZero q] in
/-- The Fourier matrix `dftMatrix q p` has entries `ω_{jk} / √q`. -/
theorem dftMatrix_eq_rootPow (j k : Fin q) :
    Matrix.dftMatrix q p j k = rootPow p q (j.val * k.val) / (Real.sqrt q : ℂ) := by
  rw [Matrix.dftMatrix_apply, rootPow]
  congr 2
  push_cast
  ring

/-- The Floquet matrix with its diagonal written through `z = e^{2πiθ}` and `ω_j`. -/
theorem floquetMatrix_apply_exp (coupling θ κ : ℝ) (j k : Fin q) :
    floquetMatrix q p coupling θ κ j k =
      (if j = k then (coupling : ℂ) * (Complex.exp (2 * Real.pi * I * θ) * rootPow p q j +
          Complex.exp (-(2 * Real.pi * I * θ)) * (rootPow p q j)⁻¹) else 0) +
        (if k = j + 1 then Complex.exp (2 * Real.pi * I * κ) else 0) +
        (if k = j - 1 then Complex.exp (-(2 * Real.pi * I * κ)) else 0) := by
  rw [floquetMatrix, Matrix.of_apply, ← two_cos_eq_rootPow]
  push_cast
  ring_nf

/-- **Periodic Aubry duality.** For `λ ≠ 0` the Fourier matrix `F = dftMatrix q p`
intertwines the Floquet matrix at coupling `λ`, phase `θ` and quasi-momentum `κ` with `λ`
times the Floquet matrix at coupling `λ⁻¹`, phase `-κ` and quasi-momentum `θ`:
`F M_λ(θ, κ) = λ M_{λ⁻¹}(-κ, θ) F`. -/
theorem dftMatrix_mul_floquetMatrix {coupling : ℝ} (hc : coupling ≠ 0) (θ κ : ℝ) :
    Matrix.dftMatrix q p * floquetMatrix q p coupling θ κ =
      (coupling : ℂ) • (floquetMatrix q p coupling⁻¹ (-κ) θ * Matrix.dftMatrix q p) := by
  refine Matrix.ext fun j l => ?_
  have hsq : (Real.sqrt q : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt q := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q))
    exact_mod_cast this.ne'
  have hcC : (coupling : ℂ) ≠ 0 := by exact_mod_cast hc
  simp only [Matrix.mul_apply, Matrix.smul_apply, floquetMatrix_apply_exp, mul_add,
    add_mul, Finset.sum_add_distrib, mul_ite, ite_mul, mul_zero, zero_mul, smul_eq_mul]
  have e1 : ∀ k : Fin q, (l = k + 1) ↔ (k = l - 1) := fun k => by
    rw [eq_sub_iff_add_eq, eq_comm]
  have e2 : ∀ k : Fin q, (l = k - 1) ↔ (k = l + 1) := fun k => by
    rw [eq_sub_iff_add_eq, eq_comm]
  simp only [e1, e2, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [dftMatrix_eq_rootPow]
  have hA : rootPow p q (j.val * (l - 1 : Fin q).val) = rootPow p q (j.val * l.val) *
      (rootPow p q j.val)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (rootPow_ne_zero _ _ _), mul_comm j.val, mul_comm j.val,
      rootPow_pred_mul]
  have hB : rootPow p q (j.val * (l + 1 : Fin q).val) = rootPow p q (j.val * l.val) *
      rootPow p q j.val := by
    rw [mul_comm j.val, mul_comm j.val, rootPow_succ_mul]
  have hC : rootPow p q ((j + 1 : Fin q).val * l.val) = rootPow p q (j.val * l.val) *
      rootPow p q l.val := rootPow_succ_mul q p j l
  have hD : rootPow p q ((j - 1 : Fin q).val * l.val) = rootPow p q (j.val * l.val) *
      (rootPow p q l.val)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (rootPow_ne_zero _ _ _), rootPow_pred_mul]
  rw [hA, hB, hC, hD]
  have hr := rootPow_ne_zero p q j.val
  have hr' := rootPow_ne_zero p q l.val
  push_cast
  field_simp
  ring_nf

/-- For `p` coprime to `q`, `dftMatrix q p * dftMatrix q (-p) = 1`. -/
theorem dftMatrix_mul_dftMatrix_neg (hpq : p.Coprime q) :
    Matrix.dftMatrix q p * Matrix.dftMatrix q (-(p : ℤ)) = 1 := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0
  have h2πI : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hsqrt : (Real.sqrt q : ℂ) * (Real.sqrt q : ℂ) = q := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg q)]
    push_cast
    rfl
  refine Matrix.ext fun j l => ?_
  set x : ℂ := Complex.exp (2 * Real.pi * I * p * ((j.val : ℂ) - l.val) / q) with hxdef
  have hterm : ∀ k : Fin q, Matrix.dftMatrix q p j k * Matrix.dftMatrix q (-(p : ℤ)) k l =
      x ^ k.val / q := fun k => by
    rw [Matrix.dftMatrix_apply, Matrix.dftMatrix_apply, div_mul_div_comm, hsqrt,
      ← Complex.exp_add, hxdef, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  rw [Matrix.mul_apply, Finset.sum_congr rfl (fun k _ => hterm k), ← Finset.sum_div,
    Fin.sum_univ_eq_sum_range (fun k => x ^ k) q, Matrix.one_apply]
  by_cases hjl : j = l
  · subst hjl
    have hx : x = 1 := by rw [hxdef, sub_self, mul_zero, zero_div, Complex.exp_zero]
    simp [hx, hqC]
  · simp only [hjl, ↓reduceIte]
    have hx1 : x ≠ 1 := by
      intro hx
      rw [hxdef, Complex.exp_eq_one_iff] at hx
      obtain ⟨n, hn⟩ := hx
      have h1 : (p : ℂ) * ((j.val : ℂ) - l.val) = n * q := by
        have := hn
        field_simp at this
        linear_combination this
      have h2 : (p : ℤ) * ((j.val : ℤ) - l.val) = n * q := by exact_mod_cast h1
      have h3 : (q : ℤ) ∣ (j.val : ℤ) - l.val :=
        (Nat.isCoprime_iff_coprime.2 hpq.symm).dvd_of_dvd_mul_left ⟨n, by rw [h2, mul_comm]⟩
      have h4 : |(j.val : ℤ) - l.val| < q := by
        have := j.isLt
        have := l.isLt
        rw [abs_lt]
        constructor <;> omega
      have h5 := Int.eq_zero_of_abs_lt_dvd h3 h4
      exact hjl (Fin.ext (by omega))
    rw [geom_sum_eq hx1]
    have hxq : x ^ q = 1 := by
      rw [hxdef, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      refine ⟨(p : ℤ) * ((j.val : ℤ) - l.val), ?_⟩
      push_cast
      field_simp
    rw [hxq, sub_self, zero_div, zero_div]

theorem det_dftMatrix_ne_zero (hpq : p.Coprime q) : (Matrix.dftMatrix q p).det ≠ 0 := by
  intro h
  have := congrArg Matrix.det (dftMatrix_mul_dftMatrix_neg q p hpq)
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

/-- **Aubry duality for the Floquet determinant.** For `λ ≠ 0` and `p` coprime to `q`,
`det(E - M_λ(θ, κ)) = λ^q det(E/λ - M_{λ⁻¹}(-κ, θ))`. -/
theorem det_floquet_aubry (hpq : p.Coprime q) {coupling : ℝ} (hc : coupling ≠ 0)
    (θ κ : ℝ) (E : ℂ) :
    (E • (1 : Matrix (Fin q) (Fin q) ℂ) - floquetMatrix q p coupling θ κ).det =
      (coupling : ℂ) ^ q *
        ((E / coupling) • (1 : Matrix (Fin q) (Fin q) ℂ) -
          floquetMatrix q p coupling⁻¹ (-κ) θ).det := by
  have hcC : (coupling : ℂ) ≠ 0 := by exact_mod_cast hc
  set F := Matrix.dftMatrix q p
  have hF : F * (E • (1 : Matrix (Fin q) (Fin q) ℂ) - floquetMatrix q p coupling θ κ) =
      ((coupling : ℂ) • ((E / coupling) • (1 : Matrix (Fin q) (Fin q) ℂ) -
        floquetMatrix q p coupling⁻¹ (-κ) θ)) * F := by
    rw [Matrix.mul_sub, dftMatrix_mul_floquetMatrix q p hc, smul_sub, Matrix.sub_mul,
      smul_smul, mul_div_cancel₀ _ hcC, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_mul]
  have h := congrArg Matrix.det hF
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, mul_comm] at h
  exact mul_right_cancel₀ (det_dftMatrix_ne_zero q p hpq) (h.trans (by ring))

/-- **Aubry duality for Chambers' function.** `Q_λ(E) = λ^q Q_{λ⁻¹}(E/λ)`. -/
theorem chambersQ_aubry (hpq : p.Coprime q) {coupling : ℝ} (hc : coupling ≠ 0) (E : ℂ) :
    chambersQ q p coupling E = (coupling : ℂ) ^ q * chambersQ q p coupling⁻¹ (E / coupling) := by
  have h := det_floquet_aubry q p hpq hc 0 0 E
  rw [chambers_formula q p hpq, chambers_formula q p hpq] at h
  have hcC : (coupling : ℂ) ≠ 0 := by exact_mod_cast hc
  simp only [mul_zero, neg_zero, Real.cos_zero, Complex.ofReal_one, mul_one,
    Complex.ofReal_inv, inv_pow] at h
  have hq : (coupling : ℂ) ^ q ≠ 0 := pow_ne_zero _ hcC
  field_simp at h
  rw [one_div] at h
  linear_combination h

end MathlibExt.Analysis.AlmostMathieu
