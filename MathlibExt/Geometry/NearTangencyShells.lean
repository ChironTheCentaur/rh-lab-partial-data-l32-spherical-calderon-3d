/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.PeriodicPackingDensity

/-!
# Cohn–Elkies with near-tangency shells (de Laat–Oliveira–Vallentin, Theorem 1.4)

Source: D. de Laat, F. M. de Oliveira Filho and F. Vallentin, *Upper bounds for packings of
spheres of several radii*, Forum of Mathematics, Sigma 2 (2014), DOI 10.1017/fms.2014.24,
arXiv:1206.2608, Section 1.4, Theorem 1.4 and Section 6.

The Cohn–Elkies bound asks `Re f ≤ 0` at every distance that occurs between two centres. The
de Laat–Oliveira–Vallentin refinement lets `Re f` be positive on thin shells just outside the
minimal distance `r`, provided few neighbours can sit in those shells. With shell radii
`r(1 + ε_i)`, weights `y_i ≥ 0` and caps `U_i` (each centre has at most `U_i` other centres at
distance `< r(1 + ε_i)`), the bound becomes
`N · Re 𝓕 f(0) ≤ covol · (Re f(0) + ∑ᵢ yᵢ Uᵢ)`.

The shell condition on `f` is written in its dual (LP) form,
`Re f(z) ≤ ∑_{i : ‖z‖ < r(1+εᵢ)} yᵢ` for `‖z‖ ≥ r`. For increasing `ε` this is exactly the paper's
condition `Re f ≤ η_k` on the `k`-th shell `[r(1+ε_{k-1}), r(1+ε_k))` and `Re f ≤ 0` beyond the
last one, with `η_k = ∑_{j ≥ k} y_j` (`shellBound_of_eta`); and the paper's primal quantity
`max {∑ η_k A_k : A ≥ 0, A_1 + … + A_k ≤ U_k}` is at most `∑ y_j U_j` (`sum_eta_mul_le`, by Abel
summation `sum_eta_mul_eq`).

* `inner_le_of_mem_shell`: two neighbours of a centre at distance in `[r, r(1+ε)]`, themselves at
  distance `≥ r`, subtend an angle with `cos θ ≤ 1 − 1/(2(1+ε)²)` (dLOV Section 6), provided
  `(1+ε)² ≤ 2 + ε`, i.e. `1 + ε` is at most the golden ratio. Beyond that the bound is false.
* `dlov_periodic_upperBound`: the count form of Theorem 1.4 for a periodic configuration.
* `NearTangencyCap4 ε U`: every centre of every packing in `ℝ⁴` has at most `U` other centres at
  distance `< 2ρ(1+ε)`. A named statement, not proved here.
* `nearTangencyCap4_of_sphericalCode`: the cap follows from a spherical-code bound
  `SphericalCodeBound4 (1 − 1/(2(1+ε)²)) U` on `S³`.
* `upperDensity_le_of_dlov`: the density form for periodic packings in `ℝ⁴`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Real Complex Metric
open scoped FourierTransform InnerProductSpace ComplexConjugate SchwartzMap

noncomputable section

namespace MathlibExt.Geometry.NearTangencyShells

open MathlibExt.Analysis.Fourier.CohnElkiesLP

section SphericalCode

/-- **The shell inequality, in coordinates.** For `1 ≤ t` with `t² ≤ t + 1`, and
`a, b ∈ [r, rt]`, `t² (a² + b² − r²) ≤ (2t² − 1) a b`. The difference is concave in each of `a`
and `b`, and is nonnegative at the four corners of the box. -/
theorem shell_inequality {a b r t : ℝ} (hr : 0 < r) (ht : 1 ≤ t) (hφ : t ^ 2 ≤ t + 1)
    (ha1 : r ≤ a) (ha2 : a ≤ r * t) (hb1 : r ≤ b) (hb2 : b ≤ r * t) :
    t ^ 2 * (a ^ 2 + b ^ 2 - r ^ 2) ≤ (2 * t ^ 2 - 1) * (a * b) := by
  have hP : 0 ≤ 2 * t ^ 2 - 1 - t ^ 3 := by nlinarith
  set G : ℝ → ℝ → ℝ := fun a b => (2 * t ^ 2 - 1) * (a * b) - t ^ 2 * (a ^ 2 + b ^ 2 - r ^ 2)
    with hG
  suffices h : 0 ≤ G a b by simp only [hG] at h; linarith
  rcases ht.lt_or_eq with ht1 | ht1
  · have htr : 0 < (t - 1) * r := mul_pos (by linarith) hr
    have hG1 : 0 ≤ G r b := by
      have : G r b = b * ((2 * t ^ 2 - 1) * r - t ^ 2 * b) := by simp only [hG]; ring
      rw [this]
      refine mul_nonneg (by linarith) ?_
      have h1 := mul_le_mul_of_nonneg_left hb2 (by positivity : (0 : ℝ) ≤ t ^ 2)
      have h2 := mul_nonneg hr.le hP
      nlinarith
    have hGt : 0 ≤ G (r * t) b := by
      have hid : (t - 1) * r * G (r * t) b = (r * t - b) * (r ^ 2 * (t * (2 * t ^ 2 - 1 - t ^ 3)))
          + (t - 1) * r * t ^ 2 * ((b - r) * (r * t - b)) := by simp only [hG]; ring
      have h1 : 0 ≤ (t - 1) * r * G (r * t) b := by
        rw [hid]
        have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ b - r) (by linarith : (0 : ℝ) ≤ r * t - b)
        have h3 := mul_nonneg (mul_nonneg htr.le (by positivity : (0 : ℝ) ≤ t ^ 2)) h2
        have h4 := mul_nonneg (by linarith : (0 : ℝ) ≤ r * t - b)
          (mul_nonneg (by positivity : (0 : ℝ) ≤ r ^ 2) (mul_nonneg (by linarith : (0 : ℝ) ≤ t) hP))
        linarith
      exact (mul_nonneg_iff_of_pos_left htr).mp h1
    have hid : (t - 1) * r * G a b = (r * t - a) * G r b + (a - r) * G (r * t) b
        + (t - 1) * r * t ^ 2 * ((a - r) * (r * t - a)) := by simp only [hG]; ring
    have h1 : 0 ≤ (t - 1) * r * G a b := by
      rw [hid]
      have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ a - r) (by linarith : (0 : ℝ) ≤ r * t - a)
      have h3 := mul_nonneg (mul_nonneg htr.le (by positivity : (0 : ℝ) ≤ t ^ 2)) h2
      have h4 := mul_nonneg (by linarith : (0 : ℝ) ≤ r * t - a) hG1
      have h5 := mul_nonneg (by linarith : (0 : ℝ) ≤ a - r) hGt
      linarith
    exact (mul_nonneg_iff_of_pos_left htr).mp h1
  · subst ht1
    have ha : a = r := le_antisymm (by simpa using ha2) ha1
    have hb : b = r := le_antisymm (by simpa using hb2) hb1
    subst ha hb
    simp only [hG]
    ring_nf
    exact le_refl _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Near-tangent neighbours form a spherical code** (dLOV Section 6). If `u = p − c` and
`v = q − c` for two neighbours `p, q` of a centre `c` with `r ≤ ‖u‖, ‖v‖ ≤ r(1+ε)` and
`‖u − v‖ ≥ r`, then `⟪u, v⟫ ≤ (1 − 1/(2(1+ε)²)) ‖u‖ ‖v‖`. The hypothesis `(1+ε)² ≤ 2 + ε`
(`1 + ε` at most the golden ratio) is needed: for larger `ε` the corner `‖u‖ = r`,
`‖v‖ = r(1+ε)` violates the bound. -/
theorem inner_le_of_mem_shell {r ε : ℝ} (hr : 0 < r) (hε : 0 ≤ ε) (hφ : (1 + ε) ^ 2 ≤ 2 + ε)
    {u v : E} (hu1 : r ≤ ‖u‖) (hu2 : ‖u‖ ≤ r * (1 + ε)) (hv1 : r ≤ ‖v‖)
    (hv2 : ‖v‖ ≤ r * (1 + ε)) (huv : r ≤ ‖u - v‖) :
    ⟪u, v⟫_ℝ ≤ (1 - 1 / (2 * (1 + ε) ^ 2)) * (‖u‖ * ‖v‖) := by
  set t := 1 + ε with ht
  have ht1 : 1 ≤ t := by linarith
  have hsh := shell_inequality hr ht1 (by linarith) hu1 hu2 hv1 hv2
  have hsq : r ^ 2 ≤ ‖u - v‖ ^ 2 := pow_le_pow_left₀ hr.le huv 2
  rw [norm_sub_sq_real] at hsq
  have ht2 : 0 < 2 * t ^ 2 := by positivity
  have key : 2 * t ^ 2 * ⟪u, v⟫_ℝ ≤ (2 * t ^ 2 - 1) * (‖u‖ * ‖v‖) := by
    nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ t ^ 2)]
  have heq : (1 - 1 / (2 * t ^ 2)) * (‖u‖ * ‖v‖) =
      (2 * t ^ 2 - 1) * (‖u‖ * ‖v‖) / (2 * t ^ 2) := by
    field_simp
  rw [heq, le_div_iff₀ ht2]
  linarith

/-- The cosine bound `1 − 1/(2(1+ε)²)` is less than one. -/
theorem shellCos_lt_one (ε : ℝ) (hε : 0 ≤ ε) : 1 - 1 / (2 * (1 + ε) ^ 2) < 1 := by
  have : 0 < 1 / (2 * (1 + ε) ^ 2) := by positivity
  linarith

end SphericalCode

section AbelLP

open Finset

/-- **Abel summation for the shell weights.** With `η_k = ∑_{j ≥ k} y_j`,
`∑_k η_k A_k = ∑_j y_j (A_1 + ⋯ + A_j)`. -/
theorem sum_eta_mul_eq {m : ℕ} (y A : Fin m → ℝ) :
    ∑ k, (∑ j ∈ univ.filter (fun j => k ≤ j), y j) * A k =
      ∑ j, y j * ∑ k ∈ univ.filter (fun k => k ≤ j), A k := by
  simp_rw [Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

/-- **The LP step of Theorem 1.4.** If `y ≥ 0`, `η_k = ∑_{j ≥ k} y_j` and the shell counts
`A ≥ 0` satisfy the caps `A_1 + ⋯ + A_j ≤ U_j`, then `∑_k η_k A_k ≤ ∑_j y_j U_j`: the dual
solution `y` bounds the primal maximum of dLOV Theorem 1.4. -/
theorem sum_eta_mul_le {m : ℕ} (y A U : Fin m → ℝ) (hy : ∀ j, 0 ≤ y j)
    (hA : ∀ j, ∑ k ∈ univ.filter (fun k => k ≤ j), A k ≤ U j) :
    ∑ k, (∑ j ∈ univ.filter (fun j => k ≤ j), y j) * A k ≤ ∑ j, y j * U j := by
  rw [sum_eta_mul_eq]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hA j) (hy j)

/-- **From the paper's shell form to the dual form.** Let `ε` be monotone, `r > 0` and
`η_k = ∑_{j ≥ k} y_j`. If `Re f ≤ η_k` on the `k`-th shell (at least the radii `r(1+εᵢ)`,
`i < k`, and below `r(1+ε_k)`) and `Re f ≤ 0` beyond every shell, then
`Re f(z) ≤ ∑_{i : ‖z‖ < r(1+εᵢ)} yᵢ` for every `z`. -/
theorem shellBound_of_eta {m : ℕ} {r : ℝ} (hr : 0 < r) (ε y : Fin m → ℝ) (hε : Monotone ε)
    (g : ℝ → ℝ) (s : ℝ)
    (hshell : ∀ k, (∀ i < k, r * (1 + ε i) ≤ s) → s < r * (1 + ε k) →
      g s ≤ ∑ j ∈ univ.filter (fun j => k ≤ j), y j)
    (hout : (∀ i, r * (1 + ε i) ≤ s) → g s ≤ 0) :
    g s ≤ ∑ i ∈ univ.filter (fun i => s < r * (1 + ε i)), y i := by
  classical
  set S := univ.filter (fun i => s < r * (1 + ε i)) with hS
  rcases S.eq_empty_or_nonempty with h0 | hne
  · rw [h0, Finset.sum_empty]
    refine hout fun i => not_lt.mp fun hi => ?_
    have : i ∈ S := by simp [hS, hi]
    simp [h0] at this
  · set k := S.min' hne
    have hk : k ∈ S := S.min'_mem hne
    have hkS : s < r * (1 + ε k) := (Finset.mem_filter.mp hk).2
    have hbelow : ∀ i < k, r * (1 + ε i) ≤ s := fun i hi => not_lt.mp fun h =>
      (not_le.mpr hi) (S.min'_le i (by simp [hS, h]))
    have hSeq : S = univ.filter (fun j => k ≤ j) := by
      ext j
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h => S.min'_le j (by simp [hS, h]), fun h => ?_⟩
      have := hε h
      nlinarith
    rw [hSeq]
    exact hshell k hbelow hkS

end AbelLP

section Periodic

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem intPt_sub (a b : ι → ℤ) : intPt (a - b) = intPt a - intPt b := by
  ext i; simp [intPt]

omit [Fintype ι] in
theorem intPt_injective : Function.Injective (intPt : (ι → ℤ) → EuclideanSpace ℝ ι) := by
  intro a b h
  rw [← sub_eq_zero, ← intPt_eq_zero_iff, intPt_sub, h, sub_self]

/-- Over a finite set of pairs, summing the fibre indicator over the second coordinate counts the
pairs with first coordinate `k`. -/
theorem tsum_indicator_fiber {κ β : Type*} [DecidableEq κ] [DecidableEq β]
    (T : Finset (κ × β)) (k : κ) :
    ∑' n : β, (if (k, n) ∈ T then (1 : ℝ) else 0) = ∑ p ∈ T, if p.1 = k then (1 : ℝ) else 0 := by
  rw [tsum_eq_sum (s := T.image Prod.snd) (fun n hn => by
    simp only [ite_eq_right_iff, one_ne_zero, imp_false]
    exact fun hmem => hn (Finset.mem_image.mpr ⟨(k, n), hmem, rfl⟩))]
  rw [Finset.sum_boole, Finset.sum_boole]
  congr 1
  refine Finset.card_bij' (fun n _ => (k, n)) (fun p _ => p.2) ?_ ?_ ?_ ?_
  · intro n hn; simpa using (Finset.mem_filter.mp hn).2
  · intro p hp
    obtain ⟨hpT, hpk⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p, hpT, rfl⟩, ?_⟩
    rw [← hpk]; exact hpT
  · intro n _; rfl
  · intro p hp
    obtain ⟨-, hpk⟩ := Finset.mem_filter.mp hp
    ext <;> simp [hpk]

/-- **de Laat–Oliveira–Vallentin Theorem 1.4, count form, for periodic configurations.** Let
`A(ℤ^ι)` be a lattice and `x : κ → ℝ^ι` offsets, pairwise distinct modulo the lattice, such that
distinct points of `⋃ⱼ (xⱼ + A(ℤ^ι))` are at distance at least `r`. Suppose every point has at
most `Uᵢ` other points at distance `< r(1+εᵢ)`. If the Schwartz function `f` has
`Re f(z) ≤ ∑_{i : ‖z‖ < r(1+εᵢ)} yᵢ` for `‖z‖ ≥ r` with weights `yᵢ ≥ 0`, and `Re 𝓕 f ≥ 0`, then
`|κ| · Re 𝓕 f(0) ≤ |det A| · (Re f(0) + ∑ᵢ yᵢ Uᵢ)`. With no shells (`m = 0`) this is
Cohn–Elkies Theorem 3.1 (`cohnElkies_periodic_upperBound`). -/
theorem dlov_periodic_upperBound {κ : Type*} [Fintype κ] [Nonempty κ] {m : ℕ}
    (A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι) (x : κ → EuclideanSpace ℝ ι) {r : ℝ}
    (ε y : Fin m → ℝ) (U : Fin m → ℕ) (f : 𝓢(EuclideanSpace ℝ ι, ℂ))
    (hdist : ∀ j k (n : ι → ℤ), x j - x k + A (intPt n) = 0 → j = k)
    (hsep : ∀ j k (n : ι → ℤ), x j - x k + A (intPt n) ≠ 0 →
      r ≤ ‖x j - x k + A (intPt n)‖)
    (hcap : ∀ j i, {p : κ × (ι → ℤ) | x j - x p.1 + A (intPt p.2) ≠ 0 ∧
      ‖x j - x p.1 + A (intPt p.2)‖ < r * (1 + ε i)}.encard ≤ U i)
    (hy : ∀ i, 0 ≤ y i)
    (hf : ∀ z, r ≤ ‖z‖ →
      (f z).re ≤ ∑ i ∈ Finset.univ.filter (fun i => ‖z‖ < r * (1 + ε i)), y i)
    (hFf : ∀ ξ, 0 ≤ (𝓕 (⇑f) ξ).re) :
    (Fintype.card κ : ℝ) * (𝓕 (⇑f) 0).re ≤
      latticeDet A * ((f 0).re + ∑ i, y i * (U i : ℝ)) := by
  classical
  set M : ℝ := (f 0).re + ∑ i, y i * (U i : ℝ) with hM
  set c : ℝ := (latticeDet A)⁻¹ with hc
  have hdetpos := latticeDet_pos A
  have hcpos : 0 < c := inv_pos.mpr hdetpos
  set D : (ι → ℤ) → EuclideanSpace ℝ ι := fun m => dualMap A (intPt m) with hD
  set F : (ι → ℤ) → ℂ := fun m => 𝓕 (⇑f) (D m) with hF
  set e : (ι → ℤ) → κ → ℂ := fun m j => (𝐞 ⟪D m, x j⟫_ℝ : ℂ) with he_def
  set S : (ι → ℤ) → ℂ := fun m => ∑ j, e m j with hS
  have hFsum : Summable fun m => ‖F m‖ := summable_norm_fourier_dualLattice A f
  have he : ∀ m j k, (𝐞 ⟪D m, x j - x k⟫_ℝ : ℂ) = e m j * conj (e m k) := by
    intro m j k
    rw [inner_sub_right, AddChar.map_sub_eq_div, Circle.coe_div, div_eq_mul_inv,
      ← Circle.coe_inv, Circle.coe_inv_eq_conj]
  have hsumjk : ∀ j k, Summable fun m => F m * (𝐞 ⟪D m, x j - x k⟫_ℝ : ℂ) := by
    intro j k
    refine Summable.of_norm_bounded hFsum fun m => ?_
    rw [norm_mul, Circle.norm_coe, mul_one]
  have hpair : ∀ m, ∑ j, ∑ k, F m * (𝐞 ⟪D m, x j - x k⟫_ℝ : ℂ) =
      F m * ((Complex.normSq (S m) : ℝ) : ℂ) := by
    intro m
    simp_rw [he, ← Finset.mul_sum]
    congr 1
    rw [← Complex.mul_conj, hS, map_sum, Finset.sum_mul_sum]
    simp_rw [Finset.mul_sum]
  have hT : ∀ j k, ∑' n : ι → ℤ, f (x j - x k + A (intPt n)) =
      (c : ℂ) * ∑' m, F m * (𝐞 ⟪D m, x j - x k⟫_ℝ : ℂ) := fun j k => by
    rw [tsum_eq_tsum_fourier_lattice A f (x j - x k), hc, ofReal_inv]
  have htotal : ∑ j, ∑ k, ∑' n : ι → ℤ, f (x j - x k + A (intPt n)) =
      (c : ℂ) * ∑' m, F m * ((Complex.normSq (S m) : ℝ) : ℂ) := by
    simp_rw [hT, ← Finset.mul_sum]
    congr 1
    have hk : ∀ j, ∑ k, ∑' m, F m * (𝐞 ⟪D m, x j - x k⟫_ℝ : ℂ) =
        ∑' m, ∑ k, F m * (𝐞 ⟪D m, x j - x k⟫_ℝ : ℂ) := fun j =>
      (Summable.tsum_finsetSum fun k _ => hsumjk j k).symm
    simp_rw [hk]
    rw [← Summable.tsum_finsetSum fun j _ => summable_sum fun k _ => hsumjk j k]
    exact tsum_congr hpair
  -- Upper bound, one centre `j` at a time: the centre itself contributes `Re f(0)`, the
  -- neighbours in the shells contribute at most `∑ᵢ yᵢ Uᵢ`, the rest nothing.
  have hrow : ∀ j, (∑ k, ∑' n : ι → ℤ, f (x j - x k + A (intPt n))).re ≤ M := by
    intro j
    have hfin : ∀ i, {p : κ × (ι → ℤ) | x j - x p.1 + A (intPt p.2) ≠ 0 ∧
        ‖x j - x p.1 + A (intPt p.2)‖ < r * (1 + ε i)}.Finite := fun i =>
      Set.finite_of_encard_le_coe (hcap j i)
    set T : Fin m → Finset (κ × (ι → ℤ)) := fun i => (hfin i).toFinset with hTdef
    have hmemT : ∀ i k n, (k, n) ∈ T i ↔ x j - x k + A (intPt n) ≠ 0 ∧
        ‖x j - x k + A (intPt n)‖ < r * (1 + ε i) := fun i k n => by
      simp [hTdef]
    have hcardT : ∀ i, ((T i).card : ℝ) ≤ U i := fun i => by
      have h := hcap j i
      rw [(hfin i).encard_eq_coe_toFinset_card] at h
      exact_mod_cast h
    set ind : Fin m → κ → (ι → ℤ) → ℝ := fun i k n => if (k, n) ∈ T i then 1 else 0 with hind
    set d : κ → (ι → ℤ) → ℝ := fun k n => if n = 0 then (if k = j then (f 0).re else 0) else 0
      with hd
    set b : κ → (ι → ℤ) → ℝ := fun k n => d k n + ∑ i, y i * ind i k n with hb
    have hind_sum : ∀ i k, Summable (ind i k) := fun i k =>
      summable_of_ne_finset_zero (s := (T i).image Prod.snd) fun n hn => by
        simp only [hind]
        simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        exact fun hmem => hn (Finset.mem_image.mpr ⟨(k, n), hmem, rfl⟩)
    have hd_sum : ∀ k, Summable (d k) := fun k => (hasSum_ite_eq (0 : ι → ℤ) _).summable
    have hb_sum : ∀ k, Summable (b k) := fun k =>
      (hd_sum k).add (summable_sum fun i _ => (hind_sum i k).mul_left (y i))
    have hpt : ∀ k n, (f (x j - x k + A (intPt n))).re ≤ b k n := by
      intro k n
      by_cases hz : x j - x k + A (intPt n) = 0
      · have hjk := hdist j k n hz
        subst hjk
        have hn : n = 0 := by
          rw [sub_self, zero_add, map_eq_zero_iff A A.injective, intPt_eq_zero_iff] at hz
          exact hz
        subst hn
        have hind0 : ∀ i, ind i j 0 = 0 := fun i => by
          simp only [hind, ite_eq_right_iff, one_ne_zero, imp_false]
          exact fun hmem => ((hmemT i j 0).mp hmem).1 hz
        simp [hb, hd, hind0, intPt_zero]
      · have hd0 : d k n = 0 := by
          simp only [hd]
          split_ifs with hn hk
          · subst hn; subst hk
            exact absurd (by simp [intPt_zero]) hz
          · rfl
          · rfl
        have hle := hf _ (hsep j k n hz)
        have hsum : ∑ i ∈ Finset.univ.filter (fun i => ‖x j - x k + A (intPt n)‖ < r * (1 + ε i)),
            y i = ∑ i, y i * ind i k n := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [hind, hmemT, ne_eq, hz, not_false_eq_true, true_and]
          split_ifs <;> simp
        simp only [hb, hd0, zero_add]
        rw [← hsum]
        exact hle
    have hcol : ∀ k, (∑' n : ι → ℤ, f (x j - x k + A (intPt n))).re ≤ ∑' n, b k n := by
      intro k
      have hs := summable_schwartz_add_lattice A f (x j - x k)
      rw [Complex.re_tsum hs]
      exact Summable.tsum_le_tsum (f := fun n => (f (x j - x k + A (intPt n))).re)
        (fun n => hpt k n) (Complex.hasSum_re hs.hasSum).summable (hb_sum k)
    have hbk : ∀ k, ∑' n, b k n =
        (if k = j then (f 0).re else 0) + ∑ i, y i * ∑ p ∈ T i, if p.1 = k then (1 : ℝ) else 0 := by
      intro k
      rw [Summable.tsum_add (hd_sum k) (summable_sum fun i _ => (hind_sum i k).mul_left (y i)),
        Summable.tsum_finsetSum fun i _ => (hind_sum i k).mul_left (y i)]
      congr 1
      · exact tsum_ite_eq (0 : ι → ℤ) _
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [tsum_mul_left]
        congr 1
        exact tsum_indicator_fiber (T i) k
    calc (∑ k, ∑' n : ι → ℤ, f (x j - x k + A (intPt n))).re
        = ∑ k, (∑' n : ι → ℤ, f (x j - x k + A (intPt n))).re := Complex.re_sum _ _
      _ ≤ ∑ k, ∑' n, b k n := Finset.sum_le_sum fun k _ => hcol k
      _ = (f 0).re + ∑ i, y i * (T i).card := by
          simp_rw [hbk, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp [Finset.sum_ite_eq]
      _ ≤ M := by
          rw [hM]
          gcongr with i
          · exact hy i
          · exact_mod_cast hcardT i
  have hsumUpper : (∑ j, ∑ k, ∑' n : ι → ℤ, f (x j - x k + A (intPt n))).re ≤
      (Fintype.card κ : ℝ) * M := by
    rw [Complex.re_sum]
    calc ∑ j, (∑ k, ∑' n : ι → ℤ, f (x j - x k + A (intPt n))).re ≤ ∑ _j : κ, M :=
          Finset.sum_le_sum fun j _ => hrow j
      _ = (Fintype.card κ : ℝ) * M := by simp [Finset.card_univ]
  -- Lower bound: keep only the zero frequency.
  have hsumm2 : Summable fun m => F m * ((Complex.normSq (S m) : ℝ) : ℂ) := by
    have := summable_sum (s := (Finset.univ : Finset κ)) fun j _ =>
      summable_sum (s := (Finset.univ : Finset κ)) fun k _ => hsumjk j k
    exact this.congr hpair
  have hre : ∀ m, (F m * ((Complex.normSq (S m) : ℝ) : ℂ)).re = (F m).re * Complex.normSq (S m) :=
    fun m => Complex.re_mul_ofReal _ _
  have hS0 : S 0 = (Fintype.card κ : ℂ) := by
    simp [hS, he_def, hD, intPt_zero, Finset.card_univ]
  have hlower : c * ((F 0).re * (Fintype.card κ : ℝ) ^ 2) ≤
      (∑ j, ∑ k, ∑' n : ι → ℤ, f (x j - x k + A (intPt n))).re := by
    rw [htotal, Complex.re_ofReal_mul, Complex.re_tsum hsumm2]
    refine mul_le_mul_of_nonneg_left ?_ hcpos.le
    simp_rw [hre]
    have hnn : ∀ m, 0 ≤ (F m).re * Complex.normSq (S m) := fun m =>
      mul_nonneg (hFf _) (Complex.normSq_nonneg _)
    have := Summable.le_tsum ((Complex.hasSum_re hsumm2.hasSum).summable.congr hre) 0
      (fun m _ => hnn m)
    rw [hS0, Complex.normSq_natCast] at this
    simpa [sq] using this
  have hF0 : F 0 = 𝓕 (⇑f) 0 := by simp [hF, hD, intPt_zero]
  have hcard : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have key := hlower.trans hsumUpper
  rw [hF0] at key
  have h2 : c * ((Fintype.card κ : ℝ) * (𝓕 (⇑f) 0).re) ≤ M := by
    have : c * ((𝓕 (⇑f) 0).re * (Fintype.card κ : ℝ) ^ 2) =
        (Fintype.card κ : ℝ) * (c * ((Fintype.card κ : ℝ) * (𝓕 (⇑f) 0).re)) := by ring
    rw [this] at key
    exact le_of_mul_le_mul_left key hcard
  have h3 := mul_le_mul_of_nonneg_left h2 hdetpos.le
  rwa [hc, ← mul_assoc, mul_inv_cancel₀ hdetpos.ne', one_mul] at h3

end Periodic

section Packing4

open MathlibExt.Geometry.SpherePackingDensityFourWanted
open MathlibExt.Geometry.PeriodicPackingDensity

/-- **Named statement: near-tangency cap in `ℝ⁴`.** In every packing of congruent balls of radius
`ρ` in `ℝ⁴`, every centre has at most `U` other centres at distance `< 2ρ(1+ε)`. For small `ε`
this is a spherical-code bound on `S³` (`nearTangencyCap4_of_sphericalCode`); dLOV Table 1 uses
`U = 24, 25, 26, 27` at `ε = 0.008097, 0.017446, 0.025978, 0.036951`, from the three-point
semidefinite bound of Bachoc and Vallentin. Not proved here. -/
def NearTangencyCap4 (ε : ℝ) (U : ℕ) : Prop :=
  ∀ P : Packing, ∀ c ∈ P.centers,
    {p ∈ P.centers | p ≠ c ∧ dist p c < 2 * P.radius * (1 + ε)}.encard ≤ U

/-- **Named statement: spherical-code bound on `S³`.** Every set of unit vectors in `ℝ⁴` whose
pairwise inner products are at most `s` has at most `U` elements. -/
def SphericalCodeBound4 (s : ℝ) (U : ℕ) : Prop :=
  ∀ S : Set Space, (∀ u ∈ S, ‖u‖ = 1) → S.Pairwise (fun u v => ⟪u, v⟫_ℝ ≤ s) → S.encard ≤ U

/-- Two distinct centres of a packing are at distance at least `2ρ`. -/
theorem two_radius_le_dist (P : Packing) {p q : Space} (hp : p ∈ P.centers) (hq : q ∈ P.centers)
    (hpq : p ≠ q) : 2 * P.radius ≤ dist p q := by
  have := (disjoint_ball_ball_iff P.radius_pos P.radius_pos).mp (P.interior_disjoint hp hq hpq)
  linarith

/-- **The near-tangency cap from a spherical code.** If `0 ≤ ε`, `(1+ε)² ≤ 2 + ε`, and every
spherical code on `S³` with cosines at most `1 − 1/(2(1+ε)²)` has at most `U` points, then every
centre of every packing in `ℝ⁴` has at most `U` other centres at distance `< 2ρ(1+ε)`: their
directions form such a code (`inner_le_of_mem_shell`). -/
theorem nearTangencyCap4_of_sphericalCode {ε : ℝ} {U : ℕ} (hε : 0 ≤ ε)
    (hφ : (1 + ε) ^ 2 ≤ 2 + ε) (h : SphericalCodeBound4 (1 - 1 / (2 * (1 + ε) ^ 2)) U) :
    NearTangencyCap4 ε U := by
  intro P c hc
  set N := {p ∈ P.centers | p ≠ c ∧ dist p c < 2 * P.radius * (1 + ε)} with hN
  set r := 2 * P.radius
  have hr : 0 < r := by have := P.radius_pos; positivity
  set dir : Space → Space := fun p => ‖p - c‖⁻¹ • (p - c) with hdir
  have hmem : ∀ p ∈ N, r ≤ ‖p - c‖ ∧ ‖p - c‖ ≤ r * (1 + ε) := by
    intro p hp
    obtain ⟨hpc, hne, hlt⟩ := hp
    rw [← dist_eq_norm]
    exact ⟨two_radius_le_dist P hpc hc hne, hlt.le⟩
  have hnorm : ∀ p ∈ N, ‖dir p‖ = 1 := by
    intro p hp
    have h0 : ‖p - c‖ ≠ 0 := (hr.trans_le (hmem p hp).1).ne'
    rw [hdir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  have hinner : ∀ p ∈ N, ∀ q ∈ N, p ≠ q → ⟪dir p, dir q⟫_ℝ ≤ 1 - 1 / (2 * (1 + ε) ^ 2) := by
    intro p hp q hq hpq
    obtain ⟨hp1, hp2⟩ := hmem p hp
    obtain ⟨hq1, hq2⟩ := hmem q hq
    have hpq' : r ≤ ‖(p - c) - (q - c)‖ := by
      rw [sub_sub_sub_cancel_right, ← dist_eq_norm]
      exact two_radius_le_dist P hp.1 hq.1 hpq
    have hb := inner_le_of_mem_shell hr hε hφ hp1 hp2 hq1 hq2 hpq'
    have ha : 0 < ‖p - c‖ := hr.trans_le hp1
    have hb' : 0 < ‖q - c‖ := hr.trans_le hq1
    rw [hdir, real_inner_smul_left, real_inner_smul_right]
    calc ‖p - c‖⁻¹ * (‖q - c‖⁻¹ * ⟪p - c, q - c⟫_ℝ)
        = ⟪p - c, q - c⟫_ℝ / (‖p - c‖ * ‖q - c‖) := by field_simp
      _ ≤ 1 - 1 / (2 * (1 + ε) ^ 2) := by rw [div_le_iff₀ (mul_pos ha hb')]; exact hb
  have hinj : Set.InjOn dir N := by
    intro p hp q hq hpq
    by_contra hne
    have h1 := hinner p hp q hq hne
    rw [hpq, real_inner_self_eq_norm_sq, hnorm q hq] at h1
    have := shellCos_lt_one ε hε
    linarith
  rw [← hinj.encard_image]
  refine h _ ?_ ?_
  · rintro u ⟨p, hp, rfl⟩; exact hnorm p hp
  · rintro u ⟨p, hp, rfl⟩ v ⟨q, hq, rfl⟩ huv
    exact hinner p hp q hq fun h => huv (h ▸ rfl)

open scoped Classical in
/-- **dLOV Theorem 1.4 for a periodic packing in `ℝ⁴`, coset-count form.** Let the packing `P`
of radius `ρ` have centres `⋃_{c ∈ F} (c + Λ)` with `Λ = span ℤ {bᵢ}`, `N` the number of cosets of
`Λ` met by `F`. Under the caps `NearTangencyCap4 εᵢ Uᵢ`, every Schwartz `f` with
`Re f(z) ≤ ∑_{i : ‖z‖ < 2ρ(1+εᵢ)} yᵢ` for `‖z‖ ≥ 2ρ` (weights `yᵢ ≥ 0`) and `Re 𝓕 f ≥ 0`
satisfies `N · Re 𝓕 f(0) ≤ covol(Λ) · (Re f(0) + ∑ᵢ yᵢ Uᵢ)`. -/
theorem dlov_periodicPacking_bound {m : ℕ} (P : Packing) (b : Module.Basis (Fin 4) ℝ Space)
    (offsets : Finset Space)
    (hP : P.centers = ⋃ c ∈ offsets,
      (fun w : Space => c + w) '' (Submodule.span ℤ (Set.range b) : Set Space))
    (hne : offsets.Nonempty) (ε y : Fin m → ℝ) (U : Fin m → ℕ)
    (hcap : ∀ i, NearTangencyCap4 (ε i) (U i)) (hy : ∀ i, 0 ≤ y i) (f : 𝓢(Space, ℂ))
    (hf : ∀ z, 2 * P.radius ≤ ‖z‖ →
      (f z).re ≤ ∑ i ∈ Finset.univ.filter (fun i => ‖z‖ < 2 * P.radius * (1 + ε i)), y i)
    (hFf : ∀ ξ, 0 ≤ (𝓕 (⇑f) ξ).re) :
    ((offsets.image
        (QuotientAddGroup.mk (s := (Submodule.span ℤ (Set.range b)).toAddSubgroup))).card : ℝ) *
      (𝓕 (⇑f) 0).re ≤ latticeDet (basisEquiv b) * ((f 0).re + ∑ i, y i * (U i : ℝ)) := by
  classical
  set L := Submodule.span ℤ (Set.range b) with hL
  set Q := offsets.image (QuotientAddGroup.mk (s := L.toAddSubgroup)) with hQ
  set A := basisEquiv b
  have : Nonempty Q := ⟨⟨_, Finset.mem_image_of_mem _ hne.choose_spec⟩⟩
  let x : Q → Space := fun q => Quotient.out (q.1 : Space ⧸ L.toAddSubgroup)
  have hmk : ∀ q : Q, (QuotientAddGroup.mk (x q) : Space ⧸ L.toAddSubgroup) = q.1 :=
    fun q => Quotient.out_eq' _
  have hAL : ∀ n : Fin 4 → ℤ, A (intPt n) ∈ L := fun n =>
    (mem_span_iff_basisEquiv b _).mpr ⟨n, rfl⟩
  have hcenter : ∀ (q : Q) (v : Space), v ∈ L → x q + v ∈ P.centers := by
    intro q v hv
    obtain ⟨c, hc, hcq⟩ := Finset.mem_image.mp q.2
    have h1 : (QuotientAddGroup.mk c : Space ⧸ L.toAddSubgroup) = QuotientAddGroup.mk (x q) := by
      rw [hmk, hcq]
    have hl : -c + x q ∈ L := QuotientAddGroup.eq.mp h1
    rw [hP]
    refine Set.mem_biUnion hc ⟨-c + x q + v, L.add_mem hl hv, ?_⟩
    simp only
    abel
  have hdist : ∀ j k (n : Fin 4 → ℤ), x j - x k + A (intPt n) = 0 → j = k := by
    intro j k n h
    have hk : x k = x j + A (intPt n) :=
      (eq_of_sub_eq_zero (by rw [← h]; abel)).symm
    have : (QuotientAddGroup.mk (x j) : Space ⧸ L.toAddSubgroup) = QuotientAddGroup.mk (x k) := by
      refine QuotientAddGroup.eq.mpr ?_
      rw [hk, neg_add_cancel_left]
      exact hAL n
    rw [hmk, hmk] at this
    exact Subtype.ext this
  have hsep : ∀ j k (n : Fin 4 → ℤ), x j - x k + A (intPt n) ≠ 0 →
      2 * P.radius ≤ ‖x j - x k + A (intPt n)‖ := by
    intro j k n hz
    have h1 := hcenter j (A (intPt n)) (hAL n)
    have h2 : x k ∈ P.centers := by simpa using hcenter k 0 L.zero_mem
    have hne' : x j + A (intPt n) ≠ x k := by
      intro h; apply hz; rw [← h]; abel
    have := two_radius_le_dist P h1 h2 hne'
    rw [dist_eq_norm] at this
    have heq : x j + A (intPt n) - x k = x j - x k + A (intPt n) := by abel
    rwa [heq] at this
  -- the cap, transported from the centres to the index pairs `(k, n)`
  have hcap' : ∀ j i, {p : Q × (Fin 4 → ℤ) | x j - x p.1 + A (intPt p.2) ≠ 0 ∧
      ‖x j - x p.1 + A (intPt p.2)‖ < 2 * P.radius * (1 + ε i)}.encard ≤ U i := by
    intro j i
    have hxj : x j ∈ P.centers := by simpa using hcenter j 0 L.zero_mem
    refine le_trans (Set.encard_le_encard_of_injOn (f := fun p => x p.1 - A (intPt p.2))
      ?_ ?_) (hcap i P (x j) hxj)
    · rintro ⟨k, n⟩ ⟨hz, hlt⟩
      refine ⟨?_, ?_, ?_⟩
      · have := hcenter k (-A (intPt n)) (L.neg_mem (hAL n))
        simpa [sub_eq_add_neg] using this
      · intro h; apply hz; simp only at h; rw [← h]; abel
      · rw [dist_eq_norm, norm_sub_rev]
        have heq : x j - (x k - A (intPt n)) = x j - x k + A (intPt n) := by abel
        simpa [heq] using hlt
    · rintro ⟨k, n⟩ - ⟨k', n'⟩ - h
      simp only at h
      have h0 : x k - x k' + A (intPt (n' - n)) = 0 := by
        rw [intPt_sub, map_sub]
        rw [← sub_eq_zero] at h
        rw [← h]; abel
      have hkk := hdist k k' (n' - n) h0
      subst hkk
      have : A (intPt n) = A (intPt n') := by
        have := sub_eq_zero.mpr h
        rw [show x k - A (intPt n) - (x k - A (intPt n')) = A (intPt n') - A (intPt n) by abel]
          at this
        exact (sub_eq_zero.mp this).symm
      have hn := intPt_injective (A.injective this)
      rw [hn]
  have := dlov_periodic_upperBound A x ε y U f hdist hsep hcap' hy hf hFf
  simpa [Fintype.card_coe] using this

/-- **dLOV Theorem 1.4, density form, for periodic packings in `ℝ⁴`.** Under the caps
`NearTangencyCap4 εᵢ Uᵢ`, every nonempty periodic packing `P` of radius `ρ` and every Schwartz `f`
with `Re f(z) ≤ ∑_{i : ‖z‖ < 2ρ(1+εᵢ)} yᵢ` for `‖z‖ ≥ 2ρ` (weights `yᵢ ≥ 0`), `Re 𝓕 f ≥ 0` and
`Re 𝓕 f(0) > 0` satisfy
`upperDensity P ≤ vol(B_ρ) · (Re f(0) + ∑ᵢ yᵢ Uᵢ) / Re 𝓕 f(0)`. -/
theorem upperDensity_le_of_dlov {m : ℕ} {P : Packing} (hP : P.IsPeriodic)
    (hne : P.centers.Nonempty) (ε y : Fin m → ℝ) (U : Fin m → ℕ)
    (hcap : ∀ i, NearTangencyCap4 (ε i) (U i)) (hy : ∀ i, 0 ≤ y i) (f : 𝓢(Space, ℂ))
    (hf : ∀ z, 2 * P.radius ≤ ‖z‖ →
      (f z).re ≤ ∑ i ∈ Finset.univ.filter (fun i => ‖z‖ < 2 * P.radius * (1 + ε i)), y i)
    (hFf : ∀ ξ, 0 ≤ (𝓕 (⇑f) ξ).re) (hF0 : 0 < (𝓕 (⇑f) 0).re) :
    upperDensity P ≤ ENNReal.ofReal
      ((volume (ball (0 : Space) P.radius)).toReal * ((f 0).re + ∑ i, y i * (U i : ℝ)) /
        (𝓕 (⇑f) 0).re) := by
  classical
  obtain ⟨b, offsets, hcent⟩ := hP
  have hoff : offsets.Nonempty := by
    obtain ⟨p, hp⟩ := hne
    rw [hcent] at hp
    obtain ⟨c, hc, -⟩ := Set.mem_iUnion₂.mp hp
    exact ⟨c, hc⟩
  have hbound := dlov_periodicPacking_bound P b offsets hcent hoff ε y U hcap hy f hf hFf
  refine (periodicUpperDensityLe P b offsets hcent).trans (ENNReal.ofReal_le_ofReal ?_)
  set N : ℝ := ((offsets.image
    (QuotientAddGroup.mk (s := (Submodule.span ℤ (Set.range b)).toAddSubgroup))).card : ℝ)
  set V := (volume (ball (0 : Space) P.radius)).toReal
  set M := (f 0).re + ∑ i, y i * (U i : ℝ)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hdet := latticeDet_pos (basisEquiv b)
  rw [div_le_div_iff₀ hdet hF0]
  calc N * V * (𝓕 (⇑f) 0).re = V * (N * (𝓕 (⇑f) 0).re) := by ring
    _ ≤ V * (latticeDet (basisEquiv b) * M) := mul_le_mul_of_nonneg_left hbound hV
    _ = V * M * latticeDet (basisEquiv b) := by ring

end Packing4

end MathlibExt.Geometry.NearTangencyShells
