/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.AlmostMathieu.GaussPolyCEY
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuChambersBridge
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuCriticalTenMartini
public import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuHolder

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full Exponential-Liouville Ten Martini Theorem (Non-Critical and Critical Couplings)

Combining the Choi–Elliott–Yui (1990) rational gap lower bound (`GaussPolyCEY`), Chambers' formula
(`ChambersAubry`), discrete Bloch–Floquet spectral characterization, compact-support eigenvector
folding, Avron–van Mouche–Simon `1/2`-Hölder spectral continuity (`AlmostMathieuHolder`), and
Aubry duality (`AlmostMathieuAubry`), this module proves the Ten Martini theorem (Cantor spectrum:
nonempty, compact, perfect, and totally disconnected) for **all** nonzero couplings `coupling ≠ 0`,
**all** phases `θ : ℝ`, and every irrational frequency `α` admitting sufficiently strong
exponential rational approximations:

1. **Bloch–Floquet spectral converse (`abs_chambersQReal_le_of_mem_spectrum`):** for every `q ≥ 2`,
   `p.Coprime q`, `coupling > 0`, `θ : ℝ`, and `E ∈ σ(H_{p/q, coupling, θ})`,
   `|chambersQReal q p coupling E| ≤ 2 * coupling ^ q + 2`.
2. **Sharp CEY Cantor spectrum (`isTotallyDisconnected_spectrum_of_cey_approx`):** setting
   `μ = min |coupling| |coupling|⁻¹ ∈ (0, 1]`, whenever `α` is irrational and admits arbitrarily
   large coprime rational approximations `p / q` with
   `(10 + 8 * π * μ) * √|α - p / q| < μ ^ ((q - 1) / 2) / (4 + 4 * μ) ^ (q - 2)`,
   the spectrum of `almostMathieuCLM α coupling θ` is totally disconnected.
3. **Exponential-Liouville Ten Martini (`liouville_ten_martini_of_exp_approx`):** if `α` is
   irrational and admits arbitrarily large coprime approximations with `|α - p/q| ≤ exp(-c * q)`
   for some `c > 2 * log (4 + 4 * μ) + log (μ⁻¹)`, then `H_{α, coupling, θ}` has Cantor spectrum
   (all five clauses of the Ten Martini problem).
4. **Super-Liouville (`β(α) = ∞`) Ten Martini (`super_liouville_ten_martini`):** for every
   irrational `α` with `β(α) = ∞`, every `coupling ≠ 0`, and every `θ : ℝ`, `H_{α, coupling, θ}`
   has Cantor spectrum.
-/

set_option autoImplicit false

@[expose] public section

open Complex Matrix Filter Topology
open scoped ENNReal Pointwise

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

open MathlibExt.Analysis.AlmostMathieu

/-! ## Section 1: Finite-dimensional Hermitian spectral helpers and real Chambers polynomial -/

private theorem det_sub_eq_prod_eigenvalues₀ {q : ℕ} {A : Matrix (Fin q) (Fin q) ℂ}
    (hA : A.IsHermitian) (E : ℝ) :
    ((E : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - A).det =
      ∏ j : Fin (Fintype.card (Fin q)), ((E : ℂ) - (hA.eigenvalues₀ j : ℂ)) := by
  set U : Matrix (Fin q) (Fin q) ℂ := (hA.eigenvectorUnitary : Matrix (Fin q) (Fin q) ℂ)
  set D : Matrix (Fin q) (Fin q) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  have hU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.prop
  have hspec : A = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hsub : (E : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - A =
      U * ((E : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - D) * star U := by
    rw [mul_sub, sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU, hspec]
  rw [hsub, Matrix.det_mul, Matrix.det_mul, mul_comm U.det, mul_assoc, ← Matrix.det_mul, hU,
    Matrix.det_one, mul_one]
  have hdiag : (E : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - D =
      Matrix.diagonal (fun k : Fin q => (E : ℂ) - (hA.eigenvalues k : ℂ)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      smul_eq_mul, D, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    split_ifs <;> simp
  rw [hdiag, Matrix.det_diagonal]
  let e : Fin (Fintype.card (Fin q)) ≃ Fin q :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin q)))
  rw [← e.prod_comp]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Matrix.IsHermitian.eigenvalues, e]

private theorem exists_eigenvalues₀_dist_le_of_approx_eigen {q : ℕ} {A : Matrix (Fin q) (Fin q) ℂ}
    (hA : A.IsHermitian) (v : Fin q → ℂ) (hv : 0 < ∑ i : Fin q, ‖v i‖ ^ 2) (E : ℝ)
    {r : ℝ} (hr : 0 ≤ r)
    (happ : ∑ i : Fin q, ‖(A *ᵥ v) i - (E : ℂ) * v i‖ ^ 2 ≤ r ^ 2 * ∑ i : Fin q, ‖v i‖ ^ 2) :
    ∃ j : Fin (Fintype.card (Fin q)), |hA.eigenvalues₀ j - E| ≤ r := by
  set x : EuclideanSpace ℂ (Fin q) := WithLp.toLp 2 v
  set y : EuclideanSpace ℂ (Fin q) := WithLp.toLp 2 (fun i => (A *ᵥ v) i - (E : ℂ) * v i)
  set b := hA.eigenvectorBasis
  have hx_norm : ‖x‖ ^ 2 = ∑ i : Fin q, ‖v i‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
  have hy_norm : ‖y‖ ^ 2 = ∑ i : Fin q, ‖(A *ᵥ v) i - (E : ℂ) * v i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  have hinner : ∀ k : Fin q,
      inner ℂ (b k) y = ((hA.eigenvalues k - E : ℝ) : ℂ) * inner ℂ (b k) x := by
    intro k
    have heig : A *ᵥ (b k : Fin q → ℂ) = (hA.eigenvalues k : ℂ) • (b k : Fin q → ℂ) := by
      simpa [Complex.real_smul] using hA.mulVec_eigenvectorBasis k
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, x, y, Pi.star_apply]
    have hsum1 : ∑ i : Fin q, ((A *ᵥ v) i - (E : ℂ) * v i) * star (b k i) =
        (∑ i : Fin q, (A *ᵥ v) i * star (b k i)) -
          (E : ℂ) * ∑ i : Fin q, v i * star (b k i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hsum2 : ∑ i : Fin q, (A *ᵥ v) i * star (b k i) =
        (hA.eigenvalues k : ℂ) * ∑ j : Fin q, v j * star (b k j) := by
      have hcomm : ∑ i : Fin q, (A *ᵥ v) i * star (b k i) =
          ∑ j : Fin q, v j * star ((A *ᵥ (b k : Fin q → ℂ)) j) := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        have hji : star (A j i) = A i j := by
          have := congrFun (congrFun hA.eq i) j
          simpa [Matrix.conjTranspose_apply] using this
        rw [hji]; ring
      rw [hcomm, heig, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    rw [hsum1, hsum2]
    push_cast; ring
  have hP_x : ∑ k : Fin q, ‖inner ℂ (b k) x‖ ^ 2 = ∑ i : Fin q, ‖v i‖ ^ 2 := by
    simpa [hx_norm] using b.sum_sq_norm_inner_right x
  have hP_y : ∑ k : Fin q, |hA.eigenvalues k - E| ^ 2 * ‖inner ℂ (b k) x‖ ^ 2 =
      ∑ i : Fin q, ‖(A *ᵥ v) i - (E : ℂ) * v i‖ ^ 2 := by
    have h := b.sum_sq_norm_inner_right y
    rw [hy_norm] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hinner k, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  have hex : ∃ k : Fin q, |hA.eigenvalues k - E| ≤ r := by
    by_contra hall
    push Not at hall
    have hgt : r ^ 2 * ∑ k : Fin q, ‖inner ℂ (b k) x‖ ^ 2 <
        ∑ k : Fin q, |hA.eigenvalues k - E| ^ 2 * ‖inner ℂ (b k) x‖ ^ 2 := by
      rw [Finset.mul_sum]
      have hex_pos : ∃ k₀ : Fin q, 0 < ‖inner ℂ (b k₀) x‖ ^ 2 := by
        by_contra h0
        push Not at h0
        have hle0 : ∑ k : Fin q, ‖inner ℂ (b k) x‖ ^ 2 ≤ 0 :=
          Finset.sum_nonpos fun k _ => h0 k
        linarith
      obtain ⟨k₀, hk₀⟩ := hex_pos
      refine Finset.sum_lt_sum (fun k _ => ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr (hall k).le 2) (sq_nonneg _)
      · exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (hall k₀) hr (by norm_num)) hk₀
    rw [hP_x, hP_y] at hgt
    linarith
  obtain ⟨k, hk⟩ := hex
  let e : Fin (Fintype.card (Fin q)) ≃ Fin q :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin q)))
  refine ⟨e.symm k, ?_⟩
  simpa [Matrix.IsHermitian.eigenvalues, e] using hk

/-- Real-valued Chambers polynomial `Q_{q, p, λ}(E) = ∏ j, (E - μ_j)`, where `μ_j` are the
eigenvalues of the quarter-period Floquet matrix `floquetMatrix q p coupling (1/(4q)) (1/(4q))`. -/
noncomputable def chambersQReal (q p : ℕ) [NeZero q] (coupling E : ℝ) : ℝ :=
  ∏ j : Fin (Fintype.card (Fin q)),
    (E - (isHermitian_floquetMatrix q p coupling
      (1 / (4 * (q : ℝ))) (1 / (4 * (q : ℝ)))).eigenvalues₀ j)

theorem continuous_chambersQReal (q p : ℕ) [NeZero q] (coupling : ℝ) :
    Continuous (chambersQReal q p coupling) := by
  unfold chambersQReal
  fun_prop

/-- `chambersQ q p coupling (E : ℂ)` agrees with `(chambersQReal q p coupling E : ℂ)` for all
real `E` when `p.Coprime q`. -/
theorem chambersQ_ofReal_eq_chambersQReal {q p : ℕ} [NeZero q] (hpq : p.Coprime q)
    (coupling E : ℝ) :
    chambersQ q p coupling (E : ℂ) = (chambersQReal q p coupling E : ℂ) := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hcos0 : Real.cos (2 * Real.pi * (q : ℝ) * (1 / (4 * (q : ℝ)))) = 0 := by
    have harg : 2 * Real.pi * (q : ℝ) * (1 / (4 * (q : ℝ))) = Real.pi / 2 := by
      field_simp [hqR]; ring
    rw [harg, Real.cos_pi_div_two]
  have hch := chambers_formula q p hpq coupling (1 / (4 * (q : ℝ))) (1 / (4 * (q : ℝ))) (E : ℂ)
  rw [hcos0, Complex.ofReal_zero, mul_zero, mul_zero, sub_zero, sub_zero] at hch
  rw [← hch, det_sub_eq_prod_eigenvalues₀ (isHermitian_floquetMatrix q p coupling _ _) E]
  unfold chambersQReal
  push_cast
  rfl

/-- Chambers factorization at the extreme Choi–Elliott–Yui matrix `H_*`:
`chambersQReal q p coupling E - ceySign q * (2 * coupling ^ q + 2) = ∏ j, (E - γ_j)`. -/
theorem chambersQReal_sub_ceySign_eq_prod {q p : ℕ} [NeZero q] (hpq : p.Coprime q)
    (coupling E : ℝ) :
    chambersQReal q p coupling E - ceySign q * (2 * coupling ^ q + 2) =
      ∏ j : Fin (Fintype.card (Fin q)),
        (E - (isHermitian_floquetMatrix q p coupling
          (ceyTheta q) (ceyKappa q)).eigenvalues₀ j) := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hcos : Real.cos (2 * Real.pi * (q : ℝ) * ceyTheta q) = ceySign q ∧
      Real.cos (2 * Real.pi * (q : ℝ) * ceyKappa q) = ceySign q := by
    unfold ceyTheta ceyKappa ceySign
    by_cases h : Odd q ∨ Odd (q / 2)
    · simp [h]
    · simp only [h, ↓reduceIte]
      have harg : 2 * Real.pi * (q : ℝ) * (1 / (2 * (q : ℝ))) = Real.pi := by
        field_simp [hqR]
      rw [harg, Real.cos_pi]
      exact ⟨rfl, rfl⟩
  have hch := chambers_formula q p hpq coupling (ceyTheta q) (ceyKappa q) (E : ℂ)
  rw [chambersQ_ofReal_eq_chambersQReal hpq, hcos.1, hcos.2,
    det_sub_eq_prod_eigenvalues₀ (isHermitian_floquetMatrix q p coupling _ _) E] at hch
  have hC : ((chambersQReal q p coupling E - ceySign q * (2 * coupling ^ q + 2) : ℝ) : ℂ) =
      ((∏ j : Fin (Fintype.card (Fin q)),
        (E - (isHermitian_floquetMatrix q p coupling (ceyTheta q) (ceyKappa q)).eigenvalues₀ j) :
          ℝ) : ℂ) := by
    push_cast
    linear_combination -hch
  exact_mod_cast hC

/-- **Three eigenvalues of `H_*` inside `(u, v)` create an open gap of width `≥ δ`:**
if `u < γ i₃ < γ i₂ < γ i₁ < v` for three eigenvalues of `H_*`, then some point `m ∈ (u, v)` has
`|chambersQReal q p coupling E| > 2 * coupling ^ q + 2` on the entire open interval
`(m - δ/2, m + δ/2)`, where `δ = 2 * coupling ^ ((q - 1) / 2) / (4 + 4 * coupling) ^ (q - 2)`. -/
private theorem exists_mid_gap_of_three_cey_eigenvalues {q p : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    (hpq : p.Coprime q) {coupling : ℝ} (hc : 0 < coupling) {u v : ℝ}
    {i₁ i₂ i₃ : Fin (Fintype.card (Fin q))} (h12 : i₁ < i₂) (h23 : i₂ < i₃)
    (hlo : u < (isHermitian_floquetMatrix q p coupling (ceyTheta q) (ceyKappa q)).eigenvalues₀ i₃)
    (hhi : (isHermitian_floquetMatrix q p coupling (ceyTheta q) (ceyKappa q)).eigenvalues₀ i₁ < v) :
    ∃ m ∈ Set.Ioo u v, ∀ E : ℝ,
      |E - m| < coupling ^ ((q - 1) / 2) / (4 + 4 * coupling) ^ (q - 2) →
        2 * coupling ^ q + 2 < |chambersQReal q p coupling E| := by
  set hH := isHermitian_floquetMatrix q p coupling (ceyTheta q) (ceyKappa q)
  set γ : Fin (Fintype.card (Fin q)) → ℝ := hH.eigenvalues₀
  set δ : ℝ := 2 * coupling ^ ((q - 1) / 2) / (4 + 4 * coupling) ^ (q - 2)
  have hδ_pos : 0 < δ := by positivity
  have hanti : Antitone γ := hH.eigenvalues₀_antitone
  have hstrict : ∀ a b : Fin (Fintype.card (Fin q)), a < b → δ ≤ γ a - γ b := by
    intro a b hab
    have hle : γ b ≤ γ a := hanti hab.le
    have hgap := cey_eigenvalues₀_gap_ge hq2 hpq hc hH (ne_of_lt hab)
    rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hgap
  -- Choose `k ∈ {i₁.val, i₁.val + 1}` with parity matching `ceySign q`
  have hi3_lt : i₃.val < Fintype.card (Fin q) := i₃.isLt
  have hi123 : i₁.val + 2 ≤ i₃.val := by
    have h1 : i₁.val < i₂.val := h12
    have h2 : i₂.val < i₃.val := h23
    omega
  have hchoose_k : ∃ k : ℕ, i₁.val ≤ k ∧ k + 1 ≤ i₃.val ∧
      ((Odd q ∨ Odd (q / 2)) ∧ Odd k ∨ ¬(Odd q ∨ Odd (q / 2)) ∧ Even k) := by
    by_cases hpar : Odd q ∨ Odd (q / 2)
    · rcases Nat.even_or_odd i₁.val with he | ho
      · exact ⟨i₁.val + 1, by omega, by omega, Or.inl ⟨hpar, he.add_one⟩⟩
      · exact ⟨i₁.val, le_rfl, by omega, Or.inl ⟨hpar, ho⟩⟩
    · rcases Nat.even_or_odd i₁.val with he | ho
      · exact ⟨i₁.val, le_rfl, by omega, Or.inr ⟨hpar, he⟩⟩
      · exact ⟨i₁.val + 1, by omega, by omega, Or.inr ⟨hpar, ho.add_one⟩⟩
  obtain ⟨k, hk_lo, hk_hi, hk_par⟩ := hchoose_k
  let k₀ : Fin (Fintype.card (Fin q)) := ⟨k, by omega⟩
  let k₁ : Fin (Fintype.card (Fin q)) := ⟨k + 1, by omega⟩
  have hk01 : k₀ < k₁ := by change k < k + 1; omega
  have hgap_k : δ ≤ γ k₀ - γ k₁ := hstrict k₀ k₁ hk01
  set m : ℝ := (γ k₁ + γ k₀) / 2
  have hm_mem : m ∈ Set.Ioo u v := by
    have h1 : γ i₃ ≤ γ k₁ := hanti (by change k + 1 ≤ i₃.val; omega)
    have h2 : γ k₀ ≤ γ i₁ := hanti (by change i₁.val ≤ k; omega)
    have h3 : γ k₁ < γ k₀ := by linarith
    dsimp only [m]
    exact ⟨by linarith, by linarith⟩
  refine ⟨m, hm_mem, fun E hE => ?_⟩
  have hE_Ioo : γ k₁ < E ∧ E < γ k₀ := by
    rw [abs_lt] at hE
    dsimp only [m, δ] at hE hgap_k
    rw [mul_div_assoc] at hgap_k
    constructor <;> linarith
  -- Compute sign of `∏ j, (E - γ j)` by splitting at `j ≤ k₀` (`k + 1` negative) vs `j > k₀`
  have hprod_sign :
      (∏ j : Fin (Fintype.card (Fin q)), (E - γ j)) =
        (-1 : ℝ) ^ (k + 1) * ∏ j : Fin (Fintype.card (Fin q)), |E - γ j| := by
    set S_neg : Finset (Fin (Fintype.card (Fin q))) := Finset.univ.filter fun j => j ≤ k₀
    set S_pos : Finset (Fin (Fintype.card (Fin q))) := Finset.univ.filter fun j => ¬(j ≤ k₀)
    have hpart : ∀ f : Fin (Fintype.card (Fin q)) → ℝ,
        ∏ j : Fin (Fintype.card (Fin q)), f j =
          (∏ j ∈ S_neg, f j) * (∏ j ∈ S_pos, f j) := fun f =>
      (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => j ≤ k₀) f).symm
    rw [hpart (fun j => E - γ j), hpart (fun j => |E - γ j|)]
    have hpos_eq : ∏ j ∈ S_pos, (E - γ j) = ∏ j ∈ S_pos, |E - γ j| := by
      refine Finset.prod_congr rfl fun j hj => ?_
      simp only [S_pos, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj
      have hj_ge : k₁ ≤ j := by change k + 1 ≤ j.val; exact hj
      have hle : γ j ≤ γ k₁ := hanti hj_ge
      rw [abs_of_pos (by linarith)]
    have hneg_eq : ∏ j ∈ S_neg, (E - γ j) = (-1 : ℝ) ^ S_neg.card * ∏ j ∈ S_neg, |E - γ j| := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj => ?_
      simp only [S_neg, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hge : γ k₀ ≤ γ j := hanti hj
      rw [abs_of_neg (by linarith)]; ring
    have hcard : S_neg.card = k + 1 := by
      have hbij : S_neg.card = (Finset.range (k + 1)).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj
          simp only [S_neg, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
        · intro a _ b _ h; exact Fin.ext h
        · intro n hn
          have hn' : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
          refine ⟨⟨n, by omega⟩, ?_, rfl⟩
          simp only [S_neg, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hn'
      rw [hbij, Finset.card_range]
    rw [hpos_eq, hneg_eq, hcard]; ring
  have hprod_abs_pos : 0 < ∏ j : Fin (Fintype.card (Fin q)), |E - γ j| := by
    refine Finset.prod_pos fun j _ => abs_pos.mpr ?_
    by_cases hj : j ≤ k₀
    · have : γ k₀ ≤ γ j := hanti hj; linarith
    · push Not at hj
      have : γ j ≤ γ k₁ := hanti (by change k + 1 ≤ j.val; exact hj)
      linarith
  have hfac := chambersQReal_sub_ceySign_eq_prod hpq coupling E
  rw [hprod_sign] at hfac
  rcases hk_par with ⟨hpar, hodd_k⟩ | ⟨hpar, heven_k⟩
  · have hsign : ceySign q = 1 := by simp [ceySign, hpar]
    have heven_k1 : Even (k + 1) := hodd_k.add_one
    rw [hsign, one_mul, heven_k1.neg_one_pow, one_mul] at hfac
    have hgt : 2 * coupling ^ q + 2 < chambersQReal q p coupling E := by linarith
    exact lt_of_lt_of_le hgt (le_abs_self _)
  · have hsign : ceySign q = -1 := by simp [ceySign, hpar]
    have hodd_k1 : Odd (k + 1) := heven_k.add_one
    rw [hsign, neg_one_mul, sub_neg_eq_add, hodd_k1.neg_one_pow, neg_one_mul] at hfac
    have hlt : chambersQReal q p coupling E < -(2 * coupling ^ q + 2) := by linarith
    have habs : 2 * coupling ^ q + 2 < -chambersQReal q p coupling E := by linarith
    exact lt_of_lt_of_le habs (neg_le_abs _)

/-! ## Section 2: Bloch–Floquet spectral converse for rational `almostMathieuCLM` -/

private noncomputable def phaseExp (x : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * x : ℝ) * I)

private theorem norm_phaseExp (x : ℝ) : ‖phaseExp x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem phaseExp_add (x y : ℝ) : phaseExp (x + y) = phaseExp x * phaseExp y := by
  unfold phaseExp
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private theorem phaseExp_neg (x : ℝ) : phaseExp (-x) = star (phaseExp x) := by
  unfold phaseExp
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

private theorem sum_phaseExp_div_eq (M : ℕ) (hM : 0 < M) (d : ℤ) (hd : |d| < (M : ℤ)) :
    ∑ m : Fin M, phaseExp (((m : ℕ) : ℝ) * (d : ℝ) / (M : ℝ)) =
      if d = 0 then (M : ℂ) else 0 := by
  by_cases hd0 : d = 0
  · subst hd0
    simp [phaseExp]
  · simp only [hd0, ↓reduceIte]
    set z : ℂ := phaseExp ((d : ℝ) / (M : ℝ))
    have hpow : ∀ k : ℕ, phaseExp ((k : ℝ) * (d : ℝ) / (M : ℝ)) = z ^ k := fun k => by
      dsimp only [z, phaseExp]
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hsum : ∑ m : Fin M, phaseExp (((m : ℕ) : ℝ) * (d : ℝ) / (M : ℝ)) =
        ∑ k ∈ Finset.range M, z ^ k := by
      rw [Fin.sum_univ_eq_sum_range (fun k => phaseExp ((k : ℝ) * (d : ℝ) / (M : ℝ))) M]
      exact Finset.sum_congr rfl fun k _ => hpow k
    rw [hsum]
    have hz1 : z ≠ 1 := by
      intro h1
      dsimp only [z, phaseExp] at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have h2πI : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
      have hdiv : (d : ℂ) / (M : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ h2πI
        push_cast at hn ⊢
        linear_combination hn
      have hmul : (d : ℂ) = (n : ℂ) * (M : ℂ) := (div_eq_iff hMC).mp hdiv
      have hdZ : d = n * (M : ℤ) := by exact_mod_cast hmul
      exact hd0 (Int.eq_zero_of_abs_lt_dvd ⟨n, by linarith⟩ hd)
    rw [geom_sum_eq hz1]
    have hpowM : z ^ M = 1 := by
      dsimp only [z, phaseExp]
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      refine ⟨d, ?_⟩
      have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
      push_cast; field_simp [hMC]
    rw [hpowM, sub_self, zero_div]

private theorem discrete_parseval (N : ℕ) (a : ℤ → ℂ) :
    (∑ m : Fin (2 * N + 3),
        ‖∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          a r * phaseExp (-((r : ℝ) * ((m : ℕ) : ℝ) / ((2 * N + 3 : ℕ) : ℝ)))‖ ^ 2) =
      ((2 * N + 3 : ℕ) : ℝ) * ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖a r‖ ^ 2 := by
  set M : ℕ := 2 * N + 3
  set S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hM : 0 < M := by omega
  have hC : ((∑ m : Fin M,
        ‖∑ r ∈ S, a r * phaseExp (-((r : ℝ) * ((m : ℕ) : ℝ) / (M : ℝ)))‖ ^ 2 : ℝ) : ℂ) =
      (((M : ℝ) * ∑ r ∈ S, ‖a r‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hnorm : ∀ m : Fin M,
        ((‖∑ r ∈ S, a r * phaseExp (-((r : ℝ) * ((m : ℕ) : ℝ) / (M : ℝ)))‖ : ℝ) : ℂ) ^ 2 =
        ∑ r₁ ∈ S, ∑ r₂ ∈ S,
          a r₁ * star (a r₂) *
            phaseExp (((m : ℕ) : ℝ) * ((r₂ - r₁ : ℤ) : ℝ) / (M : ℝ)) := fun m => by
      rw [show ((‖∑ r ∈ S, a r * phaseExp (-((r : ℝ) * ((m : ℕ) : ℝ) / (M : ℝ)))‖ : ℝ) : ℂ) ^ 2 =
          (∑ r ∈ S, a r * phaseExp (-((r : ℝ) * ((m : ℕ) : ℝ) / (M : ℝ)))) *
            star (∑ r ∈ S, a r * phaseExp (-((r : ℝ) * ((m : ℕ) : ℝ) / (M : ℝ)))) by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl]
      simp only [star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
      rw [show star (phaseExp (-((r₂ : ℝ) * ((m : ℕ) : ℝ) / (M : ℝ)))) =
          phaseExp ((r₂ : ℝ) * ((m : ℕ) : ℝ) / (M : ℝ)) by rw [← phaseExp_neg, neg_neg]]
      rw [show a r₁ * phaseExp (-((r₁ : ℝ) * ((m : ℕ) : ℝ) / (M : ℝ))) *
          (star (a r₂) * phaseExp ((r₂ : ℝ) * ((m : ℕ) : ℝ) / (M : ℝ))) =
          a r₁ * star (a r₂) *
            (phaseExp (-((r₁ : ℝ) * ((m : ℕ) : ℝ) / (M : ℝ))) *
              phaseExp ((r₂ : ℝ) * ((m : ℕ) : ℝ) / (M : ℝ))) by ring, ← phaseExp_add]
      congr 2; push_cast; ring
    simp_rw [hnorm]
    rw [Finset.sum_comm]
    have hinner : ∀ r₁ ∈ S,
        (∑ m : Fin M, ∑ r₂ ∈ S,
          a r₁ * star (a r₂) * phaseExp (((m : ℕ) : ℝ) * ((r₂ - r₁ : ℤ) : ℝ) / (M : ℝ))) =
        (M : ℂ) * ((‖a r₁‖ : ℝ) : ℂ) ^ 2 := fun r₁ hr₁ => by
      rw [Finset.sum_comm]
      have hterm : ∀ r₂ ∈ S,
          (∑ m : Fin M, a r₁ * star (a r₂) *
              phaseExp (((m : ℕ) : ℝ) * ((r₂ - r₁ : ℤ) : ℝ) / (M : ℝ))) =
          if r₂ = r₁ then (M : ℂ) * ((‖a r₁‖ : ℝ) : ℂ) ^ 2 else 0 := fun r₂ hr₂ => by
        rw [← Finset.mul_sum]
        have hd : |r₂ - r₁| < (M : ℤ) := by
          simp only [S, Finset.mem_Icc] at hr₁ hr₂
          rw [abs_lt]; constructor <;> omega
        rw [sum_phaseExp_div_eq M hM (r₂ - r₁) hd]
        by_cases heq : r₂ = r₁
        · subst heq
          simp only [sub_self, ↓reduceIte, Complex.star_def, Complex.mul_conj,
            Complex.normSq_eq_norm_sq]
          push_cast; ring
        · have hne : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr heq
          simp only [heq, hne, ↓reduceIte, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S r₁]
      simp only [hr₁, ↓reduceIte]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  exact_mod_cast hC

private theorem sum_Icc_shift {N : ℕ} {a : ℤ → ℂ}
    (hsupp : ∀ r : ℤ, (N : ℤ) < |r| → a r = 0) (d : ℤ) (hd : |d| ≤ 1) :
    ∑ r ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ), a (r + d) =
      ∑ r ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ), a r := by
  have h1 : ∑ r ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ), a (r + d) =
      ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a r := by
    rw [← Finset.sum_subset (s₁ := Finset.Icc (-(N : ℤ) - d) ((N : ℤ) - d))
      (s₂ := Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ))]
    · refine Finset.sum_bij (fun r _ => r + d) ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
      · intro r₁ _ r₂ _ h; omega
      · intro k hk; refine ⟨k - d, ?_, by ring⟩; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro _ _; rfl
    · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; have := abs_le.mp hd; omega
    · intro r _ hr
      simp only [Finset.mem_Icc, not_and_or, not_le] at hr
      exact hsupp (r + d) (by
        rcases hr with h | h <;>
          [rw [abs_of_neg (by omega)]; rw [abs_of_pos (by omega)]] <;> omega)
  have h2 : ∑ r ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ), a r =
      ∑ r ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a r := by
    rw [← Finset.sum_subset (s₁ := Finset.Icc (-(N : ℤ)) (N : ℤ))
      (s₂ := Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ))]
    · intro r hr; simp only [Finset.mem_Icc] at hr ⊢; omega
    · intro r _ hr
      simp only [Finset.mem_Icc, not_and_or, not_le] at hr
      exact hsupp r (by
        rcases hr with h | h <;>
          [rw [abs_of_neg (by omega)]; rw [abs_of_pos (by omega)]] <;> omega)
  exact h1.trans h2.symm

private theorem potential_add_mul_q (q p : ℕ) [NeZero q] (coupling θ : ℝ) (r : ℤ) (j : Fin q) :
    almostMathieuPotential ((p : ℝ) / (q : ℝ)) coupling θ (r * (q : ℤ) + (j : ℕ)) =
      2 * coupling * Real.cos (2 * Real.pi * (θ + ((j : ℕ) : ℝ) * (p : ℝ) / (q : ℝ))) := by
  unfold almostMathieuPotential
  congr 1
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have harg : 2 * Real.pi * (θ + ((r * (q : ℤ) + (j : ℕ) : ℤ) : ℝ) * ((p : ℝ) / (q : ℝ))) =
      2 * Real.pi * (θ + ((j : ℕ) : ℝ) * (p : ℝ) / (q : ℝ)) +
        ((r * (p : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; field_simp [hqR]; ring
  rw [harg, Real.cos_add_int_mul_two_pi]

private theorem floquetMatrix_mulVec_blochSlice {q p : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    (coupling θ κ : ℝ) (N : ℕ) (u : EllTwo)
    (hsupp : ∀ (r : ℤ) (j : Fin q), (N : ℤ) < |r| → u (r * (q : ℤ) + (j : ℕ)) = 0) :
    floquetMatrix q p coupling θ κ *ᵥ
        (fun j : Fin q =>
          ∑ r ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
            u (r * (q : ℤ) + (j : ℕ)) * phaseExp (-(((r * (q : ℤ) + (j : ℕ) : ℤ) : ℝ) * κ))) =
      fun i : Fin q =>
        ∑ r ∈ Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ),
          almostMathieuCLM ((p : ℝ) / (q : ℝ)) coupling θ u (r * (q : ℤ) + (i : ℕ)) *
            phaseExp (-(((r * (q : ℤ) + (i : ℕ) : ℤ) : ℝ) * κ)) := by
  set S : Finset ℤ := Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ)
  set v : Fin q → ℂ := fun j =>
    ∑ r ∈ S, u (r * (q : ℤ) + (j : ℕ)) * phaseExp (-(((r * (q : ℤ) + (j : ℕ) : ℤ) : ℝ) * κ))
  have hexp_p : Complex.exp (2 * Real.pi * I * (κ : ℂ)) = phaseExp κ := by
    unfold phaseExp; congr 1; push_cast; ring
  have hexp_m : Complex.exp (-(2 * Real.pi * I * (κ : ℂ))) = phaseExp (-κ) := by
    unfold phaseExp; congr 1; push_cast; ring
  funext i
  simp only [Matrix.mulVec, dotProduct, floquetMatrix, Matrix.of_apply, add_mul,
    Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, hexp_p, hexp_m, almostMathieuCLM_apply]
  have hdiag : ((2 * coupling * Real.cos (2 * Real.pi * (θ + ((i : ℕ) : ℝ) * p / q)) : ℝ) : ℂ) *
      v i = ∑ r ∈ S, (almostMathieuPotential ((p : ℝ) / (q : ℝ)) coupling θ
        (r * (q : ℤ) + (i : ℕ)) : ℂ) * u (r * (q : ℤ) + (i : ℕ)) *
        phaseExp (-(((r * (q : ℤ) + (i : ℕ) : ℤ) : ℝ) * κ)) := by
    dsimp only [v]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [potential_add_mul_q q p coupling θ r i]
    ring
  have hplus : phaseExp κ * v (i + 1) =
      ∑ r ∈ S, u (r * (q : ℤ) + (i : ℕ) + 1) *
        phaseExp (-(((r * (q : ℤ) + (i : ℕ) : ℤ) : ℝ) * κ)) := by
    dsimp only [v]
    rw [Finset.mul_sum]
    by_cases hi : (i : ℕ) + 1 < q
    · have hval : ((i + 1 : Fin q) : ℕ) = (i : ℕ) + 1 := by
        rw [Fin.val_add, Fin.val_one' (n := q), Nat.mod_eq_of_lt (by omega : 1 < q),
          Nat.mod_eq_of_lt hi]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hidx : r * (q : ℤ) + (((i : ℕ) + 1 : ℕ) : ℤ) = r * (q : ℤ) + (i : ℕ) + 1 := by omega
      rw [hval, hidx, mul_left_comm, ← phaseExp_add]
      congr 2; push_cast; ring
    · have hiq : (i : ℕ) + 1 = q := by have := i.isLt; omega
      have hval : ((i + 1 : Fin q) : ℕ) = 0 := by
        rw [Fin.val_add, Fin.val_one' (n := q), Nat.mod_eq_of_lt (by omega : 1 < q), hiq,
          Nat.mod_self]
      have hrew : ∀ r : ℤ, phaseExp κ * (u (r * (q : ℤ) + ((i + 1 : Fin q) : ℕ)) *
            phaseExp (-(((r * (q : ℤ) + ((i + 1 : Fin q) : ℕ) : ℤ) : ℝ) * κ))) =
          u (r * (q : ℤ)) * phaseExp (-(((r * (q : ℤ) - 1 : ℤ) : ℝ) * κ)) := fun r => by
        rw [hval, Nat.cast_zero, add_zero, mul_left_comm, ← phaseExp_add]
        congr 2; push_cast; ring
      simp_rw [hrew]
      have hshift := sum_Icc_shift (N := N) (a := fun r =>
          u (r * (q : ℤ)) * phaseExp (-(((r * (q : ℤ) - 1 : ℤ) : ℝ) * κ)))
        (fun r hr => by
          have := hsupp r ⟨0, by omega⟩ hr
          simp only [Nat.cast_zero, add_zero] at this
          rw [this, zero_mul]) 1 (by norm_num)
      rw [← hshift]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hhi : ((i : ℕ) : ℤ) + 1 = (q : ℤ) := by exact_mod_cast hiq
      have hidx : (r + 1) * (q : ℤ) = r * (q : ℤ) + (i : ℕ) + 1 := by linarith
      rw [hidx]
      congr 2; push_cast; ring
  have hminus : phaseExp (-κ) * v (i - 1) =
      ∑ r ∈ S, u (r * (q : ℤ) + (i : ℕ) - 1) *
        phaseExp (-(((r * (q : ℤ) + (i : ℕ) : ℤ) : ℝ) * κ)) := by
    dsimp only [v]
    rw [Finset.mul_sum]
    by_cases hi : (i : ℕ) = 0
    · have hval : ((i - 1 : Fin q) : ℕ) = q - 1 := by
        have hi0 : i = 0 := Fin.ext hi
        rw [hi0, zero_sub]
        have hq1 : q ≠ 1 := by omega
        simp [Fin.val_neg, hq1, Nat.mod_eq_of_lt (by omega : 1 < q)]
      have hrew : ∀ r : ℤ, phaseExp (-κ) * (u (r * (q : ℤ) + ((i - 1 : Fin q) : ℕ)) *
            phaseExp (-(((r * (q : ℤ) + ((i - 1 : Fin q) : ℕ) : ℤ) : ℝ) * κ))) =
          u (r * (q : ℤ) + ((q - 1 : ℕ) : ℤ)) *
            phaseExp (-((((r + 1) * (q : ℤ) : ℤ) : ℝ) * κ)) := fun r => by
        rw [hval, mul_left_comm, ← phaseExp_add]
        congr 2
        have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
          simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ q)
        push_cast; rw [hq1]; ring
      simp_rw [hrew]
      have hshift := sum_Icc_shift (N := N) (a := fun r =>
          u (r * (q : ℤ) + ((q - 1 : ℕ) : ℤ)) *
            phaseExp (-((((r + 1) * (q : ℤ) : ℤ) : ℝ) * κ)))
        (fun r hr => by
          have := hsupp r ⟨q - 1, by omega⟩ hr
          rw [this, zero_mul]) (-1) (by norm_num)
      rw [← hshift]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
      have hidx : (r + -1) * (q : ℤ) + ((q - 1 : ℕ) : ℤ) = r * (q : ℤ) + (i : ℕ) - 1 := by
        rw [hq1, hi]; push_cast; ring
      rw [hidx]
      congr 2
      rw [hi]; push_cast; ring
    · have hval : ((i - 1 : Fin q) : ℕ) = (i : ℕ) - 1 := by
        rw [Fin.val_sub_one_of_ne_zero (fun h => hi (congrArg Fin.val h))]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hval, mul_left_comm, ← phaseExp_add]
      have hi1 : (((i : ℕ) - 1 : ℕ) : ℤ) = ((i : ℕ) : ℤ) - 1 := by omega
      have hidx : r * (q : ℤ) + (((i : ℕ) - 1 : ℕ) : ℤ) = r * (q : ℤ) + (i : ℕ) - 1 := by omega
      rw [hidx]
      congr 2; push_cast; ring
  rw [hdiag, hplus, hminus]
  simp only [almostMathieuPotential]
  ring

/-- **Bloch–Floquet spectral converse for rational `almostMathieuCLM`:**
every real spectral point `E` of `almostMathieuCLM (p / q) coupling θ` (`q ≥ 2`, `p.Coprime q`,
`coupling > 0`) satisfies `|chambersQReal q p coupling E| ≤ 2 * coupling ^ q + 2`. -/
public theorem abs_chambersQReal_le_of_mem_spectrum {q p : ℕ} [NeZero q] (hq2 : 2 ≤ q)
    (hpq : p.Coprime q) {coupling : ℝ} (hc : 0 < coupling) (θ E : ℝ)
    (hE : (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM ((p : ℝ) / (q : ℝ)) coupling θ)) :
    |chambersQReal q p coupling E| ≤ 2 * coupling ^ q + 2 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set K : Set ℝ := {y : ℝ | |chambersQReal q p coupling y| ≤ 2 * coupling ^ q + 2}
  have hK_closed : IsClosed K :=
    isClosed_le (continuous_abs.comp (continuous_chambersQReal q p coupling)) continuous_const
  suffices hEK : E ∈ K from hEK
  rw [← hK_closed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  set H := almostMathieuCLM ((p : ℝ) / (q : ℝ)) coupling θ
  have hH_sa : IsSelfAdjoint H := isSelfAdjoint_almostMathieuCLM _ _ _
  set η : ℝ := ε / 4
  have hη : 0 < η := by positivity
  obtain ⟨u, hu0, hu_app⟩ :=
    exists_approx_eigen_of_mem_spectrum hH_sa hE (show 0 < η / 2 by positivity)
  have hpos2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  have hu_sum : Summable fun n : ℤ => ‖u n‖ ^ 2 := by
    simpa only [h2, Real.rpow_two] using (lp.memℓp u).summable hpos2
  let truncB (N : ℕ) : EllTwo :=
    ⟨fun n =>
        if -(N : ℤ) * (q : ℤ) ≤ n ∧ n < ((N : ℤ) + 1) * (q : ℤ) then u n else 0, by
      refine (lp.memℓp u).mono' fun n => ?_
      split_ifs <;> simp⟩
  have htrunc_tend : Tendsto truncB atTop (𝓝 u) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hhas := Metric.tendsto_nhds.mp hu_sum.hasSum (δ ^ 2 / 2) (by positivity)
    rw [SummationFilter.unconditional_filter, Filter.eventually_atTop] at hhas
    obtain ⟨F, hF⟩ := hhas
    set B : ℕ := F.sup (fun n : ℤ => n.natAbs) + 1
    refine Filter.eventually_atTop.mpr ⟨B, fun N hN => ?_⟩
    set S_N := Finset.Ico (-(N : ℤ) * (q : ℤ)) (((N : ℤ) + 1) * (q : ℤ))
    have hFsub : F ⊆ S_N := by
      intro n hn
      have hle : n.natAbs < B := Nat.lt_succ_of_le (Finset.le_sup (f := Int.natAbs) hn)
      have hle' : (n.natAbs : ℤ) ≤ (N : ℤ) := by omega
      have hq1 : (1 : ℤ) ≤ (q : ℤ) := by omega
      simp only [S_N, Finset.mem_Ico]
      have habs : -(N : ℤ) ≤ n ∧ n ≤ (N : ℤ) := by omega
      constructor <;> nlinarith
    have hdist_sq : dist (truncB N) u ^ 2 ≤ ∑' n : ℤ, ‖u n‖ ^ 2 - ∑ n ∈ S_N, ‖u n‖ ^ 2 := by
      rw [dist_eq_norm]
      have hnorm_diff : ‖truncB N - u‖ ^ 2 = ∑' n : ℤ, ‖(truncB N - u) n‖ ^ 2 := by
        simpa only [h2, Real.rpow_two] using lp.norm_rpow_eq_tsum hpos2 (truncB N - u)
      rw [hnorm_diff]
      have hdiff_sum : Summable fun n : ℤ => ‖(truncB N - u) n‖ ^ 2 := by
        simpa only [h2, Real.rpow_two] using (lp.memℓp (truncB N - u)).summable hpos2
      have hpt : ∀ n : ℤ,
          ‖(truncB N - u) n‖ ^ 2 + (if n ∈ S_N then ‖u n‖ ^ 2 else 0) = ‖u n‖ ^ 2 := by
        intro n
        change ‖(if -(N : ℤ) * (q : ℤ) ≤ n ∧ n < ((N : ℤ) + 1) * (q : ℤ) then u n else 0) -
            u n‖ ^ 2 + (if n ∈ S_N then ‖u n‖ ^ 2 else 0) = ‖u n‖ ^ 2
        by_cases hn : n ∈ S_N
        · have hn' : -(N : ℤ) * (q : ℤ) ≤ n ∧ n < ((N : ℤ) + 1) * (q : ℤ) := Finset.mem_Ico.mp hn
          simp only [hn, eq_true hn', ↓reduceIte, sub_self, norm_zero, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
        · have hn' : ¬(-(N : ℤ) * (q : ℤ) ≤ n ∧ n < ((N : ℤ) + 1) * (q : ℤ)) :=
            fun h => hn (Finset.mem_Ico.mpr h)
          simp only [hn, hn', ↓reduceIte, zero_sub, norm_neg, add_zero]
      have hfin_sum : Summable fun n : ℤ => if n ∈ S_N then ‖u n‖ ^ 2 else 0 :=
        summable_of_ne_finset_zero (s := S_N) fun n hn => by simp [hn]
      have hadd := hdiff_sum.tsum_add hfin_sum
      simp_rw [hpt] at hadd
      have htsum_eq : (∑' n : ℤ, if n ∈ S_N then ‖u n‖ ^ 2 else 0) = ∑ n ∈ S_N, ‖u n‖ ^ 2 := by
        rw [tsum_eq_sum (s := S_N) fun n hn => by simp [hn]]
        exact Finset.sum_congr rfl fun n hn => by simp [hn]
      rw [htsum_eq] at hadd
      linarith
    have hclose := hF S_N hFsub
    rw [Real.dist_eq, abs_lt] at hclose
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le (by linarith)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hcont_norm : Tendsto (fun N => ‖truncB N‖) atTop (𝓝 ‖u‖) :=
    continuous_norm.continuousAt.tendsto.comp htrunc_tend
  have hcont_res : Tendsto (fun N => ‖(H - (E : ℂ) • 1) (truncB N)‖) atTop
      (𝓝 ‖(H - (E : ℂ) • 1) u‖) :=
    (continuous_norm.comp (H - (E : ℂ) • 1).continuous).continuousAt.tendsto.comp htrunc_tend
  have hcomb_tend : Tendsto (fun N => η * ‖truncB N‖ - ‖(H - (E : ℂ) • 1) (truncB N)‖) atTop
      (𝓝 (η * ‖u‖ - ‖(H - (E : ℂ) • 1) u‖)) :=
    (tendsto_const_nhds.mul hcont_norm).sub hcont_res
  obtain ⟨N, hN_pos, hN_app⟩ :=
    ((hcont_norm.eventually (Ioi_mem_nhds hu_pos)).and
      (hcomb_tend.eventually (Ioi_mem_nhds (a := 0) (by nlinarith)))).exists
  set uN : EllTwo := truncB N
  have hsupp_uN : ∀ (r : ℤ) (j : Fin q), (N : ℤ) < |r| → uN (r * (q : ℤ) + (j : ℕ)) = 0 := by
    intro r j hr
    change (if -(N : ℤ) * (q : ℤ) ≤ r * (q : ℤ) + (j : ℕ) ∧
        r * (q : ℤ) + (j : ℕ) < ((N : ℤ) + 1) * (q : ℤ) then u _ else 0) = 0
    have hno : ¬(-(N : ℤ) * (q : ℤ) ≤ r * (q : ℤ) + (j : ℕ) ∧
        r * (q : ℤ) + (j : ℕ) < ((N : ℤ) + 1) * (q : ℤ)) := by
      intro ⟨h1, h2⟩
      have hj1 : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := Int.natCast_nonneg _
      have hj2 : ((j : ℕ) : ℤ) < (q : ℤ) := Int.ofNat_lt.mpr j.isLt
      rcases le_or_gt 0 r with hr0 | hr0
      · rw [abs_of_nonneg hr0] at hr; nlinarith
      · rw [abs_of_neg hr0] at hr; nlinarith
    simp only [eq_false hno, ↓reduceIte]
  have hsupp_res : ∀ (r : ℤ) (j : Fin q), ((N + 1 : ℕ) : ℤ) < |r| →
      (H - (E : ℂ) • 1) uN (r * (q : ℤ) + (j : ℕ)) = 0 := by
    intro r j hr
    have hu0' : ∀ n : ℤ, n < -(N : ℤ) * (q : ℤ) ∨ ((N : ℤ) + 1) * (q : ℤ) ≤ n → uN n = 0 :=
      fun n hn => by
        change (if -(N : ℤ) * (q : ℤ) ≤ n ∧ n < ((N : ℤ) + 1) * (q : ℤ) then u n else 0) = 0
        have hno : ¬(-(N : ℤ) * (q : ℤ) ≤ n ∧ n < ((N : ℤ) + 1) * (q : ℤ)) := by omega
        simp only [eq_false hno, ↓reduceIte]
    change H uN (r * (q : ℤ) + (j : ℕ)) - (E : ℂ) * uN (r * (q : ℤ) + (j : ℕ)) = 0
    simp only [H, almostMathieuCLM_apply]
    have hj1 : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := Int.natCast_nonneg _
    have hj2 : ((j : ℕ) : ℤ) < (q : ℤ) := Int.ofNat_lt.mpr j.isLt
    have hfar : ∀ d : ℤ, |d| ≤ 1 →
        (r * (q : ℤ) + (j : ℕ) + d < -(N : ℤ) * (q : ℤ)) ∨
        (((N : ℤ) + 1) * (q : ℤ) ≤ r * (q : ℤ) + (j : ℕ) + d) := fun d hd => by
      have hd' := abs_le.mp hd
      rcases le_or_gt 0 r with hr0 | hr0
      · right
        rw [abs_of_nonneg hr0] at hr
        have : (N : ℤ) + 2 ≤ r := by omega
        nlinarith
      · left
        rw [abs_of_neg hr0] at hr
        have : r ≤ -(N : ℤ) - 2 := by omega
        nlinarith
    rw [hu0' _ (hfar 1 (by norm_num)),
      hu0' _ (by simpa [sub_eq_add_neg] using hfar (-1) (by norm_num)),
      hu0' _ (by simpa using hfar 0 (by norm_num))]
    ring
  set M : ℕ := 2 * (N + 1) + 3
  set S : Finset ℤ := Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ)
  let κ_m (m : Fin M) : ℝ := ((m : ℕ) : ℝ) / ((M : ℝ) * (q : ℝ))
  let v_m (m : Fin M) (j : Fin q) : ℂ :=
    ∑ r ∈ S, uN (r * (q : ℤ) + (j : ℕ)) *
      phaseExp (-(((r * (q : ℤ) + (j : ℕ) : ℤ) : ℝ) * κ_m m))
  have hparseval_block : ∀ w : EllTwo,
      (∀ (r : ℤ) (j : Fin q), ((N + 1 : ℕ) : ℤ) < |r| → w (r * (q : ℤ) + (j : ℕ)) = 0) →
      (∑ m : Fin M, ∑ j : Fin q,
          ‖∑ r ∈ S, w (r * (q : ℤ) + (j : ℕ)) *
              phaseExp (-(((r * (q : ℤ) + (j : ℕ) : ℤ) : ℝ) * κ_m m))‖ ^ 2) =
        (M : ℝ) * ‖w‖ ^ 2 := fun w hw_supp => by
    rw [Finset.sum_comm]
    have hpull : ∀ (j : Fin q) (m : Fin M),
        ‖∑ r ∈ S, w (r * (q : ℤ) + (j : ℕ)) *
            phaseExp (-(((r * (q : ℤ) + (j : ℕ) : ℤ) : ℝ) * κ_m m))‖ =
          ‖∑ r ∈ S, w (r * (q : ℤ) + (j : ℕ)) *
            phaseExp (-((r : ℝ) * ((m : ℕ) : ℝ) / (M : ℝ)))‖ := fun j m => by
      have hfac : ∑ r ∈ S, w (r * (q : ℤ) + (j : ℕ)) *
            phaseExp (-(((r * (q : ℤ) + (j : ℕ) : ℤ) : ℝ) * κ_m m)) =
          phaseExp (-(((j : ℕ) : ℝ) * κ_m m)) *
            ∑ r ∈ S, w (r * (q : ℤ) + (j : ℕ)) *
              phaseExp (-((r : ℝ) * ((m : ℕ) : ℝ) / (M : ℝ))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [mul_left_comm, ← phaseExp_add]
        congr 2; dsimp only [κ_m]; push_cast; field_simp [hqpos.ne']; ring
      rw [hfac, norm_mul, norm_phaseExp, one_mul]
    simp_rw [hpull]
    have hper_j : ∀ j : Fin q,
        (∑ m : Fin M, ‖∑ r ∈ S, w (r * (q : ℤ) + (j : ℕ)) *
            phaseExp (-((r : ℝ) * ((m : ℕ) : ℝ) / (M : ℝ)))‖ ^ 2) =
          (M : ℝ) * ∑ r ∈ S, ‖w (r * (q : ℤ) + (j : ℕ))‖ ^ 2 := fun j =>
      discrete_parseval (N + 1) (fun r => w (r * (q : ℤ) + (j : ℕ)))
    simp_rw [hper_j, ← Finset.mul_sum]
    congr 1
    have hw_norm : ‖w‖ ^ 2 = ∑' n : ℤ, ‖w n‖ ^ 2 := by
      simpa only [h2, Real.rpow_two] using lp.norm_rpow_eq_tsum hpos2 w
    rw [hw_norm]
    set T_S : Finset ℤ := Finset.Ico (-((N + 1 : ℕ) : ℤ) * (q : ℤ))
      ((((N + 1 : ℕ) : ℤ) + 1) * (q : ℤ))
    rw [tsum_eq_sum (s := T_S)]
    · rw [Finset.sum_comm]
      rw [← Finset.sum_product S Finset.univ
        (fun p : ℤ × Fin q => ‖w (p.1 * (q : ℤ) + (p.2 : ℕ))‖ ^ 2)]
      refine Finset.sum_bij (fun p _ => p.1 * (q : ℤ) + (p.2 : ℕ)) ?_ ?_ ?_ ?_
      · intro ⟨r, j⟩ hp
        simp only [Finset.mem_product, S, Finset.mem_Icc, Finset.mem_univ, and_true] at hp
        simp only [T_S, Finset.mem_Ico]
        have hj1 : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := Int.natCast_nonneg _
        have hj2 : ((j : ℕ) : ℤ) < (q : ℤ) := Int.ofNat_lt.mpr j.isLt
        constructor <;> nlinarith
      · intro ⟨r₁, j₁⟩ _ ⟨r₂, j₂⟩ _ heq
        dsimp only at heq
        have hj1 : (0 : ℤ) ≤ ((j₁ : ℕ) : ℤ) ∧ ((j₁ : ℕ) : ℤ) < (q : ℤ) :=
          ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr j₁.isLt⟩
        have hj2 : (0 : ℤ) ≤ ((j₂ : ℕ) : ℤ) ∧ ((j₂ : ℕ) : ℤ) < (q : ℤ) :=
          ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr j₂.isLt⟩
        have hqZ : (0 : ℤ) < (q : ℤ) := by omega
        have hr : r₁ = r₂ := by nlinarith
        subst hr
        have hj : j₁ = j₂ := Fin.ext (by omega)
        subst hj; rfl
      · intro n hn
        simp only [T_S, Finset.mem_Ico] at hn
        set r : ℤ := n / (q : ℤ)
        set rem : ℤ := n % (q : ℤ)
        have hqZ : (0 : ℤ) < (q : ℤ) := by omega
        have hrem_nn : 0 ≤ rem := Int.emod_nonneg n hqZ.ne'
        have hrem_lt : rem < (q : ℤ) := Int.emod_lt_of_pos n hqZ
        have hdiv : n = r * (q : ℤ) + rem := by
          have := Int.mul_ediv_add_emod n (q : ℤ); linarith
        set j : Fin q := ⟨rem.toNat, by omega⟩
        refine ⟨(r, j), ?_, ?_⟩
        · simp only [Finset.mem_product, S, Finset.mem_Icc, Finset.mem_univ, and_true]
          constructor <;> nlinarith
        · have hj_eq : ((j : ℕ) : ℤ) = rem := Int.toNat_of_nonneg hrem_nn
          linarith
      · intro _ _; rfl
    · intro n hn
      simp only [T_S, Finset.mem_Ico, not_and_or, not_lt, not_le] at hn
      set r : ℤ := n / (q : ℤ)
      set rem : ℤ := n % (q : ℤ)
      have hqZ : (0 : ℤ) < (q : ℤ) := by omega
      have hrem_nn : 0 ≤ rem := Int.emod_nonneg n hqZ.ne'
      have hrem_lt : rem < (q : ℤ) := Int.emod_lt_of_pos n hqZ
      have hdiv : n = r * (q : ℤ) + rem := by
        have := Int.mul_ediv_add_emod n (q : ℤ); linarith
      set j : Fin q := ⟨rem.toNat, by omega⟩
      have hj_eq : ((j : ℕ) : ℤ) = rem := Int.toNat_of_nonneg hrem_nn
      have hn_eq : n = r * (q : ℤ) + (j : ℕ) := by linarith
      have hr_big : ((N + 1 : ℕ) : ℤ) < |r| := by
        rcases hn with hlt | hge
        · have : r < -((N + 1 : ℕ) : ℤ) := by nlinarith
          rw [abs_of_neg (by omega)]; omega
        · have : ((N + 1 : ℕ) : ℤ) < r := by nlinarith
          rw [abs_of_pos (by omega)]; omega
      rw [hn_eq, hw_supp r j hr_big]; simp
  have hP1 : (∑ m : Fin M, ∑ j : Fin q, ‖v_m m j‖ ^ 2) = (M : ℝ) * ‖uN‖ ^ 2 :=
    hparseval_block uN (fun r j hr => hsupp_uN r j (by omega))
  have hP2 : (∑ m : Fin M, ∑ j : Fin q,
      ‖(floquetMatrix q p coupling θ (κ_m m) *ᵥ v_m m) j - (E : ℂ) * v_m m j‖ ^ 2) =
      (M : ℝ) * ‖(H - (E : ℂ) • 1) uN‖ ^ 2 := by
    have hslice_eq : ∀ (m : Fin M) (j : Fin q),
        (floquetMatrix q p coupling θ (κ_m m) *ᵥ v_m m) j - (E : ℂ) * v_m m j =
          ∑ r ∈ S, (H - (E : ℂ) • 1) uN (r * (q : ℤ) + (j : ℕ)) *
            phaseExp (-(((r * (q : ℤ) + (j : ℕ) : ℤ) : ℝ) * κ_m m)) := fun m j => by
      have h1 := congrFun
        (floquetMatrix_mulVec_blochSlice (p := p) hq2 coupling θ (κ_m m) N uN hsupp_uN) j
      dsimp only [v_m]
      rw [h1]
      change (∑ r ∈ S, H uN (r * (q : ℤ) + (j : ℕ)) *
          phaseExp (-(((r * (q : ℤ) + (j : ℕ) : ℤ) : ℝ) * κ_m m))) -
        (E : ℂ) * (∑ r ∈ S, uN (r * (q : ℤ) + (j : ℕ)) *
          phaseExp (-(((r * (q : ℤ) + (j : ℕ) : ℤ) : ℝ) * κ_m m))) =
        ∑ r ∈ S, (H uN (r * (q : ℤ) + (j : ℕ)) - (E : ℂ) * uN (r * (q : ℤ) + (j : ℕ))) *
          phaseExp (-(((r * (q : ℤ) + (j : ℕ) : ℤ) : ℝ) * κ_m m))
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [hslice_eq]
    exact hparseval_block ((H - (E : ℂ) • 1) uN) hsupp_res
  have hsum_pos : 0 < ∑ m : Fin M,
      ((2 * η) ^ 2 * (∑ j : Fin q, ‖v_m m j‖ ^ 2) -
        ∑ j : Fin q, ‖(floquetMatrix q p coupling θ (κ_m m) *ᵥ v_m m) j -
          (E : ℂ) * v_m m j‖ ^ 2) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hP1, hP2]
    have hsq_app : ‖(H - (E : ℂ) • 1) uN‖ ^ 2 ≤ η ^ 2 * ‖uN‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (by linarith : ‖(H - (E : ℂ) • 1) uN‖ ≤ η * ‖uN‖) 2
      simpa [mul_pow] using this
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have huN_sq : 0 < ‖uN‖ ^ 2 := sq_pos_of_pos hN_pos
    have hη_sq : 0 < η ^ 2 := sq_pos_of_pos hη
    have hM_mul := mul_le_mul_of_nonneg_left hsq_app hM_pos.le
    have hpos3 : 0 < (M : ℝ) * (η ^ 2 * ‖uN‖ ^ 2) := by positivity
    have h4 : (2 * η) ^ 2 * ((M : ℝ) * ‖uN‖ ^ 2) = 4 * ((M : ℝ) * (η ^ 2 * ‖uN‖ ^ 2)) := by ring
    linarith
  obtain ⟨m₀, -, hm₀⟩ : ∃ m₀ ∈ (Finset.univ : Finset (Fin M)),
      0 < (2 * η) ^ 2 * (∑ j : Fin q, ‖v_m m₀ j‖ ^ 2) -
        ∑ j : Fin q, ‖(floquetMatrix q p coupling θ (κ_m m₀) *ᵥ v_m m₀) j -
          (E : ℂ) * v_m m₀ j‖ ^ 2 := by
    by_contra hall
    push Not at hall
    have hle0 := Finset.sum_nonpos fun m hm => hall m hm
    linarith
  have hv_pos : 0 < ∑ j : Fin q, ‖v_m m₀ j‖ ^ 2 := by
    have hnn : 0 ≤ ∑ j : Fin q, ‖(floquetMatrix q p coupling θ (κ_m m₀) *ᵥ v_m m₀) j -
        (E : ℂ) * v_m m₀ j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2η : 0 < (2 * η) ^ 2 := by positivity
    nlinarith
  obtain ⟨j₀, hj₀⟩ := exists_eigenvalues₀_dist_le_of_approx_eigen
    (isHermitian_floquetMatrix q p coupling θ (κ_m m₀)) (v_m m₀) hv_pos E
    (r := 2 * η) (by positivity) (by linarith)
  set y : ℝ := (isHermitian_floquetMatrix q p coupling θ (κ_m m₀)).eigenvalues₀ j₀
  have hdet0 : ((y : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) -
      floquetMatrix q p coupling θ (κ_m m₀)).det = 0 := by
    rw [det_sub_eq_prod_eigenvalues₀ (isHermitian_floquetMatrix q p coupling θ (κ_m m₀)) y]
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (sub_self _)
  rw [chambers_formula q p hpq coupling θ (κ_m m₀) (y : ℂ),
    chambersQ_ofReal_eq_chambersQReal hpq] at hdet0
  have hQR : chambersQReal q p coupling y =
      2 * coupling ^ q * Real.cos (2 * Real.pi * (q : ℝ) * θ) +
        2 * Real.cos (2 * Real.pi * (q : ℝ) * κ_m m₀) := by
    have hC : ((chambersQReal q p coupling y -
        (2 * coupling ^ q * Real.cos (2 * Real.pi * (q : ℝ) * θ) +
          2 * Real.cos (2 * Real.pi * (q : ℝ) * κ_m m₀)) : ℝ) : ℂ) = 0 := by
      simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_ofNat]
      linear_combination hdet0
    have hR : chambersQReal q p coupling y -
        (2 * coupling ^ q * Real.cos (2 * Real.pi * (q : ℝ) * θ) +
          2 * Real.cos (2 * Real.pi * (q : ℝ) * κ_m m₀)) = 0 := by exact_mod_cast hC
    linarith
  have hyK : y ∈ K := by
    change |chambersQReal q p coupling y| ≤ 2 * coupling ^ q + 2
    rw [hQR]
    have h1 : |2 * coupling ^ q * Real.cos (2 * Real.pi * (q : ℝ) * θ)| ≤ 2 * coupling ^ q := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * coupling ^ q)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    have h2 : |2 * Real.cos (2 * Real.pi * (q : ℝ) * κ_m m₀)| ≤ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  refine ⟨y, hyK, ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  have : 2 * η < ε := by dsimp [η]; linarith
  linarith

/-! ## Section 3: Compactly supported approximate eigenvectors and folding into `floquetMatrix` -/

/-- Every real spectral point `E` of `almostMathieuCLM α coupling θ` admits a compactly supported
approximate eigenvector to any precision `ε > 0`. -/
private theorem exists_compact_approx_eigen {α coupling θ E ε : ℝ} (hε : 0 < ε)
    (hE : (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM α coupling θ)) :
    ∃ (L : ℕ) (u : EllTwo),
      0 < ‖u‖ ∧
      (∀ n : ℤ, (L : ℤ) < |n| → u n = 0) ∧
      ‖(almostMathieuCLM α coupling θ - (E : ℂ) • 1) u‖ ≤ ε * ‖u‖ := by
  set H := almostMathieuCLM α coupling θ
  obtain ⟨v, hv0, hv_app⟩ :=
    exists_approx_eigen_of_mem_spectrum (isSelfAdjoint_almostMathieuCLM α coupling θ) hE
      (show 0 < ε / 2 by positivity)
  have hpos2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  have hv_sum : Summable fun n : ℤ => ‖v n‖ ^ 2 := by
    simpa only [h2, Real.rpow_two] using (lp.memℓp v).summable hpos2
  let truncL (L : ℕ) : EllTwo :=
    ⟨fun n => if |n| ≤ (L : ℤ) then v n else 0, by
      refine (lp.memℓp v).mono' fun n => ?_
      split_ifs <;> simp⟩
  have htrunc_tend : Tendsto truncL atTop (𝓝 v) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hhas := Metric.tendsto_nhds.mp hv_sum.hasSum (δ ^ 2 / 2) (by positivity)
    rw [SummationFilter.unconditional_filter, Filter.eventually_atTop] at hhas
    obtain ⟨F, hF⟩ := hhas
    set B : ℕ := F.sup (fun n : ℤ => n.natAbs) + 1
    refine Filter.eventually_atTop.mpr ⟨B, fun L hL => ?_⟩
    set S_L := Finset.Icc (-(L : ℤ)) (L : ℤ)
    have hFsub : F ⊆ S_L := by
      intro n hn
      have hle : n.natAbs < B := Nat.lt_succ_of_le (Finset.le_sup (f := Int.natAbs) hn)
      simp only [S_L, Finset.mem_Icc]
      omega
    have hdist_sq : dist (truncL L) v ^ 2 ≤ ∑' n : ℤ, ‖v n‖ ^ 2 - ∑ n ∈ S_L, ‖v n‖ ^ 2 := by
      rw [dist_eq_norm]
      have hnorm_diff : ‖truncL L - v‖ ^ 2 = ∑' n : ℤ, ‖(truncL L - v) n‖ ^ 2 := by
        simpa only [h2, Real.rpow_two] using lp.norm_rpow_eq_tsum hpos2 (truncL L - v)
      rw [hnorm_diff]
      have hdiff_sum : Summable fun n : ℤ => ‖(truncL L - v) n‖ ^ 2 := by
        simpa only [h2, Real.rpow_two] using (lp.memℓp (truncL L - v)).summable hpos2
      have hpt : ∀ n : ℤ,
          ‖(truncL L - v) n‖ ^ 2 + (if n ∈ S_L then ‖v n‖ ^ 2 else 0) = ‖v n‖ ^ 2 := by
        intro n
        change ‖(if |n| ≤ (L : ℤ) then v n else 0) - v n‖ ^ 2 +
            (if n ∈ S_L then ‖v n‖ ^ 2 else 0) = ‖v n‖ ^ 2
        by_cases hn : n ∈ S_L
        · have hn' : |n| ≤ (L : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hn)
          simp only [hn, eq_true hn', ↓reduceIte, sub_self, norm_zero, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
        · have hn' : ¬(|n| ≤ (L : ℤ)) := fun h => hn (Finset.mem_Icc.mpr (abs_le.mp h))
          simp only [hn, hn', ↓reduceIte, zero_sub, norm_neg, add_zero]
      have hfin_sum : Summable fun n : ℤ => if n ∈ S_L then ‖v n‖ ^ 2 else 0 :=
        summable_of_ne_finset_zero (s := S_L) fun n hn => by simp [hn]
      have hadd := hdiff_sum.tsum_add hfin_sum
      simp_rw [hpt] at hadd
      have htsum_eq : (∑' n : ℤ, if n ∈ S_L then ‖v n‖ ^ 2 else 0) = ∑ n ∈ S_L, ‖v n‖ ^ 2 := by
        rw [tsum_eq_sum (s := S_L) fun n hn => by simp [hn]]
        exact Finset.sum_congr rfl fun n hn => by simp [hn]
      rw [htsum_eq] at hadd
      linarith
    have hclose := hF S_L hFsub
    rw [Real.dist_eq, abs_lt] at hclose
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le (by linarith)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hcont_norm : Tendsto (fun L => ‖truncL L‖) atTop (𝓝 ‖v‖) :=
    continuous_norm.continuousAt.tendsto.comp htrunc_tend
  have hcont_res : Tendsto (fun L => ‖(H - (E : ℂ) • 1) (truncL L)‖) atTop
      (𝓝 ‖(H - (E : ℂ) • 1) v‖) :=
    (continuous_norm.comp (H - (E : ℂ) • 1).continuous).continuousAt.tendsto.comp htrunc_tend
  have hcomb_tend : Tendsto (fun L => ε * ‖truncL L‖ - ‖(H - (E : ℂ) • 1) (truncL L)‖) atTop
      (𝓝 (ε * ‖v‖ - ‖(H - (E : ℂ) • 1) v‖)) :=
    (tendsto_const_nhds.mul hcont_norm).sub hcont_res
  obtain ⟨L, hL_pos, hL_app⟩ :=
    ((hcont_norm.eventually (Ioi_mem_nhds hv_pos)).and
      (hcomb_tend.eventually (Ioi_mem_nhds (a := 0) (by nlinarith)))).exists
  refine ⟨L, truncL L, hL_pos, ?_, by linarith⟩
  intro n hn
  change (if |n| ≤ (L : ℤ) then v n else 0) = 0
  simp [show ¬(|n| ≤ (L : ℤ)) by omega]

private def foldFin (q : ℕ) [NeZero q] (n : ℤ) : Fin q :=
  ⟨(n % (q : ℤ)).toNat, by
    have hq : (0 : ℤ) < (q : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hnn : 0 ≤ n % (q : ℤ) := Int.emod_nonneg n hq.ne'
    have hlt : n % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos n hq
    omega⟩

private theorem foldFin_add_one (q : ℕ) [NeZero q] (n : ℤ) :
    foldFin q (n + 1) = foldFin q n + 1 := by
  have hq : (0 : ℤ) < (q : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  ext
  simp only [foldFin, Fin.val_add, Fin.val_one']
  have h1 : 0 ≤ n % (q : ℤ) := Int.emod_nonneg n hq.ne'
  have h2 : 0 ≤ (n + 1) % (q : ℤ) := Int.emod_nonneg (n + 1) hq.ne'
  zify [h2]
  rw [Int.toNat_of_nonneg h2, Int.add_emod]
  have hcast : (((n % (q : ℤ)).toNat + 1 % q) % q : ℤ) =
      ((n % (q : ℤ)) + 1 % (q : ℤ)) % (q : ℤ) := by
    rw [Int.toNat_of_nonneg h1]
  exact hcast.symm

private theorem foldFin_sub_one (q : ℕ) [NeZero q] (n : ℤ) :
    foldFin q (n - 1) = foldFin q n - 1 := by
  have h := foldFin_add_one q (n - 1)
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

private theorem foldFin_injOn {q L : ℕ} [NeZero q] (hq : 2 * L + 3 ≤ q) :
    Set.InjOn (foldFin q) (Finset.Icc (-((L + 1 : ℕ) : ℤ)) ((L + 1 : ℕ) : ℤ) : Set ℤ) := by
  intro r₁ hr₁ r₂ hr₂ heq
  simp only [Finset.coe_Icc, Set.mem_Icc] at hr₁ hr₂
  have hqZ : (0 : ℤ) < (q : ℤ) := by omega
  have h1 : 0 ≤ r₁ % (q : ℤ) := Int.emod_nonneg r₁ hqZ.ne'
  have h2 : 0 ≤ r₂ % (q : ℤ) := Int.emod_nonneg r₂ hqZ.ne'
  have hmod : r₁ % (q : ℤ) = r₂ % (q : ℤ) := by
    have hval := congrArg Fin.val heq
    dsimp only [foldFin] at hval
    have := congrArg (Nat.cast (R := ℤ)) hval
    rwa [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at this
  have hdvd : (q : ℤ) ∣ r₁ - r₂ := Int.modEq_iff_dvd.mp hmod.symm
  have habs : |r₁ - r₂| < (q : ℤ) := by rw [abs_lt]; constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hdvd habs
  omega

/-- Folding a compactly supported approximate eigenvector of `almostMathieuCLM α coupling 0`
into `Fin q` produces an eigenvalue of `floquetMatrix q p coupling θ₀ κ₀` within
`ε + 4π |coupling| (|θ₀| + L |α - p/q|)`. -/
private theorem exists_floquet_eigenvalue_dist_le_of_compact_approx {α coupling E ε : ℝ}
    (hε : 0 ≤ ε) {L : ℕ} {u : EllTwo} (hu_pos : 0 < ‖u‖)
    (hsupp : ∀ n : ℤ, (L : ℤ) < |n| → u n = 0)
    (happ : ‖(almostMathieuCLM α coupling 0 - (E : ℂ) • 1) u‖ ≤ ε * ‖u‖)
    {q p : ℕ} [NeZero q] (hq : 2 * L + 3 ≤ q) (θ₀ κ₀ : ℝ) :
    ∃ j : Fin (Fintype.card (Fin q)),
      |(isHermitian_floquetMatrix q p coupling θ₀ κ₀).eigenvalues₀ j - E| ≤
        ε + 4 * Real.pi * |coupling| * (|θ₀| + (L : ℝ) * |α - (p : ℝ) / (q : ℝ)|) := by
  have hpos2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  -- Step 1: perturb frequency `α → p/q` and phase `0 → θ₀` on `[-L, L]`
  set δ_pot : ℝ := 4 * Real.pi * |coupling| * (|θ₀| + (L : ℝ) * |α - (p : ℝ) / (q : ℝ)|)
  have hpot_diff :
      ‖(almostMathieuCLM ((p : ℝ) / (q : ℝ)) coupling θ₀ - almostMathieuCLM α coupling 0) u‖ ≤
        δ_pot * ‖u‖ := by
    have hpt : ∀ n : ℤ,
        ‖(almostMathieuCLM ((p : ℝ) / (q : ℝ)) coupling θ₀ - almostMathieuCLM α coupling 0) u n‖ ^
            2 ≤ δ_pot ^ 2 * ‖u n‖ ^ 2 := by
      intro n
      have happly : (almostMathieuCLM ((p : ℝ) / (q : ℝ)) coupling θ₀ -
            almostMathieuCLM α coupling 0) u n =
          ((almostMathieuPotential ((p : ℝ) / (q : ℝ)) coupling θ₀ n -
            almostMathieuPotential α coupling 0 n : ℝ) : ℂ) * u n := by
        change almostMathieuCLM ((p : ℝ) / (q : ℝ)) coupling θ₀ u n -
          almostMathieuCLM α coupling 0 u n = _
        simp only [almostMathieuCLM_apply, almostMathieuPotential, Complex.ofReal_sub]
        ring
      rw [happly, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      by_cases hn : (L : ℤ) < |n|
      · rw [hsupp n hn, norm_zero]; simp
      · push Not at hn
        have hnR : |(n : ℝ)| ≤ (L : ℝ) := by exact_mod_cast hn
        have hcos : |almostMathieuPotential ((p : ℝ) / (q : ℝ)) coupling θ₀ n -
            almostMathieuPotential α coupling 0 n| ≤ δ_pot := by
          unfold almostMathieuPotential
          have hfac :
              2 * coupling * Real.cos (2 * Real.pi * (θ₀ + (n : ℝ) * ((p : ℝ) / (q : ℝ)))) -
                2 * coupling * Real.cos (2 * Real.pi * (0 + (n : ℝ) * α)) =
              2 * coupling * (Real.cos (2 * Real.pi * (θ₀ + (n : ℝ) * ((p : ℝ) / (q : ℝ)))) -
                Real.cos (2 * Real.pi * (0 + (n : ℝ) * α))) := by ring
          rw [hfac, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have hlip := Real.abs_cos_sub_cos_le
            (2 * Real.pi * (θ₀ + (n : ℝ) * ((p : ℝ) / (q : ℝ))))
            (2 * Real.pi * (0 + (n : ℝ) * α))
          have harg : 2 * Real.pi * (θ₀ + (n : ℝ) * ((p : ℝ) / (q : ℝ))) -
              2 * Real.pi * (0 + (n : ℝ) * α) =
              2 * Real.pi * (θ₀ - (n : ℝ) * (α - (p : ℝ) / (q : ℝ))) := by ring
          rw [harg, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hlip
          have htri : |θ₀ - (n : ℝ) * (α - (p : ℝ) / (q : ℝ))| ≤
              |θ₀| + (L : ℝ) * |α - (p : ℝ) / (q : ℝ)| := by
            calc |θ₀ - (n : ℝ) * (α - (p : ℝ) / (q : ℝ))|
                ≤ |θ₀| + |(n : ℝ) * (α - (p : ℝ) / (q : ℝ))| := abs_sub _ _
              _ = |θ₀| + |(n : ℝ)| * |α - (p : ℝ) / (q : ℝ)| := by rw [abs_mul]
              _ ≤ |θ₀| + (L : ℝ) * |α - (p : ℝ) / (q : ℝ)| := by gcongr
          calc 2 * |coupling| * |Real.cos _ - Real.cos _|
              ≤ 2 * |coupling| * (2 * Real.pi * (|θ₀| + (L : ℝ) * |α - (p : ℝ) / (q : ℝ)|)) :=
                mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left htri
                  (by positivity))) (by positivity)
            _ = δ_pot := by dsimp only [δ_pot]; ring
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) hcos 2) (sq_nonneg _)
    have hsq : ‖(almostMathieuCLM ((p : ℝ) / (q : ℝ)) coupling θ₀ -
          almostMathieuCLM α coupling 0) u‖ ^ 2 ≤ (δ_pot * ‖u‖) ^ 2 := by
      have hnorm1 : ‖(almostMathieuCLM ((p : ℝ) / (q : ℝ)) coupling θ₀ -
            almostMathieuCLM α coupling 0) u‖ ^ 2 =
          ∑' n : ℤ, ‖(almostMathieuCLM ((p : ℝ) / (q : ℝ)) coupling θ₀ -
            almostMathieuCLM α coupling 0) u n‖ ^ 2 := by
        simpa only [h2, Real.rpow_two] using lp.norm_rpow_eq_tsum hpos2 _
      have hnorm2 : ‖u‖ ^ 2 = ∑' n : ℤ, ‖u n‖ ^ 2 := by
        simpa only [h2, Real.rpow_two] using lp.norm_rpow_eq_tsum hpos2 u
      have hu_sum : Summable fun n : ℤ => ‖u n‖ ^ 2 := by
        simpa only [h2, Real.rpow_two] using (lp.memℓp u).summable hpos2
      rw [hnorm1, mul_pow, hnorm2, ← tsum_mul_left]
      exact Summable.tsum_le_tsum hpt
        (by simpa only [h2, Real.rpow_two] using (lp.memℓp _).summable hpos2)
        (hu_sum.mul_left _)
    exact le_of_sq_le_sq hsq (by positivity)
  set Hq := almostMathieuCLM ((p : ℝ) / (q : ℝ)) coupling θ₀
  have hHq_app : ‖(Hq - (E : ℂ) • 1) u‖ ≤ (ε + δ_pot) * ‖u‖ := by
    have hsplit : (Hq - (E : ℂ) • 1) u =
        (Hq - almostMathieuCLM α coupling 0) u +
          (almostMathieuCLM α coupling 0 - (E : ℂ) • 1) u := by
      simp [sub_apply]
    rw [hsplit]
    calc ‖(Hq - almostMathieuCLM α coupling 0) u +
            (almostMathieuCLM α coupling 0 - (E : ℂ) • 1) u‖
        ≤ ‖(Hq - almostMathieuCLM α coupling 0) u‖ +
            ‖(almostMathieuCLM α coupling 0 - (E : ℂ) • 1) u‖ := norm_add_le _ _
      _ ≤ δ_pot * ‖u‖ + ε * ‖u‖ := add_le_add hpot_diff happ
      _ = (ε + δ_pot) * ‖u‖ := by ring
  -- Step 2: fold `u` (supported on `[-L, L]`) into `Fin q` via `foldFin q` with gauge `phaseExp`
  set I1 : Finset ℤ := Finset.Icc (-((L + 1 : ℕ) : ℤ)) ((L + 1 : ℕ) : ℤ)
  have hinj : Set.InjOn (foldFin q) (I1 : Set ℤ) := foldFin_injOn hq
  let w : Fin q → ℂ := fun j =>
    ∑ r ∈ I1, if foldFin q r = j then phaseExp (-((r : ℝ) * κ₀)) * u r else 0
  have hw_at : ∀ r ∈ I1, w (foldFin q r) = phaseExp (-((r : ℝ) * κ₀)) * u r := fun r hr => by
    dsimp only [w]
    rw [Finset.sum_eq_single r]
    · simp
    · intro r' hr' hne
      have hne' : foldFin q r' ≠ foldFin q r := fun h => hne (hinj hr' hr h)
      simp [hne']
    · intro h; exact absurd hr h
  have hw_outside : ∀ j : Fin q, j ∉ I1.image (foldFin q) → w j = 0 := fun j hj => by
    dsimp only [w]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hne : foldFin q r ≠ j := fun h => hj (Finset.mem_image.mpr ⟨r, hr, h⟩)
    simp [hne]
  have hw_zero_bdy : ∀ r : ℤ, (L : ℤ) < |r| → w (foldFin q r) = 0 → True := fun _ _ _ => trivial
  have hnorm_w : ∑ j : Fin q, ‖w j‖ ^ 2 = ‖u‖ ^ 2 := by
    have hu_norm : ‖u‖ ^ 2 = ∑' n : ℤ, ‖u n‖ ^ 2 := by
      simpa only [h2, Real.rpow_two] using lp.norm_rpow_eq_tsum hpos2 u
    rw [hu_norm, tsum_eq_sum (s := I1) fun n hn => by
      simp only [I1, Finset.mem_Icc, not_and_or, not_le] at hn
      have hbig : (L : ℤ) < |n| := by
        rcases hn with h | h <;>
          [rw [abs_of_neg (by omega)]; rw [abs_of_pos (by omega)]] <;> omega
      rw [hsupp n hbig, norm_zero, zero_pow two_ne_zero]]
    rw [← Finset.sum_subset (Finset.subset_univ (I1.image (foldFin q))) fun j _ hj => by
      rw [hw_outside j hj, norm_zero, zero_pow two_ne_zero]]
    rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [hw_at r hr, norm_mul, norm_phaseExp, one_mul]
  -- Compute `(floquetMatrix *ᵥ w) j - E * w j` on `I1.image (foldFin q)` and outside
  have hexp_p : Complex.exp (2 * Real.pi * I * (κ₀ : ℂ)) = phaseExp κ₀ := by
    unfold phaseExp; congr 1; push_cast; ring
  have hexp_m : Complex.exp (-(2 * Real.pi * I * (κ₀ : ℂ))) = phaseExp (-κ₀) := by
    unfold phaseExp; congr 1; push_cast; ring
  have hcos_fold : ∀ r : ℤ,
      Real.cos (2 * Real.pi * (θ₀ + ((foldFin q r : ℕ) : ℝ) * (p : ℝ) / (q : ℝ))) =
        Real.cos (2 * Real.pi * (θ₀ + (r : ℝ) * ((p : ℝ) / (q : ℝ)))) := fun r => by
    have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    have hnn : 0 ≤ r % (q : ℤ) := Int.emod_nonneg r hqZ.ne'
    have hdiv : r = (q : ℤ) * (r / (q : ℤ)) + (r % (q : ℤ)) := (Int.mul_ediv_add_emod r q).symm
    have hmod : ((foldFin q r : ℕ) : ℤ) = r % (q : ℤ) := Int.toNat_of_nonneg hnn
    have hdiff : (r : ℝ) = (q : ℝ) * ((r / (q : ℤ) : ℤ) : ℝ) + ((foldFin q r : ℕ) : ℝ) := by
      exact_mod_cast (hmod ▸ hdiv)
    have harg : 2 * Real.pi * (θ₀ + (r : ℝ) * ((p : ℝ) / (q : ℝ))) =
        2 * Real.pi * (θ₀ + ((foldFin q r : ℕ) : ℝ) * (p : ℝ) / (q : ℝ)) +
          (((r / (q : ℤ)) * (p : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hdiff]; push_cast; field_simp [hqR]; ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  have hres_at : ∀ r ∈ I1,
      (floquetMatrix q p coupling θ₀ κ₀ *ᵥ w) (foldFin q r) - (E : ℂ) * w (foldFin q r) =
        phaseExp (-((r : ℝ) * κ₀)) * (Hq - (E : ℂ) • 1) u r := fun r hr => by
    simp only [Matrix.mulVec, dotProduct, floquetMatrix, Matrix.of_apply, add_mul,
      Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hexp_p, hexp_m, hcos_fold]
    rw [← foldFin_add_one, ← foldFin_sub_one]
    have hw0 : w (foldFin q r) = phaseExp (-((r : ℝ) * κ₀)) * u r := hw_at r hr
    have hwp : w (foldFin q (r + 1)) = phaseExp (-(((r + 1 : ℤ) : ℝ) * κ₀)) * u (r + 1) := by
      by_cases hrp : r + 1 ∈ I1
      · exact hw_at (r + 1) hrp
      · simp only [I1, Finset.mem_Icc] at hr hrp
        have hr_eq : r = ((L + 1 : ℕ) : ℤ) := by omega
        have hu0 : u (r + 1) = 0 := hsupp (r + 1) (by rw [hr_eq, abs_of_pos (by omega)]; omega)
        have hnot_img : foldFin q (r + 1) ∉ I1.image (foldFin q) ∨
            (∃ r' ∈ I1, foldFin q r' = foldFin q (r + 1) ∧ u r' = 0) := by
          by_cases hmem : foldFin q (r + 1) ∈ I1.image (foldFin q)
          · right
            obtain ⟨r', hr', hfr'⟩ := Finset.mem_image.mp hmem
            refine ⟨r', hr', hfr', ?_⟩
            -- If `r' ≡ r + 1 (mod q)` with `|r'| ≤ L + 1` and `r = L + 1`, then `r' = -(L + 1)`
            have hqZ : (0 : ℤ) < (q : ℤ) := by omega
            have h1 : 0 ≤ r' % (q : ℤ) := Int.emod_nonneg r' hqZ.ne'
            have h2 : 0 ≤ (r + 1) % (q : ℤ) := Int.emod_nonneg (r + 1) hqZ.ne'
            have hmod : r' % (q : ℤ) = (r + 1) % (q : ℤ) := by
              have hval := congrArg Fin.val hfr'
              dsimp only [foldFin] at hval
              have := congrArg (Nat.cast (R := ℤ)) hval
              rwa [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at this
            have hdvd : (q : ℤ) ∣ (r + 1) - r' := Int.modEq_iff_dvd.mp hmod
            simp only [I1, Finset.mem_Icc] at hr'
            have hpos_diff : 0 < (r + 1) - r' := by omega
            have hge_q : (q : ℤ) ≤ (r + 1) - r' := Int.le_of_dvd hpos_diff hdvd
            have hr'_eq : r' = -((L + 1 : ℕ) : ℤ) := by omega
            exact hsupp r' (by rw [hr'_eq, abs_of_neg (by omega)]; omega)
          · exact Or.inl hmem
        rw [hu0, mul_zero]
        rcases hnot_img with hnot | ⟨r', hr', hfr', hur'⟩
        · exact hw_outside _ hnot
        · rw [← hfr', hw_at r' hr', hur', mul_zero]
    have hwm : w (foldFin q (r - 1)) = phaseExp (-(((r - 1 : ℤ) : ℝ) * κ₀)) * u (r - 1) := by
      by_cases hrm : r - 1 ∈ I1
      · exact hw_at (r - 1) hrm
      · simp only [I1, Finset.mem_Icc] at hr hrm
        have hr_eq : r = -((L + 1 : ℕ) : ℤ) := by omega
        have hu0 : u (r - 1) = 0 := hsupp (r - 1) (by rw [hr_eq, abs_of_neg (by omega)]; omega)
        have hnot_img : foldFin q (r - 1) ∉ I1.image (foldFin q) ∨
            (∃ r' ∈ I1, foldFin q r' = foldFin q (r - 1) ∧ u r' = 0) := by
          by_cases hmem : foldFin q (r - 1) ∈ I1.image (foldFin q)
          · right
            obtain ⟨r', hr', hfr'⟩ := Finset.mem_image.mp hmem
            refine ⟨r', hr', hfr', ?_⟩
            have hqZ : (0 : ℤ) < (q : ℤ) := by omega
            have h1 : 0 ≤ r' % (q : ℤ) := Int.emod_nonneg r' hqZ.ne'
            have h2 : 0 ≤ (r - 1) % (q : ℤ) := Int.emod_nonneg (r - 1) hqZ.ne'
            have hmod : r' % (q : ℤ) = (r - 1) % (q : ℤ) := by
              have hval := congrArg Fin.val hfr'
              dsimp only [foldFin] at hval
              have := congrArg (Nat.cast (R := ℤ)) hval
              rwa [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at this
            have hdvd : (q : ℤ) ∣ r' - (r - 1) := Int.modEq_iff_dvd.mp hmod.symm
            simp only [I1, Finset.mem_Icc] at hr'
            have hpos_diff : 0 < r' - (r - 1) := by omega
            have hge_q : (q : ℤ) ≤ r' - (r - 1) := Int.le_of_dvd hpos_diff hdvd
            have hr'_eq : r' = ((L + 1 : ℕ) : ℤ) := by omega
            exact hsupp r' (by rw [hr'_eq, abs_of_pos (by omega)]; omega)
          · exact Or.inl hmem
        rw [hu0, mul_zero]
        rcases hnot_img with hnot | ⟨r', hr', hfr', hur'⟩
        · exact hw_outside _ hnot
        · rw [← hfr', hw_at r' hr', hur', mul_zero]
    rw [hw0, hwp, hwm]
    have hp_e : phaseExp κ₀ * phaseExp (-(((r + 1 : ℤ) : ℝ) * κ₀)) =
        phaseExp (-((r : ℝ) * κ₀)) := by
      rw [← phaseExp_add]; congr 1; push_cast; ring
    have hm_e : phaseExp (-κ₀) * phaseExp (-(((r - 1 : ℤ) : ℝ) * κ₀)) =
        phaseExp (-((r : ℝ) * κ₀)) := by
      rw [← phaseExp_add]; congr 1; push_cast; ring
    change _ = phaseExp (-((r : ℝ) * κ₀)) * (Hq u r - (E : ℂ) * u r)
    simp only [Hq, almostMathieuCLM_apply]
    linear_combination u (r + 1) * hp_e + u (r - 1) * hm_e
  have hres_outside : ∀ j : Fin q, j ∉ I1.image (foldFin q) →
      (floquetMatrix q p coupling θ₀ κ₀ *ᵥ w) j - (E : ℂ) * w j = 0 := fun j hj => by
    simp only [Matrix.mulVec, dotProduct, floquetMatrix, Matrix.of_apply, add_mul,
      Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have hw0 : w j = 0 := hw_outside j hj
    have hw_shift_zero : ∀ s : Fin q, (s = j + 1 ∨ s = j - 1) → w s = 0 := fun s hs => by
      by_cases hsI : s ∈ I1.image (foldFin q)
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hsI
        rw [hw_at r hr]
        by_cases hrl : (L : ℤ) < |r|
        · rw [hsupp r hrl, mul_zero]
        · push Not at hrl
          exfalso
          simp only [I1, Finset.mem_Icc] at hr
          rcases hs with h1 | h2
          · have : j = foldFin q (r - 1) := by rw [foldFin_sub_one, h1, add_sub_cancel_right]
            apply hj
            exact Finset.mem_image.mpr ⟨r - 1, Finset.mem_Icc.mpr (by
              have := abs_le.mp hrl; constructor <;> omega), this.symm⟩
          · have : j = foldFin q (r + 1) := by rw [foldFin_add_one, h2, sub_add_cancel]
            apply hj
            exact Finset.mem_image.mpr ⟨r + 1, Finset.mem_Icc.mpr (by
              have := abs_le.mp hrl; constructor <;> omega), this.symm⟩
      · exact hw_outside s hsI
    rw [hw0, hw_shift_zero (j + 1) (Or.inl rfl), hw_shift_zero (j - 1) (Or.inr rfl)]
    ring
  have hnorm_res : ∑ j : Fin q,
      ‖(floquetMatrix q p coupling θ₀ κ₀ *ᵥ w) j - (E : ℂ) * w j‖ ^ 2 =
      ‖(Hq - (E : ℂ) • 1) u‖ ^ 2 := by
    have hHq_norm : ‖(Hq - (E : ℂ) • 1) u‖ ^ 2 = ∑' n : ℤ, ‖(Hq - (E : ℂ) • 1) u n‖ ^ 2 := by
      simpa only [h2, Real.rpow_two] using lp.norm_rpow_eq_tsum hpos2 _
    rw [hHq_norm, tsum_eq_sum (s := I1) fun n hn => by
      simp only [I1, Finset.mem_Icc, not_and_or, not_le] at hn
      have hfar : ∀ d : ℤ, |d| ≤ 1 → (L : ℤ) < |n + d| := fun d hd => by
        have := abs_le.mp hd
        rcases hn with h | h <;>
          [rw [abs_of_neg (by omega)]; rw [abs_of_pos (by omega)]] <;> omega
      have h0 : (Hq - (E : ℂ) • 1) u n = 0 := by
        change Hq u n - (E : ℂ) * u n = 0
        simp only [Hq, almostMathieuCLM_apply]
        rw [hsupp (n + 1) (hfar 1 (by norm_num)),
          hsupp (n - 1) (by simpa [sub_eq_add_neg] using hfar (-1) (by norm_num)),
          hsupp n (by simpa using hfar 0 (by norm_num))]
        ring
      rw [h0, norm_zero, zero_pow two_ne_zero]]
    rw [← Finset.sum_subset (Finset.subset_univ (I1.image (foldFin q))) fun j _ hj => by
      rw [hres_outside j hj, norm_zero, zero_pow two_ne_zero]]
    rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [hres_at r hr, norm_mul, norm_phaseExp, one_mul]
  refine exists_eigenvalues₀_dist_le_of_approx_eigen
    (isHermitian_floquetMatrix q p coupling θ₀ κ₀) w
    (by rw [hnorm_w]; exact sq_pos_of_pos hu_pos) E (by positivity) ?_
  rw [hnorm_res, hnorm_w]
  have := pow_le_pow_left₀ (norm_nonneg _) hHq_app 2
  simpa [mul_pow] using this

/-! ## Section 4: Sharp CEY Cantor Spectrum and Full Exponential-Liouville Ten Martini Theorem -/

/-- Adding an integer to the frequency leaves `almostMathieuCLM` unchanged. -/
public theorem almostMathieuCLM_freq_add_int (α : ℝ) (k : ℤ) (coupling θ : ℝ) :
    almostMathieuCLM (α + (k : ℝ)) coupling θ = almostMathieuCLM α coupling θ := by
  ext u n
  simp only [almostMathieuCLM_apply]
  congr 1; congr 1; congr 1
  have harg : 2 * Real.pi * (θ + (n : ℝ) * (α + (k : ℝ))) =
      2 * Real.pi * (θ + (n : ℝ) * α) + ((n * k : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [harg, Real.cos_add_int_mul_two_pi]

private theorem cey_rhs_le_inv_four_pow {coupling : ℝ} (hc : 0 < coupling) {q : ℕ} (hq3 : 3 ≤ q) :
    coupling ^ ((q - 1) / 2) / (4 + 4 * coupling) ^ (q - 2) ≤ (4 : ℝ)⁻¹ ^ (q - 2) := by
  have hden_pos : 0 < (4 + 4 * coupling) ^ (q - 2) := by positivity
  rw [div_le_iff₀ hden_pos, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  have hfac : (4 + 4 * coupling) ^ (q - 2) = (1 + coupling) ^ (q - 2) * 4 ^ (q - 2) := by
    rw [← mul_pow]; congr 1; ring
  rw [hfac]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _)
  have h1 : coupling ≤ 1 + coupling := by linarith
  have h2 : (1 : ℝ) ≤ 1 + coupling := by linarith
  have hexp : (q - 1) / 2 ≤ q - 2 := by omega
  calc coupling ^ ((q - 1) / 2)
      ≤ (1 + coupling) ^ ((q - 1) / 2) := pow_le_pow_left₀ hc.le h1 _
    _ ≤ (1 + coupling) ^ (q - 2) := pow_le_pow_right₀ h2 hexp

/-- **Sharp Choi–Elliott–Yui total disconnectedness (positive coupling `coupling > 0`):**
if `α` is irrational and admits arbitrarily large coprime rational approximations `p / q` with
`(10 + 8π coupling) √|α - p/q| < coupling ^ ((q - 1)/2) / (4 + 4 coupling) ^ (q - 2)`,
then `spectrum ℂ (almostMathieuCLM α coupling θ)` is totally disconnected. -/
public theorem isTotallyDisconnected_spectrum_of_cey_approx_pos {α coupling : ℝ}
    (hα : Irrational α) (hc : 0 < coupling) (θ : ℝ)
    (happrox : ∀ N : ℕ, ∃ (p : ℤ) (q : ℕ), N ≤ q ∧ IsCoprime p (q : ℤ) ∧
      (10 + 8 * Real.pi * coupling) * Real.sqrt |α - (p : ℝ) / (q : ℝ)| <
        coupling ^ ((q - 1) / 2) / (4 + 4 * coupling) ^ (q - 2)) :
    IsTotallyDisconnected (spectrum ℂ (almostMathieuCLM α coupling θ)) := by
  -- Reduce to `α₀ = Int.fract α ∈ (0, 1)` and phase `0`
  set α₀ : ℝ := Int.fract α
  have hα_eq : α = α₀ + (⌊α⌋ : ℝ) := by dsimp only [α₀]; linarith [Int.fract_add_floor α]
  have hα₀_irr : Irrational α₀ := by
    rintro ⟨r, hr⟩
    exact hα ⟨r + (⌊α⌋ : ℚ), by push_cast; linarith⟩
  have hα₀_pos : 0 < α₀ := by
    have hnn : 0 ≤ α₀ := Int.fract_nonneg α
    have hne : α₀ ≠ 0 := by simpa using hα₀_irr.ne_rat 0
    exact lt_of_le_of_ne hnn hne.symm
  have hα₀_lt1 : α₀ < 1 := Int.fract_lt_one α
  have hspec_eq : spectrum ℂ (almostMathieuCLM α coupling θ) =
      spectrum ℂ (almostMathieuCLM α₀ coupling 0) := by
    rw [hα_eq, almostMathieuCLM_freq_add_int,
      spectrum_almostMathieuCLM_eq_of_irrational hα₀_irr _ θ 0]
  rw [hspec_eq]
  refine isTotallyDisconnected_of_dense_real_compl
    (fun _ hz => (isSelfAdjoint_almostMathieuCLM α₀ coupling 0).im_eq_zero_of_mem_spectrum hz) ?_
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨x₀, hx₀⟩ := hUne
  obtain ⟨ρ, hρ_pos, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  set u : ℝ := x₀ - ρ
  set v : ℝ := x₀ + ρ
  have huv : u < v := by dsimp [u, v]; linarith
  have hIoo_sub : Set.Ioo u v ⊆ U := fun y hy => by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    rcases hy with ⟨hy1, hy2⟩
    dsimp [u, v] at hy1 hy2
    constructor <;> linarith
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  have hall_in : ∀ E ∈ Set.Ioo u v, (E : ℂ) ∈ spectrum ℂ (almostMathieuCLM α₀ coupling 0) := by
    intro E hE
    by_contra hnot
    have hmem : E ∈ U ∩ {E : ℝ | (E : ℂ) ∉ spectrum ℂ (almostMathieuCLM α₀ coupling 0)} :=
      ⟨hIoo_sub hE, hnot⟩
    rw [hdisj] at hmem
    exact hmem
  -- Pick 3 separated energies `E₁ < E₂ < E₃` in `(u, v)` and compactly supported approximate
  -- eigenvectors `u₁, u₂, u₃`
  set η : ℝ := (v - u) / 4
  have hη : 0 < η := by positivity
  have hη_eq : 4 * η = v - u := by dsimp only [η]; ring
  set E₁ : ℝ := u + η
  set E₂ : ℝ := u + 2 * η
  set E₃ : ℝ := u + 3 * η
  obtain ⟨L₁, u₁, hu₁_pos, hu₁_supp, hu₁_app⟩ :=
    exists_compact_approx_eigen (show 0 < η / 4 by positivity)
      (hall_in E₁ ⟨by dsimp [E₁]; linarith, by dsimp [E₁]; linarith⟩)
  obtain ⟨L₂, u₂, hu₂_pos, hu₂_supp, hu₂_app⟩ :=
    exists_compact_approx_eigen (show 0 < η / 4 by positivity)
      (hall_in E₂ ⟨by dsimp [E₂]; linarith, by dsimp [E₂]; linarith⟩)
  obtain ⟨L₃, u₃, hu₃_pos, hu₃_supp, hu₃_app⟩ :=
    exists_compact_approx_eigen (show 0 < η / 4 by positivity)
      (hall_in E₃ ⟨by dsimp [E₃]; linarith, by dsimp [E₃]; linarith⟩)
  set L : ℕ := max L₁ (max L₂ L₃)
  have hL1 : L₁ ≤ L := le_max_left _ _
  have hL2 : L₂ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hL3 : L₃ ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  -- Choose `N` large enough so `q ≥ N` ensures:
  -- (a) `q ≥ max 3 (2 * L + 3)`, (b) `|α₀ - p'/q| < min α₀ (1 - α₀)`,
  -- (c) `4π coupling * (1/(2q) + L * |α₀ - p'/q|) < η / 4`.
  set τ : ℝ := min (min α₀ (1 - α₀)) (η / (32 * Real.pi * coupling * ((L : ℝ) + 1)))
  have hτ_pos : 0 < τ := by
    have h1 : 0 < min α₀ (1 - α₀) := lt_min hα₀_pos (by linarith)
    have h2 : 0 < η / (32 * Real.pi * coupling * ((L : ℝ) + 1)) := by positivity
    exact lt_min h1 h2
  have htend : Tendsto (fun q : ℕ => ((4 : ℝ)⁻¹ ^ (q - 2)) ^ 2) atTop (𝓝 0) := by
    have h4 : Tendsto (fun n : ℕ => ((4 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hshift : Tendsto (fun q : ℕ => ((4 : ℝ)⁻¹) ^ (q - 2)) atTop (𝓝 0) :=
      h4.comp (tendsto_atTop_mono (fun q => le_rfl) (tendsto_sub_atTop_nat 2))
    simpa using hshift.pow 2
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htend τ hτ_pos)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (16 * Real.pi * coupling / η)
  set N : ℕ := max (max 3 (2 * L + 3)) (max N₁ N₂)
  obtain ⟨p_raw, q, hqN, hcop_raw, hcey_raw⟩ := happrox N
  have hq3 : 3 ≤ q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hqN
  have hq2 : 2 ≤ q := by omega
  have hqL : 2 * L + 3 ≤ q := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hqN
  have hqN1 : N₁ ≤ q := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hqN
  have hqN2 : N₂ ≤ q := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hqN
  have : NeZero q := ⟨by omega⟩
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  -- Shift numerator `p_int := p_raw - ⌊α⌋ * q` to approximate `α₀`
  set p_int : ℤ := p_raw - ⌊α⌋ * (q : ℤ)
  have hdiff_eq : α - (p_raw : ℝ) / (q : ℝ) = α₀ - (p_int : ℝ) / (q : ℝ) := by
    rw [hα_eq]
    dsimp only [p_int]
    push_cast; field_simp [hqR_pos.ne']; ring
  rw [hdiff_eq] at hcey_raw
  have hcop_int : IsCoprime p_int (q : ℤ) := by
    obtain ⟨a, b, hab⟩ := hcop_raw
    refine ⟨a, b + a * ⌊α⌋, ?_⟩
    dsimp only [p_int]; linear_combination hab
  -- Bound `|α₀ - p_int / q| < τ` using `cey_rhs_le_inv_four_pow`
  have hdist_lt_τ : |α₀ - (p_int : ℝ) / (q : ℝ)| < τ := by
    have hsqrt_lt : Real.sqrt |α₀ - (p_int : ℝ) / (q : ℝ)| < (4 : ℝ)⁻¹ ^ (q - 2) := by
      have h10 : (1 : ℝ) ≤ 10 + 8 * Real.pi * coupling := by
        have : 0 < 8 * Real.pi * coupling := by positivity
        linarith
      have h1 : Real.sqrt |α₀ - (p_int : ℝ) / (q : ℝ)| ≤
          (10 + 8 * Real.pi * coupling) * Real.sqrt |α₀ - (p_int : ℝ) / (q : ℝ)| :=
        le_mul_of_one_le_left (Real.sqrt_nonneg _) h10
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le hcey_raw (cey_rhs_le_inv_four_pow hc hq3))
    have hsq := pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) two_ne_zero
    rw [Real.sq_sqrt (abs_nonneg _)] at hsq
    have hN1_bd := hN₁ q hqN1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN1_bd
    exact hsq.trans hN1_bd
  -- Since `|α₀ - p_int / q| < min α₀ (1 - α₀)`, we have `0 < p_int`, so `p_int = (p : ℕ)`
  have hp_pos : 0 < p_int := by
    have hlt_α₀ : |α₀ - (p_int : ℝ) / (q : ℝ)| < α₀ :=
      lt_of_lt_of_le hdist_lt_τ ((min_le_left _ _).trans (min_le_left _ _))
    have hpos_div : (0 : ℝ) < (p_int : ℝ) / (q : ℝ) := by
      have := (abs_lt.mp hlt_α₀).2; linarith
    have hpR : (0 : ℝ) < (p_int : ℝ) := (div_pos_iff_of_pos_right hqR_pos).mp hpos_div
    exact_mod_cast hpR
  set p : ℕ := p_int.toNat
  have hp_cast : (p : ℤ) = p_int := Int.toNat_of_nonneg hp_pos.le
  have hp_castR : (p : ℝ) = (p_int : ℝ) := by exact_mod_cast hp_cast
  have hpq : p.Coprime q := Nat.isCoprime_iff_coprime.mp (hp_cast.symm ▸ hcop_int)
  rw [← hp_castR] at hcey_raw hdist_lt_τ
  -- Fold `u₁, u₂, u₃` into `H_*` to obtain 3 distinct eigenvalues of `H_*` in `(u, v)`
  have htheta_le : |ceyTheta q| ≤ 1 / (2 * (q : ℝ)) := by
    unfold ceyTheta
    split_ifs
    · rw [abs_zero]; positivity
    · rw [abs_of_pos (by positivity)]
  have herr_lt : ∀ Li : ℕ, Li ≤ L →
      4 * Real.pi * |coupling| * (|ceyTheta q| + (Li : ℝ) * |α₀ - (p : ℝ) / (q : ℝ)|) < η / 4 := by
    intro Li hLi
    rw [abs_of_pos hc]
    have hterm1 : 4 * Real.pi * coupling * |ceyTheta q| < η / 8 := by
      have hq_gt : 16 * Real.pi * coupling / η < (q : ℝ) :=
        lt_of_lt_of_le hN₂ (by exact_mod_cast hqN2)
      have h1 : 4 * Real.pi * coupling * |ceyTheta q| ≤ 2 * Real.pi * coupling / (q : ℝ) := by
        calc 4 * Real.pi * coupling * |ceyTheta q|
            ≤ 4 * Real.pi * coupling * (1 / (2 * (q : ℝ))) :=
              mul_le_mul_of_nonneg_left htheta_le (by positivity)
          _ = 2 * Real.pi * coupling / (q : ℝ) := by field_simp [hqR_pos.ne']; ring
      have h2 : 2 * Real.pi * coupling / (q : ℝ) < η / 8 := by
        rw [div_lt_iff₀ hqR_pos]
        have h3 := (div_lt_iff₀ hη).mp hq_gt
        linarith
      exact h1.trans_lt h2
    have hterm2 : 4 * Real.pi * coupling * ((Li : ℝ) * |α₀ - (p : ℝ) / (q : ℝ)|) < η / 8 := by
      have hdist2 : |α₀ - (p : ℝ) / (q : ℝ)| < η / (32 * Real.pi * coupling * ((L : ℝ) + 1)) :=
        lt_of_lt_of_le hdist_lt_τ (min_le_right _ _)
      have hLiR : (Li : ℝ) ≤ (L : ℝ) + 1 := by
        have : (Li : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLi
        linarith
      calc 4 * Real.pi * coupling * ((Li : ℝ) * |α₀ - (p : ℝ) / (q : ℝ)|)
          ≤ 4 * Real.pi * coupling * (((L : ℝ) + 1) * |α₀ - (p : ℝ) / (q : ℝ)|) := by
            gcongr
        _ < 4 * Real.pi * coupling * (((L : ℝ) + 1) *
              (η / (32 * Real.pi * coupling * ((L : ℝ) + 1)))) := by
            gcongr
        _ = η / 8 := by
            have hL1p : (0 : ℝ) < (L : ℝ) + 1 := by positivity
            field_simp [hL1p.ne', Real.pi_ne_zero, hc.ne']; ring
    linarith
  obtain ⟨j₁, hj₁⟩ := exists_floquet_eigenvalue_dist_le_of_compact_approx (by positivity)
    hu₁_pos hu₁_supp hu₁_app (q := q) (p := p) (by omega) (ceyTheta q) (ceyKappa q)
  obtain ⟨j₂, hj₂⟩ := exists_floquet_eigenvalue_dist_le_of_compact_approx (by positivity)
    hu₂_pos hu₂_supp hu₂_app (q := q) (p := p) (by omega) (ceyTheta q) (ceyKappa q)
  obtain ⟨j₃, hj₃⟩ := exists_floquet_eigenvalue_dist_le_of_compact_approx (by positivity)
    hu₃_pos hu₃_supp hu₃_app (q := q) (p := p) (by omega) (ceyTheta q) (ceyKappa q)
  set hH₀ := isHermitian_floquetMatrix q p coupling (ceyTheta q) (ceyKappa q)
  have hd1 : |hH₀.eigenvalues₀ j₁ - E₁| < η / 2 :=
    lt_of_le_of_lt hj₁ (by linarith [herr_lt L₁ hL1])
  have hd2 : |hH₀.eigenvalues₀ j₂ - E₂| < η / 2 :=
    lt_of_le_of_lt hj₂ (by linarith [herr_lt L₂ hL2])
  have hd3 : |hH₀.eigenvalues₀ j₃ - E₃| < η / 2 :=
    lt_of_le_of_lt hj₃ (by linarith [herr_lt L₃ hL3])
  have hord12 : hH₀.eigenvalues₀ j₁ < hH₀.eigenvalues₀ j₂ := by
    have a1 := (abs_lt.mp hd1).2; have a2 := (abs_lt.mp hd2).1; dsimp [E₁, E₂] at a1 a2; linarith
  have hord23 : hH₀.eigenvalues₀ j₂ < hH₀.eigenvalues₀ j₃ := by
    have a2 := (abs_lt.mp hd2).2; have a3 := (abs_lt.mp hd3).1; dsimp [E₂, E₃] at a2 a3; linarith
  have hanti := hH₀.eigenvalues₀_antitone
  have hij32 : j₃ < j₂ := by
    by_contra hle; push Not at hle; linarith [hanti hle]
  have hij21 : j₂ < j₁ := by
    by_contra hle; push Not at hle; linarith [hanti hle]
  have hlo : u < hH₀.eigenvalues₀ j₁ := by
    have a1 := (abs_lt.mp hd1).1; dsimp [E₁] at a1; linarith
  have hhi : hH₀.eigenvalues₀ j₃ < v := by
    have a3 := (abs_lt.mp hd3).2; dsimp [E₃] at a3; linarith
  -- Extract midpoint `m ∈ (u, v)` of a full open CEY gap and contradict `1/2`-Hölder continuity
  obtain ⟨m, hm_Ioo, hm_gap⟩ :=
    exists_mid_gap_of_three_cey_eigenvalues hq2 hpq hc hij32 hij21 hlo hhi
  have hm_spec : (m : ℂ) ∈ spectrum ℂ (almostMathieuCLM α₀ coupling 0) := hall_in m hm_Ioo
  obtain ⟨θ', w, hw_spec, hw_dist⟩ :=
    exists_phase_mem_spectrum_dist_le_holder α₀ ((p : ℝ) / (q : ℝ)) coupling 0 hm_spec
  have hw_im : w.im = 0 :=
    (isSelfAdjoint_almostMathieuCLM ((p : ℝ) / (q : ℝ)) coupling θ').im_eq_zero_of_mem_spectrum
      hw_spec
  have hw_eq : w = (w.re : ℂ) := Complex.ext rfl (by simpa using hw_im)
  have hw_distR : |w.re - m| < coupling ^ ((q - 1) / 2) / (4 + 4 * coupling) ^ (q - 2) := by
    have h1 : dist w (m : ℂ) = |w.re - m| := by
      conv_lhs => rw [hw_eq]
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [h1, abs_of_pos hc] at hw_dist
    exact lt_of_le_of_lt hw_dist hcey_raw
  have hgt := hm_gap w.re hw_distR
  have hle := abs_chambersQReal_le_of_mem_spectrum hq2 hpq hc θ' w.re (hw_eq ▸ hw_spec)
  linarith

private theorem isTotallyDisconnected_smul {S : Set ℂ} (hS : IsTotallyDisconnected S)
    {c : ℂ} (hc : c ≠ 0) : IsTotallyDisconnected (c • S) := by
  intro C hC hCconn z₁ hz₁ z₂ hz₂
  let f : ℂ → ℂ := fun z => c⁻¹ * z
  have hf_cont : Continuous f := continuous_const.mul continuous_id
  have hpre_sub : f '' C ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, rfl⟩ := Set.mem_smul_set.mp (hC hz)
    simpa [f, smul_eq_mul, inv_mul_cancel_left₀ hc] using hw
  have hpre_conn : IsPreconnected (f '' C) := hCconn.image f hf_cont.continuousOn
  have heq := hS (f '' C) hpre_sub hpre_conn ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
  dsimp only [f] at heq
  exact mul_left_cancel₀ (inv_ne_zero hc) heq

/-- **Sharp Choi–Elliott–Yui total disconnectedness (all nonzero couplings `coupling ≠ 0`):**
setting `μ = min |coupling| |coupling|⁻¹ ∈ (0, 1]`, if `α` is irrational and admits arbitrarily
large coprime rational approximations `p / q` with
`(10 + 8π μ) √|α - p/q| < μ ^ ((q - 1)/2) / (4 + 4 μ) ^ (q - 2)`,
then `spectrum ℂ (almostMathieuCLM α coupling θ)` is totally disconnected. -/
public theorem isTotallyDisconnected_spectrum_of_cey_approx {α coupling : ℝ}
    (hα : Irrational α) (hc : coupling ≠ 0) (θ : ℝ)
    (happrox : ∀ N : ℕ, ∃ (p : ℤ) (q : ℕ), N ≤ q ∧ IsCoprime p (q : ℤ) ∧
      let μ := min |coupling| |coupling|⁻¹
      (10 + 8 * Real.pi * μ) * Real.sqrt |α - (p : ℝ) / (q : ℝ)| <
        μ ^ ((q - 1) / 2) / (4 + 4 * μ) ^ (q - 2)) :
    IsTotallyDisconnected (spectrum ℂ (almostMathieuCLM α coupling θ)) := by
  set μ : ℝ := min |coupling| |coupling|⁻¹
  have habs_pos : 0 < |coupling| := abs_pos.mpr hc
  have hμ_pos : 0 < μ := lt_min habs_pos (inv_pos.mpr habs_pos)
  by_cases hle1 : |coupling| ≤ 1
  · have hμ_eq : μ = |coupling| := by
      dsimp only [μ]
      exact min_eq_left (hle1.trans (one_le_inv₀ habs_pos |>.mpr hle1))
    rw [hμ_eq] at happrox
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · have habs_neg : |coupling| = -coupling := abs_of_neg hneg
      have hpos' : 0 < -coupling := neg_pos.mpr hneg
      rw [habs_neg] at happrox
      have hneg_op : almostMathieuCLM α coupling θ =
          almostMathieuCLM α (-coupling) (θ + 1 / 2) := by
        ext u n
        simp only [almostMathieuCLM_apply]
        congr 1; congr 1
        have harg : 2 * Real.pi * (θ + 1 / 2 + (n : ℝ) * α) =
            2 * Real.pi * (θ + (n : ℝ) * α) + Real.pi := by ring
        rw [harg, Real.cos_add_pi]; push_cast; ring
      rw [hneg_op]
      exact isTotallyDisconnected_spectrum_of_cey_approx_pos hα hpos' (θ + 1 / 2) happrox
    · rw [abs_of_pos hpos] at happrox
      exact isTotallyDisconnected_spectrum_of_cey_approx_pos hα hpos θ happrox
  · push Not at hle1
    have hμ_eq : μ = |coupling|⁻¹ := by
      dsimp only [μ]
      have hinv_le1 : |coupling|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hle1.le
      exact min_eq_right (hinv_le1.trans hle1.le)
    rw [hμ_eq] at happrox
    rw [AlmostMathieuAubry.spectrum_almostMathieuCLM_eq_smul_inv hα hc θ θ]
    refine isTotallyDisconnected_smul ?_ (by exact_mod_cast hc)
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · have habs_neg : |coupling|⁻¹ = -coupling⁻¹ := by rw [abs_of_neg hneg, inv_neg]
      have hpos' : 0 < -coupling⁻¹ := by rw [← habs_neg]; positivity
      rw [habs_neg] at happrox
      have hneg_op : almostMathieuCLM α coupling⁻¹ θ =
          almostMathieuCLM α (-coupling⁻¹) (θ + 1 / 2) := by
        ext u n
        simp only [almostMathieuCLM_apply]
        congr 1; congr 1
        have harg : 2 * Real.pi * (θ + 1 / 2 + (n : ℝ) * α) =
            2 * Real.pi * (θ + (n : ℝ) * α) + Real.pi := by ring
        rw [harg, Real.cos_add_pi]; push_cast; ring
      rw [hneg_op]
      exact isTotallyDisconnected_spectrum_of_cey_approx_pos hα hpos' (θ + 1 / 2) happrox
    · rw [abs_of_pos hpos] at happrox
      exact isTotallyDisconnected_spectrum_of_cey_approx_pos hα (inv_pos.mpr hpos) θ happrox

/-- **Exponential-Liouville Ten Martini Theorem (all nonzero couplings `coupling ≠ 0`):**
for any irrational `α`, nonzero coupling `coupling ≠ 0`, and phase `θ : ℝ`, setting
`μ = min |coupling| |coupling|⁻¹ ∈ (0, 1]`, if there exists
`c > 2 * Real.log (4 + 4 * μ) + Real.log μ⁻¹` such that `α` admits arbitrarily large coprime
rational approximations `p / q` with `|α - p / q| ≤ Real.exp (-c * q)`, then `H_{α, coupling, θ}`
has Cantor spectrum (nonempty, compact, perfect, and totally disconnected). -/
public theorem liouville_ten_martini_of_exp_approx {α coupling : ℝ} (hα : Irrational α)
    (hc : coupling ≠ 0) (θ : ℝ)
    {c : ℝ} (hc_gt : 2 * Real.log (4 + 4 * min |coupling| |coupling|⁻¹) +
      Real.log (min |coupling| |coupling|⁻¹)⁻¹ < c)
    (hexp : ∀ N : ℕ, ∃ (p : ℤ) (q : ℕ), N ≤ q ∧ IsCoprime p (q : ℤ) ∧
      |α - (p : ℝ) / (q : ℝ)| ≤ Real.exp (-c * (q : ℝ))) :
    ∃ H : EllTwo →L[ℂ] EllTwo,
      MathlibExt.Analysis.AlmostMathieu.IsAlmostMathieuOperator α coupling θ H ∧
        (spectrum ℂ H).Nonempty ∧
        IsCompact (spectrum ℂ H) ∧
        Perfect (spectrum ℂ H) ∧
        IsTotallyDisconnected (spectrum ℂ H) := by
  set μ : ℝ := min |coupling| |coupling|⁻¹
  have habs_pos : 0 < |coupling| := abs_pos.mpr hc
  have hμ_pos : 0 < μ := lt_min habs_pos (inv_pos.mpr habs_pos)
  have hμ_le1 : μ ≤ 1 := by
    by_cases h : |coupling| ≤ 1
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (inv_le_one_of_one_le₀ (le_of_not_ge h))
  refine ⟨almostMathieuCLM α coupling θ,
    isAlmostMathieuOperator_almostMathieuCLM α coupling θ,
    spectrum_almostMathieuCLM_nonempty α coupling θ,
    isCompact_spectrum_almostMathieuCLM α coupling θ,
    perfect_spectrum_almostMathieuCLM_of_irrational hα coupling θ,
    isTotallyDisconnected_spectrum_of_cey_approx hα hc θ ?_⟩
  set c₀ : ℝ := 2 * Real.log (4 + 4 * μ) + Real.log μ⁻¹
  set δ : ℝ := (c - c₀) / 2
  have hδ_pos : 0 < δ := by dsimp [δ, c₀]; linarith
  set A : ℝ := 10 + 8 * Real.pi * μ
  have hA_pos : 0 < A := by positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.log A / δ)
  intro N
  obtain ⟨p, q, hq, hcop, hbd⟩ := hexp (max N (max 2 M))
  refine ⟨p, q, le_trans (le_max_left _ _) hq, hcop, ?_⟩
  have hq2 : 2 ≤ q := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hq
  have hqM : M ≤ q := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hq
  have hq_gt : Real.log A / δ < (q : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hqM)
  have hlogA_lt : Real.log A < δ * (q : ℝ) := by linarith [(div_lt_iff₀ hδ_pos).mp hq_gt]
  have hsqrt_le : Real.sqrt |α - (p : ℝ) / (q : ℝ)| ≤ Real.exp (-(c / 2) * (q : ℝ)) := by
    calc Real.sqrt |α - (p : ℝ) / (q : ℝ)|
        ≤ Real.sqrt (Real.exp (-c * (q : ℝ))) := Real.sqrt_le_sqrt hbd
      _ = Real.exp (-(c / 2) * (q : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
          congr 1; ring
  have hLHS : A * Real.sqrt |α - (p : ℝ) / (q : ℝ)| ≤
      Real.exp (Real.log A - (c / 2) * (q : ℝ)) := by
    calc A * Real.sqrt |α - (p : ℝ) / (q : ℝ)|
        ≤ A * Real.exp (-(c / 2) * (q : ℝ)) := mul_le_mul_of_nonneg_left hsqrt_le hA_pos.le
      _ = Real.exp (Real.log A) * Real.exp (-(c / 2) * (q : ℝ)) := by rw [Real.exp_log hA_pos]
      _ = Real.exp (Real.log A - (c / 2) * (q : ℝ)) := by rw [← Real.exp_add]; ring_nf
  have hRHS : Real.exp (-(c₀ / 2) * (q : ℝ)) ≤ μ ^ ((q - 1) / 2) / (4 + 4 * μ) ^ (q - 2) := by
    have h4p : 0 < 4 + 4 * μ := by positivity
    have h4ge1 : (1 : ℝ) ≤ 4 + 4 * μ := by linarith
    have hpow_μ : μ ^ (q : ℝ) ≤ (μ ^ ((q - 1) / 2) : ℝ) ^ 2 := by
      rw [← pow_mul, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_ge hμ_pos hμ_le1 ?_
      have : ((q - 1) / 2) * 2 ≤ q := by omega
      exact_mod_cast this
    have hμ_ge : Real.exp (-(Real.log μ⁻¹ / 2) * (q : ℝ)) ≤ μ ^ ((q - 1) / 2) := by
      have hsq : (Real.exp (-(Real.log μ⁻¹ / 2) * (q : ℝ))) ^ 2 = μ ^ (q : ℝ) := by
        rw [← Real.exp_nat_mul, Real.log_inv, Real.rpow_def_of_pos hμ_pos]
        congr 1; push_cast; ring
      have h1 : (Real.exp (-(Real.log μ⁻¹ / 2) * (q : ℝ))) ^ 2 ≤ (μ ^ ((q - 1) / 2)) ^ 2 := by
        rw [hsq]; exact hpow_μ
      exact le_of_sq_le_sq h1 (by positivity)
    have h4_le : (4 + 4 * μ) ^ (q - 2) ≤ Real.exp (Real.log (4 + 4 * μ) * (q : ℝ)) := by
      rw [← Real.rpow_natCast]
      have h2 : Real.exp (Real.log (4 + 4 * μ) * (q : ℝ)) = (4 + 4 * μ) ^ (q : ℝ) := by
        rw [Real.rpow_def_of_pos h4p]
      rw [h2]
      refine Real.rpow_le_rpow_of_exponent_le h4ge1 ?_
      have : q - 2 ≤ q := Nat.sub_le q 2
      exact_mod_cast this
    have hexp_split : Real.exp (-(c₀ / 2) * (q : ℝ)) =
        Real.exp (-(Real.log μ⁻¹ / 2) * (q : ℝ)) / Real.exp (Real.log (4 + 4 * μ) * (q : ℝ)) := by
      rw [← Real.exp_sub]; congr 1; dsimp only [c₀]; ring
    rw [hexp_split]
    exact div_le_div₀ (by positivity) hμ_ge (by positivity) h4_le
  have hexp_lt : Real.exp (Real.log A - (c / 2) * (q : ℝ)) < Real.exp (-(c₀ / 2) * (q : ℝ)) := by
    apply Real.exp_lt_exp.mpr
    dsimp only [δ] at hlogA_lt
    linarith
  exact lt_of_le_of_lt hLHS (hexp_lt.trans_le hRHS)

/-- **Super-Liouville (`β(α) = ∞`) Ten Martini Theorem:**
for every irrational `α` admitting super-exponential coprime rational approximations
(`∀ c N, ∃ p q, N ≤ q ∧ IsCoprime p q ∧ |α - p/q| ≤ exp(-c * q)`), every nonzero coupling
`coupling ≠ 0`, and every phase `θ : ℝ`, the almost Mathieu operator has Cantor spectrum. -/
public theorem super_liouville_ten_martini {α coupling : ℝ} (hα : Irrational α)
    (hc : coupling ≠ 0) (θ : ℝ)
    (hβ : ∀ (c : ℝ) (N : ℕ), ∃ (p : ℤ) (q : ℕ), N ≤ q ∧ IsCoprime p (q : ℤ) ∧
      |α - (p : ℝ) / (q : ℝ)| ≤ Real.exp (-c * (q : ℝ))) :
    ∃ H : EllTwo →L[ℂ] EllTwo,
      MathlibExt.Analysis.AlmostMathieu.IsAlmostMathieuOperator α coupling θ H ∧
        (spectrum ℂ H).Nonempty ∧
        IsCompact (spectrum ℂ H) ∧
        Perfect (spectrum ℂ H) ∧
        IsTotallyDisconnected (spectrum ℂ H) :=
  liouville_ten_martini_of_exp_approx hα hc θ
    (c := 2 * Real.log (4 + 4 * min |coupling| |coupling|⁻¹) +
      Real.log (min |coupling| |coupling|⁻¹)⁻¹ + 1)
    (by linarith) (hβ _)

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieu
