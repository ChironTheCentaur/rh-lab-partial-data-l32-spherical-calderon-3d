/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability
public import MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality

/-!
# Nonlinear physical Mandache optimality in 2D (full aperture `S¹ × S¹` and open arcs)

This is the 2D counterpart (rung AF5c) of the Mandache (2001) optimality of logarithmic
stability, for the **actual nonlinear** 2D far-field operator of `LimitedAperture2D…`
(`ffData2D`: Lippmann–Schwinger total field `(1 - V_k η)⁻¹ e^{ik⟨θ,·⟩}`, far field
`A_η(θ; θ')`), on the class of the 2D upper bounds #854 / #861: Lipschitz constant `L`,
compact support in `D_ρ`, `|η| ≤ M`, passive (`Im η ≥ 0`). It feeds the AF5a engine
(`MandacheMetricEntropyOptimality`) with a packing and a covering bound.

## The covering bound (Section 1–5)

`A_η(θ; θ') = ⟨ψ_{θ'}, (1 - V_k η)⁻¹ φ_θ⟩` with `φ_θ = e^{ik⟨θ,·⟩}` and
`ψ_{θ'} = conj(c_k k² e^{-ik⟨·,θ'⟩} η)` (`lsFarField2D_eq_inner`). Both plane waves are replaced
by their Taylor polynomials of order `L`, written in the monomials `y₀^a y₁^{j-a}`
(`taylorPoly_eq_sum`). This gives `A_η(θ; θ') ≈ ∑_{p} c_p(η) θ'^{p₁} θ^{p₂}` over at most
`(L+1)^4` modes with `|c_p(η)| ≤ e^{4kρ} |c_k| k² ‖η‖ Λ |D_ρ|^{1/2}` and a tail
`≤ tailConst(η) e^{-L}` uniformly on `S¹ × S¹` (`norm_dataFF_sub_modeSum_le`, from the uniform
Taylor bound `‖e^x - ∑_{j<n} x^j/j!‖ ≤ 2 e^{6R} e^{-n}`, `norm_exp_sub_taylor_le`). On the
class `Λ = explicitResolventBound2D` bounds `‖(1 - V_k η)⁻¹‖`. AF5a's
`exists_exp_decay_partition` (`A = 1`, `r = 4`) then gives `δ`-partitions of the class under the
sup-metric data map into `≤ exp(C_cov (log (2 C₀ e/δ))^5)` pieces (`exists_partition_fwd`).

The modes are Taylor (monomial) modes in `(θ, θ')`, not the Fourier modes `e^{inφ}` of the
brief: they decay at the same super-exponential rate `(kρ)^L / L!` and need no Bessel
functions, at the price of `(L+1)^4` instead of `(2L+1)^2` modes (entropy exponent `5`).

## The packing (Sections 6–8)

An `N × N` grid of disjoint tents of radius `r = ρ/(4N)` in the square `(-ρ/4, ρ/4)²`,
switched on/off by `σ`, times `i · min(L, 4M/ρ)` (`packContrast`): every switch pattern is in
the class (`inClass_packContrast`), and `∫ |η_σ - η_σ'|² ≥ a² · hamming(σ, σ')`,
`a = amp r² √π / 4` (`sq_packA_mul_le`). AF5a's Varshamov–Gilbert packing gives
`2^{N²/4} ≥ exp((log 2 / 8) N²)` contrasts pairwise `≥ c₂ / N` apart in `L²`.

## Main results (Section 10)

* `mandache2D_log_lower_bound`: for `0 < δ ≤ mandacheNoise2D` there are class contrasts
  `η₁, η₂` with `|A_{η₁} - A_{η₂}| ≤ δ` on all of `S¹ × S¹` and
  `(∫ |η₁ - η₂|²)^{1/2} ≥ mandacheConst2D · (log (C₄/δ))^{-5/2}`; every reconstruction map
  errs by half that on one of them.
* `mandache2D_no_holder`: no Hölder stability `(∫ |η₁ - η₂|²)^{1/2} ≤ C δ^γ`, `γ > 0`.
* `mandache2D_arcs_log_lower_bound`, `mandache2D_arcs_no_holder`: the same for data on any
  open arcs `A₁ × A₂ ⊆ S¹ × S¹` (restriction only shrinks the data distance).
* `logType_sharp2D`: on the same class, #854's explicit upper bound
  `∫ |η₁ - η₂|² ≤ C (log 1/δ)^{-1/22}` together with the lower bound
  `∫ |η₁ - η₂|² ≥ c² (log (C₄/δ))^{-5}`: logarithmic stability is optimal in type.

All constants (`mandacheConst2D`, `mandacheNoise2D`, `mandacheC₄`) are closed forms in
`k, ρ, L, M` through AF5a's `entropyLogConst`, `entropyNoiseThreshold`, `expDecayCoverConst`
and `explicitResolventBound2D`.

## Scope

The exponents are not matched: lower `-5/2` (for the `L²` norm) against upper `-1/44`. Only
the logarithmic type is shown optimal. Choice is used to pick a class representative of an
`L²` element (`fwd`, `modeE`); the headline statements are about `ffData2D` itself.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D

open MeasureTheory Filter Topology Metric Set Finset
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace

open MathlibExt.Analysis.Scattering.HankelGreen2D
open MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldUniqueness2D
open MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D
open MathlibExt.Analysis.Scattering.ExplicitResolventBound2D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitThreshold2D
open MathlibExt.Analysis.Scattering.NoisyPlaneWaveExplicitConstant2D
open MathlibExt.Analysis.Scattering.LimitedAperture2DUniquenessAndStability
open MathlibExt.Analysis.Scattering.MandacheMetricEntropyOptimality

/-! ### Section 1: a uniform Taylor remainder bound for `exp` -/

section Taylor

/-- The uniform Taylor constant `2 e^{6R}`. -/
def taylorConst (R : ℝ) : ℝ := 2 * Real.exp (6 * R)

theorem taylorConst_pos (R : ℝ) : 0 < taylorConst R := by
  unfold taylorConst; positivity

/-- `‖x‖ ≤ R` ⇒ `‖x‖^n / n! ≤ e^{3R} e^{-n}` (from `(eR)^n/n! ≤ e^{eR}` and `e < 3`). -/
theorem pow_div_factorial_le_exp_mul_exp_neg {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) (n : ℕ) :
    r ^ n / n.factorial ≤ Real.exp (3 * R) * Real.exp (-(n : ℝ)) := by
  have he : Real.exp 1 * r ≤ 3 * R := by
    have h3 : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9).le.trans (by norm_num)
    nlinarith [Real.exp_pos 1]
  have h1 : (Real.exp 1 * r) ^ n / n.factorial ≤ Real.exp (Real.exp 1 * r) :=
    Real.pow_div_factorial_le_exp _ (by positivity) n
  have h2 : (Real.exp 1 * r) ^ n = Real.exp (n : ℝ) * r ^ n := by
    rw [mul_pow, ← Real.exp_nat_mul, mul_one]
  rw [h2] at h1
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h3 : r ^ n / n.factorial ≤ Real.exp (Real.exp 1 * r) * Real.exp (-(n : ℝ)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    calc r ^ n / n.factorial * Real.exp (n : ℝ) = Real.exp (n : ℝ) * r ^ n / n.factorial := by
          ring
      _ ≤ _ := h1
  exact h3.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (Real.exp_pos _).le)

/-- **Uniform Taylor remainder for `exp`:** for `‖x‖ ≤ R` and every `n`,
`‖e^x - ∑_{j<n} x^j/j!‖ ≤ 2 e^{6R} e^{-n}`. -/
theorem norm_exp_sub_taylor_le {x : ℂ} {R : ℝ} (hx : ‖x‖ ≤ R) (n : ℕ) :
    ‖Complex.exp x - ∑ j ∈ range n, x ^ j / (j.factorial : ℂ)‖ ≤
      taylorConst R * Real.exp (-(n : ℝ)) := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hx
  have h36 : Real.exp (3 * R) ≤ Real.exp (6 * R) := Real.exp_le_exp.mpr (by linarith)
  by_cases hn : ‖x‖ / (n.succ : ℝ) ≤ 1 / 2
  · refine (Complex.exp_bound' hn).trans ?_
    have h := pow_div_factorial_le_exp_mul_exp_neg (norm_nonneg x) hx n
    unfold taylorConst
    nlinarith [Real.exp_pos (-(n : ℝ)), Real.exp_pos (3 * R)]
  · push Not at hn
    have hn2 : (n : ℝ) < 2 * R := by
      have hpos : (0 : ℝ) < (n.succ : ℝ) := by positivity
      rw [lt_div_iff₀ hpos] at hn
      push_cast at hn
      linarith
    have hS : ‖∑ j ∈ range n, x ^ j / (j.factorial : ℂ)‖ ≤ Real.exp R := by
      refine (norm_sum_le _ _).trans ?_
      refine le_trans ?_ ((Real.sum_le_exp_of_nonneg (norm_nonneg x) n).trans
        (Real.exp_le_exp.mpr hx))
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_div, norm_pow, Complex.norm_natCast]
    have hE : ‖Complex.exp x‖ ≤ Real.exp R :=
      (Complex.norm_exp_le_exp_norm x).trans (Real.exp_le_exp.mpr hx)
    have hkey : 2 * Real.exp R ≤ taylorConst R * Real.exp (-(n : ℝ)) := by
      unfold taylorConst
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two
    calc _ ≤ ‖Complex.exp x‖ + ‖∑ j ∈ range n, x ^ j / (j.factorial : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 * Real.exp R := by linarith
      _ ≤ _ := hkey

end Taylor

/-! ### Section 2: monomial expansion of the Taylor polynomials of plane waves -/

section Monomials

/-- The index set of pairs `(j, a)` with `a ≤ j < L` (degree `j`, power `a` of the first
coordinate). -/
def sideIdx (L : ℕ) : Finset (ℕ × ℕ) := (range L ×ˢ range L).filter fun i => i.2 ≤ i.1

theorem card_sideIdx_le (L : ℕ) : (sideIdx L).card ≤ L * L :=
  (card_filter_le _ _).trans (by simp)

theorem le_of_mem_sideIdx {L : ℕ} {i : ℕ × ℕ} (hi : i ∈ sideIdx L) : i.2 ≤ i.1 :=
  (mem_filter.mp hi).2

/-- The direction monomial `θ₀^a θ₁^{j-a}` (real). -/
def dirMono (θ : R2) (i : ℕ × ℕ) : ℝ := θ 0 ^ i.2 * θ 1 ^ (i.1 - i.2)

/-- The space monomial `y₀^a y₁^{j-a}`. -/
def spaceMono (i : ℕ × ℕ) (y : R2) : ℂ := ((y 0 ^ i.2 * y 1 ^ (i.1 - i.2) : ℝ) : ℂ)

/-- The scalar `(i c)^j / j! · C(j, a)`. -/
def sideScal (c : ℝ) (i : ℕ × ℕ) : ℂ :=
  (Complex.I * (c : ℂ)) ^ i.1 / (i.1.factorial : ℂ) * (i.1.choose i.2 : ℂ)

theorem abs_coord_le (y : R2) (j : Fin 2) : |y j| ≤ ‖y‖ := by
  have := PiLp.norm_apply_le (p := 2) y j
  simpa [Real.norm_eq_abs] using this

theorem abs_dirMono_le {θ : R2} (hθ : ‖θ‖ = 1) (i : ℕ × ℕ) : |dirMono θ i| ≤ 1 := by
  unfold dirMono
  rw [abs_mul, abs_pow, abs_pow]
  have h0 := (abs_coord_le θ 0).trans hθ.le
  have h1 := (abs_coord_le θ 1).trans hθ.le
  calc |θ 0| ^ i.2 * |θ 1| ^ (i.1 - i.2) ≤ 1 * 1 :=
        mul_le_mul (pow_le_one₀ (abs_nonneg _) h0) (pow_le_one₀ (abs_nonneg _) h1)
          (by positivity) zero_le_one
    _ = 1 := one_mul 1

theorem norm_spaceMono_le {y : R2} {R : ℝ} (hy : ‖y‖ ≤ R) {i : ℕ × ℕ} (hi : i.2 ≤ i.1) :
    ‖spaceMono i y‖ ≤ R ^ i.1 := by
  unfold spaceMono
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
  have hR : 0 ≤ R := (norm_nonneg _).trans hy
  calc |y 0| ^ i.2 * |y 1| ^ (i.1 - i.2) ≤ R ^ i.2 * R ^ (i.1 - i.2) :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ((abs_coord_le y 0).trans hy) _)
          (pow_le_pow_left₀ (abs_nonneg _) ((abs_coord_le y 1).trans hy) _) (by positivity)
          (pow_nonneg hR _)
    _ = R ^ i.1 := by rw [← pow_add, Nat.add_sub_cancel' hi]

theorem continuous_spaceMono (i : ℕ × ℕ) : Continuous (spaceMono i) := by
  unfold spaceMono
  have h0 : Continuous fun y : R2 => y 0 := by fun_prop
  have h1 : Continuous fun y : R2 => y 1 := by fun_prop
  exact Complex.continuous_ofReal.comp ((h0.pow _).mul (h1.pow _))

theorem norm_sideScal_le {c : ℝ} (hc : 0 ≤ c) (i : ℕ × ℕ) :
    ‖sideScal c i‖ ≤ (2 * c) ^ i.1 / i.1.factorial := by
  unfold sideScal
  rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hc, Complex.norm_natCast, Complex.norm_natCast, mul_pow]
  have hch : (i.1.choose i.2 : ℝ) ≤ 2 ^ i.1 := by exact_mod_cast Nat.choose_le_two_pow _ _
  have hfac : (0 : ℝ) < i.1.factorial := by exact_mod_cast Nat.factorial_pos _
  rw [div_mul_eq_mul_div, mul_comm (2 ^ i.1 : ℝ)]
  gcongr

theorem inner_eq_coords (θ y : R2) : ⟪θ, y⟫ = θ 0 * y 0 + θ 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- The Taylor polynomial `∑_{j<L} (i c ⟨θ, y⟩)^j / j!` of the plane wave `e^{i c ⟨θ,y⟩}`. -/
def taylorPoly (c : ℝ) (L : ℕ) (θ y : R2) : ℂ :=
  ∑ j ∈ range L, (Complex.I * (c : ℂ) * ((⟪θ, y⟫ : ℝ) : ℂ)) ^ j / (j.factorial : ℂ)

/-- One degree of the Taylor polynomial in monomials (binomial theorem). -/
theorem taylor_term_eq (c : ℝ) (θ y : R2) (j : ℕ) :
    (Complex.I * (c : ℂ) * ((⟪θ, y⟫ : ℝ) : ℂ)) ^ j / (j.factorial : ℂ) =
      ∑ a ∈ range (j + 1),
        sideScal c (j, a) * (dirMono θ (j, a) : ℂ) * spaceMono (j, a) y := by
  rw [inner_eq_coords]
  have hadd := add_pow (θ 0 * y 0) (θ 1 * y 1) j
  calc (Complex.I * (c : ℂ) * (((θ 0 * y 0 + θ 1 * y 1 : ℝ)) : ℂ)) ^ j / (j.factorial : ℂ)
      = (Complex.I * (c : ℂ)) ^ j / (j.factorial : ℂ) *
          (((θ 0 * y 0 + θ 1 * y 1) ^ j : ℝ) : ℂ) := by
        rw [mul_pow, Complex.ofReal_pow]; ring
    _ = (Complex.I * (c : ℂ)) ^ j / (j.factorial : ℂ) *
          ((∑ a ∈ range (j + 1), (θ 0 * y 0) ^ a * (θ 1 * y 1) ^ (j - a) * (j.choose a : ℝ) :
            ℝ) : ℂ) := by rw [hadd]
    _ = _ := by
        push_cast
        rw [mul_sum]
        refine sum_congr rfl fun a _ => ?_
        simp only [sideScal, dirMono, spaceMono]
        push_cast
        ring

/-- **Monomial expansion:** the Taylor polynomial of order `L` of the plane wave is
`∑_{(j,a), a ≤ j < L} sideScal c (j,a) · dirMono θ (j,a) · spaceMono (j,a) y`. -/
theorem taylorPoly_eq_sum (c : ℝ) (L : ℕ) (θ y : R2) :
    taylorPoly c L θ y =
      ∑ i ∈ sideIdx L, sideScal c i * (dirMono θ i : ℂ) * spaceMono i y := by
  rw [sideIdx, sum_filter, sum_product, taylorPoly]
  refine sum_congr rfl fun j hj => ?_
  rw [taylor_term_eq, ← sum_filter]
  congr 1
  ext a
  simp only [Finset.mem_range, mem_filter]
  have := Finset.mem_range.mp hj
  omega

end Monomials

/-! ### Section 3: the far field as a pairing, and its Taylor truncation -/

section Truncation

variable {μ : Measure R2}

/-- The `L²` coefficient function of a finite combination of `L²` vectors. -/
theorem coeFn_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℂ) (v : ι → Lp ℂ 2 μ)
    (f : ι → R2 → ℂ) (hv : ∀ i ∈ s, (v i : R2 → ℂ) =ᵐ[μ] f i) :
    ((∑ i ∈ s, c i • v i : Lp ℂ 2 μ) : R2 → ℂ) =ᵐ[μ] fun y => ∑ i ∈ s, c i * f i y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact (Lp.coeFn_zero ℂ 2 μ).trans (Eventually.of_forall fun _ => rfl)
  | insert a s ha ih =>
    have h1 := ih fun i hi => hv i (mem_insert_of_mem hi)
    have h2 := hv a (mem_insert_self a s)
    rw [sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • v a) (∑ i ∈ s, c i • v i), Lp.coeFn_smul (c a) (v a),
      h1, h2] with y hadd hsmul hy1 hy2
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hy1, hy2, sum_insert ha, smul_eq_mul]

variable {ρ : ℝ}

theorem ae_norm_le_ball : ∀ᵐ y ∂volX (ballX ρ), ‖y‖ ≤ ρ :=
  ae_norm_le_volX (measurableSet_ballX ρ) (ballX_subset ρ)

theorem norm_spaceMono_le' {y : R2} {R : ℝ} (hy : ‖y‖ ≤ R) (i : ℕ × ℕ) :
    ‖spaceMono i y‖ ≤ R ^ i.2 * R ^ (i.1 - i.2) := by
  unfold spaceMono
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
  have hR : 0 ≤ R := (norm_nonneg _).trans hy
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ((abs_coord_le y 0).trans hy) _)
    (pow_le_pow_left₀ (abs_nonneg _) ((abs_coord_le y 1).trans hy) _) (by positivity)
    (pow_nonneg hR _)

theorem memLp_spaceMono (ρ : ℝ) (i : ℕ × ℕ) : MemLp (spaceMono i) 2 (volX (ballX ρ)) := by
  have := isFiniteMeasure_volX (ballX_subset ρ)
  exact MemLp.of_bound (continuous_spaceMono i).aestronglyMeasurable _
    (ae_norm_le_ball.mono fun y hy => norm_spaceMono_le' hy i)

/-- The monomial `y₀^a y₁^{j-a}` as an element of `L²(D_ρ)`. -/
def monoLp (ρ : ℝ) (i : ℕ × ℕ) : Lp ℂ 2 (volX (ballX ρ)) := (memLp_spaceMono ρ i).toLp _

theorem norm_monoLp_le (hρ : 0 ≤ ρ) {i : ℕ × ℕ} (hi : i.2 ≤ i.1) :
    ‖monoLp ρ i‖ ≤ (volume (ballX ρ)).toReal ^ (1 / 2 : ℝ) * ρ ^ i.1 :=
  norm_le_of_ae_bound_volX' (ballX_subset ρ) (pow_nonneg hρ _)
    (((memLp_spaceMono ρ i).coeFn_toLp).and ae_norm_le_ball |>.mono fun y ⟨hy, hy'⟩ => by
      rw [monoLp, hy]; exact norm_spaceMono_le hy' hi)

/-- The observation weight constant `|c_k| k²`. -/
def obsConst (k : ℝ) : ℂ := farFieldCoeff2D k * ((k ^ 2 : ℝ) : ℂ)

theorem norm_obsConst (k : ℝ) : ‖obsConst k‖ = ‖farFieldCoeff2D k‖ * k ^ 2 := by
  rw [obsConst, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg k)]

theorem memLp_obsMono (k : ℝ) (η : Lp ℂ 2 (volX (ballX ρ))) (i : ℕ × ℕ) :
    MemLp (fun y => conj (obsConst k) * spaceMono i y * conj ((η : R2 → ℂ) y)) 2
      (volX (ballX ρ)) := by
  refine MemLp.of_le_mul (c := ‖obsConst k‖ * (ρ ^ i.2 * ρ ^ (i.1 - i.2)))
    (Lp.memLp η).star ?_ ?_
  · exact ((continuous_const.mul (continuous_spaceMono i)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable η).star
  · filter_upwards [ae_norm_le_ball] with y hy
    rw [norm_mul, norm_mul, RCLike.norm_conj, Pi.star_apply, norm_star, RCLike.norm_conj]
    gcongr
    exact norm_spaceMono_le' hy i

/-- The observation monomial vector `conj(c_k k²) y₀^a y₁^{j-a} conj η` in `L²(D_ρ)`. -/
def obsMonoLp (k : ℝ) (η : Lp ℂ 2 (volX (ballX ρ))) (i : ℕ × ℕ) : Lp ℂ 2 (volX (ballX ρ)) :=
  (memLp_obsMono k η i).toLp _

theorem norm_obsMonoLp_le (k : ℝ) (η : Lp ℂ 2 (volX (ballX ρ))) {i : ℕ × ℕ}
    (hi : i.2 ≤ i.1) : ‖obsMonoLp k η i‖ ≤ ‖obsConst k‖ * ρ ^ i.1 * ‖η‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [(memLp_obsMono k η i).coeFn_toLp, ae_norm_le_ball] with y hy hy'
  rw [obsMonoLp, hy, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
  gcongr
  exact norm_spaceMono_le hy' hi

/-- The Taylor truncation of the incident plane wave, in `L²(D_ρ)`. -/
def incTay (ρ k : ℝ) (L : ℕ) (θ : R2) : Lp ℂ 2 (volX (ballX ρ)) :=
  ∑ i ∈ sideIdx L, (sideScal k i * (dirMono θ i : ℂ)) • monoLp ρ i

/-- The Taylor truncation of the observation vector `ψ_{θ'}`, in `L²(D_ρ)`. -/
def obsTay (k : ℝ) (η : Lp ℂ 2 (volX (ballX ρ))) (L : ℕ) (θ' : R2) :
    Lp ℂ 2 (volX (ballX ρ)) :=
  ∑ i ∈ sideIdx L, (sideScal k i * (dirMono θ' i : ℂ)) • obsMonoLp k η i

theorem coeFn_incTay (k : ℝ) (L : ℕ) (θ : R2) :
    (incTay ρ k L θ : R2 → ℂ) =ᵐ[volX (ballX ρ)] fun y => taylorPoly k L θ y := by
  refine (coeFn_sum_smul _ _ _ (fun i => spaceMono i) fun i _ =>
    (memLp_spaceMono ρ i).coeFn_toLp).trans (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [taylorPoly_eq_sum]

theorem coeFn_obsTay (k : ℝ) (η : Lp ℂ 2 (volX (ballX ρ))) (L : ℕ) (θ' : R2) :
    (obsTay k η L θ' : R2 → ℂ) =ᵐ[volX (ballX ρ)]
      fun y => conj (obsConst k) * taylorPoly k L θ' y * conj ((η : R2 → ℂ) y) := by
  refine (coeFn_sum_smul _ _ _ _ fun i _ => (memLp_obsMono k η i).coeFn_toLp).trans
    (Eventually.of_forall fun y => ?_)
  simp only
  rw [taylorPoly_eq_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- The plane wave in exponential-Taylor form: `e^{i k ⟨θ, y⟩}`. -/
theorem planeWave2D_eq (k : ℝ) (θ y : R2) :
    planeWave2D k θ y = Complex.exp (Complex.I * (k : ℂ) * ((⟪θ, y⟫ : ℝ) : ℂ)) := by
  rw [planeWave2D]; congr 1; push_cast; ring

theorem norm_I_mul_inner_le {k : ℝ} (hk : 0 ≤ k) {θ y : R2} (hθ : ‖θ‖ = 1) (hy : ‖y‖ ≤ ρ) :
    ‖Complex.I * (k : ℂ) * ((⟪θ, y⟫ : ℝ) : ℂ)‖ ≤ k * ρ := by
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hk, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm θ y).trans ?_) hk
  rw [hθ, one_mul]; exact hy

/-- Pointwise Taylor bound for the plane wave on `D_ρ`. -/
theorem norm_planeWave_sub_taylorPoly_le {k : ℝ} (hk : 0 ≤ k) {θ y : R2} (hθ : ‖θ‖ = 1)
    (hy : ‖y‖ ≤ ρ) (L : ℕ) :
    ‖planeWave2D k θ y - taylorPoly k L θ y‖ ≤ taylorConst (k * ρ) * Real.exp (-(L : ℝ)) := by
  rw [planeWave2D_eq, taylorPoly]
  exact norm_exp_sub_taylor_le (norm_I_mul_inner_le hk hθ hy) L

theorem norm_inc_sub_incTay_le {k : ℝ} (hk : 0 ≤ k) {θ : R2} (hθ : ‖θ‖ = 1) (L : ℕ) :
    ‖incidentPlaneWave2D (ballX_subset ρ) k θ - incTay ρ k L θ‖ ≤
      (volume (ballX ρ)).toReal ^ (1 / 2 : ℝ) *
        (taylorConst (k * ρ) * Real.exp (-(L : ℝ))) := by
  refine norm_le_of_ae_bound_volX' (ballX_subset ρ)
    (mul_nonneg (taylorConst_pos _).le (Real.exp_pos _).le) ?_
  filter_upwards [Lp.coeFn_sub (incidentPlaneWave2D (ballX_subset ρ) k θ) (incTay ρ k L θ),
    (memLp_planeWave2D (ballX_subset ρ) k θ).coeFn_toLp, coeFn_incTay k L θ, ae_norm_le_ball]
    with y hsub hinc htay hy
  rw [hsub, Pi.sub_apply, incidentPlaneWave2D, hinc, htay]
  exact norm_planeWave_sub_taylorPoly_le hk hθ hy L

/-- `conj (obsWeight)` is `conj(c_k k²)` times the plane wave in direction `θ'`. -/
theorem conj_obsWeight (k : ℝ) (θ' y : R2) :
    conj (obsWeight k θ' y) = conj (obsConst k) * planeWave2D k θ' y := by
  rw [obsWeight, map_mul, planeWave2D_eq, ← Complex.exp_conj, obsConst]
  congr 2
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, real_inner_comm y θ']
  push_cast; ring

theorem norm_obsVec_sub_obsTay_le {k : ℝ} (hk : 0 ≤ k) (η : Lp ℂ 2 (volX (ballX ρ)))
    {θ' : R2} (hθ' : ‖θ'‖ = 1) (L : ℕ) :
    ‖obsVec k η θ' - obsTay k η L θ'‖ ≤
      ‖obsConst k‖ * (taylorConst (k * ρ) * Real.exp (-(L : ℝ))) * ‖η‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (obsVec k η θ') (obsTay k η L θ'),
    (memLp_obsVec k η θ').coeFn_toLp, coeFn_obsTay k η L θ', ae_norm_le_ball]
    with y hsub hobs htay hy
  rw [hsub, Pi.sub_apply, obsVec, hobs, htay, conj_obsWeight, ← sub_mul, ← mul_sub,
    norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
  gcongr
  exact norm_planeWave_sub_taylorPoly_le hk hθ' hy L

theorem norm_obsVec_le' (k : ℝ) (η : Lp ℂ 2 (volX (ballX ρ))) (θ' : R2) :
    ‖obsVec k η θ'‖ ≤ ‖obsConst k‖ * ‖η‖ := by
  rw [norm_obsConst]; exact norm_obsVec_le k η θ'

end Truncation

/-! ### Section 4: finitely many modes up to a uniform `e^{-L}` tail -/

section Modes

variable {k ρ : ℝ} (hk : 0 < k)

/-- The full-aperture far-field data `A_η(θ; θ')` of `η ∈ L²(D_ρ)`. -/
def dataFF (ρ : ℝ) (η : Lp ℂ 2 (volX (ballX ρ))) (θ θ' : R2) : ℂ :=
  ffData hk (measurableSet_ballX ρ) (ballX_subset ρ) η θ θ'

/-- The total-field operator `(1 - V_k η)⁻¹` on `L²(D_ρ)`. -/
def topOp (ρ : ℝ) (η : Lp ℂ 2 (volX (ballX ρ))) :
    Lp ℂ 2 (volX (ballX ρ)) →L[ℂ] Lp ℂ 2 (volX (ballX ρ)) :=
  totalOp hk (measurableSet_ballX ρ) (ballX_subset ρ) η

theorem dataFF_eq_inner (η : Lp ℂ 2 (volX (ballX ρ))) (θ θ' : R2) :
    dataFF hk ρ η θ θ' =
      inner ℂ (obsVec k η θ') (topOp hk ρ η (incidentPlaneWave2D (ballX_subset ρ) k θ)) :=
  lsFarField2D_eq_inner (measurableSet_ballX ρ) k η _ θ'

/-- The mode index set `{(i, i') : i, i' ∈ sideIdx L}`. -/
def modeIdx (L : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := sideIdx L ×ˢ sideIdx L

theorem card_modeIdx_le (L : ℕ) : (modeIdx L).card ≤ 1 * (L + 1) ^ 4 := by
  rw [modeIdx, card_product, one_mul]
  calc (sideIdx L).card * (sideIdx L).card ≤ (L * L) * (L * L) :=
        Nat.mul_le_mul (card_sideIdx_le L) (card_sideIdx_le L)
    _ ≤ (L + 1) ^ 4 := by
        have : L ≤ L + 1 := Nat.le_succ L
        calc L * L * (L * L) ≤ (L + 1) * (L + 1) * ((L + 1) * (L + 1)) := by gcongr
          _ = (L + 1) ^ 4 := by ring

/-- **The mode coefficients** of the far field of `η`:
`conj(sideScal i) sideScal i' ⟨conj(c_k k²) y^i conj η, (1 - V_k η)⁻¹ y^{i'}⟩`. -/
def modeCoef (ρ : ℝ) (η : Lp ℂ 2 (volX (ballX ρ))) (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℂ :=
  conj (sideScal k p.1) * sideScal k p.2 *
    inner ℂ (obsMonoLp k η p.1) (topOp hk ρ η (monoLp ρ p.2))

/-- The direction factor `θ'^i θ^{i'}` of a mode. -/
def modeBasis (θ θ' : R2) (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℂ :=
  ((dirMono θ' p.1 * dirMono θ p.2 : ℝ) : ℂ)

theorem norm_modeBasis_le {θ θ' : R2} (hθ : ‖θ‖ = 1) (hθ' : ‖θ'‖ = 1)
    (p : (ℕ × ℕ) × (ℕ × ℕ)) : ‖modeBasis θ θ' p‖ ≤ 1 := by
  rw [modeBasis, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  calc |dirMono θ' p.1| * |dirMono θ p.2| ≤ 1 * 1 :=
        mul_le_mul (abs_dirMono_le hθ' _) (abs_dirMono_le hθ _) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- **The truncated far field is a finite mode sum.** -/
theorem inner_obsTay_incTay (η : Lp ℂ 2 (volX (ballX ρ))) (L : ℕ) (θ θ' : R2) :
    inner ℂ (obsTay k η L θ') (topOp hk ρ η (incTay ρ k L θ)) =
      ∑ p ∈ modeIdx L, modeCoef hk ρ η p * modeBasis θ θ' p := by
  rw [obsTay, incTay, map_sum, sum_inner, modeIdx, sum_product]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [map_smul, inner_smul_left, inner_sum, inner_smul_right, mul_sum]
  refine sum_congr rfl fun i' _ => ?_
  simp only [modeCoef, modeBasis, map_mul, Complex.conj_ofReal]
  push_cast
  ring

/-- The tail constant `|c_k| k² ‖η‖ ‖(1 - V_k η)⁻¹‖ |D_ρ|^{1/2} (2 + t₀) t₀`,
`t₀ = taylorConst (k ρ)`. -/
def tailConst (ρ : ℝ) (η : Lp ℂ 2 (volX (ballX ρ))) : ℝ :=
  ‖obsConst k‖ * ‖η‖ * ‖topOp hk ρ η‖ * (volume (ballX ρ)).toReal ^ (1 / 2 : ℝ) *
    (2 + taylorConst (k * ρ)) * taylorConst (k * ρ)

/-- **Uniform `e^{-L}` tail:** on `S¹ × S¹`,
`|A_η(θ; θ') - ∑_{p ∈ modeIdx L} c_p(η) θ'^{p₁} θ^{p₂}| ≤ tailConst η · e^{-L}`. -/
theorem norm_dataFF_sub_modeSum_le (η : Lp ℂ 2 (volX (ballX ρ))) (L : ℕ) {θ θ' : R2}
    (hθ : ‖θ‖ = 1) (hθ' : ‖θ'‖ = 1) :
    ‖dataFF hk ρ η θ θ' - ∑ p ∈ modeIdx L, modeCoef hk ρ η p * modeBasis θ θ' p‖ ≤
      tailConst hk ρ η * Real.exp (-(L : ℝ)) := by
  set ψ := obsVec k η θ'
  set ψL := obsTay k η L θ'
  set φ := incidentPlaneWave2D (ballX_subset ρ) k θ
  set φL := incTay ρ k L θ
  set T := topOp hk ρ η
  set W := ‖obsConst k‖
  set V := (volume (ballX ρ)).toReal ^ (1 / 2 : ℝ)
  set t₀ := taylorConst (k * ρ)
  set e := Real.exp (-(L : ℝ))
  have hV : 0 ≤ V := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have ht₀ : 0 ≤ t₀ := (taylorConst_pos _).le
  have he : 0 ≤ e := (Real.exp_pos _).le
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by simp)
  have hW : 0 ≤ W := norm_nonneg _
  have hη : 0 ≤ ‖η‖ := norm_nonneg _
  have hT : 0 ≤ ‖T‖ := norm_nonneg _
  have hφ : ‖φ‖ ≤ V := norm_incidentPlaneWave2D_le (ballX_subset ρ) θ
  have hφL : ‖φ - φL‖ ≤ V * (t₀ * e) := norm_inc_sub_incTay_le hk.le hθ L
  have hψL : ‖ψ - ψL‖ ≤ W * (t₀ * e) * ‖η‖ := norm_obsVec_sub_obsTay_le hk.le η hθ' L
  have hψ : ‖ψ‖ ≤ W * ‖η‖ := norm_obsVec_le' k η θ'
  have hψL' : ‖ψL‖ ≤ W * ‖η‖ * (1 + t₀) := by
    have h1 : ‖ψL‖ ≤ ‖ψ‖ + ‖ψ - ψL‖ := by
      have := norm_sub_le ψ (ψ - ψL); rwa [sub_sub_cancel] at this
    have h2 : W * (t₀ * e) * ‖η‖ ≤ W * ‖η‖ * t₀ := by
      have : t₀ * e ≤ t₀ := by nlinarith
      calc W * (t₀ * e) * ‖η‖ = W * ‖η‖ * (t₀ * e) := by ring
        _ ≤ W * ‖η‖ * t₀ := mul_le_mul_of_nonneg_left this (by positivity)
    nlinarith
  have hsplit : dataFF hk ρ η θ θ' - ∑ p ∈ modeIdx L, modeCoef hk ρ η p * modeBasis θ θ' p =
      inner ℂ (ψ - ψL) (T φ) + inner ℂ ψL (T (φ - φL)) := by
    rw [dataFF_eq_inner, ← inner_obsTay_incTay, inner_sub_left, map_sub, inner_sub_right]
    ring
  rw [hsplit]
  have hA : ‖inner ℂ (ψ - ψL) (T φ)‖ ≤ W * (t₀ * e) * ‖η‖ * (‖T‖ * V) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul hψL ((T.le_opNorm φ).trans
      (mul_le_mul_of_nonneg_left hφ hT)) (norm_nonneg _) (by positivity))
  have hB : ‖inner ℂ ψL (T (φ - φL))‖ ≤ W * ‖η‖ * (1 + t₀) * (‖T‖ * (V * (t₀ * e))) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul hψL' ((T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hφL hT)) (norm_nonneg _) (by positivity))
  calc _ ≤ ‖inner ℂ (ψ - ψL) (T φ)‖ + ‖inner ℂ ψL (T (φ - φL))‖ := norm_add_le _ _
    _ ≤ W * (t₀ * e) * ‖η‖ * (‖T‖ * V) + W * ‖η‖ * (1 + t₀) * (‖T‖ * (V * (t₀ * e))) :=
        add_le_add hA hB
    _ = tailConst hk ρ η * e := by unfold tailConst; ring

/-- The coefficient bound `e^{4kρ} |c_k| k² ‖η‖ ‖(1 - V_k η)⁻¹‖ |D_ρ|^{1/2}`. -/
def coefConst (ρ : ℝ) (η : Lp ℂ 2 (volX (ballX ρ))) : ℝ :=
  Real.exp (4 * k * ρ) * ‖obsConst k‖ * ‖η‖ * ‖topOp hk ρ η‖ *
    (volume (ballX ρ)).toReal ^ (1 / 2 : ℝ)

theorem scal_mul_pow_le {c R : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R) (i : ℕ × ℕ) :
    ‖sideScal c i‖ * R ^ i.1 ≤ Real.exp (2 * c * R) := by
  calc ‖sideScal c i‖ * R ^ i.1 ≤ (2 * c) ^ i.1 / i.1.factorial * R ^ i.1 :=
        mul_le_mul_of_nonneg_right (norm_sideScal_le hc i) (pow_nonneg hR _)
    _ = (2 * c * R) ^ i.1 / i.1.factorial := by rw [mul_pow (2 * c)]; ring
    _ ≤ _ := Real.pow_div_factorial_le_exp _ (by positivity) _

/-- **Uniform coefficient bound** for the modes in `modeIdx L`. -/
theorem norm_modeCoef_le (hρ : 0 ≤ ρ) (η : Lp ℂ 2 (volX (ballX ρ))) {L : ℕ}
    {p : (ℕ × ℕ) × (ℕ × ℕ)} (hp : p ∈ modeIdx L) :
    ‖modeCoef hk ρ η p‖ ≤ coefConst hk ρ η := by
  obtain ⟨h1, h2⟩ := mem_product.mp hp
  have hw := norm_obsMonoLp_le k η (le_of_mem_sideIdx h1)
  have hm := norm_monoLp_le hρ (le_of_mem_sideIdx h2)
  set W := ‖obsConst k‖
  set V := (volume (ballX ρ)).toReal ^ (1 / 2 : ℝ)
  set T := topOp hk ρ η
  have hV : 0 ≤ V := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hs1 := scal_mul_pow_le hk.le hρ p.1
  have hs2 := scal_mul_pow_le hk.le hρ p.2
  have hin : ‖inner ℂ (obsMonoLp k η p.1) (T (monoLp ρ p.2))‖ ≤
      W * ρ ^ p.1.1 * ‖η‖ * (‖T‖ * (V * ρ ^ p.2.1)) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul hw ((T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hm (norm_nonneg _))) (norm_nonneg _) (by positivity))
  rw [modeCoef, norm_mul, norm_mul, RCLike.norm_conj]
  have hexp : Real.exp (4 * k * ρ) = Real.exp (2 * k * ρ) * Real.exp (2 * k * ρ) := by
    rw [← Real.exp_add]; ring_nf
  calc ‖sideScal k p.1‖ * ‖sideScal k p.2‖ * ‖inner ℂ (obsMonoLp k η p.1) (T (monoLp ρ p.2))‖
      ≤ ‖sideScal k p.1‖ * ‖sideScal k p.2‖ * (W * ρ ^ p.1.1 * ‖η‖ * (‖T‖ * (V * ρ ^ p.2.1))) :=
        mul_le_mul_of_nonneg_left hin (by positivity)
    _ = (‖sideScal k p.1‖ * ρ ^ p.1.1) * (‖sideScal k p.2‖ * ρ ^ p.2.1) *
          (W * ‖η‖ * ‖T‖ * V) := by ring
    _ ≤ Real.exp (2 * k * ρ) * Real.exp (2 * k * ρ) * (W * ‖η‖ * ‖T‖ * V) := by
        have hX : 0 ≤ W * ‖η‖ * ‖T‖ * V := by positivity
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hs1 hs2 (by positivity) (Real.exp_pos _).le) hX
    _ = coefConst hk ρ η := by rw [coefConst, hexp]; ring

/-- **Two contrasts: modes plus tail.** On `S¹ × S¹`,
`|A₁ - A₂| ≤ ∑_{p ∈ modeIdx L} |c_p(η₁) - c_p(η₂)| + (tail₁ + tail₂) e^{-L}`. -/
theorem norm_dataFF_sub_le_modes (η₁ η₂ : Lp ℂ 2 (volX (ballX ρ))) (L : ℕ) {θ θ' : R2}
    (hθ : ‖θ‖ = 1) (hθ' : ‖θ'‖ = 1) :
    ‖dataFF hk ρ η₁ θ θ' - dataFF hk ρ η₂ θ θ'‖ ≤
      ∑ p ∈ modeIdx L, ‖modeCoef hk ρ η₁ p - modeCoef hk ρ η₂ p‖ +
        (tailConst hk ρ η₁ + tailConst hk ρ η₂) * Real.exp (-(L : ℝ)) := by
  have h1 := norm_dataFF_sub_modeSum_le hk η₁ L hθ hθ'
  have h2 := norm_dataFF_sub_modeSum_le hk η₂ L hθ hθ'
  have hsum : ‖∑ p ∈ modeIdx L, modeCoef hk ρ η₁ p * modeBasis θ θ' p -
      ∑ p ∈ modeIdx L, modeCoef hk ρ η₂ p * modeBasis θ θ' p‖ ≤
      ∑ p ∈ modeIdx L, ‖modeCoef hk ρ η₁ p - modeCoef hk ρ η₂ p‖ := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
    rw [← sub_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_modeBasis_le hθ hθ' p)
  set S₁ := ∑ p ∈ modeIdx L, modeCoef hk ρ η₁ p * modeBasis θ θ' p
  set S₂ := ∑ p ∈ modeIdx L, modeCoef hk ρ η₂ p * modeBasis θ θ' p
  have hdecomp : dataFF hk ρ η₁ θ θ' - dataFF hk ρ η₂ θ θ' =
      (dataFF hk ρ η₁ θ θ' - S₁) - (dataFF hk ρ η₂ θ θ' - S₂) + (S₁ - S₂) := by ring
  rw [hdecomp]
  calc _ ≤ ‖(dataFF hk ρ η₁ θ θ' - S₁) - (dataFF hk ρ η₂ θ θ' - S₂)‖ + ‖S₁ - S₂‖ :=
        norm_add_le _ _
    _ ≤ (‖dataFF hk ρ η₁ θ θ' - S₁‖ + ‖dataFF hk ρ η₂ θ θ' - S₂‖) + ‖S₁ - S₂‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ _ := by nlinarith

end Modes

/-! ### Section 5: the data space, the contrast class, and the covering-entropy bound -/

section Covering

/-- The torus `S¹ × S¹` of (incident, observation) directions. -/
def Torus : Type := {p : R2 × R2 // ‖p.1‖ = 1 ∧ ‖p.2‖ = 1}

/-- Full-aperture data with the sup metric: `ℓ^∞(S¹ × S¹)`. -/
abbrev DataSpace : Type := lp (fun _ : Torus => ℂ) ∞

variable {k ρ : ℝ} (hk : 0 < k)

theorem norm_dataFF_le (η : Lp ℂ 2 (volX (ballX ρ))) (θ θ' : R2) :
    ‖dataFF hk ρ η θ θ'‖ ≤
      ‖obsConst k‖ * ‖η‖ * (‖topOp hk ρ η‖ * (volume (ballX ρ)).toReal ^ (1 / 2 : ℝ)) := by
  rw [dataFF_eq_inner]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul (norm_obsVec_le' k η θ')
    (((topOp hk ρ η).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (norm_incidentPlaneWave2D_le (ballX_subset ρ) θ) (norm_nonneg _)))
    (norm_nonneg _) (by positivity))

theorem memℓp_dataFF (ρ : ℝ) (η : Lp ℂ 2 (volX (ballX ρ))) :
    Memℓp (fun p : Torus => dataFF hk ρ η p.1.1 p.1.2) ∞ :=
  memℓp_infty_iff.mpr ⟨_, by rintro _ ⟨p, rfl⟩; exact norm_dataFF_le hk η _ _⟩

/-- **The nonlinear forward map** `η ↦ A_η|_{S¹×S¹}` into `ℓ^∞(S¹ × S¹)`. -/
def dataVec (ρ : ℝ) (η : Lp ℂ 2 (volX (ballX ρ))) : DataSpace :=
  ⟨fun p => dataFF hk ρ η p.1.1 p.1.2, memℓp_dataFF hk ρ η⟩

theorem dataVec_apply (η : Lp ℂ 2 (volX (ballX ρ))) (p : Torus) :
    dataVec hk ρ η p = dataFF hk ρ η p.1.1 p.1.2 := rfl

/-- The sup distance dominates every pointwise far-field difference. -/
theorem norm_dataFF_sub_le_dist (η₁ η₂ : Lp ℂ 2 (volX (ballX ρ))) {θ θ' : R2}
    (hθ : ‖θ‖ = 1) (hθ' : ‖θ'‖ = 1) :
    ‖dataFF hk ρ η₁ θ θ' - dataFF hk ρ η₂ θ θ'‖ ≤ dist (dataVec hk ρ η₁) (dataVec hk ρ η₂) := by
  rw [dist_eq_norm]
  have h := lp.norm_apply_le_norm (by simp : (∞ : ℝ≥0∞) ≠ 0)
    (dataVec hk ρ η₁ - dataVec hk ρ η₂) ⟨(θ, θ'), hθ, hθ'⟩
  exact h

/-- The sup distance is the best pointwise bound. -/
theorem dist_dataVec_le (η₁ η₂ : Lp ℂ 2 (volX (ballX ρ))) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → ‖dataFF hk ρ η₁ θ θ' - dataFF hk ρ η₂ θ θ'‖ ≤ C) :
    dist (dataVec hk ρ η₁) (dataVec hk ρ η₂) ≤ C := by
  rw [dist_eq_norm]
  refine lp.norm_le_of_forall_le hC fun p => ?_
  exact h p.1.1 p.1.2 p.2.1 p.2.2

/-- **The contrast class** (the class of the 2D upper bounds #854 / #861): Lipschitz with
constant `L`, compactly supported in `D_ρ`, `|η| ≤ M`, passive (`Im η ≥ 0`). -/
structure InClass (ρ : ℝ) (L M : ℝ≥0) (η : ℂ → ℂ) : Prop where
  lipc : IsLipc ρ η
  lip : LipschitzWith L η
  bound : ∀ z, ‖η z‖ ≤ M
  passive : ∀ z, 0 ≤ (η z).im

/-- The uniform tail constant over the class. -/
def classTail (k : ℝ) (hρ : 0 < ρ) (M : ℝ≥0) : ℝ :=
  ‖obsConst k‖ * ((volume (ballX ρ)).toReal ^ (1 / 2 : ℝ) * M) *
    explicitResolventBound2D k hρ M * (volume (ballX ρ)).toReal ^ (1 / 2 : ℝ) *
      (2 + taylorConst (k * ρ)) * taylorConst (k * ρ)

/-- The uniform coefficient bound over the class. -/
def classCoef (k : ℝ) (hρ : 0 < ρ) (M : ℝ≥0) : ℝ :=
  Real.exp (4 * k * ρ) * ‖obsConst k‖ * ((volume (ballX ρ)).toReal ^ (1 / 2 : ℝ) * M) *
    explicitResolventBound2D k hρ M * (volume (ballX ρ)).toReal ^ (1 / 2 : ℝ)

include hk in
theorem classTail_nonneg (hρ : 0 < ρ) (M : ℝ≥0) : 0 ≤ classTail k hρ M := by
  have h1 := (explicitResolventBound2D_pos hρ hk M.2).le
  have h2 := (taylorConst_pos (k * ρ)).le
  have h3 : 0 ≤ (volume (ballX ρ)).toReal ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg ENNReal.toReal_nonneg _
  unfold classTail
  have h4 : 0 ≤ 2 + taylorConst (k * ρ) := by linarith
  have h5 := norm_nonneg (obsConst k)
  have h6 := M.2
  apply_rules [mul_nonneg]

include hk in
theorem classCoef_nonneg (hρ : 0 < ρ) (M : ℝ≥0) : 0 ≤ classCoef k hρ M := by
  have h1 := (explicitResolventBound2D_pos hρ hk M.2).le
  have h3 : 0 ≤ (volume (ballX ρ)).toReal ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg ENNReal.toReal_nonneg _
  have h5 := norm_nonneg (obsConst k)
  have h6 := M.2
  have h7 := (Real.exp_pos (4 * k * ρ)).le
  unfold classCoef
  apply_rules [mul_nonneg]

variable {L M : ℝ≥0}

theorem norm_contrastLp_le {η : ℂ → ℂ} (h : InClass ρ L M η) :
    ‖contrastLp ρ η‖ ≤ (volume (ballX ρ)).toReal ^ (1 / 2 : ℝ) * M :=
  norm_le_of_ae_bound_volX' (ballX_subset ρ) M.2
    (contrastLp_bdd_of_isBddc (isBddc_of_isLipc h.lipc) h.bound)

theorem norm_topOp_le (hρ : 0 < ρ) {η : ℂ → ℂ} (h : InClass ρ L M η) :
    ‖topOp hk ρ (contrastLp ρ η)‖ ≤ explicitResolventBound2D k hρ M :=
  norm_lsResolvent2D_le_explicit hk (measurableSet_ballX ρ) (ballX_subset ρ) hρ
    (contrastLp ρ η) M.2 (contrastLp_bdd_of_isBddc (isBddc_of_isLipc h.lipc) h.bound)
    (contrastLp_passive_of_isBddc (isBddc_of_isLipc h.lipc) h.passive)

theorem tailConst_le (hρ : 0 < ρ) {η : ℂ → ℂ} (h : InClass ρ L M η) :
    tailConst hk ρ (contrastLp ρ η) ≤ classTail k hρ M := by
  have h1 := norm_contrastLp_le h
  have h2 := norm_topOp_le hk hρ h
  have := (taylorConst_pos (k * ρ)).le
  have hV := Real.rpow_nonneg (ENNReal.toReal_nonneg (a := volume (ballX ρ))) (1 / 2 : ℝ)
  unfold tailConst classTail
  gcongr

theorem coefConst_le (hρ : 0 < ρ) {η : ℂ → ℂ} (h : InClass ρ L M η) :
    coefConst hk ρ (contrastLp ρ η) ≤ classCoef k hρ M := by
  have h1 := norm_contrastLp_le h
  have h2 := norm_topOp_le hk hρ h
  have hV := Real.rpow_nonneg (ENNReal.toReal_nonneg (a := volume (ballX ρ))) (1 / 2 : ℝ)
  unfold coefConst classCoef
  gcongr

/-- The contrast space `L²(ℂ)`: the class is measured in the `L²` metric
`(∫ |η₁ - η₂|²)^{1/2}`. -/
abbrev ContrastSpace : Type := Lp ℂ 2 (volume : Measure ℂ)

theorem memLp_of_inClass {η : ℂ → ℂ} (h : InClass ρ L M η) : MemLp η 2 (volume : Measure ℂ) :=
  h.lipc.continuous.memLp_of_hasCompactSupport h.lipc.hasCompactSupport

/-- A class member as an element of `L²(ℂ)`. -/
def toE {η : ℂ → ℂ} (h : InClass ρ L M η) : ContrastSpace := (memLp_of_inClass h).toLp η

/-- The class as a subset of `L²(ℂ)`. -/
def Kset (ρ : ℝ) (L M : ℝ≥0) : Set ContrastSpace :=
  {f | ∃ η : ℂ → ℂ, ∃ h : InClass ρ L M η, f = toE h}

/-- **The forward operator on the class:** `f = [η] ↦ A_{η}|_{S¹×S¹}`, with `η` a class
representative of `f` (any two class representatives agree a.e., so this is the physical
far-field map of `f`). -/
def fwd (ρ : ℝ) (L M : ℝ≥0) (f : ContrastSpace) : DataSpace :=
  open Classical in
  if h : ∃ η : ℂ → ℂ, ∃ hη : InClass ρ L M η, f = toE hη then
    dataVec hk ρ (contrastLp ρ h.choose) else 0

theorem fwd_spec {f : ContrastSpace} (hf : f ∈ Kset ρ L M) :
    ∃ η : ℂ → ℂ, ∃ h : InClass ρ L M η, f = toE h ∧
      fwd hk ρ L M f = dataVec hk ρ (contrastLp ρ η) := by
  have hex : ∃ η : ℂ → ℂ, ∃ hη : InClass ρ L M η, f = toE hη := hf
  obtain ⟨h1, h2⟩ := hex.choose_spec
  exact ⟨hex.choose, h1, h2, by rw [fwd, dite_eq_left_of_eq_true (eq_true hex)]⟩

/-- The mode coefficients read off the data (through a class representative). -/
def modeE (ρ : ℝ) (L M : ℝ≥0) (y : DataSpace) : (ℕ × ℕ) × (ℕ × ℕ) → ℂ :=
  open Classical in
  if h : ∃ η : ℂ → ℂ, InClass ρ L M η ∧ dataVec hk ρ (contrastLp ρ η) = y then
    modeCoef hk ρ (contrastLp ρ h.choose) else 0

theorem modeE_spec {f : ContrastSpace} (hf : f ∈ Kset ρ L M) :
    ∃ η : ℂ → ℂ, InClass ρ L M η ∧ fwd hk ρ L M f = dataVec hk ρ (contrastLp ρ η) ∧
      modeE hk ρ L M (fwd hk ρ L M f) = modeCoef hk ρ (contrastLp ρ η) := by
  obtain ⟨η, h, _, hF⟩ := fwd_spec hk hf
  have hex : ∃ η' : ℂ → ℂ, InClass ρ L M η' ∧
      dataVec hk ρ (contrastLp ρ η') = fwd hk ρ L M f := ⟨η, h, hF.symm⟩
  exact ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.symm,
    by rw [modeE, dite_eq_left_of_eq_true (eq_true hex)]⟩

/-- The noise ceiling `C₀ = 2 classTail + 1` of the covering bound. -/
def coverC₀ (k : ℝ) (hρ : 0 < ρ) (M : ℝ≥0) : ℝ := 2 * classTail k hρ M + 1

include hk in
theorem coverC₀_pos (hρ : 0 < ρ) (M : ℝ≥0) : 0 < coverC₀ k hρ M := by
  have := classTail_nonneg hk hρ M
  unfold coverC₀; linarith

/-- The covering-entropy constant `C_cov` (AF5a `expDecayCoverConst` with `A = 1`, `r = 4`,
`B = classCoef`, `w = 1`, `C₀ = coverC₀`, `c₀ = 1`). -/
def coverConst (k : ℝ) (hρ : 0 < ρ) (M : ℝ≥0) : ℝ :=
  expDecayCoverConst 1 4 (classCoef k hρ M) 1 (coverC₀ k hρ M) 1

/-- **Covering entropy of the nonlinear 2D far-field map on the class:** for
`0 < δ ≤ C₀` the class has a `δ`-diameter partition under the sup-metric data map into at most
`exp(C_cov (log (2 C₀ e / δ))^5)` pieces. -/
theorem exists_partition_fwd (hρ : 0 < ρ) {δ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ coverC₀ k hρ M) :
    ∃ N : ℕ, HasDiamPartition (fwd hk ρ L M) (Kset ρ L M) δ N ∧
      (N : ℝ) ≤ Real.exp (coverConst k hρ M *
        (Real.log (2 * coverC₀ k hρ M * Real.exp 1 / δ)) ^ (4 + 1)) := by
  refine exists_exp_decay_partition (fwd hk ρ L M) (Kset ρ L M) (modeE hk ρ L M) modeIdx
    le_rfl (classCoef_nonneg hk hρ M) one_pos (coverC₀_pos hk hρ M) one_pos card_modeIdx_le
    ?_ ?_ hδ0 hδle
  · intro x hx L' p hp
    obtain ⟨η, h, _, hΦ⟩ := modeE_spec hk hx
    rw [hΦ]
    exact (norm_modeCoef_le hk hρ.le _ hp).trans (coefConst_le hk hρ h)
  · intro L' x₁ hx₁ x₂ hx₂
    obtain ⟨η₁, h₁, hF₁, hΦ₁⟩ := modeE_spec hk hx₁
    obtain ⟨η₂, h₂, hF₂, hΦ₂⟩ := modeE_spec hk hx₂
    rw [hΦ₁, hΦ₂, hF₁, hF₂, one_mul, show (-1 : ℝ) * L' = -(L' : ℝ) by ring]
    have ht := add_le_add (tailConst_le hk hρ h₁) (tailConst_le hk hρ h₂)
    have he := (Real.exp_pos (-(L' : ℝ))).le
    have hC := (coverC₀_pos hk hρ M).le
    refine dist_dataVec_le hk _ _
      (add_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (mul_nonneg hC he))
      fun θ θ' hθ hθ' =>
      (norm_dataFF_sub_le_modes hk _ _ L' hθ hθ').trans ?_
    gcongr
    unfold coverC₀
    linarith

end Covering

/-! ### Section 6: an explicit tent-bump packing inside the class -/

section Packing

/-- The tent `max 0 (r - |z - c|)`. -/
def tent (c : ℂ) (r : ℝ) (z : ℂ) : ℝ := max 0 (r - ‖z - c‖)

theorem tent_nonneg (c : ℂ) (r : ℝ) (z : ℂ) : 0 ≤ tent c r z := le_max_left _ _

theorem tent_le {r : ℝ} (hr : 0 ≤ r) (c z : ℂ) : tent c r z ≤ r :=
  max_le hr (by linarith [norm_nonneg (z - c)])

theorem lt_of_tent_ne_zero {c : ℂ} {r : ℝ} {z : ℂ} (h : tent c r z ≠ 0) : ‖z - c‖ < r := by
  by_contra hc
  push Not at hc
  exact h (max_eq_left (by linarith))

theorem tent_lipschitz (c : ℂ) (r : ℝ) (x y : ℂ) : tent c r x ≤ tent c r y + dist x y := by
  have h1 : |(r - ‖x - c‖) - (r - ‖y - c‖)| ≤ dist x y := by
    rw [show (r - ‖x - c‖) - (r - ‖y - c‖) = ‖y - c‖ - ‖x - c‖ by ring, dist_eq_norm]
    refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
    rw [show y - c - (x - c) = -(x - y) by ring, norm_neg]
  have h2 := abs_max_sub_max_le_abs (r - ‖x - c‖) (r - ‖y - c‖) 0
  rw [max_comm (r - ‖x - c‖) 0, max_comm (r - ‖y - c‖) 0] at h2
  unfold tent
  have := le_abs_self (max 0 (r - ‖x - c‖) - max 0 (r - ‖y - c‖))
  linarith

theorem continuous_tent (c : ℂ) (r : ℝ) : Continuous (tent c r) := by
  unfold tent; fun_prop

theorem tent_sub (c : ℂ) (r : ℝ) (z : ℂ) : tent c r z = tent 0 r (z - c) := by
  simp [tent]

/-- The grid half-width `s = ρ/4` and the cell radius `r = s/N`. -/
def gridS (ρ : ℝ) : ℝ := ρ / 4

/-- The centre of cell `q` of the `N × N` grid in the square `(-s, s)²`. -/
def cellCentre (ρ : ℝ) (N : ℕ) (q : Fin N × Fin N) : ℂ :=
  ⟨-gridS ρ + (2 * q.1 + 1) * (gridS ρ / N), -gridS ρ + (2 * q.2 + 1) * (gridS ρ / N)⟩

theorem two_mul_le_abs_grid {r : ℝ} (hr : 0 ≤ r) (s : ℝ) {a a' : ℕ} (h : a ≠ a') :
    2 * r ≤ |(-s + (2 * (a : ℝ) + 1) * r) - (-s + (2 * (a' : ℝ) + 1) * r)| := by
  rw [show (-s + (2 * (a : ℝ) + 1) * r) - (-s + (2 * (a' : ℝ) + 1) * r) =
    ((a : ℝ) - a') * (2 * r) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * r)]
  have h1 : (1 : ℝ) ≤ |(a : ℝ) - a'| := by
    rcases lt_or_gt_of_ne h with h | h
    · have : (a : ℝ) + 1 ≤ a' := by exact_mod_cast h
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · have : (a' : ℝ) + 1 ≤ a := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
  nlinarith

theorem gridS_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < gridS ρ := by unfold gridS; linarith

/-- Tents in different cells have disjoint (open) supports. -/
theorem tent_mul_tent_eq_zero {ρ : ℝ} (hρ : 0 < ρ) {N : ℕ} {q q' : Fin N × Fin N} (hq : q ≠ q')
    (z : ℂ) : tent (cellCentre ρ N q) (gridS ρ / N) z * tent (cellCentre ρ N q') (gridS ρ / N) z
      = 0 := by
  by_contra hne
  have h1 := lt_of_tent_ne_zero (left_ne_zero_of_mul hne)
  have h2 := lt_of_tent_ne_zero (right_ne_zero_of_mul hne)
  set r := gridS ρ / N
  have hr : 0 ≤ r := div_nonneg (gridS_pos hρ).le (Nat.cast_nonneg N)
  have hcc : ‖cellCentre ρ N q - cellCentre ρ N q'‖ < 2 * r := by
    calc _ = ‖(z - cellCentre ρ N q') - (z - cellCentre ρ N q)‖ := by congr 1; ring
      _ ≤ ‖z - cellCentre ρ N q'‖ + ‖z - cellCentre ρ N q‖ := norm_sub_le _ _
      _ < 2 * r := by linarith
  have hre := (Complex.abs_re_le_norm (cellCentre ρ N q - cellCentre ρ N q')).trans_lt hcc
  have him := (Complex.abs_im_le_norm (cellCentre ρ N q - cellCentre ρ N q')).trans_lt hcc
  simp only [cellCentre, Complex.sub_re, Complex.sub_im] at hre him
  by_cases h1q : (q.1 : ℕ) = q'.1
  · have h2q : (q.2 : ℕ) ≠ q'.2 := fun h => hq (Prod.ext (Fin.ext h1q) (Fin.ext h))
    linarith [two_mul_le_abs_grid hr (gridS ρ) h2q]
  · linarith [two_mul_le_abs_grid hr (gridS ρ) h1q]

/-- A tent of the grid vanishes off the open square `(-s, s)²`; so off `D_{2s} = D_{ρ/2}`. -/
theorem norm_lt_of_tent_ne_zero {ρ : ℝ} (hρ : 0 < ρ) {N : ℕ} (q : Fin N × Fin N) {z : ℂ}
    (h : tent (cellCentre ρ N q) (gridS ρ / N) z ≠ 0) : ‖z‖ < ρ / 2 := by
  have h1 := lt_of_tent_ne_zero h
  set r := gridS ρ / N
  have hN : (0 : ℝ) < N := by exact_mod_cast Fin.pos q.1
  have hs := gridS_pos hρ
  have hrN : r * N = gridS ρ := div_mul_cancel₀ _ hN.ne'
  have hre := (Complex.abs_re_le_norm (z - cellCentre ρ N q)).trans_lt h1
  have him := (Complex.abs_im_le_norm (z - cellCentre ρ N q)).trans_lt h1
  simp only [cellCentre, Complex.sub_re, Complex.sub_im] at hre him
  have hr : 0 < r := div_pos hs hN
  have ha : (q.1 : ℝ) + 1 ≤ N := by exact_mod_cast q.1.isLt
  have hb : (q.2 : ℝ) + 1 ≤ N := by exact_mod_cast q.2.isLt
  have ha0 : (0 : ℝ) ≤ q.1 := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ q.2 := Nat.cast_nonneg _
  have hzre : |z.re| < gridS ρ := by
    rw [abs_lt] at hre ⊢; constructor <;> nlinarith
  have hzim : |z.im| < gridS ρ := by
    rw [abs_lt] at him ⊢; constructor <;> nlinarith
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ < gridS ρ + gridS ρ := add_lt_add hzre hzim
    _ = ρ / 2 := by unfold gridS; ring

/-- The on/off grid profile `f_σ = ∑_{σ q} tent_q`. -/
def gridProfile (ρ : ℝ) (N : ℕ) (σ : Fin N × Fin N → Bool) (z : ℂ) : ℝ :=
  ∑ q, if σ q then tent (cellCentre ρ N q) (gridS ρ / N) z else 0

theorem gridTerm_nonneg (ρ : ℝ) (N : ℕ) (σ : Fin N × Fin N → Bool) (q : Fin N × Fin N)
    (z : ℂ) : 0 ≤ (if σ q then tent (cellCentre ρ N q) (gridS ρ / N) z else 0) := by
  split_ifs
  · exact tent_nonneg _ _ _
  · exact le_rfl

theorem gridProfile_nonneg (ρ : ℝ) (N : ℕ) (σ : Fin N × Fin N → Bool) (z : ℂ) :
    0 ≤ gridProfile ρ N σ z :=
  sum_nonneg fun q _ => gridTerm_nonneg ρ N σ q z

/-- If one active tent is positive at `z`, the profile is that tent. -/
theorem gridProfile_eq_single {ρ : ℝ} (hρ : 0 < ρ) {N : ℕ} (σ : Fin N × Fin N → Bool)
    {a : Fin N × Fin N} {z : ℂ} (ha : 0 < tent (cellCentre ρ N a) (gridS ρ / N) z) :
    gridProfile ρ N σ z = if σ a then tent (cellCentre ρ N a) (gridS ρ / N) z else 0 := by
  refine Fintype.sum_eq_single a fun q hq => ?_
  have h0 := tent_mul_tent_eq_zero hρ hq z
  have : tent (cellCentre ρ N q) (gridS ρ / N) z = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact h
    · exact absurd h ha.ne'
  simp [this]

theorem gridProfile_lipschitz {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) (σ : Fin N × Fin N → Bool) :
    LipschitzWith 1 (gridProfile ρ N σ) := by
  refine LipschitzWith.of_le_add fun x y => ?_
  by_cases hex : ∃ a, σ a = true ∧ 0 < tent (cellCentre ρ N a) (gridS ρ / N) x
  · obtain ⟨a, hσa, ha⟩ := hex
    rw [gridProfile_eq_single hρ σ ha]
    simp only [hσa, ↓reduceIte]
    have hy : tent (cellCentre ρ N a) (gridS ρ / N) y ≤ gridProfile ρ N σ y := by
      have := Finset.single_le_sum (fun q _ => gridTerm_nonneg ρ N σ q y) (mem_univ a)
      simpa [hσa, gridProfile] using this
    linarith [tent_lipschitz (cellCentre ρ N a) (gridS ρ / N) x y]
  · push Not at hex
    have h0 : gridProfile ρ N σ x = 0 := by
      refine sum_eq_zero fun q _ => ?_
      split_ifs with hq
      · exact le_antisymm (hex q hq) (tent_nonneg _ _ _)
      · rfl
    rw [h0]
    linarith [gridProfile_nonneg ρ N σ y, dist_nonneg (x := x) (y := y)]

theorem gridProfile_le {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) (σ : Fin N × Fin N → Bool) (z : ℂ) :
    gridProfile ρ N σ z ≤ gridS ρ / N := by
  have hr : 0 ≤ gridS ρ / N := div_nonneg (gridS_pos hρ).le (Nat.cast_nonneg N)
  by_cases hex : ∃ a, 0 < tent (cellCentre ρ N a) (gridS ρ / N) z
  · obtain ⟨a, ha⟩ := hex
    rw [gridProfile_eq_single hρ σ ha]
    split_ifs
    · exact tent_le hr _ _
    · exact hr
  · push Not at hex
    have : gridProfile ρ N σ z = 0 :=
      sum_eq_zero fun q _ => by
        have := le_antisymm (hex q) (tent_nonneg _ _ _)
        simp [this]
    rw [this]; exact hr

theorem gridProfile_eq_zero {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) (σ : Fin N × Fin N → Bool) {z : ℂ}
    (hz : ρ / 2 ≤ ‖z‖) : gridProfile ρ N σ z = 0 :=
  sum_eq_zero fun q _ => by
    have : tent (cellCentre ρ N q) (gridS ρ / N) z = 0 := by
      by_contra h; exact (norm_lt_of_tent_ne_zero hρ q h).not_ge hz
    simp [this]

end Packing

/-! ### Section 7: the packing contrasts, their class membership and `L²` separation -/

section PackingContrasts

variable {ρ : ℝ} (hρ : 0 < ρ) (L M : ℝ≥0)

/-- The amplitude `min L (M / s)`. -/
def packAmp (ρ : ℝ) (L M : ℝ≥0) : ℝ := min (L : ℝ) (M / gridS ρ)

/-- **The packing contrasts** `η_σ = i · amp · f_σ` (purely imaginary, so passive). -/
def packContrast (ρ : ℝ) (L M : ℝ≥0) (N : ℕ) (σ : Fin N × Fin N → Bool) (z : ℂ) : ℂ :=
  ((packAmp ρ L M * gridProfile ρ N σ z : ℝ) : ℂ) * Complex.I

include hρ in
theorem packAmp_nonneg : 0 ≤ packAmp ρ L M :=
  le_min L.2 (div_nonneg M.2 (gridS_pos hρ).le)

include hρ in
theorem inClass_packContrast {N : ℕ} (hN : 1 ≤ N) (σ : Fin N × Fin N → Bool) :
    InClass ρ L M (packContrast ρ L M N σ) := by
  have hA := packAmp_nonneg hρ L M
  have hlipf := gridProfile_lipschitz hρ N σ
  have hlip : LipschitzWith L (packContrast ρ L M N σ) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, packContrast, packContrast, ← sub_mul, norm_mul, Complex.norm_I, mul_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul,
      abs_of_nonneg hA]
    have h1 : |gridProfile ρ N σ x - gridProfile ρ N σ y| ≤ dist x y := by
      have := hlipf.dist_le_mul x y
      rwa [NNReal.coe_one, one_mul, Real.dist_eq] at this
    exact mul_le_mul (min_le_left _ _) h1 (abs_nonneg _) L.2
  have hzero : ∀ z : ℂ, ρ / 2 ≤ ‖z‖ → packContrast ρ L M N σ z = 0 := fun z hz => by
    rw [packContrast, gridProfile_eq_zero hρ N σ hz, mul_zero, Complex.ofReal_zero, zero_mul]
  have hcs : HasCompactSupport (packContrast ρ L M N σ) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (ρ / 2)) fun z hz => hzero z (by
      rw [mem_closedBall, dist_zero_right, not_le] at hz; exact hz.le)
  have hts : tsupport (packContrast ρ L M N σ) ⊆ BukhgeimCauchyTransform2D.disc ρ := by
    refine (closure_minimal (fun z hz => ?_) isClosed_closedBall).trans
      (closedBall_subset_ball (by linarith : ρ / 2 < ρ))
    rw [mem_closedBall, dist_zero_right]
    by_contra h
    exact hz (hzero z (not_le.mp h).le)
  refine ⟨⟨⟨L, hlip⟩, hcs, hts⟩, hlip, fun z => ?_, fun z => ?_⟩
  · rw [packContrast, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hA (gridProfile_nonneg ρ N σ z))]
    have hs := gridS_pos hρ
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h1 : gridProfile ρ N σ z ≤ gridS ρ := (gridProfile_le hρ N σ z).trans
      (div_le_self hs.le hN')
    calc packAmp ρ L M * gridProfile ρ N σ z ≤ M / gridS ρ * gridS ρ :=
          mul_le_mul (min_le_right _ _) h1 (gridProfile_nonneg ρ N σ z)
            (div_nonneg M.2 hs.le)
      _ = M := div_mul_cancel₀ _ hs.ne'
  · rw [packContrast, Complex.mul_I_im, Complex.ofReal_re]
    exact mul_nonneg hA (gridProfile_nonneg ρ N σ z)

end PackingContrasts

/-! ### Section 8: `L²` separation of the packing -/

section Separation

theorem norm_toLp_sq {f : ℂ → ℂ} (hf : MemLp f 2 (volume : Measure ℂ)) :
    ‖hf.toLp f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  refine integral_congr_ae (hf.coeFn_toLp.mono fun z hz => ?_)
  simp only
  rw [hz, inner_self_eq_norm_sq]

variable {ρ : ℝ} {L M : ℝ≥0}

/-- **The `L²` metric on the class:** `dist([η₁], [η₂])² = ∫ |η₁ - η₂|²`. -/
theorem dist_toE_sq {η₁ η₂ : ℂ → ℂ} (h₁ : InClass ρ L M η₁) (h₂ : InClass ρ L M η₂) :
    dist (toE h₁) (toE h₂) ^ 2 = ∫ z, ‖η₁ z - η₂ z‖ ^ 2 := by
  rw [dist_eq_norm, toE, toE, ← MemLp.toLp_sub, norm_toLp_sq]
  rfl

theorem dist_toE_eq_sqrt {η₁ η₂ : ℂ → ℂ} (h₁ : InClass ρ L M η₁) (h₂ : InClass ρ L M η₂) :
    dist (toE h₁) (toE h₂) = Real.sqrt (∫ z, ‖η₁ z - η₂ z‖ ^ 2) := by
  rw [← dist_toE_sq h₁ h₂, Real.sqrt_sq dist_nonneg]

theorem hasCompactSupport_tent (c : ℂ) (r : ℝ) : HasCompactSupport (fun z => tent c r z ^ 2) :=
  HasCompactSupport.intro (isCompact_closedBall c r) fun z hz => by
    rw [mem_closedBall, dist_eq_norm, not_le] at hz
    have : tent c r z = 0 := max_eq_left (by linarith)
    simp [this]

theorem integrable_tent_sq (c : ℂ) (r : ℝ) : Integrable (fun z => tent c r z ^ 2) :=
  ((continuous_tent c r).pow 2).integrable_of_hasCompactSupport (hasCompactSupport_tent c r)

theorem integral_tent_sq (c : ℂ) (r : ℝ) :
    ∫ z, tent c r z ^ 2 = ∫ z, tent 0 r z ^ 2 := by
  simp_rw [tent_sub c r]
  exact integral_sub_right_eq_self (fun z => tent 0 r z ^ 2) c

/-- **Mass of one tent:** `∫ tent² ≥ π r⁴ / 16`. -/
theorem integral_tent_sq_ge {r : ℝ} (hr : 0 < r) :
    Real.pi * r ^ 4 / 16 ≤ ∫ z, tent 0 r z ^ 2 := by
  set B := Metric.ball (0 : ℂ) (r / 2)
  have hB : MeasurableSet B := measurableSet_ball
  have hint : Integrable (B.indicator fun _ => (r / 2) ^ 2) :=
    (integrable_indicator_iff hB).mpr (integrableOn_const (measure_ball_lt_top.ne))
  have hle : ∀ z, B.indicator (fun _ => (r / 2) ^ 2) z ≤ tent 0 r z ^ 2 := fun z => by
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz]
      have hz' : ‖z‖ < r / 2 := by simpa [B] using hz
      have : r / 2 ≤ tent 0 r z := by
        unfold tent; rw [sub_zero]; exact le_max_of_le_right (by linarith)
      exact pow_le_pow_left₀ (by linarith) this 2
    · rw [indicator_of_notMem hz]; positivity
  have h1 := integral_mono hint (integrable_tent_sq 0 r) hle
  rw [integral_indicator_const _ hB, smul_eq_mul, measureReal_def] at h1
  simp only [B, Complex.volume_ball] at h1
  have hv : (ENNReal.ofReal (r / 2) ^ 2 * (NNReal.pi : ℝ≥0∞)).toReal = (r / 2) ^ 2 * Real.pi := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith),
      ENNReal.coe_toReal, NNReal.coe_real_pi]
  rw [hv] at h1
  linarith [show (r / 2) ^ 2 * Real.pi * (r / 2) ^ 2 = Real.pi * r ^ 4 / 16 by ring]

variable (hρ : 0 < ρ) (L M)

/-- The cell index equivalence `Fin N × Fin N ≃ Fin (N * N)`. -/
def cellEquiv (N : ℕ) : Fin N × Fin N ≃ Fin (N * N) := finProdFinEquiv

include hρ in
/-- **Pointwise orthogonality of the grid:** `(f_σ - f_σ')² = ∑_{σ q ≠ σ' q} tent_q²`. -/
theorem sq_gridProfile_sub {N : ℕ} (σ σ' : Fin N × Fin N → Bool) (z : ℂ) :
    (gridProfile ρ N σ z - gridProfile ρ N σ' z) ^ 2 =
      ∑ q, (if σ q ≠ σ' q then 1 else 0) * tent (cellCentre ρ N q) (gridS ρ / N) z ^ 2 := by
  by_cases hex : ∃ a, 0 < tent (cellCentre ρ N a) (gridS ρ / N) z
  · obtain ⟨a, ha⟩ := hex
    rw [gridProfile_eq_single hρ σ ha, gridProfile_eq_single hρ σ' ha]
    rw [Fintype.sum_eq_single a fun q hq => by
      have h0 := tent_mul_tent_eq_zero hρ hq z
      have : tent (cellCentre ρ N q) (gridS ρ / N) z = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · exact h
        · exact absurd h ha.ne'
      simp [this]]
    cases σ a <;> cases σ' a <;> simp
  · push Not at hex
    have h0 : ∀ q, tent (cellCentre ρ N q) (gridS ρ / N) z = 0 := fun q =>
      le_antisymm (hex q) (tent_nonneg _ _ _)
    simp [gridProfile, h0]

include hρ in
/-- **`L²` distance of two packing contrasts:**
`∫ |η_σ - η_σ'|² = amp² · #{q : σ q ≠ σ' q} · ∫ tent²`. -/
theorem integral_packContrast_sub {N : ℕ} (σ σ' : Fin N × Fin N → Bool) :
    ∫ z, ‖packContrast ρ L M N σ z - packContrast ρ L M N σ' z‖ ^ 2 =
      packAmp ρ L M ^ 2 * (∑ q, (if σ q ≠ σ' q then (1 : ℝ) else 0)) *
        ∫ z, tent 0 (gridS ρ / N) z ^ 2 := by
  have hpt : ∀ z, ‖packContrast ρ L M N σ z - packContrast ρ L M N σ' z‖ ^ 2 =
      packAmp ρ L M ^ 2 * ∑ q, (if σ q ≠ σ' q then 1 else 0) *
        tent (cellCentre ρ N q) (gridS ρ / N) z ^ 2 := fun z => by
    rw [packContrast, packContrast, ← sub_mul, norm_mul, Complex.norm_I, mul_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← mul_sub, mul_pow,
      sq_gridProfile_sub hρ]
  simp_rw [hpt]
  rw [integral_const_mul, integral_finsetSum _ fun q _ =>
    (integrable_tent_sq _ _).const_mul _]
  simp_rw [integral_const_mul, integral_tent_sq, ← sum_mul]
  ring

/-- Hamming distance (AF5a). -/
local notation "hamD" => MandacheMetricEntropyOptimality.hammingDist

/-- The packing contrast attached to a codeword `τ : Fin (N * N) → Bool`. -/
def packσ {N : ℕ} (τ : Fin (N * N) → Bool) : Fin N × Fin N → Bool := τ ∘ cellEquiv N

theorem sum_ne_eq_hammingDist {N : ℕ} (τ τ' : Fin (N * N) → Bool) :
    (∑ q, (if packσ τ q ≠ packσ τ' q then (1 : ℝ) else 0)) = (hamD τ τ' : ℝ) := by
  rw [MandacheMetricEntropyOptimality.hammingDist, Finset.card_filter, Nat.cast_sum]
  refine (Fintype.sum_equiv (cellEquiv N) _ _ fun q => ?_)
  simp only [packσ, Function.comp_apply]
  by_cases h : τ (cellEquiv N q) = τ' (cellEquiv N q) <;> simp [h]

/-- The packet separation scale `a = amp r² √π / 4`, `r = s / N`. -/
def packA (ρ : ℝ) (L M : ℝ≥0) (N : ℕ) : ℝ :=
  packAmp ρ L M * (gridS ρ / N) ^ 2 * Real.sqrt Real.pi / 4

include hρ in
theorem sq_packA_mul_le {N : ℕ} (hN : 1 ≤ N) (τ τ' : Fin (N * N) → Bool) :
    packA ρ L M N ^ 2 * (hamD τ τ' : ℝ) ≤
      dist (toE (inClass_packContrast hρ L M hN (packσ τ)))
        (toE (inClass_packContrast hρ L M hN (packσ τ'))) ^ 2 := by
  rw [dist_toE_sq, integral_packContrast_sub L M hρ, sum_ne_eq_hammingDist]
  have hr : 0 < gridS ρ / N := div_pos (gridS_pos hρ) (by exact_mod_cast hN)
  have hI := integral_tent_sq_ge hr
  have hA2 : packA ρ L M N ^ 2 = packAmp ρ L M ^ 2 * (Real.pi * (gridS ρ / N) ^ 4 / 16) := by
    rw [packA, div_pow, mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
  rw [hA2]
  have hh : (0 : ℝ) ≤ hamD τ τ' := Nat.cast_nonneg _
  have := sq_nonneg (packAmp ρ L M)
  calc packAmp ρ L M ^ 2 * (Real.pi * (gridS ρ / N) ^ 4 / 16) * (hamD τ τ' : ℝ)
      = packAmp ρ L M ^ 2 * (hamD τ τ' : ℝ) * (Real.pi * (gridS ρ / N) ^ 4 / 16) := by
        ring
    _ ≤ packAmp ρ L M ^ 2 * (hamD τ τ' : ℝ) * ∫ z, tent 0 (gridS ρ / N) z ^ 2 :=
        mul_le_mul_of_nonneg_left hI (by positivity)

end Separation

/-! ### Section 9: the packing family and the explicit constants -/

section Assembly

variable {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (L M : ℝ≥0)

theorem packAmp_pos (hL : 0 < L) (hM : 0 < M) (hρ : 0 < ρ) : 0 < packAmp ρ L M :=
  lt_min hL (div_pos hM (gridS_pos hρ))

theorem packA_pos (hL : 0 < L) (hM : 0 < M) (hρ : 0 < ρ) {N : ℕ} (hN : 1 ≤ N) :
    0 < packA ρ L M N := by
  have := packAmp_pos L M hL hM hρ
  have := gridS_pos hρ
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold packA; positivity

include hρ in
theorem exists_packing (hL : 0 < L) (hM : 0 < M) {n : ℕ} (hn : 3 ≤ n) :
    ∃ S : Finset ContrastSpace, (S : Set ContrastSpace) ⊆ Kset ρ L M ∧
      2 ^ (n * n / 4) ≤ S.card ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        packA ρ L M n * Real.sqrt (((n * n : ℕ) : ℝ) / 8) ≤ dist x y := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨S, hS, hcard, hsep⟩ := exists_orthogonal_packet_packing (n * n)
    (fun τ => toE (inClass_packContrast hρ L M hn1 (packσ τ))) (packA_pos L M hL hM hρ hn1)
    (sq_packA_mul_le L M hρ hn1)
  refine ⟨S, hS.trans ?_, hcard, hsep⟩
  rintro _ ⟨τ, rfl⟩
  exact ⟨_, _, rfl⟩

/-- **The packings** `S n ⊆ K` (`n ≥ 3`). -/
def packSet (hρ : 0 < ρ) (L M : ℝ≥0) (hL : 0 < L) (hM : 0 < M) (n : ℕ) :
    Finset ContrastSpace :=
  if h : 3 ≤ n then (exists_packing hρ L M hL hM h).choose else ∅

/-- The packing separation constant `c₂ = amp √π s² / 12`. -/
def packSep (ρ : ℝ) (L M : ℝ≥0) : ℝ := packAmp ρ L M * Real.sqrt Real.pi * gridS ρ ^ 2 / 12

include hρ in
theorem packSep_pos (hL : 0 < L) (hM : 0 < M) : 0 < packSep ρ L M := by
  have := packAmp_pos L M hL hM hρ
  have := gridS_pos hρ
  unfold packSep; positivity

include hρ in
theorem packSep_le (hL : 0 < L) (hM : 0 < M) {n : ℕ} (hn : 3 ≤ n) :
    packSep ρ L M * (n : ℝ) ^ (-1 : ℝ) ≤
      packA ρ L M n * Real.sqrt (((n * n : ℕ) : ℝ) / 8) := by
  have hA := packAmp_pos L M hL hM hρ
  have hs := gridS_pos hρ
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsq : (n : ℝ) / 3 ≤ Real.sqrt (((n * n : ℕ) : ℝ) / 8) := by
    refine Real.le_sqrt_of_sq_le ?_
    push_cast
    nlinarith
  rw [Real.rpow_neg_one]
  calc packSep ρ L M * (n : ℝ)⁻¹ = packA ρ L M n * ((n : ℝ) / 3) := by
        unfold packSep packA
        field_simp
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (packA_pos L M hL hM hρ (by omega)).le

theorem exp_le_two_pow {n : ℕ} (hn : 3 ≤ n) :
    Real.exp (Real.log 2 / 8 * (n : ℝ) ^ (2 : ℝ)) ≤ ((2 ^ (n * n / 4) : ℕ) : ℝ) := by
  set t := n * n with ht
  have ht9 : 9 ≤ t := by rw [ht]; nlinarith
  have h8 : t ≤ 8 * (t / 4) := by omega
  have hcast : (n : ℝ) ^ (2 : ℝ) = (t : ℝ) := by
    rw [Real.rpow_two, ht]; push_cast; ring
  rw [hcast]
  push_cast
  rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ (t / 4)), Real.log_pow]
  refine Real.exp_le_exp.mpr ?_
  have h8' : (t : ℝ) ≤ 8 * ((t / 4 : ℕ) : ℝ) := by exact_mod_cast h8
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  nlinarith

/-- The covering exponent `C₃ = C_cov + 1`. -/
def coverC₃ (k : ℝ) (hρ : 0 < ρ) (M : ℝ≥0) : ℝ := coverConst k hρ M + 1

/-- The covering scale `C₄ = 2 C₀ e`. -/
def mandacheC₄ (k : ℝ) (hρ : 0 < ρ) (M : ℝ≥0) : ℝ := 2 * coverC₀ k hρ M * Real.exp 1

/-- **The explicit lower-bound constant** `c_out` (AF5a `entropyLogConst` with
`c₁ = log 2 / 8`, `c₂ = packSep`, `C₃ = coverC₃`, `α = 1`, `p = 2`). -/
def mandacheConst2D (k : ℝ) (hρ : 0 < ρ) (L M : ℝ≥0) : ℝ :=
  entropyLogConst (Real.log 2 / 8) (packSep ρ L M) (coverC₃ k hρ M) 1 2

/-- **The explicit noise threshold** `δ₀` (AF5a `entropyNoiseThreshold`, `n₀ = 3`, `q = 5`). -/
def mandacheNoise2D (k : ℝ) (hρ : 0 < ρ) (M : ℝ≥0) : ℝ :=
  entropyNoiseThreshold 3 (Real.log 2 / 8) (coverC₃ k hρ M) (mandacheC₄ k hρ M) 2 5
    (coverC₀ k hρ M)

theorem coverC₃_pos : 0 < coverC₃ k hρ M := by
  have := expDecayCoverConst_nonneg 1 4 (classCoef k hρ M) 1 (coverC₀ k hρ M) one_pos
  unfold coverC₃ coverConst; linarith

include hk in
theorem mandacheC₄_pos : 0 < mandacheC₄ k hρ M := by
  have := coverC₀_pos hk hρ M
  unfold mandacheC₄; positivity

theorem mandacheConst2D_pos (hL : 0 < L) (hM : 0 < M) : 0 < mandacheConst2D k hρ L M :=
  entropyLogConst_pos (by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
    (packSep_pos hρ L M hL hM) (coverC₃_pos hρ M)

include hk in
theorem mandacheNoise2D_pos : 0 < mandacheNoise2D k hρ M :=
  entropyNoiseThreshold_pos 3 (mandacheC₄_pos hk hρ M) (coverC₀_pos hk hρ M)

theorem hcov_fwd {δ : ℝ} (hδ0 : 0 < δ) (hδle : δ ≤ coverC₀ k hρ M) :
    ∃ N : ℕ, HasDiamPartition (fwd hk ρ L M) (Kset ρ L M) δ N ∧
      (N : ℝ) ≤ Real.exp (coverC₃ k hρ M *
        (Real.log (mandacheC₄ k hρ M / δ)) ^ (5 : ℝ)) := by
  obtain ⟨N, hpart, hN⟩ := exists_partition_fwd hk (L := L) hρ hδ0 hδle
  refine ⟨N, hpart, hN.trans (Real.exp_le_exp.mpr ?_)⟩
  have hC₀ := coverC₀_pos hk hρ M
  have hu : 0 ≤ Real.log (2 * coverC₀ k hρ M * Real.exp 1 / δ) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hδ0, one_mul]
    have h1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    nlinarith
  have h5 : (Real.log (mandacheC₄ k hρ M / δ)) ^ (5 : ℝ) =
      (Real.log (2 * coverC₀ k hρ M * Real.exp 1 / δ)) ^ (4 + 1) := by
    rw [mandacheC₄, show (5 : ℝ) = ((4 + 1 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h5, coverC₃]
  nlinarith [pow_nonneg hu (4 + 1)]

include hk in
theorem log_C₄_div_pos {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ mandacheNoise2D k hρ M) :
    0 < Real.log (mandacheC₄ k hρ M / δ) := by
  have hle : δ ≤ coverC₀ k hρ M := hδ.trans (min_le_left _ _)
  have hC₀ := coverC₀_pos hk hρ M
  refine Real.log_pos ?_
  rw [lt_div_iff₀ hδ0, one_mul, mandacheC₄]
  have h1 : (1 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
  nlinarith

/-- **Abstract nonlinear Mandache bound for the 2D far-field map** (AF5a engine applied). -/
theorem fwd_log_minimax (hL : 0 < L) (hM : 0 < M) {δ : ℝ} (hδ0 : 0 < δ)
    (hδle : δ ≤ mandacheNoise2D k hρ M) :
    ∃ x₁ ∈ Kset ρ L M, ∃ x₂ ∈ Kset ρ L M, x₁ ≠ x₂ ∧
      dist (fwd hk ρ L M x₁) (fwd hk ρ L M x₂) ≤ δ ∧
      mandacheConst2D k hρ L M * (Real.log (mandacheC₄ k hρ M / δ)) ^ (-(1 * 5 / 2 : ℝ)) ≤
        dist x₁ x₂ ∧
      ∀ ℛ : DataSpace → ContrastSpace,
        (mandacheConst2D k hρ L M / 2) * (Real.log (mandacheC₄ k hρ M / δ)) ^ (-(1 * 5 / 2 : ℝ))
          ≤ max (dist (ℛ (fwd hk ρ L M x₁)) x₁) (dist (ℛ (fwd hk ρ L M x₁)) x₂) := by
  refine mandache_entropy_log_minimax_lower_bound (fwd hk ρ L M) (Kset ρ L M)
    (packSet hρ L M hL hM) (n₀ := 3)
    (by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)]) (packSep_pos hρ L M hL hM)
    one_pos two_pos (coverC₃_pos hρ M) (mandacheC₄_pos hk hρ M) (by norm_num)
    (coverC₀_pos hk hρ M) ?_ ?_ ?_ (fun δ' h0 h1 => hcov_fwd hk hρ L M h0 h1) hδ0 hδle
  · intro n hn
    rw [packSet, dite_eq_left_of_eq_true (eq_true hn)]
    exact (exists_packing hρ L M hL hM hn).choose_spec.1
  · intro n hn x₁ hx₁ x₂ hx₂ hne
    rw [packSet, dite_eq_left_of_eq_true (eq_true hn)] at hx₁ hx₂
    exact (packSep_le hρ L M hL hM hn).trans
      ((exists_packing hρ L M hL hM hn).choose_spec.2.2 x₁ hx₁ x₂ hx₂ hne)
  · intro n hn
    rw [packSet, dite_eq_left_of_eq_true (eq_true hn)]
    refine (exp_le_two_pow hn).trans ?_
    exact_mod_cast (exists_packing hρ L M hL hM hn).choose_spec.2.1

end Assembly

/-! ### Section 10: the capstones -/

section Capstones

variable {k ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ) (L M : ℝ≥0) (hL : 0 < L) (hM : 0 < M)

include hρ hL hM in
/-- **2D nonlinear physical Mandache lower bound (full aperture `S¹ × S¹`).** For every noise
level `0 < δ ≤ mandacheNoise2D` there are two contrasts `η₁, η₂` of the class (Lipschitz `L`,
compactly supported in `D_ρ`, `|ηⱼ| ≤ M`, passive) whose **actual nonlinear** far fields
(Lippmann–Schwinger total fields, plane-wave incidence) differ by at most `δ` everywhere on
`S¹ × S¹`, while `(∫ |η₁ - η₂|²)^{1/2} ≥ c (log (C₄/δ))^{-5/2}`; and every reconstruction map
`ℛ` from far-field data makes an error `≥ (c/2) (log (C₄/δ))^{-5/2}` on one of them. -/
theorem mandache2D_log_lower_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ mandacheNoise2D k hρ M) :
    ∃ η₁ η₂ : ℂ → ℂ, ∃ h₁ : InClass ρ L M η₁, ∃ h₂ : InClass ρ L M η₂,
      (∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
        ‖ffData2D hk ρ η₁ θ θ' - ffData2D hk ρ η₂ θ θ'‖ ≤ δ) ∧
      mandacheConst2D k hρ L M * (Real.log (mandacheC₄ k hρ M / δ)) ^ (-(5 / 2 : ℝ)) ≤
        Real.sqrt (∫ z, ‖η₁ z - η₂ z‖ ^ 2) ∧
      ∀ ℛ : (R2 → R2 → ℂ) → ContrastSpace,
        (mandacheConst2D k hρ L M / 2) * (Real.log (mandacheC₄ k hρ M / δ)) ^ (-(5 / 2 : ℝ)) ≤
          max (dist (ℛ (ffData2D hk ρ η₁)) (toE h₁)) (dist (ℛ (ffData2D hk ρ η₁)) (toE h₂)) := by
  obtain ⟨x₁, hx₁, x₂, hx₂, _, hF, hsep, _⟩ := fwd_log_minimax hk hρ L M hL hM hδ0 hδ
  obtain ⟨η₁, h₁, e₁, F₁⟩ := fwd_spec hk hx₁
  obtain ⟨η₂, h₂, e₂, F₂⟩ := fwd_spec hk hx₂
  have h52 : (-(1 * 5 / 2 : ℝ)) = -(5 / 2 : ℝ) := by norm_num
  rw [h52] at hsep
  have hsep' : mandacheConst2D k hρ L M * (Real.log (mandacheC₄ k hρ M / δ)) ^ (-(5 / 2 : ℝ))
      ≤ dist (toE h₁) (toE h₂) := by rw [← e₁, ← e₂]; exact hsep
  refine ⟨η₁, η₂, h₁, h₂, fun θ θ' hθ hθ' => ?_, ?_, fun ℛ => ?_⟩
  · have := norm_dataFF_sub_le_dist hk (contrastLp ρ η₁) (contrastLp ρ η₂) hθ hθ'
    rw [← F₁, ← F₂] at this
    exact this.trans hF
  · rwa [← dist_toE_eq_sqrt h₁ h₂]
  · have htri := dist_triangle_left (toE h₁) (toE h₂) (ℛ (ffData2D hk ρ η₁))
    have hm1 := le_max_left (dist (ℛ (ffData2D hk ρ η₁)) (toE h₁))
      (dist (ℛ (ffData2D hk ρ η₁)) (toE h₂))
    have hm2 := le_max_right (dist (ℛ (ffData2D hk ρ η₁)) (toE h₁))
      (dist (ℛ (ffData2D hk ρ η₁)) (toE h₂))
    linarith

include hρ hL hM in
/-- **Squared form**, matching the `∫ |η₁ - η₂|²` of the 2D upper bounds. -/
theorem mandache2D_log_lower_bound_sq {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ mandacheNoise2D k hρ M) :
    ∃ η₁ η₂ : ℂ → ℂ, InClass ρ L M η₁ ∧ InClass ρ L M η₂ ∧
      (∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
        ‖ffData2D hk ρ η₁ θ θ' - ffData2D hk ρ η₂ θ θ'‖ ≤ δ) ∧
      (mandacheConst2D k hρ L M * (Real.log (mandacheC₄ k hρ M / δ)) ^ (-(5 / 2 : ℝ))) ^ 2 ≤
        ∫ z, ‖η₁ z - η₂ z‖ ^ 2 := by
  obtain ⟨η₁, η₂, h₁, h₂, hd, hs, _⟩ := mandache2D_log_lower_bound hk hρ L M hL hM hδ0 hδ
  refine ⟨η₁, η₂, h₁, h₂, hd, ?_⟩
  have h0 : 0 ≤ mandacheConst2D k hρ L M * (Real.log (mandacheC₄ k hρ M / δ)) ^ (-(5 / 2 : ℝ)) :=
    mul_nonneg (mandacheConst2D_pos hρ L M hL hM).le
      (Real.rpow_nonneg (log_C₄_div_pos hk hρ M hδ0 hδ).le _)
  have hI : 0 ≤ ∫ z, ‖η₁ z - η₂ z‖ ^ 2 := integral_nonneg fun z => by positivity
  calc _ ≤ Real.sqrt (∫ z, ‖η₁ z - η₂ z‖ ^ 2) ^ 2 := pow_le_pow_left₀ h0 hs 2
    _ = _ := Real.sq_sqrt hI

include hρ hL hM in
/-- **No Hölder stability (full aperture).** No constant `C ≥ 0` and exponent `γ > 0` give
`(∫ |η₁ - η₂|²)^{1/2} ≤ C δ^γ` for all class contrasts whose actual nonlinear far fields differ
by at most `δ` on `S¹ × S¹`. -/
theorem mandache2D_no_holder {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ) :
    ¬ ∀ η₁ η₂ : ℂ → ℂ, InClass ρ L M η₁ → InClass ρ L M η₂ → ∀ δ : ℝ, 0 ≤ δ →
      (∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
        ‖ffData2D hk ρ η₁ θ θ' - ffData2D hk ρ η₂ θ θ'‖ ≤ δ) →
      Real.sqrt (∫ z, ‖η₁ z - η₂ z‖ ^ 2) ≤ C * δ ^ γ := by
  intro H
  obtain ⟨δ, hδ0, hδle, hlt⟩ := exists_delta_holder_lt_log (mandacheConst2D_pos hρ L M hL hM)
    (by norm_num : (0 : ℝ) < 5 / 2) (mandacheC₄_pos hk hρ M) hC hγ (mandacheNoise2D_pos hk hρ M)
  obtain ⟨η₁, η₂, h₁, h₂, hd, hs, _⟩ := mandache2D_log_lower_bound hk hρ L M hL hM hδ0 hδle
  exact absurd (hs.trans (H η₁ η₂ h₁ h₂ δ hδ0.le hd)) (not_le.mpr (by simpa using hlt))

include hρ hL hM in
/-- **2D nonlinear Mandache lower bound from open arcs.** For incident directions in any open
arc `{|θ - p| < ε}` and observation directions in any open arc `{|θ' - p'| < ε'}` of `S¹`, the
same pairs: arc data within `δ`, contrasts `≥ c (log (C₄/δ))^{-5/2}` apart in `L²`. -/
theorem mandache2D_arcs_log_lower_bound (p p' : R2) (ε ε' : ℝ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ mandacheNoise2D k hρ M) :
    ∃ η₁ η₂ : ℂ → ℂ, InClass ρ L M η₁ ∧ InClass ρ L M η₂ ∧
      (∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → dist θ p < ε → dist θ' p' < ε' →
        ‖ffData2D hk ρ η₁ θ θ' - ffData2D hk ρ η₂ θ θ'‖ ≤ δ) ∧
      mandacheConst2D k hρ L M * (Real.log (mandacheC₄ k hρ M / δ)) ^ (-(5 / 2 : ℝ)) ≤
        Real.sqrt (∫ z, ‖η₁ z - η₂ z‖ ^ 2) := by
  obtain ⟨η₁, η₂, h₁, h₂, hd, hs, _⟩ := mandache2D_log_lower_bound hk hρ L M hL hM hδ0 hδ
  exact ⟨η₁, η₂, h₁, h₂, fun θ θ' hθ hθ' _ _ => hd θ θ' hθ hθ', hs⟩

include hρ hL hM in
/-- **No Hölder stability from open arcs.** -/
theorem mandache2D_arcs_no_holder (p p' : R2) (ε ε' : ℝ) {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ) :
    ¬ ∀ η₁ η₂ : ℂ → ℂ, InClass ρ L M η₁ → InClass ρ L M η₂ → ∀ δ : ℝ, 0 ≤ δ →
      (∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 → dist θ p < ε → dist θ' p' < ε' →
        ‖ffData2D hk ρ η₁ θ θ' - ffData2D hk ρ η₂ θ θ'‖ ≤ δ) →
      Real.sqrt (∫ z, ‖η₁ z - η₂ z‖ ^ 2) ≤ C * δ ^ γ := fun H =>
  mandache2D_no_holder hk hρ L M hL hM hC hγ fun η₁ η₂ h₁ h₂ δ hδ hd =>
    H η₁ η₂ h₁ h₂ δ hδ fun θ θ' hθ hθ' _ _ => hd θ θ' hθ hθ'

include hρ hL hM in
/-- **Logarithmic stability is sharp in type (2D, full aperture).** For `0 < δ` below both
noise levels, on the class (Lipschitz `L`, `|η| ≤ M`, passive, supported in `D_ρ`):
every two contrasts whose actual far fields differ by `≤ δ` on `S¹ × S¹` satisfy the explicit
#854 upper bound `∫ |η₁ - η₂|² ≤ C (log 1/δ)^{-1/22}`, and two of them with far fields `≤ δ`
apart satisfy the lower bound `∫ |η₁ - η₂|² ≥ (c (log (C₄/δ))^{-5/2})²`. No Hölder rate is
possible (`mandache2D_no_holder`). -/
theorem logType_sharp2D {δ : ℝ} (hδ0 : 0 < δ) (hδ₁ : δ ≤ mandacheNoise2D k hρ M)
    (hδ₂ : δ ≤ explicitNoiseLevel2D hk hρ M) :
    (∀ η₁ η₂ : ℂ → ℂ, InClass ρ L M η₁ → InClass ρ L M η₂ →
      (∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
        ‖ffData2D hk ρ η₁ θ θ' - ffData2D hk ρ η₂ θ θ'‖ ≤ δ) →
      ∫ z, ‖η₁ z - η₂ z‖ ^ 2 ≤
        explicitStabilityConst2D hk hρ L M * (Real.log δ⁻¹) ^ (-(1 / 22 : ℝ))) ∧
    ∃ η₁ η₂ : ℂ → ℂ, InClass ρ L M η₁ ∧ InClass ρ L M η₂ ∧
      (∀ θ θ' : R2, ‖θ‖ = 1 → ‖θ'‖ = 1 →
        ‖ffData2D hk ρ η₁ θ θ' - ffData2D hk ρ η₂ θ θ'‖ ≤ δ) ∧
      (mandacheConst2D k hρ L M * (Real.log (mandacheC₄ k hρ M / δ)) ^ (-(5 / 2 : ℝ))) ^ 2 ≤
        ∫ z, ‖η₁ z - η₂ z‖ ^ 2 :=
  ⟨fun η₁ η₂ h₁ h₂ hd => integral_norm_sq_sub_le_log_rate_explicit_const hk hρ L M η₁ η₂
      h₁.lipc h₂.lipc h₁.lip h₂.lip h₁.bound h₂.bound h₁.passive h₂.passive δ hδ0 hδ₂ hd,
    mandache2D_log_lower_bound_sq hk hρ L M hL hM hδ0 hδ₁⟩

end Capstones

end MathlibExt.Analysis.Scattering.MandacheNonlinearOptimality2D
