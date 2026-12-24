/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NoisyDataOnlyLimitedAperture3D

/-!
# Choice-free cap-to-sphere continuation of far-field data (3D, passive media)

`NoisyDataOnlyLimitedAperture3D` (#858) reads noisy far-field data `A` on open caps
`C₁ × C₂ = (B(p₁, ε₁) ∩ S²) × (B(p₂, ε₂) ∩ S²)` through `fitSelect`, a choice-based
selection of a contrast whose far field fits the data on the caps. This file replaces that step
by an **explicit, choice-free continuation map** `capContinueChoiceFree` from finitely many cap
samples to a polynomial on `R3 × R3`, with an explicit accuracy bound on `S² × S²` and a rate
tending to zero.

## The map

* **Family.** `polyFF c (ω, θ) = ∑_{a,b} c_{ab} m_a(-ω) m_b(θ)`, where `m_a` runs over the
  scaled monomials `(kR)^n / n! · ∏_{j<n} v_{ι j}` indexed by words `ι : Fin n → Fin 3`, `n < N`.
* **Samples.** `capIdx p ε h n`: the grid points `h ℤ³ ∩ [-nh, nh]³`, radially projected to
  `S²`, that land in the open cap `B(p, ε)` (a `Finset.filter`; no selection).
* **Fit.** The net `coeffNet N m` of coefficient vectors with entries in `τ (ℤ + iℤ)`,
  `|Re|, |Im| ≤ mτ` (a `Fintype.piFinset`). `fitSet` keeps the net points whose maximal
  misfit `capMisfit` over the sample pairs is `≤ thr`, and `capContinueChoiceFree` returns the
  **average** of `polyFF c` over the fit set (`0` if it is empty). This is a finite, exhaustive
  (Ivanov-type) regression on an explicit net: no choice operator, existential witness
  extraction, Hilbert epsilon or unbounded search occurs in any definition.
* **Schedule.** `capParams δ`: `N = ⌈2kR⌉ + ⌈1/δ⌉`, `τ = δ`, `m = ⌈coeffBound / δ⌉`,
  `h = min (min δ (1/4)) (min ε₁ ε₂ / 8)`, `n = ⌈1/h⌉ + 1`,
  `thr = δ + approxErr N + 2δ e^{6kR}`; `capContinue δ = capContinueChoiceFree (capParams δ)`.

## Why it is accurate

1. `exists_polyFF_approx`: Taylor-expanding both plane waves in `L²(X)`
   (`norm_planeWaveL2_sub_taylorL2_le`) in `A_η(ω, θ) = (k²/4π) ⟨e_{-ω}, η U₀ e_θ⟩` gives
   coefficients `|c*| ≤ coeffBound` with `|A_η - P_{c*}| ≤ approxErr N`, `approxErr N → 0`.
2. Rounding `c*` to the net (`exists_coeffNet_near`) passes the misfit test, so the fit set is
   nonempty. Every member is `thr + δ + approxErr`-close to `P_{c*}` at the samples, hence
   (Lipschitz bound `norm_polyFF_sub_le`, fill property `exists_capIdx_near`) `capArcErr`-close
   to `A_η` on the closed half-caps.
3. Along a great circle, `P_c - A_η` is an entire `2π`-periodic function bounded on
   `|Im z| ≤ 1` by `contConst` (the far-field part as in #827, the polynomial part by
   `norm_monoC_le`). Two Hadamard steps (`norm_poly_sub_clm_circle_le`, first in `ω`, then in
   `θ`; `norm_polyFF_sub_farField_le_of_caps`) give `holderStep κ₂ C (holderStep κ₁ C ·)` on
   `S² × S²`. The bound is uniform in `N` because the scaled monomials have summable strip
   bounds (`sum_monoScale_le`).

## Main results

* `capContinueChoiceFree_congr`: the map reads `A` only at the finite samples in `C₁ × C₂`.
* `continuous_uncurry_capContinueChoiceFree`, `measurable_uncurry_capContinueChoiceFree`: the
  continued datum is jointly continuous (hence measurable) on `R3 × R3` for **every** `A`.
* `norm_capContinueChoiceFree_sub_le_of_params`: the explicit accuracy bound for any admissible
  parameters.
* `norm_capContinueChoiceFree_sub_le` (**headline**): for `0 < δ ≤ 1` and data `δ`-close to the
  far field of a passive `‖η‖_∞ ≤ M` on the open caps,
  `|capContinue δ A - A_η| ≤ capContinueRate δ` on `S² × S²`.
* `tendsto_capContinueRate` (**headline**): `capContinueRate δ → 0` as `δ → 0⁺`.
* `capContinue_capstone`: the four properties together.

## Honest scope

Known mathematics (analytic continuation along great circles with a three-lines bound; Taylor
approximation of plane waves); a formalization, no novelty claimed. The continued datum is a
polynomial in `(ω, θ) ∈ R3 × R3`; it is compared with the far field only on `S² × S²`, and
nothing is claimed off the sphere. "Choice-free" refers to the definitions: the map selects
nothing, but `Finset.filter` on real predicates and `Nat.ceil` use Lean's classical
decidability/floor instances on `ℝ` (so `#print axioms` still lists `Classical.choice`), and the
proofs use choice freely. The fit is an exhaustive search over a net of size
`(2m + 1)^{2 D²}`, `D = ∑_{n<N} 3^n`: explicit but not practical; no Tikhonov/Richardson solver
and no complexity bound is given. The rate is very slow and not optimized:
`capContinueRate δ = (capContArcErr δ)^{κ₁κ₂} C^{1-κ₁κ₂}` with `κᵢ = capExponent εᵢ` (tiny, as in
#827) and `capContArcErr δ = O(δ + (kR)^{N}/N! + min(δ, ε/8))`, `N ≈ 1/δ`; the constant `C`
inherits the doubly exponential resolvent bound of #827 and `e^{(3 + 6e)kR}`. The map is not
composed here with the reconstructions of #849 / AF1a / AF1b; it supplies the measurable
full-aperture datum they require.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D

open MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
open MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D
open MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D
open MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D
open MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D
open MathlibExt.Analysis.Scattering.LimitedApertureFarField3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.LimitedApertureRealSphereContinuationND
open MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.ExplicitResolventBound3D
open MathlibExt.Analysis.Scattering.ExplicitNoisyStabilityThreshold3D
open MathlibExt.Analysis.Scattering.LimitedApertureStability3D
open MathlibExt.Analysis.Scattering.NoisyDataOnlyLimitedAperture3D

/-! ### Section 1: the scaled monomial basis -/

section Basis

/-- Words `ι : Fin n → Fin 3` of length `n < N`: the index set of the scaled monomials. -/
abbrev MonoIdx (N : ℕ) : Type := Σ n : Fin N, (Fin n → Fin 3)

/-- The scale `(kR)^n / n!` of a monomial of degree `n`. -/
def monoScale (k R : ℝ) (n : ℕ) : ℝ := (k * R) ^ n / n.factorial

/-- The scaled monomial `(kR)^n / n! · ∏_j v_{ι j}` of the word `a = (n, ι)`. -/
def mono (k R : ℝ) {N : ℕ} (a : MonoIdx N) (v : R3) : ℂ :=
  (monoScale k R a.1 : ℂ) * ∏ j, ((v.ofLp (a.2 j) : ℝ) : ℂ)

/-- The scaled monomial along the complexified great circle `z ↦ cos z • q + sin z • u`. -/
def monoC (k R : ℝ) {N : ℕ} (a : MonoIdx N) (q u : R3) (z : ℂ) : ℂ :=
  (monoScale k R a.1 : ℂ) *
    ∏ j, (Complex.cos z * ((q.ofLp (a.2 j) : ℝ) : ℂ) + Complex.sin z * ((u.ofLp (a.2 j) : ℝ) : ℂ))

/-- **The polynomial family** `P_c(ω, θ) = ∑_{a,b} c_{ab} m_a(-ω) m_b(θ)` on `R3 × R3`. -/
def polyFF (k R : ℝ) {N : ℕ} (c : MonoIdx N × MonoIdx N → ℂ) (ω θ : R3) : ℂ :=
  ∑ ab : MonoIdx N × MonoIdx N, c ab * (mono k R ab.1 (-ω) * mono k R ab.2 θ)

theorem monoScale_nonneg {k R : ℝ} (hk : 0 ≤ k) (hR : 0 ≤ R) (n : ℕ) : 0 ≤ monoScale k R n := by
  unfold monoScale; positivity

/-- `∑_a (kR)^{n_a} / n_a! · x^{n_a} ≤ exp (3 k R x)`. -/
theorem sum_monoScale_le {k R : ℝ} (hk : 0 ≤ k) (hR : 0 ≤ R) (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ a : MonoIdx N, monoScale k R a.1 * x ^ (a.1 : ℕ) ≤ Real.exp (3 * (k * R) * x) := by
  calc ∑ a : MonoIdx N, monoScale k R a.1 * x ^ (a.1 : ℕ)
      = ∑ n : Fin N, (3 : ℝ) ^ (n : ℕ) * (monoScale k R n * x ^ (n : ℕ)) := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ n ∈ Finset.range N, (3 * (k * R) * x) ^ n / (n.factorial : ℝ) := by
        rw [Fin.sum_univ_eq_sum_range (fun n => (3 : ℝ) ^ n * (monoScale k R n * x ^ n)) N]
        refine Finset.sum_congr rfl fun n _ => ?_
        unfold monoScale
        rw [mul_pow, mul_pow]
        ring
    _ ≤ _ := Real.sum_le_exp_of_nonneg (by positivity) N

theorem norm_coord_le {v : R3} (hv : ‖v‖ ≤ 1) (i : Fin 3) : ‖((v.ofLp i : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real]
  exact (PiLp.norm_apply_le v i).trans hv

theorem norm_coord_sub_le (v v' : R3) (i : Fin 3) :
    ‖((v.ofLp i : ℝ) : ℂ) - ((v'.ofLp i : ℝ) : ℂ)‖ ≤ ‖v - v'‖ := by
  rw [← Complex.ofReal_sub, Complex.norm_real]
  have := PiLp.norm_apply_le (v - v') i
  simpa using this

theorem norm_mono_le {k R : ℝ} (hk : 0 ≤ k) (hR : 0 ≤ R) {N : ℕ} (a : MonoIdx N) {v : R3}
    (hv : ‖v‖ ≤ 1) : ‖mono k R a v‖ ≤ monoScale k R a.1 := by
  unfold mono
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (monoScale_nonneg hk hR _), norm_prod]
  exact mul_le_of_le_one_right (monoScale_nonneg hk hR _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => norm_coord_le hv _)

theorem norm_prod_sub_prod_le_sum : ∀ {n : ℕ} (f g : Fin n → ℂ), (∀ j, ‖f j‖ ≤ 1) →
    (∀ j, ‖g j‖ ≤ 1) → ‖∏ j, f j - ∏ j, g j‖ ≤ ∑ j, ‖f j - g j‖
  | 0, f, g, _, _ => by simp
  | n + 1, f, g, hf, hg => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have ih := norm_prod_sub_prod_le_sum (fun j => f j.succ) (fun j => g j.succ)
      (fun j => hf _) (fun j => hg _)
    have h1 : ‖∏ j : Fin n, f j.succ‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => hf _
    calc ‖f 0 * ∏ j : Fin n, f j.succ - g 0 * ∏ j : Fin n, g j.succ‖
        = ‖(f 0 - g 0) * ∏ j : Fin n, f j.succ +
            g 0 * (∏ j : Fin n, f j.succ - ∏ j : Fin n, g j.succ)‖ := by
          congr 1; ring
      _ ≤ ‖f 0 - g 0‖ * 1 + 1 * ∑ j : Fin n, ‖f j.succ - g j.succ‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
          · exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
          · exact mul_le_mul (hg 0) ih (norm_nonneg _) zero_le_one
      _ = _ := by ring

/-- The scaled monomials are Lipschitz on the unit ball: `|m_a(v) - m_a(v')| ≤ s_a 2^n ‖v - v'‖`. -/
theorem norm_mono_sub_le {k R : ℝ} (hk : 0 ≤ k) (hR : 0 ≤ R) {N : ℕ} (a : MonoIdx N)
    {v v' : R3} (hv : ‖v‖ ≤ 1) (hv' : ‖v'‖ ≤ 1) :
    ‖mono k R a v - mono k R a v'‖ ≤ monoScale k R a.1 * 2 ^ (a.1 : ℕ) * ‖v - v'‖ := by
  unfold mono
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (monoScale_nonneg hk hR _),
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (monoScale_nonneg hk hR _)
  refine (norm_prod_sub_prod_le_sum _ _ (fun j => norm_coord_le hv _)
    (fun j => norm_coord_le hv' _)).trans ?_
  refine (Finset.sum_le_sum fun j _ => norm_coord_sub_le v v' _).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : ((a.1 : ℕ) : ℝ) ≤ 2 ^ (a.1 : ℕ) := by exact_mod_cast Nat.lt_two_pow_self.le
  exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

theorem polyFF_eq_left (k R : ℝ) {N : ℕ} (c : MonoIdx N × MonoIdx N → ℂ) (ω θ : R3) :
    polyFF k R c ω θ = ∑ a, (∑ b, c (a, b) * mono k R b θ) * mono k R a (-ω) := by
  unfold polyFF
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem polyFF_eq_right (k R : ℝ) {N : ℕ} (c : MonoIdx N × MonoIdx N → ℂ) (ω θ : R3) :
    polyFF k R c ω θ = ∑ b, (∑ a, c (a, b) * mono k R a (-ω)) * mono k R b θ := by
  unfold polyFF
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The coefficient sums of the two continuation steps: `|∑_b c_{ab} m_b(v)| ≤ C e^{3kR}`. -/
theorem norm_sum_coeff_mono_le {k R : ℝ} (hk : 0 ≤ k) (hR : 0 ≤ R) {N : ℕ}
    (d : MonoIdx N → ℂ) {Cc : ℝ} (hCc : 0 ≤ Cc) (hd : ∀ b, ‖d b‖ ≤ Cc) {v : R3}
    (hv : ‖v‖ ≤ 1) : ‖∑ b, d b * mono k R b v‖ ≤ Cc * Real.exp (3 * (k * R) * 1) := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ b, ‖d b * mono k R b v‖ ≤ ∑ b : MonoIdx N, Cc * (monoScale k R b.1 * 1 ^ (b.1 : ℕ)) :=
        Finset.sum_le_sum fun b _ => by
          rw [norm_mul, one_pow, mul_one]
          exact mul_le_mul (hd b) (norm_mono_le hk hR b hv) (norm_nonneg _) hCc
    _ = Cc * ∑ b : MonoIdx N, monoScale k R b.1 * 1 ^ (b.1 : ℕ) := by rw [Finset.mul_sum]
    _ ≤ Cc * Real.exp (3 * (k * R) * 1) :=
        mul_le_mul_of_nonneg_left (sum_monoScale_le hk hR N zero_le_one) hCc

/-- **Lipschitz bound for the polynomial family** on the unit ball. -/
theorem norm_polyFF_sub_le {k R : ℝ} (hk : 0 ≤ k) (hR : 0 ≤ R) {N : ℕ}
    (c : MonoIdx N × MonoIdx N → ℂ) {Cc : ℝ} (hCc : 0 ≤ Cc) (hc : ∀ ab, ‖c ab‖ ≤ Cc)
    {ω ω' θ θ' : R3} (hω : ‖ω‖ ≤ 1) (hω' : ‖ω'‖ ≤ 1) (hθ : ‖θ‖ ≤ 1) (hθ' : ‖θ'‖ ≤ 1) :
    ‖polyFF k R c ω θ - polyFF k R c ω' θ'‖ ≤
      Cc * Real.exp (3 * (k * R) * 2) ^ 2 * (‖ω - ω'‖ + ‖θ - θ'‖) := by
  set s : MonoIdx N → ℝ := fun a => monoScale k R a.1 * 2 ^ (a.1 : ℕ) with hs
  have hs0 : ∀ a, 0 ≤ s a := fun a => by
    simp only [hs]; exact mul_nonneg (monoScale_nonneg hk hR _) (by positivity)
  have hsc : ∀ a : MonoIdx N, monoScale k R a.1 ≤ s a := fun a => by
    simp only [hs]
    exact le_mul_of_one_le_right (monoScale_nonneg hk hR _) (one_le_pow₀ (by norm_num))
  have hnω : ‖-ω‖ ≤ 1 := by rwa [norm_neg]
  have hnω' : ‖-ω'‖ ≤ 1 := by rwa [norm_neg]
  have hterm : ∀ ab : MonoIdx N × MonoIdx N,
      ‖c ab * (mono k R ab.1 (-ω) * mono k R ab.2 θ) -
        c ab * (mono k R ab.1 (-ω') * mono k R ab.2 θ')‖ ≤
      Cc * (s ab.1 * s ab.2) * (‖ω - ω'‖ + ‖θ - θ'‖) := by
    intro ab
    have e1 := norm_mono_sub_le hk hR ab.1 hnω hnω'
    have e2 := norm_mono_sub_le hk hR ab.2 hθ hθ'
    have b1 := (norm_mono_le hk hR ab.2 hθ).trans (hsc ab.2)
    have b2 := (norm_mono_le hk hR ab.1 hnω').trans (hsc ab.1)
    rw [neg_sub_neg, norm_sub_rev ω' ω] at e1
    rw [← mul_sub, norm_mul, mul_assoc]
    refine mul_le_mul (hc ab) ?_ (norm_nonneg _) hCc
    calc ‖mono k R ab.1 (-ω) * mono k R ab.2 θ - mono k R ab.1 (-ω') * mono k R ab.2 θ'‖
        = ‖(mono k R ab.1 (-ω) - mono k R ab.1 (-ω')) * mono k R ab.2 θ +
            mono k R ab.1 (-ω') * (mono k R ab.2 θ - mono k R ab.2 θ')‖ := by congr 1; ring
      _ ≤ (s ab.1 * ‖ω - ω'‖) * s ab.2 + s ab.1 * (s ab.2 * ‖θ - θ'‖) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
          · exact mul_le_mul e1 b1 (norm_nonneg _)
              (mul_nonneg (hs0 _) (norm_nonneg _))
          · exact mul_le_mul b2 e2 (norm_nonneg _) (hs0 _)
      _ = s ab.1 * s ab.2 * (‖ω - ω'‖ + ‖θ - θ'‖) := by ring
  unfold polyFF
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ab _ => hterm ab).trans ?_)
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCc)
    (add_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, sq]
  have h := sum_monoScale_le hk hR N (x := 2) (by norm_num)
  exact mul_le_mul h h (Finset.sum_nonneg fun a _ => hs0 a) (Real.exp_pos _).le

end Basis

/-! ### Section 2: the monomials along complexified great circles -/

section Complexified

theorem norm_cos_le_exp_one {z : ℂ} (hz : |z.im| ≤ 1) : ‖Complex.cos z‖ ≤ Real.exp 1 := by
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (by simp; linarith [neg_abs_le z.im, le_abs_self z.im])
  have h2 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (by simp; linarith [neg_abs_le z.im, le_abs_self z.im])
  rw [Complex.cos.eq_1, norm_div, Complex.norm_two, div_le_iff₀ two_pos]
  linarith [norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))]

theorem norm_sin_le_exp_one {z : ℂ} (hz : |z.im| ≤ 1) : ‖Complex.sin z‖ ≤ Real.exp 1 := by
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (by simp; linarith [neg_abs_le z.im, le_abs_self z.im])
  have h2 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (by simp; linarith [neg_abs_le z.im, le_abs_self z.im])
  rw [Complex.sin.eq_1, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two,
    div_le_iff₀ two_pos]
  linarith [norm_sub_le (Complex.exp (-z * Complex.I)) (Complex.exp (z * Complex.I))]

/-- On the strip `|Im z| ≤ 1`: `|m_a(cos z • q + sin z • u)| ≤ s_a (2e)^n`. -/
theorem norm_monoC_le {k R : ℝ} (hk : 0 ≤ k) (hR : 0 ≤ R) {N : ℕ} (a : MonoIdx N) {q u : R3}
    (hq : ‖q‖ ≤ 1) (hu : ‖u‖ ≤ 1) {z : ℂ} (hz : |z.im| ≤ 1) :
    ‖monoC k R a q u z‖ ≤ monoScale k R a.1 * (2 * Real.exp 1) ^ (a.1 : ℕ) := by
  unfold monoC
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (monoScale_nonneg hk hR _), norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (monoScale_nonneg hk hR _)
  have h := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin a.1)))
    (f := fun j => ‖Complex.cos z * ((q.ofLp (a.2 j) : ℝ) : ℂ) +
      Complex.sin z * ((u.ofLp (a.2 j) : ℝ) : ℂ)‖) (g := fun _ => 2 * Real.exp 1)
      (fun _ _ => norm_nonneg _) (fun j _ => by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        have := mul_le_mul (norm_cos_le_exp_one hz) (norm_coord_le hq (a.2 j)) (norm_nonneg _)
          (Real.exp_pos 1).le
        have := mul_le_mul (norm_sin_le_exp_one hz) (norm_coord_le hu (a.2 j)) (norm_nonneg _)
          (Real.exp_pos 1).le
        linarith)
  simpa using h

theorem monoC_ofReal (k R : ℝ) {N : ℕ} (a : MonoIdx N) (q u : R3) (t : ℝ) :
    monoC k R a q u (t : ℂ) = mono k R a (circlePt q u t) := by
  unfold monoC mono circlePt
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Complex.ofReal_cos, Complex.ofReal_sin]

theorem monoC_add_two_pi (k R : ℝ) {N : ℕ} (a : MonoIdx N) (q u : R3) (z : ℂ) :
    monoC k R a q u (z + ((2 * Real.pi : ℝ) : ℂ)) = monoC k R a q u z := by
  unfold monoC
  push_cast
  simp only [Complex.cos_add_two_pi, Complex.sin_add_two_pi]

theorem differentiable_sum_monoC (k R : ℝ) {N : ℕ} (d : MonoIdx N → ℂ) (q u : R3) :
    Differentiable ℂ fun z => ∑ a, d a * monoC k R a q u z := by
  unfold monoC
  fun_prop

end Complexified

/-! ### Section 3: one continuation step for a polynomial minus a functional of the plane wave -/

section OneStep

variable {X : Set R3}

/-- **One quantitative continuation step along a great circle** for `∑ dₐ mₐ - Λ(e_v)`: a bound
`δ` on an arc `[a, b]` gives `holderStep κ (|X|^{1/2} ‖Λ‖ e^{|k| 2R e} + ∑ |dₐ| sₐ (2e)^n) δ`
on the whole circle, `κ = 2^{-patchStepCount a b 1}`. -/
theorem norm_poly_sub_clm_circle_le (hX : MeasurableSet X) {R : ℝ} (hR : 0 ≤ R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (Λ : L2X X →L[ℂ] ℂ) {k : ℝ} (hk : 0 ≤ k) {N : ℕ}
    (d : MonoIdx N → ℂ) {q u : R3} (hq : ‖q‖ ≤ 1) (hu : ‖u‖ ≤ 1) {δ a b : ℝ} (hδ : 0 ≤ δ)
    (hab : a < b)
    (harc : ∀ t ∈ Icc a b, ‖∑ i, d i * mono k R i (circlePt q u t) -
      Λ (planeWaveL2 k (circlePt q u t) hXsub)‖ ≤ δ) (t : ℝ) :
    ‖∑ i, d i * mono k R i (circlePt q u t) - Λ (planeWaveL2 k (circlePt q u t) hXsub)‖ ≤
      holderStep ((1 / (2 : ℝ)) ^ patchStepCount a b 1)
        ((volume X).toReal ^ (1 / 2 : ℝ) * ‖Λ‖ * stripConst k R +
          ∑ i, ‖d i‖ * (monoScale k R i.1 * (2 * Real.exp 1) ^ (i.1 : ℕ))) δ := by
  obtain ⟨φ, hφ⟩ : ∃ φ : L2X X, φ = (InnerProductSpace.toDual ℂ (L2X X)).symm Λ := ⟨_, rfl⟩
  have : IsFiniteMeasure ((volume : Measure R3).restrict X) := by
    rw [isFiniteMeasure_restrict]
    exact ne_of_lt ((measure_mono hXsub).trans_lt measure_closedBall_lt_top)
  have hg : Integrable (fun y => conj (φ y)) ((volume : Measure R3).restrict X) :=
    (Lp.memLp φ).star.integrable (by norm_num)
  have hsupp : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖y‖ ≤ R := by
    filter_upwards [ae_restrict_mem hX] with y hy
    simpa using hXsub hy
  have hΦ : ∀ s : ℝ, circleFun ((volume : Measure R3).restrict X) (fun y => conj (φ y)) k q u
      (s : ℂ) = Λ (planeWaveL2 k (circlePt q u s) hXsub) := by
    intro s
    rw [circleFun_ofReal, clm_planeWaveL2_eq_integral hXsub Λ k, hφ]
    rfl
  set f : ℂ → ℂ := fun z => ∑ i, d i * monoC k R i q u z -
    circleFun ((volume : Measure R3).restrict X) (fun y => conj (φ y)) k q u z with hfdef
  have hfreal : ∀ s : ℝ, f s = ∑ i, d i * mono k R i (circlePt q u s) -
      Λ (planeWaveL2 k (circlePt q u s) hXsub) := by
    intro s
    simp only [hfdef, hΦ, monoC_ofReal]
  have hdiff : Differentiable ℂ f :=
    (differentiable_sum_monoC k R d q u).sub (differentiable_circleFun hg hR hsupp k hq hu)
  have hper : ∀ z : ℂ, f (z + ((2 * Real.pi : ℝ) : ℂ)) = f z := by
    intro z
    simp only [hfdef, monoC_add_two_pi, circleFun_add_two_pi]
  set S := ∑ i, ‖d i‖ * (monoScale k R i.1 * (2 * Real.exp 1) ^ (i.1 : ℕ)) with hS
  have hL1 := integral_norm_le_of_L2X hXsub φ
  have hn : ‖φ‖ = ‖Λ‖ := by rw [hφ]; exact LinearIsometryEquiv.norm_map _ Λ
  rw [hn] at hL1
  have hstrip : ∀ z : ℂ, |z.im| ≤ 1 →
      ‖f z‖ ≤ (volume X).toReal ^ (1 / 2 : ℝ) * ‖Λ‖ * stripConst k R + S := by
    intro z hz
    have h1 := norm_circleFun_le_strip hg hsupp k hq hu (H := 1) hz
    have h2 : ‖∑ i, d i * monoC k R i q u z‖ ≤ S :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_monoC_le hk hR i hq hu hz) (norm_nonneg _))
    have h3 := mul_le_mul_of_nonneg_right hL1 (stripConst_pos k R).le
    unfold stripConst at h3 ⊢
    calc ‖f z‖ ≤ ‖∑ i, d i * monoC k R i q u z‖ + ‖circleFun ((volume : Measure R3).restrict X)
          (fun y => conj (φ y)) k q u z‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have hκ0 : 0 ≤ (1 / (2 : ℝ)) ^ patchStepCount a b 1 := by positivity
  have hκ1 : (1 / (2 : ℝ)) ^ patchStepCount a b 1 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [← hfreal]
  by_cases hδM : δ ≤ (volume X).toReal ^ (1 / 2 : ℝ) * ‖Λ‖ * stripConst k R + S
  · exact hadamard_periodic_patch_to_real_line hdiff hper one_pos hδ hδM hab
      (fun s hs => by rw [hfreal]; exact harc s hs) hstrip t
  · have hst := hstrip t (by simp)
    exact le_holderStep hκ0 hκ1 (norm_nonneg _) (hst.trans (lt_of_not_ge hδM).le) hst

end OneStep

/-! ### Section 4: two-step cap-to-sphere bound for a polynomial minus a far field -/

section TwoStep

variable {X : Set R3}

/-- The strip bound `C e^{3kR} e^{6ekR}` of the polynomial part with coefficients `≤ C`. -/
def polyStrip (k R Cc : ℝ) : ℝ :=
  Cc * Real.exp (3 * (k * R) * 1) * Real.exp (3 * (k * R) * (2 * Real.exp 1))

/-- The constant of the two continuation steps. -/
def contConst (k : ℝ) {R : ℝ} (hR : 0 < R) (M Cc : ℝ) : ℝ :=
  ballVol R ^ (1 / 2 : ℝ) * farFieldFunctionalBound k hR M * stripConst k R + polyStrip k R Cc

theorem polyStrip_nonneg {k R Cc : ℝ} (hCc : 0 ≤ Cc) : 0 ≤ polyStrip k R Cc := by
  unfold polyStrip; positivity

theorem contConst_nonneg {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {M Cc : ℝ} (hM : 0 ≤ M)
    (hCc : 0 ≤ Cc) : 0 ≤ contConst k hR M Cc := by
  have h1 := Real.rpow_nonneg (ballVol_nonneg hR.le) (1 / 2 : ℝ)
  have h2 := totalOpBound_pos hk hR hM
  have h3 := stripConst_pos k R
  have h4 := polyStrip_nonneg (k := k) (R := R) hCc
  unfold contConst farFieldFunctionalBound
  positivity

theorem sum_poly_strip_le {k R : ℝ} (hk : 0 ≤ k) (hR : 0 ≤ R) {N : ℕ} (d : MonoIdx N → ℂ)
    {Cc : ℝ} (hCc : 0 ≤ Cc) (hd : ∀ a, ‖d a‖ ≤ Cc * Real.exp (3 * (k * R) * 1)) :
    ∑ i, ‖d i‖ * (monoScale k R i.1 * (2 * Real.exp 1) ^ (i.1 : ℕ)) ≤ polyStrip k R Cc := by
  calc ∑ i, ‖d i‖ * (monoScale k R i.1 * (2 * Real.exp 1) ^ (i.1 : ℕ))
      ≤ ∑ i : MonoIdx N, Cc * Real.exp (3 * (k * R) * 1) *
          (monoScale k R i.1 * (2 * Real.exp 1) ^ (i.1 : ℕ)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd i)
          (mul_nonneg (monoScale_nonneg hk hR _) (by positivity))
    _ = Cc * Real.exp (3 * (k * R) * 1) *
          ∑ i : MonoIdx N, monoScale k R i.1 * (2 * Real.exp 1) ^ (i.1 : ℕ) := by
        rw [Finset.mul_sum]
    _ ≤ polyStrip k R Cc := by
        unfold polyStrip
        exact mul_le_mul_of_nonneg_left (sum_monoScale_le hk hR N (by positivity))
          (by positivity)

/-- **Quantitative cap-to-sphere bound for a polynomial minus a far field.** If
`|P_c - A_η| ≤ e` for `ω, θ` in the closed half-caps `dist ω p₁ ≤ ε₁/2`, `dist θ p₂ ≤ ε₂/2`,
then `|P_c - A_η| ≤ holderStep κ₂ C (holderStep κ₁ C e)` on `S² × S²`,
`C = contConst k hR M Cc`, `κᵢ = capExponent εᵢ`. -/
theorem norm_polyFF_sub_farField_le_of_caps {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M)
    (η : LInfR3 X) (hp : IsPassive η) (hηM : ‖η‖ ≤ M) {N : ℕ}
    (c : MonoIdx N × MonoIdx N → ℂ) {Cc : ℝ} (hCc : 0 ≤ Cc) (hc : ∀ ab, ‖c ab‖ ≤ Cc)
    {p₁ p₂ : R3} (hq₁ : ‖p₁‖ = 1) (hq₂ : ‖p₂‖ = 1) {ε₁ ε₂ e : ℝ} (hε₁ : 0 < ε₁)
    (hε₂ : 0 < ε₂) (he : 0 ≤ e)
    (hcap : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ ≤ ε₁ / 2 → dist θ p₂ ≤ ε₂ / 2 →
      ‖polyFF k R c ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ e)
    (ω θ : R3) (hω : ‖ω‖ = 1) (hθ : ‖θ‖ = 1) :
    ‖polyFF k R c ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤
      holderStep (capExponent ε₂) (contConst k hR M Cc)
        (holderStep (capExponent ε₁) (contConst k hR M Cc) e) := by
  have hC0 := contConst_nonneg hk hR hM hCc
  have hV := rpow_half_volume_le_ballVol hR hXsub
  have hV0 : 0 ≤ (volume X).toReal ^ (1 / 2 : ℝ) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hK0 : 0 ≤ farFieldFunctionalBound k hR M := by
    have := totalOpBound_pos hk hR hM
    have := Real.rpow_nonneg (ballVol_nonneg hR.le) (1 / 2 : ℝ)
    unfold farFieldFunctionalBound; positivity
  -- the constant of one step is at most `contConst`
  have hmono : ∀ (Λ : L2X X →L[ℂ] ℂ) (d : MonoIdx N → ℂ), ‖Λ‖ ≤ farFieldFunctionalBound k hR M →
      (∀ a, ‖d a‖ ≤ Cc * Real.exp (3 * (k * R) * 1)) →
      (volume X).toReal ^ (1 / 2 : ℝ) * ‖Λ‖ * stripConst k R +
        ∑ i, ‖d i‖ * (monoScale k R i.1 * (2 * Real.exp 1) ^ (i.1 : ℕ)) ≤
        contConst k hR M Cc := by
    intro Λ d hΛ hd
    unfold contConst
    refine add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul hV hΛ (norm_nonneg _)
      (Real.rpow_nonneg (ballVol_nonneg hR.le) _)) (stripConst_pos k R).le)
      (sum_poly_strip_le hk.le hR.le d hCc hd)
  have hnn : ∀ (Λ : L2X X →L[ℂ] ℂ) (d : MonoIdx N → ℂ), 0 ≤
      (volume X).toReal ^ (1 / 2 : ℝ) * ‖Λ‖ * stripConst k R +
        ∑ i, ‖d i‖ * (monoScale k R i.1 * (2 * Real.exp 1) ^ (i.1 : ℕ)) := fun Λ d =>
    add_nonneg (mul_nonneg (mul_nonneg hV0 (norm_nonneg _)) (stripConst_pos k R).le)
      (Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _)
        (mul_nonneg (monoScale_nonneg hk.le hR.le _) (by positivity)))
  -- step 1: in `ω`, for `θ'` in the half-cap
  have hstep1 : ∀ ω' θ' : R3, ‖ω'‖ = 1 → ‖θ'‖ = 1 → dist θ' p₂ ≤ ε₂ / 2 →
      ‖polyFF k R c ω' θ' - farFieldData k hX hR hXsub η ω' θ'‖ ≤
        holderStep (capExponent ε₁) (contConst k hR M Cc) e := by
    intro ω' θ' hω' hθ' hθ'c
    obtain ⟨hw, hpw, hωeq⟩ := gc_spec hq₁ hω'
    obtain ⟨Λ, hΛK, hΛ⟩ := exists_obsFunctional_bound hX hR hXsub hk hM η hp hηM θ'
    set d : MonoIdx N → ℂ := fun a => ∑ b, c (a, b) * mono k R b θ' with hd
    have hdb : ∀ a, ‖d a‖ ≤ Cc * Real.exp (3 * (k * R) * 1) := fun a =>
      norm_sum_coeff_mono_le hk.le hR.le (fun b => c (a, b)) hCc (fun b => hc _) hθ'.le
    have hval : ∀ t : ℝ, polyFF k R c (circlePt p₁ (gcVec p₁ ω') t) θ' -
        farFieldData k hX hR hXsub η (circlePt p₁ (gcVec p₁ ω') t) θ' =
        ∑ i, d i * mono k R i (circlePt (-p₁) (-gcVec p₁ ω') t) -
          Λ (planeWaveL2 k (circlePt (-p₁) (-gcVec p₁ ω') t) hXsub) := by
      intro t
      have e1 : circlePt p₁ (gcVec p₁ ω') t = -circlePt (-p₁) (-gcVec p₁ ω') t := by
        rw [← neg_circlePt, neg_neg]
      rw [e1, polyFF_eq_left, neg_neg, hΛ]
    have hp' : ‖-p₁‖ ≤ 1 := by rw [norm_neg, hq₁]
    have hw' : ‖-gcVec p₁ ω'‖ ≤ 1 := by rw [norm_neg, hw]
    have harc : ∀ t ∈ Icc (0 : ℝ) (ε₁ / 2),
        ‖∑ i, d i * mono k R i (circlePt (-p₁) (-gcVec p₁ ω') t) -
          Λ (planeWaveL2 k (circlePt (-p₁) (-gcVec p₁ ω') t) hXsub)‖ ≤ e := by
      intro t ht
      rw [← hval]
      refine hcap _ _ (circlePt_mem_cap hq₁ hw hpw hε₁ ht).1 hθ' ?_ hθ'c
      exact (dist_circlePt_le hq₁ hw hpw t).trans (by rw [abs_of_nonneg ht.1]; exact ht.2)
    have h := norm_poly_sub_clm_circle_le hX hR.le hXsub Λ hk.le d hp' hw' he
      (by linarith) harc (gcAngle p₁ ω')
    rw [← hval, ← hωeq] at h
    exact h.trans (holderStep_mono (capExponent_pos _).le (capExponent_le_one _) (hnn Λ d)
      (hmono Λ d hΛK hdb) he le_rfl)
  -- step 2: in `θ`, for every unit `ω`
  obtain ⟨hw, hpw, hθeq⟩ := gc_spec hq₂ hθ
  obtain ⟨Λ, hΛK, hΛ⟩ := exists_incFunctional_bound hX hR hXsub hk hM η hp hηM ω
  set d : MonoIdx N → ℂ := fun b => ∑ a, c (a, b) * mono k R a (-ω) with hd
  have hdb : ∀ b, ‖d b‖ ≤ Cc * Real.exp (3 * (k * R) * 1) := fun b =>
    norm_sum_coeff_mono_le hk.le hR.le (fun a => c (a, b)) hCc (fun a => hc _)
      (by rw [norm_neg, hω])
  have hval : ∀ t : ℝ, polyFF k R c ω (circlePt p₂ (gcVec p₂ θ) t) -
      farFieldData k hX hR hXsub η ω (circlePt p₂ (gcVec p₂ θ) t) =
      ∑ i, d i * mono k R i (circlePt p₂ (gcVec p₂ θ) t) -
        Λ (planeWaveL2 k (circlePt p₂ (gcVec p₂ θ) t) hXsub) := by
    intro t
    rw [polyFF_eq_right, hΛ]
  have he₁ := holderStep_nonneg (κ := capExponent ε₁) hC0 he
  have harc : ∀ t ∈ Icc (0 : ℝ) (ε₂ / 2),
      ‖∑ i, d i * mono k R i (circlePt p₂ (gcVec p₂ θ) t) -
        Λ (planeWaveL2 k (circlePt p₂ (gcVec p₂ θ) t) hXsub)‖ ≤
        holderStep (capExponent ε₁) (contConst k hR M Cc) e := by
    intro t ht
    rw [← hval]
    refine hstep1 _ _ hω (circlePt_mem_cap hq₂ hw hpw hε₂ ht).1 ?_
    exact (dist_circlePt_le hq₂ hw hpw t).trans (by rw [abs_of_nonneg ht.1]; exact ht.2)
  have h := norm_poly_sub_clm_circle_le hX hR.le hXsub Λ hk.le d hq₂.le hw.le he₁
    (by linarith) harc (gcAngle p₂ θ)
  rw [← hval, ← hθeq] at h
  exact h.trans (holderStep_mono (capExponent_pos _).le (capExponent_le_one _) (hnn Λ d)
    (hmono Λ d hΛK hdb) he₁ le_rfl)

end TwoStep

/-! ### Section 5: polynomial approximation of the far field (Taylor expansion of plane waves) -/

section Taylor

variable {X : Set R3}

/-- The coefficient function `g_a(y) = i^n ∏_j y_{ι j} / R` of the word `a = (n, ι)`. -/
def coeffFun (R : ℝ) {N : ℕ} (a : MonoIdx N) (y : R3) : ℂ :=
  Complex.I ^ (a.1 : ℕ) * ∏ j, ((y.ofLp (a.2 j) / R : ℝ) : ℂ)

theorem norm_coeffFun_le {R : ℝ} (hR : 0 < R) {N : ℕ} (a : MonoIdx N) {y : R3}
    (hy : ‖y‖ ≤ R) : ‖coeffFun R a y‖ ≤ 1 := by
  unfold coeffFun
  rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hR, div_le_one hR]
  have := PiLp.norm_apply_le y (a.2 j)
  rw [Real.norm_eq_abs] at this
  linarith

theorem continuous_coeffFun (R : ℝ) {N : ℕ} (a : MonoIdx N) : Continuous (coeffFun R a) := by
  unfold coeffFun
  fun_prop

theorem memLp_coeffFun (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {N : ℕ} (a : MonoIdx N) :
    MemLp (coeffFun R a) 2 ((volume : Measure R3).restrict X) := by
  have := NovikovVolumeEquation3D.isFiniteMeasure_restrict_X hXsub
  refine MemLp.of_bound (continuous_coeffFun R a).aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem hX] with y hy
  exact norm_coeffFun_le hR a (by simpa using hXsub hy)

/-- The coefficient function as an element of `L²(X)`. -/
def coeffL2 (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    {N : ℕ} (a : MonoIdx N) : L2X X :=
  (memLp_coeffFun hX hR hXsub a).toLp _

theorem norm_coeffL2_le (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {N : ℕ} (a : MonoIdx N) :
    ‖coeffL2 hX hR hXsub a‖ ≤ ballVol R ^ (1 / 2 : ℝ) := by
  have := NovikovVolumeEquation3D.isFiniteMeasure_restrict_X hXsub
  have hb : ∀ᵐ y ∂((volume : Measure R3).restrict X),
      ‖(coeffL2 hX hR hXsub a : R3 → ℂ) y‖ ≤ 1 := by
    filter_upwards [(memLp_coeffFun hX hR hXsub a).coeFn_toLp, ae_restrict_mem hX] with y h1 hy
    rw [coeffL2, h1]
    exact norm_coeffFun_le hR a (by simpa using hXsub hy)
  refine (Lp.norm_le_of_ae_bound zero_le_one hb).trans ?_
  rw [mul_one]
  exact measureUniv_rpow_le_ballVol hR hXsub

/-- The degree-`< N` Taylor polynomial `∑ₐ mₐ(v) gₐ` of the plane wave `e^{ik⟨·,v⟩}` in `L²(X)`. -/
def taylorL2 (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (N : ℕ) (v : R3) : L2X X :=
  ∑ a : MonoIdx N, mono k R a v • coeffL2 hX hR hXsub a

theorem coeFn_finset_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (F : ι → L2X X) :
    (⇑(∑ i ∈ s, c i • F i) : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X]
      fun y => ∑ i ∈ s, c i * F i y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ 2 _
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    filter_upwards [Lp.coeFn_add (c j • F j) (∑ i ∈ s, c i • F i), Lp.coeFn_smul (c j) (F j),
      ih] with y h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Finset.sum_insert hj, Pi.smul_apply, smul_eq_mul]

/-- `∑ₐ mₐ(v) gₐ(y) = ∑_{n < N} (i k ⟨y, v⟩)^n / n!`. -/
theorem sum_mono_mul_coeffFun (k : ℝ) {R : ℝ} (hR : R ≠ 0) (N : ℕ) (v y : R3) :
    ∑ a : MonoIdx N, mono k R a v * coeffFun R a y =
      ∑ n ∈ Finset.range N,
        (Complex.I * (k : ℂ) * ((⟪y, v⟫ : ℝ) : ℂ)) ^ n / (n.factorial : ℂ) := by
  have hinner : (⟪y, v⟫ : ℝ) = ∑ i : Fin 3, v.ofLp i * y.ofLp i := by
    simp [PiLp.inner_apply]
  have hg : ∑ i : Fin 3, ((v.ofLp i : ℝ) : ℂ) * ((y.ofLp i / R : ℝ) : ℂ) =
      ((⟪y, v⟫ : ℝ) : ℂ) / R := by
    rw [hinner]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hterm : ∀ n : Fin N, ∑ ι : Fin n → Fin 3, mono k R ⟨n, ι⟩ v * coeffFun R ⟨n, ι⟩ y =
      (Complex.I * (k : ℂ) * ((⟪y, v⟫ : ℝ) : ℂ)) ^ (n : ℕ) / ((n : ℕ).factorial : ℂ) := by
    intro n
    have h1 : ∀ ι : Fin n → Fin 3, mono k R ⟨n, ι⟩ v * coeffFun R ⟨n, ι⟩ y =
        (monoScale k R n : ℂ) * Complex.I ^ (n : ℕ) *
          ∏ j, (((v.ofLp (ι j) : ℝ) : ℂ) * ((y.ofLp (ι j) / R : ℝ) : ℂ)) := by
      intro ι
      simp only [mono, coeffFun]
      rw [Finset.prod_mul_distrib]
      ring
    rw [Finset.sum_congr rfl fun ι _ => h1 ι, ← Finset.mul_sum,
      ← Fintype.prod_sum (fun (_ : Fin n) (i : Fin 3) =>
        ((v.ofLp i : ℝ) : ℂ) * ((y.ofLp i / R : ℝ) : ℂ)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, hg]
    unfold monoScale
    push_cast
    have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
    have hRn : (R : ℂ) ^ (n : ℕ) * ((R : ℂ)⁻¹) ^ (n : ℕ) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hRc, one_pow]
    field_simp
    linear_combination ((k : ℂ) ^ (n : ℕ) * Complex.I ^ (n : ℕ) * ((⟪y, v⟫ : ℝ) : ℂ) ^ (n : ℕ) *
      (((n : ℕ).factorial : ℕ) : ℂ)⁻¹) * hRn
  calc ∑ a : MonoIdx N, mono k R a v * coeffFun R a y
      = ∑ n : Fin N, ∑ ι : Fin n → Fin 3, mono k R ⟨n, ι⟩ v * coeffFun R ⟨n, ι⟩ y :=
        Fintype.sum_sigma _
    _ = ∑ n : Fin N,
          (Complex.I * (k : ℂ) * ((⟪y, v⟫ : ℝ) : ℂ)) ^ (n : ℕ) / ((n : ℕ).factorial : ℂ) :=
        Finset.sum_congr rfl fun n _ => hterm n
    _ = _ := Fin.sum_univ_eq_sum_range
        (fun n => (Complex.I * (k : ℂ) * ((⟪y, v⟫ : ℝ) : ℂ)) ^ n / (n.factorial : ℂ)) N

/-- The Taylor tail `2 (kR)^N / N!`. -/
def taylorTail (k R : ℝ) (N : ℕ) : ℝ := 2 * monoScale k R N

theorem taylorTail_nonneg {k R : ℝ} (hk : 0 ≤ k) (hR : 0 ≤ R) (N : ℕ) : 0 ≤ taylorTail k R N := by
  unfold taylorTail; have := monoScale_nonneg hk hR N; positivity

/-- **The Taylor polynomial approximates the plane wave in `L²(X)`:**
`‖e_v - T_N(v)‖ ≤ |B_R|^{1/2} · 2 (kR)^N / N!` for `‖v‖ ≤ 1`, `2kR ≤ N + 1`. -/
theorem norm_planeWaveL2_sub_taylorL2_le {k : ℝ} (hk : 0 ≤ k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {N : ℕ} (hN : 2 * (k * R) ≤ N + 1)
    {v : R3} (hv : ‖v‖ ≤ 1) :
    ‖planeWaveL2 k v hXsub - taylorL2 k hX hR hXsub N v‖ ≤
      ballVol R ^ (1 / 2 : ℝ) * taylorTail k R N := by
  have := NovikovVolumeEquation3D.isFiniteMeasure_restrict_X hXsub
  have hb : ∀ᵐ y ∂((volume : Measure R3).restrict X),
      ‖((planeWaveL2 k v hXsub - taylorL2 k hX hR hXsub N v : L2X X) : R3 → ℂ) y‖ ≤
        taylorTail k R N := by
    have hall : ∀ᵐ y ∂((volume : Measure R3).restrict X), ∀ a : MonoIdx N,
        (coeffL2 hX hR hXsub a : R3 → ℂ) y = coeffFun R a y :=
      ae_all_iff.mpr fun a => (memLp_coeffFun hX hR hXsub a).coeFn_toLp
    filter_upwards [Lp.coeFn_sub (planeWaveL2 k v hXsub) (taylorL2 k hX hR hXsub N v),
      planeWaveL2_ae k v hXsub, coeFn_finset_sum_smul Finset.univ (fun a => mono k R a v)
        (coeffL2 hX hR hXsub), hall, ae_restrict_mem hX] with y h1 h2 h3 h4 hy
    have hyR : ‖y‖ ≤ R := by simpa using hXsub hy
    rw [h1, Pi.sub_apply, h2, taylorL2, h3]
    simp only [h4]
    rw [sum_mono_mul_coeffFun k hR.ne' N v y, planeWaveFun]
    set x : ℂ := Complex.I * (k : ℂ) * ((⟪y, v⟫ : ℝ) : ℂ)
    have hx : ‖x‖ ≤ k * R := by
      simp only [x, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hk]
      refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm y v).trans ?_) hk
      nlinarith [norm_nonneg y, norm_nonneg v]
    have hxn : ‖x‖ / (N.succ : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity), Nat.cast_succ]
      linarith
    refine (Complex.exp_bound' hxn).trans ?_
    unfold taylorTail monoScale
    have : ‖x‖ ^ N ≤ (k * R) ^ N := pow_le_pow_left₀ (norm_nonneg _) hx N
    have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right this hf.le) zero_le_two
  refine (Lp.norm_le_of_ae_bound (taylorTail_nonneg hk hR.le N) hb).trans ?_
  exact mul_le_mul_of_nonneg_right (measureUniv_rpow_le_ballVol hR hXsub)
    (taylorTail_nonneg hk hR.le N)

/-- The coefficient bound `(k²/4π) M T |B_R|` of the Taylor coefficients of the far field. -/
def coeffBound (k : ℝ) {R : ℝ} (hR : 0 < R) (M : ℝ) : ℝ :=
  k ^ 2 / (4 * Real.pi) * M * totalOpBound k hR M *
    (ballVol R ^ (1 / 2 : ℝ) * ballVol R ^ (1 / 2 : ℝ))

/-- The approximation error `coeffBound · τ_N (2 + τ_N)`, `τ_N = taylorTail k R N`. -/
def approxErr (k : ℝ) {R : ℝ} (hR : 0 < R) (M : ℝ) (N : ℕ) : ℝ :=
  coeffBound k hR M * (taylorTail k R N * (2 + taylorTail k R N))

theorem coeffBound_nonneg {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ coeffBound k hR M := by
  have := totalOpBound_pos hk hR hM
  have := Real.rpow_nonneg (ballVol_nonneg hR.le) (1 / 2 : ℝ)
  unfold coeffBound; positivity

theorem approxErr_nonneg {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {M : ℝ} (hM : 0 ≤ M)
    (N : ℕ) : 0 ≤ approxErr k hR M N := by
  have := coeffBound_nonneg hk hR hM
  have := taylorTail_nonneg hk.le hR.le N
  unfold approxErr; positivity

theorem norm_pair_comp_le (η : LInfR3 X) {M T : ℝ} (hM : 0 ≤ M) (hηM : ‖η‖ ≤ M)
    (U : L2X X →L[ℂ] L2X X) (hU : ‖U‖ ≤ T) (x y : L2X X) :
    ‖pairCLM η x (U y)‖ ≤ M * T * (‖x‖ * ‖y‖) := by
  have h1 := (pairCLM η).le_opNorm₂ x (U y)
  have h2 := U.le_opNorm y
  have hP := (norm_pairCLM_le η).trans hηM
  calc _ ≤ ‖pairCLM η‖ * ‖x‖ * ‖U y‖ := h1
    _ ≤ M * ‖x‖ * (T * ‖y‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
          (h2.trans (mul_le_mul_of_nonneg_right hU (norm_nonneg _))) (norm_nonneg _)
          (mul_nonneg hM (norm_nonneg _))
    _ = _ := by ring

theorem norm_pair_sub_pair_le (η : LInfR3 X) {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (hηM : ‖η‖ ≤ M) (U : L2X X →L[ℂ] L2X X) (hU : ‖U‖ ≤ T) (e₁ e₂ t₁ t₂ : L2X X) {V τ : ℝ}
    (hV : 0 ≤ V) (hτ : 0 ≤ τ) (d₁ : ‖e₁ - t₁‖ ≤ V * τ) (d₂ : ‖e₂ - t₂‖ ≤ V * τ)
    (n₁ : ‖e₁‖ ≤ V) (n₂ : ‖e₂‖ ≤ V) :
    ‖pairCLM η e₁ (U e₂) - pairCLM η t₁ (U t₂)‖ ≤ M * T * (V * V) * (τ * (2 + τ)) := by
  have n₁' : ‖t₁‖ ≤ V + V * τ := by
    calc ‖t₁‖ = ‖e₁ - (e₁ - t₁)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖e₁‖ + ‖e₁ - t₁‖ := norm_sub_le _ _
      _ ≤ V + V * τ := add_le_add n₁ d₁
  have hsplit : pairCLM η e₁ (U e₂) - pairCLM η t₁ (U t₂) =
      pairCLM η (e₁ - t₁) (U e₂) + pairCLM η t₁ (U (e₂ - t₂)) := by
    simp only [map_sub, sub_apply]
    ring
  have b₁ := norm_pair_comp_le η hM hηM U hU (e₁ - t₁) e₂
  have b₂ := norm_pair_comp_le η hM hηM U hU t₁ (e₂ - t₂)
  have hMT : 0 ≤ M * T := mul_nonneg hM hT
  have c₁ : ‖e₁ - t₁‖ * ‖e₂‖ ≤ V * τ * V :=
    mul_le_mul d₁ n₂ (norm_nonneg _) (mul_nonneg hV hτ)
  have c₂ : ‖t₁‖ * ‖e₂ - t₂‖ ≤ (V + V * τ) * (V * τ) :=
    mul_le_mul n₁' d₂ (norm_nonneg _) (add_nonneg hV (mul_nonneg hV hτ))
  rw [hsplit]
  calc _ ≤ M * T * (‖e₁ - t₁‖ * ‖e₂‖) + M * T * (‖t₁‖ * ‖e₂ - t₂‖) :=
        (norm_add_le _ _).trans (add_le_add b₁ b₂)
    _ ≤ M * T * (V * τ * V) + M * T * ((V + V * τ) * (V * τ)) :=
        add_le_add (mul_le_mul_of_nonneg_left c₁ hMT) (mul_le_mul_of_nonneg_left c₂ hMT)
    _ = _ := by ring

/-- **Polynomial approximation of the far field** (existence; used only in the analysis). For a
passive `‖η‖_∞ ≤ M` there are coefficients `|c*| ≤ coeffBound` with
`|A_η(ω, θ) - P_{c*}(ω, θ)| ≤ approxErr N` for `‖ω‖, ‖θ‖ ≤ 1`, whenever `2kR ≤ N + 1`. -/
theorem exists_polyFF_approx {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X) (hp : IsPassive η)
    (hηM : ‖η‖ ≤ M) {N : ℕ} (hN : 2 * (k * R) ≤ N + 1) :
    ∃ c : MonoIdx N × MonoIdx N → ℂ, (∀ ab, ‖c ab‖ ≤ coeffBound k hR M) ∧
      ∀ ω θ : R3, ‖ω‖ ≤ 1 → ‖θ‖ ≤ 1 →
        ‖farFieldData k hX hR hXsub η ω θ - polyFF k R c ω θ‖ ≤ approxErr k hR M N := by
  have hunit := isUnit_of_passive hk hX hR hXsub η hp
  obtain ⟨U, hUdef⟩ : ∃ U, U = physTotalCLM k hX hR hXsub η hunit := ⟨_, rfl⟩
  have hUb : ‖U‖ ≤ totalOpBound k hR M := by
    rw [hUdef]; exact norm_physTotalCLM_le hX hR hXsub hk hM η hp hηM
  obtain ⟨K, hKdef⟩ : ∃ K : ℂ, K = ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) := ⟨_, rfl⟩
  have hK : ‖K‖ = k ^ 2 / (4 * Real.pi) := by
    rw [hKdef, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hT := totalOpBound_pos hk hR hM
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = ballVol R ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hV : 0 ≤ V := by rw [hVdef]; exact Real.rpow_nonneg (ballVol_nonneg hR.le) _
  have hG : ∀ a : MonoIdx N, ‖coeffL2 hX hR hXsub a‖ ≤ V := fun a => by
    rw [hVdef]; exact norm_coeffL2_le hX hR hXsub a
  have hcb : coeffBound k hR M = k ^ 2 / (4 * Real.pi) * (M * totalOpBound k hR M * (V * V)) := by
    rw [hVdef, coeffBound]; ring
  refine ⟨fun ab => K * pairCLM η (coeffL2 hX hR hXsub ab.1) (U (coeffL2 hX hR hXsub ab.2)),
    fun ab => ?_, fun ω θ hω hθ => ?_⟩
  · rw [norm_mul, hK, hcb]
    refine mul_le_mul_of_nonneg_left ((norm_pair_comp_le η hM hηM U hUb _ _).trans ?_)
      (by positivity)
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hG _) (hG _) (norm_nonneg _) hV)
      (mul_nonneg hM hT.le)
  · have hpoly : polyFF k R (N := N) (fun ab => K * pairCLM η (coeffL2 hX hR hXsub ab.1)
        (U (coeffL2 hX hR hXsub ab.2))) ω θ =
        K * pairCLM η (taylorL2 k hX hR hXsub N (-ω)) (U (taylorL2 k hX hR hXsub N θ)) := by
      unfold polyFF taylorL2
      simp only [map_sum, map_smul, sum_apply,
        smul_apply, smul_eq_mul, Finset.mul_sum, Fintype.sum_prod_type]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    have hnω : ‖-ω‖ ≤ 1 := by rwa [norm_neg]
    have d₁ := norm_planeWaveL2_sub_taylorL2_le hk.le hX hR hXsub hN hnω
    have d₂ := norm_planeWaveL2_sub_taylorL2_le hk.le hX hR hXsub hN hθ
    have n₁ := norm_planeWaveL2_le hR hXsub k (-ω)
    have n₂ := norm_planeWaveL2_le hR hXsub k θ
    rw [← hVdef] at d₁ d₂ n₁ n₂
    have hmain := norm_pair_sub_pair_le η hM hT.le hηM U hUb _ _ _ _ hV
      (taylorTail_nonneg hk.le hR.le N) d₁ d₂ n₁ n₂
    rw [farFieldData_eq_pairCLM k hX hR hXsub η hunit, ← hUdef, ← hKdef, hpoly, ← mul_sub,
      norm_mul, hK]
    calc k ^ 2 / (4 * Real.pi) * ‖pairCLM η (planeWaveL2 k (-ω) hXsub)
          (U (planeWaveL2 k θ hXsub)) - pairCLM η (taylorL2 k hX hR hXsub N (-ω))
          (U (taylorL2 k hX hR hXsub N θ))‖
        ≤ k ^ 2 / (4 * Real.pi) * (M * totalOpBound k hR M * (V * V) *
            (taylorTail k R N * (2 + taylorTail k R N))) :=
          mul_le_mul_of_nonneg_left hmain (by positivity)
      _ = approxErr k hR M N := by rw [approxErr, hcb]; ring

end Taylor

/-! ### Section 6: the finite coefficient net and the finite cap samples -/

section Net

/-- The complex grid value `τ (a + b i)`. -/
def gridC (τ : ℝ) (z : ℤ × ℤ) : ℂ := ((τ * z.1 : ℝ) : ℂ) + ((τ * z.2 : ℝ) : ℂ) * Complex.I

/-- The finite coefficient net: an integer pair in `[-m, m]²` for every coefficient. -/
def coeffNet (N m : ℕ) : Finset (MonoIdx N × MonoIdx N → ℤ × ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m

/-- The grid point `h a ∈ R3`. -/
def gridPt (h : ℝ) (a : Fin 3 → ℤ) : R3 := WithLp.toLp 2 fun i => h * (a i : ℝ)

/-- The radially projected grid point `h a / ‖h a‖`. -/
def nrmPt (h : ℝ) (a : Fin 3 → ℤ) : R3 := ‖gridPt h a‖⁻¹ • gridPt h a

/-- The finite set of sample indices: grid points in `[-n, n]³` whose projections lie in the open
cap `B(p, ε) ∩ S²`. -/
def capIdx (p : R3) (ε h : ℝ) (n : ℕ) : Finset (Fin 3 → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n).filter fun a =>
    ‖nrmPt h a‖ = 1 ∧ dist (nrmPt h a) p < ε

theorem norm_gridC_le {τ : ℝ} (hτ : 0 ≤ τ) {m : ℕ} {z : ℤ × ℤ}
    (hz : z ∈ Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m) :
    ‖gridC τ z‖ ≤ 2 * (m * τ) := by
  rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hz
  have h1 : |(z.1 : ℝ)| ≤ m := abs_le.mpr ⟨by exact_mod_cast hz.1.1, by exact_mod_cast hz.1.2⟩
  have h2 : |(z.2 : ℝ)| ≤ m := abs_le.mpr ⟨by exact_mod_cast hz.2.1, by exact_mod_cast hz.2.2⟩
  unfold gridC
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hτ]
  nlinarith

/-- Rounding a coefficient vector with `|c| ≤ m τ` down to the net, within `2τ`. -/
theorem exists_coeffNet_near {N m : ℕ} {τ : ℝ} (hτ : 0 < τ) (c : MonoIdx N × MonoIdx N → ℂ)
    (hc : ∀ ab, ‖c ab‖ ≤ m * τ) :
    ∃ z ∈ coeffNet N m, ∀ ab, ‖gridC τ (z ab) - c ab‖ ≤ 2 * τ := by
  have hfl : ∀ x : ℝ, |x| ≤ m * τ → ⌊x / τ⌋ ∈ Finset.Icc (-(m : ℤ)) m ∧
      |τ * (⌊x / τ⌋ : ℝ) - x| ≤ τ := by
    intro x hx
    have hx' : |x / τ| ≤ m := by rw [abs_div, abs_of_pos hτ, div_le_iff₀ hτ]; exact hx
    have hl := Int.floor_le (x / τ)
    have hu := Int.lt_floor_add_one (x / τ)
    refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Int.le_floor.mpr (by push_cast; linarith [(abs_le.mp hx').1])
    · exact_mod_cast hl.trans (abs_le.mp hx').2
    · have e : τ * (⌊x / τ⌋ : ℝ) - x = τ * ((⌊x / τ⌋ : ℝ) - x / τ) := by field_simp
      rw [e, abs_mul, abs_of_pos hτ]
      exact mul_le_of_le_one_right hτ.le (abs_le.mpr ⟨by linarith, by linarith⟩)
  refine ⟨fun ab => (⌊(c ab).re / τ⌋, ⌊(c ab).im / τ⌋), ?_, fun ab => ?_⟩
  · refine Fintype.mem_piFinset.mpr fun ab => Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact (hfl _ ((Complex.abs_re_le_norm _).trans (hc ab))).1
    · exact (hfl _ ((Complex.abs_im_le_norm _).trans (hc ab))).1
  · have hr := (hfl _ ((Complex.abs_re_le_norm _).trans (hc ab))).2
    have hi := (hfl _ ((Complex.abs_im_le_norm _).trans (hc ab))).2
    have he : gridC τ (⌊(c ab).re / τ⌋, ⌊(c ab).im / τ⌋) - c ab =
        ((τ * (⌊(c ab).re / τ⌋ : ℝ) - (c ab).re : ℝ) : ℂ) +
          ((τ * (⌊(c ab).im / τ⌋ : ℝ) - (c ab).im : ℝ) : ℂ) * Complex.I := by
      unfold gridC
      apply Complex.ext <;> simp
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    linarith

theorem norm_gridPt_round_sub_le {h : ℝ} (hh : 0 < h) (ω : R3) :
    ‖gridPt h (fun i => round (ω.ofLp i / h)) - ω‖ ≤ h := by
  set g := gridPt h (fun i => round (ω.ofLp i / h))
  have hi : ∀ i, ‖(g - ω).ofLp i‖ ≤ h / 2 := by
    intro i
    simp only [g, gridPt, WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs]
    have hr := abs_sub_round (ω.ofLp i / h)
    rw [abs_sub_comm] at hr
    have e : h * ((round (ω.ofLp i / h) : ℤ) : ℝ) - ω.ofLp i =
        h * (((round (ω.ofLp i / h) : ℤ) : ℝ) - ω.ofLp i / h) := by field_simp
    rw [e, abs_mul, abs_of_pos hh]
    nlinarith
  rw [EuclideanSpace.norm_eq]
  calc √(∑ i, ‖(g - ω).ofLp i‖ ^ 2) ≤ √(h ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        calc ∑ i, ‖(g - ω).ofLp i‖ ^ 2 ≤ ∑ _i : Fin 3, (h / 2) ^ 2 :=
              Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hi i) 2
          _ ≤ h ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              nlinarith
    _ = h := Real.sqrt_sq hh.le

/-- **Fill property of the cap samples:** every unit `ω` with `dist ω p ≤ ε/2` is within `2h` of
a sample of `capIdx p ε h n`, if `h ≤ 1/4`, `4h < ε` and `1/h + 1 ≤ n`. -/
theorem exists_capIdx_near {p ω : R3} {ε h : ℝ} {n : ℕ} (hh : 0 < h) (hh4 : h ≤ 1 / 4)
    (hhε : 4 * h < ε) (hn : h⁻¹ + 1 ≤ n) (hω : ‖ω‖ = 1) (hωp : dist ω p ≤ ε / 2) :
    ∃ a ∈ capIdx p ε h n, ‖ω - nrmPt h a‖ ≤ 2 * h := by
  set a : Fin 3 → ℤ := fun i => round (ω.ofLp i / h) with ha
  set g := gridPt h a with hg
  have hgω : ‖g - ω‖ ≤ h := norm_gridPt_round_sub_le hh ω
  have hgω' : |‖g‖ - 1| ≤ h := by
    rw [← hω]; exact (abs_norm_sub_norm_le g ω).trans hgω
  have hgpos : 0 < ‖g‖ := by linarith [(abs_le.mp hgω').1]
  have hnrm1 : ‖nrmPt h a‖ = 1 := by
    simp only [nrmPt, ← hg]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hgpos.ne']
  have hgn : ‖g - nrmPt h a‖ = |‖g‖ - 1| := by
    simp only [nrmPt, ← hg]
    rw [show g - ‖g‖⁻¹ • g = (1 - ‖g‖⁻¹) • g by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs, ← abs_of_pos hgpos, ← abs_mul, abs_of_pos hgpos]
    congr 1
    field_simp
  have hclose : ‖ω - nrmPt h a‖ ≤ 2 * h := by
    calc ‖ω - nrmPt h a‖ = ‖(ω - g) + (g - nrmPt h a)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖ω - g‖ + ‖g - nrmPt h a‖ := norm_add_le _ _
      _ ≤ h + h := by rw [norm_sub_rev, hgn]; exact add_le_add hgω hgω'
      _ = 2 * h := by ring
  refine ⟨a, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, hnrm1, ?_⟩, hclose⟩
  · have hωi : |ω.ofLp i| ≤ 1 := by
      have := PiLp.norm_apply_le ω i
      rw [Real.norm_eq_abs, hω] at this
      exact this
    have hx : |ω.ofLp i / h| ≤ h⁻¹ := by
      rw [abs_div, abs_of_pos hh, div_le_iff₀ hh, inv_mul_cancel₀ hh.ne']
      exact hωi
    have hr := abs_sub_round (ω.ofLp i / h)
    have hlo := (abs_le.mp hx).1
    have hhi := (abs_le.mp hx).2
    have hrl := (abs_le.mp hr).1
    have hrh := (abs_le.mp hr).2
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · have : (-(n : ℤ) : ℝ) ≤ ((round (ω.ofLp i / h) : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have : ((round (ω.ofLp i / h) : ℤ) : ℝ) ≤ ((n : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  · calc dist (nrmPt h a) p ≤ dist (nrmPt h a) ω + dist ω p := dist_triangle _ _ _
      _ ≤ 2 * h + ε / 2 := by
          rw [dist_eq_norm, norm_sub_rev]
          exact add_le_add hclose hωp
      _ < ε := by linarith

end Net

/-! ### Section 7: the choice-free continuation map -/

section Map

/-- **Discretisation parameters** of the continuation: degree bound `N`, coefficient grid
`τ (ℤ + iℤ) ∩ [-mτ, mτ]²`, sample grid `h ℤ³ ∩ [-nh, nh]³` (radially projected), misfit
threshold `thr`. -/
structure CapParams where
  /-- monomials of degree `< N` in each variable -/
  N : ℕ
  /-- coefficient grid radius (in steps) -/
  m : ℕ
  /-- coefficient grid step -/
  τ : ℝ
  /-- sample grid radius (in steps) -/
  n : ℕ
  /-- sample grid step -/
  h : ℝ
  /-- misfit threshold -/
  thr : ℝ

/-- **The cap misfit** of the coefficients `c` against the data `A`: the maximum of
`|P_c - A|` over the finite set of sample pairs in `C₁ × C₂`. -/
def capMisfit (k R : ℝ) (p₁ p₂ : R3) (ε₁ ε₂ h : ℝ) (n : ℕ) {N : ℕ} (A : R3 → R3 → ℂ)
    (c : MonoIdx N × MonoIdx N → ℂ) : ℝ≥0 :=
  (capIdx p₁ ε₁ h n ×ˢ capIdx p₂ ε₂ h n).sup fun st =>
    ‖polyFF k R c (nrmPt h st.1) (nrmPt h st.2) - A (nrmPt h st.1) (nrmPt h st.2)‖₊

/-- **The fit set:** all net coefficients whose cap misfit is at most `thr`. -/
def fitSet (k R : ℝ) (p₁ p₂ : R3) (ε₁ ε₂ : ℝ) (P : CapParams) (A : R3 → R3 → ℂ) :
    Finset (MonoIdx P.N × MonoIdx P.N → ℤ × ℤ) :=
  (coeffNet P.N P.m).filter fun z =>
    (capMisfit k R p₁ p₂ ε₁ ε₂ P.h P.n A (fun ab => gridC P.τ (z ab)) : ℝ) ≤ P.thr

/-- **The choice-free cap-to-sphere continuation:** the average of the polynomials `P_c` over the
fit set (a finite, explicitly enumerated set; `0` if it is empty). -/
def capContinueChoiceFree (k R : ℝ) (p₁ p₂ : R3) (ε₁ ε₂ : ℝ) (P : CapParams)
    (A : R3 → R3 → ℂ) (ω θ : R3) : ℂ :=
  ((fitSet k R p₁ p₂ ε₁ ε₂ P A).card : ℂ)⁻¹ *
    ∑ z ∈ fitSet k R p₁ p₂ ε₁ ε₂ P A, polyFF k R (fun ab => gridC P.τ (z ab)) ω θ

theorem capMisfit_congr (k R : ℝ) {p₁ p₂ : R3} {ε₁ ε₂ : ℝ} (h : ℝ) (n : ℕ) {N : ℕ}
    {A A' : R3 → R3 → ℂ}
    (hAA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ → A ω θ = A' ω θ)
    (c : MonoIdx N × MonoIdx N → ℂ) :
    capMisfit k R p₁ p₂ ε₁ ε₂ h n A c = capMisfit k R p₁ p₂ ε₁ ε₂ h n A' c := by
  unfold capMisfit
  refine Finset.sup_congr rfl fun st hst => ?_
  rw [Finset.mem_product] at hst
  have h1 := (Finset.mem_filter.mp hst.1).2
  have h2 := (Finset.mem_filter.mp hst.2).2
  rw [hAA _ _ h1.1 h2.1 h1.2 h2.2]

/-- **The continuation reads the data only at the finite samples in `C₁ × C₂`.** -/
theorem capContinueChoiceFree_congr (k R : ℝ) {p₁ p₂ : R3} {ε₁ ε₂ : ℝ} (P : CapParams)
    {A A' : R3 → R3 → ℂ}
    (hAA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ → A ω θ = A' ω θ) :
    capContinueChoiceFree k R p₁ p₂ ε₁ ε₂ P A = capContinueChoiceFree k R p₁ p₂ ε₁ ε₂ P A' := by
  have hS : fitSet k R p₁ p₂ ε₁ ε₂ P A = fitSet k R p₁ p₂ ε₁ ε₂ P A' := by
    unfold fitSet
    exact Finset.filter_congr fun z _ => by rw [capMisfit_congr k R P.h P.n hAA]
  unfold capContinueChoiceFree
  rw [hS]

theorem continuous_uncurry_polyFF (k R : ℝ) {N : ℕ} (c : MonoIdx N × MonoIdx N → ℂ) :
    Continuous (Function.uncurry (polyFF k R c)) := by
  unfold polyFF mono Function.uncurry
  fun_prop

/-- **The continued datum is jointly continuous on `R3 × R3`, for every data `A`.** -/
theorem continuous_uncurry_capContinueChoiceFree (k R : ℝ) (p₁ p₂ : R3) (ε₁ ε₂ : ℝ)
    (P : CapParams) (A : R3 → R3 → ℂ) :
    Continuous (Function.uncurry (capContinueChoiceFree k R p₁ p₂ ε₁ ε₂ P A)) := by
  unfold capContinueChoiceFree polyFF mono Function.uncurry
  fun_prop

theorem measurable_uncurry_capContinueChoiceFree (k R : ℝ) (p₁ p₂ : R3) (ε₁ ε₂ : ℝ)
    (P : CapParams) (A : R3 → R3 → ℂ) :
    Measurable (Function.uncurry (capContinueChoiceFree k R p₁ p₂ ε₁ ε₂ P A)) :=
  (continuous_uncurry_capContinueChoiceFree k R p₁ p₂ ε₁ ε₂ P A).measurable

end Map

/-! ### Section 8: the explicit accuracy bound for given parameters -/

section Accuracy

variable {X : Set R3}

theorem polyFF_sub (k R : ℝ) {N : ℕ} (c c' : MonoIdx N × MonoIdx N → ℂ) (ω θ : R3) :
    polyFF k R c ω θ - polyFF k R c' ω θ = polyFF k R (fun ab => c ab - c' ab) ω θ := by
  unfold polyFF
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun ab _ => by ring

theorem norm_polyFF_le {k R : ℝ} (hk : 0 ≤ k) (hR : 0 ≤ R) {N : ℕ}
    (c : MonoIdx N × MonoIdx N → ℂ) {Cc : ℝ} (hCc : 0 ≤ Cc) (hc : ∀ ab, ‖c ab‖ ≤ Cc)
    {ω θ : R3} (hω : ‖ω‖ ≤ 1) (hθ : ‖θ‖ ≤ 1) :
    ‖polyFF k R c ω θ‖ ≤ Cc * Real.exp (3 * (k * R) * 1) ^ 2 := by
  have hnω : ‖-ω‖ ≤ 1 := by rwa [norm_neg]
  set s : MonoIdx N → ℝ := fun a => monoScale k R a.1 * 1 ^ (a.1 : ℕ) with hs
  have hs0 : ∀ a, 0 ≤ s a := fun a => by
    simp only [hs, one_pow, mul_one]; exact monoScale_nonneg hk hR _
  have hterm : ∀ ab : MonoIdx N × MonoIdx N,
      ‖c ab * (mono k R ab.1 (-ω) * mono k R ab.2 θ)‖ ≤ Cc * (s ab.1 * s ab.2) := by
    intro ab
    rw [norm_mul, norm_mul]
    simp only [hs, one_pow, mul_one]
    exact mul_le_mul (hc ab) (mul_le_mul (norm_mono_le hk hR _ hnω) (norm_mono_le hk hR _ hθ)
      (norm_nonneg _) (monoScale_nonneg hk hR _)) (by positivity) hCc
  unfold polyFF
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ab _ => hterm ab).trans ?_)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hCc
  rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, sq]
  have h := sum_monoScale_le hk hR N (x := 1) zero_le_one
  exact mul_le_mul h h (Finset.sum_nonneg fun a _ => hs0 a) (Real.exp_pos _).le

theorem norm_add4_sub_le (a b c d e : ℂ) :
    ‖a + b + c + d - e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
  refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
  refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
  exact norm_add_le _ _

/-- The arc error fed into the two continuation steps:
`thr + δ + 2 approxErr N + (2mτ + coeffBound) e^{12kR} · 4h`. -/
def capArcErr (k : ℝ) {R : ℝ} (hR : 0 < R) (M δ : ℝ) (P : CapParams) : ℝ :=
  P.thr + δ + 2 * approxErr k hR M P.N +
    (2 * (P.m * P.τ) + coeffBound k hR M) * Real.exp (3 * (k * R) * 2) ^ 2 * (4 * P.h)

/-- **Accuracy of the choice-free continuation for given parameters.** If the parameters satisfy
`2kR ≤ N + 1`, `coeffBound ≤ mτ`, `0 < h ≤ 1/4`, `4h < εᵢ`, `1/h + 1 ≤ n` and
`thr ≥ δ + approxErr N + 2τ e^{6kR}`, then for data `A` within `δ` of the far field of a passive
`‖η‖_∞ ≤ M` on the open caps, `|capContinueChoiceFree A - A_η| ≤ holderStep κ₂ C (holderStep κ₁ C
(capArcErr))` on `S² × S²`, `C = contConst k hR M (2mτ)`. -/
theorem norm_capContinueChoiceFree_sub_le_of_params {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ}
    (hM : 0 ≤ M) (η : LInfR3 X) (hp : IsPassive η) (hηM : ‖η‖ ≤ M) {p₁ p₂ : R3}
    (hq₁ : ‖p₁‖ = 1) (hq₂ : ‖p₂‖ = 1) {ε₁ ε₂ δ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hδ : 0 ≤ δ)
    (P : CapParams) (hN : 2 * (k * R) ≤ P.N + 1) (hτ : 0 < P.τ)
    (hm : coeffBound k hR M ≤ P.m * P.τ) (hh : 0 < P.h) (hh4 : P.h ≤ 1 / 4)
    (hh₁ : 4 * P.h < ε₁) (hh₂ : 4 * P.h < ε₂) (hn : P.h⁻¹ + 1 ≤ P.n)
    (hthr : δ + approxErr k hR M P.N + 2 * P.τ * Real.exp (3 * (k * R) * 1) ^ 2 ≤ P.thr)
    {A : R3 → R3 → ℂ}
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
      ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ)
    (ω θ : R3) (hω : ‖ω‖ = 1) (hθ : ‖θ‖ = 1) :
    ‖capContinueChoiceFree k R p₁ p₂ ε₁ ε₂ P A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤
      holderStep (capExponent ε₂) (contConst k hR M (2 * (P.m * P.τ)))
        (holderStep (capExponent ε₁) (contConst k hR M (2 * (P.m * P.τ)))
          (capArcErr k hR M δ P)) := by
  obtain ⟨cs, hcsb, hcsa⟩ := exists_polyFF_approx hk hX hR hXsub hM η hp hηM hN
  have hCB := coeffBound_nonneg hk hR hM
  have hAE := approxErr_nonneg hk hR hM P.N
  have hmτ : 0 ≤ (P.m : ℝ) * P.τ := mul_nonneg (Nat.cast_nonneg _) hτ.le
  have hE1 : 0 ≤ 2 * P.τ * Real.exp (3 * (k * R) * 1) ^ 2 := by have := hτ.le; positivity
  have hthr0 : 0 ≤ P.thr := by linarith
  have hL0 : 0 ≤ (2 * (P.m * P.τ) + coeffBound k hR M) * Real.exp (3 * (k * R) * 2) ^ 2 :=
    mul_nonneg (by linarith) (by positivity)
  have he : 0 ≤ capArcErr k hR M δ P := by
    unfold capArcErr
    have := mul_nonneg hL0 (by linarith : (0 : ℝ) ≤ 4 * P.h)
    linarith
  set S := fitSet k R p₁ p₂ ε₁ ε₂ P A with hSdef
  set B := holderStep (capExponent ε₂) (contConst k hR M (2 * (P.m * P.τ)))
    (holderStep (capExponent ε₁) (contConst k hR M (2 * (P.m * P.τ)))
      (capArcErr k hR M δ P)) with hB
  -- the rounded Taylor coefficients pass the misfit test
  obtain ⟨zg, hzg, hzgc⟩ := exists_coeffNet_near hτ cs (fun ab => (hcsb ab).trans hm)
  have hzgS : zg ∈ S := by
    refine Finset.mem_filter.mpr ⟨hzg, ?_⟩
    have hsup : capMisfit k R p₁ p₂ ε₁ ε₂ P.h P.n A (fun ab => gridC P.τ (zg ab)) ≤
        P.thr.toNNReal := by
      refine Finset.sup_le fun st hst => ?_
      rw [Finset.mem_product] at hst
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hst.1).2
      obtain ⟨h3, h4⟩ := (Finset.mem_filter.mp hst.2).2
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hthr0]
      have e1 := norm_polyFF_le hk.le hR.le (fun ab => gridC P.τ (zg ab) - cs ab)
        (by linarith) (fun ab => hzgc ab) h1.le h3.le
      rw [← polyFF_sub] at e1
      have e2 := hcsa (nrmPt P.h st.1) (nrmPt P.h st.2) h1.le h3.le
      have e3 := hA (nrmPt P.h st.1) (nrmPt P.h st.2) h1 h3 h2 h4
      have key : polyFF k R (fun ab => gridC P.τ (zg ab)) (nrmPt P.h st.1) (nrmPt P.h st.2) -
          A (nrmPt P.h st.1) (nrmPt P.h st.2) =
          (polyFF k R (fun ab => gridC P.τ (zg ab)) (nrmPt P.h st.1) (nrmPt P.h st.2) -
            polyFF k R cs (nrmPt P.h st.1) (nrmPt P.h st.2)) +
          0 + 0 + (polyFF k R cs (nrmPt P.h st.1) (nrmPt P.h st.2) -
            farFieldData k hX hR hXsub η (nrmPt P.h st.1) (nrmPt P.h st.2)) -
          (A (nrmPt P.h st.1) (nrmPt P.h st.2) -
            farFieldData k hX hR hXsub η (nrmPt P.h st.1) (nrmPt P.h st.2)) := by ring
      rw [key]
      refine (norm_add4_sub_le _ _ _ _ _).trans ?_
      rw [norm_zero, norm_sub_rev (polyFF k R cs _ _)]
      linarith
    have := NNReal.coe_le_coe.mpr hsup
    rwa [Real.coe_toNNReal _ hthr0] at this
  -- every coefficient vector of the fit set gives a good continuation
  have hz : ∀ z ∈ S, ‖polyFF k R (fun ab => gridC P.τ (z ab)) ω θ -
      farFieldData k hX hR hXsub η ω θ‖ ≤ B := by
    intro z hzS
    obtain ⟨hzN, hzmis⟩ := Finset.mem_filter.mp hzS
    have hcz : ∀ ab, ‖gridC P.τ (z ab)‖ ≤ 2 * (P.m * P.τ) := fun ab =>
      norm_gridC_le hτ.le (Fintype.mem_piFinset.mp hzN ab)
    have hsamp : ∀ a ∈ capIdx p₁ ε₁ P.h P.n, ∀ b ∈ capIdx p₂ ε₂ P.h P.n,
        ‖polyFF k R (fun ab => gridC P.τ (z ab)) (nrmPt P.h a) (nrmPt P.h b) -
          A (nrmPt P.h a) (nrmPt P.h b)‖ ≤ P.thr := by
      intro a ha b hb
      have h1 := Finset.le_sup (f := fun st : (Fin 3 → ℤ) × (Fin 3 → ℤ) =>
        ‖polyFF k R (fun ab => gridC P.τ (z ab)) (nrmPt P.h st.1) (nrmPt P.h st.2) -
          A (nrmPt P.h st.1) (nrmPt P.h st.2)‖₊) (b := (a, b))
        (Finset.mem_product.mpr ⟨ha, hb⟩)
      have h2 := NNReal.coe_le_coe.mpr h1
      rw [coe_nnNorm] at h2
      exact h2.trans hzmis
    refine norm_polyFF_sub_farField_le_of_caps hk hX hR hXsub hM η hp hηM _ (by linarith) hcz
      hq₁ hq₂ hε₁ hε₂ he ?_ ω θ hω hθ
    intro ω' θ' hω' hθ' hd₁ hd₂
    obtain ⟨a, ha, hωa⟩ := exists_capIdx_near hh hh4 hh₁ hn hω' hd₁
    obtain ⟨b, hb, hθb⟩ := exists_capIdx_near hh hh4 hh₂ hn hθ' hd₂
    obtain ⟨ha1, ha2⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨hb1, hb2⟩ := (Finset.mem_filter.mp hb).2
    have hdc : ∀ ab, ‖gridC P.τ (z ab) - cs ab‖ ≤ 2 * (P.m * P.τ) + coeffBound k hR M :=
      fun ab => (norm_sub_le _ _).trans (add_le_add (hcz ab) (hcsb ab))
    have hLip := norm_polyFF_sub_le hk.le hR.le (fun ab => gridC P.τ (z ab) - cs ab)
      (by linarith) hdc hω'.le ha1.le hθ'.le hb1.le
    rw [← polyFF_sub, ← polyFF_sub] at hLip
    have hD : ‖ω' - nrmPt P.h a‖ + ‖θ' - nrmPt P.h b‖ ≤ 4 * P.h := by linarith
    have hLip' := hLip.trans (mul_le_mul_of_nonneg_left hD hL0)
    have hs := hsamp a ha b hb
    have hAs := hA _ _ ha1 hb1 ha2 hb2
    have hcs1 := hcsa (nrmPt P.h a) (nrmPt P.h b) ha1.le hb1.le
    have hcs2 := hcsa ω' θ' hω'.le hθ'.le
    have key : polyFF k R (fun ab => gridC P.τ (z ab)) ω' θ' -
        farFieldData k hX hR hXsub η ω' θ' =
        ((polyFF k R (fun ab => gridC P.τ (z ab)) ω' θ' - polyFF k R cs ω' θ') -
          (polyFF k R (fun ab => gridC P.τ (z ab)) (nrmPt P.h a) (nrmPt P.h b) -
            polyFF k R cs (nrmPt P.h a) (nrmPt P.h b))) +
        (polyFF k R (fun ab => gridC P.τ (z ab)) (nrmPt P.h a) (nrmPt P.h b) -
          A (nrmPt P.h a) (nrmPt P.h b)) +
        (A (nrmPt P.h a) (nrmPt P.h b) -
          farFieldData k hX hR hXsub η (nrmPt P.h a) (nrmPt P.h b)) +
        (farFieldData k hX hR hXsub η (nrmPt P.h a) (nrmPt P.h b) -
          polyFF k R cs (nrmPt P.h a) (nrmPt P.h b)) -
        (farFieldData k hX hR hXsub η ω' θ' - polyFF k R cs ω' θ') := by ring
    rw [key]
    refine (norm_add4_sub_le _ _ _ _ _).trans ?_
    unfold capArcErr
    linarith
  -- average over the (nonempty) fit set
  have hSne : S.Nonempty := ⟨zg, hzgS⟩
  have hc0 : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hSne)
  have hcard : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hSne).ne'
  have heq : capContinueChoiceFree k R p₁ p₂ ε₁ ε₂ P A ω θ - farFieldData k hX hR hXsub η ω θ =
      (S.card : ℂ)⁻¹ * ∑ z ∈ S, (polyFF k R (fun ab => gridC P.τ (z ab)) ω θ -
        farFieldData k hX hR hXsub η ω θ) := by
    unfold capContinueChoiceFree
    rw [← hSdef, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hcard, one_mul]
  rw [heq, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum := (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul S _ B hz)
  rw [nsmul_eq_mul] at hsum
  calc (S.card : ℝ)⁻¹ * ‖∑ z ∈ S, (polyFF k R (fun ab => gridC P.τ (z ab)) ω θ -
        farFieldData k hX hR hXsub η ω θ)‖ ≤ (S.card : ℝ)⁻¹ * (S.card * B) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hc0.le)
    _ = B := by field_simp

end Accuracy

/-! ### Section 9: an explicit parameter schedule, and the rate tends to zero -/

section Rate

variable {X : Set R3}

/-- The sample grid step of the schedule: `min (min δ (1/4)) (min ε₁ ε₂ / 8)`. -/
def schedStep (ε₁ ε₂ δ : ℝ) : ℝ := min (min δ (1 / 4)) (min ε₁ ε₂ / 8)

/-- The degree bound of the schedule: `⌈2kR⌉ + ⌈1/δ⌉`. -/
def schedDeg (k R δ : ℝ) : ℕ := ⌈2 * (k * R)⌉₊ + ⌈δ⁻¹⌉₊

/-- **The explicit parameter schedule** at noise level `δ`. -/
def capParams (k : ℝ) {R : ℝ} (hR : 0 < R) (M ε₁ ε₂ δ : ℝ) : CapParams where
  N := schedDeg k R δ
  m := ⌈coeffBound k hR M / δ⌉₊
  τ := δ
  n := ⌈(schedStep ε₁ ε₂ δ)⁻¹⌉₊ + 1
  h := schedStep ε₁ ε₂ δ
  thr := δ + approxErr k hR M (schedDeg k R δ) + 2 * δ * Real.exp (3 * (k * R) * 1) ^ 2

/-- **The choice-free continuation at noise level `δ`** (explicit schedule `capParams`). -/
def capContinue (k : ℝ) {R : ℝ} (hR : 0 < R) (M : ℝ) (p₁ p₂ : R3) (ε₁ ε₂ δ : ℝ)
    (A : R3 → R3 → ℂ) : R3 → R3 → ℂ :=
  capContinueChoiceFree k R p₁ p₂ ε₁ ε₂ (capParams k hR M ε₁ ε₂ δ) A

/-- The coefficient bound `2 coeffBound + 2 ≥ 2mτ` of the schedule (for `δ ≤ 1`). -/
def rateCc (k : ℝ) {R : ℝ} (hR : 0 < R) (M : ℝ) : ℝ := 2 * coeffBound k hR M + 2

/-- The arc error of the schedule. -/
def capContArcErr (k : ℝ) {R : ℝ} (hR : 0 < R) (M ε₁ ε₂ δ : ℝ) : ℝ :=
  2 * δ + 3 * approxErr k hR M (schedDeg k R δ) + 2 * δ * Real.exp (3 * (k * R) * 1) ^ 2 +
    (rateCc k hR M + coeffBound k hR M) * Real.exp (3 * (k * R) * 2) ^ 2 *
      (4 * schedStep ε₁ ε₂ δ)

/-- **The continuation rate** `holderStep κ₂ C (holderStep κ₁ C (capContArcErr δ))`,
`C = contConst k hR M (rateCc k hR M)`, `κᵢ = capExponent εᵢ`. -/
def capContinueRate (k : ℝ) {R : ℝ} (hR : 0 < R) (M ε₁ ε₂ δ : ℝ) : ℝ :=
  holderStep (capExponent ε₂) (contConst k hR M (rateCc k hR M))
    (holderStep (capExponent ε₁) (contConst k hR M (rateCc k hR M))
      (capContArcErr k hR M ε₁ ε₂ δ))

theorem contConst_mono (k : ℝ) {R : ℝ} (hR : 0 < R) (M : ℝ) {Cc Cc' : ℝ} (h : Cc ≤ Cc') :
    contConst k hR M Cc ≤ contConst k hR M Cc' := by
  unfold contConst polyStrip
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (Real.exp_pos (3 * (k * R) * 1)).le) (Real.exp_pos (3 * (k * R) * (2 * Real.exp 1))).le
  linarith

/-- **HEADLINE (explicit accuracy).** For a passive `‖η‖_∞ ≤ M` on `X ⊆ B̄(0, R)` and data `A`
within `δ ∈ (0, 1]` of its far field on the open caps `C₁ × C₂` (nothing assumed off the caps, no
measurability), the choice-free continuation is within `capContinueRate δ` of the far field on
all of `S² × S²`. -/
theorem norm_capContinueChoiceFree_sub_le {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X)
    (hp : IsPassive η) (hηM : ‖η‖ ≤ M) {p₁ p₂ : R3} (hq₁ : ‖p₁‖ = 1) (hq₂ : ‖p₂‖ = 1)
    {ε₁ ε₂ δ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {A : R3 → R3 → ℂ}
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
      ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ)
    (ω θ : R3) (hω : ‖ω‖ = 1) (hθ : ‖θ‖ = 1) :
    ‖capContinue k hR M p₁ p₂ ε₁ ε₂ δ A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤
      capContinueRate k hR M ε₁ ε₂ δ := by
  have hCB := coeffBound_nonneg hk hR hM
  have hAE := approxErr_nonneg hk hR hM (schedDeg k R δ)
  have hε : 0 < min ε₁ ε₂ / 8 := div_pos (lt_min hε₁ hε₂) (by norm_num)
  have hh : 0 < schedStep ε₁ ε₂ δ := lt_min (lt_min hδ (by norm_num)) hε
  have hh4 : schedStep ε₁ ε₂ δ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hhd : schedStep ε₁ ε₂ δ ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hhε : schedStep ε₁ ε₂ δ ≤ min ε₁ ε₂ / 8 := min_le_right _ _
  have hm1 : (⌈coeffBound k hR M / δ⌉₊ : ℝ) < coeffBound k hR M / δ + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hCB hδ.le)
  have hm2 : coeffBound k hR M / δ ≤ (⌈coeffBound k hR M / δ⌉₊ : ℝ) := Nat.le_ceil _
  have hmτ : coeffBound k hR M ≤ (⌈coeffBound k hR M / δ⌉₊ : ℝ) * δ := by
    have := mul_le_mul_of_nonneg_right hm2 hδ.le
    rwa [div_mul_cancel₀ _ hδ.ne'] at this
  have hmτ' : 2 * ((⌈coeffBound k hR M / δ⌉₊ : ℝ) * δ) ≤ rateCc k hR M := by
    have := mul_le_mul_of_nonneg_right hm1.le hδ.le
    rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul] at this
    unfold rateCc
    linarith
  have hN : 2 * (k * R) ≤ ((capParams k hR M ε₁ ε₂ δ).N : ℝ) + 1 := by
    change 2 * (k * R) ≤ ((⌈2 * (k * R)⌉₊ + ⌈δ⁻¹⌉₊ : ℕ) : ℝ) + 1
    push_cast
    have := Nat.le_ceil (2 * (k * R))
    have : (0 : ℝ) ≤ ⌈δ⁻¹⌉₊ := Nat.cast_nonneg _
    linarith
  have hn : (schedStep ε₁ ε₂ δ)⁻¹ + 1 ≤ ((⌈(schedStep ε₁ ε₂ δ)⁻¹⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil (schedStep ε₁ ε₂ δ)⁻¹]
  have h := norm_capContinueChoiceFree_sub_le_of_params hk hX hR hXsub hM η hp hηM hq₁ hq₂
    hε₁ hε₂ hδ.le (capParams k hR M ε₁ ε₂ δ) hN hδ hmτ hh hh4
    (show 4 * schedStep ε₁ ε₂ δ < ε₁ by have := min_le_left ε₁ ε₂; linarith)
    (show 4 * schedStep ε₁ ε₂ δ < ε₂ by have := min_le_right ε₁ ε₂; linarith)
    hn le_rfl hA ω θ hω hθ
  have hCC : contConst k hR M (2 * (((capParams k hR M ε₁ ε₂ δ).m : ℝ) *
      (capParams k hR M ε₁ ε₂ δ).τ)) ≤ contConst k hR M (rateCc k hR M) :=
    contConst_mono k hR M hmτ'
  have hm0 : (0 : ℝ) ≤ ((capParams k hR M ε₁ ε₂ δ).m : ℝ) := Nat.cast_nonneg _
  have hC0 : 0 ≤ contConst k hR M (2 * (((capParams k hR M ε₁ ε₂ δ).m : ℝ) *
      (capParams k hR M ε₁ ε₂ δ).τ)) :=
    contConst_nonneg hk hR hM (mul_nonneg zero_le_two (mul_nonneg hm0 hδ.le))
  have hE0 : 0 ≤ capArcErr k hR M δ (capParams k hR M ε₁ ε₂ δ) := by
    change 0 ≤ (δ + approxErr k hR M (schedDeg k R δ) + 2 * δ * Real.exp (3 * (k * R) * 1) ^ 2) +
      δ + 2 * approxErr k hR M (schedDeg k R δ) + (2 * ((⌈coeffBound k hR M / δ⌉₊ : ℝ) * δ) +
        coeffBound k hR M) * Real.exp (3 * (k * R) * 2) ^ 2 * (4 * schedStep ε₁ ε₂ δ)
    have : (0 : ℝ) ≤ ⌈coeffBound k hR M / δ⌉₊ := Nat.cast_nonneg _
    have := hδ.le
    positivity
  have hEE : capArcErr k hR M δ (capParams k hR M ε₁ ε₂ δ) ≤ capContArcErr k hR M ε₁ ε₂ δ := by
    change (δ + approxErr k hR M (schedDeg k R δ) + 2 * δ * Real.exp (3 * (k * R) * 1) ^ 2) +
      δ + 2 * approxErr k hR M (schedDeg k R δ) + (2 * ((⌈coeffBound k hR M / δ⌉₊ : ℝ) * δ) +
        coeffBound k hR M) * Real.exp (3 * (k * R) * 2) ^ 2 * (4 * schedStep ε₁ ε₂ δ) ≤ _
    unfold capContArcErr
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add_right hmτ' (coeffBound k hR M)) (by positivity : (0 : ℝ) ≤
        Real.exp (3 * (k * R) * 2) ^ 2)) (by linarith : (0 : ℝ) ≤ 4 * schedStep ε₁ ε₂ δ)
    linarith
  refine h.trans (holderStep_mono (capExponent_pos _).le (capExponent_le_one _) hC0 hCC
    (holderStep_nonneg hC0 hE0) ?_)
  exact holderStep_mono (capExponent_pos _).le (capExponent_le_one _) hC0 hCC hE0 hEE

theorem tendsto_holderStep {κ C : ℝ} (hκ : 0 < κ) {f : ℝ → ℝ} {l : Filter ℝ}
    (hf : Tendsto f l (𝓝 0)) : Tendsto (fun x => holderStep κ C (f x)) l (𝓝 0) := by
  have h := ((Real.continuousAt_rpow_const 0 κ (Or.inr hκ.le)).tendsto.comp hf).mul_const
    (C ^ (1 - κ))
  rw [Real.zero_rpow hκ.ne', zero_mul] at h
  exact h

theorem tendsto_capContArcErr {k : ℝ} {R : ℝ} (hR : 0 < R) (M : ℝ) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    Tendsto (capContArcErr k hR M ε₁ ε₂) (𝓝[>] 0) (𝓝 0) := by
  have hδ : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hN : Tendsto (fun δ : ℝ => schedDeg k R δ) (𝓝[>] 0) atTop :=
    tendsto_atTop_mono (fun δ => Nat.le_add_left _ _)
      (tendsto_nat_ceil_atTop.comp tendsto_inv_nhdsGT_zero)
  have hms : Tendsto (fun n : ℕ => monoScale k R n) atTop (𝓝 0) := by
    unfold monoScale
    exact FloorSemiring.tendsto_pow_div_factorial_atTop (k * R)
  have htail : Tendsto (fun δ : ℝ => taylorTail k R (schedDeg k R δ)) (𝓝[>] 0) (𝓝 0) := by
    unfold taylorTail
    simpa using (hms.comp hN).const_mul 2
  have happrox : Tendsto (fun δ : ℝ => approxErr k hR M (schedDeg k R δ)) (𝓝[>] 0) (𝓝 0) := by
    unfold approxErr
    simpa using (htail.mul (htail.const_add 2)).const_mul (coeffBound k hR M)
  have hc : 0 < min ε₁ ε₂ / 8 := div_pos (lt_min hε₁ hε₂) (by norm_num)
  have hstep : Tendsto (fun δ : ℝ => schedStep ε₁ ε₂ δ) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous fun δ : ℝ => schedStep ε₁ ε₂ δ := by
      unfold schedStep; fun_prop
    have h0 : schedStep ε₁ ε₂ 0 = 0 := by
      unfold schedStep
      rw [min_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 4), min_eq_left hc.le]
    simpa [h0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  unfold capContArcErr
  simpa using (((hδ.const_mul 2).add (happrox.const_mul 3)).add
    ((hδ.const_mul 2).mul_const (Real.exp (3 * (k * R) * 1) ^ 2))).add
    ((hstep.const_mul 4).const_mul
      ((rateCc k hR M + coeffBound k hR M) * Real.exp (3 * (k * R) * 2) ^ 2))

/-- **HEADLINE (the rate tends to zero):** `capContinueRate δ → 0` as `δ → 0⁺`. -/
theorem tendsto_capContinueRate {k : ℝ} {R : ℝ} (hR : 0 < R) (M : ℝ) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    Tendsto (capContinueRate k hR M ε₁ ε₂) (𝓝[>] 0) (𝓝 0) :=
  tendsto_holderStep (capExponent_pos ε₂)
    (tendsto_holderStep (capExponent_pos ε₁) (tendsto_capContArcErr hR M hε₁ hε₂))

/-- **CAPSTONE: choice-free limited-aperture continuation** (3D, passive media). The map
`capContinue δ` (explicit, choice-free) is jointly continuous for every data `A`, reads `A` only
on the open caps `C₁ × C₂`, is within `capContinueRate δ` of the far field of every passive
`‖η‖_∞ ≤ M` whose far field is `δ`-close to `A` on the caps (`0 < δ ≤ 1`), and
`capContinueRate δ → 0` as `δ → 0⁺`. -/
theorem capContinue_capstone {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M) {p₁ p₂ : R3}
    (hq₁ : ‖p₁‖ = 1) (hq₂ : ‖p₂‖ = 1) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    (∀ (δ : ℝ) (A : R3 → R3 → ℂ),
      Continuous (Function.uncurry (capContinue k hR M p₁ p₂ ε₁ ε₂ δ A))) ∧
    (∀ (δ : ℝ) (A A' : R3 → R3 → ℂ), (∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ →
      dist θ p₂ < ε₂ → A ω θ = A' ω θ) →
      capContinue k hR M p₁ p₂ ε₁ ε₂ δ A = capContinue k hR M p₁ p₂ ε₁ ε₂ δ A') ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ η : LInfR3 X, IsPassive η → ‖η‖ ≤ M →
      ∀ A : R3 → R3 → ℂ, (∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
        ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ) →
      ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
        ‖capContinue k hR M p₁ p₂ ε₁ ε₂ δ A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤
          capContinueRate k hR M ε₁ ε₂ δ) ∧
    Tendsto (capContinueRate k hR M ε₁ ε₂) (𝓝[>] 0) (𝓝 0) :=
  ⟨fun _ A => continuous_uncurry_capContinueChoiceFree k R p₁ p₂ ε₁ ε₂ _ A,
    fun _ _ _ hAA => capContinueChoiceFree_congr k R _ hAA,
    fun _ hδ hδ1 η hp hηM _ hA ω θ hω hθ => norm_capContinueChoiceFree_sub_le hk hX hR hXsub hM
      η hp hηM hq₁ hq₂ hε₁ hε₂ hδ hδ1 hA ω θ hω hθ,
    tendsto_capContinueRate hR M hε₁ hε₂⟩

end Rate

end MathlibExt.Analysis.Scattering.ChoiceFreeCapContinuation3D
