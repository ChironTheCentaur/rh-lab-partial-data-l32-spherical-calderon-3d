/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D

/-!
# Bukhgeim CGO Remainder: Abstract Resolvent Layer (DT closure link 5, rung 2a)

Bukhgeim's complex geometric optics solutions of `(Δ + V) u = 0` in the plane have the form
`u = e^{τ (z - z₀)²} (1 + r)`, where the remainder solves
`r = -(1/4) ∂̄⁻¹[e^{-2iτψ} ∂⁻¹(e^{2iτψ} V (1 + r))]`, `ψ = Im (z - z₀)²`. Writing
`A_τ = ∂̄⁻¹ ∘ e^{-2iτψ}`, `K = ∂⁻¹` and `B_τ = -(1/4) e^{2iτψ} V`, this is the fixed-point
problem `r = A_τ (K (B_τ (1 + r)))`.

This file proves the functional-analytic and oscillatory part of the construction, independent
of the concrete Cauchy transforms (rung 2b):

* `eventually_norm_le_on_compact`, `tendsto_opNorm_comp_compact`: a uniformly bounded family
  tending to `0` strongly tends to `0` in operator norm after a compact operator.
* `norm_le_of_eq_apply_add`, `existsUnique_eq_apply_add`, `exists_remainder_tendsto_zero`:
  Neumann solvability of `r = S (f + r)` for `‖S‖ < 1`, with `‖r‖ ≤ ‖S‖ ‖f‖ / (1 - ‖S‖)`.
* `bukhgeim_remainder_tendsto_zero`: if `A_τ` is uniformly bounded and tends to `0` strongly,
  `K` is compact and `B_τ` is uniformly bounded, the remainder equation is eventually uniquely
  solvable and `‖r_τ‖ → 0`.
* `tendsto_integral_mul_chirp` (chirp Riemann-Lebesgue lemma on `L¹(ℝ²)`) and
  `tendsto_twisted_kernel_apply`: the oscillatory input that makes `A_τ → 0` strongly.

Not here: the concrete operators `∂̄⁻¹, ∂⁻¹` on a disc, their boundedness and compactness, and
the identity `∂̄ ∂̄⁻¹ f = f` (rung 2b); the `o(1/τ)` remainder pairing (rung 3).

## References

* A. L. Bukhgeim, *Recovering a potential from Cauchy data in the two-dimensional case*,
  J. Inverse Ill-Posed Probl. 16 (2008), 19-33.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.BukhgeimCGOResolvent2D

open MeasureTheory Real Filter Topology Complex
open scoped FourierTransform
open MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D


section Abstract
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  {ι : Type*} {l : Filter ι}

theorem eventually_norm_le_on_compact {A : ι → F →L[ℂ] G} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i, ‖A i‖ ≤ M) (hA : ∀ y, Tendsto (fun i => A i y) l (𝓝 0)) {C : Set F}
    (hC : IsCompact C) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in l, ∀ y ∈ C, ‖A i y‖ ≤ ε := by
  have hδ : 0 < ε / (2 * (M + 1)) := by positivity
  obtain ⟨t, htC, htf, hcov⟩ := finite_cover_balls_of_compact hC hδ
  have hev : ∀ᶠ i in l, ∀ c ∈ t, ‖A i c‖ < ε / 2 := by
    refine (htf.eventually_all).2 fun c _ => ?_
    have := (hA c).norm
    simp only [norm_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hev] with i hi y hy
  obtain ⟨c, hct, hyc⟩ := Set.mem_iUnion₂.1 (hcov hy)
  rw [Metric.mem_ball, dist_eq_norm] at hyc
  have h1 : ‖A i y‖ ≤ ‖A i c‖ + ‖A i (y - c)‖ := by
    have := norm_add_le (A i c) (A i (y - c))
    rwa [map_sub, add_sub_cancel, ← map_sub] at this
  have h2 : ‖A i (y - c)‖ ≤ M * (ε / (2 * (M + 1))) :=
    ((A i).le_opNorm _).trans (mul_le_mul (hM i) hyc.le (norm_nonneg _) hM0)
  have h3 : M * (ε / (2 * (M + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith [hi c hct]

/-- **Strong-to-norm upgrade.** A uniformly bounded family converging to `0` strongly converges
to `0` in operator norm after composition with a compact operator. -/
theorem tendsto_opNorm_comp_compact {A : ι → F →L[ℂ] G} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i, ‖A i‖ ≤ M) (hA : ∀ y, Tendsto (fun i => A i y) l (𝓝 0)) {K : E →L[ℂ] F}
    (hK : IsCompactOperator K) : Tendsto (fun i => ‖(A i).comp K‖) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hC := hK.isCompact_closure_image_closedBall 1
  filter_upwards [eventually_norm_le_on_compact hM0 hM hA hC (half_pos hε)] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hε).le
    fun x hx => ?_) (half_lt_self hε)
  refine hi (K x) (subset_closure ⟨x, ?_, rfl⟩)
  rw [Metric.mem_closedBall, dist_zero_right, hx]

end Abstract
section Neumann
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {ι : Type*} {l : Filter ι}

/-- Fixed points of `r = S (f + r)` are controlled by `‖S‖ ‖f‖ / (1 - ‖S‖)`. -/
theorem norm_le_of_eq_apply_add {S : E →L[ℂ] E} (hS : ‖S‖ < 1) {f r : E} (hr : r = S (f + r)) :
    ‖r‖ ≤ ‖S‖ * ‖f‖ / (1 - ‖S‖) := by
  have h : ‖r‖ ≤ ‖S‖ * (‖f‖ + ‖r‖) := by
    calc ‖r‖ = ‖S (f + r)‖ := by rw [← hr]
      _ ≤ ‖S‖ * ‖f + r‖ := S.le_opNorm _
      _ ≤ ‖S‖ * (‖f‖ + ‖r‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
  rw [le_div_iff₀ (by linarith)]
  nlinarith [norm_nonneg S]

/-- **Neumann solvability.** If `‖S‖ < 1` then `r = S (f + r)` has exactly one solution. -/
theorem existsUnique_eq_apply_add [CompleteSpace E] {S : E →L[ℂ] E} (hS : ‖S‖ < 1) (f : E) :
    ∃! r : E, r = S (f + r) := by
  have hS' : ‖(S : E →L[ℂ] E)‖ < 1 := hS
  set U := Units.oneSub S hS'
  have h2 : (↑U : E →L[ℂ] E) = 1 - S := rfl
  refine ⟨(↑U⁻¹ : E →L[ℂ] E) (S f), ?_, fun r hr => ?_⟩
  · have h1 : (↑U⁻¹ : E →L[ℂ] E) (S f) - S ((↑U⁻¹ : E →L[ℂ] E) (S f)) = S f := by
      have := DFunLike.congr_fun U.mul_inv (S f)
      rw [h2] at this
      simpa using this
    change _ = _
    rw [sub_eq_iff_eq_add] at h1
    rw [map_add]
    exact h1
  · simp only at hr
    have h3 : (↑U⁻¹ : E →L[ℂ] E) r - (↑U⁻¹ : E →L[ℂ] E) (S r) = r := by
      have := DFunLike.congr_fun U.inv_mul r
      rw [h2] at this
      simpa using this
    have e : r - S r = S f := by
      nth_rewrite 1 [hr]; rw [map_add]; abel
    rw [← e, map_sub, h3]

/-- **Vanishing remainder.** If `‖S i‖ → 0`, the equations `r = S i (f + r)` are eventually
uniquely solvable and the solutions tend to `0`. -/
theorem exists_remainder_tendsto_zero [CompleteSpace E] {S : ι → E →L[ℂ] E}
    (hS : Tendsto (fun i => ‖S i‖) l (𝓝 0)) (f : E) : ∃ r : ι → E, (∀ᶠ i in l, r i = S i (f + r i) ∧
      ∀ r' : E, r' = S i (f + r') → r' = r i) ∧ Tendsto (fun i => ‖r i‖) l (𝓝 0) := by
  classical
  have hev : ∀ᶠ i in l, ‖S i‖ < 1 := hS.eventually (gt_mem_nhds one_pos)
  let r : ι → E := fun i =>
    if h : ‖S i‖ < 1 then (existsUnique_eq_apply_add h f).exists.choose else 0
  have hr : ∀ i, ‖S i‖ < 1 → r i = S i (f + r i) ∧ ∀ r' : E, r' = S i (f + r') → r' = r i := by
    intro i h
    have hspec := (existsUnique_eq_apply_add h f).exists.choose_spec
    simp only [r, h]
    exact ⟨hspec, fun r' hr' => (existsUnique_eq_apply_add h f).unique hr' hspec⟩
  refine ⟨r, hev.mono fun i h => hr i h, ?_⟩
  have hbound : Tendsto (fun i => ‖S i‖ * ‖f‖ / (1 - ‖S i‖)) l (𝓝 0) := by
    have := (hS.mul_const ‖f‖).div (tendsto_const_nhds.sub hS) (by simp : (1 : ℝ) - 0 ≠ 0)
    simp only [zero_mul, sub_zero, zero_div] at this
    exact this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound
  filter_upwards [hev] with i hi
  exact norm_le_of_eq_apply_add hi (hr i hi).1

/-- **Abstract Bukhgeim CGO remainder.** Let `A i` (the conjugated `∂̄⁻¹`) be uniformly bounded
and tend to `0` strongly, `K` (the `∂⁻¹` step) be compact, and `B i` (multiplier times
potential) be uniformly bounded. Then the remainder equation `r = A i (K (B i (f + r)))` is
eventually uniquely solvable and its solution tends to `0`. -/
theorem bukhgeim_remainder_tendsto_zero [CompleteSpace E] {A : ι → E →L[ℂ] E} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i, ‖A i‖ ≤ M) (hA : ∀ y, Tendsto (fun i => A i y) l (𝓝 0)) {K : E →L[ℂ] E}
    (hK : IsCompactOperator K) {B : ι → E →L[ℂ] E} {N : ℝ} (hN : ∀ i, ‖B i‖ ≤ N) (f : E) :
    ∃ r : ι → E, (∀ᶠ i in l, r i = A i (K (B i (f + r i))) ∧
      ∀ r' : E, r' = A i (K (B i (f + r'))) → r' = r i) ∧
      Tendsto (fun i => ‖r i‖) l (𝓝 0) := by
  have hAK := tendsto_opNorm_comp_compact hM0 hM hA hK
  have hS : Tendsto (fun i => ‖((A i).comp K).comp (B i)‖) l (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) (by simpa using hAK.mul_const N)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (hN i) (norm_nonneg _))
  simpa using exists_remainder_tendsto_zero hS f

end Neumann

section ChirpRL

theorem integral_mul_chirp_y (g : ℝ → ℂ) (a c y₀ : ℝ) :
    ∫ y, g y * chirp a c (y - y₀) =
      Complex.exp (((-(2 * π * (a * c) * y₀) : ℝ) : ℂ) * I) * 𝓕 g (-(a * c)) := by
  rw [Real.fourier_eq', ← integral_const_mul]
  congr 1; ext y
  simp only [chirp, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  rw [mul_comm (g y), ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

theorem norm_integral_mul_chirp_y (g : ℝ → ℂ) (a c y₀ : ℝ) :
    ‖∫ y, g y * chirp a c (y - y₀)‖ = ‖𝓕 g (-(a * c))‖ := by
  rw [integral_mul_chirp_y, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem tendsto_neg_mul_cocompact {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun a : ℝ => -(a * c)) atTop (cocompact ℝ) := by
  rcases hc.lt_or_gt with h | h
  · have : Tendsto (fun a : ℝ => a * -c) atTop atTop := tendsto_id.atTop_mul_const (by linarith)
    exact (this.congr fun a => by ring).mono_right atTop_le_cocompact
  · have : Tendsto (fun a : ℝ => a * c) atTop atTop := tendsto_id.atTop_mul_const h
    exact (tendsto_neg_atTop_atBot.comp this).mono_right atBot_le_cocompact

/-- **Chirp Riemann-Lebesgue lemma.** For every `h ∈ L¹(ℝ²)` and every centre `z₀`, the Bukhgeim
chirp pairing `∫ h(z) e^{2π i a (x - x₀)(y - y₀)} dz` tends to `0` as `a → ∞`. -/
theorem tendsto_integral_mul_chirp {h : ℝ × ℝ → ℂ} (hh : Integrable h) (z₀ : ℝ × ℝ) :
    Tendsto (fun a : ℝ => ∫ z, h z * chirp a (z.1 - z₀.1) (z.2 - z₀.2)) atTop (𝓝 0) := by
  have hhp : Integrable h (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  have hint : ∀ a : ℝ, Integrable (fun z : ℝ × ℝ => h z * chirp a (z.1 - z₀.1) (z.2 - z₀.2))
      (volume.prod volume) := by
    intro a
    have hc : Continuous fun z : ℝ × ℝ => chirp a (z.1 - z₀.1) (z.2 - z₀.2) := by
      unfold chirp; fun_prop
    exact (hhp.bdd_mul (c := 1) hc.aestronglyMeasurable
      (Eventually.of_forall fun _ => (norm_chirp _ _ _).le)).congr
      (Eventually.of_forall fun _ => mul_comm _ _)
  have e : ∀ a : ℝ, ∫ z, h z * chirp a (z.1 - z₀.1) (z.2 - z₀.2) =
      ∫ x, ∫ y, h (x, y) * chirp a (x - z₀.1) (y - z₀.2) := by
    intro a; rw [Measure.volume_eq_prod, integral_prod _ (hint a)]
  refine Tendsto.congr (fun a => (e a).symm) ?_
  have key : Tendsto (fun a : ℝ => ∫ x, ∫ y, h (x, y) * chirp a (x - z₀.1) (y - z₀.2)) atTop
      (𝓝 (∫ _x : ℝ, (0 : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ∫ y, ‖h (x, y)‖) ?_ ?_ hhp.norm.integral_prod_left ?_
    · exact Eventually.of_forall fun a => (hint a).aestronglyMeasurable.integral_prod_right'
    · refine Eventually.of_forall fun a => Eventually.of_forall fun x => ?_
      refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
      congr 1; ext y; rw [norm_mul, norm_chirp, mul_one]
    · have hne : ∀ᵐ x : ℝ, x ≠ z₀.1 := by
        have := (Set.countable_singleton z₀.1).ae_notMem (volume : Measure ℝ)
        filter_upwards [this] with x hx using hx
      filter_upwards [hne] with x hx
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [norm_integral_mul_chirp_y (fun y => h (x, y))]
      have := (Real.zero_at_infty_fourier (fun y => h (x, y))).comp
        (tendsto_neg_mul_cocompact (sub_ne_zero.2 hx))
      exact this.norm.congr' (Eventually.of_forall fun _ => by simp) |>.trans (by simp)
  simpa using key

/-- **Twisted kernel values vanish.** For a kernel row `k z ·` with `k z · g ∈ L¹(ℝ²)` (the
Cauchy kernel `1/(π (z - ζ))` times a potential term, in rung 2b), the chirp-twisted value
`∫ k(z, ζ) g(ζ) e^{2π i a (ξ - x₀)(η - y₀)} dζ` tends to `0`: the pointwise form of the strong
convergence `A_τ → 0` required by `bukhgeim_remainder_tendsto_zero`. -/
theorem tendsto_twisted_kernel_apply {k : ℝ × ℝ → ℝ × ℝ → ℂ} {g : ℝ × ℝ → ℂ} (z z₀ : ℝ × ℝ)
    (hkg : Integrable (fun ζ => k z ζ * g ζ)) :
    Tendsto (fun a : ℝ => ∫ ζ, k z ζ * g ζ * chirp a (ζ.1 - z₀.1) (ζ.2 - z₀.2)) atTop (𝓝 0) :=
  tendsto_integral_mul_chirp hkg z₀

end ChirpRL

end MathlibExt.Analysis.Scattering.BukhgeimCGOResolvent2D

end
