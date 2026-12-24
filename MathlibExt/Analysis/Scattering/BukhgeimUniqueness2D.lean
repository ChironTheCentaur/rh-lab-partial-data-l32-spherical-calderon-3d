/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D

/-!
# Bukhgeim Uniqueness in Two Dimensions (DT closure link 5, rung 3b)

Rungs 1-3a built the pieces of Bukhgeim's 2D uniqueness proof: stationary phase for the
quadratic phase `ψ(ζ) = Im (ζ - z₀)²` (`ae_eq_zero_of_bukhgeimMoment_isLittleO`), the CGO
solutions `e^{τ(z - z₀)²}(1 + r_τ)` on the disc `D_ρ` with `‖r_τ‖ → 0` for each fixed centre and
`τ → +∞`, and the oscillatory decay `‖∂̄⁻¹(e^{2iσψ} f)‖ ≤ K |σ|^{-6/11}` for `f ∈ C¹_c(D_ρ)`.
This file closes the argument.

* `exists_isC1c_approx`: `C¹_c(D_ρ)` is dense in `L²(D_ρ)` (smooth approximation from Mathlib
  plus a bump cut-off; the annulus costs `G √(π(ρ² - r²))`).
* `tendsto_twistedDbarInv_largeTau`, `exists_norm_cgoOp_le`: `A_τ y → 0` **uniformly in the
  centre** `z₀ ∈ ℂ` and for **both signs** of `τ` (filter `largeTau`), hence
  `‖S_τ‖ = ‖A_τ ∂⁻¹ B_τ‖ ≤ 1/2` for `|τ| ≥ T`, uniformly in `z₀` (compactness of `∂⁻¹`).
* `exists_remainder_decay`: for `V ∈ C¹_c(D_ρ)` the remainder equation `r = S_τ(1 + r)` is
  solvable for `|τ| ≥ T` and every solution has `‖r‖ ≤ C |τ|^{-6/11}` and
  `‖∂⁻¹ B_τ (1 + r)‖ ≤ C |τ|^{-6/11}`, uniformly in `z₀`.
* `exists_norm_integral_phase_mul_twistedDbarInv_le`: duality,
  `|∫ p e^{2iσψ} A_σ g| ≤ K |σ|^{-6/11} ‖g‖` for `p ∈ C¹_c(D_ρ)`.
* `exists_pairing_sub_moment_le`: with `u₁ = e^{τ(z-z₀)²}(1 + r₁)` (for `V₁`, parameter `τ`) and
  `u₂ = conj(e^{-τ(z-z₀)²}(1 + r₂))` (for `V̄₂`, parameter `-τ`),
  `|∫ (V₁ - V₂) u₁ u₂ - ∫ (V₁ - V₂) e^{2iτψ}| ≤ D |τ|^{-12/11}`, uniformly in `z₀`.
* `eq_zero_of_moment_le`: moments `O(τ^{-12/11}) = o(1/τ)` for all centres give `q = 0`
  (translation to rung 1's `bukhgeimMoment` on `ℝ²`, chirp `a = 2τ/π`).
* Rung L1: the remainder, pairing and moment lemmas take Lipschitz potentials (`IsLipc`, via
  `BukhgeimLipschitzDecay2D`); `bukhgeim_uniqueness_of_isLipc` and `eq_of_cgo_orthogonal_of_isLipc`
  are the Lipschitz headlines, and the `C¹_c` ones below are corollaries.
* **`bukhgeim_uniqueness`**: for `V₁, V₂ ∈ C¹_c(D_ρ)`, if `∫_{D_ρ} (V₁ - V₂) u₁ u₂ = 0` for all
  `L²(D_ρ)` distributional solutions of `(Δ + V_j) u_j = 0`, then `V₁ = V₂`.
  `eq_of_cgo_orthogonal` is the same with orthogonality assumed only for the CGO pairs and
  large `τ`.

Not here (rung 4): the Alessandrini identity turning equal Cauchy data (or equal box data)
into the orthogonality hypothesis, and the cut-off `χ k²(1 + η)` for the DT potential.

## References

* A. L. Bukhgeim, *Recovering a potential from Cauchy data in the two-dimensional case*,
  J. Inverse Ill-Posed Probl. 16 (2008), 19-33.
* E. Blåsten, *On the Gel'fand-Calderón inverse problem in two dimensions*, PhD thesis,
  University of Helsinki (2013).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Real Complex
open scoped ComplexConjugate ENNReal NNReal Laplacian
open MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D
open MathlibExt.Analysis.Scattering.BukhgeimCGOResolvent2D
open MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D
open MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D
open MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D
open MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D

namespace MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D

/-- `f ∈ C¹_c(D_ρ)`: `C¹` with compact support inside the open disc `D_ρ`. -/
structure IsC1c (ρ : ℝ) (f : ℂ → ℂ) : Prop where
  contDiff : ContDiff ℝ 1 f
  hasCompactSupport : HasCompactSupport f
  tsupport_subset : tsupport f ⊆ disc ρ

/-- `C¹_c(D_ρ) ⊆ Lip_c(D_ρ)`: rungs 3b-6 hold for Lipschitz potentials (rung L1). -/
theorem IsC1c.isLipc {ρ : ℝ} {f : ℂ → ℂ} (h : IsC1c ρ f) : IsLipc ρ f :=
  isLipc_of_contDiff h.contDiff h.hasCompactSupport h.tsupport_subset

section Density

/-- `L²(D_ρ)` bound for a bounded function vanishing on the closed disc of radius `r < ρ`. -/
theorem eLpNorm_annulus_le {ρ r : ℝ} (hr : 0 < r) (hrρ : r < ρ) {g : ℂ → ℂ}
    (hg : AEStronglyMeasurable g (μD ρ)) {G : ℝ} (hG : 0 ≤ G) (hb : ∀ ζ, ‖g ζ‖ ≤ G)
    (h0 : ∀ ζ ∈ Metric.closedBall (0 : ℂ) r, g ζ = 0) :
    eLpNorm g 2 (μD ρ) ≤ ENNReal.ofReal (G * √(π * (ρ ^ 2 - r ^ 2))) := by
  set B := Metric.closedBall (0 : ℂ) r
  have hpos : 0 ≤ π * (ρ ^ 2 - r ^ 2) := mul_nonneg pi_pos.le (by nlinarith)
  have hBm : MeasurableSet Bᶜ := Metric.isClosed_closedBall.measurableSet.compl
  refine eLpNorm_le_of_sq_le hg (F := Bᶜ.indicator fun _ => G ^ 2) (fun ζ => ?_) (by positivity) ?_
  · by_cases h : ζ ∈ B
    · rw [h0 ζ h, indicator_of_notMem (by simpa using h)]; simp
    · rw [indicator_of_mem (by simpa using h)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb ζ) 2
  · have e : (fun ζ => ENNReal.ofReal (Bᶜ.indicator (fun _ => G ^ 2) ζ)) =
        Bᶜ.indicator (fun _ => ENNReal.ofReal (G ^ 2)) := by
      ext ζ; by_cases h : ζ ∈ Bᶜ <;> simp [h]
    rw [e, lintegral_indicator_const hBm, Measure.restrict_apply hBm]
    have hsub : Bᶜ ∩ disc ρ = disc ρ \ B := by ext; simp [and_comm]
    rw [hsub]
    have hvol : volume (disc ρ \ B) ≤ ENNReal.ofReal (π * (ρ ^ 2 - r ^ 2)) := by
      rw [measure_sdiff_le_iff_le_add Metric.isClosed_closedBall.measurableSet.nullMeasurableSet
        (Metric.closedBall_subset_ball hrρ) (measure_closedBall_lt_top).ne,
        Complex.volume_ball, Complex.volume_closedBall, ← ENNReal.ofReal_pow hr.le,
        ← ENNReal.ofReal_pow (hr.trans hrρ).le, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) hpos]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [pi_pos])
    calc ENNReal.ofReal (G ^ 2) * volume (disc ρ \ B)
        ≤ ENNReal.ofReal (G ^ 2) * ENNReal.ofReal (π * (ρ ^ 2 - r ^ 2)) := by gcongr
      _ = ENNReal.ofReal ((G * √(π * (ρ ^ 2 - r ^ 2))) ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_pow,
          Real.sq_sqrt hpos]

/-- **Density of `C¹_c(D_ρ)` in `L²(D_ρ)`.** -/
theorem exists_isC1c_approx {ρ : ℝ} (hρ : 0 < ρ) (y : Lp ℂ 2 (μD ρ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℂ → ℂ, IsC1c ρ f ∧
      ∃ y' : Lp ℂ 2 (μD ρ), (y' : ℂ → ℂ) =ᵐ[μD ρ] f ∧ ‖y - y'‖ ≤ ε := by
  obtain ⟨g, hgc, hgd, hgy⟩ :=
    (Lp.memLp y).exist_eLpNorm_sub_le (p := 2) (by norm_num) one_le_two (half_pos hε)
  obtain ⟨G, hG⟩ := hgd.continuous.bounded_above_of_compact_support hgc
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0)
  have hlim : Tendsto (fun r : ℝ => G * √(π * (ρ ^ 2 - r ^ 2))) (𝓝[<] ρ) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => G * √(π * (ρ ^ 2 - r ^ 2))) := by fun_prop
    have h := hc.continuousAt (x := ρ) |>.tendsto
    simp only [sub_self, mul_zero, Real.sqrt_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨r, hr1, hr2⟩ :=
    ((hlim.eventually (gt_mem_nhds (half_pos hε))).and (Ioo_mem_nhdsLT hρ)).exists
  let χ : ContDiffBump (0 : ℂ) := ⟨r, (r + ρ) / 2, hr2.1, by linarith [hr2.2]⟩
  set f : ℂ → ℂ := fun z => ((χ z : ℝ) : ℂ) * g z with hf
  have hχc : ContDiff ℝ 1 (fun z => ((χ z : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hfc : ContDiff ℝ 1 f := hχc.mul (hgd.of_le (by norm_num))
  have hfs : tsupport f ⊆ disc ρ := by
    refine (tsupport_mul_subset_left).trans ((tsupport_comp_subset Complex.ofReal_zero _).trans ?_)
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball (show (r + ρ) / 2 < ρ by linarith [hr2.2])
  have hfC : IsC1c ρ f := ⟨hfc, hgc.mul_left, hfs⟩
  have hfm : MemLp f 2 (μD ρ) :=
    (hfc.continuous.memLp_of_hasCompactSupport hfC.hasCompactSupport).restrict _
  refine ⟨f, hfC, hfm.toLp f, hfm.coeFn_toLp, ?_⟩
  have hgm : AEStronglyMeasurable g (μD ρ) := hgd.continuous.aestronglyMeasurable
  have hgf : AEStronglyMeasurable (g - f) (μD ρ) := hgm.sub hfc.continuous.aestronglyMeasurable
  have h2 : eLpNorm (g - f) 2 (μD ρ) ≤ ENNReal.ofReal (ε / 2) := by
    refine (eLpNorm_annulus_le hr2.1 hr2.2 hgf hG0 (fun ζ => ?_) (fun ζ hζ => ?_)).trans
      (ENNReal.ofReal_le_ofReal hr1.le)
    · have h01 : ‖(1 : ℂ) - ((χ ζ : ℝ) : ℂ)‖ ≤ 1 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_le]
        constructor <;> linarith [χ.nonneg' ζ, χ.le_one (x := ζ)]
      calc ‖(g - f) ζ‖ = ‖(1 - ((χ ζ : ℝ) : ℂ)) * g ζ‖ := by
            simp only [Pi.sub_apply, hf]; ring_nf
        _ ≤ 1 * G := by rw [norm_mul]; exact mul_le_mul h01 (hG ζ) (norm_nonneg _) zero_le_one
        _ = G := one_mul G
    · simp only [Pi.sub_apply, hf, χ.one_of_mem_closedBall hζ, Complex.ofReal_one, one_mul,
        sub_self]
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal hε.le ?_
  have hae : ⇑(y - hfm.toLp f) =ᵐ[μD ρ] ⇑y - f := by
    filter_upwards [Lp.coeFn_sub y (hfm.toLp f), hfm.coeFn_toLp] with z h1 h2
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply]
  rw [eLpNorm_congr_ae hae]
  calc eLpNorm (⇑y - f) 2 (μD ρ) = eLpNorm ((⇑y - g) + (g - f)) 2 (μD ρ) := by
        congr 1; abel
    _ ≤ eLpNorm (⇑y - g) 2 (μD ρ) + eLpNorm (g - f) 2 (μD ρ) := eLpNorm_add_le one_le_two
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hgy h2
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

end Density

section Uniform

/-- The filter `|τ| → ∞` on pairs `(τ, z₀)`, **uniform in the centre `z₀ ∈ ℂ`**. Both signs of
`τ` are included. -/
def largeTau : Filter (ℝ × ℂ) := comap (fun p : ℝ × ℂ => |p.1|) atTop

theorem exists_of_eventually_largeTau {P : ℝ × ℂ → Prop} (h : ∀ᶠ p in largeTau, P p) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ τ : ℝ, T ≤ |τ| → ∀ z₀ : ℂ, P (τ, z₀) := by
  rw [largeTau, eventually_comap, eventually_atTop] at h
  obtain ⟨T, hT⟩ := h
  exact ⟨max T 1, le_max_right _ _, fun τ hτ z₀ => hT |τ| ((le_max_left _ _).trans hτ) _ rfl⟩

theorem norm_twistedDbarInv_le' {ρ : ℝ} (hρ : 0 ≤ ρ) (z₀ : ℂ) (τ : ℝ) :
    ‖twistedDbarInv ρ z₀ τ‖ ≤ 4 * ρ := by
  have := norm_twistedDbarInv_le ρ z₀ τ
  rwa [Real.coe_toNNReal _ (by positivity)] at this

theorem norm_dInv_le' {ρ : ℝ} (hρ : 0 ≤ ρ) : ‖dInv ρ‖ ≤ 4 * ρ := by
  have := norm_dInv_le ρ
  rwa [Real.coe_toNNReal _ (by positivity)] at this

/-- **Strong convergence `A_τ y → 0`, uniformly in the centre** and for both signs of `τ`:
`sup_{z₀ ∈ ℂ} ‖∂̄⁻¹(e^{-2iτψ_{z₀}} y)‖ → 0` as `|τ| → ∞`, for every `y ∈ L²(D_ρ)`. Density of
`C¹_c(D_ρ)` plus the rung-3a decay `K |τ|^{-6/11}` (uniform in `z₀`) and `‖A_τ‖ ≤ 4ρ`. -/
theorem tendsto_twistedDbarInv_largeTau {ρ : ℝ} (hρ : 0 < ρ) (y : Lp ℂ 2 (μD ρ)) :
    Tendsto (fun p : ℝ × ℂ => twistedDbarInv ρ p.2 p.1 y) largeTau (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set N : ℝ := 4 * ρ + 1
  have hN : 0 < N := by positivity
  obtain ⟨f, hf, y', hy', hyy'⟩ := exists_isC1c_approx hρ y (ε := ε / (2 * N)) (by positivity)
  obtain ⟨K, -, hK⟩ :=
    exists_norm_twistedDbarInv_le hρ hf.contDiff hf.hasCompactSupport hf.tsupport_subset
  have hev : ∀ᶠ t : ℝ in atTop, 1 ≤ t ∧ K * t ^ (-(6 / 11 : ℝ)) < ε / 2 := by
    refine (eventually_ge_atTop 1).and ?_
    have h : Tendsto (fun t : ℝ => K * t ^ (-(6 / 11 : ℝ))) atTop (𝓝 (K * 0)) :=
      (tendsto_rpow_neg_atTop (by norm_num)).const_mul K
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [tendsto_comap.eventually hev] with p hp
  rw [dist_zero_right]
  have h1 : ‖twistedDbarInv ρ p.2 p.1 (y - y')‖ ≤ 4 * ρ * ‖y - y'‖ :=
    ((twistedDbarInv ρ p.2 p.1).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_twistedDbarInv_le' hρ.le _ _) (norm_nonneg _))
  have h2 := hK p.1 hp.1 p.2 y' hy'
  have h3 : 4 * ρ * ‖y - y'‖ ≤ ε / 2 := by
    calc 4 * ρ * ‖y - y'‖ ≤ N * (ε / (2 * N)) :=
          mul_le_mul (by linarith) hyy' (norm_nonneg _) hN.le
      _ = ε / 2 := by field_simp
  calc ‖twistedDbarInv ρ p.2 p.1 y‖
      = ‖twistedDbarInv ρ p.2 p.1 (y - y') + twistedDbarInv ρ p.2 p.1 y'‖ := by
        rw [← map_add, sub_add_cancel]
    _ ≤ ‖twistedDbarInv ρ p.2 p.1 (y - y')‖ + ‖twistedDbarInv ρ p.2 p.1 y'‖ := norm_add_le _ _
    _ < ε := by linarith [hp.2]

/-- **Uniform norm smallness** `‖A_τ ∂⁻¹‖ → 0` as `|τ| → ∞`, uniformly in `z₀`. -/
theorem tendsto_opNorm_twistedDbarInv_comp_dInv {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun p : ℝ × ℂ => ‖(twistedDbarInv ρ p.2 p.1).comp (dInv ρ)‖) largeTau (𝓝 0) :=
  tendsto_opNorm_comp_compact (A := fun p : ℝ × ℂ => twistedDbarInv ρ p.2 p.1) (K := dInv ρ)
    (M := 4 * ρ) (by positivity) (fun p => norm_twistedDbarInv_le' hρ.le p.2 p.1)
    (fun y => tendsto_twistedDbarInv_largeTau hρ y) (isCompactOperator_dInv ρ)

end Uniform

section Remainder
variable {ρ : ℝ} {V : ℂ → ℂ} (hV : Measurable V) {M : ℝ≥0} (hVM : ∀ z, ‖V z‖ ≤ M)

/-- Bukhgeim's operator `S_τ = A_τ ∂⁻¹ B_τ`; the remainder equation is `r = S_τ (1 + r)`. -/
def cgoOp (ρ : ℝ) (z₀ : ℂ) (τ : ℝ) : Lp ℂ 2 (μD ρ) →L[ℂ] Lp ℂ 2 (μD ρ) :=
  ((twistedDbarInv ρ z₀ τ).comp (dInv ρ)).comp (potentialOp ρ z₀ hV hVM τ)

theorem cgoOp_apply (z₀ : ℂ) (τ : ℝ) (f : Lp ℂ 2 (μD ρ)) :
    cgoOp hV hVM ρ z₀ τ f = twistedDbarInv ρ z₀ τ (dInv ρ (potentialOp ρ z₀ hV hVM τ f)) := rfl

include hV hVM in
/-- `‖S_τ‖ ≤ 1/2` for all large `|τ|`, **uniformly in the centre `z₀`**, both signs of `τ`. -/
theorem exists_norm_cgoOp_le (hρ : 0 < ρ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ τ : ℝ, T ≤ |τ| → ∀ z₀ : ℂ, ‖cgoOp hV hVM ρ z₀ τ‖ ≤ 1 / 2 := by
  have hM1 : (0 : ℝ) < 2 * ((M : ℝ) + 1) := by positivity
  have hev := (tendsto_opNorm_twistedDbarInv_comp_dInv hρ).eventually
    (gt_mem_nhds (inv_pos.2 hM1))
  obtain ⟨T, hT1, hT⟩ := exists_of_eventually_largeTau hev
  refine ⟨T, hT1, fun τ hτ z₀ => ?_⟩
  have h := hT τ hτ z₀
  simp only at h
  calc ‖cgoOp hV hVM ρ z₀ τ‖
      ≤ ‖(twistedDbarInv ρ z₀ τ).comp (dInv ρ)‖ * ‖potentialOp ρ z₀ hV hVM τ‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (2 * ((M : ℝ) + 1))⁻¹ * M :=
        mul_le_mul h.le (norm_mulOp_le _ _) (norm_nonneg _) (by positivity)
    _ ≤ 1 / 2 := by
        rw [inv_mul_le_iff₀ hM1]; nlinarith [M.2]

/-- Fixed points of a contraction with `‖S‖ ≤ 1/2`: `‖r‖ ≤ 2 ‖S f‖`. -/
theorem norm_le_two_mul_of_eq_apply_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : E →L[ℂ] E} (hS : ‖S‖ ≤ 1 / 2) {f r : E} (hr : r = S (f + r)) : ‖r‖ ≤ 2 * ‖S f‖ := by
  have h1 : ‖r‖ ≤ ‖S f‖ + ‖S‖ * ‖r‖ := by
    calc ‖r‖ = ‖S f + S r‖ := by conv_lhs => rw [hr]
                                 rw [map_add]
      _ ≤ ‖S f‖ + ‖S r‖ := norm_add_le _ _
      _ ≤ ‖S f‖ + ‖S‖ * ‖r‖ := by gcongr; exact S.le_opNorm r
  have h2 : ‖S‖ * ‖r‖ ≤ 1 / 2 * ‖r‖ := mul_le_mul_of_nonneg_right hS (norm_nonneg _)
  linarith

theorem isC1c_smul {f : ℂ → ℂ} (hf : IsC1c ρ f) (c : ℂ) : IsC1c ρ (fun z => c * f z) :=
  ⟨contDiff_const.mul hf.contDiff, hf.hasCompactSupport.mul_left,
    (tsupport_mul_subset_right).trans hf.tsupport_subset⟩

theorem isC1c_conj {f : ℂ → ℂ} (hf : IsC1c ρ f) : IsC1c ρ (fun z => conj (f z)) := by
  have hs : tsupport (fun z => conj (f z)) ⊆ tsupport f := tsupport_comp_subset (map_zero _) f
  exact ⟨(Complex.conjCLE : ℂ ≃L[ℝ] ℂ).contDiff.comp hf.contDiff,
    hf.hasCompactSupport.mono' ((subset_tsupport _).trans hs), hs.trans hf.tsupport_subset⟩

include hV hVM in
/-- **First Bukhgeim step** `‖∂⁻¹ B_τ (f + r)‖ = O(|τ|^{-6/11})` for `V ∈ Lip_c(D_ρ)`,
`f =ᵐ 1`, uniformly in `z₀`: the `B_τ f` part by rung-3a decay, the `B_τ r` part by
`‖∂⁻¹‖ ≤ 4ρ`, `‖B_τ‖ ≤ M`. -/
theorem exists_norm_dInv_potentialOp_le (hρ : 0 < ρ) (hVc : IsLipc ρ V) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ : ℝ, 1 ≤ |τ| → ∀ z₀ : ℂ, ∀ f : Lp ℂ 2 (μD ρ),
      f =ᵐ[μD ρ] (fun _ => (1 : ℂ)) → ∀ r : Lp ℂ 2 (μD ρ),
      ‖dInv ρ (potentialOp ρ z₀ hV hVM τ (f + r))‖ ≤
        K * |τ| ^ (-(6 / 11 : ℝ)) + 4 * ρ * M * ‖r‖ := by
  have hW := isLipc_const_mul hVc (-(1 / 4 : ℂ))
  obtain ⟨K, hK0, hK⟩ := exists_norm_dInv_phase_le_of_isLipc hρ hW
  refine ⟨K, hK0, fun τ hτ z₀ f hf r => ?_⟩
  have hB1 : potentialOp ρ z₀ hV hVM τ f =ᵐ[μD ρ]
      fun ζ => bukhgeimPhase z₀ τ ζ * (-(1 / 4 : ℂ) * V ζ) := by
    filter_upwards [mulOp_ae_eq (measurable_potentialPhase hV z₀ τ)
      (norm_potentialPhase_le hVM z₀ τ) f, hf] with z h1 h2
    rw [potentialOp, h1, h2, potentialPhase]; ring
  have e1 := hK τ hτ z₀ _ hB1
  have e2 : ‖dInv ρ (potentialOp ρ z₀ hV hVM τ r)‖ ≤ 4 * ρ * M * ‖r‖ := by
    calc ‖dInv ρ (potentialOp ρ z₀ hV hVM τ r)‖
        ≤ 4 * ρ * ‖potentialOp ρ z₀ hV hVM τ r‖ :=
          ((dInv ρ).le_opNorm _).trans (mul_le_mul_of_nonneg_right (norm_dInv_le' hρ.le)
            (norm_nonneg _))
      _ ≤ 4 * ρ * (M * ‖r‖) := by
          gcongr
          exact ((potentialOp ρ z₀ hV hVM τ).le_opNorm r).trans
            (mul_le_mul_of_nonneg_right (norm_mulOp_le _ _) (norm_nonneg _))
      _ = 4 * ρ * M * ‖r‖ := by ring
  rw [map_add, map_add]
  exact (norm_add_le _ _).trans (add_le_add e1 e2)

include hV hVM in
/-- **Remainder decay (rung 3b).** For `V ∈ Lip_c(D_ρ)` there are `C, T` such that for every
centre `z₀` and every `|τ| ≥ T` (either sign): `‖S_τ‖ ≤ 1/2`, the remainder equation
`r = S_τ(1 + r)` has a solution, and every solution satisfies `‖r‖ ≤ C |τ|^{-6/11}` and
`‖∂⁻¹ B_τ (1 + r)‖ ≤ C |τ|^{-6/11}`. -/
theorem exists_remainder_decay (hρ : 0 < ρ) (hVc : IsLipc ρ V) :
    ∃ C T : ℝ, 0 ≤ C ∧ 1 ≤ T ∧ ∀ τ : ℝ, T ≤ |τ| → ∀ z₀ : ℂ,
      ‖cgoOp hV hVM ρ z₀ τ‖ ≤ 1 / 2 ∧
      (∃ r : Lp ℂ 2 (μD ρ), r = cgoOp hV hVM ρ z₀ τ (oneLp ρ + r)) ∧
      ∀ r : Lp ℂ 2 (μD ρ), r = cgoOp hV hVM ρ z₀ τ (oneLp ρ + r) →
        ‖r‖ ≤ C * |τ| ^ (-(6 / 11 : ℝ)) ∧
        ‖dInv ρ (potentialOp ρ z₀ hV hVM τ (oneLp ρ + r))‖ ≤ C * |τ| ^ (-(6 / 11 : ℝ)) := by
  obtain ⟨T, hT1, hT⟩ := exists_norm_cgoOp_le hV hVM hρ
  obtain ⟨K, hK0, hK⟩ := exists_norm_dInv_potentialOp_le hV hVM hρ hVc
  refine ⟨8 * ρ * K + K + 4 * ρ * M * (8 * ρ * K), T, by positivity, hT1,
    fun τ hτ z₀ => ⟨hT τ hτ z₀, ?_, fun r hr => ?_⟩⟩
  · obtain ⟨r, hr, -⟩ := existsUnique_eq_apply_add
      ((hT τ hτ z₀).trans_lt (by norm_num)) (oneLp ρ)
    exact ⟨r, hr⟩
  have hτ1 : 1 ≤ |τ| := hT1.trans hτ
  have ht : 0 ≤ |τ| ^ (-(6 / 11 : ℝ)) := by positivity
  have h1 := hK τ hτ1 z₀ (oneLp ρ) (oneLp_ae_eq ρ) 0
  rw [add_zero, norm_zero, mul_zero, add_zero] at h1
  have hS1 : ‖cgoOp hV hVM ρ z₀ τ (oneLp ρ)‖ ≤ 4 * ρ * (K * |τ| ^ (-(6 / 11 : ℝ))) := by
    rw [cgoOp_apply]
    exact ((twistedDbarInv ρ z₀ τ).le_opNorm _).trans
      (mul_le_mul (norm_twistedDbarInv_le' hρ.le _ _) h1 (norm_nonneg _) (by positivity))
  have hr' : ‖r‖ ≤ 8 * ρ * K * |τ| ^ (-(6 / 11 : ℝ)) := by
    have := norm_le_two_mul_of_eq_apply_add (hT τ hτ z₀) hr
    nlinarith
  have hg := hK τ hτ1 z₀ (oneLp ρ) (oneLp_ae_eq ρ) r
  have hρM : 0 ≤ 4 * ρ * (M : ℝ) := by positivity
  have haux : 0 ≤ 4 * ρ * M * (8 * ρ * K) := by positivity
  constructor
  · refine hr'.trans (mul_le_mul_of_nonneg_right ?_ ht)
    linarith
  · refine hg.trans ?_
    have := mul_le_mul_of_nonneg_left hr' hρM
    calc K * |τ| ^ (-(6 / 11 : ℝ)) + 4 * ρ * M * ‖r‖
        ≤ K * |τ| ^ (-(6 / 11 : ℝ)) + 4 * ρ * M * (8 * ρ * K * |τ| ^ (-(6 / 11 : ℝ))) := by
          linarith
      _ = (K + 4 * ρ * M * (8 * ρ * K)) * |τ| ^ (-(6 / 11 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (by linarith [mul_nonneg (by positivity : (0:ℝ) ≤ 8 * ρ) hK0]) ht

end Remainder

section Pairing
variable {ρ : ℝ}

theorem rpow_two_half {X : ℝ≥0∞} : (X ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = X := by
  rw [← ENNReal.rpow_mul]; norm_num

/-- Cauchy–Schwarz on `L²(D_ρ)`. -/
theorem norm_integral_mul_le {a b : ℂ → ℂ} (ha : MemLp a 2 (μD ρ)) (hb : MemLp b 2 (μD ρ)) :
    ‖∫ z, a z * b z ∂μD ρ‖ ≤ (eLpNorm a 2 (μD ρ)).toReal * (eLpNorm b 2 (μD ρ)).toReal := by
  have h1 : ‖∫ z, a z * b z ∂μD ρ‖ₑ ≤ eLpNorm a 2 (μD ρ) * eLpNorm b 2 (μD ρ) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    simp_rw [eNorm_mul]
    refine (lintegral_eNorm_mul_le_sqrt a b ha.aestronglyMeasurable
      hb.aestronglyMeasurable).trans (le_of_eq ?_)
    rw [← eLpNorm_two_rpow_eq ha.aestronglyMeasurable, ← eLpNorm_two_rpow_eq
      hb.aestronglyMeasurable, rpow_two_half, rpow_two_half]
  rw [← ENNReal.toReal_mul]
  have hne : eLpNorm a 2 (μD ρ) * eLpNorm b 2 (μD ρ) ≠ ⊤ :=
    ENNReal.mul_ne_top ha.eLpNorm_ne_top hb.eLpNorm_ne_top
  rw [← ofReal_norm] at h1
  exact (ENNReal.ofReal_le_iff_le_toReal hne).1 h1

/-- **Duality for the linear remainder term.** For `p ∈ Lip_c(D_ρ)` there is `K` with
`|∫ p e^{2iσψ} A_σ g| ≤ K |σ|^{-6/11} ‖g‖` for all `|σ| ≥ 1`, all centres and all `g ∈ L²(D_ρ)`:
`∫ p e^{2iσψ} ∂̄⁻¹(e^{-2iσψ} g) = -∫ g e^{-2iσψ} ∂̄⁻¹(e^{2iσψ} p)` (Fubini and
`cauchyKernel_swap`), then Cauchy–Schwarz and the rung-3a decay of `∂̄⁻¹(e^{2iσψ} p)`. -/
theorem exists_norm_integral_phase_mul_twistedDbarInv_le (hρ : 0 < ρ) {p : ℂ → ℂ}
    (hp : IsLipc ρ p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ σ : ℝ, 1 ≤ |σ| → ∀ z₀ : ℂ, ∀ g : Lp ℂ 2 (μD ρ),
      ‖∫ z, p z * bukhgeimPhase z₀ σ z * twistedDbarInv ρ z₀ σ g z ∂μD ρ‖ ≤
        K * |σ| ^ (-(6 / 11 : ℝ)) * ‖g‖ := by
  obtain ⟨K, hK0, hK⟩ :=
    exists_eLpNorm_cauchyT_phase_le_of_isLipc hρ hp
  obtain ⟨P, hP⟩ := hp.continuous.bounded_above_of_compact_support hp.hasCompactSupport
  refine ⟨K, hK0, fun σ hσ z₀ g => ?_⟩
  set w : ℂ → ℂ := fun z => bukhgeimPhase z₀ σ z * p z with hw
  have hwm : Measurable w :=
    (measurable_bukhgeimPhase z₀ σ).mul hp.continuous.measurable
  have hwb : ∀ z, ‖w z‖ ≤ P := fun z => by
    rw [hw, norm_mul, norm_bukhgeimPhase, one_mul]; exact hP z
  have hk := isCauchyType_twistedKernel z₀ σ
  have hF := integral_schurOp_mul hk ρ g hwm hwb
  have e1 : ∫ z, p z * bukhgeimPhase z₀ σ z * twistedDbarInv ρ z₀ σ g z ∂μD ρ =
      ∫ z, schurOp (hk.isSchurKernel ρ) g z * w z ∂μD ρ := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hw, twistedDbarInv]; ring
  have e2 : ∀ ζ, ∫ z, twistedKernel z₀ σ (z, ζ) * w z ∂μD ρ =
      -(bukhgeimPhase z₀ (-σ) ζ * cauchyT ρ w ζ) := by
    intro ζ
    simp only [twistedKernel, cauchyT, kernelApply]
    rw [← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [cauchyKernel_swap]; ring
  rw [e1, hF]
  simp_rw [e2]
  have hwL : MemLp w 2 (μD ρ) :=
    MemLp.of_bound hwm.aestronglyMeasurable P (Eventually.of_forall hwb)
  have hT := aestronglyMeasurable_cauchyT hwL
  have hTL : MemLp (cauchyT ρ w) 2 (μD ρ) :=
    (eLpNorm_cauchyT_le hwL).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hwL.eLpNorm_lt_top)
  set b : ℂ → ℂ := fun ζ => -(bukhgeimPhase z₀ (-σ) ζ * cauchyT ρ w ζ) with hb
  have hbm : AEStronglyMeasurable b (μD ρ) :=
    ((measurable_bukhgeimPhase z₀ (-σ)).aestronglyMeasurable.mul hT).neg
  have hbn : ∀ ζ, ‖b ζ‖ = ‖cauchyT ρ w ζ‖ := fun ζ => by
    rw [hb, norm_neg, norm_mul, norm_bukhgeimPhase, one_mul]
  have hbL : MemLp b 2 (μD ρ) :=
    hTL.of_le hbm (Eventually.of_forall fun ζ => (hbn ζ).le)
  have hbe : eLpNorm b 2 (μD ρ) = eLpNorm (cauchyT ρ w) 2 (μD ρ) :=
    eLpNorm_congr_norm_ae hbm hT (Eventually.of_forall hbn)
  have hCS := norm_integral_mul_le (Lp.memLp g) hbL
  rw [hbe] at hCS
  have hT' : (eLpNorm (cauchyT ρ w) 2 (μD ρ)).toReal ≤ K * |σ| ^ (-(6 / 11 : ℝ)) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hK σ hσ z₀)
  refine hCS.trans ?_
  rw [← Lp.norm_def, mul_comm (K * _)]
  exact mul_le_mul_of_nonneg_left hT' (norm_nonneg _)

end Pairing

section Moment
variable {ρ : ℝ} {V₁ V₂ : ℂ → ℂ}

theorem isC1c_sub (h₁ : IsC1c ρ V₁) (h₂ : IsC1c ρ V₂) : IsC1c ρ (fun z => V₁ z - V₂ z) := by
  have hs : tsupport (fun z => V₁ z - V₂ z) ⊆ tsupport V₁ ∪ tsupport V₂ := by
    refine closure_minimal (fun z hz => ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))
    by_contra h
    simp only [mem_union, not_or] at h
    exact hz (by simp [image_eq_zero_of_notMem_tsupport h.1,
      image_eq_zero_of_notMem_tsupport h.2])
  exact ⟨h₁.contDiff.sub h₂.contDiff,
    IsCompact.of_isClosed_subset (h₁.hasCompactSupport.union h₂.hasCompactSupport)
      (isClosed_tsupport _) hs,
    hs.trans (union_subset h₁.tsupport_subset h₂.tsupport_subset)⟩

theorem memLp_conj_lp (r : Lp ℂ 2 (μD ρ)) : MemLp (fun z => conj (r z)) 2 (μD ρ) :=
  (Lp.memLp r).of_le (Complex.continuous_conj.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable r)) (Eventually.of_forall fun z => by simp)

theorem eLpNorm_conj_lp (r : Lp ℂ 2 (μD ρ)) :
    eLpNorm (fun z => conj (r z)) 2 (μD ρ) = eLpNorm r 2 (μD ρ) :=
  eLpNorm_congr_norm_ae (memLp_conj_lp r).aestronglyMeasurable (Lp.aestronglyMeasurable r)
    (Eventually.of_forall fun z => by simp)

/-- **The `o(1/τ)` remainder pairing (rung 3b).** Let `V₁, V₂ ∈ Lip_c(D_ρ)`, `q = V₁ - V₂`. Let
`r₁` solve Bukhgeim's remainder equation for `V₁` at `(z₀, τ)` and `r₂` the one for `V̄₂` at
`(z₀, -τ)`, so that `u₁ = e^{τ(z-z₀)²}(1 + r₁)` and `u₂ = conj(e^{-τ(z-z₀)²}(1 + r₂))` solve
`(Δ + V_j) u_j = 0` and `u₁ u₂ = e^{2iτψ}(1 + r₁)(1 + r̄₂)`. Then the pairing differs from the
Bukhgeim moment `∫ q e^{2iτψ}` by at most `D |τ|^{-12/11}`, uniformly in `z₀`: the linear terms by
duality (`exists_norm_integral_phase_mul_twistedDbarInv_le`) against
`‖∂⁻¹ B (1 + r)‖ = O(|τ|^{-6/11})`, the quadratic one by `‖q‖_∞ ‖r₁‖ ‖r₂‖`. -/
theorem exists_pairing_sub_moment_le (hρ : 0 < ρ) (h₁ : IsLipc ρ V₁) (h₂ : IsLipc ρ V₂)
    (hV₁ : Measurable V₁) {M₁ : ℝ≥0} (hM₁ : ∀ z, ‖V₁ z‖ ≤ M₁)
    (hW : Measurable (fun z => conj (V₂ z))) {M₂ : ℝ≥0} (hM₂ : ∀ z, ‖conj (V₂ z)‖ ≤ M₂) :
    ∃ D T : ℝ, 0 ≤ D ∧ 1 ≤ T ∧ ∀ τ : ℝ, T ≤ |τ| → ∀ z₀ : ℂ, ∀ r₁ r₂ : Lp ℂ 2 (μD ρ),
      r₁ = cgoOp hV₁ hM₁ ρ z₀ τ (oneLp ρ + r₁) → r₂ = cgoOp hW hM₂ ρ z₀ (-τ) (oneLp ρ + r₂) →
      ‖∫ z, (V₁ z - V₂ z) * bukhgeimPhase z₀ τ z * ((1 + r₁ z) * (1 + conj (r₂ z))) ∂μD ρ -
        ∫ z, (V₁ z - V₂ z) * bukhgeimPhase z₀ τ z ∂μD ρ‖ ≤ D * |τ| ^ (-(12 / 11 : ℝ)) := by
  set q : ℂ → ℂ := fun z => V₁ z - V₂ z with hq
  have hqc : IsLipc ρ q := isLipc_sub h₁ h₂
  obtain ⟨C₁, T₁, hC₁, hT₁, hR₁⟩ := exists_remainder_decay hV₁ hM₁ hρ h₁
  obtain ⟨C₂, T₂, hC₂, hT₂, hR₂⟩ := exists_remainder_decay hW hM₂ hρ (isLipc_conj h₂)
  obtain ⟨Ka, hKa0, hKa⟩ := exists_norm_integral_phase_mul_twistedDbarInv_le hρ hqc
  obtain ⟨Kb, hKb0, hKb⟩ := exists_norm_integral_phase_mul_twistedDbarInv_le hρ (isLipc_conj hqc)
  obtain ⟨Q, hQ⟩ := hqc.continuous.bounded_above_of_compact_support hqc.hasCompactSupport
  have hQ0 : 0 ≤ Q := (norm_nonneg _).trans (hQ 0)
  refine ⟨Ka * C₁ + Kb * C₂ + Q * C₁ * C₂, max T₁ T₂, by positivity,
    hT₁.trans (le_max_left _ _), fun τ hτ z₀ r₁ r₂ hr₁ hr₂ => ?_⟩
  have hτ₁ : T₁ ≤ |τ| := (le_max_left _ _).trans hτ
  have hτ₂ : T₂ ≤ |-τ| := by rw [abs_neg]; exact (le_max_right _ _).trans hτ
  have hτ1 : 1 ≤ |τ| := hT₁.trans hτ₁
  obtain ⟨hr₁n, hg₁n⟩ := (hR₁ τ hτ₁ z₀).2.2 r₁ hr₁
  obtain ⟨hr₂n, hg₂n⟩ := (hR₂ (-τ) hτ₂ z₀).2.2 r₂ hr₂
  rw [abs_neg] at hr₂n hg₂n
  set t : ℝ := |τ| ^ (-(6 / 11 : ℝ)) with ht
  have ht0 : 0 ≤ t := by positivity
  have htt : t * t = |τ| ^ (-(12 / 11 : ℝ)) := by
    rw [ht, ← Real.rpow_add (by positivity)]; norm_num
  set Φ : ℂ → ℂ := bukhgeimPhase z₀ τ with hΦ
  set g₁ := dInv ρ (potentialOp ρ z₀ hV₁ hM₁ τ (oneLp ρ + r₁)) with hg₁
  set g₂ := dInv ρ (potentialOp ρ z₀ hW hM₂ (-τ) (oneLp ρ + r₂)) with hg₂
  have e₁ : (r₁ : ℂ → ℂ) = twistedDbarInv ρ z₀ τ g₁ := by
    have h := congrArg (fun x : Lp ℂ 2 (μD ρ) => (x : ℂ → ℂ)) hr₁
    exact h
  have e₂ : (r₂ : ℂ → ℂ) = twistedDbarInv ρ z₀ (-τ) g₂ := by
    have h := congrArg (fun x : Lp ℂ 2 (μD ρ) => (x : ℂ → ℂ)) hr₂
    exact h
  -- the bounded weight `q Φ`
  set w : ℂ → ℂ := fun z => q z * Φ z with hw
  have hwm : Measurable w := hqc.continuous.measurable.mul (measurable_bukhgeimPhase _ _)
  have hwb : ∀ z, ‖w z‖ ≤ Q := fun z => by
    rw [hw, norm_mul, hΦ, norm_bukhgeimPhase, mul_one]; exact hQ z
  have hwbN : ∀ z, ‖w z‖ ≤ Q.toNNReal := fun z => (hwb z).trans (Real.le_coe_toNNReal Q)
  have I0 : Integrable w (μD ρ) := Integrable.of_bound hwm.aestronglyMeasurable Q
    (Eventually.of_forall hwb)
  have I1 : Integrable (fun z => w z * r₁ z) (μD ρ) :=
    (integrable_lp_mul r₁ hwm.aestronglyMeasurable hwb).congr
      (Eventually.of_forall fun z => by simp only; ring)
  have hc₂ := memLp_conj_lp r₂
  have I2 : Integrable (fun z => w z * conj (r₂ z)) (μD ρ) :=
    (integrable_lp_mul r₂ hwm.aestronglyMeasurable hwb).mono
      (hwm.aestronglyMeasurable.mul hc₂.aestronglyMeasurable)
      (Eventually.of_forall fun z => by simp [mul_comm])
  have hp12 : Integrable (fun z => r₁ z * conj (r₂ z)) (μD ρ) :=
    (Lp.memLp r₁).integrable_mul hc₂
  have I3 : Integrable (fun z => w z * (r₁ z * conj (r₂ z))) (μD ρ) :=
    (hp12.norm.const_mul Q).mono' (hwm.aestronglyMeasurable.mul hp12.aestronglyMeasurable)
      (Eventually.of_forall fun z => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hwb z) (norm_nonneg _))
  have hsplit : ∫ z, q z * Φ z * ((1 + r₁ z) * (1 + conj (r₂ z))) ∂μD ρ -
      ∫ z, q z * Φ z ∂μD ρ = (∫ z, w z * r₁ z ∂μD ρ) + (∫ z, w z * conj (r₂ z) ∂μD ρ) +
        ∫ z, w z * (r₁ z * conj (r₂ z)) ∂μD ρ := by
    have hpt : (fun z => q z * Φ z * ((1 + r₁ z) * (1 + conj (r₂ z)))) =
        fun z => w z + w z * r₁ z + w z * conj (r₂ z) + w z * (r₁ z * conj (r₂ z)) := by
      ext z; simp only [hw]; ring
    rw [hpt, integral_add (f := fun z => w z + w z * r₁ z + w z * conj (r₂ z))
      ((I0.add I1).add I2) I3, integral_add (f := fun z => w z + w z * r₁ z)
      (I0.add I1) I2, integral_add I0 I1]
    ring
  -- linear term 1
  have L1 : ‖∫ z, w z * r₁ z ∂μD ρ‖ ≤ Ka * C₁ * (t * t) := by
    have h := hKa τ hτ1 z₀ g₁
    rw [← e₁] at h
    refine h.trans ?_
    calc Ka * t * ‖g₁‖ ≤ Ka * t * (C₁ * t) := by gcongr
      _ = Ka * C₁ * (t * t) := by ring
  -- linear term 2
  have L2 : ‖∫ z, w z * conj (r₂ z) ∂μD ρ‖ ≤ Kb * C₂ * (t * t) := by
    have h := hKb (-τ) (by rwa [abs_neg]) z₀ g₂
    rw [← e₂, abs_neg] at h
    have he : ∫ z, w z * conj (r₂ z) ∂μD ρ =
        conj (∫ z, conj (q z) * bukhgeimPhase z₀ (-τ) z * r₂ z ∂μD ρ) := by
      rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [hw, hΦ, map_mul, conj_conj, bukhgeimPhase_neg]
    rw [he, Complex.norm_conj]
    refine h.trans ?_
    calc Kb * t * ‖g₂‖ ≤ Kb * t * (C₂ * t) := by gcongr
      _ = Kb * C₂ * (t * t) := by ring
  -- quadratic term
  have L3 : ‖∫ z, w z * (r₁ z * conj (r₂ z)) ∂μD ρ‖ ≤ Q * C₁ * C₂ * (t * t) := by
    have hwr : eLpNorm (w * ⇑r₁) 2 (μD ρ) ≤ Q.toNNReal * eLpNorm r₁ 2 (μD ρ) :=
      eLpNorm_mul_le hwm hwbN _ (Lp.aestronglyMeasurable r₁)
    have hwrL : MemLp (w * ⇑r₁) 2 (μD ρ) :=
      hwr.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (Lp.eLpNorm_lt_top r₁))
    have h := norm_integral_mul_le hwrL hc₂
    have e : ∫ z, (w * ⇑r₁) z * conj (r₂ z) ∂μD ρ =
        ∫ z, w z * (r₁ z * conj (r₂ z)) ∂μD ρ :=
      integral_congr_ae (Eventually.of_forall fun z => by simp only [Pi.mul_apply]; ring)
    rw [e, eLpNorm_conj_lp, ← Lp.norm_def] at h
    have h1 : (eLpNorm (w * ⇑r₁) 2 (μD ρ)).toReal ≤ Q * ‖r₁‖ := by
      refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
        (Lp.eLpNorm_ne_top r₁)) hwr).trans (le_of_eq ?_)
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal _ hQ0, ← Lp.norm_def]
    refine h.trans ?_
    calc (eLpNorm (w * ⇑r₁) 2 (μD ρ)).toReal * ‖r₂‖ ≤ (Q * ‖r₁‖) * ‖r₂‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ (Q * (C₁ * t)) * (C₂ * t) := by gcongr
      _ = Q * C₁ * C₂ * (t * t) := by ring
  rw [hsplit, ← htt]
  calc ‖(∫ z, w z * r₁ z ∂μD ρ) + (∫ z, w z * conj (r₂ z) ∂μD ρ) +
        ∫ z, w z * (r₁ z * conj (r₂ z)) ∂μD ρ‖
      ≤ ‖∫ z, w z * r₁ z ∂μD ρ‖ + ‖∫ z, w z * conj (r₂ z) ∂μD ρ‖ +
        ‖∫ z, w z * (r₁ z * conj (r₂ z)) ∂μD ρ‖ := norm_add₃_le
    _ ≤ Ka * C₁ * (t * t) + Kb * C₂ * (t * t) + Q * C₁ * C₂ * (t * t) := by
        linarith [L1, L2, L3]
    _ = (Ka * C₁ + Kb * C₂ + Q * C₁ * C₂) * (t * t) := by ring

end Moment

section Interface
variable {ρ : ℝ}

/-- The Bukhgeim moment of `q` on `ℝ²` (rung 1's `bukhgeimMoment`, chirp `a`) is the pairing
of `q` on `ℂ` with `e^{2iτψ}`, `τ = π a / 2`. -/
theorem bukhgeimMoment_eq_integral (q : ℂ → ℂ) (a : ℝ) (z₀ : ℝ × ℝ) :
    bukhgeimMoment (fun p => q (Complex.measurableEquivRealProd.symm p)) a z₀ =
      ∫ ζ, q ζ * bukhgeimPhase (Complex.measurableEquivRealProd.symm z₀) (π * a / 2) ζ := by
  have hmp := (Complex.volume_preserving_equiv_real_prod).symm
  rw [bukhgeimMoment, ← hmp.integral_comp' (fun ζ => q ζ *
    bukhgeimPhase (Complex.measurableEquivRealProd.symm z₀) (π * a / 2) ζ)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [bukhgeimPhase_eq_chirp, Complex.measurableEquivRealProd_symm_apply]
  congr 2
  field_simp

/-- **From an `O(τ^{-12/11})` moment bound to `q = 0`.** If `q ∈ Lip_c(D_ρ)` and
`|∫_{D_ρ} q e^{2iτψ_{z₀}}| ≤ D τ^{-12/11}` for all `τ ≥ T` and all centres, then `q = 0`: the
moments are `o(1/a)` and rung 1's `ae_eq_zero_of_bukhgeimMoment_isLittleO` applies. -/
theorem eq_zero_of_moment_le {q : ℂ → ℂ} (hq : IsLipc ρ q) {D T : ℝ}
    (h : ∀ τ : ℝ, T ≤ τ → ∀ z₀ : ℂ,
      ‖∫ z, q z * bukhgeimPhase z₀ τ z ∂μD ρ‖ ≤ D * τ ^ (-(12 / 11 : ℝ))) : q = 0 := by
  have hmp := (Complex.volume_preserving_equiv_real_prod).symm
  set q' : ℝ × ℝ → ℂ := fun p => q (Complex.measurableEquivRealProd.symm p) with hq'
  have hqi : Integrable q := hq.continuous.integrable_of_hasCompactSupport
    hq.hasCompactSupport
  have hq'i : Integrable q' :=
    (hmp.integrable_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding).2 hqi
  have hcs : Continuous fun p : ℝ × ℝ => Complex.measurableEquivRealProd.symm p :=
    ((Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul
        (continuous_const : Continuous fun _ : ℝ × ℝ => Complex.I))).congr fun p => by
      apply Complex.ext <;> simp
  have hq'c : Continuous q' := hq.continuous.comp hcs
  have hzero : ∀ z ∉ disc ρ, q z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (hq.tsupport_subset h)
  have hpi : 0 < π / 2 := by positivity
  set ε : ℝ → ℝ := fun a => D * (π * a / 2) ^ (-(12 / 11 : ℝ)) with hε
  have hlim : Tendsto (fun a => a * ε a) atTop (𝓝 0) := by
    have h0 : Tendsto (fun a : ℝ => D * (π / 2) ^ (-(12 / 11 : ℝ)) * a ^ (-(1 / 11 : ℝ))) atTop
        (𝓝 (D * (π / 2) ^ (-(12 / 11 : ℝ)) * 0)) :=
      (tendsto_rpow_neg_atTop (by norm_num)).const_mul _
    rw [mul_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with a ha
    simp only [hε]
    rw [show π * a / 2 = π / 2 * a by ring, Real.mul_rpow hpi.le ha.le,
      show (-(1 / 11 : ℝ)) = 1 + (-(12 / 11 : ℝ)) by norm_num, Real.rpow_add ha, Real.rpow_one]
    ring
  have hae := ae_eq_zero_of_bukhgeimMoment_isLittleO hq'i fun R => ⟨ε, hlim, by
    filter_upwards [eventually_ge_atTop (2 * T / π)] with a ha z₀ _
    have hτ : T ≤ π * a / 2 := by
      rw [div_le_iff₀ pi_pos] at ha; linarith
    rw [hq', bukhgeimMoment_eq_integral, ← integral_disc_eq_integral fun z hz => by
      rw [hzero z hz, zero_mul]]
    exact h _ hτ _⟩
  have h0 : q' = 0 := (hq'c.ae_eq_iff_eq volume continuous_const).1 hae
  funext z
  have := congrFun h0 (z.re, z.im)
  simpa [hq', Complex.measurableEquivRealProd_symm_apply] using this

end Interface

section WeakSolutions
variable {ρ : ℝ}

/-- `u ∈ L²(D_ρ)` is a **distributional solution of `(Δ + V) u = 0` in `D_ρ`**:
`∫_{D_ρ} u (Δφ + V φ) = 0` for every `C²` test function `φ` with compact support in `D_ρ`. -/
def IsWeakSol (ρ : ℝ) (V u : ℂ → ℂ) : Prop :=
  MemLp u 2 (μD ρ) ∧ ∀ φ : ℂ → ℂ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ disc ρ →
    ∫ z, u z * (Δ φ z + V z * φ z) ∂μD ρ = 0

/-- Bukhgeim's CGO `e^{τ(z - z₀)²}(1 + r)`, `r` a solution of the remainder equation, is a weak
solution (rung 2b's `cgo_weak_pde`). -/
theorem isWeakSol_cgoExp {V : ℂ → ℂ} (hV : Measurable V) {M : ℝ≥0} (hVM : ∀ z, ‖V z‖ ≤ M)
    (z₀ : ℂ) (τ : ℝ) {r : Lp ℂ 2 (μD ρ)} (hr : r = cgoOp hV hVM ρ z₀ τ (oneLp ρ + r)) :
    IsWeakSol ρ V (fun z => cgoExp z₀ τ z * (1 + r z)) := by
  refine ⟨?_, fun φ hφ hc hs => cgo_weak_pde z₀ hV hVM τ (oneLp_ae_eq ρ) hr hφ hc hs⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn
    (contDiff_cgoExp z₀ τ).continuous.continuousOn
  have hg : MemLp (fun z => (C : ℂ) * (1 + r z)) 2 (μD ρ) :=
    ((memLp_const (1 : ℂ)).add (Lp.memLp r)).const_mul (C : ℂ)
  refine hg.of_le ((contDiff_cgoExp z₀ τ).continuous.aestronglyMeasurable.mul
    (aestronglyMeasurable_const.add (Lp.aestronglyMeasurable r))) ?_
  filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet : MeasurableSet (disc ρ))]
    with z hz
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hC z (Metric.ball_subset_closedBall hz)).trans
    (le_abs_self C)) (norm_nonneg _)

/-- Conjugation: if `w` solves `(Δ + V̄) w = 0` weakly then `w̄` solves `(Δ + V) w̄ = 0`. -/
theorem isWeakSol_conj {V w : ℂ → ℂ} (hw : IsWeakSol ρ (fun z => conj (V z)) w) :
    IsWeakSol ρ V (fun z => conj (w z)) := by
  refine ⟨hw.1.of_le (Complex.continuous_conj.comp_aestronglyMeasurable
    hw.1.aestronglyMeasurable) (Eventually.of_forall fun z => by simp), fun φ hφ hc hs => ?_⟩
  set ψ : ℂ → ℂ := fun z => conj (φ z) with hψ
  have hψe : ψ = (Complex.conjCLE : ℂ ≃L[ℝ] ℂ) ∘ φ := by ext; simp [hψ]
  have hψd : ContDiff ℝ 2 ψ := hψe ▸ (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).contDiff.comp hφ
  have hψs : tsupport ψ ⊆ tsupport φ := tsupport_comp_subset (map_zero _) φ
  have hψc : HasCompactSupport ψ := hc.mono' ((subset_tsupport _).trans hψs)
  have hΔ : ∀ z, Δ ψ z = conj (Δ φ z) := fun z => by
    rw [hψe, InnerProductSpace.laplacian_CLE_comp_left]; simp
  have h0 := hw.2 ψ hψd hψc (hψs.trans hs)
  have e : ∫ z, conj (w z) * (Δ φ z + V z * φ z) ∂μD ρ =
      conj (∫ z, w z * (Δ ψ z + conj (V z) * ψ z) ∂μD ρ) := by
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hΔ]
    simp only [hψ, map_mul, map_add, conj_conj]
  rw [e, h0, map_zero]

/-- The CGO product:
`e^{τ(z-z₀)²}(1 + a) · conj(e^{-τ(z-z₀)²}(1 + b)) = e^{2iτψ}(1 + a)(1 + b̄)`. -/
theorem cgoExp_mul_conj_cgoExp (z₀ : ℂ) (τ : ℝ) (z a b : ℂ) :
    cgoExp z₀ τ z * (1 + a) * conj (cgoExp z₀ (-τ) z * (1 + b)) =
      bukhgeimPhase z₀ τ z * ((1 + a) * (1 + conj b)) := by
  have h : cgoExp z₀ (-τ) z = Complex.exp (-(τ * (z - z₀) ^ 2)) := by
    unfold cgoExp; push_cast; ring_nf
  rw [bukhgeimPhase_eq_mul, map_mul, map_add, map_one, h]
  unfold cgoExp
  ring

end WeakSolutions

section Headline
variable {ρ : ℝ} {V₁ V₂ : ℂ → ℂ}

theorem exists_nnreal_bound_of_isLipc {V : ℂ → ℂ} (h : IsLipc ρ V) :
    ∃ M : ℝ≥0, ∀ z, ‖V z‖ ≤ M := by
  obtain ⟨C, hC⟩ := h.continuous.bounded_above_of_compact_support h.hasCompactSupport
  exact ⟨C.toNNReal, fun z => (hC z).trans (Real.le_coe_toNNReal C)⟩

/-- **Bukhgeim's uniqueness theorem, CGO form, Lipschitz potentials** (rung L1). For `V₁, V₂`
Lipschitz with compact support in `D_ρ`: if
`∫_{D_ρ} (V₁ - V₂) u₁ u₂ = 0` for every pair of Bukhgeim CGO solutions
`u₁ = e^{τ(z-z₀)²}(1 + r₁)` of `(Δ + V₁)u = 0` and `u₂ = conj(e^{-τ(z-z₀)²}(1 + r₂))` of
`(Δ + V₂)u = 0` (`r₁`, `r₂` solutions of the remainder equations), for all centres `z₀` and all
large `τ > 0`, then `V₁ = V₂`. -/
theorem eq_of_cgo_orthogonal_of_isLipc (hρ : 0 < ρ) (h₁ : IsLipc ρ V₁) (h₂ : IsLipc ρ V₂)
    (hV₁ : Measurable V₁) {M₁ : ℝ≥0} (hM₁ : ∀ z, ‖V₁ z‖ ≤ M₁)
    (hW : Measurable (fun z => conj (V₂ z))) {M₂ : ℝ≥0} (hM₂ : ∀ z, ‖conj (V₂ z)‖ ≤ M₂)
    (horth : ∃ T₀ : ℝ, ∀ τ : ℝ, T₀ ≤ τ → ∀ z₀ : ℂ, ∀ r₁ r₂ : Lp ℂ 2 (μD ρ),
      r₁ = cgoOp hV₁ hM₁ ρ z₀ τ (oneLp ρ + r₁) → r₂ = cgoOp hW hM₂ ρ z₀ (-τ) (oneLp ρ + r₂) →
      ∫ z, (V₁ z - V₂ z) * (cgoExp z₀ τ z * (1 + r₁ z)) *
        conj (cgoExp z₀ (-τ) z * (1 + r₂ z)) ∂μD ρ = 0) :
    V₁ = V₂ := by
  obtain ⟨T₀, hT₀⟩ := horth
  obtain ⟨D, T, -, hT, hP⟩ := exists_pairing_sub_moment_le hρ h₁ h₂ hV₁ hM₁ hW hM₂
  obtain ⟨C₁, T₁, -, hT₁, hR₁⟩ := exists_remainder_decay hV₁ hM₁ hρ h₁
  obtain ⟨C₂, T₂, -, hT₂, hR₂⟩ := exists_remainder_decay hW hM₂ hρ (isLipc_conj h₂)
  set T' : ℝ := max (max T T₀) (max T₁ T₂) with hT'
  have hT'1 : 1 ≤ T' := hT.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hq := eq_zero_of_moment_le (isLipc_sub h₁ h₂) (D := D) (T := T')
    fun τ hτ z₀ => by
      have hτ0 : 0 < τ := by linarith
      have habs : |τ| = τ := abs_of_pos hτ0
      have hTτ : T ≤ |τ| := by rw [habs]; exact (le_max_left _ _).trans ((le_max_left _ _).trans hτ)
      have hT₀τ : T₀ ≤ τ := (le_max_right _ _).trans ((le_max_left _ _).trans hτ)
      have hT₁τ : T₁ ≤ |τ| := by
        rw [habs]; exact (le_max_left _ _).trans ((le_max_right _ _).trans hτ)
      have hT₂τ : T₂ ≤ |-τ| := by
        rw [abs_neg, habs]; exact (le_max_right _ _).trans ((le_max_right _ _).trans hτ)
      obtain ⟨r₁, hr₁⟩ := (hR₁ τ hT₁τ z₀).2.1
      obtain ⟨r₂, hr₂⟩ := (hR₂ (-τ) hT₂τ z₀).2.1
      have h0 := hT₀ τ hT₀τ z₀ r₁ r₂ hr₁ hr₂
      have e : ∫ z, (V₁ z - V₂ z) * bukhgeimPhase z₀ τ z * ((1 + r₁ z) * (1 + conj (r₂ z))) ∂μD ρ
          = 0 := by
        rw [← h0]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only
        rw [mul_assoc (V₁ z - V₂ z) (cgoExp z₀ τ z * (1 + r₁ z)), cgoExp_mul_conj_cgoExp]
        ring
      have h := hP τ hTτ z₀ r₁ r₂ hr₁ hr₂
      rwa [e, zero_sub, norm_neg, habs] at h
  funext z
  simpa [sub_eq_zero] using congrFun hq z

/-- **Bukhgeim's uniqueness theorem in two dimensions, Lipschitz potentials** (rung L1). Let
`V₁, V₂ : ℂ → ℂ` be Lipschitz with compact support in the open disc `D_ρ`. If
`∫_{D_ρ} (V₁ - V₂) u₁ u₂ = 0` for all `u₁, u₂ ∈ L²(D_ρ)` that solve `(Δ + V₁) u₁ = 0` and
`(Δ + V₂) u₂ = 0` in `D_ρ` in the sense of distributions, then `V₁ = V₂`. The only change from
the `C¹` case is the oscillatory decay, from `BukhgeimLipschitzDecay2D`. -/
theorem bukhgeim_uniqueness_of_isLipc (hρ : 0 < ρ) (h₁ : IsLipc ρ V₁) (h₂ : IsLipc ρ V₂)
    (horth : ∀ u₁ u₂ : ℂ → ℂ, IsWeakSol ρ V₁ u₁ → IsWeakSol ρ V₂ u₂ →
      ∫ z, (V₁ z - V₂ z) * u₁ z * u₂ z ∂μD ρ = 0) :
    V₁ = V₂ := by
  obtain ⟨M₁, hM₁⟩ := exists_nnreal_bound_of_isLipc h₁
  obtain ⟨M₂, hM₂⟩ := exists_nnreal_bound_of_isLipc (isLipc_conj h₂)
  have hV₁ : Measurable V₁ := h₁.continuous.measurable
  have hW : Measurable (fun z => conj (V₂ z)) := (isLipc_conj h₂).continuous.measurable
  refine eq_of_cgo_orthogonal_of_isLipc hρ h₁ h₂ hV₁ hM₁ hW hM₂
    ⟨0, fun τ _ z₀ r₁ r₂ hr₁ hr₂ => ?_⟩
  exact horth _ _ (isWeakSol_cgoExp hV₁ hM₁ z₀ τ hr₁)
    (isWeakSol_conj (isWeakSol_cgoExp hW hM₂ z₀ (-τ) hr₂))


/-- `C¹_c` bound (kept for rungs 4-6). -/
theorem exists_nnreal_bound {V : ℂ → ℂ} (h : IsC1c ρ V) : ∃ M : ℝ≥0, ∀ z, ‖V z‖ ≤ M :=
  exists_nnreal_bound_of_isLipc h.isLipc

/-- **Bukhgeim's uniqueness theorem, CGO form** (`C¹_c` potentials; the Lipschitz form is
`eq_of_cgo_orthogonal_of_isLipc`). -/
theorem eq_of_cgo_orthogonal (hρ : 0 < ρ) (h₁ : IsC1c ρ V₁) (h₂ : IsC1c ρ V₂)
    (hV₁ : Measurable V₁) {M₁ : ℝ≥0} (hM₁ : ∀ z, ‖V₁ z‖ ≤ M₁)
    (hW : Measurable (fun z => conj (V₂ z))) {M₂ : ℝ≥0} (hM₂ : ∀ z, ‖conj (V₂ z)‖ ≤ M₂)
    (horth : ∃ T₀ : ℝ, ∀ τ : ℝ, T₀ ≤ τ → ∀ z₀ : ℂ, ∀ r₁ r₂ : Lp ℂ 2 (μD ρ),
      r₁ = cgoOp hV₁ hM₁ ρ z₀ τ (oneLp ρ + r₁) → r₂ = cgoOp hW hM₂ ρ z₀ (-τ) (oneLp ρ + r₂) →
      ∫ z, (V₁ z - V₂ z) * (cgoExp z₀ τ z * (1 + r₁ z)) *
        conj (cgoExp z₀ (-τ) z * (1 + r₂ z)) ∂μD ρ = 0) :
    V₁ = V₂ :=
  eq_of_cgo_orthogonal_of_isLipc hρ h₁.isLipc h₂.isLipc hV₁ hM₁ hW hM₂ horth

/-- **Bukhgeim's uniqueness theorem in two dimensions** (Bukhgeim 2008, `C¹` potentials). Let
`V₁, V₂ ∈ C¹_c(D_ρ)` (complex-valued, `C¹` with compact support in the open disc `D_ρ`). If
`∫_{D_ρ} (V₁ - V₂) u₁ u₂ = 0` for all `u₁, u₂ ∈ L²(D_ρ)` that solve `(Δ + V₁) u₁ = 0` and
`(Δ + V₂) u₂ = 0` in `D_ρ` in the sense of distributions, then `V₁ = V₂`. The Lipschitz form is
`bukhgeim_uniqueness_of_isLipc`. -/
theorem bukhgeim_uniqueness (hρ : 0 < ρ) (h₁ : IsC1c ρ V₁) (h₂ : IsC1c ρ V₂)
    (horth : ∀ u₁ u₂ : ℂ → ℂ, IsWeakSol ρ V₁ u₁ → IsWeakSol ρ V₂ u₂ →
      ∫ z, (V₁ z - V₂ z) * u₁ z * u₂ z ∂μD ρ = 0) :
    V₁ = V₂ :=
  bukhgeim_uniqueness_of_isLipc hρ h₁.isLipc h₂.isLipc horth

end Headline

end MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D

end
