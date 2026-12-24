/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D

/-!
# Bukhgeim Decay for Lipschitz Data (2D uniqueness below `C¹`, rung L1a)

Rung 3a (`BukhgeimRemainderDecay2D`) proved Bukhgeim's oscillatory decay
`‖∂̄⁻¹(e^{2iσψ} f)‖_{L²(D_ρ)} ≤ K |σ|^{-6/11}` (uniformly in the centre `z₀`) for `f ∈ C¹` with
compact support in the disc `D_ρ`. That `C¹` assumption is the only reason the whole 2D uniqueness
chain (rungs 3b, 4, 5f, 6) asks for `C¹` contrasts.

The constant there depends on `f` only through `sup |f|` and `sup |∂̄f|`
(`eLpNorm_cauchyT_phase_le_of_bounds`, with the explicit constant `decayConst`). A Lipschitz `f`
with compact support in `D_ρ` is a uniform limit of mollifications `f_ε ∈ C^∞_c(D_ρ)` with
`sup |∂̄ f_ε| ≤ Lip f` for every `ε` (`exists_smooth_approx`), and `∂̄⁻¹` is bounded on `L²(D_ρ)`
(by `4ρ`). Passing to the limit gives the same `|σ|^{-6/11}` decay for **Lipschitz data**:

* `IsLipc ρ f`: Lipschitz with compact support inside `D_ρ` (contains `C¹_c(D_ρ)`:
  `isLipc_of_contDiff`; closed under constants, conjugation, sums and differences).
* `exists_eLpNorm_cauchyT_phase_le_of_isLipc`: the decay for `∂̄⁻¹`;
* `exists_eLpNorm_conjCauchyT_phase_le_of_isLipc`: the same for `∂⁻¹`;
* `exists_norm_twistedDbarInv_le_of_isLipc`, `exists_norm_dInv_phase_le_of_isLipc`: the operator
  forms used by rung 3b.

These are drop-in replacements for the four `C¹` interfaces of rung 3a, so rungs 3b-6 go through
for Lipschitz (`W^{1,∞}`) contrasts; that threading is rung L1b.

## References

* A. L. Bukhgeim, *Recovering a potential from Cauchy data in the two-dimensional case*,
  J. Inverse Ill-Posed Probl. 16 (2008), 19-33 (stated for `W^{1,p}`, `p > 2`, which contains
  the Lipschitz class).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Real Complex
open scoped ComplexConjugate ENNReal NNReal Pointwise
open MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D
open MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D
open MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D

namespace MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D

/-! ### The Lipschitz class -/

/-- `f ∈ Lip_c(D_ρ)`: Lipschitz with compact support inside the open disc `D_ρ`. -/
structure IsLipc (ρ : ℝ) (f : ℂ → ℂ) : Prop where
  lipschitz : ∃ C : ℝ≥0, LipschitzWith C f
  hasCompactSupport : HasCompactSupport f
  tsupport_subset : tsupport f ⊆ disc ρ

section Class
variable {ρ : ℝ} {f g : ℂ → ℂ}

theorem IsLipc.continuous (hf : IsLipc ρ f) : Continuous f := by
  obtain ⟨C, hC⟩ := hf.lipschitz
  exact hC.continuous

theorem IsLipc.exists_bound (hf : IsLipc ρ f) : ∃ M, ∀ z, ‖f z‖ ≤ M :=
  hf.continuous.bounded_above_of_compact_support hf.hasCompactSupport

theorem IsLipc.eq_zero_of_notMem (hf : IsLipc ρ f) {z : ℂ} (hz : z ∉ disc ρ) : f z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hz (hf.tsupport_subset h)

/-- `C¹_c(D_ρ) ⊆ Lip_c(D_ρ)`. -/
theorem isLipc_of_contDiff (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ disc ρ) : IsLipc ρ f :=
  ⟨hf.lipschitzWith_of_hasCompactSupport hfc one_ne_zero, hfc, hfs⟩

theorem isLipc_const_mul (hf : IsLipc ρ f) (c : ℂ) : IsLipc ρ (fun z => c * f z) := by
  obtain ⟨C, hC⟩ := hf.lipschitz
  refine ⟨⟨‖c‖₊ * C, LipschitzWith.of_dist_le_mul fun x y => ?_⟩,
    hf.hasCompactSupport.mul_left, (tsupport_mul_subset_right).trans hf.tsupport_subset⟩
  rw [dist_eq_norm, ← mul_sub, norm_mul, NNReal.coe_mul, coe_nnNorm, mul_assoc, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (hC.dist_le_mul x y) (norm_nonneg _)

theorem isLipc_conj (hf : IsLipc ρ f) : IsLipc ρ (fun z => conj (f z)) := by
  obtain ⟨C, hC⟩ := hf.lipschitz
  have hs : tsupport (fun z => conj (f z)) ⊆ tsupport f := tsupport_comp_subset (map_zero _) f
  refine ⟨⟨C, LipschitzWith.of_dist_le_mul fun x y => ?_⟩,
    hf.hasCompactSupport.mono' ((subset_tsupport _).trans hs), hs.trans hf.tsupport_subset⟩
  rw [dist_eq_norm, ← map_sub, Complex.norm_conj, ← dist_eq_norm]
  exact hC.dist_le_mul x y

theorem isLipc_add (hf : IsLipc ρ f) (hg : IsLipc ρ g) : IsLipc ρ (fun z => f z + g z) := by
  obtain ⟨C, hC⟩ := hf.lipschitz
  obtain ⟨D, hD⟩ := hg.lipschitz
  exact ⟨⟨C + D, hC.add hD⟩, hf.hasCompactSupport.add hg.hasCompactSupport,
    (tsupport_add f g).trans (union_subset hf.tsupport_subset hg.tsupport_subset)⟩

theorem isLipc_sub (hf : IsLipc ρ f) (hg : IsLipc ρ g) : IsLipc ρ (fun z => f z - g z) := by
  have h := isLipc_add hf (isLipc_const_mul hg (-1))
  simpa [sub_eq_add_neg] using h

/-- A product of bounded Lipschitz functions is Lipschitz. -/
theorem exists_lipschitzWith_mul {f g : ℂ → ℂ} {Cf Cg : ℝ≥0} (hf : LipschitzWith Cf f)
    (hg : LipschitzWith Cg g) {A B : ℝ} (hA : ∀ z, ‖f z‖ ≤ A) (hB : ∀ z, ‖g z‖ ≤ B) :
    ∃ C : ℝ≥0, LipschitzWith C (fun z => f z * g z) := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨A.toNNReal * Cg + Cf * B.toNNReal, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [dist_eq_norm, show f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, ← dist_eq_norm, ← dist_eq_norm, NNReal.coe_add, NNReal.coe_mul,
    NNReal.coe_mul, Real.coe_toNNReal _ hA0, Real.coe_toNNReal _ hB0]
  have h1 := mul_le_mul (hA x) (hg.dist_le_mul x y) dist_nonneg hA0
  have h2 := mul_le_mul (hf.dist_le_mul x y) (hB y) (norm_nonneg _)
    (mul_nonneg Cf.2 dist_nonneg)
  nlinarith

theorem IsLipc.mono (hf : IsLipc ρ f) {ρ' : ℝ} (h : ρ ≤ ρ') : IsLipc ρ' f :=
  ⟨hf.lipschitz, hf.hasCompactSupport, hf.tsupport_subset.trans (Metric.ball_subset_ball h)⟩

end Class

/-! ### The `C¹` decay with an explicit constant -/

/-- The constant of rung 3a's decay bound, as a function of `sup |f| ≤ M`, `sup |∂̄f| ≤ M'`. -/
def decayConst (ρ M M' : ℝ) : ℝ :=
  M / 4 * (√π * ρ) + √(24 * ρ) * M * √radialConst + 4 * ρ * M * (√π * ρ) +
    2 * ρ * (M' * (√π * ρ) / 2 + M * √radialConst)

theorem decayConst_nonneg {ρ M M' : ℝ} (hρ : 0 ≤ ρ) (hM : 0 ≤ M) (hM' : 0 ≤ M') :
    0 ≤ decayConst ρ M M' := by
  have := radialConst_nonneg
  unfold decayConst; positivity

section Explicit
variable {ρ : ℝ} {f : ℂ → ℂ}

/-- **Rung 3a with an explicit constant**: for `f ∈ C¹_c(D_ρ)` with `‖f‖ ≤ M`, `‖∂̄f‖ ≤ M'`,
`‖∂̄⁻¹(e^{2iσψ} f)‖_{L²(D_ρ)} ≤ decayConst ρ M M' · |σ|^{-6/11}` for `|σ| ≥ 1`, every `z₀`. -/
theorem eLpNorm_cauchyT_phase_le_of_bounds (hρ : 0 < ρ) (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ disc ρ) {M M' : ℝ} (hM : ∀ ζ, ‖f ζ‖ ≤ M)
    (hM' : ∀ ζ, ‖dbar f ζ‖ ≤ M') {σ : ℝ} (hσ1 : 1 ≤ |σ|) (z₀ : ℂ) :
    eLpNorm (cauchyT ρ (fun ζ => bukhgeimPhase z₀ σ ζ * f ζ)) 2 (μD ρ) ≤
      ENNReal.ofReal (decayConst ρ M M' * |σ| ^ (-(6 / 11 : ℝ))) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hM'0 : 0 ≤ M' := (norm_nonneg _).trans (hM' 0)
  have hc0 := radialConst_nonneg
  have hs : 0 < |σ| := lt_of_lt_of_le one_pos hσ1
  have hσ : σ ≠ 0 := abs_pos.1 hs
  set u : ℝ := |σ| ^ (-(1 / 11 : ℝ)) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hs _
  have hsu : |σ| = (u ^ 11)⁻¹ := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
    rw [Real.rpow_neg_one, inv_inv]
  have h6 : |σ| ^ (-(6 / 11 : ℝ)) = u ^ 6 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
  have hb := eLpNorm_cauchyT_phase_le_explicit (z₀ := z₀) hρ hσ (pow_pos hu0 5)
    (pow_pos hu0 2) hf hfc hfs hM hM'
  refine hb.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [h6, Real.sqrt_mul (by positivity), Real.sqrt_sq hu0.le, hsu]
  unfold decayConst
  field_simp
  ring

end Explicit

/-! ### Mollification -/

section Mollify
variable {ρ : ℝ} {f : ℂ → ℂ}

/-- `‖∂̄ g‖ ≤ ‖Dg‖`. -/
theorem norm_dbar_le_norm_fderiv (g : ℂ → ℂ) (z : ℂ) : ‖dbar g z‖ ≤ ‖fderiv ℝ g z‖ := by
  set D := fderiv ℝ g z
  have h1 : ‖D 1‖ ≤ ‖D‖ := by simpa using D.le_opNorm (1 : ℂ)
  have hI : ‖D I‖ ≤ ‖D‖ := by simpa using D.le_opNorm I
  unfold dbar
  calc ‖(1 / 2 : ℂ) * (D 1 + I * D I)‖ ≤ (1 / 2) * (‖D 1‖ + ‖D I‖) := by
        rw [norm_mul]
        refine le_of_le_of_eq (mul_le_mul_of_nonneg_left
          ((norm_add_le _ _).trans (by rw [norm_mul, Complex.norm_I, one_mul])) (norm_nonneg _)) ?_
        norm_num
    _ ≤ ‖D‖ := by linarith

/-- **Mollification of Lipschitz data**: a Lipschitz `f` with compact support in `D_ρ` is within
`ε` (uniformly) of some `g ∈ C¹_c(D_ρ)` with `‖∂̄g‖ ≤ Lip f`. -/
theorem exists_smooth_approx {C : ℝ≥0} (hL : LipschitzWith C f) (hfs : tsupport f ⊆ disc ρ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → ℂ, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ tsupport g ⊆ disc ρ ∧
      (∀ z, ‖g z - f z‖ ≤ ε) ∧ (∀ z, ‖dbar g z‖ ≤ C) := by
  obtain ⟨r, hrρ, hsub⟩ := exists_lt_subset_ball (isClosed_tsupport f) hfs
  set η : ℝ := min ((ρ - r) / 2) (ε / (C + 1)) with hη
  have hCpos : (0 : ℝ) < C + 1 := by positivity
  have hη0 : 0 < η := lt_min (by linarith) (div_pos hε hCpos)
  let φ : ContDiffBump (0 : ℂ) := ⟨η / 2, η, by positivity, by linarith⟩
  set φn : ℂ → ℝ := φ.normed volume with hφn
  set g : ℂ → ℂ := convolution φn f (ContinuousLinearMap.lsmul ℝ ℝ) volume with hg
  have hcont : Continuous f := hL.continuous
  -- smoothness
  have hgd : ContDiff ℝ 1 g := by
    have := (φ.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left (μ := volume)
      (ContinuousLinearMap.lsmul ℝ ℝ) (n := 1) (φ.contDiff_normed (μ := volume))
      hcont.locallyIntegrable
    simpa [hg, hφn] using this
  -- support
  have hsupp : Function.support g ⊆ Metric.ball 0 (η + r) := by
    refine (support_convolution_subset _).trans ?_
    rintro x ⟨a, ha, b, hb, rfl⟩
    rw [hφn, φ.support_normed_eq (μ := volume)] at ha
    have hb' := hsub (subset_tsupport f hb)
    simp only [Metric.mem_ball, dist_zero_right] at ha hb' ⊢
    exact (norm_add_le a b).trans_lt (add_lt_add ha hb')
  have hηr : η + r < ρ := by
    have : η ≤ (ρ - r) / 2 := min_le_left _ _
    linarith
  have htsupp : tsupport g ⊆ Metric.closedBall 0 (η + r) :=
    closure_minimal (hsupp.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  have hgc : HasCompactSupport g :=
    (isCompact_closedBall 0 (η + r)).of_isClosed_subset (isClosed_tsupport _) htsupp
  have hgs : tsupport g ⊆ disc ρ := htsupp.trans (Metric.closedBall_subset_ball hηr)
  -- uniform closeness
  have hCη : (C : ℝ) * η ≤ ε := by
    have h1 : η ≤ ε / (C + 1) := min_le_right _ _
    have h2 : (C : ℝ) * η ≤ (C + 1) * η := by nlinarith [hη0, C.2]
    calc (C : ℝ) * η ≤ (C + 1) * η := h2
      _ ≤ (C + 1) * (ε / (C + 1)) := mul_le_mul_of_nonneg_left h1 hCpos.le
      _ = ε := by field_simp
  have hclose : ∀ z, ‖g z - f z‖ ≤ ε := fun z => by
    rw [← dist_eq_norm]
    refine le_trans ?_ hCη
    refine φ.dist_normed_convolution_le hcont.aestronglyMeasurable fun x hx => ?_
    have hx' : dist x z < η := hx
    exact (hL.dist_le_mul x z).trans (mul_le_mul_of_nonneg_left hx'.le C.2)
  -- `g` is `C`-Lipschitz
  have hint : ∀ x, Integrable (fun t => (ContinuousLinearMap.lsmul ℝ ℝ (φn t)) (f (x - t))) := by
    intro x
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).continuous₂.comp
        (φ.continuous_normed.prodMk (hcont.comp (continuous_const.sub continuous_id)))
    · exact φ.hasCompactSupport_normed.smul_right (f' := fun t => f (x - t))
  have hgl : LipschitzWith C g := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, hg, convolution_def, convolution_def, ← integral_sub (hint x) (hint y)]
    calc ‖∫ t, ((ContinuousLinearMap.lsmul ℝ ℝ (φn t)) (f (x - t)) -
            (ContinuousLinearMap.lsmul ℝ ℝ (φn t)) (f (y - t)))‖
        ≤ ∫ t, φn t * (C * dist x y) := by
          refine norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _)
            (Eventually.of_forall fun t => ?_)
          rw [← map_sub, ContinuousLinearMap.lsmul_apply, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (φ.nonneg_normed t)]
          refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed t)
          rw [← dist_eq_norm]
          refine (hL.dist_le_mul _ _).trans (le_of_eq ?_)
          rw [dist_sub_right]
      _ = C * dist x y := by rw [integral_mul_const, φ.integral_normed, one_mul]
  refine ⟨g, hgd, hgc, hgs, hclose, fun z => ?_⟩
  exact (norm_dbar_le_norm_fderiv g z).trans (norm_fderiv_le_of_lipschitz ℝ hgl)

end Mollify

/-! ### Decay for Lipschitz data -/

section Decay
variable {ρ : ℝ} {f : ℂ → ℂ}

theorem cauchyT_add_apply {g h : ℂ → ℂ} (z : ℂ) (hg : AEStronglyMeasurable g (μD ρ))
    {Cg : ℝ} (hCg : ∀ ζ, ‖g ζ‖ ≤ Cg) (hh : AEStronglyMeasurable h (μD ρ)) {Ch : ℝ}
    (hCh : ∀ ζ, ‖h ζ‖ ≤ Ch) :
    cauchyT ρ (fun ζ => g ζ + h ζ) z = cauchyT ρ g z + cauchyT ρ h z := by
  simp only [cauchyT, kernelApply, mul_add]
  exact integral_add (integrable_cauchyKernel_mul z hg hCg) (integrable_cauchyKernel_mul z hh hCh)

/-- **Bukhgeim decay for Lipschitz data**: for `f` Lipschitz with compact support in `D_ρ`,
`‖∂̄⁻¹(e^{2iσψ} f)‖_{L²(D_ρ)} ≤ K |σ|^{-6/11}` for `|σ| ≥ 1`, uniformly in `z₀`. -/
theorem exists_eLpNorm_cauchyT_phase_le_of_isLipc (hρ : 0 < ρ) (hf : IsLipc ρ f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ σ : ℝ, 1 ≤ |σ| → ∀ z₀ : ℂ,
      eLpNorm (cauchyT ρ (fun ζ => bukhgeimPhase z₀ σ ζ * f ζ)) 2 (μD ρ) ≤
        ENNReal.ofReal (K * |σ| ^ (-(6 / 11 : ℝ))) := by
  obtain ⟨C, hC⟩ := hf.lipschitz
  obtain ⟨M, hM⟩ := hf.exists_bound
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨decayConst ρ (M + 1) C, decayConst_nonneg hρ.le (by linarith) C.2,
    fun σ hσ1 z₀ => ?_⟩
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  set A : ℝ := 4 * ρ * (√π * ρ) + 1 with hA
  have hA0 : 0 < A := by positivity
  set e : ℝ := min 1 (ε / A) with he
  have he0 : 0 < e := lt_min one_pos (div_pos hε hA0)
  obtain ⟨g, hgd, hgc, hgs, hclose, hdbar⟩ := exists_smooth_approx hC hf.tsupport_subset he0
  have hgM : ∀ ζ, ‖g ζ‖ ≤ M + 1 := fun ζ => by
    have h1 : ‖g ζ‖ ≤ ‖g ζ - f ζ‖ + ‖f ζ‖ := by
      simpa using norm_add_le (g ζ - f ζ) (f ζ)
    linarith [hclose ζ, hM ζ, min_le_left 1 (ε / A)]
  have hdiff : ∀ ζ, ‖bukhgeimPhase z₀ σ ζ * (f ζ - g ζ)‖ ≤ e := fun ζ => by
    rw [norm_mul, norm_bukhgeimPhase, one_mul, norm_sub_rev]; exact hclose ζ
  have hEm := measurable_bukhgeimPhase z₀ σ
  have hgmeas : AEStronglyMeasurable (fun ζ => bukhgeimPhase z₀ σ ζ * g ζ) (μD ρ) :=
    (hEm.mul hgd.continuous.measurable).aestronglyMeasurable
  have hdmeas : AEStronglyMeasurable (fun ζ => bukhgeimPhase z₀ σ ζ * (f ζ - g ζ)) (μD ρ) :=
    (hEm.mul (hf.continuous.sub hgd.continuous).measurable).aestronglyMeasurable
  have hgb : ∀ ζ, ‖bukhgeimPhase z₀ σ ζ * g ζ‖ ≤ M + 1 := fun ζ => by
    rw [norm_mul, norm_bukhgeimPhase, one_mul]; exact hgM ζ
  have hsplit : cauchyT ρ (fun ζ => bukhgeimPhase z₀ σ ζ * f ζ) =
      cauchyT ρ (fun ζ => bukhgeimPhase z₀ σ ζ * g ζ) +
        cauchyT ρ (fun ζ => bukhgeimPhase z₀ σ ζ * (f ζ - g ζ)) := by
    ext z
    rw [Pi.add_apply, ← cauchyT_add_apply z hgmeas hgb hdmeas hdiff]
    congr 1; ext ζ; ring
  have hdL2 : MemLp (fun ζ => bukhgeimPhase z₀ σ ζ * (f ζ - g ζ)) 2 (μD ρ) :=
    MemLp.of_bound hdmeas e (Eventually.of_forall hdiff)
  have hgL2 : MemLp (fun ζ => bukhgeimPhase z₀ σ ζ * g ζ) 2 (μD ρ) :=
    MemLp.of_bound hgmeas (M + 1) (Eventually.of_forall hgb)
  rw [hsplit]
  refine (eLpNorm_add_le one_le_two).trans
    (add_le_add (eLpNorm_cauchyT_phase_le_of_bounds hρ hgd hgc hgs hgM hdbar hσ1 z₀) ?_)
  refine (eLpNorm_cauchyT_le hdL2).trans ?_
  refine (mul_le_mul' le_rfl (eLpNorm_le_of_bound hρ.le hdmeas he0.le hdiff)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : e ≤ ε / A := min_le_right _ _
  have h2 : 4 * ρ * (e * (√π * ρ)) = e * (4 * ρ * (√π * ρ)) := by ring
  rw [h2]
  calc e * (4 * ρ * (√π * ρ)) ≤ e * A := mul_le_mul_of_nonneg_left (by linarith) he0.le
    _ ≤ ε / A * A := mul_le_mul_of_nonneg_right h1 hA0.le
    _ = ε := by field_simp

/-- The same decay for the conjugate Cauchy transform `∂⁻¹`. -/
theorem exists_eLpNorm_conjCauchyT_phase_le_of_isLipc (hρ : 0 < ρ) (hf : IsLipc ρ f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ σ : ℝ, 1 ≤ |σ| → ∀ z₀ : ℂ,
      eLpNorm (kernelApply (μD ρ) conjCauchyKernel (fun ζ => bukhgeimPhase z₀ σ ζ * f ζ)) 2
        (μD ρ) ≤ ENNReal.ofReal (K * |σ| ^ (-(6 / 11 : ℝ))) := by
  have hg := isLipc_conj hf
  obtain ⟨K, hK0, hK⟩ := exists_eLpNorm_cauchyT_phase_le_of_isLipc hρ hg
  refine ⟨K, hK0, fun σ hσ z₀ => ?_⟩
  have h := hK (-σ) (by rwa [abs_neg]) z₀
  rw [abs_neg] at h
  have he : kernelApply (μD ρ) conjCauchyKernel (fun ζ => bukhgeimPhase z₀ σ ζ * f ζ) =
      fun z => conj (cauchyT ρ (fun ζ => bukhgeimPhase z₀ (-σ) ζ * conj (f ζ)) z) := by
    have hfun : (fun ζ => conj (bukhgeimPhase z₀ σ ζ * f ζ)) =
        fun ζ => bukhgeimPhase z₀ (-σ) ζ * conj (f ζ) := by
      ext ζ; rw [map_mul, ← bukhgeimPhase_neg]
    ext z
    rw [kernelApply_conjCauchyKernel, hfun]
  obtain ⟨Mf, hMf⟩ := hf.exists_bound
  have hm : MemLp (fun ζ => bukhgeimPhase z₀ (-σ) ζ * conj (f ζ)) 2 (μD ρ) :=
    MemLp.of_bound (((measurable_bukhgeimPhase z₀ (-σ)).mul
      hg.continuous.measurable).aestronglyMeasurable) Mf (Eventually.of_forall fun ζ => by
        rw [norm_mul, norm_bukhgeimPhase, one_mul, Complex.norm_conj]; exact hMf ζ)
  have hT := aestronglyMeasurable_cauchyT hm
  refine le_trans (le_of_eq ?_) h
  rw [he]
  exact eLpNorm_congr_norm_ae (Complex.continuous_conj.comp_aestronglyMeasurable hT) hT
    (Eventually.of_forall fun z => Complex.norm_conj _)

/-- **Interface for rung 3b, Lipschitz data**: decay of the twisted Cauchy transform
`A_τ = ∂̄⁻¹ e^{-2iτψ}` on (the `L²` class of) a Lipschitz `f` with compact support in `D_ρ`. -/
theorem exists_norm_twistedDbarInv_le_of_isLipc (hρ : 0 < ρ) (hf : IsLipc ρ f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ : ℝ, 1 ≤ |τ| → ∀ z₀ : ℂ, ∀ y : Lp ℂ 2 (μD ρ), y =ᵐ[μD ρ] f →
      ‖twistedDbarInv ρ z₀ τ y‖ ≤ K * |τ| ^ (-(6 / 11 : ℝ)) := by
  obtain ⟨K, hK0, hK⟩ := exists_eLpNorm_cauchyT_phase_le_of_isLipc hρ hf
  refine ⟨K, hK0, fun τ hτ z₀ y hy => ?_⟩
  have h := hK (-τ) (by rwa [abs_neg]) z₀
  rw [abs_neg] at h
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (le_of_eq ?_) h)
  refine eLpNorm_congr_ae ((twistedDbarInv_ae_eq ρ z₀ τ y).trans
    (Eventually.of_forall fun z => ?_))
  simp only [cauchyT, kernelApply]
  refine integral_congr_ae ?_
  filter_upwards [hy] with ζ hζ
  rw [hζ, mul_assoc]

/-- **Interface for rung 3b, Lipschitz data**: decay of `∂⁻¹ (e^{2iσψ} f)`. -/
theorem exists_norm_dInv_phase_le_of_isLipc (hρ : 0 < ρ) (hf : IsLipc ρ f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ σ : ℝ, 1 ≤ |σ| → ∀ z₀ : ℂ, ∀ y : Lp ℂ 2 (μD ρ),
      y =ᵐ[μD ρ] (fun ζ => bukhgeimPhase z₀ σ ζ * f ζ) →
      ‖dInv ρ y‖ ≤ K * |σ| ^ (-(6 / 11 : ℝ)) := by
  obtain ⟨K, hK0, hK⟩ := exists_eLpNorm_conjCauchyT_phase_le_of_isLipc hρ hf
  refine ⟨K, hK0, fun σ hσ z₀ y hy => ?_⟩
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (le_of_eq ?_) (hK σ hσ z₀))
  refine eLpNorm_congr_ae ((dInv_ae_eq ρ y).trans (Eventually.of_forall fun z => ?_))
  simp only [kernelApply]
  refine integral_congr_ae ?_
  filter_upwards [hy] with ζ hζ
  rw [hζ]

end Decay

end MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D

end
