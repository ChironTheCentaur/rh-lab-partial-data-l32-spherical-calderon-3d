/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.BukhgeimQuantitativeStationaryPhase2D

/-!
# Uniform constants for the quantitative Bukhgeim step (AB4 rung R5, part 1)

`BukhgeimQuantitativeStationaryPhase2D.exists_integral_norm_sq_le_of_pairing` (rung R4) gives

  `‖V₁ - V₂‖²_{L²} ≤ 8 ρ² ((2τ/π)(η + D τ^{-12/11}))² + K/√τ`   for `τ ≥ T`,

but with `D, T, K` chosen **after** `V₁, V₂`. A stability estimate needs them uniform over an
a priori class. Every constant of the chain is in fact a function of the sup bound `M` and the
Lipschitz constant `C` only: the decay constant of rung 3a is `decayConst ρ (M + 1) C`
(`BukhgeimLipschitzDecay2D`), the threshold `T` with `‖S_τ‖ ≤ 1/2` depends on `M` alone, and the
rest is arithmetic. This file re-runs the chain with the constants tracked.

* `IsLipB ρ C M f`: `f` is `C`-Lipschitz, `|f| ≤ M`, `tsupport f ⊆ D_ρ`.
* `eLpNorm_cauchyT_phase_le_unif`, `norm_dInv_phase_le_unif`: rung 3a decay with constant
  `decayConst ρ (M + 1) C`, for every `f` of the class.
* `exists_norm_cgoOp_le_unif`: one `T` (depending on `ρ, M`) with `‖S_τ‖ ≤ 1/2` for every
  potential bounded by `M`.
* `exists_remainder_decay_unif`, `exists_pairing_sub_moment_le_unif`: remainder and pairing
  rates with constants depending on `ρ, C, M` only.
* **`exists_integral_norm_sq_le_of_pairing_unif`**: rung R4's inequality with `D, T, K`
  uniform over all pairs `V₁, V₂` in the class.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D

open MeasureTheory Filter Topology Set Real Complex
open scoped ComplexConjugate ENNReal NNReal
open MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D
open MathlibExt.Analysis.Scattering.BukhgeimCGOResolvent2D
open MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D
open MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D
open MathlibExt.Analysis.Scattering.BukhgeimRemainderDecay2D
open MathlibExt.Analysis.Scattering.BukhgeimLipschitzDecay2D
open MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D
open MathlibExt.Analysis.Scattering.BukhgeimQuantitativeStationaryPhase2D

/-! ### The a priori class -/

/-- `f` is `C`-Lipschitz, bounded by `M`, with support in the open disc `D_ρ`. -/
structure IsLipB (ρ : ℝ) (C : ℝ≥0) (M : ℝ) (f : ℂ → ℂ) : Prop where
  lipschitz : LipschitzWith C f
  bound : ∀ z, ‖f z‖ ≤ M
  tsupport_subset : tsupport f ⊆ disc ρ

section Class
variable {ρ : ℝ} {C : ℝ≥0} {M : ℝ} {f g : ℂ → ℂ}

theorem IsLipB.hasCompactSupport (h : IsLipB ρ C M f) : HasCompactSupport f :=
  IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) ρ) (isClosed_tsupport f)
    (h.tsupport_subset.trans Metric.ball_subset_closedBall)

theorem IsLipB.isLipc (h : IsLipB ρ C M f) : IsLipc ρ f :=
  ⟨⟨C, h.lipschitz⟩, h.hasCompactSupport, h.tsupport_subset⟩

theorem IsLipB.nonneg (h : IsLipB ρ C M f) : 0 ≤ M := (norm_nonneg _).trans (h.bound 0)

theorem IsLipB.conj (h : IsLipB ρ C M f) : IsLipB ρ C M (fun z => conj (f z)) := by
  have hs : tsupport (fun z => conj (f z)) ⊆ tsupport f := tsupport_comp_subset (map_zero _) f
  refine ⟨LipschitzWith.of_dist_le_mul fun x y => ?_, fun z => by
    rw [Complex.norm_conj]; exact h.bound z, hs.trans h.tsupport_subset⟩
  rw [dist_eq_norm, ← map_sub, Complex.norm_conj, ← dist_eq_norm]
  exact h.lipschitz.dist_le_mul x y

theorem IsLipB.const_mul (h : IsLipB ρ C M f) (c : ℂ) :
    IsLipB ρ (‖c‖₊ * C) (‖c‖ * M) (fun z => c * f z) := by
  refine ⟨LipschitzWith.of_dist_le_mul fun x y => ?_, fun z => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h.bound z) (norm_nonneg _),
    (tsupport_mul_subset_right).trans h.tsupport_subset⟩
  rw [dist_eq_norm, ← mul_sub, norm_mul, NNReal.coe_mul, coe_nnNorm, mul_assoc, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (h.lipschitz.dist_le_mul x y) (norm_nonneg _)

theorem IsLipB.sub {C' : ℝ≥0} {M' : ℝ} (hf : IsLipB ρ C M f) (hg : IsLipB ρ C' M' g) :
    IsLipB ρ (C + C') (M + M') (fun z => f z - g z) := by
  refine ⟨hf.lipschitz.sub hg.lipschitz, fun z => (norm_sub_le _ _).trans
    (add_le_add (hf.bound z) (hg.bound z)), ?_⟩
  have hs : tsupport (fun z => f z - g z) ⊆ tsupport f ∪ tsupport g := by
    refine closure_minimal (fun z hz => ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))
    by_contra h
    simp only [mem_union, not_or] at h
    exact hz (by simp [image_eq_zero_of_notMem_tsupport h.1,
      image_eq_zero_of_notMem_tsupport h.2])
  exact hs.trans (union_subset hf.tsupport_subset hg.tsupport_subset)

theorem IsLipB.mono {C' : ℝ≥0} {M' : ℝ} (h : IsLipB ρ C M f) (hC : C ≤ C') (hM : M ≤ M') :
    IsLipB ρ C' M' f :=
  ⟨h.lipschitz.weaken hC, fun z => (h.bound z).trans hM, h.tsupport_subset⟩

end Class

/-! ### Rung 3a decay with the constant tracked -/

section Decay
variable {ρ : ℝ} {f : ℂ → ℂ}

/-- **Uniform Bukhgeim decay**: `‖∂̄⁻¹(e^{2iσψ} f)‖ ≤ decayConst ρ (M + 1) C · |σ|^{-6/11}` for
every `f` that is `C`-Lipschitz, bounded by `M` and supported in `D_ρ` (the proof of
`exists_eLpNorm_cauchyT_phase_le_of_isLipc` with the obtained constants replaced by the class
parameters). -/
theorem eLpNorm_cauchyT_phase_le_unif (hρ : 0 < ρ) {C : ℝ≥0} {M : ℝ} (hf : IsLipB ρ C M f)
    {σ : ℝ} (hσ1 : 1 ≤ |σ|) (z₀ : ℂ) :
    eLpNorm (cauchyT ρ (fun ζ => bukhgeimPhase z₀ σ ζ * f ζ)) 2 (μD ρ) ≤
      ENNReal.ofReal (decayConst ρ (M + 1) C * |σ| ^ (-(6 / 11 : ℝ))) := by
  have hC := hf.lipschitz
  have hM := hf.bound
  have hcont : Continuous f := hC.continuous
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
    (hEm.mul (hcont.sub hgd.continuous).measurable).aestronglyMeasurable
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

/-- The same decay for the conjugate Cauchy transform `∂⁻¹`, uniform constant. -/
theorem eLpNorm_conjCauchyT_phase_le_unif (hρ : 0 < ρ) {C : ℝ≥0} {M : ℝ} (hf : IsLipB ρ C M f)
    {σ : ℝ} (hσ : 1 ≤ |σ|) (z₀ : ℂ) :
    eLpNorm (kernelApply (μD ρ) conjCauchyKernel (fun ζ => bukhgeimPhase z₀ σ ζ * f ζ)) 2
      (μD ρ) ≤ ENNReal.ofReal (decayConst ρ (M + 1) C * |σ| ^ (-(6 / 11 : ℝ))) := by
  have hg := hf.conj
  have h := eLpNorm_cauchyT_phase_le_unif hρ hg (σ := -σ) (by rwa [abs_neg]) z₀
  rw [abs_neg] at h
  have he : kernelApply (μD ρ) conjCauchyKernel (fun ζ => bukhgeimPhase z₀ σ ζ * f ζ) =
      fun z => conj (cauchyT ρ (fun ζ => bukhgeimPhase z₀ (-σ) ζ * conj (f ζ)) z) := by
    have hfun : (fun ζ => conj (bukhgeimPhase z₀ σ ζ * f ζ)) =
        fun ζ => bukhgeimPhase z₀ (-σ) ζ * conj (f ζ) := by
      ext ζ; rw [map_mul, ← bukhgeimPhase_neg]
    ext z
    rw [kernelApply_conjCauchyKernel, hfun]
  have hm : MemLp (fun ζ => bukhgeimPhase z₀ (-σ) ζ * conj (f ζ)) 2 (μD ρ) :=
    MemLp.of_bound (((measurable_bukhgeimPhase z₀ (-σ)).mul
      hg.lipschitz.continuous.measurable).aestronglyMeasurable) M
      (Eventually.of_forall fun ζ => by
        rw [norm_mul, norm_bukhgeimPhase, one_mul, Complex.norm_conj]; exact hf.bound ζ)
  have hT := aestronglyMeasurable_cauchyT hm
  refine le_trans (le_of_eq ?_) h
  rw [he]
  exact eLpNorm_congr_norm_ae (Complex.continuous_conj.comp_aestronglyMeasurable hT) hT
    (Eventually.of_forall fun z => Complex.norm_conj _)

/-- Uniform decay of `∂⁻¹ (e^{2iσψ} f)` on `L²` classes. -/
theorem norm_dInv_phase_le_unif (hρ : 0 < ρ) {C : ℝ≥0} {M : ℝ} (hf : IsLipB ρ C M f)
    {σ : ℝ} (hσ : 1 ≤ |σ|) (z₀ : ℂ) (y : Lp ℂ 2 (μD ρ))
    (hy : y =ᵐ[μD ρ] (fun ζ => bukhgeimPhase z₀ σ ζ * f ζ)) :
    ‖dInv ρ y‖ ≤ decayConst ρ (M + 1) C * |σ| ^ (-(6 / 11 : ℝ)) := by
  have hM := hf.nonneg
  have hd : 0 ≤ decayConst ρ (M + 1) C := decayConst_nonneg hρ.le (by linarith) C.2
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity)
    (le_trans (le_of_eq ?_) (eLpNorm_conjCauchyT_phase_le_unif hρ hf hσ z₀))
  refine eLpNorm_congr_ae ((dInv_ae_eq ρ y).trans (Eventually.of_forall fun z => ?_))
  simp only [kernelApply]
  refine integral_congr_ae ?_
  filter_upwards [hy] with ζ hζ
  rw [hζ]

end Decay

/-! ### The remainder with uniform constants -/

section Remainder
variable {ρ : ℝ}

/-- **One threshold for every bounded potential**: there is `T ≥ 1`, depending on `ρ` and `M`
only, with `‖S_τ‖ ≤ 1/2` for `|τ| ≥ T`, every centre and every measurable `V` with `|V| ≤ M`. -/
theorem exists_norm_cgoOp_le_unif (hρ : 0 < ρ) (M : ℝ≥0) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ τ : ℝ, T ≤ |τ| → ∀ z₀ : ℂ, ∀ V : ℂ → ℂ, ∀ (hV : Measurable V)
      (hVM : ∀ z, ‖V z‖ ≤ M), ‖cgoOp hV hVM ρ z₀ τ‖ ≤ 1 / 2 := by
  have hM1 : (0 : ℝ) < 2 * ((M : ℝ) + 1) := by positivity
  have hev := (tendsto_opNorm_twistedDbarInv_comp_dInv hρ).eventually
    (gt_mem_nhds (inv_pos.2 hM1))
  obtain ⟨T, hT1, hT⟩ := exists_of_eventually_largeTau hev
  refine ⟨T, hT1, fun τ hτ z₀ V hV hVM => ?_⟩
  have h := hT τ hτ z₀
  simp only at h
  calc ‖cgoOp hV hVM ρ z₀ τ‖
      ≤ ‖(twistedDbarInv ρ z₀ τ).comp (dInv ρ)‖ * ‖potentialOp ρ z₀ hV hVM τ‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (2 * ((M : ℝ) + 1))⁻¹ * M :=
        mul_le_mul h.le (norm_mulOp_le _ _) (norm_nonneg _) (by positivity)
    _ ≤ 1 / 2 := by
        rw [inv_mul_le_iff₀ hM1]; nlinarith [M.2]

/-- The decay constant of the first Bukhgeim step for the class `(C, M)`. -/
def stepConst (ρ : ℝ) (C : ℝ≥0) (M : ℝ) : ℝ := decayConst ρ (M + 1) C

theorem stepConst_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (C : ℝ≥0) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ stepConst ρ C M := decayConst_nonneg hρ (by linarith) C.2

/-- **First Bukhgeim step, uniform constant**: `‖∂⁻¹ B_τ (f + r)‖ ≤ K|τ|^{-6/11} + 4ρM‖r‖`
with `K = stepConst ρ C M`, for every `V` in the class `(C, M)`. -/
theorem norm_dInv_potentialOp_le_unif (hρ : 0 < ρ) {C : ℝ≥0} {M : ℝ≥0} {V : ℂ → ℂ}
    (hV : Measurable V) (hVM : ∀ z, ‖V z‖ ≤ M) (hVc : IsLipB ρ C M V)
    {τ : ℝ} (hτ : 1 ≤ |τ|) (z₀ : ℂ) (f : Lp ℂ 2 (μD ρ))
    (hf : f =ᵐ[μD ρ] (fun _ => (1 : ℂ))) (r : Lp ℂ 2 (μD ρ)) :
    ‖dInv ρ (potentialOp ρ z₀ hV hVM τ (f + r))‖ ≤
      stepConst ρ C M * |τ| ^ (-(6 / 11 : ℝ)) + 4 * ρ * M * ‖r‖ := by
  have hW : IsLipB ρ C M (fun z => -(1 / 4 : ℂ) * V z) := by
    refine (hVc.const_mul (-(1 / 4 : ℂ))).mono ?_ ?_
    · have : ‖(-(1 / 4 : ℂ))‖₊ ≤ 1 := by
        rw [← NNReal.coe_le_coe, coe_nnNorm]; norm_num
      calc ‖(-(1 / 4 : ℂ))‖₊ * C ≤ 1 * C := by gcongr
        _ = C := one_mul C
    · have : ‖(-(1 / 4 : ℂ))‖ ≤ 1 := by norm_num
      calc ‖(-(1 / 4 : ℂ))‖ * (M : ℝ) ≤ 1 * M := by gcongr
        _ = M := one_mul _
  have hB1 : potentialOp ρ z₀ hV hVM τ f =ᵐ[μD ρ]
      fun ζ => bukhgeimPhase z₀ τ ζ * (-(1 / 4 : ℂ) * V ζ) := by
    filter_upwards [mulOp_ae_eq (measurable_potentialPhase hV z₀ τ)
      (norm_potentialPhase_le hVM z₀ τ) f, hf] with z h1 h2
    rw [potentialOp, h1, h2, potentialPhase]; ring
  have e1 := norm_dInv_phase_le_unif hρ hW hτ z₀ _ hB1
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

/-- The remainder constant `8ρK + K + 4ρM(8ρK)`, `K = stepConst ρ C M`. -/
def remConst (ρ : ℝ) (C : ℝ≥0) (M : ℝ) : ℝ :=
  8 * ρ * stepConst ρ C M + stepConst ρ C M + 4 * ρ * M * (8 * ρ * stepConst ρ C M)

theorem remConst_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (C : ℝ≥0) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ remConst ρ C M := by
  have := stepConst_nonneg hρ C hM
  unfold remConst; positivity

/-- **Remainder decay, uniform constants.** With `T` from `exists_norm_cgoOp_le_unif`, for every
potential `V` of the class `(C, M)`, every centre and every `|τ| ≥ T`: `‖S_τ‖ ≤ 1/2`, the
remainder equation is solvable, and every solution has `‖r‖ ≤ remConst · |τ|^{-6/11}` and
`‖∂⁻¹ B_τ (1 + r)‖ ≤ remConst · |τ|^{-6/11}`. -/
theorem remainder_decay_unif (hρ : 0 < ρ) {C : ℝ≥0} {M : ℝ≥0} {T : ℝ} (hT1 : 1 ≤ T)
    (hT : ∀ τ : ℝ, T ≤ |τ| → ∀ z₀ : ℂ, ∀ V : ℂ → ℂ, ∀ (hV : Measurable V)
      (hVM : ∀ z, ‖V z‖ ≤ M), ‖cgoOp hV hVM ρ z₀ τ‖ ≤ 1 / 2)
    {V : ℂ → ℂ} (hV : Measurable V) (hVM : ∀ z, ‖V z‖ ≤ M) (hVc : IsLipB ρ C M V)
    {τ : ℝ} (hτ : T ≤ |τ|) (z₀ : ℂ) :
    ‖cgoOp hV hVM ρ z₀ τ‖ ≤ 1 / 2 ∧
      (∃ r : Lp ℂ 2 (μD ρ), r = cgoOp hV hVM ρ z₀ τ (oneLp ρ + r)) ∧
      ∀ r : Lp ℂ 2 (μD ρ), r = cgoOp hV hVM ρ z₀ τ (oneLp ρ + r) →
        ‖r‖ ≤ remConst ρ C M * |τ| ^ (-(6 / 11 : ℝ)) ∧
        ‖dInv ρ (potentialOp ρ z₀ hV hVM τ (oneLp ρ + r))‖ ≤
          remConst ρ C M * |τ| ^ (-(6 / 11 : ℝ)) := by
  have hS := hT τ hτ z₀ V hV hVM
  set K := stepConst ρ C M with hKdef
  have hK0 : 0 ≤ K := stepConst_nonneg hρ.le C M.2
  refine ⟨hS, ?_, fun r hr => ?_⟩
  · obtain ⟨r, hr, -⟩ := existsUnique_eq_apply_add (hS.trans_lt (by norm_num)) (oneLp ρ)
    exact ⟨r, hr⟩
  have hτ1 : 1 ≤ |τ| := hT1.trans hτ
  have ht : 0 ≤ |τ| ^ (-(6 / 11 : ℝ)) := by positivity
  have h1 := norm_dInv_potentialOp_le_unif hρ hV hVM hVc hτ1 z₀ (oneLp ρ) (oneLp_ae_eq ρ) 0
  rw [add_zero, norm_zero, mul_zero, add_zero] at h1
  have hS1 : ‖cgoOp hV hVM ρ z₀ τ (oneLp ρ)‖ ≤ 4 * ρ * (K * |τ| ^ (-(6 / 11 : ℝ))) := by
    rw [cgoOp_apply]
    exact ((twistedDbarInv ρ z₀ τ).le_opNorm _).trans
      (mul_le_mul (norm_twistedDbarInv_le' hρ.le _ _) h1 (norm_nonneg _) (by positivity))
  have hr' : ‖r‖ ≤ 8 * ρ * K * |τ| ^ (-(6 / 11 : ℝ)) := by
    have := norm_le_two_mul_of_eq_apply_add hS hr
    nlinarith
  have hg := norm_dInv_potentialOp_le_unif hρ hV hVM hVc hτ1 z₀ (oneLp ρ) (oneLp_ae_eq ρ) r
  have hρM : 0 ≤ 4 * ρ * (M : ℝ) := by positivity
  have haux : 0 ≤ 4 * ρ * M * (8 * ρ * K) := by positivity
  constructor
  · refine hr'.trans (mul_le_mul_of_nonneg_right ?_ ht)
    unfold remConst; rw [← hKdef]
    linarith
  · refine hg.trans ?_
    have := mul_le_mul_of_nonneg_left hr' hρM
    unfold remConst; rw [← hKdef]
    calc K * |τ| ^ (-(6 / 11 : ℝ)) + 4 * ρ * M * ‖r‖
        ≤ K * |τ| ^ (-(6 / 11 : ℝ)) + 4 * ρ * M * (8 * ρ * K * |τ| ^ (-(6 / 11 : ℝ))) := by
          linarith
      _ = (K + 4 * ρ * M * (8 * ρ * K)) * |τ| ^ (-(6 / 11 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (by linarith [mul_nonneg (by positivity : (0:ℝ) ≤ 8 * ρ) hK0]) ht

end Remainder

/-! ### The pairing with uniform constants -/

section Pairing
variable {ρ : ℝ}

/-- **Duality for the linear remainder term, uniform constant**: for `p` in the class `(C, M)`,
`|∫ p e^{2iσψ} A_σ g| ≤ decayConst ρ (M + 1) C · |σ|^{-6/11} ‖g‖`. -/
theorem norm_integral_phase_mul_twistedDbarInv_le_unif (hρ : 0 < ρ) {p : ℂ → ℂ} {C : ℝ≥0}
    {M : ℝ} (hp : IsLipB ρ C M p) {σ : ℝ} (hσ : 1 ≤ |σ|) (z₀ : ℂ) (g : Lp ℂ 2 (μD ρ)) :
    ‖∫ z, p z * bukhgeimPhase z₀ σ z * twistedDbarInv ρ z₀ σ g z ∂μD ρ‖ ≤
      decayConst ρ (M + 1) C * |σ| ^ (-(6 / 11 : ℝ)) * ‖g‖ := by
  have hp0 : 0 ≤ M := hp.nonneg
  set K : ℝ := decayConst ρ (M + 1) C with hKdef
  have hK0 : 0 ≤ K := decayConst_nonneg hρ.le (by linarith) C.2
  have hK : ∀ σ : ℝ, 1 ≤ |σ| → ∀ z₀ : ℂ,
      eLpNorm (cauchyT ρ (fun ζ => bukhgeimPhase z₀ σ ζ * p ζ)) 2 (μD ρ) ≤
        ENNReal.ofReal (K * |σ| ^ (-(6 / 11 : ℝ))) := fun σ hσ z₀ =>
    eLpNorm_cauchyT_phase_le_unif hρ hp hσ z₀
  set P : ℝ := M with hPdef
  have hP : ∀ z, ‖p z‖ ≤ P := hp.bound
  have hpc : Continuous p := hp.lipschitz.continuous
  set w : ℂ → ℂ := fun z => bukhgeimPhase z₀ σ z * p z with hw
  have hwm : Measurable w :=
    (measurable_bukhgeimPhase z₀ σ).mul hpc.measurable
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

/-- The pairing constant `Ka C₁ + Kb C₂ + Q C₁ C₂` of the class `(C, M)`:
`Ka = Kb = decayConst ρ (2M + 1) (2C)` (the class of `q = V₁ - V₂`), `C₁ = C₂ = remConst ρ C M`,
`Q = 2M`. -/
def pairConst (ρ : ℝ) (C : ℝ≥0) (M : ℝ) : ℝ :=
  decayConst ρ (M + M + 1) (C + C) * remConst ρ C M +
    decayConst ρ (M + M + 1) (C + C) * remConst ρ C M + (M + M) * remConst ρ C M * remConst ρ C M

theorem pairConst_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (C : ℝ≥0) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ pairConst ρ C M := by
  have h1 := remConst_nonneg hρ C hM
  have h2 := decayConst_nonneg hρ (by linarith : 0 ≤ M + M + 1) (C + C).2
  unfold pairConst
  exact add_nonneg (add_nonneg (mul_nonneg h2 h1) (mul_nonneg h2 h1))
    (mul_nonneg (mul_nonneg (by linarith) h1) h1)

/-- **The `o(1/τ)` remainder pairing with uniform constants.** With `T` the threshold of
`exists_norm_cgoOp_le_unif` for the bound `M`, for all `V₁, V₂` in the class `(C, M)`, every
`|τ| ≥ T`, every centre and all remainder solutions:
`|∫ (V₁ - V₂) u₁ u₂ - ∫ (V₁ - V₂) e^{2iτψ}| ≤ pairConst ρ C M · |τ|^{-12/11}`. -/
theorem pairing_sub_moment_le_unif (hρ : 0 < ρ) {C : ℝ≥0} {M : ℝ≥0} {T : ℝ} (hT1 : 1 ≤ T)
    (hT : ∀ τ : ℝ, T ≤ |τ| → ∀ z₀ : ℂ, ∀ V : ℂ → ℂ, ∀ (hV : Measurable V)
      (hVM : ∀ z, ‖V z‖ ≤ M), ‖cgoOp hV hVM ρ z₀ τ‖ ≤ 1 / 2)
    {V₁ V₂ : ℂ → ℂ} (h₁ : IsLipB ρ C M V₁) (h₂ : IsLipB ρ C M V₂)
    (hV₁ : Measurable V₁) (hM₁ : ∀ z, ‖V₁ z‖ ≤ M)
    (hW : Measurable (fun z => conj (V₂ z))) (hM₂ : ∀ z, ‖conj (V₂ z)‖ ≤ M)
    {τ : ℝ} (hτ : T ≤ |τ|) (z₀ : ℂ) (r₁ r₂ : Lp ℂ 2 (μD ρ))
    (hr₁ : r₁ = cgoOp hV₁ hM₁ ρ z₀ τ (oneLp ρ + r₁))
    (hr₂ : r₂ = cgoOp hW hM₂ ρ z₀ (-τ) (oneLp ρ + r₂)) :
    ‖∫ z, (V₁ z - V₂ z) * bukhgeimPhase z₀ τ z * ((1 + r₁ z) * (1 + conj (r₂ z))) ∂μD ρ -
      ∫ z, (V₁ z - V₂ z) * bukhgeimPhase z₀ τ z ∂μD ρ‖ ≤
        pairConst ρ C M * |τ| ^ (-(12 / 11 : ℝ)) := by
  set q : ℂ → ℂ := fun z => V₁ z - V₂ z with hq
  have hqB : IsLipB ρ (C + C) (M + M) q := h₁.sub h₂
  have hqc : IsLipc ρ q := hqB.isLipc
  set C₁ : ℝ := remConst ρ C M with hC₁def
  set C₂ : ℝ := remConst ρ C M with hC₂def
  set T₁ : ℝ := T with hT₁def
  set T₂ : ℝ := T with hT₂def
  have hT₁ : 1 ≤ T₁ := hT1
  have hR₁ := fun (τ : ℝ) (hτ : T₁ ≤ |τ|) (z₀ : ℂ) =>
    remainder_decay_unif hρ hT1 hT hV₁ hM₁ h₁ hτ z₀
  have hR₂ := fun (τ : ℝ) (hτ : T₂ ≤ |τ|) (z₀ : ℂ) =>
    remainder_decay_unif hρ hT1 hT hW hM₂ h₂.conj hτ z₀
  set Ka : ℝ := decayConst ρ (M + M + 1) (C + C) with hKadef
  set Kb : ℝ := decayConst ρ (M + M + 1) (C + C) with hKbdef
  have hKa : ∀ σ : ℝ, 1 ≤ |σ| → ∀ z₀ : ℂ, ∀ g : Lp ℂ 2 (μD ρ),
      ‖∫ z, q z * bukhgeimPhase z₀ σ z * twistedDbarInv ρ z₀ σ g z ∂μD ρ‖ ≤
        Ka * |σ| ^ (-(6 / 11 : ℝ)) * ‖g‖ := fun σ hσ z₀ g =>
    norm_integral_phase_mul_twistedDbarInv_le_unif hρ hqB hσ z₀ g
  have hKb : ∀ σ : ℝ, 1 ≤ |σ| → ∀ z₀ : ℂ, ∀ g : Lp ℂ 2 (μD ρ),
      ‖∫ z, conj (q z) * bukhgeimPhase z₀ σ z * twistedDbarInv ρ z₀ σ g z ∂μD ρ‖ ≤
        Kb * |σ| ^ (-(6 / 11 : ℝ)) * ‖g‖ := fun σ hσ z₀ g =>
    norm_integral_phase_mul_twistedDbarInv_le_unif hρ hqB.conj hσ z₀ g
  have hC₁ : 0 ≤ C₁ := remConst_nonneg hρ.le C M.2
  have hC₂ : 0 ≤ C₂ := remConst_nonneg hρ.le C M.2
  have hKa0 : 0 ≤ Ka := decayConst_nonneg hρ.le (by positivity) (C + C).2
  have hKb0 : 0 ≤ Kb := decayConst_nonneg hρ.le (by positivity) (C + C).2
  set Q : ℝ := M + M with hQdef
  have hQ : ∀ z, ‖q z‖ ≤ Q := hqB.bound
  have hQ0 : 0 ≤ Q := by positivity
  have hτ₁ : T₁ ≤ |τ| := hτ
  have hτ₂ : T₂ ≤ |-τ| := by rw [abs_neg]; exact hτ
  suffices H : ‖∫ z, q z * bukhgeimPhase z₀ τ z * ((1 + r₁ z) * (1 + conj (r₂ z))) ∂μD ρ -
      ∫ z, q z * bukhgeimPhase z₀ τ z ∂μD ρ‖ ≤
        (Ka * C₁ + Kb * C₂ + Q * C₁ * C₂) * |τ| ^ (-(12 / 11 : ℝ)) by
    exact H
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


/-- **Rung R4 with uniform constants.** For the class `(C, M)` there are `D = pairConst ρ C M`,
`K = 64 π ρ³ (2C)² / √(2/π)` and a threshold `T` (depending on `ρ, M` only) such that for all
`V₁, V₂` in the class, every `τ ≥ T` and every `η`: if at every centre `z₀ ∈ [-ρ, ρ]²` some
pair of Bukhgeim CGO solutions has `|∫ (V₁ - V₂) u₁ u₂| ≤ η`, then
`‖V₁ - V₂‖²_{L²} ≤ 8 ρ² ((2τ/π)(η + D τ^{-12/11}))² + K / √τ`. -/
theorem exists_integral_norm_sq_le_of_pairing_unif {ρ : ℝ} (hρ : 0 < ρ) (C : ℝ≥0) (M : ℝ≥0) :
    ∃ T : ℝ, 1 ≤ T ∧ (∀ τ : ℝ, T ≤ |τ| → ∀ z₀ : ℂ, ∀ V : ℂ → ℂ, ∀ (hV : Measurable V)
      (hVM : ∀ z, ‖V z‖ ≤ M), ‖cgoOp hV hVM ρ z₀ τ‖ ≤ 1 / 2) ∧
    ∀ V₁ V₂ : ℂ → ℂ, IsLipB ρ C M V₁ → IsLipB ρ C M V₂ →
      ∀ (hV₁ : Measurable V₁) (hM₁ : ∀ z, ‖V₁ z‖ ≤ M)
        (hW : Measurable (fun z => conj (V₂ z))) (hM₂ : ∀ z, ‖conj (V₂ z)‖ ≤ M),
      ∀ τ : ℝ, T ≤ τ → ∀ η : ℝ,
      (∀ z₀ : ℂ, |z₀.re| ≤ ρ → |z₀.im| ≤ ρ → ∃ r₁ r₂ : Lp ℂ 2 (μD ρ),
        r₁ = cgoOp hV₁ hM₁ ρ z₀ τ (oneLp ρ + r₁) ∧
        r₂ = cgoOp hW hM₂ ρ z₀ (-τ) (oneLp ρ + r₂) ∧
        ‖∫ z, (V₁ z - V₂ z) * bukhgeimPhase z₀ τ z * ((1 + r₁ z) * (1 + conj (r₂ z))) ∂μD ρ‖
          ≤ η) →
      ∫ z, ‖V₁ z - V₂ z‖ ^ 2 ≤
        8 * ρ ^ 2 * (2 * τ / π * (η + pairConst ρ C M * τ ^ (-(12 / 11 : ℝ)))) ^ 2 +
          64 * π * ρ ^ 3 * ((C + C : ℝ≥0) : ℝ) ^ 2 / √(2 / π) / √τ := by
  obtain ⟨T, hT1, hT⟩ := exists_norm_cgoOp_le_unif hρ M
  refine ⟨T, hT1, hT, fun V₁ V₂ h₁ h₂ hV₁ hM₁ hW hM₂ τ hτ η hη => ?_⟩
  set D : ℝ := pairConst ρ C M with hDdef
  have hqB : IsLipB ρ (C + C) (M + M) (fun z => V₁ z - V₂ z) := h₁.sub h₂
  have hτ0 : 0 < τ := lt_of_lt_of_le one_pos (hT1.trans hτ)
  have hτa : T ≤ |τ| := by rw [abs_of_pos hτ0]; exact hτ
  have key := integral_norm_sq_le_of_phase_moment_le hqB.lipschitz hρ.le hqB.tsupport_subset hτ0
    (ε := 2 * τ / π * (η + D * τ ^ (-(12 / 11 : ℝ)))) fun z₀ h1 h2 => by
      obtain ⟨r₁, r₂, hr₁, hr₂, hpair⟩ := hη z₀ h1 h2
      have hd := pairing_sub_moment_le_unif hρ hT1 hT h₁ h₂ hV₁ hM₁ hW hM₂ hτa z₀ r₁ r₂ hr₁ hr₂
      rw [abs_of_pos hτ0] at hd
      set m := ∫ z, (V₁ z - V₂ z) * bukhgeimPhase z₀ τ z ∂μD ρ with hm
      set pr := ∫ z, (V₁ z - V₂ z) * bukhgeimPhase z₀ τ z * ((1 + r₁ z) * (1 + conj (r₂ z)))
        ∂μD ρ with hpr
      have hm' : ‖m‖ ≤ η + D * τ ^ (-(12 / 11 : ℝ)) := by
        have : ‖m‖ ≤ ‖pr‖ + ‖pr - m‖ := by
          calc ‖m‖ = ‖pr - (pr - m)‖ := by rw [sub_sub_cancel]
            _ ≤ _ := norm_sub_le _ _
        linarith
      have hzero : ∀ z ∉ disc ρ, (V₁ z - V₂ z) * bukhgeimPhase z₀ τ z = 0 := by
        intro z hz
        rw [image_eq_zero_of_notMem_tsupport (f := fun z => V₁ z - V₂ z)
          fun h => hz (hqB.tsupport_subset h), zero_mul]
      rw [hm, integral_disc_eq_integral hzero] at hm'
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hm' (by positivity)
  refine key.trans (le_of_eq ?_)
  rw [show 2 * τ / π = 2 / π * τ by ring, Real.sqrt_mul (by positivity), div_div]

end Pairing

end MathlibExt.Analysis.Scattering.BukhgeimUniformConstants2D
