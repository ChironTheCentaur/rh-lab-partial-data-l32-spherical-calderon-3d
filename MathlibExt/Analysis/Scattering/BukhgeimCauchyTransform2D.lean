/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import MathlibExt.Analysis.BeurlingAhlforsFormulas
public import MathlibExt.Analysis.Scattering.BukhgeimCGOResolvent2D

/-!
# Bukhgeim CGO: Concrete Cauchy Transforms on a Disc (DT closure link 5, rung 2b, part 1)

On the disc `D_ρ = {|z| < ρ} ⊂ ℂ` with Lebesgue measure, this file builds the operators of
Bukhgeim's CGO construction on `L²(D_ρ)` and feeds them to the abstract remainder theorem of
rung 2a (`BukhgeimCGOResolvent2D.bukhgeim_remainder_tendsto_zero`):

* `schurOp`, `norm_schurOp_le`: integral operators whose kernel has row and column `L¹` bounds
  `C` (Schur test) are bounded on `L²(μ)` with norm `≤ C`.
* `isCompactOperator_schurOp`: a Schur kernel that is, for every `n`, a square-integrable kernel
  plus a Schur kernel of constant `≤ 1/(n+1)` gives a compact operator (Hilbert–Schmidt
  approximation; the Hilbert–Schmidt section is adapted from the Z4 file
  `LippmannSchwingerFredholmResonances3DND`, atlas-lean #723).
* `lintegral_ball_inv_dist`: `∫_{B(z,R)} |ζ - z|⁻¹ dζ = 2πR`.
* `dbarInv`, `dInv`: the Cauchy transforms `∂̄⁻¹ f (z) = (1/π) ∫_{D_ρ} f(ζ)/(z - ζ) dζ` and
  `∂⁻¹ f (z) = (1/π) ∫_{D_ρ} f(ζ)/(z̄ - ζ̄) dζ`, with the kernel bound `‖·‖ ≤ 4ρ`
  (`norm_dbarInv_le`, `norm_dInv_le`) and compactness (`isCompactOperator_dInv`,
  `isCompactOperator_dbarInv`): the truncation `k · 1{|z-ζ| ≥ ε}` is Hilbert–Schmidt and the
  remainder has Schur constant `2ε`.
* `twistedDbarInv`: `A_τ f = ∂̄⁻¹(e^{-2iτψ} f)`, `ψ(ζ) = Im (ζ - z₀)²`; `‖A_τ‖ ≤ 4ρ`
  (`norm_twistedDbarInv_le`) and `A_τ y → 0` in `L²(D_ρ)` for every `y`
  (`tendsto_twistedDbarInv_apply`: chirp Riemann–Lebesgue pointwise, dominated convergence with
  the Schur majorant).
* `mulOp`, `potentialOp`: bounded multipliers, `B_τ = -(1/4) e^{2iτψ} V`.
* `bukhgeim_cgo_remainder`: for bounded measurable `V`, the Bukhgeim remainder equation
  `r = ∂̄⁻¹[e^{-2iτψ} ∂⁻¹(-(1/4) e^{2iτψ} V (f + r))]` is uniquely solvable for large `τ` and
  `‖r_τ‖ → 0` in `L²(D_ρ)`.

Not here: the identities `∂̄ ∂̄⁻¹ f = f`, `∂ ∂⁻¹ f = f` (Cauchy–Pompeiu) and the PDE
`(Δ + V) e^{τ(z - z₀)²}(1 + r) = 0` (rung 2b, part 2); the `o(1/τ)` remainder pairing (rung 3).

## References

* A. L. Bukhgeim, *Recovering a potential from Cauchy data in the two-dimensional case*,
  J. Inverse Ill-Posed Probl. 16 (2008), 19-33.
* I. Schur, *Bemerkungen zur Theorie der beschränkten Bilinearformen*, J. Reine Angew. Math. 140
  (1911), 1-28.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Real
open scoped ENNReal NNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D (chirp norm_chirp)
open MathlibExt.Analysis.Scattering.BukhgeimCGOResolvent2D
  (tendsto_integral_mul_chirp bukhgeim_remainder_tendsto_zero)


namespace MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D
section Schur
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

def kernelApply (μ : Measure α) (k : α × α → ℂ) (f : α → ℂ) (x : α) : ℂ :=
  ∫ y, k (x, y) * f y ∂μ

structure IsSchurKernel (μ : Measure α) (k : α × α → ℂ) (C : ℝ≥0) : Prop where
  aesm : AEStronglyMeasurable k (μ.prod μ)
  row : ∀ᵐ x ∂μ, ∫⁻ y, ‖k (x, y)‖ₑ ∂μ ≤ C
  col : ∀ᵐ y ∂μ, ∫⁻ x, ‖k (x, y)‖ₑ ∂μ ≤ C

theorem sq_lintegral_mul_le {K F : α → ℝ≥0∞} (hK : AEMeasurable K μ) (hF : AEMeasurable F μ) :
    (∫⁻ y, K y * F y ∂μ) ^ 2 ≤ (∫⁻ y, K y ∂μ) * ∫⁻ y, K y * F y ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun y => K y ^ (1 / 2 : ℝ)) (g := fun y => K y ^ (1 / 2 : ℝ) * F y)
    (hK.pow_const _) ((hK.pow_const _).mul hF)
  have e1 : ∀ y, K y ^ (1 / 2 : ℝ) * (K y ^ (1 / 2 : ℝ) * F y) = K y * F y := by
    intro y
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have e2 : ∀ y, (K y ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = K y := by
    intro y; rw [← ENNReal.rpow_mul]; norm_num
  have e3 : ∀ y, (K y ^ (1 / 2 : ℝ) * F y) ^ (2 : ℝ) = K y * F y ^ 2 := by
    intro y
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e2, ENNReal.rpow_two]
  simp only [Pi.mul_apply, e1, e2, e3] at h
  calc (∫⁻ y, K y * F y ∂μ) ^ 2
      ≤ ((∫⁻ y, K y ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ y, K y * F y ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (zero_le) h 2
    _ = _ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

/-- Schur's test, `ℓ²` form of the dominating function. -/
theorem lintegral_sq_le_of_isSchurKernel [SFinite μ] {k : α × α → ℂ} {C : ℝ≥0}
    (hk : IsSchurKernel μ k C) {f : α → ℂ} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, (∫⁻ y, ‖k (x, y)‖ₑ * ‖f y‖ₑ ∂μ) ^ 2 ∂μ ≤ (C : ℝ≥0∞) ^ 2 * ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ := by
  have hkm : AEMeasurable (fun p : α × α => ‖k p‖ₑ) (μ.prod μ) := hk.aesm.aemeasurable.eNorm
  have hfm : AEMeasurable (fun p : α × α => ‖f p.2‖ₑ ^ 2) (μ.prod μ) :=
    (hf.aemeasurable.eNorm.pow_const 2).comp_snd
  calc ∫⁻ x, (∫⁻ y, ‖k (x, y)‖ₑ * ‖f y‖ₑ ∂μ) ^ 2 ∂μ
      ≤ ∫⁻ x, (C : ℝ≥0∞) * ∫⁻ y, ‖k (x, y)‖ₑ * ‖f y‖ₑ ^ 2 ∂μ ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hk.row, hk.aesm.prodMk_left] with x hx hkx
        refine (sq_lintegral_mul_le hkx.aemeasurable.eNorm hf.aemeasurable.eNorm).trans ?_
        gcongr
    _ = (C : ℝ≥0∞) * ∫⁻ y, ‖f y‖ₑ ^ 2 * ∫⁻ x, ‖k (x, y)‖ₑ ∂μ ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        congr 1
        rw [lintegral_lintegral_swap (hkm.mul hfm)]
        refine lintegral_congr_ae ?_
        filter_upwards [hk.aesm.prodMk_right] with y hy
        rw [← lintegral_const_mul'' _ hy.aemeasurable.eNorm]
        congr 1; ext x; ring
    _ ≤ (C : ℝ≥0∞) * ∫⁻ y, ‖f y‖ₑ ^ 2 * C ∂μ := by
        gcongr (C : ℝ≥0∞) * ?_
        refine lintegral_mono_ae ?_
        filter_upwards [hk.col] with y hy
        gcongr
    _ = _ := by
        rw [lintegral_mul_const' _ _ ENNReal.coe_ne_top]; ring


theorem eLpNorm_two_sq_eq {β : Type*} [MeasurableSpace β] {ν : Measure β} {f : β → ℂ}
    (hf : AEStronglyMeasurable f ν) : eLpNorm f 2 ν ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) two_ne_zero hf
  have e : ((2 : ℝ≥0) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  simp only [e, ENNReal.rpow_natCast] at h
  exact h

theorem enorm_kernelApply_le (k : α × α → ℂ) (f : α → ℂ) (x : α) :
    ‖kernelApply μ k f x‖ₑ ≤ ∫⁻ y, ‖k (x, y)‖ₑ * ‖f y‖ₑ ∂μ := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
  simp only [eNorm_mul]

variable [SFinite μ] {k : α × α → ℂ} {C : ℝ≥0}

theorem lintegral_sq_lt_top_of_isSchurKernel (hk : IsSchurKernel μ k C) {f : α → ℂ}
    (hf : MemLp f 2 μ) : ∫⁻ x, (∫⁻ y, ‖k (x, y)‖ₑ * ‖f y‖ₑ ∂μ) ^ 2 ∂μ < ∞ := by
  refine (lintegral_sq_le_of_isSchurKernel hk hf.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top (by simp) ?_)
  rw [← eLpNorm_two_sq_eq hf.aestronglyMeasurable]
  exact ENNReal.pow_lt_top hf.eLpNorm_lt_top

theorem ae_integrable_section_of_isSchurKernel (hk : IsSchurKernel μ k C) {f : α → ℂ}
    (hf : MemLp f 2 μ) : ∀ᵐ x ∂μ, Integrable (fun y => k (x, y) * f y) μ := by
  have hm : AEMeasurable (fun x => (∫⁻ y, ‖k (x, y)‖ₑ * ‖f y‖ₑ ∂μ) ^ 2) μ :=
    ((hk.aesm.aemeasurable.eNorm.mul
      hf.aestronglyMeasurable.aemeasurable.eNorm.comp_snd).lintegral_prod_right'
      ).pow_const 2
  filter_upwards [ae_lt_top' hm (lintegral_sq_lt_top_of_isSchurKernel hk hf).ne,
    hk.aesm.prodMk_left] with x hx hkx
  refine ⟨hkx.mul hf.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  simp only [eNorm_mul]
  by_contra hc
  rw [not_lt, top_le_iff] at hc
  rw [hc] at hx
  simp at hx

theorem memLp_kernelApply_of_isSchurKernel (hk : IsSchurKernel μ k C) {f : α → ℂ}
    (hf : MemLp f 2 μ) : MemLp (kernelApply μ k f) 2 μ ∧
      eLpNorm (kernelApply μ k f) 2 μ ≤ C * eLpNorm f 2 μ := by
  have hmeas : AEStronglyMeasurable (kernelApply μ k f) μ :=
    (hk.aesm.mul (hf.aestronglyMeasurable.comp_snd (μ := μ))).integral_prod_right'
  have hsq : eLpNorm (kernelApply μ k f) 2 μ ^ 2 ≤ (C * eLpNorm f 2 μ) ^ 2 := by
    rw [eLpNorm_two_sq_eq hmeas, mul_pow, eLpNorm_two_sq_eq hf.aestronglyMeasurable]
    refine le_trans ?_ (lintegral_sq_le_of_isSchurKernel hk hf.aestronglyMeasurable)
    refine lintegral_mono fun x => ?_
    gcongr
    exact enorm_kernelApply_le k f x
  have hle : eLpNorm (kernelApply μ k f) 2 μ ≤ C * eLpNorm f 2 μ :=
    (ENNReal.pow_le_pow_left_iff two_ne_zero).1 hsq
  exact ⟨hle.trans_lt (ENNReal.mul_lt_top (by simp) hf.eLpNorm_lt_top), hle⟩

omit [SFinite μ] in
theorem kernelApply_congr_right {k : α × α → ℂ} {f g : α → ℂ} (h : f =ᵐ[μ] g) (x : α) :
    kernelApply μ k f x = kernelApply μ k g x := by
  unfold kernelApply
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

/-- The Schur integral operator applied on `L²`. -/
def schurApply (hk : IsSchurKernel μ k C) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (memLp_kernelApply_of_isSchurKernel hk (Lp.memLp f)).1.toLp _

theorem schurApply_ae_eq (hk : IsSchurKernel μ k C) (f : Lp ℂ 2 μ) :
    schurApply hk f =ᵐ[μ] kernelApply μ k f :=
  (memLp_kernelApply_of_isSchurKernel hk (Lp.memLp f)).1.coeFn_toLp

theorem norm_schurApply_le (hk : IsSchurKernel μ k C) (f : Lp ℂ 2 μ) :
    ‖schurApply hk f‖ ≤ C * ‖f‖ := by
  have h := (memLp_kernelApply_of_isSchurKernel hk (Lp.memLp f)).2
  rw [schurApply, Lp.norm_toLp, Lp.norm_def f, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (Lp.eLpNorm_ne_top f)) h

theorem schurApply_add (hk : IsSchurKernel μ k C) (f g : Lp ℂ 2 μ) :
    schurApply hk (f + g) = schurApply hk f + schurApply hk g := by
  apply Lp.ext
  filter_upwards [schurApply_ae_eq hk (f + g), Lp.coeFn_add (schurApply hk f) (schurApply hk g),
    schurApply_ae_eq hk f, schurApply_ae_eq hk g,
    ae_integrable_section_of_isSchurKernel hk (Lp.memLp f),
    ae_integrable_section_of_isSchurKernel hk (Lp.memLp g)] with x h1 h2 h3 h4 hif hig
  rw [h1, h2, Pi.add_apply, h3, h4, kernelApply_congr_right (Lp.coeFn_add f g)]
  unfold kernelApply
  simp only [Pi.add_apply, mul_add]
  exact integral_add hif hig

theorem schurApply_smul (hk : IsSchurKernel μ k C) (c : ℂ) (f : Lp ℂ 2 μ) :
    schurApply hk (c • f) = c • schurApply hk f := by
  apply Lp.ext
  filter_upwards [schurApply_ae_eq hk (c • f), Lp.coeFn_smul c (schurApply hk f),
    schurApply_ae_eq hk f] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, kernelApply_congr_right (Lp.coeFn_smul c f)]
  unfold kernelApply
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1; ext y; ring

/-- **Schur integral operator** `f ↦ ∫ k(·, y) f(y) dμ(y)` on `L²(μ)`, `‖schurOp hk‖ ≤ C`. -/
def schurOp (hk : IsSchurKernel μ k C) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous ⟨⟨schurApply hk, schurApply_add hk⟩, schurApply_smul hk⟩ C
    (norm_schurApply_le hk)

theorem schurOp_ae_eq (hk : IsSchurKernel μ k C) (f : Lp ℂ 2 μ) :
    schurOp hk f =ᵐ[μ] kernelApply μ k f :=
  schurApply_ae_eq hk f

theorem norm_schurOp_le (hk : IsSchurKernel μ k C) : ‖schurOp hk‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ C.2 (norm_schurApply_le hk)

theorem kernelApply_ae_congr_left {k k' : α × α → ℂ} (h : k =ᵐ[μ.prod μ] k') (f : α → ℂ) :
    ∀ᵐ x ∂μ, kernelApply μ k f x = kernelApply μ k' f x := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
  unfold kernelApply
  refine integral_congr_ae ?_
  filter_upwards [hx] with y hy
  rw [hy]

/-- Schur operators are additive in the kernel. -/
theorem schurOp_add_kernel {k₁ k₂ : α × α → ℂ} {C₁ C₂ C₃ : ℝ≥0} (h₁ : IsSchurKernel μ k₁ C₁)
    (h₂ : IsSchurKernel μ k₂ C₂) (h₃ : IsSchurKernel μ (k₁ + k₂) C₃) :
    schurOp h₃ = schurOp h₁ + schurOp h₂ := by
  ext1 f
  apply Lp.ext
  filter_upwards [schurOp_ae_eq h₃ f, Lp.coeFn_add (schurOp h₁ f) (schurOp h₂ f),
    schurOp_ae_eq h₁ f, schurOp_ae_eq h₂ f,
    ae_integrable_section_of_isSchurKernel h₁ (Lp.memLp f),
    ae_integrable_section_of_isSchurKernel h₂ (Lp.memLp f)] with x e1 e2 e3 e4 i1 i2
  rw [add_apply, e1, e2, Pi.add_apply, e3, e4]
  unfold kernelApply
  simp only [Pi.add_apply, add_mul]
  exact integral_add i1 i2

end Schur

/-! HS (adapted from Z4) -/

section HSCompact
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem isCompactOperator_smulRight_innerSL (v w : E) :
    IsCompactOperator ((innerSL ℂ v).smulRight w) := by
  have h1 : IsCompactOperator (innerSL ℂ v) := isCompactOperator_of_locallyCompactSpace_dom _
  have h2 : (innerSL ℂ v).smulRight w = ((1 : ℂ →L[ℂ] ℂ).smulRight w).comp (innerSL ℂ v) := by
    ext x; simp
  rw [h2, ContinuousLinearMap.coe_comp]
  exact h1.clm_comp _

theorem isCompactOperator_finset_sum {ι : Type*} (s : Finset ι) (F : ι → E →L[ℂ] E)
    (h : ∀ i, IsCompactOperator (F i)) :
    IsCompactOperator (⇑(∑ i ∈ s, F i : E →L[ℂ] E)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isCompactOperator_zero : IsCompactOperator (0 : E → E))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, FunLike.coe_add]
    exact (h a).add ih

theorem isCompactOperator_of_sum_sq_le [CompleteSpace E] {ι : Type*} (b : HilbertBasis ι ℂ E)
    (T : E →L[ℂ] E)
    {C : ℝ} (hC : ∀ s : Finset ι, ∑ i ∈ s, ‖T (b i)‖ ^ 2 ≤ C) : IsCompactOperator T := by
  classical
  have hnn : ∀ i, 0 ≤ ‖T (b i)‖ ^ 2 := fun i => sq_nonneg _
  have hsum : Summable (fun i => ‖T (b i)‖ ^ 2) := summable_of_sum_le hnn hC
  set S := ∑' i, ‖T (b i)‖ ^ 2 with hSdef
  let A : Finset ι → E →L[ℂ] E := fun s => ∑ i ∈ s, (innerSL ℂ (b i)).smulRight (T (b i))
  have hA : ∀ s x, A s x = ∑ i ∈ s, (inner ℂ (b i) x) • T (b i) := by
    intro s x
    simp [A]
  have hfin : ∀ (u : Finset ι) (x : E), ‖∑ i ∈ u, inner ℂ (b i) x • T (b i)‖ ≤
      ‖x‖ * Real.sqrt (∑ i ∈ u, ‖T (b i)‖ ^ 2) := by
    intro u x
    calc _ ≤ ∑ i ∈ u, ‖inner ℂ (b i) x‖ * ‖T (b i)‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          simp [norm_smul]
      _ ≤ Real.sqrt (∑ i ∈ u, ‖inner ℂ (b i) x‖ ^ 2) * Real.sqrt (∑ i ∈ u, ‖T (b i)‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ ‖x‖ * Real.sqrt (∑ i ∈ u, ‖T (b i)‖ ^ 2) := by
          gcongr
          calc Real.sqrt _ ≤ Real.sqrt (‖x‖ ^ 2) :=
                Real.sqrt_le_sqrt (Orthonormal.sum_inner_products_le x b.orthonormal)
            _ = ‖x‖ := Real.sqrt_sq (norm_nonneg _)
  have htail : ∀ s x, ‖T x - A s x‖ ≤ ‖x‖ * Real.sqrt (S - ∑ i ∈ s, ‖T (b i)‖ ^ 2) := by
    intro s x
    have hT : HasSum (fun i => inner ℂ (b i) x • T (b i)) (T x) := by
      have := (b.hasSum_repr x).mapL T
      simpa [b.repr_apply_apply, map_smul] using this
    have hlim : Tendsto (fun t : Finset ι => ∑ i ∈ t, inner ℂ (b i) x • T (b i) - A s x) atTop
        (𝓝 (T x - A s x)) :=
      (show Tendsto (fun t : Finset ι => ∑ i ∈ t, inner ℂ (b i) x • T (b i)) atTop (𝓝 (T x))
        from hT).sub_const _
    refine le_of_tendsto hlim.norm ?_
    filter_upwards [eventually_ge_atTop s] with t hst
    rw [hA, ← Finset.sum_sdiff hst, add_sub_cancel_right]
    refine (hfin _ x).trans ?_
    gcongr
    have h1 : ∑ i ∈ t \ s, ‖T (b i)‖ ^ 2 + ∑ i ∈ s, ‖T (b i)‖ ^ 2 =
        ∑ i ∈ t, ‖T (b i)‖ ^ 2 := Finset.sum_sdiff hst
    have h2 : ∑ i ∈ t, ‖T (b i)‖ ^ 2 ≤ S := hsum.sum_le_tsum t (fun i _ => hnn i)
    linarith
  have hS : Tendsto (fun s : Finset ι => Real.sqrt (S - ∑ i ∈ s, ‖T (b i)‖ ^ 2)) atTop
      (𝓝 0) := by
    have h := ((show Tendsto (fun s : Finset ι => ∑ i ∈ s, ‖T (b i)‖ ^ 2) atTop (𝓝 S)
      from hsum.hasSum).const_sub S).sqrt
    simpa using h
  have hconv : Tendsto A atTop (𝓝 T) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) hS
    rw [norm_sub_rev]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (fun x => ?_)
    rw [mul_comm, FunLike.coe_sub, Pi.sub_apply]
    exact htail s x
  refine isCompactOperator_of_tendsto hconv (Eventually.of_forall fun s => ?_)
  exact isCompactOperator_finset_sum (E := E) s
    (fun i => (innerSL ℂ (b i)).smulRight (T (b i)))
    fun i => isCompactOperator_smulRight_innerSL _ _
end HSCompact

section HS
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem eLpNorm_two_rpow_eq {β : Type*} [MeasurableSpace β] {ν : Measure β} {f : β → ℂ}
    (hf : AEStronglyMeasurable f ν) :
    eLpNorm f 2 ν ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂ν := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) two_ne_zero hf
  simpa using h

theorem lintegral_eNorm_mul_le_sqrt (g f : α → ℂ)
    (hg : AEStronglyMeasurable g μ) (hf : AEStronglyMeasurable f μ) :
    ∫⁻ y, ‖g y‖ₑ * ‖f y‖ₑ ∂μ ≤
      (∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) * (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
  ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hg.aemeasurable.eNorm hf.aemeasurable.eNorm

theorem eNorm_kernelApply_sq_le (k : α × α → ℂ) (f : α → ℂ) (x : α)
    (hk : AEStronglyMeasurable (fun y => k (x, y)) μ) (hf : AEStronglyMeasurable f μ) :
    ‖kernelApply μ k f x‖ₑ ^ (2 : ℝ) ≤
      (∫⁻ y, ‖k (x, y)‖ₑ ^ (2 : ℝ) ∂μ) * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂μ := by
  have h1 : ‖kernelApply μ k f x‖ₑ ≤ ∫⁻ y, ‖k (x, y)‖ₑ * ‖f y‖ₑ ∂μ := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
    simp only [eNorm_mul]
  have h3 := h1.trans (lintegral_eNorm_mul_le_sqrt _ f hk hf)
  calc ‖kernelApply μ k f x‖ₑ ^ (2 : ℝ)
      ≤ ((∫⁻ y, ‖k (x, y)‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
          (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow h3 (by norm_num)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num

theorem lintegral_prod_eNorm_sq [SFinite μ] {k : α × α → ℂ}
    (hk : AEStronglyMeasurable k (μ.prod μ)) :
    ∫⁻ x, ∫⁻ y, ‖k (x, y)‖ₑ ^ (2 : ℝ) ∂μ ∂μ = eLpNorm k 2 (μ.prod μ) ^ (2 : ℝ) := by
  rw [eLpNorm_two_rpow_eq hk, lintegral_prod _ (hk.aemeasurable.eNorm.pow_const _)]

theorem ae_lintegral_section_lt_top [SFinite μ] {k : α × α → ℂ} (hk : MemLp k 2 (μ.prod μ)) :
    ∀ᵐ x ∂μ, ∫⁻ y, ‖k (x, y)‖ₑ ^ (2 : ℝ) ∂μ < ∞ := by
  have hmeas : AEMeasurable (fun p => ‖k p‖ₑ ^ (2 : ℝ)) (μ.prod μ) :=
    hk.aestronglyMeasurable.aemeasurable.eNorm.pow_const _
  have htot : ∫⁻ x, ∫⁻ y, ‖k (x, y)‖ₑ ^ (2 : ℝ) ∂μ ∂μ < ∞ := by
    rw [lintegral_prod_eNorm_sq hk.aestronglyMeasurable]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hk.eLpNorm_ne_top
  exact ae_lt_top' hmeas.lintegral_prod_right' htot.ne

theorem ae_integrable_section [SFinite μ] {k : α × α → ℂ} (hk : MemLp k 2 (μ.prod μ))
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    ∀ᵐ x ∂μ, Integrable (fun y => k (x, y) * f y) μ := by
  filter_upwards [ae_lintegral_section_lt_top hk, hk.aestronglyMeasurable.prodMk_left] with x hx hkx
  refine ⟨hkx.mul hf.aestronglyMeasurable, ?_⟩
  have hF : ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂μ < ∞ := by
    rw [← eLpNorm_two_rpow_eq hf.aestronglyMeasurable]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf.eLpNorm_ne_top
  have h := lintegral_eNorm_mul_le_sqrt _ f hkx hf.aestronglyMeasurable
  unfold HasFiniteIntegral
  simp only [eNorm_mul]
  refine lt_of_le_of_lt h (ENNReal.mul_lt_top ?_ ?_)
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hx.ne
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hF.ne

theorem memLp_kernelApply [SFinite μ] {k : α × α → ℂ} (hk : MemLp k 2 (μ.prod μ))
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    MemLp (kernelApply μ k f) 2 μ ∧
      eLpNorm (kernelApply μ k f) 2 μ ≤ eLpNorm k 2 (μ.prod μ) * eLpNorm f 2 μ := by
  have hmeas : AEStronglyMeasurable (kernelApply μ k f) μ :=
    (hk.aestronglyMeasurable.mul (hf.aestronglyMeasurable.comp_snd (μ := μ))).integral_prod_right'
  have hsq : eLpNorm (kernelApply μ k f) 2 μ ^ (2 : ℝ) ≤
      (eLpNorm k 2 (μ.prod μ) * eLpNorm f 2 μ) ^ (2 : ℝ) := by
    rw [eLpNorm_two_rpow_eq hmeas, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← lintegral_prod_eNorm_sq hk.aestronglyMeasurable,
      eLpNorm_two_rpow_eq hf.aestronglyMeasurable,
      ← lintegral_mul_const' _ _ ?_]
    · refine lintegral_mono_ae ?_
      filter_upwards [hk.aestronglyMeasurable.prodMk_left] with x hkx
      exact eNorm_kernelApply_sq_le k f x hkx hf.aestronglyMeasurable
    · rw [← eLpNorm_two_rpow_eq hf.aestronglyMeasurable]
      exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf.eLpNorm_ne_top).ne
  have hle : eLpNorm (kernelApply μ k f) 2 μ ≤ eLpNorm k 2 (μ.prod μ) * eLpNorm f 2 μ :=
    (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp hsq
  exact ⟨hle.trans_lt (ENNReal.mul_lt_top hk.eLpNorm_lt_top hf.eLpNorm_lt_top), hle⟩


variable [SFinite μ]

/-- The Hilbert–Schmidt integral operator applied on `L²`. -/
def hsApply (k : Lp ℂ 2 (μ.prod μ)) (f : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (memLp_kernelApply (Lp.memLp k) (Lp.memLp f)).1.toLp _

theorem hsApply_ae_eq (k : Lp ℂ 2 (μ.prod μ)) (f : Lp ℂ 2 μ) :
    hsApply k f =ᵐ[μ] kernelApply μ k f :=
  (memLp_kernelApply (Lp.memLp k) (Lp.memLp f)).1.coeFn_toLp

theorem norm_hsApply_le (k : Lp ℂ 2 (μ.prod μ)) (f : Lp ℂ 2 μ) :
    ‖hsApply k f‖ ≤ ‖k‖ * ‖f‖ := by
  have h := (memLp_kernelApply (Lp.memLp k) (Lp.memLp f)).2
  rw [hsApply, Lp.norm_toLp, Lp.norm_def k, Lp.norm_def f, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top k) (Lp.eLpNorm_ne_top f)) h

theorem hsApply_add_right (k : Lp ℂ 2 (μ.prod μ)) (f g : Lp ℂ 2 μ) :
    hsApply k (f + g) = hsApply k f + hsApply k g := by
  apply Lp.ext
  filter_upwards [hsApply_ae_eq k (f + g), Lp.coeFn_add (hsApply k f) (hsApply k g),
    hsApply_ae_eq k f, hsApply_ae_eq k g, ae_integrable_section (Lp.memLp k) (Lp.memLp f),
    ae_integrable_section (Lp.memLp k) (Lp.memLp g)] with x h1 h2 h3 h4 hif hig
  rw [h1, h2, Pi.add_apply, h3, h4, kernelApply_congr_right (Lp.coeFn_add f g)]
  unfold kernelApply
  simp only [Pi.add_apply, mul_add]
  exact integral_add hif hig

theorem hsApply_smul_right (k : Lp ℂ 2 (μ.prod μ)) (c : ℂ) (f : Lp ℂ 2 μ) :
    hsApply k (c • f) = c • hsApply k f := by
  apply Lp.ext
  filter_upwards [hsApply_ae_eq k (c • f), Lp.coeFn_smul c (hsApply k f),
    hsApply_ae_eq k f] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3, kernelApply_congr_right (Lp.coeFn_smul c f)]
  unfold kernelApply
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1
  ext y
  ring

theorem hsApply_add_left (k k' : Lp ℂ 2 (μ.prod μ)) (f : Lp ℂ 2 μ) :
    hsApply (k + k') f = hsApply k f + hsApply k' f := by
  apply Lp.ext
  filter_upwards [hsApply_ae_eq (k + k') f, Lp.coeFn_add (hsApply k f) (hsApply k' f),
    hsApply_ae_eq k f, hsApply_ae_eq k' f, ae_integrable_section (Lp.memLp k) (Lp.memLp f),
    ae_integrable_section (Lp.memLp k') (Lp.memLp f),
    kernelApply_ae_congr_left (Lp.coeFn_add k k') f] with x h1 h2 h3 h4 hi hi' hc
  rw [h1, h2, Pi.add_apply, h3, h4, hc]
  unfold kernelApply
  simp only [Pi.add_apply, add_mul]
  exact integral_add hi hi'

theorem hsApply_smul_left (c : ℂ) (k : Lp ℂ 2 (μ.prod μ)) (f : Lp ℂ 2 μ) :
    hsApply (c • k) f = c • hsApply k f := by
  apply Lp.ext
  filter_upwards [hsApply_ae_eq (c • k) f, Lp.coeFn_smul c (hsApply k f),
    hsApply_ae_eq k f, kernelApply_ae_congr_left (Lp.coeFn_smul c k) f] with x h1 h2 h3 hc
  rw [h1, h2, Pi.smul_apply, h3, hc]
  unfold kernelApply
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1
  ext y
  ring

/-- **The Hilbert–Schmidt integral operator** as a bounded bilinear map
`L²(μ ⊗ μ) →L L²(μ) →L L²(μ)`, `‖hsOp k‖ ≤ ‖k‖`. -/
def hsOp : Lp ℂ 2 (μ.prod μ) →L[ℂ] Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ hsApply hsApply_add_left hsApply_smul_left hsApply_add_right
      (fun c k f => hsApply_smul_right k c f)) 1
    (fun k f => by simpa [one_mul] using norm_hsApply_le k f)

theorem hsOp_apply (k : Lp ℂ 2 (μ.prod μ)) (f : Lp ℂ 2 μ) : hsOp k f = hsApply k f := rfl

theorem norm_hsOp_le (k : Lp ℂ 2 (μ.prod μ)) :
    ‖(hsOp k : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)‖ ≤ ‖k‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun f => norm_hsApply_le k f)


/-- The conjugated kernel section `conj k(x, ·)` as an `L²(μ)` vector (zero off its domain). -/
def kernelSection (k : α × α → ℂ) (x : α) : Lp ℂ 2 μ := by
  classical
  exact if h : MemLp (fun y => conj (k (x, y))) 2 μ then h.toLp _ else 0

omit [SFinite μ] in
theorem eLpNorm_conj_section {k : α × α → ℂ} {x : α}
    (hkx : AEStronglyMeasurable (fun y => k (x, y)) μ) :
    eLpNorm (fun y => conj (k (x, y))) 2 μ = eLpNorm (fun y => k (x, y)) 2 μ :=
  eLpNorm_congr_norm_ae (Complex.continuous_conj.comp_aestronglyMeasurable hkx) hkx
    (Eventually.of_forall fun y => by simp)

theorem ae_memLp_conj_section {k : α × α → ℂ} (hk : MemLp k 2 (μ.prod μ)) :
    ∀ᵐ x ∂μ, MemLp (fun y => conj (k (x, y))) 2 μ := by
  filter_upwards [ae_lintegral_section_lt_top hk, hk.aestronglyMeasurable.prodMk_left]
    with x hx hkx
  change eLpNorm _ 2 μ < ∞
  rw [eLpNorm_conj_section hkx]
  have h2 : eLpNorm (fun y => k (x, y)) 2 μ ^ (2 : ℝ) < ∞ := by
    rw [eLpNorm_two_rpow_eq hkx]; exact hx
  exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).mp h2

omit [SFinite μ] in
theorem kernelApply_eq_inner {k : α × α → ℂ} {x : α}
    (hx : MemLp (fun y => conj (k (x, y))) 2 μ) (f : Lp ℂ 2 μ) :
    kernelApply μ k f x = inner ℂ (kernelSection k x : Lp ℂ 2 μ) f := by
  simp only [kernelSection, hx, ↓reduceDIte]
  rw [MeasureTheory.L2.inner_def]
  unfold kernelApply
  refine integral_congr_ae ?_
  filter_upwards [hx.coeFn_toLp] with y hy
  rw [hy]
  simp [mul_comm]

omit [SFinite μ] in
theorem eNorm_kernelSection_sq {k : α × α → ℂ} {x : α}
    (hx : MemLp (fun y => conj (k (x, y))) 2 μ) (hkx : AEStronglyMeasurable (fun y => k (x, y)) μ) :
    ‖(kernelSection k x : Lp ℂ 2 μ)‖ₑ ^ (2 : ℝ) = ∫⁻ y, ‖k (x, y)‖ₑ ^ (2 : ℝ) ∂μ := by
  simp only [kernelSection, hx, ↓reduceDIte]
  rw [Lp.eNorm_def, eLpNorm_congr_ae hx.coeFn_toLp,
    eLpNorm_conj_section hkx, eLpNorm_two_rpow_eq hkx]

/-- **Hilbert–Schmidt sum bound:** `∑_{i ∈ s} ‖T_k e_i‖² ≤ ‖k‖²` for every orthonormal family. -/
theorem sum_norm_sq_hsOp_le {ι : Type*} {e : ι → Lp ℂ 2 μ} (he : Orthonormal ℂ e)
    (k : Lp ℂ 2 (μ.prod μ)) (s : Finset ι) :
    ∑ i ∈ s, ‖hsOp k (e i)‖ ^ 2 ≤ ‖k‖ ^ 2 := by
  have hk := Lp.memLp k
  -- ENNReal form
  have hE : ∑ i ∈ s, ‖hsOp k (e i)‖ₑ ^ (2 : ℝ) ≤ ‖k‖ₑ ^ (2 : ℝ) := by
    have hterm : ∀ i, ‖hsOp k (e i)‖ₑ ^ (2 : ℝ) =
        ∫⁻ x, ‖kernelApply μ k (e i) x‖ₑ ^ (2 : ℝ) ∂μ := by
      intro i
      rw [hsOp_apply, Lp.eNorm_def, eLpNorm_congr_ae (hsApply_ae_eq k (e i)),
        eLpNorm_two_rpow_eq (memLp_kernelApply hk (Lp.memLp (e i))).1.aestronglyMeasurable]
    simp_rw [hterm]
    rw [← lintegral_finsetSum' s (fun i _ =>
      ((memLp_kernelApply hk (Lp.memLp (e i))).1.aestronglyMeasurable.aemeasurable.eNorm.pow_const
        _)), Lp.eNorm_def, ← lintegral_prod_eNorm_sq hk.aestronglyMeasurable]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_memLp_conj_section hk, hk.aestronglyMeasurable.prodMk_left]
      with x hx hkx
    rw [← eNorm_kernelSection_sq hx hkx]
    simp_rw [kernelApply_eq_inner hx, ENNReal.rpow_two, ← ofReal_norm]
    rw [← ENNReal.ofReal_pow (norm_nonneg _)]
    simp_rw [← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hb := Orthonormal.sum_inner_products_le (s := s) (kernelSection (μ := μ) k x) he
    simpa [norm_inner_symm] using hb
  have hfin : ‖k‖ₑ ^ (2 : ℝ) ≠ ∞ := by
    rw [Lp.eNorm_def]; exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (Lp.eLpNorm_ne_top k)
  have hR := ENNReal.toReal_mono hfin hE
  rw [ENNReal.toReal_sum (fun i hi =>
    ne_top_of_le_ne_top hfin ((Finset.single_le_sum (fun j _ => zero_le) hi).trans hE))] at hR
  simpa [ENNReal.toReal_rpow, toReal_eNorm] using hR

/-- **Hilbert–Schmidt integral operators are compact.** -/
theorem isCompactOperator_hsOp (k : Lp ℂ 2 (μ.prod μ)) :
    IsCompactOperator (hsOp k : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
  exact isCompactOperator_of_sum_sq_le b (hsOp k) (C := ‖k‖ ^ 2)
    (fun s => sum_norm_sq_hsOp_le b.orthonormal k s)

end HS

section SchurCompact
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]

/-- A Schur kernel that is also square integrable gives the Hilbert–Schmidt operator. -/
theorem schurOp_eq_hsOp {k : α × α → ℂ} {C : ℝ≥0} (hk : IsSchurKernel μ k C)
    (hk2 : MemLp k 2 (μ.prod μ)) : schurOp hk = hsOp (hk2.toLp k) := by
  ext1 f
  apply Lp.ext
  filter_upwards [schurOp_ae_eq hk f, hsApply_ae_eq (hk2.toLp k) f,
    kernelApply_ae_congr_left hk2.coeFn_toLp (f : α → ℂ)] with x h1 h2 h3
  rw [h1, hsOp_apply, h2, h3]

/-- **Compactness by Hilbert–Schmidt approximation.** A Schur kernel that splits, for every `n`,
into a square-integrable Schur kernel plus a Schur kernel of constant at most `1/(n+1)` gives a
compact operator. -/
theorem isCompactOperator_schurOp {k : α × α → ℂ} {C : ℝ≥0} (hk : IsSchurKernel μ k C)
    (happ : ∀ n : ℕ, ∃ k₁ k₂ : α × α → ℂ, ∃ C₁ C₂ : ℝ≥0, IsSchurKernel μ k₁ C₁ ∧
      MemLp k₁ 2 (μ.prod μ) ∧ IsSchurKernel μ k₂ C₂ ∧ (C₂ : ℝ) ≤ 1 / (n + 1) ∧ k = k₁ + k₂) :
    IsCompactOperator (schurOp hk) := by
  choose k₁ k₂ C₁ C₂ h₁ h₁2 h₂ hC₂ hsum using happ
  have hconv : Tendsto (fun n => schurOp (h₁ n)) atTop (𝓝 (schurOp hk)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have e : schurOp hk = schurOp (h₁ n) + schurOp (h₂ n) := by
      have hk' : IsSchurKernel μ (k₁ n + k₂ n) C := hsum n ▸ hk
      have : schurOp hk = schurOp hk' := by
        congr 1
        exact hsum n
      rw [this]; exact schurOp_add_kernel (h₁ n) (h₂ n) hk'
    rw [e, sub_add_cancel_left, norm_neg]
    exact (norm_schurOp_le (h₂ n)).trans (hC₂ n)
  refine isCompactOperator_of_tendsto hconv (Eventually.of_forall fun n => ?_)
  rw [schurOp_eq_hsOp (h₁ n) (h₁2 n)]
  exact isCompactOperator_hsOp _

end SchurCompact

section Disc

theorem lintegral_ball_inv_dist (z : ℂ) (R : ℝ) :
    ∫⁻ ζ, (Metric.ball z R).indicator (fun ζ => ENNReal.ofReal (dist ζ z)⁻¹) ζ =
      ENNReal.ofReal (2 * π * R) := by
  have e : (fun ζ : ℂ => (Metric.ball z R).indicator (fun ζ => ENNReal.ofReal (dist ζ z)⁻¹) ζ) =
      fun ζ => (fun w : ℂ => (Iio R).indicator (fun r : ℝ => ENNReal.ofReal r⁻¹) ‖w‖) (ζ - z) := by
    ext ζ
    by_cases h : dist ζ z < R <;>
      simp [Set.indicator, Metric.mem_ball, dist_eq_norm]
  rw [e, lintegral_sub_right_eq_self (fun w : ℂ =>
    (Iio R).indicator (fun r : ℝ => ENNReal.ofReal r⁻¹) ‖w‖) z]
  rw [MathlibExt.Analysis.BeurlingAhlforsLehto.lintegral_comp_norm _
    ((by fun_prop : Measurable fun r : ℝ => ENNReal.ofReal r⁻¹).indicator measurableSet_Iio)]
  have h2 : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
      (Iio R).indicator (fun r : ℝ => ENNReal.ofReal r⁻¹) r = ∫⁻ r in Ioo (0 : ℝ) R, 1 := by
    rw [← Ioi_inter_Iio, inter_comm, ← Measure.restrict_restrict measurableSet_Iio,
      ← lintegral_indicator measurableSet_Iio]
    refine setLIntegral_congr_fun (measurableSet_Ioi (a := (0 : ℝ))) fun x hx => ?_
    have hx0 : 0 < x := hx
    by_cases h : x < R
    · simp only [Set.indicator, mem_Iio, h, ite_true]
      rw [← ENNReal.ofReal_mul hx0.le, mul_inv_cancel₀ hx0.ne', ENNReal.ofReal_one]
    · simp [Set.indicator, h]
  rw [h2, setLIntegral_const, one_mul, Real.volume_Ioo, sub_zero,
    ← ENNReal.ofReal_mul (by positivity)]


/-- The disc `D_ρ = {|z| < ρ}`. -/
abbrev disc (ρ : ℝ) : Set ℂ := Metric.ball 0 ρ

/-- Lebesgue measure on `D_ρ`. -/
abbrev μD (ρ : ℝ) : Measure ℂ := volume.restrict (disc ρ)

instance (ρ : ℝ) : IsFiniteMeasure (μD ρ) := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne

/-- The weakly singular majorant `1 / (π |z - ζ|)`, cut off at distance `R`. -/
def coulombCut (R : ℝ) (p : ℂ × ℂ) : ℝ≥0∞ :=
  {q : ℂ × ℂ | dist q.1 q.2 < R}.indicator (fun q => ENNReal.ofReal (π⁻¹ * (dist q.1 q.2)⁻¹)) p

theorem lintegral_coulombCut_row (R : ℝ) (z : ℂ) :
    ∫⁻ ζ, coulombCut R (z, ζ) = ENNReal.ofReal (2 * R) := by
  have e : (fun ζ => coulombCut R (z, ζ)) = fun ζ => ENNReal.ofReal π⁻¹ *
      (Metric.ball z R).indicator (fun ζ => ENNReal.ofReal (dist ζ z)⁻¹) ζ := by
    ext ζ
    by_cases h : dist ζ z < R
    · simp [coulombCut, Set.indicator, Metric.mem_ball, h, dist_comm z ζ,
        ENNReal.ofReal_mul (inv_nonneg.2 pi_pos.le)]
    · simp [coulombCut, Set.indicator, Metric.mem_ball, h, dist_comm z ζ]
  rw [e, lintegral_const_mul _ ((by fun_prop : Measurable fun ζ : ℂ =>
    ENNReal.ofReal (dist ζ z)⁻¹).indicator Metric.isOpen_ball.measurableSet),
    lintegral_ball_inv_dist, ← ENNReal.ofReal_mul (inv_nonneg.2 pi_pos.le)]
  congr 1; field_simp

theorem lintegral_coulombCut_col (R : ℝ) (ζ : ℂ) :
    ∫⁻ z, coulombCut R (z, ζ) = ENNReal.ofReal (2 * R) := by
  rw [← lintegral_coulombCut_row R ζ]
  congr 1; ext z
  simp [coulombCut, Set.indicator, dist_comm]

/-- **Schur test for kernels dominated by the cut Coulomb kernel** on `D_ρ`: constant `2R`. -/
theorem isSchurKernel_of_le_coulombCut {ρ R : ℝ} {k : ℂ × ℂ → ℂ}
    (hm : AEStronglyMeasurable k ((μD ρ).prod (μD ρ)))
    (hb : ∀ z ∈ disc ρ, ∀ ζ ∈ disc ρ, ‖k (z, ζ)‖ₑ ≤ coulombCut R (z, ζ)) :
    IsSchurKernel (μD ρ) k (Real.toNNReal (2 * R)) := by
  have hc : ((Real.toNNReal (2 * R) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (2 * R) := rfl
  refine ⟨hm, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
    rw [hc, ← lintegral_coulombCut_row R z]
    refine (setLIntegral_mono_ae' Metric.isOpen_ball.measurableSet
      (Eventually.of_forall fun ζ hζ => hb z hz ζ hζ)).trans (setLIntegral_le_lintegral _ _)
  · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with ζ hζ
    rw [hc, ← lintegral_coulombCut_col R ζ]
    refine (setLIntegral_mono_ae' Metric.isOpen_ball.measurableSet
      (Eventually.of_forall fun z hz => hb z hz ζ hζ)).trans (setLIntegral_le_lintegral _ _)

end Disc

section CauchyType

/-- Kernels dominated by the Cauchy majorant `1 / (π |z - ζ|)` (zero on the diagonal). -/
structure IsCauchyType (k : ℂ × ℂ → ℂ) : Prop where
  meas : Measurable k
  le : ∀ p : ℂ × ℂ, ‖k p‖ ≤ π⁻¹ * (dist p.1 p.2)⁻¹

theorem IsCauchyType.enorm_le_cut {k : ℂ × ℂ → ℂ} (hk : IsCauchyType k) {R : ℝ} {p : ℂ × ℂ}
    (hp : dist p.1 p.2 < R) : ‖k p‖ₑ ≤ coulombCut R p := by
  rw [coulombCut, indicator_of_mem (show p ∈ {q : ℂ × ℂ | dist q.1 q.2 < R} from hp),
    ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hk.le p)

theorem dist_lt_of_mem_disc {ρ : ℝ} {z ζ : ℂ} (hz : z ∈ disc ρ) (hζ : ζ ∈ disc ρ) :
    dist z ζ < 2 * ρ := by
  rw [Metric.mem_ball, dist_zero_right] at hz hζ
  rw [dist_eq_norm]
  linarith [norm_sub_le z ζ]

theorem IsCauchyType.isSchurKernel {k : ℂ × ℂ → ℂ} (hk : IsCauchyType k) (ρ : ℝ) :
    IsSchurKernel (μD ρ) k (Real.toNNReal (4 * ρ)) := by
  have h := isSchurKernel_of_le_coulombCut (ρ := ρ) (R := 2 * ρ) hk.meas.aestronglyMeasurable
    fun z hz ζ hζ => hk.enorm_le_cut (dist_lt_of_mem_disc hz hζ)
  rwa [show 2 * (2 * ρ) = 4 * ρ by ring] at h

/-- **Compactness of Cauchy-type integral operators on `L²(D_ρ)`**: the truncation
`k · 1{|z - ζ| ≥ ε}` is bounded, hence Hilbert–Schmidt, and the remainder has Schur constant
`2ε`. -/
theorem IsCauchyType.isCompactOperator {k : ℂ × ℂ → ℂ} (hk : IsCauchyType k) (ρ : ℝ) :
    IsCompactOperator (schurOp (hk.isSchurKernel ρ)) := by
  refine isCompactOperator_schurOp _ fun n => ?_
  set ε : ℝ := 1 / (2 * (n + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hS : MeasurableSet {p : ℂ × ℂ | dist p.1 p.2 < ε} :=
    measurableSet_lt (by fun_prop) measurable_const
  let k₂ : ℂ × ℂ → ℂ := {p : ℂ × ℂ | dist p.1 p.2 < ε}.indicator k
  let k₁ : ℂ × ℂ → ℂ := {p : ℂ × ℂ | dist p.1 p.2 < ε}ᶜ.indicator k
  have hk₁m : Measurable k₁ := hk.meas.indicator hS.compl
  have hk₂m : Measurable k₂ := hk.meas.indicator hS
  have h₁ : IsCauchyType k₁ := ⟨hk₁m, fun p => (norm_indicator_le_norm_self _ _).trans (hk.le p)⟩
  have h₂ : IsSchurKernel (μD ρ) k₂ (Real.toNNReal (2 * ε)) := by
    refine isSchurKernel_of_le_coulombCut hk₂m.aestronglyMeasurable fun z _ ζ _ => ?_
    by_cases hp : dist z ζ < ε
    · simp only [k₂, indicator_of_mem (show (z, ζ) ∈ {p : ℂ × ℂ | dist p.1 p.2 < ε} from hp)]
      exact hk.enorm_le_cut hp
    · simp [k₂, indicator_of_notMem (show (z, ζ) ∉ {p : ℂ × ℂ | dist p.1 p.2 < ε} from hp)]
  refine ⟨k₁, k₂, _, _, h₁.isSchurKernel ρ, ?_, h₂, ?_, ?_⟩
  · refine MemLp.of_bound hk₁m.aestronglyMeasurable (π⁻¹ * ε⁻¹) (Eventually.of_forall fun p => ?_)
    by_cases hp : dist p.1 p.2 < ε
    · simp only [k₁, indicator_of_notMem (show p ∉ {p : ℂ × ℂ | dist p.1 p.2 < ε}ᶜ from
        fun h => h hp), norm_zero]
      positivity
    · simp only [k₁, indicator_of_mem (show p ∈ {p : ℂ × ℂ | dist p.1 p.2 < ε}ᶜ from hp)]
      refine (hk.le p).trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 pi_pos.le))
      exact inv_anti₀ hε0 (not_lt.1 hp)
  · rw [Real.coe_toNNReal _ (by positivity), hε]
    apply le_of_eq; field_simp
  · ext p
    by_cases hp : dist p.1 p.2 < ε
    · simp [k₁, k₂, hp]
    · simp [k₁, k₂, hp]

end CauchyType

section Kernels

/-- The `∂̄⁻¹` kernel `1 / (π (z - ζ))`. -/
def cauchyKernel (p : ℂ × ℂ) : ℂ := ((π : ℂ) * (p.1 - p.2))⁻¹

/-- The `∂⁻¹` kernel `1 / (π (z̄ - ζ̄))`. -/
def conjCauchyKernel (p : ℂ × ℂ) : ℂ := ((π : ℂ) * conj (p.1 - p.2))⁻¹

/-- Bukhgeim's oscillating factor `e^{2 i τ ψ(ζ)}`, `ψ(ζ) = Im (ζ - z₀)²`. -/
def bukhgeimPhase (z₀ : ℂ) (τ : ℝ) (ζ : ℂ) : ℂ :=
  Complex.exp (((2 * τ * ((ζ - z₀) ^ 2).im : ℝ) : ℂ) * Complex.I)

theorem norm_bukhgeimPhase (z₀ : ℂ) (τ : ℝ) (ζ : ℂ) : ‖bukhgeimPhase z₀ τ ζ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem measurable_bukhgeimPhase (z₀ : ℂ) (τ : ℝ) : Measurable (bukhgeimPhase z₀ τ) := by
  unfold bukhgeimPhase; fun_prop

theorem bukhgeimPhase_eq_chirp (z₀ : ℂ) (τ : ℝ) (ζ : ℂ) :
    bukhgeimPhase z₀ τ ζ = chirp (2 * τ / π) (ζ.re - z₀.re) (ζ.im - z₀.im) := by
  unfold bukhgeimPhase chirp
  congr 3
  simp only [sq, Complex.mul_im, Complex.sub_re, Complex.sub_im]
  field_simp
  ring

theorem bukhgeimPhase_neg (z₀ : ℂ) (τ : ℝ) (ζ : ℂ) :
    bukhgeimPhase z₀ (-τ) ζ = conj (bukhgeimPhase z₀ τ ζ) := by
  unfold bukhgeimPhase
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

theorem norm_cauchyKernel (p : ℂ × ℂ) : ‖cauchyKernel p‖ = π⁻¹ * (dist p.1 p.2)⁻¹ := by
  simp [cauchyKernel, dist_eq_norm, abs_of_pos pi_pos, mul_comm]

theorem norm_conjCauchyKernel (p : ℂ × ℂ) : ‖conjCauchyKernel p‖ = π⁻¹ * (dist p.1 p.2)⁻¹ := by
  simp [conjCauchyKernel, dist_eq_norm, abs_of_pos pi_pos, mul_comm, -map_sub]

theorem isCauchyType_cauchyKernel : IsCauchyType cauchyKernel :=
  ⟨by unfold cauchyKernel; fun_prop, fun p => (norm_cauchyKernel p).le⟩

theorem isCauchyType_conjCauchyKernel : IsCauchyType conjCauchyKernel :=
  ⟨by unfold conjCauchyKernel; fun_prop, fun p => (norm_conjCauchyKernel p).le⟩

/-- The twisted kernel of `A_τ = ∂̄⁻¹ ∘ e^{-2iτψ}`. -/
def twistedKernel (z₀ : ℂ) (τ : ℝ) (p : ℂ × ℂ) : ℂ := cauchyKernel p * bukhgeimPhase z₀ (-τ) p.2

theorem isCauchyType_twistedKernel (z₀ : ℂ) (τ : ℝ) : IsCauchyType (twistedKernel z₀ τ) :=
  ⟨isCauchyType_cauchyKernel.meas.mul ((measurable_bukhgeimPhase z₀ (-τ)).comp measurable_snd),
    fun p => by
      rw [twistedKernel, norm_mul, norm_bukhgeimPhase, mul_one]
      exact (norm_cauchyKernel p).le⟩

end Kernels

section Operators
variable (ρ : ℝ)

/-- **The Cauchy transform** `∂̄⁻¹ f (z) = (1/π) ∫_{D_ρ} f(ζ) / (z - ζ) dζ` on `L²(D_ρ)`. -/
def dbarInv : Lp ℂ 2 (μD ρ) →L[ℂ] Lp ℂ 2 (μD ρ) :=
  schurOp (isCauchyType_cauchyKernel.isSchurKernel ρ)

/-- **The conjugate Cauchy transform** `∂⁻¹ f (z) = (1/π) ∫_{D_ρ} f(ζ) / (z̄ - ζ̄) dζ`. -/
def dInv : Lp ℂ 2 (μD ρ) →L[ℂ] Lp ℂ 2 (μD ρ) :=
  schurOp (isCauchyType_conjCauchyKernel.isSchurKernel ρ)

/-- **The twisted Cauchy transform** `A_τ f = ∂̄⁻¹ (e^{-2iτψ} f)`. -/
def twistedDbarInv (z₀ : ℂ) (τ : ℝ) : Lp ℂ 2 (μD ρ) →L[ℂ] Lp ℂ 2 (μD ρ) :=
  schurOp ((isCauchyType_twistedKernel z₀ τ).isSchurKernel ρ)

theorem dbarInv_ae_eq (f : Lp ℂ 2 (μD ρ)) :
    dbarInv ρ f =ᵐ[μD ρ] fun z => ∫ ζ in disc ρ, cauchyKernel (z, ζ) * f ζ :=
  schurOp_ae_eq _ f

theorem dInv_ae_eq (f : Lp ℂ 2 (μD ρ)) :
    dInv ρ f =ᵐ[μD ρ] fun z => ∫ ζ in disc ρ, conjCauchyKernel (z, ζ) * f ζ :=
  schurOp_ae_eq _ f

theorem twistedDbarInv_ae_eq (z₀ : ℂ) (τ : ℝ) (f : Lp ℂ 2 (μD ρ)) :
    twistedDbarInv ρ z₀ τ f =ᵐ[μD ρ]
      fun z => ∫ ζ in disc ρ, cauchyKernel (z, ζ) * bukhgeimPhase z₀ (-τ) ζ * f ζ :=
  schurOp_ae_eq _ f

/-- **Kernel bound**: `‖∂̄⁻¹‖ ≤ 4ρ` on `L²(D_ρ)`. -/
theorem norm_dbarInv_le : ‖dbarInv ρ‖ ≤ Real.toNNReal (4 * ρ) := norm_schurOp_le _

theorem norm_dInv_le : ‖dInv ρ‖ ≤ Real.toNNReal (4 * ρ) := norm_schurOp_le _

theorem norm_twistedDbarInv_le (z₀ : ℂ) (τ : ℝ) :
    ‖twistedDbarInv ρ z₀ τ‖ ≤ Real.toNNReal (4 * ρ) := norm_schurOp_le _

/-- **`∂⁻¹` is compact** on `L²(D_ρ)`. -/
theorem isCompactOperator_dInv : IsCompactOperator (dInv ρ) :=
  isCauchyType_conjCauchyKernel.isCompactOperator ρ

/-- `∂̄⁻¹` is compact on `L²(D_ρ)`. -/
theorem isCompactOperator_dbarInv : IsCompactOperator (dbarInv ρ) :=
  isCauchyType_cauchyKernel.isCompactOperator ρ

end Operators

section Strong

/-- **Bukhgeim phase Riemann–Lebesgue lemma on `ℂ`.** -/
theorem tendsto_integral_mul_bukhgeimPhase {h : ℂ → ℂ} (hh : Integrable h) (z₀ : ℂ) :
    Tendsto (fun τ : ℝ => ∫ ζ, h ζ * bukhgeimPhase z₀ τ ζ) atTop (𝓝 0) := by
  have hmp := (Complex.volume_preserving_equiv_real_prod).symm
  have hg : Integrable (fun p : ℝ × ℝ => h (Complex.measurableEquivRealProd.symm p)) :=
    (hmp.integrable_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding).2 hh
  have e : ∀ τ : ℝ, ∫ ζ, h ζ * bukhgeimPhase z₀ τ ζ =
      ∫ p : ℝ × ℝ, h (Complex.measurableEquivRealProd.symm p) *
        chirp (2 * τ / π) (p.1 - z₀.re) (p.2 - z₀.im) := by
    intro τ
    refine (hmp.integral_comp' (fun ζ => h ζ * bukhgeimPhase z₀ τ ζ)).symm.trans ?_
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [bukhgeimPhase_eq_chirp, Complex.measurableEquivRealProd_symm_apply]
  simp_rw [e]
  have ha : Tendsto (fun τ : ℝ => 2 * τ / π) atTop atTop :=
    Tendsto.atTop_div_const pi_pos (tendsto_id.const_mul_atTop two_pos)
  exact (tendsto_integral_mul_chirp hg (z₀.re, z₀.im)).comp ha

theorem tendsto_integral_mul_bukhgeimPhase_neg {h : ℂ → ℂ} (hh : Integrable h) (z₀ : ℂ) :
    Tendsto (fun τ : ℝ => ∫ ζ, h ζ * bukhgeimPhase z₀ (-τ) ζ) atTop (𝓝 0) := by
  have hc : Integrable (fun ζ => conj (h ζ)) :=
    hh.mono (Complex.continuous_conj.comp_aestronglyMeasurable hh.1)
      (Eventually.of_forall fun ζ => by simp)
  have := (Complex.continuous_conj.tendsto 0).comp (tendsto_integral_mul_bukhgeimPhase hc z₀)
  rw [map_zero] at this
  refine this.congr fun τ => ?_
  simp only [Function.comp_apply, ← integral_conj, map_mul, Complex.conj_conj,
    bukhgeimPhase_neg]

theorem kernelApply_twisted_eq (ρ : ℝ) (z₀ : ℂ) (τ : ℝ) (y : ℂ → ℂ) (z : ℂ) :
    kernelApply (μD ρ) (twistedKernel z₀ τ) y z =
      ∫ ζ, (disc ρ).indicator (fun ζ => cauchyKernel (z, ζ) * y ζ) ζ *
        bukhgeimPhase z₀ (-τ) ζ := by
  unfold kernelApply twistedKernel
  rw [← integral_indicator Metric.isOpen_ball.measurableSet]
  congr 1; ext ζ
  by_cases h : ζ ∈ disc ρ
  · simp only [indicator_of_mem h]; ring
  · simp [indicator_of_notMem h]

/-- **Strong convergence `A_τ → 0`.** For every `y ∈ L²(D_ρ)`, `∂̄⁻¹ (e^{-2iτψ} y) → 0` in
`L²(D_ρ)` as `τ → ∞` (pointwise chirp Riemann–Lebesgue plus dominated convergence, dominated by
the Schur majorant of `|y|`). -/
theorem tendsto_twistedDbarInv_apply (ρ : ℝ) (z₀ : ℂ) (y : Lp ℂ 2 (μD ρ)) :
    Tendsto (fun τ : ℝ => twistedDbarInv ρ z₀ τ y) atTop (𝓝 0) := by
  have hS := isCauchyType_cauchyKernel.isSchurKernel ρ
  have hy := Lp.memLp y
  let F : ℝ → ℂ → ℝ≥0∞ := fun τ z => ‖kernelApply (μD ρ) (twistedKernel z₀ τ) y z‖ₑ ^ 2
  let G : ℂ → ℝ≥0∞ := fun z => (∫⁻ ζ, ‖cauchyKernel (z, ζ)‖ₑ * ‖y ζ‖ₑ ∂(μD ρ)) ^ 2
  have hlim : Tendsto (fun τ => ∫⁻ z, F τ z ∂(μD ρ)) atTop (𝓝 (∫⁻ _z, 0 ∂(μD ρ))) := by
    refine tendsto_lintegral_filter_of_dominated_convergence' G
      (Eventually.of_forall fun τ => ?_) (Eventually.of_forall fun τ => ?_)
      (lintegral_sq_lt_top_of_isSchurKernel hS hy).ne ?_
    · exact ((memLp_kernelApply_of_isSchurKernel
        ((isCauchyType_twistedKernel z₀ τ).isSchurKernel ρ) hy).1.aestronglyMeasurable
        |>.aemeasurable.eNorm.pow_const 2)
    · refine Eventually.of_forall fun z => ?_
      refine pow_le_pow_left₀ (zero_le) ((enorm_kernelApply_le _ _ z).trans (le_of_eq ?_)) 2
      congr 1; ext ζ
      rw [twistedKernel, eNorm_mul, ← ofReal_norm (bukhgeimPhase _ _ _), norm_bukhgeimPhase,
        ENNReal.ofReal_one, mul_one]
    · filter_upwards [ae_integrable_section_of_isSchurKernel hS hy] with z hz
      have hi : Integrable ((disc ρ).indicator fun ζ => cauchyKernel (z, ζ) * y ζ) :=
        (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2 hz
      have := (tendsto_integral_mul_bukhgeimPhase_neg hi z₀).eNorm
      rw [eNorm_zero] at this
      have h2 := ENNReal.Tendsto.pow (n := 2) this
      rw [zero_pow two_ne_zero] at h2
      exact h2.congr fun τ => by simp only [F]; rw [kernelApply_twisted_eq]
  simp only [lintegral_zero] at hlim
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : ∀ τ, ‖twistedDbarInv ρ z₀ τ y‖ = Real.sqrt (∫⁻ z, F τ z ∂(μD ρ)).toReal := by
    intro τ
    rw [Lp.norm_def, twistedDbarInv, eLpNorm_congr_ae (schurOp_ae_eq _ y)]
    have hm := (memLp_kernelApply_of_isSchurKernel
        ((isCauchyType_twistedKernel z₀ τ).isSchurKernel ρ) hy).1.aestronglyMeasurable
    have := eLpNorm_two_sq_eq hm
    change _ = Real.sqrt (∫⁻ z, ‖kernelApply (μD ρ) (twistedKernel z₀ τ) y z‖ₑ ^ 2 ∂(μD ρ)).toReal
    rw [← this, ENNReal.toReal_pow, Real.sqrt_sq ENNReal.toReal_nonneg]
  refine Tendsto.congr (fun τ => (hnorm τ).symm) ?_
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  rw [ENNReal.toReal_zero] at this
  have h2 := (Real.continuous_sqrt.tendsto 0).comp this
  rw [Real.sqrt_zero] at h2
  exact h2

end Strong

section Multiplier
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {g : α → ℂ} (hg : Measurable g) {M : ℝ≥0} (hM : ∀ z, ‖g z‖ ≤ M)
include hg hM

theorem eLpNorm_mul_le (f : α → ℂ) (hf : AEStronglyMeasurable f μ) :
    eLpNorm (g * f) 2 μ ≤ M * eLpNorm f 2 μ := by
  have := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (p := 2) (c := M) (g := f)
    (hg.aestronglyMeasurable.mul hf) (Eventually.of_forall fun z => by
      rw [Pi.mul_apply, eNorm_mul, ← ofReal_norm, ← ofReal_norm (f z)]
      rw [show ((M : ℝ≥0∞)) = ENNReal.ofReal M by simp]
      gcongr
      exact hM z)
  simpa [ENNReal.smul_def] using this

theorem memLp_mul (f : Lp ℂ 2 μ) : MemLp (g * (f : α → ℂ)) 2 μ :=
  (eLpNorm_mul_le hg hM f (Lp.aestronglyMeasurable f)).trans_lt
    (ENNReal.mul_lt_top (by simp) (Lp.eLpNorm_lt_top f))

/-- `f ↦ g f` on `L²(μ)`. -/
def mulLp (f : Lp ℂ 2 μ) : Lp ℂ 2 μ := (memLp_mul hg hM f).toLp _

theorem mulLp_ae_eq (f : Lp ℂ 2 μ) : mulLp hg hM f =ᵐ[μ] fun z => g z * f z :=
  (memLp_mul hg hM f).coeFn_toLp

/-- Multiplication by a bounded measurable function, as an operator on `L²(μ)`. -/
def mulOp : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := mulLp hg hM
      map_add' := fun f₁ f₂ => by
        apply Lp.ext
        filter_upwards [mulLp_ae_eq hg hM (f₁ + f₂), Lp.coeFn_add (mulLp hg hM f₁) (mulLp hg hM f₂),
          mulLp_ae_eq hg hM f₁, mulLp_ae_eq hg hM f₂, Lp.coeFn_add f₁ f₂] with z h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [mulLp_ae_eq hg hM (c • f), Lp.coeFn_smul c (mulLp hg hM f),
          mulLp_ae_eq hg hM f, Lp.coeFn_smul c f] with z h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]
        ring } M
    (fun f => by
      change ‖mulLp hg hM f‖ ≤ _
      rw [mulLp, Lp.norm_toLp, Lp.norm_def, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (Lp.eLpNorm_ne_top f))
        (eLpNorm_mul_le hg hM f (Lp.aestronglyMeasurable f)))

theorem mulOp_ae_eq (f : Lp ℂ 2 μ) : mulOp hg hM f =ᵐ[μ] fun z => g z * f z :=
  mulLp_ae_eq hg hM f

theorem norm_mulOp_le : ‖(mulOp hg hM : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)‖ ≤ M :=
  LinearMap.mkContinuous_norm_le _ M.2 _

end Multiplier

section Remainder

/-- The multiplier of `B_τ = -(1/4) e^{2iτψ} V`. -/
def potentialPhase (z₀ : ℂ) (V : ℂ → ℂ) (τ : ℝ) (z : ℂ) : ℂ :=
  -(1 / 4 : ℂ) * bukhgeimPhase z₀ τ z * V z

theorem norm_potentialPhase_le {V : ℂ → ℂ} {M : ℝ≥0} (hV : ∀ z, ‖V z‖ ≤ M) (z₀ : ℂ) (τ : ℝ)
    (z : ℂ) : ‖potentialPhase z₀ V τ z‖ ≤ M := by
  rw [potentialPhase, norm_mul, norm_mul, norm_bukhgeimPhase, mul_one]
  have : ‖-(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  rw [this]
  nlinarith [hV z, norm_nonneg (V z), M.2]

theorem measurable_potentialPhase {V : ℂ → ℂ} (hV : Measurable V) (z₀ : ℂ) (τ : ℝ) :
    Measurable (potentialPhase z₀ V τ) :=
  (measurable_const.mul (measurable_bukhgeimPhase z₀ τ)).mul hV

/-- `B_τ = -(1/4) e^{2iτψ} V` on `L²(D_ρ)`. -/
def potentialOp (ρ : ℝ) (z₀ : ℂ) {V : ℂ → ℂ} (hV : Measurable V) {M : ℝ≥0} (hVM : ∀ z, ‖V z‖ ≤ M)
    (τ : ℝ) : Lp ℂ 2 (μD ρ) →L[ℂ] Lp ℂ 2 (μD ρ) :=
  mulOp (measurable_potentialPhase hV z₀ τ) (norm_potentialPhase_le hVM z₀ τ)

/-- **Bukhgeim CGO remainder on a disc.** For a bounded measurable potential `V` on `D_ρ` and
any `f ∈ L²(D_ρ)`, the remainder equation `r = ∂̄⁻¹[e^{-2iτψ} ∂⁻¹(-(1/4) e^{2iτψ} V (f + r))]`
is uniquely solvable for all large `τ`, and `‖r_τ‖ → 0`. This instantiates the abstract
`bukhgeim_remainder_tendsto_zero` with the concrete Cauchy transforms. -/
theorem bukhgeim_cgo_remainder (ρ : ℝ) (z₀ : ℂ) {V : ℂ → ℂ} (hV : Measurable V) {M : ℝ≥0}
    (hVM : ∀ z, ‖V z‖ ≤ M) (f : Lp ℂ 2 (μD ρ)) :
    ∃ r : ℝ → Lp ℂ 2 (μD ρ), (∀ᶠ τ in atTop,
      r τ = twistedDbarInv ρ z₀ τ (dInv ρ (potentialOp ρ z₀ hV hVM τ (f + r τ))) ∧
      ∀ r' : Lp ℂ 2 (μD ρ),
        r' = twistedDbarInv ρ z₀ τ (dInv ρ (potentialOp ρ z₀ hV hVM τ (f + r'))) → r' = r τ) ∧
      Tendsto (fun τ => ‖r τ‖) atTop (𝓝 0) :=
  bukhgeim_remainder_tendsto_zero (NNReal.coe_nonneg _) (norm_twistedDbarInv_le ρ z₀)
    (tendsto_twistedDbarInv_apply ρ z₀) (isCompactOperator_dInv ρ)
    (fun _ => norm_mulOp_le _ _) f

end Remainder

end MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D

end
