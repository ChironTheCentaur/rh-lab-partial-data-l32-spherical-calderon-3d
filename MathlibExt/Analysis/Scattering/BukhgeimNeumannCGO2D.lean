/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D

/-!
# Bounded-contrast CGO solutions (rung R4b)

For a bounded measurable contrast `q`, a smooth cut-off `χ` and the Neumann remainder `W` of
rung R4a (`W = B + S W`), the function
`u = e^{σ(z-z₀)²} + e^{σ conj (z-z₀)²} W`
is a weak solution of `(Δ + q) u = 0` wherever `χ = 1`, and `W` depends continuously on the
centre `z₀` and on the constant `c` of the initial correction.

* `laplacian_eq_four_dz_dbar`: `Δ = 4 ∂ ∂̄` on `C²` functions (the other order is R2b's).
* `neumann_cgo_weak_pde`: for any `W ∈ L²(D_ρ)` with `W = B + S W` and every `C²` test function
  `φ` with compact support in `D_ρ ∩ {χ = 1}`,
  `∫ (e^{Φ} + e^{Φ̄} W)(Δφ + qφ) = 0`, `Φ = σ (z - z₀)²`.
* `neumannSol_cgo`: the packaged CGO solution for `|σ| ≥ neumannThreshold` with the R4a bounds.
* `norm_mulOp_sub_le`, `norm_bukhgeimPhase_sub_le`: a multiplier difference is bounded by the
  a.e. sup of the symbol difference; the phase is Lipschitz in the centre on `D_ρ`.
* `continuous_neumannOp`, `continuous_neumannInit`: `z₀ ↦ S_{z₀}` is continuous in operator norm,
  `(z₀, c) ↦ B_{z₀, c}` is continuous.
* `neumannSol_affine`: `W_{z₀, c} = (1 - c) W_{z₀, 0} + c W_{z₀, 1}` above the threshold.
* `continuous_neumannSol`: `(z₀, c) ↦ W_{z₀, c}` is continuous into `L²(D_ρ)` for
  `|σ| ≥ neumannThreshold` (so `z₀ ↦ W_{z₀, c(z₀)}` is measurable for measurable `c`).

## References

* C. Cârstea, J.-N. Wang, arXiv:2609.28046 (2026, unreviewed), Prop. 4.2.
* A. L. Bukhgeim, J. Inverse Ill-Posed Probl. 16 (2008).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Real Complex
open scoped ComplexConjugate ENNReal NNReal Laplacian
open MathlibExt.Analysis.Scattering.BukhgeimCauchyTransform2D
open MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D
open MathlibExt.Analysis.Scattering.BukhgeimNeumannStep2D
open MathlibExt.Analysis.Scattering.BukhgeimNeumannSeries2D

namespace MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D

/-! ### `Δ = 4 ∂ ∂̄` -/

section Calculus
variable {φ : ℂ → ℂ}

theorem fderiv_dbar_apply (hφ : ContDiff ℝ 2 φ) (z v : ℂ) :
    fderiv ℝ (dbar φ) z v = (1 / 2 : ℂ) *
      (fderiv ℝ (fderiv ℝ φ) z v 1 + I * fderiv ℝ (fderiv ℝ φ) z v I) := by
  have h : HasFDerivAt (fun w => (1 / 2 : ℂ) * (fderiv ℝ φ w 1 + I * fderiv ℝ φ w I)) _ z :=
    ((hasFDerivAt_fderiv_apply hφ z 1).add
      ((hasFDerivAt_fderiv_apply hφ z I).const_mul I)).const_mul (1 / 2 : ℂ)
  have e : dbar φ = fun w => (1 / 2 : ℂ) * (fderiv ℝ φ w 1 + I * fderiv ℝ φ w I) := rfl
  rw [e, h.fderiv]
  simp; ring

/-- `Δ = 4 ∂ ∂̄` on `C²` functions. -/
theorem laplacian_eq_four_dz_dbar (hφ : ContDiff ℝ 2 φ) (z : ℂ) :
    Δ φ z = 4 * dz (dbar φ) z := by
  rw [laplacian_eq_four_dbar_dz hφ]
  have hsymm : IsSymmSndFDerivAt ℝ φ z := hφ.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [dbar, dz, fderiv_dz_apply hφ, fderiv_dz_apply hφ, fderiv_dbar_apply hφ,
    fderiv_dbar_apply hφ, hsymm I 1]
  ring

theorem contDiff_dbar (hφ : ContDiff ℝ 2 φ) : ContDiff ℝ 1 (dbar φ) := by
  have h : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (m := 1) le_rfl
  have h1 : ContDiff ℝ 1 (fun w => fderiv ℝ φ w 1) := h.clm_apply contDiff_const
  have h2 : ContDiff ℝ 1 (fun w => fderiv ℝ φ w I) := h.clm_apply contDiff_const
  exact contDiff_const.mul (h1.add (contDiff_const.mul h2))

end Calculus

/-! ### The weak PDE -/

section PDE
variable {ρ : ℝ} (z₀ : ℂ) (σ : ℝ)
variable {q : ℂ → ℂ} (hq : Measurable q) {Q : ℝ≥0} (hQ : ∀ z, ‖q z‖ ≤ Q)
variable {χ : ℂ → ℂ} (hχm : Measurable χ) {Cχ : ℝ≥0} (hCχ : ∀ z, ‖χ z‖ ≤ Cχ) (c : ℂ)

/-- The Neumann equation in one piece:
`W = ∂⁻¹(e^{2iσψ} χ (∂̄⁻¹(-q/4 + e^{-2iσψ}(-q/4) W) - c))`. -/
theorem eq_dInv_of_neumann {W : Lp ℂ 2 (μD ρ)}
    (hW : W = neumannInit z₀ σ hq hQ hχm hCχ ρ c + neumannOp z₀ σ hq hQ hχm hCχ ρ W) :
    W = dInv ρ (mulOp (measurable_outerMult z₀ σ hχm) (norm_outerMult_le z₀ σ hCχ)
      (dbarInv ρ (qLp hq hQ ρ + mulOp (measurable_innerMult z₀ σ hq)
        (norm_innerMult_le z₀ σ hQ) W) - c • oneLp ρ)) := by
  conv_lhs => rw [hW]
  simp only [neumannInit, neumannOp, ContinuousLinearMap.comp_apply, ← map_add]
  congr 2
  rw [map_add]; abel

theorem integrable_lp_mul_bdd {f : Lp ℂ 2 (μD ρ)} {g : ℂ → ℂ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ z, ‖g z‖ ≤ C) : Integrable (fun z => f z * g z) (μD ρ) :=
  integrable_lp_mul f hg.aestronglyMeasurable hC

theorem integrable_of_bdd {g : ℂ → ℂ} (hg : Measurable g) {C : ℝ} (hC : ∀ z, ‖g z‖ ≤ C) :
    Integrable g (μD ρ) :=
  Integrable.of_bound hg.aestronglyMeasurable C (Eventually.of_forall hC)

/-- **Weak form of the bounded-contrast CGO equation.** If `W ∈ L²(D_ρ)` solves the Neumann
equation `W = B + S W` (centre `z₀`, phase `σ`, any constant `c`), then
`u = e^{σ(z-z₀)²} + e^{σ conj (z-z₀)²} W` satisfies `∫ u (Δφ + q φ) = 0` for every `C²` test
function `φ` with compact support in `D_ρ` on whose support `χ = 1`. -/
theorem neumann_cgo_weak_pde {W : Lp ℂ 2 (μD ρ)}
    (hW : W = neumannInit z₀ σ hq hQ hχm hCχ ρ c + neumannOp z₀ σ hq hQ hχm hCχ ρ W)
    {φ : ℂ → ℂ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ disc ρ)
    (hχ1 : ∀ z ∈ tsupport φ, χ z = 1) :
    ∫ z, (cgoExp z₀ σ z + conj (cgoExp z₀ σ z) * W z) * (Δ φ z + q z * φ z) ∂μD ρ = 0 := by
  set E := cgoExp z₀ σ with hEdef
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hdz : ContDiff ℝ 1 (dz φ) := contDiff_dz hφ
  have hdb : ContDiff ℝ 1 (dbar φ) := contDiff_dbar hφ
  have hE : ContDiff ℝ 1 E := contDiff_cgoExp z₀ σ
  have hcE : ContDiff ℝ 1 (fun z => conj (E z)) := (Complex.conjCLE : ℂ ≃L[ℝ] ℂ).contDiff.comp hE
  -- the three test functions
  set χ₀ : ℂ → ℂ := fun z => E z * dz φ z with hχ₀
  set ψ₁ : ℂ → ℂ := fun z => conj (E z) * dbar φ z with hψ₁
  set ψ₂ : ℂ → ℂ := fun z => E z * φ z with hψ₂
  have h₀ : ContDiff ℝ 1 χ₀ := hE.mul hdz
  have h₁ : ContDiff ℝ 1 ψ₁ := hcE.mul hdb
  have h₂ : ContDiff ℝ 1 ψ₂ := hE.mul hφ1
  have hs₀ : tsupport χ₀ ⊆ tsupport φ :=
    tsupport_subset_of_eq_zero (isClosed_tsupport _) fun z hz => by
      rw [hχ₀]; dsimp only; rw [dz_eq_zero_of_notMem hz, mul_zero]
  have hs₁ : tsupport ψ₁ ⊆ tsupport φ :=
    tsupport_subset_of_eq_zero (isClosed_tsupport _) fun z hz => by
      rw [hψ₁]; dsimp only; rw [dbar_eq_zero_of_notMem hz, mul_zero]
  have hs₂ : tsupport ψ₂ ⊆ tsupport φ := tsupport_mul_subset_right
  have hc₀ : HasCompactSupport χ₀ := hc.mono' ((subset_tsupport _).trans hs₀)
  have hc₁ : HasCompactSupport ψ₁ := hc.mono' ((subset_tsupport _).trans hs₁)
  have hc₂ : HasCompactSupport ψ₂ := hc.mono' ((subset_tsupport _).trans hs₂)
  -- pointwise calculus
  have hdb₀ : ∀ z, dbar χ₀ z = E z * dbar (dz φ) z := fun z => by
    rw [hχ₀, dbar_mul (hE.differentiable one_ne_zero z) (hdz.differentiable one_ne_zero z),
      dbar_eq_zero_of_differentiableAt (differentiable_cgoExp z₀ σ z), mul_zero, add_zero]
  have hdz₁ : ∀ z, dz ψ₁ z = conj (E z) * dz (dbar φ) z := fun z => by
    rw [hψ₁, dz_mul (hcE.differentiable one_ne_zero z) (hdb.differentiable one_ne_zero z),
      dz_conj_eq_zero (differentiable_cgoExp z₀ σ z), mul_zero, add_zero]
  have hdb₂ : ∀ z, dbar ψ₂ z = E z * dbar φ z := fun z => by
    rw [hψ₂, dbar_mul (hE.differentiable one_ne_zero z) (hφ1.differentiable one_ne_zero z),
      dbar_eq_zero_of_differentiableAt (differentiable_cgoExp z₀ σ z), mul_zero, add_zero]
  -- the pieces of the Neumann equation
  set V := mulOp (μ := μD ρ) (measurable_innerMult z₀ σ hq) (norm_innerMult_le z₀ σ hQ) W
  set F := qLp hq hQ ρ + V with hF
  set D := dbarInv ρ F - c • oneLp ρ with hD
  set G := mulOp (μ := μD ρ) (measurable_outerMult z₀ σ hχm) (norm_outerMult_le z₀ σ hCχ) D
  have hWG : W = dInv ρ G := eq_dInv_of_neumann z₀ σ hq hQ hχm hCχ c hW
  -- weak identities
  have hw₁ := integral_dInv_mul_dz h₁ hc₁ (hs₁.trans hs) G
  rw [← hWG] at hw₁
  have hw₂ := integral_dbarInv_mul_dbar h₂ hc₂ (hs₂.trans hs) F
  have hint₀ : ∫ z, dbar χ₀ z ∂μD ρ = 0 := by
    rw [integral_disc_eq_integral fun z hz => dbar_eq_zero_of_notMem fun h => hz (hs (hs₀ h)),
      integral_dbar_eq_zero h₀ hc₀]
  have hint₂ : ∫ z, dbar ψ₂ z ∂μD ρ = 0 := by
    rw [integral_disc_eq_integral fun z hz => dbar_eq_zero_of_notMem fun h => hz (hs (hs₂ h)),
      integral_dbar_eq_zero h₂ hc₂]
  -- bounds for integrability
  obtain ⟨C₀, hC₀⟩ := exists_bound_dbar h₀ hc₀
  obtain ⟨C₁, hC₁⟩ := exists_bound_dz h₁ hc₁
  obtain ⟨C₂, hC₂⟩ := exists_bound_dbar h₂ hc₂
  obtain ⟨Cψ, hCψ⟩ := h₂.continuous.bounded_above_of_compact_support hc₂
  obtain ⟨Cφ, hCφ⟩ := (hcE.continuous.mul hφ1.continuous).bounded_above_of_compact_support
    (hc.mul_left (f := fun z => conj (E z)))
  have hm₀ : Measurable (dbar χ₀) := (continuous_dbar h₀).measurable
  have hm₁ : Measurable (dz ψ₁) := (continuous_dz h₁).measurable
  have hm₂ : Measurable (dbar ψ₂) := (continuous_dbar h₂).measurable
  have hmψ : Measurable ψ₂ := h₂.continuous.measurable
  have hmP : Measurable fun z => q z * ψ₂ z := hq.mul hmψ
  have hP : ∀ z, ‖q z * ψ₂ z‖ ≤ Q * Cψ := fun z => by
    rw [norm_mul]; exact mul_le_mul (hQ z) (hCψ z) (norm_nonneg _) Q.2
  have hmR : Measurable fun z => q z * (conj (E z) * φ z) :=
    hq.mul (hcE.continuous.mul hφ1.continuous).measurable
  have hR : ∀ z, ‖q z * (conj (E z) * φ z)‖ ≤ Q * Cφ := fun z => by
    rw [norm_mul]; exact mul_le_mul (hQ z) (hCφ z) (norm_nonneg _) Q.2
  -- `∫ G ψ₁ = ∫ D ∂̄ψ₂`
  have hGψ : ∫ z, G z * ψ₁ z ∂μD ρ = ∫ z, D z * dbar ψ₂ z ∂μD ρ := by
    refine integral_congr_ae ?_
    filter_upwards [mulOp_ae_eq (measurable_outerMult z₀ σ hχm) (norm_outerMult_le z₀ σ hCχ) D]
      with z hz
    rw [hz, hdb₂, hψ₁, outerMult]
    dsimp only
    by_cases hzφ : z ∈ tsupport φ
    · rw [hχ1 z hzφ]
      linear_combination (D z * dbar φ z) * bukhgeimPhase_mul_conj_cgoExp z₀ σ z
    · rw [dbar_eq_zero_of_notMem hzφ]; ring
  -- `∫ D ∂̄ψ₂ = -∫ F ψ₂`
  have hDψ : ∫ z, D z * dbar ψ₂ z ∂μD ρ = -∫ z, F z * ψ₂ z ∂μD ρ := by
    have hi1 : Integrable (fun z => dbarInv ρ F z * dbar ψ₂ z) (μD ρ) :=
      integrable_lp_mul_bdd hm₂ hC₂
    have hi2 : Integrable (fun z => c * dbar ψ₂ z) (μD ρ) :=
      (integrable_of_bdd hm₂ hC₂).const_mul c
    have e : ∫ z, D z * dbar ψ₂ z ∂μD ρ =
        ∫ z, (dbarInv ρ F z * dbar ψ₂ z - c * dbar ψ₂ z) ∂μD ρ := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (dbarInv ρ F) (c • oneLp ρ), Lp.coeFn_smul c (oneLp ρ),
        oneLp_ae_eq ρ] with z h1 h2 h3
      rw [hD, h1, Pi.sub_apply, h2, Pi.smul_apply, h3, smul_eq_mul]; ring
    rw [e, integral_sub hi1 hi2, integral_const_mul, hint₂, hw₂]; ring
  -- `∫ F ψ₂ = -(1/4) ∫ q (E + Ē W) φ`
  have hFψ : ∫ z, F z * ψ₂ z ∂μD ρ = -(1 / 4 : ℂ) *
      ∫ z, (q z * ψ₂ z + W z * (q z * (conj (E z) * φ z))) ∂μD ρ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (qLp hq hQ ρ) V, qLp_ae_eq hq hQ (ρ := ρ),
      mulOp_ae_eq (measurable_innerMult z₀ σ hq) (norm_innerMult_le z₀ σ hQ) W] with z h1 h2 h3
    rw [hF, h1, Pi.add_apply, h2, h3, innerMult, hψ₂]
    dsimp only
    linear_combination (-(1 / 4 : ℂ) * q z * W z * φ z) * bukhgeimPhase_neg_mul_cgoExp z₀ σ z
  -- assembly
  have hpt : ∀ z, (E z + conj (E z) * W z) * (Δ φ z + q z * φ z) =
      (4 * dbar χ₀ z + 4 * (W z * dz ψ₁ z)) +
        (q z * ψ₂ z + W z * (q z * (conj (E z) * φ z))) := fun z => by
    rw [hdb₀, hdz₁, hψ₂]
    dsimp only
    have e1 := laplacian_eq_four_dz_dbar hφ z
    have e2 := laplacian_eq_four_dbar_dz hφ z
    linear_combination (E z) * e2 + (conj (E z) * W z) * e1 - (conj (E z) * W z) * e2
      + (conj (E z) * W z) * e2
  simp_rw [hpt]
  have i₀ : Integrable (dbar χ₀) (μD ρ) := integrable_of_bdd hm₀ hC₀
  have i₁ : Integrable (fun z => W z * dz ψ₁ z) (μD ρ) := integrable_lp_mul_bdd hm₁ hC₁
  have iP : Integrable (fun z => q z * ψ₂ z) (μD ρ) := integrable_of_bdd hmP hP
  have iR : Integrable (fun z => W z * (q z * (conj (E z) * φ z))) (μD ρ) :=
    integrable_lp_mul_bdd hmR hR
  have hi₁ : Integrable (fun z => 4 * dbar χ₀ z + 4 * (W z * dz ψ₁ z)) (μD ρ) :=
    (i₀.const_mul 4).add (i₁.const_mul 4)
  have hi₂ : Integrable (fun z => q z * ψ₂ z + W z * (q z * (conj (E z) * φ z))) (μD ρ) :=
    iP.add iR
  rw [integral_add hi₁ hi₂, integral_add (i₀.const_mul 4) (i₁.const_mul 4), integral_const_mul,
    integral_const_mul,
    hint₀, hw₁, hGψ, hDψ, hFψ]
  ring

end PDE

/-! ### The packaged CGO solution -/

section CGO

/-- **Bounded-contrast CGO solutions** (rung R4b). Let `q` be measurable with `|q| ≤ Q`, `χ`
smooth with `|χ| ≤ Cχ`, `|∂χ| ≤ C'χ`, vanishing outside `{|z| ≤ r}`, `r < ρ`, and `b > 2`. For
every `σ` with `|σ| ≥ neumannThreshold`, every centre `z₀` and every constant `c`, the remainder
`W = neumannSol` has `|W| ≤ 2 initSup |σ|^{-1/2}` a.e. and
`‖W‖_{L²(D_ρ)} ≤ (initL2 + 2 initSup stepL2) |σ|^{-6/11}`, and
`u = e^{σ(z-z₀)²} + e^{σ conj (z-z₀)²} W` solves `(Δ + q) u = 0` weakly on `D_ρ ∩ {χ = 1}`. -/
theorem neumannSol_cgo {ρ r : ℝ} (hρ : 0 < ρ) (hrρ : r < ρ) {q : ℂ → ℂ} (hq : Measurable q)
    {Q : ℝ≥0} (hQ : ∀ z, ‖q z‖ ≤ Q) {χ : ℂ → ℂ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχs : ∀ z, r < ‖z‖ → χ z = 0) {Cχ : ℝ≥0} (hCχ : ∀ z, ‖χ z‖ ≤ Cχ) {C'χ : ℝ}
    (hC'χ : ∀ z, ‖dz χ z‖ ≤ C'χ) {b : ℝ} (hb : 2 < b) {σ : ℝ}
    (hσ : neumannThreshold ρ b Cχ C'χ Q ≤ |σ|) (z₀ c : ℂ) :
    (∀ᵐ z ∂μD ρ, ‖(neumannSol z₀ hq hQ hχ hCχ c σ ρ : ℂ → ℂ) z‖ ≤
        2 * initSup ρ b Cχ C'χ Q c * |σ| ^ (-(1 / 2 : ℝ))) ∧
      ‖neumannSol z₀ hq hQ hχ hCχ c σ ρ‖ ≤
        (initL2 ρ Cχ C'χ Q c + 2 * initSup ρ b Cχ C'χ Q c * stepL2 ρ Cχ C'χ Q) *
          |σ| ^ (-(6 / 11 : ℝ)) ∧
      ∀ φ : ℂ → ℂ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ disc ρ →
        (∀ z ∈ tsupport φ, χ z = 1) →
        ∫ z, (cgoExp z₀ σ z + conj (cgoExp z₀ σ z) * neumannSol z₀ hq hQ hχ hCχ c σ ρ z) *
          (Δ φ z + q z * φ z) ∂μD ρ = 0 := by
  obtain ⟨h1, h2, h3⟩ := neumannSol_spec hρ hrρ hq hQ hχ hχs hCχ hC'χ hb hσ z₀ c
  exact ⟨h2, h3, fun φ hφ hc hs hχ1 =>
    neumann_cgo_weak_pde z₀ σ hq hQ hχ.continuous.measurable hCχ c h1 hφ hc hs hχ1⟩

end CGO

/-! ### Continuity in the centre -/

section Continuity

/-- A multiplier difference is bounded by the a.e. sup of the symbol difference. -/
theorem norm_mulOp_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {g h : α → ℂ}
    (hg : Measurable g) {M : ℝ≥0} (hM : ∀ z, ‖g z‖ ≤ M) (hh : Measurable h) {N : ℝ≥0}
    (hN : ∀ z, ‖h z‖ ≤ N) {ε : ℝ} (hε : 0 ≤ ε) (hgh : ∀ᵐ z ∂μ, ‖g z - h z‖ ≤ ε) :
    ‖(mulOp hg hM - mulOp hh hN : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)‖ ≤ ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun f => ?_
  have hae : ((mulOp hg hM - mulOp hh hN : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) f : α → ℂ) =ᵐ[μ]
      fun z => (g z - h z) * f z := by
    filter_upwards [Lp.coeFn_sub (mulOp hg hM f) (mulOp hh hN f), mulOp_ae_eq hg hM f,
      mulOp_ae_eq hh hN f] with z h1 h2 h3
    rw [FunLike.coe_sub, Pi.sub_apply, h1, Pi.sub_apply, h2, h3]; ring
  have hb : eLpNorm (fun z => (g z - h z) * f z) 2 μ ≤ ENNReal.ofReal ε * eLpNorm f 2 μ :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := (f : α → ℂ))
      ((hg.sub hh).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
      (by filter_upwards [hgh] with z hz; rw [Pi.mul_apply, Pi.sub_apply, norm_mul]
          exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)) 2
  rw [Lp.norm_def, eLpNorm_congr_ae hae, Lp.norm_def, ← ENNReal.toReal_ofReal hε,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) hb

/-- **The phase is Lipschitz in the centre**:
`|e^{2iσψ_{z₀}} - e^{2iσψ_{z₁}}| ≤ 2|σ| (2|ζ| + |z₀| + |z₁|) |z₀ - z₁|`. -/
theorem norm_bukhgeimPhase_sub_le (σ : ℝ) (z₀ z₁ ζ : ℂ) :
    ‖bukhgeimPhase z₀ σ ζ - bukhgeimPhase z₁ σ ζ‖ ≤
      2 * |σ| * (2 * ‖ζ‖ + ‖z₀‖ + ‖z₁‖) * ‖z₀ - z₁‖ := by
  set x := 2 * σ * ((ζ - z₀) ^ 2).im
  set y := 2 * σ * ((ζ - z₁) ^ 2).im
  have ex : bukhgeimPhase z₀ σ ζ = Complex.exp ((x : ℂ) * I) := rfl
  have ey : bukhgeimPhase z₁ σ ζ = Complex.exp ((y : ℂ) * I) := rfl
  have e : bukhgeimPhase z₀ σ ζ - bukhgeimPhase z₁ σ ζ =
      bukhgeimPhase z₁ σ ζ * (Complex.exp (I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [ex, ey, mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [e, norm_mul, norm_bukhgeimPhase, one_mul]
  refine norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  have hxy : x - y = 2 * σ * ((ζ - z₀) ^ 2 - (ζ - z₁) ^ 2).im := by
    simp only [x, y, Complex.sub_im]; ring
  have hfac : (ζ - z₀) ^ 2 - (ζ - z₁) ^ 2 = (z₁ - z₀) * (2 * ζ - z₀ - z₁) := by ring
  rw [Real.norm_eq_abs, hxy, abs_mul, abs_mul, abs_two, hfac]
  have h1 : |((z₁ - z₀) * (2 * ζ - z₀ - z₁)).im| ≤ ‖z₀ - z₁‖ * (2 * ‖ζ‖ + ‖z₀‖ + ‖z₁‖) := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, norm_sub_rev]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖2 * ζ - z₀ - z₁‖ ≤ ‖2 * ζ - z₀‖ + ‖z₁‖ := norm_sub_le _ _
      _ ≤ ‖2 * ζ‖ + ‖z₀‖ + ‖z₁‖ := by gcongr; exact norm_sub_le _ _
      _ = _ := by rw [norm_mul]; norm_num
  calc 2 * |σ| * |((z₁ - z₀) * (2 * ζ - z₀ - z₁)).im|
      ≤ 2 * |σ| * (‖z₀ - z₁‖ * (2 * ‖ζ‖ + ‖z₀‖ + ‖z₁‖)) := by gcongr
    _ = _ := by ring

/-- A family of multipliers whose symbols are locally Lipschitz in the parameter (a.e.) is
continuous in operator norm. -/
theorem continuous_mulOp_of_lipschitz {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : ℂ → α → ℂ} (hg : ∀ w, Measurable (g w)) {M : ℝ≥0} (hM : ∀ w z, ‖g w z‖ ≤ M)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hgL : ∀ w w', ∀ᵐ z ∂μ, ‖g w z - g w' z‖ ≤ (A + B * (‖w‖ + ‖w'‖)) * ‖w - w'‖) :
    Continuous fun w => (mulOp (hg w) (hM w) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) := by
  refine continuous_iff_continuousAt.2 fun w' => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun w => norm_nonneg _) (fun w => norm_mulOp_sub_le (hg w) (hM w)
    (hg w') (hM w') (by positivity) (hgL w w')) ?_
  have hc : Continuous fun w : ℂ => (A + B * (‖w‖ + ‖w'‖)) * ‖w - w'‖ := by fun_prop
  simpa using hc.tendsto w'

variable {ρ : ℝ} (hρ : 0 ≤ ρ) (σ : ℝ)
variable {q : ℂ → ℂ} (hq : Measurable q) {Q : ℝ≥0} (hQ : ∀ z, ‖q z‖ ≤ Q)
variable {χ : ℂ → ℂ} (hχm : Measurable χ) {Cχ : ℝ≥0} (hCχ : ∀ z, ‖χ z‖ ≤ Cχ)

omit hρ in
theorem ae_norm_bukhgeimPhase_sub_le (z₀ z₁ : ℂ) :
    ∀ᵐ ζ ∂μD ρ, ‖bukhgeimPhase z₀ σ ζ - bukhgeimPhase z₁ σ ζ‖ ≤
      (4 * |σ| * ρ + 2 * |σ| * (‖z₀‖ + ‖z₁‖)) * ‖z₀ - z₁‖ := by
  filter_upwards [ae_restrict_mem (μ := volume) (s := disc ρ) measurableSet_ball] with ζ hζ
  refine (norm_bukhgeimPhase_sub_le σ z₀ z₁ ζ).trans (le_of_eq_of_le rfl ?_)
  have hζ' : ‖ζ‖ ≤ ρ := by
    have := Metric.mem_ball.1 hζ; rw [dist_zero_right] at this; exact this.le
  have := norm_nonneg (z₀ - z₁)
  have : 2 * |σ| * (2 * ‖ζ‖ + ‖z₀‖ + ‖z₁‖) ≤ 4 * |σ| * ρ + 2 * |σ| * (‖z₀‖ + ‖z₁‖) := by
    nlinarith [abs_nonneg σ]
  exact mul_le_mul_of_nonneg_right this (norm_nonneg _)

include hρ in
/-- `z₀ ↦ (U ↦ e^{-2iσψ_{z₀}}(-q/4) U)` is continuous in operator norm. -/
theorem continuous_mulOp_innerMult :
    Continuous fun z₀ => (mulOp (measurable_innerMult z₀ σ hq) (norm_innerMult_le z₀ σ hQ) :
      Lp ℂ 2 (μD ρ) →L[ℂ] Lp ℂ 2 (μD ρ)) := by
  refine continuous_mulOp_of_lipschitz _ _ (A := Q * (4 * |-σ| * ρ)) (B := Q * (2 * |-σ|))
    (by positivity) (by positivity) fun w w' => ?_
  filter_upwards [ae_norm_bukhgeimPhase_sub_le (ρ := ρ) (-σ) w w'] with z hz
  rw [innerMult, innerMult, ← sub_mul, norm_mul, mul_comm]
  have hq4 : ‖-(1 / 4 : ℂ) * q z‖ ≤ Q := by
    rw [norm_mul]; norm_num; linarith [hQ z, norm_nonneg (q z)]
  calc ‖-(1 / 4 : ℂ) * q z‖ * ‖bukhgeimPhase w (-σ) z - bukhgeimPhase w' (-σ) z‖
      ≤ Q * ((4 * |-σ| * ρ + 2 * |-σ| * (‖w‖ + ‖w'‖)) * ‖w - w'‖) :=
        mul_le_mul hq4 hz (norm_nonneg _) Q.2
    _ = _ := by ring

include hρ in
/-- `z₀ ↦ (U ↦ e^{2iσψ_{z₀}} χ U)` is continuous in operator norm. -/
theorem continuous_mulOp_outerMult :
    Continuous fun z₀ => (mulOp (measurable_outerMult z₀ σ hχm) (norm_outerMult_le z₀ σ hCχ) :
      Lp ℂ 2 (μD ρ) →L[ℂ] Lp ℂ 2 (μD ρ)) := by
  refine continuous_mulOp_of_lipschitz _ _ (A := Cχ * (4 * |σ| * ρ)) (B := Cχ * (2 * |σ|))
    (by positivity) (by positivity) fun w w' => ?_
  filter_upwards [ae_norm_bukhgeimPhase_sub_le (ρ := ρ) σ w w'] with z hz
  rw [outerMult, outerMult, ← sub_mul, norm_mul, mul_comm]
  calc ‖χ z‖ * ‖bukhgeimPhase w σ z - bukhgeimPhase w' σ z‖
      ≤ Cχ * ((4 * |σ| * ρ + 2 * |σ| * (‖w‖ + ‖w'‖)) * ‖w - w'‖) :=
        mul_le_mul (hCχ z) hz (norm_nonneg _) Cχ.2
    _ = _ := by ring

include hρ in
/-- **The Neumann operator is continuous in the centre**, in operator norm on `L²(D_ρ)`. -/
theorem continuous_neumannOp :
    Continuous fun z₀ => neumannOp z₀ σ hq hQ hχm hCχ ρ :=
  continuous_const.clm_comp ((continuous_mulOp_outerMult hρ σ hχm hCχ).clm_comp
    (continuous_const.clm_comp (continuous_mulOp_innerMult hρ σ hq hQ)))

include hρ in
/-- **The initial correction is jointly continuous** in the centre and the constant. -/
theorem continuous_neumannInit :
    Continuous fun p : ℂ × ℂ => neumannInit p.1 σ hq hQ hχm hCχ ρ p.2 :=
  continuous_const.clm_apply (((continuous_mulOp_outerMult hρ σ hχm hCχ).comp
    continuous_fst).clm_apply (continuous_const.sub (continuous_snd.smul continuous_const)))

omit hρ in
/-- The initial correction is affine in the constant. -/
theorem neumannInit_affine (z₀ c : ℂ) :
    neumannInit z₀ σ hq hQ hχm hCχ ρ c = (1 - c) • neumannInit z₀ σ hq hQ hχm hCχ ρ 0 +
      c • neumannInit z₀ σ hq hQ hχm hCχ ρ 1 := by
  simp only [neumannInit, ← map_smul, ← map_add]
  congr 2
  rw [zero_smul, sub_zero, one_smul, smul_sub, sub_smul, one_smul]
  abel

end Continuity

section SolContinuity
variable {ρ r : ℝ} (hρ : 0 < ρ) (hrρ : r < ρ) {q : ℂ → ℂ} (hq : Measurable q)
  {Q : ℝ≥0} (hQ : ∀ z, ‖q z‖ ≤ Q) {χ : ℂ → ℂ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
  (hχs : ∀ z, r < ‖z‖ → χ z = 0) {Cχ : ℝ≥0} (hCχ : ∀ z, ‖χ z‖ ≤ Cχ) {C'χ : ℝ}
  (hC'χ : ∀ z, ‖dz χ z‖ ≤ C'χ) {b : ℝ} (hb : 2 < b) {σ : ℝ}
  (hσ : neumannThreshold ρ b Cχ C'χ Q ≤ |σ|)
include hρ hrρ hχs hC'χ hb hσ

/-- **The remainder is affine in the constant**: `W_c = (1 - c) W_0 + c W_1`. -/
theorem neumannSol_affine (z₀ c : ℂ) :
    neumannSol z₀ hq hQ hχ hCχ c σ ρ = (1 - c) • neumannSol z₀ hq hQ hχ hCχ 0 σ ρ +
      c • neumannSol z₀ hq hQ hχ hCχ 1 σ ρ := by
  have h1 : 1 ≤ |σ| := (le_max_left _ _).trans hσ
  have hσ0 : σ ≠ 0 := fun h => by rw [h, abs_zero] at h1; linarith
  have hsmall := small_of_threshold hσ
  have s0 := summable_iterate z₀ hq hQ hχ hCχ 0 hρ hrρ hχs hC'χ hb hσ0 hsmall
  have s1 := summable_iterate z₀ hq hQ hχ hCχ 1 hρ hrρ hχs hC'χ hb hσ0 hsmall
  unfold neumannSol
  rw [← s0.tsum_const_smul, ← s1.tsum_const_smul, ← (s0.const_smul _).tsum_add
    (s1.const_smul _)]
  refine tsum_congr fun n => ?_
  rw [neumannInit_affine σ hq hQ hχ.continuous.measurable hCχ z₀ c, map_add, map_smul, map_smul]

/-- **Continuity of the remainder in the centre** (fixed constant `c`). -/
theorem continuous_neumannSol_centre (c : ℂ) :
    Continuous fun z₀ => neumannSol z₀ hq hQ hχ hCχ c σ ρ := by
  have h1 : 1 ≤ |σ| := (le_max_left _ _).trans hσ
  have hσ0 : σ ≠ 0 := fun h => by rw [h, abs_zero] at h1; linarith
  have hsmall := small_of_threshold hσ
  have hS := continuous_neumannOp hρ.le σ hq hQ hχ.continuous.measurable hCχ
  have hB : Continuous fun z₀ => neumannInit z₀ σ hq hQ hχ.continuous.measurable hCχ ρ c :=
    continuous_const.clm_apply ((continuous_mulOp_outerMult hρ.le σ hχ.continuous.measurable
      hCχ).clm_apply continuous_const)
  have hf : ∀ n : ℕ, Continuous fun z₀ =>
      (neumannOp z₀ σ hq hQ hχ.continuous.measurable hCχ ρ ^ n)
        (neumannInit z₀ σ hq hQ hχ.continuous.measurable hCχ ρ c) := fun n => by
    exact (hS.pow n).clm_apply hB
  unfold neumannSol
  refine continuous_tsum hf ((summable_geometric_two).mul_left
      ((μD ρ univ).toReal ^ (1 / 2 : ℝ) * (initSup ρ b Cχ C'χ Q c * |σ| ^ (-(1 / 2 : ℝ)))))
    fun n z₀ => ?_
  have h := norm_iterate_le z₀ hq hQ hχ hCχ c hρ hrρ hχs hC'χ hb hσ0 hsmall n
  exact h

/-- **Joint continuity of the remainder** in the centre and the constant: `(z₀, c) ↦ W_{z₀,c}`
is continuous into `L²(D_ρ)` for `|σ| ≥ neumannThreshold`. In particular
`z₀ ↦ W_{z₀, c(z₀)}` is continuous for continuous `c`, and every pairing `∫ f W_{z₀, c(z₀)}` is
measurable in `z₀` for measurable `c`. -/
theorem continuous_neumannSol :
    Continuous fun p : ℂ × ℂ => neumannSol p.1 hq hQ hχ hCχ p.2 σ ρ := by
  have h0 := (continuous_neumannSol_centre hρ hrρ hq hQ hχ hχs hCχ hC'χ hb hσ 0).comp
    (continuous_fst : Continuous fun p : ℂ × ℂ => p.1)
  have h1 := (continuous_neumannSol_centre hρ hrρ hq hQ hχ hχs hCχ hC'χ hb hσ 1).comp
    (continuous_fst : Continuous fun p : ℂ × ℂ => p.1)
  have e : (fun p : ℂ × ℂ => neumannSol p.1 hq hQ hχ hCχ p.2 σ ρ) = fun p =>
      (1 - p.2) • neumannSol p.1 hq hQ hχ hCχ 0 σ ρ + p.2 • neumannSol p.1 hq hQ hχ hCχ 1 σ ρ :=
    funext fun p => neumannSol_affine hρ hrρ hq hQ hχ hχs hCχ hC'χ hb hσ p.1 p.2
  rw [e]
  exact ((continuous_const.sub continuous_snd).smul h0).add (continuous_snd.smul h1)

end SolContinuity

end MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D

end
