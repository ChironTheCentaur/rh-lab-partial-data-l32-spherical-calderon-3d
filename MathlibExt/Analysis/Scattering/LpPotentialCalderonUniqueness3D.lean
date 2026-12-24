/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LpPotentialCalderon3D
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Calderón uniqueness for `L^{3/2}` potentials in 3D from Cauchy data, unconditional (AH97a)

**Main theorem** (`calderon_uniqueness_L32`). Let `q₁, q₂ ∈ L^{3/2}(ℝ³)` vanish a.e. off
`B = closedBall 0 R`. If every very weak solution of `(-Δ + q₁) u = 0` agrees a.e. outside `B`
with a very weak solution of `(-Δ + q₂) u = 0` (`ExteriorDataSubset R q₁ q₂`), then `q₁ = q₂`.
The data are exterior Cauchy data (solutions restricted to the complement of `B`), not a
Dirichlet-to-Neumann map. The standard form, equality of the exterior Cauchy data sets
`exteriorCauchyData R q`, is `calderon_uniqueness_L32_of_cauchyData_eq`.
No hypothesis is named: no smallness, no `H¹` regularity, no assumed CGO bounds.

The proof (Sylvester-Uhlmann with Jerison-Kenig `L^p` CGOs):

* `LpPotentialCalderon3D` (rungs 1-2): the weak Alessandrini identity
  `∫ (q₁ - q₂) u₁ v = 0`, and the CGO `e^{x·ζ}(1 + ψ)` of `FaddeevCGOBall3D` is a very weak
  solution.
* Rung 3 (here): rotations. `Δ` commutes with linear isometries (`laplacian_comp_isometry`), so
  very weak solutions for `q ∘ O` rotate back to very weak solutions for `q`
  (`IsVWSol.comp_rot_symm`). The CGO operator bound `‖S_τ‖ ≤ 1/2` holds from one `τ₀` for every
  rotated potential `q ∘ O` (`exists_tau_norm_cgoBallOp_rot_le`), with the bounds
  `‖ψ‖₆ ≤ 64 S² ‖q_B‖` and `‖1_B ψ‖_{6/5} ≤ 2 ‖G_τ‖_{L¹(B_{2R})} ‖q_B‖`
  (`exists_psi_of_norm_le`).
* Rung 4 (here): for a frequency `ξ` and large `τ`, two frames
  `(a, (ξ/2 + κb)/τ)` and `(-a, (ξ/2 - κb)/τ)`, `κ = √(τ² - |ξ|²/4)` (`exists_frames`), give
  CGO phases multiplying to `e^{-i x·ξ}` (`cgo_phase_mul`). The remainder is bounded by
  Hölder only, after splitting `q₁ - q₂` into an `L^{3/2}`-small part and a bounded part
  (`lintegral_split_le`), so `∫ e^{-i x·ξ} (q₁ - q₂) = 0` (`fourier_sub_eq_zero`). Fourier
  injectivity on `L¹` (`ae_eq_zero_of_fourier_eq_zero`, by Schwartz duality and
  `ae_eq_zero_of_integral_contDiff_smul_eq_zero`) finishes.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal Convolution Laplacian Pointwise InnerProductSpace FourierTransform
  SchwartzMap
open MathlibExt.Analysis.Scattering.JerisonKenigLpResolventCalderon3D
open MathlibExt.Analysis.Scattering.FaddeevKernelFundamental3D
open MathlibExt.Analysis.Scattering.FaddeevResolventLp3D
open MathlibExt.Analysis.Scattering.FaddeevCGOBall3D
open MathlibExt.Analysis.Scattering.LpPotentialCalderon3D

namespace MathlibExt.Analysis.Scattering.LpPotentialCalderonUniqueness3D

section Fourier

theorem ae_eq_zero_of_fourier_eq_zero {f : R3 → ℂ} (hf : Integrable f)
    (h : ∀ ξ : R3, ∫ x, Complex.exp (-(Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) * f x = 0) :
    f =ᵐ[volume] 0 := by
  have hF : ∀ w : R3, 𝓕 f w = 0 := by
    intro w
    rw [Real.fourier_eq']
    convert h ((2 * π) • w) using 3 with x
    rw [inner_smul_right]
    congr 2; push_cast; ring
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable fun g hg hgs => ?_
  set G : 𝓢(R3, ℂ) := (hgs.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  set H : 𝓢(R3, ℂ) := 𝓕⁻ G
  have hFH : 𝓕 H = G := FourierTransform.fourier_fourierInv_eq G
  have key := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume)
    (L := innerₗ R3) (e := Real.fourierChar) continuous_fourierChar continuous_inner hf
    H.integrable
  have h1 : ∀ ξ, VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ R3) f ξ = 0 :=
    fun ξ => hF ξ
  simp only [h1, zero_smul, integral_zero] at key
  have h2 : ∀ x, VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ R3).flip H x
      = g x := by
    intro x
    have : (innerₗ R3).flip = innerₗ R3 := by
      ext a b; simp
    rw [this]
    have := congrFun (congrArg (fun F : 𝓢(R3, ℂ) => (F : R3 → ℂ)) hFH) x
    rw [SchwartzMap.fourier_coe] at this
    exact this
  simp only [h2] at key
  rw [key]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [Complex.real_smul, mul_comm]
end Fourier

section Rotation

variable (O : R3 ≃ₗᵢ[ℝ] R3)

theorem laplacian_comp_isometry {φ : R3 → ℂ} (hφ : ContDiff ℝ 2 φ) (x : R3) :
    Δ (φ ∘ O) x = Δ φ (O x) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e3,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (e3.map O)]
  simp only
  congr 1; funext i
  rw [show (φ ∘ O) = φ ∘ (O.toContinuousLinearEquiv : R3 →L[ℝ] R3) from rfl,
    ContinuousLinearMap.iteratedFDeriv_comp_right _ hφ x le_rfl]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, OrthonormalBasis.map_apply]
  congr 1; funext j; fin_cases j <;> rfl

theorem measurePreserving_rot : MeasurePreserving O volume volume := O.measurePreserving

theorem preimage_closedBall_rot (r : ℝ) :
    O ⁻¹' Metric.closedBall (0 : R3) r = Metric.closedBall 0 r := by
  ext x; simp

theorem IsTest.comp_rot {φ : R3 → ℂ} (hφ : IsTest φ) : IsTest (φ ∘ O) :=
  ⟨hφ.1.comp O.contDiff, hφ.2.comp_homeomorph O.toHomeomorph⟩

theorem LocL6.comp_rot {u : R3 → ℂ} (hu : LocL6 u) : LocL6 (u ∘ O) := by
  intro r
  have h := ((measurePreserving_rot O).restrict_preimage
    (measurableSet_closedBall (x := (0 : R3)) (ε := r)))
  rw [preimage_closedBall_rot] at h
  exact (hu r).comp_measurePreserving h

theorem integral_comp_rot (G : R3 → ℂ) : ∫ x, G (O x) = ∫ x, G x :=
  (measurePreserving_rot O).integral_comp O.toHomeomorph.measurableEmbedding G

/-- Very weak solutions transform under rotations. -/
theorem IsVWSol.comp_rot_symm {q u : R3 → ℂ} (h : IsVWSol (q ∘ O) u) :
    IsVWSol q (u ∘ O.symm) := by
  refine ⟨LocL6.comp_rot O.symm h.1, fun φ hφ => ?_⟩
  have h2 := h.2 (φ ∘ O) (IsTest.comp_rot O hφ)
  rw [← integral_comp_rot O]
  refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans h2
  simp only [Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [laplacian_comp_isometry O (hφ.1.of_le (WithTop.coe_le_coe.2 le_top))]

theorem IsVWSol.congr_pot {q q' u : R3 → ℂ} (h : IsVWSol q u) (hq : q =ᵐ[volume] q') :
    IsVWSol q' u := by
  refine ⟨h.1, fun φ hφ => ?_⟩
  rw [← h.2 φ hφ]
  refine integral_congr_ae ?_
  filter_upwards [hq] with x hx
  rw [hx]

/-- The rotated potential `q ∘ O`, as an element of `L^{3/2}`. -/
def rotL (q : L32) : L32 := Lp.compMeasurePreserving O (measurePreserving_rot O) q

theorem rotL_ae (q : L32) : (rotL O q : R3 → ℂ) =ᵐ[volume] (q : R3 → ℂ) ∘ O :=
  Lp.coeFn_compMeasurePreserving q _

theorem rotL_vanish {q : L32} {R : ℝ}
    (hqB : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → q x = 0) :
    ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → rotL O q x = 0 := by
  have h := (measurePreserving_rot O).quasiMeasurePreserving.ae hqB
  filter_upwards [h, rotL_ae O q] with x hx hx2 hxB
  rw [hx2]; exact hx (by simpa using hxB)

end Rotation


section Uniform

/-- A small-plus-bounded split of a potential vanishing off the ball. -/
theorem exists_split {d : R3 → ℂ} {p : ℝ≥0∞} (hd : MemLp d p volume)
    {R : ℝ} (hdB : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → d x = 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ Q₁ Q₂ : R3 → ℂ, ∃ M : ℝ≥0, AEStronglyMeasurable Q₁ volume ∧
      AEStronglyMeasurable Q₂ volume ∧ (∀ x, d x = Q₁ x + Q₂ x) ∧ (∀ x, ‖Q₂ x‖ₑ ≤ M) ∧
      (∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → Q₂ x = 0) ∧
      eLpNorm Q₁ p volume ≤ ENNReal.ofReal ε := by
  obtain ⟨M, hM0, hMε⟩ := hd.eLpNorm_indicator_norm_ge_pos_le
    (ε := ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
  set S : Set R3 := {x | M ≤ ‖d x‖₊}
  have hS : NullMeasurableSet S volume :=
    nullMeasurableSet_le aemeasurable_const
      hd.aestronglyMeasurable.nnNorm.aemeasurable.coe_nnreal_real
  refine ⟨S.indicator d, Sᶜ.indicator d, M.toNNReal, hd.aestronglyMeasurable.indicator₀ hS,
    hd.aestronglyMeasurable.indicator₀ hS.compl,
    fun x => (indicator_self_add_compl_apply S _ x).symm, fun x => ?_, ?_, hMε⟩
  · by_cases hx : x ∈ S
    · simp [indicator_of_notMem (notMem_compl_iff.2 hx)]
    · rw [indicator_of_mem (mem_compl hx), ← ofReal_norm, ENNReal.ofReal_coe_nnreal.symm]
      simp only [S, mem_ofPred_eq, not_le] at hx
      exact ENNReal.ofReal_le_ofReal ((by exact_mod_cast hx.le : ‖d x‖ ≤ M).trans
        (Real.le_coe_toNNReal M))
  · filter_upwards [hdB] with x hx hxB
    simp only [indicator_apply]; split_ifs <;> simp [hx hxB]

/-- `‖S_τ‖ ≤ 1/2` from a split with both parts small. -/
theorem norm_cgoBallOp_le_half {τ : ℝ} (hτ : 0 ≤ τ) (q : L32) {R : ℝ}
    {Q₁ Q₂ : R3 → ℂ} (hQ₁ : AEStronglyMeasurable Q₁ volume) (hQ₂ : AEStronglyMeasurable Q₂ volume)
    (hsplit : ∀ᵐ x ∂volume, q x = Q₁ x + Q₂ x) {M : ℝ≥0} (hM : ∀ᵐ x ∂volume, ‖Q₂ x‖ₑ ≤ M)
    (hQ₂B : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → Q₂ x = 0)
    (h1 : eLpNorm Q₁ (3 / 2) volume * ((32 * gnsConst ^ 2 : ℝ≥0) : ℝ≥0∞) ≤ 1 / 4)
    (h2 : (M : ℝ≥0∞) * ∫⁻ t in Metric.closedBall (0 : R3) (2 * R), ‖faddeevKernel3D τ t‖ₑ ≤
      1 / 4) :
    ‖cgoBallOp hτ q R‖ ≤ 1 / 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  have hE := eLpNorm_cgoBallOp_le hτ q hQ₁ hQ₂ hsplit hM hQ₂B v
  have hc : eLpNorm Q₁ (3 / 2) volume * ((32 * gnsConst ^ 2 : ℝ≥0) : ℝ≥0∞) +
      (M : ℝ≥0∞) * ∫⁻ t in Metric.closedBall (0 : R3) (2 * R), ‖faddeevKernel3D τ t‖ₑ ≤
      1 / 2 := by
    calc _ ≤ 1 / 4 + 1 / 4 := add_le_add h1 h2
      _ = 1 / 2 := by
          rw [ENNReal.div_add_div_same, ENNReal.div_eq_div_iff (by norm_num) (by norm_num)
            (by norm_num) (by norm_num)]
          norm_num
  have hE2 : eLpNorm (cgoBallOp hτ q R v) (6 / 5) volume ≤ 1 / 2 * eLpNorm v (6 / 5) volume :=
    hE.trans (by gcongr)
  rw [Lp.norm_def, Lp.norm_def]
  calc (eLpNorm (cgoBallOp hτ q R v) (6 / 5) volume).toReal
      ≤ (1 / 2 * eLpNorm v (6 / 5) volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (Lp.memLp v).eLpNorm_ne_top) hE2
    _ = 1 / 2 * (eLpNorm v (6 / 5) volume).toReal := by
        rw [ENNReal.toReal_mul]; congr 1; simp

/-- **Uniform in the rotation**: one `τ₀` makes `‖S_τ‖ ≤ 1/2` for every rotated potential. -/
theorem exists_tau_norm_cgoBallOp_rot_le (q : L32) {R : ℝ}
    (hqB : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → q x = 0) :
    ∃ τ₀ : ℝ, 0 ≤ τ₀ ∧ ∀ (τ : ℝ) (hτ : 0 ≤ τ), τ₀ ≤ τ → ∀ O : R3 ≃ₗᵢ[ℝ] R3,
      ‖cgoBallOp hτ (rotL O q) R‖ ≤ 1 / 2 := by
  set C : ℝ≥0 := 32 * gnsConst ^ 2
  set ε : ℝ := 1 / (4 * ((C : ℝ) + 1)) with hε_def
  have hε : 0 < ε := by positivity
  obtain ⟨Q₁, Q₂, M, hQ₁, hQ₂, hsplit, hM, hQ₂B, hQ₁ε⟩ :=
    exists_split (Lp.memLp q) hqB hε
  have hJ := tendsto_lintegral_faddeevKernel3D_closedBall (2 * R)
  have hJ' := ENNReal.Tendsto.const_mul hJ (Or.inr (ENNReal.coe_ne_top (r := M)))
  rw [mul_zero] at hJ'
  have hev := (tendsto_order.1 hJ').2 (1 / 4) (by norm_num)
  obtain ⟨a, ha⟩ := eventually_atTop.1 hev
  refine ⟨max a 0, le_max_right _ _, fun τ hτ hτa O => ?_⟩
  have hO := measurePreserving_rot O
  have hQ₁C : eLpNorm (Q₁ ∘ O) (3 / 2) volume * (C : ℝ≥0∞) ≤ 1 / 4 := by
    rw [eLpNorm_comp_measurePreserving hQ₁ hO]
    calc eLpNorm Q₁ (3 / 2) volume * (C : ℝ≥0∞) ≤ ENNReal.ofReal ε * ENNReal.ofReal (C : ℝ) := by
          rw [ENNReal.ofReal_coe_nnreal]; gcongr
      _ = ENNReal.ofReal (ε * C) := (ENNReal.ofReal_mul hε.le).symm
      _ ≤ ENNReal.ofReal (1 / 4) := by
          apply ENNReal.ofReal_le_ofReal
          rw [hε_def, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
          linarith [C.coe_nonneg]
      _ = 1 / 4 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  refine norm_cgoBallOp_le_half hτ (rotL O q) (Q₁ := Q₁ ∘ O) (Q₂ := Q₂ ∘ O)
    (hQ₁.comp_measurePreserving hO) (hQ₂.comp_measurePreserving hO) ?_
    (Eventually.of_forall fun x => hM (O x)) ?_ hQ₁C (ha τ ((le_max_left _ _).trans hτa)).le
  · filter_upwards [rotL_ae O q] with x hx
    rw [hx]; exact hsplit (O x)
  · have h := hO.quasiMeasurePreserving.ae hQ₂B
    filter_upwards [h] with x hx hxB
    exact hx (by simpa using hxB)

/-- The CGO correction from `‖S_τ‖ ≤ 1/2`: existence and the two bounds of
`exists_tau_cgo_psi`. -/
theorem exists_psi_of_norm_le {τ : ℝ} (hτ : 0 ≤ τ) {q : L32} {R : ℝ}
    (hqB : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → q x = 0)
    (hSn : ‖cgoBallOp hτ q R‖ ≤ 1 / 2) :
    ∃ ψ : L6, ψ = faddeevResolventOp hτ (potBall q R + mulPot q ψ) ∧
      ‖ψ‖ ≤ 64 * (gnsConst : ℝ) ^ 2 * ‖potBall q R‖ ∧
      eLpNorm ((Metric.closedBall (0 : R3) R).indicator ψ) (6 / 5) volume ≤
        2 * (∫⁻ t in Metric.closedBall (0 : R3) (2 * R), ‖faddeevKernel3D τ t‖ₑ) *
          eLpNorm (potBall q R) (6 / 5) volume := by
  set S := cgoBallOp hτ q R
  set e : L6 := indicatorConstLp 6 (measurableSet_closedBall (x := (0 : R3)) (ε := R))
    (measure_closedBall_lt_top (μ := (volume : Measure R3))).ne (1 : ℂ)
  have hlt : ‖S‖ < 1 := hSn.trans_lt (by norm_num)
  obtain ⟨w, hw⟩ : ∃ w : L65, w - S w = potBall q R := by
    refine ⟨(↑(Units.oneSub S hlt)⁻¹ : L65 →L[ℂ] L65) (potBall q R), ?_⟩
    have h := congrArg (fun A : L65 →L[ℂ] L65 => A (potBall q R))
      (Units.mul_inv (Units.oneSub S hlt))
    simpa [Units.val_oneSub] using h
  have hwB : ballProj R w = w := by
    have : w = mulPot q (e + faddeevResolventOp hτ (ballProj R w)) := by
      rw [map_add]
      change w = potBall q R + S w
      rw [← hw, sub_add_cancel]
    rw [this, ballProj_mulPot hqB]
  set ψ : L6 := faddeevResolventOp hτ w
  have hψ : ψ = faddeevResolventOp hτ (potBall q R + mulPot q ψ) := by
    have : mulPot q ψ = S w := by
      change mulPot q (faddeevResolventOp hτ w) = mulPot q (faddeevResolventOp hτ (ballProj R w))
      rw [hwB]
    rw [this, ← hw, sub_add_cancel]
  refine ⟨ψ, hψ, ?_⟩
  set v : L65 := potBall q R + mulPot q ψ
  have hvB : ballProj R v = v := by
    have : v = mulPot q (e + ψ) := by rw [map_add]; rfl
    rw [this, ballProj_mulPot hqB]
  have hv : v = potBall q R + cgoBallOp hτ q R v := by
    conv_lhs => rw [show v = potBall q R + mulPot q ψ from rfl, hψ]
    rw [cgoBallOp_apply, hvB]
  have hvn := norm_le_of_eq_add _ hSn (by norm_num) hv
  have hvn2 : ‖v‖ ≤ 2 * ‖potBall q R‖ := by
    calc ‖v‖ ≤ ‖potBall q R‖ / (1 - 1 / 2) := hvn
      _ = 2 * ‖potBall q R‖ := by ring
  constructor
  · rw [hψ]
    calc ‖faddeevResolventOp hτ v‖ ≤ ‖faddeevResolventOp hτ‖ * ‖v‖ :=
          (faddeevResolventOp hτ).le_opNorm v
      _ ≤ 32 * (gnsConst : ℝ) ^ 2 * (2 * ‖potBall q R‖) := by
          gcongr; exact norm_faddeevResolventOp_le hτ
      _ = 64 * (gnsConst : ℝ) ^ 2 * ‖potBall q R‖ := by ring
  · have hE : eLpNorm v (6 / 5) volume ≤ 2 * eLpNorm (potBall q R) (6 / 5) volume := by
      refine (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top v)
        (ENNReal.mul_ne_top (by simp) (Lp.eLpNorm_ne_top (potBall q R)))).1 ?_
      rw [ENNReal.toReal_mul, ← Lp.norm_def, ← Lp.norm_def]
      simpa using hvn2
    rw [hψ]
    refine (eLpNorm_indicator_resolvent_le hτ hvB).trans ?_
    calc _ ≤ (∫⁻ t in Metric.closedBall (0 : R3) (2 * R), ‖faddeevKernel3D τ t‖ₑ) *
          (2 * eLpNorm (potBall q R) (6 / 5) volume) := by gcongr
      _ = _ := by ring

theorem eLpNorm_potBall_rotL {q : L32} {R : ℝ} (O : R3 ≃ₗᵢ[ℝ] R3)
    (hqB : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → q x = 0) :
    eLpNorm (potBall (rotL O q) R) (6 / 5) volume = eLpNorm (potBall q R) (6 / 5) volume := by
  rw [eLpNorm_congr_ae (potBall_ae (rotL_vanish O hqB)), eLpNorm_congr_ae (rotL_ae O q),
    eLpNorm_congr_ae (potBall_ae hqB)]
  exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable q) (measurePreserving_rot O)

theorem norm_potBall_rotL {q : L32} {R : ℝ} (O : R3 ≃ₗᵢ[ℝ] R3)
    (hqB : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → q x = 0) :
    ‖potBall (rotL O q) R‖ = ‖potBall q R‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_potBall_rotL O hqB]

end Uniform


section Frames

theorem norm_eq_one_of_inner {c : R3} (h : ⟪c, c⟫_ℝ = 1) : ‖c‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg c, sq_nonneg (‖c‖ - 1)]

/-- A rotation taking `e₀, e₁` to a given orthonormal pair. -/
theorem exists_rot {a c : R3} (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) (hac : ⟪a, c⟫_ℝ = 0) :
    ∃ O : R3 ≃ₗᵢ[ℝ] R3, O (e3 0) = a ∧ O (e3 1) = c := by
  set v : Fin 3 → R3 := ![a, c, 0]
  set s : Set (Fin 3) := {0, 1}
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [s, mem_insert_iff, mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp only [domRestrict_apply, v, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      simp [ha, hc, hac, real_inner_comm a c]
  obtain ⟨B, hB⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨e3.equiv B (Equiv.refl _), ?_, ?_⟩
  · rw [OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply, hB 0 (by simp [s])]; rfl
  · rw [OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply, hB 1 (by simp [s])]; rfl

/-- An orthonormal pair orthogonal to `ξ`. -/
theorem exists_perp_pair (ξ : R3) : ∃ a b : R3, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ⟪a, b⟫_ℝ = 0 ∧
    ⟪a, ξ⟫_ℝ = 0 ∧ ⟪b, ξ⟫_ℝ = 0 := by
  by_cases hξ : ξ = 0
  · subst hξ
    refine ⟨e3 0, e3 1, e3.orthonormal.1 0, e3.orthonormal.1 1, ?_, by simp, by simp⟩
    exact e3.orthonormal.2 (by decide)
  set v : Fin 3 → R3 := fun _ => ‖ξ‖⁻¹ • ξ
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ
  have hv : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [mem_singleton_iff] at hi hj
    subst hi hj
    simp only [domRestrict_apply, v, ite_true, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp
    simp [hn]
  obtain ⟨B, hB⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hB0 : ξ = ‖ξ‖ • B 0 := by
    rw [hB 0 rfl, smul_smul, mul_inv_cancel₀ hn, one_smul]
  refine ⟨B 1, B 2, B.orthonormal.1 1, B.orthonormal.1 2, B.orthonormal.2 (by decide), ?_, ?_⟩
  · rw [hB0, inner_smul_right, B.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0), mul_zero]
  · rw [hB0, inner_smul_right, B.orthonormal.2 (by decide : (2 : Fin 3) ≠ 0), mul_zero]

/-- The CGO phase after a rotation: `-conjCLM τ (O⁻¹ x) = τ ⟪O e₀, x⟫ - i τ ⟪O e₁, x⟫`. -/
theorem neg_conjCLM_rot_symm (τ : ℝ) (O : R3 ≃ₗᵢ[ℝ] R3) (x : R3) :
    -conjCLM τ (O.symm x) = (τ : ℂ) * ⟪O (e3 0), x⟫_ℝ - Complex.I * τ * ⟪O (e3 1), x⟫_ℝ := by
  have hc : ∀ i, (O.symm x) i = ⟪O (e3 i), x⟫_ℝ := fun i => by
    have := O.inner_map_map (e3 i) (O.symm x)
    rw [LinearIsometryEquiv.apply_symm_apply] at this
    rw [this]
    simp [e3, EuclideanSpace.inner_single_left]
  rw [conjCLM_apply, hc 0, hc 1]; ring

/-- The product of the two CGO phases is the plane wave `e^{-i x·ξ}`. -/
theorem cgo_phase_mul {τ : ℝ} {ξ a c₁ c₂ : R3} (hξ : τ • (c₁ + c₂) = ξ)
    {O₁ O₂ : R3 ≃ₗᵢ[ℝ] R3} (h10 : O₁ (e3 0) = a) (h11 : O₁ (e3 1) = c₁)
    (h20 : O₂ (e3 0) = -a) (h21 : O₂ (e3 1) = c₂) (x : R3) :
    Complex.exp (-conjCLM τ (O₁.symm x)) * Complex.exp (-conjCLM τ (O₂.symm x)) =
      Complex.exp (-(Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) := by
  rw [← Complex.exp_add, neg_conjCLM_rot_symm, neg_conjCLM_rot_symm, h10, h11, h20, h21]
  congr 1
  rw [← hξ, inner_smul_right, inner_add_right, inner_neg_left, real_inner_comm x c₁,
    real_inner_comm x c₂]
  push_cast; ring

/-- The two frames for frequency `ξ` at a given large `τ`. -/
theorem exists_frames (ξ : R3) {τ : ℝ} (hτ : 0 < τ) (hτξ : ‖ξ‖ ^ 2 / 4 ≤ τ ^ 2) :
    ∃ O₁ O₂ : R3 ≃ₗᵢ[ℝ] R3, ∃ a c₁ c₂ : R3, τ • (c₁ + c₂) = ξ ∧ O₁ (e3 0) = a ∧
      O₁ (e3 1) = c₁ ∧ O₂ (e3 0) = -a ∧ O₂ (e3 1) = c₂ := by
  obtain ⟨a, b, ha, hb, hab, haξ, hbξ⟩ := exists_perp_pair ξ
  set κ := Real.sqrt (τ ^ 2 - ‖ξ‖ ^ 2 / 4)
  have hκ : κ ^ 2 = τ ^ 2 - ‖ξ‖ ^ 2 / 4 := Real.sq_sqrt (by linarith)
  have hτ0 : τ ≠ 0 := hτ.ne'
  set c₁ : R3 := τ⁻¹ • ((1 / 2 : ℝ) • ξ + κ • b)
  set c₂ : R3 := τ⁻¹ • ((1 / 2 : ℝ) • ξ - κ • b)
  have hbb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
  have hξξ : ⟪ξ, ξ⟫_ℝ = ‖ξ‖ ^ 2 := real_inner_self_eq_norm_sq ξ
  have hξb : ⟪ξ, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact hbξ
  have h1 : ‖c₁‖ = 1 := by
    refine norm_eq_one_of_inner ?_
    simp only [c₁, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, hbb, hξξ,
      hξb, hbξ, RCLike.conj_to_real]
    field_simp
    nlinarith [hκ]
  have h2 : ‖c₂‖ = 1 := by
    refine norm_eq_one_of_inner ?_
    simp only [c₂, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, hbb, hξξ,
      hξb, hbξ, RCLike.conj_to_real]
    field_simp
    nlinarith [hκ]
  have hac₁ : ⟪a, c₁⟫_ℝ = 0 := by
    simp [c₁, inner_smul_right, inner_add_right, haξ, hab]
  have hac₂ : ⟪-a, c₂⟫_ℝ = 0 := by
    simp [c₂, inner_smul_right, inner_sub_right, haξ, hab]
  obtain ⟨O₁, h10, h11⟩ := exists_rot ha h1 hac₁
  obtain ⟨O₂, h20, h21⟩ := exists_rot (by rw [norm_neg, ha]) h2 hac₂
  refine ⟨O₁, O₂, a, c₁, c₂, ?_, h10, h11, h20, h21⟩
  simp only [c₁, c₂, ← smul_add, smul_smul, mul_inv_cancel₀ hτ0, one_smul]
  rw [add_add_sub_cancel, ← add_smul]; norm_num

end Frames


section Remainder

theorem lintegral_mul_le_holder {h g : R3 → ℂ} (hh : AEStronglyMeasurable h volume)
    (hg : AEStronglyMeasurable g volume) :
    ∫⁻ x, ‖h x‖ₑ * ‖g x‖ₑ ≤ eLpNorm h (6 / 5) volume * eLpNorm g 6 volume := by
  have h1 := eLpNorm_smul_le_mul_eLpNorm (p := 6) (q := 6 / 5) (r := 1) hg hh
  rw [eLpNorm_one_eq_lintegral_eNorm (hg.smul hh)] at h1
  rw [mul_comm]
  refine le_of_eq_of_le ?_ h1
  refine lintegral_congr fun x => ?_
  rw [Pi.smul_apply', smul_eq_mul, eNorm_mul, mul_comm]

theorem lintegral_mul_mul_le_holder {A f g : R3 → ℂ} (hA : AEStronglyMeasurable A volume)
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    ∫⁻ x, ‖A x‖ₑ * ‖f x‖ₑ * ‖g x‖ₑ ≤
      eLpNorm A (3 / 2) volume * eLpNorm f 6 volume * eLpNorm g 6 volume := by
  have h1 := lintegral_mul_le_holder (hA.mul hf) hg
  have h2 := eLpNorm_smul_le_mul_eLpNorm (p := 3 / 2) (q := 6) (r := 6 / 5) hA hf
  refine le_trans (le_of_eq ?_) (h1.trans (by gcongr; exact h2))
  refine lintegral_congr fun x => ?_
  rw [Pi.mul_apply, eNorm_mul]

/-- The remainder bound: `∫ |Q₁ + Q₂| |f| |g| ≤ ‖Q₁‖_{3/2} ‖f‖₆ ‖g‖₆ + M ‖1_B f‖_{6/5} ‖g‖₆`. -/
theorem lintegral_split_le {Q₁ Q₂ f g : R3 → ℂ} {R : ℝ} (hQ₁ : AEStronglyMeasurable Q₁ volume)
    (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) {M : ℝ≥0} (hM : ∀ x, ‖Q₂ x‖ₑ ≤ M)
    (hQ₂B : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → Q₂ x = 0) :
    ∫⁻ x, ‖Q₁ x + Q₂ x‖ₑ * ‖f x‖ₑ * ‖g x‖ₑ ≤
      eLpNorm Q₁ (3 / 2) volume * eLpNorm f 6 volume * eLpNorm g 6 volume +
        M * (eLpNorm ((Metric.closedBall (0 : R3) R).indicator f) (6 / 5) volume *
          eLpNorm g 6 volume) := by
  set B := Metric.closedBall (0 : R3) R
  have hfB : AEStronglyMeasurable (B.indicator f) volume := hf.indicator measurableSet_closedBall
  calc ∫⁻ x, ‖Q₁ x + Q₂ x‖ₑ * ‖f x‖ₑ * ‖g x‖ₑ
      ≤ ∫⁻ x, (‖Q₁ x‖ₑ * ‖f x‖ₑ * ‖g x‖ₑ + M * (‖B.indicator f x‖ₑ * ‖g x‖ₑ)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hQ₂B] with x hx
        by_cases hxB : x ∈ B
        · rw [indicator_of_mem hxB]
          calc ‖Q₁ x + Q₂ x‖ₑ * ‖f x‖ₑ * ‖g x‖ₑ ≤ (‖Q₁ x‖ₑ + M) * ‖f x‖ₑ * ‖g x‖ₑ := by
                gcongr; exact (eNorm_add_le _ _).trans (by gcongr; exact hM x)
            _ = _ := by ring
        · rw [hx hxB, add_zero]; exact le_self_add
    _ = (∫⁻ x, ‖Q₁ x‖ₑ * ‖f x‖ₑ * ‖g x‖ₑ) + ∫⁻ x, M * (‖B.indicator f x‖ₑ * ‖g x‖ₑ) :=
        lintegral_add_left' (((hQ₁.eNorm.mul hf.eNorm).mul hg.eNorm :
          AEMeasurable (fun x => ‖Q₁ x‖ₑ * ‖f x‖ₑ * ‖g x‖ₑ) volume)) _
    _ = (∫⁻ x, ‖Q₁ x‖ₑ * ‖f x‖ₑ * ‖g x‖ₑ) + M * ∫⁻ x, ‖B.indicator f x‖ₑ * ‖g x‖ₑ := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    _ ≤ _ := add_le_add (lintegral_mul_mul_le_holder hQ₁ hf hg)
        (mul_le_mul_right (lintegral_mul_le_holder hfB hg) _)

end Remainder


section Main

theorem indicator_comp_rot_symm (O : R3 ≃ₗᵢ[ℝ] R3) (f : R3 → ℂ) (r : ℝ) :
    (Metric.closedBall (0 : R3) r).indicator (fun x => f (O.symm x)) =
      fun x => (Metric.closedBall (0 : R3) r).indicator f (O.symm x) := by
  funext x
  by_cases hx : x ∈ Metric.closedBall (0 : R3) r
  · have hx' : O.symm x ∈ Metric.closedBall (0 : R3) r := by simpa using hx
    rw [indicator_of_mem hx, indicator_of_mem hx']
  · have hx' : O.symm x ∉ Metric.closedBall (0 : R3) r := by simpa using hx
    rw [indicator_of_notMem hx, indicator_of_notMem hx']

theorem eLpNorm_comp_rot_symm (O : R3 ≃ₗᵢ[ℝ] R3) {f : R3 → ℂ}
    (hf : AEStronglyMeasurable f volume) (p : ℝ≥0∞) :
    eLpNorm (fun x => f (O.symm x)) p volume = eLpNorm f p volume :=
  eLpNorm_comp_measurePreserving hf (measurePreserving_rot O.symm)

theorem integrable_sub_pot {R : ℝ} (q₁ q₂ : L32)
    (hq₁B : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → q₁ x = 0)
    (hq₂B : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → q₂ x = 0) :
    Integrable (fun x => q₁ x - q₂ x) volume := by
  have hd : MemLp (fun x => q₁ x - q₂ x) (3 / 2) volume := (Lp.memLp q₁).sub (Lp.memLp q₂)
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : R3) R)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  refine IntegrableOn.integrable_of_ae_notMem_eq_zero
    (s := Metric.closedBall (0 : R3) R) ((hd.restrict _).integrable fact_one_le_threeHalves.out) ?_
  filter_upwards [hq₁B, hq₂B] with x h1 h2 hx
  rw [h1 hx, h2 hx, sub_zero]

theorem norm_exp_neg_I_mul (r : ℝ) : ‖Complex.exp (-(Complex.I * (r : ℂ)))‖ = 1 := by
  rw [show -(Complex.I * (r : ℂ)) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

theorem enorm_exp_neg_I_mul (r : ℝ) : ‖Complex.exp (-(Complex.I * (r : ℂ)))‖ₑ = 1 := by
  rw [← ofReal_norm, norm_exp_neg_I_mul, ENNReal.ofReal_one]

/-- **Rung 4, the CGO limit.** Under exterior data inclusion, `q₁ - q₂` has vanishing Fourier
transform at every frequency `ξ`. -/
theorem fourier_sub_eq_zero {R : ℝ} (q₁ q₂ : L32)
    (hq₁B : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → q₁ x = 0)
    (hq₂B : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → q₂ x = 0)
    (h : ExteriorDataSubset R q₁ q₂) (ξ : R3) :
    ∫ x, Complex.exp (-(Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) * (q₁ x - q₂ x) = 0 := by
  set B := Metric.closedBall (0 : R3) R
  set E : R3 → ℂ := fun x => Complex.exp (-(Complex.I * (⟪x, ξ⟫_ℝ : ℂ))) with hEdef
  set d : R3 → ℂ := fun x => q₁ x - q₂ x with hddef
  set F := ∫ x, E x * d x with hFdef
  have hEn : ∀ x, ‖E x‖ₑ = 1 := fun x => enorm_exp_neg_I_mul _
  have hEc : Continuous E := by
    simp only [E]; fun_prop
  have hdm : MemLp d (3 / 2) volume := (Lp.memLp q₁).sub (Lp.memLp q₂)
  have hdB : ∀ᵐ x ∂volume, x ∉ B → d x = 0 := by
    filter_upwards [hq₁B, hq₂B] with x h1 h2 hx
    simp only [d]; rw [h1 hx, h2 hx, sub_zero]
  have hdi : Integrable d volume := integrable_sub_pot q₁ q₂ hq₁B hq₂B
  set one : R3 → ℂ := B.indicator fun _ => (1 : ℂ)
  set c := eLpNorm one 6 volume
  have hc : c ≠ ⊤ := (memLp_indicator_const 6 measurableSet_closedBall.nullMeasurableSet (1 : ℂ)
    (Or.inr measure_closedBall_lt_top.ne)).eLpNorm_ne_top
  have hone_m : AEStronglyMeasurable one volume :=
    aestronglyMeasurable_const.indicator measurableSet_closedBall
  obtain ⟨τ₁, hτ₁, hS₁⟩ := exists_tau_norm_cgoBallOp_rot_le q₁ hq₁B
  obtain ⟨τ₂, hτ₂, hS₂⟩ := exists_tau_norm_cgoBallOp_rot_le q₂ hq₂B
  set P₁ := eLpNorm (potBall q₁ R) (6 / 5) volume
  set P₂ := eLpNorm (potBall q₂ R) (6 / 5) volume
  set K₁ := ENNReal.ofReal (64 * (gnsConst : ℝ) ^ 2 * ‖potBall q₁ R‖)
  set K₂ := ENNReal.ofReal (64 * (gnsConst : ℝ) ^ 2 * ‖potBall q₂ R‖)
  set J : ℝ → ℝ≥0∞ := fun τ =>
    ∫⁻ t in Metric.closedBall (0 : R3) (2 * R), ‖faddeevKernel3D τ t‖ₑ
  set T := max (max τ₁ τ₂) (1 + ‖ξ‖)
  set A := K₁ * c + K₂ * c + K₁ * K₂
  -- the key bound at one large `τ`, for every split of `d`
  have key : ∀ τ, T ≤ τ → ∀ (Q₁ Q₂ : R3 → ℂ) (M : ℝ≥0), AEStronglyMeasurable Q₁ volume →
      (∀ x, d x = Q₁ x + Q₂ x) → (∀ x, ‖Q₂ x‖ₑ ≤ M) →
      (∀ᵐ x ∂volume, x ∉ B → Q₂ x = 0) →
      ‖F‖ₑ ≤ eLpNorm Q₁ (3 / 2) volume * A +
        J τ * (M * (2 * P₁ * c + 2 * P₂ * c + 2 * P₁ * K₂)) := by
    intro τ hτT
    have hξτ : 1 + ‖ξ‖ ≤ τ := (le_max_right _ _).trans hτT
    have hτ0 : 0 ≤ τ := by linarith [norm_nonneg ξ]
    have hτpos : 0 < τ := by linarith [norm_nonneg ξ]
    have hτξ : ‖ξ‖ ^ 2 / 4 ≤ τ ^ 2 := by nlinarith [norm_nonneg ξ]
    have hτ₁ : τ₁ ≤ τ := (le_max_left _ _).trans ((le_max_left _ _).trans hτT)
    have hτ₂ : τ₂ ≤ τ := (le_max_right _ _).trans ((le_max_left _ _).trans hτT)
    obtain ⟨O₁, O₂, a, c₁, c₂, hξ, h10, h11, h20, h21⟩ := exists_frames ξ hτpos hτξ
    obtain ⟨ψ₁, hψ₁, hK₁, hJ₁⟩ :=
      exists_psi_of_norm_le hτ0 (rotL_vanish O₁ hq₁B) (hS₁ τ hτ0 hτ₁ O₁)
    obtain ⟨ψ₂, hψ₂, hK₂, hJ₂⟩ :=
      exists_psi_of_norm_le hτ0 (rotL_vanish O₂ hq₂B) (hS₂ τ hτ0 hτ₂ O₂)
    set u₁ : R3 → ℂ := cgoU τ ψ₁ ∘ O₁.symm
    set v : R3 → ℂ := cgoU τ ψ₂ ∘ O₂.symm
    have hu₁ : IsVWSol q₁ u₁ := IsVWSol.comp_rot_symm O₁
      (IsVWSol.congr_pot (isVWSol_cgoU hτ0 (rotL_vanish O₁ hq₁B) hψ₁) (rotL_ae O₁ q₁))
    have hv : IsVWSol q₂ v := IsVWSol.comp_rot_symm O₂
      (IsVWSol.congr_pot (isVWSol_cgoU hτ0 (rotL_vanish O₂ hq₂B) hψ₂) (rotL_ae O₂ q₂))
    obtain ⟨u₂, hu₂, hext⟩ := h u₁ hu₁
    have hP₁ : IsPot R (q₁ : R3 → ℂ) := ⟨Lp.memLp q₁, hq₁B⟩
    have hP₂ : IsPot R (q₂ : R3 → ℂ) := ⟨Lp.memLp q₂, hq₂B⟩
    have hA : ∫ x, (q₁ x - q₂ x) * u₁ x * v x = 0 :=
      integral_sub_mul_mul_eq_zero hP₁ hP₂ hu₁ hu₂ hext hv
    obtain ⟨φ₁, hφ₁⟩ : ∃ f : R3 → ℂ, f = fun x => ψ₁ (O₁.symm x) := ⟨_, rfl⟩
    obtain ⟨φ₂, hφ₂⟩ : ∃ f : R3 → ℂ, f = fun x => ψ₂ (O₂.symm x) := ⟨_, rfl⟩
    obtain ⟨H, hH⟩ : ∃ f : R3 → ℂ, f = fun x => φ₁ x + φ₂ x + φ₁ x * φ₂ x := ⟨_, rfl⟩
    have hφ₁m : AEStronglyMeasurable φ₁ volume := by
      rw [hφ₁]
      exact (Lp.aestronglyMeasurable ψ₁).comp_measurePreserving (measurePreserving_rot O₁.symm)
    have hφ₂m : AEStronglyMeasurable φ₂ volume := by
      rw [hφ₂]
      exact (Lp.aestronglyMeasurable ψ₂).comp_measurePreserving (measurePreserving_rot O₂.symm)
    have hpt : ∀ x, (q₁ x - q₂ x) * u₁ x * v x = E x * d x + E x * d x * H x := fun x => by
      have hph := cgo_phase_mul hξ h10 h11 h20 h21 x
      rw [hH, hφ₁, hφ₂]
      simp only [u₁, v, Function.comp_apply, cgoU, E, d]
      linear_combination (q₁ x - q₂ x) * (1 + ψ₁ (O₁.symm x)) * (1 + ψ₂ (O₂.symm x)) * hph
    -- the `L⁶` and local `L^{6/5}` bounds on the rotated corrections
    have h6 : ∀ (O : R3 ≃ₗᵢ[ℝ] R3) (q : L32) (ψ : L6),
        ‖ψ‖ ≤ 64 * (gnsConst : ℝ) ^ 2 * ‖potBall (rotL O q) R‖ →
        (∀ᵐ x ∂volume, x ∉ B → q x = 0) →
        eLpNorm (fun x => ψ (O.symm x)) 6 volume ≤
          ENNReal.ofReal (64 * (gnsConst : ℝ) ^ 2 * ‖potBall q R‖) := by
      intro O q ψ hψ hqB
      rw [eLpNorm_comp_rot_symm O (Lp.aestronglyMeasurable ψ),
        ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top ψ), ← Lp.norm_def,
        ← norm_potBall_rotL O hqB]
      exact ENNReal.ofReal_le_ofReal hψ
    have h65 : ∀ (O : R3 ≃ₗᵢ[ℝ] R3) (q : L32) (ψ : L6),
        eLpNorm (B.indicator ψ) (6 / 5) volume ≤
          2 * J τ * eLpNorm (potBall (rotL O q) R) (6 / 5) volume →
        (∀ᵐ x ∂volume, x ∉ B → q x = 0) →
        eLpNorm (B.indicator fun x => ψ (O.symm x)) (6 / 5) volume ≤
          2 * J τ * eLpNorm (potBall q R) (6 / 5) volume := by
      intro O q ψ hψ hqB
      rw [indicator_comp_rot_symm, eLpNorm_comp_rot_symm O
        ((Lp.aestronglyMeasurable ψ).indicator measurableSet_closedBall),
        ← eLpNorm_potBall_rotL O hqB]
      exact hψ
    have hb₁ : eLpNorm φ₁ 6 volume ≤ K₁ := by rw [hφ₁]; exact h6 O₁ q₁ ψ₁ hK₁ hq₁B
    have hb₂ : eLpNorm φ₂ 6 volume ≤ K₂ := by rw [hφ₂]; exact h6 O₂ q₂ ψ₂ hK₂ hq₂B
    have hc₁ : eLpNorm (B.indicator φ₁) (6 / 5) volume ≤ 2 * J τ * P₁ := by
      rw [hφ₁]; exact h65 O₁ q₁ ψ₁ hJ₁ hq₁B
    have hc₂ : eLpNorm (B.indicator φ₂) (6 / 5) volume ≤ 2 * J τ * P₂ := by
      rw [hφ₂]; exact h65 O₂ q₂ ψ₂ hJ₂ hq₂B
    -- the remainder bound, for every split
    have gen : ∀ (Q₁ Q₂ : R3 → ℂ) (M : ℝ≥0), AEStronglyMeasurable Q₁ volume →
        (∀ x, d x = Q₁ x + Q₂ x) → (∀ x, ‖Q₂ x‖ₑ ≤ M) →
        (∀ᵐ x ∂volume, x ∉ B → Q₂ x = 0) →
        ∫⁻ x, ‖E x * d x * H x‖ₑ ≤ eLpNorm Q₁ (3 / 2) volume * A +
          J τ * (M * (2 * P₁ * c + 2 * P₂ * c + 2 * P₁ * K₂)) := by
      intro Q₁ Q₂ M hQ₁ hsplit hM hQ₂B
      have hpt2 : ∀ᵐ x ∂volume, ‖E x * d x * H x‖ₑ ≤
          ‖Q₁ x + Q₂ x‖ₑ * ‖φ₁ x‖ₑ * ‖one x‖ₑ + ‖Q₁ x + Q₂ x‖ₑ * ‖φ₂ x‖ₑ * ‖one x‖ₑ +
            ‖Q₁ x + Q₂ x‖ₑ * ‖φ₁ x‖ₑ * ‖φ₂ x‖ₑ := by
        filter_upwards [hdB] with x hx
        rw [← hsplit x]
        by_cases hxB : x ∈ B
        · have h1 : ‖one x‖ₑ = 1 := by simp [one, indicator_of_mem hxB]
          rw [h1, eNorm_mul, eNorm_mul, hEn, one_mul, mul_one, mul_one]
          calc ‖d x‖ₑ * ‖H x‖ₑ ≤ ‖d x‖ₑ * (‖φ₁ x‖ₑ + ‖φ₂ x‖ₑ + ‖φ₁ x‖ₑ * ‖φ₂ x‖ₑ) := by
                gcongr
                rw [hH]
                exact (eNorm_add_le _ _).trans (add_le_add (eNorm_add_le _ _) (eNorm_mul _ _).le)
            _ = _ := by ring
        · rw [hx hxB]; simp
      have hd' : (fun x => Q₁ x + Q₂ x) = d := funext fun x => (hsplit x).symm
      have hQ₂m : AEStronglyMeasurable Q₂ volume := by
        have : Q₂ = fun x => d x - Q₁ x := funext fun x => by rw [hsplit x]; ring
        rw [this]; exact hdm.aestronglyMeasurable.sub hQ₁
      have hdm' : AEStronglyMeasurable (fun x => Q₁ x + Q₂ x) volume := hQ₁.add hQ₂m
      have L1 := lintegral_split_le hQ₁ hφ₁m hone_m hM hQ₂B
      have L2 := lintegral_split_le hQ₁ hφ₂m hone_m hM hQ₂B
      have L3 := lintegral_split_le hQ₁ hφ₁m hφ₂m hM hQ₂B
      calc ∫⁻ x, ‖E x * d x * H x‖ₑ
          ≤ ∫⁻ x, (‖Q₁ x + Q₂ x‖ₑ * ‖φ₁ x‖ₑ * ‖one x‖ₑ + ‖Q₁ x + Q₂ x‖ₑ * ‖φ₂ x‖ₑ * ‖one x‖ₑ +
            ‖Q₁ x + Q₂ x‖ₑ * ‖φ₁ x‖ₑ * ‖φ₂ x‖ₑ) := lintegral_mono_ae hpt2
        _ = (∫⁻ x, ‖Q₁ x + Q₂ x‖ₑ * ‖φ₁ x‖ₑ * ‖one x‖ₑ) +
            (∫⁻ x, ‖Q₁ x + Q₂ x‖ₑ * ‖φ₂ x‖ₑ * ‖one x‖ₑ) +
            ∫⁻ x, ‖Q₁ x + Q₂ x‖ₑ * ‖φ₁ x‖ₑ * ‖φ₂ x‖ₑ := by
          have hm1 : AEMeasurable (fun x => ‖Q₁ x + Q₂ x‖ₑ * ‖φ₁ x‖ₑ * ‖one x‖ₑ) volume :=
            (hdm'.eNorm.mul hφ₁m.eNorm).mul hone_m.eNorm
          have hm2 : AEMeasurable (fun x => ‖Q₁ x + Q₂ x‖ₑ * ‖φ₂ x‖ₑ * ‖one x‖ₑ) volume :=
            (hdm'.eNorm.mul hφ₂m.eNorm).mul hone_m.eNorm
          have hm12 : AEMeasurable (fun x => ‖Q₁ x + Q₂ x‖ₑ * ‖φ₁ x‖ₑ * ‖one x‖ₑ +
              ‖Q₁ x + Q₂ x‖ₑ * ‖φ₂ x‖ₑ * ‖one x‖ₑ) volume := hm1.add hm2
          rw [lintegral_add_left' hm12, lintegral_add_left' hm1]
        _ ≤ (eLpNorm Q₁ (3 / 2) volume * eLpNorm φ₁ 6 volume * c +
              M * (eLpNorm (B.indicator φ₁) (6 / 5) volume * c)) +
            (eLpNorm Q₁ (3 / 2) volume * eLpNorm φ₂ 6 volume * c +
              M * (eLpNorm (B.indicator φ₂) (6 / 5) volume * c)) +
            (eLpNorm Q₁ (3 / 2) volume * eLpNorm φ₁ 6 volume * eLpNorm φ₂ 6 volume +
              M * (eLpNorm (B.indicator φ₁) (6 / 5) volume * eLpNorm φ₂ 6 volume)) :=
          add_le_add (add_le_add L1 L2) L3
        _ ≤ (eLpNorm Q₁ (3 / 2) volume * K₁ * c + M * (2 * J τ * P₁ * c)) +
            (eLpNorm Q₁ (3 / 2) volume * K₂ * c + M * (2 * J τ * P₂ * c)) +
            (eLpNorm Q₁ (3 / 2) volume * K₁ * K₂ + M * (2 * J τ * P₁ * K₂)) := by
          gcongr
        _ = _ := by simp only [A]; ring
    have hEd : Integrable (fun x => E x * d x) volume :=
      hdi.mono (hEc.aestronglyMeasurable.mul hdi.aestronglyMeasurable)
        (Eventually.of_forall fun x => by rw [norm_mul, norm_exp_neg_I_mul, one_mul])
    have hEdH : Integrable (fun x => E x * d x * H x) volume := by
      refine ⟨(hEc.aestronglyMeasurable.mul hdi.aestronglyMeasurable).mul
        (by rw [hH]; exact (hφ₁m.add hφ₂m).add (hφ₁m.mul hφ₂m)), ?_⟩
      refine (gen d 0 0 hdm.aestronglyMeasurable (fun x => by simp) (fun x => by simp)
        (Eventually.of_forall fun x _ => rfl)).trans_lt ?_
      simp only [ENNReal.coe_zero, zero_mul, mul_zero, add_zero]
      refine ENNReal.mul_lt_top hdm.eLpNorm_lt_top ?_
      simp only [A]
      exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        hc.lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc.lt_top⟩,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
    have hFeq : F = -∫ x, E x * d x * H x := by
      have h0 : ∫ x, (E x * d x + E x * d x * H x) = 0 := by
        rw [← hA]; exact integral_congr_ae (Eventually.of_forall fun x => (hpt x).symm)
      rw [integral_add hEd hEdH] at h0
      exact eq_neg_of_add_eq_zero_left h0
    intro Q₁ Q₂ M hQ₁ hsplit hM hQ₂B
    rw [hFeq, eNorm_neg]
    exact (eNorm_integral_le_lintegral_eNorm _).trans (gen Q₁ Q₂ M hQ₁ hsplit hM hQ₂B)
  -- conclude: `‖F‖ ≤ ε A` for every `ε = 1/(n+1)`
  have hA_top : A ≠ ⊤ := by
    simp only [A]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      hc, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc⟩,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
  have hn : ∀ n : ℕ, ‖F‖ₑ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) * A := by
    intro n
    obtain ⟨Q₁, Q₂, M, hQ₁, -, hsplit, hM, hQ₂B, hQ₁ε⟩ :=
      exists_split hdm hdB (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    set D := M * (2 * P₁ * c + 2 * P₂ * c + 2 * P₁ * K₂)
    have hD : D ≠ ⊤ := by
      simp only [D]
      refine ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
        ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (Lp.eLpNorm_ne_top _)) hc,
          ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (Lp.eLpNorm_ne_top _)) hc⟩,
        ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (Lp.eLpNorm_ne_top _))
          ENNReal.ofReal_ne_top⟩)
    have hlim : Tendsto (fun τ => ENNReal.ofReal (1 / ((n : ℝ) + 1)) * A + J τ * D) atTop
        (𝓝 (ENNReal.ofReal (1 / ((n : ℝ) + 1)) * A + 0 * D)) :=
      tendsto_const_nhds.add (ENNReal.Tendsto.mul_const
        (tendsto_lintegral_faddeevKernel3D_closedBall (2 * R)) (Or.inr hD))
    rw [zero_mul, add_zero] at hlim
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop T] with τ hτ
    refine (key τ hτ Q₁ Q₂ M hQ₁ hsplit hM hQ₂B).trans ?_
    gcongr
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1)) * A) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rwa [ENNReal.ofReal_zero] at this
    simpa using ENNReal.Tendsto.mul_const h1 (Or.inr hA_top)
  have h0 : ‖F‖ₑ ≤ 0 := ge_of_tendsto' hlim hn
  exact eNorm_eq_zero.1 (le_antisymm h0 bot_le)

/-- **AH97a: Calderón uniqueness from Cauchy data for `L^{3/2}` potentials in 3D, with no named
hypotheses.**
Let `q₁, q₂ ∈ L^{3/2}(ℝ³)` vanish off `B = closedBall 0 R`. If every very weak solution of
`(-Δ + q₁) u = 0` agrees outside `B` with a very weak solution of `(-Δ + q₂) u = 0`, then
`q₁ = q₂`. -/
theorem calderon_uniqueness_L32 {R : ℝ} (q₁ q₂ : L32)
    (hq₁B : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → q₁ x = 0)
    (hq₂B : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → q₂ x = 0)
    (h : ExteriorDataSubset R q₁ q₂) : q₁ = q₂ := by
  have hz := ae_eq_zero_of_fourier_eq_zero (integrable_sub_pot q₁ q₂ hq₁B hq₂B)
    (fourier_sub_eq_zero q₁ q₂ hq₁B hq₂B h)
  refine Lp.ext ?_
  filter_upwards [hz] with x hx
  exact sub_eq_zero.1 hx

/-- The **exterior Cauchy data** of `q` outside `B = closedBall 0 R`: the functions that agree
a.e. outside `B` with some very weak solution of `(-Δ + q) u = 0`. -/
def exteriorCauchyData (R : ℝ) (q : R3 → ℂ) : Set (R3 → ℂ) :=
  {f | ∃ u, IsVWSol q u ∧ ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → f x = u x}

theorem exteriorDataSubset_of_subset {R : ℝ} {q₁ q₂ : R3 → ℂ}
    (h : exteriorCauchyData R q₁ ⊆ exteriorCauchyData R q₂) : ExteriorDataSubset R q₁ q₂ := by
  intro u₁ hu₁
  obtain ⟨u₂, hu₂, hext⟩ := h ⟨u₁, hu₁, Eventually.of_forall fun _ _ => rfl⟩
  refine ⟨u₂, hu₂, ?_⟩
  filter_upwards [hext] with x hx hxB
  exact (hx hxB).symm

/-- **Calderón uniqueness from Cauchy data, standard form.** Potentials in `L^{3/2}(ℝ³)` vanishing
off `closedBall 0 R` with equal exterior Cauchy data are equal (inclusion one way suffices,
`calderon_uniqueness_L32`). -/
theorem calderon_uniqueness_L32_of_cauchyData_eq {R : ℝ} (q₁ q₂ : L32)
    (hq₁B : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → q₁ x = 0)
    (hq₂B : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → q₂ x = 0)
    (h : exteriorCauchyData R q₁ = exteriorCauchyData R q₂) : q₁ = q₂ :=
  calderon_uniqueness_L32 q₁ q₂ hq₁B hq₂B (exteriorDataSubset_of_subset h.le)

end Main

end MathlibExt.Analysis.Scattering.LpPotentialCalderonUniqueness3D

end
