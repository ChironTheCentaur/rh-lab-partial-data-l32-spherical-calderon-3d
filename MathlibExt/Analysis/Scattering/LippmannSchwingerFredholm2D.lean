/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RellichVolumePotential2D
public import MathlibExt.Analysis.Normed.Operator.Compact.RieszSchauder
public import MathlibExt.Analysis.InnerProductSpace.CompactFiniteRankApprox

/-!
# 2D Lippmann–Schwinger Equation and Fredholm Theory (DT link 5, rung R5e-1)

For a bounded measurable scatterer `X ⊆ closedBall 0 R ⊆ ℝ²`, a wavenumber `k > 0` and a contrast
`η ∈ L²(X)`, the 2D Lippmann–Schwinger operator on `L²(X)` is
`(V_k η u)(x) = k² ∫_X Φ_k(x - y) η(y) u(y) dy`, `Φ_k(z) = (i/4) H₀⁽¹⁾(k|z|)` (R5a's `green2D`).
This file is the 2D analogue of link 1's 3D rungs R1 (Fredholm reduction) and Z4 (Hilbert–Schmidt
compactness, analytic Fredholm), plus the hookup of the 2D far field and Rellich lemma (R5a, R5d-2).

## Main results

* `lintegral_green2D_sub_sq_le`, `greenL2Mass_lt_top`: `sup_{|y| ≤ R} ∫_X |Φ_k(x - y)|² dx < ∞`
  (from R5b's `|Φ_k(z)| ≤ C |z|^{-1/4}`; the logarithmic singularity is square integrable in 2D).
* `memLp_lsKernelFun`, `lintegral_lsKernelFun_le`: the kernel `k² Φ_k(x - y) η(y)` lies in
  `L²(X × X)` for every `η ∈ L²(X)`, with `‖·‖² ≤ k⁴ ‖Φ_k‖²_{L²(B_{2R+1})} ‖η‖²`.
* `lsOp2D`, `lsOp2D_ae_eq`, `isCompactOperator_lsOp2D`, `lsOp2D_smul`: `V_k η` is that integral
  operator, compact (Hilbert–Schmidt) and linear in `η`.
* **`isUnit_one_sub_lsOp2D_iff`**: `1 - V_k η` is invertible on `L²(X)` iff `u = V_k η u` forces
  `u = 0` (Fredholm reduction: forward field existence ⇔ uniqueness).
  `isUnit_or_exists_resonanceState2D`, `finiteDimensional_resonanceStates2D` (Fredholm
  alternative), `existsUnique_lsSolution2D`, `totalField2D_eq`, `totalField2D_ae_eq`,
  `norm_totalField2D_le` (unique solvability, pointwise equation, continuous dependence),
  `isUnit_one_sub_lsOp2D_of_norm_lt` (Neumann regime).
* `countable_contrastResonanceSet2D` (+ closed, finite in discs, `0 ∉`): for every `k > 0` and every
  `η`, the forward field exists for all but countably many complex multiples `t η`.
* `incidentPlaneWave2D`, `scatteredField2D`, `lsFarField2D`, `lsOp2D_ae_eq_scatteredField2D`
  (`V_k η u` is the radiating volume potential of `k² η u` on `X`),
  `tendsto_scatteredField2D_lsFarField2D` (far field = limit `√r e^{-ikr} u^s(rθ)`), and
  `scatteredField2D_eq_zero_of_lsFarField2D_eq_zero` (Rellich: bounded `η`, zero far field on `S¹`
  ⇒ `u^s = 0` outside `closedBall 0 R`).

Sections 0–3 (push-through identity, abstract Fredholm / analytic Fredholm, Hilbert–Schmidt
operators) are copied verbatim from `AccretiveHilbertNonResonanceContinuationND` (main) and Z4's
`LippmannSchwingerFredholmResonances3DND` (atlas-lean draft #723), which this stack does not import.

## Honest scope

This is rung R5e-1 of the 2D far-field uniqueness theorem T5b. NOT proved here: that
`u = V_k η u` has only the zero solution for passive contrasts (`Im η ≥ 0`); that needs the 2D
homogeneous optical identity (zero far field), the Rellich step above, and unique continuation for
`Δ + k²(1 + η)` in 2D (R5e-2, R5e-3); Runge density and T5b itself are later rungs. Uniqueness is
false for some complex `η` (if `λ ≠ 0` is an eigenvalue of `V_k η`, `V_k (η / λ)` has eigenvalue 1),
which is why the resonance statements are about scalings. The far-field and Rellich statements
need no invertibility; Rellich needs a bounded contrast (source in `L²`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric
open MathlibExt.Analysis.Scattering.HankelGreen2D
open MathlibExt.Analysis.Scattering.RellichVolumePotential2D (rellich_volumePotential2D)
open scoped ENNReal NNReal ComplexConjugate

namespace MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D

/-! ## Section 0: push-through identity
(copied from `AccretiveHilbertNonResonanceContinuationND`, which this stack does not import) -/

/-- **Banach Push-Through / Sylvester–Weinstein–Aronszajn Identity (`1 + a ∘ b` from `1 + b ∘ a`):**
for ANY normed spaces `E₁, E₂` and bounded linear maps `a : E₂ →L[𝕜] E₁`, `b : E₁ →L[𝕜] E₂`,
whenever `IsUnit (1 + b.comp a)`, proves `IsUnit (1 + a.comp b)` with explicit inverse
`Ring.inverse (1 + a.comp b) = 1 - a.comp ((Ring.inverse (1 + b.comp a)).comp b)`. -/
theorem isUnit_one_add_comp_of_isUnit {𝕜 E₁ E₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    (a : E₂ →L[𝕜] E₁) (b : E₁ →L[𝕜] E₂)
    (hba : IsUnit (1 + b.comp a)) :
    IsUnit (1 + a.comp b) ∧
      Ring.inverse (1 + a.comp b) =
        1 - a.comp ((Ring.inverse (1 + b.comp a)).comp b) := by
  obtain ⟨v, hv⟩ := hba
  have hv_inv : Ring.inverse (1 + b.comp a) = ↑v⁻¹ := by
    rw [← hv]; exact Ring.inverse_unit v
  let w : E₂ →L[𝕜] E₂ := ↑v⁻¹
  have hvw : (1 + b.comp a) * w = 1 := by rw [← hv]; exact v.mul_inv
  have hwv : w * (1 + b.comp a) = 1 := by rw [← hv]; exact v.inv_mul
  let inv_ab : E₁ →L[𝕜] E₁ := 1 - a.comp (w.comp b)
  have hright : (1 + a.comp b) * inv_ab = 1 := by
    ext x
    simp only [mul_apply_eq_comp, add_apply, sub_apply, one_apply_eq_self,
      ContinuousLinearMap.comp_apply, inv_ab]
    have h1 : (1 + b.comp a) (w (b x)) = b x := by
      have h := congrArg (fun T : E₂ →L[𝕜] E₂ => T (b x)) hvw
      simpa [mul_apply_eq_comp, one_apply_eq_self] using h
    simp only [add_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply] at h1
    rw [map_sub b, map_sub a]
    have h2 : a (b (a (w (b x)))) = a (b x) - a (w (b x)) := by
      have h3 : b (a (w (b x))) = b x - w (b x) := eq_sub_of_add_eq' h1
      rw [h3, map_sub a]
    rw [h2]
    abel
  have hleft : inv_ab * (1 + a.comp b) = 1 := by
    ext x
    simp only [mul_apply_eq_comp, add_apply, sub_apply, one_apply_eq_self,
      ContinuousLinearMap.comp_apply, inv_ab]
    have h1 : w (b x + b (a (b x))) = b x := by
      have h := congrArg (fun T : E₂ →L[𝕜] E₂ => T (b x)) hwv
      simpa [mul_apply_eq_comp, add_apply, one_apply_eq_self,
        ContinuousLinearMap.comp_apply] using h
    rw [map_add b, h1]
    abel
  let u : (E₁ →L[𝕜] E₁)ˣ := ⟨1 + a.comp b, inv_ab, hright, hleft⟩
  refine ⟨⟨u, rfl⟩, ?_⟩
  rw [hv_inv]
  change Ring.inverse (u : E₁ →L[𝕜] E₁) = ↑u⁻¹
  exact Ring.inverse_unit u

/-- **Signed Banach Push-Through Identity (`1 - a ∘ b` from `1 - b ∘ a`):**
whenever `IsUnit (1 - b.comp a)`, proves `IsUnit (1 - a.comp b)` with explicit inverse
`Ring.inverse (1 - a.comp b) = 1 + a.comp ((Ring.inverse (1 - b.comp a)).comp b)`. -/
theorem isUnit_one_sub_comp_of_isUnit {𝕜 E₁ E₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    (a : E₂ →L[𝕜] E₁) (b : E₁ →L[𝕜] E₂)
    (hba : IsUnit (1 - b.comp a)) :
    IsUnit (1 - a.comp b) ∧
      Ring.inverse (1 - a.comp b) =
        1 + a.comp ((Ring.inverse (1 - b.comp a)).comp b) := by
  have h1 : 1 + b.comp (-a) = 1 - b.comp a := by
    ext x; simp [sub_eq_add_neg]
  have h2 : 1 + (-a).comp b = 1 - a.comp b := by
    ext x; simp [sub_eq_add_neg]
  rw [← h1] at hba
  obtain ⟨hu, hinv⟩ := isUnit_one_add_comp_of_isUnit (-a) b hba
  rw [h2] at hu
  rw [h2, h1] at hinv
  refine ⟨hu, ?_⟩
  rw [hinv]
  ext x
  simp [sub_eq_add_neg]

/-! ## Section 1: Abstract Fredholm and analytic Fredholm theory on a complex Hilbert space -/

section AbstractFredholm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Fredholm dichotomy** for `1 - K`, `K` compact: invertible iff injective
(Mathlib's Fredholm alternative `IsCompactOperator.hasEigenvalue_or_mem_resolventSet`, via the
Riesz–Schauder wrapper `RieszSchauder.fredholm_alternative` at `μ = 1`). -/
theorem isUnit_one_sub_iff_injective {K : H →L[ℂ] H} (hK : IsCompactOperator K) :
    IsUnit (1 - K) ↔ Function.Injective ⇑(1 - K) := by
  constructor
  · intro h
    exact (ContinuousLinearMap.isUnit_iff_bijective.mp h).1
  · intro hinj
    rcases MathlibExt.Analysis.Normed.Operator.Compact.RieszSchauder.fredholm_alternative hK
      (one_ne_zero : (1 : ℂ) ≠ 0) with h | h
    · rw [one_smul] at h
      exact ContinuousLinearMap.isUnit_iff_bijective.mpr h
    · exfalso
      apply h.1
      rw [one_smul]
      exact LinearMap.ker_eq_bot.mpr hinj

/-- **Finite-dimensional resonance states:** for compact `K`, `ker (1 - K)` is
finite-dimensional. -/
theorem finiteDimensional_ker_one_sub {K : H →L[ℂ] H} (hK : IsCompactOperator K) :
    FiniteDimensional ℂ (LinearMap.ker ((1 - K : H →L[ℂ] H) : H →ₗ[ℂ] H)) := by
  have h := MathlibExt.Analysis.Normed.Operator.Compact.RieszSchauder.finiteDimensional_ker hK
    (one_ne_zero : (1 : ℂ) ≠ 0)
  rwa [one_smul] at h

/-- **Fredholm alternative, solution form:** for compact `K`, either `1 - K` is invertible, or there
is a nonzero resonance state `u = K u`. -/
theorem isUnit_or_exists_fixed {K : H →L[ℂ] H} (hK : IsCompactOperator K) :
    IsUnit (1 - K) ∨ ∃ u : H, u ≠ 0 ∧ K u = u := by
  by_cases h : Function.Injective ⇑(1 - K)
  · exact Or.inl ((isUnit_one_sub_iff_injective hK).mpr h)
  · right
    rw [Function.Injective] at h
    push Not at h
    obtain ⟨a, b, hab, hne⟩ := h
    refine ⟨a - b, sub_ne_zero.mpr hne, ?_⟩
    have h1 : (1 - K) (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have h2 : a - b - K (a - b) = 0 := by simpa using h1
    exact (sub_eq_zero.mp h2).symm

/-- **Finite-rank left splitting of a compact operator:** a finite-dimensional subspace `M` with
`‖(1 - P_M) T‖ ≤ ε`, `P_M` the orthogonal projection (from MathlibExt's
`CompactFiniteRankApprox.exists_finiteRank_approx`). -/
theorem exists_starProjection_split (T : H →L[ℂ] H) (hT : IsCompactOperator T) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (M : Submodule ℂ H) (_ : FiniteDimensional ℂ M),
      ‖(1 - M.starProjection) * T‖ ≤ ε := by
  obtain ⟨F, hFfin, hF⟩ :=
    MathlibExt.Analysis.InnerProductSpace.CompactFiniteRankApprox.exists_finiteRank_approx
      T hT hε
  refine ⟨LinearMap.range (F : H →ₗ[ℂ] H), hFfin, ?_⟩
  set M := LinearMap.range (F : H →ₗ[ℂ] H)
  have hQF : (1 - M.starProjection) * F = 0 := by
    ext x
    have hx : F x ∈ M := LinearMap.mem_range_self _ x
    simp [Submodule.starProjection_eq_self_iff.mpr hx]
  have hsplit : (1 - M.starProjection) * T = (1 - M.starProjection) * (T - F) := by
    rw [mul_sub, hQF, sub_zero]
  rw [hsplit, ← Submodule.starProjection_orthogonal']
  calc ‖Mᗮ.starProjection * (T - F)‖ ≤ ‖Mᗮ.starProjection‖ * ‖T - F‖ := norm_mul_le _ _
    _ ≤ 1 * ε := mul_le_mul Mᗮ.starProjection_norm_le hF (norm_nonneg _) zero_le_one
    _ = ε := one_mul ε


theorem differentiable_det {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    [FiniteDimensional ℂ M] :
    Differentiable ℂ (fun f : M →L[ℂ] M => f.det) := by
  classical
  let b := Module.finBasis ℂ M
  have hentry : ∀ i j, Differentiable ℂ
      (fun f : M →L[ℂ] M => LinearMap.toMatrix b b (f : M →ₗ[ℂ] M) i j) := by
    intro i j
    let L : (M →L[ℂ] M) →ₗ[ℂ] ℂ :=
      { toFun := fun f => LinearMap.toMatrix b b (f : M →ₗ[ℂ] M) i j
        map_add' := fun f g => by simp [LinearMap.toMatrix_apply]
        map_smul' := fun c f => by simp [LinearMap.toMatrix_apply] }
    exact (LinearMap.toContinuousLinearMap L).differentiable
  have hprod : ∀ (σ : Equiv.Perm (Fin (Module.finrank ℂ M)))
      (t : Finset (Fin (Module.finrank ℂ M))),
      Differentiable ℂ (fun f : M →L[ℂ] M =>
        ∏ i ∈ t, LinearMap.toMatrix b b (f : M →ₗ[ℂ] M) (σ i) i) := by
    intro σ t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hentry _ _).mul ih
  have hrepr : (fun f : M →L[ℂ] M => f.det) = fun f : M →L[ℂ] M =>
      ∑ σ : Equiv.Perm (Fin (Module.finrank ℂ M)),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, LinearMap.toMatrix b b (f : M →ₗ[ℂ] M) (σ i) i := by
    funext f
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hrepr]
  intro f
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  exact ((hprod σ Finset.univ) f).const_mul _

/-- local dichotomy -/
theorem local_dichotomy {K : ℂ → H →L[ℂ] H} {U : Set ℂ} (hU : IsOpen U)
    (hK : DifferentiableOn ℂ K U) (hc : ∀ z ∈ U, IsCompactOperator (K z)) {z₀ : ℂ}
    (hz₀ : z₀ ∈ U) :
    (∀ᶠ z in 𝓝 z₀, ¬ IsUnit (1 - K z)) ∨ (∀ᶠ z in 𝓝[≠] z₀, IsUnit (1 - K z)) := by
  obtain ⟨M, hMfin, hM⟩ :=
    exists_starProjection_split (K z₀) (hc z₀ hz₀) (by norm_num : (0 : ℝ) < 1 / 2)
  set P : H →L[ℂ] H := M.starProjection
  set R : ℂ → H →L[ℂ] H := fun z => (1 - P) * K z
  have hRc : ContinuousOn R U := continuousOn_const.mul hK.continuousOn
  set s : Set ℂ := U ∩ R ⁻¹' ball 0 1
  have hs : IsOpen s := hRc.isOpen_inter_preimage hU isOpen_ball
  have hz₀s : z₀ ∈ s := ⟨hz₀, by
    simp only [mem_preimage, mem_ball, dist_zero_right, R]
    exact hM.trans_lt (by norm_num)⟩
  have hRlt : ∀ z ∈ s, ‖R z‖ < 1 := fun z hz => by
    simpa [mem_ball, dist_zero_right] using hz.2
  have hunitR : ∀ z ∈ s, IsUnit (1 - R z) := fun z hz =>
    (Units.oneSub (R z) (hRlt z hz)).isUnit
  set B : ℂ → H →L[ℂ] H := fun z => Ring.inverse (1 - R z)
  have hB : ∀ z ∈ s, (1 - R z) * B z = 1 := fun z hz =>
    Ring.mul_inverse_cancel _ (hunitR z hz)
  set A : ℂ → M →L[ℂ] H := fun z => (B z).comp M.subtypeL
  set C : ℂ → H →L[ℂ] M := fun z => M.orthogonalProjectionOnto.comp (K z)
  have hfac : ∀ z ∈ s, 1 - K z = (1 - R z) * (1 - (A z).comp (C z)) := by
    intro z hz
    have h1 : (A z).comp (C z) = B z * (P * K z) := by
      ext x
      rfl
    rw [h1, mul_sub, mul_one, ← mul_assoc, hB z hz, one_mul]
    simp only [R, sub_mul, one_mul]
    abel
  have hiff : ∀ z ∈ s, IsUnit (1 - K z) ↔ IsUnit (1 - (C z).comp (A z)) := by
    intro z hz
    obtain ⟨u, hu⟩ := hunitR z hz
    rw [hfac z hz, ← hu, Units.isUnit_units_mul]
    exact ⟨fun h => (isUnit_one_sub_comp_of_isUnit (C z) (A z) h).1,
      fun h => (isUnit_one_sub_comp_of_isUnit (A z) (C z) h).1⟩
  set D : ℂ → ℂ := fun z => (1 - (C z).comp (A z)).det
  have hDunit : ∀ z, IsUnit (1 - (C z).comp (A z)) ↔ D z ≠ 0 := by
    intro z
    rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero]
  have hDdiff : DifferentiableOn ℂ D s := by
    intro z hz
    have hKz : DifferentiableAt ℂ K z := (hK z hz.1).differentiableAt (hU.mem_nhds hz.1)
    have hRz : DifferentiableAt ℂ R z := (differentiableAt_const _).mul hKz
    have hBz : DifferentiableAt ℂ B z :=
      ((differentiableAt_const _).sub hRz).inverse (hunitR z hz)
    have hAz : DifferentiableAt ℂ A z := hBz.clm_comp (differentiableAt_const _)
    have hCz : DifferentiableAt ℂ C z := (differentiableAt_const _).clm_comp hKz
    exact (differentiable_det.differentiableAt.comp z
      ((differentiableAt_const _).sub (hCz.clm_comp hAz))).differentiableWithinAt
  have hDan : AnalyticAt ℂ D z₀ := hDdiff.analyticAt (hs.mem_nhds hz₀s)
  rcases hDan.eventually_eq_zero_or_eventually_ne_zero with h | h
  · left
    filter_upwards [h, hs.mem_nhds hz₀s] with z hz hzs
    rw [hiff z hzs, hDunit]
    exact not_not.mpr hz
  · right
    filter_upwards [h, nhdsWithin_le_nhds (hs.mem_nhds hz₀s)] with z hz hzs
    rw [hiff z hzs, hDunit]
    exact hz

theorem eventually_isUnit_of_isUnit {K : ℂ → H →L[ℂ] H} {U : Set ℂ} (hU : IsOpen U)
    (hK : DifferentiableOn ℂ K U) {z : ℂ} (hz : z ∈ U) (hu : IsUnit (1 - K z)) :
    ∀ᶠ w in 𝓝 z, IsUnit (1 - K w) := by
  have hcont : ContinuousAt (fun w => 1 - K w) z :=
    continuousAt_const.sub ((hK z hz).differentiableAt (hU.mem_nhds hz)).continuousAt
  exact hcont.eventually (Units.isOpen.mem_nhds hu)

/-- analytic Fredholm -/
theorem analytic_fredholm {K : ℂ → H →L[ℂ] H} {U : Set ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hK : DifferentiableOn ℂ K U)
    (hc : ∀ z ∈ U, IsCompactOperator (K z)) {z₁ : ℂ} (hz₁ : z₁ ∈ U)
    (h1 : IsUnit (1 - K z₁)) :
    ∀ z ∈ U, ∀ᶠ w in 𝓝[≠] z, IsUnit (1 - K w) := by
  set u : Set ℂ := {z | ∀ᶠ w in 𝓝 z, ¬ IsUnit (1 - K w)}
  set v : Set ℂ := interior {z | ∃ᶠ w in 𝓝 z, IsUnit (1 - K w)}
  have hu : IsOpen u := isOpen_setOfPred_eventually_nhds
  have hcover : ∀ z ∈ U, z ∉ u → (∀ᶠ w in 𝓝[≠] z, IsUnit (1 - K w)) ∧ z ∈ v := by
    intro z hz hzu
    have hdich := (local_dichotomy hU hK hc hz).resolve_left hzu
    refine ⟨hdich, ?_⟩
    rw [mem_interior_iff_mem_nhds]
    have hE : ∀ᶠ w in 𝓝 z, w ≠ z → IsUnit (1 - K w) := eventually_nhdsWithin_iff.mp hdich
    filter_upwards [hE.eventually_nhds] with w hw
    change ∃ᶠ w' in 𝓝 w, IsUnit (1 - K w')
    by_cases hwz : w = z
    · subst hwz
      exact hdich.frequently.filter_mono nhdsWithin_le_nhds
    · exact ((eventually_ne_nhds hwz).frequently.and_eventually hw).mono fun w' h => h.2 h.1
  have hz₁v : z₁ ∈ v := by
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [(eventually_isUnit_of_isUnit hU hK hz₁ h1).eventually_nhds] with w hw
    exact hw.frequently
  have huU : U ∩ u = ∅ := by
    by_contra hne
    obtain ⟨z, hzU, hzu, hzv⟩ := hUc u v hu isOpen_interior
      (fun z hz => by
        by_cases hzu : z ∈ u
        · exact Or.inl hzu
        · exact Or.inr (hcover z hz hzu).2)
      (Set.nonempty_iff_ne_empty.mpr hne) ⟨z₁, hz₁, hz₁v⟩
    have hf : ∃ᶠ w in 𝓝 z, IsUnit (1 - K w) := interior_subset hzv
    obtain ⟨w, hw1, hw2⟩ := (hf.and_eventually hzu).exists
    exact hw2 hw1
  intro z hz
  have hzu : z ∉ u := fun h => (Set.eq_empty_iff_forall_notMem.mp huU) z ⟨hz, h⟩
  exact (hcover z hz hzu).1

end AbstractFredholm

/-! ## Sections 2–3: Hilbert–Schmidt integral operators on `L²(μ)` -/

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

def kernelApply (μ : Measure α) (k : α × α → ℂ) (f : α → ℂ) (x : α) : ℂ :=
  ∫ y, k (x, y) * f y ∂μ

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


theorem kernelApply_congr_right {k : α × α → ℂ} {f g : α → ℂ} (h : f =ᵐ[μ] g) (x : α) :
    kernelApply μ k f x = kernelApply μ k g x := by
  unfold kernelApply
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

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

theorem kernelApply_ae_congr_left {k k' : α × α → ℂ} (h : k =ᵐ[μ.prod μ] k') (f : α → ℂ) :
    ∀ᵐ x ∂μ, kernelApply μ k f x = kernelApply μ k' f x := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
  unfold kernelApply
  refine integral_congr_ae ?_
  filter_upwards [hx] with y hy
  rw [hy]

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

/-! ## Section 4: the 2D Lippmann–Schwinger operator -/

/-- Restricted volume on `X ⊆ ℝ²`. -/
abbrev volX (X : Set R2) : Measure R2 := (volume : Measure R2).restrict X

section GreenL2

variable {k : ℝ} (hk : 0 < k)

include hk in
/-- `‖Φ_k(z)‖² ≤ C |z|^{-1/2}`, from R5b's `‖Φ_k(z)‖ ≤ C' |z|^{-1/4}`. -/
theorem norm_green2D_sq_le_rpow (z : R2) :
    ‖green2D k z‖ ^ 2 ≤ (1 / 4 * hankelSmallConst (1 / 4) * k ^ (-(1 / 4 : ℝ))) ^ 2 *
      ‖z‖ ^ (-(1 / 2 : ℝ)) := by
  have h := norm_green2D_le_rpow hk z
  have h0 : 0 ≤ ‖green2D k z‖ := norm_nonneg _
  calc ‖green2D k z‖ ^ 2
      ≤ (1 / 4 * hankelSmallConst (1 / 4) * k ^ (-(1 / 4 : ℝ)) * ‖z‖ ^ (-(1 / 4 : ℝ))) ^ 2 :=
        pow_le_pow_left₀ h0 h 2
    _ = _ := by
        rw [mul_pow, ← Real.rpow_natCast (‖z‖ ^ (-(1 / 4 : ℝ))) 2,
          ← Real.rpow_mul (norm_nonneg _)]
        norm_num

include hk in
/-- `Φ_k ∈ L²` on every ball centred at the origin. -/
theorem memLp_green2D_ball (ρ : ℝ) :
    MemLp (green2D k) 2 ((volume : Measure R2).restrict (Metric.ball 0 ρ)) := by
  have hm : AEStronglyMeasurable (green2D k) ((volume : Measure R2).restrict (Metric.ball 0 ρ)) :=
    (measurable_green2D k).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine integrableOn_ball_of_norm_le_rpow (by simp) (α := 1 / 2)
    (C := (1 / 4 * hankelSmallConst (1 / 4) * k ^ (-(1 / 4 : ℝ))) ^ 2) (by simp; norm_num)
    (Eventually.of_forall fun x => ?_)
    ((measurable_green2D k).norm.pow_const 2).aestronglyMeasurable
  rw [Real.norm_of_nonneg (by positivity)]
  exact norm_green2D_sq_le_rpow hk x

/-- The `L²` mass of `Φ_k` on the ball of radius `2R + 1`. -/
def greenL2Mass (k R : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in Metric.ball (0 : R2) (2 * R + 1), ‖green2D k z‖ₑ ^ (2 : ℝ)

include hk in
theorem greenL2Mass_lt_top (R : ℝ) : greenL2Mass k R < ⊤ := by
  have hm := memLp_green2D_ball hk (2 * R + 1)
  unfold greenL2Mass
  rw [← eLpNorm_two_rpow_eq hm.aestronglyMeasurable]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hm.eLpNorm_ne_top

/-- **Uniform `L²` bound on translates of `Φ_k`:** for `X ⊆ closedBall 0 R` and `‖y‖ ≤ R`,
`∫_X |Φ_k(x - y)|² dx ≤ ∫_{B(0, 2R+1)} |Φ_k|²`. -/
theorem lintegral_green2D_sub_sq_le {X : Set R2} {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R2) R) {y : R2} (hy : ‖y‖ ≤ R) :
    ∫⁻ x in X, ‖green2D k (x - y)‖ₑ ^ (2 : ℝ) ≤ greenL2Mass k R := by
  set B := Metric.ball (0 : R2) (2 * R + 1)
  set g : R2 → ℝ≥0∞ := B.indicator fun z => ‖green2D k z‖ₑ ^ (2 : ℝ)
  calc ∫⁻ x in X, ‖green2D k (x - y)‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ x in X, g (x - y) := by
        refine setLIntegral_mono ?_ fun x hx => ?_
        · exact (((measurable_green2D k).eNorm.pow_const _).indicator measurableSet_ball).comp
            (measurable_id.sub_const y)
        · have hx' : ‖x‖ ≤ R := by simpa using hXsub hx
          have hmem : x - y ∈ B := by
            rw [mem_ball_zero_iff]
            linarith [norm_sub_le x y]
          simp only [g, Set.indicator_of_mem hmem, le_refl]
    _ ≤ ∫⁻ x, g (x - y) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ z, g z := lintegral_sub_right_eq_self g y
    _ = greenL2Mass k R := lintegral_indicator measurableSet_ball _

end GreenL2

/-! ## Section 5: the Lippmann–Schwinger kernel and operator on `L²(X)` -/

section Operator

variable {k : ℝ} (hk : 0 < k) {X : Set R2} (hX : MeasurableSet X) {R : ℝ}
  (hXsub : X ⊆ Metric.closedBall (0 : R2) R)

/-- The 2D Lippmann–Schwinger kernel `k² Φ_k(x - y) η(y)` on `X × X`. -/
def lsKernelFun (k : ℝ) (η : Lp ℂ 2 (volX X)) (p : R2 × R2) : ℂ :=
  ((k ^ 2 : ℝ) : ℂ) * green2D k (p.1 - p.2) * (η : R2 → ℂ) p.2

theorem aestronglyMeasurable_lsKernelFun (η : Lp ℂ 2 (volX X)) :
    AEStronglyMeasurable (lsKernelFun k η) ((volX X).prod (volX X)) :=
  (aestronglyMeasurable_const.mul
    ((measurable_green2D k).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable).mul
    (Lp.aestronglyMeasurable η).comp_snd

include hk hX hXsub in
/-- **Hilbert–Schmidt bound:** `∫∫_{X×X} |k² Φ_k(x - y) η(y)|² ≤ k⁴ ‖Φ_k‖²_{L²(B_{2R+1})} ‖η‖²`. -/
theorem lintegral_lsKernelFun_le (η : Lp ℂ 2 (volX X)) :
    ∫⁻ p, ‖lsKernelFun k η p‖ₑ ^ (2 : ℝ) ∂(volX X).prod (volX X) ≤
      ‖((k ^ 2 : ℝ) : ℂ)‖ₑ ^ (2 : ℝ) * greenL2Mass k R *
        ∫⁻ y, ‖(η : R2 → ℂ) y‖ₑ ^ (2 : ℝ) ∂volX X := by
  have hg := aestronglyMeasurable_lsKernelFun (k := k) η
  rw [lintegral_prod_symm _ (hg.aemeasurable.eNorm.pow_const _)]
  set c : ℝ≥0∞ := ‖((k ^ 2 : ℝ) : ℂ)‖ₑ ^ (2 : ℝ)
  set M : ℝ≥0∞ := greenL2Mass k R
  calc ∫⁻ y, ∫⁻ x, ‖lsKernelFun k η (x, y)‖ₑ ^ (2 : ℝ) ∂volX X ∂volX X
      ≤ ∫⁻ y, c * M * ‖(η : R2 → ℂ) y‖ₑ ^ (2 : ℝ) ∂volX X := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hX] with y hy
        have hyR : ‖y‖ ≤ R := by simpa using hXsub hy
        have hpt : ∀ x, ‖lsKernelFun k η (x, y)‖ₑ ^ (2 : ℝ) =
            (c * ‖(η : R2 → ℂ) y‖ₑ ^ (2 : ℝ)) * ‖green2D k (x - y)‖ₑ ^ (2 : ℝ) := by
          intro x
          simp only [lsKernelFun, eNorm_mul, c,
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
          ring
        simp only [hpt]
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top)
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top))]
        calc c * ‖(η : R2 → ℂ) y‖ₑ ^ (2 : ℝ) * ∫⁻ x in X, ‖green2D k (x - y)‖ₑ ^ (2 : ℝ)
            ≤ c * ‖(η : R2 → ℂ) y‖ₑ ^ (2 : ℝ) * M := by
              gcongr
              exact lintegral_green2D_sub_sq_le hXsub hyR
          _ = c * M * ‖(η : R2 → ℂ) y‖ₑ ^ (2 : ℝ) := by ring
    _ = c * M * ∫⁻ y, ‖(η : R2 → ℂ) y‖ₑ ^ (2 : ℝ) ∂volX X :=
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top)
          (greenL2Mass_lt_top hk R).ne)

include hk hX hXsub in
theorem memLp_lsKernelFun (η : Lp ℂ 2 (volX X)) :
    MemLp (lsKernelFun k η) 2 ((volX X).prod (volX X)) := by
  have hg := aestronglyMeasurable_lsKernelFun (k := k) η
  have hη : ∫⁻ y, ‖(η : R2 → ℂ) y‖ₑ ^ (2 : ℝ) ∂volX X < ⊤ := by
    rw [← eLpNorm_two_rpow_eq (Lp.aestronglyMeasurable η)]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (Lp.eLpNorm_ne_top η)
  rw [memLp_iff, ← ENNReal.rpow_lt_top_iff_of_pos two_pos, eLpNorm_two_rpow_eq hg]
  refine (lintegral_lsKernelFun_le hk hX hXsub η).trans_lt ?_
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) eNorm_ne_top) (greenL2Mass_lt_top hk R)) hη

/-- The kernel `k² Φ_k(x - y) η(y)` as an element of `L²(X × X)`. -/
def lsKernel2D (η : Lp ℂ 2 (volX X)) : Lp ℂ 2 ((volX X).prod (volX X)) :=
  (memLp_lsKernelFun hk hX hXsub η).toLp _

/-- **The 2D Lippmann–Schwinger operator** `(V_k η) u = k² ∫_X Φ_k(· - y) η(y) u(y) dy` on `L²(X)`,
`Φ_k = (i/4) H₀⁽¹⁾(k|·|)` (R5a's `green2D`), as the Hilbert–Schmidt operator of `lsKernel2D`. -/
def lsOp2D (η : Lp ℂ 2 (volX X)) : Lp ℂ 2 (volX X) →L[ℂ] Lp ℂ 2 (volX X) :=
  hsOp (lsKernel2D hk hX hXsub η)

/-- `V_k η` acts by the Lippmann–Schwinger integral, for a.e. `x ∈ X`. -/
theorem lsOp2D_ae_eq (η f : Lp ℂ 2 (volX X)) :
    ∀ᵐ x ∂volX X, lsOp2D hk hX hXsub η f x =
      ∫ y in X, ((k ^ 2 : ℝ) : ℂ) * green2D k (x - y) * (η : R2 → ℂ) y * f y := by
  have hker : (lsKernel2D hk hX hXsub η : R2 × R2 → ℂ) =ᵐ[(volX X).prod (volX X)]
      lsKernelFun k η := MemLp.coeFn_toLp _
  filter_upwards [hsApply_ae_eq (lsKernel2D hk hX hXsub η) f,
    kernelApply_ae_congr_left hker (f : R2 → ℂ)] with x h1 h2
  rw [lsOp2D, hsOp_apply, h1, h2]
  rfl

/-- **Compactness:** `V_k η` is compact on `L²(X)` for every `k > 0` and every `η ∈ L²(X)`. -/
theorem isCompactOperator_lsOp2D (η : Lp ℂ 2 (volX X)) :
    IsCompactOperator (lsOp2D hk hX hXsub η) :=
  isCompactOperator_hsOp _

theorem norm_lsOp2D_le (η : Lp ℂ 2 (volX X)) :
    ‖lsOp2D hk hX hXsub η‖ ≤ ‖lsKernel2D hk hX hXsub η‖ :=
  norm_hsOp_le _

/-- `V_k` is linear in the contrast: `V_k (t η) = t V_k η`. -/
theorem lsKernel2D_smul (t : ℂ) (η : Lp ℂ 2 (volX X)) :
    lsKernel2D hk hX hXsub (t • η) = t • lsKernel2D hk hX hXsub η := by
  apply Lp.ext
  have hsnd := (Measure.quasiMeasurePreserving_snd (μ := volX X) (ν := volX X)).ae
    (Lp.coeFn_smul t η)
  filter_upwards [(memLp_lsKernelFun hk hX hXsub (t • η)).coeFn_toLp,
    Lp.coeFn_smul t (lsKernel2D hk hX hXsub η),
    (memLp_lsKernelFun hk hX hXsub η).coeFn_toLp, hsnd] with p h1 h2 h3 h4
  change ((memLp_lsKernelFun hk hX hXsub (t • η)).toLp _ : R2 × R2 → ℂ) p = _
  rw [h1, h2, Pi.smul_apply]
  change _ = t • ((memLp_lsKernelFun hk hX hXsub η).toLp _ : R2 × R2 → ℂ) p
  rw [h3]
  simp only [lsKernelFun, h4, Pi.smul_apply, smul_eq_mul]
  ring

theorem lsOp2D_smul (t : ℂ) (η : Lp ℂ 2 (volX X)) :
    lsOp2D hk hX hXsub (t • η) = t • lsOp2D hk hX hXsub η := by
  rw [lsOp2D, lsKernel2D_smul, map_smul, lsOp2D]

theorem lsOp2D_zero : lsOp2D hk hX hXsub (0 : Lp ℂ 2 (volX X)) = 0 := by
  have h := lsOp2D_smul hk hX hXsub 0 (0 : Lp ℂ 2 (volX X))
  rw [zero_smul] at h
  rw [h]
  ext1 f
  simp

end Operator

/-! ## Section 6: Fredholm theory — existence iff uniqueness, resonances -/

section Fredholm

variable {k : ℝ} (hk : 0 < k) {X : Set R2} (hX : MeasurableSet X) {R : ℝ}
  (hXsub : X ⊆ Metric.closedBall (0 : R2) R) (η : Lp ℂ 2 (volX X))

/-- **Fredholm reduction (2D forward field existence ⇔ uniqueness):** for every `k > 0` and every
`L²` contrast `η` on the bounded scatterer `X ⊆ ℝ²`, `1 - V_k η` is invertible on `L²(X)` iff the
homogeneous Lippmann–Schwinger equation `u = V_k η u` has only the zero solution. -/
theorem isUnit_one_sub_lsOp2D_iff :
    IsUnit (1 - lsOp2D hk hX hXsub η) ↔
      ∀ u : Lp ℂ 2 (volX X), lsOp2D hk hX hXsub η u = u → u = 0 := by
  rw [isUnit_one_sub_iff_injective (isCompactOperator_lsOp2D hk hX hXsub η),
    injective_iff_map_eq_zero]
  constructor
  · intro h u hu
    exact h u (by simp [hu])
  · intro h u hu
    refine h u ?_
    have h2 : u - lsOp2D hk hX hXsub η u = 0 := by simpa using hu
    exact (sub_eq_zero.mp h2).symm

/-- **Fredholm alternative:** either `1 - V_k η` is invertible, or a nonzero resonance state
`u = V_k η u` exists in `L²(X)`. -/
theorem isUnit_or_exists_resonanceState2D :
    IsUnit (1 - lsOp2D hk hX hXsub η) ∨
      ∃ u : Lp ℂ 2 (volX X), u ≠ 0 ∧ lsOp2D hk hX hXsub η u = u :=
  isUnit_or_exists_fixed (isCompactOperator_lsOp2D hk hX hXsub η)

/-- Resonance states form a finite-dimensional space. -/
theorem finiteDimensional_resonanceStates2D :
    FiniteDimensional ℂ
      (LinearMap.ker ((1 - lsOp2D hk hX hXsub η : Lp ℂ 2 (volX X) →L[ℂ] Lp ℂ 2 (volX X)) :
        Lp ℂ 2 (volX X) →ₗ[ℂ] Lp ℂ 2 (volX X))) :=
  finiteDimensional_ker_one_sub (isCompactOperator_lsOp2D hk hX hXsub η)

/-- **The forward field:** `u = (1 - V_k η)⁻¹ u₀`, the total field for the incident field `u₀`. -/
def totalField2D (u₀ : Lp ℂ 2 (volX X)) : Lp ℂ 2 (volX X) :=
  Ring.inverse (1 - lsOp2D hk hX hXsub η) u₀

/-- Under uniqueness, the total field solves the Lippmann–Schwinger equation `u = u₀ + V_k η u`. -/
theorem totalField2D_eq (h : IsUnit (1 - lsOp2D hk hX hXsub η)) (u₀ : Lp ℂ 2 (volX X)) :
    totalField2D hk hX hXsub η u₀ = u₀ + lsOp2D hk hX hXsub η (totalField2D hk hX hXsub η u₀) := by
  have h1 : (1 - lsOp2D hk hX hXsub η) * Ring.inverse (1 - lsOp2D hk hX hXsub η) = 1 :=
    Ring.mul_inverse_cancel _ h
  have h2 := congrArg (fun T : Lp ℂ 2 (volX X) →L[ℂ] Lp ℂ 2 (volX X) => T u₀) h1
  simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self] at h2
  unfold totalField2D
  exact eq_add_of_sub_eq h2

/-- **Unique solvability of the 2D Lippmann–Schwinger equation** for every incident field, as soon
as the homogeneous equation has only the zero solution. -/
theorem existsUnique_lsSolution2D
    (huniq : ∀ u : Lp ℂ 2 (volX X), lsOp2D hk hX hXsub η u = u → u = 0)
    (u₀ : Lp ℂ 2 (volX X)) :
    ∃! u : Lp ℂ 2 (volX X), u = u₀ + lsOp2D hk hX hXsub η u := by
  have h := (isUnit_one_sub_lsOp2D_iff hk hX hXsub η).mpr huniq
  refine ⟨totalField2D hk hX hXsub η u₀, totalField2D_eq hk hX hXsub η h u₀, fun v hv => ?_⟩
  have hd : lsOp2D hk hX hXsub η (v - totalField2D hk hX hXsub η u₀) =
      v - totalField2D hk hX hXsub η u₀ := by
    have e1 : u₀ + lsOp2D hk hX hXsub η v = v := (hv : v = _).symm
    have e2 := (totalField2D_eq hk hX hXsub η h u₀).symm
    rw [map_sub, eq_sub_of_add_eq' e1, eq_sub_of_add_eq' e2]
    abel
  exact sub_eq_zero.mp (huniq _ hd)

/-- **Continuous dependence:** `‖u‖ ≤ ‖(1 - V_k η)⁻¹‖ ‖u₀‖`. -/
theorem norm_totalField2D_le (u₀ : Lp ℂ 2 (volX X)) :
    ‖totalField2D hk hX hXsub η u₀‖ ≤ ‖Ring.inverse (1 - lsOp2D hk hX hXsub η)‖ * ‖u₀‖ :=
  ContinuousLinearMap.le_opNorm _ _

/-- **Pointwise form:** under uniqueness, for a.e. `x ∈ X`,
`u(x) = u₀(x) + k² ∫_X Φ_k(x - y) η(y) u(y) dy`. -/
theorem totalField2D_ae_eq (h : IsUnit (1 - lsOp2D hk hX hXsub η)) (u₀ : Lp ℂ 2 (volX X)) :
    ∀ᵐ x ∂volX X, totalField2D hk hX hXsub η u₀ x = u₀ x +
      ∫ y in X, ((k ^ 2 : ℝ) : ℂ) * green2D k (x - y) * (η : R2 → ℂ) y *
        totalField2D hk hX hXsub η u₀ y := by
  have he := totalField2D_eq hk hX hXsub η h u₀
  filter_upwards [lsOp2D_ae_eq hk hX hXsub η (totalField2D hk hX hXsub η u₀),
    Lp.coeFn_add u₀ (lsOp2D hk hX hXsub η (totalField2D hk hX hXsub η u₀))] with x h1 h2
  conv_lhs => rw [he]
  rw [h2, Pi.add_apply, h1]

/-- **Neumann (Born) regime:** small contrasts are non-resonant. -/
theorem isUnit_one_sub_lsOp2D_of_norm_lt (h : ‖lsOp2D hk hX hXsub η‖ < 1) :
    IsUnit (1 - lsOp2D hk hX hXsub η) :=
  (Units.oneSub _ h).isUnit

/-- The **resonant scalings** of `η`: `{t ∈ ℂ | 1 - V_k (t η) is not invertible}`. -/
def contrastResonanceSet2D : Set ℂ :=
  {t | ¬IsUnit (1 - lsOp2D hk hX hXsub (t • η))}

/-- **Analytic Fredholm in the contrast strength:** every `z ∈ ℂ` has a punctured neighbourhood
free of resonant scalings. -/
theorem eventually_not_mem_contrastResonanceSet2D (z : ℂ) :
    ∀ᶠ t in 𝓝[≠] z, t ∉ contrastResonanceSet2D hk hX hXsub η := by
  set T := lsOp2D hk hX hXsub η
  have hT := isCompactOperator_lsOp2D hk hX hXsub η
  have h := analytic_fredholm (K := fun t : ℂ => t • T) isOpen_univ isPreconnected_univ
    (differentiable_id.smul_const T).differentiableOn
    (fun t _ => by simpa only [FunLike.coe_smul] using hT.smul t) (mem_univ 0)
    (by
      convert (isUnit_one : IsUnit (1 : Lp ℂ 2 (volX X) →L[ℂ] Lp ℂ 2 (volX X))) using 1
      ext1 x; simp)
    z (mem_univ z)
  filter_upwards [h] with t ht using fun h' => h' (by rw [lsOp2D_smul]; exact ht)

theorem isClosed_contrastResonanceSet2D : IsClosed (contrastResonanceSet2D hk hX hXsub η) := by
  have hc : Continuous fun t : ℂ => 1 - lsOp2D hk hX hXsub (t • η) := by
    simp only [lsOp2D_smul]
    exact continuous_const.sub (continuous_id.smul continuous_const)
  exact (Units.isOpen.preimage hc).isClosed_compl

theorem finite_contrastResonanceSet2D_inter_closedBall (r : ℝ) :
    (contrastResonanceSet2D hk hX hXsub η ∩ Metric.closedBall 0 r).Finite := by
  have hc : IsCompact (contrastResonanceSet2D hk hX hXsub η ∩ Metric.closedBall 0 r) :=
    (isCompact_closedBall 0 r).inter_left (isClosed_contrastResonanceSet2D hk hX hXsub η)
  refine hc.finite ?_
  rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff]
  intro z _
  rw [Filter.inf_principal_eq_bot]
  filter_upwards [eventually_not_mem_contrastResonanceSet2D hk hX hXsub η z] with w hw hw'
  exact hw hw'.1

/-- **Countably many resonant scalings:** for every `k > 0` and every `L²` contrast `η`, the 2D
forward field exists for all but countably many complex multiples `t η`. -/
theorem countable_contrastResonanceSet2D : (contrastResonanceSet2D hk hX hXsub η).Countable := by
  have h : contrastResonanceSet2D hk hX hXsub η =
      ⋃ n : ℕ, contrastResonanceSet2D hk hX hXsub η ∩ Metric.closedBall 0 n := by
    ext w
    simp only [mem_iUnion, mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro hw
      obtain ⟨n, hn⟩ := exists_nat_ge ‖w‖
      exact ⟨n, hw, hn⟩
    · rintro ⟨_, hw, _⟩
      exact hw
  rw [h]
  exact countable_iUnion fun n =>
    (finite_contrastResonanceSet2D_inter_closedBall hk hX hXsub η n).countable

theorem zero_not_mem_contrastResonanceSet2D : (0 : ℂ) ∉ contrastResonanceSet2D hk hX hXsub η :=
  fun h => h (by rw [zero_smul, lsOp2D_zero, sub_zero]; exact isUnit_one)

end Fredholm

/-! ## Section 7: incident plane waves, the radiating scattered field and its far field -/

section FarField

variable {k : ℝ} (hk : 0 < k) {X : Set R2} (hX : MeasurableSet X) {R : ℝ}
  (hXsub : X ⊆ Metric.closedBall (0 : R2) R)

/-- The plane wave `e^{i k ⟨d, x⟩}` in `ℝ²`. -/
def planeWave2D (k : ℝ) (d x : R2) : ℂ :=
  Complex.exp (((k * inner ℝ d x : ℝ) : ℂ) * Complex.I)

theorem norm_planeWave2D (k : ℝ) (d x : R2) : ‖planeWave2D k d x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem continuous_planeWave2D (k : ℝ) (d : R2) : Continuous (planeWave2D k d) := by
  unfold planeWave2D; fun_prop

include hXsub in
theorem isFiniteMeasure_volX : IsFiniteMeasure (volX X) :=
  isFiniteMeasure_restrict.mpr
    (ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hXsub))

include hXsub in
theorem memLp_planeWave2D (k : ℝ) (d : R2) : MemLp (planeWave2D k d) 2 (volX X) := by
  have := isFiniteMeasure_volX hXsub
  exact MemLp.of_bound (continuous_planeWave2D k d).aestronglyMeasurable 1
    (Eventually.of_forall fun x => (norm_planeWave2D k d x).le)

/-- The incident plane wave in direction `d`, as an element of `L²(X)`. -/
def incidentPlaneWave2D (k : ℝ) (d : R2) : Lp ℂ 2 (volX X) :=
  (memLp_planeWave2D hXsub k d).toLp _

/-- The radiating source `s = k² η u` of the scattered field, extended by zero off `X`. -/
def lsSource2D (k : ℝ) (η u : Lp ℂ 2 (volX X)) : R2 → ℂ :=
  X.indicator fun y => ((k ^ 2 : ℝ) : ℂ) * (η : R2 → ℂ) y * u y

include hX in
/-- `s = k² η u ∈ L¹(ℝ²)` (Cauchy–Schwarz on `X`). -/
theorem integrable_lsSource2D (k : ℝ) (η u : Lp ℂ 2 (volX X)) :
    Integrable (lsSource2D (X := X) k η u) := by
  unfold lsSource2D
  rw [integrable_indicator_iff hX]
  have h := (Lp.memLp η).integrable_mul (Lp.memLp u) (p := 2) (q := 2)
  refine (h.const_mul ((k ^ 2 : ℝ) : ℂ)).congr (Eventually.of_forall fun y => ?_)
  simp only [Pi.mul_apply]
  ring

include hXsub in
theorem lsSource2D_eq_zero (k : ℝ) (η u : Lp ℂ 2 (volX X)) {y : R2} (hy : R < ‖y‖) :
    lsSource2D (X := X) k η u y = 0 := by
  unfold lsSource2D
  refine Set.indicator_of_notMem (fun hyX => ?_) _
  have : ‖y‖ ≤ R := by simpa using hXsub hyX
  linarith

include hX in
/-- For a bounded contrast (`‖η‖ ≤ B` a.e. on `X`), the source is also in `L²(ℝ²)`. -/
theorem memLp_lsSource2D_of_bounded (k : ℝ) (η u : Lp ℂ 2 (volX X)) {B : ℝ}
    (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B) :
    MemLp (lsSource2D (X := X) k η u) 2 := by
  unfold lsSource2D
  rw [memLp_indicator_iff_restrict hX.nullMeasurableSet]
  refine (Lp.memLp u).of_le_mul (c := ‖((k ^ 2 : ℝ) : ℂ)‖ * B)
    ((aestronglyMeasurable_const.mul (Lp.aestronglyMeasurable η)).mul
      (Lp.aestronglyMeasurable u)) ?_
  filter_upwards [hB] with y hy
  rw [norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy (norm_nonneg _)) (norm_nonneg _)

/-- **The scattered field** `u^s(x) = k² ∫_X Φ_k(x - y) η(y) u(y) dy`, defined at every `x ∈ ℝ²`. -/
def scatteredField2D (k : ℝ) (η u : Lp ℂ 2 (volX X)) (x : R2) : ℂ :=
  volumePotential2D k (lsSource2D (X := X) k η u) x

/-- **The far-field pattern** of the scattered field on `S¹`. -/
def lsFarField2D (k : ℝ) (η u : Lp ℂ 2 (volX X)) (θ : R2) : ℂ :=
  farField2D k (lsSource2D (X := X) k η u) θ

/-- **On `X` the scattered field is `V_k η u`:** for a.e. `x ∈ X`,
`(V_k η u)(x) = u^s(x)`; so `u = u₀ + u^s` on `X` for a Lippmann–Schwinger solution, and `u^s` is
the radiating volume potential on all of `ℝ²`. -/
theorem lsOp2D_ae_eq_scatteredField2D (η u : Lp ℂ 2 (volX X)) :
    ∀ᵐ x ∂volX X, lsOp2D hk hX hXsub η u x = scatteredField2D k η u x := by
  filter_upwards [lsOp2D_ae_eq hk hX hXsub η u] with x hx
  rw [hx, scatteredField2D, volumePotential2D, lsSource2D]
  have hind : ∀ y, green2D k (x - y) *
      X.indicator (fun y => ((k ^ 2 : ℝ) : ℂ) * (η : R2 → ℂ) y * u y) y =
      X.indicator (fun y => green2D k (x - y) * (((k ^ 2 : ℝ) : ℂ) * (η : R2 → ℂ) y * u y)) y := by
    intro y
    by_cases hy : y ∈ X <;> simp [hy]
  simp_rw [hind]
  rw [integral_indicator hX]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  ring

include hk hX hXsub in
/-- **The far field is the far-field limit of the scattered field:** along every unit direction,
`√r e^{-ikr} u^s(rθ) → A(θ)`. -/
theorem tendsto_scatteredField2D_lsFarField2D (hR : 0 ≤ R) (η u : Lp ℂ 2 (volX X)) {θ : R2}
    (hθ : ‖θ‖ = 1) :
    Tendsto (fun r : ℝ => (Real.sqrt r : ℂ) * Complex.exp ((((-(k * r)) : ℝ) : ℂ) * Complex.I) *
      scatteredField2D k η u (r • θ)) atTop (𝓝 (lsFarField2D k η u θ)) :=
  tendsto_volumePotential2D_farField2D hk hR (integrable_lsSource2D hX k η u)
    (fun _ hy => lsSource2D_eq_zero hXsub k η u hy) hθ

include hk hX hXsub in
/-- **Rellich for the 2D Lippmann–Schwinger scattered field** (R5d-2 instantiated): for a bounded
contrast, a vanishing far field forces the scattered field to vanish outside `closedBall 0 R`. -/
theorem scatteredField2D_eq_zero_of_lsFarField2D_eq_zero (hR : 0 ≤ R) (η u : Lp ℂ 2 (volX X))
    {B : ℝ} (hB : ∀ᵐ y ∂volX X, ‖(η : R2 → ℂ) y‖ ≤ B)
    (hff : ∀ θ : R2, ‖θ‖ = 1 → lsFarField2D k η u θ = 0) {x : R2} (hx : R < ‖x‖) :
    scatteredField2D k η u x = 0 :=
  rellich_volumePotential2D hk (integrable_lsSource2D hX k η u)
    (memLp_lsSource2D_of_bounded hX k η u hB) hR (fun _ hy => lsSource2D_eq_zero hXsub k η u hy)
    hff hx

end FarField

end MathlibExt.Analysis.Scattering.LippmannSchwingerFredholm2D
