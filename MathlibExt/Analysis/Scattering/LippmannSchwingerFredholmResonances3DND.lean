/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND
public import MathlibExt.Analysis.Normed.Operator.Compact.RieszSchauder
public import MathlibExt.Analysis.InnerProductSpace.CompactFiniteRankApprox
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Lippmann–Schwinger Fredholm Resonances in 3D (Track Z, rung Z4)

For a bounded measurable scatterer `X ⊆ closedBall 0 R ⊆ ℝ³` and a contrast `η ∈ L^∞(X)`, the
Lippmann–Schwinger operator on `L²(X)` is
`(V_w η f)(x) = ∫_X w² G_{-i w}(x - y) η(y) f(y) dy`, `G_{-i w}(z) = e^{i w |z|} / (4 π |z|)`
(Z1's `dampedGreen3D (-I * w)`), for every complex frequency `w`.

## Main results

* `isUnit_one_sub_iff_injective`, `finiteDimensional_ker_one_sub`, `isUnit_or_exists_fixed`:
  Fredholm dichotomy for `1 - K`, `K` compact, on a complex Hilbert space.
* `analytic_fredholm`: **analytic Fredholm theorem** — for an operator family `K` holomorphic and
  compact on a connected open `U` with `1 - K z₁` invertible somewhere, the non-invertibility set
  of `1 - K` is discrete in `U`. Proved by a local finite-rank splitting
  (`exists_starProjection_split`, `‖(1 - P_M) K z₀‖ ≤ 1/2`), a Neumann inverse, the push-through
  identity (Step 39 `isUnit_one_sub_comp_of_isUnit`) and the holomorphic determinant on `M`.
* `isCompactOperator_hsOp`, `norm_hsOp_le`: Hilbert–Schmidt integral operators with kernel in
  `L²(μ ⊗ μ)` are bounded by `‖k‖_{L²}` and compact.
* `lsOp_ae_eq`, `isCompactOperator_lsOp`, `differentiable_lsOp`: `V_w η` is the Lippmann–Schwinger
  integral operator above, compact for every `w`, and entire in `w` (its kernel is dominated by the
  Coulomb kernel `|η(y)| / (4 π |x - y|) ∈ L²(X × X)`, with an explicit `O(|w - z|²)` Taylor bound).
* `mem_lsResonanceSet_iff`, `finiteDimensional_lsResonanceStates`: `w` is a resonance iff there is
  a nonzero `u = V_w η u`; resonance states form a finite-dimensional space.
* `eventually_not_mem_lsResonanceSet`, `isClosed_lsResonanceSet`,
  `discreteTopology_lsResonanceSet`, `finite_lsResonanceSet_inter_closedBall`,
  `countable_lsResonanceSet`: the resonance set `Σ(η)` is closed and discrete in `ℂ`, has finitely
  many points in every disc, and is countable; `zero_not_mem_lsResonanceSet` and
  `not_mem_lsResonanceSet_of_small` give an explicit resonance-free disc around `0`.

## Honest scope

Compactness is proved through the Hilbert–Schmidt route (kernel in `L²(X × X)`), not through radial
truncation and Stone–Weierstrass; it covers every complex `w` at once.

NOT ATTACKED: the bridge `Σ(I • σ) ∩ Q₁ = ∅` from Step 40's accretive non-resonance
(`isUnit_one_sub_G_dampedHelmholtz3D_of_z_accretive`), which is stated on `L²(ℝ³)` and `L^∞(X)` and
would need an identification of `V_w η` on `L²(X)` with that whole-space conjugate.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND
  (isUnit_one_sub_comp_of_isUnit)
open scoped ENNReal NNReal ComplexConjugate

namespace MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND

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

/-! ## Section 4: The Lippmann–Schwinger kernel on `X × X` -/

variable {X : Set R3}

section LSKernel

/-- The phase `s(w, r) = w² e^{i w r}`. -/
def lsPhase (w : ℂ) (r : ℝ) : ℂ := w ^ 2 * Complex.exp (Complex.I * w * r)

/-- Its `w`-derivative `(2 w + i r w²) e^{i w r}`. -/
def lsPhaseDeriv (w : ℂ) (r : ℝ) : ℂ :=
  (2 * w + Complex.I * r * w ^ 2) * Complex.exp (Complex.I * w * r)

theorem continuous_lsPhase (w : ℂ) : Continuous (lsPhase w) := by
  unfold lsPhase; fun_prop

theorem continuous_lsPhaseDeriv (w : ℂ) : Continuous (lsPhaseDeriv w) := by
  have h1 : Continuous (fun r : ℝ => (r : ℂ)) := Complex.continuous_ofReal
  exact (continuous_const.add ((continuous_const.mul h1).mul continuous_const)).mul
    (Complex.continuous_exp.comp (continuous_const.mul h1))

theorem norm_exp_I_mul_le (w : ℂ) {r R : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ R) :
    ‖Complex.exp (Complex.I * w * r)‖ ≤ Real.exp (‖w‖ * R) := by
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hr0]
  exact mul_le_mul_of_nonneg_left hr (norm_nonneg _)

theorem norm_lsPhase_le (w : ℂ) {r R : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ R) :
    ‖lsPhase w r‖ ≤ ‖w‖ ^ 2 * Real.exp (‖w‖ * R) := by
  unfold lsPhase
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (norm_exp_I_mul_le w hr0 hr) (by positivity)

theorem norm_lsPhaseDeriv_le (w : ℂ) {r R : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ R) :
    ‖lsPhaseDeriv w r‖ ≤ (2 * ‖w‖ + R * ‖w‖ ^ 2) * Real.exp (‖w‖ * R) := by
  have hR0 : 0 ≤ R := hr0.trans hr
  unfold lsPhaseDeriv
  rw [norm_mul]
  refine mul_le_mul ?_ (norm_exp_I_mul_le w hr0 hr) (norm_nonneg _) (by positivity)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simp
  · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr0, norm_pow]
    exact mul_le_mul_of_nonneg_right hr (by positivity)

/-- Taylor constant of the phase. -/
def lsTaylorConst (z : ℂ) (R : ℝ) : ℝ :=
  Real.exp (‖z‖ * R) * ((‖z‖ + 1) ^ 2 * R ^ 2 + 1 + R * (2 * ‖z‖ + 1))

theorem lsPhase_taylor (z w : ℂ) (r : ℝ) :
    lsPhase w r - lsPhase z r - (w - z) * lsPhaseDeriv z r =
      Complex.exp (Complex.I * z * r) *
        (w ^ 2 * (Complex.exp (Complex.I * (w - z) * r) - 1 - Complex.I * (w - z) * r) +
          (w - z) ^ 2 + Complex.I * r * (w - z) ^ 2 * (w + z)) := by
  unfold lsPhase lsPhaseDeriv
  have h : Complex.exp (Complex.I * w * r) =
      Complex.exp (Complex.I * z * r) * Complex.exp (Complex.I * (w - z) * r) := by
    rw [← Complex.exp_add]; ring_nf
  rw [h]; ring

theorem norm_lsPhase_taylor_le (z w : ℂ) {r R : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ R)
    (hw1 : ‖w - z‖ ≤ 1) (hwR : ‖w - z‖ * R ≤ 1) :
    ‖lsPhase w r - lsPhase z r - (w - z) * lsPhaseDeriv z r‖ ≤
      lsTaylorConst z R * ‖w - z‖ ^ 2 := by
  have hR0 : 0 ≤ R := hr0.trans hr
  rw [lsPhase_taylor]
  have hwn : ‖w‖ ≤ ‖z‖ + 1 := by
    have := norm_le_insert' w z
    linarith [norm_sub_rev w z]
  have hx : ‖Complex.I * (w - z) * (r : ℂ)‖ = ‖w - z‖ * r := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr0]
  have hx1 : ‖Complex.I * (w - z) * (r : ℂ)‖ ≤ 1 := by
    rw [hx]; exact (mul_le_mul_of_nonneg_left hr (norm_nonneg _)).trans hwR
  have hE := Complex.norm_exp_sub_one_sub_id_le hx1
  rw [hx] at hE
  set d := ‖w - z‖
  have hd0 : 0 ≤ d := norm_nonneg _
  have hT1 : ‖w ^ 2 * (Complex.exp (Complex.I * (w - z) * r) - 1 - Complex.I * (w - z) * r)‖
      ≤ (‖z‖ + 1) ^ 2 * R ^ 2 * d ^ 2 := by
    rw [norm_mul, norm_pow]
    have : (d * r) ^ 2 ≤ R ^ 2 * d ^ 2 := by
      rw [mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0 hr 2) (by positivity)
    calc ‖w‖ ^ 2 * ‖Complex.exp (Complex.I * (w - z) * r) - 1 - Complex.I * (w - z) * r‖
        ≤ (‖z‖ + 1) ^ 2 * (R ^ 2 * d ^ 2) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hwn 2) (hE.trans this)
            (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hT2 : ‖(w - z) ^ 2‖ = d ^ 2 := by rw [norm_pow]
  have hT3 : ‖Complex.I * r * (w - z) ^ 2 * (w + z)‖ ≤ R * (2 * ‖z‖ + 1) * d ^ 2 := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr0, norm_pow]
    have hwz : ‖w + z‖ ≤ 2 * ‖z‖ + 1 := (norm_add_le _ _).trans (by linarith)
    calc r * d ^ 2 * ‖w + z‖ ≤ R * d ^ 2 * (2 * ‖z‖ + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hr (by positivity)) hwz (norm_nonneg _)
            (by positivity)
      _ = _ := by ring
  rw [norm_mul]
  unfold lsTaylorConst
  calc _ ≤ Real.exp (‖z‖ * R) * ((‖z‖ + 1) ^ 2 * R ^ 2 * d ^ 2 + d ^ 2 +
        R * (2 * ‖z‖ + 1) * d ^ 2) := by
        refine mul_le_mul (norm_exp_I_mul_le z hr0 hr) ?_ (norm_nonneg _) (by positivity)
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add hT1 hT2.le)) hT3)
    _ = _ := by ring


/-! ### The kernel -/

/-- Restricted volume on `X`. -/
abbrev volX (X : Set R3) : Measure R3 := (volume : Measure R3).restrict X


theorem ae_mem_prod (hX : MeasurableSet X) :
    ∀ᵐ p ∂(volX X).prod (volX X), p.1 ∈ X ∧ p.2 ∈ X := by
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := volX X) (ν := volX X)).ae
    (ae_restrict_mem hX)
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := volX X) (ν := volX X)).ae
    (ae_restrict_mem hX)
  filter_upwards [h1, h2] with p a b using ⟨a, b⟩

theorem ae_norm_le_norm_LInfR3 (η : LInfR3 X) :
    ∀ᵐ y ∂volX X, ‖(η : R3 → ℂ) y‖ ≤ ‖η‖ := by
  have h := ae_le_eLpNormEssSup (f := (η : R3 → ℂ)) (μ := volX X)
  filter_upwards [h] with x hx
  have hfin : eLpNormEssSup (η : R3 → ℂ) (volX X) ≠ ⊤ := by
    have hm := (Lp.memLp η).eLpNorm_ne_top
    rwa [eLpNorm_exponent_top (Lp.aestronglyMeasurable η)] at hm
  have hη_eq : ‖η‖ = (eLpNormEssSup (η : R3 → ℂ) (volX X)).toReal := by
    rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable η)]
  rw [hη_eq]
  have h2 := ENNReal.toReal_mono hfin hx
  rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h2

theorem ae_prod_norm_le (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : LInfR3 X) :
    ∀ᵐ p ∂(volX X).prod (volX X), ‖p.1 - p.2‖ ≤ 2 * R ∧ ‖(η : R3 → ℂ) p.2‖ ≤ ‖η‖ := by
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := volX X) (ν := volX X)).ae
    (ae_norm_le_norm_LInfR3 η)
  filter_upwards [ae_mem_prod hX, h2] with p hp hη
  refine ⟨?_, hη⟩
  have h1 : ‖p.1‖ ≤ R := by simpa using hXsub hp.1
  have h2 : ‖p.2‖ ≤ R := by simpa using hXsub hp.2
  linarith [norm_sub_le p.1 p.2]

theorem memLp_green0_sub (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    MemLp (fun p : R3 × R3 => helmholtzGreen3D 0 (p.1 - p.2)) 2 ((volX X).prod (volX X)) := by
  have hg : AEStronglyMeasurable (fun p : R3 × R3 => helmholtzGreen3D 0 (p.1 - p.2))
      ((volX X).prod (volX X)) :=
    ((measurable_helmholtzGreen3D 0).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  rw [memLp_iff, ← ENNReal.rpow_lt_top_iff_of_pos two_pos, eLpNorm_two_rpow_eq hg,
    lintegral_prod _ (hg.aemeasurable.eNorm.pow_const _)]
  calc ∫⁻ x, ∫⁻ y, ‖helmholtzGreen3D 0 ((x, y).1 - (x, y).2)‖ₑ ^ (2 : ℝ) ∂volX X ∂volX X
      ≤ ∫⁻ _x, ENNReal.ofReal (R / (2 * Real.pi)) ∂volX X := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hX] with x hx
        simpa only [ENNReal.rpow_two] using
          lintegral_eNorm_sq_helmholtzGreen3D_sub_le 0 hX hR hXsub hx
    _ < ⊤ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (measure_lt_top_of_subset hXsub (measure_closedBall_lt_top).ne)

/-- Coulomb-dominated base kernel `G₀(x - y) η(y)`. -/
def coulombBase (η : LInfR3 X) (p : R3 × R3) : ℂ :=
  helmholtzGreen3D 0 (p.1 - p.2) * (η : R3 → ℂ) p.2

theorem aestronglyMeasurable_coulombBase (η : LInfR3 X) :
    AEStronglyMeasurable (coulombBase η) ((volX X).prod (volX X)) :=
  ((measurable_helmholtzGreen3D 0).comp
    (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
    ((Lp.aestronglyMeasurable η).comp_snd)

theorem memLp_coulombBase (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : LInfR3 X) :
    MemLp (coulombBase η) 2 ((volX X).prod (volX X)) := by
  refine (memLp_green0_sub hX hR hXsub).of_le_mul (c := ‖η‖)
    (aestronglyMeasurable_coulombBase η) ?_
  filter_upwards [ae_prod_norm_le hX hXsub η] with p hp
  rw [coulombBase, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hp.2 (norm_nonneg _)

/-- Kernel built from a radial factor `F`. -/
def radialKernelFun (F : ℝ → ℂ) (η : LInfR3 X) (p : R3 × R3) : ℂ :=
  F ‖p.1 - p.2‖ * coulombBase η p

theorem memLp_radialKernelFun (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : LInfR3 X) {F : ℝ → ℂ}
    (hF : Continuous F) {c : ℝ} (hc : ∀ r, 0 ≤ r → r ≤ 2 * R → ‖F r‖ ≤ c) :
    MemLp (radialKernelFun F η) 2 ((volX X).prod (volX X)) := by
  refine (memLp_coulombBase hX hR hXsub η).of_le_mul (c := c)
    (((hF.comp (continuous_fst.sub continuous_snd).norm).aestronglyMeasurable).mul
      (aestronglyMeasurable_coulombBase η)) ?_
  filter_upwards [ae_prod_norm_le hX hXsub η] with p hp
  rw [radialKernelFun, norm_mul]
  exact mul_le_mul_of_nonneg_right (hc _ (norm_nonneg _) hp.1) (norm_nonneg _)


section Kernel

variable (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
  (η : LInfR3 X)

/-- The base kernel as an element of `L²(X × X)`. -/
def coulombLp : Lp ℂ 2 ((volX X).prod (volX X)) :=
  (memLp_coulombBase hX hR hXsub η).toLp _

/-- The Lippmann–Schwinger kernel `w² e^{i w |x - y|} η(y) / (4 π |x - y|)` in `L²(X × X)`. -/
def lsKernel (w : ℂ) : Lp ℂ 2 ((volX X).prod (volX X)) :=
  (memLp_radialKernelFun hX hR hXsub η (continuous_lsPhase w)
    (fun _ h0 h1 => norm_lsPhase_le w h0 h1)).toLp _

/-- Its `w`-derivative kernel. -/
def lsKernelDeriv (w : ℂ) : Lp ℂ 2 ((volX X).prod (volX X)) :=
  (memLp_radialKernelFun hX hR hXsub η (continuous_lsPhaseDeriv w)
    (fun _ h0 h1 => norm_lsPhaseDeriv_le w h0 h1)).toLp _

include hX hR hXsub in
theorem norm_le_of_ae_eq_radial {f : Lp ℂ 2 ((volX X).prod (volX X))} {F : ℝ → ℂ}
    (hf : (f : R3 × R3 → ℂ) =ᵐ[(volX X).prod (volX X)] radialKernelFun F η) {c : ℝ}
    (hc : ∀ r, 0 ≤ r → r ≤ 2 * R → ‖F r‖ ≤ c) :
    ‖f‖ ≤ c * ‖coulombLp hX hR hXsub η‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hf, (memLp_coulombBase hX hR hXsub η).coeFn_toLp,
    ae_prod_norm_le hX hXsub η] with p hp hq hn
  rw [hp, coulombLp, hq, radialKernelFun, norm_mul]
  exact mul_le_mul_of_nonneg_right (hc _ (norm_nonneg _) hn.1) (norm_nonneg _)

theorem norm_lsKernel_le (w : ℂ) :
    ‖lsKernel hX hR hXsub η w‖ ≤
      ‖w‖ ^ 2 * Real.exp (‖w‖ * (2 * R)) * ‖coulombLp hX hR hXsub η‖ :=
  norm_le_of_ae_eq_radial hX hR hXsub η (MemLp.coeFn_toLp _)
    (fun _ h0 h1 => norm_lsPhase_le w h0 h1)

theorem lsKernel_zero : lsKernel hX hR hXsub η 0 = 0 := by
  rw [← norm_le_zero_iff]
  refine (norm_le_of_ae_eq_radial hX hR hXsub η (MemLp.coeFn_toLp _) (c := 0) ?_).trans
    (by simp)
  intro r _ _
  simp [lsPhase]

theorem norm_lsKernel_taylor_le (z w : ℂ) (hw1 : ‖w - z‖ ≤ 1) (hwR : ‖w - z‖ * (2 * R) ≤ 1) :
    ‖lsKernel hX hR hXsub η w - lsKernel hX hR hXsub η z -
        (w - z) • lsKernelDeriv hX hR hXsub η z‖ ≤
      lsTaylorConst z (2 * R) * ‖w - z‖ ^ 2 * ‖coulombLp hX hR hXsub η‖ := by
  refine norm_le_of_ae_eq_radial hX hR hXsub η
    (F := fun r => lsPhase w r - lsPhase z r - (w - z) * lsPhaseDeriv z r) ?_
    (fun r h0 h1 => norm_lsPhase_taylor_le z w h0 h1 hw1 hwR)
  filter_upwards [Lp.coeFn_sub (lsKernel hX hR hXsub η w - lsKernel hX hR hXsub η z)
      ((w - z) • lsKernelDeriv hX hR hXsub η z),
    Lp.coeFn_sub (lsKernel hX hR hXsub η w) (lsKernel hX hR hXsub η z),
    Lp.coeFn_smul (w - z) (lsKernelDeriv hX hR hXsub η z),
    (memLp_radialKernelFun hX hR hXsub η (continuous_lsPhase w)
      (fun _ h0 h1 => norm_lsPhase_le w h0 h1)).coeFn_toLp,
    (memLp_radialKernelFun hX hR hXsub η (continuous_lsPhase z)
      (fun _ h0 h1 => norm_lsPhase_le z h0 h1)).coeFn_toLp,
    (memLp_radialKernelFun hX hR hXsub η (continuous_lsPhaseDeriv z)
      (fun _ h0 h1 => norm_lsPhaseDeriv_le z h0 h1)).coeFn_toLp] with p h1 h2 h3 h4 h5 h6
  rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply, Pi.smul_apply, lsKernel, lsKernel, lsKernelDeriv,
    h4, h5, h6]
  simp only [radialKernelFun, smul_eq_mul]
  ring

theorem hasDerivAt_lsKernel (z : ℂ) :
    HasDerivAt (lsKernel hX hR hXsub η) (lsKernelDeriv hX hR hXsub η z) z := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set C := lsTaylorConst z (2 * R) * ‖coulombLp hX hR hXsub η‖
  have hC : 0 ≤ C := by
    unfold C lsTaylorConst
    have : 0 ≤ 2 * R := by linarith
    positivity
  have hcont : Continuous fun w : ℂ => ‖w - z‖ := (continuous_id.sub continuous_const).norm
  have hev : ∀ᶠ w in 𝓝 z, ‖w - z‖ < min 1 (min (1 / (2 * R)) (c / (C + 1))) := by
    have h0 : (0 : ℝ) < min 1 (min (1 / (2 * R)) (c / (C + 1))) :=
      lt_min one_pos (lt_min (by positivity) (by positivity))
    have := hcont.tendsto z
    simp only [sub_self, norm_zero] at this
    exact this (Iio_mem_nhds h0)
  filter_upwards [hev] with w hw
  have hw1 : ‖w - z‖ ≤ 1 := (hw.trans_le (min_le_left _ _)).le
  have hw2 : ‖w - z‖ < 1 / (2 * R) := hw.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hw3 : ‖w - z‖ < c / (C + 1) := hw.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hwR : ‖w - z‖ * (2 * R) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hw2; exact hw2.le
  have hb := norm_lsKernel_taylor_le hX hR hXsub η z w hw1 hwR
  have hd0 : 0 ≤ ‖w - z‖ := norm_nonneg _
  have hCd : C * ‖w - z‖ ≤ c := by
    rw [lt_div_iff₀ (by positivity)] at hw3
    nlinarith
  calc _ ≤ lsTaylorConst z (2 * R) * ‖w - z‖ ^ 2 * ‖coulombLp hX hR hXsub η‖ := hb
    _ = (C * ‖w - z‖) * ‖w - z‖ := by unfold C; ring
    _ ≤ c * ‖w - z‖ := mul_le_mul_of_nonneg_right hCd hd0

theorem differentiable_lsKernel : Differentiable ℂ (lsKernel hX hR hXsub η) :=
  fun z => (hasDerivAt_lsKernel hX hR hXsub η z).differentiableAt

end Kernel

end LSKernel


/-! ## Section 5: The Lippmann–Schwinger operator `V_w η` on `L²(X)` and its resonances -/

section Operator

variable (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
  (η : LInfR3 X)

/-- The radial kernel with phase `lsPhase w` is the Lippmann–Schwinger kernel
`w² G_{-i w}(x - y) η(y) = w² e^{i w |x - y|} η(y) / (4 π |x - y|)` of Z1. -/
theorem radialKernelFun_lsPhase_eq (w : ℂ) (p : R3 × R3) :
    radialKernelFun (lsPhase w) η p =
      w ^ 2 * dampedGreen3D (-Complex.I * w) (p.1 - p.2) * (η : R3 → ℂ) p.2 := by
  unfold radialKernelFun coulombBase lsPhase helmholtzGreen3D dampedGreen3D
  rw [show -(-Complex.I * w) * (‖p.1 - p.2‖ : ℂ) = Complex.I * w * (‖p.1 - p.2‖ : ℂ) by ring]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
  ring

/-- **The Lippmann–Schwinger operator** `V_w η = w² K_w (η ·)` on `L²(X)`, as the Hilbert–Schmidt
operator of `lsKernel`. -/
def lsOp (w : ℂ) : Lp ℂ 2 (volX X) →L[ℂ] Lp ℂ 2 (volX X) :=
  hsOp (lsKernel hX hR hXsub η w)

/-- `V_w η` acts by the Lippmann–Schwinger integral
`(V_w η f)(x) = ∫_X w² G_{-i w}(x - y) η(y) f(y) dy` for a.e. `x ∈ X`. -/
theorem lsOp_ae_eq (w : ℂ) (f : Lp ℂ 2 (volX X)) :
    ∀ᵐ x ∂volX X, lsOp hX hR hXsub η w f x =
      ∫ y, w ^ 2 * dampedGreen3D (-Complex.I * w) (x - y) * (η : R3 → ℂ) y * f y ∂volX X := by
  have hk : (lsKernel hX hR hXsub η w : R3 × R3 → ℂ) =ᵐ[(volX X).prod (volX X)]
      radialKernelFun (lsPhase w) η :=
    MemLp.coeFn_toLp _
  filter_upwards [hsApply_ae_eq (lsKernel hX hR hXsub η w) f,
    kernelApply_ae_congr_left hk (f : R3 → ℂ)] with x h1 h2
  rw [lsOp, hsOp_apply, h1, h2]
  unfold kernelApply
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [radialKernelFun_lsPhase_eq]

theorem isCompactOperator_lsOp (w : ℂ) : IsCompactOperator (lsOp hX hR hXsub η w) :=
  isCompactOperator_hsOp _

theorem lsOp_zero : lsOp hX hR hXsub η 0 = 0 := by
  rw [lsOp, lsKernel_zero, map_zero]

theorem norm_lsOp_le (w : ℂ) :
    ‖lsOp hX hR hXsub η w‖ ≤
      ‖w‖ ^ 2 * Real.exp (‖w‖ * (2 * R)) * ‖coulombLp hX hR hXsub η‖ :=
  (norm_hsOp_le _).trans (norm_lsKernel_le hX hR hXsub η w)

/-- `w ↦ V_w η` is entire as an operator-valued map. -/
theorem differentiable_lsOp : Differentiable ℂ (lsOp hX hR hXsub η) :=
  (hsOp (μ := volX X)).differentiable.comp (differentiable_lsKernel hX hR hXsub η)

/-- The **resonance set** `Σ(η) = {w ∈ ℂ | 1 - V_w η is not invertible}`. -/
def lsResonanceSet : Set ℂ := {w | ¬IsUnit (1 - lsOp hX hR hXsub η w)}

/-- **Fredholm dichotomy for `V_w η`:** `1 - V_w η` is invertible iff injective. -/
theorem isUnit_one_sub_lsOp_iff_injective (w : ℂ) :
    IsUnit (1 - lsOp hX hR hXsub η w) ↔ Function.Injective ⇑(1 - lsOp hX hR hXsub η w) :=
  isUnit_one_sub_iff_injective (isCompactOperator_lsOp hX hR hXsub η w)

/-- **Resonances are exactly the `w` with a nonzero resonance state** `u = V_w η u`. -/
theorem mem_lsResonanceSet_iff (w : ℂ) :
    w ∈ lsResonanceSet hX hR hXsub η ↔
      ∃ u : Lp ℂ 2 (volX X), u ≠ 0 ∧ lsOp hX hR hXsub η w u = u := by
  constructor
  · intro hw
    rcases isUnit_or_exists_fixed (isCompactOperator_lsOp hX hR hXsub η w) with h | h
    · exact absurd h hw
    · exact h
  · rintro ⟨u, hu0, hu⟩ hunit
    have hinj := (isUnit_one_sub_lsOp_iff_injective hX hR hXsub η w).mp hunit
    apply hu0
    apply hinj
    simp [hu]

/-- **Finite-dimensional resonance states** at every `w`. -/
theorem finiteDimensional_lsResonanceStates (w : ℂ) :
    FiniteDimensional ℂ
      (LinearMap.ker ((1 - lsOp hX hR hXsub η w : Lp ℂ 2 (volX X) →L[ℂ] Lp ℂ 2 (volX X)) :
        Lp ℂ 2 (volX X) →ₗ[ℂ] Lp ℂ 2 (volX X))) :=
  finiteDimensional_ker_one_sub (isCompactOperator_lsOp hX hR hXsub η w)

/-- **Small-frequency non-resonance:** `w ∉ Σ(η)` once `‖w‖² e^{2R‖w‖} ‖G₀ η‖_{L²} < 1`. -/
theorem not_mem_lsResonanceSet_of_small (w : ℂ)
    (hw : ‖w‖ ^ 2 * Real.exp (‖w‖ * (2 * R)) * ‖coulombLp hX hR hXsub η‖ < 1) :
    w ∉ lsResonanceSet hX hR hXsub η := fun h =>
  h (Units.oneSub _ ((norm_lsOp_le hX hR hXsub η w).trans_lt hw)).isUnit

/-- **Analytic Fredholm discreteness:** every `z ∈ ℂ` has a punctured neighbourhood free of
resonances. -/
theorem eventually_not_mem_lsResonanceSet (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, w ∉ lsResonanceSet hX hR hXsub η := by
  have h := analytic_fredholm (K := lsOp hX hR hXsub η) isOpen_univ isPreconnected_univ
    (differentiable_lsOp hX hR hXsub η).differentiableOn
    (fun w _ => isCompactOperator_lsOp hX hR hXsub η w) (mem_univ 0)
    (by rw [lsOp_zero, sub_zero]; exact isUnit_one) z (mem_univ z)
  filter_upwards [h] with w hw using fun h' => h' hw

/-- `Σ(η)` is closed. -/
theorem isClosed_lsResonanceSet : IsClosed (lsResonanceSet hX hR hXsub η) := by
  have hopen : IsOpen {w : ℂ | IsUnit (1 - lsOp hX hR hXsub η w)} :=
    Units.isOpen.preimage (continuous_const.sub (differentiable_lsOp hX hR hXsub η).continuous)
  exact hopen.isClosed_compl

/-- `Σ(η)` is discrete: its subspace topology is discrete. -/
theorem discreteTopology_lsResonanceSet : DiscreteTopology (lsResonanceSet hX hR hXsub η) := by
  rw [discreteTopology_subtype_iff]
  intro z _
  rw [Filter.inf_principal_eq_bot]
  exact eventually_not_mem_lsResonanceSet hX hR hXsub η z

/-- **Finitely many resonances in every disc.** -/
theorem finite_lsResonanceSet_inter_closedBall (r : ℝ) :
    (lsResonanceSet hX hR hXsub η ∩ Metric.closedBall 0 r).Finite := by
  have hc : IsCompact (lsResonanceSet hX hR hXsub η ∩ Metric.closedBall 0 r) :=
    (isCompact_closedBall 0 r).inter_left (isClosed_lsResonanceSet hX hR hXsub η)
  refine hc.finite ?_
  rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff]
  intro z hz
  rw [Filter.inf_principal_eq_bot]
  filter_upwards [eventually_not_mem_lsResonanceSet hX hR hXsub η z] with w hw hw'
  exact hw hw'.1

/-- **`Σ(η)` is countable.** -/
theorem countable_lsResonanceSet : (lsResonanceSet hX hR hXsub η).Countable := by
  have h : lsResonanceSet hX hR hXsub η =
      ⋃ n : ℕ, lsResonanceSet hX hR hXsub η ∩ Metric.closedBall 0 n := by
    ext w
    simp only [mem_iUnion, mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro hw
      obtain ⟨n, hn⟩ := exists_nat_ge ‖w‖
      exact ⟨n, hw, hn⟩
    · rintro ⟨_, hw, _⟩
      exact hw
  rw [h]
  exact countable_iUnion fun n => (finite_lsResonanceSet_inter_closedBall hX hR hXsub η n).countable

/-- `0 ∉ Σ(η)`. -/
theorem zero_not_mem_lsResonanceSet : (0 : ℂ) ∉ lsResonanceSet hX hR hXsub η := fun h =>
  h (by rw [lsOp_zero, sub_zero]; exact isUnit_one)

end Operator

end MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND
