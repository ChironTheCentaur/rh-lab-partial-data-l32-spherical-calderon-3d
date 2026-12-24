/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RealResonanceITEBridge3D
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Meromorphic Fredholm–Laurent resolvent and real-resonance contour recovery in 3D (AH13)

Proves the meromorphic analytic Fredholm theorem in operator norm using the finite-rank
splitting and adjugate matrix representation, lifts meromorphy from `L²(X)` to the `L^∞(X)`
complex-wavenumber Lippmann–Schwinger resolvent and far-field amplitude via `AH12`'s push-through
identity, derives explicit local Laurent pole bounds `‖(1 - V_z η)⁻¹‖ ≤ C / |z - z₀|^m`, and
constructs Cauchy-regularized contour recovery (noise amplification `≤ ρ^m δ`) plus detuned
real-resonance recovery.

1. **`AbstractMeromorphicFredholm`:**
   - `pushThrough_inverse_eq`.
   - `elemMat`, `matrix_eq_sum_elemMat`, `adjCLM`, `comp_adjCLM_eq_det`, `adjCLM_comp_eq_det`,
     `det_smul_inverse_eq_adjCLM`, `differentiable_adjCLM`.
   - `analytic_fredholm_meromorphic`.
2. **`MeromorphicLInfResolventAndFarField3D`:**
   - `exists_holomorphic_regularized_lsResolvent_3D`, `meromorphicAt_lsResolvent_3D`.
   - `exists_holomorphic_regularized_complexFarField_3D`, `meromorphicAt_complexFarField_3D`.
3. **`ExplicitLaurentResolventBoundAndContourRecovery3D`:**
   - `exists_laurent_resolvent_bound_3D`.
   - `cauchyRegularized`, `cauchy_regularized_farField_recovery_3D`,
     `exists_cauchy_regularized_farField_recovery_3D`, `norm_cauchy_regularized_sub_le`.
   - `real_resonance_detuned_recovery_3D`.
4. **`Capstone`:**
   - `fredholm_laurent_resonance_recovery_3D_capstone`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.FredholmLaurentResonanceRecovery3D

open MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace FourierTransform Laplacian

open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D (contrastExt)
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND
  (isUnit_one_sub_comp_of_isUnit)
open MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND
  (volX exists_starProjection_split differentiable_det analytic_fredholm)
open MathlibExt.Analysis.Scattering.ActiveNonResonantStabilityRecon3D
  (resolventNorm ballRadius ballMass noisy_dataOnly_active_ball massOf dataReconOf omegaOf)
open MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D (choiceT choiceT₀)
open MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D (openCube)
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN (dirDeriv)
open MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D (e3)
open MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D (farFieldData)
open MathlibExt.Analysis.Scattering.ForwardFieldGenericFrequencyL23DND (realResonanceSet)
open MathlibExt.Analysis.Scattering.RealResonanceITEBridge3D
  (lInfToL2X potZ differentiable_potZ mem_nonResonantSet_iff_not_mem_lsResonanceSet
    lsResolvent_LInf_eq_pushThrough eventually_mem_nonResonantSet_punctured
    ofReal_mem_nonResonantSet_iff)

local notation "Z1_lsOp" => ComplexWavenumberAnalyticityAndDispersion3DND.lsOp
local notation "Z1_lsResolvent" => ComplexWavenumberAnalyticityAndDispersion3DND.lsResolvent
local notation "Z1_nonResonantSet" => ComplexWavenumberAnalyticityAndDispersion3DND.nonResonantSet
local notation "Z1_complexFarField" => ComplexWavenumberAnalyticityAndDispersion3DND.complexFarField
local notation "Z1_complexPlaneWave" =>
  ComplexWavenumberAnalyticityAndDispersion3DND.complexPlaneWave
local notation "Z1_farPairing" => ComplexWavenumberAnalyticityAndDispersion3DND.farPairing
local notation "Z4_lsOp" => LippmannSchwingerFredholmResonances3DND.lsOp
local notation "Z4_lsResonanceSet" => LippmannSchwingerFredholmResonances3DND.lsResonanceSet

/-! ## Section 1: Abstract meromorphic analytic Fredholm theorem -/

private theorem analyticAt_pow_sub_smul_const {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (z₀ : ℂ) (m : ℕ) (v : E) :
    AnalyticAt ℂ (fun z : ℂ => (z - z₀) ^ m • v) z₀ :=
  have hlin : AnalyticAt ℂ (fun z : ℂ => z - z₀) z₀ :=
    analyticAt_id.sub analyticAt_const
  (hlin.pow m).smul analyticAt_const

private theorem meromorphicAt_of_eventually_pow_smul_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f G : ℂ → E} {z₀ : ℂ} {m : ℕ}
    (hGan : AnalyticAt ℂ G z₀)
    (hGeq : ∀ᶠ z in 𝓝[≠] z₀, (z - z₀) ^ m • f z = G z) :
    MeromorphicAt f z₀ := by
  refine ⟨m + 1, ?_⟩
  have hlin : AnalyticAt ℂ (fun z : ℂ => z - z₀) z₀ :=
    analyticAt_id.sub analyticAt_const
  refine (hlin.smul hGan).congr ?_
  filter_upwards [eventually_nhdsWithin_iff.mp hGeq] with z hz
  by_cases hzz : z = z₀
  · subst hzz; simp
  · rw [pow_succ', mul_smul, hz hzz]; rfl

section AbstractMeromorphicFredholm

/-- Banach push-through inverse formula (wrapper around `isUnit_one_sub_comp_of_isUnit`). -/
theorem pushThrough_inverse_eq {𝕜 E₁ E₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    (a : E₂ →L[𝕜] E₁) (b : E₁ →L[𝕜] E₂) (hba : IsUnit (1 - b.comp a)) :
    Ring.inverse (1 - a.comp b) =
      1 + a.comp ((Ring.inverse (1 - b.comp a)).comp b) :=
  (isUnit_one_sub_comp_of_isUnit a b hba).2

/-- Elementary matrix unit `E_{i,j}` over `ℂ`. -/
def elemMat {n : Type*} [DecidableEq n] (i j : n) : Matrix n n ℂ :=
  Matrix.of fun r c => if r = i ∧ c = j then 1 else 0

theorem matrix_eq_sum_elemMat {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    A = ∑ i, ∑ j, A i j • elemMat i j := by
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, elemMat, Matrix.of_apply]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single c]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ => by simp [hi.symm]
  · intro hr; exact absurd (Finset.mem_univ r) hr

section FiniteDimAdjugate

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M]

/-- Classical adjugate of a continuous linear endomorphism on a finite-dimensional complex normed
space, represented in `Module.finBasis ℂ M`. -/
def adjCLM (f : M →L[ℂ] M) : M →L[ℂ] M :=
  let b := Module.finBasis ℂ M
  LinearMap.toContinuousLinearMap
    (Matrix.toLin b b (Matrix.adjugate (LinearMap.toMatrix b b (f : M →ₗ[ℂ] M))))

/-- `f * adjCLM f = f.det • 1`. -/
theorem comp_adjCLM_eq_det (f : M →L[ℂ] M) : f * adjCLM f = f.det • 1 := by
  let b := Module.finBasis ℂ M
  apply ContinuousLinearMap.coe_injective
  apply (LinearMap.toMatrix b b).injective
  change LinearMap.toMatrix b b ((f : M →ₗ[ℂ] M).comp
      (Matrix.toLin b b (Matrix.adjugate (LinearMap.toMatrix b b (f : M →ₗ[ℂ] M))))) =
    LinearMap.toMatrix b b (f.det • (1 : M →ₗ[ℂ] M))
  rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_toLin, Matrix.mul_adjugate,
    map_smul, LinearMap.toMatrix_one, ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]

/-- `adjCLM f * f = f.det • 1`. -/
theorem adjCLM_comp_eq_det (f : M →L[ℂ] M) : adjCLM f * f = f.det • 1 := by
  let b := Module.finBasis ℂ M
  apply ContinuousLinearMap.coe_injective
  apply (LinearMap.toMatrix b b).injective
  change LinearMap.toMatrix b b
      ((Matrix.toLin b b (Matrix.adjugate (LinearMap.toMatrix b b (f : M →ₗ[ℂ] M)))).comp
        (f : M →ₗ[ℂ] M)) =
    LinearMap.toMatrix b b (f.det • (1 : M →ₗ[ℂ] M))
  rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_toLin, Matrix.adjugate_mul,
    map_smul, LinearMap.toMatrix_one, ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]

/-- Cramer's rule in operator form: if `f.det ≠ 0`, then `f` is a unit and
`f.det • Ring.inverse f = adjCLM f`. -/
theorem det_smul_inverse_eq_adjCLM {f : M →L[ℂ] M} (hdet : f.det ≠ 0) :
    IsUnit f ∧ f.det • Ring.inverse f = adjCLM f := by
  have hu : IsUnit f := by
    rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero]
    exact hdet
  refine ⟨hu, ?_⟩
  calc f.det • Ring.inverse f
      = (f.det • (1 : M →L[ℂ] M)) * Ring.inverse f := by rw [smul_mul_assoc, one_mul]
    _ = (adjCLM f * f) * Ring.inverse f := by rw [adjCLM_comp_eq_det]
    _ = adjCLM f * (f * Ring.inverse f) := mul_assoc _ _ _
    _ = adjCLM f * 1 := by rw [Ring.mul_inverse_cancel _ hu]
    _ = adjCLM f := mul_one _

/-- `f ↦ adjCLM f` is complex-differentiable everywhere on `M →L[ℂ] M`. -/
theorem differentiable_adjCLM : Differentiable ℂ (fun f : M →L[ℂ] M => adjCLM f) := by
  let b := Module.finBasis ℂ M
  let n := Module.finrank ℂ M
  have hentry : ∀ r c : Fin n, Differentiable ℂ
      (fun f : M →L[ℂ] M => LinearMap.toMatrix b b (f : M →ₗ[ℂ] M) r c) := by
    intro r c
    let L : (M →L[ℂ] M) →ₗ[ℂ] ℂ :=
      { toFun := fun f => LinearMap.toMatrix b b (f : M →ₗ[ℂ] M) r c
        map_add' := fun f g => by simp [LinearMap.toMatrix_apply]
        map_smul' := fun a f => by simp [LinearMap.toMatrix_apply] }
    exact (LinearMap.toContinuousLinearMap L).differentiable
  have hadj_entry : ∀ i j : Fin n, Differentiable ℂ
      (fun f : M →L[ℂ] M => Matrix.adjugate (LinearMap.toMatrix b b (f : M →ₗ[ℂ] M)) i j) := by
    intro i j
    have hrow : ∀ r c : Fin n, Differentiable ℂ
        (fun f : M →L[ℂ] M =>
          ((LinearMap.toMatrix b b (f : M →ₗ[ℂ] M)).updateRow j (Pi.single i 1)) r c) := by
      intro r c
      by_cases hr : r = j
      · subst hr
        simp only [Matrix.updateRow_self]
        exact differentiable_const _
      · simp only [Matrix.updateRow_ne hr]
        exact hentry r c
    have hprod : ∀ (σ : Equiv.Perm (Fin n)) (t : Finset (Fin n)),
        Differentiable ℂ (fun f : M →L[ℂ] M =>
          ∏ c ∈ t,
            ((LinearMap.toMatrix b b (f : M →ₗ[ℂ] M)).updateRow j (Pi.single i 1)) (σ c) c) := by
      intro σ t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        simp only [Finset.prod_insert ha]
        exact (hrow _ _).mul ih
    have hrepr :
        (fun f : M →L[ℂ] M => Matrix.adjugate (LinearMap.toMatrix b b (f : M →ₗ[ℂ] M)) i j) =
        fun f : M →L[ℂ] M => ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ c : Fin n,
              ((LinearMap.toMatrix b b (f : M →ₗ[ℂ] M)).updateRow j (Pi.single i 1)) (σ c) c := by
      funext f
      rw [Matrix.adjugate_apply, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
    rw [hrepr]
    intro f
    refine DifferentiableAt.fun_sum fun σ _ => ?_
    exact ((hprod σ Finset.univ) f).const_mul _
  have hrepr : (fun f : M →L[ℂ] M => adjCLM f) = fun f : M →L[ℂ] M =>
      ∑ i : Fin n, ∑ j : Fin n,
        Matrix.adjugate (LinearMap.toMatrix b b (f : M →ₗ[ℂ] M)) i j •
          LinearMap.toContinuousLinearMap (Matrix.toLin b b (elemMat i j)) := by
    funext f
    apply ContinuousLinearMap.coe_injective
    have hm := matrix_eq_sum_elemMat (Matrix.adjugate (LinearMap.toMatrix b b (f : M →ₗ[ℂ] M)))
    change Matrix.toLin b b (Matrix.adjugate (LinearMap.toMatrix b b (f : M →ₗ[ℂ] M))) = _
    conv_lhs => rw [hm]
    ext x
    change (Matrix.toLin b b (∑ i, ∑ j,
        Matrix.adjugate (LinearMap.toMatrix b b (f : M →ₗ[ℂ] M)) i j • elemMat i j)) x =
      (∑ i, ∑ j,
        Matrix.adjugate (LinearMap.toMatrix b b (f : M →ₗ[ℂ] M)) i j •
          LinearMap.toContinuousLinearMap (Matrix.toLin b b (elemMat i j))) x
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      sum_apply, smul_apply, LinearMap.coe_toContinuousLinearMap']
  rw [hrepr]
  intro f
  refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => ?_
  exact ((hadj_entry i j) f).smul_const _

end FiniteDimAdjugate

/-- **Meromorphic Analytic Fredholm Theorem:** for a compact-operator-valued holomorphic family
`K` on a preconnected open set `U ⊆ ℂ` with `1 - K z₁` invertible at some `z₁ ∈ U`, the inverse
`z ↦ (1 - K z)⁻¹` is meromorphic at every `z₀ ∈ U`, with a finite pole order `m` and analytic
regularized part `G` satisfying `(z - z₀)^m • (1 - K z)⁻¹ = G z` on a punctured neighbourhood. -/
theorem analytic_fredholm_meromorphic {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {K : ℂ → H →L[ℂ] H} {U : Set ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hK : DifferentiableOn ℂ K U)
    (hc : ∀ z ∈ U, IsCompactOperator (K z)) {z₁ : ℂ} (hz₁ : z₁ ∈ U)
    (h1 : IsUnit (1 - K z₁)) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    (∃ (m : ℕ) (G : ℂ → H →L[ℂ] H), AnalyticAt ℂ G z₀ ∧
      ∀ᶠ z in 𝓝[≠] z₀, (z - z₀) ^ m • Ring.inverse (1 - K z) = G z) ∧
    MeromorphicAt (fun z => Ring.inverse (1 - K z)) z₀ := by
  obtain ⟨M, hMfin, hM⟩ :=
    exists_starProjection_split (K z₀) (hc z₀ hz₀) (by norm_num : (0 : ℝ) < 1 / 2)
  have : FiniteDimensional ℂ M := hMfin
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
  set F : ℂ → M →L[ℂ] M := fun z => 1 - (C z).comp (A z)
  set D : ℂ → ℂ := fun z => (F z).det
  have hfac : ∀ z ∈ s, 1 - K z = (1 - R z) * (1 - (A z).comp (C z)) := by
    intro z hz
    have h1' : (A z).comp (C z) = B z * (P * K z) := by ext x; rfl
    rw [h1', mul_sub, mul_one, ← mul_assoc, hB z hz, one_mul]
    simp only [R, sub_mul, one_mul]; abel
  have hBdiff : DifferentiableOn ℂ B s := fun z hz =>
    (((differentiableAt_const _).sub
      ((differentiableAt_const _).mul ((hK z hz.1).differentiableAt (hU.mem_nhds hz.1)))).inverse
      (hunitR z hz)).differentiableWithinAt
  have hAdiff : DifferentiableOn ℂ A s := fun z hz =>
    ((hBdiff z hz).differentiableAt (hs.mem_nhds hz)).clm_comp
      (differentiableAt_const _) |>.differentiableWithinAt
  have hCdiff : DifferentiableOn ℂ C s := fun z hz =>
    ((differentiableAt_const _).clm_comp
      ((hK z hz.1).differentiableAt (hU.mem_nhds hz.1))).differentiableWithinAt
  have hFdiff : DifferentiableOn ℂ F s := fun z hz =>
    ((differentiableAt_const _).sub
      (((hCdiff z hz).differentiableAt (hs.mem_nhds hz)).clm_comp
        ((hAdiff z hz).differentiableAt (hs.mem_nhds hz)))).differentiableWithinAt
  have hDdiff : DifferentiableOn ℂ D s := fun z hz =>
    ((differentiable_det (M := M)).differentiableAt.comp z
      ((hFdiff z hz).differentiableAt (hs.mem_nhds hz))).differentiableWithinAt
  have hDan : AnalyticAt ℂ D z₀ := hDdiff.analyticAt (hs.mem_nhds hz₀s)
  have hunit_ev := analytic_fredholm hU hUc hK hc hz₁ h1 z₀ hz₀
  have hD_not_zero : ¬∀ᶠ z in 𝓝 z₀, D z = 0 := by
    intro hall
    have hboth : ∀ᶠ z in 𝓝[≠] z₀, False := by
      filter_upwards [nhdsWithin_le_nhds hall, nhdsWithin_le_nhds (hs.mem_nhds hz₀s), hunit_ev]
        with z hDz hzs hKz
      obtain ⟨uR, huR⟩ := hunitR z hzs
      have huAC : IsUnit (1 - (A z).comp (C z)) := by
        rw [hfac z hzs, ← huR, Units.isUnit_units_mul] at hKz
        exact hKz
      have huF : IsUnit (F z) := (isUnit_one_sub_comp_of_isUnit (C z) (A z) huAC).1
      rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_isUnit_det,
        isUnit_iff_ne_zero] at huF
      exact huF hDz
    exact (hboth.and (Eventually.of_forall fun _ => trivial)).exists.elim fun _ h => h.1
  obtain ⟨m, g, hg_an, hg_ne, hg_eq⟩ :=
    (AnalyticAt.exists_eventuallyEq_pow_smul_ne_zero_iff hDan).mpr hD_not_zero
  set N : ℂ → H →L[ℂ] H := fun z =>
    D z • B z + (A z).comp ((adjCLM (F z)).comp ((C z).comp (B z)))
  have hNdiff : DifferentiableOn ℂ N s := fun z hz => by
    have hDz := (hDdiff z hz).differentiableAt (hs.mem_nhds hz)
    have hBz := (hBdiff z hz).differentiableAt (hs.mem_nhds hz)
    have hAz := (hAdiff z hz).differentiableAt (hs.mem_nhds hz)
    have hCz := (hCdiff z hz).differentiableAt (hs.mem_nhds hz)
    have hFz := (hFdiff z hz).differentiableAt (hs.mem_nhds hz)
    have hadj := (differentiable_adjCLM (M := M)).differentiableAt.comp z hFz
    exact ((hDz.smul hBz).add
      (hAz.clm_comp (hadj.clm_comp (hCz.clm_comp hBz)))).differentiableWithinAt
  have hNan : AnalyticAt ℂ N z₀ := hNdiff.analyticAt (hs.mem_nhds hz₀s)
  set G : ℂ → H →L[ℂ] H := fun z => (g z)⁻¹ • N z
  have hGan : AnalyticAt ℂ G z₀ := (hg_an.inv hg_ne).smul hNan
  have hGeq : ∀ᶠ z in 𝓝[≠] z₀, (z - z₀) ^ m • Ring.inverse (1 - K z) = G z := by
    filter_upwards [nhdsWithin_le_nhds hg_eq,
      nhdsWithin_le_nhds (hg_an.continuousAt.eventually_ne hg_ne),
      nhdsWithin_le_nhds (hs.mem_nhds hz₀s), self_mem_nhdsWithin] with z hDz hgz hzs hne
    have hsub_ne : z - z₀ ≠ 0 := sub_ne_zero.mpr hne
    have hDne : D z ≠ 0 := by
      rw [hDz, smul_eq_mul]
      exact mul_ne_zero (pow_ne_zero m hsub_ne) hgz
    obtain ⟨huF, hadjF⟩ := det_smul_inverse_eq_adjCLM hDne
    obtain ⟨huAC, hinvAC⟩ := isUnit_one_sub_comp_of_isUnit (A z) (C z) huF
    obtain ⟨uR, huR⟩ := hunitR z hzs
    obtain ⟨uAC, huAC'⟩ := huAC
    have hinv_prod : Ring.inverse (1 - K z) = Ring.inverse (1 - (A z).comp (C z)) * B z := by
      have hmul : 1 - K z = (uR * uAC : (H →L[ℂ] H)ˣ) := by
        rw [hfac z hzs, ← huR, ← huAC', Units.val_mul]
      have hB_eq : B z = (uR⁻¹ : (H →L[ℂ] H)ˣ) := by
        change Ring.inverse (1 - R z) = _
        rw [← huR, Ring.inverse_unit]
      have hAC_eq : Ring.inverse (1 - (A z).comp (C z)) = (uAC⁻¹ : (H →L[ℂ] H)ˣ) := by
        rw [← huAC', Ring.inverse_unit]
      rw [hmul, Ring.inverse_unit, mul_inv_rev, Units.val_mul, hAC_eq, hB_eq]
    have hDN : D z • Ring.inverse (1 - K z) = N z := by
      rw [hinv_prod, hinvAC, add_mul, one_mul, smul_add]
      congr 1
      change D z • (((A z).comp ((Ring.inverse (F z)).comp (C z))).comp (B z)) =
        (A z).comp ((adjCLM (F z)).comp ((C z).comp (B z)))
      ext x
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.map_smul, ← hadjF]
      rfl
    have hmul_eq : g z • ((z - z₀) ^ m • Ring.inverse (1 - K z)) = N z := by
      rw [smul_smul, mul_comm, ← smul_eq_mul, ← hDz, hDN]
    dsimp only [G]
    rw [← hmul_eq, inv_smul_smul₀ hgz]
  exact ⟨⟨m, G, hGan, hGeq⟩, meromorphicAt_of_eventually_pow_smul_eq hGan hGeq⟩

end AbstractMeromorphicFredholm

/-! ## Section 2: Meromorphy of the `L^∞(X)` resolvent and complex far field in 3D -/

private theorem analyticAt_clm_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {T : ℂ → E →L[ℂ] F} {v : ℂ → E} {z₀ : ℂ}
    (hT : AnalyticAt ℂ T z₀) (hv : AnalyticAt ℂ v z₀) :
    AnalyticAt ℂ (fun z => T z (v z)) z₀ := by
  have hev : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ (fun w => T w (v w)) z :=
    (hT.eventually_analyticAt.and hv.eventually_analyticAt).mono fun _ h =>
      h.1.differentiableAt.clm_apply h.2.differentiableAt
  obtain ⟨U, hUsub, hUopen, hz₀U⟩ := _root_.eventually_nhds_iff.mp hev
  exact DifferentiableOn.analyticAt (fun z hz => (hUsub z hz).differentiableWithinAt)
    (hUopen.mem_nhds hz₀U)

private theorem analyticAt_clm_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {S : ℂ → F →L[ℂ] G} {T : ℂ → E →L[ℂ] F} {z₀ : ℂ}
    (hS : AnalyticAt ℂ S z₀) (hT : AnalyticAt ℂ T z₀) :
    AnalyticAt ℂ (fun z => (S z).comp (T z)) z₀ := by
  have hev : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ (fun w => (S w).comp (T w)) z :=
    (hS.eventually_analyticAt.and hT.eventually_analyticAt).mono fun _ h =>
      h.1.differentiableAt.clm_comp h.2.differentiableAt
  obtain ⟨U, hUsub, hUopen, hz₀U⟩ := _root_.eventually_nhds_iff.mp hev
  exact DifferentiableOn.analyticAt (fun z hz => (hUsub z hz).differentiableWithinAt)
    (hUopen.mem_nhds hz₀U)

section MeromorphicLInfResolventAndFarField3D

variable {R : ℝ} {X : Set R3} (hX : MeasurableSet X) (hR : 0 < R)
  (hXsub : X ⊆ closedBall (0 : R3) R)

/-- **Holomorphic regularization of the `L^∞(X)` resolvent** around any `z₀ ∈ ℂ` (including real
and complex Lippmann–Schwinger resonances). -/
theorem exists_holomorphic_regularized_lsResolvent_3D (η : LInfR3 X) (z₀ : ℂ) :
    ∃ (m : ℕ) (G : ℂ → LInfR3 X →L[ℂ] LInfR3 X),
      AnalyticAt ℂ G z₀ ∧
      ∀ᶠ z in 𝓝[≠] z₀,
        (z - z₀) ^ m • Z1_lsResolvent hX hR hXsub z (lInfToSupportedL2 hX hR hXsub η) = G z := by
  have hunit0 : IsUnit (1 - Z4_lsOp hX hR hXsub η 0) := by
    rw [LippmannSchwingerFredholmResonances3DND.lsOp_zero, sub_zero]
    exact isUnit_one
  obtain ⟨⟨m, G₂, hG₂an, hG₂eq⟩, _⟩ :=
    analytic_fredholm_meromorphic (K := Z4_lsOp hX hR hXsub η) isOpen_univ isPreconnected_univ
      (LippmannSchwingerFredholmResonances3DND.differentiable_lsOp hX hR hXsub η).differentiableOn
      (fun z _ => LippmannSchwingerFredholmResonances3DND.isCompactOperator_lsOp hX hR hXsub η z)
      (mem_univ (0 : ℂ)) hunit0 (mem_univ z₀)
  set G : ℂ → LInfR3 X →L[ℂ] LInfR3 X := fun z =>
    (z - z₀) ^ m • (1 : LInfR3 X →L[ℂ] LInfR3 X) +
      (potZ hX hR hXsub z η).comp ((G₂ z).comp (lInfToL2X hXsub))
  have hpot_an : AnalyticAt ℂ (fun z => potZ hX hR hXsub z η) z₀ :=
    (differentiable_potZ hX hR hXsub η).differentiableOn.analyticAt univ_mem
  have hterm1 : AnalyticAt ℂ (fun z => (z - z₀) ^ m • (1 : LInfR3 X →L[ℂ] LInfR3 X)) z₀ :=
    analyticAt_pow_sub_smul_const z₀ m (1 : LInfR3 X →L[ℂ] LInfR3 X)
  have hterm2 : AnalyticAt ℂ
      (fun z => (potZ hX hR hXsub z η).comp ((G₂ z).comp (lInfToL2X hXsub))) z₀ :=
    analyticAt_clm_comp hpot_an (analyticAt_clm_comp hG₂an analyticAt_const)
  refine ⟨m, G, hterm1.add hterm2, ?_⟩
  filter_upwards [hG₂eq,
    LippmannSchwingerFredholmResonances3DND.eventually_not_mem_lsResonanceSet hX hR hXsub η z₀]
    with z hGz hnr
  rw [lsResolvent_LInf_eq_pushThrough hX hR hXsub η hnr, smul_add]
  dsimp only [G]
  congr 1
  rw [← hGz]
  ext u
  simp [ContinuousLinearMap.comp_apply]

/-- **Global meromorphy of the `L^∞(X)` resolvent** at every `z₀ ∈ ℂ`. -/
theorem meromorphicAt_lsResolvent_3D (η : LInfR3 X) (z₀ : ℂ) :
    MeromorphicAt
      (fun z => Z1_lsResolvent hX hR hXsub z (lInfToSupportedL2 hX hR hXsub η)) z₀ := by
  obtain ⟨m, G, hGan, hGeq⟩ := exists_holomorphic_regularized_lsResolvent_3D hX hR hXsub η z₀
  exact meromorphicAt_of_eventually_pow_smul_eq hGan hGeq

/-- **Holomorphic regularization of the complex far-field amplitude** around any `z₀ ∈ ℂ`. -/
theorem exists_holomorphic_regularized_complexFarField_3D (η : LInfR3 X) (z₀ : ℂ) (ω θ : R3) :
    ∃ (m : ℕ) (H : ℂ → ℂ),
      AnalyticAt ℂ H z₀ ∧
      ∀ᶠ z in 𝓝[≠] z₀,
        (z - z₀) ^ m *
          Z1_complexFarField hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) z ω θ = H z := by
  obtain ⟨m, G, hGan, hGeq⟩ := exists_holomorphic_regularized_lsResolvent_3D hX hR hXsub η z₀
  set η₂ := lInfToSupportedL2 hX hR hXsub η
  set H : ℂ → ℂ := fun z =>
    (z ^ 2 / (4 * Real.pi)) *
      Z1_farPairing hX hXsub η₂ (Z1_complexPlaneWave hX hXsub z (-ω))
        (G z (Z1_complexPlaneWave hX hXsub z θ))
  have hpθ : AnalyticAt ℂ (fun z => Z1_complexPlaneWave hX hXsub z θ) z₀ :=
    (ComplexWavenumberAnalyticityAndDispersion3DND.differentiable_complexPlaneWave
      hX hXsub θ).differentiableOn.analyticAt univ_mem
  have hpω : AnalyticAt ℂ (fun z => Z1_complexPlaneWave hX hXsub z (-ω)) z₀ :=
    (ComplexWavenumberAnalyticityAndDispersion3DND.differentiable_complexPlaneWave
      hX hXsub (-ω)).differentiableOn.analyticAt univ_mem
  have hu : AnalyticAt ℂ (fun z => G z (Z1_complexPlaneWave hX hXsub z θ)) z₀ :=
    analyticAt_clm_apply hGan hpθ
  have hpair : AnalyticAt ℂ (fun z =>
      Z1_farPairing hX hXsub η₂ (Z1_complexPlaneWave hX hXsub z (-ω))
        (G z (Z1_complexPlaneWave hX hXsub z θ))) z₀ :=
    analyticAt_clm_apply (((Z1_farPairing hX hXsub η₂).analyticAt _).comp hpω) hu
  have hpref : AnalyticAt ℂ (fun z : ℂ => z ^ 2 / (4 * Real.pi)) z₀ :=
    ((differentiable_id.pow 2).div_const (4 * (Real.pi : ℂ))).differentiableOn.analyticAt
      univ_mem
  refine ⟨m, H, hpref.mul hpair, ?_⟩
  filter_upwards [hGeq] with z hGz
  dsimp only [H]
  unfold ComplexWavenumberAnalyticityAndDispersion3DND.complexFarField
  rw [← hGz]
  simp only [smul_apply, map_smul, smul_eq_mul]
  ring

/-- **Global meromorphy of the complex far-field amplitude** at every `z₀ ∈ ℂ`. -/
theorem meromorphicAt_complexFarField_3D (η : LInfR3 X) (z₀ : ℂ) (ω θ : R3) :
    MeromorphicAt
      (fun z => Z1_complexFarField hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) z ω θ) z₀ := by
  obtain ⟨m, H, hHan, hHeq⟩ :=
    exists_holomorphic_regularized_complexFarField_3D hX hR hXsub η z₀ ω θ
  exact meromorphicAt_of_eventually_pow_smul_eq hHan (by simpa only [smul_eq_mul] using hHeq)

end MeromorphicLInfResolventAndFarField3D

/-! ## Section 3: Explicit Laurent resolvent bounds and Cauchy-regularized contour recovery -/

section ExplicitLaurentResolventBoundAndContourRecovery3D

variable {R : ℝ} {X : Set R3} (hX : MeasurableSet X) (hR : 0 < R)
  (hXsub : X ⊆ closedBall (0 : R3) R)

/-- **Local Laurent pole bound for the `L^∞(X)` resolvent** around any `z₀ ∈ ℂ` (including real
resonances): `‖(1 - V_z η)⁻¹‖ ≤ C / ‖z - z₀‖^m` on a punctured disc `0 < ‖z - z₀‖ < r₀`. -/
theorem exists_laurent_resolvent_bound_3D (η : LInfR3 X) (z₀ : ℂ) :
    ∃ (m : ℕ) (C r₀ : ℝ), 0 < C ∧ 0 < r₀ ∧
      ∀ z : ℂ, 0 < ‖z - z₀‖ → ‖z - z₀‖ < r₀ →
        z ∈ Z1_nonResonantSet hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) ∧
        ‖Z1_lsResolvent hX hR hXsub z (lInfToSupportedL2 hX hR hXsub η)‖ ≤
          C / ‖z - z₀‖ ^ m := by
  obtain ⟨m, G, hGan, hGeq⟩ := exists_holomorphic_regularized_lsResolvent_3D hX hR hXsub η z₀
  let C : ℝ := ‖G z₀‖ + 1
  have hC : 0 < C := by positivity
  have hGbd : ∀ᶠ z in 𝓝 z₀, ‖G z‖ ≤ C := by
    filter_upwards [hGan.continuousAt.eventually (Metric.ball_mem_nhds (G z₀) zero_lt_one)]
      with z hz
    rw [dist_eq_norm] at hz
    have htri : ‖G z‖ ≤ ‖G z - G z₀‖ + ‖G z₀‖ := by
      calc ‖G z‖ = ‖(G z - G z₀) + G z₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖G z - G z₀‖ + ‖G z₀‖ := norm_add_le _ _
    dsimp only [C]; linarith
  have hev : ∀ᶠ z in 𝓝[≠] z₀,
      z ∈ Z1_nonResonantSet hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) ∧
      (z - z₀) ^ m • Z1_lsResolvent hX hR hXsub z (lInfToSupportedL2 hX hR hXsub η) = G z ∧
      ‖G z‖ ≤ C :=
    (eventually_mem_nonResonantSet_punctured hX hR hXsub η z₀).and
      (hGeq.and (nhdsWithin_le_nhds hGbd))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r₀, hr₀, hball⟩ := hev
  refine ⟨m, C, r₀, hC, hr₀, fun z hpos hlt => ?_⟩
  have hdist : dist z z₀ < r₀ := by rwa [Complex.dist_eq]
  have hne : z ≠ z₀ := fun heq => by rw [heq, sub_self, norm_zero] at hpos; exact lt_irrefl 0 hpos
  obtain ⟨hnr, heq, hbd⟩ := hball hdist hne
  refine ⟨hnr, ?_⟩
  have hpow : 0 < ‖z - z₀‖ ^ m := pow_pos hpos m
  rw [le_div_iff₀' hpow]
  calc ‖z - z₀‖ ^ m * ‖Z1_lsResolvent hX hR hXsub z (lInfToSupportedL2 hX hR hXsub η)‖
      = ‖(z - z₀) ^ m • Z1_lsResolvent hX hR hXsub z (lInfToSupportedL2 hX hR hXsub η)‖ := by
        rw [norm_smul, norm_pow]
    _ = ‖G z‖ := by rw [heq]
    _ ≤ C := hbd

/-- **Cauchy-regularized contour functional** recovering the value of `H(z) = (z - z₀)^m A(z)` at
a (possibly resonant) center `z₀` from values of `A` on the circle `|ζ - z₀| = ρ`. -/
def cauchyRegularized (z₀ : ℂ) (ρ : ℝ) (m : ℕ) (f : ℂ → ℂ) : ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    ∮ ζ in C(z₀, ρ), (ζ - z₀)⁻¹ * ((ζ - z₀) ^ m * f ζ)

/-- Exact Cauchy recovery of the regularized complex far-field amplitude at `z₀`. -/
theorem cauchy_regularized_farField_recovery_3D (η : LInfR3 X) (z₀ : ℂ) (ω θ : R3)
    {m : ℕ} {H : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hH : DiffContOnCl ℂ H (ball z₀ ρ))
    (heq : ∀ ζ ∈ sphere z₀ ρ,
      (ζ - z₀) ^ m * Z1_complexFarField hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) ζ ω θ =
        H ζ) :
    cauchyRegularized z₀ ρ m
      (fun ζ => Z1_complexFarField hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) ζ ω θ) =
      H z₀ := by
  unfold cauchyRegularized
  have hcongr : (∮ ζ in C(z₀, ρ),
      (ζ - z₀)⁻¹ * ((ζ - z₀) ^ m *
        Z1_complexFarField hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) ζ ω θ)) =
      ∮ ζ in C(z₀, ρ), (ζ - z₀)⁻¹ • H ζ := by
    refine circleIntegral.integral_congr hρ.le fun ζ hζ => ?_
    simp only [smul_eq_mul, heq ζ hζ]
  rw [hcongr, hH.circleIntegral_sub_inv_smul (Metric.mem_ball_self hρ), smul_eq_mul]
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [← mul_assoc, inv_mul_cancel₀ h2pi, one_mul]

/-- **Existence of Cauchy-regularized contour recovery at every `z₀ ∈ ℂ`** (including real
resonances) on all sufficiently small circles `0 < ρ < ρ₀`. -/
theorem exists_cauchy_regularized_farField_recovery_3D (η : LInfR3 X) (z₀ : ℂ) (ω θ : R3) :
    ∃ (m : ℕ) (H : ℂ → ℂ) (ρ₀ : ℝ), 0 < ρ₀ ∧ AnalyticAt ℂ H z₀ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
        (∀ ζ ∈ sphere z₀ ρ,
          (ζ - z₀) ^ m *
            Z1_complexFarField hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) ζ ω θ = H ζ) ∧
        cauchyRegularized z₀ ρ m
          (fun ζ => Z1_complexFarField hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) ζ ω θ) =
          H z₀ := by
  obtain ⟨m, H, hHan, hHeq⟩ :=
    exists_holomorphic_regularized_complexFarField_3D hX hR hXsub η z₀ ω θ
  have hdiff_ev : ∀ᶠ z in 𝓝[≠] z₀, DifferentiableAt ℂ H z :=
    nhdsWithin_le_nhds
      (hHan.eventually_analyticAt.mono fun _ h => h.differentiableAt)
  have hev : ∀ᶠ z in 𝓝[≠] z₀,
      DifferentiableAt ℂ H z ∧
      (z - z₀) ^ m * Z1_complexFarField hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) z ω θ =
        H z :=
    hdiff_ev.and hHeq
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ρ₀, hρ₀, hball⟩ := hev
  refine ⟨m, H, ρ₀, hρ₀, hHan, fun ρ hρ hρlt => ?_⟩
  have hdiff : DiffContOnCl ℂ H (ball z₀ ρ) := by
    refine DifferentiableOn.diffContOnCl (s := ball z₀ ρ) fun z hz => ?_
    rw [closure_ball z₀ hρ.ne', mem_closedBall] at hz
    by_cases hzz : z = z₀
    · subst hzz; exact hHan.differentiableAt.differentiableWithinAt
    · exact (hball (hz.trans_lt hρlt) hzz).1.differentiableWithinAt
  have hsphere : ∀ ζ ∈ sphere z₀ ρ,
      (ζ - z₀) ^ m * Z1_complexFarField hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) ζ ω θ =
        H ζ := fun ζ hζ => by
    have hd : dist ζ z₀ = ρ := mem_sphere.mp hζ
    have hne : ζ ≠ z₀ := fun heq => by rw [heq, dist_self] at hd; linarith
    exact (hball (hd.trans_lt hρlt) hne).2
  exact ⟨hsphere, cauchy_regularized_farField_recovery_3D hX hR hXsub η z₀ ω θ hρ hdiff hsphere⟩

/-- **Noise stability of Cauchy-regularized contour recovery:** if `‖A₁ ζ - A₂ ζ‖ ≤ δ` on the
circle `|ζ - z₀| = ρ`, then the regularized values differ by at most `ρ^m δ`. -/
theorem norm_cauchy_regularized_sub_le (z₀ : ℂ) {ρ δ : ℝ} (hρ : 0 < ρ) (_ : 0 ≤ δ) (m : ℕ)
    {A₁ A₂ : ℂ → ℂ}
    (h1 : CircleIntegrable (fun ζ => (ζ - z₀)⁻¹ * ((ζ - z₀) ^ m * A₁ ζ)) z₀ ρ)
    (h2 : CircleIntegrable (fun ζ => (ζ - z₀)⁻¹ * ((ζ - z₀) ^ m * A₂ ζ)) z₀ ρ)
    (hbd : ∀ ζ ∈ sphere z₀ ρ, ‖A₁ ζ - A₂ ζ‖ ≤ δ) :
    ‖cauchyRegularized z₀ ρ m A₁ - cauchyRegularized z₀ ρ m A₂‖ ≤ ρ ^ m * δ := by
  unfold cauchyRegularized
  rw [← mul_sub, ← circleIntegral.integral_sub h1 h2, ← smul_eq_mul]
  have hbound : ∀ ζ ∈ sphere z₀ ρ,
      ‖(ζ - z₀)⁻¹ * ((ζ - z₀) ^ m * A₁ ζ) - (ζ - z₀)⁻¹ * ((ζ - z₀) ^ m * A₂ ζ)‖ ≤
        ρ⁻¹ * (ρ ^ m * δ) := by
    intro ζ hζ
    have hnorm : ‖ζ - z₀‖ = ρ := by simpa [mem_sphere, Complex.dist_eq] using hζ
    have hsub : (ζ - z₀)⁻¹ * ((ζ - z₀) ^ m * A₁ ζ) - (ζ - z₀)⁻¹ * ((ζ - z₀) ^ m * A₂ ζ) =
        (ζ - z₀)⁻¹ * ((ζ - z₀) ^ m * (A₁ ζ - A₂ ζ)) := by ring
    rw [hsub, norm_mul, norm_inv, norm_mul, norm_pow, hnorm]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hbd ζ hζ) (pow_nonneg hρ.le m)) (inv_nonneg.mpr hρ.le)
  calc ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∮ ζ in C(z₀, ρ),
            ((ζ - z₀)⁻¹ * ((ζ - z₀) ^ m * A₁ ζ) - (ζ - z₀)⁻¹ * ((ζ - z₀) ^ m * A₂ ζ))‖
      ≤ ρ * (ρ⁻¹ * (ρ ^ m * δ)) :=
        circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hρ.le hbound
    _ = ρ ^ m * δ := by field_simp [hρ.ne']

/-- **Detuned real-resonance recovery with explicit Laurent resolvent bound:** near any real
`k₀ ≥ 0` (including a real resonance!) and within any `ε > 0`, there exist a Laurent pole order
`m`, constants `C, r₀ > 0`, and a detuned real frequency `k ∈ (k₀, k₀ + ε)` with `k > 0`,
`k ∉ realResonanceSet`, `‖(1 - V_k η₀)⁻¹‖ ≤ C / |k - k₀|^m`, and uniform
`noisy_dataOnly_active_ball`
reconstruction around `η₀` at `k`. -/
theorem real_resonance_detuned_recovery_3D (η₀ : LInfR3 X) {k₀ ε : ℝ} (hk₀ : 0 ≤ k₀) (hε : 0 < ε)
    (ξ₀ : R3) {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (h10 : 10 * R < a)
    {Cχ : ℝ} (hCχ : 0 ≤ Cχ) (hΔ : ∀ y, ‖Δ χ y‖ ≤ Cχ) (hD : ∀ j y, ‖dirDeriv e3 j χ y‖ ≤ Cχ) :
    ∃ (m : ℕ) (C r₀ k : ℝ), 0 < C ∧ 0 < r₀ ∧ 0 < k ∧ k ∈ Ioo k₀ (k₀ + ε) ∧
      k ∉ realResonanceSet hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀) ∧
      ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀)‖ ≤ C / |k - k₀| ^ m ∧
      (Tendsto (omegaOf k a R hR (ballMass k hX hR hXsub η₀) (2 * resolventNorm k hX hR hXsub η₀)
          X L r Cχ ξ₀) (𝓝[>] 0) (𝓝 0) ∧
        ∀ η : LInfR3 X, ‖η - η₀‖ ≤ ballRadius k hX hR hXsub η₀ →
          ∀ A : R3 → R3 → ℂ, Measurable (Function.uncurry A) → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
            choiceT₀ k L (massOf k R (ballMass k hX hR hXsub η₀)
              (2 * resolventNorm k hX hR hXsub η₀)) ≤ choiceT δ →
            (∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 →
              ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ) →
            ∃ hs : 0 < choiceT δ,
              ‖dataReconOf k a R hR (ballMass k hX hR hXsub η₀)
                  (2 * resolventNorm k hX hR hXsub η₀) X hL χ ξ₀ hs A -
                  𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
                omegaOf k a R hR (ballMass k hX hR hXsub η₀)
                  (2 * resolventNorm k hX hR hXsub η₀) X L r Cχ ξ₀ δ) := by
  obtain ⟨m, C, r₀, hC, hr₀, hbd⟩ :=
    exists_laurent_resolvent_bound_3D hX hR hXsub η₀ (k₀ : ℂ)
  let t : ℝ := min ε r₀ / 2
  have ht_pos : 0 < t := by positivity
  have ht_lt_ε : t < ε := by
    have : min ε r₀ ≤ ε := min_le_left _ _
    dsimp only [t]; linarith
  have ht_lt_r₀ : t < r₀ := by
    have : min ε r₀ ≤ r₀ := min_le_right _ _
    dsimp only [t]; linarith
  let k : ℝ := k₀ + t
  have hnorm_eq : ‖(k : ℂ) - (k₀ : ℂ)‖ = |k - k₀| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have habs_eq : |k - k₀| = t := by
    rw [show k - k₀ = t by dsimp only [k]; ring, abs_of_pos ht_pos]
  obtain ⟨hnr, hres_bd⟩ := hbd (k : ℂ) (by rw [hnorm_eq, habs_eq]; exact ht_pos)
    (by rw [hnorm_eq, habs_eq]; exact ht_lt_r₀)
  have hres : k ∉ realResonanceSet hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀) :=
    (ofReal_mem_nonResonantSet_iff hX hR hXsub η₀ k).mp hnr
  have hres_eq : lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀) =
      Z1_lsResolvent hX hR hXsub (k : ℂ) (lInfToSupportedL2 hX hR hXsub η₀) := by
    unfold lsResolvent ComplexWavenumberAnalyticityAndDispersion3DND.lsResolvent
    rw [ComplexWavenumberAnalyticityAndDispersion3DND.lsOp_ofReal]
  have hk_pos : 0 < k := by dsimp only [k]; linarith
  refine ⟨m, C, r₀, k, hC, hr₀, hk_pos,
    ⟨by dsimp only [k]; linarith, by dsimp only [k]; linarith⟩, hres, ?_, ?_⟩
  · rw [hres_eq, ← hnorm_eq]; exact hres_bd
  · exact noisy_dataOnly_active_ball hk_pos hX hR hXsub η₀ hres ξ₀ hL hRL hr hrL hχ hχc hχs hχa
      h10 hCχ hΔ hD

end ExplicitLaurentResolventBoundAndContourRecovery3D

/-! ## Section 4: Capstone -/

section Capstone

/-- **AH13 Capstone:** bundles (1) global meromorphy of the 3D `L^∞(X)` resolvent and complex
far-field amplitude, (2) local Laurent pole bounds `‖(1 - V_z η)⁻¹‖ ≤ C / ‖z - z₀‖^m`,
(3) Cauchy-regularized contour recovery at every `z₀ ∈ ℂ` with noise amplification `≤ ρ^m δ`,
and (4) detuned non-resonant real frequencies with explicit Laurent resolvent bounds near any
real `k₀ ≥ 0` (including real resonances). -/
theorem fredholm_laurent_resonance_recovery_3D_capstone :
    (∀ {R : ℝ} {X : Set R3} (hX : MeasurableSet X) (hR : 0 < R)
      (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (z₀ : ℂ) (ω θ : R3),
      MeromorphicAt
        (fun z => Z1_lsResolvent hX hR hXsub z (lInfToSupportedL2 hX hR hXsub η)) z₀ ∧
      MeromorphicAt
        (fun z => Z1_complexFarField hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) z ω θ) z₀) ∧
    (∀ {R : ℝ} {X : Set R3} (hX : MeasurableSet X) (hR : 0 < R)
      (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (z₀ : ℂ),
      ∃ (m : ℕ) (C r₀ : ℝ), 0 < C ∧ 0 < r₀ ∧
        ∀ z : ℂ, 0 < ‖z - z₀‖ → ‖z - z₀‖ < r₀ →
          z ∈ Z1_nonResonantSet hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) ∧
          ‖Z1_lsResolvent hX hR hXsub z (lInfToSupportedL2 hX hR hXsub η)‖ ≤
            C / ‖z - z₀‖ ^ m) ∧
    ((∀ {R : ℝ} {X : Set R3} (hX : MeasurableSet X) (hR : 0 < R)
        (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (z₀ : ℂ) (ω θ : R3),
        ∃ (m : ℕ) (H : ℂ → ℂ) (ρ₀ : ℝ), 0 < ρ₀ ∧ AnalyticAt ℂ H z₀ ∧
          ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
            (∀ ζ ∈ sphere z₀ ρ,
              (ζ - z₀) ^ m *
                Z1_complexFarField hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) ζ ω θ = H ζ) ∧
            cauchyRegularized z₀ ρ m
              (fun ζ => Z1_complexFarField hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) ζ ω θ) =
              H z₀) ∧
      ∀ (z₀ : ℂ) {ρ δ : ℝ}, 0 < ρ → 0 ≤ δ → ∀ (m : ℕ) {A₁ A₂ : ℂ → ℂ},
        CircleIntegrable (fun ζ => (ζ - z₀)⁻¹ * ((ζ - z₀) ^ m * A₁ ζ)) z₀ ρ →
        CircleIntegrable (fun ζ => (ζ - z₀)⁻¹ * ((ζ - z₀) ^ m * A₂ ζ)) z₀ ρ →
        (∀ ζ ∈ sphere z₀ ρ, ‖A₁ ζ - A₂ ζ‖ ≤ δ) →
        ‖cauchyRegularized z₀ ρ m A₁ - cauchyRegularized z₀ ρ m A₂‖ ≤ ρ ^ m * δ) ∧
    (∀ {R : ℝ} {X : Set R3} (hX : MeasurableSet X) (hR : 0 < R)
      (hXsub : X ⊆ closedBall (0 : R3) R) (η₀ : LInfR3 X) {k₀ ε : ℝ}, 0 ≤ k₀ → 0 < ε →
      ∃ (m : ℕ) (C r₀ k : ℝ), 0 < C ∧ 0 < r₀ ∧ 0 < k ∧ k ∈ Ioo k₀ (k₀ + ε) ∧
        k ∉ realResonanceSet hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀) ∧
        ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀)‖ ≤ C / |k - k₀| ^ m) :=
  ⟨fun hX hR hXsub η z₀ ω θ =>
     ⟨meromorphicAt_lsResolvent_3D hX hR hXsub η z₀,
      meromorphicAt_complexFarField_3D hX hR hXsub η z₀ ω θ⟩,
   fun hX hR hXsub η z₀ => exists_laurent_resolvent_bound_3D hX hR hXsub η z₀,
   ⟨fun hX hR hXsub η z₀ ω θ =>
      exists_cauchy_regularized_farField_recovery_3D hX hR hXsub η z₀ ω θ,
    fun z₀ _ _ hρ hδ m _ _ h1 h2 hbd =>
      norm_cauchy_regularized_sub_le z₀ hρ hδ m h1 h2 hbd⟩,
   fun hX hR hXsub η₀ k₀ ε hk₀ hε => by
     obtain ⟨m, C, r₀, _, _, hbd⟩ := exists_laurent_resolvent_bound_3D hX hR hXsub η₀ (k₀ : ℂ)
     let t : ℝ := min ε r₀ / 2
     have ht_pos : 0 < t := by positivity
     have ht_ε : t < ε := by have := min_le_left ε r₀; dsimp only [t]; linarith
     have ht_r : t < r₀ := by have := min_le_right ε r₀; dsimp only [t]; linarith
     let k : ℝ := k₀ + t
     have hn : ‖(k : ℂ) - (k₀ : ℂ)‖ = |k - k₀| := by
       rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
     have ha : |k - k₀| = t := by
       rw [show k - k₀ = t by dsimp only [k]; ring, abs_of_pos ht_pos]
     obtain ⟨hnr, hrb⟩ := hbd (k : ℂ) (by rw [hn, ha]; exact ht_pos) (by rw [hn, ha]; exact ht_r)
     refine ⟨m, C, r₀, k, by assumption, by assumption, by dsimp only [k]; linarith,
       ⟨by dsimp only [k]; linarith, by dsimp only [k]; linarith⟩,
       (ofReal_mem_nonResonantSet_iff hX hR hXsub η₀ k).mp hnr, ?_⟩
     have heq : lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₀) =
         Z1_lsResolvent hX hR hXsub (k : ℂ) (lInfToSupportedL2 hX hR hXsub η₀) := by
       unfold lsResolvent ComplexWavenumberAnalyticityAndDispersion3DND.lsResolvent
       rw [ComplexWavenumberAnalyticityAndDispersion3DND.lsOp_ofReal]
     rw [heq, ← hn]; exact hrb⟩

end Capstone

end MathlibExt.Analysis.Scattering.FredholmLaurentResonanceRecovery3D
