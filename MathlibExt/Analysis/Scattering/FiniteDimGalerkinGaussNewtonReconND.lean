/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.IsUniformGroup.Constructions
public import MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND

/-!
# 100% Finite-Dimensional Projected Galerkin–Neumann Gauss–Newton Tomography (`∀ d ≥ 3`)

Track A Central Spine **Step 21**: eliminates **both** infinite-dimensional Stage-2 updates **and**
abstract `Ring.inverse` operator inversion from the two-stage closed-form nonlinear diffraction
tomography solver (`∀ d ≥ 3`), replacing Stage 2 with a **100% finite-dimensional projected
Galerkin Gauss–Newton iteration** on the explicit lattice Fourier subspace
`V_K := span { P_X(1_{Q_L} e^{2πi ⟨m/L, ·⟩}) | m ∈ [-K, K]^d } ⊂ SupportedL2 X hX`
(`dim V_K ≤ (2 K + 1)^d`), inverted via a **finite `N`-term polynomial matrix Neumann solver**
(ZERO `Ring.inverse`, ZERO continuous integrals, ZERO measurability hypotheses on Stage 1!).

## Main Results

1. **Abstract Finite-Rank Projected Galerkin–Neumann Gauss–Newton (`Section 1`,
   ZERO `Ring.inverse`):**
   - `galerkinPerturbOp`, `galerkinJacobianPolySolver`: finite `N`-term polynomial Galerkin Jacobian
     solver `T_N(η) := (∑_{r < N} A_P(η)^r ∘ P) ∘ K`, mapping strictly into `ran(P)` with
     `‖T_N(η)‖ ≤ ‖K‖ / (1 - β)` and exact algebraic telescoping
     `T_N(η) (DΦ(η) (P x)) = P x - A_P(η)^N (P x)`.
   - `galerkinGaussNewtonStep`, `galerkinGaussNewtonIter`: projected iterates satisfying
     `P (η_n) = η_n` for every `n : ℕ`.
   - `galerkinGaussNewtonStep_sub_exact_eq` & `norm_galerkinGaussNewtonStep_sub_le`: exact 5-term
     residual decomposition and one-step bound
     `‖GN_{P,N}(ϕ, η) - η_*‖ ≤ β^N ‖η - η_*‖ + Q ‖η - η_*‖² + (1 + L_inv M_D) ε_P + L_inv δ`.
   - `exists_galerkinGaussNewton_basin_radius` & `exists_galerkinGaussNewton_warmStart_refinement`:
     basin invariance and geometric contraction to the optimal linear + Galerkin floor
     `‖η_n - η_*‖ ≤ (1/2)^n ρ₀ + 2 (1 + 2 κ M_D) ε_P + 4 κ δ_gn` for EVERY polynomial order `N ≥ 1`.
2. **Concrete Finite-Dimensional Lattice Fourier Subspace `V_K ⊂ SupportedL2 X hX` (`Section 2`):**
   - `boxPlaneWaveL2ND`, `fullyDiscreteSynthL2ND_eq_sum_boxPlaneWaveL2ND`,
     `galerkinLatticeSubspaceND`, `finrank_galerkinLatticeSubspaceND_le` (`finrank ≤ (2K+1)^d`),
     `galerkinLatticeProjND := V_K.starProjection` (`P_K² = P_K`, `‖P_K‖ ≤ 1`).
   - `projectToSupportedL2_fullyDiscreteSynthL2ND_mem`: Stage 1's fully discrete finite-sum output
     lives **automatically** inside `V_{K₂}` for every `K₁ ≤ K₂`.
   - `norm_sub_galerkinLatticeProjND_le`: sharp dimension-free periodic `H^α(Q_L)`
     best-approximation bound `‖η_* - P_K η_*‖ ≤ L^α S_H / (K + 1)^α` for ALL `K : ℕ` and `d ≥ 1`.
3. **End-to-End 100% Finite-Dimensional, Integral-Free, `Ring.inverse`-Free Tomography
   (`Section 3`):**
   - `twoStageFiniteDimGalerkinReconND` & `twoStage_finiteDimGalerkin_diffraction_tomography_ND`:
     for every `d ≥ 3`, polylogarithmic Stage-1 sample complexity, strict invariance in `V_{K₂}`,
     geometric contraction, and `O(log(1 / floor))` finite-dimensional iteration complexity.
   - `galerkinNoiseBalancedOrderND` & `twoStage_finiteDimGalerkin_optimal_linear_floor_ND`:
     balancing `K₂ = O(δ_gn^{-1/α})` achieves the **pure optimal linear noise floor `≤ 10 κ δ_gn`**
     in `⌈log₂(ρ₀ / (2 κ δ_gn))⌉` finite-dimensional polynomial Galerkin steps!
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND

open Filter Topology Metric Set MeasureTheory FourierTransform
open scoped ENNReal NNReal RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND
open MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND
open MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND
open MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND
open MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND
open MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND

/-!
## Section 1: Abstract Finite-Rank Projected Galerkin–Neumann Gauss–Newton (ZERO `Ring.inverse`)
-/

section AbstractGalerkinGaussNewton

variable {𝕜 E U F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Projected Nonlinear Jacobian Perturbation Operator (Strictly Inside `ran(P)`):**
`A_P(η) := -(P ∘ K ∘ (DΦ(η) - K₁) ∘ P)`. -/
def galerkinPerturbOp (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    (P : E →L[𝕜] E) (η : E) : E →L[𝕜] E :=
  -((P.comp (K.comp (forwardMapDeriv S η - S.firstBorn))).comp P)

/-- **Finite `N`-Term Polynomial Galerkin Jacobian Solver (ZERO `Ring.inverse`!):**
`T_N(η) := (∑_{r < N} A_P(η)^r ∘ P) ∘ K`.
Maps every data vector strictly into `ran(P)` using only `N` finite matrix-vector applications. -/
def galerkinJacobianPolySolver (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    (P : E →L[𝕜] E) (N : ℕ) (η : E) : F →L[𝕜] E :=
  (∑ r ∈ Finset.range N, ((galerkinPerturbOp S K P η) ^ r).comp P).comp K

/-- **Projected Finite-`N` Galerkin–Neumann Gauss–Newton Step:**
`GN_{P,N}(ϕ, η) := P η - T_N(η) (Φ(η) - ϕ)`. -/
def galerkinGaussNewtonStep (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    (P : E →L[𝕜] E) (N : ℕ) (ϕ : F) (η : E) : E :=
  P η - galerkinJacobianPolySolver S K P N η (S.forwardMap η - ϕ)

/-- **Projected Finite-`N` Galerkin–Neumann Gauss–Newton Iteration:**
starts at `P η₀ ∈ ran(P)` and remains strictly inside `ran(P)` at every iteration `n : ℕ`. -/
def galerkinGaussNewtonIter (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    (P : E →L[𝕜] E) (N : ℕ) (ϕ : F) (η₀ : E) : ℕ → E
  | 0 => P η₀
  | n + 1 => galerkinGaussNewtonStep S K P N ϕ (galerkinGaussNewtonIter S K P N ϕ η₀ n)

@[simp] theorem galerkinGaussNewtonIter_zero (S : LippmannSchwingerSystem 𝕜 E U F)
    (K : F →L[𝕜] E) (P : E →L[𝕜] E) (N : ℕ) (ϕ : F) (η₀ : E) :
    galerkinGaussNewtonIter S K P N ϕ η₀ 0 = P η₀ := rfl

@[simp] theorem galerkinGaussNewtonIter_succ (S : LippmannSchwingerSystem 𝕜 E U F)
    (K : F →L[𝕜] E) (P : E →L[𝕜] E) (N : ℕ) (ϕ : F) (η₀ : E) (n : ℕ) :
    galerkinGaussNewtonIter S K P N ϕ η₀ (n + 1) =
      galerkinGaussNewtonStep S K P N ϕ (galerkinGaussNewtonIter S K P N ϕ η₀ n) := rfl

theorem galerkinPerturbOp_apply (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    (P : E →L[𝕜] E) (η x : E) :
    galerkinPerturbOp S K P η x = -P (K ((forwardMapDeriv S η - S.firstBorn) (P x))) := rfl

theorem proj_galerkinPerturbOp_apply (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    {P : E →L[𝕜] E} (hP_idem : ∀ x : E, P (P x) = P x) (η x : E) :
    P (galerkinPerturbOp S K P η x) = galerkinPerturbOp S K P η x := by
  rw [galerkinPerturbOp_apply, map_neg, hP_idem]

theorem proj_galerkinPerturbOp_pow_comp_proj (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    {P : E →L[𝕜] E} (hP_idem : ∀ x : E, P (P x) = P x) (η : E) :
    ∀ (r : ℕ) (x : E),
      P (((galerkinPerturbOp S K P η) ^ r).comp P x) =
        ((galerkinPerturbOp S K P η) ^ r).comp P x
  | 0, x => by
      simp only [pow_zero, ContinuousLinearMap.comp_apply, one_apply_eq_self]
      exact hP_idem x
  | r + 1, x => by
      simp only [pow_succ', ContinuousLinearMap.comp_apply, mul_apply_eq_comp]
      exact proj_galerkinPerturbOp_apply S K hP_idem η _

/-- Every application of `galerkinJacobianPolySolver` lands strictly inside `ran(P)`. -/
theorem proj_galerkinJacobianPolySolver_apply (S : LippmannSchwingerSystem 𝕜 E U F)
    (K : F →L[𝕜] E) {P : E →L[𝕜] E} (hP_idem : ∀ x : E, P (P x) = P x) (N : ℕ) (η : E)
    (ϕ : F) :
    P (galerkinJacobianPolySolver S K P N η ϕ) = galerkinJacobianPolySolver S K P N η ϕ := by
  unfold galerkinJacobianPolySolver
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact proj_galerkinPerturbOp_pow_comp_proj S K hP_idem η r (K ϕ)

/-- Every projected Galerkin–Neumann step lands strictly inside `ran(P)`. -/
theorem proj_galerkinGaussNewtonStep (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    {P : E →L[𝕜] E} (hP_idem : ∀ x : E, P (P x) = P x) (N : ℕ) (ϕ : F) (η : E) :
    P (galerkinGaussNewtonStep S K P N ϕ η) = galerkinGaussNewtonStep S K P N ϕ η := by
  unfold galerkinGaussNewtonStep
  rw [map_sub, hP_idem, proj_galerkinJacobianPolySolver_apply S K hP_idem]

/-- **Strict Subspace Invariance:** every iterate `η_n` of `galerkinGaussNewtonIter` stays inside
`ran(P)` (`P η_n = η_n`). -/
theorem proj_galerkinGaussNewtonIter (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    {P : E →L[𝕜] E} (hP_idem : ∀ x : E, P (P x) = P x) (N : ℕ) (ϕ : F) (η₀ : E) :
    ∀ n : ℕ, P (galerkinGaussNewtonIter S K P N ϕ η₀ n) =
      galerkinGaussNewtonIter S K P N ϕ η₀ n
  | 0 => hP_idem η₀
  | _ + 1 => proj_galerkinGaussNewtonStep S K hP_idem N ϕ _

/-- Operator norm bound on the projected perturbation `A_P(η)`:
`‖A_P(η)‖ ≤ ‖K‖ * ‖DΦ(η) - K₁‖` whenever `‖P‖ ≤ 1`. -/
theorem norm_galerkinPerturbOp_le (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    {P : E →L[𝕜] E} (hP_norm : ‖P‖ ≤ 1) (η : E) :
    ‖galerkinPerturbOp S K P η‖ ≤ ‖K‖ * ‖forwardMapDeriv S η - S.firstBorn‖ := by
  unfold galerkinPerturbOp
  rw [norm_neg]
  calc ‖(P.comp (K.comp (forwardMapDeriv S η - S.firstBorn))).comp P‖
      ≤ ‖P.comp (K.comp (forwardMapDeriv S η - S.firstBorn))‖ * ‖P‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖P‖ * ‖K.comp (forwardMapDeriv S η - S.firstBorn)‖) * ‖P‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg P)
    _ ≤ (‖P‖ * (‖K‖ * ‖forwardMapDeriv S η - S.firstBorn‖)) * ‖P‖ := by
        gcongr
        exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1 * (‖K‖ * ‖forwardMapDeriv S η - S.firstBorn‖)) * 1 := by
        gcongr
    _ = ‖K‖ * ‖forwardMapDeriv S η - S.firstBorn‖ := by ring

theorem norm_op_pow_le (A : E →L[𝕜] E) : ∀ r : ℕ, ‖A ^ r‖ ≤ ‖A‖ ^ r
  | 0 => by
      rw [pow_zero, pow_zero]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
  | r + 1 => by
      rw [pow_succ, pow_succ]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_op_pow_le A r) (norm_nonneg A))

/-- Elementary finite geometric series upper bound:
for `0 ≤ β < 1` and EVERY `N : ℕ`, `∑_{r < N} β^r ≤ (1 - β)⁻¹`. -/
theorem finset_geom_sum_le_inv {β : ℝ} (hβ_nn : 0 ≤ β) (hβ1 : β < 1) (N : ℕ) :
    ∑ r ∈ Finset.range N, β ^ r ≤ (1 - β)⁻¹ := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hmul : (1 - β) * ∑ r ∈ Finset.range N, β ^ r = 1 - β ^ N := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hle : (1 - β) * ∑ r ∈ Finset.range N, β ^ r ≤ 1 := by
    rw [hmul]
    linarith [pow_nonneg hβ_nn N]
  rw [← one_div, le_div_iff₀ h1β]
  linarith

/-- **Uniform Finite-`N` Operator Norm Bound on `galerkinJacobianPolySolver`:**
`‖T_N(η)‖ ≤ ‖K‖ / (1 - β)` uniformly in `N : ℕ` whenever `‖P‖ ≤ 1` and
`‖K‖ * ‖DΦ(η) - K₁‖ ≤ β < 1`. -/
theorem norm_galerkinJacobianPolySolver_le (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    {P : E →L[𝕜] E} (hP_norm : ‖P‖ ≤ 1) {η : E} {β : ℝ} (hβ1 : β < 1)
    (hpertβ : ‖K‖ * ‖forwardMapDeriv S η - S.firstBorn‖ ≤ β) (N : ℕ) :
    ‖galerkinJacobianPolySolver S K P N η‖ ≤ ‖K‖ / (1 - β) := by
  set A := galerkinPerturbOp S K P η
  have hA_le : ‖A‖ ≤ β := (norm_galerkinPerturbOp_le S K hP_norm η).trans hpertβ
  have hβ_nn : 0 ≤ β := (norm_nonneg A).trans hA_le
  have hsum_le : ‖∑ r ∈ Finset.range N, (A ^ r).comp P‖ ≤ (1 - β)⁻¹ := by
    calc ‖∑ r ∈ Finset.range N, (A ^ r).comp P‖
        ≤ ∑ r ∈ Finset.range N, ‖(A ^ r).comp P‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.range N, β ^ r := by
          refine Finset.sum_le_sum fun r _ => ?_
          calc ‖(A ^ r).comp P‖
              ≤ ‖A ^ r‖ * ‖P‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ ‖A‖ ^ r * 1 := mul_le_mul (norm_op_pow_le A r) hP_norm (norm_nonneg P)
                (pow_nonneg (norm_nonneg A) r)
            _ = ‖A‖ ^ r := mul_one _
            _ ≤ β ^ r := pow_le_pow_left₀ (norm_nonneg A) hA_le r
      _ ≤ (1 - β)⁻¹ := finset_geom_sum_le_inv hβ_nn hβ1 N
  unfold galerkinJacobianPolySolver
  calc ‖(∑ r ∈ Finset.range N, (A ^ r).comp P).comp K‖
      ≤ ‖∑ r ∈ Finset.range N, (A ^ r).comp P‖ * ‖K‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (1 - β)⁻¹ * ‖K‖ := mul_le_mul_of_nonneg_right hsum_le (norm_nonneg K)
    _ = ‖K‖ / (1 - β) := by ring

/-- **Exact Algebraic Telescoping for Finite-`N` Galerkin Inversion (ZERO `Ring.inverse`):**
for EVERY `N : ℕ` and EVERY `x : E`:
`T_N(η) (DΦ(η) (P x)) = P x - A_P(η)^N (P x)`. -/
theorem galerkinJacobianPolySolver_apply_deriv_proj (S : LippmannSchwingerSystem 𝕜 E U F)
    (K : F →L[𝕜] E) (hleft : ∀ x : E, K (S.firstBorn x) = x)
    {P : E →L[𝕜] E} (hP_idem : ∀ x : E, P (P x) = P x) (η : E) :
    ∀ (N : ℕ) (x : E),
      galerkinJacobianPolySolver S K P N η (forwardMapDeriv S η (P x)) =
        P x - ((galerkinPerturbOp S K P η) ^ N) (P x)
  | 0, x => by
      simp [galerkinJacobianPolySolver]
  | N + 1, x => by
      have ih := galerkinJacobianPolySolver_apply_deriv_proj S K hleft hP_idem η N x
      have hstep : P (K (forwardMapDeriv S η (P x))) =
          P x - galerkinPerturbOp S K P η (P x) := by
        rw [galerkinPerturbOp_apply, hP_idem, sub_neg_eq_add]
        have hdecomp : forwardMapDeriv S η (P x) =
            S.firstBorn (P x) + (forwardMapDeriv S η - S.firstBorn) (P x) := by
          rw [sub_apply]; abel
        rw [hdecomp, map_add, hleft (P x), map_add, hP_idem]
      unfold galerkinJacobianPolySolver at ih ⊢
      rw [Finset.sum_range_succ, ContinuousLinearMap.add_comp, add_apply, ih]
      simp only [ContinuousLinearMap.comp_apply]
      rw [hstep, map_sub]
      have hpow : ((galerkinPerturbOp S K P η) ^ N) (galerkinPerturbOp S K P η (P x)) =
          ((galerkinPerturbOp S K P η) ^ (N + 1)) (P x) := by
        rw [pow_succ]; rfl
      rw [hpow]
      abel

/-- **Exact 5-Term Galerkin–Neumann Residual Identity:**
for ANY `η ∈ ran(P)` (`P η = η`), ANY true contrast `η_* : E`, ANY measurement `ϕ : F`,
and ANY finite polynomial order `N : ℕ`:
```
GN_{P,N}(ϕ, η) - η_*
  = A_P(η)^N (η - P η_*)
    - (η_* - P η_*)
    + T_N(η) (DΦ(η) (η_* - P η_*))
    + T_N(η) (Φ(η_*) - Φ(η) - DΦ(η) (η_* - η))
    + T_N(η) (ϕ - Φ(η_*))
```
-/
theorem galerkinGaussNewtonStep_sub_exact_eq (S : LippmannSchwingerSystem 𝕜 E U F)
    (K : F →L[𝕜] E) (hleft : ∀ x : E, K (S.firstBorn x) = x)
    {P : E →L[𝕜] E} (hP_idem : ∀ x : E, P (P x) = P x) (N : ℕ)
    {η : E} (hηP : P η = η) (η_star : E) (ϕ : F) :
    galerkinGaussNewtonStep S K P N ϕ η - η_star =
      ((galerkinPerturbOp S K P η) ^ N) (η - P η_star) -
        (η_star - P η_star) +
        galerkinJacobianPolySolver S K P N η (forwardMapDeriv S η (η_star - P η_star)) +
        galerkinJacobianPolySolver S K P N η
          (S.forwardMap η_star - S.forwardMap η - forwardMapDeriv S η (η_star - η)) +
        galerkinJacobianPolySolver S K P N η (ϕ - S.forwardMap η_star) := by
  set T := galerkinJacobianPolySolver S K P N η
  set A := galerkinPerturbOp S K P η
  set D := forwardMapDeriv S η
  have hPdiff : P (η - P η_star) = η - P η_star := by
    rw [map_sub, hηP, hP_idem]
  have htele : T (D (η - P η_star)) = (η - P η_star) - (A ^ N) (η - P η_star) := by
    have h := galerkinJacobianPolySolver_apply_deriv_proj S K hleft hP_idem η N (η - P η_star)
    rwa [hPdiff] at h
  have hcomb :
      T (D (η_star - P η_star)) +
        T (S.forwardMap η_star - S.forwardMap η - D (η_star - η)) +
        T (ϕ - S.forwardMap η_star) =
      T (D (η - P η_star)) - T (S.forwardMap η - ϕ) := by
    rw [← map_add, ← map_add, ← map_sub]
    congr 1
    have hlin : D (η_star - P η_star) - D (η_star - η) = D (η - P η_star) := by
      rw [← map_sub]
      congr 1
      abel
    have hrearr :
        D (η_star - P η_star) + (S.forwardMap η_star - S.forwardMap η - D (η_star - η)) +
          (ϕ - S.forwardMap η_star) =
        (D (η_star - P η_star) - D (η_star - η)) - (S.forwardMap η - ϕ) := by
      abel
    rw [hrearr, hlin]
  have hrhs :
      (A ^ N) (η - P η_star) - (η_star - P η_star) +
        T (D (η_star - P η_star)) +
        T (S.forwardMap η_star - S.forwardMap η - D (η_star - η)) +
        T (ϕ - S.forwardMap η_star) =
      (A ^ N) (η - P η_star) - (η_star - P η_star) +
        (T (D (η_star - P η_star)) +
          T (S.forwardMap η_star - S.forwardMap η - D (η_star - η)) +
          T (ϕ - S.forwardMap η_star)) := by
    abel
  rw [hrhs, hcomb, htele]
  unfold galerkinGaussNewtonStep
  rw [hηP]
  abel

/-- **Explicit One-Step Projected Galerkin–Neumann Contraction Bound:**
for any `η ∈ ran(P)` (`P η = η`), any `N : ℕ`, and any projection truncation bound
`‖η_* - P η_*‖ ≤ ε_P` and data noise `‖ϕ - Φ(η_*)‖ ≤ δ`:
```
‖GN_{P,N}(ϕ, η) - η_*‖
  ≤ β^N ‖η - η_*‖ + Q ‖η - η_*‖² + (1 + L_inv M_D) ε_P + L_inv δ
```
with `L_inv := ‖K‖ / (1 - β)`, `M_D := ‖S.M‖ * ‖S.u₀‖ / (1 - θ)²`, and
`Q := L_inv * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / (1 - θ)³)`. -/
theorem norm_galerkinGaussNewtonStep_sub_le [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    (hleft : ∀ x : E, K (S.firstBorn x) = x)
    {P : E →L[𝕜] E} (hP_idem : ∀ x : E, P (P x) = P x) (hP_norm : ‖P‖ ≤ 1)
    (N : ℕ) {η η_star : E} (hηP : P η = η) {ϕ : F} {θ β ε_P δ : ℝ}
    (hθ1 : θ < 1) (hβ1 : β < 1)
    (hηθ : ‖S.G‖ * ‖η‖ ≤ θ) (hstarθ : ‖S.G‖ * ‖η_star‖ ≤ θ)
    (hpertβ : ‖K‖ * ‖forwardMapDeriv S η - S.firstBorn‖ ≤ β)
    (hproj : ‖η_star - P η_star‖ ≤ ε_P)
    (hnoise : ‖ϕ - S.forwardMap η_star‖ ≤ δ) :
    let L_inv := ‖K‖ / (1 - β)
    let M_D := ‖S.M‖ * ‖S.u₀‖ / (1 - θ) ^ 2
    let Q := L_inv * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / (1 - θ) ^ 3)
    ‖galerkinGaussNewtonStep S K P N ϕ η - η_star‖ ≤
      β ^ N * ‖η - η_star‖ + Q * ‖η - η_star‖ ^ 2 +
        (1 + L_inv * M_D) * ε_P + L_inv * δ := by
  intro L_inv M_D Q
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hη : ‖S.G‖ * ‖η‖ < 1 := hηθ.trans_lt hθ1
  have hstar : ‖S.G‖ * ‖η_star‖ < 1 := hstarθ.trans_lt hθ1
  have hA_le : ‖galerkinPerturbOp S K P η‖ ≤ β :=
    (norm_galerkinPerturbOp_le S K hP_norm η).trans hpertβ
  have hT_le : ‖galerkinJacobianPolySolver S K P N η‖ ≤ L_inv :=
    norm_galerkinJacobianPolySolver_le S K hP_norm hβ1 hpertβ N
  have hL_nn : 0 ≤ L_inv := by dsimp only [L_inv]; positivity
  have hMD_le : ‖forwardMapDeriv S η‖ ≤ M_D := by
    have h1 := norm_forwardMapDeriv_le S hη
    have hden : (1 - θ) ^ 2 ≤ (1 - ‖S.G‖ * ‖η‖) ^ 2 :=
      pow_le_pow_left₀ h1θ.le (by linarith) 2
    exact h1.trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h1θ) hden)
  have hMD_nn : 0 ≤ M_D := (norm_nonneg _).trans hMD_le
  have hdiff_le : ‖η - P η_star‖ ≤ ‖η - η_star‖ := by
    have heq : η - P η_star = P (η - η_star) := by rw [map_sub, hηP]
    rw [heq]
    calc ‖P (η - η_star)‖ ≤ ‖P‖ * ‖η - η_star‖ := P.le_opNorm _
      _ ≤ 1 * ‖η - η_star‖ := mul_le_mul_of_nonneg_right hP_norm (norm_nonneg _)
      _ = ‖η - η_star‖ := one_mul _
  have hterm1 : ‖((galerkinPerturbOp S K P η) ^ N) (η - P η_star)‖ ≤ β ^ N * ‖η - η_star‖ := by
    calc ‖((galerkinPerturbOp S K P η) ^ N) (η - P η_star)‖
        ≤ ‖(galerkinPerturbOp S K P η) ^ N‖ * ‖η - P η_star‖ :=
          ((galerkinPerturbOp S K P η) ^ N).le_opNorm _
      _ ≤ ‖galerkinPerturbOp S K P η‖ ^ N * ‖η - η_star‖ :=
          mul_le_mul (norm_op_pow_le _ N) hdiff_le (norm_nonneg _) (pow_nonneg (norm_nonneg _) N)
      _ ≤ β ^ N * ‖η - η_star‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hA_le N) (norm_nonneg _)
  have hterm3 : ‖galerkinJacobianPolySolver S K P N η (forwardMapDeriv S η (η_star - P η_star))‖ ≤
      L_inv * M_D * ε_P := by
    have hD : ‖forwardMapDeriv S η (η_star - P η_star)‖ ≤ M_D * ε_P :=
      ((forwardMapDeriv S η).le_opNorm _).trans
        (mul_le_mul hMD_le hproj (norm_nonneg _) hMD_nn)
    calc ‖galerkinJacobianPolySolver S K P N η (forwardMapDeriv S η (η_star - P η_star))‖
        ≤ ‖galerkinJacobianPolySolver S K P N η‖ *
            ‖forwardMapDeriv S η (η_star - P η_star)‖ :=
          (galerkinJacobianPolySolver S K P N η).le_opNorm _
      _ ≤ L_inv * (M_D * ε_P) := mul_le_mul hT_le hD (norm_nonneg _) hL_nn
      _ = L_inv * M_D * ε_P := by ring
  have hterm4 : ‖galerkinJacobianPolySolver S K P N η
        (S.forwardMap η_star - S.forwardMap η - forwardMapDeriv S η (η_star - η))‖ ≤
      Q * ‖η - η_star‖ ^ 2 := by
    have hadd : η + (η_star - η) = η_star := by abel
    have ht := norm_forwardMap_taylor_remainder_le S hη (by rwa [hadd])
    rw [hadd] at ht
    have hnorm_sym : ‖η_star - η‖ = ‖η - η_star‖ := norm_sub_rev η_star η
    rw [hnorm_sym] at ht
    have hden_le : (1 - θ) ^ 3 ≤ (1 - ‖S.G‖ * ‖η‖) ^ 2 * (1 - ‖S.G‖ * ‖η_star‖) := by
      have hsq : (1 - θ) ^ 2 ≤ (1 - ‖S.G‖ * ‖η‖) ^ 2 :=
        pow_le_pow_left₀ h1θ.le (by linarith) 2
      have hlin : 1 - θ ≤ 1 - ‖S.G‖ * ‖η_star‖ := by linarith
      calc (1 - θ) ^ 3 = (1 - θ) ^ 2 * (1 - θ) := by ring
        _ ≤ (1 - ‖S.G‖ * ‖η‖) ^ 2 * (1 - ‖S.G‖ * ‖η_star‖) :=
            mul_le_mul hsq hlin h1θ.le (sq_nonneg _)
    have hrem : ‖S.forwardMap η_star - S.forwardMap η - forwardMapDeriv S η (η_star - η)‖ ≤
        ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / (1 - θ) ^ 3 * ‖η - η_star‖ ^ 2 := by
      have hfrac : ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ /
            ((1 - ‖S.G‖ * ‖η‖) ^ 2 * (1 - ‖S.G‖ * ‖η_star‖)) ≤
          ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / (1 - θ) ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos h1θ 3) hden_le
      exact ht.trans (mul_le_mul_of_nonneg_right hfrac (sq_nonneg _))
    calc ‖galerkinJacobianPolySolver S K P N η
            (S.forwardMap η_star - S.forwardMap η - forwardMapDeriv S η (η_star - η))‖
        ≤ ‖galerkinJacobianPolySolver S K P N η‖ *
            ‖S.forwardMap η_star - S.forwardMap η - forwardMapDeriv S η (η_star - η)‖ :=
          (galerkinJacobianPolySolver S K P N η).le_opNorm _
      _ ≤ L_inv * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / (1 - θ) ^ 3 * ‖η - η_star‖ ^ 2) :=
          mul_le_mul hT_le hrem (norm_nonneg _) hL_nn
      _ = Q * ‖η - η_star‖ ^ 2 := by dsimp only [Q]; ring
  have hterm5 : ‖galerkinJacobianPolySolver S K P N η (ϕ - S.forwardMap η_star)‖ ≤ L_inv * δ :=
    ((galerkinJacobianPolySolver S K P N η).le_opNorm _).trans
      (mul_le_mul hT_le hnoise (norm_nonneg _) hL_nn)
  rw [galerkinGaussNewtonStep_sub_exact_eq S K hleft hP_idem N hηP η_star ϕ]
  have htri :
      ‖((galerkinPerturbOp S K P η) ^ N) (η - P η_star) - (η_star - P η_star) +
          galerkinJacobianPolySolver S K P N η (forwardMapDeriv S η (η_star - P η_star)) +
          galerkinJacobianPolySolver S K P N η
            (S.forwardMap η_star - S.forwardMap η - forwardMapDeriv S η (η_star - η)) +
          galerkinJacobianPolySolver S K P N η (ϕ - S.forwardMap η_star)‖ ≤
      ‖((galerkinPerturbOp S K P η) ^ N) (η - P η_star)‖ +
        ‖η_star - P η_star‖ +
        ‖galerkinJacobianPolySolver S K P N η (forwardMapDeriv S η (η_star - P η_star))‖ +
        ‖galerkinJacobianPolySolver S K P N η
          (S.forwardMap η_star - S.forwardMap η - forwardMapDeriv S η (η_star - η))‖ +
        ‖galerkinJacobianPolySolver S K P N η (ϕ - S.forwardMap η_star)‖ := by
    have h1 := norm_add_le
      (((galerkinPerturbOp S K P η) ^ N) (η - P η_star) - (η_star - P η_star) +
        galerkinJacobianPolySolver S K P N η (forwardMapDeriv S η (η_star - P η_star)) +
        galerkinJacobianPolySolver S K P N η
          (S.forwardMap η_star - S.forwardMap η - forwardMapDeriv S η (η_star - η)))
      (galerkinJacobianPolySolver S K P N η (ϕ - S.forwardMap η_star))
    have h2 := norm_add_le
      (((galerkinPerturbOp S K P η) ^ N) (η - P η_star) - (η_star - P η_star) +
        galerkinJacobianPolySolver S K P N η (forwardMapDeriv S η (η_star - P η_star)))
      (galerkinJacobianPolySolver S K P N η
        (S.forwardMap η_star - S.forwardMap η - forwardMapDeriv S η (η_star - η)))
    have h3 := norm_add_le
      (((galerkinPerturbOp S K P η) ^ N) (η - P η_star) - (η_star - P η_star))
      (galerkinJacobianPolySolver S K P N η (forwardMapDeriv S η (η_star - P η_star)))
    have h4 := norm_sub_le (((galerkinPerturbOp S K P η) ^ N) (η - P η_star)) (η_star - P η_star)
    linarith
  linarith

/-- **Multi-Step Projected Galerkin–Neumann Convergence to Optimal Linear + Discretization Floor:**
whenever `β ≤ 1 / 4`, `N ≥ 1`, `Q * ρ₀ ≤ 1 / 4`, and the combined Galerkin + noise floor satisfies
`2 * ((1 + L_inv * M_D) * ε_P + L_inv * δ) ≤ ρ₀`, every iterate `η_n ∈ ran(P)` satisfies:
`‖η_n - η_*‖ ≤ (1 / 2)^n * ‖P η₀ - η_*‖ + 2 * (1 + L_inv * M_D) * ε_P + 2 * L_inv * δ`! -/
theorem norm_galerkinGaussNewtonIter_le [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    (hleft : ∀ x : E, K (S.firstBorn x) = x)
    {P : E →L[𝕜] E} (hP_idem : ∀ x : E, P (P x) = P x) (hP_norm : ‖P‖ ≤ 1)
    {N : ℕ} (hN : 1 ≤ N) {R_b : ℝ} (hθ : ‖S.G‖ * R_b < 1)
    (hβ4 : ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 / (1 - ‖S.G‖ * R_b) ^ 2) ≤ 1 / 4)
    {η_star η₀ : E} {ϕ_δ : F} {ρ₀ ε_P δ : ℝ} (hεP : 0 ≤ ε_P) (hδ : 0 ≤ δ)
    (hball : ‖η_star‖ + ρ₀ ≤ R_b) (hinit : ‖P η₀ - η_star‖ ≤ ρ₀)
    (hQρ :
      let θ := ‖S.G‖ * R_b
      let β := ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 / (1 - θ) ^ 2)
      let Q := (‖K‖ / (1 - β)) * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / (1 - θ) ^ 3)
      Q * ρ₀ ≤ 1 / 4)
    (hfloor_basin :
      let θ := ‖S.G‖ * R_b
      let β := ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 / (1 - θ) ^ 2)
      let L_inv := ‖K‖ / (1 - β)
      let M_D := ‖S.M‖ * ‖S.u₀‖ / (1 - θ) ^ 2
      2 * ((1 + L_inv * M_D) * ε_P + L_inv * δ) ≤ ρ₀)
    (hproj : ‖η_star - P η_star‖ ≤ ε_P)
    (hnoise : ‖ϕ_δ - S.forwardMap η_star‖ ≤ δ) (n : ℕ) :
    let θ := ‖S.G‖ * R_b
    let β := ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 / (1 - θ) ^ 2)
    let L_inv := ‖K‖ / (1 - β)
    let M_D := ‖S.M‖ * ‖S.u₀‖ / (1 - θ) ^ 2
    ‖galerkinGaussNewtonIter S K P N ϕ_δ η₀ n - η_star‖ ≤
      (1 / 2 : ℝ) ^ n * ‖P η₀ - η_star‖ + 2 * (1 + L_inv * M_D) * ε_P + 2 * L_inv * δ ∧
    ‖galerkinGaussNewtonIter S K P N ϕ_δ η₀ n - η_star‖ ≤ ρ₀ ∧
    ‖galerkinGaussNewtonIter S K P N ϕ_δ η₀ n‖ ≤ R_b := by
  intro θ β L_inv M_D
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ
  have hβ1 : β < 1 := by linarith
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hρ₀_nn : 0 ≤ ρ₀ := (norm_nonneg (P η₀ - η_star)).trans hinit
  have hRb_nn : 0 ≤ R_b := by linarith [norm_nonneg η_star, hρ₀_nn, hball]
  have hβ_nn : 0 ≤ β := by dsimp only [β]; positivity
  have hL_nn : 0 ≤ L_inv := by dsimp only [L_inv]; positivity
  have hMD_nn : 0 ≤ M_D := by dsimp only [M_D]; positivity
  set Q := L_inv * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / (1 - θ) ^ 3)
  have hQ_nn : 0 ≤ Q := by dsimp only [Q]; positivity
  have hstarR : ‖η_star‖ ≤ R_b := by linarith
  have hβN_le : β ^ N ≤ 1 / 4 := by
    calc β ^ N ≤ β ^ 1 := pow_le_pow_of_le_one hβ_nn (by linarith) hN
      _ = β := pow_one β
      _ ≤ 1 / 4 := hβ4
  induction n with
  | zero =>
    simp only [galerkinGaussNewtonIter_zero, pow_zero, one_mul]
    have htri : ‖P η₀‖ ≤ ‖η_star‖ + ‖P η₀ - η_star‖ := by
      have hdecomp : P η₀ = η_star + (P η₀ - η_star) := by abel
      calc ‖P η₀‖ = ‖η_star + (P η₀ - η_star)‖ := by rw [← hdecomp]
        _ ≤ ‖η_star‖ + ‖P η₀ - η_star‖ := norm_add_le _ _
    have hfl_nn : 0 ≤ 2 * (1 + L_inv * M_D) * ε_P + 2 * L_inv * δ := by positivity
    exact ⟨by linarith, hinit, by linarith⟩
  | succ k ih =>
    rcases ih with ⟨ih_rate, ih_ρ, ih_ball⟩
    set η_k := galerkinGaussNewtonIter S K P N ϕ_δ η₀ k
    have hηk_P : P η_k = η_k := proj_galerkinGaussNewtonIter S K hP_idem N ϕ_δ η₀ k
    have hηkθ : ‖S.G‖ * ‖η_k‖ ≤ θ := mul_le_mul_of_nonneg_left ih_ball (norm_nonneg S.G)
    have hstarθ : ‖S.G‖ * ‖η_star‖ ≤ θ := mul_le_mul_of_nonneg_left hstarR (norm_nonneg S.G)
    have hηk_lt1 : ‖S.G‖ * ‖η_k‖ < 1 := hηkθ.trans_lt hθ
    have hpertk : ‖K‖ * ‖forwardMapDeriv S η_k - S.firstBorn‖ ≤ β := by
      have hd := norm_forwardMapDeriv_sub_firstBorn_le S hηk_lt1
      have hnum : ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * ‖η_k‖ * (2 - ‖S.G‖ * ‖η_k‖) ≤
          ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 := by
        have h1 : 2 - ‖S.G‖ * ‖η_k‖ ≤ 2 := by
          linarith [mul_nonneg (norm_nonneg S.G) (norm_nonneg η_k)]
        have h2 : 0 ≤ 2 - ‖S.G‖ * ‖η_k‖ := by linarith
        have h3 : ‖η_k‖ * (2 - ‖S.G‖ * ‖η_k‖) ≤ R_b * 2 :=
          mul_le_mul ih_ball h1 h2 hRb_nn
        have h4 : 0 ≤ ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ := by positivity
        nlinarith
      have hden : (1 - θ) ^ 2 ≤ (1 - ‖S.G‖ * ‖η_k‖) ^ 2 :=
        pow_le_pow_left₀ h1θ.le (by linarith) 2
      have hfrac : ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * ‖η_k‖ * (2 - ‖S.G‖ * ‖η_k‖) /
            (1 - ‖S.G‖ * ‖η_k‖) ^ 2 ≤
          ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 / (1 - θ) ^ 2 := by
        calc ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * ‖η_k‖ * (2 - ‖S.G‖ * ‖η_k‖) /
              (1 - ‖S.G‖ * ‖η_k‖) ^ 2
            ≤ ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 / (1 - ‖S.G‖ * ‖η_k‖) ^ 2 :=
              div_le_div_of_nonneg_right hnum (sq_nonneg _)
          _ ≤ ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 / (1 - θ) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos h1θ) hden
      exact mul_le_mul_of_nonneg_left (hd.trans hfrac) (norm_nonneg K)
    have hstep := norm_galerkinGaussNewtonStep_sub_le S K hleft hP_idem hP_norm N hηk_P
      hθ hβ1 hηkθ hstarθ hpertk hproj hnoise
    have hquad_lin : Q * ‖η_k - η_star‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖η_k - η_star‖ := by
      have hQk : Q * ‖η_k - η_star‖ ≤ 1 / 4 :=
        (mul_le_mul_of_nonneg_left ih_ρ hQ_nn).trans hQρ
      calc Q * ‖η_k - η_star‖ ^ 2 = (Q * ‖η_k - η_star‖) * ‖η_k - η_star‖ := by ring
        _ ≤ (1 / 4 : ℝ) * ‖η_k - η_star‖ :=
            mul_le_mul_of_nonneg_right hQk (norm_nonneg _)
    have hβ_lin : β ^ N * ‖η_k - η_star‖ ≤ (1 / 4 : ℝ) * ‖η_k - η_star‖ :=
      mul_le_mul_of_nonneg_right hβN_le (norm_nonneg _)
    have hlin_step : ‖galerkinGaussNewtonStep S K P N ϕ_δ η_k - η_star‖ ≤
        (1 / 2 : ℝ) * ‖η_k - η_star‖ + (1 + L_inv * M_D) * ε_P + L_inv * δ := by
      linarith
    have hrate_succ : ‖galerkinGaussNewtonIter S K P N ϕ_δ η₀ (k + 1) - η_star‖ ≤
        (1 / 2 : ℝ) ^ (k + 1) * ‖P η₀ - η_star‖ +
          2 * (1 + L_inv * M_D) * ε_P + 2 * L_inv * δ := by
      rw [galerkinGaussNewtonIter_succ]
      calc ‖galerkinGaussNewtonStep S K P N ϕ_δ η_k - η_star‖
          ≤ (1 / 2 : ℝ) * ‖η_k - η_star‖ + (1 + L_inv * M_D) * ε_P + L_inv * δ := hlin_step
        _ ≤ (1 / 2 : ℝ) *
              ((1 / 2 : ℝ) ^ k * ‖P η₀ - η_star‖ +
                2 * (1 + L_inv * M_D) * ε_P + 2 * L_inv * δ) +
              (1 + L_inv * M_D) * ε_P + L_inv * δ := by
            linarith
        _ = (1 / 2 : ℝ) ^ (k + 1) * ‖P η₀ - η_star‖ +
              2 * (1 + L_inv * M_D) * ε_P + 2 * L_inv * δ := by
            rw [pow_succ']; ring
    have hρ_succ : ‖galerkinGaussNewtonIter S K P N ϕ_δ η₀ (k + 1) - η_star‖ ≤ ρ₀ := by
      rw [galerkinGaussNewtonIter_succ]
      have h1 : (1 / 2 : ℝ) * ‖η_k - η_star‖ ≤ (1 / 2 : ℝ) * ρ₀ :=
        mul_le_mul_of_nonneg_left ih_ρ (by norm_num)
      have hfl : 2 * ((1 + L_inv * M_D) * ε_P + L_inv * δ) ≤ ρ₀ := hfloor_basin
      linarith
    have hball_succ : ‖galerkinGaussNewtonIter S K P N ϕ_δ η₀ (k + 1)‖ ≤ R_b := by
      have htri : ‖galerkinGaussNewtonIter S K P N ϕ_δ η₀ (k + 1)‖ ≤
          ‖η_star‖ + ‖galerkinGaussNewtonIter S K P N ϕ_δ η₀ (k + 1) - η_star‖ := by
        have hdecomp : galerkinGaussNewtonIter S K P N ϕ_δ η₀ (k + 1) =
            η_star + (galerkinGaussNewtonIter S K P N ϕ_δ η₀ (k + 1) - η_star) := by abel
        calc ‖galerkinGaussNewtonIter S K P N ϕ_δ η₀ (k + 1)‖
            = ‖η_star + (galerkinGaussNewtonIter S K P N ϕ_δ η₀ (k + 1) - η_star)‖ := by
                rw [← hdecomp]
          _ ≤ ‖η_star‖ + ‖galerkinGaussNewtonIter S K P N ϕ_δ η₀ (k + 1) - η_star‖ :=
                norm_add_le _ _
      linarith
    exact ⟨hrate_succ, hρ_succ, hball_succ⟩

/-- **Explicit Galerkin Basin Radius `R_b > 0` (`θ ≤ 1/2`, `β ≤ 1/4`, `Q * R_b ≤ 1/4`):**
holds unconditionally on EVERY Banach `LippmannSchwingerSystem` with bounded left inverse `K`. -/
theorem exists_galerkinGaussNewton_basin_radius (S : LippmannSchwingerSystem 𝕜 E U F)
    (K : F →L[𝕜] E) :
    ∃ R_b : ℝ, 0 < R_b ∧
      ‖S.G‖ * R_b ≤ 1 / 2 ∧
      ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 / (1 - ‖S.G‖ * R_b) ^ 2) ≤ 1 / 4 ∧
      ((‖K‖ / (1 - ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 / (1 - ‖S.G‖ * R_b) ^ 2))) *
        (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / (1 - ‖S.G‖ * R_b) ^ 3)) * R_b ≤ 1 / 4 := by
  set C_sys : ℝ := ‖K‖ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖
  have hC_nn : 0 ≤ C_sys := by dsimp only [C_sys]; positivity
  set D : ℝ := 2 * (‖S.G‖ + 1) + 64 * (C_sys + 1)
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hθ : ‖S.G‖ * D⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hD_pos]
    dsimp only [D]; linarith
  have h1θ : (1 / 2 : ℝ) ≤ 1 - ‖S.G‖ * D⁻¹ := by linarith
  have hsq : (1 / 4 : ℝ) ≤ (1 - ‖S.G‖ * D⁻¹) ^ 2 := by nlinarith
  have hcube : (1 / 8 : ℝ) ≤ (1 - ‖S.G‖ * D⁻¹) ^ 3 := by nlinarith
  have hCD : C_sys * D⁻¹ ≤ 1 / 64 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hD_pos]
    dsimp only [D]; linarith [norm_nonneg S.G]
  have hβ : ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * D⁻¹ * 2 / (1 - ‖S.G‖ * D⁻¹) ^ 2) ≤ 1 / 4 := by
    have hnum_eq : ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * D⁻¹ * 2 / (1 - ‖S.G‖ * D⁻¹) ^ 2) =
        (2 * C_sys * D⁻¹) / (1 - ‖S.G‖ * D⁻¹) ^ 2 := by
      dsimp only [C_sys]; ring
    rw [hnum_eq, div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨D⁻¹, inv_pos.mpr hD_pos, hθ, hβ, ?_⟩
  set d₁ : ℝ := 1 - ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * D⁻¹ * 2 / (1 - ‖S.G‖ * D⁻¹) ^ 2)
  set d₂ : ℝ := (1 - ‖S.G‖ * D⁻¹) ^ 3
  have hd₁ : (1 / 2 : ℝ) ≤ d₁ := by dsimp only [d₁]; linarith
  have hd₂ : (1 / 8 : ℝ) ≤ d₂ := hcube
  have hprod_eq : (‖K‖ / d₁ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / d₂)) * D⁻¹ =
      (C_sys * D⁻¹) / (d₁ * d₂) := by
    rw [div_mul_div_comm, div_mul_eq_mul_div]
    congr 1
    dsimp only [C_sys]; ring
  rw [hprod_eq, div_le_iff₀ (by positivity)]
  nlinarith

/-- **Abstract Warm-Start Projected Galerkin–Neumann Refinement & `O(log(1/floor))` Complexity:**
for ANY Banach `LippmannSchwingerSystem` with bounded left inverse `K` (`‖K‖ ≤ κ`, `0 < κ`),
there exists an explicit basin radius `R_b > 0` such that for EVERY bounded projection
`P : E →L[𝕜] E` (`P² = P`, `‖P‖ ≤ 1`), EVERY polynomial matrix-inversion order `N ≥ 1`,
EVERY target `η_*` (`‖η_*‖ ≤ R_b / 2`, `‖η_* - P η_*‖ ≤ ε_P`), EVERY warm-start `η₀`
(`‖P η₀ - η_*‖ ≤ ρ₀ ≤ R_b / 2`), and EVERY noisy data `ϕ_δ` (`‖ϕ_δ - Φ(η_*)‖ ≤ δ_gn`) with
`2 (1 + 2 κ M_D) ε_P + 4 κ δ_gn ≤ R_b / 2` (where `M_D := 4 ‖S.M‖ ‖S.u₀‖`):
1. `P η_n = η_n` for all `n : ℕ`;
2. `‖η_n - η_*‖ ≤ (1 / 2)^n * ρ₀ + 2 * (1 + 2 * κ * M_D) * ε_P + 4 * κ * δ_gn` for all `n : ℕ`;
3. When `0 < floor := (1 + 2 * κ * M_D) * ε_P + 2 * κ * δ_gn`, for every
   `n ≥ ⌈log₂(ρ₀ / floor)⌉`, `‖η_n - η_*‖ ≤ 3 * (1 + 2 * κ * M_D) * ε_P + 6 * κ * δ_gn`! -/
theorem exists_galerkinGaussNewton_warmStart_refinement [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    (hleft : ∀ x : E, K (S.firstBorn x) = x) {κ : ℝ} (hK_le : ‖K‖ ≤ κ) :
    let M_D := 4 * ‖S.M‖ * ‖S.u₀‖
    ∃ R_b : ℝ, 0 < R_b ∧
      ∀ (P : E →L[𝕜] E), (∀ x : E, P (P x) = P x) → ‖P‖ ≤ 1 →
      ∀ (N : ℕ), 1 ≤ N →
      ∀ (η_star η₀ : E) (ρ₀ ε_P δ_gn : ℝ) (ϕ_δ : F),
        0 ≤ ε_P → 0 ≤ δ_gn →
        ‖η_star‖ ≤ R_b / 2 → ‖P η₀ - η_star‖ ≤ ρ₀ → ρ₀ ≤ R_b / 2 →
        ‖η_star - P η_star‖ ≤ ε_P → ‖ϕ_δ - S.forwardMap η_star‖ ≤ δ_gn →
        2 * (1 + 2 * κ * M_D) * ε_P + 4 * κ * δ_gn ≤ R_b / 2 →
        (∀ n : ℕ, P (galerkinGaussNewtonIter S K P N ϕ_δ η₀ n) =
            galerkinGaussNewtonIter S K P N ϕ_δ η₀ n) ∧
        (∀ n : ℕ, ‖galerkinGaussNewtonIter S K P N ϕ_δ η₀ n - η_star‖ ≤
            (1 / 2 : ℝ) ^ n * ρ₀ + 2 * (1 + 2 * κ * M_D) * ε_P + 4 * κ * δ_gn) ∧
        (0 < (1 + 2 * κ * M_D) * ε_P + 2 * κ * δ_gn →
          ∀ n : ℕ,
            Nat.ceil (Real.log (ρ₀ / ((1 + 2 * κ * M_D) * ε_P + 2 * κ * δ_gn)) / Real.log 2) ≤ n →
            ‖galerkinGaussNewtonIter S K P N ϕ_δ η₀ n - η_star‖ ≤
              3 * (1 + 2 * κ * M_D) * ε_P + 6 * κ * δ_gn) := by
  intro M_D
  obtain ⟨R_b, hRb_pos, hθ_le, hβ_le, hQR_le⟩ := exists_galerkinGaussNewton_basin_radius S K
  have hθ : ‖S.G‖ * R_b < 1 := by linarith
  set θ_b := ‖S.G‖ * R_b
  set β_b := ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_b * 2 / (1 - θ_b) ^ 2)
  set L_inv := ‖K‖ / (1 - β_b)
  set M_Db := ‖S.M‖ * ‖S.u₀‖ / (1 - θ_b) ^ 2
  set Q := L_inv * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / (1 - θ_b) ^ 3)
  have h1θ : (1 / 2 : ℝ) ≤ 1 - θ_b := by linarith
  have h1β : (1 / 2 : ℝ) ≤ 1 - β_b := by linarith
  have h1θ_pos : 0 < 1 - θ_b := by linarith
  have h1β_pos : 0 < 1 - β_b := by linarith
  have hL_nn : 0 ≤ L_inv := by dsimp only [L_inv]; positivity
  have hQ_nn : 0 ≤ Q := by dsimp only [Q]; positivity
  have hL_le : L_inv ≤ 2 * κ := by
    have h1 : L_inv ≤ 2 * ‖K‖ := by
      dsimp only [L_inv]
      rw [div_le_iff₀ h1β_pos]
      nlinarith [norm_nonneg K]
    linarith
  have hMD_le : M_Db ≤ M_D := by
    have hsq : (1 / 4 : ℝ) ≤ (1 - θ_b) ^ 2 := by nlinarith
    dsimp only [M_Db, M_D]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (norm_nonneg S.M) (norm_nonneg S.u₀)]
  have hMDb_nn : 0 ≤ M_Db := by dsimp only [M_Db]; positivity
  have hκ_nn : 0 ≤ κ := (norm_nonneg K).trans hK_le
  have hLMD_le : 1 + L_inv * M_Db ≤ 1 + 2 * κ * M_D := by
    have hmul : L_inv * M_Db ≤ (2 * κ) * M_D :=
      mul_le_mul hL_le hMD_le hMDb_nn (by positivity)
    linarith
  refine ⟨R_b, hRb_pos, fun P hP_idem hP_norm N hN η_star η₀ ρ₀ ε_P δ_gn ϕ_δ hεP hδ_gn
      hstar_half hinit hρ_half hproj hnoise hfl_half => ?_⟩
  have hρ_nn : 0 ≤ ρ₀ := (norm_nonneg (P η₀ - η_star)).trans hinit
  have hQρ : Q * (R_b / 2) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (by linarith : R_b / 2 ≤ R_b) hQ_nn).trans hQR_le
  have hfl_b : 2 * ((1 + L_inv * M_Db) * ε_P + L_inv * δ_gn) ≤ R_b / 2 := by
    have h1 : (1 + L_inv * M_Db) * ε_P ≤ (1 + 2 * κ * M_D) * ε_P :=
      mul_le_mul_of_nonneg_right hLMD_le hεP
    have h2 : L_inv * δ_gn ≤ 2 * κ * δ_gn := mul_le_mul_of_nonneg_right hL_le hδ_gn
    linarith
  have hrate : ∀ n : ℕ, ‖galerkinGaussNewtonIter S K P N ϕ_δ η₀ n - η_star‖ ≤
      (1 / 2 : ℝ) ^ n * ρ₀ + 2 * (1 + 2 * κ * M_D) * ε_P + 4 * κ * δ_gn := fun n => by
    have hstep := (norm_galerkinGaussNewtonIter_le S K hleft hP_idem hP_norm hN hθ hβ_le
      hεP hδ_gn (by linarith : ‖η_star‖ + R_b / 2 ≤ R_b) (hinit.trans hρ_half)
      hQρ hfl_b hproj hnoise n).1
    have h1 : (1 / 2 : ℝ) ^ n * ‖P η₀ - η_star‖ ≤ (1 / 2 : ℝ) ^ n * ρ₀ :=
      mul_le_mul_of_nonneg_left hinit (by positivity)
    have h2 : 2 * (1 + L_inv * M_Db) * ε_P ≤ 2 * (1 + 2 * κ * M_D) * ε_P := by
      have hm := mul_le_mul_of_nonneg_right hLMD_le hεP
      linarith
    have h3 : 2 * L_inv * δ_gn ≤ 4 * κ * δ_gn := by
      have hm := mul_le_mul_of_nonneg_right hL_le hδ_gn
      linarith
    linarith
  refine ⟨proj_galerkinGaussNewtonIter S K hP_idem N ϕ_δ η₀, hrate, fun hfl_pos n hn => ?_⟩
  have hhalf := half_pow_mul_le_of_ceil_log2 hρ_nn hfl_pos hn
  have hr := hrate n
  linarith

end AbstractGalerkinGaussNewton

/-!
## Section 2: Concrete Finite-Dimensional Lattice Fourier Subspace `V_K ⊂ SupportedL2 X hX`
-/

section ConcreteGalerkinLatticeSubspace

/-- Single box-supported lattice plane-wave mode `1_{Q_L}(x) · e^{2πi ⟨m/L, x⟩}` in `L²(ℝᵈ)`. -/
def boxPlaneWaveL2ND {d : ℕ} {L : ℝ} (hL : 0 < L) (m : Fin d → ℤ) : L2R d :=
  fullyDiscreteSynthL2ND hL {m} (fun _ => ((L ^ d : ℝ) : ℂ))

private theorem coeFn_finset_sum_L2R {d : ℕ} {ι : Type*} (S : Finset ι) (f : ι → L2R d) :
    ∀ᵐ x : Rd d ∂volume, ((∑ m ∈ S, f m : L2R d) : Rd d → ℂ) x = ∑ m ∈ S, (f m : Rd d → ℂ) x := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (Rd d))] with x hx
    exact hx
  · intro a s ha ih
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ m ∈ s, f m), ih] with x hadd hih
    rw [hadd, Pi.add_apply, hih]

/-- **Exact Finite Linear-Combination Decomposition of `fullyDiscreteSynthL2ND`:**
every finite-sum lattice synthesis element is literally a finite `ℂ`-linear combination of the
box plane waves `boxPlaneWaveL2ND hL m` (`m ∈ S`). -/
theorem fullyDiscreteSynthL2ND_eq_sum_boxPlaneWaveL2ND {d : ℕ} {L : ℝ} (hL : 0 < L)
    (S : Finset (Fin d → ℤ)) (F_est : Rd d → ℂ) :
    fullyDiscreteSynthL2ND hL S F_est =
      ∑ m ∈ S, (((L ^ d : ℝ) : ℂ)⁻¹ * F_est (latticeFreqND L m)) • boxPlaneWaveL2ND hL m := by
  have hLd_ne : ((L ^ d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos hL d).ne'
  have hterm_ae : ∀ m ∈ S, ∀ᵐ x : Rd d ∂volume,
      (((((L ^ d : ℝ) : ℂ)⁻¹ * F_est (latticeFreqND L m)) • boxPlaneWaveL2ND hL m : L2R d) :
          Rd d → ℂ) x =
        (boxSetND (canonBasis d) L).indicator
          (fun y => ((L ^ d : ℝ) : ℂ)⁻¹ * F_est (latticeFreqND L m) *
            Complex.exp (2 * Real.pi * Complex.I * (⟪latticeFreqND L m, y⟫ : ℂ))) x := by
    intro m _
    filter_upwards [Lp.coeFn_smul (((L ^ d : ℝ) : ℂ)⁻¹ * F_est (latticeFreqND L m))
        (boxPlaneWaveL2ND hL m),
      (memLp_two_fullyDiscreteSynthFunND hL {m} (fun _ => ((L ^ d : ℝ) : ℂ))).coeFn_toLp]
      with x hsmul hto
    rw [hsmul, Pi.smul_apply, smul_eq_mul]
    dsimp only [boxPlaneWaveL2ND, fullyDiscreteSynthL2ND]
    rw [hto]
    unfold fullyDiscreteSynthFunND
    by_cases hx : x ∈ boxSetND (canonBasis d) L
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Finset.sum_singleton]
      rw [← mul_assoc (((L ^ d : ℝ) : ℂ)⁻¹), inv_mul_cancel₀ hLd_ne, one_mul]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  have hall_ae : ∀ᵐ x : Rd d ∂volume, ∀ m ∈ S,
      (((((L ^ d : ℝ) : ℂ)⁻¹ * F_est (latticeFreqND L m)) • boxPlaneWaveL2ND hL m : L2R d) :
          Rd d → ℂ) x =
        (boxSetND (canonBasis d) L).indicator
          (fun y => ((L ^ d : ℝ) : ℂ)⁻¹ * F_est (latticeFreqND L m) *
            Complex.exp (2 * Real.pi * Complex.I * (⟪latticeFreqND L m, y⟫ : ℂ))) x :=
    (ae_ball_iff S.countable_toSet).mpr hterm_ae
  apply Lp.ext
  filter_upwards [(memLp_two_fullyDiscreteSynthFunND hL S F_est).coeFn_toLp,
    coeFn_finset_sum_L2R S
      (fun m => (((L ^ d : ℝ) : ℂ)⁻¹ * F_est (latticeFreqND L m)) • boxPlaneWaveL2ND hL m),
    hall_ae] with x hL_ae hR_ae hterms
  dsimp only [fullyDiscreteSynthL2ND]
  rw [hL_ae, hR_ae]
  rw [Finset.sum_congr rfl fun m hm => hterms m hm]
  unfold fullyDiscreteSynthFunND
  by_cases hx : x ∈ boxSetND (canonBasis d) L
  · rw [Set.indicator_of_mem hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Set.indicator_of_mem hx]
    ring
  · rw [Set.indicator_of_notMem hx]
    symm
    refine Finset.sum_eq_zero fun m _ => Set.indicator_of_notMem hx _

/-- Finite generating set of projected box plane waves in `SupportedL2 X hX` on `[-K, K]^d`. -/
def galerkinLatticeFinsetND {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X)
    {L : ℝ} (hL : 0 < L) (K : ℕ) : Finset (SupportedL2 X hX) :=
  letI := Classical.decEq (SupportedL2 X hX)
  (latticeCubeND d K).image (fun m => projectToSupportedL2 hX (boxPlaneWaveL2ND hL m))

/-- **Concrete Finite-Dimensional Lattice Fourier Galerkin Subspace `V_K ⊂ SupportedL2 X hX`:**
the `ℂ`-linear span of `{ P_X(1_{Q_L} e^{2πi ⟨m/L, ·⟩}) | m ∈ [-K, K]^d }`. -/
def galerkinLatticeSubspaceND {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X)
    {L : ℝ} (hL : 0 < L) (K : ℕ) : Submodule ℂ (SupportedL2 X hX) :=
  Submodule.span ℂ (galerkinLatticeFinsetND hX hL K : Set (SupportedL2 X hX))

instance galerkinLatticeSubspaceND_finiteDimensional {d : ℕ} {X : Set (Rd d)}
    (hX : MeasurableSet X) {L : ℝ} (hL : 0 < L) (K : ℕ) :
    FiniteDimensional ℂ (galerkinLatticeSubspaceND hX hL K) :=
  FiniteDimensional.span_of_finite ℂ (galerkinLatticeFinsetND hX hL K).finite_toSet

instance galerkinLatticeSubspaceND_completeSpace {d : ℕ} {X : Set (Rd d)}
    (hX : MeasurableSet X) {L : ℝ} (hL : 0 < L) (K : ℕ) :
    CompleteSpace (galerkinLatticeSubspaceND hX hL K) := by
  have : IsUniformAddGroup (SupportedL2 X hX) :=
    IsUniformInducing.isUniformAddGroup (SupportedL2 X hX).subtype.toAddMonoidHom
      isometry_subtype_coe.isUniformInducing
  have : IsUniformAddGroup (galerkinLatticeSubspaceND hX hL K) :=
    IsUniformInducing.isUniformAddGroup (galerkinLatticeSubspaceND hX hL K).subtype.toAddMonoidHom
      isometry_subtype_coe.isUniformInducing
  exact FiniteDimensional.completeSpace ℂ (galerkinLatticeSubspaceND hX hL K)

instance galerkinLatticeSubspaceND_hasOrthogonalProjection {d : ℕ} {X : Set (Rd d)}
    (hX : MeasurableSet X) {L : ℝ} (hL : 0 < L) (K : ℕ) :
    (galerkinLatticeSubspaceND hX hL K).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (galerkinLatticeSubspaceND hX hL K)

/-- **Explicit Dimension Bound:** `dim_ℂ V_K ≤ (2 K + 1)^d`. -/
theorem finrank_galerkinLatticeSubspaceND_le {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X)
    {L : ℝ} (hL : 0 < L) (K : ℕ) :
    Module.finrank ℂ (galerkinLatticeSubspaceND hX hL K) ≤ (2 * K + 1) ^ d := by
  let _ : DecidableEq (SupportedL2 X hX) := Classical.decEq (SupportedL2 X hX)
  have h1 : Module.finrank ℂ (galerkinLatticeSubspaceND hX hL K) ≤
      (galerkinLatticeFinsetND hX hL K : Set (SupportedL2 X hX)).toFinset.card :=
    finrank_span_le_card (galerkinLatticeFinsetND hX hL K : Set (SupportedL2 X hX))
  have hto : (galerkinLatticeFinsetND hX hL K : Set (SupportedL2 X hX)).toFinset =
      galerkinLatticeFinsetND hX hL K := by
    ext v; simp
  rw [hto] at h1
  refine h1.trans ?_
  unfold galerkinLatticeFinsetND
  exact Finset.card_image_le.trans (le_of_eq (card_latticeCubeND d K))

/-- Monotonicity of `latticeCubeND`: `K₁ ≤ K₂ → [-K₁, K₁]^d ⊆ [-K₂, K₂]^d`. -/
theorem latticeCubeND_subset_of_le {d K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    latticeCubeND d K₁ ⊆ latticeCubeND d K₂ := by
  intro m hm
  rw [latticeCubeND, Fintype.mem_piFinset] at hm ⊢
  intro j
  have hmj := Finset.mem_Icc.mp (hm j)
  have hK' : (K₁ : ℤ) ≤ (K₂ : ℤ) := Int.ofNat_le.mpr hK
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- Monotonicity of Galerkin subspaces: `K₁ ≤ K₂ → V_{K₁} ≤ V_{K₂}`. -/
theorem galerkinLatticeSubspaceND_mono {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X)
    {L : ℝ} (hL : 0 < L) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) :
    galerkinLatticeSubspaceND hX hL K₁ ≤ galerkinLatticeSubspaceND hX hL K₂ := by
  refine Submodule.span_mono ?_
  intro v hv
  simp only [Finset.mem_coe, galerkinLatticeFinsetND, Finset.mem_image] at hv ⊢
  rcases hv with ⟨m, hm, rfl⟩
  exact ⟨m, latticeCubeND_subset_of_le hK hm, rfl⟩

/-- **Automatic Subspace Membership of Finite-Sum Lattice Synthesis:**
for EVERY finite subset `S ⊆ [-K, K]^d` and EVERY completely arbitrary `F_est : Rd d → ℂ`,
`projectToSupportedL2 hX (fullyDiscreteSynthL2ND hL S F_est) ∈ V_K`! -/
theorem projectToSupportedL2_fullyDiscreteSynthL2ND_mem {d : ℕ} {X : Set (Rd d)}
    (hX : MeasurableSet X) {L : ℝ} (hL : 0 < L) {K : ℕ} {S : Finset (Fin d → ℤ)}
    (hS : S ⊆ latticeCubeND d K) (F_est : Rd d → ℂ) :
    projectToSupportedL2 hX (fullyDiscreteSynthL2ND hL S F_est) ∈
      galerkinLatticeSubspaceND hX hL K := by
  rw [fullyDiscreteSynthL2ND_eq_sum_boxPlaneWaveL2ND hL S F_est, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  refine Submodule.subset_span ?_
  simp only [Finset.mem_coe, galerkinLatticeFinsetND, Finset.mem_image]
  exact ⟨m, hS hm, rfl⟩

/-- **Concrete Finite-Rank Orthogonal Projection `P_K : SupportedL2 X hX →L[ℂ] SupportedL2 X hX`**
onto the finite-dimensional lattice Fourier Galerkin subspace `V_K`. -/
def galerkinLatticeProjND {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X)
    {L : ℝ} (hL : 0 < L) (K : ℕ) :
    SupportedL2 X hX →L[ℂ] SupportedL2 X hX :=
  (galerkinLatticeSubspaceND hX hL K).starProjection

theorem galerkinLatticeProjND_apply_mem {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X)
    {L : ℝ} (hL : 0 < L) (K : ℕ) (v : SupportedL2 X hX) :
    galerkinLatticeProjND hX hL K v ∈ galerkinLatticeSubspaceND hX hL K :=
  (galerkinLatticeSubspaceND hX hL K).starProjection_apply_mem v

theorem galerkinLatticeProjND_apply_of_mem {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X)
    {L : ℝ} (hL : 0 < L) (K : ℕ) {v : SupportedL2 X hX}
    (hv : v ∈ galerkinLatticeSubspaceND hX hL K) :
    galerkinLatticeProjND hX hL K v = v :=
  (galerkinLatticeSubspaceND hX hL K).starProjection_eq_self_iff.mpr hv

theorem galerkinLatticeProjND_idem {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X)
    {L : ℝ} (hL : 0 < L) (K : ℕ) (v : SupportedL2 X hX) :
    galerkinLatticeProjND hX hL K (galerkinLatticeProjND hX hL K v) =
      galerkinLatticeProjND hX hL K v :=
  galerkinLatticeProjND_apply_of_mem hX hL K (galerkinLatticeProjND_apply_mem hX hL K v)

theorem norm_galerkinLatticeProjND_le_one {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X)
    {L : ℝ} (hL : 0 < L) (K : ℕ) :
    ‖galerkinLatticeProjND hX hL K‖ ≤ 1 :=
  (galerkinLatticeSubspaceND hX hL K).starProjection_norm_le

/-- Stage 1's fully discrete finite-sum reconstruction is fixed by `P_{K₂}` for EVERY `K₂ ≥ K₁`! -/
theorem galerkinLatticeProjND_stage1_eq_self {d : ℕ} (hd : 3 ≤ d) {X : Set (Rd d)}
    (hX : MeasurableSet X) {L : ℝ} (hL : 0 < L) (k s : ℝ) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂)
    (N₁ N₂ : ℕ) (A_noisy : Rd d → ℝ → ℝ → ℂ) :
    galerkinLatticeProjND hX hL K₂
        (projectToSupportedL2 hX (fullyDiscreteClosedFormReconND hd hL k s K₁ N₁ N₂ A_noisy)) =
      projectToSupportedL2 hX (fullyDiscreteClosedFormReconND hd hL k s K₁ N₁ N₂ A_noisy) := by
  refine galerkinLatticeProjND_apply_of_mem hX hL K₂ ?_
  unfold fullyDiscreteClosedFormReconND
  exact projectToSupportedL2_fullyDiscreteSynthL2ND_mem hX hL (latticeCubeND_subset_of_le hK) _

private theorem norm_sub_starProjection_le_of_mem {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (V : Submodule 𝕜 E) [V.HasOrthogonalProjection] {y w : E} (hw : w ∈ V) :
    ‖y - V.starProjection y‖ ≤ ‖y - w‖ := by
  have horth : y - V.starProjection y = Vᗮ.starProjection (y - w) := by
    have h1 : Vᗮ.starProjection (y - w) = (y - w) - V.starProjection (y - w) := by
      rw [V.starProjection_orthogonal', sub_apply, one_apply_eq_self]
    have h2 : V.starProjection w = w := V.starProjection_eq_self_iff.mpr hw
    rw [h1, map_sub, h2]
    abel
  rw [horth]
  exact Vᗮ.norm_starProjection_apply_le (y - w)

/-- **Sharp Dimension-Free Periodic `H^α(Q_L)` Galerkin Best-Approximation Bound (`∀ K : ℕ`):**
for EVERY measurable `X ⊆ closedBall 0 R`, EVERY enclosing box `L > 2 R`, EVERY periodic
`H^α(Q_L)` contrast `η ∈ L^∞(X)`, and EVERY Galerkin lattice order `K : ℕ`:
```
‖η_* - P_K η_*‖ ≤ L^α · S_H / (K + 1)^α.
```
Notice there is **ZERO** dimension factor `(√d)^α` and it holds unconditionally for all `K : ℕ`! -/
theorem norm_sub_galerkinLatticeProjND_le {d : ℕ} {X : Set (Rd d)} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    {L : ℝ} (hRL : 2 * R < L) (η : LInfRd d X) {α S_H : ℝ} (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hsob_sum : Summable (fun m : Fin d → ℤ =>
      ‖latticeFreqND L m‖ ^ (2 * α) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2))
    (hsob_le : L ^ d * ∑' m : Fin d → ℤ,
      ‖latticeFreqND L m‖ ^ (2 * α) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤ S_H ^ 2)
    (K : ℕ) :
    ‖lInfToSupportedL2ND hX hR hXsub η -
        galerkinLatticeProjND hX (by linarith : 0 < L) K
          (lInfToSupportedL2ND hX hR hXsub η)‖ ≤
      L ^ α * S_H / ((K + 1 : ℕ) : ℝ) ^ α := by
  have hL : 0 < L := by linarith
  set η_star := lInfToSupportedL2ND hX hR hXsub η
  set F_exact : Rd d → ℂ := 𝓕 (contrastExtND X η)
  set w_amb : L2R d := fullyDiscreteSynthL2ND hL (latticeCubeND d K) F_exact
  set w : SupportedL2 X hX := projectToSupportedL2 hX w_amb
  have hw_mem : w ∈ galerkinLatticeSubspaceND hX hL K :=
    projectToSupportedL2_fullyDiscreteSynthL2ND_mem hX hL Subset.rfl F_exact
  have hmin : ‖η_star - galerkinLatticeProjND hX hL K η_star‖ ≤ ‖η_star - w‖ :=
    norm_sub_starProjection_le_of_mem (galerkinLatticeSubspaceND hX hL K) hw_mem
  have hproj_le : ‖η_star - w‖ ≤ ‖w_amb - contrastExtL2ND hX hR hXsub η‖ := by
    rw [norm_sub_rev]
    exact norm_projectToSupportedL2_sub_lInfToSupportedL2ND_le hX hR hXsub w_amb η
  -- Exact squared error of `w_amb` via Step 20's Parseval identity (finite sum term = 0!).
  have hsq_eq := norm_fullyDiscreteSynthL2ND_sub_sq hX hR hXsub hRL η (latticeCubeND d K) F_exact
  have hfin_zero : ∑ m ∈ latticeCubeND d K,
      ‖F_exact (latticeFreqND L m) - 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    simp [F_exact]
  rw [hfin_zero, mul_zero, zero_add] at hsq_eq
  set K1 : ℝ := ((K + 1 : ℕ) : ℝ)
  have hK1_pos : 0 < K1 := Nat.cast_pos.mpr (Nat.succ_pos K)
  have hratio_pos : 0 < K1 / L := div_pos hK1_pos hL
  have htail_le :
      L ^ d * ∑' m : Fin d → ℤ, ((latticeCubeND d K : Set (Fin d → ℤ))ᶜ).indicator
        (fun m => ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) m ≤
      (L ^ α * S_H / K1 ^ α) ^ 2 := by
    have hpt : ∀ m : Fin d → ℤ,
        ((latticeCubeND d K : Set (Fin d → ℤ))ᶜ).indicator
          (fun m => ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) m ≤
        ((L / K1) ^ (2 * α)) *
          (‖latticeFreqND L m‖ ^ (2 * α) *
            ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) := fun m => by
      by_cases hm : m ∈ latticeCubeND d K
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hm)]
        positivity
      · rw [Set.indicator_of_mem (Set.mem_compl hm)]
        have hnorm_ge : K1 / L ≤ ‖latticeFreqND L m‖ := by
          simpa [K1, Nat.cast_add, Nat.cast_one] using
            div_le_norm_latticeFreqND_of_notMem_latticeCubeND hL hm
        have hpow_ge : (K1 / L) ^ (2 * α) ≤ ‖latticeFreqND L m‖ ^ (2 * α) :=
          Real.rpow_le_rpow hratio_pos.le hnorm_ge (by positivity)
        have hprod_ge : 1 ≤ (L / K1) ^ (2 * α) * ‖latticeFreqND L m‖ ^ (2 * α) := by
          have h1 : (L / K1) ^ (2 * α) * (K1 / L) ^ (2 * α) = 1 := by
            rw [← Real.mul_rpow (div_nonneg hL.le hK1_pos.le) hratio_pos.le]
            have hinv : (L / K1) * (K1 / L) = 1 := by field_simp [hL.ne', hK1_pos.ne']
            rw [hinv, Real.one_rpow]
          calc (1 : ℝ) = (L / K1) ^ (2 * α) * (K1 / L) ^ (2 * α) := h1.symm
            _ ≤ (L / K1) ^ (2 * α) * ‖latticeFreqND L m‖ ^ (2 * α) :=
                mul_le_mul_of_nonneg_left hpow_ge (Real.rpow_nonneg (div_nonneg hL.le hK1_pos.le) _)
        calc ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2
            = 1 * ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 :=
              (one_mul _).symm
          _ ≤ ((L / K1) ^ (2 * α) * ‖latticeFreqND L m‖ ^ (2 * α)) *
                ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hprod_ge (sq_nonneg _)
          _ = (L / K1) ^ (2 * α) * (‖latticeFreqND L m‖ ^ (2 * α) *
                ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) := by ring
    have hind_sum : Summable (fun m : Fin d → ℤ =>
        ((latticeCubeND d K : Set (Fin d → ℤ))ᶜ).indicator
          (fun m => ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) m) :=
      Summable.of_nonneg_of_le
        (fun m => Set.indicator_nonneg (fun _ _ => sq_nonneg _) m) hpt
        (hsob_sum.mul_left _)
    have htsum_le := hind_sum.tsum_le_tsum hpt (hsob_sum.mul_left _)
    rw [tsum_mul_left] at htsum_le
    have hsq_rhs : (L / K1) ^ (2 * α) * S_H ^ 2 = (L ^ α * S_H / K1 ^ α) ^ 2 := by
      rw [div_pow, mul_pow, Real.div_rpow hL.le hK1_pos.le,
        mul_comm (2 : ℝ) α, Real.rpow_mul hL.le, Real.rpow_mul hK1_pos.le,
        Real.rpow_two, Real.rpow_two]
      ring
    calc L ^ d * ∑' m : Fin d → ℤ, ((latticeCubeND d K : Set (Fin d → ℤ))ᶜ).indicator
            (fun m => ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) m
        ≤ L ^ d * ((L / K1) ^ (2 * α) * ∑' m : Fin d → ℤ,
            ‖latticeFreqND L m‖ ^ (2 * α) *
              ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left htsum_le (by positivity)
      _ = (L / K1) ^ (2 * α) * (L ^ d * ∑' m : Fin d → ℤ,
            ‖latticeFreqND L m‖ ^ (2 * α) *
              ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) := by ring
      _ ≤ (L / K1) ^ (2 * α) * S_H ^ 2 :=
          mul_le_mul_of_nonneg_left hsob_le (Real.rpow_nonneg (div_nonneg hL.le hK1_pos.le) _)
      _ = (L ^ α * S_H / K1 ^ α) ^ 2 := hsq_rhs
  have hw_le : ‖w_amb - contrastExtL2ND hX hR hXsub η‖ ≤ L ^ α * S_H / K1 ^ α := by
    have hsq_le : ‖w_amb - contrastExtL2ND hX hR hXsub η‖ ^ 2 ≤ (L ^ α * S_H / K1 ^ α) ^ 2 := by
      simpa [w_amb, F_exact] using hsq_eq.le.trans htail_le
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt
  exact (hmin.trans hproj_le).trans hw_le

end ConcreteGalerkinLatticeSubspace

/-!
## Section 3: End-to-End 100% Finite-Dimensional Two-Stage Nonlinear Diffraction Tomography
-/

section EndToEndFiniteDimGalerkinND

/-- **Explicit 100% Finite-Dimensional, 100% Integral-Free, 100% `Ring.inverse`-Free Two-Stage
Nonlinear Diffraction Tomography Reconstructor (`∀ d ≥ 3`):**
1. **Stage 1 (Fully Discrete Finite-Sum 2D DFT × `d`-Dim Lattice FFT):**
   evaluates `η_coarse := projectToSupportedL2 hX (fullyDiscreteClosedFormReconND ...)` using ZERO
   continuous integrals and ZERO measurability hypotheses on `A_noisy`;
2. **Stage 2 (`n`-Step Finite-Dimensional Projected Galerkin–Neumann Gauss–Newton):**
   iterates strictly inside `V_{K₂} ⊂ SupportedL2 X hX` (`dim V_{K₂} ≤ (2 K₂ + 1)^d`) using ONLY
   the finite `N_mat`-term polynomial solver `galerkinJacobianPolySolver` (ZERO `Ring.inverse`).
-/
def twoStageFiniteDimGalerkinReconND {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    {L : ℝ} (hL : 0 < L) (k s : ℝ) (K₁ K₂ N_mat N₁ N₂ : ℕ)
    (A_noisy : Rd d → ℝ → ℝ → ℂ) (ϕ_data : ι → L2R d) (n : ℕ) :
    SupportedL2 X hX :=
  let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
  let K_pg := multiAnglePapoulisGerchbergCLMND hX Y hY hT
  let P_K2 := galerkinLatticeProjND hX hL K₂
  let η_coarse :=
    projectToSupportedL2 hX (fullyDiscreteClosedFormReconND hd hL k s K₁ N₁ N₂ A_noisy)
  galerkinGaussNewtonIter S K_pg P_K2 N_mat ϕ_data η_coarse n

/-- **END-TO-END 100% FINITE-DIMENSIONAL, INTEGRAL-FREE, `Ring.inverse`-FREE TWO-STAGE NONLINEAR
DIFFRACTION TOMOGRAPHY THEOREM (`∀ d ≥ 3`):**
For EVERY dimension `d ≥ 3`, EVERY nonempty finite FUP-regularized multi-angle sensor array
`[Fintype ι] [Nonempty ι]`, EVERY bounded measurable scatterer `X ⊆ closedBall 0 R`, EVERY nonzero
wavenumber `k ≠ 0`, EVERY enclosing box `L > 2 R`, EVERY periodic `H^α(Q_L)` contrast `η ∈ L^∞(X)`,
EVERY completely arbitrary raw lookup table `A_noisy : Rd d → ℝ → ℝ → ℂ` (ZERO measurability!),
EVERY Galerkin lattice resolution `K₂ ≥ K₁(δ)`, EVERY polynomial matrix-inversion order `N_mat ≥ 1`,
and EVERY Stage-2 noisy measurement `ϕ_δ` (`‖ϕ_δ - Φ(η_*)‖ ≤ δ_gn`) satisfying the combined
discretization + noise admissibility threshold:
1. **Explicit Finite Dimension & Strict Subspace Invariance:**
   `finrank ℂ V_{K₂} ≤ (2 K₂ + 1)^d` and `∀ n, η_n ∈ V_{K₂}`;
2. **Polylogarithmic Stage-1 Measurement Complexity & Automatic Basin Capture:**
   `(2 K₁ + 1)^d · M₁ · M₂ ≤ C_tot · (log(1/δ))^{1 + d/(2α+d)}` and `‖η_0 - η_*‖ ≤ ρ₀ ≤ R_b / 2`;
3. **Uniform All-`n` Contraction to Optimal Linear + Galerkin Discretization Floor:**
   `‖η_n - η_*‖ ≤ (1/2)^n · ρ₀ + 2 (1 + 2 κ M_D) L^α S_H / (K₂ + 1)^α + 4 κ δ_gn`;
4. **Explicit `O(log(1 / floor))` Iteration Complexity:**
   for `n ≥ ⌈log₂(ρ₀ / floor)⌉`,
   `‖η_n - η_*‖ ≤ 3 (1 + 2 κ M_D) L^α S_H / (K₂ + 1)^α + 6 κ δ_gn`! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem twoStage_finiteDimGalerkin_diffraction_tomography_ND {d : ℕ} {ι : Type*} [Fintype ι]
    [Nonempty ι] (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {M_η α S_H : ℝ} (hM_η : 0 ≤ M_η) (hα : 0 < α) (hSH : 0 ≤ S_H) :
    let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
    let κ := Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹
    let M_D := 4 * ‖S.M‖ * ‖S.u₀‖
    let hL : 0 < L := by linarith
    ∃ R_b : ℝ, 0 < R_b ∧
      0 < twoStageFullyDiscreteWarmStartThresholdND d X R k L M_η α S_H R_b ∧
      ∀ (η : LInfRd d X), ‖η‖ ≤ M_η →
        ‖lInfToSupportedL2ND hX hR hXsub η‖ ≤ R_b / 2 →
        Summable (fun m : Fin d → ℤ =>
          ‖latticeFreqND L m‖ ^ (2 * α) *
            ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) →
        (L ^ d * ∑' m : Fin d → ℤ,
          ‖latticeFreqND L m‖ ^ (2 * α) *
            ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤ S_H ^ 2) →
        ∀ {δ : ℝ}, 0 < δ →
          δ ≤ twoStageFullyDiscreteWarmStartThresholdND d X R k L M_η α S_H R_b →
        ∀ (A_noisy : Rd d → ℝ → ℝ → ℂ),
          (∀ (hs : 0 < realSphereReconScaleND R k δ),
            ∀ m ∈ latticeCubeND d (fullyDiscreteSpatialOrderND d R k L α δ),
            ∀ j ∈ Finset.range (dftGrid1ND R k δ), ∀ ℓ ∈ Finset.range (dftGrid2ND R k δ),
              ‖A_noisy (latticeFreqND L m) (dftNode (dftGrid1ND R k δ) j)
                  (dftNode (dftGrid2ND R k δ) ℓ) -
                scatteringAmpRealND k η
                  (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • latticeFreqND L m) k η hs hRL)
                  (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • latticeFreqND L m))
                    (dftNode (dftGrid1ND R k δ) j) (dftNode (dftGrid2ND R k δ) ℓ))‖ ≤ δ) →
        ∀ (K₂ N_mat : ℕ),
          fullyDiscreteSpatialOrderND d R k L α δ ≤ K₂ → 1 ≤ N_mat →
        ∀ (ϕ_δ : ι → L2R d) (δ_gn : ℝ),
          0 ≤ δ_gn →
          2 * (1 + 2 * κ * M_D) * (L ^ α * S_H / ((K₂ + 1 : ℕ) : ℝ) ^ α) +
            4 * κ * δ_gn ≤ R_b / 2 →
          ‖ϕ_δ - S.forwardMap (lInfToSupportedL2ND hX hR hXsub η)‖ ≤ δ_gn →
          let s := realSphereReconScaleND R k δ
          let N₁ := realSphereReconOrder1ND R k δ
          let N₂ := realSphereReconOrder2ND R k δ
          let K₁ := fullyDiscreteSpatialOrderND d R k L α δ
          let ρ₀ := fullyDiscreteReconLogConstND d X R k L M_η α S_H *
            (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ))))
          let η_star := lInfToSupportedL2ND hX hR hXsub η
          let ε_K2 := L ^ α * S_H / ((K₂ + 1 : ℕ) : ℝ) ^ α
          let floor := (1 + 2 * κ * M_D) * ε_K2 + 2 * κ * δ_gn
          let recon := twoStageFiniteDimGalerkinReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
            (hnorm.trans_lt hα1) hL k s K₁ K₂ N_mat N₁ N₂ A_noisy ϕ_δ
          (Module.finrank ℂ (galerkinLatticeSubspaceND hX hL K₂) ≤ (2 * K₂ + 1) ^ d ∧
            ∀ n : ℕ, recon n ∈ galerkinLatticeSubspaceND hX hL K₂) ∧
          ((((latticeCubeND d K₁).card * (dftGrid1ND R k δ * dftGrid2ND R k δ) : ℕ) : ℝ) ≤
              fullyDiscreteTotalSamplesConstND d R k L α *
                (Real.log (1 / δ)) ^ (1 + (d : ℝ) / (2 * α + (d : ℝ))) ∧
            ‖recon 0 - η_star‖ ≤ ρ₀ ∧ ρ₀ ≤ R_b / 2) ∧
          (∀ n : ℕ, ‖recon n - η_star‖ ≤
              (1 / 2 : ℝ) ^ n * ρ₀ + 2 * (1 + 2 * κ * M_D) * ε_K2 + 4 * κ * δ_gn) ∧
          (0 < floor → ∀ n : ℕ,
            Nat.ceil (Real.log (ρ₀ / floor) / Real.log 2) ≤ n →
            ‖recon n - η_star‖ ≤ 3 * (1 + 2 * κ * M_D) * ε_K2 + 6 * κ * δ_gn) := by
  intro S κ M_D hL
  have hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1 :=
    hnorm.trans_lt hα1
  let K_pg := multiAnglePapoulisGerchbergCLMND hX Y hY hT
  have hleft : ∀ x : SupportedL2 X hX, K_pg (S.firstBorn x) = x :=
    multiAnglePapoulisGerchbergCLMND_leftInverse (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY
      hXsub hT
  have hK_le : ‖K_pg‖ ≤ κ := norm_multiAnglePapoulisGerchbergCLMND_le hX Y hY hnorm hα1
  obtain ⟨R_b, hRb_pos, href⟩ := exists_galerkinGaussNewton_warmStart_refinement S K_pg hleft hK_le
  refine ⟨R_b, hRb_pos, twoStageFullyDiscreteWarmStartThresholdND_pos d X R k L M_η α S_H R_b, ?_⟩
  intro η hη hη_half hsob_sum hsob_le δ hδ_pos hδ_le A_noisy hnoise K₂ N_mat hK_le' hN_mat
    ϕ_δ δ_gn hδ_gn hfl_half hgn_noise s N₁ N₂ K₁ ρ₀ η_star ε_K2 floor recon
  have hδ_fd : δ ≤ fullyDiscreteReconThresholdND d R k L M_η α := hδ_le.trans (min_le_left _ _)
  obtain ⟨hcomp, hL2⟩ := fullyDiscreteClosedFormReconND_log_rate hd hX hR hXsub hk hRL η hM_η hη
    hα hSH hsob_sum hsob_le hδ_pos hδ_fd A_noisy hnoise
  let η_coarse :=
    projectToSupportedL2 hX (fullyDiscreteClosedFormReconND hd hL k s K₁ N₁ N₂ A_noisy)
  have hfix : galerkinLatticeProjND hX hL K₂ η_coarse = η_coarse :=
    galerkinLatticeProjND_stage1_eq_self hd hX hL k s hK_le' N₁ N₂ A_noisy
  have hinit_raw : ‖η_coarse - η_star‖ ≤ ρ₀ :=
    (norm_projectToSupportedL2_sub_lInfToSupportedL2ND_le hX hR hXsub _ η).trans hL2
  have hinit : ‖galerkinLatticeProjND hX hL K₂ η_coarse - η_star‖ ≤ ρ₀ := by
    rwa [hfix]
  have hρ₀_le : ρ₀ ≤ R_b / 2 :=
    fullyDiscreteReconLogConstND_mul_rpow_le_half_Rb X hR hk hRL hM_η hα hSH hRb_pos hδ_pos hδ_le
  have hproj_err : ‖η_star - galerkinLatticeProjND hX hL K₂ η_star‖ ≤ ε_K2 :=
    norm_sub_galerkinLatticeProjND_le hX hR hXsub hRL η hα hSH hsob_sum hsob_le K₂
  have hεK2_nn : 0 ≤ ε_K2 := by
    dsimp only [ε_K2]
    have hK21 : 0 < ((K₂ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K₂)
    positivity
  obtain ⟨hinv, hrate, hiter⟩ := href (galerkinLatticeProjND hX hL K₂)
    (galerkinLatticeProjND_idem hX hL K₂) (norm_galerkinLatticeProjND_le_one hX hL K₂)
    N_mat hN_mat η_star η_coarse ρ₀ ε_K2 δ_gn ϕ_δ hεK2_nn hδ_gn hη_half hinit hρ₀_le
    hproj_err hgn_noise hfl_half
  have hmem_all : ∀ n : ℕ, recon n ∈ galerkinLatticeSubspaceND hX hL K₂ := fun n =>
    (galerkinLatticeSubspaceND hX hL K₂).starProjection_eq_self_iff.mp (hinv n)
  exact ⟨⟨finrank_galerkinLatticeSubspaceND_le hX hL K₂, hmem_all⟩,
    ⟨hcomp, hinit, hρ₀_le⟩, hrate, hiter⟩

/-- **Noise-Balanced Optimal Galerkin Lattice Order `K₂*(δ, δ_gn)`:**
balances the Galerkin truncation error `(1 + 2 κ M_D) L^α S_H / (K₂ + 1)^α` against Stage 2's
linear noise floor `2 κ δ_gn`:
`K₂* = max(K₁(δ), ⌈L · ((1 + 2 κ M_D) S_H / (2 κ δ_gn))^{1/α}⌉)`. -/
def galerkinNoiseBalancedOrderND (d : ℕ) (R k L α S_H κ M_D δ δ_gn : ℝ) : ℕ :=
  max (fullyDiscreteSpatialOrderND d R k L α δ)
    (Nat.ceil (L * ((1 + 2 * κ * M_D) * S_H / (2 * κ * δ_gn)) ^ (1 / α)))

theorem galerkinNoiseBalancedOrderND_error_le {d : ℕ} {R k L α S_H κ M_D δ δ_gn : ℝ}
    (hL : 0 < L) (hα : 0 < α) (hSH : 0 ≤ S_H) (hκ : 0 < κ) (hMD : 0 ≤ M_D) (hδ_gn : 0 < δ_gn) :
    (1 + 2 * κ * M_D) *
      (L ^ α * S_H / ((galerkinNoiseBalancedOrderND d R k L α S_H κ M_D δ δ_gn + 1 : ℕ) : ℝ) ^ α) ≤
      2 * κ * δ_gn := by
  set K₂ := galerkinNoiseBalancedOrderND d R k L α S_H κ M_D δ δ_gn
  have hK21_pos : 0 < ((K₂ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K₂)
  set C := 1 + 2 * κ * M_D
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  set D := 2 * κ * δ_gn
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hceil_le : L * (C * S_H / D) ^ (1 / α) ≤ ((K₂ + 1 : ℕ) : ℝ) := by
    have h1 : L * (C * S_H / D) ^ (1 / α) ≤
        (Nat.ceil (L * (C * S_H / D) ^ (1 / α)) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (L * (C * S_H / D) ^ (1 / α)) ≤ K₂ := le_max_right _ _
    have h3 : (K₂ : ℝ) ≤ ((K₂ + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact h1.trans ((Nat.cast_le.mpr h2).trans h3)
  have hpow_le : L ^ α * (C * S_H / D) ≤ ((K₂ + 1 : ℕ) : ℝ) ^ α := by
    have hbase_nn : 0 ≤ L * (C * S_H / D) ^ (1 / α) := by
      have hfrac_nn : 0 ≤ C * S_H / D := by positivity
      exact mul_nonneg hL.le (Real.rpow_nonneg hfrac_nn _)
    have h := Real.rpow_le_rpow hbase_nn hceil_le hα.le
    rw [Real.mul_rpow hL.le (Real.rpow_nonneg (by positivity : 0 ≤ C * S_H / D) _),
      ← Real.rpow_mul (by positivity : 0 ≤ C * S_H / D),
      one_div_mul_cancel hα.ne', Real.rpow_one] at h
    exact h
  have hKpow_pos : 0 < ((K₂ + 1 : ℕ) : ℝ) ^ α := Real.rpow_pos_of_pos hK21_pos α
  have hmul : C * (L ^ α * S_H) ≤ D * ((K₂ + 1 : ℕ) : ℝ) ^ α := by
    have h1 := mul_le_mul_of_nonneg_left hpow_le hD_pos.le
    have hlhs : D * (L ^ α * (C * S_H / D)) = C * (L ^ α * S_H) := by
      field_simp [hD_pos.ne']
    rwa [hlhs] at h1
  calc C * (L ^ α * S_H / ((K₂ + 1 : ℕ) : ℝ) ^ α)
      = C * (L ^ α * S_H) / ((K₂ + 1 : ℕ) : ℝ) ^ α := by ring
    _ ≤ D * ((K₂ + 1 : ℕ) : ℝ) ^ α / ((K₂ + 1 : ℕ) : ℝ) ^ α :=
        div_le_div_of_nonneg_right hmul hKpow_pos.le
    _ = D := mul_div_cancel_right₀ D hKpow_pos.ne'

/-- **COROLLARY — PURE OPTIMAL LINEAR NOISE FLOOR `≤ 10 κ δ_gn` FROM A 100% FINITE-DIMENSIONAL,
100% INTEGRAL-FREE, 100% `Ring.inverse`-FREE SOLVER (`∀ d ≥ 3`):**
choosing the explicit noise-balanced Galerkin resolution `K₂* = galerkinNoiseBalancedOrderND ...`,
ANY polynomial matrix-inversion order `N_mat ≥ 1`, and `n ≥ ⌈log₂(ρ₀ / (2 κ δ_gn))⌉` iterations
recovers the nonlinear scatterer strictly inside `V_{K₂*}` to the **pure optimal linear noise floor
`‖η_n - η_*‖ ≤ 10 κ δ_gn`** whenever `0 < δ_gn` and `8 κ δ_gn ≤ R_b / 2`! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem twoStage_finiteDimGalerkin_optimal_linear_floor_ND {d : ℕ} {ι : Type*} [Fintype ι]
    [Nonempty ι] (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {M_η α S_H : ℝ} (hM_η : 0 ≤ M_η) (hα : 0 < α) (hSH : 0 ≤ S_H) :
    let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
    let κ := Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹
    let M_D := 4 * ‖S.M‖ * ‖S.u₀‖
    let hL : 0 < L := by linarith
    ∃ R_b : ℝ, 0 < R_b ∧
      0 < twoStageFullyDiscreteWarmStartThresholdND d X R k L M_η α S_H R_b ∧
      ∀ (η : LInfRd d X), ‖η‖ ≤ M_η →
        ‖lInfToSupportedL2ND hX hR hXsub η‖ ≤ R_b / 2 →
        Summable (fun m : Fin d → ℤ =>
          ‖latticeFreqND L m‖ ^ (2 * α) *
            ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) →
        (L ^ d * ∑' m : Fin d → ℤ,
          ‖latticeFreqND L m‖ ^ (2 * α) *
            ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤ S_H ^ 2) →
        ∀ {δ : ℝ}, 0 < δ →
          δ ≤ twoStageFullyDiscreteWarmStartThresholdND d X R k L M_η α S_H R_b →
        ∀ (A_noisy : Rd d → ℝ → ℝ → ℂ),
          (∀ (hs : 0 < realSphereReconScaleND R k δ),
            ∀ m ∈ latticeCubeND d (fullyDiscreteSpatialOrderND d R k L α δ),
            ∀ j ∈ Finset.range (dftGrid1ND R k δ), ∀ ℓ ∈ Finset.range (dftGrid2ND R k δ),
              ‖A_noisy (latticeFreqND L m) (dftNode (dftGrid1ND R k δ) j)
                  (dftNode (dftGrid2ND R k δ) ℓ) -
                scatteringAmpRealND k η
                  (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • latticeFreqND L m) k η hs hRL)
                  (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • latticeFreqND L m))
                    (dftNode (dftGrid1ND R k δ) j) (dftNode (dftGrid2ND R k δ) ℓ))‖ ≤ δ) →
        ∀ (N_mat : ℕ), 1 ≤ N_mat →
        ∀ (ϕ_δ : ι → L2R d) (δ_gn : ℝ),
          0 < δ_gn → 8 * κ * δ_gn ≤ R_b / 2 →
          ‖ϕ_δ - S.forwardMap (lInfToSupportedL2ND hX hR hXsub η)‖ ≤ δ_gn →
          let s := realSphereReconScaleND R k δ
          let N₁ := realSphereReconOrder1ND R k δ
          let N₂ := realSphereReconOrder2ND R k δ
          let K₁ := fullyDiscreteSpatialOrderND d R k L α δ
          let K₂ := galerkinNoiseBalancedOrderND d R k L α S_H κ M_D δ δ_gn
          let ρ₀ := fullyDiscreteReconLogConstND d X R k L M_η α S_H *
            (Real.log (1 / δ)) ^ (-(α / (2 * α + (d : ℝ))))
          let η_star := lInfToSupportedL2ND hX hR hXsub η
          let recon := twoStageFiniteDimGalerkinReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
            (hnorm.trans_lt hα1) hL k s K₁ K₂ N_mat N₁ N₂ A_noisy ϕ_δ
          (Module.finrank ℂ (galerkinLatticeSubspaceND hX hL K₂) ≤ (2 * K₂ + 1) ^ d ∧
            ∀ n : ℕ, recon n ∈ galerkinLatticeSubspaceND hX hL K₂) ∧
          (∀ n : ℕ, Nat.ceil (Real.log (ρ₀ / (2 * κ * δ_gn)) / Real.log 2) ≤ n →
            ‖recon n - η_star‖ ≤ 10 * κ * δ_gn) := by
  intro S κ M_D hL
  obtain ⟨R_b, hRb_pos, hth_pos, hmain⟩ :=
    twoStage_finiteDimGalerkin_diffraction_tomography_ND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
      hnorm hα1 hk hRL hM_η hα hSH
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have h1α : 0 < 1 - α_fup := sub_pos.mpr hα1
    positivity
  have hMD_nn : 0 ≤ M_D := by dsimp only [M_D]; positivity
  refine ⟨R_b, hRb_pos, hth_pos, ?_⟩
  intro η hη hη_half hsob_sum hsob_le δ hδ_pos hδ_le A_noisy hnoise N_mat hN_mat ϕ_δ δ_gn
    hδ_gn_pos h8κ hgn_noise s N₁ N₂ K₁ K₂ ρ₀ η_star recon
  have hK_le : K₁ ≤ K₂ := le_max_left _ _
  have hbal := galerkinNoiseBalancedOrderND_error_le (d := d) (R := R) (k := k) (δ := δ)
    hL hα hSH hκ_pos hMD_nn hδ_gn_pos
  have hfl_half : 2 * (1 + 2 * κ * M_D) * (L ^ α * S_H / ((K₂ + 1 : ℕ) : ℝ) ^ α) +
      4 * κ * δ_gn ≤ R_b / 2 := by
    have h1 : 2 * (1 + 2 * κ * M_D) * (L ^ α * S_H / ((K₂ + 1 : ℕ) : ℝ) ^ α) ≤ 4 * κ * δ_gn := by
      linarith
    linarith
  obtain ⟨hdim_mem, hcomp_init, hrate, _⟩ :=
    hmain η hη hη_half hsob_sum hsob_le hδ_pos hδ_le A_noisy hnoise K₂ N_mat hK_le hN_mat
      ϕ_δ δ_gn hδ_gn_pos.le hfl_half hgn_noise
  refine ⟨hdim_mem, fun n hn => ?_⟩
  have hρ₀_nn : 0 ≤ ρ₀ := (norm_nonneg (recon 0 - η_star)).trans hcomp_init.2.1
  have hhalf := half_pow_mul_le_of_ceil_log2 hρ₀_nn (by positivity : 0 < 2 * κ * δ_gn) hn
  have hr := hrate n
  linarith

end EndToEndFiniteDimGalerkinND

end MathlibExt.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND
