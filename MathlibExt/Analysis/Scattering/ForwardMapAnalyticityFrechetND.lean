/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
public import MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
public import MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND

/-!
# Analyticity, Exact Fréchet Calculus & Condition-Number Sharpness of Nonlinear Scattering Maps

Track A Central Spine **Step 11**: establishes full Banach-space analyticity, exact Fréchet
derivatives, closed-form Inverse Born Jacobian inversion, and the sharp forward-vs-inverse
condition-number dichotomy separating super-resolved Born–FUP tomography from physical
`S^{d-1} × S^{d-1}` far-field scattering across all spatial dimensions `d ≥ 3`:

## Main Results

1. **Lippmann–Schwinger Neumann Resolvent, Analyticity & Exact Fréchet Calculus (`Section 1`):**
   - `lsResolvent S η := Ring.inverse (1 - S.G η)` satisfies `(1 - S.G η) * R(η) = 1`,
     `R(η) * (1 - S.G η) = 1`, `R(η) u₀ = S.totalField η`, and `‖R(η)‖ ≤ (1 - ‖S.G‖ ‖η‖)⁻¹`
     whenever `‖S.G‖ * ‖η‖ < 1`.
   - `analyticAt_lsResolvent`, `analyticAt_totalField`, `analyticAt_forwardMap`,
     `contDiffAt_totalField`, `contDiffAt_forwardMap`: the Lippmann–Schwinger field map `η ↦ u(η)`
     and nonlinear forward scattering map `η ↦ Φ(η)` are **analytic (`AnalyticAt 𝕜`) and `C^∞`
     (`ContDiffAt 𝕜 ⊤`)** on the open convergence ball `{η | ‖S.G‖ * ‖η‖ < 1}`.
   - `totalFieldDeriv`, `forwardMapDeriv`: explicit closed-form Fréchet derivatives
     `Du(η)[h] = R(η)(G(h) u(η))` and `DΦ(η)[h] = M(h) u(η) + M(η) (R(η)(G(h) u(η)))`,
     with exact first-Born linearization `forwardMapDeriv S 0 = S.firstBorn`, explicit quadratic
     `O(‖h‖²)` Taylor remainder bounds (`norm_totalField_taylor_remainder_le`,
     `norm_forwardMap_taylor_remainder_le`), `hasFDerivAt_totalField`, `hasFDerivAt_forwardMap`,
     and explicit Jacobian Lipschitz continuity (`norm_forwardMapDeriv_sub_le`).
2. **Closed-Form Inverse Born Fréchet Derivative & Local Jacobian Inversion (`Section 2`):**
   - `invBornSum_zero`, `norm_invBornSum_sub_K_le`, `hasFDerivAt_invBornSum_zero`: the closed-form
     Inverse Born Series `R(ϕ) = S.invBornSum K ϕ` satisfies `R(0) = 0`, explicit quadratic
     nonlinear correction `‖R(ϕ) - K ϕ‖ = O(‖ϕ‖²)`, and exact Fréchet derivative
     `HasFDerivAt (S.invBornSum K) K 0`!
   - `fderiv_invBornSum_comp_forwardMap_zero`: exact Inverse-Function-Theorem Jacobian identity
     `(fderiv 𝕜 (S.invBornSum K) 0).comp (fderiv 𝕜 S.forwardMap 0) = id`.
   - `forwardMapDeriv_left_invertible_near_zero`: closed-form Neumann left inverse `J_inv(η)` of
     the nonlinear Fréchet Jacobian `DΦ(η)` (`J_inv(η) ∘ DΦ(η) = id`) at every contrast `η` with
     `‖K‖ * ‖DΦ(η) - S.firstBorn‖ < 1`.
3. **Concrete 3D Outgoing Helmholtz & All-`d ≥ 1` Riesz–Helmholtz Fréchet Instantiations
   (`Section 3`):**
   - Instantiates Sections 1–2 for both `multiAngleHelmholtz3DSystem` and
     `multiAngleRieszNDSystem`, certifying `AnalyticAt ℂ`, `ContDiffAt ℂ ⊤`, `DΦ(0) = firstBorn`,
     `DR(0) = multiAnglePapoulisGerchbergCLM(ND)`, and finite inverse condition number
     `‖DR(0)‖ ≤ √|ι| (1 - α_fup)⁻¹`.
4. **Sharp Forward-vs-Inverse Condition-Number Dichotomy (`∀ d ≥ 3`) & Capstone (`Section 4`):**
   - **Well-Posed Born–FUP Super-Resolution:** `‖DΦ(0)‖ ≤ 1`, `‖DR(0)‖ ≤ √|ι| (1 - α_fup)⁻¹`,
     and `‖η‖ ≤ √|ι| (1 - α_fup)⁻¹ ‖DΦ(0) η‖` on all of `SupportedL2 X hX`.
   - **Infinite Physical `S^{d-1} × S^{d-1}` Far-Field Condition Number (`∀ d ≥ 3`):** using
     constructive `C_c^∞(B_R)` modulated bumps (`MandacheLogStabilityOptimalityND`), for EVERY
     `ε > 0` constructs a strictly nonzero `η ∈ C_c^∞(B_R)` with
     `sup_{ω, θ ∈ S^{d-1}} ‖A_Born(k, η)(ω, θ)‖ < ε * ‖η‖_{L²}`
     (`physical_farField_unbounded_condition_number_ND`), and proves **no Lipschitz (in particular
     no bounded linear) inverse** can exist on physical `S^{d-1} × S^{d-1}` far-field data
     (`no_lipschitz_inverse_for_physical_farField_ND`).
   - `forwardMap_analyticity_frechet_condition_dichotomy_capstone_ND`: flagship capstone uniting
     Sections 1–4 under standard Lean axioms only.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND

open Filter Topology Metric Set MeasureTheory FourierTransform
open scoped ENNReal NNReal RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.MandacheLogStabilityOptimalityND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND

/-! ### Section 1: Lippmann–Schwinger Neumann Resolvent, Analyticity & Exact Fréchet Calculus -/

section AbstractBanachAnalyticityFrechet

variable {𝕜 E U F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The Lippmann–Schwinger Neumann resolvent operator `R(η) = (I - G(η))⁻¹ ∈ B(U)`. -/
def lsResolvent (S : LippmannSchwingerSystem 𝕜 E U F) (η : E) : U →L[𝕜] U :=
  Ring.inverse (1 - S.G η)

/-- Explicit Fréchet derivative of the Lippmann–Schwinger total wavefield:
`Du(η)[h] = (I - G(η))⁻¹ (G(h) u(η))`. -/
def totalFieldDeriv (S : LippmannSchwingerSystem 𝕜 E U F) (η : E) : E →L[𝕜] U :=
  (lsResolvent S η).comp ((ContinuousLinearMap.apply 𝕜 U (S.totalField η)).comp S.G)

/-- Explicit Fréchet derivative of the nonlinear forward scattering map:
`DΦ(η)[h] = M(h) u(η) + M(η) (Du(η)[h])`. -/
def forwardMapDeriv (S : LippmannSchwingerSystem 𝕜 E U F) (η : E) : E →L[𝕜] F :=
  (ContinuousLinearMap.apply 𝕜 F (S.totalField η)).comp S.M +
    (S.M η).comp (totalFieldDeriv S η)

@[simp] theorem totalFieldDeriv_apply (S : LippmannSchwingerSystem 𝕜 E U F) (η h : E) :
    totalFieldDeriv S η h = lsResolvent S η (S.G h (S.totalField η)) := rfl

@[simp] theorem forwardMapDeriv_apply (S : LippmannSchwingerSystem 𝕜 E U F) (η h : E) :
    forwardMapDeriv S η h = S.M h (S.totalField η) + S.M η (totalFieldDeriv S η h) := rfl

lemma norm_G_lt_one (S : LippmannSchwingerSystem 𝕜 E U F) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < 1) : ‖S.G η‖ < 1 :=
  (S.G.le_opNorm η).trans_lt hη

lemma isUnit_one_sub_G [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < 1) : IsUnit (1 - S.G η) :=
  (Units.oneSub (S.G η) (norm_G_lt_one S hη)).isUnit

theorem one_sub_G_mul_lsResolvent [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < 1) :
    (1 - S.G η) * lsResolvent S η = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_one_sub_G S hη)

theorem lsResolvent_mul_one_sub_G [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < 1) :
    lsResolvent S η * (1 - S.G η) = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_one_sub_G S hη)

/-- On `{‖S.G‖ * ‖η‖ < 1}`, `lsResolvent S η S.u₀` equals the exact Lippmann–Schwinger
`S.totalField η`. -/
theorem lsResolvent_apply_u0_eq_totalField [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F)
    {η : E} (hη : ‖S.G‖ * ‖η‖ < 1) :
    lsResolvent S η S.u₀ = S.totalField η := by
  refine S.lippmannSchwinger_unique hη ?_
  have h1 : ((1 - S.G η) * lsResolvent S η) S.u₀ = S.u₀ := by
    rw [one_sub_G_mul_lsResolvent S hη]
    rfl
  change lsResolvent S η S.u₀ - S.G η (lsResolvent S η S.u₀) = S.u₀ at h1
  calc lsResolvent S η S.u₀
      = (lsResolvent S η S.u₀ - S.G η (lsResolvent S η S.u₀)) + S.G η (lsResolvent S η S.u₀) := by
        abel
    _ = S.u₀ + S.G η (lsResolvent S η S.u₀) := by rw [h1]

/-- Explicit operator norm bound on the Lippmann–Schwinger Neumann resolvent:
`‖(I - G(η))⁻¹‖ ≤ (1 - ‖G‖ ‖η‖)⁻¹`. -/
theorem norm_lsResolvent_le [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < 1) :
    ‖lsResolvent S η‖ ≤ (1 - ‖S.G‖ * ‖η‖)⁻¹ := by
  have hGη : ‖S.G η‖ < 1 := norm_G_lt_one S hη
  have hpow : ∀ n : ℕ, ‖(S.G η) ^ n‖ ≤ ‖S.G η‖ ^ n := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, pow_zero]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
  have hgeom : Summable (fun n : ℕ => ‖S.G η‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg _) hGη
  have hnorm_sum : Summable (fun n : ℕ => ‖(S.G η) ^ n‖) :=
    hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) hpow
  have htsum : lsResolvent S η = ∑' n : ℕ, (S.G η) ^ n := by
    unfold lsResolvent
    rw [NormedRing.inverse_one_sub (S.G η) hGη]
    rfl
  have h1 : ‖lsResolvent S η‖ ≤ (1 - ‖S.G η‖)⁻¹ := by
    rw [htsum]
    calc ‖∑' n : ℕ, (S.G η) ^ n‖
        ≤ ∑' n : ℕ, ‖(S.G η) ^ n‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' n : ℕ, ‖S.G η‖ ^ n := hnorm_sum.tsum_le_tsum hpow hgeom
      _ = (1 - ‖S.G η‖)⁻¹ := tsum_geometric_of_lt_one (norm_nonneg _) hGη
  have hpos : 0 < 1 - ‖S.G‖ * ‖η‖ := sub_pos.mpr hη
  have hle : 1 - ‖S.G‖ * ‖η‖ ≤ 1 - ‖S.G η‖ := by linarith [S.G.le_opNorm η]
  exact h1.trans (inv_anti₀ hpos hle)

/-- `lsResolvent S 0 = 1` (identity operator on `U`). -/
@[simp] theorem lsResolvent_zero (S : LippmannSchwingerSystem 𝕜 E U F) :
    lsResolvent S 0 = 1 := by
  unfold lsResolvent
  simp only [map_zero, sub_zero, Ring.inverse_one]

/-- `S.totalField 0 = S.u₀`. -/
@[simp] theorem totalField_zero [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F) :
    S.totalField 0 = S.u₀ := by
  have h0 : ‖S.G‖ * ‖(0 : E)‖ < 1 := by simp
  rw [← lsResolvent_apply_u0_eq_totalField S h0, lsResolvent_zero]
  rfl

/-- `S.forwardMap 0 = 0`. -/
@[simp] theorem forwardMap_zero (S : LippmannSchwingerSystem 𝕜 E U F) :
    S.forwardMap 0 = 0 := by
  unfold forwardMap
  simp

/-- **Exact First-Born Linearization:** at zero contrast `η = 0`, the nonlinear Fréchet Jacobian
`forwardMapDeriv S 0` equals the first-Born operator `S.firstBorn` identically! -/
@[simp] theorem forwardMapDeriv_zero [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F) :
    forwardMapDeriv S 0 = S.firstBorn := by
  ext h
  simp only [forwardMapDeriv_apply, totalField_zero, map_zero, zero_apply, add_zero,
    firstBorn_apply]

/-- **Banach-Space Analyticity of the Neumann Resolvent `η ↦ (I - G(η))⁻¹`:** -/
theorem analyticAt_lsResolvent [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < 1) :
    AnalyticAt 𝕜 (lsResolvent S) η := by
  have hu : IsUnit (1 - S.G η) := isUnit_one_sub_G S hη
  have hinv : AnalyticAt 𝕜 (Ring.inverse : (U →L[𝕜] U) → (U →L[𝕜] U)) (1 - S.G η) := by
    simpa only [IsUnit.unit_spec] using analyticAt_inverse (𝕜 := 𝕜) hu.unit
  have hlin : AnalyticAt 𝕜 (fun x : E => (1 : U →L[𝕜] U) - S.G x) η :=
    analyticAt_const.sub (S.G.analyticAt η)
  exact AnalyticAt.comp (g := Ring.inverse) (f := fun x : E => (1 : U →L[𝕜] U) - S.G x) hinv hlin

private lemma eventually_norm_G_mul_lt_one (S : LippmannSchwingerSystem 𝕜 E U F) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < 1) :
    ∀ᶠ x in 𝓝 η, ‖S.G‖ * ‖x‖ < 1 := by
  have hcont : Continuous (fun x : E => ‖S.G‖ * ‖x‖) := continuous_const.mul continuous_norm
  exact (hcont.tendsto η).eventually (gt_mem_nhds hη)

/-- **Banach-Space Analyticity of the Lippmann–Schwinger Total Field `η ↦ u(η)`:** -/
theorem analyticAt_totalField [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < 1) :
    AnalyticAt 𝕜 S.totalField η := by
  have hres : AnalyticAt 𝕜 (fun x : E => lsResolvent S x S.u₀) η :=
    ((ContinuousLinearMap.apply 𝕜 U S.u₀).analyticAt (lsResolvent S η)).comp
      (analyticAt_lsResolvent S hη)
  refine hres.congr ?_
  filter_upwards [eventually_norm_G_mul_lt_one S hη] with x hx
  exact lsResolvent_apply_u0_eq_totalField S hx

/-- **Banach-Space Analyticity of the Nonlinear Forward Scattering Map `η ↦ Φ(η)`:** -/
theorem analyticAt_forwardMap [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < 1) :
    AnalyticAt 𝕜 S.forwardMap η := by
  have hpair : AnalyticAt 𝕜 (fun x : E => (x, S.totalField x)) η :=
    analyticAt_id.prod (analyticAt_totalField S hη)
  exact AnalyticAt.comp (g := fun p : E × U => S.M p.1 p.2)
    (f := fun x : E => (x, S.totalField x)) (S.M.analyticAt_bilinear (η, S.totalField η)) hpair

/-- **`C^∞` Smoothness of the Total Field on `{‖S.G‖ * ‖η‖ < 1}`:** -/
theorem contDiffAt_totalField [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < 1) (n : WithTop ℕ∞) :
    ContDiffAt 𝕜 n S.totalField η :=
  (analyticAt_totalField S hη).contDiffAt

/-- **`C^∞` Smoothness of the Nonlinear Forward Scattering Map on `{‖S.G‖ * ‖η‖ < 1}`:** -/
theorem contDiffAt_forwardMap [CompleteSpace U] [CompleteSpace F]
    (S : LippmannSchwingerSystem 𝕜 E U F) {η : E} (hη : ‖S.G‖ * ‖η‖ < 1) (n : WithTop ℕ∞) :
    ContDiffAt 𝕜 n S.forwardMap η :=
  (analyticAt_forwardMap S hη).contDiffAt

/-- Exact algebraic Taylor remainder identity for the Lippmann–Schwinger total field:
`u(η + h) - u(η) - Du(η)[h] = R(η)(G(h)(u(η + h) - u(η)))`. -/
theorem totalField_taylor_remainder_eq [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F)
    {η h : E} (hη : ‖S.G‖ * ‖η‖ < 1) (hηh : ‖S.G‖ * ‖η + h‖ < 1) :
    S.totalField (η + h) - S.totalField η - totalFieldDeriv S η h =
      lsResolvent S η (S.G h (S.totalField (η + h) - S.totalField η)) := by
  set w : U := S.totalField (η + h) - S.totalField η
  have h1 := S.lippmannSchwinger_eq hη
  have h2 := S.lippmannSchwinger_eq hηh
  have hGw : (1 - S.G η) w = S.G h (S.totalField η) + S.G h w := by
    have hsplit : S.G (η + h) (S.totalField (η + h)) - S.G η (S.totalField η) =
        S.G η w + S.G h (S.totalField η) + S.G h w := by
      rw [map_add, add_apply]
      have hw_add : S.totalField (η + h) = S.totalField η + w := by
        dsimp only [w]; abel
      rw [hw_add, map_add, map_add]
      abel
    have hw_eq : w = S.G (η + h) (S.totalField (η + h)) - S.G η (S.totalField η) := by
      dsimp only [w]
      conv_lhs => rw [h2, h1]
      abel
    have hw' : w = S.G η w + S.G h (S.totalField η) + S.G h w := hw_eq.trans hsplit
    change w - S.G η w = S.G h (S.totalField η) + S.G h w
    calc w - S.G η w
        = (S.G η w + S.G h (S.totalField η) + S.G h w) - S.G η w := by rw [← hw']
      _ = S.G h (S.totalField η) + S.G h w := by abel
  have happly := congrArg (lsResolvent S η) hGw
  have hlhs : lsResolvent S η ((1 - S.G η) w) = w := by
    change (lsResolvent S η * (1 - S.G η)) w = w
    rw [lsResolvent_mul_one_sub_G S hη]
    rfl
  rw [hlhs, map_add] at happly
  rw [totalFieldDeriv_apply]
  exact sub_eq_of_eq_add' happly

/-- **Explicit Quadratic Second-Order Taylor Remainder Bound for `S.totalField`:** -/
theorem norm_totalField_taylor_remainder_le [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) {η h : E} (hη : ‖S.G‖ * ‖η‖ < 1)
    (hηh : ‖S.G‖ * ‖η + h‖ < 1) :
    ‖S.totalField (η + h) - S.totalField η - totalFieldDeriv S η h‖ ≤
      ‖S.G‖ ^ 2 * ‖S.u₀‖ / ((1 - ‖S.G‖ * ‖η‖) ^ 2 * (1 - ‖S.G‖ * ‖η + h‖)) * ‖h‖ ^ 2 := by
  rw [totalField_taylor_remainder_eq S hη hηh]
  have h1η : 0 < 1 - ‖S.G‖ * ‖η‖ := sub_pos.mpr hη
  have h1ηh : 0 < 1 - ‖S.G‖ * ‖η + h‖ := sub_pos.mpr hηh
  have hdiff : ‖S.totalField (η + h) - S.totalField η‖ ≤
      ‖S.G‖ * ‖S.u₀‖ / ((1 - ‖S.G‖ * ‖η + h‖) * (1 - ‖S.G‖ * ‖η‖)) * ‖h‖ := by
    have hsub : η + h - η = h := by abel
    simpa only [hsub] using S.norm_totalField_sub_le hηh hη
  have hG : ‖S.G h (S.totalField (η + h) - S.totalField η)‖ ≤
      ‖S.G‖ * ‖h‖ * ‖S.totalField (η + h) - S.totalField η‖ :=
    ((S.G h).le_opNorm _).trans (mul_le_mul_of_nonneg_right (S.G.le_opNorm h) (norm_nonneg _))
  calc ‖lsResolvent S η (S.G h (S.totalField (η + h) - S.totalField η))‖
      ≤ ‖lsResolvent S η‖ * ‖S.G h (S.totalField (η + h) - S.totalField η)‖ :=
        (lsResolvent S η).le_opNorm _
    _ ≤ (1 - ‖S.G‖ * ‖η‖)⁻¹ * (‖S.G‖ * ‖h‖ *
          (‖S.G‖ * ‖S.u₀‖ / ((1 - ‖S.G‖ * ‖η + h‖) * (1 - ‖S.G‖ * ‖η‖)) * ‖h‖)) := by
        refine mul_le_mul (norm_lsResolvent_le S hη) ?_ (norm_nonneg _) (by positivity)
        exact hG.trans (mul_le_mul_of_nonneg_left hdiff (by positivity))
    _ = ‖S.G‖ ^ 2 * ‖S.u₀‖ / ((1 - ‖S.G‖ * ‖η‖) ^ 2 * (1 - ‖S.G‖ * ‖η + h‖)) * ‖h‖ ^ 2 := by
        field_simp [h1η.ne', h1ηh.ne']

/-- **Exact Fréchet Derivative of the Lippmann–Schwinger Total Field:**
`HasFDerivAt S.totalField (totalFieldDeriv S η) η` on `{‖S.G‖ * ‖η‖ < 1}`. -/
theorem hasFDerivAt_totalField [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < 1) :
    HasFDerivAt S.totalField (totalFieldDeriv S η) η := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  set r : ℝ := 1 - ‖S.G‖ * ‖η‖
  have hr : 0 < r := sub_pos.mpr hη
  have h1 : ∀ᶠ h in 𝓝 (0 : E), ‖S.G‖ * ‖η + h‖ < 1 - r / 2 := by
    have hcont : Continuous (fun h : E => ‖S.G‖ * ‖η + h‖) :=
      continuous_const.mul (continuous_const.add continuous_id).norm
    have hval : ‖S.G‖ * ‖η + 0‖ < 1 - r / 2 := by
      rw [add_zero]; dsimp only [r]; linarith
    exact (hcont.tendsto 0).eventually (gt_mem_nhds hval)
  set C : ℝ := ‖S.G‖ ^ 2 * ‖S.u₀‖ / (r ^ 2 * (r / 2))
  have hC_nn : 0 ≤ C := by positivity
  have hO : (fun h : E => S.totalField (η + h) - S.totalField η - totalFieldDeriv S η h) =O[𝓝 0]
      (fun h : E => ‖h‖ ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, ?_⟩
    filter_upwards [h1] with h hh
    have hηh : ‖S.G‖ * ‖η + h‖ < 1 := by linarith
    have hr2 : r / 2 < 1 - ‖S.G‖ * ‖η + h‖ := by linarith
    have hbd := norm_totalField_taylor_remainder_le S hη hηh
    rw [Real.norm_of_nonneg (sq_nonneg ‖h‖)]
    refine hbd.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖h‖))
    dsimp only [C, r]
    gcongr
  have hsq : (fun h : E => ‖h‖ ^ 2) =o[𝓝 (0 : E)] (fun h : E => h) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : E) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    rw [Real.norm_of_nonneg (sq_nonneg ‖h‖), sq]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  exact hO.trans_isLittleO hsq

/-- **Exact Fréchet Derivative of the Nonlinear Forward Scattering Map:**
`HasFDerivAt S.forwardMap (forwardMapDeriv S η) η` on `{‖S.G‖ * ‖η‖ < 1}`. -/
theorem hasFDerivAt_forwardMap [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < 1) :
    HasFDerivAt S.forwardMap (forwardMapDeriv S η) η := by
  have h := S.M.hasFDerivAt_of_bilinear (hasFDerivAt_id η) (hasFDerivAt_totalField S hη)
  dsimp only [id_eq] at h
  have heq : S.M.precompR E η (totalFieldDeriv S η) +
      S.M.precompL E (ContinuousLinearMap.id 𝕜 E) (S.totalField η) = forwardMapDeriv S η := by
    ext x
    simp only [add_apply, ContinuousLinearMap.precompR_apply,
      ContinuousLinearMap.precompL_apply, ContinuousLinearMap.id_apply, forwardMapDeriv_apply]
    exact add_comm _ _
  rwa [heq] at h

/-- **Exact First-Born Fréchet Derivative at Zero Contrast:**
`HasFDerivAt S.forwardMap S.firstBorn 0` and `fderiv 𝕜 S.forwardMap 0 = S.firstBorn`. -/
theorem hasFDerivAt_forwardMap_zero [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F) :
    HasFDerivAt S.forwardMap S.firstBorn 0 := by
  have h0 : ‖S.G‖ * ‖(0 : E)‖ < 1 := by simp
  simpa only [forwardMapDeriv_zero] using hasFDerivAt_forwardMap S h0

theorem fderiv_forwardMap_zero [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F) :
    fderiv 𝕜 S.forwardMap 0 = S.firstBorn :=
  (hasFDerivAt_forwardMap_zero S).fderiv

/-- Exact algebraic Taylor remainder identity for the nonlinear forward scattering map. -/
theorem forwardMap_taylor_remainder_eq (S : LippmannSchwingerSystem 𝕜 E U F) (η h : E) :
    S.forwardMap (η + h) - S.forwardMap η - forwardMapDeriv S η h =
      S.M h (S.totalField (η + h) - S.totalField η) +
        S.M η (S.totalField (η + h) - S.totalField η - totalFieldDeriv S η h) := by
  unfold forwardMap
  rw [forwardMapDeriv_apply, map_add, add_apply, map_sub, map_sub, map_sub]
  abel

/-- **Explicit Quadratic Second-Order Taylor Remainder Bound for `S.forwardMap`:** -/
theorem norm_forwardMap_taylor_remainder_le [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) {η h : E} (hη : ‖S.G‖ * ‖η‖ < 1)
    (hηh : ‖S.G‖ * ‖η + h‖ < 1) :
    ‖S.forwardMap (η + h) - S.forwardMap η - forwardMapDeriv S η h‖ ≤
      ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / ((1 - ‖S.G‖ * ‖η‖) ^ 2 * (1 - ‖S.G‖ * ‖η + h‖)) * ‖h‖ ^ 2 := by
  rw [forwardMap_taylor_remainder_eq S η h]
  have h1η : 0 < 1 - ‖S.G‖ * ‖η‖ := sub_pos.mpr hη
  have h1ηh : 0 < 1 - ‖S.G‖ * ‖η + h‖ := sub_pos.mpr hηh
  have hdiff : ‖S.totalField (η + h) - S.totalField η‖ ≤
      ‖S.G‖ * ‖S.u₀‖ / ((1 - ‖S.G‖ * ‖η + h‖) * (1 - ‖S.G‖ * ‖η‖)) * ‖h‖ := by
    have hsub : η + h - η = h := by abel
    simpa only [hsub] using S.norm_totalField_sub_le hηh hη
  have hrem := norm_totalField_taylor_remainder_le S hη hηh
  have hterm1 : ‖S.M h (S.totalField (η + h) - S.totalField η)‖ ≤
      ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / ((1 - ‖S.G‖ * ‖η + h‖) * (1 - ‖S.G‖ * ‖η‖)) * ‖h‖ ^ 2 := by
    calc ‖S.M h (S.totalField (η + h) - S.totalField η)‖
        ≤ ‖S.M‖ * ‖h‖ * ‖S.totalField (η + h) - S.totalField η‖ :=
          ((S.M h).le_opNorm _).trans (mul_le_mul_of_nonneg_right (S.M.le_opNorm h) (norm_nonneg _))
      _ ≤ ‖S.M‖ * ‖h‖ *
            (‖S.G‖ * ‖S.u₀‖ / ((1 - ‖S.G‖ * ‖η + h‖) * (1 - ‖S.G‖ * ‖η‖)) * ‖h‖) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / ((1 - ‖S.G‖ * ‖η + h‖) * (1 - ‖S.G‖ * ‖η‖)) * ‖h‖ ^ 2 := by
          ring
  have hterm2 : ‖S.M η (S.totalField (η + h) - S.totalField η - totalFieldDeriv S η h)‖ ≤
      ‖S.M‖ * ‖η‖ *
        (‖S.G‖ ^ 2 * ‖S.u₀‖ / ((1 - ‖S.G‖ * ‖η‖) ^ 2 * (1 - ‖S.G‖ * ‖η + h‖)) * ‖h‖ ^ 2) := by
    calc ‖S.M η (S.totalField (η + h) - S.totalField η - totalFieldDeriv S η h)‖
        ≤ ‖S.M‖ * ‖η‖ * ‖S.totalField (η + h) - S.totalField η - totalFieldDeriv S η h‖ :=
          ((S.M η).le_opNorm _).trans (mul_le_mul_of_nonneg_right (S.M.le_opNorm η) (norm_nonneg _))
      _ ≤ ‖S.M‖ * ‖η‖ *
            (‖S.G‖ ^ 2 * ‖S.u₀‖ / ((1 - ‖S.G‖ * ‖η‖) ^ 2 * (1 - ‖S.G‖ * ‖η + h‖)) * ‖h‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hrem (by positivity)
  have hsum_eq :
      ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / ((1 - ‖S.G‖ * ‖η + h‖) * (1 - ‖S.G‖ * ‖η‖)) * ‖h‖ ^ 2 +
        ‖S.M‖ * ‖η‖ *
          (‖S.G‖ ^ 2 * ‖S.u₀‖ / ((1 - ‖S.G‖ * ‖η‖) ^ 2 * (1 - ‖S.G‖ * ‖η + h‖)) * ‖h‖ ^ 2) =
      ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / ((1 - ‖S.G‖ * ‖η‖) ^ 2 * (1 - ‖S.G‖ * ‖η + h‖)) * ‖h‖ ^ 2 := by
    field_simp [h1η.ne', h1ηh.ne']
    ring
  calc ‖S.M h (S.totalField (η + h) - S.totalField η) +
          S.M η (S.totalField (η + h) - S.totalField η - totalFieldDeriv S η h)‖
      ≤ ‖S.M h (S.totalField (η + h) - S.totalField η)‖ +
          ‖S.M η (S.totalField (η + h) - S.totalField η - totalFieldDeriv S η h)‖ :=
        norm_add_le _ _
    _ ≤ ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / ((1 - ‖S.G‖ * ‖η + h‖) * (1 - ‖S.G‖ * ‖η‖)) * ‖h‖ ^ 2 +
          ‖S.M‖ * ‖η‖ *
            (‖S.G‖ ^ 2 * ‖S.u₀‖ / ((1 - ‖S.G‖ * ‖η‖) ^ 2 * (1 - ‖S.G‖ * ‖η + h‖)) * ‖h‖ ^ 2) :=
        add_le_add hterm1 hterm2
    _ = ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / ((1 - ‖S.G‖ * ‖η‖) ^ 2 * (1 - ‖S.G‖ * ‖η + h‖)) * ‖h‖ ^ 2 :=
        hsum_eq

/-- Explicit operator norm bound on the Fréchet derivative `DΦ(η)`:
`‖DΦ(η)‖ ≤ ‖S.M‖ * ‖S.u₀‖ / (1 - ‖S.G‖ ‖η‖)²`. -/
theorem norm_forwardMapDeriv_le [CompleteSpace U] (S : LippmannSchwingerSystem 𝕜 E U F) {η : E}
    (hη : ‖S.G‖ * ‖η‖ < 1) :
    ‖forwardMapDeriv S η‖ ≤ ‖S.M‖ * ‖S.u₀‖ / (1 - ‖S.G‖ * ‖η‖) ^ 2 := by
  have h1 : 0 < 1 - ‖S.G‖ * ‖η‖ := sub_pos.mpr hη
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [forwardMapDeriv_apply, totalFieldDeriv_apply]
  have hu := S.norm_totalField_le hη
  have hR := norm_lsResolvent_le S hη
  have hterm1 : ‖S.M h (S.totalField η)‖ ≤ ‖S.M‖ * (‖S.u₀‖ / (1 - ‖S.G‖ * ‖η‖)) * ‖h‖ := by
    calc ‖S.M h (S.totalField η)‖
        ≤ ‖S.M‖ * ‖h‖ * ‖S.totalField η‖ :=
          ((S.M h).le_opNorm _).trans (mul_le_mul_of_nonneg_right (S.M.le_opNorm h) (norm_nonneg _))
      _ ≤ ‖S.M‖ * ‖h‖ * (‖S.u₀‖ / (1 - ‖S.G‖ * ‖η‖)) :=
          mul_le_mul_of_nonneg_left hu (by positivity)
      _ = ‖S.M‖ * (‖S.u₀‖ / (1 - ‖S.G‖ * ‖η‖)) * ‖h‖ := by ring
  have hterm2 : ‖S.M η (lsResolvent S η (S.G h (S.totalField η)))‖ ≤
      ‖S.M‖ * ‖η‖ * ((1 - ‖S.G‖ * ‖η‖)⁻¹ * (‖S.G‖ * (‖S.u₀‖ / (1 - ‖S.G‖ * ‖η‖)))) * ‖h‖ := by
    have hGh : ‖S.G h (S.totalField η)‖ ≤ ‖S.G‖ * ‖h‖ * (‖S.u₀‖ / (1 - ‖S.G‖ * ‖η‖)) :=
      (((S.G h).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (S.G.le_opNorm h) (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left hu (by positivity))
    calc ‖S.M η (lsResolvent S η (S.G h (S.totalField η)))‖
        ≤ ‖S.M‖ * ‖η‖ * ‖lsResolvent S η (S.G h (S.totalField η))‖ :=
          ((S.M η).le_opNorm _).trans (mul_le_mul_of_nonneg_right (S.M.le_opNorm η) (norm_nonneg _))
      _ ≤ ‖S.M‖ * ‖η‖ * ((1 - ‖S.G‖ * ‖η‖)⁻¹ * (‖S.G‖ * ‖h‖ * (‖S.u₀‖ / (1 - ‖S.G‖ * ‖η‖)))) := by
          gcongr
          exact ((lsResolvent S η).le_opNorm _).trans
            (mul_le_mul hR hGh (norm_nonneg _) (by positivity))
      _ = ‖S.M‖ * ‖η‖ * ((1 - ‖S.G‖ * ‖η‖)⁻¹ * (‖S.G‖ * (‖S.u₀‖ / (1 - ‖S.G‖ * ‖η‖)))) * ‖h‖ := by
          ring
  have hsum_eq :
      ‖S.M‖ * (‖S.u₀‖ / (1 - ‖S.G‖ * ‖η‖)) * ‖h‖ +
        ‖S.M‖ * ‖η‖ * ((1 - ‖S.G‖ * ‖η‖)⁻¹ * (‖S.G‖ * (‖S.u₀‖ / (1 - ‖S.G‖ * ‖η‖)))) * ‖h‖ =
      ‖S.M‖ * ‖S.u₀‖ / (1 - ‖S.G‖ * ‖η‖) ^ 2 * ‖h‖ := by
    field_simp [h1.ne']
    ring
  exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq hsum_eq)

/-- Explicit deviation bound between the nonlinear Jacobian `DΦ(η)` and the first-Born operator
`DΦ(0) = S.firstBorn`:
`‖DΦ(η) - S.firstBorn‖ ≤ ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * ‖η‖ * (2 - ‖S.G‖ ‖η‖) / (1 - ‖S.G‖ ‖η‖)²`. -/
theorem norm_forwardMapDeriv_sub_firstBorn_le [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) {η : E} (hη : ‖S.G‖ * ‖η‖ < 1) :
    ‖forwardMapDeriv S η - S.firstBorn‖ ≤
      ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * ‖η‖ * (2 - ‖S.G‖ * ‖η‖) / (1 - ‖S.G‖ * ‖η‖) ^ 2 := by
  have h1 : 0 < 1 - ‖S.G‖ * ‖η‖ := sub_pos.mpr hη
  have h2 : 0 ≤ 2 - ‖S.G‖ * ‖η‖ := by linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [sub_apply, forwardMapDeriv_apply, totalFieldDeriv_apply, firstBorn_apply]
  have hLS : S.totalField η - S.u₀ = S.G η (S.totalField η) := by
    have heq := S.lippmannSchwinger_eq hη
    exact sub_eq_of_eq_add' heq
  have hsplit : S.M h (S.totalField η) + S.M η (lsResolvent S η (S.G h (S.totalField η))) -
      S.M h S.u₀ =
      S.M h (S.G η (S.totalField η)) + S.M η (lsResolvent S η (S.G h (S.totalField η))) := by
    rw [← hLS, map_sub]
    abel
  rw [hsplit]
  have hu := S.norm_totalField_le hη
  have hR := norm_lsResolvent_le S hη
  have ht1 : ‖S.M h (S.G η (S.totalField η))‖ ≤
      ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * ‖η‖ / (1 - ‖S.G‖ * ‖η‖) * ‖h‖ := by
    have hGη : ‖S.G η (S.totalField η)‖ ≤ ‖S.G‖ * ‖η‖ * (‖S.u₀‖ / (1 - ‖S.G‖ * ‖η‖)) :=
      (((S.G η).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (S.G.le_opNorm η) (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left hu (by positivity))
    calc ‖S.M h (S.G η (S.totalField η))‖
        ≤ ‖S.M‖ * ‖h‖ * ‖S.G η (S.totalField η)‖ :=
          ((S.M h).le_opNorm _).trans (mul_le_mul_of_nonneg_right (S.M.le_opNorm h) (norm_nonneg _))
      _ ≤ ‖S.M‖ * ‖h‖ * (‖S.G‖ * ‖η‖ * (‖S.u₀‖ / (1 - ‖S.G‖ * ‖η‖))) :=
          mul_le_mul_of_nonneg_left hGη (by positivity)
      _ = ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * ‖η‖ / (1 - ‖S.G‖ * ‖η‖) * ‖h‖ := by ring
  have ht2 : ‖S.M η (lsResolvent S η (S.G h (S.totalField η)))‖ ≤
      ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * ‖η‖ / (1 - ‖S.G‖ * ‖η‖) ^ 2 * ‖h‖ := by
    have hGh : ‖S.G h (S.totalField η)‖ ≤ ‖S.G‖ * ‖h‖ * (‖S.u₀‖ / (1 - ‖S.G‖ * ‖η‖)) :=
      (((S.G h).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (S.G.le_opNorm h) (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left hu (by positivity))
    calc ‖S.M η (lsResolvent S η (S.G h (S.totalField η)))‖
        ≤ ‖S.M‖ * ‖η‖ * ‖lsResolvent S η (S.G h (S.totalField η))‖ :=
          ((S.M η).le_opNorm _).trans (mul_le_mul_of_nonneg_right (S.M.le_opNorm η) (norm_nonneg _))
      _ ≤ ‖S.M‖ * ‖η‖ * ((1 - ‖S.G‖ * ‖η‖)⁻¹ * (‖S.G‖ * ‖h‖ * (‖S.u₀‖ / (1 - ‖S.G‖ * ‖η‖)))) := by
          gcongr
          exact ((lsResolvent S η).le_opNorm _).trans
            (mul_le_mul hR hGh (norm_nonneg _) (by positivity))
      _ = ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * ‖η‖ / (1 - ‖S.G‖ * ‖η‖) ^ 2 * ‖h‖ := by
          field_simp [h1.ne']
  have hsum_eq :
      ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * ‖η‖ / (1 - ‖S.G‖ * ‖η‖) * ‖h‖ +
        ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * ‖η‖ / (1 - ‖S.G‖ * ‖η‖) ^ 2 * ‖h‖ =
      ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * ‖η‖ * (2 - ‖S.G‖ * ‖η‖) / (1 - ‖S.G‖ * ‖η‖) ^ 2 * ‖h‖ := by
    field_simp [h1.ne']
    ring
  exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq hsum_eq)

end AbstractBanachAnalyticityFrechet

/-! ### Section 2: Closed-Form Inverse Born Fréchet Derivative & Local Jacobian Inversion -/

section InverseBornFrechet

variable {𝕜 E U F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

lemma invBornTerm_zero_data (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E) (n : ℕ) :
    S.invBornTerm K 0 n = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [invBornTerm_zero]
    | succ m =>
      rw [invBornTerm_succ]
      have hsum : ∑ j ∈ Finset.range (m + 1),
          S.M (S.invBornTerm K 0 j) (S.invBornField K 0 (m + 1 - j)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [ih j (Finset.mem_range.mp hj), map_zero, zero_apply]
      rw [hsum, map_zero, neg_zero]

@[simp] theorem invBornSum_zero (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E) :
    S.invBornSum K 0 = 0 := by
  have hterm : S.invBornTerm K 0 = fun _ => 0 := funext fun n => invBornTerm_zero_data S K n
  unfold invBornSum
  rw [hterm, tsum_zero]

/-- **Explicit Quadratic Nonlinear Deviation of the Closed-Form Inverse Born Series from `K ϕ`:**
Whenever `‖S.G‖ * ‖K ϕ‖ < sharpDataRadius (‖K‖ * ‖S.M‖ * ‖S.u₀‖)`, the nonlinear correction
`S.invBornSum K ϕ - K ϕ` is bounded explicitly by `O(‖K ϕ‖²)`! -/
theorem norm_invBornSum_sub_K_le [CompleteSpace E] [CompleteSpace U] [CompleteSpace F]
    (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E) {ϕ : F}
    (hϕ : ‖S.G‖ * ‖K ϕ‖ < sharpDataRadius (‖K‖ * ‖S.M‖ * ‖S.u₀‖)) :
    let η := S.invBornSum K ϕ
    ‖η - K ϕ‖ ≤ ‖K‖ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * ‖η‖ ^ 2 / (1 - ‖S.G‖ * ‖η‖) := by
  dsimp only
  obtain ⟨_, _, hη_crit, _, hfp⟩ := S.invBorn_converges_and_fixedPoint K hϕ
  set η := S.invBornSum K ϕ
  set r := ‖K‖ * ‖S.M‖ * ‖S.u₀‖
  have hr : 0 ≤ r := by positivity
  have hη1 : ‖S.G‖ * ‖η‖ < 1 := hη_crit.trans_le (sharpContrastRadius_le_one r)
  have hsub : η - K ϕ = -K (S.nonlinearPart η) := by
    calc η - K ϕ = (K ϕ - K (S.nonlinearPart η)) - K ϕ := by rw [← hfp]
      _ = -K (S.nonlinearPart η) := by abel
  have hnl : ‖S.nonlinearPart η‖ ≤ ‖S.M‖ * ‖S.u₀‖ * ‖S.G‖ * ‖η‖ ^ 2 / (1 - ‖S.G‖ * ‖η‖) := by
    have h1 := S.norm_forwardMap_sub_firstBorn_le hη1
    rwa [S.forwardMap_eq_firstBorn_add_nonlinearPart hη1, add_sub_cancel_left] at h1
  calc ‖η - K ϕ‖
      = ‖K (S.nonlinearPart η)‖ := by rw [hsub, norm_neg]
    _ ≤ ‖K‖ * ‖S.nonlinearPart η‖ := K.le_opNorm _
    _ ≤ ‖K‖ * (‖S.M‖ * ‖S.u₀‖ * ‖S.G‖ * ‖η‖ ^ 2 / (1 - ‖S.G‖ * ‖η‖)) :=
        mul_le_mul_of_nonneg_left hnl (norm_nonneg K)
    _ = ‖K‖ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * ‖η‖ ^ 2 / (1 - ‖S.G‖ * ‖η‖) := by ring

/-- **Exact Fréchet Derivative of the Closed-Form Inverse Born Series at Zero Data:**
For ANY bounded linear operator `K : F →L[𝕜] E`, `HasFDerivAt (S.invBornSum K) K 0`! -/
theorem hasFDerivAt_invBornSum_zero [CompleteSpace E] [CompleteSpace U] [CompleteSpace F]
    (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E) :
    HasFDerivAt (S.invBornSum K) K 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, invBornSum_zero, sub_zero]
  set r : ℝ := ‖K‖ * ‖S.M‖ * ‖S.u₀‖
  have hr : 0 ≤ r := by positivity
  have hrad_pos : 0 < sharpDataRadius r := sharpDataRadius_pos hr
  have h0_lt : ‖S.G‖ * ‖K 0‖ < sharpDataRadius r := by simp [hrad_pos]
  have hsmall_data : ∀ᶠ ϕ in 𝓝 (0 : F), ‖S.G‖ * ‖K ϕ‖ < sharpDataRadius r := by
    have hcont : Continuous (fun ϕ : F => ‖S.G‖ * ‖K ϕ‖) :=
      continuous_const.mul K.continuous.norm
    have hv : ‖S.G‖ * ‖K 0‖ < sharpDataRadius r := h0_lt
    exact (hcont.tendsto 0).eventually (gt_mem_nhds hv)
  -- Use monotonicity of `f(x) = x(1 - (1 + r)x)/(1 - x)` on `[0, sharpContrastRadius r)`
  -- to bound `‖S.G‖ ‖η‖ ≤ 1/2` and `‖η‖ ≤ 2 ‖K ϕ‖` near `ϕ = 0`.
  have hbd_near : ∀ᶠ ϕ in 𝓝 (0 : F),
      ‖S.G‖ * ‖S.invBornSum K ϕ‖ ≤ (1 / 2 : ℝ) ∧
        ‖S.invBornSum K ϕ‖ ≤ 2 * ‖K ϕ‖ := by
    have hcr_pos : 0 < sharpContrastRadius r := by
      rw [sharpContrastRadius]
      have hlt : r / (1 + r) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have hsq : Real.sqrt (r / (1 + r)) < 1 := by
        calc Real.sqrt (r / (1 + r)) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by positivity) hlt
          _ = 1 := Real.sqrt_one
      linarith
    set c : ℝ := min (sharpContrastRadius r / 2) (1 / (4 * (1 + r)))
    have hc_pos : 0 < c := lt_min (half_pos hcr_pos) (by positivity)
    have hc_le_half : c ≤ 1 / 2 := by
      calc c ≤ 1 / (4 * (1 + r)) := min_le_right _ _
        _ ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        _ ≤ 1 / 2 := by norm_num
    have hfc_pos : 0 < c * (1 - (1 + r) * c) / (1 - c) := by
      have h1mc : 0 < 1 - c := by linarith
      have h1mrc : 0 < 1 - (1 + r) * c := by
        have h1 : (1 + r) * c ≤ 1 / 4 := by
          have hc2 : c ≤ 1 / (4 * (1 + r)) := min_le_right _ _
          have h1r : 0 < 1 + r := by linarith
          have := mul_le_mul_of_nonneg_left hc2 h1r.le
          field_simp [h1r.ne'] at this ⊢
          linarith
        linarith
      positivity
    set δ : ℝ := min (sharpDataRadius r) (c * (1 - (1 + r) * c) / (1 - c))
    have hδ_pos : 0 < δ := lt_min hrad_pos hfc_pos
    have hsmall : ∀ᶠ ϕ in 𝓝 (0 : F), ‖S.G‖ * ‖K ϕ‖ < δ := by
      have hcont : Continuous (fun ϕ : F => ‖S.G‖ * ‖K ϕ‖) :=
        continuous_const.mul K.continuous.norm
      have hv : ‖S.G‖ * ‖K 0‖ < δ := by simp [hδ_pos]
      exact (hcont.tendsto 0).eventually (gt_mem_nhds hv)
    filter_upwards [hsmall] with ϕ hϕδ
    have hϕrad : ‖S.G‖ * ‖K ϕ‖ < sharpDataRadius r := hϕδ.trans_le (min_le_left _ _)
    have hϕfc : ‖S.G‖ * ‖K ϕ‖ < c * (1 - (1 + r) * c) / (1 - c) :=
      hϕδ.trans_le (min_le_right _ _)
    obtain ⟨_, _, hη_crit, _, _⟩ := S.invBorn_converges_and_fixedPoint K hϕrad
    set η := S.invBornSum K ϕ
    have hη1 : ‖S.G‖ * ‖η‖ < 1 := hη_crit.trans_le (sharpContrastRadius_le_one r)
    have hsub := norm_invBornSum_sub_K_le S K hϕrad
    have hη_tri : ‖η‖ ≤ ‖K ϕ‖ + ‖K‖ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * ‖η‖ ^ 2 / (1 - ‖S.G‖ * ‖η‖) := by
      have h1 : ‖η‖ ≤ ‖K ϕ‖ + ‖η - K ϕ‖ := by
        have heq : η = K ϕ + (η - K ϕ) := by abel
        conv_lhs => rw [heq]
        exact norm_add_le _ _
      exact h1.trans (add_le_add le_rfl hsub)
    set x : ℝ := ‖S.G‖ * ‖η‖
    have hx_lt1 : x < 1 := hη1
    have hfx_le : x * (1 - (1 + r) * x) / (1 - x) ≤ ‖S.G‖ * ‖K ϕ‖ := by
      have hmul : x ≤ ‖S.G‖ * ‖K ϕ‖ + r * x ^ 2 / (1 - x) := by
        have h1 := mul_le_mul_of_nonneg_left hη_tri (norm_nonneg S.G)
        have hrew : ‖S.G‖ * (‖K ϕ‖ + ‖K‖ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * ‖η‖ ^ 2 / (1 - ‖S.G‖ * ‖η‖)) =
            ‖S.G‖ * ‖K ϕ‖ + r * x ^ 2 / (1 - x) := by
          dsimp only [r, x]; ring
        rwa [hrew] at h1
      have h1mx : 0 < 1 - x := sub_pos.mpr hx_lt1
      rw [div_le_iff₀ h1mx]
      have h1 := mul_le_mul_of_nonneg_right hmul h1mx.le
      rw [add_mul, div_mul_cancel₀ _ h1mx.ne'] at h1
      nlinarith
    have hx_lt_c : x < c := by
      by_contra hge
      push Not at hge
      have hcx : c ≤ x := hge
      have h1mc : 0 < 1 - c := by linarith
      have h1mx : 0 < 1 - x := sub_pos.mpr hx_lt1
      have h1mx_gt : Real.sqrt (r / (1 + r)) < 1 - x := by
        rw [sharpContrastRadius] at hη_crit; linarith
      have h1mx_sq : r / (1 + r) < (1 - x) ^ 2 := by
        calc r / (1 + r) = Real.sqrt (r / (1 + r)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ < (1 - x) ^ 2 := pow_lt_pow_left₀ h1mx_gt (Real.sqrt_nonneg _) two_ne_zero
      have h1mr : r < (1 + r) * (1 - x) ^ 2 := by
        have h1 := (div_lt_iff₀ (by linarith : (0 : ℝ) < 1 + r)).mp h1mx_sq
        linarith
      have hfc_le_fx : c * (1 - (1 + r) * c) / (1 - c) ≤ x * (1 - (1 + r) * x) / (1 - x) := by
        rw [div_le_div_iff₀ h1mc h1mx]
        have hdiff_id : x * (1 - (1 + r) * x) * (1 - c) - c * (1 - (1 + r) * c) * (1 - x) =
            (x - c) * ((1 + r) * (1 - x) * (1 - c) - r) := by ring
        have hfac_pos : 0 < (1 + r) * (1 - x) * (1 - c) - r := by
          have h1 : (1 - x) ^ 2 ≤ (1 - x) * (1 - c) := by nlinarith
          have h2 : (1 + r) * (1 - x) ^ 2 ≤ (1 + r) * (1 - x) * (1 - c) := by nlinarith
          linarith
        nlinarith
      linarith
    have hx_le_half : x ≤ 1 / 2 := hx_lt_c.le.trans hc_le_half
    have hrx_le : r * x / (1 - x) ≤ 1 / 2 := by
      have h1mx : 1 / 2 ≤ 1 - x := by linarith
      have hrx : r * x ≤ 1 / 4 := by
        have h1 : x ≤ 1 / (4 * (1 + r)) := hx_lt_c.le.trans (min_le_right _ _)
        have h1r : 0 < 1 + r := by linarith
        have h2 : r * x ≤ r * (1 / (4 * (1 + r))) := mul_le_mul_of_nonneg_left h1 hr
        have h3 : r * (1 / (4 * (1 + r))) ≤ 1 / 4 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        exact h2.trans h3
      rw [div_le_iff₀ (by linarith : 0 < 1 - x)]
      linarith
    have hη_le_2K : ‖η‖ ≤ 2 * ‖K ϕ‖ := by
      have h2nd : ‖K‖ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * ‖η‖ ^ 2 / (1 - ‖S.G‖ * ‖η‖) =
          (r * x / (1 - x)) * ‖η‖ := by
        dsimp only [r, x]; ring
      rw [h2nd] at hη_tri
      have hhalf : (r * x / (1 - x)) * ‖η‖ ≤ (1 / 2 : ℝ) * ‖η‖ :=
        mul_le_mul_of_nonneg_right hrx_le (norm_nonneg η)
      linarith
    exact ⟨hx_le_half, hη_le_2K⟩
  set C : ℝ := 8 * ‖K‖ ^ 3 * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖
  have hO : (fun ϕ : F => S.invBornSum K ϕ - K ϕ) =O[𝓝 0] (fun ϕ : F => ‖ϕ‖ ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C, ?_⟩
    filter_upwards [hsmall_data, hbd_near] with ϕ hϕ ⟨hx_half, hη_2K⟩
    have hsub := norm_invBornSum_sub_K_le S K hϕ
    rw [Real.norm_of_nonneg (sq_nonneg ‖ϕ‖)]
    have h1m : (1 / 2 : ℝ) ≤ 1 - ‖S.G‖ * ‖S.invBornSum K ϕ‖ := by linarith
    have hη_bd : ‖S.invBornSum K ϕ‖ ≤ 2 * ‖K‖ * ‖ϕ‖ :=
      hη_2K.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (K.le_opNorm ϕ) (by norm_num))
    calc ‖S.invBornSum K ϕ - K ϕ‖
        ≤ ‖K‖ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * ‖S.invBornSum K ϕ‖ ^ 2 /
            (1 - ‖S.G‖ * ‖S.invBornSum K ϕ‖) := hsub
      _ ≤ ‖K‖ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * (2 * ‖K‖ * ‖ϕ‖) ^ 2 / (1 / 2) := by
          gcongr
      _ = C * ‖ϕ‖ ^ 2 := by dsimp only [C]; ring
  have hsq : (fun ϕ : F => ‖ϕ‖ ^ 2) =o[𝓝 (0 : F)] (fun ϕ : F => ϕ) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : F) hc] with ϕ hϕ
    rw [Metric.mem_ball, dist_zero_right] at hϕ
    rw [Real.norm_of_nonneg (sq_nonneg ‖ϕ‖), sq]
    exact mul_le_mul_of_nonneg_right hϕ.le (norm_nonneg ϕ)
  exact hO.trans_isLittleO hsq

theorem fderiv_invBornSum_zero [CompleteSpace E] [CompleteSpace U] [CompleteSpace F]
    (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E) :
    fderiv 𝕜 (S.invBornSum K) 0 = K :=
  (hasFDerivAt_invBornSum_zero S K).fderiv

/-- **Exact Inverse-Function-Theorem Jacobian Identity at Zero Contrast:**
For ANY bounded left inverse `K` of `S.firstBorn`,
`(fderiv 𝕜 (S.invBornSum K) 0).comp (fderiv 𝕜 S.forwardMap 0) = id`. -/
theorem fderiv_invBornSum_comp_forwardMap_zero [CompleteSpace E] [CompleteSpace U] [CompleteSpace F]
    (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    (hleft : ∀ η : E, K (S.firstBorn η) = η) :
    (fderiv 𝕜 (S.invBornSum K) 0).comp (fderiv 𝕜 S.forwardMap 0) = ContinuousLinearMap.id 𝕜 E := by
  rw [fderiv_invBornSum_zero S K, fderiv_forwardMap_zero S]
  ext η
  exact hleft η

/-- **Closed-Form Neighborhood Jacobian Left Inversion:**
Whenever `K` left-inverts `S.firstBorn` and `‖K‖ * ‖DΦ(η) - S.firstBorn‖ < 1`, the nonlinear
Fréchet derivative `DΦ(η)` admits an explicit closed-form Neumann left inverse
`J_inv(η) = (I + K (DΦ(η) - K₁))⁻¹ ∘ K` with `J_inv(η) ∘ DΦ(η) = id` and explicit operator norm
bound `‖J_inv(η)‖ ≤ ‖K‖ / (1 - ‖K‖ * ‖DΦ(η) - K₁‖)`! -/
theorem forwardMapDeriv_left_invertible_near_zero [CompleteSpace E] [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    (hleft : ∀ x : E, K (S.firstBorn x) = x) {η : E}
    (hpert : ‖K‖ * ‖forwardMapDeriv S η - S.firstBorn‖ < 1) :
    ∃ J_inv : F →L[𝕜] E,
      J_inv.comp (forwardMapDeriv S η) = ContinuousLinearMap.id 𝕜 E ∧
      ‖J_inv‖ ≤ ‖K‖ / (1 - ‖K‖ * ‖forwardMapDeriv S η - S.firstBorn‖) := by
  set A : E →L[𝕜] E := -(K.comp (forwardMapDeriv S η - S.firstBorn))
  have hA_le : ‖A‖ ≤ ‖K‖ * ‖forwardMapDeriv S η - S.firstBorn‖ := by
    have hneg : ‖A‖ ≤ ‖K.comp (forwardMapDeriv S η - S.firstBorn)‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => by
        change ‖-((K.comp (forwardMapDeriv S η - S.firstBorn)) x)‖ ≤ _
        rw [norm_neg]
        exact (K.comp (forwardMapDeriv S η - S.firstBorn)).le_opNorm x
    exact hneg.trans (ContinuousLinearMap.opNorm_comp_le _ _)
  have hA_lt1 : ‖A‖ < 1 := hA_le.trans_lt hpert
  have hunit : IsUnit (1 - A) := (Units.oneSub A hA_lt1).isUnit
  set R : E →L[𝕜] E := Ring.inverse (1 - A)
  have hR_mul : R * (1 - A) = 1 := Ring.inverse_mul_cancel _ hunit
  have h1mA : (1 - A) = K.comp (forwardMapDeriv S η) := by
    ext x
    change x - (-(K ((forwardMapDeriv S η - S.firstBorn) x))) = K (forwardMapDeriv S η x)
    rw [sub_neg_eq_add, sub_apply, map_sub, hleft x]
    abel
  have hpow : ∀ n : ℕ, ‖A ^ n‖ ≤ ‖A‖ ^ n := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, pow_zero]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
  have hgeom : Summable (fun n : ℕ => ‖A‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg _) hA_lt1
  have hnorm_sum : Summable (fun n : ℕ => ‖A ^ n‖) :=
    hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) hpow
  have hR_tsum : R = ∑' n : ℕ, A ^ n := by
    dsimp only [R]; rw [NormedRing.inverse_one_sub A hA_lt1]; rfl
  have hR_le : ‖R‖ ≤ (1 - ‖K‖ * ‖forwardMapDeriv S η - S.firstBorn‖)⁻¹ := by
    have h1 : ‖R‖ ≤ (1 - ‖A‖)⁻¹ := by
      rw [hR_tsum]
      calc ‖∑' n : ℕ, A ^ n‖
          ≤ ∑' n : ℕ, ‖A ^ n‖ := norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' n : ℕ, ‖A‖ ^ n := hnorm_sum.tsum_le_tsum hpow hgeom
        _ = (1 - ‖A‖)⁻¹ := tsum_geometric_of_lt_one (norm_nonneg _) hA_lt1
    exact h1.trans (inv_anti₀ (sub_pos.mpr hpert) (by linarith))
  refine ⟨R.comp K, ?_, ?_⟩
  · rw [ContinuousLinearMap.comp_assoc, ← h1mA]
    exact hR_mul
  · calc ‖R.comp K‖
        ≤ ‖R‖ * ‖K‖ := ContinuousLinearMap.opNorm_comp_le R K
      _ ≤ (1 - ‖K‖ * ‖forwardMapDeriv S η - S.firstBorn‖)⁻¹ * ‖K‖ :=
          mul_le_mul_of_nonneg_right hR_le (norm_nonneg K)
      _ = ‖K‖ / (1 - ‖K‖ * ‖forwardMapDeriv S η - S.firstBorn‖) := by ring

end InverseBornFrechet

/-! ### Section 3: Concrete 3D Helmholtz & All-`d ≥ 1` Riesz–Helmholtz Fréchet Instantiations -/

section ConcreteScatteringFrechet

/-- **Concrete 3D Outgoing Multi-Angle Helmholtz Analyticity & Jacobian Inversion:** -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem multiAngle_helmholtz3D_analyticity_and_jacobian {ι : Type*} [Fintype ι] (k : ι → ℝ)
    (θ : ι → R3) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) :
    let S := multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub
    let K := multiAnglePapoulisGerchbergCLM hX Y hY (hnorm.trans_lt hα1)
    -- (1) Full complex analyticity & C^∞ smoothness on the physical 3D disk
    (∀ η : SupportedL2 X hX,
      maxWavenumber k ^ 2 * Real.sqrt (R / (2 * Real.pi)) * ‖η‖ < 1 →
      AnalyticAt ℂ S.totalField η ∧ AnalyticAt ℂ S.forwardMap η ∧
      ContDiffAt ℂ ⊤ S.forwardMap η ∧ HasFDerivAt S.forwardMap (forwardMapDeriv S η) η) ∧
    -- (2) Exact Fréchet inverse-function identity DR(0) ∘ DΦ(0) = id & finite condition number
    HasFDerivAt S.forwardMap S.firstBorn 0 ∧
    HasFDerivAt (S.invBornSum K) K 0 ∧
    (fderiv ℂ (S.invBornSum K) 0).comp (fderiv ℂ S.forwardMap 0) =
      ContinuousLinearMap.id ℂ (SupportedL2 X hX) ∧
    ‖fderiv ℂ S.forwardMap 0‖ ≤ 1 ∧
    ‖fderiv ℂ (S.invBornSum K) 0‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹ := by
  dsimp only
  let S := multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub
  let K := multiAnglePapoulisGerchbergCLM hX Y hY (hnorm.trans_lt hα1)
  have hG_le : ‖S.G‖ ≤ maxWavenumber k ^ 2 * Real.sqrt (R / (2 * Real.pi)) :=
    norm_multiAngleVolumeBilin_le k hX hR hXsub
  have hM_le : ‖S.M‖ ≤ 1 := norm_multiAngleMeasBilin_le_one k θ hX Y hY
  have hu0_le : ‖S.u₀‖ ≤ 1 := norm_multiAngleIncidentWave_le_one k θ X
  have hleft : ∀ η : SupportedL2 X hX, K (S.firstBorn η) = η :=
    multiAnglePapoulisGerchbergCLM_leftInverse k θ hX Y hY hR hXsub (hnorm.trans_lt hα1)
  have hfirst_le : ‖S.firstBorn‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun η => ?_
    rw [one_mul, firstBorn_apply]
    calc ‖S.M η S.u₀‖ ≤ ‖S.M‖ * ‖η‖ * ‖S.u₀‖ :=
          ((S.M η).le_opNorm _).trans (mul_le_mul_of_nonneg_right (S.M.le_opNorm η) (norm_nonneg _))
      _ ≤ 1 * ‖η‖ * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hM_le (norm_nonneg _)) hu0_le
          (norm_nonneg _) (by positivity)
      _ = ‖η‖ := by ring
  refine ⟨fun η hη => ?_, hasFDerivAt_forwardMap_zero S, hasFDerivAt_invBornSum_zero S K,
    fderiv_invBornSum_comp_forwardMap_zero S K hleft, ?_, ?_⟩
  · have hSη : ‖S.G‖ * ‖η‖ < 1 :=
      (mul_le_mul_of_nonneg_right hG_le (norm_nonneg η)).trans_lt hη
    exact ⟨analyticAt_totalField S hSη, analyticAt_forwardMap S hSη,
      contDiffAt_forwardMap S hSη ⊤, hasFDerivAt_forwardMap S hSη⟩
  · rw [fderiv_forwardMap_zero S]; exact hfirst_le
  · rw [fderiv_invBornSum_zero S K]
    exact norm_multiAnglePapoulisGerchbergCLM_le hX Y hY hnorm hα1

/-- **Concrete All-Dimension (`d ≥ 1`) Multi-Angle Riesz–Helmholtz Analyticity, Jacobian Inversion
& Finite FUP Condition Number:** -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem multiAngle_rieszND_analyticity_and_jacobian {d : ℕ} {ι : Type*} [Fintype ι] (hd : 1 ≤ d)
    (k : ι → ℝ) (θ : ι → Rd d) {α_r R : ℝ} (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ))
    (hR : 0 < R) {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d))
    (hY : ∀ j, MeasurableSet (Y j)) (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) :
    let S := multiAngleRieszNDSystem hd k θ hαr0 hαrd hR hX Y hY hXsub
    let K := multiAnglePapoulisGerchbergCLMND hX Y hY (hnorm.trans_lt hα1)
    -- (1) Full complex analyticity & C^∞ smoothness on the d-dim physical disk
    (∀ η : SupportedL2 X hX,
      maxWavenumber k ^ 2 * rieszKernelConst d α_r R * ‖η‖ < 1 →
      AnalyticAt ℂ S.totalField η ∧ AnalyticAt ℂ S.forwardMap η ∧
      ContDiffAt ℂ ⊤ S.forwardMap η ∧ HasFDerivAt S.forwardMap (forwardMapDeriv S η) η) ∧
    -- (2) Exact Fréchet inverse-function identity & finite FUP condition-number bound
    HasFDerivAt S.forwardMap S.firstBorn 0 ∧
    HasFDerivAt (S.invBornSum K) K 0 ∧
    (fderiv ℂ (S.invBornSum K) 0).comp (fderiv ℂ S.forwardMap 0) =
      ContinuousLinearMap.id ℂ (SupportedL2 X hX) ∧
    ‖fderiv ℂ S.forwardMap 0‖ ≤ 1 ∧
    ‖fderiv ℂ (S.invBornSum K) 0‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹ ∧
    (∀ η : SupportedL2 X hX,
      ‖η‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹ * ‖(fderiv ℂ S.forwardMap 0) η‖) := by
  dsimp only
  let S := multiAngleRieszNDSystem hd k θ hαr0 hαrd hR hX Y hY hXsub
  let K := multiAnglePapoulisGerchbergCLMND hX Y hY (hnorm.trans_lt hα1)
  have hG_le : ‖S.G‖ ≤ maxWavenumber k ^ 2 * rieszKernelConst d α_r R :=
    norm_multiAngleVolumeBilinND_le hd k hαr0 hαrd hR hX hXsub
  have hM_le : ‖S.M‖ ≤ 1 := norm_multiAngleMeasBilinND_le_one k θ hX Y hY
  have hu0_le : ‖S.u₀‖ ≤ 1 := norm_multiAngleIncidentWaveND_le_one k θ X
  have hleft : ∀ η : SupportedL2 X hX, K (S.firstBorn η) = η :=
    multiAnglePapoulisGerchbergCLMND_leftInverse hd k θ hαr0 hαrd hR hX Y hY hXsub
      (hnorm.trans_lt hα1)
  have hK_le : ‖K‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹ :=
    norm_multiAnglePapoulisGerchbergCLMND_le hX Y hY hnorm hα1
  have hfirst_le : ‖S.firstBorn‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun η => ?_
    rw [one_mul, firstBorn_apply]
    calc ‖S.M η S.u₀‖ ≤ ‖S.M‖ * ‖η‖ * ‖S.u₀‖ :=
          ((S.M η).le_opNorm _).trans (mul_le_mul_of_nonneg_right (S.M.le_opNorm η) (norm_nonneg _))
      _ ≤ 1 * ‖η‖ * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hM_le (norm_nonneg _)) hu0_le
          (norm_nonneg _) (by positivity)
      _ = ‖η‖ := by ring
  refine ⟨fun η hη => ?_, hasFDerivAt_forwardMap_zero S, hasFDerivAt_invBornSum_zero S K,
    fderiv_invBornSum_comp_forwardMap_zero S K hleft, ?_, ?_, fun η => ?_⟩
  · have hSη : ‖S.G‖ * ‖η‖ < 1 :=
      (mul_le_mul_of_nonneg_right hG_le (norm_nonneg η)).trans_lt hη
    exact ⟨analyticAt_totalField S hSη, analyticAt_forwardMap S hSη,
      contDiffAt_forwardMap S hSη ⊤, hasFDerivAt_forwardMap S hSη⟩
  · rw [fderiv_forwardMap_zero S]; exact hfirst_le
  · rw [fderiv_invBornSum_zero S K]; exact hK_le
  · rw [fderiv_forwardMap_zero S]
    calc ‖η‖ = ‖K (S.firstBorn η)‖ := by rw [hleft η]
      _ ≤ ‖K‖ * ‖S.firstBorn η‖ := K.le_opNorm _
      _ ≤ Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹ * ‖S.firstBorn η‖ :=
          mul_le_mul_of_nonneg_right hK_le (norm_nonneg _)

end ConcreteScatteringFrechet

/-! ### Section 4: Sharp Forward-vs-Inverse Condition-Number Dichotomy (`∀ d ≥ 3`) & Capstone -/

section ConditionNumberSharpnessND

/-- **Unbounded Inverse Condition Number of Physical `S^{d-1} × S^{d-1}` Born Far-Field Data
(`∀ d ≥ 1`):**
For EVERY dimension `d ≥ 1`, EVERY wavenumber `k : ℝ`, EVERY scatterer radius `R > 0`, and EVERY
prescribed tolerance `ε > 0`, there exists a strictly nonzero smooth compactly supported contrast
`η ∈ C_c^∞(B_R)` (`0 < ‖η‖_{L²}`) whose ENTIRE physical `S^{d-1} × S^{d-1}` linearized Born
far-field pattern satisfies `‖A_Born(k, η)(ω, θ)‖ < ε * ‖η‖_{L²}` uniformly for all unit
`ω, θ ∈ S^{d-1}`! -/
theorem physical_farField_unbounded_condition_number_ND {d : ℕ} (hd : 1 ≤ d) (k : ℝ) {R ε : ℝ}
    (hR : 0 < R) (hε : 0 < ε) :
    let X : Set (Rd d) := Metric.closedBall (0 : Rd d) R
    ∃ η : LInfRd d X,
      let η_L2 : L2R d := contrastExtL2ND isClosed_closedBall.measurableSet hR Subset.rfl η
      0 < ‖η_L2‖ ∧
      ∀ ω θ : Rd d, ‖ω‖ = 1 → ‖θ‖ = 1 →
        ‖bornFarFieldND k (contrastExtND X η) ω θ‖ < ε * ‖η_L2‖ := by
  dsimp only
  obtain ⟨_, _, _, hsuper, _⟩ :=
    no_holder_stability_for_compact_farField_ND hd k hR (α := 1) zero_lt_one
  obtain ⟨C_dec, hC_pos, hdec⟩ := hsuper 3
  set c₁ : ℝ := 2 ^ (-(1 / 2 : ℝ)) * Real.sqrt (unitBallVol d * (R / 2) ^ d)
  have hc₁ : 0 < c₁ := by
    dsimp only [c₁]
    exact mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
      (Real.sqrt_pos.mpr (mul_pos (unitBallVol_pos d) (by positivity)))
  set M₀ : ℝ := max (2 * |k| / Real.pi + 1) 1
  set M : ℝ := max M₀ (Real.sqrt ((C_dec + 1) / (ε * c₁)) + 1)
  have hM_ge_M₀ : M₀ ≤ M := le_max_left _ _
  have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM_ge_M₀
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hM_big : Real.sqrt ((C_dec + 1) / (ε * c₁)) < M := by
    have h1 : Real.sqrt ((C_dec + 1) / (ε * c₁)) + 1 ≤ M := le_max_right _ _
    linarith
  let η : LInfRd d (Metric.closedBall (0 : Rd d) R) := modulatedBumpLInfND hd hR 1 M
  have hL2_eq : contrastExtL2ND isClosed_closedBall.measurableSet hR Subset.rfl η =
      modulatedBumpL2ND hd hR 1 M := rfl
  have hge : c₁ * M ^ (-(1 : ℝ)) ≤ ‖modulatedBumpL2ND hd hR 1 M‖ :=
    norm_modulatedBumpL2ND_ge hd hR zero_lt_one hM1
  refine ⟨η, ?_, fun ω θ hω hθ => ?_⟩
  · rw [hL2_eq]
    have hpos : 0 < c₁ * M ^ (-(1 : ℝ)) := mul_pos hc₁ (Real.rpow_pos_of_pos hM_pos _)
    exact lt_of_lt_of_le hpos hge
  · rw [hL2_eq]
    have hff : ‖bornFarFieldND k (contrastExtND (Metric.closedBall (0 : Rd d) R) η) ω θ‖ ≤
        C_dec * M ^ (-(3 : ℝ)) := by
      simpa only [Nat.cast_ofNat] using hdec M hM_ge_M₀ ω θ hω hθ
    have hMsq : (C_dec + 1) / (ε * c₁) < M ^ 2 := by
      have h1 := pow_lt_pow_left₀ hM_big (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hdiv_lt : C_dec * M ^ (-(3 : ℝ)) < ε * (c₁ * M ^ (-(1 : ℝ))) := by
      rw [Real.rpow_neg hM_pos.le, Real.rpow_neg hM_pos.le, Real.rpow_one,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hM3_pos : 0 < M ^ 3 := pow_pos hM_pos 3
      have h1 : C_dec + 1 < ε * c₁ * M ^ 2 := by
        have := (div_lt_iff₀ (mul_pos hε hc₁)).mp hMsq
        linarith
      have h2 : C_dec < ε * c₁ * M ^ 2 := by linarith
      have h3 : C_dec / M ^ 3 < (ε * c₁ * M ^ 2) / M ^ 3 :=
        div_lt_div_of_pos_right h2 hM3_pos
      have h4 : (ε * c₁ * M ^ 2) / M ^ 3 = ε * (c₁ * M⁻¹) := by
        field_simp [hM_pos.ne']
      rw [← div_eq_mul_inv]
      rwa [h4] at h3
    calc ‖bornFarFieldND k (contrastExtND (Metric.closedBall (0 : Rd d) R) η) ω θ‖
        ≤ C_dec * M ^ (-(3 : ℝ)) := hff
      _ < ε * (c₁ * M ^ (-(1 : ℝ))) := hdiv_lt
      _ ≤ ε * ‖modulatedBumpL2ND hd hR 1 M‖ := mul_le_mul_of_nonneg_left hge hε.le

/-- **Total Impossibility of ANY Lipschitz (in particular ANY Bounded Linear) Inverse on Physical
`S^{d-1} × S^{d-1}` Far-Field Data (`∀ d ≥ 1`):**
No reconstruction map `ℛ` (linear or nonlinear!) can satisfy `‖ℛ(A_Born(η)) - η‖` or even
`‖η‖ ≤ L * sup_{ω, θ ∈ S^{d-1}} ‖A_Born(k, η)(ω, θ)‖` on `C_c^∞(B_R)` for any finite constant
`L ≥ 0`! -/
theorem no_lipschitz_inverse_for_physical_farField_ND {d : ℕ} (hd : 1 ≤ d) (k : ℝ) {R L : ℝ}
    (hR : 0 < R) (hL : 0 ≤ L) :
    let X : Set (Rd d) := Metric.closedBall (0 : Rd d) R
    ¬ (∀ (η : LInfRd d X) (δ : ℝ),
        (∀ ω θ : Rd d, ‖ω‖ = 1 → ‖θ‖ = 1 →
          ‖bornFarFieldND k (contrastExtND X η) ω θ‖ ≤ δ) →
        ‖contrastExtL2ND isClosed_closedBall.measurableSet hR Subset.rfl η‖ ≤ L * δ) := by
  dsimp only
  intro hLip
  have hε : 0 < (L + 1)⁻¹ := inv_pos.mpr (by linarith)
  obtain ⟨η, hη_pos, hff⟩ := physical_farField_unbounded_condition_number_ND hd k hR hε
  set η_L2 := contrastExtL2ND isClosed_closedBall.measurableSet hR Subset.rfl η
  have hbd := hLip η ((L + 1)⁻¹ * ‖η_L2‖) fun ω θ hω hθ => (hff ω θ hω hθ).le
  have hlt : L * ((L + 1)⁻¹ * ‖η_L2‖) < ‖η_L2‖ := by
    have hL_lt : L * (L + 1)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one (by linarith)]
      linarith
    calc L * ((L + 1)⁻¹ * ‖η_L2‖) = (L * (L + 1)⁻¹) * ‖η_L2‖ := by ring
      _ < 1 * ‖η_L2‖ := mul_lt_mul_of_pos_right hL_lt hη_pos
      _ = ‖η_L2‖ := one_mul _
  linarith

/-- **FLAGSHIP CAPSTONE — ANALYTICITY, EXACT FRÉCHET CALCULUS & CONDITION-NUMBER SHARPNESS
DICHOTOMY FOR NONLINEAR DIFFRACTION TOMOGRAPHY (`∀ d ≥ 3`):**
Unites in a single zero-sorry, standard-axioms-only theorem:
1. Full Banach-space analyticity (`AnalyticAt ℂ`), `C^∞` smoothness (`ContDiffAt ℂ ⊤`), exact
   Fréchet derivative `DΦ(η)` (`DΦ(0) = firstBorn`), exact closed-form Inverse Born Fréchet
   derivative `DR(0) = multiAnglePapoulisGerchbergCLMND`, exact Inverse-Function-Theorem Jacobian
   identity `DR(0) ∘ DΦ(0) = id`, and neighborhood Jacobian left inversion on the `d`-dim
   multi-angle Riesz–Helmholtz system;
2. Sharp finite inverse condition number `‖DΦ(0)‖ ≤ 1`, `‖DR(0)‖ ≤ √|ι| (1 - α_fup)⁻¹`,
   `‖η‖ ≤ √|ι| (1 - α_fup)⁻¹ ‖DΦ(0) η‖` inside the Cohen FUP super-resolved Born regime;
3. Sharp infinite inverse condition number on physical `S^{d-1} × S^{d-1}` far-field data
   (`sup ‖η‖ / ‖A_Born η‖ = ∞` on `C_c^∞(B_R)`) and total impossibility of any Lipschitz or
   bounded linear left inverse! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem forwardMap_analyticity_frechet_condition_dichotomy_capstone_ND {d : ℕ} {ι : Type*}
    [Fintype ι] (hd : 3 ≤ d) (k : ι → ℝ) (θ : ι → Rd d) {α_r R : ℝ} (hαr0 : 0 < α_r)
    (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R) {X : Set (Rd d)} (hX : MeasurableSet X)
    (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) (k₀ : ℝ) :
    let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k θ hαr0 hαrd hR hX Y hY hXsub
    let K := multiAnglePapoulisGerchbergCLMND hX Y hY (hnorm.trans_lt hα1)
    -- (1) Full analyticity, C^∞ smoothness, exact Fréchet derivative & Jacobian inversion
    (∀ η : SupportedL2 X hX,
      maxWavenumber k ^ 2 * rieszKernelConst d α_r R * ‖η‖ < 1 →
      AnalyticAt ℂ S.totalField η ∧ AnalyticAt ℂ S.forwardMap η ∧
      ContDiffAt ℂ ⊤ S.forwardMap η ∧ HasFDerivAt S.forwardMap (forwardMapDeriv S η) η) ∧
    HasFDerivAt S.forwardMap S.firstBorn 0 ∧
    HasFDerivAt (S.invBornSum K) K 0 ∧
    (fderiv ℂ (S.invBornSum K) 0).comp (fderiv ℂ S.forwardMap 0) =
      ContinuousLinearMap.id ℂ (SupportedL2 X hX) ∧
    (∀ η : SupportedL2 X hX, ‖K‖ * ‖forwardMapDeriv S η - S.firstBorn‖ < 1 →
      ∃ J_inv : (ι → L2R d) →L[ℂ] SupportedL2 X hX,
        J_inv.comp (forwardMapDeriv S η) = ContinuousLinearMap.id ℂ (SupportedL2 X hX) ∧
        ‖J_inv‖ ≤ ‖K‖ / (1 - ‖K‖ * ‖forwardMapDeriv S η - S.firstBorn‖)) ∧
    -- (2) Finite FUP-super-resolved inverse condition number
    (‖fderiv ℂ S.forwardMap 0‖ ≤ 1 ∧
      ‖fderiv ℂ (S.invBornSum K) 0‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹ ∧
      ∀ η : SupportedL2 X hX,
        ‖η‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹ * ‖(fderiv ℂ S.forwardMap 0) η‖) ∧
    -- (3) Infinite physical S^{d-1} × S^{d-1} far-field condition number & no Lipschitz inverse
    ((∀ ε : ℝ, 0 < ε →
        ∃ η : LInfRd d (Metric.closedBall (0 : Rd d) R),
          let η_L2 : L2R d := contrastExtL2ND isClosed_closedBall.measurableSet hR Subset.rfl η
          0 < ‖η_L2‖ ∧
          ∀ ω θ' : Rd d, ‖ω‖ = 1 → ‖θ'‖ = 1 →
            ‖bornFarFieldND k₀ (contrastExtND (Metric.closedBall (0 : Rd d) R) η) ω θ'‖ <
              ε * ‖η_L2‖) ∧
      (∀ L : ℝ, 0 ≤ L →
        ¬ (∀ (η : LInfRd d (Metric.closedBall (0 : Rd d) R)) (δ : ℝ),
            (∀ ω θ' : Rd d, ‖ω‖ = 1 → ‖θ'‖ = 1 →
              ‖bornFarFieldND k₀ (contrastExtND (Metric.closedBall (0 : Rd d) R) η) ω θ'‖ ≤ δ) →
            ‖contrastExtL2ND isClosed_closedBall.measurableSet hR Subset.rfl η‖ ≤ L * δ))) := by
  dsimp only
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hAn, hDF0, hDR0, hComp, hDF_le, hDR_le, hCond⟩ :=
    multiAngle_rieszND_analyticity_and_jacobian hd1 k θ hαr0 hαrd hR hX Y hY hXsub hnorm hα1
  have hleft := multiAnglePapoulisGerchbergCLMND_leftInverse hd1 k θ hαr0 hαrd hR hX Y hY hXsub
    (hnorm.trans_lt hα1)
  refine ⟨hAn, hDF0, hDR0, hComp,
    fun η hpert => forwardMapDeriv_left_invertible_near_zero _ _ hleft hpert,
    ⟨hDF_le, hDR_le, hCond⟩,
    ⟨fun ε hε => physical_farField_unbounded_condition_number_ND hd1 k₀ hR hε,
      fun L hL => no_lipschitz_inverse_for_physical_farField_ND hd1 k₀ hR hL⟩⟩

end ConditionNumberSharpnessND

end MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND
