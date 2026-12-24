/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.Mul
public import MathlibExt.Analysis.Scattering.AdaptiveStage2DiscrepancyStoppingND

/-!
# Distorted-Born Beyond-Radius Re-Centering, Galerkin DBIM & Global Arbitrary-Contrast Tomography

Track A Central Spine **Step 30**: breaks past the Born convergence barrier `‖S.G‖ * ‖η‖ = 1` for
general Banach `LippmannSchwingerSystem` scattering operators and couples the resulting beyond-Born
Distorted-Born Iterative Method (DBIM) with Stage 1's regularity-blind limited-aperture CGO Lepskii
solver across all spatial dimensions `d ≥ 3` — with **ZERO Born smallness condition** on the true
strong scatterer `η_*`!

## Main Results

1. **Global Non-Resonant Resolvent Extension & Exact Distorted-Born Re-Centering Isomorphism
   (`Section 1`):**
   - `resolventTotalField S η := lsResolvent S η S.u₀` and
     `resolventForwardMap S η := S.M η (resolventTotalField S η)` extend `S.totalField` and
     `S.forwardMap` analytically to the entire open non-resonant domain `{η | IsUnit (1 - S.G η)}`,
     arbitrarily far beyond the Born ball `{‖S.G‖ * ‖η‖ < 1}`.
   - `distortedBornSystem S η_bg`: constructs an exact re-centered `LippmannSchwingerSystem` around
     ANY non-resonant background `η_bg` whose first-Born operator is identically
     `distortedBornDeriv S η_bg` (`distortedBornSystem_firstBorn`) and whose nonlinear forward map
     satisfies the exact algebraic identity
     `(distortedBornSystem S η_bg).forwardMap h = resolventForwardMap S (η_bg + h) -`
     `resolventForwardMap S η_bg` (`distortedBornSystem_forwardMap_eq`)!
   - `analyticAt_resolventTotalField`, `analyticAt_resolventForwardMap`,
     `contDiffAt_resolventForwardMap`, `hasFDerivAt_resolventForwardMap`, and
     `distortedBornDeriv_add_eq_forwardMapDeriv`: full Banach-space analyticity and exact Fréchet
     calculus at every non-resonant contrast.
2. **Beyond-Born DBIM, Uniform-Norm-Bound Galerkin DBIM, Observable Morozov Stopping & Perturbation
   Transfer (`Section 2`):**
   - `dbimIter` & `exists_beyondBorn_dbim_quadratic_basin`: doubly-exponential `O((1/2)^{2^n - 1})`
     clean convergence and optimal linear `O(κ_db δ_gn)` noisy convergence around ANY non-resonant
     strong background `η_bg`.
   - `galerkinDbimIter`, `explicitUniformGalerkinRadius`,
     `uniform_galerkin_and_biLipschitz_of_norm_bounds`, and
     `exists_beyondBorn_galerkinDbim_and_biLipschitz_basin`: projected finite-dimensional
     (`ZERO Ring.inverse` in Jacobian updates) Galerkin DBIM + two-sided beyond-Born bi-Lipschitz
     equivalence.
   - `dbimMorozovStopIndex`, `dbimMorozovRecon`, and `dbimMorozov_terminates_and_optimal`:
     100% observable, oracle-free beyond-Born Morozov discrepancy stopping.
   - `exists_beyondBorn_handoff_transfer`: assuming non-resonance and distorted-Born
     left-invertibility ONLY at the unknown strong scatterer `η_*` (ZERO Born smallness!), proves
     existence of an explicit handoff radius `r_lock > 0` and uniform Stage-2 parameters
     `(R_db, M_db)` such that EVERY background `η_bg` within `‖η_bg - η_*‖ ≤ r_lock` is
     automatically non-resonant, has left-invertible `distortedBornDeriv S η_bg` (`‖K_bg‖ ≤ 2 κ_*`),
     and carries uniform beyond-Born bi-Lipschitz & Galerkin DBIM recovery on `‖u - η_bg‖ ≤ R_db`!
3. **Constructive Arbitrary-Contrast Beyond-Born Witness (`∀ B > 0`) & Global CGO → Beyond-Born
   Galerkin DBIM Synthesis (`Section 3`):**
   - `scalarStrongContrastSystem` & `exists_beyondBorn_dbim_witness_gt`: for EVERY prescribed
     multiple `B > 0` of the Born convergence radius, constructs an explicit non-resonant system
     and ball of strong targets ALL satisfying `B < ‖S.G‖ * ‖η_*‖` (arbitrarily far beyond the
     divergent Born barrier `‖S.G‖ * ‖η‖ = 1`), yet recovered doubly-exponentially cleanly and to
     optimal linear `O((B + 2)² δ_gn)` accuracy noisily by `dbimIter`!
   - `beyondBornStage2TowerND`, `beyondBornStopIndexND`, `beyondBornPatchTwoStageReconND`, and
     `global_cgo_to_beyondBorn_galerkinDbim_morozov_ND`: across EVERY dimension `d ≥ 3`, couples
     Step 24's arbitrary-contrast limited-aperture regularity-blind CGO Lepskii Stage 1 with the
     beyond-Born Galerkin DBIM + observable Morozov stopping tower centered at Stage 1's output
     `η_bg ∈ V_{K_base}` — **ZERO Born smallness bound on `η_*`**, ZERO `(α, S_H, ρ₀)`, ZERO
     continuous integrals, ZERO measurability, strict membership in `V_{K(t_stop)}`, certified
     non-resonance `IsUnit (1 - S.G recon_stop)`, logarithmic halting, and optimal beyond-Born
     linear accuracy `≤ 8 κ_* (1 + 10 κ_* M_db) δ_gn`!
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND

open Filter Topology Metric Set MeasureTheory FourierTransform
open scoped ENNReal NNReal RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND
open MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND
open MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND
open MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND
open MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND
open MathlibExt.Analysis.Scattering.ConstructiveLimitedApertureChebyshevDFTReconND
open MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND
open MathlibExt.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND
open MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND
open MathlibExt.Analysis.Scattering.FullyDiscreteLimitedApertureAdaptiveReconND
open MathlibExt.Analysis.Scattering.AdaptiveStage2DiscrepancyStoppingND

/-!
## Section 1: Global Non-Resonant Resolvent Extension & Distorted-Born Re-Centering Isomorphism
-/

section DistortedBornReCentering

variable {𝕜 E U F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Global non-resonant Lippmann–Schwinger total field `u_res(η) = (I - G(η))⁻¹ u₀`,
well-defined at every non-resonant contrast `IsUnit (1 - S.G η)` (including arbitrarily large
contrasts `‖S.G‖ * ‖η‖ ≫ 1` far beyond the Born convergence ball). -/
def resolventTotalField (S : LippmannSchwingerSystem 𝕜 E U F) (η : E) : U :=
  lsResolvent S η S.u₀

/-- Global non-resonant nonlinear forward scattering map `Φ_res(η) = M(η) u_res(η)`. -/
def resolventForwardMap (S : LippmannSchwingerSystem 𝕜 E U F) (η : E) : F :=
  S.M η (resolventTotalField S η)

/-- Distorted-Born Fréchet derivative at any non-resonant background contrast `η_bg`:
`DΦ_res(η_bg)[h] = M(h) u_res(η_bg) + M(η_bg) ((I - G(η_bg))⁻¹ (G(h) u_res(η_bg)))`. -/
def distortedBornDeriv (S : LippmannSchwingerSystem 𝕜 E U F) (η_bg : E) : E →L[𝕜] F :=
  (ContinuousLinearMap.apply 𝕜 F (resolventTotalField S η_bg)).comp S.M +
    (S.M η_bg).comp
      ((lsResolvent S η_bg).comp
        ((ContinuousLinearMap.apply 𝕜 U (resolventTotalField S η_bg)).comp S.G))

@[simp] theorem distortedBornDeriv_apply (S : LippmannSchwingerSystem 𝕜 E U F) (η_bg h : E) :
    distortedBornDeriv S η_bg h =
      S.M h (resolventTotalField S η_bg) +
        S.M η_bg (lsResolvent S η_bg (S.G h (resolventTotalField S η_bg))) := rfl

/-- On the Born convergence ball `{‖S.G‖ * ‖η‖ < 1}`, `resolventTotalField` agrees identically
with the Neumann series `S.totalField`. -/
theorem resolventTotalField_eq_totalField_of_lt_one [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) {η : E} (hη : ‖S.G‖ * ‖η‖ < 1) :
    resolventTotalField S η = S.totalField η :=
  lsResolvent_apply_u0_eq_totalField S hη

/-- On the Born convergence ball `{‖S.G‖ * ‖η‖ < 1}`, `resolventForwardMap` agrees identically
with `S.forwardMap`. -/
theorem resolventForwardMap_eq_forwardMap_of_lt_one [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) {η : E} (hη : ‖S.G‖ * ‖η‖ < 1) :
    resolventForwardMap S η = S.forwardMap η := by
  unfold resolventForwardMap forwardMap
  rw [resolventTotalField_eq_totalField_of_lt_one S hη]

/-- **Exact Global Non-Resonant Lippmann–Schwinger Equation:**
at ANY non-resonant contrast `IsUnit (1 - S.G η)` (no Born smallness!), `resolventTotalField S η`
solves `u = u₀ + G(η) u`. -/
theorem resolventTotalField_lippmannSchwinger (S : LippmannSchwingerSystem 𝕜 E U F) {η : E}
    (hunit : IsUnit (1 - S.G η)) :
    resolventTotalField S η = S.u₀ + S.G η (resolventTotalField S η) := by
  have h1 : ((1 - S.G η) * lsResolvent S η) S.u₀ = S.u₀ := by
    unfold lsResolvent
    rw [Ring.mul_inverse_cancel _ hunit]
    rfl
  change resolventTotalField S η - S.G η (resolventTotalField S η) = S.u₀ at h1
  calc resolventTotalField S η
      = (resolventTotalField S η - S.G η (resolventTotalField S η)) +
          S.G η (resolventTotalField S η) := by abel
    _ = S.u₀ + S.G η (resolventTotalField S η) := by rw [h1]

/-- **Global Non-Resonant Uniqueness of Lippmann–Schwinger Solutions:**
whenever `IsUnit (1 - S.G η)`, `resolventTotalField S η` is the unique solution of
`u = u₀ + G(η) u`. -/
theorem resolventTotalField_unique (S : LippmannSchwingerSystem 𝕜 E U F) {η : E}
    (hunit : IsUnit (1 - S.G η)) {u : U} (hu : u = S.u₀ + S.G η u) :
    u = resolventTotalField S η := by
  have hsub : (1 - S.G η) u = S.u₀ := by
    change u - S.G η u = S.u₀
    rw [sub_eq_iff_eq_add]
    exact hu
  have happly := congrArg (lsResolvent S η) hsub
  have hlhs : lsResolvent S η ((1 - S.G η) u) = u := by
    change (lsResolvent S η * (1 - S.G η)) u = u
    unfold lsResolvent
    rw [Ring.inverse_mul_cancel _ hunit]
    rfl
  exact hlhs.symm.trans happly

/-- **EXACT DISTORTED-BORN RE-CENTERING ISOMORPHISM:**
for ANY non-resonant background contrast `η_bg : E` (arbitrarily far beyond Born's convergence
radius!), constructs a re-centered `LippmannSchwingerSystem` whose:
- interior Green operator is `G_db(h) := (I - G(η_bg))⁻¹ ∘ G(h)`,
- measurement operator is `M_db(h) := M(h) + M(η_bg) ∘ (I - G(η_bg))⁻¹ ∘ G(h)`,
- incident field is the background total field `u₀_db := u_res(η_bg)`. -/
def distortedBornSystem (S : LippmannSchwingerSystem 𝕜 E U F) (η_bg : E) :
    LippmannSchwingerSystem 𝕜 E U F where
  G := (ContinuousLinearMap.compL 𝕜 U U U (lsResolvent S η_bg)).comp S.G
  M := S.M + (ContinuousLinearMap.compL 𝕜 U U F (S.M η_bg)).comp
        ((ContinuousLinearMap.compL 𝕜 U U U (lsResolvent S η_bg)).comp S.G)
  u₀ := resolventTotalField S η_bg

@[simp] theorem distortedBornSystem_G_apply (S : LippmannSchwingerSystem 𝕜 E U F) (η_bg h : E) :
    (distortedBornSystem S η_bg).G h = (lsResolvent S η_bg).comp (S.G h) := rfl

@[simp] theorem distortedBornSystem_M_apply (S : LippmannSchwingerSystem 𝕜 E U F) (η_bg h : E)
    (u : U) :
    (distortedBornSystem S η_bg).M h u =
      S.M h u + S.M η_bg (lsResolvent S η_bg (S.G h u)) := rfl

@[simp] theorem distortedBornSystem_u0 (S : LippmannSchwingerSystem 𝕜 E U F) (η_bg : E) :
    (distortedBornSystem S η_bg).u₀ = resolventTotalField S η_bg := rfl

/-- The first-Born linearization of `distortedBornSystem S η_bg` is identically
`distortedBornDeriv S η_bg`. -/
@[simp] theorem distortedBornSystem_firstBorn (S : LippmannSchwingerSystem 𝕜 E U F) (η_bg : E) :
    (distortedBornSystem S η_bg).firstBorn = distortedBornDeriv S η_bg := by
  ext h
  rfl

/-- Exact algebraic resolvent factorization around any non-resonant background `η_bg`:
`1 - G(η_bg + h) = (1 - G(η_bg)) * (1 - G_db(h))`. -/
theorem one_sub_G_add_eq_mul (S : LippmannSchwingerSystem 𝕜 E U F) {η_bg : E}
    (hunit : IsUnit (1 - S.G η_bg)) (h : E) :
    1 - S.G (η_bg + h) = (1 - S.G η_bg) * (1 - (distortedBornSystem S η_bg).G h) := by
  have hcancel : (1 - S.G η_bg) * lsResolvent S η_bg = 1 :=
    Ring.mul_inverse_cancel _ hunit
  have hGmul : (distortedBornSystem S η_bg).G h = lsResolvent S η_bg * S.G h := rfl
  rw [hGmul, mul_sub, mul_one, ← mul_assoc, hcancel, one_mul, map_add, sub_sub]

/-- **Openness of the Non-Resonant Domain via Distorted-Born Ball:**
every perturbation `h` with `‖(distortedBornSystem S η_bg).G‖ * ‖h‖ < 1` keeps `η_bg + h`
strictly non-resonant (`IsUnit (1 - S.G (η_bg + h))`). -/
theorem isUnit_one_sub_G_add_of_distortedBorn [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) {η_bg h : E} (hunit : IsUnit (1 - S.G η_bg))
    (hh : ‖(distortedBornSystem S η_bg).G‖ * ‖h‖ < 1) :
    IsUnit (1 - S.G (η_bg + h)) := by
  rw [one_sub_G_add_eq_mul S hunit h]
  exact hunit.mul (isUnit_one_sub_G (distortedBornSystem S η_bg) hh)

/-- **Exact Multiplicative Resolvent Composition Identity:**
`R(η_bg + h) = R_db(h) * R(η_bg)` on `{‖G_db‖ * ‖h‖ < 1}`. -/
theorem lsResolvent_add_eq_distortedBorn [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) {η_bg h : E} (hunit : IsUnit (1 - S.G η_bg))
    (hh : ‖(distortedBornSystem S η_bg).G‖ * ‖h‖ < 1) :
    lsResolvent S (η_bg + h) =
      lsResolvent (distortedBornSystem S η_bg) h * lsResolvent S η_bg := by
  have hB : IsUnit (1 - (distortedBornSystem S η_bg).G h) :=
    isUnit_one_sub_G (distortedBornSystem S η_bg) hh
  have hAB : IsUnit (1 - S.G (η_bg + h)) := isUnit_one_sub_G_add_of_distortedBorn S hunit hh
  refine hAB.mul_left_cancel ?_
  have h1 : (1 - S.G (η_bg + h)) * lsResolvent S (η_bg + h) = 1 :=
    Ring.mul_inverse_cancel _ hAB
  have h2 : (1 - S.G (η_bg + h)) *
      (lsResolvent (distortedBornSystem S η_bg) h * lsResolvent S η_bg) = 1 := by
    rw [one_sub_G_add_eq_mul S hunit h, mul_assoc,
      ← mul_assoc (1 - (distortedBornSystem S η_bg).G h)]
    unfold lsResolvent
    rw [Ring.mul_inverse_cancel _ hB, one_mul, Ring.mul_inverse_cancel _ hunit]
  exact h1.trans h2.symm

/-- **Exact Distorted-Born Total-Field Isomorphism:**
`(distortedBornSystem S η_bg).totalField h = resolventTotalField S (η_bg + h)`. -/
theorem distortedBornSystem_totalField_eq [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) {η_bg h : E} (hunit : IsUnit (1 - S.G η_bg))
    (hh : ‖(distortedBornSystem S η_bg).G‖ * ‖h‖ < 1) :
    (distortedBornSystem S η_bg).totalField h = resolventTotalField S (η_bg + h) := by
  rw [← lsResolvent_apply_u0_eq_totalField (distortedBornSystem S η_bg) hh]
  unfold resolventTotalField
  rw [lsResolvent_add_eq_distortedBorn S hunit hh]
  rfl

/-- **EXACT DISTORTED-BORN FORWARD-MAP RE-CENTERING ISOMORPHISM:**
for ANY non-resonant background `η_bg` (arbitrarily far outside Born's ball!) and every `h` with
`‖(distortedBornSystem S η_bg).G‖ * ‖h‖ < 1`:
`(distortedBornSystem S η_bg).forwardMap h =`
`resolventForwardMap S (η_bg + h) - resolventForwardMap S η_bg`! -/
theorem distortedBornSystem_forwardMap_eq [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) {η_bg h : E} (hunit : IsUnit (1 - S.G η_bg))
    (hh : ‖(distortedBornSystem S η_bg).G‖ * ‖h‖ < 1) :
    (distortedBornSystem S η_bg).forwardMap h =
      resolventForwardMap S (η_bg + h) - resolventForwardMap S η_bg := by
  let S_db := distortedBornSystem S η_bg
  have hu_eq : S_db.totalField h = resolventTotalField S (η_bg + h) :=
    distortedBornSystem_totalField_eq S hunit hh
  have hls : S_db.totalField h = resolventTotalField S η_bg +
      lsResolvent S η_bg (S.G h (S_db.totalField h)) :=
    S_db.lippmannSchwinger_eq hh
  have hG_eq : lsResolvent S η_bg (S.G h (S_db.totalField h)) =
      S_db.totalField h - resolventTotalField S η_bg :=
    (sub_eq_of_eq_add' hls).symm
  change S.M h (S_db.totalField h) + S.M η_bg (lsResolvent S η_bg (S.G h (S_db.totalField h))) =
    S.M (η_bg + h) (resolventTotalField S (η_bg + h)) - S.M η_bg (resolventTotalField S η_bg)
  rw [hG_eq, hu_eq, map_sub, map_add, add_apply]
  abel

/-- **Global Non-Resonant Analyticity of the Resolvent `η ↦ (I - G(η))⁻¹`:** -/
theorem analyticAt_lsResolvent_of_isUnit [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) {η : E} (hunit : IsUnit (1 - S.G η)) :
    AnalyticAt 𝕜 (lsResolvent S) η := by
  have hinv : AnalyticAt 𝕜 (Ring.inverse : (U →L[𝕜] U) → (U →L[𝕜] U)) (1 - S.G η) := by
    simpa only [IsUnit.unit_spec] using analyticAt_inverse (𝕜 := 𝕜) hunit.unit
  have hlin : AnalyticAt 𝕜 (fun x : E => (1 : U →L[𝕜] U) - S.G x) η :=
    analyticAt_const.sub (S.G.analyticAt η)
  exact AnalyticAt.comp (g := Ring.inverse) (f := fun x : E => (1 : U →L[𝕜] U) - S.G x) hinv hlin

/-- **Global Non-Resonant Analyticity of `resolventTotalField`:** -/
theorem analyticAt_resolventTotalField [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) {η : E} (hunit : IsUnit (1 - S.G η)) :
    AnalyticAt 𝕜 (resolventTotalField S) η :=
  ((ContinuousLinearMap.apply 𝕜 U S.u₀).analyticAt (lsResolvent S η)).comp
    (analyticAt_lsResolvent_of_isUnit S hunit)

/-- **Global Non-Resonant Analyticity of `resolventForwardMap`:** -/
theorem analyticAt_resolventForwardMap [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) {η : E} (hunit : IsUnit (1 - S.G η)) :
    AnalyticAt 𝕜 (resolventForwardMap S) η := by
  have hpair : AnalyticAt 𝕜 (fun x : E => (x, resolventTotalField S x)) η :=
    analyticAt_id.prod (analyticAt_resolventTotalField S hunit)
  exact AnalyticAt.comp (g := fun p : E × U => S.M p.1 p.2)
    (f := fun x : E => (x, resolventTotalField S x))
    (S.M.analyticAt_bilinear (η, resolventTotalField S η)) hpair

/-- **`C^∞` Smoothness of `resolventForwardMap` at Every Non-Resonant Contrast:** -/
theorem contDiffAt_resolventForwardMap [CompleteSpace U] [CompleteSpace F]
    (S : LippmannSchwingerSystem 𝕜 E U F) {η : E} (hunit : IsUnit (1 - S.G η)) (n : WithTop ℕ∞) :
    ContDiffAt 𝕜 n (resolventForwardMap S) η :=
  (analyticAt_resolventForwardMap S hunit).contDiffAt

private lemma eventually_distortedBorn_G_lt_one (S : LippmannSchwingerSystem 𝕜 E U F) (η_bg : E) :
    ∀ᶠ x in 𝓝 η_bg, ‖(distortedBornSystem S η_bg).G‖ * ‖x - η_bg‖ < 1 := by
  have hcont : Continuous (fun x : E => ‖(distortedBornSystem S η_bg).G‖ * ‖x - η_bg‖) :=
    continuous_const.mul (continuous_id.sub continuous_const).norm
  have hval : ‖(distortedBornSystem S η_bg).G‖ * ‖η_bg - η_bg‖ < 1 := by simp
  exact (hcont.tendsto η_bg).eventually (gt_mem_nhds hval)

/-- **Exact Global Non-Resonant Fréchet Derivative of `resolventForwardMap`:**
at EVERY non-resonant contrast `η_bg` (arbitrarily far beyond Born's ball!),
`HasFDerivAt (resolventForwardMap S) (distortedBornDeriv S η_bg) η_bg`! -/
theorem hasFDerivAt_resolventForwardMap [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) {η_bg : E} (hunit : IsUnit (1 - S.G η_bg)) :
    HasFDerivAt (resolventForwardMap S) (distortedBornDeriv S η_bg) η_bg := by
  have h0 : HasFDerivAt (distortedBornSystem S η_bg).forwardMap
      (distortedBornDeriv S η_bg) (η_bg - η_bg) := by
    rw [sub_self]
    simpa only [distortedBornSystem_firstBorn] using
      hasFDerivAt_forwardMap_zero (distortedBornSystem S η_bg)
  have hsub : HasFDerivAt (fun x : E => x - η_bg) (ContinuousLinearMap.id 𝕜 E) η_bg :=
    (hasFDerivAt_id η_bg).sub_const η_bg
  have hcomp : HasFDerivAt
      (fun x : E => (distortedBornSystem S η_bg).forwardMap (x - η_bg) +
        resolventForwardMap S η_bg)
      (distortedBornDeriv S η_bg) η_bg := by
    have h1 := (HasFDerivAt.comp (f := fun x : E => x - η_bg) η_bg h0 hsub).add_const
      (resolventForwardMap S η_bg)
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def] using h1
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [eventually_distortedBorn_G_lt_one S η_bg] with x hx
  have hrew : η_bg + (x - η_bg) = x := by abel
  have hfm := distortedBornSystem_forwardMap_eq S hunit hx
  rw [hrew] at hfm
  change resolventForwardMap S x =
    (distortedBornSystem S η_bg).forwardMap (x - η_bg) + resolventForwardMap S η_bg
  rw [hfm]
  abel

/-- Exact `fderiv` identity at every non-resonant contrast. -/
theorem fderiv_resolventForwardMap [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) {η_bg : E} (hunit : IsUnit (1 - S.G η_bg)) :
    fderiv 𝕜 (resolventForwardMap S) η_bg = distortedBornDeriv S η_bg :=
  (hasFDerivAt_resolventForwardMap S hunit).fderiv

/-- **Exact Derivative Transfer Lemma:**
inside the distorted-Born ball around `η_bg`, the Fréchet Jacobian of `distortedBornSystem S η_bg`
at perturbation `h` equals the true global distorted-Born derivative
`distortedBornDeriv S (η_bg + h)` identically! -/
theorem distortedBornDeriv_add_eq_forwardMapDeriv [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) {η_bg h : E} (hunit : IsUnit (1 - S.G η_bg))
    (hh : ‖(distortedBornSystem S η_bg).G‖ * ‖h‖ < 1) :
    distortedBornDeriv S (η_bg + h) = forwardMapDeriv (distortedBornSystem S η_bg) h := by
  let S_db := distortedBornSystem S η_bg
  have hunit_add : IsUnit (1 - S.G (η_bg + h)) :=
    isUnit_one_sub_G_add_of_distortedBorn S hunit hh
  have hd1 : HasFDerivAt S_db.forwardMap (forwardMapDeriv S_db h) h :=
    hasFDerivAt_forwardMap S_db hh
  have hd2 : HasFDerivAt (fun x : E => resolventForwardMap S (η_bg + x) -
      resolventForwardMap S η_bg) (distortedBornDeriv S (η_bg + h)) h := by
    have hadd : HasFDerivAt (fun x : E => η_bg + x) (ContinuousLinearMap.id 𝕜 E) h :=
      (hasFDerivAt_id h).const_add η_bg
    have h1 := ((hasFDerivAt_resolventForwardMap S hunit_add).comp h hadd).sub_const
      (resolventForwardMap S η_bg)
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def] using h1
  have hcont : Continuous (fun x : E => ‖S_db.G‖ * ‖x‖) :=
    continuous_const.mul continuous_norm
  have hev : S_db.forwardMap =ᶠ[𝓝 h]
      (fun x : E => resolventForwardMap S (η_bg + x) - resolventForwardMap S η_bg) := by
    filter_upwards [(hcont.tendsto h).eventually (gt_mem_nhds hh)] with x hx
    exact distortedBornSystem_forwardMap_eq S hunit hx
  exact (hd2.congr_of_eventuallyEq hev).unique hd1

end DistortedBornReCentering

/-!
## Section 2: Beyond-Born DBIM, Uniform Galerkin DBIM, Observable Morozov Stopping & Transfer
-/

section BeyondBornDBIMAndTransfer

variable {𝕜 E U F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Closed-Form Banach Distorted-Born Iterative Method (DBIM):**
re-centers Gauss–Newton at ANY non-resonant background `η_bg` (arbitrarily far beyond Born's
convergence radius!) using the distorted-Born system `distortedBornSystem S η_bg`. -/
def dbimIter (S : LippmannSchwingerSystem 𝕜 E U F) (η_bg : E) (K_db : F →L[𝕜] E)
    (ϕ : F) (η₀ : E) (n : ℕ) : E :=
  η_bg + lsGaussNewtonIter (distortedBornSystem S η_bg) K_db
    (ϕ - resolventForwardMap S η_bg) (η₀ - η_bg) n

@[simp] theorem dbimIter_zero (S : LippmannSchwingerSystem 𝕜 E U F) (η_bg : E) (K_db : F →L[𝕜] E)
    (ϕ : F) (η₀ : E) : dbimIter S η_bg K_db ϕ η₀ 0 = η₀ := by
  unfold dbimIter
  simp only [lsGaussNewtonIter_zero]
  abel

/-- **Projected Finite-Dimensional Galerkin DBIM (`ZERO Ring.inverse` in Jacobian Update):**
updates increments strictly inside `ran(P)` around the background `η_bg`. When `P η_bg = η_bg`,
every iterate lies strictly inside `ran(P)`. -/
def galerkinDbimIter (S : LippmannSchwingerSystem 𝕜 E U F) (η_bg : E) (K_db : F →L[𝕜] E)
    (P : E →L[𝕜] E) (N : ℕ) (ϕ : F) (η₀ : E) (n : ℕ) : E :=
  η_bg + galerkinGaussNewtonIter (distortedBornSystem S η_bg) K_db P N
    (ϕ - resolventForwardMap S η_bg) (η₀ - η_bg) n

theorem proj_galerkinDbimIter_sub (S : LippmannSchwingerSystem 𝕜 E U F) (η_bg : E)
    (K_db : F →L[𝕜] E) {P : E →L[𝕜] E} (hP_idem : ∀ x : E, P (P x) = P x)
    (N : ℕ) (ϕ : F) (η₀ : E) (n : ℕ) :
    P (galerkinDbimIter S η_bg K_db P N ϕ η₀ n - η_bg) =
      galerkinDbimIter S η_bg K_db P N ϕ η₀ n - η_bg := by
  have hsub : galerkinDbimIter S η_bg K_db P N ϕ η₀ n - η_bg =
      galerkinGaussNewtonIter (distortedBornSystem S η_bg) K_db P N
        (ϕ - resolventForwardMap S η_bg) (η₀ - η_bg) n := by
    unfold galerkinDbimIter; abel
  rw [hsub]
  exact proj_galerkinGaussNewtonIter (distortedBornSystem S η_bg) K_db hP_idem N _ _ n

theorem proj_galerkinDbimIter (S : LippmannSchwingerSystem 𝕜 E U F) {η_bg : E}
    (K_db : F →L[𝕜] E) {P : E →L[𝕜] E} (hP_idem : ∀ x : E, P (P x) = P x)
    (hP_bg : P η_bg = η_bg) (N : ℕ) (ϕ : F) (η₀ : E) (n : ℕ) :
    P (galerkinDbimIter S η_bg K_db P N ϕ η₀ n) = galerkinDbimIter S η_bg K_db P N ϕ η₀ n := by
  unfold galerkinDbimIter
  rw [map_add, hP_bg,
    proj_galerkinGaussNewtonIter (distortedBornSystem S η_bg) K_db hP_idem N _ _ n]

/-- **BEYOND-BORN QUADRATIC DBIM CONVERGENCE BASIN THEOREM:**
for ANY non-resonant strong background `η_bg` (`IsUnit (1 - S.G η_bg)`, NO Born smallness!) and
ANY bounded left inverse `K_db` of `distortedBornDeriv S η_bg` (`‖K_db‖ ≤ κ_db`), constructs an
explicit strictly positive basin radius `R_db > 0` such that:
1. Every `η` with `‖η - η_bg‖ ≤ R_db` is strictly non-resonant (`IsUnit (1 - S.G η)`);
2. On clean data, `dbimIter` converges **doubly-exponentially** (`O((1/2)^{2^n - 1})`) to EVERY
   strong target `η_*` with `‖η_* - η_bg‖ ≤ R_db / 2`;
3. On noisy data (`‖ϕ_δ - resolventForwardMap S η_*‖ ≤ δ_gn`, `4 κ_db δ_gn ≤ R_db / 2`),
   `dbimIter` reaches the **optimal linear noise floor** `(1/2)^n ‖η_* - η_bg‖ + 4 κ_db δ_gn`! -/
theorem exists_beyondBorn_dbim_quadratic_basin [CompleteSpace E] [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) (η_bg : E) (hunit : IsUnit (1 - S.G η_bg))
    (K_db : F →L[𝕜] E) (hleft : ∀ x : E, K_db (distortedBornDeriv S η_bg x) = x)
    {κ_db : ℝ} (hK_le : ‖K_db‖ ≤ κ_db) :
    ∃ R_db : ℝ, 0 < R_db ∧
      (∀ η : E, ‖η - η_bg‖ ≤ R_db → IsUnit (1 - S.G η)) ∧
      (∀ η_star : E, ‖η_star - η_bg‖ ≤ R_db / 2 →
        (∀ n : ℕ,
          ‖dbimIter S η_bg K_db (resolventForwardMap S η_star) η_bg n - η_star‖ ≤
            ‖η_star - η_bg‖ * (1 / 2 : ℝ) ^ (2 ^ n - 1)) ∧
        Tendsto (dbimIter S η_bg K_db (resolventForwardMap S η_star) η_bg) atTop (𝓝 η_star)) ∧
      (∀ (η_star : E) (ϕ_δ : F) (δ : ℝ),
        ‖η_star - η_bg‖ ≤ R_db / 2 → 0 ≤ δ → 4 * κ_db * δ ≤ R_db / 2 →
        ‖ϕ_δ - resolventForwardMap S η_star‖ ≤ δ →
        ∀ n : ℕ, ‖dbimIter S η_bg K_db ϕ_δ η_bg n - η_star‖ ≤
          (1 / 2 : ℝ) ^ n * ‖η_star - η_bg‖ + 4 * κ_db * δ) := by
  let S_db := distortedBornSystem S η_bg
  have hleft_db : ∀ x : E, K_db (S_db.firstBorn x) = x := by
    intro x
    rw [distortedBornSystem_firstBorn]
    exact hleft x
  obtain ⟨R_db, hRdb_pos, hθ_le, hβ_le, hQR_le⟩ := exists_gaussNewton_basin_radius S_db K_db
  have hθ : ‖S_db.G‖ * R_db < 1 := by linarith only [hθ_le]
  have hβ : ‖K_db‖ * (‖S_db.M‖ * ‖S_db.G‖ * ‖S_db.u₀‖ * R_db * 2 / (1 - ‖S_db.G‖ * R_db) ^ 2) < 1 :=
    by linarith only [hβ_le]
  let θ_b := ‖S_db.G‖ * R_db
  let β_b := ‖K_db‖ * (‖S_db.M‖ * ‖S_db.G‖ * ‖S_db.u₀‖ * R_db * 2 / (1 - θ_b) ^ 2)
  let L_inv := ‖K_db‖ / (1 - β_b)
  let Q := L_inv * (‖S_db.M‖ * ‖S_db.G‖ * ‖S_db.u₀‖ / (1 - θ_b) ^ 3)
  have hQ_nn : 0 ≤ Q := by dsimp only [Q, L_inv]; positivity
  have hL_le : 2 * L_inv ≤ 4 * κ_db := by
    have h1β : (1 / 2 : ℝ) ≤ 1 - β_b := by linarith only [hβ_le]
    have hinv : L_inv ≤ 2 * ‖K_db‖ := by
      dsimp only [L_inv]
      rw [div_le_iff₀ (by linarith only [h1β])]
      nlinarith only [h1β, norm_nonneg K_db]
    linarith only [hinv, hK_le]
  refine ⟨R_db, hRdb_pos, ?_, ?_, ?_⟩
  · intro η hη
    have hh : ‖S_db.G‖ * ‖η - η_bg‖ < 1 :=
      (mul_le_mul_of_nonneg_left hη (norm_nonneg S_db.G)).trans_lt hθ
    have hrew : η_bg + (η - η_bg) = η := by abel
    have hu := isUnit_one_sub_G_add_of_distortedBorn S hunit hh
    rwa [hrew] at hu
  · intro η_star hη
    let h_star : E := η_star - η_bg
    have hrew : η_bg + h_star = η_star := by dsimp only [h_star]; abel
    have hGstar : ‖S_db.G‖ * ‖h_star‖ < 1 :=
      (mul_le_mul_of_nonneg_left (by linarith only [hη, hRdb_pos]) (norm_nonneg S_db.G)).trans_lt hθ
    have hfm : S_db.forwardMap h_star =
        resolventForwardMap S η_star - resolventForwardMap S η_bg := by
      have h1 := distortedBornSystem_forwardMap_eq S hunit hGstar
      rwa [hrew] at h1
    have h0sub : ‖(0 : E) - h_star‖ = ‖h_star‖ := by rw [zero_sub, norm_neg]
    have hball : ‖h_star‖ + ‖(0 : E) - h_star‖ ≤ R_db := by rw [h0sub]; linarith only [hη]
    have hq_le : Q * ‖(0 : E) - h_star‖ ≤ 1 / 2 := by
      rw [h0sub]
      calc Q * ‖h_star‖
          ≤ Q * R_db := mul_le_mul_of_nonneg_left (by linarith only [hη, hRdb_pos]) hQ_nn
        _ ≤ 1 / 2 := hQR_le
    have hq : Q * ‖(0 : E) - h_star‖ < 1 := by linarith only [hq_le]
    have hiter_eq : ∀ n : ℕ,
        dbimIter S η_bg K_db (resolventForwardMap S η_star) η_bg n =
          η_bg + lsGaussNewtonIter S_db K_db (S_db.forwardMap h_star) 0 n := fun n => by
      unfold dbimIter
      rw [hfm, sub_self]
    refine ⟨fun n => ?_, ?_⟩
    · rw [hiter_eq n]
      have hsub_eq : η_bg + lsGaussNewtonIter S_db K_db (S_db.forwardMap h_star) 0 n - η_star =
          lsGaussNewtonIter S_db K_db (S_db.forwardMap h_star) 0 n - h_star := by
        dsimp only [h_star]; abel
      rw [hsub_eq]
      have hclean :=
        (norm_lsGaussNewtonIter_clean_quadratic_le S_db K_db hleft_db hθ hβ hball hq n).1
      have hpow : (Q * ‖(0 : E) - h_star‖) ^ (2 ^ n - 1) ≤ (1 / 2 : ℝ) ^ (2 ^ n - 1) :=
        pow_le_pow_left₀ (mul_nonneg hQ_nn (norm_nonneg _)) hq_le _
      rw [h0sub] at hclean hpow
      exact hclean.trans (mul_le_mul_of_nonneg_left hpow (norm_nonneg _))
    · have ht := tendsto_lsGaussNewtonIter_clean S_db K_db hleft_db hθ hβ hball hq
      have ht2 : Tendsto (fun n => η_bg + lsGaussNewtonIter S_db K_db (S_db.forwardMap h_star) 0 n)
          atTop (𝓝 (η_bg + h_star)) := tendsto_const_nhds.add ht
      rw [hrew] at ht2
      exact ht2.congr (fun n => (hiter_eq n).symm)
  · intro η_star ϕ_δ δ hη hδ hδ_bas hnoise n
    let h_star : E := η_star - η_bg
    have hrew : η_bg + h_star = η_star := by dsimp only [h_star]; abel
    have hGstar : ‖S_db.G‖ * ‖h_star‖ < 1 :=
      (mul_le_mul_of_nonneg_left (by linarith only [hη, hRdb_pos]) (norm_nonneg S_db.G)).trans_lt hθ
    have hfm : S_db.forwardMap h_star =
        resolventForwardMap S η_star - resolventForwardMap S η_bg := by
      have h1 := distortedBornSystem_forwardMap_eq S hunit hGstar
      rwa [hrew] at h1
    have hnoise_db : ‖(ϕ_δ - resolventForwardMap S η_bg) - S_db.forwardMap h_star‖ ≤ δ := by
      rw [hfm]
      have hsub : (ϕ_δ - resolventForwardMap S η_bg) -
          (resolventForwardMap S η_star - resolventForwardMap S η_bg) =
          ϕ_δ - resolventForwardMap S η_star := by abel
      rwa [hsub]
    have h0sub : ‖(0 : E) - h_star‖ = ‖h_star‖ := by rw [zero_sub, norm_neg]
    have hQρ : Q * (R_db / 2) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (by linarith only [hRdb_pos] : R_db / 2 ≤ R_db) hQ_nn).trans hQR_le
    have hnb : 2 * L_inv * δ ≤ R_db / 2 :=
      (mul_le_mul_of_nonneg_right hL_le hδ).trans hδ_bas
    have hnoisy := (norm_lsGaussNewtonIter_noisy_le S_db K_db hleft_db hθ hβ hδ
      (by linarith only [hη] : ‖h_star‖ + R_db / 2 ≤ R_db)
      (by rw [h0sub]; exact hη) hQρ hnb hnoise_db n).1
    rw [h0sub] at hnoisy
    have hsub_eq : dbimIter S η_bg K_db ϕ_δ η_bg n - η_star =
        lsGaussNewtonIter S_db K_db (ϕ_δ - resolventForwardMap S η_bg) 0 n - h_star := by
      unfold dbimIter
      rw [sub_self]
      dsimp only [h_star]
      abel
    rw [hsub_eq]
    exact hnoisy.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hL_le hδ))

/-- **Explicit Uniform Galerkin & Bi-Lipschitz Basin Radius from Operator-Norm Upper Bounds:**
depends ONLY on monotone upper bounds `(κ, M_bnd, G_bnd, U_bnd)` so that it remains uniform across
an entire perturbation neighborhood of backgrounds `η_bg`! -/
def explicitUniformGalerkinRadius (κ M_bnd G_bnd U_bnd : ℝ) : ℝ :=
  (4 * (G_bnd + 1) + 64 * (κ * M_bnd * G_bnd * U_bnd + 1))⁻¹

theorem explicitUniformGalerkinRadius_pos {κ M_bnd G_bnd U_bnd : ℝ}
    (hκ : 0 ≤ κ) (hM : 0 ≤ M_bnd) (hG : 0 ≤ G_bnd) (hU : 0 ≤ U_bnd) :
    0 < explicitUniformGalerkinRadius κ M_bnd G_bnd U_bnd := by
  unfold explicitUniformGalerkinRadius
  positivity

/-- **Uniform-Norm-Bound Galerkin & Two-Sided Bi-Lipschitz Theorem:**
for ANY `LippmannSchwingerSystem` `S` and left inverse `K` satisfying upper bounds
`‖K‖ ≤ κ`, `‖S.M‖ ≤ M_bnd`, `‖S.G‖ ≤ G_bnd`, `‖S.u₀‖ ≤ U_bnd`, the explicit uniform radius
`R_u := explicitUniformGalerkinRadius κ M_bnd G_bnd U_bnd` simultaneously certifies:
1. `‖S.G‖ * R_u ≤ 1 / 4`;
2. Two-sided bi-Lipschitz equivalence on `‖u‖ ≤ R_u`, `‖η_*‖ ≤ R_u / 2` with
   `M_D := 4 * M_bnd * U_bnd`;
3. Full projected finite-`N` polynomial Galerkin–Neumann refinement (`ZERO Ring.inverse`)! -/
theorem uniform_galerkin_and_biLipschitz_of_norm_bounds [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) (K : F →L[𝕜] E)
    (hleft : ∀ x : E, K (S.firstBorn x) = x)
    {κ M_bnd G_bnd U_bnd : ℝ} (hK_le : ‖K‖ ≤ κ) (hM_le : ‖S.M‖ ≤ M_bnd)
    (hG_le : ‖S.G‖ ≤ G_bnd) (hU_le : ‖S.u₀‖ ≤ U_bnd) :
    let R_u := explicitUniformGalerkinRadius κ M_bnd G_bnd U_bnd
    let M_D := 4 * M_bnd * U_bnd
    0 < R_u ∧ ‖S.G‖ * R_u ≤ 1 / 4 ∧
      (∀ u η_star : E, ‖u‖ ≤ R_u → ‖η_star‖ ≤ R_u / 2 →
        ‖S.forwardMap u - S.forwardMap η_star‖ ≤ M_D * ‖u - η_star‖ ∧
          ‖u - η_star‖ ≤ 2 * κ * ‖S.forwardMap u - S.forwardMap η_star‖) ∧
      (∀ (P : E →L[𝕜] E), (∀ x : E, P (P x) = P x) → ‖P‖ ≤ 1 →
        ∀ (N : ℕ), 1 ≤ N →
        ∀ (η_star η₀ : E) (ρ₀ ε_P δ_gn : ℝ) (ϕ_δ : F),
          0 ≤ ε_P → 0 ≤ δ_gn →
          ‖η_star‖ ≤ R_u / 2 → ‖P η₀ - η_star‖ ≤ ρ₀ → ρ₀ ≤ R_u / 2 →
          ‖η_star - P η_star‖ ≤ ε_P → ‖ϕ_δ - S.forwardMap η_star‖ ≤ δ_gn →
          2 * (1 + 2 * κ * M_D) * ε_P + 4 * κ * δ_gn ≤ R_u / 2 →
          (∀ n : ℕ, P (galerkinGaussNewtonIter S K P N ϕ_δ η₀ n) =
              galerkinGaussNewtonIter S K P N ϕ_δ η₀ n) ∧
          (∀ n : ℕ, ‖galerkinGaussNewtonIter S K P N ϕ_δ η₀ n - η_star‖ ≤
              (1 / 2 : ℝ) ^ n * ρ₀ + 2 * (1 + 2 * κ * M_D) * ε_P + 4 * κ * δ_gn) ∧
          (0 < (1 + 2 * κ * M_D) * ε_P + 2 * κ * δ_gn →
            ∀ n : ℕ,
              Nat.ceil (Real.log (ρ₀ / ((1 + 2 * κ * M_D) * ε_P + 2 * κ * δ_gn)) / Real.log 2) ≤
                n →
              ‖galerkinGaussNewtonIter S K P N ϕ_δ η₀ n - η_star‖ ≤
                3 * (1 + 2 * κ * M_D) * ε_P + 6 * κ * δ_gn)) := by
  intro R_u M_D
  have hκ_nn : 0 ≤ κ := (norm_nonneg K).trans hK_le
  have hM_nn : 0 ≤ M_bnd := (norm_nonneg S.M).trans hM_le
  have hG_nn : 0 ≤ G_bnd := (norm_nonneg S.G).trans hG_le
  have hU_nn : 0 ≤ U_bnd := (norm_nonneg S.u₀).trans hU_le
  have hRu_pos : 0 < R_u := explicitUniformGalerkinRadius_pos hκ_nn hM_nn hG_nn hU_nn
  let C_bnd : ℝ := κ * M_bnd * G_bnd * U_bnd
  let C_sys : ℝ := ‖K‖ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖
  let D : ℝ := 4 * (G_bnd + 1) + 64 * (C_bnd + 1)
  have hC_nn : 0 ≤ C_sys := by dsimp only [C_sys]; positivity
  have hCbnd_nn : 0 ≤ C_bnd := by dsimp only [C_bnd]; positivity
  have hC_le : C_sys ≤ C_bnd := by
    dsimp only [C_sys, C_bnd]
    have h1 : ‖K‖ * ‖S.M‖ ≤ κ * M_bnd :=
      mul_le_mul hK_le hM_le (norm_nonneg S.M) hκ_nn
    have h2 : ‖K‖ * ‖S.M‖ * ‖S.G‖ ≤ κ * M_bnd * G_bnd :=
      mul_le_mul h1 hG_le (norm_nonneg S.G) (mul_nonneg hκ_nn hM_nn)
    exact mul_le_mul h2 hU_le (norm_nonneg S.u₀) (mul_nonneg (mul_nonneg hκ_nn hM_nn) hG_nn)
  have hD_pos : 0 < D := by dsimp only [D]; linarith only [hG_nn, hCbnd_nn]
  have hRu_eq : R_u = D⁻¹ := rfl
  have hG_Ru : ‖S.G‖ * R_u ≤ 1 / 4 := by
    calc ‖S.G‖ * R_u ≤ G_bnd * D⁻¹ := mul_le_mul_of_nonneg_right hG_le hRu_pos.le
      _ = G_bnd / D := (div_eq_mul_inv G_bnd D).symm
      _ ≤ 1 / 4 := by
          rw [div_le_div_iff₀ hD_pos (by norm_num : (0 : ℝ) < 4)]
          dsimp only [D]; linarith only [hG_nn, hCbnd_nn]
  have hCRu : C_sys * R_u ≤ 1 / 64 := by
    calc C_sys * R_u ≤ C_bnd * D⁻¹ := mul_le_mul_of_nonneg_right hC_le hRu_pos.le
      _ = C_bnd / D := (div_eq_mul_inv C_bnd D).symm
      _ ≤ 1 / 64 := by
          rw [div_le_div_iff₀ hD_pos (by norm_num : (0 : ℝ) < 64)]
          dsimp only [D]; linarith only [hG_nn, hCbnd_nn]
  have h16C : 16 * (‖K‖ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖) * R_u ≤ 1 / 2 := by
    have heq : 16 * (‖K‖ * ‖S.M‖ * ‖S.G‖ * ‖S.u₀‖) * R_u = 16 * (C_sys * R_u) := by
      dsimp only [C_sys]; ring
    linarith only [heq, hCRu]
  have hMU_le : 4 * ‖S.M‖ * ‖S.u₀‖ ≤ M_D := by
    dsimp only [M_D]
    have h1 : ‖S.M‖ * ‖S.u₀‖ ≤ M_bnd * U_bnd := mul_le_mul hM_le hU_le (norm_nonneg S.u₀) hM_nn
    linarith only [h1]
  have hθ : ‖S.G‖ * R_u < 1 := by linarith only [hG_Ru]
  let θ_b := ‖S.G‖ * R_u
  have h1θ : (3 / 4 : ℝ) ≤ 1 - θ_b := by dsimp only [θ_b]; linarith only [hG_Ru]
  have hsq : (1 / 2 : ℝ) ≤ (1 - θ_b) ^ 2 := by nlinarith only [h1θ]
  have hcube : (1 / 4 : ℝ) ≤ (1 - θ_b) ^ 3 := by nlinarith only [h1θ, hsq]
  let β_b := ‖K‖ * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ * R_u * 2 / (1 - θ_b) ^ 2)
  have hβ4 : β_b ≤ 1 / 4 := by
    have heq : β_b = (2 * (C_sys * R_u)) / (1 - θ_b) ^ 2 := by
      dsimp only [β_b, C_sys]; ring
    rw [heq, div_le_iff₀ (by linarith only [hsq])]
    nlinarith only [hCRu, hsq]
  let L_inv := ‖K‖ / (1 - β_b)
  let M_Db := ‖S.M‖ * ‖S.u₀‖ / (1 - θ_b) ^ 2
  let Q := L_inv * (‖S.M‖ * ‖S.G‖ * ‖S.u₀‖ / (1 - θ_b) ^ 3)
  have h1β : (3 / 4 : ℝ) ≤ 1 - β_b := by linarith only [hβ4]
  have hL_nn : 0 ≤ L_inv := by dsimp only [L_inv]; positivity
  have hQ_nn : 0 ≤ Q := by dsimp only [Q, L_inv]; positivity
  have hQR : Q * R_u ≤ 1 / 4 := by
    have heq : Q * R_u = (C_sys * R_u) / ((1 - β_b) * (1 - θ_b) ^ 3) := by
      dsimp only [Q, L_inv, C_sys]
      rw [div_mul_div_comm, div_mul_eq_mul_div]
      congr 1; ring
    have hden_ge : (3 / 16 : ℝ) ≤ (1 - β_b) * (1 - θ_b) ^ 3 := by nlinarith only [h1β, hcube]
    rw [heq, div_le_iff₀ (by linarith only [hden_ge])]
    linarith only [hCRu, hden_ge]
  have hL_le : L_inv ≤ 2 * κ := by
    have h1 : L_inv ≤ 2 * ‖K‖ := by
      dsimp only [L_inv]
      rw [div_le_iff₀ (by linarith only [h1β])]
      nlinarith only [h1β, norm_nonneg K]
    linarith only [h1, hK_le]
  have hMD_le : M_Db ≤ M_D := by
    have h1 : M_Db ≤ 4 * ‖S.M‖ * ‖S.u₀‖ := by
      dsimp only [M_Db]
      rw [div_le_iff₀ (by linarith only [hsq])]
      nlinarith only [hsq, mul_nonneg (norm_nonneg S.M) (norm_nonneg S.u₀)]
    exact h1.trans hMU_le
  have hMDb_nn : 0 ≤ M_Db := by dsimp only [M_Db]; positivity
  have hLMD_le : 1 + L_inv * M_Db ≤ 1 + 2 * κ * M_D := by
    have hmul : L_inv * M_Db ≤ (2 * κ) * M_D :=
      mul_le_mul hL_le hMD_le hMDb_nn (by linarith only [hκ_nn])
    linarith only [hmul]
  refine ⟨hRu_pos, hG_Ru, ?_, ?_⟩
  · intro u η_star hu hη
    obtain ⟨hup, hlo⟩ :=
      forwardMap_twoSided_biLipschitz_of_bounds S K hleft hK_le hG_Ru h16C hu hη
    exact ⟨hup.trans (mul_le_mul_of_nonneg_right hMU_le (norm_nonneg _)), hlo⟩
  · intro P hP_idem hP_norm N hN η_star η₀ ρ₀ ε_P δ_gn ϕ_δ hεP hδ_gn
      hstar_half hinit hρ_half hproj hnoise hfl_half
    have hρ_nn : 0 ≤ ρ₀ := (norm_nonneg (P η₀ - η_star)).trans hinit
    have hQρ : Q * (R_u / 2) ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left (by linarith only [hRu_pos] : R_u / 2 ≤ R_u) hQ_nn).trans hQR
    have hfl_b : 2 * ((1 + L_inv * M_Db) * ε_P + L_inv * δ_gn) ≤ R_u / 2 := by
      have h1 : (1 + L_inv * M_Db) * ε_P ≤ (1 + 2 * κ * M_D) * ε_P :=
        mul_le_mul_of_nonneg_right hLMD_le hεP
      have h2 : L_inv * δ_gn ≤ 2 * κ * δ_gn := mul_le_mul_of_nonneg_right hL_le hδ_gn
      linarith only [h1, h2, hfl_half]
    have hrate : ∀ n : ℕ, ‖galerkinGaussNewtonIter S K P N ϕ_δ η₀ n - η_star‖ ≤
        (1 / 2 : ℝ) ^ n * ρ₀ + 2 * (1 + 2 * κ * M_D) * ε_P + 4 * κ * δ_gn := fun n => by
      have hstep := (norm_galerkinGaussNewtonIter_le S K hleft hP_idem hP_norm hN hθ hβ4
        hεP hδ_gn (by linarith only [hstar_half] : ‖η_star‖ + R_u / 2 ≤ R_u)
        (hinit.trans hρ_half) hQρ hfl_b hproj hnoise n).1
      have h1 : (1 / 2 : ℝ) ^ n * ‖P η₀ - η_star‖ ≤ (1 / 2 : ℝ) ^ n * ρ₀ :=
        mul_le_mul_of_nonneg_left hinit (by positivity)
      have h2 : 2 * (1 + L_inv * M_Db) * ε_P ≤ 2 * (1 + 2 * κ * M_D) * ε_P := by
        have hm := mul_le_mul_of_nonneg_right hLMD_le hεP
        linarith only [hm]
      have h3 : 2 * L_inv * δ_gn ≤ 4 * κ * δ_gn := by
        have hm := mul_le_mul_of_nonneg_right hL_le hδ_gn
        linarith only [hm]
      linarith only [hstep, h1, h2, h3]
    refine ⟨proj_galerkinGaussNewtonIter S K hP_idem N ϕ_δ η₀, hrate, fun hfl_pos n hn => ?_⟩
    have hhalf := half_pow_mul_le_of_ceil_log2 hρ_nn hfl_pos hn
    have hr := hrate n
    linarith only [hhalf, hr]

/-- **100% Observable Beyond-Born Morozov Discrepancy Stopping Predicate:**
checks ONLY whether `‖u t - η_bg‖ ≤ R_db` AND `‖resolventForwardMap S (u t) - ϕ_δ‖ ≤ τ_thresh`.
Uses **ZERO knowledge of `(α, S_H, ρ₀)`**! -/
def dbimMorozovStopPred (S : LippmannSchwingerSystem 𝕜 E U F) (η_bg : E)
    (R_db τ_thresh : ℝ) (ϕ_δ : F) (u : ℕ → E) (t : ℕ) : Prop :=
  ‖u t - η_bg‖ ≤ R_db ∧ ‖resolventForwardMap S (u t) - ϕ_δ‖ ≤ τ_thresh

/-- **100% Observable Beyond-Born Morozov Stopping Index:** -/
def dbimMorozovStopIndex (S : LippmannSchwingerSystem 𝕜 E U F) (η_bg : E)
    (R_db τ_thresh : ℝ) (ϕ_δ : F) (u : ℕ → E) : ℕ :=
  open Classical in
  if h : ∃ t : ℕ, dbimMorozovStopPred S η_bg R_db τ_thresh ϕ_δ u t then
    Nat.find h
  else
    0

/-- **100% Observable Beyond-Born Morozov Stopped Reconstructor:** -/
def dbimMorozovRecon (S : LippmannSchwingerSystem 𝕜 E U F) (η_bg : E)
    (R_db τ_thresh : ℝ) (ϕ_δ : F) (u : ℕ → E) : E :=
  u (dbimMorozovStopIndex S η_bg R_db τ_thresh ϕ_δ u)

theorem dbimMorozovStopIndex_le_and_spec (S : LippmannSchwingerSystem 𝕜 E U F) (η_bg : E)
    {R_db τ_thresh : ℝ} {ϕ_δ : F} {u : ℕ → E} {t₀ : ℕ}
    (ht₀ : dbimMorozovStopPred S η_bg R_db τ_thresh ϕ_δ u t₀) :
    dbimMorozovStopIndex S η_bg R_db τ_thresh ϕ_δ u ≤ t₀ ∧
      dbimMorozovStopPred S η_bg R_db τ_thresh ϕ_δ u
        (dbimMorozovStopIndex S η_bg R_db τ_thresh ϕ_δ u) := by
  classical
  have hex : ∃ t : ℕ, dbimMorozovStopPred S η_bg R_db τ_thresh ϕ_δ u t := ⟨t₀, ht₀⟩
  unfold dbimMorozovStopIndex
  simp only [hex, dite_true]
  exact ⟨Nat.find_min' hex ht₀, Nat.find_spec hex⟩

/-- **ABSTRACT BEYOND-BORN MOROZOV TERMINATION & OPTIMAL LINEAR ACCURACY THEOREM:**
for ANY non-resonant background `η_bg`, ANY beyond-Born bi-Lipschitz basin `R_db`, ANY strong target
`η_*` (`‖η_* - η_bg‖ ≤ R_db / 2`), ANY noisy measurement `ϕ_δ` (`‖ϕ_δ - Φ_res(η_*)‖ ≤ δ_gn`,
`10 κ_db δ_gn ≤ R_db / 2`), and ANY unknown oracle scale `t₀` achieving
`‖u t₀ - η_*‖ ≤ 10 κ_db δ_gn`, the observable stopping rule with `τ := (1 + 10 κ_db M_db) δ_gn`
guarantees:
1. Finite termination `t_stop ≤ t₀` and basin membership `‖recon_stop - η_bg‖ ≤ R_db`;
2. **A posteriori optimal linear accuracy**
   `‖recon_stop - η_*‖ ≤ 4 κ_db (1 + 5 κ_db M_db) δ_gn`! -/
theorem dbimMorozov_terminates_and_optimal (S : LippmannSchwingerSystem 𝕜 E U F) (η_bg : E)
    {κ_db M_db R_db δ_gn : ℝ} (hκ_nn : 0 ≤ κ_db) (hM_nn : 0 ≤ M_db) {η_star : E}
    (hbiLip : ∀ w : E, ‖w - η_bg‖ ≤ R_db →
      ‖resolventForwardMap S w - resolventForwardMap S η_star‖ ≤ M_db * ‖w - η_star‖ ∧
        ‖w - η_star‖ ≤ 2 * κ_db * ‖resolventForwardMap S w - resolventForwardMap S η_star‖)
    {ϕ_δ : F} {u : ℕ → E} {t₀ : ℕ}
    (hη_half : ‖η_star - η_bg‖ ≤ R_db / 2)
    (h10κ : 10 * κ_db * δ_gn ≤ R_db / 2)
    (hnoise : ‖ϕ_δ - resolventForwardMap S η_star‖ ≤ δ_gn)
    (horacle : ‖u t₀ - η_star‖ ≤ 10 * κ_db * δ_gn) :
    let τ := (1 + 10 * κ_db * M_db) * δ_gn
    dbimMorozovStopIndex S η_bg R_db τ ϕ_δ u ≤ t₀ ∧
      ‖dbimMorozovRecon S η_bg R_db τ ϕ_δ u - η_bg‖ ≤ R_db ∧
      ‖dbimMorozovRecon S η_bg R_db τ ϕ_δ u - η_star‖ ≤
        4 * κ_db * (1 + 5 * κ_db * M_db) * δ_gn := by
  intro τ
  have hut₀_le : ‖u t₀ - η_bg‖ ≤ R_db := by
    have htri : ‖u t₀ - η_bg‖ ≤ ‖u t₀ - η_star‖ + ‖η_star - η_bg‖ := by
      have heq : u t₀ - η_bg = (u t₀ - η_star) + (η_star - η_bg) := by abel
      rw [heq]
      exact norm_add_le _ _
    linarith only [htri, horacle, h10κ, hη_half]
  have hres_t₀ : ‖resolventForwardMap S (u t₀) - ϕ_δ‖ ≤ τ := by
    have hlip := (hbiLip (u t₀) hut₀_le).1
    have h1 : ‖resolventForwardMap S (u t₀) - resolventForwardMap S η_star‖ ≤
        M_db * (10 * κ_db * δ_gn) :=
      hlip.trans (mul_le_mul_of_nonneg_left horacle hM_nn)
    have h2 : ‖resolventForwardMap S η_star - ϕ_δ‖ ≤ δ_gn := by
      rwa [norm_sub_rev]
    have htri : ‖resolventForwardMap S (u t₀) - ϕ_δ‖ ≤
        ‖resolventForwardMap S (u t₀) - resolventForwardMap S η_star‖ +
          ‖resolventForwardMap S η_star - ϕ_δ‖ := by
      have heq : resolventForwardMap S (u t₀) - ϕ_δ =
          (resolventForwardMap S (u t₀) - resolventForwardMap S η_star) +
            (resolventForwardMap S η_star - ϕ_δ) := by abel
      rw [heq]
      exact norm_add_le _ _
    dsimp only [τ]
    linarith only [htri, h1, h2]
  obtain ⟨hle, hspec⟩ := dbimMorozovStopIndex_le_and_spec S η_bg ⟨hut₀_le, hres_t₀⟩
  refine ⟨hle, hspec.1, ?_⟩
  have hinv := (hbiLip _ hspec.1).2
  have htri : ‖resolventForwardMap S (dbimMorozovRecon S η_bg R_db τ ϕ_δ u) -
      resolventForwardMap S η_star‖ ≤ τ + δ_gn := by
    have heq : resolventForwardMap S (dbimMorozovRecon S η_bg R_db τ ϕ_δ u) -
        resolventForwardMap S η_star =
        (resolventForwardMap S (dbimMorozovRecon S η_bg R_db τ ϕ_δ u) - ϕ_δ) +
          (ϕ_δ - resolventForwardMap S η_star) := by abel
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add hspec.2 hnoise)
  have hbound : ‖dbimMorozovRecon S η_bg R_db τ ϕ_δ u - η_star‖ ≤ 2 * κ_db * (τ + δ_gn) :=
    hinv.trans (mul_le_mul_of_nonneg_left htri (by linarith only [hκ_nn]))
  have heq : 2 * κ_db * (τ + δ_gn) = 4 * κ_db * (1 + 5 * κ_db * M_db) * δ_gn := by
    dsimp only [τ]; ring
  exact hbound.trans_eq heq

/-- **Unified Beyond-Born Galerkin DBIM + Two-Sided Bi-Lipschitz Basin Around Any Non-Resonant
Background `η_bg`:**
transfers `uniform_galerkin_and_biLipschitz_of_norm_bounds` directly to `distortedBornSystem S η_bg`
with explicit uniform radius `explicitUniformGalerkinRadius κ_db M_bnd G_bnd U_bnd`. -/
theorem beyondBorn_galerkinDbim_and_biLipschitz_of_bounds [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) (η_bg : E) (hunit : IsUnit (1 - S.G η_bg))
    (K_db : F →L[𝕜] E) (hleft : ∀ x : E, K_db (distortedBornDeriv S η_bg x) = x)
    {κ_db M_bnd G_bnd U_bnd : ℝ} (hK_le : ‖K_db‖ ≤ κ_db)
    (hM_le : ‖(distortedBornSystem S η_bg).M‖ ≤ M_bnd)
    (hG_le : ‖(distortedBornSystem S η_bg).G‖ ≤ G_bnd)
    (hU_le : ‖resolventTotalField S η_bg‖ ≤ U_bnd) :
    let R_db := explicitUniformGalerkinRadius κ_db M_bnd G_bnd U_bnd
    let M_db := 4 * M_bnd * U_bnd
    0 < R_db ∧
      (∀ u : E, ‖u - η_bg‖ ≤ R_db → IsUnit (1 - S.G u)) ∧
      (∀ u η_star : E, ‖u - η_bg‖ ≤ R_db → ‖η_star - η_bg‖ ≤ R_db / 2 →
        ‖resolventForwardMap S u - resolventForwardMap S η_star‖ ≤ M_db * ‖u - η_star‖ ∧
          ‖u - η_star‖ ≤ 2 * κ_db * ‖resolventForwardMap S u - resolventForwardMap S η_star‖) ∧
      (∀ (P : E →L[𝕜] E), (∀ x : E, P (P x) = P x) → ‖P‖ ≤ 1 →
        ∀ (N : ℕ), 1 ≤ N →
        ∀ (η_star η₀ : E) (ρ₀ ε_P δ_gn : ℝ) (ϕ_δ : F),
          0 ≤ ε_P → 0 ≤ δ_gn →
          ‖η_star - η_bg‖ ≤ R_db / 2 → ‖P (η₀ - η_bg) - (η_star - η_bg)‖ ≤ ρ₀ →
          ρ₀ ≤ R_db / 2 → ‖(η_star - η_bg) - P (η_star - η_bg)‖ ≤ ε_P →
          ‖ϕ_δ - resolventForwardMap S η_star‖ ≤ δ_gn →
          2 * (1 + 2 * κ_db * M_db) * ε_P + 4 * κ_db * δ_gn ≤ R_db / 2 →
          (∀ n : ℕ, P (galerkinDbimIter S η_bg K_db P N ϕ_δ η₀ n - η_bg) =
              galerkinDbimIter S η_bg K_db P N ϕ_δ η₀ n - η_bg) ∧
          (∀ n : ℕ, ‖galerkinDbimIter S η_bg K_db P N ϕ_δ η₀ n - η_star‖ ≤
              (1 / 2 : ℝ) ^ n * ρ₀ + 2 * (1 + 2 * κ_db * M_db) * ε_P + 4 * κ_db * δ_gn) ∧
          (0 < (1 + 2 * κ_db * M_db) * ε_P + 2 * κ_db * δ_gn →
            ∀ n : ℕ,
              Nat.ceil (Real.log (ρ₀ / ((1 + 2 * κ_db * M_db) * ε_P + 2 * κ_db * δ_gn)) /
                Real.log 2) ≤ n →
              ‖galerkinDbimIter S η_bg K_db P N ϕ_δ η₀ n - η_star‖ ≤
                3 * (1 + 2 * κ_db * M_db) * ε_P + 6 * κ_db * δ_gn)) := by
  intro R_db M_db
  let S_db := distortedBornSystem S η_bg
  have hleft_db : ∀ x : E, K_db (S_db.firstBorn x) = x := fun x => by
    rw [distortedBornSystem_firstBorn]; exact hleft x
  obtain ⟨hRdb_pos, hG_Rdb, hbiLip_db, href_db⟩ :=
    uniform_galerkin_and_biLipschitz_of_norm_bounds S_db K_db hleft_db hK_le hM_le hG_le hU_le
  have hG_lt1 : ∀ x : E, ‖x - η_bg‖ ≤ R_db → ‖S_db.G‖ * ‖x - η_bg‖ < 1 := fun x hx => by
    have h1 : ‖S_db.G‖ * ‖x - η_bg‖ ≤ ‖S_db.G‖ * R_db :=
      mul_le_mul_of_nonneg_left hx (norm_nonneg S_db.G)
    linarith only [h1, hG_Rdb]
  have hfm_sub : ∀ x : E, ‖x - η_bg‖ ≤ R_db →
      S_db.forwardMap (x - η_bg) = resolventForwardMap S x - resolventForwardMap S η_bg := by
    intro x hx
    have h1 := distortedBornSystem_forwardMap_eq S hunit (hG_lt1 x hx)
    have hrew : η_bg + (x - η_bg) = x := by abel
    rwa [hrew] at h1
  refine ⟨hRdb_pos, ?_, ?_, ?_⟩
  · intro u hu
    have h1 := isUnit_one_sub_G_add_of_distortedBorn S hunit (hG_lt1 u hu)
    have hrew : η_bg + (u - η_bg) = u := by abel
    rwa [hrew] at h1
  · intro u η_star hu hη
    have hη_le : ‖η_star - η_bg‖ ≤ R_db := by linarith only [hη, hRdb_pos]
    obtain ⟨hup, hlo⟩ := hbiLip_db (u - η_bg) (η_star - η_bg) hu hη
    rw [hfm_sub u hu, hfm_sub η_star hη_le] at hup hlo
    have hdiff_fm : (resolventForwardMap S u - resolventForwardMap S η_bg) -
        (resolventForwardMap S η_star - resolventForwardMap S η_bg) =
        resolventForwardMap S u - resolventForwardMap S η_star := by abel
    have hdiff_x : (u - η_bg) - (η_star - η_bg) = u - η_star := by abel
    rw [hdiff_fm, hdiff_x] at hup hlo
    exact ⟨hup, hlo⟩
  · intro P hP_idem hP_norm N hN η_star η₀ ρ₀ ε_P δ_gn ϕ_δ hεP hδ_gn
      hstar_half hinit hρ_half hproj hnoise hfl_half
    have hstar_le : ‖η_star - η_bg‖ ≤ R_db := by linarith only [hstar_half, hRdb_pos]
    have hnoise_db : ‖(ϕ_δ - resolventForwardMap S η_bg) - S_db.forwardMap (η_star - η_bg)‖ ≤
        δ_gn := by
      rw [hfm_sub η_star hstar_le]
      have hsub : (ϕ_δ - resolventForwardMap S η_bg) -
          (resolventForwardMap S η_star - resolventForwardMap S η_bg) =
          ϕ_δ - resolventForwardMap S η_star := by abel
      rwa [hsub]
    obtain ⟨_, hrate, hlog⟩ := href_db P hP_idem hP_norm N hN (η_star - η_bg) (η₀ - η_bg)
      ρ₀ ε_P δ_gn (ϕ_δ - resolventForwardMap S η_bg) hεP hδ_gn hstar_half hinit hρ_half
      hproj hnoise_db hfl_half
    have hsub_iter : ∀ n : ℕ, galerkinDbimIter S η_bg K_db P N ϕ_δ η₀ n - η_star =
        galerkinGaussNewtonIter S_db K_db P N (ϕ_δ - resolventForwardMap S η_bg)
          (η₀ - η_bg) n - (η_star - η_bg) := fun n => by
      unfold galerkinDbimIter; abel
    refine ⟨proj_galerkinDbimIter_sub S η_bg K_db hP_idem N ϕ_δ η₀, fun n => ?_,
      fun hfl_pos n hn => ?_⟩
    · rw [hsub_iter n]; exact hrate n
    · rw [hsub_iter n]; exact hlog hfl_pos n hn

/-- **BEYOND-BORN PERTURBATION HANDOFF TRANSFER THEOREM (ZERO BORN SMALLNESS ON `η_*`!):**
Given ANY strong non-resonant scatterer `η_*` (`IsUnit (1 - S.G η_*)`, NO smallness bound on
`‖S.G‖ * ‖η_*‖`!) whose distorted-Born derivative `distortedBornDeriv S η_*` has a bounded left
inverse `K_*` (`‖K_*‖ ≤ κ_*`), there exist an explicit **handoff radius `r_lock > 0`** and
**uniform Stage-2 constants `(R_db, M_db)`** (`0 < R_db`, `0 ≤ M_db`, `r_lock ≤ R_db / 2`)
depending ONLY on `(S, η_*, κ_*)` such that for **EVERY** Stage-1 warm-start background `η_bg`
with `‖η_bg - η_*‖ ≤ r_lock`:
1. `IsUnit (1 - S.G η_bg)` (automatic non-resonance of the Stage-1 background!);
2. `K_bg := forwardMapDerivLeftInv (distortedBornSystem S η_*) K_* (η_bg - η_*)` left-inverts
   `distortedBornDeriv S η_bg` (`∀ x, K_bg (distortedBornDeriv S η_bg x) = x`) with
   `‖K_bg‖ ≤ 2 * κ_*`;
3. `‖η_* - η_bg‖ ≤ R_db / 2`;
4. Full uniform beyond-Born bi-Lipschitz equivalence AND finite-dim (`ZERO Ring.inverse`) Galerkin
   DBIM refinement hold around `η_bg` on `‖u - η_bg‖ ≤ R_db` with uniform constants
   `(2 * κ_*, M_db)`! -/
theorem exists_beyondBorn_handoff_transfer [CompleteSpace E] [CompleteSpace U]
    (S : LippmannSchwingerSystem 𝕜 E U F) (η_star : E) (hunit : IsUnit (1 - S.G η_star))
    (K_star : F →L[𝕜] E) (hleft : ∀ x : E, K_star (distortedBornDeriv S η_star x) = x)
    {κ_star : ℝ} (hK_le : ‖K_star‖ ≤ κ_star) :
    ∃ (r_lock R_db M_db : ℝ), 0 < r_lock ∧ 0 < R_db ∧ 0 ≤ M_db ∧ r_lock ≤ R_db / 2 ∧
      ∀ (η_bg : E), ‖η_bg - η_star‖ ≤ r_lock →
        let K_bg := forwardMapDerivLeftInv (distortedBornSystem S η_star) K_star (η_bg - η_star)
        IsUnit (1 - S.G η_bg) ∧
          (∀ x : E, K_bg (distortedBornDeriv S η_bg x) = x) ∧
          ‖K_bg‖ ≤ 2 * κ_star ∧
          (∀ u : E, ‖u - η_bg‖ ≤ R_db → IsUnit (1 - S.G u)) ∧
          (∀ u : E, ‖u - η_bg‖ ≤ R_db →
            ‖resolventForwardMap S u - resolventForwardMap S η_star‖ ≤ M_db * ‖u - η_star‖ ∧
              ‖u - η_star‖ ≤
                4 * κ_star * ‖resolventForwardMap S u - resolventForwardMap S η_star‖) ∧
          (∀ (P : E →L[𝕜] E), (∀ x : E, P (P x) = P x) → ‖P‖ ≤ 1 →
            ∀ (N : ℕ), 1 ≤ N →
            ∀ (ρ₀ ε_P δ_gn : ℝ) (ϕ_δ : F),
              0 ≤ ε_P → 0 ≤ δ_gn →
              ‖η_star - η_bg‖ ≤ ρ₀ → ρ₀ ≤ R_db / 2 →
              ‖(η_star - η_bg) - P (η_star - η_bg)‖ ≤ ε_P →
              ‖ϕ_δ - resolventForwardMap S η_star‖ ≤ δ_gn →
              2 * (1 + 4 * κ_star * M_db) * ε_P + 8 * κ_star * δ_gn ≤ R_db / 2 →
              (∀ n : ℕ, P (galerkinDbimIter S η_bg K_bg P N ϕ_δ η_bg n - η_bg) =
                  galerkinDbimIter S η_bg K_bg P N ϕ_δ η_bg n - η_bg) ∧
              (∀ n : ℕ, ‖galerkinDbimIter S η_bg K_bg P N ϕ_δ η_bg n - η_star‖ ≤
                  (1 / 2 : ℝ) ^ n * ρ₀ + 2 * (1 + 4 * κ_star * M_db) * ε_P +
                    8 * κ_star * δ_gn) ∧
              (0 < (1 + 4 * κ_star * M_db) * ε_P + 4 * κ_star * δ_gn →
                ∀ n : ℕ,
                  Nat.ceil (Real.log (ρ₀ / ((1 + 4 * κ_star * M_db) * ε_P + 4 * κ_star * δ_gn)) /
                    Real.log 2) ≤ n →
                  ‖galerkinDbimIter S η_bg K_bg P N ϕ_δ η_bg n - η_star‖ ≤
                    3 * (1 + 4 * κ_star * M_db) * ε_P + 12 * κ_star * δ_gn)) := by
  let S_star := distortedBornSystem S η_star
  have hleft_star : ∀ x : E, K_star (S_star.firstBorn x) = x := fun x => by
    rw [distortedBornSystem_firstBorn]; exact hleft x
  have hκ_nn : 0 ≤ κ_star := (norm_nonneg K_star).trans hK_le
  -- Uniform norm upper bounds for `distortedBornSystem S η_bg` when `‖η_bg - η_*‖ ≤ r_0 ≤ 1`.
  let G_bnd : ℝ := 2 * ‖lsResolvent S η_star‖ * ‖S.G‖
  let U_bnd : ℝ := 2 * ‖resolventTotalField S η_star‖
  let M_bnd : ℝ := ‖S.M‖ + ‖S.M‖ * (‖η_star‖ + 1) * G_bnd
  have hG_nn : 0 ≤ G_bnd := by dsimp only [G_bnd]; positivity
  have hU_nn : 0 ≤ U_bnd := by dsimp only [U_bnd]; positivity
  have hM_nn : 0 ≤ M_bnd := by dsimp only [M_bnd]; positivity
  let R_db : ℝ := explicitUniformGalerkinRadius (2 * κ_star) M_bnd G_bnd U_bnd
  let M_db : ℝ := 4 * M_bnd * U_bnd
  have hRdb_pos : 0 < R_db :=
    explicitUniformGalerkinRadius_pos (by linarith only [hκ_nn]) hM_nn hG_nn hU_nn
  have hMdb_nn : 0 ≤ M_db := by dsimp only [M_db]; positivity
  obtain ⟨r_gn, hrgn_pos, hθ_gn, hβ_gn, _⟩ := exists_gaussNewton_basin_radius S_star K_star
  let r_lock : ℝ := min (min r_gn 1) (R_db / 2)
  have hrlock_pos : 0 < r_lock :=
    lt_min (lt_min hrgn_pos zero_lt_one) (half_pos hRdb_pos)
  have hrlock_le_gn : r_lock ≤ r_gn := (min_le_left _ _).trans (min_le_left _ _)
  have hrlock_le_one : r_lock ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hrlock_le_half : r_lock ≤ R_db / 2 := min_le_right _ _
  refine ⟨r_lock, R_db, M_db, hrlock_pos, hRdb_pos, hMdb_nn, hrlock_le_half, fun η_bg hbg => ?_⟩
  let h : E := η_bg - η_star
  have hrew : η_star + h = η_bg := by dsimp only [h]; abel
  have hh_gn : ‖h‖ ≤ r_gn := hbg.trans hrlock_le_gn
  have hh_one : ‖h‖ ≤ 1 := hbg.trans hrlock_le_one
  have hh_half : ‖h‖ ≤ R_db / 2 := hbg.trans hrlock_le_half
  have hGh_le : ‖S_star.G‖ * ‖h‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hh_gn (norm_nonneg S_star.G)).trans hθ_gn
  have hGh_lt1 : ‖S_star.G‖ * ‖h‖ < 1 := by linarith only [hGh_le]
  have hunit_bg : IsUnit (1 - S.G η_bg) := by
    have hu := isUnit_one_sub_G_add_of_distortedBorn S hunit hGh_lt1
    rwa [hrew] at hu
  have hpert_le : ‖K_star‖ * ‖forwardMapDeriv S_star h - S_star.firstBorn‖ ≤ 1 / 2 :=
    (norm_K_mul_forwardMapDeriv_sub_firstBorn_le_of_ball S_star K_star
      (by linarith only [hθ_gn]) hh_gn).trans hβ_gn
  have hpert_lt1 : ‖K_star‖ * ‖forwardMapDeriv S_star h - S_star.firstBorn‖ < 1 := by
    linarith only [hpert_le]
  let K_bg := forwardMapDerivLeftInv S_star K_star h
  have hKbg_left : ∀ x : E, K_bg (distortedBornDeriv S η_bg x) = x := by
    intro x
    have hd_eq : distortedBornDeriv S η_bg = forwardMapDeriv S_star h := by
      rw [← hrew]
      exact distortedBornDeriv_add_eq_forwardMapDeriv S hunit hGh_lt1
    rw [hd_eq]
    exact forwardMapDerivLeftInv_apply_forwardMapDeriv S_star K_star hleft_star hpert_lt1 x
  have hKbg_norm : ‖K_bg‖ ≤ 2 * κ_star := by
    have h1 := norm_forwardMapDerivLeftInv_le S_star K_star hpert_lt1
    have h12 : (1 / 2 : ℝ) ≤ 1 - ‖K_star‖ * ‖forwardMapDeriv S_star h - S_star.firstBorn‖ := by
      linarith only [hpert_le]
    have h2 : ‖K_star‖ / (1 - ‖K_star‖ * ‖forwardMapDeriv S_star h - S_star.firstBorn‖) ≤
        2 * ‖K_star‖ := by
      rw [div_le_iff₀ (by linarith only [h12])]
      nlinarith only [h12, norm_nonneg K_star]
    linarith only [h1, h2, hK_le]
  -- Bound the three operator norms of `distortedBornSystem S η_bg`.
  have hres_bg : ‖lsResolvent S η_bg‖ ≤ 2 * ‖lsResolvent S η_star‖ := by
    have heq : lsResolvent S η_bg = lsResolvent S_star h * lsResolvent S η_star := by
      rw [← hrew]
      exact lsResolvent_add_eq_distortedBorn S hunit hGh_lt1
    rw [heq]
    have hRstar_h : ‖lsResolvent S_star h‖ ≤ 2 := by
      have h1 := norm_lsResolvent_le S_star hGh_lt1
      have h12 : (1 / 2 : ℝ) ≤ 1 - ‖S_star.G‖ * ‖h‖ := by linarith only [hGh_le]
      have h2 : (1 - ‖S_star.G‖ * ‖h‖)⁻¹ ≤ 2 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith only [h12])]
        linarith only [h12]
      exact h1.trans h2
    calc ‖lsResolvent S_star h * lsResolvent S η_star‖
        ≤ ‖lsResolvent S_star h‖ * ‖lsResolvent S η_star‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 2 * ‖lsResolvent S η_star‖ :=
          mul_le_mul_of_nonneg_right hRstar_h (norm_nonneg _)
  have hGbg_le : ‖(distortedBornSystem S η_bg).G‖ ≤ G_bnd := by
    refine ContinuousLinearMap.opNorm_le_bound _ hG_nn fun x => ?_
    calc ‖(distortedBornSystem S η_bg).G x‖
        = ‖(lsResolvent S η_bg).comp (S.G x)‖ := rfl
      _ ≤ ‖lsResolvent S η_bg‖ * ‖S.G x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (2 * ‖lsResolvent S η_star‖) * (‖S.G‖ * ‖x‖) :=
          mul_le_mul hres_bg (S.G.le_opNorm x) (norm_nonneg _) (by positivity)
      _ = G_bnd * ‖x‖ := by dsimp only [G_bnd]; ring
  have hUbg_le : ‖resolventTotalField S η_bg‖ ≤ U_bnd := by
    have hu_eq : resolventTotalField S η_bg = S_star.totalField h := by
      rw [← hrew]
      exact (distortedBornSystem_totalField_eq S hunit hGh_lt1).symm
    rw [hu_eq]
    have h1 := S_star.norm_totalField_le hGh_lt1
    have h12 : (1 / 2 : ℝ) ≤ 1 - ‖S_star.G‖ * ‖h‖ := by linarith only [hGh_le]
    have h2 : ‖S_star.u₀‖ / (1 - ‖S_star.G‖ * ‖h‖) ≤ 2 * ‖S_star.u₀‖ := by
      rw [div_le_iff₀ (by linarith only [h12])]
      nlinarith only [h12, norm_nonneg S_star.u₀]
    exact h1.trans h2
  have hηbg_norm : ‖η_bg‖ ≤ ‖η_star‖ + 1 := by
    have htri : ‖η_bg‖ ≤ ‖η_star‖ + ‖h‖ := by
      rw [← hrew]; exact norm_add_le _ _
    linarith only [htri, hh_one]
  have hMbg_le : ‖(distortedBornSystem S η_bg).M‖ ≤ M_bnd := by
    refine ContinuousLinearMap.opNorm_le_bound _ hM_nn fun x => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM_nn (norm_nonneg x)) fun u => ?_
    change ‖S.M x u + S.M η_bg ((distortedBornSystem S η_bg).G x u)‖ ≤ M_bnd * ‖x‖ * ‖u‖
    have h1 : ‖S.M x u‖ ≤ ‖S.M‖ * ‖x‖ * ‖u‖ :=
      ((S.M x).le_opNorm u).trans (mul_le_mul_of_nonneg_right (S.M.le_opNorm x) (norm_nonneg u))
    have h2 : ‖S.M η_bg ((distortedBornSystem S η_bg).G x u)‖ ≤
        ‖S.M‖ * (‖η_star‖ + 1) * G_bnd * ‖x‖ * ‖u‖ := by
      have ha : ‖S.M η_bg‖ ≤ ‖S.M‖ * (‖η_star‖ + 1) :=
        (S.M.le_opNorm η_bg).trans (mul_le_mul_of_nonneg_left hηbg_norm (norm_nonneg S.M))
      have hb : ‖(distortedBornSystem S η_bg).G x u‖ ≤ G_bnd * ‖x‖ * ‖u‖ :=
        (((distortedBornSystem S η_bg).G x).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right
            (((distortedBornSystem S η_bg).G.le_opNorm x).trans
              (mul_le_mul_of_nonneg_right hGbg_le (norm_nonneg x))) (norm_nonneg u))
      calc ‖S.M η_bg ((distortedBornSystem S η_bg).G x u)‖
          ≤ ‖S.M η_bg‖ * ‖(distortedBornSystem S η_bg).G x u‖ := (S.M η_bg).le_opNorm _
        _ ≤ (‖S.M‖ * (‖η_star‖ + 1)) * (G_bnd * ‖x‖ * ‖u‖) :=
            mul_le_mul ha hb (norm_nonneg _) (by positivity)
        _ = ‖S.M‖ * (‖η_star‖ + 1) * G_bnd * ‖x‖ * ‖u‖ := by ring
    have htri := norm_add_le (S.M x u) (S.M η_bg ((distortedBornSystem S η_bg).G x u))
    have heq : M_bnd * ‖x‖ * ‖u‖ =
        ‖S.M‖ * ‖x‖ * ‖u‖ + ‖S.M‖ * (‖η_star‖ + 1) * G_bnd * ‖x‖ * ‖u‖ := by
      dsimp only [M_bnd]; ring
    linarith only [htri, h1, h2, heq]
  obtain ⟨_, hnonres, hbiLip_all, href_all⟩ :=
    beyondBorn_galerkinDbim_and_biLipschitz_of_bounds S η_bg hunit_bg K_bg hKbg_left
      hKbg_norm hMbg_le hGbg_le hUbg_le
  have hstar_half : ‖η_star - η_bg‖ ≤ R_db / 2 := by
    rwa [norm_sub_rev]
  refine ⟨hunit_bg, hKbg_left, hKbg_norm, hnonres, ?_, ?_⟩
  · intro u hu
    obtain ⟨hup, hlo⟩ := hbiLip_all u η_star hu hstar_half
    refine ⟨hup, ?_⟩
    linarith only [hlo]
  · intro P hP_idem hP_norm N hN ρ₀ ε_P δ_gn ϕ_δ hεP hδ_gn hρ_ge hρ_half hproj hnoise hfl_half
    have hinit : ‖P (η_bg - η_bg) - (η_star - η_bg)‖ ≤ ρ₀ := by
      rw [sub_self, map_zero, zero_sub, norm_neg]
      exact hρ_ge
    have hfl_rew : 2 * (1 + 2 * (2 * κ_star) * M_db) * ε_P + 4 * (2 * κ_star) * δ_gn ≤ R_db / 2 :=
      by linarith only [hfl_half]
    obtain ⟨hP_inv, hrate, hlog⟩ := href_all P hP_idem hP_norm N hN η_star η_bg ρ₀ ε_P δ_gn ϕ_δ
      hεP hδ_gn hstar_half hinit hρ_half hproj hnoise hfl_rew
    refine ⟨hP_inv, fun n => ?_, fun hfl_pos n hn => ?_⟩
    · have hr := hrate n; linarith only [hr]
    · have hfl_pos' : 0 < (1 + 2 * (2 * κ_star) * M_db) * ε_P + 2 * (2 * κ_star) * δ_gn := by
        linarith only [hfl_pos]
      have hceil_eq : (1 + 2 * (2 * κ_star) * M_db) * ε_P + 2 * (2 * κ_star) * δ_gn =
          (1 + 4 * κ_star * M_db) * ε_P + 4 * κ_star * δ_gn := by ring
      have hn' : Nat.ceil (Real.log (ρ₀ /
            ((1 + 2 * (2 * κ_star) * M_db) * ε_P + 2 * (2 * κ_star) * δ_gn)) / Real.log 2) ≤ n := by
        rwa [hceil_eq]
      have hl := hlog hfl_pos' n hn'
      linarith only [hl]

end BeyondBornDBIMAndTransfer

/-!
## Section 3: Constructive Beyond-Born Witness (`∀ B > 0`) & Global CGO → Beyond-Born Synthesis
-/

section ConstructiveWitnessAndGlobalND

/-- **Concrete Scalar Strong-Contrast Lippmann–Schwinger System:**
`u = 1 - η u` (`u(η) = (1 + η)⁻¹`), `Φ(η) = η u = η / (1 + η)`.
Its operator norm is `‖G‖ = 1`, so the Neumann / Born series `∑ (-1)^n η^{n+1}` diverges for
EVERY `|η| ≥ 1`, yet `resolventForwardMap` is analytic and non-resonant at EVERY `η ≠ -1`! -/
def scalarStrongContrastSystem : LippmannSchwingerSystem ℂ ℂ ℂ ℂ where
  G := -(ContinuousLinearMap.mul ℂ ℂ)
  M := ContinuousLinearMap.mul ℂ ℂ
  u₀ := (1 : ℂ)

theorem scalarStrongContrastSystem_G_norm : ‖scalarStrongContrastSystem.G‖ = 1 := by
  have hle : ‖scalarStrongContrastSystem.G‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    change ‖-(x * y)‖ ≤ 1 * ‖x‖ * ‖y‖
    rw [norm_neg, norm_mul, one_mul]
  have hge : 1 ≤ ‖scalarStrongContrastSystem.G‖ := by
    have h1 : ‖scalarStrongContrastSystem.G 1 1‖ ≤
        ‖scalarStrongContrastSystem.G‖ * ‖(1 : ℂ)‖ * ‖(1 : ℂ)‖ :=
      ((scalarStrongContrastSystem.G 1).le_opNorm 1).trans
        (mul_le_mul_of_nonneg_right (scalarStrongContrastSystem.G.le_opNorm 1) (norm_nonneg 1))
    have hval : ‖scalarStrongContrastSystem.G 1 1‖ = 1 := by
      change ‖-((1 : ℂ) * 1)‖ = 1
      simp
    simp only [hval, norm_one, mul_one] at h1
    exact h1
  exact le_antisymm hle hge

/-- **CONSTRUCTIVE NON-VACUOUS BEYOND-BORN WITNESS EXCEEDING ANY FACTOR `B > 0` OF BORN'S RADIUS:**
for EVERY prescribed contrast threshold `B > 0` (e.g., `B = 10^9`), constructs an explicit
non-resonant background `η_bg := B + 1`, explicit distorted-Born inverse `K_db := (B + 2)² · id`,
and a strictly positive DBIM basin `R_db > 0` on `scalarStrongContrastSystem` such that:
1. EVERY target `η_*` in the basin `‖η_* - η_bg‖ ≤ R_db / 2` lies strictly OUTSIDE `B` times the
   Born convergence radius (`B < ‖S.G‖ * ‖η_*‖`, and `1 < ‖S.G‖ * ‖η_*‖` whenever `1 ≤ B`);
2. On clean data, `dbimIter` converges **doubly-exponentially**
   (`≤ ‖η_* - η_bg‖ * (1/2)^{2^n - 1}`);
3. On noisy data (`‖ϕ_δ - resolventForwardMap S η_*‖ ≤ δ`), `dbimIter` reaches the optimal linear
   noise floor `(1/2)^n * ‖η_* - η_bg‖ + 4 * (B + 2)² * δ`! -/
theorem exists_beyondBorn_dbim_witness_gt {B : ℝ} (hB : 0 < B) :
    let S := scalarStrongContrastSystem
    let η_bg : ℂ := ((B + 1 : ℝ) : ℂ)
    let K_db : ℂ →L[ℂ] ℂ := (((B + 2 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : ℂ →L[ℂ] ℂ)
    B < ‖S.G‖ * ‖η_bg‖ ∧ IsUnit (1 - S.G η_bg) ∧
      (∀ h : ℂ, K_db (distortedBornDeriv S η_bg h) = h) ∧
      ∃ R_db : ℝ, 0 < R_db ∧
        (∀ η_star : ℂ, ‖η_star - η_bg‖ ≤ R_db / 2 →
          B < ‖S.G‖ * ‖η_star‖ ∧
          IsUnit (1 - S.G η_star) ∧
          (∀ n : ℕ,
            ‖dbimIter S η_bg K_db (resolventForwardMap S η_star) η_bg n - η_star‖ ≤
              ‖η_star - η_bg‖ * (1 / 2 : ℝ) ^ (2 ^ n - 1)) ∧
          Tendsto (dbimIter S η_bg K_db (resolventForwardMap S η_star) η_bg) atTop (𝓝 η_star)) ∧
        (∀ (η_star ϕ_δ : ℂ) (δ : ℝ),
          ‖η_star - η_bg‖ ≤ R_db / 2 → 0 ≤ δ → 4 * (B + 2) ^ 2 * δ ≤ R_db / 2 →
          ‖ϕ_δ - resolventForwardMap S η_star‖ ≤ δ →
          ∀ n : ℕ, ‖dbimIter S η_bg K_db ϕ_δ η_bg n - η_star‖ ≤
            (1 / 2 : ℝ) ^ n * ‖η_star - η_bg‖ + 4 * (B + 2) ^ 2 * δ) := by
  intro S η_bg K_db
  have hG1 : ‖S.G‖ = 1 := scalarStrongContrastSystem_G_norm
  have hB1_pos : 0 < B + 1 := by linarith only [hB]
  have hB2_pos : 0 < B + 2 := by linarith only [hB]
  have hηbg_norm : ‖η_bg‖ = B + 1 := by
    dsimp only [η_bg]
    rw [Complex.norm_real, Real.norm_of_nonneg hB1_pos.le]
  have hB_lt_bg : B < ‖S.G‖ * ‖η_bg‖ := by
    rw [hG1, hηbg_norm, one_mul]; linarith only [hB]
  let c : ℂ := ((B + 2 : ℝ) : ℂ)
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr hB2_pos.ne'
  have h1mG : (1 : ℂ →L[ℂ] ℂ) - S.G η_bg = c • (1 : ℂ →L[ℂ] ℂ) := by
    apply ContinuousLinearMap.ext
    intro u
    change u - (-(η_bg * u)) = c * u
    dsimp only [η_bg, c]
    push_cast
    ring
  have hunit_bg : IsUnit (1 - S.G η_bg) := by
    rw [h1mG]
    refine ⟨⟨c • (1 : ℂ →L[ℂ] ℂ), c⁻¹ • (1 : ℂ →L[ℂ] ℂ), ?_, ?_⟩, rfl⟩
    · apply ContinuousLinearMap.ext
      intro u
      change c * (c⁻¹ * u) = u
      rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
    · apply ContinuousLinearMap.ext
      intro u
      change c⁻¹ * (c * u) = u
      rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
  have hres_eq : lsResolvent S η_bg = c⁻¹ • (1 : ℂ →L[ℂ] ℂ) := by
    refine hunit_bg.mul_left_cancel ?_
    have h1 : (1 - S.G η_bg) * lsResolvent S η_bg = 1 := Ring.mul_inverse_cancel _ hunit_bg
    have h2 : (1 - S.G η_bg) * (c⁻¹ • (1 : ℂ →L[ℂ] ℂ)) = 1 := by
      rw [h1mG]
      apply ContinuousLinearMap.ext
      intro u
      change c * (c⁻¹ * u) = u
      rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
    exact h1.trans h2.symm
  have hu_bg : resolventTotalField S η_bg = c⁻¹ := by
    unfold resolventTotalField
    rw [hres_eq]
    change c⁻¹ * 1 = c⁻¹
    rw [mul_one]
  have hleft_db : ∀ h : ℂ, K_db (distortedBornDeriv S η_bg h) = h := by
    intro h
    rw [distortedBornDeriv_apply, hu_bg, hres_eq]
    change (((B + 2 : ℝ) ^ 2 : ℝ) : ℂ) *
      (h * c⁻¹ + η_bg * (c⁻¹ * (-(h * c⁻¹)))) = h
    have h1 : (((B + 2 : ℝ) ^ 2 : ℝ) : ℂ) = c ^ 2 := by
      dsimp only [c]; push_cast; ring
    have hη_eq : η_bg = c - 1 := by
      dsimp only [η_bg, c]; push_cast; ring
    rw [h1, hη_eq]
    field_simp [hc_ne]
    ring
  have hKdb_le : ‖K_db‖ ≤ (B + 2) ^ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun u => ?_
    change ‖(((B + 2 : ℝ) ^ 2 : ℝ) : ℂ) * u‖ ≤ (B + 2) ^ 2 * ‖u‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  obtain ⟨R_db0, hRdb0_pos, hnonres, hclean, hnoisy⟩ :=
    exists_beyondBorn_dbim_quadratic_basin S η_bg hunit_bg K_db hleft_db hKdb_le
  let R_db : ℝ := min R_db0 1
  have hRdb_pos : 0 < R_db := lt_min hRdb0_pos zero_lt_one
  have hRdb_le0 : R_db ≤ R_db0 := min_le_left _ _
  have hRdb_le1 : R_db ≤ 1 := min_le_right _ _
  refine ⟨hB_lt_bg, hunit_bg, hleft_db, R_db, hRdb_pos, ?_, ?_⟩
  · intro η_star hη
    have hη0 : ‖η_star - η_bg‖ ≤ R_db0 / 2 := hη.trans (by linarith only [hRdb_le0])
    have hη1 : ‖η_star - η_bg‖ ≤ 1 / 2 := hη.trans (by linarith only [hRdb_le1])
    have hB_lt_star : B < ‖S.G‖ * ‖η_star‖ := by
      rw [hG1, one_mul]
      have htri : ‖η_bg‖ ≤ ‖η_star‖ + ‖η_star - η_bg‖ := by
        have heq : η_bg = η_star - (η_star - η_bg) := by abel
        calc ‖η_bg‖ = ‖η_star - (η_star - η_bg)‖ := by rw [← heq]
          _ ≤ ‖η_star‖ + ‖η_star - η_bg‖ := norm_sub_le _ _
      linarith only [htri, hηbg_norm, hη1]
    obtain ⟨hc1, hc2⟩ := hclean η_star hη0
    exact ⟨hB_lt_star, hnonres η_star (by linarith only [hη0, hRdb0_pos]), hc1, hc2⟩
  · intro η_star ϕ_δ δ hη hδ hδ_bas hnoise n
    exact hnoisy η_star ϕ_δ δ (hη.trans (by linarith only [hRdb_le0])) hδ
      (hδ_bas.trans (by linarith only [hRdb_le0])) hnoise n

/-- Stage-1 regularity-blind limited-aperture background contrast `η_bg ∈ SupportedL2 X hX`
(ZERO Born smallness bound, ZERO `α`, ZERO `S_H`, ZERO integrals, ZERO measurability). -/
def beyondBornStage1BgND {d : ℕ} (hd : 3 ≤ d) {R : ℝ} (hR : 0 < R) {X : Set (Rd d)}
    (hX : MeasurableSet X) {k L M_η φ₁ φ₂ θ₁ θ₂ : ℝ} (hk : k ≠ 0) (hL : 0 < L)
    (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) (hM_η : 0 ≤ M_η) (δ : ℝ)
    (A_noisy : Rd d → ℝ → ℝ → ℂ) : SupportedL2 X hX :=
  projectToSupportedL2 hX
    (patchAdaptiveLepskiiClosedFormReconND hd X hR hk hL hφ hθ hM_η δ A_noisy)

theorem beyondBornStage1BgND_mem {d : ℕ} (hd : 3 ≤ d) {R : ℝ} (hR : 0 < R) {X : Set (Rd d)}
    (hX : MeasurableSet X) {k L M_η φ₁ φ₂ θ₁ θ₂ : ℝ} (hk : k ≠ 0) (hL : 0 < L)
    (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) (hM_η : 0 ≤ M_η) (δ : ℝ)
    (A_noisy : Rd d → ℝ → ℝ → ℂ) (t : ℕ) :
    beyondBornStage1BgND hd hR hX hk hL hφ hθ hM_η δ A_noisy ∈
      galerkinLatticeSubspaceND hX hL
        (stage2TowerOrder (patchAdaptiveMaxLatticeOrderND d R k L φ₁ φ₂ θ₁ θ₂ δ) t) := by
  have hj_le : adaptiveLatticeOrder
      (patchAdaptiveLepskiiIndexND hd X hR hk hL hφ hθ hM_η δ A_noisy) ≤
      stage2TowerOrder (patchAdaptiveMaxLatticeOrderND d R k L φ₁ φ₂ θ₁ θ₂ δ) t :=
    (adaptiveLatticeOrder_le_patchMax_of_le_horizon
      (patchAdaptiveLepskiiIndexND_le_horizon hd X hR hk hL hφ hθ hM_η δ A_noisy)).trans
      (stage2TowerOrder_ge_base _ t)
  unfold beyondBornStage1BgND patchAdaptiveLepskiiClosedFormReconND patchAdaptiveCandidateReconND
  exact projectToSupportedL2_fullyDiscreteSynthL2ND_mem hX hL
    (latticeCubeND_subset_of_le hj_le) _

/-- **Beyond-Born Diagonal Finite-Dimensional Galerkin DBIM Tower (`∀ d ≥ 3`):**
takes Stage 1's regularity-blind limited-aperture CGO Lepskii estimate `η_bg ∈ V_{K_base}`
(ZERO Born smallness bound, ZERO `α`, ZERO `S_H`, ZERO integrals!) and runs `t` projected
finite-dimensional Galerkin DBIM steps inside `V_{stage2TowerOrder K_base t}` (`ZERO Ring.inverse`
in Jacobian updates!). -/
def beyondBornStage2TowerND {d : ℕ} {U F : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (hd : 3 ≤ d) {R : ℝ} (hR : 0 < R) {X : Set (Rd d)} (hX : MeasurableSet X)
    {k L M_η φ₁ φ₂ θ₁ θ₂ : ℝ} (hk : k ≠ 0) (hL : 0 < L)
    (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) (hM_η : 0 ≤ M_η) (δ : ℝ)
    (S : LippmannSchwingerSystem ℂ (SupportedL2 X hX) U F)
    (K_bg : F →L[ℂ] SupportedL2 X hX) (N_mat : ℕ)
    (A_noisy : Rd d → ℝ → ℝ → ℂ) (ϕ_data : F) (t : ℕ) : SupportedL2 X hX :=
  let η_bg := beyondBornStage1BgND hd hR hX hk hL hφ hθ hM_η δ A_noisy
  let K_t := stage2TowerOrder (patchAdaptiveMaxLatticeOrderND d R k L φ₁ φ₂ θ₁ θ₂ δ) t
  galerkinDbimIter S η_bg K_bg (galerkinLatticeProjND hX hL K_t) N_mat ϕ_data η_bg t

/-- **Beyond-Born Observable Morozov Discrepancy Stopping Index (`∀ d ≥ 3`):**
uses **ZERO `α`, ZERO `S_H`, ZERO `ρ₀`** in BOTH Stage 1 AND Stage 2! -/
def beyondBornStopIndexND {d : ℕ} {U F : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (hd : 3 ≤ d) {R : ℝ} (hR : 0 < R) {X : Set (Rd d)} (hX : MeasurableSet X)
    {k L M_η φ₁ φ₂ θ₁ θ₂ : ℝ} (hk : k ≠ 0) (hL : 0 < L)
    (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) (hM_η : 0 ≤ M_η) (δ : ℝ)
    (S : LippmannSchwingerSystem ℂ (SupportedL2 X hX) U F)
    (K_bg : F →L[ℂ] SupportedL2 X hX) (R_db κ_db M_db δ_gn : ℝ) (N_mat : ℕ)
    (A_noisy : Rd d → ℝ → ℝ → ℂ) (ϕ_data : F) : ℕ :=
  dbimMorozovStopIndex S (beyondBornStage1BgND hd hR hX hk hL hφ hθ hM_η δ A_noisy)
    R_db ((1 + 10 * κ_db * M_db) * δ_gn) ϕ_data
    (beyondBornStage2TowerND hd hR hX hk hL hφ hθ hM_η δ S K_bg N_mat A_noisy ϕ_data)

/-- **100% BEYOND-BORN, ORACLE-FREE, LIMITED-APERTURE, FINITE-DIMENSIONAL TWO-STAGE RECONSTRUCTOR
(`∀ d ≥ 3`):** evaluates `beyondBornStage2TowerND` at `beyondBornStopIndexND`! -/
def beyondBornPatchTwoStageReconND {d : ℕ} {U F : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (hd : 3 ≤ d) {R : ℝ} (hR : 0 < R) {X : Set (Rd d)} (hX : MeasurableSet X)
    {k L M_η φ₁ φ₂ θ₁ θ₂ : ℝ} (hk : k ≠ 0) (hL : 0 < L)
    (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) (hM_η : 0 ≤ M_η) (δ : ℝ)
    (S : LippmannSchwingerSystem ℂ (SupportedL2 X hX) U F)
    (K_bg : F →L[ℂ] SupportedL2 X hX) (R_db κ_db M_db δ_gn : ℝ) (N_mat : ℕ)
    (A_noisy : Rd d → ℝ → ℝ → ℂ) (ϕ_data : F) : SupportedL2 X hX :=
  dbimMorozovRecon S (beyondBornStage1BgND hd hR hX hk hL hφ hθ hM_η δ A_noisy)
    R_db ((1 + 10 * κ_db * M_db) * δ_gn) ϕ_data
    (beyondBornStage2TowerND hd hR hX hk hL hφ hθ hM_η δ S K_bg N_mat A_noisy ϕ_data)

private theorem norm_sub_proj_sub_of_proj_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : E →L[ℂ] E) (x y : E) (hPy : P y = y) :
    ‖(x - y) - P (x - y)‖ = ‖x - P x‖ := by
  have heq : (x - y) - P (x - y) = x - P x := by
    rw [map_sub, hPy]
    abel
  rw [heq]

private theorem beyondBorn_tower_morozov_aux {d : ℕ} {U F : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {X : Set (Rd d)} (hX : MeasurableSet X) {R L : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall 0 R)
    (hRL : 2 * R < L) (hL : 0 < L)
    (S : LippmannSchwingerSystem ℂ (SupportedL2 X hX) U F)
    (η : LInfRd d X) {α S_H κ_star R_db M_db ρ₀ δ_gn : ℝ}
    (hα : 0 < α) (hSH : 0 ≤ S_H) (hκ_pos : 0 < κ_star) (hMdb_nn : 0 ≤ M_db)
    (hδ_gn_pos : 0 < δ_gn) (h20κ : 20 * κ_star * δ_gn ≤ R_db / 2)
    (hsob_sum : Summable (fun m : Fin d → ℤ =>
      ‖latticeFreqND L m‖ ^ (2 * α) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2))
    (hsob_le : L ^ d * ∑' m : Fin d → ℤ,
      ‖latticeFreqND L m‖ ^ (2 * α) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤ S_H ^ 2)
    (η_bg : SupportedL2 X hX) (K_bg : F →L[ℂ] SupportedL2 X hX)
    (K_base K_bal N_mat : ℕ) (hN_mat : 1 ≤ N_mat) (ϕ_δ : F)
    (u : ℕ → SupportedL2 X hX)
    (hu : ∀ t : ℕ, u t = galerkinDbimIter S η_bg K_bg
      (galerkinLatticeProjND hX hL (stage2TowerOrder K_base t)) N_mat ϕ_δ η_bg t)
    (hKbal_err : (1 + 2 * (2 * κ_star) * M_db) *
      (L ^ α * S_H / ((K_bal + 1 : ℕ) : ℝ) ^ α) ≤ 2 * (2 * κ_star) * δ_gn)
    (hinit : ‖η_bg - lInfToSupportedL2ND hX hR hXsub η‖ ≤ ρ₀) (hρ₀_half : ρ₀ ≤ R_db / 2)
    (hbg_mem : ∀ t : ℕ, η_bg ∈ galerkinLatticeSubspaceND hX hL (stage2TowerOrder K_base t))
    (hgn_noise : ‖ϕ_δ - resolventForwardMap S (lInfToSupportedL2ND hX hR hXsub η)‖ ≤ δ_gn)
    (hnonres : ∀ w : SupportedL2 X hX, ‖w - η_bg‖ ≤ R_db → IsUnit (1 - S.G w))
    (hbiLip : ∀ w : SupportedL2 X hX, ‖w - η_bg‖ ≤ R_db →
      ‖resolventForwardMap S w -
          resolventForwardMap S (lInfToSupportedL2ND hX hR hXsub η)‖ ≤
        M_db * ‖w - lInfToSupportedL2ND hX hR hXsub η‖ ∧
      ‖w - lInfToSupportedL2ND hX hR hXsub η‖ ≤
        4 * κ_star * ‖resolventForwardMap S w -
          resolventForwardMap S (lInfToSupportedL2ND hX hR hXsub η)‖)
    (href : ∀ (P : SupportedL2 X hX →L[ℂ] SupportedL2 X hX), (∀ x, P (P x) = P x) → ‖P‖ ≤ 1 →
      ∀ (N : ℕ), 1 ≤ N →
      ∀ (ρ' ε_P δ' : ℝ) (ϕ' : F), 0 ≤ ε_P → 0 ≤ δ' →
        ‖lInfToSupportedL2ND hX hR hXsub η - η_bg‖ ≤ ρ' → ρ' ≤ R_db / 2 →
        ‖(lInfToSupportedL2ND hX hR hXsub η - η_bg) -
          P (lInfToSupportedL2ND hX hR hXsub η - η_bg)‖ ≤ ε_P →
        ‖ϕ' - resolventForwardMap S (lInfToSupportedL2ND hX hR hXsub η)‖ ≤ δ' →
        2 * (1 + 4 * κ_star * M_db) * ε_P + 8 * κ_star * δ' ≤ R_db / 2 →
        (∀ n : ℕ, P (galerkinDbimIter S η_bg K_bg P N ϕ' η_bg n - η_bg) =
            galerkinDbimIter S η_bg K_bg P N ϕ' η_bg n - η_bg) ∧
        (∀ n : ℕ, ‖galerkinDbimIter S η_bg K_bg P N ϕ' η_bg n -
            lInfToSupportedL2ND hX hR hXsub η‖ ≤
            (1 / 2 : ℝ) ^ n * ρ' + 2 * (1 + 4 * κ_star * M_db) * ε_P + 8 * κ_star * δ') ∧
        (0 < (1 + 4 * κ_star * M_db) * ε_P + 4 * κ_star * δ' →
          ∀ n : ℕ,
            Nat.ceil (Real.log (ρ' / ((1 + 4 * κ_star * M_db) * ε_P + 4 * κ_star * δ')) /
              Real.log 2) ≤ n →
            ‖galerkinDbimIter S η_bg K_bg P N ϕ' η_bg n -
              lInfToSupportedL2ND hX hR hXsub η‖ ≤
              3 * (1 + 4 * κ_star * M_db) * ε_P + 12 * κ_star * δ')) :
    let t_stop := dbimMorozovStopIndex S η_bg R_db ((1 + 10 * (2 * κ_star) * M_db) * δ_gn) ϕ_δ u
    let recon_stop := dbimMorozovRecon S η_bg R_db ((1 + 10 * (2 * κ_star) * M_db) * δ_gn) ϕ_δ u
    t_stop ≤ max (Nat.log 2 (K_bal + 1) + 1)
        (Nat.ceil (Real.log (ρ₀ / (4 * κ_star * δ_gn)) / Real.log 2)) ∧
      (Module.finrank ℂ (galerkinLatticeSubspaceND hX hL (stage2TowerOrder K_base t_stop)) ≤
          (2 * stage2TowerOrder K_base t_stop + 1) ^ d ∧
        recon_stop ∈ galerkinLatticeSubspaceND hX hL (stage2TowerOrder K_base t_stop) ∧
        IsUnit (1 - S.G recon_stop)) ∧
      ‖recon_stop - lInfToSupportedL2ND hX hR hXsub η‖ ≤
        8 * κ_star * (1 + 10 * κ_star * M_db) * δ_gn := by
  intro t_stop recon_stop
  let η_star := lInfToSupportedL2ND hX hR hXsub η
  let κ₂ : ℝ := 2 * κ_star
  have hκ₂_pos : 0 < κ₂ := by dsimp only [κ₂]; linarith only [hκ_pos]
  have hκδ_pos : 0 < κ_star * δ_gn := mul_pos hκ_pos hδ_gn_pos
  let t₀ : ℕ := max (Nat.log 2 (K_bal + 1) + 1)
    (Nat.ceil (Real.log (ρ₀ / (4 * κ_star * δ_gn)) / Real.log 2))
  let K_t0 : ℕ := stage2TowerOrder K_base t₀
  have hKbal_le : K_bal ≤ K_t0 := le_stage2TowerOrder_of_log_le K_base K_bal t₀ (le_max_left _ _)
  have hPbg_t0 : galerkinLatticeProjND hX hL K_t0 η_bg = η_bg :=
    galerkinLatticeProjND_apply_of_mem hX hL K_t0 (hbg_mem t₀)
  let ε_t0 : ℝ := L ^ α * S_H / ((K_t0 + 1 : ℕ) : ℝ) ^ α
  have hεt0_nn : 0 ≤ ε_t0 := by
    dsimp only [ε_t0]
    have hKpos : (0 : ℝ) < ((K_t0 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K_t0)
    positivity
  have hproj_t0 : ‖(η_star - η_bg) - galerkinLatticeProjND hX hL K_t0 (η_star - η_bg)‖ ≤ ε_t0 := by
    rw [norm_sub_proj_sub_of_proj_eq (galerkinLatticeProjND hX hL K_t0) η_star η_bg hPbg_t0]
    exact norm_sub_galerkinLatticeProjND_le hX hR hXsub hRL η hα hSH hsob_sum hsob_le K_t0
  have hbal_t0 : (1 + 4 * κ_star * M_db) * ε_t0 ≤ 4 * κ_star * δ_gn := by
    have hKpos1 : (0 : ℝ) < ((K_bal + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K_bal)
    have hle_cast : ((K_bal + 1 : ℕ) : ℝ) ≤ ((K_t0 + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ hKbal_le
    have hanti : ε_t0 ≤ L ^ α * S_H / ((K_bal + 1 : ℕ) : ℝ) ^ α :=
      div_le_div_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hL.le α) hSH)
        (Real.rpow_pos_of_pos hKpos1 α) (Real.rpow_le_rpow hKpos1.le hle_cast hα.le)
    have hmul : (1 + 2 * κ₂ * M_db) * ε_t0 ≤
        (1 + 2 * κ₂ * M_db) * (L ^ α * S_H / ((K_bal + 1 : ℕ) : ℝ) ^ α) :=
      mul_le_mul_of_nonneg_left hanti (by nlinarith only [hκ₂_pos, hMdb_nn])
    have hres := hmul.trans hKbal_err
    dsimp only [κ₂] at hres
    linarith only [hres]
  have hfl_half_t0 : 2 * (1 + 4 * κ_star * M_db) * ε_t0 + 8 * κ_star * δ_gn ≤ R_db / 2 := by
    linarith only [hbal_t0, h20κ, hκδ_pos]
  have hstar_sub_ρ : ‖η_star - η_bg‖ ≤ ρ₀ := by
    rwa [norm_sub_rev]
  obtain ⟨_, hrate_t0, _⟩ := href (galerkinLatticeProjND hX hL K_t0)
    (galerkinLatticeProjND_idem hX hL K_t0) (norm_galerkinLatticeProjND_le_one hX hL K_t0)
    N_mat hN_mat ρ₀ ε_t0 δ_gn ϕ_δ hεt0_nn hδ_gn_pos.le hstar_sub_ρ hρ₀_half hproj_t0
    hgn_noise hfl_half_t0
  have hhalf_t0 : (1 / 2 : ℝ) ^ t₀ * ρ₀ ≤ 4 * κ_star * δ_gn :=
    half_pow_mul_le_of_ceil_log2 ((norm_nonneg _).trans hinit) (by linarith only [hκδ_pos])
      (le_max_right _ _)
  have horacle_t0 : ‖u t₀ - η_star‖ ≤ 10 * κ₂ * δ_gn := by
    rw [hu t₀]
    have hr := hrate_t0 t₀
    dsimp only [κ₂, K_t0, η_star] at hr ⊢
    linarith only [hr, hhalf_t0, hbal_t0]
  have hbiLip_κ₂ : ∀ w : SupportedL2 X hX, ‖w - η_bg‖ ≤ R_db →
      ‖resolventForwardMap S w - resolventForwardMap S η_star‖ ≤ M_db * ‖w - η_star‖ ∧
        ‖w - η_star‖ ≤ 2 * κ₂ * ‖resolventForwardMap S w - resolventForwardMap S η_star‖ := by
    intro w hw
    obtain ⟨h1, h2⟩ := hbiLip w hw
    dsimp only [κ₂]
    exact ⟨h1, by linarith only [h2]⟩
  obtain ⟨ht_le, hstop_ball, hstop_acc⟩ := dbimMorozov_terminates_and_optimal S η_bg
    hκ₂_pos.le hMdb_nn hbiLip_κ₂ (by linarith only [hstar_sub_ρ, hρ₀_half])
    (by dsimp only [κ₂]; linarith only [h20κ]) hgn_noise horacle_t0
  have hmem_stop :
      recon_stop ∈ galerkinLatticeSubspaceND hX hL (stage2TowerOrder K_base t_stop) := by
    have hrew : recon_stop = galerkinDbimIter S η_bg K_bg
        (galerkinLatticeProjND hX hL (stage2TowerOrder K_base t_stop)) N_mat ϕ_δ η_bg t_stop :=
      hu t_stop
    have hPstop : galerkinLatticeProjND hX hL (stage2TowerOrder K_base t_stop) recon_stop =
        recon_stop := by
      rw [hrew]
      exact proj_galerkinDbimIter S K_bg
        (galerkinLatticeProjND_idem hX hL (stage2TowerOrder K_base t_stop))
        (galerkinLatticeProjND_apply_of_mem hX hL _ (hbg_mem t_stop))
        N_mat ϕ_δ η_bg t_stop
    rw [← hPstop]
    exact Submodule.starProjection_apply_mem
      (galerkinLatticeSubspaceND hX hL (stage2TowerOrder K_base t_stop)) recon_stop
  have hacc_rew : 4 * κ₂ * (1 + 5 * κ₂ * M_db) * δ_gn =
      8 * κ_star * (1 + 10 * κ_star * M_db) * δ_gn := by
    dsimp only [κ₂]; ring
  exact ⟨ht_le,
    ⟨finrank_galerkinLatticeSubspaceND_le hX hL (stage2TowerOrder K_base t_stop),
      hmem_stop, hnonres recon_stop hstop_ball⟩,
    hstop_acc.trans_eq hacc_rew⟩

/-- **Beyond-Born Global CGO → Galerkin DBIM + Observable Morozov Guarantee Predicate (`∀ d ≥ 3`):**
packages the complete Stage-1 limited-aperture lock-on + Stage-2 beyond-Born Galerkin DBIM +
observable Morozov guarantee at any unknown `(α, S_H)` and strong non-resonant scatterer `η`
(ZERO Born smallness condition!). -/
def BeyondBornTwoStageGuaranteeND {d : ℕ} {U F : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (hd : 3 ≤ d) {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    (hL : 0 < L) {φ₁ φ₂ θ₁ θ₂ M_η : ℝ} (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) (hM_η : 0 ≤ M_η)
    (S : LippmannSchwingerSystem ℂ (SupportedL2 X hX) U F)
    (η : LInfRd d X) (K_star : F →L[ℂ] SupportedL2 X hX)
    (κ_star r_lock R_db M_db α S_H : ℝ) : Prop :=
  Summable (fun m : Fin d → ℤ =>
    ‖latticeFreqND L m‖ ^ (2 * α) *
      ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) →
  (L ^ d * ∑' m : Fin d → ℤ,
    ‖latticeFreqND L m‖ ^ (2 * α) *
      ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤ S_H ^ 2) →
  ∀ {δ : ℝ}, 0 < δ →
    δ ≤ patchAdaptiveTwoStageWarmStartThresholdND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ (2 * r_lock) →
  ∀ (A_noisy : Rd d → ℝ → ℝ → ℂ),
    (∀ (hs : 0 < patchReconScaleND R k φ₁ φ₂ θ₁ θ₂ δ),
      ∀ m ∈ latticeCubeND d
        (adaptiveLatticeOrder (patchAdaptiveDyadicHorizonND d R k L φ₁ φ₂ θ₁ θ₂ δ)),
      ∀ j ∈ Finset.range (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ),
      ∀ ℓ ∈ Finset.range (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ),
        ‖A_noisy (latticeFreqND L m)
            (chebRealNode φ₁ φ₂ (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ) j)
            (chebRealNode θ₁ θ₂ (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ) ℓ) -
          scatteringAmpRealND k η
            (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • latticeFreqND L m) k η hs hRL)
            (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • latticeFreqND L m))
              (chebRealNode φ₁ φ₂ (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ) j)
              (chebRealNode θ₁ θ₂ (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ) ℓ))‖ ≤ δ) →
  ∀ (N_mat : ℕ), 1 ≤ N_mat →
  ∀ (ϕ_δ : F) (δ_gn : ℝ),
    0 < δ_gn → 20 * κ_star * δ_gn ≤ R_db / 2 →
    ‖ϕ_δ - resolventForwardMap S (lInfToSupportedL2ND hX hR hXsub η)‖ ≤ δ_gn →
    let J := patchAdaptiveDyadicHorizonND d R k L φ₁ φ₂ θ₁ θ₂ δ
    let K_base := patchAdaptiveMaxLatticeOrderND d R k L φ₁ φ₂ θ₁ θ₂ δ
    let η_star := lInfToSupportedL2ND hX hR hXsub η
    let η_bg := beyondBornStage1BgND hd hR hX hk hL hφ hθ hM_η δ A_noisy
    let K_bg := forwardMapDerivLeftInv (distortedBornSystem S η_star) K_star (η_bg - η_star)
    let K_bal := patchAdaptiveGalerkinNoiseBalancedOrderND d R k L α S_H φ₁ φ₂ θ₁ θ₂
      (2 * κ_star) M_db δ δ_gn
    let ρ₀ := patchAdaptiveReconLogConstND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
      (Real.log (1 / δ)) ^ (-(2 * α / (5 * (2 * α + (d : ℝ)))))
    let t_stop := beyondBornStopIndexND hd hR hX hk hL hφ hθ hM_η δ S K_bg
      R_db (2 * κ_star) M_db δ_gn N_mat A_noisy ϕ_δ
    let recon_stop := beyondBornPatchTwoStageReconND hd hR hX hk hL hφ hθ hM_η δ S K_bg
      R_db (2 * κ_star) M_db δ_gn N_mat A_noisy ϕ_δ
    (IsUnit (1 - S.G η_bg) ∧
      (∀ x : SupportedL2 X hX, K_bg (distortedBornDeriv S η_bg x) = x) ∧
      ‖K_bg‖ ≤ 2 * κ_star) ∧
    t_stop ≤ max (Nat.log 2 (K_bal + 1) + 1)
        (Nat.ceil (Real.log (ρ₀ / (4 * κ_star * δ_gn)) / Real.log 2)) ∧
    (Module.finrank ℂ (galerkinLatticeSubspaceND hX hL (stage2TowerOrder K_base t_stop)) ≤
        (2 * stage2TowerOrder K_base t_stop + 1) ^ d ∧
      recon_stop ∈ galerkinLatticeSubspaceND hX hL (stage2TowerOrder K_base t_stop) ∧
      IsUnit (1 - S.G recon_stop)) ∧
    ((((latticeCubeND d (adaptiveLatticeOrder J)).card *
          (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ * patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ) : ℕ) : ℝ) ≤
        patchAdaptiveTotalSamplesConstND d R k L φ₁ φ₂ θ₁ θ₂ *
          (Real.log (1 / δ)) ^ ((8 + (d : ℝ)) / 5) ∧
      (∀ j ℓ : ℕ,
        chebRealNode φ₁ φ₂ (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ) j ∈ Set.Icc φ₁ φ₂ ∧
        chebRealNode θ₁ θ₂ (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ) ℓ ∈ Set.Icc θ₁ θ₂)) ∧
    ‖recon_stop - η_star‖ ≤ 8 * κ_star * (1 + 10 * κ_star * M_db) * δ_gn

/-- **FLAGSHIP ALL-DIMENSION (`∀ d ≥ 3`) GLOBAL ARBITRARY-CONTRAST CGO → BEYOND-BORN GALERKIN DBIM
+ OBSERVABLE MOROZOV SYNTHESIS THEOREM:**
Take ANY spatial dimension `d ≥ 3`, ANY Banach `LippmannSchwingerSystem ℂ (SupportedL2 X hX) U F`,
and ANY compactly supported contrast `η : LInfRd d X` (`‖η‖ ≤ M_η`) of **ARBITRARY STRENGTH**
(NO Born smallness condition `‖S.G‖ * ‖η_*‖ < 1`!!), requiring ONLY non-resonance
`IsUnit (1 - S.G η_*)` and bounded left-invertibility of `distortedBornDeriv S η_*` (`‖K_*‖ ≤ κ_*`).
Then there exist explicit uniform Stage-2 constants `r_lock, R_db > 0`, `M_db ≥ 0` (independent of
`α, S_H, ρ₀` and noisy data!) such that for EVERY unknown `α > 0`, `S_H ≥ 0`:
`BeyondBornTwoStageGuaranteeND` holds! -/
theorem global_cgo_to_beyondBorn_galerkinDbim_morozov_ND {d : ℕ} {U F : Type*}
    [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (hd : 3 ≤ d) {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {φ₁ φ₂ θ₁ θ₂ M_η : ℝ} (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) (hM_η : 0 ≤ M_η)
    (S : LippmannSchwingerSystem ℂ (SupportedL2 X hX) U F)
    (η : LInfRd d X) (hη : ‖η‖ ≤ M_η)
    (hunit_star : IsUnit (1 - S.G (lInfToSupportedL2ND hX hR hXsub η)))
    (K_star : F →L[ℂ] SupportedL2 X hX)
    (hleft_star : ∀ x : SupportedL2 X hX,
      K_star (distortedBornDeriv S (lInfToSupportedL2ND hX hR hXsub η) x) = x)
    {κ_star : ℝ} (hK_le : ‖K_star‖ ≤ κ_star) (hκ_pos : 0 < κ_star) :
    ∃ (r_lock R_db M_db : ℝ), 0 < r_lock ∧ 0 < R_db ∧ 0 ≤ M_db ∧ r_lock ≤ R_db / 2 ∧
      ∀ {α S_H : ℝ}, 0 < α → 0 ≤ S_H →
        0 < patchAdaptiveTwoStageWarmStartThresholdND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂
          (2 * r_lock) ∧
        BeyondBornTwoStageGuaranteeND hd hX hR hXsub hk hRL (by linarith only [hR, hRL])
          hφ hθ hM_η S η K_star κ_star r_lock R_db M_db α S_H := by
  have hL : 0 < L := by linarith only [hR, hRL]
  obtain ⟨r_lock, R_db, M_db, hrlock_pos, hRdb_pos, hMdb_nn, hrlock_half, htransfer⟩ :=
    exists_beyondBorn_handoff_transfer S (lInfToSupportedL2ND hX hR hXsub η) hunit_star K_star
      hleft_star hK_le
  refine ⟨r_lock, R_db, M_db, hrlock_pos, hRdb_pos, hMdb_nn, hrlock_half, fun {α S_H} hα hSH =>
    ⟨patchAdaptiveTwoStageWarmStartThresholdND_pos d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ (2 * r_lock),
      ?_⟩⟩
  intro hsob_sum hsob_le δ hδ_pos hδ_le A_noisy hnoise N_mat hN_mat ϕ_δ δ_gn
    hδ_gn_pos h20κ hgn_noise J K_base η_star η_bg K_bg K_bal ρ₀ t_stop recon_stop
  have hδ_ad : δ ≤ patchAdaptiveLepskiiThresholdND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ :=
    hδ_le.trans (min_le_left _ _)
  obtain ⟨hcomp, hnodes, hL2⟩ := patchAdaptiveLepskiiClosedFormReconND_oracle_rate hd hX hR hXsub
    hk hRL hφ hθ η hM_η hη hα hSH hsob_sum hsob_le hδ_pos hδ_ad A_noisy hnoise
  have hinit_raw : ‖η_bg - η_star‖ ≤ ρ₀ :=
    (norm_projectToSupportedL2_sub_lInfToSupportedL2ND_le hX hR hXsub _ η).trans hL2
  have hρ₀_le_lock : ρ₀ ≤ r_lock := by
    have h1 := patchAdaptiveReconLogConstND_mul_rpow_le_half_Rb X hR hk hL hφ hθ hM_η hα hSH
      (by linarith only [hrlock_pos] : 0 < 2 * r_lock) hδ_pos hδ_le
    linarith only [h1]
  have hbg_lock : ‖η_bg - η_star‖ ≤ r_lock := hinit_raw.trans hρ₀_le_lock
  have hρ₀_half : ρ₀ ≤ R_db / 2 := hρ₀_le_lock.trans hrlock_half
  obtain ⟨hunit_bg, hKbg_left, hKbg_norm, hnonres_bg, hbiLip_bg, href_bg⟩ :=
    htransfer η_bg hbg_lock
  have hKbal_err : (1 + 2 * (2 * κ_star) * M_db) *
      (L ^ α * S_H / ((K_bal + 1 : ℕ) : ℝ) ^ α) ≤ 2 * (2 * κ_star) * δ_gn :=
    patchAdaptiveGalerkinNoiseBalancedOrderND_error_le (d := d) (R := R) (k := k)
      (φ₁ := φ₁) (φ₂ := φ₂) (θ₁ := θ₁) (θ₂ := θ₂) (δ := δ) hL hα hSH
      (by linarith only [hκ_pos]) hMdb_nn hδ_gn_pos
  let u_tower := beyondBornStage2TowerND hd hR hX hk hL hφ hθ hM_η δ S K_bg N_mat A_noisy ϕ_δ
  obtain ⟨ht_le, hfin_mem, hacc⟩ := beyondBorn_tower_morozov_aux hX hR hXsub hRL hL S η hα hSH
    hκ_pos hMdb_nn hδ_gn_pos h20κ hsob_sum hsob_le η_bg K_bg K_base K_bal N_mat hN_mat ϕ_δ
    u_tower (fun _ => rfl) hKbal_err hinit_raw hρ₀_half
    (beyondBornStage1BgND_mem hd hR hX hk hL hφ hθ hM_η δ A_noisy)
    hgn_noise hnonres_bg hbiLip_bg href_bg
  exact ⟨⟨hunit_bg, hKbg_left, hKbg_norm⟩, ht_le, hfin_mem, ⟨hcomp, hnodes⟩, hacc⟩

end ConstructiveWitnessAndGlobalND

end MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND
