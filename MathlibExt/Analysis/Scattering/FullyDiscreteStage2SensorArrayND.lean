/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.AdaptiveStage2DiscrepancyStoppingND

/-!
# 100% Finite-Array Stage-2 Sensor Synthesis & Triple-Adaptive Oracle-Free Nonlinear Diffraction
Tomography (`∀ d ≥ 3` & Literal 3D Outgoing Helmholtz PDE)

Track A Central Spine **Step 27**: eliminates the **very last continuous-function input**
(`ϕ_δ : ι → L2R d`) from Stage 2 of the two-stage closed-form nonlinear diffraction tomography
solver, achieving a **100% finite-array-in → finite-dimensional-out, 100% oracle-free, 100%
limited-aperture, 100% integral-free, 100% measurability-free, 100% `Ring.inverse`-free** solver
across every spatial dimension `d ≥ 3` AND directly on the literal 3D outgoing Helmholtz PDE!

## Main Results

1. **Exact `L^∞(X)` Identification of the Demodulated Scattered Source (`Section 1`):**
   - `effectiveSourceLInfND`: identifies the demodulated nonlinear scattered source
     `1_X · η · u_j · e^{-i k_j ⟨·, θ_j⟩}` as an explicit element of `L^∞(X)` whose canonical `L²`
     extension agrees identically with `scatteredSourceOpND` (all `d ≥ 1`) and `scatteredSourceOp`
     (`d = 3`), with identical continuous Fourier transform `𝓕`.
2. **Stage-2 Discrete Frequency-Array Synthesizer & Regularity-Blind Lepskii Stage-2 Sensor
   Synthesizer (`Section 2`, `ZERO` Integrals, `ZERO` Measurability on `F_meas`!):**
   - `stage2SensorSynthND`: synthesizes `ϕ_disc : ι → L2R d` strictly from `|ι| · (2 K_s + 1)^d`
     raw complex frequency-sensor readings `F_meas j (m / L)` (`m ∈ [-K_s, K_s]^d`).
   - `norm_stage2SensorSynthND_sub_forwardMap_ND_le` &
     `norm_stage2SensorSynthND_sub_forwardMap_3D_le`: exact dimension-free `∀ K_s : ℕ` error bound
     `L^β S_meas / (K_s + 1)^β + ((2 K_s + 1) / L)^{d / 2} · ε_s` on BOTH `multiAngleRieszNDSystem`
     and `multiAngleHelmholtz3DSystem`!
   - `stage2LepskiiSensorSynthND` & `stage2LepskiiSensorSynthND_oracle_rate_ND` / `_3D`:
     **regularity-blind Stage-2 Lepskii sensor synthesizer** (**ZERO `β`, ZERO `S_meas`**, ZERO
     integrals, ZERO measurability on `F_meas`!) achieving the simultaneous minimax-optimal
     polynomial rate `C_s(d, L, β, S_meas) · ε_s^{2 β / (2 β + d)} → 0` for EVERY unknown `β > 0`
     and `S_meas ≥ 0`!
3. **100% Finite-Array-In → Finite-Dim-Out, Triple-Adaptive Oracle-Free Nonlinear Tomography
   (`Section 3`):**
   - `finiteArrayOracleFreeReconND` & `finiteArray_oracleFree_patchMorozov_ND`: couples
     Stage 1's finite limited-aperture array `A_noisy` + Stage 2's finite sensor array `F_meas`
     into Step 26's 100% oracle-free Morozov solver (`∀ d ≥ 3`).
   - `finiteArrayHelmholtz3DRecon` & `helmholtz3D_finiteArray_oracleFree_patchMorozov_recon`:
     literal 3D outgoing Helmholtz PDE instantiation certifying `Helmholtz3DPhysicalWavefieldCert`
     + finite halting `t_stop ≤ t₀` + explicit numeric floor **`≤ 4 κ (1 + 20 κ) δ_gn`**!
   - `helmholtz3D_tripleAdaptive_finiteArray_recon`: **TRIPLE-ADAPTIVE** literal 3D Helmholtz
     theorem where Stage 1 uses Lepskii (ZERO `α, S_H`), Stage 2 data synthesis uses Lepskii
     (ZERO `β, S_meas`), AND Stage 2 iteration uses observable Morozov stopping (ZERO `α, S_H, ρ₀`),
     recovering `η_*` from raw finite arrays `(A_noisy, F_meas)` alone to
     `≤ 4 κ (1 + 20 κ) · (C_s · ε_s^{2 β / (2 β + 3)})`!
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.FullyDiscreteStage2SensorArrayND

open MeasureTheory Set Filter Topology FourierTransform Metric _root_.InnerProductSpace
open scoped ENNReal NNReal ComplexConjugate Pointwise RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.ForwardMapAnalyticityFrechetND
open MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND
open MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND
open MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND
open MathlibExt.Analysis.Scattering.ConstructiveLimitedApertureChebyshevDFTReconND
open MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND
open MathlibExt.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND
open MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND
open MathlibExt.Analysis.Scattering.FullyDiscreteLimitedApertureAdaptiveReconND
open MathlibExt.Analysis.Scattering.Helmholtz3DFullyDiscreteAdaptiveRecon
open MathlibExt.Analysis.Scattering.AdaptiveStage2DiscrepancyStoppingND

/-!
## Section 1: Exact `L^∞(X)` Identification of the Demodulated Scattered Source
-/

section EffectiveScatteredSourceLInf

/-- Pointwise demodulated nonlinear scattered source `η(x) · u(x) · e^{-i k ⟨x, θ⟩}`. -/
def effectiveSourceFunND {d : ℕ} (k : ℝ) (θ : Rd d) {X : Set (Rd d)}
    (η u : LInfRd d X) (x : Rd d) : ℂ :=
  (η : Rd d → ℂ) x * (u : Rd d → ℂ) x * planeWaveFunND (-k) θ x

private theorem ae_norm_le_norm_LInfRd {d : ℕ} {X : Set (Rd d)} (f : LInfRd d X) :
    ∀ᵐ x ∂((volume : Measure (Rd d)).restrict X), ‖(f : Rd d → ℂ) x‖ ≤ ‖f‖ := by
  have hess : eLpNormEssSup (f : Rd d → ℂ) ((volume : Measure (Rd d)).restrict X) =
      ENNReal.ofReal ‖f‖ := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable f), Lp.norm_def,
      ENNReal.ofReal_toReal (Lp.memLp f).eLpNorm_ne_top]
  filter_upwards [ae_le_eLpNormEssSup (f := (f : Rd d → ℂ))
    (μ := (volume : Measure (Rd d)).restrict X)] with x hx
  rw [hess, ← ofReal_norm] at hx
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg f)).mp hx

theorem memLp_effectiveSourceFunND {d : ℕ} (k : ℝ) (θ : Rd d) {X : Set (Rd d)}
    (η u : LInfRd d X) :
    MemLp (effectiveSourceFunND k θ η u) ∞ ((volume : Measure (Rd d)).restrict X) := by
  have hmeas : AEStronglyMeasurable (effectiveSourceFunND k θ η u)
      ((volume : Measure (Rd d)).restrict X) :=
    ((Lp.aestronglyMeasurable η).mul (Lp.aestronglyMeasurable u)).mul
      (continuous_planeWaveFunND (-k) θ).aestronglyMeasurable
  refine memLp_top_of_bound hmeas (‖η‖ * ‖u‖) ?_
  filter_upwards [ae_norm_le_norm_LInfRd η, ae_norm_le_norm_LInfRd u] with x hηx hux
  unfold effectiveSourceFunND
  rw [norm_mul, norm_mul, norm_planeWaveFunND, mul_one]
  exact mul_le_mul hηx hux (norm_nonneg _) (norm_nonneg η)

/-- Concrete `L^∞(X)` element representing the demodulated nonlinear scattered source
`η · u · e^{-i k ⟨·, θ⟩}` (`‖effectiveSourceLInfND k θ η u‖ ≤ ‖η‖ * ‖u‖`). -/
def effectiveSourceLInfND {d : ℕ} (k : ℝ) (θ : Rd d) {X : Set (Rd d)}
    (η u : LInfRd d X) : LInfRd d X :=
  (memLp_effectiveSourceFunND k θ η u).toLp (effectiveSourceFunND k θ η u)

theorem contrastExtND_effectiveSourceLInfND_ae {d : ℕ} (k : ℝ) (θ : Rd d)
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (η u : LInfRd d X) :
    contrastExtND X (effectiveSourceLInfND k θ η u) =ᵐ[volume]
      scatteredSourceFunND k θ (lInfToSupportedL2ND hX hR hXsub η) u := by
  have hsrc_ae : ∀ᵐ x ∂(volume : Measure (Rd d)),
      x ∈ X → (effectiveSourceLInfND k θ η u : Rd d → ℂ) x = effectiveSourceFunND k θ η u x :=
    (ae_restrict_iff' hX).mp (memLp_effectiveSourceFunND k θ η u).coeFn_toLp
  have hη_ae : ((lInfToSupportedL2ND hX hR hXsub η : SupportedL2 X hX) : L2R d) =ᵐ[volume]
      contrastExtND X η := by
    rw [lInfToSupportedL2ND_coe]
    exact contrastExtL2ND_coeFn hX hR hXsub η
  filter_upwards [hsrc_ae, hη_ae] with x hsrc hηx
  by_cases hx : x ∈ X
  · simp only [contrastExtND, scatteredSourceFunND, Set.indicator_of_mem hx, hsrc hx,
      effectiveSourceFunND]
    rw [hηx, contrastExtND, Set.indicator_of_mem hx]
  · simp [contrastExtND, scatteredSourceFunND, Set.indicator_of_notMem hx]

/-- Exact `L²(ℝᵈ)` equality between `contrastExtL2ND (effectiveSourceLInfND k θ η u)` and
`scatteredSourceOpND k θ (lInfToSupportedL2ND η) u`. -/
theorem contrastExtL2ND_effectiveSourceLInfND_eq_scatteredSourceOpND {d : ℕ} (k : ℝ) (θ : Rd d)
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (η u : LInfRd d X) :
    contrastExtL2ND hX hR hXsub (effectiveSourceLInfND k θ η u) =
      scatteredSourceOpND k θ (lInfToSupportedL2ND hX hR hXsub η) u := by
  apply Lp.ext
  filter_upwards [contrastExtL2ND_coeFn hX hR hXsub (effectiveSourceLInfND k θ η u),
    (memLp_scatteredSourceFunND k θ (lInfToSupportedL2ND hX hR hXsub η) u).coeFn_toLp,
    contrastExtND_effectiveSourceLInfND_ae k θ hX hR hXsub η u] with x h1 h2 h3
  change (contrastExtL2ND hX hR hXsub (effectiveSourceLInfND k θ η u) : Rd d → ℂ) x =
    ((memLp_scatteredSourceFunND k θ (lInfToSupportedL2ND hX hR hXsub η) u).toLp _) x
  rw [h1, h2, h3]

/-- Exact Fourier transform equality between `contrastExtND X (effectiveSourceLInfND k θ η u)` and
`scatteredSourceFunND k θ (lInfToSupportedL2ND η) u` at every frequency `ξ ∈ ℝᵈ`. -/
theorem fourier_contrastExtND_effectiveSourceLInfND_eq {d : ℕ} (k : ℝ) (θ : Rd d)
    {X : Set (Rd d)} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) (η u : LInfRd d X) (ξ : Rd d) :
    𝓕 (contrastExtND X (effectiveSourceLInfND k θ η u)) ξ =
      𝓕 (scatteredSourceFunND k θ (lInfToSupportedL2ND hX hR hXsub η) u) ξ := by
  rw [Real.fourier_eq, Real.fourier_eq]
  refine integral_congr_ae ?_
  filter_upwards [contrastExtND_effectiveSourceLInfND_ae k θ hX hR hXsub η u] with x hx
  rw [hx]

/-- Exact 3D `L²(ℝ³)` equality matching `scatteredSourceOp` of `multiAngleHelmholtz3DSystem`. -/
theorem contrastExtL2ND_effectiveSourceLInfND_eq_scatteredSourceOp_3D (k : ℝ) (θ : R3)
    {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η u : LInfR3 X) :
    contrastExtL2ND hX hR hXsub (effectiveSourceLInfND k θ η u) =
      scatteredSourceOp k θ hX (lInfToSupportedL2ND hX hR hXsub η) u := by
  apply Lp.ext
  filter_upwards [contrastExtL2ND_coeFn hX hR hXsub (effectiveSourceLInfND k θ η u),
    (memLp_scatteredSourceFun k θ (lInfToSupportedL2ND hX hR hXsub η) u).coeFn_toLp,
    contrastExtND_effectiveSourceLInfND_ae k θ hX hR hXsub η u] with x h1 h2 h3
  change (contrastExtL2ND hX hR hXsub (effectiveSourceLInfND k θ η u) : R3 → ℂ) x =
    ((memLp_scatteredSourceFun k θ (lInfToSupportedL2ND hX hR hXsub η) u).toLp _) x
  rw [h1, h2, h3]
  rfl

/-- Exact 3D Fourier transform equality matching `scatteredSourceFun` of
`multiAngleHelmholtz3DSystem`. -/
theorem fourier_contrastExtND_effectiveSourceLInfND_eq_3D (k : ℝ) (θ : R3)
    {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η u : LInfR3 X) (ξ : R3) :
    𝓕 (contrastExtND X (effectiveSourceLInfND k θ η u)) ξ =
      𝓕 (scatteredSourceFun k θ (lInfToSupportedL2ND hX hR hXsub η) u) ξ :=
  fourier_contrastExtND_effectiveSourceLInfND_eq k θ hX hR hXsub η u ξ

end EffectiveScatteredSourceLInf

/-!
## Section 2: Stage-2 Discrete Frequency-Array Synthesizer & Regularity-Blind Lepskii Stage-2 Sensor
-/

section Stage2DiscreteSensorSynthesizer

/-- **Stage-2 Discrete Frequency-Array Sensor Synthesizer (ZERO Integrals, ZERO Measurability):**
given ANY completely arbitrary raw complex sensor lookup table `F_meas : ι → Rd d → ℂ`, synthesizes
the multi-angle Stage-2 data vector `ϕ_disc : ι → L2R d` reading ONLY the `|ι| · (2 K_s + 1)^d`
scalar frequency samples `{F_meas j (latticeFreqND L m) | j : ι, m ∈ latticeCubeND d K_s}`! -/
def stage2SensorSynthND {d : ℕ} {ι : Type*} {L : ℝ} (hL : 0 < L)
    (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (K_s : ℕ) (F_meas : ι → Rd d → ℂ) : ι → L2R d :=
  fun j => spectralProj (Y j)ᶜ (hY j).compl
    (fullyDiscreteSynthL2ND hL (latticeCubeND d K_s) (F_meas j))

/-- **Exact Dimension-Free Stage-2 Discrete Frequency-Array Error Bound (`∀ d ≥ 1`, `∀ K_s : ℕ`):**
for `multiAngleRieszNDSystem`, with ZERO measurability or integrability hypotheses on `F_meas`,
whenever every view's demodulated scattered source has periodic `H^β(Q_L)` energy `≤ S_meas²` and
uniform sensor noise `≤ ε_s` on `latticeCubeND d K_s`:
`‖stage2SensorSynthND hL Y hY K_s F_meas - S.forwardMap η_*‖ ≤
  L^β · S_meas / (K_s + 1)^β + ((2 K_s + 1) / L)^{d/2} · ε_s`! -/
theorem norm_stage2SensorSynthND_sub_forwardMap_ND_le {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 1 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {L : ℝ} (hRL : 2 * R < L)
    (η : LInfRd d X) {β S_meas ε_s : ℝ} (hβ : 0 < β) (hSm : 0 ≤ S_meas) (hε : 0 ≤ ε_s)
    (K_s : ℕ) (F_meas : ι → Rd d → ℂ) :
    let S := multiAngleRieszNDSystem hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
    let η_star := lInfToSupportedL2ND hX hR hXsub η
    let u := S.totalField η_star
    (∀ j : ι, Summable (fun m : Fin d → ℤ =>
      ‖latticeFreqND L m‖ ^ (2 * β) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ *
          𝓕 (scatteredSourceFunND (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L m)‖ ^ 2)) →
    (∀ j : ι, L ^ d * ∑' m : Fin d → ℤ,
      ‖latticeFreqND L m‖ ^ (2 * β) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ *
          𝓕 (scatteredSourceFunND (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L m)‖ ^ 2 ≤
      S_meas ^ 2) →
    (∀ j : ι, ∀ m ∈ latticeCubeND d K_s,
      ‖F_meas j (latticeFreqND L m) -
        𝓕 (scatteredSourceFunND (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L m)‖ ≤ ε_s) →
    ‖stage2SensorSynthND (by linarith only [hR, hRL] : 0 < L) Y hY K_s F_meas -
        S.forwardMap η_star‖ ≤
      L ^ β * S_meas / ((K_s + 1 : ℕ) : ℝ) ^ β +
        (((2 * K_s + 1 : ℕ) : ℝ) / L) ^ ((d : ℝ) / 2) * ε_s := by
  intro S η_star u hsob_sum hsob_le hF_err
  have hL : 0 < L := by linarith only [hR, hRL]
  have hK1_pos : (0 : ℝ) < ((K_s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K_s)
  have hrhs_nn : 0 ≤ L ^ β * S_meas / ((K_s + 1 : ℕ) : ℝ) ^ β +
      (((2 * K_s + 1 : ℕ) : ℝ) / L) ^ ((d : ℝ) / 2) * ε_s := by positivity
  rw [pi_norm_le_iff_of_nonneg hrhs_nn]
  intro j
  let g_j : LInfRd d X := effectiveSourceLInfND (k_v j) (θ_v j) η (u j)
  have hfwd_j : S.forwardMap η_star j =
      spectralProj (Y j)ᶜ (hY j).compl (contrastExtL2ND hX hR hXsub g_j) := by
    change spectralProj (Y j)ᶜ (hY j).compl (scatteredSourceOpND (k_v j) (θ_v j) η_star (u j)) = _
    rw [contrastExtL2ND_effectiveSourceLInfND_eq_scatteredSourceOpND (k_v j) (θ_v j) hX hR hXsub
      η (u j)]
  have hsub_j : (stage2SensorSynthND hL Y hY K_s F_meas - S.forwardMap η_star) j =
      spectralProj (Y j)ᶜ (hY j).compl
        (fullyDiscreteSynthL2ND hL (latticeCubeND d K_s) (F_meas j) -
          contrastExtL2ND hX hR hXsub g_j) := by
    rw [Pi.sub_apply, stage2SensorSynthND, hfwd_j, ← map_sub]
  rw [hsub_j]
  have hproj_le : ‖spectralProj (Y j)ᶜ (hY j).compl
        (fullyDiscreteSynthL2ND hL (latticeCubeND d K_s) (F_meas j) -
          contrastExtL2ND hX hR hXsub g_j)‖ ≤
      ‖fullyDiscreteSynthL2ND hL (latticeCubeND d K_s) (F_meas j) -
        contrastExtL2ND hX hR hXsub g_j‖ :=
    norm_spectralProj_apply_le (Y j)ᶜ (hY j).compl _
  have hfou_eq : ∀ m : Fin d → ℤ,
      𝓕 (contrastExtND X g_j) (latticeFreqND L m) =
        𝓕 (scatteredSourceFunND (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L m) := fun m =>
    fourier_contrastExtND_effectiveSourceLInfND_eq (k_v j) (θ_v j) hX hR hXsub η (u j) _
  have hsum_j : Summable (fun m : Fin d → ℤ =>
      ‖latticeFreqND L m‖ ^ (2 * β) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X g_j) (latticeFreqND L m)‖ ^ 2) := by
    simpa only [hfou_eq] using hsob_sum j
  have hle_j : L ^ d * ∑' m : Fin d → ℤ,
      ‖latticeFreqND L m‖ ^ (2 * β) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X g_j) (latticeFreqND L m)‖ ^ 2 ≤ S_meas ^ 2 := by
    simpa only [hfou_eq] using hsob_le j
  have herr_j : ∀ m ∈ latticeCubeND d K_s,
      ‖F_meas j (latticeFreqND L m) - 𝓕 (contrastExtND X g_j) (latticeFreqND L m)‖ ≤ ε_s :=
    fun m hm => by simpa only [hfou_eq] using hF_err j m hm
  exact hproj_le.trans (norm_fullyDiscreteSynthL2ND_cube_general_sub_le hX hR hXsub hRL g_j
    hβ hSm hε hsum_j hle_j K_s (F_meas j) herr_j)

/-- **Exact 3D Outgoing Helmholtz Stage-2 Discrete Frequency-Array Error Bound (`∀ K_s : ℕ`):**
applies directly to `multiAngleHelmholtz3DSystem` with ZERO measurability hypotheses on `F_meas`! -/
theorem norm_stage2SensorSynthND_sub_forwardMap_3D_le {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L)
    (η : LInfR3 X) {β S_meas ε_s : ℝ} (hβ : 0 < β) (hSm : 0 ≤ S_meas) (hε : 0 ≤ ε_s)
    (K_s : ℕ) (F_meas : ι → R3 → ℂ) :
    let S := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
    let η_star := lInfToSupportedL2ND hX hR hXsub η
    let u := S.totalField η_star
    (∀ j : ι, Summable (fun m : Fin 3 → ℤ =>
      ‖latticeFreqND L m‖ ^ (2 * β) *
        ‖((L ^ 3 : ℝ) : ℂ)⁻¹ *
          𝓕 (scatteredSourceFun (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L m)‖ ^ 2)) →
    (∀ j : ι, L ^ 3 * ∑' m : Fin 3 → ℤ,
      ‖latticeFreqND L m‖ ^ (2 * β) *
        ‖((L ^ 3 : ℝ) : ℂ)⁻¹ *
          𝓕 (scatteredSourceFun (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L m)‖ ^ 2 ≤
      S_meas ^ 2) →
    (∀ j : ι, ∀ m ∈ latticeCubeND 3 K_s,
      ‖F_meas j (latticeFreqND L m) -
        𝓕 (scatteredSourceFun (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L m)‖ ≤ ε_s) →
    ‖stage2SensorSynthND (by linarith only [hR, hRL] : 0 < L) Y hY K_s F_meas -
        S.forwardMap η_star‖ ≤
      L ^ β * S_meas / ((K_s + 1 : ℕ) : ℝ) ^ β +
        (((2 * K_s + 1 : ℕ) : ℝ) / L) ^ (3 / 2 : ℝ) * ε_s := by
  intro S η_star u hsob_sum hsob_le hF_err
  have hL : 0 < L := by linarith only [hR, hRL]
  have hK1_pos : (0 : ℝ) < ((K_s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K_s)
  have hrhs_nn : 0 ≤ L ^ β * S_meas / ((K_s + 1 : ℕ) : ℝ) ^ β +
      (((2 * K_s + 1 : ℕ) : ℝ) / L) ^ (3 / 2 : ℝ) * ε_s := by positivity
  rw [pi_norm_le_iff_of_nonneg hrhs_nn]
  intro j
  let g_j : LInfR3 X := effectiveSourceLInfND (k_v j) (θ_v j) η (u j)
  have hfwd_j : S.forwardMap η_star j =
      spectralProj (Y j)ᶜ (hY j).compl (contrastExtL2ND hX hR hXsub g_j) := by
    change spectralProj (Y j)ᶜ (hY j).compl (scatteredSourceOp (k_v j) (θ_v j) hX η_star (u j)) = _
    rw [contrastExtL2ND_effectiveSourceLInfND_eq_scatteredSourceOp_3D (k_v j) (θ_v j) hX hR hXsub
      η (u j)]
  have hsub_j : (stage2SensorSynthND hL Y hY K_s F_meas - S.forwardMap η_star) j =
      spectralProj (Y j)ᶜ (hY j).compl
        (fullyDiscreteSynthL2ND hL (latticeCubeND 3 K_s) (F_meas j) -
          contrastExtL2ND hX hR hXsub g_j) := by
    rw [Pi.sub_apply, stage2SensorSynthND, hfwd_j, ← map_sub]
  rw [hsub_j]
  have hproj_le : ‖spectralProj (Y j)ᶜ (hY j).compl
        (fullyDiscreteSynthL2ND hL (latticeCubeND 3 K_s) (F_meas j) -
          contrastExtL2ND hX hR hXsub g_j)‖ ≤
      ‖fullyDiscreteSynthL2ND hL (latticeCubeND 3 K_s) (F_meas j) -
        contrastExtL2ND hX hR hXsub g_j‖ :=
    norm_spectralProj_apply_le (Y j)ᶜ (hY j).compl _
  have hfou_eq : ∀ m : Fin 3 → ℤ,
      𝓕 (contrastExtND X g_j) (latticeFreqND L m) =
        𝓕 (scatteredSourceFun (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L m) := fun m =>
    fourier_contrastExtND_effectiveSourceLInfND_eq_3D (k_v j) (θ_v j) hX hR hXsub η (u j) _
  have hsum_j : Summable (fun m : Fin 3 → ℤ =>
      ‖latticeFreqND L m‖ ^ (2 * β) *
        ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X g_j) (latticeFreqND L m)‖ ^ 2) := by
    simpa only [hfou_eq] using hsob_sum j
  have hle_j : L ^ 3 * ∑' m : Fin 3 → ℤ,
      ‖latticeFreqND L m‖ ^ (2 * β) *
        ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X g_j) (latticeFreqND L m)‖ ^ 2 ≤ S_meas ^ 2 := by
    simpa only [hfou_eq] using hsob_le j
  have herr_j : ∀ m ∈ latticeCubeND 3 K_s,
      ‖F_meas j (latticeFreqND L m) - 𝓕 (contrastExtND X g_j) (latticeFreqND L m)‖ ≤ ε_s :=
    fun m hm => by simpa only [hfou_eq] using hF_err j m hm
  have hgen := norm_fullyDiscreteSynthL2ND_cube_general_sub_le hX hR hXsub hRL g_j
    hβ hSm hε hsum_j hle_j K_s (F_meas j) herr_j
  have hcast : ((3 : ℕ) : ℝ) / 2 = (3 / 2 : ℝ) := by norm_num
  rw [hcast] at hgen
  exact hproj_le.trans hgen

/-- Regularity-blind dyadic horizon for Stage-2 Lepskii sensor synthesis (`ZERO β`, `S_meas`). -/
def stage2SensorHorizonND (ε_s : ℝ) : ℕ :=
  Nat.log 2 (Nat.ceil (1 / |ε_s|) + 1) + 1

/-- Regularity-blind dyadic Stage-2 sensor variance bound (`ZERO β`, `ZERO S_meas`). -/
def stage2SensorNoiseBoundND (d : ℕ) (L ε_s : ℝ) (j : ℕ) : ℝ :=
  (2 / L) ^ ((d : ℝ) / 2) * |ε_s| * ((2 : ℝ) ^ j) ^ ((d : ℝ) / 2)

theorem stage2SensorNoiseBoundND_nonneg (d : ℕ) {L : ℝ} (hL : 0 < L) (ε_s : ℝ) (j : ℕ) :
    0 ≤ stage2SensorNoiseBoundND d L ε_s j := by
  unfold stage2SensorNoiseBoundND
  positivity

theorem stage2SensorNoiseBoundND_mono (d : ℕ) {L : ℝ} (hL : 0 < L) (ε_s : ℝ)
    {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    stage2SensorNoiseBoundND d L ε_s j₁ ≤ stage2SensorNoiseBoundND d L ε_s j₂ := by
  unfold stage2SensorNoiseBoundND
  have hpow : (2 : ℝ) ^ j₁ ≤ (2 : ℝ) ^ j₂ := pow_le_pow_right₀ (by norm_num) h
  have hrpow : ((2 : ℝ) ^ j₁) ^ ((d : ℝ) / 2) ≤ ((2 : ℝ) ^ j₂) ^ ((d : ℝ) / 2) :=
    Real.rpow_le_rpow (by positivity) hpow (by positivity)
  exact mul_le_mul_of_nonneg_left hrpow (by positivity)

/-- **Regularity-Blind Stage-2 Lepskii Sensor Resolution Index (`ZERO β`, `ZERO S_meas`!).** -/
def stage2SensorLepskiiIndexND {d : ℕ} {ι : Type*} [Fintype ι] {L : ℝ} (hL : 0 < L)
    (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (ε_s : ℝ) (F_meas : ι → Rd d → ℂ) : ℕ :=
  lepskiiSelectIndex
    (fun j => stage2SensorSynthND hL Y hY (adaptiveLatticeOrder j) F_meas)
    (stage2SensorNoiseBoundND d L ε_s)
    (stage2SensorHorizonND ε_s)
    (stage2SensorNoiseBoundND_nonneg d hL ε_s (stage2SensorHorizonND ε_s))

/-- **100% REGULARITY-BLIND STAGE-2 LEPSKII DISCRETE SENSOR SYNTHESIZER (`ZERO β`, `ZERO S_meas`,
`ZERO` Integrals, `ZERO` Measurability on `F_meas`!):**
selects the optimal frequency-array resolution `K_{ĵ} = 2^{ĵ} - 1` purely from pairwise `L²`
discrepancies of `F_meas`! -/
def stage2LepskiiSensorSynthND {d : ℕ} {ι : Type*} [Fintype ι] {L : ℝ} (hL : 0 < L)
    (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (ε_s : ℝ) (F_meas : ι → Rd d → ℂ) : ι → L2R d :=
  stage2SensorSynthND hL Y hY
    (adaptiveLatticeOrder (stage2SensorLepskiiIndexND hL Y hY ε_s F_meas)) F_meas

/-- Unknown-`(β, S_meas)` oracle balance ratio (analysis ONLY, NEVER in the algorithm!). -/
def stage2BalanceRatioND (d : ℕ) (L β S_meas : ℝ) : ℝ :=
  (L ^ (β + (d : ℝ) / 2) * (S_meas + 1) / (2 : ℝ) ^ ((d : ℝ) / 2)) ^ (2 / (2 * β + (d : ℝ)))

/-- Unknown-`(β, S_meas)` asymptotic noise threshold `ε_thresh > 0` for regularity-blind Stage-2
minimax optimality (analysis ONLY, NEVER in the algorithm!). -/
def stage2LepskiiThresholdND (d : ℕ) (L β S_meas : ℝ) : ℝ :=
  let A_bal := stage2BalanceRatioND d L β S_meas
  let p := 2 / (2 * β + (d : ℝ))
  let s_min := max (max 1 (A_bal ^ (-(1 / p)))) ((4 * A_bal) ^ (1 / (1 - p)))
  s_min⁻¹

theorem stage2LepskiiThresholdND_pos (d : ℕ) (L β S_meas : ℝ) :
    0 < stage2LepskiiThresholdND d L β S_meas := by
  unfold stage2LepskiiThresholdND
  dsimp only
  exact inv_pos.mpr (lt_of_lt_of_le one_pos ((le_max_left _ _).trans (le_max_left _ _)))

/-- Explicit minimax-optimal polynomial constant achieved automatically by
`stage2LepskiiSensorSynthND` for unknown `(β, S_meas)`. -/
def stage2LepskiiConstND (d : ℕ) (L β S_meas : ℝ) : ℝ :=
  6 * (8 / L) ^ ((d : ℝ) / 2) * (stage2BalanceRatioND d L β S_meas) ^ ((d : ℝ) / 2)

theorem stage2LepskiiConstND_nonneg {d : ℕ} {L β S_meas : ℝ} (hL : 0 < L) (hSm : 0 ≤ S_meas) :
    0 ≤ stage2LepskiiConstND d L β S_meas := by
  unfold stage2LepskiiConstND stage2BalanceRatioND
  positivity

/-- Abstract dyadic Lepskii oracle rate for Stage-2 discrete frequency-array synthesis (shared by
both all-dimension `multiAngleRieszNDSystem` and literal 3D `multiAngleHelmholtz3DSystem`). -/
private theorem stage2Lepskii_abstract_oracle_rate {d : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (hd : 3 ≤ d) {L β S_meas ε_s : ℝ} (hL : 0 < L) (hβ : 0 < β) (hSm : 0 ≤ S_meas)
    (hε_pos : 0 < ε_s) (hε_le : ε_s ≤ stage2LepskiiThresholdND d L β S_meas)
    {u : ℕ → E} {target : E}
    (herr : ∀ j : ℕ, j ≤ stage2SensorHorizonND ε_s →
      ‖u j - target‖ ≤ L ^ β * S_meas / ((adaptiveLatticeOrder j + 1 : ℕ) : ℝ) ^ β +
        (((2 * adaptiveLatticeOrder j + 1 : ℕ) : ℝ) / L) ^ ((d : ℝ) / 2) * ε_s) :
    ‖u (lepskiiSelectIndex u (stage2SensorNoiseBoundND d L ε_s) (stage2SensorHorizonND ε_s)
          (stage2SensorNoiseBoundND_nonneg d hL ε_s (stage2SensorHorizonND ε_s))) - target‖ ≤
      stage2LepskiiConstND d L β S_meas * ε_s ^ (2 * β / (2 * β + (d : ℝ))) := by
  let s : ℝ := 1 / ε_s
  have hs_pos : 0 < s := div_pos one_pos hε_pos
  have habs_ε : |ε_s| = ε_s := abs_of_pos hε_pos
  let den : ℝ := 2 * β + (d : ℝ)
  have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hden_pos : 0 < den := by dsimp only [den]; linarith only [hβ, hd_ge3]
  let p : ℝ := 2 / den
  have hp_pos : 0 < p := div_pos (by norm_num) hden_pos
  have h1mp_pos : 0 < 1 - p := by
    dsimp only [p, den]
    rw [sub_pos, div_lt_one hden_pos]
    linarith only [hβ, hd_ge3]
  let A_bal : ℝ := stage2BalanceRatioND d L β S_meas
  have hA_pos : 0 < A_bal := by
    dsimp only [A_bal, stage2BalanceRatioND]
    exact Real.rpow_pos_of_pos (by positivity) _
  let s_min : ℝ := max (max 1 (A_bal ^ (-(1 / p)))) ((4 * A_bal) ^ (1 / (1 - p)))
  have hs_min_ge1 : 1 ≤ s_min := (le_max_left _ _).trans (le_max_left _ _)
  have hs_min_pos : 0 < s_min := lt_of_lt_of_le one_pos hs_min_ge1
  have hs_ge : s_min ≤ s := by
    have hinv : ε_s ≤ s_min⁻¹ := hε_le
    dsimp only [s]
    rw [one_div]
    exact (le_inv_comm₀ hs_min_pos hε_pos).mpr hinv
  let r_star : ℝ := A_bal * s ^ p
  have hr_ge1 : 1 ≤ r_star := by
    have hs1 : A_bal ^ (-(1 / p)) ≤ s :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hs_ge
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hA_pos.le _) hs1 hp_pos.le
    rw [← Real.rpow_mul hA_pos.le] at hpow
    have hexp : -(1 / p) * p = -1 := by field_simp [hp_pos.ne']
    rw [hexp, Real.rpow_neg_one] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow hA_pos.le
    rwa [mul_inv_cancel₀ hA_pos.ne'] at hmul
  have hr_pos : 0 < r_star := lt_of_lt_of_le one_pos hr_ge1
  let j_star : ℕ := Nat.log 2 (Nat.ceil r_star) + 1
  have hceil_pos : 0 < Nat.ceil r_star := Nat.ceil_pos.mpr hr_pos
  have hr_lt_pow : r_star < (2 : ℝ) ^ j_star := by
    have h1 : r_star ≤ (Nat.ceil r_star : ℝ) := Nat.le_ceil r_star
    have h2 : Nat.ceil r_star < 2 ^ j_star :=
      Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Nat.ceil r_star)
    have h2' : (Nat.ceil r_star : ℝ) < (2 : ℝ) ^ j_star := by exact_mod_cast h2
    exact lt_of_le_of_lt h1 h2'
  have hpow_le_4r : (2 : ℝ) ^ j_star ≤ 4 * r_star := by
    have h1 : 2 ^ Nat.log 2 (Nat.ceil r_star) ≤ Nat.ceil r_star :=
      Nat.pow_log_le_self 2 hceil_pos.ne'
    have h1' : (2 : ℝ) ^ Nat.log 2 (Nat.ceil r_star) ≤ (Nat.ceil r_star : ℝ) := by exact_mod_cast h1
    have h2 : (Nat.ceil r_star : ℝ) < r_star + 1 := Nat.ceil_lt_add_one hr_pos.le
    have hpow_eq : (2 : ℝ) ^ j_star = 2 * (2 : ℝ) ^ Nat.log 2 (Nat.ceil r_star) := by
      dsimp only [j_star]; rw [pow_succ]; ring
    linarith only [h1', h2, hpow_eq, hr_ge1]
  have hj_le_J : j_star ≤ stage2SensorHorizonND ε_s := by
    have hs2 : (4 * A_bal) ^ (1 / (1 - p)) ≤ s := (le_max_right _ _).trans hs_ge
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity : 0 ≤ 4 * A_bal) _)
      hs2 h1mp_pos.le
    rw [← Real.rpow_mul (by positivity : 0 ≤ 4 * A_bal), one_div_mul_cancel h1mp_pos.ne',
      Real.rpow_one] at hpow
    have hs_split : s ^ (1 - p) * s ^ p = s := by rw [← Real.rpow_add hs_pos]; norm_num
    have h4r_le : 4 * r_star ≤ s := by
      have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hs_pos.le p)
      rw [hs_split] at hmul
      have hrew : 4 * A_bal * s ^ p = 4 * r_star := by dsimp only [r_star]; ring
      rwa [hrew] at hmul
    have hr_le_s : r_star ≤ 1 / |ε_s| := by
      rw [habs_ε]
      change r_star ≤ s
      linarith only [h4r_le, hr_pos]
    have hceil_le : Nat.ceil r_star ≤ Nat.ceil (1 / |ε_s|) + 1 :=
      (Nat.ceil_mono hr_le_s).trans (Nat.le_succ _)
    unfold stage2SensorHorizonND
    exact Nat.succ_le_succ (Nat.log_mono_right hceil_le)
  -- Per-level decomposition into monotone bias `b` + monotone variance `σ`.
  have herr_std : ∀ j : ℕ, j ≤ stage2SensorHorizonND ε_s →
      ‖u j - target‖ ≤ L ^ β * S_meas / ((2 : ℝ) ^ j) ^ β +
        stage2SensorNoiseBoundND d L ε_s j := fun j hj => by
    have h1 := herr j hj
    have hK1_eq : ((adaptiveLatticeOrder j + 1 : ℕ) : ℝ) = (2 : ℝ) ^ j := by
      rw [adaptiveLatticeOrder_add_one]; push_cast; rfl
    have h2K_le : ((2 * adaptiveLatticeOrder j + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ j := by
      have h := two_mul_adaptiveLatticeOrder_add_one_le j
      exact_mod_cast h
    have hdiv_le : ((2 * adaptiveLatticeOrder j + 1 : ℕ) : ℝ) / L ≤ (2 / L) * (2 : ℝ) ^ j := by
      have h := div_le_div_of_nonneg_right h2K_le hL.le
      have hrew : 2 * (2 : ℝ) ^ j / L = (2 / L) * (2 : ℝ) ^ j := by ring
      rwa [hrew] at h
    have hrpow_le : (((2 * adaptiveLatticeOrder j + 1 : ℕ) : ℝ) / L) ^ ((d : ℝ) / 2) ≤
        (2 / L) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ j) ^ ((d : ℝ) / 2) := by
      calc (((2 * adaptiveLatticeOrder j + 1 : ℕ) : ℝ) / L) ^ ((d : ℝ) / 2)
          ≤ ((2 / L) * (2 : ℝ) ^ j) ^ ((d : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hdiv_le (by positivity)
        _ = (2 / L) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ j) ^ ((d : ℝ) / 2) :=
            Real.mul_rpow (by positivity) (by positivity)
    have hsig_le : (((2 * adaptiveLatticeOrder j + 1 : ℕ) : ℝ) / L) ^ ((d : ℝ) / 2) * ε_s ≤
        stage2SensorNoiseBoundND d L ε_s j := by
      unfold stage2SensorNoiseBoundND
      rw [habs_ε]
      calc (((2 * adaptiveLatticeOrder j + 1 : ℕ) : ℝ) / L) ^ ((d : ℝ) / 2) * ε_s
          ≤ ((2 / L) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ j) ^ ((d : ℝ) / 2)) * ε_s :=
            mul_le_mul_of_nonneg_right hrpow_le hε_pos.le
        _ = (2 / L) ^ ((d : ℝ) / 2) * ε_s * ((2 : ℝ) ^ j) ^ ((d : ℝ) / 2) := by ring
    rw [hK1_eq] at h1
    linarith only [h1, hsig_le]
  -- Oracle balance `b(j_*) ≤ σ(j_*)`.
  have hbal : L ^ β * S_meas / ((2 : ℝ) ^ j_star) ^ β ≤
      stage2SensorNoiseBoundND d L ε_s j_star := by
    have hr_pow : r_star ^ (β + (d : ℝ) / 2) =
        L ^ (β + (d : ℝ) / 2) * (S_meas + 1) / (2 : ℝ) ^ ((d : ℝ) / 2) * s := by
      dsimp only [r_star]
      rw [Real.mul_rpow hA_pos.le (Real.rpow_nonneg hs_pos.le p), ← Real.rpow_mul hs_pos.le]
      have hpmul : p * (β + (d : ℝ) / 2) = 1 := by dsimp only [p, den]; field_simp [hden_pos.ne']
      rw [hpmul, Real.rpow_one]
      dsimp only [A_bal, stage2BalanceRatioND]
      rw [← Real.rpow_mul (by positivity)]
      have hpmul' : 2 / (2 * β + (d : ℝ)) * (β + (d : ℝ) / 2) = 1 := by
        field_simp [hden_pos.ne']
      rw [hpmul', Real.rpow_one]
    have h2pow_ge : L ^ (β + (d : ℝ) / 2) * S_meas / (2 : ℝ) ^ ((d : ℝ) / 2) * s ≤
        ((2 : ℝ) ^ j_star) ^ (β + (d : ℝ) / 2) := by
      have hle1 : L ^ (β + (d : ℝ) / 2) * S_meas / (2 : ℝ) ^ ((d : ℝ) / 2) * s ≤
          L ^ (β + (d : ℝ) / 2) * (S_meas + 1) / (2 : ℝ) ^ ((d : ℝ) / 2) * s := by
        gcongr; linarith only
      have hle2 : r_star ^ (β + (d : ℝ) / 2) ≤ ((2 : ℝ) ^ j_star) ^ (β + (d : ℝ) / 2) :=
        Real.rpow_le_rpow hr_pos.le hr_lt_pow.le (by positivity)
      exact hle1.trans (hr_pow ▸ hle2)
    have hsplit_2 : ((2 : ℝ) ^ j_star) ^ (β + (d : ℝ) / 2) =
        ((2 : ℝ) ^ j_star) ^ β * ((2 : ℝ) ^ j_star) ^ ((d : ℝ) / 2) :=
      Real.rpow_add (by positivity) β ((d : ℝ) / 2)
    have hsplit_L : L ^ (β + (d : ℝ) / 2) = L ^ β * L ^ ((d : ℝ) / 2) :=
      Real.rpow_add hL β ((d : ℝ) / 2)
    rw [hsplit_2, hsplit_L] at h2pow_ge
    have h2L : (2 / L) ^ ((d : ℝ) / 2) = (2 : ℝ) ^ ((d : ℝ) / 2) / L ^ ((d : ℝ) / 2) :=
      Real.div_rpow (by norm_num) hL.le _
    unfold stage2SensorNoiseBoundND
    rw [habs_ε, h2L]
    have h2j_β : 0 < ((2 : ℝ) ^ j_star) ^ β := Real.rpow_pos_of_pos (by positivity) β
    have hLd2 : 0 < L ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hL _
    have h2d2 : 0 < (2 : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    rw [div_le_iff₀ h2j_β]
    have hmul := mul_le_mul_of_nonneg_left h2pow_ge
      (div_nonneg (mul_nonneg h2d2.le hε_pos.le) hLd2.le)
    have hs_eq : s = ε_s⁻¹ := one_div ε_s
    have hlhs_eq : (2 : ℝ) ^ ((d : ℝ) / 2) * ε_s / L ^ ((d : ℝ) / 2) *
        (L ^ β * L ^ ((d : ℝ) / 2) * S_meas / (2 : ℝ) ^ ((d : ℝ) / 2) * s) = L ^ β * S_meas := by
      rw [hs_eq]
      field_simp [h2d2.ne', hLd2.ne', hε_pos.ne']
    have hrhs_eq : (2 : ℝ) ^ ((d : ℝ) / 2) * ε_s / L ^ ((d : ℝ) / 2) *
        (((2 : ℝ) ^ j_star) ^ β * ((2 : ℝ) ^ j_star) ^ ((d : ℝ) / 2)) =
        (2 : ℝ) ^ ((d : ℝ) / 2) / L ^ ((d : ℝ) / 2) * ε_s *
          ((2 : ℝ) ^ j_star) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ j_star) ^ β := by
      field_simp [h2d2.ne', hLd2.ne']
    rw [hlhs_eq, hrhs_eq] at hmul
    exact hmul
  have hb_mono : ∀ ⦃j m : ℕ⦄, j ≤ m → m ≤ stage2SensorHorizonND ε_s →
      L ^ β * S_meas / ((2 : ℝ) ^ m) ^ β ≤ L ^ β * S_meas / ((2 : ℝ) ^ j) ^ β :=
    fun j m hjm _ =>
      div_le_div_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hL.le β) hSm)
        (Real.rpow_pos_of_pos (by positivity) β)
        (Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ (by norm_num) hjm) hβ.le)
  have hlep := (lepskii_oracle_bound
    (stage2SensorNoiseBoundND_nonneg d hL ε_s (stage2SensorHorizonND ε_s))
    (fun _ _ h _ => stage2SensorNoiseBoundND_mono d hL ε_s h)
    hb_mono herr_std hj_le_J hbal).2
  -- Bound `6 · σ(j_*) ≤ C_s · ε_s^{2β / (2β + d)}`.
  have h6sig : 6 * stage2SensorNoiseBoundND d L ε_s j_star ≤
      stage2LepskiiConstND d L β S_meas * ε_s ^ (2 * β / (2 * β + (d : ℝ))) := by
    unfold stage2SensorNoiseBoundND stage2LepskiiConstND
    rw [habs_ε]
    have hpow4 : ((2 : ℝ) ^ j_star) ^ ((d : ℝ) / 2) ≤
        (4 : ℝ) ^ ((d : ℝ) / 2) * A_bal ^ ((d : ℝ) / 2) * s ^ (p * ((d : ℝ) / 2)) := by
      calc ((2 : ℝ) ^ j_star) ^ ((d : ℝ) / 2)
          ≤ (4 * r_star) ^ ((d : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) hpow_le_4r (by positivity)
        _ = (4 : ℝ) ^ ((d : ℝ) / 2) * r_star ^ ((d : ℝ) / 2) :=
            Real.mul_rpow (by norm_num) hr_pos.le
        _ = (4 : ℝ) ^ ((d : ℝ) / 2) * (A_bal ^ ((d : ℝ) / 2) * (s ^ p) ^ ((d : ℝ) / 2)) := by
            dsimp only [r_star]
            rw [Real.mul_rpow hA_pos.le (Real.rpow_nonneg hs_pos.le p)]
        _ = (4 : ℝ) ^ ((d : ℝ) / 2) * A_bal ^ ((d : ℝ) / 2) * s ^ (p * ((d : ℝ) / 2)) := by
            rw [← Real.rpow_mul hs_pos.le]; ring
    have h24 : (2 / L) ^ ((d : ℝ) / 2) * (4 : ℝ) ^ ((d : ℝ) / 2) = (8 / L) ^ ((d : ℝ) / 2) := by
      rw [← Real.mul_rpow (by positivity) (by norm_num)]
      congr 1; ring
    have hε_pow : ε_s * s ^ (p * ((d : ℝ) / 2)) = ε_s ^ (2 * β / (2 * β + (d : ℝ))) := by
      have hs_inv : s ^ (p * ((d : ℝ) / 2)) = ε_s ^ (-(p * ((d : ℝ) / 2))) := by
        dsimp only [s]
        rw [one_div, Real.inv_rpow hε_pos.le, ← Real.rpow_neg hε_pos.le]
      rw [hs_inv]
      conv_lhs => arg 1; rw [← Real.rpow_one ε_s]
      rw [← Real.rpow_add hε_pos]
      congr 1
      dsimp only [p, den]
      field_simp [hden_pos.ne']
      ring
    calc 6 * ((2 / L) ^ ((d : ℝ) / 2) * ε_s * ((2 : ℝ) ^ j_star) ^ ((d : ℝ) / 2))
        ≤ 6 * ((2 / L) ^ ((d : ℝ) / 2) * ε_s *
            ((4 : ℝ) ^ ((d : ℝ) / 2) * A_bal ^ ((d : ℝ) / 2) * s ^ (p * ((d : ℝ) / 2)))) := by
          gcongr
      _ = 6 * ((2 / L) ^ ((d : ℝ) / 2) * (4 : ℝ) ^ ((d : ℝ) / 2)) *
            A_bal ^ ((d : ℝ) / 2) * (ε_s * s ^ (p * ((d : ℝ) / 2))) := by ring
      _ = 6 * (8 / L) ^ ((d : ℝ) / 2) * A_bal ^ ((d : ℝ) / 2) *
            ε_s ^ (2 * β / (2 * β + (d : ℝ))) := by rw [h24, hε_pow]
  exact hlep.trans h6sig

/-- **REGULARITY-BLIND STAGE-2 LEPSKII ORACLE RATE (`∀ d ≥ 3`, ZERO `β`, ZERO `S_meas`!):**
ONE SINGLE data-driven Stage-2 sensor synthesizer `stage2LepskiiSensorSynthND` simultaneously
achieves the exact minimax-optimal polynomial rate `C_s(d, L, β, S_meas) · ε_s^{2β/(2β+d)}`
for EVERY unknown `β > 0` and `S_meas ≥ 0` on `multiAngleRieszNDSystem`! -/
theorem stage2LepskiiSensorSynthND_oracle_rate_ND {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {L : ℝ} (hRL : 2 * R < L)
    (η : LInfRd d X) {β S_meas ε_s : ℝ} (hβ : 0 < β) (hSm : 0 ≤ S_meas)
    (hε_pos : 0 < ε_s) (hε_le : ε_s ≤ stage2LepskiiThresholdND d L β S_meas)
    (F_meas : ι → Rd d → ℂ) :
    let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
    let η_star := lInfToSupportedL2ND hX hR hXsub η
    let u := S.totalField η_star
    (∀ j : ι, Summable (fun m : Fin d → ℤ =>
      ‖latticeFreqND L m‖ ^ (2 * β) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ *
          𝓕 (scatteredSourceFunND (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L m)‖ ^ 2)) →
    (∀ j : ι, L ^ d * ∑' m : Fin d → ℤ,
      ‖latticeFreqND L m‖ ^ (2 * β) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ *
          𝓕 (scatteredSourceFunND (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L m)‖ ^ 2 ≤
      S_meas ^ 2) →
    (∀ j : ι, ∀ m ∈ latticeCubeND d (adaptiveLatticeOrder (stage2SensorHorizonND ε_s)),
      ‖F_meas j (latticeFreqND L m) -
        𝓕 (scatteredSourceFunND (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L m)‖ ≤ ε_s) →
    ‖stage2LepskiiSensorSynthND (by linarith only [hR, hRL] : 0 < L) Y hY ε_s F_meas -
        S.forwardMap η_star‖ ≤
      stage2LepskiiConstND d L β S_meas * ε_s ^ (2 * β / (2 * β + (d : ℝ))) := by
  intro S η_star u hsob_sum hsob_le hF_err
  have hL : 0 < L := by linarith only [hR, hRL]
  dsimp only [stage2LepskiiSensorSynthND, stage2SensorLepskiiIndexND]
  refine stage2Lepskii_abstract_oracle_rate
    (u := fun j => stage2SensorSynthND hL Y hY (adaptiveLatticeOrder j) F_meas)
    (target := S.forwardMap η_star) hd hL hβ hSm hε_pos hε_le fun j hj => ?_
  have hsub : latticeCubeND d (adaptiveLatticeOrder j) ⊆
      latticeCubeND d (adaptiveLatticeOrder (stage2SensorHorizonND ε_s)) :=
    latticeCubeND_subset_of_le (adaptiveLatticeOrder_mono hj)
  exact norm_stage2SensorSynthND_sub_forwardMap_ND_le (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX
    Y hY hXsub hRL η hβ hSm hε_pos.le (adaptiveLatticeOrder j) F_meas hsob_sum hsob_le
    (fun v m hm => hF_err v m (hsub hm))

/-- **REGULARITY-BLIND STAGE-2 LEPSKII ORACLE RATE ON LITERAL 3D OUTGOING HELMHOLTZ
(`ZERO β`, `ZERO S_meas`!):**
achieves `C_s(3, L, β, S_meas) · ε_s^{2β/(2β+3)}` simultaneously for EVERY unknown `(β, S_meas)`
directly on `multiAngleHelmholtz3DSystem`! -/
theorem stage2LepskiiSensorSynthND_oracle_rate_3D {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L)
    (η : LInfR3 X) {β S_meas ε_s : ℝ} (hβ : 0 < β) (hSm : 0 ≤ S_meas)
    (hε_pos : 0 < ε_s) (hε_le : ε_s ≤ stage2LepskiiThresholdND 3 L β S_meas)
    (F_meas : ι → R3 → ℂ) :
    let S := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
    let η_star := lInfToSupportedL2ND hX hR hXsub η
    let u := S.totalField η_star
    (∀ j : ι, Summable (fun m : Fin 3 → ℤ =>
      ‖latticeFreqND L m‖ ^ (2 * β) *
        ‖((L ^ 3 : ℝ) : ℂ)⁻¹ *
          𝓕 (scatteredSourceFun (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L m)‖ ^ 2)) →
    (∀ j : ι, L ^ 3 * ∑' m : Fin 3 → ℤ,
      ‖latticeFreqND L m‖ ^ (2 * β) *
        ‖((L ^ 3 : ℝ) : ℂ)⁻¹ *
          𝓕 (scatteredSourceFun (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L m)‖ ^ 2 ≤
      S_meas ^ 2) →
    (∀ j : ι, ∀ m ∈ latticeCubeND 3 (adaptiveLatticeOrder (stage2SensorHorizonND ε_s)),
      ‖F_meas j (latticeFreqND L m) -
        𝓕 (scatteredSourceFun (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L m)‖ ≤ ε_s) →
    ‖stage2LepskiiSensorSynthND (by linarith only [hR, hRL] : 0 < L) Y hY ε_s F_meas -
        S.forwardMap η_star‖ ≤
      stage2LepskiiConstND 3 L β S_meas * ε_s ^ (2 * β / (2 * β + (3 : ℝ))) := by
  intro S η_star u hsob_sum hsob_le hF_err
  have hL : 0 < L := by linarith only [hR, hRL]
  dsimp only [stage2LepskiiSensorSynthND, stage2SensorLepskiiIndexND]
  refine stage2Lepskii_abstract_oracle_rate
    (u := fun j => stage2SensorSynthND hL Y hY (adaptiveLatticeOrder j) F_meas)
    (target := S.forwardMap η_star) (le_refl 3) hL hβ hSm hε_pos hε_le fun j hj => ?_
  have hsub : latticeCubeND 3 (adaptiveLatticeOrder j) ⊆
      latticeCubeND 3 (adaptiveLatticeOrder (stage2SensorHorizonND ε_s)) :=
    latticeCubeND_subset_of_le (adaptiveLatticeOrder_mono hj)
  have h3 := norm_stage2SensorSynthND_sub_forwardMap_3D_le k_v θ_v hX Y hY hR hXsub hRL η hβ hSm
    hε_pos.le (adaptiveLatticeOrder j) F_meas hsob_sum hsob_le (fun v m hm => hF_err v m (hsub hm))
  have hcast : ((3 : ℕ) : ℝ) / 2 = (3 / 2 : ℝ) := by norm_num
  rwa [hcast]

/-- Automatic zero-noise convergence of the regularity-blind Stage-2 Lepskii sensor rate as
`ε_s → 0⁺`. -/
theorem stage2LepskiiSensorRate_tendsto_zero {d : ℕ} (hd : 3 ≤ d) {L β S_meas : ℝ}
    (hβ : 0 < β) :
    Tendsto (fun ε_s : ℝ =>
        stage2LepskiiConstND d L β S_meas * ε_s ^ (2 * β / (2 * β + (d : ℝ))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hexp_pos : 0 < 2 * β / (2 * β + (d : ℝ)) := by positivity
  have hpow : Tendsto (fun ε_s : ℝ => ε_s ^ (2 * β / (2 * β + (d : ℝ)))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont := (Real.continuous_rpow_const hexp_pos.le).tendsto 0
    rw [Real.zero_rpow hexp_pos.ne'] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds
  simpa only [mul_zero] using hpow.const_mul (stage2LepskiiConstND d L β S_meas)

end Stage2DiscreteSensorSynthesizer

/-!
## Section 3: 100% Finite-Array-In → Finite-Dim-Out, Triple-Adaptive Oracle-Free Solver
-/

section FiniteArrayOracleFreeEndToEnd

/-- **100% Finite-Array-In → Finite-Dim-Out, 100% Oracle-Free Reconstructor (`∀ d ≥ 3`):**
reads ONLY raw finite complex tables `(A_noisy, F_meas)` — ZERO continuous function inputs,
ZERO continuous integrals, ZERO measurability, ZERO `Ring.inverse`, ZERO `(α, S_H, ρ₀)`! -/
def finiteArrayOracleFreeReconND {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    {k L M_η φ₁ φ₂ θ₁ θ₂ : ℝ} (hk : k ≠ 0) (hL : 0 < L)
    (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) (hM_η : 0 ≤ M_η)
    (R_b κ M_D_bound δ δ_gn : ℝ) (K_s N_mat : ℕ)
    (A_noisy : Rd d → ℝ → ℝ → ℂ) (F_meas : ι → Rd d → ℂ) : SupportedL2 X hX :=
  oracleFreePatchTwoStageReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub hT hk hL hφ hθ hM_η
    R_b κ M_D_bound δ δ_gn N_mat A_noisy (stage2SensorSynthND hL Y hY K_s F_meas)

/-- **END-TO-END 100% FINITE-ARRAY, 100% ORACLE-FREE LIMITED-APERTURE SOLVER (`∀ d ≥ 3`):**
BOTH Stage 1 (`A_noisy` strictly inside `[φ₁, φ₂] × [θ₁, θ₂]`) AND Stage 2 (`F_meas` on
`latticeCubeND d K_s`) take ONLY finite complex lookup tables — ZERO continuous function inputs,
ZERO continuous integrals, ZERO measurability on data, ZERO `Ring.inverse`, ZERO `(α, S_H, ρ₀)`! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem finiteArray_oracleFree_patchMorozov_ND {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {φ₁ φ₂ θ₁ θ₂ M_η : ℝ} (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) (hM_η : 0 ≤ M_η) :
    let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
    let κ := Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹
    let M_D := 4 * ‖S.M‖ * ‖S.u₀‖
    let hL : 0 < L := by linarith only [hR, hRL]
    ∃ R_b : ℝ, 0 < R_b ∧
      ∀ {α S_H : ℝ}, 0 < α → 0 ≤ S_H →
        0 < patchAdaptiveTwoStageWarmStartThresholdND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b ∧
        ∀ (η : LInfRd d X), ‖η‖ ≤ M_η →
          ‖lInfToSupportedL2ND hX hR hXsub η‖ ≤ R_b / 2 →
          Summable (fun m : Fin d → ℤ =>
            ‖latticeFreqND L m‖ ^ (2 * α) *
              ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) →
          (L ^ d * ∑' m : Fin d → ℤ,
            ‖latticeFreqND L m‖ ^ (2 * α) *
              ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤ S_H ^ 2) →
          ∀ {δ : ℝ}, 0 < δ →
            δ ≤ patchAdaptiveTwoStageWarmStartThresholdND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b →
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
                    (cgoWavefieldL2ND hd hX hR hXsub ((2 * Real.pi) • latticeFreqND L m) k η hs
                      hRL)
                    (sphereRealPointND hd (cgoFrameND hd ((2 * Real.pi) • latticeFreqND L m))
                      (chebRealNode φ₁ φ₂ (patchGrid1ND R k φ₁ φ₂ θ₁ θ₂ δ) j)
                      (chebRealNode θ₁ θ₂ (patchGrid2ND R k φ₁ φ₂ θ₁ θ₂ δ) ℓ))‖ ≤ δ) →
          ∀ {β S_meas ε_s δ_gn : ℝ} (K_s N_mat : ℕ),
            0 < β → 0 ≤ S_meas → 0 ≤ ε_s → 0 < δ_gn → 1 ≤ N_mat →
            L ^ β * S_meas / ((K_s + 1 : ℕ) : ℝ) ^ β +
                (((2 * K_s + 1 : ℕ) : ℝ) / L) ^ ((d : ℝ) / 2) * ε_s ≤ δ_gn →
            10 * κ * δ_gn ≤ R_b / 2 →
            let η_star := lInfToSupportedL2ND hX hR hXsub η
            let u := S.totalField η_star
            (∀ j : ι, Summable (fun m : Fin d → ℤ =>
              ‖latticeFreqND L m‖ ^ (2 * β) *
                ‖((L ^ d : ℝ) : ℂ)⁻¹ *
                  𝓕 (scatteredSourceFunND (k_v j) (θ_v j) η_star (u j))
                    (latticeFreqND L m)‖ ^ 2)) →
            (∀ j : ι, L ^ d * ∑' m : Fin d → ℤ,
              ‖latticeFreqND L m‖ ^ (2 * β) *
                ‖((L ^ d : ℝ) : ℂ)⁻¹ *
                  𝓕 (scatteredSourceFunND (k_v j) (θ_v j) η_star (u j))
                    (latticeFreqND L m)‖ ^ 2 ≤ S_meas ^ 2) →
            ∀ (F_meas : ι → Rd d → ℂ),
              (∀ j : ι, ∀ m ∈ latticeCubeND d K_s,
                ‖F_meas j (latticeFreqND L m) -
                  𝓕 (scatteredSourceFunND (k_v j) (θ_v j) η_star (u j))
                    (latticeFreqND L m)‖ ≤ ε_s) →
              let K_base := patchAdaptiveMaxLatticeOrderND d R k L φ₁ φ₂ θ₁ θ₂ δ
              let K_bal := patchAdaptiveGalerkinNoiseBalancedOrderND d R k L α S_H φ₁ φ₂ θ₁ θ₂
                κ M_D δ δ_gn
              let ρ₀ := patchAdaptiveReconLogConstND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
                (Real.log (1 / δ)) ^ (-(2 * α / (5 * (2 * α + (d : ℝ)))))
              let t_stop := oracleFreePatchStopIndexND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
                (hnorm.trans_lt hα1) hk hL hφ hθ hM_η R_b κ M_D δ δ_gn N_mat A_noisy
                (stage2SensorSynthND hL Y hY K_s F_meas)
              let recon_stop := finiteArrayOracleFreeReconND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
                (hnorm.trans_lt hα1) hk hL hφ hθ hM_η R_b κ M_D δ δ_gn K_s N_mat A_noisy F_meas
              t_stop ≤ max (Nat.log 2 (K_bal + 1) + 1)
                  (Nat.ceil (Real.log (ρ₀ / (2 * κ * δ_gn)) / Real.log 2)) ∧
                (Module.finrank ℂ
                    (galerkinLatticeSubspaceND hX hL (stage2TowerOrder K_base t_stop)) ≤
                    (2 * stage2TowerOrder K_base t_stop + 1) ^ d ∧
                  recon_stop ∈
                    galerkinLatticeSubspaceND hX hL (stage2TowerOrder K_base t_stop)) ∧
                ‖recon_stop - η_star‖ ≤ 4 * κ * (1 + 5 * κ * M_D) * δ_gn := by
  intro S κ M_D hL
  obtain ⟨R_b, hRb_pos, hmain⟩ :=
    oracleFree_patchTwoStage_morozov_ND hd k_v θ_v hαr0 hαrd hR hX Y hY
      hXsub hnorm hα1 hk hRL hφ hθ hM_η
  refine ⟨R_b, hRb_pos, fun {α S_H} hα hSH => ?_⟩
  obtain ⟨hth_pos, hα_main⟩ := hmain hα hSH
  refine ⟨hth_pos, fun η hη hη_half hsob_sum hsob_le δ hδ_pos hδ_le A_noisy hnoise => ?_⟩
  intro β S_meas ε_s δ_gn K_s N_mat hβ hSm hε hδ_gn hN_mat hδ_bound h10κ η_star u
    hs2_sum hs2_le F_meas hF_err K_base K_bal ρ₀ t_stop recon_stop
  have hgn_noise : ‖stage2SensorSynthND hL Y hY K_s F_meas - S.forwardMap η_star‖ ≤ δ_gn :=
    (norm_stage2SensorSynthND_sub_forwardMap_ND_le (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY
      hXsub hRL η hβ hSm hε K_s F_meas hs2_sum hs2_le hF_err).trans hδ_bound
  obtain ⟨ht_le, hdim_mem, _, hacc⟩ := hα_main η hη hη_half hsob_sum hsob_le hδ_pos hδ_le
    A_noisy hnoise N_mat hN_mat (stage2SensorSynthND hL Y hY K_s F_meas) δ_gn hδ_gn h10κ hgn_noise
  exact ⟨ht_le, hdim_mem, hacc⟩

/-- **100% Finite-Array-In → Finite-Dim-Out, 100% Oracle-Free Literal 3D Outgoing Helmholtz
Reconstructor:**
reads ONLY `(A_noisy, F_meas)` — ZERO continuous function inputs, ZERO integrals, ZERO
measurability, ZERO `Ring.inverse`, ZERO `(α, S_H, ρ₀)`! -/
def finiteArrayHelmholtz3DRecon {ι : Type*} [Fintype ι] (k_v : ι → ℝ) (θ_v : ι → R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    {k₀ L M_η φ₁ φ₂ θ₁ θ₂ : ℝ} (hk₀ : k₀ ≠ 0) (hL : 0 < L)
    (hφ : φ₁ < φ₂) (hθp : θ₁ < θ₂) (hM_η : 0 ≤ M_η)
    (R_b κ δ δ_gn : ℝ) (K_s N_mat : ℕ)
    (A_noisy : R3 → ℝ → ℝ → ℂ) (F_meas : ι → R3 → ℂ) : SupportedL2 X hX :=
  oracleFreeHelmholtz3DPatchRecon k_v θ_v hX Y hY hR hXsub hT hk₀ hL hφ hθp hM_η
    R_b κ δ δ_gn N_mat A_noisy (stage2SensorSynthND hL Y hY K_s F_meas)

/-- **TRIPLE-ADAPTIVE 100% FINITE-ARRAY LITERAL 3D OUTGOING HELMHOLTZ RECONSTRUCTOR:**
- **Stage 1:** regularity-blind limited-aperture Lepskii on `A_noisy` (ZERO `α, S_H`);
- **Stage 2 data:** regularity-blind Lepskii on `F_meas` (`stage2LepskiiSensorSynthND`,
  ZERO `β, S_meas`);
- **Stage 2 solver:** observable Morozov stopping on `multiAngleHelmholtz3DSystem`
  (ZERO `α, S_H, ρ₀`, ZERO `Ring.inverse`)! -/
def tripleAdaptiveHelmholtz3DRecon {ι : Type*} [Fintype ι] (k_v : ι → ℝ) (θ_v : ι → R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    {k₀ L M_η φ₁ φ₂ θ₁ θ₂ : ℝ} (hk₀ : k₀ ≠ 0) (hL : 0 < L)
    (hφ : φ₁ < φ₂) (hθp : θ₁ < θ₂) (hM_η : 0 ≤ M_η)
    (R_b κ δ ε_s δ_gn : ℝ) (N_mat : ℕ)
    (A_noisy : R3 → ℝ → ℝ → ℂ) (F_meas : ι → R3 → ℂ) : SupportedL2 X hX :=
  oracleFreeHelmholtz3DPatchRecon k_v θ_v hX Y hY hR hXsub hT hk₀ hL hφ hθp hM_η
    R_b κ δ δ_gn N_mat A_noisy (stage2LepskiiSensorSynthND hL Y hY ε_s F_meas)

/-- **LITERAL 3D OUTGOING HELMHOLTZ PDE + 100% FINITE-ARRAY-IN → FINITE-DIM-OUT, 100% ORACLE-FREE
THEOREM:**
simultaneously certifies `Helmholtz3DPhysicalWavefieldCert` (whole-space distributional PDE +
classical exterior PDE + `O(r⁻²)` far-field + outgoing Sommerfeld radiation), strictly-in-patch
Stage-1 sampling, finite-cube Stage-2 sensor synthesis from `F_meas`, guaranteed logarithmic
halting `t_stop ≤ t₀`, strict finite-dim membership in `V_{K(t_stop)}`, AND explicit numeric
accuracy **`≤ 4 κ (1 + 20 κ) δ_gn`**! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem helmholtz3D_finiteArray_oracleFree_patchMorozov_recon {ι : Type*} [Fintype ι] [Nonempty ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) (hθ : ∀ j, ‖θ_v j‖ = 1)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {φ₁ φ₂ θ₁ θ₂ M_η : ℝ} (hφ : φ₁ < φ₂) (hθp : θ₁ < θ₂) (hM_η : 0 ≤ M_η) :
    let S := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
    let κ := Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹
    let hL : 0 < L := by linarith only [hR, hRL]
    ∃ R_b : ℝ, 0 < R_b ∧
      ∀ {α S_H : ℝ}, 0 < α → 0 ≤ S_H →
        0 < patchAdaptiveTwoStageWarmStartThresholdND 3 X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b ∧
        ∀ (η : LInfR3 X), ‖η‖ ≤ M_η →
          ‖lInfToSupportedL2ND hX hR hXsub η‖ ≤ R_b / 2 →
          Helmholtz3DPhysicalWavefieldCert k_v θ_v hX Y hY hR hXsub
              (lInfToSupportedL2ND hX hR hXsub η) ∧
          (Summable (fun m : Fin 3 → ℤ =>
              ‖latticeFreqND L m‖ ^ (2 * α) *
                ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) →
            (L ^ 3 * ∑' m : Fin 3 → ℤ,
              ‖latticeFreqND L m‖ ^ (2 * α) *
                ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤ S_H ^ 2) →
            ∀ {δ : ℝ}, 0 < δ →
              δ ≤ patchAdaptiveTwoStageWarmStartThresholdND 3 X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b →
            ∀ (A_noisy : R3 → ℝ → ℝ → ℂ),
              (∀ (hs : 0 < patchReconScaleND R k₀ φ₁ φ₂ θ₁ θ₂ δ),
                ∀ m ∈ latticeCubeND 3
                  (adaptiveLatticeOrder (patchAdaptiveDyadicHorizonND 3 R k₀ L φ₁ φ₂ θ₁ θ₂ δ)),
                ∀ j ∈ Finset.range (patchGrid1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ),
                ∀ ℓ ∈ Finset.range (patchGrid2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ),
                  ‖A_noisy (latticeFreqND L m)
                      (chebRealNode φ₁ φ₂ (patchGrid1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) j)
                      (chebRealNode θ₁ θ₂ (patchGrid2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) ℓ) -
                    scatteringAmpRealND k₀ η
                      (cgoWavefieldL2ND (le_refl 3) hX hR hXsub
                        ((2 * Real.pi) • latticeFreqND L m) k₀ η hs hRL)
                      (sphereRealPointND (le_refl 3)
                        (cgoFrameND (le_refl 3) ((2 * Real.pi) • latticeFreqND L m))
                        (chebRealNode φ₁ φ₂ (patchGrid1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) j)
                        (chebRealNode θ₁ θ₂ (patchGrid2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) ℓ))‖ ≤ δ) →
            ∀ {β S_meas ε_s δ_gn : ℝ} (K_s N_mat : ℕ),
              0 < β → 0 ≤ S_meas → 0 ≤ ε_s → 0 < δ_gn → 1 ≤ N_mat →
              L ^ β * S_meas / ((K_s + 1 : ℕ) : ℝ) ^ β +
                  (((2 * K_s + 1 : ℕ) : ℝ) / L) ^ (3 / 2 : ℝ) * ε_s ≤ δ_gn →
              10 * κ * δ_gn ≤ R_b / 2 →
              let η_star := lInfToSupportedL2ND hX hR hXsub η
              let u := S.totalField η_star
              (∀ j : ι, Summable (fun m : Fin 3 → ℤ =>
                ‖latticeFreqND L m‖ ^ (2 * β) *
                  ‖((L ^ 3 : ℝ) : ℂ)⁻¹ *
                    𝓕 (scatteredSourceFun (k_v j) (θ_v j) η_star (u j))
                      (latticeFreqND L m)‖ ^ 2)) →
              (∀ j : ι, L ^ 3 * ∑' m : Fin 3 → ℤ,
                ‖latticeFreqND L m‖ ^ (2 * β) *
                  ‖((L ^ 3 : ℝ) : ℂ)⁻¹ *
                    𝓕 (scatteredSourceFun (k_v j) (θ_v j) η_star (u j))
                      (latticeFreqND L m)‖ ^ 2 ≤ S_meas ^ 2) →
              ∀ (F_meas : ι → R3 → ℂ),
                (∀ j : ι, ∀ m ∈ latticeCubeND 3 K_s,
                  ‖F_meas j (latticeFreqND L m) -
                    𝓕 (scatteredSourceFun (k_v j) (θ_v j) η_star (u j))
                      (latticeFreqND L m)‖ ≤ ε_s) →
                let K_base := patchAdaptiveMaxLatticeOrderND 3 R k₀ L φ₁ φ₂ θ₁ θ₂ δ
                let K_bal := patchAdaptiveGalerkinNoiseBalancedOrderND 3 R k₀ L α S_H φ₁ φ₂ θ₁ θ₂
                  κ 4 δ δ_gn
                let ρ₀ := patchAdaptiveReconLogConstND 3 X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
                  (Real.log (1 / δ)) ^ (-(2 * α / (5 * (2 * α + (3 : ℝ)))))
                let t_stop := oracleFreeHelmholtz3DPatchStopIndex k_v θ_v hX Y hY hR hXsub
                  (hnorm.trans_lt hα1) hk₀ hL hφ hθp hM_η R_b κ δ δ_gn N_mat A_noisy
                  (stage2SensorSynthND hL Y hY K_s F_meas)
                let recon_stop := finiteArrayHelmholtz3DRecon k_v θ_v hX Y hY hR hXsub
                  (hnorm.trans_lt hα1) hk₀ hL hφ hθp hM_η R_b κ δ δ_gn K_s N_mat A_noisy F_meas
                t_stop ≤ max (Nat.log 2 (K_bal + 1) + 1)
                    (Nat.ceil (Real.log (ρ₀ / (2 * κ * δ_gn)) / Real.log 2)) ∧
                  (Module.finrank ℂ
                      (galerkinLatticeSubspaceND hX hL (stage2TowerOrder K_base t_stop)) ≤
                      (2 * stage2TowerOrder K_base t_stop + 1) ^ 3 ∧
                    recon_stop ∈
                      galerkinLatticeSubspaceND hX hL (stage2TowerOrder K_base t_stop)) ∧
                  ‖recon_stop - η_star‖ ≤ 4 * κ * (1 + 20 * κ) * δ_gn) := by
  intro S κ hL
  obtain ⟨R_b, hRb_pos, hmain⟩ := helmholtz3D_oracleFree_patchMorozov_recon k_v θ_v hθ hX Y hY hR
    hXsub hnorm hα1 hk₀ hRL hφ hθp hM_η
  refine ⟨R_b, hRb_pos, fun {α S_H} hα hSH => ?_⟩
  obtain ⟨hth_pos, hα_main⟩ := hmain hα hSH
  refine ⟨hth_pos, fun η hη hη_half => ?_⟩
  obtain ⟨hcert, hrec⟩ := hα_main η hη hη_half
  refine ⟨hcert, fun hsob_sum hsob_le δ hδ_pos hδ_le A_noisy hnoise => ?_⟩
  intro β S_meas ε_s δ_gn K_s N_mat hβ hSm hε hδ_gn hN_mat hδ_bound h10κ η_star u
    hs2_sum hs2_le F_meas hF_err K_base K_bal ρ₀ t_stop recon_stop
  have hgn_noise : ‖stage2SensorSynthND hL Y hY K_s F_meas - S.forwardMap η_star‖ ≤ δ_gn :=
    (norm_stage2SensorSynthND_sub_forwardMap_3D_le k_v θ_v hX Y hY hR hXsub hRL η hβ hSm hε K_s
      F_meas hs2_sum hs2_le hF_err).trans hδ_bound
  obtain ⟨ht_le, hdim_mem, _, hacc⟩ := hrec hsob_sum hsob_le hδ_pos hδ_le A_noisy hnoise N_mat
    hN_mat (stage2SensorSynthND hL Y hY K_s F_meas) δ_gn hδ_gn h10κ hgn_noise
  exact ⟨ht_le, hdim_mem, hacc⟩

/-- **CROWN-JEWEL TRIPLE-ADAPTIVE 100% FINITE-ARRAY LITERAL 3D OUTGOING HELMHOLTZ THEOREM:**
- **Stage 1:** regularity-blind limited-aperture Lepskii on `A_noisy` (ZERO `α, S_H`);
- **Stage 2 data:** regularity-blind Lepskii on `F_meas` (`stage2LepskiiSensorSynthND`,
  ZERO `β, S_meas`);
- **Stage 2 solver:** observable Morozov stopping on `multiAngleHelmholtz3DSystem`
  (ZERO `α, S_H, ρ₀`, ZERO `Ring.inverse`);
simultaneously certifies `Helmholtz3DPhysicalWavefieldCert`, finite halting `t_stop ≤ t₀`, strict
finite-dim membership in `V_{K(t_stop)}`, and explicit numeric accuracy
**`‖recon_stop - η_*‖ ≤ 4 κ (1 + 20 κ) δ_gn`** whenever `stage2LepskiiConstND 3 L β S_meas *
ε_s^{2β/(2β+3)} ≤ δ_gn`! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem helmholtz3D_tripleAdaptive_finiteArray_recon {ι : Type*} [Fintype ι] [Nonempty ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) (hθ : ∀ j, ‖θ_v j‖ = 1)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {φ₁ φ₂ θ₁ θ₂ M_η : ℝ} (hφ : φ₁ < φ₂) (hθp : θ₁ < θ₂) (hM_η : 0 ≤ M_η) :
    let S := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
    let κ := Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹
    let hL : 0 < L := by linarith only [hR, hRL]
    ∃ R_b : ℝ, 0 < R_b ∧
      ∀ {α S_H : ℝ}, 0 < α → 0 ≤ S_H →
        0 < patchAdaptiveTwoStageWarmStartThresholdND 3 X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b ∧
        ∀ (η : LInfR3 X), ‖η‖ ≤ M_η →
          ‖lInfToSupportedL2ND hX hR hXsub η‖ ≤ R_b / 2 →
          Helmholtz3DPhysicalWavefieldCert k_v θ_v hX Y hY hR hXsub
              (lInfToSupportedL2ND hX hR hXsub η) ∧
          (Summable (fun m : Fin 3 → ℤ =>
              ‖latticeFreqND L m‖ ^ (2 * α) *
                ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) →
            (L ^ 3 * ∑' m : Fin 3 → ℤ,
              ‖latticeFreqND L m‖ ^ (2 * α) *
                ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤ S_H ^ 2) →
            ∀ {δ : ℝ}, 0 < δ →
              δ ≤ patchAdaptiveTwoStageWarmStartThresholdND 3 X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b →
            ∀ (A_noisy : R3 → ℝ → ℝ → ℂ),
              (∀ (hs : 0 < patchReconScaleND R k₀ φ₁ φ₂ θ₁ θ₂ δ),
                ∀ m ∈ latticeCubeND 3
                  (adaptiveLatticeOrder (patchAdaptiveDyadicHorizonND 3 R k₀ L φ₁ φ₂ θ₁ θ₂ δ)),
                ∀ j ∈ Finset.range (patchGrid1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ),
                ∀ ℓ ∈ Finset.range (patchGrid2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ),
                  ‖A_noisy (latticeFreqND L m)
                      (chebRealNode φ₁ φ₂ (patchGrid1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) j)
                      (chebRealNode θ₁ θ₂ (patchGrid2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) ℓ) -
                    scatteringAmpRealND k₀ η
                      (cgoWavefieldL2ND (le_refl 3) hX hR hXsub
                        ((2 * Real.pi) • latticeFreqND L m) k₀ η hs hRL)
                      (sphereRealPointND (le_refl 3)
                        (cgoFrameND (le_refl 3) ((2 * Real.pi) • latticeFreqND L m))
                        (chebRealNode φ₁ φ₂ (patchGrid1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) j)
                        (chebRealNode θ₁ θ₂ (patchGrid2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) ℓ))‖ ≤ δ) →
            ∀ {β S_meas ε_s δ_gn : ℝ} (N_mat : ℕ),
              0 < β → 0 ≤ S_meas → 0 < ε_s → ε_s ≤ stage2LepskiiThresholdND 3 L β S_meas →
              0 < δ_gn → 1 ≤ N_mat →
              stage2LepskiiConstND 3 L β S_meas * ε_s ^ (2 * β / (2 * β + (3 : ℝ))) ≤ δ_gn →
              10 * κ * δ_gn ≤ R_b / 2 →
              let η_star := lInfToSupportedL2ND hX hR hXsub η
              let u := S.totalField η_star
              (∀ j : ι, Summable (fun m : Fin 3 → ℤ =>
                ‖latticeFreqND L m‖ ^ (2 * β) *
                  ‖((L ^ 3 : ℝ) : ℂ)⁻¹ *
                    𝓕 (scatteredSourceFun (k_v j) (θ_v j) η_star (u j))
                      (latticeFreqND L m)‖ ^ 2)) →
              (∀ j : ι, L ^ 3 * ∑' m : Fin 3 → ℤ,
                ‖latticeFreqND L m‖ ^ (2 * β) *
                  ‖((L ^ 3 : ℝ) : ℂ)⁻¹ *
                    𝓕 (scatteredSourceFun (k_v j) (θ_v j) η_star (u j))
                      (latticeFreqND L m)‖ ^ 2 ≤ S_meas ^ 2) →
              ∀ (F_meas : ι → R3 → ℂ),
                (∀ j : ι, ∀ m ∈ latticeCubeND 3 (adaptiveLatticeOrder (stage2SensorHorizonND ε_s)),
                  ‖F_meas j (latticeFreqND L m) -
                    𝓕 (scatteredSourceFun (k_v j) (θ_v j) η_star (u j))
                      (latticeFreqND L m)‖ ≤ ε_s) →
                let K_base := patchAdaptiveMaxLatticeOrderND 3 R k₀ L φ₁ φ₂ θ₁ θ₂ δ
                let K_bal := patchAdaptiveGalerkinNoiseBalancedOrderND 3 R k₀ L α S_H φ₁ φ₂ θ₁ θ₂
                  κ 4 δ δ_gn
                let ρ₀ := patchAdaptiveReconLogConstND 3 X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
                  (Real.log (1 / δ)) ^ (-(2 * α / (5 * (2 * α + (3 : ℝ)))))
                let t_stop := oracleFreeHelmholtz3DPatchStopIndex k_v θ_v hX Y hY hR hXsub
                  (hnorm.trans_lt hα1) hk₀ hL hφ hθp hM_η R_b κ δ δ_gn N_mat A_noisy
                  (stage2LepskiiSensorSynthND hL Y hY ε_s F_meas)
                let recon_stop := tripleAdaptiveHelmholtz3DRecon k_v θ_v hX Y hY hR hXsub
                  (hnorm.trans_lt hα1) hk₀ hL hφ hθp hM_η R_b κ δ ε_s δ_gn N_mat A_noisy F_meas
                t_stop ≤ max (Nat.log 2 (K_bal + 1) + 1)
                    (Nat.ceil (Real.log (ρ₀ / (2 * κ * δ_gn)) / Real.log 2)) ∧
                  (Module.finrank ℂ
                      (galerkinLatticeSubspaceND hX hL (stage2TowerOrder K_base t_stop)) ≤
                      (2 * stage2TowerOrder K_base t_stop + 1) ^ 3 ∧
                    recon_stop ∈
                      galerkinLatticeSubspaceND hX hL (stage2TowerOrder K_base t_stop)) ∧
                  ‖recon_stop - η_star‖ ≤ 4 * κ * (1 + 20 * κ) * δ_gn) := by
  intro S κ hL
  obtain ⟨R_b, hRb_pos, hmain⟩ := helmholtz3D_oracleFree_patchMorozov_recon k_v θ_v hθ hX Y hY hR
    hXsub hnorm hα1 hk₀ hRL hφ hθp hM_η
  refine ⟨R_b, hRb_pos, fun {α S_H} hα hSH => ?_⟩
  obtain ⟨hth_pos, hα_main⟩ := hmain hα hSH
  refine ⟨hth_pos, fun η hη hη_half => ?_⟩
  obtain ⟨hcert, hrec⟩ := hα_main η hη hη_half
  refine ⟨hcert, fun hsob_sum hsob_le δ hδ_pos hδ_le A_noisy hnoise => ?_⟩
  intro β S_meas ε_s δ_gn N_mat hβ hSm hε_pos hε_le hδ_gn hN_mat hδ_bound h10κ η_star u
    hs2_sum hs2_le F_meas hF_err K_base K_bal ρ₀ t_stop recon_stop
  have hgn_noise : ‖stage2LepskiiSensorSynthND hL Y hY ε_s F_meas - S.forwardMap η_star‖ ≤ δ_gn :=
    (stage2LepskiiSensorSynthND_oracle_rate_3D k_v θ_v hX Y hY hR hXsub hRL η hβ hSm hε_pos hε_le
      F_meas hs2_sum hs2_le hF_err).trans hδ_bound
  obtain ⟨ht_le, hdim_mem, _, hacc⟩ := hrec hsob_sum hsob_le hδ_pos hδ_le A_noisy hnoise N_mat
    hN_mat (stage2LepskiiSensorSynthND hL Y hY ε_s F_meas) δ_gn hδ_gn h10κ hgn_noise
  exact ⟨ht_le, hdim_mem, hacc⟩

end FiniteArrayOracleFreeEndToEnd

end MathlibExt.Analysis.Scattering.FullyDiscreteStage2SensorArrayND
