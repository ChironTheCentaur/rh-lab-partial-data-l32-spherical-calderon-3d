/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SpatialSensorArrayDFTTomographyND
public import MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND

/-!
# Beyond-Born Spatial-Point-Sensor-Array DFT, Literal 3D Outgoing Helmholtz PDE Beyond Born's
Radius & Triple-Adaptive Galerkin DBIM Tomography (`∀ d ≥ 3` & 3D Helmholtz)

Track A Central Spine **Step 33**: fuses **Step 29** (`SpatialSensorArrayDFTTomographyND`) directly
with **Step 30** (`DistortedBornBeyondRadiusTomographyND`) across BOTH all-dimension `d ≥ 3`
Riesz–Helmholtz volume scattering AND the **literal 3D outgoing Helmholtz PDE**, removing
simultaneously:
- EVERY frequency-domain Stage-2 assumption (reads ONLY raw Cartesian spatial point-sensor
  readings `y_noisy j p` on `(-L / 2, L / 2]^d` via pure finite-sum `d`-dim spatial DFT);
- EVERY continuous integral and measurability assumption on `(A_noisy, y_noisy)`;
- EVERY regularity oracle (`ZERO α, S_H, β, S_meas, ρ₀`); AND
- **THE BORN SMALLNESS BARRIER `‖S.G‖ * ‖η_*‖ < 1`** — recovering arbitrarily strong non-resonant
  left-invertible contrasts `η_*` from raw spatial point-sensor arrays alone!

## Main Results

1. **Literal 3D Outgoing Helmholtz PDE & Sommerfeld Radiation BEYOND Born's Convergence Radius
   (`Section 1`):**
   - `Helmholtz3DBeyondBornPhysicalWavefieldCert` &
     `helmholtz3DBeyondBornPhysicalWavefieldCert_of_isUnit`: proves that for EVERY arbitrarily
     strong non-resonant contrast `η_*` (`IsUnit (1 - S.G η_*)`, **ZERO Born smallness!**) on
     `multiAngleHelmholtz3DSystem`, the global non-resonant Lippmann–Schwinger wavefield
     `u_res := resolventTotalField S η_*` satisfies simultaneously:
     1. Literal 3D Lippmann–Schwinger volume-integral equation a.e. on `X`;
     2. Literal **whole-space distributional 3D Helmholtz PDE** `(Δ + k_j²(1 + η_*)) u_j = 0`
        against EVERY Schwartz test function `φ ∈ 𝓢(ℝ³, ℂ)`;
     3. Literal **classical exterior 3D Helmholtz PDE** `(Δ + k_j²) u_j = 0` at every `‖x₀‖ > R`;
     4. Exact `O(r⁻²)` outgoing 3D far-field expansion AND literal **outgoing Sommerfeld
        radiation** `lim_{r → ∞} r (∂_r uˢ_j(rω) - i k_j uˢ_j(rω)) = 0` in every direction `ω ∈ S²`!
   - `helmholtz3DBeyondBornPhysicalWavefieldCert_iff_of_lt_one`: exact agreement with
     `Helmholtz3DPhysicalWavefieldCert` inside `{‖S.G‖ * ‖η_*‖ < 1}`.
2. **Beyond-Born Spatial-Array DFT & Regularity-Blind Lepskii Synthesis (`Section 2`):**
   - `norm_stage2SensorSynthND_sub_resolventForwardMap_ND_le` & `_3D_le`;
   - `stage2Lepskii_beyondBorn_abstract_rate` (public minimax polynomial Lepskii rate);
   - `norm_spatialArrayLepskiiSensorSynthND_sub_resolventForwardMap_ND_le` & `_3D_le`: exact
     minimax-optimal `stage2LepskiiConstND d L β S_meas * ε_s^{2β / (2β + d)}` synthesis error
     against `resolventForwardMap S η_*` for arbitrarily strong non-resonant contrasts!
3. **100% Spatial-Point-Sensor-In, Triple-Adaptive, Beyond-Born Solvers (`Section 3`):**
   - `spatialArrayBeyondBornStopIndexND`, `spatialArrayBeyondBornReconND`,
     `SpatialArrayBeyondBornTripleAdaptiveGuaranteeND`, and
     `spatialArray_beyondBorn_tripleAdaptive_ND` (`∀ d ≥ 3`): ZERO Born smallness, ZERO frequency
     inputs, ZERO integrals, ZERO measurability, ZERO `(α, S_H, β, S_meas, ρ₀)`, strict membership
     in `V_{K(t_stop)}`, certified non-resonance `IsUnit (1 - S.G recon_stop)`, logarithmic halting,
     and optimal linear floor `≤ 8 κ_* (1 + 10 κ_* M_db) δ_gn`!
   - `Helmholtz3DSpatialArrayBeyondBornGuarantee` and
     `helmholtz3D_spatialArray_beyondBorn_tripleAdaptive_recon`: simultaneously certifies
     `Helmholtz3DBeyondBornPhysicalWavefieldCert` + full triple-adaptive spatial-point-sensor
     beyond-Born Galerkin DBIM recovery on the literal 3D outgoing Helmholtz PDE!
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND

open MeasureTheory Set Filter Topology FourierTransform Metric _root_.InnerProductSpace Laplacian
open scoped ENNReal NNReal ComplexConjugate Pointwise RealInnerProductSpace SchwartzMap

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
open MathlibExt.Analysis.Scattering.GaussNewtonQuadraticConvergenceND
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
open MathlibExt.Analysis.Scattering.FullyDiscreteStage2SensorArrayND
open MathlibExt.Analysis.Scattering.SpatialSensorArrayDFTTomographyND
open MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND

/-!
## Section 1: Literal 3D Outgoing Helmholtz PDE & Sommerfeld Radiation BEYOND Born's Radius
-/

section BeyondBornHelmholtz3DPDE

/-- **BEYOND-BORN LITERAL 3D OUTGOING HELMHOLTZ PHYSICAL WAVEFIELD CERTIFICATE:**
certifies for EVERY illumination view `j : ι` of `multiAngleHelmholtz3DSystem` at an **ARBITRARILY
STRONG** contrast `η_star` (with NO Born smallness assumption `‖S.G‖ * ‖η_star‖ < 1`!) that the
global non-resonant Lippmann–Schwinger wavefield `u := resolventTotalField S η_star` satisfies:
1. Literal 3D outgoing Helmholtz Lippmann–Schwinger volume-integral equation a.e. on `X`;
2. Literal **whole-space distributional 3D Helmholtz PDE** `(Δ + k_j²(1 + η_*)) u_j = 0` against
   EVERY Schwartz test function `φ ∈ 𝓢(ℝ³, ℂ)`;
3. Literal **classical exterior 3D Helmholtz PDE** `(Δ + k_j²) u_j = 0` at every `‖x₀‖ > R`;
4. Exact `O(r⁻²)` outgoing 3D far-field expansion AND literal **outgoing Sommerfeld radiation**
   `lim_{r → ∞} r (∂_r uˢ_j(rω) - i k_j uˢ_j(rω)) = 0` in every direction `ω ∈ S²`! -/
def Helmholtz3DBeyondBornPhysicalWavefieldCert {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η_star : SupportedL2 X hX) : Prop :=
  let S := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
  let u := resolventTotalField S η_star
  (∀ j : ι, ∀ᵐ x ∂((volume : Measure R3).restrict X),
    u j x = totalWavefield3D (k_v j) (θ_v j) η_star (u j) x) ∧
  (∀ (j : ι) (φ : 𝓢(R3, ℂ)),
    ∫ x : R3, totalWavefield3D (k_v j) (θ_v j) η_star (u j) x *
        (Δ φ x + (k_v j : ℂ) ^ 2 * (1 + X.indicator (η_star : L2R 3) x) * φ x) = 0) ∧
  (∀ (j : ι) {x₀ : R3}, R < ‖x₀‖ →
    Δ (totalWavefield3D (k_v j) (θ_v j) η_star (u j)) x₀ +
      (k_v j : ℂ) ^ 2 * totalWavefield3D (k_v j) (θ_v j) η_star (u j) x₀ = 0) ∧
  (∀ (j : ι) {ω : R3}, ‖ω‖ = 1 →
    Tendsto (fun r : ℝ =>
        (r : ℂ) * (helmholtzVolumeRaw (k_v j) η_star (u j) (r • ω) -
          (Complex.exp (Complex.I * (k_v j : ℂ) * (r : ℂ)) / (r : ℂ)) *
            farFieldAmplitude3D (k_v j) η_star (u j) ω))
      atTop (𝓝 0) ∧
    Tendsto (fun r : ℝ =>
        (r : ℂ) * (deriv (fun t : ℝ => helmholtzVolumeRaw (k_v j) η_star (u j) (t • ω)) r -
          Complex.I * (k_v j : ℂ) * helmholtzVolumeRaw (k_v j) η_star (u j) (r • ω)))
      atTop (𝓝 0))

/-- **Every Non-Resonant 3D Contrast (ARBITRARILY FAR BEYOND BORN'S RADIUS!) Satisfies the Literal
3D Outgoing Helmholtz PDE & Sommerfeld Radiation Certificate:**
requires ONLY `IsUnit (1 - S.G η_star)` — ZERO Born smallness bound! -/
theorem helmholtz3DBeyondBornPhysicalWavefieldCert_of_isUnit {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) (hθ : ∀ j, ‖θ_v j‖ = 1)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η_star : SupportedL2 X hX}
    (hunit : IsUnit (1 - (multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub).G η_star)) :
    Helmholtz3DBeyondBornPhysicalWavefieldCert k_v θ_v hX Y hY hR hXsub η_star := by
  let S := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
  let u := resolventTotalField S η_star
  have hls : ∀ j : ι, ∀ᵐ x ∂((volume : Measure R3).restrict X),
      u j x = totalWavefield3D (k_v j) (θ_v j) η_star (u j) x := fun j => by
    have hLS : u = S.u₀ + S.G η_star u := resolventTotalField_lippmannSchwinger S hunit
    have hLSj : u j = incidentPlaneWave (k_v j) (θ_v j) X +
        helmholtzVolumeOp (k_v j) hX hR hXsub η_star (u j) := by
      have h := congrFun hLS j
      simpa [S, multiAngleHelmholtz3DSystem, multiAngleIncidentWave, multiAngleVolumeBilin_apply,
        helmholtzVolumeBilin_apply] using h
    have hadd := Lp.coeFn_add (incidentPlaneWave (k_v j) (θ_v j) X)
      (helmholtzVolumeOp (k_v j) hX hR hXsub η_star (u j))
    rw [← hLSj] at hadd
    filter_upwards [hadd, incidentPlaneWave_coeFn (k_v j) (θ_v j) X,
      helmholtzVolumeOp_coeFn (k_v j) hX hR hXsub η_star (u j)]
      with x hx1 hx2 hx3
    rw [hx1, Pi.add_apply, hx2, hx3]
    rfl
  refine ⟨hls, fun j φ =>
      helmholtz_lippmannSchwinger_distributional_pde (k_v j) (hθ j) hR hXsub (hls j) φ,
    fun j x₀ hx₀ =>
      helmholtz_totalWavefield3D_exterior (k_v j) (hθ j) hR hXsub η_star (u j) hx₀,
    fun j ω hω => ⟨?_, tendsto_sommerfeld_radiation_3D (k_v j) hR hXsub η_star (u j) hω⟩⟩
  let C : ℝ := (k_v j) ^ 2 * (2 * R + |k_v j| * R ^ 2) * Real.sqrt (volume X).toReal /
    (4 * Real.pi) * ‖η_star‖ * ‖u j‖
  have hlim_zero : Tendsto (fun r : ℝ => C * r⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul C
  refine squeeze_zero_norm' ?_ hlim_zero
  filter_upwards [eventually_ge_atTop (2 * R)] with r hr
  have hr_pos : 0 < r := by linarith
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
  have hbd := norm_helmholtzVolumeRaw_sub_farField_le (k_v j) hR hXsub η_star (u j) hω hr
  calc r * ‖helmholtzVolumeRaw (k_v j) η_star (u j) (r • ω) -
          Complex.exp (Complex.I * (k_v j : ℂ) * (r : ℂ)) / (r : ℂ) *
            farFieldAmplitude3D (k_v j) η_star (u j) ω‖
      ≤ r * ((k_v j) ^ 2 * (2 * R + |k_v j| * R ^ 2) * Real.sqrt (volume X).toReal /
          (4 * Real.pi * r ^ 2) * ‖η_star‖ * ‖u j‖) :=
        mul_le_mul_of_nonneg_left hbd hr_pos.le
    _ = C * r⁻¹ := by
        dsimp only [C]
        field_simp [hr_pos.ne', Real.pi_pos.ne']

/-- Inside the Born ball `‖S.G‖ * ‖η_star‖ < 1`, `Helmholtz3DBeyondBornPhysicalWavefieldCert`
coincides identically with `Helmholtz3DPhysicalWavefieldCert`. -/
theorem helmholtz3DBeyondBornPhysicalWavefieldCert_iff_of_lt_one {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η_star : SupportedL2 X hX}
    (hGη_lt1 : ‖(multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub).G‖ * ‖η_star‖ < 1) :
    Helmholtz3DBeyondBornPhysicalWavefieldCert k_v θ_v hX Y hY hR hXsub η_star ↔
      Helmholtz3DPhysicalWavefieldCert k_v θ_v hX Y hY hR hXsub η_star := by
  have heq : resolventTotalField (multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub) η_star =
      (multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub).totalField η_star :=
    resolventTotalField_eq_totalField_of_lt_one _ hGη_lt1
  unfold Helmholtz3DBeyondBornPhysicalWavefieldCert Helmholtz3DPhysicalWavefieldCert
  dsimp only
  rw [heq]

end BeyondBornHelmholtz3DPDE

/-!
## Section 2: Beyond-Born Spatial-Array DFT & Regularity-Blind Lepskii Synthesis
-/

section BeyondBornSpatialArraySynthesis

private theorem fourier_congr_ae_bb {d : ℕ} {f₁ f₂ : Rd d → ℂ} (h : f₁ =ᵐ[volume] f₂) (ξ : Rd d) :
    𝓕 f₁ ξ = 𝓕 f₂ ξ := by
  rw [Real.fourier_eq, Real.fourier_eq]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  rw [hx]

/-- **Beyond-Born Stage-2 Discrete Frequency-Array Error Bound (`∀ d ≥ 1`, ZERO Born Smallness!):**
bounds `‖stage2SensorSynthND hL Y hY K_s F_meas - resolventForwardMap S η_*‖` directly against the
global non-resonant forward map `resolventForwardMap S η_*` for ANY contrast `η`! -/
theorem norm_stage2SensorSynthND_sub_resolventForwardMap_ND_le {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 1 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {L : ℝ} (hRL : 2 * R < L)
    (η : LInfRd d X) {β S_meas ε_s : ℝ} (hβ : 0 < β) (hSm : 0 ≤ S_meas) (hε : 0 ≤ ε_s)
    (K_s : ℕ) (F_meas : ι → Rd d → ℂ) :
    let S := multiAngleRieszNDSystem hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
    let η_star := lInfToSupportedL2ND hX hR hXsub η
    let u := resolventTotalField S η_star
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
        resolventForwardMap S η_star‖ ≤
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
  have hfwd_j : resolventForwardMap S η_star j =
      spectralProj (Y j)ᶜ (hY j).compl (contrastExtL2ND hX hR hXsub g_j) := by
    change spectralProj (Y j)ᶜ (hY j).compl (scatteredSourceOpND (k_v j) (θ_v j) η_star (u j)) = _
    rw [contrastExtL2ND_effectiveSourceLInfND_eq_scatteredSourceOpND (k_v j) (θ_v j) hX hR hXsub
      η (u j)]
  have hsub_j : (stage2SensorSynthND hL Y hY K_s F_meas - resolventForwardMap S η_star) j =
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

/-- **Beyond-Born 3D Outgoing Helmholtz Stage-2 Frequency-Array Error Bound (ZERO Born
Smallness!):** -/
theorem norm_stage2SensorSynthND_sub_resolventForwardMap_3D_le {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L)
    (η : LInfR3 X) {β S_meas ε_s : ℝ} (hβ : 0 < β) (hSm : 0 ≤ S_meas) (hε : 0 ≤ ε_s)
    (K_s : ℕ) (F_meas : ι → R3 → ℂ) :
    let S := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
    let η_star := lInfToSupportedL2ND hX hR hXsub η
    let u := resolventTotalField S η_star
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
        resolventForwardMap S η_star‖ ≤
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
  have hfwd_j : resolventForwardMap S η_star j =
      spectralProj (Y j)ᶜ (hY j).compl (contrastExtL2ND hX hR hXsub g_j) := by
    change spectralProj (Y j)ᶜ (hY j).compl (scatteredSourceOp (k_v j) (θ_v j) hX η_star (u j)) = _
    rw [contrastExtL2ND_effectiveSourceLInfND_eq_scatteredSourceOp_3D (k_v j) (θ_v j) hX hR hXsub
      η (u j)]
  have hsub_j : (stage2SensorSynthND hL Y hY K_s F_meas - resolventForwardMap S η_star) j =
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
  have h32 : ((3 : ℕ) : ℝ) / 2 = (3 / 2 : ℝ) := by norm_num
  rw [h32] at hgen
  exact hproj_le.trans hgen

/-- **Public Abstract Dyadic Lepskii Oracle Rate for Stage-2 Synthesis (`∀ d ≥ 3`):**
shared by all beyond-Born spatial-array Stage-2 synthesis bounds! -/
theorem stage2Lepskii_beyondBorn_abstract_rate {d : ℕ} {E : Type*} [SeminormedAddCommGroup E]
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
  have herr_std : ∀ j : ℕ, j ≤ stage2SensorHorizonND ε_s →
      ‖u j - target‖ ≤ L ^ β * S_meas / ((2 : ℝ) ^ j) ^ β +
        stage2SensorNoiseBoundND d L ε_s j := fun j hj => by
    have h1 := herr j hj
    have hK1_eq : ((adaptiveLatticeOrder j + 1 : ℕ) : ℝ) = (2 : ℝ) ^ j := by
      rw [adaptiveLatticeOrder_add_one]; push_cast; rfl
    have h2K_le : ((2 * adaptiveLatticeOrder j + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ j := by
      exact_mod_cast two_mul_adaptiveLatticeOrder_add_one_le j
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

/-- **BEYOND-BORN REGULARITY-BLIND STAGE-2 LEPSKII ORACLE RATE (`∀ d ≥ 3`, ZERO Born Smallness):**
achieves the minimax-optimal rate `stage2LepskiiConstND d L β S_meas * ε_s^{2β/(2β+d)}` against
`resolventForwardMap S η_*` for ANY arbitrarily strong non-resonant scatterer `η`! -/
theorem stage2LepskiiSensorSynthND_beyondBorn_oracle_rate_ND {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {L : ℝ} (hRL : 2 * R < L)
    (η : LInfRd d X) {β S_meas ε_s : ℝ} (hβ : 0 < β) (hSm : 0 ≤ S_meas)
    (hε_pos : 0 < ε_s) (hε_le : ε_s ≤ stage2LepskiiThresholdND d L β S_meas)
    (F_meas : ι → Rd d → ℂ) :
    let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
    let η_star := lInfToSupportedL2ND hX hR hXsub η
    let u := resolventTotalField S η_star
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
        resolventForwardMap S η_star‖ ≤
      stage2LepskiiConstND d L β S_meas * ε_s ^ (2 * β / (2 * β + (d : ℝ))) := by
  intro S η_star u hsob_sum hsob_le hF_err
  have hL : 0 < L := by linarith only [hR, hRL]
  dsimp only [stage2LepskiiSensorSynthND, stage2SensorLepskiiIndexND]
  refine stage2Lepskii_beyondBorn_abstract_rate
    (u := fun j => stage2SensorSynthND hL Y hY (adaptiveLatticeOrder j) F_meas)
    (target := resolventForwardMap S η_star) hd hL hβ hSm hε_pos hε_le fun j hj => ?_
  have hsub : latticeCubeND d (adaptiveLatticeOrder j) ⊆
      latticeCubeND d (adaptiveLatticeOrder (stage2SensorHorizonND ε_s)) :=
    latticeCubeND_subset_of_le (adaptiveLatticeOrder_mono hj)
  exact norm_stage2SensorSynthND_sub_resolventForwardMap_ND_le (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd
    hR hX Y hY hXsub hRL η hβ hSm hε_pos.le (adaptiveLatticeOrder j) F_meas hsob_sum hsob_le
    (fun v m hm => hF_err v m (hsub hm))

/-- **BEYOND-BORN REGULARITY-BLIND STAGE-2 LEPSKII ORACLE RATE ON LITERAL 3D HELMHOLTZ:**
achieves `stage2LepskiiConstND 3 L β S_meas * ε_s^{2β/(2β+3)}` against
`resolventForwardMap S η_*` for ANY arbitrarily strong non-resonant scatterer `η`! -/
theorem stage2LepskiiSensorSynthND_beyondBorn_oracle_rate_3D {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L)
    (η : LInfR3 X) {β S_meas ε_s : ℝ} (hβ : 0 < β) (hSm : 0 ≤ S_meas)
    (hε_pos : 0 < ε_s) (hε_le : ε_s ≤ stage2LepskiiThresholdND 3 L β S_meas)
    (F_meas : ι → R3 → ℂ) :
    let S := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
    let η_star := lInfToSupportedL2ND hX hR hXsub η
    let u := resolventTotalField S η_star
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
        resolventForwardMap S η_star‖ ≤
      stage2LepskiiConstND 3 L β S_meas * ε_s ^ (2 * β / (2 * β + (3 : ℝ))) := by
  intro S η_star u hsob_sum hsob_le hF_err
  have hL : 0 < L := by linarith only [hR, hRL]
  dsimp only [stage2LepskiiSensorSynthND, stage2SensorLepskiiIndexND]
  refine stage2Lepskii_beyondBorn_abstract_rate
    (u := fun j => stage2SensorSynthND hL Y hY (adaptiveLatticeOrder j) F_meas)
    (target := resolventForwardMap S η_star) (le_refl 3) hL hβ hSm hε_pos hε_le fun j hj => ?_
  have hsub : latticeCubeND 3 (adaptiveLatticeOrder j) ⊆
      latticeCubeND 3 (adaptiveLatticeOrder (stage2SensorHorizonND ε_s)) :=
    latticeCubeND_subset_of_le (adaptiveLatticeOrder_mono hj)
  have h3 := norm_stage2SensorSynthND_sub_resolventForwardMap_3D_le k_v θ_v hX Y hY hR hXsub hRL η
    hβ hSm hε_pos.le (adaptiveLatticeOrder j) F_meas hsob_sum hsob_le
    (fun v m hm => hF_err v m (hsub hm))
  have hcast : ((3 : ℕ) : ℝ) / 2 = (3 / 2 : ℝ) := by norm_num
  rwa [hcast]

/-- **BEYOND-BORN REGULARITY-BLIND SPATIAL-ARRAY LEPSKII SYNTHESIS (`∀ d ≥ 3`, ZERO Born
Smallness, ZERO `β`, ZERO `S_meas`, ZERO Integrals!):**
from ONLY raw Cartesian spatial point-sensor readings `y_noisy` on `(-L / 2, L / 2]^d`,
`spatialArrayLepskiiSensorSynthND` recovers `resolventForwardMap S η_*` at the minimax-optimal
polynomial rate `stage2LepskiiConstND d L β S_meas * ε_s^{2β / (2β + d)}` for ANY arbitrarily
strong scatterer `η`! -/
theorem norm_spatialArrayLepskiiSensorSynthND_sub_resolventForwardMap_ND_le
    {d : ℕ} {ι : Type*} [Fintype ι] (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d)
    {α_r R : ℝ} (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {L : ℝ} (hRL : 2 * R < L)
    (η : LInfRd d X) {β S_meas ε_x ε_s : ℝ} {N_s : ℕ}
    (hβ : (d : ℝ) / 2 < β) (hSm : 0 ≤ S_meas)
    (hεs_pos : 0 < ε_s) (hεs_le : ε_s ≤ stage2LepskiiThresholdND d L β S_meas)
    (hNs : 2 * adaptiveLatticeOrder (stage2SensorHorizonND ε_s) + 1 ≤ N_s)
    (hεs_bd : spatialDFTAliasingConstND d β * L ^ (β + (d : ℝ) / 2) * S_meas / (N_s : ℝ) ^ β +
      L ^ d * ε_x ≤ ε_s)
    (g_cont : ι → Rd d → ℂ) (y_noisy : ι → (Fin d → Fin N_s) → ℂ) :
    let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
    let η_star := lInfToSupportedL2ND hX hR hXsub η
    let u := resolventTotalField S η_star
    (∀ j : ι, Continuous (g_cont j)) →
    (∀ j : ι, ∀ x : Rd d, R < ‖x‖ → g_cont j x = 0) →
    (∀ j : ι, g_cont j =ᵐ[volume] scatteredSourceFunND (k_v j) (θ_v j) η_star (u j)) →
    (∀ j : ι, Summable (fun m : Fin d → ℤ =>
      ‖latticeFreqND L m‖ ^ (2 * β) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ *
          𝓕 (scatteredSourceFunND (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L m)‖ ^ 2)) →
    (∀ j : ι, L ^ d * ∑' m : Fin d → ℤ,
      ‖latticeFreqND L m‖ ^ (2 * β) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ *
          𝓕 (scatteredSourceFunND (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L m)‖ ^ 2 ≤
      S_meas ^ 2) →
    (∀ j : ι, ∀ p : Fin d → Fin N_s,
      ‖y_noisy j p - g_cont j (spatialGridPointND L N_s p)‖ ≤ ε_x) →
    ‖spatialArrayLepskiiSensorSynthND (by linarith only [hR, hRL] : 0 < L) Y hY N_s ε_s y_noisy -
        resolventForwardMap S η_star‖ ≤
      stage2LepskiiConstND d L β S_meas * ε_s ^ (2 * β / (2 * β + (d : ℝ))) := by
  intro S η_star u hg_cont hg_supp hg_ae hs2_sum hs2_le hnoise_y
  have hL : 0 < L := by linarith only [hR, hRL]
  have hβ_pos : 0 < β := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith only [hβ, hd_pos]
  have hF_err : ∀ j : ι, ∀ m ∈ latticeCubeND d (adaptiveLatticeOrder (stage2SensorHorizonND ε_s)),
      ‖spatialArrayToFreqTableND L N_s y_noisy j (latticeFreqND L m) -
        𝓕 (scatteredSourceFunND (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L m)‖ ≤ ε_s := by
    intro j m hm
    rw [spatialArrayToFreqTableND_latticeFreqND hL N_s y_noisy j m]
    have hfou_eq : ∀ n : Fin d → ℤ,
        𝓕 (g_cont j) (latticeFreqND L n) =
          𝓕 (scatteredSourceFunND (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L n) := fun n =>
      fourier_congr_ae_bb (hg_ae j) (latticeFreqND L n)
    rw [← hfou_eq m]
    have hsum_j : Summable (fun n : Fin d → ℤ =>
        ‖latticeFreqND L n‖ ^ (2 * β) *
          ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (g_cont j) (latticeFreqND L n)‖ ^ 2) := by
      simpa only [hfou_eq] using hs2_sum j
    have hle_j : L ^ d * ∑' n : Fin d → ℤ,
        ‖latticeFreqND L n‖ ^ (2 * β) *
          ‖((L ^ d : ℝ) : ℂ)⁻¹ * 𝓕 (g_cont j) (latticeFreqND L n)‖ ^ 2 ≤ S_meas ^ 2 := by
      simpa only [hfou_eq] using hs2_le j
    exact (norm_spatialDFTND_sub_fourier_le (by omega : 1 ≤ d) hR hRL hβ hSm
      (hg_cont j) (hg_supp j) hsum_j hle_j hNs (y_noisy j) (hnoise_y j) hm).trans hεs_bd
  exact stage2LepskiiSensorSynthND_beyondBorn_oracle_rate_ND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub
    hRL η hβ_pos hSm hεs_pos hεs_le (spatialArrayToFreqTableND L N_s y_noisy) hs2_sum hs2_le hF_err

/-- **BEYOND-BORN 3D OUTGOING HELMHOLTZ REGULARITY-BLIND SPATIAL-ARRAY LEPSKII SYNTHESIS:**
applies directly to `multiAngleHelmholtz3DSystem` for arbitrarily strong non-resonant contrasts! -/
theorem norm_spatialArrayLepskiiSensorSynthND_sub_resolventForwardMap_3D_le
    {ι : Type*} [Fintype ι] (k_v : ι → ℝ) (θ_v : ι → R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L)
    (η : LInfR3 X) {β S_meas ε_x ε_s : ℝ} {N_s : ℕ}
    (hβ : (3 : ℝ) / 2 < β) (hSm : 0 ≤ S_meas)
    (hεs_pos : 0 < ε_s) (hεs_le : ε_s ≤ stage2LepskiiThresholdND 3 L β S_meas)
    (hNs : 2 * adaptiveLatticeOrder (stage2SensorHorizonND ε_s) + 1 ≤ N_s)
    (hεs_bd : spatialDFTAliasingConstND 3 β * L ^ (β + (3 : ℝ) / 2) * S_meas / (N_s : ℝ) ^ β +
      L ^ 3 * ε_x ≤ ε_s)
    (g_cont : ι → R3 → ℂ) (y_noisy : ι → (Fin 3 → Fin N_s) → ℂ) :
    let S := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
    let η_star := lInfToSupportedL2ND hX hR hXsub η
    let u := resolventTotalField S η_star
    (∀ j : ι, Continuous (g_cont j)) →
    (∀ j : ι, ∀ x : R3, R < ‖x‖ → g_cont j x = 0) →
    (∀ j : ι, g_cont j =ᵐ[volume] scatteredSourceFun (k_v j) (θ_v j) η_star (u j)) →
    (∀ j : ι, Summable (fun m : Fin 3 → ℤ =>
      ‖latticeFreqND L m‖ ^ (2 * β) *
        ‖((L ^ 3 : ℝ) : ℂ)⁻¹ *
          𝓕 (scatteredSourceFun (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L m)‖ ^ 2)) →
    (∀ j : ι, L ^ 3 * ∑' m : Fin 3 → ℤ,
      ‖latticeFreqND L m‖ ^ (2 * β) *
        ‖((L ^ 3 : ℝ) : ℂ)⁻¹ *
          𝓕 (scatteredSourceFun (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L m)‖ ^ 2 ≤
      S_meas ^ 2) →
    (∀ j : ι, ∀ p : Fin 3 → Fin N_s,
      ‖y_noisy j p - g_cont j (spatialGridPointND L N_s p)‖ ≤ ε_x) →
    ‖spatialArrayLepskiiSensorSynthND (by linarith only [hR, hRL] : 0 < L) Y hY N_s ε_s y_noisy -
        resolventForwardMap S η_star‖ ≤
      stage2LepskiiConstND 3 L β S_meas * ε_s ^ (2 * β / (2 * β + (3 : ℝ))) := by
  intro S η_star u hg_cont hg_supp hg_ae hs2_sum hs2_le hnoise_y
  have hL : 0 < L := by linarith only [hR, hRL]
  have hβ_pos : 0 < β := by linarith only [hβ]
  have hF_err : ∀ j : ι, ∀ m ∈ latticeCubeND 3 (adaptiveLatticeOrder (stage2SensorHorizonND ε_s)),
      ‖spatialArrayToFreqTableND L N_s y_noisy j (latticeFreqND L m) -
        𝓕 (scatteredSourceFun (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L m)‖ ≤ ε_s := by
    intro j m hm
    rw [spatialArrayToFreqTableND_latticeFreqND hL N_s y_noisy j m]
    have hfou_eq : ∀ n : Fin 3 → ℤ,
        𝓕 (g_cont j) (latticeFreqND L n) =
          𝓕 (scatteredSourceFun (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L n) := fun n =>
      fourier_congr_ae_bb (hg_ae j) (latticeFreqND L n)
    rw [← hfou_eq m]
    have hsum_j : Summable (fun n : Fin 3 → ℤ =>
        ‖latticeFreqND L n‖ ^ (2 * β) *
          ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (g_cont j) (latticeFreqND L n)‖ ^ 2) := by
      simpa only [hfou_eq] using hs2_sum j
    have hle_j : L ^ 3 * ∑' n : Fin 3 → ℤ,
        ‖latticeFreqND L n‖ ^ (2 * β) *
          ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (g_cont j) (latticeFreqND L n)‖ ^ 2 ≤ S_meas ^ 2 := by
      simpa only [hfou_eq] using hs2_le j
    exact (norm_spatialDFTND_sub_fourier_le (by omega : 1 ≤ 3) hR hRL (by simpa using hβ) hSm
      (hg_cont j) (hg_supp j) hsum_j hle_j hNs (y_noisy j) (hnoise_y j) hm).trans hεs_bd
  exact stage2LepskiiSensorSynthND_beyondBorn_oracle_rate_3D k_v θ_v hX Y hY hR hXsub hRL η
    hβ_pos hSm hεs_pos hεs_le (spatialArrayToFreqTableND L N_s y_noisy) hs2_sum hs2_le hF_err

end BeyondBornSpatialArraySynthesis

/-!
## Section 3: 100% Spatial-Point-Sensor-In, Triple-Adaptive, Beyond-Born Solvers (`∀ d ≥ 3` & 3D)
-/

section SpatialArrayBeyondBornEndToEnd

/-- **100% SPATIAL-POINT-SENSOR-IN, TRIPLE-ADAPTIVE, BEYOND-BORN STOP INDEX (`∀ d ≥ 3`):**
reads ONLY raw limited-aperture Stage-1 samples `A_noisy` and raw Stage-2 Cartesian spatial
point-sensor readings `y_noisy` (ZERO frequency-domain inputs, ZERO integrals, ZERO measurability,
ZERO `(α, S_H, β, S_meas, ρ₀)`, ZERO Born smallness)! -/
def spatialArrayBeyondBornStopIndexND {d : ℕ} {ι U : Type*} [Fintype ι]
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    (hd : 3 ≤ d) {R : ℝ} (hR : 0 < R) {X : Set (Rd d)} (hX : MeasurableSet X)
    (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    {k L M_η φ₁ φ₂ θ₁ θ₂ : ℝ} (hk : k ≠ 0) (hL : 0 < L)
    (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) (hM_η : 0 ≤ M_η) (δ : ℝ)
    (S : LippmannSchwingerSystem ℂ (SupportedL2 X hX) U (ι → L2R d))
    (K_bg : (ι → L2R d) →L[ℂ] SupportedL2 X hX) (R_db κ_db M_db ε_s δ_gn : ℝ)
    (N_s N_mat : ℕ) (A_noisy : Rd d → ℝ → ℝ → ℂ) (y_noisy : ι → (Fin d → Fin N_s) → ℂ) : ℕ :=
  beyondBornStopIndexND hd hR hX hk hL hφ hθ hM_η δ S K_bg R_db κ_db M_db δ_gn N_mat A_noisy
    (spatialArrayLepskiiSensorSynthND hL Y hY N_s ε_s y_noisy)

/-- **100% SPATIAL-POINT-SENSOR-IN, TRIPLE-ADAPTIVE, BEYOND-BORN GALERKIN DBIM RECONSTRUCTOR
(`∀ d ≥ 3`):**
combines Stage-1 limited-aperture Chebyshev–Lepskii (`A_noisy`), Stage-2 spatial-DFT Lepskii
synthesis (`y_noisy`), and Stage-2 beyond-Born Galerkin DBIM + observable Morozov stopping! -/
def spatialArrayBeyondBornReconND {d : ℕ} {ι U : Type*} [Fintype ι]
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    (hd : 3 ≤ d) {R : ℝ} (hR : 0 < R) {X : Set (Rd d)} (hX : MeasurableSet X)
    (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    {k L M_η φ₁ φ₂ θ₁ θ₂ : ℝ} (hk : k ≠ 0) (hL : 0 < L)
    (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) (hM_η : 0 ≤ M_η) (δ : ℝ)
    (S : LippmannSchwingerSystem ℂ (SupportedL2 X hX) U (ι → L2R d))
    (K_bg : (ι → L2R d) →L[ℂ] SupportedL2 X hX) (R_db κ_db M_db ε_s δ_gn : ℝ)
    (N_s N_mat : ℕ) (A_noisy : Rd d → ℝ → ℝ → ℂ)
    (y_noisy : ι → (Fin d → Fin N_s) → ℂ) : SupportedL2 X hX :=
  beyondBornPatchTwoStageReconND hd hR hX hk hL hφ hθ hM_η δ S K_bg R_db κ_db M_db δ_gn N_mat
    A_noisy (spatialArrayLepskiiSensorSynthND hL Y hY N_s ε_s y_noisy)

/-- **All-Dimension (`∀ d ≥ 3`) Spatial-Point-Sensor-In, Triple-Adaptive, Beyond-Born Guarantee:**
certifies for ANY arbitrarily strong non-resonant contrast `η : LInfRd d X` (ZERO Born smallness!)
that from raw finite spatial/patch arrays `(A_noisy, y_noisy)` alone:
1. Stage-1 background `η_bg` is non-resonant with distorted-Born left inverse `‖K_bg‖ ≤ 2 κ_*`;
2. Logarithmic Morozov halting `t_stop ≤ t₀`;
3. Strict membership `recon_stop ∈ V_{K(t_stop)}` AND certified non-resonance
   `IsUnit (1 - S.G recon_stop)`;
4. Strictly-in-patch Stage-1 sampling in `[φ₁, φ₂] × [θ₁, θ₂]` with polylogarithmic sample count;
5. Optimal beyond-Born linear accuracy `‖recon_stop - η_*‖ ≤ 8 κ_* (1 + 10 κ_* M_db) δ_gn`! -/
def SpatialArrayBeyondBornTripleAdaptiveGuaranteeND {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    (hL : 0 < L) {φ₁ φ₂ θ₁ θ₂ M_η : ℝ} (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) (hM_η : 0 ≤ M_η)
    (η : LInfRd d X) (K_star : (ι → L2R d) →L[ℂ] SupportedL2 X hX)
    (κ_star r_lock R_db M_db α S_H : ℝ) : Prop :=
  let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
  let η_star := lInfToSupportedL2ND hX hR hXsub η
  let u := resolventTotalField S η_star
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
  ∀ {β S_meas ε_x ε_s δ_gn : ℝ} (N_s N_mat : ℕ),
    (d : ℝ) / 2 < β → 0 ≤ S_meas → 0 < ε_s → ε_s ≤ stage2LepskiiThresholdND d L β S_meas →
    0 < δ_gn → 1 ≤ N_mat →
    2 * adaptiveLatticeOrder (stage2SensorHorizonND ε_s) + 1 ≤ N_s →
    spatialDFTAliasingConstND d β * L ^ (β + (d : ℝ) / 2) * S_meas / (N_s : ℝ) ^ β +
        L ^ d * ε_x ≤ ε_s →
    stage2LepskiiConstND d L β S_meas * ε_s ^ (2 * β / (2 * β + (d : ℝ))) ≤ δ_gn →
    20 * κ_star * δ_gn ≤ R_db / 2 →
  ∀ (g_cont : ι → Rd d → ℂ) (y_noisy : ι → (Fin d → Fin N_s) → ℂ),
    (∀ j : ι, Continuous (g_cont j)) →
    (∀ j : ι, ∀ x : Rd d, R < ‖x‖ → g_cont j x = 0) →
    (∀ j : ι, g_cont j =ᵐ[volume] scatteredSourceFunND (k_v j) (θ_v j) η_star (u j)) →
    (∀ j : ι, Summable (fun m : Fin d → ℤ =>
      ‖latticeFreqND L m‖ ^ (2 * β) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ *
          𝓕 (scatteredSourceFunND (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L m)‖ ^ 2)) →
    (∀ j : ι, L ^ d * ∑' m : Fin d → ℤ,
      ‖latticeFreqND L m‖ ^ (2 * β) *
        ‖((L ^ d : ℝ) : ℂ)⁻¹ *
          𝓕 (scatteredSourceFunND (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L m)‖ ^ 2 ≤
        S_meas ^ 2) →
    (∀ j : ι, ∀ p : Fin d → Fin N_s,
      ‖y_noisy j p - g_cont j (spatialGridPointND L N_s p)‖ ≤ ε_x) →
    let J := patchAdaptiveDyadicHorizonND d R k L φ₁ φ₂ θ₁ θ₂ δ
    let K_base := patchAdaptiveMaxLatticeOrderND d R k L φ₁ φ₂ θ₁ θ₂ δ
    let η_bg := beyondBornStage1BgND hd hR hX hk hL hφ hθ hM_η δ A_noisy
    let K_bg := forwardMapDerivLeftInv (distortedBornSystem S η_star) K_star (η_bg - η_star)
    let K_bal := patchAdaptiveGalerkinNoiseBalancedOrderND d R k L α S_H φ₁ φ₂ θ₁ θ₂
      (2 * κ_star) M_db δ δ_gn
    let ρ₀ := patchAdaptiveReconLogConstND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
      (Real.log (1 / δ)) ^ (-(2 * α / (5 * (2 * α + (d : ℝ)))))
    let t_stop := spatialArrayBeyondBornStopIndexND hd hR hX Y hY hk hL hφ hθ hM_η δ S K_bg
      R_db (2 * κ_star) M_db ε_s δ_gn N_s N_mat A_noisy y_noisy
    let recon_stop := spatialArrayBeyondBornReconND hd hR hX Y hY hk hL hφ hθ hM_η δ S K_bg
      R_db (2 * κ_star) M_db ε_s δ_gn N_s N_mat A_noisy y_noisy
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

/-- **FLAGSHIP ALL-DIMENSION (`∀ d ≥ 3`) 100% SPATIAL-POINT-SENSOR-IN, TRIPLE-ADAPTIVE,
BEYOND-BORN GALERKIN DBIM + OBSERVABLE MOROZOV SOLVER:**
fuses Step 29's Cartesian spatial-sensor-array DFT directly into Step 30's beyond-Born Galerkin
DBIM solver — ZERO Born smallness bound, ZERO frequency-domain inputs, ZERO integrals, ZERO
measurability on `(A_noisy, y_noisy)`, ZERO `(α, S_H, β, S_meas, ρ₀)`! -/
theorem spatialArray_beyondBorn_tripleAdaptive_ND {d : ℕ} {ι : Type*} [Fintype ι]
    (hd : 3 ≤ d) (k_v : ι → ℝ) (θ_v : ι → Rd d) {α_r R : ℝ}
    (hαr0 : 0 < α_r) (hαrd : 2 * α_r < (d : ℝ)) (hR : 0 < R)
    {X : Set (Rd d)} (hX : MeasurableSet X) (Y : ι → Set (Rd d)) (hY : ∀ j, MeasurableSet (Y j))
    (hXsub : X ⊆ Metric.closedBall (0 : Rd d) R) {k : ℝ} (hk : k ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {φ₁ φ₂ θ₁ θ₂ M_η : ℝ} (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) (hM_η : 0 ≤ M_η)
    (η : LInfRd d X) (hη : ‖η‖ ≤ M_η)
    (hunit_star : IsUnit (1 - (multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y
      hY hXsub).G (lInfToSupportedL2ND hX hR hXsub η)))
    (K_star : (ι → L2R d) →L[ℂ] SupportedL2 X hX)
    (hleft_star : ∀ x : SupportedL2 X hX,
      K_star (distortedBornDeriv (multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR
        hX Y hY hXsub) (lInfToSupportedL2ND hX hR hXsub η) x) = x)
    {κ_star : ℝ} (hK_le : ‖K_star‖ ≤ κ_star) (hκ_pos : 0 < κ_star) :
    ∃ (r_lock R_db M_db : ℝ), 0 < r_lock ∧ 0 < R_db ∧ 0 ≤ M_db ∧ r_lock ≤ R_db / 2 ∧
      ∀ {α S_H : ℝ}, 0 < α → 0 ≤ S_H →
        0 < patchAdaptiveTwoStageWarmStartThresholdND d X R k L M_η α S_H φ₁ φ₂ θ₁ θ₂
          (2 * r_lock) ∧
        SpatialArrayBeyondBornTripleAdaptiveGuaranteeND hd k_v θ_v hαr0 hαrd hR hX Y hY hXsub hk
          hRL (by linarith only [hR, hRL]) hφ hθ hM_η η K_star κ_star r_lock R_db M_db α S_H := by
  let S := multiAngleRieszNDSystem (by omega : 1 ≤ d) k_v θ_v hαr0 hαrd hR hX Y hY hXsub
  obtain ⟨r_lock, R_db, M_db, hrl, hRdb, hMdb, hrl_half, hmain⟩ :=
    global_cgo_to_beyondBorn_galerkinDbim_morozov_ND hd hX hR hXsub hk hRL hφ hθ hM_η S η hη
      hunit_star K_star hleft_star hK_le hκ_pos
  refine ⟨r_lock, R_db, M_db, hrl, hRdb, hMdb, hrl_half, fun {α S_H} hα hSH => ?_⟩
  obtain ⟨hth_pos, hguar⟩ := hmain hα hSH
  refine ⟨hth_pos, ?_⟩
  intro hsob_sum hsob_le δ hδ_pos hδ_le A_noisy hnoise β S_meas ε_x ε_s δ_gn N_s N_mat
    hβ hSm hεs_pos hεs_le hδ_gn hN_mat hNs hεs_bd hδ_bd h20κ g_cont y_noisy hg_cont hg_supp hg_ae
    hs2_sum hs2_le hnoise_y
  have hϕ_err : ‖spatialArrayLepskiiSensorSynthND (by linarith only [hR, hRL] : 0 < L) Y hY N_s ε_s
      y_noisy - resolventForwardMap S (lInfToSupportedL2ND hX hR hXsub η)‖ ≤ δ_gn :=
    (norm_spatialArrayLepskiiSensorSynthND_sub_resolventForwardMap_ND_le hd k_v θ_v hαr0 hαrd hR hX
      Y hY hXsub hRL η hβ hSm hεs_pos hεs_le hNs hεs_bd g_cont y_noisy hg_cont hg_supp hg_ae
      hs2_sum hs2_le hnoise_y).trans hδ_bd
  exact hguar hsob_sum hsob_le hδ_pos hδ_le A_noisy hnoise N_mat hN_mat
    (spatialArrayLepskiiSensorSynthND (by linarith only [hR, hRL] : 0 < L) Y hY N_s ε_s y_noisy)
    δ_gn hδ_gn h20κ hϕ_err

/-- **Literal 3D Outgoing Helmholtz Spatial-Point-Sensor-In, Triple-Adaptive, Beyond-Born
Guarantee (`ZERO Born Smallness!`):** -/
def Helmholtz3DSpatialArrayBeyondBornGuarantee {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    (hL : 0 < L) {φ₁ φ₂ θ₁ θ₂ M_η : ℝ} (hφ : φ₁ < φ₂) (hθp : θ₁ < θ₂) (hM_η : 0 ≤ M_η)
    (η : LInfR3 X) (K_star : (ι → L2R 3) →L[ℂ] SupportedL2 X hX)
    (κ_star r_lock R_db M_db α S_H : ℝ) : Prop :=
  let S := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
  let η_star := lInfToSupportedL2ND hX hR hXsub η
  let u := resolventTotalField S η_star
  Summable (fun m : Fin 3 → ℤ =>
    ‖latticeFreqND L m‖ ^ (2 * α) *
      ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) →
  (L ^ 3 * ∑' m : Fin 3 → ℤ,
    ‖latticeFreqND L m‖ ^ (2 * α) *
      ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤ S_H ^ 2) →
  ∀ {δ : ℝ}, 0 < δ →
    δ ≤ patchAdaptiveTwoStageWarmStartThresholdND 3 X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂ (2 * r_lock) →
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
  ∀ {β S_meas ε_x ε_s δ_gn : ℝ} (N_s N_mat : ℕ),
    (3 : ℝ) / 2 < β → 0 ≤ S_meas → 0 < ε_s → ε_s ≤ stage2LepskiiThresholdND 3 L β S_meas →
    0 < δ_gn → 1 ≤ N_mat →
    2 * adaptiveLatticeOrder (stage2SensorHorizonND ε_s) + 1 ≤ N_s →
    spatialDFTAliasingConstND 3 β * L ^ (β + (3 : ℝ) / 2) * S_meas / (N_s : ℝ) ^ β +
        L ^ 3 * ε_x ≤ ε_s →
    stage2LepskiiConstND 3 L β S_meas * ε_s ^ (2 * β / (2 * β + (3 : ℝ))) ≤ δ_gn →
    20 * κ_star * δ_gn ≤ R_db / 2 →
  ∀ (g_cont : ι → R3 → ℂ) (y_noisy : ι → (Fin 3 → Fin N_s) → ℂ),
    (∀ j : ι, Continuous (g_cont j)) →
    (∀ j : ι, ∀ x : R3, R < ‖x‖ → g_cont j x = 0) →
    (∀ j : ι, g_cont j =ᵐ[volume] scatteredSourceFun (k_v j) (θ_v j) η_star (u j)) →
    (∀ j : ι, Summable (fun m : Fin 3 → ℤ =>
      ‖latticeFreqND L m‖ ^ (2 * β) *
        ‖((L ^ 3 : ℝ) : ℂ)⁻¹ *
          𝓕 (scatteredSourceFun (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L m)‖ ^ 2)) →
    (∀ j : ι, L ^ 3 * ∑' m : Fin 3 → ℤ,
      ‖latticeFreqND L m‖ ^ (2 * β) *
        ‖((L ^ 3 : ℝ) : ℂ)⁻¹ *
          𝓕 (scatteredSourceFun (k_v j) (θ_v j) η_star (u j)) (latticeFreqND L m)‖ ^ 2 ≤
        S_meas ^ 2) →
    (∀ j : ι, ∀ p : Fin 3 → Fin N_s,
      ‖y_noisy j p - g_cont j (spatialGridPointND L N_s p)‖ ≤ ε_x) →
    let J := patchAdaptiveDyadicHorizonND 3 R k₀ L φ₁ φ₂ θ₁ θ₂ δ
    let K_base := patchAdaptiveMaxLatticeOrderND 3 R k₀ L φ₁ φ₂ θ₁ θ₂ δ
    let η_bg := beyondBornStage1BgND (le_refl 3) hR hX hk₀ hL hφ hθp hM_η δ A_noisy
    let K_bg := forwardMapDerivLeftInv (distortedBornSystem S η_star) K_star (η_bg - η_star)
    let K_bal := patchAdaptiveGalerkinNoiseBalancedOrderND 3 R k₀ L α S_H φ₁ φ₂ θ₁ θ₂
      (2 * κ_star) M_db δ δ_gn
    let ρ₀ := patchAdaptiveReconLogConstND 3 X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
      (Real.log (1 / δ)) ^ (-(2 * α / (5 * (2 * α + (3 : ℝ)))))
    let t_stop := spatialArrayBeyondBornStopIndexND (le_refl 3) hR hX Y hY hk₀ hL hφ hθp hM_η δ S
      K_bg R_db (2 * κ_star) M_db ε_s δ_gn N_s N_mat A_noisy y_noisy
    let recon_stop := spatialArrayBeyondBornReconND (le_refl 3) hR hX Y hY hk₀ hL hφ hθp hM_η δ S
      K_bg R_db (2 * κ_star) M_db ε_s δ_gn N_s N_mat A_noisy y_noisy
    (IsUnit (1 - S.G η_bg) ∧
      (∀ x : SupportedL2 X hX, K_bg (distortedBornDeriv S η_bg x) = x) ∧
      ‖K_bg‖ ≤ 2 * κ_star) ∧
    t_stop ≤ max (Nat.log 2 (K_bal + 1) + 1)
        (Nat.ceil (Real.log (ρ₀ / (4 * κ_star * δ_gn)) / Real.log 2)) ∧
    (Module.finrank ℂ (galerkinLatticeSubspaceND hX hL (stage2TowerOrder K_base t_stop)) ≤
        (2 * stage2TowerOrder K_base t_stop + 1) ^ 3 ∧
      recon_stop ∈ galerkinLatticeSubspaceND hX hL (stage2TowerOrder K_base t_stop) ∧
      IsUnit (1 - S.G recon_stop)) ∧
    ((((latticeCubeND 3 (adaptiveLatticeOrder J)).card *
          (patchGrid1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ * patchGrid2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) : ℕ) : ℝ) ≤
        patchAdaptiveTotalSamplesConstND 3 R k₀ L φ₁ φ₂ θ₁ θ₂ *
          (Real.log (1 / δ)) ^ ((8 + (3 : ℝ)) / 5) ∧
      (∀ j ℓ : ℕ,
        chebRealNode φ₁ φ₂ (patchGrid1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) j ∈ Set.Icc φ₁ φ₂ ∧
        chebRealNode θ₁ θ₂ (patchGrid2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) ℓ ∈ Set.Icc θ₁ θ₂)) ∧
    ‖recon_stop - η_star‖ ≤ 8 * κ_star * (1 + 10 * κ_star * M_db) * δ_gn

/-- **CROWN 3D PHYSICAL THEOREM — LITERAL 3D OUTGOING HELMHOLTZ PDE BEYOND BORN'S RADIUS +
100% SPATIAL-POINT-SENSOR-IN, TRIPLE-ADAPTIVE, BEYOND-BORN GALERKIN DBIM SOLVER:**
for ANY arbitrarily strong non-resonant left-invertible 3D scatterer `η : LInfR3 X` (ZERO Born
smallness!), simultaneously certifies:
1. **`Helmholtz3DBeyondBornPhysicalWavefieldCert`:** literal Lippmann–Schwinger integral equation +
   whole-space distributional 3D Helmholtz PDE + classical exterior 3D Helmholtz PDE + `O(r⁻²)`
   far-field + literal outgoing Sommerfeld radiation at `η_*` BEYOND Born's radius;
2. **`Helmholtz3DSpatialArrayBeyondBornGuarantee`:** 100% spatial-point-sensor-in `(A_noisy,
   y_noisy)` → finite-dim-out `V_{K(t_stop)}`, triple-adaptive (ZERO `α, S_H, β, S_meas, ρ₀`),
   beyond-Born Galerkin DBIM + Morozov solver hitting `≤ 8 κ_* (1 + 10 κ_* M_db) δ_gn` with
   certified non-resonance `IsUnit (1 - S.G recon_stop)`! -/
theorem helmholtz3D_spatialArray_beyondBorn_tripleAdaptive_recon {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) (hθ : ∀ j, ‖θ_v j‖ = 1)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {φ₁ φ₂ θ₁ θ₂ M_η : ℝ} (hφ : φ₁ < φ₂) (hθp : θ₁ < θ₂) (hM_η : 0 ≤ M_η)
    (η : LInfR3 X) (hη : ‖η‖ ≤ M_η)
    (hunit_star : IsUnit (1 - (multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub).G
      (lInfToSupportedL2ND hX hR hXsub η)))
    (K_star : (ι → L2R 3) →L[ℂ] SupportedL2 X hX)
    (hleft_star : ∀ x : SupportedL2 X hX,
      K_star (distortedBornDeriv (multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub)
        (lInfToSupportedL2ND hX hR hXsub η) x) = x)
    {κ_star : ℝ} (hK_le : ‖K_star‖ ≤ κ_star) (hκ_pos : 0 < κ_star) :
    Helmholtz3DBeyondBornPhysicalWavefieldCert k_v θ_v hX Y hY hR hXsub
        (lInfToSupportedL2ND hX hR hXsub η) ∧
      ∃ (r_lock R_db M_db : ℝ), 0 < r_lock ∧ 0 < R_db ∧ 0 ≤ M_db ∧ r_lock ≤ R_db / 2 ∧
        ∀ {α S_H : ℝ}, 0 < α → 0 ≤ S_H →
          0 < patchAdaptiveTwoStageWarmStartThresholdND 3 X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂
            (2 * r_lock) ∧
          Helmholtz3DSpatialArrayBeyondBornGuarantee k_v θ_v hX Y hY hR hXsub hk₀ hRL
            (by linarith only [hR, hRL]) hφ hθp hM_η η K_star κ_star r_lock R_db M_db α S_H := by
  let S := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
  refine ⟨helmholtz3DBeyondBornPhysicalWavefieldCert_of_isUnit k_v θ_v hθ hX Y hY hR hXsub
      hunit_star, ?_⟩
  obtain ⟨r_lock, R_db, M_db, hrl, hRdb, hMdb, hrl_half, hmain⟩ :=
    global_cgo_to_beyondBorn_galerkinDbim_morozov_ND (le_refl 3) hX hR hXsub hk₀ hRL hφ hθp hM_η
      S η hη hunit_star K_star hleft_star hK_le hκ_pos
  refine ⟨r_lock, R_db, M_db, hrl, hRdb, hMdb, hrl_half, fun {α S_H} hα hSH => ?_⟩
  obtain ⟨hth_pos, hguar⟩ := hmain hα hSH
  refine ⟨hth_pos, ?_⟩
  intro hsob_sum hsob_le δ hδ_pos hδ_le A_noisy hnoise β S_meas ε_x ε_s δ_gn N_s N_mat
    hβ hSm hεs_pos hεs_le hδ_gn hN_mat hNs hεs_bd hδ_bd h20κ g_cont y_noisy hg_cont hg_supp hg_ae
    hs2_sum hs2_le hnoise_y
  have hϕ_err : ‖spatialArrayLepskiiSensorSynthND (by linarith only [hR, hRL] : 0 < L) Y hY N_s ε_s
      y_noisy - resolventForwardMap S (lInfToSupportedL2ND hX hR hXsub η)‖ ≤ δ_gn :=
    (norm_spatialArrayLepskiiSensorSynthND_sub_resolventForwardMap_3D_le k_v θ_v hX Y hY hR hXsub
      hRL η hβ hSm hεs_pos hεs_le hNs hεs_bd g_cont y_noisy hg_cont hg_supp hg_ae hs2_sum hs2_le
      hnoise_y).trans hδ_bd
  exact hguar hsob_sum hsob_le hδ_pos hδ_le A_noisy hnoise N_mat hN_mat
    (spatialArrayLepskiiSensorSynthND (by linarith only [hR, hRL] : 0 < L) Y hY N_s ε_s y_noisy)
    δ_gn hδ_gn h20κ hϕ_err

end SpatialArrayBeyondBornEndToEnd

end MathlibExt.Analysis.Scattering.SpatialArrayBeyondBornDBIMTomographyND
