/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
public import MathlibExt.Analysis.Scattering.FullyDiscreteLimitedApertureAdaptiveReconND

/-!
# Literal 3D Outgoing Helmholtz PDE: Limited-Aperture, Integral-Free, Regularity-Blind,
100% Finite-Dimensional Galerkin Nonlinear Diffraction Tomography

Track A Central Spine **Step 25**: anchors the full integral-free, measurability-free,
regularity-blind (unknown `α`, unknown `S_H`), 100% finite-dimensional (`ZERO Ring.inverse`)
two-stage Galerkin solver of Steps 20–24 directly onto the **literal 3D outgoing Helmholtz
Lippmann–Schwinger PDE system** `multiAngleHelmholtz3DSystem` with exact physical Green's kernel
`G_k(z) = exp(i k ‖z‖) / (4 π ‖z‖)`.

## Main Results

1. **Literal 3D Physical Wavefield Certificate (`Helmholtz3DPhysicalWavefieldCert`):**
   simultaneously certifies for every view `j : ι` of `multiAngleHelmholtz3DSystem`:
   - **(1)** Literal 3D Lippmann–Schwinger volume-integral equation a.e. on `X`;
   - **(2)** Literal **whole-space distributional 3D Helmholtz PDE** `(Δ + k_j²(1 + η_*)) u_j = 0`
     against EVERY Schwartz test function `φ ∈ 𝓢(ℝ³, ℂ)`;
   - **(3)** Literal **classical exterior 3D Helmholtz PDE** `(Δ + k_j²) u_j = 0` at every
     exterior point `‖x₀‖ > R`;
   - **(4)** Exact `O(r⁻²)` outgoing 3D far-field expansion AND literal **outgoing Sommerfeld
     radiation condition** `lim_{r → ∞} r (∂_r uˢ_j(rω) - i k_j uˢ_j(rω)) = 0` for every `ω ∈ S²`.
2. **Full-Sphere Regularity-Blind Stage 1 → 100% Finite-Dim 3D Helmholtz Galerkin (`Section 1`):**
   - `helmholtz3DAdaptiveGalerkinRecon`, `helmholtz3D_adaptiveLepskii_galerkin_recon`, and
     `helmholtz3D_adaptiveLepskii_optimal_linear_floor`: achieves `Helmholtz3DPhysicalWavefieldCert`
     and the **pure optimal linear noise floor `≤ 10 κ δ_gn`** inside `V_{K₂*}`
     (`finrank ℂ V_{K₂*} ≤ (2 K₂* + 1)³`, explicit physical constant `1 + 8 κ`, ZERO `Ring.inverse`,
     ZERO continuous integrals, ZERO measurability, ZERO `(α, S_H)` in Stage 1)!
3. **100% Limited-Aperture Patch `[φ₁, φ₂] × [θ₁, θ₂] ⊂ S²` → 100% Finite-Dim 3D Helmholtz
   Galerkin (`Section 2`):**
   - `helmholtz3DPatchAdaptiveGalerkinRecon`, `helmholtz3D_patchAdaptiveLepskii_galerkin_recon`,
     and `helmholtz3D_patchAdaptiveLepskii_optimal_linear_floor`: achieves ALL FOUR realism
     properties + `Helmholtz3DPhysicalWavefieldCert` + pure optimal linear floor `≤ 10 κ δ_gn`
     reading Stage-1 data ONLY at `O((log(1 / δ))^{11/5})` Chebyshev nodes strictly inside any
     arbitrary nonempty detector patch `[φ₁, φ₂] × [θ₁, θ₂] ⊂ S²`!
4. **Zero-Abstract-Hypothesis Pillar #6B Cohen FUP + Constructive Smooth Two-View Blind-Cone
   Super-Ewald 3D Witness (`Section 3`):**
   - `exists_smooth_periodicSobolev_ball_witness_3D`: constructs a strictly nonzero smooth
     `C_c^∞(B_r)` scatterer inside ANY prescribed `L^∞` and `L²` basin with finite periodic
     `H^α(Q_L)` lattice Sobolev energy.
   - `helmholtz3D_fup_patchAdaptive_galerkin_superResolution`: couples Pillar #6B Cohen FUP
     directly onto `multiAngleHelmholtz3DSystem` with zero abstract contraction assumptions.
   - `helmholtz3D_twoView_blindCone_patchAdaptive_galerkin_capstone`: constructive non-vacuous
     two-view half-space blind-cone super-Ewald 3D witness where NEITHER single view is bounded,
     `jointMask Y = superEwaldMask3D (maxWavenumber k_v)` lies 100% outside BOTH Ewald spheres,
     and a strictly nonzero smooth `C_c^∞(X)` scatterer inhabits the full PDE + radiation +
     limited-aperture regularity-blind finite-dimensional Galerkin `≤ 10 κ δ_gn` basin!
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.Helmholtz3DFullyDiscreteAdaptiveRecon

open MeasureTheory Set Filter Topology FourierTransform Metric _root_.InnerProductSpace Laplacian
open scoped ENNReal NNReal ComplexConjugate Pointwise RealInnerProductSpace SchwartzMap

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.SuperEwaldWitnesses
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGOND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.ConstructiveRealSphereFourierReconND
open MathlibExt.Analysis.Scattering.DiscreteSampleDFTRealSphereReconND
open MathlibExt.Analysis.Scattering.TwoStageGlobalToGaussNewtonReconND
open MathlibExt.Analysis.Scattering.ConstructiveLimitedApertureChebyshevDFTReconND
open MathlibExt.Analysis.Scattering.FullyDiscreteFiniteSumReconND
open MathlibExt.Analysis.Scattering.FiniteDimGalerkinGaussNewtonReconND
open MathlibExt.Analysis.Scattering.AdaptiveLepskiiParameterSelectionND
open MathlibExt.Analysis.Scattering.FullyDiscreteLimitedApertureAdaptiveReconND

/-!
## Section 0: Literal 3D Outgoing Helmholtz PDE & Radiation Certificate
-/

section PhysicalWavefieldCertificate

/-- **Literal 3D Outgoing Helmholtz Physical Wavefield Certificate:**
certifies simultaneously for EVERY illumination view `j : ι` of `multiAngleHelmholtz3DSystem`:
1. Literal 3D outgoing Helmholtz Lippmann–Schwinger volume-integral equation a.e. on `X`;
2. Literal **whole-space distributional 3D Helmholtz PDE** `(Δ + k_j²(1 + η_*)) u_j = 0` against
   EVERY Schwartz test function `φ ∈ 𝓢(ℝ³, ℂ)`;
3. Literal **classical exterior 3D Helmholtz PDE** `(Δ + k_j²) u_j = 0` at every `‖x₀‖ > R`;
4. Exact `O(r⁻²)` outgoing 3D far-field expansion AND literal **outgoing Sommerfeld radiation**
   `lim_{r → ∞} r (∂_r uˢ_j(rω) - i k_j uˢ_j(rω)) = 0` in every direction `ω ∈ S²`! -/
def Helmholtz3DPhysicalWavefieldCert {ι : Type*} [Fintype ι] (k_v : ι → ℝ) (θ_v : ι → R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η_star : SupportedL2 X hX) : Prop :=
  let S := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
  let u := S.totalField η_star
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

/-- Every contrast `η_star` inside the Neumann-resolvable Lippmann–Schwinger ball
`‖S.G‖ * ‖η_star‖ < 1` automatically satisfies `Helmholtz3DPhysicalWavefieldCert`. -/
theorem helmholtz3DPhysicalWavefieldCert_of_norm_lt_one {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) (hθ : ∀ j, ‖θ_v j‖ = 1)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {η_star : SupportedL2 X hX}
    (hGη_lt1 : ‖(multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub).G‖ * ‖η_star‖ < 1) :
    Helmholtz3DPhysicalWavefieldCert k_v θ_v hX Y hY hR hXsub η_star := by
  let S := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
  have hls : ∀ j : ι, ∀ᵐ x ∂((volume : Measure R3).restrict X),
      S.totalField η_star j x =
        totalWavefield3D (k_v j) (θ_v j) η_star (S.totalField η_star j) x := fun j => by
    have hLS : S.totalField η_star = S.u₀ + S.G η_star (S.totalField η_star) :=
      S.lippmannSchwinger_eq hGη_lt1
    have hLSj : S.totalField η_star j =
        incidentPlaneWave (k_v j) (θ_v j) X +
          helmholtzVolumeOp (k_v j) hX hR hXsub η_star (S.totalField η_star j) := by
      have h := congrFun hLS j
      simpa [S, multiAngleHelmholtz3DSystem, multiAngleIncidentWave, multiAngleVolumeBilin_apply,
        helmholtzVolumeBilin_apply] using h
    have hadd := Lp.coeFn_add (incidentPlaneWave (k_v j) (θ_v j) X)
      (helmholtzVolumeOp (k_v j) hX hR hXsub η_star (S.totalField η_star j))
    rw [← hLSj] at hadd
    filter_upwards [hadd, incidentPlaneWave_coeFn (k_v j) (θ_v j) X,
      helmholtzVolumeOp_coeFn (k_v j) hX hR hXsub η_star (S.totalField η_star j)]
      with x hx1 hx2 hx3
    rw [hx1, Pi.add_apply, hx2, hx3]
    rfl
  refine ⟨hls, fun j φ =>
      helmholtz_lippmannSchwinger_distributional_pde (k_v j) (hθ j) hR hXsub (hls j) φ,
    fun j x₀ hx₀ =>
      helmholtz_totalWavefield3D_exterior (k_v j) (hθ j) hR hXsub η_star _ hx₀,
    fun j ω hω => ⟨?_, tendsto_sommerfeld_radiation_3D (k_v j) hR hXsub η_star
      (S.totalField η_star j) hω⟩⟩
  let C : ℝ := (k_v j) ^ 2 * (2 * R + |k_v j| * R ^ 2) * Real.sqrt (volume X).toReal /
    (4 * Real.pi) * ‖η_star‖ * ‖S.totalField η_star j‖
  have hlim_zero : Tendsto (fun r : ℝ => C * r⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul C
  refine squeeze_zero_norm' ?_ hlim_zero
  filter_upwards [eventually_ge_atTop (2 * R)] with r hr
  have hr_pos : 0 < r := by linarith
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
  have hbd := norm_helmholtzVolumeRaw_sub_farField_le (k_v j) hR hXsub η_star
    (S.totalField η_star j) hω hr
  calc r * ‖helmholtzVolumeRaw (k_v j) η_star (S.totalField η_star j) (r • ω) -
          Complex.exp (Complex.I * (k_v j : ℂ) * (r : ℂ)) / (r : ℂ) *
            farFieldAmplitude3D (k_v j) η_star (S.totalField η_star j) ω‖
      ≤ r * ((k_v j) ^ 2 * (2 * R + |k_v j| * R ^ 2) * Real.sqrt (volume X).toReal /
          (4 * Real.pi * r ^ 2) * ‖η_star‖ * ‖S.totalField η_star j‖) :=
        mul_le_mul_of_nonneg_left hbd hr_pos.le
    _ = C * r⁻¹ := by
        dsimp only [C]
        field_simp [hr_pos.ne', Real.pi_pos.ne']

private theorem helmholtz3D_MD_le_four {ι : Type*} [Fintype ι] (k_v : ι → ℝ) (θ_v : ι → R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) :
    let S := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
    4 * ‖S.M‖ * ‖S.u₀‖ ≤ 4 := by
  intro S
  have hM : ‖S.M‖ ≤ 1 := norm_multiAngleMeasBilin_le_one k_v θ_v hX Y hY
  have hu : ‖S.u₀‖ ≤ 1 := norm_multiAngleIncidentWave_le_one k_v θ_v X
  have hMu : ‖S.M‖ * ‖S.u₀‖ ≤ 1 := by
    calc ‖S.M‖ * ‖S.u₀‖ ≤ 1 * 1 := mul_le_mul hM hu (norm_nonneg S.u₀) zero_le_one
      _ = 1 := one_mul 1
  linarith

private theorem mul_lt_one_of_le_half_min_inv (g R_b0 x : ℝ) (hg : 0 ≤ g)
    (hx : x ≤ min R_b0 (1 / (g + 1)) / 2) : g * x < 1 := by
  have h1 : x ≤ 1 / (2 * (g + 1)) := by
    have h2 : min R_b0 (1 / (g + 1)) / 2 ≤ (1 / (g + 1)) / 2 :=
      div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    calc x ≤ min R_b0 (1 / (g + 1)) / 2 := hx
      _ ≤ (1 / (g + 1)) / 2 := h2
      _ = 1 / (2 * (g + 1)) := by rw [div_div, mul_comm (g + 1) 2]
  have hden : 0 < 2 * (g + 1) := by positivity
  calc g * x ≤ g * (1 / (2 * (g + 1))) := mul_le_mul_of_nonneg_left h1 hg
    _ = g / (2 * (g + 1)) := by rw [mul_one_div]
    _ < 1 := by rw [div_lt_one hden]; linarith only [hg]

end PhysicalWavefieldCertificate

/-!
## Section 1: Literal 3D Helmholtz PDE + Full-Sphere Regularity-Blind Lepskii → Finite-Dim Galerkin
-/

section Helmholtz3DFullSphereAdaptiveGalerkin

/-- **Explicit 100% Finite-Dimensional, Integral-Free, Regularity-Blind Two-Stage 3D Outgoing
Helmholtz Reconstructor (Full-Sphere Stage 1 → Finite-Dim Galerkin Stage 2, `ZERO Ring.inverse`):**
Stage 1 runs `adaptiveLepskiiClosedFormReconND (d := 3)` (ZERO `α`, ZERO `S_H`, ZERO integrals,
ZERO measurability); Stage 2 runs `galerkinGaussNewtonIter` directly on
`multiAngleHelmholtz3DSystem` inside `V_{K₂}` (`dim ≤ (2 K₂ + 1)³`) using ONLY the `N_mat`-term
polynomial matrix solver! -/
def helmholtz3DAdaptiveGalerkinRecon {ι : Type*} [Fintype ι] (k_v : ι → ℝ) (θ_v : ι → R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    {k₀ L M_η : ℝ} (hk₀ : k₀ ≠ 0) (hL : 0 < L) (hM_η : 0 ≤ M_η) (δ : ℝ)
    (K₂ N_mat : ℕ) (A_noisy : R3 → ℝ → ℝ → ℂ) (ϕ_data : ι → L2R 3) (n : ℕ) :
    SupportedL2 X hX :=
  let S := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
  let K_pg := multiAnglePapoulisGerchbergCLM hX Y hY hT
  let P_K2 := galerkinLatticeProjND hX hL K₂
  let η_coarse := projectToSupportedL2 hX
    (adaptiveLepskiiClosedFormReconND (le_refl 3) X hR hk₀ hL hM_η δ A_noisy)
  galerkinGaussNewtonIter S K_pg P_K2 N_mat ϕ_data η_coarse n

/-- **END-TO-END LITERAL 3D HELMHOLTZ PDE + FULL-SPHERE REGULARITY-BLIND LEPSKII → 100% FINITE-
DIMENSIONAL GALERKIN THEOREM:**
simultaneously certifies for EVERY unknown `α > 0`, `S_H ≥ 0`, EVERY `K₂ ≥ K_max(δ)`, and EVERY
`N_mat ≥ 1`:
1. `Helmholtz3DPhysicalWavefieldCert` (literal Lippmann–Schwinger + whole-space distributional PDE
   + classical exterior PDE + `O(r⁻²)` far-field + outgoing Sommerfeld radiation for EVERY view);
2. `finrank ℂ V_{K₂} ≤ (2 K₂ + 1)³` and `∀ n, recon n ∈ V_{K₂}` (`ZERO Ring.inverse`!);
3. `O((log(1 / δ))^{5/2})` Stage-1 discrete samples + automatic basin capture `‖recon 0 - η_*‖ ≤
   ρ₀ ≤ R_b / 2` (ZERO `α`, ZERO `S_H`, ZERO integrals, ZERO measurability!);
4. Uniform all-`n` contraction to explicit physical floor `2 (1 + 8 κ) ε_{K₂} + 4 κ δ_gn` and
   `O(log(1 / floor))` hitting `3 (1 + 8 κ) ε_{K₂} + 6 κ δ_gn`! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem helmholtz3D_adaptiveLepskii_galerkin_recon {ι : Type*} [Fintype ι] [Nonempty ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) (hθ : ∀ j, ‖θ_v j‖ = 1)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {M_η : ℝ} (hM_η : 0 ≤ M_η) :
    let S := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
    let κ := Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹
    let hL : 0 < L := by linarith
    ∃ R_b : ℝ, 0 < R_b ∧
      ∀ {α S_H : ℝ}, 0 < α → 0 ≤ S_H →
        0 < adaptiveTwoStageWarmStartThresholdND 3 X R k₀ L M_η α S_H R_b ∧
        ∀ (η : LInfRd 3 X), ‖η‖ ≤ M_η →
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
              δ ≤ adaptiveTwoStageWarmStartThresholdND 3 X R k₀ L M_η α S_H R_b →
            ∀ (A_noisy : R3 → ℝ → ℝ → ℂ),
              (∀ (hs : 0 < realSphereReconScaleND R k₀ δ),
                ∀ m ∈ latticeCubeND 3 (adaptiveLatticeOrder (adaptiveDyadicHorizonND 3 R k₀ L δ)),
                ∀ j ∈ Finset.range (dftGrid1ND R k₀ δ), ∀ ℓ ∈ Finset.range (dftGrid2ND R k₀ δ),
                  ‖A_noisy (latticeFreqND L m) (dftNode (dftGrid1ND R k₀ δ) j)
                      (dftNode (dftGrid2ND R k₀ δ) ℓ) -
                    scatteringAmpRealND k₀ η
                      (cgoWavefieldL2ND (le_refl 3) hX hR hXsub ((2 * Real.pi) • latticeFreqND L m)
                        k₀ η hs hRL)
                      (sphereRealPointND (le_refl 3)
                        (cgoFrameND (le_refl 3) ((2 * Real.pi) • latticeFreqND L m))
                        (dftNode (dftGrid1ND R k₀ δ) j) (dftNode (dftGrid2ND R k₀ δ) ℓ))‖ ≤ δ) →
            ∀ (K₂ N_mat : ℕ),
              adaptiveMaxLatticeOrderND 3 R k₀ L δ ≤ K₂ → 1 ≤ N_mat →
            ∀ (ϕ_δ : ι → L2R 3) (δ_gn : ℝ),
              0 ≤ δ_gn →
              2 * (1 + 8 * κ) * (L ^ α * S_H / ((K₂ + 1 : ℕ) : ℝ) ^ α) + 4 * κ * δ_gn ≤ R_b / 2 →
              ‖ϕ_δ - S.forwardMap (lInfToSupportedL2ND hX hR hXsub η)‖ ≤ δ_gn →
              let J := adaptiveDyadicHorizonND 3 R k₀ L δ
              let ρ₀ := adaptiveReconLogConstND 3 X R k₀ L M_η α S_H *
                (Real.log (1 / δ)) ^ (-(α / (2 * α + (3 : ℝ))))
              let η_star := lInfToSupportedL2ND hX hR hXsub η
              let ε_K2 := L ^ α * S_H / ((K₂ + 1 : ℕ) : ℝ) ^ α
              let floor := (1 + 8 * κ) * ε_K2 + 2 * κ * δ_gn
              let recon := helmholtz3DAdaptiveGalerkinRecon k_v θ_v hX Y hY hR hXsub
                (hnorm.trans_lt hα1) hk₀ hL hM_η δ K₂ N_mat A_noisy ϕ_δ
              (Module.finrank ℂ (galerkinLatticeSubspaceND hX hL K₂) ≤ (2 * K₂ + 1) ^ 3 ∧
                ∀ n : ℕ, recon n ∈ galerkinLatticeSubspaceND hX hL K₂) ∧
              ((((latticeCubeND 3 (adaptiveLatticeOrder J)).card *
                    (dftGrid1ND R k₀ δ * dftGrid2ND R k₀ δ) : ℕ) : ℝ) ≤
                  adaptiveTotalSamplesConstND 3 R k₀ L * (Real.log (1 / δ)) ^ (5 / 2 : ℝ) ∧
                ‖recon 0 - η_star‖ ≤ ρ₀ ∧ ρ₀ ≤ R_b / 2) ∧
              (∀ n : ℕ, ‖recon n - η_star‖ ≤
                  (1 / 2 : ℝ) ^ n * ρ₀ + 2 * (1 + 8 * κ) * ε_K2 + 4 * κ * δ_gn) ∧
              (0 < floor → ∀ n : ℕ,
                Nat.ceil (Real.log (ρ₀ / floor) / Real.log 2) ≤ n →
                ‖recon n - η_star‖ ≤ 3 * (1 + 8 * κ) * ε_K2 + 6 * κ * δ_gn)) := by
  intro S κ hL
  have hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1 :=
    hnorm.trans_lt hα1
  let K_pg := multiAnglePapoulisGerchbergCLM hX Y hY hT
  have hleft : ∀ x : SupportedL2 X hX, K_pg (S.firstBorn x) = x :=
    multiAnglePapoulisGerchbergCLM_leftInverse k_v θ_v hX Y hY hR hXsub hT
  have hK_le : ‖K_pg‖ ≤ κ := norm_multiAnglePapoulisGerchbergCLM_le hX Y hY hnorm hα1
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have h1α : 0 < 1 - α_fup := sub_pos.mpr hα1
    positivity
  let m_norm : ℝ := 4 * ‖S.M‖ * ‖S.u₀‖
  have hMD_le : m_norm ≤ 4 := helmholtz3D_MD_le_four k_v θ_v hX Y hY hR hXsub
  obtain ⟨R_b0, hRb0_pos, href⟩ :=
    exists_galerkinGaussNewton_warmStart_refinement S K_pg hleft hK_le
  let g_norm : ℝ := ‖S.G‖
  have hg_nn : 0 ≤ g_norm := norm_nonneg S.G
  let R_b : ℝ := min R_b0 (1 / (g_norm + 1))
  have hRb_pos : 0 < R_b := lt_min hRb0_pos (div_pos one_pos (by linarith only [hg_nn]))
  have hRb_le_b0 : R_b ≤ R_b0 := min_le_left _ _
  refine ⟨R_b, hRb_pos, fun {α S_H} hα hSH =>
    ⟨adaptiveTwoStageWarmStartThresholdND_pos 3 X R k₀ L M_η α S_H R_b, ?_⟩⟩
  intro η hη hη_half
  have hGη_lt1 : ‖S.G‖ * ‖lInfToSupportedL2ND hX hR hXsub η‖ < 1 :=
    mul_lt_one_of_le_half_min_inv g_norm R_b0 _ hg_nn hη_half
  refine ⟨helmholtz3DPhysicalWavefieldCert_of_norm_lt_one k_v θ_v hθ hX Y hY hR hXsub hGη_lt1, ?_⟩
  intro hsob_sum hsob_le δ hδ_pos hδ_le A_noisy hnoise K₂ N_mat hK_le' hN_mat ϕ_δ δ_gn hδ_gn
    hfl_half hgn_noise J ρ₀ η_star ε_K2 floor recon
  have hδ_ad : δ ≤ adaptiveLepskiiThresholdND 3 X R k₀ L M_η α S_H := hδ_le.trans (min_le_left _ _)
  obtain ⟨hcomp, hL2⟩ := adaptiveLepskiiClosedFormReconND_oracle_rate (le_refl 3) hX hR hXsub hk₀
    hRL η hM_η hη hα hSH hsob_sum hsob_le hδ_pos hδ_ad A_noisy hnoise
  have hcomp' : (((latticeCubeND 3 (adaptiveLatticeOrder J)).card *
        (dftGrid1ND R k₀ δ * dftGrid2ND R k₀ δ) : ℕ) : ℝ) ≤
      adaptiveTotalSamplesConstND 3 R k₀ L * (Real.log (1 / δ)) ^ (5 / 2 : ℝ) := by
    convert hcomp using 2
    norm_num
  let η_coarse := projectToSupportedL2 hX
    (adaptiveLepskiiClosedFormReconND (le_refl 3) X hR hk₀ hL hM_η δ A_noisy)
  have hjhat_le :
      adaptiveLatticeOrder (adaptiveLepskiiIndexND (le_refl 3) X hR hk₀ hL hM_η δ A_noisy) ≤ K₂ :=
    (adaptiveLatticeOrder_le_max_of_le_horizon
      (adaptiveLepskiiIndexND_le_horizon (le_refl 3) X hR hk₀ hL hM_η δ A_noisy)).trans hK_le'
  have hfix : galerkinLatticeProjND hX hL K₂ η_coarse = η_coarse := by
    dsimp only [η_coarse, adaptiveLepskiiClosedFormReconND, adaptiveCandidateReconND]
    exact galerkinLatticeProjND_stage1_eq_self (le_refl 3) hX hL k₀ _ hjhat_le _ _ A_noisy
  have hinit_raw : ‖η_coarse - η_star‖ ≤ ρ₀ :=
    (norm_projectToSupportedL2_sub_lInfToSupportedL2ND_le hX hR hXsub _ η).trans hL2
  have hinit : ‖galerkinLatticeProjND hX hL K₂ η_coarse - η_star‖ ≤ ρ₀ := by
    rwa [hfix]
  have hρ₀_le : ρ₀ ≤ R_b / 2 :=
    adaptiveReconLogConstND_mul_rpow_le_half_Rb X hR hk₀ hL hM_η hα hSH hRb_pos hδ_pos hδ_le
  have hproj_err : ‖η_star - galerkinLatticeProjND hX hL K₂ η_star‖ ≤ ε_K2 :=
    norm_sub_galerkinLatticeProjND_le hX hR hXsub hRL η hα hSH hsob_sum hsob_le K₂
  have hεK2_nn : 0 ≤ ε_K2 := by
    dsimp only [ε_K2]
    have hK21 : 0 < ((K₂ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K₂)
    positivity
  have h1MD_le : 1 + 2 * κ * m_norm ≤ 1 + 8 * κ := by
    have hmul : 2 * κ * m_norm ≤ 2 * κ * 4 := mul_le_mul_of_nonneg_left hMD_le (by positivity)
    linarith only [hmul]
  have hfl_b0 : 2 * (1 + 2 * κ * m_norm) * ε_K2 + 4 * κ * δ_gn ≤ R_b0 / 2 := by
    have hm := mul_le_mul_of_nonneg_right h1MD_le hεK2_nn
    have hrb := div_le_div_of_nonneg_right hRb_le_b0 zero_le_two
    linarith only [hm, hfl_half, hrb]
  obtain ⟨hinv, hrate_raw, _⟩ := href (galerkinLatticeProjND hX hL K₂)
    (galerkinLatticeProjND_idem hX hL K₂) (norm_galerkinLatticeProjND_le_one hX hL K₂)
    N_mat hN_mat η_star η_coarse ρ₀ ε_K2 δ_gn ϕ_δ hεK2_nn hδ_gn
    (hη_half.trans (div_le_div_of_nonneg_right hRb_le_b0 zero_le_two))
    hinit (hρ₀_le.trans (div_le_div_of_nonneg_right hRb_le_b0 zero_le_two))
    hproj_err hgn_noise hfl_b0
  have hmem_all : ∀ n : ℕ, recon n ∈ galerkinLatticeSubspaceND hX hL K₂ := fun n => by
    dsimp only [recon, helmholtz3DAdaptiveGalerkinRecon]
    exact (galerkinLatticeSubspaceND hX hL K₂).starProjection_eq_self_iff.mp (hinv n)
  have hrate : ∀ n : ℕ, ‖recon n - η_star‖ ≤
      (1 / 2 : ℝ) ^ n * ρ₀ + 2 * (1 + 8 * κ) * ε_K2 + 4 * κ * δ_gn := fun n => by
    dsimp only [recon, helmholtz3DAdaptiveGalerkinRecon]
    refine (hrate_raw n).trans ?_
    have hm := mul_le_mul_of_nonneg_right h1MD_le hεK2_nn
    linarith only [hm]
  refine ⟨⟨finrank_galerkinLatticeSubspaceND_le hX hL K₂, hmem_all⟩,
    ⟨hcomp', ?_, hρ₀_le⟩, hrate, fun hfl_pos n hn => ?_⟩
  · dsimp only [recon, helmholtz3DAdaptiveGalerkinRecon, galerkinGaussNewtonIter]
    exact hinit
  · have hρ₀_nn : 0 ≤ ρ₀ := (norm_nonneg _).trans hinit
    have hhalf := half_pow_mul_le_of_ceil_log2 hρ₀_nn hfl_pos hn
    refine (hrate n).trans ?_
    dsimp only [floor] at hhalf
    linarith only [hhalf]

/-- **COROLLARY — LITERAL 3D HELMHOLTZ PDE + FULL-SPHERE REGULARITY-BLIND LEPSKII → FINITE-DIM
GALERKIN HITTING THE PURE OPTIMAL LINEAR FLOOR `≤ 10 κ δ_gn`:**
choosing `K₂* = adaptiveGalerkinNoiseBalancedOrderND 3 R k₀ L α S_H κ 4 δ δ_gn` (explicit physical
constant `1 + 8 κ`!) recovers `η_*` strictly inside `V_{K₂*}` to `≤ 10 κ δ_gn` in
`⌈log₂(ρ₀ / (2 κ δ_gn))⌉` finite-dimensional polynomial Galerkin steps! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem helmholtz3D_adaptiveLepskii_optimal_linear_floor {ι : Type*} [Fintype ι] [Nonempty ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) (hθ : ∀ j, ‖θ_v j‖ = 1)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {M_η : ℝ} (hM_η : 0 ≤ M_η) :
    let S := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
    let κ := Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹
    let hL : 0 < L := by linarith
    ∃ R_b : ℝ, 0 < R_b ∧
      ∀ {α S_H : ℝ}, 0 < α → 0 ≤ S_H →
        0 < adaptiveTwoStageWarmStartThresholdND 3 X R k₀ L M_η α S_H R_b ∧
        ∀ (η : LInfRd 3 X), ‖η‖ ≤ M_η →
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
              δ ≤ adaptiveTwoStageWarmStartThresholdND 3 X R k₀ L M_η α S_H R_b →
            ∀ (A_noisy : R3 → ℝ → ℝ → ℂ),
              (∀ (hs : 0 < realSphereReconScaleND R k₀ δ),
                ∀ m ∈ latticeCubeND 3 (adaptiveLatticeOrder (adaptiveDyadicHorizonND 3 R k₀ L δ)),
                ∀ j ∈ Finset.range (dftGrid1ND R k₀ δ), ∀ ℓ ∈ Finset.range (dftGrid2ND R k₀ δ),
                  ‖A_noisy (latticeFreqND L m) (dftNode (dftGrid1ND R k₀ δ) j)
                      (dftNode (dftGrid2ND R k₀ δ) ℓ) -
                    scatteringAmpRealND k₀ η
                      (cgoWavefieldL2ND (le_refl 3) hX hR hXsub ((2 * Real.pi) • latticeFreqND L m)
                        k₀ η hs hRL)
                      (sphereRealPointND (le_refl 3)
                        (cgoFrameND (le_refl 3) ((2 * Real.pi) • latticeFreqND L m))
                        (dftNode (dftGrid1ND R k₀ δ) j) (dftNode (dftGrid2ND R k₀ δ) ℓ))‖ ≤ δ) →
            ∀ (N_mat : ℕ), 1 ≤ N_mat →
            ∀ (ϕ_δ : ι → L2R 3) (δ_gn : ℝ),
              0 < δ_gn → 8 * κ * δ_gn ≤ R_b / 2 →
              ‖ϕ_δ - S.forwardMap (lInfToSupportedL2ND hX hR hXsub η)‖ ≤ δ_gn →
              let K₂ := adaptiveGalerkinNoiseBalancedOrderND 3 R k₀ L α S_H κ 4 δ δ_gn
              let ρ₀ := adaptiveReconLogConstND 3 X R k₀ L M_η α S_H *
                (Real.log (1 / δ)) ^ (-(α / (2 * α + (3 : ℝ))))
              let η_star := lInfToSupportedL2ND hX hR hXsub η
              let recon := helmholtz3DAdaptiveGalerkinRecon k_v θ_v hX Y hY hR hXsub
                (hnorm.trans_lt hα1) hk₀ hL hM_η δ K₂ N_mat A_noisy ϕ_δ
              (Module.finrank ℂ (galerkinLatticeSubspaceND hX hL K₂) ≤ (2 * K₂ + 1) ^ 3 ∧
                ∀ n : ℕ, recon n ∈ galerkinLatticeSubspaceND hX hL K₂) ∧
              (∀ n : ℕ, Nat.ceil (Real.log (ρ₀ / (2 * κ * δ_gn)) / Real.log 2) ≤ n →
                ‖recon n - η_star‖ ≤ 10 * κ * δ_gn)) := by
  intro S κ hL
  obtain ⟨R_b, hRb_pos, hmain⟩ :=
    helmholtz3D_adaptiveLepskii_galerkin_recon k_v θ_v hθ hX Y hY hR hXsub hnorm hα1 hk₀ hRL hM_η
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have h1α : 0 < 1 - α_fup := sub_pos.mpr hα1
    positivity
  refine ⟨R_b, hRb_pos, fun {α S_H} hα hSH => ?_⟩
  obtain ⟨hth_pos, hα_main⟩ := hmain hα hSH
  refine ⟨hth_pos, fun η hη hη_half => ?_⟩
  obtain ⟨hcert, hrec⟩ := hα_main η hη hη_half
  refine ⟨hcert, ?_⟩
  intro hsob_sum hsob_le δ hδ_pos hδ_le A_noisy hnoise N_mat hN_mat ϕ_δ δ_gn hδ_gn_pos h8κ
    hgn_noise K₂ ρ₀ η_star recon
  have hK_le : adaptiveMaxLatticeOrderND 3 R k₀ L δ ≤ K₂ := le_max_left _ _
  have hbal0 := adaptiveGalerkinNoiseBalancedOrderND_error_le (d := 3) (R := R) (k := k₀)
    (M_D := 4) (δ := δ) hL hα hSH hκ_pos (by norm_num) hδ_gn_pos
  have hbal : (1 + 8 * κ) * (L ^ α * S_H / ((K₂ + 1 : ℕ) : ℝ) ^ α) ≤ 2 * κ * δ_gn := by
    convert hbal0 using 2; ring
  have hfl_half : 2 * (1 + 8 * κ) * (L ^ α * S_H / ((K₂ + 1 : ℕ) : ℝ) ^ α) + 4 * κ * δ_gn ≤
      R_b / 2 := by
    linarith
  obtain ⟨hdim_mem, hcomp_init, hrate, _⟩ :=
    hrec hsob_sum hsob_le hδ_pos hδ_le A_noisy hnoise K₂ N_mat hK_le hN_mat ϕ_δ δ_gn
      hδ_gn_pos.le hfl_half hgn_noise
  refine ⟨hdim_mem, fun n hn => ?_⟩
  have hρ₀_nn : 0 ≤ ρ₀ := (norm_nonneg _).trans hcomp_init.2.1
  have hhalf := half_pow_mul_le_of_ceil_log2 hρ₀_nn (by positivity : 0 < 2 * κ * δ_gn) hn
  refine (hrate n).trans ?_
  linarith

end Helmholtz3DFullSphereAdaptiveGalerkin

/-!
## Section 2: Literal 3D Helmholtz PDE + 100% Limited-Aperture Patch → Finite-Dim Galerkin
-/

section Helmholtz3DLimitedApertureAdaptiveGalerkin

/-- **Explicit 100% Limited-Aperture, Integral-Free, Regularity-Blind Stage 1 → 100% Finite-Dim
3D Outgoing Helmholtz Galerkin Stage 2 Reconstructor (`ZERO Ring.inverse`):**
Stage 1 reads ONLY discrete 2D Chebyshev nodes strictly inside `[φ₁, φ₂] × [θ₁, θ₂] ⊂ S²` with
ZERO knowledge of `(α, S_H)`, ZERO integrals, and ZERO measurability; Stage 2 runs
`galerkinGaussNewtonIter` directly on `multiAngleHelmholtz3DSystem` strictly inside `V_{K₂}`! -/
def helmholtz3DPatchAdaptiveGalerkinRecon {ι : Type*} [Fintype ι] (k_v : ι → ℝ) (θ_v : ι → R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    {k₀ L M_η φ₁ φ₂ θ₁ θ₂ : ℝ} (hk₀ : k₀ ≠ 0) (hL : 0 < L)
    (hφ : φ₁ < φ₂) (hθ : θ₁ < θ₂) (hM_η : 0 ≤ M_η) (δ : ℝ)
    (K₂ N_mat : ℕ) (A_noisy : R3 → ℝ → ℝ → ℂ) (ϕ_data : ι → L2R 3) (n : ℕ) :
    SupportedL2 X hX :=
  let S := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
  let K_pg := multiAnglePapoulisGerchbergCLM hX Y hY hT
  let P_K2 := galerkinLatticeProjND hX hL K₂
  let η_coarse := projectToSupportedL2 hX
    (patchAdaptiveLepskiiClosedFormReconND (le_refl 3) X hR hk₀ hL hφ hθ hM_η δ A_noisy)
  galerkinGaussNewtonIter S K_pg P_K2 N_mat ϕ_data η_coarse n

/-- **END-TO-END LITERAL 3D HELMHOLTZ PDE + 100% LIMITED-APERTURE PATCH `[φ₁, φ₂] × [θ₁, θ₂]`
REGULARITY-BLIND LEPSKII → 100% FINITE-DIMENSIONAL GALERKIN THEOREM:**
simultaneously certifies ALL FOUR realism properties + `Helmholtz3DPhysicalWavefieldCert`! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem helmholtz3D_patchAdaptiveLepskii_galerkin_recon {ι : Type*} [Fintype ι] [Nonempty ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) (hθ : ∀ j, ‖θ_v j‖ = 1)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {φ₁ φ₂ θ₁ θ₂ M_η : ℝ} (hφ : φ₁ < φ₂) (hθp : θ₁ < θ₂) (hM_η : 0 ≤ M_η) :
    let S := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
    let κ := Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹
    let hL : 0 < L := by linarith
    ∃ R_b : ℝ, 0 < R_b ∧
      ∀ {α S_H : ℝ}, 0 < α → 0 ≤ S_H →
        0 < patchAdaptiveTwoStageWarmStartThresholdND 3 X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b ∧
        ∀ (η : LInfRd 3 X), ‖η‖ ≤ M_η →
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
                      (cgoWavefieldL2ND (le_refl 3) hX hR hXsub ((2 * Real.pi) • latticeFreqND L m)
                        k₀ η hs hRL)
                      (sphereRealPointND (le_refl 3)
                        (cgoFrameND (le_refl 3) ((2 * Real.pi) • latticeFreqND L m))
                        (chebRealNode φ₁ φ₂ (patchGrid1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) j)
                        (chebRealNode θ₁ θ₂ (patchGrid2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) ℓ))‖ ≤ δ) →
            ∀ (K₂ N_mat : ℕ),
              patchAdaptiveMaxLatticeOrderND 3 R k₀ L φ₁ φ₂ θ₁ θ₂ δ ≤ K₂ → 1 ≤ N_mat →
            ∀ (ϕ_δ : ι → L2R 3) (δ_gn : ℝ),
              0 ≤ δ_gn →
              2 * (1 + 8 * κ) * (L ^ α * S_H / ((K₂ + 1 : ℕ) : ℝ) ^ α) + 4 * κ * δ_gn ≤ R_b / 2 →
              ‖ϕ_δ - S.forwardMap (lInfToSupportedL2ND hX hR hXsub η)‖ ≤ δ_gn →
              let J := patchAdaptiveDyadicHorizonND 3 R k₀ L φ₁ φ₂ θ₁ θ₂ δ
              let ρ₀ := patchAdaptiveReconLogConstND 3 X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
                (Real.log (1 / δ)) ^ (-(2 * α / (5 * (2 * α + (3 : ℝ)))))
              let η_star := lInfToSupportedL2ND hX hR hXsub η
              let ε_K2 := L ^ α * S_H / ((K₂ + 1 : ℕ) : ℝ) ^ α
              let floor := (1 + 8 * κ) * ε_K2 + 2 * κ * δ_gn
              let recon := helmholtz3DPatchAdaptiveGalerkinRecon k_v θ_v hX Y hY hR hXsub
                (hnorm.trans_lt hα1) hk₀ hL hφ hθp hM_η δ K₂ N_mat A_noisy ϕ_δ
              (Module.finrank ℂ (galerkinLatticeSubspaceND hX hL K₂) ≤ (2 * K₂ + 1) ^ 3 ∧
                ∀ n : ℕ, recon n ∈ galerkinLatticeSubspaceND hX hL K₂) ∧
              ((((latticeCubeND 3 (adaptiveLatticeOrder J)).card *
                    (patchGrid1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ *
                      patchGrid2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) : ℕ) : ℝ) ≤
                  patchAdaptiveTotalSamplesConstND 3 R k₀ L φ₁ φ₂ θ₁ θ₂ *
                    (Real.log (1 / δ)) ^ (11 / 5 : ℝ) ∧
                (∀ j ℓ : ℕ,
                  chebRealNode φ₁ φ₂ (patchGrid1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) j ∈ Set.Icc φ₁ φ₂ ∧
                  chebRealNode θ₁ θ₂ (patchGrid2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) ℓ ∈ Set.Icc θ₁ θ₂) ∧
                ‖recon 0 - η_star‖ ≤ ρ₀ ∧ ρ₀ ≤ R_b / 2) ∧
              (∀ n : ℕ, ‖recon n - η_star‖ ≤
                  (1 / 2 : ℝ) ^ n * ρ₀ + 2 * (1 + 8 * κ) * ε_K2 + 4 * κ * δ_gn) ∧
              (0 < floor → ∀ n : ℕ,
                Nat.ceil (Real.log (ρ₀ / floor) / Real.log 2) ≤ n →
                ‖recon n - η_star‖ ≤ 3 * (1 + 8 * κ) * ε_K2 + 6 * κ * δ_gn)) := by
  intro S κ hL
  have hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1 :=
    hnorm.trans_lt hα1
  let K_pg := multiAnglePapoulisGerchbergCLM hX Y hY hT
  have hleft : ∀ x : SupportedL2 X hX, K_pg (S.firstBorn x) = x :=
    multiAnglePapoulisGerchbergCLM_leftInverse k_v θ_v hX Y hY hR hXsub hT
  have hK_le : ‖K_pg‖ ≤ κ := norm_multiAnglePapoulisGerchbergCLM_le hX Y hY hnorm hα1
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have h1α : 0 < 1 - α_fup := sub_pos.mpr hα1
    positivity
  let m_norm : ℝ := 4 * ‖S.M‖ * ‖S.u₀‖
  have hMD_le : m_norm ≤ 4 := helmholtz3D_MD_le_four k_v θ_v hX Y hY hR hXsub
  obtain ⟨R_b0, hRb0_pos, href⟩ :=
    exists_galerkinGaussNewton_warmStart_refinement S K_pg hleft hK_le
  let g_norm : ℝ := ‖S.G‖
  have hg_nn : 0 ≤ g_norm := norm_nonneg S.G
  let R_b : ℝ := min R_b0 (1 / (g_norm + 1))
  have hRb_pos : 0 < R_b := lt_min hRb0_pos (div_pos one_pos (by linarith only [hg_nn]))
  have hRb_le_b0 : R_b ≤ R_b0 := min_le_left _ _
  refine ⟨R_b, hRb_pos, fun {α S_H} hα hSH =>
    ⟨patchAdaptiveTwoStageWarmStartThresholdND_pos 3 X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b, ?_⟩⟩
  intro η hη hη_half
  have hGη_lt1 : ‖S.G‖ * ‖lInfToSupportedL2ND hX hR hXsub η‖ < 1 :=
    mul_lt_one_of_le_half_min_inv g_norm R_b0 _ hg_nn hη_half
  refine ⟨helmholtz3DPhysicalWavefieldCert_of_norm_lt_one k_v θ_v hθ hX Y hY hR hXsub hGη_lt1, ?_⟩
  intro hsob_sum hsob_le δ hδ_pos hδ_le A_noisy hnoise K₂ N_mat hK_le' hN_mat ϕ_δ δ_gn hδ_gn
    hfl_half hgn_noise J ρ₀ η_star ε_K2 floor recon
  have hδ_ad : δ ≤ patchAdaptiveLepskiiThresholdND 3 X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂ :=
    hδ_le.trans (min_le_left _ _)
  obtain ⟨hcomp, hnodes, hL2⟩ := patchAdaptiveLepskiiClosedFormReconND_oracle_rate (le_refl 3) hX
    hR hXsub hk₀ hRL hφ hθp η hM_η hη hα hSH hsob_sum hsob_le hδ_pos hδ_ad A_noisy hnoise
  have hcomp' : (((latticeCubeND 3 (adaptiveLatticeOrder J)).card *
        (patchGrid1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ * patchGrid2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) : ℕ) : ℝ) ≤
      patchAdaptiveTotalSamplesConstND 3 R k₀ L φ₁ φ₂ θ₁ θ₂ *
        (Real.log (1 / δ)) ^ (11 / 5 : ℝ) := by
    convert hcomp using 2
    norm_num
  let η_coarse := projectToSupportedL2 hX
    (patchAdaptiveLepskiiClosedFormReconND (le_refl 3) X hR hk₀ hL hφ hθp hM_η δ A_noisy)
  have hjhat_le : adaptiveLatticeOrder
      (patchAdaptiveLepskiiIndexND (le_refl 3) X hR hk₀ hL hφ hθp hM_η δ A_noisy) ≤ K₂ :=
    (adaptiveLatticeOrder_le_patchMax_of_le_horizon
      (patchAdaptiveLepskiiIndexND_le_horizon (le_refl 3) X hR hk₀ hL hφ hθp hM_η δ A_noisy)).trans
      hK_le'
  have hfix : galerkinLatticeProjND hX hL K₂ η_coarse = η_coarse := by
    refine galerkinLatticeProjND_apply_of_mem hX hL K₂ ?_
    dsimp only [η_coarse, patchAdaptiveLepskiiClosedFormReconND, patchAdaptiveCandidateReconND]
    exact projectToSupportedL2_fullyDiscreteSynthL2ND_mem hX hL
      (latticeCubeND_subset_of_le hjhat_le) _
  have hinit_raw : ‖η_coarse - η_star‖ ≤ ρ₀ :=
    (norm_projectToSupportedL2_sub_lInfToSupportedL2ND_le hX hR hXsub _ η).trans hL2
  have hinit : ‖galerkinLatticeProjND hX hL K₂ η_coarse - η_star‖ ≤ ρ₀ := by
    rwa [hfix]
  have hρ₀_le : ρ₀ ≤ R_b / 2 :=
    patchAdaptiveReconLogConstND_mul_rpow_le_half_Rb X hR hk₀ hL hφ hθp hM_η hα hSH hRb_pos
      hδ_pos hδ_le
  have hproj_err : ‖η_star - galerkinLatticeProjND hX hL K₂ η_star‖ ≤ ε_K2 :=
    norm_sub_galerkinLatticeProjND_le hX hR hXsub hRL η hα hSH hsob_sum hsob_le K₂
  have hεK2_nn : 0 ≤ ε_K2 := by
    dsimp only [ε_K2]
    have hK21 : 0 < ((K₂ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K₂)
    positivity
  have h1MD_le : 1 + 2 * κ * m_norm ≤ 1 + 8 * κ := by
    have hmul : 2 * κ * m_norm ≤ 2 * κ * 4 := mul_le_mul_of_nonneg_left hMD_le (by positivity)
    linarith only [hmul]
  have hfl_b0 : 2 * (1 + 2 * κ * m_norm) * ε_K2 + 4 * κ * δ_gn ≤ R_b0 / 2 := by
    have hm := mul_le_mul_of_nonneg_right h1MD_le hεK2_nn
    have hrb := div_le_div_of_nonneg_right hRb_le_b0 zero_le_two
    linarith only [hm, hfl_half, hrb]
  obtain ⟨hinv, hrate_raw, _⟩ := href (galerkinLatticeProjND hX hL K₂)
    (galerkinLatticeProjND_idem hX hL K₂) (norm_galerkinLatticeProjND_le_one hX hL K₂)
    N_mat hN_mat η_star η_coarse ρ₀ ε_K2 δ_gn ϕ_δ hεK2_nn hδ_gn
    (hη_half.trans (div_le_div_of_nonneg_right hRb_le_b0 zero_le_two))
    hinit (hρ₀_le.trans (div_le_div_of_nonneg_right hRb_le_b0 zero_le_two))
    hproj_err hgn_noise hfl_b0
  have hmem_all : ∀ n : ℕ, recon n ∈ galerkinLatticeSubspaceND hX hL K₂ := fun n => by
    dsimp only [recon, helmholtz3DPatchAdaptiveGalerkinRecon]
    exact (galerkinLatticeSubspaceND hX hL K₂).starProjection_eq_self_iff.mp (hinv n)
  have hrate : ∀ n : ℕ, ‖recon n - η_star‖ ≤
      (1 / 2 : ℝ) ^ n * ρ₀ + 2 * (1 + 8 * κ) * ε_K2 + 4 * κ * δ_gn := fun n => by
    dsimp only [recon, helmholtz3DPatchAdaptiveGalerkinRecon]
    refine (hrate_raw n).trans ?_
    have hm := mul_le_mul_of_nonneg_right h1MD_le hεK2_nn
    linarith only [hm]
  refine ⟨⟨finrank_galerkinLatticeSubspaceND_le hX hL K₂, hmem_all⟩,
    ⟨hcomp', hnodes, ?_, hρ₀_le⟩, hrate, fun hfl_pos n hn => ?_⟩
  · dsimp only [recon, helmholtz3DPatchAdaptiveGalerkinRecon, galerkinGaussNewtonIter]
    exact hinit
  · have hρ₀_nn : 0 ≤ ρ₀ := (norm_nonneg _).trans hinit
    have hhalf := half_pow_mul_le_of_ceil_log2 hρ₀_nn hfl_pos hn
    refine (hrate n).trans ?_
    dsimp only [floor] at hhalf
    linarith only [hhalf]

/-- **COROLLARY — LITERAL 3D HELMHOLTZ PDE + 100% LIMITED-APERTURE PATCH REGULARITY-BLIND LEPSKII
→ 100% FINITE-DIMENSIONAL GALERKIN HITTING THE OPTIMAL LINEAR FLOOR `≤ 10 κ δ_gn`:**
simultaneously certifies `Helmholtz3DPhysicalWavefieldCert`, strictly-in-patch sampling inside
`[φ₁, φ₂] × [θ₁, θ₂]`, `finrank ℂ V_{K₂*} ≤ (2 K₂* + 1)³`, and `‖recon n - η_*‖ ≤ 10 κ δ_gn` in
`⌈log₂(ρ₀ / (2 κ δ_gn))⌉` finite-dimensional polynomial Galerkin steps! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem helmholtz3D_patchAdaptiveLepskii_optimal_linear_floor {ι : Type*} [Fintype ι] [Nonempty ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) (hθ : ∀ j, ‖θ_v j‖ = 1)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {L : ℝ} (hRL : 2 * R < L)
    {φ₁ φ₂ θ₁ θ₂ M_η : ℝ} (hφ : φ₁ < φ₂) (hθp : θ₁ < θ₂) (hM_η : 0 ≤ M_η) :
    let S := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
    let κ := Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹
    let hL : 0 < L := by linarith
    ∃ R_b : ℝ, 0 < R_b ∧
      ∀ {α S_H : ℝ}, 0 < α → 0 ≤ S_H →
        0 < patchAdaptiveTwoStageWarmStartThresholdND 3 X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b ∧
        ∀ (η : LInfRd 3 X), ‖η‖ ≤ M_η →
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
                      (cgoWavefieldL2ND (le_refl 3) hX hR hXsub ((2 * Real.pi) • latticeFreqND L m)
                        k₀ η hs hRL)
                      (sphereRealPointND (le_refl 3)
                        (cgoFrameND (le_refl 3) ((2 * Real.pi) • latticeFreqND L m))
                        (chebRealNode φ₁ φ₂ (patchGrid1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) j)
                        (chebRealNode θ₁ θ₂ (patchGrid2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) ℓ))‖ ≤ δ) →
            ∀ (N_mat : ℕ), 1 ≤ N_mat →
            ∀ (ϕ_δ : ι → L2R 3) (δ_gn : ℝ),
              0 < δ_gn → 8 * κ * δ_gn ≤ R_b / 2 →
              ‖ϕ_δ - S.forwardMap (lInfToSupportedL2ND hX hR hXsub η)‖ ≤ δ_gn →
              let K₂ := patchAdaptiveGalerkinNoiseBalancedOrderND 3 R k₀ L α S_H φ₁ φ₂ θ₁ θ₂ κ 4
                δ δ_gn
              let ρ₀ := patchAdaptiveReconLogConstND 3 X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
                (Real.log (1 / δ)) ^ (-(2 * α / (5 * (2 * α + (3 : ℝ)))))
              let η_star := lInfToSupportedL2ND hX hR hXsub η
              let recon := helmholtz3DPatchAdaptiveGalerkinRecon k_v θ_v hX Y hY hR hXsub
                (hnorm.trans_lt hα1) hk₀ hL hφ hθp hM_η δ K₂ N_mat A_noisy ϕ_δ
              (Module.finrank ℂ (galerkinLatticeSubspaceND hX hL K₂) ≤ (2 * K₂ + 1) ^ 3 ∧
                ∀ n : ℕ, recon n ∈ galerkinLatticeSubspaceND hX hL K₂) ∧
              (∀ j ℓ : ℕ,
                chebRealNode φ₁ φ₂ (patchGrid1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) j ∈ Set.Icc φ₁ φ₂ ∧
                chebRealNode θ₁ θ₂ (patchGrid2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) ℓ ∈ Set.Icc θ₁ θ₂) ∧
              (∀ n : ℕ, Nat.ceil (Real.log (ρ₀ / (2 * κ * δ_gn)) / Real.log 2) ≤ n →
                ‖recon n - η_star‖ ≤ 10 * κ * δ_gn)) := by
  intro S κ hL
  obtain ⟨R_b, hRb_pos, hmain⟩ :=
    helmholtz3D_patchAdaptiveLepskii_galerkin_recon k_v θ_v hθ hX Y hY hR hXsub hnorm hα1 hk₀
      hRL hφ hθp hM_η
  have hκ_pos : 0 < κ := by
    dsimp only [κ]
    have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have h1α : 0 < 1 - α_fup := sub_pos.mpr hα1
    positivity
  refine ⟨R_b, hRb_pos, fun {α S_H} hα hSH => ?_⟩
  obtain ⟨hth_pos, hα_main⟩ := hmain hα hSH
  refine ⟨hth_pos, fun η hη hη_half => ?_⟩
  obtain ⟨hcert, hrec⟩ := hα_main η hη hη_half
  refine ⟨hcert, ?_⟩
  intro hsob_sum hsob_le δ hδ_pos hδ_le A_noisy hnoise N_mat hN_mat ϕ_δ δ_gn hδ_gn_pos h8κ
    hgn_noise K₂ ρ₀ η_star recon
  have hK_le : patchAdaptiveMaxLatticeOrderND 3 R k₀ L φ₁ φ₂ θ₁ θ₂ δ ≤ K₂ := le_max_left _ _
  have hbal0 := patchAdaptiveGalerkinNoiseBalancedOrderND_error_le (d := 3) (R := R) (k := k₀)
    (φ₁ := φ₁) (φ₂ := φ₂) (θ₁ := θ₁) (θ₂ := θ₂) (M_D := 4) (δ := δ)
    hL hα hSH hκ_pos (by norm_num) hδ_gn_pos
  have hbal : (1 + 8 * κ) * (L ^ α * S_H / ((K₂ + 1 : ℕ) : ℝ) ^ α) ≤ 2 * κ * δ_gn := by
    convert hbal0 using 2; ring
  have hfl_half : 2 * (1 + 8 * κ) * (L ^ α * S_H / ((K₂ + 1 : ℕ) : ℝ) ^ α) + 4 * κ * δ_gn ≤
      R_b / 2 := by
    linarith
  obtain ⟨hdim_mem, hcomp_init, hrate, _⟩ :=
    hrec hsob_sum hsob_le hδ_pos hδ_le A_noisy hnoise K₂ N_mat hK_le hN_mat ϕ_δ δ_gn
      hδ_gn_pos.le hfl_half hgn_noise
  refine ⟨hdim_mem, hcomp_init.2.1, fun n hn => ?_⟩
  have hρ₀_nn : 0 ≤ ρ₀ := (norm_nonneg _).trans hcomp_init.2.2.1
  have hhalf := half_pow_mul_le_of_ceil_log2 hρ₀_nn (by positivity : 0 < 2 * κ * δ_gn) hn
  refine (hrate n).trans ?_
  linarith

end Helmholtz3DLimitedApertureAdaptiveGalerkin

/-!
## Section 3: Zero-Abstract-Hypothesis Pillar #6B Cohen FUP & Smooth Two-View Blind-Cone Witness
-/

section FUPAndTwoViewSmoothWitness3D

private theorem summable_inv_one_add_abs_int_sq_3D :
    Summable (fun k : ℤ => ((1 + |(k : ℝ)|) ^ 2)⁻¹) := by
  have hnat : Summable (fun n : ℕ => ((1 + (n : ℝ)) ^ 2)⁻¹) := by
    have hinj : Function.Injective (fun n : ℕ => n + 1) := fun _ _ h => Nat.succ.inj h
    have h := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective hinj
    refine h.congr fun n => ?_
    simp [Nat.cast_add, add_comm]
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · refine hnat.congr fun n => ?_
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  · refine hnat.congr fun n => ?_
    simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]

private theorem summable_prod_inv_one_add_abs_sq_3D :
    ∀ d : ℕ, Summable (fun m : Fin d → ℤ => ∏ j : Fin d, ((1 + |(m j : ℝ)|) ^ 2)⁻¹)
  | 0 => (hasSum_fintype _).summable
  | d + 1 => by
      have h1 := summable_inv_one_add_abs_int_sq_3D
      have h2 := summable_prod_inv_one_add_abs_sq_3D d
      have hprod : Summable (fun p : ℤ × (Fin d → ℤ) =>
          ((1 + |(p.1 : ℝ)|) ^ 2)⁻¹ * ∏ j : Fin d, ((1 + |(p.2 j : ℝ)|) ^ 2)⁻¹) :=
        h1.mul_of_nonneg h2 (fun _ => by positivity)
          (fun _ => Finset.prod_nonneg fun _ _ => by positivity)
      let e : (Fin (d + 1) → ℤ) → ℤ × (Fin d → ℤ) := fun m => (m 0, fun i => m i.succ)
      have he_inj : Function.Injective e := fun m₁ m₂ h => by
        ext j
        refine Fin.cases ?_ ?_ j
        · exact congrArg Prod.fst h
        · intro i
          exact congrFun (congrArg Prod.snd h) i
      refine (hprod.comp_injective he_inj).congr fun m => ?_
      dsimp only [Function.comp_apply, e]
      rw [Fin.prod_univ_succ]

/-- **Constructive Smooth `C_c^∞(B_r)` Periodic-`H^α(Q_L)` In-Basin 3D Witness:**
for EVERY ball radius `r > 0`, EVERY positive amplitude cap `M_η > 0`, EVERY positive Galerkin
basin `R_b > 0`, EVERY Sobolev smoothness `α > 0`, and EVERY enclosing box `L > 2 r`, explicitly
constructs a **strictly nonzero smooth compactly supported** 3D scatterer `η₀ : LInfRd 3 B_r`
satisfying `η₀ ≠ 0`, `0 < ‖lInfToSupportedL2ND η₀‖ ≤ R_b / 2`, `‖η₀‖ ≤ M_η`, AND finite periodic
`H^α(Q_L)` lattice Sobolev energy! -/
theorem exists_smooth_periodicSobolev_ball_witness_3D {r M_η R_b α L : ℝ}
    (hr : 0 < r) (hM_η : 0 < M_η) (hRb : 0 < R_b) (hα : 0 < α) (hLr : 2 * r < L) :
    let X : Set R3 := Metric.closedBall (0 : R3) r
    let hX : MeasurableSet X := Metric.isClosed_closedBall.measurableSet
    ∃ (η₀ : LInfRd 3 X) (S_H : ℝ), 0 ≤ S_H ∧
      η₀ ≠ 0 ∧ 0 < ‖lInfToSupportedL2ND hX hr Subset.rfl η₀‖ ∧
      ‖η₀‖ ≤ M_η ∧ ‖lInfToSupportedL2ND hX hr Subset.rfl η₀‖ ≤ R_b / 2 ∧
      Summable (fun m : Fin 3 → ℤ =>
        ‖latticeFreqND L m‖ ^ (2 * α) *
          ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η₀) (latticeFreqND L m)‖ ^ 2) ∧
      L ^ 3 * ∑' m : Fin 3 → ℤ,
        ‖latticeFreqND L m‖ ^ (2 * α) *
          ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η₀) (latticeFreqND L m)‖ ^ 2 ≤ S_H ^ 2 := by
  intro X hX
  have hL : 0 < L := by linarith
  let bump : ContDiffBump (0 : R3) :=
    { rIn := r / 2
      rOut := r
      rIn_pos := half_pos hr
      rIn_lt_rOut := half_lt_self hr }
  let A : ℝ := min (M_η / 2) ((R_b / 4) / (Real.sqrt (4 * Real.pi / 3 * r ^ 3) + 1))
  have hA_pos : 0 < A := by
    dsimp only [A]
    apply lt_min (half_pos hM_η)
    positivity
  have hA_le_M : A ≤ M_η := (min_le_left _ _).trans (by linarith)
  have hA_le_Rb : A * Real.sqrt (4 * Real.pi / 3 * r ^ 3) ≤ R_b / 2 := by
    have h1 : A ≤ (R_b / 4) / (Real.sqrt (4 * Real.pi / 3 * r ^ 3) + 1) := min_le_right _ _
    have hden_pos : 0 < Real.sqrt (4 * Real.pi / 3 * r ^ 3) + 1 := by positivity
    have h2 : A * (Real.sqrt (4 * Real.pi / 3 * r ^ 3) + 1) ≤ R_b / 4 :=
      (le_div_iff₀ hden_pos).mp h1
    nlinarith [hA_pos, hRb]
  let fC : R3 → ℂ := fun x => ((A * bump x : ℝ) : ℂ)
  have hfC_contDiff : ContDiff ℝ (↑(⊤ : ℕ∞)) fC :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul bump.contDiff)
  have hfC_supp : HasCompactSupport fC :=
    (bump.hasCompactSupport.mul_left).comp_left (g := Complex.ofRealCLM) rfl
  let ψ : 𝓢(R3, ℂ) := hfC_supp.toSchwartzMap hfC_contDiff
  have hfC_zero_compl : ∀ x : R3, x ∉ X → fC x = 0 := fun x hx => by
    have hnot_ball : x ∉ Metric.ball (0 : R3) bump.rOut := fun hb =>
      hx (Metric.ball_subset_closedBall hb)
    have hnot_supp : x ∉ Function.support bump := by rwa [bump.support_eq]
    have hb0 : bump x = 0 := Function.notMem_support.mp hnot_supp
    simp [fC, hb0]
  have hfC_memInf : MemLp fC ∞ ((volume : Measure R3).restrict X) := by
    refine memLp_top_of_bound hfC_contDiff.continuous.aestronglyMeasurable A
      (Eventually.of_forall fun x => ?_)
    dsimp only [fC]
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hA_pos.le bump.nonneg)]
    calc A * bump x ≤ A * 1 := mul_le_mul_of_nonneg_left bump.le_one hA_pos.le
      _ = A := mul_one A
  let η₀ : LInfRd 3 X := hfC_memInf.toLp fC
  have hη₀_norm : ‖η₀‖ ≤ A := by
    dsimp only [η₀]
    rw [Lp.norm_toLp]
    have hle : eLpNorm fC ∞ ((volume : Measure R3).restrict X) ≤ ENNReal.ofReal A := by
      rw [eLpNorm_exponent_top hfC_contDiff.continuous.aestronglyMeasurable]
      refine essSup_le_of_ae_le _ (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hA_pos.le]
      dsimp only [fC]
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hA_pos.le bump.nonneg)]
      calc A * bump x ≤ A * 1 := mul_le_mul_of_nonneg_left bump.le_one hA_pos.le
        _ = A := mul_one A
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans
      (by rw [ENNReal.toReal_ofReal hA_pos.le])
  have hη₀_M : ‖η₀‖ ≤ M_η := hη₀_norm.trans hA_le_M
  have hη₀_ext : contrastExtND X η₀ =ᵐ[volume] fC := by
    have hae := (ae_restrict_iff' hX).mp hfC_memInf.coeFn_toLp
    filter_upwards [hae] with x hx
    by_cases hxX : x ∈ X
    · rw [contrastExtND, Set.indicator_of_mem hxX, hx hxX]
    · rw [contrastExtND, Set.indicator_of_notMem hxX, hfC_zero_compl x hxX]
  have hF_eq : ∀ ζ : R3, 𝓕 (contrastExtND X η₀) ζ = (𝓕 ψ : 𝓢(R3, ℂ)) ζ := fun ζ => by
    change 𝓕 (contrastExtND X η₀) ζ = 𝓕 (ψ : R3 → ℂ) ζ
    rw [Real.fourier_eq', Real.fourier_eq']
    refine integral_congr_ae ?_
    filter_upwards [hη₀_ext] with x hx
    rw [hx]; rfl
  -- Upper `L²` bound: `‖lInfToSupportedL2ND η₀‖ ≤ R_b / 2`.
  have hη₀_L2_le : ‖lInfToSupportedL2ND hX hr Subset.rfl η₀‖ ≤ R_b / 2 := by
    have hvol : volume X = ENNReal.ofReal (4 * Real.pi / 3 * r ^ 3) :=
      volume_closedBall_R3 0 hr.le
    have hL2_sq : ‖lInfToSupportedL2ND hX hr Subset.rfl η₀‖ ^ 2 ≤
        (A * Real.sqrt (4 * Real.pi / 3 * r ^ 3)) ^ 2 := by
      change ‖contrastExtL2ND hX hr Subset.rfl η₀‖ ^ 2 ≤ _
      rw [norm_sq_eq_integral_norm_sq_L2Rd]
      have hpt : ∀ᵐ x : R3 ∂volume,
          ‖(contrastExtL2ND hX hr Subset.rfl η₀ : R3 → ℂ) x‖ ^ 2 ≤
            X.indicator (fun _ : R3 => A ^ 2) x := by
        filter_upwards [(memLp_two_contrastExtND hX hr Subset.rfl η₀).coeFn_toLp,
          hη₀_ext] with x hx1 hx2
        dsimp only [contrastExtL2ND]
        rw [hx1, hx2]
        by_cases hx : x ∈ X
        · rw [Set.indicator_of_mem hx]
          dsimp only [fC]
          rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hA_pos.le bump.nonneg)]
          have hb1 : A * bump x ≤ A := by
            calc A * bump x ≤ A * 1 := mul_le_mul_of_nonneg_left bump.le_one hA_pos.le
              _ = A := mul_one A
          exact pow_le_pow_left₀ (mul_nonneg hA_pos.le bump.nonneg) hb1 2
        · rw [Set.indicator_of_notMem hx, hfC_zero_compl x hx, norm_zero]
          norm_num
      have hint_u : Integrable (fun x : R3 =>
          ‖(contrastExtL2ND hX hr Subset.rfl η₀ : R3 → ℂ) x‖ ^ 2) volume :=
        (Lp.memLp _).norm.integrable_sq
      have hint_ind : Integrable (X.indicator (fun _ : R3 => A ^ 2)) volume := by
        rw [integrable_indicator_iff hX]
        refine integrableOn_const (hs := ?_)
        rw [hvol]; exact ENNReal.ofReal_lt_top.ne
      calc ∫ x : R3, ‖(contrastExtL2ND hX hr Subset.rfl η₀ : R3 → ℂ) x‖ ^ 2
          ≤ ∫ x : R3, X.indicator (fun _ : R3 => A ^ 2) x :=
            integral_mono_ae hint_u hint_ind hpt
        _ = (volume X).toReal * A ^ 2 := by
            rw [integral_indicator_const _ hX, smul_eq_mul]; rfl
        _ = A ^ 2 * (4 * Real.pi / 3 * r ^ 3) := by
            rw [hvol, ENNReal.toReal_ofReal (by positivity)]; ring
        _ = (A * Real.sqrt (4 * Real.pi / 3 * r ^ 3)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hleA : ‖lInfToSupportedL2ND hX hr Subset.rfl η₀‖ ≤
        A * Real.sqrt (4 * Real.pi / 3 * r ^ 3) := by
      have h := Real.sqrt_le_sqrt hL2_sq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h
    exact hleA.trans hA_le_Rb
  -- Strict positivity: `0 < ‖lInfToSupportedL2ND η₀‖` and `η₀ ≠ 0`.
  have hη₀_L2_pos : 0 < ‖lInfToSupportedL2ND hX hr Subset.rfl η₀‖ := by
    let B_half := Metric.closedBall (0 : R3) (r / 2)
    have hB_half : MeasurableSet B_half := Metric.isClosed_closedBall.measurableSet
    have hvol_half : volume B_half = ENNReal.ofReal (4 * Real.pi / 3 * (r / 2) ^ 3) :=
      volume_closedBall_R3 0 (by positivity)
    have hsq_ge : (A * Real.sqrt (4 * Real.pi / 3 * (r / 2) ^ 3)) ^ 2 ≤
        ‖lInfToSupportedL2ND hX hr Subset.rfl η₀‖ ^ 2 := by
      change _ ≤ ‖contrastExtL2ND hX hr Subset.rfl η₀‖ ^ 2
      rw [norm_sq_eq_integral_norm_sq_L2Rd]
      have hpt : ∀ᵐ x : R3 ∂volume,
          B_half.indicator (fun _ : R3 => A ^ 2) x ≤
            ‖(contrastExtL2ND hX hr Subset.rfl η₀ : R3 → ℂ) x‖ ^ 2 := by
        filter_upwards [(memLp_two_contrastExtND hX hr Subset.rfl η₀).coeFn_toLp,
          hη₀_ext] with x hx1 hx2
        dsimp only [contrastExtL2ND]
        rw [hx1, hx2]
        by_cases hx : x ∈ B_half
        · rw [Set.indicator_of_mem hx]
          have hb1 : bump x = 1 := bump.one_of_mem_closedBall hx
          simp [fC, hb1, Complex.norm_real, Real.norm_of_nonneg hA_pos.le]
        · rw [Set.indicator_of_notMem hx]
          exact sq_nonneg _
      have hint_ind : Integrable (B_half.indicator (fun _ : R3 => A ^ 2)) volume := by
        rw [integrable_indicator_iff hB_half]
        refine integrableOn_const (hs := ?_)
        rw [hvol_half]; exact ENNReal.ofReal_lt_top.ne
      have hint_u : Integrable (fun x : R3 =>
          ‖(contrastExtL2ND hX hr Subset.rfl η₀ : R3 → ℂ) x‖ ^ 2) volume :=
        (Lp.memLp _).norm.integrable_sq
      calc (A * Real.sqrt (4 * Real.pi / 3 * (r / 2) ^ 3)) ^ 2
          = A ^ 2 * (4 * Real.pi / 3 * (r / 2) ^ 3) := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
        _ = (volume B_half).toReal * A ^ 2 := by
            rw [hvol_half, ENNReal.toReal_ofReal (by positivity)]; ring
        _ = ∫ x : R3, B_half.indicator (fun _ : R3 => A ^ 2) x := by
            rw [integral_indicator_const _ hB_half, smul_eq_mul]; rfl
        _ ≤ ∫ x : R3, ‖(contrastExtL2ND hX hr Subset.rfl η₀ : R3 → ℂ) x‖ ^ 2 :=
            integral_mono_ae hint_ind hint_u hpt
    have hge : A * Real.sqrt (4 * Real.pi / 3 * (r / 2) ^ 3) ≤
        ‖lInfToSupportedL2ND hX hr Subset.rfl η₀‖ := by
      have h := Real.sqrt_le_sqrt hsq_ge
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (norm_nonneg _)] at h
    exact lt_of_lt_of_le (by positivity) hge
  have hη₀_ne : η₀ ≠ 0 := by
    intro h0
    rw [h0, map_zero, norm_zero] at hη₀_L2_pos
    exact lt_irrefl 0 hη₀_L2_pos
  -- Periodic `H^α(Q_L)` lattice summability from Schwartz rapid decay of `𝓕 ψ`.
  set N : ℕ := Nat.ceil α + 3
  let g : 𝓢(R3, ℂ) := 𝓕 ψ
  set C_g : ℝ := (2 : ℝ) ^ N * (Finset.Iic (N, 0)).sup (fun p => SchwartzMap.seminorm ℝ p.1 p.2) g
  have hCg_nn : 0 ≤ C_g := mul_nonneg (by positivity) (apply_nonneg _ _)
  have hdecay : ∀ ζ : R3, (1 + ‖ζ‖) ^ N * ‖g ζ‖ ≤ C_g := fun ζ => by
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0))
      (k := N) (n := 0) le_rfl le_rfl g ζ
    rwa [norm_iteratedFDeriv_zero] at h
  have hsum : Summable (fun m : Fin 3 → ℤ =>
      ‖latticeFreqND L m‖ ^ (2 * α) *
        ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η₀) (latticeFreqND L m)‖ ^ 2) := by
    have hdom_sum : Summable (fun m : Fin 3 → ℤ =>
        ((L ^ 3)⁻¹ ^ 2 * C_g ^ 2 * (max L 1) ^ 6) *
          ∏ j : Fin 3, ((1 + |(m j : ℝ)|) ^ 2)⁻¹) :=
      (summable_prod_inv_one_add_abs_sq_3D 3).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hdom_sum
    have h1_ge : 1 ≤ 1 + ‖latticeFreqND L m‖ := by linarith [norm_nonneg (latticeFreqND L m)]
    have hα_le : ‖latticeFreqND L m‖ ^ (2 * α) ≤ (1 + ‖latticeFreqND L m‖) ^ (2 * Nat.ceil α) := by
      have hceil : 2 * α ≤ ((2 * Nat.ceil α : ℕ) : ℝ) := by
        push_cast; linarith [Nat.le_ceil α]
      calc ‖latticeFreqND L m‖ ^ (2 * α)
          ≤ (1 + ‖latticeFreqND L m‖) ^ (2 * α) :=
            Real.rpow_le_rpow (norm_nonneg _) (by linarith) (by positivity)
        _ ≤ (1 + ‖latticeFreqND L m‖) ^ ((2 * Nat.ceil α : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1_ge hceil
        _ = (1 + ‖latticeFreqND L m‖) ^ (2 * Nat.ceil α) := Real.rpow_natCast _ _
    set L₁ := max L 1
    have hL1_pos : 0 < L₁ := lt_of_lt_of_le one_pos (le_max_right L 1)
    have hprod_le : ∏ j : Fin 3, (1 + |(m j : ℝ)|) ≤ L₁ ^ 3 * (1 + ‖latticeFreqND L m‖) ^ 3 := by
      have hcoord : ∀ j : Fin 3, 1 + |(m j : ℝ)| ≤ L₁ * (1 + ‖latticeFreqND L m‖) := fun j => by
        have h1 := abs_coord_div_le_norm_latticeFreqND L m j
        rw [abs_div, abs_of_pos hL, div_le_iff₀ hL] at h1
        have hL_le : L ≤ L₁ := le_max_left L 1
        have h1_le : 1 ≤ L₁ := le_max_right L 1
        nlinarith [norm_nonneg (latticeFreqND L m)]
      calc ∏ j : Fin 3, (1 + |(m j : ℝ)|)
          ≤ ∏ _j : Fin 3, (L₁ * (1 + ‖latticeFreqND L m‖)) := by
            gcongr with j _
            exact hcoord j
        _ = (L₁ * (1 + ‖latticeFreqND L m‖)) ^ 3 := by simp
        _ = L₁ ^ 3 * (1 + ‖latticeFreqND L m‖) ^ 3 := mul_pow _ _ _
    have hprod_sq_le : ∏ j : Fin 3, (1 + |(m j : ℝ)|) ^ 2 ≤
        L₁ ^ 6 * (1 + ‖latticeFreqND L m‖) ^ 6 := by
      rw [Finset.prod_pow]
      calc (∏ j : Fin 3, (1 + |(m j : ℝ)|)) ^ 2
          ≤ (L₁ ^ 3 * (1 + ‖latticeFreqND L m‖) ^ 3) ^ 2 :=
            pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => by positivity) hprod_le 2
        _ = L₁ ^ 6 * (1 + ‖latticeFreqND L m‖) ^ 6 := by ring
    have hprod_pos : 0 < ∏ j : Fin 3, (1 + |(m j : ℝ)|) ^ 2 :=
      Finset.prod_pos fun _ _ => by positivity
    have hinv_prod : (1 + ‖latticeFreqND L m‖) ^ 6 *
        (∏ j : Fin 3, ((1 + |(m j : ℝ)|) ^ 2)⁻¹) ≥ (L₁ ^ 6)⁻¹ := by
      rw [Finset.prod_inv_distrib]
      have h1 : (L₁ ^ 6)⁻¹ * ∏ j : Fin 3, (1 + |(m j : ℝ)|) ^ 2 ≤
          (1 + ‖latticeFreqND L m‖) ^ 6 := by
        calc (L₁ ^ 6)⁻¹ * ∏ j : Fin 3, (1 + |(m j : ℝ)|) ^ 2
            ≤ (L₁ ^ 6)⁻¹ * (L₁ ^ 6 * (1 + ‖latticeFreqND L m‖) ^ 6) := by gcongr
          _ = (1 + ‖latticeFreqND L m‖) ^ 6 := by
              rw [← mul_assoc, inv_mul_cancel₀ (pow_pos hL1_pos 6).ne', one_mul]
      have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hprod_pos.le)
      rwa [mul_assoc, mul_inv_cancel₀ hprod_pos.ne', mul_one] at h2
    have hg_sq : (1 + ‖latticeFreqND L m‖) ^ (2 * N) * ‖g (latticeFreqND L m)‖ ^ 2 ≤ C_g ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) (hdecay (latticeFreqND L m)) 2
      rwa [mul_pow, ← pow_mul, mul_comm N 2] at h
    have h2N : 2 * N = 2 * Nat.ceil α + 6 := by dsimp only [N]; omega
    rw [hF_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hL 3),
      mul_pow]
    have hmain : ‖latticeFreqND L m‖ ^ (2 * α) * ‖g (latticeFreqND L m)‖ ^ 2 ≤
        C_g ^ 2 * L₁ ^ 6 * ∏ j : Fin 3, ((1 + |(m j : ℝ)|) ^ 2)⁻¹ := by
      have h1 : ‖latticeFreqND L m‖ ^ (2 * α) * ‖g (latticeFreqND L m)‖ ^ 2 *
            (1 + ‖latticeFreqND L m‖) ^ 6 ≤ C_g ^ 2 := by
        calc ‖latticeFreqND L m‖ ^ (2 * α) * ‖g (latticeFreqND L m)‖ ^ 2 *
              (1 + ‖latticeFreqND L m‖) ^ 6
            ≤ (1 + ‖latticeFreqND L m‖) ^ (2 * Nat.ceil α) * ‖g (latticeFreqND L m)‖ ^ 2 *
                (1 + ‖latticeFreqND L m‖) ^ 6 := by gcongr
          _ = (1 + ‖latticeFreqND L m‖) ^ (2 * N) * ‖g (latticeFreqND L m)‖ ^ 2 := by
                rw [h2N, pow_add]; ring
          _ ≤ C_g ^ 2 := hg_sq
      have hpos6 : 0 < (1 + ‖latticeFreqND L m‖) ^ 6 := by positivity
      have hdiv : ‖latticeFreqND L m‖ ^ (2 * α) * ‖g (latticeFreqND L m)‖ ^ 2 ≤
          C_g ^ 2 * ((1 + ‖latticeFreqND L m‖) ^ 6)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hpos6]
        exact h1
      have hinv2 : ((1 + ‖latticeFreqND L m‖) ^ 6)⁻¹ ≤
          L₁ ^ 6 * ∏ j : Fin 3, ((1 + |(m j : ℝ)|) ^ 2)⁻¹ := by
        have hstep := mul_le_mul_of_nonneg_left hinv_prod (pow_pos hL1_pos 6).le
        rw [mul_inv_cancel₀ (pow_pos hL1_pos 6).ne'] at hstep
        have hstep2 := mul_le_mul_of_nonneg_right hstep (inv_nonneg.mpr hpos6.le)
        rw [one_mul] at hstep2
        calc ((1 + ‖latticeFreqND L m‖) ^ 6)⁻¹
            ≤ L₁ ^ 6 * ((1 + ‖latticeFreqND L m‖) ^ 6 *
                ∏ j : Fin 3, ((1 + |(m j : ℝ)|) ^ 2)⁻¹) *
                ((1 + ‖latticeFreqND L m‖) ^ 6)⁻¹ := hstep2
          _ = L₁ ^ 6 * ∏ j : Fin 3, ((1 + |(m j : ℝ)|) ^ 2)⁻¹ := by
                field_simp [hpos6.ne']
      calc ‖latticeFreqND L m‖ ^ (2 * α) * ‖g (latticeFreqND L m)‖ ^ 2
          ≤ C_g ^ 2 * ((1 + ‖latticeFreqND L m‖) ^ 6)⁻¹ := hdiv
        _ ≤ C_g ^ 2 * (L₁ ^ 6 * ∏ j : Fin 3, ((1 + |(m j : ℝ)|) ^ 2)⁻¹) := by gcongr
        _ = C_g ^ 2 * L₁ ^ 6 * ∏ j : Fin 3, ((1 + |(m j : ℝ)|) ^ 2)⁻¹ := by ring
    calc ‖latticeFreqND L m‖ ^ (2 * α) * ((L ^ 3)⁻¹ ^ 2 * ‖g (latticeFreqND L m)‖ ^ 2)
        = (L ^ 3)⁻¹ ^ 2 * (‖latticeFreqND L m‖ ^ (2 * α) * ‖g (latticeFreqND L m)‖ ^ 2) := by ring
      _ ≤ (L ^ 3)⁻¹ ^ 2 * (C_g ^ 2 * L₁ ^ 6 *
            ∏ j : Fin 3, ((1 + |(m j : ℝ)|) ^ 2)⁻¹) := by gcongr
      _ = (L ^ 3)⁻¹ ^ 2 * C_g ^ 2 * L₁ ^ 6 *
            ∏ j : Fin 3, ((1 + |(m j : ℝ)|) ^ 2)⁻¹ := by ring
  let S_H : ℝ := Real.sqrt (L ^ 3 * ∑' m : Fin 3 → ℤ,
    ‖latticeFreqND L m‖ ^ (2 * α) *
      ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η₀) (latticeFreqND L m)‖ ^ 2)
  refine ⟨η₀, S_H, Real.sqrt_nonneg _, hη₀_ne, hη₀_L2_pos, hη₀_M, hη₀_L2_le, hsum, ?_⟩
  have htsum_nn : 0 ≤ L ^ 3 * ∑' m : Fin 3 → ℤ,
      ‖latticeFreqND L m‖ ^ (2 * α) *
        ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η₀) (latticeFreqND L m)‖ ^ 2 :=
    mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)
  rw [Real.sq_sqrt htsum_nn]

/-- **ZERO-ABSTRACT-HYPOTHESIS PILLAR #6B COHEN FUP → LITERAL 3D HELMHOLTZ PDE + 100% LIMITED-
APERTURE REGULARITY-BLIND FINITE-DIMENSIONAL GALERKIN SUPER-RESOLUTION:**
individual view masks `Y j` may be unbounded; ONLY `jointMask Y = ⋂ j, Y j` needs `ν`-line-porosity
in `[-h⁻¹, h⁻¹]³`! -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem helmholtz3D_fup_patchAdaptive_galerkin_superResolution (ν : ℝ) (hν : 0 < ν) :
    ∃ (β C h₀ : ℝ), 0 < β ∧ 0 < C ∧ 0 < h₀ ∧ h₀ ≤ 1 / 100 ∧
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (h : ℝ) (X : Set R3) (Y : ι → Set R3)
        (hX : MeasurableSet X) (hY : ∀ j, MeasurableSet (Y j)),
        h ∈ Set.Ioo 0 h₀ →
        ∀ (hXcube : X ⊆ cube (-1) 1), PorousOnBalls ν h 1 X →
        jointMask Y ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines ν 1 h⁻¹ (jointMask Y) →
        ∃ (hnorm : ‖spatialProj X hX *
            spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ C * h ^ β)
          (hCh : C * h ^ β < 1),
        ∀ (k_v : ι → ℝ) (θ_v : ι → R3), (∀ j, ‖θ_v j‖ = 1) →
        ∀ {k₀ L φ₁ φ₂ θ₁ θ₂ M_η : ℝ} (hk₀ : k₀ ≠ 0) (hRL : 2 * Real.sqrt 3 < L)
          (hφ : φ₁ < φ₂) (hθp : θ₁ < θ₂) (hM_η : 0 ≤ M_η),
          let S := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY
            (Real.sqrt_pos.mpr (by norm_num)) (cube_subset_closedBall_sqrt3 hXcube)
          let κ := Real.sqrt (Fintype.card ι : ℝ) * (1 - C * h ^ β)⁻¹
          let hL : 0 < L := by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
          ∃ R_b : ℝ, 0 < R_b ∧
            ∀ {α S_H : ℝ}, 0 < α → 0 ≤ S_H →
              0 < patchAdaptiveTwoStageWarmStartThresholdND 3 X (Real.sqrt 3) k₀ L M_η α S_H
                φ₁ φ₂ θ₁ θ₂ R_b ∧
              ∀ (η : LInfRd 3 X), ‖η‖ ≤ M_η →
                ‖lInfToSupportedL2ND hX (Real.sqrt_pos.mpr (by norm_num))
                    (cube_subset_closedBall_sqrt3 hXcube) η‖ ≤ R_b / 2 →
                Helmholtz3DPhysicalWavefieldCert k_v θ_v hX Y hY
                    (Real.sqrt_pos.mpr (by norm_num)) (cube_subset_closedBall_sqrt3 hXcube)
                    (lInfToSupportedL2ND hX (Real.sqrt_pos.mpr (by norm_num))
                      (cube_subset_closedBall_sqrt3 hXcube) η) ∧
                (Summable (fun m : Fin 3 → ℤ =>
                    ‖latticeFreqND L m‖ ^ (2 * α) *
                      ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2) →
                  (L ^ 3 * ∑' m : Fin 3 → ℤ,
                    ‖latticeFreqND L m‖ ^ (2 * α) *
                      ‖((L ^ 3 : ℝ) : ℂ)⁻¹ * 𝓕 (contrastExtND X η) (latticeFreqND L m)‖ ^ 2 ≤
                    S_H ^ 2) →
                  ∀ {δ : ℝ}, 0 < δ →
                    δ ≤ patchAdaptiveTwoStageWarmStartThresholdND 3 X (Real.sqrt 3) k₀ L M_η α S_H
                      φ₁ φ₂ θ₁ θ₂ R_b →
                  ∀ (A_noisy : R3 → ℝ → ℝ → ℂ),
                    (∀ (hs : 0 < patchReconScaleND (Real.sqrt 3) k₀ φ₁ φ₂ θ₁ θ₂ δ),
                      ∀ m ∈ latticeCubeND 3 (adaptiveLatticeOrder
                        (patchAdaptiveDyadicHorizonND 3 (Real.sqrt 3) k₀ L φ₁ φ₂ θ₁ θ₂ δ)),
                      ∀ j ∈ Finset.range (patchGrid1ND (Real.sqrt 3) k₀ φ₁ φ₂ θ₁ θ₂ δ),
                      ∀ ℓ ∈ Finset.range (patchGrid2ND (Real.sqrt 3) k₀ φ₁ φ₂ θ₁ θ₂ δ),
                        ‖A_noisy (latticeFreqND L m)
                            (chebRealNode φ₁ φ₂
                              (patchGrid1ND (Real.sqrt 3) k₀ φ₁ φ₂ θ₁ θ₂ δ) j)
                            (chebRealNode θ₁ θ₂
                              (patchGrid2ND (Real.sqrt 3) k₀ φ₁ φ₂ θ₁ θ₂ δ) ℓ) -
                          scatteringAmpRealND k₀ η
                            (cgoWavefieldL2ND (le_refl 3) hX (Real.sqrt_pos.mpr (by norm_num))
                              (cube_subset_closedBall_sqrt3 hXcube)
                              ((2 * Real.pi) • latticeFreqND L m) k₀ η hs hRL)
                            (sphereRealPointND (le_refl 3)
                              (cgoFrameND (le_refl 3) ((2 * Real.pi) • latticeFreqND L m))
                              (chebRealNode φ₁ φ₂
                                (patchGrid1ND (Real.sqrt 3) k₀ φ₁ φ₂ θ₁ θ₂ δ) j)
                              (chebRealNode θ₁ θ₂
                                (patchGrid2ND (Real.sqrt 3) k₀ φ₁ φ₂ θ₁ θ₂ δ) ℓ))‖ ≤ δ) →
                  ∀ (N_mat : ℕ), 1 ≤ N_mat →
                  ∀ (ϕ_δ : ι → L2R 3) (δ_gn : ℝ),
                    0 < δ_gn → 8 * κ * δ_gn ≤ R_b / 2 →
                    ‖ϕ_δ - S.forwardMap (lInfToSupportedL2ND hX (Real.sqrt_pos.mpr (by norm_num))
                        (cube_subset_closedBall_sqrt3 hXcube) η)‖ ≤ δ_gn →
                    let K₂ := patchAdaptiveGalerkinNoiseBalancedOrderND 3 (Real.sqrt 3) k₀ L α S_H
                      φ₁ φ₂ θ₁ θ₂ κ 4 δ δ_gn
                    let ρ₀ := patchAdaptiveReconLogConstND 3 X (Real.sqrt 3) k₀ L M_η α S_H
                      φ₁ φ₂ θ₁ θ₂ * (Real.log (1 / δ)) ^ (-(2 * α / (5 * (2 * α + (3 : ℝ)))))
                    let η_star := lInfToSupportedL2ND hX (Real.sqrt_pos.mpr (by norm_num))
                      (cube_subset_closedBall_sqrt3 hXcube) η
                    let recon := helmholtz3DPatchAdaptiveGalerkinRecon k_v θ_v hX Y hY
                      (Real.sqrt_pos.mpr (by norm_num)) (cube_subset_closedBall_sqrt3 hXcube)
                      (hnorm.trans_lt hCh) hk₀ hL hφ hθp hM_η δ K₂ N_mat A_noisy ϕ_δ
                    (Module.finrank ℂ (galerkinLatticeSubspaceND hX hL K₂) ≤ (2 * K₂ + 1) ^ 3 ∧
                      ∀ n : ℕ, recon n ∈ galerkinLatticeSubspaceND hX hL K₂) ∧
                    (∀ j ℓ : ℕ,
                      chebRealNode φ₁ φ₂ (patchGrid1ND (Real.sqrt 3) k₀ φ₁ φ₂ θ₁ θ₂ δ) j ∈
                        Set.Icc φ₁ φ₂ ∧
                      chebRealNode θ₁ θ₂ (patchGrid2ND (Real.sqrt 3) k₀ φ₁ φ₂ θ₁ θ₂ δ) ℓ ∈
                        Set.Icc θ₁ θ₂) ∧
                    (∀ n : ℕ, Nat.ceil (Real.log (ρ₀ / (2 * κ * δ_gn)) / Real.log 2) ≤ n →
                      ‖recon n - η_star‖ ≤ 10 * κ * δ_gn)) := by
  obtain ⟨β, C, h₀, hβ, hC, hh₀_pos, hh₀_le, hFUP⟩ :=
    fup_spatial_spectral_contraction (d := 3) ν hν
  refine ⟨β, C, h₀, hβ, hC, hh₀_pos, hh₀_le,
    fun {ι} _ _ h X Y hX hY hh hXcube hXpor hYcube hYpor => ?_⟩
  obtain ⟨hnorm, hCh⟩ := hFUP h X (jointMask Y) hX (measurableSet_jointMask Y hY) hh
    hXcube hXpor hYcube hYpor
  refine ⟨hnorm, hCh, fun k_v θ_v hθ {k₀ L φ₁ φ₂ θ₁ θ₂ M_η} hk₀ hRL hφ hθp hM_η => ?_⟩
  exact helmholtz3D_patchAdaptiveLepskii_optimal_linear_floor k_v θ_v hθ hX Y hY
    (Real.sqrt_pos.mpr (by norm_num)) (cube_subset_closedBall_sqrt3 hXcube) hnorm hCh hk₀ hRL
    hφ hθp hM_η

private theorem exists_twoView_fup_ball_3D (k_v : Fin 2 → ℝ) :
    let Y := twoViewBlindMask (maxWavenumber k_v)
    let hY := measurableSet_twoViewBlindMask (maxWavenumber k_v)
    ∃ (r α_fup : ℝ), 0 < r ∧ r ≤ 1 ∧ α_fup < 1 ∧
      ‖spatialProj (Metric.closedBall (0 : R3) r) isClosed_closedBall.measurableSet *
          spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup ∧
      0 < volume (Metric.closedBall (0 : R3) r) ∧
      (∀ j : Fin 2, ∀ B : ℝ, ∃ ζ ∈ Y j, B < ‖ζ‖) ∧
      0 < volume (jointMask Y) ∧
      (∀ j : Fin 2, ∀ ζ ∈ jointMask Y, |k_v j| / Real.pi < ‖ζ‖) := by
  intro Y hY
  let kM := maxWavenumber k_v
  obtain ⟨β, C, h₀, _, _, hh₀_pos, hh₀_le, hFUP⟩ :=
    fup_spatial_spectral_contraction (d := 3) (1 / 4) (by norm_num)
  let h : ℝ := min (h₀ / 2) ((|kM| / Real.pi + 3)⁻¹ / 2)
  have hh_pos : 0 < h := lt_min (half_pos hh₀_pos) (half_pos (inv_pos.mpr (by positivity)))
  have hh_lt_h₀ : h < h₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hh₀_pos)
  have hh_lt_k : h < (|kM| / Real.pi + 3)⁻¹ :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self (inv_pos.mpr (by positivity)))
  let r : ℝ := h / 8
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_le1 : r ≤ 1 := by dsimp only [r]; linarith only [hh_lt_h₀, hh₀_le]
  let X : Set R3 := Metric.closedBall (0 : R3) r
  have hX : MeasurableSet X := isClosed_closedBall.measurableSet
  have hXcube : X ⊆ cube (-1) 1 := closedBall_zero_subset_cube hr_le1
  have hXpos : 0 < volume X := by
    rw [volume_closedBall_R3 _ hr_pos.le]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hXpor : PorousOnBalls (1 / 4) h 1 X :=
    porousOnBalls_closedBall (by norm_num) hh_pos.le le_rfl (0 : R3)
  have hJ_eq : jointMask Y = superEwaldMask3D kM := jointMask_twoViewBlindMask kM
  have hYcube : jointMask Y ⊆ cube (-h⁻¹) h⁻¹ := by
    rw [hJ_eq]; exact superEwaldMask3D_subset_cube kM hh_pos hh_lt_k
  have hYpor : PorousOnLines (1 / 4) 1 h⁻¹ (jointMask Y) := by
    rw [hJ_eq]; exact porousOnLines_superEwaldMask3D kM h
  obtain ⟨hnorm, hCh_lt⟩ :=
    hFUP h X (jointMask Y) hX (measurableSet_jointMask Y hY) ⟨hh_pos, hh_lt_h₀⟩
      hXcube hXpor hYcube hYpor
  refine ⟨r, C * h ^ β, hr_pos, hr_le1, hCh_lt, hnorm, hXpos, twoViewBlindMask_unbounded kM, ?_, ?_⟩
  · rw [hJ_eq]; exact volume_superEwaldMask3D_pos kM
  · intro j ζ hζ
    rw [hJ_eq] at hζ
    have hgt := superEwaldMask3D_outside_ewaldBall kM hζ
    have hk_le : |k_v j| ≤ |kM| := by
      rw [abs_of_nonneg (maxWavenumber_nonneg k_v)]
      exact abs_le_maxWavenumber k_v j
    have hdiv : |k_v j| / Real.pi ≤ |kM| / Real.pi :=
      div_le_div_of_nonneg_right hk_le Real.pi_pos.le
    exact lt_of_le_of_lt hdiv hgt

/-- **Limited-Aperture Regularity-Blind Stage 1 → 100% Finite-Dim 3D Helmholtz Galerkin Optimal
Linear Floor Guarantee (`≤ 10 κ δ_gn`):**
for a concrete scatterer `η₀ ∈ L^∞(X)` in the basin `R_b`, packages the complete Stage 1 + Stage 2
guarantee: strictly-in-patch Chebyshev sampling inside `[φ₁, φ₂] × [θ₁, θ₂]`, strict finite-dim
membership in `V_{K₂}` (`finrank ℂ V_{K₂} ≤ (2 K₂ + 1)³`), and `‖recon n - η_*‖ ≤ 10 κ δ_gn` in
`⌈log₂(ρ₀ / (2 κ δ_gn))⌉` polynomial Galerkin steps! -/
def Helmholtz3DPatchAdaptiveOptimalGuarantee {ι : Type*} [Fintype ι]
    (k_v : ι → ℝ) (θ_v : ι → R3) {X : Set R3} (hX : MeasurableSet X)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {α_fup : ℝ}
    (hnorm : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup)
    (hα1 : α_fup < 1) {k₀ L : ℝ} (hk₀ : k₀ ≠ 0) (hRL : 2 * R < L)
    {φ₁ φ₂ θ₁ θ₂ M_η α S_H R_b : ℝ} (hφ : φ₁ < φ₂) (hθp : θ₁ < θ₂) (hM_η : 0 ≤ M_η)
    (η₀ : LInfRd 3 X) : Prop :=
  let S := multiAngleHelmholtz3DSystem k_v θ_v hX Y hY hR hXsub
  let κ := Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹
  let hL : 0 < L := by linarith only [hR, hRL]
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
          scatteringAmpRealND k₀ η₀
            (cgoWavefieldL2ND (le_refl 3) hX hR hXsub
              ((2 * Real.pi) • latticeFreqND L m) k₀ η₀ hs hRL)
            (sphereRealPointND (le_refl 3)
              (cgoFrameND (le_refl 3) ((2 * Real.pi) • latticeFreqND L m))
              (chebRealNode φ₁ φ₂ (patchGrid1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) j)
              (chebRealNode θ₁ θ₂ (patchGrid2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) ℓ))‖ ≤ δ) →
  ∀ (N_mat : ℕ), 1 ≤ N_mat →
  ∀ (ϕ_δ : ι → L2R 3) (δ_gn : ℝ),
    0 < δ_gn → 8 * κ * δ_gn ≤ R_b / 2 →
    ‖ϕ_δ - S.forwardMap (lInfToSupportedL2ND hX hR hXsub η₀)‖ ≤ δ_gn →
    let K₂ := patchAdaptiveGalerkinNoiseBalancedOrderND 3 R k₀ L α S_H φ₁ φ₂ θ₁ θ₂ κ 4 δ δ_gn
    let ρ₀ := patchAdaptiveReconLogConstND 3 X R k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂ *
      (Real.log (1 / δ)) ^ (-(2 * α / (5 * (2 * α + (3 : ℝ)))))
    let η_star := lInfToSupportedL2ND hX hR hXsub η₀
    let recon := helmholtz3DPatchAdaptiveGalerkinRecon k_v θ_v hX Y hY hR hXsub
      (hnorm.trans_lt hα1) hk₀ hL hφ hθp hM_η δ K₂ N_mat A_noisy ϕ_δ
    (Module.finrank ℂ (galerkinLatticeSubspaceND hX hL K₂) ≤ (2 * K₂ + 1) ^ 3 ∧
      ∀ n : ℕ, recon n ∈ galerkinLatticeSubspaceND hX hL K₂) ∧
    (∀ j ℓ : ℕ,
      chebRealNode φ₁ φ₂ (patchGrid1ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) j ∈ Set.Icc φ₁ φ₂ ∧
      chebRealNode θ₁ θ₂ (patchGrid2ND R k₀ φ₁ φ₂ θ₁ θ₂ δ) ℓ ∈ Set.Icc θ₁ θ₂) ∧
    (∀ n : ℕ, Nat.ceil (Real.log (ρ₀ / (2 * κ * δ_gn)) / Real.log 2) ≤ n →
      ‖recon n - η_star‖ ≤ 10 * κ * δ_gn)

-- Discharges `hnorm` itself on super-Ewald (FUP) masks, where it holds, so the deprecated
-- carrier is used legitimately; the deprecation (atlas-lean PR #728) is about Ewald apertures.
set_option linter.deprecated false in
/-- **CONSTRUCTIVE NON-VACUOUS TWO-VIEW BLIND-CONE SUPER-EWALD 3D HELMHOLTZ CAPSTONE:**
for EVERY two-view illumination pair `(k_v, θ_v)` (`‖θ_v j‖ = 1`), EVERY nonzero CGO wavenumber
`k₀ ≠ 0`, EVERY arbitrary detector patch `[φ₁, φ₂] × [θ₁, θ₂] ⊂ S²`, EVERY `M_η > 0`, EVERY
`α > 0`, and EVERY enclosing box `L > 2`, on `Y := twoViewBlindMask (maxWavenumber k_v)`:
1. BOTH per-view masks `Y 0`, `Y 1` are **unbounded** (each missing an entire half-space!);
2. Their joint unobserved mask `jointMask Y = superEwaldMask3D (maxWavenumber k_v)` has positive
   volume and lies **100% strictly outside BOTH Ewald diffraction spheres**;
3. There explicitly exist a positive-volume 3D scatterer ball `X = closedBall 0 r ⊆ [-1, 1]³`
   (`0 < r ≤ 1`), a Galerkin basin `R_b > 0`, AND a **strictly nonzero smooth `C_c^∞(X)` scatterer
   `η₀ ≠ 0`** satisfying simultaneously:
   - `Helmholtz3DPhysicalWavefieldCert` (whole-space distributional PDE + classical exterior PDE +
     exact `O(r⁻²)` far-field expansion + literal outgoing Sommerfeld radiation for BOTH views!),
   - finite periodic `H^α(Q_L)` lattice Sobolev energy `≤ S_H²`, AND
   - `Helmholtz3DPatchAdaptiveOptimalGuarantee`: 100% limited-aperture `[φ₁, φ₂] × [θ₁, θ₂]`,
     integral-free, measurability-free, regularity-blind Stage 1 → 100% finite-dimensional
     (`ZERO Ring.inverse`) Stage-2 Galerkin recovery of `η₀` down to the **pure optimal linear
     floor `≤ 10 κ δ_gn`**! -/
theorem helmholtz3D_twoView_blindCone_patchAdaptive_galerkin_capstone
    (k_v : Fin 2 → ℝ) (θ_v : Fin 2 → R3) (hθ : ∀ j, ‖θ_v j‖ = 1)
    {k₀ L φ₁ φ₂ θ₁ θ₂ M_η α : ℝ} (hk₀ : k₀ ≠ 0) (hL2 : 2 < L)
    (hφ : φ₁ < φ₂) (hθp : θ₁ < θ₂) (hM_η : 0 < M_η) (hα : 0 < α) :
    let Y := twoViewBlindMask (maxWavenumber k_v)
    let hY := measurableSet_twoViewBlindMask (maxWavenumber k_v)
    ∃ (r α_fup : ℝ) (hr : 0 < r) (hr_le1 : r ≤ 1) (hα1 : α_fup < 1)
      (hnorm : ‖spatialProj (Metric.closedBall (0 : R3) r) isClosed_closedBall.measurableSet *
          spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤ α_fup),
      let X : Set R3 := Metric.closedBall (0 : R3) r
      let hX : MeasurableSet X := isClosed_closedBall.measurableSet
      0 < volume X ∧
      (∀ j : Fin 2, ∀ B : ℝ, ∃ ζ ∈ Y j, B < ‖ζ‖) ∧
      0 < volume (jointMask Y) ∧
      (∀ j : Fin 2, ∀ ζ ∈ jointMask Y, |k_v j| / Real.pi < ‖ζ‖) ∧
      ∃ (R_b : ℝ) (η₀ : LInfRd 3 X) (S_H : ℝ),
        0 < R_b ∧ 0 ≤ S_H ∧
        η₀ ≠ 0 ∧ 0 < ‖lInfToSupportedL2ND hX hr Subset.rfl η₀‖ ∧
        ‖η₀‖ ≤ M_η ∧ ‖lInfToSupportedL2ND hX hr Subset.rfl η₀‖ ≤ R_b / 2 ∧
        0 < patchAdaptiveTwoStageWarmStartThresholdND 3 X r k₀ L M_η α S_H φ₁ φ₂ θ₁ θ₂ R_b ∧
        Helmholtz3DPhysicalWavefieldCert k_v θ_v hX Y hY hr Subset.rfl
          (lInfToSupportedL2ND hX hr Subset.rfl η₀) ∧
        Helmholtz3DPatchAdaptiveOptimalGuarantee k_v θ_v hX Y hY hr Subset.rfl hnorm hα1 hk₀
          (by linarith only [hr_le1, hL2] : 2 * r < L) hφ hθp hM_η.le
          (α := α) (S_H := S_H) (R_b := R_b) η₀ := by
  intro Y hY
  obtain ⟨r, α_fup, hr_pos, hr_le1, hα1, hnorm, hXpos, hunb, hJvol, hJewald⟩ :=
    exists_twoView_fup_ball_3D k_v
  have hLr : 2 * r < L := by linarith only [hr_le1, hL2]
  obtain ⟨R_b, hRb_pos, hmain⟩ :=
    helmholtz3D_patchAdaptiveLepskii_optimal_linear_floor k_v θ_v hθ
      isClosed_closedBall.measurableSet Y hY hr_pos Subset.rfl hnorm hα1 hk₀ hLr hφ hθp hM_η.le
  obtain ⟨η₀, S_H, hSH_nn, hη₀_ne, hη₀_L2_pos, hη₀_M, hη₀_Rb, hsob_sum, hsob_le⟩ :=
    exists_smooth_periodicSobolev_ball_witness_3D hr_pos hM_η hRb_pos hα hLr
  obtain ⟨hth_pos, hη_res⟩ := hmain hα hSH_nn
  obtain ⟨hcert, hrec⟩ := hη_res η₀ hη₀_M hη₀_Rb
  have hguar : Helmholtz3DPatchAdaptiveOptimalGuarantee k_v θ_v isClosed_closedBall.measurableSet
      Y hY hr_pos Subset.rfl hnorm hα1 hk₀ hLr hφ hθp hM_η.le
      (α := α) (S_H := S_H) (R_b := R_b) η₀ :=
    hrec hsob_sum hsob_le
  exact ⟨r, α_fup, hr_pos, hr_le1, hα1, hnorm, hXpos, hunb, hJvol, hJewald,
    R_b, η₀, S_H, hRb_pos, hSH_nn, hη₀_ne, hη₀_L2_pos, hη₀_M, hη₀_Rb, hth_pos, hcert, hguar⟩

end FUPAndTwoViewSmoothWitness3D

end MathlibExt.Analysis.Scattering.Helmholtz3DFullyDiscreteAdaptiveRecon
