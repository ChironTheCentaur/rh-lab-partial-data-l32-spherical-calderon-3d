/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D

/-!
# The noisy data-only reconstruction without the existence hypothesis (rung NS-5a)

`NoisyReconstructionRate3D` (NS-4) bounds the regularised reconstruction `dataRecon` of
`𝓕(1_X η)(ξ₀/2π)` from noisy far-field data `A`, **conditionally** on the existence of an
admissible approximate solution `g` of the noisy truncated `h`-equation. This file removes that
hypothesis: for measurable data the true Novikov pairing `h = hSol(V₀)` (`V₀` the solution of the
Novikov volume equation at `ζ₂(ξ₀, k, s)`) is admissible, with an explicit a-priori bound `G` and an
explicit tolerance `ε`, both computed from `k, R, M, X, L, s, Ξ, δ` and the face constants only.

## Main results

* `measurable_dataSum_faceVec`: for jointly measurable data `A`, `ξ ↦ dataSum k μ' μᵢ(ξ) N A` is
  measurable (the quadrature nodes and weights are measurable in the face variable).
* `norm_physTotal_novikovSol_le`: `‖U₀ V₀‖ ≤ cgoWaveConst = e^{R‖Im ζ₂‖}(|X|^{1/2} + L^{3/2})`
  above `s ≥ L k² M/π`.
* `norm_hSol_le_trueHBound`: `|h_i(ξ)| ≤ trueHBound = M |X|^{1/2} cgoWaveConst e^{2πRΞ}` on the ball
  `|ξ| ≤ Ξ`.
* `noisyAdmissible_hSol`: the true `h` is `NoisyAdmissible` for the noisy coefficients at
  `G = trueHBound`, `ε = trueResid`, where
  `trueResid = εn (2 + k² G faceMassBound) + k² M U |X| e^{2πRΞ} C_h faceTail`
  (`εn = noiseErr`, `U = physTotalBound`, `C_h = M |X|^{1/2} cgoWaveConst`).
* `norm_dataRecon_sub_fourier_le_uncond` (**headline**): the NS-4 rate with the hypothesis
  `∃ g, NoisyAdmissible …` discharged, for every passive `‖η‖_∞ ≤ M` and every measurable `A`
  within `δ ∈ (0, 1]` of its far field.
* `tendsto_dataReconBound_uncond`: as `δ → 0⁺` the bound tends to an explicit `δ`-free limit
  (face-tail terms in `Ξ` plus the exact-data rate in `s`).

## Scope

`s(δ), Ξ(δ)` are not chosen here, and the face constants are not yet written as functions of `s`;
see NS-5b / NS-5c in `SCOPE.md`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D

open MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace Laplacian FourierTransform

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D
open MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D
open MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D
open MathlibExt.Analysis.Scattering.NovikovFarFieldExplicitWeights3D
open MathlibExt.Analysis.Scattering.NovikovExplicitWeightsDecomposition3D
open MathlibExt.Analysis.Scattering.YukawaAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzVolumeNearFieldBound
open MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D
open MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D
open MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D
open MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D
open MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D
open MathlibExt.Analysis.Scattering.NovikovHEquation3D
open MathlibExt.Analysis.Scattering.NovikovDataOnlyReconstruction3D
open MathlibExt.Analysis.Scattering.CGOPlaneWaveQuadrature3D
open MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature
open MathlibExt.Analysis.Scattering.NoisyDataPair3D
open MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D
open MathlibExt.Analysis.Scattering.NoisyHEquationInverseBound3D
open MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D
open MathlibExt.Analysis.Scattering.ExplicitResolventBound3D
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
open MathlibExt.Analysis.Scattering.NoisyDualRungeRate3D
open MathlibExt.Analysis.Scattering.NoisyReconstructionRate3D

variable {X : Set R3}

/-! ### Section 1: the noisy coefficients are measurable in the face variable -/

section Measurability

theorem continuous_lift3 : Continuous fun p : R2 × ℝ => lift3 p.1 p.2 := by
  unfold lift3
  fun_prop

theorem continuous_faceVec_re (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) :
    Continuous fun ξ : R2 => (faceVec k σ ξ).re := by
  have hr : Continuous fun ξ : R2 => rate0 k ξ := by unfold rate0; fun_prop
  have h2 : Continuous fun ξ : R2 => ((-(2 * Real.pi)) • ξ, (rate0 k ξ).im) := by fun_prop
  exact σ.symm.continuous.comp (continuous_lift3.comp h2)

theorem continuous_faceVec_im (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) :
    Continuous fun ξ : R2 => (faceVec k σ ξ).im := by
  have hr : Continuous fun ξ : R2 => rate0 k ξ := by unfold rate0; fun_prop
  have h2 : Continuous fun ξ : R2 => ((0 : R2), -(rate0 k ξ).re) :=
    continuous_const.prodMk (Complex.continuous_re.comp hr).neg
  exact σ.symm.continuous.comp (continuous_lift3.comp h2)

theorem continuous_quadWeight (M N j : ℕ) : Continuous fun τ : ℝ => quadWeight M N τ j := by
  unfold quadWeight
  fun_prop

/-- **The data sum is measurable in the face variable** for jointly measurable data. -/
theorem measurable_dataSum_faceVec (k : ℝ) {A : R3 → R3 → ℂ}
    (hA : Measurable (Function.uncurry A)) (μ' : ComplexVec3) (σ : R3 ≃ₗᵢ[ℝ] R3) (N : ℕ) :
    Measurable fun ξ : R2 => dataSum k μ' (faceVec k σ ξ) N A := by
  have hre := continuous_faceVec_re k σ
  have him := continuous_faceVec_im k σ
  have hset : MeasurableSet {ξ : R2 | (faceVec k σ ξ).im = 0} :=
    (isClosed_eq him continuous_const).measurableSet
  have e : (fun ξ : R2 => dataSum k μ' (faceVec k σ ξ) N A) = fun ξ =>
      if (faceVec k σ ξ).im = 0 then
        ∑ i ∈ qSet μ' N, qWt k μ' N i * 1 * A (-qDir k μ' N i) (k⁻¹ • (faceVec k σ ξ).re)
      else ∑ i ∈ qSet μ' N, ∑ j ∈ Finset.range (2 * N + 1),
        qWt k μ' N i * quadWeight (2 * N + 1) N (cgoTau (faceVec k σ ξ) k) j *
          A (-qDir k μ' N i) (quadDir (faceVec k σ ξ) (2 * N + 1) j) := by
    funext ξ
    unfold dataSum
    split_ifs with h <;> simp [qSet, qWt, qDir, h]
  rw [e]
  refine Measurable.ite hset ?_ ?_
  · refine Finset.measurable_sum _ fun i _ => ?_
    exact measurable_const.mul (hA.comp (measurable_const.prodMk
      ((hre.const_smul k⁻¹).measurable)))
  · refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    have hτ : Measurable fun ξ : R2 => cgoTau (faceVec k σ ξ) k := by
      unfold cgoTau
      exact ((hre.norm.add him.norm).div_const k).measurable.log
    have hw : Measurable fun ξ : R2 => quadWeight (2 * N + 1) N (cgoTau (faceVec k σ ξ) k) j :=
      (continuous_quadWeight _ _ _).measurable.comp hτ
    have hd : Measurable fun ξ : R2 => quadDir (faceVec k σ ξ) (2 * N + 1) j := by
      have hu : Measurable fun ξ : R2 => cgoU (faceVec k σ ξ) := by
        unfold cgoU
        exact Measurable.smul (hre.norm.measurable.inv) hre.measurable
      have hv : Measurable fun ξ : R2 => cgoV (faceVec k σ ξ) := by
        unfold cgoV
        exact Measurable.smul (him.norm.measurable.inv) him.measurable
      unfold quadDir
      exact (hu.const_smul (Real.cos (nodeAngle (2 * N + 1) j))).add
        (hv.const_smul (Real.sin (nodeAngle (2 * N + 1) j)))
    exact (measurable_const.mul hw).mul (hA.comp (measurable_const.prodMk hd))

theorem measurable_noisyPair_faceVec (k : ℝ) {A : R3 → R3 → ℂ}
    (hA : Measurable (Function.uncurry A)) (μ' : ComplexVec3) (σ : R3 ≃ₗᵢ[ℝ] R3) (N : ℕ) :
    Measurable fun ξ : R2 => noisyPair k A μ' (faceVec k σ ξ) N :=
  measurable_const.mul (measurable_dataSum_faceVec k hA μ' σ N)

end Measurability

/-! ### Section 2: the true `h` and its a-priori bound -/

section TrueH

variable {R : ℝ}

/-- The explicit `L²(X)` size of a CGO wave with `‖r‖ ≤ 1`:
`e^{R‖Im ζ‖} (|X|^{1/2} + L^{3/2})`. -/
def cgoWaveConst (R L : ℝ) (X : Set R3) (ζ : ComplexVec3) : ℝ :=
  Real.exp (‖ζ.im‖ * R) * ((volume X).toReal ^ (1 / 2 : ℝ) + Real.sqrt (L ^ 3))

theorem cgoWaveConst_nonneg (R L : ℝ) (X : Set R3) (ζ : ComplexVec3) :
    0 ≤ cgoWaveConst R L X ζ := by
  unfold cgoWaveConst
  positivity

/-- The threshold `s ≥ L k² M/π` gives the NS threshold `L k² ‖η‖/(2π) < s`. -/
theorem lt_of_threshold {k L M s : ℝ} (hL : 0 < L) (hs : 0 < s) {m : ℝ} (hmM : m ≤ M)
    (hsM : L * k ^ 2 * M / Real.pi ≤ s) : L * k ^ 2 * m / (2 * Real.pi) < s := by
  have hπ := Real.pi_pos
  have h1 : L * k ^ 2 * m / (2 * Real.pi) ≤ L * k ^ 2 * M / (2 * Real.pi) := by gcongr
  have h2 : L * k ^ 2 * M / (2 * Real.pi) = (L * k ^ 2 * M / Real.pi) / 2 := by
    field_simp
  linarith

/-- **`‖U₀ V‖ ≤ cgoWaveConst`** for the solution `V` of the Novikov volume equation, above
`s ≥ L k² M/π`. -/
theorem norm_physTotalCLM_novikovSol_le {k : ℝ} (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}
    (hadm : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (hRL : 2 * R < L) {M : ℝ}
    (hηM : ‖η‖ ≤ M) (hsM : L * k ^ 2 * M / Real.pi ≤ c) (V : L2X X)
    (hV : NovikovEq k hX hR hXsub η ζ b hadm hL V) :
    ‖physTotalCLM k hX hR hXsub η hunit V‖ ≤ cgoWaveConst R L X ζ := by
  have hc_big := lt_of_threshold hL hadm.pos hηM hsM
  have hae := (novikov_volume_equation hX hR hXsub η hunit hadm hL hRL hc_big).2 V hV
  have hr := norm_cgoRemainderG_le_one ζ b k hX η hadm hL hηM hsM
  have hw := eLpNorm_cgoWaveR_le hX hXsub ζ (b := b) hL hRL (cgoRemainderG ζ b k hX η hadm hL)
  rw [Lp.norm_def, eLpNorm_congr_ae ((physTotalCLM_ae k hX hR hXsub η hunit V).trans hae)]
  refine ENNReal.toReal_le_of_le_ofReal (cgoWaveConst_nonneg R L X ζ)
    (hw.trans (ENNReal.ofReal_le_ofReal ?_))
  unfold cgoWaveConst
  have := Real.exp_pos (‖ζ.im‖ * R)
  gcongr
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hr

/-- Pointwise bound on the pairing `h = hSol V`: `|h_i(ξ)| ≤ ‖P‖ |X|^{1/2} ‖U₀V‖ e^{R t(ξ)}`. -/
theorem norm_hSol_le {k : ℝ} (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (V : L2X X) (i : Fin 6) (ξ : R2) :
    ‖hSol k hX hR hXsub η V i ξ‖ ≤ ‖pairCLM η‖ * sqrtVol X *
      ‖physTotalCLM k hX hR hXsub η hunit V‖ *
        Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) := by
  rw [hSol, wavePair_eq_pairCLM hX hR hXsub η hunit]
  refine ((pairCLM η).le_opNorm₂ _ _).trans ?_
  have h1 := norm_cgoPlaneWaveL2_negFaceVec_le hX hXsub k (faceIso i) ξ
  have := norm_nonneg (pairCLM η)
  have := norm_nonneg (physTotalCLM k hX hR hXsub η hunit V)
  calc ‖pairCLM η‖ * ‖cgoPlaneWaveL2 (negVec (faceVec k (faceIso i) ξ)) hX hXsub‖ *
        ‖physTotalCLM k hX hR hXsub η hunit V‖
      ≤ ‖pairCLM η‖ * (sqrtVol X *
          Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) *
          ‖physTotalCLM k hX hR hXsub η hunit V‖ := by gcongr
    _ = _ := by ring

/-- On the ball `|ξ| ≤ Ξ`: `t(ξ) ≤ 2πΞ`. -/
theorem sqrt_le_of_mem_ball {k Ξ : ℝ} {ξ : R2} (hξ : ‖ξ‖ ≤ Ξ) :
    Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2) ≤ 2 * Real.pi * Ξ := by
  have h0 := norm_nonneg ξ
  have hπ := Real.pi_pos
  have hΞ : 0 ≤ Ξ := h0.trans hξ
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have : ‖ξ‖ ^ 2 ≤ Ξ ^ 2 := by gcongr
  nlinarith [sq_nonneg k, sq_nonneg Real.pi]

theorem exp_le_of_mem_ball (hR : 0 ≤ R) {k Ξ : ℝ} {ξ : R2} (hξ : ‖ξ‖ ≤ Ξ) :
    Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) ≤
      Real.exp (2 * Real.pi * R * Ξ) := by
  refine Real.exp_le_exp.mpr ?_
  have := mul_le_mul_of_nonneg_left (sqrt_le_of_mem_ball (k := k) hξ) hR
  linarith

/-- The a-priori constant of the true `h`: `C_h = M |X|^{1/2} cgoWaveConst`, so
`|h_i(ξ)| ≤ C_h e^{R t(ξ)}` everywhere. -/
def trueHConst (R L M : ℝ) (X : Set R3) (ζ : ComplexVec3) : ℝ :=
  M * sqrtVol X * cgoWaveConst R L X ζ

/-- The a-priori bound of the true `h` on the ball `|ξ| ≤ Ξ`: `G = C_h e^{2πRΞ}`. -/
def trueHBound (R L M : ℝ) (X : Set R3) (ζ : ComplexVec3) (Ξ : ℝ) : ℝ :=
  trueHConst R L M X ζ * Real.exp (2 * Real.pi * R * Ξ)

theorem trueHConst_nonneg (R L : ℝ) {M : ℝ} (hM : 0 ≤ M) (X : Set R3) (ζ : ComplexVec3) :
    0 ≤ trueHConst R L M X ζ := by
  unfold trueHConst
  have := sqrtVol_nonneg X
  have := cgoWaveConst_nonneg R L X ζ
  positivity

theorem trueHBound_nonneg (R L : ℝ) {M : ℝ} (hM : 0 ≤ M) (X : Set R3) (ζ : ComplexVec3)
    (Ξ : ℝ) : 0 ≤ trueHBound R L M X ζ Ξ := by
  unfold trueHBound
  have := trueHConst_nonneg R L hM X ζ
  positivity

end TrueH

/-! ### Section 3: the true `h` is admissible -/

section Admissible

variable {R : ℝ}

/-- **The explicit tolerance** at which the true `h` solves the noisy truncated equation:
`εn (2 + k² G faceMassBound) + k² M U |X| e^{2πRΞ} C_h faceTail(Ξ)`, `G = trueHBound`,
`C_h = trueHConst`, `U = physTotalBound`. -/
def trueResid (k a R : ℝ) (hR : 0 < R) (M : ℝ) (X : Set R3) {L : ℝ} (hL : 0 < L)
    (χ : R3 → ℂ) (ξ₀ : R3) {s : ℝ} (hs : 0 < s) (Ξ εn : ℝ) : ℝ :=
  εn * (2 + (k ^ 2 * trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ) *
      faceMassBound k a R (admissible_cgoVec2 ξ₀ k hs) hL χ) +
    k ^ 2 * M * physTotalBound k hR M X * sqrtVol X ^ 2 * Real.exp (2 * Real.pi * R * Ξ) *
      trueHConst R L M X (cgoVec2 ξ₀ k s) * faceTail k a R (admissible_cgoVec2 ξ₀ k hs) hL χ Ξ

/-- **Row residual, generic.** If `g_j = A₀ + Σᵢ ∫ K_i B_i k² g_i` (full face integrals), then the
residual of the truncated equation with coefficients `Ã₀, B̃` is at most
`εn (2 + k² G Σᵢ∫|K_i|e^{2Rt}) + T`, `T` a bound for the face tails. -/
theorem norm_row_resid_le {k Ξ : ℝ} {K : Fin 6 → R2 → ℂ} {A₀ A₀' gj : ℂ}
    {B B' g : Fin 6 → R2 → ℂ} {εn G T : ℝ} (hεn : 0 ≤ εn) (hG : 0 ≤ G)
    (hKm : ∀ i, Integrable (fun ξ : R2 => ‖K i ξ‖ * Real.exp (2 * R *
      Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))))
    (hB : ∀ i, IntegrableOn (fun ξ => K i ξ * (B i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ)))
      (closedBall (0 : R2) Ξ))
    (hB' : ∀ i, IntegrableOn (fun ξ => K i ξ * (B' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ)))
      (closedBall (0 : R2) Ξ))
    (hR : 0 ≤ R)
    (hrow : gj = A₀ + ∑ i : Fin 6, ∫ ξ : R2, K i ξ * (B i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ)))
    (hA : ‖A₀ - A₀'‖ ≤ εn) (hBB : ∀ i, ∀ ξ ∈ closedBall (0 : R2) Ξ, ‖B' i ξ - B i ξ‖ ≤ εn)
    (hgG : ∀ i, ∀ᵐ ξ : R2, ξ ∈ closedBall (0 : R2) Ξ → ‖g i ξ‖ ≤ G)
    (htail : ‖∑ i : Fin 6, ((∫ ξ : R2, K i ξ * (B i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) -
        ∫ ξ in closedBall (0 : R2) Ξ, K i ξ * (B i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ)))‖ ≤ T) :
    ‖gj - A₀' - ∑ i : Fin 6, ∫ ξ in closedBall (0 : R2) Ξ,
        K i ξ * (B' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))‖ ≤
      εn * (2 + k ^ 2 * G * ∑ i : Fin 6, ∫ ξ : R2, ‖K i ξ‖ *
        Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) + T := by
  have h1 := norm_truncValue_sub_le (R := R) (k := k) (Ξ := Ξ) (K := K) (P₀ := 0) (P₀' := 0)
    (P := B) (P' := B') (g := g) hεn hG hKm hB hB' hR (by simpa using hεn) hBB hgG
  unfold truncValue at h1
  simp only [zero_add] at h1
  have e : gj - A₀' - ∑ i : Fin 6, ∫ ξ in closedBall (0 : R2) Ξ,
        K i ξ * (B' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ)) =
      (A₀ - A₀') + ∑ i : Fin 6, ((∫ ξ : R2, K i ξ * (B i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) -
        ∫ ξ in closedBall (0 : R2) Ξ, K i ξ * (B i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) -
      ((∑ i : Fin 6, ∫ ξ in closedBall (0 : R2) Ξ,
          K i ξ * (B' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) -
        ∑ i : Fin 6, ∫ ξ in closedBall (0 : R2) Ξ,
          K i ξ * (B i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) := by
    rw [hrow, Finset.sum_sub_distrib]
    ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add hA htail)) h1).trans (le_of_eq ?_)
  ring

/-- The face integrand with a noisy pairing `Pn` (measurable, within `εn` of `cwPair(μ', μᵢ)` on
the ball) and a bounded measurable `g` is integrable on the ball. -/
theorem integrableOn_faceK_noisy {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ} (h : FaddeevAdmissible ζ b c)
    {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r)
    {a : ℝ} (hRa : 2 * R < a) (μ' : ComplexVec3) (i : Fin 6) {Ξ : ℝ} {Pn : R2 → ℂ}
    (hPm : Measurable Pn) {εn : ℝ}
    (hPn : ∀ ξ ∈ closedBall (0 : R2) Ξ,
      ‖Pn ξ - cwPair k hX hR hXsub η μ' (faceVec k (faceIso i) ξ)‖ ≤ εn)
    {g : R2 → ℂ} (hgm : AEStronglyMeasurable g volume) {G : ℝ}
    (hgG : ∀ᵐ ξ : R2, ξ ∈ closedBall (0 : R2) Ξ → ‖g ξ‖ ≤ G) :
    IntegrableOn (fun ξ => faceK k a i h hL χ ξ * (Pn ξ * (((k ^ 2 : ℝ) : ℂ) * g ξ)))
      (closedBall (0 : R2) Ξ) := by
  obtain ⟨C0, hC0def⟩ : ∃ C0, C0 = ‖pairCLM η‖ * ‖physTotalCLM k hX hR hXsub η hunit‖ *
      (sqrtVol X ^ 2 * Real.exp (‖μ'.im‖ * R)) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C0 := by
    rw [hC0def]
    have := sqrtVol_nonneg X
    positivity
  refine integrableOn_faceK_mul hk h hL hr hrL hχ hχc hχs hR.le hRa i
    ((hPm.aestronglyMeasurable.mul (aestronglyMeasurable_const.mul hgm)).restrict)
    (C := (C0 + |εn|) * (k ^ 2 * |G|)) ?_
  filter_upwards [ae_restrict_of_ae hgG, ae_restrict_mem measurableSet_closedBall]
    with ξ hξ hm
  have hP := norm_cwPair_faceVec_le hX hR hXsub η hunit μ' (faceIso i) ξ
  rw [← hC0def] at hP
  have h2 := exp_le_exp_two hR.le k ξ
  have hk2 : ‖(((k ^ 2 : ℝ) : ℂ))‖ = k ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hGa : ‖g ξ‖ ≤ |G| := (hξ hm).trans (le_abs_self G)
  have hPn' : ‖Pn ξ‖ ≤ (C0 + |εn|) *
      Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) := by
    have e1 : ‖Pn ξ‖ ≤ ‖cwPair k hX hR hXsub η μ' (faceVec k (faceIso i) ξ)‖ + εn := by
      have := norm_le_insert' (Pn ξ) (cwPair k hX hR hXsub η μ' (faceVec k (faceIso i) ξ))
      linarith [hPn ξ hm]
    have e2 : εn ≤ |εn| * Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) :=
      (le_abs_self εn).trans (le_mul_of_one_le_right (abs_nonneg _) h2.2)
    have e3 := hP.trans (mul_le_mul_of_nonneg_left h2.1 hC0)
    nlinarith
  rw [norm_mul, norm_mul, hk2]
  calc ‖Pn ξ‖ * (k ^ 2 * ‖g ξ‖)
      ≤ ((C0 + |εn|) * Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) *
          (k ^ 2 * |G|) := by gcongr
    _ = _ := by ring

/-- **The face tails of the true `h`-equation** on a row `|ξ'| ≤ Ξ`:
`|Σᵢ (∫ - ∫_{|ξ|≤Ξ}) K_i B_i k² h_i| ≤ k² M U |X| e^{2πRΞ} C_h faceTail(Ξ)`. -/
theorem norm_trueTail_le {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X) (hηM : ‖η‖ ≤ M)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    {U : ℝ} (hU : ‖physTotalCLM k hX hR hXsub η hunit‖ ≤ U)
    {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ} (h : FaddeevAdmissible ζ b c)
    {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r)
    {a : ℝ} (hRa : 2 * R < a) (V : L2X X) {Cg : ℝ} (hCg0 : 0 ≤ Cg)
    (hCg : ∀ i ξ, ‖hSol k hX hR hXsub η V i ξ‖ ≤
      Cg * Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)))
    (j : Fin 6) {ξ' : R2} {Ξ : ℝ} (hξ' : ‖ξ'‖ ≤ Ξ) (hΞ : k / Real.pi ≤ Ξ) :
    ‖∑ i : Fin 6, ((∫ ξ : R2, faceK k a i h hL χ ξ * (pairB k hX hR hXsub η j ξ' i ξ *
        (((k ^ 2 : ℝ) : ℂ) * hSol k hX hR hXsub η V i ξ))) -
      ∫ ξ in closedBall (0 : R2) Ξ, faceK k a i h hL χ ξ * (pairB k hX hR hXsub η j ξ' i ξ *
        (((k ^ 2 : ℝ) : ℂ) * hSol k hX hR hXsub η V i ξ)))‖ ≤
      k ^ 2 * M * U * sqrtVol X ^ 2 * Real.exp (2 * Real.pi * R * Ξ) * Cg *
        faceTail k a R h hL χ Ξ := by
  have hgm := (growthClass_hSol hX hR hXsub η hunit V).1
  have hd : 0 < a - 2 * R := by linarith
  have hsv := sqrtVol_nonneg X
  have hU0 : 0 ≤ U := (norm_nonneg _).trans hU
  have hP : ‖pairCLM η‖ ≤ M := (norm_pairCLM_le η).trans hηM
  have hE : Real.exp (‖(negVec (faceVec k (faceIso j) ξ')).im‖ * R) ≤
      Real.exp (2 * Real.pi * R * Ξ) := by
    rw [norm_negVec_im, norm_faceVec_im, mul_comm]
    exact exp_le_of_mem_ball hR.le hξ'
  have hI0 : 0 ≤ ∫ ξ : R2, helmholtzBoundRadial k ((a - 2 * R) / 4) ‖ξ‖ :=
    integral_nonneg fun _ => ExplicitResolventBound3D.helmholtzBoundRadial_nonneg _ _ _
  have hc0 : 0 ≤ (2 / (a - 2 * R) + k) / (2 * Real.pi) := by
    have := Real.pi_pos
    positivity
  refine (norm_sum_le _ _).trans ?_
  unfold faceTail
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hT := norm_faceIntegral_tail_le hk hX hR hXsub η hunit h hL hr hrL hχ hχc hχs hRa
    (negVec (faceVec k (faceIso j) ξ')) i (hgm i) hCg0 (Eventually.of_forall (hCg i)) hΞ
  refine hT.trans ?_
  have hA := faceDecayA_nonneg k a i (novKer k h hL) χ
  have hB := faceDecayB_nonneg a i (novKer k h hL) χ
  have hEi := Real.exp_pos (-(Real.pi * (a - 2 * R) * Ξ / 4))
  calc ‖pairCLM η‖ * ‖physTotalCLM k hX hR hXsub η hunit‖ *
          (sqrtVol X ^ 2 * Real.exp (‖(negVec (faceVec k (faceIso j) ξ')).im‖ * R)) * k ^ 2 * Cg *
        Real.exp (-(Real.pi * (a - 2 * R) * Ξ / 4)) *
        (faceDecayA k a i (novKer k h hL) χ + faceDecayB a i (novKer k h hL) χ *
          ((2 / (a - 2 * R) + k) / (2 * Real.pi))) *
        ∫ ξ : R2, helmholtzBoundRadial k ((a - 2 * R) / 4) ‖ξ‖
      ≤ M * U * (sqrtVol X ^ 2 * Real.exp (2 * Real.pi * R * Ξ)) * k ^ 2 * Cg *
        Real.exp (-(Real.pi * (a - 2 * R) * Ξ / 4)) *
        (faceDecayA k a i (novKer k h hL) χ + faceDecayB a i (novKer k h hL) χ *
          ((2 / (a - 2 * R) + k) / (2 * Real.pi))) *
        ∫ ξ : R2, helmholtzBoundRadial k ((a - 2 * R) / 4) ‖ξ‖ := by gcongr
    _ = _ := by ring

end Admissible

/-! ### Section 4: the unconditional rate -/

section Uncond

variable {R : ℝ}

theorem trueResid_nonneg {k : ℝ} (hk : 0 < k) {a : ℝ} (hR : 0 < R) (hRa : 2 * R < a) {M : ℝ}
    (hM : 0 ≤ M) (X : Set R3) {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) (ξ₀ : R3) {s : ℝ} (hs : 0 < s) (Ξ : ℝ) {εn : ℝ}
    (hεn : 0 ≤ εn) : 0 ≤ trueResid k a R hR M X hL χ ξ₀ hs Ξ εn := by
  unfold trueResid
  have := trueHBound_nonneg R L hM X (cgoVec2 ξ₀ k s) Ξ
  have := trueHConst_nonneg R L hM X (cgoVec2 ξ₀ k s)
  have := faceMassBound_nonneg hk (admissible_cgoVec2 ξ₀ k hs) hL hr hrL hχ hχc hχs hR.le hRa
  have := faceTail_nonneg hk.le hRa (admissible_cgoVec2 ξ₀ k hs) hL χ Ξ
  have := physTotalBound_nonneg hk hR hM X
  have := sqrtVol_nonneg X
  positivity

/-- **The true `h` is admissible.** For passive `‖η‖_∞ ≤ M`, measurable data `A` within
`δ ∈ (0, 1]` of the far field, `s ≥ L k² M/π`, `Ξ ≥ k/π`, and `V` the solution of the Novikov volume
equation at `ζ₂(ξ₀, k, s)`: `h = hSol(V)` is `NoisyAdmissible` for the noisy coefficients at the
uniform cut, with `G = trueHBound` and `ε = trueResid(noiseErr)`. -/
theorem noisyAdmissible_hSol {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X)
    (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M) (ξ₀ : R3)
    {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (hRL : 4 * R < L)
    (hsM : L * k ^ 2 * M / Real.pi ≤ s) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    {Ξ : ℝ} (hΞ : k / Real.pi ≤ Ξ) {A : R3 → R3 → ℂ} (hAm : Measurable (Function.uncurry A))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ)
    (V : L2X X)
    (hV : NovikovEq k hX hR hXsub η (cgoVec2 ξ₀ k s) (cgoFrame ξ₀) (admissible_cgoVec2 ξ₀ k hs) hL
      V) :
    NoisyAdmissible k Ξ (trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ)
      (trueResid k a R hR M X hL χ ξ₀ hs Ξ (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ))
      (fun i => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ)
      (noisyA₀ k A ξ₀ s (uniformCut k (dirBound k Ξ ξ₀ s) δ))
      (noisyB k Ξ A (uniformCut k (dirBound k Ξ ξ₀ s) δ))
      (noisyFaceP k A ξ₀ s (uniformCut k (dirBound k Ξ ξ₀ s) δ)) (hSol k hX hR hXsub η V) := by
  have hadm := admissible_cgoVec2 ξ₀ k hs
  have hunit := isUnit_of_passive hk hX hR hXsub η hp
  have hΞ0 : 0 ≤ Ξ := le_trans (by positivity) hΞ
  have hS0 : 0 ≤ dirBound k Ξ ξ₀ s := by unfold dirBound; positivity
  set N := uniformCut k (dirBound k Ξ ξ₀ s) δ with hN
  set εn := noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ with hεndef
  have hεn0 : 0 ≤ εn := noiseErr_nonneg hk hR hM X hS0 hδ.le
  have hball : ∀ ξ ∈ closedBall (0 : R2) Ξ, ‖ξ‖ ≤ Ξ := fun ξ h => by
    simpa [mem_closedBall, dist_zero_right] using h
  set g := hSol k hX hR hXsub η V with hgdef
  have hgm : ∀ i, AEStronglyMeasurable (g i) volume := (growthClass_hSol hX hR hXsub η hunit V).1
  have hU0 := norm_physTotalCLM_novikovSol_le hX hR hXsub η hunit hadm hL (by linarith) hηM
    hsM V hV
  have hsv := sqrtVol_nonneg X
  have hP : ‖pairCLM η‖ ≤ M := (norm_pairCLM_le η).trans hηM
  have hCg0 := trueHConst_nonneg R L hM X (cgoVec2 ξ₀ k s)
  have hCg : ∀ i ξ, ‖g i ξ‖ ≤ trueHConst R L M X (cgoVec2 ξ₀ k s) *
      Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) := by
    intro i ξ
    refine (norm_hSol_le hX hR hXsub η hunit V i ξ).trans ?_
    unfold trueHConst
    have := Real.exp_pos (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))
    have := norm_nonneg (physTotalCLM k hX hR hXsub η hunit V)
    gcongr
  have hgG : ∀ i, ∀ᵐ ξ : R2, ξ ∈ closedBall (0 : R2) Ξ →
      ‖g i ξ‖ ≤ trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ := fun i =>
    Eventually.of_forall fun ξ hξ => (hCg i ξ).trans
      (mul_le_mul_of_nonneg_left (exp_le_of_mem_ball hR.le (hball ξ hξ)) hCg0)
  have hG0 := trueHBound_nonneg R L hM X (cgoVec2 ξ₀ k s) Ξ
  have hBB : ∀ j, ∀ ξ' ∈ closedBall (0 : R2) Ξ, ∀ i, ∀ ξ ∈ closedBall (0 : R2) Ξ,
      ‖noisyB k Ξ A N j ξ' i ξ - pairB k hX hR hXsub η j ξ' i ξ‖ ≤ εn :=
    fun j ξ' hξ' i ξ hξ => by
    simp only [noisyB, hξ', ↓reduceIte]
    exact norm_noisyPair_sub_le_noiseErr hk hX hR hXsub hM η hp hηM
      (by rw [cdot_negVec_self]; exact cdot_faceVec_self k (faceIso j) ξ') (cdot_faceVec_self k _ ξ)
      (cgoSize_negVec_faceVec_le_dirBound hk.le _ (hball ξ' hξ') ξ₀ hs.le)
      (cgoSize_faceVec_le_dirBound hk.le _ (hball ξ hξ) ξ₀ hs.le) hδ hδ1 hA
  have hAA : ∀ j, ∀ ξ' ∈ closedBall (0 : R2) Ξ,
      ‖pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s) j ξ' - noisyA₀ k A ξ₀ s N j ξ'‖ ≤ εn :=
    fun j ξ' hξ' => by
    rw [norm_sub_rev]
    exact norm_noisyPair_sub_le_noiseErr hk hX hR hXsub hM η hp hηM
      (by rw [cdot_negVec_self]; exact cdot_faceVec_self k (faceIso j) ξ')
      (cdot_cgoVec2_self ξ₀ k s)
      (cgoSize_negVec_faceVec_le_dirBound hk.le _ (hball ξ' hξ') ξ₀ hs.le)
      (cgoSize_cgoVec2_le_dirBound hk.le hΞ0 ξ₀ hs.le) hδ hδ1 hA
  have hPP : ∀ i, ∀ ξ ∈ closedBall (0 : R2) Ξ,
      ‖noisyFaceP k A ξ₀ s N i ξ -
        cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (faceVec k (faceIso i) ξ)‖ ≤ εn :=
    fun i ξ hξ =>
    norm_noisyPair_sub_le_noiseErr hk hX hR hXsub hM η hp hηM (cdot_cgoVec1Neg_self ξ₀ k s)
      (cdot_faceVec_self k _ ξ) (cgoSize_cgoVec1Neg_le_dirBound hk.le hΞ0 ξ₀ hs.le)
      (cgoSize_faceVec_le_dirBound hk.le _ (hball ξ hξ) ξ₀ hs.le) hδ hδ1 hA
  -- integrability of the noisy rows on the ball
  have hBint : ∀ j ξ' i, IntegrableOn (fun ξ => faceK k a i hadm hL χ ξ *
      (noisyB k Ξ A N j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) (closedBall (0 : R2) Ξ) := by
    intro j ξ' i
    by_cases hξ' : ξ' ∈ closedBall (0 : R2) Ξ
    · have e : (fun ξ => noisyB k Ξ A N j ξ' i ξ) =
          fun ξ => noisyPair k A (negVec (faceVec k (faceIso j) ξ')) (faceVec k (faceIso i) ξ) N :=
        funext fun ξ => by simp only [noisyB, hξ', ↓reduceIte]
      have := integrableOn_faceK_noisy hk hX hR hXsub η hunit hadm hL hr hrL hχ hχc hχs hRa
        (negVec (faceVec k (faceIso j) ξ')) i (Pn := fun ξ => noisyB k Ξ A N j ξ' i ξ)
        (by rw [e]; exact measurable_noisyPair_faceVec k hAm _ _ N) (εn := εn)
        (fun ξ hξ => hBB j ξ' hξ' i ξ hξ) (hgm i) (hgG i)
      exact this
    · have e : (fun ξ => faceK k a i hadm hL χ ξ *
          (noisyB k Ξ A N j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) = fun _ => 0 :=
        funext fun ξ => by simp only [noisyB, hξ', ↓reduceIte]; ring
      rw [e]
      exact integrableOn_zero
  have hPint : ∀ i, IntegrableOn (fun ξ => faceK k a i hadm hL χ ξ *
      (noisyFaceP k A ξ₀ s N i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) (closedBall (0 : R2) Ξ) :=
    fun i => integrableOn_faceK_noisy hk hX hR hXsub η hunit hadm hL hr hrL hχ hχc hχs hRa
      (cgoVec1Neg ξ₀ k s) i (Pn := fun ξ => noisyFaceP k A ξ₀ s N i ξ)
      (measurable_noisyPair_faceVec k hAm _ _ N) (hPP i) (hgm i) (hgG i)
  refine ⟨hgm, hgG, hBint, hPint, fun j ξ' => g j ξ' - noisyA₀ k A ξ₀ s N j ξ' -
    ∑ i : Fin 6, ∫ ξ in closedBall (0 : R2) Ξ, faceK k a i hadm hL χ ξ *
      (noisyB k Ξ A N j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ)), ?_, ?_⟩
  · intro j
    exact Eventually.of_forall fun ξ' _ => by ring
  · intro j
    have hE := hEquation_hSol hk (cdot_cgoVec2_self ξ₀ k s) hadm hL hRL hr hrL hχ hχc hχs hχa hRa
      hX hR hXsub η hunit V hV j
    filter_upwards [hE] with ξ' hrow hξ'
    have hK := fun i => (faceK_integrable hk hadm hL hr hrL hχ hχc hχs hR.le hRa i).2
    have hBt : ∀ i, IntegrableOn (fun ξ => faceK k a i hadm hL χ ξ *
        (pairB k hX hR hXsub η j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ)))
        (closedBall (0 : R2) Ξ) := fun i =>
      integrableOn_faceK_cwPair hk hX hR hXsub η hunit hadm hL hr hrL hχ hχc hχs hRa
        (negVec (faceVec k (faceIso j) ξ')) Ξ hgm hgG i
    have hT := norm_trueTail_le hk hX hR hXsub hM η hηM hunit
      (norm_physTotalCLM_le_explicit hk hX hR hXsub hM η hp hηM hunit) hadm hL hr hrL hχ hχc hχs
      hRa V hCg0 hCg j (hball ξ' hξ') hΞ
    have hrow' := norm_row_resid_le (R := R) (k := k) (Ξ := Ξ)
      (K := fun i => faceK k a i hadm hL χ) (B := fun i ξ => pairB k hX hR hXsub η j ξ' i ξ)
      (B' := fun i ξ => noisyB k Ξ A N j ξ' i ξ) (g := g) hεn0 hG0 hK hBt (hBint j ξ') hR.le
      hrow (hAA j ξ' hξ') (fun i ξ hξ => hBB j ξ' hξ' i ξ hξ) hgG hT
    refine hrow'.trans ?_
    have hFM := faceMass_le_faceMassBound hk hadm hL hr hrL hχ hχc hχs hR.le hRa
    have hfm : (∑ i : Fin 6, ∫ ξ : R2, ‖faceK k a i hadm hL χ ξ‖ *
        Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) =
        faceMass k a R hadm hL χ := rfl
    rw [hfm]
    unfold trueResid
    have : εn * (2 + k ^ 2 * trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ * faceMass k a R hadm hL χ) ≤
        εn * (2 + k ^ 2 * trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ *
          faceMassBound k a R hadm hL χ) := by gcongr
    linarith

/-- **HEADLINE (NS-5a): the data-only reconstruction, unconditionally.** For a passive contrast
`‖η‖_∞ ≤ M` on `X ⊆ B̄(0, R)` and **any** measurable data `A` within `δ ∈ (0, 1]` of its far
field on `S² × S²`: with the uniform cut `N_S(δ)`, `s ≥ L k² M/π`, `Ξ ≥ k/π`, the a-priori bound
`G = trueHBound` and the tolerance `ε = trueResid(noiseErr)` (all computed from `k, R, M, X, L, s,
Ξ, δ` and the face constants, never from `η`),
`|dataRecon(A) - 𝓕(1_X η)(ξ₀/2π)| ≤ reconErrBound(…)`. No existence hypothesis is left. -/
theorem norm_dataRecon_sub_fourier_le_uncond {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X)
    (hp : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η y).im) (hηM : ‖η‖ ≤ M) (ξ₀ : R3)
    {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (hRL : 4 * R < L)
    (hsM : L * k ^ 2 * M / Real.pi ≤ s) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    {Ξ : ℝ} (hΞ : k / Real.pi ≤ Ξ) {A : R3 → R3 → ℂ} (hAm : Measurable (Function.uncurry A))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ) :
    ‖dataRecon k a hL χ ξ₀ hs Ξ (trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ)
          (trueResid k a R hR M X hL χ ξ₀ hs Ξ (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ))
          (uniformCut k (dirBound k Ξ ξ₀ s) δ) A -
        𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
      reconErrBound k L s M (sqrtVol X) (Real.exp (‖(cgoVec1Neg ξ₀ k s).im‖ * R))
        (Real.exp (‖(cgoVec2 ξ₀ k s).im‖ * R)) (invConst R (cgoVec2 ξ₀ k s) (faddeevQM k L s M))
        (faceMassBound k a R (admissible_cgoVec2 ξ₀ k hs) hL χ)
        (faceTail k a R (admissible_cgoVec2 ξ₀ k hs) hL χ Ξ) (physTotalBound k hR M X)
        (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ)
        (trueResid k a R hR M X hL χ ξ₀ hs Ξ (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ))
        (trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ) := by
  have hadm := admissible_cgoVec2 ξ₀ k hs
  have hunit := isUnit_of_passive hk hX hR hXsub η hp
  have hsbig : L * k ^ 2 * M / (2 * Real.pi) < s := lt_of_threshold hL hs le_rfl hsM
  have hc_big : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s :=
    lt_of_threshold hL hs hηM hsM
  obtain ⟨V, hV, -⟩ := (novikov_volume_equation hX hR hXsub η hunit hadm hL (by linarith)
    hc_big).1
  have hS0 : 0 ≤ dirBound k Ξ ξ₀ s := by
    have hΞ0 : 0 ≤ Ξ := le_trans (by positivity) hΞ
    unfold dirBound; positivity
  exact norm_dataRecon_sub_fourier_le hk hX hR hXsub hM η hp hηM ξ₀ hs hL hRL hsbig hr hrL hχ hχc
    hχs hχa hRa hΞ (trueHBound_nonneg R L hM X _ Ξ)
    (trueResid_nonneg hk hR hRa hM X hL hr hrL hχ hχc hχs ξ₀ hs Ξ
      (noiseErr_nonneg hk hR hM X hS0 hδ.le)) hδ hδ1 hA
    ⟨_, noisyAdmissible_hSol hk hX hR hXsub hM η hp hηM ξ₀ hs hL hRL hsM hr hrL hχ hχc hχs hχa
      hRa hΞ hAm hδ hδ1 hA V hV⟩

end Uncond

/-! ### Section 5: the bound as the noise vanishes -/

section Limit

variable {R : ℝ}

/-- `trueResid` is affine in the noise level `εn`; at `εn = 0` it is the true-tail term. -/
theorem trueResid_zero (k a R : ℝ) (hR : 0 < R) (M : ℝ) (X : Set R3) {L : ℝ} (hL : 0 < L)
    (χ : R3 → ℂ) (ξ₀ : R3) {s : ℝ} (hs : 0 < s) (Ξ : ℝ) :
    trueResid k a R hR M X hL χ ξ₀ hs Ξ 0 =
      (k ^ 2 * M) * physTotalBound k hR M X * sqrtVol X ^ 2 * Real.exp (2 * Real.pi * R * Ξ) *
        trueHConst R L M X (cgoVec2 ξ₀ k s) * faceTail k a R (admissible_cgoVec2 ξ₀ k hs) hL χ Ξ :=
  by unfold trueResid; ring

/-- **The unconditional bound as `δ → 0⁺`**: it tends to its value at `εn = 0`, i.e. the face-tail
terms in `Ξ` (true-tail tolerance `trueResid 0` and the transfer tail) plus the exact-data rate
`L⁴ k² M²/(2πs - L k² M)`. -/
theorem tendsto_dataReconBound_uncond {k : ℝ} (hk : 0 < k) {a : ℝ} (hR : 0 < R) {M : ℝ}
    (X : Set R3) {L : ℝ} (hL : 0 < L) (χ : R3 → ℂ) (ξ₀ : R3) {s : ℝ} (hs : 0 < s) {Ξ : ℝ}
    (hΞ : 0 ≤ Ξ) (v e₁ e₂ κ F T : ℝ) :
    Tendsto (fun δ => reconErrBound k L s M v e₁ e₂ κ F T (physTotalBound k hR M X)
        (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ)
        (trueResid k a R hR M X hL χ ξ₀ hs Ξ (noiseErr k R hR M X (dirBound k Ξ ξ₀ s) δ))
        (trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ)) (𝓝[>] 0)
      (𝓝 (reconErrBound k L s M v e₁ e₂ κ F T (physTotalBound k hR M X) 0
        (trueResid k a R hR M X hL χ ξ₀ hs Ξ 0) (trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ))) := by
  have hn := tendsto_noiseErr hk hR M X (le_dirBound hΞ ξ₀ hs.le)
  have hcont : Continuous fun e : ℝ => reconErrBound k L s M v e₁ e₂ κ F T
      (physTotalBound k hR M X) e (trueResid k a R hR M X hL χ ξ₀ hs Ξ e)
      (trueHBound R L M X (cgoVec2 ξ₀ k s) Ξ) := by
    unfold reconErrBound trueResid
    fun_prop
  exact (hcont.tendsto 0).comp hn

end Limit

end MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D
