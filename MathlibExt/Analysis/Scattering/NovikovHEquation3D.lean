/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D
public import MathlibExt.Analysis.Scattering.NovikovExplicitWeightsDecomposition3D

/-!
# A Novikov-type `h`-equation in complex-wave pairings, with unique solvability (NB-3d)

Let `η ∈ L^∞(X)`, `X ⊆ B̄(0, R)`, with `1 - G₀ η` invertible, `U₀` the physical forward map,
and `V` the solution of Novikov's volume equation `V = e^{iζ·x} + Q_ζ(η U₀ V)`
(`NovikovVolumeEquation3D`).
For complex wave vectors `μ', μ` put

* `wavePair μ' V = ∫_X e^{iμ'·x} η U₀ V` (the pairing of the unknown field),
* `cwPair μ' μ = wavePair μ' e^{iμ·}` (a complex-direction far field: both fields are exponentials,
  so no unknown field enters; for `μ' · μ' = μ · μ = k²` these are the complex continuations of
  the plane-wave far-field pattern, made explicit from measured data in
  `NovikovFarFieldExplicitWeights3D`).

The six face densities `K_i(ξ) = faceDensity k a i q χ ξ` of the Novikov kernel `q = G_ζ - Φ_k`
(`NovikovKernelFaceDensity3D`) depend on `ζ, k, L` and the cutoff only, never on `η`. The face
waves are exponentials `e^{ℓᵢ,ξ(x)} = e^{iμᵢ(ξ)·x}` with `μᵢ(ξ) = faceVec k (faceIso i) ξ`.

## Main results

* `cgoPlaneWave_faceVec`, `cdot_faceVec_self`: the face waves are complex plane waves with
  `μ · μ = k²`; `faceVec_im_eq_zero_iff`: `μᵢ(ξ)` is real exactly on the band `2π|ξ| ≤ k`.
* `inner_novikovQ_eq` (operator form of the NB-3c product formula): for every `u ∈ L²(X)`,
  `∫_X ū Q_ζ(η F) = Σᵢ ∫ K_i(ξ) ⟨u, e^{iμᵢ(ξ)·}⟩ (k² ∫_X e^{-iμᵢ(ξ)·y} η F) dξ`.
* `wavePair_eq_of_novikovEq`: **the pairing equation**: for the Novikov solution and every `μ'`,
  `wavePair μ' V = cwPair μ' ζ + Σᵢ ∫ K_i(ξ) cwPair μ' μᵢ(ξ) · k² wavePair (-μᵢ(ξ)) V dξ`.
* `HEquation`: the `h`-equation (Novikov-type; not math-ph/0505033 eq. (2.20), which lives on
  the real sphere with a step-function kernel) for an unknown `h : Fin 6 → ℝ² → ℂ` with
  coefficients given as functions (`A₀`, `B`), and `GrowthClass` (`|h i ξ| ≤ C e^{R t(ξ)}` a.e.,
  measurable).
* `hEquation_hSol`: `hSol i ξ = wavePair (-μᵢ(ξ)) V` solves the `h`-equation whose coefficients are
  the complex-wave pairings, and lies in the growth class.
* `hSol_unique`: **unique solvability**: every solution in the growth class equals `hSol` a.e.
  (transfer from `novikov_volume_equation`: the solution builds an `L²(X)` field that solves
  Novikov's equation).
* `cgoScatteringTransform_eq_hEquation`: `t_η(ξ, k, s) = k² (cwPair (-ζ₁) ζ₂ +
  Σᵢ ∫ K_i(ξ') cwPair (-ζ₁) μᵢ(ξ') · k² h i ξ' dξ')` for **every** solution `h` in the class.
* `physical_diffraction_tomography_hEquation_3D`: the capstone. For passive bounded `η`, `k > 0`,
  `4R < L`, and every `s` above the threshold, the `h`-equation (coefficients: complex-wave
  pairings, `η`-free densities) is uniquely solvable in the growth class, its solution gives `t_η`,
  and `(k²)⁻¹ t_η → 𝓕(1_X η)(ξ/2π)` with the explicit rate.

## Scope

The coefficients `cwPair` are the complex-direction far fields `A_c`. Writing them through measured
plane-wave far fields is the last step (NB-4): `NovikovFarFieldExplicitWeights3D` does it for
`Im μ, Im μ' ≠ 0`; on the band `2π|ξ| ≤ k` the face waves are real plane waves.
The threshold on `s` (`L k² ‖η‖ / 2π < s`) depends on `‖η‖`; the statements are for `s` above it.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NovikovHEquation3D

open MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace Laplacian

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
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
open MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D
open MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D
open MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D
open MathlibExt.Analysis.Scattering.NovikovFarFieldExplicitWeights3D
open MathlibExt.Analysis.Scattering.NovikovExplicitWeightsDecomposition3D
open MathlibExt.Analysis.Scattering.YukawaAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum
open MathlibExt.Analysis.Scattering.HelmholtzVolumeAngularSpectrum
open MathlibExt.Analysis.Scattering.NovikovKernelConvolution3D
open MathlibExt.Analysis.Scattering.NovikovKernelCutoff3D
open MathlibExt.Analysis.Scattering.NovikovKernelWeylFaces3D
open MathlibExt.Analysis.Scattering.NovikovKernelFaceDensity3D
open MathlibExt.Analysis.Scattering.NovikovKernelL2ProductForm3D

variable {X : Set R3}

/-! ### Section 1: the face waves are complex plane waves -/

section FaceVec

/-- `(ξ, t) ↦ (ξ₀, ξ₁, t) ∈ ℝ³`. -/
def lift3 (ξ : R2) (t : ℝ) : R3 := !₂[ξ 0, ξ 1, t]

theorem inner_lift3 (ξ : R2) (t : ℝ) (v : R3) :
    ⟪lift3 ξ t, v⟫ = ⟪ξ, horiz v⟫ + t * v 2 := by
  simp [lift3, horiz, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  ring

/-- The complex wave vector of the face wave: `e^{ℓ(x)} = e^{iμ·x}` with
`σμ = (-2πξ, -i t(ξ))` (real part `(-2πξ, Im t)`, imaginary part `(0, -Re t)`). -/
def faceVec (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) (ξ : R2) : ComplexVec3 :=
  ⟨σ.symm (lift3 (-(2 * Real.pi) • ξ) (rate0 k ξ).im), σ.symm (lift3 0 (-(rate0 k ξ).re))⟩

theorem inner_symm_apply (σ : R3 ≃ₗᵢ[ℝ] R3) (u v : R3) : ⟪σ.symm u, v⟫ = ⟪u, σ v⟫ := by
  rw [← σ.inner_map_map, σ.apply_symm_apply]

theorem cgoPlaneWave_faceVec (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) (ξ : R2) (x : R3) :
    cgoPlaneWave (faceVec k σ ξ) x = faceWave k σ ξ x := by
  unfold cgoPlaneWave faceWave
  congr 1
  rw [facePhase_apply, evalR, faceVec]
  simp only [inner_symm_apply, inner_lift3, inner_smul_left, inner_zero_left, zero_add,
    RCLike.conj_to_real]
  conv_rhs => rw [← Complex.re_add_im (rate0 k ξ)]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem cgoPlaneWave_negVec (μ : ComplexVec3) (x : R3) :
    cgoPlaneWave (negVec μ) x = cgoPlaneWave μ (-x) := by
  simp [cgoPlaneWave, evalR, negVec, inner_neg_left, inner_neg_right]

theorem cgoPlaneWave_negVec_faceVec (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) (ξ : R2) (x : R3) :
    cgoPlaneWave (negVec (faceVec k σ ξ)) x = faceWave k σ ξ (-x) := by
  rw [cgoPlaneWave_negVec, cgoPlaneWave_faceVec]

theorem horiz_lift3 (ξ : R2) (t : ℝ) : horiz (lift3 ξ t) = ξ := by
  ext m; fin_cases m <;> rfl

theorem lift3_two (ξ : R2) (t : ℝ) : lift3 ξ t 2 = t := rfl

theorem norm_lift3_sq (ξ : R2) (t : ℝ) : ‖lift3 ξ t‖ ^ 2 = ‖ξ‖ ^ 2 + t ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_lift3, horiz_lift3, lift3_two,
    real_inner_self_eq_norm_sq]
  ring

theorem rate0_re_mul_im (k : ℝ) (ξ : R2) : (rate0 k ξ).re * (rate0 k ξ).im = 0 := by
  rw [rate0_re, rate0_im]
  rcases le_total (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2) 0 with h | h
  · rw [Real.sqrt_eq_zero'.mpr h, zero_mul]
  · rw [Real.sqrt_eq_zero'.mpr (by linarith : k ^ 2 - 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 ≤ 0)]
    simp

theorem rate0_re_sq_sub_im_sq (k : ℝ) (ξ : R2) :
    (rate0 k ξ).re ^ 2 - (rate0 k ξ).im ^ 2 = 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2 := by
  rw [rate0_re, rate0_im]
  rcases le_total (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2) 0 with h | h
  · rw [Real.sqrt_eq_zero'.mpr h, neg_sq,
      Real.sq_sqrt (by linarith : 0 ≤ k ^ 2 - 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)]
    ring
  · rw [Real.sqrt_eq_zero'.mpr (by linarith : k ^ 2 - 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 ≤ 0),
      Real.sq_sqrt h]
    ring

/-- The face wave vectors lie on the complex sphere: `μ · μ = k²`. -/
theorem cdot_faceVec_self (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) (ξ : R2) :
    cdot (faceVec k σ ξ) (faceVec k σ ξ) = (k : ℂ) ^ 2 := by
  rw [cdot_self]
  simp only [faceVec, LinearIsometryEquiv.norm_map, inner_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]
  rw [norm_lift3_sq, norm_lift3_sq, inner_lift3, horiz_lift3, lift3_two, inner_zero_right,
    norm_zero, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h1 := rate0_re_mul_im k ξ
  have h2 := rate0_re_sq_sub_im_sq k ξ
  have hre : (2 * Real.pi * ‖ξ‖) ^ 2 + (rate0 k ξ).im ^ 2 - ((0 : ℝ) ^ 2 + (-(rate0 k ξ).re) ^ 2)
      = k ^ 2 := by nlinarith [h2]
  have him : 2 * (0 + (rate0 k ξ).im * -(rate0 k ξ).re) = 0 := by nlinarith [h1]
  rw [hre, him]
  push_cast
  ring

end FaceVec

/-! ### Section 2: the face waves in `L²(X)` -/

section Waves

variable {R : ℝ}

/-- A jointly continuous family of functions is continuous into `L²(X)`. -/
theorem continuous_toLp_of_continuous (hX : MeasurableSet X) (hXsub : X ⊆ closedBall (0 : R3) R)
    {F : R2 → R3 → ℂ} (hF : Continuous fun p : R2 × R3 => F p.1 p.2)
    (hmem : ∀ ξ, MemLp (F ξ) 2 ((volume : Measure R3).restrict X)) :
    Continuous fun ξ => ((hmem ξ).toLp (F ξ) : L2X X) := by
  have := isFiniteMeasure_restrict_X hXsub
  rw [Metric.continuous_iff]
  intro ξ₀ ε hε
  have hm := sqrtVol_nonneg X
  have hK : IsCompact (closedBall ξ₀ 1 ×ˢ closedBall (0 : R3) R) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hU := hK.uniformContinuousOn_of_continuous hF.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hU
  obtain ⟨δ, hδ, hδU⟩ := hU (ε / (2 * (sqrtVol X + 1))) (by positivity)
  refine ⟨min δ 1, lt_min hδ one_pos, fun ξ hξ => ?_⟩
  have hξδ : dist ξ ξ₀ < δ := (lt_min_iff.mp hξ).1
  have hξ1 : dist ξ ξ₀ < 1 := (lt_min_iff.mp hξ).2
  have hb : ‖(hmem ξ).toLp (F ξ) - (hmem ξ₀).toLp (F ξ₀)‖ ≤
      sqrtVol X * (ε / (2 * (sqrtVol X + 1))) := by
    refine Lp.norm_le_of_ae_bound (by positivity) ?_
    filter_upwards [Lp.coeFn_sub ((hmem ξ).toLp (F ξ)) ((hmem ξ₀).toLp (F ξ₀)),
      (hmem ξ).coeFn_toLp, (hmem ξ₀).coeFn_toLp, ae_restrict_mem hX] with y h1 h2 h3 hy
    rw [h1, Pi.sub_apply, h2, h3, ← dist_eq_norm]
    have hyR : y ∈ closedBall (0 : R3) R := hXsub hy
    refine (hδU (ξ, y) ⟨mem_closedBall.mpr hξ1.le, hyR⟩ (ξ₀, y)
      ⟨mem_closedBall_self zero_le_one, hyR⟩ ?_).le
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact hξδ
  rw [dist_eq_norm]
  refine hb.trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

theorem continuous_cgoPlaneWaveL2_comp (hX : MeasurableSet X)
    (hXsub : X ⊆ closedBall (0 : R3) R) {μ : R2 → ComplexVec3}
    (hμ : Continuous fun p : R2 × R3 => cgoPlaneWave (μ p.1) p.2) :
    Continuous fun ξ => cgoPlaneWaveL2 (μ ξ) hX hXsub :=
  continuous_toLp_of_continuous hX hXsub (F := fun ξ => cgoPlaneWave (μ ξ)) hμ
    (fun ξ => memLp_cgoPlaneWave (μ ξ) hX hXsub)

theorem continuous_faceVec_wave (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) :
    Continuous fun p : R2 × R3 => cgoPlaneWave (faceVec k σ p.1) p.2 :=
  (continuous_faceWave_uncurry k σ 1).congr fun p => by
    rw [one_smul, cgoPlaneWave_faceVec]

theorem continuous_negFaceVec_wave (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) :
    Continuous fun p : R2 × R3 => cgoPlaneWave (negVec (faceVec k σ p.1)) p.2 :=
  (continuous_faceWave_uncurry k σ (-1)).congr fun p => by
    rw [neg_one_smul, cgoPlaneWave_negVec_faceVec]

theorem norm_cgoPlaneWaveL2_faceVec_le (hX : MeasurableSet X)
    (hXsub : X ⊆ closedBall (0 : R3) R) (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) (ξ : R2) :
    ‖cgoPlaneWaveL2 (faceVec k σ ξ) hX hXsub‖ ≤
      sqrtVol X * Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) := by
  have := isFiniteMeasure_restrict_X hXsub
  refine Lp.norm_le_of_ae_bound (Real.exp_pos _).le ?_
  filter_upwards [cgoPlaneWaveL2_ae (faceVec k σ ξ) hX hXsub, ae_restrict_mem hX] with y h hy
  rw [h, cgoPlaneWave_faceVec]
  exact norm_faceWave_le k σ ξ (by simpa [mem_closedBall, dist_zero_right] using hXsub hy)

theorem norm_cgoPlaneWaveL2_negFaceVec_le (hX : MeasurableSet X)
    (hXsub : X ⊆ closedBall (0 : R3) R) (k : ℝ) (σ : R3 ≃ₗᵢ[ℝ] R3) (ξ : R2) :
    ‖cgoPlaneWaveL2 (negVec (faceVec k σ ξ)) hX hXsub‖ ≤
      sqrtVol X * Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) := by
  have := isFiniteMeasure_restrict_X hXsub
  refine Lp.norm_le_of_ae_bound (Real.exp_pos _).le ?_
  filter_upwards [cgoPlaneWaveL2_ae (negVec (faceVec k σ ξ)) hX hXsub, ae_restrict_mem hX]
    with y h hy
  rw [h, cgoPlaneWave_negVec_faceVec]
  exact norm_faceWave_neg_le k σ ξ (by simpa [mem_closedBall, dist_zero_right] using hXsub hy)

end Waves

/-! ### Section 3: pairings of the physical total field with exponentials -/

section Pairings

variable {R : ℝ}

/-- `∫_X e^{iμ'·y} η(y) (U₀ V)(y) dy`: the pairing of the physical total field of the incident
field `V` with the exponential `e^{iμ'·}`. -/
def wavePair (k : ℝ) (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (η : LInfR3 X) (μ' : ComplexVec3) (V : L2X X) : ℂ :=
  ∫ y in X, cgoPlaneWave μ' y * (η y * physTotal k hX hR hXsub η V y)

/-- **Complex-wave pairing** `∫_X e^{iμ'·y} η(y) (U₀ e^{iμ·})(y) dy`: both fields are exponentials,
so no unknown field enters (the complex continuation of the far-field pattern). -/
def cwPair (k : ℝ) (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (η : LInfR3 X) (μ' μ : ComplexVec3) : ℂ :=
  wavePair k hX hR hXsub η μ' (cgoPlaneWaveL2 μ hX hXsub)

theorem wavePair_eq_pairCLM {k : ℝ} (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (μ' : ComplexVec3) (V : L2X X) :
    wavePair k hX hR hXsub η μ' V =
      pairCLM η (cgoPlaneWaveL2 μ' hX hXsub) (physTotalCLM k hX hR hXsub η hunit V) := by
  rw [wavePair, ← integral_pairing_eq_pairCLM k hX hR hXsub η hunit]
  refine integral_congr_ae ?_
  filter_upwards [cgoPlaneWaveL2_ae μ' hX hXsub] with y hy
  rw [hy]

/-- The pairing with `e^{iμ'·}` as a continuous linear functional of the incident field. -/
def pairFun {k : ℝ} (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (μ' : ComplexVec3) : L2X X →L[ℂ] ℂ :=
  (pairCLM η (cgoPlaneWaveL2 μ' hX hXsub)).comp (physTotalCLM k hX hR hXsub η hunit)

theorem wavePair_eq_pairFun {k : ℝ} (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (μ' : ComplexVec3) (V : L2X X) :
    wavePair k hX hR hXsub η μ' V = pairFun hX hR hXsub η hunit μ' V :=
  wavePair_eq_pairCLM hX hR hXsub η hunit μ' V

/-- Riesz form: the pairing functional is `V ↦ ∫_X v̄ V` for some `v ∈ L²(X)`. -/
theorem exists_riesz_pairFun {k : ℝ} (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (μ' : ComplexVec3) :
    ∃ v : L2X X, ∀ W : L2X X,
      wavePair k hX hR hXsub η μ' W = ∫ y in X, conj (v y) * W y := by
  refine ⟨(InnerProductSpace.toDual ℂ (L2X X)).symm (pairFun hX hR hXsub η hunit μ'),
    fun W => ?_⟩
  rw [← inner_L2X_eq, InnerProductSpace.toDual_symm_apply, wavePair_eq_pairFun]

end Pairings

/-! ### Section 4: the operator form of the free-wave product formula -/

section Kernel

variable {R : ℝ} {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}

/-- The Novikov kernel `q = G_ζ - Φ_k`. -/
def novKer (k : ℝ) (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) : R3 → ℂ :=
  fun z => faddeevKernelR h hL z - helmholtzGreen3D k z

/-- The `i`-th face density of the Novikov kernel. It depends on `ζ, k, L, a, χ` only. -/
def faceK (k a : ℝ) (i : Fin 6) (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L)
    (χ : R3 → ℂ) : R2 → ℂ :=
  faceDensity k a i (novKer k h hL) χ

/-- For `K ∈ L¹(B(0, ρ))`, `2R < ρ` and `S ∈ L¹(X)`, `y ↦ K(x - y) S(y)` is integrable on `X`
for a.e. `x ∈ X`. -/
theorem ae_integrableOn_kernel {K : R3 → ℂ} {ρ : ℝ} (hK : IntegrableOn K (ball 0 ρ))
    (hR : 0 < R) (hρ : 2 * R < ρ) (hX : MeasurableSet X) (hXsub : X ⊆ closedBall (0 : R3) R)
    {S : R3 → ℂ} (hS : IntegrableOn S X) :
    ∀ᵐ x ∂((volume : Measure R3).restrict X), IntegrableOn (fun y => K (x - y) * S y) X := by
  let f : ContDiffBump (0 : R3) := ⟨R, (R + (ρ - R)) / 2, hR, by linarith⟩
  set ψ : R3 → ℂ := fun x => ((f x : ℝ) : ℂ) with hψdef
  have hψc : Continuous ψ := Complex.continuous_ofReal.comp f.continuous
  have hψcs : HasCompactSupport ψ := f.hasCompactSupport.comp_left Complex.ofReal_zero
  have hψs : tsupport ψ ⊆ ball 0 (ρ - R) := by
    refine (tsupport_comp_subset Complex.ofReal_zero _).trans ?_
    rw [f.tsupport_eq]
    exact closedBall_subset_ball (by change (R + (ρ - R)) / 2 < ρ - R; linarith)
  have hprod := integrable_kernel_prod hK hX hXsub hS hψc hψcs hψs (by linarith)
  filter_upwards [ae_restrict_of_ae hprod.prod_right_ae, ae_restrict_mem hX] with x hx hxX
  have hψ1 : ψ x = 1 := by
    simp only [hψdef]
    rw [f.one_of_mem_closedBall (hXsub hxX)]
    simp
  refine hx.congr (Eventually.of_forall fun y => ?_)
  simp only [hψ1, mul_one]

/-- **Kernel form of `Q_ζ`:** `Q_ζ(η F)(x) = ∫_X q(x - y) k² η(y) F(y) dy` for a.e. `x ∈ X`
(`4R < L`, so `X - X ⊆ B(0, L/2)`). -/
theorem novikovQ_ae_eq_kernel {k : ℝ} (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (h : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) (hRL : 4 * R < L) {F : R3 → ℂ}
    (hF : MemLp F 2 ((volume : Measure R3).restrict X)) :
    ∀ᵐ x ∂((volume : Measure R3).restrict X), novikovQ k X η ζ b h hL F x =
      ∫ y in X, novKer k h hL (x - y) * (((k ^ 2 : ℝ) : ℂ) * (η y * F y)) := by
  have := isFiniteMeasure_restrict_X hXsub
  have hS : IntegrableOn (fun y => ((k ^ 2 : ℝ) : ℂ) * (η y * F y)) X :=
    ((memLp_eta_mul η hF).integrable (by norm_num)).const_mul _
  have hG := ae_integrableOn_kernel (integrableOn_faddeevKernelR_ball h hL le_rfl) hR
    (by linarith) hX hXsub hS
  have hP := ae_integrableOn_kernel (integrableOn_helmholtzGreen3D_ball k
    (by linarith : (0 : ℝ) < L / 2)) hR (by linarith) hX hXsub hS
  have hXbox : X ⊆ boxSet b L := hXsub.trans (closedBall_subset_boxSet (by linarith) b)
  have hfp := ae_restrict_of_ae_restrict_of_subset hXbox
    (faddeevPot_ae_eq_kernel k hX hXsub η h hL (by linarith) hF)
  filter_upwards [hG, hP, hfp] with x h1 h2 h3
  rw [novikovQ, h3, physPot, ← integral_const_mul]
  have e : (∫ y in X, ((k ^ 2 : ℝ) : ℂ) * (helmholtzGreen3D k (x - y) * (η y * F y))) =
      ∫ y in X, helmholtzGreen3D k (x - y) * (((k ^ 2 : ℝ) : ℂ) * (η y * F y)) :=
    integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)
  rw [e, ← integral_sub h1 h2]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [novKer]
  ring

theorem integral_indicator_mk_mul (hX : MeasurableSet X) {g : R3 → ℂ}
    (hg : AEStronglyMeasurable g ((volume : Measure R3).restrict X)) (w : R3 → ℂ) :
    ∫ x, X.indicator (hg.mk g) x * w x = ∫ x in X, g x * w x := by
  have e : (fun x => X.indicator (hg.mk g) x * w x) = X.indicator (fun x => hg.mk g x * w x) := by
    funext x
    by_cases hx : x ∈ X <;> simp [hx]
  rw [e, integral_indicator hX]
  refine integral_congr_ae ?_
  filter_upwards [hg.ae_eq_mk] with x hx
  rw [hx]

theorem integral_mul_indicator_mk (hX : MeasurableSet X) {g : R3 → ℂ}
    (hg : AEStronglyMeasurable g ((volume : Measure R3).restrict X)) (w : R3 → ℂ) :
    ∫ x, w x * X.indicator (hg.mk g) x = ∫ x in X, w x * g x := by
  have e : (fun x => w x * X.indicator (hg.mk g) x) = X.indicator (fun x => w x * hg.mk g x) := by
    funext x
    by_cases hx : x ∈ X <;> simp [hx]
  rw [e, integral_indicator hX]
  refine integral_congr_ae ?_
  filter_upwards [hg.ae_eq_mk] with x hx
  rw [hx]

theorem memLp_indicator_mk (hX : MeasurableSet X) {g : R3 → ℂ}
    (hg : AEStronglyMeasurable g ((volume : Measure R3).restrict X))
    (h2 : MemLp g 2 ((volume : Measure R3).restrict X)) :
    MemLp (X.indicator (hg.mk g)) 2 (volume : Measure R3) :=
  (memLp_indicator_iff_restrict hX.nullMeasurableSet).mpr (h2.ae_eq hg.ae_eq_mk)

theorem indicator_eq_zero_of_norm (hXsub : X ⊆ closedBall (0 : R3) R) (f : R3 → ℂ) (x : R3)
    (hx : R < ‖x‖) : X.indicator f x = 0 := by
  refine indicator_of_notMem (fun hxX => ?_) _
  have := hXsub hxX
  rw [mem_closedBall, dist_zero_right] at this
  linarith

/-- **Operator form of the product formula (NB-3c → `L²(X)` pairings).** For every `u ∈ L²(X)`
and every `F ∈ L²(X)`:
`∫_X ū Q_ζ(η F) = Σᵢ ∫ K_i(ξ) (∫_X ū e^{ℓᵢ,ξ}) (k² ∫_X e^{-ℓᵢ,ξ} η F) dξ`. -/
theorem integral_conj_mul_novikovQ_eq {k : ℝ} (hk : 0 < k) (hζ : cdot ζ ζ = (k : ℂ) ^ 2)
    (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r)
    (hrL : r < L / 2) {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    {F : R3 → ℂ} (hF : MemLp F 2 ((volume : Measure R3).restrict X)) (u : L2X X) :
    ∫ x in X, conj (u x) * novikovQ k X η ζ b h hL F x =
      ∑ i : Fin 6, ∫ ξ : R2, faceK k a i h hL χ ξ *
        ((∫ x in X, conj (u x) * faceWave k (faceIso i) ξ x) *
          (((k ^ 2 : ℝ) : ℂ) * ∫ y in X, faceWave k (faceIso i) ξ (-y) * (η y * F y))) := by
  have hg : AEStronglyMeasurable (fun x => conj (u x)) ((volume : Measure R3).restrict X) :=
    Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
  have hg2 : MemLp (fun x => conj (u x)) 2 ((volume : Measure R3).restrict X) :=
    (Lp.memLp u).star
  have hs2 : MemLp (fun y => ((k ^ 2 : ℝ) : ℂ) * (η y * F y)) 2
      ((volume : Measure R3).restrict X) := (memLp_eta_mul η hF).const_mul _
  have hs := hs2.aestronglyMeasurable
  have hPF := novikovKernel_product_form_L2 hk hζ h hL hr hrL hχ hχc hχs hχa
    (hg.stronglyMeasurable_mk.measurable.indicator hX)
    (hs.stronglyMeasurable_mk.measurable.indicator hX)
    (memLp_indicator_mk hX hg hg2) (memLp_indicator_mk hX hs hs2) hR hRa
    (indicator_eq_zero_of_norm hXsub _) (indicator_eq_zero_of_norm hXsub _)
  have hL' : (∫ x, X.indicator (hg.mk _) x * ∫ y, (faddeevKernelR h hL (x - y) -
      helmholtzGreen3D k (x - y)) * X.indicator (hs.mk _) y) =
      ∫ x in X, conj (u x) * novikovQ k X η ζ b h hL F x := by
    rw [integral_indicator_mk_mul hX hg]
    refine integral_congr_ae ?_
    filter_upwards [novikovQ_ae_eq_kernel hX hR hXsub η h hL hRL hF] with x hx
    rw [integral_mul_indicator_mk hX hs, hx]
    rfl
  rw [← hL', hPF]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [integral_indicator_mk_mul hX hg, integral_indicator_mk_mul hX hs]
  have e : (∫ y in X, ((k ^ 2 : ℝ) : ℂ) * (η y * F y) * faceWave k (faceIso i) ξ (-y)) =
      ((k ^ 2 : ℝ) : ℂ) * ∫ y in X, faceWave k (faceIso i) ξ (-y) * (η y * F y) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)
  rw [e]
  rfl

/-- The face densities are measurable and `‖K_i(ξ)‖ e^{2R t(ξ)}` is integrable (`2R < a`). -/
theorem faceK_integrable {k : ℝ} (hk : 0 < k) (h : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r)
    {a : ℝ} (hR : 0 ≤ R) (hRa : 2 * R < a) (i : Fin 6) :
    AEStronglyMeasurable (faceK k a i h hL χ) volume ∧
      Integrable (fun ξ : R2 => ‖faceK k a i h hL χ ξ‖ *
        Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) := by
  have hq := integrableOn_novikovKernel_ball (k := k) h hL hr hrL.le
  have hχ2 : ContDiff ℝ 2 χ := contDiff_two_of_top hχ
  have h0 : IntegrableOn (fun y => novKer k h hL y * Δ χ y) (facePiece a i) :=
    (integrable_mul_of_integrableOn_ball hq (continuous_laplacian hχ2)
      (hχc.mono' ((subset_tsupport _).trans (tsupport_laplacian_subset χ)))
      ((tsupport_laplacian_subset χ).trans hχs)).integrableOn
  have hj : ∀ j : Fin 3, IntegrableOn (fun y => novKer k h hL y * dirDeriv e3 j χ y)
      (facePiece a i) := fun j =>
    (integrable_mul_of_integrableOn_ball hq (continuous_dirDeriv e3 j hχ2)
      (hasCompactSupport_dirDeriv e3 j hχc) ((tsupport_dirDeriv_subset j χ).trans hχs)).integrableOn
  exact ⟨aestronglyMeasurable_faceDensity k a i h0 hj,
    integrable_norm_faceDensity_mul_exp hk hR hRa i h0 hj⟩

end Kernel

/-! ### Section 5: the pairing equation and the Novikov-type `h`-equation -/

section HEquation

variable {R : ℝ} {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}

/-- **The Novikov-type `h`-equation** for an unknown `h : Fin 6 → ℝ² → ℂ` (`h i ξ` stands for
the pairing of the unknown field with the face wave `e^{-iμᵢ(ξ)·}`), with densities `K`, free term
`A₀` and coefficients `B`, all given as functions:
`h j ξ' = A₀ j ξ' + Σᵢ ∫ K i ξ · B j ξ' i ξ · k² h i ξ dξ` for every `j` and a.e. `ξ'`. -/
def HEquation (k : ℝ) (K A₀ : Fin 6 → R2 → ℂ) (B : Fin 6 → R2 → Fin 6 → R2 → ℂ)
    (h : Fin 6 → R2 → ℂ) : Prop :=
  ∀ j : Fin 6, ∀ᵐ ξ' : R2, h j ξ' = A₀ j ξ' +
    ∑ i : Fin 6, ∫ ξ : R2, K i ξ * (B j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * h i ξ))

/-- The solution class: measurable, with `|h i ξ| ≤ C e^{R t(ξ)}` a.e. -/
def GrowthClass (k R : ℝ) (h : Fin 6 → R2 → ℂ) : Prop :=
  (∀ i, AEStronglyMeasurable (h i) volume) ∧ ∃ C : ℝ, ∀ i, ∀ᵐ ξ : R2,
    ‖h i ξ‖ ≤ C * Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))

/-- The free term: `A₀ j ξ' = cwPair (-μⱼ(ξ')) ζ`. -/
def pairA₀ (k : ℝ) (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (η : LInfR3 X) (ζ : ComplexVec3) (j : Fin 6) (ξ' : R2) : ℂ :=
  cwPair k hX hR hXsub η (negVec (faceVec k (faceIso j) ξ')) ζ

/-- The coefficients: `B j ξ' i ξ = cwPair (-μⱼ(ξ')) μᵢ(ξ)`. -/
def pairB (k : ℝ) (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (η : LInfR3 X) (j : Fin 6) (ξ' : R2) (i : Fin 6) (ξ : R2) : ℂ :=
  cwPair k hX hR hXsub η (negVec (faceVec k (faceIso j) ξ')) (faceVec k (faceIso i) ξ)

/-- The solution built from the Novikov field: `hSol i ξ = ∫_X e^{-iμᵢ(ξ)·y} η U₀ V`. -/
def hSol (k : ℝ) (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (η : LInfR3 X) (V : L2X X) (i : Fin 6) (ξ : R2) : ℂ :=
  wavePair k hX hR hXsub η (negVec (faceVec k (faceIso i) ξ)) V

theorem integral_conj_mul_faceWave {k : ℝ} (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {μ' : ComplexVec3} {v : L2X X}
    (hv : ∀ W : L2X X, wavePair k hX hR hXsub η μ' W = ∫ y in X, conj (v y) * W y)
    (σ : R3 ≃ₗᵢ[ℝ] R3) (ξ : R2) :
    ∫ x in X, conj (v x) * faceWave k σ ξ x = cwPair k hX hR hXsub η μ' (faceVec k σ ξ) := by
  rw [cwPair, hv]
  refine integral_congr_ae ?_
  filter_upwards [cgoPlaneWaveL2_ae (faceVec k σ ξ) hX hXsub] with x hx
  rw [hx, cgoPlaneWave_faceVec]

theorem integral_faceWave_neg_mul {k : ℝ} (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (σ : R3 ≃ₗᵢ[ℝ] R3) (ξ : R2)
    (V : L2X X) :
    ∫ y in X, faceWave k σ ξ (-y) * (η y * physTotal k hX hR hXsub η V y) =
      wavePair k hX hR hXsub η (negVec (faceVec k σ ξ)) V := by
  rw [wavePair]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [cgoPlaneWave_negVec_faceVec]

/-- **The pairing equation.** For the Novikov field `V` (`V = e^{iζ·} + Q_ζ(η U₀ V)`) and every
complex `μ'`:
`wavePair μ' V = cwPair μ' ζ + Σᵢ ∫ K_i(ξ) cwPair μ' μᵢ(ξ) · k² wavePair (-μᵢ(ξ)) V dξ`. -/
theorem wavePair_eq_of_novikovEq {k : ℝ} (hk : 0 < k) (hζ : cdot ζ ζ = (k : ℂ) ^ 2)
    (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r)
    (hrL : r < L / 2) {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (V : L2X X) (hV : NovikovEq k hX hR hXsub η ζ b h hL V) (μ' : ComplexVec3) :
    wavePair k hX hR hXsub η μ' V = cwPair k hX hR hXsub η μ' ζ +
      ∑ i : Fin 6, ∫ ξ : R2, faceK k a i h hL χ ξ *
        (cwPair k hX hR hXsub η μ' (faceVec k (faceIso i) ξ) *
          (((k ^ 2 : ℝ) : ℂ) * hSol k hX hR hXsub η V i ξ)) := by
  obtain ⟨v, hv⟩ := exists_riesz_pairFun hX hR hXsub η hunit μ'
  have hsplit : V = cgoPlaneWaveL2 ζ hX hXsub + (V - cgoPlaneWaveL2 ζ hX hXsub) := by abel
  rw [wavePair_eq_pairFun hX hR hXsub η hunit, hsplit, map_add, ← wavePair_eq_pairFun hX hR hXsub
    η hunit, ← wavePair_eq_pairFun hX hR hXsub η hunit, ← hsplit, ← cwPair, hv]
  congr 1
  have hD := sub_cgoPlaneWaveL2_ae_novikovQ hX hR hXsub η h hL V hV
  rw [integral_congr_ae (hD.mono fun x hx => congrArg (fun z => conj (v x) * z) hx),
    integral_conj_mul_novikovQ_eq hk hζ h hL hRL hr hrL hχ hχc hχs hχa hRa hX hR hXsub η
      (memLp_physTotal k hX hR hXsub η V) v]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [integral_conj_mul_faceWave hX hR hXsub η hv, integral_faceWave_neg_mul hX hR hXsub η,
    hSol]

/-- **Existence:** `hSol` solves the `h`-equation with the complex-wave coefficients. -/
theorem hEquation_hSol {k : ℝ} (hk : 0 < k) (hζ : cdot ζ ζ = (k : ℂ) ^ 2)
    (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r)
    (hrL : r < L / 2) {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (V : L2X X) (hV : NovikovEq k hX hR hXsub η ζ b h hL V) :
    HEquation k (fun i => faceK k a i h hL χ) (pairA₀ k hX hR hXsub η ζ)
      (pairB k hX hR hXsub η) (hSol k hX hR hXsub η V) := fun _ =>
  Eventually.of_forall fun _ =>
    wavePair_eq_of_novikovEq hk hζ h hL hRL hr hrL hχ hχc hχs hχa hRa hX hR hXsub η hunit V hV _

/-- `hSol` lies in the growth class. -/
theorem growthClass_hSol {k : ℝ} (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (V : L2X X) : GrowthClass k R (hSol k hX hR hXsub η V) := by
  set G := physTotalCLM k hX hR hXsub η hunit V
  have he : ∀ i ξ, hSol k hX hR hXsub η V i ξ =
      pairCLM η (cgoPlaneWaveL2 (negVec (faceVec k (faceIso i) ξ)) hX hXsub) G := fun i ξ =>
    wavePair_eq_pairCLM hX hR hXsub η hunit _ V
  refine ⟨fun i => ?_, ‖pairCLM η‖ * sqrtVol X * ‖G‖, fun i => Eventually.of_forall fun ξ => ?_⟩
  · have hc : Continuous (hSol k hX hR hXsub η V i) := by
      have : (hSol k hX hR hXsub η V i) =
          fun ξ => (pairCLM η).flip G
            (cgoPlaneWaveL2 (negVec (faceVec k (faceIso i) ξ)) hX hXsub) :=
        funext fun ξ => by rw [he]; rfl
      rw [this]
      exact ((pairCLM η).flip G).continuous.comp
        (continuous_cgoPlaneWaveL2_comp hX hXsub (continuous_negFaceVec_wave k (faceIso i)))
    exact hc.aestronglyMeasurable
  · rw [he]
    refine ((pairCLM η).le_opNorm₂ _ _).trans ?_
    have h1 := norm_cgoPlaneWaveL2_negFaceVec_le hX hXsub k (faceIso i) ξ
    have := norm_nonneg (pairCLM η)
    have := norm_nonneg G
    calc ‖pairCLM η‖ * ‖cgoPlaneWaveL2 (negVec (faceVec k (faceIso i) ξ)) hX hXsub‖ * ‖G‖
        ≤ ‖pairCLM η‖ * (sqrtVol X *
            Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) * ‖G‖ := by gcongr
      _ = _ := by ring

/-- **Unique solvability (transfer from Novikov's volume equation).** Above the threshold, every
solution of the `h`-equation in the growth class is the Novikov pairing `hSol` (a.e.). -/
theorem hSol_unique {k : ℝ} (hk : 0 < k) (hζ : cdot ζ ζ = (k : ℂ) ^ 2)
    (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r)
    (hrL : r < L / 2) {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (hc : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < c)
    (V : L2X X) (hV : NovikovEq k hX hR hXsub η ζ b h hL V)
    (g : Fin 6 → R2 → ℂ) (hg : GrowthClass k R g)
    (hgE : HEquation k (fun i => faceK k a i h hL χ) (pairA₀ k hX hR hXsub η ζ)
      (pairB k hX hR hXsub η) g) :
    ∀ i, g i =ᵐ[volume] hSol k hX hR hXsub η V i := by
  obtain ⟨hgm, C, hgC⟩ := hg
  have hK := fun i => faceK_integrable hk h hL hr hrL hχ hχc hχs hR.le hRa i
  -- the integrands of the candidate field
  obtain ⟨Ii, hIidef⟩ : ∃ Ii : Fin 6 → R2 → L2X X, Ii = fun i ξ =>
      (faceK k a i h hL χ ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ)) •
        cgoPlaneWaveL2 (faceVec k (faceIso i) ξ) hX hXsub := ⟨_, rfl⟩
  have hIi : ∀ i, Integrable (Ii i) := by
    intro i
    have hmeas : AEStronglyMeasurable (Ii i) volume := by
      rw [hIidef]
      exact ((hK i).1.mul (aestronglyMeasurable_const.mul (hgm i))).smul
        (continuous_cgoPlaneWaveL2_comp hX hXsub
          (continuous_faceVec_wave k (faceIso i))).aestronglyMeasurable
    refine (((hK i).2.mul_const (k ^ 2 * |C| * sqrtVol X))).mono' hmeas ?_
    filter_upwards [hgC i] with ξ hξ
    have h1 := norm_cgoPlaneWaveL2_faceVec_le hX hXsub k (faceIso i) ξ
    set E := Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))
    have hE2 : Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) = E * E := by
      rw [← Real.exp_add]; ring_nf
    have hξ' : ‖g i ξ‖ ≤ |C| * E := hξ.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
      (Real.exp_pos _).le)
    have hk2 : ‖(((k ^ 2 : ℝ) : ℂ))‖ = k ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [hIidef, norm_smul, norm_mul, hk2, hE2]
    have := norm_nonneg (faceK k a i h hL χ ξ)
    have := sqrtVol_nonneg X
    have := norm_nonneg (g i ξ)
    have hE0 := (Real.exp_pos (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))).le
    calc ‖faceK k a i h hL χ ξ‖ * (k ^ 2 * ‖g i ξ‖) *
          ‖cgoPlaneWaveL2 (faceVec k (faceIso i) ξ) hX hXsub‖
        ≤ ‖faceK k a i h hL χ ξ‖ * (k ^ 2 * (|C| * E)) * (sqrtVol X * E) := by gcongr
      _ = _ := by ring
  obtain ⟨W, hWdef⟩ : ∃ W : L2X X, W = cgoPlaneWaveL2 ζ hX hXsub + ∑ i, ∫ ξ, Ii i ξ :=
    ⟨_, rfl⟩
  -- the pairings of `W`
  have hc1 : ∀ μ', wavePair k hX hR hXsub η μ' W = cwPair k hX hR hXsub η μ' ζ +
      ∑ i : Fin 6, ∫ ξ : R2, faceK k a i h hL χ ξ *
        (cwPair k hX hR hXsub η μ' (faceVec k (faceIso i) ξ) *
          (((k ^ 2 : ℝ) : ℂ) * g i ξ)) := by
    intro μ'
    rw [wavePair_eq_pairFun hX hR hXsub η hunit, hWdef, map_add, map_sum, cwPair,
      wavePair_eq_pairFun hX hR hXsub η hunit]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ContinuousLinearMap.integral_comp_comm _ (hIi i)]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [hIidef, map_smul, smul_eq_mul, cwPair, wavePair_eq_pairFun hX hR hXsub η hunit]
    ring
  have hc1' : ∀ j, ∀ᵐ ξ' : R2, hSol k hX hR hXsub η W j ξ' = g j ξ' := fun j => by
    filter_upwards [hgE j] with ξ' hξ'
    rw [hξ', hSol, hc1]
    rfl
  -- `W` solves Novikov's equation
  have hW : NovikovEq k hX hR hXsub η ζ b h hL W := by
    have hRL2 : 2 * R < L := by linarith
    set Q := novikovQL2 k hX hR hXsub η h hL hRL2 (memLp_physTotal k hX hR hXsub η W)
    have hEq : W - cgoPlaneWaveL2 ζ hX hXsub = Q := by
      refine ext_inner_left ℂ fun u => ?_
      have hWe : W - cgoPlaneWaveL2 ζ hX hXsub = ∑ i, ∫ ξ, Ii i ξ := by
        rw [hWdef]; abel
      rw [hWe, inner_sum, inner_L2X_eq u Q]
      rw [integral_congr_ae ((novikovQL2_ae k hX hR hXsub η h hL hRL2
        (memLp_physTotal k hX hR hXsub η W)).mono fun x hx =>
          congrArg (fun z => conj (u x) * z) hx),
        integral_conj_mul_novikovQ_eq hk hζ h hL hRL hr hrL hχ hχc hχs hχa hRa hX hR hXsub η
          (memLp_physTotal k hX hR hXsub η W) u]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_inner (hIi i) u]
      refine integral_congr_ae ?_
      filter_upwards [hc1' i] with ξ hξ
      simp only [hIidef, inner_smul_right]
      rw [inner_L2X_eq, integral_faceWave_neg_mul hX hR hXsub η, ← hSol, hξ]
      have e : ∫ y in X, conj (u y) * cgoPlaneWaveL2 (faceVec k (faceIso i) ξ) hX hXsub y =
          ∫ x in X, conj (u x) * faceWave k (faceIso i) ξ x := by
        refine integral_congr_ae ?_
        filter_upwards [cgoPlaneWaveL2_ae (faceVec k (faceIso i) ξ) hX hXsub] with x hx
        rw [hx, cgoPlaneWave_faceVec]
      rw [e]
      ring
    have hfun := congrArg (fun f : L2X X => (f : R3 → ℂ)) hEq
    filter_upwards [Lp.coeFn_sub W (cgoPlaneWaveL2 ζ hX hXsub),
      novikovQL2_ae k hX hR hXsub η h hL hRL2 (memLp_physTotal k hX hR hXsub η W),
      cgoPlaneWaveL2_ae ζ hX hXsub] with x h1 h2 h3
    have h4 := congrFun hfun x
    rw [h1, Pi.sub_apply, h2, h3] at h4
    rw [← h4]
    ring
  -- uniqueness of the Novikov field
  obtain ⟨⟨V0, -, huniq⟩, -⟩ := novikov_volume_equation hX hR hXsub η hunit h hL (by linarith) hc
  have hWV : W = V := (huniq W hW).trans (huniq V hV).symm
  intro i
  filter_upwards [hc1' i] with ξ hξ
  rw [← hξ, hWV]

end HEquation

/-! ### Section 6: the CGO datum from the `h`-equation, and the capstone -/

section Capstone

variable {R : ℝ}

/-- **`t_η` from any solution of the `h`-equation.** Above the threshold, for every solution `g` of
the `h`-equation (complex-wave coefficients, `ζ = ζ₂(ξ₀, k, s)`) in the growth class,
`t_η(ξ₀, k, s) = k² (cwPair (-ζ₁) ζ₂ + Σᵢ ∫ K_i(ξ) cwPair (-ζ₁) μᵢ(ξ) · k² g i ξ dξ)`. -/
theorem cgoScatteringTransform_eq_hEquation {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (ξ₀ : R3) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (hRL : 4 * R < L)
    (hsbig : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    (g : Fin 6 → R2 → ℂ) (hg : GrowthClass k R g)
    (hgE : HEquation k (fun i => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ)
      (pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s)) (pairB k hX hR hXsub η) g) :
    cgoScatteringTransform hX hR hXsub k η ξ₀ s (show 2 * R < L by linarith) =
      ((k ^ 2 : ℝ) : ℂ) * (cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (cgoVec2 ξ₀ k s) +
        ∑ i : Fin 6, ∫ ξ : R2, faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ ξ *
          (cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (faceVec k (faceIso i) ξ) *
            (((k ^ 2 : ℝ) : ℂ) * g i ξ))) := by
  have hRL2 : 2 * R < L := by linarith
  have hadm := admissible_cgoVec2 ξ₀ k hs
  obtain ⟨⟨V, hV, -⟩, -⟩ := novikov_volume_equation hX hR hXsub η hunit hadm hL hRL2 hsbig
  rw [cgoScatteringTransform_eq_novikov hX hR hXsub η hunit ξ₀ hs hL hRL2 hsbig V hV]
  congr 1
  change wavePair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) V = _
  rw [wavePair_eq_of_novikovEq hk (cdot_cgoVec2_self ξ₀ k s) hadm hL hRL hr hrL hχ hχc hχs hχa
    hRa hX hR hXsub η hunit V hV]
  congr 1
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards [hSol_unique hk (cdot_cgoVec2_self ξ₀ k s) hadm hL hRL hr hrL hχ hχc hχs hχa
    hRa hX hR hXsub η hunit hsbig V hV g hg hgE i] with ξ hξ
  rw [hξ]

/-- **PHYSICAL DIFFRACTION TOMOGRAPHY IN 3D VIA NOVIKOV'S `h`-EQUATION.** Passive bounded
`η ∈ L^∞(X)`, `X ⊆ B̄(0, R)`, `k > 0`, box `L > 4R`, cutoff `χ` (smooth, supported in `B(0, r)`,
`r < L/2`, equal to `1` on `(-a, a)³`, `a > 2R`), frequency `ξ₀`. For every `s` above the
threshold `L k² ‖η‖ / 2π`, with `ζ = ζ₂(ξ₀, k, s)`:

1. the `h`-equation `h j ξ' = A₀ j ξ' + Σᵢ ∫ K_i(ξ) B j ξ' i ξ k² h i ξ dξ`, whose densities `K_i`
   depend on `(ξ₀, k, s, L, a, χ)` only and whose coefficients `A₀, B` are complex-wave pairings
   (`cwPair`: exponentials in, no unknown field), has a solution in the growth class;
2. any two solutions in the growth class agree a.e.;
3. every such solution gives `t_η(ξ₀, k, s) = k² (cwPair (-ζ₁) ζ₂ + Σᵢ ∫ K_i cwPair (-ζ₁) μᵢ k² h)`;
4. `‖(k²)⁻¹ t_η(ξ₀, k, s) - 𝓕(1_X η)(ξ₀/2π)‖ ≤ L⁴ k² ‖η‖² / (2πs - L k² ‖η‖)`. -/
theorem physical_diffraction_tomography_hEquation_3D {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L)
    {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ}
    (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a) (η : LInfR3 X) (hp : IsPassive η)
    (ξ₀ : R3) :
    ∀ (s : ℝ) (hs : 0 < s), L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s →
      (∃ g : Fin 6 → R2 → ℂ, GrowthClass k R g ∧
        HEquation k (fun i => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ)
          (pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s)) (pairB k hX hR hXsub η) g) ∧
      (∀ g g' : Fin 6 → R2 → ℂ, GrowthClass k R g →
        HEquation k (fun i => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ)
          (pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s)) (pairB k hX hR hXsub η) g →
        GrowthClass k R g' →
        HEquation k (fun i => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ)
          (pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s)) (pairB k hX hR hXsub η) g' →
        ∀ i, g i =ᵐ[volume] g' i) ∧
      (∀ g : Fin 6 → R2 → ℂ, GrowthClass k R g →
        HEquation k (fun i => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ)
          (pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s)) (pairB k hX hR hXsub η) g →
        cgoScatteringTransform hX hR hXsub k η ξ₀ s (show 2 * R < L by linarith) =
          ((k ^ 2 : ℝ) : ℂ) * (cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (cgoVec2 ξ₀ k s) +
            ∑ i : Fin 6, ∫ ξ : R2, faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ ξ *
              (cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (faceVec k (faceIso i) ξ) *
                (((k ^ 2 : ℝ) : ℂ) * g i ξ)))) ∧
      ‖((k ^ 2 : ℝ) : ℂ)⁻¹ *
          cgoScatteringTransform hX hR hXsub k η ξ₀ s (show 2 * R < L by linarith) -
          FourierTransform.fourier (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
        L ^ 4 * k ^ 2 * ‖η‖ ^ 2 / (2 * Real.pi * s - L * k ^ 2 * ‖η‖) := by
  intro s hs hsb
  have hRL2 : 2 * R < L := by linarith
  have hunit := isUnit_of_passive hk hX hR hXsub η hp
  have hadm := admissible_cgoVec2 ξ₀ k hs
  have hζ := cdot_cgoVec2_self ξ₀ k s
  obtain ⟨⟨V, hV, -⟩, -⟩ := novikov_volume_equation hX hR hXsub η hunit hadm hL hRL2 hsb
  refine ⟨⟨hSol k hX hR hXsub η V, growthClass_hSol hX hR hXsub η hunit V,
    hEquation_hSol hk hζ hadm hL hRL hr hrL hχ hχc hχs hχa hRa hX hR hXsub η hunit V hV⟩,
    fun g g' hg hgE hg' hg'E i => ?_,
    fun g hg hgE => cgoScatteringTransform_eq_hEquation hk hX hR hXsub η hunit ξ₀ hs hL hRL hsb
      hr hrL hχ hχc hχs hχa hRa g hg hgE, ?_⟩
  · filter_upwards [hSol_unique hk hζ hadm hL hRL hr hrL hχ hχc hχs hχa hRa hX hR hXsub η hunit
      hsb V hV g hg hgE i, hSol_unique hk hζ hadm hL hRL hr hrL hχ hχc hχs hχa hRa hX hR hXsub η
      hunit hsb V hV g' hg' hg'E i] with ξ h1 h2
    rw [h1, h2]
  · exact ((physical_diffraction_tomography_3D hk hX hR hXsub hRL2).2.2.2.1 η ξ₀).2 s hs hsb

end Capstone

end MathlibExt.Analysis.Scattering.NovikovHEquation3D
