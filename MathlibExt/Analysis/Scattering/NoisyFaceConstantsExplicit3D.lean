/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D

/-!
# The face constants of the noisy reconstruction as explicit functions of `s` (rung NS-5b)

The noisy data-only reconstruction (`NoisyReconstructionAdmissible3D`, NS-5a) is bounded in terms
of the face constants `faceDecayA`, `faceDecayB` of the Novikov kernel `q = G_ζ - Φ_k`. They are
integrals of `q` against derivatives of the cutoff `χ` over the face pieces, and depend on
`s` through `ζ = ζ₂(ξ₀, k, s)`. This file bounds them by closed forms in `s`.

## Main results

* `norm_faddeevKernelTorus_le`: `‖g‖_{L²(𝕋³)} ≤ kernelDelta⁻¹ · kernelZ`,
  `kernelZ = (Σ_n (1 + |n|²)⁻²)^{1/2}` (the kernel of Hähner's resolvent, via Parseval).
* `integral_norm_faddeevKernelR_ball_le`: `∫_{B(0,r)} |G_ζ| ≤ e^{‖Im ζ‖ r} ‖g‖` for `r ≤ L/2`
  (the box factors `L^{±3}` cancel).
* `inv_kernelDelta_le`: `kernelDelta⁻¹ ≤ 4L²/π² + 4‖Re ζ‖² L³/(π³ c) + L/(πc)`.
* `kerMass`: `e^{‖Im ζ‖ r} (4L²/π² + 4‖Re ζ‖² L³/(π³ c) + L/(πc)) kernelZ + |B(0,r)|/(4πa)`.
* `faceDecayA_le`, `faceDecayB_le`: `faceDecayA ≤ (1 + 6|k|) Cχ kerMass`,
  `faceDecayB ≤ 24π Cχ kerMass`, for any `Cχ ≥ sup |Δχ|, sup |∂_j χ|`.
* `kerMass_cgoVec2_le` (**headline for `s`**): at `ζ₂(ξ₀, k, s)`, `c = s`:
  `kerMass ≤ kerMassS = e^{r(s + |ξ₀|/2)} (4L²/π² + 4(s + k + |ξ₀|/2)² L³/(π³ s) + L/(πs)) kernelZ
  + |B(0,r)|/(4πa)`, an explicit closed form in `s`.
* `faceMassBound_le_explicit`, `faceTail_le_explicit`: the NS-4 constants `faceMassBound` and
  `faceTail(Ξ)` at `ζ₂(s)` are at most explicit closed forms in `s` (and `Ξ`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NoisyFaceConstantsExplicit3D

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
open MathlibExt.Analysis.Scattering.NoisyReconstructionAdmissible3D

/-! ### Section 1: the `L²` norm of the torus kernel -/

section KernelNorm

variable {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}

/-- `kernelZ = (Σ_{n ∈ ℤ³} (1 + |n|²)⁻²)^{1/2}`, an absolute constant. -/
def kernelZ : ℝ := Real.sqrt (∑' n : Fin 3 → ℤ, ((1 + ∑ j, ((n j : ℝ)) ^ 2) ^ 2)⁻¹)

theorem kernelZ_nonneg : 0 ≤ kernelZ := Real.sqrt_nonneg _

/-- **Parseval for the kernel:** `‖g‖_{L²(𝕋³)} ≤ kernelDelta⁻¹ · kernelZ`. -/
theorem norm_faddeevKernelTorus_le (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) :
    ‖faddeevKernelTorus h hL‖ ≤ (kernelDelta ζ c L)⁻¹ * kernelZ := by
  have hδ := kernelDelta_pos h hL
  rw [faddeevKernelTorus, LinearIsometryEquiv.norm_map,
    lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat]
  have hs : Summable fun n : Fin 3 → ℤ => ‖faddeevKernelSeq ζ b L n‖ ^ (2 : ℝ) :=
    (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp
      (memℓp_faddeevKernelSeq h hL) |>.congr fun n => by simp
  have hle : ∀ n : Fin 3 → ℤ, ‖faddeevKernelSeq ζ b L n‖ ^ (2 : ℝ) ≤
      ((kernelDelta ζ c L) ^ 2)⁻¹ * ((1 + ∑ j, ((n j : ℝ)) ^ 2) ^ 2)⁻¹ := by
    intro n
    have hq := norm_faddeevEigG_ge_quadratic h hL n
    obtain ⟨N, hN⟩ : ∃ N, N = ∑ j, ((n j : ℝ)) ^ 2 := ⟨_, rfl⟩
    rw [← hN] at hq ⊢
    have hN0 : 0 ≤ N := by rw [hN]; positivity
    have hpos : 0 < kernelDelta ζ c L * (1 + N) := by positivity
    unfold faddeevKernelSeq
    rw [norm_inv, Real.rpow_two, inv_pow]
    calc (‖faddeevEigG ζ b L n‖ ^ 2)⁻¹ ≤ ((kernelDelta ζ c L * (1 + N)) ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ hpos.le hq 2)
      _ = ((kernelDelta ζ c L) ^ 2)⁻¹ * ((1 + N) ^ 2)⁻¹ := by rw [mul_pow, mul_inv]
  have hsum := Summable.tsum_le_tsum hle hs
    (summable_one_add_normSq_inv_sq.mul_left ((kernelDelta ζ c L) ^ 2)⁻¹)
  rw [tsum_mul_left] at hsum
  have h0 : 0 ≤ ∑' n : Fin 3 → ℤ, ‖faddeevKernelSeq ζ b L n‖ ^ (2 : ℝ) :=
    tsum_nonneg fun n => by positivity
  rw [show (1 / 2 : ℝ) = 1 / 2 from rfl, ← Real.sqrt_eq_rpow]
  calc Real.sqrt (∑' n : Fin 3 → ℤ, ‖faddeevKernelSeq ζ b L n‖ ^ (2 : ℝ))
      ≤ Real.sqrt (((kernelDelta ζ c L) ^ 2)⁻¹ *
          ∑' n : Fin 3 → ℤ, ((1 + ∑ j, ((n j : ℝ)) ^ 2) ^ 2)⁻¹) := Real.sqrt_le_sqrt hsum
    _ = (kernelDelta ζ c L)⁻¹ * kernelZ := by
        rw [Real.sqrt_mul (by positivity), ← inv_pow, Real.sqrt_sq (by positivity)]
        rfl

/-- `∫_𝕋 |g| ≤ ‖g‖_{L²}` on the (probability) torus. -/
theorem integral_norm_le_norm_L2Torus3 (g : L2Torus3) :
    ∫ τ, ‖(g : UnitAddTorus (Fin 3) → ℂ) τ‖ ∂torusMeasure3 ≤ ‖g‖ := by
  have h1 : eLpNorm (g : UnitAddTorus (Fin 3) → ℂ) 1 torusMeasure3 ≤
      eLpNorm (g : UnitAddTorus (Fin 3) → ℂ) 2 torusMeasure3 :=
    eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) (by norm_num)
  rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable g),
    ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g), Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) h1

/-- **`L¹` mass of the Faddeev kernel on a ball:** `∫_{B(0,r)} |G_ζ| ≤ e^{‖Im ζ‖ r} ‖g‖`,
`r ≤ L/2` (the factors `L^{-3}` and `|box| = L³` cancel). -/
theorem integral_norm_faddeevKernelR_ball_le (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L)
    {r : ℝ} (hrL : r ≤ L / 2) :
    ∫ z in ball (0 : R3) r, ‖faddeevKernelR h hL z‖ ≤
      Real.exp (‖ζ.im‖ * r) * ‖faddeevKernelTorus h hL‖ := by
  set g := faddeevKernelTorus h hL with hg
  have hsub : ball (0 : R3) r ⊆ boxSet b L :=
    (ball_subset_ball hrL).trans (ball_subset_boxSet b L)
  have hbox : volume (boxSet b L) ≠ ⊤ := by
    have : (volume : Measure R3).restrict (boxSet b L) univ ≠ ⊤ := by
      have hmap := map_boxToTorus_eq (b := b) hL
      have h1 := congrArg (fun μ => μ univ) hmap
      simp only [Measure.map_apply (measurable_boxToTorus b L) MeasurableSet.univ,
        preimage_univ, smul_apply, smul_eq_mul, measure_univ, mul_one] at h1
      rw [h1]; exact ENNReal.ofReal_ne_top
    simpa using this
  have hgT : IntegrableOn (fun z => (g : UnitAddTorus (Fin 3) → ℂ) (boxToTorus b L z))
      (boxSet b L) := by
    have : IsFiniteMeasure ((volume : Measure R3).restrict (boxSet b L)) :=
      isFiniteMeasure_restrict.mpr hbox
    exact (memLp_comp_boxToTorus hL (Lp.memLp g)).integrable (by norm_num)
  have hE0 := (Real.exp_pos (‖ζ.im‖ * r)).le
  have hL3 : 0 < L ^ 3 := by positivity
  -- pointwise on the ball
  have hpt : ∀ z ∈ ball (0 : R3) r, ‖faddeevKernelR h hL z‖ ≤
      (L ^ 3)⁻¹ * Real.exp (‖ζ.im‖ * r) *
        ‖(g : UnitAddTorus (Fin 3) → ℂ) (boxToTorus b L z)‖ := by
    intro z hz
    rw [mem_ball, dist_zero_right] at hz
    unfold faddeevKernelR
    rw [norm_mul, norm_mul, norm_mul, norm_halfPhase, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL3)]
    gcongr
    exact (norm_cgoPlaneWave_le ζ z).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.le (norm_nonneg _)))
  have hint_ball : IntegrableOn (fun z => (L ^ 3)⁻¹ * Real.exp (‖ζ.im‖ * r) *
      ‖(g : UnitAddTorus (Fin 3) → ℂ) (boxToTorus b L z)‖) (ball (0 : R3) r) :=
    (hgT.mono_set hsub).norm.const_mul _
  calc ∫ z in ball (0 : R3) r, ‖faddeevKernelR h hL z‖
      ≤ ∫ z in ball (0 : R3) r, (L ^ 3)⁻¹ * Real.exp (‖ζ.im‖ * r) *
          ‖(g : UnitAddTorus (Fin 3) → ℂ) (boxToTorus b L z)‖ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hint_ball
          ((ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall hpt))
    _ ≤ ∫ z in boxSet b L, (L ^ 3)⁻¹ * Real.exp (‖ζ.im‖ * r) *
          ‖(g : UnitAddTorus (Fin 3) → ℂ) (boxToTorus b L z)‖ :=
        setIntegral_mono_set (hgT.norm.const_mul _)
          (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall hsub)
    _ = (L ^ 3)⁻¹ * Real.exp (‖ζ.im‖ * r) *
          ∫ z in boxSet b L, ‖(g : UnitAddTorus (Fin 3) → ℂ) (boxToTorus b L z)‖ :=
        integral_const_mul _ _
    _ = (L ^ 3)⁻¹ * Real.exp (‖ζ.im‖ * r) *
          (L ^ 3 * ∫ τ, ‖(g : UnitAddTorus (Fin 3) → ℂ) τ‖ ∂torusMeasure3) := by
        congr 1
        have hmeas : AEStronglyMeasurable (fun τ => ‖(g : UnitAddTorus (Fin 3) → ℂ) τ‖)
            (Measure.map (boxToTorus b L) ((volume : Measure R3).restrict (boxSet b L))) := by
          rw [map_boxToTorus_eq hL]
          exact (Lp.aestronglyMeasurable g).norm.smul_measure _
        rw [← integral_map (measurable_boxToTorus b L).aemeasurable hmeas,
          map_boxToTorus_eq hL, integral_smul_measure, ENNReal.toReal_ofReal hL3.le, smul_eq_mul]
    _ = Real.exp (‖ζ.im‖ * r) * ∫ τ, ‖(g : UnitAddTorus (Fin 3) → ℂ) τ‖ ∂torusMeasure3 := by
        field_simp
    _ ≤ Real.exp (‖ζ.im‖ * r) * ‖g‖ :=
        mul_le_mul_of_nonneg_left (integral_norm_le_norm_L2Torus3 g) hE0

/-- **`kernelDelta⁻¹` in closed form:**
`kernelDelta⁻¹ ≤ 4L²/π² + 4‖Re ζ‖² L³/(π³ c) + L/(πc)`. -/
def kernelDeltaInvBound (ζ : ComplexVec3) (c L : ℝ) : ℝ :=
  4 * L ^ 2 / Real.pi ^ 2 + 4 * ‖ζ.re‖ ^ 2 * L ^ 3 / (Real.pi ^ 3 * c) + L / (Real.pi * c)

theorem inv_kernelDelta_le (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) :
    (kernelDelta ζ c L)⁻¹ ≤ kernelDeltaInvBound ζ c L := by
  have hc := h.pos
  have hπ := Real.pi_pos
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = 2 * Real.pi * c / L := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ‖ζ.re‖ ^ 2 := ⟨_, rfl⟩
  have hc0p : 0 < c0 := by rw [hc0]; positivity
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hx : 0 < c0 / (2 * (c0 + 2 * A)) * (Real.pi / L) ^ 2 / 2 := by positivity
  have hy : 0 < c0 / 2 := by positivity
  have hδ : kernelDelta ζ c L = min (c0 / (2 * (c0 + 2 * A)) * (Real.pi / L) ^ 2 / 2) (c0 / 2) :=
    by unfold kernelDelta; rw [← hc0, ← hA]
  rw [hδ]
  have hmin : (min (c0 / (2 * (c0 + 2 * A)) * (Real.pi / L) ^ 2 / 2) (c0 / 2))⁻¹ ≤
      (c0 / (2 * (c0 + 2 * A)) * (Real.pi / L) ^ 2 / 2)⁻¹ + (c0 / 2)⁻¹ := by
    rcases min_choice (c0 / (2 * (c0 + 2 * A)) * (Real.pi / L) ^ 2 / 2) (c0 / 2) with e | e <;>
      rw [e] <;> linarith [inv_pos.mpr hx, inv_pos.mpr hy]
  refine hmin.trans (le_of_eq ?_)
  unfold kernelDeltaInvBound
  rw [← hA, hc0]
  field_simp
  ring

theorem kernelDeltaInvBound_nonneg (ζ : ComplexVec3) {c L : ℝ} (hc : 0 < c) (hL : 0 < L) :
    0 ≤ kernelDeltaInvBound ζ c L := by
  unfold kernelDeltaInvBound
  have := Real.pi_pos
  positivity

end KernelNorm

/-! ### Section 2: the face constants -/

section Faces

variable {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}

/-- The kernel mass that controls every face constant:
`e^{‖Im ζ‖ r} kernelDeltaInvBound kernelZ + |B(0,r)|/(4πa)`. -/
def kerMass (ζ : ComplexVec3) (c L r a : ℝ) : ℝ :=
  Real.exp (‖ζ.im‖ * r) * kernelDeltaInvBound ζ c L * kernelZ +
    (volume (ball (0 : R3) r)).toReal / (4 * Real.pi * a)

theorem kerMass_nonneg (ζ : ComplexVec3) {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (r : ℝ) {a : ℝ}
    (ha : 0 < a) : 0 ≤ kerMass ζ c L r a := by
  unfold kerMass
  have := kernelDeltaInvBound_nonneg ζ hc hL
  have := kernelZ_nonneg
  have := Real.pi_pos
  positivity

/-- On a face piece `|y| ≥ a`. -/
theorem le_norm_of_mem_facePiece {a : ℝ} {i : Fin 6} {y : R3} (hy : y ∈ facePiece a i) :
    a ≤ ‖y‖ := by
  have h1 : a ≤ faceCoord i y := hy.1
  have h2 : ∀ j : Fin 3, |y j| ≤ ‖y‖ := fun j => by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y j
  refine h1.trans ?_
  fin_cases i <;>
    simp only [faceCoord, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.reduceFinMk,
      Matrix.cons_val] <;>
    first
    | exact (le_abs_self _).trans (h2 _)
    | exact (neg_le_abs _).trans (h2 _)

/-- **A face integral of the Novikov kernel against a bounded function supported in `B(0,r)`:**
`∫_{facePiece} |q f| ≤ Cf · kerMass`. -/
theorem integral_facePiece_norm_novKer_mul_le {k : ℝ} (h : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) {r a : ℝ} (hrL : r ≤ L / 2) (ha : 0 < a) (i : Fin 6) {f : R3 → ℂ} {Cf : ℝ}
    (hCf : ∀ y, ‖f y‖ ≤ Cf) (hfs : ∀ y, y ∉ ball (0 : R3) r → f y = 0) :
    ∫ y in facePiece a i, ‖novKer k h hL y * f y‖ ≤ Cf * kerMass ζ c L r a := by
  have hc := h.pos
  have hπ := Real.pi_pos
  have hCf0 : 0 ≤ Cf := (norm_nonneg _).trans (hCf 0)
  have hG := integrableOn_faddeevKernelR_ball h hL hrL
  set F : R3 → ℝ := fun y => Cf * (‖faddeevKernelR h hL y‖ + (4 * Real.pi * a)⁻¹) with hF
  have hFi : IntegrableOn F (ball (0 : R3) r) := by
    have hfin : volume (ball (0 : R3) r) ≠ ⊤ := measure_ball_lt_top.ne
    exact (hG.norm.add (integrableOn_const hfin)).const_mul Cf
  have hFi' : Integrable ((ball (0 : R3) r).indicator F) :=
    (integrable_indicator_iff measurableSet_ball).mpr hFi
  have hpt : ∀ y ∈ facePiece a i, ‖novKer k h hL y * f y‖ ≤ (ball (0 : R3) r).indicator F y := by
    intro y hy
    by_cases hyb : y ∈ ball (0 : R3) r
    · rw [indicator_of_mem hyb, hF, norm_mul, mul_comm]
      have hya := le_norm_of_mem_facePiece hy
      have hΦ : ‖helmholtzGreen3D k y‖ ≤ (4 * Real.pi * a)⁻¹ := by
        rw [norm_helmholtzGreen3D]
        exact inv_anti₀ (by positivity) (by nlinarith)
      have hq : ‖novKer k h hL y‖ ≤ ‖faddeevKernelR h hL y‖ + (4 * Real.pi * a)⁻¹ := by
        unfold novKer
        exact (norm_sub_le _ _).trans (add_le_add le_rfl hΦ)
      exact mul_le_mul (hCf y) hq (norm_nonneg _) hCf0
    · rw [indicator_of_notMem hyb, hfs y hyb, mul_zero, norm_zero]
  calc ∫ y in facePiece a i, ‖novKer k h hL y * f y‖
      ≤ ∫ y in facePiece a i, (ball (0 : R3) r).indicator F y :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hFi'.integrableOn
          ((ae_restrict_iff' (measurableSet_facePiece a i)).mpr (Eventually.of_forall hpt))
    _ ≤ ∫ y, (ball (0 : R3) r).indicator F y :=
        setIntegral_le_integral hFi' (Eventually.of_forall fun y =>
          indicator_nonneg (fun y _ => by positivity) y)
    _ = Cf * ((∫ y in ball (0 : R3) r, ‖faddeevKernelR h hL y‖) +
          (volume (ball (0 : R3) r)).toReal / (4 * Real.pi * a)) := by
        rw [integral_indicator measurableSet_ball, hF, integral_const_mul,
          integral_add hG.norm (integrableOn_const measure_ball_lt_top.ne), setIntegral_const,
          smul_eq_mul, Measure.real, div_eq_mul_inv]
    _ ≤ Cf * kerMass ζ c L r a := by
        refine mul_le_mul_of_nonneg_left ?_ hCf0
        unfold kerMass
        have h1 := integral_norm_faddeevKernelR_ball_le h hL hrL
        have h2 := norm_faddeevKernelTorus_le h hL
        have h3 := inv_kernelDelta_le h hL
        have hE := Real.exp_pos (‖ζ.im‖ * r)
        have := kernelZ_nonneg
        have h4 : ‖faddeevKernelTorus h hL‖ ≤ kernelDeltaInvBound ζ c L * kernelZ :=
          h2.trans (mul_le_mul_of_nonneg_right h3 kernelZ_nonneg)
        have h5 := mul_le_mul_of_nonneg_left h4 hE.le
        nlinarith

/-- `f y = 0` off `B(0, r)` when `tsupport f ⊆ B(0, r)`. -/
theorem eq_zero_of_tsupport_subset {f : R3 → ℂ} {r : ℝ} (hf : tsupport f ⊆ ball (0 : R3) r)
    (y : R3) (hy : y ∉ ball (0 : R3) r) : f y = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hy (hf h)

/-- **`faceDecayA` explicitly:** `faceDecayA ≤ (1 + 6|k|) Cχ kerMass` for any bound `Cχ` of
`|Δχ|` and `|∂_j χ|`. -/
theorem faceDecayA_le {k : ℝ} (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) {r a : ℝ}
    (hrL : r ≤ L / 2) (ha : 0 < a) (i : Fin 6) {χ : R3 → ℂ} (hχs : tsupport χ ⊆ ball 0 r)
    {Cχ : ℝ} (hΔ : ∀ y, ‖Δ χ y‖ ≤ Cχ) (hD : ∀ j y, ‖dirDeriv e3 j χ y‖ ≤ Cχ) :
    faceDecayA k a i (novKer k h hL) χ ≤ (1 + 6 * |k|) * Cχ * kerMass ζ c L r a := by
  have hC0 : 0 ≤ Cχ := (norm_nonneg _).trans (hΔ 0)
  have h0 := integral_facePiece_norm_novKer_mul_le (k := k) h hL hrL ha i hΔ
    (eq_zero_of_tsupport_subset ((tsupport_laplacian_subset χ).trans hχs))
  have hj : ∀ j : Fin 3, ∫ y in facePiece a i, ‖novKer k h hL y * dirDeriv e3 j χ y‖ ≤
      Cχ * kerMass ζ c L r a := fun j =>
    integral_facePiece_norm_novKer_mul_le (k := k) h hL hrL ha i (hD j)
      (eq_zero_of_tsupport_subset ((tsupport_dirDeriv_subset j χ).trans hχs))
  have hs : ∑ j : Fin 3, ∫ y in facePiece a i, ‖novKer k h hL y * dirDeriv e3 j χ y‖ ≤
      3 * (Cχ * kerMass ζ c L r a) := by
    refine (Finset.sum_le_sum fun j _ => hj j).trans (le_of_eq ?_)
    simp
  unfold faceDecayA
  have := abs_nonneg k
  nlinarith

/-- **`faceDecayB` explicitly:** `faceDecayB ≤ 24π Cχ kerMass`. -/
theorem faceDecayB_le {k : ℝ} (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) {r a : ℝ}
    (hrL : r ≤ L / 2) (ha : 0 < a) (i : Fin 6) {χ : R3 → ℂ} (hχs : tsupport χ ⊆ ball 0 r)
    {Cχ : ℝ} (hD : ∀ j y, ‖dirDeriv e3 j χ y‖ ≤ Cχ) :
    faceDecayB a i (novKer k h hL) χ ≤ 24 * Real.pi * Cχ * kerMass ζ c L r a := by
  have hj : ∀ j : Fin 3, ∫ y in facePiece a i, ‖novKer k h hL y * dirDeriv e3 j χ y‖ ≤
      Cχ * kerMass ζ c L r a := fun j =>
    integral_facePiece_norm_novKer_mul_le (k := k) h hL hrL ha i (hD j)
      (eq_zero_of_tsupport_subset ((tsupport_dirDeriv_subset j χ).trans hχs))
  have hs : ∑ j : Fin 3, ∫ y in facePiece a i, ‖novKer k h hL y * dirDeriv e3 j χ y‖ ≤
      3 * (Cχ * kerMass ζ c L r a) := by
    refine (Finset.sum_le_sum fun j _ => hj j).trans (le_of_eq ?_)
    simp
  unfold faceDecayB
  have := Real.pi_pos
  nlinarith

end Faces

/-! ### Section 3: the constants at `ζ₂(ξ₀, k, s)` as closed forms in `s` -/

section InS

/-- **The kernel mass at `ζ₂(s)`, in closed form:**
`e^{r(s + |ξ₀|/2)} (4L²/π² + 4(|ξ₀| + 2s + k)² L³/(π³ s) + L/(πs)) kernelZ + |B(0,r)|/(4πa)`. -/
def kerMassS (k : ℝ) (ξ₀ : R3) (L r a s : ℝ) : ℝ :=
  Real.exp (r * (s + ‖ξ₀‖ / 2)) * (4 * L ^ 2 / Real.pi ^ 2 +
      4 * (‖ξ₀‖ + 2 * s + k) ^ 2 * L ^ 3 / (Real.pi ^ 3 * s) + L / (Real.pi * s)) * kernelZ +
    (volume (ball (0 : R3) r)).toReal / (4 * Real.pi * a)

theorem kerMassS_nonneg {k : ℝ} (hk : 0 ≤ k) (ξ₀ : R3) {L r a s : ℝ} (hL : 0 < L) (ha : 0 < a)
    (hs : 0 < s) : 0 ≤ kerMassS k ξ₀ L r a s := by
  unfold kerMassS
  have := kernelZ_nonneg
  have := Real.pi_pos
  positivity

/-- **The kernel mass at `ζ₂(s)` is at most the closed form `kerMassS`.** -/
theorem kerMass_cgoVec2_le {k : ℝ} (hk : 0 ≤ k) (ξ₀ : R3) {L r a s : ℝ} (hL : 0 < L)
    (hr : 0 ≤ r) (hs : 0 < s) :
    kerMass (cgoVec2 ξ₀ k s) s L r a ≤ kerMassS k ξ₀ L r a s := by
  unfold kerMass kerMassS kernelDeltaInvBound
  have hπ := Real.pi_pos
  have hZ := kernelZ_nonneg
  have him : ‖(cgoVec2 ξ₀ k s).im‖ * r ≤ r * (s + ‖ξ₀‖ / 2) := by
    rw [norm_im_cgoVec2, mul_comm]
    exact mul_le_mul_of_nonneg_left (cgoBeta_le ξ₀ hs.le) hr
  have hre : ‖(cgoVec2 ξ₀ k s).re‖ ≤ ‖ξ₀‖ + 2 * s + k := by
    have := cgoSize_cgoVec2_le ξ₀ hk hs.le
    unfold cgoSize at this
    linarith [norm_nonneg (cgoVec2 ξ₀ k s).im]
  have hre2 : ‖(cgoVec2 ξ₀ k s).re‖ ^ 2 ≤ (‖ξ₀‖ + 2 * s + k) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hre 2
  gcongr

/-- **`faceMassBound` at `ζ₂(s)` in closed form**:
`6 Cχ kerMassS(s) ((1 + 6k) ∫B_d + 24π (2/d + k)/(2π) ∫B_{d/2})`, `d = a - 2R`. -/
def faceMassS (k : ℝ) (ξ₀ : R3) (L r a R Cχ s : ℝ) : ℝ :=
  6 * (Cχ * kerMassS k ξ₀ L r a s) * ((1 + 6 * |k|) *
      (∫ ξ : R2, helmholtzBoundRadial k (a - 2 * R) ‖ξ‖) +
    24 * Real.pi * ((2 / (a - 2 * R) + k) / (2 * Real.pi)) *
      (∫ ξ : R2, helmholtzBoundRadial k ((a - 2 * R) / 2) ‖ξ‖))

/-- The `Ξ`-free prefactor of `faceTailS`:
`6 Cχ kerMassS(s) ((1 + 6k) + 24π (2/d + k)/(2π)) ∫B_{d/4}`. -/
def faceTailPre (k : ℝ) (ξ₀ : R3) (L r a R Cχ s : ℝ) : ℝ :=
  6 * (Cχ * kerMassS k ξ₀ L r a s) *
    ((1 + 6 * |k|) + 24 * Real.pi * ((2 / (a - 2 * R) + k) / (2 * Real.pi))) *
    ∫ ξ : R2, helmholtzBoundRadial k ((a - 2 * R) / 4) ‖ξ‖

/-- **`faceTail(Ξ)` at `ζ₂(s)` in closed form**:
`6 e^{-πdΞ/4} Cχ kerMassS(s) ((1 + 6k) + 24π (2/d + k)/(2π)) ∫B_{d/4}`. -/
def faceTailS (k : ℝ) (ξ₀ : R3) (L r a R Cχ s Ξ : ℝ) : ℝ :=
  Real.exp (-(Real.pi * (a - 2 * R) * Ξ / 4)) * faceTailPre k ξ₀ L r a R Cχ s

theorem integral_helmholtzBoundRadial_nonneg (k x : ℝ) :
    0 ≤ ∫ ξ : R2, helmholtzBoundRadial k x ‖ξ‖ :=
  integral_nonneg fun _ => ExplicitResolventBound3D.helmholtzBoundRadial_nonneg _ _ _

/-- **HEADLINE (NS-5b), face mass:** `faceMassBound ≤ faceMassS(s)` at `ζ₂(ξ₀, k, s)`. -/
theorem faceMassBound_le_faceMassS {k : ℝ} (hk : 0 < k) (ξ₀ : R3) {s : ℝ} (hs : 0 < s)
    {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 ≤ r) (hrL : r ≤ L / 2) {χ : R3 → ℂ}
    (hχs : tsupport χ ⊆ ball 0 r) {Cχ : ℝ} (hΔ : ∀ y, ‖Δ χ y‖ ≤ Cχ)
    (hD : ∀ j y, ‖dirDeriv e3 j χ y‖ ≤ Cχ) {a R : ℝ} (hR : 0 ≤ R) (hRa : 2 * R < a) :
    faceMassBound k a R (admissible_cgoVec2 ξ₀ k hs) hL χ ≤ faceMassS k ξ₀ L r a R Cχ s := by
  have ha : 0 < a := by linarith
  have hd : 0 < a - 2 * R := by linarith
  have hC0 : 0 ≤ Cχ := (norm_nonneg _).trans (hΔ 0)
  have hK := kerMass_cgoVec2_le hk.le ξ₀ (a := a) hL hr hs
  have hK0 := kerMass_nonneg (cgoVec2 ξ₀ k s) hs hL r ha
  have I1 := integral_helmholtzBoundRadial_nonneg k (a - 2 * R)
  have I2 := integral_helmholtzBoundRadial_nonneg k ((a - 2 * R) / 2)
  have hcd : 0 ≤ (2 / (a - 2 * R) + k) / (2 * Real.pi) := by
    have := Real.pi_pos; positivity
  have hπ := Real.pi_pos
  unfold faceMassBound faceMassS
  rw [show (6 : ℝ) * (Cχ * kerMassS k ξ₀ L r a s) * ((1 + 6 * |k|) *
      (∫ ξ : R2, helmholtzBoundRadial k (a - 2 * R) ‖ξ‖) +
    24 * Real.pi * ((2 / (a - 2 * R) + k) / (2 * Real.pi)) *
      (∫ ξ : R2, helmholtzBoundRadial k ((a - 2 * R) / 2) ‖ξ‖)) =
      ∑ _i : Fin 6, ((1 + 6 * |k|) * Cχ * kerMassS k ξ₀ L r a s *
        (∫ ξ : R2, helmholtzBoundRadial k (a - 2 * R) ‖ξ‖) +
      24 * Real.pi * Cχ * kerMassS k ξ₀ L r a s * ((2 / (a - 2 * R) + k) / (2 * Real.pi)) *
        (∫ ξ : R2, helmholtzBoundRadial k ((a - 2 * R) / 2) ‖ξ‖)) by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring]
  refine Finset.sum_le_sum fun i _ => ?_
  have hA := (faceDecayA_le (k := k) (admissible_cgoVec2 ξ₀ k hs) hL hrL ha i hχs hΔ hD).trans
    (mul_le_mul_of_nonneg_left hK (by positivity))
  have hB := (faceDecayB_le (k := k) (admissible_cgoVec2 ξ₀ k hs) hL hrL ha i hχs hD).trans
    (mul_le_mul_of_nonneg_left hK (by positivity))
  gcongr

/-- **HEADLINE (NS-5b), face tail:** `faceTail(Ξ) ≤ faceTailS(s, Ξ)` at `ζ₂(ξ₀, k, s)`. -/
theorem faceTail_le_faceTailS {k : ℝ} (hk : 0 < k) (ξ₀ : R3) {s : ℝ} (hs : 0 < s)
    {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 ≤ r) (hrL : r ≤ L / 2) {χ : R3 → ℂ}
    (hχs : tsupport χ ⊆ ball 0 r) {Cχ : ℝ} (hΔ : ∀ y, ‖Δ χ y‖ ≤ Cχ)
    (hD : ∀ j y, ‖dirDeriv e3 j χ y‖ ≤ Cχ) {a R : ℝ} (hR : 0 ≤ R) (hRa : 2 * R < a) (Ξ : ℝ) :
    faceTail k a R (admissible_cgoVec2 ξ₀ k hs) hL χ Ξ ≤ faceTailS k ξ₀ L r a R Cχ s Ξ := by
  have ha : 0 < a := by linarith
  have hd : 0 < a - 2 * R := by linarith
  have hC0 : 0 ≤ Cχ := (norm_nonneg _).trans (hΔ 0)
  have hK := kerMass_cgoVec2_le hk.le ξ₀ (a := a) hL hr hs
  have hK0 := kerMass_nonneg (cgoVec2 ξ₀ k s) hs hL r ha
  have I3 := integral_helmholtzBoundRadial_nonneg k ((a - 2 * R) / 4)
  have hcd : 0 ≤ (2 / (a - 2 * R) + k) / (2 * Real.pi) := by
    have := Real.pi_pos; positivity
  have hπ := Real.pi_pos
  have hE := (Real.exp_pos (-(Real.pi * (a - 2 * R) * Ξ / 4))).le
  unfold faceTail faceTailS faceTailPre
  rw [show Real.exp (-(Real.pi * (a - 2 * R) * Ξ / 4)) * (6 * (Cχ * kerMassS k ξ₀ L r a s) *
    ((1 + 6 * |k|) + 24 * Real.pi * ((2 / (a - 2 * R) + k) / (2 * Real.pi))) *
    (∫ ξ : R2, helmholtzBoundRadial k ((a - 2 * R) / 4) ‖ξ‖)) =
      ∑ _i : Fin 6, Real.exp (-(Real.pi * (a - 2 * R) * Ξ / 4)) *
        ((1 + 6 * |k|) * Cχ * kerMassS k ξ₀ L r a s +
          24 * Real.pi * Cχ * kerMassS k ξ₀ L r a s * ((2 / (a - 2 * R) + k) / (2 * Real.pi))) *
        (∫ ξ : R2, helmholtzBoundRadial k ((a - 2 * R) / 4) ‖ξ‖) by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring]
  refine Finset.sum_le_sum fun i _ => ?_
  have hA := (faceDecayA_le (k := k) (admissible_cgoVec2 ξ₀ k hs) hL hrL ha i hχs hΔ hD).trans
    (mul_le_mul_of_nonneg_left hK (by positivity))
  have hB := (faceDecayB_le (k := k) (admissible_cgoVec2 ξ₀ k hs) hL hrL ha i hχs hD).trans
    (mul_le_mul_of_nonneg_left hK (by positivity))
  gcongr

end InS

end MathlibExt.Analysis.Scattering.NoisyFaceConstantsExplicit3D
