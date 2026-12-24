/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NoisyHEquationInverseBound3D
public import MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D

/-!
# From a perturbed `h`-equation solution to a Novikov residual (rung NS-3a)

`NoisyHEquationInverseBound3D` bounds the CGO datum `t_η` by the `L²(X)` residual `E` of an
approximate solution `V` of Novikov's equation `V = e^{iζ·} + Q_ζ(η U₀ V) + E`. Noisy data never
give such a `V` directly: they give an approximate solution `g` of the data `h`-equation
(`NovikovHEquation3D`), and only on a ball of face frequencies `|ξ| ≤ Ξ` (the noisy coefficients
exist only there). This file turns such a `g` into a field `V` and bounds its residual `E`.

## The truncated transfer

`truncTransfer … Ξ g = e^{iζ·} + Σᵢ ∫_{|ξ| ≤ Ξ} K_i(ξ) k² g i ξ e^{iμᵢ(ξ)·} dξ ∈ L²(X)` (the field
built in `hSol_unique`, with the face integrals cut at `Ξ`). Only the values of `g` on the ball
enter. `novikovDefect V = V - e^{iζ·} - Q_ζ(η U₀ V)` is its residual, so
`novikovResidual_novikovDefect`: `V` solves Novikov's equation with residual `novikovDefect V`.

## Main results

* `wavePair_truncTransfer`: every pairing of `V = truncTransfer g` is the truncated right side of
  the pairing equation: `wavePair μ' V = cwPair μ' ζ + Σᵢ ∫_{|ξ|≤Ξ} K_i cwPair μ' μᵢ k² g i`. In
  particular (`hSol_truncTransfer`) `hSol V = A₀ + Σᵢ ∫_{|ξ|≤Ξ} K_i B k² g`: the true rows,
  truncated.
* `inner_novikovDefect_truncTransfer` (**residual identity**): for every `u ∈ L²(X)`,
  `⟨u, E⟩ = Σᵢ ∫_{|ξ|≤Ξ} K_i ⟨u, e^{iμᵢ}⟩ k² g i - Σᵢ ∫ K_i ⟨u, e^{iμᵢ}⟩ k² hSol(V) i`.
* `norm_novikovDefect_truncTransfer_le` (**residual bound**): if `|g| ≤ G` and
  `|g - hSol(V)| ≤ D` a.e. on the ball, and `Ξ ≥ k/π`, then
  `‖E‖ ≤ k² |X|^{1/2} (D · faceMass + ‖P‖ |X|^{1/2} ‖U₀ V‖ · faceTail Ξ)` with
  `faceMass = Σᵢ ∫ |K_i| e^{2R t}` (`η`-free) and the explicit face tail
  `faceTail Ξ = Σᵢ e^{-π(a-2R)Ξ/4} (Aᵢ + Bᵢ (2/(a-2R) + k)/2π) ∫ B_{(a-2R)/4}` of NS-2
  (`tendsto_faceTail`: `→ 0` as `Ξ → ∞`).
* `TruncHEquation`: the `h`-equation on the ball with arbitrary (noisy) coefficients `Ã₀, B̃` and
  residual `r`. `hSol_truncTransfer_sub_of_truncHEquation`: on the ball,
  `hSol(V) - g = (A₀ - Ã₀) + Σᵢ ∫_{|ξ|≤Ξ} K_i (B - B̃) k² g - r`, and
  `norm_hSol_truncTransfer_sub_le`: `|hSol(V) - g| ≤ εA + εB k² G faceMass + εr` when the
  coefficient errors are `≤ εA, εB` and `|r| ≤ εr` on the ball.
* `norm_cgoTransform_sub_le_of_truncHEquation` (**headline**): at `ζ = ζ₂(ξ₀, k, s)` above the
  threshold, the value read off a perturbed truncated solution `g`,
  `k² (cwPair (-ζ₁) ζ₂ + Σᵢ ∫_{|ξ|≤Ξ} K_i cwPair (-ζ₁) μᵢ k² g i)`, is within
  `k² ‖η‖ |X|^{1/2} e^{R‖Im ζ₁‖} invConst · k² |X|^{1/2} ((εA + εB k² G faceMass + εr) faceMass
  + ‖P‖ |X|^{1/2} ‖U₀ V‖ faceTail Ξ)` of `t_η(ξ₀, k, s)`.

## Scope

The tail term carries `‖U₀ V‖ ≤ ‖U₀‖ ‖V‖`, i.e. the resolvent constant `Λ` (explicit in
`ExplicitResolventBound3D`); it is multiplied by `faceTail Ξ`, which decays like `e^{-π(a-2R)Ξ/4}`.
The noisy coefficient errors `εA, εB` and the cut `Ξ(δ)` are NS-2; the assembled regularised map
with an explicit `ω(δ)` is NS-4.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D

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
open MathlibExt.Analysis.Scattering.NoisyFacePairBounds3D
open MathlibExt.Analysis.Scattering.NoisyHEquationInverseBound3D

variable {X : Set R3}

/-! ### Section 1: face constants -/

section Constants

variable {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}

/-- `faceMass = Σᵢ ∫ |K_i(ξ)| e^{2R t(ξ)} dξ`, `t(ξ) = √(4π²|ξ|² - k²)`. It depends on
`ζ, k, L, a, χ, R` only, never on `η` or the data. -/
def faceMass (k a R : ℝ) (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (χ : R3 → ℂ) : ℝ :=
  ∑ i : Fin 6, ∫ ξ : R2, ‖faceK k a i h hL χ ξ‖ *
    Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))

/-- The explicit face tail beyond `|ξ| = Ξ` (NS-2 decay constants, `d = a - 2R`). -/
def faceTail (k a R : ℝ) (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (χ : R3 → ℂ)
    (Ξ : ℝ) : ℝ :=
  ∑ i : Fin 6, Real.exp (-(Real.pi * (a - 2 * R) * Ξ / 4)) *
    (faceDecayA k a i (novKer k h hL) χ + faceDecayB a i (novKer k h hL) χ *
      ((2 / (a - 2 * R) + k) / (2 * Real.pi))) *
    ∫ ξ : R2, helmholtzBoundRadial k ((a - 2 * R) / 4) ‖ξ‖

theorem faceMass_nonneg (k a R : ℝ) (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L)
    (χ : R3 → ℂ) : 0 ≤ faceMass k a R h hL χ :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
    mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

theorem faceTail_nonneg {k a R : ℝ} (hk : 0 ≤ k) (hRa : 2 * R < a)
    (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (χ : R3 → ℂ) (Ξ : ℝ) :
    0 ≤ faceTail k a R h hL χ Ξ := by
  refine Finset.sum_nonneg fun i _ => ?_
  have hd : 0 < a - 2 * R := by linarith
  have h1 := faceDecayA_nonneg k a i (novKer k h hL) χ
  have h2 := faceDecayB_nonneg a i (novKer k h hL) χ
  have h3 : 0 ≤ ∫ ξ : R2, helmholtzBoundRadial k ((a - 2 * R) / 4) ‖ξ‖ :=
    integral_nonneg fun _ => helmholtzBoundRadial_nonneg _ _ _
  have h4 := Real.exp_pos (-(Real.pi * (a - 2 * R) * Ξ / 4))
  have h5 : 0 ≤ (2 / (a - 2 * R) + k) / (2 * Real.pi) := by positivity
  positivity

/-- The face tail tends to `0` as the cut `Ξ → ∞`. -/
theorem tendsto_faceTail {k a R : ℝ} (hRa : 2 * R < a) (h : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) (χ : R3 → ℂ) :
    Tendsto (fun Ξ => faceTail k a R h hL χ Ξ) atTop (𝓝 0) := by
  have hd : 0 < a - 2 * R := by linarith
  have := tendsto_finsetSum (Finset.univ : Finset (Fin 6)) fun i _ =>
    tendsto_faceTailBound 1 (a - 2 * R)
      ((faceDecayA k a i (novKer k h hL) χ + faceDecayB a i (novKer k h hL) χ *
        ((2 / (a - 2 * R) + k) / (2 * Real.pi))) *
        ∫ ξ : R2, helmholtzBoundRadial k ((a - 2 * R) / 4) ‖ξ‖) hd
  simp only [one_mul, Finset.sum_const_zero] at this
  refine this.congr fun Ξ => ?_
  simp only [faceTail, mul_assoc]

end Constants

/-! ### Section 2: the truncated transfer -/

section Transfer

variable {R : ℝ} {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}

/-- The face integrand of the truncated transfer:
`1_{|ξ|≤Ξ} K_i(ξ) k² g i ξ e^{iμᵢ(ξ)·} ∈ L²(X)`. -/
def truncIntegrand (k a : ℝ) (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (χ : R3 → ℂ)
    (hX : MeasurableSet X) (hXsub : X ⊆ closedBall (0 : R3) R) (Ξ : ℝ) (g : Fin 6 → R2 → ℂ)
    (i : Fin 6) : R2 → L2X X :=
  (closedBall (0 : R2) Ξ).indicator fun ξ =>
    (faceK k a i h hL χ ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ)) •
      cgoPlaneWaveL2 (faceVec k (faceIso i) ξ) hX hXsub

/-- **The truncated transfer** `W_Ξ(g) = e^{iζ·} + Σᵢ ∫_{|ξ|≤Ξ} K_i k² g i e^{iμᵢ·} ∈ L²(X)`. -/
def truncTransfer (k a : ℝ) (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (χ : R3 → ℂ)
    (hX : MeasurableSet X) (hXsub : X ⊆ closedBall (0 : R3) R) (Ξ : ℝ) (g : Fin 6 → R2 → ℂ) :
    L2X X :=
  cgoPlaneWaveL2 ζ hX hXsub + ∑ i : Fin 6, ∫ ξ : R2, truncIntegrand k a h hL χ hX hXsub Ξ g i ξ

/-- `|K_i| F` is integrable on `s` when `|F| ≤ C e^{2R t}` a.e. on `s`. -/
theorem integrableOn_faceK_mul {k : ℝ} (hk : 0 < k) (h : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r)
    {a : ℝ} (hR : 0 ≤ R) (hRa : 2 * R < a) (i : Fin 6) {s : Set R2} {F : R2 → ℂ}
    (hFm : AEStronglyMeasurable F ((volume : Measure R2).restrict s)) {C : ℝ}
    (hF : ∀ᵐ ξ ∂((volume : Measure R2).restrict s),
      ‖F ξ‖ ≤ C * Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) :
    IntegrableOn (fun ξ => faceK k a i h hL χ ξ * F ξ) s := by
  have hK := faceK_integrable hk h hL hr hrL hχ hχc hχs hR hRa i
  refine (((hK.2.integrableOn (s := s)).mul_const |C|)).mono'
    (hK.1.restrict.mul hFm) ?_
  filter_upwards [hF] with ξ hξ
  rw [norm_mul]
  have hE := (Real.exp_pos (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))).le
  have hC : ‖F ξ‖ ≤ |C| * Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) :=
    hξ.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hE)
  calc ‖faceK k a i h hL χ ξ‖ * ‖F ξ‖
      ≤ ‖faceK k a i h hL χ ξ‖ *
          (|C| * Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) :=
        mul_le_mul_of_nonneg_left hC (norm_nonneg _)
    _ = _ := by ring

/-- `e^{R t} ≤ e^{2R t}` and `1 ≤ e^{2R t}` (`R ≥ 0`, `t ≥ 0`). -/
theorem exp_le_exp_two (hR : 0 ≤ R) (k : ℝ) (ξ : R2) :
    Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) ≤
        Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) ∧
      1 ≤ Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) := by
  have ht := Real.sqrt_nonneg (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)
  have h0 : 0 ≤ R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2) := mul_nonneg hR ht
  refine ⟨Real.exp_le_exp.mpr (by nlinarith), Real.one_le_exp (by nlinarith)⟩

/-- The truncated face integrands are Bochner integrable when `g` is measurable and bounded on
the ball. -/
theorem integrable_truncIntegrand {k : ℝ} (hk : 0 < k) (h : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r)
    {a : ℝ} (hRa : 2 * R < a) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (Ξ : ℝ) {g : Fin 6 → R2 → ℂ}
    (hgm : ∀ i, AEStronglyMeasurable (g i) volume) {G : ℝ}
    (hgG : ∀ i, ∀ᵐ ξ : R2, ξ ∈ closedBall (0 : R2) Ξ → ‖g i ξ‖ ≤ G) (i : Fin 6) :
    Integrable (truncIntegrand k a h hL χ hX hXsub Ξ g i) := by
  have hK := faceK_integrable hk h hL hr hrL hχ hχc hχs hR.le hRa i
  refine (integrable_indicator_iff measurableSet_closedBall).mpr ?_
  have hmeas : AEStronglyMeasurable (fun ξ => (faceK k a i h hL χ ξ * (((k ^ 2 : ℝ) : ℂ) *
      g i ξ)) • cgoPlaneWaveL2 (faceVec k (faceIso i) ξ) hX hXsub) volume :=
    (hK.1.mul (aestronglyMeasurable_const.mul (hgm i))).smul
      (continuous_cgoPlaneWaveL2_comp hX hXsub
        (continuous_faceVec_wave k (faceIso i))).aestronglyMeasurable
  refine (((hK.2.integrableOn (s := closedBall (0 : R2) Ξ)).mul_const
    (k ^ 2 * |G| * sqrtVol X))).mono' hmeas.restrict ?_
  filter_upwards [ae_restrict_of_ae (hgG i), ae_restrict_mem measurableSet_closedBall]
    with ξ hξ hmem
  have h1 := norm_cgoPlaneWaveL2_faceVec_le hX hXsub k (faceIso i) ξ
  have h2 := exp_le_exp_two hR.le k ξ
  have hk2 : ‖(((k ^ 2 : ℝ) : ℂ))‖ = k ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hG : ‖g i ξ‖ ≤ |G| := (hξ hmem).trans (le_abs_self G)
  rw [norm_smul, norm_mul, norm_mul, hk2]
  have := norm_nonneg (faceK k a i h hL χ ξ)
  have := sqrtVol_nonneg X
  have := norm_nonneg (g i ξ)
  have hE0 := (Real.exp_pos (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))).le
  calc ‖faceK k a i h hL χ ξ‖ * (k ^ 2 * ‖g i ξ‖) *
        ‖cgoPlaneWaveL2 (faceVec k (faceIso i) ξ) hX hXsub‖
      ≤ ‖faceK k a i h hL χ ξ‖ * (k ^ 2 * |G|) *
          (sqrtVol X * Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) := by
        gcongr
        exact h1.trans (mul_le_mul_of_nonneg_left h2.1 (sqrtVol_nonneg X))
    _ = _ := by ring

/-- **Pairings of the truncated transfer:**
`wavePair μ' W_Ξ(g) = cwPair μ' ζ + Σᵢ ∫_{|ξ|≤Ξ} K_i cwPair μ' μᵢ k² g i`. -/
theorem wavePair_truncTransfer {k : ℝ} (hk : 0 < k) (h : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r)
    {a : ℝ} (hRa : 2 * R < a) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (Ξ : ℝ) {g : Fin 6 → R2 → ℂ} (hgm : ∀ i, AEStronglyMeasurable (g i) volume) {G : ℝ}
    (hgG : ∀ i, ∀ᵐ ξ : R2, ξ ∈ closedBall (0 : R2) Ξ → ‖g i ξ‖ ≤ G) (μ' : ComplexVec3) :
    wavePair k hX hR hXsub η μ' (truncTransfer k a h hL χ hX hXsub Ξ g) =
      cwPair k hX hR hXsub η μ' ζ + ∑ i : Fin 6, ∫ ξ in closedBall (0 : R2) Ξ,
        faceK k a i h hL χ ξ * (cwPair k hX hR hXsub η μ' (faceVec k (faceIso i) ξ) *
          (((k ^ 2 : ℝ) : ℂ) * g i ξ)) := by
  rw [wavePair_eq_pairFun hX hR hXsub η hunit, truncTransfer, map_add, map_sum, cwPair,
    wavePair_eq_pairFun hX hR hXsub η hunit]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ContinuousLinearMap.integral_comp_comm _ (integrable_truncIntegrand hk h hL hr hrL hχ hχc
    hχs hRa hX hR hXsub Ξ hgm hgG i), ← integral_indicator measurableSet_closedBall]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  by_cases hξ : ξ ∈ closedBall (0 : R2) Ξ
  · simp only [truncIntegrand, indicator_of_mem hξ, map_smul, smul_eq_mul, cwPair,
      wavePair_eq_pairFun hX hR hXsub η hunit]
    ring
  · simp only [truncIntegrand, indicator_of_notMem hξ, map_zero]

/-- **The true rows, truncated:** `hSol(W_Ξ g) = A₀ + Σᵢ ∫_{|ξ|≤Ξ} K_i B k² g`. -/
theorem hSol_truncTransfer {k : ℝ} (hk : 0 < k) (h : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r)
    {a : ℝ} (hRa : 2 * R < a) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (Ξ : ℝ) {g : Fin 6 → R2 → ℂ} (hgm : ∀ i, AEStronglyMeasurable (g i) volume) {G : ℝ}
    (hgG : ∀ i, ∀ᵐ ξ : R2, ξ ∈ closedBall (0 : R2) Ξ → ‖g i ξ‖ ≤ G) (j : Fin 6) (ξ' : R2) :
    hSol k hX hR hXsub η (truncTransfer k a h hL χ hX hXsub Ξ g) j ξ' =
      pairA₀ k hX hR hXsub η ζ j ξ' + ∑ i : Fin 6, ∫ ξ in closedBall (0 : R2) Ξ,
        faceK k a i h hL χ ξ * (pairB k hX hR hXsub η j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ)) := by
  rw [hSol, wavePair_truncTransfer hk h hL hr hrL hχ hχc hχs hRa hX hR hXsub η hunit Ξ hgm hgG]
  rfl

end Transfer

/-! ### Section 3: the residual identity and the residual bound -/

section Residual

variable {R : ℝ} {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}

/-- **The Novikov defect** of a field: `V - e^{iζ·} - Q_ζ(η U₀ V) ∈ L²(X)`. -/
def novikovDefect (k : ℝ) (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (η : LInfR3 X) (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L)
    (V : L2X X) : L2X X :=
  V - cgoPlaneWaveL2 ζ hX hXsub -
    novikovQL2 k hX hR hXsub η h hL (by linarith) (memLp_physTotal k hX hR hXsub η V)

/-- Every field solves Novikov's equation with residual its defect. -/
theorem novikovResidual_novikovDefect (k : ℝ) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (h : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) (hRL : 4 * R < L) (V : L2X X) :
    NovikovResidual k hX hR hXsub η ζ b h hL V (novikovDefect k hX hR hXsub η h hL hRL V) := by
  have hRL2 : 2 * R < L := by linarith
  filter_upwards [Lp.coeFn_sub (V - cgoPlaneWaveL2 ζ hX hXsub)
      (novikovQL2 k hX hR hXsub η h hL hRL2 (memLp_physTotal k hX hR hXsub η V)),
    Lp.coeFn_sub V (cgoPlaneWaveL2 ζ hX hXsub),
    novikovQL2_ae k hX hR hXsub η h hL hRL2 (memLp_physTotal k hX hR hXsub η V),
    cgoPlaneWaveL2_ae ζ hX hXsub] with x h1 h2 h3 h4
  rw [novikovDefect, h1, Pi.sub_apply, h2, Pi.sub_apply, h3, h4]
  ring

/-- The face term `K_i(ξ) ⟨u, e^{iμᵢ(ξ)·}⟩ k² f i ξ` of the residual identity. -/
def faceTerm (k a : ℝ) (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (χ : R3 → ℂ)
    (hX : MeasurableSet X) (hXsub : X ⊆ closedBall (0 : R3) R) (u : L2X X)
    (f : Fin 6 → R2 → ℂ) (i : Fin 6) (ξ : R2) : ℂ :=
  faceK k a i h hL χ ξ * (inner ℂ u (cgoPlaneWaveL2 (faceVec k (faceIso i) ξ) hX hXsub) *
    (((k ^ 2 : ℝ) : ℂ) * f i ξ))

theorem inner_cgoPlaneWaveL2_faceVec {k : ℝ} (hX : MeasurableSet X)
    (hXsub : X ⊆ closedBall (0 : R3) R) (u : L2X X) (σ : R3 ≃ₗᵢ[ℝ] R3) (ξ : R2) :
    inner ℂ u (cgoPlaneWaveL2 (faceVec k σ ξ) hX hXsub) =
      ∫ x in X, conj (u x) * faceWave k σ ξ x := by
  rw [inner_L2X_eq]
  refine integral_congr_ae ?_
  filter_upwards [cgoPlaneWaveL2_ae (faceVec k σ ξ) hX hXsub] with x hx
  rw [hx, cgoPlaneWave_faceVec]

theorem norm_faceTerm_le {k : ℝ} (hX : MeasurableSet X) (hXsub : X ⊆ closedBall (0 : R3) R)
    (a : ℝ) (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (χ : R3 → ℂ) (u : L2X X)
    (f : Fin 6 → R2 → ℂ) (i : Fin 6) (ξ : R2) :
    ‖faceTerm k a h hL χ hX hXsub u f i ξ‖ ≤ ‖faceK k a i h hL χ ξ‖ *
      ((‖u‖ * (sqrtVol X * Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)))) *
        (k ^ 2 * ‖f i ξ‖)) := by
  have hk2 : ‖(((k ^ 2 : ℝ) : ℂ))‖ = k ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [faceTerm, norm_mul, norm_mul, norm_mul, hk2]
  gcongr
  exact (norm_inner_le_norm (𝕜 := ℂ) u _).trans (mul_le_mul_of_nonneg_left
    (norm_cgoPlaneWaveL2_faceVec_le hX hXsub k (faceIso i) ξ) (norm_nonneg u))

theorem aestronglyMeasurable_faceTerm {k : ℝ} (hk : 0 < k) (h : FaddeevAdmissible ζ b c)
    {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r)
    {a : ℝ} (hR : 0 ≤ R) (hRa : 2 * R < a) (hX : MeasurableSet X)
    (hXsub : X ⊆ closedBall (0 : R3) R) (u : L2X X) {f : Fin 6 → R2 → ℂ} (i : Fin 6)
    (hf : AEStronglyMeasurable (f i) volume) :
    AEStronglyMeasurable (faceTerm k a h hL χ hX hXsub u f i) volume := by
  have hK := faceK_integrable hk h hL hr hrL hχ hχc hχs hR hRa i
  have hc : Continuous fun ξ : R2 =>
      inner ℂ u (cgoPlaneWaveL2 (faceVec k (faceIso i) ξ) hX hXsub) :=
    continuous_const.inner (continuous_cgoPlaneWaveL2_comp hX hXsub
      (continuous_faceVec_wave k (faceIso i)))
  exact hK.1.mul (hc.aestronglyMeasurable.mul (aestronglyMeasurable_const.mul hf))

/-- `|hSol V i ξ| ≤ ‖P‖ |X|^{1/2} ‖U₀ V‖ e^{R t(ξ)}`. -/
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

/-- **RESIDUAL IDENTITY.** For `V = W_Ξ(g)` and every `u ∈ L²(X)`:
`⟨u, V - e^{iζ·} - Q_ζ(η U₀ V)⟩ = Σᵢ ∫_{|ξ|≤Ξ} K_i ⟨u, e^{iμᵢ}⟩ k² g i
  - Σᵢ ∫ K_i ⟨u, e^{iμᵢ}⟩ k² hSol(V) i`. -/
theorem inner_novikovDefect_truncTransfer {k : ℝ} (hk : 0 < k) (hζ : cdot ζ ζ = (k : ℂ) ^ 2)
    (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r)
    (hrL : r < L / 2) {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (Ξ : ℝ) {g : Fin 6 → R2 → ℂ} (hgm : ∀ i, AEStronglyMeasurable (g i) volume) {G : ℝ}
    (hgG : ∀ i, ∀ᵐ ξ : R2, ξ ∈ closedBall (0 : R2) Ξ → ‖g i ξ‖ ≤ G) (u : L2X X) :
    inner ℂ u (novikovDefect k hX hR hXsub η h hL hRL (truncTransfer k a h hL χ hX hXsub Ξ g)) =
      ∑ i : Fin 6, (∫ ξ in closedBall (0 : R2) Ξ, faceTerm k a h hL χ hX hXsub u g i ξ) -
      ∑ i : Fin 6, ∫ ξ : R2, faceTerm k a h hL χ hX hXsub u
        (hSol k hX hR hXsub η (truncTransfer k a h hL χ hX hXsub Ξ g)) i ξ := by
  have hRL2 : 2 * R < L := by linarith
  set V := truncTransfer k a h hL χ hX hXsub Ξ g with hVdef
  set Q := novikovQL2 k hX hR hXsub η h hL hRL2 (memLp_physTotal k hX hR hXsub η V)
  have hVe : V - cgoPlaneWaveL2 ζ hX hXsub =
      ∑ i : Fin 6, ∫ ξ : R2, truncIntegrand k a h hL χ hX hXsub Ξ g i ξ := by
    rw [hVdef, truncTransfer]
    abel
  have hD : novikovDefect k hX hR hXsub η h hL hRL V =
      (∑ i : Fin 6, ∫ ξ : R2, truncIntegrand k a h hL χ hX hXsub Ξ g i ξ) - Q := by
    rw [novikovDefect, hVe]
  rw [hD, inner_sub_right, inner_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_inner (integrable_truncIntegrand hk h hL hr hrL hχ hχc hχs hRa hX hR hXsub Ξ
      hgm hgG i) u, ← integral_indicator measurableSet_closedBall]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    by_cases hξ : ξ ∈ closedBall (0 : R2) Ξ
    · simp only [truncIntegrand, indicator_of_mem hξ, inner_smul_right, faceTerm]
      ring
    · simp only [truncIntegrand, indicator_of_notMem hξ, inner_zero_right]
  · rw [inner_L2X_eq u Q,
      integral_congr_ae ((novikovQL2_ae k hX hR hXsub η h hL hRL2
        (memLp_physTotal k hX hR hXsub η V)).mono fun x hx =>
          congrArg (fun z => conj (u x) * z) hx),
      integral_conj_mul_novikovQ_eq hk hζ h hL hRL hr hrL hχ hχc hχs hχa hRa hX hR hXsub η
        (memLp_physTotal k hX hR hXsub η V) u]
    refine Finset.sum_congr rfl fun i _ =>
      integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [faceTerm]
    rw [integral_faceWave_neg_mul hX hR hXsub η, ← hSol,
      ← inner_cgoPlaneWaveL2_faceVec hX hXsub u]

/-- The pairing factor of the tail face term:
`|⟨u, e^{iμᵢ}⟩ k² hSol V i ξ| ≤ ‖u‖ |X|^{1/2} k² ‖P‖ |X|^{1/2} ‖U₀ V‖ e^{2R t(ξ)}`. -/
theorem norm_inner_mul_hSol_le {k : ℝ} (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (u V : L2X X) (i : Fin 6) (ξ : R2) :
    ‖inner ℂ u (cgoPlaneWaveL2 (faceVec k (faceIso i) ξ) hX hXsub) *
        (((k ^ 2 : ℝ) : ℂ) * hSol k hX hR hXsub η V i ξ)‖ ≤
      (‖u‖ * sqrtVol X * (k ^ 2 * (‖pairCLM η‖ * sqrtVol X *
        ‖physTotalCLM k hX hR hXsub η hunit V‖))) *
        Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) := by
  have hk2 : ‖(((k ^ 2 : ℝ) : ℂ))‖ = k ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 := norm_hSol_le hX hR hXsub η hunit V i ξ
  have h2 := (norm_inner_le_norm (𝕜 := ℂ) u _).trans (mul_le_mul_of_nonneg_left
    (norm_cgoPlaneWaveL2_faceVec_le hX hXsub k (faceIso i) ξ) (norm_nonneg u))
  obtain ⟨e, he⟩ : ∃ e, e = Real.exp (R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) :=
    ⟨_, rfl⟩
  have he2 : Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) = e * e := by
    rw [he, ← Real.exp_add]; ring_nf
  rw [← he] at h1 h2
  rw [he2, norm_mul, norm_mul, hk2]
  have he0 : 0 ≤ e := he ▸ (Real.exp_pos _).le
  have := sqrtVol_nonneg X
  have := norm_nonneg (pairCLM η)
  have := norm_nonneg (physTotalCLM k hX hR hXsub η hunit V)
  have := norm_nonneg u
  calc ‖inner ℂ u (cgoPlaneWaveL2 (faceVec k (faceIso i) ξ) hX hXsub)‖ *
        (k ^ 2 * ‖hSol k hX hR hXsub η V i ξ‖)
      ≤ (‖u‖ * (sqrtVol X * e)) * (k ^ 2 * (‖pairCLM η‖ * sqrtVol X *
          ‖physTotalCLM k hX hR hXsub η hunit V‖ * e)) := by gcongr
    _ = _ := by ring

/-- The pairing factor of the ball face term: `|⟨u, e^{iμᵢ}⟩ k² f| ≤ ‖u‖ |X|^{1/2} k² F e^{2Rt}`
when `|f| ≤ F`. -/
theorem norm_inner_mul_le {k : ℝ} (hX : MeasurableSet X) (hR : 0 ≤ R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (u : L2X X) (i : Fin 6) (ξ : R2) {z : ℂ} {F : ℝ}
    (hz : ‖z‖ ≤ F) :
    ‖inner ℂ u (cgoPlaneWaveL2 (faceVec k (faceIso i) ξ) hX hXsub) * (((k ^ 2 : ℝ) : ℂ) * z)‖ ≤
      (‖u‖ * sqrtVol X * (k ^ 2 * F)) *
        Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) := by
  have hk2 : ‖(((k ^ 2 : ℝ) : ℂ))‖ = k ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h2 := (norm_inner_le_norm (𝕜 := ℂ) u _).trans (mul_le_mul_of_nonneg_left
    (norm_cgoPlaneWaveL2_faceVec_le hX hXsub k (faceIso i) ξ) (norm_nonneg u))
  have h3 := exp_le_exp_two hR k ξ
  rw [norm_mul, norm_mul, hk2]
  have := sqrtVol_nonneg X
  have := norm_nonneg u
  have hF : 0 ≤ F := (norm_nonneg z).trans hz
  calc ‖inner ℂ u (cgoPlaneWaveL2 (faceVec k (faceIso i) ξ) hX hXsub)‖ * (k ^ 2 * ‖z‖)
      ≤ (‖u‖ * (sqrtVol X *
          Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)))) * (k ^ 2 * F) := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3.1
          (sqrtVol_nonneg X)) (norm_nonneg u))
    _ = _ := by ring

/-- The face terms of `hSol V` are integrable over all of `ℝ²`. -/
theorem integrable_faceTerm_hSol {k : ℝ} (hk : 0 < k) (h : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r)
    {a : ℝ} (hRa : 2 * R < a) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (u V : L2X X) (i : Fin 6) :
    Integrable (faceTerm k a h hL χ hX hXsub u (hSol k hX hR hXsub η V) i) := by
  have hgr := growthClass_hSol hX hR hXsub η hunit V
  have := integrableOn_faceK_mul hk h hL hr hrL hχ hχc hχs hR.le hRa i (s := univ)
    (F := fun ξ => inner ℂ u (cgoPlaneWaveL2 (faceVec k (faceIso i) ξ) hX hXsub) *
      (((k ^ 2 : ℝ) : ℂ) * hSol k hX hR hXsub η V i ξ))
    (((continuous_const (y := u)).inner (𝕜 := ℂ) (continuous_cgoPlaneWaveL2_comp hX hXsub
      (continuous_faceVec_wave k (faceIso i)))).aestronglyMeasurable.mul
        (aestronglyMeasurable_const.mul (hgr.1 i))).restrict
    (Eventually.of_forall fun ξ => norm_inner_mul_hSol_le hX hR hXsub η hunit u V i ξ)
  exact integrableOn_univ.mp this

/-- The face terms of a `g` bounded on the ball are integrable on the ball. -/
theorem integrableOn_faceTerm {k : ℝ} (hk : 0 < k) (h : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r)
    {a : ℝ} (hRa : 2 * R < a) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (u : L2X X) (Ξ : ℝ) {g : Fin 6 → R2 → ℂ}
    (hgm : ∀ i, AEStronglyMeasurable (g i) volume) {G : ℝ}
    (hgG : ∀ i, ∀ᵐ ξ : R2, ξ ∈ closedBall (0 : R2) Ξ → ‖g i ξ‖ ≤ G) (i : Fin 6) :
    IntegrableOn (faceTerm k a h hL χ hX hXsub u g i) (closedBall (0 : R2) Ξ) := by
  refine integrableOn_faceK_mul hk h hL hr hrL hχ hχc hχs hR.le hRa i
    (F := fun ξ => inner ℂ u (cgoPlaneWaveL2 (faceVec k (faceIso i) ξ) hX hXsub) *
      (((k ^ 2 : ℝ) : ℂ) * g i ξ)) (C := ‖u‖ * sqrtVol X * (k ^ 2 * |G|))
    (((continuous_const (y := u)).inner (𝕜 := ℂ) (continuous_cgoPlaneWaveL2_comp hX hXsub
      (continuous_faceVec_wave k (faceIso i)))).aestronglyMeasurable.mul
        (aestronglyMeasurable_const.mul (hgm i))).restrict ?_
  filter_upwards [ae_restrict_of_ae (hgG i), ae_restrict_mem measurableSet_closedBall]
    with ξ hξ hmem
  exact norm_inner_mul_le hX hR.le hXsub u i ξ ((hξ hmem).trans (le_abs_self G))

/-- **Ball term.** If `|f| ≤ D` a.e. on the ball, then
`|∫_{|ξ|≤Ξ} K_i ⟨u, e^{iμᵢ}⟩ k² f i| ≤ (∫ |K_i| e^{2Rt}) ‖u‖ |X|^{1/2} k² D`. -/
theorem norm_setIntegral_faceTerm_le {k : ℝ} (hk : 0 < k) (h : FaddeevAdmissible ζ b c)
    {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r)
    {a : ℝ} (hRa : 2 * R < a) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (u : L2X X) (Ξ : ℝ) {f : Fin 6 → R2 → ℂ} {D : ℝ}
    (hD0 : 0 ≤ D) (i : Fin 6) (hD : ∀ᵐ ξ : R2, ξ ∈ closedBall (0 : R2) Ξ → ‖f i ξ‖ ≤ D) :
    ‖∫ ξ in closedBall (0 : R2) Ξ, faceTerm k a h hL χ hX hXsub u f i ξ‖ ≤
      (∫ ξ : R2, ‖faceK k a i h hL χ ξ‖ *
        Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) *
        (‖u‖ * sqrtVol X * (k ^ 2 * D)) := by
  have hK := faceK_integrable hk h hL hr hrL hχ hχc hχs hR.le hRa i
  have hC : 0 ≤ ‖u‖ * sqrtVol X * (k ^ 2 * D) := by
    have := sqrtVol_nonneg X
    have := norm_nonneg u
    positivity
  refine (norm_integral_le_of_norm_le ((hK.2.integrableOn
    (s := closedBall (0 : R2) Ξ)).mul_const (‖u‖ * sqrtVol X * (k ^ 2 * D))) ?_).trans ?_
  · filter_upwards [ae_restrict_of_ae hD, ae_restrict_mem measurableSet_closedBall]
      with ξ hξ hmem
    rw [faceTerm, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((norm_inner_mul_le hX hR.le hXsub u i ξ (hξ hmem)).trans (le_of_eq (by ring)))
      (norm_nonneg _)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (setIntegral_le_integral hK.2
      (Eventually.of_forall fun ξ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)) hC

/-- **Tail term (NS-2 decay).** For `Ξ ≥ k/π`,
`|∫ K_i ⟨u, e^{iμᵢ}⟩ k² hSol V i - ∫_{|ξ|≤Ξ} (same)| ≤ ‖u‖ |X|^{1/2} k² ‖P‖ |X|^{1/2} ‖U₀ V‖ ·`
(the `i`-th summand of `faceTail Ξ`). -/
theorem norm_faceTerm_tail_le {k : ℝ} (hk : 0 < k) (h : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r)
    {a : ℝ} (hRa : 2 * R < a) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (u V : L2X X) (i : Fin 6) {Ξ : ℝ} (hΞ : k / Real.pi ≤ Ξ) :
    ‖(∫ ξ : R2, faceTerm k a h hL χ hX hXsub u (hSol k hX hR hXsub η V) i ξ) -
      ∫ ξ in closedBall (0 : R2) Ξ, faceTerm k a h hL χ hX hXsub u (hSol k hX hR hXsub η V) i ξ‖ ≤
      (‖u‖ * sqrtVol X * (k ^ 2 * (‖pairCLM η‖ * sqrtVol X *
        ‖physTotalCLM k hX hR hXsub η hunit V‖))) *
        Real.exp (-(Real.pi * (a - 2 * R) * Ξ / 4)) *
        (faceDecayA k a i (novKer k h hL) χ + faceDecayB a i (novKer k h hL) χ *
          ((2 / (a - 2 * R) + k) / (2 * Real.pi))) *
        ∫ ξ : R2, helmholtzBoundRadial k ((a - 2 * R) / 4) ‖ξ‖ := by
  have ha : 0 ≤ a := by linarith
  have hd : 0 < a - 2 * R := by linarith
  have hq := integrableOn_novikovKernel_ball (k := k) h hL hr hrL.le
  have hχ2 : ContDiff ℝ 2 χ := contDiff_two_of_top hχ
  have h0 : IntegrableOn (fun y => novKer k h hL y * Δ χ y) (facePiece a i) :=
    (integrable_mul_of_integrableOn_ball hq (continuous_laplacian hχ2)
      (hχc.mono' ((subset_tsupport _).trans (tsupport_laplacian_subset χ)))
      ((tsupport_laplacian_subset χ).trans hχs)).integrableOn
  have hj : ∀ j : Fin 3, IntegrableOn (fun y => novKer k h hL y * dirDeriv e3 j χ y)
      (facePiece a i) := fun j =>
    (integrable_mul_of_integrableOn_ball hq (continuous_dirDeriv e3 j hχ2)
      (hasCompactSupport_dirDeriv e3 j hχc)
      ((tsupport_dirDeriv_subset j χ).trans hχs)).integrableOn
  have hC : 0 ≤ ‖u‖ * sqrtVol X * (k ^ 2 * (‖pairCLM η‖ * sqrtVol X *
      ‖physTotalCLM k hX hR hXsub η hunit V‖)) := by
    have := sqrtVol_nonneg X
    have := norm_nonneg u
    have := norm_nonneg (pairCLM η)
    have := norm_nonneg (physTotalCLM k hX hR hXsub η hunit V)
    positivity
  have hgr := growthClass_hSol hX hR hXsub η hunit V
  have hmT := aestronglyMeasurable_faceTerm hk h hL hr hrL hχ hχc hχs hR.le hRa hX hXsub u i
    (hgr.1 i)
  exact (norm_integral_sub_setIntegral_closedBall_le (k := k) (R := R) (a := a)
    (d := a - 2 * R) (A := faceDecayA k a i (novKer k h hL) χ)
    (B := faceDecayB a i (novKer k h hL) χ) hk (faceDecayA_nonneg _ _ _ _ _)
    (faceDecayB_nonneg _ _ _ _) hC hR.le hd (by linarith) (K := faceK k a i h hL χ)
    (fun ξ => norm_faceDensity_le_decay ha i h0 hj ξ)
    (Eventually.of_forall fun ξ => norm_inner_mul_hSol_le hX hR hXsub η hunit u V i ξ)
    hmT hΞ).2

/-- The residual identity, split into the ball term with `g - hSol V` and the tails. -/
theorem inner_novikovDefect_truncTransfer_split {k : ℝ} (hk : 0 < k)
    (hζ : cdot ζ ζ = (k : ℂ) ^ 2) (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L)
    (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r)
    {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (Ξ : ℝ) {g : Fin 6 → R2 → ℂ} (hgm : ∀ i, AEStronglyMeasurable (g i) volume) {G : ℝ}
    (hgG : ∀ i, ∀ᵐ ξ : R2, ξ ∈ closedBall (0 : R2) Ξ → ‖g i ξ‖ ≤ G) (u : L2X X) :
    inner ℂ u (novikovDefect k hX hR hXsub η h hL hRL (truncTransfer k a h hL χ hX hXsub Ξ g)) =
      ∑ i : Fin 6, ((∫ ξ in closedBall (0 : R2) Ξ, faceTerm k a h hL χ hX hXsub u
          (g - hSol k hX hR hXsub η (truncTransfer k a h hL χ hX hXsub Ξ g)) i ξ) -
        ((∫ ξ : R2, faceTerm k a h hL χ hX hXsub u
            (hSol k hX hR hXsub η (truncTransfer k a h hL χ hX hXsub Ξ g)) i ξ) -
          ∫ ξ in closedBall (0 : R2) Ξ, faceTerm k a h hL χ hX hXsub u
            (hSol k hX hR hXsub η (truncTransfer k a h hL χ hX hXsub Ξ g)) i ξ)) := by
  rw [inner_novikovDefect_truncTransfer hk hζ h hL hRL hr hrL hχ hχc hχs hχa hRa hX hR hXsub η Ξ
    hgm hgG u, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (∫ ξ in closedBall (0 : R2) Ξ, faceTerm k a h hL χ hX hXsub u
      (g - hSol k hX hR hXsub η (truncTransfer k a h hL χ hX hXsub Ξ g)) i ξ) =
      (∫ ξ in closedBall (0 : R2) Ξ, faceTerm k a h hL χ hX hXsub u g i ξ) -
        ∫ ξ in closedBall (0 : R2) Ξ, faceTerm k a h hL χ hX hXsub u
          (hSol k hX hR hXsub η (truncTransfer k a h hL χ hX hXsub Ξ g)) i ξ := by
    rw [← integral_sub (integrableOn_faceTerm hk h hL hr hrL hχ hχc hχs hRa hX hR hXsub u Ξ hgm
      hgG i) (integrable_faceTerm_hSol hk h hL hr hrL hχ hχc hχs hRa hX hR hXsub η hunit u _
        i).integrableOn]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [faceTerm, Pi.sub_apply]
    ring
  rw [e]
  ring

/-- **RESIDUAL BOUND.** If `|g| ≤ G` and `|g - hSol(W_Ξ g)| ≤ D` a.e. on the ball `|ξ| ≤ Ξ`,
`Ξ ≥ k/π`, then the Novikov residual `E` of `W_Ξ(g)` satisfies
`‖E‖ ≤ k² |X|^{1/2} (D · faceMass + ‖P‖ |X|^{1/2} ‖U₀ W_Ξ g‖ · faceTail Ξ)`. -/
theorem norm_novikovDefect_truncTransfer_le {k : ℝ} (hk : 0 < k) (hζ : cdot ζ ζ = (k : ℂ) ^ 2)
    (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r)
    (hrL : r < L / 2) {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    {Ξ : ℝ} (hΞ : k / Real.pi ≤ Ξ) {g : Fin 6 → R2 → ℂ}
    (hgm : ∀ i, AEStronglyMeasurable (g i) volume) {G : ℝ}
    (hgG : ∀ i, ∀ᵐ ξ : R2, ξ ∈ closedBall (0 : R2) Ξ → ‖g i ξ‖ ≤ G) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ i, ∀ᵐ ξ : R2, ξ ∈ closedBall (0 : R2) Ξ →
      ‖g i ξ - hSol k hX hR hXsub η (truncTransfer k a h hL χ hX hXsub Ξ g) i ξ‖ ≤ D) :
    ‖novikovDefect k hX hR hXsub η h hL hRL (truncTransfer k a h hL χ hX hXsub Ξ g)‖ ≤
      k ^ 2 * sqrtVol X * (D * faceMass k a R h hL χ + ‖pairCLM η‖ * sqrtVol X *
        ‖physTotalCLM k hX hR hXsub η hunit (truncTransfer k a h hL χ hX hXsub Ξ g)‖ *
          faceTail k a R h hL χ Ξ) := by
  obtain ⟨V, hV⟩ : ∃ V, V = truncTransfer k a h hL χ hX hXsub Ξ g := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = novikovDefect k hX hR hXsub η h hL hRL V := ⟨_, rfl⟩
  rw [← hV, ← hE]
  rw [← hV] at hD
  have hid := inner_novikovDefect_truncTransfer_split hk hζ h hL hRL hr hrL hχ hχc hχs hχa hRa hX
    hR hXsub η hunit Ξ hgm hgG E
  rw [← hV, ← hE] at hid
  have hS := sqrtVol_nonneg X
  have hP := norm_nonneg (pairCLM η)
  have hU := norm_nonneg (physTotalCLM k hX hR hXsub η hunit V)
  have hEn := norm_nonneg E
  have hFM := faceMass_nonneg k a R h hL χ
  have hFT := faceTail_nonneg hk.le hRa h hL χ Ξ
  have hsq : ‖E‖ ^ 2 ≤ ‖E‖ * (k ^ 2 * sqrtVol X * (D * faceMass k a R h hL χ +
      ‖pairCLM η‖ * sqrtVol X * ‖physTotalCLM k hX hR hXsub η hunit V‖ *
        faceTail k a R h hL χ Ξ)) := by
    have hEE : ‖E‖ ^ 2 = ‖inner ℂ E E‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg hEn]
    rw [hEE, hid]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => (norm_sub_le _ _).trans
      (add_le_add (norm_setIntegral_faceTerm_le hk h hL hr hrL hχ hχc hχs hRa hX hR hXsub E Ξ
        hD0 i (hD i)) (norm_faceTerm_tail_le hk h hL hr hrL hχ hχc hχs hRa hX hR hXsub η hunit E V
          i hΞ))).trans (le_of_eq ?_))
    rw [faceMass, faceTail]
    simp only [Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hM : 0 ≤ k ^ 2 * sqrtVol X * (D * faceMass k a R h hL χ + ‖pairCLM η‖ * sqrtVol X *
      ‖physTotalCLM k hX hR hXsub η hunit V‖ * faceTail k a R h hL χ Ξ) := by positivity
  rcases hEn.eq_or_lt with h0 | hpos
  · rw [← h0]; exact hM
  · nlinarith

end Residual

/-! ### Section 4: perturbed truncated `h`-equations, and the headline -/

section Perturbed

variable {R : ℝ} {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}

/-- **The truncated `h`-equation with arbitrary coefficients** `A₀, B` (e.g. read off noisy data)
and residual `r`, on the ball `|ξ'| ≤ Ξ`:
`g j ξ' = A₀ j ξ' + Σᵢ ∫_{|ξ|≤Ξ} K i ξ B j ξ' i ξ k² g i ξ dξ + r j ξ'`. -/
def TruncHEquation (k Ξ : ℝ) (K A₀ r : Fin 6 → R2 → ℂ) (B : Fin 6 → R2 → Fin 6 → R2 → ℂ)
    (g : Fin 6 → R2 → ℂ) : Prop :=
  ∀ j : Fin 6, ∀ᵐ ξ' : R2, ξ' ∈ closedBall (0 : R2) Ξ → g j ξ' = A₀ j ξ' +
    ∑ i : Fin 6, (∫ ξ in closedBall (0 : R2) Ξ,
      K i ξ * (B j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) + r j ξ'

/-- **Row identity.** If `g` solves the truncated `h`-equation with coefficients `Ã₀, B̃` and
residual `r`, then on the ball
`hSol(W_Ξ g) - g = (A₀ - Ã₀) + Σᵢ ∫_{|ξ|≤Ξ} K_i (B - B̃) k² g - r`. -/
theorem hSol_truncTransfer_sub_of_truncHEquation {k : ℝ} (hk : 0 < k)
    (h : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hRa : 2 * R < a) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (Ξ : ℝ) {g : Fin 6 → R2 → ℂ} (hgm : ∀ i, AEStronglyMeasurable (g i) volume) {G : ℝ}
    (hgG : ∀ i, ∀ᵐ ξ : R2, ξ ∈ closedBall (0 : R2) Ξ → ‖g i ξ‖ ≤ G)
    {A₀' ρ : Fin 6 → R2 → ℂ} {B' : Fin 6 → R2 → Fin 6 → R2 → ℂ}
    (hB' : ∀ j ξ' i, IntegrableOn (fun ξ => faceK k a i h hL χ ξ *
      (B' j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) (closedBall (0 : R2) Ξ))
    (hg : TruncHEquation k Ξ (fun i => faceK k a i h hL χ) A₀' ρ B' g) (j : Fin 6) :
    ∀ᵐ ξ' : R2, ξ' ∈ closedBall (0 : R2) Ξ →
      hSol k hX hR hXsub η (truncTransfer k a h hL χ hX hXsub Ξ g) j ξ' - g j ξ' =
        (pairA₀ k hX hR hXsub η ζ j ξ' - A₀' j ξ') + ∑ i : Fin 6, (∫ ξ in closedBall (0 : R2) Ξ,
          faceK k a i h hL χ ξ * ((pairB k hX hR hXsub η j ξ' i ξ - B' j ξ' i ξ) *
            (((k ^ 2 : ℝ) : ℂ) * g i ξ))) - ρ j ξ' := by
  filter_upwards [hg j] with ξ' hξ' hmem
  rw [hSol_truncTransfer hk h hL hr hrL hχ hχc hχs hRa hX hR hXsub η hunit Ξ hgm hgG, hξ' hmem]
  have hB : ∀ i, IntegrableOn (fun ξ => faceK k a i h hL χ ξ *
      (pairB k hX hR hXsub η j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) (closedBall (0 : R2) Ξ) := by
    intro i
    have hPc := continuous_cwPair_faceVec hX hR hXsub η hunit
      (negVec (faceVec k (faceIso j) ξ')) (faceIso i)
    refine integrableOn_faceK_mul hk h hL hr hrL hχ hχc hχs hR.le hRa i
      ((hPc.aestronglyMeasurable.mul (aestronglyMeasurable_const.mul (hgm i))).restrict)
      (C := ‖pairCLM η‖ * ‖physTotalCLM k hX hR hXsub η hunit‖ *
        (sqrtVol X ^ 2 * Real.exp (‖(negVec (faceVec k (faceIso j) ξ')).im‖ * R)) *
          (k ^ 2 * |G|)) ?_
    filter_upwards [ae_restrict_of_ae (hgG i), ae_restrict_mem measurableSet_closedBall]
      with ξ hξ hmem
    have hP := norm_cwPair_faceVec_le hX hR hXsub η hunit (negVec (faceVec k (faceIso j) ξ'))
      (faceIso i) ξ
    have h3 := exp_le_exp_two hR.le k ξ
    have hG : ‖g i ξ‖ ≤ |G| := (hξ hmem).trans (le_abs_self G)
    have hk2 : ‖(((k ^ 2 : ℝ) : ℂ))‖ = k ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [norm_mul, norm_mul, hk2]
    have h0 : 0 ≤ ‖pairCLM η‖ * ‖physTotalCLM k hX hR hXsub η hunit‖ *
        (sqrtVol X ^ 2 * Real.exp (‖(negVec (faceVec k (faceIso j) ξ')).im‖ * R)) := by
      have := sqrtVol_nonneg X
      positivity
    calc ‖pairB k hX hR hXsub η j ξ' i ξ‖ * (k ^ 2 * ‖g i ξ‖)
        ≤ (‖pairCLM η‖ * ‖physTotalCLM k hX hR hXsub η hunit‖ *
            (sqrtVol X ^ 2 * Real.exp (‖(negVec (faceVec k (faceIso j) ξ')).im‖ * R)) *
              Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) *
            (k ^ 2 * |G|) := by
          gcongr
          exact hP.trans (mul_le_mul_of_nonneg_left h3.1 h0)
      _ = _ := by ring
  have hsub : ∀ i, (∫ ξ in closedBall (0 : R2) Ξ, faceK k a i h hL χ ξ *
      ((pairB k hX hR hXsub η j ξ' i ξ - B' j ξ' i ξ) * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) =
      (∫ ξ in closedBall (0 : R2) Ξ, faceK k a i h hL χ ξ *
        (pairB k hX hR hXsub η j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) -
      ∫ ξ in closedBall (0 : R2) Ξ, faceK k a i h hL χ ξ *
        (B' j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ)) := by
    intro i
    rw [← integral_sub (hB i) (hB' j ξ' i)]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    ring
  simp_rw [hsub, Finset.sum_sub_distrib]
  ring

/-- **Row bound.** Under the row identity, if on the ball `|A₀ - Ã₀| ≤ εA`, `|B - B̃| ≤ εB`,
`|r| ≤ εr` and `|g| ≤ G`, then `|hSol(W_Ξ g) - g| ≤ εA + εB k² G faceMass + εr` a.e. on the
ball. -/
theorem norm_hSol_truncTransfer_sub_le {k : ℝ} (hk : 0 < k) (h : FaddeevAdmissible ζ b c)
    {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r)
    {a : ℝ} (hRa : 2 * R < a) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (Ξ : ℝ) {g : Fin 6 → R2 → ℂ} (hgm : ∀ i, AEStronglyMeasurable (g i) volume) {G : ℝ}
    (hgG : ∀ i, ∀ᵐ ξ : R2, ξ ∈ closedBall (0 : R2) Ξ → ‖g i ξ‖ ≤ G) (hG : 0 ≤ G)
    {A₀' ρ : Fin 6 → R2 → ℂ} {B' : Fin 6 → R2 → Fin 6 → R2 → ℂ}
    (hB' : ∀ j ξ' i, IntegrableOn (fun ξ => faceK k a i h hL χ ξ *
      (B' j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) (closedBall (0 : R2) Ξ))
    (hg : TruncHEquation k Ξ (fun i => faceK k a i h hL χ) A₀' ρ B' g)
    {εA εB εr : ℝ} (hεA : ∀ j, ∀ ξ' ∈ closedBall (0 : R2) Ξ,
      ‖pairA₀ k hX hR hXsub η ζ j ξ' - A₀' j ξ'‖ ≤ εA)
    (hεB : ∀ j, ∀ ξ' ∈ closedBall (0 : R2) Ξ, ∀ i, ∀ ξ ∈ closedBall (0 : R2) Ξ,
      ‖pairB k hX hR hXsub η j ξ' i ξ - B' j ξ' i ξ‖ ≤ εB)
    (hεr : ∀ j, ∀ᵐ ξ' : R2, ξ' ∈ closedBall (0 : R2) Ξ → ‖ρ j ξ'‖ ≤ εr) (j : Fin 6) :
    ∀ᵐ ξ' : R2, ξ' ∈ closedBall (0 : R2) Ξ →
      ‖hSol k hX hR hXsub η (truncTransfer k a h hL χ hX hXsub Ξ g) j ξ' - g j ξ'‖ ≤
        εA + εB * k ^ 2 * G * faceMass k a R h hL χ + εr := by
  filter_upwards [hSol_truncTransfer_sub_of_truncHEquation hk h hL hr hrL hχ hχc hχs hRa hX hR
    hXsub η hunit Ξ hgm hgG hB' hg j, hεr j] with ξ' hid hρ hmem
  rw [hid hmem]
  have hεB0 : 0 ≤ εB := (norm_nonneg _).trans (hεB j ξ' hmem j ξ' hmem)
  have hGb : ∀ i, ∀ᵐ ξ ∂((volume : Measure R2).restrict (closedBall (0 : R2) Ξ)),
      ‖faceK k a i h hL χ ξ * ((pairB k hX hR hXsub η j ξ' i ξ - B' j ξ' i ξ) *
        (((k ^ 2 : ℝ) : ℂ) * g i ξ))‖ ≤ ‖faceK k a i h hL χ ξ‖ *
          Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) *
            (εB * k ^ 2 * G) := by
    intro i
    filter_upwards [ae_restrict_of_ae (hgG i), ae_restrict_mem measurableSet_closedBall]
      with ξ hξ hm
    have hk2 : ‖(((k ^ 2 : ℝ) : ℂ))‖ = k ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h3 := exp_le_exp_two hR.le k ξ
    have hgi := hξ hm
    rw [norm_mul, norm_mul, norm_mul, hk2]
    have := norm_nonneg (faceK k a i h hL χ ξ)
    calc ‖faceK k a i h hL χ ξ‖ * (‖pairB k hX hR hXsub η j ξ' i ξ - B' j ξ' i ξ‖ *
          (k ^ 2 * ‖g i ξ‖))
        ≤ ‖faceK k a i h hL χ ξ‖ * 1 * (εB * (k ^ 2 * G)) := by
          rw [mul_one]
          gcongr
          exact hεB j ξ' hmem i ξ hm
      _ ≤ ‖faceK k a i h hL χ ξ‖ *
          Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2)) *
            (εB * (k ^ 2 * G)) := by gcongr; exact h3.2
      _ = _ := by ring
  have hint : ∀ i, ‖∫ ξ in closedBall (0 : R2) Ξ, faceK k a i h hL χ ξ *
      ((pairB k hX hR hXsub η j ξ' i ξ - B' j ξ' i ξ) * (((k ^ 2 : ℝ) : ℂ) * g i ξ))‖ ≤
      (∫ ξ : R2, ‖faceK k a i h hL χ ξ‖ *
        Real.exp (2 * R * Real.sqrt (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - k ^ 2))) *
        (εB * k ^ 2 * |G|) := by
    intro i
    have hK := faceK_integrable hk h hL hr hrL hχ hχc hχs hR.le hRa i
    refine (norm_integral_le_of_norm_le ((hK.2.integrableOn
      (s := closedBall (0 : R2) Ξ)).mul_const (εB * k ^ 2 * |G|)) ?_).trans ?_
    · filter_upwards [hGb i] with ξ hξ
      refine hξ.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      gcongr
      exact le_abs_self G
    · rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (setIntegral_le_integral hK.2
        (Eventually.of_forall fun ξ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le))
        (by positivity)
  have hsum : ‖∑ i : Fin 6, ∫ ξ in closedBall (0 : R2) Ξ, faceK k a i h hL χ ξ *
      ((pairB k hX hR hXsub η j ξ' i ξ - B' j ξ' i ξ) * (((k ^ 2 : ℝ) : ℂ) * g i ξ))‖ ≤
      εB * k ^ 2 * G * faceMass k a R h hL χ := by
    refine (norm_sum_le _ _).trans ?_
    rw [faceMass, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (hint i).trans (le_of_eq ?_)
    rw [abs_of_nonneg hG]
    ring
  calc ‖pairA₀ k hX hR hXsub η ζ j ξ' - A₀' j ξ' + ∑ i : Fin 6, (∫ ξ in closedBall (0 : R2) Ξ,
        faceK k a i h hL χ ξ * ((pairB k hX hR hXsub η j ξ' i ξ - B' j ξ' i ξ) *
          (((k ^ 2 : ℝ) : ℂ) * g i ξ))) - ρ j ξ'‖
      ≤ ‖pairA₀ k hX hR hXsub η ζ j ξ' - A₀' j ξ'‖ + ‖∑ i : Fin 6, (∫ ξ in closedBall (0 : R2) Ξ,
          faceK k a i h hL χ ξ * ((pairB k hX hR hXsub η j ξ' i ξ - B' j ξ' i ξ) *
            (((k ^ 2 : ℝ) : ℂ) * g i ξ)))‖ + ‖ρ j ξ'‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ _ := add_le_add (add_le_add (hεA j ξ' hmem) hsum) (hρ hmem)

/-- **HEADLINE (NS-3a + NS-3).** At `ζ₂ = ζ₂(ξ₀, k, s)` above the threshold, let `g` solve the
truncated `h`-equation on `|ξ| ≤ Ξ` (`Ξ ≥ k/π`) with any coefficients `Ã₀, B̃` and residual `r`,
`|g| ≤ G` on the ball, and on the ball `|A₀ - Ã₀| ≤ εA`, `|B - B̃| ≤ εB`, `|r| ≤ εr`. Then the
value read off `g`, `k² (cwPair (-ζ₁) ζ₂ + Σᵢ ∫_{|ξ|≤Ξ} K_i cwPair (-ζ₁) μᵢ k² g i)`, is within
`k² ‖η‖ |X|^{1/2} e^{R‖Im ζ₁‖} invConst · k² |X|^{1/2} ((εA + εB k² G faceMass + εr) faceMass
  + ‖P‖ |X|^{1/2} ‖U₀ W_Ξ g‖ faceTail Ξ)` of `t_η(ξ₀, k, s)`. -/
theorem norm_cgoTransform_sub_le_of_truncHEquation {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (ξ₀ : R3) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (hRL : 4 * R < L)
    (hsbig : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2)
    {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a)
    {Ξ : ℝ} (hΞ : k / Real.pi ≤ Ξ) {g : Fin 6 → R2 → ℂ}
    (hgm : ∀ i, AEStronglyMeasurable (g i) volume) {G : ℝ}
    (hgG : ∀ i, ∀ᵐ ξ : R2, ξ ∈ closedBall (0 : R2) Ξ → ‖g i ξ‖ ≤ G) (hG : 0 ≤ G)
    {A₀' ρ : Fin 6 → R2 → ℂ} {B' : Fin 6 → R2 → Fin 6 → R2 → ℂ}
    (hB' : ∀ j ξ' i, IntegrableOn (fun ξ => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ ξ *
      (B' j ξ' i ξ * (((k ^ 2 : ℝ) : ℂ) * g i ξ))) (closedBall (0 : R2) Ξ))
    (hg : TruncHEquation k Ξ (fun i => faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ) A₀' ρ B' g)
    {εA εB εr : ℝ} (hεA : ∀ j, ∀ ξ' ∈ closedBall (0 : R2) Ξ,
      ‖pairA₀ k hX hR hXsub η (cgoVec2 ξ₀ k s) j ξ' - A₀' j ξ'‖ ≤ εA)
    (hεB : ∀ j, ∀ ξ' ∈ closedBall (0 : R2) Ξ, ∀ i, ∀ ξ ∈ closedBall (0 : R2) Ξ,
      ‖pairB k hX hR hXsub η j ξ' i ξ - B' j ξ' i ξ‖ ≤ εB) (hεr0 : 0 ≤ εr)
    (hεr : ∀ j, ∀ᵐ ξ' : R2, ξ' ∈ closedBall (0 : R2) Ξ → ‖ρ j ξ'‖ ≤ εr) :
    ‖((k ^ 2 : ℝ) : ℂ) * (cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (cgoVec2 ξ₀ k s) +
        ∑ i : Fin 6, ∫ ξ in closedBall (0 : R2) Ξ,
          faceK k a i (admissible_cgoVec2 ξ₀ k hs) hL χ ξ *
            (cwPair k hX hR hXsub η (cgoVec1Neg ξ₀ k s) (faceVec k (faceIso i) ξ) *
              (((k ^ 2 : ℝ) : ℂ) * g i ξ))) -
        cgoScatteringTransform hX hR hXsub k η ξ₀ s (show 2 * R < L by linarith)‖ ≤
      k ^ 2 * (‖η‖ * (sqrtVol X * Real.exp (‖(cgoVec1Neg ξ₀ k s).im‖ * R)) *
        (invConst R (cgoVec2 ξ₀ k s) (faddeevQ k L s η) *
          (k ^ 2 * sqrtVol X *
            ((εA + εB * k ^ 2 * G * faceMass k a R (admissible_cgoVec2 ξ₀ k hs) hL χ + εr) *
              faceMass k a R (admissible_cgoVec2 ξ₀ k hs) hL χ +
            ‖pairCLM η‖ * sqrtVol X * ‖physTotalCLM k hX hR hXsub η hunit
              (truncTransfer k a (admissible_cgoVec2 ξ₀ k hs) hL χ hX hXsub Ξ g)‖ *
              faceTail k a R (admissible_cgoVec2 ξ₀ k hs) hL χ Ξ)))) := by
  have hadm := admissible_cgoVec2 ξ₀ k hs
  have hζ := cdot_cgoVec2_self ξ₀ k s
  have hRL2 : 2 * R < L := by linarith
  have hΞ0 : 0 ≤ Ξ := le_trans (by positivity) hΞ
  have h0 : (0 : R2) ∈ closedBall (0 : R2) Ξ := mem_closedBall_self hΞ0
  have hεA0 : 0 ≤ εA := (norm_nonneg _).trans (hεA 0 0 h0)
  have hεB0 : 0 ≤ εB := (norm_nonneg _).trans (hεB 0 0 h0 0 0 h0)
  have hrow := norm_hSol_truncTransfer_sub_le hk hadm hL hr hrL hχ hχc hχs hRa hX hR hXsub η
    hunit Ξ hgm hgG hG hB' hg hεA hεB hεr
  have hD : ∀ i, ∀ᵐ ξ : R2, ξ ∈ closedBall (0 : R2) Ξ →
      ‖g i ξ - hSol k hX hR hXsub η (truncTransfer k a hadm hL χ hX hXsub Ξ g) i ξ‖ ≤
        εA + εB * k ^ 2 * G * faceMass k a R hadm hL χ + εr := fun i => by
    filter_upwards [hrow i] with ξ hξ hm
    rw [norm_sub_rev]
    exact hξ hm
  have hFM := faceMass_nonneg k a R hadm hL χ
  have hE := norm_novikovDefect_truncTransfer_le hk hζ hadm hL hRL hr hrL hχ hχc hχs hχa hRa hX
    hR hXsub η hunit hΞ hgm hgG (by positivity) hD
  have hres := novikovResidual_novikovDefect k hX hR hXsub η hadm hL hRL
    (truncTransfer k a hadm hL χ hX hXsub Ξ g)
  have hNS3 := norm_cgoTransform_sub_le_of_novikov_residual hX hR hXsub η hunit ξ₀ hs hL hRL2
    hsbig hres
  rw [← wavePair_truncTransfer hk hadm hL hr hrL hχ hχc hχs hRa hX hR hXsub η hunit Ξ hgm hgG]
  refine hNS3.trans ?_
  have hinv := le_trans zero_le_one (one_le_invConst R (cgoVec2 ξ₀ k s)
    (faddeevQ_nonneg k η hL hs) (faddeevQ_lt_one k η hs hsbig))
  have := sqrtVol_nonneg X
  have := norm_nonneg η
  gcongr

end Perturbed

end MathlibExt.Analysis.Scattering.NoisyHEquationResidual3D
