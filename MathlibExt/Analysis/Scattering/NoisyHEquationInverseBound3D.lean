/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NovikovHEquation3D

/-!
# A quantitative inverse bound for Novikov's equation (rung NS-3)

`NovikovVolumeEquation3D` proves that Novikov's volume equation `V = e^{iζ·} + Q_ζ(η U₀ V)` has
exactly one solution, by a **uniqueness** argument: any solution builds a field `W = U₀ V` with
`W = e^{iζ·} + G_ζ(η W)`, whose torus remainder is a fixed point of the Faddeev contraction
`T = G_ζ M_{k²η}`, `‖T‖ ≤ q = L k² ‖η‖ / (2π c) < 1`. For noisy data that is not enough: one needs
to know how far an **approximate** solution is from the true one. This file makes the transfer
quantitative.

## The norm check

The Faddeev equation lives on the torus `𝕋³` (box chart `x = Q_L(τ)`), the fields on `L²(X)`.
Two conversions are needed, and both are explicit:

* `eLpNorm_comp_boxToTorus_le`: pulling a torus function back to `X` costs `L^{3/2}`
  (`Q_L` maps normalized Haar measure to `L⁻³ · volume` on the box);
* `norm_faddeevSrc_le`: the Faddeev source of `F ∈ L²(X)` has torus norm at most
  `L^{-3/2} e^{R‖Im ζ‖} k² ‖η‖ ‖F‖`.

The box factors `L^{±3/2}` cancel. What remains is **one factor `e^{R‖Im ζ‖}` each way**: the
source carries `e^{-iζ·x}` and the field carries `e^{iζ·x}`, both of size up to `e^{R‖Im ζ‖}` on
`X ⊆ B̄(0,R)`. So the inverse bound is `1 + e^{2R‖Im ζ‖} q/(1-q)`; for the CGO vector
`ζ₂(ξ, k, s)` this is an `e^{2R|Im ζ₂|}` (≈ `e^{2Rs}`) factor that enters the noisy rate.
It is of the same exponential type as the pairing costs `e^{R(|Im μ| + |Im μ'|)}` already in the
NS-2 budget, so the expected `log`-type rate is unchanged (only its constants move).

## Main results

* `faddeevSrc_add`: the Faddeev source is additive on `L²(X)`.
* `norm_sub_cgoWaveR_le_of_faddeev_residual` (**quantitative Faddeev**): if
  `W = e^{iζ·} + G_ζ(η W) + E` on `X` with `W, E ∈ L²(X)`, then
  `‖W - w‖_{L²(X)} ≤ (1 + e^{2R‖Im ζ‖} q / (1 - q)) ‖E‖_{L²(X)}`, `w` the CGO wave.
* `norm_physTotal_sub_le_of_novikov_residual` (**inverse bound for Novikov's equation**): if
  `V = e^{iζ·} + Q_ζ(η U₀ V) + E` on `X`, the same bound holds for `‖U₀ V - w‖`. No resolvent
  constant `Λ = ‖(1 - G₀ η)⁻¹‖` enters: only the Faddeev contraction constant.
* `norm_physTotal_sub_physTotal_le_of_novikov_residual`: two approximate solutions with residuals
  `E₁, E₂` have `‖U₀ V₁ - U₀ V₂‖ ≤ C (‖E₁‖ + ‖E₂‖)` (Lipschitz inverse).
* `norm_wavePair_sub_le_of_novikov_residual`: every pairing `wavePair μ' V` of an approximate
  solution is within `‖η‖ |X|^{1/2} e^{R‖Im μ'‖} C ‖E‖` of the exact one.
* `norm_cgoTransform_sub_le_of_novikov_residual` (**headline**): at `ζ = ζ₂(ξ, k, s)` above the
  threshold, `|k² wavePair (-ζ₁) V - t_η(ξ, k, s)| ≤ k² ‖η‖ |X|^{1/2} e^{R‖Im ζ₁‖}
  (1 + e^{2R‖Im ζ₂‖} q/(1-q)) ‖E‖`, `q = L k² ‖η‖ / (2π s)`.

## Scope

This is the core of NS-3 (SCOPE.md step 3, plus the value bound of step 4 at the level of
Novikov's equation). The `h`-equation level (step 1-2: truncated transfer `g ↦ W_Ξ(g)` and its
residual identity, so that a perturbed `h`-equation solution yields a Novikov residual `E`) is the
next rung; it feeds `E` into the bounds here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NoisyHEquationInverseBound3D

open MeasureTheory Filter Topology Metric Set
open scoped ComplexConjugate ENNReal NNReal RealInnerProductSpace

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.RellichVolumePotential3DND
open MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D
open MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D
open MathlibExt.Analysis.Scattering.NovikovFarFieldExplicitWeights3D
open MathlibExt.Analysis.Scattering.NovikovHEquation3D

variable {X : Set R3}

/-! ### Section 1: the norm check (torus ↔ `L²(X)`) -/

section NormCheck

variable {b : OrthonormalBasis (Fin 3) ℝ R3} {L : ℝ}

/-- `‖Im(-ζ)‖ = ‖Im ζ‖`. -/
theorem norm_negVec_im (ζ : ComplexVec3) : ‖(negVec ζ).im‖ = ‖ζ.im‖ := by
  simp [negVec]

/-- `ofReal (L³) ^ (1/2) = ofReal √(L³)`. -/
theorem ofReal_pow_half (x : ℝ) (hx : 0 ≤ x) :
    ENNReal.ofReal x ^ (1 / (2 : ℝ≥0∞)).toReal = ENNReal.ofReal (Real.sqrt x) := by
  have h : (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 := by
    rw [one_div, ENNReal.toReal_inv]; norm_num
  rw [h, ENNReal.ofReal_rpow_of_nonneg hx (by norm_num), Real.sqrt_eq_rpow]

/-- **Torus → `X`.** Pulling a torus function back to `X ⊆ box` by the inverse chart costs the
box volume factor `L^{3/2}`: `‖d ∘ Q_L⁻¹‖_{L²(X)} ≤ √(L³) ‖d‖_{L²(𝕋³)}`. -/
theorem eLpNorm_comp_boxToTorus_le (hL : 0 < L) (hXbox : X ⊆ boxSet b L) (d : L2Torus3) :
    eLpNorm (fun x => d (boxToTorus b L x)) 2 ((volume : Measure R3).restrict X) ≤
      ENNReal.ofReal (Real.sqrt (L ^ 3)) * eLpNorm d 2 torusMeasure3 := by
  have hmeas : AEStronglyMeasurable (d : UnitAddTorus (Fin 3) → ℂ)
      (Measure.map (boxToTorus b L) ((volume : Measure R3).restrict (boxSet b L))) := by
    rw [map_boxToTorus_eq hL]
    exact (Lp.aestronglyMeasurable d).smul_measure _
  calc eLpNorm (fun x => d (boxToTorus b L x)) 2 ((volume : Measure R3).restrict X)
      ≤ eLpNorm (fun x => d (boxToTorus b L x)) 2
          ((volume : Measure R3).restrict (boxSet b L)) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono hXbox le_rfl)
    _ = eLpNorm (d : UnitAddTorus (Fin 3) → ℂ) 2
          (Measure.map (boxToTorus b L) ((volume : Measure R3).restrict (boxSet b L))) :=
        (eLpNorm_map_measure hmeas (measurable_boxToTorus b L).aemeasurable).symm
    _ = eLpNorm (d : UnitAddTorus (Fin 3) → ℂ) 2
          (ENNReal.ofReal (L ^ 3) • torusMeasure3) := by rw [map_boxToTorus_eq hL]
    _ = ENNReal.ofReal (L ^ 3) ^ (1 / (2 : ℝ≥0∞)).toReal • eLpNorm d 2 torusMeasure3 :=
        eLpNorm_smul_measure_of_ne_top (by norm_num) _ _ (Lp.aestronglyMeasurable d)
    _ = ENNReal.ofReal (Real.sqrt (L ^ 3)) * eLpNorm d 2 torusMeasure3 := by
        rw [ofReal_pow_half _ (by positivity), smul_eq_mul]

/-- The CGO lift `x ↦ e^{iζ·x} e^{iπ⟨b₂,x⟩/L} d(Q_L⁻¹ x)` of a torus function. -/
def torusLift (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (d : L2Torus3)
    (x : R3) : ℂ :=
  cgoPlaneWave ζ x * (halfPhase b L x * d (boxToTorus b L x))

theorem aestronglyMeasurable_torusLift (ζ : ComplexVec3) (hL : 0 < L) (hXbox : X ⊆ boxSet b L)
    (d : L2Torus3) :
    AEStronglyMeasurable (torusLift ζ b L d) ((volume : Measure R3).restrict X) :=
  (continuous_cgoPlaneWave ζ).aestronglyMeasurable.mul
    ((measurable_halfPhase b L).aestronglyMeasurable.mul
      (memLp_comp_boxToTorus_restrict hL hXbox d).aestronglyMeasurable)

/-- **Field side of the norm check:** `‖torusLift d‖_{L²(X)} ≤ e^{R‖Im ζ‖} √(L³) ‖d‖`. -/
theorem eLpNorm_torusLift_le (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) (ζ : ComplexVec3) (hL : 0 < L) (hRL : 2 * R < L)
    (d : L2Torus3) :
    eLpNorm (torusLift ζ b L d) 2 ((volume : Measure R3).restrict X) ≤
      ENNReal.ofReal (Real.exp (‖ζ.im‖ * R) * Real.sqrt (L ^ 3)) *
        eLpNorm d 2 torusMeasure3 := by
  have hXbox : X ⊆ boxSet b L := hXsub.trans (closedBall_subset_boxSet hRL b)
  have h1 : eLpNorm (torusLift ζ b L d) 2 ((volume : Measure R3).restrict X) ≤
      ENNReal.ofReal (Real.exp (‖ζ.im‖ * R)) *
        eLpNorm (fun x => d (boxToTorus b L x)) 2 ((volume : Measure R3).restrict X) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (aestronglyMeasurable_torusLift ζ hL hXbox d)
      ?_ 2
    filter_upwards [ae_restrict_mem hX] with x hx
    rw [torusLift, norm_mul, norm_mul, norm_halfPhase, one_mul]
    exact mul_le_mul_of_nonneg_right (norm_cgoPlaneWave_le_of_mem hXsub ζ hx) (norm_nonneg _)
  refine h1.trans ?_
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
  gcongr
  exact eLpNorm_comp_boxToTorus_le hL hXbox d

/-- The pointwise bound of the Faddeev source:
`|faddeevSrcFun F x| ≤ e^{R‖Im ζ‖} k² ‖η‖ |1_X F (x)|` for a.e. `x`. -/
theorem ae_norm_faddeevSrcFun_le (k : ℝ) (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (ζ : ComplexVec3) (F : R3 → ℂ) :
    ∀ᵐ x ∂(volume : Measure R3), ‖faddeevSrcFun k X η ζ b L F x‖ ≤
      (Real.exp (‖ζ.im‖ * R) * (k ^ 2 * ‖η‖)) * ‖X.indicator F x‖ := by
  have hη := (ae_restrict_iff' hX).mp (ae_norm_le_LInfR3_norm η)
  filter_upwards [hη] with x hx
  unfold faddeevSrcFun
  by_cases hxX : x ∈ X
  · rw [Set.indicator_of_mem hxX, Set.indicator_of_mem hxX]
    have he := norm_cgoPlaneWave_le_of_mem hXsub (negVec ζ) hxX
    rw [norm_negVec_im] at he
    simp only [norm_mul, RCLike.norm_conj, norm_halfPhase, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k ^ 2)]
    have h1 := hx hxX
    have := norm_nonneg (F x)
    have := norm_nonneg (cgoPlaneWave (negVec ζ) x)
    calc ‖cgoPlaneWave (negVec ζ) x‖ * (k ^ 2 * (‖(η : R3 → ℂ) x‖ * ‖F x‖))
        ≤ Real.exp (‖ζ.im‖ * R) * (k ^ 2 * (‖η‖ * ‖F x‖)) := by gcongr
      _ = _ := by ring
  · rw [Set.indicator_of_notMem hxX, Set.indicator_of_notMem hxX]
    simp

/-- **Source side of the norm check:** for `F ∈ L²(X)`,
`‖faddeevSrc F‖_{L²(𝕋³)} ≤ L^{-3/2} e^{R‖Im ζ‖} k² ‖η‖ ‖F‖_{L²(X)}`. -/
theorem eLpNorm_faddeevSrc_le (k : ℝ) (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (ζ : ComplexVec3) (hL : 0 < L)
    {F : R3 → ℂ} (hF : MemLp F 2 ((volume : Measure R3).restrict X)) :
    eLpNorm (faddeevSrc k X η ζ b L F) 2 torusMeasure3 ≤
      ENNReal.ofReal ((Real.sqrt (L ^ 3))⁻¹ * (Real.exp (‖ζ.im‖ * R) * (k ^ 2 * ‖η‖))) *
        eLpNorm F 2 ((volume : Measure R3).restrict X) := by
  have hfun := memLp_faddeevSrcFun k hX hXsub η ζ b L hF
  have hmeas : AEStronglyMeasurable (faddeevSrcFun k X η ζ b L F)
      (Measure.map (torusToBox b L) torusMeasure3) := by
    rw [map_torusToBox_eq b hL]
    exact (hfun.aestronglyMeasurable.restrict).smul_measure _
  have h0 : eLpNorm (faddeevSrc k X η ζ b L F) 2 torusMeasure3 =
      eLpNorm (fun τ => faddeevSrcFun k X η ζ b L F (torusToBox b L τ)) 2 torusMeasure3 :=
    eLpNorm_congr_ae (faddeevSrc_coeFn k hX hXsub η ζ b hL hF)
  have hL3 : ENNReal.ofReal ((L ^ 3)⁻¹) ^ (1 / (2 : ℝ≥0∞)).toReal =
      ENNReal.ofReal ((Real.sqrt (L ^ 3))⁻¹) := by
    rw [ofReal_pow_half _ (by positivity), Real.sqrt_inv]
  calc eLpNorm (faddeevSrc k X η ζ b L F) 2 torusMeasure3
      = eLpNorm (faddeevSrcFun k X η ζ b L F) 2
          (Measure.map (torusToBox b L) torusMeasure3) := by
        rw [h0, eLpNorm_map_measure hmeas (measurable_torusToBox b L).aemeasurable]; rfl
    _ = eLpNorm (faddeevSrcFun k X η ζ b L F) 2
          (ENNReal.ofReal ((L ^ 3)⁻¹) • (volume : Measure R3).restrict (boxSet b L)) := by
        rw [map_torusToBox_eq b hL]
    _ = ENNReal.ofReal ((Real.sqrt (L ^ 3))⁻¹) *
          eLpNorm (faddeevSrcFun k X η ζ b L F) 2
            ((volume : Measure R3).restrict (boxSet b L)) := by
        rw [eLpNorm_smul_measure_of_ne_top (by norm_num) _ _ hfun.aestronglyMeasurable.restrict,
          hL3, smul_eq_mul]
    _ ≤ ENNReal.ofReal ((Real.sqrt (L ^ 3))⁻¹) *
          eLpNorm (faddeevSrcFun k X η ζ b L F) 2 (volume : Measure R3) := by
        gcongr
        exact Measure.restrict_le_self
    _ ≤ ENNReal.ofReal ((Real.sqrt (L ^ 3))⁻¹) *
          (ENNReal.ofReal (Real.exp (‖ζ.im‖ * R) * (k ^ 2 * ‖η‖)) *
            eLpNorm (X.indicator F) 2 (volume : Measure R3)) := by
        gcongr
        exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hfun.aestronglyMeasurable
          (ae_norm_faddeevSrcFun_le k hX hXsub η ζ F) 2
    _ = _ := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict hX.nullMeasurableSet, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]

/-- The Faddeev source is additive on `L²(X)`. -/
theorem faddeevSrc_add (k : ℝ) (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (ζ : ComplexVec3) (hL : 0 < L)
    {F₁ F₂ : R3 → ℂ} (hF₁ : MemLp F₁ 2 ((volume : Measure R3).restrict X))
    (hF₂ : MemLp F₂ 2 ((volume : Measure R3).restrict X)) :
    faddeevSrc k X η ζ b L (fun x => F₁ x + F₂ x) =
      faddeevSrc k X η ζ b L F₁ + faddeevSrc k X η ζ b L F₂ := by
  have hF : MemLp (fun x => F₁ x + F₂ x) 2 ((volume : Measure R3).restrict X) := hF₁.add hF₂
  apply Lp.ext
  filter_upwards [faddeevSrc_coeFn k hX hXsub η ζ b hL hF,
    faddeevSrc_coeFn k hX hXsub η ζ b hL hF₁, faddeevSrc_coeFn k hX hXsub η ζ b hL hF₂,
    Lp.coeFn_add (faddeevSrc k X η ζ b L F₁) (faddeevSrc k X η ζ b L F₂)] with τ h h1 h2 h3
  rw [h, h3, Pi.add_apply, h1, h2]
  unfold faddeevSrcFun
  by_cases hx : torusToBox b L τ ∈ X
  · simp only [Set.indicator_of_mem hx]; ring
  · simp only [Set.indicator_of_notMem hx]; ring

end NormCheck

/-! ### Section 2: the quantitative Faddeev bound -/

section Faddeev

variable {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c L : ℝ}

/-- The Faddeev contraction constant `q = L k² ‖η‖ / (2π c)`. -/
def faddeevQ (k L c : ℝ) (η : LInfR3 X) : ℝ := L * k ^ 2 * ‖η‖ / (2 * Real.pi * c)

/-- The inverse-bound constant `1 + e^{2R‖Im ζ‖} q / (1 - q)`. -/
def invConst (R : ℝ) (ζ : ComplexVec3) (q : ℝ) : ℝ := 1 + Real.exp (2 * R * ‖ζ.im‖) * (q / (1 - q))

theorem faddeevQ_nonneg (k : ℝ) (η : LInfR3 X) (hL : 0 < L) (hc : 0 < c) :
    0 ≤ faddeevQ k L c η := by
  unfold faddeevQ; positivity

theorem faddeevQ_lt_one (k : ℝ) (η : LInfR3 X) (hc0 : 0 < c)
    (hc : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < c) : faddeevQ k L c η < 1 := by
  unfold faddeevQ
  rw [div_lt_one (by positivity)]
  have h1 := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hc
  linarith

theorem one_le_invConst (R : ℝ) (ζ : ComplexVec3) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    1 ≤ invConst R ζ q := by
  unfold invConst
  have : 0 ≤ q / (1 - q) := div_nonneg hq0 (by linarith)
  have := Real.exp_pos (2 * R * ‖ζ.im‖)
  nlinarith

/-- **Quantitative remainder bound.** If the torus remainder `r'` of a field solves the Faddeev
fixed-point equation up to a source error `G_ζ e`, then `‖r' - r‖ ≤ ‖G_ζ e‖ / (1 - q)`. -/
theorem norm_sub_le_of_contraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E →L[ℂ] E} {q : ℝ} (hT : ‖T‖ ≤ q) (hq : q < 1) {d f : E} (hd : d = T d + f) :
    ‖d‖ ≤ ‖f‖ / (1 - q) := by
  rw [le_div_iff₀ (by linarith)]
  have h1 : ‖d‖ ≤ q * ‖d‖ + ‖f‖ := by
    calc ‖d‖ = ‖T d + f‖ := by rw [← hd]
      _ ≤ ‖T d‖ + ‖f‖ := norm_add_le _ _
      _ ≤ ‖T‖ * ‖d‖ + ‖f‖ := by gcongr; exact T.le_opNorm d
      _ ≤ q * ‖d‖ + ‖f‖ := by gcongr
  nlinarith

/-- **QUANTITATIVE FADDEEV (NS-3 core).** Above the threshold `c > L k² ‖η‖ / 2π`, `L > 2R`: if
`W ∈ L²(X)` solves the Faddeev equation up to a residual `E ∈ L²(X)`,
`W = e^{iζ·} + G_ζ(η W) + E` a.e. on `X`, then
`‖W - w‖_{L²(X)} ≤ (1 + e^{2R‖Im ζ‖} q/(1-q)) ‖E‖_{L²(X)}`, `q = L k² ‖η‖/(2π c)`, where
`w = e^{iζ·x}(1 + e^{iπ⟨b₂,x⟩/L} r)` is the CGO wave. -/
theorem norm_sub_cgoWaveR_le_of_faddeev_residual (k : ℝ) (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (hadm : FaddeevAdmissible ζ b c)
    (hL : 0 < L) (hRL : 2 * R < L) (hc : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < c) {W E : R3 → ℂ}
    (hW : MemLp W 2 ((volume : Measure R3).restrict X))
    (hE : MemLp E 2 ((volume : Measure R3).restrict X))
    (heq : W =ᵐ[(volume : Measure R3).restrict X]
      fun x => cgoPlaneWave ζ x + faddeevPot k X η ζ b hadm hL W x + E x) :
    eLpNorm (fun x => W x - cgoWaveR ζ b L (cgoRemainderG ζ b k hX η hadm hL) x) 2
        ((volume : Measure R3).restrict X) ≤
      ENNReal.ofReal (invConst R ζ (faddeevQ k L c η)) *
        eLpNorm E 2 ((volume : Measure R3).restrict X) := by
  set μX := (volume : Measure R3).restrict X with hμX
  have hc0 := hadm.pos
  have hXbox : X ⊆ boxSet b L := hXsub.trans (closedBall_subset_boxSet hRL b)
  set q := faddeevQ k L c η with hq
  have hq0 : 0 ≤ q := faddeevQ_nonneg k η hL hc0
  have hq1 : q < 1 := faddeevQ_lt_one k η hc0 hc
  set G := faddeevTorusOpG ζ b hadm hL
  set Mq := torusContrastMulCLM k hX η b hL
  set r := cgoRemainderG ζ b k hX η hadm hL
  set r' := G (faddeevSrc k X η ζ b L W)
  set sE := faddeevSrc k X η ζ b L E
  -- `W = cgoWaveR r' + E` on `X`
  have hWr' : W =ᵐ[μX] fun x => cgoWaveR ζ b L r' x + E x := by
    filter_upwards [heq] with x hx
    rw [hx]
    unfold faddeevPot cgoWaveR
    ring
  have hw' := memLp_cgoWaveR hX hXsub ζ (b := b) hL hRL r'
  have hsrc : faddeevSrc k X η ζ b L W = Mq r' + torusSource k hX η b hL + sE := by
    rw [faddeevSrc_congr k hX hXsub η ζ b hL hW hWr',
      faddeevSrc_add k hX hXsub η ζ hL hw' hE,
      faddeevSrc_cgoWaveR k hX hXsub η ζ b hL hRL]
  have hsol := cgoRemainderG_solves ζ b k hX η hadm hL hc
  -- the remainder difference solves the contraction equation with source `G sE`
  have hd : r' - r = cgoIterOpG ζ b k hX η hadm hL (r' - r) + G sE := by
    have h1 : r' = G (Mq r') + G (torusSource k hX η b hL) + G sE := by
      change G (faddeevSrc k X η ζ b L W) = _
      rw [hsrc, map_add, map_add]
    change r' - r = G (Mq (r' - r)) + G sE
    rw [map_sub, map_sub]
    rw [← hsol] at h1
    conv_lhs => rw [h1]
    abel
  have hT : ‖cgoIterOpG ζ b k hX η hadm hL‖ ≤ q := norm_cgoIterOpG_le ζ b k hX η hadm hL
  have hdn := norm_sub_le_of_contraction hT hq1 hd
  -- size of the source error
  set eE := (eLpNorm E 2 μX).toReal with heE
  have heE0 : 0 ≤ eE := ENNReal.toReal_nonneg
  have hEfin : eLpNorm E 2 μX ≠ ⊤ := hE.eLpNorm_ne_top
  set A := Real.exp (‖ζ.im‖ * R) with hA
  have hA0 : 0 < A := Real.exp_pos _
  set S := Real.sqrt (L ^ 3) with hS
  have hS0 : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hsE : ‖sE‖ ≤ S⁻¹ * (A * (k ^ 2 * ‖η‖)) * eE := by
    rw [Lp.norm_def]
    have h := eLpNorm_faddeevSrc_le k hX hXsub η ζ hL hE (b := b)
    calc (eLpNorm sE 2 torusMeasure3).toReal
        ≤ (ENNReal.ofReal (S⁻¹ * (A * (k ^ 2 * ‖η‖))) * eLpNorm E 2 μX).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEfin) h
      _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  have hGsE : ‖G sE‖ ≤ L / (2 * Real.pi * c) * (S⁻¹ * (A * (k ^ 2 * ‖η‖)) * eE) :=
    (G.le_opNorm sE).trans (mul_le_mul (norm_faddeevTorusOpG_le hadm hL) hsE (norm_nonneg _)
      (resolventBound_nonneg hadm hL))
  have hdiff : ‖r' - r‖ ≤ S⁻¹ * A * q * eE / (1 - q) := by
    refine hdn.trans ?_
    rw [div_le_div_iff_of_pos_right (by linarith)]
    refine hGsE.trans (le_of_eq ?_)
    rw [hq, faddeevQ]
    field_simp
  -- back to `X`
  have hlift : (fun x => W x - cgoWaveR ζ b L r x) =ᵐ[μX]
      fun x => torusLift ζ b L (r' - r) x + E x := by
    have hsub := (quasiMeasurePreserving_boxToTorus (b := b) hL).ae
      (Lp.coeFn_sub r' r)
    have hsubX := ae_mono (Measure.restrict_mono hXbox le_rfl) hsub
    filter_upwards [hWr', hsubX] with x hx hx2
    rw [hx, torusLift, hx2, Pi.sub_apply]
    unfold cgoWaveR
    ring
  have hliftN := eLpNorm_torusLift_le hX hXsub ζ hL hRL (r' - r) (b := b)
  have hdE : eLpNorm (r' - r : L2Torus3) 2 torusMeasure3 = ENNReal.ofReal ‖r' - r‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  have hEE : eLpNorm E 2 μX = ENNReal.ofReal eE := by rw [heE, ENNReal.ofReal_toReal hEfin]
  calc eLpNorm (fun x => W x - cgoWaveR ζ b L r x) 2 μX
      = eLpNorm (torusLift ζ b L (r' - r) + E) 2 μX := eLpNorm_congr_ae hlift
    _ ≤ eLpNorm (torusLift ζ b L (r' - r)) 2 μX + eLpNorm E 2 μX :=
        eLpNorm_add_le (by norm_num)
    _ ≤ ENNReal.ofReal (A * S) * ENNReal.ofReal ‖r' - r‖ + ENNReal.ofReal eE := by
        rw [← hdE, ← hEE]; gcongr
    _ ≤ ENNReal.ofReal (A * S) * ENNReal.ofReal (S⁻¹ * A * q * eE / (1 - q)) +
          ENNReal.ofReal eE := by gcongr
    _ = ENNReal.ofReal (invConst R ζ q * eE) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by
          have : 0 ≤ S⁻¹ * A * q * eE / (1 - q) := div_nonneg (by positivity) (by linarith)
          positivity) heE0]
        congr 1
        have hA2 : A * A = Real.exp (2 * R * ‖ζ.im‖) := by
          rw [hA, ← Real.exp_add]; ring_nf
        unfold invConst
        rw [← hA2]
        field_simp
        ring
    _ = ENNReal.ofReal (invConst R ζ q) * eLpNorm E 2 μX := by
        rw [hEE, ENNReal.ofReal_mul (le_trans zero_le_one (one_le_invConst R ζ hq0 hq1))]

end Faddeev

/-! ### Section 3: the inverse bound for Novikov's equation, and the value bound -/

section Novikov

variable {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c L R : ℝ}

/-- **Novikov's equation with a residual** `E ∈ L²(X)`:
`V = e^{iζ·} + Q_ζ(η U₀ V) + E` a.e. on `X`. (`E = 0` is `NovikovEq`.) -/
def NovikovResidual (k : ℝ) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (ζ : ComplexVec3)
    (b : OrthonormalBasis (Fin 3) ℝ R3) {c : ℝ} (hadm : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) (V E : L2X X) : Prop :=
  ∀ᵐ x ∂((volume : Measure R3).restrict X),
    V x = cgoPlaneWave ζ x + novikovQ k X η ζ b hadm hL (physTotal k hX hR hXsub η V) x + E x

/-- An exact solution has residual `0`. -/
theorem novikovResidual_zero_of_novikovEq (k : ℝ) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (hadm : FaddeevAdmissible ζ b c)
    (hL : 0 < L) {V : L2X X} (hV : NovikovEq k hX hR hXsub η ζ b hadm hL V) :
    NovikovResidual k hX hR hXsub η ζ b hadm hL V 0 := by
  filter_upwards [hV, Lp.coeFn_zero ℂ 2 ((volume : Measure R3).restrict X)] with x hx h0
  rw [h0, Pi.zero_apply, add_zero, ← hx]

/-- **INVERSE BOUND FOR NOVIKOV'S EQUATION.** Above the threshold, if `V` solves Novikov's
equation up to a residual `E`, then the physical total field `U₀ V` is within
`(1 + e^{2R‖Im ζ‖} q/(1-q)) ‖E‖` of the CGO wave `w` in `L²(X)`. No resolvent constant enters. -/
theorem norm_physTotal_sub_le_of_novikov_residual {k : ℝ} (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (hadm : FaddeevAdmissible ζ b c) (hL : 0 < L) (hRL : 2 * R < L)
    (hc : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < c) {V E : L2X X}
    (hV : NovikovResidual k hX hR hXsub η ζ b hadm hL V E) :
    eLpNorm (fun x => physTotal k hX hR hXsub η V x -
        cgoWaveR ζ b L (cgoRemainderG ζ b k hX η hadm hL) x) 2
        ((volume : Measure R3).restrict X) ≤
      ENNReal.ofReal (invConst R ζ (faddeevQ k L c η) * ‖E‖) := by
  have hU := memLp_physTotal k hX hR hXsub η V
  have h := norm_sub_cgoWaveR_le_of_faddeev_residual k hX hXsub η hadm hL hRL hc hU
    (Lp.memLp E) (by
      filter_upwards [physTotal_ls hX hR hXsub η hunit V, hV] with x h1 h2
      rw [h1, h2, novikovQ]
      ring)
  refine h.trans (le_of_eq ?_)
  have hq0 := faddeevQ_nonneg k η hL hadm.pos
  have hq1 := faddeevQ_lt_one k η hadm.pos hc
  rw [ENNReal.ofReal_mul (le_trans zero_le_one (one_le_invConst R ζ hq0 hq1)), Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top E)]

/-- **Lipschitz inverse:** two approximate solutions with residuals `E₁, E₂` have
`‖U₀ V₁ - U₀ V₂‖_{L²(X)} ≤ (1 + e^{2R‖Im ζ‖} q/(1-q)) (‖E₁‖ + ‖E₂‖)`. -/
theorem norm_physTotal_sub_physTotal_le_of_novikov_residual {k : ℝ} (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (hadm : FaddeevAdmissible ζ b c) (hL : 0 < L) (hRL : 2 * R < L)
    (hc : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < c) {V₁ V₂ E₁ E₂ : L2X X}
    (hV₁ : NovikovResidual k hX hR hXsub η ζ b hadm hL V₁ E₁)
    (hV₂ : NovikovResidual k hX hR hXsub η ζ b hadm hL V₂ E₂) :
    ‖physTotalCLM k hX hR hXsub η hunit V₁ - physTotalCLM k hX hR hXsub η hunit V₂‖ ≤
      invConst R ζ (faddeevQ k L c η) * (‖E₁‖ + ‖E₂‖) := by
  set w := cgoWaveR ζ b L (cgoRemainderG ζ b k hX η hadm hL)
  set C := invConst R ζ (faddeevQ k L c η)
  have hq0 := faddeevQ_nonneg k η hL hadm.pos
  have hq1 := faddeevQ_lt_one k η hadm.pos hc
  have hC0 : 0 ≤ C := le_trans zero_le_one (one_le_invConst R ζ hq0 hq1)
  have h1 := norm_physTotal_sub_le_of_novikov_residual hX hR hXsub η hunit hadm hL hRL hc hV₁
  have h2 := norm_physTotal_sub_le_of_novikov_residual hX hR hXsub η hunit hadm hL hRL hc hV₂
  have hae : ((physTotalCLM k hX hR hXsub η hunit V₁ - physTotalCLM k hX hR hXsub η hunit V₂ :
      L2X X) : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X]
      (fun x => physTotal k hX hR hXsub η V₁ x - w x) -
        (fun x => physTotal k hX hR hXsub η V₂ x - w x) := by
    filter_upwards [Lp.coeFn_sub (physTotalCLM k hX hR hXsub η hunit V₁)
      (physTotalCLM k hX hR hXsub η hunit V₂), physTotalCLM_ae k hX hR hXsub η hunit V₁,
      physTotalCLM_ae k hX hR hXsub η hunit V₂] with x h h1 h2
    rw [h, Pi.sub_apply, h1, h2, Pi.sub_apply]
    ring
  rw [Lp.norm_def, eLpNorm_congr_ae hae]
  have hsum := (eLpNorm_sub_le (μ := (volume : Measure R3).restrict X) (p := 2)
    (f := fun x => physTotal k hX hR hXsub η V₁ x - w x)
    (g := fun x => physTotal k hX hR hXsub η V₂ x - w x) (by norm_num)).trans
    (add_le_add h1 h2)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hsum
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hsum).trans (le_of_eq ?_)
  ring

/-- `‖pairCLM η‖ ≤ ‖η‖`. -/
theorem norm_pairCLM_le (η : LInfR3 X) : ‖pairCLM η‖ ≤ ‖η‖ :=
  LinearMap.mkContinuous₂_norm_le _ (norm_nonneg η) _

/-- **Value bound for every pairing.** If `V` solves Novikov's equation up to `E` and `V₀` solves
it exactly, then for every `μ'`,
`|wavePair μ' V - wavePair μ' V₀| ≤ ‖η‖ |X|^{1/2} e^{R‖Im μ'‖} (1 + e^{2R‖Im ζ‖} q/(1-q)) ‖E‖`. -/
theorem norm_wavePair_sub_le_of_novikov_residual {k : ℝ} (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (hadm : FaddeevAdmissible ζ b c) (hL : 0 < L) (hRL : 2 * R < L)
    (hc : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < c) {V V₀ E : L2X X}
    (hV : NovikovResidual k hX hR hXsub η ζ b hadm hL V E)
    (hV₀ : NovikovEq k hX hR hXsub η ζ b hadm hL V₀) (μ' : ComplexVec3) :
    ‖wavePair k hX hR hXsub η μ' V - wavePair k hX hR hXsub η μ' V₀‖ ≤
      ‖η‖ * (sqrtVol X * Real.exp (‖μ'.im‖ * R)) *
        (invConst R ζ (faddeevQ k L c η) * ‖E‖) := by
  have hD := norm_physTotal_sub_physTotal_le_of_novikov_residual hX hR hXsub η hunit hadm hL
    hRL hc hV (novikovResidual_zero_of_novikovEq k hX hR hXsub η hadm hL hV₀)
  rw [norm_zero, add_zero] at hD
  rw [wavePair_eq_pairCLM hX hR hXsub η hunit, wavePair_eq_pairCLM hX hR hXsub η hunit,
    ← map_sub]
  refine ((pairCLM η).le_opNorm₂ _ _).trans ?_
  exact mul_le_mul (mul_le_mul (norm_pairCLM_le η) (norm_cgoPlaneWaveL2_le hX hXsub μ')
    (norm_nonneg _) (norm_nonneg _)) hD (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (mul_nonneg (sqrtVol_nonneg X) (Real.exp_pos _).le))

/-- **HEADLINE (NS-3 at the level of Novikov's equation).** Passive or not, as long as
`1 - G₀ η` is invertible: at `ζ₂ = ζ₂(ξ, k, s)` above the threshold `s > L k² ‖η‖ / 2π`, if `V`
solves Novikov's equation up to a residual `E ∈ L²(X)`, then the value
`k² wavePair (-ζ₁) V = k² ∫_X e^{-iζ₁·x} η U₀ V` is within
`k² ‖η‖ |X|^{1/2} e^{R‖Im ζ₁‖} (1 + e^{2R‖Im ζ₂‖} q/(1-q)) ‖E‖` of the CGO datum
`t_η(ξ, k, s)`, `q = L k² ‖η‖ / (2π s)`. -/
theorem norm_cgoTransform_sub_le_of_novikov_residual {k : ℝ} (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (ξ : R3) {s : ℝ} (hs : 0 < s) (hL : 0 < L) (hRL : 2 * R < L)
    (hsbig : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s) {V E : L2X X}
    (hV : NovikovResidual k hX hR hXsub η (cgoVec2 ξ k s) (cgoFrame ξ)
      (admissible_cgoVec2 ξ k hs) hL V E) :
    ‖((k ^ 2 : ℝ) : ℂ) * wavePair k hX hR hXsub η (cgoVec1Neg ξ k s) V -
        cgoScatteringTransform hX hR hXsub k η ξ s hRL‖ ≤
      k ^ 2 * (‖η‖ * (sqrtVol X * Real.exp (‖(cgoVec1Neg ξ k s).im‖ * R)) *
        (invConst R (cgoVec2 ξ k s) (faddeevQ k L s η) * ‖E‖)) := by
  have hadm := admissible_cgoVec2 ξ k hs
  obtain ⟨⟨V₀, hV₀, -⟩, -⟩ := novikov_volume_equation hX hR hXsub η hunit hadm hL hRL hsbig
  rw [cgoScatteringTransform_eq_novikov hX hR hXsub η hunit ξ hs hL hRL hsbig V₀ hV₀]
  have h := norm_wavePair_sub_le_of_novikov_residual hX hR hXsub η hunit hadm hL hRL hsbig hV
    hV₀ (cgoVec1Neg ξ k s)
  change ‖((k ^ 2 : ℝ) : ℂ) * wavePair k hX hR hXsub η (cgoVec1Neg ξ k s) V -
      ((k ^ 2 : ℝ) : ℂ) * wavePair k hX hR hXsub η (cgoVec1Neg ξ k s) V₀‖ ≤ _
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end Novikov

end MathlibExt.Analysis.Scattering.NoisyHEquationInverseBound3D
