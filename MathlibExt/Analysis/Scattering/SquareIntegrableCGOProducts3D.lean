/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SquareIntegrableFaddeevRemainder3D

/-!
# Completeness of CGO products for square-integrable contrasts (3D)

Rung 4 of extending plane-wave uniqueness (#747) from bounded to square-integrable contrasts.
`CGOProductsCompleteness3D` proves that the products `u₂ u₁` of the two Faddeev CGO families of
bounded contrasts `η₁, η₂` are complete for bounded `f`. Here `η₁, η₂, f ∈ L²(ℝ³)` (only `1_X f`
and `1_X ηⱼ` enter), with the remainders of `SquareIntegrableFaddeevRemainder3D`.

## Route

`P(f; ξ, s) - 𝓕(1_X f)(ξ/2π) = L³ ∫ e q (h r₁ + h r₂ + h² r₁ r₂)` with `|e| = |h| = 1` and
`q = 1_X f ∘ Q_L ∈ L²(𝕋³)`. Cauchy–Schwarz on the torus and `|r₂| ≤ K₁` a.e. bound it by
`L³ ‖q‖₂ (‖r₁‖₂ + ‖r₂‖₂ + K₁ ‖r₁‖₂)`, and `‖rⱼ‖₂ ≤ K₂ L / (2 π s) → 0`.

## Main results

* `cgoRemainderL2`, `exists_norm_cgoRemainderL2_le`: the `L²` CGO remainder as a function of
  `(ζ, b, c)`, bounded by `K₁` a.e., of `L²` norm `≤ K₂ L / (2 π c)`, solving the periodic
  Faddeev equation, for all admissible `ζ` at level `c ≥ c₀(η, b)`.
* `cgoProductPairingL2`: the Sylvester–Uhlmann product pairing for `L²` data.
* **`norm_torusPairing_sub_fourier_le`**: the quantitative bound above, for any `r₁, r₂ ∈ L²(𝕋³)`
  with `|r₂| ≤ K` a.e.
* **`tendsto_cgoProductPairingL2_eq_fourier`**: `P(f; ξ, s) → 𝓕(1_X f)(ξ / 2π)` as `s → ∞`.
* **`indicator_ae_eq_zero_of_cgoProductsL2_orthogonal`**,
  **`indicator_ae_eq_of_cgoProductsL2_orthogonal`**:
  orthogonality to all CGO products forces `1_X f = 0`, resp. `1_X η₁ = 1_X η₂`, a.e.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.SquareIntegrableCGOProducts3D

open MeasureTheory FourierTransform Filter Topology UnitAddTorus
open scoped ENNReal ComplexConjugate RealInnerProductSpace

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND
open MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D
open MathlibExt.Analysis.Scattering.SquareIntegrableFaddeevRemainder3D

/-- As in `Mathlib.Analysis.Fourier.AddCircleMulti`, `ℝ / ℤ` carries the normalised Haar
measure. -/
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-! ### Section 1: the remainder as a function -/

section RemainderFun

open Classical in
/-- The `L²` CGO remainder: the solution with `ℓ¹` coefficients of the periodic Faddeev
equation `r = G_{ζ,b}(g + Q r)` when there is one (`0` otherwise). -/
def cgoRemainderL2 (k : ℝ) {X : Set R3} (hX : MeasurableSet X) (η : Lp ℂ 2 (volume : Measure R3))
    (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) {c : ℝ} (h : FaddeevAdmissible ζ b c)
    {L : ℝ} (hL : 0 < L) : L2Torus3 :=
  if H : ∃ r : l1Z3, synthL1 r = faddeevTorusOpG ζ b h hL (torusSourceL2 k hX η b hL +
      potMulL1 (torusContrastL2 k X η b L) (memLp_torusContrastL2 k hX η b hL) r) then
    synthL1 H.choose
  else 0

/-- **Bounds and equation for the `L²` CGO remainder.** For `η ∈ L²(ℝ³)`, a frame `b` and
`L > 0` there are `c₀ ≥ 1`, `K₁, K₂ ≥ 0` such that for every admissible `ζ` at level `c ≥ c₀`
with `ζ · ζ = k²`: `|r| ≤ K₁` a.e., `‖r‖₂ ≤ K₂ L / (2 π c)`, and `r = synthL1 r̂` for an
`ℓ¹` solution `r̂` of the periodic Faddeev equation. -/
theorem exists_norm_cgoRemainderL2_le (k : ℝ) {X : Set R3} (hX : MeasurableSet X)
    (η : Lp ℂ 2 (volume : Measure R3)) (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ}
    (hL : 0 < L) :
    ∃ c₀ K₁ K₂ : ℝ, 1 ≤ c₀ ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      ∀ (ζ : ComplexVec3) (c : ℝ) (h : FaddeevAdmissible ζ b c), c₀ ≤ c →
        cdot ζ ζ = (k : ℂ) ^ 2 →
        (∀ᵐ τ ∂torusMeasure3,
          ‖(cgoRemainderL2 k hX η ζ b h hL : UnitAddTorus (Fin 3) → ℂ) τ‖ ≤ K₁) ∧
        ‖cgoRemainderL2 k hX η ζ b h hL‖ ≤ K₂ * (L / (2 * Real.pi * c)) ∧
        ∃ r : l1Z3, cgoRemainderL2 k hX η ζ b h hL = synthL1 r ∧
          synthL1 r = faddeevTorusOpG ζ b h hL (torusSourceL2 k hX η b hL +
            potMulL1 (torusContrastL2 k X η b L) (memLp_torusContrastL2 k hX η b hL) r) := by
  obtain ⟨c₀, K₁, K₂, hc₀, hK₁, hK₂, hall⟩ := exists_cgoRemainderL2 k hX η b hL
  refine ⟨c₀, K₁, K₂, hc₀, hK₁, hK₂, fun ζ c h hc hζ => ?_⟩
  obtain ⟨r, hr, -, hrae, hr2, huniq⟩ := hall ζ c h hc hζ
  have H : ∃ r : l1Z3, synthL1 r = faddeevTorusOpG ζ b h hL (torusSourceL2 k hX η b hL +
      potMulL1 (torusContrastL2 k X η b L) (memLp_torusContrastL2 k hX η b hL) r) := ⟨r, hr⟩
  have hch : H.choose = r := huniq _ H.choose_spec
  have hdef : cgoRemainderL2 k hX η ζ b h hL = synthL1 r := by
    simp only [cgoRemainderL2, H, ↓reduceDIte, hch]
  rw [hdef]
  exact ⟨hrae, hr2, r, rfl, hr⟩

end RemainderFun

/-! ### Section 2: the product pairing and its quantitative limit -/

section Pairing

/-- **Sylvester–Uhlmann CGO product pairing for `L²` data:**
`P(f; ξ, s) = L³ ∫_{𝕋³} f(x) u₂(x) u₁(x) dτ`, `x = Q_L(τ)`, with `u₁` the `ζ₂`-CGO wave of `η₁`
and `u₂` the `-ζ₁`-CGO wave of `η₂` (`L²` remainders), in the box chart of `cgoFrame ξ`
(`L > 2R`; totalized to `0` for `s ≤ 0`). -/
def cgoProductPairingL2 {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (k : ℝ)
    (η₁ η₂ f : Lp ℂ 2 (volume : Measure R3)) (ξ : R3) (s : ℝ) {L : ℝ} (hRL : 2 * R < L) : ℂ :=
  if hs : 0 < s then
    have hL : 0 < L := by linarith
    ((L ^ 3 : ℝ) : ℂ) * ∫ τ,
      torusContrastL2 1 X f (cgoFrame ξ) L τ *
        cgoWave (cgoVec1Neg ξ k s) (cgoFrame ξ) L
          (cgoRemainderL2 k hX η₂ (cgoVec1Neg ξ k s) (cgoFrame ξ) (admissible_cgoVec1Neg ξ k hs) hL)
          τ *
        cgoWave (cgoVec2 ξ k s) (cgoFrame ξ) L
          (cgoRemainderL2 k hX η₁ (cgoVec2 ξ k s) (cgoFrame ξ) (admissible_cgoVec2 ξ k hs) hL) τ
      ∂torusMeasure3
  else 0

/-- **Quantitative CGO product asymptotics for `L²` data (3D).** For `f ∈ L²(ℝ³)`, any
`r₁, r₂ ∈ L²(𝕋³)` with `|r₂| ≤ K` a.e. and `q = 1_X f ∘ Q_L`,
`‖L³ ∫ q u₂ u₁ - 𝓕(1_X f)(ξ / 2π)‖ ≤ L³ ‖q‖₂ (‖r₁‖₂ + ‖r₂‖₂ + K ‖r₁‖₂)`. -/
theorem norm_torusPairing_sub_fourier_le {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k : ℝ) (f : Lp ℂ 2 (volume : Measure R3))
    (ξ : R3) (s : ℝ) {L : ℝ} (hRL : 2 * R < L) (hL : 0 < L) (r₁ r₂ : L2Torus3) {K : ℝ}
    (hK : 0 ≤ K) (hr₂K : ∀ᵐ τ ∂torusMeasure3, ‖r₂ τ‖ ≤ K) :
    ‖((L ^ 3 : ℝ) : ℂ) * (∫ τ, torusContrastL2 1 X f (cgoFrame ξ) L τ *
        cgoWave (cgoVec1Neg ξ k s) (cgoFrame ξ) L r₂ τ *
        cgoWave (cgoVec2 ξ k s) (cgoFrame ξ) L r₁ τ ∂torusMeasure3) -
        𝓕 (X.indicator (f : R3 → ℂ)) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
      L ^ 3 * l2Norm (torusContrastL2 1 X f (cgoFrame ξ) L) * (‖r₁‖ + ‖r₂‖ + K * ‖r₁‖) := by
  set b := cgoFrame ξ with hb
  have hXbox : X ⊆ boxSet b L := hXsub.trans (closedBall_subset_boxSet hRL b)
  set q : UnitAddTorus (Fin 3) → ℂ := torusContrastL2 1 X f b L with hqdef
  have hqL2 : MemLp q 2 torusMeasure3 := memLp_torusContrastL2 1 hX f b hL
  set qL : L2Torus3 := hqL2.toLp q with hqLdef
  have hqLq : (qL : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasure3] q := hqL2.coeFn_toLp
  have hqLn : ‖qL‖ = l2Norm q := by rw [hqLdef, Lp.norm_toLp]; rfl
  let e : UnitAddTorus (Fin 3) → ℂ := fun τ =>
    Complex.exp (-Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ))
  let hp : UnitAddTorus (Fin 3) → ℂ := fun τ => halfPhase b L (torusToBox b L τ)
  let g1 : UnitAddTorus (Fin 3) → ℂ := fun τ => e τ * q τ
  let gA : UnitAddTorus (Fin 3) → ℂ := fun τ => e τ * q τ * (hp τ * r₁ τ)
  let gB : UnitAddTorus (Fin 3) → ℂ := fun τ => e τ * q τ * (hp τ * r₂ τ)
  let gC : UnitAddTorus (Fin 3) → ℂ := fun τ => e τ * q τ * (hp τ * hp τ * (r₁ τ * r₂ τ))
  have hdef : (∫ τ, q τ * cgoWave (cgoVec1Neg ξ k s) b L r₂ τ *
        cgoWave (cgoVec2 ξ k s) b L r₁ τ ∂torusMeasure3) =
      ∫ τ, (g1 τ + gA τ + gB τ + gC τ) ∂torusMeasure3 := by
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    have hc := cgoPlaneWave_cgoVec1Neg_mul_cgoVec2 ξ k s (torusToBox b L τ)
    simp only [cgoWave, g1, gA, gB, gC, e, hp]
    linear_combination (q τ *
      (1 + halfPhase b L (torusToBox b L τ) * r₂ τ) *
      (1 + halfPhase b L (torusToBox b L τ) * r₁ τ)) * hc
  have he_meas : Measurable e :=
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul
        (Complex.continuous_ofReal.measurable.comp
          ((continuous_const.inner continuous_id).measurable.comp (measurable_torusToBox b L))))
  have he_norm : ∀ τ, ‖e τ‖ = 1 := fun τ => by
    have harg : -Complex.I * (⟪ξ, torusToBox b L τ⟫ : ℂ) =
        ((-⟪ξ, torusToBox b L τ⟫ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [e]
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hp_meas : Measurable hp := (measurable_halfPhase b L).comp (measurable_torusToBox b L)
  have hp_norm : ∀ τ, ‖hp τ‖ = 1 := fun τ => norm_halfPhase b L _
  have hq_meas : AEStronglyMeasurable q torusMeasure3 := hqL2.aestronglyMeasurable
  have heq_meas : AEStronglyMeasurable (fun τ => e τ * q τ) torusMeasure3 :=
    he_meas.aestronglyMeasurable.mul hq_meas
  have hr₁m := Lp.aestronglyMeasurable r₁
  have hr₂m := Lp.aestronglyMeasurable r₂
  have hqi : Integrable (fun τ => ‖q τ‖) torusMeasure3 := (hqL2.integrable one_le_two).norm
  have hw : ∀ r : L2Torus3, Integrable (fun τ => ‖qL τ‖ * ‖r τ‖) torusMeasure3 := fun r => by
    have := ((Lp.memLp qL).integrable_mul (Lp.memLp r)).norm
    simpa [norm_mul] using this
  obtain ⟨hg1i, -⟩ := integrable_and_norm_integral_le (g := g1) 1 hqi heq_meas (by
      filter_upwards with τ
      simp only [g1]
      rw [norm_mul, he_norm, one_mul])
  obtain ⟨hgAi, hgA⟩ := integrable_and_norm_integral_le (g := gA) 1 (hw r₁)
    (heq_meas.mul (hp_meas.aestronglyMeasurable.mul hr₁m)) (by
      filter_upwards [hqLq] with τ hτ
      simp only [gA]
      rw [norm_mul, norm_mul, norm_mul, he_norm, hp_norm, one_mul, one_mul, one_mul, hτ])
  obtain ⟨hgBi, hgB⟩ := integrable_and_norm_integral_le (g := gB) 1 (hw r₂)
    (heq_meas.mul (hp_meas.aestronglyMeasurable.mul hr₂m)) (by
      filter_upwards [hqLq] with τ hτ
      simp only [gB]
      rw [norm_mul, norm_mul, norm_mul, he_norm, hp_norm, one_mul, one_mul, one_mul, hτ])
  obtain ⟨hgCi, hgC⟩ := integrable_and_norm_integral_le (g := gC) K (hw r₁)
    (heq_meas.mul ((hp_meas.aestronglyMeasurable.mul hp_meas.aestronglyMeasurable).mul
      (hr₁m.mul hr₂m))) (by
      filter_upwards [hqLq, hr₂K] with τ hτ hτK
      simp only [gC]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, he_norm, hp_norm, one_mul, one_mul,
        one_mul, hτ]
      calc ‖q τ‖ * (‖r₁ τ‖ * ‖r₂ τ‖) ≤ ‖q τ‖ * (‖r₁ τ‖ * K) := by gcongr
        _ = K * (‖q τ‖ * ‖r₁ τ‖) := by ring)
  have hlead : ((L ^ 3 : ℝ) : ℂ) * ∫ τ, g1 τ ∂torusMeasure3 =
      𝓕 (X.indicator (f : R3 → ℂ)) ((2 * Real.pi)⁻¹ • ξ) := by
    let F : R3 → ℂ := fun x =>
      Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * X.indicator (f : R3 → ℂ) x
    have hFg1 : ∀ τ, g1 τ = F (torusToBox b L τ) := fun τ => by
      simp [g1, F, e, q, torusContrastL2]
    have hF_meas : AEStronglyMeasurable F ((volume : Measure R3).restrict (boxSet b L)) := by
      have h1 : AEStronglyMeasurable (X.indicator (f : R3 → ℂ)) (volume : Measure R3) :=
        (Lp.aestronglyMeasurable f).indicator hX
      have h2 : Measurable (fun x : R3 => Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))) :=
        Complex.continuous_exp.measurable.comp
          (measurable_const.mul
            (Complex.continuous_ofReal.measurable.comp
              (continuous_const.inner continuous_id).measurable))
      exact (h2.aestronglyMeasurable.mul h1).restrict
    simp_rw [hFg1]
    rw [integral_torusToBox b hL hF_meas]
    have hscale : ((L ^ 3 : ℝ) : ℂ) * ((L ^ 3)⁻¹ • ∫ x in boxSet b L, F x) =
        ∫ x in boxSet b L, F x := by
      rw [Complex.real_smul, ← mul_assoc]
      have hL3 : ((L ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos hL 3).ne'
      rw [Complex.ofReal_inv, mul_inv_cancel₀ hL3, one_mul]
    rw [hscale]
    have hbox_univ : ∫ x in boxSet b L, F x = ∫ x, F x := by
      rw [← integral_indicator (measurableSet_boxSet b L)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hbx : x ∈ boxSet b L
      · simp [hbx]
      · have hxX : x ∉ X := fun h => hbx (hXbox h)
        simp [hbx, F, hxX]
    rw [hbox_univ, Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [F]
    rw [smul_eq_mul]
    congr 2
    rw [real_inner_smul_right, real_inner_comm]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [h2pi]
  have hsplit : ((L ^ 3 : ℝ) : ℂ) * (∫ τ, q τ * cgoWave (cgoVec1Neg ξ k s) b L r₂ τ *
        cgoWave (cgoVec2 ξ k s) b L r₁ τ ∂torusMeasure3) -
        𝓕 (X.indicator (f : R3 → ℂ)) ((2 * Real.pi)⁻¹ • ξ) =
      ((L ^ 3 : ℝ) : ℂ) * (∫ τ, gA τ ∂torusMeasure3 + ∫ τ, gB τ ∂torusMeasure3 +
        ∫ τ, gC τ ∂torusMeasure3) := by
    rw [hdef, ← hlead,
      integral_add (f := fun τ => g1 τ + gA τ + gB τ) (by exact (hg1i.add hgAi).add hgBi) hgCi,
      integral_add (f := fun τ => g1 τ + gA τ) (by exact hg1i.add hgAi) hgBi,
      integral_add (f := g1) hg1i hgAi]
    ring
  have h₁ := integral_norm_mul_norm_le qL r₁
  have h₂ := integral_norm_mul_norm_le qL r₂
  have hq0 : 0 ≤ ‖qL‖ := norm_nonneg _
  rw [hsplit, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hL 3), ← hqLn]
  calc L ^ 3 * ‖∫ τ, gA τ ∂torusMeasure3 + ∫ τ, gB τ ∂torusMeasure3 + ∫ τ, gC τ ∂torusMeasure3‖
      ≤ L ^ 3 * (1 * ∫ τ, ‖qL τ‖ * ‖r₁ τ‖ ∂torusMeasure3 +
          1 * ∫ τ, ‖qL τ‖ * ‖r₂ τ‖ ∂torusMeasure3 +
          K * ∫ τ, ‖qL τ‖ * ‖r₁ τ‖ ∂torusMeasure3) := by
        gcongr
        exact (norm_add₃_le).trans (add_le_add_three hgA hgB hgC)
    _ ≤ L ^ 3 * (1 * (‖qL‖ * ‖r₁‖) + 1 * (‖qL‖ * ‖r₂‖) + K * (‖qL‖ * ‖r₁‖)) := by gcongr
    _ = L ^ 3 * ‖qL‖ * (‖r₁‖ + ‖r₂‖ + K * ‖r₁‖) := by ring

/-- **Sylvester–Uhlmann product limit for `L²` data (3D):** for ANY `η₁, η₂, f ∈ L²(ℝ³)`,
`P(f; ξ, s) → 𝓕(1_X f)(ξ / 2π)` as `s → ∞`. -/
theorem tendsto_cgoProductPairingL2_eq_fourier {X : Set R3} (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k : ℝ)
    (η₁ η₂ f : Lp ℂ 2 (volume : Measure R3)) (ξ : R3) {L : ℝ} (hRL : 2 * R < L) :
    Tendsto (fun s : ℝ => cgoProductPairingL2 hX hR k η₁ η₂ f ξ s hRL) atTop
      (𝓝 (𝓕 (X.indicator (f : R3 → ℂ)) ((2 * Real.pi)⁻¹ • ξ))) := by
  have hL : 0 < L := by linarith
  set b := cgoFrame ξ with hb
  obtain ⟨c₁, K₁₁, K₂₁, -, -, -, hall₁⟩ := exists_norm_cgoRemainderL2_le k hX η₁ b hL
  obtain ⟨c₂, K₁₂, K₂₂, -, hK₁₂, -, hall₂⟩ := exists_norm_cgoRemainderL2_le k hX η₂ b hL
  set A := L ^ 3 * l2Norm (torusContrastL2 1 X f b L) with hA
  have hA0 : 0 ≤ A := by have := l2Norm_nonneg (torusContrastL2 1 X f b L); positivity
  have hdec : Tendsto (fun s : ℝ => L / (2 * Real.pi * s)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_id.const_mul_atTop (show (0 : ℝ) < 2 * Real.pi by positivity))
  have hbound := (((hdec.const_mul K₂₁).add (hdec.const_mul K₂₂)).add
    ((hdec.const_mul K₂₁).const_mul K₁₂)).const_mul A
  simp only [add_zero, mul_zero] at hbound
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop c₁, eventually_ge_atTop c₂]
    with s hs hs₁ hs₂
  obtain ⟨-, hr₁, -⟩ := hall₁ (cgoVec2 ξ k s) s (admissible_cgoVec2 ξ k hs) hs₁
    (cdot_cgoVec2_self ξ k s)
  obtain ⟨hr₂ae, hr₂, -⟩ := hall₂ (cgoVec1Neg ξ k s) s (admissible_cgoVec1Neg ξ k hs) hs₂
    (cdot_cgoVec1Neg_self ξ k s)
  have hP : cgoProductPairingL2 hX hR k η₁ η₂ f ξ s hRL =
      ((L ^ 3 : ℝ) : ℂ) * (∫ τ, torusContrastL2 1 X f (cgoFrame ξ) L τ *
        cgoWave (cgoVec1Neg ξ k s) (cgoFrame ξ) L
          (cgoRemainderL2 k hX η₂ (cgoVec1Neg ξ k s) b (admissible_cgoVec1Neg ξ k hs) hL) τ *
        cgoWave (cgoVec2 ξ k s) (cgoFrame ξ) L
          (cgoRemainderL2 k hX η₁ (cgoVec2 ξ k s) b (admissible_cgoVec2 ξ k hs) hL) τ
        ∂torusMeasure3) := by
    simp only [cgoProductPairingL2, hs, ↓reduceDIte]
    rfl
  rw [hP]
  refine (norm_torusPairing_sub_fourier_le hX hXsub k f ξ s hRL hL _ _ hK₁₂ hr₂ae).trans ?_
  have hn₁ := norm_nonneg (cgoRemainderL2 k hX η₁ (cgoVec2 ξ k s) b (admissible_cgoVec2 ξ k hs) hL)
  rw [← hA]
  gcongr

end Pairing

/-! ### Section 3: completeness -/

section Completeness

/-- Fourier transform of an integrable, square-integrable function agrees a.e. with its `L²`
Fourier transform (same proof as the private lemma of `FaddeevCGOInversion3D`). -/
theorem fourier_ae_eq_L2_R3' {f : R3 → ℂ} (h₁ : Integrable f volume)
    (h₂ : MemLp f 2 volume) :
    𝓕 f =ᵐ[volume] (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure R3)) := by
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) h₁
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp _).locallyIntegrable (by norm_num))
  intro g hg hgc
  let φ := (hgc.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  have hflip : (innerₗ R3).flip = innerₗ R3 := by
    ext x y; exact real_inner_comm x y
  have hswap : ∫ x, 𝓕 f x * φ x = ∫ x, f x * (𝓕 φ) x := by
    have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (μ := (volume : Measure R3)) (ν := (volume : Measure R3)) (L := innerₗ R3)
      (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) h₁ φ.integrable
    rw [hflip] at h
    simp_rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    simpa only [ContinuousLinearMap.mul_apply', VectorFourier.fourierIntegral,
      innerₗ_apply_apply] using h
  have hd := congrArg (fun d : TemperedDistribution R3 ℂ => d φ)
    (Lp.fourier_toTemperedDistribution_eq (h₂.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply, smul_eq_mul]
    at hd
  calc (∫ x, g x • 𝓕 f x)
      = ∫ x, 𝓕 f x * φ x := by
        congr with x; rw [Complex.real_smul, mul_comm]; rfl
    _ = ∫ x, f x * 𝓕 φ x := hswap
    _ = ∫ x, 𝓕 φ x * h₂.toLp f x := by
        apply integral_congr_ae
        filter_upwards [h₂.coeFn_toLp] with x hx
        rw [hx, mul_comm]
    _ = ∫ x, g x • (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure R3)) x := by
        rw [hd]; simp only [Complex.real_smul]; rfl

theorem integrable_indicator_L2 {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (f : Lp ℂ 2 (volume : Measure R3)) :
    Integrable (X.indicator (f : R3 → ℂ)) (volume : Measure R3) := by
  have hXfin : volume X < ∞ := by
    calc volume X ≤ volume (Metric.closedBall (0 : R3) R) := measure_mono hXsub
      _ = ENNReal.ofReal (4 * Real.pi / 3 * R ^ 3) := volume_closedBall_R3 0 hR.le
      _ < ∞ := ENNReal.ofReal_lt_top
  have : IsFiniteMeasure ((volume : Measure R3).restrict X) := ⟨by simp [hXfin]⟩
  exact (integrable_indicator_iff hX).mpr (((Lp.memLp f).restrict X).integrable one_le_two)

/-- **Completeness of products of CGO solutions for `L²` data (3D):** if `f ∈ L²(ℝ³)` is
orthogonal to the products `u₂ u₁` of the `L²` CGO waves of `η₂, η₁` for every `ξ ∈ ℝ³` and all
large `s`, then `1_X f = 0` a.e. `η₁`, `η₂` are arbitrary in `L²`. -/
theorem indicator_ae_eq_zero_of_cgoProductsL2_orthogonal {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k : ℝ)
    (η₁ η₂ f : Lp ℂ 2 (volume : Measure R3)) {L : ℝ} (hRL : 2 * R < L)
    (horth : ∀ ξ : R3, ∀ᶠ s in atTop, cgoProductPairingL2 hX hR k η₁ η₂ f ξ s hRL = 0) :
    X.indicator (f : R3 → ℂ) =ᵐ[volume] 0 := by
  have hF : ∀ ζ : R3, 𝓕 (X.indicator (f : R3 → ℂ)) ζ = 0 := by
    intro ζ
    let ξ : R3 := (2 * Real.pi) • ζ
    have hζ : (2 * Real.pi)⁻¹ • ξ = ζ := by
      dsimp only [ξ]
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    have ht := tendsto_cgoProductPairingL2_eq_fourier hX hR hXsub k η₁ η₂ f ξ hRL
    have h0 : Tendsto (fun s : ℝ => cgoProductPairingL2 hX hR k η₁ η₂ f ξ s hRL) atTop
        (𝓝 0) :=
      tendsto_const_nhds.congr' (by filter_upwards [horth ξ] with s hs; rw [hs])
    rw [← hζ]
    exact tendsto_nhds_unique ht h0
  have h_int := integrable_indicator_L2 hX hR hXsub f
  have h_L2 : MemLp (X.indicator (f : R3 → ℂ)) 2 (volume : Measure R3) :=
    (Lp.memLp f).indicator hX.nullMeasurableSet
  have hLp_fourier : (𝓕 (h_L2.toLp (X.indicator (f : R3 → ℂ))) :
      Lp ℂ 2 (volume : Measure R3)) = 0 := by
    apply Lp.ext
    filter_upwards [fourier_ae_eq_L2_R3' h_int h_L2,
      Lp.coeFn_zero ℂ 2 (volume : Measure R3)] with ζ h1 h2
    rw [h2, ← h1, hF ζ]
    rfl
  have hLp : h_L2.toLp (X.indicator (f : R3 → ℂ)) = 0 :=
    (Lp.fourierTransformₗᵢ R3 ℂ).injective (by rw [map_zero]; exact hLp_fourier)
  filter_upwards [h_L2.coeFn_toLp, Lp.ext_iff.mp hLp,
    Lp.coeFn_zero ℂ 2 (volume : Measure R3)] with x hx1 hx2 hx3
  rw [← hx1, hx2, hx3]

/-- **Sylvester–Uhlmann uniqueness from orthogonality of CGO products, `L²` data (3D):** if
`∫_X (η₁ - η₂) u₂ u₁ = 0` for the `L²` CGO waves for every `ξ` and all large `s`, then
`1_X η₁ = 1_X η₂` a.e. -/
theorem indicator_ae_eq_of_cgoProductsL2_orthogonal {X : Set R3} (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k : ℝ)
    (η₁ η₂ : Lp ℂ 2 (volume : Measure R3)) {L : ℝ} (hRL : 2 * R < L)
    (horth : ∀ ξ : R3, ∀ᶠ s in atTop,
      cgoProductPairingL2 hX hR k η₁ η₂ (η₁ - η₂) ξ s hRL = 0) :
    X.indicator (η₁ : R3 → ℂ) =ᵐ[volume] X.indicator (η₂ : R3 → ℂ) := by
  have h0 := indicator_ae_eq_zero_of_cgoProductsL2_orthogonal hX hR hXsub k η₁ η₂ _ hRL horth
  filter_upwards [h0, Lp.coeFn_sub η₁ η₂] with x hx hsub
  by_cases hxX : x ∈ X
  · simp only [Set.indicator_of_mem hxX] at hx ⊢
    rw [hsub, Pi.sub_apply, Pi.zero_apply] at hx
    exact sub_eq_zero.mp hx
  · simp only [Set.indicator_of_notMem hxX]

end Completeness

end MathlibExt.Analysis.Scattering.SquareIntegrableCGOProducts3D
