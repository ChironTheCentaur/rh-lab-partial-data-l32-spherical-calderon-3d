/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SquareIntegrablePropertyC3D

/-!
# CGO limit formula with a rate for square-integrable contrasts (3D)

Clause 4 of `physical_diffraction_tomography_3D` (`FaddeevCGOInversion3D`) recovers a bounded
contrast as a limit: `k⁻² t_η(ξ, s) → 𝓕(1_X η)(ξ / 2π)` with an explicit `O(s⁻¹)` rate, where
`t_η` is the Faddeev–Hähner CGO scattering transform `cgoScatteringTransform` (typed on
`L^∞(X)`). Here `η ∈ L²(ℝ³)`.

`cgoScatteringTransformL2` is main's formula verbatim with two substitutions: the contrast
`torusContrastFun k η` becomes `torusContrastL2 k X η` (the same function `k² 1_X η ∘ Q_L`), and
the Neumann-series remainder becomes the `L²` remainder `cgoRemainderL2` of #766.

## Route

`k⁻² t_η(ξ, s)` is the `L²` CGO product pairing (`SquareIntegrableCGOProducts3D`) with `f = η`,
second remainder `0` and first remainder `r = cgoRemainderL2`, so
`norm_torusPairing_sub_fourier_le` gives `‖k⁻² t - 𝓕(1_X η)(ξ/2π)‖ ≤ L³ ‖q‖₂ ‖r‖₂`, and
`‖r‖₂ ≤ K₂ L / (2 π s)` for `s ≥ c₀` (`exists_norm_cgoRemainderL2_le`).

## Main results

* `cgoScatteringTransformL2`, `cgoScatteringTransformL2_eq_pairing`.
* **`exists_norm_cgoScatteringTransformL2_sub_fourier_le`:** for every `η ∈ L²` and `ξ` there are
  `c₀, C` with `‖k⁻² t_η(ξ, s) - 𝓕(1_X η)(ξ/2π)‖ ≤ C / s` for all `s ≥ c₀`.
* **`tendsto_cgoScatteringTransformL2_eq_fourier`:** `k⁻² t_η(ξ, s) → 𝓕(1_X η)(ξ/2π)`.
* **`physical_diffraction_tomography_3D_L2`:** capstone clauses 1-4 for passive `L²` contrasts
  in one statement (clause 5 of `physical_diffraction_tomography_3D` is already stated on `L²`).

## Scope

Unlike main's clause 4, the constants `c₀, C` are not explicit and depend on `ξ` (through the
frame `cgoFrame ξ` in `exists_cgoRemainderL2`). No identification of `cgoScatteringTransformL2`
with `cgoScatteringTransform` for bounded `η` is proved here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.SquareIntegrableCGOInversion3D

open MeasureTheory FourierTransform Filter Topology Metric Set

open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D
open MathlibExt.Analysis.Scattering.SquareIntegrableFaddeevRemainder3D
open MathlibExt.Analysis.Scattering.SquareIntegrableCGOProducts3D
open MathlibExt.Analysis.Scattering.SquareIntegrablePropertyC3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D

variable {X : Set R3} {R : ℝ}

/-! ### Section 1: the transform -/

section Transform

/-- **The Faddeev–Hähner CGO scattering transform of an `L²` contrast:** main's
`cgoScatteringTransform` with `torusContrastL2` and the `L²` remainder `cgoRemainderL2`. -/
def cgoScatteringTransformL2 (hX : MeasurableSet X) (hR : 0 < R) (k : ℝ)
    (η : Lp ℂ 2 (volume : Measure R3)) (ξ : R3) (s : ℝ) {L : ℝ} (hRL : 2 * R < L) : ℂ :=
  if hs : 0 < s then
    have hL : 0 < L := by linarith
    ((L ^ 3 : ℝ) : ℂ) * ∫ τ,
      Complex.exp (-Complex.I * evalR (cgoVec1 ξ k s) (torusToBox (cgoFrame ξ) L τ)) *
        torusContrastL2 k X η (cgoFrame ξ) L τ *
        (Complex.exp (Complex.I * evalR (cgoVec2 ξ k s) (torusToBox (cgoFrame ξ) L τ)) *
          (1 + halfPhase (cgoFrame ξ) L (torusToBox (cgoFrame ξ) L τ) *
            cgoRemainderL2 k hX η (cgoVec2 ξ k s) (cgoFrame ξ) (admissible_cgoVec2 ξ k hs) hL τ))
      ∂torusMeasure3
  else 0

/-- `k⁻² t_η(ξ, s)` is the `L²` CGO product pairing integral with `f = η`, second remainder `0`
and first remainder `cgoRemainderL2`. -/
theorem cgoScatteringTransformL2_eq_pairing (hX : MeasurableSet X) (hR : 0 < R) {k : ℝ}
    (hk : k ≠ 0) (η : Lp ℂ 2 (volume : Measure R3)) (ξ : R3) {s : ℝ} (hs : 0 < s) {L : ℝ}
    (hL : 0 < L) (hRL : 2 * R < L) :
    ((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformL2 hX hR k η ξ s hRL =
      ((L ^ 3 : ℝ) : ℂ) * ∫ τ, torusContrastL2 1 X η (cgoFrame ξ) L τ *
        cgoWave (cgoVec1Neg ξ k s) (cgoFrame ξ) L 0 τ *
        cgoWave (cgoVec2 ξ k s) (cgoFrame ξ) L
          (cgoRemainderL2 k hX η (cgoVec2 ξ k s) (cgoFrame ξ) (admissible_cgoVec2 ξ k hs) hL) τ
      ∂torusMeasure3 := by
  have hk2 : ((k ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hk)
  simp only [cgoScatteringTransformL2, hs, ↓reduceDIte]
  set r := cgoRemainderL2 k hX η (cgoVec2 ξ k s) (cgoFrame ξ) (admissible_cgoVec2 ξ k hs) hL
  have hpt : ∀ᵐ τ ∂torusMeasure3,
      Complex.exp (-Complex.I * evalR (cgoVec1 ξ k s) (torusToBox (cgoFrame ξ) L τ)) *
        torusContrastL2 k X η (cgoFrame ξ) L τ *
        (Complex.exp (Complex.I * evalR (cgoVec2 ξ k s) (torusToBox (cgoFrame ξ) L τ)) *
          (1 + halfPhase (cgoFrame ξ) L (torusToBox (cgoFrame ξ) L τ) * r τ)) =
      ((k ^ 2 : ℝ) : ℂ) * (torusContrastL2 1 X η (cgoFrame ξ) L τ *
        cgoWave (cgoVec1Neg ξ k s) (cgoFrame ξ) L 0 τ *
        cgoWave (cgoVec2 ξ k s) (cgoFrame ξ) L r τ) := by
    filter_upwards [Lp.coeFn_zero ℂ 2 torusMeasure3] with τ h0
    have h1 : cgoPlaneWave (cgoVec1Neg ξ k s) (torusToBox (cgoFrame ξ) L τ) =
        Complex.exp (-Complex.I * evalR (cgoVec1 ξ k s) (torusToBox (cgoFrame ξ) L τ)) := by
      unfold cgoPlaneWave cgoVec1Neg
      rw [evalR_negVec]
      ring_nf
    simp only [cgoWave, h0, Pi.zero_apply, mul_zero, add_zero, mul_one, h1, torusContrastL2]
    unfold cgoPlaneWave
    push_cast
    ring
  rw [integral_congr_ae hpt, integral_const_mul]
  field_simp

end Transform

/-! ### Section 2: the rate and the limit -/

section Rate

/-- **`L²` Fourier limit of the CGO transform with an `O(s⁻¹)` rate (3D).** For every `η ∈ L²(ℝ³)`,
`k ≠ 0`, box `L > 2R` and `ξ`, there are `c₀ ≥ 1` and `C ≥ 0` with
`‖k⁻² t_η(ξ, s) - 𝓕(1_X η)(ξ / 2π)‖ ≤ C / s` for every `s ≥ c₀`. -/
theorem exists_norm_cgoScatteringTransformL2_sub_fourier_le (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {k : ℝ} (hk : k ≠ 0)
    (η : Lp ℂ 2 (volume : Measure R3)) (ξ : R3) {L : ℝ} (hRL : 2 * R < L) :
    ∃ c₀ C : ℝ, 1 ≤ c₀ ∧ 0 ≤ C ∧ ∀ s : ℝ, c₀ ≤ s →
      ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformL2 hX hR k η ξ s hRL -
          𝓕 (X.indicator (η : R3 → ℂ)) ((2 * Real.pi)⁻¹ • ξ)‖ ≤ C / s := by
  have hL : 0 < L := by linarith
  obtain ⟨c₀, K₁, K₂, hc₀, -, hK₂, hall⟩ := exists_norm_cgoRemainderL2_le k hX η (cgoFrame ξ) hL
  set q := l2Norm (torusContrastL2 1 X η (cgoFrame ξ) L)
  have hq : 0 ≤ q := l2Norm_nonneg _
  refine ⟨c₀, L ^ 3 * q * (K₂ * (L / (2 * Real.pi))), hc₀, by positivity, fun s hs => ?_⟩
  have hs0 : 0 < s := by linarith
  obtain ⟨-, hr2, -⟩ := hall _ s (admissible_cgoVec2 ξ k hs0) hs (cdot_cgoVec2_self ξ k s)
  have hbound := norm_torusPairing_sub_fourier_le hX hXsub k η ξ s hRL hL
    (cgoRemainderL2 k hX η (cgoVec2 ξ k s) (cgoFrame ξ) (admissible_cgoVec2 ξ k hs0) hL) 0
    le_rfl (by
      filter_upwards [Lp.coeFn_zero ℂ 2 torusMeasure3] with τ h0
      rw [h0, Pi.zero_apply, norm_zero])
  rw [cgoScatteringTransformL2_eq_pairing hX hR hk η ξ hs0 hL hRL]
  refine hbound.trans ?_
  rw [norm_zero, add_zero, zero_mul, add_zero]
  have hr2' : ‖cgoRemainderL2 k hX η (cgoVec2 ξ k s) (cgoFrame ξ) (admissible_cgoVec2 ξ k hs0) hL‖
      ≤ K₂ * (L / (2 * Real.pi)) / s := by
    refine hr2.trans (le_of_eq ?_)
    field_simp
  calc L ^ 3 * q * ‖cgoRemainderL2 k hX η (cgoVec2 ξ k s) (cgoFrame ξ)
        (admissible_cgoVec2 ξ k hs0) hL‖
      ≤ L ^ 3 * q * (K₂ * (L / (2 * Real.pi)) / s) :=
        mul_le_mul_of_nonneg_left hr2' (by positivity)
    _ = L ^ 3 * q * (K₂ * (L / (2 * Real.pi))) / s := by ring

/-- **Fourier limit of the `L²` CGO transform (3D):**
`k⁻² t_η(ξ, s) → 𝓕(1_X η)(ξ / 2π)` as `s → ∞`, for every `η ∈ L²(ℝ³)` and `k ≠ 0`. -/
theorem tendsto_cgoScatteringTransformL2_eq_fourier (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {k : ℝ} (hk : k ≠ 0)
    (η : Lp ℂ 2 (volume : Measure R3)) (ξ : R3) {L : ℝ} (hRL : 2 * R < L) :
    Tendsto (fun s : ℝ => ((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformL2 hX hR k η ξ s hRL)
      atTop (𝓝 (𝓕 (X.indicator (η : R3 → ℂ)) ((2 * Real.pi)⁻¹ • ξ))) := by
  obtain ⟨c₀, C, hc₀, -, hrate⟩ :=
    exists_norm_cgoScatteringTransformL2_sub_fourier_le hX hR hXsub hk η ξ hRL
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun s : ℝ => C / s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop c₀] with s hs
  exact hrate s hs

end Rate

/-! ### Section 3: the capstone for passive square-integrable contrasts -/

section Capstone

/-- **PHYSICAL DIFFRACTION TOMOGRAPHY IN 3D, SQUARE-INTEGRABLE PASSIVE MEDIA.** Uniqueness plus a
limit formula for the `η`-built `t_η`; not a closed-form reconstruction from measured data.
Clauses 1-4 of `physical_diffraction_tomography_3D` for passive `η ∈ L²(X)`, plane-wave data at
one `k > 0`, with no boundedness, smallness or non-resonance hypothesis:
1. forward problem: unique total field (`IsUnit` from #749);
2. plane-wave far fields determine the contrast;
3. they determine the `L²` CGO data (remainders, hence the transform `cgoScatteringTransformL2`);
4. limit formula `k⁻² t_η(ξ, s) → 𝓕(1_X η)(ξ/2π)` with an `O(s⁻¹)` rate. -/
theorem physical_diffraction_tomography_3D_L2 {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L) :
    -- 1. Forward problem
    (∀ η : SupportedL2 X hX, IsPassiveL2 η → ∀ θ : R3, ‖θ‖ = 1 →
      ∃! u : LInfR3 X, u = incidentPlaneWave k θ X + helmholtzVolumeBilin k hX hR hXsub η u) ∧
    -- 2. Uniqueness from plane-wave far fields
    (∀ η₁ η₂ : SupportedL2 X hX, IsPassiveL2 η₁ → IsPassiveL2 η₂ →
      SamePlaneWaveDataL2 k hX hR hXsub η₁ η₂ → η₁ = η₂) ∧
    -- 3. Plane-wave data determine the L² CGO scattering transform
    (∀ η₁ η₂ : SupportedL2 X hX, IsPassiveL2 η₁ → IsPassiveL2 η₂ →
      SamePlaneWaveDataL2 k hX hR hXsub η₁ η₂ → ∀ (ξ : R3) (s : ℝ),
        cgoScatteringTransformL2 hX hR k (η₁ : L2R 3) ξ s hRL =
          cgoScatteringTransformL2 hX hR k (η₂ : L2R 3) ξ s hRL) ∧
    -- 4. Fourier limit of the (η-built) CGO transform with an O(1/s) rate
    (∀ (η : SupportedL2 X hX) (ξ : R3),
      Tendsto (fun s : ℝ =>
          ((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformL2 hX hR k (η : L2R 3) ξ s hRL)
        atTop (𝓝 (𝓕 (X.indicator ((η : L2R 3) : R3 → ℂ)) ((2 * Real.pi)⁻¹ • ξ))) ∧
      ∃ c₀ C : ℝ, 1 ≤ c₀ ∧ 0 ≤ C ∧ ∀ s : ℝ, c₀ ≤ s →
        ‖((k ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformL2 hX hR k (η : L2R 3) ξ s hRL -
            𝓕 (X.indicator ((η : L2R 3) : R3 → ℂ)) ((2 * Real.pi)⁻¹ • ξ)‖ ≤ C / s) := by
  refine ⟨fun η hp θ hθ => ((physical_diffraction_tomography_3D hk hX hR hXsub hRL).1
      η hp θ hθ).1,
    fun η₁ η₂ hp₁ hp₂ hdata =>
      planeWave_farField_uniqueness_of_passive_L2 hk hX hR hXsub η₁ η₂ hp₁ hp₂ hdata,
    fun η₁ η₂ hp₁ hp₂ hdata ξ s => ?_,
    fun η ξ => ⟨tendsto_cgoScatteringTransformL2_eq_fourier hX hR hXsub hk.ne' _ ξ hRL,
      exists_norm_cgoScatteringTransformL2_sub_fourier_le hX hR hXsub hk.ne' _ ξ hRL⟩⟩
  obtain rfl := planeWave_farField_uniqueness_of_passive_L2 hk hX hR hXsub η₁ η₂ hp₁ hp₂ hdata
  rfl

end Capstone

end MathlibExt.Analysis.Scattering.SquareIntegrableCGOInversion3D
