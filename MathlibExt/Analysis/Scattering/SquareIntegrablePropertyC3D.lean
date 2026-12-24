/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SquareIntegrableRungeDual3D
public import MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D

/-!
# Ramm's Property C and plane-wave uniqueness for square-integrable contrasts (3D)

Rung 6 (last) of extending plane-wave uniqueness (#747) from bounded to square-integrable
contrasts. `RungeDensityPropertyC3D.rammPropertyC_holds` proves Ramm's Property C for bounded
non-resonant contrasts against bounded `f`. Here `η₁, η₂, f ∈ L²(X)` (`SupportedL2 X hX`).

## Route

As in the bounded case: apply the dual Runge lemma (`SquareIntegrableRungeDual3D`, R5) twice to
move orthogonality from `u₂^ω f u₁^θ` to `w₂ f w₁` (`w_j` the CGO waves with the `L²`
remainders of #766), then conclude with completeness of `L²` CGO products
(`indicator_ae_eq_zero_of_cgoProductsL2_orthogonal`, R4). The one new ingredient is that
`f w₁ ∈ L²(X)` for `f ∈ L²(X)`: the `L²` remainder is bounded a.e. (`K₁` of R3), so the CGO wave
is bounded on `X` (`ae_norm_cgoWaveR_le`).

## Main results

* `RammPropertyCL2`, **`rammPropertyCL2_holds`**: Property C against `f ∈ L²(X)`, for every pair of
  non-resonant contrasts in `L²(X)` at `k > 0`.
* **`planeWave_farField_uniqueness_L2`**: two non-resonant `L²` contrasts with equal plane-wave
  far fields on `S² × S²` at one `k > 0` coincide.
* **`planeWave_farField_uniqueness_of_passive_L2`**: the same for passive `L²` contrasts, with
  non-resonance from `ForwardFieldExistencePassiveL23DND` (#749): no extra hypothesis.
* **`physical_planeWave_uniqueness_3D_L2`**: capstone clauses 2-3 of
  `physical_diffraction_tomography_3D` for passive `L²` contrasts: (2) the plane-wave data
  determine the contrast; (3) they determine every `L²` CGO remainder, hence every CGO wave and
  every `L²` CGO product pairing.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.SquareIntegrablePropertyC3D

open MeasureTheory Filter Topology Metric Set

open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D
open MathlibExt.Analysis.Scattering.SquareIntegrableCGORemainder3D
open MathlibExt.Analysis.Scattering.SquareIntegrableFaddeevRemainder3D
open MathlibExt.Analysis.Scattering.SquareIntegrableCGOProducts3D
open MathlibExt.Analysis.Scattering.SquareIntegrableRungeDual3D
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.RellichVolumePotential3DND

variable {X : Set R3} {hX : MeasurableSet X} {R : ℝ}

/-! ### Section 1: helpers -/

section Helpers

/-- An `X`-supported `L²` function vanishing a.e. on `X` is zero. -/
theorem supportedL2_eq_zero_of_indicator (f : SupportedL2 X hX)
    (h0 : X.indicator ((f : L2R 3) : R3 → ℂ) =ᵐ[volume] 0) : f = 0 := by
  have hP := spatialProj_apply_of_mem_supportedL2 X hX f
  have hL : (f : L2R 3) = 0 := by
    apply Lp.ext
    filter_upwards [spatialProj_coeFn X hX (f : L2R 3), h0, Lp.coeFn_zero ℂ 2
      (volume : Measure R3)] with y h1 h2 h3
    rw [← hP, h1, h2, h3]
  exact Subtype.ext hL

/-- Every `F ∈ L²(X)` is represented on `X` by an element of `SupportedL2 X hX`. -/
theorem exists_supportedL2_ae_eq (hX : MeasurableSet X) {F : R3 → ℂ}
    (hF : MemLp F 2 ((volume : Measure R3).restrict X)) :
    ∃ g : SupportedL2 X hX, ∀ᵐ y ∂((volume : Measure R3).restrict X), (g : L2R 3) y = F y := by
  refine ⟨supportedOf hX _ (memLp_indicator_of_restrict hX hF) (indicator_notMem_eq_zero _),
    ?_⟩
  filter_upwards [ae_restrict_of_ae (supportedOf_coeFn hX _ (memLp_indicator_of_restrict hX hF)
    (indicator_notMem_eq_zero _)), ae_restrict_mem hX] with y h1 hyX
  rw [h1, Set.indicator_of_mem hyX]

/-- **The CGO wave of an a.e.-bounded remainder is bounded on `X`:**
`|w| ≤ e^{|Im ζ| R} (1 + K)` a.e. on `X` when `|r| ≤ K` a.e. on `𝕋³`. -/
theorem ae_norm_cgoWaveR_le (hX : MeasurableSet X) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (ζ : ComplexVec3)
    {b : OrthonormalBasis (Fin 3) ℝ R3} {L : ℝ} (hL : 0 < L) (hRL : 2 * R < L) (r : L2Torus3)
    {K : ℝ} (hrK : ∀ᵐ τ ∂torusMeasure3, ‖r τ‖ ≤ K) :
    ∀ᵐ y ∂((volume : Measure R3).restrict X),
      ‖cgoWaveR ζ b L r y‖ ≤ Real.exp (‖ζ.im‖ * R) * (1 + K) := by
  have hXbox : X ⊆ boxSet b L := hXsub.trans (closedBall_subset_boxSet hRL b)
  have hbox : ∀ᵐ y ∂((volume : Measure R3).restrict (boxSet b L)),
      ‖r (boxToTorus b L y)‖ ≤ K := (quasiMeasurePreserving_boxToTorus hL).ae hrK
  have hX' : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖r (boxToTorus b L y)‖ ≤ K :=
    ae_restrict_of_ae_restrict_of_subset hXbox hbox
  filter_upwards [hX', ae_restrict_mem hX] with y hy hyX
  have hE := norm_cgoPlaneWave_le_of_mem hXsub ζ hyX
  have h1 : ‖1 + halfPhase b L y * r (boxToTorus b L y)‖ ≤ 1 + K := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_halfPhase, one_mul]
    linarith
  rw [cgoWaveR, norm_mul]
  exact mul_le_mul hE h1 (norm_nonneg _) (Real.exp_pos _).le

end Helpers

/-! ### Section 2: Property C for square-integrable contrasts -/

section PropertyC

/-- **Ramm's Property C against `L²` functions:** products `u₂^ω u₁^θ` of the physical total
fields of `η₁, η₂` are complete in `L²(X)`. -/
def RammPropertyCL2 (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η₁ η₂ : SupportedL2 X hX) : Prop :=
  ∀ f : SupportedL2 X hX, (∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
    ∫ y in X, totalField k hX hR hXsub η₂ ω y *
      ((f : L2R 3) y * totalField k hX hR hXsub η₁ θ y) = 0) → f = 0

/-- The `L²` CGO product pairing of `f` is the integral over `X` of `f w₂ w₁`. -/
theorem cgoProductPairingL2_eq_integral (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k : ℝ) (η₁ η₂ : L2R 3)
    (f : SupportedL2 X hX) (ξ : R3) {s : ℝ} (hs : 0 < s) {L : ℝ} (hL : 0 < L)
    (hRL : 2 * R < L) :
    cgoProductPairingL2 hX hR k η₁ η₂ (f : L2R 3) ξ s hRL =
      ∫ y in X, (f : L2R 3) y *
        cgoWaveR (cgoVec1Neg ξ k s) (cgoFrame ξ) L
          (cgoRemainderL2 k hX η₂ (cgoVec1Neg ξ k s) (cgoFrame ξ)
            (admissible_cgoVec1Neg ξ k hs) hL) y *
        cgoWaveR (cgoVec2 ξ k s) (cgoFrame ξ) L
          (cgoRemainderL2 k hX η₁ (cgoVec2 ξ k s) (cgoFrame ξ)
            (admissible_cgoVec2 ξ k hs) hL) y := by
  simp only [cgoProductPairingL2, hs, ↓reduceDIte]
  set r₁ := cgoRemainderL2 k hX η₁ (cgoVec2 ξ k s) (cgoFrame ξ) (admissible_cgoVec2 ξ k hs) hL
  set r₂ := cgoRemainderL2 k hX η₂ (cgoVec1Neg ξ k s) (cgoFrame ξ)
    (admissible_cgoVec1Neg ξ k hs) hL
  have hXbox : X ⊆ boxSet (cgoFrame ξ) L := hXsub.trans (closedBall_subset_boxSet hRL _)
  have hL3 : ((L ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos hL 3).ne'
  have hw₁ := (memLp_cgoWaveR hX hXsub (cgoVec2 ξ k s) (b := cgoFrame ξ) hL hRL r₁)
  have hw₂ := (memLp_cgoWaveR hX hXsub (cgoVec1Neg ξ k s) (b := cgoFrame ξ) hL hRL r₂)
  have hpt : ∀ τ, torusContrastL2 1 X (f : L2R 3) (cgoFrame ξ) L τ *
      cgoWave (cgoVec1Neg ξ k s) (cgoFrame ξ) L r₂ τ *
      cgoWave (cgoVec2 ξ k s) (cgoFrame ξ) L r₁ τ =
      X.indicator (fun y => (f : L2R 3) y * cgoWaveR (cgoVec1Neg ξ k s) (cgoFrame ξ) L r₂ y *
        cgoWaveR (cgoVec2 ξ k s) (cgoFrame ξ) L r₁ y) (torusToBox (cgoFrame ξ) L τ) := by
    intro τ
    rw [← cgoWaveR_torusToBox _ hL, ← cgoWaveR_torusToBox _ hL]
    by_cases hx : torusToBox (cgoFrame ξ) L τ ∈ X
    · simp only [torusContrastL2, Set.indicator_of_mem hx]
      push_cast; ring
    · simp only [torusContrastL2, Set.indicator_of_notMem hx]
      ring
  simp_rw [hpt]
  rw [integral_torusToBox (cgoFrame ξ) hL (f := X.indicator (fun y => (f : L2R 3) y *
      cgoWaveR (cgoVec1Neg ξ k s) (cgoFrame ξ) L r₂ y *
        cgoWaveR (cgoVec2 ξ k s) (cgoFrame ξ) L r₁ y))
      (aestronglyMeasurable_indicator_box hX hXbox
      ((((Lp.aestronglyMeasurable (f : L2R 3)).restrict).mul hw₂.aestronglyMeasurable).mul
        hw₁.aestronglyMeasurable)),
    setIntegral_indicator hX, Set.inter_eq_right.mpr hXbox, Complex.real_smul, ← mul_assoc,
    Complex.ofReal_inv, mul_inv_cancel₀ hL3, one_mul]

/-- **Two Runge steps:** if `∫_X u₂^ω f u₁^θ = 0` for all unit `θ, ω`, the dual Runge lemma for
`η₁` (orthogonality of `L²(X)` functions to `u₁^θ` passes to `w₁`), the same for `η₂`, and
`|w₁| ≤ B` a.e. on `X`, then `∫_X f w₂ w₁ = 0`. -/
theorem integral_mul_cgoWaves_eq_zero (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k : ℝ) (η₁ η₂ : SupportedL2 X hX)
    (f : SupportedL2 X hX)
    (hf : ∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
      ∫ y in X, totalField k hX hR hXsub η₂ ω y *
        ((f : L2R 3) y * totalField k hX hR hXsub η₁ θ y) = 0)
    {w₁ w₂ : R3 → ℂ} (hw₁ : MemLp w₁ 2 ((volume : Measure R3).restrict X))
    {B : ℝ} (hw₁B : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖w₁ y‖ ≤ B)
    (hR₁ : ∀ g : SupportedL2 X hX, (∀ θ : R3, ‖θ‖ = 1 →
      ∫ y in X, (g : L2R 3) y * totalField k hX hR hXsub η₁ θ y = 0) →
      ∫ y in X, (g : L2R 3) y * w₁ y = 0)
    (hR₂ : ∀ g : SupportedL2 X hX, (∀ θ : R3, ‖θ‖ = 1 →
      ∫ y in X, (g : L2R 3) y * totalField k hX hR hXsub η₂ θ y = 0) →
      ∫ y in X, (g : L2R 3) y * w₂ y = 0) :
    ∫ y in X, (f : L2R 3) y * w₂ y * w₁ y = 0 := by
  have hfL2 : MemLp (fun y => (f : L2R 3) y) 2 ((volume : Measure R3).restrict X) :=
    (Lp.memLp (f : L2R 3)).restrict X
  -- Step A: for each `ω`, orthogonality passes from `u₁^θ` to `w₁`
  have hA : ∀ ω : R3, ‖ω‖ = 1 →
      ∫ y in X, (f : L2R 3) y * totalField k hX hR hXsub η₂ ω y * w₁ y = 0 := by
    intro ω hω
    obtain ⟨gω, hgω⟩ := exists_supportedL2_ae_eq hX (memLp_mul_of_bound hfL2
      (Lp.aestronglyMeasurable (totalField k hX hR hXsub η₂ ω))
      (ae_norm_le_LInfR3_norm (totalField k hX hR hXsub η₂ ω)))
    have hcore := hR₁ gω fun θ hθ => by
      rw [← hf θ ω hθ hω]
      refine integral_congr_ae ?_
      filter_upwards [hgω] with y h1
      rw [h1]; ring
    rw [← hcore]
    refine integral_congr_ae ?_
    filter_upwards [hgω] with y h1
    rw [h1]; ring
  -- Step B: orthogonality passes from `u₂^ω` to `w₂`
  obtain ⟨g', hg'⟩ := exists_supportedL2_ae_eq hX
    (memLp_mul_of_bound hfL2 hw₁.aestronglyMeasurable hw₁B)
  have hB := hR₂ g' fun ω hω => by
    rw [← hA ω hω]
    refine integral_congr_ae ?_
    filter_upwards [hg'] with y h1
    rw [h1]; ring
  rw [← hB]
  refine integral_congr_ae ?_
  filter_upwards [hg'] with y h1
  rw [h1]; ring

/-- **Ramm's Property C for square-integrable contrasts (3D), proved.** For `η₁, η₂ ∈ L²(X)`,
both non-resonant at `k > 0`, a function `f ∈ L²(X)` with `∫_X u₂^ω f u₁^θ = 0` for all
`θ, ω ∈ S²` vanishes. -/
theorem rammPropertyCL2_holds {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η₁ η₂ : SupportedL2 X hX)
    (hunit₁ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η₁))
    (hunit₂ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η₂)) :
    RammPropertyCL2 k hX hR hXsub η₁ η₂ := by
  intro f hf
  have hRL : 2 * R < 2 * R + 1 := by linarith
  have hL : 0 < 2 * R + 1 := by linarith
  refine supportedL2_eq_zero_of_indicator f
    (indicator_ae_eq_zero_of_cgoProductsL2_orthogonal hX hR hXsub k (η₁ : L2R 3) (η₂ : L2R 3)
      (f : L2R 3) hRL fun ξ => ?_)
  obtain ⟨c₁, -, hc₁⟩ :=
    exists_integral_mul_cgoWaveR_cgoRemainderL2_eq_zero hk hR hXsub η₁ hunit₁ (cgoFrame ξ) hL hRL
  obtain ⟨c₂, -, hc₂⟩ :=
    exists_integral_mul_cgoWaveR_cgoRemainderL2_eq_zero hk hR hXsub η₂ hunit₂ (cgoFrame ξ) hL hRL
  obtain ⟨c₃, K₁, K₂, -, hK₁, -, hall⟩ :=
    exists_norm_cgoRemainderL2_le k hX (η₁ : L2R 3) (cgoFrame ξ) hL
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop c₁, eventually_ge_atTop c₂,
    eventually_ge_atTop c₃] with s hs hs₁ hs₂ hs₃
  rw [cgoProductPairingL2_eq_integral hX hR hXsub k _ _ f ξ hs hL hRL]
  obtain ⟨hr₁K, -⟩ := hall _ s (admissible_cgoVec2 ξ k hs) hs₃ (cdot_cgoVec2_self ξ k s)
  exact integral_mul_cgoWaves_eq_zero hX hR hXsub k η₁ η₂ f hf
    (memLp_cgoWaveR hX hXsub _ hL hRL _)
    (ae_norm_cgoWaveR_le hX hXsub _ hL hRL _ hr₁K)
    (fun g hg => hc₁ g hg _ s _ hs₁ (cdot_cgoVec2_self ξ k s))
    (fun g hg => hc₂ g hg _ s _ hs₂ (cdot_cgoVec1Neg_self ξ k s))

end PropertyC

/-! ### Section 3: plane-wave uniqueness and the capstone clauses for `L²` contrasts -/

section Uniqueness

/-- Two square-integrable contrasts have the **same plane-wave far-field data** at `k`. -/
def SamePlaneWaveDataL2 (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η₁ η₂ : SupportedL2 X hX) : Prop :=
  ∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
    farFieldAmplitude3D k η₁ (totalField k hX hR hXsub η₁ θ) ω =
      farFieldAmplitude3D k η₂ (totalField k hX hR hXsub η₂ θ) ω

/-- **Plane-wave far-field uniqueness for square-integrable contrasts (3D):** two contrasts in
`L²(X)`, both non-resonant at one `k > 0`, with equal plane-wave far-field patterns `A(ω; θ)`
for all `θ, ω ∈ S²`, coincide. -/
theorem planeWave_farField_uniqueness_L2 {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η₁ η₂ : SupportedL2 X hX)
    (hunit₁ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η₁))
    (hunit₂ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η₂))
    (hdata : SamePlaneWaveDataL2 k hX hR hXsub η₁ η₂) : η₁ = η₂ :=
  sub_eq_zero.mp (rammPropertyCL2_holds hk hX hR hXsub η₁ η₂ hunit₁ hunit₂ (η₁ - η₂)
    fun θ ω hθ hω =>
      planeWave_orthogonality_of_farField_eq hk.ne' hR hXsub η₁ η₂ hunit₁ hunit₂ hdata
        θ ω hθ hω)

/-- **Plane-wave far-field uniqueness for passive square-integrable contrasts (3D):** two
contrasts in `L²(X)` with `Im η ≥ 0` a.e. and equal plane-wave far fields at one `k > 0`
coincide. No boundedness, smallness or non-resonance hypothesis. -/
theorem planeWave_farField_uniqueness_of_passive_L2 {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η₁ η₂ : SupportedL2 X hX) (hp₁ : IsPassiveL2 η₁) (hp₂ : IsPassiveL2 η₂)
    (hdata : SamePlaneWaveDataL2 k hX hR hXsub η₁ η₂) : η₁ = η₂ :=
  planeWave_farField_uniqueness_L2 hk hX hR hXsub η₁ η₂
    (ForwardFieldExistencePassiveL23DND.isUnit_one_sub_helmholtzVolumeBilin_of_passive hX hk hR
      hXsub η₁ hp₁)
    (ForwardFieldExistencePassiveL23DND.isUnit_one_sub_helmholtzVolumeBilin_of_passive hX hk hR
      hXsub η₂ hp₂) hdata

/-- **Capstone clauses 2-3 for passive square-integrable contrasts (3D).** At one `k > 0`, for
passive `η₁, η₂ ∈ L²(X)`:
(2) equal plane-wave far fields force `η₁ = η₂`;
(3) equal plane-wave far fields determine the CGO data: the `L²` CGO remainders of `η₁, η₂`
coincide for every frame, admissible `ζ` and box `L`, hence so do the CGO product pairings
`cgoProductPairingL2` against every `f ∈ L²`. -/
theorem physical_planeWave_uniqueness_3D_L2 {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {L : ℝ} (hRL : 2 * R < L) :
    -- 2. Uniqueness: plane-wave far fields at one k determine a passive L² contrast
    (∀ η₁ η₂ : SupportedL2 X hX, IsPassiveL2 η₁ → IsPassiveL2 η₂ →
      SamePlaneWaveDataL2 k hX hR hXsub η₁ η₂ → η₁ = η₂) ∧
    -- 3. Plane-wave data determine the L² CGO data
    (∀ η₁ η₂ : SupportedL2 X hX, IsPassiveL2 η₁ → IsPassiveL2 η₂ →
      SamePlaneWaveDataL2 k hX hR hXsub η₁ η₂ →
      (∀ (ζ : ComplexVec3) (b : OrthonormalBasis (Fin 3) ℝ R3) (c : ℝ)
        (hadm : FaddeevAdmissible ζ b c) (hL : 0 < L),
        cgoRemainderL2 k hX (η₁ : L2R 3) ζ b hadm hL =
          cgoRemainderL2 k hX (η₂ : L2R 3) ζ b hadm hL) ∧
      ∀ (f : L2R 3) (ξ : R3) (s : ℝ),
        cgoProductPairingL2 hX hR k (η₁ : L2R 3) (η₁ : L2R 3) f ξ s hRL =
          cgoProductPairingL2 hX hR k (η₂ : L2R 3) (η₂ : L2R 3) f ξ s hRL) := by
  refine ⟨fun η₁ η₂ hp₁ hp₂ hdata =>
    planeWave_farField_uniqueness_of_passive_L2 hk hX hR hXsub η₁ η₂ hp₁ hp₂ hdata,
    fun η₁ η₂ hp₁ hp₂ hdata => ?_⟩
  obtain rfl := planeWave_farField_uniqueness_of_passive_L2 hk hX hR hXsub η₁ η₂ hp₁ hp₂ hdata
  exact ⟨fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

end Uniqueness

end MathlibExt.Analysis.Scattering.SquareIntegrablePropertyC3D
