/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PassiveNonResonanceRewiring3DND
public import MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND
public import MathlibExt.Analysis.Scattering.ZeroHypTwoPhaseUndampedWitness3D
public import MathlibExt.Analysis.Scattering.SpatialArrayDampedHelmholtzZeroHypND

/-!
# Passive Non-Resonance at Complex Wavenumber, and the Last Four Rewired Files

PR #750 replaced the non-resonance hypothesis `IsUnit (1 - G η)` by passivity of the contrast in
13 of the 17 `Scattering` files, using link 1 (real wavenumber). This file treats the other four.

## Core result (complex wavenumber `k + i γ`)

* **`isUnit_one_sub_dampedHelmholtzVolumeBilin3D_of_passive`**: for every `k > 0`, every
  damping `γ > 0`, every frequency `ω : ℝ` and every passive contrast `η ∈ SupportedL2 X hX`
  (`0 ≤ Im η` a.e. on `X`, no bound), the damped outgoing operator
  `u ↦ ω² G_{γ - i k} ⋆ (1_X η u)` satisfies `IsUnit (1 - V)` on `L^∞(X)`.

Proof (no PDE, no Rellich, no unique continuation): a fixed point `u = V u` gives the source
`f = 1_X η u ∈ L²(ℝ³)` with `u = ω² (H f)|_X`, `H = (-Δ - (k + i γ)²)⁻¹`. Then
`Re ⟨f, (-i ω²) H f⟩ = ∫_X -Im η |u|² ≤ 0` (passivity), while by Plancherel it equals
`∫ ω² Im s(ξ) |f̂(ξ)|²` with `Im s = 2 k γ / |4π²|ξ|² - (k + i γ)²|² > 0`. So `f̂ = 0`, `f = 0`,
`u = 0`. Invertibility follows from the Fredholm alternative: `V = a ∘ b` through `L²(X)` with
`b ∘ a` Hilbert–Schmidt (kernel `ω² η(x) G(x - y)`, dominated by the Coulomb kernel).

## Per file

* `DampedHelmholtz3DAccretiveContinuationND`: `exists_distortedBorn_leftInv_..._of_passive`
  (the `hunit` hypothesis is replaced by passivity) and
  `dampedHelmholtz3D_passive_oracleFree_beyondBorn_continuation` (the absorbing `η = i σ` of the
  original is generalised to every passive `L²` contrast).
* `ZeroHypTwoPhaseUndampedWitness3D`: `isUnit_one_sub_dampedAbsorptionVolumeBilin3D_of_passive`
  — every passive contrast is non-resonant along the WHOLE limiting-absorption family `γ ≥ 0`
  (any `ω` when `γ > 0`, `ω = k` at `γ = 0`), so the `IsUnit` conclusions of Theorems 1A/1B hold
  with the smallness hypothesis `hball` replaced by passivity (the resolvent bounds are not
  recovered).
* `LippmannSchwingerFredholmResonances3DND`: `not_mem_lsResonanceSet_of_passive`: a passive
  bounded contrast has NO resonance `w` with `Re w > 0`, `Im w ≥ 0` (real axis by link 1, open
  quadrant by the Plancherel argument above). The generic operator lemmas of that file carry no
  physical hypothesis and are left as they are.
* `SpatialArrayDampedHelmholtzZeroHypND`:
  `multiDetector_dampedHelmholtz3D_passive_nonResonance_leftInv`: the non-resonance and left
  inverse along `ω ∈ [0, 1]` for every passive bounded contrast (the original needs `η = i σ`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Complex Filter Topology Set Metric FourierTransform
open scoped ENNReal ComplexConjugate

open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BornCGOHybridTomographyND
open MathlibExt.Analysis.Scattering.AccretiveHilbertNonResonanceContinuationND
open MathlibExt.Analysis.Scattering.DampedHelmholtz3DAccretiveContinuationND
open MathlibExt.Analysis.Scattering.LippmannSchwingerFredholmResonances3DND
open MathlibExt.Analysis.Scattering.ForwardFieldFredholmReduction3DND
open MathlibExt.Analysis.Scattering.DistortedBornBeyondRadiusTomographyND
open MathlibExt.Analysis.Scattering.MultiFrequencyBeyondBornContinuationND
open MathlibExt.Analysis.Scattering.FiniteDimGalerkinMultiFreqContinuationND
open MathlibExt.Analysis.Scattering.AdaptiveMultiFreqDiscrepancyContinuationND
open MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND
open MathlibExt.Analysis.Scattering.MultiAngleDampedHelmholtzZeroHypND
open MathlibExt.Analysis.Scattering.SpatialArrayDampedHelmholtzZeroHypND

namespace MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND

/-! ## Section 1: Plancherel identity and strict positivity for the damped symbol -/

section Plancherel

variable {k γ : ℝ} (hk : 0 < k) (hγ : 0 < γ)

/-- Multiplication by the damped symbol on the Fourier side. -/
def dampedSymbolOp : L2R 3 →L[ℂ] L2R 3 :=
  mulBoundedL2Op (dampedHelmholtzSymbol k γ)
    (continuous_dampedHelmholtzSymbol hγ).aestronglyMeasurable
    (by positivity : 0 ≤ (2 * k * γ)⁻¹)
    (Eventually.of_forall (norm_dampedHelmholtzSymbol_le hk hγ))

include hk in
theorem ae_re_inner_fourier_smul_eq (z : ℂ) (u : L2R 3) :
    (fun ξ : R3 => (inner ℂ ((𝓕 u : L2R 3) ξ)
        ((z • dampedSymbolOp hk hγ (𝓕 u) : L2R 3) ξ)).re) =ᵐ[volume]
      fun ξ => (z * dampedHelmholtzSymbol k γ ξ).re * ‖(𝓕 u : L2R 3) ξ‖ ^ 2 := by
  filter_upwards [Lp.coeFn_smul z (dampedSymbolOp hk hγ (𝓕 u)),
    mulBoundedL2Op_coeFn (dampedHelmholtzSymbol k γ)
      (continuous_dampedHelmholtzSymbol hγ).aestronglyMeasurable
      (by positivity : 0 ≤ (2 * k * γ)⁻¹)
      (Eventually.of_forall (norm_dampedHelmholtzSymbol_le hk hγ)) (𝓕 u)] with ξ hsmul hM
  simp only [hsmul, Pi.smul_apply, smul_eq_mul, RCLike.inner_apply]
  rw [show dampedSymbolOp hk hγ (𝓕 u) = mulBoundedL2Op (dampedHelmholtzSymbol k γ)
      (continuous_dampedHelmholtzSymbol hγ).aestronglyMeasurable
      (by positivity : 0 ≤ (2 * k * γ)⁻¹)
      (Eventually.of_forall (norm_dampedHelmholtzSymbol_le hk hγ)) (𝓕 u) from rfl, hM]
  have hcm : (𝓕 u : L2R 3) ξ * (starRingEnd ℂ) ((𝓕 u : L2R 3) ξ) =
      (((‖(𝓕 u : L2R 3) ξ‖ ^ 2 : ℝ) : ℂ)) := by
    rw [mul_comm, Complex.conj_mul']
    push_cast
    ring
  have heq : z * (dampedHelmholtzSymbol k γ ξ * (𝓕 u : L2R 3) ξ) *
      (starRingEnd ℂ) ((𝓕 u : L2R 3) ξ) =
      (z * dampedHelmholtzSymbol k γ ξ) * (((‖(𝓕 u : L2R 3) ξ‖ ^ 2 : ℝ) : ℂ)) := by
    rw [← hcm]
    ring
  rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- **Plancherel:** `Re ⟨u, (z • H) u⟩ = ∫ Re (z s(ξ)) |û(ξ)|²`. -/
theorem re_inner_smul_dampedHelmholtzFourierOp3D_eq (z : ℂ) (u : L2R 3) :
    (inner ℂ u ((z • dampedHelmholtzFourierOp3D hk hγ) u)).re =
      ∫ ξ : R3, (z * dampedHelmholtzSymbol k γ ξ).re * ‖(𝓕 u : L2R 3) ξ‖ ^ 2 := by
  rw [smul_apply,
    ← Lp.inner_fourier_eq u (z • dampedHelmholtzFourierOp3D hk hγ u),
    FourierTransform.fourier_smul, fourier_dampedHelmholtzFourierOp3D hk hγ u, L2.inner_def,
    ← Complex.reCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (L2.integrable_inner _ _)]
  exact integral_congr_ae (ae_re_inner_fourier_smul_eq hk hγ z u)

/-- **Strict positivity:** if `Re (z s(ξ)) > 0` for every `ξ ≠ 0` and
`Re ⟨u, (z • H) u⟩ ≤ 0`, then `u = 0`. -/
theorem eq_zero_of_re_inner_smul_nonpos (z : ℂ)
    (hz : ∀ ξ : R3, ξ ≠ 0 → 0 < (z * dampedHelmholtzSymbol k γ ξ).re) (u : L2R 3)
    (hu : (inner ℂ u ((z • dampedHelmholtzFourierOp3D hk hγ) u)).re ≤ 0) : u = 0 := by
  have hae := ae_re_inner_fourier_smul_eq hk hγ z u
  have hre0 := Complex.reCLM.integrable_comp
    (L2.integrable_inner (𝓕 u : L2R 3) (z • dampedSymbolOp hk hγ (𝓕 u)))
  have hre : Integrable (fun ξ : R3 => (inner ℂ ((𝓕 u : L2R 3) ξ)
      ((z • dampedSymbolOp hk hγ (𝓕 u) : L2R 3) ξ)).re) volume := hre0
  have hint : Integrable
      (fun ξ : R3 => (z * dampedHelmholtzSymbol k γ ξ).re * ‖(𝓕 u : L2R 3) ξ‖ ^ 2) volume :=
    hre.congr hae
  have hne : ∀ᵐ ξ ∂(volume : Measure R3), ξ ∉ ({0} : Set R3) :=
    (Set.countable_singleton (0 : R3)).ae_notMem volume
  have hnn : 0 ≤ᵐ[volume]
      fun ξ : R3 => (z * dampedHelmholtzSymbol k γ ξ).re * ‖(𝓕 u : L2R 3) ξ‖ ^ 2 := by
    filter_upwards [hne] with ξ hξ
    exact mul_nonneg (hz ξ hξ).le (sq_nonneg _)
  have h0 : ∫ ξ : R3, (z * dampedHelmholtzSymbol k γ ξ).re * ‖(𝓕 u : L2R 3) ξ‖ ^ 2 = 0 :=
    le_antisymm (by rw [← re_inner_smul_dampedHelmholtzFourierOp3D_eq hk hγ z u]; exact hu)
      (integral_nonneg_of_ae hnn)
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp h0
  have hF : (𝓕 u : L2R 3) = 0 := by
    apply Lp.ext
    filter_upwards [hzero, hne, Lp.coeFn_zero ℂ 2 (volume : Measure R3)] with ξ h hξ h0
    rw [h0, Pi.zero_apply]
    rcases mul_eq_zero.mp h with h1 | h1
    · exact absurd h1 (hz ξ hξ).ne'
    · exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1)
  apply (Lp.fourierTransformₗᵢ R3 ℂ).injective
  change 𝓕 u = 𝓕 (0 : L2R 3)
  rw [hF]
  exact ((Lp.fourierTransformₗᵢ R3 ℂ).map_zero).symm

/-- **Passivity side:** if `f = 1_X η g` and `z (H f) = -i g` on `X`, with `Im η ≥ 0` on `X`,
then `Re ⟨f, (z • H) f⟩ = ∫_X -Im η |g|² ≤ 0`. -/
theorem re_inner_smul_nonpos_of_passive {X : Set R3} (hX : MeasurableSet X) (z : ℂ)
    (f : L2R 3) (ηf g : R3 → ℂ)
    (hpas : ∀ᵐ x ∂((volume : Measure R3).restrict X), 0 ≤ (ηf x).im)
    (hf : (f : R3 → ℂ) =ᵐ[volume] X.indicator fun x => ηf x * g x)
    (hAf : ∀ᵐ x ∂((volume : Measure R3).restrict X),
      z * (dampedHelmholtzFourierOp3D hk hγ f : R3 → ℂ) x = -I * g x) :
    (inner ℂ f ((z • dampedHelmholtzFourierOp3D hk hγ) f)).re ≤ 0 := by
  rw [smul_apply, L2.inner_def, ← Complex.reCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (L2.integrable_inner _ _)]
  refine integral_nonpos_of_ae ?_
  filter_upwards [hf, (ae_restrict_iff' hX).mp hpas, (ae_restrict_iff' hX).mp hAf,
    Lp.coeFn_smul z (dampedHelmholtzFourierOp3D hk hγ f)] with x h1 h2 h3 h4
  simp only [Complex.reCLM_apply, RCLike.inner_apply, Pi.zero_apply, h4, Pi.smul_apply,
    smul_eq_mul, h1]
  by_cases hx : x ∈ X
  · rw [Set.indicator_of_mem hx, h3 hx]
    have hη := h2 hx
    simp only [map_mul, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
    nlinarith [mul_nonneg hη (sq_nonneg (g x).re), mul_nonneg hη (sq_nonneg (g x).im)]
  · rw [Set.indicator_of_notMem hx]
    simp

end Plancherel

/-! ## Section 2: the damped operator restricted to `X` is the Fourier operator -/

section DampedCore

variable {k γ R : ℝ} (hk : 0 < k) (hγ : 0 < γ) {X : Set R3} (hX : MeasurableSet X)
  (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)

include hX in
theorem ae_norm_indicator_LInfR3_le (η : LInfR3 X) :
    ∀ᵐ x ∂(volume : Measure R3), ‖X.indicator (η : R3 → ℂ) x‖ ≤ ‖η‖ := by
  have hres : ∀ᵐ x ∂((volume : Measure R3).restrict X), ‖(η : R3 → ℂ) x‖ ≤ ‖η‖ :=
    ae_norm_le_norm_LInfR3 η
  filter_upwards [(ae_restrict_iff' hX).mp hres] with x hx
  by_cases hmem : x ∈ X
  · rw [Set.indicator_of_mem hmem]; exact hx hmem
  · rw [Set.indicator_of_notMem hmem, norm_zero]; exact norm_nonneg η

include hk in
/-- For `f` supported in `X`, the potential `L²(ℝ³) → L^∞(X)` agrees on `X` with the
Fourier-side operator `H = (-Δ - (k + i γ)²)⁻¹`. -/
theorem dampedHelmholtzL2ToLInfOp_ae_eq_fourierOp (f : L2R 3) (hf : spatialProj X hX f = f) :
    (dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR hXsub f : R3 → ℂ)
      =ᵐ[(volume : Measure R3).restrict X] (dampedHelmholtzFourierOp3D hk hγ f : R3 → ℂ) := by
  have hmeas : AEStronglyMeasurable (X.indicator (oneLInf X : R3 → ℂ)) volume :=
    (aestronglyMeasurable_indicator_iff hX).mpr (Lp.aestronglyMeasurable _)
  have hbd := ae_norm_indicator_LInfR3_le hX (oneLInf X)
  have hsc := scatteredSource_comp_dampedHelmholtzL2ToLInf_eq hk hγ hX hR hXsub (oneLInf X)
    hmeas hbd
  have hf' := congrArg (fun T : L2R 3 →L[ℂ] L2R 3 => (T f : R3 → ℂ)) hsc
  simp only [ContinuousLinearMap.comp_apply, hf] at hf'
  have h1 := ae_restrict_of_ae (s := X) (scatteredSourceOp_coeFn 0 0 hX
    (lInfToSupportedL2ND hX hR hXsub (oneLInf X)) (dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR
      hXsub f))
  have h2 := ae_restrict_of_ae (s := X) (mulBoundedL2Op_coeFn _ hmeas (norm_nonneg _) hbd
    (dampedHelmholtzFourierOp3D hk hγ f))
  filter_upwards [h1, h2, ae_restrict_mem hX,
    PassiveNonResonanceRewiring3DND.ae_eq_lInfToSupportedL2ND hX hR hXsub (oneLInf X),
    oneLInf_coeFn X] with x h1 h2 hx he ho
  have hx' := congrFun hf' x
  rw [h1, h2, scatteredSourceFun, Set.indicator_of_mem hx, Set.indicator_of_mem hx, he, ho] at hx'
  simpa [planeWaveFun] using hx'

include hk in
/-- **Uniqueness for the damped operator, every passive `L²` contrast:** `u = V u ⇒ u = 0`. -/
theorem eq_zero_of_dampedHelmholtzVolumeBilin3D_apply_eq (ω : ℝ) (η : SupportedL2 X hX)
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im) (u : LInfR3 X)
    (hu : dampedHelmholtzVolumeBilin3D (k := k) hγ hX hR hXsub ω η u = u) : u = 0 := by
  rw [dampedHelmholtzVolumeBilin3D_apply] at hu
  set f := scatteredSourceOp 0 0 hX η u with hf_def
  rcases eq_or_ne ω 0 with rfl | hω
  · rw [← hu]; simp
  have hfun : (f : R3 → ℂ) =ᵐ[volume] X.indicator fun x => (η : L2R 3) x * u x := by
    filter_upwards [scatteredSourceOp_coeFn 0 0 hX η u] with x hx
    rw [hx, scatteredSourceFun]
    congr 1
    funext y
    simp [planeWaveFun]
  have hfX : spatialProj X hX f = f := by
    apply Lp.ext
    filter_upwards [spatialProj_coeFn X hX f, hfun] with x h1 h2
    rw [h1]
    by_cases hx : x ∈ X
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, h2, Set.indicator_of_notMem hx]
  have hω2 : (0 : ℝ) < ω ^ 2 := by positivity
  have hsm := Lp.coeFn_smul ((ω ^ 2 : ℝ) : ℂ) (dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR hXsub f)
  rw [hu] at hsm
  have hf0 : f = 0 := by
    refine eq_zero_of_re_inner_smul_nonpos hk hγ (-I * ((ω ^ 2 : ℝ) : ℂ)) (fun ξ _ => ?_) f ?_
    · rw [mul_comm (-I) _, mul_assoc, Complex.re_ofReal_mul]
      exact mul_pos hω2 (neg_I_mul_dampedHelmholtzSymbol_re_pos hk hγ ξ)
    · refine re_inner_smul_nonpos_of_passive hk hγ hX _ f (η : L2R 3) (u : R3 → ℂ) hpas hfun ?_
      filter_upwards [dampedHelmholtzL2ToLInfOp_ae_eq_fourierOp hk hγ hX hR hXsub f hfX, hsm]
        with x h1 h2
      rw [h2, Pi.smul_apply, smul_eq_mul, h1]
      ring
  rw [← hu, hf0, map_zero, smul_zero]

end DampedCore

/-! ## Section 3: Fredholm alternative for the damped operator -/

section DampedFredholm

variable {k γ R : ℝ} (hγ : 0 < γ) {X : Set R3} (hX : MeasurableSet X)
  (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)

/-- The damped potential `(a f)(x) = ω² ∫_X G_{γ - i k}(x - y) f(y) dy : L²(X) →L[ℂ] L^∞(X)`. -/
def dampedPotOp (ω : ℝ) : Lp ℂ 2 (volX X) →L[ℂ] LInfR3 X :=
  (((ω ^ 2 : ℝ) : ℂ) • dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR hXsub).comp
    ((SupportedL2 X hX).subtypeL.comp (extOp hX))

theorem dampedPotOp_coeFn (ω : ℝ) (f : Lp ℂ 2 (volX X)) :
    ∀ᵐ x ∂volX X, dampedPotOp (k := k) hγ hX hR hXsub ω f x =
      ((ω ^ 2 : ℝ) : ℂ) * ∫ y in X, dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) * f y := by
  set g : L2R 3 := ((extOp hX f : SupportedL2 X hX) : L2R 3)
  filter_upwards [Lp.coeFn_smul ((ω ^ 2 : ℝ) : ℂ) (dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR
      hXsub g), dampedHelmholtzL2ToLInfOp_coeFn (k := k) hγ hX hR hXsub g] with x h1 h2
  change ((((ω ^ 2 : ℝ) : ℂ) • dampedHelmholtzL2ToLInfOp (k := k) hγ hX hR hXsub g : LInfR3 X) :
    R3 → ℂ) x = _
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, dampedHelmholtzL2ToLInfRaw]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [extOp_coeFn_restrict hX f] with y hy
  rw [hy]

/-- **Factorization through `L²(X)`:** `V = a ∘ b_η`. -/
theorem dampedHelmholtzVolumeBilin3D_eq_comp (ω : ℝ) (η : SupportedL2 X hX) :
    dampedHelmholtzVolumeBilin3D (k := k) hγ hX hR hXsub ω η =
      (dampedPotOp (k := k) hγ hX hR hXsub ω).comp (mulOp hX η) := by
  ext1 u
  rw [dampedHelmholtzVolumeBilin3D_apply, ContinuousLinearMap.comp_apply]
  have hsrc : scatteredSourceOp 0 0 hX η u =
      ((extOp hX (mulOp hX η u) : SupportedL2 X hX) : L2R 3) := by
    apply Lp.ext
    filter_upwards [scatteredSourceOp_coeFn 0 0 hX η u, extOp_coeFn hX (mulOp hX η u),
      (ae_restrict_iff' hX).mp (mulOp_coeFn hX η u)] with x h1 h2 h3
    rw [h1, h2, scatteredSourceFun]
    by_cases hx : x ∈ X
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h3 hx]
      simp [planeWaveFun]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  rw [hsrc]
  rfl

/-- The kernel `ω² η(x) G_{γ - i k}(x - y)` of `b_η ∘ a`. -/
def dampedKernelFun (ω : ℝ) (η : SupportedL2 X hX) (p : R3 × R3) : ℂ :=
  ((ω ^ 2 : ℝ) : ℂ) * (η : L2R 3) p.1 * dampedGreen3D (dampedHelmholtzAlpha k γ) (p.1 - p.2)

theorem aestronglyMeasurable_dampedKernelFun (ω : ℝ) (η : SupportedL2 X hX) :
    AEStronglyMeasurable (dampedKernelFun (k := k) (γ := γ) hX ω η) ((volX X).prod (volX X)) :=
  (aestronglyMeasurable_const.mul
    ((Lp.aestronglyMeasurable (η : L2R 3)).restrict.comp_fst)).mul
    ((measurable_dampedGreen3D _).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable

include hγ hR hXsub in
theorem memLp_dampedKernelFun (ω : ℝ) (η : SupportedL2 X hX) :
    MemLp (dampedKernelFun (k := k) (γ := γ) hX ω η) 2 ((volX X).prod (volX X)) := by
  have hg := aestronglyMeasurable_dampedKernelFun (k := k) (γ := γ) hX ω η
  have hα : 0 < (dampedHelmholtzAlpha k γ).re := by rw [dampedHelmholtzAlpha_re]; exact hγ
  rw [memLp_iff, ← ENNReal.rpow_lt_top_iff_of_pos two_pos, eLpNorm_two_rpow_eq hg,
    lintegral_prod _ (hg.aemeasurable.eNorm.pow_const _)]
  set c : ℝ≥0∞ := ‖((ω ^ 2 : ℝ) : ℂ)‖ₑ ^ (2 : ℝ)
  set C : ℝ≥0∞ := ENNReal.ofReal (R / (2 * Real.pi))
  have hη : ∫⁻ x, ‖(η : L2R 3) x‖ₑ ^ (2 : ℝ) ∂volX X < ⊤ := by
    have hm := (Lp.memLp (η : L2R 3)).restrict X
    rw [← eLpNorm_two_rpow_eq hm.aestronglyMeasurable]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hm.eLpNorm_ne_top
  calc ∫⁻ x, ∫⁻ y, ‖dampedKernelFun (k := k) (γ := γ) hX ω η (x, y)‖ₑ ^ (2 : ℝ) ∂volX X ∂volX X
      ≤ ∫⁻ x, c * C * ‖(η : L2R 3) x‖ₑ ^ (2 : ℝ) ∂volX X := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hX] with x hx
        have hpt : ∀ y, ‖dampedKernelFun (k := k) (γ := γ) hX ω η (x, y)‖ₑ ^ (2 : ℝ) =
            (c * ‖(η : L2R 3) x‖ₑ ^ (2 : ℝ)) *
              ‖dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y)‖ₑ ^ (2 : ℝ) := by
          intro y
          simp only [dampedKernelFun, eNorm_mul, c,
            ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
        simp only [hpt]
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top)
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top))]
        have hG : ∫⁻ y, ‖dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y)‖ₑ ^ (2 : ℝ) ∂volX X
            ≤ C := by
          have h0 := lintegral_eNorm_sq_helmholtzGreen3D_sub_le 0 hX hR hXsub hx
          refine le_trans ?_ h0
          simp only [ENNReal.rpow_two]
          refine lintegral_mono fun y => ?_
          gcongr
          exact eNorm_le_iff_norm_le.mpr (norm_dampedGreen3D_le_helmholtzGreen3D hα _)
        calc c * ‖(η : L2R 3) x‖ₑ ^ (2 : ℝ) *
              ∫⁻ y, ‖dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y)‖ₑ ^ (2 : ℝ) ∂volX X
            ≤ c * ‖(η : L2R 3) x‖ₑ ^ (2 : ℝ) * C := by gcongr
          _ = c * C * ‖(η : L2R 3) x‖ₑ ^ (2 : ℝ) := by ring
    _ = c * C * ∫⁻ x, ‖(η : L2R 3) x‖ₑ ^ (2 : ℝ) ∂volX X :=
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top) ENNReal.ofReal_ne_top)
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num) eNorm_ne_top) ENNReal.ofReal_lt_top) hη

/-- The kernel of `b_η ∘ a` in `L²(X × X)`. -/
def dampedKernel (ω : ℝ) (η : SupportedL2 X hX) : Lp ℂ 2 ((volX X).prod (volX X)) :=
  (memLp_dampedKernelFun (k := k) hγ hX hR hXsub ω η).toLp _

/-- **`b_η ∘ a` is Hilbert–Schmidt** with kernel `ω² η(x) G_{γ - i k}(x - y)`. -/
theorem mulOp_comp_dampedPotOp_eq_hsOp (ω : ℝ) (η : SupportedL2 X hX) :
    (mulOp hX η).comp (dampedPotOp (k := k) hγ hX hR hXsub ω) =
      hsOp (dampedKernel (k := k) hγ hX hR hXsub ω η) := by
  ext1 f
  apply Lp.ext
  rw [ContinuousLinearMap.comp_apply, hsOp_apply]
  have hk : (dampedKernel (k := k) hγ hX hR hXsub ω η : R3 × R3 → ℂ)
      =ᵐ[(volX X).prod (volX X)] dampedKernelFun (k := k) (γ := γ) hX ω η :=
    (memLp_dampedKernelFun (k := k) hγ hX hR hXsub ω η).coeFn_toLp
  filter_upwards [mulOp_coeFn hX η (dampedPotOp (k := k) hγ hX hR hXsub ω f),
    dampedPotOp_coeFn (k := k) hγ hX hR hXsub ω f,
    hsApply_ae_eq (dampedKernel (k := k) hγ hX hR hXsub ω η) f,
    kernelApply_ae_congr_left hk (f : R3 → ℂ)] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  unfold kernelApply dampedKernelFun
  rw [show (η : L2R 3) x * (((ω ^ 2 : ℝ) : ℂ) *
      ∫ y in X, dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) * f y) =
      (((ω ^ 2 : ℝ) : ℂ) * (η : L2R 3) x) *
        ∫ y in X, dampedGreen3D (dampedHelmholtzAlpha k γ) (x - y) * f y by ring,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  ring

/-- **Fredholm reduction for the damped operator:** `1 - V` is invertible on `L^∞(X)` iff the
homogeneous equation `u = V u` has only the zero solution (every `k`, `γ > 0`, `ω`, `η`). -/
theorem isUnit_one_sub_dampedHelmholtzVolumeBilin3D_iff (ω : ℝ) (η : SupportedL2 X hX) :
    IsUnit (1 - dampedHelmholtzVolumeBilin3D (k := k) hγ hX hR hXsub ω η) ↔
      ∀ u : LInfR3 X, dampedHelmholtzVolumeBilin3D (k := k) hγ hX hR hXsub ω η u = u → u = 0 := by
  set a := dampedPotOp (k := k) hγ hX hR hXsub ω
  set b := mulOp hX η
  have hG : dampedHelmholtzVolumeBilin3D (k := k) hγ hX hR hXsub ω η = a.comp b :=
    dampedHelmholtzVolumeBilin3D_eq_comp hγ hX hR hXsub ω η
  constructor
  · intro h u hu
    have hinj := (ContinuousLinearMap.isUnit_iff_bijective.mp h).1
    apply hinj
    simp [hu]
  · intro huniq
    have hinj : Function.Injective ⇑(1 - b.comp a) := by
      rw [injective_iff_map_eq_zero]
      intro f hf
      have hf' : b (a f) = f := by
        have h2 : f - b (a f) = 0 := by simpa using hf
        exact (sub_eq_zero.mp h2).symm
      have hu : dampedHelmholtzVolumeBilin3D (k := k) hγ hX hR hXsub ω η (a f) = a f := by
        rw [hG, ContinuousLinearMap.comp_apply, hf']
      rw [← hf', huniq _ hu, map_zero]
    have hcomp : IsCompactOperator (b.comp a) := by
      rw [mulOp_comp_dampedPotOp_eq_hsOp]
      exact isCompactOperator_hsOp _
    have hba : IsUnit (1 - b.comp a) := (isUnit_one_sub_iff_injective hcomp).mpr hinj
    rw [hG]
    exact (isUnit_one_sub_comp_of_isUnit a b hba).1

end DampedFredholm

/-! ## Section 4: the core theorem -/

section Core

variable {k γ R : ℝ} (hk : 0 < k) (hγ : 0 < γ) {X : Set R3} (hX : MeasurableSet X)
  (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)

include hk in
/-- **Passive non-resonance at complex wavenumber `k + i γ`:** for every `k > 0`, `γ > 0`,
`ω : ℝ` and every passive `L²` contrast (`0 ≤ Im η` a.e. on `X`, no bound),
`1 - ω² G_{γ - i k} ⋆ (1_X η ·)` is invertible on `L^∞(X)`. -/
theorem isUnit_one_sub_dampedHelmholtzVolumeBilin3D_of_passive (ω : ℝ) (η : SupportedL2 X hX)
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im) :
    IsUnit (1 - dampedHelmholtzVolumeBilin3D (k := k) hγ hX hR hXsub ω η) :=
  (isUnit_one_sub_dampedHelmholtzVolumeBilin3D_iff hγ hX hR hXsub ω η).mpr fun u hu =>
    eq_zero_of_dampedHelmholtzVolumeBilin3D_apply_eq hk hγ hX hR hXsub ω η hpas u hu

include hk in
/-- The same for the damped frequency-scaled scattering system (the exact hypothesis form). -/
theorem isUnit_one_sub_dampedHelmholtzFreqScaledSystem3D_G_of_passive (θ : R3) (Y : Set R3)
    (hY : MeasurableSet Y) (ω : ℝ) (η : SupportedL2 X hX)
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im) :
    IsUnit (1 - (dampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub ω).G η) :=
  isUnit_one_sub_dampedHelmholtzVolumeBilin3D_of_passive hk hγ hX hR hXsub ω η hpas

end Core

/-! ## Section 5: `DampedHelmholtz3DAccretiveContinuationND` rewired -/

section DampedFile

/-- `exists_distortedBorn_leftInv_dampedHelmholtz3D_of_nonvanishing` with `hunit` replaced by
`k > 0` and passivity of `η_*`. -/
theorem exists_distortedBorn_leftInv_dampedHelmholtz3D_of_passive {k γ R : ℝ} (hk : 0 < k)
    (hγ : 0 < γ) (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : Set R3) (hY : MeasurableSet Y)
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hT : ‖spatialProj X hX * spectralProj Y hY‖ < 1) (ω : ℝ)
    (η_star : SupportedL2 X hX)
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η_star : L2R 3) y).im)
    {c0 : ℝ} (hc0_pos : 0 < c0)
    (hu_pos : ∀ᵐ x ∂((volume : Measure R3).restrict X),
      c0 ≤ ‖resolventTotalField
        (dampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub ω) η_star x‖) :
    let S := dampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub ω
    ∃ K_ω : L2R 3 →L[ℂ] SupportedL2 X hX,
      ∀ x : SupportedL2 X hX, K_ω (distortedBornDeriv S η_star x) = x :=
  exists_distortedBorn_leftInv_dampedHelmholtz3D_of_nonvanishing hγ θ hX Y hY hR hXsub hT ω
    η_star (isUnit_one_sub_dampedHelmholtzFreqScaledSystem3D_G_of_passive hk hγ hX hR hXsub θ Y
      hY ω η_star hpas) hc0_pos hu_pos

/-- **`dampedHelmholtz3D_absorbing_oracleFree_beyondBorn_continuation` for EVERY passive `L²`
contrast** (the original needs `η_* = i σ` with `σ ≥ 0` real and bounded). -/
theorem dampedHelmholtz3D_passive_oracleFree_beyondBorn_continuation {k γ R : ℝ} (hk : 0 < k)
    (hγ : 0 < γ) (θ : R3) {X : Set R3} (hX : MeasurableSet X) (Y : Set R3) (hY : MeasurableSet Y)
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hT : ‖spatialProj X hX * spectralProj Y hY‖ < 1) (η_star : SupportedL2 X hX)
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η_star : L2R 3) y).im)
    (hnonvan : ∀ ω ∈ Set.Icc (0 : ℝ) 1, ∃ c0 : ℝ, 0 < c0 ∧
      ∀ᵐ x ∂((volume : Measure R3).restrict X),
        c0 ≤ ‖resolventTotalField
          (dampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub ω)
          η_star x‖) :
    let S_H := dampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub
    let K_PG := papoulisGerchbergCLM X Y hX hY hT
    (∀ ω ∈ Set.Icc (0 : ℝ) 1,
      IsUnit (1 - (S_H ω).G η_star) ∧
        ∃ K_ω : L2R 3 →L[ℂ] SupportedL2 X hX,
          ∀ x : SupportedL2 X hX, K_ω (distortedBornDeriv (S_H ω) η_star x) = x) ∧
    ∃ (ω_0 κ_path M_path r_path : ℝ) (M : ℕ)
      (K_param : ℝ → SupportedL2 X hX → (L2R 3 →L[ℂ] SupportedL2 X hX)),
      0 < ω_0 ∧ ω_0 ≤ 1 ∧ 0 < κ_path ∧ 0 ≤ M_path ∧ 0 < r_path ∧ 1 ≤ M ∧
      ‖(S_H ω_0).G‖ * ‖η_star‖ < 1 / 2 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ η_bg : SupportedL2 X hX, ‖η_bg - η_star‖ ≤ r_path →
        IsUniformGalerkinDbimTubePoint (S_H t) κ_path M_path r_path η_bg (K_param t η_bg)) ∧
      let t_seq : ℕ → ℝ := fun j => ω_0 + ((j : ℝ) / (M : ℝ)) * (1 - ω_0)
      let S_seq : ℕ → _ := fun j => S_H (t_seq j)
      let K_sel : ℕ → _ := fun j => K_param (t_seq j)
      ∀ (P_tower : ℕ → (SupportedL2 X hX →L[ℂ] SupportedL2 X hX)),
        (∀ t : ℕ, ∀ x : SupportedL2 X hX, P_tower t (P_tower t x) = P_tower t x) →
        (∀ t : ℕ, ‖P_tower t‖ ≤ 1) →
        ∀ (N : ℕ) (ϕ_seq : ℕ → L2R 3) {δ : ℝ},
          1 ≤ N → 0 < δ →
          64 * κ_path * (1 + 10 * κ_path * M_path) * δ ≤ r_path →
          ‖K_PG‖ * δ ≤ r_path / 24 →
          (∀ j : ℕ, j ≤ M → ‖ϕ_seq j - resolventForwardMap (S_seq j) η_star‖ ≤ δ) →
          ∀ (t₀ : ℕ) {ε_P0 : ℝ},
            0 ≤ ε_P0 →
            ‖η_star - P_tower t₀ η_star‖ ≤ ε_P0 →
            (1 + 4 * κ_path * M_path) * ε_P0 ≤ 4 * κ_path * δ →
            Nat.ceil (Real.log (r_path / (4 * κ_path * δ)) / Real.log 2) ≤ t₀ + 2 →
            let η_init := K_PG (ϕ_seq 0)
            let u := multiFreqGalerkinTowerStage S_seq K_sel P_tower N ϕ_seq η_init
            let τ := (1 + 20 * κ_path * M_path) * δ
            let t_stop := multiFreqMorozovStopIndex S_seq M r_path τ ϕ_seq η_init u
            let recon_stage := multiFreqMorozovStageRecon S_seq M r_path τ ϕ_seq η_init u
            t_stop ≤ t₀ ∧
              (∀ j : ℕ, j ≤ M →
                P_tower t_stop (recon_stage j) = recon_stage j ∧
                  ‖recon_stage j - η_star‖ ≤ r_path / 2 ∧
                  IsUnit (1 - (S_seq j).G (recon_stage j))) ∧
              (∀ j : ℕ, 1 ≤ j → j ≤ M →
                ‖recon_stage j - η_star‖ ≤ 8 * κ_path * (1 + 10 * κ_path * M_path) * δ) := by
  intro S_H K_PG
  have hgood : ∀ ω ∈ Set.Icc (0 : ℝ) 1,
      IsUnit (1 - (S_H ω).G η_star) ∧
        ∃ K_ω : L2R 3 →L[ℂ] SupportedL2 X hX,
          ∀ x : SupportedL2 X hX, K_ω (distortedBornDeriv (S_H ω) η_star x) = x := fun ω hω => by
    obtain ⟨c0, hc0, hu⟩ := hnonvan ω hω
    exact ⟨isUnit_one_sub_dampedHelmholtzFreqScaledSystem3D_G_of_passive hk hγ hX hR hXsub θ Y hY
      ω η_star hpas, exists_distortedBorn_leftInv_dampedHelmholtz3D_of_passive hk hγ θ hX Y hY hR
      hXsub hT ω η_star hpas hc0 hu⟩
  exact ⟨hgood, abstract_vacuum_oracleFree_multiFreq_morozov S_H K_PG η_star
    (continuousOnSystem_dampedHelmholtzFreqScaledSystem3D hγ θ hX Y hY hR hXsub) hgood
    (fun r hr => exists_lowFreq_bornBall_entry_dampedHelmholtz3D hγ θ hX Y hY hR hXsub hT
      η_star hr)⟩

end DampedFile

/-! ## Section 6: `ZeroHypTwoPhaseUndampedWitness3D`: the whole limiting-absorption family -/

section TwoPhaseFile

variable {k R : ℝ} (hk : 0 < k) {X : Set R3} (hX : MeasurableSet X) (hR : 0 < R)
  (hXsub : X ⊆ closedBall (0 : R3) R)

include hk in
/-- **Every passive contrast is non-resonant along the damped family `γ > 0`, every `ω`.**
This is the `IsUnit` conclusion of `isUnit_dampedAbsorption_of_absorbing_joint_perturb`
(Theorem 1A) with the smallness hypothesis `hball` replaced by passivity of `η`. -/
theorem isUnit_one_sub_dampedAbsorptionVolumeBilin3D_of_passive {γ : ℝ} (hγ : 0 < γ) (ω : ℝ)
    (η : SupportedL2 X hX)
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im) :
    IsUnit (1 - dampedAbsorptionVolumeBilin3D k hX hR hXsub γ ω η) := by
  rw [dampedAbsorptionVolumeBilin3D_pos_eq_dampedHelmholtz k hγ hX hR hXsub ω]
  exact isUnit_one_sub_dampedHelmholtzVolumeBilin3D_of_passive hk hγ hX hR hXsub ω η hpas

include hk in
/-- The physical member `ω = k` for every damping `γ ≥ 0` (at `γ = 0` this is link 1). This is
the `IsUnit` conclusion of Theorem 1B (`isUnit_undamped_helmholtz3D_of_absorbing_perturb`, at
`γ = 0`) and of Theorem 1A along `ω = k` with `hball` replaced by passivity. -/
theorem isUnit_one_sub_dampedAbsorptionVolumeBilin3D_self_of_passive {γ : ℝ} (hγ : 0 ≤ γ)
    (η : SupportedL2 X hX)
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im) :
    IsUnit (1 - dampedAbsorptionVolumeBilin3D k hX hR hXsub γ k η) := by
  rcases hγ.lt_or_eq with hγ | rfl
  · exact isUnit_one_sub_dampedAbsorptionVolumeBilin3D_of_passive hk hX hR hXsub hγ k η hpas
  · rw [dampedAbsorptionVolumeBilin3D_zero_eq_helmholtz]
    exact PassiveNonResonanceRewiring3DND.isUnit_one_sub_helmholtzVolumeBilin_of_nonneg hk.le hX
      hR hXsub η hpas

include hk in
/-- Phase 2 of the two-phase path (`γ = (1 - t) γ_max`, `ω = k`), every `t ∈ [0, 1]`, every
passive contrast. -/
theorem isUnit_one_sub_dampingAnnealingSystem3D_G_of_passive {ι : Type*} [Fintype ι] (θ : R3)
    (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {γ_max : ℝ} (hγ_max : 0 ≤ γ_max) {t : ℝ}
    (ht : t ≤ 1) (η : SupportedL2 X hX)
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im) :
    IsUnit (1 - (dampingAnnealingSystem3D k θ hX Y hY hR hXsub γ_max t).G η) :=
  isUnit_one_sub_dampedAbsorptionVolumeBilin3D_self_of_passive hk hX hR hXsub
    (mul_nonneg (sub_nonneg.mpr ht) hγ_max) η hpas

include hk in
/-- Phase 1 of the two-phase path (`ω = s k` at damping `γ > 0`), every `s`, every passive
contrast. -/
theorem isUnit_one_sub_dampedPhysicalFreqScaledSystem3D_G_of_passive {ι : Type*} [Fintype ι]
    {γ : ℝ} (hγ : 0 < γ) (θ : R3) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) (s : ℝ)
    (η : SupportedL2 X hX)
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : L2R 3) y).im) :
    IsUnit (1 - (dampedPhysicalFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub s).G η) :=
  isUnit_one_sub_dampedHelmholtzVolumeBilin3D_of_passive hk hγ hX hR hXsub (s * k) η hpas

end TwoPhaseFile

/-! ## Section 7: `SpatialArrayDampedHelmholtzZeroHypND`: passive multi-detector solver data -/

section SpatialArrayFile

/-- The non-resonance and the exact multi-detector distorted-Born left inverse of
`multiDetector_dampedHelmholtz3D_spatialArray_oracleFree_continuation`, for EVERY passive bounded
contrast `η_abs` (the original needs `η_abs = i σ`, `σ ≥ 0` real). -/
theorem multiDetector_dampedHelmholtz3D_passive_nonResonance_leftInv
    {ι : Type*} [Fintype ι] {k γ R : ℝ} (hk : 0 < k) (hγ : 0 < γ) (θ : R3)
    {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j))
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hT : ‖spatialProj X hX * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ < 1)
    (η_abs : LInfR3 X)
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η_abs : R3 → ℂ) y).im)
    (ω : ℝ) {c0 : ℝ} (hc0 : 0 < c0)
    (hu_pos : ∀ᵐ x ∂((volume : Measure R3).restrict X),
      c0 ≤ ‖resolventTotalField
        (multiDetectorDampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub ω)
        (lInfToSupportedL2ND hX hR hXsub η_abs) x‖) :
    let S_H := multiDetectorDampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX Y hY hR hXsub
    let η_star := lInfToSupportedL2ND hX hR hXsub η_abs
    IsUnit (1 - (S_H ω).G η_star) ∧
      ∃ K_ω : (ι → L2R 3) →L[ℂ] SupportedL2 X hX,
        ∀ x : SupportedL2 X hX, K_ω (distortedBornDeriv (S_H ω) η_star x) = x := by
  intro S_H η_star
  have hpas' := PassiveNonResonanceRewiring3DND.ae_passive_lInfToSupportedL2ND hX hR hXsub hpas
  let S_j := dampedHelmholtzFreqScaledSystem3D (k := k) hγ θ hX (jointMask Y)
    (measurableSet_jointMask Y hY) hR hXsub ω
  have hunit : IsUnit (1 - S_j.G η_star) :=
    isUnit_one_sub_dampedHelmholtzFreqScaledSystem3D_G_of_passive hk hγ hX hR hXsub θ _ _ ω
      η_star hpas'
  have hrf : resolventTotalField (S_H ω) η_star = resolventTotalField S_j η_star :=
    resolventTotalField_eq_of_G_u₀ (S_H ω) S_j rfl rfl rfl
  have hu_pos' : ∀ᵐ x ∂((volume : Measure R3).restrict X),
      c0 ≤ ‖resolventTotalField S_j η_star x‖ := by
    filter_upwards [hu_pos] with x hx
    rwa [← hrf]
  have hK_single := exists_distortedBorn_leftInv_dampedHelmholtz3D_of_nonvanishing hγ θ hX
    (jointMask Y) (measurableSet_jointMask Y hY) hR hXsub hT ω η_star hunit hc0 hu_pos'
  exact ⟨hunit, exists_distortedBorn_leftInv_of_pushForward (S_H ω) S_j
    (spectralFusionCLM Y hY) rfl rfl
    (spectralFusionCLM_multiDetectorMaskedMeasBilin k θ hX Y hY) η_star hK_single⟩

end SpatialArrayFile

/-! ## Section 8: `LippmannSchwingerFredholmResonances3DND`: no resonances in the first quadrant -/

section LSFile

variable {X : Set R3} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
  (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)

theorem memLp_contrast_mul (u : Lp ℂ 2 (volX X)) :
    MemLp (fun y => (η : R3 → ℂ) y * u y) 2 (volX X) := by
  refine (Lp.memLp u).of_le_mul (c := ‖η‖)
    ((Lp.aestronglyMeasurable η).mul (Lp.aestronglyMeasurable u)) ?_
  filter_upwards [ae_norm_le_norm_LInfR3 η] with y hy
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)

theorem dampedGreen3D_neg_I_mul_ofReal (k : ℝ) (z : R3) :
    dampedGreen3D (-I * (k : ℂ)) z = helmholtzGreen3D k z := by
  unfold dampedGreen3D helmholtzGreen3D
  congr 2
  ring

theorem dampedHelmholtzAlpha_eq_neg_I_mul (w : ℂ) :
    dampedHelmholtzAlpha w.re w.im = -I * w := by
  apply Complex.ext <;> simp [dampedHelmholtzAlpha]

/-- `V_w η` written through the contrast-weighted field `η u`. -/
theorem lsOp_ae_eq_mul (w : ℂ) (u : Lp ℂ 2 (volX X)) :
    ∀ᵐ x ∂volX X, lsOp hX hR hXsub η w u x =
      w ^ 2 * ∫ y in X, dampedGreen3D (-I * w) (x - y) *
        (memLp_contrast_mul η u).toLp _ y := by
  filter_upwards [lsOp_ae_eq hX hR hXsub η w u] with x hx
  rw [hx, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_contrast_mul η u).coeFn_toLp] with y hy
  rw [hy]
  ring

/-- **No real positive resonances** (link 1): for a passive bounded contrast and every `k > 0`,
`1 - V_k η` is invertible on `L²(X)`. -/
theorem not_mem_lsResonanceSet_of_passive_real {k : ℝ} (hk : 0 < k)
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : R3 → ℂ) y).im) :
    (k : ℂ) ∉ lsResonanceSet hX hR hXsub η := by
  rw [mem_lsResonanceSet_iff]
  rintro ⟨u, hu0, hu⟩
  apply hu0
  set g2 : Lp ℂ 2 (volX X) := (memLp_contrast_mul η u).toLp _ with hg2
  set v : LInfR3 X := potOp hX k hR hXsub g2
  have huv : (u : R3 → ℂ) =ᵐ[volX X] (v : R3 → ℂ) := by
    have h := lsOp_ae_eq_mul hX hR hXsub η (k : ℂ) u
    rw [hu] at h
    filter_upwards [h, potOp_coeFn hX k hR hXsub g2] with x h1 h2
    rw [h1, h2]
    push_cast
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [dampedGreen3D_neg_I_mul_ofReal, hg2]
  have hmul : mulOp hX (lInfToSupportedL2ND hX hR hXsub η) v = g2 := by
    apply Lp.ext
    filter_upwards [mulOp_coeFn hX (lInfToSupportedL2ND hX hR hXsub η) v,
      PassiveNonResonanceRewiring3DND.ae_eq_lInfToSupportedL2ND hX hR hXsub η, huv,
      (memLp_contrast_mul η u).coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, h2, ← h3, h4]
  have hfix : helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2ND hX hR hXsub η) v = v := by
    rw [helmholtzVolumeBilin_eq_comp hX k hR hXsub, ContinuousLinearMap.comp_apply, hmul]
  have hunit := PassiveNonResonanceRewiring3DND.isUnit_one_sub_helmholtzVolumeBilin_lInf_of_passive
    hk.le hX hR hXsub hpas
  have hv0 : v = 0 := by
    apply (ContinuousLinearMap.isUnit_iff_bijective.mp hunit).1
    simp [hfix]
  apply Lp.ext
  filter_upwards [huv, Lp.coeFn_zero ℂ 2 (volX X), Lp.coeFn_zero ℂ ∞ (volX X)] with x h1 h2 h3
  rw [h1, h2, hv0, h3]

/-- The Lippmann–Schwinger symbol is strictly accretive in the open first quadrant away from
`ξ = 0`: `0 < Re (-i w² s(ξ)) = Im (w² s(ξ)) = 2 (Re w)(Im w) 4π²|ξ|² / D`. -/
theorem neg_I_mul_sq_mul_dampedHelmholtzSymbol_re_pos {w : ℂ} (hre : 0 < w.re) (him : 0 < w.im)
    {ξ : R3} (hξ : ξ ≠ 0) :
    0 < (-I * w ^ 2 * dampedHelmholtzSymbol w.re w.im ξ).re := by
  rw [dampedHelmholtzSymbol_eq_re_add_I_im hre him ξ]
  have hw : w = (w.re : ℂ) + (w.im : ℂ) * I := (Complex.re_add_im w).symm
  set a := w.re
  set b := w.im
  have hp : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  set A : ℝ := 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - a ^ 2 + b ^ 2
  set D : ℝ := A ^ 2 + (2 * a * b) ^ 2
  have hD : 0 < D := by positivity
  have hre_eq : (-I * w ^ 2 * (((A / D : ℝ) : ℂ) + I * ((2 * a * b / D : ℝ) : ℂ))).re =
      2 * a * b / D * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) := by
    rw [hw]
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    simp only [A]
    ring
  rw [hre_eq]
  positivity

/-- **No resonances in the open first quadrant** for a passive bounded contrast:
`Re w > 0`, `Im w > 0` ⇒ `1 - V_w η` is invertible on `L²(X)`. -/
theorem not_mem_lsResonanceSet_of_passive_quadrant {w : ℂ} (hre : 0 < w.re) (him : 0 < w.im)
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : R3 → ℂ) y).im) :
    w ∉ lsResonanceSet hX hR hXsub η := by
  rw [mem_lsResonanceSet_iff]
  rintro ⟨u, hu0, hu⟩
  apply hu0
  set g2 : Lp ℂ 2 (volX X) := (memLp_contrast_mul η u).toLp _ with hg2
  set f : L2R 3 := extFun hX g2
  have hfun : (f : R3 → ℂ) =ᵐ[volume] X.indicator fun x => (η : R3 → ℂ) x * u x := by
    filter_upwards [extFun_coeFn hX g2,
      (ae_restrict_iff' hX).mp (memLp_contrast_mul η u).coeFn_toLp] with x h1 h2
    rw [h1]
    by_cases hx : x ∈ X
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h2 hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  have hfX : spatialProj X hX f = f := by
    apply Lp.ext
    filter_upwards [spatialProj_coeFn X hX f, hfun] with x h1 h2
    rw [h1]
    by_cases hx : x ∈ X
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, h2, Set.indicator_of_notMem hx]
  have hα := dampedHelmholtzAlpha_eq_neg_I_mul w
  -- `u = w² (a f)` on `X`
  have hua : ∀ᵐ x ∂volX X, (u : R3 → ℂ) x =
      w ^ 2 * (dampedHelmholtzL2ToLInfOp (k := w.re) him hX hR hXsub f : R3 → ℂ) x := by
    have h := lsOp_ae_eq_mul hX hR hXsub η w u
    rw [hu] at h
    filter_upwards [h, dampedHelmholtzL2ToLInfOp_coeFn (k := w.re) him hX hR hXsub f,
      ae_restrict_mem hX] with x h1 h2 hx
    rw [h1, h2, dampedHelmholtzL2ToLInfRaw, hα]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (extFun_coeFn hX g2), ae_restrict_mem hX] with y hy hyX
    change _ = _ * (extFun hX g2 : R3 → ℂ) y
    rw [hy, Set.indicator_of_mem hyX]
  have hf0 : f = 0 := by
    refine eq_zero_of_re_inner_smul_nonpos hre him (-I * w ^ 2)
      (fun ξ hξ => neg_I_mul_sq_mul_dampedHelmholtzSymbol_re_pos hre him hξ) f ?_
    refine re_inner_smul_nonpos_of_passive hre him hX _ f (η : R3 → ℂ) (u : R3 → ℂ) hpas hfun ?_
    filter_upwards [dampedHelmholtzL2ToLInfOp_ae_eq_fourierOp hre him hX hR hXsub f hfX, hua]
      with x h1 h2
    rw [h2, ← h1]
    ring
  apply Lp.ext
  filter_upwards [hua, Lp.coeFn_zero ℂ 2 (volX X), Lp.coeFn_zero ℂ ∞ (volX X)] with x h1 h2 h3
  rw [h1, h2, hf0, map_zero, h3, Pi.zero_apply, mul_zero]

/-- **No resonances with `Re w > 0`, `Im w ≥ 0`** for a passive bounded contrast (real axis by
link 1, open quadrant by Plancherel). -/
theorem not_mem_lsResonanceSet_of_passive {w : ℂ} (hre : 0 < w.re) (him : 0 ≤ w.im)
    (hpas : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ ((η : R3 → ℂ) y).im) :
    w ∉ lsResonanceSet hX hR hXsub η := by
  rcases him.lt_or_eq with him | him
  · exact not_mem_lsResonanceSet_of_passive_quadrant hX hR hXsub η hre him hpas
  · have hw : w = (w.re : ℂ) := by
      apply Complex.ext <;> simp [← him]
    rw [hw]
    exact not_mem_lsResonanceSet_of_passive_real hX hR hXsub η hre hpas

end LSFile

end MathlibExt.Analysis.Scattering.PassiveDampedNonResonance3DND
