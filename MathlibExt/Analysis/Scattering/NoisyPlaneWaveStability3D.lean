/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D

/-!
# Noisy plane-wave far-field data: transfer to Fourier data of the contrast (3D)

`RungeDensityPropertyC3D` proves uniqueness: equal plane-wave far fields `A(ω; θ)` on `S² × S²`
force `η₁ = η₂`. Its proof has three steps: the two-contrast identity turns equal far fields into
the orthogonality `∫_X u₂^ω (η₁ - η₂) u₁^θ = 0`; dual Runge density moves the orthogonality from
the total fields `u^θ` to Faddeev–Hähner CGO waves `w`; products of CGO waves are complete.

This file is the **noisy version of that chain**, the first rung of a stability estimate. Every
step is carried with an error instead of a zero:

1. **Noisy Ramm orthogonality (`norm_integral_totalField_pairing_le`):** if
   `‖A_{η₁}(ω; θ) - A_{η₂}(ω; θ)‖ ≤ δ` for all unit `θ, ω`, then
   `‖∫_X u₂^ω (η₁ - η₂) u₁^θ‖ ≤ 4π δ / k²` for all unit `θ, ω`.
2. **CGO pairing = product integral (`cgoProductPairing_eq_integral`):** the torus-chart CGO
   product pairing `P(f; ξ, s)` of `CGOProductsCompleteness3D` is exactly `∫_X f w₂ w₁`.
3. **Noisy Fourier transfer (`norm_fourier_sub_le_of_noisy_farField`):** for every frequency `ξ`
   and every `s > L k² ‖ηⱼ‖ / 2π`,
   $$\bigl\|\mathcal F(1_X(\eta_1-\eta_2))(\xi/2\pi)\bigr\|
     \le \Phi_2\bigl(\xi, s, \Phi_1(\xi, s, 4\pi\delta/k^2, \Lambda_2 \|f\|_{L^2(X)}),
       \|f\|_\infty \|w_1\|_{L^2(X)}\bigr)
     + L^3 \|f\|_\infty (\varepsilon_1 + \varepsilon_2 + \varepsilon_1 \varepsilon_2),$$
   `f = η₁ - η₂`, `εⱼ = L k² ‖ηⱼ‖ / (2π s - L k² ‖ηⱼ‖)`, `Λ₂` a bound on the total fields of `η₂`.
4. **Passive media (`norm_fourier_sub_le_of_noisy_farField_passive`):** the same for passive
   bounded contrasts, with `Λ₂ = ‖(1 - G η₂)⁻¹‖` and no non-resonance hypothesis.

## What is a parameter, and what is still open

`Φ₁`, `Φ₂` are **moduli of quantitative dual Runge density** (`NoisyDualRunge`): a bound on
`‖∫_X g w‖` for a CGO wave `w` of `ηⱼ` in terms of `‖g‖` and of a bound `ε` on `‖∫_X g u^θ‖`
over all plane-wave total fields `u^θ` of `ηⱼ`. Such a modulus always exists (Cauchy–Schwarz
gives one that ignores `ε`); the estimate above is a **stability estimate exactly when
`Φⱼ(ξ, s, ε, G) → 0` as `ε → 0`**. That quantitative Runge statement is NOT proved here: its
classical proof (Hähner–Hohage 2001, Stefanov 1990) is a quantitative Rellich lemma
(far field small ⇒ near field small, via spherical-harmonic and Hankel-function bounds) fed into
the dual Runge argument of `RungeDensityPropertyC3D`. It is the next rung. With it, optimizing
`s` against the `O(1/s)` CGO error gives the logarithmic Fourier stability, and the a priori
bound plus `NoisyFaddeevCGOInversion3D.norm_sub_spectralProj_closedBall_le_of_sobolev` gives the
`L²` estimate.

At `δ = 0` the hypothesis of the exact dual Runge lemma holds with `ε = 0`, so the chain
specializes to the uniqueness proof.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability3D

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal RealInnerProductSpace FourierTransform

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND
open MathlibExt.Analysis.Scattering.PlaneWaveFarFieldToCGOData3D
open MathlibExt.Analysis.Scattering.CGOProductsCompleteness3D
open MathlibExt.Analysis.Scattering.RellichVolumePotential3DND
open MathlibExt.Analysis.Scattering.RungeDensityPropertyC3D

variable {X : Set R3}

/-! ### Section 1: norms of `L²(X)` products -/

section Norms

/-- `‖1_X (a F)‖_{L²} ≤ C ‖F‖_{L²(X)}` when `‖a‖ ≤ C` a.e. on `X`. -/
theorem norm_supportedOf_indicator_mul_le (hX : MeasurableSet X) {F a : R3 → ℂ}
    (hF : MemLp F 2 ((volume : Measure R3).restrict X))
    (ha : AEStronglyMeasurable a ((volume : Measure R3).restrict X)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖a y‖ ≤ C)
    (hmem : MemLp (X.indicator fun y => a y * F y) 2 (volume : Measure R3)) :
    ‖supportedOf hX _ hmem (indicator_notMem_eq_zero _)‖ ≤
      C * (eLpNorm F 2 ((volume : Measure R3).restrict X)).toReal := by
  have hnorm : ‖supportedOf hX _ hmem (indicator_notMem_eq_zero _)‖ =
      (eLpNorm (X.indicator fun y => a y * F y) 2 (volume : Measure R3)).toReal := by
    change ‖hmem.toLp _‖ = _
    rw [Lp.norm_toLp]
  rw [hnorm, eLpNorm_indicator_eq_eLpNorm_restrict hX.nullMeasurableSet]
  have hle : eLpNorm (fun y => a y * F y) 2 ((volume : Measure R3).restrict X) ≤
      eLpNorm ((C : ℂ) • F) 2 ((volume : Measure R3).restrict X) := by
    refine eLpNorm_mono_ae (ha.mul hF.aestronglyMeasurable) ?_
    filter_upwards [hC] with y hy
    rw [Pi.smul_apply, norm_mul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hC0]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  rw [eLpNorm_const_smul] at hle
  have hfin : eLpNorm F 2 ((volume : Measure R3).restrict X) ≠ ⊤ := hF.eLpNorm_ne_top
  calc (eLpNorm (fun y => a y * F y) 2 ((volume : Measure R3).restrict X)).toReal
      ≤ (‖(C : ℂ)‖ₑ * eLpNorm F 2 ((volume : Measure R3).restrict X)).toReal := by
        refine ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top hfin) ?_
        exact hle
    _ = C * (eLpNorm F 2 ((volume : Measure R3).restrict X)).toReal := by
        rw [ENNReal.toReal_mul, toReal_eNorm, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hC0]

/-- The physical total field is bounded by the norm of the Lippmann–Schwinger resolvent. -/
theorem norm_totalField_le (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : SupportedL2 X hX) (θ : R3) :
    ‖totalField k hX hR hXsub η θ‖ ≤ ‖lsResolvent k hX hR hXsub η‖ :=
  calc ‖totalField k hX hR hXsub η θ‖
      ≤ ‖lsResolvent k hX hR hXsub η‖ * ‖incidentPlaneWave k θ X‖ :=
        (lsResolvent k hX hR hXsub η).le_opNorm _
    _ ≤ ‖lsResolvent k hX hR hXsub η‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_incidentPlaneWave_le_one k θ X) (norm_nonneg _)
    _ = ‖lsResolvent k hX hR hXsub η‖ := mul_one _

end Norms

/-! ### Section 2: noisy Ramm orthogonality from noisy far-field data -/

section NoisyOrthogonality

/-- **Noisy Ramm orthogonality:** if the plane-wave far fields of two non-resonant contrasts
differ by at most `δ` on `S² × S²`, then `‖∫_X u₂^ω (η₁ - η₂) u₁^θ‖ ≤ 4π δ / k²` for all unit
`θ, ω` (two-contrast identity plus reciprocity of the far field of `η₂`). -/
theorem norm_integral_totalField_pairing_le {k : ℝ} (hk : k ≠ 0) {hX : MeasurableSet X} {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η₁ η₂ : SupportedL2 X hX)
    (hunit₁ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η₁))
    (hunit₂ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub η₂)) {δ : ℝ}
    (hdata : ∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
      ‖farFieldAmplitude3D k η₁ (totalField k hX hR hXsub η₁ θ) ω -
        farFieldAmplitude3D k η₂ (totalField k hX hR hXsub η₂ θ) ω‖ ≤ δ)
    (θ ω : R3) (hθ : ‖θ‖ = 1) (hω : ‖ω‖ = 1) :
    ‖∫ y in X, totalField k hX hR hXsub η₂ ω y *
      (((η₁ - η₂ : SupportedL2 X hX) : L2R 3) y * totalField k hX hR hXsub η₁ θ y)‖ ≤
      4 * Real.pi * δ / k ^ 2 := by
  have hid := farField_two_contrast_identity k θ (-ω) hR hXsub η₁ η₂ hunit₁ hunit₂
  rw [neg_neg] at hid
  have hrec := farFieldAmplitude3D_reciprocity k θ (-ω) hR hXsub η₂ hunit₂
  rw [neg_neg] at hrec
  have hdiff := hdata θ (-ω) hθ (by rw [norm_neg, hω])
  have hrec' : farFieldAmplitude3D k η₂ (totalField k hX hR hXsub η₂ ω) (-θ) =
      farFieldAmplitude3D k η₂ (totalField k hX hR hXsub η₂ θ) (-ω) := hrec.symm
  rw [← hrec', hid, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hdiff
  have hc : 0 < k ^ 2 / (4 * Real.pi) := by positivity
  rw [le_div_iff₀ (by positivity)]
  calc ‖∫ y in X, totalField k hX hR hXsub η₂ ω y *
        (((η₁ - η₂ : SupportedL2 X hX) : L2R 3) y * totalField k hX hR hXsub η₁ θ y)‖ * k ^ 2
      = 4 * Real.pi * (k ^ 2 / (4 * Real.pi) * ‖∫ y in X, totalField k hX hR hXsub η₂ ω y *
        (((η₁ - η₂ : SupportedL2 X hX) : L2R 3) y * totalField k hX hR hXsub η₁ θ y)‖) := by
        field_simp
    _ ≤ 4 * Real.pi * δ := mul_le_mul_of_nonneg_left hdiff (by positivity)

end NoisyOrthogonality

/-! ### Section 3: the quantitative dual Runge modulus -/

section Modulus

/-- **Quantitative dual Runge density with modulus `Φ`** for the CGO family `ζf` of the
contrast `η` in the box `L`: for every frequency `ξ`, every `s > L k² ‖η‖ / 2π`, and every
`g ∈ L²(X)` with `‖g‖ ≤ G` and `‖∫_X g u^θ‖ ≤ ε` for all plane-wave total fields `u^θ` of `η`,
`‖∫_X g w‖ ≤ Φ(ξ, s, ε, G)` for the CGO wave `w` of `η` with complex direction `ζf ξ s`.

A modulus always exists (Cauchy–Schwarz gives one independent of `ε`). It carries stability
information exactly when `Φ(ξ, s, ε, G) → 0` as `ε → 0`; at `ε = 0` that is
`RungeDensityPropertyC3D.integral_mul_cgoWaveR_eq_zero`. -/
def NoisyDualRunge (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η : LInfR3 X) (ζf : R3 → ℝ → ComplexVec3)
    (hadm : ∀ (ξ : R3) (s : ℝ), 0 < s → FaddeevAdmissible (ζf ξ s) (cgoFrame ξ) s)
    {L : ℝ} (hL : 0 < L) (Φ : R3 → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (ξ : R3) (s : ℝ) (hs : 0 < s), L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s →
    ∀ (g : SupportedL2 X hX) (ε G : ℝ), ‖g‖ ≤ G →
      (∀ θ : R3, ‖θ‖ = 1 → ‖∫ y in X, (g : L2R 3) y *
        totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) θ y‖ ≤ ε) →
      ‖∫ y in X, (g : L2R 3) y *
        cgoWaveR (ζf ξ s) (cgoFrame ξ) L (cgoRemainderG (ζf ξ s) (cgoFrame ξ) k hX η
          (hadm ξ s hs) hL) y‖ ≤ Φ ξ s ε G

/-- **One application of the modulus to a product `a F`** (`‖a‖ ≤ C` a.e. on `X`,
`F ∈ L²(X)`): noisy orthogonality of `a F` to all plane-wave total fields of `η` gives
`‖∫_X a F w‖ ≤ Φ(ξ, s, ε, C ‖F‖_{L²(X)})` for the CGO wave `w` of `η`. -/
theorem norm_integral_mul_cgoWaveR_le {k : ℝ} {hX : MeasurableSet X} {R : ℝ} {hR : 0 < R}
    {hXsub : X ⊆ Metric.closedBall (0 : R3) R} {η : LInfR3 X} {ζf : R3 → ℝ → ComplexVec3}
    {hadm : ∀ (ξ : R3) (s : ℝ), 0 < s → FaddeevAdmissible (ζf ξ s) (cgoFrame ξ) s}
    {L : ℝ} {hL : 0 < L} {Φ : R3 → ℝ → ℝ → ℝ → ℝ}
    (hΦ : NoisyDualRunge k hX hR hXsub η ζf hadm hL Φ) (ξ : R3) (s : ℝ) (hs : 0 < s)
    (hsη : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s) {F a : R3 → ℂ}
    (hF : MemLp F 2 ((volume : Measure R3).restrict X))
    (ha : AEStronglyMeasurable a ((volume : Measure R3).restrict X)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖a y‖ ≤ C) {ε : ℝ}
    (horth : ∀ θ : R3, ‖θ‖ = 1 → ‖∫ y in X, a y * F y *
      totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) θ y‖ ≤ ε) :
    ‖∫ y in X, a y * F y *
        cgoWaveR (ζf ξ s) (cgoFrame ξ) L (cgoRemainderG (ζf ξ s) (cgoFrame ξ) k hX η
          (hadm ξ s hs) hL) y‖ ≤
      Φ ξ s ε (C * (eLpNorm F 2 ((volume : Measure R3).restrict X)).toReal) := by
  have hmem : MemLp (X.indicator fun y => a y * F y) 2 (volume : Measure R3) :=
    memLp_indicator_of_restrict hX (memLp_mul_of_bound hF ha hC)
  have hg : ∀ᵐ y ∂((volume : Measure R3).restrict X),
      ((supportedOf hX _ hmem (indicator_notMem_eq_zero _) : SupportedL2 X hX) : L2R 3) y =
        a y * F y := by
    filter_upwards [ae_restrict_of_ae (supportedOf_coeFn hX _ hmem
      (indicator_notMem_eq_zero _)), ae_restrict_mem hX] with y h1 hyX
    rw [h1, Set.indicator_of_mem hyX]
  have h := hΦ ξ s hs hsη (supportedOf hX _ hmem (indicator_notMem_eq_zero _)) ε _
    (norm_supportedOf_indicator_mul_le hX hF ha hC0 hC hmem) fun θ hθ => by
      refine le_of_eq_of_le ?_ (horth θ hθ)
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hg] with y hy
      rw [hy]
  refine le_of_eq_of_le ?_ h
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hg] with y hy
  rw [hy]

end Modulus

/-! ### Section 4: the CGO product pairing is the product integral on `X` -/

section Pairing

/-- **The torus-chart CGO product pairing is the product integral on `X`:**
`P(f; ξ, s) = ∫_X f w₂ w₁` for the `-ζ₁`-CGO wave `w₂` of `η₂` and the `ζ₂`-CGO wave `w₁` of
`η₁` (`L³` of the chart cancels the Jacobian `L⁻³`). -/
theorem cgoProductPairing_eq_integral (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (k : ℝ) (η₁ η₂ f : LInfR3 X) (ξ : R3) {s L : ℝ}
    (hs : 0 < s) (hRL : 2 * R < L) :
    cgoProductPairing hX hR k η₁ η₂ f ξ s hRL =
      ∫ y in X, f y *
        cgoWaveR (cgoVec1Neg ξ k s) (cgoFrame ξ) L (cgoRemainderG (cgoVec1Neg ξ k s) (cgoFrame ξ)
          k hX η₂ (admissible_cgoVec1Neg ξ k hs) (by linarith : 0 < L)) y *
        cgoWaveR (cgoVec2 ξ k s) (cgoFrame ξ) L (cgoRemainderG (cgoVec2 ξ k s) (cgoFrame ξ)
          k hX η₁ (admissible_cgoVec2 ξ k hs) (by linarith : 0 < L)) y := by
  have hL : 0 < L := by linarith
  have hXbox : X ⊆ boxSet (cgoFrame ξ) L := hXsub.trans (closedBall_subset_boxSet hRL _)
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have : IsFiniteMeasure ((volume : Measure R3).restrict X) := isFiniteMeasure_restrict.mpr hXfin
  set r₁ := cgoRemainderG (cgoVec2 ξ k s) (cgoFrame ξ) k hX η₁ (admissible_cgoVec2 ξ k hs) hL
    with hr₁
  set r₂ := cgoRemainderG (cgoVec1Neg ξ k s) (cgoFrame ξ) k hX η₂
    (admissible_cgoVec1Neg ξ k hs) hL with hr₂
  set w₁ := cgoWaveR (cgoVec2 ξ k s) (cgoFrame ξ) L r₁ with hw₁
  set w₂ := cgoWaveR (cgoVec1Neg ξ k s) (cgoFrame ξ) L r₂ with hw₂
  have hw₁L2 : MemLp w₁ 2 ((volume : Measure R3).restrict X) :=
    memLp_cgoWaveR hX hXsub _ hL hRL r₁
  have hw₂L2 : MemLp w₂ 2 ((volume : Measure R3).restrict X) :=
    memLp_cgoWaveR hX hXsub _ hL hRL r₂
  simp only [cgoProductPairing, hs, ↓reduceDIte]
  rw [← hr₁, ← hr₂]
  have hpt : ∀ τ, torusContrastFun 1 f (cgoFrame ξ) L τ *
      cgoWave (cgoVec1Neg ξ k s) (cgoFrame ξ) L r₂ τ *
        cgoWave (cgoVec2 ξ k s) (cgoFrame ξ) L r₁ τ =
      X.indicator (fun y => f y * w₂ y * w₁ y) (torusToBox (cgoFrame ξ) L τ) := by
    intro τ
    rw [← cgoWaveR_torusToBox _ hL, ← cgoWaveR_torusToBox _ hL]
    by_cases hx : torusToBox (cgoFrame ξ) L τ ∈ X
    · simp only [torusContrastFun, Set.indicator_of_mem hx, hw₁, hw₂]
      push_cast; ring
    · simp only [torusContrastFun, Set.indicator_of_notMem hx]
      ring
  simp_rw [hpt]
  rw [integral_torusToBox (cgoFrame ξ) hL (f := X.indicator (fun y => f y * w₂ y * w₁ y))
      (aestronglyMeasurable_indicator_box hX hXbox
      (((Lp.aestronglyMeasurable f).mul hw₂L2.aestronglyMeasurable).mul
        hw₁L2.aestronglyMeasurable)),
    setIntegral_indicator hX, Set.inter_eq_right.mpr hXbox, Complex.real_smul,
    ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_pos hL 3).ne', Complex.ofReal_one,
    one_mul]

end Pairing

/-! ### Section 5: the noisy Fourier transfer -/

section Transfer

/-- **Noisy plane-wave far-field data bound the Fourier transform of the contrast difference
(3D).** Let `η₁, η₂ ∈ L^∞(X)` be non-resonant at `k > 0`, with plane-wave far fields within `δ`
of each other on `S² × S²`, and let `Λ₂` bound the total fields of `η₂`. Given quantitative dual
Runge moduli `Φ₁` (CGO family `ζ₂` of `η₁`) and `Φ₂` (CGO family `-ζ₁` of `η₂`), for every `ξ`
and every `s > L k² ‖ηⱼ‖ / 2π`,
`‖𝓕(1_X f)(ξ/2π)‖ ≤ Φ₂(ξ, s, Φ₁(ξ, s, 4πδ/k², Λ₂ ‖f‖_{L²(X)}), ‖f‖ ‖w₁‖_{L²(X)})
  + L³ ‖f‖ (ε₁ + ε₂ + ε₁ ε₂)`, with `f = η₁ - η₂` and `w₁` the `ζ₂`-CGO wave of `η₁`. -/
theorem norm_fourier_sub_le_of_noisy_farField {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X)
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (η₁ η₂ : LInfR3 X)
    (hunit₁ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)))
    (hunit₂ : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)))
    {δ : ℝ}
    (hdata : ∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
      ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
        farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ)
    {Λ₂ : ℝ} (hΛ₂ : ∀ ω : R3, ‖ω‖ = 1 →
      ‖totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) ω‖ ≤ Λ₂)
    {L : ℝ} (hRL : 2 * R < L) {Φ₁ Φ₂ : R3 → ℝ → ℝ → ℝ → ℝ}
    (hΦ₁ : NoisyDualRunge k hX hR hXsub η₁ (fun ξ s => cgoVec2 ξ k s)
      (fun ξ _ hs => admissible_cgoVec2 ξ k hs) (by linarith : 0 < L) Φ₁)
    (hΦ₂ : NoisyDualRunge k hX hR hXsub η₂ (fun ξ s => cgoVec1Neg ξ k s)
      (fun ξ _ hs => admissible_cgoVec1Neg ξ k hs) (by linarith : 0 < L) Φ₂)
    (ξ : R3) {s : ℝ} (hs : 0 < s) (hs₁ : L * k ^ 2 * ‖η₁‖ / (2 * Real.pi) < s)
    (hs₂ : L * k ^ 2 * ‖η₂‖ / (2 * Real.pi) < s) :
    ‖𝓕 (contrastExt X (η₁ - η₂)) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
      Φ₂ ξ s (Φ₁ ξ s (4 * Real.pi * δ / k ^ 2)
          (Λ₂ * (eLpNorm ((η₁ - η₂ : LInfR3 X) : R3 → ℂ) 2
            ((volume : Measure R3).restrict X)).toReal))
        (‖η₁ - η₂‖ * (eLpNorm (cgoWaveR (cgoVec2 ξ k s) (cgoFrame ξ) L
          (cgoRemainderG (cgoVec2 ξ k s) (cgoFrame ξ) k hX η₁ (admissible_cgoVec2 ξ k hs)
            (by linarith : 0 < L))) 2 ((volume : Measure R3).restrict X)).toReal) +
      L ^ 3 * ‖η₁ - η₂‖ *
        (L * k ^ 2 * ‖η₁‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η₁‖) +
          L * k ^ 2 * ‖η₂‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η₂‖) +
          L * k ^ 2 * ‖η₁‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η₁‖) *
            (L * k ^ 2 * ‖η₂‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η₂‖))) := by
  have hL : 0 < L := by linarith
  set f : LInfR3 X := η₁ - η₂ with hfdef
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have : IsFiniteMeasure ((volume : Measure R3).restrict X) := isFiniteMeasure_restrict.mpr hXfin
  have hfX : ∀ᵐ y ∂((volume : Measure R3).restrict X),
      (((lInfToSupportedL2 hX hR hXsub η₁) - (lInfToSupportedL2 hX hR hXsub η₂) :
        SupportedL2 X hX) : L2R 3) y = f y := by
    have h := PlaneWaveUniquenessPassive3D.ae_lInfToSupportedL2_eq hX hR hXsub f
    rw [hfdef, map_sub] at h
    exact h
  have hfbd : ∀ᵐ y ∂((volume : Measure R3).restrict X), ‖f y‖ ≤ ‖f‖ := ae_norm_le_LInfR3_norm f
  have hfL2 : MemLp (f : R3 → ℂ) 2 ((volume : Measure R3).restrict X) :=
    (Lp.memLp f).mono_exponent le_top
  obtain ⟨r₁, hr₁⟩ : ∃ r : L2Torus3,
      r = cgoRemainderG (cgoVec2 ξ k s) (cgoFrame ξ) k hX η₁ (admissible_cgoVec2 ξ k hs) hL :=
    ⟨_, rfl⟩
  obtain ⟨r₂, hr₂⟩ : ∃ r : L2Torus3, r = cgoRemainderG (cgoVec1Neg ξ k s) (cgoFrame ξ) k hX η₂
      (admissible_cgoVec1Neg ξ k hs) hL := ⟨_, rfl⟩
  obtain ⟨w₁, hw₁⟩ : ∃ w : R3 → ℂ, w = cgoWaveR (cgoVec2 ξ k s) (cgoFrame ξ) L r₁ := ⟨_, rfl⟩
  obtain ⟨w₂, hw₂⟩ : ∃ w : R3 → ℂ, w = cgoWaveR (cgoVec1Neg ξ k s) (cgoFrame ξ) L r₂ :=
    ⟨_, rfl⟩
  have hw₁L2 : MemLp w₁ 2 ((volume : Measure R3).restrict X) := by
    rw [hw₁]; exact memLp_cgoWaveR hX hXsub _ hL hRL r₁
  obtain ⟨ε₀, hε₀⟩ : ∃ e : ℝ, e = 4 * Real.pi * δ / k ^ 2 := ⟨_, rfl⟩
  obtain ⟨G₀, hG₀⟩ : ∃ G : ℝ,
      G = Λ₂ * (eLpNorm (f : R3 → ℂ) 2 ((volume : Measure R3).restrict X)).toReal :=
    ⟨_, rfl⟩
  have hΛ₀ : 0 ≤ Λ₂ := (norm_nonneg _).trans (hΛ₂ (EuclideanSpace.single 0 1) (by simp))
  -- Step A: for each `ω`, move the noisy orthogonality from `u₁^θ` to `w₁`
  have hA : ∀ ω : R3, ‖ω‖ = 1 →
      ‖∫ y in X, totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) ω y * f y * w₁ y‖ ≤
        Φ₁ ξ s ε₀ G₀ := fun ω hω => by
    rw [hw₁, hr₁, hε₀, hG₀]
    exact norm_integral_mul_cgoWaveR_le hΦ₁ ξ s hs hs₁ hfL2
      (Lp.aestronglyMeasurable (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) ω))
      hΛ₀
      ((ae_norm_le_LInfR3_norm _).mono fun y hy => hy.trans (hΛ₂ ω hω)) fun θ hθ => by
        refine le_of_eq_of_le ?_
          (norm_integral_totalField_pairing_le hk.ne' hR hXsub (lInfToSupportedL2 hX hR hXsub η₁)
            (lInfToSupportedL2 hX hR hXsub η₂) hunit₁ hunit₂
            hdata θ ω hθ hω)
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [hfX] with y h2
        rw [h2]; ring
  -- Step B: move the noisy orthogonality from `u₂^ω` to `w₂`
  have hfw : ‖∫ y in X, f y * w₁ y * w₂ y‖ ≤
      Φ₂ ξ s (Φ₁ ξ s ε₀ G₀) (‖f‖ * (eLpNorm w₁ 2 ((volume : Measure R3).restrict X)).toReal) := by
    rw [hw₂, hr₂]
    exact norm_integral_mul_cgoWaveR_le hΦ₂ ξ s hs hs₂ hw₁L2 (Lp.aestronglyMeasurable f)
      (norm_nonneg _) hfbd fun ω hω => by
        refine le_of_eq_of_le ?_ (hA ω hω)
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        ring
  -- Step C: the CGO product pairing is `∫_X f w₂ w₁` and is close to the Fourier transform
  have hfw' : ‖∫ y in X, f y * w₂ y * w₁ y‖ ≤
      Φ₂ ξ s (Φ₁ ξ s ε₀ G₀) (‖f‖ * (eLpNorm w₁ 2 ((volume : Measure R3).restrict X)).toReal) := by
    refine le_of_eq_of_le ?_ hfw
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    ring
  subst hw₁ hw₂ hr₁ hr₂ hε₀ hG₀
  have hP := cgoProductPairing_eq_integral hX hR hXsub k η₁ η₂ f ξ hs hRL
  have hF := norm_cgoProductPairing_sub_fourier_le hX hR hXsub k η₁ η₂ f ξ hs hRL hs₁ hs₂
  rw [hP] at hF
  refine le_trans ?_ (add_le_add hfw' hF)
  rw [norm_sub_rev]
  exact norm_le_insert' _ _

/-- **Passive media (3D):** the noisy Fourier transfer for passive bounded contrasts, with no
non-resonance hypothesis and `Λ₂ = ‖(1 - G η₂)⁻¹‖`. -/
theorem norm_fourier_sub_le_of_noisy_farField_passive {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η₁ η₂ : LInfR3 X)
    (hp₁ : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η₁ y).im)
    (hp₂ : ∀ᵐ y ∂((volume : Measure R3).restrict X), 0 ≤ (η₂ y).im) {δ : ℝ}
    (hdata : ∀ θ ω : R3, ‖θ‖ = 1 → ‖ω‖ = 1 →
      ‖farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₁)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₁) θ) ω -
        farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η₂)
          (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂) θ) ω‖ ≤ δ)
    {L : ℝ} (hRL : 2 * R < L) {Φ₁ Φ₂ : R3 → ℝ → ℝ → ℝ → ℝ}
    (hΦ₁ : NoisyDualRunge k hX hR hXsub η₁ (fun ξ s => cgoVec2 ξ k s)
      (fun ξ _ hs => admissible_cgoVec2 ξ k hs) (by linarith : 0 < L) Φ₁)
    (hΦ₂ : NoisyDualRunge k hX hR hXsub η₂ (fun ξ s => cgoVec1Neg ξ k s)
      (fun ξ _ hs => admissible_cgoVec1Neg ξ k hs) (by linarith : 0 < L) Φ₂)
    (ξ : R3) {s : ℝ} (hs : 0 < s) (hs₁ : L * k ^ 2 * ‖η₁‖ / (2 * Real.pi) < s)
    (hs₂ : L * k ^ 2 * ‖η₂‖ / (2 * Real.pi) < s) :
    ‖𝓕 (contrastExt X (η₁ - η₂)) ((2 * Real.pi)⁻¹ • ξ)‖ ≤
      Φ₂ ξ s (Φ₁ ξ s (4 * Real.pi * δ / k ^ 2)
          (‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η₂)‖ *
            (eLpNorm ((η₁ - η₂ : LInfR3 X) : R3 → ℂ) 2
              ((volume : Measure R3).restrict X)).toReal))
        (‖η₁ - η₂‖ * (eLpNorm (cgoWaveR (cgoVec2 ξ k s) (cgoFrame ξ) L
          (cgoRemainderG (cgoVec2 ξ k s) (cgoFrame ξ) k hX η₁ (admissible_cgoVec2 ξ k hs)
            (by linarith : 0 < L))) 2 ((volume : Measure R3).restrict X)).toReal) +
      L ^ 3 * ‖η₁ - η₂‖ *
        (L * k ^ 2 * ‖η₁‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η₁‖) +
          L * k ^ 2 * ‖η₂‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η₂‖) +
          L * k ^ 2 * ‖η₁‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η₁‖) *
            (L * k ^ 2 * ‖η₂‖ / (2 * Real.pi * s - L * k ^ 2 * ‖η₂‖))) :=
  norm_fourier_sub_le_of_noisy_farField hk hX hR hXsub η₁ η₂
    (PlaneWaveUniquenessPassive3D.isUnit_of_passive hk hX hR hXsub η₁ hp₁)
    (PlaneWaveUniquenessPassive3D.isUnit_of_passive hk hX hR hXsub η₂ hp₂) hdata
    (fun ω _ => norm_totalField_le k hX hR hXsub _ ω) hRL hΦ₁ hΦ₂ ξ hs hs₁ hs₂

end Transfer

end MathlibExt.Analysis.Scattering.NoisyPlaneWaveStability3D
