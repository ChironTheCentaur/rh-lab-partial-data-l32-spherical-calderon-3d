/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LimitedApertureStability3D
public import MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D

/-!
# Noisy data-only reconstruction from limited-aperture far-field data (3D, passive media)

`NoisyReconstructionChoice3D` (NS-5c) reconstructs `𝓕(1_X η)(ξ₀/2π)` from measured far-field data
`A` given on **all** of `S² × S²`, within `δ` of the far field of `η`, with an explicit rate
`ω(δ) → 0`. `LimitedApertureStability3D` (#827) shows that two far fields of passive contrasts
in the class `‖η‖_∞ ≤ M` that are `δ`-close on open caps `C₁ × C₂` are
`capRate δ = δ^{κ₁κ₂} C^{1-κ₁κ₂}`-close on all of `S² × S²`. This file composes the two into a
**noisy data-only reconstruction that reads the data only on the caps**.

## The cap fit

Measured data are not analytic, so they cannot be continued off the caps directly. Instead the
reconstruction selects (by choice) a **cap fit**: a passive `η'` with `‖η'‖_∞ ≤ M` whose far field
is within `δ` of the data on `C₁ × C₂` (`CapFit`, `capFit`). The true `η` is such a fit, so one
exists; for any fit, the far fields of `η'` and `η` are `2δ`-close on the caps, hence
`capRate (2δ)`-close on `S² × S²`. The far field of the fit (`capData`) is a jointly continuous
(`continuous_uncurry_farFieldData`), hence measurable, full-aperture datum, and NS-5c applies to
it at noise level `capLevel δ = capRate (2δ)`.

## Main results

* `continuous_uncurry_farFieldData`: `(ω, θ) ↦ A_η(ω; θ)` is continuous for passive `η`
  (plane waves are Lipschitz in `L²(X)`, `norm_planeWaveL2_sub_le`).
* `norm_capData_sub_le`: the far field of the cap fit is within `capLevel δ` of the far field of
  `η` on all of `S² × S²`.
* `noisyCapRecon` and `noisyCapRecon_congr`: the reconstruction, and **it depends on the data only
  through its values on `C₁ × C₂`**.
* `norm_noisyCapRecon_sub_fourier_le` (**headline**, explicit): for `0 < δ` with
  `capLevel δ ≤ 1` and `t(capLevel δ) ≥ t₀`,
  `|noisyCapRecon(A) - 𝓕(1_X η)(ξ₀/2π)| ≤ capOmega δ = ω(capRate (2δ))`.
* `capDataThreshold`, `capThresholds_of_le`: an explicit `δ`-threshold below which both side
  conditions hold.
* `tendsto_capOmega` (**headline**): `capOmega δ → 0` as `δ → 0⁺` (cutoff cubes `a > 10R`).
* `noisyCapRecon_capstone`: the two headlines together.

## Scope

Known mathematics (analytic continuation from caps, Isaev–Novikov reconstruction); a
formalization, no novelty claimed. The reconstruction is not constructive: like NS-5a's `dataRecon`
it uses choice, here also to select the cap fit (a quasi-solution over the a-priori class, which
needs the forward map). The rate inherits both losses: `ω(x) ≈ (log 1/x)^{-1/3}` at
`x = (2δ)^{κ₁κ₂} C^{1-κ₁κ₂}`, so `capOmega δ ≈ (κ₁κ₂ log 1/δ)^{-1/3}` with the very small
`κᵢ = 2^{-N(εᵢ)}` of #827. No optimality is claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NoisyDataOnlyLimitedAperture3D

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
open MathlibExt.Analysis.Scattering.NoisyFaceConstantsExplicit3D
open MathlibExt.Analysis.Scattering.NoisyReconstructionChoice3D
open MathlibExt.Analysis.Scattering.LimitedApertureFarField3D
open MathlibExt.Analysis.Scattering.LimitedApertureStability3D

/-! ### Section 1: the far field is jointly continuous -/

section Continuity

variable {X : Set R3}

/-- Plane waves are Lipschitz in the direction, pointwise:
`|e^{ik⟨y,θ⟩} - e^{ik⟨y,θ'⟩}| ≤ |k| ‖y‖ ‖θ - θ'‖`. -/
theorem norm_planeWaveFun_sub_le (k : ℝ) (θ θ' y : R3) :
    ‖planeWaveFun k θ y - planeWaveFun k θ' y‖ ≤ |k| * ‖y‖ * ‖θ - θ'‖ := by
  have h1 : ‖planeWaveFun k θ' y‖ = 1 := norm_planeWaveFun k θ' y
  have hsplit : planeWaveFun k θ y - planeWaveFun k θ' y = planeWaveFun k θ' y *
      (Complex.exp (Complex.I * ((k * ⟪y, θ - θ'⟫ : ℝ) : ℂ)) - 1) := by
    unfold planeWaveFun
    rw [mul_sub, mul_one, ← Complex.exp_add, inner_sub_right]
    congr 2
    push_cast
    ring
  rw [hsplit, norm_mul, h1, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm y (θ - θ')) (abs_nonneg k)

/-- **Plane waves are Lipschitz in `L²(X)`**, with an explicit constant. -/
theorem norm_planeWaveL2_sub_le (hX : MeasurableSet X) {R : ℝ} (hR : 0 ≤ R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (k : ℝ) (θ θ' : R3) :
    ‖planeWaveL2 k θ hXsub - planeWaveL2 k θ' hXsub‖ ≤
      (measureUnivNNReal ((volume : Measure R3).restrict X) : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹ *
        (|k| * R * ‖θ - θ'‖) := by
  have := NovikovVolumeEquation3D.isFiniteMeasure_restrict_X hXsub
  have h := Lp.norm_le_of_ae_bound (f := planeWaveL2 k θ hXsub - planeWaveL2 k θ' hXsub)
    (C := |k| * R * ‖θ - θ'‖) (by positivity) (by
      filter_upwards [Lp.coeFn_sub (planeWaveL2 k θ hXsub) (planeWaveL2 k θ' hXsub),
        planeWaveL2_ae k θ hXsub, planeWaveL2_ae k θ' hXsub, ae_restrict_mem hX]
        with y h1 h2 h3 hy
      rw [h1, Pi.sub_apply, h2, h3]
      have hyR : ‖y‖ ≤ R := by simpa using hXsub hy
      refine (norm_planeWaveFun_sub_le k θ θ' y).trans ?_
      gcongr)
  exact h.trans_eq (by simp)

theorem continuous_planeWaveL2 (hX : MeasurableSet X) {R : ℝ} (hR : 0 ≤ R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (k : ℝ) :
    Continuous fun θ : R3 => planeWaveL2 k θ hXsub := by
  refine continuous_iff_continuousAt.mpr fun θ => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ => norm_nonneg _)
    (fun θ' => norm_planeWaveL2_sub_le hX hR hXsub k θ' θ) ?_
  have h0 : Tendsto (fun θ' : R3 => ‖θ' - θ‖) (𝓝 θ) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id
  simpa using (h0.const_mul (|k| * R)).const_mul
    ((measureUnivNNReal ((volume : Measure R3).restrict X) : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹)

/-- **The far field of a passive contrast is jointly continuous in `(ω, θ)`.** -/
theorem continuous_uncurry_farFieldData {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (hp : IsPassive η) :
    Continuous (Function.uncurry (farFieldData k hX hR hXsub η)) := by
  have hunit := isUnit_of_passive hk hX hR hXsub η hp
  have hpw := continuous_planeWaveL2 hX hR.le hXsub k
  have heq : Function.uncurry (farFieldData k hX hR hXsub η) = fun p : R3 × R3 =>
      ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
        pairCLM η (planeWaveL2 k (-p.1) hXsub)
          (physTotalCLM k hX hR hXsub η hunit (planeWaveL2 k p.2 hXsub)) := by
    funext p
    exact farFieldData_eq_pairCLM k hX hR hXsub η hunit p.1 p.2
  rw [heq]
  exact continuous_const.mul ((pairCLM η).continuous₂.comp ((hpw.comp continuous_fst.neg).prodMk
    ((physTotalCLM k hX hR hXsub η hunit).continuous.comp (hpw.comp continuous_snd))))

theorem measurable_uncurry_farFieldData {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (hp : IsPassive η) :
    Measurable (Function.uncurry (farFieldData k hX hR hXsub η)) :=
  (continuous_uncurry_farFieldData hk hX hR hXsub η hp).measurable

end Continuity

/-! ### Section 2: the cap fit -/

section CapFit

variable {X : Set R3}

/-- `η'` is a **cap fit** of the data `A`: passive, `‖η'‖_∞ ≤ M`, and its far field is within `δ`
of `A` for `ω ∈ B(p₁, ε₁) ∩ S²`, `θ ∈ B(p₂, ε₂) ∩ S²`. Only the cap values of `A` enter. -/
def CapFit (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (M : ℝ) (p₁ p₂ : R3) (ε₁ ε₂ δ : ℝ)
    (A : R3 → R3 → ℂ) (η' : LInfR3 X) : Prop :=
  IsPassive η' ∧ ‖η'‖ ≤ M ∧ ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
    ‖A ω θ - farFieldData k hX hR hXsub η' ω θ‖ ≤ δ

/-- A chosen element of a predicate on contrasts (`0` if there is none). -/
def fitSelect (P : LInfR3 X → Prop) : LInfR3 X :=
  open Classical in if h : ∃ η, P η then h.choose else 0

theorem fitSelect_spec {P : LInfR3 X → Prop} (h : ∃ η, P η) : P (fitSelect P) := by
  unfold fitSelect
  split_ifs with h'
  · exact h'.choose_spec
  · exact absurd h h'

/-- **The cap fit** chosen from the data `A`. -/
def capFit (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (M : ℝ) (p₁ p₂ : R3) (ε₁ ε₂ δ : ℝ)
    (A : R3 → R3 → ℂ) : LInfR3 X :=
  fitSelect (CapFit k hX hR hXsub M p₁ p₂ ε₁ ε₂ δ A)

/-- **The full-aperture datum** read off the cap fit: its far field on `S² × S²`. -/
def capData (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (M : ℝ) (p₁ p₂ : R3) (ε₁ ε₂ δ : ℝ)
    (A : R3 → R3 → ℂ) : R3 → R3 → ℂ :=
  farFieldData k hX hR hXsub (capFit k hX hR hXsub M p₁ p₂ ε₁ ε₂ δ A)

/-- **The cap fit depends on the data only through its values on the caps.** -/
theorem capFit_congr (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (M : ℝ) (p₁ p₂ : R3) (ε₁ ε₂ δ : ℝ)
    {A A' : R3 → R3 → ℂ}
    (hAA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ → A ω θ = A' ω θ) :
    capFit k hX hR hXsub M p₁ p₂ ε₁ ε₂ δ A = capFit k hX hR hXsub M p₁ p₂ ε₁ ε₂ δ A' := by
  have h : CapFit k hX hR hXsub M p₁ p₂ ε₁ ε₂ δ A = CapFit k hX hR hXsub M p₁ p₂ ε₁ ε₂ δ A' := by
    funext η'
    apply propext
    unfold CapFit
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun ω θ hω hθ hω₁ hθ₂ => ?_⟩
      rw [← hAA ω θ hω hθ hω₁ hθ₂]
      exact h3 ω θ hω hθ hω₁ hθ₂
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun ω θ hω hθ hω₁ hθ₂ => ?_⟩
      rw [hAA ω θ hω hθ hω₁ hθ₂]
      exact h3 ω θ hω hθ hω₁ hθ₂
  unfold capFit
  rw [h]

/-- The true contrast is a cap fit of data within `δ` of its far field on the caps, so the
chosen cap fit is one. -/
theorem capFit_spec_of_fit (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (p₁ p₂ : R3) (ε₁ ε₂ δ : ℝ)
    {A : R3 → R3 → ℂ} (η : LInfR3 X) (hη : CapFit k hX hR hXsub M p₁ p₂ ε₁ ε₂ δ A η) :
    CapFit k hX hR hXsub M p₁ p₂ ε₁ ε₂ δ A (capFit k hX hR hXsub M p₁ p₂ ε₁ ε₂ δ A) :=
  fitSelect_spec ⟨η, hη⟩

/-- **The far field of the cap fit is `capRate (2δ)`-close to the true far field on `S² × S²`.** -/
theorem norm_capData_sub_le {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 ≤ M) (η : LInfR3 X) (hp : IsPassive η)
    (hηM : ‖η‖ ≤ M) {p₁ p₂ : R3} (hq₁ : ‖p₁‖ = 1) (hq₂ : ‖p₂‖ = 1) {ε₁ ε₂ δ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hδ : 0 ≤ δ) {A : R3 → R3 → ℂ}
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
      ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ)
    (ω θ : R3) (hω : ‖ω‖ = 1) (hθ : ‖θ‖ = 1) :
    ‖capData k hX hR hXsub M p₁ p₂ ε₁ ε₂ δ A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤
      capRate k hR M ε₁ ε₂ (2 * δ) := by
  obtain ⟨hp', hM', hA'⟩ :=
    capFit_spec_of_fit k hX hR hXsub p₁ p₂ ε₁ ε₂ δ η ⟨hp, hηM, hA⟩
  refine norm_farFieldData_sub_le_capRate hk hX hR hXsub hM _ η hp' hp hM' hηM hq₁ hq₂ hε₁ hε₂
    (by positivity) ?_ ω θ hω hθ
  intro ω' θ' hω' hθ' h₁ h₂
  have e1 := hA ω' θ' hω' hθ' h₁ h₂
  have e2 := hA' ω' θ' hω' hθ' h₁ h₂
  calc ‖farFieldData k hX hR hXsub (capFit k hX hR hXsub M p₁ p₂ ε₁ ε₂ δ A) ω' θ' -
        farFieldData k hX hR hXsub η ω' θ'‖
      = ‖(A ω' θ' - farFieldData k hX hR hXsub η ω' θ') -
          (A ω' θ' - farFieldData k hX hR hXsub
            (capFit k hX hR hXsub M p₁ p₂ ε₁ ε₂ δ A) ω' θ')‖ := by
        congr 1
        ring
    _ ≤ ‖A ω' θ' - farFieldData k hX hR hXsub η ω' θ'‖ +
        ‖A ω' θ' - farFieldData k hX hR hXsub (capFit k hX hR hXsub M p₁ p₂ ε₁ ε₂ δ A) ω' θ'‖ :=
        norm_sub_le _ _
    _ ≤ 2 * δ := by linarith

end CapFit

/-! ### Section 3: the reconstruction and its explicit bound -/

section Recon

variable {X : Set R3}

/-- **The noise level of the cap fit's far field:** `capLevel δ = capRate (2δ)`. -/
def capLevel (k : ℝ) {R : ℝ} (hR : 0 < R) (M ε₁ ε₂ δ : ℝ) : ℝ := capRate k hR M ε₁ ε₂ (2 * δ)

/-- **The explicit rate from cap data:** `capOmega δ = ω(capLevel δ)`. -/
def capOmega (k a R : ℝ) (hR : 0 < R) (M : ℝ) (X : Set R3) (L r Cχ : ℝ) (ξ₀ : R3)
    (ε₁ ε₂ δ : ℝ) : ℝ :=
  omega k a R hR M X L r Cχ ξ₀ (capLevel k hR M ε₁ ε₂ δ)

/-- **The noisy data-only reconstruction from cap data**: NS-5c's `dataRecon` at the parameters
`s = t(capLevel δ)`, `Ξ = s²`, applied to the far field of the cap fit. -/
def noisyCapRecon (k a : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (M : ℝ) {L : ℝ} (hL : 0 < L) (χ : R3 → ℂ) (ξ₀ : R3)
    (p₁ p₂ : R3) (ε₁ ε₂ δ : ℝ) (hs : 0 < choiceT (capLevel k hR M ε₁ ε₂ δ))
    (A : R3 → R3 → ℂ) : ℂ :=
  dataRecon k a hL χ ξ₀ hs (choiceT (capLevel k hR M ε₁ ε₂ δ) ^ 2)
    (trueHBound R L M X (cgoVec2 ξ₀ k (choiceT (capLevel k hR M ε₁ ε₂ δ)))
      (choiceT (capLevel k hR M ε₁ ε₂ δ) ^ 2))
    (trueResid k a R hR M X hL χ ξ₀ hs (choiceT (capLevel k hR M ε₁ ε₂ δ) ^ 2)
      (noiseErr k R hR M X (dirBound k (choiceT (capLevel k hR M ε₁ ε₂ δ) ^ 2) ξ₀
        (choiceT (capLevel k hR M ε₁ ε₂ δ))) (capLevel k hR M ε₁ ε₂ δ)))
    (uniformCut k (dirBound k (choiceT (capLevel k hR M ε₁ ε₂ δ) ^ 2) ξ₀
      (choiceT (capLevel k hR M ε₁ ε₂ δ))) (capLevel k hR M ε₁ ε₂ δ))
    (capData k hX hR hXsub M p₁ p₂ ε₁ ε₂ δ A)

/-- **Data-only from the caps:** the reconstruction depends on the data only through its values
on `C₁ × C₂`. -/
theorem noisyCapRecon_congr (k a : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (M : ℝ) {L : ℝ} (hL : 0 < L) (χ : R3 → ℂ) (ξ₀ : R3)
    (p₁ p₂ : R3) (ε₁ ε₂ δ : ℝ) (hs : 0 < choiceT (capLevel k hR M ε₁ ε₂ δ))
    {A A' : R3 → R3 → ℂ}
    (hAA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ → A ω θ = A' ω θ) :
    noisyCapRecon k a hX hR hXsub M hL χ ξ₀ p₁ p₂ ε₁ ε₂ δ hs A =
      noisyCapRecon k a hX hR hXsub M hL χ ξ₀ p₁ p₂ ε₁ ε₂ δ hs A' := by
  unfold noisyCapRecon capData
  rw [capFit_congr k hX hR hXsub M p₁ p₂ ε₁ ε₂ δ hAA]

/-- **HEADLINE (explicit bound).** For a passive contrast `‖η‖_∞ ≤ M` (`M > 0`) on
`X ⊆ B̄(0, R)` and data `A` within `δ > 0` of its far field for `ω` in the cap `B(p₁, ε₁) ∩ S²`
and `θ` in the cap `B(p₂, ε₂) ∩ S²` (no measurability, nothing off the caps), if
`capLevel δ ≤ 1` and `t(capLevel δ) ≥ choiceT₀` (both hold below `capDataThreshold`), then
`|noisyCapRecon(A) - 𝓕(1_X η)(ξ₀/2π)| ≤ capOmega δ = ω(capRate (2δ))`. -/
theorem norm_noisyCapRecon_sub_fourier_le {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 < M) (η : LInfR3 X)
    (hp : IsPassive η) (hηM : ‖η‖ ≤ M) (ξ₀ : R3) {L : ℝ} (hL : 0 < L) (hRL : 4 * R < L)
    {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ} (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r) {a : ℝ}
    (hχa : ∀ y ∈ openCube a, χ y = 1) (hRa : 2 * R < a) {Cχ : ℝ} (hΔ : ∀ y, ‖Δ χ y‖ ≤ Cχ)
    (hD : ∀ j y, ‖dirDeriv e3 j χ y‖ ≤ Cχ) {p₁ p₂ : R3} (hq₁ : ‖p₁‖ = 1) (hq₂ : ‖p₂‖ = 1)
    {ε₁ ε₂ δ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hδ : 0 < δ)
    (hδ1 : capLevel k hR M ε₁ ε₂ δ ≤ 1)
    (ht : choiceT₀ k L M ≤ choiceT (capLevel k hR M ε₁ ε₂ δ)) {A : R3 → R3 → ℂ}
    (hA : ∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
      ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ) :
    ∃ hs : 0 < choiceT (capLevel k hR M ε₁ ε₂ δ),
      ‖noisyCapRecon k a hX hR hXsub M hL χ ξ₀ p₁ p₂ ε₁ ε₂ δ hs A -
        𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
      capOmega k a R hR M X L r Cχ ξ₀ ε₁ ε₂ δ := by
  obtain ⟨hp', -, -⟩ := capFit_spec_of_fit k hX hR hXsub p₁ p₂ ε₁ ε₂ δ η ⟨hp, hηM, hA⟩
  have hAm : Measurable (Function.uncurry (capData k hX hR hXsub M p₁ p₂ ε₁ ε₂ δ A)) :=
    measurable_uncurry_farFieldData hk hX hR hXsub _ hp'
  have hlev : 0 < capLevel k hR M ε₁ ε₂ δ := capRate_pos hk hR hM ε₁ ε₂ (by positivity)
  exact norm_dataRecon_sub_fourier_le_omega hk hX hR hXsub hM.le η hp hηM ξ₀ hL hRL hr hrL hχ hχc
    hχs hχa hRa hΔ hD hAm hlev hδ1 ht
    (norm_capData_sub_le hk hX hR hXsub hM.le η hp hηM hq₁ hq₂ hε₁ hε₂ hδ.le hA)

end Recon

/-! ### Section 4: an explicit threshold, and the rate tends to zero -/

section Rate

variable {X : Set R3}

/-- **The explicit data threshold for cap data:** `(e^{-t₀³} / C^{1-κ})^{1/κ} / 2`, `κ = κ₁κ₂`,
`C = capConst`, `t₀ = choiceT₀`. Below it `capLevel δ ≤ e^{-t₀³}`. -/
def capDataThreshold (k : ℝ) {R : ℝ} (hR : 0 < R) (M L ε₁ ε₂ : ℝ) : ℝ :=
  (Real.exp (-(choiceT₀ k L M ^ 3)) /
      capConst k hR M ^ (1 - capExponent ε₁ * capExponent ε₂)) ^
    (1 / (capExponent ε₁ * capExponent ε₂)) / 2

theorem capDataThreshold_pos {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {M : ℝ} (hM : 0 < M)
    (L ε₁ ε₂ : ℝ) : 0 < capDataThreshold k hR M L ε₁ ε₂ := by
  have h2 := Real.rpow_pos_of_pos (capConst_pos hk hR hM) (1 - capExponent ε₁ * capExponent ε₂)
  unfold capDataThreshold
  exact div_pos (Real.rpow_pos_of_pos (div_pos (Real.exp_pos _) h2) _) two_pos

theorem capLevel_le_of_le_threshold {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {M : ℝ}
    (hM : 0 < M) {L ε₁ ε₂ δ : ℝ} (hδ : 0 ≤ δ) (hδt : δ ≤ capDataThreshold k hR M L ε₁ ε₂) :
    capLevel k hR M ε₁ ε₂ δ ≤ Real.exp (-(choiceT₀ k L M ^ 3)) := by
  have hκ : 0 < capExponent ε₁ * capExponent ε₂ :=
    mul_pos (capExponent_pos ε₁) (capExponent_pos ε₂)
  have hCκ := Real.rpow_pos_of_pos (capConst_pos hk hR hM) (1 - capExponent ε₁ * capExponent ε₂)
  have hq : 0 ≤ Real.exp (-(choiceT₀ k L M ^ 3)) /
      capConst k hR M ^ (1 - capExponent ε₁ * capExponent ε₂) :=
    (div_pos (Real.exp_pos _) hCκ).le
  have h2δ : 2 * δ ≤ (Real.exp (-(choiceT₀ k L M ^ 3)) /
      capConst k hR M ^ (1 - capExponent ε₁ * capExponent ε₂)) ^
        (1 / (capExponent ε₁ * capExponent ε₂)) := by
    unfold capDataThreshold at hδt
    linarith
  have h1 := Real.rpow_le_rpow (by positivity) h2δ hκ.le
  rw [← Real.rpow_mul hq, one_div_mul_cancel hκ.ne', Real.rpow_one] at h1
  unfold capLevel
  rw [capRate_eq hk hR hM ε₁ ε₂ (by positivity)]
  exact (le_div_iff₀ hCκ).mp h1

theorem le_choiceT_of_le_exp {x T : ℝ} (hx : 0 < x) (hT : 0 ≤ T)
    (h : x ≤ Real.exp (-(T ^ 3))) : T ≤ choiceT x := by
  have hlog : T ^ 3 ≤ Real.log x⁻¹ := by
    have h1 := Real.log_le_log hx h
    rw [Real.log_exp] at h1
    rw [Real.log_inv]
    linarith
  calc T = (T ^ 3) ^ (((3 : ℕ) : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hT (by norm_num)).symm
    _ = (T ^ 3) ^ (1 / 3 : ℝ) := by norm_num
    _ ≤ Real.log x⁻¹ ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (pow_nonneg hT 3) hlog (by norm_num)
    _ = choiceT x := rfl

/-- **Below `capDataThreshold`, both side conditions of the headline hold.** -/
theorem capThresholds_of_le {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {M : ℝ} (hM : 0 < M)
    {L ε₁ ε₂ δ : ℝ} (hδ : 0 < δ) (hδt : δ ≤ capDataThreshold k hR M L ε₁ ε₂) :
    capLevel k hR M ε₁ ε₂ δ ≤ 1 ∧ choiceT₀ k L M ≤ choiceT (capLevel k hR M ε₁ ε₂ δ) := by
  have hle := capLevel_le_of_le_threshold hk hR hM hδ.le hδt
  have hT := one_le_choiceT₀ k L M
  have hlev : 0 < capLevel k hR M ε₁ ε₂ δ := capRate_pos hk hR hM ε₁ ε₂ (by positivity)
  refine ⟨hle.trans (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (pow_nonneg (by linarith) 3))), ?_⟩
  exact le_choiceT_of_le_exp hlev (by linarith) hle

/-- `capLevel δ → 0⁺` as `δ → 0⁺`. -/
theorem tendsto_capLevel {k : ℝ} (hk : 0 < k) {R : ℝ} (hR : 0 < R) {M : ℝ} (hM : 0 < M)
    (ε₁ ε₂ : ℝ) : Tendsto (capLevel k hR M ε₁ ε₂) (𝓝[>] 0) (𝓝[>] 0) := by
  have hκ : 0 < capExponent ε₁ * capExponent ε₂ :=
    mul_pos (capExponent_pos ε₁) (capExponent_pos ε₂)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h2 : Tendsto (fun δ : ℝ => 2 * δ) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul 2
    have h3 := ((Real.continuousAt_rpow_const 0 (capExponent ε₁ * capExponent ε₂)
      (Or.inr hκ.le)).tendsto.comp h2).mul_const
        (capConst k hR M ^ (1 - capExponent ε₁ * capExponent ε₂))
    rw [Real.zero_rpow hκ.ne', zero_mul] at h3
    refine (h3.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ' : (0 : ℝ) ≤ 2 * δ := by have : (0 : ℝ) < δ := hδ; positivity
    exact (capRate_eq hk hR hM ε₁ ε₂ hδ').symm
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact capRate_pos hk hR hM ε₁ ε₂ (by have : (0 : ℝ) < δ := hδ; positivity)

/-- **HEADLINE (the rate tends to zero).** For cutoff cubes `a > 10R`, `capOmega δ → 0` as
`δ → 0⁺`. -/
theorem tendsto_capOmega {k : ℝ} (hk : 0 < k) {a R : ℝ} (hR : 0 < R) {M : ℝ} (hM : 0 < M)
    (X : Set R3) {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 ≤ r) {Cχ : ℝ} (hCχ : 0 ≤ Cχ) (ξ₀ : R3)
    (ε₁ ε₂ : ℝ) (h10 : 10 * R < a) :
    Tendsto (capOmega k a R hR M X L r Cχ ξ₀ ε₁ ε₂) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_omega hk hR hM.le X hL hr hCχ ξ₀ h10).comp (tendsto_capLevel hk hR hM ε₁ ε₂)

/-- **CAPSTONE: noisy data-only reconstruction from limited-aperture data** (3D, passive
media, all constants explicit). For `0 < δ ≤ capDataThreshold` and data `A` within `δ` of the
far field of a passive `η` (`‖η‖_∞ ≤ M`) on the open caps `C₁ × C₂`, the reconstruction
`noisyCapRecon`, which reads `A` only on `C₁ × C₂`, is within `capOmega δ` of
`𝓕(1_X η)(ξ₀/2π)`; and `capOmega δ → 0` as `δ → 0⁺` when `a > 10R`. -/
theorem noisyCapRecon_capstone {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) {R : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {M : ℝ} (hM : 0 < M) (ξ₀ : R3) {L : ℝ}
    (hL : 0 < L) (hRL : 4 * R < L) {r : ℝ} (hr : 0 < r) (hrL : r < L / 2) {χ : R3 → ℂ}
    (hχ : ContDiff ℝ (↑(⊤ : ℕ∞)) χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ ball 0 r)
    {a : ℝ} (hχa : ∀ y ∈ openCube a, χ y = 1) (h10 : 10 * R < a) {Cχ : ℝ}
    (hΔ : ∀ y, ‖Δ χ y‖ ≤ Cχ) (hD : ∀ j y, ‖dirDeriv e3 j χ y‖ ≤ Cχ) {p₁ p₂ : R3}
    (hq₁ : ‖p₁‖ = 1) (hq₂ : ‖p₂‖ = 1) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    0 < capDataThreshold k hR M L ε₁ ε₂ ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ capDataThreshold k hR M L ε₁ ε₂ →
      ∀ η : LInfR3 X, IsPassive η → ‖η‖ ≤ M → ∀ A : R3 → R3 → ℂ,
      (∀ ω θ : R3, ‖ω‖ = 1 → ‖θ‖ = 1 → dist ω p₁ < ε₁ → dist θ p₂ < ε₂ →
        ‖A ω θ - farFieldData k hX hR hXsub η ω θ‖ ≤ δ) →
      ∃ hs : 0 < choiceT (capLevel k hR M ε₁ ε₂ δ),
        ‖noisyCapRecon k a hX hR hXsub M hL χ ξ₀ p₁ p₂ ε₁ ε₂ δ hs A -
          𝓕 (contrastExt X η) ((2 * Real.pi)⁻¹ • ξ₀)‖ ≤
        capOmega k a R hR M X L r Cχ ξ₀ ε₁ ε₂ δ) ∧
    Tendsto (capOmega k a R hR M X L r Cχ ξ₀ ε₁ ε₂) (𝓝[>] 0) (𝓝 0) := by
  have hCχ : 0 ≤ Cχ := (norm_nonneg _).trans (hΔ 0)
  refine ⟨capDataThreshold_pos hk hR hM L ε₁ ε₂, fun δ hδ hδt η hp hηM A hA => ?_,
    tendsto_capOmega hk hR hM X hL hr.le hCχ ξ₀ ε₁ ε₂ h10⟩
  obtain ⟨h1, ht⟩ := capThresholds_of_le hk hR hM hδ hδt
  exact norm_noisyCapRecon_sub_fourier_le hk hX hR hXsub hM η hp hηM ξ₀ hL hRL hr hrL hχ hχc hχs
    hχa (by linarith) hΔ hD hq₁ hq₂ hε₁ hε₂ hδ h1 ht hA

end Rate

end MathlibExt.Analysis.Scattering.NoisyDataOnlyLimitedAperture3D
