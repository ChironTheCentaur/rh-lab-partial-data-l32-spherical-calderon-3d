/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.FiniteDimVisibleModelClass
public import MathlibExt.Analysis.Scattering.RoughContrastStability

/-!
# Master theorem of diffraction tomography on a visible model class

`closedForm_nonlinear_diffraction_tomography_master_theorem` assumes the global contraction
`‖P_X P_{jointMask Y}‖ ≤ α < 1`, which `RealApertureFUPObstruction` shows to be false for every
bounded (Ewald) aperture, and it states box duality for `C²` fields solving the Helmholtz
equation pointwise, which forces the contrast to be continuous. This file restates the theorem
with both hypotheses replaced by ones that real data meet.

* `VisibleMasterConclusion`: the four-pillar conclusion. Against the original statement:
  the Born branch runs on a model class `V ≤ SupportedL2 X` with `VisibleOn Y hY V c`, using the
  bounded left inverse `visibleLeftInverse` in place of the Papoulis-Gerchberg operator; the
  box-duality clauses (3D far-field/flux identity, `d`-dimensional CGO representation) are the
  weak versions of `RoughContrastBoxDuality` for `C¹` fields and bounded measurable contrast;
  and the weak far-field stability bound of `RoughContrastStability` is added.
* `master_theorem_of_visibleOn`: the conclusion from `VisibleOn Y hY V c`.
* `master_theorem_of_fup`: the original hypothesis gives the conclusion on the full class
  `V = SupportedL2 X`, with `c = 1 - α`.
* `master_theorem_of_finiteDimensional`: for every finite-dimensional model class and views one
  of which observes a ball of frequencies, there is a margin `c > 0` for which the conclusion
  holds for every contrast of the class below the threshold. No hypothesis on operator norms.
* `multiAngle_totalField_distributional_pde`: the distributional Helmholtz equation of the
  multi-view total field for every contrast with `‖G‖ ‖η‖ < 1` (no visibility hypothesis).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.VisibleModelClassMasterTheorem

open MeasureTheory FourierTransform Metric Set Filter Topology _root_.InnerProductSpace Laplacian
open scoped ComplexConjugate ENNReal Pointwise RealInnerProductSpace SchwartzMap

open MathlibExt.Analysis.Fourier.FractalUncertaintyPrelims
open MathlibExt.Analysis.Scattering.InverseBornSeries
open MathlibExt.Analysis.Scattering.InverseBornSeries.LippmannSchwingerSystem
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.SuperEwaldWitnesses
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.DoublyTruncatedNoisyTomography
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation
open MathlibExt.Analysis.Scattering.NoisyFaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.BornCGOHybridTomography3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.ScatteringAmplitudeToCGO3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BeurlingAhlforsFUPTomography
open MathlibExt.Analysis.Scattering.FockBeurlingDichotomy
open MathlibExt.Analysis.BeurlingAhlfors
open MathlibExt.Analysis.BeurlingAhlforsSharpBound
open MathlibExt.Analysis.InnerProductSpace.FockBergerCoburn
open MathlibExt.Analysis.InnerProductSpace.BergerCoburnRefutation
open MathlibExt.Analysis.Scattering.BeltramiCGOInversion
open MathlibExt.Analysis.Scattering.GlobalNonlinearDiffractionTomography
open scoped ENNReal
open MathlibExt.Analysis.Scattering.RoughContrastBoxDuality
open MathlibExt.Analysis.Scattering.RoughContrastStability
open MathlibExt.Analysis.Scattering.RealApertureFUPObstruction
open MathlibExt.Analysis.Scattering.RestrictedVisibilityBornInversion3D
open MathlibExt.Analysis.Scattering.RealApertureVisibleModelClass
open MathlibExt.Analysis.Scattering.FiniteDimVisibleModelClass

/-! ### Section 1: The forward equation needs no visibility -/

section Forward

variable {ι : Type*} [Fintype ι]

/-- **Distributional Helmholtz equation of the multi-view total field.** For every contrast
with `‖G‖ ‖η‖ < 1` the total field of each view solves `Δu + k² (1 + η) u = 0` in the sense of
distributions. No hypothesis on the aperture. -/
theorem multiAngle_totalField_distributional_pde (k : ι → ℝ) (θ : ι → R3)
    (hθ : ∀ j, ‖θ j‖ = 1) {X : Set R3} (hX : MeasurableSet X) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {η : SupportedL2 X hX}
    (hG : ‖(multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub).G‖ * ‖η‖ < 1) (j : ι)
    (φ : 𝓢(R3, ℂ)) :
    ∫ x : R3, totalWavefield3D (k j) (θ j) η
          ((multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub).totalField η j) x *
        (Δ φ x + (k j : ℂ) ^ 2 * (1 + X.indicator (η : L2R 3) x) * φ x) = 0 := by
  let S := multiAngleHelmholtz3DSystem k θ hX Y hY hR hXsub
  have hls : ∀ᵐ x ∂((volume : Measure R3).restrict X),
      S.totalField η j x = totalWavefield3D (k j) (θ j) η (S.totalField η j) x := by
    have hLS : S.totalField η = S.u₀ + S.G η (S.totalField η) := S.lippmannSchwinger_eq hG
    have hLSj : S.totalField η j =
        incidentPlaneWave (k j) (θ j) X +
          helmholtzVolumeOp (k j) hX hR hXsub η (S.totalField η j) := by
      have h := congrFun hLS j
      simpa [S, multiAngleHelmholtz3DSystem, multiAngleIncidentWave, multiAngleVolumeBilin_apply,
        helmholtzVolumeBilin_apply] using h
    have hadd := Lp.coeFn_add (incidentPlaneWave (k j) (θ j) X)
      (helmholtzVolumeOp (k j) hX hR hXsub η (S.totalField η j))
    rw [← hLSj] at hadd
    filter_upwards [hadd, incidentPlaneWave_coeFn (k j) (θ j) X,
      helmholtzVolumeOp_coeFn (k j) hX hR hXsub η (S.totalField η j)] with x hx1 hx2 hx3
    rw [hx1, Pi.add_apply, hx2, hx3]
    rfl
  exact helmholtz_lippmannSchwinger_distributional_pde (k j) (hθ j) hR hXsub hls φ

/-- The noisy threshold `(ρ/4) · sharpDataRadius` implies `g ‖η‖ < 1` and the exact-recovery
threshold `sharpDataRadius / 2`. -/
theorem lt_one_and_lt_half_of_lt_quarter {a r ρ : ℝ} (hr : 0 ≤ r) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (h : a < (ρ / 4) * sharpDataRadius r) : a < 1 ∧ a < sharpDataRadius r / 2 := by
  have hpos := sharpDataRadius_pos hr
  have hle := sharpDataRadius_le_one hr
  constructor <;> nlinarith

end Forward

/-! ### Section 2: The restated conclusion -/

section Conclusion

variable {ι : Type*} [Fintype ι]

/-- **Four-pillar conclusion of the master theorem on a visible model class.** The statement of
`closedForm_nonlinear_diffraction_tomography_master_theorem` with the Born branch run on the
model class `V` through `visibleLeftInverse`, and box duality in weak form for `C¹` fields and
bounded measurable contrast on the `δb`-neighbourhood of the box. -/
def VisibleMasterConclusion (ν M B α_s : ℝ) (k : ι → ℝ) (θ : ι → R3) {X3 : Set R3}
    (hX3 : MeasurableSet X3) (Y : ι → Set R3) (hY : ∀ j, MeasurableSet (Y j)) {R3_rad : ℝ}
    (hR3 : 0 < R3_rad) (hX3sub : X3 ⊆ Metric.closedBall (0 : R3) R3_rad)
    {V : Submodule ℂ (L2R 3)} (hV : V ≤ SupportedL2 X3 hX3) [CompleteSpace V] {c_vis : ℝ}
    (hcv : 0 < c_vis) (hvis : VisibleOn Y hY V c_vis) (ρ : ℝ) (η_weak : V) {L3 : ℝ}
    (hRL3 : 2 * R3_rad < L3) {m : ℕ} (hd : 3 ≤ m + 1) {Xd : Set (Rd (m + 1))}
    (hXd : MeasurableSet Xd) {Rd_rad : ℝ} (hRd : 0 < Rd_rad)
    (hXdsub : Xd ⊆ Metric.closedBall (0 : Rd (m + 1)) Rd_rad) {Ld : ℝ}
    (hRLd : 2 * Rd_rad < Ld) (k₀ δb : ℝ) : Prop :=
  -- Pillar 1: 2D Quasiconformal FUP, sharp 1.547 L^p, Heat-Beurling & Berger-Coburn dichotomy
  ((∃ (β C hStar : ℝ), 0 < β ∧ 0 < C ∧ 0 < hStar ∧ hStar ≤ 1 / 100 ∧
      ∀ (h : ℝ) (X Y2 : Set R2) (_hX : MeasurableSet X) (hY2 : MeasurableSet Y2),
        h ∈ Set.Ioo 0 hStar → X ⊆ cube (-1) 1 → PorousOnBalls ν h 1 X →
        Y2 ⊆ cube (-h⁻¹) h⁻¹ → PorousOnLines ν 1 h⁻¹ Y2 →
        ∀ (μ : Lp ℂ ∞ (volume : Measure R2)),
          ‖μ‖ ≤ M → (μ : R2 → ℂ) =ᵐ[volume.restrict Xᶜ] 0 →
          ‖mulR2CLM μ * beurlingR2CLM * spectralProj Y2 hY2‖ ≤ 1 / 2 ∧
          ‖((mulR2CLM μ).restrictScalars ℝ).comp
              (conjR2CLM.comp
                ((beurlingR2CLM.restrictScalars ℝ).comp
                  ((spectralProj Y2 hY2).restrictScalars ℝ)))‖ ≤ 1 / 2) ∧
    (∀ p' : ℝ, 1 < p' → IsBound p' ((1547 / 1000 : ℝ) * (pstar p' - 1))) ∧
    (∀ {t : ℝ} (ht : 0 ≤ t),
      heatFlowR2 t ht * beurlingR2CLM = beurlingR2CLM * heatFlowR2 t ht) ∧
    (∃ g : ℂ → ℂ, Measurable g ∧
      (∀ a : ℂ, Integrable (fun z => ‖g z * coherent a z‖ ^ 2) fockMeasure) ∧
      ToeplitzBounded g ∧ ¬ MemLp g ∞ (volume : Measure ℂ) ∧
      ¬ (∃ C : ℝ, ∀ z : ℂ, ‖heatTransform g z‖ ≤ C))) ∧
  -- Pillar 2: 3D Born branch on the model class + CGO + weak far-field/flux duality + stability
  ((∀ (j : ι) (φ : 𝓢(R3, ℂ)),
      ∫ x : R3, totalWavefield3D (k j) (θ j) (modelInclusion hV η_weak)
            ((multiAngleHelmholtz3DSystem k θ hX3 Y hY hR3 hX3sub).totalField
              (modelInclusion hV η_weak) j) x *
          (Δ φ x + (k j : ℂ) ^ 2 *
            (1 + X3.indicator ((modelInclusion hV η_weak : SupportedL2 X3 hX3) : L2R 3) x) *
              φ x) = 0) ∧
    (visibleHelmholtz3DSystem k θ hX3 Y hY hR3 hX3sub hV).invBornSum
        (visibleLeftInverse Y hY V hcv hvis)
        ((multiAngleHelmholtz3DSystem k θ hX3 Y hY hR3 hX3sub).forwardMap
          (modelInclusion hV η_weak)) = η_weak ∧
    (∃ (δ₀ C_opt : ℝ), 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 0 ≤ C_opt ∧
      ∀ (δ : ℝ) (ϕ_δ : ι → L2R 3), 0 < δ → δ < δ₀ →
        ‖ϕ_δ - (multiAngleHelmholtz3DSystem k θ hX3 Y hY hR3 hX3sub).forwardMap
          (modelInclusion hV η_weak)‖ ≤ δ →
        ‖invBornPartialSum (visibleHelmholtz3DSystem k θ hX3 Y hY hR3 hX3sub hV)
            (visibleLeftInverse Y hY V hcv hvis) ϕ_δ
            (max 1 (optimalTruncOrder ρ δ)) - η_weak‖ ≤ C_opt * δ) ∧
    (∀ (η : LInfR3 X3) (ξ : R3) {s : ℝ} (hs : 0 < s),
      farFieldComplexL23D k₀ η (cgoWavefieldL2 hX3 hR3 hX3sub ξ k₀ η hs hRL3)
          (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k₀ s)) =
        ((4 * Real.pi : ℝ) : ℂ)⁻¹ * cgoScatteringTransform hX3 hR3 hX3sub k₀ η ξ s hRL3) ∧
    (∀ (η : LInfR3 X3) (ξ : R3) {s : ℝ} (_hs : 0 < s) {u : R3 → ℂ} (hu : ContDiff ℝ 1 u),
      IsWeakHelmholtzOn (Metric.thickening δb (boxSetND (cgoFrame ξ) L3)) k₀
        (fun x => ((k₀ ^ 2 : ℝ) : ℂ) * contrastExt X3 η x) u →
      farFieldComplexExt3D k₀ (lInfToSupportedL2 hX3 hR3 hX3sub η)
          (continuousToLInfR3 hX3 hX3sub hu.continuous)
          (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k₀ s)) =
        -((4 * Real.pi : ℝ) : ℂ)⁻¹ *
          boxBoundaryFluxND (cgoFrame ξ) L3
            (cgoPlaneWaveND (negCVecND (toComplexVec3ND (cgoVec1 ξ k₀ s)))) u) ∧
    (∀ {η₁ η₂ : LInfR3 X3} (ξ : R3) {s : ℝ} (_hs : 0 < s) {u₁ u₂ : R3 → ℂ}
      (hu₁ : ContDiff ℝ 1 u₁) (hu₂ : ContDiff ℝ 1 u₂) {δD δN : ℝ},
      IsWeakHelmholtzOn (Metric.thickening δb (boxSetND (cgoFrame ξ) L3)) k₀
        (fun x => ((k₀ ^ 2 : ℝ) : ℂ) * contrastExt X3 η₁ x) u₁ →
      IsWeakHelmholtzOn (Metric.thickening δb (boxSetND (cgoFrame ξ) L3)) k₀
        (fun x => ((k₀ ^ 2 : ℝ) : ℂ) * contrastExt X3 η₂ x) u₂ →
      (∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L3 →
        ‖u₁ (boxPoint (cgoFrame ξ) j (L3 / 2) y) - u₂ (boxPoint (cgoFrame ξ) j (L3 / 2) y)‖ ≤
            δD ∧
        ‖u₁ (boxPoint (cgoFrame ξ) j (-L3 / 2) y) -
            u₂ (boxPoint (cgoFrame ξ) j (-L3 / 2) y)‖ ≤ δD) →
      (∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L3 →
        ‖dirDeriv (cgoFrame ξ) j (fun x => u₁ x - u₂ x)
            (boxPoint (cgoFrame ξ) j (L3 / 2) y)‖ ≤ δN ∧
        ‖dirDeriv (cgoFrame ξ) j (fun x => u₁ x - u₂ x)
            (boxPoint (cgoFrame ξ) j (-L3 / 2) y)‖ ≤ δN) →
      ‖farFieldComplexExt3D k₀ (lInfToSupportedL2 hX3 hR3 hX3sub η₁)
          (continuousToLInfR3 hX3 hX3sub hu₁.continuous)
          (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k₀ s)) -
        farFieldComplexExt3D k₀ (lInfToSupportedL2 hX3 hR3 hX3sub η₂)
          (continuousToLInfR3 hX3 hX3sub hu₂.continuous)
          (sphereComplexMap (cgoFrame ξ) (cgoPhi ξ s) (cgoTheta k₀ s))‖ ≤
        3 * L3 ^ 2 / (2 * Real.pi) *
          (δN + (‖ξ‖ / 2 + cgoAlpha k₀ s + cgoBeta ξ s) * δD) *
          Real.exp ((L3 / 2) * cgoBeta ξ s))) ∧
  -- Pillar 3: All-dimension d ≥ 3 arbitrary-contrast CGO + weak box Green representation
  ((∀ η : LInfRd (m + 1) Xd, ∀ ξ : Rd (m + 1), Tendsto (fun s : ℝ =>
      ((k₀ ^ 2 : ℝ) : ℂ)⁻¹ * cgoScatteringTransformND hd hXd hRd hXdsub k₀ η ξ s hRLd)
      atTop (𝓝 (𝓕 (contrastExtND Xd η) ((2 * Real.pi)⁻¹ • ξ)))) ∧
    (∀ η₁ η₂ : LInfRd (m + 1) Xd,
      (∀ ξ : Rd (m + 1), ∀ᶠ s in atTop,
        cgoScatteringTransformND hd hXd hRd hXdsub k₀ η₁ ξ s hRLd =
          cgoScatteringTransformND hd hXd hRd hXdsub k₀ η₂ ξ s hRLd) → η₁ = η₂) ∧
    (∀ (ξ : Rd (m + 1)) (s : ℝ) {Mq : ℝ} {q u : Rd (m + 1) → ℂ}, ContDiff ℝ 1 u →
      AEStronglyMeasurable q volume → (∀ᵐ x ∂volume, ‖q x‖ ≤ Mq) →
      IsWeakHelmholtzOn (Metric.thickening δb (boxSetND (cgoFrameND hd ξ) Ld)) k₀ q u →
      ∫ x in boxSetND (cgoFrameND hd ξ) Ld,
          Complex.exp (-Complex.I * evalRND (cgoVec1ND hd ξ k₀ s) x) * q x * u x =
        -boxBoundaryFluxND (cgoFrameND hd ξ) Ld
          (cgoPlaneWaveND (negCVecND (cgoVec1ND hd ξ k₀ s))) u) ∧
    (let X₁ : Set (Rd (m + 1)) := Metric.closedBall (0 : Rd (m + 1)) 1;
      let hX₁ : MeasurableSet X₁ := isClosed_closedBall.measurableSet;
      ∃ (η₀ : LInfRd (m + 1) X₁) (S_H : ℝ), 0 ≤ S_H ∧
        B < ‖(memLp_two_contrastExtND hX₁ zero_lt_one Subset.rfl η₀).toLp
            (contrastExtND X₁ η₀)‖ ∧
        Integrable (fun ζ : Rd (m + 1) =>
          ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExtND X₁ η₀) ζ‖ ^ 2) volume ∧
        (∫ ζ : Rd (m + 1), ‖ζ‖ ^ (2 * α_s) * ‖𝓕 (contrastExtND X₁ η₀) ζ‖ ^ 2 ≤ S_H ^ 2))) ∧
  -- Pillar 4: Three-tier stability rate separation O(δ) ≪ O(δ^γ) ≪ O((log(1/δ))^{-γ})
  (let γ := stabilityExponent α_s (m + 1);
    0 < γ ∧ γ < 1 ∧
    Tendsto (fun δ : ℝ => δ / δ ^ γ) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun δ : ℝ => δ ^ γ / (Real.log (1 / δ)) ^ (-γ)) (𝓝[>] 0) (𝓝 0))

end Conclusion

/-! ### Section 3: The master theorem on a visible model class -/

section Master

variable {ι : Type*} [Fintype ι]

/-- **MASTER THEOREM ON A VISIBLE MODEL CLASS.** The four-pillar conclusion holds for every
complete model class `V ≤ SupportedL2 X` that the aperture sees with a margin `c_vis > 0`, for
every contrast of the class below the explicit threshold. The global contraction
`‖P_X P_{jointMask Y}‖ ≤ α < 1` is not assumed, and box duality is stated for `C¹` weak
solutions with bounded measurable contrast. -/
theorem master_theorem_of_visibleOn (ν : ℝ) (hν : 0 < ν) (k : ι → ℝ) (θ : ι → R3)
    (hθ : ∀ j, ‖θ j‖ = 1) {X3 : Set R3} (hX3 : MeasurableSet X3) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R3_rad : ℝ} (hR3 : 0 < R3_rad)
    (hX3sub : X3 ⊆ Metric.closedBall (0 : R3) R3_rad) {V : Submodule ℂ (L2R 3)}
    (hV : V ≤ SupportedL2 X3 hX3) [CompleteSpace V] {c_vis ρ : ℝ} (hcv : 0 < c_vis)
    (hvis : VisibleOn Y hY V c_vis) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {η_weak : V}
    (hη_weak : maxWavenumber k ^ 2 * Real.sqrt (R3_rad / (2 * Real.pi)) * ‖η_weak‖ <
      (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * c_vis⁻¹))
    {L3 : ℝ} (hRL3 : 2 * R3_rad < L3) {m : ℕ} (hd : 3 ≤ m + 1) {Xd : Set (Rd (m + 1))}
    (hXd : MeasurableSet Xd) {Rd_rad : ℝ} (hRd : 0 < Rd_rad)
    (hXdsub : Xd ⊆ Metric.closedBall (0 : Rd (m + 1)) Rd_rad) {Ld : ℝ}
    (hRLd : 2 * Rd_rad < Ld) {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {M B α_s c δb : ℝ} (hM : 0 ≤ M)
    (hB : 0 < B) (hαs : 0 < α_s) (hc : 0 < c) (hδb : 0 < δb) :
    VisibleMasterConclusion ν M B α_s k θ hX3 Y hY hR3 hX3sub hV hcv hvis ρ η_weak hRL3 hd hXd
      hRd hXdsub hRLd k₀ δb := by
  have hp2 := nonlinear_diffraction_tomography_2D_quasiconformal_pillar ν hν M hM
  have hpnd := nonlinear_diffraction_tomography_ND_unified_pillar hd hXd hRd hXdsub hk₀
    hM hB hαs hRLd hc
  have hrate := tomography_three_tier_rate_separation hαs (by omega : 1 ≤ m + 1)
  have hr : 0 ≤ Real.sqrt (Fintype.card ι : ℝ) * c_vis⁻¹ := by positivity
  obtain ⟨hlt1, hhalf⟩ := lt_one_and_lt_half_of_lt_quarter hr hρ0 hρ1 hη_weak
  have hG : ‖(multiAngleHelmholtz3DSystem k θ hX3 Y hY hR3 hX3sub).G‖ *
      ‖modelInclusion hV η_weak‖ < 1 := by
    have hG_le : ‖(multiAngleHelmholtz3DSystem k θ hX3 Y hY hR3 hX3sub).G‖ ≤
        maxWavenumber k ^ 2 * Real.sqrt (R3_rad / (2 * Real.pi)) :=
      norm_multiAngleVolumeBilin_le k hX3 hR3 hX3sub
    have hincl : ‖modelInclusion hV η_weak‖ ≤ ‖η_weak‖ := by
      have h := (modelInclusion hV).le_opNorm η_weak
      have h1 := norm_modelInclusion_le hV
      nlinarith [norm_nonneg η_weak]
    refine lt_of_le_of_lt ?_ hlt1
    exact mul_le_mul hG_le hincl (norm_nonneg _) (by positivity)
  have hLd : 0 < Ld := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨hsup, hsharp, hcomm, g, hg1, hg2, hg3, hg4, hg5, -⟩ := hp2
    exact ⟨hsup, hsharp, hcomm, ⟨g, hg1, hg2, hg3, hg4, hg5⟩⟩
  · refine ⟨fun j φ => multiAngle_totalField_distributional_pde k θ hθ hX3 Y hY hR3 hX3sub hG j φ,
      (multiAngle_helmholtz3D_closedForm_of_visibleOn k θ hX3 Y hY hR3 hX3sub hV hcv hvis
        hhalf).tsum_eq,
      multiAngle_helmholtz3D_noisy_optimal_rate_of_visibleOn k θ hX3 Y hY hR3 hX3sub hV hcv hvis
        hρ0 hρ1 hη_weak,
      fun η ξ {s} hs =>
        (physical_farField_to_cgo_inversion_capstone_3D hX3 hR3 hX3sub hk₀ hRL3 η ξ hs).2.2.1,
      fun η ξ {s} hs {u} hu hweak =>
        farField_cgo_eq_neg_inv_fourPi_boxBoundaryFlux_3D_weak hX3 hR3 hX3sub hRL3 hδb hk₀ η ξ hs
          hu hweak,
      fun {η₁ η₂} ξ {s} hs {u₁ u₂} hu₁ hu₂ {δD δN} hweak₁ hweak₂ hD hN =>
        norm_farField_cgo_sub_le_of_box_cauchy_perturbation_3D_weak hX3 hR3 hX3sub hRL3 hδb hk₀ ξ
          hs hu₁ hu₂ hweak₁ hweak₂ hD hN⟩
  · exact ⟨hpnd.1.2.1, hpnd.1.2.2.1,
      fun ξ s {Mq q u} hu hq hqM hweak =>
        cgo_scattering_eq_neg_boxBoundaryFlux_ND_weak hd ξ k₀ s hLd hδb hu hq hqM hweak,
      hpnd.1.2.2.2⟩
  · exact ⟨hrate.1, hrate.2.1, hrate.2.2.2.2.2.1, hrate.2.2.2.2.2.2⟩

/-- **The original hypothesis is a special case.** Under the global contraction
`‖P_X P_{jointMask Y}‖ ≤ α < 1` of the original master theorem, the conclusion holds on the full
class `V = SupportedL2 X` with margin `1 - α`, at the original smallness threshold. -/
@[deprecated "takes the refuted hypothesis ‖P_X P_{jointMask Y}‖ ≤ α < 1, false for every \
  bounded (Ewald) aperture and support of positive volume: \
  RealApertureFUPObstruction.born_branch_fup_hypothesis_false_of_ewald (atlas-lean PR #728). \
  Use PhysicalFarFieldMasterTheorem.physical_master_theorem or \
  VisibleModelClassMasterTheorem.master_theorem_of_visibleOn." (since := "2026-12-17")]
theorem master_theorem_of_fup (ν : ℝ) (hν : 0 < ν) (k : ι → ℝ) (θ : ι → R3)
    (hθ : ∀ j, ‖θ j‖ = 1) {X3 : Set R3} (hX3 : MeasurableSet X3) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R3_rad : ℝ} (hR3 : 0 < R3_rad)
    (hX3sub : X3 ⊆ Metric.closedBall (0 : R3) R3_rad) {α_fup ρ : ℝ}
    (hnorm : ‖spatialProj X3 hX3 * spectralProj (jointMask Y) (measurableSet_jointMask Y hY)‖ ≤
      α_fup)
    (hα1 : α_fup < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {η_weak : SupportedL2 X3 hX3}
    (hη_weak : maxWavenumber k ^ 2 * Real.sqrt (R3_rad / (2 * Real.pi)) * ‖η_weak‖ <
      (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * (1 - α_fup)⁻¹))
    {L3 : ℝ} (hRL3 : 2 * R3_rad < L3) {m : ℕ} (hd : 3 ≤ m + 1) {Xd : Set (Rd (m + 1))}
    (hXd : MeasurableSet Xd) {Rd_rad : ℝ} (hRd : 0 < Rd_rad)
    (hXdsub : Xd ⊆ Metric.closedBall (0 : Rd (m + 1)) Rd_rad) {Ld : ℝ}
    (hRLd : 2 * Rd_rad < Ld) {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {M B α_s c δb : ℝ} (hM : 0 ≤ M)
    (hB : 0 < B) (hαs : 0 < α_s) (hc : 0 < c) (hδb : 0 < δb) :
    VisibleMasterConclusion ν M B α_s k θ hX3 Y hY hR3 hX3sub (le_refl (SupportedL2 X3 hX3))
      (sub_pos.mpr hα1) (visibleOn_supportedL2_of_fup hX3 Y hY hnorm hα1) ρ η_weak hRL3 hd hXd
      hRd hXdsub hRLd k₀ δb :=
  master_theorem_of_visibleOn ν hν k θ hθ hX3 Y hY hR3 hX3sub (le_refl _) (sub_pos.mpr hα1)
    (visibleOn_supportedL2_of_fup hX3 Y hY hnorm hα1) hρ0 hρ1 hη_weak hRL3 hd hXd hRd hXdsub
    hRLd hk₀ hM hB hαs hc hδb

/-- **Every finite-dimensional model class, no operator-norm hypothesis.** If one view observes
a ball of frequencies (true for every Ewald aperture with a nonzero wavenumber), then for every
finite-dimensional class `V` of contrasts supported in `X` there is a margin `c_vis > 0` for
which the conclusion holds for every contrast of `V` below the threshold. -/
theorem master_theorem_of_finiteDimensional (ν : ℝ) (hν : 0 < ν) (k : ι → ℝ) (θ : ι → R3)
    (hθ : ∀ j, ‖θ j‖ = 1) {X3 : Set R3} (hX3 : MeasurableSet X3) (Y : ι → Set R3)
    (hY : ∀ j, MeasurableSet (Y j)) {R3_rad : ℝ} (hR3 : 0 < R3_rad)
    (hX3sub : X3 ⊆ Metric.closedBall (0 : R3) R3_rad) {j₀ : ι} {ξ₀ : R3} {ε : ℝ} (hε : 0 < ε)
    (hband : Metric.ball ξ₀ ε ⊆ (Y j₀)ᶜ) (V : Submodule ℂ (L2R 3)) [FiniteDimensional ℂ V]
    (hV : V ≤ SupportedL2 X3 hX3) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {L3 : ℝ} (hRL3 : 2 * R3_rad < L3) {m : ℕ} (hd : 3 ≤ m + 1) {Xd : Set (Rd (m + 1))}
    (hXd : MeasurableSet Xd) {Rd_rad : ℝ} (hRd : 0 < Rd_rad)
    (hXdsub : Xd ⊆ Metric.closedBall (0 : Rd (m + 1)) Rd_rad) {Ld : ℝ}
    (hRLd : 2 * Rd_rad < Ld) {k₀ : ℝ} (hk₀ : k₀ ≠ 0) {M B α_s c δb : ℝ} (hM : 0 ≤ M)
    (hB : 0 < B) (hαs : 0 < α_s) (hc : 0 < c) (hδb : 0 < δb) :
    ∃ (c_vis : ℝ) (hcv : 0 < c_vis) (hvis : VisibleOn Y hY V c_vis), ∀ η_weak : V,
      maxWavenumber k ^ 2 * Real.sqrt (R3_rad / (2 * Real.pi)) * ‖η_weak‖ <
        (ρ / 4) * sharpDataRadius (Real.sqrt (Fintype.card ι : ℝ) * c_vis⁻¹) →
      VisibleMasterConclusion ν M B α_s k θ hX3 Y hY hR3 hX3sub hV hcv hvis ρ η_weak hRL3 hd
        hXd hRd hXdsub hRLd k₀ δb := by
  obtain ⟨c_vis, hcv, hvis⟩ :=
    exists_visibleOn_of_finiteDimensional hX3 Y hY hR3.le hX3sub hε hband V hV
  exact ⟨c_vis, hcv, hvis, fun η_weak hη_weak =>
    master_theorem_of_visibleOn ν hν k θ hθ hX3 Y hY hR3 hX3sub hV hcv hvis hρ0 hρ1 hη_weak hRL3
      hd hXd hRd hXdsub hRLd hk₀ hM hB hαs hc hδb⟩

end Master

end MathlibExt.Analysis.Scattering.VisibleModelClassMasterTheorem
