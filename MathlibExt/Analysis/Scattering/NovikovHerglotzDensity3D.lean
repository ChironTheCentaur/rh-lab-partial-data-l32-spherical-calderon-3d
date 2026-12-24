/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D

/-!
# Herglotz density for the Novikov fields (3D)

`NovikovKernelFreeHelmholtz3D` shows that finite plane-wave superpositions are read off the far
field: `(k²/4π) ∫_X (∑ d_i e^{-ik⟨·,ω_i⟩}) η U₀(∑ g_j e^{ik⟨·,θ_j⟩}) = ∑ d_i g_j A(ω_i; θ_j)`.
The Novikov equation `V = e^{iζ·x} + Q_ζ(η U₀ V)` feeds `U₀` the fields `e^{iζ·x}` and
`Q_ζ(η U₀ V)`, which are not finite plane-wave sums. This file proves that every one of them lies
in the `L²(X)`-closure of the span of the unit plane waves, so all coefficients of the Novikov
equation are limits of far-field data.

## Main results

1. `helmholtzVolumeRaw_eq_zero_of_orth`: if `g ∈ L²(X)` is orthogonal to every unit plane wave,
   its volume potential `W = G₀ g` vanishes outside `closedBall 0 R` (Rellich, PR #744).
2. `integral_mul_cgoPlaneWave_eq_zero_of_orth`: such a `g` is orthogonal to `e^{iζ·x}` for every
   complex `ζ` with `ζ · ζ = k²` (test identity with eigenvalue `0`).
3. `integral_mul_faddeevPot_of_modes`, `integral_mul_physPot_eq`: both potentials pair with `g`
   to the same number `∫_X W η F` (torus Parseval transfer for `G_ζ`, Fubini symmetry for `G₀`);
   hence `integral_mul_novikovQ_eq_zero_of_orth`: `g ⊥ Q_ζ(η F)`.
4. `mem_closure_herglotzSpan_of_orth` (Hilbert duality, `Kᗮᗮ = closure K`) and the corollaries
   `cgoPlaneWaveL2_mem_closure`, `novikovQL2_mem_closure`, `novikovSolution_mem_closure`:
   `e^{iζ·x}`, `Q_ζ(η F)` and the Novikov solution `V` lie in the closed Herglotz span.

## Route

Dual (Hahn–Banach) form, no spherical harmonics. For `g ⊥` plane waves the far field of `W = G₀ g`
vanishes, Rellich makes `W` compactly supported, and the distributional Helmholtz equation of `W`
tested against the Hähner modes `E_n = e^{iζ·x} φ_n` (eigenvalue `-λ_n`) gives the mode relations
`λ_n ∫ W E_n = k² ∫_X g E_n` that the Faddeev multiplier `λ_n⁻¹` needs.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D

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
open MathlibExt.Analysis.Scattering.RellichVolumePotential3DND
open MathlibExt.Analysis.Scattering.LimitingAbsorptionHelmholtz3DND
open MathlibExt.Analysis.Scattering.PhysicalDiffractionTomography3D
open MathlibExt.Analysis.Scattering.PlaneWaveUniquenessPassive3D
open MathlibExt.Analysis.Scattering.NovikovVolumeEquation3D
open MathlibExt.Analysis.Scattering.NovikovKernelFreeHelmholtz3D

variable {X : Set R3}

/-! ### Section 1: orthogonality to plane waves makes the volume potential compactly supported -/

section Rellich

variable {k : ℝ} {hX : MeasurableSet X} {R : ℝ}

/-- `g ∈ L²(X)` is orthogonal (bilinearly) to every unit plane wave. -/
def OrthPlaneWaves (k : ℝ) (hX : MeasurableSet X) (g : SupportedL2 X hX) : Prop :=
  ∀ θ : R3, ‖θ‖ = 1 → ∫ y in X, (g : L2R 3) y * planeWaveFun k θ y = 0

theorem farField_eq_zero_of_orth (g : SupportedL2 X hX) (horth : OrthPlaneWaves k hX g)
    (ω : R3) (hω : ‖ω‖ = 1) : farFieldAmplitude3D k g (oneX X) ω = 0 := by
  have h := horth (-ω) (by rw [norm_neg, hω])
  unfold farFieldAmplitude3D
  have hint : ∫ y in X, Complex.exp (-(Complex.I * (k : ℂ) * (⟪y, ω⟫ : ℂ))) *
      ((g : L2R 3) y * oneX X y) = ∫ y in X, (g : L2R 3) y * planeWaveFun k (-ω) y := by
    refine integral_congr_ae ?_
    filter_upwards [oneX_coeFn X] with y hy
    rw [hy, planeWaveFun, inner_neg_right]
    push_cast
    ring_nf
  rw [hint, h, mul_zero]

/-- **Rellich:** the volume potential of a `g ⊥` plane waves vanishes outside the ball. -/
theorem helmholtzVolumeRaw_eq_zero_of_orth (hk : 0 < k) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (g : SupportedL2 X hX)
    (horth : OrthPlaneWaves k hX g) (x : R3) (hx : R < ‖x‖) :
    helmholtzVolumeRaw k g (oneX X) x = 0 :=
  helmholtzVolumeRaw_eq_zero_of_farField_eq_zero hk hR.le hXsub g (oneX X)
    (farField_eq_zero_of_orth g horth) hx

theorem integral_oneX_mul (g : SupportedL2 X hX) (E : R3 → ℂ) :
    ∫ y in X, ((g : L2R 3) y * oneX X y) * E y = ∫ y in X, (g : L2R 3) y * E y := by
  refine integral_congr_ae ?_
  filter_upwards [oneX_coeFn X] with y hy
  rw [hy, mul_one]

/-- **Orthogonality to plane waves gives orthogonality to every complex plane wave**
`e^{iζ·x}` with `ζ · ζ = k²`. -/
theorem integral_mul_cgoPlaneWave_eq_zero_of_orth (hk : 0 < k) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (g : SupportedL2 X hX)
    (horth : OrthPlaneWaves k hX g) {ζ : ComplexVec3} (hζ : cdot ζ ζ = (k : ℂ) ^ 2) :
    ∫ y in X, (g : L2R 3) y * cgoPlaneWave ζ y = 0 := by
  have hk2 : ((k : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hk.ne')
  have h := eigen_pairing_volumeRaw k hR hXsub g (oneX X)
    (helmholtzVolumeRaw_eq_zero_of_orth hk hR hXsub g horth) (contDiff_cgoPlaneWave ζ) 0
    (fun x => by rw [← hζ, laplacian_cgoPlaneWave ζ x]; ring)
  rw [integral_oneX_mul, zero_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hk2

end Rellich

/-! ### Section 2: both potentials pair with `g` to `∫_X W η F` -/

section Transfer

/-- **Parseval transfer for the periodic Faddeev potential.** If `W` is bounded, vanishes outside
`closedBall 0 R`, and satisfies the mode relations `λ_n ∫ W E_n = k² ∫_X s E_n` against the
Hähner modes `E_n = e^{iζ·x} φ_n`, then `∫_X s G_ζ(ηF) = ∫_X W η F`. -/
theorem integral_mul_faddeevPot_of_modes {k : ℝ} (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {ζ : ComplexVec3}
    {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ} (hadm : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) (hRL : 2 * R < L) {F : R3 → ℂ}
    (hF : MemLp F 2 ((volume : Measure R3).restrict X)) {s W : R3 → ℂ}
    (hs : MemLp s 2 ((volume : Measure R3).restrict X))
    (hWm : AEStronglyMeasurable W (volume : Measure R3)) {CW : ℝ} (hWb : ∀ x, ‖W x‖ ≤ CW)
    (hW0 : ∀ x : R3, R < ‖x‖ → W x = 0) (hk2 : ((k : ℂ) ^ 2) ≠ 0)
    (hmode : ∀ n, faddeevEigG ζ b L n * ∫ x, W x * (cgoPlaneWave ζ x * shiftedMode b L n x) =
      (k : ℂ) ^ 2 * ∫ y in X, s y * (cgoPlaneWave ζ y * shiftedMode b L n y)) :
    ∫ y in X, s y * faddeevPot k X η ζ b hadm hL F y = ∫ y in X, W y * (η y * F y) := by
  set μ := torusMeasure3 with hμ
  have hXbox : X ⊆ boxSet b L := hXsub.trans (closedBall_subset_boxSet hRL b)
  have hL3 : (((L ^ 3)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (pow_pos hL 3).ne')
  set E0 : R3 → ℂ := fun x => cgoPlaneWave ζ x * halfPhase b L x with hE0
  have hE0m : Measurable E0 :=
    (continuous_cgoPlaneWave ζ).measurable.mul (measurable_halfPhase b L)
  set CE : ℝ := Real.exp (‖ζ.im‖ * R) with hCE
  have hE0b : ∀ x : R3, ‖x‖ ≤ R → ‖E0 x‖ ≤ CE := fun x hx => by
    simp only [hE0]
    rw [norm_mul, norm_halfPhase, mul_one]
    exact (norm_cgoPlaneWave_le ζ x).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))
  have hCW : 0 ≤ CW := (norm_nonneg _).trans (hWb 0)
  have hWout : ∀ x, x ∉ boxSet b L → W x = 0 := fun x hx => hW0 x (by
    by_contra h
    exact hx (closedBall_subset_boxSet hRL b (by
      rw [mem_closedBall, dist_zero_right]; exact not_lt.mp h)))
  -- the test pair on the torus
  set S : R3 → ℂ := X.indicator (fun y => E0 y * s y) with hS
  have hSmem : MemLp S 2 (volume : Measure R3) := by
    rw [hS, memLp_indicator_iff_restrict hX.nullMeasurableSet]
    refine memLp_mul_of_bound hs hE0m.aestronglyMeasurable (C := CE) ?_
    filter_upwards [ae_restrict_mem hX] with y hy
    exact hE0b y (by simpa [mem_closedBall, dist_zero_right] using hXsub hy)
  obtain ⟨A, hA⟩ : ∃ A : UnitAddTorus (Fin 3) → ℂ, A = S ∘ torusToBox b L := ⟨_, rfl⟩
  have hAmem : MemLp A 2 μ := by
    rw [hA]; exact memLp_comp_torusToBox hL (hSmem.restrict (boxSet b L))
  obtain ⟨K, hK⟩ : ∃ K : UnitAddTorus (Fin 3) → ℂ,
      K = fun τ => ((k : ℂ) ^ 2)⁻¹ * (E0 (torusToBox b L τ) * W (torusToBox b L τ)) :=
    ⟨_, rfl⟩
  have hKmem : MemLp K 2 μ := by
    refine MemLp.of_bound ?_ (‖((k : ℂ) ^ 2)⁻¹‖ * (CE * CW))
      (Eventually.of_forall fun τ => ?_)
    · rw [hK]
      exact aestronglyMeasurable_const.mul ((hE0m.aestronglyMeasurable.mul
        hWm).comp_quasiMeasurePreserving (quasiMeasurePreserving_torusToBox hL))
    · simp only [hK]
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      by_cases hx : ‖torusToBox b L τ‖ ≤ R
      · exact mul_le_mul (hE0b _ hx) (hWb _) (norm_nonneg _) (Real.exp_pos _).le
      · rw [hW0 _ (lt_of_not_ge hx), norm_zero, mul_zero]
        exact mul_nonneg (Real.exp_pos _).le hCW
  have hmodeT : ∀ n, ∫ τ, UnitAddTorus.mFourier n τ * A τ ∂μ =
      faddeevEigG ζ b L n * ∫ τ, UnitAddTorus.mFourier n τ * K τ ∂μ := by
    intro n
    have hm := hmode n
    set En : R3 → ℂ := fun y => cgoPlaneWave ζ y * shiftedMode b L n y with hEn
    have hEnc : Continuous En := (contDiff_cgoPlaneWave_mul_shiftedMode ζ b L n).continuous
    have hAn : ∫ τ, UnitAddTorus.mFourier n τ * A τ ∂μ =
        ((L ^ 3)⁻¹ : ℝ) • ∫ y in X, s y * En y := by
      have hpt : ∀ τ, UnitAddTorus.mFourier n τ * A τ =
          (X.indicator fun y => s y * En y) (torusToBox b L τ) := by
        intro τ
        simp only [hA, Function.comp_apply, hS]
        by_cases hx : torusToBox b L τ ∈ X
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
          simp only [hE0, hEn, shiftedMode_torusToBox hL]
          ring
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
      simp_rw [hpt]
      rw [integral_torusToBox b hL (f := X.indicator fun y => s y * En y)
          (aestronglyMeasurable_indicator_box hX hXbox
            (hs.aestronglyMeasurable.mul hEnc.aestronglyMeasurable)),
        setIntegral_indicator hX, Set.inter_eq_right.mpr hXbox]
    have hKn : ∫ τ, UnitAddTorus.mFourier n τ * K τ ∂μ =
        ((L ^ 3)⁻¹ : ℝ) • (((k : ℂ) ^ 2)⁻¹ * ∫ x, W x * En x) := by
      have hpt : ∀ τ, UnitAddTorus.mFourier n τ * K τ =
          (fun y => ((k : ℂ) ^ 2)⁻¹ * (W y * En y)) (torusToBox b L τ) := by
        intro τ
        simp only [hK, hE0, hEn, shiftedMode_torusToBox hL]
        ring
      simp_rw [hpt]
      rw [integral_torusToBox b hL (f := fun y => ((k : ℂ) ^ 2)⁻¹ * (W y * En y))
          (aestronglyMeasurable_const.mul (hWm.restrict.mul hEnc.aestronglyMeasurable)),
        ← integral_eq_setIntegral_box (f := fun y => ((k : ℂ) ^ 2)⁻¹ * (W y * En y))
          (fun x hx => by simp only [hWout x hx, zero_mul, mul_zero]),
        integral_const_mul]
    have h1 : ((k : ℂ) ^ 2)⁻¹ * (faddeevEigG ζ b L n * ∫ x, W x * En x) =
        ∫ y in X, s y * En y := by
      rw [hm, inv_mul_cancel_left₀ hk2]
    rw [hAn, hKn, ← h1, Complex.real_smul, Complex.real_smul]
    ring
  set f := faddeevSrc k X η ζ b L F with hf
  set G := faddeevTorusOpG ζ b hadm hL f with hG
  have hPars := integral_mul_faddeevTorusOpG hadm hL hAmem hKmem hmodeT f
  have hGbox : AEStronglyMeasurable (fun x => G (boxToTorus b L x))
      ((volume : Measure R3).restrict (boxSet b L)) :=
    (memLp_comp_boxToTorus hL (Lp.memLp G)).aestronglyMeasurable
  have hPotX : AEStronglyMeasurable (faddeevPot k X η ζ b hadm hL F)
      ((volume : Measure R3).restrict X) := by
    have h := (hE0m.aestronglyMeasurable.restrict.mul hGbox).mono_measure
      (Measure.restrict_mono hXbox le_rfl)
    exact h.congr (Eventually.of_forall fun x => rfl)
  -- left side: back to `X`
  have hLHS : ∫ τ, A τ * G τ ∂μ =
      ((L ^ 3)⁻¹ : ℝ) • ∫ y in X, s y * faddeevPot k X η ζ b hadm hL F y := by
    have hpt : ∀ τ, A τ * G τ =
        (X.indicator fun y => s y * faddeevPot k X η ζ b hadm hL F y) (torusToBox b L τ) := by
      intro τ
      simp only [hA, Function.comp_apply, hS]
      by_cases hx : torusToBox b L τ ∈ X
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        simp only [faddeevPot, hE0, boxToTorus_torusToBox hL, ← hG, ← hf]
        ring
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]
    simp_rw [hpt]
    rw [integral_torusToBox b hL
        (f := X.indicator fun y => s y * faddeevPot k X η ζ b hadm hL F y)
        (aestronglyMeasurable_indicator_box hX hXbox (hs.aestronglyMeasurable.mul hPotX)),
      setIntegral_indicator hX, Set.inter_eq_right.mpr hXbox]
  -- right side: the source
  have hRHS : ∫ τ, K τ * f τ ∂μ = ((L ^ 3)⁻¹ : ℝ) • ∫ y in X, W y * (η y * F y) := by
    have hpt : ∀ᵐ τ ∂μ, K τ * f τ =
        (X.indicator fun y => W y * (η y * F y)) (torusToBox b L τ) := by
      filter_upwards [faddeevSrc_coeFn k hX hXsub η ζ b hL hF] with τ hτ
      rw [hτ]
      set x := torusToBox b L τ
      have hH := halfPhase_mul_conj b L x
      have hE := cgoPlaneWave_negVec_mul ζ x
      have hkk : ((k : ℂ) ^ 2)⁻¹ * (k : ℂ) ^ 2 = 1 := inv_mul_cancel₀ hk2
      by_cases hx : x ∈ X
      · simp only [hK, faddeevSrcFun, hE0, Set.indicator_of_mem hx]
        push_cast
        linear_combination (halfPhase b L x * conj (halfPhase b L x) *
            (cgoPlaneWave (negVec ζ) x * cgoPlaneWave ζ x) * (W x * (η x * F x))) * hkk +
          (cgoPlaneWave (negVec ζ) x * cgoPlaneWave ζ x * (W x * (η x * F x))) * hH +
          (W x * (η x * F x)) * hE
      · simp only [hK, faddeevSrcFun, Set.indicator_of_notMem hx]
        ring
    rw [integral_congr_ae hpt, integral_torusToBox b hL
        (f := X.indicator fun y => W y * (η y * F y))
        (aestronglyMeasurable_indicator_box hX hXbox
          (hWm.restrict.mul ((Lp.aestronglyMeasurable η).mul hF.aestronglyMeasurable))),
      setIntegral_indicator hX, Set.inter_eq_right.mpr hXbox]
  rw [hLHS, hRHS, Complex.real_smul, Complex.real_smul] at hPars
  exact mul_left_cancel₀ hL3 hPars

/-- **Fubini symmetry for the outgoing potential:** `∫_X g G₀(ηF) = ∫_X (G₀ g) η F`. -/
theorem integral_mul_physPot_eq (k : ℝ) {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {F : R3 → ℂ}
    (hF : MemLp F 2 ((volume : Measure R3).restrict X)) (g : SupportedL2 X hX) :
    ∫ y in X, (g : L2R 3) y * physPot k η F y =
      ∫ y in X, helmholtzVolumeRaw k g (oneX X) y * (η y * F y) := by
  have hsym := integral_dampedAbsorptionVolumeRaw_symm_two k 0 k hR hXsub g (srcOf hX η F hF)
    (oneX X) (oneX X)
  simp only [dampedAbsorptionVolumeRaw_zero] at hsym
  calc ∫ y in X, (g : L2R 3) y * physPot k η F y
      = ∫ y in X, helmholtzVolumeRaw k (srcOf hX η F hF) (oneX X) y *
          ((g : L2R 3) y * oneX X y) := by
        refine integral_congr_ae ?_
        filter_upwards [oneX_coeFn X] with y hy
        rw [hy, physPot_eq_raw k hX η hF y]
        ring
    _ = ∫ y in X, helmholtzVolumeRaw k g (oneX X) y *
          (((srcOf hX η F hF : SupportedL2 X hX) : L2R 3) y * oneX X y) := hsym
    _ = ∫ y in X, helmholtzVolumeRaw k g (oneX X) y * (η y * F y) := by
        refine integral_congr_ae ?_
        filter_upwards [srcOf_ae hX η hF] with y hy
        rw [hy]

theorem memLp_faddeevPot {k : ℝ} (hX : MeasurableSet X) {R : ℝ}
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {ζ : ComplexVec3}
    {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ} (hadm : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) (hRL : 2 * R < L) (F : R3 → ℂ) :
    MemLp (faddeevPot k X η ζ b hadm hL F) 2 ((volume : Measure R3).restrict X) := by
  have hXbox : X ⊆ boxSet b L := hXsub.trans (closedBall_subset_boxSet hRL b)
  set G := faddeevTorusOpG ζ b hadm hL (faddeevSrc k X η ζ b L F)
  have hG : MemLp (fun x => G (boxToTorus b L x)) 2 ((volume : Measure R3).restrict X) :=
    (memLp_comp_boxToTorus hL (Lp.memLp G)).mono_measure (Measure.restrict_mono hXbox le_rfl)
  have h := memLp_mul_of_bound hG
    (((continuous_cgoPlaneWave ζ).measurable.mul
      (measurable_halfPhase b L)).aestronglyMeasurable (μ := (volume : Measure R3).restrict X))
    (C := Real.exp (‖ζ.im‖ * R)) (by
      filter_upwards [ae_restrict_mem hX] with y hy
      rw [Pi.mul_apply, norm_mul, norm_halfPhase, mul_one]
      exact norm_cgoPlaneWave_le_of_mem hXsub ζ hy)
  exact h

theorem memLp_novikovQ {k : ℝ} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {ζ : ComplexVec3}
    {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ} (hadm : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) (hRL : 2 * R < L) {F : R3 → ℂ}
    (hF : MemLp F 2 ((volume : Measure R3).restrict X)) :
    MemLp (novikovQ k X η ζ b hadm hL F) 2 ((volume : Measure R3).restrict X) :=
  (memLp_faddeevPot hX hXsub η hadm hL hRL F).sub (memLp_physPot k hX hR hXsub η hF)

/-- **Orthogonality to plane waves gives orthogonality to `Q_ζ(η F)`** for every `L²(X)`
source `F`: both potentials pair with `g` to `∫_X (G₀ g) η F`. -/
theorem integral_mul_novikovQ_eq_zero_of_orth {k : ℝ} (hk : 0 < k) {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    {ζ : ComplexVec3} (hζ : cdot ζ ζ = (k : ℂ) ^ 2) {b : OrthonormalBasis (Fin 3) ℝ R3}
    {c : ℝ} (hadm : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (hRL : 2 * R < L)
    {F : R3 → ℂ} (hF : MemLp F 2 ((volume : Measure R3).restrict X)) (g : SupportedL2 X hX)
    (horth : OrthPlaneWaves k hX g) :
    ∫ y in X, (g : L2R 3) y * novikovQ k X η ζ b hadm hL F y = 0 := by
  have hk2 : ((k : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hk.ne')
  set W := helmholtzVolumeRaw k g (oneX X) with hW
  have hW0 := helmholtzVolumeRaw_eq_zero_of_orth hk hR hXsub g horth
  have hg2 : MemLp ((g : L2R 3) : R3 → ℂ) 2 ((volume : Measure R3).restrict X) :=
    (Lp.memLp (g : L2R 3)).restrict X
  set CW : ℝ := k ^ 2 * (Real.sqrt (R / (2 * Real.pi)) * ‖g‖ * ‖oneX X‖)
  have hWb : ∀ x, ‖W x‖ ≤ CW := by
    intro x
    by_cases hx : ‖x‖ ≤ R
    · exact helmholtzVolumeRaw_norm_le_of_norm_le k hR hXsub g (oneX X) hx
    · rw [hW, hW0 x (lt_of_not_ge hx), norm_zero]
      positivity
  have hmode : ∀ n, faddeevEigG ζ b L n * ∫ x, W x * (cgoPlaneWave ζ x * shiftedMode b L n x) =
      (k : ℂ) ^ 2 * ∫ y in X, (g : L2R 3) y * (cgoPlaneWave ζ y * shiftedMode b L n y) := by
    intro n
    have h := eigen_pairing_volumeRaw k hR hXsub g (oneX X) hW0
      (contDiff_cgoPlaneWave_mul_shiftedMode ζ b L n) (faddeevEigG ζ b L n)
      (fun x => helmholtz_planeWave_mul_shiftedModeG ζ b hζ L n x)
    rw [integral_oneX_mul] at h
    exact h
  have hfad := integral_mul_faddeevPot_of_modes hX hXsub η hadm hL hRL hF hg2
    (aestronglyMeasurable_helmholtzVolumeRaw_volume k g (oneX X)) hWb hW0 hk2 hmode
  have hphys := integral_mul_physPot_eq k hR hXsub η hF g
  have hi1 : Integrable (fun y => (g : L2R 3) y * faddeevPot k X η ζ b hadm hL F y)
      ((volume : Measure R3).restrict X) :=
    hg2.integrable_mul (memLp_faddeevPot hX hXsub η hadm hL hRL F)
  have hi2 : Integrable (fun y => (g : L2R 3) y * physPot k η F y)
      ((volume : Measure R3).restrict X) :=
    hg2.integrable_mul (memLp_physPot k hX hR hXsub η hF)
  calc ∫ y in X, (g : L2R 3) y * novikovQ k X η ζ b hadm hL F y
      = (∫ y in X, (g : L2R 3) y * faddeevPot k X η ζ b hadm hL F y) -
          ∫ y in X, (g : L2R 3) y * physPot k η F y := by
        rw [← integral_sub hi1 hi2]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [novikovQ]
        ring
    _ = 0 := by rw [hfad, hphys, sub_self]

end Transfer

/-! ### Section 3: the closed Herglotz span contains every Novikov field -/

section Density

variable {R : ℝ}

/-- The span of the unit plane waves `e^{ik⟨·,θ⟩}`, `‖θ‖ = 1`, in `L²(X)` (finite Herglotz
fields). -/
def herglotzSpan (k : ℝ) (hXsub : X ⊆ closedBall (0 : R3) R) : Submodule ℂ (L2X X) :=
  Submodule.span ℂ (Set.range fun θ : sphere (0 : R3) 1 => planeWaveL2 k (θ : R3) hXsub)

/-- An `L²(X)` function as an element of `SupportedL2 X` (extension by zero). -/
def supportedOfRestrict (hX : MeasurableSet X) (F : R3 → ℂ)
    (hF : MemLp F 2 ((volume : Measure R3).restrict X)) : SupportedL2 X hX :=
  supportedOf hX (X.indicator F) ((memLp_indicator_iff_restrict hX.nullMeasurableSet).mpr hF)
    (indicator_notMem_eq_zero _)

theorem supportedOfRestrict_ae (hX : MeasurableSet X) {F : R3 → ℂ}
    (hF : MemLp F 2 ((volume : Measure R3).restrict X)) :
    ∀ᵐ y ∂((volume : Measure R3).restrict X),
      ((supportedOfRestrict hX F hF : SupportedL2 X hX) : L2R 3) y = F y := by
  filter_upwards [ae_restrict_of_ae (supportedOf_coeFn hX _
      ((memLp_indicator_iff_restrict hX.nullMeasurableSet).mpr hF) (indicator_notMem_eq_zero _)),
    ae_restrict_mem hX] with y h1 hy
  rw [supportedOfRestrict, h1, Set.indicator_of_mem hy]

theorem planeWaveL2_ae (k : ℝ) (θ : R3) (hXsub : X ⊆ closedBall (0 : R3) R) :
    (planeWaveL2 k θ hXsub : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X] planeWaveFun k θ := by
  filter_upwards [MemLp.coeFn_toLp (memLp_two_of_lInf hXsub (incidentPlaneWave k θ X)),
    incidentPlaneWave_coeFn k θ X] with y h1 h2
  rw [planeWaveL2, h1, h2]

theorem inner_L2X_eq (u v : L2X X) :
    inner ℂ u v = ∫ y in X, conj (u y) * v y := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [RCLike.inner_apply, mul_comm]

/-- **Dual characterization of the closed Herglotz span:** `u ∈ L²(X)` is an `L²(X)`-limit of
finite plane-wave superpositions as soon as every `g ⊥` plane waves is orthogonal to `u`. -/
theorem mem_closure_herglotzSpan_of_orth (k : ℝ) (hX : MeasurableSet X)
    (hXsub : X ⊆ closedBall (0 : R3) R) (u : L2X X)
    (h : ∀ g : SupportedL2 X hX, OrthPlaneWaves k hX g → ∫ y in X, (g : L2R 3) y * u y = 0) :
    u ∈ (herglotzSpan k hXsub).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
  intro v hv
  rw [Submodule.mem_orthogonal] at hv
  have hcv : MemLp (fun y => conj (v y)) 2 ((volume : Measure R3).restrict X) :=
    (Lp.memLp v).star
  set g := supportedOfRestrict hX _ hcv
  have hgae := supportedOfRestrict_ae hX hcv
  have horth : OrthPlaneWaves k hX g := by
    intro θ hθ
    have hmem : planeWaveL2 k θ hXsub ∈ herglotzSpan k hXsub :=
      Submodule.subset_span ⟨⟨θ, by simpa using hθ⟩, rfl⟩
    have h0 := hv _ hmem
    rw [inner_L2X_eq] at h0
    have h1 : ∫ y in X, (g : L2R 3) y * planeWaveFun k θ y =
        conj (∫ y in X, conj (planeWaveL2 k θ hXsub y) * v y) := by
      rw [← integral_conj]
      refine integral_congr_ae ?_
      filter_upwards [hgae, planeWaveL2_ae k θ hXsub] with y h1 h2
      rw [h1, h2, map_mul, Complex.conj_conj, mul_comm]
    rw [h1, h0, map_zero]
  have hu := h g horth
  rw [inner_L2X_eq, ← hu]
  refine integral_congr_ae ?_
  filter_upwards [hgae] with y hy
  rw [hy]

theorem memLp_cgoPlaneWave (ζ : ComplexVec3) (hX : MeasurableSet X)
    (hXsub : X ⊆ closedBall (0 : R3) R) :
    MemLp (cgoPlaneWave ζ) 2 ((volume : Measure R3).restrict X) := by
  have := isFiniteMeasure_restrict_X hXsub
  refine MemLp.of_bound (continuous_cgoPlaneWave ζ).aestronglyMeasurable
    (Real.exp (‖ζ.im‖ * R)) ?_
  filter_upwards [ae_restrict_mem hX] with y hy
  exact norm_cgoPlaneWave_le_of_mem hXsub ζ hy

/-- `e^{iζ·x}` as an element of `L²(X)`. -/
def cgoPlaneWaveL2 (ζ : ComplexVec3) (hX : MeasurableSet X)
    (hXsub : X ⊆ closedBall (0 : R3) R) : L2X X :=
  (memLp_cgoPlaneWave ζ hX hXsub).toLp _

theorem cgoPlaneWaveL2_ae (ζ : ComplexVec3) (hX : MeasurableSet X)
    (hXsub : X ⊆ closedBall (0 : R3) R) :
    (cgoPlaneWaveL2 ζ hX hXsub : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X] cgoPlaneWave ζ :=
  (memLp_cgoPlaneWave ζ hX hXsub).coeFn_toLp

/-- **`e^{iζ·x}` is an `L²(X)`-limit of finite Herglotz fields** for every complex `ζ` with
`ζ · ζ = k²`. -/
theorem cgoPlaneWaveL2_mem_closure {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) {ζ : ComplexVec3} (hζ : cdot ζ ζ = (k : ℂ) ^ 2) :
    cgoPlaneWaveL2 ζ hX hXsub ∈ (herglotzSpan k hXsub).topologicalClosure := by
  refine mem_closure_herglotzSpan_of_orth k hX hXsub _ fun g horth => ?_
  rw [← integral_mul_cgoPlaneWave_eq_zero_of_orth hk hR hXsub g horth hζ]
  refine integral_congr_ae ?_
  filter_upwards [cgoPlaneWaveL2_ae ζ hX hXsub] with y hy
  rw [hy]

/-- `Q_ζ(η F)` as an element of `L²(X)`. -/
def novikovQL2 (k : ℝ) (hX : MeasurableSet X) (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (η : LInfR3 X) {ζ : ComplexVec3} {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}
    (hadm : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (hRL : 2 * R < L) {F : R3 → ℂ}
    (hF : MemLp F 2 ((volume : Measure R3).restrict X)) : L2X X :=
  (memLp_novikovQ (k := k) hX hR hXsub η hadm hL hRL hF).toLp _

theorem novikovQL2_ae (k : ℝ) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {ζ : ComplexVec3}
    {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ} (hadm : FaddeevAdmissible ζ b c) {L : ℝ}
    (hL : 0 < L) (hRL : 2 * R < L) {F : R3 → ℂ}
    (hF : MemLp F 2 ((volume : Measure R3).restrict X)) :
    (novikovQL2 k hX hR hXsub η hadm hL hRL hF : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X]
      novikovQ k X η ζ b hadm hL F :=
  (memLp_novikovQ (k := k) hX hR hXsub η hadm hL hRL hF).coeFn_toLp

/-- **`Q_ζ(η F)` is an `L²(X)`-limit of finite Herglotz fields** for every `L²(X)` source `F`. -/
theorem novikovQL2_mem_closure {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {ζ : ComplexVec3}
    (hζ : cdot ζ ζ = (k : ℂ) ^ 2) {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}
    (hadm : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (hRL : 2 * R < L) {F : R3 → ℂ}
    (hF : MemLp F 2 ((volume : Measure R3).restrict X)) :
    novikovQL2 k hX hR hXsub η hadm hL hRL hF ∈ (herglotzSpan k hXsub).topologicalClosure := by
  refine mem_closure_herglotzSpan_of_orth k hX hXsub _ fun g horth => ?_
  rw [← integral_mul_novikovQ_eq_zero_of_orth hk hR hXsub η hζ hadm hL hRL hF g horth]
  refine integral_congr_ae ?_
  filter_upwards [novikovQL2_ae k hX hR hXsub η hadm hL hRL hF] with y hy
  rw [hy]

/-- **Every solution of Novikov's volume equation is an `L²(X)`-limit of finite Herglotz
fields:** `V = e^{iζ·x} + Q_ζ(η U₀ V)` with both terms in the closed Herglotz span. -/
theorem novikovSolution_mem_closure {k : ℝ} (hk : 0 < k) (hX : MeasurableSet X) (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) {ζ : ComplexVec3}
    (hζ : cdot ζ ζ = (k : ℂ) ^ 2) {b : OrthonormalBasis (Fin 3) ℝ R3} {c : ℝ}
    (hadm : FaddeevAdmissible ζ b c) {L : ℝ} (hL : 0 < L) (hRL : 2 * R < L) (V : L2X X)
    (hV : NovikovEq k hX hR hXsub η ζ b hadm hL V) :
    V ∈ (herglotzSpan k hXsub).topologicalClosure := by
  have hU := memLp_physTotal k hX hR hXsub η V
  have hdec : V = cgoPlaneWaveL2 ζ hX hXsub + novikovQL2 k hX hR hXsub η hadm hL hRL hU := by
    apply Lp.ext
    filter_upwards [hV, Lp.coeFn_add (cgoPlaneWaveL2 ζ hX hXsub)
        (novikovQL2 k hX hR hXsub η hadm hL hRL hU), cgoPlaneWaveL2_ae ζ hX hXsub,
      novikovQL2_ae k hX hR hXsub η hadm hL hRL hU] with y h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]
  rw [hdec]
  exact add_mem (cgoPlaneWaveL2_mem_closure hk hX hR hXsub hζ)
    (novikovQL2_mem_closure hk hX hR hXsub η hζ hadm hL hRL hU)

end Density

/-! ### Section 4: continuity of the pairing `(w, V) ↦ ∫_X w η U₀ V` on `L²(X)` -/

section Pairing

/-- `η b` as an element of `L²(X)`. -/
def etaMulL2 (η : LInfR3 X) (b : L2X X) : L2X X :=
  (memLp_eta_mul η (Lp.memLp b)).toLp _

theorem etaMulL2_ae (η : LInfR3 X) (b : L2X X) :
    (etaMulL2 η b : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X] fun y => η y * b y :=
  (memLp_eta_mul η (Lp.memLp b)).coeFn_toLp

theorem norm_etaMulL2_le (η : LInfR3 X) (b : L2X X) : ‖etaMulL2 η b‖ ≤ ‖η‖ * ‖b‖ :=
  Lp.norm_le_mul_norm_of_ae_le_mul (by
    filter_upwards [etaMulL2_ae η b, ae_norm_le_LInfR3_norm η] with y h1 h2
    rw [h1, norm_mul]
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

theorem integrable_mul_eta_mul (η : LInfR3 X) (a b : L2X X) :
    Integrable (fun y => a y * (η y * b y)) ((volume : Measure R3).restrict X) :=
  (Lp.memLp a).integrable_mul (memLp_eta_mul η (Lp.memLp b))

/-- The bilinear pairing `(a, b) ↦ ∫_X a η b` on `L²(X)`. -/
def pairL2 (η : LInfR3 X) (a b : L2X X) : ℂ :=
  ∫ y in X, a y * (η y * b y)

theorem norm_pairL2_le (η : LInfR3 X) (a b : L2X X) :
    ‖pairL2 η a b‖ ≤ ‖η‖ * ‖a‖ * ‖b‖ := by
  have hcv : MemLp (fun y => conj (a y)) 2 ((volume : Measure R3).restrict X) :=
    (Lp.memLp a).star
  set a' : L2X X := hcv.toLp _
  have ha' : ∀ᵐ y ∂((volume : Measure R3).restrict X), a' y = conj (a y) := hcv.coeFn_toLp
  have hna : ‖a'‖ ≤ 1 * ‖a‖ := Lp.norm_le_mul_norm_of_ae_le_mul (by
    filter_upwards [ha'] with y hy
    rw [hy, Complex.norm_conj, one_mul])
  have heq : pairL2 η a b = inner ℂ a' (etaMulL2 η b) := by
    rw [inner_L2X_eq, pairL2]
    refine integral_congr_ae ?_
    filter_upwards [ha', etaMulL2_ae η b] with y h1 h2
    rw [h1, h2, Complex.conj_conj]
  rw [heq]
  calc ‖inner ℂ a' (etaMulL2 η b)‖ ≤ ‖a'‖ * ‖etaMulL2 η b‖ := norm_inner_le_norm _ _
    _ ≤ (1 * ‖a‖) * (‖η‖ * ‖b‖) :=
        mul_le_mul hna (norm_etaMulL2_le η b) (norm_nonneg _) (by positivity)
    _ = ‖η‖ * ‖a‖ * ‖b‖ := by ring

/-- The pairing as a continuous bilinear map on `L²(X)`. -/
def pairCLM (η : LInfR3 X) : L2X X →L[ℂ] L2X X →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (pairL2 η)
      (fun a₁ a₂ b => by
        simp only [pairL2]
        rw [← integral_add (integrable_mul_eta_mul η a₁ b) (integrable_mul_eta_mul η a₂ b)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add a₁ a₂] with y hy
        rw [hy, Pi.add_apply]
        ring)
      (fun c a b => by
        simp only [pairL2, smul_eq_mul]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c a] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul]
        ring)
      (fun a b₁ b₂ => by
        simp only [pairL2]
        rw [← integral_add (integrable_mul_eta_mul η a b₁) (integrable_mul_eta_mul η a b₂)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add b₁ b₂] with y hy
        rw [hy, Pi.add_apply]
        ring)
      (fun c a b => by
        simp only [pairL2, smul_eq_mul]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c b] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul]
        ring))
    ‖η‖ (norm_pairL2_le η)

theorem pairCLM_apply (η : LInfR3 X) (a b : L2X X) : pairCLM η a b = pairL2 η a b := rfl

/-- `U₀` on `L²(X)` incident fields, as an element of `L²(X)`. -/
def physTotalL2 (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (V : L2X X) : L2X X :=
  (memLp_physTotal k hX hR hXsub η V).toLp _

theorem physTotalL2_ae (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (V : L2X X) :
    (physTotalL2 k hX hR hXsub η V : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X]
      physTotal k hX hR hXsub η V :=
  (memLp_physTotal k hX hR hXsub η V).coeFn_toLp

theorem norm_srcOf_le (hX : MeasurableSet X) (η : LInfR3 X) (V : L2X X) :
    ‖(srcOf hX η V (Lp.memLp V) : SupportedL2 X hX)‖ ≤ ‖η‖ * ‖V‖ := by
  have h : ‖(srcOf hX η V (Lp.memLp V) : SupportedL2 X hX)‖ = ‖etaMulL2 η V‖ := by
    change ‖((srcOf hX η V (Lp.memLp V) : SupportedL2 X hX) : L2R 3)‖ = _
    simp only [srcOf, supportedOf, etaMulL2, Lp.norm_toLp]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hX.nullMeasurableSet]
  rw [h]
  exact norm_etaMulL2_le η V

/-- **`U₀` is bounded on `L²(X)`:** `‖U₀ V‖ ≤ C ‖V‖` with `C` independent of `V`. -/
theorem norm_physTotalL2_le (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (V : L2X X) :
    ‖physTotalL2 k hX hR hXsub η V‖ ≤
      (1 + (measureUnivNNReal ((volume : Measure R3).restrict X) ^ (2 : ℝ≥0∞).toReal⁻¹ : ℝ≥0) *
        (‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ *
          (‖helmholtzVolumeBilin k hX hR hXsub‖ * ‖η‖ * ‖oneX X‖))) * ‖V‖ := by
  have := isFiniteMeasure_restrict_X hXsub
  obtain ⟨u, hu⟩ : ∃ u : LInfR3 X, u = lsResolvent k hX hR hXsub
      (lInfToSupportedL2 hX hR hXsub η) (physPotLInf k hX hR hXsub η V (Lp.memLp V)) := ⟨_, rfl⟩
  obtain ⟨ιu, hιu_def⟩ : ∃ ιu : L2X X, ιu = (memLp_two_of_lInf hXsub u).toLp _ := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ≥0,
      m = measureUnivNNReal ((volume : Measure R3).restrict X) ^ (2 : ℝ≥0∞).toReal⁻¹ :=
    ⟨_, rfl⟩
  have hιu_ae : (ιu : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X] u := by
    rw [hιu_def]; exact (memLp_two_of_lInf hXsub u).coeFn_toLp
  have hdec : physTotalL2 k hX hR hXsub η V = V + ιu := by
    apply Lp.ext
    filter_upwards [physTotalL2_ae k hX hR hXsub η V, Lp.coeFn_add V ιu, hιu_ae] with y h1 h2 h3
    rw [h1, h2, Pi.add_apply, h3, hu]
    rfl
  have hιu : ‖ιu‖ ≤ m * ‖u‖ := by
    rw [hm]
    exact Lp.norm_le_of_ae_bound (norm_nonneg u) (by
      filter_upwards [hιu_ae, ae_norm_le_LInfR3_norm u] with y h1 h2
      rw [h1]; exact h2)
  have hu1 : ‖u‖ ≤ ‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ *
      ‖physPotLInf k hX hR hXsub η V (Lp.memLp V)‖ := by
    rw [hu]; exact ContinuousLinearMap.le_opNorm _ _
  have hP : ‖physPotLInf k hX hR hXsub η V (Lp.memLp V)‖ ≤
      ‖helmholtzVolumeBilin k hX hR hXsub‖ *
        ‖(srcOf hX η V (Lp.memLp V) : SupportedL2 X hX)‖ * ‖oneX X‖ :=
    ContinuousLinearMap.le_opNorm₂ _ _ _
  have hS := norm_srcOf_le hX η V
  have h3 : ‖physPotLInf k hX hR hXsub η V (Lp.memLp V)‖ ≤
      ‖helmholtzVolumeBilin k hX hR hXsub‖ * ‖η‖ * ‖oneX X‖ * ‖V‖ := by
    refine hP.trans ?_
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hS (norm_nonneg (helmholtzVolumeBilin k hX hR hXsub)))
      (norm_nonneg (oneX X))
    linarith
  have h4 := hu1.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
  have h5 := hιu.trans (mul_le_mul_of_nonneg_left h4 m.2)
  rw [hdec, ← hm]
  calc ‖V + ιu‖ ≤ ‖V‖ + ‖ιu‖ := norm_add_le _ _
    _ ≤ ‖V‖ + (m : ℝ) * (‖lsResolvent k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)‖ *
          (‖helmholtzVolumeBilin k hX hR hXsub‖ * ‖η‖ * ‖oneX X‖ * ‖V‖)) := by linarith
    _ = _ := by ring

/-- **`U₀` as a bounded linear operator on `L²(X)`** (non-resonant `η`). -/
def physTotalCLM (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η))) :
    L2X X →L[ℂ] L2X X :=
  LinearMap.mkContinuous
    { toFun := physTotalL2 k hX hR hXsub η
      map_add' := fun V₁ V₂ => by
        apply Lp.ext
        filter_upwards [physTotalL2_ae k hX hR hXsub η (V₁ + V₂),
          Lp.coeFn_add (physTotalL2 k hX hR hXsub η V₁) (physTotalL2 k hX hR hXsub η V₂),
          physTotalL2_ae k hX hR hXsub η V₁, physTotalL2_ae k hX hR hXsub η V₂,
          physTotal_add hX hR hXsub η hunit V₁ V₂] with y h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5]
      map_smul' := fun c V => by
        apply Lp.ext
        filter_upwards [physTotalL2_ae k hX hR hXsub η (c • V),
          Lp.coeFn_smul c (physTotalL2 k hX hR hXsub η V), physTotalL2_ae k hX hR hXsub η V,
          physTotal_smul hX hR hXsub η hunit c V] with y h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul] }
    _ (norm_physTotalL2_le k hX hR hXsub η)

theorem physTotalCLM_ae (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (V : L2X X) :
    (physTotalCLM k hX hR hXsub η hunit V : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X]
      physTotal k hX hR hXsub η V := by
  simp only [physTotalCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact physTotalL2_ae k hX hR hXsub η V

/-- **The Novikov pairing is a continuous bilinear functional of `(w, V) ∈ L²(X)²`:**
`∫_X w η U₀ V = pairCLM η w (U₀ V)`. -/
theorem integral_pairing_eq_pairCLM (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (w V : L2X X) :
    ∫ y in X, w y * (η y * physTotal k hX hR hXsub η V y) =
      pairCLM η w (physTotalCLM k hX hR hXsub η hunit V) := by
  rw [pairCLM_apply, pairL2]
  refine integral_congr_ae ?_
  filter_upwards [physTotalCLM_ae k hX hR hXsub η hunit V] with y hy
  rw [hy]

/-- **Continuity estimate:** `|∫_X w η U₀ V| ≤ ‖η‖ ‖U₀‖ ‖w‖ ‖V‖`. -/
theorem norm_integral_pairing_le (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (w V : L2X X) :
    ‖∫ y in X, w y * (η y * physTotal k hX hR hXsub η V y)‖ ≤
      ‖η‖ * ‖physTotalCLM k hX hR hXsub η hunit‖ * ‖w‖ * ‖V‖ := by
  rw [integral_pairing_eq_pairCLM k hX hR hXsub η hunit, pairCLM_apply]
  calc ‖pairL2 η w (physTotalCLM k hX hR hXsub η hunit V)‖
      ≤ ‖η‖ * ‖w‖ * ‖physTotalCLM k hX hR hXsub η hunit V‖ := norm_pairL2_le η _ _
    _ ≤ ‖η‖ * ‖w‖ * (‖physTotalCLM k hX hR hXsub η hunit‖ * ‖V‖) := by
        gcongr
        exact (physTotalCLM k hX hR hXsub η hunit).le_opNorm V
    _ = ‖η‖ * ‖physTotalCLM k hX hR hXsub η hunit‖ * ‖w‖ * ‖V‖ := by ring

end Pairing

/-! ### Section 5: every Novikov coefficient is a limit of far-field sums -/

section FarFieldLimit

/-- The plane-wave far-field datum `A(ω; θ)` of `η` at `k`. -/
def farFieldData (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X) (ω θ : R3) : ℂ :=
  farFieldAmplitude3D k (lInfToSupportedL2 hX hR hXsub η)
    (totalField k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η) θ) ω

theorem herglotzL2_ae (k : ℝ) {R : ℝ} (hXsub : X ⊆ closedBall (0 : R3) R) {ι : Type*}
    (S : Finset ι) (θ : ι → R3) (g : ι → ℂ) :
    (herglotzL2 k S θ g hXsub : R3 → ℂ) =ᵐ[(volume : Measure R3).restrict X]
      fun y => ∑ j ∈ S, g j * planeWaveFun k (θ j) y := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [herglotzL2, Finset.sum_empty]
    exact Lp.coeFn_zero ℂ 2 _
  | insert j S hj ih =>
    simp only [herglotzL2] at ih ⊢
    rw [Finset.sum_insert hj]
    filter_upwards [Lp.coeFn_add (g j • planeWaveL2 k (θ j) hXsub)
        (∑ i ∈ S, g i • planeWaveL2 k (θ i) hXsub),
      Lp.coeFn_smul (g j) (planeWaveL2 k (θ j) hXsub), planeWaveL2_ae k (θ j) hXsub, ih]
      with y h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, Finset.sum_insert hj, smul_eq_mul]

/-- Elements of the Herglotz span are finite Herglotz fields with unit directions. -/
theorem exists_herglotzL2_of_mem_span (k : ℝ) {R : ℝ} (hXsub : X ⊆ closedBall (0 : R3) R)
    {w : L2X X} (hw : w ∈ herglotzSpan k hXsub) :
    ∃ (S : Finset (sphere (0 : R3) 1)) (g : sphere (0 : R3) 1 → ℂ),
      w = herglotzL2 k S (fun θ => (θ : R3)) g hXsub := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw
  exact ⟨c.support, c, by rw [← hc]; rfl⟩

/-- **The pairing of two finite Herglotz fields is a finite sum of far-field data:**
`(k²/4π) ∫_X w η U₀ V = ∑_i ∑_j d_i g_j A(-θ'_i; θ_j)` for
`w = ∑_i d_i e^{ik⟨·,θ'_i⟩}`, `V = ∑_j g_j e^{ik⟨·,θ_j⟩}`. -/
theorem herglotz_pairing_eq_farFieldData (k : ℝ) (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    {ι κ : Type*} (T : Finset κ) (θ' : κ → R3) (d : κ → ℂ) (S : Finset ι) (θ : ι → R3)
    (g : ι → ℂ) :
    ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * ∫ y in X, herglotzL2 k T θ' d hXsub y *
        (η y * physTotal k hX hR hXsub η (herglotzL2 k S θ g hXsub) y) =
      ∑ i ∈ T, ∑ j ∈ S, d i * g j * farFieldData k hX hR hXsub η (-θ' i) (θ j) := by
  have h := herglotz_double_pairing_eq_farField hX hR hXsub η hunit T (fun i => -θ' i) d S θ g
  simp only [farFieldData]
  rw [← h]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [herglotzL2_ae k hXsub T θ' d] with y hy
  rw [hy]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [planeWaveFun, inner_neg_right]
  push_cast
  ring_nf

/-- **Far-field approximation of the Novikov pairing.** Let `η` be non-resonant at `k > 0`. For
`w, V` in the closed Herglotz span of `L²(X)` (in particular `e^{iζ·x}`, `Q_ζ(η F)` and every
Novikov solution), and every `ε > 0`, there are finitely many unit directions and coefficients
with `|(k²/4π) ∫_X w η U₀ V - ∑_i ∑_j d_i g_j A(-θ'_i; θ_j)| < ε`. -/
theorem pairing_approx_farFieldData {k : ℝ} (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R)
    (hXsub : X ⊆ closedBall (0 : R3) R) (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    {w V : L2X X} (hw : w ∈ (herglotzSpan k hXsub).topologicalClosure)
    (hV : V ∈ (herglotzSpan k hXsub).topologicalClosure) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T S : Finset (sphere (0 : R3) 1)) (d g : sphere (0 : R3) 1 → ℂ),
      ‖((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
          (∫ y in X, w y * (η y * physTotal k hX hR hXsub η V y)) -
        ∑ i ∈ T, ∑ j ∈ S, d i * g j *
          farFieldData k hX hR hXsub η (-(i : R3)) (j : R3)‖ < ε := by
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : L2X X × L2X X → ℂ, Ψ = fun p => ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
      pairCLM η p.1 (physTotalCLM k hX hR hXsub η hunit p.2) := ⟨_, rfl⟩
  have hΨc : Continuous Ψ := by
    rw [hΨ]
    exact continuous_const.mul ((pairCLM η).continuous₂.comp
      (continuous_fst.prodMk ((physTotalCLM k hX hR hXsub η hunit).continuous.comp
        continuous_snd)))
  have hmem : (w, V) ∈ closure ((herglotzSpan k hXsub : Set (L2X X)) ×ˢ
      (herglotzSpan k hXsub : Set (L2X X))) := by
    rw [closure_prod_eq]
    exact ⟨by rw [← Submodule.topologicalClosure_coe]; exact hw,
      by rw [← Submodule.topologicalClosure_coe]; exact hV⟩
  have hcl := map_mem_closure hΨc hmem (fun p hp => Set.mem_image_of_mem Ψ hp)
  obtain ⟨z, ⟨⟨w', V'⟩, ⟨hw', hV'⟩, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hcl ε hε
  obtain ⟨T, d, rfl⟩ := exists_herglotzL2_of_mem_span k hXsub hw'
  obtain ⟨S, g, rfl⟩ := exists_herglotzL2_of_mem_span k hXsub hV'
  refine ⟨T, S, d, g, ?_⟩
  have h1 : ((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
      (∫ y in X, w y * (η y * physTotal k hX hR hXsub η V y)) = Ψ (w, V) := by
    rw [hΨ, integral_pairing_eq_pairCLM k hX hR hXsub η hunit]
  have h2 : Ψ (herglotzL2 k T (fun θ => (θ : R3)) d hXsub,
      herglotzL2 k S (fun θ => (θ : R3)) g hXsub) =
      ∑ i ∈ T, ∑ j ∈ S, d i * g j * farFieldData k hX hR hXsub η (-(i : R3)) (j : R3) := by
    rw [hΨ]
    dsimp only
    rw [← integral_pairing_eq_pairCLM k hX hR hXsub η hunit]
    exact herglotz_pairing_eq_farFieldData k hX hR hXsub η hunit T _ d S _ g
  rw [h1, ← h2, ← dist_eq_norm]
  exact hdist

/-- **The CGO scattering transform is an explicit limit of plane-wave far-field sums.** For
non-resonant `η ∈ L^∞(X)`, `k > 0`, every `s` above the Novikov threshold and every `ε > 0`,
`|t_η(ξ, k, s) - 4π ∑_i ∑_j d_i g_j A(-θ'_i; θ_j)| < ε` for finitely many unit directions
`θ'_i, θ_j` and coefficients `d_i, g_j`. -/
theorem cgoScatteringTransform_approx_farFieldData {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R)
    (η : LInfR3 X)
    (hunit : IsUnit (1 - helmholtzVolumeBilin k hX hR hXsub (lInfToSupportedL2 hX hR hXsub η)))
    (ξ : R3) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (hRL : 2 * R < L)
    (hsbig : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s) (V : L2X X)
    (hV : NovikovEq k hX hR hXsub η (cgoVec2 ξ k s) (cgoFrame ξ) (admissible_cgoVec2 ξ k hs) hL
      V) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T S : Finset (sphere (0 : R3) 1)) (d g : sphere (0 : R3) 1 → ℂ),
      ‖cgoScatteringTransform hX hR hXsub k η ξ s hRL -
        (4 * Real.pi : ℂ) * ∑ i ∈ T, ∑ j ∈ S, d i * g j *
          farFieldData k hX hR hXsub η (-(i : R3)) (j : R3)‖ < ε := by
  have hpi : 0 < 4 * Real.pi := by positivity
  have hw := cgoPlaneWaveL2_mem_closure hk hX hR hXsub (cdot_cgoVec1Neg_self ξ k s)
  have hVc := novikovSolution_mem_closure hk hX hR hXsub η (cdot_cgoVec2_self ξ k s)
    (admissible_cgoVec2 ξ k hs) hL hRL V hV
  obtain ⟨T, S, d, g, h⟩ := pairing_approx_farFieldData hX hR hXsub η hunit hw hVc
    (div_pos hε hpi)
  refine ⟨T, S, d, g, ?_⟩
  have ht := cgoScatteringTransform_eq_novikov hX hR hXsub η hunit ξ hs hL hRL hsbig V hV
  have hint : ∫ x in X, cgoPlaneWave (cgoVec1Neg ξ k s) x *
      (η x * physTotal k hX hR hXsub η V x) =
      ∫ y in X, cgoPlaneWaveL2 (cgoVec1Neg ξ k s) hX hXsub y *
        (η y * physTotal k hX hR hXsub η V y) := by
    refine integral_congr_ae ?_
    filter_upwards [cgoPlaneWaveL2_ae (cgoVec1Neg ξ k s) hX hXsub] with y hy
    rw [hy]
  set I := ∫ y in X, cgoPlaneWaveL2 (cgoVec1Neg ξ k s) hX hXsub y *
    (η y * physTotal k hX hR hXsub η V y)
  set Ssum := ∑ i ∈ T, ∑ j ∈ S, d i * g j * farFieldData k hX hR hXsub η (-(i : R3)) (j : R3)
  have hfac : cgoScatteringTransform hX hR hXsub k η ξ s hRL - (4 * Real.pi : ℂ) * Ssum =
      (4 * Real.pi : ℂ) * (((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * I - Ssum) := by
    rw [ht, hint]
    have hpi' : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp
  rw [hfac, norm_mul]
  have hn : ‖(4 * Real.pi : ℂ)‖ = 4 * Real.pi := by
    rw [show (4 * Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg hpi.le]
  rw [hn]
  calc 4 * Real.pi * ‖((k ^ 2 / (4 * Real.pi) : ℝ) : ℂ) * I - Ssum‖
      < 4 * Real.pi * (ε / (4 * Real.pi)) := mul_lt_mul_of_pos_left h hpi
    _ = ε := by field_simp

/-- **CONTRAST-DEPENDENT FAR-FIELD APPROXIMATION OF THE CGO DATUM (3D).** Not a reconstruction
formula: the directions `T, S` and weights `d, g` are chosen **after** `η` (they approximate the
Novikov solution `V_s`, which depends on `η`); with `η` known, one term suffices whenever some
far field of `η` is nonzero. η-free (explicit) weights for the plane-wave part of `V_s` are in
`NovikovExplicitWeightsDecomposition3D`. Passive bounded
`η ∈ L^∞(X)`, `k > 0`, box `L > 2R`. For every frequency `ξ` and every `s` above the Novikov
threshold, the Novikov solution `V_s` exists and is unique, and the CGO datum `t_η(ξ, k, s)` (whose
`s → ∞` limit is `𝓕(1_X η)(ξ/2π)`, `physical_diffraction_tomography_novikovLimit_3D`) is, to any
accuracy `ε > 0`, a finite linear combination `4π ∑_i ∑_j d_i g_j A(-θ'_i; θ_j)` of the measured
plane-wave far fields with unit directions. -/
theorem exists_contrastDependent_farFieldSum_approx_cgoTransform_3D {k : ℝ} (hk : 0 < k)
    (hX : MeasurableSet X) {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) {L : ℝ}
    (hL : 0 < L) (hRL : 2 * R < L) (η : LInfR3 X) (hp : IsPassive η) (ξ : R3) {s : ℝ}
    (hs : 0 < s) (hsbig : L * k ^ 2 * ‖η‖ / (2 * Real.pi) < s) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T S : Finset (sphere (0 : R3) 1)) (d g : sphere (0 : R3) 1 → ℂ),
      ‖cgoScatteringTransform hX hR hXsub k η ξ s hRL -
        (4 * Real.pi : ℂ) * ∑ i ∈ T, ∑ j ∈ S, d i * g j *
          farFieldData k hX hR hXsub η (-(i : R3)) (j : R3)‖ < ε := by
  have hunit := isUnit_of_passive hk hX hR hXsub η hp
  obtain ⟨V, hV, -⟩ := (novikov_volume_equation hX hR hXsub η hunit
    (admissible_cgoVec2 ξ k hs) hL hRL hsbig).1
  exact cgoScatteringTransform_approx_farFieldData hk hX hR hXsub η hunit ξ hs hL hRL hsbig V hV
    hε

end FarFieldLimit

end MathlibExt.Analysis.Scattering.NovikovHerglotzDensity3D
